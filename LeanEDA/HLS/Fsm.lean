/-
LeanEDA / HLS — FSM IR（roadmap v0.6）

`FsmDecl`：狀態以 Nat 編號，每狀態一張轉移表（依序嘗試，第一個條件成立者生效）。
`fsmStep` 單步語義 + 狀態編號有界定理（可達性）。
`toggleFsm`：兩狀態範例 + RTL lowering + 精化定理（全輸入域）。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-- 條件成立判定：條件運算式求值為 1#1。 -/
def condHolds (st : State) (e : CombExpr) : Bool :=
  match evalExpr st e with
  | some v =>
    match asBit v with
    | some b => b == 1#1
    | none => false
  | none => false

/--
FSM 宣告：`trans s` 為狀態 `s` 的轉移表 `(條件, 次狀態)` 串列。
依序嘗試，第一個條件成立者生效；皆不成立則保持現狀態。
-/
structure FsmDecl where
  numStates : Nat
  trans : Nat → List (CombExpr × Nat)

/-- FSM 單步轉移。 -/
def fsmPick (st : State) (cur : Nat) : List (CombExpr × Nat) → Nat
  | [] => cur
  | (c, to) :: rest => if condHolds st c then to else fsmPick st cur rest

/-- FSM 單步轉移。 -/
def fsmStep (f : FsmDecl) (cur : Nat) (st : State) : Nat :=
  fsmPick st cur (f.trans cur)

/-- 可達性：若所有轉移目標 < K，且現狀態 < K，則次狀態 < K。 -/
theorem fsmPick_bound (st : State) (cur : Nat) (K : Nat) (l : List (CombExpr × Nat))
    (hl : ∀ p ∈ l, p.2 < K) (hcur : cur < K) :
    fsmPick st cur l < K := by
  induction l with
  | nil => exact hcur
  | cons p rest ih =>
    by_cases hc : condHolds st p.1
    · simp only [fsmPick, if_pos hc]
      exact hl p (List.mem_cons_self ..)
    · simp only [fsmPick, if_neg hc]
      exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- 可達性：若所有轉移目標 < numStates，則從合法狀態出發永遠停在合法狀態。 -/
theorem fsmStep_bound (f : FsmDecl) (cur : Nat) (st : State)
    (hbound : ∀ s : Nat, s < f.numStates → ∀ p ∈ f.trans s, p.2 < f.numStates)
    (hcur : cur < f.numStates) :
    fsmStep f cur st < f.numStates :=
  fsmPick_bound st cur f.numStates (f.trans cur) (hbound cur hcur) hcur

/-! ## 範例：兩狀態 toggle FSM -/

/-- idle(0) --start--> run(1) --stop--> idle(0)。 -/
def toggleFsm : FsmDecl where
  numStates := 2
  trans := fun s =>
    if s = 0 then [(var "start", 1)]
    else if s = 1 then [(var "stop", 0)]
    else []

example : fsmStep toggleFsm 0 (fun k => if k = "start" then some ⟨1, 1#1⟩ else none) = 1 := by
  simp [fsmStep, fsmPick, condHolds, asBit, evalExpr, var, toggleFsm]
example : fsmStep toggleFsm 1 (fun k => if k = "stop" then some ⟨1, 1#1⟩ else none) = 0 := by
  simp [fsmStep, fsmPick, condHolds, asBit, evalExpr, var, toggleFsm]
example : fsmStep toggleFsm 0 (fun _ => none) = 0 := by
  simp [fsmStep, fsmPick, condHolds, asBit, evalExpr, var, toggleFsm]

/-- 轉移目標有界（toggleFsm 的 hbound 憑證）。 -/
example : ∀ s : Nat, s < toggleFsm.numStates → ∀ p ∈ toggleFsm.trans s, p.2 < 2 := by
  intro s hs p hp
  match s with
  | 0 => simp [toggleFsm] at hp; simp [hp]
  | 1 => simp [toggleFsm] at hp; simp [hp]
  | (n + 2) => simp [toggleFsm] at hs; omega

/-! ## RTL lowering -/

-- toggleRTL 於 v1.3.3 改由通用 lowering 產生（見檔案末尾）。

/-! ## 通用 FSM lowering（roadmap v1.3.0 §2.5.3） -/

/-- 轉移鏈：依序 mux，未命中則保持 `cur`（編碼為 sw bit）。 -/
def chainE (sw cur : Nat) : List (CombExpr × Nat) → CombExpr
  | [] => .const sw (BitVec.ofNat sw cur)
  | (c, to) :: rest => muxE c (.const sw (BitVec.ofNat sw to)) (chainE sw cur rest)

/-- 狀態分派：依狀態編號 n-1 … 0 逐一比對狀態暫存器 `s`，命中者取其轉移鏈。 -/
def dispatchE (f : FsmDecl) (sw : Nat) : Nat → CombExpr
  | 0 => var "s"
  | n + 1 => muxE (eqE (var "s") (cst (BitVec.ofNat sw n)))
      (chainE sw n (f.trans n)) (dispatchE f sw n)

/--
通用 FSM lowering：單一狀態暫存器 `s`（sw bit，reset = 0），
次狀態 = `dispatchE f sw f.numStates`。`ports` 由呼叫者提供（轉移條件所讀的輸入）。
前提：`numStates ≤ 2^sw`（編碼不衝突，於精化定理中以假設給出）。
-/
def fsmToRtl (f : FsmDecl) (sw : Nat) (ports : List PortDecl) (name : String) : RtlModule where
  name := name
  ports := ports
  regs := [ { name := "s", width := sw, resetVal := BitVec.ofNat sw 0,
              nextExpr := dispatchE f sw f.numStates } ]

/-- 兩個編碼相等 ⟺ 編號相等（編號 < 2^sw）。 -/
theorem ofNat_beq_iff {sw a b : Nat} (ha : a < 2 ^ sw) (hb : b < 2 ^ sw) :
    (BitVec.ofNat sw a == BitVec.ofNat sw b) = true ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat (eq_of_beq h)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
    exact h'
  · intro h; subst h; simp

/-- 條件鏈求值：命中第一個為真的條件，否則為 `cur`（與 `fsmPick` 一致）。 -/
theorem chainE_eval (st : State) (sw cur : Nat) (l : List (CombExpr × Nat))
    (hc : ∀ p ∈ l, ∃ b : BitVec 1, evalExpr st p.1 = some ⟨1, b⟩) :
    evalExpr st (chainE sw cur l) = some ⟨sw, BitVec.ofNat sw (fsmPick st cur l)⟩ := by
  have hbit : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
  induction l with
  | nil => simp [chainE, fsmPick, evalExpr]
  | cons p rest ih =>
    obtain ⟨c, to⟩ := p
    obtain ⟨b, hb⟩ := hc (c, to) (List.mem_cons_self ..)
    have hb' : evalExpr st c = some ⟨1, b⟩ := hb
    have ih' := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    rcases hbit b with rfl | rfl
    · simp [chainE, muxE, evalExpr, hb', asBit, fsmPick, condHolds, ih']
    · simp [chainE, muxE, evalExpr, hb', asBit, fsmPick, condHolds]

/-- `s` 暫存器與編碼常數的相等比較：求值為 1 bit（相等 1#1、不等 0#1）。 -/
theorem eqS_eval (st : State) (sw cur k : Nat)
    (hs : st "s" = some ⟨sw, BitVec.ofNat sw cur⟩) :
    evalExpr st (eqE (var "s") (cst (BitVec.ofNat sw k)))
      = some ⟨1, if (BitVec.ofNat sw cur == BitVec.ofNat sw k) then 1#1 else 0#1⟩ := by
  simp [eqE, cst, var, evalExpr, hs]

/-- 分派正確性：狀態 `cur`（< n）命中其轉移鏈，結果等於 `fsmStep f cur st`。 -/
theorem dispatchE_eval (f : FsmDecl) (sw : Nat) (st : State) (cur : Nat) :
    ∀ n : Nat, n ≤ 2 ^ sw → cur < n →
    st "s" = some ⟨sw, BitVec.ofNat sw cur⟩ →
    (∀ s < n, ∀ p ∈ f.trans s, ∃ b : BitVec 1, evalExpr st p.1 = some ⟨1, b⟩) →
    evalExpr st (dispatchE f sw n) = some ⟨sw, BitVec.ofNat sw (fsmStep f cur st)⟩ := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro hsw hcur hs hwf
    have hn : n < 2 ^ sw := by omega
    have hcur2 : cur < 2 ^ sw := by omega
    by_cases hcn : cur = n
    · subst hcn
      have hc := chainE_eval st sw cur (f.trans cur) (hwf cur (by omega))
      have hcond := eqS_eval st sw cur cur hs
      simp only [dispatchE, muxE, evalExpr, hcond, beq_self_eq_true, asBit, if_true]
      simp only [fsmStep]
      exact hc
    · have hf : (BitVec.ofNat sw cur == BitVec.ofNat sw n) = false := by
        cases h : (BitVec.ofNat sw cur == BitVec.ofNat sw n)
        · rfl
        · exact absurd ((ofNat_beq_iff hcur2 hn).1 h) hcn
      have hcond := eqS_eval st sw cur n hs
      have ih' := ih (by omega) (by omega) hs (fun s hs' => hwf s (by omega))
      simp only [dispatchE, muxE, evalExpr, hcond, hf, asBit] at ih' ⊢
      simpa using ih'

/--
通用 FSM lowering 精化定理（roadmap v1.3.0）：
單步 `stepClock` 寫入的狀態暫存器 == `fsmStep f cur st` 的 sw bit 編碼。
前提：編碼可表示所有狀態（numStates ≤ 2^sw）、現狀態合法、轉移條件皆為 1 bit。
-/
theorem fsmToRtl_refine (f : FsmDecl) (sw : Nat) (ports : List PortDecl) (name : String)
    (st : State) (cur : Nat)
    (hsw : f.numStates ≤ 2 ^ sw) (hcur : cur < f.numStates)
    (hs : st "s" = some ⟨sw, BitVec.ofNat sw cur⟩)
    (hwf : ∀ s < f.numStates, ∀ p ∈ f.trans s, ∃ b : BitVec 1, evalExpr st p.1 = some ⟨1, b⟩) :
    stepClock (fsmToRtl f sw ports name) st false
      = some (setSig st "s" ⟨sw, BitVec.ofNat sw (fsmStep f cur st)⟩) := by
  have hev := dispatchE_eval f sw st cur f.numStates hsw hcur hs hwf
  simp [stepClock, evalCombList, updateRegs, nextRegVal, fsmToRtl, hev]

/-! ### 通用 lowering 的實例：toggle 與三狀態環 -/

/-- toggle 經通用 lowering（1-bit 狀態；無 run 輸出，見 roadmap1.x §2.5.3 偏差說明）。 -/
def toggleGen : RtlModule :=
  fsmToRtl toggleFsm 1
    [ { name := "start", width := 1, dir := .input },
      { name := "stop",  width := 1, dir := .input } ] "toggle_gen"

example : checkModule toggleGen = none := by rfl
example : emitVeryl toggleGen |>.isSome := by rfl

/-- toggle 的 wf 前提由輸入為 1 bit 給出。 -/
theorem toggle_wf (st : State) (h1 : ∃ b : BitVec 1, st "start" = some ⟨1, b⟩)
    (h2 : ∃ b : BitVec 1, st "stop" = some ⟨1, b⟩) :
    ∀ s < toggleFsm.numStates, ∀ p ∈ toggleFsm.trans s,
      ∃ b : BitVec 1, evalExpr st p.1 = some ⟨1, b⟩ := by
  intro s hs p hp
  have hs01 : s = 0 ∨ s = 1 := by simp [toggleFsm] at hs; omega
  rcases hs01 with rfl | rfl
  · simp [toggleFsm] at hp
    subst hp
    obtain ⟨b, hb⟩ := h1
    exact ⟨b, by simp [var, evalExpr, hb]⟩
  · simp [toggleFsm] at hp
    subst hp
    obtain ⟨b, hb⟩ := h2
    exact ⟨b, by simp [var, evalExpr, hb]⟩

/-- toggle 通用 lowering 的精化：下一狀態 == fsmStep（編碼形式）。 -/
theorem toggleGen_refine (st : State) (cur : Nat) (hcur : cur < 2)
    (hs : st "s" = some ⟨1, BitVec.ofNat 1 cur⟩)
    (h1 : ∃ b : BitVec 1, st "start" = some ⟨1, b⟩)
    (h2 : ∃ b : BitVec 1, st "stop" = some ⟨1, b⟩) :
    stepClock toggleGen st false
      = some (setSig st "s" ⟨1, BitVec.ofNat 1 (fsmStep toggleFsm cur st)⟩) :=
  fsmToRtl_refine toggleFsm 1 _ "toggle_gen" st cur (by decide) hcur hs (toggle_wf st h1 h2)

/-- 三狀態環 idle→a→b→idle，於 go 為真時前進。 -/
def ringFsm : FsmDecl where
  numStates := 3
  trans := fun s =>
    if s = 0 then [(var "go", 1)]
    else if s = 1 then [(var "go", 2)]
    else [(var "go", 0)]

def ringGen : RtlModule :=
  fsmToRtl ringFsm 2 [ { name := "go", width := 1, dir := .input } ] "ring_gen"

example : checkModule ringGen = none := by rfl
example : emitVeryl ringGen |>.isSome := by rfl

/-! ## 可達性靜態檢查（roadmap v1.3.0 §3.4）

以「封閉集」作為不變式：若 R 含重置狀態 0、且 R 對所有轉移目標封閉，
則任何單步後的狀態仍在 R 內（無論輸入為何）。`fsmReach` 以迭代擴張產生候選 R，
`fsmClosed` 為可執行檢查；`unreachableStates` 列出不在 R 內的編號。
-/

/-- 一步可達的後繼（含保持自身，因為條件可能皆不成立）。 -/
def fsmSucc (f : FsmDecl) (s : Nat) : List Nat := s :: (f.trans s).map (·.2)

/-- R 對後繼封閉。 -/
def fsmClosed (f : FsmDecl) (R : List Nat) : Bool :=
  R.all (fun s => (fsmSucc f s).all (fun t => R.contains t))

/-- 擴張一次：R ∪ succ(R)（去重）。 -/
def fsmExpand (f : FsmDecl) (R : List Nat) : List Nat :=
  (R ++ R.flatMap (fsmSucc f)).eraseDups

/-- 從重置狀態 0 出發，擴張 k 次得到的候選可達集。 -/
def fsmReach (f : FsmDecl) : Nat → List Nat
  | 0 => [0]
  | k + 1 => fsmExpand f (fsmReach f k)

/-- 編號範圍內不在候選可達集中的狀態（死碼候選）。 -/
def unreachableStates (f : FsmDecl) : List Nat :=
  (List.range f.numStates).filter (fun s => !(fsmReach f f.numStates).contains s)

/-- 條件鏈的輸出一定是 cur 或某個轉移目標。 -/
theorem fsmPick_mem (st : State) (cur : Nat) (l : List (CombExpr × Nat)) :
    fsmPick st cur l = cur ∨ ∃ p ∈ l, fsmPick st cur l = p.2 := by
  induction l with
  | nil => left; rfl
  | cons p rest ih =>
    obtain ⟨c, to⟩ := p
    by_cases hc : condHolds st c
    · right; exact ⟨(c, to), List.mem_cons_self .., by simp [fsmPick, hc]⟩
    · simp only [fsmPick, if_neg hc]
      rcases ih with h | ⟨q, hq, h⟩
      · left; exact h
      · right; exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- 單步後繼一定落在 fsmSucc 之中。 -/
theorem fsmStep_mem_succ (f : FsmDecl) (cur : Nat) (st : State) :
    fsmStep f cur st ∈ fsmSucc f cur := by
  unfold fsmStep
  rcases fsmPick_mem st cur (f.trans cur) with h | ⟨p, hp, h⟩
  · rw [h]; exact List.mem_cons_self ..
  · rw [h]
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩)

/--
可達性不變式：若 R 封閉且 cur ∈ R，則任一單步後狀態仍在 R 內。
（對任意輸入 st 成立；`fsmClosed` 以 `decide` 對具體 FSM 驗證。）
-/
theorem fsmReach_invariant (f : FsmDecl) (R : List Nat) (hcl : fsmClosed f R = true)
    (cur : Nat) (hcur : cur ∈ R) (st : State) :
    fsmStep f cur st ∈ R := by
  have h1 := List.all_eq_true.1 hcl cur hcur
  have h2 := List.all_eq_true.1 h1 (fsmStep f cur st) (fsmStep_mem_succ f cur st)
  simpa using h2

example : fsmClosed toggleFsm (fsmReach toggleFsm 2) = true := by decide
example : fsmClosed ringFsm (fsmReach ringFsm 3) = true := by decide
example : unreachableStates ringFsm = [] := by decide

/-- 含死碼的 FSM：狀態 2 無任何入邊。 -/
def deadFsm : FsmDecl where
  numStates := 3
  trans := fun s =>
    if s = 0 then [(var "go", 1)]
    else if s = 1 then [(var "go", 0)]
    else [(var "go", 0)]

example : unreachableStates deadFsm = [2] := by decide

/-! ## 多步精化（roadmap v1.3.2 §2.6.1） -/

/-- FSM 軌跡：第 t 週期開始時的狀態編號；每週期輸入為 `inp t`。 -/
def fsmTrace (f : FsmDecl) (sw : Nat) (inp : Nat → State) : Nat → Nat
  | 0 => 0
  | t + 1 => fsmStep f (fsmTrace f sw inp t)
      (setSig (inp t) "s" ⟨sw, BitVec.ofNat sw (fsmTrace f sw inp t)⟩)

/--
RTL 逐週期語義：第 t 週期的 `s` 暫存器值。每週期以 `stepClock` 執行 `fsmToRtl` 模組，
環境為 `inp t` 加上當前暫存器值。
-/
def fsmRegTrace (f : FsmDecl) (sw : Nat) (ports : List PortDecl) (name : String)
    (inp : Nat → State) : Nat → Option (Σ w : Nat, BitVec w)
  | 0 => some ⟨sw, BitVec.ofNat sw 0⟩
  | t + 1 => do
    let cur ← fsmRegTrace f sw ports name inp t
    let st' ← stepClock (fsmToRtl f sw ports name) (setSig (inp t) "s" cur) false
    st' "s"

/--
多步精化（roadmap v1.3.2）：在前提下，RTL 每週期的暫存器值與 FSM 軌跡一致，
且 FSM 狀態始終合法。前提：
- `0 < numStates`、`numStates ≤ 2^sw`；
- 轉移目標皆 < numStates；
- 每週期的轉移條件在該週期環境下為 1 bit。
-/
theorem fsmToRtl_trace (f : FsmDecl) (sw : Nat) (ports : List PortDecl) (name : String)
    (inp : Nat → State)
    (hpos : 0 < f.numStates) (hsw : f.numStates ≤ 2 ^ sw)
    (htgt : ∀ s < f.numStates, ∀ p ∈ f.trans s, p.2 < f.numStates)
    (hwf : ∀ t, ∀ s < f.numStates, ∀ p ∈ f.trans s, ∃ b : BitVec 1,
        evalExpr (setSig (inp t) "s" ⟨sw, BitVec.ofNat sw (fsmTrace f sw inp t)⟩) p.1
          = some ⟨1, b⟩) :
    ∀ t, fsmTrace f sw inp t < f.numStates ∧
      fsmRegTrace f sw ports name inp t
        = some ⟨sw, BitVec.ofNat sw (fsmTrace f sw inp t)⟩ := by
  intro t
  induction t with
  | zero => simp [fsmTrace, fsmRegTrace, hpos]
  | succ t ih =>
    obtain ⟨hlt, hreg⟩ := ih
    have hbound := fsmStep_bound f (fsmTrace f sw inp t)
      (setSig (inp t) "s" ⟨sw, BitVec.ofNat sw (fsmTrace f sw inp t)⟩) htgt hlt
    refine ⟨?_, ?_⟩
    · exact hbound
    · have hs : (setSig (inp t) "s" ⟨sw, BitVec.ofNat sw (fsmTrace f sw inp t)⟩) "s"
          = some ⟨sw, BitVec.ofNat sw (fsmTrace f sw inp t)⟩ := setSig_self _ _ _
      have hr := fsmToRtl_refine f sw ports name _ (fsmTrace f sw inp t) hsw hlt hs (hwf t)
      rw [fsmRegTrace, hreg]
      dsimp only [bind, Option.bind]
      rw [hr]
      simp [setSig_self, fsmTrace]

/-! ## Moore / Mealy 輸出（roadmap v1.3.3 §2.6.2） -/

/-- 帶組合輸出的通用 lowering：`outs` 為組合賦值（Moore：只讀 `s`；Mealy：亦可讀輸入）。 -/
def fsmToRtlOut (f : FsmDecl) (sw : Nat) (ports : List PortDecl) (name : String)
    (outs : List CombAssign) : RtlModule :=
  { fsmToRtl f sw ports name with combLogic := outs }

/-- 表達式只依賴於 st1、st2 的讀取訊號；若兩者在這些訊號上一致，求值相同。 -/
theorem evalExpr_congr (st1 st2 : State) : ∀ e : CombExpr,
    (∀ k ∈ sigsRead e, st1 k = st2 k) → evalExpr st1 e = evalExpr st2 e
  | .const _ _, _ => rfl
  | .sig id, h => by simp [evalExpr, h id (by simp [sigsRead])]
  | .mux c t f, h => by
    have hc := evalExpr_congr st1 st2 c (fun k hk => h k (by simp [sigsRead, hk]))
    have ht := evalExpr_congr st1 st2 t (fun k hk => h k (by simp [sigsRead, hk]))
    have hf := evalExpr_congr st1 st2 f (fun k hk => h k (by simp [sigsRead, hk]))
    simp only [evalExpr, hc, ht, hf]
  | .bin op l r, h => by
    have hl := evalExpr_congr st1 st2 l (fun k hk => h k (by simp [sigsRead, hk]))
    have hr := evalExpr_congr st1 st2 r (fun k hk => h k (by simp [sigsRead, hk]))
    simp only [evalExpr, hl, hr]
  | .zext e nw, h => by
    have he := evalExpr_congr st1 st2 e (fun k hk => h k (by simp [sigsRead, hk]))
    simp only [evalExpr, he]
  | .trunc e nw, h => by
    have he := evalExpr_congr st1 st2 e (fun k hk => h k (by simp [sigsRead, hk]))
    simp only [evalExpr, he]

/-- 組合賦值串列執行後，未被任何賦值目標的訊號保持不變。 -/
theorem evalCombList_other (k : SigId) : ∀ (outs : List CombAssign) (st st' : State),
    evalCombList st outs = some st' → (∀ a ∈ outs, a.target ≠ k) → st' k = st k
  | [], st, st', h, _ => by
    simp only [evalCombList] at h
    cases h
    rfl
  | a :: rest, st, st', h, hk => by
    simp only [evalCombList] at h
    cases hv : evalExpr st a.expr with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.bind_some] at h
      have ih := evalCombList_other k rest _ st' h (fun b hb => hk b (List.mem_cons_of_mem _ hb))
      rw [ih, setSig_other st a.target k v (hk a (List.mem_cons_self ..)).symm]

/-- FSM 轉移選取只依賴於條件的求值。 -/
theorem fsmPick_congr (st1 st2 : State) (cur : Nat) : ∀ l : List (CombExpr × Nat),
    (∀ p ∈ l, evalExpr st1 p.1 = evalExpr st2 p.1) → fsmPick st1 cur l = fsmPick st2 cur l
  | [], _ => rfl
  | (c, to) :: rest, h => by
    have hc : condHolds st1 c = condHolds st2 c := by
      simp only [condHolds, h (c, to) (List.mem_cons_self ..)]
    simp only [fsmPick, hc]
    split
    · rfl
    · exact fsmPick_congr st1 st2 cur rest (fun p hp => h p (List.mem_cons_of_mem _ hp))

/--
Moore / Mealy 單步精化（roadmap v1.3.3）：組合輸出不寫 `s`，且不影響轉移條件（hdisj），
則 `fsmToRtlOut` 的單步寫入 `s` == `fsmStep f cur st`。
-/
theorem fsmToRtlOut_refine (f : FsmDecl) (sw : Nat) (ports : List PortDecl) (name : String)
    (outs : List CombAssign) (st : State) (cur : Nat) (cst : State)
    (hsw : f.numStates ≤ 2 ^ sw) (hcur : cur < f.numStates)
    (hs : st "s" = some ⟨sw, BitVec.ofNat sw cur⟩)
    (hwf : ∀ s < f.numStates, ∀ p ∈ f.trans s, ∃ b : BitVec 1, evalExpr st p.1 = some ⟨1, b⟩)
    (hdisj : ∀ a ∈ outs, a.target ≠ "s" ∧
        ∀ s < f.numStates, ∀ p ∈ f.trans s, a.target ∉ sigsRead p.1)
    (hcomb : evalCombList st outs = some cst) :
    stepClock (fsmToRtlOut f sw ports name outs) st false
      = some (setSig cst "s" ⟨sw, BitVec.ofNat sw (fsmStep f cur st)⟩) := by
  -- 寫入目標不影響 "s" 與轉移條件的讀取
  have hs' : cst "s" = some ⟨sw, BitVec.ofNat sw cur⟩ := by
    rw [evalCombList_other "s" outs st cst hcomb (fun a ha => (hdisj a ha).1)]
    exact hs
  have hcongr : ∀ s < f.numStates, ∀ p ∈ f.trans s, evalExpr cst p.1 = evalExpr st p.1 :=
    fun s hsn p hp => evalExpr_congr cst st p.1 (fun k hk =>
      evalCombList_other k outs st cst hcomb (fun a ha => fun heq => (hdisj a ha).2 s hsn p hp
        (heq ▸ hk)))
  have hwf' : ∀ s < f.numStates, ∀ p ∈ f.trans s, ∃ b : BitVec 1,
      evalExpr cst p.1 = some ⟨1, b⟩ := fun s hsn p hp => by
    obtain ⟨b, hb⟩ := hwf s hsn p hp
    exact ⟨b, by rw [hcongr s hsn p hp, hb]⟩
  have hev := dispatchE_eval f sw cst cur f.numStates hsw hcur hs' hwf'
  have hstep : fsmStep f cur cst = fsmStep f cur st :=
    fsmPick_congr cst st cur (f.trans cur) (fun p hp => hcongr cur hcur p hp)
  rw [hstep] at hev
  simp [stepClock, fsmToRtlOut, fsmToRtl, hcomb, evalCombList, updateRegs, nextRegVal, hev]

/-! ### toggleRTL：由通用 lowering 產生（run 為 Moore 輸出） -/

/-- toggle 的 Veryl 模組（API 名稱與埠保持不變；`run` 為 `s` 的 Moore 輸出）。 -/
def toggleRTL : RtlModule :=
  fsmToRtlOut toggleFsm 1
    [ { name := "start", width := 1, dir := .input },
      { name := "stop",  width := 1, dir := .input },
      { name := "run",   width := 1, dir := .output } ] "toggle_fsm"
    [ { target := "run", expr := var "s" } ]

example : checkModule toggleRTL = none := by rfl

example : emitVeryl toggleRTL |>.isSome := by rfl

/-- `ofNat 1 x == ofBool (x = 1)`（x < 2）。 -/
theorem ofNat_one_eq_ofBool (x : Nat) (hx : x < 2) :
    BitVec.ofNat 1 x = BitVec.ofBool (decide (x = 1)) := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide

/-- toggle 的 wf 前提（輸入 start / stop 為 1 bit）。 -/
theorem toggle_outs_disj : ∀ a ∈ [({ target := "run", expr := var "s" } : CombAssign)],
    a.target ≠ "s" ∧ ∀ s < toggleFsm.numStates, ∀ p ∈ toggleFsm.trans s,
      a.target ∉ sigsRead p.1 := by
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  refine ⟨by decide, ?_⟩
  intro s hs p hp
  have hs01 : s = 0 ∨ s = 1 := by simp [toggleFsm] at hs; omega
  rcases hs01 with rfl | rfl
  · simp [toggleFsm] at hp; subst hp; simp [sigsRead, var]
  · simp [toggleFsm] at hp; subst hp; simp [sigsRead, var]

/--
toggleRTL 精化定理（roadmap v0.6，v1.3.3 改由通用定理證明）：
陳述與 v0.6 相同。
-/
theorem toggleRTL_refine (b start stop : Bool) (cur : Nat)
    (hcur : cur = if b then 1 else 0) (st : State)
    (hs : st "s" = some ⟨1, BitVec.ofBool b⟩)
    (hstart : st "start" = some ⟨1, BitVec.ofBool start⟩)
    (hstop : st "stop" = some ⟨1, BitVec.ofBool stop⟩) :
    ∃ st', stepClock toggleRTL st false = some st' ∧
      st' "s" = some ⟨1, BitVec.ofBool (fsmStep toggleFsm cur st = 1)⟩ := by
  have hcur2 : cur < 2 := by subst hcur; cases b <;> simp
  have hsN : st "s" = some ⟨1, BitVec.ofNat 1 cur⟩ := by
    rw [hs, hcur]; cases b <;> decide
  have hwf : ∀ s < toggleFsm.numStates, ∀ p ∈ toggleFsm.trans s,
      ∃ bb : BitVec 1, evalExpr st p.1 = some ⟨1, bb⟩ :=
    toggle_wf st ⟨_, hstart⟩ ⟨_, hstop⟩
  have hcomb : evalCombList st [({ target := "run", expr := var "s" } : CombAssign)]
      = some (setSig st "run" ⟨1, BitVec.ofBool b⟩) := by
    simp [evalCombList, evalExpr, var, hs]
  have hstep := fsmToRtlOut_refine toggleFsm 1
    [ { name := "start", width := 1, dir := .input },
      { name := "stop",  width := 1, dir := .input },
      { name := "run",   width := 1, dir := .output } ] "toggle_fsm"
    [ { target := "run", expr := var "s" } ] st cur _ (by decide) hcur2 hsN hwf
    toggle_outs_disj hcomb
  refine ⟨setSig (setSig st "run" ⟨1, BitVec.ofBool b⟩) "s"
    ⟨1, BitVec.ofNat 1 (fsmStep toggleFsm cur st)⟩, ?_, ?_⟩
  · exact hstep
  · have hlt : fsmStep toggleFsm cur st < 2 :=
      fsmStep_bound toggleFsm cur st
        (fun s _ p hp => by
          have hs2 : s = 0 ∨ s = 1 := by simp [toggleFsm] at *; omega
          rcases hs2 with rfl | rfl
          · simp [toggleFsm] at hp; subst hp; decide
          · simp [toggleFsm] at hp; subst hp; decide)
        hcur2
    simp only [setSig_self]
    rw [ofNat_one_eq_ofBool _ hlt]

end LeanEDA.HLS
