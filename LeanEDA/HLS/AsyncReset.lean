/-
LeanEDA / HLS — 非同步 reset（roadmap2.x v2.1.0）

語義：`syncReset = false` 的模組，reset 為高時暫存器**立即**讀出其 reset 值（不需時脈邊緣）。
- `asyncView m st rst`：reset 為高（且為非同步模組）時，把所有暫存器的值換成 reset 值；否則為 `st`。
  組合輸出以 `evalCombList (asyncView m st rst) m.combLogic` 計算，即「reset 立即生效」的可觀察行為。
- 同步模組的 `asyncView` 恆為 `st`，因此既有語義與定理不受影響。
- 時脈邊緣（`stepClock m st true`）對兩種模組都把暫存器寫為 reset 值（與 `nextRegVal` 的 reset 優先一致）。

定理：
- `resetFold_get`：reset 折疊後，每個暫存器讀出其 reset 值（名稱不重複）。
- `async_view_reset`：非同步模組 reset 為高時，`asyncView` 的暫存器全為 reset 值。
- `stepClock_reset_regs`：reset 為高的時脈邊緣後，暫存器全為 reset 值（同步與非同步相同）。
-/

import LeanEDA.HLS.SchedRTL

namespace LeanEDA.HLS

/-- 所有暫存器寫入其 reset 值（與 `updateRegs C true` 相同的折疊）。 -/
def resetFold (regs : List RegDecl) (st : State) : State :=
  regs.foldl (fun s r => setSig s r.name ⟨r.width, r.resetVal⟩) st

/-- 非同步 reset 視圖：reset 為高且模組為非同步時，暫存器取 reset 值。 -/
def asyncView (m : RtlModule) (st : State) (rst : Bool) : State :=
  if rst && !m.syncReset then resetFold m.regs st else st

theorem setSig_self' (st : State) (id : SigId) (v : Σ w : Nat, BitVec w) : setSig st id v id = some v := by
  simp [setSig]

theorem setSig_ne' (st : State) (id k : SigId) (v : Σ w : Nat, BitVec w) (h : k ≠ id) :
    setSig st id v k = st k := by
  simp [setSig, h]

/-- 折疊不影響未出現於 regs 中的名稱。 -/
theorem resetFold_other (regs : List RegDecl) : ∀ (st : State) (k : SigId),
    (∀ r ∈ regs, r.name ≠ k) → resetFold regs st k = st k
  | st, k, h => by
    induction regs generalizing st with
    | nil => rfl
    | cons q rest ih =>
      simp only [resetFold, List.foldl] at *
      have hq : q.name ≠ k := h q (List.mem_cons_self ..)
      rw [ih (setSig st q.name ⟨q.width, q.resetVal⟩) (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      exact setSig_ne' st q.name k _ hq.symm

/-- 名稱不重複時，折疊後每個暫存器讀出其 reset 值。 -/
theorem resetFold_get (regs : List RegDecl) (hnd : (regs.map RegDecl.name).Nodup) :
    ∀ (st : State) (r : RegDecl), r ∈ regs → resetFold regs st r.name = some ⟨r.width, r.resetVal⟩ := by
  induction regs with
  | nil => intro _ r hr; cases hr
  | cons q rest ih =>
    intro st r hr
    simp only [List.map, List.nodup_cons] at hnd
    show resetFold rest (setSig st q.name ⟨q.width, q.resetVal⟩) r.name = _
    rcases List.mem_cons.1 hr with rfl | hrest
    · -- r = q：後續暫存器的名稱皆不同於 r.name
      rw [resetFold_other rest _ r.name (fun x hx hxe => hnd.1 (hxe ▸ List.mem_map_of_mem hx))]
      exact setSig_self' st r.name _
    · exact ih hnd.2 (setSig st q.name ⟨q.width, q.resetVal⟩) r hrest

/-- 非同步 reset 視圖的正確性：reset 為高時所有暫存器讀出 reset 值。 -/
theorem async_view_reset (m : RtlModule) (st : State) (hasync : m.syncReset = false)
    (hnd : (m.regs.map RegDecl.name).Nodup) :
    ∀ r ∈ m.regs, asyncView m st true r.name = some ⟨r.width, r.resetVal⟩ := by
  intro r hr
  simp only [asyncView, hasync, Bool.and_true, Bool.not_false, if_true]
  exact resetFold_get m.regs hnd st r hr

/-- 時脈邊緣（reset 為高）後，暫存器全為 reset 值（同步與非同步模組皆然）。 -/
theorem stepClock_reset_regs (m : RtlModule) (st s' : State)
    (hnd : (m.regs.map RegDecl.name).Nodup) (h : stepClock m st true = some s') :
    ∀ r ∈ m.regs, s' r.name = some ⟨r.width, r.resetVal⟩ := by
  unfold stepClock at h
  cases hc : evalCombList st m.combLogic with
  | none => simp [hc] at h
  | some Cm =>
    simp only [hc, Option.bind_some] at h
    have h2 : updateRegs Cm true m.regs Cm = some s' := h
    have hfold : updateRegs Cm true m.regs Cm = some (resetFold m.regs Cm) := by
      have key : ∀ (regs : List RegDecl) (acc : State),
          updateRegs Cm true regs acc = some (resetFold regs acc) := by
        intro regs
        induction regs with
        | nil => intro acc; rfl
        | cons q rest ih =>
          intro acc
          simp only [updateRegs, nextRegVal, if_true, Option.bind_some, resetFold, List.foldl]
          exact ih _
      exact key m.regs Cm
    rw [hfold] at h2
    cases h2
    intro r hr
    exact resetFold_get m.regs hnd Cm r hr

/-- 計數器次態：en 為真則加一。 -/
def cntNext (w : Nat) : CombExpr := muxE (var "en") (.bin .add (var "cnt") (cst (1#w))) (var "cnt")

/-- 範例：非同步 reset 的 8 位元計數器（輸出為暫存器的組合讀出）。 -/
def asyncCounterRTL (w : Nat) : RtlModule where
  name := "counter_async"
  syncReset := false
  ports := [
    { name := "en", width := 1, dir := .input },
    { name := "q",  width := w, dir := .output } ]
  combLogic := [{ target := "q", expr := var "cnt" }]
  regs := [{ name := "cnt", width := w, resetVal := 0#w, nextExpr := cntNext w }]

example : checkModule (asyncCounterRTL 8) = none := by decide

end LeanEDA.HLS
