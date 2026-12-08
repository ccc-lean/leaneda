/-
LeanEDA / HLS — 範例：模組層級（roadmap v0.2 / v1.1）

- counter8Top：以 counter8 為子模組的 wrapper（單層 flattenModule）。
- top2：巢狀層級（flattenDeep，roadmap v1.1 §1.2）。
層級語義 == 扁平化後的語義（structural：扁平化結果逐項相等，
全部為具體計算，以 rfl / decide 驗證）。
-/

import LeanEDA.HLS.Examples.Counter
import LeanEDA.HLS.Hierarchy
import LeanEDA.HLS.HierarchyCorr

namespace LeanEDA.HLS

def lib : List RtlModule := [counter8]

/-- counter8 的扁平化結果（供對照）。 -/
def counter8Flat : RtlModule :=
  { counter8 with insts := [] }

/-- counter8Top：wrapper 模組，en / cnt_out 直接連到子模組同名埠。 -/
def counter8Top : RtlModule where
  name := "counter8_top"
  syncReset := true
  ports := counter8.ports
  insts := [
    { instName := "u0"
      childName := "counter8"
      conns := [("en", "en"), ("cnt_out", "cnt_out")] }
  ]

/-- 扁平化成功且結果良構。 -/
example : (flattenModule lib counter8Top).isSome := by rfl

example : checkModule (flattenModule lib counter8Top).get! = none := by rfl

/-- 層級語義 == 扁平模組語義（扁平化結構相等的直接推論）。 -/
theorem counter8Top_sem (flat : RtlModule) (hflat : flattenModule lib counter8Top = some flat)
    (st : State) (rst : Bool) :
    stepClockH lib counter8Top st rst = stepClock flat st rst := by
  rw [stepClockH, hflat]
  rfl

/-- 非扁平子模組被拒絕（fail-safe）。 -/
example : (flattenModule lib { counter8Top with
    insts := [{ instName := "u1", childName := "counter8_top", conns := [] }] }).isNone := by
  rfl

/-- 未連線埠造成良構失敗（fail-safe）。 -/
example : (checkModule
    (flattenModule lib { counter8Top with
      insts := [{ instName := "u0", childName := "counter8", conns := [("en", "en")] }] }
    ).get!).isNone := by
  rfl

/-! ## 巢狀層級（roadmap v1.1 §1.2：flattenDeep） -/

def mid : RtlModule where
  name := "mid"
  syncReset := true
  ports := counter8.ports
  insts := [
    { instName := "u0", childName := "counter8",
      conns := [("en", "en"), ("cnt_out", "cnt_out")] }
  ]

def lib2 : List RtlModule := [counter8, mid]

def top2 : RtlModule where
  name := "top2"
  syncReset := true
  ports := counter8.ports
  insts := [
    { instName := "um", childName := "mid",
      conns := [("en", "en"), ("cnt_out", "cnt_out")] }
  ]

/-- 巢狀扁平化成功且結果良構。 -/
example : (flattenDeep lib2 5 top2).isSome := by rfl
example : checkModule (flattenDeep lib2 5 top2).get! = none := by rfl

/-- 環偵測：self-reference 與 fuel 不足皆 fail-safe（`none`）。 -/
example : (flattenDeep [top2] 5 top2).isNone := by rfl
example : (flattenDeep lib2 1 top2).isNone := by rfl

/-- 巢狀層級語義 == 扁平模組語義。 -/
theorem top2_sem (flat : RtlModule) (hflat : flattenDeep lib2 5 top2 = some flat)
    (st : State) (rst : Bool) :
    stepClockHD lib2 5 top2 st rst = stepClock flat st rst := by
  rw [stepClockHD, hflat]
  rfl

end LeanEDA.HLS

/-! ## 負向測試（roadmap v1.4 P0-1：層級扁平化的 fail-safe） -/

namespace LeanEDA.HLS

/-- 負向 1：子模組輸入 `en` 未連線 → 扁平化後的 `u0_en` 未定義，必須被 checkModule 拒絕（精確錯誤見下）。 -/
def counter8TopUnconnected : RtlModule where
  name := "counter8_top_unconnected"
  syncReset := true
  ports := counter8.ports
  insts := [
    { instName := "u0"
      childName := "counter8"
      conns := [("cnt_out", "cnt_out")] }
  ]

example : (flattenModule lib counter8TopUnconnected).isSome = true := by rfl
/-- 未連線埠經扁平化後以 regWidthMismatch 被拒絕（u0_cnt 的 enable 讀取未定義的 u0_en）。 -/
example : (flattenModule lib counter8TopUnconnected).bind checkModule
    = some (.regWidthMismatch "u0_cnt") := by decide

/-- 負向 2：父層已存在 `u0_cnt`（與子模組內部暫存器前綴化後同名）→ 名稱衝突必須被偵測。 -/
def counter8TopCollide : RtlModule where
  name := "counter8_top_collide"
  syncReset := true
  ports := counter8.ports
  regs := [ { name := "u0_cnt", width := 8, resetVal := 0#8, nextExpr := .const 8 0#8 } ]
  insts := [
    { instName := "u0"
      childName := "counter8"
      conns := [("en", "en"), ("cnt_out", "cnt_out")] }
  ]

example : (flattenModule lib counter8TopCollide).bind checkModule = some (.nameConflict "u0_cnt") := by
  decide

/-! ## counter8Top 的扁平化保持單步語義（roadmap §2.7 P0-1b 的具體實例） -/

/-- counter8Top 的實例連線（與 counter8Top 相同）。 -/
def u0inst : ModuleInst :=
  { instName := "u0", childName := "counter8", conns := [("en", "en"), ("cnt_out", "cnt_out")] }

theorem pre_inj (x y : String) (h : "u0" ++ "_" ++ x = "u0" ++ "_" ++ y) : x = y := by
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  have h2 := List.append_cancel_left h'
  exact String.toList_inj.1 h2

theorem pre_ne (x : String) (c : String) (hc : c = "en" ∨ c = "cnt_out") : c ≠ "u0" ++ "_" ++ x := by
  intro h
  rcases hc with rfl | rfl <;>
    (have h' := congrArg String.toList h; simp [String.toList_append] at h')

theorem u0_rename (a : SigId) : renameSig u0inst a =
    (if a = "en" then "en" else if a = "cnt_out" then "cnt_out" else "u0" ++ "_" ++ a) := by
  unfold renameSig connLookup
  simp only [u0inst, List.lookup]
  by_cases h1 : a = "en"
  · subst h1; simp
  · have e1 : (a == "en") = false := by simpa using h1
    by_cases h2 : a = "cnt_out"
    · subst h2; simp
    · have e2 : (a == "cnt_out") = false := by simpa using h2
      simp [e1, e2, h1, h2]

theorem u0_inj : ∀ a b, renameSig u0inst a = renameSig u0inst b → a = b := by
  intro a b h
  rw [u0_rename, u0_rename] at h
  by_cases h1 : a = "en" <;> by_cases h2 : a = "cnt_out" <;>
    by_cases h3 : b = "en" <;> by_cases h4 : b = "cnt_out" <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false, if_true, if_false] at h <;>
    first
    | exact h1.trans h3.symm
    | exact h2.trans h4.symm
    | exact pre_inj _ _ h
    | exact absurd h (by decide)
    | exact absurd h (pre_ne b "en" (Or.inl rfl))
    | exact absurd h (pre_ne b "cnt_out" (Or.inr rfl))
    | exact absurd h.symm (pre_ne a "en" (Or.inl rfl))
    | exact absurd h.symm (pre_ne a "cnt_out" (Or.inr rfl))

/--
counter8Top 經 flattenModule 扁平化後，單步語義與子模組 counter8 完全對應
（扁平成功 ⟺ 子模組成功，且結果在重新命名下一致）。
-/
theorem counter8Top_flat_correct (flat : RtlModule) (hflat : flattenModule lib counter8Top = some flat)
    (st : State) (rst : Bool) :
    (∀ st', stepClock flat st rst = some st' →
      ∃ C', stepClock counter8 (cstOf u0inst st) rst = some C' ∧ Rel u0inst st' C') ∧
    (∀ C', stepClock counter8 (cstOf u0inst st) rst = some C' →
      ∃ st', stepClock flat st rst = some st' ∧ Rel u0inst st' C') := by
  have hf := flattenModule_single lib counter8Top counter8 u0inst rfl rfl rfl
  rw [hf] at hflat
  cases hflat
  exact addInst_stepClock_iff { counter8Top with insts := [] } counter8 u0inst rfl rfl u0_inj st rst

end LeanEDA.HLS
