/-
LeanEDA — 旗艦案例：Feistel 加密輪（roadmap v1.0 §10.1）

完整定理鏈（全輸入域）：
1. 數學規格：`roundP` / `invRoundP` 與可逆性定理（`bv_decide` 自動判定）。
2. RTL 精化：`feistelRTL_refine`——IR 單步語義 == 數學規格。
3. 輸出：`emitVeryl` 通過 `veryl check` + transpile。

線路：F(R, k) = R + k；輪函數 (L, R) ↦ (R, L XOR F(R, k))。
-/

import LeanEDA.HLS.DSL
import LeanEDA.HLS.Printer

namespace LeanEDA.HLS

/-! ## 數學規格（純函數黃金模型） -/

/-- 輪函數 F：模加。 -/
def F (r k : BitVec 8) : BitVec 8 := r + k

/-- 一輪 Feistel：(L, R) ↦ (R, L XOR F(R, k))。 -/
def roundP (p : BitVec 8 × BitVec 8) (k : BitVec 8) : BitVec 8 × BitVec 8 :=
  (p.2, p.1 ^^^ F p.2 k)

/-- 反輪：自逆構造。 -/
def invRoundP (p : BitVec 8 × BitVec 8) (k : BitVec 8) : BitVec 8 × BitVec 8 :=
  (p.2 ^^^ F p.1 k, p.1)

/-- 兩輪加密：先 k1 後 k2。 -/
def encrypt2 (l r k1 k2 : BitVec 8) : BitVec 8 × BitVec 8 :=
  roundP (roundP (l, r) k1) k2

/-- 兩輪解密：反序反輪（作用於密文 pair）。 -/
def decrypt2 (p : BitVec 8 × BitVec 8) (k1 k2 : BitVec 8) : BitVec 8 × BitVec 8 :=
  invRoundP (invRoundP p k2) k1

/-- 可逆性（單輪）：解密 ∘ 加密 = 恆等。bv_decide 自動判定。 -/
theorem invRound_round : ∀ (l r k : BitVec 8),
    invRoundP (roundP (l, r) k) k = (l, r) := by
  intro l r k
  simp [roundP, invRoundP, F]
  bv_decide

/-- 可逆性（兩輪）：decrypt2 ∘ encrypt2 = 恆等，對任意明文與金鑰成立。
    全輸入域證明由 bv_decide 自動完成。 -/
theorem decrypt2_encrypt2 : ∀ (l r k1 k2 : BitVec 8),
    decrypt2 (encrypt2 l r k1 k2) k1 k2 = (l, r) := by
  intro l r k1 k2
  simp [decrypt2, encrypt2, roundP, invRoundP, F]
  bv_decide

/-! ## RTL 實現（DSL 建構） -/

/-- 一輪加密的組合資料路徑：nl = r；nr = l XOR (r + k)。 -/
def feistelRound : RtlModule where
  name := "feistel_round"
  syncReset := true
  ports := [
    { name := "l", width := 8, dir := .input },
    { name := "r", width := 8, dir := .input },
    { name := "k", width := 8, dir := .input },
    { name := "nl", width := 8, dir := .output },
    { name := "nr", width := 8, dir := .output }
  ]
  combLogic := [
    { target := "nl", expr := var "r" },
    { target := "nr", expr := xorE (var "l") (addE (var "r") (var "k")) }
  ]

example : checkModule feistelRound = none := by rfl

example : emitVeryl feistelRound |>.isSome := by rfl

/-! ## RTL 精化定理 -/

/--
RTL 精化（定理鏈第 2 環）：`feistelRound` 的組合語義 == 數學規格 `roundP`，
對任意明文與金鑰成立。結合 `decrypt2_encrypt2` 即得完整鏈：
RTL 實現的可逆性由數學規格的可逆性定理保證。
-/
theorem feistelRTL_refine (st : State) (l r k : BitVec 8)
    (hl : st "l" = some ⟨8, l⟩) (hr : st "r" = some ⟨8, r⟩) (hk : st "k" = some ⟨8, k⟩) :
    ∃ st', stepClock feistelRound st false = some st' ∧
      st' "nl" = some ⟨8, (roundP (l, r) k).1⟩ ∧
      st' "nr" = some ⟨8, (roundP (l, r) k).2⟩ := by
  refine ⟨setSig (setSig st "nl" ⟨8, (roundP (l, r) k).1⟩)
    "nr" ⟨8, (roundP (l, r) k).2⟩, ?_, ?_, ?_⟩ <;>
  simp [stepClock, updateRegs, feistelRound, evalCombList, evalExpr, nextRegVal,
    asBit, setSig, xorE, addE, var, hl, hr, hk, roundP, F]

end LeanEDA.HLS
