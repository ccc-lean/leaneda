/-
LeanEDA / HLS — 參數化管線的填充定理（roadmap §2.8 Q4，承接 §3.5）

`pipeNStep` 的閉式：一拍後，管線內容 = 新輸入 ++ 舊內容去掉最末級（即 `(x :: ss).take N`）。
由此得到串流形式的定理 `pipeN_fold_eq`：任意輸入串流餵入後，各級內容為「最近 N 筆輸入（新者在前）」，
因此 N 筆 valid 輸入後全級皆 valid（`pipeN_fill`）。
-/

import LeanEDA.HLS.Param

namespace LeanEDA.HLS

/-- 輸入項目轉為級暫存器。 -/
def stageOf {w : Nat} (p : Bool × BitVec w) : RegStage w := { v := p.1, d := p.2 }

/-- 單步閉式：新級 ++ 舊級去掉最末（長度保持）。 -/
theorem pipeNStep_take {w : Nat} (b : Bool) (d : BitVec w) (ss : List (RegStage w)) :
    pipeNStep b d ss = ({ v := b, d := d } :: ss).take ss.length := by
  induction ss generalizing b d with
  | nil => simp [pipeNStep]
  | cons s rest ih =>
    obtain ⟨sv, sd⟩ := s
    simp only [pipeNStep, List.length_cons]
    rw [ih sv sd, List.take_succ_cons]

/-- 串流閉式：餵入 ins 後，管線內容 = 最近的輸入（新者在前）接上舊內容，截為 N 級。 -/
theorem pipeNFold_eq {w : Nat} (ins : List (Bool × BitVec w)) :
    ∀ (ss : List (RegStage w)),
      pipeNFold ins ss = ((ins.map stageOf).reverse ++ ss).take ss.length := by
  induction ins with
  | nil => intro ss; simp [pipeNFold]
  | cons x xs ih =>
    intro ss
    unfold pipeNFold at *
    rw [List.foldl_cons]
    have hstep : pipeNStep x.1 x.2 ss = ({ v := x.1, d := x.2 } :: ss).take ss.length :=
      pipeNStep_take x.1 x.2 ss
    rw [hstep]
    rw [ih]
    simp only [List.length_take, List.length_cons]
    have hmin : min ss.length (ss.length + 1) = ss.length := by omega
    rw [hmin]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.take_append, List.take_append, List.take_take]
    simp only [List.length_append, List.length_reverse, List.length_map]
    congr 2
    omega

/-- 串流形式（§3.5）：餵入至少 N 筆後，各級內容恰為最近 N 筆輸入（新者在前）。 -/
theorem pipeN_stream {w : Nat} (N : Nat) (ss : List (RegStage w)) (hlen : ss.length = N)
    (ins : List (Bool × BitVec w)) (hN : N ≤ ins.length) :
    pipeNFold ins ss = ((ins.map stageOf).reverse).take N := by
  rw [pipeNFold_eq, hlen, List.take_append_of_le_length]
  · simp only [List.length_reverse, List.length_map]
    exact hN

/--
參數化填充定理（§3.5）：全空（或任意）N 級管線，餵入至少 N 筆皆 valid 的輸入後，全部 N 級皆 valid。
-/
theorem pipeN_fill {w : Nat} (N : Nat) (ss : List (RegStage w)) (hlen : ss.length = N)
    (ins : List (Bool × BitVec w)) (hN : N ≤ ins.length) (hall : ∀ p ∈ ins, p.1 = true) :
    ∀ s ∈ pipeNFold ins ss, s.v = true := by
  intro s hs
  rw [pipeN_stream N ss hlen ins hN] at hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_mem_take hs))
  exact hall p hp

/--
串流式 N 級延遲定理（roadmap §3.2）：餵入 L ≥ N 筆後，末級內容 == 第 L-N 筆輸入（即延遲 N 拍）。
-/
theorem pipeN_delay {w : Nat} (N : Nat) (ss : List (RegStage w)) (hlen : ss.length = N)
    (ins : List (Bool × BitVec w)) (hN : N ≤ ins.length) (hpos : 1 ≤ N) (dflt : RegStage w) :
    (pipeNFold ins ss).getD (N - 1) dflt = stageOf (ins.getD (ins.length - N) (false, 0#w)) := by
  rw [pipeN_stream N ss hlen ins hN]
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]
  rw [List.getElem?_reverse (by simp only [List.length_map]; omega)]
  simp only [List.length_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  have hidx : ins.length - 1 - (N - 1) = ins.length - N := by omega
  rw [hidx]
  have hlt : ins.length - N < ins.length := by omega
  simp [List.getElem?_eq_getElem hlt]

end LeanEDA.HLS
