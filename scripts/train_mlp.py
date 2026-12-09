#!/usr/bin/env python3
"""訓練並量化一個小型 MLP（roadmap3.x v3.4.0），輸出 Lean 資料檔。

資料：本腳本自行產生的合成資料（三個類別、四個特徵，特徵為 0..7 的整數），不下載任何外部資料集。
模型：4 → 6（ReLU）→ 3，以 numpy 做全批次梯度下降（softmax 交叉熵）。
量化：權重縮放到 [-7, 7] 的整數；偏置以對應的累積尺度量化。argmax 對正的縮放不變，
      因此整數推論的分類結果可與浮點推論比較。
輸出：LeanEDA/HLS/Examples/MlpData.lean（16 位元二補數常數、測試集、Python 端的整數推論結果）。

用法：python3 scripts/train_mlp.py
"""
import pathlib

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "LeanEDA" / "HLS" / "Examples" / "MlpData.lean"
W_BITS = 16
QMAX = 7

rng = np.random.default_rng(20261209)


def make_data(n_per_class):
    centers = np.array([[1.5, 1.5, 5.5, 2.0], [5.5, 2.0, 1.5, 5.0], [3.5, 5.5, 3.5, 1.0]])
    xs, ys = [], []
    for c, ctr in enumerate(centers):
        pts = np.rint(ctr + rng.normal(0.0, 1.1, size=(n_per_class, 4)))
        xs.append(np.clip(pts, 0, 7))
        ys.append(np.full(n_per_class, c))
    x = np.concatenate(xs).astype(np.int64)
    y = np.concatenate(ys)
    perm = rng.permutation(len(y))
    return x[perm], y[perm]


def train(x, y, hidden=6, classes=3, epochs=3000, lr=0.05):
    w1 = rng.normal(0, 0.5, size=(4, hidden))
    b1 = np.zeros(hidden)
    w2 = rng.normal(0, 0.5, size=(hidden, classes))
    b2 = np.zeros(classes)
    xf = x.astype(np.float64) / 7.0
    onehot = np.eye(classes)[y]
    for _ in range(epochs):
        h_pre = xf @ w1 + b1
        h = np.maximum(h_pre, 0)
        logits = h @ w2 + b2
        logits -= logits.max(axis=1, keepdims=True)
        p = np.exp(logits)
        p /= p.sum(axis=1, keepdims=True)
        g = (p - onehot) / len(y)
        gw2 = h.T @ g
        gb2 = g.sum(axis=0)
        gh = g @ w2.T * (h_pre > 0)
        gw1 = xf.T @ gh
        gb1 = gh.sum(axis=0)
        w1 -= lr * 20 * gw1
        b1 -= lr * 20 * gb1
        w2 -= lr * 20 * gw2
        b2 -= lr * 20 * gb2
    # 把輸入的 1/7 縮放併入第一層，使模型直接吃 0..7 的整數特徵
    return w1 / 7.0, b1, w2, b2


def float_predict(params, x):
    w1, b1, w2, b2 = params
    h = np.maximum(x @ w1 + b1, 0)
    return np.argmax(h @ w2 + b2, axis=1)


def quantize(params):
    w1, b1, w2, b2 = params
    a1 = QMAX / np.abs(w1).max()
    a2 = QMAX / np.abs(w2).max()
    w1q = np.rint(w1 * a1).astype(np.int64)
    b1q = np.rint(b1 * a1).astype(np.int64)
    w2q = np.rint(w2 * a2).astype(np.int64)
    b2q = np.rint(b2 * a1 * a2).astype(np.int64)
    return w1q, b1q, w2q, b2q


def int_forward(q, x):
    w1q, b1q, w2q, b2q = q
    h = np.maximum(x @ w1q + b1q, 0)
    return h, h @ w2q + b2q


def bv(v):
    return f"BitVec.ofInt {W_BITS} ({int(v)})"


def lean_list(vals, per_line=8):
    items = [bv(v) for v in vals]
    lines = [", ".join(items[i:i + per_line]) for i in range(0, len(items), per_line)]
    return "[" + ",\n    ".join(lines) + "]"


def main():
    xtr, ytr = make_data(100)
    xte, yte = make_data(30)
    params = train(xtr, ytr)
    facc_tr = (float_predict(params, xtr) == ytr).mean()
    facc_te = (float_predict(params, xte) == yte).mean()
    q = quantize(params)
    h_tr, lg_tr = int_forward(q, xtr)
    h_te, lg_te = int_forward(q, xte)
    qacc_te = (np.argmax(lg_te, axis=1) == yte).mean()
    bound = 2 ** (W_BITS - 1)
    peak = max(np.abs(lg_tr).max(), np.abs(lg_te).max(), h_tr.max(), h_te.max(),
               np.abs(xte @ q[0] + q[1]).max())
    # 最壞情況的界：輸入 ≤ 7，權重 ≤ 7
    worst_h = 4 * 7 * QMAX + np.abs(q[1]).max()
    worst_out = 6 * worst_h * QMAX + np.abs(q[3]).max()
    print(f"float acc: train {facc_tr:.3f}, test {facc_te:.3f}")
    print(f"int   acc: test {qacc_te:.3f}")
    print(f"peak |value| on data: {peak}; worst-case bound: {worst_out} (limit {bound - 1})")
    assert worst_out < bound, "16 位元可能溢位"

    w1q, b1q, w2q, b2q = q
    pred_te = np.argmax(lg_te, axis=1)
    test_x = ",\n  ".join("[" + ", ".join(f"{int(v)}" for v in row) + "]" for row in xte)
    text = f'''/-
LeanEDA / HLS — 量化 MLP 的資料（由 scripts/train_mlp.py 產生，請勿手動修改）

合成資料（三類、四個特徵、0..7 的整數），模型 4 → 6（ReLU）→ 3，權重量化至 [-7, 7]。
浮點準確率：訓練 {facc_tr:.3f}、測試 {facc_te:.3f}；整數推論的測試準確率：{qacc_te:.3f}。
最壞情況的中間值界：{worst_out}（16 位元有號上限 {bound - 1}），因此 16 位元模運算不會溢位。
-/

namespace LeanEDA.HLS.Mlp

/-- 第一層權重（4×6，row-major）。 -/
def w1 : List (BitVec {W_BITS}) :=
  {lean_list(w1q.flatten(), 6)}

/-- 第一層偏置（1×6）。 -/
def b1 : List (BitVec {W_BITS}) :=
  {lean_list(b1q, 6)}

/-- 第二層權重（6×3，row-major）。 -/
def w2 : List (BitVec {W_BITS}) :=
  {lean_list(w2q.flatten(), 3)}

/-- 第二層偏置（1×3）。 -/
def b2 : List (BitVec {W_BITS}) :=
  {lean_list(b2q, 3)}

/-- 測試集特徵（每列 4 個 0..7 的整數）。 -/
def testX : List (List Nat) := [
  {test_x}]

/-- 測試集標籤。 -/
def testY : List Nat := [{", ".join(str(int(v)) for v in yte)}]

/-- Python 端整數推論的預測（供交叉比對）。 -/
def pyPred : List Nat := [{", ".join(str(int(v)) for v in pred_te)}]

end LeanEDA.HLS.Mlp
'''
    OUT.write_text(text, encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
