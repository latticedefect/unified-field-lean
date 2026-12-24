#!/usr/bin/env python3
"""Quick test, not a receipt (2026-12-24; Tom: "Test whether the tower's fifth-root gluing is the Turyn twist, in Lean").
The tree's Turyn lattice (Vendor/Whole/Dec14/Turyn/Turyn.lean, section 8) glues three copies of E8 by
(a, b, x) -> (a + x, b + x, a + b + x), a, b in A = had(E8), x in B = w(A), and its proof uses of the twist w only that
w is an isometry of E8 and that A and w(A) meet in 2 E8. In the coordinates of rootB, A has the matrix KA and a twist g
(acting on rows, as the tree's sRefl) gives KA g. Mod 2, A/2E8 is the row space of KA (dimension 4), and
A meets g(A) in 2E8 exactly when the row spaces of KA and KA g meet in 0, i.e. the stacked matrix has rank 8.
Tested here: the tree's own twist s0 s1 s3 s5; every power C^k of the Coxeter element C = s0 s1 ... s7 (order 30);
in particular the fivefold turn C^6, the order-3 part C^10 and the order-6 part C^5.
Matrices: E8 = Mathlib's CartanMatrix.E8 (the tree's cartanE8), KA read from Turyn.lean. Exact integers.
Run from the repository root: /usr/bin/python3 intake/raw/plans_2026-12-24/inversion_path/scratch/turyn_twist.py"""
import re
from fractions import Fraction as F

E8 = [[2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0, 0],
      [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, 2]]
text = open("Vendor/Whole/Dec14/Turyn/Turyn.lean", encoding="utf-8").read()
def mat(name):
    m = re.search(r"def %s : Matrix \(Fin 8\) \(Fin 8\) ℤ :=\s*!!\[(.*?)\]" % name, text, re.S)
    return [[int(x) for x in row.split(",")] for row in m.group(1).replace("\n", " ").split(";")]
KA, KB = mat("KA"), mat("KB")
I8 = [[int(i == j) for j in range(8)] for i in range(8)]
def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A):
    return [list(r) for r in zip(*A)]
def sRefl(i):   # the tree's: 1 - (the matrix whose column i is column i of E8)
    return [[I8[j][k] - (E8[j][i] if k == i else 0) for k in range(8)] for j in range(8)]
def rank2(rows):
    rows = [sum((x % 2) << c for c, x in enumerate(r)) for r in rows]
    rk = 0
    for c in range(8):
        i = next((t for t, r in enumerate(rows) if r >> c & 1), None)
        if i is None:
            continue
        piv = rows.pop(i)
        rows = [r ^ piv if r >> c & 1 else r for r in rows]
        rk += 1
    return rk

w = mul(mul(mul(sRefl(0), sRefl(1)), sRefl(3)), sRefl(5))
print("the tree's twist w = s0 s1 s3 s5: KB = KA w:", KB == mul(KA, w), "; w w = 1:", mul(w, w) == I8,
      "; rank mod 2 of KA:", rank2(KA), "; of [KA; KA w]:", rank2(KA + mul(KA, w)))
C = I8
for i in range(8):
    C = mul(C, sRefl(i))
P = [I8]
for k in range(1, 31):
    P.append(mul(P[-1], C))
order = next(k for k in range(1, 31) if P[k] == I8)
phi5 = [[sum(P[6 * t][i][j] for t in range(5)) for j in range(8)] for i in range(8)]
print("C = s0 s1 ... s7: order", order, "; 1 + C^6 + C^12 + C^18 + C^24 = 0:", all(x == 0 for r in phi5 for x in r),
      "; C isometry (C E8 C^T = E8):", mul(mul(C, E8), T(C)) == E8)
cox_text = open("Definitions/Def_RH_Lattice_E8Arithmetic.lean", encoding="utf-8").read()
m = re.search(r"def coxE8 : Matrix \(Fin 8\) \(Fin 8\) ℤ := !!\[(.*?)\]", cox_text, re.S)
coxE8 = [[int(x) for x in row.split(",")] for row in m.group(1).replace("\n", " ").split(";")]
rel = [name for name, X in (("C", C), ("C^T", T(C)), ("C^-1", P[29]), ("(C^-1)^T", T(P[29]))) if X == coxE8]
print("the tree's coxE8 (E8Arithmetic) equals:", rel if rel else "none of C, C^T, C^-1, (C^-1)^T for this order of the reflections")
print()
print("k   order of C^k   rank mod 2 of [KA; KA C^k]   A meets C^k(A) in 2E8")
good = []
for k in range(1, 30):
    o = next(t for t in range(1, 31) if P[(k * t) % 30] == I8)
    r = rank2(KA + mul(KA, P[k]))
    if r == 8:
        good.append(k)
    print(f"{k:<3} {o:<14} {r:<28} {r == 8}")
print()
print("powers of C that can serve as the Turyn twist:", good)
print("the fivefold turn C^6:", 6 in good, "; its powers C^12, C^18, C^24:", [k in good for k in (12, 18, 24)],
      "; the order-3 part C^10, C^20:", [k in good for k in (10, 20)], "; the order-6 part C^5, C^25:", [k in good for k in (5, 25)],
      "; C^15 = -1:", 15 in good)
