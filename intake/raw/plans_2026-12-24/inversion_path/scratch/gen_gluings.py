#!/usr/bin/env python3
"""Generator of the literal matrices of Vendor/Whole/Dec24/InversionPath/Gluings.lean (2026-12-24). It computes, from
the tree's KA and rootB (Turyn.lean, ConstructionE8.lean) and coxE8 (Def_RH_Lattice_E8Arithmetic.lean): the fivefold
twist KF = KA (coxE8^6)^T; the mod-2 certificate that A and its image meet in 2E8; the Gram form of the glued basis, its
inverse and its upper half; witnesses that the order-3 and order-6 parts of coxE8 are not Turyn twists. Every matrix it
prints is checked by the kernel in the Lean file; this script proves nothing.
Run from the repository root: /usr/bin/python3 intake/raw/plans_2026-12-24/inversion_path/scratch/gen_gluings.py > .../gen_gluings.out"""
import re
from fractions import Fraction as F

def parse(path, name):
    text = open(path, encoding="utf-8").read()
    m = re.search(r"def %s : Matrix \(Fin 8\) \(Fin 8\) ℤ :=\s*!!\[(.*?)\]" % name, text, re.S)
    return [[int(x) for x in row.split(",")] for row in m.group(1).replace("\n", " ").split(";")]
E8 = [[2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0, 0],
      [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, 2]]
KA = parse("Vendor/Whole/Dec14/Turyn/Turyn.lean", "KA")
rootB = parse("Vendor/Whole/Dec12/OpenaiErh/ConstructionE8.lean", "rootB")
cox = parse("Definitions/Def_RH_Lattice_E8Arithmetic.lean", "coxE8")
n = 8
I = lambda k: [[int(i == j) for j in range(k)] for i in range(k)]
def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A):
    return [list(r) for r in zip(*A)]
def mpow(A, k):
    R = I(len(A))
    for _ in range(k):
        R = mul(R, A)
    return R
def smul(c, A):
    return [[c * x for x in r] for r in A]
def inv(A):
    k = len(A); M = [[F(x) for x in r] + [F(int(i == j)) for j in range(k)] for i, r in enumerate(A)]
    for c in range(k):
        piv = next(r for r in range(c, k) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(k):
            if r != c:
                M[r] = [a - M[r][c] * b for a, b in zip(M[r], M[c])]
    return [r[k:] for r in M]
def lean(name, A, doc):
    k = len(A)
    rows = ";\n     ".join(", ".join(str(x) for x in r) for r in A)
    return f"/-- {doc} -/\ndef {name} : Matrix (Fin {k}) (Fin {len(A[0])}) ℤ :=\n  !![{rows}]\n"

def twist(k):
    return mul(KA, T(mpow(cox, k)))
KF = twist(6)
assert mul(mul(KF, E8), T(KF)) == smul(2, E8)

# mod-2 projector onto the row space of KA along that of KF
def basis2(rows):
    out = []
    for r in rows:
        v = [x % 2 for x in r]
        for b in out:
            p = next(i for i, x in enumerate(b) if x)
            if v[p]:
                v = [(x + y) % 2 for x, y in zip(v, b)]
        if any(v):
            out.append(v)
    return out
def cert(K):
    R = basis2(KA) + basis2(K)
    assert len(basis2(KA)) == 4 and len(basis2(R)) == 8
    Ri = [[int(x) for x in r] for r in inv(R)]          # inverse over Q, then reduce: det R is odd
    Rinv = [[F(x) for x in r] for r in inv(R)]
    det_odd = all(x.denominator % 2 == 1 for r in Rinv for x in r)
    assert det_odd
    Rinv2 = [[(x.numerator * pow(x.denominator, -1, 2)) % 2 for x in r] for r in Rinv]
    D = [[int(i == j and i < 4) for j in range(8)] for i in range(8)]
    M = [[x % 2 for x in r] for r in mul(mul(Rinv2, D), R)]
    RA = [[(a - b) for a, b in zip(r, s)] for r, s in zip(mul(KA, M), KA)]
    RK = mul(K, M)
    assert all(x % 2 == 0 for r in RA for x in r) and all(x % 2 == 0 for r in RK for x in r)
    return M, [[x // 2 for x in r] for r in RA], [[x // 2 for x in r] for r in RK]
M, RA, RF = cert(KF)
assert mul(KA, M) == [[a + 2 * b for a, b in zip(r, s)] for r, s in zip(KA, RA)] and mul(KF, M) == smul(2, RF)

# the glued basis (A_i, 0, A_i), (0, A_i, A_i), (F_i, F_i, F_i) and its Gram form
Arows, Frows = mul(KA, rootB), mul(KF, rootB)
Z = [0] * 8
B = [a + Z + a for a in Arows] + [Z + a + a for a in Arows] + [f + f + f for f in Frows]
G4 = mul(B, T(B))
assert all(x % 4 == 0 for r in G4 for x in r)
G = [[x // 4 for x in r] for r in G4]
Gi = inv(G)
assert all(x.denominator == 1 for r in Gi for x in r)
Gi = [[int(x) for x in r] for r in Gi]
assert all(G[i][i] % 2 == 0 for i in range(24))
U = [[(G[i][i] // 2 if i == j else (G[i][j] if i < j else 0)) for j in range(24)] for i in range(24)]

# witnesses that a twist K is not a Turyn twist: c KA = d K over Z with an odd entry
def witness(K):
    rowsA, rowsK = [[x % 2 for x in r] for r in KA], [[x % 2 for x in r] for r in K]
    for mask in range(1, 1 << 16):
        c0 = [mask >> i & 1 for i in range(8)]; d0 = [mask >> (8 + i) & 1 for i in range(8)]
        u = [sum(c0[i] * rowsA[i][j] for i in range(8)) % 2 for j in range(8)]
        w = [sum(d0[i] * rowsK[i][j] for i in range(8)) % 2 for j in range(8)]
        if any(u) and u == w:
            vA = [sum(c0[i] * KA[i][j] for i in range(8)) for j in range(8)]
            vK = [sum(d0[i] * K[i][j] for i in range(8)) for j in range(8)]
            z = [(a - b) // 2 for a, b in zip(vA, vK)]
            zKA = [sum(z[i] * KA[i][j] for i in range(8)) for j in range(8)]
            c = [a - b for a, b in zip(c0, zKA)]
            v = [sum(c[i] * KA[i][j] for i in range(8)) for j in range(8)]
            assert v == vK and any(x % 2 for x in v)
            return c, d0, next(i for i, x in enumerate(v) if x % 2)
    return None
w3, w6 = witness(twist(10)), witness(twist(5))
assert witness(KF) is None

print(lean("KF", KF, "The doubling followed by the fivefold turn, in the coordinates of `rootB`: `KA (C⁶)ᵀ` (`KF_eq`)."))
print(lean("certMF", M, "Certificate for `A ∩ C⁶(A) = 2E8`: mod 2, `certMF` fixes the rows of `KA` and kills those of `KF`."))
print(lean("certRAF", RA, "`KA certMF = KA + 2 certRAF`."))
print(lean("certRF", RF, "`KF certMF = 2 certRF`."))
print(lean("gluedG", G, "The Gram form of the basis of the lattice glued by the fivefold turn: a quarter of its dot products."))
print(lean("gluedGinv", Gi, "The inverse of `gluedG`."))
print(lean("gluedU", U, "The upper half of `gluedG`: `gluedG = gluedU + gluedUᵀ`."))
print("WITNESS3", w3)
print("WITNESS6", w6)
