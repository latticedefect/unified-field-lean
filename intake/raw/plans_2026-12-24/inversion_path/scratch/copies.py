#!/usr/bin/env python3
"""Quick test, not a receipt (2026-12-24; Tom: "and 4 is 32 is this the higher fractcal of the plaquesst"). n copies of
E8 glued the same way as the tree's three: blocks a_i + x with a_i in A = had(E8), x in the twisted copy, and the a_i
adding into 2E8 (for n = 3 this is the tree's (a + x, b + x, a + b + x)). Twist: the fivefold turn, KF = KA (coxE8^6)^T.
For n = 2, 3, 4, 5: rank, determinant of the form (1/4) u.u', evenness. The minimum is not computed here: the Lean
theorem gluedN_min gives norm at least 4 for every n >= 3; at n = 2 the lattice has the roots (r, r), r a root of E8.
Also: the determinant of the plain Turyn map with n blocks, (a_1, .., a_{n-1}, x) -> (a_1 + x, .., a_{n-1} + x, sum + x).
Matrices from the tree, exact integers. Run from the repository root with /usr/bin/python3."""
import re, itertools
from fractions import Fraction as F
def parse(path, name):
    text = open(path, encoding="utf-8").read()
    m = re.search(r"def %s : Matrix \(Fin 8\) \(Fin 8\) ℤ :=\s*!!\[(.*?)\]" % name, text, re.S)
    return [[int(x) for x in row.split(",")] for row in m.group(1).replace("\n", " ").split(";")]
KA = parse("Vendor/Whole/Dec14/Turyn/Turyn.lean", "KA")
rootB = parse("Vendor/Whole/Dec12/OpenaiErh/ConstructionE8.lean", "rootB")
cox = parse("Definitions/Def_RH_Lattice_E8Arithmetic.lean", "coxE8")
def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A):
    return [list(r) for r in zip(*A)]
def mpow(A, k):
    R = [[int(i == j) for j in range(len(A))] for i in range(len(A))]
    for _ in range(k):
        R = mul(R, A)
    return R
def det(A):
    A = [[F(x) for x in r] for r in A]; d = F(1)
    for c in range(len(A)):
        piv = next((r for r in range(c, len(A)) if A[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, len(A)):
            f = A[r][c] / A[c][c]
            A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d
def hnf_basis(rows):   # integer row reduction: a basis of the lattice the rows generate
    rows = [r[:] for r in rows]; basis = []; col = 0; ncol = len(rows[0])
    while rows and col < ncol:
        rows = [r for r in rows if any(r)]
        nz = [r for r in rows if r[col]]
        if not nz:
            col += 1; continue
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            p = nz[0]
            for r in nz[1:]:
                q = r[col] // p[col]
                for j in range(ncol):
                    r[j] -= q * p[j]
            nz = [r for r in nz if r[col]]
        p = nz[0]
        basis.append(p[:]); rows = [r for r in rows if r is not p and any(r)]; col += 1
    return basis
Arows = mul(KA, rootB); Frows = mul(mul(KA, T(mpow(cox, 6))), rootB); E2 = [[2 * x for x in r] for r in rootB]
Z = [0] * 8
print("the plain Turyn map with n blocks has determinant 2 - n:",
      [(n, int(det([[int(i == j or j == n - 1) for j in range(n)] for i in range(n - 1)] + [[1] * n]))) for n in range(2, 7)])
print()
print("n  rank  det of (1/4)u.u'  even")
for n in (2, 3, 4, 5):
    gens = []
    for i in range(n - 1):                      # (a at block i, -a at the last block): the a_i add to zero
        for a in Arows:
            gens.append(sum((a if j == i else ([-t for t in a] if j == n - 1 else Z) for j in range(n)), []))
    for e in E2:                                # 2e in the last block: the a_i add to 2e
        gens.append(sum((e if j == n - 1 else Z for j in range(n)), []))
    for f in Frows:                             # x in every block
        gens.append(f * n)
    B = hnf_basis(gens)
    G4 = mul(B, T(B))
    assert all(x % 4 == 0 for r in G4 for x in r)
    G = [[x // 4 for x in r] for r in G4]
    even = all(G[i][i] % 2 == 0 for i in range(len(G)))
    print(f"{n}  {len(B):<5} {int(det(G)):<17} {str(even)}")
print()
print("the 4-dimensional cube: 2^(4-k) C(4,k) faces of dimension k = 0..3:", [2 ** (4 - k) * [1, 4, 6, 4][k] for k in range(4)],
      "= 8 x", [2 ** (4 - k) * [1, 4, 6, 4][k] // 8 for k in range(4)], "(sites, links, plaquettes, cubes)")
