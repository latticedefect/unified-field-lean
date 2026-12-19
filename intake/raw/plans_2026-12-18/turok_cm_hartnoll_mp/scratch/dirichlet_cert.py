# Generator of the integer certificates of RH.DirichletCells (Vendor/Whole/Dec18/TurokCmHartnollMp/DirichletCells.lean).
# For a cell c of B = brandt167:
#   fixed cell:   N = [e_c, e_c B, ..., e_c B^12, gold1, gold2]   (15 x 15)
#   swapped cell: N = [e_c, e_c B, ..., e_c B^14]                 (15 x 15)
# and L = d N^{-1} with d the least positive integer making L integral, so L N = d.
# Run: /usr/bin/python3 dirichlet_cert.py > dirichlet_cert.out   (prints the Lean definitions)
from fractions import Fraction
from math import gcd
B = [[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],
     [0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],[0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
     [0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],
     [0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
     [0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],[0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]]
n = 15
g1 = [0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0]
g2 = [0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0]
swapped = [4, 6, 7, 8]
def rowmul(r, M): return [sum(r[i]*M[i][j] for i in range(n)) for j in range(n)]
def inverse(M):
    m = len(M); A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(m)] for i, r in enumerate(M)]
    for c in range(m):
        p = next(i for i in range(c, m) if A[i][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x/piv for x in A[c]]
        for i in range(m):
            if i != c and A[i][c] != 0:
                f = A[i][c]; A[i] = [a - f*b for a, b in zip(A[i], A[c])]
    return [r[m:] for r in A]
def lean(name, M, doc):
    rows = ";\n  ".join(", ".join(str(x) for x in r) for r in M)
    return f"/-- {doc} -/\ndef {name} : Matrix (Fin 15) (Fin 15) ℤ := !![{rows}]\n"
out = []; summary = []
for c in range(n):
    r = [int(j == c) for j in range(n)]; K = []
    for k in range(15):
        K.append(r); r = rowmul(r, B)
    N = K if c in swapped else K[:13] + [g1, g2]
    inv = inverse(N)
    d = 1
    for row in inv:
        for x in row: d = d*x.denominator//gcd(d, x.denominator)
    L = [[int(x*d) for x in row] for row in inv]
    # check L N = d
    for i in range(n):
        for j in range(n):
            assert sum(L[i][k]*N[k][j] for k in range(n)) == (d if i == j else 0)
    if c not in swapped:
        assert all(2*L[i][13] == d*g1[i] and 2*L[i][14] == d*g2[i] for i in range(n))
    kind = "swapped" if c in swapped else "fixed"
    out.append(lean(f"kry{c}", N, f"The rows `e_{c} Bᵏ`" + ("" if c in swapped else ", `k ≤ 12`, then `gold1`, `gold2`") + f" (cell {c}, {kind})."))
    out.append(lean(f"inv{c}", L, f"`inv{c} * kry{c} = {d}`."))
    summary.append((c, kind, d, max(abs(x) for r in L for x in r), max(abs(x) for r in N for x in r)))
print("\n".join(out))
import sys
for s in summary: print("--", s, file=sys.stderr)
