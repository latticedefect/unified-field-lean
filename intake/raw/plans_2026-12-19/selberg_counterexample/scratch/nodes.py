#!/usr/bin/env python3
"""Quick test, not a receipt (2026-12-24; Tom: "Compare the nodes n^(1/25)/N^2 with the E8 shells and a cut-and-project
set"). The paper's nodes are r_n = n^(1/25)/N^2 for the n with a(n) != 0; below Y = N^25 these are n = k^25 (k < N,
coefficient 1) and n = p k^25 (p one of the N^9 primes just above N^16, coefficient -1) (its Proposition 5.2). Compared
with: the E8 lattice's shells (radius^2 = 2m), the tree's fold of E8 (coxE8, goldE8 of
Definitions/Def_RH_Lattice_E8Arithmetic.lean, read from that file), and a one-dimensional cut-and-project set (the
Fibonacci chain). Exact integer arithmetic for the matrices; 50-digit decimals for the radii.
Run from the repository root: /usr/bin/python3 intake/raw/plans_2026-12-19/selberg_counterexample/scratch/nodes.py"""
import re, itertools
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
getcontext().prec = 50

def root25(n):
    return D(n) ** (D(1) / D(25))

def primes_between(lo, hi):
    sieve = bytearray([1]) * (hi - lo + 1)
    r = int(hi ** 0.5) + 1
    small = bytearray([1]) * (r + 1)
    for i in range(2, r + 1):
        if small[i]:
            for j in range(i * i, r + 1, i):
                small[j] = 0
            for j in range(max(i * i, (lo + i - 1) // i * i), hi + 1, i):
                sieve[j - lo] = 0
    return [lo + i for i in range(len(sieve)) if sieve[i] and lo + i > 1]

print("A. the paper's nodes below Y = N^25 (R = 1/N), in units of h = 1/N^2")
for N in (2, 3):
    Y = N ** 25
    hi = N ** 16 + int(D(N) ** (D(64) / D(5)))
    block = primes_between(N ** 16 + 1, hi)[: N ** 9]
    assert len(block) == N ** 9
    base = [(D(k), ("k", k)) for k in range(1, N)]
    blk = [(root25(p) * k, ("p", p, k)) for p in block for k in range(1, N) if p * k ** 25 < Y]
    nodes = sorted(base + blk)
    gaps = [nodes[i + 1][0] - nodes[i][0] for i in range(len(nodes) - 1)]
    dist = len({g.quantize(D(10) ** -30) for g in gaps})
    print(f"  N = {N}: {len(base)} nodes k (k < N), {len(blk)} nodes p^(1/25) k; block primes {block[0]}..{block[-1]}")
    print(f"     block nodes lie in [{min(x for x, _ in blk):.12f}, {max(x for x, _ in blk):.12f}] h; N^(16/25) = {D(N) ** (D(16) / D(25)):.12f}")
    print(f"     smallest gap {min(gaps):.3e} h, largest {max(gaps):.6f} h, distinct gap lengths {dist} of {len(gaps)}")

print()
print("B. two progressions of nodes, k h and p^(1/25) k h (p the first block prime of N = 2): closest approach for k <= K")
p = primes_between(2 ** 16 + 1, 2 ** 16 + 200)[0]
xi = root25(p)
best = (D(1), 0, 0)
for K in (10, 100, 1000, 10000, 65536):
    for k in range(best[1] + 1 if best[1] else 1, K + 1):
        y = xi * k
        j = int(y.to_integral_value())
        d = abs(y - j)
        if d < best[0]:
            best = (d, k, j)
    print(f"  K = {K:>6}: |k p^(1/25) - j| = {best[0]:.3e} at k = {best[1]}, j = {best[2]}   (Dirichlet's bound 1/(K+1) = {1 / (K + 1):.3e})")

print()
print("C. against the E8 shells (radius^2 = 2m), scaled so that the node h is the shell m = 1 (radius^2 = 2m h^2/2)")
print("  node k h is the shell m = k^2: k = 1, 2, 3 -> m =", [k * k for k in (1, 2, 3)])
for k in (1, 2):
    m = (xi * k) ** 2
    print(f"  node p^(1/25) k h, k = {k}: m would be p^(2/25) k^2 = {m:.15f}, distance to an integer {abs(m - m.to_integral_value()):.6f}")
print("  shell sizes 240 sigma_3(m) at m = 1, 4, 9:", [240 * sum(d ** 3 for d in range(1, m + 1) if m % d == 0) for m in (1, 4, 9)],
      "; the paper's coefficient at k^25 is 1")

def mat(name, text):
    m = re.search(r"def %s : Matrix \(Fin 8\) \(Fin 8\) ℤ := !!\[(.*?)\]" % name, text, re.S)
    return [[int(x) for x in row.split(",")] for row in m.group(1).replace("\n", " ").split(";")]
def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def mpow(A, n):
    R = [[int(i == j) for j in range(8)] for i in range(8)]
    for _ in range(n):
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
def inv(A):
    n = len(A); M = [[F(x) for x in r] + [F(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(n):
            if r != c:
                M[r] = [a - M[r][c] * b for a, b in zip(M[r], M[c])]
    return [r[n:] for r in M]

text = open("Definitions/Def_RH_Lattice_E8Arithmetic.lean", encoding="utf-8").read()
C, G, CAR = mat("coxE8", text), mat("goldE8", text), mat("cartanE8", text)
I8 = [[int(i == j) for j in range(8)] for i in range(8)]
M = mpow(C, 6)
P5 = [[sum(X[i][j] for X in (I8, M, mpow(M, 2), mpow(M, 3), mpow(M, 4))) for j in range(8)] for i in range(8)]
print()
print("D. the fold of E8 (the tree's coxE8, goldE8, cartanE8): M = C^6")
print("  1 + M + M^2 + M^3 + M^4 = 0:", all(x == 0 for r in P5 for x in r),
      "; G = M + M^4:", G == [[M[i][j] + mpow(M, 4)[i][j] for j in range(8)] for i in range(8)])
found = None
for i, j in itertools.combinations(range(8), 2):
    cols = []
    for s in (i, j):
        v = [[int(t == s)] for t in range(8)]
        for _ in range(4):
            cols.append([x[0] for x in v]); v = mul(M, v)
    P = [[cols[c][r] for c in range(8)] for r in range(8)]
    if abs(det(P)) == 1:
        found = (i, j, P); break
i, j, P = found
Q = [[int(x) for x in r] for r in inv(P)]
comp = [[0, 0, 0, -1], [1, 0, 0, -1], [0, 1, 0, -1], [0, 0, 1, -1]]
B = [[(comp[r % 4][c % 4] if r // 4 == c // 4 else 0) for c in range(8)] for r in range(8)]
print(f"  E8 is free of rank 2 over Z[zeta_5] = Z[X]/(X^4+X^3+X^2+X+1) with M as zeta_5: basis e_{i}, M e_{i}, M^2 e_{i}, M^3 e_{i}, e_{j}, ..., det = {det(P)}")
print("  M P = P B with B = companion(Phi_5) + companion(Phi_5):", mul(M, P) == mul(P, B), "; P Q = 1:", mul(P, Q) == I8)
print("  P =", P)
print("  Q =", Q)
# roots: closure of the simple roots under the simple reflections, in the simple-root basis
def ip(v, w):
    return sum(v[a] * CAR[a][b] * w[b] for a in range(8) for b in range(8))
simple = [tuple(int(t == s) for t in range(8)) for s in range(8)]
roots, frontier = set(simple), list(simple)
while frontier:
    v = frontier.pop()
    for s in simple:
        w = tuple(v[t] - ip(v, s) * s[t] for t in range(8))
        if w not in roots:
            roots.add(w); frontier.append(w)
def gb(v):
    return ip(v, [sum(G[a][b] * v[b] for b in range(8)) for a in range(8)])
cnt = {}
for v in roots:
    cnt[gb(v)] = cnt.get(gb(v), 0) + 1
print(f"  {len(roots)} roots; b = <v, G v> takes the values {dict(sorted(cnt.items()))}; projected radius^2 = (b + phi a)/sqrt 5 with a = <v, v> = 2:")
s5 = D(5).sqrt(); phi = (1 + s5) / 2
for b in sorted(cnt):
    print(f"     b = {b:>2}: {(b + phi * 2) / s5:.12f}   (1 + sqrt5/5 = {1 + s5 / 5:.12f}, 1 - sqrt5/5 = {1 - s5 / 5:.12f})")
norm4 = {tuple(a + b for a, b in zip(v, w)) for v in roots for w in roots if ip(v, w) == 0}
c4 = {}
for v in norm4:
    c4[gb(v)] = c4.get(gb(v), 0) + 1
print(f"  {len(norm4)} vectors of norm 4; b takes {dict(sorted(c4.items()))}; projected radius^2:",
      ", ".join(f"{(b + phi * 4) / s5:.6f}" for b in sorted(c4)))
print("  every projected radius^2 is (b + phi a)/sqrt 5 with integers a, b: an element of Q(sqrt 5); the node ratio")
print(f"  p^(2/25) = {xi ** 2:.12f} is a root of X^25 - p^2, of degree 25 over Q")

print()
print("E. a cut-and-project set for contrast: the Fibonacci chain {m + n phi : 0 <= m - n/phi < 1}, lattice Z^2, on [0, 200]")
pts = sorted({float(m + n * phi) for m in range(0, 200) for n in range(0, 200)
              if 0 <= float(m - n / phi) < 1 and float(m + n * phi) <= 200})
g = sorted({round(pts[i + 1] - pts[i], 9) for i in range(len(pts) - 1)})
print(f"  {len(pts)} points, distinct gap lengths {g}, ratio {g[-1] / g[0]:.9f} (phi = {float(phi):.9f}), smallest gap {g[0]}")
print("  the paper's nodes: smallest gap -> 0 against the spacing h (part B), distinct gap lengths ~ number of nodes (part A)")

print()
print("F. in log-radius: log(N^2 r_n) = (1/25) sum_p v_p(n) log p; E8 shells: log(radius) = (1/2) log 2 + (1/2) sum_p v_p(m) log p")
n = 2 ** 3 * 3 ** 2 * 65537
import math
print(f"  n = 2^3 3^2 65537: (1/25) log n = {math.log(n) / 25:.12f} = (3 log 2 + 2 log 3 + log 65537)/25 = {(3 * math.log(2) + 2 * math.log(3) + math.log(65537)) / 25:.12f}")
