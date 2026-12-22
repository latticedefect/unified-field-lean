# Quick test (not a receipt), second pass: the same Hurwitz theta series with the zonal harmonic of degree l on R^4,
# Z_y(x) = |x|^l |y|^l U_l(x.y/(|x||y|)) (Gegenbauer C^(1) = Chebyshev U), y = (7, 3, 2, 1) generic.
# (a + ib)^l is the matrix entry D^{l/2}_{l/2, l/2}; for l/2 odd it is killed by the unit average (paper eq. 34,
# "nonzero needs even m_R"), so l = 2, 6, 10 were not a fair test in hurwitz_harmonic.py. The zonal harmonic is.
# Expected: zero exactly when S_{l+2}^new(Gamma_0(2)) = 0 (l = 2, 4, 10; weight 12 has only the old forms Delta(z),
# Delta(2z), so a zero there says the series sees no old forms); l = 6 gives eta(z)^8 eta(2z)^8; l = 8 the weight-10 newform.
from itertools import product
from math import comb

NMAX = 30
Y = (7, 3, 2, 1)
YY = sum(v * v for v in Y)

def pts(nmax):
    R = int((4 * nmax) ** 0.5) + 1
    for P in product(range(-R, R + 1), repeat=4):
        if len({v % 2 for v in P}) != 1:
            continue
        s = sum(v * v for v in P)
        if 0 < s <= 4 * nmax:
            yield P, s

def zonal2(P, s, l):
    # 2^l * Z_y(P/2): u = (P.y)/2, r = (s/4) YY; Z = sum_k (-1)^k C(l-k,k) 2^(l-2k) u^(l-2k) r^k
    U = sum(p * y for p, y in zip(P, Y))  # = 2u
    tot = 0
    for k in range(l // 2 + 1):
        # 2^l * 2^(l-2k) u^(l-2k) r^k = 2^(l-2k) * (2u)^(l-2k) * (4r)^k   since 2^l = 2^(l-2k) 2^(2k)
        tot += (-1) ** k * comb(l - k, k) * 2 ** (l - 2 * k) * U ** (l - 2 * k) * (s * YY) ** k
    return tot

def eta8(nmax):
    p = [0] * (nmax + 1); p[0] = 1
    for k in range(1, nmax + 1):
        for kk, e in ((k, 8), (2 * k, 8)):
            if kk > nmax: continue
            for _ in range(e):
                for i in range(nmax, kk - 1, -1):
                    p[i] -= p[i - kk]
    return [0] + p[:nmax]

P = list(pts(NMAX))
e8 = eta8(NMAX)
from fractions import Fraction
for l in (2, 4, 6, 8, 10, 12):
    c = [0] * (NMAX + 1)
    for v, s in P:
        c[s // 4] += zonal2(v, s, l)
    nz = [n for n in range(1, NMAX + 1) if c[n] != 0]
    if not nz:
        print(f"l={l} (weight {l+2}): zero for every n <= {NMAX}")
        continue
    a = [Fraction(c[n], c[nz[0]]) for n in range(1, NMAX + 1)]
    print(f"l={l} (weight {l+2}): first nonzero n={nz[0]}; normalised a(1..10) = {[str(x) for x in a[:10]]}")
    if l == 6:
        print(f"   equals eta^8(z)eta^8(2z) through n={NMAX}: {a == [Fraction(x) for x in e8[1:]]}")
    if l == 8:
        ref = [1, 16, -156, 256, 870, -2496, -952, 4096, 4653, 13920]
        print(f"   equals the l=8 series of hurwitz_harmonic.py through n=10: {a[:10] == [Fraction(x) for x in ref]}")
    if l == 12:
        k = 14
        mult = all(a[m * n - 1] == a[m - 1] * a[n - 1] for m, n in ((2, 3), (3, 5), (2, 5), (3, 7)))
        print(f"   weight 14 has a 2-dim new space; multiplicative at (2,3),(3,5),(2,5),(3,7): {mult} (False expected for a mixture)")
