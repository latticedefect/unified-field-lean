# Quick test (not a receipt): harmonic theta series of the Hurwitz order, Hartnoll-Yang arXiv:2612.30019 eqs. 29-35, 44-49.
# c_l(n) = sum over Hurwitz q with N(q) = n of (a + i b)^l, a harmonic of degree l on R^4 (holomorphic in a + ib).
# Expectation (Jacquet-Langlands / Eichler, as the paper states): sum_n c_l(n) Q^n lies in S_{l+2}^new(Gamma_0(2)):
#   l = 2, 4, 10: no newforms (paper Fig. 1 lists weights 8, 10, 14, 14, 16), so c_l = 0;
#   l = 6: eta(z)^8 eta(2z)^8 = Q - 8Q^2 + 12Q^3 + 64Q^4 - 210Q^5 - 96Q^6 + ... (paper eq. 35);
#   l = 8: the weight-10 newform, lambda_3 = -52/27, lambda_5 = 174/125 (paper Table 1), so a_3 = -156, a_5 = 870.
# Same method as the record's E8 harmonic theta (RH.E8Harmonic.harmCoeff_eq: sum over E8 of (v0 + i v1)^8 = 120 tau(n)).
from itertools import product
from fractions import Fraction

NMAX = 30

def hurwitz_points(nmax):
    # doubled coordinates A = 2a etc.: all even or all odd, N = (A^2+B^2+C^2+D^2)/4
    R = int((4 * nmax) ** 0.5) + 1
    for A, B, C, D in product(range(-R, R + 1), repeat=4):
        if len({A % 2, B % 2, C % 2, D % 2}) != 1:
            continue
        s = A * A + B * B + C * C + D * D
        if s == 0 or s > 4 * nmax:
            continue
        yield A, B, s // 4

def gpow(x, y, l):
    # (x + i y)^l over the integers
    re, im = 1, 0
    for _ in range(l):
        re, im = re * x - im * y, re * y + im * x
    return re, im

pts = list(hurwitz_points(NMAX))
count = [0] * (NMAX + 1)
for A, B, n in pts:
    count[n] += 1
print("r_Hurwitz(n)/24 for n=1..12:", [count[n] // 24 for n in range(1, 13)],
      "(paper eq. 26: 1, 1, 4, 1, 6, 4, 8, 1, 13, 6, 12, 4 = odd-divisor sums)")

def eta_prod(nmax):
    # eta(z)^8 eta(2z)^8 = Q prod (1-Q^k)^8 (1-Q^2k)^8, coefficients of Q^1..Q^nmax
    poly = [0] * (nmax + 1)
    poly[0] = 1
    def mul(p, k, e):
        for _ in range(e):
            for i in range(nmax, k - 1, -1):
                p[i] -= p[i - k]
    for k in range(1, nmax + 1):
        mul(poly, k, 8)
        if 2 * k <= nmax:
            mul(poly, 2 * k, 8)
    return [0] + poly[:nmax]  # shift by Q

etaf = eta_prod(NMAX)
for l in (2, 4, 6, 8, 10):
    c = [0j] * (NMAX + 1)
    for A, B, n in pts:
        re, im = gpow(A, B, l)
        c[n] += complex(re, im)
    c = [x / 2 ** l for x in c]
    nz = [n for n in range(1, NMAX + 1) if abs(c[n]) > 1e-9]
    if not nz:
        print(f"l={l}: c_l(n) = 0 for every n <= {NMAX}")
        continue
    first = nz[0]
    norm = [c[n] / c[first] for n in range(1, NMAX + 1)]
    real = all(abs(x.imag) < 1e-9 for x in norm)
    a = [round(x.real) for x in norm]
    exact = all(abs(norm[i].real - a[i]) < 1e-6 for i in range(NMAX))
    print(f"l={l}: first nonzero at n={first}, c_l(1) = {c[1]}; normalised real={real} integral={exact}")
    print(f"   a(1..12) = {a[:12]}")
    if l == 6:
        print(f"   eta^8(z)eta^8(2z) = {etaf[1:13]}; equal through n={NMAX}: {a == etaf[1:NMAX+1]}")
    k = l + 2
    # Hecke checks: a(mn) = a(m)a(n) for coprime m, n; a(p^2) = a(p)^2 - p^(k-1) at odd p; a(2^j) = a(2)^j
    mult = all(a[m * n - 1] == a[m - 1] * a[n - 1] for m in range(2, 7) for n in range(2, 7)
               if m * n <= NMAX and __import__('math').gcd(m, n) == 1)
    rec = all(a[p * p - 1] == a[p - 1] ** 2 - p ** (k - 1) for p in (3, 5) if p * p <= NMAX)
    ram = a[3] == a[1] ** 2 and a[7] == a[1] ** 3
    ramanujan = {p: (a[p - 1], abs(a[p - 1]) <= 2 * p ** ((k - 1) / 2)) for p in (3, 5, 7, 11, 13) if p <= NMAX}
    print(f"   multiplicative={mult}, a(p^2)=a(p)^2-p^{k-1} at 3,5: {rec}, a(2^j)=a(2)^j: {ram}, a(2)={a[1]}")
    print(f"   Ramanujan |a_p| <= 2 p^((k-1)/2): {ramanujan}")
    print(f"   lambda_p = a_p/p^(l/2): " + ", ".join(f"{p}: {Fraction(a[p-1], p ** (l // 2))}" for p in (3, 5, 7, 11)))
