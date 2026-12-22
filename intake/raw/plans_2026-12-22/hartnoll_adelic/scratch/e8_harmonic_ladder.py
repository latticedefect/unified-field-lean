"""Quick test: Hartnoll-Yang 2612.30019 section 3.2 one rung up, on the octavians (the E8 lattice).

Their Hurwitz harmonic theta series sum_{N(q)=n} N(q)^{l/2} D^{l/2}(q^) are Gamma_0(2) newforms (Table 1; our
scratch/hurwitz_zonal.out). Here: a(n) = sum over E8 vectors v with |v|^2 = 2n of (v0 + i v1)^l, l = 2..20.
RH.E8Harmonic.thetaU_eq_discriminant proves the l = 8 case: 120 Delta. Expected: zero unless l = 0 mod 4
(the rotation (v0, v1) -> (-v1, v0) is in W(E8) and multiplies the weight by i^l), and for l = 8, 12, 16 the unique
level-one cusp form of weight l + 4: Delta, Delta E4, Delta E4^2; l = 20 lands in the 2-dim space S_24.
Usage: python3 -I e8_harmonic_ladder.py
"""
import itertools

NMAX = 6
LIST = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20]

# E8 = D8 u (D8 + (1/2)^8), in doubled coordinates w = 2v: all even with sum = 0 mod 4, or all odd with sum = 0 mod 4.
vecs = {n: [] for n in range(1, NMAX + 1)}
B = 2 * 3  # |v_i| <= sqrt(2 NMAX) < 3.2, so |w_i| <= 6
rng = range(-B, B + 1)


def rec(prefix, ss, parity):
    k = len(prefix)
    if ss > 8 * NMAX:
        return
    if k == 8:
        if ss > 0 and sum(prefix) % 4 == 0:
            vecs[ss // 8].append(tuple(prefix))
        return
    for x in rng:
        if (x - parity) % 2 == 0:
            rec(prefix + [x], ss + x * x, parity)


rec([], 0, 0)
rec([], 0, 1)
count = {n: len(vecs[n]) for n in vecs}
sigma3 = {n: sum(d ** 3 for d in range(1, n + 1) if n % d == 0) for n in vecs}
print("counts r(n) vs 240 sigma3(n):", [(n, count[n], 240 * sigma3[n]) for n in vecs])


def qmul(a, b, N):
    c = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[: N + 1 - i]):
                c[i + j] += x * y
    return c


N = NMAX
# Delta = q prod (1 - q^n)^24, E4 = 1 + 240 sum sigma3 q^n
prod = [1] + [0] * N
for m in range(1, N + 1):
    f = [1] + [0] * N
    f[m] = -1
    for _ in range(24):
        prod = qmul(prod, f, N)
delta = [0] + prod[:N]
E4 = [1] + [240 * sum(d ** 3 for d in range(1, n + 1) if n % d == 0) for n in range(1, N + 1)]
dE4 = qmul(delta, E4, N)
dE42 = qmul(dE4, E4, N)
ref = {8: ("Delta", delta), 12: ("Delta E4", dE4), 16: ("Delta E4^2", dE42)}

from fractions import Fraction


def gpow(x, y, l):
    re, im = 1, 0
    for _ in range(l):
        re, im = re * x - im * y, re * y + im * x
    return re, im


for l in LIST:
    a = []
    for n in range(1, NMAX + 1):
        sr = si = 0
        for w in vecs[n]:
            r_, i_ = gpow(w[0], w[1], l)
            sr += r_
            si += i_
        a.append((Fraction(sr, 2 ** l), Fraction(si, 2 ** l)))  # undo the doubling
    nz = any(x != 0 or y != 0 for x, y in a)
    re_ = [x for x, _ in a]
    line = f"l={l:<2} weight {l + 4:<2}: a(1..{NMAX}) = {[str(x) for x in re_]}" + ("" if all(y == 0 for _, y in a) else f" imag {[str(y) for _, y in a]}")
    if nz:
        mult = re_[0] * re_[5] == re_[1] * re_[2]
        line += f"   a(1)a(6) = a(2)a(3): {mult}"
    if l in ref and nz:
        name, f = ref[l]
        c = re_[0] / f[1]
        ok = all(re_[n - 1] == c * f[n] for n in range(1, NMAX + 1))
        line += f"   = {c} * {name} through n={NMAX}: {ok}"
    print(line)
