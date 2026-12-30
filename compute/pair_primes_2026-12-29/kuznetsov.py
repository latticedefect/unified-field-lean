"""Kuznetsov's prediction for the parity part of lambda(p), peak by peak, against all 2,202 LMFDB level-one waves.
Usage: uv run --with scipy --with numpy python -I kuznetsov.py <maass_odd.json> <maass_even.json>

Kuznetsov, opposite signs (Iwaniec-Kowalski Thm 16.3): for m, n > 0,
  sum_j h(t_j) conj(nu_j(m)) nu_j(-n) (+ Eisenstein) = sum_c S(m, -n; c)/c g^-(4 pi sqrt(mn)/c),
  g^-(x) = (4/pi^2) int K_{2ir}(x) sinh(pi r) r h(r) dr;  diagonal g_0 = pi^-2 int r tanh(pi r) h(r) dr.
nu_j(-n) = e_j nu_j(n) (e = +1 even, -1 odd), nu_j(n) = nu_j(1) lambda_j(n). Divided by g_0, the window narrowed to t:

HARMONIC (weights |nu_j(1)|^2, proportional to 1/L(1, sym^2 u_j)): the parity part (even - odd)/2 of E lambda(m) at t is
  F(m, t) = sum_c S(1, -m; c)/c * 4 cosh(pi t) K_{2it}(4 pi sqrt(m)/c).
Term c turns from oscillating to decaying at 4 pi sqrt(m)/c = 2t; for m = p, at sqrt(y) = c, y = p/C, C = (t/2pi)^2
(RH.TrappedLight.coefficient_edge with the prime read at height 1/c). For p >> C, S averages to mu(c)^2/phi(c), of density 1/c,
and with int_0^oo K_{i nu}(u) du = pi/(2 cosh(pi nu/2)), sqrt(p) F tends to 1/2: Katz-Sarnak's half zero.

NATURAL (every wave counted once, as the data are): reweight by L(1, sym^2 u) = zeta(2) sum_n lambda(n^2)/n. Then
  E_nat[e lambda(p)] = sum_n (1/n) E_harm[e lambda(p) lambda(n^2)] / sum_n (1/n) E_harm[lambda(n^2)],
with lambda(p) lambda(n^2) = lambda(p n^2) for p not dividing n, and lambda(p^{2k+1} n'^2) + lambda(p^{2k-1} n'^2) for n = p^k n'.
The n-th term puts peaks at sqrt(y) = c/n (1/2, 1/3, 2/3, 3/2, ...). The denominator is 1 plus the parity-common averages of
lambda(n^2), n >= 2, which are small (the data's parity-common mean of lambda(p) is 0.0013 +- 0.0016) and are left out.

K_{2it} is Dunster's uniform Airy term, K_{i nu}(nu z) ~ pi sqrt2 e^{-pi nu/2} nu^{-1/3} (zeta/(z^2-1))^{1/4} Ai(nu^{2/3} zeta), checked
against mpmath to 1.4e-3 at t = 9.53 and 3e-5 at t = 120. The Eisenstein term oscillates in t like cos(t log p) and averages out
over the waves of a bin; it is left out. The sums over c and n are cut (c <= 60 for n = 1, c <= 30 and n <= 20 otherwise); their
oscillating tails average out over the waves, and the effect of the cuts is printed."""
import json, math, sys
import numpy as np
from scipy.special import airy


def zeta_phi(z):
    zeta = 2 ** (1 / 3) * (z - 1)                       # within 1e-6 of the turning point: zeta = 2^(1/3) (z - 1), phi = 2^(-1/6)
    phi = np.full_like(z, 2 ** (-1 / 6))
    lo, hi = z < 1 - 1e-6, z > 1 + 1e-6
    s = np.sqrt(1 - z[lo] ** 2)
    zeta[lo] = -(1.5 * np.maximum(np.log((1 + s) / z[lo]) - s, 0.0)) ** (2 / 3)
    s = np.sqrt(z[hi] ** 2 - 1)
    zeta[hi] = (1.5 * np.maximum(s - np.arccos(1 / z[hi]), 0.0)) ** (2 / 3)   # rounding can make it -1e-17 just above 1
    m = lo | hi
    phi[m] = (zeta[m] / (z[m] ** 2 - 1)) ** 0.25
    return zeta, phi


def kernel(t, z):
    """4 cosh(pi t) K_{2it}(2 t z); 0 where the Airy argument is past 40 (Ai < 1e-70)."""
    nu = 2 * t
    out = np.zeros_like(z)
    ok = z < 1 + 40 / nu ** (2 / 3)
    zeta, phi = zeta_phi(z[ok])
    out[ok] = 2 * math.sqrt(2) * math.pi * (1 + math.exp(-2 * math.pi * t)) * nu ** (-1 / 3) * phi * airy(nu ** (2 / 3) * zeta)[0]
    return out


sets = {name: json.load(open(path)) for name, path in (("odd", sys.argv[1]), ("even", sys.argv[2]))}
N = min(len(f["a"]) for S in sets.values() for f in S)
primes = np.array([p for p in range(2, N + 1) if all(p % q for q in range(2, int(p ** .5) + 1))])
P = len(primes)
C1, C2, NMAX = 60, 30, 20
# Kloosterman table: Kl[c][r] = S(1, -r; c) = sum over x mod c, (x, c) = 1, of cos(2 pi (x - r x^-1)/c)
Kl = [None]
for c in range(1, C1 + 1):
    row = np.zeros(c)
    for x in range(c):
        if math.gcd(x, c) == 1:
            xi = pow(x, -1, c) if c > 1 else 0
            row += np.cos(2 * math.pi * ((x - np.arange(c) * xi) % c) / c)
    Kl.append(row)


def kloost(m, cs):
    """S(1, -m; c) for an integer array m (any shape) and each c in cs: shape m.shape + (len(cs),)."""
    return np.stack([Kl[c][m % c] for c in cs], axis=-1)


# n = 1: m = p.  n >= 2: the (m, weight) pairs of lambda(p) lambda(n^2)
c1 = np.arange(1, C1 + 1)
c2 = np.arange(1, C2 + 1)
S1 = kloost(primes, c1) / c1                                            # (P, C1)
Ms = np.zeros((P, NMAX - 1, 2), dtype=np.int64)
Ws = np.zeros((P, NMAX - 1, 2))
for i, p in enumerate(primes.tolist()):
    for j, n in enumerate(range(2, NMAX + 1)):
        k, n1 = 0, n
        while n1 % p == 0:
            n1 //= p
            k += 1
        if k == 0:
            Ms[i, j, 0], Ws[i, j, 0] = p * n * n, 1 / n
            Ms[i, j, 1] = 1
        else:
            Ms[i, j, 0], Ws[i, j, 0] = p ** (2 * k + 1) * n1 * n1, 1 / n
            Ms[i, j, 1], Ws[i, j, 1] = p ** (2 * k - 1) * n1 * n1, 1 / n
S2 = kloost(Ms, c2) / c2                                                # (P, NMAX-1, 2, C2)
sqm = np.sqrt(Ms.astype(float))

# per wave: measured sqrt(p) lambda(p) and the predictions of sqrt(p) F
LABELS = ("harmonic c<=10", "harmonic c<=30", "harmonic c<=60", "natural n<=10", "natural n<=20")
data = {}
for name, S in sets.items():
    rows = []
    for f in S:
        t = f["r"]
        lam = np.array([f["a"][p - 1] for p in primes])
        sp = np.sqrt(primes)
        sy = 2 * math.pi * sp / t
        k1 = kernel(t, (sy[:, None] / c1[None, :]).ravel()).reshape(P, C1) * S1
        h = [sp * k1[:, :k].sum(axis=1) for k in (10, 30, 60)]
        z2 = 2 * math.pi * sqm[..., None] / (c2 * t)                    # (P, NMAX-1, 2, C2)
        k2 = kernel(t, z2.ravel()).reshape(z2.shape) * S2
        per_n = (k2.sum(axis=-1) * Ws).sum(axis=-1)                     # (P, NMAX-1): n = 2..NMAX
        nat10 = h[2] + sp * per_n[:, :9].sum(axis=1)
        nat20 = h[2] + sp * per_n.sum(axis=1)
        rows.append((sy, sp * lam, h + [nat10, nat20], t))
    data[name] = rows
H, NAT = 2, 4                                                            # indices of harmonic c<=60 and natural n<=20


def binned(edges_of, nb):
    out = {name: [[[], [[] for _ in LABELS]] for _ in range(nb)] for name in data}
    for name, rows in data.items():
        for sy, meas, preds, t in rows:
            b = edges_of(sy, t)
            for i in np.nonzero((b >= 0) & (b < nb))[0]:
                out[name][b[i]][0].append(meas[i])
                for k in range(len(LABELS)):
                    out[name][b[i]][1][k].append(preds[k][i])
    return out


def mean_se(x):
    x = np.asarray(x)
    return x.mean(), x.std(ddof=1) / math.sqrt(len(x))


def parity(o, e):
    """measured (even - odd)/2 with its error, and each prediction averaged over the same pairs."""
    mo, so = mean_se(o[0])
    me, se = mean_se(e[0])
    preds = [(np.mean(e[1][k]) + np.mean(o[1][k])) / 2 for k in range(len(LABELS))]
    return (me - mo) / 2, math.hypot(so, se) / 2, preds


print("1. the parity part (even - odd)/2 of sqrt(p) lambda(p) against sqrt(y) = 2 pi sqrt(p)/t, bins of 1/8:")
print("   measured; Kuznetsov harmonic (c <= 60); Kuznetsov natural (reweighted by L(1, sym^2), n <= 20); z-scores; the cuts")
print(f"   {'sqrt(y)':>13}   {'measured':>15}   {'harmonic':>8} {'z':>5}   {'natural':>8} {'z':>5}   harm c<=10/30   nat n<=10")
nb = 37
B = binned(lambda sy, t: (sy * 8).astype(int), nb)
chi = [0.0, 0.0]
used = 0
for b in range(nb):
    o, e = B["odd"][b], B["even"][b]
    if len(o[0]) < 30 or len(e[0]) < 30 or len(o[0]) + len(e[0]) < 400:
        continue
    m, s, k = parity(o, e)
    zh, zn = (m - k[H]) / s, (m - k[NAT]) / s
    chi[0] += zh * zh
    chi[1] += zn * zn
    used += 1
    lo = b / 8
    tags = [f"c/n = {a}/{n}" for n in (1, 2, 3) for a in range(1, 13) if math.gcd(a, n) == 1 and abs(lo + 1 / 8 - a / n) < 1 / 16 + 1e-9 and lo < a / n + 1e-9]
    print(f"   [{lo:5.3f},{lo + 1 / 8:5.3f})   {m:+.3f} +-{s:.3f}   {k[H]:+8.3f} {zh:+5.1f}   {k[NAT]:+8.3f} {zn:+5.1f}   "
          f"{k[0]:+.3f}/{k[1]:+.3f}   {k[3]:+.3f}   {', '.join(tags)}")
print(f"   chi2 against harmonic: {chi[0]:.1f}; against natural: {chi[1]:.1f}; on {used} bins")

print("2. peak by peak: the parity part summed over the bins of each peak, sqrt(y) in [c - 1/4, c + 1/8)")
for cc in (1, 2, 3, 4):
    mt = vt = 0.0
    kt = np.zeros(len(LABELS))
    for b in range(nb):
        lo = b / 8
        if cc - 0.25 - 1e-9 <= lo < cc + 0.125 - 1e-9:
            o, e = B["odd"][b], B["even"][b]
            if len(o[0]) < 30 or len(e[0]) < 30:
                continue
            m, s, k = parity(o, e)
            mt += m
            vt += s * s
            kt += np.array(k)
    print(f"   c = {cc}: measured {mt:+.3f} +-{math.sqrt(vt):.3f}   harmonic {kt[H]:+.3f} (ratio {mt / kt[H]:.2f})   natural {kt[NAT]:+.3f} (ratio {mt / kt[NAT]:.2f})")
print("   below the first peak, sqrt(y) in [0, 0.875): ", end="")
mt = vt = 0.0
kt = np.zeros(len(LABELS))
for b in range(7):
    o, e = B["odd"][b], B["even"][b]
    m, s, k = parity(o, e)
    mt += m
    vt += s * s
    kt += np.array(k)
print(f"measured {mt:+.3f} +-{math.sqrt(vt):.3f}   harmonic {kt[H]:+.3f}   natural {kt[NAT]:+.3f}")

print("3. the c = 1 peak, sqrt(y) in [0.875, 1.125), by t")
tb = [0, 40, 80, 120, 1e9]
B3 = binned(lambda sy, t: np.where((sy >= 0.875) & (sy < 1.125), np.searchsorted(tb, t, side="right") - 1, -1), len(tb) - 1)
for b in range(len(tb) - 1):
    o, e = B3["odd"][b], B3["even"][b]
    if len(o[0]) < 30 or len(e[0]) < 30:
        continue
    m, s, k = parity(o, e)
    print(f"   t in [{tb[b]:g}, {tb[b + 1]:g}): measured {m:+.3f} +-{s:.3f}   harmonic {k[H]:+.3f}   natural {k[NAT]:+.3f}   (n = {len(o[0]) + len(e[0])})")

print("4. the plain mean of the parity part of lambda(p) over all (wave, prime) pairs, and log-scale averages of sqrt(p) lambda(p)")
isp = 1 / np.sqrt(primes)
mo = np.mean([r[1] * isp for r in data["odd"]])
me = np.mean([r[1] * isp for r in data["even"]])
kh = (np.mean([r[2][H] * isp for r in data["odd"]]) + np.mean([r[2][H] * isp for r in data["even"]])) / 2
kn = (np.mean([r[2][NAT] * isp for r in data["odd"]]) + np.mean([r[2][NAT] * isp for r in data["even"]])) / 2
print(f"   mean lambda(p): measured parity part {(me - mo) / 2:+.4f}   harmonic {kh:+.4f}   natural {kn:+.4f}   (Katz-Sarnak step: +0.0108)")
for lo_y, hi_y in ((0.1, 1.0), (1.0, 10.0), (10.0, 100.0)):
    nb5 = 24
    B5 = binned(lambda sy, t: np.where((sy ** 2 >= lo_y) & (sy ** 2 < hi_y),
                                       np.minimum((nb5 * np.log(np.maximum(sy ** 2, 1e-12) / lo_y) / math.log(hi_y / lo_y)).astype(int), nb5 - 1), -1), nb5)
    ms, vs, kh5, kn5 = [], [], [], []
    for b in range(nb5):
        o, e = B5["odd"][b], B5["even"][b]
        if len(o[0]) > 30 and len(e[0]) > 30:
            m, s, k = parity(o, e)
            ms.append(m)
            vs.append(s * s)
            kh5.append(k[H])
            kn5.append(k[NAT])
    print(f"   y in [{lo_y:g}, {hi_y:g}): measured {np.mean(ms):+.3f} +-{math.sqrt(sum(vs)) / len(vs):.3f}   harmonic {np.mean(kh5):+.3f}   "
          f"natural {np.mean(kn5):+.3f}   Katz-Sarnak {0.5 if lo_y >= 1 else 0.0:+.1f}")
