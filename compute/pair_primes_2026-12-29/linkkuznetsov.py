"""The two-prime link of the table waves, twin primes first, from Kuznetsov's formula with m = p, n = q.
Usage: uv run --with scipy --with numpy --with mpmath python -I linkkuznetsov.py <maass_odd.json> <maass_even.json> [NMAX] [STEP] [KAPPAS]
  NMAX: terms of the plain-count reweighting (1 = harmonic only); STEP: every STEP-th wave; KAPPAS: cuts c <= kappa c*, e.g. 2,3.

For primes p != q, lambda(p) lambda(q) = lambda(pq): the link C11 = mean a(p) a(q) is the family mean of lambda(pq). For twin
primes pq = K^2 - 1, K = p + 1 the middle (docs/DERIVATION_CHAIN_CLEAN.md, "the twin prime engine"): one below a square.

Kuznetsov (Iwaniec-Kowalski Thm 16.3; Motohashi's normalisation of the continuous part), m = 1, n = M, split by parity with
nu_j(-M) = e_j nu_j(M). The Eisenstein series are even: they cancel from the odd sector and stay in the even one. Per unit of
each sector's own diagonal weight, the window narrowed to the wave's t:
  odd:   E[lambda(M)] = Kl+(M) - Kl-(M)
  even:  E[lambda(M)] = Kl+(M) + Kl-(M) - 2 pi tau_it(M) / (t |zeta(1+2it)|^2),   tau_it(M) = sum_{ab=M} (a/b)^{it}
  Kl+(M) = sum_c S(1, M; c)/c B(t, x),  Kl-(M) = sum_c S(1, -M; c)/c A(t, x),  x = 4 pi sqrt(M)/c,
  B(t, x) = -2 pi Im J_{2it}(x)/sinh(pi t): Liouville-Green, -2 sqrt(2 pi) (x^2+a^2)^{-1/4} sin(Phi - pi/4),
            Phi = sqrt(x^2+a^2) - a arcsinh(a/x), a^2 = 4t^2 + 1/4 (against mpmath within 1.1% of the envelope);
  A(t, x) = 4 cosh(pi t) K_{2it}(x): Dunster's uniform Airy term (as in kuznetsov.py).
Each sector's average is divided by its total weight, the same formula at M = 1 (for the even sector 1 - 2 pi/(t|zeta|^2)).
The K side turns at c* = 2 pi sqrt(M)/t (RH.TrappedLight.coefficient_edge, the pair read at height 1/c). Past c* both kernels are
sqrt(4 pi/t) sin(2t log(2c/c*) - 2t + pi/4): the phase moves with t and the clipped tail cancels over the waves of a bin. Each M
is summed to c <= kappa c*, and two kappas are printed: their difference is what the clipped tail leaves.
Plain count (the data count each wave once; Kuznetsov weights by 1/L(1, sym^2 u) = 1/(zeta(2) sum lambda(n^2)/n)):
  E_nat[lambda(pq)] = sum_n (1/n) E_harm-weighted[lambda(pq) lambda(n^2)] / sum_n (1/n) E_harm-weighted[lambda(n^2)],
  lambda(pq) lambda(n^2) = sum over d | (pq, n^2) of lambda(pq n^2/d^2); for the Eisenstein part this sum is tau(p) tau(q) tau(n^2).
Kloosterman sums S(1, r; c), c <= CABS, by FFT: S(1, r; c) = sum over units y of e((y^-1 + r y)/c); terms past CABS are dropped
(counted). Printed against the measured C11 of the same (wave, p, q), for each sector: by the clock turn t log(q/p), the fade
sqrt(p) C11 at turn < 0.5 by p, by the gap h (2 twins, 4 cousins, 6 sexy), the twins alone by the clock turn, and chi2."""
import json, math, sys
import numpy as np
import mpmath as mp
from scipy.special import airy

paths = {"odd": sys.argv[1], "even": sys.argv[2]}
NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 1
STEP = int(sys.argv[4]) if len(sys.argv) > 4 else 1
KAPPAS = tuple(float(x) for x in sys.argv[5].split(",")) if len(sys.argv) > 5 else (2.0, 3.0)
KMAX = max(KAPPAS)
CABS = 4000
forms = {s: json.load(open(p))[::STEP] for s, p in paths.items()}
N = min(len(f["a"]) for S in forms.values() for f in S)
primes = [p for p in range(2, N + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
pairs = [(p, q) for i, p in enumerate(primes) for q in primes[i + 1:] if q - p <= 60]
Pp = np.array([p for p, q in pairs], dtype=np.int64)
Qq = np.array([q for p, q in pairs], dtype=np.int64)

OFF = np.zeros(CABS + 2, dtype=np.int64)
for c in range(1, CABS + 1):
    OFF[c + 1] = OFF[c] + c
KL = np.zeros(OFF[CABS + 1])
KL[OFF[1]] = 1.0
for c in range(2, CABS + 1):
    g = np.zeros(c, dtype=complex)
    for y in range(1, c):
        if math.gcd(y, c) == 1:
            g[y] = np.exp(2j * math.pi * pow(y, -1, c) / c)
    KL[OFF[c]:OFF[c] + c] = (c * np.fft.ifft(g)).real


def zeta_phi(z):
    zeta = 2 ** (1 / 3) * (z - 1)
    phi = np.full_like(z, 2 ** (-1 / 6))
    lo, hi = z < 1 - 1e-6, z > 1 + 1e-6
    s = np.sqrt(1 - z[lo] ** 2)
    zeta[lo] = -(1.5 * np.maximum(np.log((1 + s) / z[lo]) - s, 0.0)) ** (2 / 3)
    s = np.sqrt(z[hi] ** 2 - 1)
    zeta[hi] = (1.5 * np.maximum(s - np.arccos(1 / z[hi]), 0.0)) ** (2 / 3)
    m = lo | hi
    phi[m] = (zeta[m] / (z[m] ** 2 - 1)) ** 0.25
    return zeta, phi


def Aker(t, x):
    nu = 2 * t
    out = np.zeros_like(x)
    z = x / nu
    ok = z < 1 + 40 / nu ** (2 / 3)
    if ok.any():
        zeta, phi = zeta_phi(z[ok])
        out[ok] = 2 * math.sqrt(2) * math.pi * (1 + math.exp(-2 * math.pi * t)) * nu ** (-1 / 3) * phi * airy(nu ** (2 / 3) * zeta)[0]
    return out


def Bker(t, x):
    a2 = 4 * t * t + 0.25
    a = math.sqrt(a2)
    return -2 * math.sqrt(2 * math.pi) * (x * x + a2) ** -0.25 * np.sin(np.sqrt(x * x + a2) - a * np.arcsinh(a / x) - math.pi / 4)


dropped = [0, 0]


def Kl(t, M, sign):
    """Kl+(M) + sign Kl-(M), each M summed to c <= kappa c*(M): shape (len(KAPPAS), len(M))."""
    sq = np.sqrt(M.astype(float))
    cstar = 2 * math.pi * sq / t
    out = np.zeros((len(KAPPAS), len(M)))
    order = np.argsort(cstar)
    for i0 in range(0, len(M), 96):
        ch = order[i0:i0 + 96]
        want = np.ceil(KMAX * cstar[ch])
        dropped[0] += int(np.maximum(want - CABS, 0).sum())
        dropped[1] += int(np.minimum(want, CABS).sum())
        cmax = int(min(CABS, want.max()))
        if cmax < 1:
            continue
        cs = np.arange(1, cmax + 1)
        x = 4 * math.pi * sq[ch, None] / cs[None, :]
        r = M[ch, None] % cs[None, :]
        Sp = KL[OFF[cs][None, :] + r]
        Sm = KL[OFF[cs][None, :] + (cs[None, :] - r) % cs[None, :]]
        terms = (Sp * Bker(t, x) + sign * Sm * Aker(t, x.ravel()).reshape(x.shape)) / cs[None, :]
        for k, kap in enumerate(KAPPAS):
            out[k, ch] = np.where(cs[None, :] <= kap * cstar[ch, None], terms, 0.0).sum(axis=1)
    return out


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def tau_it(t, n):
    """tau_it(n) = sum_{ab=n} (a/b)^{it}, real; multiplicative, tau_it(l^e) = sin((e+1) th)/sin(th), th = t log l."""
    v = 1.0
    for l, e in factor(n).items():
        th = t * math.log(l)
        v *= sum(math.cos((e - 2 * j) * th) for j in range(e + 1))
    return v


terms_n = []
for n in range(1, NMAX + 1):
    gp, gq = (n % Pp == 0), (n % Qq == 0)
    base = Pp * Qq * n * n
    terms_n.append((n, None, base))
    for sel, div in ((gp, Pp * Pp), (gq, Qq * Qq), (gp & gq, Pp * Pp * Qq * Qq)):
        if sel.any():
            idx = np.nonzero(sel)[0]
            terms_n.append((n, idx, base[idx] // div[idx]))

results = {}
for sector, S in forms.items():
    sign = -1.0 if sector == "odd" else 1.0
    meas, harm, nat, turn, pp, gap = [], [], [], [], [], []
    for f in S:
        t, a = f["r"], f["a"]
        eis = 2 * math.pi / (t * float(abs(mp.zeta(1 + 2j * t)) ** 2)) if sector == "even" else 0.0
        tp = np.array([2 * math.cos(t * math.log(p)) for p in Pp])
        tq = np.array([2 * math.cos(t * math.log(q)) for q in Qq])
        num = np.zeros((len(KAPPAS), len(pairs)))
        h_num = None
        for n, idx, M in terms_n:
            e = Kl(t, M, sign) / n
            if idx is None:
                num += e
            else:
                num[:, idx] += e
            if n == 1 and idx is None:
                h_num = e - eis * tp * tq
        for n in range(1, NMAX + 1):
            num -= eis * tp * tq * tau_it(t, n * n) / n
        den = np.ones(len(KAPPAS))
        for n in range(1, NMAX + 1):
            den += Kl(t, np.array([n * n], dtype=np.int64), sign)[:, 0] / n - eis * tau_it(t, n * n) / n
        h_den = 1.0 + Kl(t, np.array([1], dtype=np.int64), sign)[:, 0] - eis
        harm.append(h_num / h_den[:, None])
        nat.append(num / den[:, None])
        meas.append(np.array([a[p - 1] * a[q - 1] for p, q in pairs]))
        turn.append(t * np.log(Qq / Pp))
        pp.append(Pp)
        gap.append(Qq - Pp)
    results[sector] = (np.concatenate(meas), np.concatenate(harm, axis=1), np.concatenate(nat, axis=1),
                       np.concatenate(turn), np.concatenate(pp), np.concatenate(gap))

cols = [f"harm k={k:g}" for k in KAPPAS] + ([f"nat k={k:g}" for k in KAPPAS] if NMAX > 1 else [])
print(f"odd {len(forms['odd'])} and even {len(forms['even'])} waves (every {STEP}), {len(pairs)} pairs q - p <= 60 each; "
      f"plain count n <= {NMAX}; cuts c <= kappa c*, kappa in {KAPPAS}; dropped past c = {CABS}: {dropped[0]} of {sum(dropped)} terms")
print("columns: measured, then Kuznetsov " + ", ".join(cols))
bins = [0, .25, .5, .75, 1, 1.5, 2, 3, 4, 6, 8, 12, 16, 1e9]
names = {2: "twins", 4: "cousins", 6: "sexy"}
for sector, (meas, harm, nat, turn, pp, gap) in results.items():
    P = [harm[k] for k in range(len(KAPPAS))] + ([nat[k] for k in range(len(KAPPAS))] if NMAX > 1 else [])

    def row(label, sel, scale=False):
        if sel.sum() < 100:
            return None
        w = np.sqrt(pp[sel]).mean() if scale else 1.0
        m = meas[sel].mean() * w
        s = meas[sel].std(ddof=1) / math.sqrt(sel.sum()) * w
        ks = [x[sel].mean() * w for x in P]
        fmt = "{:+.2f}" if scale else "{:+.4f}"
        print(f"   {label}  measured {fmt.format(m)} +-{fmt.format(s)[1:]} (n={sel.sum():7d})   " + "  ".join(fmt.format(k) for k in ks))
        return [((m - k) / s) ** 2 for k in ks]

    print(f"=== {sector} waves" + (" (the table's waves; no Eisenstein term)" if sector == "odd" else " (with the Eisenstein term)"))
    print(" 1. C11 by the clock turn t log(q/p), all gaps q - p <= 60")
    chi_all = [row(f"[{lo:5.3g},{hi:5.3g})", (turn >= lo) & (turn < hi)) for lo, hi in zip(bins, bins[1:])]
    print(" 2. fade: turn < 0.5, sqrt(p) C11 by p")
    for lo, hi in ((2, 150), (150, 350), (350, 600), (600, 1001)):
        row(f"p in [{lo:4d},{hi:4d})", (turn < 0.5) & (pp >= lo) & (pp < hi), scale=True)
    print(" 3. by gap h = q - p")
    for h in (2, 4, 6, 8, 10, 12, 14, 18, 24, 30):
        row(f"h = {h:2d} {names.get(h, ''):8s}", gap == h)
    print(" 4. twin primes only (pq = K^2 - 1), by the clock turn t log((p+2)/p)")
    chi_tw = [row(f"[{lo:5.3g},{hi:5.3g})", (gap == 2) & (turn >= lo) & (turn < hi)) for lo, hi in zip(bins, bins[1:])]
    for name, ch in (("all gaps by turn", chi_all), ("twins by turn", chi_tw)):
        ch = [c for c in ch if c is not None]
        print(f" chi2, {name} ({len(ch)} bins): " + ", ".join(f"{cols[k]} {sum(c[k] for c in ch):.1f}" for k in range(len(cols))))
