"""The even sector closed: Kuznetsov's tail and the Eisenstein term regularised together by one smooth window, against the
two-prime link weighted as Kuznetsov weights it.
Usage: uv run --with scipy --with numpy --with mpmath python -I evenwindow.py <maass_odd.json> <maass_even.json> [STEP] [HS]
  STEP: every STEP-th wave; HS: window widths, e.g. 1.5,3.

Kuznetsov (Iwaniec-Kowalski Thm 16.3; Motohashi's normalisation of the continuous part) for a window h(r) of width H about the
wave's own t (a Gaussian, with its mirror at -t), split by parity (the Eisenstein series are even), per unit of each sector's weight:
  odd:   E[lambda(M)] = Kl+_H(M) - Kl-_H(M)
  even:  E[lambda(M)] = ( Kl+_H(M) + Kl-_H(M) - (2 pi/t) < tau_ir(M) / |zeta(1+2ir)|^2 >_H ) / ( 1 + Kl_H(1) - (2 pi/t) < 1/|zeta(1+2ir)|^2 >_H ),
  (the odd sector divides by 1 + Kl_H(1) likewise; at small t the Eisenstein share alone can pass 1, and Kl_H(1) carries the
  correction to Weyl's law that keeps the even sector's weight positive),
  Kl+_H(M) = sum_c S(1, M; c)/c B(t, x) D_J,   Kl-_H(M) = sum_c S(1, -M; c)/c A(t, x) D_K,   x = 4 pi sqrt(M)/c,
  B = -2 pi Im J_{2it}(x)/sinh(pi t) (Liouville-Green), A = 4 cosh(pi t) K_{2it}(x) (Dunster), as in linkkuznetsov.py.
The Kloosterman kernels enter Kuznetsov's identity with the diagonal's density, r h(r), so their window is the Gaussian tilted by r:
to first order its centre moves from t to t + H^2/t (the diagonal itself, int r h = t int h, and the Eisenstein term are not tilted).
The window averages each Kloosterman term over r exactly enough to keep the turning point: K is Dunster's Ai(alpha(r)) with alpha
linear across the window, averaged by E[Ai(alpha + s Z)] = exp(s^6/12 + alpha s^2/2) Ai(alpha + s^4/4), s = alpha'(t) H; J has no
turning point and its Liouville-Green phase is averaged to second order (a first-order damping exp(-H^2 psi'^2/2) was tried and
failed the odd sector's control: against a numerical window average it was off by 0.14 at t = 50, H = 3). The Eisenstein term is
averaged over the same window by Gauss-Hermite quadrature (9 nodes); of tau_ir(p) tau_ir(q) = 2 cos(r log(q/p)) + 2 cos(r log pq)
the second part is damped by exp(-H^2 log^2(pq)/2) < e^-80 and left out. The tail and
the Eisenstein term are the two halves of one windowed identity, so neither is cut by hand. Two widths are printed: what moves
between them is what the window does not settle.

Kuznetsov's average weights wave j by |nu_j(1)|^2, proportional to 1/L(1, sym^2 u_j). Those weights are computed from the data:
L(1, sym^2 u) ~ prod_{p <= 1000} [(1 - 1/p)(1 - (lambda(p)^2 - 2)/p + 1/p^2)]^{-1} (the tail past 1000 is small: its variance is
about sum_{p > 1000} 1/p^2). The measured link C11 = mean a(p) a(q) is printed plain and weighted by 1/L(1, sym^2 u); the prediction
is averaged over the same (wave, p, q) with the same weights. The weighted comparison needs no reweighting of Kuznetsov's formula,
which in the even sector would multiply the Eisenstein term by sum tau(n^2)/n, a sum that grows like log n."""
import json, math, sys
import numpy as np
import mpmath as mp
from scipy.special import airy, airye

paths = {"odd": sys.argv[1], "even": sys.argv[2]}
STEP = int(sys.argv[3]) if len(sys.argv) > 3 else 1
HS = tuple(float(x) for x in sys.argv[4].split(",")) if len(sys.argv) > 4 else (1.5, 3.0)
HMIN = min(HS)
CABS = 4000
forms = {s: json.load(open(p))[::STEP] for s, p in paths.items()}
N = min(len(f["a"]) for S in forms.values() for f in S)
primes = [p for p in range(2, N + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
pairs = [(p, q) for i, p in enumerate(primes) for q in primes[i + 1:] if q - p <= 60]
Pp = np.array([p for p, q in pairs], dtype=np.int64)
Qq = np.array([q for p, q in pairs], dtype=np.int64)
Mpq = Pp * Qq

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


# the largest c any window needs: D < 1e-8 past arccosh(c/c*) = sqrt(ln(1e8)/2)/H, and arcsinh likewise
UK = math.cosh(math.sqrt(math.log(1e8) / 2) / HMIN)
UJ = math.sinh(math.sqrt(math.log(1e8) / 2) / HMIN)
UMAX = max(UK, UJ)
dropped = [0, 0]


def A_win(t, x, H):
    """Window average of 4 cosh(pi r) K_{2ir}(x) over r ~ N(t, H^2): Dunster's term with its Airy argument alpha(r) linear
    across the window, and E[Ai(alpha + s Z)] = exp(s^6/12 + alpha s^2/2) Ai(alpha + s^4/4), s = alpha'(t) H."""
    nu = 2 * t
    out = np.zeros_like(x)
    z = x / nu
    ok = z < 1 + 60 / nu ** (2 / 3)
    if ok.any():
        zeta, phi = zeta_phi(z[ok])
        al = nu ** (2 / 3) * zeta
        dal = (4 / 3) * nu ** (-1 / 3) * zeta - nu ** (2 / 3) / (t * phi ** 2)      # d alpha/dt, with zeta'(z) = 1/(z phi^2)
        sg = dal * H
        be = al + sg ** 4 / 4
        ex = sg ** 6 / 12 + al * sg ** 2 / 2
        pos = be > 0                                   # Ai(be) = airye(be) exp(-(2/3) be^(3/2)): join the exponents
        val = np.empty_like(be)
        val[pos] = np.exp(ex[pos] - (2 / 3) * be[pos] ** 1.5) * airye(be[pos])[0]
        val[~pos] = np.exp(np.minimum(ex[~pos], 700.0)) * airy(be[~pos])[0]
        out[ok] = 2 * math.sqrt(2) * math.pi * (1 + math.exp(-2 * math.pi * t)) * nu ** (-1 / 3) * phi * val
    return out


def B_win(t, x, H):
    """Window average of -2 pi Im J_{2ir}(x)/sinh(pi r) over r ~ N(t, H^2): the Liouville-Green phase to second order,
    E[exp(i(phi + phi1 s + phi2 s^2/2))] = exp(i phi) exp(-phi1^2 H^2/(2(1 - i phi2 H^2))) / sqrt(1 - i phi2 H^2)."""
    a2 = 4 * t * t + 0.25
    a = math.sqrt(a2)
    R = np.sqrt(x * x + a2)
    ph = R - a * np.arcsinh(a / x) - math.pi / 4
    k = 4 * t / a
    ph1 = -np.arcsinh(a / x) * k
    ph2 = -(k * k) / R
    den = 1 - 1j * ph2 * H * H
    g = np.exp(1j * ph) * np.exp(-ph1 ** 2 * H * H / (2 * den)) / np.sqrt(den)
    return -2 * math.sqrt(2 * math.pi) * R ** -0.5 * g.imag


def Kl(t, M, sign):
    """sum_c [S(1, M; c) <B>_H + sign S(1, -M; c) <A>_H]/c for each window width: shape (len(HS), len(M))."""
    sq = np.sqrt(M.astype(float))
    cstar = 2 * math.pi * sq / t
    out = np.zeros((len(HS), len(M)))
    order = np.argsort(cstar)
    for i0 in range(0, len(M), 96):
        ch = order[i0:i0 + 96]
        want = np.ceil(UMAX * cstar[ch])
        dropped[0] += int(np.maximum(want - CABS, 0).sum())
        dropped[1] += int(np.minimum(want, CABS).sum())
        cmax = int(min(CABS, max(1, want.max())))
        cs = np.arange(1, cmax + 1)
        x = 4 * math.pi * sq[ch, None] / cs[None, :]
        r = M[ch, None] % cs[None, :]
        Sp = KL[OFF[cs][None, :] + r] / cs[None, :]
        Sm = KL[OFF[cs][None, :] + (cs[None, :] - r) % cs[None, :]] / cs[None, :]
        for k, H in enumerate(HS):
            te = t + H * H / t        # the kernels are averaged with the diagonal's density r h(r): to first order the window's centre moves to t + H^2/t
            out[k, ch] = (Sp * B_win(te, x, H) + sign * Sm * A_win(te, x.ravel(), H).reshape(x.shape)).sum(axis=1)
    return out


GH_X, GH_W = np.polynomial.hermite_e.hermegauss(9)                      # nodes for N(0, 1), weights summing to sqrt(2 pi)
GH_W = GH_W / GH_W.sum()


def eis_window(t, H):
    """(< 1/|zeta(1+2ir)|^2 >, the nodes r_k and weights w_k / |zeta(1+2ir_k)|^2) for r ~ N(t, H^2)."""
    rs = t + H * GH_X
    iz = np.array([1.0 / float(abs(mp.zeta(1 + 2j * float(r))) ** 2) for r in rs])
    return (GH_W * iz).sum(), rs, GH_W * iz


def L1sym2(a):
    """L(1, sym^2 u) from the Euler product over p <= N."""
    v = 0.0
    for p in primes:
        lam2 = a[p - 1] ** 2
        x = 1.0 / p
        v -= math.log((1 - x) * (1 - (lam2 - 2) * x + x * x))
    return math.exp(v)


lp = np.log(Pp.astype(float))
lq = np.log(Qq.astype(float))
results = {}
dens = {s: [[] for _ in HS] for s in forms}
for sector, S in forms.items():
    sign = -1.0 if sector == "odd" else 1.0
    meas, pred, wts, turn, gap, Ls = [], [], [], [], [], []
    for f in S:
        t, a = f["r"], f["a"]
        kl = Kl(t, Mpq, sign)
        k1 = Kl(t, np.array([1], dtype=np.int64), sign)[:, 0]          # the sector's own Kloosterman terms at M = 1
        P = np.zeros_like(kl)
        for k, H in enumerate(HS):
            if sector == "even":
                mean_iz, rs, wiz = eis_window(t, H)
                tt = sum(w * 2 * np.cos(r * (lq - lp)) for r, w in zip(rs, wiz))   # slow part; cos(r log pq) is damped by exp(-H^2 log^2(pq)/2)
                den = 1 + k1[k] - (2 * math.pi / t) * mean_iz
                P[k] = (kl[k] - (2 * math.pi / t) * tt) / den
            else:
                den = 1 + k1[k]
                P[k] = kl[k] / den
            dens[sector][k].append(den)
        L = L1sym2(a)
        pred.append(P)
        meas.append(np.array([a[p - 1] * a[q - 1] for p, q in pairs]))
        wts.append(np.full(len(pairs), 1.0 / L))
        turn.append(t * np.log(Qq / Pp))
        gap.append(Qq - Pp)
        Ls.append(L)
    results[sector] = (np.concatenate(meas), np.concatenate(pred, axis=1), np.concatenate(wts), np.concatenate(turn),
                       np.concatenate(gap), np.array(Ls))

print(f"odd {len(forms['odd'])} and even {len(forms['even'])} waves (every {STEP}), {len(pairs)} pairs q - p <= 60 each; "
      f"windows H in {HS}; Kloosterman terms dropped past c = {CABS}: {dropped[0]} of {sum(dropped)}")
bins = [0, .25, .5, .75, 1, 1.5, 2, 3, 4, 6, 8, 12, 16, 1e9]
names = {2: "twins", 4: "cousins", 6: "sexy"}
for sector, (meas, pred, w, turn, gap, Ls) in results.items():
    print(f"=== {sector} waves: L(1, sym^2 u) over the waves: mean {Ls.mean():.3f}, sd {Ls.std():.3f}, range {Ls.min():.3f} to {Ls.max():.3f}")
    for k, H in enumerate(HS):
        d = np.array(dens[sector][k])
        print(f"   the sector's total weight per unit diagonal (H={H:g}): mean {d.mean():.3f}, range {d.min():.3f} to {d.max():.3f}")

    def stat(sel, weighted):
        ww = w[sel] if weighted else np.ones(sel.sum())
        W = ww.sum()
        m = (ww * meas[sel]).sum() / W
        neff = W * W / (ww * ww).sum()
        s = math.sqrt(((ww * (meas[sel] - m) ** 2).sum() / W) / neff)
        ks = [(ww * pred[k][sel]).sum() / W for k in range(len(HS))]
        return m, s, ks, sel.sum()

    # the data smoothed by the same window: D_j = sum_i G_H(t_i - t_j) w_i x_i / sum_i G_H(t_i - t_j) w_i, per pair
    nf = len(Ls)
    npair = len(pairs)
    X = meas.reshape(nf, npair)
    tw = np.array([turn.reshape(nf, npair)[j, 0] / math.log(Qq[0] / Pp[0]) for j in range(nf)])   # each wave's t
    wv = w.reshape(nf, npair)[:, 0]
    print(" -- the data smoothed by the same window as the prediction (weights 1/L(1, sym^2 u)); columns: smoothed data, Kuznetsov")
    for k, H in enumerate(HS):
        G = np.exp(-(tw[:, None] - tw[None, :]) ** 2 / (2 * H * H)) * wv[None, :]
        D = (G @ X) / G.sum(axis=1)[:, None]
        Df = D.ravel()
        chi = {"turn": 0.0, "twins": 0.0}
        nb = {"turn": 0, "twins": 0}
        print(f"  H = {H:g}: by the clock turn, all gaps, then twins")
        for key, extra in (("turn", None), ("twins", 2)):
            for lo, hi in zip(bins, bins[1:]):
                sel = (turn >= lo) & (turn < hi)
                if extra is not None:
                    sel &= gap == extra
                if sel.sum() < 100:
                    continue
                ww = w[sel]
                W = ww.sum()
                md = (ww * Df[sel]).sum() / W
                mp_ = (ww * pred[k][sel]).sum() / W
                # error of the smoothed mean: the raw scatter over the effective number of independent waves in the bin
                m0 = (ww * meas[sel]).sum() / W
                neff = W * W / (ww * ww).sum()
                se = math.sqrt(((ww * (meas[sel] - m0) ** 2).sum() / W) / neff)
                chi[key] += ((md - mp_) / se) ** 2
                nb[key] += 1
                print(f"   {'twins ' if extra else ''}[{lo:5.3g},{hi:5.3g})  {md:+.4f} +-{se:.4f}   {mp_:+.4f}")
        print(f"  chi2 (H={H:g}): all gaps {chi['turn']:.1f} on {nb['turn']} bins, twins {chi['twins']:.1f} on {nb['twins']} bins")
    for weighted in (True, False):
        tag = "weighted by 1/L(1, sym^2 u), as Kuznetsov weights" if weighted else "plain mean (harmonic prediction, for reference)"
        print(f" -- {tag}; columns: measured, Kuznetsov " + ", ".join(f"H={H:g}" for H in HS))
        chi = {"turn": np.zeros(len(HS)), "twins": np.zeros(len(HS))}
        nb = {"turn": 0, "twins": 0}
        print("  1. by the clock turn t log(q/p), all gaps")
        for lo, hi in zip(bins, bins[1:]):
            sel = (turn >= lo) & (turn < hi)
            if sel.sum() < 100:
                continue
            m, s, ks, n = stat(sel, weighted)
            chi["turn"] += np.array([((m - k) / s) ** 2 for k in ks])
            nb["turn"] += 1
            print(f"   [{lo:5.3g},{hi:5.3g})  {m:+.4f} +-{s:.4f} (n={n:7d})   " + "  ".join(f"{k:+.4f}" for k in ks))
        print("  2. by gap")
        for h in (2, 4, 6, 8, 10, 12, 14, 18, 24, 30):
            sel = gap == h
            m, s, ks, n = stat(sel, weighted)
            print(f"   h = {h:2d} {names.get(h, ''):8s} {m:+.4f} +-{s:.4f} (n={n:7d})   " + "  ".join(f"{k:+.4f}" for k in ks))
        print("  3. twin primes by the clock turn")
        for lo, hi in zip(bins, bins[1:]):
            sel = (gap == 2) & (turn >= lo) & (turn < hi)
            if sel.sum() < 100:
                continue
            m, s, ks, n = stat(sel, weighted)
            chi["twins"] += np.array([((m - k) / s) ** 2 for k in ks])
            nb["twins"] += 1
            print(f"   [{lo:5.3g},{hi:5.3g})  {m:+.4f} +-{s:.4f} (n={n:7d})   " + "  ".join(f"{k:+.4f}" for k in ks))
        for key in ("turn", "twins"):
            print(f"  chi2, {'all gaps' if key == 'turn' else 'twins'} by turn ({nb[key]} bins): " + ", ".join(f"H={H:g} {c:.1f}" for H, c in zip(HS, chi[key])))
