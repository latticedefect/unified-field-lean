"""Yang–Mills: stepping back. The proof runs the refinement backwards: from a grid as fine as you like, one exact rule replaces each
block of squares by one big square. Details wash out, one number survives and moves by a nearly even notch per step, so every start can be aimed
at the same value at one fixed size. The viewer should leave knowing why a limit exists, and why the same proof says nothing about a mass gap:
it ends on a quantity that can only shrink and is bounded below, which must settle but at no stated speed.

Claims (OpenAI = intake/raw/yangmills_ym/submissions/openai-20261028/submission):
- a new side is predicted from the parallel fine paths beside it, each carried into common frames at its two ends, by their average, with a
  small noise -> OpenAI YM/RG/Block.lean: `connector`, `prediction`, `noise`; YM/RG/Patch.lean `bondCost`, `predict` (best mean; block side
  odd, at least 3: `Patch.coarse`, `odd_side`). Drawn with three paths in a plane and flat arrows; the proof's block has all directions
- the chances add up to one -> YM/RG/Block.lean `density_total`, `isKernel`; the total is kept through every level `History.partition_eq`
- a question on the big grid has the same answer on the fine one -> `History.Transfer` (the new weight is the push of the old, exactly);
  .lake/ym_gap/YMGap/ReferenceLevel.lean:442 `exists_blocked`
- three rules for the small squares, tuned to the same first ratio ("equally tight"), give one curve when merged -> computed here in two dimensions, where merging squares is exact (merging
  multiplies the Fourier ratios of the twist: `RH.WeakCoupling.convW`, Dec25/WeakCoupling/BlockFlow.lean:139; `migdal_torus`)
- each step moves the coupling by slope times the log of the block side, up to a bounded drift; block sides differ, so "each doubling" and
  "nearly" -> `History.Transfer` (|beta(m+1) - beta(m) - slope log L| <= drift),
  slope 11 C/(24 pi^2) (YM/Pert/Asymptotics/RawAxis.lean `b0`); "every scale looks like the next" is the one-loop reason, classical
- starts are chosen so that all land on one value, `clock.bar`, at one fixed reference size (not an everyday one: bar > 650000,
  .lake/ym_gap ReferenceCoupling.final_bar_gt, dag/YM_MAP.md 8.4) -> `History.Selected.reaches`
- corrections and rare wild spots stay under an allowance that depends on neither the cutoff nor the box -> YM/RG/Activities.lean
  `Activities.Valid` (E: small field, K: large field), `History.Conv`, `Calendar.allowance`. The bars are a schematic drawing; the ringed
  squares are the largest twists of the simulated slice
- in any box the answers settle -> docs/checks.md (full UV convergence at fixed volume); the infinite box is along a subsequence only
- a ripple's size only shrinks and is at least zero, so it settles; the time is the grid's own, Euclidean ("imaginary time") -> YM/OS/Core.lean `norm_decrease`, `emerges`: no rate in the statement
- a steady rate is a mass gap; the proof does not have it -> docs/checks.md ("does not assert ... a mass gap"); open
- the two ripples -> computed: exp(-m t)(1 + t/a)^(-3/2) (energies above a floor) and (1 + t/b)^(-8) (energies down to zero; the power
  with which light's own energy density decorrelates), chosen to look alike at first
Changed from the last cut: the painted refinement and the tick list are gone; the picture is now the proof's own block step. The gap is
shown as "dies at a rate" against "dies" on one graph; the ladders of energies come last, as what the two rates are made of.
"""
from kit import *
import sec.p1_yangmills as p1
from sec.p1_yangmills import tiles, hand, qmul, qdag, RAMP

TITLE = 'Yang–Mills: stepping back'

BEATS = [
    ("A grid can always be made finer. So how do you prove that the answers settle? The new proof starts from a grid as fine as you like, "
     "and steps back.", 0.6),
    ("Each block of small squares becomes one big square. A new side listens to all the fine paths running beside it and takes their "
     "average, with a little noise.", 1.6),
    ("No chance is lost on the way. They still add up to one, so whatever you ask of the big grid has the same answer it had on the fine "
     "one.", 0.8),
    ("But details wash out. Here are three different rules for the smallest squares, set to hold equally tight. Merge four into one, "
     "then again, and all three give the same curve. One number survives: how tightly the twists are held.", 1.2),
    ("In four dimensions every scale looks almost like the next, so each doubling moves that number by nearly the same notch. Start finer, "
     "and you must start higher. Pick each start right, and they all land on the same value at one fixed size.", 1.0),
    ("The real work is what's left over: small corrections, and rare wild spots. The proof keeps both under an allowance that doesn't "
     "care how fine the grid is, or how big the box.", 0.8),
    ("So in any box the answers settle, and out comes a theory. Now follow a ripple in it, in the grid's kind of time, which is just one "
     "more direction of space. Its size can only shrink, and it can't go below zero. So it has to settle.", 0.6),
    ("That argument never says how fast. These two ripples both die. Count in factors of ten, and one falls at a steady rate forever, "
     "while the other keeps slowing down.", 1.4),
    ("A steady rate means the lightest particle has mass. The proof can't tell which of the two it has built. That's the mass gap, and "
     "it's still open.", 0.8),
    ("The fluid proof steps down through scales as well. What it claims to find at the bottom is a collapse.", 1.4),
]

NF, NC = 27, 9                                                   # the slice shown: 27 fine squares a side, blocks of 3


def block3(U):
    """One averaging step in the plane, block side 3: links [j, i, mu] of the 9 x 9 coarse grid whose sites are the fine sites 1 + 3 i.
    A coarse side is the normalised mean of three parallel fine paths, each carried back to the two ends sideways."""
    n = U.shape[0]
    X, Y = U[:, :, 0], U[:, :, 1]
    roll = lambda A, dx, dy: np.roll(np.roll(A, -dx, axis=1), -dy, axis=0)
    line = lambda A, k, ax: qmul(qmul(A, roll(A, k, 0)), roll(A, 2 * k, 0)) if ax == 0 else qmul(qmul(A, roll(A, 0, k)), roll(A, 0, 2 * k))
    out = []
    for mu in range(2):
        A, S = (X, Y) if mu == 0 else (Y, X)
        L = line(A, 1, mu)
        sx, sy = (0, 1) if mu == 0 else (1, 0)                    # sideways
        ex, ey = (3, 0) if mu == 0 else (0, 3)                    # along
        up = qmul(qmul(S, roll(L, sx, sy)), qdag(roll(S, ex, ey)))
        Sd = roll(S, -sx, -sy)
        dn = qmul(qmul(qdag(Sd), roll(L, -sx, -sy)), roll(Sd, ex, ey))
        M = L + up + dn
        out.append(M / np.linalg.norm(M, axis=-1, keepdims=True))
    V = np.stack(out, axis=2)
    k = (1 + 3 * np.arange(NC + 1)) % n
    return V[np.ix_(k, k)]


def plaquettes(X, Y):
    """Class angles of the unit squares of an open patch of links."""
    a = qmul(X[:-1, :-1], Y[:-1, 1:])
    b = qmul(Y[:-1, :-1], X[1:, :-1])
    return np.arccos(np.clip((a * b).sum(-1), -1, 1))


def ratios(w, kmax=60, n=4000):
    """Fourier ratios c_k / c_0 of a class weight w(theta) on SU(2): c_k = mean of w chi_k / (k + 1), against sin^2."""
    th = (np.arange(n) + 0.5) * math.pi / n
    h = w(th) * np.sin(th) ** 2
    k = np.arange(1, kmax + 2)[:, None]
    c = (h * np.sin(k * th) / (k * np.sin(th))).sum(1)
    return c / c[0]


def density(r, th):
    k = np.arange(1, len(r) + 1)[:, None]
    return (2 / math.pi) * np.sin(th) * (k * r[:, None] * np.sin(k * th)).sum(0)


def tune(fam, target, lo, hi):
    """The parameter of a family of weights whose first ratio is `target` (the ratio grows with the parameter)."""
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ratios(lambda t: fam(mid, t), 1)[1] < target else (lo, mid)
    return lo


def prepare(work):
    p1.prepare(work)
    path = data_path(work, 'p2_yangmills.npz')
    if os.path.exists(path):
        return
    U = np.load(data_path(work, 'p1_yangmills.npz'))['links'].astype(float)
    fine, coarse = [], []
    for u in U:
        s = np.s_[1:NF + 2, 1:NF + 2]
        fine.append(plaquettes(u[s][:, :, 0], u[s][:, :, 1]))
        V = block3(u)
        coarse.append(plaquettes(V[:, :, 0], V[:, :, 1]))
    # three rules for a small square with the same first ratio, and what merging does to them
    th = np.linspace(0, math.pi, 260)
    r1 = math.exp(-0.05)
    fams = [(lambda b, t: np.exp(b * (np.cos(t) - 1)), 0.5, 400.0),                      # Wilson's weight
            (lambda b, t: (t < 1 / b).astype(float), 0.35, 30.0),                        # any twist up to a limit, all alike
            (lambda b, t: np.exp(-((t - 1 / b) / 0.07) ** 2), 0.4, 60.0)]                # nearly always the same twist
    P = np.zeros((3, 3, len(th)))
    for i, (f, lo, hi) in enumerate(fams):
        b = tune(f, r1, lo, hi)
        r = ratios(lambda t: f(b, t), 400)
        P[i, 0] = np.interp(th, (np.arange(4000) + 0.5) * math.pi / 4000, (lambda x: f(b, x) * np.sin(x) ** 2)((np.arange(4000) + 0.5) * math.pi / 4000))
        P[i, 0] /= np.trapezoid(P[i, 0], th)
        for m in (1, 2):
            P[i, m] = density(r ** (4 ** m), th)
    np.savez(path, fine=np.array(fine, np.float32), coarse=np.array(coarse, np.float32), th=th, P=P)


@lru_cache(maxsize=1)
def data():
    return dict(np.load(data_path(workdir(), 'p2_yangmills.npz')))


def frame_of(A, t, rate=0.4):
    k = max(0.0, t / rate)
    i, f, n = int(k), k - int(k), len(A)
    return A[i % n] + (A[(i + 1) % n] - A[i % n]) * ease(f)


# ------------------------------------------------------------------------------------------------------- one side, three paths

HX = np.array([[0.42, 0.18, 0.30], [0.10, 0.35, 0.02], [-0.20, 0.25, 0.30]])       # turns of the fine sides along, rows below to above
VA, VB = (0.30, -0.42), (-0.15, 0.22)                                            # sideways sides at the two ends (down, up)
GX = np.array([3.2, 6.4, 9.6, 12.8])
GY = np.array([1.35, 4.5, 7.65])
START = 1.75


def path_pts(s):
    """The path that runs along row s: sideways from A, three sides along, sideways into B."""
    y0, y = GY[1], GY[s]
    P = [(GX[0], y0)] + ([(GX[0], y)] if s != 1 else []) + [(x, y) for x in GX[1:]] + ([(GX[3], y0)] if s != 1 else [])
    turns = ([VA[0] if s == 0 else VA[1]] if s != 1 else []) + list(HX[s]) + ([VB[0] if s == 0 else VB[1]] if s != 1 else [])
    return np.array(P), np.array(turns)


def listen(ax, t, B, a):
    """Beat 1: three fine paths carry the same arrow from one corner to the next; the new side takes the average."""
    for x in np.append(np.append(GX - 9.6, GX), GX + 9.6):
        ax.plot([x, x], [-3, 12], color='#2b3447', lw=2, alpha=a, zorder=0.5)
    for y in (GY[0] - 3.15, *GY, GY[2] + 3.15):
        ax.plot([-8, 24], [y, y], color='#2b3447', lw=2, alpha=a, zorder=0.5)
    u = B.q(1, 3.2, 4.2)
    ends = []
    for s, col in ((0, '#7fb2e6'), (1, BLUE), (2, '#9adbe8')):
        P, tr = path_pts(s)
        n = len(tr)
        x, y = partial(P[:, 0], P[:, 1], u)
        glow(ax, x, y, col, a * 0.85, lw=4, r=2, zorder=2)
        d = np.concatenate([[0], np.cumsum(np.hypot(*np.diff(P, axis=0).T))])
        L = u * d[-1]
        ang = START + sum(tr[k] * min(1, max(0, (L - d[k]) / (d[k + 1] - d[k]))) for k in range(n))
        ends.append(START + tr.sum())
        if 0 < u < 1:
            p = (np.interp(L, d, P[:, 0]), np.interp(L, d, P[:, 1]))
            ax.add_patch(mp.Circle(p, 0.5, fc=BG, ec=col, lw=1.8, alpha=0.9 * a, zorder=5))
            hand(ax, p[0], p[1], ang, col, a, r=0.46, lw=3.4, zorder=6)
    q = B.q(1, 7.4, 0.8)                                          # they arrive, and are averaged
    m = math.atan2(sum(math.sin(e) for e in ends), sum(math.cos(e) for e in ends))
    B0 = np.array([GX[3], GY[1]])
    f = ease((u - 0.97) / 0.03)
    for c in (np.array([GX[0], GY[1]]), B0):
        ax.add_patch(mp.Circle(c, 0.86, fc='#121722', ec=WHITE, lw=2.4, alpha=a, zorder=4))
    hand(ax, GX[0], GY[1], START, WHITE, a, r=0.78, lw=4.5, zorder=6)
    if f > 0:
        for e, col in zip(ends, ('#7fb2e6', BLUE, '#9adbe8')):
            hand(ax, *B0, e, col, a * f * (1 - 0.6 * q), r=0.78, lw=3, zorder=6)
    if q > 0:
        nz = 0.16 * math.sin(2.1 * t) + 0.09 * math.sin(5.3 * t + 1)
        w = 0.30
        ang = np.linspace(m - w, m + w, 20)
        ax.add_patch(mp.Polygon(np.vstack([[B0], B0 + 0.84 * np.column_stack([np.cos(ang), np.sin(ang)])]), closed=True, fc=GOLD, alpha=0.30 * a * q,
                                zorder=5.5))
        hand(ax, *B0, m + nz * B.q(1, 8.4, 0.8), GOLD, a * q, r=0.82, lw=6, zorder=7)
        x, y = partial([GX[0] + 0.9, GX[3] - 0.9], [GY[1]] * 2, B.q(1, 7.6, 1.2))
        glow(ax, x, y, GOLD, a * q, lw=9, r=3, zorder=3)
        txt(ax, 8.0, GY[1] + 0.62, 'the new side', a * B.q(1, 8.2, 0.7), size=26, color=GOLD, ha='center')


def chances(ax, t, B, a):
    """Beat 2: one fine picture, the big pictures it can become, and their chances."""
    D = data()
    x0, y0, S = 0.9, 1.35, 6.2
    tiles(ax, D['fine'][0], x0, y0, S, a, wedges=False)
    pr = np.array([0.38, 0.27, 0.20, 0.15])
    ys = np.array([6.55, 4.75, 2.95, 1.15])
    X, s = 9.7, 1.6
    rng = np.random.default_rng(4)
    done = 0.0
    txt(ax, 0.6, 8.35, 'the big pictures and their chances: schematic', a * B.q(2, 0.9, 0.8), size=18, color=GREY)
    Bx, Bw, By, Bh = 13.6, 0.95, 1.35, 6.2
    for k in range(4):
        q = a * B.q(2, 0.9 + 0.55 * k, 0.8)
        if q <= 0:
            continue
        th = np.clip(D['coarse'][0] + rng.normal(0, 0.16, (NC, NC)), 0.02, 3.1)
        yc = ys[k] + s / 2
        P0, P1 = np.array([x0 + S + 0.1, y0 + S / 2]), np.array([X - 0.12, yc])
        u = np.linspace(0, 1, 40)
        bx = P0[0] + (P1[0] - P0[0]) * u
        by = P0[1] + (P1[1] - P0[1]) * (u * u * (3 - 2 * u))
        i = int(40 * min(1, B.q(2, 0.9 + 0.55 * k, 0.8))) + 1
        ax.plot(bx[:i], by[:i], color=GOLD, lw=36 * pr[k], alpha=0.55 * q, solid_capstyle='butt', zorder=1)
        tiles(ax, th, X, ys[k], s, q, wedges=False, zorder=2)
        g = B.q(2, 3.6 + 0.4 * k, 0.8)                             # its chance flies to the column on the right
        yb = By + Bh * done
        done += pr[k]
        if g > 0:
            x1, y1 = lerp(X + s + 0.2, Bx, g), lerp(yc - Bh * pr[k] / 2, yb, g)
            ax.add_patch(mp.Rectangle((x1, y1 + 0.03), Bw, Bh * pr[k] - 0.06, fc=GOLD, alpha=(0.55 + 0.1 * (k % 2)) * a * min(1, 2 * g), zorder=3))
    q = a * B.q(2, 3.4, 0.7)
    ax.plot([Bx, Bx, Bx + Bw, Bx + Bw], [By + Bh, By, By, By + Bh], color=WHITE, lw=2.5, alpha=q, zorder=4)
    q = a * B.q(2, 5.6, 0.6)
    ax.plot([Bx - 0.15, Bx + Bw + 0.15], [By + Bh] * 2, color=GREEN, lw=3.5, alpha=q, zorder=4)
    txt(ax, Bx + Bw / 2, By + Bh + 0.45, 'exactly one', q, size=24, color=GREEN, ha='center')


# --------------------------------------------------------------------------------------------------------------- details wash out

COL3 = ('#b48ae0', BLUE, '#5cd0b3')


def wash(ax, t, B, a):
    D = data()
    th, P = D['th'], D['P']
    x0, y0, w, h = 7.4, 1.7, 7.9, 5.6
    ax.plot([x0, x0 + w], [y0, y0], color=GREY, lw=1.8, alpha=a)
    txt(ax, x0, y0 - 0.45, 'calm', a, size=22, color=GREY)
    txt(ax, x0 + w, y0 - 0.45, 'wild', a, size=22, color=GREY, ha='right')
    txt(ax, x0 + w / 2, y0 - 0.45, 'twist of a square', a, size=22, color=GREY, ha='center')
    m1, m2 = B.q(3, 6.1, 1.3), B.q(3, 8.0, 1.3)
    lev = m1 + m2
    k = min(1, int(lev))
    f = lev - k if lev < 2 else 1.0
    C = [P[i, k] * (1 - f) + P[i, k + 1] * f for i in range(3)]
    q = B.q(3, 10.8, 0.8)                                          # one number left: let it breathe
    sg = 0.8 * (1 + 0.45 * q * math.sin(1.5 * max(0.0, B.u(3) - 10.8)))
    kk = np.arange(0, 60)
    lim = density(np.exp(-sg * kk * (kk + 2) / 3), th)
    top = max(c.max() for c in C)
    for i in range(3):
        y = C[i] * (1 - q) + lim * q
        fr = B.q(3, 1.4 + 0.8 * i, 1.0)
        X, Y = partial(x0 + w * th / math.pi, y0 + h * np.minimum(y / top, 1.08), fr)
        if fr > 0:
            ax.fill_between(X, y0, Y, color=COL3[i], alpha=(0.16 - 0.03 * i) * a, lw=0)
            glow(ax, X, Y, mix(COL3[i], YELLOW, q), a, lw=5.0 - 1.3 * i, r=1, zorder=3 + i)
    # the squares that are being merged
    cx, cy, S = 3.6, 4.7, 4.8
    for j, (c, g) in enumerate(((4, 1 - m1), (2, m1 * (1 - m2)), (1, m2))):
        if g <= 0:
            continue
        s = S / c
        for p in range(c):
            for r_ in range(c):
                x1, y1 = cx - S / 2 + p * s, cy - S / 2 + r_ * s
                ax.add_patch(mp.Rectangle((x1 + 0.03 * s, y1 + 0.03 * s), 0.94 * s, 0.94 * s, fc='#1d3a5c', ec=WHITE, lw=1.4 + 0.6 * j,
                                          alpha=0.85 * a * g))
                swirl(ax, x1 + s / 2, y1 + s / 2, 0.27 * s, 1.2 * t / (1 + 0.6 * j), a * g, lw=2.2 + 1.2 * j)
    txt(ax, cx, 1.65, 'merge four into one', a * B.q(3, 5.9, 0.6), size=24, color=GREY, ha='center')
    txt(ax, 0.6, 8.35, 'computed in two dimensions, where the merging is exact', a * B.q(3, 1.2, 0.8), size=20, color=GREY)
    if q > 0:                                                      # the number that survives: the spread
        c = np.cumsum(lim) / lim.sum()
        l, r = np.interp([0.16, 0.84], c, th)
        yy = y0 + 0.36 * h
        for d0, d1 in ((l, r), (r, l)):
            arrow(ax, x0 + w * (d0 + d1) / 2 / math.pi, yy, x0 + w * d1 / math.pi, yy, a * q, YELLOW, lw=4, head=24, zorder=8)
        txt(ax, x0 + w * (l + r) / 2 / math.pi, yy - 0.5, 'how tightly held', a * q, size=26, color=YELLOW, ha='center', zorder=9)


def swirl(ax, X, Y, r, ph, a, color=GOLD, lw=2.5):
    """A round arrow: the twist of one square."""
    if a <= 0:
        return
    u = np.linspace(0.3, 5.4, 36) + ph
    ax.plot(X + r * np.cos(u), Y + r * np.sin(u), color=color, lw=lw, alpha=a, zorder=3)
    e, hs = u[-1], 0.30 * r + 0.02
    ax.add_patch(mp.Polygon([(X + r * math.cos(e) - hs * math.sin(e), Y + r * math.sin(e) + hs * math.cos(e)),
                             (X + (r + 0.8 * hs) * math.cos(e), Y + (r + 0.8 * hs) * math.sin(e)),
                             (X + (r - 0.8 * hs) * math.cos(e), Y + (r - 0.8 * hs) * math.sin(e))], color=color, alpha=a, zorder=3))


# ------------------------------------------------------------------------------------------------------------ the even notches

LX, LY, DX, DY = 2.3, 2.75, 1.55, 0.60                             # the fixed end of the ladder, and one step on it
HT = LY + DY * np.concatenate([[0], np.cumsum(1 + 0.16 * np.sin(2.3 * np.arange(8) + 0.7))])       # nearly even notches


def ladder(ax, t, B, a, shrink=0.0):
    N = 8
    arrow(ax, LX - 0.6, LY - 0.75, LX - 0.6, 8.0, a, GREY, lw=1.8, head=14)
    ax.text(LX - 1.05, 5.2, 'how tightly held', color=GREY, fontsize=22, rotation=90, ha='center', va='center', alpha=a)
    for m in range(N + 1):
        s = max(0.07, 0.98 * 0.5 ** m)
        ax.add_patch(mp.Rectangle((LX + m * DX - s / 2, 1.45 - s / 2), s, s, fc='#1d3a5c', ec=WHITE, lw=1.6, alpha=a * B.q(4, 0.15 * m, 0.5)))
    txt(ax, 15.4, 8.35, 'schematic', a, size=18, color=GREY, ha='right')
    txt(ax, LX, 0.72, 'one fixed size', a, size=20, color=GREY, ha='center')
    txt(ax, LX + N * DX, 0.95, 'finer and finer', a, size=20, color=GREY, ha='right')
    q = B.q(4, 1.6, 3.0)
    for m in range(N):                                            # the notches
        g = min(1, max(0, q * N - m)) * a
        if g <= 0:
            continue
        x, y = LX + m * DX, HT[m]
        ax.add_patch(mp.Rectangle((x, LY - 0.75), DX, y - LY + 0.75, fc=GOLD, alpha=0.10 * g, zorder=1))
        ax.plot([x, x + DX, x + DX], [y, y, HT[m + 1]], color=GOLD, lw=4, alpha=0.9 * g, zorder=2, solid_joinstyle='round')
    txt(ax, LX + 5.3 * DX, HT[3], 'nearly the same notch', a * B.q(4, 5.0, 0.7), size=24, color=GOLD)
    for i, (n, st, col) in enumerate(((4, 6.8, '#9adbe8'), (6, 8.2, BLUE), (8, 9.7, '#5f8fe0'))):
        u = B.u(4) - st if B.on(4) and not B.on(5) else (99 if B.on(5) else -1)
        if u < 0:
            continue
        per = 0.34
        k = min(n, u / per)
        i0, f = int(k), k - int(k)
        x = LX + (n - i0 - ease(f)) * DX if i0 < n else LX
        lo = n - i0
        y = HT[lo] + (HT[lo - 1] - HT[lo]) * ease(f) if i0 < n else LY
        hop = 0.35 * math.sin(math.pi * f) if i0 < n else 0
        glowdot(ax, LX + n * DX, HT[n], col, 0.9 * a, ms=12, r=1, zorder=5)
        o = 0.13 + 0.13 * i                                        # its trail, a little above the stairs
        xs, ys = [LX + n * DX], [HT[n] + o]
        for j in range(i0):
            xs += [LX + (n - j) * DX, LX + (n - j - 1) * DX]
            ys += [HT[n - j - 1] + o] * 2
        ax.plot(xs, ys, color=col, lw=3, alpha=0.75 * a, zorder=3)
        if i0 < n:
            glowdot(ax, x, y + hop, col, a, ms=22, r=2, zorder=6)
    if B.on(4):
        q = B.q(4, 8.3, 0.8) * a
        glowdot(ax, LX, LY, GREEN, q, ms=22, r=3, zorder=7)
        txt(ax, LX + 0.45, LY - 0.42, 'one theory', q, size=24, color=GREEN)


def leftovers(ax, t, B, a):
    """Beat 5: the wild spots of the simulated slice, ringed; and the leftovers at each level under one allowance."""
    D = data()
    x0, y0, S = 0.9, 1.5, 5.9
    F = D['fine'][3]
    tiles(ax, F, x0, y0, S, 0.8 * a, wedges=False)
    cut = np.sort(F.ravel())[-9]
    q = B.q(5, 3.4, 0.9)
    s = S / NF
    for j, i in np.argwhere(F >= cut):
        ax.add_patch(mp.Circle((x0 + (i + 0.5) * s, y0 + (j + 0.5) * s), (0.42 + 0.9 * (1 - q)), fc='none', ec=RED, lw=3, alpha=a * q, zorder=5))
    txt(ax, x0 + S / 2, y0 + S + 0.4, 'rare wild spots', a * q, size=24, color=RED, ha='center')
    X, Y0, DXX = 8.6, 1.9, 0.86
    H = lambda m: 4.6 * (1 + 0.42 * m) ** (-0.62)                  # the allowance falls as the coupling's number rises
    for m in range(8):
        g = a * B.q(5, 0.6 + 0.12 * m, 0.6)
        sz = 0.62 * 0.8 ** m + 0.05
        ax.add_patch(mp.Rectangle((X + m * DXX - sz / 2, 1.25 - sz / 2), sz, sz, fc='#1d3a5c', ec=WHITE, lw=1.4, alpha=g))
        v = H(m) * (0.55 + 0.16 * math.sin(1.3 * t + 1.7 * m) + 0.10 * math.sin(2.9 * t + 0.6 * m))
        w = 0.16 * H(m) * (0.7 + 0.3 * math.sin(2.1 * t + m))
        ax.add_patch(mp.Rectangle((X + m * DXX - 0.28, Y0), 0.56, v, fc=BLUE, alpha=0.75 * g))
        ax.add_patch(mp.Rectangle((X + m * DXX - 0.28, Y0 + v), 0.56, w * q, fc=RED, alpha=0.85 * g))
    ax.plot([X - 0.5, X + 7.5 * DXX], [Y0, Y0], color=GREY, lw=1.6, alpha=a)
    m = np.linspace(-0.4, 7.4, 100)
    x, y = partial(X + m * DXX, Y0 + H(m) * 1.02, B.q(5, 5.4, 1.6))
    if B.q(5, 5.4, 1.6) > 0:
        glow(ax, x, y, TEAL, a, lw=4, r=2, zorder=6)
    txt(ax, 11.4, 6.1, 'the allowance', a * B.q(5, 6.2, 0.7), size=26, color=TEAL)
    txt(ax, 11.4, 5.5, 'any grid, any box', a * B.q(5, 8.2, 0.7), size=22, color=TEAL)
    txt(ax, 15.3, 0.75, 'bars: schematic', a * B.q(5, 1.0, 0.8), size=18, color=DIM, ha='right')


# --------------------------------------------------------------------------------------------------------------- dies, at a rate?

RX, RY, RW, RH = 7.6, 1.5, 7.4, 6.1
VIOLET = '#c9a0e8'
TT = np.linspace(0, 10, 400)
GAPPED = np.exp(-1.45 * TT) * (1 + TT / 1.2) ** -1.5
LIGHTY = (1 + TT / 3.1) ** -8.0


def ripple(ax, cx, cy, A, t, col, a, size):
    """A round ripple of height A on a sheet: it only sinks, as things do in imaginary time."""
    g = np.linspace(-2.6, 2.6, 44)
    X, Z = np.meshgrid(g, g)
    R = np.hypot(X, Z)
    Y = 0.85 * A * np.cos(4.2 * R) * np.exp(-0.32 * R ** 2) if A > 0 else 0 * R
    S = Scene3(rot3(0.5 + 0.16 * math.sin(0.5 * t), 0.75), cx, cy, 0.80 * size)
    S.surface(X, Y, Z, col, spec=0.25)
    S.draw(ax, a)


def rate(ax, t, B, a):
    lg = B.q(7, 5.2, 2.0)                                          # the scale turns from plain to factors of ten
    dec = 6.6

    def yy(v):
        return RY + RH * ((1 - lg) * v + lg * np.maximum(0.0, 1 + np.log10(v) / dec))
    arrow(ax, RX, RY, RX + RW + 0.4, RY, a, GREY, lw=1.8, head=14)
    arrow(ax, RX, RY, RX, RY + RH + 0.4, a, GREY, lw=1.8, head=14)
    txt(ax, RX + RW, RY - 0.42, 'imaginary time', a, size=22, color=GREY, ha='right')
    ax.text(RX - 1.05, RY + RH / 2, 'size of the ripple', color=GREY, fontsize=22, rotation=90, ha='center', va='center', alpha=a)
    for k in range(7):                                            # the marks: factors of ten
        y = float(yy(10.0 ** -k))
        ax.plot([RX, RX + RW], [y, y], color='#2b3447', lw=1.4, alpha=a * lg, zorder=0.5)
        if k:
            txt(ax, RX - 0.12, y, r'$\div 10$' if k == 1 else (r'$\div %s$' % ('10^{%d}' % k)), a * lg, size=18, color=GREY, ha='right')
    # beat 6: one ripple; its size only goes down, and the floor holds it
    p = B.q(6, 8.9, 5.0) if not B.on(7) else 1.0
    n = max(2, int(p * len(TT) * (0.45 if lg == 0 else 1.0)))
    fl = B.q(6, 11.3, 0.8) * (1 - lg)
    ax.plot([RX, RX + RW], [RY] * 2, color=RED, lw=5, alpha=0.8 * a * fl, zorder=2)
    txt(ax, RX + RW - 0.1, RY + 0.4, "can't go below zero", a * fl * (1 - B.q(7, 0.0, 0.8)), size=22, color=RED, ha='right')
    f1 = B.q(7, 2.0, 1.4)
    g = GAPPED
    keep = np.log10(g) > -dec
    span = 4.5 + 5.5 * lg
    x = RX + RW * TT / span
    keep = keep & (TT <= span)
    if p > 0:
        m = keep[:n]
        glow(ax, x[:n][m], yy(g[:n][m]), GREEN, a, lw=4.5, r=2, zorder=4)
        if p < 1:
            i = n - 1
            glowdot(ax, x[i], yy(g[i]), GREEN, a, ms=14, r=2, zorder=6)
            arrow(ax, x[i] + 0.35, float(yy(g[i])) + 1.0, x[i] + 0.35, float(yy(g[i])) + 0.25, a * (1 - fl), WHITE, lw=3.4, head=20)
    if f1 > 0:
        i = max(2, int(f1 * len(TT)))
        i = max(2, int(i * (0.45 if lg == 0 else 1.0)))
        m = TT[:i] <= span
        glow(ax, x[:i][m], yy(LIGHTY[:i])[m], VIOLET, a, lw=4.5, r=2, zorder=3)
    q = a * B.q(7, 7.6, 0.8)
    txt(ax, RX + 0.5, RY + 1.0, 'a steady rate', q, size=26, color=GREEN)
    k = 300
    txt(ax, 15.3, float(yy(LIGHTY[k])) + 1.0, 'slower and slower', q, size=26, color=VIOLET, ha='right')
    d = a * B.q(6, 4.4, 1.0) * (1 - B.q(6, 8.7, 0.9)) if not B.on(7) else 0.0
    if d > 0:                                                      # the grid's time is a fourth direction like the other three
        for an in (0.55, 1.0, 1.45):
            arrow(ax, RX, RY, RX + 4.6 * math.cos(an), RY + 4.6 * math.sin(an), d, WHITE, lw=3, head=20)
        txt(ax, RX + 4.75 * math.cos(1.0) + 0.1, RY + 4.75 * math.sin(1.0) + 0.3, 'space', d, size=26, color=WHITE)
        arrow(ax, RX, RY, RX + 4.6, RY, d * B.q(6, 5.6, 0.9), YELLOW, lw=5, head=26, zorder=6)
        txt(ax, RX + 4.8, RY + 0.4, 'one more', d * B.q(6, 6.4, 0.8), size=26, color=YELLOW)
    # the ripples themselves, sheets that swing and die with the curves
    qr = a * (1 - B.q(8, 0.0, 0.6))
    if qr > 0:
        two = B.q(7, 1.4, 1.2)
        clock = (TT[min(n - 1, 399)] if p > 0 else 0.0) if not B.on(7) else min(9.9, 0.8 * B.u(7))
        for v, col, yc, w_ in ((GAPPED, GREEN, 4.6 + 1.6 * two, 1.0), (LIGHTY, VIOLET, 2.7, two)):
            if w_ <= 0:
                continue
            A = float(np.interp(clock, TT, v))
            A = (1 - lg) * A + lg * max(0.0, 1 + math.log10(max(A, 1e-9)) / dec)
            ripple(ax, 3.2, yc, A, t, col, qr * w_, 1.0 - 0.22 * two)
    # beat 8: what each would be made of
    q = a * B.q(8, 0.4, 0.9)
    if q > 0:
        for X, col, lo, lab in ((2.0, GREEN, 1.5, 'mass'), (4.4, VIOLET, 0.0, 'like light')):
            ax.plot([X - 0.85, X + 0.85], [RY, RY], color=WHITE, lw=4, alpha=q)
            for v in np.linspace(lo, 5.0, 26 if lo else 40):
                ax.plot([X - 0.85, X + 0.85], [RY + v] * 2, color=col, lw=1.8, alpha=0.75 * q)
            if lo:
                for s in (1, -1):
                    arrow(ax, X, RY + lo / 2, X, RY + lo / 2 + s * (lo / 2 - 0.06), q, YELLOW, lw=3, head=18)
            txt(ax, X, RY + 5.45, lab, q, size=24, color=col, ha='center')
        txt(ax, 3.2, RY - 0.42, 'energies it can have', q, size=20, color=GREY, ha='center')
        o = a * B.q(8, 6.6, 0.8)
        txt(ax, 3.2, 7.75, 'which one?  open', o, size=30, color=RED, ha='center')


def descend(fig, t, B):
    """Beat 9: down through the scales, turning, to a point."""
    ax = cam(fig, zorder=3)
    a = B.q(9, 0.2, 0.9)
    z = 1.05 * B.u(9)
    for k in range(-3, 13):
        e = k + (z % 1.0)
        s = 11.0 * 0.62 ** (13 - e - 4)
        if s > 26 or s < 0.03:
            continue
        rot = 0.34 * (13 - e) * B.q(9, 1.2, 2.5)
        c = np.array([(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)]) * s / 2
        R = np.array([[math.cos(rot), -math.sin(rot)], [math.sin(rot), math.cos(rot)]])
        c = c @ R.T
        f = min(1, max(0.0, (13 - e - 2) / 9))
        ax.plot(8 + c[:, 0], 4.5 + c[:, 1], color=mix(BLUE, RED, f), lw=2.6, alpha=a * min(1, (26 - s) / 8), zorder=2)
    glowdot(ax, 8, 4.5, RED, a * B.q(9, 2.0, 1.5), ms=20, r=4)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    D = data()
    top = cam(fig, zorder=5)
    b1 = B.s(1)
    if t < b1 + 2.4:
        # the fine slice, seen close and then from further back; then in on one side of a block
        s = 9.6 / 3                                              # a fine square in the world of beat 1
        fx, fy = GX[0] - s * (3 * 4), GY[1] - s * (3 * 4) - s * 0
        size = s * NF
        cx, cy = 8.0, 4.5
        view = keyed(t, [(0, (cx, cy, 15.0)), (0.9, (cx, cy, 15.0)), (B.s(0) + 7.2, (fx + 0.13 * size, fy + size / 2, 1.05 * size)),
                         (b1 - 0.2, (fx + 0.13 * size, fy + size / 2, 1.05 * size)), (b1 + 2.2, (cx, cy, 9.0))])
        ax = cam(fig, *view)
        af = ease((t - 0.2) / 1.2) * (1 - ease((t - b1 - 1.1) / 1.3))
        m = B.q(0, 7.2, 1.0) if B.on(0) else 0.0
        tiles(ax, frame_of(D['fine'], t), fx, fy, size, af, wedges=False)
        g = ease((t - B.s(0) - 7.0) / 1.2) * (1 - ease((t - b1 - 1.4) / 1.0)) if t > B.s(0) + 7.0 else 0.0
        if g > 0:                                                 # the blocks
            for k in range(NC + 1):
                ax.plot([fx + 3 * s * k] * 2, [fy, fy + size], color=GOLD, lw=3.0, alpha=0.9 * g, zorder=3)
                ax.plot([fx, fx + size], [fy + 3 * s * k] * 2, color=GOLD, lw=3.0, alpha=0.9 * g, zorder=3)
        heading(top, 'Yang–Mills: stepping back', B.a(0, 0.8) * (1 - B.q(0, 5.2, 0.8)))
        q = B.q(0, 6.4, 0.9) * (1 - ease((t - b1) / 0.6))
        txt(top, 1.0, 5.1, 'the finest grid', q, size=28, color=WHITE)
        txt(top, 1.0, 4.4, 'in blocks', q * B.q(0, 7.2, 0.8), size=28, color=GOLD)
    if B.on(1) and B.u(1) > 0.8 and not (B.on(2) and B.u(2) > 0.9):
        listen(cam(fig, 8.0, 4.5, 9.0, zorder=2), t, B, B.q(1, 1.0, 1.4) * (1 - B.q(2, 0.0, 0.8)))
    ax = cam(fig, zorder=3)
    if B.on(2) and not (B.on(3) and B.u(3) > 0.9):
        chances(ax, t, B, B.q(2, 0.3, 0.8) * (1 - B.q(3, 0.0, 0.8)))
    if B.on(3) and not (B.on(4) and B.u(4) > 0.9):
        wash(ax, t, B, B.q(3, 0.4, 0.8) * (1 - B.q(4, 0.0, 0.8)))
    if B.on(4) and not (B.on(5) and B.u(5) > 0.9):
        ladder(ax, t, B, B.q(4, 0.3, 0.8) * (1 - B.q(5, 0.0, 0.8)))
    if B.on(5) and not (B.on(6) and B.u(6) > 0.9):
        leftovers(ax, t, B, B.q(5, 0.3, 0.8) * (1 - B.q(6, 0.0, 0.8)))
    if B.on(6) and not (B.on(9) and B.u(9) > 0.9):
        q = B.q(6, 0.4, 0.9) * (1 - B.q(6, 3.2, 0.8))
        if q > 0:
            u = B.u(6)
            k = min(3, int(max(0.0, u - 0.5) / 0.6))
            tiles(ax, p1.twists((8, 16, 32, 32)[k], t), 1.4, 1.6, 6.0, q, wedges=False)
            ax.add_patch(mp.Rectangle((1.4, 1.6), 6.0, 6.0, fc='none', ec=GREEN, lw=4, alpha=q))
            txt(ax, 8.4, 4.6, 'the limit exists', q * B.q(6, 1.0, 0.8), size=40, color=GREEN)
            txt(ax, 8.4, 3.75, 'in any box', q * B.q(6, 1.3, 0.8), size=26, color=GREY)
        rate(ax, t, B, B.q(6, 3.6, 0.9) * (1 - B.q(9, 0.0, 0.8)))
    if B.on(9):
        descend(fig, t, B)
