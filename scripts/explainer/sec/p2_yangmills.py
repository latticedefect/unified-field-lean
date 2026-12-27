"""Yang–Mills: stepping back. The proof runs the refinement backwards: from a grid as fine as you like, one exact rule replaces each
block of squares by one big square. Details wash out, one number survives and moves by a nearly even notch per step, so every start can be aimed
at the same value at one fixed size. The viewer should leave knowing why a limit exists, and why the same proof says nothing about a mass gap:
it ends on a quantity that can only shrink and is bounded below, which must settle but at no stated speed.

Claims (OpenAI = intake/raw/yangmills_ym/submissions/openai-20261028/submission):
- a new side is predicted from the parallel fine paths beside it, each carried into common frames at its two ends, by their average, with a
  small noise -> OpenAI YM/RG/Block.lean: `connector`, `prediction`, `noise`; YM/RG/Patch.lean `bondCost`, `predict` (best mean; block side
  odd, at least 3: `Patch.coarse`, `odd_side`). Drawn with three paths in a plane and flat arrows; the proof's block has all directions
- the chances add up to one -> YM/RG/Block.lean `density_total`, `isKernel`; the total is kept through every level `History.partition_eq`
- one fine picture goes to many big ones, each with a chance, because of the noise -> the kernel of YM/RG/Block.lean (`density_total`: total one)
- for each question on the big grid there is one on the fine grid with the same mean: the big one, averaged over the big pictures the fine one can become
  -> .lake/ym_gap/YMGap/ReferenceLevel.lean:442 `exists_blocked`, :432 `integral_levelLaw_step`; `History.Transfer` (the new weight is the push of the old).
  It is not the same loop asked of the fine grid (in two dimensions, without noise: 0.500 against 0.710)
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
- the yellow loop of beat 2 is one such question, asked of each big picture; the answers run back to the fine one, each with its chance (the size of the dot); drawn
- in any box the answers settle -> docs/checks.md (full UV convergence at fixed volume)
- in endless space a theory comes out too, perhaps not the only one -> docs/checks.md (extracted IR convergence, along a subsequence of boxes; "neither a unique
  phase nor a unique thermodynamic limit is inferred"). The two endless sheets are a drawing: the simulated slice laid side by side, at two moments
- a ripple's size only shrinks and is at least zero, so it settles; the time is the grid's own, Euclidean ("imaginary time") -> YM/OS/Core.lean `norm_decrease`, `emerges`: no rate in the statement
- a steady rate is a mass gap; the proof does not have it -> docs/checks.md ("does not assert ... a mass gap"); open
- the rougher way of stepping back is Migdal and Kadanoff's: raise the weight of a square to the fourth power, then glue four into one ->
  Vendor/Whole/Dec25/WeakCoupling/BlockFlow.lean `mkStep`; from Wilson's weight at every coupling some number of steps gives a theory on the grid, in four
  dimensions, with a gap that does not depend on the size of the box -> Dec25/WeakCoupling/BlockGap.lean:83 `mk_infl`, `mk_uniformGapW`; SU(2) only
- the bridge back is missing: the step is exact in two dimensions and an approximation in four, and nothing bounds its error -> `BlockRateAbove` in the same file is
  the comparison, a hypothesis, not proved; the arch on screen is a drawing of it
- the five falling lines -> computed (`rough_flow`): `mkStep` from Wilson's weights at beta 1 to 5; the height is the curvature of the weight's logarithm at no twist
  (beta itself at the start), true to scale down to the last point; the green begins at height 0.1, below which all five have come in, and a line turns green at the first step where 14 (1 - c)/(1 + c) < 1, the condition of `mk_infl`, holds
- the two ripples -> computed: exp(-m t)(1 + t/a)^(-3/2) (energies above a floor) and (1 + t/b)^(-8) (energies down to zero; the power
  with which light's own energy density decorrelates), chosen to look alike at first
Brought up to date 2026-12-26: endless space; the rough steps that always reach a gap, and the missing bridge (beat 9; the fluid is now beat 10).
Refined 2026-12-26: every motion is timed on its word; the blocks are seen to become big squares; the chances are said plainly; the three starts land at
the same moment; the marker of the open question goes back and forth between the two answers.
Changed from the last cut: the painted refinement and the tick list are gone; the picture is now the proof's own block step. The gap is
shown as "dies at a rate" against "dies" on one graph; the ladders of energies come last, as what the two rates are made of.
"""
from kit import *
import importlib
import engine
from engine import cue as word_at
import sec.p1_yangmills as p1
from sec.p1_yangmills import tiles, hand, qmul, qdag, RAMP

TITLE = 'Yang–Mills: stepping back'

BEATS = [
    ("A grid can always be made finer. So how do you prove that the answers settle? The new proof starts from a grid as fine as you like, "
     "and steps back.", 0.3),
    ("Each block of small squares becomes one big square. A new side listens to all the fine paths running beside it, and takes their "
     "average, with a little noise.", 0.8),
    ("One fine picture can become many big ones, each with its own chance, and the chances add up to one. So whatever you ask "
     "of the big grid, the fine one gives the same answer, averaged over every big picture it can become.", 0.3),
    ("But details wash out. Here are three different rules for the smallest squares, set to hold equally tight. Merge four into one, "
     "then again, and all three give the same curve. One number survives: how tightly the twists are held.", 0.8),
    ("In four dimensions every scale looks almost like the next, so each doubling moves that number by nearly the same notch. Start finer, "
     "and you must start higher. Pick each start right, and they all land on the same value at one fixed size.", 0.8),
    ("The real work is what's left over: small corrections, and rare wild spots. The proof keeps both under an allowance that doesn't "
     "care how fine the grid is, or how big the box.", 0.4),
    ("So in any box the answers settle. In endless space a theory comes out too, though perhaps not the only one. Now follow a ripple, in the grid's "
     "kind of time, which is just one more direction of space. Its size can only shrink, and it can't go below zero. So it has to settle.", 0.3),
    ("That argument never says how fast. These two ripples both die. Count in factors of ten, and one falls at a steady rate forever, "
     "while the other keeps slowing down.", 0.8),
    ("A steady rate means the lightest particle has mass. The proof can't tell which of the two it has built. That's the mass gap, and "
     "it's still open.", 0.3),
    ("With a rougher way of stepping back, the project always reaches a theory that has the gap, wherever it starts. The bridge back to the true "
     "grid is missing.", 0.6),
    ("The fluid proof steps down through scales as well. What it claims to find at the bottom is a collapse.", 0.8),
]


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def on(t, t0, d=0.6):
    return ease((t - t0) / d)


def pulse(t, t0, d=0.9):
    return math.sin(math.pi * min(1.0, max(0.0, (t - t0) / d)))


def carry(fig, sid, t, d=1.1):
    """The last picture of the section before, dissolving over the first d seconds of this one."""
    if t >= d:
        return
    mod = importlib.import_module('sec.' + sid)
    if hasattr(mod, 'prepare'):
        mod.prepare(workdir())
    st, en, tot, _ = engine.voice(mod.BEATS, workdir(), sid)
    mod.draw(fig, tot - 0.45, engine.Beats(st, en, tot - 0.45))
    for x in fig.axes:
        x.set_zorder(x.get_zorder() - 100)
    cam(fig, zorder=-50).add_patch(mp.Rectangle((-1, -1), 18, 11, color=BG, alpha=ease(t / d), lw=0))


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
    c_li, c_tk, c_noise = cue(B, 1, 'listens'), cue(B, 1, 'takes their'), cue(B, 1, 'a little')
    for x in np.append(np.append(GX - 9.6, GX), GX + 9.6):
        ax.plot([x, x], [-3, 12], color='#2b3447', lw=2, alpha=a, zorder=0.5)
    for y in (GY[0] - 3.15, *GY, GY[2] + 3.15):
        ax.plot([-8, 24], [y, y], color='#2b3447', lw=2, alpha=a, zorder=0.5)
    u = on(t, c_li - 0.2, c_tk - c_li + 0.1)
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
    q = on(t, c_tk, 0.7)                                          # they arrive, and are averaged
    m = math.atan2(sum(math.sin(e) for e in ends), sum(math.cos(e) for e in ends))
    B0 = np.array([GX[3], GY[1]])
    f = ease((u - 0.97) / 0.03)
    grow = on(t, cue(B, 1, 'A new side') - 0.1, 0.6)
    x, y = partial([GX[0], GX[3]], [GY[1]] * 2, grow)             # the side in question
    ax.plot(x, y, color=GOLD, lw=9, alpha=0.30 * a * (1 - 0.6 * u), solid_capstyle='round', zorder=1)
    for c in (np.array([GX[0], GY[1]]), B0):
        ax.add_patch(mp.Circle(c, 0.86, fc='#121722', ec=WHITE, lw=2.4, alpha=a, zorder=4))
    hand(ax, GX[0], GY[1], START, WHITE, a, r=0.78, lw=4.5, zorder=6)
    if f > 0:
        for e, col in zip(ends, ('#7fb2e6', BLUE, '#9adbe8')):
            hand(ax, *B0, e, col, a * f * (1 - 0.6 * q), r=0.78, lw=3, zorder=6)
    if q > 0:
        nz = 0.20 * math.sin(3.1 * t) + 0.10 * math.sin(7.3 * t + 1)
        k = on(t, c_noise - 0.1, 0.6)
        w = 0.32 * k + 1e-3
        ang = np.linspace(m - w, m + w, 20)
        ax.add_patch(mp.Polygon(np.vstack([[B0], B0 + 0.84 * np.column_stack([np.cos(ang), np.sin(ang)])]), closed=True, fc=GOLD, alpha=0.30 * a * k,
                                zorder=5.5))
        hand(ax, *B0, m + nz * k, GOLD, a * q, r=0.82, lw=6, zorder=7)
        x, y = partial([GX[0] + 0.9, GX[3] - 0.9], [GY[1]] * 2, on(t, c_tk + 0.1, 0.8))
        glow(ax, x, y, GOLD, a * q, lw=9, r=3, zorder=3)
        txt(ax, 8.0, GY[1] + 0.68, 'the new side', a * on(t, c_tk + 0.4, 0.5), size=30, color=GOLD, ha='center')


def chances(ax, t, B, a):
    """Beat 2: one fine picture, the big pictures it can become, and their chances; then one question put to both grids."""
    D = data()
    c_many, c_each, c_add, c_ask, c_same = (cue(B, 2, w) for w in ('many big', 'each with', 'add up', 'whatever you ask', 'the same answer'))
    x0, y0, S = 0.9, 1.35, 6.2
    tiles(ax, D['fine'][0], x0, y0, S, a, wedges=False)
    pr = np.array([0.38, 0.27, 0.20, 0.15])
    ys = np.array([6.55, 4.75, 2.95, 1.15])
    X, s = 9.7, 1.6
    rng = np.random.default_rng(4)
    done = 0.0
    txt(ax, 0.6, 8.35, 'chances: schematic', a * on(t, c_many, 0.6), size=20, color=GREY)
    Bx, Bw, By, Bh = 13.6, 0.95, 1.35, 6.2
    for k in range(4):
        q0 = on(t, c_many - 0.3 + 0.28 * k, 0.6)
        th = np.clip(D['coarse'][0] + rng.normal(0, 0.16, (NC, NC)), 0.02, 3.1)
        q = a * q0
        if q <= 0:
            continue
        yc = ys[k] + s / 2
        P0, P1 = np.array([x0 + S + 0.1, y0 + S / 2]), np.array([X - 0.12, yc])
        u = np.linspace(0, 1, 40)
        bx = P0[0] + (P1[0] - P0[0]) * u
        by = P0[1] + (P1[1] - P0[1]) * (u * u * (3 - 2 * u))
        i = int(40 * min(1, q0)) + 1
        g = on(t, c_each + 0.1 + 0.3 * k, 0.7)                     # its chance flies to the column on the right
        ax.plot(bx[:i], by[:i], color=GOLD, lw=36 * pr[k], alpha=0.55 * q, solid_capstyle='butt', zorder=1)
        tiles(ax, th, X, ys[k], s, q, wedges=False, zorder=2)
        yb = By + Bh * done
        done += pr[k]
        if g > 0:
            x1, y1 = lerp(X + s + 0.2, Bx, g), lerp(yc - Bh * pr[k] / 2, yb, g)
            ax.add_patch(mp.Rectangle((x1, y1 + 0.03), Bw, Bh * pr[k] - 0.06, fc=GOLD, alpha=(0.55 + 0.1 * (k % 2)) * a * min(1, 2 * g), zorder=3))
    q = a * on(t, c_each, 0.6)
    ax.plot([Bx, Bx, Bx + Bw, Bx + Bw], [By + Bh, By, By, By + Bh], color=WHITE, lw=2.5, alpha=q, zorder=4)
    q = a * on(t, c_add - 0.1, 0.5)
    ax.plot([Bx - 0.15, Bx + Bw + 0.15], [By + Bh] * 2, color=GREEN, lw=3.5 + 5 * pulse(t, c_add, 0.8), alpha=q, zorder=4)
    txt(ax, Bx + Bw / 2, By + Bh + 0.5, 'one', q, size=32, color=GREEN, ha='center')
    # one question, the twist round one loop, asked of every big picture; the answers come back to the fine one, each with its chance
    lo, hi = 2, 6
    for (x_, y_, S_), t0 in [((X, y, s), c_ask + 0.1) for y in ys]:
        f = min(1.0, max(0.0, (t - t0) / 1.0))
        if f <= 0:
            continue
        c = S_ / 9
        P = np.array([(lo, lo + 1), (hi, lo + 1), (hi, hi + 1), (lo, hi + 1), (lo, lo + 1)], float) * c + (x_, y_)
        x, y = partial(P[:, 0], P[:, 1], ease(f))
        ax.plot(x, y, color=BG, lw=9 if S_ > 3 else 6, alpha=0.6 * a, zorder=6, solid_capstyle='round')
        glow(ax, x, y, YELLOW, a, lw=5 if S_ > 3 else 3, r=2, zorder=6.5)
        w = ((t - t0 - 1.0) / 2.2) % 1.0 if f >= 1 else 0
        if f >= 1:
            x, y = partial(P[:, 0], P[:, 1], w)
            glowdot(ax, x[-1], y[-1], WHITE, a, ms=10 if S_ > 3 else 5, r=2, zorder=7)
    for k in range(len(ys)):
        P0, P1 = np.array([X - 0.12, ys[k] + s / 2]), np.array([x0 + S + 0.1, y0 + S / 2])
        for m in range(3):
            u = (t - c_same - 0.15 * k) / 1.5 - m / 3
            if u > 0 and t > c_same:
                u %= 1.0
                glowdot(ax, P0[0] + (P1[0] - P0[0]) * u, P0[1] + (P1[1] - P0[1]) * (u * u * (3 - 2 * u)), YELLOW, a * min(1, 6 * u, 6 * (1 - u)),
                        ms=5 + 22 * pr[k], r=2, zorder=8)
    q = a * on(t, c_same + 0.9, 0.7)
    if q > 0:
        ax.plot([x0, x0 + S, x0 + S, x0, x0], [y0, y0, y0 + S, y0 + S, y0], color=YELLOW, lw=4 + 2 * math.sin(4 * t), alpha=0.8 * q, zorder=6)


# --------------------------------------------------------------------------------------------------------------- details wash out

COL3 = ('#b48ae0', BLUE, '#5cd0b3')


def wash(ax, t, B, a):
    D = data()
    th, P = D['th'], D['P']
    c_three, c_eq, c_merge, c_again, c_same, c_one, c_how = (cue(B, 3, w) for w in ('three different', 'equally', 'Merge', 'then again', 'the same curve',
                                                                                 'One number', 'how tightly'))
    x0, y0, w, h = 7.4, 1.7, 7.9, 5.6
    ax.plot([x0, x0 + w], [y0, y0], color=GREY, lw=1.8, alpha=a)
    txt(ax, x0, y0 - 0.45, 'calm', a, size=24, color=GREY)
    txt(ax, x0 + w, y0 - 0.45, 'wild', a, size=24, color=GREY, ha='right')
    txt(ax, x0 + w / 2, y0 - 0.45, 'twist of a square', a, size=24, color=GREY, ha='center')
    m1, m2 = on(t, c_merge - 0.1, 1.2), on(t, c_again - 0.1, 1.2)
    lev = m1 + m2
    k = min(1, int(lev))
    f = lev - k if lev < 2 else 1.0
    C = [P[i, k] * (1 - f) + P[i, k + 1] * f for i in range(3)]
    q = on(t, c_one - 0.1, 0.8)                                    # one number left: let it move
    sg = 0.8 * (1 + 0.75 * q * math.sin(1.1 * max(0.0, t - c_how + 0.2)) ** 2)
    kk = np.arange(0, 60)
    lim = density(np.exp(-sg * kk * (kk + 2) / 3), th)
    top = max(c.max() for c in C)
    hot = pulse(t, c_same - 0.1, 1.0)
    for i in range(3):
        y = C[i] * (1 - q) + lim * q
        fr = on(t, c_three - 0.1 + 0.62 * i, 0.8)
        X, Y = partial(x0 + w * th / math.pi, y0 + h * np.minimum(y / top, 1.08), fr)
        if fr > 0:
            ax.fill_between(X, y0, Y, color=COL3[i], alpha=(0.16 - 0.03 * i) * a, lw=0)
            glow(ax, X, Y, mix(COL3[i], YELLOW, max(q, 0.7 * hot)), a, lw=5.0 - 1.3 * i + 2.5 * hot, r=1, zorder=3 + i)
    # the squares that are being merged
    cx, cy, S = 3.6, 4.5, 4.9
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
    txt(ax, 0.6, 8.35, 'computed in two dimensions, where merging is exact', a * on(t, c_three - 0.4, 0.6), size=22, color=GREY)
    if q > 0:                                                      # the number that survives: the spread
        c = np.cumsum(lim) / lim.sum()
        l, r = np.interp([0.16, 0.84], c, th)
        yy = y0 + 0.30 * h
        z = on(t, c_how - 0.2, 0.5) * a
        for d0, d1 in ((l, r), (r, l)):
            arrow(ax, x0 + w * (d0 + d1) / 2 / math.pi, yy, x0 + w * d1 / math.pi, yy, z, YELLOW, lw=4.5, head=26, zorder=8)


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
    c_scale, c_dbl, c_notch, c_fin, c_pick, c_val, c_fix = (cue(B, 4, w) for w in ('every scale', 'each doubling', 'the same notch', 'Start finer', 'Pick each',
                                                                                'the same value', 'one fixed'))
    arrow(ax, LX - 0.6, LY - 0.75, LX - 0.6, 8.0, a, GREY, lw=1.8, head=14)
    ax.text(LX - 1.05, 5.2, 'how tightly held', color=GREY, fontsize=24, rotation=90, ha='center', va='center', alpha=a)
    hit = pulse(t, c_fix - 0.1, 1.2)
    for m in range(N + 1):
        s = max(0.07, 0.98 * 0.5 ** m) * (1 + (0.18 * hit if m == 0 else 0))
        ax.add_patch(mp.Rectangle((LX + m * DX - s / 2, 1.45 - s / 2), s, s, fc=mix('#1d3a5c', GREEN, 0.7 * hit if m == 0 else 0), ec=WHITE, lw=1.6,
                                  alpha=a * on(t, c_scale - 0.6 + 0.16 * m, 0.4)))
        z = on(t, c_scale - 0.1 + 0.20 * m, 0.45) * (1 - on(t, c_dbl - 0.1 + 0.05 * m, 0.4))      # each scale under a lens: all much alike
        if z > 0:
            w = 1.22 * z
            x, y = LX + m * DX, 1.45 + 1.95 * z
            ax.plot([x - s / 2, x - w / 2], [1.45 + s / 2, y - w / 2], color=GREY, lw=1.2, alpha=0.6 * a * z)
            ax.plot([x + s / 2, x + w / 2], [1.45 + s / 2, y - w / 2], color=GREY, lw=1.2, alpha=0.6 * a * z)
            tiles(ax, data()['fine'][m % 6][3 * m % 20:3 * m % 20 + 5, 5:10], x - w / 2, y - w / 2, w, a * z, wedges=False, zorder=3)
            ax.add_patch(mp.Rectangle((x - w / 2, y - w / 2), w, w, fc='none', ec=WHITE, lw=1.6, alpha=a * z, zorder=4))
    txt(ax, 15.4, 8.35, 'schematic', a, size=20, color=GREY, ha='right')
    txt(ax, LX + 0.5, LY - 0.42, 'one fixed size', a * on(t, c_fix - 0.1, 0.5), size=28, color=GREEN)
    txt(ax, LX + N * DX, 0.95, 'finer and finer', a * on(t, c_scale + 0.4, 0.5), size=24, color=GREY, ha='right')
    q = on(t, c_dbl - 0.2, c_notch + 0.6 - c_dbl)
    for m in range(N):                                            # the notches
        g = min(1, max(0, q * N - m)) * a
        if g <= 0:
            continue
        x, y = LX + m * DX, HT[m]
        ax.add_patch(mp.Rectangle((x, LY - 0.75), DX, y - LY + 0.75, fc=GOLD, alpha=0.10 * g, zorder=1))
        ax.plot([x, x + DX, x + DX], [y, y, HT[m + 1]], color=GOLD, lw=4, alpha=0.9 * g, zorder=2, solid_joinstyle='round')
    # finer means higher: a start climbs; then three starts come down and land together
    per, land = 0.30, c_val + 0.1
    for i, (n, col) in enumerate(((4, '#9adbe8'), (6, BLUE), (8, '#7f9ff0'))):
        up = c_fin - 0.1 + 0.62 * i                                # when the climbing start gets to step n
        if t < up:
            continue
        q = a * on(t, up, 0.3)
        glowdot(ax, LX + n * DX, HT[n], col, q, ms=20 if t < land - n * per else 12, r=2 if t < land - n * per else 1, zorder=5)
        if i < 2 and t < up + 0.62:                                # on its way to the next, finer start
            w = ease((t - up) / 0.62)
            ax.plot([lerp(LX + n * DX, LX + (n + 2) * DX, w)], [lerp(HT[n], HT[n + 2], w) + 0.35 * math.sin(math.pi * w)], 'o', ms=16, color=WHITE, alpha=a, zorder=6)
        u = t - (land - n * per)
        if u < 0:
            continue
        k = min(n, u / per)
        i0, f = int(k), k - int(k)
        x = LX + (n - i0 - ease(f)) * DX if i0 < n else LX
        lo = n - i0
        y = HT[lo] + (HT[lo - 1] - HT[lo]) * ease(f) if i0 < n else LY
        hop = 0.35 * math.sin(math.pi * f) if i0 < n else 0
        o = 0.13 + 0.13 * i                                        # its trail, a little above the stairs
        xs, ys = [LX + n * DX], [HT[n] + o]
        for j in range(i0):
            xs += [LX + (n - j) * DX, LX + (n - j - 1) * DX]
            ys += [HT[n - j - 1] + o] * 2
        ax.plot(xs, ys, color=col, lw=3, alpha=0.75 * a, zorder=3)
        if i0 < n:
            glowdot(ax, x, y + hop, col, a, ms=22, r=2, zorder=6)
    q = on(t, land - 0.1, 0.4) * a
    z = max(0.0, t - land)
    glowdot(ax, LX, LY, GREEN, q, ms=22 + 8 * math.exp(-1.5 * z) * abs(math.cos(4 * z)), r=3, zorder=7)


def leftovers(ax, t, B, a):
    """Beat 5: the wild spots of the simulated slice, ringed; and the leftovers at each level under one allowance."""
    D = data()
    c_small, c_wild, c_all, c_fine, c_box = (cue(B, 5, w) for w in ('small corrections', 'rare wild', 'under an', 'how fine', 'how big'))
    x0, y0, S = 0.9, 1.5, 5.9
    F = D['fine'][3]
    tiles(ax, F, x0, y0, S, 0.8 * a, wedges=False)
    cut = np.sort(F.ravel())[-9]
    s = S / NF
    for n, (j, i) in enumerate(np.argwhere(F >= cut)):
        q = on(t, c_wild - 0.15 + 0.09 * n, 0.5)
        ax.add_patch(mp.Circle((x0 + (i + 0.5) * s, y0 + (j + 0.5) * s), 0.42 + 0.9 * (1 - q) + 0.05 * math.sin(3 * t + n), fc='none', ec=RED, lw=3, alpha=a * q, zorder=5))
    txt(ax, x0 + S / 2, y0 + S + 0.45, 'rare wild spots', a * on(t, c_wild, 0.5), size=28, color=RED, ha='center')
    X, Y0, DXX = 8.6, 1.9, 0.86
    H = lambda m: 4.6 * (1 + 0.42 * m) ** (-0.62)                  # the allowance falls as the coupling's number rises
    red = on(t, c_wild + 0.3, 0.8)
    for m in range(8):
        g = a * on(t, B.s(5) + 0.3 + 0.10 * m, 0.5)
        bar = on(t, c_small - 0.2 + 0.09 * m, 0.6)
        sz = 0.62 * 0.8 ** m + 0.05
        lit = pulse(t, c_fine - 0.1 + 0.12 * m, 0.7)
        ax.add_patch(mp.Rectangle((X + m * DXX - sz / 2, 1.25 - sz / 2), sz, sz, fc=mix('#1d3a5c', TEAL, lit), ec=WHITE, lw=1.4, alpha=g))
        v = bar * H(m) * (0.55 + 0.16 * math.sin(1.3 * t + 1.7 * m) + 0.10 * math.sin(2.9 * t + 0.6 * m))
        w = 0.16 * H(m) * (0.7 + 0.3 * math.sin(2.1 * t + m))
        ax.add_patch(mp.Rectangle((X + m * DXX - 0.28, Y0), 0.56, v, fc=BLUE, alpha=0.75 * g))
        ax.add_patch(mp.Rectangle((X + m * DXX - 0.28, Y0 + v), 0.56, w * red, fc=RED, alpha=0.85 * g))
    ax.plot([X - 0.5, X + 7.5 * DXX], [Y0, Y0], color=GREY, lw=1.6, alpha=a)
    m = np.linspace(-0.4, 7.4, 100)
    k = on(t, c_all - 0.2, 1.3)
    x, y = partial(X + m * DXX, Y0 + H(m) * 1.02, k)
    if k > 0:
        glow(ax, x, y, TEAL, a, lw=4 + 3 * pulse(t, c_box - 0.1, 1.2), r=2, zorder=6)
    txt(ax, 10.9, 5.9, 'the allowance', a * on(t, c_all + 0.5, 0.5), size=30, color=TEAL)
    txt(ax, 15.3, 0.8, 'bars: schematic', a * on(t, c_small, 0.6), size=20, color=DIM, ha='right')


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
    c_rip, c_kind, c_more, c_size, c_zero, c_so = (cue(B, 6, w) for w in ('follow a', "the grid's", 'one more', 'Its size', 'below zero', 'So it has'))
    c_two, c_cnt, c_st, c_slow = (cue(B, 7, w) for w in ('These two', 'Count in', 'a steady', 'keeps slowing'))
    c_means, c_tell, c_gap, c_open = (cue(B, 8, w) for w in ('means the', "can't tell", "That's the", 'still open'))
    lg = on(t, c_cnt - 0.1, 1.8)                                   # the scale turns from plain to factors of ten
    dec = 6.6
    b8 = on(t, B.s(8) - 0.1, 0.6)
    lab = a * (1 - 0.65 * b8)

    def yy(v):
        return RY + RH * ((1 - lg) * v + lg * np.maximum(0.0, 1 + np.log10(v) / dec))
    arrow(ax, RX, RY, RX + RW + 0.4, RY, lab * on(t, c_kind - 0.2, 0.5), GREY, lw=1.8, head=14)
    arrow(ax, RX, RY, RX, RY + RH + 0.4, lab * on(t, c_size - 0.3, 0.5), GREY, lw=1.8, head=14)
    txt(ax, RX + RW, RY - 0.45, 'imaginary time', lab * on(t, c_kind, 0.5), size=26, color=GREY, ha='right')
    ax.text(RX - 1.28, RY + RH / 2, 'size of the ripple', color=GREY, fontsize=24, rotation=90, ha='center', va='center', alpha=lab * on(t, c_size - 0.2, 0.5))
    for k in range(7):                                            # the marks: factors of ten
        y = float(yy(10.0 ** -k))
        ax.plot([RX, RX + RW], [y, y], color='#2b3447', lw=1.4, alpha=a * lg, zorder=0.5)
        if k in (1, 3, 5):
            txt(ax, RX - 0.12, y, r'$\div 10$' if k == 1 else (r'$\div %s$' % ('10^{%d}' % k)), lab * lg, size=22, color=GREY, ha='right')
    # beat 6: one ripple; its size only goes down, and the floor holds it
    p = on(t, c_size + 0.1, c_so + 0.9 - c_size) if not B.on(7) else 1.0
    n = max(2, int(p * len(TT) * (0.45 if lg == 0 else 1.0)))
    fl = on(t, c_zero - 0.2, 0.6) * (1 - lg)
    ax.plot([RX, RX + RW], [RY] * 2, color=RED, lw=5 + 5 * pulse(t, c_zero - 0.1, 1.0), alpha=0.8 * a * fl, zorder=2)
    txt(ax, RX + RW - 0.1, RY + 0.45, 'zero', a * fl * (1 - on(t, B.s(7), 0.6)), size=28, color=RED, ha='right')
    f1 = on(t, c_two - 0.1, 1.3)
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
            arrow(ax, x[i] + 0.4, float(yy(g[i])) + 1.1, x[i] + 0.4, float(yy(g[i])) + 0.25, a * (1 - fl), WHITE, lw=3.8, head=22)
    if f1 > 0:
        i = max(2, int(f1 * len(TT)))
        i = max(2, int(i * (0.45 if lg == 0 else 1.0)))
        m = TT[:i] <= span
        glow(ax, x[:i][m], yy(LIGHTY[:i])[m], VIOLET, a, lw=4.5, r=2, zorder=3)
    k = 300
    txt(ax, RX + 0.5, RY + 1.0, 'a steady rate', a * on(t, c_st - 0.1, 0.5), size=30, color=GREEN)
    txt(ax, 15.3, float(yy(LIGHTY[k])) + 1.0, 'slowing down', a * on(t, c_slow - 0.1, 0.5) * (1 - 0.5 * b8), size=30, color=VIOLET, ha='right')
    d = a * on(t, c_kind - 0.1, 0.6) * (1 - on(t, c_size - 0.4, 0.5)) if not B.on(7) else 0.0
    if d > 0:                                                      # the grid's time is a fourth direction like the other three
        for an in (0.55, 1.0, 1.45):
            L_ = 4.6 * on(t, c_kind - 0.1 + 0.5 * an, 0.7)
            arrow(ax, RX, RY, RX + L_ * math.cos(an), RY + L_ * math.sin(an), d, WHITE, lw=3, head=20)
        txt(ax, RX + 4.75 * math.cos(1.0) + 0.1, RY + 4.75 * math.sin(1.0) + 0.3, 'space', d, size=30, color=WHITE)
        arrow(ax, RX, RY, RX + 4.6 * on(t, c_more - 0.2, 0.7) + 0.01, RY, d * on(t, c_more - 0.2, 0.3), YELLOW, lw=6, head=28, zorder=6)
        txt(ax, RX + 4.8, RY + 0.45, 'one more', d * on(t, c_more, 0.4), size=30, color=YELLOW)
    # the ripples themselves, sheets that swing and die with the curves
    qr = a * (1 - b8) * on(t, c_rip - 0.3, 0.7)
    clock = (TT[min(n - 1, 399)] if p > 0 else 0.0) if not B.on(7) else min(9.4, 1.55 * max(0.0, t - c_cnt - 0.9))
    if B.on(7) and t < c_cnt:                                      # both ripples again from the start, dying together
        clock = min(4.5, 1.9 * max(0.0, t - c_two))
        if t < c_two:
            clock = 4.5
    two = on(t, c_two - 0.3, 0.8)
    if qr > 0:
        for v, col, yc, w_ in ((GAPPED, GREEN, 4.6 + 1.6 * two, 1.0), (LIGHTY, VIOLET, 2.7, two)):
            if w_ <= 0:
                continue
            A = float(np.interp(clock, TT, v))
            A = (1 - lg) * A + lg * max(0.0, 1 + math.log10(max(A, 1e-9)) / dec)
            ripple(ax, 3.2, yc, A, t, col, qr * w_, 1.0 - 0.22 * two)
    if lg > 0.5 and t > c_cnt:                                     # the same moment on the two curves
        w = (1.55 * max(0.0, t - c_cnt - 0.9)) % 11.5 if B.on(8) else clock
        for v, col in ((GAPPED, GREEN), (LIGHTY, VIOLET)):
            A = float(np.interp(w, TT, v))
            if w < 10 and math.log10(A) > -dec:
                glowdot(ax, RX + RW * w / span, float(yy(A)), WHITE, a * 0.95, ms=11, r=3, zorder=7)
    # beat 8: what each would be made of
    q = a * on(t, B.s(8), 0.7)
    if q > 0:
        pick = 0.5 - 0.5 * math.cos(math.pi * min(3.0, max(0.0, (t - c_tell) / 0.95)))      # the marker goes from one to the other and back
        und = on(t, c_tell - 0.3, 0.4) * (1 - on(t, c_open - 0.4, 0.5))
        for z, (X, col, lo, name) in enumerate(((2.0, GREEN, 1.5, 'mass'), (4.4, VIOLET, 0.0, 'like light'))):
            lit = 1.0 - 0.55 * und * abs(pick - z)
            gr = on(t, B.s(8) + 0.1 + 0.4 * z, 0.9)
            ax.plot([X - 0.85, X + 0.85], [RY, RY], color=WHITE, lw=4, alpha=q * lit)
            for v in np.linspace(lo, 5.0, 26 if lo else 40):
                if v <= lo + (5.0 - lo) * gr + 1e-9:
                    ax.plot([X - 0.85, X + 0.85], [RY + v] * 2, color=col, lw=1.8, alpha=0.8 * q * lit)
            if lo:
                for s in (1, -1):
                    arrow(ax, X, RY + lo / 2, X, RY + lo / 2 + s * (lo / 2 - 0.06), q * on(t, c_means - 0.2, 0.5), YELLOW, lw=3.4 + 2 * pulse(t, c_gap - 0.1, 1.0), head=20)
            txt(ax, X, RY + 5.5, name, q * lit * on(t, c_means + 0.3 * z, 0.5), size=28, color=col, ha='center')
        txt(ax, 3.2, RY - 0.45, 'its energies', q, size=26, color=GREY, ha='center')
        if und > 0:
            ax.text(lerp(2.0, 4.4, pick), 7.75, '?', color=RED, fontsize=46, ha='center', va='center', alpha=q * und, fontweight='bold')
        txt(ax, 3.2, 7.75, 'open', q * on(t, c_open - 0.1, 0.4), size=38, color=RED, ha='center')


def endless(ax, t, B, a, grow, t0):
    """Beat 6: the box grows until there are no walls; the sheet that is left may not be the only one."""
    two = on(t, cue(B, 6, 'though perhaps') - 0.1, 1.0)
    f = 3.0 + 11.0 * grow ** 2
    ext = (1.4 - 6.0, 1.4 + 18.0, 1.6 - 6.0, 1.6 + 12.0)
    halves = [(0.0, -1.0, 8.0 - 0.75 * two), (23.0, 8.0 + 0.75 * two, 17.0)] if two > 0 else [(0.0, -1.0, 17.0)]
    for shift, xa, xb in halves:
        rows = [np.concatenate([p1.twists(32, t + shift + 2.3 * abs(i) + 3.1 * abs(j)) for i in (-1, 0, 1, 2)], axis=1) for j in (-1, 0, 1)]
        im = RAMP(np.concatenate(rows, axis=0) / math.pi)
        im[..., 3] = a * lerp(1.0, 0.55, grow)
        h = ax.imshow(im, extent=ext, origin='lower', interpolation='nearest', zorder=2, aspect='auto')
        x0, x1 = max(xa, 4.4 - f), min(xb, 4.4 + f)
        h.set_clip_path(mp.Rectangle((x0, 4.6 - f), max(0.0, x1 - x0), 2 * f, transform=ax.transData))
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
    plate = lambda q: dict(boxstyle='round,pad=0.3', fc=BG, ec='none', alpha=0.85 * q)
    q = a * on(t, t0 + 0.8, 0.5)
    txt(ax, lerp(8.0, 3.7, two), 4.6, 'endless space:\na theory too' if two < 0.5 else 'a theory', q, size=36, color=GREEN, ha='center', zorder=5, bbox=plate(q))
    q = a * on(t, cue(B, 6, 'not the only') - 0.1, 0.4)
    txt(ax, 12.3, 4.6, 'another?', q, size=36, color=YELLOW, ha='center', zorder=5, bbox=plate(q))


@lru_cache(maxsize=1)
def rough_flow():
    """Migdal and Kadanoff's step on a class weight of SU(2), from Wilson's weights at beta = 1, ..., 5: w -> w^4, then two convolutions. For each start the
    curvature of -log w at no twist, step by step, to the first step where the floor c = min w / max w has 14 (1 - c)/(1 + c) < 1."""
    n, K = 4000, 120
    th = (np.arange(n) + 0.5) * math.pi / n
    k = np.arange(1, K + 2)
    chi = k[:, None] * np.sin(np.outer(k, th)) / np.sin(th)
    curv = k * (k - 1) * (k + 1) / 3                                      # chi_k(theta) = k (1 - (k^2 - 1) theta^2 / 6 + ...)
    out = []
    for b in range(1, 6):
        w, line = np.exp(-b * (1 - np.cos(th))), [float(b)]
        while True:
            w = w / w.max()
            c = w.min()
            if 14 * (1 - c) / (1 + c) < 1:
                break
            r = ratios(lambda _: w ** 4, K, n) ** 4
            line.append(float((r * k * curv).sum() / (r * k * k).sum()))
            w = (r[:, None] * chi).sum(0)
        out.append(line)
    return out


def rough(ax, t, B, a):
    """Beat 9: from every start the rough step comes down into the theories with a gap; the way from there to the true grid has a piece missing."""
    if a <= 0:
        return
    c_alw, c_gap, c_wh, c_br, c_true, c_mis = (cue(B, 9, w) for w in ('the project always', 'has the gap', 'wherever it', 'The bridge', 'the true', 'is missing'))
    x0, y0, dx, h = 8.05, 2.35, 0.36, 1.03
    F = rough_flow()
    slab = on(t, c_alw - 0.6, 0.7)
    ax.add_patch(mp.Rectangle((x0 - 0.55, y0 - 0.95), 7.6, 0.95, fc=GREEN, ec='none', alpha=a * slab * (0.20 + 0.16 * pulse(t, c_gap - 0.1, 1.2)), zorder=1))
    ax.plot([x0 - 0.55, x0 + 7.05], [y0, y0], color=GREEN, lw=2.4, alpha=a * slab, zorder=2)
    txt(ax, x0 + 3.25, y0 - 0.60, 'a theory on a grid, with a gap', a * on(t, c_gap - 0.2, 0.5), size=27, color=GREEN, ha='center', slide=0, zorder=6)
    arrow(ax, x0 - 0.3, y0, x0 - 0.3, y0 + 5.65, a, GREY, lw=1.8, head=14)
    ax.text(x0 - 0.72, y0 + 2.75, 'how tightly held', color=GREY, fontsize=24, rotation=90, ha='center', va='center', alpha=a)
    arrow(ax, x0 + 3.6, y0 + 5.35, x0 + 5.6, y0 + 5.35, a, GREY, lw=1.8, head=14)
    ax.text(x0 + 3.4, y0 + 5.35, 'steps back', color=GREY, fontsize=24, ha='right', va='center', alpha=a)
    zero = y0 - 0.1 * h                                                  # the green starts at 0.1
    n = 19.6 * min(1.0, max(0.0, (t - c_alw + 0.5) / (c_wh + 0.9 - c_alw)))
    for i, L in enumerate(F):
        m = min(n, len(L) - 1.0)
        k, f = int(m), m - int(m)
        V = [zero + h * v for v in L]
        xs, ys = [x0 + dx * j for j in range(k + 1)], V[:k + 1]
        if f > 0:
            xs, ys = xs + [x0 + dx * m], ys + [lerp(V[k], V[k + 1], ease(f))]
        home = ease((n - len(L) + 1) / 0.6)
        col = mix((BLUE, TEAL, GOLD, '#ff9d5c', PURPLE)[i], GREEN, home)
        ax.plot(xs, ys, color=col, lw=2.6, alpha=0.8 * a, zorder=3)
        ax.plot(xs[:k + 1], ys[:k + 1], 'o', ms=5, color=col, alpha=a, mec='none', zorder=3.1)
        glowdot(ax, xs[-1], ys[-1], col, a, ms=13 + 4 * pulse(t, c_wh - 0.1 + 0.08 * i, 0.8), r=2, zorder=5)
    txt(ax, 15.3, 8.45, 'computed: SU(2)', a, size=20, color=GREY, ha='right')
    # the true grid, and the arch that would have to reach it
    g = a * on(t, B.s(9) + 0.3, 0.6)
    S = 4.0
    tiles(ax, p1.twists(16, t), 1.1, 3.6, S, g * lerp(0.45, 0.95, on(t, c_true - 0.2, 0.5)), wedges=False)
    ax.add_patch(mp.Rectangle((1.1, 3.6), S, S, fc='none', ec=WHITE, lw=2.4 + 2 * pulse(t, c_true - 0.1, 1.0), alpha=g))
    txt(ax, 1.1 + S / 2, 8.05, 'the true grid', g, size=28, ha='center')
    q = on(t, c_br - 0.1, 1.5)
    if q > 0:
        u = np.linspace(0, 1, 90)
        px = (1 - u) ** 2 * (x0 - 0.65) + 2 * u * (1 - u) * 5.2 + u ** 2 * 3.1
        py = (1 - u) ** 2 * (y0 - 0.5) + 2 * u * (1 - u) * 1.35 + u ** 2 * 3.45
        for lo, hi, c in ((0.0, 0.36, GREEN), (0.68, 1.0, WHITE)):
            m = (u >= lo) & (u <= lo + (hi - lo) * q)
            if m.sum() > 1:
                glow(ax, px[m], py[m], c, a, lw=5, r=2, zorder=4)
        m = (u > 0.38) & (u < 0.66)
        ax.plot(px[m], py[m], color=RED, lw=4, ls=(0, (1.2, 1.8)), alpha=a * on(t, c_br + 0.9, 0.5) * (0.65 + 0.35 * math.sin(5 * t)), zorder=4)
        txt(ax, float(px[46]) - 0.1, float(py[46]) - 0.62, 'missing', a * on(t, c_mis - 0.1, 0.4), size=32, color=RED, ha='center')


@lru_cache(maxsize=1)
def whirl():
    """The first picture of the next section."""
    fl = importlib.import_module('sec.p2_fluids')
    im = fl.view(0.0, 0.0, half=(7.4, 3.35))
    X, Y = np.meshgrid(np.linspace(-1, 1, im.shape[1]), np.linspace(-1, 1, im.shape[0]))
    return X, Y, im


def descend(fig, t, B):
    """Beat 10: down through the scales, turning, to a point; and there the next section's whirl."""
    ax = cam(fig, zorder=3)
    a = on(t, B.s(10) - 0.1, 0.7)
    c_find, c_col = cue(B, 10, 'What it'), cue(B, 10, 'is a collapse')
    z = 1.35 * (t - B.s(10))
    w = on(t, c_col - 0.9, 1.6)
    for k in range(-3, 13):
        e = k + (z % 1.0)
        s = 11.0 * 0.62 ** (13 - e - 4)
        if s > 26 or s < 0.03:
            continue
        rot = 0.34 * (13 - e) * on(t, c_find - 0.6, 2.6)
        c = np.array([(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)]) * s / 2
        R = np.array([[math.cos(rot), -math.sin(rot)], [math.sin(rot), math.cos(rot)]])
        c = c @ R.T
        f = min(1, max(0.0, (13 - e - 2) / 9))
        ax.plot(8 + c[:, 0], 4.6 + c[:, 1], color=mix(BLUE, RED, f), lw=2.8, alpha=a * min(1, (26 - s) / 8) * (1 - 0.92 * w), zorder=4)
    if w > 0:
        X, Y, im = whirl()
        al = np.clip((1.05 - np.hypot(X, Y)) / 0.22, 0, 1) * w
        ax.imshow(np.concatenate([im, al[..., None]], axis=2), extent=(0.6, 15.4, 4.6 - 3.35, 4.6 + 3.35), origin='lower', zorder=2, interpolation='bilinear')
        ax.set_xlim(0, 16)
        ax.set_ylim(0, 9)
    glowdot(ax, 8, 4.6, RED, a * on(t, c_find - 0.2, 1.2) * (1 - w), ms=20, r=4)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    carry(fig, 'p2_bsd', t)
    D = data()
    top = cam(fig, zorder=5)
    b1, c_new = B.s(1), cue(B, 1, 'A new side')
    if t < c_new + 1.4:
        # the fine slice, seen close and then from further back; then in on one side of a block
        s = 9.6 / 3                                              # a fine square in the world of beat 1
        fx, fy = GX[0] - s * (3 * 4), GY[1] - s * (3 * 4)
        size = s * NF
        cx, cy = 8.0, 4.5
        c_back, c_bec = cue(B, 0, 'steps back'), cue(B, 1, 'becomes')
        far = (fx + 0.13 * size, fy + size / 2, 1.05 * size)
        k = ease((t - 0.8) / (c_back + 0.4 - 0.8))               # one long pull back, even in the logarithm of the height
        kz = ease((t - c_new + 0.9) / 1.9)
        h = 15.0 * (far[2] / 15.0) ** k
        m = (h - 15.0) / (far[2] - 15.0)
        view = (lerp(cx, far[0], m), lerp(cy, far[1], m), h)
        if kz > 0:
            h = far[2] * (9.0 / far[2]) ** kz
            m = (far[2] - h) / (far[2] - 9.0)
            view = (lerp(far[0], cx, m), lerp(far[1], cy, m), h)
        ax = cam(fig, *view)
        af = ease((t - 0.1) / 1.0) * (1 - ease((t - c_new + 0.1) / 1.0))
        tiles(ax, frame_of(D['fine'], t), fx, fy, size, af, wedges=False)
        g = on(t, c_back - 0.1, 0.7) * (1 - on(t, c_new, 1.0))
        big = on(t, c_bec - 0.2, 0.8) * (1 - on(t, c_new - 0.8, 0.8))
        if big > 0:
            tiles(ax, frame_of(D['coarse'], t), fx, fy, size, af * big, wedges=False, zorder=1.5)
        if g > 0:                                                 # the blocks
            for k in range(NC + 1):
                ax.plot([fx + 3 * s * k] * 2, [fy, fy + size], color=GOLD, lw=3.0, alpha=0.9 * g, zorder=3)
                ax.plot([fx, fx + size], [fy + 3 * s * k] * 2, color=GOLD, lw=3.0, alpha=0.9 * g, zorder=3)
        q = 1 - on(t, c_new - 0.9, 0.4)
        txt(top, 0.8, 5.0, 'the finest grid', q * on(t, cue(B, 0, 'as fine') - 0.1, 0.5) * (1 - big), size=32, color=WHITE)
        txt(top, 0.8, 4.2, 'in blocks', q * on(t, c_back, 0.5) * (1 - big), size=32, color=GOLD)
        txt(top, 0.8, 4.6, 'one step back', q * big, size=32, color=GOLD)
    if t > c_new - 0.3 and not (B.on(2) and B.u(2) > 0.9):
        listen(cam(fig, 8.0, 4.5, 9.0, zorder=2), t, B, on(t, c_new - 0.2, 0.9) * (1 - B.q(2, -0.1, 0.7)))
    ax = cam(fig, zorder=3)
    if t > B.s(2) - 0.1 and not (B.on(3) and B.u(3) > 0.9):
        chances(ax, t, B, B.q(2, -0.1, 0.7) * (1 - B.q(3, -0.1, 0.7)))
    if t > B.s(3) - 0.1 and not (B.on(4) and B.u(4) > 0.9):
        wash(ax, t, B, B.q(3, -0.1, 0.7) * (1 - B.q(4, -0.1, 0.7)))
    if t > B.s(4) - 0.1 and not (B.on(5) and B.u(5) > 0.9):
        ladder(ax, t, B, B.q(4, -0.1, 0.7) * (1 - B.q(5, -0.1, 0.7)))
    if t > B.s(5) - 0.1 and not (B.on(6) and B.u(6) > 0.9):
        leftovers(ax, t, B, B.q(5, -0.1, 0.7) * (1 - B.q(6, -0.1, 0.7)))
    if t > B.s(6) - 0.1 and not (B.on(10) and B.u(10) > 0.9):
        c_out, c_fol = cue(B, 6, 'In endless') - 0.1, cue(B, 6, 'follow a')
        q = B.q(6, -0.1, 0.7) * (1 - on(t, c_fol - 0.5, 0.6))
        if q > 0:
            grow = on(t, c_out, 1.5)
            if grow < 1:
                k = min(3, int(max(0.0, t - B.s(6) - 0.4) / 0.5)) if t < c_out else 3
                tiles(ax, p1.twists((8, 16, 32, 32)[k], t), 1.4, 1.6, 6.0, q * (1 - ease(1.3 * grow)), wedges=False, zorder=2.5)
            if grow > 0:
                endless(ax, t, B, q, grow, c_out)
            f = 3.0 + 11.0 * grow ** 2                                  # the walls of the box move out of sight
            ax.add_patch(mp.Rectangle((4.4 - f, 4.6 - f), 2 * f, 2 * f, fc='none', ec=GREEN, lw=4 + 4 * pulse(t, c_out - 0.3, 1.0), alpha=q, zorder=4))
            txt(ax, 8.3, 4.6, 'in any box, a limit', q * on(t, cue(B, 6, 'settle') - 0.2, 0.5) * (1 - on(t, c_out + 0.1, 0.4)), size=42, color=GREEN)
        c_r = B.s(9) - 0.1
        rate(ax, t, B, on(t, c_fol - 0.3, 0.7) * (1 - on(t, c_r, 0.7)))
        if t > c_r:
            rough(ax, t, B, on(t, c_r + 0.3, 0.7) * (1 - B.q(10, -0.1, 0.7)))
    if t > B.s(10) - 0.1:
        descend(fig, t, B)


