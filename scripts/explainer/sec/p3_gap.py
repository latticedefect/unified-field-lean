"""How fast does a step forget? One even state that every step leaves alone, and everything else dying at a rate. Shown on a real network
(supersingular curves modulo 313, joined by steps at five), explained by the two roots, then read as physics: the same picture is one tick of
time of a gauge field, and on a coarse grid the project's proof that the pattern dies is a bill one can add up around a single side.

Claims:
- the network: the 26 supersingular curves in characteristic 313, six steps at five from each -> computed in `prepare` (Sage, BrandtModule(313),
  Hecke matrix at 5: symmetric, rows 6; the prime is 1 mod 12, so every curve weighs the same). Positions are a drawing
- the even state is kept, every other pattern shrinks by at most 2 sqrt5/6 = 0.745 a step, at every prime level ->
  Vendor/Whole/Dec25/PictureJoins/WalkRatio.lean:271 brandt_hasRatio_every_level_supplied, from Dec23/FltInputs/EveryLevel.lean:21
  ramanujan_every_level. The bars are the computed pattern; this network's slowest ratio is 0.703
- the even state's roots are 5 and 1, all others lie on the circle of radius sqrt5 -> computed here from the 25 other eigenvalues; the gap is
  2 sqrt5 (cosh eta - cos theta), Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean:158 gap_eq
- a snapshot per ball, a tick of Euclidean ("imaginary") time per step, rate = mass of the lightest particle -> `transfer`, `HasRatio` (Dec23/TransferOperator/KernelGap.lean:28),
  `UniformGap` (LatticeGap.lean:248); the mass is minus the log of the ratio, per tick, classical
- the project's proof of the gap of the SU(2) lattice theory in four dimensions, 0 <= beta <= 2/5, one ratio for boxes of every side from 3 up
  -> Vendor/Whole/Dec25/PatchGap/SlabSU2.lean:391 uniformGap_two_fifths, and its parts:
  (that a gap exists at strong coupling is classical: Osterwalder and Seiler, 1978; the range, uniform in the box, is the project's)
  . refreshing a side = averaging the pattern over it given the rest; what is lost is `lossMap`; one sweep in order of time carries the pattern
    one slice nearer (PatchDecay.lean `sweep_deep`) and costs a fixed share (PatchCriterion.lean `sweep_contract`, `cov_decay`)
  . sides that share no square cannot help each other (HeatL2.lean `loss_pair_nonneg`)
  . a side within one moment lies on at most two squares in time and four in space (SlabCells.lean `cell_sum`)
  . the pull of two sides of a square: 0.1395 with the other two held, 0.0555 with one averaged, 0.026 with both (QuatPlaq.lean `cor_held`,
    `cor_one`, `cor_two`); the band is drawn to these numbers
  . so a time square takes 0.1395 and a space square 0.18 (SlabSU2.lean `loss_time`, `loss_space`; FourLinks.lean `four_links`), and
    2 x 0.1395 + 4 x 0.18 = 0.999 < 1; charged pair by pair a space square would take 3 x 0.1395 (FourLinks.lean, docstring) and the bill is 1.95
- the averaging idea is from the fluid paper -> PatchCriterion.lean, "Where the idea is from" (none of their code is used)
- past 2/5 the bill of this estimate runs over -> the same formulas (TwoSpin.lean `kapp`, and the algebra of `four_core`) evaluated past the
  range where they are proved; the method stops there. The gap at weak coupling -> open (README "What is open", 1). Computer simulations of
  the continuum run at beta near 2.5 (sec/p1_yangmills.py), the right end of the ruler, which is to scale; OpenAI's family at much larger ones (dag/YM_MAP.md 8.4)
- how much the glow fades from slice to slice -> schematic drawing (the proved share is tiny: 0.001/576)
Changed from the last cut: the ring of dots with an invented rate is replaced by a real network with its computed patterns; the table of four
rows ("proved", "open") by the proof itself. The vacuum energy beat is dropped (it belongs to the universe, not to the gap), and the boost and
the ranks 18 and 26 are left to p3_ladder.
"""
from kit import *
import sec.p1_yangmills as p1
from sec.p1_yangmills import tiles, tile_twists

TITLE = 'How fast does a step forget?'

BEATS = [
    ("Every step mixes things up a little. How fast does it forget? Here's a real network. Each ball is a curve, and each line is one step at "
     "the prime five.", 0.8),
    ("Put all the light on one ball, and let every step share it out. One state never changes: the even glow. Everything else is a pattern of "
     "too much and too little, and it dies.", 1.6),
    ("The two roots say why. The even state has roots five and one. Every other pattern's roots are mirror images on the circle, so their sum "
     "falls short. That shortfall is the gap.", 1.6),
    ("Now read it as physics. Let each ball be a snapshot of a whole field, and each step one tick of time. How fast patterns die is the mass "
     "of the lightest particle.", 0.8),
    ("On a coarse grid, the project proves they die. Refresh the sides of the squares one at a time, sweeping back through time. If the sides "
     "were strangers, one sweep would wipe the pattern out.", 0.8),
    ("But every side in a snapshot sits on six squares, two in time and four in space. Through each square, its sides remember a little for each other.", 0.8),
    ("Charge each square at its worst, and the bill runs far over. So use the trick from the fluid proof: average first. Let the other sides "
     "swing, and most of the pull cancels. Now the bill comes to just under one.", 1.4),
    ("Just under is enough. Every sweep loses a fixed share, in a box of any size. But make the grid finer, and the pull grows. There, where "
     "the real world lives, the gap is still open.", 0.8),
    ("One picture, then, for curves and for fields: an even glow, and a gap below it. And those two roots, five and one? One stretched, one "
     "squeezed. That's a change of speed.", 1.2),
]

PRIME, STEP = 313, 5
HISTORY = 'SU(2); known on coarse grids since the 1970s, here with an explicit range'
R5 = 5 ** 0.5


# ------------------------------------------------------------------------------------------------------------------ the network

def spread(T, tries=6, it=2500):
    """Positions in space whose distances follow the number of steps between the curves."""
    n = len(T)
    A = (T > 0) & ~np.eye(n, dtype=bool)
    D = np.where(A, 1.0, np.inf)
    np.fill_diagonal(D, 0)
    for k in range(n):
        D = np.minimum(D, D[:, k:k + 1] + D[k:k + 1, :])
    rng, best = np.random.default_rng(0), None
    W = 1 / (D + np.eye(n)) ** 2
    for _ in range(tries):
        X = rng.normal(0, 1, (n, 3))
        for _ in range(it):
            d = X[:, None] - X[None]
            r = np.linalg.norm(d, axis=2) + 1e-9
            X -= 0.02 * ((W * (r - D) / r)[..., None] * d).sum(1)
        S = (W * (r - D) ** 2).sum()
        if best is None or S < best[0]:
            best = (S, X)
    X = best[1] - best[1].mean(0)
    return X / np.linalg.norm(X, axis=1).max()


def prepare(work):
    p1.prepare(work)
    path = data_path(work, 'p3_gap.npz')
    if os.path.exists(path):
        return
    from sage.all import BrandtModule
    T = np.array([[int(x) for x in r] for r in BrandtModule(PRIME).hecke_matrix(STEP).rows()], float)
    assert (T == T.T).all() and (T.sum(1) == STEP + 1).all()
    ev, Q = np.linalg.eigh(T)                                      # the last is the even state
    p1.run_su2(work, [['slice', 8, 8, 8, 8, 0.4, 60, 30, 3, 5, f'{work}/data/coarse.bin']])
    U = np.fromfile(f'{work}/data/coarse.bin').reshape(-1, 8, 8, 2, 4)
    np.savez(path, T=T, X=spread(T), ev=ev, Q=Q, coarse=np.array([tile_twists(u, 1) for u in U], np.float32))


@lru_cache(maxsize=1)
def data():
    return dict(np.load(data_path(workdir(), 'p3_gap.npz')))


def share(v, u):
    """The state after u steps (u real: eased from step to step)."""
    T = data()['T'] / (STEP + 1)
    k = int(u)
    for _ in range(k):
        v = T @ v
    return v + (T @ v - v) * ease((u - k) / 0.75)


def network(ax, t, a, cx, cy, sc, val, kind='light', size=0.058, flow=0.0, src=None, yaw=None):
    """The balls and lines. `val`: one number per ball; kind 'light' (0 dark, 1 the even glow, more: brighter) or 'sign' (gold +, blue -)."""
    if a <= 0:
        return None
    D = data()
    T, X = D['T'], D['X']
    S = Scene3(rot3(0.5 + 0.13 * t if yaw is None else yaw, 0.28 + 0.06 * math.sin(0.4 * t)), cx, cy, sc, persp=0.18)
    P = S.project(X)
    i, j = np.nonzero(np.triu(T, 1))
    z = (P[i, 2] + P[j, 2]) / 2
    seg = np.stack([P[i, :2], P[j, :2]], axis=1)
    col = np.tile(rgb('#8fa3c4'), (len(i), 1))
    al = (0.30 + 0.30 * np.clip(0.5 + z / 1.4, 0, 1)) * a
    ax.add_collection(LineCollection(seg, colors=np.column_stack([col, al]), linewidths=1.0 + 1.3 * T[i, j], zorder=1.5))
    if flow > 0 and src is not None:                               # light on its way along the lines, both directions
        f = flow
        for s, d in ((i, j), (j, i)):
            w = src[s] * T[s, d] / (STEP + 1)
            q = P[s, :2] + (P[d, :2] - P[s, :2]) * f
            c = np.column_stack([np.tile(rgb('#ffe9a8'), (len(s), 1)), np.clip(5.0 * w, 0, 1) * a * math.sin(math.pi * f)])
            ax.scatter(q[:, 0], q[:, 1], s=26 + 90 * np.clip(w * 3, 0, 1), c=c, linewidths=0, zorder=2.6)
    for k in np.argsort(P[:, 2]):
        v = float(val[k])
        if kind == 'light':
            c = mix('#1a2436', '#ffe9a8', min(1.0, v) ** 0.7) if v < 1 else mix('#ffe9a8', '#fffdf2', min(1, (v - 1) / 4))
            g, gc = min(1.6, 0.8 * v), '#f4d345'
        elif kind == 'even':
            c, g, gc = mix('#1a2436', GREEN, min(1.0, v)), 0.9 * v, GREEN
        else:
            m = min(1.0, abs(v))
            gc = GOLD if v > 0 else BLUE
            c, g = mix('#1a2436', gc, m ** 0.8), 1.1 * m
        f = 1.0 / (1.0 - 0.18 * P[k, 2])
        for h in (3, 2, 1):
            ax.plot([P[k, 0]], [P[k, 1]], 'o', ms=2 * size * sc * f * 80 * 0.9 * (1 + 0.55 * h), color=gc, alpha=min(0.5, 0.11 * g) * a, mec='none', zorder=1.8)
        S.ball(X[k], size, c, n=13, spec=0.30, ambient=0.45)
    S.draw(ax, a, zorder=3)
    return P


PATTERN_START = 7                                                 # the ball that gets all the light


def bars(ax, t, a, B, steps, x0=10.2, y0=1.9, w=5.0, h=5.2):
    """What is left of the pattern after each step, under the bound."""
    D = data()
    n = len(D['T'])
    v = np.zeros(n)
    v[PATTERN_START] = n
    sz = []
    for _ in range(12):
        sz.append(np.linalg.norm(v - 1))
        v = D['T'] @ v / (STEP + 1)
    sz = np.array(sz) / sz[0]
    K = 11
    bw = w / K
    ax.plot([x0 - 0.1, x0 + w + 0.1], [y0, y0], color=GREY, lw=1.8, alpha=a)
    for k in range(K):
        g = ease((steps - k + 0.75) / 0.75) if k else 1.0
        if g > 0:
            ax.add_patch(mp.Rectangle((x0 + k * bw + 0.06, y0), bw - 0.12, h * sz[k] * g, fc=GOLD, alpha=0.85 * a, zorder=2))
    r = 2 * R5 / 6
    k = np.linspace(0, K - 1, 120)
    X, Y = partial(x0 + (k + 0.5) * bw, y0 + h * r ** k, B.q(1, 8.2, 1.6))
    if B.q(1, 8.2, 1.6) > 0:
        glow(ax, X, Y, YELLOW, a, lw=3.6, r=2, zorder=4)
    txt(ax, x0 + w / 2, y0 - 0.45, 'steps', a, size=22, color=GREY, ha='center')
    txt(ax, x0 + w, y0 + h + 0.15, "what's left of the pattern", a, size=24, color=GOLD, ha='right')
    txt(ax, x0 + 3.0 * bw, y0 + h * 0.62, "Ramanujan's bound", a * B.q(1, 9.4, 0.8), size=24, color=YELLOW)


# --------------------------------------------------------------------------------------------------------------- the two roots

def dial(ax, t, B, a, k, u):
    """The roots of x^2 - lam x + 5 in the plane; the sum of a pair is its number, on the ruler below."""
    D = data()
    cx, cy, s = 9.85, 5.15, 1.02
    ax.plot([cx - 3.0 * s, cx + 5.7 * s], [cy, cy], color=DIM, lw=1.6, alpha=a)
    th = np.linspace(0, 2 * math.pi, 200)
    glow(ax, cx + R5 * s * np.cos(th), cy + R5 * s * np.sin(th), YELLOW, a * B.q(2, 3.6, 1.0), lw=3, r=2)
    g = a * B.q(2, 1.6, 0.8)
    for v in (5, 1):
        glowdot(ax, cx + v * s, cy, GREEN, g, ms=17, r=2, zorder=6)
        txt(ax, cx + v * s, cy - 0.5, str(v), g, size=26, color=GREEN, ha='center')
    lam = D['ev'][:-1]
    done = max(0, min(len(lam), k + 1))
    y0 = 1.8
    ax.plot([cx - 4.8 * s * 0.0 - 5.0 * s * 0.6, cx + 5.7 * s], [y0, y0], color=GREY, lw=2, alpha=a * B.q(2, 2.4, 0.8))
    q = a * B.q(2, 2.8, 0.8)                                       # the even state's sum
    U = 0.86                                                      # world units per unit of the ruler
    rx = lambda v: cx + 0.2 + U * v
    glowdot(ax, rx(6), y0, GREEN, q, ms=17, r=2, zorder=6)
    txt(ax, rx(6), y0 + 0.5, '5 + 1', q, size=24, color=GREEN, ha='center')
    for m in range(done):
        z = complex(lam[m] / 2, math.sqrt(5 - lam[m] ** 2 / 4))
        fade = a * (0.55 if m < k else 1.0)
        for w in (z, z.conjugate()):
            ax.plot([cx + s * w.real], [cy + s * w.imag], 'o', ms=8, color=GOLD, alpha=fade, mec='none', zorder=5)
        ax.plot([rx(lam[m])] * 2, [y0 - 0.16, y0 + 0.16], color=GOLD, lw=3, alpha=fade, zorder=5)
    if 0 <= k < len(lam):                                          # the pair being shown, and its sum
        z = complex(lam[k] / 2, math.sqrt(5 - lam[k] ** 2 / 4))
        A, C = (cx + s * z.real, cy + s * z.imag), (cx + s * z.real, cy - s * z.imag)
        ax.plot([A[0], C[0]], [A[1], C[1]], color=GOLD, lw=2, alpha=0.7 * a, zorder=4)
        glowdot(ax, *A, GOLD, a, ms=15, r=2, zorder=7)
        glowdot(ax, *C, GOLD, a, ms=15, r=2, zorder=7)
        ax.plot([C[0], rx(lam[k])], [C[1], y0], color=GOLD, lw=1.6, ls=(0, (4, 3)), alpha=0.6 * a, zorder=2)
        glowdot(ax, rx(lam[k]), y0, GOLD, a, ms=13, r=2, zorder=7)
    e = a * B.q(2, 9.6, 0.9)                                       # as far as a pair on the circle can reach, and the gap
    if e > 0:
        x1, x2 = rx(2 * R5), rx(6)
        ax.plot([x1, x1], [y0 - 0.3, y0 + 0.3], color=YELLOW, lw=4, alpha=e, zorder=6)
        ax.plot([rx(-2 * R5) if rx(-2 * R5) > 0.6 else 0.6, x1], [y0, y0], color=YELLOW, lw=4, alpha=0.8 * e, zorder=3)
        for p, q_ in ((x1, x2), (x2, x1)):
            arrow(ax, (p + q_) / 2, y0 - 0.5, q_, y0 - 0.5, e, WHITE, lw=3, head=18)
        txt(ax, (x1 + x2) / 2, y0 - 0.95, 'the gap', e, size=26, color=WHITE, ha='center')
    txt(ax, cx - 2.9 * s, cy + R5 * s + 0.75, "the others' roots: on the circle", a * B.q(2, 4.4, 0.8), size=24, color=GOLD)
    txt(ax, 15.4, cy + 0.6, 'the even state', a * B.q(2, 1.8, 0.8), size=24, color=GREEN, ha='right')


# ---------------------------------------------------------------------------------------------------------- slices of a field

def slab(ax, x, y, s, a, th=None, col=GREY, lit=None, lw=1.6, m=4, glowcol=GOLD):
    """One instant of the field, a sheet seen from the side; `lit`: how strongly the pattern sits on it."""
    if a <= 0:
        return
    ux, uy = np.array([0.46, 0.30]) * s, np.array([0.0, 0.92]) * s
    O = np.array([x, y]) - (ux + uy) / 2
    if th is not None:
        c = p1.RAMP(th[:m, :m] / math.pi)
        for j in range(m):
            for i in range(m):
                q = O + ux * i / m + uy * j / m
                f = c[j, i, :3]
                ax.add_patch(mp.Polygon([q, q + ux / m, q + (ux + uy) / m, q + uy / m], closed=True, fc=f, ec=BG, lw=1.0, alpha=(0.9 if lit is None else min(0.95, 0.30 + 0.65 * lit)) * a, zorder=2))
    if lit is not None and lit > 0.003:
        for k in (3, 2, 1, 0):
            e = 1 + 0.07 * k
            P0 = np.array([x, y]) - e * (ux + uy) / 2
            ax.add_patch(mp.Polygon([P0, P0 + e * ux, P0 + e * (ux + uy), P0 + e * uy], closed=True, fc=glowcol, ec='none',
                                    alpha=min(0.9, (0.16 if k else 0.22) * lit) * a, zorder=1.5 if k else 2.5))
    for k in range(m + 1):
        for A, D_ in ((ux, uy), (uy, ux)):
            p, q = O + A * k / m, O + A * k / m + D_
            ax.plot([p[0], q[0]], [p[1], q[1]], color=col, lw=lw, alpha=0.85 * a, zorder=3, solid_capstyle='round')


NS = 7
SLX = np.linspace(2.0, 14.0, NS)


def sweep(ax, t, a, y, s, lits, front, mark=None):
    """The slices in time; the refresh front at position `front` (in slices, from the last back)."""
    C = data()['coarse']
    for i in range(NS):
        slab(ax, SLX[i], y, s, a, C[i % len(C)], lit=lits[i])
    if front is not None and 0 <= front <= NS - 1:
        i = int(round(front))
        rng = np.random.default_rng(int(t * 9) + 3)
        ux, uy = np.array([0.46, 0.30]) * s, np.array([0.0, 0.92]) * s
        O = np.array([SLX[i], y]) - (ux + uy) / 2
        for _ in range(7):                                        # sides being refreshed
            k, l = rng.integers(0, 5), rng.integers(0, 4)
            A, D_ = (ux, uy) if rng.random() < 0.5 else (uy, ux)
            p = O + A * k / 4 + D_ * l / 4
            glow(ax, [p[0], p[0] + D_[0] / 4], [p[1], p[1] + D_[1] / 4], WHITE, a, lw=4, r=2, zorder=5)
    arrow(ax, SLX[0] - 1.1, y - 0.86 * s, SLX[-1] + 1.1, y - 0.86 * s, a, GREY, lw=2, head=16)
    txt(ax, SLX[-1] + 1.1, y - 0.86 * s - 0.42, 'imaginary time', a, size=22, color=GREY, ha='right')


# ----------------------------------------------------------------------------------------------------------- the six squares

TCOL, SCOL = '#c9a0e8', BLUE                                       # squares in time, squares in space


def six_pages(ax, t, a, cx, cy, sc, up=(1,) * 6, yaw=None):
    """Six squares round one side, like pages round a spine: two in time, four in space."""
    if a <= 0:
        return
    S = Scene3(rot3(0.42 * t if yaw is None else yaw, 0.30), cx, cy, sc)
    kinds = (0, 1, 1, 0, 1, 1)
    for k in range(6):
        g = up[k]
        if g <= 0:
            continue
        an = k * math.pi / 3
        d = np.array([math.cos(an), 0, math.sin(an)]) * 1.9 * g
        u, v = np.meshgrid(np.linspace(0, 1, 7), np.linspace(-1, 1, 7))
        P = u[..., None] * d + v[..., None] * np.array([0, 1.0, 0])
        S.surface(P[..., 0], P[..., 1], P[..., 2], SCOL if kinds[k] else TCOL, a=0.62, spec=0.15, ambient=0.45)
        E = np.array([[0, 1, 0], d + [0, 1, 0], d + [0, -1, 0], [0, -1, 0]], float)
        for m in range(3):
            pts = E[m] + (E[m + 1] - E[m]) * np.linspace(0, 1, 6)[:, None]
            S.tube(pts, 0.032, WHITE, sides=6, closed=False, a=0.995)
    S.tube(np.array([[0, y, 0] for y in np.linspace(-1.06, 1.06, 8)]), 0.085, GOLD, sides=12, closed=False, a=0.995, bias=2.0)
    S.draw(ax, a)


CT, CS = 0.1395, 0.18                                              # what a time square and a space square take, as proved up to 2/5
HELD, ONE, TWO = 0.1395, 0.0555, 0.026                             # the pull of two sides: the others held, one averaged, both averaged


def kapp(b):
    return b / 4 + b ** 2 * (0.5 + 2.25 * b / 6 + 5 * (2.25 * b) ** 2 / 96) * 0.35356


def space_take(b):
    """The share a space square takes at coupling b, by the algebra of `four_core` with the pulls at b."""
    th1 = b ** 2 / 24
    b2 = 0.45 * b
    c, e = kapp(b), (kapp(b2) + th1 / 2) / (1 - th1)
    th2 = th1 + b2 ** 2 / 24
    c2 = (kapp(0.45 * b2) + th2 / 2) / (1 - th2)
    p = c2 ** 2 + e ** 2 + c ** 2
    q = c2 ** 2 + e ** 2 + c * p
    K = (1 - c) * (5 - 4 * e - math.hypot(e, c)) / 3
    # the largest m with (1 - p - m (1 + 3 c2)) (K - m) = p + 3 q
    A, Bq, C = 1 + 3 * c2, -(1 - p + K * (1 + 3 * c2)), (1 - p) * K - (p + 3 * q)
    return 1 - (-Bq - math.sqrt(Bq * Bq - 4 * A * C)) / (2 * A)


def bill_at(b):
    """(time, space) shares at coupling b, scaled to the rounded numbers of the proof at 2/5."""
    return kapp(b) * CT / kapp(0.4), space_take(b) * CS / space_take(0.4)


BX, BY, BW, BH = 11.6, 1.45, 1.7, 5.4                               # the bill: a column whose full height is one


def bill(ax, a, ts, ss, shown=6.0, label=True, unit=BH):
    """Six takes stacked against the whole."""
    if a <= 0:
        return
    y = BY
    tot = 0.0
    order = [(ts, TCOL), (ts, TCOL)] + [(ss, SCOL)] * 4
    for k, (v, c) in enumerate(order):
        g = ease(min(1, max(0, shown - k)))
        if g <= 0:
            continue
        h = unit * v * g
        tot += v * g
        over = y + h > BY + unit + 1e-6
        ax.add_patch(mp.Rectangle((BX, y + 0.02), BW, max(0.0, h - 0.04), fc=c, alpha=0.85 * a, zorder=3))
        if over:
            z = max(y, BY + unit)
            ax.add_patch(mp.Rectangle((BX, z), BW, y + h - z, fc=RED, alpha=0.75 * a, zorder=3.5))
        y += h
    ax.plot([BX - 0.05, BX - 0.05, BX + BW + 0.05, BX + BW + 0.05], [BY + unit, BY, BY, BY + unit], color=WHITE, lw=3, alpha=a, zorder=4)
    ax.plot([BX - 0.45, BX + BW + 0.45], [BY + unit] * 2, color=GREEN if tot < 1 else RED, lw=4.5, alpha=a, zorder=5)
    if label:
        txt(ax, BX + BW + 0.6, BY + unit, 'the whole', a, size=24, color=GREEN if tot < 1 else RED)
        txt(ax, BX + BW / 2, BY - 0.5, 'won back by the six squares', a, size=22, color=GREY, ha='center')


def pull(ax, t, a, B, swing):
    """A space square seen flat: two gold sides, the other two held or swinging; the band between them is the pull that is left."""
    if a <= 0:
        return
    cx, cy, h = 4.4, 4.5, 2.05
    s1, s2 = swing
    amp = 0.55
    c = HELD * (1 - s1) + ONE * s1
    c = c * (1 - s2) + TWO * s2
    # the pull runs through the square from one gold side to the other
    u = np.linspace(-1, 1, 90)
    w = 1.5 * c / HELD
    yy = w * (1 - 0.35 * np.cos(math.pi * u / 2) ** 2)
    ax.fill_between(cx + u * (h - 0.12), cy - yy, cy + yy, color=YELLOW, alpha=0.20 * a, lw=0, zorder=1)
    for k in np.linspace(-1, 1, 7):
        ax.plot(cx + u * (h - 0.12), cy + k * yy + 0.05 * np.sin(5 * u - 6 * t + k), color=YELLOW, lw=1.8, alpha=0.7 * a, zorder=2)
    for sgn in (-1, 1):
        glow(ax, [cx + sgn * h] * 2, [cy - h, cy + h], GOLD, a, lw=9, r=2, zorder=5)
    for sgn, sw, ph in ((1, s1, 0.0), (-1, s2, 1.1)):
        y = cy + sgn * h
        if sw > 0:                                                # the blur of a swinging side
            for d in np.linspace(-1, 1, 11):
                e = amp * sw * d
                ax.plot([cx - h, cx, cx + h], [y, y + e, y], color=WHITE, lw=5, alpha=0.09 * a, zorder=3)
        e = amp * sw * math.sin(9 * t + ph)
        x = np.linspace(-1, 1, 30)
        ax.plot(cx + h * x, y + e * (1 - x ** 2), color=WHITE, lw=6, alpha=0.9 * a, zorder=4, solid_capstyle='round')
    txt(ax, cx, 7.65, 'one square', a, size=26, color=WHITE, ha='center')
    lab = 'the pull between two sides'
    txt(ax, cx, 1.3, lab, a, size=24, color=YELLOW, ha='center')


# -------------------------------------------------------------------------------------------------------------------- frames

def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    D = data()
    n = len(D['T'])
    ax = cam(fig, zorder=1)
    top = cam(fig, zorder=5)
    heading(top, TITLE, B.a(0, 0.8) * (1 - B.q(1, 0.0, 0.8)))
    out = B.q(3, 0.6, 1.4) if B.on(3) else 0.0
    if out < 1:
        # ---- beats 0 to 2: the network
        cx = keyed(t, [(0, 8.0), (B.s(1) - 0.3, 8.0), (B.s(1) + 1.2, 4.75), (B.s(2), 4.75), (B.s(2) + 1.2, 3.55), (1e4, 3.55)])
        sc = keyed(t, [(0, 4.1), (B.s(1) - 0.3, 4.1), (B.s(1) + 1.2, 3.9), (B.s(2), 3.9), (B.s(2) + 1.2, 3.0), (1e4, 3.0)])
        cy = keyed(t, [(0, 4.3), (B.s(2), 4.3), (B.s(2) + 1.2, 4.5), (1e4, 4.5)])
        a = ease((t - 0.2) / 1.2) * (1 - out)
        if not B.on(1):
            pulse = 0.35 + 0.18 * np.sin(1.4 * t + np.arange(n) * 1.7)
            network(ax, t, a, cx, cy, sc, -pulse - 0.2, 'sign')
            txt(top, 15.4, 0.95, 'the supersingular curves modulo 313', B.q(0, 3.4, 0.8), size=20, color=GREY, ha='right')
        elif not B.on(2):
            v0 = np.zeros(n)
            v0[PATTERN_START] = n
            step = max(0.0, (B.u(1) - 2.2) / 0.80)
            step = min(step, 9.99)
            v = share(v0, step)
            fl = (step - int(step)) / 0.75
            even = B.q(1, 4.9, 0.8) * (1 - B.q(1, 7.4, 0.8))        # the even glow by itself, then the pattern with it taken away
            sg = B.q(1, 7.4, 0.8)
            pre = v0
            for _ in range(int(step)):
                pre = D['T'] @ pre / (STEP + 1)
            if sg > 0:                                            # replay: the pattern alone, step by step
                st = max(0.0, (B.u(1) - 8.3) / 0.52)
                w = share(v0, st) - 1
                network(ax, t, a * sg, cx, cy, sc, np.sign(w) * np.minimum(1.0, (np.abs(w) / 2.4) ** 0.6), 'sign')
                bars(top, t, sg, B, st)
            if sg < 1:
                if even > 0.5:
                    network(ax, t, a * (1 - sg), cx, cy, sc, np.full(n, 1.0) * even, 'even')
                    txt(top, 12.6, 4.9, 'the even glow', even, size=34, color=GREEN, ha='center')
                    txt(top, 12.6, 4.2, 'every step leaves it alone', even, size=24, color=GREY, ha='center')
                else:
                    network(ax, t, a * (1 - sg), cx, cy, sc, v * B.q(1, 0.6, 0.8) + (1 - B.q(1, 0.6, 0.8)) * 0.3, 'light',
                            flow=min(1.0, fl) if fl < 1 and B.u(1) > 2.2 else 0.0, src=pre)
        else:
            # one pattern after another, each with its roots
            u = B.u(2) - 4.6
            m = len(D['ev']) - 1
            k = -1 if u < 0 else min(m - 1, int(m * ease(min(1.0, u / 6.0)) * 0.999))
            if k < 0:
                w = np.full(n, 0.9)
                network(ax, t, a, cx, cy, sc, w, 'even')
            else:
                q = D['Q'][:, k]
                q = q * np.sign(q[np.argmax(np.abs(q))])
                r = D['ev'][k] / 6
                b = q / np.abs(q).max()
                network(ax, t, a, cx, cy, sc, np.sign(b) * np.abs(b) ** 0.7 * (0.75 + 0.25 * math.cos(3 * t)), 'sign')
            dial(top, t, B, B.q(2, 0.8, 0.9) * (1 - out), k, u)
    if B.on(3) and not (B.on(5) and B.u(5) > 1.2):
        # ---- beats 3 and 4: snapshots, ticks, and a sweep back through time
        L = (B.q(3, 0.4, 1.0)) * (1 - B.q(5, 0.0, 1.0))
        C = D['coarse']
        g = B.q(3, 2.4, 1.8)                                      # the balls open into snapshots, which line up in time
        P = Scene3(rot3(0.5 + 0.13 * B.s(3), 0.28), 3.55, 4.5, 3.0, persp=0.18).project(D['X'])
        y, s = 4.7, 3.4
        if g < 1:
            for i in range(n):
                p = P[i, :2]
                tgt = np.array([SLX[i % NS], y])
                q = p + (tgt - p) * g
                fade = 1.0 if i < NS else 1 - g
                slab(ax, q[0], q[1], 1.0 + (s - 1.0) * g if i < NS else 1.0 + 0.6 * g, L * fade, C[i % len(C)], lw=1.0)
        else:
            lits, front = np.zeros(NS), None
            if not B.on(4):                                       # a pattern set going at one end, dying tick by tick
                u = (B.u(3) - 5.0) / 0.62
                for i in range(NS):
                    lits[i] = 0.62 ** i * ease(u - i) if u > i else 0.0
                txt(top, 8, 7.75, 'a tick of imaginary time', B.q(3, 4.4, 0.7) * (1 - B.q(4, 0.0, 0.6)), size=26, color=WHITE, ha='center')
                txt(top, 15.4, 8.4, 'fading: schematic', B.q(3, 4.8, 0.7) * (1 - B.q(4, 0.0, 0.6)), size=18, color=GREY, ha='right')
            else:
                u = B.u(4)
                txt(top, 0.6, 8.4, HISTORY, L * B.q(4, 0.6, 0.8), size=20, color=GREY)
                lits[-1] = ease((u - 0.6) / 0.8)
                go = 8.0                                          # when the sweep begins
                if u > 3.0:                                       # refreshing sides here and there on the last slice
                    front = NS - 1
                if u > go:
                    f = (u - go) / 0.42
                    front = NS - 1 - f
                    lits[-1] = 1 - ease(f / 1.2)
                txt(top, SLX[-1] - 0.2, 7.45, 'a pattern', L * B.q(4, 1.0, 0.7) * (1 - B.q(4, go, 0.6)), size=26, color=GOLD, ha='center')
                txt(top, 8, 7.75, 'strangers: gone in one sweep', L * B.q(4, go + 1.4, 0.8), size=28, color=WHITE, ha='center')
            sweep(ax, t, L, y, s, lits, front)
    if B.on(5) and not (B.on(6) and B.u(6) > 1.2):
        a = B.q(5, 0.3, 1.0) * (1 - B.q(6, 0.0, 1.0))
        up = [ease((B.u(5) - x) / 0.8) for x in (1.6, 2.8, 3.05, 1.9, 3.3, 3.55)]
        six_pages(ax, t, a, 6.0, 4.4, 1.95 + 0.0 * t, up)
        txt(top, 11.6, 6.3, 'one side', a * B.q(5, 0.5, 0.6), size=28, color=GOLD)
        txt(top, 11.6, 5.3, 'two squares in time', a * B.q(5, 1.7, 0.7), size=28, color=TCOL)
        txt(top, 11.6, 4.3, 'four in space', a * B.q(5, 2.9, 0.7), size=28, color=SCOL)
    if B.on(6) and not (B.on(7) and B.u(7) > 1.2):
        a = B.q(6, 0.4, 0.9) * (1 - 0.0 * B.q(7, 0.0, 1.0))
        s1, s2 = B.q(6, 6.6, 1.2), B.q(6, 8.0, 1.2)
        pull(ax, t, a * (1 - B.q(7, 0.0, 1.0)), B, (s1, s2))
        # the bill: pair by pair at its worst, then with the other sides averaged
        m = B.q(6, 9.4, 1.6)
        ss = 3 * HELD + (CS - 3 * HELD) * m
        unit = 3.3 + (BH - 3.3) * m
        bill(top, a, CT, ss, shown=(B.u(6) - 1.4) / 0.42, unit=unit, label=B.u(6) > 1.6)
        txt(top, BX + BW + 0.6, BY + 3.3 * 1.75, 'over', a * B.q(6, 3.6, 0.6) * (1 - B.q(6, 6.4, 0.8)), size=28, color=RED)
        txt(top, BX + BW + 0.6, BY + BH - 0.55, 'just under', a * B.q(6, 11.0, 0.8) * (1 - B.q(7, 0.0, 0.6)), size=26, color=GREEN)
    if B.on(7) and not (B.on(8) and B.u(8) > 1.0):
        a = 1 - B.q(8, 0.0, 0.9)
        # the sweeps, each losing a share; then the grid gets finer and the bill runs over
        b = 0.4 + 0.11 * B.q(7, 6.6, 4.0)
        ts, ss = bill_at(b)
        bill(top, a, ts, ss, unit=BH - 1.5 * B.q(7, 6.6, 3.0), label=True)
        q = B.q(7, 0.3, 1.0) * a
        txt(top, 0.6, 8.4, HISTORY, q, size=20, color=GREY)
        txt(top, 15.4, 8.4, 'fading: schematic', q, size=18, color=GREY, ha='right')
        C = D['coarse']
        U = (B.u(7) - 1.2) / 0.9
        for i in range(5):
            k = 4 - i
            lit = 0.78 ** k * ease(U - k + 1) * (0.35 if U > k + 1 else 1.0) if U > k - 1 else 0.0
            slab(ax, 1.7 + 2.05 * i, 5.2, 2.9, q * (1 - B.q(7, 6.2, 0.8) * 0.0), C[i], lit=lit)
        txt(top, 5.8, 7.7, 'every sweep loses a share', q * B.q(7, 1.4, 0.7) * (1 - B.q(7, 6.6, 1.0)), size=26, color=GREEN, ha='center')
        # the ruler from coarse to fine
        r = B.q(7, 5.6, 1.0) * a
        x0, x1, yy = 1.0, 9.7, 1.75
        xg = x0 + 0.16 * (x1 - x0)
        ax.plot([xg, x1], [yy, yy], color=RED, lw=5, alpha=0.8 * r, ls=(0, (2, 1.6)), zorder=2)
        glow(ax, [x0, xg], [yy, yy], GREEN, r, lw=7, r=2, zorder=3)
        xm = x0 + (x1 - x0) * b / 2.5
        glowdot(ax, xm, yy, WHITE, r, ms=14, r=2, zorder=6)
        txt(top, x0, yy + 0.5, 'coarse: proved', r, size=24, color=GREEN)
        txt(top, (xg + x1) / 2 + 0.4, yy + 0.5, 'finer: open', r * B.q(7, 8.0, 0.8), size=24, color=RED, ha='center')
        txt(top, x1, yy - 0.45, 'where simulations run', r * B.q(7, 8.8, 0.8), size=20, color=GREY, ha='right')
        glowdot(ax, x1, yy, GREY, r * B.q(7, 8.8, 0.8), ms=9, r=1, zorder=5)
    if B.on(8):
        finish(fig, t, B)


def finish(fig, t, B):
    """The even glow again, and its two roots: equal sides stretched and squeezed, the area kept."""
    ax = cam(fig, zorder=2)
    D = data()
    a = B.q(8, 0.3, 1.0)
    sh = B.q(8, 5.0, 1.2)
    network(ax, t, a * (1 - 0.0 * sh), 8.0 - 4.2 * sh, 4.5, 3.7 - 0.5 * sh, np.full(len(D['T']), 0.95), 'even')
    if sh > 0:
        x0, y0, s = 8.7, 2.0, 1.12
        e = B.q(8, 7.2, 2.6)
        w, h = R5 * R5 ** e, R5 * R5 ** -e
        x = np.linspace(0.9, 5.6, 200)
        y = 5 / x
        arrow(ax, x0, y0, x0 + 6.0 * s, y0, sh, GREY, lw=1.8, head=14)
        arrow(ax, x0, y0, x0, y0 + 5.6 * s, sh, GREY, lw=1.8, head=14)
        ax.plot(x0 + s * x, y0 + s * y, color=YELLOW, lw=3, alpha=0.8 * sh, zorder=2)
        ax.add_patch(mp.Rectangle((x0, y0), s * w, s * h, fc=GREEN, ec='none', alpha=0.22 * sh, zorder=1))
        glow(ax, [x0, x0 + s * w], [y0 + s * h] * 2, GREEN, sh, lw=3, r=1)
        glow(ax, [x0 + s * w] * 2, [y0, y0 + s * h], GREEN, sh, lw=3, r=1)
        glowdot(ax, x0 + s * w, y0 + s * h, WHITE, sh, ms=15, r=2, zorder=6)
        q = B.q(8, 9.4, 0.7)
        txt(ax, x0 + s * w / 2, y0 - 0.45, '5', q, size=30, color=GREEN, ha='center')
        txt(ax, x0 + s * w + 0.35, y0 + s * h / 2, '1', q, size=30, color=GREEN)
        txt(ax, 15.4, 7.6, 'one stretched, one squeezed', q, size=26, color=WHITE, ha='right')
