"""The object: a lattice changed at one prime. The square grid times one of its own points is a sparser copy of itself, one point in
five (gold). The mirror-image point gives a mirror-image copy (purple). Turn the grid until its purple points sit on the gold ones:
that turn is the change. Nothing is stretched, one point in five is shared, and only the prime five can tell the two grids apart.

Claims:
- (2 + i) times the grid is the set of grid points with 5 | b m - a n, one in five -> Vendor/Whole/Dec14/GaussianShtuka/GaussianShtuka.lean:
  mem_map_gmul_iff, relIndex_map_gmul
- the turn is multiplication by (2 + i)/(2 - i), of length one: no stretching -> same file: rot_normSq, rot_isometry
- the turn carries the mirror copy (2 - i)L onto the gold copy (2 + i)L -> same file: M_eq_map_rot (this is the whole proof, drawn)
- the turned grid and the old one share the gold points and nothing else -> same file: inf_eq
- down by five, up by five, and the area of a cell is unchanged -> same file: down_eq, up_eq, gauss_leg, gaussInf_covolume
- away from the prime five the two grids agree -> Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean: LegModification.agree_off_legs; drawn
  as: five equal hops along any new point (three of them at once) end on gold, since the new grid over gold has five classes (up_eq)
- at two the only candidate, (1 + i)/(1 - i) = i, is a quarter turn that moves nothing, so two is marked as an exception; the tree's rung at
  two is a step down paid for at infinity, a different object -> computed; Vendor/Whole/Dec17/GaussianLadder/GaussianLadder.lean: gaussInfTwo
- for an odd prime the step exists exactly when the prime is a sum of two squares; none at three -> GaussianShtuka.lean: split_iff,
  no_shtuka_inert. "Distance squared is five" = 2^2 + 1^2
- D4, the tightest lattice in four dimensions (classical), has the step at every prime but two; E8 at every prime. This is about D4, not
  about dimension four: the plain grid Z^4 does step at two (a half-integer reflection, sharing D4 with index two; computed) -> Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean:
  doubling_run, d4ShtukaInf, no_d4Kneser_two; e8ShtukaInf (Dec14/CdBalance/CdShtuka.lean)
- no assumptions for these three lattices -> HurwitzShtuka.lean: doubling_run
- over function fields this is a shtuka, used by Drinfeld and Lafforgue for the Langlands correspondence -> classical
- over the ordinary rationals no definition is published; the tree's is a candidate -> AbsoluteShtuka.lean, module docstring
- the strip of places with a window over each prime is a schematic drawing; the root systems are computed (24 roots of D4 in the Coxeter
  plane of F4, 240 of E8 in its own)
- a step at a prime: from a grid down to a sublattice of index p and up again into another grid -> the pair (inf, turned grid) of GaussianShtuka.lean,
  down_eq, up_eq; drawn as the old points draining away and the new ones coming out of the gold
- the growing circle and its hand: distance squared runs from 0 to 5, then back to 3; the points lit are the grid points on it -> computed
Changed from the last cut: (27 December) a breath after the lines that carry the chapter; words and pictures as they were.
Refined (2026-12-26): every picture is timed on its word; the section opens on the lattice and the seesaw p2_endings leaves; "a step" is now said and
shown (down to the gold points alone, then up into the new grid); why the two grids share points is now said (the turn sets the new grid's purple
points on the old grid's gold ones); three new points hop at once; light runs along the strip of places and only the grid over five answers; the
lattice is folded into the empty box of the number, which p3_quadratic takes up.
Changed from the cut before: "turned by exactly the right angle" now has its reason (mirror copy lands on gold); the claim that the step
exists at primes in general is corrected (the square grid: only sums of two squares; D4: not at two; E8: every prime).
"""
import cmath
import itertools
from kit import *
from engine import cue as word_at

TITLE = 'A lattice changed at one prime'
BEATS = [
    "So what can change at a single prime, and still balance? Start with the simplest lattice there is: the square grid.",
    "Its points are numbers you can multiply. Multiply them all by one point, and the whole grid turns, stretches, and lands on some of its own points: the gold ones.",
    ("Look inside one gold square: five points of the old grid. So keeping only the gold costs exactly a factor of five.", 0.6),
    "Multiply by that point's mirror image instead, and you get a mirror-image copy, just as sparse, leaning the other way.",
    "Now pick up the whole grid, and turn it until its purple points land on the gold ones. Both copies are the same size, so a pure turn does it.",
    ("So the gold points belong to both grids, and no others do. That's one step at the prime five: down to gold, then up into the "
     "new grid, a factor of five each way. The seesaw is level.", 0.8),
    "And only the prime five can tell the two apart. Take any new point, repeat the hop out to it five times, and you're standing on gold.",
    "Not every prime can do this. We needed a grid point whose distance, squared, is five. For three, the circle slips between the points, so there's no such turn.",
    "With more room, the exceptions go away. In four dimensions, the tightest lattice takes the same step at every prime except two. In eight, its big sister takes it at every prime.",
    ("Over function fields this object is called a shtuka, and it drives the Langlands program. Over the ordinary numbers there's no agreed definition. This is the project's candidate, and for these three lattices it needs no assumptions.", 0.7,
     "Over function fields this object is called a shtooka, and it drives the Langlands program. Over the ordinary numbers there's no agreed definition. This is the project's candidate, and for these three lattices it needs no assumptions."),
    "And every step comes with a number. Follow the number, and you end up in physics.",
]

PI_ = complex(2, 1)
ROT = PI_ / PI_.conjugate()
ANG = cmath.phase(ROT)
N = 13
GRID = np.array([complex(a, b) for a in range(-N, N + 1) for b in range(-N, N + 1)])


def in_gold(z):
    a, b = np.round(z.real).astype(int), np.round(z.imag).astype(int)
    return ((2 * a + b) % 5 == 0) & ((2 * b - a) % 5 == 0)


GOLD_PTS = GRID[in_gold(GRID)]
MIRROR_PTS = GOLD_PTS.conjugate()
CELL = np.array([0, PI_, PI_ * (1 + 1j), PI_ * 1j, 0])


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def pts(ax, z, col, a, ms, z_=4, halo=0.0):
    """Dots with one opacity each (a: number or array), ms points wide; `halo` adds a soft ring of light."""
    z = np.atleast_1d(np.asarray(z, complex))
    a = np.clip(np.broadcast_to(np.asarray(a, float), z.shape), 0, 1)
    k = a > 0.004
    if not k.any():
        return
    c, ms = np.broadcast_to(rgb(col), (k.sum(), 3)), np.broadcast_to(np.asarray(ms, float), z.shape)[k]
    for r, f in ((2.6, 0.10 * halo), (2.05, 0.10 * halo), (1.5, 0.12 * halo), (1.0, 1.0)):
        if f > 0:
            ax.scatter(z.real[k], z.imag[k], s=(ms * r) ** 2, c=np.column_stack([c, f * a[k]]), edgecolors='none', zorder=z_ - (r > 1) * 0.05)


def rings(ax, z, col, a, ms, lw=2.0, z_=5.5):
    if a > 0.004:
        z = np.atleast_1d(z)
        ax.plot(z.real, z.imag, 'o', ms=ms, mfc='none', mec=col, mew=lw, alpha=min(1, a), zorder=z_)


def ping(ax, z, t, t0, ms, d=0.9, col=WHITE):
    """A ring that opens and fades once, from t0."""
    f = (t - t0) / d
    if 0 < f < 1:
        rings(ax, z, col, 1 - f, ms * (1 + 1.5 * f), 2.4)


def netlines(ax, w, col, a, lw=1.0, n=14, tr=lambda z: z, z_=2):
    """The grid lines of the grid multiplied by w."""
    if a <= 0:
        return
    seg = []
    for k in range(-n, n + 1):
        for p, q in ((complex(-n, k), complex(n, k)), (complex(k, -n), complex(k, n))):
            p, q = tr(w * p), tr(w * q)
            seg.append([(p.real, p.imag), (q.real, q.imag)])
    ax.add_collection(LineCollection(seg, colors=col, linewidths=lw, alpha=min(1, a), zorder=z_))


def poly(ax, z, col, a, fill=0.16, lw=3, zorder=3):
    if a <= 0:
        return
    ax.add_patch(mp.Polygon(np.column_stack([z.real, z.imag]), closed=True, fc=col, ec='none', alpha=fill * a, zorder=zorder))
    ax.plot(z.real, z.imag, color=col, lw=lw, alpha=min(1, a), zorder=zorder + 0.1, solid_joinstyle='round')


def bead(ax, x, y, r, col, a, label):
    if a <= 0:
        return
    for k in range(12):
        f = k / 11
        ax.add_patch(mp.Circle((x - 0.24 * r * f, y + 0.26 * r * f), r * (1 - 0.72 * f), color=mix(mix(col, BG, 0.30), mix(col, WHITE, 0.45), f),
                               alpha=a if k == 0 else a * 0.30, lw=0, zorder=8 + 0.01 * k))
    ax.text(x, y - 0.01, label, fontsize=26, color=BG, ha='center', va='center', alpha=a, zorder=8.2, fontweight='bold')


def small_seesaw(ax, cx, cy, a, left, right, wob=0.0):
    """The seesaw of the balance section, two trays: what was lost on the way down, what was gained on the way up."""
    if a <= 0:
        return
    s = math.log(5) * (right - left)
    th = 0.2 * math.tanh(0.6 * s) + wob
    H = 1.9
    (xl, yl), (xr, yr) = (cx - H * math.cos(th), cy + H * math.sin(th)), (cx + H * math.cos(th), cy - H * math.sin(th))
    ax.add_patch(mp.Polygon([(cx - 0.4, cy - 0.8), (cx + 0.4, cy - 0.8), (cx, cy)], closed=True, color=GREY, alpha=a, lw=0, zorder=7))
    ax.plot([xl, xr], [yl, yr], color=WHITE, lw=4.5, alpha=a, zorder=7.1, solid_capstyle='round')
    for x, y, f, col, lab in ((xl, yl, left, GOLD, 'down'), (xr, yr, right, BLUE, 'up')):
        ax.plot([x - 0.9, x + 0.9], [y + 0.3, y + 0.3], color=WHITE, lw=4.5, alpha=a, zorder=7.1, solid_capstyle='round')
        ax.plot([x, x], [y, y + 0.3], color=WHITE, lw=3, alpha=a, zorder=7.1)
        bead(ax, x, y + 0.3 + 0.56 + 1.4 * (1 - f), 0.54, col, a * f, '5')
        txt(ax, x, y - 0.5, lab, a * min(1, 2 * f), size=26, color=col, ha='center', slide=0, zorder=7.5)


@lru_cache(maxsize=None)
def coxeter_plane(kind):
    """Points (n x 2) and edges of a root system in its Coxeter plane, scaled to radius one."""
    if kind == 'Z2':
        return np.array([[1, 0], [0, 1], [-1, 0], [0, -1.0]]), np.array([[0, 1], [1, 2], [2, 3], [3, 0]])
    if kind == 'D4':
        R = [np.array(v, float) for v in itertools.product((-1, 0, 1), repeat=4) if sum(x * x for x in v) == 2]
        simple, h = [np.array(v, float) for v in ((0, 1, -1, 0), (0, 0, 1, -1), (0, 0, 0, 1), (.5, -.5, -.5, -.5))], 12
    else:
        R = []
        for i, j in itertools.combinations(range(8), 2):
            for si in (1, -1):
                for sj in (1, -1):
                    v = np.zeros(8)
                    v[i], v[j] = si, sj
                    R.append(v)
        R += [np.array(s) for s in itertools.product((0.5, -0.5), repeat=8) if sum(x < 0 for x in s) % 2 == 0]
        e = np.eye(8)
        simple = [0.5 * np.array([1, -1, -1, -1, -1, -1, -1, 1.0]), e[0] + e[1]] + [e[k + 1] - e[k] for k in range(6)]
        h = 30
    R = np.array(R)
    C = np.eye(R.shape[1])
    for a in simple:
        C = C @ (np.eye(R.shape[1]) - 2 * np.outer(a, a) / (a @ a))
    w, V = np.linalg.eig(C)
    v = V[:, int(np.argmin(np.abs(np.angle(w) - 2 * math.pi / h)))]
    u1 = np.real(v) / np.linalg.norm(np.real(v))
    u2 = np.imag(v) - (np.imag(v) @ u1) * u1
    P = np.stack([R @ u1, R @ (u2 / np.linalg.norm(u2))], axis=1)
    G = R @ R.T
    E = np.argwhere(np.triu(np.abs(G - 1) < 1e-9))
    return P / np.hypot(*P.T).max(), E


DIMS = [('Z2', 'the square grid', lambda p: p % 4 == 1), ('D4', r'$D_4$, four dimensions', lambda p: p != 2), ('E8', r'$E_8$, eight dimensions', lambda p: True)]
PRIMES = [2, 3, 5, 7, 11, 13]
COLX, COLY, COLR = (2.9, 8.0, 13.1), 5.75, 1.9


def root_picture(ax, kind, cx, cy, R, ang, a):
    if a <= 0:
        return
    k = ('Z2', 'D4', 'E8').index(kind)
    P, E = coxeter_plane(kind)
    c, s = math.cos(ang), math.sin(ang)
    Q = P @ np.array([[c, s], [-s, c]]) * R + np.array([cx, cy])
    f = min(1.0, R / 1.9)
    ax.add_collection(LineCollection(Q[E], colors=mix(BLUE, WHITE, 0.2), linewidths=(2.6, 1.1, 0.35)[k] * max(0.6, f), alpha=(0.75, 0.45, 0.16)[k] * a, zorder=3))
    ax.plot(Q[:, 0], Q[:, 1], 'o', ms=(13, 8, 4)[k] * max(0.45, f), color=GOLD, alpha=a, mec='none', zorder=4)


def dims_scene(ax, t, B):
    """The square's four nearest points become its picture; two lattices with more room beside it; a lamp for each prime."""
    s8 = B.s(8)
    leave = at(t, B.s(9) - 0.5, 1.3)                                     # the three shrink to badges over the next picture
    a = 1 - at(t, B.s(9) - 0.5, 0.6)
    go = at(t, s8 + 0.1, 1.5)
    t0 = (s8 - 0.3, cue(B, 8, 'In four') - 0.1, cue(B, 8, 'In eight') - 0.1)
    for k, (kind, lab, ok) in enumerate(DIMS):
        f = at(t, t0[k], 0.8)
        if f <= 0:
            continue
        x, y, R = COLX[k], COLY, COLR * (0.6 + 0.4 * f)
        if k == 0:
            x, y, R = lerp(8.0, x, go), lerp(4.5, y, go), lerp(1.25, COLR, go)
        ang = 0.30 * max(0.0, t - s8 - 0.3) + (math.pi / 4 if k == 0 else 0) * go
        bx, by = 9.7 + 2.1 * k, 7.55
        root_picture(ax, kind, lerp(x, bx, leave), lerp(y, by, leave), lerp(R, 0.66, leave), ang, f * lerp(1.0, 0.45, leave) if t < B.s(9) + 1.0 else 0)
        txt(ax, COLX[k], 3.35, lab, f * a * (go if k == 0 else 1), size=26, ha='center')
        for j, p in enumerate(PRIMES):
            tj = {0: s8 + 1.3 + 0.13 * j, 1: cue(B, 8, 'takes the same') + 0.2 * j if p != 2 else cue(B, 8, 'except two') + 0.1,
                  2: cue(B, 8, 'takes it at') + 0.18 * j}[k]
            g = at(t, tj, 0.35) * a
            if g <= 0:
                continue
            xj, yj = COLX[k] + 0.80 * (j - 2.5), 2.35
            good = ok(p)
            col = GREEN if good else RED
            pop = 1 + 0.16 * math.exp(-((t - tj - 0.3) / 0.25) ** 2)
            ax.add_patch(mp.Circle((xj, yj), 0.35 * pop, fc=col if good else BG, ec=col, lw=2.2, alpha=g, zorder=4))
            ax.text(xj, yj - 0.01, str(p), fontsize=23, color=BG if good else RED, ha='center', va='center', alpha=g, zorder=5, fontweight='bold')
    txt(ax, 2.9, 1.35, '2: a quarter turn, nothing moves', at(t, s8 + 2.2, 0.8) * a, size=22, color=RED, ha='center')


PLACES = ['2', '3', '5', '7', '11', '∞']
PX = np.linspace(1.6, 14.4, 6)
SMALL = GRID[(np.abs(GRID.real) <= 7) & (np.abs(GRID.imag) <= 7)]
LAP, BEAT5 = 3.0, 2.2                                                   # the runner's time along the strip; when it first reaches five


def runner(t, B):
    """Where the light on the strip is."""
    v = (PX[-1] + 1.1 - (PX[0] - 1.1)) / LAP
    return PX[0] - 1.1 + v * ((t - B.s(9) - BEAT5 + (PX[2] - PX[0] + 1.1) / v) % LAP)


def step_now(t, B):
    """The lattice over five steps each time the light passes: there, and back."""
    u = (t - B.s(9) - BEAT5) / LAP
    n = math.floor(u)
    if n < 0:
        return 0.0
    f = ease((u - n) * LAP / 1.5)
    return f if n % 2 == 0 else 1 - f


def lens(ax, x, y, r, sc, th, a, ec, lw, five, big=0.0):
    """A window onto the lattice over one place."""
    c = mp.Circle((x, y), r, fc='#141926', ec=ec, lw=lw, alpha=a, zorder=4)
    ax.add_patch(c)
    layers = [(SMALL, GREY, lerp(4.5, 7, big))]
    if five:
        layers = layers + [(SMALL * cmath.exp(1j * th), BLUE, lerp(5, 8, big)), (GOLD_PTS, GOLD, lerp(8, 14, big))]
    for z, col, ms in layers:
        z = z[np.abs(z) * sc < r * 1.05]
        ln, = ax.plot(x + sc * z.real, y + sc * z.imag, 'o', ms=ms, color=col, alpha=a, mec='none', zorder=5)
        ln.set_clip_path(c)


def places_scene(ax, t, B):
    """Schematic: one window over each place; the grid is the same in all of them, except over five, where it takes its step."""
    s9, s10 = B.s(9), B.s(10)
    a = 1 - at(t, s10 - 0.2, 0.7)
    grow = at(t, s10 - 0.2, 1.8)                                        # the window over five opens to fill the frame
    gone = at(t, cue(B, 10, 'Follow') + 0.1, 1.5)
    u = np.linspace(0.5, 15.5, 200)
    wave = lambda x: 2.15 + 0.16 * np.sin(0.75 * x)
    if a > 0:
        gx, gy = partial(u, wave(u), at(t, s9 - 0.1, 1.5))
        glow(ax, gx, gy, GREY, 0.9 * a, lw=2.6)
    x0 = runner(t, B)
    on = at(t, s9 + 1.2, 0.6) * a * min(1.0, max(0.0, (x0 - 0.5) / 0.6), max(0.0, (15.5 - x0) / 0.6))
    if on > 0:
        glowdot(ax, x0, wave(x0), WHITE, on, ms=13, zorder=7)
    named = at(t, cue(B, 9, 'ordinary numbers'), 0.7)
    th = ANG * step_now(t, B)
    for k, (x, lab) in enumerate(zip(PX, PLACES)):
        five = lab == '5'
        f = at(t, s9 + 0.2 + 0.18 * k, 0.7) * (1.0 if five else a)
        if f <= 0:
            continue
        y0, r, yc, sc = wave(x), 1.17, 4.55, 0.42
        hit = math.exp(-((x0 - x) / 0.7) ** 2) * (on > 0)
        col = YELLOW if five else mix(GREY, WHITE, hit)
        glowdot(ax, x, y0, YELLOW if five else GREY, f * a, ms=12)
        txt(ax, x, y0 - 0.62, lab, f * a * named, size=28, color=YELLOW if five else WHITE, ha='center')
        for sx in (-1, 1):
            ax.plot([x + 0.05 * sx, x + 0.62 * r * sx], [y0 + 0.12, yc - 0.79 * r], color=YELLOW if five else mix(DIM, WHITE, hit), lw=1.4, alpha=0.7 * f * a)
        if five and gone >= 1:
            continue
        if five:
            x, yc, r, sc = lerp(x, 4.4, grow), lerp(yc, 4.5, grow), lerp(r, 3.7, grow), lerp(sc, 1.0, grow)
            x, r, sc = lerp(x, 8.0, gone), r * (1 - gone) + 0.02, sc * (1 - gone) + 0.005     # and is swallowed by the number
        lens(ax, x, yc, r, sc, th, f, col, (2.8 if five else 1.8) + 2.2 * hit, five, big=grow)
    # what it is called, and where
    txt(ax, 1.0, 7.75, 'shtuka', at(t, cue(B, 9, 'called') + 0.2, 0.6) * a, size=46, color=YELLOW)
    txt(ax, 1.0, 6.85, 'over function fields', at(t, s9 + 0.2, 0.6) * a * (1 - at(t, cue(B, 9, 'Over the ordinary') - 0.2, 0.5)), size=24, color=GREY)
    txt(ax, 1.0, 6.85, 'over ℚ: a candidate definition', at(t, cue(B, 9, "no agreed"), 0.7) * a, size=24, color=GREY)
    txt(ax, 8.0, 1.0, 'schematic', at(t, s9 + 1.0, 0.8) * a, size=20, color=GREY, ha='center')
    # the three lattices of the last picture, as badges
    tb = cue(B, 9, 'for these three')
    for k, (kind, _, _) in enumerate(DIMS):
        f = lerp(0.45, 1.0, at(t, tb + 0.25 * k, 0.5)) * a * at(t, B.s(9) + 0.99, 0.02)
        root_picture(ax, kind, 9.7 + 2.1 * k, 7.55, 0.66 * (1 + 0.18 * math.exp(-((t - tb - 0.3 - 0.25 * k) / 0.25) ** 2)), 0.30 * max(0.0, t - B.s(8) - 0.3) + (math.pi / 4 if k == 0 else 0), f)
    txt(ax, 11.8, 6.4, 'no assumptions', at(t, cue(B, 9, 'no assumptions'), 0.6) * a, size=26, color=GREEN, ha='center')


def number_box(ax, t, B):
    """The empty place the step's number will fill. It is handed to the next section at (8, 4.5), two units wide."""
    b = at(t, cue(B, 10, 'a number') - 0.1, 0.8)
    if b <= 0:
        return
    go = at(t, cue(B, 10, 'Follow') + 0.1, 1.5)
    x, w = lerp(lerp(8.4, 11.7, b), 8.0, go), lerp(1.5, 2.0, go) * (0.5 + 0.5 * b)
    pulse = 0.5 + 0.5 * math.cos(3.2 * (t - cue(B, 10, 'a number')))
    if go < 1:
        ax.plot([8.1, x - w / 2], [4.5, 4.5], color=YELLOW, lw=2.4, ls=(0, (2, 3)), alpha=b * (1 - go) ** 2, zorder=3)
    ax.add_patch(mp.FancyBboxPatch((x - w / 2, 4.5 - w / 2), w, w, boxstyle='round,pad=0,rounding_size=0.2', fc='#1b2030', ec=YELLOW, lw=2.2 + 2.2 * pulse,
                                   alpha=b, zorder=8))
    ax.text(x, 4.5, '?', fontsize=lerp(46, 62, go) * (0.5 + 0.5 * b), color=YELLOW, alpha=b * (0.6 + 0.4 * pulse), ha='center', va='center', zorder=8.1)


# -------------------------------------------------------------------------------------------------------------- the plane

WH = GRID[~in_gold(GRID)]                                                # the old points that are not kept
NEW = ROT * GRID[~in_gold(GRID.conjugate())]                             # the new points that are not shared
_g = np.concatenate([GOLD_PTS, ROT * GOLD_PTS])
HOME = GOLD_PTS[np.argmin(np.abs(NEW[:, None] - GOLD_PTS[None, :]), axis=1)]     # the gold point each new one comes out of
PCELL = PI_.conjugate() * np.array([0, 1, 1 + 1j, 1j, 0])
WALK = (ROT, ROT * 1j, ROT * (1 - 1j))


def turned(t, B):
    """How far the new grid has turned: 0 on the old grid, 1 with its purple points on the gold ones."""
    c0 = cue(B, 0, 'Start')
    if t < B.s(1):
        return keyed(t, [(0.5, 1.0), (1.9, 0.0), (2.0, 0.0), (c0 - 0.5, 1.0), (c0 + 0.1, 1.0), (c0 + 1.5, 0.0)])
    return keyed(t, [(cue(B, 4, 'turn it until') - 0.1, 0.0), (cue(B, 4, 'the gold ones') + 0.4, 1.0), (cue(B, 4, 'Both copies') + 0.2, 1.0),
                     (cue(B, 4, 'so a pure') - 0.1, 0.25), (B.e(4) - 0.35, 1.0)])


def opening_seesaw(ax, t, B):
    """The balance the last part ended on: it trembles as the question is asked, and leaves."""
    c0 = cue(B, 0, 'Start')
    q = 1 - at(t, c0 - 0.1, 0.8)
    if q <= 0:
        return
    bx, by, L = 12.2, 4.5, 2.1
    th = 0.16 * (1 - turned(t, B))
    ax.add_patch(mp.Polygon([(bx - 0.35, by - 0.75), (bx + 0.35, by - 0.75), (bx, by)], closed=True, color=GREY, alpha=q))
    ax.plot([bx - L * math.cos(th), bx + L * math.cos(th)], [by - L * math.sin(th), by + L * math.sin(th)], color=WHITE, lw=4, alpha=q, solid_capstyle='round')
    for sg, c, lab, v in ((-1, GOLD, 'sparser', 1.0), (1, BLUE, 'denser', turned(t, B))):
        x, y = bx + sg * 1.6 * math.cos(th), by + sg * 1.6 * math.sin(th)
        ax.add_patch(mp.Rectangle((x - 0.32, y + 0.03), 0.64, 1.35 * v, color=c, alpha=0.9 * q, lw=0))
        ax.text(x, y - 0.35, lab, color=c, fontsize=23, ha='center', va='top', alpha=q)
    txt(ax, bx, 7.2, 'at one prime', q, size=28, color=WHITE, ha='center', slide=0)


def plane(fig, ov, t, B):
    s = B.s
    c = lambda i, f: cue(B, i, f)
    c0, keep = c(0, 'Start'), c(2, 'So keeping')
    down, up = c(5, 'down to gold') - 0.35, c(5, 'then up into') - 0.1
    h5 = 9.0
    cx, cy, h = keyed(t, [(c0, (4.03, 0, 12.96)), (c0 + 2.2, (0, 0, 7.5)), (c(1, 'turns'), (0, 0, 7.5)), (c(1, 'some of its'), (0, 0, 9)), (s(2) - 0.1, (0, 0, 9)),
                          (s(2) + 1.5, (0.5, 1.5, 4.6)), (keep, (0.5, 1.5, 4.6)), (keep + 2.0, (0, 0, 9)), (s(3) + 1.0, (0, 0, 9)), (B.e(3), (0.5, 0.4, 7.4)),
                          (s(4) + 0.8, (0.5, 0.4, 7.4)), (c(4, 'the gold ones'), (0.4, 0.4, 8.2)), (s(5) - 0.2, (0.4, 0.4, 8.2)), (s(5) + 1.8, (3.45, 1.5, h5)),
                          (s(6) - 0.2, (3.45, 1.5, h5)), (s(6) + 2.8, (1.5, 2.0, 7.0)), (s(7) - 0.2, (1.5, 2.0, 7.0)), (s(7) + 1.2, (0, 0, 7.2))])
    zoom = 9 / h
    act = 1 - at(t, s(8) - 0.3, 0.6)                                     # the plane leaves when the dimensions grow
    ax = cam(fig, cx, cy, h)
    # the part of the plane that is lit: all of it, or a round patch
    wx, wy, wr = keyed(t, [(c0 + 0.1, (0, 0, 5.0)), (c0 + 2.6, (0, 0, 14)), (s(5) - 0.2, (0.5, 1.5, 9)), (s(5) + 1.6, (0.5, 1.5, 4.0)), (s(6) - 0.2, (0.5, 1.5, 4.0)),
                           (s(6) + 1.4, (0.5, 1.5, 11))])
    lit = lambda z: np.clip((wr - np.abs(np.asarray(z) - complex(wx, wy))) / 0.45, 0, 1)
    seen = lambda z: z[(np.abs(z.real - cx) < h * 0.95) & (np.abs(z.imag - cy) < h * 0.56)]
    grid_on = at(t, c0 + 0.2, 1.2)
    TURN = turned(t, B)
    rot = cmath.exp(1j * ANG * TURN)
    wide = min(1.0, max(0.0, (wr - 5.5) / 3))

    # ---- the old grid
    drain = at(t, keep + 0.1, 1.3) * (1 - at(t, s(3) + 0.1, 0.9)) + at(t, down, 1.0) * (1 - at(t, s(6) + 0.1, 0.9))
    quiet = 1 - 0.35 * at(t, s(4) + 0.6, 0.8) * (1 - at(t, s(7), 0.8)) - 0.25 * at(t, c(6, 'repeat'), 0.6) * (1 - at(t, s(7), 0.8))
    netlines(ax, 1, GREY, 0.38 * grid_on * act * wide * (1 - drain) * (1 - 0.6 * at(t, c(1, 'turns'), 1)), lw=1.0)
    size = lerp(5.0 / (9 / 12.96) * 0.72, 8, grid_on) * zoom
    w = seen(WH)                                                         # a wave of light runs out over the grid as it opens
    pw = np.exp(-((np.abs(w) - 11 * (t - c0 - 0.8) / 2.6) / 0.8) ** 2) if c0 < t < s(1) + 1 else 0 * np.abs(w)
    pts(ax, w, mix(GREY, WHITE, grid_on), 0.95 * quiet * act * lit(w) * (1 - drain), size * (1 - 0.4 * drain) * (1 + 0.5 * pw), 4)

    kept = seen(GOLD_PTS)
    pts(ax, kept, WHITE, 0.95 * act * at(t, c0 + 0.1, 0.9) * lit(kept) * (t < c(1, 'the gold ones') - 0.1), 8 * zoom, 4)

    # ---- one unit square, then the multiplication
    unit = np.array([0, 1, 1 + 1j, 1j, 0])
    ts = c(0, 'the square grid') + 0.1
    u0, u1 = c(1, 'the whole grid') + 0.1, c(1, 'the gold ones') - 0.1
    u = ease((t - u0) / (u1 - u0))
    wz = cmath.exp(u * cmath.log(PI_))
    first = B.on(1) and t < s(2) + 1
    if t < s(3):
        poly(ax, wz * unit, mix(WHITE, GOLD, at(t, u0 - 0.6, 0.6)), at(t, ts, 0.6) if t < u1 else 0, fill=0.2, lw=3)
    if first:                                                            # the points are numbers: one, i, two plus i
        off = 1 - at(t, u0 - 0.1, 0.5)
        for k, (z, lab, dx, dy) in enumerate(((1, '1', 0.0, -0.36), (1j, r'$i$', -0.28, 0.05), (2 + 1j, r'$2+i$', 0.62, 0.20))):
            f = at(t, c(1, 'numbers') - 0.1 + 0.35 * k, 0.4)
            glowdot(ax, complex(z).real, complex(z).imag, GOLD if k == 2 else WHITE, f * (off if k < 2 else 1 - at(t, s(2), 0.6)), ms=11 * zoom)
            ax.text(complex(z).real + dx, complex(z).imag + dy, lab, fontsize=30, color=GOLD if k == 2 else WHITE, alpha=f * off, ha='center', va='center', zorder=7)
        one = c(1, 'by one point')
        pa = at(t, one, 0.6) * (1 - at(t, s(2), 0.6))
        arrow(ax, 0, 0, 2, 1, a=pa * 0.45, color=GOLD, lw=3, head=18)
        z = wz * 1
        arrow(ax, 0, 0, z.real, z.imag, a=at(t, one - 0.5, 0.5) * (1 - at(t, s(2), 0.6)), color=mix(WHITE, GOLD, at(t, u0 - 0.6, 0.6)), lw=4, head=20, zorder=5.2)
    if 0 < u < 1 or (at(t, u0 - 0.6, 0.6) > 0 and u == 0):
        a = at(t, u0 - 0.6, 0.6)
        netlines(ax, wz, GOLD, 0.5 * a, lw=1.4)
        pts(ax, seen(wz * GRID), GOLD, a, 9 * zoom, 4.5)

    # ---- the gold points
    ga = max(1 - at(t, c0 + 0.1, 0.9), float(t >= u1)) * act * (1 - 0.92 * at(t, s(7), 0.8))
    if ga > 0:
        g = seen(GOLD_PTS)
        netlines(ax, PI_, GOLD, 0.32 * ga * (t >= u1) * wide * (1 - at(t, s(4), 0.8)), lw=1.3)
        pts(ax, g, GOLD, ga * lit(g), lerp(10 * 1.44 * 0.8, 13, grid_on) * zoom, 4.6, halo=1.0)
        ping(ax, g, t, u1 + 0.05, 13 * zoom)
        for k in range(3):
            ping(ax, g, t, keep + 0.7 + 0.8 * k, 13 * zoom, d=1.1, col=GOLD)
        ping(ax, g, t, c(4, 'the gold ones') + 0.35, 13 * zoom, d=1.1)
        ping(ax, g, t, B.e(4) - 0.4, 13 * zoom, d=1.0)
        ping(ax, g[lit(g) > 0.5], t, c(5, 'belong') + 0.1, 13 * zoom, d=1.0)
        ping(ax, g[lit(g) > 0.5], t, c(5, 'no others') + 0.1, 13 * zoom, d=1.0)
    cell_a = float(t >= u1) * (1 - at(t, keep + 0.9, 0.8)) + 0.8 * at(t, c(3, 'just as') - 0.1, 0.6) * (1 - at(t, s(5) + 0.6, 0.8)) \
        + at(t, down - 0.6, 0.8) * (1 - at(t, s(6), 0.6)) * (t > s(5) + 1.4)
    poly(ax, CELL, GOLD, act * cell_a, fill=0.16)

    # ---- five points to a gold square
    if B.on(2) and t < keep + 1.6:
        t5 = c(2, 'five points') - 0.1
        for k, z in enumerate([0, 1j, 2j, 1 + 1j, 1 + 2j]):
            z = complex(z)
            f = at(t, t5 + 0.33 * k, 0.35)
            left = 1 - at(t, keep + 0.15 * k, 0.6)
            if k:
                pts(ax, z, YELLOW, f * left, 11 * zoom * (0.6 + 0.4 * left), 5, halo=1.0)
            ax.text(z.real + 0.13, z.imag + 0.17, str(k + 1), fontsize=34, color=YELLOW, alpha=f * left, zorder=6, fontweight='bold')
    txt(ov, 8, 1.25, 'one in five', at(t, c(2, 'a factor'), 0.5) * (1 - at(t, s(3) + 0.1, 0.6)), size=36, color=GOLD, ha='center', bbox=dict(fc=BG, ec='none', alpha=0.92, pad=8) if s(2) < t < s(3) + 0.7 else None)

    # ---- the mirror copy, flipped over the horizontal line
    PUR = mix(PURPLE, WHITE, 0.18)
    if B.on(3) and not B.on(4):
        q0 = ease((t - c(3, 'mirror image') + 0.1) / 1.0)                 # the point first, then the whole copy
        q1 = ease((t - c(3, 'you get')) / 1.9)
        m0 = at(t, s(3) + 0.1, 0.6)
        ax.axhline(0, color=PURPLE, lw=2.0, ls=(0, (5, 5)), alpha=0.8 * m0)
        sq = math.cos(math.pi * q1)
        a3 = at(t, c(3, 'you get') - 0.3, 0.4)
        flip = lambda z: complex(z.real, z.imag * sq)
        netlines(ax, PI_, PURPLE, 0.45 * a3, lw=1.3, tr=flip)
        g = seen(GOLD_PTS)
        pts(ax, g.real + 1j * g.imag * sq, PUR, a3, 12 * zoom, 4.7, halo=1.0)
        wag = 0.10 * math.sin(2 * math.pi * (t - c(3, 'leaning')) / 1.1) * at(t, c(3, 'leaning'), 0.3) * (1 - at(t, B.e(3) - 0.7, 0.5))
        z1, z2 = PI_ * cmath.exp(1j * wag), complex(2, math.cos(math.pi * q0)) * cmath.exp(-1j * wag)
        arrow(ax, 0, 0, z2.real, z2.imag, a=m0 * (q0 > 0), color=PUR, lw=3.6, head=20, zorder=5.1)
        arrow(ax, 0, 0, z1.real, z1.imag, a=m0, color=GOLD, lw=3.6, head=20, zorder=5.2)
        poly(ax, PCELL, PUR, 0.8 * at(t, c(3, 'just as') + 0.2, 0.6), fill=0.2)

    # ---- the new grid: lifted off the old one, turned, set down
    blue = at(t, c(4, 'pick up') - 0.1, 0.7) * (1 - at(t, c(5, "That's one") - 0.1, 0.6)) if s(4) < t < up else 0.0
    if s(4) <= t < s(5) + 1.2:
        out = 1 - at(t, s(5), 1.0)
        rise = 0.16 * at(t, c(4, 'pick up') - 0.1, 0.8) * (1 - at(t, c(4, 'the gold ones') - 0.2, 0.6))
        put = lambda z: rot * z + 1j * rise
        netlines(ax, rot, BLUE, 0.45 * blue * wide, lw=1.2, tr=lambda z: z + 1j * rise)
        pts(ax, seen(put(GRID)), BLUE, blue * lit(seen(put(GRID))), 8 * zoom, 5)
        mk = seen(put(MIRROR_PTS))
        pts(ax, mk, PUR, out * (1 - 0.0 * TURN), 11.5 * zoom, 5.1, halo=1.0)
        poly(ax, put(PCELL), PUR, 0.9 * out, fill=0.2, zorder=5.05)
        z = put(PI_.conjugate())
        o = 1j * rise
        arrow(ax, 0, 0, 2, 1, a=out, color=GOLD, lw=3.6, head=20, zorder=5.2)
        arrow(ax, o.real, o.imag, z.real, z.imag, a=out, color=PUR, lw=3.6, head=20, zorder=5.3)
        th = np.linspace(-ANG / 2, -ANG / 2 + ANG * TURN, 40)
        if TURN > 0.02:
            ax.plot(5 ** 0.5 * np.cos(th), 5 ** 0.5 * np.sin(th), color=YELLOW, lw=4, alpha=out, zorder=5.15, solid_capstyle='round')
    elif s(5) <= t < up:
        z = seen(rot * GRID)
        pts(ax, z, BLUE, blue * lit(z), 8 * zoom, 5)
    elif up <= t < s(7) + 0.9:                                            # up: the new points come out of the gold ones
        f = ease((t - up) / 1.7)
        b = at(t, up, 0.4) * (1 - at(t, s(7), 0.8))
        z = HOME + (NEW - HOME) * f
        k = (np.abs(z.real - cx) < h * 0.95) & (np.abs(z.imag - cy) < h * 0.56)
        netlines(ax, ROT, BLUE, 0.40 * b * wide, lw=1.2)
        pts(ax, z[k], BLUE, b * lit(NEW[k]), 8.5 * zoom, 4.55)
    if t < c0 + 2.0:                                                      # the opening: the object as the last part left it
        z = rot * GRID
        pts(ax, z, BLUE, lit(z) * (1 - at(t, c0 + 0.8, 1.0)), 5.6 * zoom * 1.2, 4.4)

    # ---- five equal hops along any new point end on gold
    if B.on(6) and t < s(7) + 0.8:
        fade = 1 - at(t, s(7), 0.7)
        t1 = c(6, 'repeat') + 0.05
        dt = (c(6, 'standing on') + 0.5 - t1) / 5
        pts(ax, 0j, GOLD, fade, 17 * zoom, 6.3)
        for j, z in enumerate(WALK):
            tj = c(6, 'any new') + 0.28 * j
            f = at(t, tj, 0.4) * fade
            pts(ax, z, BLUE, f, 13 * zoom * (1 + 0.5 * math.exp(-((t - tj - 0.25) / 0.2) ** 2)), 6.2, halo=1.0)
            for k in range(5):
                v1 = min(1.0, max(0.0, (t - t1 - dt * k) / (0.92 * dt)))
                if v1 <= 0:
                    continue
                p, q = z * k, z * (k + 1)
                v = np.linspace(0, ease(v1), 30)
                n = 1j * z / abs(z) * (-1 if j == 2 else 1)
                w = p + (q - p) * v + 0.34 * n * np.sin(math.pi * v)
                glow(ax, w.real, w.imag, BLUE if k < 4 else GOLD, (1.0 if j == 0 else 0.6) * fade, lw=3.6, zorder=6)
                if v1 >= 1:
                    pts(ax, q, WHITE if k < 4 else GOLD, fade, (10 if k < 4 else 17) * zoom, 6.3)
                    if j == 0:
                        ax.text(q.real + (0.2 if k < 4 else 0.3), q.imag - (0.24 if k < 4 else 0.32), str(k + 1), fontsize=28, color=WHITE if k < 4 else GOLD, alpha=fade, zorder=6.4, fontweight='bold')
                else:
                    glowdot(ax, w[-1].real, w[-1].imag, WHITE, fade, ms=9 * zoom, zorder=6.4)
            ping(ax, 5 * z, t, t1 + 5 * dt, 17 * zoom, d=1.0, col=GOLD)
            ping(ax, 5 * z, t, t1 + 5 * dt + 0.5, 17 * zoom, d=1.0, col=GOLD)

    # ---- the circle of the prime: it opens to five and catches points; at three it slips between them
    if B.on(7) and t < s(8) + 0.5:
        five, three = c(7, 'is five') + 0.2, c(7, 'For three') + 0.1
        R = math.sqrt(keyed(t, [(c(7, 'We needed') - 0.4, 0.0), (five, 5.0), (three, 5.0), (three + 1.1, 3.0)]))
        f3 = at(t, three + 0.2, 0.9)
        col = mix(YELLOW, RED, f3)
        th = np.linspace(0, 2 * math.pi, 300)
        near = GRID[np.abs(GRID) < 2.9]
        pts(ax, near, WHITE, act * at(t, s(7), 0.8), 9 * zoom, 4.2)
        if R > 0.02:
            glow(ax, R * np.cos(th), R * np.sin(th), col, act, lw=3.6, zorder=4.8)
            touch = np.exp(-((np.abs(near) - R) / 0.07) ** 2)
            if t < five:                                                  # passing the nearer points on the way out
                pts(ax, near, YELLOW, act * touch, 13 * zoom, 5, halo=1.0)
        on5 = np.abs(np.abs(near) ** 2 - 5) < 1e-9
        a5 = act * at(t, five - 0.1, 0.3) * (1 - 0.75 * f3)
        pts(ax, near[on5], YELLOW, a5, 13 * zoom, 5, halo=1.0)
        ping(ax, near[on5], t, five, 13 * zoom, d=1.0, col=YELLOW)
        ax.plot(5 ** 0.5 * np.cos(th), 5 ** 0.5 * np.sin(th), color=YELLOW, lw=2, alpha=0.30 * act * f3, zorder=4.7)
        hand = 2 * math.pi * (t - five) / 3.0                             # a hand goes round, looking for a point
        ha = act * at(t, five + 0.1, 0.4)
        if ha > 0:
            tip = R * cmath.exp(1j * hand)
            ax.plot([0, tip.real], [0, tip.imag], color=col, lw=3, alpha=ha, zorder=4.9, solid_capstyle='round')
            glowdot(ax, tip.real, tip.imag, col, ha, ms=9 * zoom, zorder=5.2)
        ra = act * at(t, c(7, 'distance') - 0.2, 0.5)
        if ra > 0:
            ov.text(11.95, 7.6, f'distance² = {R * R:.0f}' if abs(R * R - round(R * R)) < 0.02 else f'distance² = {R * R:.1f}', fontsize=34, color=col, alpha=ra, va='center',
                    bbox=dict(fc=BG, ec='none', alpha=0.85 * ra, pad=6))


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ov = cam(fig, zorder=3)
    if t < B.s(8) + 0.5:
        plane(fig, ov, t, B)
    heading(ov, 'A lattice changed at one prime', B.a(0, 0.8) * (1 - at(t, cue(B, 0, 'Start') + 0.2, 0.8)))
    if t < B.s(1):
        opening_seesaw(ov, t, B)
    if B.on(5) and t < B.s(6) + 0.8:
        d, u = cue(B, 5, 'down to gold') + 0.4, cue(B, 5, 'then up') + 1.5
        lev = t - cue(B, 5, 'The seesaw')
        small_seesaw(ov, 12.1, 4.6, at(t, cue(B, 5, "That's one"), 0.7) * (1 - at(t, B.s(6), 0.6)), at(t, d - 0.1, 0.7), at(t, u, 0.7),
                     wob=0.05 * math.sin(5 * lev) * math.exp(-1.1 * lev) if lev > 0 else 0.0)
    if t >= B.s(8) - 0.3 and t < B.s(9) + 1.0:
        dims_scene(ov, t, B)
    if t >= B.s(9) - 0.1:
        places_scene(ov, t, B)
    if B.on(10):
        number_box(ov, t, B)
