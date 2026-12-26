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
  as: five equal hops along any new point end on gold, since the new grid over gold has five classes (up_eq)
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
Changed from the last cut: "turned by exactly the right angle" now has its reason (mirror copy lands on gold); the claim that the step
exists at primes in general is corrected (the square grid: only sums of two squares; D4: not at two; E8: every prime).
"""
import cmath
import itertools
from kit import *

TITLE = 'A lattice changed at one prime'
BEATS = [
    "So what can change at a single prime, and still balance? Start with the simplest lattice there is: the square grid.",
    "Its points are numbers you can multiply. Multiply the whole grid by one of its own points, and it turns, stretches, and lands back on itself. Those are the gold points.",
    "Look inside one gold square. It holds five points of the old grid. So going down to gold costs exactly a factor of five.",
    "Now multiply by the mirror image of that point instead. You get a mirror-image copy, just as sparse, leaning the other way.",
    ("Here's the move. Pick up the whole grid, and turn it until its purple points land on the gold ones. The two copies were the same size, so nothing gets stretched. It's a pure turn.", 1.0),
    "The new grid meets the old one on the gold points, and nowhere else. Down by five, then back up by five. The seesaw is level.",
    "And only the prime five can tell. Take any new point, repeat that same step five times, and you're standing on gold.",
    "Not every prime can do this. We needed a grid point whose distance, squared, is five. For three, the circle slips between the points, so there's no such turn.",
    "With more room, the exceptions go away. In four dimensions, the tightest lattice takes the same step at every prime except two. In eight, its big sister takes it at every prime.",
    ("Over function fields this object is called a shtuka, and it drives the Langlands program. Over the ordinary numbers there's no agreed definition. This is the project's candidate, and for these three lattices it needs no assumptions.", 0.0,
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


def dots(ax, z, col, a, ms, zoom, z_=4, ring=False, mew=2.0):
    if a <= 0:
        return
    z = np.atleast_1d(z)
    if ring:
        ax.plot(z.real, z.imag, 'o', ms=ms * zoom, mfc='none', mec=col, mew=mew * zoom ** 0.5, alpha=min(1, a), zorder=z_)
    else:
        ax.plot(z.real, z.imag, 'o', ms=ms * zoom, color=col, mec='none', alpha=min(1, a), zorder=z_)


def halo(ax, z, col, a, ms, zoom, z_=3.9):
    for k in (3, 2, 1):
        dots(ax, z, col, 0.10 * a, ms * (1 + 0.55 * k), zoom, z_)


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
    ax.text(x, y - 0.01, label, fontsize=22, color=BG, ha='center', va='center', alpha=a, zorder=8.2, fontweight='bold')


def small_seesaw(ax, cx, cy, a, left, right):
    """The seesaw of the balance section, two trays: what was lost on the way down, what was gained on the way up."""
    if a <= 0:
        return
    s = math.log(5) * (right - left)
    th = 0.2 * math.tanh(0.6 * s)
    H = 1.55
    (xl, yl), (xr, yr) = (cx - H * math.cos(th), cy + H * math.sin(th)), (cx + H * math.cos(th), cy - H * math.sin(th))
    ax.add_patch(mp.FancyBboxPatch((cx - 2.75, cy - 1.0), 5.5, 3.1, boxstyle='round,pad=0,rounding_size=0.2', fc=BG, ec='none', alpha=0.86 * a, zorder=6))
    ax.add_patch(mp.Polygon([(cx - 0.3, cy - 0.55), (cx + 0.3, cy - 0.55), (cx, cy)], closed=True, color=GREY, alpha=a, lw=0, zorder=7))
    ax.plot([xl, xr], [yl, yr], color=WHITE, lw=4, alpha=a, zorder=7.1, solid_capstyle='round')
    for x, y, f, col, lab in ((xl, yl, left, GOLD, 'down'), (xr, yr, right, BLUE, 'up')):
        ax.plot([x - 0.9, x + 0.9], [y + 0.3, y + 0.3], color=WHITE, lw=4, alpha=a, zorder=7.1, solid_capstyle='round')
        ax.plot([x, x], [y, y + 0.3], color=WHITE, lw=3, alpha=a, zorder=7.1)
        bead(ax, x, y + 0.3 + 0.46 + 1.2 * (1 - f), 0.44, col, a * f, '5')
        txt(ax, x, y - 0.4, lab, a, size=21, color=col, ha='center', slide=0, zorder=7.5)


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


DIMS = [('Z2', 2, 'the square grid', lambda p: p % 4 == 1), ('D4', 4, r'$D_4$, four dimensions', lambda p: p != 2), ('E8', 8, r'$E_8$, eight dimensions', lambda p: True)]
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]


def dims_scene(ax, t, B, a):
    if a <= 0:
        return
    txt(ax, 2.9, 1.15, '2: a quarter turn, nothing moves', B.q(8, 1.5, 0.8) * a, size=20, color=RED, ha='center')
    for k, (kind, n, lab, ok) in enumerate(DIMS):
        f = (B.q(8, 0.0, 0.8), B.q(8, 2.4, 0.8), B.q(8, 7.2, 0.8))[k] * a
        if f <= 0:
            continue
        cx, cy, R = (2.9, 8.0, 13.1)[k], 5.8, 1.9
        P, E = coxeter_plane(kind)
        c, s = math.cos(0.10 * t), math.sin(0.10 * t)
        Q = P @ np.array([[c, s], [-s, c]]) * R * (0.7 + 0.3 * f) + np.array([cx, cy])
        ax.add_collection(LineCollection(Q[E], colors=mix(BLUE, WHITE, 0.2), linewidths=(2.4, 1.1, 0.35)[k], alpha=(0.7, 0.45, 0.16)[k] * f, zorder=3))
        ax.plot(Q[:, 0], Q[:, 1], 'o', ms=(13, 8, 4)[k], color=GOLD, alpha=f, mec='none', zorder=4)
        txt(ax, cx, 3.4, lab, f, size=24, ha='center')
        for j, p in enumerate(PRIMES):
            g = ease((t - B.s(8) - (0.5, 3.3, 8.0)[k] - 0.13 * j) / 0.4) * a
            if g <= 0:
                continue
            x, y = cx + 0.86 * (j % 5 - 2), 2.65 - 0.75 * (j // 5)
            col = GREEN if ok(p) else RED
            ax.add_patch(mp.Circle((x, y), 0.33, fc=col if ok(p) else BG, ec=col, lw=1.8, alpha=g * (0.95 if ok(p) else 0.75), zorder=4))
            ax.text(x, y - 0.01, str(p), fontsize=18, color=BG if ok(p) else RED, ha='center', va='center', alpha=g, zorder=5, fontweight='bold')


PLACES = ['2', '3', '5', '7', '11', '∞']


def places_scene(fig, ax, t, B, a):
    """Schematic: one window over each place; the grid is the same in all of them, except over five, where it has been turned."""
    if a <= 0:
        return
    xs = np.linspace(1.6, 14.4, 6)
    u = np.linspace(0.5, 15.5, 200)
    yb = 2.35 + 0.16 * np.sin(0.75 * u)
    f0 = ease((t - B.s(9)) / 1.5)
    gx, gy = partial(u, yb, f0)
    glow(ax, gx, gy, GREY, 0.9 * a, lw=2.6)
    for k, (x, lab) in enumerate(zip(xs, PLACES)):
        f = ease((t - B.s(9) - 0.4 - 0.18 * k) / 0.7) * a
        if f <= 0:
            continue
        y0 = 2.35 + 0.16 * math.sin(0.75 * x)
        five = lab == '5'
        r, yc = 1.17, 4.75
        glowdot(ax, x, y0, YELLOW if five else GREY, f, ms=12)
        txt(ax, x, y0 - 0.6, lab, f, size=26, color=YELLOW if five else WHITE, ha='center')
        for sx in (-1, 1):
            ax.plot([x + 0.05 * sx, x + 0.62 * r * sx], [y0 + 0.12, yc - 0.79 * r], color=YELLOW if five else DIM, lw=1.2, alpha=0.6 * f)
        c = mp.Circle((x, yc), r, fc='#141926', ec=YELLOW if five else GREY, lw=2.6 if five else 1.6, alpha=f, zorder=4)
        ax.add_patch(c)
        zz = GRID[(np.abs(GRID.real) <= 5) & (np.abs(GRID.imag) <= 5)]
        sc = 0.42
        th = ANG * ease((t - B.s(9) - 2.4) / 1.6) if five else 0.0
        layers = [(zz * cmath.exp(1j * th), BLUE if five and th > 0 else GREY, 5)]
        if five:
            layers = [(zz, GREY, 4)] + layers + [(GOLD_PTS, GOLD, 8)]
        for z, col, ms in layers:
            ln, = ax.plot(x + sc * z.real, yc + sc * z.imag, 'o', ms=ms, color=col, alpha=f, mec='none', zorder=5)
            ln.set_clip_path(c)


def draw(fig, t, B):
    # ---- where the camera looks, in the units of the grid
    K = [(B.s(0), (0, 0, 7.5)), (B.s(1) + 1, (0, 0, 7.5)), (B.s(1) + 4.0, (0, 0, 7.5)), (B.s(1) + 7.0, (0, 0, 9)), (B.s(2), (0, 0, 9)), (B.s(2) + 1.6, (0.5, 1.5, 4.6)), (B.s(3) - 0.2, (0.5, 1.5, 4.6)),
         (B.s(3) + 1.3, (0, 0, 9)), (B.s(4), (0, 0, 9)), (B.s(4) + 1.2, (0, 0, 8.2)), (B.s(5) + 0.6, (0, 0, 8.2)), (B.s(5) + 2.6, (1.6, 1.5, 4.9)), (B.s(6), (1.6, 1.5, 4.9)),
         (B.s(6) + 1.0, (1.5, 2.0, 5.8)), (B.s(7), (1.5, 2.0, 5.8)), (B.s(7) + 1.2, (0, 0, 7.2))]
    cx, cy, h = keyed(t, K)
    zoom = 9 / h
    act = 1 - B.q(8, -0.4, 0.7)                                          # the plane leaves when the dimensions grow
    if act > 0:
        ax = cam(fig, cx, cy, h)
        a0 = B.a(0, 1.2) * act
        near = GRID[(np.abs(GRID.real - cx) < h * 0.95) & (np.abs(GRID.imag - cy) < h * 0.56)]
        netlines(ax, 1, GREY, 0.38 * a0 * (1 - 0.7 * B.q(1, 3.5, 1)), lw=1.0)
        unit = np.array([0, 1, 1 + 1j, 1j, 0])
        poly(ax, unit, WHITE, B.q(0, 4.2, 0.9) * (1 - B.q(1, 3.6, 0.8)) * act, fill=0.18, lw=2.6)
        glowdot(ax, 0, 0, WHITE, B.q(0, 4.2, 0.9) * (1 - B.q(2, 0, 0.8)), ms=10 * zoom)
        grow = np.clip((t - B.s(0) - 0.04 * 5 * np.abs(near)) / 0.6, 0, 1)
        if grow.min() < 1:
            for z, g in zip(near, grow):
                dots(ax, z, WHITE, 0.95 * ease(float(g)) * act, 8 + 9 * (1 - ease(float(g))), zoom, 4)
        else:
            dots(ax, near, WHITE, (0.95 - 0.25 * B.q(5, 0, 1)) * act, 8, zoom, 4)

        # multiply by a point: the copy turns and stretches onto the grid
        if B.on(1) and t < B.s(8):
            u = B.q(1, 4.6, 3.4)
            w = cmath.exp(u * cmath.log(PI_))
            pt = B.q(1, 1.6, 0.8) * (1 - B.q(2, 0, 0.6))
            glowdot(ax, 2, 1, GOLD, pt, ms=11 * zoom)
            if pt > 0:
                arrow(ax, 0, 0, 2, 1, a=pt, color=GOLD, lw=3, head=18)
            if 0 < u < 1 or (B.q(1, 3.6, 0.8) > 0 and u == 0):
                a = B.q(1, 3.6, 0.8) * act
                netlines(ax, w, GOLD, 0.5 * a, lw=1.4)
                dots(ax, w * GRID, GOLD, a, 9, zoom, 4.5)
                poly(ax, w * np.array([0, 1, 1 + 1j, 1j, 0]), GOLD, a, fill=0.25)
            elif u >= 1:
                fade = act * (1 - 0.9 * B.q(7, 0, 0.8))
                netlines(ax, PI_, GOLD, 0.30 * fade * (1 - B.q(4, 0, 0.8)), lw=1.3)
                halo(ax, GOLD_PTS, GOLD, fade, 13, zoom)
                dots(ax, GOLD_PTS, GOLD, fade, 13, zoom, 4.6)
                poly(ax, CELL, GOLD, act * (1 - B.q(3, 0, 0.8) + B.q(5, 0.4, 1.0) * (1 - B.q(6, 0, 0.6))), fill=0.16)

        # count the five points of a gold square
        if B.on(2) and not B.on(3):
            pts = [0, 1j, 2j, 1 + 1j, 1 + 2j]
            for k, z in enumerate(pts):
                f = B.q(2, 2.2 + 0.42 * k, 0.4)
                if f > 0:
                    z = complex(z)
                    halo(ax, np.array([z]), YELLOW, f, 13, zoom)
                    dots(ax, np.array([z]), YELLOW, f, 11, zoom, 5)
                    ax.text(z.real + 0.13, z.imag + 0.16, str(k + 1), fontsize=30, color=YELLOW, alpha=f, zorder=6, fontweight='bold')

        # the mirror copy, flipped over the horizontal line; then the turn that lays it on the gold one
        if B.on(3) and t < B.s(7) + 0.8:
            q = B.q(3, 1.4, 2.0)
            sq = math.cos(math.pi * q)
            flip = lambda z: complex(z.real, z.imag * sq)
            a3 = B.q(3, 0.8, 0.6) * act
            turned = ease((t - B.s(4) - 3.4) / 4.6) if B.on(4) else 0.0
            rot = cmath.exp(1j * ANG * turned)
            if not B.on(4):
                ax.axhline(0, color=PURPLE, lw=1.6, ls=(0, (5, 5)), alpha=0.7 * a3)
                m = GOLD_PTS.real + 1j * GOLD_PTS.imag * sq
                netlines(ax, PI_, PURPLE, 0.35 * a3, lw=1.3, tr=flip)
                halo(ax, m, PURPLE, a3, 12, zoom)
                dots(ax, m, mix(PURPLE, WHITE, 0.15), a3, 12, zoom, 4.55 if q < 1 else 4.7)
                arrow(ax, 0, 0, 2, sq, a=a3 * (0.2 + 0.8 * q), color=mix(PURPLE, WHITE, 0.2), lw=3, head=18)
                arrow(ax, 0, 0, 2, 1, a=a3, color=GOLD, lw=3, head=18)
            else:
                out = 1 - B.q(7, 0, 0.8)
                lift = B.q(4, 0.8, 1.0)
                new = rot * GRID
                netlines(ax, rot, BLUE, 0.42 * lift * out * (1 - 0.5 * B.q(5, 0, 1)), lw=1.2)
                dots(ax, new, BLUE, lift * out, 8, zoom, 5)
                mk = rot * MIRROR_PTS
                pa = out * (1 - B.q(5, 0, 1.0))
                halo(ax, mk, PURPLE, pa, 12, zoom, 5.05)
                dots(ax, mk, mix(PURPLE, WHITE, 0.15), pa, 12, zoom, 5.1)
                ta = B.q(4, 1.2, 0.8) * (1 - B.q(5, 0, 0.8))
                if ta > 0:
                    z = rot * PI_.conjugate()
                    arrow(ax, 0, 0, 2, 1, a=ta, color=GOLD, lw=3, head=18, zorder=5.2)
                    arrow(ax, 0, 0, z.real, z.imag, a=ta, color=mix(PURPLE, WHITE, 0.3), lw=3, head=18, zorder=5.3)
                    th = np.linspace(-ANG / 2, -ANG / 2 + ANG * turned, 40)
                    ax.plot(5 ** 0.5 * np.cos(th), 5 ** 0.5 * np.sin(th), color=YELLOW, lw=3, alpha=ta, zorder=5.15)
                # landed: the shared points ring out, first where the purple meets the gold, then in gold
                land = (t - B.s(4) - 8.0) / 1.1
                if 0 < land < 1:
                    dots(ax, GOLD_PTS, WHITE, 1 - land, 13 + 18 * land, zoom, 5.5, ring=True, mew=2.2)
                ring = B.q(5, 0.0, 0.6) * out
                if ring > 0:
                    dots(ax, GOLD_PTS, GOLD, ring, 13, zoom, 5.4)
                    pul = (t - B.s(5)) % 2.6
                    dots(ax, GOLD_PTS, WHITE, ring * max(0, 1 - pul / 1.3) * (not B.on(6)), 13 + 14 * pul, zoom, 5.5, ring=True, mew=1.6)

        # inside one gold square: four old points and four new ones, plus the shared corner
        if B.on(5) and not B.on(6):
            for k, z in enumerate([0, 1j, 2j, 1 + 1j, 1 + 2j]):
                f = B.q(5, 4.2 + 0.2 * k, 0.4)
                dots(ax, np.array([complex(z)]), WHITE, f, 14, zoom, 5.6, ring=True)
            for k, z in enumerate([0, 1, 2, 1 + 1j, 2 + 1j]):
                f = B.q(5, 5.9 + 0.2 * k, 0.4)
                dots(ax, np.array([ROT * z]), BLUE, f, 14 + 5 * (k == 0), zoom, 5.6, ring=True)

        # five equal hops from the origin along a new point end on gold
        if B.on(6) and not B.on(7):
            z = ROT * 1
            for k in range(5):
                f = B.q(6, 2.6 + 0.62 * k, 0.55)
                if f > 0:
                    p, q = z * k, z * (k + 1)
                    v = np.linspace(0, f, 30)
                    n = 1j * z / abs(z)
                    c = p + (q - p) * v + 0.34 * n * np.sin(math.pi * v)
                    glow(ax, c.real, c.imag, BLUE if k < 4 else GOLD, 1.0, lw=3.4, zorder=6)
                    if f >= 1:
                        dots(ax, np.array([q]), WHITE if k < 4 else GOLD, 1, 10 if k < 4 else 17, zoom, 6.3)
                        ax.text(q.real + (0.17 if k < 4 else 0.26), q.imag - (0.2 if k < 4 else 0.28), str(k + 1), fontsize=24, color=WHITE if k < 4 else GOLD, zorder=6.4, fontweight='bold')
            dots(ax, np.array([0j]), GOLD, 1, 17, zoom, 6.3)
            f = B.q(6, 5.7, 1.0)
            if 0 < f < 1:
                dots(ax, np.array([5 * z]), GOLD, 1 - f, 17 + 40 * f, zoom, 6.2, ring=True)

        # the circle of the prime: through grid points at five, through none at three
        if B.on(7):
            th = np.linspace(0, 2 * math.pi, 300)
            f5 = B.q(7, 2.0, 1.6)
            f3 = B.q(7, 5.6, 1.4)
            c5 = act * (1 - 0.72 * f3)
            x, y = partial(5 ** 0.5 * np.cos(th), 5 ** 0.5 * np.sin(th), f5)
            glow(ax, x, y, YELLOW, c5 * (f5 > 0), lw=3.2)
            hit = np.array([z for z in GRID if abs(abs(z) ** 2 - 5) < 1e-9])
            for z in hit:
                g = ease((f5 - (cmath.phase(z) % (2 * math.pi)) / (2 * math.pi)) / 0.06) if f5 > 0 else 0
                glowdot(ax, z.real, z.imag, YELLOW, c5 * g, ms=12 * zoom)
            ax.text(5 ** 0.5 * math.cos(-0.18) + 0.14, 5 ** 0.5 * math.sin(-0.18) - 0.05, '5', fontsize=32, color=YELLOW, alpha=c5 * f5, fontweight='bold')
            x, y = partial(3 ** 0.5 * np.cos(th), 3 ** 0.5 * np.sin(th), f3)
            glow(ax, x, y, RED, act * (f3 > 0), lw=3.2, zorder=4.8)
            if f3 > 0.9:
                nearest = np.array([z for z in GRID if abs(z) in (1.0, 2.0) or abs(abs(z) - 2 ** 0.5) < 1e-9])
                dots(ax, nearest, WHITE, act, 9, zoom, 5)
            ax.text(3 ** 0.5 * math.cos(-0.42) - 0.33, 3 ** 0.5 * math.sin(-0.42) - 0.02, '3', fontsize=32, color=RED, alpha=act * f3, fontweight='bold')

    ov = cam(fig, zorder=3)
    heading(ov, 'A lattice changed at one prime', B.a(0, 0.8) * (1 - B.q(1, 0, 1.0)))
    if B.on(5) and t < B.s(6) + 0.8:
        small_seesaw(ov, 12.6, 6.05, B.q(5, 2.8, 0.8) * (1 - B.q(6, 0, 0.7)), B.q(5, 4.2, 0.8), B.q(5, 5.9, 0.8))
    if B.on(8):
        dims_scene(ov, t, B, act2 := 1 - B.q(9, -0.4, 0.7))
    if B.on(9):
        a9 = 1 - B.q(10, -0.3, 0.7)
        places_scene(fig, ov, t, B, a9)
        txt(ov, 8, 7.6, 'shtuka', B.q(9, 1.2, 1.0) * a9, size=44, color=YELLOW, ha='center')
        txt(ov, 8, 6.75, 'over ℚ: a candidate definition', B.q(9, 7.2, 1.0) * a9, size=22, color=GREY, ha='center')
        txt(ov, 15.4, 1.0, 'schematic', B.q(9, 1.0, 1.0) * a9, size=18, color=DIM, ha='right')
    if B.on(10):
        number_scene(fig, ov, t, B)


def number_scene(fig, ov, t, B):
    """The step and its circle, and the empty place its number will fill."""
    a = B.a(10, 0.9)
    ax = cam(fig, 4.2, 0, 8.4, zorder=1)
    near = GRID[(np.abs(GRID) < 3.9)]
    fade = lambda z: np.clip((3.9 - np.abs(z)) / 1.2, 0, 1)
    for z, col, ms in ((near, WHITE, 6), (ROT * near, BLUE, 7), (GOLD_PTS[np.abs(GOLD_PTS) < 3.9], GOLD, 13)):
        ax.scatter(z.real, z.imag, s=ms ** 2, c=[rgb(col)] * len(z), alpha=np.clip(fade(z) * a, 0, 1), edgecolors='none', zorder=4)
    th = np.linspace(0, 2 * math.pi, 200)
    glow(ax, 5 ** 0.5 * np.cos(th), 5 ** 0.5 * np.sin(th), YELLOW, a, lw=3)
    arrow(ax, 0, 0, 2, 1, a=a, color=GOLD, lw=3.2, head=20, zorder=5)
    b = B.q(10, 1.0, 1.0)
    beat = 0.5 + 0.5 * math.cos(3.2 * t)
    if b > 0:
        ov.add_patch(mp.FancyBboxPatch((10.75, 3.75), 1.5, 1.5, boxstyle='round,pad=0,rounding_size=0.2', fc='#1b2030', ec=YELLOW, lw=2.2 + 2 * beat,
                                       alpha=b))
        txt(ov, 11.5, 4.5, '?', b * (0.55 + 0.45 * beat), size=46, color=YELLOW, ha='center', slide=0)
