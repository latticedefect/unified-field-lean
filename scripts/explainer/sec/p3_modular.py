"""The home of the flip: a grid of points has one shape and many descriptions; shift and flip are the two ways to change the
description; sew up one tile and every point of the bag is a shape. The two horizons of a hole are one point of it.

The viewer should come away knowing why a flip on a half-plane is natural (it is a change of the step you call the unit), why the
two horizons are "the same" (turn the tall cell a quarter, shrink it, and it lies on the flat one), and why the circle is a fold
(there the two steps are equally long).

Claims:
- a grid with one step scaled to 1 is the tip tau of a second step, a point of the upper half-plane -> classical
- shift tau -> tau + 1 and flip tau -> -1/tau describe the same grid (up to turning and scaling), and they generate all changes of
  description -> Vendor/Whole/Dec25/PenroseFocusing/Lens.lean:144 unit_bench, :135 S_eq_bench (from a unit gap and a unit lens);
  SL2Z_generators in Mathlib
- one tile holds every shape once (off its edges) -> classical (Mathlib ModularGroup.fd); drawn: the orbit of one tau, computed
- the tile folded down its middle line and sewn is the surface; the straight sides match by the shift, the bottom arc by the flip
  (on |tau| = 1, -1/tau is the mirror image) -> classical; a sphere with one cusp and corners at i and rho. The bag is drawn from the
  tile's own coordinates; its neck has the width of 1/height as in the hyperbolic metric, up to a power: schematic scale
- in units of the spin the horizons multiply to one; mark each distance as a height (r/a goes to the point i r/a: our choice, not a
  property of the hole, whose own two periods give another lattice, Dec25/HoleComplexTime/ComplexTime.lean timeLattice), and the flip
  exchanges the two points
  -> Vendor/Whole/Dec25/HoleComplexTime/TwoHorizons.lean:56 points_mul, :72 flip_swaps_horizons
- two horizons, one shape -> TwoHorizons.lean:351 same_curve (the two curves have the same j)
- the hole of the prime 5 (dial 6 = 5 + 1): horizons at i sqrt5 and i/sqrt5; the outer grid is every fifth row of the inner one,
  and has its shape -> TwoHorizons.lean:149 rung_fricke, :130 fricke_fixes_inner_iff (Fricke's flip of level N fixes the inner horizon
  exactly when the areas are as N to 1); this is only the way down of the step. Read on the grids: {1, i sqrt5} = i sqrt5 {1, i/sqrt5}, of index 5 in {1, i/sqrt5}
- the two points meet at the centre i of the flip exactly at the spin limit; past it the hole has no horizon, and the roots are on the circle
  -> TwoHorizons.lean:77 horizons_meet_iff, :482 horizon_wall
- on the circle the two steps are equally long, so the flip only mirrors -> classical (|tau| = 1)
- the bag is two copies of the half tile sewn edge to edge, and the half tile is the billiard's table
  -> Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean:310 isFundamentalDomain_tile
- the opening and the end of beat 2: the point travels from tau to -1/tau by the turn of the half-plane about i, a quarter of which is the flip
  -> algebra (turn_about_i)
- the last picture: the hole's point leaves the bottom edge as a ball, along one half circle of the plane folded into the triangle (computed), and
  stops where p3_billiard's ball starts (START there); which half circle is our choice

Refined (2026-12-26): every picture is timed on its word; the section opens on the last picture of p3_focus and its two horizons trade places; both
horizons fly to the one point of the bag; the rows between drain away on "the way down"; the two equal steps swing onto each other on the circle; at the
end the bag is opened into its two triangles and one stays, where the billiard's table stands. Words unchanged.
Changed from the cut before: the flip was a swirl of an unlabelled grid; now it is a change of unit step, seen on the grid itself. "Two
doughnuts of the same shape" was asserted; now one cell is turned onto the other. Fricke's flip is replaced by what it says for grids (every
fifth row). The surface was a flat outline; now the tile is folded and sewn in space. The genus-three K3 surface is dropped (its index 96,
genus 3 and 4 cusps, computed again here from its
cosets, are right, but they are a computation, not a theorem of the tree, and the old drawing was not that surface).
"""
import cmath
from matplotlib.collections import PolyCollection as _PC
from kit import *
from engine import cue as word_at

TITLE = 'Where the flip lives'
BEATS = [
    ("Where does that flip live? Take a grid of points. Turn it and scale it until one step is a unit long. Then the tip of a second "
     "step is a single point, and that point is the grid's shape.", 1.0),
    ("But you could pick other steps. Lean the cell over by one: it's the same grid, and its shape has moved one to the right.", 0.3),
    ("Or make the second step the unit. Turn, shrink, and it's the same grid again, only now a high shape sits low. That's the flip.", 0.6),
    ("Shift and flip forever, and one grid becomes a swarm of points, one in every tile. They all move together, so one tile already "
     "holds every shape.", 1.0),
    ("Now fold that tile down the middle and sew it up. The straight sides match by the shift, the round bottom by the flip. You get a "
     "bag with an endless neck, and each point of it is a shape.", 1.6),
    ("Back to the black hole. In units of its spin, the two horizons multiply to one. So mark each distance as a height: one sits high, "
     "one low, and the flip lays the tall cell exactly onto the flat one. Two horizons, one shape.", 0.6),
    ("For the hole of the prime five, there's more. Five flat cells stack into the tall one, so every fifth row of the inner grid is the outer "
     "grid. That's the way down at one prime again.", 0.4),
    ("Spin the hole faster. The points meet, then, past the limit, part along a circle. There the two steps are equally long, so trading them only "
     "mirrors the grid. The edge is a fold.", 0.6),
    ("On the bag, the hole comes down one edge and turns the corner at its limit. And the bag is just two triangles, sewn edge to edge. "
     "Keep one, and you have a billiard table.", 1.0),
]


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


T0 = complex(0.30, 1.45)                  # the grid of beats 0 to 3
S5 = math.sqrt(5)
RHO = cmath.exp(1j * math.pi / 3)
C_R, C_L, C_LINE = '#20304e', '#121929', '#41588a'
F_FRONT, F_BACK = '#4f86c6', '#6f5aa8'


# ------------------------------------------------------------------------------------------------------------ the tiling

@lru_cache(maxsize=None)
def matrices(cmax=9, xmax=4.6):
    """Representatives (a, b, c, d) of the tiles that meet |x| <= xmax and are not too small, ordered by hyperbolic distance from the
    central tile, with that distance."""
    out = []
    z0 = 1.35j
    for c in range(0, cmax + 1):
        for d in range(-40, 41):
            if math.gcd(c, d) != 1 or (c == 0 and d != 1):
                continue
            if c == 0:
                a, b = 1, 0
            else:
                a = pow(d, -1, c) if c > 1 else 0
                b = (a * d - 1) // c
            w = (a * z0 + b) / (c * z0 + d)
            for n in range(-6, 7):
                x, y = w.real + n, w.imag
                if abs(x) > xmax or y < 0.022:
                    continue
                dist = math.acosh(1 + (x * x + (y - 1.35) ** 2) / (2 * y * 1.35))
                out.append((dist, a + n * c, b + n * d, c, d))
    out.sort()
    A = np.array(out)
    return A[:, 0], A[:, 1:]


def act(M, z):
    a, b, c, d = (M[:, k][:, None] for k in range(4))
    z = np.asarray(z)[None, :]
    return (a * z + b) / (c * z + d)


def half_tile(sign=1, top=60.0, n=14):
    y1 = np.geomspace(top, 1.0, n)
    th = np.linspace(math.pi / 2, math.pi / 3, n // 2 + 2)
    y2 = np.geomspace(math.sqrt(3) / 2, top, n)
    z = np.concatenate([1j * y1, np.exp(1j * th)[1:-1], 0.5 + 1j * y2])
    return z if sign > 0 else -z.conj()


@lru_cache(maxsize=None)
def tiles():
    """The right and the left halves, in two lots: the big tiles with smooth edges, the small ones with few points."""
    dist, M = matrices()
    big, out = dist < 3.6, []
    for sel, n in ((big, 60), (~big, 12)):
        for sign, c in ((1, C_R), (-1, C_L)):
            z = act(M[sel], half_tile(sign, n=n))
            out.append((dist[sel], np.stack([z.real, z.imag], -1), c))
    return out


def tiling(ax, reach, a, fill=1.0, keep=0, line_a=0.9):
    """The tiles within hyperbolic distance `reach` of the centre; `keep`: how much brighter the central tile is."""
    if a <= 0:
        return
    for dist, V, c in tiles():
        k = np.clip((reach - dist) / 0.8, 0, 1)
        on = k > 0
        if not on.any():
            continue
        fc = np.concatenate([np.broadcast_to(rgb(c), (on.sum(), 3)), (k[on] * a * fill)[:, None]], 1)
        ec = np.concatenate([np.broadcast_to(rgb(C_LINE), (on.sum(), 3)), (k[on] * a * line_a)[:, None]], 1)
        ax.add_collection(_PC(V[on], facecolors=fc, edgecolors=ec, linewidths=0.8, zorder=1))
    if keep > 0:
        for (_, V, _), c in zip(tiles()[:2], (F_FRONT, F_BACK)):
            ax.add_collection(_PC(V[:1], facecolors=c, alpha=0.42 * keep * a, zorder=1.2))


def _whole(n=26, top=60.0):
    th = np.linspace(math.pi / 3, 2 * math.pi / 3, n)
    side = np.geomspace(math.sqrt(3) / 2, top, 14)
    return np.concatenate([0.5 + 1j * side[::-1], np.exp(1j * th)[1:-1], -0.5 + 1j * side])


@lru_cache(maxsize=None)
def word_tiles(depth=12):
    """The tiles as the last section leaves them: by the length of the word in one gap and one lens that carries the first tile there."""
    T1, L1 = np.array([[1, 1], [0, 1]]), np.array([[1, 0], [-1, 1]])
    gens = [T1, L1, np.array([[1, -1], [0, 1]]), np.array([[1, 0], [1, 1]])]
    key = lambda M: tuple((M if (M[0, 0], M[0, 1]) > (0, 0) or (M[0, 0] == 0 and M[0, 1] > 0) else -M).ravel())
    I = np.eye(2, dtype=int)
    seen, front, out = {key(I)}, [I], []
    for d in range(1, depth + 1):
        nxt = []
        for M in front:
            for g in gens:
                N = g @ M
                if key(N) in seen:
                    continue
                seen.add(key(N))
                z = (N[0, 0] * _whole() + N[0, 1]) / (N[1, 0] * _whole() + N[1, 1])
                if abs(z.real.mean()) > 4.6:
                    continue
                nxt.append(N)
                if z.imag.max() > 0.05:
                    out.append((np.column_stack([z.real, z.imag]), d))
        front = nxt
    return out


def turn_about_i(z, th):
    """The turn of the half-plane about its point i; a quarter of the circle in `th` is the flip."""
    c, s_ = math.cos(th), math.sin(th)
    return (c * z + s_) / (-s_ * z + c)


def opening(ax, t, B):
    """The last picture of the section before: its tiles and the two horizons. The flip trades the two points; then the tiles go."""
    out = 1 - at(t, cue(B, 0, 'Take a grid') - 0.1, 1.0)
    if out <= 0:
        return
    pol, col = zip(*word_tiles())
    cols = [(*(rgb(mix(TEAL, PURPLE, min(1.0, d / 8))) * (0.42 + 0.30 * (d % 2))), 0.92 * out) for d in col]
    ax.add_collection(_PC(pol, facecolors=cols, edgecolors=(0.05, 0.06, 0.08, out), linewidths=0.9, zorder=1))
    q = _whole()
    ax.add_patch(mp.Polygon(np.column_stack([q.real, q.imag]), closed=True, fc=(*rgb(GOLD), 0.42 * out), ec=(*rgb(GOLD), out), lw=2.4, zorder=1.5))
    th = math.pi / 2 * at(t, 0.9, 1.3)
    for z, c in ((1j * S5, GOLD), (1j / S5, BLUE)):
        w = turn_about_i(z, th)
        tr = np.array([turn_about_i(z, v) for v in np.linspace(0, th, 30)])
        ax.plot(tr.real, tr.imag, color=c, lw=3, alpha=0.7 * out, zorder=5)
        glowdot(ax, w.real, w.imag, c, out, ms=16, r=4, zorder=6)
    lab(ax, 0.16, 1.62, 'the flip', at(t, 0.8, 0.5) * out, size=28, ha='left', bbox=dict(fc=BG, ec='none', alpha=0.6 * out, pad=3))


# --------------------------------------------------------------------------------------------------------- grids and cells

def grid(ax, w1, w2, a, color=WHITE, ms=5.5, xlim=(-4, 5), ylim=(-0.75, 3.4), n=16, below=0.35, sel=None, zorder=3):
    if a <= 0:
        return
    m, k = np.meshgrid(np.arange(-n, n + 1), np.arange(-n, n + 1))
    if sel is not None:
        s = sel(m, k)
        m, k = m[s], k[s]
    z = (m * w1 + k * w2).ravel()
    ok = (z.real > xlim[0]) & (z.real < xlim[1]) & (z.imag > ylim[0]) & (z.imag < ylim[1])
    z = z[ok]
    up = z.imag > -1e-6
    ax.plot(z.real[up], z.imag[up], 'o', ms=ms, color=color, alpha=a, mec='none', zorder=zorder, ls='none')
    ax.plot(z.real[~up], z.imag[~up], 'o', ms=ms, color=color, alpha=a * below, mec='none', zorder=zorder, ls='none')


def cell(ax, w1, w2, a, color, o=0j, fill=0.22, lw=2.0, zorder=2.5):
    if a <= 0:
        return
    P = [o, o + w1, o + w1 + w2, o + w2]
    XY = [(p.real, p.imag) for p in P]
    ax.add_patch(mp.Polygon(XY, closed=True, fc=color, ec='none', alpha=fill * a, zorder=zorder))
    ax.add_patch(mp.Polygon(XY, closed=True, fill=False, ec=color, lw=lw, alpha=0.9 * a, zorder=zorder + 0.1, joinstyle='round'))


def step(ax, z0, z1, a, color, lw=4.0, head=22):
    if a > 0 and abs(z1 - z0) > 0.05:
        arrow(ax, z0.real, z0.imag, z1.real, z1.imag, a=a, color=color, lw=lw, head=head, zorder=5)


def flip_arrow(ax, p, q, a, rad=0.5, color=WHITE, lw=2.4, head=16):
    """The flip, everywhere in the film: one curved double arrow."""
    if a <= 0:
        return
    ax.add_patch(mp.FancyArrowPatch((p.real, p.imag), (q.real, q.imag), arrowstyle='<|-|>', mutation_scale=head, lw=lw, color=color,
                                    alpha=min(1, a), connectionstyle=f'arc3,rad={rad}', shrinkA=9, shrinkB=9, zorder=7))


def circle(ax, a, r=1.0, color=YELLOW, lw=2.2, th0=0.0, th1=math.pi, ls='-'):
    if a <= 0:
        return
    th = np.linspace(th0, th1, 160)
    ax.plot(r * np.cos(th), r * np.sin(th), color=color, lw=lw, alpha=a, zorder=2.8, ls=ls)


def lab(ax, x, y, s, a, color=WHITE, size=20, ha='center', va='center', **kw):
    if a > 0:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va=va, zorder=8, **kw)


# ----------------------------------------------------------------------------------------------------------------- the bag

NECK, WIDE = 0.80, 2.5


def bag_pt(x, y, fold, puff):
    """The point x + iy of the tile: `fold` in [0, 1] turns the left half behind the right one about x = 0; `puff` in [0, 1] blows the
    folded tile up. At fold = 1 the points x and -x of each edge coincide, which is the shift on |x| = 1/2 and the flip on the arc."""
    ax_, s = np.abs(x), np.where(x >= 0, 1.0, -1.0)
    phi = math.pi * fold
    X = np.where(x >= 0, x, -ax_ * math.cos(phi))
    Z = np.where(x >= 0, 0.0, -ax_ * math.sin(phi))
    v = np.maximum(0.0, np.log(y / np.sqrt(1 - ax_ ** 2)))                   # hyperbolic height above the bottom arc
    w = 0.25 * y ** (-NECK)
    th = 2 * math.pi * ax_
    D = w * np.tanh(2.6 * v) ** 0.8
    Xf, Zf = 0.25 - WIDE * w * np.cos(th), s * WIDE * D * np.sin(th)
    Yf = 0.86 + 1.02 * np.log(y / 0.86)
    return X + (Xf - X) * puff, y + (Yf - y) * puff, Z + (Zf - Z) * puff


@lru_cache(maxsize=None)
def tile_grid(nx=41, ny=84, top=16.0):
    x = np.linspace(0, 0.5, nx)
    s = np.linspace(0, 1, ny) ** 1.35
    X = np.broadcast_to(x[None, :], (ny, nx))
    y0 = np.sqrt(1 - X ** 2)
    Y = y0 * (top / y0) ** s[:, None]
    return X, Y


def bag(ax, yaw, pitch, cx, cy, sc, fold=1.0, puff=1.0, a=1.0, back=1.0, focus=(0.25, 1.75), dots=(), path=None, zorder=3):
    """The tile on its way to the bag, with the point `focus` of space at (cx, cy)."""
    if a <= 0:
        return
    R, c = rot3(yaw, pitch), np.array([focus[0], focus[1], 0.0])
    X, Y = tile_grid()

    def P(x, y):
        return np.stack(bag_pt(x, y, fold, puff), -1) - c

    if puff < 1e-6:                                                 # flat pieces: two polygons
        S = Scene3(R, cx, cy, sc)
        for sgn, col in ((-1, F_BACK), (1, F_FRONT)):
            al = a * (back if sgn < 0 else 1.0)
            if al <= 0:
                continue
            q = half_tile(1, top=16.0, n=40)
            q = S.project(P(sgn * np.maximum(q.real, 1e-9), q.imag))
            nrm = R @ np.array([0.0 if sgn > 0 else math.sin(math.pi * fold), 0.0, 1.0 if sgn > 0 else math.cos(math.pi * fold)])
            f = 0.80 + 0.20 * abs(nrm @ np.array([-0.45, 0.65, 0.62]))
            z0 = zorder + (0.1 if sgn > 0 else (0.0 if fold > 0.5 else 0.1))
            ax.add_patch(mp.Polygon(q[:, :2], closed=True, fc=np.clip(rgb(col) * f, 0, 1), ec='none', alpha=al, zorder=z0))
            m = len(q)
            for i0, i1, cl, lw in ((0, 40, '#a9bbd8', 2.2), (39, 61, YELLOW, 3.6), (60, m, WHITE, 2.6)):
                ax.plot(q[i0:i1, 0], q[i0:i1, 1], color=cl, lw=lw, alpha=al, zorder=z0 + 0.05, solid_capstyle='round')
        for (x, y, col, ms, al) in dots:
            q = S.project(P(np.array([x]), np.array([y])))[0]
            glowdot(ax, q[0], q[1], col, al * a, ms=ms, zorder=zorder + 2.1)
        return lambda x, y: S.project(P(np.array([x]), np.array([y])))[0]
    n, r = 90, lerp(0.010, 0.016, puff)
    S, K = Scene3(R, cx, cy, sc), Scene3(R, cx, cy, sc)
    for sgn, col in ((-1, F_BACK), (1, F_FRONT)):
        p = P(sgn * np.maximum(X, 1e-9), Y)
        (K if sgn < 0 and back < 1 else S).surface(p[..., 0], p[..., 1], p[..., 2], col, spec=0.30 * puff, ambient=lerp(0.85, 0.40, puff),
                                                  bias=-0.02 * (1 - puff) * fold if sgn < 0 else 0.0)
    if back < 1:
        K.draw(ax, a=a * back, zorder=zorder - 0.1)
    for sgn in ((1, -1) if fold < 1 else (1,)):
        T = K if sgn < 0 and back < 1 else S
        yh = np.geomspace(math.sqrt(3) / 2, 16, n)
        T.tube(P(np.full(n, sgn * 0.4999999), yh), r, WHITE, closed=False, sides=6, bias=0.012, ambient=0.85, spec=0.0)
        xs = sgn * np.linspace(1e-6, 0.5, 40)
        T.tube(P(xs, np.sqrt(1 - xs ** 2)), r * 1.25, YELLOW, closed=False, sides=6, bias=0.014, ambient=0.85, spec=0.0)
    S.tube(P(np.full(n, 1e-9), np.geomspace(1.0, 16, n)), r * 0.8, '#a9bbd8', closed=False, sides=6, bias=0.01, ambient=0.85, spec=0.0)
    if path is not None:
        S.tube(P(*path), 0.036, GOLD, closed=False, sides=8, bias=0.08, ambient=0.85, spec=0.0)
    S.draw(ax, a=a, zorder=zorder)
    for (x, y, col, ms, al) in dots:
        q = S.project(P(np.array([x]), np.array([y])))[0]
        al = al * a * (1.0 if q[2] > -0.02 else 0.25)
        glowdot(ax, q[0], q[1], WHITE, al, ms=ms * 1.3, r=0, zorder=zorder + 2)
        glowdot(ax, q[0], q[1], col, al, ms=ms, zorder=zorder + 2.1)
    return lambda x, y: S.project(P(np.array([x]), np.array([y])))[0]


def fold_in(z):
    """The point of the standard tile with the shape of z."""
    for _ in range(100):
        z = complex(z.real - math.floor(z.real + 0.5), z.imag)
        if abs(z) >= 1 - 1e-12:
            return z
        z = -1 / z
    return z


# -------------------------------------------------------------------------------------------------------------- the hole

def horizons(lam):
    """The points of the outer and the inner horizon of the hole with dial `lam` at the prime 5, M = lam/4, spin = sqrt5/2."""
    m = lam / (2 * S5)
    if m >= 1:
        d = math.sqrt(m * m - 1)
        return complex(0, m + d), complex(0, m - d)
    d = math.sqrt(1 - m * m)
    return complex(-d, m), complex(d, m)


# ---------------------------------------------------------------------------------------------------------------- scenes

def part_grid(fig, t, B, ov):
    """Beats 0 to 3: grid, shift, flip, swarm."""
    c = lambda i, f: cue(B, i, f)
    tk, tu, tt, ts = c(0, 'Take a grid'), c(0, 'Turn it and'), c(0, 'Then the tip'), c(0, "that point is")
    lean, same, moved = c(1, 'Lean the cell'), c(1, "it's the same"), c(1, 'its shape has')
    sec_, trn, low, flp = c(2, 'make the second'), c(2, 'Turn, shrink'), c(2, 'only now'), c(2, "That's the flip")
    mv = c(3, 'They all move')
    cx, cy, h = keyed(t, [(tk - 0.4, (0.0, 1.343, 3.609)), (tk + 1.3, (0.3, 1.45, 5.6)), (tu, (0.3, 1.45, 5.6)), (tt, (0.35, 1.1, 4.3)), (B.s(1), (0.35, 1.1, 4.3)),
                          (B.s(1) + 2, (0.62, 1.1, 4.3)), (B.s(2), (0.62, 1.1, 4.3)),
                          (B.s(2) + 2, (0.1, 0.98, 3.7)), (B.s(3), (0.1, 0.98, 3.7)), (B.s(3) + 3, (0.0, 1.17, 2.75)),
                          (B.e(3) - 0.9, (0.0, 1.17, 2.75)), (B.e(3) + 0.2, (0.0, 1.35, 2.9))])
    ax = cam(fig, cx, cy, h, zorder=1)
    opening(ax, t, B)
    a3 = B.q(3, 0.0, 1.2)
    ax.plot([-6, 7], [0, 0], color=GREY, lw=1.4, alpha=0.8 * max(1 - at(t, tk, 1.0), at(t, tu + 1.0, 1.0)), zorder=2)
    # where the grid is: loose at first, then one step is the unit
    u0 = ease((t - tu) / max(1.0, tt - 0.2 - tu))
    g = (1.32 * cmath.exp(0.52j + 0.12j * math.sin(0.9 * (t - tk)))) ** (1 - u0)
    # the wandering tip at the end of beat 0
    tau = T0
    k = at(t, ts + 0.7, 0.6) * (1 - B.q(1, -0.7, 0.6))
    if k > 0:
        s = t - ts - 0.7
        tau = T0 + k * complex(0.34 * math.sin(1.6 * s), 0.30 * math.sin(2.3 * s))
    # beat 2: divide the whole grid by tau; at the end once back and forth, since the flip undoes itself
    uf = keyed(t, [(trn - 0.1, 0.0), (low - 0.1, 1.0), (B.e(2) + 5, 1.0)])
    g *= T0 ** (-uf) if uf > 0 else 1
    w1, w2 = g, g * tau
    ga = at(t, tk - 0.3, 0.8) * (1 - a3)
    beat_ = sum(math.exp(-((t - q - 0.35) / 0.22) ** 2) for q in (same, c(2, "it's the same")))       # the same grid, all of it, lights up
    grid(ax, w1, w2, 0.95 * ga, ms=8 + 6 * beat_, xlim=(-6, 7), ylim=(-1.6, 4.5), below=0.45)
    # the cell and its two steps
    sh = ease((t - lean) / 2.2) * (1 - B.q(2, -0.3, 0.8))
    ca = at(t, tu - 0.9, 0.8) * (1 - a3)
    left = B.q(2, 0.0, 0.8)                                            # from beat 2 the cell on the left, spanned by -1 and tau
    tip = tau + sh
    if t < B.s(2) + 0.5:                                               # the cell before it leaned
        gh = at(t, lean, 0.8) * (1 - left) * 0.8
        cell(ax, w1, w2, 0.55 * gh, GREY, fill=0.10, lw=1.4)
        glowdot(ax, w2.real, w2.imag, BLUE, 0.55 * gh, ms=9, r=1)
    cell(ax, w1, g * tip, ca * (1 - left), BLUE)
    cell(ax, -w1, w2, ca * left, BLUE)
    grow1 = 1 + 0.9 * math.exp(-((t - c(0, 'one step is') - 0.4) / 0.3) ** 2)
    grow2 = 1 + 0.9 * (math.exp(-((t - c(0, 'a second step') - 0.4) / 0.3) ** 2) + math.exp(-((t - sec_ - 0.6) / 0.3) ** 2))
    step(ax, 0j, w1, ca, GOLD, lw=4 * grow1)
    step(ax, 0j, -w1, ca * left, GOLD)
    step(ax, 0j, g * tip if left < 1 else w2, ca, BLUE, lw=4 * grow2)
    glowdot(ax, 0, 0, WHITE, ga, ms=7, r=1)
    p = g * tip
    tipa = at(t, tt + 0.2, 0.5) * (1 - a3)
    glowdot(ax, p.real, p.imag, WHITE, tipa * (1 - at(t, trn - 0.1, 0.4)), ms=12 * (1 + 0.5 * math.exp(-((t - ts - 0.4) / 0.3) ** 2)))
    lab(ax, p.real + 0.10, p.imag + 0.20, 'its shape', at(t, c(0, "the grid's shape") - 0.2, 0.5) * (1 - B.q(1, 0.2, 0.6)), size=28, ha='left')
    lab(ax, 0.5, -0.17, 'one unit', at(t, c(0, 'a unit long') - 0.1, 0.5) * (1 - B.q(1, -0.2, 0.6)), GOLD, 24)
    # the shift
    sa = at(t, moved - 0.1, 0.5) * (1 - B.q(2, -0.2, 0.5))
    if sa > 0:
        ax.add_patch(mp.FancyArrowPatch((T0.real + 0.08, T0.imag + 0.10), (T0.real + 0.92, T0.imag + 0.10), arrowstyle='-|>', mutation_scale=20,
                                        lw=2.6, color=WHITE, alpha=sa, connectionstyle='arc3,rad=-0.35', zorder=7))
        lab(ax, T0.real + 0.5, T0.imag + 0.42, 'the shift', sa, size=28)
        v = ease(((t - moved - 0.2) % 1.7) / 1.1)                      # the shape goes over, and over again
        glowdot(ax, T0.real + v, T0.imag + 0.17 * 4 * v * (1 - v), YELLOW, sa * min(1.0, 6 * (1 - v)), ms=11, zorder=7.5)
    # the flip
    fa = at(t, low, 0.5) * (1 - a3)
    hi, lo = T0, -1 / T0
    circle(ax, at(t, trn - 0.4, 0.8) * lerp(0.75, 1.0, a3))
    gh = at(t, trn - 0.3, 0.5) * (1 - a3)
    glowdot(ax, hi.real, hi.imag, BLUE, 0.7 * gh, ms=10, r=2)
    lab(ax, hi.real + 0.12, hi.imag + 0.06, 'before', 0.9 * gh, BLUE, 24, ha='left')
    glowdot(ax, lo.real, lo.imag, WHITE, fa, ms=12)
    lab(ax, lo.real - 0.12, lo.imag - 0.08, 'after', fa, GOLD, 24, ha='right')
    flip_arrow(ax, hi, lo, fa, rad=-0.55)
    lab(ax, 1.02, 1.32, 'the flip', at(t, flp - 0.1, 0.4) * (1 - a3), size=30, ha='left')
    f = keyed(t, [(low + 0.4, 0.0), (flp + 0.3, 1.0), (B.e(2) + 0.2, 0.0)])                            # the shape runs down and back up
    if t > low + 0.4 and a3 < 1:
        w = turn_about_i(hi, math.pi / 2 * f)
        w = complex(abs(w.real) if w.imag > 1 else w.real, w.imag)
        glowdot(ax, w.real, w.imag, YELLOW, fa, ms=11, zorder=7.5)
    # the swarm
    if a3 > 0:
        reach = lerp(0.3, 7.0, ease((t - B.s(3) - 0.4) / 5.0))
        tiling(ax, reach, a3, keep=at(t, c(3, 'so one tile') - 0.1, 0.8))
        circle(ax, a3)
        dist, M = matrices()
        ss = max(0.0, t - mv + 0.5)
        kk = ease(ss / 1.0)
        z = T0 + kk * complex(0.26 * math.sin(1.5 * ss) - 0.16 * ease(ss / 2), 0.17 * math.sin(2.35 * ss) + 0.05)
        w = act(M, [z])[:, 0]
        vis = np.clip((reach - dist) / 0.8, 0, 1)
        sz = np.clip(150 * w.imag / 1.45, 5, 150) * vis
        fade = a3 * (1 - B.q(3, B.e(3) - B.s(3) - 0.7, 0.7))
        ax.scatter(w.real, w.imag, s=sz * 2.6, c=WHITE, alpha=0.10 * fade, lw=0, zorder=5)
        ax.scatter(w.real, w.imag, s=sz, c=WHITE, alpha=0.95 * fade, lw=0, zorder=6)
    return ax


def loop_shape(s):
    """A closed walk in the tile, for the point on the bag and its grid."""
    return complex(0.25 + 0.21 * math.sin(0.9 * s), 1.55 + 0.42 * math.sin(1.7 * s + 0.6))


def part_sew(fig, t, B, ov):
    """Beat 4: fold the tile, sew it, blow it up; a point on it and the grid of that point."""
    h = 2.9
    k = 9 / h                                                           # world units per unit of the half-plane
    fade_t = 1 - B.q(4, 0.0, 1.0)
    if fade_t > 0:
        ax = cam(fig, 0.0, 1.35, h, zorder=1)
        tiling(ax, 7.0, fade_t, keep=1.0)
        ax.plot([-6, 7], [0, 0], color=GREY, lw=1.4, alpha=0.8 * fade_t)
        circle(ax, fade_t)
    s = t - B.s(4)
    fa, fb, blow = cue(B, 4, 'fold that') - B.s(4), cue(B, 4, 'The straight sides') - B.s(4), blow_at(B) - B.s(4)
    fold, puff, turn = ease((s - fa) / (fb - fa + 0.2)), ease((s - blow) / 2.0), ease((s - 0.1) / 1.6)
    end = 1 - B.q(5, -0.5, 0.6)
    tp = cue(B, 4, 'and each point') - B.s(4) - 0.1
    pa = B.q(4, tp, 0.7)
    z = loop_shape(max(0.0, 1.3 * (s - tp)))
    dots = [(z.real, z.imag, GOLD, 13, pa * end)] if pa > 0 else []
    cx, cy, sc, yaw = bag_place(t, B)
    yaw += 0.30 * math.sin(math.pi * fold)
    spot = bag(ov, yaw, 0.20 * turn, lerp(8.0, cx, puff), cy, lerp(lerp(k, 5.0, turn), sc, puff), fold=fold, puff=puff, a=B.q(4, 0.0, 0.5),
        focus=(lerp(0.0, 0.25, puff), lerp(lerp(1.35, 1.52, turn), 1.75, puff)), dots=dots)
    # the labels of the sewing
    for t0, xs_, ys_, c in ((fb + 0.1, np.full(60, 0.4999), np.geomspace(math.sqrt(3) / 2, 3.2, 60), WHITE), (cue(B, 4, 'the round bottom') - B.s(4) + 0.1, np.linspace(0.4999, 1e-6, 60), None, YELLOW)):
        z0 = ease((s - t0) / 1.1) * (1 - ease((s - blow) / 0.5))              # the needle runs along the seam
        if z0 > 0:
            q = np.array([spot(x, y)[:2] for x, y in zip(xs_, ys_ if ys_ is not None else np.sqrt(1 - xs_ ** 2))])
            X, Y = partial(q[:, 0], q[:, 1], z0)
            glow(ov, X, Y, c, z0 ** 0.2 * (1 - ease((s - blow) / 0.5)), lw=6, r=3, zorder=6)
            glowdot(ov, X[-1], Y[-1], c, 1 - ease((s - t0 - 0.9) / 0.3), ms=12, zorder=7)
    la = B.q(4, fb, 0.5) * (1 - B.q(4, blow - 0.1, 0.5))
    txt(ov, 11.0, 5.6, 'sides: the shift', la, size=28, color=WHITE)
    lb = at(t, cue(B, 4, 'the round bottom'), 0.5) * (1 - B.q(4, blow - 0.1, 0.5))
    txt(ov, 11.0, 1.75, 'bottom: the flip', lb, size=28, color=YELLOW)
    if pa > 0:
        gx = cam(fig, 0.6, 0.9, 4.4, rect=(0.58, 0.16, 0.38, 0.70), zorder=2)
        a_ = pa * end
        cell(gx, 1 + 0j, z, a_, GOLD, lw=2.6)
        grid(gx, 1, z, 0.9 * a_, xlim=(-1.45, 2.65), ylim=(-1.2, 3.0), below=1.0, ms=8)
        glowdot(gx, z.real, z.imag, GOLD, a_, ms=12)


def blow_at(B):
    """When the folded tile is blown up into the bag."""
    return cue(B, 4, 'You get a bag') - 0.3


def bag_place(t, B):
    """Where the bag stands once it is blown up: centre, scale, yaw."""
    cx, cy, sc = keyed(t, [(blow_at(B), (4.6, 4.5, 3.0)), (B.s(5) - 0.6, (4.6, 4.5, 3.0)), (B.s(5) + 1.2, (13.5, 4.75, 2.05)),
                           (B.s(8) - 0.4, (13.5, 4.75, 2.05)), (B.s(8) + 1.4, (8.0, 4.5, 3.0))])
    s = t - B.s(4)
    yaw = 0.42 * ease((s - 0.4) / 2.0) + 2 * math.pi * ease((t - blow_at(B) - 0.2) / 7.5)
    return cx, cy, sc, yaw


def lam_at(t, B):
    """The dial: at 6 for the prime's own hole, then down past the limit 2 sqrt5."""
    c = lambda f: cue(B, 7, f)
    return keyed(t, [(c('Spin the') + 0.3, 6.0), (c('meet') + 0.3, 2 * S5), (c('past the') - 0.1, 2 * S5), (c('along a circle') + 0.8, 3.96), (c('The edge is'), 3.96),
                     (B.e(7) - 0.5, 4.3)])


def part_hole(fig, t, B, ov):
    """Beats 5 to 7: the two horizons, the prime's grid, the slide onto the circle."""
    a = B.q(5, -0.1, 0.8) * (1 - B.q(8, -0.3, 0.6))
    if a <= 0:
        return
    c5, c6, c7 = (lambda f: cue(B, 5, f)), (lambda f: cue(B, 6, f)), (lambda f: cue(B, 7, f))
    tw = c5('So mark') + 0.1
    cx, cy, h = keyed(t, [(B.s(5), (0.85, 1.22, 2.95)), (B.s(7), (0.85, 1.22, 2.95)), (B.s(7) + 3.4, (0.62, 0.86, 2.15))])
    ax = cam(fig, cx, cy, h, zorder=1)
    ax.plot([-6, 7], [0, 0], color=GREY, lw=1.4, alpha=0.8 * a, zorder=2)
    tiling(ax, 7.0, a * 0.30, line_a=0.7)
    lam = lam_at(t, B)
    zp, zm = horizons(lam)
    over = lam < 2 * S5 - 1e-9
    past = ease((2 * S5 - lam) / 0.12) if over else 0.0
    # the hole itself, seen from above and cut in half: its horizons are circles about 0, its spin the unit circle
    ra = B.q(5, 0.6, 1.0) * a * (1 - past)
    grow = B.q(5, 0.6, 1.8)
    quiet = lerp(1.0, 0.35, B.q(6, 0.0, 1.0)) if t < B.s(7) else lerp(0.35, 1.0, B.q(7, 0.0, 0.8))
    circle(ax, 0.95 * a * B.q(5, 0.6, 1.0) * max(quiet, past), lw=lerp(2.0, 3.2, past))
    if not over:
        th = np.linspace(0, math.pi * grow, 200)
        for r, c in ((zp.imag, GOLD), (zm.imag, BLUE)):
            glow(ax, r * np.cos(th), r * np.sin(th), c, ra * quiet, lw=2.6, r=2, zorder=2.9)
    lb = B.q(5, 1.2, 0.6) * a * (1 - B.q(6, -0.2, 0.6))
    lab(ax, 0.98, 2.16, 'outer horizon', lb, GOLD, 26, ha='left')
    lab(ax, 0.98, 0.72, 'spin', lb, YELLOW, 26, ha='left')
    lab(ax, 0.50, 0.17, 'inner', lb, BLUE, 26, ha='left')
    pr = at(t, c5('the two horizons') + 0.2, 0.6) * (1 - at(t, c5('So mark') + 0.1, 0.4)) * a
    if pr > 0:                                                          # in units of the spin
        formula(ax, 0.0, 1.62, [(f'{zp.imag:.2f}', GOLD), ('×', WHITE), (f'{zm.imag:.2f}', BLUE), ('=', WHITE), ('1', YELLOW)], a=pr, size=36, gap=0.07)
    un = at(t, c5('In units') - 0.1, 0.8)                                 # the spin, laid along the axis: the unit
    ua = un * (1 - at(t, tw, 0.6)) * a
    if ua > 0:
        ax.plot([0, un], [0, 0], color=YELLOW, lw=7, alpha=ua, zorder=4.2, solid_capstyle='round')
        glowdot(ax, un, 0, YELLOW, ua, ms=12)
    # their cells
    cc = at(t, c5('one sits') - 0.1, 0.6) * a
    cl = at(t, c5('one low') - 0.1, 0.6) * a
    dim = 1 - 0.6 * B.q(6, 0.2, 0.8) * (1 - B.q(7, -0.2, 0.8))
    cell(ax, -1 + 0j, zp, cc, GOLD, fill=0.20)
    cell(ax, 1 + 0j, zm, cl * dim, BLUE, fill=0.26)
    # the flip: a copy of the tall cell turns a quarter and shrinks onto the flat one
    u = ease((t - c5('the flip lays')) / 2.3)
    if 0 < u < 1:
        g = zp ** (-u)
        cell(ax, -g, g * zp, cc, WHITE, fill=0.22, lw=2.8, zorder=4)
    fa = at(t, c5('the flip lays') - 0.2, 0.5) * a * (1 - B.q(6, -0.2, 0.5)) + at(t, c7('trading them') - 0.1, 0.5) * a
    pa = at(t, c5('the two horizons'), 0.6) * a
    swing = cmath.exp(1j * math.pi / 2 * (ease((t - tw) / 1.6) - 1))         # each distance, laid along the axis, is stood up as a height
    ra2 = pa * (1 - ease((t - tw - 2.2) / 0.7))
    if ra2 > 0:
        for z_, c_ in ((zp, GOLD), (zm, BLUE)):
            e = z_ * swing
            ax.plot([0, e.real], [0, e.imag], color=c_, lw=4.5, alpha=ra2, zorder=4, solid_capstyle='round')
    if t < B.s(7):
        flip_arrow(ax, zp, zm, fa, rad=-0.42)
        lab(ax, 0.62, 1.32, 'the flip', fa * at(t, c5('the flip lays') + 1.8, 0.4), size=28, ha='left')
    else:
        flip_arrow(ax, zp, zm, fa, rad=-0.45)
        lab(ax, 0.0, 1.21, 'mirror', fa, size=28)
        # the two steps of each cell, both one unit long: the second swings on the circle down to the first and back
        q = at(t, c7('There the two') - 0.1, 0.5) * a * (1 - at(t, c7('trading them') - 0.1, 0.5))
        if q > 0:
            v = 0.5 - 0.5 * math.cos(2 * math.pi * min(1.0, max(0.0, (t - c7('the two steps')) / 2.0)))
            e = cmath.exp(1j * cmath.phase(zm) * (1 - 0.94 * v))
            step(ax, 0j, 1 + 0j, q, WHITE, lw=5)
            step(ax, 0j, e, q, WHITE, lw=5)
        # trading them: the gold cell goes over onto the blue one like a page
        v = keyed(t, [(c7('only mirrors') - 0.5, 0.0), (c7('only mirrors') + 1.0, 1.0)])
        if 0 < v < 1:
            m = lambda z: complex(z.real * math.cos(math.pi * v), z.imag)
            cell(ax, m(-1 + 0j), m(zp), a, WHITE, fill=0.25, lw=3, zorder=4)
        ed = at(t, c7('The edge is') - 0.1, 0.5) * a
        if ed > 0:                                                      # the edge itself, lit from the top down both ways
            f = at(t, c7('The edge is') - 0.1, 1.4)
            for sg in (1, -1):
                th = np.linspace(math.pi / 2, math.pi / 2 - sg * math.pi / 2 * f, 80)
                glow(ax, np.cos(th), np.sin(th), YELLOW, ed, lw=6, r=3, zorder=6)
    # the prime's own grids: rows of the inner one, every fifth of them the outer one
    r6 = B.q(6, 0.0, 0.8) * a * (1 - B.q(7, -0.3, 0.6))
    if r6 > 0:
        dn = at(t, c6("That's the way"), 1.0)
        nrow = 5.2 * ease((t - c6("there's more") - 0.2) / (c6('so every') - c6("there's more") - 0.4))
        for j in range(5):
            f = min(1.0, max(0.0, nrow - j))
            cell(ax, 1 + 0j, 1j / S5, r6 * f * (1 - 0.85 * dn), BLUE, o=1j * j / S5, fill=0.20, lw=1.6)
        cell(ax, 1 + 0j, 1j * S5, r6 * at(t, c6('so every') - 0.5, 0.6), GOLD, fill=0.0, lw=3.4, zorder=4)
        grid(ax, 1, 1j / S5, 0.85 * r6 * (1 - dn), color=BLUE, ms=8 * (1 - 0.4 * dn), xlim=(-2.05, 2.05), ylim=(-0.01, 2.7), below=0.5)
        g5 = r6 * at(t, c6('every fifth') - 0.1, 0.6)
        grid(ax, 1, 1j * S5, g5, color=GOLD, ms=13 * (1 + 0.45 * math.exp(-((t - c6('every fifth') - 0.5) / 0.25) ** 2) + 0.45 * math.exp(-((t - c6('outer grid') - 0.3) / 0.25) ** 2)), xlim=(-2.05, 2.05), ylim=(-0.01, 2.7), below=0.5, zorder=4.4)
        lab(ax, 1.5, 2.03, 'every fifth row', g5 * (1 - at(t, c6("That's the way") - 0.4, 0.4)), GOLD, 26)
        lab(ax, 1.5, 2.03, 'the way down', r6 * at(t, c6("That's the way") + 0.1, 0.5), GOLD, 26)
    # the points
    p1, p2 = (zp * swing, zm * swing) if t < tw + 1.7 else (zp, zm)
    glowdot(ax, p1.real, p1.imag, GOLD, pa, ms=13)
    glowdot(ax, p2.real, p2.imag, BLUE, pa, ms=13)


Z_BALL, R_BALL = complex(0.339757, 1.237399), 1.75                       # where the next section's ball starts; the half circle we send it there on


@lru_cache(maxsize=None)
def ball_start():
    """The unfolded half circle through Z_BALL, going down: its centre, the place on it (u) of Z_BALL, and the last place before it on the bottom arc."""
    c = Z_BALL.real - math.sqrt(R_BALL ** 2 - Z_BALL.imag ** 2)
    u1 = math.atanh((Z_BALL.real - c) / R_BALL)
    us = np.arange(u1 - 0.4, u1 - 6.0, -0.002)
    for u in us:
        w = fold_in(complex(c + R_BALL * math.tanh(u), R_BALL / math.cosh(u)))
        if abs(w) < 1.004:
            return c, u1, float(u), abs(w.real)
    raise ValueError('the ball never leaves the edge')


def ball_at(u):
    w = fold_in(complex(ball_start()[0] + R_BALL * math.tanh(u), R_BALL / math.cosh(u)))
    return abs(w.real), w.imag


def part_bag(fig, t, B):
    """From beat 5 on: the bag stays; the hole is one point of it, comes down an edge and turns the corner; then the bag is opened into its two
    triangles, one is kept, and the point rolls off as the ball of the next section."""
    ax = cam(fig, 8, 4.5, 9, zorder=3)
    c8 = lambda f: cue(B, 8, f)
    s = t - B.s(8)
    open_, tri, one = c8('And the bag') - 0.1, c8('two triangles'), c8('Keep one')
    xs = ball_start()[3]
    lam_end = 2 * S5 * math.sqrt(1 - xs * xs)
    lam = lam_at(t, B) if s < 0.5 else keyed(t, [(c8('comes down') - 0.2, 6.0), (c8('turns the') + 0.1, 2 * S5), (c8('its limit') + 0.5, lam_end)])
    z = fold_in(horizons(lam)[0])
    z = (max(1e-9, abs(z.real)), z.imag)
    land = cue(B, 5, 'Two horizons') + 0.9
    on = at(t, land, 0.4) * (1 - B.q(8, -0.4, 0.5)) + B.q(8, 0.5, 0.5)
    cx, cy, sc, yaw = bag_place(t, B)
    puff, fold, gone = 1 - ease((t - open_) / 1.5), 1 - ease((t - tri) / 1.2), at(t, one, 0.7)
    flat = ease((t - open_) / 1.7)
    dim = 1 - 0.45 * B.q(6, 0.0, 0.8) * (1 - B.q(7, 0.0, 0.8))
    # the ball: off the edge, up, off the sides, and down to where the next section picks it up
    total = B.e(8) + 1.0
    c_, u1, u0, _ = ball_start()
    go = total - 0.05 - (u1 - u0) / 0.85
    rolling = t >= go
    path = hole_path(lam) if on > 0.98 and t < open_ else None
    at_ = bag(ax, lerp(yaw - 2 * math.pi * (yaw > 6.2), 0.0, flat), 0.20 * (1 - flat), cx, cy, lerp(sc, 5.2, flat), fold=fold, puff=puff, back=1 - gone, a=dim,
        focus=(0.25, lerp(1.75, 1.45, flat)), path=path, dots=[] if rolling else [(z[0], z[1], GOLD, 14 + 2 * flat, on)])
    if rolling:
        x, y = ball_at(min(u1, u0 + 0.85 * (t - go)))
        tail = np.array([ball_at(v) for v in np.linspace(max(u0, u0 + 0.85 * (t - go) - 0.35), u0 + 0.85 * (t - go), 16)])
        X, Y = 8.0 + 5.2 * (tail[:, 0] - 0.25), 4.5 + 5.2 * (tail[:, 1] - 1.45)
        col = np.column_stack([np.tile(rgb(GOLD), (15, 1)), np.linspace(0, 0.7, 15) * (1 - at(t, total - 0.7, 0.3))])
        ax.add_collection(LineCollection(np.stack([np.column_stack([X, Y])[:-1], np.column_stack([X, Y])[1:]], 1), colors=col, linewidths=4, zorder=6))
        glowdot(ax, 8.0 + 5.2 * (x - 0.25), 4.5 + 5.2 * (y - 1.45), GOLD, 1.0, ms=16, zorder=7)
    # both horizons fly from their grids to the one point of the bag they share
    v = ease((t - land + 1.2) / 1.2)
    if 0 < v < 1:
        q = at_(z[0], z[1])
        for y0, c, up in ((S5, GOLD, 1.2), (1 / S5, BLUE, -1.0)):
            px, py = 8 + (0 - 0.85) * 9 / 2.95, 4.5 + (y0 - 1.22) * 9 / 2.95
            tr = [(lerp(px, q[0], w), lerp(py, q[1], w) + up * math.sin(math.pi * w)) for w in np.linspace(max(0, v - 0.25), v, 14)]
            ax.plot(*zip(*tr), color=c, lw=3.5, alpha=0.6, zorder=8)
            glowdot(ax, tr[-1][0], tr[-1][1], c, 1.0, ms=15, zorder=8.5)
    r_ = (t - land) / 0.9
    if 0 < r_ < 1:
        q = at_(z[0], z[1])
        ax.plot([q[0]], [q[1]], 'o', ms=16 + 40 * r_, mfc='none', mec=WHITE, mew=2.4, alpha=1 - r_, zorder=8)
    la = at(t, c8('its limit') - 0.6, 0.5) * (1 - at(t, open_ - 0.1, 0.4))
    if la > 0:
        q = at_(1e-9, 1.0)
        txt(ax, q[0] - 3.1, q[1] + 0.02, 'the spin limit', la, size=28, color=YELLOW, ha='center')
        arrow(ax, q[0] - 1.65, q[1] + 0.02, q[0] - 0.2, q[1] + 0.02, la, YELLOW, lw=1.8, head=14)


def hole_path(lam, lam0=6.0):
    """The hole's way on the bag from dial lam0 to dial lam: down the edge x = 0 and along the bottom."""
    if lam > lam0 - 1e-3:
        return None
    ls = np.linspace(lam0, lam, 90)
    zs = [fold_in(horizons(l)[0]) for l in ls]
    x = np.array([max(1e-9, abs(z.real)) for z in zs])
    return x, np.maximum(np.array([z.imag for z in zs]), np.sqrt(1 - x ** 2))


def draw(fig, t, B):
    base = world(fig)
    base.set_zorder(0)
    ov = cam(fig, 8, 4.5, 9, zorder=2)
    top = cam(fig, 8, 4.5, 9, zorder=5)
    heading(top, 'Where the flip lives', B.a(0, 0.8) * (1 - at(t, cue(B, 0, 'Turn it and') - 0.3, 0.8)))
    if t < B.s(4) + 0.2:
        part_grid(fig, t, B, ov)
    if B.s(4) - 0.1 <= t < B.s(5):
        part_sew(fig, t, B, ov)
    if B.s(5) - 0.1 <= t < B.s(8) + 0.4:
        part_hole(fig, t, B, ov)
    if t >= B.s(5):
        part_bag(fig, t, B)
