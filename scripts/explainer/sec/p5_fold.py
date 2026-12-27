"""Folding E eight into gold: why the golden ratio lives in E eight, and what that is good for. A pentagon of lattice points adds up to itself, smaller by the golden
ratio; a lattice cannot shrink for ever, so in the four directions that were folded away the same sum must grow. Two shadows, one lattice: that is the recipe for order with
no period. The viewer should come away knowing why gold must have a mirror image, how a line through a plain grid makes a pattern that no slide carries onto itself and that is
alike at every scale, and that Penrose's tiles are this, with a pentagon deciding which points are kept.

Claims:
- E8's eight directions split in two fours, one golden and one its mirror image -> the chapter before; `Vendor/Nov01/E8Fold.lean golden_split`
- the fold is Moxness's 8 x 8 matrix -> `Vendor/Whole/Nov18/H4Fold/H4Fold.lean foldMat` (`fold_matrix` here, entry by entry); its first four rows at the golden ratio are the
  golden four, at the mirror image (-1/golden ratio) the mirror four -> `fold_real_conj`; the two are at right angles -> computed
- the picture opens in the plane where E8's turn of order thirty goes round by one step; that plane lies in the golden four, so the rose IS the fold seen from one side
  -> computed (the 240 places agree with p4_join's rose to 1e-15); opening the crease is an actual turn of eight-dimensional space toward the mirror four
- no point lost, none on top of another -> `fold_injOn`, `Dec24/PlaneJoins/CascadeCounts.lean fold_keeps_roots`; they land on two copies of 120 points, sizes in the golden
  ratio -> `fold_image`; the 720 edges drawn on each join nearest neighbours; the turn is a rigid turn of four-dimensional space -> computed
- a pentagon of the rose: E8's turn taken six steps at a time, 48 of them -> `E8Fold.lean c6_roots_orbits`; the two neighbours of a corner add up to the corner divided by
  the golden ratio in the golden shadow, and to minus the golden ratio times it in the mirror -> `goldE8_eq`, `goldE8_golden`; the sums of beat 3 are lattice points, not roots
- a lattice has no points as close together as you like -> classical (its shortest vectors have norm 2 here)
- the same five points, in the same order, are a pentagon in one shadow and a star in the other -> computed (Gram matrices)
- the first sum is itself a root, a corner of the smaller solid -> `fold_image` with the sizes; computed for the root drawn
- the squares of the two shadows' lengths add up to the same, 2, for every root -> `H4Fold.lean norm_eq_twisted_trace`; the lengths in the bar are those in four dimensions, and
  the screen says so; "nothing is lost" is said of the two shadows together
- cut and project: grid points in a strip about a line of golden slope, dropped on the line, make long and short steps -> classical; computed (`grid`; the strip has one of its
  two edges, so that every step is a column or a row)
- no slide carries the pattern onto itself, because it would be a grid point on the line (every finite stretch of the pattern does come back) -> the irrationality is `Dec25/PenroseTiles/PenroseTiles.lean five_sq`, the line that never closes is
  `Dec25/HoleQuasicrystal/HoleQuasicrystal.lean never_closes`; the ringed near misses are Fibonacci's (`golden_almost_period`)
- the stretch by the golden ratio squared along the line, with the inverse squeeze across, carries the grid to itself, by the matrix (2 1; 1 1) -> `inflate_eq_sq`,
  `golden_inflation`; in E8 the same step is a boost of the two shadows -> `CascadeCounts.lean fold_step_boost`; a long step becomes two long and a short, a short one of each
  -> computed on every step in sight
- rolled up, the line winds round a doughnut and never closes, coming near every point -> `never_closes`, `fills`; there is a Myers-Perry black hole in six dimensions whose
  horizon turns at two rates in the golden ratio, the same at every golden scale -> `golden_hole`, `golden_every_scale`: a solution of Einstein's equations, and the voice says so;
  the hole with its two rings is schematic, and marked so
- Penrose's tiles: a thick one becomes two thick and a thin, a thin one one of each -> `PenroseTiles.lean inflate` (the counts); the tiles drawn are inflated by the actual rule
  on half tiles -> classical (Penrose, Robinson); whole numbers kept in proportion are both nought -> `no_periodic`, which is about the counts in one period; that a tiling made by
  sliding one patch would need such numbers is classical (every finite patch does come back, without a period); the counts on screen are counted from the tiles drawn
- every corner is a whole-number sum of five steps z^j; the five steps are five roots of E8, a pentagon -> computed: walking along the 5206 edges closes, and the sums taken with
  the five roots are points of E8; the five roots add up to nothing and make one root lattice A4 inside E8, so all 2,665 corners come from that one A4 -> classical; Gram
  determinant 5, computed
- the mirror shadows of the corners fill four pentagons and never leave them -> de Bruijn 1981, classical; computed for the 2665 corners of the patch (the largest reach is
  0.997 of the pentagon); which pentagon is the sum of the five numbers, de Bruijn's index (`Dec26/TwinNode/Shadows.lean`)
- the tiles are made of pieces of a pentagon: two diagonals cut it in three, half a thick tile at each side and half a thin one, larger by the golden ratio, in the middle
  -> classical; the angles are those of the triangles drawn
- the four-dimensional quasicrystal cut from E8 the same way is Elser and Sloane's (1987) -> classical, not said
"""
import collections
from engine import cue as word_at
from kit import *
import p4_join as J

TITLE = 'Folding E eight into gold'
BEATS = [
    "Along the crease, four directions are golden, and four are their mirror image. Fold the mirror four underneath, and keep only the gold.",
    ("Not one of the two hundred and forty points is lost, and no two fall together. They land on the hundred and twenty corners of a solid in "
     "four dimensions, twice: once large, and once smaller by the golden ratio.", 0.2),
    ("Why golden? Take one pentagon of the rose. In a lattice, the sum of two points is a point. So add the two neighbours of this corner. "
     "The sum lies on the corner's own ray, shorter by the golden ratio. It's a corner of the smaller solid.", 0.3),
    "Do it again, and again. The points would crowd in on the centre, and no lattice allows that. So in the four directions we folded away, "
    "something must be growing.",
    ("It is. Over there, the same five points make a star, and the same sum comes out longer, and backwards. For each of the two hundred and forty, square its "
     "two shadows, and they add up to the same. Between the two shadows, nothing is lost.", 0.3),
    ("That is a recipe for order without a period. In small: a plain grid, and a line at the golden slope. Keep the points beside it, and let "
     "them drop onto it. Long steps and short ones, and you can never slide the pattern onto itself: that would take a point of the grid on "
     "the line, and after the first there is none.", 0.2),
    ("Now stretch the grid along the line, and squeeze it across. At one moment, it's the same grid again. And every long step has become two "
     "long and a short, every short step one of each.", 0.6),
    "Roll the grid up, and the line winds round a doughnut for ever. Einstein's equations have a black hole in six dimensions whose horizon "
    "turns just so, at two rates in golden proportion: never the same twice, and alike at every golden scale of time.",
    ("One dimension up, the same rule makes Penrose's tiles. Every thick one splits into two thick and a thin, every thin one into one of each. "
     "A patch that, slid over and over, made the whole pattern, would need whole numbers of both in golden proportion, and there are none.", 0.3),
    ("Walk along the edges, and you only ever take the five steps of a pentagon, forward or back: five of our points. So every corner here is the golden shadow of "
     "a point of E eight. And the mirror shadows, thousands of them? They fill four pentagons, and never leave.", 0.4),
    ("And the tiles themselves are made of pieces of a pentagon.", 0.9),
]


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.12) / d)


def between(t, t0, t1, d=0.5):
    return by(t, t0, d) * (1 - by(t, t1, d))


CREAM = mix(GOLD, WHITE, 0.62)
PALEB = mix(BLUE, WHITE, 0.62)
CX, CY, RR = J.CX, J.CY, 3.35


# --------------------------------------------------------------------------------------------------------------- the fold

def fold_matrix(t):
    """Moxness's folding matrix (H4Fold.lean `foldMat`): at the golden ratio its first four rows are the fold, at the mirror image the part folded away."""
    s = t - 1
    return np.array([[t, 0, 0, 0, s * s, 0, 0, 0], [0, s, 1, 0, 0, -s, 1, 0], [0, 1, 0, s, 0, 1, 0, -s], [0, 0, s, 1, 0, 0, -s, 1],
                     [s * s, 0, 0, 0, t, 0, 0, 0], [0, -s, 1, 0, 0, s, 1, 0], [0, 1, 0, -s, 0, 1, 0, s], [0, 0, -s, 1, 0, 0, s, 1]])


@lru_cache(maxsize=1)
def folded():
    """The 240 roots under the fold and under its mirror, each in a frame whose first two axes are the plane in which E8's turn of order thirty goes round
    by one step (golden) or by seven (mirror). Unit: the rose's outermost ring has radius 1. Returns X, Y (240 x 4), which are on the large
    solid, the turn on the roots as a permutation, and the edges of the solid (pairs of the large copy, pairs of the small)."""
    V, P = J.e8_roots()
    G, H = fold_matrix(PHI)[:4], fold_matrix(1 - PHI)[:4]
    G, H = G / np.linalg.norm(G[0]), H / np.linalg.norm(H[0])
    X, Y = V @ G.T, V @ H.T
    n = np.linalg.norm(X, axis=1)
    big = n > 1
    U = X[big] / n[big][:, None]
    rho = np.array([1, 2.13, 4.71, 9.37])
    pos = U[U @ rho > 0]
    ref = lambda r: np.eye(4) - 2 * np.outer(r, r)
    simple = [r for r in pos if ((np.array([p for p in pos if not np.allclose(p, r)]) @ ref(r)) @ rho > 1e-9).all()]
    W = X / n[:, None]
    C8 = np.eye(8)
    for r in simple:                                              # each mirror of the solid is two mirrors of E8 at once
        for i in np.nonzero(np.abs(W - r).max(1) < 1e-9)[0]:
            C8 = C8 @ (np.eye(8) - np.outer(V[i], V[i]))

    def frame(M, ks):
        w, E = np.linalg.eig(M @ C8 @ M.T)
        rows = []
        for k in ks:
            z = E[:, int(np.argmin(np.abs(np.angle(w) - k * 2 * math.pi / 30)))]
            a = np.real(z) / np.linalg.norm(np.real(z))
            b = np.imag(z) - (np.imag(z) @ a) * a
            rows += [a, b / np.linalg.norm(b)]
        return np.array(rows)
    X, Y = X @ frame(G, (1, 11)).T, Y @ frame(H, (7, 13)).T
    s = np.hypot(X[:, 0], X[:, 1]).max()
    X, Y = X / s, Y / s

    def spin(Z, i, to):
        a = to - math.atan2(Z[i, 1], Z[i, 0])
        Z[:, :2] = Z[:, :2] @ np.array([[math.cos(a), math.sin(a)], [-math.sin(a), math.cos(a)]])
    i = int(np.hypot(X[:, 0], X[:, 1]).argmax())
    spin(X, i, 0.0)                                               # the same picture as p4_join's rose
    top = int(np.argmin(np.hypot(X[:, 0] - math.cos(math.radians(84)), X[:, 1] - math.sin(math.radians(84)))))
    spin(Y, top, math.pi / 2)
    turn = np.argmin(np.abs((V @ C8.T)[:, None] - V[None]).sum(2), axis=1)
    N = X @ X.T
    r2 = (X[big] ** 2).sum(1)[0]
    near = np.abs(N - np.where(big, r2, r2 / PHI ** 2)[:, None] * PHI / 2) < 1e-6
    e1 = np.argwhere(np.triu(near & big[:, None] & big[None]))
    e2 = np.argwhere(np.triu(near & ~big[:, None] & ~big[None]))
    d = np.abs(V @ V.T - 1) < 1e-9
    return X, Y, big, turn, e1, e2, np.argwhere(np.triu(d)), top


def fifth(i, k):
    """The point k fifths of a turn (six steps each) on from the point i."""
    turn = folded()[3]
    for _ in range(6 * (k % 5)):
        i = turn[i]
    return int(i)


def rot4(a, b):
    """Turn the first axis into the third by a and the second into the fourth by b."""
    M = np.eye(4)
    c, s, d, e = math.cos(a), math.sin(a), math.cos(b), math.sin(b)
    M[0, 0], M[0, 2], M[2, 0], M[2, 2] = c, s, -s, c
    M[1, 1], M[1, 3], M[3, 1], M[3, 3] = d, e, -e, d
    return M


def turned(xy, th):
    c, s = math.cos(th), math.sin(th)
    return np.column_stack([xy[:, 0] * c - xy[:, 1] * s, xy[:, 0] * s + xy[:, 1] * c])


def hinge(ax, cx, cy, u, a, s=1.0):
    """A sheet with a crease, seen from a little above: the gold half stays, the blue half folds under as u goes from 0 to 1."""
    if a <= 0:
        return
    S = Scene3(rot3(0.0, 0.62), cx, cy, s)
    d = 1.15
    g = np.array([[0, 0, -d], [1.7, 0, -d], [1.7, 0, d], [0, 0, d]])
    th = math.pi * 0.985 * u
    b = np.array([[0, 0, -d], [-1.7 * math.cos(th), -1.7 * math.sin(th), -d], [-1.7 * math.cos(th), -1.7 * math.sin(th), d], [0, 0, d]])
    for q, col, z, al in ((b, BLUE, 3, 0.7), (g, GOLD, 4, 0.92)):
        p = S.project(q)
        ax.add_patch(mp.Polygon(p[:, :2], closed=True, fc=mix(col, BG, 0.25), ec=col, lw=2, alpha=al * a, zorder=z))
    p = S.project(np.array([[0, 0, -d], [0, 0, d]]))
    ax.plot(p[:, 0], p[:, 1], color=WHITE, lw=3, alpha=a, zorder=5)
    return S


def lines(ax, xy, pairs, color, lw, a, zorder=2, shade=None):
    if a <= 0.004 or len(pairs) == 0:
        return
    seg = np.stack([xy[pairs[:, 0]], xy[pairs[:, 1]]], 1)
    if shade is None:
        ax.add_collection(LineCollection(seg, colors=color, linewidths=lw, alpha=min(1, a), zorder=zorder))
        return
    z = (shade[pairs[:, 0]] + shade[pairs[:, 1]]) / 2
    f = np.clip((z + 1.1) / 2.2, 0, 1)
    c = np.ones((len(pairs), 4))
    c[:, :3] = rgb(color) * (0.35 + 0.65 * f)[:, None]
    c[:, 3] = min(1, a) * (0.12 + 0.88 * f ** 1.5)
    o = np.argsort(z)
    ax.add_collection(LineCollection(seg[o], colors=c[o], linewidths=(lw * (0.5 + 0.9 * f))[o], zorder=zorder, capstyle='round'))


def opening(ax, t, B):
    """Beats 0 and 1: the crease, the fold, the two solids."""
    if t > B.s(2) + 0.05:
        return
    X, Y, big, turn, e1, e2, links, top = folded()
    o = np.array([CX, CY])
    up = keyed(t, [(0.7, 0.0), (cue(B, 0, 'directions'), 0.50), (cue(B, 0, 'Fold the mirror'), 0.80), (cue(B, 0, 'and keep') + 0.6, 0.0)])
    if t < B.s(1) + 0.02:
        k = min(1.0, up / 0.78)
        R0 = RR * (1 - 0.12 * k)
        xy = o + R0 * (math.cos(up) * X[:, :2] + math.sin(up) * Y[:, :2])
        lines(ax, xy, links, TEAL, 0.35, 0.16 - 0.09 * k)
        ax.scatter(xy[:, 0], xy[:, 1], s=34, color=GOLD, alpha=0.95, lw=0, zorder=3)
        sh = R0 * math.sin(up) * Y[:, :2]
        if up > 0.01:                                             # what the mirror four add to each point's place
            xg = xy - sh
            ax.add_collection(LineCollection(np.stack([xg, xy], 1), colors=BLUE, linewidths=1.3, alpha=0.65 * k, zorder=2.5))
        h = by(t, cue(B, 0, 'crease'), 0.7) * (1 - by(t, B.s(1) - 0.7, 0.6))
        f = ease((t - cue(B, 0, 'Fold the mirror') + 0.1) / (cue(B, 0, 'and keep') + 0.6 - cue(B, 0, 'Fold the mirror')))
        hinge(ax, 2.45, 5.2, f, h, 1.0)
        txt(ax, 3.3, 3.85, 'golden', h * by(t, cue(B, 0, 'golden, and')), size=28, color=GOLD, ha='center')
        txt(ax, 1.6, 3.85, 'mirror', h * by(t, cue(B, 0, 'four are')) * (1 - by(t, cue(B, 0, 'Fold the mirror'), 0.3)), size=28, color=BLUE, ha='center')
        return
    u = t - B.s(1)
    L = B.e(1) - B.s(1)
    go = lambda x: math.pi * ease(x) if x < 1 else math.pi
    a, b = go((u - 0.1) / (L - 0.5)), go((u - 0.7) / (L - 1.1))
    M = rot4(a, b)
    Z = X @ M.T
    sc = RR * keyed(t, [(B.s(1), 1.0), (B.s(1) + 2.0, 0.93), (B.e(1) - 1.8, 0.93), (B.e(1) - 0.3, 1.0)])
    out = by(t, B.s(1) + 0.2, 1.2) * (1 - by(t, B.e(1) - 1.4, 1.1))
    c_large, c_small, c_gold = cue(B, 1, 'once large'), cue(B, 1, 'once smaller'), cue(B, 1, 'the golden ratio')
    kk = 1 + (PHI - 1) * ease((t - c_gold + 0.25) / 1.0) * (1 - ease((t - c_gold - 1.35) / 0.9))
    f = np.where(big, 1.0, kk)[:, None]
    o = o + np.array([1.5 * ease((u - 1.0) / 2.5) * (1 - ease((t - B.e(1) + 2.0) / 1.7)), 0.0])
    xy = o + sc * Z[:, :2] * f
    d = Z[:, 2] * f[:, 0]
    lines(ax, xy, links, TEAL, 0.35, 0.16 * (1 - out))
    hi1, hi2 = between(t, c_large, c_small + 0.0), by(t, c_small, 0.5) * out
    lines(ax, xy, e1, GOLD, 1.5, out * (0.62 + 0.38 * hi1 - 0.36 * hi2), shade=d)
    lines(ax, xy, e2, CREAM, 1.5, out * (0.62 - 0.40 * hi1 + 0.38 * hi2), zorder=2.4, shade=d)
    al = 0.95 - 0.55 * out * np.clip(0.5 - d / 2.2, 0, 1)
    for m, col, z in ((big, GOLD, 3), (~big, mix(GOLD, CREAM, out), 3.2)):
        c = np.ones((int(m.sum()), 4))
        c[:, :3] = rgb(col)
        c[:, 3] = al[m]
        ax.scatter(xy[m, 0], xy[m, 1], s=(34 + 14 * out * np.clip(d[m], -1, 1)), c=c, lw=0, zorder=z)
    e = 1 - by(t, B.e(1) - 1.5, 0.6)
    txt(ax, 0.7, 5.3, 'a hundred and twenty', by(t, c_large) * e, size=27, color=GOLD)
    txt(ax, 0.7, 4.65, 'and a hundred and twenty', by(t, c_small) * e, size=27, color=CREAM)
    txt(ax, 0.7, 4.0, 'golden ratio', by(t, c_gold) * e, size=27, color=WHITE)



def ray_to(ax, x0, y0, x1, y1, a, color, lw=3.0, head=18, zorder=6):
    arrow(ax, x0, y0, x1, y1, a, color=color, lw=lw, head=head, zorder=zorder)


def five(i, side):
    """The five points of the pentagon through the root i, as unit complex numbers times their distance: on the golden side a pentagon, on the mirror side a star."""
    Z = folded()[side]
    q = [fifth(i, k) for k in range(5)]
    return Z[q, 0] + 1j * Z[q, 1]


def closed(ax, z, color, a, lw=2.6, zorder=4, glowing=True):
    z = np.append(z, z[0])
    if glowing:
        glow(ax, z.real, z.imag, color, a, lw=lw, r=2, zorder=zorder)
    elif a > 0:
        ax.plot(z.real, z.imag, color=color, lw=lw, alpha=a, zorder=zorder)


def add_up(ax, c, z, u, a, color, pale, own=True, lw=3.4):
    """The two neighbours of the first corner z[0] added tip to tail, about the centre c; u from 0 to 1. Their sum is on the first corner's ray."""
    if a <= 0 or u <= 0:
        return
    p, q = z[1], z[4]
    f1, f2, f3 = ease(u / 0.28), ease((u - 0.34) / 0.30), ease((u - 0.68) / 0.30)
    if own:
        ax.plot([c.real, (c + z[0]).real], [c.imag, (c + z[0]).imag], color=color, lw=1.6, ls=(0, (4, 4)), alpha=0.8 * a, zorder=4)
    for w in (p, q):
        ray_to(ax, c.real, c.imag, (c + f1 * w).real, (c + f1 * w).imag, a * (1 - 0.45 * f3), WHITE, lw=2.6)
    if f2 > 0:
        m = c + f2 * p
        ray_to(ax, m.real, m.imag, (m + q).real, (m + q).imag, a * (1 - 0.45 * f3) * min(1, 4 * f2), pale, lw=2.6)
    if f3 > 0:
        e = c + f3 * (p + q)
        ray_to(ax, c.real, c.imag, e.real, e.imag, a, color, lw=lw + 1.6, head=26, zorder=8)
        if f3 > 0.95:
            glowdot(ax, (c + p + q).real, (c + p + q).imag, color, a, ms=11, zorder=9)


def pentagon_sum(ax, t, B):
    """Beats 2 to 4: the pentagon, its sums, and the star in the mirror."""
    if t <= B.s(2) + 0.05 or t > B.s(5) + 2.4:
        return
    X, Y, big, turn, e1, e2, links, top = folded()
    c_pen, c_lat, c_add, c_sum, c_short = (cue(B, 2, f) for f in ('Take one pentagon', 'In a lattice', 'So add', 'The sum lies', 'shorter by'))
    c_do, c_crowd, c_no, c_four, c_grow = (cue(B, 3, f) for f in ('Do it again', 'The points would', 'and no lattice', 'So in the four', 'something must'))
    c_star, c_same, c_long, c_each, c_sq, c_add2, c_none = (cue(B, 4, f) for f in ('the same five', 'and the same sum', 'comes out longer', 'For each', 'square its', 'and they add', 'Between the two'))
    side = ease((t - c_four) / 1.3)                               # the golden picture moves over, the mirror one appears
    cx, R = lerp(CX, 3.75, side), lerp(RR, 2.75, side)
    c = complex(cx, CY)
    tw = math.radians(6) * ease((t - B.s(2)) / 1.4)
    all_ = ease((t - c_each + 0.5) / 0.9)                          # the whole set comes back on both sides
    dim = 1 - 0.80 * by(t, c_pen, 0.8) * (1 - all_)
    gone = ease((t - B.s(5) - 0.1) / 1.6)                          # flattening onto the two axes of the toy
    # the whole golden shadow
    g = turned(X[:, :2], tw)
    al = math.atan2(1, PHI)
    ug, ub = np.array([math.cos(al), math.sin(al)]), np.array([-math.sin(al), math.cos(al)])
    flat = lambda q, w, c0: (1 - gone) * (c0 + q) + gone * (np.array([8.0, 4.4]) + np.outer(q @ w, w) * 1.6)
    xy = flat(R * g, ug, np.array([cx, CY]))
    last = 1 - ease((t - B.s(5) - 1.2) / 1.0)
    lines(ax, xy, links, TEAL, 0.35, 0.16 * dim * (1 - by(t, B.s(5), 0.8)))
    sep = by(t, B.s(2) + 0.4, 1.0)
    for m, col in ((big, GOLD), (~big, mix(GOLD, CREAM, sep))):
        ax.scatter(xy[m, 0], xy[m, 1], s=34 * (R / RR) ** 1.3, color=col, alpha=0.95 * dim * last, lw=0, zorder=3)
    sm = between(t, cue(B, 2, 'a corner of the smaller'), c_do + 0.1, 0.5)          # the smaller solid, where the sum has landed
    if sm > 0:
        lines(ax, xy, e2, CREAM, 1.1, 0.42 * sm)
        ax.scatter(xy[~big, 0], xy[~big, 1], s=40, color=CREAM, alpha=0.95 * sm, lw=0, zorder=3.5)
    z = five(top, 0) * R * np.exp(1j * tw)
    pa = by(t, c_pen, 0.8) * (1 - by(t, c_each - 0.3, 0.7))
    # beat 2 and the first sum of beat 3
    k = max(0.0, (t - c_do + 0.2) / 0.62) if t > c_do - 0.2 else 0.0
    if pa > 0:
        zz = c + z
        n = max(2, int(200 * ease((t - c_pen + 0.1) / 1.2)))
        px, py = resample(np.append(zz, zz[0]).real, np.append(zz, zz[0]).imag, 200)
        glow(ax, px[:n], py[:n], GOLD, pa, lw=2.8, r=2, zorder=4)
        for q in range(5):
            glowdot(ax, zz[q].real, zz[q].imag, GOLD, pa * by(t, c_pen + 0.2 * q, 0.4), ms=11 if q else 14, zorder=6)
        su = (t - c_add) / (c_short - c_add + 0.3) if t < c_do else 1.0
        wh = 1 - ease((t - c_do) / 0.8) if t < c_same - 0.3 else 0.0
        add_up(ax, c, z, su, pa * wh, GOLD, CREAM)
        if t > c_same - 0.3:
            add_up(ax, c, z, (t - c_same + 0.2) / 1.7, pa * by(t, c_same, 0.4), GOLD, CREAM)
    for q, (i, j, m) in enumerate(sums()):                        # a point plus a point, three times
        t0 = c_lat + 0.75 * q
        w = between(t, t0, t0 + 1.15, 0.35)
        if w > 0:
            u_, v_, s_ = R * g[i], R * g[j], R * g[m]
            f1, f2 = ease((t - t0 + 0.1) / 0.35), ease((t - t0 - 0.25) / 0.35)
            ray_to(ax, cx, CY, cx + f1 * u_[0], CY + f1 * u_[1], w, WHITE, lw=2.4)
            if f2 > 0:
                ray_to(ax, cx + u_[0], CY + u_[1], cx + u_[0] + f2 * v_[0], CY + u_[1] + f2 * v_[1], w, CREAM, lw=2.4)
                ax.plot([cx, cx + v_[0]], [CY, CY + v_[1]], color=CREAM, lw=1.2, ls=(0, (3, 4)), alpha=0.7 * w, zorder=5)
            glowdot(ax, cx + s_[0], CY + s_[1], GREEN, w * ease((t - t0 - 0.5) / 0.25), ms=13, zorder=9)
    r1 = by(t, c_short - 0.1, 0.7) * (1 - by(t, c_do, 0.6))
    if r1 > 0:                                                    # the ray and the sum side by side
        for x, h, col in ((12.35, R, GOLD), (13.0, R / PHI, CREAM)):
            ax.plot([x, x], [CY, CY + h * r1], color=col, lw=9, solid_capstyle='butt', alpha=r1, zorder=5)
            ax.plot([CX, x], [CY + h, CY + h], color=GREY, lw=1.2, ls=(0, (2, 4)), alpha=0.7 * r1, zorder=2)
        ax.plot([CX, 13.3], [CY, CY], color=GREY, lw=1.2, ls=(0, (2, 4)), alpha=0.7 * r1, zorder=2)
        txt(ax, 12.67, CY - 0.5, 'golden ratio', r1, size=28, color=WHITE, ha='center')
    # again and again
    if k > 0 and t < c_same:
        fade_ = 1 - by(t, B.s(4) + 0.1, 0.7)
        for j in range(1, 13):
            f = ease(k - (j - 1) if j < 4 else (k - 3) * 1.6 - (j - 4) + 0)
            if f <= 0:
                break
            w = c + z * PHI ** -(j - 1) * lerp(1.0, 1 / PHI, f)
            closed(ax, w, mix(GOLD, CREAM, min(1, j / 5)), pa * fade_ * (0.9 if j < 7 else 0.6), lw=max(0.8, 2.4 * PHI ** (-0.35 * j)), glowing=j < 4)
            for v in w:
                ax.plot([v.real], [v.imag], 'o', ms=max(2.2, 9 * PHI ** (-0.4 * j)), color=CREAM, alpha=pa * fade_ * min(1, 3 * f), mec='none', zorder=7)
        cr = between(t, c_crowd, c_four - 0.1, 0.5)
        if cr > 0:
            for q in range(3):
                ax.add_patch(mp.Circle((c.real, c.imag), 0.28 + 0.16 * q + 0.06 * math.sin(7 * t), fc='none', ec=RED, lw=2.2 - 0.5 * q, alpha=cr * (0.9 - 0.25 * q), zorder=8))
    # the mirror side
    if side > 0:
        c2 = complex(12.25, CY)
        y2 = flat(R * Y[:, :2], ub, np.array([12.25, CY]))
        ma = ease((t - c_four - 0.5) / 0.9)
        lines(ax, y2, links, BLUE, 0.35, 0.14 * dim * ma * (1 - by(t, B.s(5), 0.8)))
        for m, col in ((big, BLUE), (~big, PALEB)):
            ax.scatter(y2[m, 0], y2[m, 1], s=30, color=col, alpha=0.95 * dim * ma * last, lw=0, zorder=3)
        zs = five(top, 1) * R
        # the same sums, growing: each is minus the golden ratio times the last
        gr = (t - c_grow + 0.15) / 0.55
        if gr > 0 and t < B.s(4) + 0.9:
            fo = 1 - by(t, B.s(4) + 0.15, 0.6)
            for j in range(0, 7):
                f = ease(gr - j + 1) if j else 1.0
                if f <= 0:
                    break
                w = c2 + zs * (-1) ** j * PHI ** (j - 1 + f if j else 0)
                w = np.append(w, w[0])
                for wd, al_ in (((9, 0.10), (2.4, 0.9)) if j < 3 else ((2.0, 0.8),)):
                    ln, = ax.plot(w.real, w.imag, color=BLUE, lw=wd, alpha=al_ * ma * fo, zorder=4)
                    ln.set_clip_path(mp.Rectangle((7.5, 1.5), 8.5, 7.5, transform=ax.transData))
        sa = by(t, c_star - 0.3, 0.6) * (1 - by(t, c_each - 0.3, 0.7))
        if sa > 0:
            w = c2 + zs
            closed(ax, w, BLUE, sa, lw=2.8)
            for q in range(5):
                on = between(t, c_star + 0.28 * q, c_star + 0.28 * q + 0.35, 0.25)
                glowdot(ax, w[q].real, w[q].imag, BLUE, sa, ms=(11 if q else 14) + 9 * on, zorder=6)
                glowdot(ax, (c + z[q]).real, (c + z[q]).imag, GOLD, sa * on, ms=20, zorder=6)
            add_up(ax, c2, zs, (t - c_same + 0.2) / 1.7, sa * by(t, c_same, 0.4), BLUE, PALEB)
        la = ma * (1 - by(t, B.s(5) - 0.1, 0.5))
        txt(ax, cx, 0.98, 'golden shadow', la, size=26, color=GOLD, ha='center')
        txt(ax, c2.real, 0.98, 'mirror shadow', la, size=26, color=BLUE, ha='center')
    # the two squares
    sq = by(t, c_sq - 0.2, 0.7) * (1 - by(t, B.s(5) - 0.1, 0.5))
    pick = by(t, c_each, 0.5) * (1 - by(t, B.s(5) - 0.1, 0.5))
    if pick > 0:
        n0 = (t - c_each) / 0.62
        order = pick_order()
        i, j = order[int(max(0, n0)) % 240], order[(int(max(0, n0)) + 1) % 240]
        w = ease((n0 % 1.0 - 0.62) / 0.38)
        for Z_, c0, col, th in ((X, c, GOLD, tw), (Y, complex(12.25, CY), BLUE, 0.0)):
            p = turned(R * Z_[[i, j], :2], th)
            q = p[0] + (p[1] - p[0]) * w
            ax.plot([c0.real, c0.real + q[0]], [c0.imag, c0.imag + q[1]], color=col, lw=3, alpha=pick, zorder=6)
            glowdot(ax, c0.real + q[0], c0.imag + q[1], WHITE, pick, ms=12, zorder=8)
        gi, gj = (X[i] ** 2).sum(), (X[j] ** 2).sum()
        hi, hj = (Y[i] ** 2).sum(), (Y[j] ** 2).sum()
        tot = gi + hi
        H, y0 = 5.2, 1.75
        g_ = H * lerp(gi, gj, w) / tot
        both = by(t, c_add2 - 0.1, 0.5)
        ax.add_patch(mp.Rectangle((7.62, y0), 0.76, g_ * sq, fc=GOLD, ec='none', alpha=0.95 * sq, zorder=5))
        ax.add_patch(mp.Rectangle((7.62, y0 + g_ * sq), 0.76, (H - g_) * sq, fc=BLUE, ec='none', alpha=0.95 * sq, zorder=5))
        ax.plot([7.25, 8.75], [y0 + H, y0 + H], color=WHITE, lw=3, alpha=both * sq, zorder=6)
        ax.plot([7.25, 8.75], [y0, y0], color=WHITE, lw=3, alpha=both * sq, zorder=6)
        txt(ax, 8.0, y0 - 0.42, 'in four dimensions', sq, size=22, color=GREY, ha='center')
        txt(ax, 8.0, y0 + H + 0.42, 'always the same', both * sq, size=26, color=WHITE, ha='center')


@lru_cache(maxsize=1)
def sums():
    """Three pairs of roots whose sum is a root, well spread over the rose."""
    V, _ = J.e8_roots()
    X = folded()[0]
    r = np.hypot(X[:, 0], X[:, 1])
    out = []
    for lo, hi, a0 in ((0.45, 0.70, 25), (0.55, 0.85, 200), (0.4, 0.7, 300)):
        best = None
        for i in np.nonzero((r > lo) & (r < hi) & (np.abs((np.degrees(np.arctan2(X[:, 1], X[:, 0])) - a0 + 180) % 360 - 180) < 12))[0]:
            for j in np.nonzero(np.abs(V @ V[i] + 1) < 1e-9)[0]:
                m = int(np.argmin(np.abs(V - V[i] - V[j]).sum(1)))
                k = abs(r[m] - 0.8) + abs(r[j] - 0.6)
                if best is None or k < best[0]:
                    best = (k, int(i), int(j), m)
        out.append(best[1:])
    return out


@lru_cache(maxsize=1)
def pick_order():
    """An order of the 240 roots that goes from the large solid to the small and back, round the rings."""
    X, Y, big = folded()[:3]
    ang = np.round(np.degrees(np.arctan2(X[:, 1], X[:, 0])) % 360, 3)
    rad = np.hypot(X[:, 0], X[:, 1])
    a = [i for i in np.lexsort((ang, -rad)) if big[i]]
    b = [i for i in np.lexsort((ang, -rad)) if not big[i]]
    a, b = [a[(37 * k) % 120] for k in range(120)], [b[(23 * k + 7) % 120] for k in range(120)]
    return [v for p in zip(a, b) for v in p]


# --------------------------------------------------------------------------------------------------- the grid and the golden line

AL = math.atan2(1, PHI)
UP, UQ = np.array([math.cos(AL), math.sin(AL)]), np.array([-math.sin(AL), math.cos(AL)])       # along the line, and across it
LO, HI = -math.sin(AL), math.cos(AL)                                                            # the strip: as wide as one square, seen along the line
LONG, SHORT = GOLD, TEAL
CELL = 3.9


@lru_cache(maxsize=1)
def grid(m=46, n=30):
    """The whole-number grid (columns -m..m, rows -n..n), and the points of it in the strip, in order along the line."""
    a, b = np.meshgrid(np.arange(-m, m + 1), np.arange(-n, n + 1), indexing='ij')
    P = np.column_stack([a.ravel(), b.ravel()]).astype(float)
    h = P @ UQ
    K = P[in_strip(h)]
    K = K[np.argsort(K @ UP)]
    return P, K


def stretch(s):
    """The flow that stretches along the line and squeezes across it; at s = 1 it is the whole-number matrix (2 1; 1 1), the tiles' own rule."""
    k = PHI ** (2 * s)
    return k * np.outer(UP, UP) + np.outer(UQ, UQ) / k


def in_strip(h):
    """The strip has its lower edge and not its upper one, so that every step along it is one column or one row."""
    return (h > LO - 1e-9) & (h < HI - 1e-9)


def toy(ax, t, B):
    """Beats 5 and 6: cut and project, in the plane; and the stretch that gives the grid back."""
    if t < B.s(5) or t > B.s(7) + 0.02:
        return
    c_grid, c_line, c_keep, c_drop, c_long, c_short, c_no, c_need, c_first = (cue(B, 5, f) for f in (
        'a plain grid', 'and a line', 'Keep the points', 'and let them drop', 'Long steps', 'and short ones', 'and you can never', 'that would take', 'and after the first'))
    c_str, c_sq, c_mom, c_ev, c_two, c_sh, c_one = (cue(B, 6, f) for f in ('stretch the grid', 'and squeeze', 'At one moment', 'And every long', 'two long', 'every short', 'one of each'))
    P, K = grid()
    mv = ease((t - B.e(6) + 1.0) / 1.05)
    O = np.array([lerp(8.0, 8 - CELL / 2, mv), lerp(4.4, 4.55 - CELL / 2, mv)])
    g = keyed(t, [(c_line, 1.02), (c_drop + 0.4, 1.32), (c_no - 0.2, 1.32), (c_need + 0.9, 0.47), (B.e(5) - 0.7, 0.47), (c_str, 1.02), (c_ev - 0.3, 1.02), (c_ev + 0.7, 1.45), (B.e(6) - 1.0, 1.45), (B.s(7) + 0.05, CELL)])
    s = ease((t - c_str + 0.1) / (c_mom - c_str + 0.35))
    M = stretch(s)
    end = 1 - by(t, B.e(6) - 1.0, 0.6)
    a = ease((t - c_grid + 0.5) / 1.1)
    la = 0.42 * ease((t - B.s(5) - 1.0) / 0.9) + 0.58 * ease((t - c_line + 0.5) / 0.9)
    L = 12.0
    # the strip
    st = by(t, c_keep, 0.8)
    q = np.array([-L * UP + LO * g * UQ, L * UP + LO * g * UQ, L * UP + HI * g * UQ, -L * UP + HI * g * UQ]) + O
    ax.add_patch(mp.Polygon(q, closed=True, fc=GOLD, ec='none', alpha=0.13 * st * end, zorder=1))
    # the line, and the direction that is forgotten
    ax.plot([O[0] - L * la * UP[0], O[0] + L * la * UP[0]], [O[1] - L * la * UP[1], O[1] + L * la * UP[1]], color=GOLD, lw=2.6, alpha=min(1, 2.2 * la), zorder=3)
    ax.plot([O[0] - 5 * la * UQ[0], O[0] + 5 * la * UQ[0]], [O[1] - 5 * la * UQ[1], O[1] + 5 * la * UQ[1]], color=BLUE, lw=2.2, alpha=min(1, 2.2 * la) * (1 - by(t, c_keep, 0.8)), zorder=3)
    # the grid
    W = P @ M.T
    xy = O + g * W
    see = (np.abs(xy[:, 0] - 8) < 8.4) & (np.abs(xy[:, 1] - 4.5) < 4.9)
    xy, W = xy[see], W[see]
    h, r = W @ UQ, np.hypot(xy[:, 0] - 8, xy[:, 1] - 4.4)
    ins = in_strip(h)
    ap = a * np.clip((a * 12 - r) / 2.0, 0, 1)
    c = np.tile(np.append(rgb(WHITE), 1.0), (len(xy), 1))
    c[:, 3] = ap * lerp(0.75, lerp(0.32, 0.8, by(t, c_str - 0.2, 0.6) * (1 - by(t, c_ev - 0.2, 0.6))), st)
    if st > 0:
        c[ins, :3] = rgb(WHITE) * (1 - st) + rgb(GOLD) * st
        c[ins, 3] = ap[ins]
    ax.scatter(xy[:, 0], xy[:, 1], s=(26 + 26 * ins * st) * min(1.7, (g / 1.02)) ** 1.3, c=c, lw=0, zorder=5)
    # where the grid was: it leaves its rings, and at one moment sits in them again
    rg = by(t, c_str - 0.3, 0.6) * (1 - by(t, c_ev - 0.2, 0.6))
    if rg > 0:
        R0 = O + g * P
        R0 = R0[(np.abs(R0[:, 0] - 8) < 8.3) & (np.abs(R0[:, 1] - 4.5) < 4.7)]
        land = between(t, c_mom + 0.1, c_mom + 1.1, 0.4)
        ax.scatter(R0[:, 0], R0[:, 1], s=95 + 80 * land, facecolors='none', edgecolors=mix(GREY, WHITE, land), linewidths=1.3 + 1.2 * land, alpha=rg * (0.55 + 0.45 * land), zorder=4)
    for t0, u_, sg_, col in ((c_str, UP, 1, GOLD), (c_sq, UQ, -1, BLUE)):
        w = between(t, t0, c_mom - 0.3, 0.4)
        if w > 0:
            f = 0.5 * math.sin(math.pi * min(1.0, (t - t0) / 2.0))
            for d_ in (1, -1):
                m_ = O + d_ * (3.0 + sg_ * f) * u_ + (d_ * 1.65 * UQ if sg_ > 0 else 0)
                e_ = m_ + d_ * sg_ * 1.15 * u_
                ray_to(ax, m_[0], m_[1], e_[0], e_[1], w, col, lw=7, head=34, zorder=10)
    # what falls on the line
    dr = ease((t - c_drop + 0.1) / 1.0)
    if dr > 0:
        ha = xy[ins]
        f = O + g * np.outer(W[ins] @ UP, UP)
        e = ha + (f - ha) * dr
        ax.add_collection(LineCollection(np.stack([ha, e], 1), colors=BLUE, linewidths=2.0, alpha=0.75 * end * lerp(1, 0.55, by(t, c_no, 1.0)), zorder=4))
        ax.scatter(e[:, 0], e[:, 1], s=30 * (g / 1.02) ** 1.3, color=WHITE, alpha=end, lw=0, zorder=7)
    # long and short
    seg = lambda A, C, off: np.stack([O + g * np.outer(A @ UP, UP) + off * UQ, O + g * np.outer(C @ UP, UP) + off * UQ], 1)
    A, C = K[:-1], K[1:]
    long_ = np.abs((C - A) @ np.array([1.0, 0.0]) - 1) < 1e-9
    lg, sh = by(t, c_long, 0.5), by(t, c_short, 0.5)
    base = (1 - by(t, c_str - 0.2, 0.5)) if t < c_mom + 0.1 else by(t, c_mom + 0.25, 0.7)
    mid = np.abs((A + C) @ UP / 2 * g) < 9.6
    for m, col, al in ((long_, LONG, lg), (~long_, SHORT, sh)):
        if al * base > 0:
            ax.add_collection(LineCollection(seg(A[m & mid], C[m & mid], 0), colors=col, linewidths=8 * (g / 1.02) ** 0.6, alpha=al * base * end, zorder=6, capstyle='butt'))
    dimo = 1 - 0.55 * by(t, c_ev, 0.6)
    # the old steps, stretching
    old = by(t, c_str - 0.3, 0.5)
    if t > c_str - 0.4:
        m1 = np.abs((A + C) @ M.T @ UP / 2 * g) < 10
        A1, C1 = A @ M.T, C @ M.T
        for m, col in ((long_, LONG), (~long_, SHORT)):
            S_ = seg(A1[m & m1], C1[m & m1], -0.40 * by(t, c_mom, 0.6))
            d = (S_[:, 1] - S_[:, 0]) / np.linalg.norm(S_[:, 1] - S_[:, 0], axis=1)[:, None] * 0.045
            S_ = np.stack([S_[:, 0] + d, S_[:, 1] - d], 1)
            ax.add_collection(LineCollection(S_, colors=col, linewidths=8, alpha=old * end * (0.95 - 0.25 * by(t, c_mom, 0.6)) * dimo, zorder=6.5, capstyle='butt'))
        # one long, one short: what they have become
        for want, t0, t1, col in ((True, c_ev, c_sh, LONG), (False, c_sh, B.e(6) - 0.5, SHORT)):
            w = between(t, t0, t1, 0.4)
            if w <= 0:
                continue
            k = pick_step(want)
            a0, a1 = A1[k] @ UP, C1[k] @ UP
            inside = [j for j in range(len(A)) if A[j] @ UP > a0 - 1e-6 and C[j] @ UP < a1 + 1e-6]
            tt = c_two if want else c_one
            p0, p1 = O + g * a0 * UP - 0.40 * UQ, O + g * a1 * UP - 0.40 * UQ
            ax.plot([p0[0], p1[0]], [p0[1], p1[1]], color=col, lw=15, alpha=w, solid_capstyle='butt', zorder=7)
            for v in (a0, a1):
                p = O + g * v * UP
                ax.plot([p[0] - 0.55 * UQ[0], p[0] + 0.5 * UQ[0]], [p[1] - 0.55 * UQ[1], p[1] + 0.5 * UQ[1]], color=WHITE, lw=2.0, alpha=w, zorder=9)
            for n_, j in enumerate(inside):
                f = by(t, tt - 0.1 + 0.32 * n_, 0.3) * w
                if f > 0:
                    sg = seg(A[j:j + 1], C[j:j + 1], 0)[0]
                    d = (sg[1] - sg[0]) / np.linalg.norm(sg[1] - sg[0]) * 0.05
                    ax.plot([sg[0, 0] + d[0], sg[1, 0] - d[0]], [sg[0, 1] + d[1], sg[1, 1] - d[1]], color=LONG if long_[j] else SHORT, lw=17, alpha=f, solid_capstyle='butt', zorder=8)
    # the first point, and the near misses
    fi = by(t, c_first, 0.5) * (1 - by(t, B.e(5) - 0.7, 0.5))
    if fi > 0:
        ax.add_patch(mp.Circle(O, 0.30, fc='none', ec=GREEN, lw=3.4, alpha=fi, zorder=9))
    miss = [(1, 1), (2, 1), (3, 2), (5, 3), (8, 5), (13, 8)]
    for k, m in enumerate(miss):
        w = by(t, c_need + 0.22 * k, 0.35) * (1 - by(t, B.e(5) - 0.7, 0.5))
        if w > 0:
            p = O + g * np.array(m, float)
            ax.add_patch(mp.Circle(p, 0.24, fc='none', ec=RED, lw=2.6, alpha=w, zorder=9))
    # labels
    lb = (1 - by(t, c_no - 0.2, 0.5))
    txt(ax, 0.75, 7.55, 'long', lg * lb, size=30, color=LONG)
    txt(ax, 0.75, 6.85, 'short', sh * lb, size=30, color=SHORT)
    txt(ax, 15.3, 1.35, 'near, and never on it', by(t, c_need + 0.6) * (1 - by(t, B.e(5) - 0.7, 0.5)), size=28, color=RED, ha='right')
    txt(ax, 15.3, 1.35, 'the same grid', by(t, c_mom, 0.5) * (1 - by(t, c_ev + 0.3, 0.5)), size=30, color=WHITE, ha='right', bbox=dict(fc=BG, ec='none', pad=8, alpha=0.9), zorder=12)


@lru_cache(maxsize=None)
def pick_step(want):
    """A long (or short) step of the chain whose stretched image lies near the middle of the picture."""
    _, K = grid()
    A, C = K[:-1], K[1:]
    long_ = np.abs((C - A) @ np.array([1.0, 0.0]) - 1) < 1e-9
    m = (A + C) @ stretch(1.0).T @ UP / 2
    ok = np.nonzero(long_ == want)[0]
    return int(ok[np.argmin(np.abs(m[ok] - (1.0 if want else -1.5)))])


# ------------------------------------------------------------------------------------------------------------- the doughnut

def roll(u, v, a, b, Lu, Lv):
    """A square sheet (u, v in 0..1, sides Lu, Lv) rolled up: a from 0 to 1 closes v into a tube, b closes u into a doughnut."""
    if a < 1e-3:
        y, z = Lv * (v - 0.5), np.zeros_like(v)
    else:
        rho, psi = Lv / (2 * math.pi * a), 2 * math.pi * a * (v - 0.5)
        y, z = rho * np.sin(psi), rho * (np.cos(psi) - 1) + rho * ease(a)
    if b < 1e-3:
        return Lu * (u - 0.5), y, z
    R, chi = Lu / (2 * math.pi * b), 2 * math.pi * b * (u - 0.5)
    return (R + z) * np.sin(chi), y, (R + z) * np.cos(chi) - R * (1 - ease(b))


def rolled(ax, t, B):
    """Beat 7: the square of the grid closed into a doughnut, the line on it, and the hole that turns like this."""
    if t < B.s(7) - 0.2 or t > B.s(8) + 0.6:
        return
    c_roll, c_dough, c_hole, c_two, c_never, c_alike = (cue(B, 7, f) for f in ('Roll the grid', 'round a doughnut', 'have a black hole', 'at two', 'never the same', 'alike at every'))
    a0 = by(t, B.s(7) - 0.1, 0.4) * (1 - by(t, B.s(8) - 0.2, 0.6))
    fold_ = ease((t - B.s(7) - 0.2) / 1.2)                         # the pieces of the line slide back into one square
    a, b = ease((t - c_roll - 1.0) / 1.0), ease((t - c_roll - 1.7) / 1.5)
    left = ease((t - c_hole + 0.4) / 1.2)
    cx, sc = lerp(8.0, 4.35, left), lerp(1.0, 0.86, left)
    Lu, Lv = lerp(CELL, 2 * math.pi * 2.3, b), lerp(CELL, 2 * math.pi * 1.02, max(a, b))
    tilt = lerp(0.0, 1.02, max(a * 0.8, b))
    S = Scene3(rot3(0.22 * b * math.sin(0.5 * (t - c_roll)), tilt), cx, 4.55, sc, 0.03)
    tau = 1.9 * ease((t - B.e(6)) / 1.0) + 0.95 * max(0.0, t - c_roll - 0.6)          # how far along the line, in turns of the slower angle
    tau = max(tau, 1.9)
    if a < 0.02 and b < 0.02:
        q = S.project(np.array([[-Lu / 2, -Lv / 2, 0], [Lu / 2, -Lv / 2, 0], [Lu / 2, Lv / 2, 0], [-Lu / 2, Lv / 2, 0]]))
        ax.add_patch(mp.Polygon(q[:, :2], closed=True, fc=mix(PURPLE, BG, 0.62), ec=GREY, lw=2, alpha=a0 * 0.9, zorder=2))
        for i in range(-3, 4):
            for j in range(-2, 3):
                x, y = 8 + Lu * (i - 0.5), 4.55 + Lv * (j - 0.5)
                ax.plot([x], [y], 'o', ms=8, color=WHITE, mec='none', alpha=0.55 * a0 * (1 - fold_), zorder=4)
        # the line, cut at the sides of the squares
        cuts = np.unique(np.concatenate([np.arange(0, 7) / PHI, np.arange(0, 5.0)]))
        for x0, x1 in zip(cuts[:-1], cuts[1:]):
            m = (x0 + x1) / 2
            i, j = math.floor(PHI * m), math.floor(m)
            f = 1 - fold_
            px = np.array([PHI * x0 - i, PHI * x1 - i]) + f * i
            py = np.array([x0 - j, x1 - j]) + f * j
            glow(ax, 8 + Lu * (px - 0.5), 4.55 + Lv * (py - 0.5), GOLD, a0, lw=3.4, r=2, zorder=5)
        return
    u, v = np.meshgrid(np.linspace(0, 1, 61), np.linspace(0, 1, 31), indexing='ij')
    X, Y, Z = roll(u, v, a, b, Lu, Lv)
    S.surface(X, Y, Z, mix(PURPLE, BG, 0.45), spec=0.18, ambient=0.42)
    n = min(26.0, max(4.0, tau * PHI))
    w = np.arange(0, n, 0.02)                                      # the line, in turns of the quicker angle
    shut = b > 0.999 and a > 0.999
    U, V_ = (w, w / PHI) if shut else (w % 1.0, (w / PHI) % 1.0)
    x, y, z = roll(U, V_, a, b, Lu, Lv)
    x1, y1, z1 = roll(U + 1e-3, V_, a, b, Lu, Lv)
    x2, y2, z2 = roll(U, V_ + 1e-3, a, b, Lu, Lv)
    nr = np.cross(np.column_stack([x1 - x, y1 - y, z1 - z]), np.column_stack([x2 - x, y2 - y, z2 - z]))
    nr /= np.linalg.norm(nr, axis=1)[:, None] + 1e-15
    p = np.column_stack([x, y, z])
    P1 = p + 0.02 * nr
    jump = np.nonzero((np.abs(np.diff(U)) > 0.5) | (np.abs(np.diff(V_)) > 0.5))[0] + 1
    front = (nr @ S.R.T)[:, 2]
    S.draw(ax, a0, zorder=2)
    q = S.project(P1)
    vis = front > 0.02 if b > 0.6 else np.ones(len(q), bool)
    vis = visible(S, P1, nr, Lu, Lv, b) if b > 0.98 else vis
    age = np.clip((w[-1] - w) / 24.0, 0, 1)
    seg = np.stack([q[:-1, :2], q[1:, :2]], 1)
    keep = vis[:-1] & vis[1:]
    if not shut:
        keep[jump - 1] = False
    c = np.ones((len(seg), 4))
    c[:, :3] = rgb(GOLD)
    c[:, 3] = a0 * (1 - 0.55 * age[:-1])
    ax.add_collection(LineCollection(seg[keep], colors=c[keep], linewidths=2.6, zorder=4, capstyle='round'))
    if vis[-1] and tau * PHI > 4:
        glowdot(ax, q[-1, 0], q[-1, 1], WHITE, a0, ms=12, zorder=6)
    # the hole: two planes of turning, one hand in each
    h = by(t, c_hole, 0.9) * a0
    if h > 0:
        hx, hy = 11.95, 4.75
        T = Scene3(rot3(0.35, 0.42), hx, hy, 1.0)
        rim = []
        for k, (e1, e2, col, turns) in enumerate((((1, 0, 0), (0, 0, 1), GOLD, n), ((0.15, 1, 0), (0.0, 0, 1), WHITE, n / PHI))):
            e1, e2 = np.array(e1, float), np.array(e2, float)
            e1 /= np.linalg.norm(e1)
            th = np.linspace(0, 2 * math.pi, 181)
            r = 2.45 if k == 0 else 2.05
            c3 = r * (np.cos(th)[:, None] * e1 + np.sin(th)[:, None] * e2)
            pr = T.project(c3)
            f = pr[:, 2] > 0
            on = by(t, c_two - 0.3 + 0.35 * k, 0.6)
            for fr, zo, al in ((~f, 3, 0.45), (f, 8, 1.0)):
                pp = np.where(fr[:, None], pr[:, :2], np.nan)
                ax.plot(pp[:, 0], pp[:, 1], color=col, lw=2.4, alpha=h * al * (0.35 + 0.65 * on), zorder=zo)
            for j in range(16, -1, -1):
                ph = 2 * math.pi * (turns - 0.018 * j)
                pt = T.project(r * (math.cos(ph) * e1 + math.sin(ph) * e2)[None])[0]
                if j == 0:
                    glowdot(ax, pt[0], pt[1], col, h, ms=13, zorder=9 if pt[2] > 0 else 3.5)
                else:
                    ax.plot([pt[0]], [pt[1]], 'o', ms=10 - 0.45 * j, color=col, alpha=h * 0.35 * (1 - j / 17), mec='none', zorder=8.5 if pt[2] > 0 else 3.4)
        ax.add_patch(mp.Circle((hx, hy), 1.42, fc='#000000', ec=GOLD, lw=3.4, alpha=h, zorder=5))
        for q_ in range(1, 4):
            ax.add_patch(mp.Circle((hx, hy), 1.42 + 0.07 * q_, fc='none', ec=GOLD, lw=5, alpha=0.08 * h, zorder=4.9))
        txt(ax, hx, 1.15, 'two planes of turning', h * by(t, c_two), size=27, color=WHITE, ha='center')
        txt(ax, 15.4, 8.3, 'schematic', h, size=20, color=GREY, ha='right')
    txt(ax, cx, 1.15, 'both angles at once', h * by(t, c_two + 0.3), size=27, color=GOLD, ha='center')


def visible(S, P, nr, Lu, Lv, b):
    """Which points of the closed doughnut are not hidden: facing the eye, and no part of the doughnut in front of them."""
    u, v = np.meshgrid(np.linspace(0, 1, 90, endpoint=False), np.linspace(0, 1, 44, endpoint=False), indexing='ij')
    X, Y, Z = roll(u, v, 1.0, 1.0, Lu, Lv)
    q = S.project(np.column_stack([X.ravel(), Y.ravel(), Z.ravel()]))
    p = S.project(P)
    res = 0.11
    x0, y0 = q[:, 0].min() - 1, q[:, 1].min() - 1
    nx, ny = int((q[:, 0].max() + 1 - x0) / res) + 1, int((q[:, 1].max() + 1 - y0) / res) + 1
    D = np.full((nx, ny), -np.inf)
    np.maximum.at(D, (((q[:, 0] - x0) / res).astype(int), ((q[:, 1] - y0) / res).astype(int)), q[:, 2])
    i, j = np.clip(((p[:, 0] - x0) / res).astype(int), 0, nx - 1), np.clip(((p[:, 1] - y0) / res).astype(int), 0, ny - 1)
    return ((nr @ S.R.T)[:, 2] > 0.02) & (p[:, 2] > D[i, j] - 0.55)


# ----------------------------------------------------------------------------------------------------------------- the tiles

THICK, THIN = mix(GOLD, BG, 0.42), mix(TEAL, BG, 0.45)


def cut_tiles(T):
    """One inflation. T = (kind, A, B, C): half tiles; kind 1, half a thick tile (angles 108, 36, 36 at A, B, C), kind 0, half a thin one (36, 72, 72). A thick half
    gives two thick halves and a thin one, a thin half one of each."""
    k, A, B_, C = T
    n, w = k == 0, k == 1
    P = A[n] + (B_[n] - A[n]) / PHI
    Q, R = B_[w] + (A[w] - B_[w]) / PHI, B_[w] + (C[w] - B_[w]) / PHI
    o = lambda v, m: np.full(m, v)
    a, b = int(n.sum()), int(w.sum())
    return (np.concatenate([o(0, a), o(1, a), o(1, b), o(1, b), o(0, b)]),
            np.concatenate([C[n], P, R, Q, R]), np.concatenate([P, C[n], C[w], R, Q]), np.concatenate([B_[n], A[n], A[w], B_[w], A[w]]))


@lru_cache(maxsize=None)
def tiles(kind, level):
    """A whole tile of side 1, centred, its long way across, inflated `level` times."""
    if level:
        return cut_tiles(tiles(kind, level - 1))
    if kind:
        h = math.radians(36)
        A, B_, C = np.array([1j, -1j]) * math.sin(h), np.array([-1, -1]) * math.cos(h) + 0j, np.array([1, 1]) * math.cos(h) + 0j
    else:                                                         # the 36 degree corners at left and right, cut along the short way
        h = math.radians(18)
        A, B_, C = np.array([-1, 1]) * math.cos(h) + 0j, np.array([1j, 1j]) * math.sin(h), np.array([-1j, -1j]) * math.sin(h)
    return np.full(2, kind), A, B_, C


def put_tiles(ax, kind, level, c, S, a, grow=1.0, clip=None, edge=1.6, zorder=2, view=None, up=1.0):
    """The tile of side S at c, inflated `level` times; `grow` draws the new edges from nothing."""
    if a <= 0:
        return
    k, A, B_, C = tiles(kind, level)
    if view is not None:                                          # leave out what the picture does not show
        m = (A + B_ + C) / 3 * S + c
        r = 1.2 * S * PHI ** -level
        ok = (m.real > view[0] - r) & (m.real < view[1] + r) & (m.imag > view[2] - r) & (m.imag < view[3] + r)
        k, A, B_, C = k[ok], A[ok], B_[ok], C[ok]
    xy = lambda z: np.stack([(c + S * z).real, c.imag + S * up * z.imag], -1)          # up < 1: the tile still lying nearly flat
    arts = []
    for v, col in ((1, THICK), (0, THIN)):
        m = k == v
        if m.any():
            arts.append(ax.add_collection(PolyCollection(np.stack([xy(A[m]), xy(B_[m]), xy(C[m])], 1), facecolors=col, edgecolors=col, linewidths=0.7, alpha=a, zorder=zorder)))
    M1, M2 = (A + B_) / 2, (A + C) / 2
    for M_, E_ in ((M1, B_), (M2, C)):
        arts.append(ax.add_collection(LineCollection(np.stack([xy(M_ - (E_ - M_) * grow), xy(M_ + (E_ - M_) * grow)], 1), colors=mix(WHITE, BG, 0.12), linewidths=edge, alpha=a * min(1, 2 * grow),
                                                     zorder=zorder + 0.3, capstyle='round')))
    if clip is not None:
        r = mp.Rectangle((clip[0], clip[2]), clip[1] - clip[0], clip[3] - clip[2], transform=ax.transData)
        for q in arts:
            q.set_clip_path(r)


def put_between(ax, kind, lev, c, S, a, **kw):
    """The same at a level that is not whole: the finer tiles come in over the coarser."""
    n = int(math.floor(lev + 1e-9))
    f = ease(lev - n)
    e = kw.pop('edge', 2.2)
    put_tiles(ax, kind, n, c, S, a, edge=e, **kw)
    if f > 0:
        kw2 = dict(kw)
        kw2['zorder'] = kw.get('zorder', 2) + 0.5
        put_tiles(ax, kind, n + 1, c, S, a * f, grow=f, edge=max(0.7, e * 0.85), **kw2)


LEV = 8
SW = 26.0                                                         # how large the patch is while we walk on it


@lru_cache(maxsize=1)
def corners():
    """The corners of the thick tile inflated LEV times. Every corner is a sum of whole numbers of the five steps z^j (edges, all of one length); the
    numbers are found by walking along the edges. Returns the places (side of the big tile 1), the numbers (n x 5), the edges (pairs), the step's angle."""
    k, A, B_, C = tiles(1, LEV)
    u = PHI ** -LEV
    ends = np.concatenate([A, A]), np.concatenate([B_, C])
    al = 0.0                                                      # the long way lies along a step direction
    z5 = np.exp(2j * math.pi * np.arange(5) / 5) * u
    allp = np.concatenate(ends)
    key = np.round(allp / u * 1e4).astype(np.complex128)
    _, first, inv = np.unique(np.column_stack([key.real, key.imag]).round().astype(np.int64), axis=0, return_index=True, return_inverse=True)
    inv = np.asarray(inv).ravel()
    P = allp[first]
    m = len(ends[0])
    E = np.unique(np.sort(np.column_stack([inv[:m], inv[m:]]), axis=1), axis=0)
    nb = collections.defaultdict(list)
    for i, j in E:
        nb[i].append(j)
        nb[j].append(i)
    st = int(np.argmin(np.abs(P)))
    N = np.zeros((len(P), 5), int)
    seen = np.zeros(len(P), bool)
    seen[st] = True
    dq = collections.deque([st])
    while dq:
        i = dq.popleft()
        for j in nb[i]:
            w = P[j] - P[i]
            q = int(np.argmin(np.minimum(np.abs(w - z5), np.abs(w + z5))))
            sg = 1 if abs(w - z5[q]) < abs(w + z5[q]) else -1
            n = N[i].copy()
            n[q] += sg
            if not seen[j]:
                N[j], seen[j] = n, True
                dq.append(j)
            elif (N[j] != n).any():
                raise ValueError('the walk does not close')
    return P, N, E, st


@lru_cache(maxsize=1)
def hidden():
    """The mirror shadows of the corners, in units of one step: the same whole numbers with every fifth of a turn made two fifths. Returns them, centred and turned so
    that the last window has a corner up, and the level (the sum of the five numbers, four values) of each."""
    P, N, E, st = corners()
    h = N @ np.exp(4j * math.pi * np.arange(5) / 5)
    lv = N.sum(1)
    lv = lv - lv.min()
    c = np.mean([(h[lv == k].real.min() + h[lv == 3 - k].real.max()) / 2 for k in range(4)])          # the four windows have one centre
    return (h - c) * 1j, lv


@lru_cache(maxsize=1)
def walk():
    """A walk along the edges, across the part of the patch that is in sight, that uses all five steps: the corners, and for each step its direction and whether
    it goes forward (1) or back (-1) along it."""
    P, N, E, st = corners()
    nb = collections.defaultdict(list)
    for i, j in E:
        nb[i].append(int(j))
        nb[j].append(int(i))

    def leg(a, b):
        came, dq = {a: None}, collections.deque([a])
        while dq:
            i = dq.popleft()
            if i == b:
                break
            for j in sorted(nb[i], key=lambda q: abs(P[q] - P[b])):
                if j not in came:
                    came[j] = i
                    dq.append(j)
        out = [b]
        while came[out[-1]] is not None:
            out.append(came[out[-1]])
        return out[::-1]
    near = lambda x, y: int(np.argmin(np.abs(P - complex(x, y) / SW)))
    path = leg(near(-3.1, -1.9), near(-0.7, 1.9))
    path += leg(path[-1], near(2.9, -0.6))[1:]
    dirs = []
    for i, j in zip(path[:-1], path[1:]):
        d = N[j] - N[i]
        k = int(np.nonzero(d)[0][0])
        dirs.append((k, int(d[k])))
    return path, dirs


def window_radius(k):
    return 1.0 if k in (0, 3) else PHI


def window(c, r, up=1):
    q = np.exp(1j * (up * math.pi / 2 + 2 * math.pi * np.arange(6) / 5))
    return c + r * q


SPOT = {0: (11.05, 2.35), 1: (11.05, 5.85), 2: (14.15, 5.85), 3: (14.15, 2.35)}
UNIT = 0.86


def tiling(ax, t, B):
    """Beats 8 and 9: the two tiles and their rule, the count, the walk, the hidden halves."""
    if t < B.s(8) - 0.1:
        return
    c_same, c_thick, c_t2, c_thin, c_t1, c_patch, c_prop, c_none = (cue(B, 8, f) for f in (
        'the same rule', 'Every thick', 'two thick', 'every thin', 'one of each', 'A patch that', 'golden proportion', 'and there are none'))
    c_walk, c_five, c_ours, c_every, c_mir, c_fill, c_never = (cue(B, 9, f) for f in (
        'Walk along', 'the five steps', 'five of our', 'So every corner', 'And the mirror', 'They fill', 'and never leave'))
    a = by(t, B.s(8) + 0.2, 0.8)
    away = ease((t - c_patch + 0.7) / 0.9)
    up = lerp(0.03, 1.0, ease((t - cue(B, 8, 'One dimension') - 0.35) / 1.5))
    zoom = ease((t - B.s(9) + 0.9) / 1.6)
    fly = ease((t - B.s(10) + 0.25) / 1.0)
    # the thick tile, and the patch it becomes
    S = keyed(t, [(c_patch - 0.4, 3.5), (c_patch + 0.8, 5.0), (B.s(9) - 0.8, 5.0), (B.s(9) + 0.7, SW), (c_mir - 0.2, SW), (c_fill + 0.4, 5.3)])
    cx = keyed(t, [(c_patch - 0.4, 3.95), (c_patch + 0.8, 4.9), (B.s(9) - 0.8, 4.9), (B.s(9) + 0.7, 4.75)])
    cy = keyed(t, [(c_patch - 0.4, 4.75), (c_patch + 0.8, 4.45)])
    c = complex(cx, cy)
    lev = keyed(t, [(c_thick + 0.1, 0.0), (c_t2 + 1.0, 1.0)])
    if t > c_patch - 0.2:
        lev = 1 + min(LEV - 1.0, max(0.0, (t - c_patch + 0.1) / (B.s(9) - c_patch + 0.4)) * (LEV - 1))
    view = (0.0, 9.35, 0.0, 9.0)
    clip = (0.0, 9.35, 0.0, 9.0) if t > B.s(9) - 0.9 else None
    fade_ = a * (1 - fly)
    put_between(ax, 1, lev, c, S, fade_, up=up, view=view if clip else None, clip=clip, edge=keyed(t, [(c_patch, 3.2), (B.s(9) - 0.5, 0.8), (B.s(9) + 0.6, 1.8), (c_mir, 1.8), (c_fill + 0.4, 0.6)]))
    # the thin tile
    lt = keyed(t, [(c_thin + 0.1, 0.0), (c_t1 + 0.7, 1.0)])
    put_between(ax, 0, lt, complex(lerp(11.65, 13.2, away), 4.75), 3.5, a * (1 - away), edge=3.2, up=up)
    lab = a * (1 - by(t, c_patch - 0.3, 0.5))
    lie = a * (1 - by(t, cue(B, 8, 'One dimension') + 0.5, 0.5))
    txt(ax, 3.95, 5.35, 'long', lie, size=30, color=GOLD, ha='center')
    txt(ax, 11.65, 5.35, 'short', lie, size=30, color=TEAL, ha='center')
    txt(ax, 3.95, 1.75, 'thick', lab * by(t, cue(B, 8, "Penrose's")), size=30, color=GOLD, ha='center')
    txt(ax, 11.65, 1.75, 'thin', lab * by(t, cue(B, 8, "Penrose's") + 0.3), size=30, color=TEAL, ha='center')
    counting(ax, t, B, lev, by(t, c_patch + 0.35, 0.7) * (1 - by(t, B.s(9) - 0.5, 0.6)), c_prop, c_none)
    # the walk
    P, N, E, st = corners()
    path, dirs = walk()
    wa = by(t, c_walk, 0.6) * (1 - by(t, c_mir, 0.7))
    corn = t > c_every - 0.2
    at = lambda i: c + S * P[i]
    if corn:
        pp = c + S * P
        m = (pp.real < 9.3) & (pp.real > 0) & (pp.imag > 0) & (pp.imag < 9)
        wave = np.clip((t - c_every + 0.1) * 2.4 - np.abs(pp[m] - at(path[-1])), 0, 1.2) / 1.2             # they light up outward from where the walk ended
        cc = np.ones((int(m.sum()), 4))
        cc[:, :3] = rgb(GOLD) + (1 - rgb(GOLD)) * (4 * wave * (1 - wave))[:, None]
        cc[:, 3] = wave * (1 - fly)
        ax.scatter(pp[m].real, pp[m].imag, s=lerp(3, 46, min(1.0, S / SW)) * (1 + 3 * wave * (1 - wave)), c=cc, lw=0, zorder=4)
    u = (t - c_walk + 0.1) / ((c_every - c_walk + 0.3) / len(dirs))
    if wa > 0:
        u = min(max(u, 0.0), len(dirs) - 1e-6)
        k, f = int(u), ease((u - int(u)) / 0.75)
        zz = np.array([at(i) for i in path[:k + 1]] + [at(path[k]) + (at(path[k + 1]) - at(path[k])) * f])
        glow(ax, zz.real, zz.imag, WHITE, wa, lw=4.0, r=3, zorder=6)
        glowdot(ax, zz[-1].real, zz[-1].imag, YELLOW, wa, ms=15, zorder=8)
        # its five directions
        rc = complex(12.6, 4.75)
        on = np.zeros(5)
        for q, (d, _) in enumerate(dirs[:k + 1]):
            on[d] = max(on[d], 0.45 if q < k else 1.0)
        pen = by(t, c_five - 0.2, 0.7)
        ours = by(t, c_ours, 0.6)
        V5 = 2.15 * np.exp(2j * math.pi * np.arange(5) / 5)
        for q in range(5):
            e = rc + V5[q]
            now = q == dirs[k][0]
            ray_to(ax, rc.real, rc.imag, e.real, e.imag, wa * (0.18 + 0.82 * on[q]), YELLOW if now else WHITE, lw=3.6, head=24)
            if now:                                               # forward or back along it
                fb = f if dirs[k][1] > 0 else 1 - f
                glowdot(ax, (rc + fb * V5[q]).real, (rc + fb * V5[q]).imag, YELLOW, wa, ms=12, zorder=9)
        closed(ax, rc + V5, GOLD, wa * pen, lw=2.6)
        for q in range(5):
            glowdot(ax, (rc + V5[q]).real, (rc + V5[q]).imag, GOLD, wa * ours, ms=14, zorder=7)
        txt(ax, rc.real, 1.55, 'five points of E eight', wa * ours, size=28, color=GOLD, ha='center')
    # the hidden halves
    mi = by(t, c_mir, 0.8)
    if mi > 0:
        H, lv = hidden()
        rain = np.clip((t - c_mir - 0.2) / (c_never - c_mir - 0.1), 0, 1)
        r = np.random.default_rng(3).permutation(len(H)) / len(H)
        drop = np.clip((rain - 0.8 * r) / 0.2, 0, 1)
        drop = drop * drop * (3 - 2 * drop)
        spot = np.array([complex(*SPOT[k]) for k in lv])
        goal = spot + UNIT * H
        src = c + S * P
        far = (src.real > 9.3) | (src.real < 0) | (src.imag < 0) | (src.imag > 9)
        z = src + (goal - src) * drop
        go = drop > 0
        z2 = z[go & ~(far & (drop < 0.98))]
        ax.scatter(z2.real, z2.imag, s=7, color=BLUE, lw=0, alpha=0.9 * mi * (1 - fly), zorder=9)
        o = by(t, c_fill, 0.8)
        hold = 1 - by(t, B.s(10) - 0.15, 0.5)
        for k in range(4):
            w = window(complex(*SPOT[k]), UNIT * window_radius(k), 1 if k in UPWARD else -1)
            keepk = 1.0 if k == LAST else hold
            glow(ax, w.real, w.imag, BLUE, o * keepk * (1 - by(t, B.s(10), 0.5)), lw=2.6 + 1.8 * between(t, c_never, c_never + 0.9, 0.4), r=2, zorder=10)
        txt(ax, 12.6, 8.25, 'their mirror shadows', mi * hold, size=26, color=BLUE, ha='center')


UPWARD, LAST = (0, 2), 2                                           # set from the computed windows: which stand on a side, and the one that stays


def counting(ax, t, B, lev, a, c_prop, c_none):
    """How many thick and thin tiles the patch holds, as a point of the whole-number grid, against the golden line."""
    if a <= 0:
        return
    x0, y0, w = 10.15, 2.2, 5.0
    n = min(LEV, max(1, int(lev + 0.35)))
    fib = [0, 1]
    while len(fib) < 2 * LEV + 4:
        fib.append(fib[-1] + fib[-2])
    big, small = fib[2 * n + 1], fib[2 * n]
    k = tiles(1, n)[0]
    assert (k == 1).sum() == 2 * big and (k == 0).sum() == 2 * small
    v = lev if lev < LEV else LEV
    unit = 4.35 / (PHI ** (2 * v + 1) / math.sqrt(5))                # the scale runs so that the count stays in sight
    q = 0
    st = 1
    while unit * st < 0.16:                                        # dots too fine to see are left out, one row in two, then again
        st *= 2
    I, Jj = np.meshgrid(np.arange(0, w / unit, st), np.arange(0, 3.6 / unit, st), indexing='ij')
    al = np.clip((unit * st - 0.16) / 0.16, 0.15, 1)
    ax.scatter(x0 + unit * I, y0 + unit * Jj, s=min(16, 30 * unit * st), color=WHITE, alpha=0.45 * a * al, lw=0, zorder=3)
    ax.plot([x0, x0 + w], [y0, y0 + w / PHI], color=GOLD, lw=2.8, alpha=a, zorder=4)
    ax.plot([x0, x0 + w], [y0, y0], color=DIM, lw=1.5, alpha=a, zorder=2)
    ax.plot([x0, x0], [y0, y0 + 3.5], color=DIM, lw=1.5, alpha=a, zorder=2)
    for j in range(1, n + 1):
        px, py = x0 + unit * fib[2 * j + 1], y0 + unit * fib[2 * j]
        if px < x0 + w + 0.1:
            last = j == n
            ax.add_patch(mp.Circle((px, py), 0.17 if last else 0.09, fc=WHITE if last else GREY, ec=RED, lw=2.4 if last else 1.2, alpha=a, zorder=6))
    txt(ax, x0 + w, y0 - 0.42, f'{big} thick', a, size=26, color=GOLD, ha='right', slide=0)
    txt(ax, x0, y0 + 3.95, f'{small} thin', a, size=26, color=TEAL, ha='left', slide=0)
    txt(ax, x0 + w, y0 - 1.0, 'near the line, never on it', a * by(t, c_none, 0.5), size=26, color=RED, ha='right')


def last_picture(ax, t, B):
    """Beat 10: the window comes to the middle, and the tiles' halves are the pieces its diagonals cut."""
    if t < B.s(10) - 0.2:
        return
    fly = ease((t - B.s(10) + 0.15) / 1.1)
    c0, r0 = complex(*SPOT[LAST]), UNIT * window_radius(LAST)
    c, r = c0 + (complex(CX, CY) - c0) * fly, lerp(r0, 3.1, fly)
    end = B.e(10) + 0.25                                           # from here on only the pentagon
    gold = ease((t - B.s(10) - 0.3) / 0.9)
    w = window(c, r)
    glow(ax, w.real, w.imag, mix(BLUE, GOLD, gold), 1.0, lw=lerp(2.6, 3.2, fly), zorder=5)
    H, lv = hidden()
    m = lv == LAST
    z = c + r / window_radius(LAST) * H[m]
    ax.scatter(z.real, z.imag, s=lerp(7, 16, fly), color=BLUE, lw=0, alpha=0.9 * (1 - ease((t - B.s(10) - 1.0) / 0.8)), zorder=4)
    for q in range(5):
        ax.plot([w[q].real], [w[q].imag], 'o', ms=9, color=WHITE, alpha=ease((t - B.s(10) - 0.4) / 0.6), mec='none', zorder=8)
    # the thick tile's two halves at the sides, half a thin one between them
    p = w[:5]
    k = ease((t - B.s(10) - 0.75) / 1.5)
    out = 1 - ease((t - end + 0.55) / 0.55)
    if k * out <= 0:
        return
    for tri, col, d in ((p[[0, 1, 2]], THICK, -1), (p[[0, 4, 3]], THICK, 1), (p[[0, 2, 3]], THIN, 0)):
        off = (1 - k) * (complex(d * 4.6, 0.6) if d else -5.5j)
        q = tri + off
        ax.add_patch(mp.Polygon(np.column_stack([q.real, q.imag]), closed=True, fc=col, ec=mix(WHITE, BG, 0.12), lw=2.6, alpha=k * out, zorder=3))


def draw(fig, t, B):
    ax = world(fig)
    heading(ax, 'Why does the golden ratio live in E eight?', B.q(0, 0.4, 0.8) * (1 - B.q(1, 0.4, 0.8)))
    opening(ax, t, B)
    pentagon_sum(ax, t, B)
    toy(ax, t, B)
    rolled(ax, t, B)
    tiling(ax, t, B)
    last_picture(ax, t, B)
