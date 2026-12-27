"""The icosians. The hundred and twenty points the fold landed on are turns of one solid, and turns can be multiplied. One that is home in five on one side, one that is
home in three on the other, and a change of sign are, on the rose, a fifth, a third and a half of a turn: once round and one thirtieth over. That thirtieth is E eight's step; it is also what
bends twelve pentagons into a ball, and the ball's three special families of points are tied by Klein's equation, whose sharp point smooths into eight bubbles
in E eight's pattern. The viewer should leave having SEEN 1/2 + 1/3 + 1/5 = 1 + 1/30 do three jobs.

Claims:
- twelve pentagons, three at a corner, close into a solid -> computed here (the net is folded about its edges by the solid's own angle)
- its turns: by fifths about 6 axes, thirds about 10, halves about 15, with none sixty -> classical; as unit icosians up to sign: Vendor/Whole/Dec18/TurokCmHartnollMp/IcosianCorners.lean: census
  (orders 1, 2, 3, 5 modulo +-1 on 2, 30, 40, 48 of the 120), orders_235
- the 120 as points: distance from the centre = the angle of the turn, up to one full turn -> a map of the round three-dimensional sphere (schematic only in that distances across are stretched);
  the full turn itself is the whole outer shell, drawn as the dotted rim. Layers 1, 12, 20, 12, 30, 12, 20, 12, 1 -> Vendor/Whole/Nov18/H4Fold/H4Fold.lean: units_re_count
- the two ways of making a turn are told apart by a spin -> classical (the double cover); q and -q are two of the 120: Vendor/Oct31/IcosianGroup.lean
- they are the points the fold landed on -> H4Fold.lean: fold_image, fold_injOn
- any two multiply to a third on the list -> IcosianGroup.lean: Uset_mul_closed_vendored; a fifth, then a third in the same sense, is a half -> computed here from the matrices
- multiply by an icosian of order five on the left, one of order three on the right, change the sign: that is E8's step -> .lake/ym_gap/YMGap/PetrieRings.lean: fold_cox, aU_order, bU_order;
  (as quaternions a^5 = 1 and b^3 = 1: the solid itself is turned by two fifths and by two thirds, as drawn); the left factor alone is six steps, the right one ten, the sign fifteen: fold_cox_six, fold_cox_ten, cox_pow_fifteen; 6 + 10 + 15 = 31 = 30 + 1: cox_pow_thirty.
  "Well chosen": the icosian of order five with 2 Re a = 1/phi gives one notch here, its square would give seven (computed). The turns of the rose are
  measured on the drawn points (checked in `step_powers`)
- 1/2 + 1/3 + 1/5 is one and a thirtieth -> Theorems/Thm_RH_TriangleFamily_icosahedral_euler.lean: icosahedral_euler; corners of the little triangles: 90, 60, 36 degrees; the excess bends the ball -> classical
- the sixty copies of a point meet in twos on 30 points (the middles of the edges, not all along them), threes on 20, fives on 12; each family is one equation with one number changing -> classical (Klein); computed here from Klein's polynomials
- a square, a cube and a fifth power that cancel -> Vendor/Whole/Dec26/GrassmannCluster/Milnor.lean: klein_relation (T^2 + H^3 = 1728 f^5, proved); that f, H, T are unchanged by all the turns is Klein's
  theorem, only the order-five case is in the tree: klein_order_five
- that is the equation of the sharp point left when four dimensions are folded up by the icosians; round it is Poincare's sphere -> classical (Klein, Du Val, Brieskorn), Milnor.lean says so
- smooth it: eight bubbles in E8's pattern -> the pattern (Milnor lattice, by Sebastiani and Thom's formula) is E8 and is the icosians' own lattice: milnor_E8, milnor_icosian; that the smoothing is
  that bouquet of spheres is classical (Milnor, Brieskorn). The drawing of the bubbles is schematic, and says so
- the icosians are written in the golden ratio and stay positive on every floor -> Vendor/Whole/Nov21/IcosianTower/IcosianTower.lean: icosian_definite; the floors are the real parts of the cuts into 5, 25, 125
- two, doubling its angle, meets every new point of the floor before it is home, for every floor -> IcosianTower.lean: two_order, two_inert; "two never splits" is its classical reading (cyclotomic
  reciprocity, not in Lean, as the file says)
- a pattern's hand stays on the circle on every floor, at every odd prime -> Vendor/Whole/Dec25/IcosianEveryLevel/IcosianEveryLevel.lean: tower_every_level (the eigenvalues of the steps at two between the
  supersingular curves at the ground floor, off the even state, carried up; the file has no networks on the upper floors: IcosianTower.lean, "What is not here"); the hands are
  schematic: they start at a real pattern and slide; one floor up is five times the angle: IcosianTower.lean: dk_cos, towerRung_succ, towerRung_sq_le
"""
import itertools
from kit import *
from engine import cue as word_at
from p4_join import pentagon, rose, e8_roots, CX, CY
from sec.p3_knot import Lit, dodecahedron, about
from sec.p5_circle import Skin, HALF

TITLE = 'The icosians'
BEATS = [
    "Twelve of those pentagons, three at every corner, close up into a solid. It tells us what the hundred and twenty points were.",
    "Which turns leave it looking the same? About a face, by fifths. About a corner, by thirds. About an edge, by halves. Count doing nothing, and that's sixty.",
    "Plant a point for each, out along its axis, farther the bigger the turn. A spin can tell the short way round from the long way back, so they count twice: a hundred "
    "and twenty icosians.",
    "Turns multiply, and never leave the list. A fifth about a face, then a third about its corner, the same way round, is a half about an edge.",
    ("Now multiply the rose by a well-chosen icosian that's home in five on one side, by one that's home in three on the other, and change its sign. In this shadow, that's "
     "a fifth of a turn, a third, and a half: once round, and a thirtieth over. One notch: the rose was a multiplication all along.", 0.0),
    "That thirtieth also closes the solid. Cut the ball along its mirrors. Each little triangle has corners of a half, a third and a fifth of a half-turn. On a flat floor "
    "they'd make exactly one. These run a thirtieth over, and that bends the faces round.",
    "Put a point on the ball, with a copy for each of the sixty turns, and slide it. At the middle of an edge they meet in twos, at the corners in threes, at the middle "
    "of a face in fives. All the way it's one equation with one number changing, so the three are tied. Klein found how: a square, a cube and a fifth power that cancel.",
    "That's the equation of a sharp point: what's left of four dimensions when places that agree up to the icosians count as one. Take every place at one small distance "
    "from the point, and you have Poincaré's sphere, the room with twelve walls. Smooth the point, and out come eight bubbles, touching in E eight's pattern.",
    "The icosians are written in the golden ratio, and that comes from a circle cut in five. Cut each piece in five again, and again, and they climb with you. On every "
    "floor the prime two walks, doubling its angle, and it meets every new point before it comes home. That's proved for every floor. In the language of primes, two never "
    "splits.",
    "Take the networks of curves, one for each odd prime, and step at two: a pattern's hand stays on its circle. One floor up, two's walk is five times longer, so the "
    "pattern's angle is five times bigger, and still on the circle. So the limit on how slowly that pattern can fade holds on every floor.",
    "Back to the ground. One face, five corners. How many ways are there to cut it into triangles?",
]


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    return ease((t - t0) / d)


FIFTH, THIRD, HALFC = GOLD, TEAL, '#b48bd0'
PALE, DEEP = '#dfeaf0', '#2b6f86'
GLASS = mix(PALE, DEEP, 0.4)


# --------------------------------------------------------------------------------------------------------------- the solid

@lru_cache(maxsize=1)
def body():
    """Corners, face normals, faces, edges, middles of edges; and one small triangle: the middle of a face, a corner of it, the middle of an edge between."""
    V, D, F = dodecahedron()
    E = sorted({tuple(sorted((int(f[i]), int(f[(i + 1) % 5])))) for f in F for i in range(5)})
    M = np.array([V[a] + V[b] for a, b in E])
    M /= np.linalg.norm(M, axis=1, keepdims=True)
    f = D[0]
    v = V[F[0][0]]
    m = V[F[0][0]] + V[F[0][1]]
    return V, D, F, E, M, (f, v, m / np.linalg.norm(m))


def facing(d, up=None, to=(0, 0, 1.0)):
    """The rotation that takes the unit vector d to `to`, then (if given) turns `up` as high on the page as it goes."""
    to = np.asarray(to, float) / np.linalg.norm(to)
    v = np.cross(d, to)
    s = np.linalg.norm(v)
    R = np.eye(3) if s < 1e-9 else about(v / s, math.atan2(s, d @ to))
    if up is not None:
        u = R @ up
        u = u - (u @ to) * to
        h = np.array([0, 1.0, 0]) - to[1] * to
        u, h = u / np.linalg.norm(u), h / np.linalg.norm(h)
        R = about(to, math.atan2(np.cross(u, h) @ to, u @ h)) @ R
    return R


@lru_cache(maxsize=1)
def net():
    """The tree of hinges: [(face, parent, edge)], from the face 0 outward."""
    V, D, F, *_ = body()
    share = lambda a, b: [x for x in F[a] if x in F[b]]
    ring = [g for g in range(12) if g != 0 and len(share(0, g)) == 2]
    ring = sorted(ring, key=lambda g: [i for i in range(5) if set((F[0][i], F[0][(i + 1) % 5])) == set(share(0, g))][0])
    low = [g for g in range(12) if g not in ring and g not in (0, 6)]
    out = [(g, 0, share(0, g)) for g in ring]
    for i, g in enumerate(ring):                                          # each of the five carries the one between it and the next: a pinwheel
        h = [h for h in low if len(share(g, h)) == 2 and len(share(ring[(i + 1) % 5], h)) == 2][0]
        out.append((h, g, share(g, h)))
    last = out[-3][0]
    out.append((6, last, share(last, 6)))
    assert sorted(g for g, _, _ in out) == list(range(1, 12))
    return out


def folded(u):
    """The corners of the twelve faces with the net a share u of the way folded: {face: (5, 3)}."""
    V, D, F, *_ = body()
    beta = math.acos(1 / 5 ** 0.5)                                        # between the normals of neighbouring faces
    T = {0: (np.eye(3), np.zeros(3))}
    out = {0: V[F[0]]}
    for g, p, (a, b) in net():
        w = V[b] - V[a]
        w = w / np.linalg.norm(w)
        s = 1.0 if np.linalg.norm(about(w, beta) @ D[g] - D[p]) < 1e-6 else -1.0
        A = about(w, s * beta * (1 - u))
        Rp, tp = T[p]
        T[g] = (Rp @ A, Rp @ (V[a] - A @ V[a]) + tp)
        out[g] = V[F[g]] @ T[g][0].T + T[g][1]
    return out


def pane(ax, S, Q, color, a, zorder, facing_eye=None):
    """One flat face, whole (so no seams), a little brighter the more it faces the light."""
    if a <= 0:
        return
    N = np.cross(Q[1] - Q[0], Q[2] - Q[1])
    N = (N / np.linalg.norm(N)) @ S.R.T
    N = N if N[2] > 0 else -N
    f = 0.62 + 0.38 * max(0.0, float(N @ LIGHT))
    q = S.project(Q)
    c = np.clip(np.array(rgb(color)) * f + 0.10 * max(0.0, float(N @ LIGHT)) ** 8, 0, 1)
    ax.add_patch(mp.Polygon(q[:, :2], closed=True, fc=tuple(c), ec='none', alpha=min(1.0, a), zorder=zorder))


def solid(ax, S, G=None, a=1.0, lit=(), glass=0.20, edge=GOLD, mark=None, r=0.022, zorder=3):
    """The solid, glass with golden edges, its points first moved by the rotation G; `lit`: {face: colour}."""
    V, D, F, E, *_ = body()
    P = V if G is None else V @ G.T
    lit = dict(lit)
    for k in range(12):
        Q = P[F[k]]
        front = (Q.mean(0) @ S.R.T)[2] > 0
        pane(ax, S, Q, lit.get(k, GLASS), (0.62 if k in lit else glass) * a, zorder + (0.4 if front else -0.4))
    for i, j in E:
        S.tube(np.linspace(P[i], P[j], 5), r, edge, sides=6, closed=False, bias=0.01, a=a)
    if mark is not None:
        S.ball(P[mark], 0.055, WHITE, n=7, bias=0.06, a=a)


def rod(S, d, color, a=1.0, L=1.45, r=0.016):
    if a > 0:
        S.tube(np.linspace(-L * np.asarray(d), L * np.asarray(d), 9), r, color, sides=6, closed=False, a=a)
        S.ball(L * np.asarray(d), 0.05, color, n=7, a=a)


# ---------------------------------------------------------------------------------------------------- the 120 as points

@lru_cache(maxsize=1)
def icosians():
    """The 120 unit quaternions of the solid's turns, (w, x, y, z), each with its kind (5, 3, 2, 1); checked: closed under multiplication."""
    V, D, F, E, M, _ = body()
    Q, kind = [(1.0, 0, 0, 0), (-1.0, 0, 0, 0)], [1, 1]
    for axes, k in ((D, 5), (V, 3), (M, 2)):
        for d in axes:
            for j in range(1, k):
                h = math.pi * j / k
                Q.append((math.cos(h), *(math.sin(h) * d)))
                kind.append(k)
    if len(Q) != 120:                                                    # M holds every axis of halves twice, once each way: 30 points
        raise ValueError(len(Q))
    Q = np.array(Q)
    a, b = Q[:, None], Q[None]
    w = a[..., 0] * b[..., 0] - (a[..., 1:] * b[..., 1:]).sum(-1)
    v = a[..., :1] * b[..., 1:] + b[..., :1] * a[..., 1:] + np.cross(np.broadcast_to(a[..., 1:], (120, 120, 3)), np.broadcast_to(b[..., 1:], (120, 120, 3)))
    G = np.concatenate([w[..., None], v], -1).reshape(-1, 4)
    assert (np.abs(G @ Q.T - 1) < 1e-9).any(1).all()
    near = np.nonzero(np.triu(np.abs(Q @ Q.T - PHI / 2) < 1e-9))
    return Q, np.array(kind), near


def ball_map(Q):
    """A turn as a point: along its axis, at the distance angle / one full turn."""
    w = np.clip(Q[:, 0], -1, 1)
    s = np.linalg.norm(Q[:, 1:], axis=1, keepdims=True)
    return np.where(s > 1e-9, Q[:, 1:] / np.maximum(s, 1e-12), 0) * (2 * np.arccos(w) / (2 * math.pi))[:, None]


# ------------------------------------------------------------------------------------------------------------ the scenes

BASE = None


def base_view():
    """The view in which the chapter opens: face 0 to the eye, a corner up."""
    V, D, F, *_ = body()
    return facing(D[0], V[F[0][0]])


FACE_R = 0.6070619982066863                                              # radius of the circle round a face, for corners at distance 1


def cloud(ax, t, B):
    """The hundred and twenty points of the last chapter, round the solid that explains them."""
    g = by(t, cue(B, 0, 'It tells'), 0.8) * (1 - by(t, B.s(1) + 0.1, 0.9))
    if g <= 0:
        return
    Q, kind, _ = icosians()
    X = ball_map(Q[Q[:, 0] > -0.999]) @ (about(np.array([0, 1.0, 0]), 0.35 * t) @ about(np.array([1.0, 0, 0]), 0.36) @ base_view()).T
    k = 0.5 + 0.5 * np.clip(X[:, 2] / 0.8, -1, 1)
    c = np.column_stack([np.tile(rgb(PALE), (len(X), 1)), (0.18 + 0.62 * k) * g])
    ax.scatter(CX + 4.0 * X[:, 0], CY + 0.1 + 4.0 * X[:, 1], s=(4 + 5 * k) ** 2, c=c, lw=0, zorder=4.5)


def closing_up(ax, t, B):
    """Beat 0: the net appears round the pentagon and folds shut. Beat 1: the turns."""
    if t > B.s(2) + 1.0:
        return
    V, D, F, E, M, (f, v, m) = body()
    t12, t3, tc = 0.9, cue(B, 0, 'three at every'), cue(B, 0, 'close up')
    show = by(t, t12, 0.8)
    u = ease((t - t3 - 0.4) / max(0.8, tc + 1.0 - t3))
    sc = keyed(t, [(t12 - 0.2, 3.1 / FACE_R), (t3 + 0.2, 1.18), (t3 + 0.6, 1.18), (tc + 1.4, 3.05)])
    tip = by(t, t3 - 0.2, tc + 1.6 - t3)
    a = 1 - by(t, B.s(2) - 0.2, 1.0)
    cy = CY + 0.1 * tip
    t1 = [cue(B, 1, x) for x in ('About a face', 'About a corner', 'About an edge', 'Count doing')]
    # the camera of beat 1 rests with the three axes in sight
    rest = max(0.0, t - tc - 1.0)
    sway = about(np.array([0, 1.0, 0]), 0.42 * tip + 0.13 * math.sin(0.55 * rest)) @ about(np.array([1.0, 0, 0]), 0.36 * tip + 0.05 * math.sin(0.4 * rest))
    R = sway @ base_view()
    pers = 0.10 * tip
    zc = 1 - pers * 0.0
    S = Lit(R, CX, cy, sc * zc, pers)
    if u < 1:
        P = folded(u)
        c = -0.0 * u
        for g, Q in P.items():
            al = 1.0 if g == 0 else show
            if al <= 0:
                continue
            pane(ax, S, Q, GLASS if g else mix(GLASS, GOLD, 0.35), lerp(0.10, 0.20, show) * al * (by(t, 0.6, 0.5) if t < 1.2 else 1.0), 2.5)
            S.tube(np.concatenate([np.linspace(Q[i], Q[(i + 1) % 5], 6)[:-1] for i in range(5)]), lerp(0.0062 * 5.1 / sc * 1.05, 0.022, tip), GOLD, sides=6, a=al)
        S.draw(ax, by(t, 0.6, 0.5) if t < 1.2 else 1.0, fog=0.35 * tip, zr=(-1.1, 1.0))
        return
    # beat 1: about a face, a corner, an edge
    G = np.eye(3)
    axes = ((f, 5, FIFTH, t1[0], 3), (V[F[0][0]], 3, THIRD, t1[1], 2), (m, 2, HALFC, t1[2], 2))
    for d, n, col, t0, times in axes:
        for j in range(times):
            G = about(d, 2 * math.pi / n * ease((t - t0 - 0.75 - 0.72 * j) / 0.6)) @ G if t > t0 else G
    lit = by(t, B.s(1), 0.6)
    for k, (d, n, col, t0, times) in enumerate(axes):
        nxt = axes[k + 1][3] if k < 2 else t1[3]
        w = by(t, t0 - 0.1, 0.4) * lerp(1.0, 0.45, by(t, nxt - 0.1, 0.4)) * a
        if t > t1[3]:
            w = a
        rod(S, d, col, w)
    solid(ax, S, G, a, mark=int(F[0][2]))
    S.draw(ax, 1.0, fog=0.35, zr=(-1.1, 1.0))
    for k, (d, n, col, t0, times) in enumerate(axes):
        nxt = axes[k + 1][3] if k < 2 else t1[3]
        w = by(t, t0 + 0.1, 0.4) * (1 - by(t, nxt - (0.35 if k < 2 else 0.8), 0.25))
        txt(ax, 13.2, 4.6, ('by fifths', 'by thirds', 'by halves')[k], w, size=36, color=col, ha='center')
    for k, (num, lab, col) in enumerate(((24, 'by fifths', FIFTH), (20, 'by thirds', THIRD), (15, 'by halves', HALFC), (1, 'doing nothing', WHITE))):
        g = by(t, t1[3] - 0.5 + 0.22 * k, 0.4) * a
        txt(ax, 12.25, 6.3 - 0.8 * k, str(num), g, size=32, color=col, ha='right')
        txt(ax, 12.55, 6.3 - 0.8 * k, lab, g, size=26, color=col)
    g = by(t, cue(B, 1, 'sixty') - 0.1, 0.4) * a
    ax.plot([11.5, 14.4], [3.42, 3.42], color=GREY, lw=1.6, alpha=g)
    txt(ax, 12.25, 2.85, '60', g, size=40, color=WHITE, ha='right')


def planting(ax, t, B):
    """Beat 2: the turns as points."""
    if t < B.s(2) - 0.2 or t > B.s(3) + 1.0:
        return
    Q, kind, (i, j) = icosians()
    P = ball_map(Q)
    out = 1 - by(t, B.s(3) - 0.2, 0.9)
    yaw = 0.42 + 0.13 * math.sin(0.55 * (B.s(2) - cue(B, 0, 'close up') - 1.0)) + 0.16 * (t - B.s(2))
    R = about(np.array([0, 1.0, 0]), yaw) @ about(np.array([1.0, 0, 0]), 0.36) @ base_view()
    sc = lerp(3.05, 4.0, by(t, B.s(2), 2.0))
    small = by(t, B.s(2) - 0.1, 1.4)
    S = Lit(R, CX, CY + 0.1, lerp(3.05, 1.0, small), 0.08)
    solid(ax, S, None, 1.0 * out)
    S.draw(ax, lerp(1.0, 0.55, small), fog=0.35, zr=(-1.1, 1.0), zorder=3)
    ts, t2 = B.s(2) + 0.7, cue(B, 2, 'the long way')
    ang = 2 * np.arccos(np.clip(Q[:, 0], -1, 1))
    full = Q[:, 0] > -0.999
    first = full & (ang <= math.pi + 1e-6)                                # the short way round first; for half-turns one of the two ends
    half = np.abs(ang - math.pi) < 1e-6
    first &= ~half | (P @ np.array([1.0, 0.37, 0.11]) > 0)
    g = np.where(first, ease((t - ts - 1.1 * ang / math.pi) / 0.7), ease((t - t2 - 1.0 * (ang - math.pi) / math.pi - 0.1) / 0.8)) * full
    X = P @ R.T
    dep = X[:, 2]
    x, y = CX + sc * X[:, 0], CY + 0.1 + sc * X[:, 1]
    k = 0.5 + 0.5 * np.clip(dep / 0.8, -1, 1)
    linked = by(t, cue(B, 2, 'so they count'), 0.9) * out
    if linked > 0:
        ok = full[i] & full[j]
        seg = np.stack([np.column_stack([x[i], y[i]]), np.column_stack([x[j], y[j]])], 1)[ok]
        c = np.ones((ok.sum(), 4))
        c[:, :3] = rgb(PALE)
        c[:, 3] = 0.05 + 0.20 * (k[i] + k[j])[ok] / 2
        c[:, 3] *= linked
        ax.add_collection(LineCollection(seg, colors=c, linewidths=0.9, zorder=2))
    col = np.array([rgb({5: FIFTH, 3: THIRD, 2: HALFC, 1: WHITE}[q]) for q in kind])
    shade = BGC + (col - BGC) * (0.42 + 0.58 * k)[:, None]
    o = np.argsort(dep)
    # a ray from the solid to each new point
    for q in o:
        if 0 < g[q] < 1:
            ax.plot([CX, lerp(CX, x[q], g[q])], [CY + 0.1, lerp(CY + 0.1, y[q], g[q])], color=tuple(col[q]), lw=1.6, alpha=0.6 * (1 - g[q]) * out, zorder=2.5)
    px, py = lerp(CX, x, g), lerp(CY + 0.1, y, g)
    ax.scatter(px[o], py[o], s=((9.0 + 6.0 * k) ** 2 * np.where(g > 0, 1, 0))[o], c=np.column_stack([shade, np.full(len(g), out)])[o], lw=0, zorder=4)
    # one turn, made two ways
    pair = by(t, cue(B, 2, 'the short way') - 0.1, 0.4) * (1 - by(t, cue(B, 2, 'a hundred') - 0.2, 0.5))
    if pair > 0:
        d = body()[5][0]
        a1 = int(np.argmin(np.linalg.norm(P - d * 0.2, axis=1)))
        a2 = int(np.argmin(np.linalg.norm(P + d * 0.8, axis=1)))
        for q, tt in ((a1, 0), (a2, t2)):
            w = pair * (1 if q == a1 else by(t, t2 + 0.6, 0.5))
            ax.plot([CX, x[q]], [CY + 0.1, y[q]], color=WHITE, lw=3.0, alpha=0.85 * w, zorder=5)
            glowdot(ax, x[q], y[q], WHITE, w, ms=15, zorder=6)
    ax.add_patch(mp.Circle((CX, CY + 0.1), sc, fc='none', ec=WHITE, lw=1.8, ls=(0, (2, 4)), alpha=0.7 * linked, zorder=2))
    txt(ax, 15.3, 1.95, '120', by(t, cue(B, 2, 'a hundred'), 0.5) * out, size=44, color=WHITE, ha='right')
    txt(ax, 15.3, 1.0, 'the last is one full turn: the rim', linked, size=22, color=GREY, ha='right')


BGC = rgb(BG)


@lru_cache(maxsize=1)
def product():
    """Signs for which a fifth about the face's middle and then a third about its corner is the half-turn about the edge between."""
    _, _, _, _, _, (f, v, m) = body()
    for s1, s2 in itertools.product((1, -1), repeat=2):
        if np.abs(about(v, s2 * 2 * math.pi / 3) @ about(f, s1 * 2 * math.pi / 5) - about(m, math.pi)).max() < 1e-9:
            return s1, s2
    raise ValueError


@lru_cache(maxsize=1)
def painted():
    """The face that stays best in sight through both ways of turning."""
    V, D, F, E, M, (f, v, m) = body()
    s1, s2 = product()
    R = about(np.array([0, 1.0, 0]), 0.30) @ about(np.array([1.0, 0, 0]), 0.30) @ facing((f + v + m) / np.linalg.norm(f + v + m), f)
    A = about(f, s1 * 2 * math.pi / 5)
    seen = lambda G, q: (R @ G @ D[q])[2]
    return max(range(12), key=lambda q: min(seen(G, q) for G in (np.eye(3), A, about(m, math.pi))) - 2 * (abs(D[q] @ f) > 0.99))


def multiply(ax, t, B):
    """Beat 3: two turns are a third."""
    if t < B.s(3) - 0.2 or t > B.s(4) + 0.9:
        return
    V, D, F, E, M, (f, v, m) = body()
    a = by(t, B.s(3) - 0.1, 0.9)
    out = 1 - by(t, B.s(4) - 0.2, 0.8)
    s1, s2 = product()
    t5, t3, t2, tl = cue(B, 3, 'A fifth'), cue(B, 3, 'then a third'), cue(B, 3, 'the same way') + 0.1, B.e(3) + 9.0
    G1 = about(v, s2 * 2 * math.pi / 3 * ease((t - t3 - 0.2) / 1.0)) @ about(f, s1 * 2 * math.pi / 5 * ease((t - t5 - 0.2) / 1.0))
    G2 = about(m, math.pi * ease((t - t2 - 0.4) / 1.2))
    if t > tl + 0.2:                                                      # and round again, the other way about
        w = ease((t - tl - 0.2) / 1.0)
        G1 = about(f, s1 * 2 * math.pi / 5 * w) @ G1
        G2 = about(f, s1 * 2 * math.pi / 5 * w) @ G2
    k = painted()
    sway = about(np.array([0, 1.0, 0]), 0.30 + 0.06 * math.sin(0.8 * (t - B.s(3)))) @ about(np.array([1.0, 0, 0]), 0.30)
    R = sway @ facing((f + v + m) / np.linalg.norm(f + v + m), f)
    g2 = by(t, t2 - 0.5, 0.8)
    x1, x2 = lerp(CX, 4.4, g2), 11.6
    for cx, G, al, rods in ((x1, G1, a * out, ((f, FIFTH, by(t, t5 - 0.2, 0.4)), (v, THIRD, by(t, t3 - 0.2, 0.4)))), (x2, G2, g2 * out, ((m, HALFC, 1.0),))):
        if al <= 0:
            continue
        S = Lit(R, cx, 4.7, lerp(2.9, 2.55, g2), 0.10)
        for d, col, w in rods:
            rod(S, d, col, al * w, L=1.35)
        solid(ax, S, G, al, lit={k: YELLOW}, mark=int(F[k][0]))
        S.draw(ax, 1.0, fog=0.35, zr=(-1.1, 1.0))
    if g2 > 0:
        txt(ax, x1, 1.25, 'a fifth, then a third', by(t, t2 - 0.2, 0.5) * out, size=30, color=WHITE, ha='center')
        txt(ax, x2, 1.25, 'a half', by(t, cue(B, 3, 'is a half') - 0.1, 0.5) * out, size=30, color=HALFC, ha='center')
        txt(ax, 8.0, 4.7, '=', by(t, cue(B, 3, 'is a half') - 0.1, 0.5) * out, size=54, color=WHITE, ha='center')


@lru_cache(maxsize=1)
def step_powers():
    """The rose's outermost point, and a check that 6, 10 and 15 steps turn the drawn points by a fifth, a third and a half, and 31 by one notch."""
    from sec.p5_circle import planes
    Q, step, _, _ = planes()
    c = Q[1] @ np.array([1, 1j])
    p = np.arange(240)
    want = {6: 1 / 5, 10: 1 / 3, 15: 1 / 2, 31: 1 + 1 / 30}
    for n in range(1, 32):
        p = step[p]
        if n in want:
            assert np.abs(c[p] - c * np.exp(2j * math.pi * want[n])).max() < 1e-9
    k = int(np.argmax(np.abs(c) - 1e-3 * np.abs(np.angle(c))))
    return c, k


def stepping(u, every, move, most):
    """Steps taken u seconds after the first began, each a move and a rest, `most` of them."""
    if u <= 0:
        return 0.0
    k = math.floor(u / every)
    return min(float(most), k + ease((u / every - k) / move))


def thirtieth(ax, t, B):
    """Beat 4: a fifth, a third and a half on the rose, and the notch left over."""
    if t < B.s(4) - 0.3 or t > B.s(5) + 1.0:
        return
    c, k = step_powers()
    a = by(t, B.s(4) - 0.2, 0.9)
    out = 1 - by(t, B.s(5) - 0.2, 0.9)
    t5, t3, tm = cue(B, 4, 'home in five'), cue(B, 4, 'home in three'), cue(B, 4, 'change its')
    u5, u3, u2, once, notch = (cue(B, 4, x) for x in ("that's a fifth", 'a third, and', 'and a half', 'once round', 'One notch'))
    parts = ((u5, 1 / 5, FIFTH, 'a fifth'), (u3, 1 / 3, THIRD, 'a third'), (u2 + 0.1, 1 / 2, HALFC, 'a half'))
    R0 = 2.75
    total = sum(p * ease((t - t0) / 0.95) for t0, p, _, _ in parts)
    turn = 2 * math.pi * total
    all_done = t > u2 + 1.2
    first = 2 * math.pi / 30 * ease((t - B.s(4) - 1.5) / 0.9)               # one step of the rose, before it is taken apart
    rose(ax, 2 * math.pi / 30 if all_done else turn + (first if t < t5 else 0), a * out, CX, CY, R0, links=0.16)
    # the two factors, a small solid on either side, and the sign
    V, D, F, E, M, (f, v, m) = body()
    away = 1 - by(t, u5 - 0.7, 0.6)
    for cx, d, n, col, t0, lab in ((2.4, f, 5, FIFTH, t5, 'home in five'), (13.6, v, 3, THIRD, t3, 'home in three')):
        w = by(t, t0 - 0.35, 0.5) * out * away
        if w > 0:
            Rv = about(np.array([0, 1.0, 0]), 0.35) @ about(np.array([1.0, 0, 0]), 0.30) @ facing(d, m)
            S = Lit(Rv, cx, CY + 0.2, 1.45, 0.10)
            rod(S, d, col, w)
            solid(ax, S, about(d, 2 * 2 * math.pi / n * stepping(t - t0 - 0.1, 0.62, 0.8, n)), w,      # an icosian of order n turns the solid by two n-ths
                   mark=int(F[0][2]), r=0.026)
            S.draw(ax, 1.0, fog=0.35, zr=(-1.1, 1.0))
            txt(ax, cx, CY - 2.0, lab, w, size=28, color=col, ha='center')
    w = by(t, tm, 0.4) * out * away
    txt(ax, CX, CY - 3.45, 'and the sign flips', w, size=28, color=HALFC, ha='center')
    # the three pieces of a turn, laid one after another round the rose
    z0 = np.angle(c[k])
    at, rr = 0.0, 3.05
    fade = 1.0
    for n, (t0, p, col, lab) in enumerate(parts):
        g = ease((t - t0) / 0.95)
        if g > 0:
            q = np.linspace(z0 + 2 * math.pi * at, z0 + 2 * math.pi * (at + p * g), 160)
            r = rr + 0.62 * (q - z0) / (2 * math.pi)
            glow(ax, CX + r * np.cos(q), CY + r * np.sin(q), col, a * out, lw=9, r=1, zorder=5)
            mid = at + (p / 2 if n < 2 else 0.12)
            h = z0 + 2 * math.pi * mid
            rl = rr + 0.62 * mid + 0.75
            txt(ax, CX + rl * math.cos(h) + (0.55 * np.sign(round(math.cos(h), 2))), CY + rl * math.sin(h), lab, by(t, t0 + 0.2, 0.4) * out, size=30, color=col, ha='center')
        at += p
    see = by(t, B.s(4) + 0.3, 0.4) * (1 - by(t, t5 - 0.6, 0.3)) + by(t, t5 - 0.2, 0.4)
    z = R0 * np.exp(1j * (z0 + turn + (first if t < t5 - 0.25 else 0)))
    glowdot(ax, CX + z.real, CY + z.imag, WHITE, a * out * see, ms=13, zorder=8)
    g = by(t, once + 0.2, 0.5) * out
    if g > 0:                                                             # the overlap: one notch
        q = np.linspace(z0, z0 + 2 * math.pi / 30, 20)
        o = np.concatenate([[0], 4.25 * np.exp(1j * q), [0]])
        ax.fill(CX + o.real, CY + o.imag, color=WHITE, alpha=(0.42 + 0.18 * math.sin(4 * (t - once))) * g, lw=0, zorder=4)
        txt(ax, CX + 4.45, CY + 0.95, 'one notch', by(t, once + 0.9, 0.5) * out, size=32, color=WHITE, ha='left')


# ------------------------------------------------------------------------------------------------------- the ball, beats 5, 6

def globe(ax, R, cx, cy, sc, a, grid=0.0, edges=0.0):
    """The ball with its fifteen mirrors, or with the edges of the solid blown up onto it."""
    ax.add_patch(mp.Circle((cx, cy), sc, fc='#101827', ec=DIM, lw=1.6, alpha=a, zorder=2))
    V, D, F, E, M, _ = body()
    if grid > 0:
        seen = []
        th = np.linspace(0, 2 * math.pi, 181)
        for n in M:
            if any(abs(n @ s) > 1 - 1e-9 for s in seen):
                continue
            seen.append(n)
            e1 = np.cross(n, [0.31, 0.52, 0.79])
            e1 /= np.linalg.norm(e1)
            C = (np.cos(th)[:, None] * e1 + np.sin(th)[:, None] * np.cross(n, e1)) @ R.T
            arc(ax, C, cx, cy, sc, PALE, a * grid, 1.6)
    if edges > 0:
        for i, j in E:
            C = np.linspace(V[i], V[j], 14)
            C = (C / np.linalg.norm(C, axis=1, keepdims=True)) @ R.T
            arc(ax, C, cx, cy, sc, PALE, a * edges, 1.8)


def arc(ax, C, cx, cy, sc, col, a, lw, zorder=3):
    f = C[:, 2] >= 0
    for s, al in ((f, 0.75), (~f, 0.14)):
        x, y = np.where(s, cx + sc * C[:, 0], np.nan), np.where(s, cy + sc * C[:, 1], np.nan)
        ax.plot(x, y, color=col, lw=lw, alpha=al * a, zorder=zorder)


def slerp(p, q, n=16):
    P = np.linspace(p, q, n)
    return P / np.linalg.norm(P, axis=1, keepdims=True)


def wedge(ax, x, y, r, a0, a1, col, a, zorder=5):
    if a > 0 and a1 > a0:
        ax.add_patch(mp.Wedge((x, y), r, math.degrees(a0), math.degrees(a1), fc=col, ec=BG, lw=1.5, alpha=0.9 * a, zorder=zorder))


BALLX, BALLR = 5.1, 3.25


def ball_view(t, B):
    f, v, m = body()[5]
    return about(np.array([0, 1.0, 0]), -0.55 + 0.035 * (t - B.s(5))) @ about(np.array([1.0, 0, 0]), 0.16) @ facing((f + v + m) / np.linalg.norm(f + v + m), v - f)


def bend(ax, t, B):
    """Beat 5: the mirrors, one little triangle, and its corners laid along a line."""
    if t < B.s(5) - 0.2 or t > B.s(6) + 0.8:
        return
    V, D, F, E, M, (f, v, m) = body()
    a = by(t, B.s(5) - 0.1, 0.9)
    out = 1 - by(t, B.s(6) - 0.2, 0.7)
    R = ball_view(t, B)
    tm, tt, h2, h3, h5, flat, over, bendt = (cue(B, 5, x) for x in ('Cut the ball', 'Each little', 'of a half,', 'a third and', 'a fifth of a', "they'd make", 'These run', 'that bends'))
    grid = by(t, tm, 1.0) * (1 - 0.75 * by(t, bendt, 0.8)) * out
    globe(ax, R, BALLX, 4.5, BALLR, a if t < B.s(6) else 1.0, grid=grid, edges=max(1 - by(t, tm, 0.8), by(t, bendt, 0.8)))
    lit = by(t, tt, 0.5) * out
    T = [f, v, m]
    if lit > 0:
        C = np.concatenate([slerp(f, v), slerp(v, m)[1:], slerp(m, f)[1:]]) @ R.T
        ax.fill(BALLX + BALLR * C[:, 0], 4.5 + BALLR * C[:, 1], color=YELLOW, alpha=0.40 * lit, lw=0, zorder=4)
        ax.plot(BALLX + BALLR * C[:, 0], 4.5 + BALLR * C[:, 1], color=YELLOW, lw=3.0, alpha=lit, zorder=5)
        # its corners: a wedge in the plane that touches the ball there
        for p, q1, q2, col, t0 in ((m, v, f, HALFC, h2), (v, f, m, THIRD, h3), (f, v, m, FIFTH, h5)):
            g = by(t, t0 - 0.1, 0.4) * lit
            if g > 0:
                w1, w2 = (q - (q @ p) * p for q in (q1, q2))
                w1, w2 = w1 / np.linalg.norm(w1), w2 / np.linalg.norm(w2)
                W = np.concatenate([[p], p + 0.20 * slerp(w1, w2, 14)])
                W = (W / np.linalg.norm(W, axis=1, keepdims=True)) @ R.T
                ax.fill(BALLX + BALLR * W[:, 0], 4.5 + BALLR * W[:, 1], color=col, alpha=0.95 * g, lw=0, zorder=6)
    # the corners side by side
    X, Y, r = 12.2, 4.0, 2.3
    base = by(t, h2 - 0.2, 0.5) * out
    ax.plot([X - r - 0.5, X + r + 0.5], [Y, Y], color=WHITE, lw=2.2, alpha=0.9 * base, zorder=4)
    at = 0.0
    for t0, ang, col, lab in ((h2, math.pi / 2, HALFC, 'a half'), (h3, math.pi / 3, THIRD, 'a third'), (h5, math.pi / 5, FIFTH, 'a fifth')):
        g = by(t, t0, 0.6)
        wedge(ax, X, Y, r, at, at + ang * g, col, out)
        h = at + ang / 2
        txt(ax, X + (r + 0.75) * math.cos(h), Y + (r + 0.45) * math.sin(h), lab, by(t, t0 + 0.2, 0.4) * out, size=28, color=col, ha='center')
        at += ang
    g = by(t, flat, 0.5) * out
    if g > 0:
        q = np.linspace(0, math.pi * by(t, flat, 1.2), 60)
        ax.plot(X + 1.05 * np.cos(q), Y + 1.05 * np.sin(q), color=WHITE, lw=3.2, alpha=g, zorder=7)
        txt(ax, X, Y - 0.55, 'one half-turn', g * (1 - by(t, over - 0.2, 0.3)), size=28, ha='center')
    g = by(t, over, 0.5) * out
    if g > 0:
        wedge(ax, X, Y, r + 0.35, math.pi, math.pi * 31 / 30, WHITE, g * (0.75 + 0.25 * math.sin(4 * (t - over))), zorder=8)
        txt(ax, X - r + 0.1, Y - 0.85, 'a thirtieth over', g, size=30, color=WHITE, ha='center')


@lru_cache(maxsize=1)
def turns60():
    """The sixty turns as matrices."""
    Q, kind, _ = icosians()
    out = [np.eye(3)]
    for q in Q:
        s = np.linalg.norm(q[1:])
        if s > 1e-9:
            M = about(q[1:] / s, 2 * math.acos(np.clip(q[0], -1, 1)))
            if not any(np.abs(M - N).max() < 1e-9 for N in out):
                out.append(M)
    assert len(out) == 60
    return np.array(out)


def klein_number(p):
    """Klein's H^3 / (1728 f^5) at the direction p of the solid's ball: 1 on the edges, 0 at the corners, infinite at the faces' middles."""
    V, D, F, E, M, (f, v, m) = body()
    if (D @ p).max() > 1 - 1e-7:
        return complex(-1e30)
    A = facing(f, None)
    # turn the solid so that Klein's twelve points are the faces' middles: 0 and infinity on the axis, and a real root of f on the ring
    z = lambda d: complex(d[0], d[1]) / (1 - d[2] + 1e-15)
    ring = sorted((abs(z(A @ d)), i) for i, d in enumerate(D) if abs(d @ f) < 0.99)
    w0 = z(A @ D[ring[0][1]])
    want = (PHI ** -5 * 0 + ((-11 + 125 ** 0.5) / 2)) ** 0.2              # x^10 + 11 x^5 - 1 = 0
    x = z(A @ p) / w0 * want
    f12 = x * (x ** 10 + 11 * x ** 5 - 1)
    h20 = -(x ** 20 + 1) + 228 * (x ** 15 - x ** 5) - 494 * x ** 10
    return h20 ** 3 / (1728 * f12 ** 5) if abs(f12) > 1e-300 else complex(-1e30)


def number_place(s):
    """The number on the line: 1 (edges) at 0, 0 (corners) at 1, minus infinity (faces) at 2. Its cube root is what is laid out: near a corner the number is a cube, so the bead
    moves with the points."""
    s = s.real
    return 1 - np.cbrt(s) if s >= 0 else 1 + 2 / math.pi * math.atan(np.cbrt(-s))


def copies(ax, t, B):
    """Beat 6: sixty copies of one point, their three meetings, and the number that changes."""
    if t < B.s(6) - 0.1 or t > cue(B, 7, "what's left") + 1.3:
        return
    f, v, m = body()[5]
    out = 1 - by(t, B.s(7) - 0.3, 0.7)
    ts, te, tv, tf, ta, tt, sq, cu, fi = (cue(B, 6, x) for x in ('and slide', 'of an edge', 'the corners', 'of a face', 'All the way', 'so the three', 'a square', 'a cube', 'a fifth power'))
    R = ball_view(t, B)
    cx = BALLX
    globe(ax, R, cx, 4.5, BALLR, out, edges=1.0)
    mid = f + 0.8 * v + 0.9 * m
    mid /= np.linalg.norm(mid)
    a0 = by(t, B.s(6) + 0.1, 0.5)
    keys = [(B.s(6), mid), (ts, mid), (te + 0.35, m), (te + 0.9, m), (tv + 0.35, v), (tv + 0.9, v), (tf + 0.35, f), (ta - 0.1, f), (ta + 1.2, v), (tt - 0.2, m)]
    p = keys[-1][1]
    if t <= keys[0][0]:
        p = keys[0][1]
    for (u0, p0), (u1, p1) in zip(keys, keys[1:]):
        if u0 <= t < u1:
            p = p0 + (p1 - p0) * ease((t - u0) / max(1e-6, u1 - u0))
    p = p / np.linalg.norm(p)
    if t < ts:                                                            # it is alive before it slides
        p = about(mid, 1.4 * (t - B.s(6))) @ (mid + 0.05 * (v - f))
        p /= np.linalg.norm(p)
    P = (turns60() @ p) @ R.T
    near = [abs(p @ q) for q in (m, v, f)]
    col = WHITE
    for q, c in ((m, HALFC), (v, THIRD), (f, FIFTH)):
        col = mix(col, c, ease((p @ q - 0.985) / 0.0148))
    grow = by(t, B.s(6) + 0.2, 0.9)
    trio = by(t, tt - 0.1, 0.6)
    if trio < 1:
        front = P[:, 2] >= 0
        for s, al, ms in ((~front, 0.25, 7), (front, 1.0, 11)):
            ax.plot(cx + BALLR * P[s, 0], 4.5 + BALLR * P[s, 1], 'o', ms=ms, color=col, mec='none', alpha=al * grow * out * (1 - trio), zorder=6)
    if trio > 0:                                                          # all three families at once
        for q, c, tc in ((m, HALFC, sq), (v, THIRD, cu), (f, FIFTH, fi)):
            Z = (turns60() @ q) @ R.T
            front = Z[:, 2] >= 0
            hot = by(t, tc - 0.1, 0.3) * (1 - by(t, tc + 0.7, 0.5))
            for s, al, ms in ((~front, 0.25, 8), (front, 1.0, 12 + 5 * hot)):
                ax.plot(cx + BALLR * Z[s, 0], 4.5 + BALLR * Z[s, 1], 'o', ms=ms, color=c, mec='none', alpha=al * trio * out, zorder=6)
    # the meetings, counted, and the number on its line
    X0, DX, Y = 10.2, 2.35, 3.7
    line = by(t, ta - 0.2, 0.6) * out
    ax.plot([X0 - 0.5, X0 + 2 * DX + 0.5], [Y, Y], color=GREY, lw=2.2, alpha=0.85 * line, zorder=3)
    for n, (lab, how, c, t0) in enumerate((('30', 'in twos', HALFC, te), ('20', 'in threes', THIRD, tv), ('12', 'in fives', FIFTH, tf))):
        g = by(t, t0 + 0.3, 0.4) * out
        lift = by(t, tt, 0.7)
        txt(ax, X0 + n * DX, Y + 0.75, lab, g, size=40, color=c, ha='center')
        txt(ax, X0 + n * DX, Y - 0.65, how, g, size=26, color=c, ha='center')
        ax.plot([X0 + n * DX], [Y], 'o', ms=11, color=c, mec='none', alpha=line, zorder=4)
    if line > 0 and t < tt + 0.6:
        s = number_place(klein_number(p))
        glowdot(ax, X0 + DX * min(2.0, max(0.0, s)), Y, WHITE, line * (1 - by(t, tt, 0.6)), ms=14, zorder=8)
        txt(ax, X0 + DX, Y - 1.5, 'one number, changing', line * (1 - by(t, tt, 0.5)), size=26, ha='center')
    if t > sq - 0.3:
        parts = [(r'$T^2$', HALFC, sq), (r'$+$', WHITE, cu), (r'$H^3$', THIRD, cu), (r'$=$', WHITE, fi), (r'$1728\,f^5$', FIFTH, fi)]
        stay = by(t, B.s(7) - 0.1, 0.8)
        x, rend, inv = lerp(9.75, 5.6, stay), ax.figure.canvas.get_renderer(), ax.transData.inverted()
        for s, c, t0 in parts:
            tt_ = ax.text(0, 0, s, fontsize=40, alpha=0)
            bb = tt_.get_window_extent(rend)
            w = inv.transform((bb.x1, 0))[0] - inv.transform((bb.x0, 0))[0]
            tt_.remove()
            txt(ax, x, lerp(6.6, 8.1, stay), s, by(t, t0 - 0.1, 0.4) * (1 - by(t, cue(B, 7, "what's left") + 0.6, 0.6)), size=40, color=c, zorder=9)
            x += w + 0.28


# --------------------------------------------------------------------------------------------------- the sharp point, beat 7

@lru_cache(maxsize=1)
def sharp():
    """The real points of x^2 + y^3 + z^5 = 0 out to a fixed size: the curve at the rim, carried in to the point by the equation's own scaling (15, 10, 6)."""
    psi = np.linspace(0.75 * math.pi, 1.75 * math.pi, 90)
    psi = 1.25 * math.pi + 0.5 * math.pi * np.sin((psi - 1.25 * math.pi))
    u, v = np.cos(psi), np.sin(psi)
    w = np.sqrt(np.maximum(0, -(u + v)))
    y, z = np.cbrt(u), np.sign(v) * np.abs(v) ** 0.2
    loop = np.concatenate([np.column_stack([w, y, z]), np.column_stack([-w, y, z])[::-1][1:]])
    s = np.linspace(0, 1, 46) ** 1.1
    t = s ** (1 / 7.0)
    t[0] = 0
    P = np.stack([t[:, None] ** 15 * loop[None, :, 0], t[:, None] ** 10 * loop[None, :, 1], t[:, None] ** 6 * loop[None, :, 2]], -1)
    assert np.abs(P[..., 0] ** 2 + P[..., 1] ** 3 + P[..., 2] ** 5).max() < 1e-9
    return P, loop


@lru_cache(maxsize=1)
def bubble(n=260):
    """A soap bubble in gold light, as a picture."""
    y, x = np.mgrid[1:-1:1j * n, -1:1:1j * n]
    r2 = x * x + y * y
    z = np.sqrt(np.maximum(0, 1 - r2))
    d = np.clip(x * LIGHT[0] + y * LIGHT[1] + z * LIGHT[2], 0, 1)
    sp = np.clip(x * HALF[0] + y * HALF[1] + z * HALF[2], 0, 1) ** 60
    rim = (1 - z) ** 2.2
    c = rgb(GOLD)[None, None] * (0.42 + 0.62 * d)[..., None] + rim[..., None] * np.array([0.95, 0.80, 0.50]) * 0.6 + sp[..., None]
    a = np.clip(0.55 + 0.45 * rim + 0.8 * sp, 0, 1) * np.clip((1 - np.sqrt(r2)) * n / 3, 0, 1)
    return np.concatenate([np.clip(c, 0, 1), a[..., None]], -1)


@lru_cache(maxsize=1)
def near_by(d=0.55):
    """The places of the real slice at the distance d from the point."""
    _, loop = sharp()
    lo, hi = np.zeros(len(loop)), np.ones(len(loop))
    far = lambda k: np.sqrt((k ** 15 * loop[:, 0]) ** 2 + (k ** 10 * loop[:, 1]) ** 2 + (k ** 6 * loop[:, 2]) ** 2)
    assert far(hi).min() > d
    for _ in range(60):
        k = (lo + hi) / 2
        lo, hi = np.where(far(k) < d, k, lo), np.where(far(k) < d, hi, k)
    k = (lo + hi) / 2
    return np.column_stack([k ** 15 * loop[:, 0], k ** 10 * loop[:, 1], k ** 6 * loop[:, 2]])


def tip(ax, t, B):
    """Beat 7: the sharp point, the room round it, and the eight bubbles."""
    if t < B.s(7) - 0.1 or t > B.s(8) + 0.9:
        return
    P, loop = sharp()
    a = by(t, B.s(7) + 0.2, 0.9)
    out = 1 - by(t, B.s(8) - 0.2, 0.8)
    tw, tg, tp, tr, tsm, te = (cue(B, 7, x) for x in ("what's left", 'one small distance', 'Poinc', 'the room', 'Smooth the', 'touching in'))
    room = by(t, tp - 0.3, 0.8) * (1 - by(t, tsm - 0.3, 0.6))
    u = t - B.s(7)
    R = rot3(0.22 + 0.34 * math.sin(0.42 * u + 0.6), 0.20 + 0.05 * math.sin(0.3 * u))
    bub = by(t, tsm, 0.7)
    al = a * out * (1 - by(t, tp - 0.3, 0.8)) + 0.0
    sc, cx, cy = 3.7, CX, 5.8
    model = lambda A: np.stack([A[..., 0], (A[..., 1] + A[..., 2]) / 2 ** 0.5, (A[..., 1] - A[..., 2]) / 2 ** 0.5], -1) @ R.T       # the point up, the rest below it
    page = lambda A: (lambda q: (cx + sc * q[..., 0], cy + sc * q[..., 1]))(model(A))
    if al > 0.01:
        Q = model(P)
        N = np.cross(np.gradient(Q, axis=0), np.gradient(Q, axis=1))
        N /= np.linalg.norm(N, axis=-1, keepdims=True) + 1e-12
        N = np.where(N[..., 2:3] < 0, -N, N)
        rr = np.linspace(0, 1, P.shape[0])[:, None, None]
        c = (rgb('#cfe9f5') * (1 - rr) + rgb('#2a5788') * rr) * (0.34 + 0.72 * np.clip(N @ LIGHT, 0, 1))[..., None] + 0.28 * (np.clip(N @ HALF, 0, 1) ** 30)[..., None]
        c = BGC + (np.clip(c, 0, 1) - BGC) * al
        c = np.concatenate([c, np.ones(c.shape[:2] + (1,))], -1)
        XY = np.stack([cx + sc * Q[..., 0], cy + sc * Q[..., 1]], -1)
        tri = lambda G: np.concatenate([np.stack([G[:-1, :-1], G[1:, :-1], G[1:, 1:]], 2).reshape(-1, 3, G.shape[-1]), np.stack([G[1:-1, :-1], G[2:, 1:], G[1:-1, 1:]], 2).reshape(-1, 3, G.shape[-1])])
        z = Q[..., 2]
        zq = np.concatenate([(z[:-1, :-1] + z[1:, :-1] + z[1:, 1:]).ravel() / 3, (z[1:-1, :-1] + z[2:, 1:] + z[1:-1, 1:]).ravel() / 3])
        o = np.argsort(zq, kind='stable')
        ax.add_artist(Skin(tri(XY)[o], tri(c)[o], 3))
        for k in range(6, P.shape[0], 5):                                 # the same curve, smaller and smaller, down to the point
            ax.plot(XY[k, :, 0], XY[k, :, 1], color=WHITE, lw=0.9, alpha=0.16 * al, zorder=3.5)
        x, y = page(np.zeros(3))
        glowdot(ax, x, y, WHITE, al, ms=11, zorder=6)
        txt(ax, 15.3, 1.0, 'a real slice', by(t, B.s(7) + 0.8, 0.5) * (1 - by(t, tp - 0.4, 0.4)), size=22, color=GREY, ha='right')
        at = lambda k: np.column_stack([k ** 15 * loop[:, 0], k ** 10 * loop[:, 1], k ** 6 * loop[:, 2]])
        w = ((u - 0.8) / 1.5)                                             # a ring runs in and closes on the point, twice
        if 0 < w < 2 and t < tg:
            s = 1 - (w % 1.0)
            x, y = page(at(max(s, 1e-3) ** (1.1 / 7)))
            glow(ax, x, y, YELLOW, al * min(1.0, 5 * s, 6 * (1 - s)), lw=3.4, r=2, zorder=7)
        g = by(t, tg - 0.2, 0.5) * al
        if g > 0:
            x, y = page(near_by())
            n = max(3, int(len(x) * by(t, tg - 0.1, 1.2)))
            glow(ax, x[:n], y[:n], YELLOW, g, lw=4, r=2, zorder=7)
            glowdot(ax, x[n - 1], y[n - 1], WHITE, g, ms=13, zorder=8)
    if room > 0:                                                          # recall: out by one wall, in by the one opposite
        V, D, F, E, M, (f, v, m) = body()
        Rv = about(np.array([0, 1.0, 0]), 0.25 * math.sin(0.7 * (t - tp))) @ facing(D[0], None, to=(0.90, 0.14, 0.42))
        S = Lit(Rv, CX, 4.5, lerp(1.2, 3.0, by(t, tp - 0.3, 1.0)), 0.10)
        solid(ax, S, None, room * out, lit={0: YELLOW, 6: PURPLE}, glass=0.16, zorder=5)
        c = V[F[0]].mean(0)
        w = ((t - tr + 0.4) / 1.5) % 1.0
        z = c * (2.4 * w - 1.2)
        S.ball(z, 0.08 * min(1.0, 8 * min(w, 1 - w)), WHITE, n=8, bias=0.05, a=room * out)
        S.draw(ax, 1.0, fog=0.35, zr=(-1.1, 1.0), zorder=5)
    if bub > 0:                                                           # E eight's diagram: arms of two, four and one from the third bubble
        r = 0.86
        C = [np.array([(k - 3) * 2 * r, 0.0, 0.0]) for k in range(7)] + [np.array([(2 - 3) * 2 * r, 2 * r, 0.0])]
        links = [(k, k + 1) for k in range(6)] + [(2, 7)]
        Rb = rot3(0.30 * math.sin(0.6 * (t - tsm)), 0.12)
        S = Lit(Rb, CX, 3.9, 1.0, 0.03)
        open_ = ease((t - tsm) / 1.4)
        q = S.project(np.array(C) * open_)
        order = [2, 1, 3, 7, 0, 4, 5, 6]
        for k in np.argsort(q[:, 2]):
            g = ease((t - tsm - 0.15 * order.index(k)) / 0.7)
            rad = r * g * lerp(0.6, 1.0, open_)
            if rad > 0.02:
                ax.imshow(bubble(), extent=(q[k, 0] - rad, q[k, 0] + rad, q[k, 1] - rad, q[k, 1] + rad), alpha=out, zorder=6, interpolation='bilinear', aspect='auto')
        ax.set_xlim(0, 16)
        ax.set_ylim(0, 9)
        g = by(t, te, 0.8) * out
        if g > 0:
            for i, j in links:
                ax.plot([q[i, 0], lerp(q[i, 0], q[j, 0], g)], [q[i, 1], lerp(q[i, 1], q[j, 1], g)], color=WHITE, lw=4, alpha=g, zorder=8)
            ax.plot(q[:, 0], q[:, 1], 'o', ms=13, color=WHITE, mec='none', alpha=g, zorder=9)
        txt(ax, 15.3, 1.0, 'schematic', by(t, tsm + 0.5, 0.5) * out, size=22, color=GREY, ha='right')


# ------------------------------------------------------------------------------------------------------- the tower, beats 8, 9

FLOORS = (5, 25, 125)
FH = 1.75                                                                # the height of a floor, in circle radii


@lru_cache(maxsize=None)
def doubling(N):
    """1, 2, 4, 8, ... round the circle cut into N, until home; checked: every point that the floor below does not have, once."""
    out = [1]
    while out[-1] * 2 % N != 1:
        out.append(out[-1] * 2 % N)
    assert sorted(out) == [k for k in range(N) if k % 5]
    return np.array(out)


def ring_at(k, m, N):
    """The point m of N on the floor k: home (m = 0) at the back, which is up on the page when seen from above."""
    th = math.pi / 2 + 2 * math.pi * np.asarray(m, float) / N
    return np.stack([np.cos(th), np.full_like(th, k * FH), -np.sin(th)], -1)


def tower_view(t, B):
    """yaw, pitch, the floor in the middle, its place on the page, scale."""
    t8, t9, t10 = B.s(8), B.s(9), B.s(10)
    c5, c25, c125, let, meets, proved = (cue(B, 8, x) for x in ('cut in five', 'Cut each', 'and again', 'the prime two', 'it meets', "That's proved"))
    one = cue(B, 10, 'One face')
    keys = [(t8 - 0.2, (0.0, math.pi / 2, 0.0, CX, CY, 3.1)), (c5 + 0.6, (0.0, math.pi / 2, 0.0, CX, CY, 3.1)), (c125 + 0.6, (0.0, 0.62, 1.0, CX, CY + 0.2, 2.0)),
            (let + 0.4, (0.10, 0.72, 0.6, CX, CY + 0.2, 2.6)), (meets + 0.5, (0.25, 0.86, 2.0, CX, CY + 0.35, 3.3)), (proved + 0.4, (0.35, 0.90, 2.0, CX, CY + 0.35, 3.3)),
            (t9 + 0.6, (0.35, 0.62, 1.0, 6.2, CY + 0.15, 2.02)), (t10 - 0.2, (0.60, 0.62, 1.0, 6.2, CY + 0.15, 2.02)), (one + 0.2, (0.0, math.pi / 2, 0.0, CX, CY, 3.1))]
    return keyed(t, keys)


def tower(ax, t, B):
    """Beats 8 to 10: the floors, the walk of two, the hands, and back to the ground."""
    t8, t9, t10 = B.s(8), B.s(9), B.s(10)
    if t < t8 - 0.2:
        return
    yaw, pitch, mid, px, py, sc = tower_view(t, B)
    R = rot3(yaw, pitch)
    c = np.array([0, mid * FH, 0]) @ R.T
    place = lambda P: ((np.asarray(P) @ R.T) - c)[..., :2] * sc + np.array([px, py])
    c5, c25, c125, let, meets, home, proved = (cue(B, 8, x) for x in ('cut in five', 'Cut each', 'and again', 'the prime two', 'it meets', 'comes home', "That's proved"))
    one = cue(B, 10, 'One face')
    up = (by(t, t8 - 0.1, 0.7), by(t, c25 + 0.2, 0.7), by(t, c125, 0.7))
    walk_t = ((let + 0.3, let + 2.6), (let + 0.3, let + 3.4), (let + 0.3, home + 0.6))
    hands = by(t, t9 + 0.2, 0.7) * (1 - by(t, t10 - 0.1, 0.5))
    leave = by(t, t10 + 0.1, 0.9)
    q = np.linspace(0, 1, 241)
    for k, N in enumerate(FLOORS):
        a = up[k] * (1.0 if k == 0 else 1 - leave)
        if a <= 0:
            continue
        C = place(ring_at(k, q, 1))
        ax.plot(C[:, 0], C[:, 1], color=YELLOW, lw=2.6 if hands > 0 else 1.9, alpha=a * lerp(0.6, 1.0, hands) * (1 if t < one else 1 - by(t, one + 0.1, 0.8)), zorder=3 + k)
        if k > 0 and hands < 1:                                           # the points of the floor below are still here: threads
            M5 = np.arange(0, N, 5)
            X, Y = place(ring_at(k, M5, N)), place(ring_at(k - 1, M5 / 5, N // 5))
            ax.add_collection(LineCollection(np.stack([X, Y], 1), colors=DIM, linewidths=1.0, alpha=0.55 * a * (1 - hands), zorder=2 + k))
        W = doubling(N)
        t0, t1 = walk_t[k]
        s = len(W) * min(1.0, max(0.0, (t - t0) / (t1 - t0)))
        P = place(ring_at(k, np.arange(N), N))
        old = np.arange(N) % 5 == 0
        ms = {5: 13, 25: 9, 125: 5}[N]
        dim = 1 - 0.75 * hands
        end = 1 - (by(t, one + 0.1, 0.8) if k == 0 else 0)
        ax.plot(P[old, 0], P[old, 1], 'o', ms=ms * 0.8, color=GREY, mec='none', alpha=0.8 * a * dim * end, zorder=5 + k)
        ax.plot(P[~old, 0], P[~old, 1], 'o', ms=ms * 0.8, color=mix(BG, PALE, 0.55), mec='none', alpha=0.9 * a * dim * end, zorder=5 + k)
        if s > 0:
            n = int(s)
            met = W[:min(len(W), n + 1)]
            ax.plot(P[met, 0], P[met, 1], 'o', ms=ms * 1.15, color=GOLD, mec='none', alpha=a * dim * end, zorder=6 + k)
            path = np.concatenate([P[W[:min(len(W), n + 1)]], P[[1]] if n >= len(W) else np.zeros((0, 2))])
            if 0 < s < len(W):
                nx = P[W[n + 1]] if n + 1 < len(W) else P[1]
                z = P[W[n]] + (nx - P[W[n]]) * (s - n)
                path = np.concatenate([path, z[None]])
                glowdot(ax, z[0], z[1], WHITE, a, ms=11, zorder=9 + k)
            ax.plot(path[:, 0], path[:, 1], color=GOLD, lw={5: 2.6, 25: 1.7, 125: 1.0}[N], alpha=0.75 * a * dim * (1 - hands) * end, zorder=4 + k)
        tw = cue(B, 9, "two's walk")                                       # the walk again, both floors at one pace: four steps, then twenty
        w = by(t, tw - 0.1, 0.3) * (1 - by(t, tw + 2.0, 0.5))
        if k < 2 and w > 0:
            z = P[np.append(W, 1)]
            s = min(float(len(W)), max(0.0, (t - tw) * 20 / 1.9))
            n = int(s)
            z = np.concatenate([z[:n + 1], [z[n] + (z[min(n + 1, len(W))] - z[n]) * (s - n)]])
            ax.plot(z[:, 0], z[:, 1], color=WHITE, lw=2.0, alpha=0.75 * w, zorder=7 + k)
            glowdot(ax, z[-1, 0], z[-1, 1], WHITE, w, ms=9, zorder=10 + k)
        if hands > 0:                                                     # the pattern's two roots: one hand and its mirror image, five times the angle on each floor
            base = 2 * TH0 - 0.09 * (t - t9)
            th = base * 5 ** k
            for sg, col in ((1, GOLD), (-1, BLUE)):
                d = np.array([math.cos(sg * th), 0, -math.sin(sg * th)]) + np.array([0, k * FH, 0])
                z = place(np.stack([[0, k * FH, 0], d]))
                ax.plot(z[:, 0], z[:, 1], color=col, lw=3.4, alpha=hands * a, solid_capstyle='round', zorder=8 + k)
                glowdot(ax, z[1, 0], z[1, 1], col, hands * a, ms=12, zorder=9 + k)
    gold = cue(B, 8, 'golden')
    g = by(t, gold - 0.5, 0.6) * (1 - by(t, c25 - 0.3, 0.5))
    if g > 0:                                                             # five cuts, and the golden pair in them: the diagonal over the side
        P = place(ring_at(0, np.arange(6), 5))
        for k in range(5):
            h = ease((t - c5 + 0.5 - 0.12 * k) / 0.5)
            ax.plot([px, lerp(px, P[k, 0], h)], [py, lerp(py, P[k, 1], h)], color=PALE, lw=1.8, alpha=0.55 * g * min(1, 3 * h), zorder=3)
        h = ease((t - gold + 0.4) / 0.7)
        ax.plot([P[2, 0], lerp(P[2, 0], P[3, 0], h)], [P[2, 1], lerp(P[2, 1], P[3, 1], h)], color=WHITE, lw=4, alpha=g, zorder=4, solid_capstyle='round')
        h = ease((t - gold) / 0.9)
        ax.plot([P[1, 0], lerp(P[1, 0], P[4, 0], h)], [P[1, 1], lerp(P[1, 1], P[4, 1], h)], color=GOLD, lw=4, alpha=g * min(1, 5 * h), zorder=4, solid_capstyle='round')
        txt(ax, px, P[1, 1] + 0.42, r'$\varphi$', by(t, gold + 0.5, 0.4) * g, size=34, color=GOLD, ha='center')
        txt(ax, px, P[2, 1] + 0.42, r'$1$', by(t, gold + 0.3, 0.4) * g, size=30, ha='center')
    five = by(t, cue(B, 9, 'five times bigger') - 0.6, 0.5) * hands
    txt(ax, 15.3, 1.0, 'schematic', hands, size=22, color=GREY, ha='right')
    txt(ax, 9.6, place(np.array([0, 0.5 * FH, 0]))[1], 'five times the angle', five, size=28, color=WHITE)
    txt(ax, 9.6, place(np.array([0, 1.5 * FH, 0]))[1], 'five times again', by(t, cue(B, 9, 'still on') - 0.2, 0.5) * hands, size=28, color=WHITE)
    if t > one - 0.1:                                                     # five corners, joined
        g = by(t, one, 0.9)
        if t < one + 1.3:
            P = np.column_stack([CX + 3.1 * np.cos(math.pi / 2 + 2 * math.pi * np.arange(6) / 5), CY + 3.1 * np.sin(math.pi / 2 + 2 * math.pi * np.arange(6) / 5)])
            for k in range(5):
                h = ease(g * 1.6 - 0.12 * k)
                ax.plot([P[k, 0], lerp(P[k, 0], P[k + 1, 0], h)], [P[k, 1], lerp(P[k, 1], P[k + 1, 1], h)], color=GOLD, lw=3.2, alpha=min(1, 3 * h), zorder=6, solid_capstyle='round')
        P = pentagon(ax, by(t, one + 0.8, 0.4))
        ways = cue(B, 10, 'How many ways')                                # two of the ways, as the question is asked; then the bare pentagon
        for n, c in enumerate((0, 1, 3)):
            dt = (B.e(10) - 0.05 - ways) / 3                              # all gone a second before the cut
            t0 = ways + dt * n
            h, g = ease((t - t0) / (0.45 * dt)), 1 - by(t, t0 + 0.78 * dt, 0.22 * dt)
            for q in (2, 3):
                if h > 0 and g > 0:
                    i, j = P[c], P[(c + q) % 5]
                    ax.plot([i[0], lerp(i[0], j[0], h)], [i[1], lerp(i[1], j[1], h)], color=BLUE, lw=3.0, alpha=0.95 * g, zorder=2.8, solid_capstyle='round')


TH0 = math.acos(-PHI / (2 * 2 ** 0.5))                                   # where the hands start: at the prime 23 the step at two has the eigenvalue -phi (classical); then they slide


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    ax.set_facecolor(BG)
    if t < 0.62:
        pentagon(ax)
        return
    if t < B.s(1):
        pentagon(ax, 1 - by(t, 0.65, 0.5))
    heading(ax, 'the icosians', by(t, 0.8, 0.6) * (1 - by(t, B.s(1) - 0.3, 0.5)))
    for scene in (cloud, closing_up, planting, multiply, thirtieth, bend, copies, tip, tower):
        scene(ax, t, B)
