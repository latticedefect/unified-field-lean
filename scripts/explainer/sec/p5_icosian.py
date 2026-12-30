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
- a tower with more numbers on every floor: floor n is the real part of the cut into 5^(n+1) -> Vendor/Whole/Nov21/IcosianTower/IcosianTower.lean: layer; that it has 2 * 5^n
  dimensions (2, 10, 50: the new shadows drawn on each floor) is classical, not in the file. The icosians stay positive on every floor: icosian_definite
- "higher up, a prime can split; seven does": seven is whole on the ground (7, taken again and again, meets all four new points of 5) and falls into five on the next floor (it is home after four of
  the twenty new points of 25: five loops, all drawn) -> computed in `sevens`, and by Sage's factorisation; that loops are pieces is cyclotomic reciprocity, classical
- two, doubling its angle, meets every new point of the floor before it is home, for every floor -> IcosianTower.lean: two_order, two_inert (this walk is what is proved); "never splits" is its classical
  reading by the same reciprocity, as the file says. The floors drawn above the third have no points: they stand for "every"
- the network: the 26 supersingular curves in characteristic 313 at the places p3_gap gave them, now with the steps at two -> computed in `prepare` (Sage, BrandtModule(313)). The pattern is a true one, its
  number the golden ratio (an eigenvalue of that matrix, computed); each step multiplies it by phi / 3
- a pattern fades because its hand is on a circle: off the even state the step at two is at most 2 sqrt 2 < 3, at every odd prime -> Vendor/Whole/Dec23/FltInputs/EveryLevel.lean: ramanujan_every_level
- carried up, the hand is on its circle on every floor -> Vendor/Whole/Dec25/IcosianEveryLevel/IcosianEveryLevel.lean: tower_every_level; the angle is taken 2, 10, 50 times: IcosianTower.lean: dk_cos,
  towerRung_zero, towerRung_succ. The hands are drawn at exactly these angles. "One hand to a floor" because there is one piece of two there: classical, as above. There are NO networks on the upper floors in
  the file ("What is not here"), and neither the voice nor the picture has any: what goes up is the pattern's number, not the pattern
- it falls short of light on every floor: light's number carried up the same way is N + 1 with N = 2^(2 * 5^n), the pattern's is at most 2 sqrt N (tower_every_level), and N + 1 - 2 sqrt N = (sqrt N - 1)^2 > 0.
  Light's larger root is drawn on each floor's own scale, 2, 32 and 2^25 circles out: only the first fits on the page
Changed after the check of 26 December: the places where the copies meet, the bead's place on the line, the scope of the tower. Changed 27 December (script edit): beats 8 and 9, the tower, are new; pauses after beats
4, 7, 8 and 9; "a flat page" for "a flat floor", since a floor is now a storey of the tower.
"""
import itertools, os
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
     "a fifth of a turn, a third, and a half: once round, and a thirtieth over. One notch: the rose was a multiplication all along.", 0.8),
    "That thirtieth also closes the solid. Cut the ball along its mirrors. Each little triangle has corners of a half, a third and a fifth of a half-turn. On a flat page "
    "they'd make exactly one. These run a thirtieth over, and that bends the faces round.",
    "Put a point on the ball, with a copy for each of the sixty turns, and slide it. At the middle of an edge they meet in twos, at the corners in threes, at the middle "
    "of a face in fives. All the way it's one equation with one number changing, so the three are tied. Klein found how: a square, a cube and a fifth power that cancel.",
    ("That's the equation of a sharp point: what's left of four dimensions when places that agree up to the icosians count as one. Take every place at one small distance "
     "from the point, and you have Poincaré's sphere, the room with twelve walls. Smooth the point, and out come eight bubbles, touching in E eight's pattern.", 0.8),
    ("The icosians are written in the golden ratio, and that comes from a circle cut in five. Cut each piece in five again, and again, and you climb a tower, with more "
     "numbers on every floor. Higher up, a prime can split. Seven does: make an angle seven times bigger, again and again, and it's home too soon. The prime two never "
     "does. Doubling its angle, it meets every new point before it comes home. That's proved, for every floor.", 0.6),
    ("So take a network of curves from part three, and step at two. A pattern fades there, because its hand is on a circle. Carry that hand up. Two never splits, so it's "
     "one hand to a floor, and on every floor it stays on its circle. What falls short of light down here falls short all the way up.", 0.6),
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


@lru_cache(maxsize=1)
def sevens(N=25):
    """The walk of seven on the circle cut into 25, 1, 7, 24, 18 and home, and its four other loops: five loops for the twenty new points. On the ground, cut into 5, it meets
    all four new points: seven is whole there, and in five pieces one floor up."""
    ground = [pow(7, k, 5) for k in range(4)]
    assert sorted(ground) == [1, 2, 3, 4]
    loops, left = [], [k for k in range(N) if k % 5]
    while left:
        x = loop = [left[0]]
        while loop[-1] * 7 % N != loop[0]:
            loop.append(loop[-1] * 7 % N)
        loops.append(np.array(x))
        left = [k for k in left if k not in loop]
    assert [len(x) for x in loops] == [4] * 5 and loops[0].tolist() == [1, 7, 24, 18]
    return loops


def ring_at(k, m, N):
    """The point m of N on the floor k: home (m = 0) at the back, which is up on the page when seen from above."""
    th = math.pi / 2 + 2 * math.pi * np.asarray(m, float) / N
    return np.stack([np.cos(th), np.full_like(th, k * FH), -np.sin(th)], -1)


def prepare(work):
    """The network of p3_gap, the 26 supersingular curves in characteristic 313 at their places there, now with the steps at two; and one of its patterns."""
    path = data_path(work, 'p5_icosian.npz')
    if os.path.exists(path):
        return
    from sage.all import BrandtModule
    from sec.p3_gap import spread, PRIME
    M = BrandtModule(PRIME)
    T5, T2 = (np.array([[int(x) for x in r] for r in M.hecke_matrix(q).rows()], float) for q in (5, 2))
    assert (T2 == T2.T).all() and (T2.sum(1) == 3).all()
    ev, Q = np.linalg.eigh(T2)
    k = int(np.argmin(np.abs(ev - PHI)))
    assert abs(ev[k] - PHI) < 1e-9                                       # this pattern's number is the golden ratio itself
    np.savez(path, T=T2, X=spread(T5), v=Q[:, k] / np.abs(Q[:, k]).max(), lam=ev[k])


@lru_cache(maxsize=1)
def curves():
    return dict(np.load(data_path(workdir(), 'p5_icosian.npz')))


def network(ax, t, a, cx, cy, sc, val, size=0.058):
    """p3_gap's network, drawn as there: gold where the pattern has too much, blue where too little; the lines are the steps at two."""
    if a <= 0:
        return
    D = curves()
    T, X = D['T'], D['X']
    S = Scene3(rot3(0.5 + 0.13 * t, 0.28 + 0.06 * math.sin(0.4 * t)), cx, cy, sc, persp=0.18)
    P = S.project(X)
    i, j = np.nonzero(np.triu(T, 1))
    z = (P[i, 2] + P[j, 2]) / 2
    col = np.column_stack([np.tile(rgb('#8fa3c4'), (len(i), 1)), (0.38 + 0.34 * np.clip(0.5 + z / 1.4, 0, 1)) * a])
    ax.add_collection(LineCollection(np.stack([P[i, :2], P[j, :2]], axis=1), colors=col, linewidths=1.2 + 1.3 * T[i, j], zorder=1.5))
    for k in np.argsort(P[:, 2]):
        m = min(1.0, abs(float(val[k])))
        gc = GOLD if val[k] > 0 else BLUE
        f = 1.0 / (1.0 - 0.18 * P[k, 2])
        for h in (3, 2, 1):
            ax.plot([P[k, 0]], [P[k, 1]], 'o', ms=2 * size * sc * f * 72 * (1 + 0.55 * h), color=gc, alpha=0.12 * m * a, mec='none', zorder=1.8)
        S.ball(X[k], size, mix('#1a2436', gc, m ** 0.8), n=13, spec=0.30, ambient=0.45)
    S.draw(ax, a, zorder=3)


def marks(t, B):
    """When the voice says what, beats 8 to 10."""
    return {k: cue(B, i, f) for k, i, f in (
        ('gold', 8, 'golden'), ('five', 8, 'cut in five'), ('cut', 8, 'Cut each'), ('again', 8, 'and again'), ('climb', 8, 'climb a tower'), ('more', 8, 'more numbers'), ('higher', 8, 'Higher up'),
        ('seven', 8, 'make an angle'), ('soon', 8, "it's home too"), ('two', 8, 'The prime two'), ('double', 8, 'Doubling'), ('home', 8, 'comes home'), ('proved', 8, "That's proved"),
        ('net', 9, 'a network'), ('step', 9, 'step at two'), ('fades', 9, 'A pattern'), ('hand', 9, 'its hand'), ('carry', 9, 'Carry'), ('onehand', 9, 'one hand to'), ('stays', 9, 'it stays on'),
        ('short', 9, 'What falls'), ('here', 9, 'down here'), ('all', 9, 'all the way'), ('one', 10, 'One face'))}


def tower_view(t, B, c):
    """yaw, pitch, the floor in the middle, its place on the page, scale."""
    t8, t9, t10 = B.s(8), B.s(9), B.s(10)
    face = (0.0, math.pi / 2, 0.0, CX, CY, 3.1)
    return keyed(t, [(c['cut'] - 0.1, face), (c['climb'] + 0.2, (0.80, 0.50, 1.0, CX, CY + 0.15, 2.0)), (c['higher'] - 0.1, (1.30, 0.50, 1.0, CX, CY + 0.15, 2.0)),
                     (c['higher'] + 1.0, (1.45, 1.05, 1.0, 5.6, CY + 0.05, 3.1)), (c['home'] + 0.5, (1.25, 1.05, 1.0, 5.6, CY + 0.05, 3.1)), (c['proved'] + 1.0, (0.75, 0.55, 1.15, CX, CY, 1.72)),
                     (t9 - 0.1, (0.62, 0.55, 1.15, CX, CY, 1.72)), (t9 + 1.1, (0.0, 0.50, 1.0, 11.85, CY + 0.35, 1.62)), (t10 - 0.1, (0.10, 0.50, 1.0, 11.85, CY + 0.35, 1.62)), (c['one'] + 0.2, face)])


def walk(ax, P, W, s, col, a, lw, ms, zorder, lead=True):
    """s steps of the walk W over the points P (page places); the points met light up."""
    if a <= 0 or s <= 0:
        return
    n = int(min(s, len(W)))
    met = W[:min(len(W), n + 1)]
    ax.plot(P[met, 0], P[met, 1], 'o', ms=ms, color=col, mec='none', alpha=a, zorder=zorder + 1)
    path = P[np.append(W, W[0])[:n + 1]]
    if s < len(W):
        nx = P[np.append(W, W[0])[n + 1]]
        z = path[-1] + (nx - path[-1]) * (s - n)
        path = np.concatenate([path, z[None]])
        if lead:
            glowdot(ax, z[0], z[1], WHITE, a, ms=12, zorder=zorder + 3)
    ax.plot(path[:, 0], path[:, 1], color=col, lw=lw, alpha=0.75 * a, zorder=zorder, solid_joinstyle='round')


def tower(ax, t, B):
    """Beat 8: a tower, more numbers on every floor; seven comes apart one floor up, two never does. Beat 9: a pattern's hand, carried up it. Beat 10: back to the ground."""
    t8, t9, t10 = B.s(8), B.s(9), B.s(10)
    if t < t8 - 0.2:
        return
    c = marks(t, B)
    yaw, pitch, mid, px, py, sc = tower_view(t, B, c)
    R = rot3(yaw, pitch)
    off = np.array([0, mid * FH, 0]) @ R.T
    place = lambda P: ((np.asarray(P, float) @ R.T) - off)[..., :2] * sc + np.array([px, py])
    one = c['one']
    build = (by(t, t8 - 0.1, 0.7), by(t, c['cut'] + 0.15, 0.9), by(t, c['again'] + 0.15, 0.9))     # each floor rises out of the one below
    leave = by(t, t10 + 0.1, 0.9)
    close_up = by(t, c['higher'], 0.8) * (1 - by(t, c['proved'] - 0.1, 0.7))
    solid_ = by(t, c['climb'] - 0.3, 0.8) * (1 - leave)                   # it is a building: plates and pillars
    numbers = by(t, c['more'] - 0.1, 0.3) * (1 - by(t, c['higher'] + 0.1, 0.5))
    beat9 = by(t, t9, 0.8)
    q = np.linspace(0, 1, 241)
    end = 1 - by(t, one + 0.1, 0.8)
    if t < t10 + 1.0 and t > c['climb'] - 0.4:
        for k in (1, 2):                                                  # five pillars
            if build[k] > 0:
                A, D = place(ring_at(k - 1, np.arange(5), 5)), place(ring_at(k - 1, np.arange(5), 5) + np.array([0, FH * build[k], 0]))
                ax.add_collection(LineCollection(np.stack([A, D], 1), colors=PALE, linewidths=2.4, alpha=0.34 * solid_ * (1 - 0.75 * close_up) * (1 - 0.5 * beat9), zorder=2 + k))
    for k, N in enumerate(FLOORS):
        focus = 1.0 if k == 1 else 1 - 0.88 * close_up
        a = build[k] * focus * (1.0 if k == 0 else 1 - leave)
        if a <= 0:
            continue
        lift = np.array([0, -FH * (1 - build[k]) if k else 0.0, 0])
        at = lambda Z: place(Z + lift)
        C = at(ring_at(k, q, 1))
        ax.fill(C[:, 0], C[:, 1], color='#1b2a44', alpha=0.45 * a * solid_, lw=0, zorder=2.5 + k)
        bright = by(t, c['stays'] - 0.1 + 0.15 * k, 0.4) * (1 - by(t, c['short'] + 0.3, 0.8)) if t > t9 else 0.0
        ax.plot(C[:, 0], C[:, 1], color=YELLOW, lw=lerp(1.9, 2.6, beat9) + 1.6 * bright, alpha=a * lerp(0.6, 1.0, beat9) * (1 if t < one else end), zorder=3 + k)
        P = at(ring_at(k, np.arange(N), N))
        old = np.arange(N) % 5 == 0
        ms = {5: 13, 25: 9, 125: 5}[N] * (sc / 3.1) ** 0.5
        low = 1 - 0.8 * beat9 * (1 - leave)
        ax.plot(P[old, 0], P[old, 1], 'o', ms=ms * 0.85, color=GREY, mec='none', alpha=0.8 * a * low * end, zorder=5 + k)
        ax.plot(P[~old, 0], P[~old, 1], 'o', ms=ms * 0.85, color=mix(BG, PALE, 0.6), mec='none', alpha=0.95 * a * low * end, zorder=5 + k)
        if numbers > 0:                                                   # the numbers of a floor: the shadows of its points on the line through home
            m = np.array([j for j in range(1, N // 2 + 1) if j % 5])
            u = ease((t - c['more'] - 0.12 * k) / 0.9)
            ax.plot(*at(np.array([[0, k * FH, -1.0], [0, k * FH, 1.0]])).T, color=GREY, lw=1.6, alpha=0.8 * a * numbers, zorder=4.5 + k)
            Z = ring_at(k, m, N)
            F = Z.copy()
            F[:, 0] *= 1 - u
            Q0, Q1 = at(Z), at(F)
            ax.add_collection(LineCollection(np.stack([Q0, Q1], 1), colors=GOLD, linewidths=0.8, alpha=0.35 * a * numbers * (1 - 0.6 * u), zorder=4.6 + k))
            ax.plot(Q1[:, 0], Q1[:, 1], 'o', ms=max(3.6, ms * 0.7), color=GOLD, mec='none', alpha=a * numbers * u, zorder=6 + k)
        lines = 1 - by(t, t9 - 0.1, 0.7)
        if k == 1:                                                        # seven, home after four; the rest falls into four more loops
            g = 1 - by(t, c['double'] - 0.55, 0.5)
            loops = sevens()
            walk(ax, P, loops[0], 4 * min(1.0, max(0.0, (t - c['seven'] - 0.1) / max(0.6, c['soon'] - c['seven'] - 0.2))), PINK, a * g, 3.0, ms * 1.3, 6)
            for n, (L, col) in enumerate(zip(loops[1:], (PURPLE, TEAL, '#6f8fd6', '#c98a5e'))):
                walk(ax, P, L, 4 * ease((t - c['soon'] - 0.05 - 0.22 * n) / 0.5), col, a * g, 2.4, ms * 1.2, 5.6, lead=False)
        if t > c['two']:                                                  # two: first on this floor, then on all of them
            W = doubling(N)
            t0, t1 = (c['double'] - 0.1, c['home'] + 0.35) if k == 1 else (c['proved'] - 0.1, c['proved'] + 1.5)
            walk(ax, P, W, len(W) * max(0.0, (t - t0) / (t1 - t0)), GOLD, a * low * end * (lines if t < t10 else 0.0), {5: 2.6, 25: 2.0, 125: 0.9}[N], ms * 1.2, 6 + k)
    more = by(t, c['proved'] + 0.5, 1.2) * (1 - by(t, t9 - 0.1, 0.7))
    for k in range(3, 8):                                                 # and the floors go on
        g = ease(more * 3 - 0.35 * (k - 3)) * 0.75 ** (k - 2)
        if g > 0:
            C = place(ring_at(k, q, 1))
            ax.plot(C[:, 0], C[:, 1], color=YELLOW, lw=1.6, alpha=0.5 * g, zorder=3 + k)
            A, D = place(ring_at(k - 1, np.arange(5), 5)), place(ring_at(k, np.arange(5), 5))
            ax.add_collection(LineCollection(np.stack([A, D], 1), colors=PALE, linewidths=2.0, alpha=0.25 * g, zorder=2 + k))
    said = 1 - by(t, c['proved'] - 0.15, 0.4)
    back = lerp(1.0, 0.6, by(t, c['double'] - 0.3, 0.5))
    for y, name, col, say, t0, t1 in ((6.9, 'seven', PINK, 'in five pieces', c['seven'] - 0.5, c['soon'] + 0.4), (4.2, 'two', GOLD, 'in one piece', c['two'] + 0.1, c['home'] + 0.3)):
        dim = back if name == 'seven' else 1.0
        txt(ax, 10.6, y, name, by(t, t0, 0.4) * said * dim, size=36, color=col)
        txt(ax, 10.6, y - 0.85, say, by(t, t1, 0.4) * said * dim, size=30, color=WHITE)
    g = by(t, c['gold'] - 0.5, 0.6) * (1 - by(t, c['cut'] - 0.1, 0.5))
    if g > 0:                                                             # five cuts, and the golden pair in them: the diagonal over the side
        P = place(ring_at(0, np.arange(6), 5))
        for k in range(5):
            h = ease((t - c['five'] + 0.5 - 0.12 * k) / 0.5)
            ax.plot([px, lerp(px, P[k, 0], h)], [py, lerp(py, P[k, 1], h)], color=PALE, lw=1.8, alpha=0.55 * g * min(1, 3 * h), zorder=3)
        h = ease((t - c['gold'] + 0.4) / 0.7)
        ax.plot([P[2, 0], lerp(P[2, 0], P[3, 0], h)], [P[2, 1], lerp(P[2, 1], P[3, 1], h)], color=WHITE, lw=4, alpha=g, zorder=4, solid_capstyle='round')
        h = ease((t - c['gold']) / 0.9)
        ax.plot([P[1, 0], lerp(P[1, 0], P[4, 0], h)], [P[1, 1], lerp(P[1, 1], P[4, 1], h)], color=GOLD, lw=4, alpha=g * min(1, 5 * h), zorder=4, solid_capstyle='round')
        txt(ax, px, P[1, 1] + 0.42, r'$\varphi$', by(t, c['gold'] + 0.5, 0.4) * g, size=34, color=GOLD, ha='center')
        txt(ax, px, P[2, 1] + 0.42, r'$1$', by(t, c['gold'] + 0.3, 0.4) * g, size=30, ha='center')
    if t > t9 - 0.1:
        carried(ax, t, B, c, place)
    if t > one - 0.1:                                                     # five corners, joined
        g = by(t, one, 0.9)
        if t < one + 1.3:
            P = np.column_stack([CX + 3.1 * np.cos(math.pi / 2 + 2 * math.pi * np.arange(6) / 5), CY + 3.1 * np.sin(math.pi / 2 + 2 * math.pi * np.arange(6) / 5)])
            for k in range(5):
                h = ease(g * 1.6 - 0.12 * k)
                ax.plot([P[k, 0], lerp(P[k, 0], P[k + 1, 0], h)], [P[k, 1], lerp(P[k, 1], P[k + 1, 1], h)], color=GOLD, lw=3.2, alpha=min(1, 3 * h), zorder=6, solid_capstyle='round')
        P = pentagon(ax, by(t, one + 0.8, 0.4))
        ways = cue(B, 10, 'How many ways')                                # two of the ways, as the question is asked; then the bare pentagon
        for n, k in enumerate((0, 1, 3)):
            dt = (B.e(10) - 0.05 - ways) / 3                              # all gone a second before the cut
            t0 = ways + dt * n
            h, g = ease((t - t0) / (0.45 * dt)), 1 - by(t, t0 + 0.78 * dt, 0.22 * dt)
            for r in (2, 3):
                if h > 0 and g > 0:
                    i, j = P[k], P[(k + r) % 5]
                    ax.plot([i[0], lerp(i[0], j[0], h)], [i[1], lerp(i[1], j[1], h)], color=BLUE, lw=3.0, alpha=0.95 * g, zorder=2.8, solid_capstyle='round')


NETX, NETY, NETS = 3.35, 4.75, 2.45                                       # the network, beat 9
DIALX, DIALY, DIALR = 7.45, 4.75, 1.22                                    # its pattern's circle


def carried(ax, t, B, c, place):
    """Beat 9: a pattern on the network fades as it steps at two; its hand, carried up. The hand's angle on the network is th, cos th = phi / (2 sqrt 2); on the ground floor 2 th,
    then 10 th, then 50 th (towerRung: the power 2 * 5^n). Light's own two roots are drawn on the same scale, circle = 1: 2^(+-1/2), then 2^(+-1), 2^(+-5), 2^(+-25)."""
    out = 1 - by(t, B.s(10) - 0.1, 0.6)
    D = curves()
    s = stepping(t - c['step'] - 0.4, 0.62, 0.7, 7)
    n = int(s)
    v = faded(n) + (faded(n + 1) - faded(n)) * (s - n)
    network(ax, t, by(t, c['net'] - 0.4, 0.8) * out, NETX, NETY, NETS, v)
    th = math.acos(float(D['lam']) / 8 ** 0.5)
    a = by(t, c['hand'] - 0.4, 0.5) * out
    q = np.linspace(0, 2 * math.pi, 200)
    glow(ax, DIALX + DIALR * np.cos(q), DIALY + DIALR * np.sin(q), YELLOW, a, lw=2.6, r=2, zorder=3)
    ax.plot([DIALX - DIALR - 0.2, DIALX + 2 ** 0.5 * DIALR + 0.35], [DIALY, DIALY], color=DIM, lw=1.6, alpha=a, zorder=2)
    turned = th * ease((t - c['hand'] + 0.2) / 0.7)
    for sg, col in ((1, GOLD), (-1, BLUE)):
        x, y = DIALX + DIALR * math.cos(turned), DIALY + sg * DIALR * math.sin(turned)
        ax.plot([DIALX, x], [DIALY, y], color=col, lw=3.4, alpha=a, solid_capstyle='round', zorder=5)
        glowdot(ax, x, y, col, a, ms=11, r=2, zorder=6)
    # the same hand on the three floors: it is carried from the one below, its angle twice, then five times, then five times as large
    ang = [th, 2 * th, 10 * th, 50 * th]
    go = [(c['carry'] + 0.1, 1.0), (c['onehand'] - 0.1, 1.0), (c['onehand'] + 0.7, 1.1)]
    flat = lambda w: np.array([DIALX, DIALY]) + DIALR * np.array([math.cos(w), math.sin(w)])
    on = lambda k, w: place(np.array([math.cos(w), k * FH, -math.sin(w)]))
    mid_of = lambda k: np.array([DIALX, DIALY]) if k < 0 else place(np.array([0, k * FH, 0]))
    for k, (t0, d) in enumerate(go):
        g = (t - t0) / d
        if g <= 0:
            continue
        u, w = ease(g), lerp(ang[k], ang[k + 1], ease(g))
        for sg, col in ((1, GOLD), (-1, BLUE)):
            low = flat(sg * w) if k == 0 else on(k - 1, sg * w)
            tip_, mid_ = lerp(low, on(k, sg * w), u), lerp(mid_of(k - 1), mid_of(k), u)
            ax.plot([mid_[0], tip_[0]], [mid_[1], tip_[1]], color=col, lw=3.4, alpha=out, solid_capstyle='round', zorder=8 + k)
            glowdot(ax, tip_[0], tip_[1], col, out, ms=11, r=2, zorder=9 + k)
    # light: its larger root always outside the circle, further on every floor
    g = by(t, c['short'] + 0.2, 0.6) * out
    if g > 0:
        for r in (2 ** 0.5, 2 ** -0.5):
            glowdot(ax, DIALX + DIALR * r, DIALY, GREEN, g, ms=12, r=2, zorder=6)
        txt(ax, DIALX + DIALR * 2 ** 0.5 + 0.1, DIALY + 0.52, 'light', g, size=28, color=GREEN, ha='center')
    for k in range(3):
        g = ease((t - c['all'] + 0.35 - 0.22 * k) / 0.7) * out
        if g > 0:
            r = 2.0 ** (5 ** k)
            A, Z = place(np.array([0.0, k * FH, 0])), place(np.array([min(r, 3.2) * g, k * FH, 0]))
            ax.plot([A[0], Z[0]], [A[1], Z[1]], color=GREEN, lw=3.0, alpha=0.85 * out, zorder=7.5 + k, solid_capstyle='round')
            if r < 3.2:
                glowdot(ax, Z[0], Z[1], GREEN, g, ms=12, r=2, zorder=8 + k)
    txt(ax, 0.7, 0.98, 'proved at every odd prime, on every floor', by(t, c['short'] + 0.4, 0.6) * out, size=22, color=GREEN)


@lru_cache(maxsize=None)
def faded(n):
    """The pattern after n steps at two, by the network's own matrix."""
    D = curves()
    if n == 0:
        return D['v']
    v = D['T'] @ faded(n - 1) / 3
    assert np.abs(v - D['v'] * (D['lam'] / 3) ** n).max() < 1e-9
    return v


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
