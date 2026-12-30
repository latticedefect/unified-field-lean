"""The step is a change of speed: two different lattices, one plane added, are one lattice seen in two states of motion.

The idea is shown first where all of it can be seen: the smallest pair of flat crystals joined by a step at two (x^2 + xy + 6y^2 and
2x^2 + xy + 3y^2). With one plane of space and time added both are the same lattice in ordinary spacetime (three directions of space,
one of time), and its rays of light, drawn as balls, spell the first crystal from one state of motion and the second from the other;
the map between the two views is the slide, boost, slide of the proof, applied to every ray. Then the ladder: 8, 16, 24, and with the
plane 10, 18, 26. Then 32, where the corner rule of a plaquette takes over and repeats.

Claims:
- a step at 2: keep the points that pair evenly with v, add the points halfway along v -> the definition,
  Vendor/Whole/Dec14/AbsoluteShtuka kneserM, kneserL'; here L = x^2 + xy + 6y^2, v = (1, 1), checked in `prepare`
- the two flat crystals are different: nearest points at distance 1 in the first, sqrt 2 in the second -> computed here; classical
  (discriminant -23, the smallest genus of plane lattices with two of them, listed with Sage)
- lattice + plane: the step is slide (shear), boost, slide, for every even lattice and every prime
  -> Vendor/Whole/Dec24/D16Rung/Rank18.lean:392 map_nbrIso (L need not be unimodular), :240 nbrIsoInv (the map drawn)
- the boost stretches one light ray by p and shrinks the other by p, moving points along hyperbolas -> Rank18.lean:127 boostU,
  :171 formU_boostU, :180 boostU_lorentz, :85 formU_lorentz
- the two factors p are the step's two halves, down by p and up by p -> Vendor/Whole/Dec24/PlaneJoins/ShtukaStep.lean kneser_shtuka_plane
- the boost by itself misses half of the grid; with the slides every point lands -> computed here on the points drawn
- the balls: one for each primitive light ray n of the lattice, at x/b, of diameter 1/b; gold when the lattice seen along that ray (n-perp mod
  n) is the first crystal, blue when it is the second -> computed (the ideal class of (x, b) in Q(sqrt -23)); classical picture
- E8 is the only even unimodular lattice of rank 8, there are two of rank 16 and twenty-four of rank 24, and Leech is the only one of
  these with no vector of squared length 2 -> Dec24/WittEight/Genus8.lean:52 isometric_rank8, Dec24/WittSixteen/Witt.lean:71 two_classes,
  Dec24/NiemeierClasses/NiemeierTheorem.lean:59 niemeierR, Dec24/PackingJoins/NiemeierKissing.lean:170; root counts 24h:
  Dec14/Rank24Ladder niemeier, niemeier_roots
- rank 10: E8 + plane (Rank18.lean:660 e8_plane); rank 18: E8 + E8 and D16+ one lattice (:634 e8e8_d16_one_lattice); rank 26: Leech and
  the Golay code's lattice one lattice (PlaneJoins/LeechPlane.lean:233 leech_one_lattice); fourteen more steps, each with its plane
  (NiemeierClasses/Class*.lean, *_plane); that all twenty-four become one -> classical (one even unimodular lattice of signature (25, 1))
- string theory: the superstring lives in 10 spacetime dimensions, the bosonic string in 26; 18 is a rank, not a spacetime dimension: on a circle
  the two heterotic strings are one theory, with the rank 18 lattice of charges, signature (17, 1) (Narain; Ginsparg) -> classical physics; that the 10 and the 26 here are those numbers for a reason -> a reading,
  said on screen
- the steps out of E8 at two are 135 = 16 + 20 + 34 + 65, that is 2^3 times the traces of the boosts by 1, 2, 4, 8; at every even rank 2m + 2 and prime p the
  count is p^m times the traces of the boosts by 1, p, ..., p^m, and all but the first move -> Dec24/PlaneJoins/CascadeSpins.lean:94 photonCount_boosts, :106
  boosts_that_move
- a hole in 2m + 2 spacetime dimensions spins in m planes, m + 1 once the plane is added, and both metrics solve Einstein's vacuum equations
  -> CascadeSpins.lean:137 spin_vertex_planes, :171 spin_vertex_myersPerry (Myers and Perry, 1986)
- "both count the independent turns that space allows": the 2m + 1 directions of space pair up into m planes with one left over -> classical: the count of
  steps is read by the principal SL2 of the rotations of 2m + 1 directions, the hole's own rotation group (cited in Vendor/Dec12/MyersPerry.lean, not proved there)
- three E8 make Leech with a twist, a fifth of a turn does it -> Dec14/Turyn/Turyn.lean:1257 leech_from_three_E8, Dec24/InversionPath/Gluings
  fiveTurn_isTurynTwist (C^6, a turn by 72 degrees in the Coxeter plane)
- with four copies the twist drops out -> Dec24/InversionPath/FourCorners.lean:520 twist_drops_out
- four copies on the corners of a plaquette, two conditions: every difference of corners in M ("all four match") and the corner sum in 2L: rank 32, even, unimodular, nothing
  short -> FourCorners.lean:63 four, :695 four_e8_lattice
- the same rule on four planes is E8: the four arrows have one parity of x + y, and their sum is in 2Z^2 -> FourCorners.lean:369 cA_plane.
  Both are needed: with the sum alone (1,0), (1,0), (0,0), (0,0) would pass, and there would be 48 vectors of squared length 2; with both
  there are none, and 240 of squared length 4 (counted in `prepare`; every vector drawn is one of them)
- SU(2), the simplest gauge group: four fluxes at a face of the 4D lattice cancel unless their sum is even; the three even patterns drawn do not
  cancel (their integrals are 1, 2, 1) -> FourCorners.lean:837 four_flux_even, :881 four_cubes_glue
- it repeats: rank 8 x 4^n, shortest squared length at least 2^(n+1) -> FourCorners.lean:821 e8_tower_min
Changed from the last cut: (27 December) the two labels "light" on the plane read "a light ray", since p3_gap has just given the word to a state. Before that: "26: Leech" is wrong and gone. Leech has rank 24; 26 is Leech plus the plane, where it is one lattice with its rooted
neighbours. Rank 10 is E8 plus the plane and was missing, and so was rank 32. The corner rule is stated with both of its conditions. The boost picture had three dots on hyperbolas and no lattice.
"""
import itertools
from matplotlib.collections import EllipseCollection
import matplotlib.patheffects as pe
from engine import cue as word_at
from kit import *

TITLE = 'A step is a change of speed'
BEATS = [
    ("So what is a step, really? Take a flat crystal. Throw out half its points, and bring in new ones, halfway between.", 0.5),
    ("You get a different crystal: in the first the beads touch, in the second they never do. No turn will make them match.", 0.2),
    ("Now add a plane to both: one direction of space, one of time. It brings a new move, the boost. One light ray doubles, the other "
     "halves, and the points slide along hyperbolas.", 0.2),
    ("Alone, the boost misses the grid half the time. But let the crystal take its step at the same moment, and every miss cancels.", 0.7),
    ("So the two crystals are one lattice in spacetime, seen at two speeds. These balls are its rays of light, and the big gold ones spell "
     "the first crystal. Slide, boost, slide: the same balls, the second crystal.", 2.7),
    ("That's proved for every prime, so it climbs. In eight dimensions E eight is the only one of its kind. In sixteen there are two. In "
     "twenty-four, twenty-four, and only Leech has nothing short.", 0.1),
    ("Add the plane, and each floor is one lattice: ten, eighteen, twenty-six. String theory lives in ten dimensions and in "
     "twenty-six, and eighteen is the lattice of charges where its two heterotic versions, on a circle, become one.", 0.3),
    ("Now count the steps out of a floor, and a black hole turns up. The count is a sum of boosts. One of them stands still, and in eight "
     "dimensions three move. And a black hole in eight dimensions can spin in three planes: the pages of our book. Add the plane, and both gain "
     "one. Both count the independent turns that space allows.", 1.9),
    ("Then thirty-two. Three E eights need a twist to make Leech. With four, the twist drops out, and what's left is a rule for the corners "
     "of a square: all four match, up to an even step, and together they add up to something even.", 0.1),
    ("That rule builds E eight itself, from four planes. Four boxes of the simplest gauge field obey it where they share a face. And it repeats: four, of "
     "four, of four.", 1.3),
    ("One step, one change of speed, one rule at the corners. Now put the primes together.", 0.2),
]
S23 = 23 ** 0.5 / 2
E1, E2 = np.array([1.0, 0.0]), np.array([0.5, S23])
V2 = (E1 + E2) / 2                        # half of v = (1, 1): v.v = 8, so B(v, v) = 16 = 2 * 2^2 * 2
SC = 1.28                                 # world units per unit of the crystal
OUT = [pe.withStroke(linewidth=4, foreground=BG)]


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


# ------------------------------------------------------------------------------------------------------- lattice + plane

def slideE(w, X, a, b):
    """shearE: (x, a, b) -> (x + b w, a - B(x, w) - b B(w, w)/2, b), with B(x, y) = 2 x.y."""
    return X + b[:, None] * w, a - 2 * X @ w - b * (w @ w), b


def slideF(u, X, a, b):
    """shearF: (x, a, b) -> (x + a u, a, b - B(x, u) - a B(u, u)/2)."""
    return X + a[:, None] * u, a, b - 2 * X @ u - a * (u @ u)


def step_map(X, a, b, s1=1.0, s2=1.0, s3=1.0):
    """The inverse of the neighbour map, L + U onto L' + U, its three moves carried a share s1, s2, s3 of the way."""
    X, a, b = slideE(-s1 * V2, X, a, b)
    a, b = a * 2.0 ** s2, b / 2.0 ** s2
    return slideF(-s3 * E1, X, a, b)


def principal(i, j, b):
    """Is the ideal (i + j w, b) of Z[w], w^2 = w - 6, principal? Then the crystal seen along that ray is the first one."""
    R = [(i, j), (-6 * j, i + j), (b, 0), (0, b)]
    vec, d = (0, 0), 0
    for r in R:
        p, q = vec, r
        while q[1]:
            k = p[1] // q[1]
            p, q = q, (p[0] - k * q[0], p[1] - k * q[1])
        vec, d = p, math.gcd(d, q[0])
    dot = lambda u, v: 2 * u[0] * v[0] + u[0] * v[1] + u[1] * v[0] + 12 * u[1] * v[1]
    p, q = (d, 0), vec
    while True:
        k = round(dot(p, q) / dot(p, p))
        q = (q[0] - k * p[0], q[1] - k * p[1])
        if dot(q, q) >= dot(p, p):
            break
        p, q = q, p
    assert abs(d * vec[1]) == b
    return dot(p, p) == 2 * b


def null_vectors(sites):
    """(x, a, b) with |x|^2 + a b = 0 and a, b whole, for every site x (rows: coordinates in E1, E2, possibly halves)."""
    out = []
    for i, j in sites:
        q = i * i + i * j + 6 * j * j
        if 0 < q <= 8000 and abs(q - round(q)) < 1e-9:
            q = int(round(q))
            out += [(i, j, -(q // b), b) for b in np.nonzero(q % np.arange(1, q + 1) == 0)[0] + 1]
    return np.array(out, float)


def light_rays():
    """Primitive light rays of L + U that are ever visible while the three moves run: listed from both crystals' side."""
    whole = [(i, j) for j in range(-40, 41) for i in range(-110, 111)]
    A = null_vectors(whole)
    N = null_vectors([p for p in whole if (p[0] + p[1]) % 2 == 0] + [(p[0] + 0.5, p[1] + 0.5) for p in whole if (p[0] + p[1]) % 2 == 0])
    X, a, b = slideF(E1, N[:, :1] * E1 + N[:, 1:2] * E2, N[:, 2], N[:, 3])          # the neighbour map itself: L' + U onto L + U
    X, a, b = slideE(V2, X, a / 2, b * 2)
    M = np.column_stack([X[:, 0] - X[:, 1] / S23 / 2, X[:, 1] / S23, a, b])
    assert np.abs(M - np.round(M)).max() < 1e-6                 # every vector of L' + U lands in L + U
    A = np.unique(np.vstack([np.round(A), np.round(M)]).astype(np.int64), axis=0)
    A = A[np.gcd.reduce(A, axis=1) == 1]
    A = np.vstack([A[~((A[:, 0] == 0) & (A[:, 1] == 0))], [(0, 0, 0, 1), (0, 0, -1, 0)]])
    X, a, b = A[:, :1] * E1 + A[:, 1:2] * E2, A[:, 2].astype(float), A[:, 3].astype(float)
    see = np.zeros(len(A), bool)
    for s in [(k / 4, 0, 0) for k in range(5)] + [(1, k / 5, 0) for k in range(1, 6)] + [(1, 1, k / 24) for k in range(1, 25)]:
        Y, _, bb = step_map(X, a, b, *s)
        with np.errstate(divide='ignore', invalid='ignore'):
            z, d = Y / bb[:, None], 1 / np.abs(bb)
        see |= (np.abs(z[:, 0]) < 7.2 + d / 2) & (np.abs(z[:, 1]) < 4.2 + d / 2) & (d > 0.055)
    see[-1] = True
    A = A[see]
    g = np.array([True if r[3] == 0 else principal(int(r[0]), int(r[1]), int(r[3])) for r in A])
    return A, g


def sample_points():
    """Points of L + U that start, pass and land inside the two windows, for the picture of the misses."""
    P = np.array([(i, j, a, b) for j in range(-1, 2) for i in range(-3, 4) for a in range(-3, 4) for b in range(-3, 4)])
    X, a, b = P[:, :1] * E1 + P[:, 1:2] * E2, P[:, 2].astype(float), P[:, 3].astype(float)
    ok = np.ones(len(P), bool)
    for s in np.linspace(0, 1, 9):
        Y, aa, bb = step_map(X, a, b, s, 1, s)
        ok &= (np.abs(Y[:, 0]) < 2.7) & (np.abs(Y[:, 1]) < 2.6) & (np.abs(aa) + np.abs(bb) < 4.2)
    Y, aa, bb = step_map(X, a, b)
    # every image lies in L' + U
    c = np.column_stack([(Y - np.outer(Y[:, 1] / S23, E2))[:, 0], Y[:, 1] / S23])
    two = np.round(2 * c)
    assert np.allclose(2 * c, two) and np.allclose(aa, np.round(aa)) and np.allclose(bb, np.round(bb))
    whole = (two % 2 == 0).all(1)
    half = (two % 2 == 1).all(1)
    k = np.where(half[:, None], (two - 1) / 2, two / 2)
    assert (whole | half).all() and (k.sum(1) % 2 == 0).all()
    P = P[ok]
    rng = np.random.default_rng(4)
    miss, hit = P[P[:, 3] % 2 != 0], P[P[:, 3] % 2 == 0]
    return np.vstack([miss[rng.permutation(len(miss))[:13]], hit[rng.permutation(len(hit))[:11]]])


# -------------------------------------------------------------------------------------------------------------- the roses

def coxeter_plane(R, h, gen):
    f = R @ gen
    pos = R[f > 1e-9]
    dec = {tuple(np.round(a + b, 3)) for a in pos for b in pos}
    simple = [v for v in pos if tuple(np.round(v, 3)) not in dec]
    n = R.shape[1]
    assert len(simple) == n and len(R) == n * h
    C = np.eye(n)
    for a in simple:
        C = C @ (np.eye(n) - 2 * np.outer(a, a) / (a @ a))
    w, U = np.linalg.eig(C)
    v = U[:, int(np.argmin(np.abs(np.angle(w) - 2 * math.pi / h)))]
    u1, u2 = np.real(v), np.imag(v)
    u1 = u1 / np.linalg.norm(u1)
    u2 = u2 - (u2 @ u1) * u1
    P = np.column_stack([R @ u1, R @ (u2 / np.linalg.norm(u2))])
    return P / np.hypot(*P.T).max()


def e8_vectors():
    V = np.array([v for v in itertools.product((-2, -1, 0, 1, 2), repeat=8) if sum(c * c for c in v) == 4])
    bits = np.array([[x >> k & 1 for k in range(3)] for x in range(8)])
    ok = np.ones(len(V), bool)
    for k in range(3):
        for b in (0, 1):
            ok &= V[:, bits[:, k] == b].sum(1) % 2 == 0
    V = V[ok]
    assert len(V) == 240
    # the corner rule on four planes: differences of even sum, corner sum in 2Z^2
    Q = V.reshape(-1, 4, 2)
    assert ((Q.sum(2) - Q[:, :1].sum(2)) % 2 == 0).all() and (Q.sum(1) % 2 == 0).all()
    W = np.array(list(itertools.product((-2, -1, 0, 1, 2), repeat=8)))
    W = W[(W ** 2).sum(1) <= 4]
    T, n = W.reshape(-1, 4, 2), (W ** 2).sum(1)
    even, match = (T.sum(1) % 2 == 0).all(1), ((T.sum(2) - T[:, :1].sum(2)) % 2 == 0).all(1)
    assert [int((even & (n == k)).sum()) for k in (1, 2, 3)] == [0, 48, 0]
    assert [int((even & match & (n == k)).sum()) for k in (1, 2, 3, 4)] == [0, 0, 0, 240]
    return V


def prepare(work):
    p = data_path(work, 'p3_ladder.npz')
    if os.path.exists(p):
        return
    A, g = light_rays()
    V = e8_vectors()
    rose = coxeter_plane(V.astype(float), 30, np.array([1.0, 2.13, 4.71, 9.37, 19.1, 41.3, 83.7, 170.9]))
    G = V @ V.T
    E = np.array([(i, j) for i in range(240) for j in range(i) if G[i, j] == 2])
    D16 = []
    for i, j in itertools.combinations(range(16), 2):
        for si, sj in itertools.product((1, -1), repeat=2):
            v = np.zeros(16)
            v[i], v[j] = si, sj
            D16.append(v)
    d16 = coxeter_plane(np.array(D16), 30, 1.7 ** np.arange(16) + 0.137 * np.arange(16))
    np.savez(p, rays=A, gold=g, pts=sample_points(), V=V, rose=rose, E=E, d16=d16)


@lru_cache(maxsize=None)
def D():
    return dict(np.load(data_path(workdir(), 'p3_ladder.npz')))


# ------------------------------------------------------------------------------------------------------------- drawing tools

def shaded(ax, xy, d, cols, a=1.0, zorder=3, layers=10, glass=None):
    """Balls seen from above: centres xy, diameters d (world units), rgb per ball, drawn in the given order; `glass` makes them see-through."""
    if not len(xy) or np.max(a) <= 0:
        return
    a = np.repeat(np.broadcast_to(np.asarray(a, float), (len(xy),)), layers)[:, None]
    u = np.linspace(0, 1, layers)
    size = np.concatenate([[1.0], (1 - u[1:]) ** 0.75 * 0.97 + 0.03])
    lum = 0.22 + 0.80 * u ** 0.8
    off = np.stack([xy[:, :1] - 0.15 * d[:, None] * u, xy[:, 1:2] + 0.19 * d[:, None] * u], axis=-1).reshape(-1, 2)
    c = np.clip(cols[:, None, :] * lum[None, :, None] + 0.30 * (u[None, :, None] ** 6), 0, 1).reshape(-1, 3)
    bg = rgb(BG)
    w = (d[:, None] * size).ravel()
    fc = bg + (c - bg) * a
    if glass is not None:
        fc = np.column_stack([fc, np.repeat(1 - (1 - np.clip(glass, 0, 1)) ** (4 / layers), layers)])
    ax.add_collection(EllipseCollection(w, w, np.zeros(w.size), units='xy', offsets=off, offset_transform=ax.transData, facecolors=fc,
                                        edgecolors='none', zorder=zorder))


def note(ax, x, y, parts, a, size=26, ha='center'):
    """A line of coloured words."""
    if a <= 0:
        return
    rend = ax.figure.canvas.get_renderer()
    inv = ax.transData.inverted()
    ws = []
    for s, _ in parts:
        tt = ax.text(0, 0, s, fontsize=size, alpha=0)
        bb = tt.get_window_extent(rend)
        ws.append(inv.transform((bb.x1, 0))[0] - inv.transform((bb.x0, 0))[0])
        tt.remove()
    X = x - (sum(ws) / 2 if ha == 'center' else 0)
    for (s, c), w in zip(parts, ws):
        ax.text(X, y, s, fontsize=size, color=c, alpha=min(1, a), ha='left', va='center', zorder=9, path_effects=OUT)
        X += w


def crystal_sites(R=16):
    i, j = np.meshgrid(np.arange(-R, R + 1), np.arange(-6, 7), indexing='ij')
    i, j = i.ravel(), j.ravel()
    return i[:, None] * E1 + j[:, None] * E2, (i + j) % 2 == 0


def turn(P, th):
    c, s = math.cos(th), math.sin(th)
    return P @ np.array([[c, s], [-s, c]])


def beads(ax, P, cx, cy, box, col, a, d=1.0, zorder=3, th=0.0, sc=SC, layers=12):
    """Beads of diameter d (crystal units) at the sites P; at the sides of the window (half-size box) they go dark, not small."""
    Q = turn(P * sc, th)
    w = np.clip((box[0] - np.abs(Q[:, 0])) / 1.1, 0, 1) * (np.abs(Q[:, 1]) < box[1])
    m = w > 0.02
    if a <= 0 or not m.any():
        return
    bg = rgb(BG)
    dd = np.broadcast_to(np.asarray(d, float), (len(P),))[m] * sc
    base = np.broadcast_to(rgb(col) if isinstance(col, str) else col, (len(P), 3))[m]
    shaded(ax, np.array([cx, cy]) + Q[m], dd, base, a * ease(w[m]), zorder, layers)


# -------------------------------------------------------------------------------------------------------------------- scenes

def flat_scene(fig, t, B):
    """Beats 0 and 1: the step in a flat crystal, and the two crystals that will not match."""
    a = min(at(t, 0.2, 0.8), 1 - at(t, B.s(2) - 0.1, 0.6))
    if a <= 0:
        return
    ax = cam(fig)
    P, even = crystal_sites()
    t_out, t_in = cue(B, 0, 'Throw out') + 0.2, cue(B, 0, 'and bring in') + 0.4
    s = ease((t - B.s(1) + 0.1) / 1.6)                            # the second crystal moves right, the first comes back on the left
    r = 0.06 * np.hypot(P[:, 0], P[:, 1])
    out = np.array([ease((t - t_out - q) / 0.9) for q in r])
    come = np.array([ease((t - t_in - q) / 1.1) for q in r])
    w = 8.4 - 4.7 * s
    cx, cy, sc = 8 + 3.85 * s, 4.15 + 0.35 * s, lerp(SC * lerp(0.80, 1.0, ease_out(min(1.0, max(0.0, t - 0.3) / 4.2))), 1.06, s)
    blue = ease((t - B.s(1) + 0.4) / 1.0)
    box = (w, lerp(4.2, 3.2, at(t, B.s(1) - 0.1, 0.5)))
    beads(ax, P[even], cx, cy, box, rgb(GOLD) + (rgb(BLUE) - rgb(GOLD)) * blue, a, sc=sc)
    if out.min() < 1:
        o = out[~even]
        beads(ax, P[~even], cx, cy, box, rgb(GOLD) + (rgb(RED) - rgb(GOLD)) * ease(3 * o)[:, None], a, d=1 - o, zorder=3, sc=sc)
    if come.max() > 0:
        n = come[even][:, None]
        beads(ax, P[even] + V2 * n, cx, cy, box, BLUE, a, d=ease(1.3 * n[:, 0]), zorder=2.9, sc=sc)
    if s > 0:
        beads(ax, P, 4.15, 4.5, (3.7, 3.2), GOLD, a * s, sc=sc)
        tt, tn = cue(B, 1, 'the beads touch'), cue(B, 1, 'they never do')
        ax.text(4.15, 0.85, 'they touch', color=GOLD, fontsize=24, ha='center', va='center', alpha=a * at(t, tt, 0.5))
        ax.text(11.85, 0.85, 'they never do', color=BLUE, fontsize=24, ha='center', va='center', alpha=a * at(t, tn, 0.5))
        k = at(t, tt - 0.1, 0.4) * a                                # where beads touch, a spark; where they do not, the gap
        if k > 0:
            for m, n_ in P:
                x, y = 4.15 + sc * (m + 0.5), 4.5 + sc * n_
                if abs(x - 4.15) < 2.9 and abs(y - 4.5) < 2.9:
                    glowdot(ax, x, y, WHITE, k * (0.35 + 0.65 * max(0.0, math.sin(3.2 * (t - tt) - 0.9 * m - 0.6 * n_)) ** 2), ms=6, r=2, zorder=6)
        k = at(t, tn - 0.2, 0.4) * a * (1 - at(t, cue(B, 1, 'No turn') - 0.6, 0.4))
        if k > 0:
            Z = np.vstack([P[even], P[even] + V2]) * sc
            Z = Z[(np.abs(Z[:, 0]) < 2.8) & (np.abs(Z[:, 1]) < 2.8)]
            for i in range(len(Z)):
                for j in range(i):
                    v = Z[j] - Z[i]
                    L_ = np.hypot(*v)
                    if L_ < 1.5 * sc:                             # nearest neighbours: 1.41 apart, so 0.41 of clear space
                        f = 0.5 + 0.5 * math.sin(4.0 * (t - tn))
                        p0, p1 = Z[i] + v * (0.5 * sc / L_), Z[j] - v * (0.5 * sc / L_)
                        ax.plot([cx + p0[0], cx + p1[0]], [cy + p0[1], cy + p1[1]], color=WHITE, lw=2.5 + 2 * f, alpha=k, zorder=6, solid_capstyle='butt')
        tm = cue(B, 1, 'No turn') - 0.5
        g = at(t, tm, 0.5)
        if g > 0:                                                 # the first crystal's outline turned over the second
            Q = turn(P * sc, 2.4 * ease((t - tm) / 3.6))
            m = np.hypot(Q[:, 0], Q[:, 1]) < 3.3
            for q in Q[m]:
                ax.add_patch(mp.Circle((cx + q[0], cy + q[1]), sc / 2, fc='none', ec=GOLD, lw=2.4, alpha=0.95 * g * a, zorder=5))


def upos(a, b, c, u):
    """The plane of space (right) and time (up): s = a + b, tau = a - b; light rays at 45 degrees."""
    return c[0] + u * (a + b) / 2 ** 0.5, c[1] + u * (a - b) / 2 ** 0.5


def plane_grid(ax, c, u, R, a, n=9):
    """The plane's grid, its light rays, and a round window of radius R."""
    i, j = np.meshgrid(np.arange(-n, n + 1), np.arange(-n, n + 1), indexing='ij')
    x, y = upos(i.ravel(), j.ravel(), c, u)
    m = np.hypot(x - c[0], y - c[1]) < R
    ax.scatter(x[m], y[m], s=34, facecolors='none', edgecolors='#7f8aa3', linewidths=1.3, alpha=a, zorder=2)
    q = R / 2 ** 0.5
    for sg in (1, -1):
        ax.plot([c[0] - q, c[0] + q], [c[1] - sg * q, c[1] + sg * q], color=YELLOW, lw=1.6, alpha=0.55 * a, zorder=1.5)


def boost_scene(fig, t, B):
    """Beats 2 and 3: the boost in the added plane, its misses, and the slides that cancel them."""
    a = min(at(t, B.s(2) + 0.1, 0.7), 1 - at(t, B.s(4) - 0.1, 0.6))
    if a <= 0:
        return
    ax = cam(fig)
    move = ease((t - B.s(3) + 0.3) / 1.4)
    c = (lerp(8.0, 11.75, move), lerp(4.45, 4.55, move))
    u, R = lerp(1.22, 0.98, move), lerp(3.75, 3.3, move)
    plane_grid(ax, c, u, R, a)
    tm, th = cue(B, 2, 'One light ray'), cue(B, 2, 'and the points')
    # the frame: time and space arrows, which tilt with the boost
    if move < 1:
        s = 2.0 ** ease((t - tm) / 3.2)
        for (p, q, lab, col, w_) in ((1, -1, 'time', WHITE, 'one of time'), (1, 1, 'space', WHITE, 'one direction')):
            grow = at(t, cue(B, 2, w_) - 0.2, 0.8)
            al = a * (1 - move) * min(1.0, 2 * grow)
            if al <= 0:
                continue
            x, y = upos(2.0 * p * s ** 1, 2.0 * q / s, c, u)
            x, y = c[0] + (x - c[0]) * grow, c[1] + (y - c[1]) * grow
            f = min(1.0, 0.93 * R / math.hypot(x - c[0], y - c[1]))
            x, y = c[0] + (x - c[0]) * f, c[1] + (y - c[1]) * f
            arrow(ax, c[0], c[1], x, y, al, col, lw=2.6, head=18)
            ax.text(x + (0.18 if lab == 'time' else 0.2), y + 0.2, lab, color=col, fontsize=24, alpha=al, path_effects=OUT, zorder=8)
        k = at(t, cue(B, 2, 'It brings'), 0.6) * a * (1 - move)
        q = R / 2 ** 0.5
        for m in range(8):                                        # light, always along the two rays, whatever the frame does
            f = (0.42 * t + m / 4) % 1.0 * 2 - 1
            sg = 1 if m < 4 else -1
            glowdot(ax, c[0] + sg * q * f, c[1] + q * f, YELLOW, 0.9 * a * (1 - move) * at(t, B.s(2) + 0.8, 0.6) * min(1.0, 5 * (1 - abs(f))), ms=7, r=2, zorder=7)
        ax.text(c[0] + q + 0.1, c[1] + q + 0.15, 'a light ray', color=YELLOW, fontsize=24, alpha=k, ha='left')
        ax.text(c[0] + q + 0.1, c[1] - q - 0.35, 'a light ray', color=YELLOW, fontsize=24, alpha=k, ha='left')
    hy = at(t, th - 1.4, 0.9) * a * (1 - 0.75 * move)
    if hy > 0:
        x = np.exp(np.linspace(-2.6, 2.6, 160))
        for k in (1, 2, 4):
            for sa, sb in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                X, Y = upos(sa * x * k ** 0.5, sb * k ** 0.5 / x, c, u)
                m = np.hypot(X - c[0], Y - c[1]) < R
                ax.plot(X[m], Y[m], color=TEAL, lw=1.5, alpha=0.5 * hy, zorder=1.4)
    # beat 2: a block of grid points slides under the boost
    if move < 1:
        i, j = np.meshgrid(np.arange(-2, 3), np.arange(-3, 4), indexing='ij')
        i, j = i.ravel(), j.ravel()
        g = ease((t - tm) / 3.2)
        X, Y = upos(i * 2.0 ** g, j / 2.0 ** g, c, u)
        done = at(t, tm + 2.8, 0.6)
        for x, y, b_ in zip(X, Y, j):
            if math.hypot(x - c[0], y - c[1]) > R:
                continue
            glowdot(ax, x, y, mix(WHITE, RED if b_ % 2 else GOLD, done), a * (1 - move) * at(t, B.s(2) + 0.9, 0.5), ms=11, r=2)
    # beat 3: points of lattice + plane, seen in both windows
    if move > 0:
        am = a * move
        P = D()['pts']
        t1, t2 = cue(B, 3, 'But let') + 0.1, cue(B, 3, 'and every miss') + 0.2
        s = ease((t - t1) / max(0.5, t2 - t1 + 0.6))
        X, aa, bb = P[:, :1] * E1 + P[:, 1:2] * E2, P[:, 2].astype(float), P[:, 3].astype(float)
        Y, a2, b2 = step_map(X, aa, bb, s, 1.0, s)
        S, even = crystal_sites(8)
        sites0, sites1 = S, np.vstack([S[even], S[even] + V2])
        lc = (4.2, 4.55)
        for Z, col, al in ((sites0, GOLD, 1 - s), (sites1, BLUE, s)):
            m = (np.abs(Z[:, 0]) * SC < 3.35) & (np.abs(Z[:, 1]) * SC < 3.3)
            if al > 0:
                ax.scatter(lc[0] + SC * Z[m, 0], lc[1] + SC * Z[m, 1], s=420, facecolors='none', edgecolors=col, linewidths=2.0, alpha=am * al, zorder=2)
        miss = P[:, 3] % 2 != 0
        ok = at(t, t2 + 0.5, 0.5)
        for k in range(len(P)):
            col = mix(RED, GREEN, ok) if miss[k] else mix(GOLD, GREEN, ok)
            x, y = upos(a2[k], b2[k], c, u)
            big = 11 + (9 * (0.5 - 0.5 * math.cos(5.0 * (t - B.s(3)))) * (1 - s) if miss[k] else 0)          # the misses call out until they are cured
            glowdot(ax, x, y, col, am, ms=big, r=2)
            glowdot(ax, lc[0] + SC * Y[k, 0], lc[1] + SC * Y[k, 1], col, am, ms=big, r=2)
        ax.text(lc[0], 0.75, 'the crystal', color=mix(GOLD, BLUE, s), fontsize=24, ha='center', va='center', alpha=am)
        ax.text(c[0], 0.75, 'the added plane', color=WHITE, fontsize=24, ha='center', va='center', alpha=am)
        ax.text(8.0, 4.55, '+', color=GREY, fontsize=44, ha='center', va='center', alpha=am)


def sky_scene(fig, t, B):
    """Beat 4: every light ray of the lattice as a ball, moved by slide, boost, slide."""
    a = min(at(t, B.s(4) - 0.05, 0.8), 1 - at(t, B.e(4) - 0.5, 0.5))
    if a <= 0:
        return
    ts, te = B.s(4), B.e(4)
    ax = cam(fig, 8, 4.5, keyed(t, [(ts, 9.0), (ts + 8.0, 8.3), (te - 4.0, 9.0), (te, 8.5)]))
    d = D()
    A, g = d['rays'], d['gold']
    X, aa, bb = A[:, :1] * E1 + A[:, 1:2] * E2, A[:, 2].astype(float), A[:, 3].astype(float)
    t1, t2, t3 = cue(B, 4, 'Slide,'), cue(B, 4, 'boost, slide'), cue(B, 4, 'slide: the')
    s1, s2, s3 = ease((t - t1) / 0.9), ease((t - t2 - 0.25) / 1.0), ease((t - t3 - 0.7) / 3.0)
    Y, _, b2 = step_map(X, aa, bb, s1, s2, s3)
    with np.errstate(divide='ignore', invalid='ignore'):
        z, dia = np.nan_to_num(Y / b2[:, None]), np.minimum(1 / np.abs(b2), 1e6)
    t0 = cue(B, 4, 'are one lattice')                             # the first crystal alone, then the rest of the rays, the larger first
    fill = np.array([ease((t - t0 - 0.28 * min(12, b)) / 1.0) for b in range(int(A[:, 3].max()) + 1)])[A[:, 3]]
    dia = np.where(A[:, 3] == 1, dia, dia * fill)
    k = np.isfinite(dia) & (dia > 0.05) & (dia < 60) & (np.abs(z[:, 0]) < 6.4 + dia / 2) & (np.abs(z[:, 1]) < 3.7 + dia / 2)
    k = np.nonzero(k)[0]
    k = k[np.argsort(dia[k])]
    xy = np.array([8.0, 4.5]) + SC * z[k]
    dd = SC * dia[k]
    col = np.where(g[k][:, None], rgb(GOLD), rgb(BLUE))
    small, mid = dd < 0.2, (dd >= 0.2) & (dd < 0.7)
    shaded(ax, xy[small], dd[small], col[small], a, 2.0, 3)
    shaded(ax, xy[mid], dd[mid], col[mid], a, 2.1, 6)
    big, huge = (dd >= 0.7) & (dd < 1.9), dd >= 1.9
    shaded(ax, xy[big], dd[big], col[big], a, 2.2, 14)
    shaded(ax, xy[huge], dd[huge], col[huge], a, 2.3, 44, glass=(9.0 - dd[huge]) / 6.5)       # one that nears the eye turns to glass
    # the crystal spelled by the big ones
    f0 = at(t, cue(B, 4, 'the big gold'), 0.6) * (1 - at(t, t1 - 0.1, 0.3))
    f1 = at(t, t3 + 3.5, 0.6)
    P, even = crystal_sites(8)
    for f, sites, dirs in ((f0, P, (E1, E2)), (f1, np.vstack([P[even], P[even] + V2]), (V2, V2 - 2 * E1))):
        if f > 0:
            seg = np.array([[p, p + q] for p in sites for q in dirs if abs(p[0]) < 8 and abs(p[1]) < 5])
            ax.add_collection(LineCollection(np.array([8.0, 4.5]) + SC * seg, colors=WHITE, linewidths=2.0, alpha=0.8 * f * a, zorder=5))
    al = at(t, cue(B, 4, 'These balls') + 0.5, 0.5) * (1 - at(t, t1 - 0.4, 0.4)) * a
    if al > 0:
        ax.add_patch(mp.FancyBboxPatch((3.6, 0.62), 8.8, 0.62, boxstyle='round,pad=0.05,rounding_size=0.2', fc=BG, ec='none', alpha=0.88 * al, zorder=8))
        note(ax, 8.0, 0.93, [('a ball: one light ray.  ', WHITE), ('Gold', GOLD), (' or ', WHITE), ('blue', BLUE), (': the crystal you see along it', WHITE)], al, size=20)
    for s, w0, w1, y in (('slide', t1, t2, 0), ('boost', t2 + 0.2, t3 + 0.4, 0), ('slide', t3 + 0.6, t3 + 3.6, 0)):
        al = min(at(t, w0, 0.25), 1 - at(t, w1, 0.25)) * a
        if al > 0:
            ax.text(0.7, 8.1, s, color=YELLOW, fontsize=36, va='center', alpha=al, zorder=9, path_effects=[pe.withStroke(linewidth=8, foreground=BG)])


ROOTS24 = [24 * h for h in (46, 30, 30, 25, 22, 18, 18, 16, 14, 13, 12, 12, 10, 10, 9, 8, 7, 6, 6, 5, 4, 3, 2, 0)]      # Rank24Ladder.niemeier


def rose(ax, P, x, y, r, a, col=GOLD, ms=3.0, E=None, th=0.0, zorder=4):
    if a <= 0:
        return
    Q = np.array([x, y]) + r * turn(P, th)
    if E is not None:
        ax.add_collection(LineCollection(Q[E], colors=BLUE, linewidths=0.4, alpha=min(0.12, 0.034 * r) * a, zorder=zorder - 1))
    ax.scatter(Q[:, 0], Q[:, 1], s=ms ** 2, color=col, alpha=a, linewidths=0, zorder=zorder)


def nx(r):
    """The place of the number r on the line of dimensions."""
    return 1.6 + 0.52 * (r - 2)


def cone_tile(ax, x, y, big, a, t, k=0):
    """The added plane: a diamond with its two light rays, two hyperbolas and a point that a boost carries along."""
    if a <= 0:
        return
    ax.add_patch(mp.Polygon([(x - big, y), (x, y + big), (x + big, y), (x, y - big)], closed=True, fc='#1a2438', ec=YELLOW, lw=2.2, alpha=0.95 * a, zorder=6))
    for sg in (1, -1):
        ax.plot([x - big / 2, x + big / 2], [y - sg * big / 2, y + sg * big / 2], color=YELLOW, lw=1.3, alpha=0.8 * a, zorder=6.1)
    h, m = np.linspace(-0.95, 0.95, 40), 0.32 * big
    for sg in (1, -1):
        ax.plot(x + sg * m * np.cosh(h), y + m * np.sinh(h), color=TEAL, lw=2.0, alpha=a, zorder=6.2)
        ax.plot(x + m * np.sinh(h), y + sg * m * np.cosh(h), color=TEAL, lw=2.0, alpha=a, zorder=6.2)
    v = (0.5 * t + 0.4 * k) % 1.9 - 0.95
    glowdot(ax, x + m * math.cosh(v), y + m * math.sinh(v), GOLD, a, ms=9, r=2, zorder=6.5)


def ladder_scene(fig, t, B):
    """Beats 5 and 6: how many lattices of the kind there are in 8, 16, 24 dimensions, and one each in 10, 18, 26. The flat pair is at 2 and 4."""
    a = min(at(t, B.s(5) - 0.05, 0.6), 1 - at(t, B.s(8) + 0.65, 0.35), max(1 - at(t, B.s(7) - 0.1, 0.5), at(t, B.e(7) - 1.7, 0.5)))
    if a <= 0:
        return
    pan = 9.3 * ease((t - B.e(7) + 0.9) / 1.4)
    ax = cam(fig, 8.0 + pan)
    d = D()
    y0, ys, yt = 1.55, 3.75, 6.3
    run = lerp(3.4, 27, ease((t - B.s(5) - 0.4) / 2.6))
    ax.plot([0.9, run], [y0, y0], color=DIM, lw=2, alpha=a)
    for r in range(1, 48):
        if nx(r) > run:
            break
        ax.plot([nx(r)] * 2, [y0 - 0.07, y0 + 0.07], color=DIM, lw=1.5, alpha=a)
    tc = [B.s(5) - 0.3, cue(B, 5, 'In eight') - 0.1, cue(B, 5, 'In sixteen') - 0.2, cue(B, 5, 'In twenty-four') - 0.2]
    tl = cue(B, 5, 'only Leech')
    tp = [B.s(5) + 0.6] + [B.s(6) + 0.1 + 0.3 * k for k in range(3)]
    ends = {}
    for k, r in enumerate((2, 8, 16, 24)):
        s = at(t, tc[k], 0.5) * a
        f = ease((t - tp[k] - 0.5) / 1.0)
        ax.text(nx(r), y0 - 0.5, str(r), color=mix(WHITE, GREY, f), fontsize=34, ha='center', va='center', alpha=s)
        ax.text(nx(r + 2), y0 - 0.5, str(r + 2), color=YELLOW, fontsize=34, ha='center', va='center', alpha=a * f)
        x, dim = nx(r), 1 - 0.45 * f
        if k == 0:                                                # the flat pair, small
            P, even = crystal_sites(8)
            for Z, col, y in ((P, GOLD, ys + 0.62), (np.vstack([P[even], P[even] + V2]), BLUE, ys - 0.62)):
                m = (np.abs(Z[:, 0]) < 1.6) & (np.abs(Z[:, 1]) < 1.3)
                shaded(ax, np.array([x, y]) + 0.27 * Z[m], np.full(m.sum(), 0.27), np.tile(rgb(col), (m.sum(), 1)), s * dim, 4, 7)
            ends[k] = [(x, ys + 0.62), (x, ys - 0.62)]
        elif k == 1:
            rose(ax, d['rose'], x, ys, 1.1, s * dim, E=d['E'], ms=3.4, th=0.05 * t)
            ends[k] = [(x, ys)]
        elif k == 2:
            for sg in (1, -1):
                rose(ax, d['rose'], x + sg * 0.56, ys + 1.0, 0.53, s * dim, ms=2.2, th=0.05 * t)
            rose(ax, d['d16'], x, ys - 0.85, 0.95, s * dim, ms=2.6, col='#c39bd6', th=-0.05 * t)
            ends[k] = [(x, ys + 1.0), (x, ys - 0.85)]
        else:
            ends[k] = []
            for m, n in enumerate(ROOTS24):
                q = at(t, tc[3] + 0.25 + 0.05 * m, 0.4) * s
                gx, gy = x + (m % 6 - 2.5) * 0.62, ys + (1.5 - m // 6) * 0.72
                hot = at(t, tl, 0.5) if n == 0 else 0
                ends[k].append((gx, gy))
                ax.add_patch(mp.Circle((gx, gy), 0.28, fc='none', ec=mix(DIM, YELLOW, hot), lw=1.3 + 2.4 * hot, alpha=q * (dim if n else 1), zorder=4))
                if n:
                    ax.add_patch(mp.Circle((gx, gy), 0.26 * math.sqrt(n / ROOTS24[0]), fc=GOLD, ec='none', alpha=q * dim, zorder=4))
        # the added plane, and every lattice of the floor running into it
        p = at(t, tp[k], 0.6) * a
        X, big = nx(r + 2), 0.62 if k == 0 else 0.98
        Y = yt if k else 5.75
        for (gx, gy) in ends[k]:
            u = np.linspace(0, 1, 30)
            cx_, cy_ = gx + (X - gx) * ease(u), gy + (Y - gy) * u
            lx, ly = partial(cx_, cy_, f)
            ax.plot(lx, ly, color=YELLOW, lw=1.6, alpha=0.45 * p * min(1, 3 * f), zorder=3)
        ax.plot([X, X], [y0 + 0.1, y0 + 0.1 + (Y - big - y0 - 0.1) * f], color=YELLOW, lw=1.2, ls=(0, (2, 4)), alpha=0.7 * a * f, zorder=1)
        cone_tile(ax, X, lerp(Y + 2.5, Y, ease((t - tp[k]) / 0.8)), big, p, t, k)
    c = 1 - at(t, B.s(6), 0.4)
    ax.text(nx(4) + 0.95, 5.75, 'space\nand time', color=GREY, fontsize=22, ha='left', va='center', alpha=a * at(t, tp[0] + 0.9, 0.4) * (1 - at(t, tc[1] - 0.2, 0.4)), linespacing=1.05)
    for k, (r, s) in enumerate(((8, 'only $E_8$'), (16, 'two'), (24, 'twenty-four'))):
        ax.text(nx(r), 5.95, s, color=WHITE, fontsize=28, ha='center', va='center', alpha=a * at(t, tc[k + 1] + 0.3, 0.5) * c)
    s = at(t, tl, 0.5) * a
    ax.text(ends[3][-1][0] + 0.1, ends[3][-1][1] - 0.52, 'Leech', color=YELLOW, fontsize=22, ha='center', va='center', alpha=s)
    ax.text(8.0, 8.2, 'the kind: even, unimodular (one point per unit of volume)', color=GREY, fontsize=22, ha='center', va='center',
            alpha=a * at(t, tc[1] + 0.5, 0.5) * c)
    ax.text(8.0, 7.6, 'the fuller the disc, the more short vectors: Leech has none', color=GREY, fontsize=22, ha='center', va='center', alpha=s * c)
    ts, te = cue(B, 6, 'String theory'), cue(B, 6, 'and eighteen')
    for r, s1, tt in ((10, 'the superstring\'s\nspacetime', ts), (26, 'the bosonic\nstring\'s spacetime', ts + 0.6), (18, 'charges of the two heterotic\nstrings on a circle: one theory', te)):
        ax.text(nx(r), 7.68, s1, color=WHITE, fontsize=22, ha='center', va='center', alpha=a * at(t, tt, 0.5), linespacing=1.1)
    ax.text(8.0, 8.42, 'the numbers agree; that there is a reason is a reading, not a theorem', color=GREY, fontsize=20,
            ha='center', va='center', alpha=a * at(t, ts + 1.0, 0.6) * (1 - ease(pan)))
    g = at(t, B.s(8) - 0.4, 0.5) * a
    ax.text(nx(32), y0 - 0.5, '32', color=WHITE, fontsize=34 + 26 * g, ha='center', va='center', alpha=g)


PAGES = (6, 141, 241, 74)                    # where the pages stand round the spine, in degrees (the first three as in p3_penrose)
PCOL = (TEAL, PURPLE, PINK, BLUE)


def page_book(ax, cx, cy, sc, glue, t, a, H=1.25, W=1.95, beat_=()):
    """The hole's planes of spin as the pages of p3_penrose, a turning hand on each: `glue` says how far each page is in."""
    if a <= 0:
        return []
    S = Scene3(rot3(0.0, 0.50), cx, cy, sc)
    az = [math.radians(d) + 0.10 * math.sin(0.5 * t) for d in PAGES]
    mid = [None] * 4
    for k in sorted(range(4), key=lambda k: math.sin(az[k])):
        g = glue[k]
        if g <= 0:
            continue
        z, off, al = 3 + math.sin(az[k]), 1.1 * (1 - g), a * g
        P = lambda u, v: S.project(np.stack(np.broadcast_arrays(np.asarray(u, float) * math.cos(az[k]), np.asarray(v, float),
                                                                np.asarray(u, float) * math.sin(az[k])), -1))
        q = P(np.array([off, off + W, off + W, off, off]), np.array([-H, -H, H, H, -H]))
        ax.add_patch(mp.Polygon(q[:4, :2], closed=True, fc=PCOL[k], alpha=0.22 * al, lw=0, zorder=z))
        ax.plot(q[:, 0], q[:, 1], color=PCOL[k], lw=3 + 5 * (beat_[k] if len(beat_) else 0), alpha=al, zorder=z + 0.1)
        um, R, th = off + W / 2, 0.72, np.linspace(0, 2 * math.pi, 70)
        q = P(um + R * np.cos(th), R * np.sin(th))
        ax.plot(q[:, 0], q[:, 1], color=WHITE, lw=1.4, alpha=0.6 * al, zorder=z + 0.2)
        h = (1.5 - 0.23 * k) * t                                  # it spins in this plane, at its own rate
        tail = np.linspace(h - 1.1, h, 24)
        q = P(np.append(um + R * np.cos(tail), um), np.append(R * np.sin(tail), 0.0))
        ax.add_patch(mp.Polygon(q[:, :2], closed=True, fc=PCOL[k], alpha=0.45 * al, lw=0, zorder=z + 0.2))
        q = P(np.array([um, um + R * math.cos(h)]), np.array([0.0, R * math.sin(h)]))
        ax.plot(q[:, 0], q[:, 1], color=WHITE, lw=4, alpha=al, zorder=z + 0.4, solid_capstyle='round')
        mid[k] = P(np.array([um]), np.array([-H]))[0, :2]
    q = S.project(np.array([[0, -H - 0.12, 0], [0, H + 0.12, 0]]))
    glow(ax, q[:, 0], q[:, 1], WHITE, a * min(1.0, sum(glue)), lw=5, r=2, zorder=3.05)
    # the hole itself, with a band and spots that show it spinning
    al = a * (1 - 0.35 * min(1.0, sum(glue) / 3))
    T = Scene3(rot3(1.1 * t, 0.50), cx, cy, sc)
    b = np.linspace(0, 2 * math.pi, 60)
    T.ball(np.zeros(3), 0.62 - 0.17 * min(1.0, sum(glue)), GOLD, n=22, ambient=0.40)
    T.draw(ax, al, zorder=3.6)
    rb = 0.63 - 0.17 * min(1.0, sum(glue))
    for q0 in np.linspace(0, 2 * math.pi, 6)[:-1]:                # meridians that turn with it
        m = np.linspace(-1.35, 1.35, 30)
        X = rb * np.column_stack([np.cos(m) * math.cos(q0), np.sin(m), np.cos(m) * math.sin(q0)])
        q = T.project(X)
        f = q[:, 2] > 0
        if f.sum() > 1:
            ax.plot(np.where(f, q[:, 0], np.nan), np.where(f, q[:, 1], np.nan), color='#7a4d14', lw=2.2, alpha=0.8 * al, zorder=3.7)
    return mid


def boost_icon(ax, x, y, big, j, t, a, col, lit=1.0):
    """A boost by the j-th power of two on the added plane's light rays: the point runs along its hyperbola from the square's corner; j = 0 stays."""
    if a <= 0:
        return
    for sg in (1, -1):
        ax.plot([x - big, x + big], [y - sg * big, y + sg * big], color=YELLOW, lw=1.3, alpha=0.55 * a, zorder=4)
    h, m = np.linspace(-1.15, 1.15, 50), 0.52 * big
    for sg in (1, -1):
        ax.plot(x + m * np.sinh(h), y + sg * m * np.cosh(h), color=mix(GREY, col, lit), lw=2.2, alpha=a, zorder=4.1)
    v = 0.36 * j * math.sin(1.7 * t)                              # to the rapidity j log 2, drawn to one scale
    for sg in (1, -1):
        glowdot(ax, x + sg * m * math.sinh(v), y + sg * m * math.cosh(v), mix(WHITE, col, lit), a, ms=12, r=2, zorder=5)


SHARES = [2 ** (3 + j) + 2 ** (3 - j) for j in range(4)]           # 16 + 20 + 34 + 65 = 135, the steps out of E8 at two


def hole_scene(fig, t, B):
    """Beat 7: the 135 steps out of E8 at two sort themselves into four boosts; one rests, three move, and a hole in eight dimensions has three
    planes of spin. The plane adds one to both."""
    a = min(at(t, B.s(7) + 0.1, 0.6), 1 - at(t, B.e(7) - 1.9, 0.5))
    if a <= 0:
        return
    ax = cam(fig)
    d = D()
    t1, t2, t3, t4 = B.s(7) + 0.5, cue(B, 7, 'The count is'), cue(B, 7, 'One of them'), cue(B, 7, 'in eight')
    t5, t6, t7, t8 = cue(B, 7, 'And a black hole'), cue(B, 7, 'can spin'), cue(B, 7, 'Add the plane'), cue(B, 7, 'Both count')
    more = ease((t - t7 - 0.7) / 1.1)
    old, new = 1 - ease(2.4 * more), ease(2.4 * more - 1.4)     # the old label leaves before the new one comes
    xs = [lerp(1.35 + 1.72 * j, 1.05 + 1.42 * j, more) for j in range(5)]
    yi = 2.35
    # the lattice and its steps, then the steps sorted by boost
    c, R = np.array([2.35, 6.25]), 1.0
    away = ease((t - t7 + 0.3) / 0.7)
    rose(ax, d['rose'], c[0], c[1], R, a * (1 - at(t, t8 - 0.4, 0.5)), E=d['E'], ms=3.4, th=0.08 * t)
    n = sum(SHARES)
    assert n == 135
    out = ease((t - t1) / 1.4)
    k, home = 0, np.zeros((n, 2))
    for j, m in enumerate(SHARES):
        for i in range(m):
            home[k] = xs[j] + 0.20 * (i % 4 - 1.5), 3.55 + 0.165 * (i // 4)
            k += 1
    turn_ = np.random.default_rng(3).permutation(n)
    th = 2 * math.pi * turn_ / n + 0.08 * t
    ring = c + np.column_stack([np.cos(th), np.sin(th)]) * (R + 0.55 * out + 0.10 * np.sin(3 * t + th * 5))[:, None]
    go = np.array([ease((t - t2 - 0.1 - 0.006 * i) / 0.9) for i in range(n)])[:, None]
    P = ring + (home - ring) * go
    col = np.array([rgb(GREY if j == 0 else PCOL[j - 1]) for j, m in enumerate(SHARES) for _ in range(m)])
    al = a * out * (1 - away)
    seg = np.stack([np.broadcast_to(c, P.shape) + (ring - c) * 0.62, ring], axis=1)
    ax.add_collection(LineCollection(seg, colors=WHITE, linewidths=1.2, alpha=0.5 * al * (1 - float(go.mean())), zorder=3))
    ax.scatter(P[:, 0], P[:, 1], s=34, c=rgb(WHITE) + (col - rgb(WHITE)) * go, alpha=al, linewidths=0, zorder=5)
    txt(ax, 3.95, 7.25, 'every step out,', al, size=24, color=WHITE)
    txt(ax, 3.95, 6.75, 'at the prime two', al, size=24, color=WHITE)
    # the boosts
    for j in range(5):
        s = a * (at(t, t2 + 0.25 * j, 0.6) if j < 4 else more)
        lit = 0.0 if j == 0 else at(t, t4 + 0.25 * j - 0.3, 0.5)
        boost_icon(ax, xs[j], yi, 0.60 - 0.06 * more, j, t, s, WHITE if j == 0 else PCOL[j - 1], lit)
    txt(ax, xs[0], 1.25, 'still', a * at(t, t3, 0.5), size=26, color=GREY, ha='center')
    mv = a * at(t, t4 + 0.5, 0.5)
    txt(ax, (xs[1] + xs[3]) / 2, 1.25, 'three move', mv * old, size=28, color=WHITE, ha='center')
    txt(ax, (xs[1] + xs[4]) / 2, 1.25, 'four move', mv * new, size=28, color=WHITE, ha='center')
    # the hole's planes of spin
    fly = [min(1.0, max(0.0, (t - t6 + 0.7 - 0.6 * k) / 0.8)) for k in range(3)] + [min(1.0, max(0.0, (t - t7 - 1.3) / 0.8))]
    glue = [ease((t - t6 - 0.0 - 0.6 * k) / 0.8) for k in range(3)] + [ease((t - t7 - 2.0) / 0.8)]
    pulse = [at(t, t8 + 0.9, 0.4) * max(0.0, math.cos(2.6 * t - 1.2 * k)) ** 6 for k in range(4)]
    bk = a * at(t, t5 - 0.1, 0.7)
    mid = page_book(ax, 12.0, 4.75, 1.22, glue, t, bk, beat_=pulse)
    txt(ax, 12.0, 1.25, 'three planes of spin', bk * at(t, t6 + 0.6, 0.6) * old, size=28, color=WHITE, ha='center')
    txt(ax, 12.0, 1.25, 'four planes of spin', bk * new, size=28, color=WHITE, ha='center')
    txt(ax, 12.0, 0.65, "Myers and Perry's black hole", bk, size=22, color=GREY, ha='center')
    # a page comes from its boost
    for k, f in enumerate(fly):
        if 0 < f < 1:
            p0, p1 = np.array([xs[k + 1], yi]), np.array([12.0, 4.75])
            for g_ in np.linspace(0, 0.14, 8):
                u = ease(max(0.0, f - g_))
                q = p0 + (p1 - p0) * u + np.array([0, 1.5 * math.sin(math.pi * u)])
                glowdot(ax, q[0], q[1], PCOL[k], bk * (1 - 6 * g_), ms=15 - 60 * g_, r=2 if g_ == 0 else 0, zorder=8)
    for k in range(4):
        if pulse[k] > 0.02:
            ax.add_patch(mp.Circle((xs[k + 1], yi), 0.78, fc='none', ec=PCOL[k], lw=4 * pulse[k], alpha=pulse[k] * a, zorder=6))
    # why the two counts agree: the directions of space pair up into planes, and one is left over
    w = a * at(t, t8 - 0.1, 0.7)
    if w > 0:
        for m in range(9):
            k = m // 2
            x0, y0_ = xs[0], 4.55
            if m < 8:
                cx_, h = xs[k + 1], (1.5 - 0.23 * k) * t + math.pi * (m % 2)
                f = at(t, t8 + 0.5 + 0.25 * k, 0.6)
                x0, y0_ = cx_ + 0.31 * lerp(2 * (m % 2) - 1, math.cos(h), f), 4.55 + 0.31 * math.sin(h) * f
                if m % 2 == 0:
                    ax.add_patch(mp.Circle((cx_, 4.55), 0.31, fc='none', ec=PCOL[k], lw=2.4, alpha=w * f, zorder=4))
            glowdot(ax, x0, y0_, GREY if m == 8 else PCOL[k], w, ms=11, r=2, zorder=6)
        txt(ax, 3.9, 5.55, 'nine directions of space', w, size=26, color=WHITE, ha='center')
        txt(ax, (xs[1] + xs[4]) / 2, 3.75, 'four turning pairs', w * at(t, t8 + 1.2, 0.6), size=24, color=WHITE, ha='center')
        txt(ax, xs[0], 3.75, 'one over', w * at(t, t8 + 1.8, 0.6), size=24, color=GREY, ha='center')
    # the plane that is added
    f = ease((t - t7 + 0.1) / 0.8)
    if f > 0:
        cone_tile(ax, 8.0, lerp(10.2, 6.4, f), 0.85, a * (1 - ease((t - t7 - 1.8) / 0.7)), t)
    txt(ax, 8.0, 8.2, '8 dimensions', a * at(t, t4 - 0.1, 0.5) * old, size=32, color=YELLOW, ha='center')
    txt(ax, 8.0, 8.2, '10 dimensions', a * new, size=32, color=YELLOW, ha='center')


def corner(k, s):
    """The corners of a square, in the order 0, 1, 2, 3 = (-,-), (+,-), (-,+), (+,+)."""
    return np.array([(2 * (k & 1) - 1) * s, (2 * (k >> 1) - 1) * s])


def rank32_scene(fig, t, B):
    """Beat 8: three roses need a twist, four on a square do not."""
    a = min(at(t, B.s(8) + 0.95, 0.4), 1 - at(t, B.e(8) - 0.35, 0.4))
    if a <= 0:
        return
    ax = cam(fig)
    d = D()
    t3, tt, t4, tr = cue(B, 8, 'Three E'), cue(B, 8, 'need a twist'), cue(B, 8, 'With four'), cue(B, 8, 'what\'s left')
    tm, te = cue(B, 8, 'all four match'), cue(B, 8, 'they add up')
    q = ease((t - t4) / 1.2)
    c = np.array([8.0, 4.45])
    r = 1.25
    for k in range(4):
        th3 = math.pi / 2 + 2 * math.pi * k / 3
        tri = c + 2.15 * np.array([math.cos(th3), math.sin(th3)]) + np.array([0, -0.35])
        to = {0: 2, 1: 0, 2: 1, 3: 3}[k]
        sq = c + corner(to, 2.1)
        p = tri + (sq - tri) * q if k < 3 else sq + np.array([4.5, 0]) * (1 - q)
        s = at(t, t3 - 0.1 + 0.2 * k, 0.5) if k < 3 else at(t, t4, 0.5)
        tw = 0.0
        if k == 0:                                                # the twist: a fifth of a turn
            tw = 2 * math.pi / 5 * ease((t - tt) / 1.0) * (1 - ease((t - t4 - 0.3) / 1.0))
        rose(ax, d['rose'], p[0], p[1], r, a * s, E=d['E'], ms=4.0, th=tw + 0.22 * max(0.0, t - t4 - 1.0) * ease((t - t4 - 1.0) / 1.5))
        if k == 0:
            al = a * at(t, tt, 0.4) * (1 - at(t, t4 + 0.2, 0.6))
            ang = np.linspace(math.pi / 2, math.pi / 2 + max(tw, 1e-3), 30)
            glow(ax, p[0] + 1.5 * np.cos(ang), p[1] + 1.5 * np.sin(ang), PURPLE, al, lw=3.5)
            for z in (0, tw):
                ax.plot([p[0], p[0] + 1.42 * math.cos(math.pi / 2 + z)], [p[1], p[1] + 1.42 * math.sin(math.pi / 2 + z)], color=PURPLE, lw=2, alpha=al * (1 if z else 0.4), zorder=5)
            ax.text(p[0] + 1.75, p[1] + 0.7, 'a fifth of a turn', color='#c39bd6', fontsize=22, alpha=al, va='center')
    e = at(t, tr, 0.8) * a
    if e > 0:
        z = np.array([corner(k, 2.1) for k in (0, 1, 3, 2, 0)]) + c
        x, y = partial(z[:, 0], z[:, 1], ease((t - tr) / 1.4))
        glow(ax, x, y, WHITE, e, lw=2.6, zorder=2)
    ax.text(8.0, 4.75, 'all four match', color=WHITE, fontsize=26, ha='center', va='center', alpha=at(t, tm, 0.6) * a, path_effects=OUT, zorder=9)
    ax.text(8.0, 4.15, 'corner sum even', color=YELLOW, fontsize=26, ha='center', va='center', alpha=at(t, te, 0.6) * a, path_effects=OUT, zorder=9)
    s = at(t, t4 + 0.6, 0.6) * a
    ax.text(13.9, 4.75, '32', color=WHITE, fontsize=60, ha='center', va='center', alpha=s)
    ax.text(13.9, 3.95, 'dimensions,\nnothing short', color=GREY, fontsize=22, ha='center', va='center', alpha=s, linespacing=1.1)
    s = at(t, B.s(8) + 0.1, 0.4) * (1 - at(t, t4 + 0.1, 0.4)) * a
    ax.text(13.9, 4.75, '24', color=WHITE, fontsize=60, ha='center', va='center', alpha=s * at(t, tt + 0.5, 0.5))
    ax.text(13.9, 4.05, 'the Leech lattice', color=GREY, fontsize=22, ha='center', va='center', alpha=s * at(t, tt + 0.5, 0.5))


SHOW = 10                                   # how many of the 240 vectors are shown on the four planes


def planes_scene(fig, t, B, a):
    """Beat 9, first part: a vector of E8 as four arrows on four planes. The arrows end on points of one parity (lit in all four planes), and
    their sum lands on the doubled grid (yellow); choices of either parity run through in turn."""
    ax = cam(fig)
    d = D()
    V, R = d['V'], d['rose']
    ones = (np.abs(V) == 1).sum(1) == 4
    par = V[:, :2].sum(1) % 2                                    # the common parity of x + y at the four corners
    rng = np.random.default_rng(12)
    sets = [rng.permutation(np.nonzero(ones & (par == q))[0]) for q in (1, 0)]
    pick = np.array([sets[m % 2][m // 2] for m in range(SHOW)])
    dt = 0.8
    k = int(max(0, t - B.s(9) - 0.1) / dt)
    f = ease(((max(0, t - B.s(9) - 0.1) / dt) % 1) / 0.45)
    now, prev = V[pick[k % SHOW]].reshape(4, 2), V[pick[(k - 1) % SHOW]].reshape(4, 2)
    v = prev + (now - prev) * f if k else now * f
    q1, q0 = par[pick[k % SHOW]], par[pick[(k - 1) % SHOW]] if k else par[pick[0]]
    lit = q0 + (q1 - q0) * f                                     # 1: the odd points are lit, 0: the even ones
    c, sc = np.array([4.7, 4.55]), 0.62
    z = np.array([corner(k_, 2.2) for k_ in (0, 1, 3, 2, 0)]) + c
    ax.plot(z[:, 0], z[:, 1], color=GREY, lw=1.6, alpha=0.6 * a, zorder=1)
    g = np.arange(-1, 2)
    for m in range(4):
        o = c + corner(m, 2.2)
        ax.add_patch(mp.FancyBboxPatch((o[0] - 0.95, o[1] - 0.95), 1.9, 1.9, boxstyle='round,pad=0,rounding_size=0.12', fc='#141a28', ec='#34405c', lw=1.4, alpha=a, zorder=2))
        for i in g:
            for j in g:
                q = lit if (i + j) % 2 else 1 - lit
                ax.plot([o[0] + sc * i], [o[1] + sc * j], 'o', color=mix('#465068', TEAL, q), ms=6 + 5 * q, alpha=a, zorder=3)
        arrow(ax, o[0], o[1], o[0] + sc * v[m, 0], o[1] + sc * v[m, 1], a * ease(4 * np.hypot(*v[m]) - 1), GOLD, lw=4, head=20, zorder=5)
    # the corner sum
    s = v.sum(0)
    o, g = c, np.arange(-2, 3)
    for i in g:
        for j in g:
            ev = i % 2 == 0 and j % 2 == 0
            ax.plot([o[0] + 0.40 * i], [o[1] + 0.40 * j], 'o', color=YELLOW if ev else '#4a5368', ms=9 if ev else 4, alpha=a, zorder=3)
    glowdot(ax, o[0] + 0.40 * s[0], o[1] + 0.40 * s[1], WHITE, a, ms=12)
    note(ax, 8.0, 0.95, [('four arrows of one parity', TEAL), (', ', WHITE), ('sum on yellow', YELLOW), (': every such choice is a point of ', WHITE), ('$E_8$', GOLD)],
         a, size=22)
    rose(ax, R, 11.6, 4.75, 3.1, 0.75 * a, E=d['E'], ms=7)
    p0, p1 = R[pick[(k - 1) % SHOW]], R[pick[k % SHOW]]
    p = (p0 + (p1 - p0) * f if k else p1) * 3.1 + np.array([11.6, 4.75])
    glowdot(ax, p[0], p[1], WHITE, a, ms=15, zorder=8)


FLUX = [((1, 1, 0, 0), 1), ((1, 0, 0, 0), 0), ((1, 1, 1, 1), 1), ((2, 1, 0, 0), 0), ((2, 1, 1, 0), 1)]


def flux_scene(fig, t, B, a, t0, t1):
    """Beat 9, second part: in four dimensions four boxes share each face; their fluxes cancel to nothing unless they add up to an even number."""
    ax = cam(fig)
    ex, ey, ez, ew = np.array([1.9, 0.0]), np.array([0.0, 1.9]), np.array([2.75, 1.75]), np.array([-2.75, 1.75])
    c = np.array([8.0, 4.35])
    face = np.array([(-ex - ey) / 2, (ex - ey) / 2, (ex + ey) / 2, (-ex + ey) / 2])
    k = min(len(FLUX) - 1, int(max(0, t - t0) / max(0.4, (t1 - t0) / len(FLUX))))
    f, ok = FLUX[k]
    col = GREEN if ok else RED
    for m, dr in enumerate((ez, -ez, ew, -ew)):
        n = f[m]
        far = face + dr
        for i in range(4):
            j = (i + 1) % 4
            q = np.array([face[i], face[j], far[j], far[i]]) + c
            ax.add_patch(mp.Polygon(q, closed=True, fc=col, ec=WHITE, lw=1.6, alpha=a * 0.16 if n else a * 0.05, zorder=2))
            ax.plot(*np.array([q[0], q[3]]).T, color=WHITE, lw=1.6, alpha=0.8 * a, zorder=3)
            ax.plot(*np.array([q[2], q[3]]).T, color=WHITE, lw=1.6, alpha=0.8 * a, zorder=3)
        for w in range(n):                                       # flux lines through the box, into the face
            o = (w - (n - 1) / 2) * 0.45 * np.array([-dr[1], dr[0]]) / np.hypot(*dr)
            p0, p1 = c + o + dr * 0.98, c + o
            glow(ax, [p0[0], p1[0]], [p0[1], p1[1]], col, a, lw=4, zorder=5)
            u = (1.3 * t + 0.3 * w) % 1
            glowdot(ax, p0[0] + (p1[0] - p0[0]) * u, p0[1] + (p1[1] - p0[1]) * u, WHITE, a, ms=8, r=2, zorder=6)
    ax.add_patch(mp.Polygon(face + c, closed=True, fc=YELLOW, ec=YELLOW, lw=3, alpha=0.45 * a, zorder=4))
    s = sum(f)
    ax.text(8.0, 0.85, {True: 'even: it counts', False: 'odd: it cancels to nothing'}[bool(ok)], color=col, fontsize=26, ha='center', va='center', alpha=a)
    ax.text(8.0, 8.0, 'four boxes of SU(2) field, one shared face', color=WHITE, fontsize=24, ha='center', va='center', alpha=a)
    ax.text(14.2, 1.2, 'flat drawing of\nfour dimensions', color=DIM, fontsize=20, ha='center', va='center', alpha=a)


def tower_scene(fig, t, B, a, t0):
    """Beat 9, last part: four roses on a square, four of those, four of those."""
    h = math.exp(keyed(t, [(t0, math.log(4.5)), (t0 + 0.9, math.log(8.2)), (t0 + 2.1, math.log(19.0)), (t0 + 3.6, math.log(45.0))]))
    ax = cam(fig, 0, 0, h)
    d = D()
    P = d['rose']
    C = np.zeros((1, 2))
    lev = [1.7, 4.6, 11.4]
    first = np.array([-(lev[0] + lev[1] + lev[2])] * 2)
    for n, s in enumerate(lev):
        C = np.concatenate([C + corner(k, s) for k in range(4)])
    look = keyed(t, [(t0, 0.0), (t0 + 0.9, 1.0), (t0 + 2.1, 2.0), (t0 + 3.6, 3.0)])
    # the camera starts on one rose and backs away to the whole
    cen = [first, first + lev[0], first + lev[0] + lev[1], np.zeros(2)]
    i = min(2, int(look))
    c = cen[i] + (cen[i + 1] - cen[i]) * (look - i)
    w = h * 16 / 9
    ax.set_xlim(c[0] - w / 2, c[0] + w / 2)
    ax.set_ylim(c[1] - h / 2, c[1] + h / 2)
    z = [(0, 1, 3, 2, 0)]
    near = (np.abs(C[:, 0] - c[0]) < w / 2 + 1.3) & (np.abs(C[:, 1] - c[1]) < h / 2 + 1.3)
    Q = (C[near][:, None, :] + 1.28 * P[None]).reshape(-1, 2)
    ax.scatter(Q[:, 0], Q[:, 1], s=(34.0 / h) ** 2 + 0.25, color=GOLD, alpha=a, linewidths=0, zorder=4)
    G = np.zeros((1, 2))
    for n in (2, 1, 0):
        for o in G:
            q = np.array([corner(k, lev[n]) for k in z[0]]) + o
            ax.plot(q[:, 0], q[:, 1], color=(WHITE, BLUE, YELLOW)[n], lw=2.2 + 0.5 * n, alpha=0.75 * a * at(t, t0 + 0.3 + 1.1 * n, 0.6), zorder=3)
        G = np.concatenate([G + corner(k, lev[n]) for k in range(4)])


def rule_scene(fig, t, B):
    """Beat 9: planes, boxes, tower."""
    if t < B.s(9) - 0.05 or t > B.s(10) + 0.5:
        return
    t1, t2 = cue(B, 9, 'Four boxes') - 0.1, cue(B, 9, 'And it repeats') - 0.1
    a = min(at(t, B.s(9) - 0.05, 0.5), 1 - at(t, t1 - 0.2, 0.4))
    if a > 0:
        planes_scene(fig, t, B, a)
    a = min(at(t, t1, 0.4), 1 - at(t, t2 - 0.2, 0.4))
    if a > 0:
        flux_scene(fig, t, B, a, t1, t2)
    a = min(at(t, t2, 0.4), 1 - at(t, B.s(10), 0.5))
    if a > 0:
        tower_scene(fig, t, B, a, t2)


def last_scene(fig, t, B):
    """Beat 10: the three pictures side by side, then drawn together."""
    if t < B.s(10) + 0.1:
        return
    ax = cam(fig)
    tj = cue(B, 10, 'Now put')
    g = ease((t - tj) / 1.6)
    y = 4.5
    a = at(t, B.s(10) + 0.2, 0.5)
    sh = 1 - 0.3 * g
    x1, x2, x3 = lerp(2.9, 4.3, g), 8.0, lerp(13.1, 11.7, g)
    P, even = crystal_sites(8)
    u = 0.5 - 0.5 * math.cos(1.6 * (t - B.s(10)))
    beads(ax, P[even], x1, y, (2.5 * sh, 2.2 * sh), GOLD, a, sc=0.8 * sh, zorder=3)
    beads(ax, P[even] + V2 * u, x1, y, (2.5 * sh, 2.2 * sh), BLUE, a, d=u, sc=0.8 * sh, zorder=2.9)
    a2 = at(t, cue(B, 10, 'one change') - 0.1, 0.5)
    c = (x2, y)
    R, q = 2.2 * sh, 2.2 * sh / 2 ** 0.5
    for sg in (1, -1):
        ax.plot([c[0] - q, c[0] + q], [c[1] - sg * q, c[1] + sg * q], color=YELLOW, lw=1.8, alpha=0.7 * a2)
    h = np.linspace(-1.35, 1.35, 60)
    for m in (0.55 * sh, 1.0 * sh):
        for sg in (1, -1):
            for X, Y in ((sg * m * np.cosh(h), m * np.sinh(h)), (m * np.sinh(h), sg * m * np.cosh(h))):
                k = np.hypot(X, Y) < R
                ax.plot(c[0] + X[k], c[1] + Y[k], color=TEAL, lw=2, alpha=0.75 * a2)
        for n in range(3):
            v = (0.7 * t + n * 0.8) % 2.4 - 1.2
            if m * math.cosh(v) < R and math.hypot(m * math.cosh(v), m * math.sinh(v)) < R:
                glowdot(ax, c[0] + m * math.cosh(v), c[1] + m * math.sinh(v), GOLD, a2, ms=10, r=2)
                glowdot(ax, c[0] - m * math.cosh(v), c[1] - m * math.sinh(v), GOLD, a2, ms=10, r=2)
    a3 = at(t, cue(B, 10, 'one rule') - 0.1, 0.5)
    z = np.array([corner(k, 1.2 * sh) for k in (0, 1, 3, 2, 0)]) + np.array([x3, y])
    ax.plot(z[:, 0], z[:, 1], color=WHITE, lw=2.4, alpha=a3)
    for k in range(4):
        o = np.array([x3, y]) + corner(k, 1.2 * sh)
        rose(ax, D()['rose'], o[0], o[1], 0.75 * sh, a3, ms=2.6 * sh + 0.4, th=0.2 * t)


def draw(fig, t, B):
    flat_scene(fig, t, B)
    boost_scene(fig, t, B)
    sky_scene(fig, t, B)
    ladder_scene(fig, t, B)
    hole_scene(fig, t, B)
    rank32_scene(fig, t, B)
    rule_scene(fig, t, B)
    last_scene(fig, t, B)
    ax = cam(fig, zorder=9)
    a = min(B.a(0, 0.8), 1 - at(t, B.e(0) - 0.4, 0.8))
    if a > 0:
        ax.add_patch(mp.FancyBboxPatch((0.45, 7.98), 5.1, 0.72, boxstyle='round,pad=0.05,rounding_size=0.2', fc=BG, ec='none', alpha=0.85 * a))
    heading(ax, TITLE, a)
