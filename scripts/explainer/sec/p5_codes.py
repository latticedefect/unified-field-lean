"""How E eight comes out of one bit, and the codes out of E eight.

The idea: a code is a remainder. Going up, three bits and one rule (every face of the cube even) make E eight. Coming back, take E eight's points as they are
and forget everything but the remainder: by twos the sixteen patterns of Hamming's code appear, by threes the nine words of the tetracode. And the code is
the one that the flip between cold and hot cannot see. The viewer should leave knowing why there is a code inside a lattice, and what is special about it.

Claims:
- the corners marked so that every face is even: sixteen patterns: none, all, six faces, six slices through opposite sides, two tetrahedra -> counted in `prepare`;
  Vendor/Whole/Dec24/InversionPath/FourCorners.lean:274 e8_cube_faces; Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean code_rows, ham_steiner. (Hamming's code of length eight, the extended one)
- whole numbers on the corners, odd exactly on a pattern: E8, 240 shortest -> FourCorners.lean e8_cube_faces; CodeDescent.lean:1108 units_tower
- a bit less: 24, 4, 2 shortest arrows -> units_tower (Z, Z^2, D4, E8 as Lam_m); the small figures are those vectors in their planes of symmetry, computed
- with the one form x.y/2 for every number of bits, the room for a point (the root of the determinant) is 1 exactly at three bits -> CodeDescent.lean:834 latDet_eq_one_iff,
  latDet_values (1/2, 1/4, 1/4, 1, 64); a grid that is its own mirror (its own dual) has determinant 1 -> classical; three bits give the tree's even unimodular E8: lam_three
- E8 read along eight of its shortest arrows at right angles, modulo two: the 240 fall into 15 classes of 16, each class a pattern of the code (the sixteenth, all
  odd, has only longer vectors) -> computed and counted in `prepare`; the reading itself is classical (construction A, FourCorners.lean cA)
- four orthogonal hexagonal crystals: E8 is the points whose four charges modulo three are a word of the tetracode -> Vendor/Whole/Dec23/CubeGlue/Tetracode.lean:138 e8_glue;
  Vendor/Whole/Dec25/AbcStacking/ColourHole.lean:49 glue_bijOn. The windows are the projections of the 240 on the four planes of colourRoot, computed
- nine words, any two letters decide the others -> Tetracode.lean card_tetracode, eq_word (the first two); any two: computed in `prepare`
- 24 roots without colour, 27 for each of the eight other words, one for each choice of a place in each of the three coloured crystals -> Vendor/Whole/Dec23/CubeGlue/TetracodeRoots.lean
  card_rootsOf_zero, card_rootsOf, roots_states; Vendor/Whole/Dec25/AbcStacking/ColourStack.lean word_steps
- one spoiled letter is repaired in exactly one way, without being told which -> Vendor/Whole/Dec25/AbcStacking/ColourCode.lean:216 tetracode_perfect
- weights exp(-pi y |v|^2) in one crystal: cold (y large) the colours vanish against no colour, hot (y small) all three are alike -> Vendor/Whole/Dec25/AbcStacking/ColourFlip.lean:393
  cold_confines, :419 hot_frees; the flip y -> 1/y mixes the three shares: flip_zero, flip_one
- the sum over the nine words keeps its form under the flip, y^2 Z(y) is its own mirror image -> ColourFlip.lean:467 tetracode_flip; the sum over the colourless places alone is not
  (flip_zero); both curves are computed; that sum is E8's own theta function: ColourHole.lean:153 crystals_are_E8
- the flip trades a grid for its mirror grid (the places that meet every arrow of the grid in a whole number) -> classical (Poisson summation); for the colourless places it is flip_zero:
  the flip of their share is the sum over all the places, three for each colourless one; E8 is its own mirror grid -> its Gram determinant is 1 and the inverse is whole, checked in
  `prepare`; lam_three, latDet_eq_one_iff. Drawn: the lines ruled by two arrows of the crystal, their crossings, and the page folded over
- the mirror grid of a grid with room r has room 1/r (the small squares of the third beat) -> classical; computed from latDet
- 'colour' is a remainder modulo three in a crystal (the centre of the colour group has the same three classes); no statement about quarks -> ColourFlip.lean, ColourStack.lean "What is not here"
Changed after an independent check: the words sort the 240 shortest, not every point; the reason for the flip (the mirror grid) is shown, not asserted.
- eight rings of thirty, and one step of a thirtieth of a turn takes the 240 to themselves -> .lake/ym_gap/YMGap/PetrieRings.lean:366 eight_rings, :422 root_orbit; checked in `prepare`
27 December: Hamming's code is called back as the stencil of Part II (p2_code).
"""
import itertools
from engine import cue as word_at
from kit import *
import p4_join as J

TITLE = 'Codes inside E eight'
BEATS = [
    ("Sixteen patterns are left. Nothing, everything, the six faces, six slanted slices, and two pyramids. That's Hamming's code, the stencil of part two.", 0.5),
    ("Let each corner hold any whole number, odd where the pattern is marked and even everywhere else, and you have E eight, with its two hundred and forty shortest arrows.", 0.4),
    ("The cube was three bits. Take them away one at a time, and two hundred and forty drops to twenty-four, to four, to two. Keep one ruler throughout, "
     "and only three bits give each point exactly one unit of room. That's what a grid needs, to be its own mirror.", 0.4),
    ("Now go the other way. Take E eight as it is. Use eight of its arrows, all at right angles, as a ruler, and keep only whether each reading is odd or even. "
     "The two hundred and forty fall into fifteen heaps of sixteen, and each heap carries one of the patterns. The code comes out of E eight: it's the remainder.", 0.5),
    ("Take remainders by three, and another code comes out. Look at E eight through four windows. Each shows a flat crystal, with three kinds of place. "
     "Call them no colour, gold and blue. A colour here is only a remainder; it says nothing about quarks.", 0.3),
    ("One point of E eight is one place in every window. And the four colours aren't free: any two of them decide the rest. That leaves nine words, the tetracode.", 0.4),
    ("Sort the two hundred and forty by their word. Twenty-four have no colour: a hexagon in each window. Every other word colours three windows, with three places in each. "
     "Three times three times three: twenty-seven.", 0.5),
    ("And if one colour is spoiled, nobody has to say which: the other three give it away.", 0.5),
    ("Why this code? Warm the crystal. Cold, only the colourless places count. Hot, all three kinds weigh nearly the same. "
     "The flip that swaps cold and hot stirs the colours together.", 0.3),
    ("Leave colour out, and the flip gives a lopsided answer. Let colours in by the nine words, and it changes nothing.", 0.4),
    ("The flip trades every grid for its mirror grid, and E eight is its own. The code is what the flip can't see.", 0.3),
    ("Two hundred and forty points, on eight rings of thirty. Turn it by one step, and nothing seems to have happened.", 0.3),
]
CORNER = J.CUBE                                                 # corner x of the cube has the bits of x as coordinates
NONE, ONE, TWO = '#c9d0de', GOLD, BLUE                          # the three colours: none, one, two
COL = (NONE, ONE, TWO)


def cue(B, i, frag):
    """The moment the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


# ------------------------------------------------------------------------------------------------------------------- the data

def patterns():
    """The markings of the cube's corners with an even number on every face, in the order they are named."""
    W = []
    for m in range(256):
        w = tuple(m >> x & 1 for x in range(8))
        if all(sum(w[x] for x in range(8) if (x >> k & 1) == b) % 2 == 0 for k in range(3) for b in (0, 1)):
            W.append(w)
    assert len(W) == 16

    def kind(w):
        S = [x for x in range(8) if w[x]]
        if len(S) in (0, 8):
            return len(S) // 8
        if any(len({x >> k & 1 for x in S}) == 1 for k in range(3)):
            return 2
        return 3 if any(bin(x ^ y).count('1') == 1 for x in S for y in S) else 4
    K = [[w for w in W if kind(w) == q] for q in range(5)]
    assert [len(k) for k in K] == [1, 1, 6, 6, 2]
    return K


COLOUR_ROOT = np.array([[[2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0]], [[0, 0, 0, 2, -2, 0, 0, 0], [0, 0, 0, 0, 2, -2, 0, 0]],
                        [[-1, -1, -1, -1, -1, -1, 1, 1], [0, 0, 0, 0, 0, 0, -2, -2]], [[-1, -1, -1, 1, 1, 1, 1, -1], [0, 0, 0, 0, 0, 0, -2, 2]]])      # Tetracode.lean colourRoot


def word3(a, b):
    return a % 3, b % 3, (a + b) % 3, (a + 2 * b) % 3


def share(c, y, N=26):
    """The sum of exp(-pi y |v|^2) over the places of the colour c, |v|^2 = 2/3 (m^2 + mn + n^2)."""
    m, n = np.meshgrid(np.arange(-N, N + 1), np.arange(-N, N + 1))
    k = (m - n) % 3 == c
    return np.exp(-2 * math.pi / 3 * np.asarray(y, float)[..., None] * (m * m + m * n + n * n)[k]).sum(-1)


def prepare(work):
    p = data_path(work, 'p5_codes.npz')
    if os.path.exists(p):
        return
    V, P = J.e8_roots()
    G = (V @ V.T).round().astype(int)
    r = np.hypot(*P.T)
    assert all((abs(r - x) < 1e-6).sum() == 30 for x in np.unique(r.round(7)))                      # eight rings of thirty
    c, s = math.cos(math.pi / 15), math.sin(math.pi / 15)
    T = P @ np.array([[c, s], [-s, c]])
    assert np.abs(T[:, None] - P[None]).sum(-1).min(1).max() < 1e-6                                 # one step takes them to themselves
    # by twos: eight arrows at right angles, and which corner of the cube each one stands for
    fr = [0]
    for j in range(240):
        if all(G[j, f] == 0 for f in fr):
            fr.append(j)
    assert len(fr) == 8
    X = G[:, fr]
    K = patterns()
    W = {w for k in K for w in k}
    base = {tuple(w) for w in X % 2}
    q = next(q for q in itertools.permutations(range(8)) if q[0] == 0 and all(tuple(w[i] for i in q) in W for w in base))
    X, fr = X[:, list(q)], [fr[i] for i in q]
    assert ((X ** 2).sum(1) == 4).all()
    heap = {}
    for i, w in enumerate(X % 2):
        heap.setdefault(tuple(int(x) for x in w), []).append(i)
    assert len(heap) == 15 and all(len(h) == 16 for h in heap.values()) and set(heap) == W - {(1,) * 8}
    # by threes: the pairings with the four hexagonal crystals
    d = np.einsum('nk,iak->nia', (2 * V).round().astype(int), COLOUR_ROOT)
    assert (d % 4 == 0).all()
    d = d // 4
    w = (d[:, :, 0] - d[:, :, 1]) % 3
    words = {word3(a, b) for a in range(3) for b in range(3)}
    assert len(words) == 9 and {tuple(x) for x in w} == words
    for i, j in itertools.combinations(range(4), 2):                                                # any two letters decide the word
        assert len({(x[i], x[j]) for x in words}) == 9
    for v in itertools.product(range(3), repeat=4):                                                 # every four letters: one word within one fault
        assert sum(sum(a != b for a, b in zip(v, x)) <= 1 for x in words) == 1
    n = {x: int((w == np.array(x)).all(1).sum()) for x in words}
    assert n[0, 0, 0, 0] == 24 and all(n[x] == 27 for x in words if any(x))
    # mirror grids: the places that meet every arrow of a grid in a whole number
    simple = [r for r in range(240)]
    f_ = V @ np.array([1.0, 2.13, 4.71, 9.37, 19.1, 41.3, 83.7, 170.9])
    pos = [i for i in simple if f_[i] > 0]
    sums = {tuple(np.round(V[a] + V[b], 3)) for a in pos for b in pos}
    S = np.array([V[i] for i in pos if tuple(np.round(V[i], 3)) not in sums])
    M = S @ S.T
    assert len(S) == 8 and abs(np.linalg.det(M) - 1) < 1e-9                                         # E8: its mirror grid has the same room
    assert np.abs(np.linalg.inv(M) - np.linalg.inv(M).round()).max() < 1e-9                         # and every place of it is one of E8's own
    assert np.abs(place((1, 0)) @ E1 - 1) < 1e-12 and np.abs(place((1, 0)) @ E2) < 1e-12              # the crystal's mirror grid is all the places,
    assert abs(np.linalg.det(np.array([E1, E2])) / np.linalg.det(DUAL) - 3) < 1e-9                  # three for each colourless one
    assert np.abs((P * [-1, 1])[:, None] - P[None]).sum(-1).min(1).max() < 1e-6                      # the shadow of E8 folds onto itself across the page's mirror
    y = np.exp(np.linspace(-math.log(2.4), math.log(2.4), 241))
    s0, s1 = share(0, y), share(1, y)
    f0, f = y ** 2 * s0 ** 4, y ** 2 * (s0 ** 4 + 8 * s0 * s1 ** 3)                                   # fourSum_eq
    assert np.abs(f / f[::-1] - 1).max() < 1e-9 and np.abs(f0 / f0[::-1] - 1).max() > 0.5
    assert abs(share(1, np.array(1.0)) / share(0, np.array(1.0)) - (3 ** 0.5 - 1) / 2) < 1e-9         # balanced_share
    np.savez(p, X=X, fr=fr, d=d, w=w, y=y, s0=s0, s1=s1, f0=f0, f=f)


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p5_codes.npz')))


@lru_cache(maxsize=1)
def KINDS():
    return patterns()


@lru_cache(maxsize=1)
def places16():
    """The sixteen patterns on the page: nothing, six faces, everything; pyramid, six slices, pyramid."""
    K = KINDS()
    return K[0] + K[2] + K[1] + [K[4][0]] + K[3] + [K[4][1]]


def cell16(q):
    return 1.5 + 13.0 / 7 * (q % 8), q // 8


# ---------------------------------------------------------------------------------------------------------------- the drawing

def label(ax, x, y, s, a, color=WHITE, size=26, ha='center', zorder=9):
    if a > 0:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va='center', zorder=zorder)


YAW, PITCH = 0.26, 0.56                                         # from here none of the slices is seen edge-on


def mini(ax, cx, cy, sc, w, a, yaw=YAW, ms=7.0, paint=1.0, pitch=PITCH, zorder=3):
    """A small cube with the pattern w: its corners filled, and the flat or solid figure they make."""
    q = Scene3(rot3(yaw, pitch), cx, cy, sc).project(CORNER)
    if a <= 0:
        return q
    S = [x for x in range(8) if w[x]]
    if len(S) == 4 and paint > 0:
        flat = abs(np.linalg.det(np.array([CORNER[S[i]] - CORNER[S[0]] for i in (1, 2, 3)]))) < 1e-9
        if flat:
            c = CORNER[S].mean(0)
            u = CORNER[S[0]] - c
            v = next(CORNER[x] - c for x in S[1:] if abs((CORNER[x] - c) @ u + u @ u) > 1e-9)
            v = v - (v @ u) / (u @ u) * u
            o = sorted(S, key=lambda x: math.atan2((CORNER[x] - c) @ v / np.linalg.norm(v), (CORNER[x] - c) @ u / np.linalg.norm(u)))
            ax.add_patch(mp.Polygon(q[o, :2], closed=True, fc=GOLD, ec=GOLD, lw=1.4, alpha=0.42 * a * paint, zorder=zorder - 0.5))
        else:
            for f in itertools.combinations(S, 3):
                ax.add_patch(mp.Polygon(q[list(f), :2], closed=True, fc=GOLD, ec=GOLD, lw=1.4, alpha=0.17 * a * paint, zorder=zorder - 0.5))
    seg = [q[[i, i ^ (1 << k)], :2] for i in range(8) for k in range(3) if i < i ^ (1 << k)]
    ax.add_collection(LineCollection(seg, colors=WHITE, linewidths=1.5, alpha=0.55 * a, zorder=zorder))
    for i in np.argsort(q[:, 2]):
        on = w[i] and paint > 0
        ax.plot([q[i, 0]], [q[i, 1]], 'o', ms=ms, mfc=mix(BG, GOLD, paint) if on else BG, mec=mix(GREY, GOLD, paint) if on else GREY, mew=1.4, alpha=a, zorder=zorder + 1)
    return q


def rose_at(cx, cy, R, turn=0.0):
    _, P = J.e8_roots()
    c, s = math.cos(turn), math.sin(turn)
    return np.column_stack([cx + R * (P[:, 0] * c - P[:, 1] * s), cy + R * (P[:, 0] * s + P[:, 1] * c)])


def dots(ax, P, a, color=GOLD, s=34, zorder=4):
    if a > 0:
        ax.scatter(P[:, 0], P[:, 1], s=s, c=color, alpha=0.95 * a if not isinstance(a, np.ndarray) else a, lw=0, zorder=zorder)


# ------------------------------------------------------------------------------------------------- acts 0 and 1: the patterns

def act_patterns(fig, t, B):
    ts = cue(B, 0, 'Sixteen') + 0.55
    t1 = B.s(1) - 0.2
    if t < ts:
        J.cube(cam(fig))
        return
    if t > t1 + 1.0:
        return
    ax = cam(fig)
    K = KINDS()
    when = [cue(B, 0, w) - 0.1 for w in ('Nothing', 'everything', 'the six faces', 'six slanted', 'two pyramids')]
    go, back = at(t, ts, 0.9), at(t, t1, 0.9)
    for q, w in enumerate(places16()):
        x, r = cell16(q)
        k = next(i for i in range(5) if w in K[i])
        n = K[k].index(w)
        u = go * (1 - back)
        X, Y = lerp(8.0, x, u), lerp(J.CY, (5.95, 2.75)[r], u)
        p = at(t, when[k] + 0.13 * n, 0.35)
        pop = 1 + 0.18 * math.sin(math.pi * min(1, max(0, (t - when[k] - 0.13 * n) / 0.6)))
        if back > 0.9 and q:
            continue
        mini(ax, X, Y, lerp(1.55, 0.50 * pop, u), w, 1.0 if q == 0 else (1 - back) * min(1, 3 * go), yaw=lerp(0.62, YAW, u) + 0.06 * math.sin(0.8 * (t - ts)) * u, pitch=lerp(0.42, PITCH, u), paint=p,
             ms=lerp(15, 9, u))


def act_numbers(fig, t, B):
    """Whole numbers on the corners: one of the 240 after another, on the cube and in the rose."""
    t0, t2 = B.s(1) + 0.65, B.s(2) - 0.1
    if t < t0 or t > t2 + 0.9:
        return
    ax = cam(fig)
    tn, te, tr = cue(B, 1, 'hold any') - 0.2, cue(B, 1, 'you have E eight') - 0.2, cue(B, 1, 'two hundred') - 0.2
    out = at(t, t2, 0.8)
    X = D()['X']
    order = np.random.default_rng(3).permutation(240)
    step = 0.62 if t < tr else 0.21
    k = int(max(0, (min(t, tr) - tn) / 0.62)) + (int((t - tr) / 0.21) if t > tr else 0)
    x = X[order[k % 240]]
    a = at(t, tn, 0.4) * (1 - out)
    cx = lerp(8.0, 4.3, at(t, te - 0.5, 0.9))
    q = mini(ax, cx, J.CY, 1.55, tuple(x % 2) if a > 0 else (0,) * 8, 1 - out, yaw=0.62 + 0.10 * math.sin(0.7 * (t - t0)), pitch=0.42, ms=15, paint=a)
    for i in range(8):
        d = q[i, :2] - np.array([cx, J.CY])
        d = d / (np.linalg.norm(d) + 1e-9)
        if np.hypot(*(q[i, :2] - (cx, J.CY))) < 0.9:
            d = np.array([0.0, 1.0]) if q[i, 2] > 0 else np.array([0.0, -1.0])
        label(ax, *(q[i, :2] + 0.46 * d), str(int(x[i])).replace('-', '−'), a, color=GOLD if x[i] % 2 else WHITE, size=30)
    r = at(t, te, 1.2)
    if r > 0:
        P = rose_at(11.2, J.CY, 3.2 * lerp(1, 0.86, out))
        rr = np.hypot(*(P - (11.2, J.CY)).T) / 3.2
        dots(ax, P, 1.0, color=[(*rgb(GOLD), 0.95 * ease(3 * r - 2 * v) * (1 - out)) for v in rr])
        p = P[order[k % 240]]
        ax.plot([11.2, p[0]], [J.CY, p[1]], color=WHITE, lw=2.4, alpha=r * (1 - out), zorder=5)
        glowdot(ax, p[0], p[1], WHITE, r * (1 - out), ms=10, zorder=6)


# --------------------------------------------------------------------------------------------------- act 2: a bit at a time

@lru_cache(maxsize=1)
def stars():
    """The shortest arrows for three, two, one and no bits, each in its plane of symmetry, the longest at distance 1."""
    _, P = J.e8_roots()
    v = [np.eye(4)[i] * a + np.eye(4)[j] * b for i in range(4) for j in range(i) for a in (1, -1) for b in (1, -1)]
    v = np.array(v)
    assert len(v) == 24
    A = [np.array(r, float) for r in ((0, 1, -1, 0), (0, 0, 1, -1), (0, 0, 0, 1), (0.5, -0.5, -0.5, -0.5))]           # the simple roots of F4: its turn of order twelve
    C = np.eye(4)
    for r in A:
        C = C @ (np.eye(4) - 2 * np.outer(r, r) / (r @ r))
    w, U = np.linalg.eig(C)
    z = U[:, int(np.argmin(np.abs(np.angle(w) - math.pi / 6)))]
    e1 = np.real(z) / np.linalg.norm(np.real(z))
    e2 = np.imag(z) - (np.imag(z) @ e1) * e1
    Q = np.column_stack([v @ e1, v @ (e2 / np.linalg.norm(e2))])
    Q /= np.hypot(*Q.T).max()
    return P, Q, np.array([(1, 0), (0, 1), (-1, 0), (0, -1)], float), np.array([(1, 0), (-1, 0)], float)


ROOM = [2 ** -0.5, 0.5, 0.5, 1.0, 8.0]                          # the root of latDet for 0 to 4 bits


def act_down(fig, t, B):
    t0, t3 = B.s(2) - 0.1, B.s(3) - 0.1
    if t < t0 or t > t3 + 0.8:
        return
    ax = cam(fig)
    out = at(t, t3 + 0.0, 0.4)
    tt = [t0, cue(B, 2, 'twenty-four') - 0.35, cue(B, 2, 'to four, to') + 0.05, cue(B, 2, 'to two') - 0.05]
    tk, ton, tm = cue(B, 2, 'Keep one') - 0.1, cue(B, 2, 'only three') - 0.1, cue(B, 2, "That's what") - 0.1
    up = at(t, ton - 0.1, 0.9)                                   # back up to three bits
    u = [1 - (1 - up) * at(t, tt[3 - k], 0.7) for k in range(3)]             # how far each of the three directions is open
    cx, cy = 4.3, 5.35
    S = Scene3(rot3(0.62 * u[2] + 0.10 * math.sin(0.7 * t), 0.42 * u[2]), cx, cy, 1.35)
    q = S.project(CORNER * np.array(u))
    a = at(t, t0, 0.5) * (1 - out)
    for i in range(8):
        for k in range(3):
            j = i ^ (1 << k)
            if i < j and u[k] > 0.02:
                ax.plot(q[[i, j], 0], q[[i, j], 1], color=WHITE, lw=2.6, alpha=0.75 * a, zorder=3)
    for i in range(8):
        ax.plot([q[i, 0]], [q[i, 1]], 'o', ms=14, mfc=BG, mec=GOLD, mew=2.6, alpha=a, zorder=4)
    n = 3 if t < tt[1] or up > 0.5 else 2 if t < tt[2] else 1 if t < tt[3] else 0
    label(ax, cx, 8.15, ('no bits', 'one bit', 'two bits', 'three bits')[n], a, color=GREY, size=26)
    X, Y, R = 11.2, 5.35, 2.35
    Z = stars()
    for k in range(4):                                           # the arrows of each stage
        on = at(t, tt[k], 0.55) if k else 1.0
        off = at(t, tt[k + 1], 0.45) if k < 3 else 0.0
        v = on * (1 - off) * (1 - up) if k else max(1 - off, up)
        if v * a <= 0.01:
            continue
        r = R * lerp(0.55, 1.0, v)
        th = 0.05 * (t - t0) * (1 if k < 3 else 0)
        c, s = math.cos(th), math.sin(th)
        P = Z[k] @ np.array([[c, s], [-s, c]]) * r + (X, Y)
        if k:
            for p in P:
                arrow(ax, X, Y, p[0], p[1], v * a, color=GOLD, lw=2.4, head=16)
        dots(ax, P, v * a, s=26 if k == 0 else 60)
    label(ax, X, 8.15, ('2', '4', '24', '240')[n], a, color=GOLD, size=30)
    # the room for a point, one ruler for all
    g = at(t, tk, 0.6) * a
    if g > 0:
        xs, unit = (1.5, 4.05, 6.6, 9.15, 12.95), 0.62
        m = at(t, tm, 0.6)
        for k in range(5):
            v = g * (at(t, tk + 0.15 * k, 0.4) if k < 4 else at(t, ton + 0.7, 0.5))
            if v <= 0:
                continue
            r = unit * math.sqrt(ROOM[k])
            hit = at(t, ton + 0.3, 0.5) if k == 3 else 0
            c = mix(TEAL, GREEN, hit) if k != 4 else RED
            ax.add_patch(mp.Rectangle((xs[k], 1.55), r, r, fc=c, ec='none', alpha=(0.85 if k != 4 else 0.55) * v, zorder=3))
            ax.add_patch(mp.Rectangle((xs[k], 1.55), unit, unit, fc='none', ec=WHITE, lw=2.4, alpha=v, zorder=4))
            label(ax, xs[k] + unit / 2, 1.18, ('no bits', 'one', 'two', 'three', 'four')[k], v, color=GREEN if k == 3 and hit > 0.5 else GREY, size=22)
            if m > 0:                                            # the mirror grid's room: one over this one's
                x = xs[k] + max(unit, r) + 0.14
                w = unit / math.sqrt(ROOM[k])
                ax.plot([x, x], [1.43, 1.55 + max(unit, min(w, r) if k == 4 else w) + 0.12], color=YELLOW, lw=3, alpha=m * v, zorder=5)
                ax.add_patch(mp.Rectangle((x + 0.14, 1.55), w * m, w, fc=GREEN if k == 3 else GREY, ec='none', alpha=0.75 * m * v, zorder=4))
        label(ax, 0.75, 2.95, 'room for each point', g, color=TEAL, size=24, ha='left')
        label(ax, 4.45, 2.95, 'and in its mirror grid', g * m, color=YELLOW, size=24, ha='left')


# ------------------------------------------------------------------------------------------------ act 3: remainders by two

@lru_cache(maxsize=1)
def heaps():
    """Where each of the 240 goes: its pattern's cell, and its place there (a tesseract's sixteen corners; for `nothing`, eight arrows both ways)."""
    X = D()['X']
    W = places16()
    cell, off = np.zeros(240, int), np.zeros((240, 2))
    for i, x in enumerate(X):
        w = tuple(int(v) for v in x % 2)
        cell[i] = W.index(w)
        S = [c for c in range(8) if w[c]]
        if S:
            z = sum(x[c] * np.exp(1j * math.pi * k / 4) for k, c in enumerate(S)) * np.exp(-3j * math.pi / 8) / 2.6131
        else:
            c = int(np.nonzero(x)[0][0])
            z = np.sign(x[c]) * np.exp(1j * math.pi * c / 8)
        off[i] = z.real, z.imag
    E = [(i, j) for i in range(240) for j in range(i) if cell[i] == cell[j] and cell[i] != 0 and (X[i] != X[j]).sum() == 1]
    assert len(E) == 14 * 32
    return cell, off, np.array(E)


def act_twos(fig, t, B):
    t0, t4 = B.s(3) - 0.1, B.s(4) - 0.2
    if t < t0 or t > t4 + 0.9:
        return
    ax = cam(fig)
    cell, off, E = heaps()
    fr = D()['fr']
    tr, tk, tf, tp, tc = (cue(B, 3, w) - 0.1 for w in ('Use eight', 'keep only', 'The two hundred', 'each heap carries', 'The code comes'))
    back = at(t, t4 - 0.1, 0.9)
    mv = at(t, t0, 1.5)                                          # the rose of the last picture comes to the middle
    P0 = rose_at(lerp(11.2, 8.0, mv), lerp(5.35, J.CY, mv), lerp(2.35, 3.35, mv))
    al = at(t, t0, 0.3)
    axes = at(t, tr, 0.3) * (1 - at(t, tf - 0.2, 0.5))
    for k, i in enumerate(fr):                                   # eight arrows at right angles
        g = at(t, tr + 0.24 * k, 0.45) * axes
        if g > 0:
            p, m = P0[i], 2 * np.array([8.0, J.CY]) - P0[i]
            ax.plot([m[0], p[0]], [m[1], p[1]], color=WHITE, lw=1.6, alpha=0.45 * g, zorder=3)
            arrow(ax, 8.0, J.CY, p[0], p[1], g, color=WHITE, lw=3, head=18, zorder=5)
    label(ax, 3.0, 1.35, 'at right angles\nin eight dimensions', axes * at(t, tr + 0.5), color=GREY, size=22)
    u = np.array([ease((t - tf - 0.11 * c) / 0.9) for c in cell]) * (1 - back)
    T = np.array([(cell16(c)[0], (5.05, 1.55)[cell16(c)[1]]) for c in cell]) + 0.72 * off
    P = P0 + (T - P0) * u[:, None]
    odd = (D()['X'] % 2).sum(1) > 0
    kk = at(t, tk, 0.5) * (1 - at(t, tf, 0.6))
    if t < tf and kk > 0:                                        # one point after another: which readings are odd
        i = np.random.default_rng(8).permutation(240)[int((t - tk) / 0.42)]
        x = D()['X'][i]
        glowdot(ax, P0[i][0], P0[i][1], WHITE, kk, ms=11, zorder=7)
        ax.plot([8.0, P0[i][0]], [J.CY, P0[i][1]], color=WHITE, lw=2.2, alpha=0.6 * kk, zorder=5)
        for c in range(8):
            ax.add_patch(mp.FancyBboxPatch((13.0, 6.95 - 0.70 * c), 1.0, 0.54, boxstyle='round,pad=0,rounding_size=0.10', fc=GOLD if x[c] % 2 else '#1b2030',
                                           ec=GOLD if x[c] % 2 else GREY, lw=1.6, alpha=kk, zorder=6))
            label(ax, 13.5, 7.21 - 0.70 * c, str(int(x[c])).replace('-', '−'), kk, color=BG if x[c] % 2 else GREY, size=24)
        label(ax, 13.5, 1.45, 'odd', kk, color=GOLD, size=24)
    if u.max() > 0.98:
        seg = np.stack([P[E[:, 0]], P[E[:, 1]]], 1)
        w = np.minimum(u[E[:, 0]], u[E[:, 1]])
        ax.add_collection(LineCollection(seg, colors=[(*rgb(TEAL), 0.55 * al * max(0.0, 8 * v - 7)) for v in w], linewidths=0.9, zorder=3))
    dots(ax, P, al, s=np.where(u > 0.5, 26, 34))
    r_ = np.hypot(*(P0 - (8.0, J.CY)).T) / 3.35                 # a light runs over the rings while it is being taken as it is
    w_ = np.exp(-((r_ - 1.25 * (t - t0 - 1.3) / 1.6) / 0.09) ** 2) * (1 if t0 + 1.0 < t < tr + 0.4 else 0)
    if w_.max() > 0.02:
        ax.scatter(P0[:, 0], P0[:, 1], s=34 + 60 * w_, c=[(1, 1, 1, 0.85 * v) for v in w_], lw=0, zorder=5)
    for q, w in enumerate(places16()):                           # the pattern of each heap
        x, r = cell16(q)
        g = at(t, max(tf + 0.11 * q + 0.8, tp - 0.5 + 0.05 * q), 0.4) * (1 - back)
        pop = 1 + 0.15 * math.sin(math.pi * min(1, max(0, (t - tc - 0.05 * q) / 0.7)))
        mini(ax, x, (7.10, 3.47)[r], 0.40 * pop, w, g * (0.35 if q == 7 else 1), yaw=YAW + 0.06 * math.sin(0.8 * t), ms=7)
    label(ax, cell16(7)[0], 5.05, 'longer\narrows only', at(t, tp + 0.6) * (1 - back), color=GREY, size=22)


# ---------------------------------------------------------------------------------------------- acts 4 to 7: remainders by three

E1, E2 = np.array([math.sqrt(2), 0.0]), np.array([-math.sqrt(0.5), math.sqrt(1.5)])       # the simple roots of A2 in the plane
DUAL = np.linalg.inv(np.array([E1, E2])).T                      # the place with the pairings (p, q) is p DUAL[0] + q DUAL[1]
WX, WY, WR = (2.45, 6.15, 9.85, 13.55), 5.15, 1.62


def place(d):
    return np.asarray(d, float) @ DUAL


@lru_cache(maxsize=1)
def crystal(R=2.02):
    """The places of a window and their colours."""
    r = [(p, q) for p in range(-5, 6) for q in range(-5, 6) if np.hypot(*place((p, q))) < R]
    return place(np.array(r)), np.array([(p - q) % 3 for p, q in r])


def chip(ax, x, y, w, a, r=0.16, gap=2.35, ring=None, zorder=6):
    """A word: four discs."""
    if a <= 0:
        return
    for i in range(4):
        X = x + (i - 1.5) * gap * r
        ax.add_patch(mp.Circle((X, y), r, fc=COL[w[i]] if w[i] else BG, ec=COL[w[i]] if w[i] else GREY, lw=1.8, alpha=a, zorder=zorder))
        if ring is not None and ring[i]:
            ax.add_patch(mp.Circle((X, y), 1.32 * r, fc='none', ec=ring[i], lw=3.4, alpha=a, zorder=zorder))


@lru_cache(maxsize=1)
def tour():
    """An order of points of E eight that meets all nine words early."""
    w = D()['w']
    g = np.random.default_rng(12)
    first = [word3(a, b) for a, b in ((1, 0), (0, 1), (2, 2), (0, 0), (1, 1), (2, 0), (0, 2), (1, 2), (2, 1))]
    r = [int(g.choice(np.nonzero((w == np.array(x)).all(1))[0])) for x in first]
    return r + [int(x) for x in g.permutation(240)]


WORDS9 = [word3(a, b) for b in (1, 0, 2) for a in (2, 0, 1)]     # the middle one has no colour; opposite cells are opposite words


def act_windows(fig, t, B):
    t0, t6 = B.s(4) + 0.55, B.s(6) - 0.15
    if t < t0 or t > t6 + 0.85:
        return
    ax = cam(fig)
    tl, tc, tr = cue(B, 4, 'through four') - 0.4, cue(B, 4, 'three kinds') - 0.1, cue(B, 4, 'and another') - 0.2
    tn, tp, tf, t9 = cue(B, 4, 'A colour here') - 0.1, B.s(5) + 0.05, cue(B, 5, "aren't free") - 0.3, cue(B, 5, 'That leaves') - 0.1
    any2 = cue(B, 5, 'any two') - 0.1
    out = at(t, t6, 0.75)
    u = at(t, tl, 1.1) * (1 - out)
    d = D()['d']
    P0 = rose_at(8.0, J.CY, 3.35)
    C, c = crystal()
    k = WR / 2.05
    col = at(t, tc, 0.7) * u
    k_ = 0
    if t > tp:                                                   # which point is shown
        step = 0.80 if t < tf else 0.62
        k_ = int((t - tp) / 0.80) if t < tf else int((tf - tp) / 0.80) + 1 + int((t - tf) / 0.62)
        i = tour()[k_ % len(tour())]
    for m in range(4):
        x = WX[m]
        W_ = np.array([x, WY]) + k * place(d[:, m])
        P = P0 + (W_ - P0) * u
        g = at(t, tl + 0.5, 0.6) * (1 - out)
        w_ = at(t, tr + 0.18 * m, 1.6) * (1 - out)               # the four frames drift out of the rose
        ax.add_patch(mp.Circle((lerp(8.0, x, w_), lerp(J.CY, WY, w_)), lerp(3.6, WR + 0.12, w_), fc=mix(BG, '#121825', g), ec=mix(DIM, GREY, 0.5), lw=2.2, alpha=min(1, 2 * w_), zorder=1))
        Q = np.array([x, WY]) + k * C
        a = g * (0.32 + 0.60 * col)
        on_ = [cue(B, 4, w_) - 0.1 for w_ in ('no colour', 'gold', 'blue')]          # each kind as it is named, then round again
        big_ = [math.sin(math.pi * min(1, max(0, (t - v) / 0.7))) + (math.sin(math.pi * min(1, max(0, ((t - on_[2] - 1.0) / 0.85) % 3 - q))) if on_[2] + 1.0 < t < tp else 0.0)
                for q, v in enumerate(on_)]
        big_ = np.array([big_[q] for q in c])
        ax.scatter(Q[:, 0], Q[:, 1], s=(100 if t < tp else 85) * (1 + 1.5 * big_), c=[(*rgb(mix(GREY, COL[q], col)), a * (0.8 if q == 0 else 1)) for q in c], lw=0, zorder=2)
        dots(ax, P, (1 - at(t, tl + 0.9, 0.7) * (1 - out)), s=30, zorder=4)
        if t > tp and out < 1:
            p = np.array([x, WY]) + k * place(d[i, m])
            q = np.array([x, WY]) + k * place(d[tour()[(k_ - 1) % len(tour())], m]) if k_ else p
            v = ease(((t - tp) % 0.80 if t < tf else (t - tf) % 0.62) / 0.22)
            p = q + (p - q) * v
            w = int(D()['w'][i, m])
            glowdot(ax, p[0], p[1], WHITE, 1 - out, ms=14, zorder=6)
            ax.add_patch(mp.Circle(tuple(p), 0.24, fc='none', ec=COL[w], lw=3.5, alpha=1 - out, zorder=7))
            decided = m >= 2 and any2 < t < t9
            ax.add_patch(mp.Circle((x, 2.85), 0.30, fc=COL[w] if w else BG, ec=COL[w] if w else GREY, lw=2.6, alpha=(1 - out) * (at(t, tp + 0.3) if not decided else v), zorder=5))
            if any2 < t < t9 + 0.3 and m < 2:
                ax.add_patch(mp.Circle((x, 2.85), 0.42, fc='none', ec=YELLOW, lw=3, alpha=at(t, any2, 0.3) * (1 - at(t, t9, 0.3)), zorder=5))
    if t > any2 - 0.1:                                           # two decide the others
        g = at(t, any2 + 0.2, 0.5) * (1 - at(t, t9, 0.4)) * (1 - out)
        for m in (0, 1):
            ax.plot([WX[m]] * 2, [2.40, 2.14], color=YELLOW, lw=3, alpha=g, zorder=5)
        ax.plot([WX[0], lerp(WX[0], WX[3], at(t, any2 + 0.2, 0.7))], [2.14, 2.14], color=YELLOW, lw=3, alpha=g, solid_capstyle='round', zorder=5)
        for m in (2, 3):
            arrow(ax, WX[m], 2.14, WX[m], 2.52, g * at(t, any2 + 0.6, 0.3), color=YELLOW, lw=3, head=18)
    label(ax, 8.0, 1.75, 'colour = remainder by three', at(t, tn, 0.5) * (1 - at(t, tp, 0.4)), color=GREY, size=26)
    if t > tp:                                                   # the words met so far
        seen = [tuple(D()['w'][j]) for j in tour()[:k_ + 1]]
        for q, w in enumerate(WORDS9):
            if w in seen or t > t9:
                h = seen[-1] == w
                chip(ax, 1.55 + 1.61 * q, 1.55, w, (1 - out) * (1.0 if h or t > t9 else 0.75), r=0.15)
                if h:
                    ax.add_patch(mp.FancyBboxPatch((1.55 + 1.61 * q - 0.75, 1.27), 1.5, 0.56, boxstyle='round,pad=0,rounding_size=0.2', fc='none', ec=WHITE, lw=2, alpha=1 - out, zorder=5))


def cell9(q):
    return (2.75, 8.0, 13.25)[q % 3], (7.0, 4.42, 1.84)[q // 3]


@lru_cache(maxsize=1)
def sorted9():
    """Where each of the 240 goes among the nine words: a hexagon for each window, or a place in a block of three by three by three."""
    d, w = D()['d'], D()['w']
    st = {1: [(1, 0), (-1, 1), (0, -1)], 2: [(-1, 0), (1, -1), (0, 1)]}                          # TetracodeRoots.lean states
    cell, off = np.zeros(240, int), np.zeros((240, 3))
    for i in range(240):
        cell[i] = WORDS9.index(tuple(int(x) for x in w[i]))
        on = [m for m in range(4) if tuple(d[i, m]) != (0, 0)]
        if cell[i] == 4:
            assert len(on) == 1
            p = place(d[i, on[0]]) / math.sqrt(2)
            off[i] = 0.46 * p[0] + (on[0] - 1.5) * 1.22, 0.46 * p[1], 0
        else:
            assert len(on) == 3
            off[i] = [st[int(w[i, m])].index(tuple(d[i, m])) - 1 for m in on]
    for q in range(9):
        assert len({tuple(np.round(x, 5)) for x in off[cell == q]}) == (24 if q == 4 else 27)
    return cell, off


@lru_cache(maxsize=1)
def LINKS():
    """The lines of the blocks (one step in one window) and of the hexagons."""
    cell, off = sorted9()
    r = []
    for i in range(240):
        for j in range(i):
            if cell[i] == cell[j]:
                v = np.abs(off[i] - off[j])
                if (cell[i] != 4 and abs(v.sum() - 1) < 1e-6) or (cell[i] == 4 and np.hypot(*v[:2]) < 0.47 and round(off[i, 0] / 1.22 + 1.5) == round(off[j, 0] / 1.22 + 1.5)):
                    r.append((i, j))
    assert len(r) == 8 * 54 + 24
    return r


def act_sort(fig, t, B):
    t0, t8 = B.s(6) + 0.45, B.s(8) - 0.1
    if t < t0 or t > t8 + 0.7:
        return
    ax = cam(fig)
    cell, off = sorted9()
    ts, tz, to, t3, t27 = (cue(B, 6, w) - 0.1 for w in ('Sort the', 'Twenty-four', 'Every other', 'with three places', 'Three times'))
    t7, tsp, tot = B.s(7) - 0.2, cue(B, 7, 'is spoiled') - 0.2, cue(B, 7, 'the other three') - 0.1
    P0 = rose_at(8.0, J.CY, 3.35)
    d0 = [max(ts + 0.5, tz - 0.3) if q == 4 else to - 0.2 + 0.12 * (q if q < 4 else q - 1) for q in range(9)]
    u = np.array([ease((t - d0[c]) / 0.9) for c in cell])
    yaw = 0.55 + 0.30 * math.sin(0.5 * (t - to))
    R = rot3(yaw, 0.42)
    T = np.zeros((240, 2))
    z = np.zeros(240)
    beat_ = max(0.0, (t - t27) / 0.62)
    for i in range(240):
        x, y = cell9(cell[i])
        if cell[i] == 4:
            T[i] = x + off[i, 0], y - 0.22 + off[i, 1]
        else:
            q = R @ (0.56 * off[i])
            T[i], z[i] = (x + 0.75 + q[0], y - 0.05 + q[1]), q[2]
    P = P0 + (T - P0) * u[:, None]
    away = at(t, t7, 0.7) * np.where((cell >= 3) & (cell <= 5), 1.0 / 0.88, 1.0)          # nothing stays behind the four big discs
    out = at(t, t8, 0.6)
    a = 0.95 * (1 - 0.88 * away) * (1 - out) * np.ones(240)
    if t27 - 0.05 < t < t7:                                      # along, across, deep
        f = np.array([sum(1 for m in range(3) if off[i, m] == -1) >= 3 - min(3, int(beat_) + 1) + 0 if cell[i] != 4 else False for i in range(240)])
        lit = np.array([cell[i] != 4 and (off[i, 1] == -1 or beat_ >= 1) and (off[i, 2] == -1 or beat_ >= 2) for i in range(240)])
        col = [(*rgb('#fff3c4' if lit[i] and (beat_ < 3 or True) else GOLD), a[i]) for i in range(240)]
    else:
        col = [(*rgb(GOLD), v) for v in a]
    wait = 0.80 * at(t, d0[4] - 0.1, 0.5)
    col = [(*c_[:3], c_[3] * (1 - wait * (1 - u[i])) if cell[i] != 4 else c_[3]) for i, c_ in enumerate(col)]
    seg, sc_ = [], []
    for i, j in LINKS():
        v = max(0.0, 6 * min(u[i], u[j]) - 5) * a[i]
        if v > 0.01:
            seg.append(P[[i, j]]); sc_.append((*rgb(TEAL), 0.6 * v))
    if seg:
        ax.add_collection(LineCollection(np.array(seg), colors=sc_, linewidths=1.5, zorder=3))
    hx = cue(B, 6, 'a hexagon') - 0.1
    big_ = np.array([math.sin(math.pi * min(1, max(0, (t - hx - 0.34 * round(off[i, 0] / 1.22 + 1.5)) / 0.7))) if cell[i] == 4 else 0.0 for i in range(240)])
    o = np.argsort(z)
    ax.scatter(P[o, 0], P[o, 1], s=(np.where(u > 0.5, 42 + 16 * z, 34) * (1 + 1.6 * big_))[o], c=[col[i] for i in o], lw=0, zorder=4)
    for q, w in enumerate(WORDS9):
        x, y = cell9(q)
        g = at(t, d0[q] + 0.6, 0.4) * (1 - (1.0 if q in (3, 4, 5) else 0.9) * at(t, t7, 0.6)) * (1 - out)
        if q == 4:
            chip(ax, x, y + 0.72, w, g, r=0.17)
            label(ax, x + 1.75, y + 0.72, '24', g, color=WHITE, size=28)
        else:
            chip(ax, x - 1.20, y + 0.10, w, g, r=0.17)
            label(ax, x - 1.20, y - 0.45, '27', g * at(t, t27 + 0.9, 0.5) * (1 - at(t, t7, 0.4)), color=WHITE, size=28)
    # one spoiled colour
    g = at(t, t7, 0.6) * (1 - out)
    if g > 0:
        w = [1, 1, 2, 0]
        assert tuple(w) in WORDS9
        bad = at(t, tsp, 0.3) * (1 - at(t, tot + 1.0, 0.3))
        sh = 0.10 * math.sin(40 * (t - tsp)) * (1 - at(t, tsp, 0.6)) if t > tsp else 0
        for m in range(4):
            c = COL[w[m]]
            X = 8.0 + (m - 1.5) * 2.5
            if m == 2:
                c = mix(c, COL[1], bad)
                X += sh
            blank = w[m] == 0
            ax.add_patch(mp.Circle((X, J.CY), 0.72, fc=BG if blank else c, ec=GREY if blank else c, lw=3, alpha=g, zorder=8))
            if m == 2 and bad > 0:
                ax.add_patch(mp.Circle((X, J.CY), 0.92, fc='none', ec=RED, lw=5, alpha=g * bad, zorder=8))
            if m != 2:
                v = at(t, tot, 0.6) * (1 - at(t, tot + 1.6, 0.5)) * g
                q = np.linspace(0, 1, 40)
                X2 = 8.0 + 0.5 * 2.5
                h = 1.5 if m != 3 else 1.1
                xs, ys = X + (X2 - X) * q, J.CY + 0.95 + h * 4 * q * (1 - q)
                xs, ys = partial(xs, ys, v if t < tot + 1.6 else 1.0)
                if v > 0:
                    glow(ax, xs, ys, YELLOW, v, lw=3.4, r=2, zorder=7)


# ------------------------------------------------------------------------------------------------ acts 8 and 9: cold and hot

AX0, AX1, AY = 8.6, 15.0, 2.45
LY = math.log(2.4)


def to_mirror(B):
    """When the curves give way to the grids."""
    return B.s(10) - 0.7


def act_heat(fig, t, B):
    t0, t10 = B.s(8) - 0.1, to_mirror(B)
    if t < t0 or t > t10 + 0.6:
        return
    ax = cam(fig)
    al = at(t, t0 + 0.1, 0.7) * (1 - at(t, t10 - 0.1, 0.6))
    tw, tc, th, tf, ts = (cue(B, 8, w) - 0.1 for w in ('Warm the', 'Cold,', 'Hot,', 'The flip that', 'stirs the'))
    tl, tn, tg = (cue(B, 9, w) - 0.1 for w in ('Leave colour', 'Let colours in', 'and it changes'))
    K = [(t0, -0.35), (tw, -0.1), (tc + 0.7, 1.0), (th - 0.4, 0.90), (th + 1.1, -1.0), (tf, -0.92)]
    v, q = 0.8, tf + 0.9
    while q < B.s(9) - 0.6:                                      # flipped again and again
        K += [(q, v), (q + 0.45, v)]
        v, q = -v, q + 1.35
    K += [(B.s(9), 0.8)]
    x = keyed(t, K) if t < B.s(9) else 0.8 * math.cos(0.8 * (t - B.s(9)))        # -1 hot, +1 cold
    y = math.exp(x * LY)
    # the crystal, every place as large as its weight
    C, c = crystal(3.3)
    cx, cy, k = 4.15, 4.6, 0.98
    wt = np.exp(-math.pi * y * (C ** 2).sum(1))
    ax.add_patch(mp.Circle((cx, cy), 3.35, fc=mix('#121825', '#3a1c1a', 0.5 - 0.5 * x), ec=DIM, lw=2, alpha=al, zorder=1))
    ax.scatter(cx + k * C[:, 0], cy + k * C[:, 1], s=1500 * wt ** 0.8 + 9, c=[(*rgb(COL[q]), al * (0.9 if v > 0.004 else 0.45)) for q, v in zip(c, wt)], lw=0, zorder=2)
    # the axis: hot on the left, cold on the right, the mirror between
    X = lambda v: (AX0 + AX1) / 2 + (AX1 - AX0) / 2 * v
    ax.plot([AX0, AX1], [AY, AY], color=GREY, lw=2, alpha=al, zorder=2)
    label(ax, AX0, 1.95, 'hot', al, color=RED, size=26)
    label(ax, AX1, 1.95, 'cold', al, color=BLUE, size=26)
    m = at(t, tf, 0.5) * al
    glow(ax, [X(0)] * 2, [AY - 0.22, AY + 0.22 + 5.4 * at(t, B.s(9) - 0.2, 0.8)], YELLOW, m, lw=2.6, r=2, zorder=2)
    glowdot(ax, X(x), AY, WHITE, al, ms=13, zorder=6)
    ax.plot([X(-x)], [AY], 'o', ms=13, mfc=BG, mec=WHITE, mew=2, alpha=m, zorder=5)
    if m > 0:                                                    # the flip
        r = max(0.35, abs(X(x) - X(0)))
        q = np.linspace(0.30, math.pi - 0.30, 60)
        fx, fy = X(0) + r * np.cos(q), AY - 0.10 - 0.75 * np.sin(q)
        ax.plot(fx, fy, color=YELLOW, lw=3, alpha=m, zorder=5)
        for p_, q_ in ((3, 0), (-4, -1)):
            arrow(ax, fx[p_], fy[p_], fx[q_], fy[q_], m, color=YELLOW, lw=3, head=18)
        label(ax, X(0), 1.30, 'the flip', m * (1 - at(t, B.s(9), 0.5)), color=YELLOW, size=24)
    # the three shares
    b = al * (1 - at(t, B.s(9) - 0.3, 0.6))
    if b > 0:
        s0, s1 = float(share(0, np.array(y))), float(share(1, np.array(y)))
        for q, v in enumerate((s0, s1, s1)):
            h = 4.2 * v / s0
            xx = X(0) + (q - 1) * 1.75 - 0.5
            ax.add_patch(mp.Rectangle((xx, AY + 0.45), 1.0, h, fc=COL[q], ec='none', alpha=0.88 * b, zorder=4))
        label(ax, X(0) - 1.75, AY + 0.45 + 4.2 + 0.35, 'no colour', b * (1 - 0.0 * m), color=NONE, size=22, zorder=6)
        label(ax, X(0) + 0.88, AY + 0.45 + 4.2 + 0.35, 'the two colours', b * (1 - m), color=WHITE, size=22, zorder=6)
    # the totals and their mirror images
    if t > tl - 0.2:
        E = D()
        v = np.log(E['y']) / LY
        Y = lambda f: AY + 0.10 + 0.86 * f
        for key, c_, ta, tb, lab in (('f0', RED, tl, tn - 0.2, 'colourless only'), ('f', GOLD, tn, 1e9, 'the nine words')):
            a = al * at(t, ta, 0.3) * (1 - 0.72 * at(t, tb, 0.5))
            if a <= 0:
                continue
            f = E[key]
            px, py = partial(X(v[::-1]), Y(f[::-1]), at(t, ta, 1.0))
            glow(ax, px, py, c_, a, lw=4.4, r=2, zorder=5)
            sw = at(t, (ta + 1.2) if key == 'f0' else max(ta + 1.1, tg - 0.6), 1.0)          # a copy turned over through the mirror
            if sw > 0:
                ax.plot(X(v * (1 - 2 * sw)), Y(f), color=WHITE, lw=2.6, ls=(0, (4, 3)), alpha=a, zorder=6)
        for word, c_, g in (('colourless only', RED, al * at(t, tl + 0.5) * (1 - at(t, tn - 0.2, 0.4))), ('by the nine words', GOLD, al * at(t, tn + 0.5))):
            if g <= 0:
                continue
            ax.text(X(0), 6.2, word, fontsize=26, color=c_, alpha=g, ha='center', va='center', zorder=8, bbox=dict(fc=BG, ec='none', pad=5, alpha=g))
        label(ax, X(0), 8.35, 'four crystals, all weights added up, scale taken out', al * at(t, tl + 0.2), color=GREY, size=22)


# ------------------------------------------------------------------------------------------- act 10: the mirror grid

def act_mirror(fig, t, B):
    """A grid and its mirror grid: each arrow of the one rules lines at right angles to itself, one over its length apart, and the crossings are the other. Then fold
    the page: the colourless places do not match theirs, E eight does."""
    t0, t10 = to_mirror(B), B.s(11) - 0.1
    if t < t0 or t > t10 + 0.9:
        return
    ax = cam(fig)
    te, tc = cue(B, 10, 'and E eight') - 0.15, cue(B, 10, 'The code is') - 0.05
    al = at(t, t0 + 0.1, 0.5)
    L_, R_, cy, k, rad = 4.1, 11.9, 4.55, 0.98, 3.05
    swap = at(t, te, 0.6)                                        # the crystal gives way to E eight
    join = at(t, tc, 1.1)
    g = al * (1 - swap)
    glow(ax, [8, 8], [0.95, 8.15], YELLOW, al * (1 - join), lw=3, r=2, zorder=2)
    if g > 0.01:
        for x in (L_, R_):
            ax.add_patch(mp.Circle((x, cy), rad + 0.12, fc='#121825', ec=DIM, lw=2, alpha=g, zorder=1))
        C, c = crystal(3.0)
        w = c == 0
        A = np.array([L_, cy]) + k * C[w]
        ax.scatter(A[:, 0], A[:, 1], s=210, c=NONE, alpha=g, lw=0, zorder=4)
        for m, (e, col) in enumerate(((E1, TEAL), (E1 + E2, PURPLE))):               # two arrows of the grid, and the lines they rule
            u = at(t, t0 + 0.45 + 0.35 * m, 0.4)
            arrow(ax, L_, cy, L_ + k * e[0] * u, cy + k * e[1] * u, g * min(1, 3 * u), color=col, lw=4.5, head=24, zorder=6)
            v = at(t, t0 + 0.75 + 0.35 * m, 0.7)
            n_, l = e / (e @ e), np.array([-e[1], e[0]]) / np.linalg.norm(e)
            for j in range(-5, 6):
                h = 3.0 ** 2 - j * j / (e @ e)
                if h <= 0 or v <= 0:
                    continue
                h = math.sqrt(h) * v
                p, q = j * n_ - h * l, j * n_ + h * l
                ax.plot([R_ + k * p[0], R_ + k * q[0]], [cy + k * p[1], cy + k * q[1]], color=col, lw=2.0, alpha=0.75 * g, zorder=3)
        v = at(t, t0 + 1.55, 0.5)
        fold = at(t, te - 1.35, 0.9)
        Q = k * C
        ax.scatter(R_ + Q[:, 0], cy + Q[:, 1], s=150 * v, c=[(*rgb(COL[q]), g * v) for q in c], lw=0, zorder=5)
        if fold > 0:                                             # the page folded over: a copy of the right lands on the left
            ax.scatter(lerp(R_, L_, fold) + Q[:, 0] * (1 - 2 * fold), cy + Q[:, 1], s=130, c=[(*rgb(COL[q]), g) for q in c], lw=0, zorder=7)
        label(ax, L_, 1.05, 'the colourless grid', al * (1 - at(t, te - 0.3, 0.3)), color=GREY, size=24)
        label(ax, R_, 1.05, 'its mirror grid: three times as full', al * v * (1 - at(t, te - 0.3, 0.3)), color=GREY, size=24)
    if swap > 0:                                                 # E eight on both sides, and the page folded again
        r = lerp(2.95, 3.35, join)
        fold = at(t, te + 0.55, 0.9)
        xl = lerp(L_, 8.0, join)
        P = rose_at(0, 0, r)
        y = lerp(cy, J.CY, join)
        dots(ax, P + (xl, y), swap, s=lerp(26, 34, join))
        if join < 1:
            dots(ax, P + (R_, y), swap * (1 - join), s=26)
        if 0 < fold and join < 0.02:
            dots(ax, np.column_stack([lerp(R_, L_, fold) + P[:, 0] * (1 - 2 * fold), P[:, 1] + y]), swap * (1 - 0.6 * fold), color=WHITE, s=30, zorder=5)
        label(ax, L_, 1.05, 'E eight', at(t, te + 0.1, 0.4) * (1 - at(t, tc, 0.4)), color=GREY, size=24)
        label(ax, R_, 1.05, 'its mirror grid', at(t, te + 0.1, 0.4) * (1 - at(t, tc, 0.4)), color=GREY, size=24)


# ----------------------------------------------------------------------------------------------------------- act 11: the rose

def act_rose(fig, t, B):
    t0 = B.s(11) - 0.1
    if t < t0:
        return
    ax = cam(fig)
    tr, tt, tn = cue(B, 11, 'on eight rings') - 0.1, cue(B, 11, 'Turn it') + 0.15, B.e(11) - 0.75
    if t > tn + 0.65:
        J.rose(ax)
        return
    turn = math.pi / 15 * ease((t - tt) / 1.4)
    J.rose(ax, turn=turn if t < tt + 1.4 else 0.0, a=at(t, t0, 0.8))
    P = rose_at(J.CX, J.CY, 3.35, turn)
    r = np.hypot(*(P - (J.CX, J.CY)).T)
    q = np.linspace(0, 2 * math.pi, 160)
    for k, v in enumerate(np.unique(r.round(5))):
        g = math.sin(math.pi * min(1, max(0, (t - tr - 0.14 * k) / 1.3)))
        if g > 0.01:
            ax.plot(J.CX + v * np.cos(q), J.CY + v * np.sin(q), color=WHITE, lw=2.4, alpha=0.75 * g, zorder=5)
    g = at(t, tt - 0.7, 0.4) * (1 - at(t, tn, 0.6))              # one marked point on each ring, so that the step can be seen
    if g > 0:
        for v in np.unique(r.round(5)):
            i = np.nonzero(np.abs(r - v) < 1e-4)[0]
            P1 = rose_at(J.CX, J.CY, 3.35, 0.0)
            j = i[np.argmin(np.abs(np.arctan2(P1[i, 1] - J.CY, P1[i, 0] - J.CX) - 0.9))]
            glowdot(ax, P[j, 0], P[j, 1], WHITE, g, ms=10, r=2, zorder=7)


def draw(fig, t, B):
    act_patterns(fig, t, B)
    act_numbers(fig, t, B)
    act_down(fig, t, B)
    act_twos(fig, t, B)
    act_windows(fig, t, B)
    act_sort(fig, t, B)
    act_heat(fig, t, B)
    act_mirror(fig, t, B)
    act_rose(fig, t, B)
    ax = cam(fig, zorder=5)
    heading(ax, 'Codes inside E eight', at(t, 1.2, 0.6) * (1 - at(t, B.s(1) - 0.3, 0.6)))
