"""Glued from planes: why a black hole in eight dimensions keeps turning up beside E eight. Both are built by one move: add a plane. Start with one plane of E
eight, which has two rays of light at a prime, and one plane of the hole, which holds time and a line of space. Add a plane to E eight and every count of steps
is multiplied by the prime, with a new first and a new last on the new plane's two rays; add a plane to the hole and it can turn in it. After four, fold the
row of eight counts in the middle (Turok's swap): each plane's two rays are the two horizons of one hole, three of them zooms, and the plane we began with is
the cold one that stands still. In the black hole the plane we began with is the one with time in it, and it does not turn. Three and three.

Claims:
- in eight dimensions seven directions are space: one line and three planes -> Nov17/YmGapNewer/PlaquetteCell.lean:114 spatial_split
- a diagram for six arrows with three numbers each (the columns of a point of Gr(3, 6)) is a square with a diagonal; two of them and a seam of three links are a diagram for eight
  -> Dec26/GrassmannCluster/Seam.lean:36 left_half, :37 right_half, :42 seam (the rectangle seeds of Gr(3, 6) and Gr(3, 8)). The triples in the nodes are Scott's rectangle
  coordinates (classical), the left square on the arrows 1 to 6, the right one on 1, 2, 5, 6, 7, 8
- six moves (mutations at the nodes 0, 1, 6, 7, 2, 3) turn it into the E8 diagram -> Dec26/GrassmannCluster/GrassmannE8.lean:110 gr38_typeE8. The arrows are the seven exchange
  matrices, computed here by `mutate` (13, 11, 11, 11, 9, 8, 7 arrows) and ending in the tree 4-0-6-3-7, 7-1, 7-2-5 (checked in `moves`)
- "two halves like that, at right angles, hold forty-eight": each square's form is D4's (Seam.lean:66 halves_D4); in the E8 lattice D4 + D4 at right angles is the kernel of the glue
  map (:97 glueClass_eq_zero_iff) and holds 48 of the 240 roots, each glue class 64 (:162 glue_root_counts). The two squares of the diagram are themselves not at right
  angles, so the voice says "inside E eight, two halves like that"
- every other point is one piece from each half, eight by eight in each packet -> computed in `prepare` (each packet is all 64 sums of 8 pieces and 8 pieces, each of half a root's
  squared length); classical
- a third of a turn carries each packet to the next -> Seam.lean:121 glueClass_tri, :85 glueTurn_cycle, with the isometry `tri` of order three (Dec20/LisiTriality/Triality.lean:181).
  The view is a true shadow of the 240 points in three dimensions in which `tri` IS the turn by 120 degrees about the upright axis (checked to 1e-9); the packets are moved apart along that
  turn, which is said on screen
- E8 is four planes on the corners of a square, any two alike up to an even step, all four adding up to something even; four E8 by the same rule are the next lattice; and so on
  -> Dec24/InversionPath/FourCorners.lean:63 four, :369 cA_plane, :513 gluedN_four_KF, :695 four_e8_lattice, :206 Rung.next, :821 e8_tower_min. The red arrows fail the sum, the green ones pass both
  (checked in `prepare`); the same arrows at every corner are a vector of every later lattice (differences 0, sum 4e)
- the hole: time and one line of space, then one plane of spin at a time, two dimensions each -> Dec25/WeakCoupling/GluedHole.lean:109 glue_plane; Dec24/PlaneJoins/CascadeSpins.lean:171
  spin_vertex_myersPerry (dimension 2 + 2n). Myers and Perry, 1986. The pages are a schematic drawing; in eight dimensions the planes are at right angles
- the steps out of E8 at a prime p number 1 + p + p^2 + p^3 + p^3 + p^4 + p^5 + p^6 -> Dec24/WittEight/Nbr8.lean:165 nbr8 (every prime), Definitions/Def_U64_GluedGenus.lean:318 e8Neighbours; at the prime two they are 135, one dot each
- add a plane: every count times p, a new first and a new last -> Dec24/PrimeLayer/LayerLadder.lean:211 photon_step, :262 e8_from_d4; Dec13/ShtukaRungs/ShtukaFamily.lean:65 W_succ (one more plane
  in the sum that counts them). One plane 1, 1; two 1, p, p, p^2; three 1, p, p^2, p^2, p^3, p^4; four the row above
- the working step, drawn at the prime five: a step whose last ray is an old plane's may also take any multiple of the new plane's blue ray, five of them, so each count opens into five
  and closes up as p times itself -> classical, the same computation; the sum over one more plane is ShtukaFamily.lean:65 W_succ. The five places are the ray's five points on the tile
  modulo five: (0, 0), (1, -2), (-1, 2), (2, 1), (-2, -1), which is why the drawn ray wraps round
- each plane has two rays of light at the prime, and the counts are the steps sorted by the last ray they use -> classical (Schubert cells of a split quadric), computed: at five the planes are E8's own
  four tiles, whose arrows of squared length zero modulo five fill the two rays y = 2x and y = -2x, the two turned grids of Part III; the sorted counts are 1, 5, 25, 125, 125, 625, 3125, 15625, in all
  19656, which a separate direct count confirms (`checks`). Not a theorem of the tree
- the fold pairs the eight counts, each pair multiplies to p^6 -> Dec18/TurokCmHartnollMp/GlobalHoles.lean:51 pairing_dual, :55 pairing_product; that the two of a pair belong to one plane -> the same computation
- half of each pair are the two horizons of a hole, all four with one spin -> :74 pair_horizons, :84 spin_eq; three have two horizons (:88 pair_sub_extremal), the last one double horizon at p^3/2
  (:97 centre_extremal), one half when measured by p^3 (CascadeSpins.lean:106 boosts_that_move); that is cold: Vendor/Dec12/MyersPerry.lean:133 extremal_cold_and_photon_centre
- the fold is Turok's swap of large for small, and it trades the two horizons -> Dec24/InversionPath/HoleJoin.lean:65 kerr_inversion, :92 turok_swap_is_inversion
- each of the three is a zoom: one ray times p^j, the other divided by p^j, j = 3, 2, 1, and the last is j = 0 -> CascadeSpins.lean:94 photonCount_boosts, :106 boosts_that_move. The stretch is drawn
  smaller than it is, in the right proportion, and the screen says so
- one stands still and three move; one does not turn and three turn; at thirty-two, fifteen and fifteen -> CascadeSpins.lean:137 spin_vertex_planes, :144 spin_vertex_boosts; LadderHoles.lean:73, :83
- these holes solve Einstein's equations of empty space -> Dec24/GravityLaw/MyersPerryVacuum/Vacuum.lean:250 mpMetric_isVacuum (every number of planes, every spin)
- a map from one to the other -> not proved, and said so (CascadeSpins.lean:58: "Not here: a map from the vacuum hole to the neighbour step"). Nothing on screen passes between them
- one plane looked at three times a turn is found in three places -> Dec25/AbcStacking/TimeCrystal.lean:111 spin_stacks, :93 abc_period; they are the three classes of the centre of the colour group: nothing, a
  quark, an antiquark (0, 1/3, 2/3) -> Dec25/AbcStacking/ColourStack.lean:133 time_crystal_colour, Dec23/CubeGlue/Colour.lean:335 colours, :337 nality_colours. Three quarks cancel in exactly one way, two never
  -> Colour.lean:366 baryon, :356 no_diquark. The likeness of hole and quark is said to be one
"""
import itertools
import matplotlib.patheffects as pe
from engine import cue as word_at
from kit import *
from p4_join import cone, rose, e8_roots, CX, CY

TITLE = 'Glued from planes'
BEATS = [
    ("Seven directions of space. Give a black hole that much room, and it keeps turning up beside E eight. Why?", 0.1),
    ("Because both are glued. Take six arrows, three numbers each. In the Grassmannian, their diagram is a small square. Stitch two together with three "
     "links, and it's a diagram for eight arrows. Six moves rearrange it, and it's E eight's own.", 0.8),
    ("Inside E eight, two halves like that, at right angles, hold forty-eight of the points. The rest is glue, one piece from each half. It comes in three "
     "packets, eight by eight, and a third of a turn carries each to the next.", 0.7),
    ("E eight is also four flat planes, on the corners of a square. The rule: any two match, up to an even step, and all four add up to something even. "
     "Four E eights, by the same rule, make the next lattice. And so on, for ever.", 0.1),
    ("Myers and Perry's black hole is put together from planes too. Start with time and one line of space. Add a plane to turn in: the ordinary spinning "
     "hole, four dimensions. Another: six. A third: eight.", 0.2),
    ("Now count the steps out of E eight at a prime, the same way. One plane has two rays of light: two steps. Add a plane: every count is multiplied by "
     "the prime, with a new one in front, and a new one behind. Again, and again. Four planes, eight counts.", 0.2),
    ("Now Turok's swap, large for small: fold the row. First meets last, and they're the two rays of one plane. Every pair multiplies to the same number.", 0.4),
    ("Halve them, and they're the two horizons of a spinning hole, and the swap trades them. Three pairs are zooms: one ray stretched, the other squeezed. "
     "The last is the plane we began with. Measured by the cube, it's one horizon, at one half, perfectly cold. It doesn't move.", 0.4),
    ("So one plane stands still, and every plane you add brings one that moves. The hole grows in step: one plane stands still, and every plane you add "
     "brings one that turns. In eight dimensions, both have three.", 0.6),
    ("Thirty-two dimensions, sixteen planes, all but one moving. The count is proved, and the pairing, and that these holes solve "
     "Einstein's equations. A map from one to the other is not.", 0.5),
    ("Now the quark: a likeness, not a theorem. Look at one of those planes three times a turn, and you find it in three places. The strong force counts "
     "in the same thirds: the colours of three quarks can cancel, in exactly one way. Those of two never can.", 0.3),
    "And the plane that never turns is the one with time in it. Seven directions of space against one of time. Everything so far hangs on that one "
    "minus sign.",
]
PCOL = (STILL, TEAL, PURPLE, PINK) = ('#c9cfdb', TEAL, PURPLE, PINK)       # the plane we begin with, and the three that are added
HALF = (GOLD, BLUE)                                 # the two halves of the Grassmannian's diagram
PACK = ('#ef8a62', '#b39ddb', '#b5cf6b')            # the three packets of glue
FILL, EDGE = '#1a2338', '#566596'                   # a tile: one flat plane
OUT = [pe.withStroke(linewidth=5, foreground=BG)]
OM = 2 * math.pi / 3


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def lab(ax, x, y, s, a, size=26, color=WHITE, ha='center', **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1.0, a), ha=ha, va='center', path_effects=OUT, zorder=kw.pop('zorder', 12), **kw)


def pulse(t, t0, d=0.7):
    """A bump that is 1 a moment after t0 and gone d seconds later."""
    x = (t - t0) / d
    return math.sin(math.pi * x) ** 2 if 0 < x < 1 else 0.0


# ------------------------------------------------------------------------------------------------------------------ data

TRI = np.array([[1, -1, 1, 1, 0, 0, 0, 0], [1, -1, -1, -1, 0, 0, 0, 0], [1, 1, 1, -1, 0, 0, 0, 0], [1, 1, -1, 1, 0, 0, 0, 0],
                [0, 0, 0, 0, -1, 1, 1, 1], [0, 0, 0, 0, -1, 1, -1, -1], [0, 0, 0, 0, -1, -1, 1, -1], [0, 0, 0, 0, -1, -1, -1, 1]]) / 2
TILT = 0.92                                         # how far the eye stands above the packets
FAIL, PASS = ((1, 0), (0, 1), (-1, 0), (1, 0)), ((1, 0), (0, 1), (-1, 0), (0, 1))                 # arrows on the four planes


def in_e8(q):
    """The corner rule: any two corners alike up to a vector of even coordinate sum, and the sum of all four twice a point."""
    q = np.array(q)
    return bool(((q.sum(1) - q[0].sum()) % 2 == 0).all() and (q.sum(0) % 2 == 0).all())


def upright(ph):
    c, s = math.cos(ph), math.sin(ph)
    return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])


def tipped():
    c, s = math.cos(TILT), math.sin(TILT)
    return np.array([[1, 0, 0], [0, s, c], [0, -c, s]])


def prepare(work):
    p = data_path(work, 'p5_glue.npz')
    if os.path.exists(p):
        return
    V, P = e8_roots()
    Y = np.round(2 * V).astype(int)                                                             # the doubled coordinates of Seam.lean
    assert ((Y % 2) == (Y[:, :1] % 2)).all() and (Y.sum(1) % 4 == 0).all() and ((Y ** 2).sum(1) == 8).all()
    g = np.column_stack([Y[:, 0] % 2, (Y[:, :4].sum(1) % 4) // 2])                               # glueClass
    cls = np.select([(g == c).all(1) for c in ((0, 0), (0, 1), (1, 0), (1, 1))], [0, 1, 2, 3])   # 0 inside, 1 -> 2 -> 3 the order of glueTurn
    ix = {tuple(v): i for i, v in enumerate(Y)}
    perm = np.array([ix[tuple(np.round(w).astype(int))] for w in Y @ TRI.T])
    assert np.bincount(cls).tolist() == [48, 64, 64, 64] and all(set(cls[perm[cls == k]]) == {k % 3 + 1} for k in (1, 2, 3))
    # shadows in three dimensions in which TRI is the turn by a third about the last axis; the one that keeps the points farthest apart
    w, U = np.linalg.eig(TRI.T)
    E = np.linalg.qr(U[:, np.abs(w - np.exp(1j * OM)) < 1e-9])[0].T
    F = np.linalg.qr(U[:, np.abs(w - 1) < 1e-9].real)[0].T
    rng, best = np.random.default_rng(0), (-9, None)
    for _ in range(1500):
        a = rng.normal(size=2) + 1j * rng.normal(size=2)
        f = rng.normal(size=4)
        l = a @ E / np.linalg.norm(a) * 2 ** 0.5
        M = np.array([l.real, l.imag, f @ F / np.linalg.norm(f)])
        X = V @ M.T
        s = 0
        for ph in (0.0, 0.5, 1.0):                                                               # judged on the page, as it turns
            Z = X @ (tipped() @ upright(ph)).T
            s += sum(np.sort((np.linalg.norm(Z[cls == k][:, None, :2] - Z[cls == k][None, :, :2], axis=2) + 9 * np.eye((cls == k).sum())).min(1))[4:20].mean() for k in (0, 1))
        s -= 0.25 * abs(np.abs(X[:, 2]).max() - np.hypot(X[:, 0], X[:, 1]).max())
        if s > best[0]:
            best = (s, M)
    M = best[1]
    c, s = math.cos(OM), math.sin(OM)
    X = V @ M.T
    assert np.abs(M @ M.T - np.eye(3)).max() < 1e-9 and np.abs(X[perm] - X @ np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]]).T).max() < 1e-9
    G = np.linalg.lstsq(V, P, rcond=None)[0].T                                                   # the shared rose as a map of the eight coordinates
    k = np.linalg.norm(G[0])
    e3 = np.eye(8)[0] - G.T @ (G @ np.eye(8)[0]) / k ** 2
    Gm = V @ V.T
    link = np.array([(i, j) for i in range(240) for j in range(i) if cls[i] == cls[j] and abs(Gm[i, j] - 1) < 1e-9])
    ring = np.argsort(np.argsort(np.hypot(*P.T) + 1e-9 * np.arange(240))) // 30
    assert in_e8(PASS) and not in_e8(FAIL)
    # every glue point is one piece from each half: in each packet, all 64 sums of eight pieces and eight pieces
    for q in (1, 2, 3):
        a, b = {tuple(v[:4]) for v in V[cls == q]}, {tuple(v[4:]) for v in V[cls == q]}
        assert len(a) == len(b) == 8 and {tuple(v) for v in V[cls == q]} == {x + y for x in a for y in b} and all(abs(sum(c * c for c in x) - 1) < 1e-9 for x in a | b)
    np.savez(p, V=V, P=P, cls=cls, M=M, A=np.vstack([G / k, e3 / np.linalg.norm(e3)]), k=k, ring=ring, link=link)


def checks(p=5):
    """The steps out of n of E8's planes at the prime five, sorted by the last ray they use, and the direct count for four. Run by hand."""
    def cell(n, i):                                 # rays in the order u(n-1) .. u0, v0 .. v(n-1); the last one used is the i-th; the condition is u.v = 0
        o = [('u', k) for k in reversed(range(n))] + [('v', k) for k in range(n)]
        lin = ('v' if o[i][0] == 'u' else 'u', o[i][1]) in o[:i]
        h = sum(('u', k) in o[:i] and ('v', k) in o[:i] for k in range(n))
        return p ** (i - 1) if lin else p ** (i - 2 * h) * (p ** (2 * h - 1) + p ** h - p ** (h - 1) if h else 1)
    N = [1] + [0] * (p - 1)
    for _ in range(8):
        N = [sum(N[(c - x * x) % p] for x in range(p)) for c in range(p)]
    return [[cell(n, i) for i in range(2 * n)] for n in (1, 2, 3, 4)], (N[0] - 1) // (p - 1)


@lru_cache(maxsize=None)
def D():
    return dict(np.load(data_path(workdir(), 'p5_glue.npz')))


# ---------------------------------------------------------------------------------------------------------- one flat plane

S5 = 0.40                                           # the grid on a tile, as a share of half its side
GRAY = ((1, 2), (-1, -2), (2, -1), (-2, 1))         # modulo five: the points of the ray y = 2x, one turned grid
BRAY = ((1, -2), (-1, 2), (2, 1), (-2, -1))         # and of y = -2x, the other


def flat(x, y, h):
    """A tile as a map of the plane: centre, and where its two unit vectors go."""
    return np.array([x, y], float), np.array([h, 0.0]), np.array([0.0, h])


def on(A, u, v):
    return A[0] + np.multiply.outer(np.asarray(u, float), A[1]) + np.multiply.outer(np.asarray(v, float), A[2])


def sheet(ax, A, a, col=EDGE, lw=1.8, fc=FILL, fa=1.0, z=2):
    q = on(A, [-1, 1, 1, -1, -1], [-1, -1, 1, 1, -1])
    ax.add_patch(mp.Polygon(q[:4], closed=True, fc=fc, alpha=a * fa, lw=0, zorder=z))
    ax.plot(q[:, 0], q[:, 1], color=col, lw=lw, alpha=a, zorder=z + 0.1, solid_joinstyle='miter')


def grid5(ax, A, a, lit=0.0, z=2.3):
    """The points of a tile; at the prime five its two rays of light are two turned grids."""
    if a <= 0:
        return
    P = [(i, j) for i in range(-2, 3) for j in range(-2, 3)]
    q = on(A, [S5 * p[0] for p in P], [S5 * p[1] for p in P])
    base = rgb('#59678c')
    c = np.array([base + (rgb(GOLD if p in GRAY else BLUE if p in BRAY else '#59678c') - base) * lit for p in P])
    s = np.array([(26 + 58 * lit) if p in GRAY or p in BRAY else 26 for p in P]) * (np.hypot(*A[1]) / 1.35) ** 2
    ax.scatter(q[:, 0], q[:, 1], s=s, c=np.column_stack([c, np.full(len(P), a)]), lw=0, zorder=z)


def count(ax, A, side, name, a, size=27):
    """One of a plane's two counts, at the upper end of its ray: the blue one on the left, the gold one on the right."""
    if a > 0:
        p = on(A, 0.71 * side, 0.72)
        ax.add_patch(mp.Circle(p, 0.21 * np.hypot(*A[1]), fc=FILL, ec='none', alpha=a, zorder=11))
        lab(ax, *p, name, a, size=size, color=mix(GOLD if side > 0 else BLUE, WHITE, 0.35))


def two_rays(ax, A, a, w=0.0, grow=1.0, lw=3.4, z=2.6):
    """The plane's two rays of light: gold and blue, at the slopes two and minus two; w = 1 turns them to forty-five degrees, the usual drawing."""
    if a <= 0:
        return
    th, L = lerp(math.atan2(2, 1), math.pi / 4, w), 0.86 * grow
    for s, col in ((1, GOLD), (-1, BLUE)):
        q = on(A, [-s * L * math.cos(th), s * L * math.cos(th)], [-L * math.sin(th), L * math.sin(th)])
        ax.plot(q[:, 0], q[:, 1], color=col, lw=lw, alpha=a, zorder=z, solid_capstyle='round')


def stretch(ax, x, y, h, a, j, u, col, step=0.30, z=3.0):
    """A square whose sides run along the two rays, stretched by e^(step j u) along the gold one and squeezed as much along the blue: the zoom by p^j."""
    if a <= 0:
        return
    q, m = math.exp(step * j * u), 0.30 * h
    A, B_ = np.array([1, 1]) / 2 ** 0.5, np.array([-1, 1]) / 2 ** 0.5
    c = np.array([m * (sa * q * A + sb * B_ / q) for sa, sb in ((1, 1), (-1, 1), (-1, -1), (1, -1), (1, 1))]) + [x, y]
    ax.add_patch(mp.Polygon(c[:4], closed=True, fc=col, alpha=0.45 * a, lw=0, zorder=z))
    big = h > 1.0
    for i in range(4):
        ax.plot(c[i:i + 2, 0], c[i:i + 2, 1], color=(GOLD, BLUE)[i % 2], lw=4.4 if big else 2.4, alpha=a, zorder=z + 0.1, solid_capstyle='round')
    if j and u > 0.02 and big:
        for sg in (1, -1):
            p0, p1 = sg * m * (q + 0.15) * A, sg * m * (q + 0.15 + 0.60 * u) * A
            arrow(ax, x + p0[0], y + p0[1], x + p1[0], y + p1[1], a * u, color=GOLD, lw=3, head=18, zorder=z + 0.2)
            p0, p1 = sg * m * (1.0 / q + 1.20) * B_, sg * m * (1.0 / q + 0.30) * B_
            arrow(ax, x + p0[0], y + p0[1], x + p1[0], y + p1[1], a * u, color=BLUE, lw=3, head=18, zorder=z + 0.2)


def hand(k, t):
    """The angle of the hand in the hole's plane k = 1, 2, 3: each turns at its own rate."""
    return (1.7 - 0.23 * k) * t


def turner(ax, A, a, col, th, z=3.0, lw=4.0):
    """A plane that turns."""
    if a <= 0:
        return
    q = np.linspace(0, 2 * math.pi, 80)
    c = on(A, 0.72 * np.cos(q), 0.72 * np.sin(q))
    ax.plot(c[:, 0], c[:, 1], color=col, lw=0.65 * lw, alpha=a, zorder=z)
    q = np.linspace(th - 1.1, th, 20)
    ax.add_patch(mp.Polygon(on(A, np.append(0.72 * np.cos(q), 0), np.append(0.72 * np.sin(q), 0)), closed=True, fc=col, alpha=0.42 * a, lw=0, zorder=z))
    c = on(A, [0, 0.72 * math.cos(th)], [0, 0.72 * math.sin(th)])
    ax.plot(c[:, 0], c[:, 1], color=WHITE, lw=lw, alpha=a, zorder=z + 0.2, solid_capstyle='round')


def timed(ax, A, a, line=1.0, z=3.0, lw=3.0):
    """The hole's plane that does not turn: time up, one line of space across, and its two rays of light."""
    if a <= 0:
        return
    for s in (1, -1):
        c = on(A, [-0.8, 0.8], [-0.8 * s, 0.8 * s])
        ax.plot(c[:, 0], c[:, 1], color=YELLOW, lw=0.6 * lw, alpha=0.7 * a, zorder=z, solid_capstyle='round')
    c = on(A, [0, 0], [-0.72, 0.82])
    arrow(ax, *c[0], *c[1], a, color=GREEN, lw=lw, head=7 * lw, zorder=z + 0.2)
    if line > 0:
        c = on(A, [-0.72 * line, 0.72 * line], [0, 0])
        ax.plot(c[:, 0], c[:, 1], color=WHITE, lw=lw, alpha=a, zorder=z + 0.2, solid_capstyle='round')


def halo(ax, A, col, k, a, lw=7):
    if k > 0.02 and a > 0:
        q = on(A, [-1, 1, 1, -1, -1], [-1, -1, 1, 1, -1])
        ax.plot(q[:, 0], q[:, 1], color=col, lw=1 + lw * min(1.0, k), alpha=min(1.0, k) * a, zorder=7)


CL, CR, LS, LH = (4.2, 5.2), (11.8, 5.2), 1.5, 1.35      # the two squares of four planes, E8's and the hole's: centres, half the side, half a tile
SQ = ((1, -1), (1, 1), (-1, -1), (-1, 1))                # the corner of the plane we begin with, and of the three that are added
SLIDE = ((0, 0), (0, 1.3), (-3.4, 0), (-3.4, 0))         # where each comes in from, on the left
RSLIDE = ((0, 0), (0, 1.3), (-1.9, 0), (-1.9, 0))        # and on the right


def corner(k, c, s=LS):
    return c[0] + s * SQ[k][0], c[1] + s * SQ[k][1]


NAME = ('$1$', '$p$', '$p^2$', '$p^3$', '$p^4$', '$p^5$', '$p^6$')
HNAME = tuple(r'$\frac{1}{2}' + n for n in ('$', 'p$', 'p^2$', 'p^3$', 'p^4$', 'p^5$', 'p^6$'))


# ---------------------------------------------------------------------------------------------------------- beat 0: the room

def fan(S, a, ax, upto, r=2.75, signs=0.0, col=WHITE):
    """Seven directions of space, drawn in the one flat disc that a picture has room for."""
    P = []
    for i in range(7):
        f = min(1.0, max(0.0, upto - i))
        th = 2 * math.pi * i / 7 + 0.25
        q = S.project(np.array([[0, 0, 0], [r * ease(f) * math.cos(th), 0, r * ease(f) * math.sin(th)]]))
        P.append(q[1])
        if f > 0 and a > 0:
            arrow(ax, q[0, 0], q[0, 1], q[1, 0], q[1, 1], a * min(1.0, 3 * f), color=col, lw=3.0, head=18, zorder=8 if q[1, 2] > 0 else 5)
    return P


def room(ax, t, B):
    """Beat 0. The shared cone, seven arrows of space, a hole in the middle, and E8 beside it."""
    end = 1 - at(t, B.s(1) + 0.1, 0.6)
    if t > B.s(1) + 0.8:
        return
    ce = cue(B, 0, 'it keeps turning')
    mv = at(t, ce - 0.2, 1.1)
    cx, sc = lerp(CX, 4.4, mv), lerp(1.0, 0.95, mv)
    S = cone(ax, a=end * (1 - 0.35 * at(t, 0.7, 1.0)), cx=cx, sc=sc, yaw=0.35 + 0.10 * max(0.0, t - 0.6))
    if t < 0.6:
        return
    fan(S, end, ax, 7 * min(1.0, (t - 0.65) / 1.5))
    lab(ax, cx + 5.4, CY + 0.10, 'seven of space', (1 - at(t, ce - 0.6, 0.4)) * at(t, 0.9, 0.5), size=26)
    lab(ax, cx + 5.4, CY + 3.05, 'one of time', (1 - at(t, ce - 0.6, 0.4)) * at(t, 1.3, 0.5), size=26, color=GREEN)
    c = cue(B, 0, 'a black hole')
    h = at(t, c - 0.1, 0.6) * end
    if h > 0:
        r = 0.60 * ease_out(min(1.0, (t - c + 0.1) / 0.6))
        ax.add_patch(mp.Circle((cx, CY), r, fc='#000000', ec=GOLD, lw=4, alpha=h, zorder=9))
        for m in range(3):
            q = np.linspace(0, 1.5, 30) + 2 * math.pi * m / 3 + 1.8 * t
            ax.plot(cx + (r + 0.14) * np.cos(q), CY + (r + 0.14) * np.sin(q), color=GOLD, lw=2, alpha=0.7 * h, zorder=9)
    e = at(t, ce + 0.1, 0.9)
    if e > 0 and t < B.s(1) + 0.2:
        rose(ax, turn=0.12 * t, a=e, cx=11.7, cy=CY, R=lerp(2.2, 2.75, e))
        lab(ax, 11.7, 0.98, '$E_8$', at(t, cue(B, 0, 'E eight') - 0.1, 0.4), size=34, color=GOLD)
    lab(ax, 8.15, CY, '?', at(t, cue(B, 0, 'Why'), 0.3) * (1 - at(t, B.s(1) - 0.1, 0.3)), size=70, color=YELLOW)


# ---------------------------------------------------------------------------------------------- beats 1 and 2: the Grassmannian's glue

ARROWS = [((i, j), (i, j + 1)) for i in (0, 1) for j in range(3)] + [((0, j), (1, j)) for j in range(4)] + [((1, j + 1), (0, j)) for j in range(3)]
SEAM = [(4 * a[0][0] + a[0][1], 4 * a[1][0] + a[1][1]) for a in ARROWS if (a[0][1] < 2) != (a[1][1] < 2)]
MOVES = (0, 1, 6, 7, 2, 3)
TREE = {5: 0, 2: 1, 7: 2, 3: 3, 6: 4, 0: 5, 4: 6}        # E8's diagram: a row of seven, and the node 1 over the node 7


@lru_cache(maxsize=1)
def moves():
    """The seven exchange matrices from the grid to the tree (Fomin and Zelevinsky's mutation, as in GrassmannE8.lean)."""
    M = np.zeros((8, 8), int)
    for (a, b), (c, d) in ARROWS:
        M[4 * a + b, 4 * c + d], M[4 * c + d, 4 * a + b] = 1, -1
    out = [M]
    for k in MOVES:
        N = M + np.array([[M[i, k] * abs(M[k, j]) if M[i, k] * M[k, j] > 0 else 0 for j in range(8)] for i in range(8)])
        N[k], N[:, k] = -M[k], -M[:, k]
        M = N
        out.append(M)
    assert [int(np.abs(m).sum()) // 2 for m in out] == [13, 11, 11, 11, 9, 8, 7]
    assert {tuple(sorted(e)) for e in np.argwhere(M > 0).tolist()} == {(0, 4), (0, 6), (3, 6), (3, 7), (1, 7), (2, 7), (2, 5)}
    return out


def move_times(B):
    c = cue(B, 1, 'Six moves')
    return [c + 0.05 + 0.33 * k for k in range(6)]


BOW = {(5, 7): (0.0, -1.5), (1, 7): (-0.09, -0.18), (0, 6): (-0.09, -0.18)}           # arrows that would run into a node or each other, bent at the middle
ARC = (1.89, -0.11, -0.31, 0.67, -1.89, 0.76, 0.42, -0.78)                                        # how far each node swings up or down on its way from the grid to the tree


def bent(ax, p, q, o, r, g, a, col=WHITE, lw=2.8, head=20):
    """An arrow from the disc at p to the disc at q, its middle pushed by o, drawn a share g of the way."""
    p, q = np.array(p), np.array(q)
    u = np.linspace(0, 1, 90)[:, None]
    P = p + (q - p) * u + 4 * u * (1 - u) * np.array(o)
    k = np.nonzero((np.hypot(*(P - p).T) > r) & (np.hypot(*(P - q).T) > r))[0]
    if len(k) < 4 or a <= 0 or g <= 0.03:
        return
    P = P[k[0]:k[0] + max(3, int(len(k) * g))]
    ax.plot(P[:-1, 0], P[:-1, 1], color=col, lw=lw, alpha=a, zorder=5, solid_capstyle='round')
    d = P[-1] - P[-3]
    d = d / max(1e-6, np.hypot(*d))
    arrow(ax, *(P[-1] - 0.28 * d), *P[-1], a, color=col, lw=lw, head=head, zorder=5)


def tree_at(u):
    if u == 1:
        return 8 + 1.95 * (TREE[7] - 3), 6.35
    return 8 + 1.95 * (TREE[u] - 3), 4.35


def node(ax, x, y, r, u, a, lit, col, icon):
    """A coordinate of the Grassmannian: a triple of the eight arrows; the two that its half does not use are hollow."""
    if a <= 0:
        return
    i, j = divmod(u, 4)
    ax.add_patch(mp.Circle((x, y), r, fc=mix(col, FILL, icon), ec=col, lw=2.8, alpha=a, zorder=6))
    if icon <= 0.02:
        return
    tri = (1, 2, j + 4) if i == 0 else (1, j + 3, j + 4)
    used = {1, 2, 3, 4, 5, 6} if j < 2 else {1, 2, 5, 6, 7, 8}
    e = 0.74 * r * np.exp(1j * (math.pi / 2 - 2 * math.pi * np.arange(8) / 8 - math.pi / 8))
    w = e[[v - 1 for v in tri]]
    ax.fill(x + w.real, y + w.imag, color=col, alpha=0.85 * a * icon, zorder=7, lw=0)
    for v in range(8):
        f = 1.0 if v + 1 in used else lit
        ax.plot([x + e[v].real], [y + e[v].imag], 'o', ms=7, mfc=(*rgb(WHITE), f * a * icon), mec=(*rgb(GREY), a * icon), mew=1.0, zorder=8)


def diagram(ax, t, B):
    """Beat 1: the diagram for six arrows, twice, the seam, and the six moves that make it E8's."""
    if not B.on(1) or t > B.s(2) + 1.0:
        return
    c1, c2, c3, c4 = cue(B, 1, 'In the Grass'), cue(B, 1, 'Stitch two'), cue(B, 1, 'three links'), cue(B, 1, "it's a diagram for eight")
    cs, ce, T = cue(B, 1, 'a small sq'), cue(B, 1, "and it's E eight"), move_times(B)
    d, M = D(), moves()
    go = 1 - at(t, B.s(2) + 0.1, 0.5)
    join = ease((t - c2 - 0.45) / 1.1)
    to = ease((t - T[5] - 0.30) / 1.05)                                                          # all six moves first, then the nodes slide into E8's shape
    step, y0, gap = 2.75, 4.75, lerp(1.9, 0.0, join)
    grid = lambda u: (8 + (u % 4 - 1.5) * step + (1 if u % 4 > 1 else -1) * gap / 2, y0 + (0.5 - u // 4) * step)
    first = lerp(8 - (grid(0)[0] + grid(1)[0]) / 2, 0.0, at(t, c2 - 0.3, 0.7))                    # the first square waits in the middle
    XY = []
    for u in range(8):
        g, q = grid(u), tree_at(u)
        XY.append((lerp(g[0] + (first if u % 4 < 2 else 0.0), q[0], to), lerp(g[1], q[1], to) + ARC[u] * math.sin(math.pi * to)))
    show = (at(t, c1 - 0.2, 0.5), at(t, c2 - 0.1, 0.5))
    u = ease((t - B.s(1) - 0.1) / max(0.6, c1 - 0.1 - B.s(1)))                                  # E8's eight rings run together into the nodes
    if u < 1:
        P = d['P'] @ np.array([[math.cos(q := 0.12 * t), math.sin(q)], [-math.sin(q), math.cos(q)]])
        src = np.array([11.7, CY]) + 2.75 * P
        dst = np.array([XY[(0, 4, 1, 5)[r % 4]] for r in d['ring']])
        X = src + (dst - src) * ease(np.clip(1.35 * u - 0.05 * d['ring'], 0, 1))[:, None]
        ax.scatter(X[:, 0], X[:, 1], s=26, color=GOLD, alpha=0.9 * (1 - at(t, c1 - 0.1, 0.4)), lw=0, zorder=5)
    r = lerp(lerp(0.82, 0.64, at(t, T[0] - 0.1, 0.4)), 0.46, ease((t - T[5] - 0.15) / 0.55))
    k = int(sum(t >= x for x in T))                                                              # moves begun
    f = min(1.0, (t - T[k - 1]) / 0.29) if k else 1.0
    old, new = M[max(0, k - 1)], M[k]
    for i in range(8):
        for j in range(i):
            for m, g in ((old, 1 - 2 * f), (new, 2 * f - 1)) if (old[i, j] != new[i, j]) else ((new, 1.0),):
                if m[i, j] == 0 or g <= 0:
                    continue
                p, q = (i, j) if m[i, j] > 0 else (j, i)
                if k == 0:
                    s = (p, q) in SEAM
                    g = min(1.0, max(0.0, (t - c3 + 0.35 - 0.28 * SEAM.index((p, q))) / 0.45)) if s else (at(t, cs - 0.2, 0.7) if p % 4 < 2 else show[1])
                else:
                    s = False
                (xa, ya), (xb, yb) = XY[p], XY[q]
                L = max(0.1, math.hypot(xb - xa, yb - ya))
                w = (r + 0.12) / L
                if k:
                    o = np.array(BOW.get((j, i), (0.0, 0.0))) * (1 - to)
                    bent(ax, (xa, ya), (xb, yb), o, r + 0.12, g, go * min(1.0, 2 * g))
                elif g > 0.02 and L > 2 * r + 0.3:
                    arrow(ax, lerp(xa, xb, w), lerp(ya, yb, w), lerp(xa, xb, lerp(w, 1 - w, g)), lerp(ya, yb, lerp(w, 1 - w, g)), go * min(1.0, 2 * g),
                          color=YELLOW if s else WHITE, lw=4.6 if s else 2.8, head=26 if s else 20, zorder=5)
    lit, icon = at(t, c4, 0.6), 1 - at(t, T[0] - 0.1, 0.5)
    for u in range(8):
        hit = pulse(t, T[MOVES.index(u)] - 0.05, 0.5) if u in MOVES else 0.0
        node(ax, *XY[u], r * (1 + 0.35 * hit), u, show[0 if u % 4 < 2 else 1] * go, lit, mix(HALF[0 if u % 4 < 2 else 1], WHITE, 0.6 * hit), icon)
    a6 = at(t, cue(B, 1, 'their diagram'), 0.5) * (1 - at(t, c4 - 0.4, 0.35)) * go
    lab(ax, (XY[0][0] + XY[1][0]) / 2, 1.65, 'six arrows', a6, size=28)
    lab(ax, (XY[2][0] + XY[3][0]) / 2, 1.65, 'six arrows', a6 * show[1], size=28)
    lab(ax, 8, 1.65, 'eight arrows', lit * go * icon, size=30)
    lab(ax, 8, 0.86, 'each node picks out three of them', at(t, cs + 0.5, 0.5) * go * icon, size=22, color=GREY)
    lab(ax, 8, 2.7, '$E_8$', at(t, T[5] + 0.75, 0.4) * go, size=56, color=GOLD)


@lru_cache(maxsize=1)
def sample():
    """One glue point whose two pieces stand well apart in the shadow."""
    d = D()
    V, A = d['V'], d['A'][:2]
    a, b = V * ([1] * 4 + [0] * 4) @ A.T, V * ([0] * 4 + [1] * 4) @ A.T
    s = np.abs(a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0]) * (d['cls'] == 1) * (a.sum(1) + b.sum(1) > 0)
    return int(np.argmax(s))


def packets(ax, t, B):
    """Beat 2: E8 as two halves at right angles and three packets of glue; a third of a turn moves the packets round."""
    if t < B.s(2) + 0.1 or t > B.s(3) + 0.9:
        return
    d = D()
    V, cls = d['V'], d['cls']
    c0, c1, cp, c2 = cue(B, 2, 'two halves'), cue(B, 2, 'The rest'), cue(B, 2, 'one piece'), cue(B, 2, 'three packets')
    c3 = cue(B, 2, 'a third of')
    out = ease((t - B.s(3) + 0.1) / 0.8)
    sw = ease((t - c2 + 0.45) / 1.8)                                                             # the eye swings round in eight dimensions
    ph = OM * ease((t - c3 - 0.1) / 1.8)
    view = tipped()
    F = (1 - sw) * d['A'] + sw * view @ upright(ph) @ d['M']
    U, _, W = np.linalg.svd(F, full_matrices=False)
    F = U @ W
    scale = lerp(3.35 * float(d['k']), 1.06, sw) * (1 - 0.75 * out)
    X = V @ F.T * scale
    off = np.zeros((240, 3))
    for k in (1, 2, 3):
        th = math.pi / 2 + OM * (k - 1) + ph
        off[cls == k] = view @ np.array([math.cos(th), math.sin(th), 0]) * 2.95 * sw * (1 - out)
    X = X + off
    cen = np.array([8.0, 4.5])
    core, left = cls == 0, np.abs(V[:, 4:]).max(1) < 0.1
    come = ease((t - c0 + 0.45) / 1.3)
    src = np.array([tree_at((0, 1, 4, 5)[n % 4] if q else (2, 3, 6, 7)[n % 4]) for n, q in enumerate(left)])   # the halves come out of their own nodes
    XY = cen + X[:, :2]
    XY = np.where(core[:, None], src + (XY - src) * come, XY)
    al = np.where(core, at(t, B.s(2) + 0.15, 0.4), 0.0)
    for k in (1, 2, 3):
        al = np.where(cls == k, at(t, c1 + 0.15 * (k - 1), 0.5), al)
    show = at(t, cp - 0.25, 0.4) * (1 - at(t, c2 - 0.55, 0.35))                                  # one point of glue, taken apart
    al = al * (1 - at(t, B.s(3) + 0.35, 0.5)) * (1 - 0.7 * show)
    col = np.where(left[:, None] & core[:, None], rgb(HALF[0]), rgb(HALF[1]))
    for k in (1, 2, 3):
        col = np.where((cls == k)[:, None], rgb(PACK[k - 1]), col)
    o = np.argsort(X[:, 2])
    dep = np.clip(0.5 + 0.5 * X[:, 2] / 3.0, 0, 1)
    size = 46 * (1 + 0.9 * sw * (dep - 0.5)) * (1 - 0.6 * out)
    lk = d['link']
    ga = np.where(core[lk[:, 0]], 0.30 * come * (1 - 0.3 * sw) * (1 - 0.7 * show), 0.20 * sw * at(t, c2, 0.8)) * (1 - out)
    if ga.max() > 0.004:
        ax.add_collection(LineCollection(XY[lk], colors=np.column_stack([col[lk[:, 0]], ga]), linewidths=0.9, zorder=4))
    ax.scatter(XY[o, 0], XY[o, 1], s=size[o], c=np.column_stack([col, al * (1 - 0.45 * sw * (1 - dep))])[o], lw=0, zorder=5)
    if show > 0:
        v = V[sample()]
        pa, pb = [cen + (v * m) @ F.T[:, :2] * scale for m in (np.repeat([1, 0], 4), np.repeat([0, 1], 4))]
        g = pa + pb - cen
        u1, u2 = at(t, cp - 0.15, 0.45), at(t, cp + 0.35, 0.5)
        glowdot(ax, *g, PACK[0], show, ms=17, zorder=11)
        arrow(ax, *cen, *(cen + (pa - cen) * u1), show, HALF[0], lw=5, head=24, zorder=10)
        arrow(ax, *cen, *(cen + (pb - cen) * u1), show, HALF[1], lw=5, head=24, zorder=10)
        for p in (pa, pb):
            ax.plot([p[0], lerp(p[0], g[0], u2)], [p[1], lerp(p[1], g[1], u2)], color=WHITE, lw=2, ls=(0, (3, 3)), alpha=0.8 * show, zorder=9)
    q = at(t, cue(B, 2, 'forty-eight'), 0.5) * (1 - at(t, c1 - 0.1, 0.4))
    lab(ax, 13.3, 7.3, '24 and 24', q, size=30)
    q = at(t, cue(B, 2, 'eight by eight') - 0.1, 0.5) * (1 - at(t, B.s(3) - 0.2, 0.4))
    for k in (1, 2, 3):
        th = math.pi / 2 + OM * (k - 1) + ph
        p = view @ np.array([math.cos(th), math.sin(th), 0]) * 2.95
        n = p[:2] / max(0.1, np.hypot(*p[:2])) * [2.05, 1.45]
        lab(ax, cen[0] + sw * (p[0] + n[0]), cen[1] + sw * (p[1] + n[1]), r'$8\times 8$', q, size=32, color=PACK[k - 1], zorder=13)
    lab(ax, 8.0, 0.92, 'a shadow of the 240 points in three dimensions, pulled apart', at(t, c2 + 0.2, 0.4) * (1 - at(t, c3 - 0.1, 0.4)), size=22, color=GREY)


# ----------------------------------------------------------------------------------------------------------- beat 3: the fractal

LEV = (1.0, 2.55, 6.3)
ORDER = (2, 0, 3, 1)                                # the tiles in the order bottom left, bottom right, top left, top right


def dive(B):
    return B.s(4) - 0.25, B.s(4) + 0.85


def arrows_now(t, B):
    """The four arrows: a set that fails the rule, then its last arrow turns and they pass."""
    f = at(t, cue(B, 3, 'something even') + 0.05, 0.5)
    v = np.array(PASS, float)
    th = f * math.pi / 2
    v[3] = math.cos(th), math.sin(th)
    return v, f


def fractal(fig, t, B):
    """Beat 3: four planes on a square and the rule at its corners; then four of those, and four of those. The camera comes back to the first four."""
    t0, t1 = dive(B)
    if t < B.s(3) + 0.1 or t > t1:
        return
    cr, ce, c2, ca = cue(B, 3, 'The rule'), cue(B, 3, 'up to an even'), cue(B, 3, 'Four E'), cue(B, 3, 'And so on')
    cs = cue(B, 3, 'all four add')
    al = at(t, B.s(3) + 0.1, 0.4)
    H = math.exp(keyed(t, [(cr, math.log(6.0)), (c2 - 0.1, math.log(6.2)), (c2 + 1.3, math.log(12.6)), (ca - 0.35, math.log(13.4)), (ca + 1.0, math.log(30.0)), (t0 + 0.1, math.log(31.5))]))
    first = np.array([-(LEV[1] + LEV[2])] * 2)
    cen = [first, first + LEV[1], first + LEV[1] + LEV[2]]
    lk = keyed(t, [(c2 - 0.1, 0.0), (c2 + 1.3, 1.0), (ca - 0.35, 1.0), (ca + 1.0, 2.0)])
    i = min(1, int(lk))
    c = cen[i] + (cen[i + 1] - cen[i]) * (lk - i)
    if t > t0:                                                                                   # back to the first four, which come to rest on the left
        H0, H1 = H, 9 / LS
        H = math.exp(lerp(math.log(H0), math.log(H1), ease((t - t0) / (t1 - t0))))
        end = first + (np.array([8.0, 4.5]) - CL) / LS
        c = end + (c - end) * (H - H1) / (H0 - H1)
    ax = cam(fig, c[0], c[1], H)
    w = H * 16 / 9
    four = np.array([(-1, -1), (1, -1), (-1, 1), (1, 1)], float)
    G, ga = first[None], np.ones(1)
    for lv, tt in ((1, c2 + 0.10), (2, ca - 0.15)):
        for m, q in enumerate(four[1:]):
            g = at(t, tt + 0.12 * m, 0.7)
            if g > 0.01:
                n = 4 ** (lv - 1)
                G = np.concatenate([G, G[:n] + (q - four[0]) * LEV[lv] * (1 + 0.12 * (1 - g))])
                ga = np.concatenate([ga, np.full(n, g)])
    ga = np.where(np.arange(len(ga)) > 0, ga * (1 - at(t, t0 + 0.45, 0.6)), ga)
    inside = (np.abs(G[:, 0] - c[0]) < w / 2 + 2.2) & (np.abs(G[:, 1] - c[1]) < H / 2 + 2.2)
    G, ga = G[inside], ga[inside]
    v, ok = arrows_now(t, B)
    sg = np.array([ease((t - cr + 0.1 - 0.12 * m) / 0.5) for m in range(4)])
    parity = at(t, cue(B, 3, 'any two match') - 0.1, 0.5) * (1 - at(t, cs - 0.9, 0.4))
    boxes, segs, dots, aa, bb = [], [], [], [], []
    for m in range(4):
        g = at(t, cue(B, 3, 'four flat') - 0.1 + 0.18 * m, 0.5)
        if g <= 0:
            continue
        o = four[m] * LEV[0] * (1 + 1.6 * (1 - g))
        for q, b in zip(G, ga):
            x, y = q + o
            boxes.append([(x - 0.9, y - 0.9), (x + 0.9, y - 0.9), (x + 0.9, y + 0.9), (x - 0.9, y + 0.9)])
            segs.append([(x, y), (x + 0.36 * v[m, 0] * sg[m], y + 0.36 * v[m, 1] * sg[m])])
            aa.append(al * b * g)
            bb.append(sg[m])
            if len(G) <= 4:
                dots += [(x + 0.36 * p, y + 0.36 * r, al * b * g, (p + r) % 2) for p in range(-2, 3) for r in range(-2, 3)]
    if boxes:
        aa, bb = np.array(aa), np.array(bb)
        tint = lambda col, z=1.0: np.column_stack([np.tile(rgb(col), (len(aa), 1)), z * aa])
        ax.add_collection(PolyCollection(boxes, facecolors=tint(FILL), edgecolors=tint(EDGE), linewidths=max(0.4, 10.8 / H), zorder=2))
        if dots:
            dots = np.array(dots)
            base, hi = rgb('#59678c'), rgb(TEAL)
            ax.scatter(dots[:, 0], dots[:, 1], s=(30.6 / H) ** 2 * (1 + 1.6 * parity * dots[:, 3]),
                       c=np.column_stack([base + (hi - base) * (parity * dots[:, 3])[:, None], dots[:, 2]]), lw=0, zorder=3)
        ac = mix(mix(GOLD, RED, at(t, cs + 0.05, 0.25)), mix(GREEN, GOLD, at(t, c2 - 0.1, 0.5)), ok)
        ax.add_collection(LineCollection(segs, colors=tint(ac, bb), linewidths=max(0.8, 34.0 / H), zorder=4, capstyle='round'))
        e = np.array([q[1] for q in segs])
        ax.scatter(e[:, 0], e[:, 1], s=(70 / H) ** 2, c=tint(ac, bb), lw=0, zorder=5)
    for lv, (s, col, tt) in enumerate(((LEV[0], WHITE, cue(B, 3, 'on the corners')), (LEV[1], BLUE, c2 + 0.7), (LEV[2], YELLOW, ca + 0.3))):
        a = at(t, tt, 0.7) * al * (1 - at(t, t0 + (0.1 if lv else 0.5), 0.5))
        if a <= 0:
            continue
        base = np.zeros((1, 2))
        for s2 in LEV[:lv:-1]:
            base = np.concatenate([base + s2 * q for q in four])
        z = s * np.array([(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)])
        L, la = [], []
        for b in base:
            m = np.abs(G - (b - s * (lv > 0) - sum(LEV[1:lv]))).max(1)
            if len(m) and m.min() < 2.0:
                L.append(b + z)
                la.append((*rgb(col), 0.8 * a * ga[int(m.argmin())]))
        ax.add_collection(LineCollection(L, colors=la, linewidths=2.6 + 0.5 * lv, zorder=1.5 if lv == 0 else 3.5))
    ov = cam(fig, zorder=5)
    # the four arrows laid tip to tail: their sum must land on the doubled grid
    a = at(t, cs - 0.8, 0.4) * (1 - at(t, c2 - 0.2, 0.4)) * al
    if a > 0:
        o, d = np.array([13.05, 3.55]), 0.85
        for i in range(-1, 3):
            for j in range(-1, 3):
                ev = i % 2 == 0 and j % 2 == 0
                ov.plot([o[0] + d * i], [o[1] + d * j], 'o', ms=13 if ev else 6, color=YELLOW if ev else '#59678c', alpha=a, mec='none', zorder=3)
        p = np.zeros(2)
        col = mix(mix(GOLD, RED, at(t, cs + 0.05, 0.25)), GREEN, ok)
        for m in range(4):
            g = ease((t - cs + 0.6 - 0.10 * m) / 0.3)
            q = p + v[m] * g
            if g > 0.05:
                arrow(ov, *(o + d * p), *(o + d * q), a, col, lw=5, head=24, zorder=5 + 0.1 * m)
            p = q
        if t > cs + 0.1:
            glowdot(ov, *(o + d * p), col, a, ms=17, zorder=7)
        lab(ov, 13.1, 1.75, 'tip to tail: land on yellow', a, size=24, color=YELLOW)
    a = parity * al
    lab(ov, 13.4, 4.5, 'every tip\non a lit dot', a, size=26, color=TEAL, linespacing=1.15)
    lab(ov, 2.3, 4.5, '$E_8$', at(t, cue(B, 3, 'E eight is also'), 0.4) * (1 - at(t, c2 - 0.2, 0.4)) * al, size=56, color=GOLD)
    for n, (ta, tb) in ((32, (cue(B, 3, 'make the next'), ca - 0.2)), (128, (ca + 0.55, t0))):
        a = min(at(t, ta, 0.4), 1 - at(t, tb, 0.3)) * al
        lab(ov, 14.2, 4.9, str(n), a, size=60)
        lab(ov, 14.2, 4.05, 'dimensions', a, size=26, color=GREY)


# --------------------------------------------------------------------------------------------------- beat 4: the hole, page by page

AZ = (178, -4, 56, 236)                             # where the pages stand round the spine, in degrees: the plane we begin with, then the three
PAGE = 1.18


def page(k, off, cx, cy, sc=1.25):
    """The page k as a map of the plane, on the drawing of the hole in three dimensions; `off`: how far it still has to come."""
    S = Scene3(rot3(0.0, 0.50), cx, cy, sc)
    az = math.radians(AZ[k])
    n = np.array([math.cos(az), 0, math.sin(az)])
    q = S.project(np.array([(PAGE + off) * n, (2 * PAGE + off) * n, (PAGE + off) * n + [0, PAGE, 0]]))[:, :2]
    s = 1 if n[0] > 0 else -1
    return q[0], s * (q[1] - q[0]), q[2] - q[0]


def hole_ball(ax, x, y, r, t, a, z=3.6):
    """The hole itself, turning."""
    if a <= 0:
        return
    T = Scene3(rot3(1.1 * t, 0.50), x, y, 1.0)
    T.ball(np.zeros(3), r, GOLD, n=20, ambient=0.40)
    T.draw(ax, a, zorder=z)
    for q0 in np.linspace(0, 2 * math.pi, 6)[:-1]:
        m = np.linspace(-1.35, 1.35, 30)
        q = T.project(1.015 * r * np.column_stack([np.cos(m) * math.cos(q0), np.sin(m), np.cos(m) * math.sin(q0)]))
        f = q[:, 2] > 0
        if f.sum() > 1:
            ax.plot(np.where(f, q[:, 0], np.nan), np.where(f, q[:, 1], np.nan), color='#7a4d14', lw=2.2, alpha=0.8 * a, zorder=z + 0.1)


def shrink(B):
    """When both squares go back to their first plane."""
    return cue(B, 5, 'the same way') - 0.15


def resting(ax, t, B):
    """The four planes of E8 where the camera left them, waiting while the hole is built."""
    t1 = dive(B)[1]
    if t <= t1 or t > shrink(B) + 0.65:
        return
    a = lerp(1.0, 0.34, at(t, t1, 0.6)) if t < B.s(5) - 0.2 else lerp(0.34, 1.0, at(t, B.s(5) - 0.2, 0.5))
    ar = 1 - at(t, B.s(5) + 0.1, 0.5)
    away = ease((t - shrink(B)) / 0.6)
    cs = cue(B, 5, 'count the steps')
    st = ease((t - cs + 0.15) / 0.9)
    if st > 0:                                                                                   # the steps out of E8 at the prime two
        th = 2 * math.pi * np.arange(135) / 135 + 0.10 * (t - cs)
        r = (np.abs(np.cos(th)) ** 8 + np.abs(np.sin(th)) ** 8) ** (-1 / 8)
        e = np.column_stack([np.cos(th), np.sin(th)]) * r[:, None]
        p0, p1 = CL + 2.75 * e, CL + (2.75 + 0.42 * st + 0.05 * np.sin(4 * t + 7 * th))[:, None] * e
        b = st * (1 - away)
        ax.add_collection(LineCollection(np.stack([p0, p1], 1), colors=WHITE, linewidths=1.2, alpha=0.5 * b, zorder=1))
        ax.scatter(p1[:, 0], p1[:, 1], s=34, color=WHITE, alpha=b, lw=0, zorder=1.1)
        lab(ax, CL[0], 1.30, 'one dot for each step', b, size=26)
        lab(ax, CL[0], 0.78, 'at the prime two: 135', b, size=22, color=GREY)
    for k in range(4):
        x, y = corner(k, CL)
        x, y = x + (away * SLIDE[k][0] if k else 0), y + (away * SLIDE[k][1] if k else 0)
        A, b = flat(x, y, LH), a * (1 - away if k else 1.0)
        if b > 0:
            sheet(ax, A, b)
            grid5(ax, A, b)
            v = np.array(PASS[ORDER.index(k)], float) * 0.54
            ax.plot([x, x + v[0]], [y, y + v[1]], color=GOLD, lw=5.7, alpha=b * ar, zorder=4, solid_capstyle='round')
            ax.plot([x + v[0]], [y + v[1]], 'o', ms=11.6, color=GOLD, alpha=b * ar, mec='none', zorder=5)


def built(ax, t, B):
    """Beat 4: time and a line of space, then three pages to turn in; at the end the pages are laid flat, as a square of four."""
    if t < B.s(4) + 0.1 or t > shrink(B) + 0.65:
        return
    c0, cl = cue(B, 4, 'Start with'), cue(B, 4, 'one line of')
    ca = [c0, cue(B, 4, 'Add a plane'), cue(B, 4, 'Another'), cue(B, 4, 'A third')]
    dims = [(4, cue(B, 4, 'four dim')), (6, cue(B, 4, 'six')), (8, cue(B, 4, 'eight'))]
    a = at(t, B.s(4) + 0.1, 0.5)
    q = ease((t - B.e(4) + 0.75) / 1.0)                                                          # laid flat
    away = ease((t - shrink(B)) / 0.6)
    cx, cy = CR[0], CR[1] - 0.2 * (1 - q)
    u = np.array([[cx, cx], [cy - 1.75, cy + 1.75]])
    ax.plot(u[0], u[1], color=STILL, lw=4, alpha=a * (1 - q), zorder=3.04, solid_capstyle='round')
    hole_ball(ax, cx, cy, lerp(0.62 - 0.12 * at(t, ca[1], 0.8), 0.36, q), t, a, z=lerp(3.6, 8, q))
    for m in range(3):                                                                           # space dragged round it, until its planes say how
        b = a * (1 - at(t, ca[1] - 0.3, 0.6))
        w = np.linspace(0, 1.5, 30) + 2 * math.pi * m / 3 + 1.8 * t
        if b > 0:
            ax.plot(cx + 0.95 * np.cos(w), cy + 0.46 * np.sin(w), color=GOLD, lw=2.2, alpha=0.75 * b, zorder=3.9 if math.sin(1.8 * t + 2 * math.pi * m / 3 + 0.75) < 0 else 3.5)
    for k in range(4):
        g = ease((t - ca[k] + 0.15) / 0.8)
        if g <= 0:
            continue
        P, F = page(k, 1.2 * (1 - g), cx, cy), flat(*corner(k, CR), LH)
        A = tuple(p + (f - p) * q for p, f in zip(P, F))
        A = (A[0] + away * np.array(RSLIDE[k]), A[1], A[2])
        b, z = a * g * (1 - away if k else 1.0), 3 + math.sin(math.radians(AZ[k])) if q < 0.5 else 3
        if b <= 0:
            continue
        sheet(ax, A, b, col=PCOL[k], lw=2.6, fc=mix(PCOL[k], FILL, q), fa=lerp(0.20, 1.0, q), z=z)
        if k:
            turner(ax, A, b, PCOL[k], hand(k, t), z=z + 0.2)
        else:
            timed(ax, A, b, line=at(t, cl - 0.1, 0.5), z=z + 0.2)
    w = a * (1 - at(t, ca[1] - 0.05, 0.4))
    P = page(0, 0.0, cx, cy)
    lab(ax, *(on(P, 0, 1) + [0, 0.35]), 'time', w * at(t, cue(B, 4, 'time'), 0.4), size=28, color=GREEN)
    lab(ax, *(on(P, 0, -1) - [0, 0.40]), 'one line of space', w * at(t, cl, 0.4), size=28)
    for i, (n, tt) in enumerate(dims):
        b = min(at(t, tt - 0.1, 0.35), 1 - (at(t, dims[i + 1][1] - 0.4, 0.3) if i < 2 else at(t, shrink(B), 0.4))) * a
        lab(ax, cx, 1.35, f'{n} dimensions', b, size=32, color=YELLOW)
    lab(ax, cx, 0.72, 'schematic', a * at(t, dims[0][1], 0.6) * (1 - q), size=20, color=GREY)
    lab(ax, CR[0], 8.45, 'Myers and Perry, 1986', a * at(t, B.s(4) + 0.3, 0.5) * (1 - at(t, shrink(B), 0.5)), size=26, color=GOLD)


# ------------------------------------------------------------------------------------------------ beat 5: one plane at a time, both

ROWY, DX = 1.35, 0.76


def adds(B):
    """For the planes 1, 2, 3: when each slides in, when the counts already there are multiplied, and when its own two counts land, in front and behind."""
    a, b = cue(B, 5, 'Again,') - 0.15, cue(B, 5, 'and again') - 0.05
    return [None, (cue(B, 5, 'Add a plane'), cue(B, 5, 'multiplied') + 1.05, cue(B, 5, 'a new one in front') + 0.1, cue(B, 5, 'a new one behind') + 0.1),
            (a, a + 0.35, a + 0.5, a + 0.5), (b, b + 0.35, b + 0.5, b + 0.5)]


def bead(ax, x, y, s, a, col, r=0.33, size=22, z=9):
    if a <= 0:
        return
    ax.add_patch(mp.Circle((x, y), r, fc=mix(BG, col, 0.22), ec=col, lw=3.0, alpha=a, zorder=z))
    ax.text(x, y - 0.02, s, fontsize=size, color=WHITE, alpha=min(1.0, a), ha='center', va='center', zorder=z + 0.1)


def fan_out(ax, t, B):
    """The working step: a step that ended on a ray of the old plane may now also take any multiple of the new plane's blue ray, and at the prime five there are
    five: nothing, and the ray's four other points. So each count opens into five, and closes up again as p times itself."""
    tm = cue(B, 5, 'multiplied')
    out, back = ease((t - tm + 0.12) / 0.55), ease((t - tm - 0.75) / 0.40)
    a = min(1.0, 5 * out) * (1 - at(t, tm + 1.05, 0.2))
    if a <= 0:
        return
    old, new = flat(*corner(0, CL), LH), flat(*corner(1, CL), LH)
    f = out * (1 - back)
    for n, (sg, col) in enumerate(((-1, BLUE), (1, GOLD))):
        p0 = on(old, 0.71 * sg, 0.72)
        for i, j in ((0, 0),) + BRAY:
            p1 = on(new, S5 * i + 0.075 * sg, S5 * j)
            p = p0 + (p1 - p0) * f
            ax.plot([p0[0], p[0]], [p0[1], p[1]], color=col, lw=2.0, alpha=0.75 * a, zorder=9)
            glowdot(ax, *p, col, a, ms=11, r=2, zorder=9.5)


def counting(ax, t, B):
    """Beat 5: the same move on both sides. A tile slides in: every count is multiplied by p, and a new first and a new last land on its two rays. A page slides
    in: the hole can turn in it. The row grows from its middle, so a count keeps its place and only changes its name."""
    if t < shrink(B) + 0.65 or t > B.s(6) + 0.05:
        return
    T, cr, cs = adds(B), cue(B, 5, 'two rays'), cue(B, 5, 'two steps')
    hit = [0.0] + [pulse(t, x[1] - 0.10, 0.9 if k == 0 else 0.5) for k, x in enumerate(T[1:])]
    here = 1 + sum(t >= x[0] + 0.45 for x in T[1:])                                              # planes in place
    for k in range(4):
        g = 1.0 if k == 0 else ease((t - T[k][0]) / 0.7)
        if g <= 0:
            continue
        up = sum(t >= T[q][1] + 0.12 for q in range(k + 1, 4))                                   # how often this plane's counts have been multiplied
        big = sum(hit[k + 1:])
        x, y = corner(k, CL)
        A = flat(x + (1 - g) * SLIDE[k][0], y + (1 - g) * SLIDE[k][1], LH)
        lit = at(t, cr - 0.1, 0.6) if k == 0 else 1.0
        sheet(ax, A, g, col=mix(EDGE, PCOL[k], lit), lw=2.4)
        grid5(ax, A, g, lit)
        two_rays(ax, A, g * lit, grow=ease((t - cr + 0.1) / 0.8) if k == 0 else 1.0)
        for sg, col, e, t0 in ((-1, BLUE, up, cs - 0.1 if k == 0 else T[k][2] - 0.1), (1, GOLD, up + 2 * k, cs + 0.15 if k == 0 else T[k][3] - 0.1)):
            s = at(t, t0, 0.3)
            count(ax, A, sg, NAME[e], s, size=27 + 9 * big + 8 * pulse(t, t0, 0.6))
            f = ease((t - t0 - 0.25) / 0.6)                                                      # a copy goes down to its place in the row
            p0, p1 = on(A, sg * 0.71, 0.72), np.array([CL[0] + sg * (k + 0.5) * DX, ROWY])
            bead(ax, *(p0 + (p1 - p0) * f), NAME[e], min(1.0, 4 * f), col, r=0.33 + 0.05 * big)
        x, y = corner(k, CR)                                                                     # the hole's side
        R = flat(x + (1 - g) * RSLIDE[k][0], y + (1 - g) * RSLIDE[k][1], LH)
        sheet(ax, R, g, col=PCOL[k], lw=2.6)
        if k:
            turner(ax, R, g, PCOL[k], hand(k, t))
        else:
            timed(ax, R, g)
        h = pulse(t, T[k][0] + 0.45, 0.9) if k else pulse(t, cue(B, 5, 'One plane'), 1.0)
        halo(ax, A, PCOL[k], h, 1.0)
        halo(ax, R, PCOL[k], h, 1.0)
    fan_out(ax, t, B)
    hole_ball(ax, *CR, 0.36, t, 1.0, z=8)
    lab(ax, 8.0, ROWY, r'$\times\, p$', min(1.0, 1.7 * sum(hit)), size=42, color=YELLOW)
    lab(ax, CL[0], 2.03, 'the steps, sorted by ray', at(t, cs + 0.3, 0.5), size=22, color=GREY)
    lab(ax, 8.0, 0.72, 'rays drawn at the prime five, where they wrap round', at(t, cue(B, 5, 'One plane') - 0.1, 0.4) * (1 - at(t, B.e(5) - 0.35, 0.35)), size=22, color=GREY)
    a = at(t, shrink(B) + 0.65, 0.3)
    lab(ax, CR[0], ROWY, f'{2 * here} dimensions', a, size=30 + 5 * sum(pulse(t, x[0] + 0.4, 0.6) for x in T[1:]), color=YELLOW)
    lab(ax, CL[0], 8.45, '$E_8$' if here == 4 else 'planes of $E_8$', a, size=28, color=GOLD)
    lab(ax, CR[0], 8.45, "Myers and Perry's hole", a, size=26, color=GOLD)


# --------------------------------------------------------------------------------------------------------------- beat 6: the fold

XP = (13.65, 9.88, 6.12, 2.35)                      # where the planes stand in a row: the one we began with last
RX = 1.6
UP = 0.16                                           # the arcs ride a little higher than half circles, to clear the counts


def fold(ax, t, B):
    """Beat 6: the four planes stand on the mirror, each with its two rays reaching down to its two counts; the fold brings the two together."""
    if t < B.s(6) + 0.05 or t > cue(B, 7, 'the two horizons') + 0.8:
        return
    c, cf, cm = B.s(6) + 0.05, cue(B, 6, 'fold the row'), cue(B, 6, 'Every pair')
    c1, c2 = cue(B, 6, 'First meets'), cue(B, 6, 'the two rays')
    g = ease((t - c) / 1.2)
    u = ease((t - cf - 0.05) / max(1.0, c1 + 0.30 - cf))
    sp = ease((t - cm + 0.35) / 1.1)
    half = at(t, B.s(7), 0.5)
    gone = 1 - at(t, cue(B, 7, 'the two horizons') - 0.1, 0.5)
    m = at(t, c + 0.5, 0.7) * (1 - at(t, cm - 0.2, 0.5))
    if m > 0:
        glow(ax, [8, 8], [ROWY - 0.7, ROWY - 0.7 + 7.0 * ease((t - c - 0.5) / 0.8)], YELLOW, m, lw=2.6, zorder=1)
        lab(ax, 8, 8.4, "Turok's swap: large for small", m, size=28, color=YELLOW)
    for k in range(4):                                                                           # the hole steps aside
        A = flat(corner(k, CR)[0] + 5.5 * g, corner(k, CR)[1], LH)
        b = 1 - at(t, c, 0.6)
        if b > 0:
            sheet(ax, A, b, col=PCOL[k], lw=2.6)
            turner(ax, A, b, PCOL[k], hand(k, t)) if k else timed(ax, A, b)
    if g < 1:
        hole_ball(ax, CR[0] + 5.5 * g, CR[1], 0.36, t, 1 - at(t, c, 0.6), z=8)
    lab(ax, CL[0], 8.45, '$E_8$', 1 - at(t, c, 0.4), size=28, color=GOLD)
    th = math.pi * u
    for k in range(4):
        d = (k + 0.5) * RX
        hit = pulse(t, c2 + 0.05, 1.0) if k == 3 else pulse(t, c2 + 0.65 + 0.28 * (2 - k), 0.8)
        cx, dx, r = lerp(CL[0], 8.0, g), lerp(DX, RX, g), lerp(0.33, 0.44, g)
        x, y = corner(k, CL)
        x, y, h = lerp(x, 8.0, g), lerp(y, ROWY + d + UP, g), lerp(LH, 0.52, g)
        x += 0.42 * ease(2 * u - 1) * (k == 0)                                                   # it makes room for the count that lands beside it
        x, y, h = lerp(x, XP[k], sp), lerp(y, 5.1, sp), lerp(h, 1.62, sp)
        arc = at(t, c + 0.85, 0.5) * (1 - at(t, cm - 0.35, 0.4))
        if arc > 0:                                                                              # the plane's two rays, drawn out to its two counts
            q = np.linspace(math.pi / 2, math.pi, 50)
            ax.plot(8 + d * np.cos(q), ROWY + (d + UP) * np.sin(q), color=BLUE, lw=3 + 4 * hit, alpha=(0.65 + 0.35 * hit) * arc, zorder=4)
            q = np.linspace(math.pi / 2, th, 60)
            z = 0.10 * (1 if th > math.pi / 2 else 0) * min(1.0, abs(th - math.pi / 2))
            ax.plot(8 + (d + z) * np.cos(q), ROWY + (d + UP + z) * np.sin(q), color=GOLD, lw=3 + 4 * hit, alpha=(0.65 + 0.35 * hit) * arc, zorder=4.1)
        A = flat(x, y, h)
        sheet(ax, A, 1.0, col=PCOL[k], lw=2.4, z=5)
        grid5(ax, A, max(1 - at(t, c + 0.2, 0.5), sp), 1.0, z=5.2)
        two_rays(ax, A, 1.0, lw=lerp(3.4, 2.8, g), z=5.3)
        halo(ax, A, PCOL[k], hit, 1.0)
        nm = 1 - at(t, c, 0.4)
        count(ax, A, -1, NAME[3 - k], nm)
        count(ax, A, 1, NAME[3 + k], nm)
        pb = np.array([cx - (k + 0.5) * dx, ROWY])
        pg = np.array([cx + (k + 0.5) * dx, ROWY]) if u <= 0 else np.array([8 + d * math.cos(th), ROWY + (d + UP) * math.sin(th) + 1.10 * max(0.0, 2 * u - 1)])
        pb, pg = pb + (np.array([XP[k] - 0.66, 2.55]) - pb) * sp, pg + (np.array([XP[k] + 0.66, 2.55]) - pg) * sp
        give = 1 + 0.15 * math.sin(2.6 * (t - cm - 0.9) + 0.5 * k) * at(t, cm + 0.9, 0.5) * (1 - half)      # a fixed product: what one gains the other gives up
        fs = lerp(22, 28, g)
        bead(ax, *pb, NAME[3 - k], gone * (1 - half), BLUE, r * give, fs * give)
        bead(ax, *pg, NAME[3 + k], gone * (1 - half), GOLD, r / give, fs / give, z=9.5)
        bead(ax, *pb, HNAME[3 - k], gone * half, BLUE, r + 0.08, 26)
        bead(ax, *pg, HNAME[3 + k], gone * half, GOLD, r + 0.08, 26, z=9.5)
        lab(ax, XP[k], 2.53, r'$\times$', at(t, cm + 0.35, 0.4) * (1 - half), size=30)
        lab(ax, XP[k], 1.50, '$= p^6$', at(t, cue(B, 6, 'the same number') - 0.1 + 0.08 * (3 - k), 0.4) * (1 - half), size=36, color=YELLOW)


# ------------------------------------------------------------------------------------------------------------ beat 7: four holes

RM, RS = 0.82, 0.22                                 # the radius of the swap's circle and of one step (one power of p) on the scale of powers


def rings(ax, x, y, j, a, t, sw=0.0, s=1.0, hot=0.0, dim=1.0):
    """The hole of the pair j steps from the middle, from above, radii on a scale of powers: outer horizon gold, inner blue, and the circle the swap turns
    them over, the same for all four. `sw`: how far the swap has gone."""
    if a <= 0:
        return
    d = RS * j * math.cos(math.pi * sw)
    ro, ri = s * (RM + abs(d)), s * (RM - abs(d))
    ax.add_patch(mp.Circle((x, y), ro, fc=GOLD, ec='none', alpha=0.13 * a * dim, zorder=2.5))
    ax.add_patch(mp.Circle((x, y), ri, fc='#05070b', ec='none', alpha=a * dim, zorder=2.6))
    if ro - ri > 0.06:                                                                           # space dragged round between the horizons
        for m in range(5):
            f = np.linspace(0, 1, 26)
            q = 2 * math.pi * m / 5 + 1.2 * t + 1.5 * f
            r = ro + (ri - ro) * f
            ax.plot(x + r * np.cos(q), y + r * np.sin(q), color=WHITE, lw=1.6, alpha=0.30 * a * dim, zorder=2.7)
    q = np.linspace(0, 2 * math.pi, 121)
    ax.plot(x + s * RM * np.cos(q), y + s * RM * np.sin(q), color=YELLOW, lw=1.8 + 2.2 * hot, ls=(0, (3, 3)) if j and hot < 0.5 else '-', alpha=(0.8 if j else 1.0) * a * dim, zorder=2.9)
    if j:
        A, B_ = s * (RM + d), s * (RM - d)                                                       # ring A began outside, ring B inside
        f = 0.5 - 0.5 * math.cos(math.pi * sw)
        for r, c0, c1, ph in ((A, GOLD, BLUE, 0.6), (B_, BLUE, GOLD, 0.6 + math.pi)):
            glow(ax, x + r * np.cos(q), y + r * np.sin(q), mix(c0, c1, f), a * dim, lw=3.2, r=2, zorder=3)
            if 0 < sw < 1:
                glowdot(ax, x + r * math.cos(ph), y + r * math.sin(ph), WHITE, a * dim, ms=9, r=2, zorder=4)
    else:
        glow(ax, x + s * RM * np.cos(q), y + s * RM * np.sin(q), mix(GOLD, YELLOW, 0.4), a * dim, lw=3.6, r=2, zorder=3)


def four_holes(ax, t, B):
    """Beat 7: on each plane, half its two counts are two horizons; three pairs are zooms; the plane we began with is the cold one."""
    c1 = cue(B, 7, 'the two horizons')
    if t < c1 - 0.1 or t > B.s(8) + 0.05:
        return
    cs, c3 = cue(B, 7, 'and the swap'), cue(B, 7, 'Three pairs')
    cr, cq = cue(B, 7, 'one ray'), cue(B, 7, 'the other sq')
    cl, cu, ch, cc, cd = cue(B, 7, 'The last is'), cue(B, 7, 'Measured by'), cue(B, 7, 'at one half'), cue(B, 7, 'perfectly cold'), cue(B, 7, "It doesn't")
    sw, zm = ease((t - cs - 0.25) / 1.4), at(t, c3 - 0.1, 0.7)
    u = breathe(t, B)
    last = at(t, cl, 0.5) * (1 - at(t, cd - 0.25, 0.4))
    for k in range(4):
        x, y, A = XP[k], 5.1, flat(XP[k], 5.1, 1.62)
        dim = 1 - 0.65 * last if k else 1 - 0.5 * at(t, c3, 0.4) * (1 - at(t, cl - 0.2, 0.4))
        sheet(ax, A, 1.0, col=mix(EDGE, PCOL[k], dim), lw=2.4)
        z = zm if k else at(t, cl + 0.2, 0.6)
        ring = at(t, c1 - 0.05, 0.6)
        grid5(ax, A, 1 - ring, 1.0)
        two_rays(ax, A, max(1 - ring, z) * dim, w=z)
        rings(ax, x, y, k, ring * lerp(1.0, 0.16 if k else 0.9, z), t, sw=sw, s=0.55 + 0.45 * ring, hot=pulse(t, cs + 0.1, 1.7) if k else 0.0, dim=dim)
        stretch(ax, x, y, 1.62, z * dim, k, u if k else 0.0, PCOL[k])
        halo(ax, A, WHITE, pulse(t, cue(B, 7, 'the plane we'), 1.3) if k == 0 else 0, 1.0)
        nm = at(t, c1 + 0.2, 0.5)
        lab(ax, x - 0.72, 2.55, HNAME[3 - k], nm * dim, size=36, color=BLUE)
        lab(ax, x + 0.72, 2.55, HNAME[3 + k], nm * dim, size=36, color=GOLD)
        if k:
            lab(ax, x, 1.5, f'zoom by {("$p$", "$p^2$", "$p^3$")[k - 1]}', at(t, c3 + 0.3 + 0.1 * (3 - k), 0.4) * dim, size=28, color=mix(PCOL[k], WHITE, 0.25))
        else:
            lab(ax, x, 7.42, r'$\frac{1}{2}$ of $p^3$', at(t, cu + 0.1, 0.4), size=36 + 10 * pulse(t, ch, 1.0), color=YELLOW)
            lab(ax, x, 1.5, 'cold: no zoom', at(t, cc - 0.1, 0.4), size=28, color=BLUE)
    b = 1 - at(t, cs + 0.1, 0.4)
    lab(ax, XP[3], 7.42, 'outer horizon', b * at(t, c1 + 0.1, 0.4), size=26, color=GOLD)
    lab(ax, XP[2], 7.42, 'inner horizon', b * at(t, c1 + 0.4, 0.4), size=26, color=BLUE)
    lab(ax, 6.12, 7.42, 'the swap turns each over the same circle', at(t, cs + 0.3, 0.4) * (1 - at(t, c3 - 0.2, 0.4)), size=26, color=YELLOW)
    q = 1 - at(t, cl - 0.2, 0.3)
    lab(ax, 4.2, 7.42, 'outer: the stretch', q * at(t, cr - 0.1, 0.4), size=26, color=GOLD)
    lab(ax, 8.4, 7.42, 'inner: the squeeze', q * at(t, cq - 0.1, 0.4), size=26, color=BLUE)
    lab(ax, 8, 0.72, 'radii on a scale of powers; the stretch is drawn smaller than it is', at(t, c1 + 0.8, 0.6), size=22, color=GREY)


def breathe(t, B):
    """How far the three zooms have gone: out when the voice says so, then out and back."""
    cl, cr = cue(B, 7, 'The last is'), cue(B, 7, 'one ray')
    return ease((t - cr + 0.15) / 1.2) if t < cl else 0.5 + 0.5 * math.cos(1.9 * (t - cl))


# ------------------------------------------------------------------------------------------------- beats 8 and 9: three and three

def match(ax, t, B):
    """Beat 8: E8's planes go back to their square, three moving and one still; the hole is built beside them in step."""
    if t < B.s(8) + 0.05 or t > B.s(9) + 0.1:
        return
    c, c1, c2 = B.s(8) + 0.05, cue(B, 8, 'one plane stands'), cue(B, 8, 'and every plane')
    c3, c4, c5 = cue(B, 8, 'The hole grows'), cue(B, 8, 'brings one that turns'), cue(B, 8, 'both have three')
    raw = min(1.0, max(0.0, (t - c) / 1.5))
    add = [c3 + 0.25] + [c4 - 1.0 + 0.55 * k for k in range(3)]
    C = (lerp(8.0, CL[0], at(t, c3 - 0.75, 1.0)), CL[1])                                         # in the middle until the hole comes in beside it
    for k in range(4):
        X = corner(k, C)
        x, y, h = lerp(XP[k], X[0], ease(1.7 * raw - 0.7)), lerp(5.1, X[1], ease(1.7 * raw)), lerp(1.62, LH, ease(raw))
        A = flat(x, y, h)
        three = pulse(t, c5 + 0.12 * k, 1.1) if k else 0.0
        sheet(ax, A, 1.0, col=PCOL[k], lw=2.6)
        two_rays(ax, A, 1.0, w=1.0)
        stretch(ax, x, y, h, 1.0, k, breathe(t, B) if k else 0.0, PCOL[k])
        halo(ax, A, PCOL[k] if k else WHITE, (pulse(t, c2 + 0.1 + 0.4 * (k - 1), 0.9) if k else pulse(t, c1, 1.1)) + pulse(t, add[k] + 0.3, 0.9) + three, 1.0)
        g = ease((t - add[k]) / 0.7)
        if g > 0:
            x, y = corner(k, CR)
            A = flat(x + (1 - g) * RSLIDE[k][0], y + (1 - g) * RSLIDE[k][1], LH)
            sheet(ax, A, g, col=PCOL[k], lw=2.6)
            turner(ax, A, g, PCOL[k], hand(k, t)) if k else timed(ax, A, g)
            halo(ax, A, PCOL[k] if k else WHITE, pulse(t, add[k] + 0.3, 0.9) + three, 1.0)
    hole_ball(ax, *CR, 0.36, t, at(t, add[0], 0.6), z=8)
    lab(ax, C[0], 8.45, '$E_8$', at(t, c + 1.0, 0.4), size=28, color=GOLD)
    lab(ax, CR[0], 8.45, "Myers and Perry's hole", at(t, add[0], 0.5), size=26, color=GOLD)
    q = at(t, c5 - 0.1, 0.4)
    for x, s in ((CL[0], '3 move'), (CR[0], '3 turn')):
        lab(ax, x, 1.25, s, q, size=38 + 10 * pulse(t, c5, 1.0))
    lab(ax, C[0], 1.25, 'one stands still', (1 - at(t, c5 - 0.4, 0.3)) * at(t, c1, 0.4), size=26, color=STILL)
    lab(ax, CR[0], 1.25, 'one stands still', (1 - at(t, c5 - 0.4, 0.3)) * at(t, add[0] + 0.4, 0.4), size=26, color=STILL)


def tick(ax, x, y, s, a, f):
    if a > 0 and f > 0:
        px, py = partial([x - s, x - 0.25 * s, x + s], [y, y - 0.7 * s, y + 0.8 * s], f)
        glow(ax, px, py, GREEN, a, lw=5, r=2, zorder=11)


def sixteen(ax, t, B):
    """Beat 9: thirty-two dimensions on both sides; what is proved about each, and that nothing yet joins them."""
    if t < B.s(9) + 0.1 or t > B.s(10) + 0.8:
        return
    end = 1 - at(t, B.s(10) + 0.05, 0.5)
    c1, c3 = B.s(9) + 0.3, cue(B, 9, 'all but one')
    u = ease((t - B.s(9) - 0.1) / 1.2)
    sm, big, h1 = 0.73, 1.50, 0.655
    j = 0
    for Q in range(4):
        f = 1.0 if Q == 0 else at(t, B.s(9) + 0.95 + 0.2 * Q, 0.4)
        for k in range(4):
            first = Q == 0 and k == 0
            hit = 0.0 if first else pulse(t, c3 + 0.03 * j, 0.9)
            kk = k if k else 0 if Q == 0 else Q
            for side, C in enumerate((CL, CR)):
                qx, qy = C[0] + big * (1, -1, 1, -1)[Q], C[1] + big * (-1, -1, 1, 1)[Q]
                x, y, h = qx + sm * SQ[k][0], qy + sm * SQ[k][1], h1
                if Q == 0:
                    x0, y0 = corner(k, C)
                    x, y, h = lerp(x0, x, u), lerp(y0, y, u), lerp(LH, h1, u)
                A = flat(x, y, h)
                sheet(ax, A, f * end, col=mix(mix(EDGE, PCOL[kk], 0.8), WHITE, 0.6 * hit), lw=1.8 + 3 * hit)
                if side == 0:
                    two_rays(ax, A, 0.8 * f * end, w=1.0, lw=1.8)
                    stretch(ax, x, y, h, f * end, 0 if first else k if u < 0.5 and Q == 0 else j, breathe(t, B) if not first else 0.0, PCOL[kk], step=0.30 if u < 0.5 and Q == 0 else 0.07)
                elif first:
                    timed(ax, A, end, lw=2.2)
                else:
                    turner(ax, A, f * end, PCOL[kk], hand(k, t) if Q == 0 else (1.45 - 0.05 * j) * t, lw=3.0)
            j += 1
    b = 1 - u
    if b > 0:
        hole_ball(ax, *CR, 0.36 * b + 0.01, t, b, z=8)
    lab(ax, CL[0], 8.45, 'four $E_8$, glued', end * at(t, c1, 0.5), size=26, color=GOLD)
    lab(ax, CR[0], 8.45, 'the hole in 32 dimensions', end * at(t, c1, 0.5), size=26, color=GOLD)
    cs = cue(B, 9, 'is not.')
    for x, s in ((CL[0], '15 move'), (CR[0], '15 turn')):
        lab(ax, x, 1.72, s, end * at(t, c3, 0.4), size=34 + 8 * pulse(t, c3, 1.2))
    ct, cp, ce = cue(B, 9, 'The count is'), cue(B, 9, 'and the pairing'), cue(B, 9, 'that these holes')
    for x, s, tt in ((2.55, 'the count', ct), (5.65, 'the pairing', cp), (11.55, "Einstein's equations", ce)):
        a = end * at(t, tt, 0.4)
        lab(ax, x, 0.85, s, a, size=26, color=GREEN)
        tick(ax, x + 0.105 * len(s) + 0.42, 0.88, 0.18, a, at(t, tt + 0.35, 0.35))
    cm = cue(B, 9, 'A map')
    a = end * at(t, cm, 0.4)
    for sg in (1, -1):
        arrow(ax, 8.0, 5.2, 8.0 + sg * 0.72 * at(t, cm, 0.5), 5.2, a * (0.75 + 0.25 * math.sin(4 * t)), RED, lw=3, head=22, zorder=6)
    lab(ax, 8.0, 5.75, 'a map?', a, size=26, color=RED)
    lab(ax, 8.0, 4.65, 'open', end * at(t, cs, 0.35), size=28, color=RED)


# ------------------------------------------------------------------------------------------------------------- beat 10: the likeness

def quark(ax, t, B):
    """Beat 10: a plane looked at three times a turn is found in three places; three thirds close, two do not."""
    if t < B.s(10) or t > B.s(11) + 0.7:
        return
    a = at(t, B.s(10) + 0.1, 0.5) * (1 - at(t, B.s(11), 0.6))
    c0, c1 = cue(B, 10, 'three times a turn'), cue(B, 10, 'you find it')
    cf, c3, c3b, c2 = cue(B, 10, 'The strong'), cue(B, 10, 'the colours of three'), cue(B, 10, 'can cancel, in'), cue(B, 10, 'Those of two')
    slide = at(t, cf - 0.4, 0.9)
    cx, R = lerp(8.0, 4.3, slide), 2.35
    g = ease((t - B.s(10) - 0.05) / 1.0)
    x, y, h = lerp(CR[0] + 2.23, cx, g), lerp(CR[1] - 0.77, 4.85, g), lerp(0.655, 3.05, g)
    ax.add_patch(mp.Rectangle((x - h, y - h), 2 * h, 2 * h, fc=FILL, ec=TEAL, lw=2.4, alpha=a, zorder=2))
    r = lerp(0.47, R, g)
    q = np.linspace(0, 2 * math.pi, 160)
    ax.plot(x + r * np.cos(q), y + r * np.sin(q), color=TEAL, lw=2.6, alpha=0.9 * a, zorder=3)
    n = max(0.0, (t - c0) / 0.85)                                                                # looks: one every third of a turn; it never stops
    th = math.pi / 2 + (t - c0) / 0.85 * OM
    tail = np.linspace(th - 0.9, th, 24)
    ax.add_patch(mp.Polygon(np.vstack([[x, y], np.column_stack([x + r * np.cos(tail), y + r * np.sin(tail)])]), closed=True, fc=TEAL, alpha=0.28 * a, lw=0, zorder=3))
    ax.plot([x, x + r * math.cos(th)], [y, y + r * math.sin(th)], color=WHITE, lw=4, alpha=0.75 * a, zorder=5, solid_capstyle='round')
    for k in range(3):
        if n < k:
            continue
        hot = math.exp(-((n - k) % 3) * 0.85 / 0.30)
        ph = math.pi / 2 + k * OM
        px, py = x + r * math.cos(ph), y + r * math.sin(ph)
        ax.plot([x, px], [y, py], color=YELLOW, lw=3 + 6 * hot, alpha=(0.40 + 0.60 * hot) * a, zorder=4.5, solid_capstyle='round')
        glowdot(ax, px, py, YELLOW, a, ms=16 + 10 * hot, zorder=6)
        o = ((0.62, 0.02), (-0.45, -0.32), (0.45, -0.32))[k]
        lab(ax, px + o[0], py + o[1], ('0', r'$\frac{1}{3}$', r'$\frac{2}{3}$')[k], a * at(t, c1 + 0.1 * k, 0.4), size=(30, 38, 38)[k], color=YELLOW)
    r3 = 1.15

    def arc(cx, cy, k, f, al):
        if f > 0 and al > 0:
            p = math.pi / 2 + k * OM + np.linspace(0.05, 0.05 + (OM - 0.10) * f, 40)
            ax.plot(cx + r3 * np.cos(p), cy + r3 * np.sin(p), color=YELLOW, lw=11, alpha=al, zorder=6, solid_capstyle='butt')
    top, low = (11.0, 6.35), (11.0, 3.15)
    b = a * at(t, cf, 0.5)
    ax.add_patch(mp.Circle(top, r3, fc='none', ec=DIM, lw=1.6, alpha=b, zorder=3))
    for k in range(3):
        arc(*top, k, at(t, cf + 0.2, 0.7) if k == 0 else at(t, c3 + 0.15 + 0.32 * (k - 1), 0.35), a * (1 - 0.88 * at(t, c3b + 0.35, 0.7)))
    glow(ax, top[0] + r3 * np.cos(q), top[1] + r3 * np.sin(q), WHITE, a * pulse(t, c3b, 0.9), lw=6, zorder=7)
    lab(ax, top[0] + 1.55, top[1], 'a quark:\none third', b * (1 - at(t, c3 - 0.2, 0.3)), size=28, ha='left', linespacing=1.15)
    lab(ax, top[0] + 1.55, top[1], 'three: back\nto nothing', a * at(t, c3b - 0.05, 0.4), size=28, ha='left', linespacing=1.15)
    b2 = a * at(t, c2 - 0.35, 0.4)
    ax.add_patch(mp.Circle(low, r3, fc='none', ec=DIM, lw=1.6, alpha=b2, zorder=3))
    for k in range(2):
        arc(*low, k, at(t, c2 - 0.2 + 0.25 * k, 0.4), a)
    p = math.pi / 2 + 2 * OM + np.linspace(0.1, OM - 0.1, 30)
    if b2 > 0:
        ax.plot(low[0] + r3 * np.cos(p), low[1] + r3 * np.sin(p), color=RED, lw=4, ls=(0, (2, 2.0)), alpha=b2 * (0.6 + 0.4 * math.sin(4.5 * t)), zorder=6)
    lab(ax, low[0] + 1.55, low[1], 'two: never', a * at(t, c2 + 0.2, 0.4), size=28, ha='left')
    lab(ax, 8.0, 0.98, 'a likeness, not a theorem', a * at(t, cue(B, 10, 'a likeness'), 0.4), size=30, color=YELLOW)


# ----------------------------------------------------------------------------------------------------------------- beat 11: one minus

def swept(ax, u, a, R=3.0):
    """The two rays of light of one flat plane, turned about time until they make the whole cone."""
    yaw = 0.35
    S = Scene3(rot3(yaw, 0.30 * ease(u)), CX, CY, 1.0)
    if a > 0:
        for base in (yaw, yaw + math.pi):
            ph = np.linspace(base - math.pi / 2 * u, base + math.pi / 2 * u, 31)
            hh, pp = np.meshgrid(np.linspace(0.02, R, 14), ph, indexing='ij')
            for s in (1, -1):
                if u > 0.02:
                    S.surface(hh * np.cos(pp), s * hh, hh * np.sin(pp), GREEN, a=0.30, spec=0.15)
        S.draw(ax, a=a, zorder=3)
        for base in (yaw, yaw + math.pi):
            for s in (1, -1):
                q = S.project(np.array([[0, 0, 0], [R * math.cos(base), s * R, R * math.sin(base)]]))
                ax.plot(q[:, 0], q[:, 1], color=mix(YELLOW, GREEN, u), lw=2.6, alpha=a * (1 - 0.8 * u), zorder=3.5)
                ph = np.linspace(base - math.pi / 2 * u, base + math.pi / 2 * u, 60)
                q = S.project(np.column_stack([R * np.cos(ph), np.full_like(ph, s * R), R * np.sin(ph)]))
                ax.plot(q[:, 0], q[:, 1], color=GREEN, lw=2.6, alpha=a * min(1.0, 4 * u), zorder=4)
        glowdot(ax, CX, CY, WHITE, a, ms=9, zorder=5)
    return S


def last(ax, t, B):
    """Beat 11: the plane that stands still holds time; its rays sweep out the shared cone; seven pluses and one minus."""
    if t < B.s(11) - 0.05:
        return
    c1, c2, c3, c4 = cue(B, 11, 'is the one with'), cue(B, 11, 'Seven'), cue(B, 11, 'against one'), cue(B, 11, 'one minus')
    end = 1 - at(t, B.e(11) - 0.40, 0.45)
    a = at(t, B.s(11) + 0.05, 0.5)
    g = ease((t - c1 + 0.25) / 1.1)                                                              # the still plane comes to the middle and grows
    for k in (1, 2, 3):
        b = a * (1 - min(1.0, 1.4 * g))
        if b > 0:
            A = flat(8 + LS * SQ[k][0] + 2.5 * g * (SQ[k][0] - SQ[0][0]), CY + LS * SQ[k][1] + 2.0 * g * (SQ[k][1] - SQ[0][1]), LH)
            sheet(ax, A, b, col=PCOL[k], lw=2.6)
            turner(ax, A, b, PCOL[k], hand(k, t))
    x, y = lerp(8 + LS * SQ[0][0], CX, g), lerp(CY + LS * SQ[0][1], CY, g)
    h = lerp(LH, 3.0 / 0.80, g)
    sw = ease((t - c2 + 0.15) / 1.5)
    if sw <= 0:
        sheet(ax, flat(x, y, lerp(LH, 3.4, g)), a * (1 - g), col=STILL, lw=2.6)
        timed(ax, flat(x, y, h), a)
        lab(ax, x + 0.25, y + 0.82 * h + 0.32, 'time', at(t, cue(B, 11, 'time in it') - 0.1, 0.4) * a, size=30, color=GREEN)
        return
    done = at(t, c2 + 1.3, 0.3)
    S = swept(ax, sw, 1 - done)
    if done > 0:                                                                                 # it sways once, and is at rest again at the cut
        S = cone(ax, a=done, yaw=0.35 + 0.42 * pulse(t, c2 + 1.6, B.e(11) - c2 - 1.7))
    P = fan(S, end * at(t, c2, 0.3), ax, 7 * min(1.0, max(0.0, (t - c2 + 0.05) / 1.1)), r=2.75)
    for i, q in enumerate(P):
        v = np.array([q[0] - CX, (q[1] - CY)])
        n = v / max(0.3, np.hypot(*v))
        lab(ax, q[0] + 0.42 * n[0], q[1] + 0.42 * n[1], '+', end * at(t, c2 + 0.25 + 0.13 * i, 0.3), size=44, color=WHITE)
    up = S.project(np.array([[0, -3.0, 0], [0, 3.0, 0]]))
    arrow(ax, up[0, 0], up[0, 1], up[1, 0], up[1, 1] + 0.1, end, color=GREEN, lw=3.0, head=20, zorder=6)
    f = at(t, c3, 0.4)
    k = pulse(t, c4 - 0.1, 1.5)
    lab(ax, CX + 0.66, up[1, 1] - 0.05, '−', end * f, size=64 + 46 * k, color=mix(GREEN, YELLOW, max(k, at(t, c4 - 0.1, 0.4))))
    lab(ax, CX + 5.4, CY + 0.10, 'seven of space', end * at(t, c2 + 0.5, 0.5), size=26)
    lab(ax, CX + 5.4, CY + 3.05, 'one of time', end * f, size=26, color=GREEN)


# -------------------------------------------------------------------------------------------------------------------------- the frame

def draw(fig, t, B):
    fractal(fig, t, B)
    ax = cam(fig, zorder=1)
    for scene in (room, diagram, packets, resting, built, counting, fold, four_holes, match, sixteen, quark, last):
        scene(ax, t, B)
    top = cam(fig, zorder=9)
    heading(top, TITLE, min(at(t, 0.8, 0.8), 1 - at(t, B.e(0) - 0.4, 0.6)))
