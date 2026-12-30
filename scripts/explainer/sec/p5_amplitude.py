"""Building up through the amplituhedron: how to add all the ways particles can scatter without adding them. A sum over the cuts of a shape does not depend on the cut,
because every inner wall is counted twice with opposite signs. The viewer should come away having seen it happen: the light of a triangle runs to plus infinity on one side
of a wall, its neighbour's to minus infinity at the same rate, and when they are added the wall goes out; only the outline still burns. Before that, a smaller case of the
same thing (Penrose's lenses at the corners turn every ray upside down whichever way the pentagon is cut); after it, what the shape becomes for more particles, and what one
of its walls is in space and time.

Claims:
- a pentagon has five cuts into triangles; each is a branching of five particles, kept in order (the screen says so), one through each side, with three lines meeting in each
  triangle; in the simplest theory (Tr phi^3, tree level) the rule is to add the five -> classical; `Vendor/Whole/Dec25/PositiveGeometry/Amplituhedron.lean:583 Tri` (the
  triangulations), `PenroseLenses.lean` docstring; listed here (`fan`)
- Penrose compared gravity with lenses -> Penrose 1966, read in `Dec25/PenroseFocusing/Lens.lean` (docstring), whose `flight` and `lens` are the bench drawn
- a lens of power two less the number of triangles at each corner, one unit apart: every ray comes back upside down after one round, for every cut -> `PenroseLenses.lean
  tri_bench` (Conway and Coxeter's friezes, read as optics); the rays drawn are computed from the two matrices, for whole cuts; between two cuts the powers slide and the
  rays do not come back
- five equal lenses can do it: at the power 2 - golden ratio, whose focal length is the golden ratio squared, in units of the gap -> `golden_bench`, `golden_power`; Penrose's
  tiles multiply by that number at each inflation -> `inflate_focal`. One other power does it too, the golden ratio squared itself (focal length its inverse): the mirror image
  of the first under sqrt 5 -> -sqrt 5; computed, not said
- the heights of two rays at the corners are five arrows in order, every ordered pair spanning a positive area; neighbours span one unit -> `tri_minor_pos`, `Tri.dt_succ`;
  every whole-number point of the positive Grassmannian Gr(2, n) with unit neighbours is one cut -> `exists_unique_tri`; between two cuts the arrows drawn stay in order
  (checked: the smallest area on the way is 1)
- the light of a triangle is <abc>^2 / (<Yab><Ybc><Yca>) -> `Amplituhedron.lean triForm`; positive inside, without limit at the three sides, negative just beyond them
  -> computed on the whole picture
- on the wall between two triangles the two lights run to opposite infinities and their sum stays finite: the pole on the diagonal cancels -> `form_flip`; the curves are the
  two functions along the road drawn; "at the same rate": the residues are opposite, which is what `form_flip` cancels
- the sum over a cut is the same for every cut -> `Tri.form_eq`; what is drawn while the walls flip is summed over the cut that is drawn (the five sums agree to 1e-11)
- the amplituhedron, one shape with its walls and no diagrams to add, is Arkani-Hamed and Trnka's (arXiv:1312.2007); that its form is the scattering of gluons (planar N = 4
  Yang-Mills) is their proposal and is not in the project -> said so; `Amplituhedron.lean`, "Not here". That the pieces of the sum tile the m = 4 tree shape has since been
  proved by Even-Zohar, Lakrec and Tessler (arXiv 2112.02703), and by them with Parisi, Sherman-Bennett and Williams (arXiv 2310.17727): known, not in the project, not said
- proved: the polygon -> `Tri.form_eq`; inside the tree shape (without loops: the screen says so), for any number of particles and every k, m = 4, no wall bracket is negative,
  and in the interior each is positive ->
  `bracket_four_nonneg`, `bracket_four_cyclic_nonneg`, `bracket_four_pos`; also that every point of it is a plane of the right dimension (`finrank_of_mem`), not said
- the solid drawn is the case of six particles and k = 1: the hull of six points of the closed moment curve in four dimensions (positive data: its six ordered minors are 9),
  whose nine facets are exactly the nine pairs of neighbours (i i+1)(j j+1) -> classical (Gale), computed; the nine bars are the brackets of the point drawn
- the five cuts of the pentagon, joined by flips, form a ring -> computed; the charts are the clusters of the Grassmannian's coordinate ring, and for pairs they are the cuts ->
  `Dec26/GrassmannCluster/Friezes.lean fan_diagonals_one` (the first chart is a fan), Scott 2006
- three numbers an arrow: this is Gr(3, n), n arrows; the gluons of the beat before live on Gr(4, n), and the voice no longer calls the arrows particles (there six give 14
  charts, seven 833, and eight already never close: `gr48_elliptic_E7` with Scott's theorem; the first two counted by the same flipping)
- 50 charts for six arrows, 833 for seven, 25,080 for eight -> counted here by flipping until nothing new comes (`flips`), as Fomin and Zelevinsky's counts for D4,
  E6, E8; the patterns -> `Triality.lean gr36_star` (D4), `GrassmannE8.lean gr47_typeE6` (Gr(4, 7), the same as Gr(3, 7)), `gr38_typeE8`; at nine the flips never end ->
  `gr39_elliptic_E8` with Scott's theorem that Gr(3, 9) is of infinite type (classical); drawn: the first 30,000
- the clouds are the graphs of charts and flips, placed by the slowest modes of spreading along the flips -> computed (`settle`)
- two neighbouring corners (twistors) make an event, and neighbouring events share a ray of light -> Penrose, Hodges; `PenroseLightCone.lean tw`; the bracket of two pairs is
  the interval between the two events -> `bracket_eq_interval`; it vanishes exactly when one light ray joins them -> `bracket_eq_zero_iff`; for positive data it never does ->
  `positive_never_light` (real twistors, signature (2, 2): two times). The point inside the solid decides the picture: seen from it the six corners are six twistors, and its
  bracket with the wall is the bracket of four of them, so the interval between the two events drawn, d^2 - h^2, is that bracket times one constant, and is nought when the
  point is on the wall -> computed (`wall_value`; the projection checked to 1e-6). The six events themselves are an exact ring of light rays, but with one time and two
  directions of space: schematic, and the screen says so
- the answer blows up on these walls: that the poles of the planar tree amplitude lie on them is known (Hodges, arXiv 0905.1473; Arkani-Hamed and Trnka) and not in the
  project; proved here is only that such a wall is a light ray -> `bracket_eq_zero_iff`
- "Penrose had wanted to start from that": rays first, points after -> twistor theory, 1967, the next chapter
27 December: the triangle's "light" is called its glow, because light here is a ray.
"""
import collections, itertools, random
from engine import cue as word_at
from kit import *
import p4_join as J

TITLE = 'Building up through the amplituhedron'
BEATS = [
    ("Five. And physics wants every one of them. Send a particle in through each side: every triangle is a place where three lines meet, so every "
     "cut is a way for the five to scatter, and in the simplest theory, the rule is to add them all."),
    ("So look for something that doesn't care how we cut. Penrose compared gravity with lenses. Put one at each corner. One triangle there, and it "
     "gathers light; two, it does nothing; three, it spreads it. Once round, every ray comes back upside down. Cut it another way: it still does.", 0.6),
    ("Five equal lenses can do it too: let their focal length be the golden ratio squared, the number Penrose's tiles multiply by.", 0.2),
    ("Now two rays at once. Their heights at the corners make five arrows, each further round than the last. That's what positive means here. And "
     "the five cuts are the whole-number points of that space, the positive Grassmannian, with neighbours spanning one square.", 0.2),
    "Something else doesn't care. Give a triangle a glow of its own. At each side it burns without limit, and just beyond, it's "
    "negative.",
    ("Put the next triangle beside it. At the wall between them, one runs to plus infinity and the other to minus infinity, at the same rate. "
     "Add them, and the wall goes out.", 0.3),
    ("Add the third, and only the outside burns. Now cut it any way you like: the glow stays the same. The inner walls were never part of the "
     "answer. Only the shape is.", 0.5),
    "That is the idea of the amplituhedron, by Nima Arkani-Hamed and Jaroslav Trnka: one shape, its outer walls, and no diagrams to add. That "
    "its glow is how gluons scatter is their proposal. Proved here: the polygon, and that inside the shape, for any number of particles, no wall "
    "changes sign.",
    ("And it builds up. The five cuts, one flip apart, close into a ring. Give each arrow three numbers instead of two, and the cuts become "
     "charts. Six arrows: fifty, in the pattern D four. Seven: eight hundred and thirty-three, E six. Eight: twenty-five thousand and eighty, E eight. "
     "At nine, it never closes.", 0.6),
    ("And what is a wall, out in space and time? Two neighbouring corners make an event, and each event is joined to the next by light. Take two "
     "that aren't neighbours. Inside the shape, no light ray joins them. On the wall, one does.", 0.2),
    ("So the answer blows up exactly where one ray of light joins two events. Penrose had wanted to start from that all along: rays first, points "
     "after.", 0.5),
]


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.12) / d)


def between(t, t0, t1, d=0.5):
    return by(t, t0, d) * (1 - by(t, t1, d))


CREAM = mix(GOLD, WHITE, 0.62)
FIVE = [GOLD, mix(GOLD, PINK, 0.55), PURPLE, mix(PURPLE, BLUE, 0.6), BLUE]           # the five corners, in order
CELL = '#1c2a3f'


# ------------------------------------------------------------------------------------------------------- the cuts of a pentagon

def corner(k, c, r):
    """Corner k of the pentagon (0 at the top, going round to the left), as a complex number."""
    return c + r * np.exp(1j * (math.pi / 2 + 2 * math.pi * k / 5))


def fan(k):
    """The cut whose two diagonals leave the corner k: its triangles."""
    return [(k, (k + 1) % 5, (k + 2) % 5), (k, (k + 2) % 5, (k + 3) % 5), (k, (k + 3) % 5, (k + 4) % 5)]


def counts(k):
    """How many triangles meet at each corner (PenroseLenses.lean `Tri.count`)."""
    return np.array([sum(j in T for T in fan(k)) for j in range(5)], float)


RING = [0, 2, 4, 1, 3]                                              # the five cuts, each one flip from the next


def cut(ax, c, r, k, f=0.0, a=1.0, fill=1.0, tree=0.0, legs=0.0, flow=None, lw=2.6, outline=GOLD, zorder=3, lit=None, dots=True, diag=1.0):
    """The pentagon with the cut `fan(k)`, a share f of the way through the flip to `fan(k + 2)`; `tree` draws the branching that crosses it, `legs` its five outer lines."""
    if a <= 0:
        return
    P = np.array([corner(j, c, r) for j in range(5)])
    C = np.append(P, P[0])
    if fill:
        ax.add_patch(mp.Polygon(np.column_stack([P.real, P.imag]), closed=True, fc=CELL, ec='none', alpha=fill * a, zorder=zorder - 1))
    if lit:
        for T, col, al in lit:
            q = P[list(T)]
            ax.add_patch(mp.Polygon(np.column_stack([q.real, q.imag]), closed=True, fc=col, ec='none', alpha=al * a, zorder=zorder - 0.5))
    f = ease(f)
    k2 = (k + 2) % 5
    d1 = (P[k], P[k2])
    d2 = (P[k] + (P[(k + 4) % 5] - P[k]) * f, P[(k + 3) % 5] + (P[k2] - P[(k + 3) % 5]) * f)
    for p, q in (d1, d2):
        m = (p + q) / 2
        p, q = m + (p - m) * diag, m + (q - m) * diag
        ax.plot([p.real, q.real], [p.imag, q.imag], color=YELLOW if 0 < f < 1 and p is not d1[0] else WHITE, lw=lw * 0.85, alpha=a * 0.9 * min(1, diag * 3), zorder=zorder)
    if outline:
        glow(ax, C.real, C.imag, outline, a, lw=lw, r=2 if lw > 2 else 1, zorder=zorder + 0.1)
    if dots:
        ax.plot(P.real, P.imag, 'o', ms=9 if r > 2 else max(3.5, 4 * r), color=WHITE, alpha=a, mec='none', zorder=zorder + 2)
    if tree > 0:
        T0, T1 = fan(k), fan(k2)
        T = T0 if f < 0.5 else T1
        other = T1 if f < 0.5 else T0
        key = lambda x: tuple(sorted(x))
        cen = {key(x): P[list(x)].mean() for x in T}
        moved = [key(x) for x in T if key(x) not in [key(y) for y in other]]
        mid, g = np.mean([cen[x] for x in moved]), ease(abs(2 * f - 1))
        for x in moved:
            cen[x] = mid + (cen[x] - mid) * g
        for x, y in itertools.combinations(cen, 2):
            if len(set(x) & set(y)) == 2:
                ax.plot([cen[x].real, cen[y].real], [cen[x].imag, cen[y].imag], color=TEAL, lw=lw * 1.5, alpha=a * tree, zorder=zorder + 1, solid_capstyle='round')
        for i in range(5):
            s_ = {i, (i + 1) % 5}
            x = next(x for x in cen if s_ <= set(x))
            m = (P[i] + P[(i + 1) % 5]) / 2
            e = c + (m - c) * (1 + 0.62 * legs)
            ax.plot([cen[x].real, e.real], [cen[x].imag, e.imag], color=TEAL, lw=lw * 1.5, alpha=a * tree, zorder=zorder + 1, solid_capstyle='round')
            if flow is not None:
                u = (flow * 0.55 + 0.2 * i) % 1.0
                q = e + (cen[x] - e) * u
                glowdot(ax, q.real, q.imag, WHITE, a * tree * min(1, 5 * u, 5 * (1 - u)), ms=8, r=2, zorder=zorder + 3)
        for x in cen:
            ax.plot([cen[x].real], [cen[x].imag], 'o', ms=max(3.0, 3.3 * r), color=TEAL, alpha=a * tree, mec='none', zorder=zorder + 2)


def opening(ax, t, B):
    if t > B.s(1) + 1.2:
        return
    if t < 0.62:
        J.pentagon(ax)
        return
    c_send, c_tri, c_cut, c_add = (cue(B, 0, f) for f in ('Send a particle', 'every triangle', 'so every cut', 'and in the simplest'))
    go = ease((t - 0.65) / 1.0)
    c, r = complex(lerp(J.CX, 4.55, go), lerp(J.CY, 4.55, go)), lerp(3.1, 2.55, go)
    gone = by(t, B.s(1), 0.8)
    n = max(0.0, (t - c_cut + 0.2) / 0.85)                          # flips, one after another
    i, f = int(n), ease((n - int(n) - 0.25) / 0.6)
    if n >= 5:
        i, f = 5, 0.0
    k = RING[i % 5]
    dg = ease((t - 0.75) / 0.7)
    lit = [(T, TEAL, 0.38 * between(t, c_tri + 0.35 * q, c_tri + 0.35 * q + 0.8, 0.3)) for q, T in enumerate(fan(0))]
    if t < B.s(1):
        cut(ax, c, r, k, f, 1.0, tree=by(t, c_send, 0.8), legs=by(t, c_send, 0.8), flow=t, lit=lit, fill=go, diag=dg)
    txt(ax, 0.6, 7.72, 'five particles, kept in order', by(t, c_send + 0.2, 0.6) * (1 - by(t, B.s(1) - 0.3, 0.5)), size=22, color=TEAL)
    # the five, in a ring: neighbours are one flip apart
    cc = complex(11.75, 4.55)
    for q in range(5):
        w = ease((t - 0.8 - 0.13 * q) / 0.55) * (1 - gone)
        if w <= 0:
            continue
        p = corner(q, cc, 2.55)
        on = 1.0 if (int(n + 0.5) % 5 == q and 0 < n < 5.4) else between(t, 1.75 + 0.3 * q, 2.05 + 0.3 * q, 0.25) if t < c_tri else 0.0
        al = by(t, c_add, 0.6)
        start = c + (p - c) * ease_out(w)
        cut(ax, start, lerp(0.5, 1.0, w) * 0.98, RING[q], 0, w, tree=by(t, c_send + 0.3, 0.8), legs=0.35, lw=2.0 + 1.0 * on + 0.8 * al, outline=mix(GOLD, YELLOW, on), zorder=4)
    pl = by(t, c_add, 0.5) * (1 - gone)
    if pl > 0:
        for q in range(5):
            m = (corner(q, cc, 2.55) + corner(q + 1, cc, 2.55)) / 2
            m = cc + (m - cc) * 0.93
            for dx, dy in ((0.16, 0), (0, 0.16)):
                ax.plot([m.real - dx, m.real + dx], [m.imag - dy, m.imag + dy], color=WHITE, lw=4, alpha=pl * by(t, c_add + 0.12 * q, 0.3), zorder=9, solid_capstyle='round')


# --------------------------------------------------------------------------------------------------------- Penrose's lenses

X0, GAP_, SH = 2.55, 2.28, 0.62


def bench_ray(a, x, u):
    """A ray (height, slope) through the five lenses of power 2 - a[j] with a unit of empty space after each (PenroseLenses.lean `bench`): heights at the places 0..5."""
    H = [x]
    for j in range(5):
        u = u - (2 - a[j]) * x
        x = x + u
        H.append(x)
    return np.array(H), u


def lens(ax, x, y, p, h, a, color=BLUE, zorder=3):
    """A thin lens seen from the side: thick in the middle if it gathers, thin in the middle if it spreads, a plain pane if it does nothing."""
    s = np.linspace(-1, 1, 40)
    w = 0.055 + (0.24 * p * (1 - s * s) if p >= 0 else 0.24 * -p * s * s)
    X = np.concatenate([x - w, (x + w)[::-1]])
    Y = np.concatenate([y + h * s, (y + h * s)[::-1]])
    ax.fill(X, Y, color=color, alpha=0.36 * a, lw=0, zorder=zorder)
    ax.plot(np.append(X, X[0]), np.append(Y, Y[0]), color=color, lw=2, alpha=0.95 * a, zorder=zorder)


def arrows_of(k):
    """The five arrows of a cut (`Tri.vec`): (1, 0) and (0, 1) at the ends, and at a new corner the sum of the two it is put between."""
    E = {tuple(sorted(p)) for T in fan(k) for p in itertools.combinations(T, 2)}
    v = {0: np.array([1, 0]), 4: np.array([0, 1])}

    def put(i, j):
        m = [q for q in range(i + 1, j) if (i, q) in E and (q, j) in E]
        if m:
            v[m[0]] = v[i] + v[j]
            put(i, m[0])
            put(m[0], j)
    put(0, 4)
    return np.array([v[j] for j in range(5)], float)


def lenses(ax, t, B):
    """Beats 1 to 3."""
    if t < B.s(1) or t > B.s(4) + 0.8:
        return
    c_pen, c_put, c_one, c_two, c_three, c_round, c_up, c_cut2 = (cue(B, 1, f) for f in (
        'Penrose compared', 'Put one', 'One triangle there', 'two, it does', 'three, it spreads', 'Once round', 'upside down', 'Cut it another'))
    c_eq, c_foc, c_tile = (cue(B, 2, f) for f in ('Five equal', 'their focal', "the number Penrose's"))
    c_both, c_h, c_arr, c_each, c_pos, c_whole, c_gr, c_nb = (cue(B, 3, f) for f in (
        'Now two rays', 'Their heights', 'make five arrows', 'each further', 'what positive', 'And the five cuts', 'the positive Grass', 'with neighbours'))
    out = 1 - by(t, B.s(4) - 0.1, 0.7)
    # which cut, and how far through a flip
    seq = [(c_cut2, 0), (c_cut2 + 1.35, 1)]
    i, f = 0, 0.0
    for t0, q in seq:
        if t > t0:
            i, f = q, min(1.0, (t - t0) / 1.0)
    if t > c_whole - 0.1:
        n = max(0.0, (t - c_whole) / 1.05)
        i, f = 2 + int(n), min(1.0, max(0.0, (n - int(n)) / 0.72))
        if i >= 6:
            i, f = 6, 0.0
    elif t > B.s(3) - 0.6:
        i, f = 2, 0.0
    elif t < c_put:                                                # one cut after another, while the voice asks
        n = min(4.999, max(0.0, (t - B.s(1) - 0.3) / 0.95))
        i, f = int(n), min(1.0, max(0.0, (n - int(n)) / 0.7))
        if t > B.s(1) + 0.3 + 5 * 0.95:
            i, f = 0, 0.0
    k0, k1 = RING[i % 5], RING[(i + 1) % 5]
    a_ = counts(k0) + (counts(k1) - counts(k0)) * ease(f)
    eq = by(t, c_eq, 1.0) * (1 - by(t, B.s(3) - 0.5, 0.9))
    a_ = a_ + (PHI - a_) * eq
    th = ease((t - B.s(3) + 0.2) / 1.0)                            # beat 3: the bench goes down, the plane of arrows comes up
    # the pentagon, up and small
    go = ease((t - B.s(1) + 0.05) / 1.3)
    big = 1 - ease((t - c_put - 1.2) / 1.1)
    pc = complex(lerp(lerp(8.0, 4.55, 1 - go), 3.1, th), lerp(lerp(7.05, 4.55, big), 6.2, th))
    pr = lerp(lerp(1.32, 2.55, big), 1.75, th)
    kin = lambda j, n_: int(round(counts(k0)[j])) == n_
    lit = []
    for t0, t1, n_ in ((c_one, c_two, 1), (c_two, c_three, 2), (c_three, c_round, 3)):
        w = between(t, t0, t1, 0.35)
        if w > 0:
            j = next(j for j in range(5) if kin(j, n_))
            lit += [(T, YELLOW, 0.42 * w) for T in fan(k0) if j in T]
    cut(ax, pc, pr, k0, f, out, lit=lit, diag=1 - eq, lw=2.6, tree=(1 - by(t, B.s(1) + 0.1, 0.6)) * out, legs=1.0)
    # the lenses leave the corners for the bench
    y = lerp(3.05, 2.0, th)
    sh = lerp(SH, 0.40, th)
    hl = lerp(1.95, 1.2, th)
    drop = ease((t - c_put - 0.9) / 1.4)
    show = by(t, c_put, 0.8) * out
    xs = X0 + GAP_ * np.arange(6)
    ax.plot([xs[0] - 1.3, xs[0] - 1.3 + (xs[5] - xs[0] + 2.6) * drop], [y - 0.55 * th, y - 0.55 * th], color=DIM, lw=1.6, alpha=show, zorder=1)
    for j in range(6):
        p = corner(j, pc, pr)
        q = complex(xs[j], y)
        z = p + (q - p) * drop
        al = show if j < 5 else show * 0.0
        pw = 2 - a_[j % 5]
        hot = 0.0
        for t0, t1, n_ in ((c_one, c_two, 1), (c_two, c_three, 2), (c_three, c_round, 3)):
            if kin(j % 5, n_):
                hot = max(hot, between(t, t0, t1, 0.35))
        if j < 5:
            lens(ax, z.real, z.imag, pw, lerp(0.55, hl, drop), al, color=mix(BLUE, YELLOW, hot))
            if drop > 0.9:
                ax.plot([z.real], [y - hl - 0.32], 'o', ms=9, color=FIVE[j], alpha=show * (drop - 0.9) * 10, mec='none', zorder=4)
            glowdot(ax, p.real, p.imag, FIVE[j], show, ms=9 + 7 * hot, zorder=7)
            if hot > 0 and drop > 0.95 and 2 - a_[j] == round(2 - a_[j]):          # what this one lens does to three level rays
                for h0 in (0.95, 0.0, -0.95):
                    s0, s1 = xs[j] - 0.95, xs[j] + 0.95
                    ax.plot([s0, xs[j], s1], [y + h0, y + h0, y + h0 * (1 - pw * 0.95 / GAP_)], color=YELLOW, lw=2.6, alpha=hot * show, zorder=6)
                    u_ = (0.9 * t) % 1.0
                    bx = s0 + (s1 - s0) * u_
                    ax.plot([bx], [np.interp(bx, [s0, xs[j], s1], [y + h0, y + h0, y + h0 * (1 - pw * 0.95 / GAP_)])], 'o', ms=8, color=WHITE, alpha=hot * show, mec='none', zorder=7)
    # the rays
    many = by(t, c_round - 0.3, 0.3) * (1 - by(t, B.s(3) - 0.2, 0.6)) * out
    run = ease((t - c_round + 0.3) / (c_up - c_round + 0.6))
    xx = np.concatenate([[xs[0] - 1.3], xs, [xs[5] + 1.3]])
    if many > 0:
        for h, col in zip((1.0, 0.5, -0.5, -1.0), (GOLD, CREAM, mix(BLUE, WHITE, 0.6), BLUE)):
            H, u = bench_ray(a_, h, 0.0)
            yy = np.concatenate([[h], H, [H[-1] + u * 0.57]])
            px, py = partial(xx, y + sh * 1.35 * yy, run)
            glow(ax, px, py, col, many, lw=3.0, r=2, zorder=5)
            if run < 1:
                glowdot(ax, px[-1], py[-1], col, many, ms=9, r=2, zorder=6)
            else:                                                    # light keeps running along it
                bx = xx[0] + (xx[-1] - xx[0]) * ((0.22 * t) % 1.0)
                glowdot(ax, bx, np.interp(bx, xx, y + sh * 1.35 * yy), WHITE, many, ms=7, r=2, zorder=6)
        up = by(t, c_up, 0.5) * many * (1 - by(t, c_foc - 0.2, 0.5))
        for x_, s_ in ((xs[0] - 1.45, 1), (xs[5] + 1.45, -1)):
            arrow(ax, x_, y - s_ * 0.95 * sh * 1.35, x_, y + s_ * 1.0 * sh * 1.35, up if x_ > 8 else many * (1 - by(t, c_foc - 0.2, 0.5)), color=WHITE, lw=5, head=26, zorder=7)
    # the focal length of one of the five equal lenses
    fo = by(t, c_foc, 0.7) * (1 - by(t, B.s(3) - 0.4, 0.6))
    if fo > 0:
        L = PHI ** 2 * GAP_ * ease((t - c_foc + 0.1) / 1.0)
        for h in (1.0, -1.0):
            ax.plot([xs[0], xs[0] + L], [y + sh * 1.35 * h, y + sh * 1.35 * h * (1 - L / (PHI ** 2 * GAP_))], color=YELLOW, lw=2.2, ls=(0, (5, 4)), alpha=fo, zorder=6)
        yb = y - hl - 0.78
        ax.plot([xs[0], xs[0] + L], [yb, yb], color=YELLOW, lw=5, alpha=fo, zorder=6, solid_capstyle='butt')
        glowdot(ax, xs[0] + PHI ** 2 * GAP_, y, YELLOW, fo * ease((t - c_foc - 0.8) / 0.4), ms=12, zorder=8)
        txt(ax, xs[0] + PHI ** 2 * GAP_ + 0.3, yb, 'golden ratio, squared', fo * by(t, cue(B, 2, 'the golden ratio')), size=26, color=YELLOW)
        tl = by(t, c_tile, 0.6) * (1 - by(t, B.s(3) - 0.4, 0.6))
        if tl > 0:
            from sec.p5_fold import put_between
            put_between(ax, 1, ease((t - c_tile - 0.35) / 0.9), complex(12.9, 7.0), 1.9, tl, edge=2.6)
    two_rays(ax, t, B, dict(a=a_, k0=k0, k1=k1, f=f, xs=xs, xx=xx, y=y, sh=sh, th=th, out=out, c_h=c_h, c_arr=c_arr, c_each=c_each, c_pos=c_pos, c_whole=c_whole,
                            c_gr=c_gr, c_nb=c_nb, c_both=c_both))


def two_rays(ax, t, B, s):
    """Beat 3: two rays, five pairs of heights, five arrows in order."""
    if t < s['c_both'] - 0.4:
        return
    a = by(t, s['c_both'], 0.6) * s['out']
    v = arrows_of(s['k0']) + (arrows_of(s['k1']) - arrows_of(s['k0'])) * ease(s['f'])
    run = ease((t - s['c_both'] + 0.2) / 1.6)
    ends = []
    for q, col in ((0, GOLD), (1, BLUE)):                           # the ray that has the heights v[:, q] at the lenses
        h0, u0 = v[0, q], v[0, q] + v[4, q]                          # its slope before the first lens
        H, u = bench_ray(s['a'], h0, u0)
        settled = s['f'] in (0.0, 1.0) or s['f'] <= 0
        yy = np.concatenate([[h0 - 0.57 * u0], H, [H[-1] + 0.57 * u]])
        px, py = partial(s['xx'], s['y'] - 0.55 + s['sh'] * yy * 0.95, run)
        glow(ax, px, py, col, a, lw=2.8, r=2, zorder=5)
        ends.append(H)
    O, un = complex(8.5, 4.25), 1.22
    pa = by(t, s['c_h'], 0.8) * s['out']
    if pa <= 0:
        return
    for i in range(0, 5):
        for j in range(0, 4):
            ax.plot([O.real + un * i], [O.imag + un * j], 'o', ms=4.5, color=GREY, alpha=0.65 * pa, mec='none', zorder=2)
    ax.plot([O.real, O.real + un * 4.4], [O.imag] * 2, color=GOLD, lw=2, alpha=0.7 * pa, zorder=2)
    ax.plot([O.real] * 2, [O.imag, O.imag + un * 3.4], color=BLUE, lw=2, alpha=0.7 * pa, zorder=2)
    fly = lambda j: ease((t - s['c_h'] - 0.12 * j) / 1.1)
    for j in range(5):
        tip = O + un * complex(v[j, 0], v[j, 1])
        w = fly(j)
        for q, col in ((0, GOLD), (1, BLUE)):                       # the two heights at lens j travel to the two axes
            p0 = complex(s['xs'][j], s['y'] - 0.55 + s['sh'] * 0.95 * ends[q][j])
            p1 = O + un * (complex(v[j, 0], 0) if q == 0 else complex(0, v[j, 1]))
            if t < s['c_arr'] + 1.2:
                z = p0 + (p1 - p0) * w
                glowdot(ax, z.real, z.imag, col, pa * (1 - by(t, s['c_arr'] + 0.5, 0.5)), ms=9, r=2, zorder=8)
            glowdot(ax, p0.real, p0.imag, col, pa * 0.9, ms=7, r=1, zorder=7)
        g = ease((t - s['c_arr'] - 0.1 * j) / 0.6)
        if g > 0:
            e = O + (tip - O) * g
            on = between(t, s['c_each'] + 0.33 * j, s['c_each'] + 0.33 * j + 0.5, 0.25)
            arrow(ax, O.real, O.imag, e.real, e.imag, s['out'], color=FIVE[j], lw=4.2 + 3.5 * on, head=26 + 8 * on, zorder=6)
            glowdot(ax, tip.real, tip.imag, FIVE[j], s['out'] * g, ms=9 + 6 * on, zorder=7)
    sw = ease((t - s['c_each'] + 0.1) / 1.7)                         # the sweep, always the same way round
    ang = np.arctan2(v[:, 1], v[:, 0])
    if sw > 0:
        q = np.linspace(0, sw * math.pi / 2, 60)
        al = s['out'] * (1 - by(t, s['c_whole'], 0.6))
        ax.plot(O.real + 0.62 * np.cos(q), O.imag + 0.62 * np.sin(q), color=WHITE, lw=3, alpha=al, zorder=8)
        arrow(ax, O.real + 0.62 * math.cos(q[-1] - 0.05), O.imag + 0.62 * math.sin(q[-1] - 0.05), O.real + 0.62 * math.cos(q[-1] + 0.06), O.imag + 0.62 * math.sin(q[-1] + 0.06), al, lw=3, head=20, zorder=8)
        txt(ax, 15.3, O.imag - 0.45, 'always further round', al * by(t, s['c_pos'], 0.5), size=26, color=WHITE, ha='right')
    nb = by(t, s['c_nb'], 0.4) * s['out']
    if nb > 0:                                                       # neighbours span one square's worth of area
        n = min(3, int(max(0.0, (t - s['c_nb']) / 0.42)))
        A, C = v[n], v[n + 1]
        q = np.array([[0, 0], A, A + C, C]) * un + np.array([O.real, O.imag])
        ax.add_patch(mp.Polygon(q, closed=True, fc=GREEN, ec=GREEN, lw=2, alpha=0.45 * nb, zorder=5))
    txt(ax, 15.3, O.imag - 0.45, 'the positive Grassmannian', s['out'] * by(t, s['c_gr'], 0.5), size=26, color=GREEN, ha='right')


# --------------------------------------------------------------------------------------------------------- the light of a shape

NX, NY = 640, 360
GX, GY = np.meshgrid((np.arange(NX) + 0.5) * 16 / NX, (np.arange(NY) + 0.5) * 9 / NY)


def side(p, q, X, Y):
    """The bracket <Y p q>: twice the area of the triangle Y p q, with its sign."""
    return (p.real - X) * (q.imag - Y) - (p.imag - Y) * (q.real - X)


def tri_light(p, q, r, X, Y):
    """The light of a triangle at the place (X, Y): <pqr>^2 / (<Ypq><Yqr><Yrp>) (Amplituhedron.lean `triForm`)."""
    ar = side(q, r, p.real, p.imag)
    d = side(p, q, X, Y) * side(q, r, X, Y) * side(r, p, X, Y)
    return ar * ar / np.where(np.abs(d) < 1e-12, 1e-12, d)


WARM = np.array([rgb(BG), rgb(mix(GOLD, BG, 0.45)), rgb(GOLD), rgb(CREAM), [1, 1, 1]])
COOL = np.array([rgb(BG), rgb(mix(BLUE, BG, 0.6)), rgb(BLUE), rgb(mix(BLUE, WHITE, 0.55)), [1, 1, 1]])


def show_light(ax, F, a, v0=2.0, zorder=1):
    """Brightness of a signed amount: warm above zero, cold below, white where it runs away."""
    if a <= 0:
        return
    m = 2 / math.pi * np.arctan(np.abs(F) / v0)
    x = np.array([0, 0.30, 0.62, 0.86, 1.0])
    im = np.empty(F.shape + (4,))
    pos = F > 0
    for q in range(3):
        im[..., q] = np.where(pos, np.interp(m, x, WARM[:, q]), np.interp(m, x, COOL[:, q]))
    im[..., 3] = a
    ax.imshow(im, extent=(0, 16, 0, 9), origin='lower', interpolation='bilinear', zorder=zorder, aspect='auto')
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)


def light(ax, t, B):
    """Beats 4 to 6."""
    if t < B.s(4) or t > B.s(7) + 0.9:
        return
    c_give, c_burn, c_neg = (cue(B, 4, f) for f in ('Give a triangle', 'it burns', 'just beyond'))
    c_next, c_wall, c_plus, c_minus, c_rate, c_add, c_out = (cue(B, 5, f) for f in (
        'Put the next', 'At the wall', 'plus infinity', 'the other to minus', 'at the same rate', 'Add them', 'the wall goes'))
    c_third, c_any, c_same, c_inner, c_only = (cue(B, 6, f) for f in ('Add the third', 'Now cut it', 'the glow stays', 'The inner walls', 'Only the shape'))
    back = ease((t - B.e(5) + 0.4) / 1.2)
    gone = by(t, B.s(7), 0.8)
    cen = complex(lerp(5.35, 8.0, back), lerp(4.5, 4.45, back))
    r = lerp(3.0, 3.1, back)
    P = np.array([corner(j, cen, r) for j in range(5)])
    # the shape itself moves, at the end, and the light goes with it
    mv = by(t, c_only - 0.1, 0.5) * (1 - by(t, B.e(6) - 0.75, 0.7))
    if mv > 0:
        s_ = t - c_only
        P = P + mv * np.array([0.7 * math.sin(2.6 * s_) + 0.25j * math.sin(3.4 * s_), -0.9 * math.sin(2.2 * s_), 0.6j * math.sin(3.0 * s_), 0.7 * math.sin(2.7 * s_), 0.9 * math.sin(2.4 * s_) + 0.4j * math.sin(3.1 * s_)])
    w = [by(t, c_give + 0.2, 0.9) * (1 - by(t, c_next, 0.9)) + ease((t - c_add + 0.1) / (c_out - c_add + 0.7)), by(t, c_next + 0.2, 1.0), ease((t - c_third + 0.1) / 1.4)]
    w[0] = min(1.0, w[0])
    # which cut the sum is taken over: it is computed over the cut that is drawn
    n = max(0.0, (t - c_any + 0.1) / 0.72)
    i, f = min(5, int(n)), ease((n - int(n) - 0.15) / 0.7) if n < 5 else 0.0
    if t < c_give + 0.4:                                            # two more flips while the voice begins
        n0 = min(2.0, max(0.0, (t - B.s(4) - 0.1) / 0.75))
        i, f = 3 + min(1, int(n0)), ease((n0 - min(1, int(n0))) / 0.75)
    k = RING[i % 5]
    if n <= 0:
        F = sum(w[q] * tri_light(*(P[j] for j in T), GX, GY) for q, T in enumerate(fan(0)) if w[q] > 0) if max(w) > 0 else np.zeros_like(GX)
    else:
        F = sum(tri_light(*(P[j] for j in T), GX, GY) for T in fan(k))
    a = 1 - gone
    show_light(ax, F, a)
    # the walls drawn over it
    q0 = by(t, B.s(4), 0.6) * a
    C = np.append(P, P[0])
    ax.plot(C.real, C.imag, color=WHITE, lw=1.8, alpha=0.65 * q0, zorder=4)
    ax.plot(P.real, P.imag, 'o', ms=9, color=WHITE, mec='none', alpha=q0, zorder=6)
    inner = q0 * (1 - by(t, c_inner + 0.3, 0.9))
    k2 = (k + 2) % 5
    d1, d2 = (P[k], P[k2]), (P[k] + (P[(k + 4) % 5] - P[k]) * f, P[(k + 3) % 5] + (P[k2] - P[(k + 3) % 5]) * f)
    for d in (d1, d2):
        ax.plot([d[0].real, d[1].real], [d[0].imag, d[1].imag], color=WHITE, lw=2.2, ls=(0, (5, 4)), alpha=0.95 * inner, zorder=5)
    # beat 4: plus and minus
    T = P[[0, 1, 2]].mean()
    s4 = by(t, c_burn, 0.5) * (1 - by(t, c_next - 0.2, 0.4))
    box = dict(fc=BG, ec='none', pad=5, alpha=0.75)
    txt(ax, T.real, T.imag, 'plus', s4, size=28, color=GOLD, ha='center', zorder=9, bbox=box)
    if s4 > 0:                                                       # a traveller goes out through a side and comes back
        z = T + (P[[0, 2]].mean() + 0.9 - T) * (0.5 - 0.5 * math.cos(1.25 * (t - c_burn)))
        ax.plot([z.real], [z.imag + 0.55], 'o', ms=13, color=WHITE, mec=BG, mew=2, alpha=s4, zorder=10)
    m_ = by(t, c_neg, 0.4) * (1 - by(t, c_next - 0.2, 0.4))
    for z in ((P[0] + P[1]) / 2 + 0.95 * np.exp(1j * math.radians(126)), (P[0] + P[2]) / 2 + 1.0, (P[1] + P[2]) / 2 + 0.95 * np.exp(1j * math.radians(198))):
        txt(ax, z.real, z.imag, 'minus', m_, size=28, color=BLUE, ha='center', zorder=9, bbox=box)
    crossing(ax, t, P, w, by(t, c_wall - 0.5, 0.7) * (1 - by(t, B.e(5) - 0.5, 0.5)), c_wall, c_plus, c_minus, c_add, c_out)


def crossing(ax, t, P, w, a, c_wall, c_plus, c_minus, c_add, c_out):
    """The two lights along a road that crosses the wall between the first two triangles."""
    if a <= 0:
        return
    y = (P[0].imag * 0.42 + P[2].imag * 0.58)
    s = (y - P[2].imag) / (P[0].imag - P[2].imag)
    xw = (P[2] + (P[0] - P[2]) * s).real
    d = np.linspace(-1.15, 1.15, 801)
    x = xw + d
    T1, T2 = fan(0)[0], fan(0)[1]
    f1 = tri_light(*(P[j] for j in T1), x, np.full_like(x, y))
    f2 = tri_light(*(P[j] for j in T2), x, np.full_like(x, y))
    ax.plot([x[0], x[-1]], [y, y], color=WHITE, lw=2.6, alpha=a, zorder=7)
    ax.add_patch(mp.Rectangle((10.05, 0.95), 5.6, 7.2, fc=BG, ec=DIM, lw=1.2, alpha=0.93 * a, zorder=6))
    cx, cy, sx, sy = 12.85, 4.55, 2.25, 0.36
    ax.plot([10.4, 15.3], [cy, cy], color=DIM, lw=1.6, alpha=a, zorder=7)
    ax.plot([cx, cx], [1.25, 7.85], color=WHITE, lw=2.0, ls=(0, (5, 4)), alpha=0.8 * a, zorder=7)
    lim = 3.2
    reach = ease((t - c_wall + 0.2) / (c_minus - c_wall + 0.8))      # how near the wall the curves have been drawn
    near = lerp(1.0, 0.0, reach)
    summed = ease((t - c_add + 0.1) / (c_out - c_add + 0.7))
    for f_, col, al in ((f1, GOLD, 1 - 0.45 * summed), (f2, TEAL, 1 - 0.45 * summed)):
        for sgn in (-1, 1):
            m = (np.sign(d) == sgn) & (np.abs(d) >= near * 1.15) & (np.abs(f_ * sy) < lim)
            if m.sum() > 1:
                glow(ax, cx + sx * d[m], cy + sy * f_[m], col, a * al, lw=3.2, r=1, zorder=8)
    if summed > 0:
        g = f1 + f2
        m = (np.abs(d) <= 1.15 * summed) & (np.abs(d) > 0.004)          # at the wall itself each of the two has no value; the sum runs on through it
        glow(ax, cx + sx * d[m], cy + sy * g[m], WHITE, a, lw=5, r=2, zorder=9)
    txt(ax, 10.45, 7.7, 'one', a * by(t, c_plus - 0.5, 0.4), size=26, color=GOLD, zorder=9)
    txt(ax, 15.25, 7.7, 'the other', a * by(t, c_minus, 0.4), size=26, color=TEAL, ha='right', zorder=9)
    txt(ax, 10.45, 1.4, 'the sum', a * by(t, c_add + 0.4, 0.4), size=26, color=WHITE, zorder=9)
    # a pair of travellers, one from each side, up to the wall and back
    u = max(0.03, abs(math.cos(1.5 * (t - c_wall)))) if t < c_add else 1.0
    for sgn in (-1, 1):
        x_ = xw + sgn * 1.1 * u
        ax.plot([x_], [y], 'o', ms=10, color=WHITE, alpha=a * (1 - summed), mec='none', zorder=8)
        ax.plot([cx + sx * sgn * 1.1 * u], [cy], 'o', ms=10, color=WHITE, alpha=a * (1 - summed), mec='none', zorder=10)
    if summed > 0:
        x_ = -1.1 + 2.2 * ((0.42 * (t - c_add)) % 1.0)
        ax.plot([xw + x_], [y], 'o', ms=12, color=WHITE, alpha=a * summed, mec='none', zorder=9)
        ax.plot([cx + sx * x_], [cy + sy * np.interp(x_, d[np.abs(d) > 0.004], (f1 + f2)[np.abs(d) > 0.004])], 'o', ms=12, color=WHITE, alpha=a * summed, mec='none', zorder=10)


# ------------------------------------------------------------------------------------------- the full shape in its simplest case

N6 = 6
TH6 = math.pi / 2 + 2 * math.pi * np.arange(N6) / N6
SOLID = np.column_stack([np.cos(TH6), np.sin(TH6), np.cos(2 * TH6), np.sin(2 * TH6)])       # six points of the closed moment curve: their hull is the cyclic polytope
PAIRS = [(i, (i + 1) % N6) for i in range(N6)]
WALLS = [(a, b) for a in range(N6) for b in range(a + 1, N6) if (b - a) % N6 not in (1, N6 - 1)]     # two pairs of neighbours with no corner in common
WALLC = [GOLD, PINK, TEAL, BLUE, YELLOW, PURPLE, GREEN, mix(GOLD, RED, 0.5), mix(BLUE, WHITE, 0.4)]


def rot4(a, b):
    M = np.eye(4)
    c, s, d, e = math.cos(a), math.sin(a), math.cos(b), math.sin(b)
    M[0, 0], M[0, 2], M[2, 0], M[2, 2] = c, s, -s, c
    M[1, 1], M[1, 3], M[3, 1], M[3, 3] = d, e, -e, d
    return M


def wall_value(y, w):
    """The bracket <Y i i+1 j j+1> of a point y of four-space with the wall w (Amplituhedron.lean `bracketFour`, one plane). For the pair (6, 1) this order already has
    the sign (-1)^k of `bracket_four_cyclic_nonneg`."""
    (i, i1), (j, j1) = PAIRS[w[0]], PAIRS[w[1]]
    Z = np.column_stack([np.ones(N6), SOLID])
    return np.linalg.det(np.array([np.append(1.0, y), Z[i], Z[i1], Z[j], Z[j1]]))


@lru_cache(maxsize=1)
def wall_scale():
    m = np.array([wall_value(SOLID.mean(0), w) for w in WALLS])
    return m


def hull(p):
    from scipy.spatial import ConvexHull
    try:
        return p[ConvexHull(p).vertices]
    except Exception:
        return p


def draw_solid(ax, c, r, M, a, wall=(), wa=(), edge=1.0, lit_pairs=(), corners=True, zorder=3, colour=None):
    """The solid's shadow: its fifteen edges, and any of its nine walls filled."""
    if a <= 0:
        return None
    q = SOLID @ M.T
    p = np.array([c.real, c.imag]) + r * q[:, :2]
    for w, al in zip(wall, wa):
        if al > 0:
            h = hull(p[list(PAIRS[WALLS[w][0]] + PAIRS[WALLS[w][1]])])
            ax.add_patch(mp.Polygon(h, closed=True, fc=colour or WALLC[w], ec=mix(colour or WALLC[w], WHITE, 0.5), lw=2.5, alpha=min(1.0, 0.42 * al) * a, zorder=zorder - 0.5))
    for i, j in itertools.combinations(range(N6), 2):
        d = 0.5 + 0.5 * math.tanh(q[i, 2] + q[j, 2])
        side_ = (j - i) % N6 in (1, N6 - 1)
        ax.plot(p[[i, j], 0], p[[i, j], 1], color=WHITE if side_ else GREY, lw=(2.6 if side_ else 1.4) * (0.7 + 0.5 * d), alpha=a * edge * (0.45 + 0.5 * d) * (1 if side_ else 0.75), zorder=zorder)
    for (i, col, al) in lit_pairs:
        u, v = PAIRS[i]
        glow(ax, p[[u, v], 0], p[[u, v], 1], col, a * al, lw=6, r=2, zorder=zorder + 1)
    if corners:
        ax.plot(p[:, 0], p[:, 1], 'o', ms=9, color=WHITE, alpha=a, mec='none', zorder=zorder + 2)
    return p


def spin4(t, t0):
    """The slow turn of the solid in four dimensions, at rest (a plain hexagon) at t0."""
    u = max(0.0, t - t0)
    g = u * ease(u / 2.0)
    return rot4(0.52 * math.sin(0.33 * g) + 0.10 * g, 0.17 * g)


def wander(u):
    """The shares of the six corners in a point that wanders inside the solid: all of them positive."""
    k = np.exp(1.5 * np.array([0.6 + 0.55 * math.sin(1.5 * u + 1.9 * j) + 0.4 * math.sin(2.3 * u + 0.7 * j * j) for j in range(6)]))
    return k / k.sum()


def solid(ax, t, B):
    """Beat 7."""
    if t < B.s(7) or t > B.s(8) + 0.9:
        return
    c_one, c_walls, c_no, c_prop, c_prov, c_poly, c_in, c_sign = (cue(B, 7, f) for f in (
        'one shape', 'its outer walls', 'and no diagrams', 'That its glow', 'Proved here', 'the polygon', 'and that inside', 'no wall changes'))
    out = 1 - by(t, B.s(8) - 0.3, 0.8)
    grow = ease((t - B.s(7) + 0.05) / 2.6)
    P5 = np.array([corner(j, complex(8.0, 4.45), 3.1) for j in range(5)])
    side_ = ease((t - c_poly + 0.7) / 1.2)
    c = complex(lerp(8.0, 4.6, side_), 4.6)
    start = c_one - 1.6
    if t < start:                                                    # a sixth corner grows out of a side; the light goes with it
        H5 = np.concatenate([P5[:3], [(P5[2] + P5[3]) / 2], P5[3:]])
        H6 = c + 3.1 * np.exp(1j * TH6)
        Z = H5 + (H6 - H5) * grow
        F = sum(tri_light(Z[0], Z[j], Z[j + 1], GX, GY) for j in range(1, 5))
        dim = 1 - 0.75 * ease((t - start + 1.3) / 1.3)
        show_light(ax, F, dim)
        C = np.append(Z, Z[0])
        ax.plot(C.real, C.imag, color=WHITE, lw=2.4, alpha=0.9 * grow, zorder=4)
        ax.plot(Z.real, Z.imag, 'o', ms=9, color=WHITE, mec='none', alpha=1.0, zorder=6)
        return
    dim = 0.25 * (1 - by(t, start + 0.1, 1.2))
    if dim > 0:
        Z = c + 3.1 * np.exp(1j * TH6)
        show_light(ax, sum(tri_light(Z[0], Z[j], Z[j + 1], GX, GY) for j in range(1, 5)), dim)
    M = spin4(t, start)
    n = (t - c_walls + 0.2) / 0.42
    wa = np.zeros(9)
    for w in range(9):
        e = n - w if t < c_prop else (n - w) % 9.0
        wa[w] = max(0.0, min(1.0, 3 * e, 1.6 - 0.8 * e)) if e > 0 else 0.0
    wa *= 1 - by(t, c_prov, 0.8)
    rr = lerp(3.1, 3.45, ease((t - start) / 2.0)) * lerp(1, 0.86, side_)
    p = draw_solid(ax, c, rr, M, out, wall=range(9), wa=wa, edge=0.35 + 0.65 * ease((t - start) / 1.2))
    lb = lambda t0, t1: between(t, t0, t1, 0.5) * out
    txt(ax, 0.75, 1.1, 'six particles: a solid in four dimensions, its shadow', lb(c_one + 0.3, c_prop - 0.3), size=24, color=GREY)
    txt(ax, 0.75, 1.1, 'how gluons scatter: proposed', lb(c_prop + 0.35, c_prov - 0.35), size=28, color=YELLOW)
    txt(ax, 0.75, 1.1, 'proved here, without loops', lb(c_prov + 0.2, 1e9), size=28, color=GREEN)
    pg = between(t, c_poly - 0.1, c_in - 0.35, 0.4) * out
    if pg > 0:                                                       # the polygon, once more, in the corner
        Q = np.array([corner(j, complex(12.9, 5.0), 1.7) for j in range(5)])
        ax.add_patch(mp.Polygon(np.column_stack([Q.real, Q.imag]), closed=True, fc=GOLD, ec=WHITE, lw=5, alpha=0.85 * pg, zorder=5))
    # a point wandering inside, and the nine numbers
    b = by(t, c_in, 0.8) * out
    if b > 0:
        y = wander(t - c_in) @ SOLID
        z = c.real + rr * (M @ y)[0], c.imag + rr * (M @ y)[1]
        glowdot(ax, z[0], z[1], YELLOW, b, ms=15, zorder=9)
        base, X = 2.6, 9.6
        ax.plot([X - 0.35, X + 5.65], [base, base], color=WHITE, lw=2.6, alpha=b, zorder=5)
        for w in range(9):
            v = wall_value(y, WALLS[w]) / wall_scale()[w]
            h = 2.0 * v / (0.55 + 0.45 * v)
            ax.add_patch(mp.Rectangle((X + 0.62 * w, base), 0.42, h * b, fc=WALLC[w], ec='none', alpha=0.95 * b, zorder=4))
        txt(ax, X + 2.65, 7.35, 'the nine walls', b, size=26, color=WHITE, ha='center')
        txt(ax, X + 2.65, base - 0.5, 'nought: never reached inside', b * by(t, c_sign - 0.3, 0.5), size=26, color=GREEN, ha='center')


# ---------------------------------------------------------------------------------------------------------------- building up

PRIME = (1 << 61) - 1


def grid_seed(b):
    """The first chart's arrows for the Grassmannian of threes, b + 4 particles: the two-by-b grid (GrassmannE8.lean `arrow`)."""
    m = 2 * b
    B_ = [[0] * m for _ in range(m)]

    def arr(u, v):
        B_[u][v] += 1
        B_[v][u] -= 1
    for i in range(2):
        for j in range(b):
            if i == 0:
                arr(j, b + j)
            if j + 1 < b:
                arr(i * b + j, i * b + j + 1)
            if i == 1 and j >= 1:
                arr(b + j, j - 1)
    return B_


def flips(b, cap=10 ** 9):
    """Every chart that can be reached by flips (mutations, `mutate`), in the order of the number of flips; two charts are the same when their coordinates are, which is
    tested at a random point modulo a large prime. Returns the number of flips to each, and the pairs one flip apart."""
    rng = random.Random(5)
    m = 2 * b
    x0 = [rng.randrange(2, PRIME) for _ in range(m)]
    seen, todo, layer, E = {tuple(sorted(x0)): 0}, [(x0, grid_seed(b))], [0], set()
    h = 0
    while h < len(todo):
        x, M = todo[h]
        for k in range(m):
            up, dn, row = 1, 1, M[k]
            for j in range(m):
                if row[j] > 0:
                    up = up * pow(x[j], row[j], PRIME) % PRIME
                elif row[j] < 0:
                    dn = dn * pow(x[j], -row[j], PRIME) % PRIME
            y = list(x)
            y[k] = (up + dn) * pow(x[k], -1, PRIME) % PRIME
            key = tuple(sorted(y))
            i = seen.get(key)
            if i is None:
                if len(todo) >= cap:
                    continue
                M2 = []
                for r in range(m):
                    q = M[r]
                    if r == k:
                        M2.append([-v for v in q])
                    elif q[k] == 0:
                        M2.append(list(q))
                    else:
                        M2.append([-q[j] if j == k else q[j] + (abs(q[k]) * row[j] + q[k] * abs(row[j])) // 2 for j in range(m)])
                i = len(todo)
                seen[key] = i
                todo.append((y, M2))
                layer.append(layer[h] + 1)
            E.add((min(h, i), max(h, i)))
        h += 1
    return np.array(layer), np.array(sorted(E))


def settle(n, E):
    """Places for the charts: the slowest ways a thing spreads along the flips (the first eigenvectors after the constant one)."""
    import scipy.sparse as sp
    import scipy.sparse.linalg as sl
    A = sp.coo_matrix((np.ones(len(E)), (E[:, 0], E[:, 1])), shape=(n, n))
    A = (A + A.T).tocsr()
    D = sp.diags(np.asarray(A.sum(1)).ravel() ** -0.5)
    w, U = sl.eigsh(D @ A @ D, k=5, which='LA', v0=np.ones(n))
    U = U[:, np.argsort(-w)][:, 1:5]
    return U / np.abs(np.hypot(U[:, 0], U[:, 1])).max()


def prepare(work):
    path = data_path(work, 'p5_charts.npz')
    if os.path.exists(path):
        return
    out = {}
    for b, cap in ((2, 10 ** 9), (3, 10 ** 9), (4, 10 ** 9), (5, 30000)):
        lay, E = flips(b, cap)
        out[f'l{b}'], out[f'e{b}'], out[f'x{b}'] = lay.astype(np.int16), E.astype(np.int32), settle(len(lay), E).astype(np.float32)
    np.savez_compressed(path, **out)


@lru_cache(maxsize=1)
def charts():
    with np.load(data_path(workdir(), 'p5_charts.npz')) as z:
        return {k: z[k] for k in z.files}


GLOWMAP = np.array([rgb(BG), rgb(mix(TEAL, BG, 0.55)), rgb(TEAL), rgb(GOLD), rgb(CREAM), [1, 1, 1]])


def cloud(ax, b, c, R, reach, a, turn=0.0, tilt=0.0, px=760, gain=2.6, edge=False):
    """The charts of threes for b + 4 particles, a spark for each, a thread for each flip, as far as `reach` flips from the first."""
    if a <= 0:
        return
    D = charts()
    X, E, lay = D[f'x{b}'], D[f'e{b}'], D[f'l{b}']
    co, si = math.cos(tilt), math.sin(tilt)
    x, y = X[:, 0] * co + X[:, 2] * si, X[:, 1] * co + X[:, 3] * si
    ct, st = math.cos(turn), math.sin(turn)
    x, y = x * ct - y * st, x * st + y * ct
    if len(lay) < 1000:                                              # few enough to draw one by one
        on = np.clip(reach - lay, 0, 1)
        seg = np.stack([np.column_stack([x[E[:, 0]], y[E[:, 0]]]), np.column_stack([x[E[:, 1]], y[E[:, 1]]])], 1) * R + np.array([c.real, c.imag])
        al = np.minimum(on[E[:, 0]], on[E[:, 1]])
        far = lay[E].max(1) / max(1, lay.max())
        col = np.ones((len(E), 4))
        col[:, :3] = rgb(TEAL) * (1 - far[:, None]) + rgb(GOLD) * far[:, None]
        col[:, 3] = al * a * (0.9 if len(lay) < 100 else 0.5)
        ax.add_collection(LineCollection(seg, colors=col, linewidths=2.2 if len(lay) < 100 else 0.9, zorder=3))
        cc = np.ones((len(lay), 4))
        cc[:, 3] = on * a
        ax.scatter(c.real + R * x, c.imag + R * y, s=60 if len(lay) < 100 else 11, c=cc, lw=0, zorder=4)
        return
    W = 1.12
    im = np.zeros(px * px)
    bins = lambda u, v: (np.clip(((v / W + 1) * px / 2).astype(int), 0, px - 1) * px + np.clip(((u / W + 1) * px / 2).astype(int), 0, px - 1))
    m = np.maximum(lay[E[:, 0]], lay[E[:, 1]]) <= reach
    e0, e1 = E[m, 0], E[m, 1]
    for f in np.linspace(0.06, 0.94, 8):
        im += 0.11 * np.bincount(bins(x[e0] * (1 - f) + x[e1] * f, y[e0] * (1 - f) + y[e1] * f), minlength=px * px)
    on = lay <= reach
    q = bins(x[on], y[on])
    w = 1.0 + 3.0 * np.clip(1 - (reach - lay[on]), 0, 1)
    im += 1.6 * np.bincount(q, weights=w, minlength=px * px)
    im = im.reshape(px, px)
    v = np.clip(np.log1p(im * gain) / 2.5, 0, 1)
    ks = np.linspace(0, 1, len(GLOWMAP))
    rgba = np.dstack([np.interp(v, ks, GLOWMAP[:, j]) for j in range(3)] + [np.clip(v * 6, 0, 1) * a])
    if edge:                                                         # the charts found last, still open: red
        new = on & (lay > reach - 1.3)
        g = np.clip(np.bincount(bins(x[new], y[new]), minlength=px * px).reshape(px, px), 0, 1)[..., None]
        rgba[..., :3] = rgba[..., :3] * (1 - g) + rgb(RED) * g
        rgba[..., 3] = np.maximum(rgba[..., 3], g[..., 0] * a)
    h = R * W
    ax.imshow(rgba, extent=(c.real - h, c.real + h, c.imag - h, c.imag + h), origin='lower', interpolation='bilinear', zorder=3, aspect='auto')
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)


TREES = {4: ([(0, 0), (-1, 0), (0.6, 0.8), (0.6, -0.8)], [(0, 1), (0, 2), (0, 3)]),
         6: ([(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0), (0, 1)], [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]),
         8: ([(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (0, 1)], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)])}


def diagram(ax, n, x, y, s, a):
    if a <= 0:
        return
    P, L = TREES[n]
    P = np.array(P, float)
    P = (P - [P[:, 0].min(), 0]) * s + [x, y]
    for i, j in L:
        ax.plot(P[[i, j], 0], P[[i, j], 1], color=GOLD, lw=4, alpha=a, zorder=4, solid_capstyle='round')
    ax.plot(P[:, 0], P[:, 1], 'o', ms=13, color=GOLD, mec=BG, mew=2, alpha=a, zorder=5)


def building(ax, t, B):
    """Beat 8."""
    if t < B.s(8) - 0.1 or t > B.s(9) + 1.0:
        return
    c_five, c_ring, c_three, c_six, c_fifty, c_d4, c_sev, c_e6, c_eig, c_e8, c_nine, c_nev = (cue(B, 8, f) for f in (
        'The five cuts', 'close into a ring', 'Give each arrow', 'Six arrows', 'fifty', 'in the pattern', 'Seven', 'E six', 'Eight:', 'E eight', 'At nine', 'it never closes'))
    c = complex(10.35, 4.55)
    end = 1 - by(t, B.s(9) - 0.2, 0.9)
    tm = 0.10 * (t - B.s(8))
    # the ring of five
    a0 = by(t, B.s(8), 0.7) * (1 - by(t, c_six - 0.2, 0.7))
    if a0 > 0:
        cc = complex(8.0, 4.55)
        zoom = lerp(1.0, 0.75, by(t, c_six - 0.3, 0.8))
        g = (t - c_five + 0.1) / max(0.5, c_ring + 0.5 - c_five) * 5
        for q in range(5):
            p, p1 = corner(q, cc, 3.0 * zoom), corner(q + 1, cc, 3.0 * zoom)
            f = ease(g - q)
            if f > 0:
                e = (p1 - p) / abs(p1 - p)
                s0, s1 = p + e * 1.02, p1 - e * 1.02
                glow(ax, [s0.real, lerp(s0.real, s1.real, f)], [s0.imag, lerp(s0.imag, s1.imag, f)], YELLOW, a0, lw=5, r=2, zorder=3)
            cut(ax, p, 0.92 * zoom, RING[q], 0, a0, lw=2.4, zorder=4)
        txt(ax, cc.real, cc.imag, 'one flip', a0 * by(t, c_five + 0.5) * (1 - by(t, c_three, 0.5)), size=28, color=YELLOW, ha='center')
        th = by(t, c_three + 0.1, 0.6) * a0
        if th > 0:                                                   # an arrow, and its numbers: two, then three
            third = by(t, cue(B, 8, 'three numbers') + 0.1, 0.6)
            sw = 0.10 * math.sin(2.0 * (t - c_three))
            tip = cc + complex(-0.25, 0.72) + 0.5 * complex(sw, -0.4 * sw)
            arrow(ax, cc.real - 1.05, cc.imag - 0.75, tip.real, tip.imag, th, color=TEAL, lw=6, head=30, zorder=6)
            for q, col in enumerate((GOLD, BLUE, GREEN)):
                f = th if q < 2 else th * third
                y = cc.imag + 0.27 - 0.54 * q + 0.27 * third
                ax.add_patch(mp.Rectangle((cc.real + 0.45, y - 0.21), 0.42, 0.42, fc=col, ec=WHITE, lw=1.5 + 2.5 * between(t, cue(B, 8, 'three numbers') + 0.1, c_six - 0.4, 0.3) * (q == 2), alpha=f, zorder=6))
    # the clouds
    st = [(2, c_six - 0.1, c_sev, 5, 4, 'six arrows', 'D four', c_fifty, c_d4), (3, c_sev, c_eig, 9, 6, 'seven arrows', 'E six', c_sev + 0.9, c_e6),
          (4, c_eig, c_nine, 13, 8, 'eight arrows', 'E eight', c_eig + 0.9, c_e8)]
    for b, t0, t1, L, n, who, typ, tc, tt in st:
        a = by(t, t0, 0.6) * (1 - by(t, t1 - 0.05, 0.6)) * end
        if a <= 0:
            continue
        go = min(1.0, max(0.0, t - t0 + 0.1) / max(1.2, min(tt, t1 - 0.9) - t0)) ** 0.6
        cloud(ax, b, c, lerp(3.3, 3.75, ease((t - t0) / 4.0)), (L + 1.05) * go, a, turn=tm, px=640 if b == 4 else 760, tilt={2: 0.40, 3: 0.12, 4: 0.03}[b] * math.sin(0.9 * (t - t0)))
        ta = by(t, t0 + 0.35, 0.35) * (1 - by(t, t1 - 0.2, 0.35)) * end
        txt(ax, 0.8, 6.9, who, ta, size=30, color=WHITE)
        txt(ax, 0.8, 6.15, f"{len(charts()[f'l{b}']):,} charts", ta * by(t, tc, 0.5), size=28, color=TEAL)
        txt(ax, 0.8, 3.0, typ, ta * by(t, tt, 0.4), size=34, color=GOLD)
        diagram(ax, n, 1.0, 4.0, 0.56, ta * by(t, tt - 0.2, 0.5))
    a = by(t, c_nine, 0.6) * end
    if a > 0:
        u = t - c_nine
        cloud(ax, 5, c, 2.9 * math.exp(0.22 * u), min(7.2, 4.3 + 1.25 * u), a, turn=tm, px=430, edge=True)
        ta = by(t, c_nine + 0.3, 0.35) * end
        txt(ax, 0.8, 6.9, 'nine arrows', ta, size=30, color=WHITE)
        txt(ax, 0.8, 6.15, 'never closes', ta * by(t, c_nev, 0.5), size=30, color=RED)


# ------------------------------------------------------------------------------------------------------------------- what a wall is

def null_ring(d, h=1.0):
    """Six events, each on the light cone of the next, times going up and down (0, h, 0, h, 0, h), in two directions of space: opposite ones, the first and the fourth, are at the distance d
    in space. They are joined by light exactly when d = h. Coordinates (space, time, space)."""
    o = (d - h) / 2
    H = math.sqrt(max(0.0, h * h - o * o))
    xy = [(-d / 2, 0), (-h / 2, H), (h / 2, H), (d / 2, 0), (h / 2, -H), (-h / 2, -H)]
    return np.array([(x, h * (i % 2), z) for i, (x, z) in enumerate(xy)])


def events(ax, t, B):
    """Beats 9 and 10."""
    if t < B.s(9) - 0.1:
        return
    if t > B.e(10) - 0.35:
        J.ray(ax)
        return
    c_two, c_ev, c_each, c_take, c_in, c_on, c_does = (cue(B, 9, f) for f in (
        'Two neighbouring', 'make an event', 'and each event', 'Take two', 'Inside the shape', 'On the wall', 'one does'))
    c_blow, c_pen, c_rays, c_pts = (cue(B, 10, f) for f in ('blows up', 'Penrose had', 'rays first', 'points after'))
    out = 1 - by(t, B.s(10) + 0.1, 0.8)
    a = by(t, B.s(9) + 0.3, 0.9)
    # the solid, with the pair of corners and the wall
    M = spin4(t - B.s(9) + 9.0, 0.0)
    apart = ease((t - c_two + 0.7) / 1.2)
    c1, r1 = complex(lerp(8.0, 3.75, apart), lerp(4.85, 4.6, apart)), lerp(3.1, 2.75, apart)
    g = (t - c_two + 0.1) / 0.30
    pr = []
    for i in range(6):
        al = ease(g - i) * (1 - by(t, c_take, 0.6)) if t < c_take + 0.6 else 0.0
        pr.append((i, GREEN if i not in (0, 3) else (GOLD if i == 0 else BLUE), al))
    sel = by(t, c_take, 0.7)
    pr += [(0, GOLD, sel), (3, BLUE, sel)]
    w14 = WALLS.index((0, 3))
    p6 = draw_solid(ax, c1, r1, M, a * out, colour=PURPLE, wall=[w14], wa=[1.6 * between(t, cue(B, 9, 'a wall'), c_two + 0.1, 0.6) + 1.4 * by(t, c_take + 0.6, 0.7) + 0.9 * by(t, c_on, 0.5)], lit_pairs=[q for q in pr if q[2] > 0])
    # The point of beat 7 decides how far off the light ray is. Seen from the point y, the six corners are six twistors, and the bracket <y 1 2 4 5> is the interval of the
    # first and the fourth event, up to a factor: so the picture's interval d^2 - h^2 is that bracket, and it is nought when the point is on the wall.
    h = 1.0
    share = wander(0.8 * (t - B.s(9)) + 2.0)
    to_wall = ease((t - c_on + 0.35) / (c_does - c_on + 0.75))
    off = np.array([j not in PAIRS[0] + PAIRS[3] for j in range(N6)])                  # the corners that are not on the wall lose their share
    share = np.where(off, share * (1 - to_wall), share)
    y6 = share / share.sum() @ SOLID
    val = max(0.0, wall_value(y6, (0, 3)) / wall_scale()[WALLS.index((0, 3))])
    d = math.sqrt(h * h + 1.25 * val)
    X = null_ring(d, h)
    yaw = 0.92 + 0.10 * math.sin(0.35 * (t - B.s(9)))
    S = Scene3(rot3(yaw, 0.66), 11.5, 3.9, 2.55)
    X0_ = X - np.array([0, 0.0, 0])
    q = S.project(X0_)
    cone_a = by(t, c_in - 0.2, 0.8) * out
    if cone_a > 0:
        hh, ph = np.meshgrid(np.linspace(0.02, 1.18, 12), np.linspace(0, 2 * math.pi, 60), indexing='ij')
        C = Scene3(rot3(yaw, 0.66), 11.5, 3.9, 2.55)
        C.surface(X[0, 0] + hh * np.cos(ph), hh, X[0, 2] + hh * np.sin(ph), GREEN, a=0.22, spec=0.1)
        C.draw(ax, cone_a, zorder=2)
        th = np.linspace(0, 2 * math.pi, 120)
        rim = S.project(np.column_stack([X[0, 0] + np.cos(th), np.ones_like(th), X[0, 2] + np.sin(th)]))
        ax.plot(rim[:, 0], rim[:, 1], color=GREEN, lw=2.2, alpha=cone_a, zorder=3)
    for i in range(6):                                                # neighbours are joined by light
        j = (i + 1) % 6
        f = ease((t - c_each - 0.16 * i + 0.1) / 0.45) * out
        if f > 0:
            dm = 1 - 0.55 * sel
            ax.plot([q[i, 0], lerp(q[i, 0], q[j, 0], f)], [q[i, 1], lerp(q[i, 1], q[j, 1], f)], color=GREEN, lw=3.2, alpha=f * dm, zorder=5, solid_capstyle='round')
            u = (0.7 * t + 0.17 * i) % 1.0
            if i % 2 == 0:
                ax.plot([lerp(q[i, 0], q[j, 0], u)], [lerp(q[i, 1], q[j, 1], u)], 'o', ms=6, color=WHITE, alpha=0.9 * f * dm, mec='none', zorder=6)
            else:
                ax.plot([lerp(q[j, 0], q[i, 0], u)], [lerp(q[j, 1], q[i, 1], u)], 'o', ms=6, color=WHITE, alpha=0.9 * f * dm, mec='none', zorder=6)
    away = ease((t - c_pen + 0.9) / (c_rays - c_pen + 0.3))                               # the two events and their ray go where the next chapter finds them
    (rx0, ry0), (rx1, ry1) = J.RAY
    e1 = np.array([lerp(q[0, 0], rx0, away), lerp(q[0, 1], ry0, away)])
    e4 = np.array([lerp(q[3, 0], rx1, away), lerp(q[3, 1], ry1, away)])
    ry = ease((t - c_does + 0.25) / 0.6)
    if ry > 0:
        ext = lerp(0.25, 1.6 / 5.2, away)
        A, C_ = e1 - ext * (e4 - e1), e4 + ext * (e4 - e1)
        E_ = A + (C_ - A) * ry
        bl = between(t, c_blow - 0.1, c_pen - 0.6, 0.35)
        for wd, al in ((60, 0.05), (38, 0.08), (22, 0.16), (11, 0.35)):
            ax.plot([A[0], E_[0]], [A[1], E_[1]], color=WHITE, lw=wd * (1 + 0.25 * math.sin(9 * t)), alpha=al * bl, zorder=6, solid_capstyle='round')
        rf = between(t, c_rays, c_pts, 0.3)
        glow(ax, [A[0], E_[0]], [A[1], E_[1]], GREEN, 1.0, lw=lerp(3.6, 3.0, away) + 3 * rf, zorder=7)
        if ry >= 1 and t < B.e(10) - 0.7:                            # light on its way from the one to the other
            u = (0.62 * (t - c_does)) % 1.0
            bead = min(1, 6 * u, 6 * (1 - u)) * min(1.0, (B.e(10) - 0.7 - t) / 0.4)
            p = e1 + (e4 - e1) * u
            glowdot(ax, p[0], p[1], WHITE, bead, ms=9, r=2, zorder=8)
    pf = between(t, c_pts, c_pts + 0.9, 0.3)
    for i in range(6):
        f = ease((t - c_two - 0.30 * i - 0.6) / 0.35)
        if i in (0, 3):
            p = e1 if i == 0 else e4
            glowdot(ax, p[0], p[1], GOLD if i == 0 else BLUE, f, ms=lerp(12 + 4 * sel, 15, away) + 9 * pf, zorder=9)
        else:
            glowdot(ax, q[i, 0], q[i, 1], GREEN, f * out * (1 - 0.5 * sel), ms=10, zorder=8)
    if p6 is not None:                                                # each pair of corners sends out its event
        for i in range(6):
            f = ease((t - c_two - 0.30 * i - 0.05) / 0.75)
            if 0 < f < 1:
                u_, v_ = PAIRS[i]
                m0 = (p6[u_] + p6[v_]) / 2
                z = m0 + (q[i, :2] - m0) * f + np.array([0, 0.9 * math.sin(math.pi * f)])
                glowdot(ax, z[0], z[1], GOLD if i == 0 else BLUE if i == 3 else GREEN, 1.0, ms=11, zorder=9)
    yy_ = np.array([c1.real, c1.imag]) + r1 * (M @ y6)[:2]
    glowdot(ax, yy_[0], yy_[1], YELLOW, by(t, c_take + 0.5, 0.6) * out, ms=15, zorder=9)
    # what the wall measures: how far the two are from being joined by light
    m = by(t, c_in, 0.6) * out
    if m > 0:
        v = min(1.05, val / 1.9)
        ax.plot([15.05, 15.05], [2.0, 6.4], color=DIM, lw=2, alpha=m, zorder=4)
        ax.add_patch(mp.Rectangle((14.87, 2.0), 0.36, 4.2 * v, fc=RED if v < 0.02 else WHITE, ec='none', alpha=0.95 * m, zorder=5))
        ax.plot([14.7, 15.4], [2.0, 2.0], color=GREEN, lw=4, alpha=m, zorder=6)
        txt(ax, 15.5, 6.8, 'how far off', m, size=24, color=WHITE, ha='right')
    txt(ax, 15.5, 8.35, 'schematic: one time drawn, the theorem has two', apart * out, size=20, color=GREY, ha='right')
    txt(ax, c1.real, 1.2, 'a wall', a * out * (between(t, cue(B, 9, 'a wall'), c_two - 0.4, 0.4) + by(t, c_take + 0.6)), size=28, color=mix(PURPLE, WHITE, 0.4), ha='center')
    txt(ax, 11.6, 1.2, 'two events, not joined by light', m * (1 - by(t, c_on, 0.4)), size=28, color=WHITE, ha='center')
    txt(ax, 11.6, 1.2, 'joined by light', by(t, c_does, 0.4) * out, size=28, color=GREEN, ha='center')


def draw(fig, t, B):
    ax = world(fig)
    heading(ax, 'How do you add without adding up?', B.q(0, 0.7, 0.8) * (1 - B.q(1, -0.3, 0.8)))
    opening(ax, t, B)
    lenses(ax, t, B)
    light(ax, t, B)
    solid(ax, t, B)
    building(ax, t, B)
    events(ax, t, B)
