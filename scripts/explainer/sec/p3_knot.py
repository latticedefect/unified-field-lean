"""The outside of a knot: a lattice in the plane is two complex numbers, and the only pairs that are not lattices are those where a cube
equals a square. Two dials locked at two turns against three draw a trefoil on a doughnut, so the space of all lattices is what is left of
the three-sphere when a trefoil is taken out. The viewer should come away knowing why a knot appears at all, what going round it and along
it do to a lattice (a full shear, half a turn), that the surfaces it bounds are made of the billiard's tables, and that the loops on them,
rung by rung, link in the pattern of E8.

Claims:
- a lattice is pinned down by g2 = 60 sum w^-4 and g3 = 140 sum w^-6, and every pair with g2^3 != 27 g3^2 comes from exactly one lattice
  -> classical (uniformisation); that a lattice never has g2^3 = 27 g3^2 is the nonvanishing of the discriminant, in Mathlib
  (`ModularForm.discriminant_ne_zero`), with E4^3 - E6^2 = 1728 Delta (`Vendor/Whole/Dec24/LehmerClasses/EisensteinWeights.lean:163 deltaZ_spec`)
- the arrows are the partial sums over the lattice's own points, nearest first; every lattice is rescaled so that |g2|^2 + 27 |g3|^2 = 1
  -> computed here (`chain`); the sum was checked against the q-series used for speed (`point`)
- as the second basis vector goes to infinity the lattice becomes one row of points, and there the cube equals the square -> classical; computed
- turning a lattice by phi turns g2 by -4 phi and g3 by -6 phi, so the one-row lattices, whose two sizes are fixed, trace the curve with two turns
  against three on a torus: the trefoil -> classical (Milnor); computed here from the row itself
- the space of lattices of a fixed size is the three-sphere minus a trefoil -> classical (Quillen, Milnor)
- a shear by one full step gives the same lattice, and the loop it makes links the trefoil once; half a turn gives the same lattice, and that loop runs
  the length of the knot, linking it six times -> classical; both linking numbers computed by Gauss's integral (1 and 6)
- the surfaces arg(g2^3 - 27 g3^2) = const fibre the outside of the knot and the knot is the edge of each (Milnor's fibration); turning every lattice by
  phi carries the page at angle a to the page at a - 12 phi, so a twelfth of a turn is one full round of the pages -> classical; the pages drawn are the
  exact fibres, meshed by u = x^3/(x^3 + y^n) = j/1728 (`page`)
- a page is a torus with one hole and is tiled by twelve half tiles, the billiard's tables: the six-fold cover of the modular curve -> classical; the
  tiles drawn are the sign of Im j on the page
- the two loops on the trefoil's page have linking form [[2, -1], [-1, 2]], the hexagonal lattice -> computed here by Gauss's integral; as the Milnor
  lattice, `GrassmannCluster/Milnor.lean:128 milnor_base`
- (signs: the curve drawn is x^3 + y^n = 0; turning y by a fixed angle, an isometry of the sphere, makes it the x^3 = y^n written on screen)
- x^3 + y^n for n = 2, 3, 4, 5: a trefoil, three linked circles, the torus knots (3,4) and (3,5); one more power is one more third of a twist of three
  strands; gcd(3, n) circles; a page has 2(n - 1) loops -> classical; computed
- those loops' linking forms are A2, D4, E6, E8 -> `Milnor.lean:128 milnor_base` for the Sebastiani-Thom form `milnorBP`; that the loops drawn have
  exactly that form is computed here by Gauss's integral on the pages (n = 2, 3, 4, 5). The eight loops drawn for E8 are closed curves on the page of the
  (3,5) knot whose links are exactly the E8 diagram (found by search, `LOOPS`)
- the double cover of the three-sphere branched along the (3,5) knot is Poincaré's sphere, the dodecahedron with opposite faces glued by a tenth of a turn
  (its first homology vanishes and its fundamental group, of order 120, does not; it is Poincare's own counterexample of 1904 to his first
  statement -> classical; the loop drawn is the axis from a face to the opposite one, closed by the glueing)
  -> classical (Brieskorn; Seifert-Threlfall); its lattice has determinant 1: `Milnor.lean:173 milnor_E8_det`
- the grid of links is the grid of the Grassmannian Gr(3, b + 4)'s first seed -> known: Jensen, King and Su tie Gr(k, n) to the curve x^k = y^(n-k);
  the match is proved, for every rung b with no upper limit and up to the signs (-1)^(i+j) of the loops, in `Milnor.lean:103 milnor_ladder`: two
  tables of whole numbers are equal, entry by entry. One is the loops' (`milnorBP`): Sebastiani and Thom's formula, 1971, taken as the definition,
  not derived from the surfaces (the note on screen says whose rule it is; at four rungs the loops drawn were measured to have it, above). The other
  is the grid's (`allPlus (grid 2 b)`), the first seed's quiver written down; that this grid is the Grassmannian's is Scott's, classical, and the voice says "known".
  Eight particles at the fourth rung; the node labels are the rectangle seed's triples (classical, Scott)
- the associahedron of the hexagon has 14 corners (the planar branchings of six particles), 21 edges, 9 faces -> computed; with weight (q - 1)^dim the
  corners, edges, faces and inside add up to the mean of the cubed distance (q + 1 - 2 sqrt q cos t)^3 over the semicircle law
  -> `Dec25/PositiveGeometry/AssociahedronHecke.lean:417 faces_weight_eq_moment`; shown at q = 5: 14 + 84 + 144 + 64 = 306, and the average is 306
- the average is over the semicircle law (Sato-Tate, the tree's `haar`), not over a list of actual states, and the voice and the screen say so; that
  actual states stay inside the band is Ramanujan's bound, the next section's subject
- the smallest of those distances is (sqrt q - 1)^2, the gap -> `AssociahedronHecke.lean:436 faces_weight_bounds` (`LadderGap.gap_le_rotEnergy`)
Changed from the last cut: (27 December) beat 11 in plainer words, the same claim; that it is proved is in the claims above, and the law is named on screen. (26 December) beat 10 says the match is proved, and whose rule for the links it takes. Before that: every picture is timed on its word, the grids stand where the section before leaves them, each point's share is seen flying into
the sum, each rung's diagram lights up as it is named, and the eye closes in on the gap at the end. Before that: "turning the lattice once goes round the knot" is now two statements, a full shear goes once around the knot, half a turn goes
along its whole length; the pages are lit surfaces with the knot as edge, not point clouds; the knots change by cutting, twisting and gluing, not by a cut in
the film; the E8 diagram is read off eight real loops; the Euler-product sentence is gone (it had no picture).
"""
import itertools
from engine import cue as word_at
from kit import *

TITLE = 'The outside of a knot'
BEATS = [
    "Give every grid, every lattice, its own point, and together they fill a space. What does it look like?",
    "Give each lattice two arrows, made by adding up one over a power of every one of its points. Shear it, and the arrows move.",
    "Almost any pair of arrows belongs to a lattice. The exception is when the cube of one equals the square of the other: there the lattice "
    "has collapsed to a single row.",
    ("That locks the arrows together. Two turns of one for three turns of the other, drawn on a doughnut, is a trefoil knot.", 0.3),
    ("So, by a classical theorem, the lattices of one size fill everything outside this knot. Shear one by a full step, and it's the same lattice "
     "again; its point has gone once around the knot.", 0.3),
    ("Turn it through half a circle, and it's the same lattice again; its point has run the whole length of the knot.", 0.3),
    ("The lattices whose cube misses the square in one chosen direction form a surface, and the knot is its edge. Turn every lattice, and the "
     "surfaces turn like the pages of a book.", 1.0),
    ("One page is twelve of our billiard tables, sewn into a torus with a hole. It has two loops. They link once, so they act like two arrows at "
     "an angle, and make the hexagonal lattice.", 0.6),
    ("Raise the power: cut the knot, add a third of a twist, glue it back. Every rung adds two loops. The links make D four, then E six, then "
     "E eight, the lattice one bit built.", 0.9),
    ("Take two copies of the space around that last knot, join them through a page, and you have Poincaré's sphere: a dodecahedron where you "
     "leave by one face and come back through the opposite one, a tenth of a turn round. It sank his first guess: every loop in it bounds a "
     "surface, and still some can't be pulled shut.", 0.4),
    ("Now draw which loop links which. It's known that the same grid sits inside the Grassmannian, where physicists compute how particles "
     "scatter, and the project proves the match, at every rung there is.", 0.4),
    ("This shape has a corner for every way six particles, kept in order, can branch. Give its corners, edges, faces and inside their weights, and they add "
     "up to an average: how far the one state that no step changes stands from all the rest, cubed, if the rest are spread in the usual way. The nearest "
     "of them is the gap.", 0.6),
]

BGC = rgb(BG)


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.15) / d)

PALE, DEEP = '#5fb4d6', '#2a6f96'                # the two mirror halves of a tile
WHEEL = [BLUE, '#6f86e8', PURPLE, PINK, '#d9708f', '#a9b56c', GREEN, TEAL]


def wheel(th):
    """The colour of the page at angle th."""
    u = (th / (2 * math.pi)) % 1.0 * len(WHEEL)
    k = int(u) % len(WHEEL)
    return mix(WHEEL[k], WHEEL[(k + 1) % len(WHEEL)], u - int(u))


# --------------------------------------------------------------------------------------------------- the three-sphere in C^2

def settle(x, y, n):
    """Slide (x, y) along (t^(1/3) x, t^(1/n) y), t > 0, onto |x|^2 + |y|^2 = 1. Returns x, y and log t."""
    ax, ay = np.abs(x) ** 2, np.abs(y) ** 2
    lo, hi = np.full(ax.shape, -30.0), np.full(ax.shape, 30.0)
    for _ in range(48):
        m = (lo + hi) / 2
        big = ax * np.exp(2 * m / 3) + ay * np.exp(2 * m / n) > 1
        lo, hi = np.where(big, lo, m), np.where(big, m, hi)
    m = (lo + hi) / 2
    return x * np.exp(m / 3), y * np.exp(m / n), m


def flat(x, y, s=0.0):
    """Stereographic projection from the point (sin s, cos s) of the sphere, which lies on the page of angle 0; the doughnut's axis is z."""
    c, k = math.cos(s), math.sin(s)
    d = 1 - (x.real * k + y.real * c)
    d = np.where(np.abs(d) < 1e-9, 1e-9, d)
    a, b, e = (x.real * c - y.real * k) / d, x.imag / d, y.imag / d
    return np.stack([a, b * c - e * k, b * k + e * c], -1)


def unflat(P, s=0.0):
    """The inverse of `flat`."""
    c, k = math.cos(s), math.sin(s)
    a, u, v = P[..., 0], P[..., 1], P[..., 2]
    b, e = u * c + v * k, -u * k + v * c
    r2 = a * a + b * b + e * e
    m, f = (r2 - 1) / (r2 + 1), 2 / (r2 + 1)
    return (a * f * c + m * k) + 1j * b * f, (-a * f * k + m * c) + 1j * e * f


def spin(x, y, th, n):
    """The isometry of the sphere that carries the page of angle a to the page of angle a + th."""
    return x * np.exp(1j * th / 3), y * np.exp(1j * th / n)


def page(n, r0=0.0, r1=1.0, nr=16, ne=12, power=1.2):
    """The fibre arg(x^3 + y^n) = 0 as 6n lit grids: u = x^3/(x^3 + y^n) = cosh^2((xi + i eta)/2) with exp(-xi) in [r0, r1], eta in [0, pi]
    or [-pi, 0], one grid for each choice of the roots. exp(-xi) = 0 is the knot. Returns X, Y of shape (6n, nr+1, ne+1), and the half's sign."""
    r = (r0 + (r1 - r0) * np.linspace(0, 1, nr + 1) ** power)[:, None]          # finer near the knot when power > 1
    XX, YY, sg = [], [], []
    for sgn in (1, -1):
        e = np.linspace(0, math.pi, ne + 1)[None, :] if sgn > 0 else np.linspace(-math.pi, 0, ne + 1)[None, :]
        a = (np.exp(0.5j * e) + r * np.exp(-0.5j * e)) / 2
        c = (np.exp(0.5j * e) - r * np.exp(-0.5j * e)) / 2 * (-1j * sgn)
        X = np.abs(a) ** (2 / 3) * np.exp(1j * np.angle(a) * 2 / 3)
        Y = np.abs(c) ** (2 / n) * np.exp(1j * np.angle(c) * 2 / n)
        X, Y, _ = settle(X, Y, n)
        for k in range(3):
            for m in range(n):
                XX.append(X * np.exp(2j * math.pi * k / 3))
                YY.append(Y * np.exp(2j * math.pi * m / n))
                sg.append(sgn)
    return np.array(XX), np.array(YY), np.array(sg)


@lru_cache(maxsize=None)
def sizes(n):
    """|x| and |y| on the link x^3 + y^n = 0 (n real)."""
    lo, hi = 0.0, 1.0
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if m * m + m ** (2 * n / 3) < 1 else (lo, m)
    return lo ** (n / 3), lo


@lru_cache(maxsize=None)
def link(n, N=360):
    """The circles of x^3 + y^n = 0 on the sphere: gcd(3, n) of them."""
    sig, rho = sizes(n)
    d = math.gcd(3, n)
    out = []
    for k in range(d):
        be = 3 * np.arange(N) / N * 2 * math.pi / d
        out.append((sig * np.exp(1j * (math.pi + n * be + 2 * math.pi * k) / 3), rho * np.exp(1j * be)))
    return out


def loop(cyc, n, th=math.pi, N=26):
    """A closed curve on the page of angle th, through the corners cyc = [i, j, i', j', ...]: alternately a zero of y (x a cube root of one) and
    a zero of x (y an n-th root of one), along the arcs where x^3 and y^n are both positive (turned by th)."""
    s = (np.arange(N) + 0.5) / N * math.pi / 2
    u = np.cos(s) ** 2
    X, Y, L = [], [], len(cyc)
    for k in range(L):
        a, b = cyc[k], cyc[(k + 1) % L]
        i, j, back = (a, b, False) if k % 2 == 0 else (b, a, True)
        x, y = u ** (1 / 3) * np.exp(2j * math.pi * i / 3), (1 - u) ** (1 / n) * np.exp(2j * math.pi * j / n)
        X.append(x[::-1] if back else x)
        Y.append(y[::-1] if back else y)
    x, y, _ = settle(np.concatenate(X), np.concatenate(Y), n)
    return spin(x, y, th, n)


def smooth(P, k=5):
    """Round the corners of a closed space curve a little."""
    for _ in range(k):
        P = (np.roll(P, 1, 0) + 2 * P + np.roll(P, -1, 0)) / 4
    return P


# loops on the pages whose links are exactly the diagrams A2, D4, E6, E8 (nodes in the order of DYN); found by search over the simple loops
LOOPS = {2: [(0, 0, 1, 1), (1, 0, 2, 1)],
         3: [(0, 0, 1, 1), (0, 1, 1, 2), (0, 1, 2, 2), (1, 0, 2, 2)],
         4: [(0, 0, 1, 1), (1, 1, 2, 2), (0, 2, 2, 3), (0, 2, 1, 3), (1, 0, 2, 3), (0, 1, 2, 3)],
         5: [(0, 0, 1, 1), (0, 0, 2, 4), (1, 3, 2, 4), (0, 3, 1, 2, 2, 1), (0, 1, 2, 2), (0, 2, 2, 3), (1, 0, 2, 2), (0, 2, 1, 4)]}
DYN = {2: ('A_2', [(0, 0), (1, 0)], [(0, 1)]), 3: ('D_4', [(0, 0), (1, 0), (1.8, 0.55), (1.8, -0.55)], [(0, 1), (1, 2), (1, 3)]),
       4: ('E_6', [(k, 0) for k in range(5)] + [(2, 0.95)], [(k, k + 1) for k in range(4)] + [(2, 5)]),
       5: ('E_8', [(k, 0) for k in range(7)] + [(4, 0.95)], [(k, k + 1) for k in range(6)] + [(4, 7)])}
LOOPC = [YELLOW, PINK, GREEN, '#ff9d5c', '#8fd3ff', '#c79bff', TEAL, WHITE]


# -------------------------------------------------------------------------------------------------------------- lattices

SIG3 = np.array([sum(d ** 3 for d in range(1, k + 1) if k % d == 0) for k in range(1, 40)], float)
SIG5 = np.array([sum(d ** 5 for d in range(1, k + 1) if k % d == 0) for k in range(1, 40)], float)


def point(phi, tau):
    """The lattice e^(i phi) (Z + tau Z), rescaled to the sphere: x = g2, y = i sqrt(27) g3, and the length of its first basis vector."""
    phi, tau = np.asarray(phi, float), np.asarray(tau, complex)
    q = np.exp(2j * math.pi * tau)[..., None] ** np.arange(1, 40)
    w = 2 * math.pi * np.exp(-1j * phi)
    x = w ** 4 / 12 * (1 + 240 * (q * SIG3).sum(-1))
    y = 1j * math.sqrt(27) * w ** 6 / 216 * (1 - 504 * (q * SIG5).sum(-1))
    x, y, m = settle(x, y, 2)
    return x, y, np.exp(-m / 12)


def points_of(phi, tau, R):
    """The lattice's points within R of the origin, in sphere units, nearest first."""
    _, _, r = point(phi, tau)
    w1, w2 = r * np.exp(1j * phi), r * np.exp(1j * phi) * tau
    m = int(R / abs(w2.imag * math.cos(phi) - w2.real * math.sin(phi))) + 1
    n = int(R / abs(w1) + abs(tau) * m) + 1
    a, b = np.meshgrid(np.arange(-n, n + 1), np.arange(-m, m + 1))
    w = (a * w1 + b * w2).ravel()
    w = w[np.abs(w) < R]
    return w[np.argsort(np.abs(w) + 1e-6 * np.angle(w))]


DISP = 0.215                                     # drawing units per sphere unit: a one-row lattice has its points 0.78 apart


def draw_lattice(ax, cx, cy, R, phi, tau, a, color=BLUE, ms=8, basis=0.0, lit=0, ghost=None, k=1.0, ghost_a=1.0):
    """The lattice inside a disc of radius R; its points fade at the rim. `lit`: how many points have been added up already."""
    if a <= 0:
        return
    w = points_of(phi, tau, R / (DISP * k))
    if ghost is not None:
        g = points_of(*ghost, R / (DISP * k)) * DISP * k
        ga = 0.75 * a * ghost_a * np.clip((R - np.abs(g)) / 0.35, 0, 1)
        ax.scatter(cx + g.real, cy + g.imag, s=(ms * 1.9) ** 2, facecolors='none', edgecolors=np.column_stack([np.tile(rgb(GREY), (len(g), 1)), ga]),
                   linewidths=1.2, zorder=3)
    z = w * DISP * k
    al = np.clip((R - np.abs(z)) / 0.35, 0, 1) * a
    col = np.array([rgb(YELLOW) if 0 < i <= lit else rgb(color) for i in range(len(z))])
    ax.scatter(cx + z.real, cy + z.imag, s=(ms * 2.4) ** 2, c=np.column_stack([col, 0.13 * al]), linewidths=0, zorder=3)
    ax.scatter(cx + z.real, cy + z.imag, s=ms ** 2, c=np.column_stack([col, al]), linewidths=0, zorder=4)
    ax.scatter([cx], [cy], s=(ms * 0.7) ** 2, c=WHITE, alpha=a, linewidths=0, zorder=5)
    if basis > 0:
        r = float(point(phi, tau)[2]) * DISP * k
        for v, c in ((np.exp(1j * phi), WHITE), (np.exp(1j * phi) * tau, WHITE)):
            arrow(ax, cx, cy, cx + r * v.real, cy + r * v.imag, a * basis, color=c, lw=2, head=13, zorder=6)


def chain(phi, tau, upto):
    """Head to tail: the terms 60/w^4 and i sqrt(27) 140/w^6 over the lattice's points, nearest first; the first `upto` of them."""
    w = points_of(phi, tau, 40.0)[1:]
    return np.concatenate([[0], np.cumsum(60 / w[:upto] ** 4)]), np.concatenate([[0], np.cumsum(1j * math.sqrt(27) * 140 / w[:upto] ** 6)])


def dial(ax, cx, cy, r, z, color, a, label=None, chain_pts=None, ring=None, lw=3.4, fs=19):
    """A dial with the arrow z (|z| <= 1 reaches the rim)."""
    if a <= 0:
        return
    th = np.linspace(0, 2 * math.pi, 100)
    ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=ring or DIM, lw=1.6, alpha=a, zorder=3)
    ax.plot([cx - r, cx + r], [cy, cy], color=DIM, lw=0.7, alpha=0.5 * a, zorder=2)
    ax.plot([cx, cx], [cy - r, cy + r], color=DIM, lw=0.7, alpha=0.5 * a, zorder=2)
    if chain_pts is not None:
        c = np.asarray(chain_pts)
        ax.plot(cx + r * c.real, cy + r * c.imag, color=YELLOW, lw=1.8, alpha=0.9 * a, zorder=5, marker='o', ms=3)
        z = c[-1]
    if z is not None:
        glow(ax, [cx, cx + 0.9 * r * z.real], [cy, cy + 0.9 * r * z.imag], color, 0.7 * a, lw=lw * 0.6, r=2, zorder=4)
        arrow(ax, cx, cy, cx + r * z.real, cy + r * z.imag, a, color=color, lw=lw, head=17, zorder=6)
    if label:
        txt(ax, cx, cy - r - 0.36, label, a, size=fs, color=color, ha='center')


# ------------------------------------------------------------------------------------------------------------- lit scene

HALF = LIGHT + np.array([0, 0, 1.0])
HALF /= np.linalg.norm(HALF)


class Lit(Scene3):
    """The kit's scene with two-sided colours, stacks of grids, a depth fog, and clean translucent surfaces."""

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.key = []

    def surface(self, X, Y, Z, color, a=1.0, bias=0.0, over=0.0, colors=None):
        """Tubes and balls come here: closed skins, so only the side turned to the eye is drawn."""
        self.quad(np.stack([X, Y, Z], -1), color if colors is None else colors, a=a, bias=bias, over=over, amb=0.24, spec=0.42, cull=True)

    def quad(self, P, front, back=None, a=1.0, amb=0.30, spec=0.32, rim=0.25, bias=0.0, clip=None, over=0.0, cull=False):
        """P: (..., m, n, 3), a stack of grids; colours: hex, or rgb arrays that broadcast to (..., m-1, n-1, 3)."""
        P = np.asarray(P)
        Q = P @ self.R.T
        V = np.stack([Q[..., :-1, :-1, :], Q[..., :-1, 1:, :], Q[..., 1:, 1:, :], Q[..., 1:, :-1, :]], axis=-2)
        rr = None
        if clip is not None:
            r = np.linalg.norm(P, axis=-1)
            r = np.maximum.reduce([r[..., :-1, :-1], r[..., :-1, 1:], r[..., 1:, 1:], r[..., 1:, :-1]])
            rr = np.clip((clip[1] - r) / (clip[1] - clip[0]), 0, 1)
        self.poly(V, front, back, a, amb, spec, rim, bias, rr, over, cull)

    def poly(self, V, front, back=None, a=1.0, amb=0.30, spec=0.32, rim=0.25, bias=0.0, keep=None, over=0.0, cull=False):
        """Quads V (..., 4, 3), already rotated. `over` moves them in the drawing order without changing how they fade with depth."""
        nr = np.cross(V[..., 2, :] - V[..., 0, :], V[..., 3, :] - V[..., 1, :])
        nr /= np.linalg.norm(nr, axis=-1, keepdims=True) + 1e-12
        fr = np.broadcast_to(rgb(front) if isinstance(front, str) else np.asarray(front, float), nr.shape)
        bk = fr if back is None else np.broadcast_to(rgb(back) if isinstance(back, str) else np.asarray(back, float), nr.shape)
        up = nr[..., 2:3] > 0
        base, nv = np.where(up, fr, bk), np.where(up, nr, -nr)
        d, s = np.clip(nv @ LIGHT, 0, 1), np.clip(nv @ HALF, 0, 1) ** 30
        edge = (1 - nv[..., 2]) ** 3
        c = base * (amb + (1 - amb) * d)[..., None] + spec * s[..., None] + rim * edge[..., None] * base
        al = np.full(d.shape, float(a)) if keep is None else a * keep
        f = 1 / (1 - np.minimum(self.persp * V[..., 2], 0.8))
        XY = np.stack([self.cx + self.sc * V[..., 0] * f, self.cy + self.sc * V[..., 1] * f], -1)
        ok = (al > 0.004) & np.isfinite(XY).all(axis=(-1, -2))
        if cull:
            ok &= up[..., 0]
        self.quads.append(XY[ok])
        self.cols.append(np.concatenate([np.clip(c[ok], 0, 1), al[ok][:, None]], axis=1))
        z = V[..., 2].mean(-1)[ok] + bias
        self.z.append(z)
        self.key.append(z + over)

    def faces(self, polys, colors, a=1.0, layer=0.0, **kw):
        """Flat convex polygons (each k x 3), each one shade; `layer`: those facing the eye are drawn above, the others below."""
        for F, c in zip(polys, colors):
            Q = np.asarray(F) @ self.R.T
            nr = np.cross(Q[1] - Q[0], Q[2] - Q[1])
            up = 1.0 if (nr[2] > 0) == (nr @ Q.mean(0) > 0) else -1.0
            V = Q[np.array([[0, i, i + 1, i + 1] for i in range(1, len(Q) - 1)])]
            k = len(self.z)
            self.poly(V, c, a=a, over=layer * up, **kw)
            self.key[k][:] = self.z[k].mean() + layer * up
            self.z[k][:] = self.z[k].mean()

    def draw(self, ax, a=1.0, zorder=3, fog=0.5, zr=(-2.3, 2.0)):
        if not self.quads or a <= 0:
            return
        q, c, z = np.concatenate(self.quads), np.concatenate(self.cols), np.concatenate(self.z)
        if not len(q):
            return
        o = np.argsort(np.concatenate(self.key), kind='stable')
        q, c, z = q[o], c[o].copy(), z[o]
        g = np.clip((z - zr[0]) / (zr[1] - zr[0]), 0, 1) * fog + 1 - fog
        c[:, :3] = BGC + (c[:, :3] - BGC) * g[:, None]
        c[:, 3] *= a
        solid = c[:, 3] > 0.985
        ax.add_collection(PolyCollection(q, facecolors=c, edgecolors=c, linewidths=np.where(solid, 0.45, 0), antialiaseds=solid, zorder=zorder))


def view(roll, tilt=0.72):
    return rot3(0, -tilt) @ rot3(0, 0, roll)


def trimmed(P, rad):
    """The grids P (patch, row, column, 3), whose first row is the knot, started where they leave a tube of radius `rad` round it."""
    M = P.shape[1] - 1
    d = np.linalg.norm(P - P[:, :1], axis=-1)
    i = np.clip(np.argmax(d > rad, axis=1), 1, M)
    d0, d1 = np.take_along_axis(d, i[:, None] - 1, 1)[:, 0], np.take_along_axis(d, i[:, None], 1)[:, 0]
    st = np.where(d.max(1) > rad, i - 1 + (rad - d0) / np.maximum(d1 - d0, 1e-12), M)[:, None]
    q = st + (M - st) * np.linspace(0, 1, M + 1)[None, :, None]
    j = np.minimum(q.astype(int), M - 1)
    f = (q - j)[..., None]
    return np.take_along_axis(P, j[..., None], 1) * (1 - f) + np.take_along_axis(P, j[..., None] + 1, 1) * f


def cut(P, w, nr=5):
    """The part of the grids P within length w of the knot, measured along each column: a ribbon of even width (all of P when w is large)."""
    d = np.concatenate([np.zeros_like(P[:, :1, :, 0]), np.cumsum(np.linalg.norm(np.diff(P, axis=1), axis=-1), axis=1)], axis=1)
    L = np.minimum(w, d[:, -1:] * (1 - 1e-9))
    rows = []
    for g in np.linspace(0, 1, nr + 1):
        i = np.argmax(d > g * L, axis=1).clip(1)[:, None]
        d0, d1 = np.take_along_axis(d, i - 1, 1), np.take_along_axis(d, i, 1)
        f = np.clip((g * L - d0) / np.maximum(d1 - d0, 1e-12), 0, 1)[..., None]
        rows.append(np.take_along_axis(P, i[..., None] - 1, 1) * (1 - f) + np.take_along_axis(P, i[..., None], 1) * f)
    return np.concatenate(rows, axis=1)


def put_fin(S, th, w, color):
    """The trefoil's page of angle th, within length w of the knot."""
    X, Y, _ = page(2, 0.0, 0.7, 26, 30, power=1.6)
    S.quad(cut(flat(*spin(X, Y, th, 2)), w), mix(color, BG, 0.10), mix(color, BG, 0.38))


def put_page(S, n, th, s, a=1.0, r1=1.0, nr=18, ne=16, front=(PALE, DEEP), back=None, lift=None, r0=0.0, bias=0.0, width=None):
    X, Y, sg = page(n, r0, r1, nr, ne)
    x, y = spin(X, Y, th, n)
    up = (sg > 0)[:, None, None, None]
    F = np.where(up, rgb(front[0]), rgb(front[1]))
    back = back or (mix(front[0], PURPLE, 0.75), mix(front[1], '#4a3560', 0.8))
    K = np.where(up, rgb(back[0]), rgb(back[1]))
    if lift is not None:                          # each tile brightened from `lift` (6n numbers in [0, 1])
        L = lift[:, None, None, None]
        F, K = F * L + (1 - L) * rgb('#232b40'), K * L + (1 - L) * rgb('#1b2132')
    P = flat(x, y, s)
    S.quad(trimmed(P, 0.055) if width is None else cut(P, width, nr), F, K, a=a, clip=(3.6, 5.2), bias=bias)


def put_link(S, n, s, r=0.07, a=1.0, cols=(GOLD, BLUE, TEAL), bias=0.04):
    L = link(n)
    for k, (x, y) in enumerate(L):
        S.tube(flat(x, y, s), r, cols[k] if len(L) > 1 else GOLD, a=a, sides=12, bias=bias)


# ------------------------------------------------------------------------------------------------- the first half: one lattice

PHI0 = 0.30                                      # the direction of the row before it turns
CX, CY, SC = 10.75, 4.45, 1.62                   # where the three-sphere is drawn


def locked(B):
    """How long the turn of the collapsed row takes in beat 3: the knot closes as it is named."""
    return cue(B, 3, 'a trefoil') + 0.8 - B.s(3) - 0.7


def shear(B):
    """The full step of beat 4: when it starts and how long it takes."""
    c = cue(B, 4, 'Shear one')
    return c, cue(B, 4, 'once around') + 0.5 - c


def turned(B):
    return cue(B, 5, 'the whole length') + 1.2 - B.s(5)


def lattice_at(B, t):
    """phi and tau of the lattice on the left, through beats 1 to 6."""
    phi, tau = PHI0, 0.08 + 1.15j
    tau += 0.62 * by(t, cue(B, 1, 'Shear it') - 0.2, 2.0)
    u = B.q(2, 0.0, cue(B, 2, 'equals') - B.s(2) - 0.8)
    tau += 0.16 * math.sin(2 * math.pi * u)
    c2 = cue(B, 2, 'equals')
    v = by(t, c2 - 0.3, cue(B, 2, 'collapsed') + 0.5 - c2)
    tau = complex(tau.real, 1.15 * (5.2 / 1.15) ** v)
    phi += math.pi * B.q(3, 0.7, locked(B))
    w = B.q(4, 0.3, 2.2)
    tau = complex(lerp(tau.real, 0.15, w), 5.2 * (1.20 / 5.2) ** w) if w > 0 else tau
    tau += by(t, *shear(B))
    phi += math.pi * B.q(5, 0.2, turned(B))
    phi += PAGE0 * B.q(5, 0.3 + turned(B), 0.9)
    phi += math.pi / 6 * by(t, cue(B, 6, 'Turn every') - 0.3, 5.0)
    return phi, tau


def _page0():
    """The small turn that brings the lattice of beat 5 onto the page of angle pi (the one that does not reach infinity)."""
    x, y, _ = point(PHI0, 0.15 + 1.20j)
    th = float(np.angle(complex(x) ** 3 + complex(y) ** 2))       # a turn by phi lowers the page angle by 12 phi
    return ((th - math.pi + math.pi) % (2 * math.pi) - math.pi) / 12


PAGE0 = _page0()
FIN = 0.36                                       # the width of the fanned pages


def main_width(f):
    """The page followed: from all of it (f = 0) to a ribbon a little wider than the others (f = 1)."""
    return 5.0 * ((FIN + 0.24) / 5.0) ** f


def cloud(N=32, seed=5):
    """Random lattices: tau by the invariant measure on the table (cut at height 4), any direction."""
    g = np.random.default_rng(seed)
    out = []
    while len(out) < N:
        x, y = g.uniform(-0.5, 0.5), 0.8 / g.uniform(0.2, 1)
        if x * x + y * y >= 1:
            out.append((g.uniform(0, math.pi), complex(x, y)))
    return np.array([o[0] for o in out]), np.array([o[1] for o in out])


@lru_cache(maxsize=None)
def cloud_points(N=1500, seed=11):
    """Points spread evenly over the three-sphere: every one off the knot is a lattice (classical), and the turning flow keeps the spread even.
    The first 32 are the lattices drawn in beat 0."""
    p, tau = cloud(32)
    x0, y0, _ = point(p, tau)
    v = np.random.default_rng(seed).normal(size=(N, 4))
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    x, y = v[:, 0] + 1j * v[:, 1], v[:, 2] + 1j * v[:, 3]
    return np.concatenate([x0, x]), np.concatenate([y0, y])


def draw_cloud(ax, R, cx, cy, sc, th, a, s=0.0, front=None, trail=0.5, n=None, col=BLUE):
    """The lattices as points of space, all turning together; `front`: only those nearer (True) or farther (False) than the centre."""
    if a <= 0:
        return
    x, y = cloud_points()
    if n:
        x, y = x[:n], y[:n]
    segs = []
    for k in range(6):
        P = flat(*spin(x, y, th - trail * k / 5, 2), s)
        Q = P @ R.T
        f = 1 / (1 - np.minimum(0.1 * Q[:, 2], 0.8))
        segs.append(np.column_stack([cx + sc * Q[:, 0] * f, cy + sc * Q[:, 1] * f, Q[:, 2], np.linalg.norm(P, axis=1)]))
    S = np.array(segs)
    ok = (S[..., 3].max(0) < 3.3)
    if front is not None:
        ok &= (S[0, :, 2] > 0) == front
    S = S[:, ok]
    dep = np.clip((S[0, :, 2] + 2.2) / 4.4, 0, 1)
    fade_ = np.clip((3.3 - S[0, :, 3]) / 0.6, 0, 1) * a
    for k in range(5):
        al = fade_ * (0.12 + 0.5 * dep) * (1 - k / 5)
        ax.add_collection(LineCollection(np.stack([S[k, :, :2], S[k + 1, :, :2]], 1), colors=np.column_stack([np.tile(rgb(col), (len(al), 1)), al]),
                                         linewidths=1.6, zorder=2 if front is False else 6))
    ax.scatter(S[0, :, 0], S[0, :, 1], s=5 + 14 * dep, c=np.column_stack([np.tile(rgb(mix(col, WHITE, 0.5)), (len(dep), 1)), fade_ * (0.25 + 0.7 * dep)]),
               linewidths=0, zorder=2 if front is False else 6)


def halo(ax, S, P, color, a, ms=15):
    q = S.project(np.asarray(P, float)[None])[0]
    glowdot(ax, q[0], q[1], color, 0.75 * a, ms=ms * 0.45, r=3, zorder=8)
    return q


def opening(ax, t, B):
    """Beat 0: many lattices, each shrinking to its own point of one space."""
    a = 1 - B.q(1, 0.0, 1.0)
    if a <= 0:
        return
    R = view(0.25 * t + 0.6)
    p, tau = cloud()
    x, y = cloud_points()
    c0 = cue(B, 0, 'its own point')
    go = by(t, c0 - 0.4, 1.9)
    draw_cloud(ax, R, 8.0, 4.4, 1.62, 0.35 * t, a * by(t, c0 + 0.7, 1.2), trail=0.35)
    if go >= 1:
        return
    cols, rows = 8, 4
    for k in range(cols * rows):
        gx, gy = 1.35 + 1.9 * (k % cols), 6.95 - 1.8 * (k // cols)
        P = flat(*spin(x[k:k + 1], y[k:k + 1], 0.35 * t, 2))[0]
        q = Scene3(R, 8.0, 4.4, 1.62, 0.1).project(P[None])[0]
        g = stagger(go, k % 11, 11, 0.4)
        if np.linalg.norm(P) > 3.3:
            q[:2] = gx, gy
        cx, cy = lerp(gx, q[0], g), lerp(gy, q[1], g)
        # turned as the cloud turns: the page angle 0.35 t is a turn of -0.35 t / 12
        al = a
        draw_lattice(ax, cx, cy, 0.86 * (1 - 0.93 * g), p[k] - 0.35 * t / 12, tau[k], al * (1 - 0.9 * g), ms=4.2 * (1 - 0.5 * g), k=0.36 * (1 - 0.7 * g) + 0.02)
        ax.plot([cx], [cy], 'o', ms=5, color=mix(BLUE, WHITE, 0.4), alpha=al * g)


def one_lattice(fig, ax, t, B):
    """Beats 1 to 6: a lattice, its two arrows, and its point in the three-sphere."""
    out = 1 - B.q(7, 0.0, 0.8)
    a = B.q(1, 0.5, 0.9) * out
    if a <= 0:
        return
    phi, tau = lattice_at(B, t)
    x, y, _ = point(phi, tau)
    m = B.q(3, 0.0, 1.3)                                      # the two layouts: large on the left, then a column
    lx, ly, lR = lerp(4.3, 2.95, m), lerp(4.35, 5.75, m), lerp(3.35, 1.95, m)
    lit, ch = 0, (None, None)
    c_by, c_sh = cue(B, 1, 'made by'), cue(B, 1, 'Shear it')
    spark = None
    if t < c_sh - 0.2:
        g = min(1.0, max(0.0, (t - c_by + 0.4) / (c_sh - 0.7 - c_by + 0.4)))        # points added up so far, nearest first: twelve by name, then all
        few = 12 * min(1.0, g / 0.72)
        up = int(few) if g < 0.72 else 12 + int(388 * ((g - 0.72) / 0.28) ** 2.5)
        ch, lit = (chain(phi, tau, up), up) if g > 0 else ((np.zeros(1), np.zeros(1)), 0)
        spark = (int(few) + 1, few % 1.0) if 0 < g < 0.72 else None
    t4 = shear(B)[0]
    gh = by(t, t4 - 0.8) * (1 - B.q(5, turned(B) + 0.2, 0.5))
    ghost = (PHI0 + math.pi, 0.15 + 1.20j) if gh > 0 else None
    draw_lattice(ax, lx, ly, lR, phi, tau, a, ms=lerp(11, 9, m), lit=lit, ghost=ghost, k=lerp(1.22, 0.95, m), basis=by(t, t4 - 1.2, 0.8) * (1 - B.q(6, 0, 0.8)), ghost_a=gh)
    up2 = B.q(2, 0.1, 0.9)                                    # the pair makes room for the comparison
    d1, d2 = (lerp(lerp(9.75, 10.3, up2), 1.75, m), lerp(lerp(4.75, 6.35, up2), 2.45, m)), (lerp(13.75, 4.3, m), lerp(lerp(4.75, 6.35, up2), 2.45, m))
    dr = lerp(lerp(1.85, 1.4, up2), 1.05, m)
    g6 = B.q(6, 0.0, 1.0)
    dial(ax, *d1, dr, complex(x), BLUE, a * (1 - g6), 'one over 4th powers' if m < 0.5 else None, ch[0], fs=22)
    dial(ax, *d2, dr, complex(y), PINK, a * (1 - g6), 'one over 6th powers' if m < 0.5 else None, ch[1], fs=22)
    if spark:                                                 # the next point's share flies over and is laid at the end of each chain
        j, f = spark
        w = points_of(phi, tau, lR / (DISP * 1.22))
        if j < len(w):
            p0 = complex(lx, ly) + w[j] * DISP * 1.22
            for (dx, dy), c, col in ((d1, ch[0], BLUE), (d2, ch[1], PINK)):
                p1 = complex(dx, dy) + dr * complex(c[-1])
                e = p0 + (p1 - p0) * ease(f)
                glowdot(ax, e.real, e.imag, col, a * math.sin(math.pi * f) ** 0.5, ms=10, r=2, zorder=9)
    # cube against square
    b = B.q(2, 0.6, 0.9) * (1 - B.q(3, 0.0, 0.9))
    cube, square = complex(x) ** 3, -complex(y) ** 2
    if b > 0 or g6 > 0:
        c0 = (12.0, 2.62) if g6 <= 0 else (3.0, 2.55)
        r0, a0 = (1.45, b) if g6 <= 0 else (1.35, g6 * out)
        k = min(1.9, 1 / max(abs(cube), abs(square)))              # one scale for both, so the difference is drawn true
        hit = abs(cube - square) < 1e-8 and g6 <= 0                 # by then only one row is left in the picture
        dial(ax, *c0, r0, cube * k, BLUE, a0, None, ring=RED if hit else None)
        dial(ax, *c0, r0, square * k, PINK, a0, None, ring=RED if hit else None, lw=2.4 if hit else 3.4)
        if g6 <= 0:
            formula(ax, 12.0, 0.86, [('the cube', BLUE), ('  and  ', GREY), ('the square', PINK)], a0, size=24)
        else:
            p, q = cube * k, square * k
            th = float(np.angle(cube - square))
            col = wheel(th)
            arrow(ax, c0[0] + r0 * q.real, c0[1] + r0 * q.imag, c0[0] + r0 * p.real, c0[1] + r0 * p.imag, a0, color=mix(col, WHITE, 0.25), lw=5, head=20, zorder=7)
            formula(ax, 3.0, 0.88, [('cube', BLUE), (' minus ', GREY), ('square', PINK)], a0, size=24)
        if hit:
            txt(ax, 4.3, 0.9, 'one row left: collapsed', b * by(t, cue(B, 2, 'collapsed') - 0.2), size=26, color=RED, ha='center')
    if m > 0 and not B.on(7):
        sphere(ax, t, B, phi, tau, x, y, m * out)


ROLL = 2.35 + 4 * math.pi / 3                     # the view of the pages (a third of a turn is a symmetry of the trefoil)


def roll_at(B, t):
    r = 3.4 + 0.10 * (t - B.s(3))
    return lerp(r, ROLL + 0.05 * (t - B.s(6)), B.q(6, 0.0, 1.8)) if B.on(6) else r


def sphere(ax, t, B, phi, tau, x, y, a):
    """The right of beats 3 to 6: the doughnut, the knot, the lattices outside it, the loops, the pages."""
    t4, d4 = shear(B)
    zoom = by(t, t4 - 1.5, 1.5) * (1 - B.q(5, 0.0, 1.2))
    sc = SC * (1 + 0.55 * zoom)
    R = view(roll_at(B, t), 0.62)
    P = flat(np.asarray(x)[None], np.asarray(y)[None])[0]
    K0 = flat(*(np.asarray(v)[None] for v in point(PHI0 + math.pi, 0.15 + 5.2j)[:2]))[0]      # the place on the knot the lattice stands by
    q = Scene3(R, 0, 0, sc, 0.10).project(K0[None])[0]
    ox, oy = lerp(CX, 9.7 - q[0], zoom), lerp(CY, 3.2 - q[1], zoom)
    S = Lit(R, ox, oy, sc, 0.10)
    sig, rho = sizes(2)
    torus = B.q(3, 0.3, 1.2) * (1 - B.q(4, 0.2, 1.6))
    if torus > 0:
        al, be = np.meshgrid(np.linspace(0, 2 * math.pi, 61), np.linspace(0, 2 * math.pi, 41))
        S.quad(flat(sig * np.exp(1j * al), rho * np.exp(1j * be)), '#4a62a8', a=0.20 * torus, spec=0.12, amb=0.45)
        two = torus * (1 - by(t, B.e(3) - 0.5, 0.5))
        c = np.linspace(0, 2 * math.pi, 90, endpoint=False)
        if two > 0.02 and t < B.e(3):
            S.tube(flat(np.exp(1j * c) * x, np.full(90, y)), 0.022, BLUE, a=two, sides=6, bias=0.05)
            S.tube(flat(np.full(90, x), np.exp(1j * c) * y), 0.022, PINK, a=two, sides=6, bias=0.05)
    done = B.q(3, 0.7, locked(B))
    if done > 0 and not B.on(4):
        n = max(4, int(330 * done))
        px, py, _ = point(np.linspace(PHI0, PHI0 + math.pi * done, n), np.full(n, 5.2j + tau.real))
        S.tube(flat(px, py), 0.07, GOLD, sides=9, closed=done >= 0.999, bias=0.03)
    elif B.on(4):
        fan = by(t, cue(B, 6, 'Turn every') - 1.4, 1.1)
        put_link(S, 2, 0.0, r=lerp(0.07, 0.045, fan), bias=lerp(0.04, 0.12, fan))
    late = 1 - B.q(6, 0.0, 0.6)
    if B.on(4) and late > 0:                                  # the full shear, then the half turn
        u = by(t, t4, d4)
        w = B.q(5, 0.2, turned(B))
        if u > 0 and w <= 0:
            n = max(4, int(120 * u))
            px, py, _ = point(np.full(n, PHI0 + math.pi), 0.15 + 1.20j + np.linspace(0, u, n))
            S.tube(flat(px, py), 0.032, YELLOW, sides=7, closed=u >= 0.999, bias=0.03)
        if w > 0:
            px, py, _ = point(np.full(120, PHI0 + math.pi), 0.15 + 1.20j + np.linspace(0, 1, 120, endpoint=False))
            S.tube(flat(px, py), 0.032, YELLOW, sides=7, a=max(0.0, 1 - 2.2 * w), bias=0.03)
            n = max(4, int(300 * w))
            px, py, _ = point(PHI0 + math.pi + math.pi * np.linspace(0, w, n), np.full(n, 0.15 + 1.20j))
            S.tube(flat(px, py), 0.032, YELLOW, sides=7, a=late, closed=w >= 0.999, bias=0.03)
    th = float(np.angle(complex(x) ** 3 + complex(y) ** 2))
    if B.on(6):
        grow = by(t, cue(B, 6, 'form a surface') - 2.4, 2.8)
        fins = by(t, cue(B, 6, 'Turn every') - 1.4, 1.1)
        c = wheel(th)
        put_page(S, 2, th, 0.0, r1=max(grow, 0.02), front=(mix(c, WHITE, 0.15),) * 2, back=(mix(c, BG, 0.30),) * 2,
                 width=main_width(fins) if fins > 0 else None)
        if fins > 0:
            for k in range(1, 8):
                c = wheel(th + 2 * math.pi * k / 8)
                put_fin(S, th + 2 * math.pi * k / 8, FIN * fins, c)
    show = B.q(3, 0.7, 0.5) * (1 - B.q(6, B.e(6) - B.s(6) - 0.7, 0.6))
    if show > 0:
        S.ball(P, 0.10 * show, YELLOW, n=8, bias=0.06)
    streams = by(t, cue(B, 4, 'fill') - 1.2, 1.6) * (1 - 0.55 * by(t, t4 - 1.0, 1.2)) * (1 - B.q(6, 0.0, 0.8))
    if streams > 0:
        draw_cloud(ax, R, ox, oy, sc, 0.55 * t, a * streams, front=False)
    S.draw(ax, a)
    if streams > 0:
        draw_cloud(ax, R, ox, oy, sc, 0.55 * t, a * streams, front=True)
    if show > 0:
        halo(ax, S, P, YELLOW, a * show)


# --------------------------------------------------------------------------------------------- the page and its two loops

def table(n=40):
    """Half a tile: 0 <= Re tau <= 1/2, |tau| >= 1, cut at height 2.5."""
    th = np.linspace(math.pi / 2, math.pi / 3, n)
    return np.concatenate([[0.0], np.cos(th), [0.5, 0.0]]), np.concatenate([[2.5], np.sin(th), [2.5, 2.5]])


def tile_centres(S, th, s, n=2):
    X, Y, _ = page(n, 0.0, 1.0, 4, 4)
    x, y = spin(X[:, 2, 2], Y[:, 2, 2], th, n)
    return S.project(flat(x, y, s))


def page_beat(ax, t, B):
    a = B.q(7, 0.0, 0.9) * (1 - B.q(8, 0.0, 0.8))
    if not (B.on(7) and not B.on(8)):
        return
    roll = ROLL + 0.05 * (B.s(7) - B.s(6)) + 0.09 * (t - B.s(7))
    mv = B.q(7, 0.0, 1.4)
    S = Lit(view(roll, 0.62), lerp(CX, 10.6, mv), CY, SC * (1 + 0.1 * mv), 0.10)
    th = math.pi
    order = np.argsort(tile_centres(S, th, 0.0)[:, 0])
    c_loops, c_link, c_arr, c_hex = (cue(B, 7, f) - B.s(7) for f in ('It has two', 'They link', 'two arrows', 'the hexagonal'))
    lift = np.zeros(12)
    fly = np.zeros(12)
    for k in range(12):
        s0 = 0.8 + 0.2 * k
        fly[order[k]] = B.q(7, s0, 0.8)
        lift[order[k]] = B.q(7, s0 + 0.6, 0.4)
    lift = np.maximum(lift, 1 - B.q(7, 0.0, 0.7))
    ghost = B.q(7, c_loops + 0.6, 0.8)                                  # the page thins, the loops stay
    c = wheel(th)
    warm = B.q(7, 0.0, 0.7)
    front = (mix(mix(c, WHITE, 0.15), PALE, warm), mix(mix(c, WHITE, 0.15), DEEP, warm))
    back = (mix(mix(c, BG, 0.30), mix(PALE, PURPLE, 0.75), warm), mix(mix(c, BG, 0.30), mix(DEEP, '#4a3560', 0.8), warm))
    fins = 1 - B.q(7, 0.0, 0.9)
    pa = lerp(1.0, 0.11, ghost)
    put_page(S, 2, th, 0.0, a=pa, front=front, back=back, lift=lift, width=main_width(fins) if fins > 0 else None)
    if fins > 0:
        for k in range(1, 8):
            cc = wheel(th + 2 * math.pi * k / 8)
            put_fin(S, th + 2 * math.pi * k / 8, FIN * fins, cc)
    put_link(S, 2, 0.0, r=lerp(0.07, 0.045, fins), a=1 - 0.72 * ghost, bias=lerp(0.04, 0.12, fins))
    off = 0.70 * B.q(7, c_link + 0.2, 1.2)                             # one loop leaves the page for the next one
    for k, cyc in enumerate(LOOPS[2]):
        g = B.q(7, c_loops - 0.1 + 0.5 * k, 0.9)
        if g <= 0:
            continue
        P = smooth(flat(*loop(cyc, 2, th + (off if k == 0 else 0.0)), 0.0), 8)
        n = max(4, int(len(P) * g))
        S.tube(P[:n], 0.055, LOOPC[k], sides=9, closed=g >= 0.999, bias=0.05)
    S.draw(ax, 1.0)
    # the table on the left, its twelve copies on their way
    T = 1 - B.q(7, c_loops, 0.8)
    x, y = table()
    if T > 0:
        k = 1.75
        X0, Y0 = 2.35, 2.0
        A = T * B.q(7, 0.6, 0.6)
        ax.fill(X0 + k * x, Y0 + k * y, color=DEEP, alpha=0.9 * A, lw=0, zorder=3)
        ax.fill(X0 - k * x, Y0 + k * y, color=PALE, alpha=0.9 * A, lw=0, zorder=3)
        ax.plot(X0 + k * x, Y0 + k * y, color=WHITE, lw=2, alpha=A, zorder=4)
        ax.plot(X0 - k * x, Y0 + k * y, color=GREY, lw=1.2, alpha=A, zorder=4)
        txt(ax, X0, Y0 + 0.75, 'the table and its mirror', A, size=24, color=GREY, ha='center')
        C = tile_centres(S, th, 0.0)
        _, _, sg = page(2, 0, 1, 1, 1)
        for j in range(12):
            f = fly[j]
            if 0 < f < 1:
                w = -sg[j]                                      # Im j < 0 on the half with 0 < Re tau < 1/2
                px, py = lerp(X0 + w * 0.45, C[j, 0], f), lerp(Y0 + 3.2, C[j, 1], f) + 0.8 * math.sin(math.pi * f)
                sz = k * (1 - 0.7 * f)
                ax.fill(px + sz * w * (x - 0.25), py + sz * (y - 1.75), color=DEEP if w > 0 else PALE, alpha=0.95 * (1 - 0.5 * f), ec=WHITE, lw=0.8, zorder=9)
    two_arrows(ax, B, B.q(7, c_arr - 0.4, 1.0), B.q(7, c_hex - 0.7, 1.8), 1.0)


def two_arrows(ax, B, h, g, a):
    """Two arrows at an angle, and the lattice they make."""
    if h <= 0 or a <= 0:
        return
    cx, cy, L = 2.9, 4.4, 0.95
    v = [complex(1, 0), complex(math.cos(2 * math.pi / 3), math.sin(2 * math.pi / 3))]
    for i in range(-4, 5):
        for j in range(-4, 5):
            z = i * v[0] + j * v[1]
            al = ease((g * 3.6 - abs(z)) / 0.8) * a if abs(z) < 2.7 else 0
            if al > 0:
                ax.plot([cx + L * z.real], [cy + L * z.imag], 'o', ms=9, color=BLUE, alpha=al, zorder=3)
    for k in range(2):
        z = v[k] * h
        arrow(ax, cx, cy, cx + L * z.real, cy + L * z.imag, a, color=LOOPC[k], lw=5, head=22, zorder=6)
    txt(ax, cx, 1.35, 'one link: a third of a turn apart', h * a, size=24, color=GREY, ha='center')


# ------------------------------------------------------------------------------------------------------------- the ladder

FRONT = math.pi / 2 + 2 * math.pi                 # the cut faces the eye
def rungs(B):
    """(start of the cut, from n, to n, how long the twist takes) in beat 8: slowly once, as the voice says it, then twice in time for the names."""
    c, e6, e8 = (cue(B, 8, f) - B.s(8) for f in ('cut the knot', 'E six', 'E eight'))
    return [(c, 2, 3, 1.7), (e6 - 2.9, 3, 4, 0.8), (e8 - 1.4, 4, 5, 0.8)]




def braid(S, n, gap, a=1.0, cols=(GOLD, GOLD, GOLD)):
    """Three strands along the doughnut making n/3 turns, cut open by `gap` at the front (arg y = 0)."""
    sig, rho = sizes(n)
    for k in range(3):
        be = np.linspace(gap, 2 * math.pi - gap, 130)
        al = (math.pi + n * be + 2 * math.pi * k) / 3
        P = flat(sig * np.exp(1j * al), rho * np.exp(1j * be), math.pi / 2)
        S.tube(P, 0.07, cols[k], sides=12, closed=False, a=a, bias=0.03)
        for e in (0, -1):
            S.ball(P[e], 0.07, cols[k], a=a, n=8, bias=0.03)


@lru_cache(maxsize=None)
def e8_plane():
    """The 240 roots made by reflecting in the eight loops (their links are the form), seen in the Coxeter plane."""
    G = 2 * np.eye(8, dtype=int)
    for i, j in DYN[5][2]:
        G[i, j] = G[j, i] = -1
    R = {tuple(v) for v in np.eye(8, dtype=int)}
    new = list(R)
    while new:
        nxt = []
        for v in new:
            for i in range(8):
                w = np.array(v)
                w[i] -= int(G[i] @ w)
                w = tuple(int(q) for q in w)
                if w not in R:
                    R.add(w)
                    nxt.append(w)
        new = nxt
    R = np.array(sorted(R))
    C = np.eye(8)
    for i in range(8):
        r = np.eye(8)
        r[i] -= G[i]
        C = C @ r
    val, vec = np.linalg.eig(C)
    k = int(np.argmin(np.abs(val - np.exp(2j * math.pi / 30))))
    z = R @ G @ vec[:, k].conj()
    return z / np.abs(z).max(), len(R)


def diagram(ax, n, x0, y0, s, a, grow=1.0, fs=26, ms=13, label=True):
    name, nodes, edges = DYN[n]
    N = len(nodes)
    g = [stagger(grow, k, N, 0.6) for k in range(N)]
    for i, j in edges:
        al = min(g[i], g[j]) * a
        if al > 0:
            ax.plot([x0 + s * nodes[i][0], x0 + s * nodes[j][0]], [y0 + s * nodes[i][1], y0 + s * nodes[j][1]], color=WHITE, lw=2.4, alpha=0.75 * al, zorder=3)
    for k, (x, y) in enumerate(nodes):
        if g[k] > 0:
            ax.plot([x0 + s * x], [y0 + s * y], 'o', ms=ms * (1 + 0.4 * (1 - g[k])), color=LOOPC[k], alpha=a * g[k], zorder=5, mec=BG, mew=1.0)
    if label:
        txt(ax, x0 - 0.45, y0, rf'${name}$', a * g[0], size=fs, color=WHITE, ha='right')


def ladder(ax, t, B):
    if not B.on(8) or B.on(9):
        return
    u = t - B.s(8)
    end = 1 - B.q(8, B.e(8) - B.s(8) - 0.6, 0.6)
    mv = B.q(8, 0.0, 1.5)
    two_arrows(ax, B, 1.0, 1.0, 1 - B.q(8, 0.0, 0.5))
    solid = B.q(8, 0.0, 0.8)                                     # the page and the knot come back from glass
    s = math.pi / 2 * mv
    r0 = ROLL + 0.05 * (B.s(7) - B.s(6)) + 0.09 * (B.s(8) - B.s(7))
    roll = lerp(r0, FRONT + 0.30 * math.sin(0.45 * (u - 1.2)), mv)
    S = Lit(view(roll, lerp(0.62, 0.72, mv)), lerp(10.6, 5.1, mv), lerp(CY, 4.35, mv), lerp(SC * 1.1, 1.42, mv), 0.10)
    n, gap, whole = 2, 0.0, True
    shown, grow = 2, 1 - B.q(8, 1.0, 0.6)                        # the page now shown and how far it has spread from the knot
    lg = 1 - B.q(8, 0.8, 0.5)
    RUNGS = rungs(B)
    for c0, n0, n1, d in RUNGS:
        if u >= c0:
            gap = 0.30 * (B.q(8, c0, 0.4) - B.q(8, c0 + 0.4 + d, 0.35))
            tw = B.q(8, c0 + 0.35, d)
            n = n0 + tw if tw < 1 else n1
            whole = u >= c0 + 0.75 + d
            shown = n1
            grow = B.q(8, c0 + 0.6 + d, 0.8)
            nxt = [c for c, a_, b_, d_ in RUNGS if a_ == n1]
            if nxt:
                grow *= 1 - B.q(8, nxt[0] - 0.45, 0.45)
            lg = B.q(8, c0 + 0.9 + d, 0.8 if n1 < 5 else 1.8) * (1 - (B.q(8, nxt[0] - 0.45, 0.4) if nxt else 0))
    if whole and n == int(n):
        put_link(S, int(n), s, a=lerp(0.28, 1.0, solid))
    else:
        braid(S, n, max(gap, 0.004))
    if grow > 0.01:
        put_page(S, shown, math.pi, s, a=lerp(1.0, 0.34, lg) if shown > 2 else lerp(0.11, 1.0, solid), r1=grow, nr=18, ne=11)
    if lg > 0 and shown >= 2:
        for k, cyc in enumerate(LOOPS[shown]):
            g = stagger(lg, k, len(LOOPS[shown]), 0.5)
            if g > 0.02:
                P = smooth(flat(*loop(cyc, shown, math.pi + (0.70 * (1 - solid) if shown == 2 and k == 0 else 0), N=26), s), 7)
                m = max(4, int(len(P) * g))
                S.tube(P[:m], 0.042 if shown > 2 else 0.055, LOOPC[k], sides=7, closed=g >= 0.999, bias=0.06)
    S.draw(ax, 1.0)
    if gap > 0.02:                                               # the cut: how far the loose ends turn
        g = ease(gap / 0.30)
        txt(ax, 8.6, 1.05, 'cut, a third of a twist, glue', g, size=26, color=WHITE, ha='center')
    # the diagrams on the right
    c_one = cue(B, 8, 'the lattice one') - B.s(8)
    plane = B.q(8, c_one + 0.6, 1.2)
    ys = {2: 7.7, 3: 6.35, 4: 4.3, 5: 1.95}
    pw = {2: r'$x^3=y^2$', 3: r'$x^3=y^3$', 4: r'$x^3=y^4$', 5: r'$x^3=y^5$'}
    for m in (2, 3, 4, 5):
        if m == 2:
            g = B.q(8, 1.0, 0.8)
        else:
            c0, _, _, d = RUNGS[m - 3]
            g = B.q(8, c0 + 0.9 + d, 0.8 if m < 5 else 1.4)
        a = end * (1 - B.q(8, c_one, 0.6) if m < 5 else 1)
        called = {3: 'D four', 4: 'E six', 5: 'E eight'}.get(m)
        if called:                                               # lit as it is named
            q = math.exp(-((t - cue(B, 8, called) - 0.35) / 0.35) ** 2) * a * g
            ax.add_patch(mp.FancyBboxPatch((9.65, ys[m] - 0.55), 5.9 if m == 5 else 4.6, 1.1 if m == 3 else 1.5, boxstyle='round,pad=0.05,rounding_size=0.25', fc=GOLD,
                                           alpha=0.22 * q, lw=0, zorder=1))
        diagram(ax, m, 10.95, ys[m] - (0.45 * plane if m == 5 else 0), 0.70, a, g)
        if m < 5:
            txt(ax, 9.45, ys[m], pw[m], a * min(1, 2 * g), size=24, color=GREY, ha='right')
        else:
            txt(ax, 9.45, ys[m] - 0.45 * plane, pw[m], a * min(1, 2 * g), size=24, color=GREY, ha='right')
    if plane > 0:
        z, N = e8_plane()
        r = np.abs(z)
        o = np.argsort(r)
        g = np.array([stagger(plane, k, 240, 0.6) for k in range(240)])
        z = z[o] * np.exp(1j * 0.12 * u)
        col = [mix(GOLD, WHITE, 0.55 * (1 - q)) for q in np.abs(z)]
        ax.scatter(12.4 + 2.75 * z.real, 5.45 + 2.75 * z.imag, s=40, c=[(*rgb(c), end * q) for c, q in zip(col, g)], linewidths=0, zorder=5)


# --------------------------------------------------------------------------------------------------------- Poincaré's sphere

@lru_cache(maxsize=None)
def dodecahedron():
    """Vertices and the twelve faces, opposite faces k and k + 6, each ordered round its axis."""
    V = [np.array(s, float) for s in itertools.product((1, -1), repeat=3)]
    for s1, s2 in itertools.product((1, -1), repeat=2):
        V += [np.array(v, float) for v in ((0, s1 / PHI, s2 * PHI), (s1 / PHI, s2 * PHI, 0), (s2 * PHI, 0, s1 / PHI))]
    V = np.array(V) / 3 ** 0.5
    D = []
    for s1, s2 in itertools.product((1, -1), repeat=2):
        D += [(s1 * 1.0, s2 * PHI, 0.0), (0.0, s1 * 1.0, s2 * PHI), (s2 * PHI, 0.0, s1 * 1.0)]
    D = np.array(D) / np.linalg.norm(D[0])
    if max(np.sort(V @ D[0])[-5:]) - min(np.sort(V @ D[0])[-5:]) > 1e-9:      # the other handedness of the icosahedron
        D = D[:, [1, 0, 2]]
    half = [d for d in D if tuple(d) > tuple(-d)]
    faces = []
    for d in half + [-d for d in half]:
        idx = np.argsort(-(V @ d))[:5]
        c = V[idx].mean(0)
        e1 = V[idx[0]] - c
        e1 /= np.linalg.norm(e1)
        e2 = np.cross(d, e1)
        ang = np.arctan2((V[idx] - c) @ e2, (V[idx] - c) @ e1)
        faces.append(idx[np.argsort(ang)])
    return V, np.array(half + [-d for d in half]), faces


def about(d, ang):
    """The rotation by ang about the unit vector d."""
    K = np.array([[0, -d[2], d[1]], [d[2], 0, -d[0]], [-d[1], d[0], 0]])
    return np.eye(3) + math.sin(ang) * K + (1 - math.cos(ang)) * K @ K


def poincare(ax, t, B):
    if not B.on(9) or B.on(10):
        return
    u = t - B.s(9)
    end = 1 - B.q(9, B.e(9) - B.s(9) - 0.6, 0.6)
    c_join, c_sph, c_dod, c_leave, c_back, c_tenth = (cue(B, 9, f) - B.s(9) for f in ('join them', 'Poincar', 'a dodeca', 'leave by', 'come back', 'a tenth'))
    two = 1 - B.q(9, c_sph, 0.8)
    part = B.q(9, 0.2, 1.4)                                       # the second copy comes out of the first
    s = math.pi / 2
    if two > 0:
        # a circle round one strand of the knot, in space; which copy it is in changes each time it goes through the page
        kx, ky = link(5)[0]
        K = flat(kx, ky, s)
        i = 347
        T = K[i + 1] - K[i - 1]
        T /= np.linalg.norm(T)
        N = np.cross(T, [0.2, 0.3, 1.0])
        N /= np.linalg.norm(N)
        Bn = np.cross(T, N)
        ang = np.linspace(0, 4 * math.pi, 241)
        C = K[i] + 0.46 * (np.cos(ang)[:, None] * N + np.sin(ang)[:, None] * Bn)
        fx, fy = unflat(C, s)
        th = np.unwrap(np.angle(-(fx ** 3 + fy ** 5)))            # 0 mod 2 pi on the page drawn
        if th[-1] < th[0]:
            th = -th
        sheet = np.floor(th / (2 * math.pi)).astype(int)
        sheet = (sheet - sheet[0]) % 2
        go = B.q(9, 1.3, c_sph - 1.4)
        m = max(2, int(240 * go))
        u8 = B.s(9) - B.s(8)
        roll = lerp(FRONT + 0.30 * math.sin(0.45 * (u8 - 1.2 + u)), FRONT + 0.05 * math.sin(0.5 * u), B.q(9, 0.0, 1.6))
        for c in (0, 1):
            if c == 1 and part <= 0:
                continue
            X0 = lerp(lerp(5.1, (4.25, 11.75)[c], part), 8.0, B.q(9, c_sph - 0.2, 0.9))
            S = Lit(view(roll, 0.72), X0, lerp(4.35, 4.6, part), lerp(1.42, 1.38, part), 0.10)
            put_page(S, 5, math.pi, s, a=lerp(0.34, 1.0, B.q(9, 0.0, 1.0)), nr=18, ne=11, front=((PALE, DEEP) if c == 0 else ('#b48bd0', '#6d4a86')))
            put_link(S, 5, s)
            lg = 1 - B.q(9, 0.0, 0.6)
            if lg > 0 and c == 0:
                for q, cyc in enumerate(LOOPS[5]):
                    S.tube(smooth(flat(*loop(cyc, 5, math.pi, N=26), s), 7), 0.042, LOOPC[q], sides=7, a=lg, bias=0.06)
            run = [q for q in range(m) if sheet[q] == c]
            for piece in np.split(np.array(run, int), np.where(np.diff(run) > 1)[0] + 1) if run else []:
                if len(piece) > 3:
                    S.tube(C[piece], 0.032, YELLOW, sides=7, closed=False, bias=0.02)
            if sheet[m - 1] == c and go > 0:
                S.ball(C[m - 1], 0.10, YELLOW, n=8, bias=0.05)
            S.draw(ax, two * (1 if c == 0 else min(1, 2 * part)))
            if sheet[m - 1] == c and 0 < go < 1:
                halo(ax, S, C[m - 1], YELLOW, two)
        txt(ax, 4.25, 0.95, 'one copy', part * two * (1 - B.q(9, c_sph - 0.4, 0.4)), size=26, color=BLUE, ha='center')
        txt(ax, 11.75, 0.95, 'the other', part * two * (1 - B.q(9, c_sph - 0.4, 0.4)), size=26, color=PURPLE, ha='center')
    d = B.q(9, c_sph + 0.2, 1.0)
    if d <= 0:
        return
    V, D, F = dodecahedron()
    k = 0
    # turn the axis of the chosen pair of faces to lie across the picture, a little toward the eye
    ax_to = np.array([0.90, 0.14, 0.42])
    ax_to /= np.linalg.norm(ax_to)
    v = np.cross(D[k], ax_to)
    R0 = about(v / (np.linalg.norm(v) + 1e-12), math.acos(np.clip(D[k] @ ax_to, -1, 1)))
    sway = about(np.array([0, 1.0, 0]), 0.22 * math.sin(0.55 * (u - c_sph)))
    R = sway @ R0
    sc = 3.0 * (0.55 + 0.45 * d)
    S = Lit(R, 8.0, 4.5, sc, 0.10)
    glass = 0.20
    S.faces([V[f] for j, f in enumerate(F) if j not in (k, k + 6)], [mix(PALE, DEEP, 0.4)] * 10, a=glass, spec=0.15, amb=0.5)
    lit = B.q(9, c_dod + 0.2, 0.6)
    S.faces([V[F[k]]], [YELLOW], a=0.75 * lit + glass * (1 - lit), spec=0.1, amb=0.6)
    S.faces([V[F[k + 6]]], [PURPLE], a=0.75 * lit + glass * (1 - lit), spec=0.1, amb=0.6)
    seen = set()
    for f in F:
        for i in range(5):
            e = tuple(sorted((int(f[i]), int(f[(i + 1) % 5]))))
            if e not in seen:
                seen.add(e)
                S.tube(np.linspace(V[e[0]], V[e[1]], 5), 0.022, GOLD, sides=6, closed=False, bias=0.01)
    # the exit face carried to the opposite one, turning by a tenth as it goes
    c = V[F[k]].mean(0)
    w1, w2 = B.q(9, c_leave, 1.2), B.q(9, max(c_leave + 1.25, c_back), 1.2)                   # out through one face, back in through the opposite one
    if 0 < w1 and w2 < 1:
        q = c * 1.55 * w1 if w2 <= 0 else -c * 1.55 * (1 - w2)
        S.ball(q, 0.085, WHITE, n=8, bias=0.05)
    slide, tw = B.q(9, c_tenth - 1.1, 1.1), B.q(9, c_tenth, 1.3)
    if slide > 0:
        Pn = (V[F[k]] - c) @ about(D[k], math.pi / 5 * tw).T + c * (1 - 2 * slide)
        S.tube(np.concatenate([np.linspace(Pn[i], Pn[(i + 1) % 5], 6)[:-1] for i in range(5)]), 0.036, YELLOW, sides=7, bias=0.06)
        S.ball(Pn[0], 0.06, WHITE, n=7, bias=0.09)
        if slide >= 0.98:
            q = S.project(-c[None])[0]
            txt(ax, q[0] - 0.9, 1.0, 'a tenth of a turn', B.q(9, c_tenth, 0.5) * end * (1 - by(t, cue(B, 9, 'some can') - 0.6)), size=26, color=YELLOW, ha='center')
    # a loop that cannot be pulled shut: through the middle, out by one face and in by the opposite one; pull, and it only goes tight
    t0 = cue(B, 9, 'every loop')
    lp = ease((t - t0) / 1.0)
    if lp > 0:
        w = np.linspace(-1, 1, 60)
        side = np.cross(c, [0.3, 1.0, 0.2])
        side = side / np.linalg.norm(side)
        pull = 0.55 * (0.5 + 0.5 * math.cos(2.1 * max(0.0, t - t0 - 1.0))) if t > t0 + 1.0 else 0.55
        curve = w[:, None] * c + (pull * (1 - w ** 2))[:, None] * side
        m = max(2, int(60 * lp))
        S.tube(curve[:m], 0.030, WHITE, sides=7, closed=False, bias=0.08)
        run = c * (2 * (((t - t0) * 0.45) % 1.0) - 1)
        S.ball(run + pull * (1 - (run @ c / (c @ c)) ** 2) * side, 0.075, YELLOW, n=8, bias=0.12)
        txt(ax, 15.4, 0.95, "closed, but it can't be pulled shut", by(t, cue(B, 9, 'some can') - 0.1, 0.7) * end, size=26, color=WHITE, ha='right')
    S.draw(ax, d * end, fog=0.35, zr=(-1.1, 1.0))


# --------------------------------------------------------------------------------------------------------- the Grassmannian

def seed_arrows(b):
    """The arrows of the rectangle seed of Gr(3, b + 4), the 2 x b grid (GrassmannE8.lean `arrow`): (row, column) pairs."""
    A = []
    for i in range(2):
        for j in range(b):
            if i == 0:
                A.append(((0, j), (1, j)))
            if j + 1 < b:
                A.append(((i, j), (i, j + 1)))
            if i == 1 and j >= 1:
                A.append(((1, j), (0, j - 1)))
    return A


@lru_cache(maxsize=None)
def grid_links(n):
    """Which of the 2 (n - 1) loops (i, i + 1; j, j + 1) on the page link, by Gauss's integral between two nearby pages."""
    def gauss(A, C):
        da, dc = np.roll(A, -1, 0) - A, np.roll(C, -1, 0) - C
        r = (A + da / 2)[:, None] - (C + dc / 2)[None]
        return (np.einsum('ijk,ijk->ij', r, np.cross(da[:, None], dc[None])) / np.linalg.norm(r, axis=2) ** 3).sum() / (4 * math.pi)
    b = n - 1
    idx = [(i, j) for i in range(2) for j in range(b)]
    P0 = [flat(*loop((i, j, i + 1, j + 1), n, math.pi - 0.15, N=120)) for i, j in idx]
    P1 = [flat(*loop((i, j, i + 1, j + 1), n, math.pi + 0.15, N=120)) for i, j in idx]
    V = np.array([[gauss(p, q) for q in P1] for p in P0])
    W = np.round(V).astype(int)
    M = W + W.T
    return idx, M


def grassmann(ax, t, B):
    if not B.on(10) or B.on(11):
        return
    u = t - B.s(10)
    end = 1 - B.q(10, B.e(10) - B.s(10) - 0.6, 0.6)
    a = B.q(10, 0.0, 0.7) * end
    c_gr, c_ph, c_chk = (cue(B, 10, f) - B.s(10) for f in ('the Grassmannian', 'where physicists', 'and the project'))
    join = B.q(10, c_chk - 1.9, 1.5)
    more = B.q(10, c_chk + 0.3, 1.8)
    D = 1.22
    gl, gr = lerp(4.1, 8.0, join), lerp(11.9, 8.0, join)
    shift = -2.0 * D * more                                       # room for the later rungs
    gy = lerp(2.12, 4.1, join)
    zoom = lerp(1.0, 1.72, join) * lerp(1, 0.77, more)
    pos = lambda cx, i, j: (cx + shift * zoom + (j - 1.5) * D * zoom, gy + (0.5 - i) * D * zoom)
    top = 1 - B.q(10, c_chk - 2.2, 0.9)
    idx, M = grid_links(5)
    lg = B.q(10, 0.5, 2.0)
    s = math.pi / 2
    if top > 0:
        S = Lit(view(math.pi / 2 + 0.3 * math.sin(0.4 * u), 0.72), 4.1, 5.85, 1.12, 0.10)
        put_page(S, 5, math.pi, s, a=0.34, nr=12, ne=8)
        put_link(S, 5, s, r=0.075)
        for k, (i, j) in enumerate(idx):
            g = stagger(lg, k, 8, 0.6)
            if g > 0.02:
                P = smooth(flat(*loop((i, j, i + 1, j + 1), 5, math.pi, N=26), s), 7)
                m = max(4, int(len(P) * g))
                S.tube(P[:m], 0.05, LOOPC[k], sides=7, closed=g >= 0.999, bias=0.06)
        S.draw(ax, a * top)
    # the grid of links
    ga = a
    for p in range(8):
        for q in range(p + 1, 8):
            if M[p, q]:
                g = min(stagger(lg, p, 8, 0.6), stagger(lg, q, 8, 0.6))
                (x0, y0), (x1, y1) = pos(gl, *idx[p]), pos(gl, *idx[q])
                ax.plot([x0, x1], [y0, y1], color=GOLD, lw=3.4 + 3 * join, alpha=(0.8 - 0.25 * join) * ga * g, zorder=2, solid_capstyle='round')
    for k in range(8):
        g = stagger(lg, k, 8, 0.6)
        x0, y0 = pos(gl, *idx[k])
        ax.plot([x0], [y0], 'o', ms=17 + 30 * join, color=LOOPC[k], alpha=ga * g * (1 - 0.55 * join), zorder=4 if join < 0.5 else 3, mec='none')
    # eight particles, and the triples of them that make the Grassmannian's first set of coordinates
    r = B.q(10, c_gr - 1.0, 1.0) * end
    if r > 0:
        if top > 0:
            c = (11.9, 5.75)
            for k in range(8):
                th = math.pi / 2 - 2 * math.pi * k / 8 - math.pi / 8
                e = np.exp(1j * th)
                f = (u * 0.55 + 0.13 * k) % 1.0
                ax.plot([c[0] + 0.85 * e.real, c[0] + 2.05 * e.real], [c[1] + 0.85 * e.imag, c[1] + 2.05 * e.imag], color=WHITE, lw=2.6, alpha=0.85 * r * top)
                w = 2.05 - 1.2 * f if k < 3 else 0.85 + 1.2 * f
                glowdot(ax, c[0] + w * e.real, c[1] + w * e.imag, TEAL, r * top, ms=7, r=2)
                txt(ax, c[0] + 2.32 * e.real, c[1] + 2.32 * e.imag, str(k + 1), r * top, size=22, color=GREY, ha='center', slide=0)
            for q in range(6, 0, -1):
                ax.add_patch(mp.Circle(c, 0.85 * (1 + 0.06 * q), color=TEAL, alpha=0.05 * r * top, lw=0))
            ax.add_patch(mp.Circle(c, 0.85, fc=mix(TEAL, BG, 0.55), ec=TEAL, lw=2.4, alpha=r * top, zorder=4))
        cols = 4 + (4 if more > 0 else 0)
        rg = B.q(10, c_gr - 0.6, 1.8)
        for (p, q) in seed_arrows(cols):
            f = 1.0
            far = max(p[1], q[1])
            if far > 3:
                f = stagger(more, far - 4, 4, 0.6) * (1 - 0.2 * (far - 3))
            else:
                f = min(1, stagger(rg, 2 * far, 8, 0.6))
            (x0, y0), (x1, y1) = pos(gr, *p), pos(gr, *q)
            L = math.hypot(x1 - x0, y1 - y0)
            m = 0.40 * zoom / L
            arrow(ax, lerp(x0, x1, m), lerp(y0, y1, m), lerp(x0, x1, 1 - m), lerp(y0, y1, 1 - m), r * f, color=TEAL, lw=2.2, head=15, zorder=5)
        for i in range(2):
            for j in range(cols):
                f = stagger(rg, 2 * j + i, 8, 0.6) if j < 4 else stagger(more, j - 4, 4, 0.6) * (1 - 0.2 * (j - 3))
                if f <= 0:
                    continue
                x0, y0 = pos(gr, i, j)
                n = 8 if j < 4 else j + 5
                tri = (1, 2, j + 4) if i == 0 else (1, j + 3, j + 4)
                e = np.exp(1j * (math.pi / 2 - 2 * math.pi * np.arange(n) / n - math.pi / n)) * 0.36 * zoom
                ax.add_patch(mp.Circle((x0, y0), 0.40 * zoom, fc=BG, ec=TEAL, lw=1.6, alpha=r * f, zorder=6))
                ax.plot(x0 + 0.86 * e.real, y0 + 0.86 * e.imag, 'o', ms=3.2, color=GREY, alpha=r * f, zorder=7)
                w = e[[v - 1 for v in tri]] * 0.86
                ax.fill(x0 + w.real, y0 + w.imag, color=LOOPC[4 * i + j] if j < 4 else TEAL, alpha=0.85 * r * f, zorder=7, lw=0)
    b = B.q(10, c_chk, 0.8) * end
    txt(ax, 8.0, 7.2, 'the same grid, at every rung: proved', b, size=30, color=GREEN, ha='center')
    txt(ax, 8.0, 1.75, "the links by Sebastiani and Thom's rule, up to signs", b, size=22, color=GREY, ha='center')
    txt(ax, 4.1, 0.86, 'which loop links which', a * (1 - B.q(10, c_chk - 2.4, 0.5)) * B.q(10, 0.6, 0.6), size=24, color=GREY, ha='center')
    txt(ax, 11.9, 0.86, 'triples of eight particles', r * (1 - B.q(10, c_chk - 2.4, 0.5)), size=24, color=GREY, ha='center')


# --------------------------------------------------------------------------------------------------------- the associahedron

@lru_cache(maxsize=None)
def associahedron():
    """Loday's points for the 14 triangulations of the hexagon, in three dimensions; edges are single flips, faces are single diagonals."""
    n = 6
    diags = [(i, j) for i in range(n) for j in range(i + 2, n) if not (i == 0 and j == n - 1)]
    cross = lambda d, e: (d[0] < e[0] < d[1] < e[1]) or (e[0] < d[0] < e[1] < d[1])
    tris = [T for T in itertools.combinations(diags, 3) if not any(cross(d, e) for d, e in itertools.combinations(T, 2))]
    sides = {(i, i + 1) for i in range(n - 1)} | {(0, n - 1)}
    pts, cells = [], []
    for T in tris:
        E = sides | set(T)
        tr = [c for c in itertools.combinations(range(n), 3) if all(p in E for p in itertools.combinations(c, 2))]
        cells.append(tr)
        pts.append([(c[1] - c[0]) * (c[2] - c[1]) for i in range(1, n - 1) for c in tr if c[1] == i])
    P = np.array(pts, float)
    P -= P.mean(0)
    P = P @ np.linalg.svd(P, full_matrices=False)[2][:3].T
    P /= np.linalg.norm(P, axis=1).max()
    if np.linalg.det(np.linalg.svd(P, full_matrices=False)[2]) < 0:
        P = P * [1, 1, -1]
    E = [(i, j) for i in range(14) for j in range(i + 1, 14) if len(set(tris[i]) & set(tris[j])) == 2]
    F = []
    for d in diags:
        idx = np.array([k for k, T in enumerate(tris) if d in T])
        c = P[idx].mean(0)
        nrm = np.linalg.svd(P[idx] - c)[2][2]
        nrm = nrm if nrm @ c > 0 else -nrm
        e1 = (P[idx[0]] - c) / np.linalg.norm(P[idx[0]] - c)
        e2 = np.cross(nrm, e1)
        F.append(idx[np.argsort(np.arctan2((P[idx] - c) @ e2, (P[idx] - c) @ e1))])
    walk, seen = [0], {0}                                          # a walk over the corners along edges
    adj = {k: [j for e in E for j in e if k in e and j != k] for k in range(14)}

    def go(k):
        if len(walk) == 14:
            return True
        for j in adj[k]:
            if j not in seen:
                seen.add(j)
                walk.append(j)
                if go(j):
                    return True
                seen.discard(j)
                walk.pop()
        return False
    go(0)
    return P, E, F, tris, cells, walk


def branching(ax, cx, cy, r, k0, k1, f, a):
    """The hexagon cut by three diagonals and, across it, the tree of six particles; between two corners one diagonal turns."""
    _, _, _, tris, cells, _ = associahedron()
    V = np.exp(1j * (math.pi / 2 - 2 * math.pi * np.arange(6) / 6 + math.pi / 6)) * r
    ax.fill(cx + V.real, cy + V.imag, color='#1c2a3f', alpha=a, lw=0, zorder=2)
    ax.plot(cx + np.append(V, V[0]).real, cy + np.append(V, V[0]).imag, color=DIM, lw=2, alpha=a, zorder=3)
    same = set(tris[k0]) & set(tris[k1])
    for d in same:
        ax.plot(cx + V[list(d)].real, cy + V[list(d)].imag, color=BLUE, lw=2.4, alpha=0.8 * a, zorder=3)
    if k0 != k1:
        o, w = (set(tris[k0]) - same).pop(), (set(tris[k1]) - same).pop()
        p = [V[o[i]] + (V[w[i]] - V[o[i]]) * f for i in (0, 1)]
        ax.plot([cx + p[0].real, cx + p[1].real], [cy + p[0].imag, cy + p[1].imag], color=YELLOW, lw=3, alpha=a, zorder=3)
    k = k0 if f < 0.5 or k0 == k1 else k1                          # the inner branch shrinks to a crossing, then opens the other way
    cen = {c: V[list(c)].mean() for c in cells[k]}
    moved = [c for c in cells[k] if c not in cells[k1 if k == k0 else k0]]
    if moved:
        mid, g = np.mean([cen[c] for c in moved]), ease(abs(2 * f - 1))
        for c in moved:
            cen[c] = mid + (cen[c] - mid) * g
    for c, e in itertools.combinations(cells[k], 2):
        if len(set(c) & set(e)) == 2:
            ax.plot([cx + cen[c].real, cx + cen[e].real], [cy + cen[c].imag, cy + cen[e].imag], color=WHITE, lw=3.4, alpha=a, zorder=5, solid_capstyle='round')
    for i in range(6):
        s_ = {i, (i + 1) % 6}
        c = next(c for c in cells[k] if s_ <= set(c))
        m = (V[i] + V[(i + 1) % 6]) / 2 * 1.32
        ax.plot([cx + cen[c].real, cx + m.real], [cy + cen[c].imag, cy + m.imag], color=WHITE, lw=3.4, alpha=a, zorder=5, solid_capstyle='round')
    for i in range(6):
        m = (V[i] + V[(i + 1) % 6]) / 2 * 1.36
        glowdot(ax, cx + m.real, cy + m.imag, TEAL, a, ms=8, r=2)


def blocks(ax, cx, cy, d, color, a, u=0.085):
    """The weight of a piece of dimension d: four to the power d little blocks, a dot, a row, a square, a cube."""
    n = [1, 4, 4, 4][d]
    for k in range(4 if d == 3 else 1):
        for j in range(4 if d >= 2 else 1):
            for i in range(n):
                x = cx + (i - (n - 1) / 2) * 1.35 * u + (k - 1.5) * 0.7 * u * (d == 3)
                y = cy + (j - 1.5) * 1.35 * u * (d >= 2) + (k - 1.5) * 0.7 * u * (d == 3)
                ax.add_patch(mp.Rectangle((x - u / 2, y - u / 2), u, u, fc=mix(color, BG, 0.45 - 0.15 * k if d == 3 else 0), ec=BG, lw=0.4, alpha=a, zorder=4))


Q5 = 5.0


def moments():
    """The two sides at q = 5: 14 + 21 * 4 + 9 * 16 + 64, and the mean of (6 - 2 sqrt5 cos t)^3 by the running integral."""
    _, E, F, tris, _, _ = associahedron()
    parts = [len(tris), len(E) * (Q5 - 1), len(F) * (Q5 - 1) ** 2, (Q5 - 1) ** 3]
    th = np.linspace(0, math.pi, 801)
    f = (Q5 + 1 - 2 * math.sqrt(Q5) * np.cos(th)) ** 3 * (2 / math.pi) * np.sin(th) ** 2
    run = np.concatenate([[0], np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(th))])
    return parts, th, run


def scattering(ax, t, B):
    if not B.on(11):
        return
    u = t - B.s(11)
    a = B.q(11, 0.0, 0.8)
    P, E, F, tris, cells, walk = associahedron()
    parts, th, run = moments()
    c_pro, c_sum, c_avg, c_one, c_all, c_law, c_small, c_gap = (cue(B, 11, f) - B.s(11) for f in (
        'Give its', 'add up', 'an average', 'the one state', 'from all the rest', 'if the rest', 'The nearest', 'the gap'))
    c_k = [cue(B, 11, f) - B.s(11) - 0.15 for f in ('corners, edges', 'edges, faces', 'faces and', 'inside their')]
    gone = B.q(11, c_law - 0.2, 0.5)
    away = B.q(11, c_law, 0.9)                               # the last sentences: only the distances stay
    aside = B.q(11, c_pro, 1.0)
    cx, cy, sc = lerp(4.1, 3.35, aside), 4.75, lerp(2.75, 2.35, aside)
    S = Lit(rot3(0.32 * t, 0.42), cx, cy, sc, 0.10)
    kind = [B.q(11, x, 0.5) for x in c_k]       # corners, edges, faces, body counted
    apart = 0.26 * (B.q(11, c_k[2], 0.8) - B.q(11, c_avg, 1.0))
    cols = [mix(TEAL, BLUE, (k % 3) / 3) if len(f) == 5 else mix(PURPLE, BLUE, 0.25) for k, f in enumerate(F)]
    polys = [P[f] + apart * P[f].mean(0) / np.linalg.norm(P[f].mean(0)) for f in F]
    pulse = lambda k: math.sin(math.pi * min(1.0, max(0.0, (u - c_k[k] + 0.1) / 0.9)))
    cols = [mix(c, WHITE, 0.45 * pulse(2)) for c in cols]
    layer = 6.0
    S.faces(polys, cols, layer=layer, spec=0.28, amb=0.34)
    if apart > 0.02:                                               # the inside, a smaller copy, seen between the parted faces
        S.faces([0.72 * P[f] for f in F], [mix(BLUE, WHITE, 0.5 * pulse(3))] * 9, layer=1.0, spec=0.2, amb=0.4)
    near = set()                                                   # edges and corners on the side of the eye are drawn above the closed faces
    for f in F:
        if (P[f].mean(0) @ S.R.T)[2] > 0 and (np.cross(P[f[1]] - P[f[0]], P[f[2]] - P[f[1]]) @ S.R.T)[2] * np.sign(np.cross(P[f[1]] - P[f[0]], P[f[2]] - P[f[1]]) @ P[f].mean(0)) > 0:
            near |= set(int(q) for q in f)
    top = lambda *q: 9.0 if apart < 0.02 and all(j in near for j in q) else 0.0
    for i, j in E:
        S.tube(np.linspace(P[i], P[j], 6), 0.022 * (1 + 0.9 * pulse(1)), mix(mix(GOLD, WHITE, 0.2), WHITE, 0.6 * pulse(1)), sides=6, closed=False, over=top(i, j))
    for k in range(14):
        S.ball(P[k], 0.05 * (1 + 0.8 * pulse(0)), mix(GOLD, YELLOW, pulse(0)), n=6, over=top(k) + 0.1)
    step = min(12.999, max(0.0, (u - 0.5) / 0.75))
    i, f = int(step), ease((step - int(step) - 0.25) / 0.65)
    w = lerp(P[walk[i]], P[walk[i + 1]], f)
    wa = a * (1 - aside)
    if wa > 0:
        S.ball(w, 0.085, YELLOW, n=8, over=top(walk[i], walk[i + 1]) + 0.3)
    S.draw(ax, a * (1 - gone), fog=0.35, zr=(-1.1, 1.0))
    if wa > 0:
        halo(ax, S, w, YELLOW, wa)
        branching(ax, 11.7, 4.9, 1.95, walk[i], walk[i + 1], f, wa * B.q(11, 0.3, 0.8))
        txt(ax, 4.1, 0.85, 'the associahedron', wa * B.q(11, 0.6, 0.6), size=24, color=GREY, ha='center')
    # left bar: the pieces with their weights; right bar: the running average of the distance cubed
    unit = 5.6 / sum(parts)
    b = B.q(11, c_k[0] - 0.4, 0.7) * (1 - gone)
    names = ['corners', 'edges', 'faces', 'inside']
    pc = [GOLD, mix(GOLD, WHITE, 0.45), TEAL, BLUE]
    if b > 0:
        X, y0 = 9.0, 1.75
        ax.plot([X - 0.5, X + 1.9], [y0 - 0.03] * 2, color=DIM, lw=2, alpha=b)
        for k in range(4):
            h = parts[k] * unit * kind[k]
            ax.add_patch(mp.Rectangle((X - 0.36, y0), 0.72, h, color=pc[k], alpha=0.92 * b, lw=0, zorder=3))
            if kind[k] > 0:
                blocks(ax, X - 0.95, y0 + max(h, 0.05) / 2, k, pc[k], b * kind[k])
                txt(ax, X - 1.45, y0 + max(h, 0.05) / 2, names[k], b * kind[k], size=24, color=pc[k], ha='right', slide=0)
            y0 += h
        sw = B.q(11, c_one, c_law - 1.7 - c_one)
        v = float(np.interp(sw * math.pi, th, run)) * unit
        ax.add_patch(mp.Rectangle((X + 1.06, 1.75), 0.72, v, color=GREEN, alpha=0.92 * b, lw=0, zorder=3))
        txt(ax, X + 1.42, 1.38, 'average', b * B.q(11, c_avg, 0.6), size=24, color=GREEN, ha='center')
        lv = B.q(11, c_law - 1.9, 0.4)
        if lv > 0:
            ax.plot([X - 0.6, X + 2.0], [1.75 + sum(parts) * unit] * 2, color=WHITE, lw=2, ls=(0, (4, 3)), alpha=b * lv, zorder=5)
    # the states: one that every step leaves alone, and the rest inside the band
    g = B.q(11, c_avg + 0.3, 0.8)
    if g > 0:
        X0, X1, yb = lerp(11.3, 1.6, away), lerp(14.75, 14.3, away), lerp(3.0, 3.1, away)
        edge = 2 * math.sqrt(Q5)
        xs = lambda v: X0 + (X1 - X0) * (v + edge) / (Q5 + 1 + edge)
        c = np.linspace(0, math.pi, 120)
        hh = lerp(1.5, 2.6, away)
        ax.plot([X0 - 0.2, X1 + 0.25], [yb, yb], color=DIM, lw=2, alpha=g)
        ax.fill(xs(edge * np.cos(c)), yb + hh * np.sin(c), color=PURPLE, alpha=0.42 * g, lw=0)
        ax.plot(xs(edge * np.cos(c)), yb + hh * np.sin(c), color=PURPLE, lw=2.4, alpha=g)
        glow(ax, [xs(6), xs(6)], [yb, yb + 1.35 * hh], GREEN, g, lw=4)
        sw = B.q(11, c_one, c_law - 1.7 - c_one)
        lam = edge * math.cos(math.pi * sw) if away <= 0 else lerp(edge * math.cos(math.pi * sw), edge, B.q(11, c_small - 0.1, 1.0))
        yy = yb - 0.45
        col = B.q(11, c_gap - 0.15, 0.4)
        cc = mix(WHITE, YELLOW, col)
        glowdot(ax, xs(lam), yb, cc, g, ms=10)
        ax.annotate('', (xs(lam), yy), (xs(6), yy), arrowprops=dict(arrowstyle='<->', color=cc, lw=2.6 + 1.4 * col, alpha=g, shrinkA=0, shrinkB=0))
        txt(ax, xs(6), yb + 1.35 * hh + 0.35, 'never changes', g, size=24, color=GREEN, ha='center')
        spread = B.q(11, c_law + 0.3, 1.6)                                # the rest, spread by the law the average is taken over
        for i in range(27):
            v = edge * (2 * (i + 0.5) / 27 - 1)
            top = hh * math.sqrt(1 - (v / edge) ** 2)
            for j in range(int((top - 0.08) / 0.2)):
                al = spread * ease((3.4 * spread - 0.2 * j - 0.05 * abs(i - 13)) / 0.5) * away
                if al > 0:
                    w_ = 0.045 * math.sin(3.1 * u + 1.7 * i + 2.3 * j)
                    ax.plot([xs(v) + w_], [yb + 0.16 + 0.2 * j + 0.03 * math.sin(2.3 * u + 2.9 * i + j)], 'o', ms=4.6, color=mix(PURPLE, WHITE, 0.45), alpha=0.75 * al, mec='none', zorder=2)
        txt(ax, xs(0), yb + 0.60 * hh, 'the rest', g * (1 - gone), size=24, color=WHITE, ha='center', slide=0)
        txt(ax, xs(0), yb + 0.31 * hh, '(semicircle law)', g * (1 - gone), size=20, color=WHITE, ha='center', slide=0)
        txt(ax, xs(0), yb + hh + 0.4, 'the rest (semicircle law)', g * ease((away - 0.3) / 0.5) * (1 - B.q(11, c_gap, 0.6)), size=28, color=WHITE, ha='center', slide=0)
        xm = (xs(lam) + xs(6)) / 2
        txt(ax, min(xm, 14.4), yy - 0.42, 'distance, cubed', g * (1 - gone), size=24, color=cc, ha='center')
        txt(ax, xm, yy - 0.5, 'the gap', col, size=38, color=YELLOW, ha='center')
        near = 0.6005 * ease((u - c_gap + 0.5) / (B.e(11) - B.s(11) + 1.05 - c_gap))      # it comes to rest where p3_gap's `hill` stands
        if near > 0:
            h_ = 9 * lerp(1.0, 0.52, near)
            mx, my = lerp(8.0, xm - 0.6, near), lerp(4.5, yb + 0.9, near)
            ax.set_xlim(mx - h_ * 8 / 9, mx + h_ * 8 / 9)
            ax.set_ylim(my - h_ / 2, my + h_ / 2)


def draw(fig, t, B):
    ax = world(fig)
    heading(ax, 'What does the space of all lattices look like?', B.a(0, 0.8) * (1 - B.q(1, 0.6, 0.8)))
    opening(ax, t, B)
    if B.on(1) and t < B.s(7) + 0.8:
        one_lattice(fig, ax, t, B)
    page_beat(ax, t, B)
    ladder(ax, t, B)
    poincare(ax, t, B)
    grassmann(ax, t, B)
    scattering(ax, t, B)
