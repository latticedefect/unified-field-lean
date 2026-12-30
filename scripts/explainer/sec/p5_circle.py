"""Cutting the circle. One function of one complex number holds both roads of the film: the chain of a prime's steps, 1 + x + x^2 + ... Out along the real line
(a zoom) every arrow points the same way, so it only grows: the even state, light. Round the circle (a turn) the same chain curls, and it closes exactly at the
points of a cut of the circle: every other state inside the edge, matter. The viewer should leave having SEEN why: the height of the landscape is how far the chain
gets, and a chain of equal turns closes when the turns add up to whole circles. Cut into thirty, the same function holds E eight's eight angles, and its fifth
powers' shadows are the golden ratio and its mirror: that split is the fold of the next chapter.

Claims:
- one step takes each of the 240 points to the next on its ring, thirty steps bring every one home, eight rings of thirty, no shorter way home
  -> .lake/ym_gap/YMGap/PetrieRings.lean: ring_step, cox_pow_thirty, eight_rings, ring_period, root_orbit (the element there is an isometry of E8 with characteristic
  polynomial Phi_30; the drawing uses the product of eight simple reflections, whose polynomial is Phi_30 by Vendor/Nov01/E8Arithmetic.lean: coxE8_charpoly_vendored)
- the picture of the rings in the plane -> computed here from the 240 roots (p4_join.e8_roots); PetrieRings.lean, "What this settles and what it does not": the picture itself is not
  proved, only the rings
- four flat planes, turned by 1, 7, 11 and 13 notches of thirty (and each backwards: eight angles) -> E8Arithmetic.lean: coxE8_eigenvalue_iff_vendored, e8Exponents_eq_units_vendored;
  the planes drawn are the real and imaginary parts of the eigenvectors, computed
- strides that visit all thirty points are those prime to thirty -> classical (a unit mod 30); the same eight: e8Exponents_eq_units_vendored
- the step is a matrix of whole numbers, so with one of the eight angles it has all eight, and eight directions are then full -> coxE8_charpoly_vendored (the thirtieth cyclotomic polynomial
  is irreducible over the fractions, of degree eight)
- every cut of the circle is the union of the families, one for each divisor -> Mathlib Polynomial.prod_cyclotomic_eq_X_pow_sub_one; used through BoostCyclotomic.lean: prod_eval
- "stack up its steps": Hecke's operator at the prime's k-th power, all lattices of index p^k at once, not the step repeated k times (BoostRotation.lean: heckePow); drawn at the prime two for k = 5,
  1, 3, 7, 15, 31, 63 lattices, computed. What a state picks up is, up to one overall factor (none for the even
  state, one of size sqrt(q)^k for a state on the circle), a chain of k + 1 terms, each the last times one number ->
  Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean: heckePow_vacuum, heckePow_rotation;
  Vendor/Whole/Dec25/BoostCyclotomic/BoostCyclotomic.lean: cChar_geom (the number is x = e^(2z), the ratio of the two roots: the prime itself for the even state)
- positive real number (the road to the right of the crossing, x > 1 in the Lean): the chain only grows, and is never zero -> boostChar_rapidity_cyclotomic, boost_factor_pos, boostChar_ne_zero
  (at x = -1 six arrows do cancel: that well lies on the grey real line, on the left)
- on the circle: zero exactly when the turn is a cut of the circle whose number divides the number of arrows, home left out -> su2Char_cyclotomic, su2Char_eq_zero_iff
- one function, a product of the cyclotomic pieces -> cChar_cyclotomic
- every other state is on the circle only as long as it is inside the edge (a theorem for curves, open for the notes of the billiard) -> angle_of_ramanujan
- "light" and "matter" are the project's names for the even state and for the others inside the edge -> BoostRotation.lean module text (vacuum_eq, angle_of_ramanujan), README "One rapidity"
- a stack of thirty has 29 zeros; the eight that need all thirty are the eight angles of E8 -> cChar_cyclotomic at k = 29 with coxE8_charpoly_vendored
- six steps are a fifth of a turn; a fifth's shadow and its mirror's add to 1/phi, two fifths' to -phi -> PetrieRings.lean: two_cos_fifth, exponent_split, gold_golden;
  E8Arithmetic.lean: golden_of_cyclotomic_five_vendored
- the eight angles fall into two fours, 1, 11, 19, 29 and 7, 13, 17, 23 -> exponent_split, exponent_classes, eigen_split
- height is log(1 + |sum|), so that the climb fits on the page -> drawing choice, said on screen
Changed 27 December (script edit): a breath after "they're full" and after the Wick rotation.
"""
from matplotlib.artist import Artist
from matplotlib.transforms import IdentityTransform
from kit import *
from engine import cue as word_at
from p4_join import rose, e8_roots, CX, CY

TITLE = 'Cutting the circle'
BEATS = [
    "But watch one point. It has moved one place along its ring, and thirty steps bring it home. They all do that, on all eight rings.",
    ("And this is only one flat shadow. Eight dimensions have room for four. The same step turns the first by one notch in thirty, and the others by seven, by eleven, "
     "by thirteen.", 0.3),
    ("Why those? Go round a circle of thirty in strides of seven, and you touch every point before you're home. In strides of five, you miss most of them. The strides that "
     "miss nothing are these four, forwards and backwards. That's eight. And the step is made of whole numbers, so if it has one of them, it has them all. Eight directions, and "
     "they're full.", 0.8),
    "Sort the points of a cut circle by how many steps each one needs to come home. The halfway point needs two. The triangle's other corners need three, the pentagon's five. "
    "And eight need all thirty. These families are called cyclotomic, from the Greek for cutting a circle, and every cut is made of them.",
    "Now go back to a prime, and stack up its steps: every lattice five steps down, all at once. What a state picks up is a chain of arrows, each one the last, multiplied by "
    "the same number.",
    ("Let that number be positive and real, a zoom, and the arrows line up. The chain can only grow. Put it on the circle, a turn, and the chain curls. Six arrows, each a sixth of a turn: "
     "it closes on itself, and the sum is nothing.", 1.0),
    "So try every number in the plane, and let the height be how far the chain gets. It's one landscape, and two roads cross on it.",
    "Take the straight one, out along the real line to the right. Every arrow points the same way, so it climbs, and it never touches the ground. The primes stand along this road. "
    "It's the state that every step leaves alone: light.",
    ("Go back to the crossing, and turn. The ring road falls. It touches the ground wherever the chain closes, at every point of the cut but home, and nowhere else. Every other state, "
     "as long as it stays inside the edge, lives here. Call that matter. And that corner, from one road to the other, is the Wick rotation, inside one function.", 0.8),
    "With thirty arrows, there are twenty-nine wells. The eight that need all thirty are E eight's angles.",
    "Now take six of its steps at once, and one notch becomes a fifth of a turn. Add its shadow to its mirror's, and you get one over the golden ratio. Four of the eight land "
    "there. The other four land on two fifths, and give minus the golden ratio.",
    "Eight angles, in two fours: one golden, and one its mirror. So E eight has a crease. Fold it.",
]


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    return ease((t - t0) / d)


PALE = '#cfe3ee'
NOTCH = 2 * math.pi / 30
EXPS = (1, 7, 11, 13)
FAM = {1: GREY, 2: PURPLE, 3: TEAL, 5: PINK, 6: '#6f8fd6', 10: '#c98a5e', 15: '#7f9f5a', 30: WHITE}
ORDER = [30 // math.gcd(j, 30) for j in range(30)]                    # how many steps the point j of thirty needs to come home
EIGHT = [j for j in range(30) if ORDER[j] == 30]
GOLDEN = [j for j in EIGHT if j % 5 in (1, 4)]                        # exponent_split: +-1 mod 5 golden, +-2 mod 5 its mirror


# --------------------------------------------------------------------------------------------------- E eight's four planes

@lru_cache(maxsize=1)
def planes():
    """The 240 roots in the four planes of the step: {m: (240, 2)}, the outermost at distance 1; the step turns the plane m by m notches. Also the step as a permutation, the
    root that is followed, and the pairs of roots at sixty degrees. Plane 1 is exactly the shared rose."""
    V, P = e8_roots()
    pos = V[V @ np.array([1.0, 2.13, 4.71, 9.37, 19.1, 41.3, 83.7, 170.9]) > 0]
    sums = {tuple(np.round(p + q, 3)) for p in pos for q in pos}
    C = np.eye(8)
    for r in [v for v in pos if tuple(np.round(v, 3)) not in sums]:
        C = C @ (np.eye(8) - np.outer(r, r))
    at = {tuple(np.round(v * 2).astype(int)): i for i, v in enumerate(V)}
    step = np.array([at[tuple(np.round(v * 2).astype(int))] for v in V @ C])                 # v -> C^(-1) v, which turns the planes to the left
    w, U = np.linalg.eig(C)
    Q = {1: P}
    for m in EXPS[1:]:
        z = U[:, int(np.argmin(np.abs(np.angle(w) - m * NOTCH)))]
        c = V @ z
        Q[m] = np.column_stack([c.real, c.imag]) / np.abs(c).max()
    for m in EXPS:                                                                           # the step is a turn by m notches: checked every time this is computed
        c = Q[m] @ np.array([1, 1j])
        assert np.abs(c[step] - c * np.exp(1j * m * NOTCH)).max() < 1e-9
    rad = np.min([np.hypot(*Q[m].T) for m in EXPS], axis=0)
    ring = np.nonzero(rad > rad.max() - 1e-9)[0]
    k = int(ring[np.argmin(np.abs(np.angle(Q[1][ring] @ np.array([1, 1j]))))])
    for m in EXPS[1:]:                                                                       # hang the followed root at the top
        c = Q[m] @ np.array([1, 1j])
        c = c * np.exp(1j * (math.pi / 2 - np.angle(c[k])))
        Q[m] = np.column_stack([c.real, c.imag])
    i, j = np.nonzero(np.triu(np.abs(V @ V.T - 1) < 1e-9))
    return Q, step, k, (i[::3], j[::3])


def shadow(ax, m, cx, cy, R, turn=0.0, a=1.0, col=GOLD, ms=11, links=0.13, zorder=3):
    """The 240 points in the plane of the exponent m, turned by `turn`."""
    if a <= 0:
        return
    Q, _, _, (i, j) = planes()
    z = Q[m] @ np.array([1, 1j]) * np.exp(1j * turn) * R
    x, y = cx + z.real, cy + z.imag
    ax.add_collection(LineCollection(np.stack([np.column_stack([x[i], y[i]]), np.column_stack([x[j], y[j]])], 1), colors=mix(col, TEAL, 0.6), linewidths=0.3, alpha=links * a, zorder=zorder - 1))
    ax.scatter(x, y, s=ms, color=col, alpha=0.95 * a, lw=0, zorder=zorder)


def stepping(u, every=0.6, move=0.62):
    """How many steps have been taken u seconds after the first began, each a move and a rest."""
    if u <= 0:
        return 0.0
    k = math.floor(u / every)
    return k + ease((u / every - k) / move)


# ------------------------------------------------------------------------------------------------------------ the chain

def chain(x, n):
    """The corners of the chain 1 + x + x^2 + ... with n arrows."""
    return np.concatenate([[0], np.cumsum(np.power(complex(x), np.arange(n)))])


def draw_chain(ax, x, n, ox, oy, unit, a=1.0, col=PALE, upto=None, total=1.0, head=17, lw=3.4):
    """The chain from (ox, oy), `unit` world units long for the first arrow; `upto` arrows are out; the thick teal line is what it adds up to."""
    if a <= 0:
        return
    z = chain(x, n) * unit
    upto = n if upto is None else upto
    X, Y = ox + z.real, oy + z.imag
    L = abs(z[-1])
    if total > 0 and upto >= n:
        ax.plot([X[0], X[-1]], [Y[0] - 0.0, Y[-1]], color=TEAL, lw=9, alpha=0.38 * a * total, solid_capstyle='round', zorder=3)
    for k in range(n):
        f = min(1.0, max(0.0, upto - k))
        if f > 0:
            arrow(ax, X[k], Y[k], lerp(X[k], X[k + 1], f), lerp(Y[k], Y[k + 1], f), a, color=mix(col, WHITE, 0.25 + 0.5 * (k % 2)), lw=lw, head=head, zorder=5)
    ax.plot([X[0]], [Y[0]], 'o', ms=8, color=WHITE, alpha=a, mec='none', zorder=6)
    return L


# -------------------------------------------------------------------------------------------------------- the landscape

class Skin(Artist):
    """Smoothly shaded triangles, drawn in the order given."""

    def __init__(self, tri, col, zorder):
        super().__init__()
        self.tri, self.col = tri, col
        self.set_zorder(zorder)

    def draw(self, renderer):
        gc = renderer.new_gc()
        self._set_gc_clip(gc)
        renderer.draw_gouraud_triangles(gc, self.axes.transData.transform(self.tri.reshape(-1, 2)).reshape(-1, 3, 2), self.col, IdentityTransform())
        gc.restore()


def size(x, n):
    """|1 + x + ... + x^(n-1)|."""
    x = np.asarray(x, complex)
    d = x - 1
    near = np.abs(d) < 1e-7
    return np.where(near, float(n), np.abs((x ** n - 1) / np.where(near, 1, d)))


STOPS = [(0.0, '#f4d345'), (0.10, '#5cd0b3'), (0.45, '#1f5f78'), (1.0, '#1b3560'), (2.0, '#3b3f85'), (3.2, '#7d63ad'), (4.6, '#c9a8d8'), (6.5, '#f3e6f2')]
STOP_X, STOP_C = np.array([p for p, _ in STOPS]), np.array([rgb(c) for _, c in STOPS])
HALF = LIGHT + np.array([0, 0, 1.0])
HALF /= np.linalg.norm(HALF)
BGC = rgb(BG)
RIM = 1.16


@lru_cache(maxsize=1)
def level_lines(gap=0.25):
    """The lines of equal height of the landscape of six arrows, as paths in the plane."""
    import contourpy
    u, v = np.linspace(-1.3, 3.4, 1100), np.linspace(-1.3, 1.3, 620)
    h = np.log1p(size(u[None] + 1j * v[:, None], 6))
    G = contourpy.contour_generator(u, v, h)
    out = []
    for lev in np.arange(gap, 6.6, gap):
        for L in G.lines(lev):
            z = L[:, 0] + 1j * L[:, 1]
            if len(z) > 8:
                out.append(z[::max(1, len(z) // 260)])
    return out


class Land:
    """The landscape over the plane of the number x, seen from (yaw, pitch); height = tall * log(1 + |sum|), for a stack of six arrows sliding (`more`) to a stack of thirty.
    `tongue`: how far out the skin reaches along the real road; elsewhere it stops just past the circle."""

    def __init__(self, yaw, pitch, cx, cy, sc, rise=1.0, more=0.0, tongue=RIM, tall=0.56, rim=RIM):
        self.R, self.cx, self.cy, self.sc, self.rise, self.more, self.tongue, self.tall, self.rim = rot3(yaw, pitch), cx, cy, sc, rise, more, tongue, tall, lerp(rim, 1.08, more)

    def edge(self, al):
        """The skin's outer edge in the direction al."""
        w = 0.20
        d = np.abs((np.asarray(al) + math.pi) % (2 * math.pi) - math.pi)
        out = np.where(d < 1.2, np.minimum(self.tongue / np.maximum(np.cos(d), 0.2), w / np.maximum(np.sin(d), 1e-9)), 0.0)
        return np.maximum(self.rim, np.minimum(out, self.tongue))

    def level(self, x):
        h = np.log1p(size(x, 6))
        return h if self.more <= 0 else (1 - self.more) * h + self.more * np.log1p(size(x, 30))

    def place(self, x, up=None):
        """Page coordinates and depth of the point of the skin over x (or at the height `up`)."""
        x = np.asarray(x, complex)
        h = self.tall * self.rise * (self.level(x) if up is None else np.broadcast_to(up, x.shape))
        P = np.stack([x.real, h, -x.imag], -1) @ self.R.T
        return self.cx + self.sc * P[..., 0], self.cy + self.sc * P[..., 1], P[..., 2]

    def skin(self, ax, a=1.0, zorder=3):
        if a <= 0:
            return
        na = 900 if self.more > 0 else 600
        al = np.linspace(0, 2 * math.pi, na + 1)
        E = self.edge(al)
        s_in = 1 - np.linspace(1, 0, 34, endpoint=False) ** 1.35
        s_in = np.concatenate([[0.0], s_in[1:]])
        nout = 26 + int(46 * min(1.0, (self.tongue - self.rim) / 1.0))
        r = np.concatenate([np.broadcast_to(s_in[:, None], (len(s_in), na + 1)), 1 + np.linspace(0, 1, nout)[:, None] * (E - 1)[None]])
        x = r * np.exp(1j * al)[None]
        lev = self.level(x)
        h = self.tall * self.rise * lev
        P = np.stack([x.real, h, -x.imag], -1) @ self.R.T
        N = np.cross(np.gradient(P, axis=0), np.gradient(P, axis=1))
        N /= np.linalg.norm(N, axis=-1, keepdims=True) + 1e-12
        N = np.where(N[..., 2:3] < 0, -N, N)
        d, sp = np.clip(N @ LIGHT, 0, 1), np.clip(N @ HALF, 0, 1) ** 34
        base = np.stack([np.interp(lev, STOP_X, STOP_C[:, k]) for k in range(3)], -1)
        c = base * (0.42 + 0.78 * d)[..., None] + 0.26 * sp[..., None]
        c = np.clip(c, 0, 1)
        c = BGC + (c - BGC) * min(1.0, a)
        XY = np.stack([self.cx + self.sc * P[..., 0], self.cy + self.sc * P[..., 1]], -1)
        c = np.concatenate([c, np.ones(c.shape[:2] + (1,))], -1)
        tri = lambda G: np.concatenate([np.stack([G[:-1, :-1], G[1:, :-1], G[1:, 1:]], 2).reshape(-1, 3, G.shape[-1]),
                                        np.stack([G[1:-1, :-1], G[2:, 1:], G[1:-1, 1:]], 2).reshape(-1, 3, G.shape[-1])])
        z = P[..., 2]
        zq = np.concatenate([(z[:-1, :-1] + z[1:, :-1] + z[1:, 1:]).ravel() / 3, (z[1:-1, :-1] + z[2:, 1:] + z[1:-1, 1:]).ravel() / 3])
        o = np.argsort(zq, kind='stable')
        ax.add_artist(Skin(tri(XY)[o], tri(c)[o], zorder))

    def contours(self, ax, a=1.0, zorder=3.5):
        """Lines of equal height on the skin of six arrows."""
        if a <= 0:
            return
        for x in level_lines():
            X, Y, _ = self.place(x)
            ok = (np.abs(x) < self.edge(np.angle(x)) - 0.004) & ~self.hidden(x)
            for run in np.split(np.arange(len(x)), np.nonzero(np.diff(ok.astype(int)))[0] + 1):
                if ok[run[0]] and len(run) > 2:
                    ax.plot(X[run], Y[run], color='#a9d3ea', lw=1.0, alpha=0.30 * a, zorder=zorder)

    def hidden(self, x):
        """Which points of the skin over x lie behind another part of it."""
        x = np.asarray(x, complex)
        e = self.R[2]                                                    # toward the eye, in the model: (x, up, -y)
        s = np.linspace(0.03, 3.2, 110)[None]
        X = (x.real[:, None] + s * e[0]) - 1j * (-x.imag[:, None] + s * e[2])
        up = self.tall * self.rise * self.level(x)[:, None] + s * e[1]
        inside = np.abs(X) < self.edge(np.angle(X))
        return ((self.tall * self.rise * self.level(X) > up + 0.012) & inside).any(1)

    def road(self, ax, x, color, a=1.0, lw=4.2, zorder=6, faint=0.34):
        """A path on the skin, faint where the skin hides it."""
        if a <= 0 or len(x) < 2:
            return
        X, Y, _ = self.place(x)
        hid = self.hidden(x)
        for s, cut in ((~hid, 1.0), (hid, faint)):
            for run in np.split(np.nonzero(s)[0], np.nonzero(np.diff(np.nonzero(s)[0]) > 1)[0] + 1):
                if len(run):
                    run = np.arange(max(0, run[0] - 1), min(len(X), run[-1] + 2))
                    if cut == 1.0:
                        glow(ax, X[run], Y[run], color, a, lw=lw, r=2, zorder=zorder)
                    else:
                        ax.plot(X[run], Y[run], color=color, lw=lw * 0.6, alpha=a * faint, zorder=zorder)

    def floor(self, ax, a=1.0, zorder=2, marks=()):
        """The ground: the circle, the real line, and the points of the cut."""
        if a <= 0:
            return
        q = np.exp(1j * np.linspace(0, 2 * math.pi, 200))
        X, Y, _ = self.place(q, 0.0)
        ax.plot(X, Y, color=YELLOW, lw=1.6, alpha=0.55 * a, zorder=zorder)
        X, Y, _ = self.place(np.array([-1.5, max(1.5, self.tongue)]) + 0j, 0.0)
        ax.plot(X, Y, color=DIM, lw=1.4, alpha=0.8 * a, zorder=zorder)
        for x, col in marks:
            X, Y, _ = self.place(np.array([x]), 0.0)
            glowdot(ax, X[0], Y[0], col, a, ms=7, r=2, zorder=zorder + 0.5)

    def walker(self, ax, x, a=1.0, col=WHITE, zorder=8, drop=True):
        X, Y, _ = self.place(np.array([x]))
        if drop:
            X0, Y0, _ = self.place(np.array([x]), 0.0)
            ax.plot([X0[0], X[0]], [Y0[0], Y[0]], color=TEAL, lw=5, alpha=0.75 * a, solid_capstyle='round', zorder=zorder - 0.5)
        glowdot(ax, X[0], Y[0], col, a, ms=13, zorder=zorder)
        return X[0], Y[0]


# ---------------------------------------------------------------------------------------------------- the scenes, in order

def opening(ax, t, B):
    """Beat 0: the rose takes its steps. Returns the turn of the rose."""
    t1, t2, t3 = cue(B, 0, 'moved one'), cue(B, 0, 'thirty steps'), cue(B, 0, 'on all eight')
    k = by(t, t1, 0.8) + 29 * ease((t - t2) / max(0.1, t3 - t2 - 0.1))
    end = cue(B, 1, 'this is only')
    if t > end + 1.7:
        return
    melt = by(t, end + 0.9, 0.8)                                          # into the lighter drawing of the four planes
    Q, _, i, _ = planes()
    turn = NOTCH * k if k < 30 else 0.0
    sh = by(t, end, 1.1)
    cx, cy, R = lerp(CX, SLOT[0], sh), lerp(CY, SLOTY, sh), lerp(3.35, SLOTR, sh)
    rose(ax, turn, 1.0 - melt, cx, cy, R)
    z0 = complex(*Q[1][i])
    f = by(t, cue(B, 0, 'watch'), 0.5)
    q = np.linspace(0, NOTCH * k, 200)
    p = z0 * np.exp(1j * q) * R
    live = f * (1 - sh)
    if k > 0 and live > 0:
        ax.plot(cx + p.real, cy + p.imag, color=WHITE, lw=3.0, alpha=0.75 * live, zorder=4)
    if live > 0:
        w = z0 * R
        ax.plot([cx + w.real], [cy + w.imag], 'o', ms=17, mfc='none', mec=WHITE, mew=1.8, alpha=live, zorder=7)
    if f > 0:
        z = z0 * np.exp(1j * turn) * R
        glowdot(ax, cx + z.real, cy + z.imag, WHITE, f * (1 - by(t, end + 1.1, 0.01)), ms=lerp(12, 9, sh), zorder=8)
    rings = by(t, t3 - 0.1, 0.7) * (1 - by(t, end - 0.1, 0.5))
    if rings > 0:
        rad = np.unique(np.round(np.hypot(*Q[1].T), 6))
        c = np.linspace(0, 2 * math.pi, 200)
        for n, r in enumerate(rad[::-1]):
            g = ease(rings * 2.2 - 0.15 * n)
            if g > 0:
                m = int(199 * g) + 1
                ax.plot(cx + R * r * np.cos(c[:m]), cy + R * r * np.sin(c[:m]), color=WHITE, lw=1.6, alpha=0.7 * g * (1 - by(t, end - 0.1, 0.5)), zorder=5)


SLOT, SLOTY, SLOTR = (2.2, 6.07, 9.93, 13.8), 4.75, 1.84


def four_planes(ax, t, B):
    """Beat 1: the four flat shadows, all turned by the one step."""
    t0 = cue(B, 1, 'this is only')
    if t < t0 or t > B.s(2) + 1.3:
        return
    Q, _, i, _ = planes()
    t1 = cue(B, 1, 'room for four') + 0.5
    out = 1 - by(t, B.s(2) - 0.1, 0.8)
    k = min(stepping(t - t1, 0.62), 16.0)
    names = {1: ('one notch', 'one notch'), 7: ('seven', 'by seven'), 11: ('eleven', 'by eleven'), 13: ('thirteen', 'by thirteen')}
    for n, m in enumerate(EXPS):
        g = by(t, t0 + 0.7, 0.8) if n == 0 else by(t, t0 + 0.9 + 0.28 * n, 1.0)
        if g <= 0:
            continue
        cx = SLOT[n] if n == 0 else lerp(SLOT[0], SLOT[n], g)
        turn = m * NOTCH * k
        lit = by(t, cue(B, 1, names[m][1]) - 0.15, 0.4)
        shadow(ax, m, cx, SLOTY, SLOTR, turn, g * out * lerp(0.6, 1.0, lit), ms=13, links=0.2, zorder=3)
        z0 = complex(*Q[m][i]) * SLOTR
        r = np.linspace(0, 1, 25)
        if lit > 0 and k > 0:                                              # the road of the one point: a chord for every step
            full = int(k)
            zs = [z0 * np.exp(1j * m * NOTCH * q) for q in range(full + 1)] + [z0 * np.exp(1j * turn)]
            zs = np.array(zs)
            ax.plot(cx + zs.real, SLOTY + zs.imag, color=WHITE, lw=2.2, alpha=0.85 * lit * out, zorder=5, solid_joinstyle='round')
        z = z0 * np.exp(1j * turn)
        if n > 0 or t > t0 + 1.1:
            glowdot(ax, cx + z.real, SLOTY + z.imag, WHITE, out * (g if n else 1.0), ms=9, zorder=7)
        txt(ax, cx, SLOTY - SLOTR - 0.62, names[m][0], lit * out, size=28, color=GOLD if n == 0 else WHITE, ha='center')


def dot30(ax, cx, cy, R, j, col, a, ms, ring=False, zorder=6):
    x, y = cx + R * math.cos(j * NOTCH), cy + R * math.sin(j * NOTCH)
    if a <= 0:
        return
    if ring:
        ax.plot([x], [y], 'o', ms=ms, mfc=BG, mec=col, mew=1.8, alpha=a, zorder=zorder)
    else:
        ax.plot([x], [y], 'o', ms=ms, color=col, mec='none', alpha=a, zorder=zorder)


def path30(ax, cx, cy, R, stride, upto, col, a, lw=2.6, zorder=4):
    """`upto` strides from home."""
    if a <= 0 or upto <= 0:
        return
    k = int(upto)
    z = [np.exp(1j * NOTCH * stride * q) for q in range(k + 1)]
    if upto > k:
        z.append(lerp(z[-1], np.exp(1j * NOTCH * stride * (k + 1)), upto - k))
    z = np.array(z) * R
    ax.plot(cx + z.real, cy + z.imag, color=col, lw=lw, alpha=a, solid_joinstyle='round', solid_capstyle='round', zorder=zorder)
    return cx + z[-1].real, cy + z[-1].imag


SMALL = {1: (1.55, 6.35), 2: (3.55, 6.35), 3: (1.55, 2.75), 5: (3.55, 2.75), 6: (12.45, 6.35), 10: (14.45, 6.35), 15: (12.45, 2.75), 30: (14.45, 2.75)}
BIGR = 2.95
PX, PY, PR = 4.0, 4.3, 2.25                                             # the plane of the number, beats 4 and 5


def circle30(ax, t, B):
    """Beats 2 and 3: strides round a circle of thirty, and its points sorted by how soon they come home."""
    if t < B.s(2) - 0.1 or t > B.s(4) + 1.6:
        return
    a = by(t, B.s(2) + 0.1, 0.8)
    mv = by(t, B.s(4) - 0.2, 1.1)
    cx, cy, R = lerp(CX, PX, mv), lerp(CY, PY, mv), lerp(lerp(SLOTR * 0.97, BIGR, a), PR, mv)
    c = np.linspace(0, 2 * math.pi, 240)
    ax.plot(cx + R * np.cos(c), cy + R * np.sin(c), color=YELLOW, lw=lerp(1.8, 2.6, mv), alpha=lerp(0.5, 1.0, mv) * a, zorder=2)
    t7, t5, tm, t4, tb = (cue(B, 2, f) for f in ('strides of seven', 'strides of five', 'miss most', 'these four', 'backwards'))
    off = 1 - by(t, t5 - 0.35, 0.4)
    s7 = 30 * min(1.0, max(0.0, (t - t7) / max(0.5, t5 - t7 - 0.9)))
    p7 = path30(ax, cx, cy, R, 7, s7, TEAL, 0.95 * a * off)
    s5 = 6 * ease((t - t5) / 1.5)
    t1 = cue(B, 2, 'Go round')
    tone, tall, tdir = (cue(B, 2, f) for f in ('if it has one', 'it has them all', 'Eight directions'))
    lone = by(t, tone - 0.2, 0.4)
    lap = 30 * ease((t - t1 + 0.2) / max(0.6, t7 - t1 - 0.1))
    p1 = path30(ax, cx, cy, R, 1, lap, PALE, 0.8 * a * (1 - by(t, t7 - 0.2, 0.3)))
    if p1 and t < t7 + 0.1:
        glowdot(ax, *p1, WHITE, 1 - by(t, t7 - 0.2, 0.3), ms=12)
    off5 = 1 - by(t, t4 - 0.6, 0.5)
    p5 = path30(ax, cx, cy, R, 5, s5, RED, a * off5, lw=3.2)
    if p7 and off > 0.2 and s7 < 30:
        glowdot(ax, *p7, WHITE, off, ms=12)
    if p5:                                                                 # it goes on round the same six
        q = s5 if s5 < 6 else (stepping(t - t5 - 1.5, 0.28, 0.85) % 6)
        u = lerp(np.exp(1j * NOTCH * 5 * int(q)), np.exp(1j * NOTCH * 5 * (int(q) + 1)), q - int(q)) * R
        glowdot(ax, cx + u.real, cy + u.imag, WHITE, off5, ms=12)
    # the points
    t2, t3, tp, t30, tf, te = (cue(B, 3, f) for f in ('halfway', "triangle's", "pentagon's", 'eight need', 'These families', 'every cut'))
    shown = {1: B.s(3), 2: t2, 3: t3, 5: tp, 6: tp + 0.9, 10: tp + 1.05, 15: tp + 1.2, 30: t30}
    fly = by(t, tf - 0.2, 1.1) * (1 - by(t, te - 0.1, 0.9))
    for j in range(30):
        d = ORDER[j]
        col, ms, al = PALE, 9.0, 0.9
        if t < t5 and s7 > 0:
            seen = any((7 * q) % 30 == j for q in range(int(s7 + 1e-6) + 1))
            ms, al = (12, 1.0) if seen else (8, 0.6)
        if t5 <= t < t4:
            hit = j % 5 == 0 and j / 5 <= s5 + 0.02
            miss = j % 5 != 0
            m = by(t, tm - 0.1, 0.4) * off5
            al, ms = (0.95, 12) if hit else (lerp(0.9, 0.25, m if miss else 0), 9)
        g = 0.0
        if d == 30:
            g = by(t, (t4 if j < 15 else tb) + 0.18 * EXPS.index(min(j, 30 - j)), 0.4)
            if t < B.s(3) and j != 7:                                    # one of them alone; then the other seven follow
                g *= 1 - lone * (1 - by(t, tall + 0.09 * EIGHT.index(j), 0.3))
            col, ms = mix(PALE, WHITE, g), lerp(ms, 15, g)
            back = by(t, B.s(3) + 0.1, 0.6) * (1 - by(t, t30 - 0.1, 0.5))
            col, ms = mix(col, PALE, back), lerp(ms, 9, back)
        f = by(t, shown[d], 0.45) if t > B.s(3) else 0.0
        if d != 30 and f > 0:
            col, ms = mix(PALE, FAM[d], f), lerp(ms, 14, f)
        if d == 30 and f > 0:
            col, ms = WHITE, lerp(ms, 16, f)
        sx, sy = SMALL[d]
        x, y = cx + R * math.cos(j * NOTCH), cy + R * math.sin(j * NOTCH)
        X, Y = sx + 0.82 * math.cos(j * NOTCH), sy + 0.82 * math.sin(j * NOTCH)
        x, y = lerp(x, X, fly), lerp(y, Y, fly)
        ms = lerp(ms, 10, fly)
        keep = 1.0 if j % 5 == 0 else 1 - mv                             # the cut into six stays for the chain
        al, ms, col = al * a * keep, lerp(ms, 9, mv), mix(col, WHITE, mv)
        if g > 0 and t < B.s(3) + 0.6 or (d == 30 and f > 0 and mv < 0.5):
            glowdot(ax, x, y, col, al * max(g if t < B.s(3) + 0.6 else 0, f) * 0.8, ms=ms * 0.8, r=2, zorder=5)
        ax.plot([x], [y], 'o', ms=ms, color=col, mec='none', alpha=al, zorder=6)
    # one point's way home, first of all
    h0, h1 = cue(B, 3, 'by how many'), t2 - 0.5
    hop = min(15.0, max(0.0, 15 * (t - h0) / max(0.5, h1 - h0)))
    fade15 = 1 - by(t, t2 - 0.45, 0.4)
    ph = path30(ax, cx, cy, R, 4, hop, FAM[15], fade15 * a, lw=2.6)
    if ph and fade15 > 0:
        glowdot(ax, *ph, WHITE, fade15, ms=12)
    # forwards and backwards: the eight are four pairs of mirror images
    pairs = 1 - by(t, tone - 0.4, 0.4)
    gone = 1 - by(t, B.s(3) - 0.1, 0.4)
    if t > tall and gone > 0:
        x7, y7 = cx + R * math.cos(7 * NOTCH), cy + R * math.sin(7 * NOTCH)
        for n, j in enumerate(EIGHT):
            x, y = cx + R * math.cos(j * NOTCH), cy + R * math.sin(j * NOTCH)
            h = ease((t - tall - 0.09 * n) / 0.3)
            if j != 7 and h > 0:
                ax.plot([x7, lerp(x7, x, h)], [y7, lerp(y7, y, h)], color=WHITE, lw=1.6, alpha=0.6 * gone * (1 - by(t, tdir - 0.1, 0.4)), zorder=3)
            h = ease((t - tdir - 0.13 * n) / 0.35)
            if h > 0:                                                     # eight directions, filled one by one
                ax.plot([cx, lerp(cx, x, h)], [cy, lerp(cy, y, h)], color=GOLD, lw=4.0, alpha=0.9 * gone, solid_capstyle='round', zorder=3)
    if t > tb and pairs > 0:
        for n, m in enumerate(EXPS):
            g = by(t, tb + 0.5 + 0.38 * n, 0.5) * pairs
            if g > 0:
                X, Y = cx + R * math.cos(m * NOTCH), R * math.sin(m * NOTCH)
                ax.plot([X, X], [cy + Y, cy + Y - 2 * Y * g], color=WHITE, lw=1.8, ls=(0, (2, 3)), alpha=0.7 * pairs, zorder=3)
    # each family's way home
    for d, stride in ((2, 15), (3, 10), (5, 6), (6, 5), (10, 3), (15, 2)):
        f = ease((t - shown[d]) / (0.8 if d < 6 else 0.5))
        gone = by(t, shown[d] + (1.5 if d < 6 else 0.7), 0.5) * 0.85
        path30(ax, cx, cy, R, stride, d * f, FAM[d], (1 - gone) * (1 - by(t, tf - 0.3, 0.3)) * a, lw=3.0)
    if fly > 0:
        q = np.exp(1j * c)
        for d, (sx, sy) in SMALL.items():
            ax.plot(sx + 0.82 * q.real, sy + 0.82 * q.imag, color=FAM[d], lw=1.3, alpha=0.45 * fly, zorder=2)
            z = np.exp(2j * math.pi * np.arange(d + 1) / d) * 0.82
            ax.plot(sx + z.real, sy + z.imag, color=FAM[d], lw=1.4, alpha=0.5 * fly, zorder=3)
            txt(ax, sx, sy - 1.28, str(d), fly, size=26, color=FAM[d], ha='center')
            if d > 1 and fly > 0.94:                                     # one step after another, home after d of them
                q = stepping(t - tf, 0.30, 0.85)
                u = lerp(np.exp(2j * math.pi * int(q) / d), np.exp(2j * math.pi * (int(q) + 1) / d), q - int(q)) * 0.82
                glowdot(ax, sx + u.real, sy + u.imag, WHITE, ease((fly - 0.94) / 0.06), ms=7, r=2, zorder=8)


def number_at(t, B):
    """The number the chain is made with: beats 4 to 5."""
    tz, tg, tc, tk, ts, tn = (cue(B, 5, f) for f in ('real, a zoom', 'only grow', 'on the circle', 'chain curls', 'each a sixth', 'the sum is'))
    if t < tz - 0.2:                                                       # shorter and shorter, then all alike
        return complex(keyed(t, [(cue(B, 4, 'each one'), 0.80), (cue(B, 4, 'the same number') + 0.2, 0.80), (cue(B, 4, 'the same number') + 1.7, 1.0)]), 0)
    if t < tc:
        return complex(1 + 0.32 * ease((t - tz) / max(0.5, tg + 0.7 - tz)) * (1 - by(t, tc - 0.75, 0.75)), 0)
    th = keyed(t, [(tc + 0.1, 0.0), (tk + 0.7, 0.62), (ts + 0.8, math.pi / 3), (tn + 1.0, math.pi / 3), (tn + 1.7, 2 * math.pi / 3), (tn + 2.0, 2 * math.pi / 3), (tn + 2.6, math.pi)])
    return complex(math.cos(th), math.sin(th))


@lru_cache(maxsize=1)
def downward(K=5):
    """The lattices inside a lattice, 0 to K steps down at the prime two: rows of x places, and the links (row, place, place below). A lattice of index 2^k is [[a, b], [0, d]]
    with a d = 2^k and 0 <= b < d; a step goes to one of the three of index two."""
    rows = [[(1, 0, 1)]]
    for k in range(1, K + 1):
        rows.append([(2 ** k // d, b, d) for d in (2 ** e for e in range(k + 1)) for b in range(d)])
    inside = lambda c, p: all((x * p[2] - 0) % 1 == 0 and x % p[0] == 0 and (y - x // p[0] * p[1]) % p[2] == 0 for x, y in ((c[0], c[1]), (0, c[2])))
    place = [np.array([0.0])]
    links = []
    for k in range(1, K + 1):
        up = [[i for i, p in enumerate(rows[k - 1]) if inside(c, p)] for c in rows[k]]
        mean = np.array([place[k - 1][u].mean() for u in up])
        order = np.argsort(mean + 1e-6 * np.arange(len(up)), kind='stable')
        x = np.zeros(len(up))
        x[order] = np.linspace(-1, 1, len(up)) * (0.22 + 0.78 * k / K)
        place.append(x)
        links += [(k - 1, place[k - 1][i], x[c]) for c, u in enumerate(up) for i in u]
    assert [len(p) for p in place] == [2 ** (k + 1) - 1 for k in range(K + 1)] and len(links) == 3 * sum(len(p) for p in place[:-1])
    return place, links


def lattices(ax, t, B):
    """Beat 4: every lattice five steps down, at the prime two."""
    t0, t1, t2 = cue(B, 4, 'stack up'), cue(B, 4, 'all at once'), cue(B, 4, 'What a state')
    if t < t0 - 0.3 or t > t2 + 0.8:
        return
    place, links = downward()
    a = 1 - by(t, t2 - 0.1, 0.7)
    X, Y0, W, H = 11.45, 7.6, 3.75, 1.16
    grown = 5 * min(1.0, max(0.0, (t - t0) / max(0.8, t1 - t0 - 0.1)))
    lit = by(t, t1 - 0.05, 0.35)
    for k in range(5):
        h = min(1.0, max(0.0, grown - k))
        if h > 0:
            L = np.array([(p, q) for r_, p, q in links if r_ == k])
            seg = np.stack([np.column_stack([X + W * L[:, 0], np.full(len(L), Y0 - H * k)]), np.column_stack([X + W * lerp(L[:, 0], L[:, 1], h), np.full(len(L), Y0 - H * (k + h))])], 1)
            ax.add_collection(LineCollection(seg, colors=PALE, linewidths=1.0, alpha=0.30 * a, zorder=3))
    for k, x in enumerate(place):
        g = by(t, t0 - 0.3, 0.3) if k == 0 else ease((grown - k + 0.15) / 0.15)
        last = lit if k == 5 else 0.0
        ax.plot(X + W * x, np.full(len(x), Y0 - H * k), 'o', ms=(9 - 0.9 * k) + 2.2 * last, color=mix(PALE, GOLD, last), mec='none', alpha=a * g * (1 - 0.45 * lit * (k < 5)), zorder=4)
    txt(ax, X, 0.98, 'the prime two, five steps down: 63 lattices', lit * a, size=24, color=GOLD, ha='center')


def chain_beats(ax, t, B):
    """Beats 4 and 5: the plane with the number, and the chain it makes."""
    if t < B.s(4) or t > B.s(6) + 0.5:
        return
    a = by(t, B.s(4) + 0.5, 0.8)
    out = 1 - by(t, B.s(6) - 0.1, 0.5)
    x = number_at(t, B)
    if t > B.s(4) + 1.6:
        c = np.linspace(0, 2 * math.pi, 240)
        ax.plot(PX + PR * np.cos(c), PY + PR * np.sin(c), color=YELLOW, lw=2.6, alpha=out if t > B.s(6) - 0.1 else 1.0, zorder=2)
        for j in range(6):
            dot30(ax, PX, PY, PR, 5 * j, WHITE, out if t > B.s(6) - 0.1 else 1.0, 9)
    ax.plot([PX - PR - 0.8, PX + PR + 1.0], [PY, PY], color=GREY, lw=2.0, alpha=0.8 * a * out, zorder=1)
    f = by(t, cue(B, 4, 'the same number') - 0.4, 0.5)
    X, Y = PX + PR * x.real, PY + PR * x.imag
    ax.plot([PX, X], [PY, Y], color=PALE, lw=2.4, alpha=f * out, zorder=4)
    glowdot(ax, X, Y, WHITE, f * out, ms=14, zorder=8)
    tz, tc = cue(B, 5, 'real, a zoom'), cue(B, 5, 'on the circle')
    txt(ax, PX, PY - PR - 0.75, 'the number', f * out * (1 - by(t, tz - 0.3, 0.3)), size=26, ha='center')
    txt(ax, PX, PY - PR - 0.75, 'a zoom', by(t, tz, 0.4) * (1 - by(t, tc - 0.5, 0.3)), size=28, color=GREEN, ha='center')
    txt(ax, PX, PY - PR - 0.75, 'a turn', by(t, tc, 0.4) * out, size=28, color=YELLOW, ha='center')
    lattices(ax, t, B)
    n_out = 6 * min(1.0, max(0.0, (t - cue(B, 4, 'a chain of') + 0.1) / 2.2))
    if n_out <= 0:
        return
    turnin = by(t, tc, 1.4)
    z = chain(x, 6)
    line = min(0.72, 7.6 / abs(z[-1])) if x.imag == 0 else 0.72
    wide = max(np.ptp(z.real), np.ptp(z.imag))
    unit = lerp(line, min(1.75, 5.0 / wide), turnin)
    ox = lerp(7.75, 11.7 - unit * (z.real.max() + z.real.min()) / 2, turnin)
    oy = lerp(4.3, 4.3 - unit * (z.imag.max() + z.imag.min()) / 2, turnin)
    col = GREEN if t < tc - 0.4 else mix(GREEN, YELLOW, by(t, tc - 0.4, 0.8))
    draw_chain(ax, x, 6, ox, oy, unit, out, col=mix(PALE, col, by(t, tz, 0.5)), upto=n_out, total=by(t, tz - 0.3, 0.5), head=20 if turnin < 0.5 else 26, lw=3.6)
    closed = by(t, cue(B, 5, 'it closes') + 0.2, 0.4) * (1 - by(t, cue(B, 5, 'the sum is') + 0.9, 0.3))
    if closed > 0:
        glowdot(ax, ox, oy, TEAL, closed * out, ms=20)
    for j, tt in ((1, cue(B, 5, 'it closes')), (2, cue(B, 5, 'the sum is') + 1.7), (3, cue(B, 5, 'the sum is') + 2.6)):
        g = by(t, tt, 0.3)
        if g > 0:
            glowdot(ax, PX + PR * math.cos(j * math.pi / 3), PY + PR * math.sin(j * math.pi / 3), TEAL, g * out, ms=12, zorder=7)


def aim(yaw, pitch, sc, x, px, py, tongue=1.5):
    """The camera that puts the skin over x at the place (px, py) of the page."""
    X, Y, _ = Land(yaw, pitch, 0, 0, sc, tongue=tongue).place(np.array([complex(x)]))
    return yaw, pitch, px - X[0], py - Y[0], sc, 1.0, 0.0, tongue


def view(t, B):
    """The camera and the state of the landscape at time t: yaw, pitch, cx, cy, sc, rise, more, tongue."""
    t6, t9, t10 = B.s(6), B.s(9), B.s(10)
    road, climb = cue(B, 7, 'out along'), cue(B, 7, 'The primes')
    back, corner = B.s(8), cue(B, 8, 'that corner')
    keys = [(t6 - 0.1, (0.0, math.pi / 2, PX, PY, PR, 0.0, 0.0, 1.55)),
            (t6 + 1.0, (0.0, math.pi / 2 - 0.25, 7.2, 4.2, 2.7, 0.10, 0.0, 1.55)),
            (cue(B, 6, 'one landscape'), (0.42, 0.72, 7.0, 2.9, 2.95, 1.0, 0.0, 1.55)),
            (road, (0.55, 0.66, 6.6, 2.8, 2.9, 1.0, 0.0, 1.55)),
            (climb + 0.9, aim(0.42, 0.50, 1.86, 3.0, 11.0, 7.6, 3.25)),
            (back - 0.2, aim(0.22, 0.44, 1.86, 3.0, 11.0, 7.6, 3.25)),
            (back + 1.2, (0.62, 0.80, 6.8, 3.2, 3.1, 1.0, 0.0, 1.5)),
            (corner - 0.9, (0.0, 0.84, 6.8, 3.2, 3.1, 1.0, 0.0, 1.5)),
            (corner + 0.7, aim(0.45, 0.80, 4.5, 1.0, 8.4, 4.6)),
            (t9 - 0.3, aim(0.60, 0.80, 4.5, 1.0, 8.4, 4.6)),
            (t9 + 1.3, (0.5, 0.86, 8.0, 2.9, 3.2, 0.80, 1.0, 1.0)),
            (t10 - 1.6, (0.25, 0.92, 8.0, 3.0, 3.2, 0.80, 1.0, 1.0)),
            (t10 + 0.2, (0.0, math.pi / 2, CX, CY, 2.75, 0.0, 1.0, 1.0))]
    return keyed(t, keys)


@lru_cache(maxsize=1)
def curve_points(P=61):
    """One curve, y^2 + y = x^3 - x^2 (conductor 11), counted at its first primes: the ratio of its two roots at each, a point of the circle."""
    out = []
    for p in primes_upto(P):
        p = int(p)
        if p == 11:
            continue
        n = 1 + sum((y * y + y - x ** 3 + x * x) % p == 0 for x in range(p) for y in range(p))
        a = p + 1 - n
        al = complex(a / 2, math.sqrt(p - a * a / 4))
        out.append(al / al.conjugate())
    return np.array(out)


def walker_at(t, B):
    """Where the point is on its two roads, beats 7 and 8 (a complex number), or None."""
    road, prim = cue(B, 7, 'out along'), cue(B, 7, 'The primes')
    back, fall, touch, every, nowhere = B.s(8), cue(B, 8, 'ring road'), cue(B, 8, 'touches the ground'), cue(B, 8, 'at every point'), cue(B, 8, 'nowhere else')
    if t < B.s(6) + 1.5:
        return None
    if t < fall:
        return complex(keyed(t, [(road, 1.0), (prim + 0.2, 2.0), (prim + 1.2, 3.0), (back - 0.2, 3.0), (back + 1.0, 1.0)]), 0)
    s = math.pi / 3
    th = keyed(t, [(fall, 0.0), (touch + 0.15, s), (touch + 0.55, s), (touch + 1.2, 2 * s), (every, 2 * s + 0.01), (every + 0.5, 3 * s), (every + 0.65, 3 * s), (every + 1.05, 4 * s),
                   (nowhere, 5 * s), (nowhere + 0.2, 5 * s), (nowhere + 1.1, 6 * s)])
    return complex(math.cos(th), math.sin(th))


def landscape(ax, t, B):
    """Beats 6 to 9."""
    t6, t10 = B.s(6), B.s(10)
    if t < t6 - 0.1 or t > t10 + 0.8:
        return
    yaw, pitch, cx, cy, sc, rise, more, tongue = view(t, B)
    L = Land(yaw, pitch, cx, cy, sc, rise, more, tongue)
    a = by(t, t6 + 0.0, 0.7) * (1 - by(t, t10 - 0.6, 0.9))
    cut6 = [np.exp(1j * k * math.pi / 3) for k in range(1, 6)]
    L.floor(ax, 1.0 if t > t6 + 0.4 else by(t, t6 - 0.1, 0.5))
    L.skin(ax, a)
    L.contours(ax, a * min(1.0, 1.5 * rise) * (1 - min(1.0, 2.5 * more)))
    tr = cue(B, 6, 'two roads')
    g1, g2 = by(t, tr, 0.9), by(t, tr + 0.5, 1.0)
    gone = 1 - by(t, B.s(9) - 0.3, 0.6)
    corner = by(t, cue(B, 8, 'that corner') - 0.2, 0.6)
    if g1 > 0:
        far = lerp(1.0, tongue - 0.02, g1)
        L.road(ax, np.linspace(1.0, far, 90) + 0j, GREEN, gone, lw=4.6)
    ring = np.exp(1j * np.linspace(0, 2 * math.pi * g2, 420)) if g2 > 0 else np.array([])
    if g2 > 0:
        L.road(ax, ring, YELLOW, max(gone, 0.0) if more < 0.02 else 0.0, lw=4.0)
        if more > 0:
            L.road(ax, np.exp(1j * np.linspace(0, 2 * math.pi, 900)), YELLOW, a * by(t, B.s(9) + 0.3, 0.6), lw=2.4)
    if t < B.s(6) + 2.0:
        q = np.exp(1j * np.linspace(0, 2 * math.pi, 240))
        X, Y, _ = L.place(q)
        ax.plot(X, Y, color=YELLOW, lw=2.6, alpha=1 - by(t, t6 + 0.9, 0.7), zorder=6)
    x = walker_at(t, B)
    show = by(t, tr - 0.4, 0.5) * (1 - by(t, cue(B, 8, 'nowhere else') + 1.4, 0.5))
    # wells touched so far
    fall, touch, every, nowhere = (cue(B, 8, f) for f in ('ring road', 'touches the ground', 'at every point', 'nowhere else'))
    for k, tt in zip(range(1, 6), (touch + 0.1, touch + 1.2, every + 0.45, every + 1.0, nowhere - 0.05)):
        g = by(t, tt, 0.25) * gone
        if g > 0:
            X, Y, _ = L.place(np.array([cut6[k - 1]]))
            hid = L.hidden(np.array([cut6[k - 1]]))[0]
            glowdot(ax, X[0], Y[0], TEAL, g * (0.45 if hid else 1.0), ms=13, zorder=7)
    if x is not None and show > 0:
        L.walker(ax, x, show)
        # the chain that belongs to it, in the corner
        z = chain(x, 6)
        onring = x.imag != 0 or t > fall
        wide = max(np.ptp(z.real), np.ptp(z.imag))
        unit = min(1.7, 3.5 / wide)
        ox = 13.4 - unit * (z.real.max() + z.real.min()) / 2
        oy = lerp(7.0, 4.9, by(t, cue(B, 7, 'The primes') - 0.6, 1.0) * (1 - by(t, B.s(8) - 0.2, 0.9))) - unit * (z.imag.max() + z.imag.min()) / 2
        draw_chain(ax, x, 6, ox, oy, unit, show, col=GREEN if not onring else YELLOW, head=13 if not onring else 17, lw=3.0)
    txt(ax, 15.4, 0.95, 'height on a log scale', by(t, cue(B, 6, 'the height'), 0.6) * (1 - by(t, B.s(7) + 1.0, 0.6)), size=20, color=GREY, ha='right')
    tp = cue(B, 7, 'The primes')
    for p, dt in ((2, 0.1), (3, 0.9)):
        g = by(t, tp + dt, 0.4) * (1 - by(t, B.s(8) - 0.2, 0.4))
        if g > 0 and tongue > p:
            X, Y, _ = L.place(np.array([p + 0j]))
            glowdot(ax, X[0], Y[0], GREEN, g, ms=12, zorder=7)
            txt(ax, X[0] - 0.12, Y[0] + 0.55, str(p), g, size=30, color=GREEN, ha='center', zorder=9)
    g = by(t, cue(B, 7, 'light') - 0.1, 0.4) * (1 - by(t, B.s(8) - 0.2, 0.4))
    txt(ax, 13.4, 3.0, 'light', g, size=36, color=GREEN, ha='center')
    cp = by(t, cue(B, 8, 'Every other') - 0.1, 0.5) * (1 - corner)
    if cp > 0:
        pts = curve_points()
        X, Y, _ = L.place(pts)
        hid = L.hidden(pts)
        for k in range(len(pts)):
            glowdot(ax, X[k], Y[k], WHITE, ease(cp * 3 - 2.0 * k / len(pts)) * (0.35 if hid[k] else 1.0), ms=8, r=2, zorder=8)
        txt(ax, 15.4, 2.2, 'one curve, prime by prime', cp, size=24, color=WHITE, ha='right')
    g = by(t, cue(B, 8, 'matter') - 0.1, 0.4) * (1 - corner)
    txt(ax, 13.6, 3.0, 'matter', g, size=36, color=YELLOW, ha='center')
    if corner > 0 and gone > 0:
        tc = cue(B, 8, 'that corner')
        s = 0.5 * (1 - math.cos(math.pi * min(2.0, max(0.0, (t - tc - 0.5) / 1.1))))       # out on one road, back, and round the other
        u = (t - tc - 0.4) / 0.9
        p = complex(1 + 0.42 * math.sin(math.pi * min(1, max(0, u))), 0) if u < 1 else np.exp(1j * 0.95 * ease((u - 1) / 1.3))
        L.walker(ax, p, corner * gone, drop=False)
        X, Y, _ = L.place(np.array([1.27 + 0j, np.exp(0.42j)]))
        txt(ax, X[0] + 1.05, Y[0] - 0.55, 'zoom', corner * gone, size=36, color=GREEN, ha='left', zorder=9)
        txt(ax, X[1] - 0.35, Y[1] + 0.55, 'turn', corner * gone, size=36, color=YELLOW, ha='right', zorder=9)
    if more > 0.3:
        f8 = by(t, cue(B, 9, 'The eight'), 0.5)
        for j in range(1, 30):
            g = by(t, B.s(9) + 0.9 + 0.035 * j, 0.3)
            p = np.array([np.exp(1j * j * NOTCH)])
            X, Y, _ = L.place(p)
            hid = 0.35 if rise > 0.3 and L.hidden(p)[0] else 1.0
            is8 = ORDER[j] == 30
            col = FAM[ORDER[j]] if not is8 else WHITE
            if is8:
                glowdot(ax, X[0], Y[0], col, g * max(hid, f8), ms=lerp(8, 15, f8), r=2, zorder=9)
            else:
                ax.plot([X[0]], [Y[0]], 'o', ms=9, color=col, mec='none', alpha=g * max(hid, 0.6) * lerp(1.0, 0.45, f8) * (1 - by(t, t10 - 0.4, 0.8)), zorder=8)


def shadows(ax, t, B):
    """Beat 10 and the start of 11: six steps at once, and the shadows on the line."""
    t10, t11 = B.s(10), B.s(11)
    if t < t10 - 0.4 or t > t11 + 2.6:
        return
    a = by(t, t10 - 0.4, 0.7)
    out = 1 - by(t, t11 + 1.5, 0.7)
    R = 2.75
    c = np.linspace(0, 2 * math.pi, 240)
    ax.plot(CX + R * np.cos(c), CY + R * np.sin(c), color=YELLOW, lw=2.4, alpha=a * out, zorder=2)
    ax.plot([CX - 1.95 * R, CX + 1.45 * R], [CY, CY], color=GREY, lw=1.8, alpha=0.8 * a * out, zorder=2)
    six, fifth, shad, one, other, two, minus = (cue(B, 10, f) for f in ('six of its', 'a fifth of', 'Add its shadow', 'one over', 'The other four', 'two fifths', 'minus'))
    four = cue(B, 10, 'Four of the eight')
    pent = by(t, fifth - 0.1, 0.6) * (1 - by(t, t11 - 0.1, 0.5))
    z = np.exp(2j * math.pi * np.arange(6) / 5) * R
    ax.plot(CX + z.real, CY + z.imag, color=DIM, lw=1.8, alpha=0.9 * pent * out, zorder=2)
    home = by(t, t11 - 0.1, 1.1)                                          # back to their own places, now with their colours
    for j in EIGHT:
        gold = j in GOLDEN
        lead = j in (1, 29)
        go0 = six if lead else (four - 0.5 if gold else other - 0.2)
        k = keyed(t, [(go0, 0.0), (go0 + 1.6, 1.0)]) if not lead else min(6.0, stepping(t - six, 0.27, 0.8)) / 6
        s = j if j < 15 else j - 30                                       # the mirror ones go the other way round
        th0, th1 = s * NOTCH, 6 * s * NOTCH
        th = lerp(lerp(th0, th1, k), th0, home)
        col = GOLD if gold else BLUE
        lit = by(t, go0, 0.5)
        x, y = CX + R * math.cos(th), CY + R * math.sin(th)
        if 0 < k < 1 and home <= 0:
            q = np.linspace(max(th0 if s > 0 else th, (th - 1.2) if s > 0 else th), min(th0 if s < 0 else th, (th + 1.2) if s < 0 else th), 40)
            ax.plot(CX + R * np.cos(q), CY + R * np.sin(q), color=col, lw=5, alpha=0.5 * a, zorder=3)
        glowdot(ax, x, y, mix(WHITE, col, lit), a * out * lerp(0.55, 1.0, max(lit, 1 - by(t, six, 0.4))), ms=14, r=2, zorder=7)
    # the shadows, laid end to end along the line
    for sgn_c, t0, tlab, col, lab, x_lab in ((math.cos(0.4 * math.pi), shad, one, GOLD, r'$1/\varphi$', 0.55), (math.cos(0.8 * math.pi), two, minus, BLUE, r'$-\varphi$', -1.40)):
        f, g = by(t, t0, 0.7), by(t, t0 + 0.9, 0.7)
        hide = 1 - by(t, t11 - 0.2, 0.5)
        if f <= 0 or hide <= 0:
            continue
        x, h = CX + R * sgn_c, R * math.sqrt(1 - sgn_c ** 2)
        for s in (1, -1):
            ax.plot([x, x], [CY + s * h, CY + s * h * (1 - f)], color=col, lw=2.4, ls=(0, (3, 3)), alpha=0.9 * hide, zorder=4)
        w = R * sgn_c
        glow(ax, [CX, CX + w * f], [CY, CY], col, hide, lw=8, r=1, zorder=5)
        if g > 0:                                                         # the mirror's shadow, slid on to the end of the first
            glow(ax, [CX + w * g, CX + w * g + w], [CY + 0.0, CY], mix(col, WHITE, 0.45), hide, lw=8, r=1, zorder=5)
        txt(ax, CX + x_lab * R, CY - 0.62, lab, by(t, tlab, 0.4) * hide, size=34, color=col, ha='center', zorder=8)
    ax.plot([CX], [CY], 'o', ms=7, color=WHITE, mec='none', alpha=a * out, zorder=6)


def closing(ax, t, B):
    """Beat 11: the four planes, two golden and two blue, and back to the one rose."""
    t0 = cue(B, 11, 'one golden')
    if t < t0 - 0.5:
        return
    t1, t2 = cue(B, 11, 'one its mirror'), cue(B, 11, 'So E eight')
    g = by(t, t0 - 0.5, 0.8)
    m = by(t, t2 + 0.3, 2.1)
    spin = NOTCH * stepping(t - t0, 0.62) if m <= 0 else NOTCH * stepping(t2 + 0.3 - t0, 0.62)
    place = {e: (x, SLOTY) for e, x in zip((1, 11, 7, 13), SLOT)}
    if m >= 1:
        rose(ax)
        return
    for e in EXPS:
        gold = e in GOLDEN
        cx, cy = place[e]
        al = g if gold else by(t, t1 - 0.5, 0.6)
        if e == 1:                                                        # it grows back into the rose, and the rose takes over
            k, w = round(spin / NOTCH), ease((m - 0.45) / 0.5)
            x, y, R, th = lerp(cx, CX, m), lerp(cy, CY, m), lerp(SLOTR, 3.35, m), spin if m <= 0 else lerp(spin, k * NOTCH, min(1, m * 3))
            shadow(ax, 1, x, y, R, th, al * (1 - w), GOLD, ms=lerp(13, 34, m), links=0.2)
            rose(ax, th, w, x, y, R)
        else:
            shadow(ax, e, lerp(cx, CX, 0.6 * m), cy, SLOTR, e * spin, al * (1 - ease(1.6 * m)), GOLD if gold else BLUE, ms=13, links=0.2)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    ax.set_facecolor(BG)
    if t < 0.62:
        rose(ax)
        return
    heading(ax, 'cutting the circle', by(t, 0.7, 0.6) * (1 - by(t, B.s(1) - 0.3, 0.5)))
    opening(ax, t, B)
    four_planes(ax, t, B)
    circle30(ax, t, B)
    chain_beats(ax, t, B)
    landscape(ax, t, B)
    shadows(ax, t, B)
    closing(ax, t, B)
