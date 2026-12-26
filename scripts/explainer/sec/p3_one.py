"""One dial: six of the pictures of this part, all computed from the same number, change at the same moment; then one dial for every prime,
tied together by the balance; then what is open; and the tree of the opening, read backwards: one trunk.

The viewer comes away with the claim made visible: the roots, the horizons, the two points of the modular curve, the flow with a steady
source, the sky and the mined share are one quadratic. Nothing in the six panels is drawn separately; turn the dial past the edge and all six
change together. The second half, the balance over the primes, is what the big proofs close on. What is a theorem and what is the project's
picture is said in words.

Claims:
- the roots of x^2 - l x + q leave the line for the circle of radius root q exactly when l^2 < 4 q -> classical (Vieta)
- the horizons of the hole of mass l/4 and spin root q / 2 are half the roots -> `HeckeHoles.kerrDelta_hole`
- the horizons as points i r/a of the half-plane: on the axis with two horizons, on the unit circle past full spin, meeting at i ->
  Vendor/Whole/Dec25/HoleComplexTime/TwoHorizons.lean:72 flip_swaps_horizons, :482 horizon_wall, horizons_meet_iff
- y' = y^2 - l y + q has a solution for all time exactly when 4 q <= l^2 -> Vendor/Whole/Dec25/PenroseFocusing/RicciFocus.lean:204 forever_iff
- l / root q is the trace of a boost of the sky outside the edge and of a turn inside it -> Vendor/Whole/Dec25/PenroseSky/Sky.lean:373
  ramanujan_iff_sky_turns, :280 boost_sky
- the share of M^2 that cannot be mined is the larger root over the sum, one half at the edge ->
  Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean:443 irrShare_hole, :479 irrShare_edge
- one dial per prime for a real curve, y^2 = x^3 - x: every dial inside the edge -> classical (Hasse); the point counts are computed here
- what is lost at one place is made up at others: the change of degree of a lattice modification is a sum over its places ->
  Vendor/Whole/Dec14/AbsoluteShtuka: `degChange_eq_sum`, `balanced_iff`; the bars under the beam -> schematic drawing
- the closing step of OpenAI's proofs for zeros (extended Riemann hypothesis), abc, Beal and the rank is written in the project as the
  balance of degrees of a lattice changed at finitely many places; no single theorem has them all as instances -> big picture §3.3;
  `total_drop_le`, `frey_szpiro_legs`, `flagMod_degChange`, `quotMod_degChange_eq_sum`
- "one mechanism" is the project's picture and a claim (README claim 6), not a theorem -> claimed
- open: Ramanujan's bound for the waves of the table (`RamanujanPetersson`); the four-dimensional gap at weak coupling (`UniformGap`); the
  object above rank 24 (`GlobalShtuka`); the claimed blowup of Navier–Stokes, unreviewed -> open
- the tree of animal body plans is a drawing; that all animals share an ancestor -> schematic drawing; classical
Changed from the last cut: three words around a circle are replaced by the demonstration itself, one dial driving six computed pictures.
"""
from kit import *
from sec.p1_burst import branches, TCOL

TITLE = 'One mechanism?'
BEATS = [
    "So, are these proofs secretly one proof? Here is the best answer the project has.",
    ("Six pictures, and you've met five of them. The roots of a quadratic. The horizons of a black hole. Its two points in the half-plane of shapes. "
     "Light, with a steady source. How much of a hole can be mined. And a new one: the sky you see when you speed up, or turn.", 0.4),
    ("All six are wired to one dial. None of them is drawn separately: each is computed from the same number.", 2.2),
    ("And at one setting, everything happens at once. The roots collide. The horizons meet. The two points touch. The resting places disappear. The "
     "sky stops zooming, and starts to turn. That setting is the edge, and its mirror is one half.", 3.0),
    ("That's half of the answer: one object, seen from six sides. The other half is that there's one of these for every prime, and the steps "
     "behind them have to balance. Whatever is lost at one place is made up, there or somewhere else.", 1.6),
    ("The proofs about zeros, about sums, about powers and about ranks all close on that balance. Nobody has yet written them as a single "
     "theorem, so one mechanism is a picture with many proved parts, and still a claim.", 0.6),
    ("And the open questions sit where the picture says to look. Is every note of the billiard inside the edge? Does the gap survive at the "
     "strength of the real world? What is the object beyond eight dimensions? And will the claim about fluids stand?", 0.8),
    ("When life exploded, half a billion years ago, it looked like a dozen separate beginnings. It was one tree.", 0.8),
    ("This explosion may have a trunk too. And this is what it looks like so far.", 2.5),
]
Q = 5.0
SQ = math.sqrt(Q)
EDGE = 2 * SQ


def lam_at(t, B):
    s2, s3, e3 = B.s(2), B.s(3), B.e(3)
    if t < s2 + 1.0:
        return 6.4 + 0.25 * math.sin(0.9 * t)
    v0 = 6.4 + 0.25 * math.sin(0.9 * (s2 + 1.0))
    v = keyed(t, [(s2 + 1.0, v0), (s2 + 4.0, 7.6), (s3 - 0.6, 5.0), (s3 + 2.6, EDGE), (s3 + 4.2, EDGE), (s3 + 8.5, 2.6), (s3 + 12.0, 0.7), (e3 - 1.2, 3.2),
                  (B.s(4) + 1.0, 3.2)])
    if t < B.s(7):
        return v + 0.0
    return 3.2 + 1.2 * math.sin(0.7 * (t - B.s(7)))


# ---------------------------------------------------------------------------------------------------------- the six panels
# each draws in local units: x in -2.9..2.9, y in -1.45..1.45

def p_roots(ax, lam, a, t):
    r1, r2 = roots(lam, Q)
    k = 0.36
    ax.plot([-2.8, 2.8], [0, 0], color=DIM, lw=1.2, alpha=a)
    ax.plot([-0.9, -0.9], [-1.4, 1.4], color=DIM, lw=1.2, alpha=a)
    th = np.linspace(0, 2 * math.pi, 100)
    on = lam * lam < 4 * Q
    ax.plot(-0.9 + k * SQ * np.cos(th), k * SQ * np.sin(th), color=YELLOW, lw=2.4 if on else 1.2, alpha=a * (0.95 if on else 0.35), ls='-' if on else (0, (3, 4)))
    for z, c in ((r2, BLUE), (r1, GOLD)):
        glowdot(ax, -0.9 + k * z.real, k * z.imag, c, a, ms=11, r=2)


def p_hole(ax, lam, a, t):
    r1, r2 = roots(lam, Q)
    k = 0.42
    if lam * lam >= 4 * Q and lam > 0:
        R, r = r1.real / 2, r2.real / 2
        ax.add_patch(mp.Circle((0, 0), k * R, facecolor='#05060a', edgecolor=GOLD, lw=2.6, alpha=a))
        ax.add_patch(mp.Circle((0, 0), k * r, facecolor='#0d1a26', edgecolor=BLUE, lw=2.6, alpha=a))
        w = SQ / 2 / (R * R + Q / 4)                              # the outer horizon's rate of turning a / (r^2 + a^2)
        for j in range(3):
            g = 2.2 * w * t + 2 * math.pi * j / 3
            u = np.linspace(g - 0.8, g, 20)
            ax.plot(k * (R + 0.45) * np.cos(u), k * (R + 0.45) * np.sin(u), color=PURPLE, lw=2.2, alpha=0.7 * a)
    else:
        u = np.linspace(0, 2 * math.pi, 60)
        ax.plot(k * SQ / 2 * np.cos(u), k * SQ / 2 * np.sin(u), color=RED, lw=1.4, ls=(0, (2, 4)), alpha=0.6 * a)
        for j in range(4):
            g = 1.9 * t + math.pi * j / 2
            u = np.linspace(g - 0.9, g, 20)
            ax.plot(k * 2.1 * np.cos(u), k * 2.1 * np.sin(u), color=PURPLE, lw=2.2, alpha=0.7 * a)
        glowdot(ax, 0, 0, RED, a, ms=7, r=2)


def p_half(ax, lam, a, t):
    r1, r2 = roots(lam, Q)
    y0, k = -1.3, 0.95
    ax.plot([-2.8, 2.8], [y0, y0], color=GREY, lw=1.6, alpha=a)
    u = np.linspace(0, math.pi, 80)
    on = lam * lam < 4 * Q
    ax.plot(k * np.cos(u), y0 + k * np.sin(u), color=YELLOW, lw=2.4 if on else 1.3, alpha=a * (0.95 if on else 0.45))
    ax.plot([0, 0], [y0, 1.4], color=GREY if on else WHITE, lw=1.2, alpha=a * 0.6)
    for x in (-0.5, 0.5):
        ax.plot([k * x, k * x], [y0 + k * math.sqrt(3) / 2, 1.4], color=DIM, lw=1.2, alpha=0.8 * a)
    for z, c in ((r2, BLUE), (r1, GOLD)):
        p = 1j * z / SQ
        if p.imag > 0:
            glowdot(ax, k * p.real, min(1.4, y0 + k * p.imag), c, a, ms=11, r=2)


@lru_cache(maxsize=512)
def _flow(lam10):
    """Solutions of y' = y^2 - l y + q from a column of starting values, until they leave the window."""
    lam = lam10 / 50.0
    y = np.linspace(-4.0, 9.0, 22)
    out = [y.copy()]
    dt = 0.02
    for _ in range(110):
        for _s in range(2):
            f = lambda v: np.clip(v * v - lam * v + Q, -300, 300)
            k1 = f(y)
            k2 = f(y + dt / 2 * k1 / 2)
            y = np.clip(y + dt / 2 * k2, -60, 60)
        out.append(y.copy())
    return np.array(out)


def p_flow(ax, lam, a, t):
    F = _flow(int(round(lam * 50)))
    n = len(F)
    X = np.linspace(-2.75, 2.75, n)
    k, c = 0.26, 1.9
    for j in range(F.shape[1]):
        y = (F[:, j] - c - 0.4) * k
        m = int(np.argmax(np.abs(y) > 1.45)) if np.any(np.abs(y) > 1.45) else n
        if m > 1:
            esc = m < n and y[m] > 0
            ax.plot(X[:m], y[:m], color=RED if esc else TEAL, lw=1.7, alpha=0.75 * a)
            h = (t * 22 + 9 * j) % n
            i = int(h)
            if i < m:
                ax.plot([X[i]], [y[i]], 'o', color=WHITE, ms=4, alpha=a)
    if lam * lam >= 4 * Q:
        r1, r2 = roots(lam, Q)
        for z, col in ((r1.real, GOLD), (r2.real, BLUE)):
            ax.plot([-2.75, 2.75], [(z - c - 0.4) * k] * 2, color=col, lw=2.6, alpha=a)


_RNG = np.random.default_rng(3)
STARS = (np.exp(_RNG.uniform(-3.2, 1.2, 150)), _RNG.uniform(0, 2 * math.pi, 150))


def p_sky(ax, lam, a, t, phase):
    """w -> e^z w, with 2 cosh(z/2) = l / root q: `phase` is the accumulated complex speed."""
    lr, th = np.log(STARS[0]), STARS[1]
    span = 4.4
    rr = np.exp((lr + 3.2 + phase.real) % span - 3.2)
    aa = th + phase.imag
    x, y = rr * np.cos(aa), rr * np.sin(aa)
    zoom = abs(lam) > EDGE
    v = np.arccosh(abs(lam) / EDGE) if zoom else math.acos(max(-1, min(1, lam / EDGE)))
    for i in range(len(x)):
        if zoom:
            f = 1 - 0.10 * min(1.5, v) * 1.6
            q = (x[i] * f, y[i] * f)
        else:
            d = -0.16 * v / 1.2
            q = (x[i] * math.cos(d) - y[i] * math.sin(d), x[i] * math.sin(d) + y[i] * math.cos(d))
        if abs(x[i]) < 2.8 and abs(y[i]) < 1.42 and abs(q[0]) < 2.8 and abs(q[1]) < 1.42:
            ax.plot([x[i]], [y[i]], 'o', color=WHITE, ms=2.6, mec='none', alpha=a * min(1, 0.4 + 0.5 * rr[i]))
            ax.plot([q[0], x[i]], [q[1], y[i]], color=GOLD if zoom else YELLOW, lw=1.8, alpha=a * min(1, 0.35 + 0.5 * rr[i]), solid_capstyle='round')


def p_mine(ax, lam, a, t):
    """Christodoulou's right triangle: hypotenuse squared l, legs squared the two roots."""
    if lam * lam >= 4 * Q and lam > 0:
        r1, r2 = roots(lam, Q)
        k = 0.82
        A, Bb = k * math.sqrt(r1.real), k * math.sqrt(r2.real)
        x0, y0 = -A / 2, -Bb / 2
        ax.add_patch(mp.Polygon([(x0, y0), (x0 + A, y0), (x0 + A, y0 + Bb)], closed=True, facecolor=mix(BG, GOLD, 0.16), edgecolor='none', alpha=a))
        ax.plot([x0, x0 + A], [y0, y0], color=GOLD, lw=4.5, alpha=a, solid_capstyle='round')
        ax.plot([x0 + A, x0 + A], [y0, y0 + Bb], color=BLUE, lw=4.5, alpha=a, solid_capstyle='round')
        ax.plot([x0, x0 + A], [y0, y0 + Bb], color=WHITE, lw=3, alpha=a, solid_capstyle='round')
        ax.text(x0 + A / 2, y0 - 0.12, 'locked', color=GOLD, fontsize=17, ha='center', va='top', alpha=a)
        ax.text(x0 + A + 0.14, y0 + Bb / 2, 'spin', color=BLUE, fontsize=17, ha='left', va='center', alpha=a)
    else:
        ax.text(0, 0, 'no hole left', color=RED, fontsize=20, ha='center', va='center', alpha=a)


PANELS = [('the roots', p_roots), ('the horizons', p_hole), ('the half-plane of shapes', p_half), ('light with a source', p_flow), ('what can be mined', p_mine),
          ('your sky', p_sky)]


def rect(i, shrink=0.0):
    """Figure rectangle of panel i in the 3 x 2 grid; `shrink` gathers the six into one point."""
    w, h = 0.29, 0.29
    x, y = 0.045 + 0.31 * (i % 3), 0.625 - 0.355 * (i // 3)
    s = 1 - 0.93 * shrink
    cx, cy = lerp(x + w / 2, 0.5, shrink), lerp(y + h / 2, 0.53, shrink)
    return cx - w * s / 2, cy - h * s / 2, w * s, h * s


@lru_cache(maxsize=None)
def curve_dials():
    """For y^2 = x^3 - x: (p, a_p) with a_p = p - #affine points, at the odd primes below 80."""
    out = []
    for p in primes_upto(80)[1:]:
        p = int(p)
        sq = np.zeros(p, int)
        for y in range(p):
            sq[y * y % p] += 1
        out.append((p, p - int(sum(sq[(x * x * x - x) % p] for x in range(p)))))
    return out


_PHASE = {}


def sky_phase(t, B):
    """The complex speed summed from the start of the section (a fixed step, so every frame agrees)."""
    key = (tuple(B.starts), int(round(t * 30)))
    if key not in _PHASE:
        n = max(1, int(t * 30))
        ts = np.arange(n) / 30
        z = 0j
        for s in ts:
            lam = lam_at(s, B)
            x = abs(lam) / EDGE
            z += (0.75 * math.acosh(x) if x > 1 else 1j * 0.62 * math.acos(max(-1, min(1, lam / EDGE)))) / 30
        _PHASE[key] = z
    return _PHASE[key]


def draw(fig, t, B):
    lam = lam_at(t, B)
    ax = cam(fig)
    gather = B.q(4, 0.6, 2.4)
    if B.on(0) and not B.on(4) or gather < 1:
        ph = sky_phase(t, B)
        for i, (name, f) in enumerate(PANELS):
            a = B.q(0, 0.5 + 0.35 * i, 1.0) * (0.35 + 0.65 * B.q(1, 1.9 + [0.9, 2.6, 4.6, 7.6, 9.4, 11.6][i], 0.7)) * (1 - gather) ** 0.6
            if a <= 0.01:
                continue
            r = rect(i, gather)
            px = cam(fig, 0, 0, 2.95, rect=r, zorder=1)
            if f is p_sky:
                f(px, lam, a, t, ph)
            else:
                f(px, lam, a, t)
            if gather < 0.3:
                ax.text(16 * (r[0] + r[2] / 2), 9 * r[1] - 0.10, name, color=WHITE, fontsize=20, ha='center', va='top', alpha=a * (1 - 3 * gather))
    # the dial: a slider with its edge, and the wires
    d = B.q(2, 0.0, 1.0) * (1 - B.q(4, 0.2, 1.0))
    if d > 0:
        X = lambda v: 8 + 5.6 * v / 9.0
        y = 0.92
        ax.plot([X(-3.2), X(8.4)], [y, y], color=GREY, lw=3, alpha=d, solid_capstyle='round')
        ax.plot([X(-3.2), X(EDGE)], [y, y], color=YELLOW, lw=5, alpha=0.8 * d, solid_capstyle='round')
        ax.plot([X(EDGE)] * 2, [y - 0.28, y + 0.28], color=YELLOW, lw=3, alpha=d)
        near = math.exp(-((lam - EDGE) / 0.25) ** 2)
        ax.text(X(EDGE), y - 0.34, 'the edge', color=YELLOW, fontsize=19, ha='center', va='top', alpha=d)
        glowdot(ax, X(lam), y, WHITE, d, ms=17 + 8 * near, r=4)
        if near > 0.05:
            for i in range(6):
                r = rect(i)
                ax.add_patch(mp.FancyBboxPatch((16 * r[0], 9 * r[1]), 16 * r[2], 9 * r[3], boxstyle='round,pad=0,rounding_size=0.15', fill=False, ec=YELLOW, lw=3,
                                               alpha=0.9 * near * d))
    if B.on(0) and not B.on(2):
        txt(ax, 8, 0.75, 'one proof, or many?', B.win(0, 1, 0.8), size=30, color=YELLOW, ha='center')
    # one dial for every prime, on one beam
    row = B.q(4, 2.2, 1.8) * (1 - B.q(7, 0.0, 1.0))
    if row > 0:
        D = curve_dials()[:8] + [('$\\infty$', None)]
        small = B.q(6, 0.0, 1.4)
        yb = lerp(4.55, 6.45, small)
        push = 0.0
        if B.on(4):
            push = B.q(4, 6.4, 0.9) - B.q(4, 8.4, 1.6)               # one place gives, then the others make it up
        th = 0.10 * push
        L = 7.0
        glow(ax, [8 - L * math.cos(th), 8 + L * math.cos(th)], [yb - 1.05 - L * math.sin(th), yb - 1.05 + L * math.sin(th)], WHITE, row, lw=3.4, r=2)
        ax.add_patch(mp.Polygon([(7.45, yb - 2.1), (8.55, yb - 2.1), (8, yb - 1.08)], closed=True, color=GREY, alpha=row))
        for i, (p, ap) in enumerate(D):
            s = -6.4 + 1.6 * i
            x, y = 8 + s * math.cos(th), yb - 1.05 + s * math.sin(th) + 0.95
            q = B.q(4, 2.4 + 0.16 * i, 0.8) * (1 - B.q(7, 0.0, 1.0))
            R = 0.62
            u = np.linspace(0, 2 * math.pi, 70)
            ax.plot(x + R * np.cos(u), y + R * np.sin(u), color=YELLOW, lw=2, alpha=q)
            ang = math.acos(ap / (2 * math.sqrt(p))) if ap is not None else None
            for sg, c in ((1, GOLD), (-1, BLUE)) if ang is not None else ():
                glowdot(ax, x + R * math.cos(ang), y + sg * R * math.sin(ang), c, q, ms=9, r=2)
            ax.text(x, y, str(p), color=WHITE, fontsize=20, ha='center', va='center', alpha=q)
        # what a step loses at one place is made up at others: weights under the beam, infinity among the places
        off = 1 - B.q(5, 0.0, 0.8)
        g1, g2 = B.q(4, 6.4, 0.9) * off, B.q(4, 8.4, 1.6) * off
        for s, h, g_, c in ((-3.2, -0.62, g1, RED), (1.6, 0.25, g2, GREEN), (6.4, 0.37, g2, GREEN)):
            x, y = 8 + s * math.cos(th), yb - 1.05 + s * math.sin(th)
            if g_ > 0:
                ax.add_patch(mp.Rectangle((x - 0.3, y - 0.06 - 1.5 * abs(h) * g_), 0.6, 1.5 * abs(h) * g_, color=c, alpha=0.85 * row, lw=0))
        k = B.win(4, 4, 0.8) * B.q(4, 3.4, 1.0)
        txt(ax, 8, 7.4, 'one dial for every prime', k, size=30, color=WHITE, ha='center')
        names = ['zeros', 'sums', 'powers', 'ranks']
        for i, nm in enumerate(names):                           # the four proofs come to rest on the beam
            q = B.q(5, 0.7 + 0.75 * i, 1.0) * (1 - small)
            if q > 0:
                x = 3.2 + 3.2 * i
                y0_ = lerp(0.4, yb - 2.75, ease_out(q))
                ax.text(x, y0_, nm, color=[BLUE, TEAL, GOLD, GREEN][i], fontsize=28, ha='center', va='center', alpha=q)
                arrow(ax, x, y0_ + 0.4, x, yb - 1.25, a=q, color=[BLUE, TEAL, GOLD, GREEN][i], lw=2.4)
        txt(ax, 8, 0.85, 'proved in parts, and as a whole a claim', B.win(5, 5, 0.8) * B.q(5, 7.0, 1.0), size=24, color=GREY, ha='center')
    # what is open: four dim lamps
    o = B.win(6, 6, 0.8)
    if o > 0:
        for i, (l1, l2, st) in enumerate([('every note', 'inside the edge?', 3.0), ('the gap', 'in the real world?', 5.6), ('beyond', 'eight dimensions?', 8.6),
                                          ('fluids', 'will it stand?', 10.9)]):
            q = B.q(6, st, 0.8) * o
            x = 2.6 + 3.6 * i
            pulse = 0.55 + 0.45 * math.sin(2.0 * t + 1.4 * i)
            if q > 0:
                ax.add_patch(mp.Circle((x, 2.9), 0.42, fill=False, ec=RED, lw=3, alpha=q))
                ax.add_patch(mp.Circle((x, 2.9), 0.28, color=RED, alpha=0.5 * q * pulse, lw=0))
                txt(ax, x, 2.02, l1, q, size=23, color=WHITE, ha='center')
                txt(ax, x, 1.45, l2, q, size=23, color=GREY, ha='center')
    # the tree again
    g = B.q(7, 0.4, 3.4)
    if g > 0:
        x0, y0 = 8.0, 2.55
        col = B.q(8, 0.3, 1.6)
        nm = ['Riemann', 'abc', 'Beal', 'ranks', 'Artin', 'Yang–Mills', 'fluids', 'primes in classes']
        for bx, by, st, i, trunk in branches():
            q = ease((g * 1.3 - 0.8 * st) / 0.5)
            if q <= 0:
                continue
            x, y = partial(bx, by, q)
            ax.plot(x0 + 1.12 * x, y0 + 1.02 * y, color=TCOL[i], lw=3.0 if trunk else 1.2, alpha=0.85 if trunk else 0.42, solid_capstyle='round')
            if trunk and col > 0:
                ang = math.atan2(by[-1], bx[-1])
                ha = 'center' if abs(math.cos(ang)) < 0.45 else ('left' if bx[-1] > 0 else 'right')
                tx, ty = x0 + 1.12 * bx[-1] + (0.15 if ha == 'left' else -0.15 if ha == 'right' else 0), y0 + 1.02 * by[-1] + 0.32
                ax.text(tx, ty, nm[i], color=WHITE if nm[i] != 'fluids' else RED, fontsize=22, ha=ha, va='center', alpha=col)
        if col > 0:                                              # the trunk is the dial
            R = 0.95
            yc = 1.55
            u = np.linspace(0, 2 * math.pi, 90)
            ax.add_patch(mp.Circle((x0, yc), R, color=BG, alpha=col, zorder=6))
            glow(ax, x0 + R * np.cos(u), yc + R * np.sin(u), YELLOW, col, lw=3, r=3, zorder=7)
            ang = math.acos(max(-1, min(1, lam_at(t, B) / EDGE)))
            for sg, c in ((1, GOLD), (-1, BLUE)):
                glowdot(ax, x0 + R * math.cos(ang), yc + sg * R * math.sin(ang), c, col, ms=13, r=3, zorder=8)
            ax.plot([x0, x0], [yc - R, yc + R], color=YELLOW, lw=1.2, alpha=0.5 * col, zorder=7)
            ax.text(x0, yc, '½', color=WHITE, fontsize=26, ha='center', va='center', alpha=col, zorder=9)
