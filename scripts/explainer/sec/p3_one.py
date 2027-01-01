"""One dial: six of the pictures of this part, all computed from the same number, change at the same moment; then one dial for every prime,
tied together by the balance; then what is open; then the answer so far, over the six pictures again, and the hand-over: the last of them, the sky, grows
into the ball where Part IV begins.

It opens on the last picture of p3_euler: the line of the zeros rolls up into the circle of the roots (x = q^s takes the line at one half to the
circle of radius root q), and the other five pictures come up beside it.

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
- open: Ramanujan's bound for the waves of the table (`RamanujanPetersson`); the four-dimensional gap at weak coupling (`UniformGap`); gravity quantised at all
  points of space at once (`RootII`, Vendor/Whole/Dec24/GravityLaw/Root/Theory.lean:78, a statement for the metrics with one direction of dependence, not proved; at one
  point it is a theorem, Root/Path.lean:70 RootI); the law of the steps above rank 8, as one object at every rank (Dec15/GlobalShtuka/GlobalShtuka.lean:540, :644
  RungNodes: the steps themselves and their balance are proved at every rank 8k, `rungInf_balancedInf`; what is asked is the count of steps between all the lattices of a
  rank and its Frobenius equation; dag/STATE.md, "above rank 8"; rank 8 itself has no hypothesis); the claimed blowup of Navier–Stokes, two proofs, neither with an outside review that was found (p1_fluids) -> open
- "behind every face the same motion": the dial's number, over root q, is the trace of a zoom of the sky outside the edge and of a turn inside it -> Sky.lean:373, :280, above; the
  other five pictures are drawn from that number and do not themselves turn (past the edge there is no hole left to mine). "One object, with six faces" is the
  project's picture, as said in beat 5
- the three pictures that run past in beat 8 are a few seconds of p3_kerr, p3_billiard and p3_ricci
- the last picture is p4_join's `sky`, which p4_turn opens on; the flat field of stars of the sixth picture becoming the ball is a change of picture, not a claim
- the five windows: gravity's is a sheet of small billiard tables, one lit (a point of space, proved), the others joined to it by dotted threads -> schematic; the wave and the settings of its dials, prime after prime, are Hejhal's numbers of p3_billiard, on the edge's circle at every
  prime up to 97 (always: open); the turning figure is E8's 240 shortest vectors in its Coxeter plane; the two levels and the swirl -> schematic
Changed from the last cut: (27 December) the tree has gone to the film's last chapter, p5_tree; beats 7 to 9 hand over to Parts IV and V instead. (26 December) a fifth open question, gravity at every point; "the law of the steps" for "the object" beyond eight dimensions. Before that: three words around a circle are replaced by the demonstration itself, one dial driving six computed pictures.
"""
from engine import TAIL, cue as word_at, Beats
from kit import *
import p4_join as J
import sec.p3_euler as euler
from sec.p3_billiard import half_tile
import clips

TITLE = 'One mechanism?'
BEATS = [
    "So, are these proofs secretly one proof? Here is the best answer the project has.",
    ("Six pictures, and you've met five of them. The roots of a quadratic. The horizons of a black hole. Its two points in the half-plane of shapes. "
     "Light, with a steady source. How much of a hole can be mined. And a new one: the sky you see when you speed up, or turn.", 0.2),
    ("All six are wired to one dial. None of them is drawn separately: each is computed from the same number.", 0.9),
    ("And at one setting, everything happens at once. The roots collide. The horizons meet. The two points touch. The resting places disappear. The "
     "sky stops zooming, and starts to turn. That setting is the edge, and its mirror is one half.", 0.9),
    ("That's half of the answer: one object, seen from six sides. The other half you've just seen: one of these for every prime, strangers to "
     "each other, and still the steps behind them have to balance. Whatever is lost at one place is made up, there or somewhere else.", 0.9),
    ("The proofs about zeros, about sums, about powers and about ranks all close on that balance. Nobody has yet written them as a single "
     "theorem, so one mechanism is a picture with many proved parts, and still a claim.", 0.6),
    ("And the open questions sit where the picture says to look. Is every note of the billiard inside the edge? Does the gap survive at the "
     "strength of the real world? Can gravity be made quantum at every point of space at once? What is the law of the steps beyond eight dimensions? "
     "And will the claim about fluids stand?", 0.6),
    ("So that's the answer so far. One object, with six faces, and one of them for every prime. And behind every face the same motion: a zoom, and past the "
     "edge, a turn.", 0.9),
    ("But this is only the outline. We went by black holes, universes and empty space very fast. The next two parts go back, and go inside.", 0.4),
    ("First, that turning sky, up close.", 1.8),
]
Q = 5.0
SQ = math.sqrt(Q)
EDGE = 2 * SQ
A5 = -2.0                                                      # the curve's own number at five (checked in `prepare`)


def prepare(work):
    euler.prepare(work)
    clips.ensure(work, list(BACK.values()))
    assert dict(curve_dials()[:8])[5] == A5


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def lam_at(t, B):
    s2, s7 = B.s(2), B.s(7)
    if t < s2 + 1.0:
        return 6.4 + 0.25 * math.sin(0.9 * t)
    if t >= s7:                                              # once more through the dial: outside the edge, at it, inside
        g = lambda f: cue(B, 7, f)
        return keyed(t, [(s7, 7.6), (g('a zoom') + 0.3, 6.3), (g('the edge') + 0.1, EDGE), (g('the edge') + 0.35, EDGE), (g('a turn') + 0.5, 2.2), (g('a turn') + 6.0, 1.2)])
    v0 = 6.4 + 0.25 * math.sin(0.9 * (s2 + 1.0))
    c = lambda f: cue(B, 3, f)
    return keyed(t, [(s2 + 1.0, v0), (cue(B, 2, 'None of') + 0.4, 7.8), (B.e(2) - 1.4, 5.4), (B.s(3) + 0.4, 5.9), (c('The roots') + 0.45, EDGE),
                     (c('The resting') - 0.1, EDGE), (c('The sky'), 4.2), (c('and starts') + 1.0, 2.4), (c('That setting') - 0.3, 1.0),
                     (c('the edge') + 0.1, EDGE), (c('one half') + 0.7, EDGE), (B.s(4) + 0.3, 3.2), (cue(B, 4, 'one object') + 0.3, 3.2),
                     (cue(B, 4, 'one of these') - 0.3, A5)])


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
        x0, y0 = -A / 2, 0.15 - Bb / 2
        ax.add_patch(mp.Polygon([(x0, y0), (x0 + A, y0), (x0 + A, y0 + Bb)], closed=True, facecolor=mix(BG, GOLD, 0.16), edgecolor='none', alpha=a))
        ax.plot([x0, x0 + A], [y0, y0], color=GOLD, lw=4.5, alpha=a, solid_capstyle='round')
        ax.plot([x0 + A, x0 + A], [y0, y0 + Bb], color=BLUE, lw=4.5, alpha=a, solid_capstyle='round')
        ax.plot([x0, x0 + A], [y0, y0 + Bb], color=WHITE, lw=3, alpha=a, solid_capstyle='round')
        ax.text(x0 + A / 2, y0 - 0.12, 'locked', color=GOLD, fontsize=22, ha='center', va='top', alpha=a)
        ax.text(x0 + A + 0.14, y0 + Bb / 2, 'spin', color=BLUE, fontsize=22, ha='left', va='center', alpha=a)
    else:
        ax.text(0, 0, 'no hole left', color=RED, fontsize=26, ha='center', va='center', alpha=a)


PANELS = [('the roots', p_roots), ('the horizons', p_hole), ('the half-plane of shapes', p_half), ('light with a source', p_flow), ('what can be mined', p_mine),
          ('your sky', p_sky)]


def rect(i, shrink=0.0, grow=0.0):
    """Figure rectangle of panel i in the 3 x 2 grid; `shrink` gathers the six into one point, `grow` brings one forward."""
    w, h = 0.29, 0.27
    x, y = 0.045 + 0.31 * (i % 3), 0.650 - 0.340 * (i // 3)
    s = (1 - 0.93 * shrink) * (1 + 0.07 * grow)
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


CUE6 = ('The roots', 'The horizons', 'Its two', 'Light', 'How much', 'And a new')          # when the voice names each picture (beat 1)
HIT = ('The roots', 'The horizons', 'The two', 'The resting', None, 'The sky')                # and when it says what the edge does to it (beat 3)
RAIL = 1.12                                                                                   # the dial's height on the screen
DX = lambda v: 3.0 + 10.0 * v / 8.4                                                           # its settings from 0 to 8.4


def last_picture(ax, t):
    """The end of p3_euler, at rest; its line of zeros rolls up into the circle of the first picture."""
    u = ease((t - 0.75) / 1.5)
    if t > 2.6:
        return
    rest = 1 - at(t, 0.45, 0.8)
    euler.scene_beam(ax, 1e3, Beats([0.0] * 11, [0.0] * 9 + [12.0, 22.0], 1e3), rest=rest, line=0.0)
    s = np.linspace(-1, 1, 160)
    r = rect(0)
    k = 9 * r[3] / 2.95                                      # world units per unit of the panel
    cx, cy, R = 16 * (r[0] + r[2] / 2) - 0.9 * k, 9 * (r[1] + r[3] / 2), 0.36 * SQ * k
    th = math.pi * s                                         # the line's middle goes to the right-hand end, its two ends meet at the left
    X, Y = lerp(8.0, cx, u), lerp(5.9, cy, u)
    L = lerp(2.35, math.pi * R, u)                           # half the length; bent more and more
    bend = max(1e-3, u) * math.pi
    rho = L / bend
    x, y = X + rho * (np.cos(bend * s) - 1) + lerp(0.0, R, u), Y + rho * np.sin(bend * s)
    a = 1 - at(t, 1.95, 0.6)
    glow(ax, x, y, YELLOW, a, lw=3.4, r=3, zorder=5)


def wire(i, x):
    """The way from the dial's knob to picture i: up to a common line, along it to the gap beside the column, up, and in."""
    r = rect(i)
    gx, y = 16 * r[0] - 0.20, 9 * (r[1] + r[3] / 2)
    return np.array([x, x, gx, gx, 16 * r[0] - 0.02]), np.array([RAIL, 2.16, 2.16, y, y])


def six_pictures(fig, ax, t, B):
    one = cue(B, 4, 'one object')
    gather = at(t, one - 0.2, 2.0)
    if gather >= 1:
        return
    lam, ph = lam_at(t, B), sky_phase(t, B)
    named = [cue(B, 1, f) for f in CUE6] + [B.s(2)]
    hit = [cue(B, 3, f) if f else None for f in HIT]
    near = math.exp(-((lam - EDGE) / 0.25) ** 2) * float(B.on(3))
    wired = at(t, cue(B, 2, 'wired') - 0.3, 1.3) * (1 - at(t, B.s(4), 0.7))
    lit = at(t, B.s(2) - 0.1, 0.6)
    for i, (name, f) in enumerate(PANELS):
        foc = at(t, named[i] - 0.1, 0.4) * (1 - at(t, named[i + 1] - 0.1, 0.5))
        if hit[i] and B.on(3):                               # brought forward again when its own collision is named
            nxt = [h for h in hit if h and h > hit[i]] + [cue(B, 3, 'That setting')]
            foc = at(t, hit[i] - 0.1, 0.35) * (1 - at(t, min(nxt) - 0.1, 0.35))
        a = at(t, (1.9 if i == 0 else 1.6 + 0.22 * i), 0.8) * lerp(0.40 + 0.25 * at(t, named[i] - 0.1, 0.4) + 0.35 * foc, 1.0, lit) * (1 - gather) ** 0.6
        if a <= 0.01:
            continue
        r = rect(i, gather, foc)
        px = cam(fig, 0, 0, 2.95, rect=r, zorder=1)
        f(px, lam, a, t, ph) if f is p_sky else f(px, lam, a, t)
        if gather < 0.3:
            ax.text(16 * (r[0] + r[2] / 2), 9 * r[1] - 0.08, name, color=mix(WHITE, YELLOW, foc), fontsize=22, ha='center', va='top', alpha=a * (1 - 3 * gather))
        q = rect(i)
        fr = max(0.22 * wired, 0.95 * near, 0.95 * foc * float(B.on(3))) * (1 - at(t, B.s(4), 0.7))
        if fr > 0.02:
            ax.add_patch(mp.FancyBboxPatch((16 * q[0], 9 * q[1]), 16 * q[2], 9 * q[3], boxstyle='round,pad=0,rounding_size=0.15', fill=False, ec=YELLOW,
                                           lw=2 + 2.5 * foc * float(B.on(3)), alpha=fr))
        if wired > 0:                                        # the wire, and what runs along it
            wx, wy = wire(i, DX(lam))
            X, Y = partial(wx, wy, wired if t < B.s(4) else 1.0)
            ax.plot(X, Y, color=YELLOW, lw=2.2, alpha=0.42 * min(1.0, wired * 3), zorder=2)
            if t > cue(B, 2, 'wired') + 0.8:
                g = (0.55 * t + 0.29 * i) % 1.0
                X, Y = partial(wx, wy, g)
                glowdot(ax, X[-1], Y[-1], YELLOW, wired * math.sin(math.pi * g) ** 0.5, ms=7, r=2, zorder=6)
    d = at(t, B.s(2), 0.8) * (1 - at(t, B.s(4), 0.7))
    if d > 0:                                                # the dial
        ax.plot([DX(0), DX(8.4)], [RAIL] * 2, color=GREY, lw=3.4, alpha=d, solid_capstyle='round', zorder=3)
        ax.plot([DX(0), DX(EDGE)], [RAIL] * 2, color=YELLOW, lw=5.5, alpha=0.85 * d, solid_capstyle='round', zorder=3)
        ax.plot([DX(EDGE)] * 2, [RAIL - 0.27, RAIL + 0.27], color=YELLOW, lw=3.4, alpha=d, zorder=3)
        ed = d * at(t, B.s(3) + 0.1, 0.6)
        lab = 1.62
        h = d * at(t, cue(B, 3, 'one half') - 0.2, 0.5)
        if ed > 0:
            ax.add_patch(mp.Rectangle((DX(EDGE) + 0.66, lab - 0.27), 1.62 + 0.85 * h, 0.54, color=BG, alpha=ed, lw=0, zorder=7.5))
        ax.text(DX(EDGE) + 0.74, lab, 'the edge', color=YELLOW, fontsize=26, ha='left', va='center', alpha=ed, zorder=8)
        ax.text(DX(EDGE) + 2.48, lab, '½', color=WHITE, fontsize=36, ha='left', va='center', alpha=h, zorder=8)
        glowdot(ax, DX(lam), RAIL, WHITE, d, ms=17 + 8 * near, r=4, zorder=7)


NAMES = (('zeros', BLUE, 'about zeros'), ('sums', TEAL, 'about sums'), ('powers', GOLD, 'about powers'), ('ranks', GREEN, 'about ranks'))
ROW_S = [-6.4 + 1.6 * i for i in range(9)]                    # where the nine places sit on the beam


def beam(ax, t, B):
    """One object, seen from six sides, is one dial; the dial of five steps into a row, one for each prime; a beam comes in under them."""
    t0, tp, ts, tb = cue(B, 4, 'one object'), cue(B, 4, 'one of these'), cue(B, 4, 'strangers'), cue(B, 4, 'and still')
    tl, tm = cue(B, 4, 'Whatever'), cue(B, 4, 'is made up')
    if t < t0 - 0.2:
        return
    leave = at(t, B.s(7) - 0.1, 0.9)
    if leave >= 1:
        return
    a = 1 - leave
    D = curve_dials()[:8] + [('$\\infty$', None)]
    up, small = at(t, B.s(5) - 0.2, 1.0), at(t, B.s(6) - 0.2, 1.1)
    yb = lerp(lerp(4.9, 6.35, up), 7.25, small)               # the height of the dials
    dim = lerp(1.0, 0.40, small)
    # the tilt: one place gives, the others make it up; then each proof puts its weight on, and it comes level again
    push = at(t, tl - 0.15, 0.9) - at(t, tm - 0.15, 1.5)
    push += 0.35 * math.sin(4.2 * (t - tb - 0.6)) * math.exp(-1.5 * max(0.0, t - tb - 0.6)) * at(t, tb + 0.5, 0.2)
    knocks = []
    for i, (nm, c, f) in enumerate(NAMES):
        u = t - cue(B, 5, f) - 0.75
        k = ease(u / 0.25) * (1 - ease((u - 0.3) / 0.6))
        knocks.append(k)
        push += (0.8, 0.45, -0.45, -0.8)[i] * k
    th, L = 0.10 * push, 7.0
    P = lambda s, h=0.0: (8 + s * math.cos(th) - h * math.sin(th), yb - 1.05 + s * math.sin(th) + h * math.cos(th))
    row = at(t, tb - 0.1, 0.8) * a * dim
    if row > 0:                                              # the beam
        lo = 0.9 * (1 - at(t, tb - 0.1, 0.8))
        (x0, y0), (x1, y1) = P(-L), P(L)
        glow(ax, [x0, x1], [y0 - lo, y1 - lo], WHITE, row, lw=3.6, r=2)
        ax.add_patch(mp.Polygon([(7.45, yb - 2.1 - lo), (8.55, yb - 2.1 - lo), (8, yb - 1.08 - lo)], closed=True, color=GREY, alpha=row))
    # the one dial, and then all of them
    big = at(t, t0 + 0.7, 1.2)
    go = at(t, tp - 0.35, 1.0)
    for i, (p, ap) in enumerate(D):
        s = ROW_S[i]
        q = big if i == 1 else at(t, tp + 0.35 + 0.13 * abs(i - 1), 0.6)
        if q <= 0:
            continue
        x, y = P(s, 0.95)
        R = 0.62
        if i == 1:                                           # five was the dial of the six pictures
            x, y, R = lerp(8.0, x, go), lerp(4.77, y, go), lerp(1.75, R, go)
        else:
            x, y = lerp(P(ROW_S[1], 0.95)[0], x, ease_out(q)), y
        u = np.linspace(0, 2 * math.pi, 90)
        glow(ax, x + R * np.cos(u), y + R * np.sin(u), YELLOW, a * dim * q, lw=lerp(3.6, 2.2, go) if i == 1 else 2.2, r=2 if i == 1 and go < 1 else 0)
        if ap is not None:                                   # they start on the edge, and each goes to its own setting in its own time
            own = math.acos(ap / (2 * math.sqrt(p)))
            v = at(t, ts - 0.1 + 0.26 * ((5 * i) % 8), 0.9)
            ang = lerp(math.acos(lam_at(t, B) / EDGE) if t < B.s(7) and abs(lam_at(t, B)) < EDGE else 0.0, own, at(t, ts, 1.0)) if i == 1 else lerp(0.0, own, v)
            for sg, c in ((1, GOLD), (-1, BLUE)):
                glowdot(ax, x + R * math.cos(ang), y + sg * R * math.sin(ang), c, a * dim * q, ms=lerp(17, 9, go) if i == 1 else 9, r=2)
        ax.text(x, y, str(p), color=WHITE, fontsize=lerp(40, 22, go) if i == 1 else 22, ha='center', va='center', alpha=a * dim * (go if i == 1 else q))
    # what a step loses at one place is made up, there or at others: weights under the beam, infinity among the places
    off = 1 - at(t, B.s(5) - 0.3, 0.7)
    g1, g2, g3 = at(t, tl - 0.15, 0.8) * off, at(t, tm - 0.1, 0.8) * off, at(t, cue(B, 4, 'or somewhere') - 0.15, 0.8) * off
    for s, h, g_, c, w in ((-3.2, 0.62, g1, RED, 0.62), (-3.2, 0.14, g2, GREEN, 0.40), (1.6, 0.20, g3, GREEN, 0.62), (6.4, 0.28, g3, GREEN, 0.62)):
        if g_ > 0:
            x, y = P(s)
            ax.add_patch(mp.Rectangle((x - w / 2, y - 0.08 - 2.0 * h * g_), w, 2.0 * h * g_, color=c, alpha=0.9 * row, lw=0, zorder=3 + (c == GREEN)))
    ax.text(15.4, 1.0, 'schematic', color=GREY, fontsize=20, ha='right', va='center', alpha=0.9 * g1)
    # the four proofs come up to the beam; each knocks it, and it comes level
    st = 1 - small
    tn, tq, tw = cue(B, 5, 'Nobody'), cue(B, 5, 'with many'), cue(B, 5, 'and still a claim')
    for i, (nm, c, f) in enumerate(NAMES):
        q = at(t, cue(B, 5, f) - 0.1, 0.85) * st
        if q <= 0:
            continue
        s = (-4.8, -1.6, 1.6, 4.8)[i]
        x, y = P(s)
        yn = lerp(2.4, yb - 2.35, ease_out(q))
        ok = at(t, tq + 0.28 * i, 0.4)                       # proved, each on its own
        glow(ax, [x - 0.8, x + 0.8], [yn - 0.36] * 2, GREEN, ok * st, lw=3, r=2)
        ax.text(x, yn, nm, color=c, fontsize=30, ha='center', va='center', alpha=q)
        arrow(ax, x, yn + 0.38, x, y - 0.12, a=q, color=c, lw=2.6 + 3 * knocks[i], head=18)
        j = at(t, tn + 0.15 * i, 1.0) * st                   # and the one statement they would all be cases of
        if j > 0:
            X, Y = partial([x, lerp(x, 8, 0.72)], [yn - 0.50, 2.12], j)
            ax.plot(X, Y, color=GREY, lw=2.4, ls=(-14 * t, (4, 4)), alpha=0.9 * j, zorder=2)
    f = at(t, tn + 0.5, 0.7) * st
    if f > 0:
        r_ = at(t, tw - 0.1, 0.5)
        ax.add_patch(mp.FancyBboxPatch((4.35, 1.10), 7.3, 0.98, boxstyle='round,pad=0,rounding_size=0.18', fc=mix(BG, RED, 0.10 * r_), ec=mix(GREY, RED, r_), lw=2.8,
                                       ls=(-10 * t, (5, 4)), alpha=f, zorder=3))
        ax.text(8, 1.58, 'one theorem: not yet written', color=GREY, fontsize=26, ha='center', va='center', alpha=f * (1 - r_), zorder=4)
        ax.text(8, 1.58, 'proved in parts; as a whole, a claim', color=WHITE, fontsize=26, ha='center', va='center', alpha=f * r_, zorder=4)


# ------------------------------------------------------------------------------------------------------------ what is open

WX, WY, WR = (1.90, 4.95, 8.00, 11.05, 14.10), 3.55, 1.26      # the five windows under the beam


def w_note(ax, x, y, a, t, clip):
    """The first odd wave of the table, sounding; on the window's rim, which is the edge, the settings of its dials, prime after prime."""
    d = euler.D()
    g = d['wave'] * math.cos(3.2 * t)
    im = euler.wave_cmap()(np.clip(0.5 + 0.5 * np.sign(g) * np.abs(g) ** 0.75, 0, 1))
    im[..., 3] = a
    h = ax.imshow(im, extent=(x - 3.1, x + 3.1, y - 1.40, y + 1.55), origin='lower', interpolation='bilinear', zorder=2, aspect='auto')
    h.set_clip_path(clip)
    ps = [int(p) for p in primes_upto(97)]
    u = (t * 1.5) % len(ps)
    k, v = int(u), ease((u - int(u)) / 0.6)
    ang = [math.acos(max(-1, min(1, float(d['cn'][ps[j % len(ps)] - 1]) / 2))) for j in (k, k + 1)]
    z = lerp(ang[0], ang[1], v)
    for sg, c in ((1, GOLD), (-1, BLUE)):
        glowdot(ax, x + WR * math.cos(z), y + sg * WR * math.sin(z), c, a, ms=13, r=2, zorder=8)


def w_gap(ax, x, y, a, t, clip):
    """Two levels: the even state, and the lowest thing that moves."""
    h = 0.62 + 0.30 * math.sin(1.1 * t)
    u = np.linspace(-1, 1, 80)
    w = 1.02
    glow(ax, x + w * u, 0 * u + y - 0.62, GREEN, a, lw=4, r=2, zorder=4)
    glow(ax, x + w * u, y - 0.62 + h + 0.09 * np.sin(9 * u) * math.cos(6 * t) * np.cos(math.pi * u / 2), GOLD, a, lw=3.4, r=2, zorder=4)
    if h > 0.42:
        ax.annotate('', (x + 0.55, y - 0.62 + h - 0.06), (x + 0.55, y - 0.56), arrowprops=dict(arrowstyle='<->', color=WHITE, lw=2.4, alpha=a, shrinkA=0, shrinkB=0), zorder=5)


def w_points(ax, x, y, a, t, clip):
    """Points of space, each with its own billiard table: at one of them the theorem stands; the threads to the others are what is asked."""
    T = 0.205 * (half_tile(1, n=24, top=2.3) - complex(0.25, 1.6))
    C = [(0.0, 0.0)] + [(0.56 * math.cos(q), 0.56 * math.sin(q)) for q in math.pi / 6 + math.pi / 3 * np.arange(6)] + \
        [(1.02 * math.cos(q), 1.02 * math.sin(q)) for q in math.pi / 6 * np.arange(12)]
    for n, (dx, dy) in enumerate(C):
        g = 0.5 + 0.5 * math.sin(2.6 * t - 3.0 * math.hypot(dx, dy) + 0.7 * n)
        if n:
            k = 0 if n < 7 else 1 + ((n - 7) // 2 - 0) % 6
            ax.plot([x + C[k][0], x + dx], [y + C[k][1], y + dy], color=RED, lw=1.6, ls=(-6 * t, (1.5, 2)), alpha=(0.35 + 0.45 * g) * a, zorder=3)
        c = GREEN if n == 0 else mix(BG, GREY, 0.45 + 0.35 * g)
        ax.add_patch(mp.Polygon(np.column_stack([x + dx + T.real, y + dy + T.imag]), closed=True, fc=c, ec=GREEN if n == 0 else GREY, lw=1.6, alpha=a, zorder=4))


def w_eight(ax, x, y, a, t, clip):
    """E8's 240 shortest vectors in its Coxeter plane, and nothing drawn outside it but a ring."""
    c, s = math.cos(0.45 * t), math.sin(0.45 * t)
    P = euler.D()['rose'] @ np.array([[c, s], [-s, c]])
    ax.scatter(x + 0.82 * P[:, 0], y + 0.82 * P[:, 1], s=9, color=GOLD, alpha=a, linewidths=0, zorder=4)
    g = (0.45 * t) % 1.0
    u = np.linspace(0, 2 * math.pi, 80)
    r = lerp(0.86, WR, g)
    ax.plot(x + r * np.cos(u), y + r * np.sin(u), color=WHITE, lw=2, ls=(0, (2, 3)), alpha=0.8 * a * math.sin(math.pi * g), zorder=3)


def w_swirl(ax, x, y, a, t, clip):
    """A swirl drawn in and round."""
    v = np.linspace(0, 1, 60)
    for j in range(5):
        g = (0.30 * t + j / 5) % 1.0
        r = 1.30 * (1 - g) * np.exp(-1.1 * v) + 0.04
        th = 2 * math.pi * j / 5 * 1.7 + 4.2 * v + 2.4 / (0.35 + 1 - g) + 0.8 * t
        ax.plot(x + r * np.cos(th), y + r * np.sin(th), color=mix(BLUE, PINK, g), lw=3.0, alpha=a * math.sin(math.pi * min(1.0, 1.15 * g)) ** 0.7 if g < 0.87 else 0.0,
                solid_capstyle='round', zorder=4)
    glowdot(ax, x, y, RED, a, ms=8 + 4 * math.sin(5 * t), r=3, zorder=5)


OPEN = ((w_note, 'every note?', 'Is every'), (w_gap, 'the gap?', 'Does the gap'), (w_points, 'every point?', 'Can gravity'), (w_eight, 'beyond eight?', 'What is the'),
        (w_swirl, 'fluids: claimed', 'And will'))


def windows(ax, t, B):
    if t < B.s(6) or t > B.s(7) + 0.9:
        return
    a = 1 - at(t, B.s(7) - 0.1, 0.7)
    ts = [cue(B, 6, f) for *_, f in OPEN]
    beam_y = 7.25 - 1.05
    for i, (f, name, _) in enumerate(OPEN):
        rim = at(t, B.s(6) + 0.5 + 0.28 * i, 0.7) * a        # five empty windows hang from the beam; each lights when it is asked about
        q = at(t, ts[i] - 0.1, 0.5) * a
        foc = q * (1 - (at(t, ts[i + 1] - 0.1, 0.5) if i < 4 else 0.0))
        if rim <= 0:
            continue
        x = WX[i]
        X, Y = partial([x, x], [beam_y if i != 2 else 5.15, WY + WR], rim)
        ax.plot(X, Y, color=RED, lw=2.2, ls=(0, (4, 3)), alpha=0.7 * rim, zorder=2)
        clip = mp.Circle((x, WY), WR, fc='#10131c', ec='none', alpha=rim, zorder=1.5)
        ax.add_patch(clip)
        ax.add_patch(mp.Circle((x, WY), WR, fill=False, ec=RED, lw=2.4 + 2.2 * foc, ls=(-9 * t, (5, 3)), alpha=rim * (0.55 + 0.45 * foc), zorder=6))
        if q > 0:
            f(ax, x, WY, q * (0.5 + 0.5 * foc), t, clip)
            ax.text(x, WY - WR - 0.42, name, color=WHITE, fontsize=26, ha='center', va='center', alpha=q * (0.6 + 0.4 * foc))
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)


# ------------------------------------------------------------------------------------------------- the answer so far, and on

BACK = {1: ('p3_kerr', 3, 7.0, 9.4, 22), 2: ('p3_billiard', 1, 2.2, 6.4, 34), 3: ('p3_ricci', 3, 5.0, 9.6, 36)}      # what went by: a few seconds of three sections
PASS = {1: 'black holes', 2: 'universes', 3: 'empty space'}


def six_again(fig, ax, t, B):
    """Beats 7 to 9: the six pictures open out of the beam again and run through the dial once more, a zoom, then a turn. Then they are outlines; three of the
    things that went by run past in them; and the last one, the sky, grows into the ball of p4_join, which p4_turn opens on."""
    if t < B.s(7):
        return
    c_one, c_beh, c_zoom, c_past, c_turn = (cue(B, 7, f) for f in ('and one of them', 'And behind', 'a zoom', 'and past', 'a turn'))
    c_out, c_two, c_in, ts = cue(B, 8, 'only the outline'), cue(B, 8, 'The next two'), cue(B, 8, 'and go inside'), cue(B, 9, 'that turning')
    gather = 1 - at(t, B.s(7) + 0.1, 1.5)
    outline = at(t, c_out - 0.1, 0.6)
    leave = at(t, c_in - 0.1, 0.8)
    lam, ph = lam_at(t, B), sky_phase(t, B)
    near = math.exp(-((lam - EDGE) / 0.25) ** 2) * (1 - outline)
    for i, (name, f) in enumerate(PANELS):
        out = leave if i != 5 else at(t, c_in + 0.15, 0.8)
        a = (1 - gather) ** 0.6 * (1 - out)
        if a <= 0.01:
            continue
        seen = 1 - 0.80 * outline * (1 - at(t, c_two - 0.1, 0.6) * (i == 5))
        run = at(t, cue(B, 8, PASS[i]) - 0.15, 0.35) if i in PASS else 0.0
        r = rect(i, gather)
        if seen * (1 - run) > 0.01:
            px = cam(fig, 0, 0, 2.95, rect=r, zorder=1)
            q = a * seen * (1 - run)
            f(px, lam, q, t, ph) if f is p_sky else f(px, lam, q, t)
        if gather < 0.3:
            ax.text(16 * (r[0] + r[2] / 2), 9 * r[1] - 0.08, name, color=WHITE, fontsize=22, ha='center', va='top', alpha=a * (1 - 3 * gather) * (1 - 0.6 * outline) * (1 - ease(2 * run)))
            if run > 0.5:
                ax.text(16 * (r[0] + r[2] / 2), 9 * r[1] - 0.08, PASS[i], color=WHITE, fontsize=22, ha='center', va='top', alpha=a * ease(2 * run - 1))
        cx, cy = 16 * (r[0] + r[2] / 2), 9 * (r[1] + r[3] / 2)
        if run > 0:
            clips.tile(ax, clips.clip(*BACK[i]), t, cx, cy, 4.25, a * run)
        fr = max(0.9 * near, 0.85 * outline) * a
        if fr > 0.02:
            ax.add_patch(mp.FancyBboxPatch((16 * r[0], 9 * r[1]), 16 * r[2], 9 * r[3], boxstyle='round,pad=0,rounding_size=0.15', fill=False, ec=YELLOW, lw=2.4, alpha=fr, zorder=4))
    # one of them for every prime: the dials again, in a row under the pictures
    row = at(t, c_one - 0.2, 0.7) * (1 - at(t, c_beh - 0.35, 0.5))
    if row > 0:
        u = np.linspace(0, 2 * math.pi, 80)
        for i, (p, ap) in enumerate(curve_dials()[:9]):
            q = row * at(t, c_one - 0.2 + 0.09 * i, 0.4)
            x, y, R = 1.75 + 1.5 * i, 1.28, 0.50
            ax.plot(x + R * np.cos(u), y + R * np.sin(u), color=YELLOW, lw=2.2, alpha=q)
            ang = math.acos(ap / (2 * math.sqrt(p))) + 0.0
            for sg, c in ((1, GOLD), (-1, BLUE)):
                glowdot(ax, x + R * math.cos(ang), y + sg * R * math.sin(ang), c, q, ms=9, r=2)
            ax.text(x, y, str(p), color=WHITE, fontsize=22, ha='center', va='center', alpha=q)
        ax.text(15.1, 1.28, r'$\cdots$', color=WHITE, fontsize=28, ha='center', va='center', alpha=row)
    # and the one dial: outside the edge a zoom, inside it a turn
    d = at(t, c_beh - 0.1, 0.7) * (1 - at(t, c_out - 0.4, 0.5))
    if d > 0:
        ax.plot([DX(0), DX(8.4)], [RAIL] * 2, color=GREY, lw=3.4, alpha=d, solid_capstyle='round', zorder=3)
        ax.plot([DX(0), DX(EDGE)], [RAIL] * 2, color=YELLOW, lw=5.5, alpha=0.85 * d, solid_capstyle='round', zorder=3)
        ax.plot([DX(EDGE)] * 2, [RAIL - 0.27, RAIL + 0.27], color=YELLOW, lw=3.4, alpha=d, zorder=3)
        ax.text(DX(6.6), RAIL + 0.68, 'a zoom', color=GOLD, fontsize=28, ha='center', va='center', alpha=d * at(t, c_zoom - 0.1, 0.4), zorder=8)
        ax.text(DX(1.9), RAIL + 0.68, 'a turn', color=YELLOW, fontsize=28, ha='center', va='center', alpha=d * at(t, c_turn - 0.1, 0.4), zorder=8)
        glowdot(ax, DX(lam), RAIL, WHITE, d, ms=17 + 8 * near, r=4, zorder=7)
    # the sky of the last picture closes into a ball, and comes up close
    end = B.e(9) + TAIL - 0.6
    s_ = at(t, c_in, 0.9)
    if s_ > 0:
        r = rect(5)
        w = at(t, ts - 0.25, 1.7)
        slow = 1 - min(1.0, (t - c_in) / (end - c_in))
        J.sky(ax, turn=-3.4 * slow * slow, a=s_, cx=lerp(16 * (r[0] + r[2] / 2), J.CX, w), cy=lerp(9 * (r[1] + r[3] / 2), J.CY, w), R=lerp(1.18, 3.3, w), zorder=8 if t < end else 2)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    last_picture(ax, t)
    six_pictures(fig, ax, t, B)
    txt(ax, 8, 1.35, 'one proof, or many?', at(t, 1.7, 0.7) * (1 - at(t, B.e(1) - 0.7, 0.6)), size=32, color=YELLOW, ha='center')
    beam(ax, t, B)
    windows(ax, t, B)
    six_again(fig, ax, t, B)
