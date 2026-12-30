"""Heat is time running in a circle. Hovering outside a hole is the rocket's hyperbola; a quarter turn of time closes all the hyperbolas into a disc whose centre
is the horizon, and the disc is smooth for one length of the circle only. That length is one over the temperature, and Hawking's calculation shows why: the
wrong-way part of a note that left the horizon is the note carried half-way round the circle. Then the circles by themselves: one over each point of a sphere,
linked, are a closed universe; let it run by the Ricci flow, lay its moments side by side, and they are the empty world of a hole at rest, in which each of
those circles is the circle of imaginary time and closes like the disc.

The viewer should come away knowing why a hole must have a temperature (a cone against a smooth disc; a wave that fades instead of swinging), and that the
same circle is the fibre of a closed universe under the Ricci flow.

Claims (T = theorem of the tree, C = classical, N = computed here; paths under Vendor/Whole/):
- hovering at a fixed distance outside is a steady push, a hyperbola x^2 - t^2 = d^2, with the push 1/d -> T Dec24/GravityLaw/Bogoliubov/Rindler.lean:81 rindler_observer; that the
  neighbourhood of a horizon is this picture: the clock's rate leaves nought like the distance -> T Dec25/HoleComplexTime/Temperature.lean lapse_rate, radial_rate,
  temperature_from_metric (any spins, one rate for all latitudes). The picture is that neighbourhood, one direction of space and time, not the whole hole. The flames get longer as d falls,
  by 0.35 + 1.05/d: not to scale. The horizon of the hole is the light ray up and to the right, not the corner alone, which is where all the hyperbolas would meet
- far-off time is the same shift of the rapidity on every hyperbola -> T Rindler.lean rindlerMap, HoleComplexTime/ComplexTime.lean clock
- a quarter turn of time makes circles of them, all closing after the same far-off time 2 pi/kappa -> T ComplexTime.lean:61 heat_shift_iff, :72 clock_shift_iff
- the curves drawn between are x = d C(u), t = d S(u), C'' = -k C with k from -1 to 1 -> the drawing's choice; the two ends are exact
- the disc closes without a cone for one period only, 4 pi/F'(r) -> T Dec24/GravityLaw/AdsHole/Surface.lean:312 isTemperature_iff (circumference over distance tends to 2 pi),
  :276 tendsto_cone; the metric is regular across the horizon -> T :142 ingoing_mul_inv, Bogoliubov/Kruskal.lean lapse_kruskal, kruskal_rate. Cone and ruffled disc have
  the drawn share of a full turn (0.60 and 1.35 at the extremes) -> N. That fields must be smooth there is what physics puts in (ComplexTime.lean, "What is not here"): the voice gives the
  reason, a horizon is a smooth place
- Hawking's calculation -> T Dec24/GravityLaw/Bogoliubov.lean:111 hawking_radiation, :39 hawking_kerr, :49 hawking_metric (the rate and the turning read off the metric), :58
  hawking_schwarzschild; Stephen Hawking, 1974 -> C. Its steps, as drawn:
  . a clean note e^(-i w u) of the far-off clock is the power (-U)^(i w/kappa) of the coordinate U = -e^(-kappa u) that is regular at the horizon -> T Bogoliubov/Gamma.lean:113
    outMode_kruskal; equal beats crowd up to the horizon in a geometric series -> N. The wave drawn slides from the one scale to the other
  . heard in U it is a mixture of both senses, and the part at -k is e^(-pi w/kappa) times the part at k -> T Gamma.lean:160 modeFT_ratio; checked here by quadrature. That factor is the
    note after half the circle, e^(-w beta/2) with beta = 2 pi/kappa -> T modeFT_ratio_norm (the continued clock, `hawking_continuation`); "the same note carried half-way round" is
    this. The hands: five pitches of the mixture, each lower hand measured against the one above it, the ratio exact (that high pitches are weaker overall is left out); the
    band on the circle has the size e^(-w s) after the imaginary time s; w/kappa goes from 0.22 to 0.62 at "the higher the note" -> N
  . the difference of the two weights is kept, so the wrong-way weight is 1/(e^(2 pi w/kappa) - 1), Planck's number -> T Packets.lean:236 kg_conserved, Planck.lean:149 hawking_limit; it is
    the mean number of particles in the state that is empty for the one who falls -> T Fock.lean:193 mean_number, :223 hawking_number. That state is an input ("if the one who falls in
    meets empty space"). The curve is the mean energy in one note, that number times the pitch, w/(e^(beta w) - 1): it starts at 1/beta, the temperature itself, which is the white dot ("warmth"), and falls lower for a longer circle -> N. It is what leaves the
    horizon; what the hole's own pull lets through to a far observer is another factor, not drawn
  . short circle hot, long circle cold: the temperature is kappa/2 pi = 1/beta (units in which Planck's, Boltzmann's constants and the speed of light are one)
  . scope, said on screen and by the voice: a free field, a fixed background, at the horizon of a hole of the Kerr family; not a quantum theory of the hole. That the counted packets solve the wave equation of
    the hole is proved in the limit at the horizon only (notes/Bogoliubov.verify.md)
- with spin: the turning repeats in real time, the heat in imaginary time -> T ComplexTime.lean:52 spin_shift_iff, :61 heat_shift_iff; light on its way out near the horizon goes along
  e^((kappa + i W)s) and returns after exactly one complex period and its multiples -> T :123 ray_shift_iff; so neither
  repeat alone brings it back: after one turn in real time it is e^(2 pi kappa/W) times as far from the edge -> T :141 ray_turn, 2.45 for the first spin drawn, 0.99 -> N; for Kerr it is 4 pi r (sin f + i cos f), sin f = spin over mass, r the outer
  horizon -> T :170 kerr_complex_period, imaginary without spin -> T period_no_spin, real at full spin -> T period_full_spin; there the surface gravity is nought: cold. The spirals have
  the hole's own pitch at every spin (kappa : W = cos f : sin f, T kerr_ratio), distances from the edge on a stretched scale -> N. Its mass is kept, so the arrow gets shorter: r goes from 2M to M
- the Hopf fibration of the three-sphere, any two circles linked (Heinz Hopf, 1931) -> C; drawn by the usual shadow of the three-sphere in space -> N. (The tree has the discrete one on the roots of
  E8, Nov16/HopfE8; not used here)
- the flow: two equal sides and one, e^(2c) = root V/(4mt), twice, and 2m/root V, V = 1 + 8 m^2 t -> T Dec26/DiracTwistor/TaubNUT.lean:57 nutFlow_flow (it is a Ricci flow), :43
  nut_side0, :50 nut_side2; checked numerically. The two sides are the bars: root V/(4mt), the sphere's half-width, from as large as you like to nothing, and side 2m/root V
  (half-width 4m/root V, from 4m, since once round a circle is 4 pi), from 2m to nothing. The ratio of the sides, 1 + R/2m, tends to one: round as it goes (the circle is then twice as wide as the
  sphere under it) -> N. Drawn are these numbers, the squares of the flow's own lengths, as they stand in the four-dimensional space (said on screen); the circles are drawn smaller by one
  factor, and standing on the sphere they are not linked as they really are (said). Its time t is the Ricci flow's own time run at the speed e^(2 sum c) -> T
  Dec25/HalphenFlow/ClosedUniverse.lean:75 still_speed_iff; seconds on the screen are neither
- the circles curve only through their twist: for a^2(dth^2 + sin^2 dph^2) + b^2(dpsi + k cos th dph)^2 the Ricci curvature along the circle is k^2 b^2/(2 a^4), nought for k = 0 -> C, computed here
  from the metric; in the flow their rate is minus the square of their own side -> T `rate` (TaubNUT.lean, r3)
- the twist as drawn: a mark carried level round a loop comes back shifted by half the solid angle inside it; the loop stays 60 degrees from its middle, so by a quarter of a circle -> C, N. The marks' zero
  is the drawing's choice, the shift is not
- the moments side by side are one space with V(dR^2 + R^2 dO^2) + 4m^2/V (dpsi + cos th dphi)^2, R = 1/(4mt) -> T :130 quad_taubNUT; empty -> T :95 taubNUT_vacuum; "a hole at rest with as
  much twist as mass, in imaginary time" -> the file's reading of the self-dual Taub-NUT space, C
- each circle is the circle of imaginary time; far out its length is 8 pi m, the one of a hole of mass m without spin (T period_no_spin); going in it closes with circumference
  over distance tending to 2 pi -> C for the space, N here (0.9967 of it at R = 0.01 m); the tree's chart leaves the centre out. The surface drawn is one direction out of the hole, with its true lengths:
  profile 4m/root V against the distance -> N
- "well known": Hawking 1977; "and so is its tie to the flow": arXiv 0906.4558 -> C; "which the project proves" -> T nutFlow_flow with quad_taubNUT
- once round, a half-step comes back with its sign turned -> T Nov08/FlipTemperature.lean:38 flip_pow; one flip a period, so the rate of flips is the temperature -> T :46 flipRate_eq_temp
New in Part IV.
27 December: beat 7 says what the circle is for before it builds the three-sphere; "the flow that rounds space off" is the Ricci flow of Part III, called back by what it does.
"""
from engine import cue as word_at
from kit import *
import p4_join as J
from sec.p4_turn import at, lab, trail

TITLE = 'Heat is time in a circle'
BEATS = [
    ("Why should a circle of time be warm? Hover just outside a black hole. To stay put you must keep pushing, so you're that rocket, on a hyperbola. Closer in, "
     "you push harder.", 0.4),
    ("They all share one corner, on the horizon. Far-off time slides you along, and never brings you back. Now give it the quarter turn. The hyperbolas close into "
     "circles, and the horizon is the centre of a disc.", 0.4),
    ("How long is once round? Too short, and the disc puckers into a cone, with a spike at the horizon. Too long, and it ruffles. But a horizon is a smooth place: fall "
     "through, and nothing marks the spot. Only one length keeps the disc smooth.", 0.5),
    ("That length sets the temperature Stephen Hawking found in nineteen seventy-four. Take one clean note, heard far away, and trace it back to the horizon. "
     "There it's squeezed, beat upon beat, without end.", 0.5),
    ("So someone falling in hears a mixture, and part of it turns the wrong way. How big is that part? It's the same note, carried half-way round the circle. In "
     "imaginary time a wave doesn't swing, it fades: the higher the note, the more.", 0.5),
    ("If the one who falls in meets empty space, the wrong-way part comes out as particles. Count them, note by note, and the numbers are those of a warm body's glow. A short circle is "
     "hot, a long one cold. The project proves it, for a free field at the horizon of a spinning hole, with the circle's length read off the metric.", 0.4),
    ("Spin adds a second repeat: the turning, in real time. Light on its way out does both at once. Neither repeat alone brings it back, but a single period does, in complex time. "
     "Without spin it points straight up: heat. Spin swings it over, and at full spin it lies flat: the hole is cold.", 0.4),
    ("Such a circle can also build a world. Stand one over every point of a sphere, tied so that any two are linked. Together they fill a closed universe, the three-sphere.", 0.9),
    ("Start with short circles over a sphere as large as you like, and let it run by the flow that rounds space off. The sphere shrinks fast. The circles curve only through their twist, so they shrink "
     "far more slowly, until near the end the two keep step, and it's round as it goes.", 0.5),
    ("Lay the moments side by side, and they make one empty world of four dimensions: a hole at rest, with as much twist as mass, in imaginary time. The flow begins far away, and "
     "ends at the centre.", 0.4),
    ("And each circle is a circle of imaginary time. Far out, the mass sets its length. Toward the centre it closes, smooth as our disc. The space is well known, and so "
     "is its tie to the flow, which the project proves.", 0.4),
    ("Once round the circle, and some things come back with their sign flipped. So a temperature is also a count of flips.", 1.2),
]
HOT = RED


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


# ============================================================================================= beats 0 and 1: hovering, and the quarter turn of time

def bent(k, u):
    """C and S with C'' = -k C: the hyperbola at k = -1, straight at 0, the circle at 1."""
    if k > 1e-5:
        r = math.sqrt(k)
        return np.cos(r * u), np.sin(r * u) / r
    if k < -1e-5:
        r = math.sqrt(-k)
        return np.cosh(r * u), np.sinh(r * u) / r
    return np.ones_like(u), u * 1.0


RHO = (0.9, 1.8, 2.7, 3.6)
DISC = 3.6


def hover(fig, t, B):
    if t > B.s(2) + 0.4:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    c0, c1 = lambda f: cue(B, 0, f), lambda f: cue(B, 1, f)
    if t < B.s(0) + 0.05:
        J.dial(ax)
        return
    warm = at(t, c0('warm') - 0.15, 0.3) * (1 - at(t, c0('Hover') - 0.1, 0.8))
    opened = at(t, c0('Hover') - 0.1, 1.7)
    qt = at(t, c1('the quarter turn') - 0.1, c1('The hyperbolas close') - c1('the quarter turn') + 1.7)
    k = lerp(lerp(1.0, -1.0, opened), 1.0, qt)
    ox, oy = lerp(lerp(8.0, 4.3, opened), 8.0, qt), lerp(4.4, 4.4, opened)
    hands = 1 - at(t, c0('a circle of time') - 0.3, 0.7)
    if hands > 0:
        th = math.radians(62)
        for sg, col in ((1, GOLD), (-1, BLUE)):
            ax.plot([ox, ox + 2.7 * math.cos(th)], [oy, oy + sg * 2.7 * math.sin(th)], color=col, lw=3.2, alpha=hands, solid_capstyle='round', zorder=4)
            glowdot(ax, ox + 2.7 * math.cos(th), oy + sg * 2.7 * math.sin(th), col, hands, ms=12, zorder=5)
        ax.plot([ox - 3.2, ox + 3.2], [oy, oy], color=DIM, lw=1.6, alpha=hands, zorder=2)
        ax.plot([ox], [oy], 'o', ms=6, color=WHITE, alpha=hands, mec='none', zorder=5)
    wedge = opened * (1 - at(t, c1('the quarter turn') + 0.1, 1.0))
    corner = at(t, c1('share one corner') - 0.1, 0.4)
    if wedge > 0:                                                      # the two light rays through the corner, and what lies beyond them
        ax.add_patch(mp.Polygon([(ox, oy), (ox + 6, oy + 6), (ox - 6, oy + 6)], closed=True, fc='#1a1024', ec='none', alpha=0.85 * wedge, zorder=0.5))
        for sg in (1, -1):
            glow(ax, [ox - sg * 6, ox + 6 * sg], [oy - 6, oy + 6], GREEN, wedge * (0.55 + 0.45 * corner), lw=2.4, r=1 + int(corner > 0.5), zorder=2)
        lab(ax, ox, oy + 2.9, 'inside the hole', wedge * at(t, c0('a black hole') - 0.1, 0.5), PURPLE, 26)
        ax_ = wedge * (1 - at(t, B.s(1) + 0.1, 0.7))
        arrow(ax, 15.1, 1.3, 15.1, 3.5, ax_ * 0.8, GREY, lw=2.0, head=16)
        lab(ax, 15.1, 3.85, 'time', ax_, GREY, 24)
        arrow(ax, 12.4, 1.3, 14.6, 1.3, ax_ * 0.8, GREY, lw=2.0, head=16)
        lab(ax, 13.4, 0.95, 'away from the hole', ax_, GREY, 22)
    glowdot(ax, ox, oy, WHITE, max(0.7 * wedge * at(t, c0('Closer') - 1.0, 0.6), corner), ms=lerp(8, 13, corner * (1 - at(t, c1('Far-off'), 0.8))), zorder=8)
    ho = at(t, c1('on the horizon') - 0.1, 0.4) * (1 - at(t, c1('the quarter turn') - 0.2, 0.5))
    glow(ax, [ox, ox + 6], [oy, oy + 6], GREEN, ho * wedge, lw=5.0, r=2, zorder=2.5)
    lab(ax, ox + 1.95, oy + 2.42, 'the horizon', ho, GREEN, 26, rotation=45, rotation_mode='anchor')
    ce = at(t, c1('and the horizon') - 0.1, 0.5) * (1 - at(t, B.s(2) - 0.1, 0.4))
    lab(ax, 2.3, 7.2, 'the horizon', ce, WHITE, 26)
    arrow(ax, 3.1, 6.95, ox - 0.13, oy + 0.09, ce, WHITE, lw=2.4, head=18, zorder=9)
    # the curves
    more = at(t, c0('Closer in') - 0.1, 1.0)
    um = math.pi / math.sqrt(k) if k > 0.03 else 3.4
    u = np.linspace(-min(um, 6.0), min(um, 6.0), 401)
    C, S = bent(k, u)
    col = mix(mix(mix(YELLOW, HOT, warm), GOLD, opened), HOT, qt)
    for j, d in enumerate(RHO):
        a = 1.0 if j == 2 else more
        if a <= 0:
            continue
        x, y = ox + d * C, oy + d * S
        ok = (np.abs(y - oy) < 9) & (np.abs(x) < 25)
        glow(ax, np.where(ok, x, np.nan), np.where(ok, y, np.nan), col, a, lw=2.6 if j == 2 and opened == 0 else 3.0, zorder=3)
    if warm > 0:
        q = np.linspace(0, 2 * math.pi, 241)
        for i in range(1, 5):
            r = 2.7 + 0.09 * i * (1 + 0.3 * math.sin(9 * t + i))
            ax.plot(8 + r * np.cos(q), 4.4 + r * np.sin(q), color=HOT, lw=9 - i, alpha=warm * 0.28 / i, zorder=2.6)
    # the ones who hover, all at the same far-off time
    run = -1.05 + 0.24 * (t - c0('just outside'))
    ts = c1('Far-off time')
    uu = lerp(run if t < B.s(1) else min(run, 0.9), -0.9, at(t, B.s(1) - 0.2, 1.0))
    if t > ts:
        uu = -0.9 + 2.0 * at(t, ts, c1('Now give') - ts + 0.2) + 1.15 * max(0.0, t - c1('The hyperbolas close') + 0.5)
    if qt > 0 and k < 0.2:
        uu = min(uu, 1.1)
    pa = at(t, c0('just outside') - 0.1, 0.6)
    flame = 1 - at(t, ts - 0.1, 0.6)
    pts = []
    for j, d in enumerate(RHO):
        a = pa * (1.0 if j == 2 else more)
        cu, su = bent(k, np.array([uu]))
        x, y = ox + d * float(cu[0]), oy + d * float(su[0])
        pts.append((x, y))
        if a <= 0:
            continue
        L = (0.35 + 1.05 / d) * (0.85 + 0.15 * math.sin(23 * t + j)) * flame
        for w_, c2, f in ((9, RED, 1.0), (5, YELLOW, 0.6)):
            if L > 0.05 and abs(y - 4.5) < 4.4:
                ax.plot([x - 0.18, x - 0.18 - L * f], [y, y], color=c2, lw=w_, alpha=0.85 * a * flame, solid_capstyle='round', zorder=5)
        glowdot(ax, x, y, WHITE, a, ms=12, r=2, zorder=7)
    fa = at(t, ts - 0.1, 0.5) * (1 - at(t, B.s(2) - 0.3, 0.5))
    if fa > 0:
        far = pts[-1]
        ax.plot([ox, far[0]], [oy, far[1]], color=TEAL, lw=2.8, alpha=0.9 * fa, zorder=6)
        lx, ly = far[0] + 1.35, far[1] - 0.1
        lab(ax, lerp(lx, 13.6, at(t, c1('the quarter turn') - 0.3, 1.2)), lerp(min(max(ly, 1.0), 8.1), 6.9, at(t, c1('the quarter turn') - 0.3, 1.2)), 'far-off time', fa, TEAL, 26)


# ====================================================================================================================== beat 2: cone, disc, ruffle

@lru_cache(maxsize=1)
def ruffle():
    """The wave a with which the curve (long f, lat a cos 2f) on the unit sphere has the length 2 pi s: a table s -> a, for the ruffled discs."""
    f = np.linspace(0, 2 * math.pi, 2001)
    a = np.linspace(0, 1.25, 120)
    s = []
    for x in a:
        la, dl = x * np.cos(2 * f), -2 * x * np.sin(2 * f)
        s.append(np.trapezoid(np.sqrt(np.cos(la) ** 2 + dl ** 2), f) / (2 * math.pi))
    return np.array(s), a


def sheet(s, r, f):
    """The disc whose circles have s times the length they need: points at the distance r in the direction f (a share of once round, in radians)."""
    r, f = np.broadcast_arrays(np.asarray(r, float), np.asarray(f, float))
    if s <= 1:
        h = math.sqrt(1 - s * s)
        return np.stack([s * r * np.cos(f), h * (0.55 * DISC - r), s * r * np.sin(f)], -1)
    S, A = ruffle()
    a = float(np.interp(s, S, A))
    la = a * np.cos(2 * f)
    return np.stack([r * np.cos(la) * np.cos(f), r * np.sin(la), r * np.cos(la) * np.sin(f)], -1)


def share(t, B):
    c = lambda f: cue(B, 2, f)
    s = 1.0 + 0.0 * t
    s -= 0.40 * at(t, c('Too short') - 0.1, 1.9)
    s += 0.75 * at(t, c('Too long') - 0.2, 1.5)
    s -= 0.55 * at(t, c('But a horizon') + 0.5, 1.6)
    s += 0.20 * at(t, c('Only one') - 0.4, 1.8)
    return s


def closing(fig, t, B):
    if t < B.s(2) - 0.15 or t > B.s(3) + 1.6:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    c = lambda f: cue(B, 2, f)
    tip = at(t, B.s(2) + 0.35, 1.6)
    go = at(t, B.s(3) - 0.2, 1.5)                                       # and it shrinks into the corner, to be the ring of the next beats
    s = share(t, B)
    S = Scene3(rot3(0.35 * (t - B.s(2)) * tip * 0.35, lerp(math.pi / 2, 0.62, tip * (1 - go))), lerp(lerp(8.0, 6.3, tip), RX, go), lerp(lerp(4.4, 4.1, tip), RY, go), lerp(lerp(1.0, 1.32 if s <= 1 else max(1.0, 1.32 - 1.4 * (s - 1)), tip), RR / DISC, go))
    a = 1 - at(t, B.s(3) + 0.9, 0.5)
    r, f = np.meshgrid(np.linspace(0.0, DISC, 14), np.linspace(0, 2 * math.pi, 97), indexing='ij')
    P = sheet(s, r, f)
    S.surface(P[..., 0], P[..., 1], P[..., 2], '#8a3d3a', a=1.0, ambient=0.42, spec=0.20)
    S.draw(ax, a * at(t, B.s(2) - 0.1, 0.5) * (1 - go), zorder=2)
    # the circles and the spokes on it
    q = np.linspace(0, 2 * math.pi, 193)
    y0 = lambda p: p
    for d in RHO:
        x = S.project(sheet(s, np.full(193, d), q) + np.array([0, 0.015, 0]))
        ax.plot(x[:, 0], x[:, 1], color=HOT if d == RHO[-1] else '#ff9c90', lw=4.2 if d == RHO[-1] else 1.8, alpha=a * (1.0 if d == RHO[-1] else 0.75 * (1 - go)), zorder=4)
    for j in range(16):
        x = S.project(sheet(s, np.linspace(0, DISC, 12), 2 * math.pi * j / 16) + np.array([0, 0.015, 0]))
        ax.plot(x[:, 0], x[:, 1], color='#ffb8ae', lw=1.1, alpha=0.45 * a * tip * (1 - go), zorder=3.5)
    e = -(1.1 + 1.15 * (t - cue(B, 1, 'The hyperbolas close') + 0.5))                  # the bead of the outermost circle goes on
    x = S.project(sheet(s, DISC, e)[None])[0]
    glowdot(ax, x[0], x[1], WHITE, a * (1 - go), ms=13, zorder=7)
    p = S.project(sheet(s, 0.0, 0.0)[None])[0]
    sp = at(t, c('with a spike') - 0.2, 0.4) * (1 - at(t, c('Too long') - 0.3, 0.4))
    glowdot(ax, p[0], p[1], YELLOW, sp, ms=13, r=4, zorder=8)
    lab(ax, p[0], p[1] + 0.62, 'a spike', sp, YELLOW, 28)
    ok = at(t, c('Only one') + 1.2, 0.5) * (1 - go)
    glowdot(ax, p[0], p[1], GREEN, ok, ms=12, r=4, zorder=8)
    lab(ax, p[0], p[1] + 0.55, 'smooth', ok, GREEN, 28)
    ru = at(t, c('it ruffles') - 0.2, 0.4) * (1 - at(t, c('But a horizon') + 0.3, 0.5))
    lab(ax, p[0], 7.9, 'too much rim', ru, YELLOW, 28)
    # its length against the one that fits
    ga = at(t, c('How long') + 0.3, 0.6) * (1 - at(t, B.s(3) - 0.2, 0.6))
    if ga > 0:
        x0, y1, L = 11.9, 7.35, 2.35
        ax.plot([x0, x0 + L * s], [y1, y1], color=HOT, lw=10, alpha=ga, solid_capstyle='butt', zorder=6)
        ax.plot([x0 + L] * 2, [y1 - 0.38, y1 + 0.38], color=WHITE, lw=2.6, alpha=ga, zorder=7)
        lab(ax, x0, y1 + 0.62, 'once round', ga, HOT, 24, ha='left')
        lab(ax, x0 + L, y1 - 0.72, 'a full turn', ga, WHITE, 24)


# ============================================================================================== beats 3 to 5: Hawking's note, its two senses, the glow

RX, RY, RR = 2.35, 6.55, 1.15                                             # the circle, kept in the corner
GX, GY, GR = 3.55, 4.6, 2.15                                              # and larger, in beats 4 and 5


def the_ring(t, B):
    """Place and size of the circle of imaginary time in beats 3 to 5; its size is its length."""
    up = at(t, cue(B, 4, 'How big') - 0.3, 1.2)
    x, y, r = lerp(RX, GX, up), lerp(RY, GY, up), lerp(RR, GR, up)
    c = lambda f: cue(B, 5, f)
    r = r + (-0.95 * at(t, c('A short') - 0.2, 0.9) + 1.35 * at(t, c('a long one') - 0.2, 1.0) - 0.40 * at(t, c('The project') + 0.2, 1.4))
    return x, y, r


HAND = 0.68
NOTE = 0.22                                                              # w/kappa


def note(fig, t, B):
    if t < B.s(3) + 0.3 or t > B.s(6) + 1.0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=3)
    c3, c4, c5 = (lambda f: cue(B, 3, f)), (lambda f: cue(B, 4, f)), (lambda f: cue(B, 5, f))
    out = 1 - at(t, B.s(6) - 0.4, 0.55)
    x0, y0, r0 = the_ring(t, B)
    q = np.linspace(0, 2 * math.pi, 241)
    glow(ax, x0 + r0 * np.cos(q), y0 + r0 * np.sin(q), HOT, out * at(t, B.s(3) + 0.8, 0.5), lw=4.0, r=2, zorder=3)
    lab(ax, x0 + RR + 0.35, y0, 'the circle of\nimaginary time', at(t, B.s(3) + 1.0, 0.6) * (1 - at(t, c4('How big') - 0.6, 0.5)), HOT, 24, ha='left')
    lab(ax, 8.9, 6.55, 'Stephen Hawking, 1974', at(t, c3('Stephen') - 0.1, 0.6) * (1 - at(t, c4('How big') - 0.8, 0.6)) * (1 - at(t, c4('a mixture') - 0.9, 0.5)), WHITE, 30, ha='left')
    e = 1.4 * t
    glowdot(ax, x0 + r0 * math.cos(e), y0 + r0 * math.sin(e), WHITE, out * at(t, B.s(3) + 1.0, 0.5) * (1 - at(t, c4('How big') - 0.2, 0.5) * (1 - at(t, B.s(5) + 0.2, 0.5))), ms=9, r=2, zorder=6)
    # ------------------------------------------------------------ beat 3: the note, far away and at the horizon
    wa = at(t, c3('nineteen') - 0.1, 0.8) * (1 - at(t, c4('and part of it') - 0.9, 0.7))
    if wa > 0:
        xh, xl, yw = 14.3, 0.9, 2.9
        W = xh - xl
        sq = at(t, c3('and trace it') + 0.2, 3.3)
        run = 0.9 * (t - c3('Take one clean'))
        # beats of the far-off clock: every 1.35 units of the page far away; near the horizon each is a fixed share closer than the last
        n = np.linspace(0, 60, 12000)
        far = xl + 1.35 * n
        near = xh - W * np.exp(-0.30 * n)
        x = lerp(far, near, sq)
        y = yw + 1.0 * np.cos(2 * math.pi * n - 2 * run) * np.clip(n / 0.4, 0, 1)
        m = x <= xh
        show = at(t, c3('nineteen') - 0.1, 2.0)
        m &= x <= lerp(xl, xh + 1, show)
        ax.plot(x[m], y[m], color=GREEN, lw=2.6, alpha=wa, zorder=4, solid_joinstyle='round')
        for j in range(0, 41):
            xx = lerp(xl + 1.35 * j, xh - W * math.exp(-0.30 * j), sq)
            if xx < xh and show >= 1:
                ax.plot([xx, xx], [yw - 1.55, yw - 1.32], color=WHITE, lw=1.8, alpha=0.85 * wa, zorder=4)
        lab(ax, xl, yw - 1.95, 'equal beats of a far-off clock', wa * at(t, c3('heard far away') - 0.1, 0.5) * (1 - 0.0 * sq), WHITE, 22, ha='left')
        ha = wa * at(t, c3('to the horizon') - 0.9, 0.7)
        glow(ax, [xh, xh], [yw - 1.6, yw + 2.0], GOLD, ha, lw=4.0, r=2, zorder=5)
        lab(ax, xh, yw + 2.4, 'the horizon', ha, GOLD, 26)
        lab(ax, 8.0, yw + 1.75, 'one clean note', wa * at(t, c3('one clean') - 0.1, 0.5) * (1 - at(t, c3('There') - 0.2, 0.5)), GREEN, 26)
        lab(ax, 9.4, yw + 1.75, 'squeezed, without end', wa * at(t, c3('squeezed') - 0.1, 0.5), GREEN, 26)
    # ------------------------------------------------------------ beat 4: the mixture; the same note half-way round
    fade_ = 1 - at(t, c5('Count them') - 0.5, 0.5)
    ma = at(t, c4('a mixture') - 0.35, 0.7) * fade_ * out
    hi = at(t, c4('the higher') - 0.1, 1.5) * (1 - at(t, B.s(5) - 0.4, 0.9))
    nu = lerp(NOTE, 0.62, hi)
    ratio = math.exp(-math.pi * nu)
    wr = at(t, c4('and part of it') - 0.1, 0.8)
    X = [7.95 + 1.56 * j for j in range(5)]
    if ma > 0:
        for j, x in enumerate(X):
            k = j + 1
            on = ma * stagger(at(t, c4('a mixture') - 0.35, 1.2), j, 5, 0.6)
            e = 0.9 + 0.55 * k * (t - B.s(4))
            for row, (sg, amp, col, vis) in enumerate(((1, 1.0, WHITE, 1.0), (-1, ratio, HOT, wr))):
                yy, R = (6.05 if row == 0 else 2.95), HAND * amp
                out_ = stagger(min(1.0, max(0.0, (t - c5('comes out') + 0.3) / 2.6)), 4 - j, 5, 0.45) if row == 1 else 0.0        # the wrong-way ones leave, as particles
                v = on * vis
                ax.add_patch(mp.Circle((x, yy), HAND, fc='#10141d', ec=DIM, lw=1.4, alpha=v, zorder=3))
                cx, cy = lerp(x, 16.6, out_ ** 1.5), yy + 0.9 * math.sin(2.2 * out_ + j) * out_
                w0, w1 = sorted((math.degrees(-sg * (e - 1.25)), math.degrees(-sg * e)))
                ax.add_patch(mp.Wedge((cx, cy), R, w0, w1, fc=col, ec='none', alpha=0.32 * v, zorder=4))
                ax.plot([cx, cx + R * math.cos(-sg * e)], [cy, cy + R * math.sin(-sg * e)], color=col, lw=5, alpha=v, zorder=5, solid_capstyle='round')
        lab(ax, 11.07, 7.3, 'turning the right way', ma * at(t, c4('a mixture'), 0.6), WHITE, 26)
        lab(ax, 11.07, 1.7, 'turning the wrong way', ma * wr * (1 - at(t, B.s(5) + 0.5, 0.6)), HOT, 26)
    # the note carried half-way round
    ha = at(t, c4('How big') + 0.3, 0.6) * (1 - at(t, B.s(5) - 0.2, 0.7)) * out
    if ha > 0:
        go = at(t, c4('carried half-way') - 0.5, 1.8)
        ph = math.pi / 2 + np.linspace(0, math.pi, 61)                            # from the top, down the left side, to the bottom
        w = HAND * np.exp(-2 * math.pi * nu * np.linspace(0, 0.5, 61))              # its size after that share of the circle; at one half it is `ratio` of the start
        nmax = max(2, int(61 * go))
        ri, ro = r0 - w / 2, r0 + w / 2
        P = np.concatenate([np.column_stack([x0 + ro * np.cos(ph), y0 + ro * np.sin(ph)])[:nmax], np.column_stack([x0 + ri * np.cos(ph), y0 + ri * np.sin(ph)])[:nmax][::-1]])
        ax.add_patch(mp.Polygon(P, closed=True, fc='#ffd9d2', ec='none', alpha=0.85 * ha, zorder=4))
        ax.plot([x0, x0], [y0 + r0 - HAND / 2, y0 + r0 + HAND / 2], color=WHITE, lw=6, alpha=ha, zorder=7, solid_capstyle='round')
        i = nmax - 1
        glowdot(ax, x0 + r0 * math.cos(ph[i]), y0 + r0 * math.sin(ph[i]), WHITE, ha, ms=11, r=2, zorder=8)
        end = at(go, 0.97, 0.03)
        ax.plot([x0, x0], [y0 - r0 - w[-1] / 2, y0 - r0 + w[-1] / 2], color=HOT, lw=6, alpha=ha * end, zorder=7, solid_capstyle='round')
        for yy, y1, col, v in ((y0 + r0, 6.05, WHITE, ha), (y0 - r0, 2.95, HOT, ha * end)):                 # its sizes are the sizes of the two rows
            ax.plot([x0 + 0.35, X[0] - 0.75], [yy, y1], color=col, lw=1.8, ls=(0, (4, 4)), alpha=0.75 * v, zorder=3)
        lab(ax, x0, y0, 'half-way\nround', ha * go, HOT, 26)
    # ------------------------------------------------------------ beat 5: the glow
    ga = at(t, c5('Count them') - 0.05, 0.6) * out
    if ga > 0:
        gx, gy, gw, gh = 7.6, 1.75, 7.3, 5.9
        beta = r0 / GR                                                        # the length of the circle; the pitches on the axis run to 6 over its usual length
        draw_ = at(t, c5('note by note') - 0.3, 1.8)
        arrow(ax, gx, gy, gx + gw + 0.3, gy, ga, GREY, lw=2.0, head=16)
        arrow(ax, gx, gy, gx, gy + gh, ga, GREY, lw=2.0, head=16)
        lab(ax, gx + gw / 2, gy - 0.5, 'pitch', ga, GREY, 24)
        lab(ax, gx + 0.3, gy + gh - 0.05, 'energy in one note', ga, GREY, 24, ha='left')
        w = np.linspace(0.01, 6.0, 300)
        yy = gy + 2.55 * w / np.expm1(beta * w)
        m = w <= 6.0 * draw_
        hot = 1 - ease((beta - 0.6) / 0.7)
        col = mix('#ff6f52', '#ffd27a', hot)
        xx = gx + gw * w / 6.0
        if m.sum() > 1:
            for z in range(1, 25):
                ax.fill_between(xx[m], gy, gy + (yy[m] - gy) * z / 24, color=col, alpha=0.022 * ga, lw=0, zorder=2)
            glow(ax, xx[m], yy[m], col, ga, lw=4.0, zorder=4)
        ta = ga * at(t, c5('A short') - 0.2, 0.5)
        glowdot(ax, gx, yy[0], WHITE, ta, ms=12, zorder=8)
        lab(ax, gx + 0.35, yy[0] + 0.32, 'warmth', ta, WHITE, 24, ha='left')
        cold, short = at(t, c5('a long one') - 0.1, 0.4) * (1 - at(t, c5('The project') - 0.1, 0.5)), at(t, c5('A short') - 0.1, 0.4) * (1 - at(t, c5('a long one') - 0.3, 0.3))
        lab(ax, x0, y0, 'hot', short * ga, '#ffd27a', 34)
        lab(ax, x0, y0, 'cold', cold * ga, BLUE, 34)
        pr = at(t, c5('The project') + 0.1, 0.7) * ga
        lab(ax, 12.0, 6.35, "proved, at the horizon:\nwarmth is one over\nthe circle's length", pr, GREEN, 26)
        lab(ax, 12.0, 4.75, 'a free field,\non a fixed background', at(t, c5('for a free field') - 0.1, 0.5) * ga, GREY, 24)


# ======================================================================================================================= beat 6: spin, one complex period

FAST = 0.99                                                               # the first spin: one turn takes the light 2.45 times as far from the edge
TR, T0_ = 1.4, 0.5                                                        # where the marked flash starts


def spin_at(t, B):
    c = lambda f: cue(B, 6, f)
    s = FAST * at(t, B.s(6) + 0.3, 1.8) - FAST * at(t, c('Without spin') - 0.4, 1.0)
    s += 1.0 * ease((t - c('Spin swings') - 0.1) / max(0.5, c('it lies flat') - c('Spin swings') + 0.5))
    return s


def turning(fig, t, B):
    if t < B.s(6) - 0.2 or t > B.s(7) + 1.0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=4)
    c = lambda f: cue(B, 6, f)
    a = at(t, B.s(6) + 0.1, 0.7) * (1 - at(t, B.s(7) - 0.45, 0.55))
    s = min(spin_at(t, B), 1.0)
    f = math.asin(s)                                                         # sin f = spin / mass
    hx, hy, r0 = 4.3, 4.55, 0.95
    # light on its way out: at each moment of the hole's own time it goes along e^((kappa + i W) s), kappa : W = cos f : sin f
    ss = np.linspace(0, 26, 420)
    for j in range(12):
        lr = np.log(1.0) + math.cos(f) * ss * 0.42
        r = r0 * np.exp(lr) * 1.0
        ph = 2 * math.pi * j / 12 + math.sin(f) * ss * 0.42
        m = r < 3.45
        few = 1.0 if j % 4 == 0 else min(1.0, max(0.0, (math.cos(f) - 0.12) / 0.4))        # wound tight, fewer arms are drawn
        if few <= 0:
            continue
        ax.plot(hx + (r[m] + 0.05) * np.cos(ph[m]), hy + (r[m] + 0.05) * np.sin(ph[m]), color=GREEN, lw=2.2, alpha=0.62 * a * few, zorder=2)
        for z in range(8):                                                      # flashes along it
            e = ((0.9 * t + 0.37 * j + z * 3.25) % 26.0)
            rr = r0 * math.exp(math.cos(f) * e * 0.42) + 0.05
            if rr < 3.45:
                pp = 2 * math.pi * j / 12 + math.sin(f) * e * 0.42
                ax.plot([hx + rr * math.cos(pp)], [hy + rr * math.sin(pp)], 'o', ms=5.5, color='#d8f5c6', alpha=0.9 * a * few * min(1, e / 0.5), mec='none', zorder=4)
    ax.add_patch(mp.Circle((hx, hy), r0, fc='#000000', ec=GOLD, lw=3.6, alpha=a, zorder=5))
    e = 0.9 * t * 1.0
    if s > 0.01:                                                                   # the hole's turning
        q = np.linspace(e, e + 1.5 * s + 0.3, 30)
        ax.plot(hx + 0.62 * np.cos(q), hy + 0.62 * np.sin(q), color=GOLD, lw=3, alpha=a * min(1, 4 * s), zorder=6)
        arrow(ax, hx + 0.62 * math.cos(q[-2]), hy + 0.62 * math.sin(q[-2]), hx + 0.62 * math.cos(q[-1] + 0.1), hy + 0.62 * math.sin(q[-1] + 0.1), a * min(1, 4 * s), GOLD, lw=3, head=18, zorder=6)
    lab(ax, hx, 0.95, 'light on its way out', a * at(t, c('Light on') - 0.1, 0.5), GREEN, 24)
    # the plane of complex time
    ox, oy, U = 10.1, 2.0, 5.0 / (8 * math.pi)                                       # 8 pi M is five units high
    pa = a * at(t, B.s(6) + 0.4, 0.7)
    arrow(ax, ox - 0.5, oy, ox + 5.2, oy, pa * 0.8, GREY, lw=2.0, head=16)
    arrow(ax, ox, oy - 0.5, ox, oy + 6.0, pa * 0.8, GREY, lw=2.0, head=16)
    rl, im = at(t, c('the turning') - 0.1, 0.5), pa
    lab(ax, ox + 3.4, oy - 0.5, 'real time: turning', pa * rl, GOLD, 24)
    lab(ax, ox + 0.3, oy + 5.95, 'imaginary time: heat', im, HOT, 24, ha='left')
    ff = np.linspace(0, f, 60)                                                          # the way its tip has come: 4 pi (1 + cos f)(sin f, cos f), M = 1
    per = lambda x: 4 * math.pi * (1 + np.cos(x)) * U
    da = pa * at(t, c('a single period') - 0.5, 0.7)
    track = at(t, c('Spin swings'), 0.4)
    ax.plot(ox + per(ff) * np.sin(ff), oy + per(ff) * np.cos(ff), color=mix(HOT, GOLD, 0.5), lw=1.8, ls=(0, (3, 3)), alpha=0.8 * da * track, zorder=4)
    px, py = ox + per(f) * math.sin(f), oy + per(f) * math.cos(f)
    col = mix(HOT, GOLD, f / (math.pi / 2))
    arrow(ax, ox, oy, px, py, da, col, lw=5.0, head=30, zorder=6)
    glow(ax, [ox, lerp(ox, px, 0.93)], [oy, lerp(oy, py, 0.93)], col, da, lw=4.5, r=2, zorder=5)
    # one turn of the hole, in real time: the flash has its angle back, but it is farther out
    na = a * at(t, c('Neither') - 0.5, 0.4) * (1 - at(t, c('a single period') - 0.3, 0.4))
    if na > 0:
        go = ease((t - c('Neither') + 0.2) / 1.7)
        q = np.linspace(0, 2 * math.pi * go, 90)
        rr = TR * np.exp(q * math.cos(f) / math.sin(f))
        ax.plot([hx + TR * math.cos(T0_)], [hy + TR * math.sin(T0_)], 'o', ms=17, mfc='none', mec=WHITE, mew=2, alpha=0.9 * na, zorder=7)
        glow(ax, hx + rr * np.cos(q + T0_), hy + rr * np.sin(q + T0_), WHITE, na, lw=3.4, r=2, zorder=7)
        glowdot(ax, hx + rr[-1] * math.cos(q[-1] + T0_), hy + rr[-1] * math.sin(q[-1] + T0_), WHITE, na, ms=11, zorder=8)
        lab(ax, 7.0, 7.75, 'one turn: farther out', na * at(go, 0.8, 0.2), WHITE, 24)
    # one trip along it: a flash goes once round and is back
    trip = ((t - c('a single period')) / 2.3) % 1.0
    if da > 0 and t > c('a single period'):
        glowdot(ax, lerp(ox, px, trip), lerp(oy, py, trip), WHITE, da, ms=11, zorder=8)
        rr = TR
        q = np.linspace(max(0, trip - 0.28), trip, 40) * 2 * math.pi + T0_
        trail(ax, hx + rr * np.cos(q), hy + rr * np.sin(q), WHITE, 0.95 * da, zorder=7)
        glowdot(ax, hx + rr * math.cos(q[-1]), hy + rr * math.sin(q[-1]), WHITE, da, ms=11, zorder=8)
        ax.plot([hx + rr * math.cos(T0_)], [hy + rr * math.sin(T0_)], 'o', ms=17, mfc='none', mec=WHITE, mew=2, alpha=0.8 * da, zorder=7)
        lab(ax, 12.9, 7.35, 'one period', da * (1 - at(t, c('Without spin') - 0.2, 0.4)), WHITE, 26)
    lab(ax, 12.9, 7.35, 'no spin', pa * at(t, c('Without spin') + 0.2, 0.4) * (1 - at(t, c('Spin swings') - 0.1, 0.4)), HOT, 28)
    lab(ax, 12.9, 7.35, 'full spin: cold', pa * at(t, c('it lies flat') + 0.2, 0.5), BLUE, 28)


# ================================================================================================== beats 7 and 8: the Hopf circles, and the Ricci flow

LATS = ((38, 9, GOLD), (76, 13, TEAL), (112, 14, BLUE))
NT = 84
YAW0 = 0.15                                                                   # so that the first two circles are seen open, one through the other


def fibre(th, ph, n=600):
    """The circle of the three-sphere over the point (th, ph) of the sphere, seen in space by the shadow from a pole."""
    p = np.linspace(0, 2 * math.pi, n, endpoint=False)
    c, s = math.cos(th / 2), math.sin(th / 2)
    x1, x2, x3, x4 = c * np.cos(p + ph / 2), c * np.sin(p + ph / 2), s * np.cos(p - ph / 2), s * np.sin(p - ph / 2)
    k = 1 / (1 - x4)
    P = np.stack([x1 * k, x3 * k, x2 * k], -1)
    P = np.vstack([P, P[:1]])                                                        # evenly spaced along its length
    d = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(P, axis=0), axis=1))])
    return np.stack([np.interp(np.arange(NT) * d[-1] / NT, d, P[:, i]) for i in range(3)], -1)                                   # the axis of the tori points up


@lru_cache(maxsize=1)
def bundle():
    """(point of the sphere, its circle, its colour) for the circles drawn."""
    out = []
    for lat, n, col in LATS:
        for j in range(n):
            ph = 2 * math.pi * j / n + 0.25
            th = math.radians(lat)
            b = np.array([math.sin(th) * math.cos(ph), math.cos(th), math.sin(th) * math.sin(ph)])
            shade = 0.72 + 0.28 * math.cos(ph)
            c = np.clip(rgb(col) * shade + (1 - shade) * 0.25 * np.array([1, 1, 1]), 0, 1)
            out.append((b, fibre(th, ph), '#%02x%02x%02x' % tuple(int(255 * v) for v in c)))
    return out


@lru_cache(maxsize=1)
def spread(n=130):
    i = np.arange(n) + 0.5
    y = 1 - 2 * i / n
    ph = math.pi * (1 + 5 ** 0.5) * i
    r = np.sqrt(1 - y * y)
    return np.column_stack([r * np.cos(ph), y, r * np.sin(ph)])


def hoop(b, size, rad, n=NT):
    """A circle of the half-width rad standing on the ball of radius size at the point b."""
    e = np.cross([0.0, 1.0, 0.0], b)
    e /= np.linalg.norm(e) + 1e-9
    e = 0.77 * e + 0.64 * np.cross(b, e)
    p = np.linspace(0, 2 * math.pi, n, endpoint=False) - math.pi / 2
    return size * b + rad * b + rad * (np.sin(p)[:, None] * b + np.cos(p)[:, None] * e)


# the flow with m = 1, by the distance R = 1/(4t) that its moment has in the four-dimensional space
V_ = lambda R: 1 + 2 / R
base_ = lambda R: math.sqrt(R * R + 2 * R)                                          # root V / 4t
circ_ = lambda R: 2 / math.sqrt(V_(R))                                               # 2 / root V


def ball_of(ax, cx, cy, sc, size, rad, R3, a, pts, cols, hoops=1.0, zorder=3, lw=2.4, color='#33507d', n=34, grid=True):
    """The ball underneath and its circles, as lines: the far ones first."""
    if a <= 0 or size * sc < 0.004:
        return
    S = Scene3(R3, cx, cy, sc)
    seg = {0: ([], []), 1: ([], [])}
    if hoops > 0:
        for b, col in zip(pts, cols):
            d = float((R3 @ b)[2])
            q = S.project(hoop(b, size, rad, n))[:, :2]
            q = np.vstack([q, q[:1]])
            if abs(q[:, 0].mean() - 8) > 9.5 or abs(q[:, 1].mean() - 4.5) > 6:
                continue
            seg[int(d > -0.12)][0].append(q)
            seg[int(d > -0.12)][1].append((*rgb(col), a * hoops * (0.95 if d > 0 else 0.55)))
    if seg[0][0]:
        ax.add_collection(LineCollection(seg[0][0], colors=seg[0][1], linewidths=lw * 0.8, zorder=zorder - 0.2))
    r = size * sc
    ax.add_patch(mp.Circle((cx, cy), r, fc=color, ec='#86abdc', lw=1.6, alpha=a, zorder=zorder))
    for dx in np.linspace(0.06, 0.9, 12):                                                         # light from above left
        ax.add_patch(mp.Circle((cx - dx * r * 0.42, cy + dx * r * 0.52), r * (1 - dx) * 0.97, fc='#a9caf2', ec='none', alpha=0.042 * a, zorder=zorder + 0.01))
    if grid and r > 0.12:
        q = np.linspace(0, 2 * math.pi, 73)
        lines = [np.column_stack([math.sqrt(1 - y * y) * np.cos(q), np.full(73, y), math.sqrt(1 - y * y) * np.sin(q)]) for y in (-0.6, 0.0, 0.6)]
        lines += [np.column_stack([np.cos(q) * math.cos(f), np.sin(q), np.cos(q) * math.sin(f)]) for f in np.arange(4) * math.pi / 4]
        for P in lines:
            P = P @ R3.T
            ok = P[:, 2] > 0
            ax.plot(np.where(ok, cx + r * P[:, 0], np.nan), np.where(ok, cy + r * P[:, 1], np.nan), color='#86abdc', lw=1.0, alpha=0.5 * a, zorder=zorder + 0.02)
    if seg[1][0]:
        ax.add_collection(LineCollection(seg[1][0], colors=seg[1][1], linewidths=lw, zorder=zorder + 0.2))


DRAWN = 0.19                                                                # the circles are drawn this much smaller than they are
FLOW_SC = 0.62


def moment(t, B):
    """The distance R of the moment shown in beats 7 and 8: out to a huge ball, then down to nothing."""
    c = lambda f: cue(B, 8, f)
    up = at(t, B.s(8) + 0.1, 1.5)
    lr = lerp(math.log(3.0), math.log(11.0), up)
    t0, t1 = c('let it run') + 0.2, B.e(8) - 0.75
    if t <= t0:
        return math.exp(lr)
    ts = (t0, c('The circles'), c('so they shrink') + 0.2, c('until near') + 0.4, c('the two keep') + 0.6, t1)
    return max(1e-5, float(_pace(ts)(min(t, t1))) ** 2)


@lru_cache(maxsize=4)
def _pace(ts):
    """The root of the distance R against the seconds: always falling, no stops."""
    from scipy.interpolate import PchipInterpolator
    return PchipInterpolator(ts, np.sqrt([11.0, 5.0, 3.3, 1.5, 0.6, 0.0]))


def twisting(t, B):
    c = lambda f: cue(B, 8, f)
    return at(t, c('The circles') - 0.3, 0.4) * (1 - at(t, c('until near') - 0.5, 0.5))


def twist(ax, t, B, R, R3, a):
    """A mark carried round a loop of the sphere, from circle to circle, without turning: it comes back a quarter of a circle on. The loop bounds a quarter of the sphere, and the
    shift is the angle that bounds, halved."""
    c = lambda f: cue(B, 8, f)
    v = a * twisting(t, B)
    if v <= 0:
        return
    tm = 0.5 * (c('The circles') + c('so they shrink'))
    Rm = rot3(YAW0 + 0.16 * (tm - B.s(7)), 0.42)
    e = np.eye(3) @ Rm                                                            # the page's directions at that moment, in the sphere's own frame
    al, f0, n = math.pi / 3, math.radians(-8), 12
    go = min(1.0, max(0.0, (t - c('The circles') + 0.1) / max(0.8, c('through their twist') - c('The circles') + 0.9)))
    S = Scene3(R3, 8.0, 4.4, FLOW_SC)
    size, rad = base_(R), circ_(R) * DRAWN * 2.9
    b_ = lambda f: math.cos(al) * e[2] + math.sin(al) * (math.cos(f) * e[0] + math.sin(f) * e[1])
    def mark(b, p):
        o = np.cross([0.0, 1.0, 0.0], b)
        o /= np.linalg.norm(o)
        o = 0.77 * o + 0.64 * np.cross(b, o)
        return size * b + rad * b + rad * (math.sin(p) * b + math.cos(p) * o)
    q = f0 + 2 * math.pi * np.linspace(0, go, 80)
    x = S.project(np.array([size * b_(f) for f in q]))
    ax.plot(x[:, 0], x[:, 1], color=YELLOW, lw=2.4, alpha=0.9 * v, zorder=7)
    for j in range(n):
        g = j / (n - 1)
        on = v * at(go, g - 0.001, 0.05) if j else v
        if on <= 0:
            continue
        b = b_(f0 + 2 * math.pi * g)
        p = 0.5 * math.pi + 0.5 * math.pi * g                                         # half the solid angle passed: (1 - cos 60) pi g
        if j < n - 1:
            h = S.project(hoop(b, size, rad, 48))
            ax.plot(np.append(h[:, 0], h[0, 0]), np.append(h[:, 1], h[0, 1]), color=YELLOW, lw=2.6, alpha=0.9 * on, zorder=7.2)
        m = S.project(mark(b, p)[None])[0]
        glowdot(ax, m[0], m[1], WHITE if j < n - 1 else RED, on, ms=9 if j < n - 1 else 13, r=1 if j < n - 1 else 2, zorder=7.6)
    z = at(go, 0.95, 0.05) * v
    if z > 0:                                                                       # what fails to close
        h = S.project(np.array([mark(b_(f0), p) for p in np.linspace(0.5 * math.pi, math.pi, 24)]))
        ax.plot(h[:, 0], h[:, 1], color=RED, lw=7, alpha=z, zorder=7.5, solid_capstyle='round')
        lab(ax, 12.4, float(h[:, 1].mean()) - 0.42, 'shifted', z, RED, 26, ha='right')
    lab(ax, 2.25, 7.35, 'carry a mark level,\nonce round:\nthat is the twist', v * at(go, 0.25, 0.2), YELLOW, 24)


def hopf(fig, t, B):
    if t < B.s(7) - 0.1 or t > B.s(9) + 0.2:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=5)
    c = lambda f: cue(B, 7, f)
    a = at(t, B.s(7) + 0.05, 0.6)
    yaw = YAW0 + 0.16 * (t - B.s(7))
    R3 = rot3(yaw, lerp(0.70, 0.42, at(t, B.s(8) - 0.9, 1.5)))
    fly = at(t, B.s(8) - 0.9, 1.5)                                              # the circles land on their sphere
    F = bundle()
    # the sphere underneath
    bx, by, bs = lerp(2.75, 8.0, fly), lerp(4.5, 4.4, fly), 1.45
    R = moment(t, B)
    size = lerp(bs, base_(R) * FLOW_SC, fly)
    landed = at(t, B.s(8) + 0.35, 0.3)
    if fly < 1:
        ball_of(ax, bx, by, 1.0, size, 0.1, R3, a, [], [], hoops=0)
        first = (1, 33)
        order = list(first) + [i for i in range(len(F)) if i not in first]         # two linked circles first, then all of them
        t1, t2, t3 = c('Stand one') - 0.1, c('tied so') - 0.3, c('Together') - 0.4
        S = Scene3(R3, lerp(10.35, 8.0, fly), lerp(4.5, 4.4, fly), 1.0)
        for m, i in enumerate(order):
            b, P, col = F[i]
            on = at(t, t1, 0.9) if m == 0 else at(t, t2, 0.8) if m == 1 else at(t, t3 + 0.045 * m, 0.7)
            if on <= 0:
                continue
            H = hoop(b, size, circ_(R) * DRAWN * FLOW_SC) + np.array([bx, by, 0]) @ np.eye(3) * 0      # on the ball
            off = (np.array([bx - S.cx, by - S.cy, 0.0])) @ R3                                             # where the ball stands, in the scene's own frame
            G = lerp(H + off, P * 0.98, on if fly == 0 else 1.0) if fly == 0 else lerp(P * 0.98, H + off, fly)
            thick = 0.055 if m < 2 else 0.036
            S.tube(G, lerp(thick, 0.022, fly), col, sides=6, spec=0.3, ambient=0.42)
            # its point below
            d = R3 @ b
            if d[2] > -0.05 or m < 2:
                ax.plot([bx + size * 1.01 * d[0]], [by + size * 1.01 * d[1]], 'o', ms=11 if m < 2 else 7.5, color=col, alpha=a * on * (1.0 if d[2] > 0 else 0.4), mec=WHITE, mew=0.8 * (1 - fly), zorder=4)
        S.draw(ax, a * (1 - landed), zorder=5)
        la = a * (1 - fly)
        lab(ax, 2.75, 2.45, 'a sphere', la * at(t, c('of a sphere') - 0.2, 0.5), '#9cc0ee', 26)
        lab(ax, 10.35, 0.95, 'a circle over each point, any two linked', la * at(t, c('any two') - 0.1, 0.5) * (1 - at(t, c('the three-sphere') - 0.3, 0.4)), WHITE, 24)
        lab(ax, 10.35, 0.95, 'the three-sphere: Heinz Hopf, 1931', la * at(t, c('the three-sphere') - 0.1, 0.5), WHITE, 26)
    # the flow
    fa = at(t, B.s(8) + 0.35, 0.3) * (1 - at(t, B.s(9) - 0.3, 0.4))
    if fa > 0:
        all_ = at(t, B.s(8) + 0.5, 0.8)
        pts, cols = [f[0] for f in F], [f[2] for f in F]
        quiet = 1 - 0.72 * twisting(t, B)                                          # the other circles stand back while the twist is shown
        ball_of(ax, 8.0, 4.4, FLOW_SC, base_(R), circ_(R) * DRAWN, R3, fa, pts, cols, hoops=quiet, lw=3.0)
        if all_ > 0:
            sp = spread()
            ball_hoops(ax, 8.0, 4.4, FLOW_SC, base_(R), circ_(R) * DRAWN, R3, fa * all_ * quiet, sp)
        twist(ax, t, B, R, R3, fa)
        gone = at(t, B.e(8) - 0.95, 0.25) * fa
        glowdot(ax, 8.0, 4.4, HOT, gone, ms=13, r=4, zorder=9)
        # the two lengths, side by side
        c8 = lambda f: cue(B, 8, f)
        ga = fa * at(t, c8('The sphere') - 0.3, 0.6)
        if ga > 0:
            X, Y, K = 13.55, 1.55, 0.85
            ax.add_patch(mp.FancyBboxPatch((12.55, 0.75), 3.1, 7.4, boxstyle='round,pad=0,rounding_size=0.15', fc=BG, ec=DIM, lw=1.2, alpha=0.86 * ga, zorder=10))
            h1, h2 = min(6.1, base_(R) * K), circ_(R) * K
            ax.add_patch(mp.Rectangle((13.05, Y), 0.75, h1, fc='#6d97d2', ec='none', alpha=ga, zorder=11))
            ax.add_patch(mp.Rectangle((14.35, Y), 0.75, h2, fc=HOT, ec='none', alpha=ga * at(t, c8('The circles') - 0.6, 0.6), zorder=11))
            lab(ax, 13.42, Y - 0.4, 'sphere', ga, '#9cc0ee', 22, z=31)
            lab(ax, 14.75, Y - 0.4, 'circles', ga * at(t, c8('The circles') - 0.6, 0.6), HOT, 22, z=31)
            lab(ax, 14.1, 3.6, 'nearly equal\nstretch:\nround', ga * ease((0.9 - R) / 0.4), GREEN, 24, z=31)
        lab(ax, 0.6, 0.9, 'bars: stretch along each, squared; circles drawn small, not linked', fa * at(t, cue(B, 8, 'The sphere shrinks') - 0.3, 0.6), GREY, 22, ha='left')


def ball_hoops(ax, cx, cy, sc, size, rad, R3, a, pts, color='#e98c80', lw=2.0, zorder=3):
    seg = {0: ([], []), 1: ([], [])}
    S = Scene3(R3, cx, cy, sc)
    for b in pts:
        d = float((R3 @ b)[2])
        q = S.project(hoop(b, size, rad, 30))[:, :2]
        if q[:, 0].min() > 16.5 or q[:, 0].max() < -0.5 or q[:, 1].min() > 9.5 or q[:, 1].max() < -0.5:
            continue
        j = int(d > -0.12)
        seg[j][0].append(np.vstack([q, q[:1]]))
        seg[j][1].append((*rgb(color), a * (0.85 if d > 0 else 0.45)))
    for j, z in ((0, zorder - 0.2), (1, zorder + 0.15)):
        if seg[j][0]:
            ax.add_collection(LineCollection(seg[j][0], colors=seg[j][1], linewidths=lw, zorder=z))


# ================================================================================================= beats 9 and 10: the moments side by side; the smooth end

ROW = (9.0, 5.6, 3.3, 1.75, 0.75, 0.2)                                        # the distances of the moments shown
dist_ = lambda R: math.sqrt(R * (R + 2)) + 2 * math.asinh(math.sqrt(R / 2))       # the true distance from the centre
RAD = lambda R: 4 / math.sqrt(V_(R))                                             # the circle's length over 2 pi


@lru_cache(maxsize=1)
def horn(Rm=9.0, n=90):
    """One direction out of the hole with its circle: (height above the end, radius), a surface with the true lengths in it."""
    R = Rm * np.linspace(0, 1, 4001) ** 3
    R[0] = 1e-12
    s = np.array([dist_(r) for r in R])
    q = np.array([RAD(r) for r in R])
    z = np.concatenate([[0], np.cumsum(np.sqrt(np.clip(np.diff(s) ** 2 - np.diff(q) ** 2, 0, None)))])
    i = np.unique(np.searchsorted(s, np.linspace(0, s[-1], n)).clip(0, 4000))
    return z[i], q[i], R[i], (np.array([z, q, R]))


def stack(fig, t, B):
    if t < B.s(9) - 0.4:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=6)
    c, d = (lambda f: cue(B, 9, f)), (lambda f: cue(B, 10, f))
    end = B.s(11)
    a = at(t, B.s(9) - 0.35, 0.5)
    form = at(t, B.s(10) + 0.1, 1.9)                                              # the circles over one direction gather into a surface
    turn_ = at(t, end - 0.6, 1.5)                                                 # and at last we look at its end
    zz, qq, RR_, full = horn()
    zmax = zz[-1]
    # the places of the moments: along the page, the centre at the right
    X = lambda R: 14.3 - 12.4 * dist_(R) / dist_(ROW[0]) * 0.93
    R3 = rot3(0.5 + 0.12 * (t - B.s(9)), 0.42)
    pts = spread(46)
    # the surface, in its own frame: the axis along x, then turned toward us
    face = at(t, d('Toward the centre') - 0.2, 2.2)
    yaw, pitch = lerp(lerp(0.42, 1.12, face), math.pi / 2, turn_), lerp(lerp(0.24, 0.30, face), 0.0, turn_)
    sc = lerp(0.80, 2.7 / qq[-1], turn_)
    R0 = rot3(yaw, pitch)
    S = Scene3(R0, lerp(8.3, 8.0, turn_), lerp(4.5, 4.4, turn_), sc)
    th = np.linspace(0, 2 * math.pi, 73)
    place = lambda z, q, f: np.stack(np.broadcast_arrays(zmax * 0.5 - np.asarray(z), q * np.cos(f), q * np.sin(f)), -1)
    for i, R in enumerate(ROW):
        on = a * stagger(at(t, B.s(9) - 0.35, 2.4), len(ROW) - 1 - i, len(ROW), 0.7)
        if on <= 0:
            continue
        cx, cy, s = X(R), 4.55, 0.245
        keep = 1 - at(t, B.s(10) - 0.1, 1.0)
        ball_of(ax, cx, cy, s, base_(R), circ_(R) * 0.30, R3, on * keep, [], [], zorder=3 + 0.5 * i)
        ball_hoops(ax, cx, cy, s, base_(R), circ_(R) * 0.30, R3, on * keep, pts, lw=1.7, zorder=3 + 0.5 * i)
        # the one circle over the point on top: it becomes a ring of the surface
        b = np.array([0.0, 1.0, 0.0])
        hi = on * at(t, B.s(10) - 0.3, 0.5)
        if hi > 0 and turn_ < 1:
            q = np.linspace(0, 2 * math.pi, 73)
            r = circ_(R) * 0.30 * s
            H = np.column_stack([cx + r * np.cos(q + math.pi / 2), cy + base_(R) * s + r + r * np.sin(q + math.pi / 2)])
            k = np.searchsorted(full[2], R)
            G = S.project(place(full[0][k], full[1][k], q))[:, :2]
            P = lerp(H, G, form)
            glow(ax, P[:, 0], P[:, 1], HOT, hi * (1 - 0.0 * turn_) * (1.0 if i == 0 else 1 - at(t, end + 0.0, 0.8)), lw=3.2, r=2, zorder=8 + 0.1 * i)
    mv = at(t, B.s(9) - 0.3, 1.1)
    glowdot(ax, lerp(8.0, 14.3, mv), lerp(4.4, 4.55, mv), mix(HOT, GOLD, at(t, c('a hole at rest') - 0.1, 0.5)), a * (1 - at(t, B.s(10) - 0.1, 0.8)), ms=13, r=4, zorder=12)
    # the line of distance
    la = a * at(t, B.s(9) + 0.4, 0.7) * (1 - at(t, B.s(10) + 0.1, 0.7))
    if la > 0:
        arrow(ax, 14.3, 1.25, 1.2, 1.25, la, GREY, lw=2.2, head=18)
        lab(ax, 2.6, 1.7, 'far away: the start', la * at(t, c('The flow begins') - 0.1, 0.5), WHITE, 26)
        lab(ax, 13.6, 1.7, 'the centre: the end', la * at(t, c('ends at the') - 0.2, 0.5), WHITE, 26)
        lab(ax, 8.0, 0.88, 'distance from the hole', la, GREY, 24)
        lab(ax, 14.3, 5.3, 'the hole', a * at(t, c('a hole at rest') - 0.1, 0.5) * (1 - at(t, B.s(10) - 0.2, 0.5)), GOLD, 26)
        lab(ax, 15.4, 8.3, 'sizes are squared widths, not to the same scale', la, GREY, 22, ha='right')
        run = ((t - c('The flow begins')) / 1.9)
        if 0 < run < 1.15:                                                         # the flow runs along the line
            x = lerp(X(ROW[0]), 14.3, ease(run))
            glowdot(ax, x, 1.25, WHITE, la, ms=12, zorder=12)
    # the surface
    if form > 0.55:
        v = at(form, 0.55, 0.45) * (1 - at(t, end + 0.1, 0.9))
        f, z = np.meshgrid(np.linspace(0, 2 * math.pi, 65), zz)
        q = np.broadcast_to(qq[:, None], f.shape)
        P = place(z, q, f)
        S.surface(P[..., 0], P[..., 1], P[..., 2], '#8a3d3a', a=0.62, ambient=0.42, spec=0.25)
        S.draw(ax, v, zorder=7)
        for j in range(16):                                                         # the disc's own circles and spokes, on the closed end
            w_ = S.project(place(zz[:46], qq[:46], np.full(46, 2 * math.pi * j / 16)))
            ax.plot(w_[:, 0], w_[:, 1], color='#ffb8ae', lw=1.1, alpha=0.5 * v * face, zorder=7.5)
        for i in (9, 17, 25, 34):
            w_ = S.project(place(np.full(73, zz[i]), np.full(73, qq[i]), th))
            ax.plot(w_[:, 0], w_[:, 1], color='#ff9c90', lw=1.8, alpha=0.8 * v * face, zorder=7.5)
        tipz = S.project(place(np.array([0.0]), np.array([0.0]), np.array([0.0])))[0]
        ca = at(t, d('Toward the centre') + 0.4, 0.6) * (1 - at(t, end - 0.9, 0.5))
        glowdot(ax, tipz[0], tipz[1], GREEN, ca, ms=12, r=4, zorder=12)
        lab(ax, tipz[0] + 2.9, tipz[1] - 2.2, 'closes, smooth', ca, GREEN, 28)
        fa = at(t, d('Far out') - 0.1, 0.6) * (1 - at(t, d('Toward the centre') - 0.3, 0.5))
        far = S.project(place(np.array([zz[-1]]), np.array([-qq[-1]]), np.array([0.0])))[0]
        lab(ax, far[0] + 0.6, far[1] - 0.55, 'a length set by the mass', fa, HOT, 26)
        run = max(0.0, t - d('Far out')) * 1.5                                      # time goes round
        k = len(zz) - 1
        p = S.project(place(zz[k], qq[k], np.array(run))[None])[0]
        glowdot(ax, p[0], p[1], WHITE, v * at(t, d('Far out') - 0.1, 0.4), ms=12, zorder=13)
        lab(ax, 11.6, 8.05, 'proved: a Ricci flow, and an empty world', at(t, d('which the project') - 0.1, 0.6) * (1 - at(t, end - 0.4, 0.5)), GREEN, 26)
    # ------------------------------------------------------------------------------------------------- beat 11: once round, and the flip
    if t > end - 0.4:
        e = lambda f: cue(B, 11, f)
        ra = at(t, end + 0.5, 0.5)
        go = ease((t - end - 0.7) / (e('come back') + 0.5 - end))
        t2, t3 = e('So a temperature') - 0.1, B.e(11) - 1.3                              # then round and round, a flip each time
        laps = go + 3 * min(1.0, max(0.0, (t - t2) / (t3 - t2))) ** 1.15
        ang = math.pi / 2 + 2 * math.pi * laps
        J.ring(ax, th=ang, a=ra)
        fl = at(t, end + 0.6, 0.4) * (1 - at(t, B.e(11) - 1.15, 0.5))
        first = fl * (1 - at(t, t2 - 0.1, 0.4))
        if fl > 0:                                                                   # a half-step: it turns by half as much as the bead
            n = ang + math.pi * laps
            x, y = J.CX + 2.7 * math.cos(ang), J.CY + 2.7 * math.sin(ang)
            sign = 0.5 - 0.5 * math.cos(math.pi * laps)                                 # 0: out, as at the start; 1: in
            arrow(ax, x, y, x + 1.15 * math.cos(n), y + 1.15 * math.sin(n), fl, mix(GOLD, BLUE, sign), lw=5.0, head=30, zorder=9)
            if go > 0.02:                                                             # what it was
                arrow(ax, J.CX, J.CY + 2.7, J.CX, J.CY + 3.85, 0.45 * first, GOLD, lw=4.0, head=26, zorder=8)
            for g in np.arange(1, 8) / 8:                                              # and how it came
                if g < go - 0.02:
                    u = math.pi / 2 + 2 * math.pi * g
                    m = u + math.pi * g
                    xx, yy = J.CX + 2.7 * math.cos(u), J.CY + 2.7 * math.sin(u)
                    arrow(ax, xx, yy, xx + 0.8 * math.cos(m), yy + 0.8 * math.sin(m), 0.55 * first, mix(GOLD, BLUE, 0.5 - 0.5 * math.cos(math.pi * g)), lw=2.6, head=18, zorder=7)
            flipped = at(t, e('their sign') - 0.1, 0.4)
            lab(ax, J.CX + 0.75, J.CY + 3.45, 'before', first * flipped, GOLD, 26, ha='left')
            lab(ax, J.CX, J.CY + 1.12, 'after once round', first * flipped, BLUE, 26)
            for k in range(4):                                                           # the count
                on = fl * at(laps, k + 0.97, 0.06) * at(t, t2, 0.4)
                ax.plot([J.CX - 0.75 + 0.5 * k] * 2, [J.CY - 0.55, J.CY + 0.35], color=BLUE if k % 2 == 0 else GOLD, lw=6, alpha=on, solid_capstyle='round', zorder=9)
            lab(ax, J.CX, J.CY - 1.1, 'flips', fl * at(t, t2, 0.5), WHITE, 26)


def draw(fig, t, B):
    if t < 1.1 and t < B.s(0) + 0.5:
        J.dial(cam(fig, 8, 4.5, 9))
        return
    if t >= B.e(11) - 0.45:
        J.ring(cam(fig, 8, 4.5, 9))
        return
    hover(fig, t, B)
    closing(fig, t, B)
    note(fig, t, B)
    turning(fig, t, B)
    hopf(fig, t, B)
    stack(fig, t, B)
    ui = cam(fig, 8, 4.5, 9, zorder=12)
    heading(ui, TITLE, at(t, 1.3, 0.8) * (1 - at(t, B.s(1) - 0.3, 0.8)))
