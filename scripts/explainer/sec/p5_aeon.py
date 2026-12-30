"""The other half-turn: Penrose's next aeon. What comes after the end? If only light is left, nothing tells huge from tiny, and the end can be glued
to the next Bang; the rule for that, size to minus one over size, is a half-turn of the sky on which the sizes lie.

The idea: put every size a world can have on the sky. Then Penrose's rule, Turok's mirror and "large for small" are the half-turns about its three
axes, and how fast the world runs round the sky, drawn as a distance, is one outline that carries the rest: it is the same after a half-turn (the next
aeon obeys the same law), one grain of dust makes it lopsided, its upper half repeats its lower (size one is half way), and it is the outline of the
shell round a spinning hole.

Claims (T = theorem of the tree, C = classical, N = computed here, P = Penrose's proposal; AC = Vendor/Whole/Dec25/AeonCurve,
HC = Vendor/Whole/Dec25/HoleComplexTime, HT = Vendor/Whole/Dec26/HalfTurns/HalfTurns.lean):
- everything with mass fades, and each world is followed by another -> P (conformal cyclic cosmology), said as his proposal; not established
- a clock and a ruler need mass; light's laws are the same at every scale, so light alone fixes no scale -> C. Drawn: the light cone is the same at every
  zoom, the ticks of clocks (hyperbolas) are not
- the squash and the stretch are changes of scale: the surfaces have the radius size^s, s from 1 to 0, on light's own clock, so the slope of light never
  changes -> N; that the size of the next world is minus one over this one's -> P (Tod's form, AC/Crossover.lean docstring)
- the world: light, curvature and dark energy only, a'^2 = a^4 - K a^2 + 1 in the units where light and dark energy are equal at size one
  -> T AC/Epochs.lean:34 constraint_iff_epoch. Drawn: K = 1.24, a closed world that never turns back (K < 2), chosen because its hole at the end has the
  spin 0.9 of the picture the next chapter opens on
- sizes on the sky: w = tan(phi/2), phi the angle from the foot; zero at the foot, endless at the top, one half way -> C
- size -> -1/size is the half-turn about the axis to the eye, -size (Boyle and Turok's sheet swap) about the upright one, 1/size about the one from left to
  right; each two make the third -> T HT:99 sky_crossM, :104 sky_sheetM, :109 sky_dualM, :117 move_crossM, :133 move_sheetM, :153 move_dualM,
  :144 crossM_mul_sheetM (as matrices up to sign, :157 quaternion_relations); the same three on the world's own curve: :224 aeon_swaps_are_half_turns
- size and speed plotted together are a curve of degree four, which has no chord rule; redrawn by X = 2(a' + a^2) - K, Y = 2aX it is a cubic, which has one
  -> T AC/Crossover.lean:105 epoch_equation; the Bang is a point of it -> :142
  epochPoint_bang; "through the Bang, then flip" is the chord rule, and lands on (-1/a, a'/a^2) -> T :164 epochPoint_crossover, which is the same moment
  of the next aeon, one aeon later by light's clock -> N
- "the line through two of its points finds a third": two points on the egg and the one they find on the branch, in the look of p1_bsd's chord -> C; the three
  first coordinates add up to the slope squared less 2K -> checked on the curve
- the Bang added twice is nothing -> T :205 bang_add_bang, :221 two_crossovers
- over the complex numbers the curve is a torus -> C; the two pieces drawn are its real points, two loops on it. These two real loops are the world's own (this aeon and the next) and the mirror's (the egg). Penrose's half-turn is half the
  loop; Turok's is half the loop and half the way across -> T :197 epochPoint_sheet, with bang + scri the third point, HT:205 bang_add_scri; places of
  the half periods -> C. The torus drawn has the curve's own shape, long way to short way 1 : 0.726 -> N
- the next aeon obeys the same law -> T AC/Epochs.lean:53 crossover_universe (light and dark energy equal at size one). One grain of dust breaks it -> T :60 dust_iff
- the outline: with a = tan(phi/2) the point goes round the sky at the speed rho, rho^2 = 4 - (2 + K) sin^2 phi, plus mu sin phi (1 + cos phi) for dust mu
  -> algebra from the equation above, checked here; drawn with mu = 0.5, far more than a grain: the screen says enlarged
- an aeon is finite by light's clock, and twice the time from the Bang to size one -> T AC/Length.lean:60 integrableOn_clock, :72 aeon_length
- Gauss: the step (longest, shortest) -> (their mean, the root of their product) keeps the total of one over the outline -> T HC/GaussMean.lean:139 line_step,
  :253 gauss_circle, :294 aeon_life: the aeon lasts pi/agm(2, sqrt(2 - K)) = 2.2805 here -> N. The gauge on screen is that integral, taken from the outline
- the outline is not the shell but its height: at the angle theta from the axis the shell r_E stands sqrt(M^2 - a^2 cos^2 theta) above r = M, midway between the two
  horizons, and that is the outline turned by a quarter; the total of one over it is the aeon's -> T HC/PenroseMean.lean:45 ergo_height, :53 ergo_mean, :262
  aeon_is_hole (mass 2, spin sqrt(2 + K)). Drawn: the heights as white sticks from a point; then the point opens into the dashed line r = M, in Kerr's own
  coordinates seen from the side, and the same heights stand on it, their tips on the shell. Two equal numbers, not a map between the two space-times -> its
  docstring; said aloud. That the match holds angle by angle is the substitution a = tan(phi/2) in those two integrals -> N, to 1e-12
- just inside the shell, outside the outer horizon, energies can be negative, and there Penrose's process works -> T Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean:312
  kerr_dt_ergoregion, :397 split_neg_iff
Not used: rational moments and the L-function (curveL_one_eq_zero_iff_infinite, flat_epochs): true, and a picture of its own.
Changed: the section is new. 27 December: the chord rule is called back to part one, whose chord returns for a moment before the Bang's own; a breath after the
circle and after "the same number", which now stands in a beat of its own.
"""
from engine import TAIL, cue as word_at
from kit import *
from p4_join import hole, on_sky, sky, stars

TITLE = 'The next aeon'
BEATS = [
    ("Part five is Penrose. Under that same sky, he asked what comes after the end.", 0.3),
    ("Wait long enough, and in his proposal everything with mass is gone. Only light is left. But a clock needs mass, and so does a ruler. Zoom in on a "
     "world of light as far as you like, and nothing in it tells you that you did.", 0.4),
    ("So he glues two ends together. Squash the endless future of one world, stretch the Big Bang of the next, and light runs straight through. He calls "
     "each world an aeon.", 0.6),
    ("Do the equations allow it? Take a world of light, curvature and dark energy, and lay every size it can have around that sky: nothing at the foot, "
     "endless at the top, and half way up, one, where light and dark energy are equal.", 0.2),
    ("Penrose's rule: the next world's size is minus one over this one's. On the sky, that's a half-turn. Endless comes down to nothing, and the climb "
     "begins again.", 0.6),
    ("The mirror that Boyle and Turok put behind the Bang is a half-turn too, about the upright axis. Do both, and you get the third: one over the size.", 0.6),
    ("But a world is more than its size. It's also how fast it grows. Plot the two together, and it runs along a curve. Redraw it a little, and it has the "
     "chord rule from part one: the line through two of its points finds a third. The Bang is a point on it. Draw the line from now through the Bang, flip, and "
     "you're at the same moment of the next aeon.", 0.6),
    ("Add the Bang twice, and you're home. Let the numbers be complex, and the curve is a torus. What we drew is two loops on it. Penrose's half-turn slides along "
     "one loop. Turok's crosses to the other, the mirror world.", 0.6),
    ("Now draw how fast the world runs round the sky, as a distance from the middle. Turn the outline half way round, and it's the same: the next aeon obeys "
     "the same law. Add one grain of dust, and it isn't. So all mass has to fade, and nobody knows that it does.", 0.4),
    ("By light's own clock an aeon is finite, and at size one it's half over. How long is it? Gauss knew a way. Average the longest reach and the shortest, two "
     "ways, over and over. The outline rounds off, its total time never changes, and soon it's a circle.", 0.9),
    ("And that outline measures something else. Turn it on its side, and it's how high the shell round a spinning black hole stands, above midway between its "
     "horizons. Add up an aeon by light's clock, or one over that height from pole to pole, and it's the same number.", 0.8),
    ("Not the same place.", 0.3),
    ("But just inside that shell, Penrose found he could take energy out of a black hole.", 0.5),
]

CX, CY, R = 8.0, 4.4, 3.3
K = 1.24
M2, S2 = 4.0, 2.0 + K                                          # the outline: rho^2 = M2 - S2 sin^2 phi
SPIN = math.sqrt(S2 / M2)                                      # 0.9
THIS, NEXT, OTHER, THIRD = GOLD, BLUE, PURPLE, TEAL


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def lab(ax, x, y, s, a, color=WHITE, size=24, ha='center', patch=False, **kw):
    if a > 0.01:
        if patch:
            kw['bbox'] = dict(boxstyle='round,pad=0.35', fc=BG, ec='none', alpha=0.92 * min(1, a))
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va='center', zorder=20, **kw)


# ================================================================================================================= the world

def rho(ph, mu=0.0):
    """How fast the world runs round the sky, by light's clock, at the angle ph from the foot (size tan(ph/2)); mu is dust."""
    return np.sqrt(np.maximum(1e-9, M2 - S2 * np.sin(ph) ** 2 + mu * np.sin(ph) * (1 + np.cos(ph))))


@lru_cache(maxsize=1)
def run():
    """The angle against light's clock, twice round nothing: ph from 0 (the Bang) to 2 pi (the end of the next aeon); and the length of an aeon."""
    ph = np.linspace(0, 2 * math.pi, 8001)
    f = 1 / rho(ph)
    e = np.concatenate([[0], np.cumsum(0.5 * (f[1:] + f[:-1]) * np.diff(ph))])
    return ph, e, float(np.interp(math.pi, ph, e))


def angle(eta):
    """The angle at the time eta, in aeons."""
    ph, e, T = run()
    n = math.floor(eta / 2)
    return 2 * math.pi * n + float(np.interp((eta - 2 * n) * T, e, ph))


def agm(a, b):
    for _ in range(40):
        a, b = (a + b) / 2, math.sqrt(a * b)
    return a


# ================================================================================================================= the sky of sizes

def turnm(axis, u):
    """The rotation of the ball by the angle u about one of its axes: 'eye', 'up' or 'side'."""
    c, s = math.cos(u), math.sin(u)
    return {'eye': np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]]), 'up': np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]]),
            'side': np.array([[1, 0, 0], [0, c, -s], [0, s, c]])}[axis]


VIEW = rot3(-0.30, 0.22)


def place(ph, ps=0.0):
    """The point of the ball for the size tan(ph/2) e^(i ps): zero at the foot, one to the right, i toward the eye."""
    ph, ps = np.asarray(ph, float), np.asarray(ps, float)
    return np.stack([np.sin(ph) * np.cos(ps), -np.cos(ph) * np.ones_like(ps), np.sin(ph) * np.sin(ps)], -1)


def page(P, Q=None, view=VIEW, cx=CX, cy=CY, r=R):
    q = np.asarray(P) @ (view @ (Q if Q is not None else np.eye(3))).T
    return cx + r * q[..., 0], cy + r * q[..., 1], q[..., 2]


def split(ax, x, y, z, color, lw, a, back=0.25, zorder=4, halo=False):
    """A line on the ball, its far half fainter."""
    for m, al, zo in ((z < 0, back, zorder - 1), (z >= 0, 1.0, zorder)):
        if m.any():
            m = m | np.roll(m, 1) | np.roll(m, -1)
            X, Y = np.where(m, x, np.nan), np.where(m, y, np.nan)
            if halo:
                glow(ax, X, Y, color, a * al, lw=lw, r=2, zorder=zo)
            else:
                ax.plot(X, Y, color=color, lw=lw, alpha=min(1, a * al), zorder=zo, solid_capstyle='round')


def ball(ax, a, Q=None, view=VIEW, grid=1.0, dots=0.5, cx=CX, cy=CY, r=R):
    """The glass ball with its rings of equal size and what is left of its stars."""
    if a <= 0:
        return
    ax.add_patch(mp.Circle((cx, cy), r, fc='#0f1522', ec=DIM, lw=1.8, alpha=a, zorder=2))
    q = np.linspace(0, 2 * math.pi, 121)
    if grid > 0:
        for ph in np.radians([30, 60, 90, 120, 150]):
            split(ax, *page(place(np.full(121, ph), q), Q, view, cx, cy, r), '#4a5a78', 1.3 if abs(ph - math.pi / 2) > 0.1 else 2.0, 0.8 * a * grid, back=0.3, zorder=3)
        for ps in np.radians([30, 60, 90, 120, 150]):
            split(ax, *page(place(q, np.full(121, ps)), Q, view, cx, cy, r), '#4a5a78', 1.0, 0.55 * a * grid, back=0.3, zorder=3)
    if dots > 0:
        th, ph, m = stars()
        x, y, z = page(np.stack([np.sin(th) * np.cos(ph), np.cos(th), np.sin(th) * np.sin(ph)], -1), Q, view, cx, cy, r)
        k = z > 0
        ax.scatter(x[k], y[k], s=3 + 22 * m[k], color=WHITE, alpha=0.5 * a * dots, lw=0, zorder=3.2)


def arc(ax, p0, p1, color, a, Q=None, lw=5.0, view=VIEW, n=90):
    """The sizes from the angle p0 to p1 on the real circle."""
    if a > 0 and p1 > p0 + 1e-4:
        split(ax, *page(place(np.linspace(p0, p1, n)), Q, view), color, lw, a, back=0.45, zorder=6, halo=True)


def dot(ax, ph, color, a, Q=None, ms=15, view=VIEW, ps=0.0):
    x, y, z = page(place(ph, ps), Q, view)
    glowdot(ax, float(x), float(y), color, a, ms=ms, zorder=9)
    return float(x), float(y)


def rod(ax, axis, color, a, L=1.28):
    v = {'eye': (0, 0, 1), 'up': (0, 1, 0), 'side': (1, 0, 0)}[axis]
    x, y, z = page(np.array([v, v]) * np.array([[-L], [L]]))
    ax.plot(x, y, color=color, lw=3.4, alpha=min(1, 0.9 * a), zorder=7, solid_capstyle='round')
    ax.plot(x, y, 'o', ms=6, color=color, alpha=min(1, a), mec='none', zorder=7)


# ================================================================================================ beats 0 and 1: the stars go out; only light

def last_stars(ax, t, B):
    c_all, c_light = cue(B, 1, 'everything with'), cue(B, 1, 'Only light')
    w = max(0.0, t - 0.55)
    drift = 0.11 * (w - 1 + math.exp(-w))                                   # it starts to turn as the last chapter left it, very slowly
    if t < cue(B, 0, 'he asked') - 0.2:
        sky(ax, turn=drift)
        return
    if t > c_light + 1.6:
        return
    u = at(t, c_light - 0.2, 1.4)                                         # the outline of the sky becomes the rim of the light cone
    a = 1 - at(t, c_light + 0.9, 0.6)
    q = np.linspace(0, 2 * math.pi, 181)
    S = cone_frame(t, B)
    yaw = 0.12 * (t - B.s(1))
    rim = S.project(np.column_stack([np.cos(yaw - q), np.ones(181), np.sin(yaw - q)]))
    x, y = lerp(CX + R * np.cos(q), rim[:, 0], u), lerp(CY + R * np.sin(q), rim[:, 1], u)
    ax.add_patch(mp.Polygon(np.column_stack([x, y]), closed=True, fc='#0f1522', ec='none', alpha=a * (1 - u), zorder=2))
    ax.plot(x, y, color=mix(DIM, GREEN, u), lw=lerp(1.8, 2.6, u), alpha=a, zorder=3)
    th, ph, m = stars()
    X, Y, z = on_sky(th, ph + drift)
    g = np.random.default_rng(4)
    die = g.uniform(cue(B, 0, 'he asked'), c_light - 0.7, len(m))          # one after the other they redden and go out
    v = np.clip((t - die) / 1.1, 0, 1)
    c = np.ones((len(m), 4))
    c[:, :3] = rgb(WHITE)[None] * (1 - v[:, None]) + rgb(RED)[None] * v[:, None]
    c[:, :3] = np.where(v[:, None] > 0, c[:, :3], 1.0)
    c[:, 3] = np.where(z > 0, 0.95, 0.22) * np.where(v < 0.5, 1.0, 2 * (1 - v))
    ax.scatter(X, Y, s=(4 + 46 * m) * (1 + 1.6 * np.sin(math.pi * np.clip(2 * v, 0, 1))), c=c, lw=0, zorder=3)
    px, py, _ = on_sky(0, 0)
    ax.plot([px], [py], 'o', ms=6, color=GOLD, alpha=1 - at(t, cue(B, 0, 'he asked') - 0.2, 1.0), mec='none', zorder=4)


def cone_frame(t, B):
    return Scene3(rot3(0.12 * (t - B.s(1)), 0.24), 8.0, 1.0, 6.0)


def only_light(ax, t, B):
    c_light, c_clock, c_ruler, c_zoom = (cue(B, 1, f) for f in ('Only light', 'a clock', 'so does a', 'Zoom in'))
    a = at(t, c_light + 0.2, 1.0) * (1 - at(t, B.s(2) - 0.1, 0.7))
    if a <= 0:
        return
    S = cone_frame(t, B)
    q = np.linspace(0, 2 * math.pi, 121)
    h, ph = np.meshgrid(np.linspace(0.01, 1, 14), np.linspace(0, 2 * math.pi, 60), indexing='ij')
    S.surface(h * np.cos(ph), h, h * np.sin(ph), GREEN, a=0.16, spec=0.1)
    S.draw(ax, a=a, zorder=3)
    p = S.project(np.column_stack([np.cos(q), np.ones(121), np.sin(q)]))
    ax.plot(p[:, 0], p[:, 1], color=GREEN, lw=2.6, alpha=a, zorder=4)
    for k in range(20):                                                   # light, running out along the cone
        w = 2 * math.pi * k / 20
        e = S.project(np.array([[0, 0, 0], [math.cos(w), 1, math.sin(w)]]))
        f = e[1, 2] > e[0, 2]
        ax.plot(e[:, 0], e[:, 1], color=GREEN, lw=1.6, alpha=a * (0.8 if f else 0.35), zorder=4)
        for j in range(2):
            u = (0.32 * t + 0.618 * k + 0.5 * j) % 1.0
            x, y = lerp(e[0, 0], e[1, 0], u), lerp(e[0, 1], e[1, 1], u)
            ax.plot([x], [y], 'o', ms=6, color='#d8f5c6', alpha=a * (1.0 if f else 0.4), mec='none', zorder=5)
    glowdot(ax, 8.0, 1.0, WHITE, a, ms=9, zorder=6)
    # the clocks: things with mass that leave the point, and tick; zoomed, their ticks move apart
    m = at(t, c_clock - 0.3, 0.6) * (1 - at(t, c_ruler + 1.0, 0.9)) * a
    if m > 0:
        lam = math.exp(1.15 * at(t, c_clock + 0.5, 2.2))
        for n in range(1, 9):
            tau = 0.115 * n * lam
            if tau > 0.985:
                continue
            u = math.acosh(1 / tau)
            v = np.linspace(-u, u, 80)
            e = S.project(np.column_stack([tau * np.sinh(v) * math.cos(0.12 * (t - B.s(1))), tau * np.cosh(v), tau * np.sinh(v) * math.sin(0.12 * (t - B.s(1)))]))
            ax.plot(e[:, 0], e[:, 1], color=GOLD, lw=2.4, alpha=0.85 * m, zorder=6)
            for w in (-0.9, -0.45, 0, 0.45, 0.9):
                if tau * math.cosh(w) < 1:
                    e = S.project(np.array([[tau * math.sinh(w) * math.cos(0.12 * (t - B.s(1))), tau * math.cosh(w), tau * math.sinh(w) * math.sin(0.12 * (t - B.s(1)))]]))[0]
                    ax.plot([e[0]], [e[1]], 'o', ms=8, color=GOLD, alpha=m, mec='none', zorder=7)
        lab(ax, 2.3, 2.6, 'clocks tick:\nyou can tell', m * at(t, c_clock + 0.7), GOLD, 26, patch=True)
    # the zoom: a frame round the point opens to the whole picture, again and again, and nothing changes
    z = at(t, c_zoom - 0.1, 0.5) * a
    if z > 0:
        for j in range(2):
            u = (0.36 * (t - c_zoom) + 0.5 * j) % 1.0
            if t - c_zoom < 0.5 * j / 0.36:
                continue
            f = 0.10 * math.exp(u * math.log(10.5))
            ax.add_patch(mp.Rectangle((8 - 7.4 * f, 1.0 - 0.55 * f), 14.8 * f, 7.6 * f, fc='none', ec=WHITE, lw=2.4, ls=(0, (5, 4)), alpha=z * math.sin(math.pi * u) ** 0.6, zorder=8))
        lab(ax, 2.3, 2.6, 'light alone:\nno difference', z * at(t, cue(B, 1, 'nothing in it') - 0.2), GREEN, 26, patch=True)


# ============================================================================================================== beat 2: gluing two worlds

RINGS = np.radians([30, 60, 90, 120, 150])                                    # five sizes: 0.27, 0.58, 1, 1.73, 3.73


def pipe(ax, t, B):
    """Two worlds as surfaces whose circles are as wide as size^s, on light's own clock; then one of them alone, and its circles go round the sky."""
    c_sq, c_st, c_light, c_aeon = (cue(B, 2, f) for f in ('Squash', 'stretch', 'and light', 'He calls'))
    c_take, c_lt, c_cu, c_de, c_lay = (cue(B, 3, f) for f in ('Take a world', 'light, curv', 'curvature', 'dark energy', 'lay every'))
    a = at(t, B.s(2) - 0.1, 0.9) * (1 - at(t, c_lay + 0.1, 1.1))
    alone = at(t, B.s(3) + 0.1, 1.5)
    s1, s2 = 1 - at(t, c_sq + 0.1, 1.6) + alone, 1 - at(t, c_st + 0.1, 1.5)
    ph, e, T = run()
    up, r0, y0 = lerp(3.45, 6.7, alone), lerp(1.75, 1.0, alone), 1.0
    lift = 0.55 * (1 - at(t, c_st + 0.5, 1.2))
    view = rot3(0.0, 0.20)
    eta = 0.5 - 0.5 * np.cos(math.pi * np.linspace(0.0, 1.0, 60))               # finer at the two ends
    an = np.interp(eta * T, e, ph)
    size = np.tan(np.clip(an / 2, 1e-4, math.pi / 2 - 1e-4))
    v = np.linspace(0, 2 * math.pi, 49)
    for j, (s, col, off) in enumerate(((s1, '#c99a45', 0.0), (s2, '#4a93c9', lift))):
        al = a * (1.0 if j == 0 else 1 - at(t, B.s(3) - 0.1, 0.7))
        if al <= 0:
            continue
        r = r0 * size ** s
        big = r > 3.9
        r = np.where(big, np.nan, r)
        S = Scene3(view, 8.0, y0 + j * 3.45 + off, 1.0)
        X, Y, Z = r[:, None] * np.cos(v), np.repeat((up * eta)[:, None], 49, 1), r[:, None] * np.sin(v)
        S.surface(X, Y, Z, col, a=0.62, spec=0.3, ambient=0.45)
        S.draw(ax, a=al, zorder=3 + 0.2 * j)
        ok = np.nonzero(~big)[0]
        for k in (ok[0], ok[-1]):
            p = S.project(np.column_stack([r[k] * np.cos(v), np.full(49, up * eta[k]), r[k] * np.sin(v)]))
            ax.plot(p[:, 0], p[:, 1], color=col, lw=2.2, alpha=0.9 * al, zorder=5)
        gl = al * (1 - at(t, B.s(3) + 0.1, 0.8))
        for k in range(6 if gl > 0 else 0):                                     # light on it: always the same slope on light's clock
            for sg in (1, -1):
                w = sg * eta * T + 2 * math.pi * k / 6 + (sg * j * T) + 0.3
                p = S.project(np.column_stack([r * np.cos(w), up * eta, r * np.sin(w)]))
                f = np.sin(w) > 0
                ax.plot(np.where(f, p[:, 0], np.nan), np.where(f, p[:, 1], np.nan), color=GREEN, lw=2.4, alpha=0.9 * gl, zorder=6)
                u = (0.24 * (t - B.s(2)) + k / 6) % 1.0 * 2 - j                  # its place, in aeons, on this piece
                if 0 <= u < 1:
                    q = float(np.interp(u, eta, np.nan_to_num(r, nan=9)))
                    wq = sg * u * T + 2 * math.pi * k / 6 + sg * j * T + 0.3
                    if q < 3.9 and math.sin(wq) > -0.1:
                        p = S.project(np.array([[q * math.cos(wq), up * u, q * math.sin(wq)]]))[0]
                        ax.plot([p[0]], [p[1]], 'o', ms=8, color='#e4fbd2', alpha=gl, mec='none', zorder=8)
    old = 1 - at(t, B.s(3) - 0.2, 0.6)
    la = at(t, c_aeon - 0.1, 0.5) * a * old
    lab(ax, 11.6, y0 + 0.5 * 3.45, 'one aeon', la, THIS, 28, ha='left')
    lab(ax, 11.6, y0 + 1.5 * 3.45, 'the next', la, NEXT, 28, ha='left')
    lab(ax, 4.6, y0 + 3.45, "one world's end,\nthe next one's Bang", a * old * at(t, c_light - 0.1, 0.5), WHITE, 24, ha='right')
    lab(ax, 1.0, 8.35, "Penrose's proposal", a * old * at(t, B.s(2) + 0.3), GREY, 24, ha='left')
    # what rules it: light while it is small, dark energy when it is large, curvature most in between
    S = Scene3(view, 8.0, y0, 1.0)
    for name, col, ang_, c0 in (('light', GREEN, 0.55, c_lt), ('curvature', BLUE, math.pi / 2, c_cu), ('dark energy', PURPLE, 2.45, c_de)):
        y = y0 + up * float(np.interp(ang_, ph, e)) / T
        lab(ax, 12.35, y, name, a * at(t, c0 - 0.1, 0.4), col, 28, ha='left')
        if a * at(t, c0 - 0.1, 0.4) > 0:
            w = np.linspace(max(0.02, ang_ - 0.42), ang_ + 0.42, 30)
            rr, yy = r0 * np.tan(w / 2), up * np.interp(w, ph, e) / T
            q = np.linspace(0, 2 * math.pi, 49)
            for rk, yk in zip(rr[::3], yy[::3]):
                if rk < 3.9:
                    p = S.project(np.column_stack([rk * np.cos(q), np.full(49, yk), rk * np.sin(q)]))
                    ax.plot(p[:, 0], p[:, 1], color=col, lw=2.2, alpha=0.55 * a * at(t, c0 - 0.1, 0.4), zorder=5.5)
    # its circles, each one size, go round the sky
    g = at(t, c_take + 0.2, 0.8)
    if g > 0 and t < c_lay + 1.9:
        u = at(t, c_lay - 0.1, 1.7)
        q = np.linspace(0, 2 * math.pi, 121)
        for w in RINGS:
            p = S.project(np.column_stack([r0 * math.tan(w / 2) * np.cos(q), np.full(121, up * float(np.interp(w, ph, e)) / T), r0 * math.tan(w / 2) * np.sin(q)]))
            x, y, z = page(place(np.full(121, w), q))
            x, y, z = lerp(p[:, 0], x, u), lerp(p[:, 1], y, u), lerp(p[:, 2], z, u)
            split(ax, x, y, z, mix(WHITE, '#8fa3c8', u), 2.6, g * (1 - 0.6 * at(t, c_lay + 1.2, 0.7)), back=0.4, zorder=6)


# ================================================================================================= beats 3 to 5: the sizes on the sky

def sizes(ax, t, B):
    a = at(t, cue(B, 3, 'lay every') + 0.3, 1.1) * (1 - at(t, cue(B, 6, 'Plot the two') - 0.3, 0.8))
    if a <= 0:
        return
    c_lay, c_foot, c_top, c_one, c_eq = (cue(B, 3, f) for f in ('lay every', 'nothing at', 'endless at', 'half way up', 'where light'))
    c_rule, c_sky, c_half, c_down, c_climb = (cue(B, 4, f) for f in ("Penrose's rule", 'On the sky', 'a half-turn', 'Endless comes', 'the climb'))
    c_mir, c_too, c_up, c_both, c_third, c_over = (cue(B, 5, f) for f in ('The mirror', 'is a half-turn', 'the upright', 'Do both', 'the third', 'one over'))
    # the turn of beat 4
    h4 = at(t, c_half - 0.2, max(1.2, c_down + 1.1 - c_half + 0.2))
    five = at(t, B.s(5) - 0.2, 0.8)
    Q = turnm('eye', math.pi * h4) if t < B.s(5) - 0.2 else np.eye(3)
    s1 = at(t, c_too, c_up + 0.9 - c_too)                                       # Turok's, then Penrose's after it, then the third at once
    s2 = at(t, c_both + 0.1, 1.5)
    s3 = at(t, c_over - 0.6, 1.7)
    if t > c_too:
        Q = turnm('eye', math.pi * s2) @ turnm('up', math.pi * s1)
        if t > c_over - 0.6:
            Q = turnm('side', math.pi * s3)
    ball(ax, a, Q, dots=0.7)
    # the circle of the real sizes, laid round the ball as it is named
    lay = at(t, c_lay + 1.3, 1.3)
    if lay > 0:
        x, y, z = page(place(np.linspace(0, 2 * math.pi * lay, 181)), Q)
        split(ax, x, y, z, WHITE, 2.8, 0.8 * a, back=0.45, zorder=5)
    old = 1 - five
    # this world climbs, by light's clock
    climb = np.clip((t - c_eq + 0.3) / (c_sky - 0.1 - c_eq + 0.3), 0, 1)
    p = angle(climb)
    if old > 0:
        arc(ax, 0, p, THIS, a * old * (climb > 0), Q)
        c2 = np.clip((t - c_climb + 0.2) / (B.s(5) + 0.3 - c_climb), 0, 1) * 0.62
        p2 = angle(c2)
        arc(ax, 0, p2, NEXT, a * old * (c2 > 0))
        if c2 > 0:
            dot(ax, p2, WHITE, a * old)
        else:
            dot(ax, p, WHITE, a * old * at(t, c_foot - 0.1, 0.4), Q)
        # the ruler: it goes round with the ball, and is laid down afresh
        nm = a * old * (1 - at(t, c_half - 0.3, 0.4) + at(t, c_down + 1.0, 0.5))
        x, y, _ = page(place(0.0))
        lab(ax, CX + 1.75, 1.1, 'nothing', nm * at(t, c_foot - 0.1, 0.4), WHITE, 26, ha='left')
        x, y, _ = page(place(math.pi))
        lab(ax, float(x), float(y) + 0.42, 'endless', nm * at(t, c_top - 0.1, 0.4), WHITE, 26)
        x, y, _ = page(place(math.pi / 2))
        o = nm * at(t, c_one + 0.3, 0.4)
        glowdot(ax, float(x), float(y), YELLOW, o, ms=9, r=2, zorder=8)
        lab(ax, float(x) + 0.35, float(y), 'one', o, YELLOW, 28, ha='left')
    if h4 > 0 and old > 0:
        rod(ax, 'eye', NEXT, a * old * at(t, c_half - 0.4, 0.4))
    f = a * at(t, c_rule + 1.6, 0.6) * (1 - at(t, cue(B, 6, 'But a world'), 0.7))
    if f > 0:
        ax.text(13.0, lerp(4.5, 6.5, five), r'$-1/a$', fontsize=44, color=NEXT, alpha=f, va='center', ha='left', zorder=20)
    lab(ax, 13.0, lerp(4.5, 6.5, five) - 0.62, 'the next aeon', f * (1 - five), NEXT, 24, ha='left')
    # the three half-turns, on one moment of this world
    if five > 0:
        e = a * five
        go = max(0.0, t - c_over - 1.3)
        p0 = 0.92 + 0.11 * (go - 1 + math.exp(-go))                        # the angle of now, below size one; then all four go on together
        now = page(place(p0))
        marks = [('eye', NEXT, 1.0, 1.0), ('up', OTHER, at(t, c_up + 0.7, 0.4), at(t, c_too - 0.3, 0.5)), ('side', THIRD, at(t, c_both + 1.5, 0.4), at(t, c_third - 0.2, 0.5))]
        for ax_, col, on, ro in marks:
            x, y, z = page(place(p0), turnm(ax_, math.pi))
            glowdot(ax, float(x), float(y), col, e * on, ms=14, zorder=8)
            rod(ax, ax_, col, e * ro * (1.0 if ax_ != 'eye' else 0.8))
        glowdot(ax, float(now[0]), float(now[1]), THIS, e, ms=16, zorder=9)
        lab(ax, float(now[0]) + 0.35, float(now[1]) - 0.3, 'now', e, THIS, 26, ha='left')
        moving = (c_too < t < c_up + 1.0) or (c_both < t < c_both + 1.7) or (c_over - 0.6 < t < c_over + 1.1)
        if moving:                                                         # its way: carried by the ball
            q = turnm('up', math.pi * s1) if t < c_both else (turnm('eye', math.pi * s2) @ turnm('up', math.pi) if t < c_over - 0.6 else turnm('side', math.pi * s3))
            x, y, z = page(place(p0), q)
            glowdot(ax, float(x), float(y), WHITE, e, ms=13, zorder=10)
            v = np.linspace(0, 1, 40)
            path = [turnm('up', math.pi * s1 * w) for w in v] if t < c_both else ([turnm('eye', math.pi * s2 * w) @ turnm('up', math.pi) for w in v] if t < c_over - 0.6 else [turnm('side', math.pi * s3 * w) for w in v])
            P = np.array([[float(c) for c in page(place(p0), m)] for m in path])
            ax.plot(P[:, 0], P[:, 1], color=OTHER if t < c_both else NEXT if t < c_over - 0.6 else THIRD, lw=3.0, ls=(0, (3, 3)), alpha=0.9 * e, zorder=7)
        for y, s, w, col, on in ((4.6, r'$-a$', 'the mirror', OTHER, at(t, c_up + 0.3)), (2.7, r'$1/a$', 'large for small', THIRD, at(t, c_third + 0.1))):
            g = e * on * (1 - at(t, cue(B, 6, 'But a world'), 0.7))
            if g > 0:
                ax.text(13.0, y, s, fontsize=44, color=col, alpha=min(1, g), va='center', ha='left', zorder=20)
            lab(ax, 13.0, y - 0.62, w, g, col, 24, ha='left')


# ============================================================================================================== beats 6 and 7: the curve

def speed(a_):
    return np.sqrt(a_ ** 4 - K * a_ ** 2 + 1)


def cubic(a_, sg=1.0):
    """The point of the curve for the size a_ and the speed sg sqrt(...): on the page."""
    x = 2 * (sg * speed(a_) + a_ ** 2) - K
    if sg < 0:                                                             # 2(a' + a^2) - K without cancelling at large sizes
        x = 2 * (K * a_ ** 2 - 1) / (a_ ** 2 + speed(a_)) - K
    return x, 2 * a_ * x


CPH = np.concatenate([-np.linspace(1, 0, 260) ** 0.8, np.linspace(0, 1, 260)[1:] ** 0.8]) * (math.pi - 0.02)      # the angle from the foot, left to right


def part_one(ax, t, B, a, PX, PY):
    """The chord rule as part one drew it (sec/p1_bsd.py, chord_step): two gold points in white rings, the white line through them, and the third point it finds."""
    c_two, c_third = cue(B, 6, 'the line through') - 0.15, cue(B, 6, 'finds a third') - 0.05
    if t < c_two - 0.3 or a <= 0:
        return
    f = lambda x: x * (x - (2 - K)) * (x + 2 + K)
    xa, xb = -3.0, -0.5
    ya, yb = -math.sqrt(f(xa)), math.sqrt(f(xb))
    m = (yb - ya) / (xb - xa)
    x3 = m * m - 2 * K - xa - xb                                                    # the three roots add up to m^2 - 2K
    y3 = ya + m * (x3 - xa)
    lo, hi = xa - 0.7, x3 + 0.7
    u = ease((t - c_two - 0.1) / (c_third - c_two))
    X = np.array([lerp(xa, lo, u), lerp(xb, hi, u)])
    glow(ax, PX(X), PY(ya + m * (X - xa)), WHITE, 0.9 * a * (u > 0), lw=2.6, r=2, zorder=6)
    for x, y in ((xa, ya), (xb, yb)):
        g = a * at(t, c_two - 0.3, 0.4)
        glowdot(ax, PX(x), PY(y), GOLD, g, ms=14, zorder=8)
        ax.plot([PX(x)], [PY(y)], 'o', ms=22, mfc='none', mec=WHITE, mew=2.4, alpha=g, zorder=9)
    glowdot(ax, PX(x3), PY(y3), WHITE, a * at(t, c_third, 0.25), ms=14, zorder=8)
    w = (t - c_third) / 0.9
    if 0 < w < 1:
        ax.add_patch(mp.Circle((PX(x3), PY(y3)), 0.15 + 0.7 * w, fill=False, ec=WHITE, lw=3 * (1 - w), alpha=a * (1 - w), zorder=9))


def loops(ax, t, B):
    """The circle of sizes opens at the top into the plot of speed against size; that is redrawn as the cubic; that is rolled up into the torus."""
    c_plot, c_run, c_chord, c_bang, c_line, c_flip, c_same = (cue(B, 6, f) for f in ('Plot the two', 'Redraw it', 'chord rule', 'The Bang is', 'Draw the line', 'flip', "you're at the same"))
    c_twice, c_home, c_roll, c_pen, c_tur, c_mir = (cue(B, 7, f) for f in ('twice', "you're home", 'Let the numbers', "Penrose's half", "Turok's crosses", 'the mirror'))
    a = at(t, c_plot - 0.35, 0.3) * (1 - at(t, B.s(8) + 0.1, 0.8))
    if a <= 0:
        return
    near = at(t, c_bang - 0.15, 1.3) * (1 - at(t, c_home + 0.3, 1.0))                # the camera goes in for the chord, and out again for the two loops
    PX = lambda X: lerp(6.0 + 1.25 * X, 3.2 + 1.8 * X, near)
    PY = lambda Y: 4.5 + lerp(0.36, 0.20, near) * Y
    old = at(t, c_chord - 0.2, 0.6) * (1 - at(t, c_bang - 0.35, 0.5))                 # for a moment it is part one's curve, in part one's colour
    u1, u2, u3 = at(t, c_plot - 0.1, 1.4), at(t, c_run + 0.1, 1.5), at(t, c_roll + 0.35, 1.7)
    s_ = np.tan(CPH / 2)
    # the four homes of the world's own loop
    bx, by, _ = page(place(CPH))
    rx, ry = 8 + 1.75 * s_, 1.5 + 1.5 * speed(s_)
    X, Y = cubic(s_)
    qx, qy = PX(X), PY(Y)
    far = lambda x, y: (np.clip(x, -30, 45), np.clip(y, -30, 40))
    rx, ry = far(rx, ry)
    d = np.hypot(qx - PX(2 - K), qy - 4.5)                                    # what is far outside the picture is drawn in to a circle round it
    soft = np.where(d > 4, 4 + 5 * np.tanh((d - 4) / 5), d)                   # softly, once it is rolled up, so that no corner shows
    k = lerp(np.minimum(d, 60.0), soft, ease(u3 / 0.35)) / np.maximum(d, 1e-9)
    qx, qy = PX(2 - K) + (qx - PX(2 - K)) * k, 4.5 + (qy - 4.5) * k
    x, y = lerp(lerp(bx, rx, u1), qx, u2), lerp(lerp(by, ry, u1), qy, u2)
    # the mirror's loop: speed below zero, the egg
    mx, my = far(8 + 1.75 * s_, 1.5 - 1.5 * speed(s_))
    EX, EY = cubic(s_, -1.0)
    ex, ey = lerp(mx, PX(EX), u2), lerp(my, PY(EY), u2)
    if u3 > 0:
        tx, ty, tz = on_torus(np.interp(CPH, *lap()), 0.0, t, B)
        kx, ky, kz = on_torus(np.interp(CPH, *lap()) + 0.5, 0.5, t, B)
        x, y, ex, ey = lerp(x, tx, u3), lerp(y, ty, u3), lerp(ex, kx, u3), lerp(ey, ky, u3)
    if u3 == 0 and u2 > 0:                                                    # what is far outside the picture stays out of it while the curve is redrawn
        x = np.where(np.abs(s_) < 2.4, x, np.nan)
    if u3 < 1:
        sel = CPH >= 0
        frame = lambda x, y: (np.where((x > -1) & (x < 17) & (y > -1) & (y < 10), x, np.nan), y)
        fx, fy = frame(x, y)
        glow(ax, fx[sel], fy[sel], mix(THIS, BLUE, old), a, lw=3.6 - 0.6 * near, r=3 - int(2 * near), zorder=5)
        glow(ax, fx[~sel], fy[~sel], NEXT, a, lw=3.6 - 0.6 * near, r=3 - int(2 * near), zorder=5)
        gx, gy = frame(ex, ey)
        glow(ax, gx, gy, mix(OTHER, BLUE, old), a * at(t, c_run + 1.4, 0.5), lw=3.2 + 0.4 * old, zorder=4.5)
    part_one(ax, t, B, a * (1 - at(t, c_bang - 0.35, 0.4)), PX, PY)
    # the axes of the first plot
    g = a * u1 * (1 - u2)
    if g > 0:
        ax.plot([2.2, 13.8], [1.5, 1.5], color=GREY, lw=2, alpha=g, zorder=3)
        lab(ax, 13.9, 1.12, 'size', g, GREY, 26)
        ax.plot([8, 8], [1.5, 7.6], color=GREY, lw=2, alpha=g, zorder=3)
        lab(ax, 8.0, 7.95, 'speed', g, GREY, 26)
    # the chord through the Bang
    now = lerp(0.705, 0.75, 0.5 + 0.5 * math.sin(1.1 * (t - c_line)))
    P, N = np.array(cubic(now)), np.array(cubic(-1 / now))
    pg = lambda q: (PX(q[0]), PY(q[1]))
    b = (PX(2 - K), PY(0))
    run_ = a * ease((u2 - 0.93) / 0.07) * (1 - at(t, c_roll - 0.05, 0.5))
    bang = run_ * at(t, c_bang - 0.1, 0.4)
    ax.plot([0.4, 15.6], [4.5, 4.5], color=DIM, lw=1.4, alpha=0.8 * run_, zorder=2)
    glowdot(ax, *b, RED, bang, ms=15, zorder=9)
    lab(ax, b[0] - 0.65, b[1] + 0.55, 'Bang', bang * (1 - at(t, c_roll - 0.15, 0.4)), RED, 28)
    if run_ > 0:
        p, n = pg(P), pg(N)
        m = (n[0], 9.0 - n[1])                                             # the third point of the line, before the flip
        glowdot(ax, *p, THIS, run_ * at(t, c_bang + 0.5, 0.5), ms=15, zorder=10)
        lab(ax, p[0] - 0.1, p[1] + 0.55, 'now', run_ * at(t, c_line - 0.1, 0.4), THIS, 28)
        l = at(t, c_line + 0.2, 1.3)
        if l > 0:
            d = np.array([m[0] - b[0], m[1] - b[1]])
            q0, q1 = np.array(b) - 0.55 * d, np.array(b) + 1.18 * d
            ax.plot([q0[0], lerp(q0[0], q1[0], l)], [q0[1], lerp(q0[1], q1[1], l)], color=WHITE, lw=3.0, alpha=run_, zorder=6)
            glowdot(ax, *m, WHITE, run_ * ease((l - 0.8) / 0.2), ms=11, r=2, zorder=8)
        f = at(t, c_flip - 0.15, 0.8)
        if f > 0:
            ax.plot([m[0], m[0]], [m[1], lerp(m[1], n[1], f)], color=NEXT, lw=2.8, ls=(0, (4, 3)), alpha=run_, zorder=6)
            glowdot(ax, n[0], lerp(m[1], n[1], f), NEXT, run_, ms=15, zorder=10)
            lab(ax, n[0] - 0.4, 3.35, 'the same moment,\nnext aeon', run_ * at(t, c_same - 0.1, 0.5) * (1 - at(t, B.s(7) - 0.1, 0.4)), NEXT, 26, ha='right')
        # and once more: from there through the Bang, and flip
        w = at(t, B.s(7) + 0.1, 0.9)
        if w > 0:
            k = (p[0], 9.0 - p[1])
            d = np.array([k[0] - b[0], k[1] - b[1]])
            ax.plot([n[0], lerp(n[0], k[0], w)], [n[1], lerp(n[1], k[1], w)], color=NEXT, lw=3.0, alpha=run_, zorder=6)
            f = at(t, c_home - 0.35, 0.7)
            ax.plot([k[0], k[0]], [k[1], lerp(k[1], p[1], f)], color=THIS, lw=2.8, ls=(0, (4, 3)), alpha=run_ * (f > 0), zorder=6)
            glowdot(ax, k[0], lerp(k[1], p[1], f), THIS, run_ * at(t, B.s(7) + 0.8, 0.3), ms=15, zorder=10)
    torus(ax, t, B, a * at(t, c_roll + 1.25, 0.9), c_pen, c_tur, c_mir, lines=float(u3 >= 1))


@lru_cache(maxsize=1)
def lap():
    """The angle from the foot against the share of the loop run by light's clock, the Bang at one half (the point at infinity is the start)."""
    ph, e, T = run()
    return np.concatenate([-ph[::-1][4000:], ph[1:4001]]), np.concatenate([0.5 - e[::-1][4000:] / (2 * T), 0.5 + e[1:4001] / (2 * T)])


SHAPE = agm(2.0, math.sqrt(M2 - S2)) / agm(2.0, math.sqrt(S2))          # short way round over long way round, K'/K = 0.726
RT = math.sqrt(1 + 1 / SHAPE ** 2)                                                      # big radius over small radius of the torus of that shape


@lru_cache(maxsize=1)
def tube():
    """The angle round the tube against the share of the short way, measured so that the torus has the flat torus's shape."""
    ps = np.linspace(-math.pi, math.pi, 4001)
    f = 1 / (RT + np.cos(ps))
    s = np.concatenate([[0], np.cumsum(0.5 * (f[1:] + f[:-1]))])
    return s / s[-1] - 0.5, ps


TV0 = 0.10                                                                             # the world's loop runs a little above the outer rim


def torus_frame(t, B):
    return Scene3(rot3(0.0, 0.82), CX, 4.45, 1.0)


def torus_xyz(u, v):
    s, ps = tube()
    v = (np.asarray(v, float) + TV0 + 0.5) % 1.0 - 0.5
    q = np.interp(v, s, ps)
    r = 4.35 / (RT + 1)
    A = 2 * math.pi * np.asarray(u, float) - math.pi / 2 + 0.35 + math.pi
    rr = r * (RT + np.cos(q))
    return np.stack(np.broadcast_arrays(rr * np.cos(A), r * np.sin(q), -rr * np.sin(A)), -1), np.stack(np.broadcast_arrays(np.cos(q) * np.cos(A), np.sin(q), -np.cos(q) * np.sin(A)), -1)


def on_torus(u, v, t, B):
    S = torus_frame(t, B)
    P, n = torus_xyz(u, v)
    p = S.project(P)
    return p[..., 0], p[..., 1], (n @ S.R.T)[..., 2]


def torus(ax, t, B, a, c_pen, c_tur, c_mir, lines=1.0):
    if a <= 0:
        return
    S = torus_frame(t, B)
    U, V = np.meshgrid(np.linspace(0, 1, 97), np.linspace(-0.5, 0.5, 37), indexing='ij')
    P, _ = torus_xyz(U, V)
    chk = (np.floor(U[:-1, :-1] * 16 + 1e-6).astype(int) + np.floor((V[:-1, :-1] + 0.5) * 12 + 1e-6).astype(int)) % 2
    col = np.where(chk[..., None] == 1, rgb('#33506f')[None, None], rgb('#1d3047')[None, None])
    S.surface(P[..., 0], P[..., 1], P[..., 2], BLUE, a=0.99, colors=col, spec=0.25, ambient=0.5)
    S.draw(ax, a * 0.92, zorder=3)

    def line(u, v, color, al, lw=4.0):
        x, y, f = on_torus(u, v, t, B)
        for m, k in ((f >= 0, 1.0), (f < 0, 0.30)):
            glow(ax, np.where(m, x, np.nan), np.where(m, y, np.nan), color, al * k, lw=lw, r=2, zorder=5 if k == 1 else 4.8)
    w = np.linspace(0, 0.5, 120)
    line(0.5 + w, 0 * w, THIS, a * lines)
    line(w, 0 * w, NEXT, a * lines)
    line(2 * w, 0 * w + 0.5, OTHER, a * lines, lw=3.6)

    def bead(u, v, color, al, ms=16):
        x, y, f = on_torus(np.array(u), np.array(v), t, B)
        glowdot(ax, float(x), float(y), color, al * (1.0 if f >= 0 else 0.45), ms=ms, zorder=10)
        return float(x), float(y)
    c_two = cue(B, 7, 'is two loops') - 0.1                                       # each loop is shown by a light that runs round it
    f = a * lines * at(t, c_two, 0.3) * (1 - at(t, c_pen - 0.5, 0.4))
    if f > 0:
        go = 0.42 * (t - c_two)
        bead(0.5 + go, 0.0, WHITE, f, ms=13)
        bead(go, 0.5, WHITE, f, ms=13)
    x, y = bead(0.5, 0.0, RED, a * lines, ms=12)
    lab(ax, x + 0.0, y - 0.55, 'Bang', a * lines * (1 - at(t, c_pen - 0.2, 0.4)), RED, 26)
    go = max(0.0, t - c_tur - 1.7)
    u0 = 0.60 + 0.035 * (go - 1 + math.exp(-go))                                          # then all three moments go on together
    s1, s2 = at(t, c_pen + 0.2, 1.5), at(t, c_tur + 0.1, 1.5)
    q = np.linspace(0, 1, 100)
    if s1 > 0:
        line(u0 + 0.5 * s1 * q, 0 * q, WHITE, 0.85 * a, lw=2.2)
        x, y = bead(u0 + 0.5 * s1, 0.0, NEXT, a)
        lab(ax, 1.0, 7.9, "Penrose: half way\nround the loop", a * at(t, c_pen + 0.2), NEXT, 26, ha='left')
    if s2 > 0:
        line(u0 + 0.5 * s2 * q, 0.5 * s2 * q, OTHER, 0.95 * a, lw=2.6)
        bead(u0 + 0.5 * s2, 0.5 * s2, OTHER, a)
        lab(ax, 15.0, 7.9, "Turok: across to\nthe mirror's loop", a * at(t, c_tur + 0.2), OTHER, 26, ha='right')
    bead(u0, 0.0, THIS, a * at(t, c_pen - 0.6, 0.5))


# ========================================================================================================= beats 8 to 10: the outline

SC = R / 2.0                                                                           # the fastest, 2, reaches the ball


def curve_of(ph, r, turn=0.0):
    """Points at the distances r in the directions ph from the foot, on the page, turned by `turn`."""
    q = ph + turn
    return CX + SC * r * np.sin(q), CY - SC * r * np.cos(q)


def squeezed(u):
    """The outline on Gauss's way: at u = 0, 1, 2 it has made u steps. Between them the shape goes over evenly and its size keeps the total."""
    a, b = 2.0, math.sqrt(M2 - S2)
    m = agm(a, b)
    ks = [a / b]
    for _ in range(3):
        a, b = (a + b) / 2, math.sqrt(a * b)
        ks.append(a / b)
    k = math.exp(np.interp(u, range(4), np.log(ks)))
    s = m / agm(k, 1.0)
    return s * k, s                                                                    # longest (up), shortest (across)


def outline(ax, t, B):
    c_draw, c_dist, c_turn, c_same, c_law, c_dust, c_isnt, c_fade, c_nob = (cue(B, 8, f) for f in (
        'how fast', 'as a distance', 'Turn the outline', "it's the same", 'the next aeon', 'Add one grain', "and it isn't", 'So all mass', 'nobody knows'))
    c_fin, c_one, c_long, c_avg, c_over, c_round, c_never, c_circ = (cue(B, 9, f) for f in (
        "By light's", 'at size one', 'How long', 'Average the', 'over and over', 'The outline', 'its total', "soon it's"))
    c_seen = cue(B, 10, 'And that outline')
    if t < B.s(8) - 0.1 or t > c_seen + 1.6:
        return
    a = at(t, B.s(8), 0.9)
    ba = a * (1 - at(t, c_seen + 0.1, 0.9))
    ball(ax, ba, view=np.eye(3) @ rot3(lerp(-0.30, 0.0, a), lerp(0.22, 0.0, a)), grid=0.0, dots=0.35)
    q = np.linspace(0, 2 * math.pi, 361)
    ring = ba * (1 - 0.5 * at(t, c_dist, 0.8))
    ax.plot(CX + R * np.sin(q[:181]), CY - R * np.cos(q[:181]), color=THIS, lw=3, alpha=ring, zorder=4)
    ax.plot(CX + R * np.sin(q[180:]), CY - R * np.cos(q[180:]), color=NEXT, lw=3, alpha=ring, zorder=4)
    # the world runs round, and its speed is laid off from the middle
    T0, T1 = c_draw - 0.3, c_turn - 0.15
    eta = 2 * np.clip((t - T0) / (T1 - T0), 0, 1)
    p = angle(min(eta, 1.99999))
    mu = 0.5 * at(t, c_dust, 1.0) * (1 - at(t, c_fade + 0.2, 1.3))
    drawn = q[q <= p + 1e-9] if eta < 2 else q
    x, y = curve_of(drawn, rho(drawn, mu))
    main = a * (1 - 0.72 * at(t, c_avg - 0.2, 0.6) * (1 - at(t, c_seen - 0.2, 0.6)))
    col = mix(WHITE, PURPLE, at(t, c_seen - 0.1, 0.8))
    if t < c_seen + 0.2:
        if len(x) > 1:
            glow(ax, x, y, col, main, lw=3.8, zorder=7)
        if mu == 0 and eta >= 2:
            ax.fill(x, y, color=col, alpha=0.07 * main, lw=0, zorder=3.5)
    if 0 < eta < 2:
        r = float(rho(np.array(p)))
        x1, y1 = curve_of(np.array(p), r)
        ax.plot([CX, float(x1)], [CY, float(y1)], color=WHITE, lw=3.0, alpha=a, zorder=8)
        glowdot(ax, CX + R * math.sin(p), CY - R * math.cos(p), WHITE, a, ms=14, zorder=9)
        lab(ax, 1.0, 4.4, 'far out: fast\nclose in: slow', a * at(t, c_dist - 0.1, 0.5), WHITE, 26, ha='left')
    # the half-turn: a copy goes round and lies on it
    h = at(t, c_turn - 0.05, c_same + 0.1 - c_turn)
    cp = a * at(t, c_turn - 0.3, 0.3) * (1 - at(t, c_fin - 0.2, 0.5))
    if cp > 0:
        x, y = curve_of(q, rho(q, mu), math.pi * h)
        ax.plot(x, y, color=NEXT, lw=3.4, ls=(0, (5, 4)), alpha=cp, zorder=8)
        lab(ax, 1.0, 4.4, 'the next aeon:\nthe same law', cp * at(t, c_law - 0.1, 0.5) * (1 - at(t, c_dust - 0.1, 0.4)), NEXT, 26, ha='left')
    if mu > 0:
        r0, r1 = rho(q, mu), rho(q + math.pi, mu)
        hi, lo = np.maximum(r0, r1), np.minimum(r0, r1)
        X0, Y0 = curve_of(q, hi)
        X1, Y1 = curve_of(q[::-1], lo[::-1])
        ax.fill(np.concatenate([X0, X1]), np.concatenate([Y0, Y1]), color=RED, alpha=0.35 * a * mu / 0.5, lw=0, zorder=6)
        lab(ax, 1.0, 4.4, 'dust, enlarged:\nno match', a * at(t, c_isnt - 0.1, 0.4) * (1 - at(t, c_fade - 0.1, 0.4)), RED, 26, ha='left')
    dz = a * at(t, c_dust - 0.2, 0.4) * (1 - at(t, c_fade + 0.3, 1.2))
    if dz > 0:
        g = np.random.default_rng(8)
        w, z = g.uniform(0, 2 * math.pi, 46), np.sqrt(g.uniform(0, 1, 46)) * 0.95 * R
        ax.scatter(CX + z * np.cos(w + 0.12 * t), CY + z * np.sin(w + 0.12 * t), s=20, color='#c9a27a', alpha=0.9 * dz, lw=0, zorder=5)
    lab(ax, 1.0, 4.4, 'does all mass fade?\nnot known', a * at(t, c_nob - 0.1, 0.4) * (1 - at(t, c_fin - 0.2, 0.4)), RED, 26, ha='left')
    # light's clock: ticks at equal times; the upper half repeats the lower
    tk = a * at(t, c_fin, 0.6) * (1 - at(t, c_avg - 0.5, 0.6))
    if tk > 0:
        e = np.clip((t - c_fin - 0.3) / (c_one + 0.9 - c_fin - 0.3), 0, 1)
        flip = ease((t - c_one - 0.9) / 1.6)                                    # the lower half, ticks and all, swings up onto the upper
        if flip > 0:
            w = np.linspace(0, math.pi / 2, 60)
            c = math.cos(math.pi * flip)
            glow(ax, CX + R * np.sin(w), CY - R * np.cos(w) * c, YELLOW, tk, lw=4.0, r=2, zorder=9)
            for j in range(8):
                f = angle(j / 16)
                ax.plot([CX + (R + 0.10) * math.sin(f), CX + (R + 0.42) * math.sin(f)], [CY - (R + 0.10) * math.cos(f) * c, CY - (R + 0.42) * math.cos(f) * c], color=YELLOW, lw=3.4, alpha=tk, zorder=9)
        n = 16
        for j in range(n + 1):
            f = angle(j / n)
            on = 1.0 if j / n <= e + 1e-9 else 0.0
            ax.plot([CX + (R + 0.10) * math.sin(f), CX + (R + 0.42) * math.sin(f)], [CY - (R + 0.10) * math.cos(f), CY - (R + 0.42) * math.cos(f)],
                    color=YELLOW if j == n // 2 else THIS, lw=4.4 if j == n // 2 else 3.0, alpha=tk * (0.25 + 0.75 * on), zorder=8)
        f = angle(min(e, 0.99999))
        glowdot(ax, CX + R * math.sin(f), CY - R * math.cos(f), WHITE, tk, ms=14, zorder=9)
        lab(ax, CX + R + 0.62, CY, 'size one: half time', tk * at(t, c_one - 0.1, 0.4), YELLOW, 26, ha='left')
        lab(ax, CX + 1.3, CY + R + 0.35, 'the end', tk * at(t, c_long - 0.6, 0.4), THIS, 24, ha='left')
        lab(ax, CX + 2.35, 1.1, 'Bang', tk, RED, 24, ha='left')
    # Gauss: rounder and rounder, the total the same
    gs = a * at(t, c_avg - 0.2, 0.4) * (1 - at(t, c_seen - 0.2, 0.6))
    if gs > 0:
        u = at(t, c_avg + 1.5, 1.7) + at(t, c_over + 0.3, 1.5) + at(t, c_round + 0.3, 1.0)
        lo_, sh_ = squeezed(u)
        r = np.sqrt((sh_ * np.sin(q)) ** 2 + (lo_ * np.cos(q)) ** 2)
        x, y = curve_of(q, r)
        glow(ax, x, y, YELLOW, gs, lw=4.0, zorder=8)
        for (dx, dy), l, c in (((0, 1), lo_, GOLD), ((0, -1), lo_, GOLD), ((1, 0), sh_, BLUE), ((-1, 0), sh_, BLUE)):
            ax.plot([CX, CX + SC * l * dx], [CY, CY + SC * l * dy], color=c, lw=4.6, alpha=gs, zorder=7.5, solid_capstyle='round')
        lab(ax, CX - 0.2, CY + 1.75, 'longest', gs * (1 - at(t, c_over + 0.4, 0.6)), GOLD, 24, ha='right')
        lab(ax, CX + 0.2, CY - 0.36, 'shortest', gs * (1 - at(t, c_over + 0.4, 0.6)), BLUE, 24, ha='left')
        # the time added up on it: a runner goes from the foot to the top, again and again, and always needs the whole bar
        go = ((t - c_avg) % 2.1) / 1.8
        k = max(2, int(round(181 * min(1.0, go))))
        w = q[:k]
        gauge(ax, gs, [(float(np.trapezoid(1 / r[:k], w)), YELLOW, 'one aeon')])
        x, y = curve_of(w[-1], r[k - 1])
        glowdot(ax, float(x), float(y), WHITE, gs, ms=13, zorder=9)


T_AEON = math.pi / agm(2.0, math.sqrt(M2 - S2))
GX, GW = 12.05, 2.8                                                                     # the gauges: a full aeon is GW wide


def gauge(ax, a, bars, y=2.2):
    """Bars of time: a full aeon by light's clock is the length of the frame."""
    if a <= 0:
        return
    for k, (v, col, name) in enumerate(bars):
        yy = y - 0.95 * k
        ax.add_patch(mp.Rectangle((GX, yy), GW, 0.34, fc='none', ec=GREY, lw=1.6, alpha=a, zorder=8))
        ax.add_patch(mp.Rectangle((GX, yy), GW * v / T_AEON, 0.34, fc=col, lw=0, alpha=0.95 * a, zorder=8))
        lab(ax, GX, yy + 0.6, name, a, col, 24, ha='left')


def shell_line(th):
    """The shell's outline as the picture of the hole draws it (mass one, spin 0.9): Kerr's r at the angle th from the axis, seen from the side."""
    r = 1 + np.sqrt(np.maximum(0, 1 - SPIN ** 2 * np.cos(th) ** 2))
    return CX + 1.75 * np.sqrt(r * r + SPIN ** 2) * np.sin(th), CY + 1.75 * r * np.cos(th) * math.cos(0.36)


def stand(th, r_):
    """The place on the page of Kerr's r (mass one) at the angle th from the axis, on the cut through the axis that faces us."""
    return CX + 1.75 * np.sqrt(r_ * r_ + SPIN ** 2) * np.sin(th), CY + 1.75 * r_ * np.cos(th) * math.cos(0.36)


def the_hole(ax, t, B, end):
    c_that, c_side, c_high, c_hole, c_mid, c_add, c_or, c_same = (cue(B, 10, f) for f in (
        'And that outline', 'Turn it on', 'how high', 'spinning black', 'above midway', 'Add up', 'or one over', "it's the same"))
    c_not = cue(B, 11, 'Not the same')
    if t < c_that - 0.1:
        return
    if t > end - 0.65:
        hole(ax, t - end)
        return
    q = np.linspace(0, 2 * math.pi, 361)
    th = 1.5 * math.pi - q                                                              # the same direction on the page, counted from the hole's axis
    qt = at(t, c_side - 0.05, 1.3)
    x, y = curve_of(q, rho(q), -math.pi / 2 * qt)
    # the heights are drawn as sticks from the middle; then the middle opens into the line midway between the horizons, and every stick stands on it
    up = at(t, c_mid - 0.1, 1.5)
    X, Y = shell_line(th)
    bx, by = stand(th, 1.0)
    x, y = lerp(x, X, up), lerp(y, Y, up)
    bx, by = lerp(CX, bx, up), lerp(CY, by, up)
    line = (1 - at(t, B.s(12) - 0.2, 0.8)) * at(t, c_that - 0.1, 0.4)
    h = at(t, c_hole - 0.2, 1.0)
    if h > 0:
        hole(ax, t - end, a=h * lerp(0.30, 1.0, at(t, c_mid + 1.2, 0.9)))
    st = line * at(t, c_high - 0.3, 0.6) * (1 - at(t, c_add - 0.1, 0.6))
    for k in range(0, 360, 12):
        ax.plot([bx[k], x[k]], [by[k], y[k]], color=WHITE, lw=2.4, alpha=0.85 * st, zorder=11, solid_capstyle='round')
    glow(ax, x, y, PURPLE, line, lw=4.2, zorder=12)
    ln = line * at(t, c_mid - 0.1, 0.4)
    ax.plot(bx, by, color=WHITE, lw=2.4, ls=(0, (4, 3)), alpha=0.95 * ln, zorder=11)
    lab(ax, 0.8, 1.65, 'dashed: midway\nbetween the horizons', ln * (1 - at(t, c_same - 0.35, 0.3)), WHITE, 24, ha='left')
    lab(ax, 0.8, 7.7, "white: the shell's height", line * at(t, c_high - 0.1, 0.4) * (1 - at(t, c_same - 0.35, 0.3)), WHITE, 24, ha='left')
    # just inside the shell, and outside the outer horizon: where the energy is
    ins = at(t, cue(B, 12, 'just inside') - 0.1, 0.5) * (1 - at(t, end - 1.7, 0.9))
    if ins > 0:
        X, Y = shell_line(q)
        hx, hy = stand(q, 1 + math.sqrt(1 - SPIN ** 2))
        ax.fill(np.concatenate([X, hx[::-1]]), np.concatenate([Y, hy[::-1]]), color='#c79be0', alpha=(0.42 + 0.14 * math.sin(4 * (t - B.s(12)))) * ins, lw=0, zorder=9)
    # two sums side by side: the aeon by light's clock, and one over the height of the shell, from pole to pole
    g = at(t, c_add - 0.3, 0.6) * (1 - at(t, B.s(12) - 0.1, 0.7))
    if g > 0:
        t1, t2 = c_same - 0.1, c_same - 0.1
        e = np.clip((t - c_add - 0.1) / (t1 - c_add - 0.1), 0, 1)
        w = np.clip((t - c_or - 0.1) / (t2 - c_or - 0.1), 0, 1)
        th = math.pi * w
        v = np.linspace(0, th, 400)
        part = float(np.trapezoid(1 / (2 * np.sqrt(1 - SPIN ** 2 * np.cos(v) ** 2)), v)) if w > 0 else 0.0
        gauge(ax, g, [(e * T_AEON, GOLD, 'one aeon'), (part, PURPLE, 'one over the height')], y=1.9)
        if 0 < w < 1:                                                      # the one height being counted
            (x0, y0), (x1, y1) = stand(th, 1.0), stand(th, 1 + math.sqrt(1 - SPIN ** 2 * math.cos(th) ** 2))
            ax.plot([x0, x1], [y0, y1], color=WHITE, lw=5.5, alpha=g, zorder=13, solid_capstyle='round')
            glowdot(ax, x1, y1, WHITE, g, ms=11, r=2, zorder=13)
        ok = at(t, c_same - 0.05, 0.4) * g
        lab(ax, 1.0, 1.9, 'the same number', ok, WHITE, 28, ha='left')
        lab(ax, 1.0, 1.35, 'not the same place', at(t, c_not - 0.05, 0.4) * g, GREY, 26, ha='left')


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig, 8, 4.5, 9)
    end = B.e(len(BEATS) - 1) + TAIL
    if t < cue(B, 1, 'Only light') + 1.7:
        last_stars(ax, t, B)
    if B.s(1) < t < B.s(2) + 0.7:
        only_light(ax, t, B)
    if B.s(2) - 0.2 < t < cue(B, 3, 'lay every') + 2.0:
        pipe(ax, t, B)
    if B.s(3) < t < B.s(7):
        sizes(ax, t, B)
    if B.s(6) < t < B.s(8) + 1.0:
        loops(ax, t, B)
    if t > B.s(8) - 0.1:
        outline(ax, t, B)
    if t > B.s(10):
        the_hole(ax, t, B, end)
