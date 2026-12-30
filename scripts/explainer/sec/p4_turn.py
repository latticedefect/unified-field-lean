"""Zoom and turn: the one motion under everything so far. An observer who speeds up sees the stars gather ahead, one who turns sees them go round; on a
flat floor under the sky both are multiplication by one complex number. A quarter turn of that number makes a turn out of a zoom, and a circle of time
out of a rocket's hyperbola: the Wick rotation. The step at a prime is the same picture: its even state is a zoom, the others only turn, and the gap is
the space between their shadows.

The viewer should come away knowing why a ball that rushes past still looks round (a circle's shadow is a circle, and speed only shrinks the floor), what
the Wick rotation is as geometry (one surface, two cuts), and why there is a gap at all (a zoom's shadow falls past one, a turn's short of it).

Claims (T = theorem of the tree, C = classical, N = computed here; all paths under Vendor/Whole/):
- a change of observer moves the point w of the sky to (aw + b)/(cw + d) -> T Dec25/PenroseSky/Sky.lean:165 sky_moebius; speeding up along the axis by the
  rapidity e and turning about it by f is w -> e^(e + i f) w -> T :287 boost_event, :280 boost_sky. The pole drawn is the point ahead and the picture's
  coordinate is one over the conjugate of the file's, so it goes to e^(-e + i f) times itself: the shadows shrink toward the pole and turn the same way
- (at "its outline" the sky comes round by 0.489 and tips by 0.388, so that the outline's middle faces us and the circle is seen as a circle -> N)
- the outline of a ball in motion is a circle on the sky: every Lorentz map takes circles to circles -> T :207 ball_stays_round (Penrose, 1959; J. Terrell the
  same year, C). That what an eye sees is this map, light travel time included, is Penrose's argument -> C, not in the tree (the file says so). The small ball
  beside the sky is squeezed by 1/cosh of the same rapidity -> C
- the reason given: the shadow from the point behind (stereographic projection) takes circles to circles, and speeding up only multiplies the floor by a number
  -> C for the projection, T boost_sky for the number; `direction` (:172) is this projection. The Lean proof goes by another road: a circle is the light at
  right angles to one Hermitian matrix, and the map carries the matrix along
- rays, circles and spirals on the floor are the paths of the shadows, w' = -conj(z) w, for a real, an imaginary and a complex number z -> C, N (they lie on the stars' own
  streaks); the flow never runs dry because the stars
  that reach the middle are fed in again at the rim -> the drawing's choice
- multiplying the number by i makes a turn out of a zoom -> T boost_event with e = 0, or f = 0
- a rocket with a steady push runs along x^2 - t^2 = 1 and its own clock reads the rapidity -> T Dec24/GravityLaw/Bogoliubov/Rindler.lean:81 rindler_observer
- time in its imaginary direction turns that into x^2 + t^2 = 1, a circle -> C. Both are cuts of the one surface x^2 + y^2 - t^2 = 1, upright and across; the cut
  that tips over runs through two straight lines, which are light rays, half way -> C, N. Only the first and the last cut are the two equations; the ones between belong to
  the surface
- a straight line from the far point of the circle meets the path at the rapidity u and the circle at the angle gd(u): the half-angle's tangent is tanh(u/2) -> T
  Nov17/YmGapNewer/WickAngle.lean tan_half_gd; the angle grows with u and stays under a quarter turn -> T gd_strictMono, gd_mem; its cosine is 1/cosh u -> T
  cos_gd, and that is the rate of the moving clock, sqrt(1 - v^2) -> T Dec13/BoostRotation/BoostRotation.lean:103 sech_rapidity_eq. This real match of speeds with
  angles is not the Wick rotation itself, which leaves the number alone and changes what it multiplies, and it never closes: the voice says "you can also match them",
  and gives the circle of time to the quarter turn
- the step at a prime q: the even state has the number q + 1 = 2 root q cosh(half log q) -> T :84 vacuum_eq, and is root q times the trace of a boost of the sky by
  log q -> T Sky.lean:361 vacuum_sky. A state inside the edge has the number 2 root q cos f -> T :123 angle_of_ramanujan, the trace of a turn by 2 f -> T Sky.lean:373
  ramanujan_iff_sky_turns. The gap is 2 root q (cosh - cos) -> T :158 gap_eq, and never nothing, since cosh > 1 >= cos -> T :119 one_lt_cosh_rapidity, :168 gap_pos
- the marks are the network of p3_gap: the 26 supersingular curves in characteristic 313, steps at five; its eigenvalues are computed in `prepare` -> N: 6 and
  25 others between -3.7185 and 4.219, all inside 2 root 5 = 4.472, as at every prime level -> T Dec23/FltInputs/EveryLevel.lean:21 ramanujan_every_level. The even
  state stands at 6/4.472 = 1.342, the next at 0.943
- on the sky the even state zooms by five at each step; the state shown (number 2.0377, angle 62.9 degrees) turns by twice that angle, which carries the lower hand of the
  dial to the upper one -> T vacuum_sky, ramanujan_iff_sky_turns, N. For the notes of the billiard, that they only turn the sky is Ramanujan-Petersson, open ->
  :397 rp_iff_sky_turns; the voice says "inside the edge"
- time on the circle comes back -> T Dec25/HoleComplexTime/ComplexTime.lean heat_shift_iff. That this is warmth is the next chapter
New in Part IV.
27 December: the spiral is also named as the motion of the claimed collapse of water (Part I, whose picture it is: `p1_fluids.arms_rgb`; a claim, said on screen, drawn from its reported symmetry only).
"""
from engine import cue as word_at
from kit import *
import matplotlib.patheffects as pe
import p4_join as J
from sec.p1_fluids import arms_rgb

TITLE = 'Zoom and turn'
BEATS = [
    "What's the one motion under everything so far? Look up. Here's the whole sky as a ball. You're at the centre, and every star is a direction.",
    ("Speed up, and the stars crowd toward the point ahead. Turn instead, and they circle round it.", 0.5),
    ("Now let a ball rush past. Speed squeezes its length, so it ought to look flattened. But in nineteen fifty-nine, Roger Penrose saw that its outline "
     "stays perfectly round.", 0.6),
    ("Here's why. Put a lamp at the point behind you, and let every star cast a shadow on a flat floor. The ball's outline is a circle, and it casts a "
     "circle. Speeding up only shrinks the floor, and a shrunken circle is still a circle.", 0.5),
    ("So on the floor, the motion is a single complex number. Push its real part, and the sky zooms. Push its imaginary part, and it turns. Push both, and every "
     "star runs along a spiral. The claimed collapse of water moves like that too: smaller at every beat, and turned.", 0.7),
    ("Then a quarter turn of that number makes a turn out of a zoom. What would that do to time? Take a rocket that never stops pushing. Its path through space "
     "and time is a hyperbola. Tip its time a quarter turn, into the imaginary direction, and the path closes into a circle. That's the Wick rotation.", 0.6),
    ("You can also match them, speed by speed. A straight line from the far side meets the path once, and the circle once. The faster the rocket, the wider the "
     "angle, up to a quarter turn, for light. And the angle's shadow is the pace of the rocket's clock: the shorter, the slower.", 0.5),
    ("Now back to a step at a prime. Its even state is a zoom, so its shadow falls past one. Every other state inside the edge is a turn, and its shadow falls "
     "short. They can never meet, and the space between them is the gap.", 0.7),
    ("Read on the sky, the even state zooms, step after step. The others, as long as they stay inside the edge, only turn it, from one hand of the dial to the other.", 0.7),
    ("Give time its quarter turn, and time becomes a circle. What is it like to live on a circle of time? Warm.", 1.3),
]


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


HALO = [pe.withStroke(linewidth=5, foreground=BG)]


def lab(ax, x, y, s, a, color=WHITE, size=24, ha='center', va='center', z=30, **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va=va, zorder=z, path_effects=HALO, **kw)


def trail(ax, x, y, color, a, lw=5.0, zorder=6):
    """A line that fades toward its start. (kit.grad_line sets one alpha for the whole line, which undoes the fading.)"""
    if a <= 0 or len(x) < 2:
        return
    P = np.column_stack([x, y])
    k = len(P) - 1
    c = np.column_stack([np.broadcast_to(rgb(color), (k, 3)), a * np.linspace(0, 1, k)])
    ax.add_collection(LineCollection(np.stack([P[:-1], P[1:]], 1), colors=c, linewidths=lw, zorder=zorder, capstyle='butt'))


# ============================================================================================================== numbers

Q = 5.0
SQ = math.sqrt(Q)
ETA = 0.5 * math.log(Q)                                       # the even state's rapidity: cosh = 6 / (2 root 5)
TILT = 0.42


def prepare(work):
    path = data_path(work, 'p4_turn.npz')
    if os.path.exists(path):
        return
    from sage.all import BrandtModule
    T = np.array([[int(x) for x in r] for r in BrandtModule(313).hecke_matrix(5).rows()], float)
    assert np.allclose(T, T.T) and np.allclose(T.sum(1), 6)
    ev = np.linalg.eigvalsh(T)
    assert np.abs(ev[:-1]).max() < 2 * SQ and abs(ev[-1] - 6) < 1e-9
    # the outline of the ball, moved: still one plane section of the sphere (a circle)
    P = moved_ring(1.2)[0]
    u, s, vt = np.linalg.svd(P - P.mean(0))
    print('p4_turn: even', ev[-1], 'others', ev[0], ev[-2], 'shadows', ev[-1] / (2 * SQ), ev[-2] / (2 * SQ), 'state', ev[19], math.degrees(math.acos(ev[19] / (2 * SQ))),
          '| ring out of its plane by', s[2] / s[0], 'and out of round by', np.ptp(np.linalg.norm(P - centre_of(P), axis=1)), flush=True)
    np.savez(path, ev=ev)


@lru_cache(maxsize=1)
def states():
    """The angles of the 25 states of the network that are not the even one."""
    ev = np.load(data_path(workdir(), 'p4_turn.npz'))['ev']
    return np.arccos(ev[:-1] / (2 * SQ))


# ================================================================================================================ the ball

def turned(V, beta, cx, cy, R):
    """Points of the sky's own space (x right, y the pole, z) on the page: the ball tipped by beta, as in p4_join.on_sky. Returns x, y, depth."""
    V = np.asarray(V, float)
    c, s = math.cos(beta), math.sin(beta)
    return cx + R * V[..., 0], cy + R * (V[..., 1] * c - V[..., 2] * s), V[..., 1] * s + V[..., 2] * c


def vec(th, ph):
    return np.stack([np.sin(th) * np.cos(ph), np.cos(th), np.sin(th) * np.sin(ph)], -1)


def floor_of(th, ph):
    """The shadow on the floor that touches the ball at its pole, from a lamp at the other pole."""
    r = 2 * np.tan(np.asarray(th) / 2)
    return np.stack([r * np.cos(ph), np.ones_like(r), r * np.sin(ph)], -1)


BALL = (math.radians(100), math.radians(62), math.radians(27))        # the outline of the ball that rushes past: its middle on the sky and its size


def moved_ring(zoom, n=161, turn=0.0):
    """The outline of the ball for an observer of this rapidity: points on the sphere, and their angles."""
    th0, ph0, d = BALL
    c = vec(th0, ph0)
    u = np.cross(c, [0.0, 1.0, 0.0])
    u /= np.linalg.norm(u)
    v = np.cross(c, u)
    q = np.linspace(0, 2 * math.pi, n)
    P = math.cos(d) * c + math.sin(d) * (np.cos(q)[:, None] * u + np.sin(q)[:, None] * v)
    th, ph = np.arccos(np.clip(P[:, 1], -1, 1)), np.arctan2(P[:, 2], P[:, 0])
    th, ph = J.at_pole(th, ph, zoom, turn)
    return vec(th, ph), th, ph


def centre_of(P):
    """The centre of the circle through the points P (of a plane)."""
    a, b, c = P[0], P[50], P[100]
    A = np.stack([2 * (b - a), 2 * (c - a), np.cross(b - a, c - a)])
    return np.linalg.solve(A, [b @ b - a @ a, c @ c - a @ a, np.cross(b - a, c - a) @ a])


def split(ax, x, y, z, color, a, lw=3.2, back=0.3, zorder=6):
    """A closed curve on the ball: what is behind is fainter."""
    if a <= 0:
        return
    f = z > 0
    g = f | np.roll(f, 1) | np.roll(f, -1)
    h = ~f | np.roll(~f, 1) | np.roll(~f, -1)
    ax.plot(np.where(h, x, np.nan), np.where(h, y, np.nan), color=color, lw=lw * 0.8, alpha=a * back, zorder=zorder - 1)
    if f.any():
        glow(ax, np.where(g, x, np.nan), np.where(g, y, np.nan), color, a, lw=lw, r=2, zorder=zorder)


def streaks(ax, zoom, turn, dz, dt_, a, beta=TILT, cx=J.CX, cy=J.CY, R=3.3, color=WHITE, zorder=3.5):
    """Where the stars have just been: each one's path while the zoom went up by dz and the turn by dt_."""
    if a <= 0 or abs(dz) + abs(dt_) < 1e-3:
        return
    th, ph, m = J.stars()
    seg, col = [], []
    P = []
    for k in np.linspace(1, 0, 7):
        a1, b1 = J.at_pole(th, ph, zoom - dz * k, turn - dt_ * k)
        P.append(np.stack(J.on_sky(a1, b1, cx, cy, R, beta), -1))
    P = np.stack(P, 1)                                             # star, moment, (x, y, depth)
    for k in range(6):
        seg.append(P[:, k:k + 2, :2])
        al = np.where(P[:, k, 2] > 0, 0.75, 0.16) * (k + 1) / 6 * a * (0.35 + 0.65 * m)
        col.append(np.column_stack([np.broadcast_to(rgb(color), (len(m), 3)), al]))
    ax.add_collection(LineCollection(np.concatenate(seg), colors=np.concatenate(col), linewidths=1.9, zorder=zorder, capstyle='round'))


# ============================================================================================== beats 0 to 3: the sky, the ball, the floor

def zoom_turn(t, B):
    """How far the sky is zoomed and turned in beats 0 to 3."""
    up, tu = cue(B, 1, 'Speed up') + 0.35, cue(B, 1, 'Turn instead')
    rush = cue(B, 2, 'rush past')
    shr = cue(B, 3, 'Speeding up') + 0.25
    z = 1.35 * at(t, up, 2.6) - 1.35 * at(t, tu - 0.35, 1.5) + 1.2 * at(t, rush, 5.2) - 1.2 * at(t, cue(B, 3, 'Put a lamp') - 0.6, 1.3)
    z += 0.85 * at(t, shr, 2.6)
    w = 1.9 * at(t, tu + 0.2, B.e(1) - tu + 0.1) + ring_turn(t, B)         # while it rolls over it also comes round, so that the ball's shadow falls in front
    slow = max(0.0, min(t, up) - 0.7)
    w += 0.035 * slow * min(1.0, slow / 1.5)                           # the sky is never quite still
    return z, w


def facing(t, B):
    """We come round to look straight at the ball's outline, so that the circle is seen as one."""
    return at(t, cue(B, 2, 'its outline') - 0.2, 1.0)


def ring_turn(t, B):
    roll = at(t, B.s(3) - 0.1, 1.9)
    return 0.489 * facing(t, B) * (1 - roll) - 2.1 * roll


def first_sky(fig, t, B):
    end = B.s(4)
    if t > end + 1.6:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    z, w = zoom_turn(t, B)
    z0, w0 = zoom_turn(t - 0.45, B)
    roll = at(t, B.s(3) - 0.1, 1.9)                                   # the ball rolls over, its gold pole down, onto the floor
    up = at(t, end - 0.3, 1.5)                                        # and then we look from above
    beta = lerp(TILT + 0.388 * facing(t, B), math.pi + 0.52, roll) + (math.pi / 2 - 0.52) * up
    cx, cy, R = lerp(8.0, 8.6, roll), lerp(J.CY, 5.55, roll), lerp(3.3, 1.55, roll)
    cx, cy = lerp(cx, FX, up), lerp(cy, FY, up)
    R = lerp(R, FR / 4.0, up)
    a = 1 - at(t, end + 0.55, 0.9)
    side = at(t, cue(B, 2, 'rush past') - 0.5, 0.9) * (1 - at(t, B.s(3) - 0.25, 0.6))    # the squeezed ball beside it
    cx -= 2.0 * side
    fa = at(t, cue(B, 3, 'let every') - 0.3, 1.0) * a
    P = lambda V: turned(V, beta, cx, cy, R)
    th, ph, m = J.stars()
    th1, ph1 = J.at_pole(th, ph, z, w)
    # the floor
    if fa > 0:
        q = np.linspace(0, 2 * math.pi, 181)
        x, y, _ = P(np.stack([4 * np.cos(q), np.ones(181), 4 * np.sin(q)], -1))
        ax.add_patch(mp.Polygon(np.column_stack([x, y]), closed=True, fc='#121d30', ec=DIM, lw=1.6, alpha=fa, zorder=1))
        for r in (1, 2, 3):                                           # rulings of the floor: they shrink with it
            rr = r * math.exp(-(z if t > cue(B, 3, 'Speeding') else 0.0)) * 1.0
            x, y, _ = P(np.stack([rr * np.cos(q), np.ones(181), rr * np.sin(q)], -1))
            ax.plot(x, y, color=DIM, lw=1.2, alpha=0.55 * fa, zorder=1.2)
        S = floor_of(th1, ph1)
        rad = np.hypot(S[:, 0], S[:, 2])
        x, y, _ = P(S)
        c = np.ones((len(m), 4))
        c[:, :3] = rgb('#cfd8ea')
        c[:, 3] = np.clip((4.0 - rad) / 0.7, 0, 1) * 0.85 * fa
        ax.scatter(x, y, s=5 + 40 * m, c=c, lw=0, zorder=2)
    # the sky itself, exactly the shared picture at the start
    ball = a * (1 - at(t, end - 0.2, 0.9))
    if t < B.s(2) - 1.0:
        J.sky(ax, z, w)
        ball = 1.0
    else:
        J.sky(ax, z, w, a=ball, cx=cx, cy=cy, R=R, tilt=beta, zorder=3)
    if t < B.s(3):
        streaks(ax, z, w, z - z0, w - w0, at(t, B.s(1), 0.5), beta=beta, cx=cx, cy=cy, R=R)
    # you, at the centre, and a few lines of sight
    ya = at(t, cue(B, 0, 'Look up') + 0.2, 0.7) * (1 - at(t, B.s(1) - 0.1, 0.8))
    if ya > 0:
        g = at(t, cue(B, 0, "You're") - 0.1, 1.9)
        x, y, d = P(vec(th1, ph1))
        pick = [i for i in np.argsort(-m) if d[i] > 0.15][:9]
        for i in pick:
            ax.plot([cx, lerp(cx, x[i], g)], [cy, lerp(cy, y[i], g)], color=TEAL, lw=1.8, alpha=0.8 * ya * min(1, 4 * g), zorder=5)
            ax.plot([x[i]], [y[i]], 'o', ms=11, mfc='none', mec=TEAL, mew=1.8, alpha=ya * at(g, 0.8, 0.2), zorder=6)
        glowdot(ax, cx, cy, TEAL, ya, ms=10, zorder=6)
        lab(ax, cx, cy - 0.45, 'you', at(t, cue(B, 0, "You're") - 0.15, 0.4) * ya, TEAL, 26)
    px, py, _ = P(np.array([0.0, 1.0, 0.0]))
    aa = at(t, cue(B, 1, 'the point') - 0.2, 0.5) * (1 - at(t, B.s(2) + 0.2, 0.6))
    lab(ax, px + 0.3, py + 0.62, 'the point ahead', aa, GOLD, 24)
    # the ball that rushes past
    ra = at(t, cue(B, 2, 'let a ball') + 0.1, 0.7) * a * (1 - at(t, end - 0.2, 0.8))
    if ra > 0:
        V, thr, phr = moved_ring(z, turn=ring_turn(t, B))
        x, y, d = P(V)
        ax.add_patch(mp.Polygon(np.column_stack([x, y]), closed=True, fc=BLUE, ec='none', alpha=0.30 * ra, zorder=5))
        lit = 1 + 0.5 * at(t, cue(B, 2, 'stays perfectly') - 0.1, 0.3) * (1 - at(t, B.e(2), 0.5))
        split(ax, x, y, d, BLUE, ra, lw=3.6 * lit, back=0.75, zorder=6)
        lab(ax, 3.0, 1.05, 'as you see it: round', at(t, cue(B, 2, 'its outline') - 0.1, 0.5) * (1 - at(t, B.s(3) - 0.3, 0.5)), BLUE, 26)
    if side > 0:
        rap = z
        g = 1 / math.cosh(rap)
        bx, by = 12.9, 4.7
        S = Scene3(rot3(0.0, TILT), bx, by, 1.45)
        u, v = np.meshgrid(np.linspace(0, 2 * math.pi, 41), np.linspace(0, math.pi, 21))
        S.surface(np.cos(u) * np.sin(v), g * np.cos(v), np.sin(u) * np.sin(v), '#4f86c6', ambient=0.34)
        S.draw(ax, side, zorder=5)
        for k in range(7):                                            # the rush: streaks past it, the faster the longer
            xx = bx - 1.9 + 3.8 * k / 6
            y1 = by + 2.6 - ((2.2 * t * (0.4 + rap) + 1.31 * k) % 4.6)
            ax.plot([xx, xx], [y1, y1 + 0.35 + 0.9 * rap], color=WHITE, lw=1.6, alpha=0.35 * side * min(1, 3 * rap), zorder=4)
        lab(ax, bx, 1.05, 'at one instant: squeezed', side * at(t, cue(B, 2, 'Speed squeezes') - 0.1, 0.5), WHITE, 26)
    # the lamp, its rays, and the two circles they join
    la = at(t, cue(B, 3, 'Put a lamp') - 0.1, 0.6) * a * (1 - at(t, end - 0.4, 0.7))
    if la > 0:
        lx, ly, _ = P(np.array([0.0, -1.0, 0.0]))
        cast = at(t, cue(B, 3, 'cast a shadow') - 0.5, 1.0) * la
        S = floor_of(th1, ph1)
        rad = np.hypot(S[:, 0], S[:, 2])
        good = [i for i in np.argsort(-m) if rad[i] < 3.7][:13]
        sx, sy, _ = P(vec(th1, ph1))
        x, y, _ = P(S)
        dimmed = 1 - 0.75 * at(t, cue(B, 3, "The ball's") - 0.1, 0.6)
        for i in good:
            ax.plot([lx, lerp(lx, x[i], cast)], [ly, lerp(ly, y[i], cast)], color='#fff0b0', lw=1.4, alpha=0.6 * cast * dimmed, zorder=4.4)
            ax.plot([sx[i]], [sy[i]], 'o', ms=9, mfc='none', mec='#fff0b0', mew=1.6, alpha=cast * dimmed, zorder=6)
        ca = at(t, cue(B, 3, 'casts a circle') - 0.55, 0.8) * la
        V, thr, phr = moved_ring(z, turn=ring_turn(t, B))
        F = floor_of(thr, phr)
        x, y, _ = P(F)
        if ca > 0:
            for i in range(0, 160, 5):                                # the cone of light through the outline
                ax.plot([lx, lerp(lx, x[i], ca)], [ly, lerp(ly, y[i], ca)], color=BLUE, lw=1.3, alpha=0.38 * ca, zorder=4.2)
            ax.add_patch(mp.Polygon(np.column_stack([x, y]), closed=True, fc=BLUE, ec='none', alpha=0.22 * ca, zorder=2.2))
            glow(ax, x, y, BLUE, ca, lw=3.6, r=2, zorder=2.4)
        glowdot(ax, lx, ly, YELLOW, la, ms=15, r=4, zorder=9)
        lab(ax, lx + 0.4, ly + 0.28, 'lamp, at the point behind you', la * (1 - at(t, cue(B, 3, "The ball's") - 0.2, 0.5)), YELLOW, 24, ha='left')
        lab(ax, 3.05, 6.6, 'a circle\ncasts a circle', ca, BLUE, 26)


# ======================================================================================== beats 4 and 5: the floor from above, one complex number

FX, FY, FR = 10.2, 4.55, 3.75
KX, KY, KR = 2.9, 5.0, 1.55
SPI = math.acos(0.75)                                         # the direction of the spiral: the lines close up into twelve arms


def back_(B):
    return B.s(5) - 0.5


def knob(t, B):
    """The number: (size, direction)."""
    re, im, bo, qu = cue(B, 4, 'Push its real'), cue(B, 4, 'Push its imaginary'), cue(B, 4, 'Push both'), cue(B, 5, 'a quarter turn')
    back = back_(B)
    size = at(t, re, 0.6) - at(t, im - 0.3, 0.3) + at(t, im + 0.1, 0.5) - at(t, bo - 0.35, 0.3) + at(t, bo, 0.6)
    d = 0.0 if t < im - 0.05 else (math.pi / 2 if t < bo - 0.1 else lerp(SPI, 0.0, at(t, back, 0.9)) if t < qu else math.pi / 2 * at(t, qu, 1.9))
    return size, d


@lru_cache(maxsize=8)
def _phase(key):
    B = _B[key]
    ts = np.arange(B.s(4) - 0.2, B.s(5) + 9.0, 0.02)
    z = np.array([(lambda k: k[0] * complex(math.cos(k[1]), math.sin(k[1])))(knob(s, B)) for s in ts])
    return ts, np.concatenate([[0], np.cumsum(z[:-1] * 0.02)])


_B = {}


def phase(t, B):
    key = tuple(B.starts)
    _B[key] = B
    ts, z = _phase(key)
    return complex(np.interp(t, ts, z.real), np.interp(t, ts, z.imag))


@lru_cache(maxsize=1)
def dust():
    g = np.random.default_rng(5)
    return g.uniform(0, 4.6, 330), g.uniform(0, 2 * math.pi, 330), g.uniform(0.25, 1, 330) ** 1.5


def plan(fig, t, B):
    """The floor from above, and the number that moves it."""
    out = cue(B, 5, 'What would') + 0.1
    if t < B.s(4) - 0.1 or t > out + 1.2:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    a = at(t, B.s(4) + 0.35, 0.9) * (1 - at(t, out, 0.8))
    size, d = knob(t, B)
    z = size * complex(math.cos(d), math.sin(d))
    ax.add_patch(mp.Circle((FX, FY), FR, fc='#121d30', ec=DIM, lw=1.6, alpha=a, zorder=1))
    clip = mp.Circle((FX, FY), FR, transform=ax.transData, fc='none', ec='none')
    ax.add_patch(clip)
    # the lines of the flow: a square grid's one family in the plane of the logarithm, turned with the number
    la = a * size * (1 - 0.55 * max(0.0, math.sin(2 * d)) * (0 if abs(d - SPI) < 0.03 else 1))
    s = np.linspace(-9, 9, 260)
    seg = []
    for k in range(-24, 25):
        w = np.exp(-np.exp(-1j * d) * (s + 1j * k * 2 * math.pi / 16) - 1.0)
        w = np.where(np.abs(w) < 1.05, w, np.nan)
        if d < 0.02 and not (-8 <= k < 8):
            continue
        q = np.column_stack([FX + FR * w.real, FY + FR * w.imag])
        seg.append(q)
    lc = LineCollection(seg, colors=[(*rgb(mix(GOLD, BLUE, d / (math.pi / 2))), 0.42 * la)], linewidths=1.7, zorder=2)
    lc.set_clip_path(clip)
    ax.add_collection(lc)
    # the claimed collapse of water, a zoom and a turn at once, in place of the stars for its sentence
    cw = cue(B, 4, 'The claimed') - 0.3
    wa = at(t, cw, 0.6) * (1 - at(t, back_(B) - 0.1, 0.6))
    if wa > 0:
        g = np.linspace(-FR, FR, 620)
        X, Y = np.meshgrid(g, g)
        im = arms_rgb(X, Y, 2.0 ** (-0.85 * max(0.0, t - cw)), r0=0.9 * FR, px=2 * FR / 620)
        w = np.clip((FR * 0.985 - np.hypot(X, Y)) / 0.18, 0, 1)[..., None]
        ax.imshow(np.concatenate([im, w * wa * a], axis=2), extent=(FX - FR, FX + FR, FY - FR, FY + FR), origin='lower', zorder=5.5, interpolation='bilinear')
        lab(ax, KX, 1.95, 'water: claimed', wa * a, YELLOW, 26)
        lab(ax, KX, 1.42, 'drawn from its symmetry only', wa * a, GREY, 20)
    # the stars on the floor
    r, ph, m = dust()
    Z = phase(t, B)
    L = 4.6
    lr = (r - Z.real * 0.62) % L
    fade_ = np.clip(lr / 0.6, 0, 1) * np.clip((L - lr) / 0.35, 0, 1)
    P = []
    for k in np.linspace(0.55, 0, 7):
        w = np.exp(lr - L + 0.05 + k * 0.62 * z.real + 1j * (ph + 0.62 * Z.imag - k * 0.62 * z.imag))
        P.append(np.column_stack([FX + FR * w.real, FY + FR * w.imag]))
    P = np.stack(P, 1)
    bright = (0.35 + 0.65 * m) * fade_ * a
    for k in range(6):
        lc = LineCollection(P[:, k:k + 2], colors=np.column_stack([np.ones((len(m), 3)), bright * 0.8 * (k + 1) / 6]), linewidths=2.0, zorder=3, capstyle='round')
        lc.set_clip_path(clip)
        ax.add_collection(lc)
    c = np.ones((len(m), 4))
    c[:, 3] = bright
    sc = ax.scatter(P[:, -1, 0], P[:, -1, 1], s=5 + 34 * m, c=c, lw=0, zorder=4)
    sc.set_clip_path(clip)
    glowdot(ax, FX, FY, GOLD, a, ms=7, r=2, zorder=5)
    # the number
    ka = at(t, cue(B, 4, 'a single complex') - 0.3, 0.7) * (1 - at(t, out, 0.8))
    if ka > 0:
        ax.add_patch(mp.Circle((KX, KY), KR, fc='#10141d', ec=DIM, lw=1.6, alpha=ka, zorder=3))
        arrow(ax, KX - KR, KY, KX + KR + 0.42, KY, 0.8 * ka, GOLD, lw=2.0, head=16, zorder=4)
        arrow(ax, KX, KY - KR, KX, KY + KR + 0.42, 0.8 * ka, BLUE, lw=2.0, head=16, zorder=4)
        lab(ax, KX + KR + 0.15, KY - 0.42, 'zoom', ka, GOLD, 26)
        lab(ax, KX + 0.2, KY + KR + 0.62, 'turn', ka, BLUE, 26)
        ex, ey = KX + KR * 0.92 * z.real, KY + KR * 0.92 * z.imag
        col = mix(GOLD, BLUE, d / (math.pi / 2))
        glow(ax, [KX, ex], [KY, ey], col, ka * min(1, 3 * size), lw=4.5, r=2, zorder=5)
        glowdot(ax, ex, ey, WHITE, ka, ms=12, zorder=6)
        lab(ax, KX, KY - KR - 0.5, 'one complex number', ka * (1 - at(t, B.s(5) - 0.2, 0.5)), WHITE, 24)
        qa = at(t, cue(B, 5, 'a quarter turn') - 0.1, 0.5) * (1 - at(t, out, 0.6))
        if qa > 0:
            q = np.linspace(0, max(0.02, d), 40)
            ax.plot(KX + KR * 1.0 * np.cos(q), KY + KR * 1.0 * np.sin(q), color=YELLOW, lw=4, alpha=qa, zorder=6)
            lab(ax, KX, KY - KR - 0.5, 'a quarter turn', qa, YELLOW, 26)


# ================================================================================================ beat 5: one surface, two cuts; beat 6: the line

TM = 1.95                                                     # how far up the surface is drawn


def cut(al, n=401):
    """The cut of x^2 + z^2 = 1 + t^2 by the plane through the x axis tipped by al from upright: x = C(u), s = S(u) with C'^2 the sign of cos 2 al. The clock is u."""
    k2 = -math.cos(2 * al)
    if k2 > 1e-4:
        k = math.sqrt(k2)
        u = np.linspace(-math.pi / k, math.pi / k, n)
        C, S = np.cos(k * u), np.sin(k * u) / k
    elif k2 < -1e-4:
        k = math.sqrt(-k2)
        u = np.linspace(-2.6, 2.6, n)
        C, S = np.cosh(k * u), np.sinh(k * u) / k
    else:
        u = np.linspace(-6, 6, n)
        C, S = np.ones(n), u
    return u, C, S


def page(P, S):
    q = S.project(P)
    return q[..., 0], q[..., 1], q[..., 2]


OX, OY, OS = 5.9, 3.35, 2.25                                  # the flat picture of beat 6: where nought is, and the unit
O7 = (5.7, 4.35, 3.05)                                        # and of beat 7


def frame6(t, B):
    f = at(t, B.s(7) - 0.2, 1.6)
    return lerp(OX, O7[0], f), lerp(OY, O7[1], f), lerp(OS, O7[2], f)


def wick(fig, t, B):
    t0 = cue(B, 5, 'What would')
    if t < t0 or t > B.s(6) + 2.0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=3)
    a = at(t, t0 + 0.5, 0.9)
    flat = at(t, B.s(6) - 0.5, 1.7)                                   # turned to face the page, for the next beat
    tip = at(t, cue(B, 5, 'Tip its time') + 0.1, cue(B, 5, 'closes into') - cue(B, 5, 'Tip its time') + 0.7)
    al = math.pi / 2 * tip
    yaw = lerp(0.50 + 0.10 * math.sin(0.35 * (t - t0)), 0.0, flat)
    S = Scene3(rot3(yaw, lerp(0.36, 0.0, flat)), lerp(8.2, OX, flat), lerp(4.45, OY, flat), lerp(1.46, OS, flat))
    sa = a * (1 - at(t, B.s(6) - 0.6, 0.8))
    if sa > 0:
        h, ph = np.meshgrid(np.linspace(-TM, TM, 27), np.linspace(0, 2 * math.pi, 73), indexing='ij')
        r = np.sqrt(1 + h * h)
        S.surface(r * np.cos(ph), h, r * np.sin(ph), '#3f6f8f', a=0.34, spec=0.18, ambient=0.40)
        S.draw(ax, sa, zorder=2)
        q = np.linspace(0, 2 * math.pi, 121)
        for hh in (-TM, TM):
            x, y, _ = page(np.column_stack([math.hypot(1, hh) * np.cos(q), np.full(121, hh), math.hypot(1, hh) * np.sin(q)]), S)
            ax.plot(x, y, color='#6fa3c4', lw=1.8, alpha=0.8 * sa, zorder=2.5)
        # the cutting plane, tipping over
        e = np.array([[-2.5, -1], [2.75, -1], [2.75, 1], [-2.5, 1]]) * [1, 1]
        L = lerp(TM + 0.25, 1.75, tip)
        pl = np.column_stack([e[:, 0], e[:, 1] * L * math.cos(al), e[:, 1] * L * math.sin(al)])
        x, y, _ = page(pl, S)
        pa = sa * at(t, cue(B, 5, 'Its path') - 0.4, 0.7)
        ax.add_patch(mp.Polygon(np.column_stack([x, y]), closed=True, fc=YELLOW, ec=YELLOW, lw=1.4, alpha=0.13 * pa, zorder=2.6))
        ax.plot(np.append(x, x[0]), np.append(y, y[0]), color=YELLOW, lw=1.3, alpha=0.55 * pa, zorder=2.6)
        # directions
        for v, s, col, g in (((3.05, 0, 0), 'space', GREY, 1.0), ((0, 2.55, 0), 'time', GOLD, 1.0), ((0, 0, 2.7), 'imaginary time', YELLOW, at(t, cue(B, 5, 'into the imaginary') - 0.5, 0.6))):
            x, y, _ = page(np.array([[0, 0, 0], v]), S)
            arrow(ax, x[0], y[0], x[1], y[1], 0.75 * sa * g, col, lw=2.0, head=16, zorder=2.8)
            off = {'space': (0.55, 0.0), 'time': (0.55, 0.05), 'imaginary time': (0.2, -0.35)}[s]
            lab(ax, x[1] + off[0], y[1] + off[1], s, sa * g, col, 24)
    # the path: hyperbola, then two straight rays, then a circle
    u, C, Sg = cut(al)
    P = np.column_stack([C, Sg * math.cos(al), Sg * math.sin(al)])
    ok = np.abs(P[:, 1]) <= TM + (6 * flat if tip < 0.5 else 0)
    drawn = at(t, cue(B, 5, 'Its path') - 0.2, 1.6)
    col = mix(GOLD, YELLOW, tip)
    circ = a * at(t, cue(B, 5, 'Take a rocket') - 0.1, 0.5)
    lift = flat                                                         # the circle swings up into the page
    if tip >= 0.999:
        q = np.linspace(0, 2 * math.pi, 241)
        P = np.column_stack([np.cos(q), np.sin(q) * math.sin(lift * math.pi / 2), np.sin(q) * math.cos(lift * math.pi / 2)])
        x, y, _ = page(P, S)
        glow(ax, x, y, YELLOW, a, lw=4.0, zorder=5)
    else:
        lim = np.nanmax(np.abs(u)) * (drawn if tip <= 0 else 1)
        ok &= np.abs(u) <= lim + 1e-9
        x, y, _ = page(P, S)
        glow(ax, np.where(ok, x, np.nan), np.where(ok, y, np.nan), col, circ, lw=4.0, zorder=5)
    if tip >= 0.999:                                                    # the hyperbola stays behind as a ghost, and comes back for the next beat
        uu = np.linspace(-1.42, 1.42, 121)
        x, y, _ = page(np.column_stack([np.cosh(uu), np.sinh(uu), 0 * uu]), S)
        glow(ax, x, y, GOLD, a * lerp(0.35, 1.0, flat) * at(t, cue(B, 5, 'closes into') + 0.5, 0.6), lw=3.6, zorder=4.8)
    # ticks of its clock, equal steps of u
    ka = circ * at(t, cue(B, 5, 'Its path') + 0.6, 0.8) * (1 - at(t, B.s(6) - 0.4, 0.6))
    k2 = -math.cos(2 * al)
    f = (lambda s: (math.cos(math.sqrt(k2) * s), math.sin(math.sqrt(k2) * s) / math.sqrt(k2))) if k2 > 1e-4 else \
        (lambda s: (math.cosh(math.sqrt(-k2) * s), math.sinh(math.sqrt(-k2) * s) / math.sqrt(-k2))) if k2 < -1e-4 else (lambda s: (1.0, s))
    on = lambda s: page(np.array([[f(s)[0], f(s)[1] * math.cos(al), f(s)[1] * math.sin(al)]]), S)
    for j in range(-7, 9):
        s = j * math.pi / 8
        c_, s_ = f(s)
        if abs(s_ * math.cos(al)) > TM or (k2 > 1e-4 and abs(s) > math.pi / math.sqrt(k2) + 1e-6):
            continue
        x, y, _ = on(s)
        ax.plot(x, y, 'o', ms=6.5, color=WHITE, alpha=0.85 * ka, mec='none', zorder=6)
    # the rocket: its clock runs evenly
    ts = cue(B, 5, 'Take a rocket')
    run = -1.2 + (t - ts - 0.3) * 0.62
    if tip > 0:                                                         # it goes on running, round and round
        tt = cue(B, 5, 'Tip its time') + 0.1
        r0 = min(1.25, -1.2 + (tt - ts - 0.3) * 0.62)
        run = lerp(r0, 0.4, ease(tip * 3)) if tip < 0.34 else 0.4 + (t - tt) * 0.0 + 1.35 * max(0.0, t - cue(B, 5, 'closes into') + 0.4)
    else:
        run = min(run, 1.25) if run < 1.25 else 1.25
    pa = circ * (1 - at(t, B.s(6) - 0.5, 0.6))
    if pa > 0:
        x, y, _ = on(run)
        x1, y1, _ = on(run + 0.02)
        c_, s_ = f(run)
        n = page(np.array([[c_ - 0.5, s_ * math.cos(al), s_ * math.sin(al)]]), S)
        if tip < 0.3:                                                    # the flame points back along space
            fl = 0.75 + 0.25 * math.sin(23 * t)
            dx, dy = n[0][0] - x[0], n[1][0] - y[0]
            for w_, c2, L in ((9, RED, 1.0), (5, YELLOW, 0.62)):
                ax.plot([x[0] + 0.2 * dx, x[0] + dx * fl * L], [y[0] + 0.2 * dy, y[0] + dy * fl * L], color=c2, lw=w_, alpha=0.85 * pa * (1 - tip / 0.3), solid_capstyle='round',
                        zorder=6.5)
        glowdot(ax, x[0], y[0], WHITE, pa, ms=15, zorder=7)
    # one sign
    fa = a * at(t, cue(B, 5, 'Its path') + 0.9, 0.7) * (1 - at(t, B.s(6) - 0.4, 0.5))
    sg = at(t, cue(B, 5, 'closes into') - 0.1, 0.5)
    formula(ax, 13.7, 7.6, [('$x^2$', WHITE), (r'$\;-\;$', GOLD if sg < 0.5 else BG), ('$t^{\\,2}$', WHITE), (r'$\;=\;1$', WHITE)], fa * (1 - sg), size=34)
    formula(ax, 13.7, 7.6, [('$x^2$', WHITE), (r'$\;+\;$', YELLOW), ('$t^{\\,2}$', WHITE), (r'$\;=\;1$', WHITE)], fa * sg, size=34)
    lab(ax, 13.7, 6.85, 'one sign flips', fa * sg, YELLOW, 24)
    lab(ax, 2.1, 1.45, 'one surface,\ntwo cuts', a * at(t, cue(B, 5, 'closes into') + 0.3, 0.6) * (1 - at(t, B.s(6) - 0.4, 0.5)), WHITE, 24)


def rapid(t, B):
    """The rocket's speed as a rapidity through beats 6 and 7."""
    c = lambda f: cue(B, 6, f)
    u = 0.12 + 0.75 * at(t, c('A straight line'), 2.6)
    u += 3.6 * ease((t - c('The faster')) / (c('for light') - c('The faster') + 0.2)) ** 1.5
    u += (0.95 - 4.47) * at(t, c('And the angle') - 0.1, 0.9)
    u += 0.52 * at(t, c('is the pace') - 0.1, 2.0)
    u = lerp(u, ETA, at(t, B.s(7) + 0.2, 1.4))
    return u


def match(fig, t, B):
    if t < B.s(6) + 1.0 or t > B.s(8) + 1.2:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=4)
    a = at(t, B.s(6) + 1.0, 0.25) * (1 - at(t, B.s(8) - 0.25, 0.55))
    ox, oy, s = frame6(t, B)
    X, Y = lambda x: ox + s * x, lambda y: oy + s * y
    seven = at(t, B.s(7) - 0.1, 0.9)
    q = np.linspace(0, 2 * math.pi, 241)
    glow(ax, X(np.cos(q)), Y(np.sin(q)), YELLOW, a, lw=4.0, zorder=5)
    uu = np.linspace(-1.42, 1.62, 161)
    glow(ax, X(np.cosh(uu)), Y(np.sinh(uu)), GOLD, a, lw=3.6, zorder=4.8)
    ax.plot([X(-1) - 0.7, 15.4], [Y(0)] * 2, color=GREY, lw=1.8, alpha=0.8 * a, zorder=3)
    u = rapid(t, B)
    g = math.atan(math.sinh(u))
    # the line from the far side
    la = a * at(t, cue(B, 6, 'A straight line') - 0.1, 0.6) * (1 - seven)
    m = math.tanh(u / 2)
    glowdot(ax, X(-1), Y(0), WHITE, la, ms=10, zorder=8)
    xe = min(4.6, 1.0 + 3.6)
    ax.plot([X(-1), X(xe)], [Y(0), Y(m * (xe + 1))], color=WHITE, lw=2.4, alpha=0.9 * la, zorder=6)
    lab(ax, X(-1), Y(0) - 0.45, 'far side', la * (1 - at(t, cue(B, 6, 'The faster'), 0.6)), WHITE, 24)
    # light: the line at half a right angle
    li = a * at(t, cue(B, 6, 'for light') - 0.6, 0.5) * (1 - at(t, cue(B, 6, 'And the angle') - 0.1, 0.5))
    glow(ax, [X(-1), X(xe)], [Y(0), Y(xe + 1)], GREEN, li, lw=3.0, zorder=6.2)
    lab(ax, X(0) - 0.35, Y(1) + 0.42, 'light: a quarter turn', li, GREEN, 26, ha='center')
    # the two points
    hx, hy = math.cosh(u), math.sinh(u)
    if hy < 3:
        glowdot(ax, X(hx), Y(hy), GOLD, a, ms=15, zorder=9)
    # the angle, and its shadow
    six = 1 - seven
    if six > 0 and la > 0:
        f = np.linspace(0, g, 40)
        ax.add_patch(mp.Polygon(np.column_stack([X(np.concatenate([[0], 0.42 * np.cos(f)])), Y(np.concatenate([[0], 0.42 * np.sin(f)]))]), closed=True, fc=YELLOW, ec='none', alpha=0.28 * la, zorder=4))
        ax.plot([X(0), X(math.cos(g))], [Y(0), Y(math.sin(g))], color=YELLOW, lw=2.8, alpha=la, zorder=6)
        glowdot(ax, X(math.cos(g)), Y(math.sin(g)), YELLOW, la, ms=14, zorder=9)
        lab(ax, X(0.62 * math.cos(g / 2)), Y(0.62 * math.sin(g / 2)), 'angle', la * (1 - li) * at(g, 0.45, 0.2) * at(t, cue(B, 6, 'the wider') - 0.3, 0.5), YELLOW, 24)
        lab(ax, X(hx) + 0.35, Y(hy), 'speed', la * at(t, cue(B, 6, 'The faster') - 0.1, 0.5) * (1 - at(hy, 1.9, 0.3)), GOLD, 24, ha='left')
        sh = la * at(t, cue(B, 6, "And the angle") + 0.1, 0.6)
        ax.plot([X(math.cos(g))] * 2, [Y(math.sin(g)), Y(0)], color=TEAL, lw=2.0, ls=(0, (4, 4)), alpha=sh, zorder=5)
        ax.plot([X(0), X(1)], [Y(0) - 0.16] * 2, color=TEAL, lw=2.0, alpha=0.45 * sh, zorder=5)
        ax.plot([X(0), X(math.cos(g))], [Y(0) - 0.16] * 2, color=TEAL, lw=9, alpha=sh, zorder=6, solid_capstyle='butt')
        lab(ax, X(-0.08), Y(0) - 0.62, "its clock's pace", sh, TEAL, 24)
        # two clocks: one at rest, one on the rocket
        for k, (cx_, rate, name, col) in enumerate(((13.0, 1.0, 'yours', WHITE), (14.75, 1 / math.cosh(u), "rocket's", GOLD))):
            y0 = 2.0
            T0 = cue(B, 6, 'And the angle')
            ang = CLOCK(t, B, k)
            ax.add_patch(mp.Circle((cx_, y0), 0.62, fc='#10141d', ec=col, lw=2.6, alpha=sh, zorder=6))
            ax.plot([cx_, cx_ + 0.5 * math.sin(ang)], [y0, y0 + 0.5 * math.cos(ang)], color=col, lw=3.4, alpha=sh, zorder=7, solid_capstyle='round')
            lab(ax, cx_, y0 - 0.95, name, sh, col, 22)
    # -------------------------------------------------------------------- beat 7: a step at the prime five
    if seven > 0:
        c = lambda f: cue(B, 7, f)
        v = a * seven
        e1 = v * at(t, c('Its even') - 0.1, 0.5)
        lab(ax, X(hx) + 0.35, Y(hy) + 0.12, 'the even state: a zoom', e1, GOLD, 26, ha='left')
        d1 = at(t, c('so its shadow') - 0.1, 0.8)
        ax.plot([X(hx)] * 2, [Y(hy), Y(lerp(hy, 0, d1))], color=GOLD, lw=2.6, ls=(0, (4, 3)), alpha=e1 * min(1, 5 * d1), zorder=6)
        glowdot(ax, X(hx), Y(0), GOLD, e1 * at(d1, 0.85, 0.15), ms=13, zorder=9)
        o = v * at(t, c('falls past') - 0.2, 0.5)
        ax.plot([X(1)] * 2, [Y(0) - 0.42, Y(0) + 0.42], color=WHITE, lw=3, alpha=o, zorder=8)
        lab(ax, X(1), Y(0) - 0.72, 'one', o * (1 - at(t, c('the space') - 0.3, 0.4)), WHITE, 26)
        th = states()
        go = at(t, c('Every other') - 0.1, 0.9)
        sh = at(t, c('and its shadow') - 0.1, 0.9)
        for j, x0 in enumerate(th):
            on = v * stagger(go, j, len(th), 0.6)
            if on <= 0:
                continue
            for sg in (1, -1):
                ax.plot([X(math.cos(x0))], [Y(sg * math.sin(x0))], 'o', ms=11, color=BLUE, alpha=on, mec=BG, mew=1.0, zorder=8)
            ax.plot([X(math.cos(x0))] * 2, [Y(math.sin(x0)), Y(math.sin(x0) * (1 - sh))], color=BLUE, lw=1.7, alpha=0.6 * on * min(1, 5 * sh), zorder=5.5)
            ax.plot([X(math.cos(x0))], [Y(0)], 'o', ms=8, color=BLUE, alpha=on * at(sh, 0.85, 0.15), mec='none', zorder=8)
        lab(ax, X(0), Y(1) + 0.5, 'the others: turns', v * at(t, c('is a turn') - 0.2, 0.5), BLUE, 26)
        ga = v * at(t, c('the space') - 0.1, 0.5)
        if ga > 0:
            x0, x1 = X(math.cos(th.min())), X(hx)
            pul = 1 + 0.15 * math.sin(5 * t)
            ax.add_patch(mp.Rectangle((x0, Y(0) - 0.30 * pul), x1 - x0, 0.60 * pul, fc=GREEN, ec='none', alpha=0.55 * ga, zorder=6))
            arrow(ax, (x0 + x1) / 2 + 1.2, Y(0) - 1.5, (x0 + x1) / 2 + 0.1, Y(0) - 0.4, ga, GREEN, lw=2.6, head=18, zorder=8)
            lab(ax, (x0 + x1) / 2 + 1.75, Y(0) - 1.75, 'the gap', ga, GREEN, 32)
        lab(ax, 0.6, 0.85, 'a real network, steps at five: 26 states', v * at(t, B.s(7) + 1.2, 0.7), GREY, 22, ha='left')


def CLOCK(t, B, k):
    """The hand of the resting clock (k = 0) or of the rocket's, which runs at 1/cosh(rapidity) of it."""
    T0 = cue(B, 6, 'And the angle')
    if t <= T0:
        return 0.0
    ts = np.linspace(T0, t, 60)
    r = np.ones(60) if k == 0 else np.array([1 / math.cosh(rapid(s, B)) for s in ts])
    return float(np.sum((r[1:] + r[:-1]) / 2 * np.diff(ts))) * 1.9


# =============================================================================================================== beats 8 and 9: two skies, the dial

DIAL = math.radians(62)


def steps(t, t0, n, gap=1.05, d=0.75):
    return sum(at(t, t0 + k * gap, d) for k in range(n))


def two_skies(fig, t, B):
    if t < B.s(8) - 0.3:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=5)
    a = at(t, B.s(8) + 0.2, 0.7)
    c = lambda f: cue(B, 8, f)
    go = at(t, c('from one hand') - 0.45, 1.5)                          # the turned sky comes forward and we look down on its pole
    # left: the even state
    n1 = steps(t, c('the even state') + 0.45, 3, 0.95, 0.75)
    n1b = steps(t - 0.3, c('the even state') + 0.45, 3, 0.95, 0.75)
    la = a * (1 - at(t, c('from one hand') - 1.0, 0.6))
    if la > 0:
        J.sky(ax, zoom=2 * ETA * n1, a=la, cx=4.3, cy=4.55, R=2.55)
        streaks(ax, 2 * ETA * n1, 0, 2 * ETA * (n1 - n1b), 0, la, cx=4.3, cy=4.55, R=2.55, color=GOLD)
        lab(ax, 4.3, 1.35, 'the even state zooms', la * at(t, c('the even state') - 0.1, 0.5), GOLD, 26)
    # right: one of the others; each step turns the sky from the lower hand to the upper one
    th = float(states()[19])
    t1 = c('The others')
    n2 = steps(t, t1 + 0.1, 2, 1.6, 1.0)
    n2b = steps(t - 0.3, t1 + 0.1, 2, 1.6, 1.0)
    last = at(t, c('from one hand') + 1.0, 1.5)                           # the third step, seen from above, with the hands drawn
    last_b = at(t - 0.3, c('from one hand') + 1.0, 1.5)
    turn = -2 * th * (n2 + last)
    fin = at(t, B.s(9) + 0.3, 1.2)
    cx, cy, R = lerp(11.7, J.CX, go), lerp(4.55, J.CY, go), lerp(2.55, 2.7, go)
    tilt = lerp(TILT, math.pi / 2, go)
    ra = a * (1 - at(t, B.s(9) - 0.1, 1.0))
    if ra > 0:
        J.sky(ax, turn=turn, a=ra, cx=cx, cy=cy, R=R, tilt=tilt)
        streaks(ax, 0, turn, 0, -2 * th * (n2 + last - n2b - last_b), ra, beta=tilt, cx=cx, cy=cy, R=R, color=BLUE)
        lab(ax, 11.7, 1.35, 'inside the edge: only a turn', a * at(t, t1 - 0.1, 0.5) * (1 - go), BLUE, 26)
    # the marked star, on the rim; and the dial
    da = at(t, c('from one hand') + 0.55, 0.8)
    ph0 = th + 2 * th * 2                                                    # after two steps it is at the lower hand
    x, y, z = J.on_sky(math.pi / 2, ph0 + turn, cx, cy, R, tilt)
    sa = a * at(t, t1 - 0.3, 0.5) * (1 - at(t, B.s(9) + 0.1, 0.6))
    glowdot(ax, float(x), float(y), GOLD, sa * (1.0 if z > -0.01 else 0.35), ms=13, zorder=9)
    if da > 0:
        h = lerp(th, DIAL, fin)
        J.dial(ax, th=h, a=da)
        if last > 0 and fin < 1:                                              # the arc of the turn
            q = np.linspace(-th, -th + 2 * th * last, 60)
            glow(ax, J.CX + 1.0 * np.cos(q), J.CY + 1.0 * np.sin(q), WHITE, (1 - at(t, B.s(9) - 0.2, 0.6)) * da, lw=3, r=2, zorder=7)
            e = q[-1]
            arrow(ax, J.CX + 1.0 * math.cos(e - 0.12), J.CY + 1.0 * math.sin(e - 0.12), J.CX + 1.0 * math.cos(e + 0.05), J.CY + 1.0 * math.sin(e + 0.05), da * (1 - at(t, B.s(9) - 0.2, 0.6)),
                  WHITE, lw=3, head=24, zorder=7)
            lab(ax, J.CX + 2.0, J.CY + 0.0 + 0.38, 'one step', (1 - at(t, B.s(9) - 0.2, 0.5)) * at(last, 0.3, 0.4), WHITE, 24)
    # time runs round the rim
    r0 = cue(B, 9, 'time becomes')
    run = ease((t - r0) / 3.4)
    ta = at(t, r0 - 0.1, 0.4) * (1 - at(t, r0 + 3.2, 0.5))
    if ta > 0:
        e = DIAL + 2 * math.pi * run
        q = np.linspace(max(DIAL, e - 1.6), e, 50)
        trail(ax, J.CX + 2.7 * np.cos(q), J.CY + 2.7 * np.sin(q), WHITE, 0.9 * ta, lw=7)
        glowdot(ax, J.CX + 2.7 * math.cos(e), J.CY + 2.7 * math.sin(e), WHITE, ta, ms=14, zorder=9)
        lab(ax, J.CX + 3.45 * math.cos(e), J.CY + 3.2 * math.sin(e), 'time', ta, WHITE, 26)
    # warm
    wt = cue(B, 9, 'Warm')
    wa = at(t, wt - 0.05, 0.25) * (1 - at(t, wt + 0.65, 0.5))
    if wa > 0:
        q = np.linspace(0, 2 * math.pi, 241)
        for k in range(5):
            r = 2.7 + 0.09 * k * (1 + 0.3 * math.sin(9 * t + k))
            ax.plot(J.CX + r * np.cos(q), J.CY + r * np.sin(q), color=RED, lw=9 - k, alpha=wa * (0.75 if k == 0 else 0.28 / k), zorder=3.6)


def draw(fig, t, B):
    if t < B.s(0) + 0.5 and t < 1.1:
        J.sky(cam(fig, 8, 4.5, 9))
        return
    first_sky(fig, t, B)
    plan(fig, t, B)
    wick(fig, t, B)
    match(fig, t, B)
    if t >= B.e(9) + 0.25:                                                     # the shared picture, and nothing else
        J.dial(cam(fig, 8, 4.5, 9, zorder=9))
        return
    two_skies(fig, t, B)
    ui = cam(fig, 8, 4.5, 9, zorder=8)
    heading(ui, TITLE, at(t, 1.2, 0.8) * (1 - at(t, B.s(1) + 2.0, 1.0)))
