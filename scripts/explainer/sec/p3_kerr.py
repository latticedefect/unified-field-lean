"""The quadratic is a spinning black hole.

The idea: halve the two roots and the same curve is Kerr's horizon function, and there it has a meaning you can watch: at each
distance it is the speed of light aimed straight outward. Tilt the picture and the curve comes apart into a straight line (the pull of
the mass) and a bowl (room plus spin): two horizons because a line cuts a bowl twice, cooling because the angle of the crossing closes,
an edge because a line can graze a bowl. Past the edge the crossings turn a corner: a second curve, at right angles to the first, is the
one that meets the floor. With mass one half that second curve stands on the critical line.

Claims:
- halving the roots of x^2 - lam x + q gives the zeros of Kerr's r^2 - 2Mr + a^2 with M = lam/4, a = sqrt(q)/2
    -> Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:78 kerrDelta_hole, :85 kerrDelta_hole_eq_zero_iff
- outgoing light has dr/dv = D/(2(r^2 + a^2)), D = r^2 - 2Mr + a^2; it opens, stands still or closes with the sign of D
    -> Vendor/Whole/Dec25/PenroseFocusing/HorizonCollapse.lean ray, ray_null, opening_eq, one_number (the rays of the tree's
       `ray`, principal null directions, which also turn with the hole; v the ingoing time). The moving flashes are that equation, integrated
- D is the bowl r^2 + a^2 less the line 2Mr; with no spin the inner zero is at the centre -> algebra (rp, rm: Nov07/KerrComplexTime.lean:59)
- the surfaces drawn: r = r+, r = r-, and the outer ergosurface r = M + sqrt(M^2 - a^2 cos^2 th), in Kerr-Schild coordinates
  (radius sqrt(r^2 + a^2) sin th, height r cos th), the ring at radius a -> classical; ergosurface: Dec24/PenroseProcess/PenroseProcess.lean
  kerr_dt_ergoregion (between horizon and ergosurface the far observer's time direction is a direction in space)
- the turning of the dust and of the two skins: omega = 2Mra/A, on a horizon the same at every latitude, a/(r^2 + a^2)
    -> Dec24/GravityLaw/KerrTorus.lean:49 drag, :149-177. Speeded up by one common factor
- the temperature is the slope gap of line and bowl at the outer crossing over the horizon's area: kappa = D'(r+)/(2(r+^2 + a^2))
  = 2 pi D'(r+)/A, zero exactly when they touch (at first the area falls as fast as the gap, and kappa hardly moves)
    -> Dec25/HoleComplexTime/Temperature.lean kap, temperature_from_metric; Nov07/KerrComplexTime.lean:63 kp (kappa/2pi as a temperature: Hawking,
       classical). The arc drawn is the angle in the picture's own scales; the thermometer is kappa computed
- below the edge there is no real horizon -> HeckeHoles.lean:91 hole_no_horizon_iff; that nature may not allow it: not claimed here
- past the limit the horizons are M +- i w, real part M -> Nov22/HeckeTouch/HawkingRungs.lean kerr_complex_horizons. The second curve is D on
  r = M + i y, a^2 - M^2 - y^2 (algebra)
- mass 1/2: horizons 0 and 1 without spin, both at 1/2 at the limit, then 1/2 +- i g with a^2 = 1/4 + g^2; so a zero 1/2 + i g of zeta is
  a root of that hole's horizon equation, no real horizon; the excess is in squares, a^2 - M^2 = g^2 -> HawkingRungs.lean:809 zero_rest_hole (an identity for every point of the line)
- the zeros of zeta are on the line -> RH.riemann_hypothesis (README). The trace is Hardy's Z(t), computed (mpmath)
- a new equation whose solutions fade at both ends at exactly those heights: R. S. Laugesen's Dirac equation on a line (arXiv:2612.37040, December 2026). It has the
  solution (u, v), u = sqrt F e^(i l x), v = (i/u) int_{-inf}^x u^2, at every real height l -> Vendor/Whole/Dec25/ZetaDirac/DiracEigen.lean:95 dirac_first, :107
  dirac_second; its square has a finite integral exactly when 1/2 + i l is a zero of zeta -> EigenL2.lean:260 memLp_vD_iff, :226 eigenfunction_memL2 (every other
  solution has v or a multiple of 1/u added, which runs away at both ends). Drawn: v, computed, in units of its size in the middle, times a running phase; the height is tried at
  17.6, then moved through the second, third and fourth zeros. The equation is not derived from the hole
- why those spins and no others: that they are the hole's own levels -> README, claim 4: a claim, open
Refined (2026-12-26): every picture is timed on its word; the section opens on the dark disc and the pair of roots p3_quadratic leaves, and the pair
parts along the line into the two roots; a place runs under the curve while the question is asked; pull and resistance are two bars at one place,
2Mr and r^2 + a^2; the bare ring slides back and is clothed in its horizons again (p3_penrose starts from that hole). Then, the same day, late: the
new equation in the last beat, with its solution drawn at one height after another.
Changed from the cut before: the ergosphere, horizons and ring were ellipses with made-up radii and are now Kerr's; the thermometer had a made-up
scale and is now kappa; "hole of a zero" is now shown as where the over-spun horizons go, with the whole line, and the claim is separated from
the identity.
"""
from kit import *
from engine import cue as word_at

TITLE = 'A quadratic that is a black hole'
BEATS = [
    "Draw the quadratic as a curve, and it crosses the line at its two roots. Cut both in half, and they're two distances from the centre of a "
    "spinning black hole. So what is the curve doing there?",
    ("It tells light which way it can go. Aim a flash outward from any distance. Where the curve is above the line, the flash makes headway. "
     "Where it dips below, even outgoing light is carried in. At each crossing it hangs still. That's a horizon.", 0.4),
    ("Why two? Tilt the picture. The straight line is the pull of the mass. The bowl resists it: far out with sheer room, near the centre "
     "with spin. Take the spin away, and the inner crossing falls into the centre.", 0.7),
    ("Swing the crossings round, and there's the hole: outer horizon in gold, inner in blue, and around them a shell where space is dragged "
     "too fast for anything to stand still.", 1.0),
    ("Now turn the dial: less mass, same spin. The line cuts the bowl at a smaller and smaller angle, and that angle, spread over the "
     "horizon's area, is the temperature. When the line only grazes the bowl, the horizons meet, and the hole is perfectly cold.", 0.3),
    ("Turn further and the line misses. No horizon: the ring at the centre lies bare. But the crossings aren't lost. They turn a corner, "
     "off the real line, as a mirror pair.", 0.5),
    ("Try it with a mass of one half. Without spin, the horizons sit at zero and one. Add spin: they meet in the middle, turn the corner, "
     "and run apart along the line through one half.", 0.2),
    ("The zeros of zeta live on that line. So each zero is one of those lost crossings, for this hole spun far past its limit. The higher the "
     "zero, the faster the spin.", 0.6),
    "That much is true of every point on the line. But why just those spins? A new equation has solutions that fade at both ends at exactly those "
    "heights. We claim those heights are the hole's own levels, and that's open. What a spinning hole surely has is energy you can take out.",
]

A2 = 1.25                       # spin squared of the hole of the prime five: q/4
SA = math.sqrt(A2)
EDGE = 2 * math.sqrt(5)
GRAV = RED                      # what focuses
FREE = GREEN                    # what lets light out


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def prepare(work):
    f = data_path(work, 'p3_kerr.npz')
    if os.path.exists(f):
        return
    import mpmath
    ts = np.linspace(0, 36, 1441)
    z = np.array([float(mpmath.siegelz(float(x))) for x in ts])
    zeros = np.array([float(mpmath.zetazero(k).imag) for k in range(1, 7)])
    np.savez(f, ts=ts, z=z, zeros=zeros)


@lru_cache(maxsize=1)
def zdata():
    d = np.load(data_path(workdir(), 'p3_kerr.npz'))
    return d['ts'], d['z'], d['zeros']


# ------------------------------------------------------------------------------------------------------------------ Kerr

def horizons(M, a):
    d = M * M - a * a
    if d < 0:
        return None
    return M + math.sqrt(d), M - math.sqrt(d)


def drag(M, a, r, th=math.pi / 2):
    """The frame dragging omega = 2Mra/A."""
    s2, c2 = np.sin(th) ** 2, np.cos(th) ** 2
    return 2 * M * r * a / ((r * r + a * a * c2) * (r * r + a * a) + 2 * M * r * a * a * s2)


def skin(r, th, a, ph):
    """The point (r, th, ph) in Kerr-Schild space, y up."""
    R = np.sqrt(r * r + a * a) * np.sin(th)
    return R * np.cos(ph), r * np.cos(th), R * np.sin(ph)


def striped(col, ph, turn, n=12, dark=0.72):
    """Quad colours for a skin whose pattern has turned by `turn`: broad meridian bands."""
    base = rgb(col)
    pc = 0.5 * (ph[:-1, :-1] + ph[1:, 1:]) + turn
    band = 0.5 + 0.5 * np.tanh(4 * np.sin(n / 2 * pc))
    return base[None, None, :] * (dark + (1 - dark) * band)[..., None]


def sweep_surface(S, rfun, a, col, open_mid, open_half, frac, turn, alpha=1.0, nth=30, nph=64, stripes=True, thr=(0.0, math.pi)):
    """A surface of revolution with a wedge of half-width open_half cut out around the azimuth open_mid, swept round by `frac`."""
    p0, p1 = open_mid + open_half, open_mid + 2 * math.pi - open_half
    ph = np.linspace(p0, p0 + (p1 - p0) * max(1e-3, frac), nph)
    th = np.linspace(thr[0], thr[1], nth)
    T, Ph = np.meshgrid(th, ph, indexing='ij')
    r = rfun(T)
    X, Y, Z = skin(r, T, a, Ph)
    S.surface(X, Y, Z, col, a=alpha, colors=striped(col, Ph, turn) if stripes else None, spec=0.25)


def torus_ergo(M, a, n=60):
    """The meridian of the ergosurface of an over-spun hole: both branches joined (a closed curve off the axis)."""
    u = np.linspace(0, 2 * math.pi, n)
    r = M + M * np.sin(u)
    c = np.clip(M / a * np.cos(u), -1, 1)
    return r, np.arccos(c)


def draw_hole(ax, M, a, cx, cy, sc, t, al=1.0, sweep=1.0, yaw=0.0, pitch=0.36, dust=1.0, rate=9.0, shell=1.0, ring=1.0):
    """The hole of mass M and spin a: two skins cut open toward the eye, the ergosurface as a glass shell, the ring, and dust that is
    dragged round at Kerr's own angular velocities (times `rate`)."""
    if al <= 0:
        return
    R = rot3(yaw, pitch)
    h = horizons(M, a)
    mid = math.pi / 2                       # the wedge opens toward the eye
    P = Scene3(R, cx, cy, sc)
    # glass shell: far half first, the near rim as a line
    ph = np.linspace(0, 2 * math.pi, 90)
    if shell > 0:
        G = Scene3(R, cx, cy, sc)
        if M >= a:
            rE = lambda T: M + np.sqrt(np.maximum(0, M * M - a * a * np.cos(T) ** 2))
            sweep_surface(G, rE, a, PURPLE, mid, 1.5, sweep, 0, alpha=0.20 * shell, stripes=False, nth=26, nph=50)
        else:
            r, th = torus_ergo(M, a)
            phs = np.linspace(mid + 1.2, mid + 2 * math.pi - 1.2, 50)
            Rr, Phh = np.meshgrid(r, phs, indexing='ij')
            Th = np.repeat(th[:, None], len(phs), 1)
            G.surface(*skin(Rr, Th, a, Phh), PURPLE, a=0.20 * shell)
        G.draw(ax, a=al, zorder=2)
        # the shell's meridian on the cut, and its equator
        for s in (1, -1):
            if M >= a:
                T = np.linspace(0, math.pi, 80)
                m = np.stack(skin(M + np.sqrt(np.maximum(0, M * M - a * a * np.cos(T) ** 2)), T, a, np.full_like(T, mid + s * 1.5)), 1)
            else:
                r, th = torus_ergo(M, a, 120)
                m = np.stack(skin(r, th, a, np.full_like(r, mid + s * 1.2)), 1)
            q = P.project(m)
            if sweep > 0.98:
                ax.plot(q[:, 0], q[:, 1], color=PURPLE, lw=2.0, alpha=0.9 * al * shell, zorder=2.5 if s < 0 else 6)
        e = np.stack(skin(np.full_like(ph, 2 * M), np.full_like(ph, math.pi / 2), a, ph), 1)
        q = P.project(e)
        front = q[:, 2] > 0
        for f, z in ((front, 6), (~front, 2.4)):
            y = np.where(f, q[:, 1], np.nan)
            ax.plot(q[:, 0], y, color=PURPLE, lw=1.5, alpha=0.75 * al * shell * ease(sweep), zorder=z)
    if h:
        rp, rm = h
        op, om = a / (rp * rp + a * a), a / (rm * rm + a * a)
        gap = rp - rm
        sweep_surface(P, lambda T: np.full_like(T, rp), a, GOLD, mid, 0.95, sweep, op * rate * t, nth=34, nph=80)
        if gap > 0.03:
            sweep_surface(P, lambda T: np.full_like(T, max(rm, 0.02)), a, BLUE, mid, 0.55, sweep, om * rate * t, nth=26, nph=70)
    if ring > 0:
        th = np.linspace(0, 2 * math.pi, 70)
        P.tube(np.stack([a * np.cos(th), 0 * th, a * np.sin(th)], 1), 0.045, RED, a=1.0, sides=6)
    P.draw(ax, a=al, zorder=4)
    if dust > 0:
        r0 = (h[0] if h else 0.35 * M) * 1.06
        rs = np.linspace(r0 + 0.12, 2 * M + 1.05, 7)
        for k, r in enumerate(rs):
            w = drag(M, a, r) * rate
            for j in range(9):
                ph0 = 2 * math.pi * j / 9 + 0.35 * k
                tail = np.linspace(-min(1.6, w * 0.55), 0, 14) + ph0 + w * t
                q = P.project(np.stack(skin(np.full_like(tail, r), np.full_like(tail, math.pi / 2), a, -tail), 1))
                zf = 5 if q[-1, 2] > 0 else 3
                inside = r < 2 * M
                c = YELLOW if inside else WHITE
                fade = np.linspace(0, 1, 13)
                cols = np.concatenate([np.tile(rgb(c), (13, 1)), (0.75 * al * dust * fade)[:, None]], 1)
                ax.add_collection(LineCollection(np.stack([q[:-1, :2], q[1:, :2]], 1), colors=cols, linewidths=2.0, zorder=zf))
                ax.plot(q[-1, 0], q[-1, 1], 'o', ms=3.6, color=c, alpha=0.9 * al * dust, mec='none', zorder=zf)


# ----------------------------------------------------------------------------------------------------- light aimed outward

@lru_cache(maxsize=1)
def flashes():
    """Outgoing light from many distances: dr/dv = D/(2(r^2 + a^2)), M = 3/2."""
    M = 1.5
    seeds = np.arange(0.0, 3.71, 0.125)     # the two horizons, 0.5 and 2.5, are among them
    v = lambda r: (r * r - 2 * M * r + A2) / (2 * (r * r + A2))
    n, dt = 160, 0.05
    out = [seeds]
    r = seeds.copy()
    for _ in range(n):
        k1 = v(r); k2 = v(r + dt / 2 * k1); k3 = v(r + dt / 2 * k2); k4 = v(r + dt * k3)
        r = r + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        out.append(r)
    return seeds, np.array(out), dt


def river(ax, X, y0, y1, t, al, bright=(1.0, 1.0, 1.0)):
    """Lanes of flashes aimed outward, all let go together from evenly spaced distances, in the world x of the distance axis X(r).
    `bright`: how bright the ones that get away, the ones carried in and the ones that hang still are."""
    if al <= 0:
        return
    seeds, tr, dt = flashes()
    life, speed, lanes = 3.0, 2.5, 5       # seconds on screen; units of v per second
    for L in range(lanes):
        y = y0 + (y1 - y0) * (L + 0.5) / lanes
        u = ((t / life + (L * 3 % lanes) / lanes) % 1.0)
        f = min(1.0, u / 0.10, (1 - u) / 0.18) * al
        k = u * life * speed / dt
        k1 = min(int(k), len(tr) - 2)
        fr = k - int(k)
        for i, s in enumerate(seeds):
            now = tr[k1, i] + fr * (tr[k1 + 1, i] - tr[k1, i])
            if now > 3.72:
                continue
            seg = np.append(tr[max(0, k1 - 22):k1 + 1, i], now)
            still = abs(s - 2.5) < 1e-6 or abs(s - 0.5) < 1e-6
            away_ = s > 2.5 or s < 0.5
            c = WHITE if still else FREE if away_ else GRAV
            f_ = f * (bright[2] if still else bright[0] if away_ else bright[1])
            ax.plot(X(seg), np.full(len(seg), y), color=c, lw=3.0, alpha=0.45 * f_, solid_capstyle='round', zorder=5.4)
            ax.plot([X(now)], [y], 'o', ms=(8.5 + 5 * max(0.0, bright[2] - 1)) if still else 7.5, color=c, alpha=min(1, f_), mec='none', zorder=5.6)


# ------------------------------------------------------------------------------------------------------------- the graph

def dial(ax, x, y, lam, a, r=0.62):
    if a <= 0:
        return
    ax.add_patch(mp.Circle((x, y), r, fc='#161b26', ec=GREY, lw=2, alpha=a, zorder=6))
    e = math.pi / 2 - (EDGE - 5.2) / 2.2 * 1.9
    for v, c in ((EDGE, YELLOW),):
        g = math.pi / 2 - (v - 5.2) / 2.2 * 1.9
        ax.plot([x + r * 0.95 * math.cos(g), x + r * 1.25 * math.cos(g)], [y + r * 0.95 * math.sin(g), y + r * 1.25 * math.sin(g)], color=c,
                lw=3, alpha=a, zorder=6)
    g = math.pi / 2 - (lam - 5.2) / 2.2 * 1.9
    ax.plot([x, x + r * 0.8 * math.cos(g)], [y, y + r * 0.8 * math.sin(g)], color=WHITE, lw=4, alpha=a, zorder=7, solid_capstyle='round')


def lam_at(B):
    t = B.t
    s5 = B.s(5)
    return keyed(t, [(cue(B, 4, 'turn the dial'), 6.0), (cue(B, 4, 'the horizons meet') + 0.3, EDGE), (s5 + 0.1, EDGE), (s5 + 2.6, 3.55)])


def spin2_at(B):
    """The spin squared in the tilted graph: taken away and given back in beat 2."""
    t = B.t
    c = cue(B, 2, 'Take the spin')
    return keyed(t, [(c + 0.2, A2), (cue(B, 2, 'falls into') + 0.3, 0.0), (B.e(2) - 1.1, 0.0), (B.e(2) - 0.05, A2)])


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    heading(ax, 'The same curve is a black hole', B.win(0, 0) * at(t, 1.6, 0.6))
    if t < lost(B) + 1.7:
        act_one(fig, ax, t, B)
    if t >= lost(B) + 1.7 and t < B.s(7) + 1.4:
        act_corner(fig, ax, t, B)
    if t > B.s(7) - 0.2:
        act_zeros(fig, ax, t, B)


def lost(B):
    """When the picture of the bare ring gives way to the lost crossings."""
    return cue(B, 5, 'But the') - 0.3


def act_one(fig, ax, t, B):
    s1, s2, s3, s5 = B.s(1), B.s(2), B.s(3), B.s(5)
    cut, tilt = cue(B, 0, 'Cut both'), cue(B, 2, 'Tilt the') + 0.1
    lam = lam_at(B) if B.on(4) else 6.0
    M = lam / 4
    a2 = spin2_at(B) if B.on(2) and not B.on(3) else A2
    out = 1.0
    c5 = lost(B)
    away = 1 - ease((t - c5) / 0.9)                                 # what does not go on into the corner picture
    back = ease((t - c5 - 0.1) / 1.6)
    s = keyed(t, [(cut + 0.1, 1.0), (cut + 2.0, 2.0)])               # x = s r
    w = keyed(t, [(tilt, 0.0), (tilt + 2.2, 1.0), (c5 + 0.1, 1.0), (c5 + 1.7, 0.0)])          # the tilt, and back
    x0, y0, sx, sy, rmax = keyed(t, [(cut + 0.1, (1.5, 3.4, 13.0 / 6.4, 0.72, 6.4)), (cut + 2.0, (1.5, 3.4, 13.0 / 3.75, 1.02, 3.75)),
                                     (s1 - 0.3, (1.5, 3.4, 13.0 / 3.75, 1.02, 3.75)), (s1 + 1.0, (1.5, 4.7, 13.0 / 3.75, 0.85, 3.75)),
                                     (tilt, (1.5, 4.7, 13.0 / 3.75, 0.85, 3.75)), (tilt + 2.2, (1.5, 1.35, 13.0 / 3.75, 0.56, 3.75)),
                                     (s3, (1.5, 1.35, 13.0 / 3.75, 0.56, 3.75)), (s3 + 1.8, (0.9, 1.7, 1.42, 0.43, 3.75)),
                                     (c5 + 0.1, (0.9, 1.7, 1.42, 0.43, 3.75)), (c5 + 1.7, (3.26, 3.0, 2.6, 2.6, 2.6))])
    X = lambda r: x0 + sx * np.asarray(r, float)
    r = np.linspace(0, rmax, 500)
    val = ((s * r) ** 2 - 6.0 * s * r + 5.0) / s ** 2 if not B.on(2) else r * r - 2 * M * r + a2
    line = 2 * M * r * w
    Yc, Yl = y0 + sy * (val + line), np.full_like(r, y0) + sy * line
    top = 8.15 if t < s3 + 0.9 else 7.6
    vis = Yc <= top
    b1 = B.a(1, 1.0)
    small = ease((t - s3) / 1.8) * (1 - back)
    # floor
    ax.plot([X(0), X(rmax) + 0.2], [y0, y0], color=GREY if w < 0.5 else DIM, lw=2, alpha=out * at(t, 1.2, 0.8), zorder=2)
    ax.plot([X(0), X(0)], [y0 - 0.12, y0], color=DIM, lw=1.5, alpha=out * at(t, 1.2, 0.8))
    # shading: where the bowl is above the line light gets away, where the line is above it is carried in
    if b1 > 0:
        ax.fill_between(X(r), np.minimum(Yc, top), Yl, where=(Yc >= Yl) & (Yl <= top), color=FREE, alpha=0.13 * b1 * away, lw=0, zorder=1)
        ax.fill_between(X(r), Yc, Yl, where=Yc <= Yl, color=GRAV, alpha=0.24 * b1 * out, lw=0, zorder=1)
    # the line and the curve
    if w > 0:
        glow(ax, X(r), Yl, GRAV, a=out * ease(w * 2), lw=3.2 - 0.6 * small, r=2)
    cx_, cy_ = partial(X(r)[vis], Yc[vis], at(t, 1.7, 2.0))
    glow(ax, cx_, cy_, mix(WHITE, FREE, ease(w)), a=out * at(t, 1.7, 0.4), lw=4 - 1.0 * small, r=3)
    formula(ax, 8.0, 7.2, [(r'$x^2$', WHITE), (r'$\,-\,6x$', WHITE), (r'$\,+\,5$', WHITE)], a=at(t, 1.4, 0.7) * (1 - at(t, cut, 0.6)), size=42)
    opening(ax, t, X(5.0), X(1.0), y0)
    # the crossings
    d = (3.0 ** 2 - 5.0) if not B.on(2) else None
    if not B.on(2):
        hz = (5.0 / s, 1.0 / s)
    else:
        q = M * M - a2
        hz = (M + math.sqrt(q), M - math.sqrt(q)) if q > 0 else None
    if hz:
        for rr, c, nm in ((hz[0], GOLD, 'outer'), (hz[1], BLUE, 'inner')):
            yy = y0 + sy * 2 * M * rr * w
            near = math.exp(-((hz[0] - hz[1]) / 0.12) ** 2)                     # at the edge the two are one, on the mirror
            pop = float(t >= 2.4)
            glowdot(ax, X(rr), yy, mix(c, YELLOW, near), out * pop, ms=14 - 3 * small + 3 * near + 8 * math.exp(-((t - cue(B, 0, 'its two roots') - (0.1 if c == BLUE else 0.45)) / 0.22) ** 2))
            if w > 0.02 or b1 > 0:
                ax.plot([X(rr)] * 2, [y0, yy], color=c, lw=1.6, ls=(0, (4, 4)), alpha=0.7 * out, zorder=2)
    if s < 2 or t < s1 + 0.5:
        k = 1 - ease((t - s1) / 0.5)
        lab = lambda v: f'{v:.1f}' if abs(v - round(v)) > 0.04 else f'{v:.0f}'
        for rr, c in ((hz[0], GOLD), (hz[1], BLUE)):
            txt(ax, X(rr), y0 - 0.5, lab(rr), at(t, cue(B, 0, 'its two roots') - 0.1, 0.5) * k, size=30, color=c, ha='center')
        # the two distances, measured out from the centre
        td = cue(B, 0, 'two distances') - 0.1
        ka = at(t, td, 0.5) * k
        if ka > 0:
            glowdot(ax, X(0), y0, WHITE, ka, ms=12)
            txt(ax, X(0), y0 - 0.5, 'centre', ka, size=24, ha='center')
            for rr, c, yy, d in ((hz[1], BLUE, y0 - 1.05, 0.0), (hz[0], GOLD, y0 - 1.35, 0.25)):
                g = at(t, td + d, 1.9)
                ax.plot([X(0)] * 2, [yy - 0.13, yy + 0.13], color=c, lw=3, alpha=ka)
                arrow(ax, X(0), yy, X(0) + (X(rr) - X(0)) * g + 0.02, yy, a=ka, color=c, lw=4, head=20)
    # what is the curve doing there? a place runs along the line, and the curve stands above it or hangs below
    tp = cue(B, 0, 'So what is')
    pr = at(t, tp, 0.5) * (1 - at(t, cue(B, 1, 'Aim a flash') - 0.3, 0.5))
    if pr > 0:
        q = keyed(t, [(tp, 3.45), (tp + 2.3, 0.15), (cue(B, 1, 'Aim a flash') - 0.2, 2.5)])
        v = q * q - 3.0 * q + A2
        c = FREE if v > 0.02 else GRAV if v < -0.02 else WHITE
        ax.plot([X(q)] * 2, [y0, y0 + sy * v], color=c, lw=9, alpha=0.85 * pr, solid_capstyle='butt', zorder=4)
        glowdot(ax, X(q), y0 + sy * v, c, pr, ms=13, zorder=6)
        ax.plot([X(q)], [y0], 'o', ms=9, color=WHITE, alpha=pr, zorder=6)
    # light
    rv = B.win(1, 1)
    if rv > 0:
        c1 = lambda f_: cue(B, 1, f_)
        hw, dp, st = at(t, c1('Where the curve') + 0.2, 0.6), at(t, c1('Where it dips') + 0.1, 0.6), at(t, c1('At each') + 0.1, 0.6)
        river(ax, X, 0.95, 3.05, t, rv * at(t, c1('Aim a flash') - 0.3, 0.8), bright=(1 - 0.72 * dp, lerp(1 - 0.72 * hw, 1.0, dp) * (1 - 0.72 * st), 1 + st))
        for rr, c in ((hz[0], GOLD), (hz[1], BLUE)):
            ax.plot([X(rr)] * 2, [0.85, y0], color=c, lw=2.4, alpha=0.9 * rv * at(t, cue(B, 1, 'Aim a flash') - 0.3, 0.8), zorder=5)
        L = B.e(1) - s1
        txt(ax, X(3.12), 5.05, 'gets away', at(t, c1('the flash makes') - 0.1, 0.5) * rv * (1 - st), size=28, color=FREE, ha='center')
        txt(ax, X(1.5), 5.05, 'carried in', at(t, c1('even outgoing') - 0.1, 0.5) * rv * (1 - st), size=28, color=GRAV, ha='center')
        hh = at(t, c1("That's a horizon") - 0.2, 0.5) * rv
        txt(ax, X(2.5) + 0.15, 7.9, 'horizon', hh, size=28, color=GOLD, ha='center')
        txt(ax, X(0.5) + 0.15, 7.9, 'horizon', hh, size=28, color=BLUE, ha='left')
        for rr, c in ((2.5, GOLD), (0.5, BLUE)):
            ax.plot([X(rr)] * 2, [4.7, 7.55], color=c, lw=1.6, ls=(0, (4, 4)), alpha=0.7 * hh)
    # what the line and the bowl are
    tw = B.win(2, 2)
    if tw > 0:
        c2 = lambda f_: cue(B, 2, f_)
        a_line = at(t, c2('the pull') - 0.2, 0.6) * tw
        ang = math.degrees(math.atan2(sy * 2 * M, sx))
        ax.text(X(1.62), y0 + sy * 2 * M * 1.62 + 0.34, 'the pull of the mass', fontsize=28, color=GRAV, rotation=ang, ha='center', va='bottom',
                rotation_mode='anchor', alpha=a_line)
        # one place, two bars: the pull and what resists it. Out by the rim and in by the centre the green one is longer
        q = keyed(t, [(c2('The straight line'), 0.75), (c2('The bowl') - 0.1, 1.7), (c2('far out') - 0.1, 1.7), (c2('far out') + 0.9, 3.15), (c2('near the') - 0.1, 3.15),
                      (c2('near the') + 1.1, 0.12), (B.e(2), 0.12)])
        up = at(t, c2('The straight line') - 0.1, 0.6) * tw
        gr = at(t, c2('The bowl') - 0.1, 0.6) * tw
        for v, c, dx, g in ((2 * M * q, GRAV, -0.13, up), (q * q + a2, FREE, 0.13, gr)):
            ax.plot([X(q) + dx] * 2, [y0, y0 + sy * v * min(1, g / max(1e-6, tw))], color=c, lw=11, alpha=0.9 * g, solid_capstyle='butt', zorder=4.5)
        txt(ax, X(3.15) + 1.05, y0 + 2.2, 'room', at(t, c2('with sheer') - 0.1, 0.5) * tw, size=32, color=FREE, ha='center')
        txt(ax, X(0) - 0.2, y0 + 0.5 * sy * a2 + 0.12, 'spin', at(t, c2('with spin') - 0.1, 0.5) * tw * ease(a2 / 0.5), size=30, color=FREE, ha='right')
    # the hole itself
    if B.on(3):
        sw = ease((t - cue(B, 3, 'crossings round') + 0.1) / 2.4)
        fade = away
        if sw > 0:
            draw_hole(ax, M, SA, 10.75, 4.55, 1.16, t, al=fade, sweep=sw, yaw=0.0, pitch=0.42,
                      dust=at(t, cue(B, 3, 'where space') - 0.2, 1.2), shell=at(t, cue(B, 3, 'and around') - 0.2, 1.2))
        L = B.e(3) - s3
        k = B.win(3, 3)
        txt(ax, 10.75, 8.0, 'nothing can stand still in here', at(t, cue(B, 3, 'too fast') - 0.2, 0.6) * k, size=26, color=YELLOW, ha='center')
    # the dial, the angle and the thermometer
    if B.on(4):
        a4 = B.a(4, 0.8) * away
        dial(ax, 1.55, 6.95, lam, a4)
        if hz:
            dl = keyed(t, [(B.s(4), 1.0), (B.s(4) + 1.0, 1.0)])
            rr = hz[0]
            yy = y0 + sy * 2 * M * rr
            ang0 = math.atan2(sy * 2 * M, sx)
            ang1 = math.atan2(sy * 2 * rr, sx)
            R = 1.5
            th = np.linspace(ang0, ang1, 30)
            ax.add_patch(mp.Polygon(np.column_stack([np.append(X(rr) + R * np.cos(th), X(rr)), np.append(yy + R * np.sin(th), yy)]), closed=True,
                                    color=YELLOW, alpha=0.55 * a4, lw=0, zorder=6))
            ax.plot(X(rr) + R * np.cos(th), yy + R * np.sin(th), color=YELLOW, lw=3, alpha=a4, zorder=6)
        rp = hz[0] if hz else None
        kap = (hz[0] - hz[1]) / (2 * (rp * rp + A2)) if hz else 0.0
        thermometer(ax, 15.15, 2.2, 4.6, kap / 0.15, a4 * (1 - ease((t - s5 - 1.0) / 1.0)))
        L = B.e(4) - B.s(4)
        cold = at(t, cue(B, 4, 'the horizons meet') + 0.4, 0.6) * (1 - ease((t - s5 - 0.2) / 0.6))
        txt(ax, 10.75, 8.0, 'one horizon, no heat', cold, size=26, color=YELLOW, ha='center')
        bare = at(t, cue(B, 5, 'No horizon') - 0.1, 0.6) * away
        txt(ax, 10.75, 8.0, 'no horizon', bare, size=26, color=RED, ha='center')


def opening(ax, t, xg, xb, y0):
    """The dark disc and the pair on its rim that the last section left: the pair meets on the line and parts along it, to the two roots."""
    if t >= 2.4:
        return
    px, py, R = 4.2, 4.55, 3.6
    a = 1 - at(t, 0.9, 1.0)
    if a > 0:
        th = np.linspace(0, 2 * math.pi, 200)
        ax.add_patch(mp.Circle((px, py), R * 0.985, fc='#000000', ec='none', alpha=a, zorder=1))
        glow(ax, px + R * np.cos(th), py + R * np.sin(th), GOLD, a, lw=5, r=6, zorder=1.2)
    ph = 1.25 * (1 - at(t, 0.45, 0.9))
    go = at(t, 1.25, 1.1)
    for x1, c, sg in ((xg, GOLD, 1), (xb, BLUE, -1)):
        glowdot(ax, lerp(px + R * math.cos(ph), x1, go), lerp(py + sg * R * math.sin(ph), y0, go), c, 1.0, ms=lerp(18, 14, go), zorder=8)


def thermometer(ax, x, y, h, f, a):
    if a <= 0:
        return
    f = min(1.0, max(0.0, f))
    ax.add_patch(mp.FancyBboxPatch((x - 0.13, y), 0.26, h, boxstyle='round,pad=0.06,rounding_size=0.18', fc='#161b26', ec=GREY, lw=1.8, alpha=a, zorder=5))
    c = mix(BLUE, RED, f)
    ax.add_patch(mp.Rectangle((x - 0.11, y), 0.22, h * f, color=c, alpha=a, zorder=6))
    ax.add_patch(mp.Circle((x, y - 0.1), 0.3, fc=c if f > 0.01 else '#161b26', ec=GREY, lw=1.8, alpha=a, zorder=6))
    txt(ax, x, y + h + 0.4, 'heat', a, size=26, color=GREY, ha='center')


# --------------------------------------------------------------------------------------------- past the edge: the corner

def corner_state(B):
    """(M, a^2) through beats 5 and 6."""
    t = B.t
    s6, e6 = B.s(6), B.e(6)
    c = lambda f: cue(B, 6, f)
    M = keyed(t, [(s6, 3.55 / 4), (s6 + 1.4, 0.5)])
    a2 = keyed(t, [(s6, A2), (c('the horizons sit'), 0.0), (c('they meet') - 0.1, 0.0), (c('in the middle') + 0.3, 0.25), (c('turn the') + 0.2, 0.25), (e6 + 0.2, 1.25)])
    return M, a2


def act_corner(fig, ax, t, B):
    s5, e5, s6, s7 = B.s(5), B.e(5), B.s(6), B.s(7)
    a_in = 1.0
    a_out = 1 - ease((t - s7) / 1.2)
    al = a_in * a_out
    if al <= 0:
        return
    M, a2 = corner_state(B) if t > s6 else (3.55 / 4, A2)
    # the eye: first straight on, as the graph was; then round to the side; at the end straight down on the floor
    yaw, pitch, cx, cy, sc = keyed(t, [(lost(B) + 1.7, (0.0, 0.0, 5.6, 3.0, 2.6)), (cue(B, 5, 'off the real') + 0.2, (-0.55, 0.40, 7.6, 3.9, 2.9)),
                                       (s6 + 0.1, (-0.80, 0.44, 7.6, 3.9, 2.9)), (s6 + 2.0, (-0.62, 0.42, 7.2, 3.9, 3.3)),
                                       (B.e(6) - 2.2, (-0.55, 0.50, 7.2, 4.0, 3.3)), (B.e(6) + 0.6, (0.0, math.pi / 2, 7.0, 4.4, 2.6))])
    S = Scene3(rot3(yaw, pitch), cx, cy, sc)
    c0 = lerp(0.9, 0.5, ease((t - s6) / 1.4))                               # what sits at the middle of the frame
    pt = lambda x, h, y: S.project(np.stack(np.broadcast_arrays(np.asarray(x, float) - c0, np.asarray(h, float), -np.asarray(y, float)), -1))
    flat = 1 - ease((pitch - 0.9) / 0.6)
    turn = ease(abs(yaw) / 0.5) if t < s6 else 1.0
    if t > s6:
        turn = 1.0
    # the floor: the plane of complex distances
    gx, gy = np.linspace(c0 - 1.6, c0 + 1.6, 9), np.linspace(-1.4, 1.4, 8)
    for g in gx:
        q = pt(np.full(2, g), 0, np.array([-1.4, 1.4]))
        ax.plot(q[:, 0], q[:, 1], color=DIM, lw=0.8, alpha=0.45 * al * turn, zorder=1)
    for g in gy:
        q = pt(np.array([c0 - 1.6, c0 + 1.6]), 0, np.full(2, g))
        ax.plot(q[:, 0], q[:, 1], color=DIM, lw=0.8, alpha=0.45 * al * turn, zorder=1)
    lo = lerp(max(0.0, c0 - 1.6), c0 - 1.6, turn)                            # the graph began at the centre; the plane goes on
    q = pt(np.array([lo, c0 + 1.75]), 0, np.zeros(2))
    ax.plot(q[:, 0], q[:, 1], color=GREY, lw=2.2, alpha=al, zorder=2)
    # first curve over the real line
    x = np.linspace(max(lo, c0 - 1.55), c0 + 1.55, 200)
    h = x * x - 2 * M * x + a2
    ok = h < 1.75
    q = pt(x[ok], h[ok], np.zeros(ok.sum()))
    glow(ax, q[:, 0], q[:, 1], WHITE, a=al * (0.3 + 0.7 * flat), lw=3.6, r=2, zorder=4)
    # second curve, at right angles through the lowest point: r = M + i y
    y = np.linspace(-1.4, 1.4, 160)
    h2 = a2 - M * M - y * y
    a2nd = at(t, cue(B, 5, 'They turn') - 0.3, 1.5)
    ok = h2 > -1.5
    q = pt(np.full(ok.sum(), M), h2[ok], y[ok])
    below = h2[ok] < 0
    if a2nd > 0:
        n = len(q)
        m = int(n / 2 * a2nd)
        sl = slice(n // 2 - m, n // 2 + m)
        yy = np.where(below[sl], np.nan, q[sl, 1])
        zz = np.where(~below[sl], np.nan, q[sl, 1])
        glow(ax, q[sl, 0], yy, YELLOW, a=al, lw=3.6, r=2, zorder=4)
        ax.plot(q[sl, 0], zz, color=YELLOW, lw=2.6, alpha=0.55 * al, zorder=2.5)
    # where they meet the floor
    d = M * M - a2
    if d >= 0:
        P = [(M + math.sqrt(d), 0.0, GOLD), (M - math.sqrt(d), 0.0, BLUE)]
    else:
        P = [(M, math.sqrt(-d), GOLD), (M, -math.sqrt(-d), BLUE)]
    show = 1.0 if d >= 0 else a2nd
    for xr, yi, c in P:
        q = pt(np.array([xr]), 0, np.array([yi]))[0]
        glowdot(ax, q[0], q[1], c, al * show, ms=15, zorder=7)
    if t > s6 and d < 0:                                                    # the track they leave
        q = pt(np.full(2, M), 0, np.array([-math.sqrt(-d), math.sqrt(-d)]))
        ax.plot(q[:, 0], q[:, 1], color=YELLOW, lw=4, alpha=0.9 * al, zorder=5)
    # words
    k5 = at(t, cue(B, 5, 'as a mirror') - 0.1, 0.5) * (1 - ease((t - s6 - 0.2) / 0.6))
    if k5 > 0:
        q = pt(np.array([M]), 0, np.array([math.sqrt(max(0, -d))]))[0]
        txt(ax, q[0] + 0.45, q[1] + 0.25, 'a mirror pair', k5, size=28, color=WHITE)
    if t > s6:
        L = B.e(6) - s6
        over = 1 - ease((pitch - 1.0) / 0.35)
        k = at(t, cue(B, 6, 'at zero') - 0.2, 0.5) * al * over
        for v, c in ((0, GREY), (1, GREY)):
            q = pt(np.array([v]), 0, np.array([0.0]))[0]
            txt(ax, q[0], q[1] - 0.5, str(v), k, size=30, color=c, ha='center')
        q = pt(np.array([0.5]), 0, np.array([0.0]))[0]
        txt(ax, q[0] + 0.32, q[1] - 0.42, '½', at(t, cue(B, 6, 'in the middle') - 0.1, 0.5) * al * over, size=34, color=YELLOW, ha='left')
        spin_gauge(ax, 14.0, 3.0, math.sqrt(a2) / 0.5, ease((t - s6 - 1.6) / 0.8) * al * flat)


def spin_gauge(ax, x, y, f, a):
    """How far round: the spin over the limit."""
    if a <= 0:
        return
    h = 3.6
    ax.plot([x, x], [y, y + h], color=GREY, lw=3, alpha=a, solid_capstyle='round')
    ax.plot([x, x], [y, y + min(h, h * f / 2.5)], color=PURPLE, lw=9, alpha=a, solid_capstyle='round')
    yl = y + h / 2.5
    ax.plot([x - 0.35, x + 0.35], [yl, yl], color=YELLOW, lw=3, alpha=a)
    txt(ax, x + 0.5, yl, 'the limit', a, size=23, color=YELLOW)
    txt(ax, x, y - 0.45, 'spin', a, size=26, color=PURPLE, ha='center')


# -------------------------------------------------------------------------------------------------------- the line's zeros

@lru_cache(maxsize=1)
def weight(n=8001):
    """Laugesen's kernel F (Riemann's, F(x) = 4 Phi(2x)) on -1..1."""
    x = np.linspace(-1.0, 1.0, n)
    F = np.zeros(n)
    for m in range(1, 8):
        F += (2 * math.pi ** 2 * m ** 4 * np.exp(9 * np.abs(x)) - 3 * math.pi * m ** 2 * np.exp(5 * np.abs(x))) * np.exp(-math.pi * m ** 2 * np.exp(4 * np.abs(x)))
    return x, 4 * F


def solution(lam):
    """The second part of his solution at the height lam, v = i W / u with u = sqrt F e^(i lam x) and W the running sum of u^2 from the left; in units of
    1 / (2 lam) of the first part's top. To the right of the middle W is the whole sum less what is still to come, so a whole sum of nought is seen exactly."""
    x, F = weight()
    f = F * np.exp(2j * lam * x)
    b = (f[1:] + f[:-1]) / 2 * (x[1] - x[0])
    left, right = np.concatenate([[0], np.cumsum(b)]), np.concatenate([np.cumsum(b[::-1])[::-1], [0]])
    W = np.where(x < 0, left, b.sum() - right)
    return x, 1j * W / (np.sqrt(F) * np.exp(1j * lam * x)) * 2 * lam / math.sqrt(F[len(F) // 2])


def fading(ax, t, lam, a):
    """The solution at the height lam: it always fades to the left; to the right it runs away, unless lam is a zero. Returns whether it fades at both ends."""
    x0, w, y0, h = 11.9, 4.9, 2.95, 1.18                                    # the middle, the scale along, the middle line and the size
    x, v = solution(lam)
    m = np.abs(x) < 0.69
    x, v = x[m][::4], v[m][::4]
    ax.plot([x0 - 0.70 * w, x0 + 0.70 * w], [y0, y0], color=DIM, lw=1.4, alpha=a, zorder=2)
    env = np.minimum(np.abs(v), 1.27)
    y = (v * np.exp(1.3j * t)).real                                         # a constant phase, let run: the solution times a number
    out = np.nonzero((np.abs(v) > 1.27) & (x > 0.2))[0]
    k = out[0] if len(out) else len(x)
    ax.fill_between(x0 + w * x[:k], y0 - h * env[:k], y0 + h * env[:k], color=TEAL, alpha=0.13 * a, lw=0, zorder=2)
    glow(ax, x0 + w * x[:k], y0 + h * y[:k], TEAL, a, lw=3, r=2, zorder=4)
    away = (x[:k] > 0.30) & (np.abs(v[:k]) > 0.12)                          # the part that runs away, in red
    if away.any() and k < len(x):
        ax.plot(x0 + w * x[:k][away], y0 + h * y[:k][away], color=RED, lw=4.2, alpha=a, zorder=5, solid_capstyle='round')
        ax.fill_between(x0 + w * x[:k][away], y0 - h * env[:k][away], y0 + h * env[:k][away], color=RED, alpha=0.30 * a, lw=0, zorder=3)
    return k == len(x)

def act_zeros(fig, ax, t, B):
    s7, e7, s8, e8 = B.s(7), B.e(7), B.s(8), B.e(8)
    tb = cue(B, 8, 'What a spinning') - 0.5                                 # the ring comes to the middle and gets its horizons back
    c_eq, c_fade, c_ex = (cue(B, 8, f) for f in ('A new equation', 'fade at both', 'exactly those'))

    def ring_at(t):                                                         # the ring makes room for the equation's solution
        up = at(t, c_eq - 0.5, 0.9)
        return 11.9, lerp(4.75, 6.05, up), lerp(2.45, 1.55, up)
    al = ease((t - s7 + 0.1) / 1.2) * (1 - at(t, tb, 0.7))
    ts, z, zeros = zdata()
    if al > 0:
        # straight down on the floor; the height scale shrinks until the first zeros come into view
        ky = math.exp(keyed(t, [(s7 + 0.4, math.log(2.6)), (s7 + 3.4, math.log(0.232))]))
        kx = keyed(t, [(s7 + 0.4, 2.6), (s7 + 3.4, 2.2)])
        cx = keyed(t, [(s7 + 0.4, 7.0), (s7 + 3.4, 5.0)])
        y0 = keyed(t, [(s7 + 0.4, 4.4), (s7 + 3.4, 1.35)])
        X = lambda s: cx + kx * (np.asarray(s, float) - 0.5)
        Y = lambda g: y0 + ky * np.asarray(g, float)
        ax.fill_betweenx([0, 9], X(0), X(1), color=YELLOW, alpha=0.05 * al, lw=0)
        for v in (0, 1):
            ax.plot([X(v)] * 2, [0, 9], color=DIM, lw=1.5, alpha=al)
        ax.plot([X(-1.5), X(2.5)], [Y(0)] * 2, color=GREY, lw=2, alpha=al)
        ax.plot([X(0.5)] * 2, [0, 9], color=YELLOW, lw=3, alpha=0.9 * al)
        for v, sz, c in ((0, 28, GREY), (0.5, 32, YELLOW), (1, 28, GREY)):
            txt(ax, X(v) + (0.12 if v == 0.5 else 0), Y(0) - 0.42, '½' if v == 0.5 else str(v), al, size=sz, color=c, ha='center' if v != 0.5 else 'left')
        # the pair climbs: gold up, blue down; it stops at the first zero, then runs on
        g1 = zeros[0]
        g = keyed(t, [(s7 + 0.4, 1.0), (cue(B, 7, 'So each zero') + 0.5, g1), (cue(B, 7, 'The higher') - 0.1, g1), (max(s8 + 1.0, c_eq - 0.3), 33.5)])
        top = Y(g)
        m = ts <= g
        amp = 0.62 * (1 - 0.0 * g)
        ax.plot(X(0.5) + amp * z[m], Y(ts[m]), color=TEAL, lw=2.6, alpha=0.95 * al * ease((t - s7 - 1.0) / 1.5), zorder=3)
        for k, gz in enumerate(zeros):
            if gz <= g + 1e-6 and gz < 34:
                f = min(1.0, max(0.0, (g - gz) / 0.5)) if k else 1.0
                hit = math.exp(-((g - gz) / 0.5) ** 2)
                glowdot(ax, X(0.5), Y(gz), WHITE, al, ms=12 + 8 * hit, r=3, zorder=7)
                ax.plot([X(0.5)], [Y(gz)], 'o', ms=22 + 10 * hit, mfc='none', mec=GOLD, mew=2.2, alpha=al, zorder=7)
        glowdot(ax, X(0.5), top, GOLD, al, ms=15, zorder=6)
        if Y(-g) > 0:
            glowdot(ax, X(0.5), Y(-g), BLUE, al, ms=15, zorder=6)
        wv = ease((t - s7 - 3.0) / 1.0) * al * (1 - at(t, s8, 0.6))
        txt(ax, X(0) - 0.25, Y(5.0), 'zeta along the line', wv, size=25, color=TEAL, ha='right')
        txt(ax, X(0) - 0.25, Y(g1), 'a zero', at(t, cue(B, 7, 'So each zero') + 0.4, 0.4) * al * (1 - at(t, s8, 0.6)), size=28, color=WHITE, ha='right')
        # the hole at that spin: a bare ring
        rx, ry, R = ring_at(t)
        fa = at(t, cue(B, 7, 'one of those') - 0.2, 0.9) * al
        spin = math.sqrt(0.25 + g * g) / 0.5
        th = np.linspace(0, 2 * math.pi, 200)
        glow(ax, rx + R * np.cos(th), ry + 0.42 * R * np.sin(th), RED, a=fa * (t < tb), lw=3.4, r=3)
        lim = R / spin
        ax.add_patch(mp.Ellipse((rx, ry), 2 * lim, 0.84 * lim, fc=YELLOW, alpha=0.85 * fa, lw=0, zorder=6))
        for k in range(18):
            p = -t * 2.3 + 2 * math.pi * k / 18
            tail = np.linspace(0.32, 0, 10) + p
            q = np.column_stack([rx + (R + 0.45) * np.cos(tail), ry + 0.42 * (R + 0.45) * np.sin(tail)])
            c = np.concatenate([np.tile(rgb(PURPLE), (9, 1)), (np.linspace(0, 1, 9) * fa)[:, None]], 1)
            ax.add_collection(LineCollection(np.stack([q[:-1], q[1:]], 1), colors=c, linewidths=3, zorder=5))
        words = 1 - at(t, c_eq - 0.5, 0.5)
        txt(ax, rx, ry - 0.48, 'limit', fa * words, size=23, color=YELLOW, ha='center')
        txt(ax, rx, ry - 2.0, f'spin: {spin:.1f} times the limit', fa * words, size=26, color=WHITE, ha='center')
        # what is an identity, what is a claim
        k = ease((t - s8 - 0.3) / 0.8) * al * (1 - at(t, c_eq, 0.6))
        txt(ax, rx, 8.0, 'a lost horizon at every height: an identity', k, size=25, color=GREEN, ha='center')
        k = at(t, cue(B, 8, 'We claim') - 0.2, 0.6) * al
        txt(ax, rx, 7.70, "that they are the hole's own: a claim, open", k, size=24, color=RED, ha='center')
        # the new equation: a height is tried, and its solution drawn. It fades on the right only at a zero
        ea = at(t, c_eq - 0.1, 0.7) * al
        if ea > 0:
            tries = [(c_eq, 17.6), (c_fade - 0.1, zeros[1]), (c_fade + 0.8, zeros[1]), (c_ex + 0.2, zeros[2]), (c_ex + 0.7, zeros[2]), (c_ex + 1.6, zeros[3])]
            lam = keyed(t, tries)
            near = math.exp(-(min(abs(lam - z_) for z_ in zeros) / 0.12) ** 2)
            both = fading(ax, t, lam, ea)
            ax.plot([X(0.5) + 0.35, 8.3], [Y(lam), 3.6], color=TEAL, lw=2, ls=(0, (4, 4)), alpha=0.7 * ea, zorder=5)
            glowdot(ax, X(0.5), Y(lam), TEAL, ea, ms=15 + 6 * near, r=3, zorder=8)
            txt(ax, 8.55, 4.75, 'a solution', ea, size=24, color=TEAL)
            txt(ax, 15.3, 4.75, 'fades at both ends' if both else 'runs away', ea, size=24, color=GREEN if both else RED, ha='right')
            txt(ax, 9.75, 1.12, 'only at a zero: proved', ea * at(t, c_ex - 0.1, 0.5), size=25, color=GREEN)
            txt(ax, 15.3, 8.45, 'equation: R. S. Laugesen, 2026', ea, size=20, color=GREY, ha='right')
    # back to the spinning hole: the bare ring slides to the middle and its horizons close round it again. The next section takes it up from here
    if t > tb:
        go = at(t, tb, 1.1)
        rx, ry, R = ring_at(tb)
        cx, cy, R = lerp(rx, 8.0, go), lerp(ry, 4.5, go), lerp(R, SA * 1.25, go)
        ring = 1 - at(t, tb + 0.9, 0.4)
        if ring > 0:
            th = np.linspace(0, 2 * math.pi, 200)
            glow(ax, cx + R * np.cos(th), cy + 0.42 * R * np.sin(th), RED, a=ring, lw=3.4, r=3)
        draw_hole(ax, 1.5, SA, cx, cy, lerp(1.25, 1.42, ease((t - tb - 0.8) / (B.e(8) + 0.9 - tb - 0.8))), t, al=at(t, tb + 0.8, 0.3), sweep=at(t, tb + 0.8, 1.7), pitch=0.42,
                  dust=at(t, tb + 2.1, 0.8), shell=at(t, tb + 1.8, 0.8))
