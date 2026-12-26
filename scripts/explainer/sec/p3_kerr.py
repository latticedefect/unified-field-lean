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
- why those spins and no others: that they are the hole's own levels -> README, claim 4: a claim, open
Changed from the last cut: the ergosphere, horizons and ring were ellipses with made-up radii and are now Kerr's; the thermometer had a made-up
scale and is now kappa; "hole of a zero" is now shown as where the over-spun horizons go, with the whole line, and the claim is separated from
the identity.
"""
from kit import *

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
    "That much is an identity, true of every point on the line. Why just those spins? We claim they're the hole's own levels, and that's open. "
    "What a spinning hole surely has is energy you can take out.",
]

A2 = 1.25                       # spin squared of the hole of the prime five: q/4
SA = math.sqrt(A2)
EDGE = 2 * math.sqrt(5)
GRAV = RED                      # what focuses
FREE = GREEN                    # what lets light out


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


def river(ax, X, y0, y1, t, al):
    """Lanes of flashes aimed outward, all let go together from evenly spaced distances, in the world x of the distance axis X(r)."""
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
            c = WHITE if still else FREE if (s > 2.5 or s < 0.5) else GRAV
            ax.plot(X(seg), np.full(len(seg), y), color=c, lw=3.0, alpha=0.45 * f, solid_capstyle='round', zorder=5.4)
            ax.plot([X(now)], [y], 'o', ms=8.5 if still else 7.5, color=c, alpha=f, mec='none', zorder=5.6)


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
    s4, e4, s5 = B.s(4), B.e(4), B.s(5)
    return keyed(t, [(s4 + 0.8, 6.0), (s4 + 0.72 * (e4 - s4), EDGE), (s5 + 0.1, EDGE), (s5 + 2.6, 3.55)])


def spin2_at(B):
    """The spin squared in the tilted graph: taken away and given back in beat 2."""
    t = B.t
    s, e = B.s(2), B.e(2)
    L = e - s
    return keyed(t, [(s + 0.70 * L, A2), (s + 0.84 * L, 0.0), (s + 0.90 * L, 0.0), (e - 0.05, A2)])


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    heading(ax, 'The same curve is a black hole', B.win(0, 0))
    if t < B.s(5) + 4.6:
        act_one(fig, ax, t, B)
    if t >= B.s(5) + 4.6 and t < B.s(7) + 1.4:
        act_corner(fig, ax, t, B)
    if t > B.s(7) - 0.2:
        act_zeros(fig, ax, t, B)


def act_one(fig, ax, t, B):
    s1, s2, s3, s5 = B.s(1), B.s(2), B.s(3), B.s(5)
    lam = lam_at(B) if B.on(4) else 6.0
    M = lam / 4
    a2 = spin2_at(B) if B.on(2) and not B.on(3) else A2
    out = 1.0
    away = 1 - ease((t - (s5 + 2.9)) / 0.9)                                 # what does not go on into the corner picture
    back = ease((t - (s5 + 3.0)) / 1.6)
    s = keyed(t, [(B.s(0) + 4.3, 1.0), (B.s(0) + 6.6, 2.0)])               # x = s r
    w = keyed(t, [(s2 + 0.9, 0.0), (s2 + 3.2, 1.0), (s5 + 3.0, 1.0), (s5 + 4.6, 0.0)])          # the tilt, and back
    x0, y0, sx, sy, rmax = keyed(t, [(B.s(0) + 4.3, (1.5, 3.4, 13.0 / 6.4, 0.72, 6.4)), (B.s(0) + 6.6, (1.5, 3.4, 13.0 / 3.75, 1.02, 3.75)),
                                     (s1 - 0.3, (1.5, 3.4, 13.0 / 3.75, 1.02, 3.75)), (s1 + 1.0, (1.5, 4.7, 13.0 / 3.75, 0.85, 3.75)),
                                     (s2 + 0.9, (1.5, 4.7, 13.0 / 3.75, 0.85, 3.75)), (s2 + 3.2, (1.5, 1.35, 13.0 / 3.75, 0.56, 3.75)),
                                     (s3, (1.5, 1.35, 13.0 / 3.75, 0.56, 3.75)), (s3 + 1.8, (0.9, 1.7, 1.42, 0.43, 3.75)),
                                     (s5 + 3.0, (0.9, 1.7, 1.42, 0.43, 3.75)), (s5 + 4.6, (3.26, 3.0, 2.6, 2.6, 2.6))])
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
    ax.plot([X(0), X(rmax) + 0.2], [y0, y0], color=GREY if w < 0.5 else DIM, lw=2, alpha=out, zorder=2)
    ax.plot([X(0), X(0)], [y0 - 0.12, y0 + (top - y0) * (0.0 + 0.0)], color=DIM, lw=1.5, alpha=out)
    # shading: where the bowl is above the line light gets away, where the line is above it is carried in
    if b1 > 0:
        ax.fill_between(X(r), np.minimum(Yc, top), Yl, where=(Yc >= Yl) & (Yl <= top), color=FREE, alpha=0.13 * b1 * away, lw=0, zorder=1)
        ax.fill_between(X(r), Yc, Yl, where=Yc <= Yl, color=GRAV, alpha=0.24 * b1 * out, lw=0, zorder=1)
    # the line and the curve
    if w > 0:
        glow(ax, X(r), Yl, GRAV, a=out * ease(w * 2), lw=3.2 - 0.6 * small, r=2)
    cx_, cy_ = partial(X(r)[vis], Yc[vis], B.q(0, 0.1, 2.0))
    glow(ax, cx_, cy_, mix(WHITE, FREE, ease(w)), a=out * B.a(0, 0.4), lw=4 - 1.0 * small, r=3)
    formula(ax, 8.0, 7.2, [(r'$x^2$', WHITE), (r'$\,-\,6x$', WHITE), (r'$\,+\,5$', WHITE)], a=B.a(0, 0.8) * (1 - ease((t - B.s(0) - 4.2) / 0.8)), size=40)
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
            pop = B.q(0, 2.2 if c == BLUE else 2.7, 0.5)
            glowdot(ax, X(rr), yy, mix(c, YELLOW, near), out * pop, ms=14 - 3 * small + 3 * near)
            if w > 0.02 or b1 > 0:
                ax.plot([X(rr)] * 2, [y0, yy], color=c, lw=1.6, ls=(0, (4, 4)), alpha=0.7 * out, zorder=2)
    if s < 2 or t < s1 + 0.5:
        k = 1 - ease((t - s1) / 0.5)
        lab = lambda v: f'{v:.1f}' if abs(v - round(v)) > 0.04 else f'{v:.0f}'
        for rr, c in ((hz[0], GOLD), (hz[1], BLUE)):
            txt(ax, X(rr), y0 - 0.5, lab(rr), B.q(0, 2.7, 0.6) * k, size=28, color=c, ha='center')
        txt(ax, X(rmax), y0 - 0.45, 'distance from the centre', ease((t - B.s(0) - 5.8) / 1.0) * k, size=22, color=GREY, ha='right')
    # light
    rv = B.win(1, 1)
    if rv > 0:
        river(ax, X, 0.95, 3.05, t, rv)
        for rr, c in ((hz[0], GOLD), (hz[1], BLUE)):
            ax.plot([X(rr)] * 2, [0.85, y0], color=c, lw=2.4, alpha=0.9 * rv, zorder=5)
        L = B.e(1) - s1
        txt(ax, X(3.12), 5.05, 'gets away', B.q(1, 0.30 * L, 0.8) * rv, size=24, color=FREE, ha='center')
        txt(ax, X(1.5), 5.05, 'carried in', B.q(1, 0.48 * L, 0.8) * rv, size=24, color=GRAV, ha='center')
        hh = B.q(1, 0.80 * L, 0.8) * rv
        txt(ax, X(2.5) + 0.15, 7.9, 'horizon', hh, size=24, color=GOLD, ha='center')
        txt(ax, X(0.5) + 0.15, 7.9, 'horizon', hh, size=24, color=BLUE, ha='left')
        for rr, c in ((2.5, GOLD), (0.5, BLUE)):
            ax.plot([X(rr)] * 2, [4.7, 7.55], color=c, lw=1.6, ls=(0, (4, 4)), alpha=0.7 * hh)
    # what the line and the bowl are
    tw = B.win(2, 2)
    if tw > 0:
        L = B.e(2) - s2
        a_line = B.q(2, 0.18 * L, 0.8) * tw
        rr = 2.95
        ang = math.degrees(math.atan2(sy * 2 * M, sx))
        ax.text(X(1.62), y0 + sy * 2 * M * 1.62 + 0.34, 'the pull of the mass', fontsize=26, color=GRAV, rotation=ang, ha='center', va='bottom',
                rotation_mode='anchor', alpha=a_line)
        a_room = B.q(2, 0.42 * L, 0.8) * tw
        txt(ax, X(3.42), y0 + 2.9, 'room', a_room, size=30, color=FREE, ha='center')
        arrow(ax, X(3.42), y0 + 3.35, X(3.42), min(top, y0 + sy * (3.42 ** 2 + a2)) - 0.1, a=a_room, color=FREE, lw=3, head=20)
        a_spin = B.q(2, 0.55 * L, 0.8) * tw
        hsp = sy * a2
        if hsp > 0.05:
            arrow(ax, X(0) - 0.0, y0, X(0), y0 + hsp, a=a_spin, color=FREE, lw=4, head=18)
        txt(ax, X(0) - 0.25, y0 + 0.5 * hsp + 0.05, 'spin', a_spin * ease(hsp / 0.3), size=28, color=FREE, ha='right')
    # the hole itself
    if B.on(3):
        sw = ease((t - s3 - 0.8) / 2.6)
        fade = away
        if sw > 0:
            draw_hole(ax, M, SA, 10.75, 4.55, 1.16, t, al=fade, sweep=sw, yaw=0.0, pitch=0.42,
                      dust=ease((t - s3 - 3.0) / 1.5), shell=ease((t - s3 - 2.2) / 1.4))
        L = B.e(3) - s3
        k = B.win(3, 3)
        txt(ax, 10.75, 8.0, 'nothing can stand still in here', B.q(3, 0.62 * L, 0.8) * k, size=22, color=YELLOW, ha='center')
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
        cold = ease((t - B.s(4) - 0.74 * L) / 0.6) * (1 - ease((t - s5 - 0.2) / 0.6))
        txt(ax, 10.75, 8.0, 'one horizon, no heat', cold, size=26, color=YELLOW, ha='center')
        bare = ease((t - s5 - 1.2) / 0.7) * away
        txt(ax, 10.75, 8.0, 'no horizon', bare, size=26, color=RED, ha='center')


def thermometer(ax, x, y, h, f, a):
    if a <= 0:
        return
    f = min(1.0, max(0.0, f))
    ax.add_patch(mp.FancyBboxPatch((x - 0.13, y), 0.26, h, boxstyle='round,pad=0.06,rounding_size=0.18', fc='#161b26', ec=GREY, lw=1.8, alpha=a, zorder=5))
    c = mix(BLUE, RED, f)
    ax.add_patch(mp.Rectangle((x - 0.11, y), 0.22, h * f, color=c, alpha=a, zorder=6))
    ax.add_patch(mp.Circle((x, y - 0.1), 0.3, fc=c if f > 0.01 else '#161b26', ec=GREY, lw=1.8, alpha=a, zorder=6))
    txt(ax, x, y + h + 0.4, 'heat', a, size=22, color=GREY, ha='center')


# --------------------------------------------------------------------------------------------- past the edge: the corner

def corner_state(B):
    """(M, a^2) through beats 5 and 6."""
    t = B.t
    s6, e6 = B.s(6), B.e(6)
    L = e6 - s6
    M = keyed(t, [(s6, 3.55 / 4), (s6 + 1.4, 0.5)])
    a2 = keyed(t, [(s6, A2), (s6 + 1.6, 0.0), (s6 + 0.42 * L, 0.0), (s6 + 0.62 * L, 0.25), (s6 + 0.70 * L, 0.25), (e6 + 0.2, 1.25)])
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
    yaw, pitch, cx, cy, sc = keyed(t, [(s5 + 4.6, (0.0, 0.0, 5.6, 3.0, 2.6)), (s5 + 7.8, (-0.62, 0.42, 7.6, 3.9, 2.9)),
                                       (s6 + 1.4, (-0.62, 0.42, 7.2, 3.9, 3.3)),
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
    a2nd = ease((t - (s5 + 6.0)) / 1.6)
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
    k5 = ease((t - (e5 - 2.6)) / 0.8) * (1 - ease((t - s6 - 0.2) / 0.6))
    if k5 > 0:
        q = pt(np.array([M]), 0, np.array([math.sqrt(max(0, -d))]))[0]
        txt(ax, q[0] + 0.45, q[1] + 0.25, 'a mirror pair', k5, size=26, color=WHITE)
    if t > s6:
        L = B.e(6) - s6
        over = 1 - ease((pitch - 1.0) / 0.35)
        k = ease((t - s6 - 1.8) / 0.8) * al * over
        for v, c in ((0, GREY), (1, GREY)):
            q = pt(np.array([v]), 0, np.array([0.0]))[0]
            txt(ax, q[0], q[1] - 0.5, str(v), k, size=30, color=c, ha='center')
        q = pt(np.array([0.5]), 0, np.array([0.0]))[0]
        txt(ax, q[0] + 0.32, q[1] - 0.42, '½', ease((t - s6 - 0.56 * L) / 0.6) * al * over, size=34, color=YELLOW, ha='left')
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
    txt(ax, x + 0.5, yl, 'the limit', a, size=20, color=YELLOW)
    txt(ax, x, y - 0.45, 'spin', a, size=24, color=PURPLE, ha='center')


# -------------------------------------------------------------------------------------------------------- the line's zeros

def act_zeros(fig, ax, t, B):
    s7, e7, s8, e8 = B.s(7), B.e(7), B.s(8), B.e(8)
    L8 = e8 - s8
    al = ease((t - s7 + 0.1) / 1.2) * (1 - ease((t - (s8 + 0.66 * L8)) / 1.0))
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
        g = keyed(t, [(s7 + 0.4, 1.0), (s7 + 0.62 * (e7 - s7), g1), (s7 + 0.80 * (e7 - s7), g1), (s8 + 0.45 * L8, 33.5)])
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
        wv = ease((t - s7 - 3.0) / 1.0) * al
        txt(ax, X(0) - 0.25, Y(5.0), 'zeta along the line', wv, size=22, color=TEAL, ha='right')
        txt(ax, X(0) - 0.25, Y(g1), 'silent', ease((t - s7 - 0.62 * (e7 - s7)) / 0.5) * al, size=24, color=WHITE, ha='right')
        # the hole at that spin: a bare ring
        rx, ry = 11.9, 4.75
        fa = ease((t - s7 - 2.4) / 1.2) * al
        spin = math.sqrt(0.25 + g * g) / 0.5
        th = np.linspace(0, 2 * math.pi, 200)
        R = 2.45
        glow(ax, rx + R * np.cos(th), ry + 0.42 * R * np.sin(th), RED, a=fa, lw=3.4, r=3)
        lim = R / spin
        ax.add_patch(mp.Ellipse((rx, ry), 2 * lim, 0.84 * lim, fc=YELLOW, alpha=0.85 * fa, lw=0, zorder=6))
        for k in range(18):
            p = -t * 2.3 + 2 * math.pi * k / 18
            tail = np.linspace(0.32, 0, 10) + p
            q = np.column_stack([rx + (R + 0.45) * np.cos(tail), ry + 0.42 * (R + 0.45) * np.sin(tail)])
            c = np.concatenate([np.tile(rgb(PURPLE), (9, 1)), (np.linspace(0, 1, 9) * fa)[:, None]], 1)
            ax.add_collection(LineCollection(np.stack([q[:-1], q[1:]], 1), colors=c, linewidths=3, zorder=5))
        txt(ax, rx, ry - 0.45, 'limit', fa, size=20, color=YELLOW, ha='center')
        txt(ax, rx, ry - 2.0, f'spin: {spin:.1f} times the limit', fa, size=26, color=WHITE, ha='center')
        # what is an identity, what is a claim
        k = ease((t - s8 - 0.3) / 0.8) * al
        txt(ax, rx, 8.0, 'a lost horizon at every height: an identity', k, size=24, color=GREEN, ha='center')
        k = ease((t - s8 - 0.30 * L8) / 0.8) * al
        txt(ax, rx, 7.35, 'why these heights: a claim, open', k, size=24, color=RED, ha='center')
    # back to the spinning hole
    b = ease((t - (s8 + 0.70 * L8)) / 1.2)
    if b > 0:
        draw_hole(ax, 1.5, SA, 8.0, 4.5, lerp(1.25, 1.42, ease((t - (s8 + 0.7 * L8)) / 5.0)), t, al=b, pitch=0.42, dust=1.0)
