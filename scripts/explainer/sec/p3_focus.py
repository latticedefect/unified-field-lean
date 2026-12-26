"""Focus, and repeat. One runaway law: light that begins to converge must focus; water runs by the same law; a steady source and the quadratic
decides whether anything can rest; twist lifts a bundle off the line and saves it. Zoom and twist together make a picture that repeats inside
itself; glue one repeat and it is a torus, and a universe's history is a path on one. A lens and a gap then make every move of the half-plane.

Claims (T = theorem of the tree, C = classical, S = the same shape only):
- Converging light cannot be followed past 2/|theta(0)|, and matter only shortens that -> T Vendor/Whole/Dec25/PenroseFocusing/Focusing.lean:83
  penrose_focusing, with Raychaudhuri's equation and "matter focuses" (R >= 0) as hypotheses; in empty space it is attained -> T :98 sachs_solution
- "The faster the rays close in, the faster the closing grows": rho' = rho^2 -> T :57 focusing. In water the gradient A of the velocity along a
  path has A' = -A^2 - (Hessian of the pressure) + viscosity, so B = -A has B' = B^2 + ... -> C; the pressure term has no sign -> C. The tree proves
  nothing about solutions of Navier-Stokes. The drop on screen: the model with pressure pushing equally all round (restricted
  Euler), where the self-feeding shape is the flattening drop, not the lengthening one -> C, a model
- Light aimed outward stands still at the two horizons and falls inward between them -> T Vendor/Whole/Dec25/PenroseFocusing/HorizonCollapse.lean:144 one_number,
  :136 opening_eq; Focusing.lean:277 trapped_iff. Drawn: M = 3/2, a = sqrt 5/2, the hole of lambda = 6, q = 5, in the time v - r
- What rests under y' = y^2 - lambda y + q is a horizon, r = y/2 -> T RicciFocus.lean:222 horizon_flow; past the edge every solution of this law (light aimed outward, not things in general) runs away in finite time
  -> T RicciFocus.lean:204 forever_iff, :187 life_of_energy. As the dial turns the picture passes from the hole's own speed to this law; same resting places
- Twist: rho0/(1 - rho0 s) is infinite at a real s exactly when rho0 is real -> T Focusing.lean:108 twist_never_focuses. Straight rays on a hyperboloid -> C
- The bundle is a point tau, a length s of space is tau + s, focus = 0, width = |tau| -> T Lens.lean:71 flight_smul, :85 bench_never_focuses
- With a steady source inside the edge the point circles the root above the line, for ever -> C (the flow is a one-parameter group in SL(2, R)), with :85
- Light leaving a spinning hole goes out along rho e^((kappa + i Omega) s), rho its distance from the horizon, and after a full turn it is the same,
  larger by e^(2 pi kappa/Omega) -> T HoleComplexTime/ComplexTime.lean:141 ray_turn; :334 every_step_occurs (a hole with the step 4: a/M = 0.9765). That
  Kerr's outgoing principal light does this just outside the horizon -> C, integrated here from the metric: 4.0000 for one turn, to leading order in rho.
  It is light that does this; someone hovering beside the hole sees a sky of one size. The flashes drawn are a made-up pattern of light
- The staircase that never ends -> T Vendor/Whole/Dec25/PenroseFigures/ImpossibleStaircase.lean:120 hole_staircase, :136 kerr_impossible, :146
  every_staircase_is_a_hole
- The claimed collapse of water repeats smaller and turned -> S, claimed and unreviewed (arXiv:2612.09131, section 11); not the same equation
- One step with its rims glued is a torus -> C (the punctured plane modulo a scaling); its nome is one over the step -> T HoleComplexTime/ComplexTime.lean:326
  turn_is_nome; it is square exactly when pull and spin are equal, M^2 = 2a^2 -> T :273 equal_rates_iff (with every_point)
- The flat universe of light and vacuum energy, a'^2 = a^4 + 1 in conformal time, runs round a closed path on y^2 = x^3 - 4x -> T AeonCurve/Epochs.lean:34 constraint_iff_epoch,
  :90 aeonCurve_zero; that this curve is the square torus -> C (j = 1728; T TwoHorizons.lean:410 corner_j at the corner i). The same shape, not a map
  between the two space-times
- Finite conformal time from the bang to infinity -> T AeonCurve/Length.lean:72 aeon_length; HoleComplexTime/GaussMean.lean:294 aeon_life, pi/agm(2, sqrt 2)
- Which circle of the torus carries the path is a choice of origin; the mirror universe (Boyle and Turok) is the opposite circle, not drawn
- The step to the next universe is half a turn, and two bring you home -> T AeonCurve/Crossover.lean:164 epochPoint_crossover, :205 bang_add_bang, :221 two_crossovers;
  that there is a next universe -> Penrose's proposal, not established;
  in it the universes never come back: what closes after two steps is the path on the curve, not the history of the world
- One unit gap and one unit lens make every move of the modular group -> T Lens.lean:144 unit_bench; the tiling -> C
- The two horizons are the points i r+/a, i r-/a -> T HoleComplexTime/TwoHorizons.lean:72 flip_swaps_horizons
Changed from the last cut: the section is new.
"""
from kit import *
from sec.p1_fluids import arms_rgb, grid, heat, STEP

TITLE = 'Focus, and repeat'
BEATS = [
    "Take a bundle of light that has begun to converge. In flat, empty space you can say exactly where it meets. Ordinary matter can only "
    "bend the rays further in, so they meet even sooner.",
    "It is a loop like the whirl's. The faster the rays close in, the faster the closing grows. A drop of water follows the same law, with pressure "
    "in place of matter. But pressure can push either way, and that is part of why water is harder.",
    "Near a black hole, light cones tip, until light aimed outward stands still. It stands in two places, the two horizons: the roots of our "
    "quadratic. Turn the dial. They meet at the edge, and leave the line. Now no light aimed outward can stand still, and all of it runs away.",
    "What saves a bundle is twist. Let the rays turn a little as they go, and they slide past one another: a narrow waist, and the bundle opens again.",
    "Twist is a second direction. An untwisted bundle is a point sliding along a line, straight into the focus. Twist lifts it off the line, and it "
    "passes over. The two lost roots left the line the same way.",
    "Now let zoom and turn go together. Watch light creep away from the edge of a spinning hole. After every full turn the picture is the same, only "
    "larger: a staircase that never ends. The claimed collapse of water has that shape too, smaller at every step, with its arms moved on.",
    "Cut out one step, and glue its two rims, since they carry the same picture. You get a torus, and zooming forever is just going round it.",
    "When the hole's pull and spin are equal, that torus is a square, rolled up. The history of a flat universe of light and vacuum energy runs round "
    "the same square torus. By light's own clock, from the Big Bang to infinite size is half a turn. In Penrose's idea the other half is the next "
    "universe. On this torus, two steps bring you back to the start.",
    "One last machine: a row of lenses. A gap slides the bundle's point along, a lens swings it round. One standard gap and one standard lens, in every "
    "order, carry a single tile over the whole half-plane. That is where the two horizons live, and where we go next.",
]


# ------------------------------------------------------------------------------------------------------------- a bundle of light

def rays(ax, S, pos, a, color=GREEN, n=24, lw=1.7):
    """n rays given by pos(angle) -> (m, 3); the far ones fainter."""
    for th in np.linspace(0, 2 * math.pi, n + 1)[:-1]:
        q = S.project(pos(th))
        k = np.concatenate([[0], np.nonzero(np.diff(np.sign(q[:, 2])))[0] + 1, [len(q) - 1]])
        for i, j in zip(k[:-1], k[1:]):
            if j > i:
                front = q[(i + j) // 2, 2] > 0
                ax.plot(q[i:j + 1, 0], q[i:j + 1, 1], color=color, lw=lw, alpha=a * (0.75 if front else 0.32), zorder=4 if front else 2, solid_capstyle='round')


def ring(ax, S, x, r, a, color=GREEN, lw=2.4, ph=0.0):
    c = np.linspace(0, 2 * math.pi, 73)
    q = S.project(np.column_stack([np.full(73, x), r * np.cos(c), r * np.sin(c)]))
    glow(ax, q[:, 0], q[:, 1], color, a, lw=lw, r=2, zorder=5)


XS = np.linspace(-6.0, 7.2, 400)                  # along the axis; empty space focuses at x = 5


@lru_cache(maxsize=64)
def width(mass):
    """The width of the bundle, w'' = -K w, with K a clump of matter of strength `mass` round x = -1.2; w(-6) = 1, aimed at x = 5."""
    h = XS[1] - XS[0]
    K = mass * 0.085 * np.exp(-((XS + 1.2) / 1.0) ** 2)
    w, v = np.empty_like(XS), -1 / 11.0
    w[0] = 1.0
    for i in range(1, len(XS)):
        v -= h * K[i - 1] * w[i - 1]
        w[i] = w[i - 1] + h * v
    k = int(np.argmax(w <= 0)) if (w <= 0).any() else len(XS) - 1
    return w, XS[k - 1] + h * w[k - 1] / max(1e-9, w[k - 1] - w[k])


def focusing(ax, ui, t, B):
    a = B.a(0, 0.8) * (1 - B.q(1, 0.0, 0.8))
    if a <= 0:
        return
    L = B.e(0) - B.s(0)
    m = round(B.q(0, 0.60 * L, 0.27 * L), 2)
    S = Scene3(rot3(0.30 - 0.012 * (t - B.s(0)), 0.22), 8.0, 4.6, 1.12, persp=0.03)
    W0 = 2.5
    run = B.q(0, -0.8, 5.4)
    def bundle(w, xf, al, upto=1.0, color=GREEN):
        xe = lerp(-6.0, xf, upto)
        x = np.linspace(-6.0, xe, 80)
        r = W0 * np.interp(x, XS, w)
        rays(ax, S, lambda th: np.column_stack([x, r * math.cos(th), r * math.sin(th)]), al, color=color)
        return xe
    w0, x0 = width(0.0)
    w1, x1 = width(m)
    if m > 0:
        bundle(w0, x0, a * 0.22, color=GREY)
        q = S.project(np.array([[x0, 0, 0]]))[0]
        ax.plot([q[0]], [q[1]], 'o', ms=17, mfc='none', mec=GREY, mew=2, alpha=a, zorder=5)
        txt(ui, q[0], q[1] - 0.7, 'without matter', a * m, size=20, color=GREY, ha='center', slide=0)
        c = S.project(np.array([[-1.2, 0, 0]]))[0]
        rng = np.random.default_rng(2)
        for x_, y_, z_ in rng.normal(0, 0.62, (110, 3)):
            p = S.project(np.array([[-1.2 + x_, y_, z_]]))[0]
            ax.plot([p[0]], [p[1]], 'o', ms=5 + 3 * rng.random(), color=GOLD, alpha=0.5 * a * m, mec='none', zorder=3)
        txt(ui, c[0], 1.45, 'matter', a * m, size=22, color=GOLD, ha='center', slide=0)
    bundle(w1, x1, a, upto=run)
    for k in range(6):
        f = ((t - B.s(0)) * 0.20 + k / 6) % 1.0
        x = lerp(-6.0, x1, f)
        if f < run:
            ring(ax, S, x, W0 * np.interp(x, XS, w1), a * min(1, 8 * f) * min(1, 8 * (1 - f)))
    q = S.project(np.array([[x1, 0, 0]]))[0]
    glowdot(ax, q[0], q[1], RED, a * B.q(0, 4.4, 0.5), ms=12, r=4, zorder=8)
    txt(ui, q[0], q[1] + 0.65, 'focus', a * B.q(0, 4.6, 0.6), size=24, color=RED, ha='center', slide=0)


# ------------------------------------------------------------------------------------------------------------- the same law twice

def same_law(ax, ui, t, B):
    a = B.q(1, 0.6, 0.9) * (1 - B.q(2, 0.0, 0.8))
    if a <= 0:
        return
    L = B.e(1) - B.s(1)
    T = 6.6
    u = ((t - B.s(1) - 1.2) / T)
    lap = max(0.0, u)
    u = lap % 1.0 if lap < 2 else 0.35 + 0.0 * lap
    left = max(0.012, 1 - u / 0.94)
    lx, rx, cy, R = 4.2, 11.8, 5.35, 2.0
    # light, seen end on: straight rays keep their speed, so the width falls evenly and the rate, speed over width, runs away
    th = np.linspace(0, 2 * math.pi, 25)[:-1]
    for k in range(5):
        r = R * 0.5 ** k
        ax.add_patch(mp.Circle((lx, cy), r, fc='none', ec=DIM, lw=1.1, alpha=0.8 * a))
    r = R * left
    ax.scatter(lx + r * np.cos(th), cy + r * np.sin(th), s=46, color=GREEN, alpha=a, lw=0, zorder=5)
    c = np.linspace(0, 2 * math.pi, 90)
    glow(ax, lx + r * np.cos(c), cy + r * np.sin(c), GREEN, a, lw=2, r=2, zorder=4)
    # water: a drop in the model where pressure pushes equally all round: two sides grow as 1/left, the third falls as left^2 (the camera
    # pulls back once the drop fills its half of the frame)
    g = 1 / left
    S = Scene3(rot3(0.45, 0.42), rx, cy, min(1.0, 2.3 * left), persp=0.0)
    v, w = np.meshgrid(np.linspace(0, 2 * math.pi, 45), np.linspace(0, math.pi, 25))
    r0 = 1.15
    S.surface(r0 * g * np.cos(v) * np.sin(w), r0 * left ** 2 * np.cos(w), r0 * g * np.sin(v) * np.sin(w), BLUE, a=0.99)
    S.draw(ax, a, zorder=4)
    # one clock for both: each block halves the time that is left
    x0, x1, y = 5.0, 11.0, 2.62
    for k in range(8):
        b0, b1 = 1 - 2.0 ** -k, 1 - 2.0 ** -(k + 1)
        ax.add_patch(mp.Rectangle((x0 + (x1 - x0) * b0, y), (x1 - x0) * (b1 - b0) * 0.97, 0.2, fc='none', ec=DIM, lw=1, alpha=a))
        d = 1 - left
        if d > b0:
            ax.add_patch(mp.Rectangle((x0 + (x1 - x0) * b0, y), (x1 - x0) * (min(b1, d) - b0) * 0.97, 0.2, color=heat(k / 5), alpha=a, lw=0))
    ax.plot([x1, x1], [y - 0.1, y + 0.3], color=RED, lw=2.5, alpha=a)
    e = B.q(1, 0.42 * L, 0.8)
    formula(ui, lx, 1.5, [(r'$B\,^\prime=$ ', WHITE), (r'$B^2$', RED), (r' $+$ matter', GOLD)], a * B.q(1, 2.0, 0.8), size=30)
    formula(ui, rx, 1.5, [(r'$B\,^\prime=$ ', WHITE), (r'$B^2$', RED), (r' $+$ pressure, friction', TEAL)], a * e, size=30)
    txt(ui, lx, 8.0, 'light, seen end on', a, size=22, color=GREEN, ha='center', slide=0)
    txt(ui, rx, 8.0, 'a drop of water (model)', a, size=22, color=BLUE, ha='center', slide=0)
    txt(ui, 8.0, 3.2, 'B: how fast the neighbours close in', a * B.q(1, 2.4, 0.8), size=20, color=GREY, ha='center', slide=0)
    f = B.q(1, 0.66 * L, 0.8) * a                  # matter pushes one way only, pressure both ways
    for k in range(4):
        q = math.pi / 4 + k * math.pi / 2
        cs, sn = math.cos(q), math.sin(q)
        arrow(ax, lx + 2.95 * cs, cy + 2.35 * sn, lx + 2.25 * cs, cy + 1.75 * sn, f, color=GOLD, lw=3.4, head=22, zorder=7)
        s = math.sin(2.3 * (t - B.s(1)))
        if abs(s) > 0.12:
            m, d = 2.75, 0.45 * s
            arrow(ax, rx + (m + d) * cs, cy + (m + d) * 0.72 * sn, rx + (m - d) * cs, cy + (m - d) * 0.72 * sn, f * min(1, 2 * abs(s)), color=TEAL, lw=3.4, head=22, zorder=7)


# ------------------------------------------------------------------------------------------------------- cones, horizons, the dial

Q5 = 5.0


def horizons(ax, ui, t, B):
    a = B.q(2, 0.5, 0.9) * (1 - B.q(3, 0.0, 0.8))
    if a <= 0:
        return
    L = B.e(2) - B.s(2)
    on = B.q(2, 1.7, 2.6)                          # the hole is switched on
    edge = 2 * math.sqrt(Q5)
    lam = keyed(t, [(B.s(2) + 0.53 * L, 6.0), (B.s(2) + 0.69 * L, edge), (B.s(2) + 0.77 * L, edge), (B.s(2) + 0.90 * L, 4.0)])
    law = B.q(2, 0.50 * L, 1.2)                    # from the speed of light in v - r to the bare law r' = c Delta(r)
    M, sp = on * lam / 4, on * math.sqrt(Q5) / 2
    D = lambda r: r * r - 2 * M * r + sp * sp
    x0, dx = 1.3, 3.05
    X = lambda r: x0 + dx * r
    yb, yt = lerp(1.0, 3.35, law), 7.75
    Rm, H = 4.45, 2.35
    Y = lambda h: yb + (yt - yb) * h / H
    speed = lambda r: D(r) * ((1 - law) / (r * r + 2 * M * r + sp * sp + 1e-9) + law * 0.8)
    # outgoing rays, all at once
    r = np.linspace(0.06, 4.4, 34)
    n = 90
    P = np.empty((n, len(r)))
    P[0] = r
    h = H / (n - 1)
    for i in range(1, n):
        r1 = P[i - 1]
        k1 = speed(r1)
        r2 = np.clip(r1 + h * speed(np.clip(r1 + 0.5 * h * k1, 0.0, 9)), 0.0, 9.0)
        P[i] = r2
    hh = np.linspace(0, H, n)
    for j in range(len(r)):
        m = (P[:, j] < Rm) & (P[:, j] > 0.02)
        k = n if m.all() else int(np.argmin(m))
        if k > 1:
            ax.plot(X(P[:k, j]), Y(hh[:k]), color=GREEN, lw=1.5, alpha=0.42 * a, zorder=3)
            f = ((t - B.s(2)) * 0.30 + 0.37 * j) % 1.0
            i = f * (n - 1)
            if i < k - 1:
                i0 = int(i)
                p = P[i0, j] + (P[i0 + 1, j] - P[i0, j]) * (i - i0)
                ax.plot([X(p)], [Y(i * h)], 'o', ms=6, color=GREEN, alpha=0.95 * a, mec='none', zorder=5)
    # the cones: between light sent inward (-1, 1) and light sent outward (its speed, 1)
    c = a * (1 - law)
    if c > 0:
        for hc in (0.35, 0.95, 1.55):
            for rc in np.arange(0.22, 4.4, 0.33):
                f = D(rc) / (rc * rc + 2 * M * rc + sp * sp)
                ln = 0.60
                v1 = np.array([-1, 1]) / math.sqrt(2)
                v2 = np.array([f, 1]) / math.hypot(f, 1)
                o = np.array([X(rc), Y(hc)])
                col = GREEN if D(rc) > 0 else RED
                ax.add_patch(mp.Polygon([o, o + ln * v1, o + ln * v2], closed=True, fc=col, ec=WHITE, lw=0.8, alpha=0.55 * c, zorder=4))
    d = M * M - sp * sp
    st = B.q(2, 4.2, 0.9)
    lab = 1 - B.q(2, 0.60 * L, 0.8)
    if d > 1e-6:
        for s_, col, nm in ((1, GOLD, 'outer horizon'), (-1, BLUE, 'inner horizon')):
            rh = M + s_ * math.sqrt(d)
            glow(ax, [X(rh)] * 2, [lerp(yb, 2.1, law), yt], mix(YELLOW, col, min(1, 2.2 * math.sqrt(d))), a * st, lw=3.6, r=2, zorder=6)
            txt(ui, X(rh) + (0.18 if s_ > 0 else 0.18), 8.1, nm, a * st * lab, size=20, color=col, slide=0, ha='left')
    # the quadratic itself, under its resting places
    if law > 0:
        b = a * law
        y0, sc = 2.1, 0.72
        ax.plot([X(0), X(Rm)], [y0, y0], color=DIM, lw=1.8, alpha=b)
        rr = np.linspace(0, Rm, 200)
        v = D(rr)
        m = v * sc < 1.25
        glow(ax, X(rr[m]), y0 + sc * v[m], WHITE, b, lw=2.8, r=2)
        if d >= 0:
            for s_, col in ((1, GOLD), (-1, BLUE)):
                glowdot(ax, X(M + s_ * math.sqrt(d)), y0, mix(YELLOW, col, min(1, 2.2 * math.sqrt(max(d, 0)))), b, ms=11, zorder=8)
        else:                                      # past the edge: M +- i sqrt(-d), on the same scale, off the line
            for s_, col in ((1, GOLD), (-1, BLUE)):
                ax.plot([X(M)] * 2, [y0, y0 + s_ * dx * math.sqrt(-d)], color=mix(YELLOW, col, min(1, 3 * math.sqrt(-d))), lw=2, alpha=0.6 * b, ls=(0, (2, 3)), zorder=7)
                glowdot(ax, X(M), y0 + s_ * dx * math.sqrt(-d), mix(YELLOW, col, min(1, 3 * math.sqrt(-d))), b, ms=11, zorder=8)
        e = B.q(2, 0.86 * L, 0.7)
        txt(ui, X(1.12), 8.1, 'no outward light can rest', b * e, size=24, color=RED, ha='center', slide=0)
        w = B.q(2, 0.66 * L, 0.5) * (1 - B.q(2, 0.79 * L, 0.5))
        txt(ui, X(M), 8.1, 'the edge', b * w, size=24, color=YELLOW, ha='center', slide=0)
    txt(ui, 15.4, lerp(0.85, 1.75, law), 'distance from the centre', a, size=18, color=GREY, ha='right', slide=0)


# ---------------------------------------------------------------------------------------------------------- twist, and the half-plane

def twisted(ax, ui, t, B):
    a = B.q(3, 0.5, 0.9) * (1 - B.q(5, 0.0, 0.8))
    if a <= 0:
        return
    L3, L4 = B.e(3) - B.s(3), B.e(4) - B.s(4)
    h = 1.15 * B.q(3, 2.6, 0.42 * L3)              # the lift of the point: 0 is the cone
    up = B.q(4, 0.0, 1.4)                          # the bundle moves up, and the half-plane comes in under it, x over x
    sc, cy = lerp(1.12, 0.92, up), lerp(4.5, 6.35, up)
    S = Scene3(rot3(lerp(0.34, 0.0, up), lerp(0.24, 0.16, up)), 8.0, cy, sc, persp=0.03 * (1 - up))
    k = lerp(0.46, 0.34, up)
    x = np.linspace(-6, 6, 61)
    gone = B.q(4, 0.62 * L4, 1.0)
    def pos(th):
        z = np.exp(1j * th) * k * (x + 1j * h) * np.exp(-1j * math.atan2(h, -6.0))
        return np.column_stack([x, z.real, z.imag])
    rays(ax, S, pos, a * (1 - gone), n=28)
    run = ((t - B.s(3)) * 0.17) % 1.0
    if not B.on(4):
        for j in range(4):
            f = (run + j / 4) % 1.0
            xr = -6 + 12 * f
            ring(ax, S, xr, k * abs(complex(xr, h)), a * min(1, 8 * f, 8 * (1 - f)))
    q0 = S.project(np.array([[0, 0, 0]]))[0]
    glowdot(ax, q0[0], q0[1], RED, a * (1 - ease(h / 0.35)), ms=12, r=4, zorder=8)
    w = ease((h - 0.5) / 0.6) * (1 - up)
    ring(ax, S, 0, k * h, a * w, color=GOLD, lw=3)
    txt(ui, q0[0], q0[1] - 1.55, 'a waist, no focus', a * w, size=24, color=GOLD, ha='center', slide=0)
    if up <= 0:
        return
    b = a * B.q(4, 0.7, 1.0)
    y0, s2 = lerp(1.75, 3.0, gone), lerp(sc, 1.55, gone)
    ax.plot([8 - 6.6 * sc, 8 + 6.6 * sc], [y0, y0], color=GREY, lw=2, alpha=b)
    glowdot(ax, 8, y0, RED, b, ms=12, r=4, zorder=8)
    txt(ui, 8.0, y0 - 0.5, 'focus', b * (1 - gone), size=22, color=RED, ha='center', slide=0)
    p = B.q(4, 1.6, 0.44 * L4)                     # the same moment above and below
    s = -5.6 + 10.6 * p
    c = b * (1 - gone)
    ax.plot([8 - 5.6 * sc, 8 + 5.6 * sc], [y0 + h * sc] * 2, color=GOLD, lw=1.6, alpha=0.45 * c, ls=(0, (5, 4)))
    glowdot(ax, 8 + s * sc, y0 + h * sc, GOLD, c, ms=13, zorder=9)
    ax.plot([8, 8 + s * sc], [y0, y0 + h * sc], color=GOLD, lw=2, alpha=0.7 * c, zorder=6)
    g = min(s, 0.0)
    fl = 1 - ease((s - 0.0) / 0.6)
    glowdot(ax, 8 + g * sc, y0, GREEN, c * fl, ms=11, zorder=7)
    ring(ax, S, s, k * abs(complex(s, h)), c, color=GOLD, lw=3.4)
    ax.plot([8 + s * sc] * 2, [y0 + h * sc + 0.25, cy - k * abs(complex(s, h)) * sc - 0.1], color=GOLD, lw=1.2, alpha=0.5 * c, ls=(0, (2, 3)))
    txt(ui, 8 - 5.9 * sc, y0 + h * sc + 0.42, 'with twist', c, size=22, color=GOLD, slide=0)
    txt(ui, 8 - 5.9 * sc, y0 - 0.42, 'without', c, size=22, color=GREEN, slide=0)
    if gone > 0:                                   # a steady source inside the edge: tau' = 1 + l tau + q tau^2; its root is off the line
        e = b * gone
        l_, q_ = 2 / 3, 5 / 9                        # in the units of the picture; l^2 < 4 q
        be = math.sqrt(4 * q_ - l_ * l_) / 2
        root = complex(-l_ / (2 * q_), be / q_)
        z = lambda tau: (8 + s2 * tau.real, y0 + s2 * tau.imag)
        tt = np.linspace(0, math.pi / be, 160)
        def flow(tau0, tm):
            m = np.tan(be * np.asarray(tm, float) + 1e-7)
            A, B_, C, D_ = 1 + l_ / (2 * be) * m, m / be, -q_ / be * m, 1 - l_ / (2 * be) * m
            return (A * tau0 + B_) / (C * tau0 + D_)
        for f in (0.86, 0.68, 0.5, 0.36):
            u, v = z(flow(complex(root.real, root.imag * f), tt))
            ax.plot(u, v, color=GREEN, lw=1.6, alpha=0.5 * e, zorder=4)
        for j, f in enumerate((0.86, 0.68, 0.5, 0.36)):
            u, v = z(flow(complex(root.real, root.imag * f), 0.55 * (t - B.s(4)) + 1.3 * j))
            glowdot(ax, float(u), float(v), GREEN, e, ms=8, r=2, zorder=8)
        lift = B.q(4, 0.64 * L4, 1.3)
        for sg, col in ((1, GOLD), (-1, BLUE)):
            u, v = z(complex(root.real + sg * 1.5 * (1 - lift), sg * root.imag * lift))
            glowdot(ax, u, v, col, e * (1 if sg > 0 else 1 - 0.5 * lift), ms=13, zorder=9)
        u, v = z(root)
        txt(ui, u - 2.9, v + 0.15, 'the root, off the line', e * lift, size=22, color=GOLD, ha='right', slide=0)


# ----------------------------------------------------------------------------------------------- zoom and turn: light off a hole, and the torus

SKY = 4.0                                        # the step: after one turn the light is this much further from the edge


@lru_cache(maxsize=None)
def flashes():
    """Flashes of light round the hole in one step of the staircase, as (u, v): distance from the edge 4^u, angle v; five of them make a figure."""
    rng = np.random.default_rng(8)
    u, v = rng.random(40), rng.uniform(0, 2 * math.pi, 40)
    s = 0.4 + 1.6 * rng.random(40) ** 3
    kite = np.array([(0.16, 0.62), (0.42, 0.98), (0.88, 0.86), (0.74, 1.62), (0.42, 0.98)])
    return u, v, s, kite


HEAD = 2                                         # the flash of the figure whose path is drawn bright


def creep(ax, ui, t, B):
    """Light just outside the edge of a spinning hole, from above: angle, and distance from the edge. The hole is drawn first, then shrunk to a point,
    so that what is left is distance from the edge alone; in that picture the pull zooms, the spin turns, and one turn is one step."""
    a = B.q(5, 0.4, 0.9) * (1 - B.q(6, 0.6, 0.9))
    if a <= 0:
        return
    L = B.e(5) - B.s(5)
    turn = B.q(5, 0.6, 0.40 * L) + B.q(5, 0.40 * L + 2.2, 0.27 * L)          # one turn, a pause to compare, another turn
    sh = B.q(5, 0.66 * L, 1.0) * (1 - B.q(6, 0.0, 0.9))
    cut = B.q(6, 0.0, 0.6)
    cx, cy, R = lerp(8.0, 5.0, sh), 4.5, 3.75
    Rh = 1.9 * (1 - B.q(5, 0.17 * L, 0.17 * L))
    U, V, sz, kite = flashes()
    rad = lambda u: Rh + (R - Rh) * SKY ** (np.asarray(u, float) - 1.0)
    ax.add_patch(mp.Circle((cx, cy), R, fc='#10141f', ec=DIM, lw=1.6, alpha=a, zorder=1))
    ph = turn % 1.0
    for k in range(9):                             # the paths the light keeps to
        u = np.linspace(-5, 1, 500)
        v = kite[HEAD, 1] + 2 * math.pi * (u - kite[HEAD, 0] + k / 9)
        ax.plot(cx + rad(u) * np.cos(v), cy + rad(u) * np.sin(v), color=GREEN, lw=1.1, alpha=0.30 * a, zorder=2)
    for j in range(-5, 2):
        u, v = U + j + ph, V + 2 * math.pi * turn
        m = u < 1.0
        far = SKY ** (u[m] - 1.0)
        ax.scatter(cx + rad(u[m]) * np.cos(v[m]), cy + rad(u[m]) * np.sin(v[m]), s=(sz[m] * 12 * far + 1.5) * 2.4, color=GREEN, alpha=0.9 * a, lw=0, zorder=4)
        ku, kv = kite[:, 0] + j + ph, kite[:, 1] + 2 * math.pi * turn
        m = ku < 1.0
        if m.any():
            x, y = cx + rad(ku) * np.cos(kv), cy + rad(ku) * np.sin(kv)
            f = 1.0 if m.all() else 0.45
            w = float(SKY ** (ku.mean() - 1.0))
            ax.plot(x[m], y[m], color=WHITE, lw=0.8 + 2.4 * w, alpha=0.9 * a * f, zorder=5)
            ax.scatter(x[m], y[m], s=6 + 70 * w, color=WHITE, alpha=a * f, lw=0, zorder=6)
    q = np.linspace(-4.5, 0, 500)
    uu, vv = kite[HEAD, 0] + ph + q, kite[HEAD, 1] + 2 * math.pi * (turn + q)
    m = uu < 1.0
    glow(ax, cx + rad(uu[m]) * np.cos(vv[m]), cy + rad(uu[m]) * np.sin(vv[m]), GREEN, 0.9 * a, lw=2.4, r=2, zorder=3)
    if Rh > 0.02:                                  # the hole itself
        ax.add_patch(mp.Circle((cx, cy), Rh, fc='#000000', ec=GOLD, lw=3.2, alpha=a, zorder=7))
        ar = np.linspace(0, 1.5, 40) + 2 * math.pi * turn
        ax.plot(cx + 0.72 * Rh * np.cos(ar), cy + 0.72 * Rh * np.sin(ar), color=GOLD, lw=2.4, alpha=0.8 * a, zorder=8)
        e = ar[-1]
        arrow(ax, cx + 0.72 * Rh * math.cos(e), cy + 0.72 * Rh * math.sin(e), cx + 0.72 * Rh * math.cos(e + 0.22), cy + 0.72 * Rh * math.sin(e + 0.22), 0.8 * a, color=GOLD,
              lw=2.4, head=16 * Rh / 1.9 + 1, zorder=8)
    glowdot(ax, cx, cy, GOLD, a * ease(1 - Rh / 0.5) * (1 - cut), ms=6, r=2, zorder=8)
    ang = np.linspace(0, 2 * math.pi * ph, 60)
    ax.plot(cx + (R + 0.18) * np.cos(math.pi / 2 + ang), cy + (R + 0.18) * np.sin(math.pi / 2 + ang), color=YELLOW, lw=4, alpha=a * (1 - cut), zorder=6)
    ps = B.q(5, 0.40 * L + 0.5, 0.4) * (1 - B.q(5, 0.40 * L + 2.6, 0.5))
    txt(ui, cx + R + 0.4, 6.6, 'one full turn:', a * ps, size=24, color=YELLOW, slide=0)
    txt(ui, cx + R + 0.4, 6.05, 'the same picture,', a * ps, size=24, color=YELLOW, slide=0)
    txt(ui, cx + R + 0.4, 5.5, 'larger', a * ps, size=24, color=YELLOW, slide=0)
    ce = B.q(5, 0.22 * L, 0.6) * (1 - B.q(5, 0.40 * L, 0.6)) * a
    txt(ui, cx + R + 0.4, 4.75, 'distance counted', ce, size=20, color=GOLD, slide=0)
    txt(ui, cx + R + 0.4, 4.3, "from the hole's edge", ce, size=20, color=GOLD, slide=0)
    b = a * sh
    if b > 0:                                      # the claimed collapse, from outside, with its own step
        lx, ly, r = 12.7, 4.9, 2.35
        X, Y = grid(260, 260, -r, r, -r, r)
        s = STEP * (2.0 + (t - B.s(5) - 0.6 * L) / 1.4)
        im = arms_rgb(X, Y, math.exp(-s), r0=6.0, px=2 * r / 260)
        al = np.clip((r - np.hypot(X, Y)) / 0.1, 0, 1) * b
        ax.imshow(np.concatenate([im, al[..., None]], axis=2), extent=(lx - r, lx + r, ly - r, ly + r), origin='lower', zorder=2, interpolation='bilinear')
        txt(ui, lx, 2.05, 'water, as claimed', b, size=22, color=BLUE, ha='center', slide=0)
        txt(ui, lx, 1.55, 'the same shape, another equation', b, size=20, color=GREY, ha='center', slide=0)
    txt(ui, 0.6, 8.35, 'light leaving a spinning hole', B.q(5, 0.6, 0.8) * (1 - B.q(5, 0.62 * L, 0.6)) * a, size=24, color=YELLOW, slide=0)


def ring_shape(c, S, n=61, ratio=None):
    """The cross-section of the annulus 1 <= |w| <= S curled by a share c into a circle: radii and heights at the zoom shares u, for a torus of
    revolution whose shape (small way round / long way round, in the flat metric) is log S / 2 pi."""
    u = np.linspace(0, 1, n)
    sh = math.log(S) / (2 * math.pi)               # = r / sqrt(R^2 - r^2)
    Rr = math.sqrt(1 + 1 / sh ** 2)                # R / r
    ph = np.linspace(-math.pi, math.pi, 2001)
    f = 1 / (Rr + np.sin(ph))
    F = np.concatenate([[0], np.cumsum(0.5 * (f[1:] + f[:-1]))])
    phc = np.interp(u, F / F[-1], ph)
    xf = (S ** u - 1) / (S - 1)
    x = xf + (phc / (2 * math.pi) + 0.5 - xf) * c
    Rm0, W0 = (S + 1) / 2, S - 1
    Rm = Rm0
    W = W0 + (2 * math.pi * Rm / Rr - W0) * c
    if c < 1e-4:
        return Rm + W * (x - 0.5), np.zeros(n)
    rho = W / (2 * math.pi * c)
    an = c * math.pi * (2 * x - 1)
    return Rm + rho * np.sin(an), rho * (np.cos(an) - 1) + rho * (1 - math.cos(c * math.pi)) / 2


def aeon_curve(n=400):
    """a(eta) for a'^2 = a^4 + 1 from the bang, and the length of the aeon: eta(a) = int_0^a da / sqrt(a^4 + 1)."""
    A, G = 2.0, math.sqrt(2.0)
    for _ in range(40):
        A, G = (A + G) / 2, math.sqrt(A * G)
    T = math.pi / A
    ps = np.linspace(0, math.pi / 2, 4001)[:-1]
    aa = np.tan(ps)
    d = (1 + aa ** 2) / np.sqrt(aa ** 4 + 1)
    eta = np.concatenate([[0], np.cumsum(0.5 * (d[1:] + d[:-1]) * np.diff(ps))])
    return eta, aa, T


def torus(ax, ui, t, B):
    a = B.q(6, 0.7, 0.9) * (1 - B.q(8, 0.0, 0.8))
    if a <= 0:
        return
    L6, L7 = B.e(6) - B.s(6), B.e(7) - B.s(7)
    c = B.q(6, 0.26 * L6, 0.42 * L6)
    eq = B.q(7, 0.6, 3.4)                          # pull and spin made equal: the step goes to e^(2 pi)
    lnS = lerp(math.log(SKY), 2 * math.pi, eq)
    rr, hh = ring_shape(c, math.exp(lnS))
    size = lerp(3.75 / SKY, 4.05 / float(rr.max()), c)
    rr, hh = rr * size, hh * size
    shift = B.q(7, 0.30 * L7, 1.2)
    cx = lerp(8.0, 5.4, shift)
    pitch = lerp(0.0, -1.0, ease(c * 1.15))
    R3 = rot3(0.0, pitch)
    S = Scene3(R3, cx, lerp(4.5, 4.65, c), lerp(1.0, 0.98, c), persp=0.02 * c)
    nv = 97
    v = np.linspace(0, 2 * math.pi, nv)
    X, Y, Z = rr[:, None] * np.cos(v)[None], rr[:, None] * np.sin(v)[None], np.repeat(hh[:, None], nv, axis=1)
    u = np.linspace(0, 1, len(rr))
    um, vm = 0.5 * (u[1:] + u[:-1]), 0.5 * (v[1:] + v[:-1])
    chk = (np.floor(um * 8).astype(int)[:, None] + np.floor(vm / (2 * math.pi) * 8).astype(int)[None]) % 2
    col = np.where(chk[..., None] == 1, rgb('#3b6f8c')[None, None], rgb('#1d3447')[None, None])
    S.surface(X, Y, Z, BLUE, a=0.99, colors=np.broadcast_to(col, (len(um), len(vm), 3)), spec=0.25, ambient=0.45)
    S.draw(ax, a, zorder=3)
    # curves on it: drawn where they are in front
    def on(uu, vv):
        r_, h_ = np.interp(uu % 1.0, u, rr), np.interp(uu % 1.0, u, hh)
        return np.column_stack([r_ * np.cos(vv), r_ * np.sin(vv), h_])
    def facing(uu, vv):
        e = 1e-3
        p = on(uu, vv)
        du = (np.interp((uu + e) % 1.0, u, rr) - np.interp((uu - e) % 1.0, u, rr), np.interp((uu + e) % 1.0, u, hh) - np.interp((uu - e) % 1.0, u, hh))
        n = np.column_stack([-du[1] * np.cos(vv), -du[1] * np.sin(vv), du[0]])
        return (n @ R3.T)[:, 2] >= -1e-9
    def curve(uu, vv, color, al, lw=3.0):
        q = S.project(on(uu, vv))
        f = facing(uu, vv) if c > 0.3 else np.ones(len(uu), bool)
        jump = np.concatenate([[False], np.abs(np.diff(uu % 1.0)) > 0.5])
        for vis, k_ in ((f, 1.0), (~f, 0.16)):
            x_, y_ = np.where(vis & ~jump, q[:, 0], np.nan), np.where(vis & ~jump, q[:, 1], np.nan)
            glow(ax, x_, y_, color, al * k_, lw=lw, r=2, zorder=5)
    rims = B.q(6, 0.9, 0.7) * (1 - B.q(7, 0.0, 0.8))
    vv = np.linspace(0, 2 * math.pi, 200)
    for ue in (0.0015, 0.9985):
        q = S.project(on(np.full(200, ue), vv))
        glow(ax, q[:, 0], q[:, 1], GOLD, a * rims * (1 - 0.92 * ease((c - 0.55) / 0.4)), lw=3.6, r=2, zorder=6)
    U, V, sz, kite = flashes()
    sk = a * (1 - B.q(6, 0.80 * L6, 1.0))
    if sk > 0:                                     # the picture of one step goes with it
        q = S.project(on(U, V))
        f = facing(U, V) if c > 0.3 else np.ones(len(U), bool)
        ax.scatter(q[f, 0], q[f, 1], s=26 * sz[f], color=GREEN, alpha=0.9 * sk, lw=0, zorder=6)
        n_ = len(kite)
        curve(np.interp(np.linspace(0, n_ - 1, 80), range(n_), kite[:, 0]), np.interp(np.linspace(0, n_ - 1, 80), range(n_), kite[:, 1]), WHITE, sk, lw=2.4)
    # the staircase, one turn for one step: a closed curve
    g = a * B.q(6, 0.6, 0.8) * (1 - B.q(7, 0.22 * L7, 0.9))
    if g > 0:
        w = np.linspace(0, 1, 500)
        curve(kite[HEAD, 0] + w, kite[HEAD, 1] + 2 * math.pi * w, GREEN, g)
        w0 = np.array([0.23 * (t - B.s(6))])
        q = S.project(on(kite[HEAD, 0] + w0, kite[HEAD, 1] + 2 * math.pi * w0))[0]
        glowdot(ax, q[0], q[1], WHITE, g * (1.0 if facing(kite[HEAD, 0] + w0, kite[HEAD, 1] + 2 * math.pi * w0)[0] or c < 0.3 else 0.3), ms=10, zorder=8)
    e = a * B.q(7, 1.0, 0.8) * (1 - B.q(7, 0.26 * L7, 0.8))
    if e > 0:
        for j, (nm, val, cl) in enumerate((('pull', lnS / (2 * math.pi), GOLD), ('spin', 1.0, BLUE))):
            txt(ui, 12.75, 7.9 - 0.55 * j, nm, e, size=22, color=cl, ha='right', slide=0)
            ax.add_patch(mp.Rectangle((12.95, 7.78 - 0.55 * j), 1.9 * val, 0.24, color=cl, alpha=0.9 * e, lw=0, zorder=6))
    # the universe
    h = a * B.q(7, 0.30 * L7, 1.0)
    if h > 0:
        ph_top = float(u[int(np.argmax(hh))])      # any circle the long way round will do: the one on top is in view all the way
        base = -math.pi / 2 - 0.62
        eta, aa, T = aeon_curve()
        adv = max(0.0, (t - B.s(7) - 0.45 * L7)) / (0.265 * L7)       # in aeons
        adv = min(adv, 2.0) if adv < 2 else 2.0
        curve(np.full(300, ph_top), base + np.linspace(0, 2 * math.pi, 300), GOLD, h * 0.35, lw=2.4)
        if adv > 0:
            curve(np.full(300, ph_top), base + np.linspace(0, math.pi * adv, 300), GOLD, h, lw=4.2)
        for vq, cl, nm, dy in ((0.0, RED, 'Big Bang', -0.6), (math.pi, YELLOW, 'infinite size', 0.95)):
            q = S.project(on(np.array([ph_top]), np.array([base + vq])))[0]
            glowdot(ax, q[0], q[1], cl, h, ms=13, r=2, zorder=9)
            tx = ui.text(q[0], q[1] + dy, nm, fontsize=22, color=cl, alpha=min(1, h), ha='center', va='center')
            tx.set_bbox(dict(facecolor='#0b0e16', alpha=0.55 * min(1, h), edgecolor='none', pad=2))
        q = S.project(on(np.array([ph_top]), np.array([base + math.pi * adv])))[0]
        glowdot(ax, q[0], q[1], WHITE, h * B.q(7, 0.43 * L7, 0.6), ms=13, zorder=10)
        # its size against light's clock, two universes
        gx, gy, gw, gh = 10.75, 2.2, 2.15, 4.6
        nx = B.q(7, 0.70 * L7, 0.8)
        for j in range(2):
            on_ = h * (1.0 if j == 0 else nx)
            x = gx + gw * (j + eta / T)
            y = gy + gh * np.minimum(aa / 6.0, 1.0)
            m = aa < 6.0
            ax.plot([gx + gw * (j + 1)] * 2, [gy, gy + gh], color=YELLOW, lw=1.6, ls=(0, (5, 4)), alpha=0.7 * on_)
            ax.plot(x[m], y[m], color=GOLD, lw=1.4, alpha=0.4 * on_)
            k = min(1.0, max(0.0, adv - j))
            mm = m & (eta <= k * T)
            if mm.any() and k > 0:
                glow(ax, x[mm], y[mm], GOLD, on_, lw=3.2, r=2)
                if k < 1 or j == 1:
                    glowdot(ax, x[mm][-1], y[mm][-1], WHITE, on_, ms=9, r=2)
        ax.plot([gx, gx + gw * (1 + nx)], [gy, gy], color=DIM, lw=2, alpha=h)
        txt(ui, gx, gy + gh + 0.45, 'size', h, size=20, color=GREY, ha='center', slide=0)
        txt(ui, gx + gw * 0.5, gy - 0.45, 'this universe', h, size=20, color=GREY, ha='center', slide=0)
        txt(ui, gx + gw * 1.5, gy - 0.45, 'the next', h * nx, size=20, color=GREY, ha='center', slide=0)
        txt(ui, gx + gw, gy - 1.0, "light's own clock", h, size=20, color=GREY, ha='center', slide=0)


# ------------------------------------------------------------------------------------------------------------- the bench and the tiles

def mob(M, z):
    (p, q), (r, s) = M
    return (p * z + q) / (r * z + s)


T1, L1 = np.array([[1, 1], [0, 1]]), np.array([[1, 0], [-1, 1]])


@lru_cache(maxsize=None)
def tile(n=26, top=60.0):
    th = np.linspace(math.pi / 3, 2 * math.pi / 3, n)
    side = np.geomspace(math.sqrt(3) / 2, top, 14)
    return np.concatenate([0.5 + 1j * side[::-1], np.exp(1j * th)[1:-1], -0.5 + 1j * side])


@lru_cache(maxsize=None)
def tiles(depth=14):
    """The tile carried by every word in one gap, one lens and their inverses, by the length of the word."""
    gens = [T1, L1, np.round(np.linalg.inv(T1)).astype(int), np.round(np.linalg.inv(L1)).astype(int)]
    key = lambda M: tuple((M if (M[0, 0], M[0, 1]) > (0, 0) or (M[0, 0] == 0 and M[0, 1] > 0) else -M).ravel())
    I = np.eye(2, dtype=int)
    seen, front, out = {key(I)}, [I], [(tile(), 0)]
    for d in range(1, depth + 1):
        nxt = []
        for M in front:
            for g in gens:
                N = g @ M
                k = key(N)
                if k in seen:
                    continue
                seen.add(k)
                z = mob(N, tile())
                if abs(z.real.mean()) > 4.6:
                    continue
                nxt.append(N)
                if z.imag.max() > 0.035:
                    out.append((z, d))
        front = nxt
    return out


def bench(ax, ui, t, B):
    a = B.q(8, 0.5, 0.9)
    if a <= 0:
        return
    L = B.e(8) - B.s(8)
    x0, y0, sc = 8.0, 1.15, 2.15
    Zx, Zy = (lambda z: x0 + sc * z.real), (lambda z: y0 + sc * z.imag)
    fin = B.q(8, 0.80 * L, 1.2)
    top = lerp(5.75, 7.9, fin)                     # the bench leaves at the end and the half-plane takes the frame
    clip = mp.Rectangle((0.4, y0), 15.2, top - y0, transform=ax.transData)
    ax.plot([0.4, 15.6], [y0, y0], color=GREY, lw=2, alpha=a, zorder=6)
    # the tiles, by the length of the word
    grow = 11.5 * B.q(8, 0.50 * L, 0.30 * L)
    if grow > 0:
        polys, cols = [], []
        for z, d in tiles():
            f = min(1.0, max(0.0, grow - d + 1))
            if f <= 0 or d == 0:
                continue
            polys.append(np.column_stack([Zx(z), Zy(z)]))
            c = rgb(mix(TEAL, PURPLE, min(1.0, d / 8)))
            cols.append((*(c * (0.42 + 0.30 * (d % 2))), 0.92 * f * a))
        pc = PolyCollection(polys, facecolors=cols, edgecolors=(0.05, 0.06, 0.08, a), linewidths=0.9, zorder=3)
        ax.add_collection(pc)
        pc.set_clip_path(clip)
    # one tile and one point, moved by one gap, then by one lens
    s = B.q(8, 0.17 * L, 0.12 * L)
    p = B.q(8, 0.32 * L, 0.12 * L)
    M = np.array([[1, 0], [-p, 1]]) @ np.array([[1, s], [0, 1]])
    back = B.q(8, 0.47 * L, 0.7)
    w = np.linspace(0, 1, 40)
    P0 = 0.12 + 1.35j
    def poly(M_, al, col, ec):
        z = mob(M_, tile())
        pg = mp.Polygon(np.column_stack([Zx(z), Zy(z)]), closed=True, fc=(*rgb(col), 0.42 * al), ec=(*rgb(ec), al), lw=2.4, zorder=5)
        ax.add_patch(pg)
        pg.set_clip_path(clip)
    poly(np.eye(2), a, GOLD, GOLD)
    if s > 0 and back < 1:
        poly(M, a * (1 - back), BLUE, BLUE)
        z1 = P0 + w * s
        glow(ax, Zx(z1), Zy(z1), WHITE, a * (1 - back), lw=2.4, r=2, zorder=7)
        if p > 0:
            z2 = (P0 + 1) / (1 - w * p * (P0 + 1))
            glow(ax, Zx(z2), Zy(z2), WHITE, a * (1 - back), lw=2.4, r=2, zorder=7)
    zp = mob(M, P0) if back < 0.5 else P0
    glowdot(ax, Zx(zp), Zy(zp), WHITE, a * abs(1 - 2 * back) * (1 - fin), ms=11, zorder=8)
    # the bench: unit gaps, unit lenses, and rays traced through it
    b = a * (1 - fin)
    if b > 0:
        ax.add_patch(mp.Rectangle((0, top), 16, 9 - top, color=ax.figure.get_facecolor(), alpha=1.0, lw=0, zorder=6))
        yb, gx, gs, hs = 7.15, 1.9, 1.75, 0.62
        n = 7
        ax.plot([0.7, 15.3], [yb, yb], color=DIM, lw=1.2, alpha=b, zorder=7)
        run = B.q(8, 0.8, 0.40 * L)
        for h in (-0.9, -0.45, 0.45, 0.9):
            x, uu, px, py = h, 0.0, [0.7], [h]
            for k in range(n + 1):
                gap = (gx - 0.7) / gs if k == 0 else 1.0
                x += gap * uu
                px.append(gx + gs * k if k < n + 1 else 15.3)
                py.append(x)
                uu -= x
            m = np.array(px) <= 15.3
            X, Y = partial(np.array(px)[m], yb + hs * np.array(py)[m], run)
            ax.plot(X, Y, color=GREEN, lw=2, alpha=0.85 * b, zorder=8)
        for k in range(n + 1):
            lx = gx + gs * k
            if lx < 15.3:
                hl = p * (1 - back) if k == 1 else 0
                ax.add_patch(mp.Ellipse((lx, yb), 0.24, 2.05, fc=(*rgb(BLUE), 0.30 * b), ec=(*rgb(mix(BLUE, YELLOW, hl)), b), lw=1.8 + 2 * hl, zorder=7))
        hg = s * (1 - back) * (1 - p)
        if hg > 0:
            arrow(ax, gx + 0.1, yb - 1.22, gx + gs - 0.1, yb - 1.22, b * hg, color=YELLOW, lw=3, head=18, zorder=9)
        txt(ui, gx + gs / 2 - 0.1, yb + 1.3, 'a gap', b * B.q(8, 0.15 * L, 0.6), size=22, color=YELLOW, ha='center', slide=0)
        txt(ui, gx + gs - 0.1, yb + 1.3, 'a lens', b * B.q(8, 0.30 * L, 0.6), size=22, color=YELLOW, slide=0)
    # the two horizons of the hole of lambda = 6, q = 5
    if fin > 0:
        for y, c, nm in ((2.5 / (math.sqrt(5) / 2), GOLD, 'outer horizon'), (0.5 / (math.sqrt(5) / 2), BLUE, 'inner horizon')):
            e = a * B.q(8, 0.86 * L, 0.8)
            glowdot(ax, x0, y0 + sc * y, c, e, ms=15, r=4, zorder=12)
            tx = ui.text(x0 + 0.35, y0 + sc * y, nm, fontsize=24, color=c, alpha=min(1, e), va='center', zorder=13)
            tx.set_bbox(dict(facecolor='#0b0e16', alpha=0.6 * min(1, e), edgecolor='none', pad=2))


def draw(fig, t, B):
    ax = cam(fig, zorder=0)
    ui = cam(fig, zorder=10)
    heading(ui, 'Light runs into the loop', B.a(0, 0.8) * (1 - B.q(1, 0.0, 0.8)))
    for i, j, f in ((0, 1, focusing), (1, 2, same_law), (2, 3, horizons), (3, 5, twisted), (5, 6, creep), (6, 8, torus), (8, 8, bench)):
        if B.on(i) and t < B.e(min(j, 8)) + 0.1:
            f(ax, ui, t, B)
