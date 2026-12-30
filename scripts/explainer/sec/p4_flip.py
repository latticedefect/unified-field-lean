"""What a flip costs. A flip trades two things, and its cost is how different they are; for a black hole that difference is the heat. Bring the two
together, by cooling a hole in a box or by climbing down the ladder, and the flip is free.

One picture carries it: a curve, its line, and two crossings. Shut a hole in a box and the curve is the slope of a landscape: hill and valley are the
two holes, and the pocket under the line is the drop between them. On the ladder the crossings are a hole's two horizons: the inner one stands at one
half on every rung, the outer one comes down to it, and the rungs shrink to a point. The viewer should come away knowing what a temperature has to do
with a sign (one flip for each lap of the ring), why heat is the part of the outer horizon the inner one does not cover, and why the last rung is cold.

Claims (T = theorem of the tree, C = classical, N = computed here, D = the drawing's choice; all paths under Vendor/Whole):
- once round the ring of imaginary time a half-step comes back negative, twice round it is itself again -> T Nov08/FlipTemperature.lean:38 flip_pow (the phase
  e^(i kappa tau/2) is (-1)^n after n periods), :51 counting_flip_period. The arrow turns by exactly half its angle of travel, so its ribbon is a
  Moebius band -> N. That the waves of matter (spin one half) are the ones that take half-steps -> C
- the rate of flips is the temperature: one flip for each period beta = 2 pi/kappa, so 1/beta = kappa/(2 pi) -> T FlipTemperature.lean:46 flipRate_eq_temp. The wheels are
  the rings rolled along a line, both at one speed; each stamps the arrow once a lap -> N
- a hole in a box: Schwarzschild in anti-de Sitter space, here in four dimensions (d = 3), said on screen (in a box with walls the balance is a cubic); at one temperature its free energy against its size is
  F = r + r^3 - lam r^2/2, a maximum at the small hole and a minimum at the large one -> T Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:85 offShell, :98
  hasDerivAt_offShell, :119 deriv_offShell_eq_zero_iff; that this is the Einstein action of the two holes -> T Dec24/GravityLaw/AdsHole/Action.lean tendsto_action_sub
- another flip, a different map from the sign's: r -> 1/(q r) trades them at the same temperature -> T Dec14/HorizonHecke/HorizonHecke.lean:120 hecke_exchange, :127 exchange_spectral (it is s -> 1 - s)
- "costs": the free energy of the small hole less that of the large one; 0.370 at the start, 0 at the end -> N; the word is the film's
- the slope of the landscape is the quadratic 1 - lam r + q r^2, q = 3, exactly in this dimension; in another, times a power of the size, so with the
  same two crossings -> T hasDerivAt_offShell, HorizonHecke.lean:84 horizon_is_hecke_factor. The pocket's area is the drop -> C (the integral of a slope), N to 1e-15
- the coldest such hole (a colder box holds none -> T HorizonFreeEnergy.lean:199 offShell_monotoneOn), where the two are one, lam = 2 sqrt q -> T HorizonHecke.lean:157 ramanujan_le_hecke, :163 hecke_eq_ramanujan_iff. It is warm: T_min > 0 -> T :182 heat_min;
  the thermometer starts at zero, at the coldest it stands at 79 per cent of the first reading -> N
- the ladder: rung D carries the Kerr hole of mass D/4 and spin sqrt(D-1)/2, the hole of the step whose roots are q = D - 1 and 1; inner horizon 1/2, outer
  (D-1)/2 -> T Nov22/HeckeTouch/HawkingRungs.lean:115 kap_eq_kp, Dec22/HartnollAdelic/HalfColdRung.lean:34 rung_horizons_spinAxis, Dec24/InversionPath/HoleJoin.lean:41 rung_eq_photon_hole.
  Drawn: rungs 8, 6, 4, 3, 2, that is q = 7, 5, 3, 2, 1. The rails are straight because both distances are linear in D -> N
- the holes are drawn by the distance r alone, as spheres (true horizons are flattened) -> D, said on screen; their turning is Kerr's rate -> N
- the inner horizon is q times as hot, so it flips q times as often -> T FlipTemperature.lean:60 rung_temps. That the inner horizon has a temperature in this sense is a formula, kappa/(2 pi);
  Hawking's radiation is derived for the outer one -> T Dec24/GravityLaw/Bogoliubov.lean hawking_kerr
- the share of the outer horizon's area that the inner one's covers is the spin's part (2 M Omega)^2, the rest is the heat's part 4 M kappa, together one -> T
  (4 M kappa = (r+ - r-)/r+, the space between the horizons against the outer one)
  Dec25/HoleComplexTime/HeatAndSpin.lean:47 heat_share, :56 spin_share, :65 heat_add_spin, :185 rung_heat (1 - 1/q and 1/q). Discs of equal area stand for the horizons -> D
- the first law, a statement about one small step (a derivative): a change of mass is the surface gravity over 8 pi times the change of area, plus the rate of turning times the change of spin; every
  quantity read off the metric -> T Dec24/GravityLaw/Horizon.lean:70 first_law_of_metric, :79 smarr_of_metric, Dec25/RootIILimit/ThermoFirstLaw.lean:141 outer_reading_iff,
  :208 hole_gowdy_first_law. Drawn: the hole of rung 8 (mass 2) takes in mass 0.25 and spin 1.2; heat = the integral of kappa/(8 pi) dA, work = the
  integral of Omega dJ along the way, the area integrated from the metric's own area element -> N, they close to 1.3e-8; the inner area grows with it, to 1.770 times, the outer to 1.194.
  At "each small step" the way is cut in eight and each step is shown with its own spin and heat
- at the bottom rung, ratio one to one (D = 2): no heat, the horizons are one, at 1/2 -> T HalfColdRung.lean:40 half_cold_rung_iff, :66 half_is_cold_rung,
  Dec22/HartnollAdelic/ThermoHalf.lean:183 cold_rung_wired (also: the larger root's share is one half). Every rung is a four-dimensional Kerr hole; D is the ladder's label, not said
- the ring's length, against the hole's mass, is 8 pi/(1 - 1/q): it has no end as q -> 1 -> T HawkingRungs.lean:192 kap_cold, N
- a universe on the cold rung -> T ThermoHalf.lean:146 turok_cold_iff: Boyle and Turok's universe has zero surface gravity exactly when it stands still. That one holds light and dark energy; Einstein's of 1917
  held dust -> C, so the voice says "like" and the screen says the difference
Not used: the product of the two entropies is fixed by the spin alone (ThermoFlip.lean two_horizons_product); true, and p4_sheets shows the same fact on its own pair.
Changed from the last cut: the section is new.
27 December: beat 5 says what the ladder is (the holes of the steps, one to a rung) before it is climbed; three breaths.
"""
from engine import cue as word_at
from kit import *
from p4_join import ring, crossing, CX, CY
from sec.p3_kerr import sweep_surface

TITLE = 'What a flip costs'
BEATS = [
    ("Watch one flip. Carry an arrow round the ring, turning half as fast as it travels, the way waves of matter do. After one lap it's back, upside "
     "down. After two, it's right again.", 0.3),
    ("Make the ring short, and flips come often. Make it long, and they're rare. And a short ring is a hot one: its length is one over the temperature. "
     "So the temperature is the rate of flips.", 0.7),
    ("There's another flip, one that trades two things. Shut a black hole in a box, at a fixed temperature, and two sizes balance: a small one, on top "
     "of a hill, and a large one, down in a valley. The flip trades them, and the climb between is what it costs.", 0.3),
    ("The slope of that landscape is our quadratic. It crosses the line under each of the two holes, and the pocket between the crossings is the cost.", 0.3),
    ("Cool the box, and the pocket shrinks. At the coldest a hole can be, hill and valley meet, the two holes are one, and the flip is free. But even "
     "that hole is warm.", 0.3),
    ("For true cold, take the spinning holes of our steps, and stand them on a ladder, one to a rung. On the rung of seven, the outer horizon stands seven times as far out as "
     "the inner. And the inside, by the same rule, is seven times as hot: seven flips in there, for each one out here.", 0.3),
    ("How hot is a hole, for its mass? That's the space between its horizons. Lay the inner one's area on the outer's. What it covers is the spin's "
     "share. The rim it leaves bare is the heat's. Together they always make one.", 0.7),
    ("And it keeps books, like any warm thing. Throw something in, and the hole gains mass. Part of that goes into its spin. The rest is heat, and the "
     "growing area accounts for all of it. The project proves this for each small step, from the metric alone.", 0.3),
    ("Now go down. Five to one. Three. Two. The inner horizon never moves: it stands at one half. The outer one closes in on it, and the bare rim gets "
     "thinner.", 0.3),
    ("At the bottom, at one to one, there's no rim left. Both horizons stand at one half, and the hole is perfectly cold. Its ring never closes, so "
     "nothing comes back flipped. And trading two things that are the same costs nothing.", 0.7),
    ("A universe can sit on that cold rung too: one like Einstein's first, that stands still.", 0.9),
]

HEAT, SPIN, COST = RED, BLUE, TEAL
UP, DOWN = GOLD, BLUE                                         # the two ends of the arrow: right way up, upside down


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def lab(ax, x, y, s, a, color=WHITE, size=24, ha='center', va='center', z=9, **kw):
    if a > 0:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va=va, zorder=z, **kw)


def flip_arrow(ax, p, q, a, rad=0.5, color=WHITE, lw=3.0, head=24, z=8, shrink=10):
    """The flip, everywhere in the film: one curved double arrow."""
    if a > 0:
        ax.add_patch(mp.FancyArrowPatch(p, q, arrowstyle='<|-|>', mutation_scale=head, lw=lw, color=color, alpha=min(1, a),
                                        connectionstyle=f'arc3,rad={rad}', shrinkA=shrink, shrinkB=shrink, zorder=z))


# =============================================================================================================== the numbers

LAM0, LAMC = 4.4, 2 * math.sqrt(3)                            # the box: 4 pi R T, at the start and at the coldest
land = lambda r, lam: r + r ** 3 - lam * r * r / 2
slope = lambda r, lam: 1 - lam * r + 3 * r * r


def two_sizes(lam):
    d = math.sqrt(max(0.0, lam * lam - 12))
    return (lam - d) / 6, (lam + d) / 6


def kerr(M, J):
    """r+, r-, a, surface gravity and turning rate of the outer horizon."""
    a = J / M
    D = math.sqrt(M * M - a * a)
    rp = M + D
    return rp, M - D, a, D / (rp * rp + a * a), a / (rp * rp + a * a)


def metric_area(M, J, n=2000):
    """The outer horizon's area, integrated from the area element the metric induces on it."""
    rp, _, a, _, _ = kerr(M, J)
    th = (np.arange(n) + 0.5) * math.pi / n
    s2 = np.sin(th) ** 2
    Sig = rp * rp + a * a * (1 - s2)
    gff = ((rp * rp + a * a) ** 2 - (rp * rp - 2 * M * rp + a * a) * a * a * s2) * s2 / Sig
    return 2 * math.pi * np.sqrt(Sig * gff).sum() * math.pi / n


@lru_cache(maxsize=1)
def ledger():
    """The hole of rung 8 takes in mass and spin; along the way the heat (kappa/8 pi) dA and the work Omega dJ add up."""
    M0, J0, dM, dJ, n = 2.0, 2.0 * math.sqrt(7) / 2, 0.25, 1.2, 240
    s = np.linspace(0, 1, n + 1)
    A = np.array([metric_area(M0 + dM * x, J0 + dJ * x) for x in s])
    k = np.array([kerr(M0 + dM * x, J0 + dJ * x)[3] for x in s])
    w = np.array([kerr(M0 + dM * x, J0 + dJ * x)[4] for x in s])
    heat = np.concatenate([[0], np.cumsum((k[1:] + k[:-1]) / 2 / (8 * math.pi) * np.diff(A))])
    work = np.concatenate([[0], np.cumsum((w[1:] + w[:-1]) / 2 * dJ / n)])
    return s, dM * s, work, heat, A


@lru_cache(maxsize=1)
def inner_area():
    """The inner horizon's area along the same way, against its first value: 8 pi M r-, from 1 to 1.770."""
    M0, J0 = 2.0, 2.0 * math.sqrt(7) / 2
    A = [(M0 + 0.25 * x) * kerr(M0 + 0.25 * x, J0 + 1.2 * x)[1] for x in ledger()[0]]
    return np.array(A) / A[0]


# =============================================================================================================== beats 0 and 1

RR = 2.7


def carried(fig, t, B):
    """The arrow on the ring: it turns by half the angle it has travelled, and its trace is a band with half a twist."""
    out = at(t, B.s(1) - 0.15, 0.7)
    if out >= 1:
        return
    ax = cam(fig, zorder=1)
    a = 1 - out
    tilt = at(t, 0.95, 1.7) * (1 - at(t, B.s(1) - 0.7, 0.9))
    if tilt <= 0 and t < 2:
        ring(ax)
        return
    R = rot3(0.0, -1.08 * tilt)
    S = Scene3(R, CX, CY + 0.15 * tilt, 1.0 + 0.28 * tilt)
    c0, c1, c2 = cue(B, 0, 'Carry'), cue(B, 0, 'upside down') + 0.15, cue(B, 0, "right again") + 0.1
    half = cue(B, 0, 'After two')
    psi = 2 * math.pi * keyed(t, [(c0 + 0.5, 0.0), (c1, 1.0), (half + 0.1, 1.0), (c2, 2.0)])
    a0 = math.pi / 2 - math.pi * tilt if t < c0 + 0.5 else -math.pi / 2
    al = a0 + psi
    q = np.linspace(0, 2 * math.pi, 181)
    P = S.project(np.column_stack([RR * np.cos(q), RR * np.sin(q), 0 * q]))
    ribbon = at(t, c0 + 0.1, 0.5) * a * (1 - at(t, B.s(1) - 0.9, 0.6))
    w = 0.86
    dirn = lambda s: (np.cos(s / 2)[..., None] * np.array([0, 0, 1.0]) + np.sin(s / 2)[..., None] * np.stack([np.cos(-math.pi / 2 + s), np.sin(-math.pi / 2 + s), 0 * s], -1))
    base = lambda s: RR * np.stack([np.cos(-math.pi / 2 + s), np.sin(-math.pi / 2 + s), 0 * s], -1)
    if ribbon > 0 and psi > 0.02:
        s = np.linspace(max(0.0, psi - 2 * math.pi), psi, max(8, int(110 * min(psi, 2 * math.pi) / (2 * math.pi))))
        for lo, hi, col in ((0.03, w, UP), (-w, -0.03, DOWN)):
            h = np.linspace(lo, hi, 5)
            G = base(s)[:, None, :] + h[None, :, None] * dirn(s)[:, None, :]
            S.surface(G[..., 0], G[..., 1], G[..., 2], col, a=0.80, ambient=0.40, spec=0.15)
        S.draw(ax, ribbon, zorder=3)
    # the ring itself, its near half over the band
    f = P[:, 2] >= 0
    for on, z in ((~f, 2.5), (f, 4)):
        x, y = np.where(on, P[:, 0], np.nan), np.where(on, P[:, 1], np.nan)
        glow(ax, x, y, RED, a * (0.9 if z > 3 or tilt < 0.05 else 0.6), lw=3.2, zorder=z)
    b = S.project((RR * np.array([math.cos(al), math.sin(al), 0]))[None])[0]
    front = b[2] >= -0.02 or tilt < 0.05
    if ribbon > 0:
        d = dirn(np.array([psi]))[0]
        k = S.project(np.stack([base(np.array([psi]))[0] + 1.28 * w * d, base(np.array([psi]))[0] - 1.02 * w * d]))
        za = 7 if front else 2.8
        ax.plot([k[1, 0], b[0]], [k[1, 1], b[1]], color=DOWN, lw=7, alpha=ribbon * (1 if front else 0.6), solid_capstyle='round', zorder=za)
        arrow(ax, b[0], b[1], k[0, 0], k[0, 1], ribbon * (1 if front else 0.6), UP, lw=7, head=34, zorder=za + 0.1)
    glowdot(ax, b[0], b[1], WHITE, a, ms=13, zorder=8 if front else 2.9)
    one = at(t, c1 - 0.1, 0.4) * (1 - at(t, half - 0.1, 0.4)) * a
    two = at(t, c2 - 0.1, 0.4) * (1 - at(t, B.s(1) - 0.75, 0.4))
    lab(ax, 8, 0.95, 'one lap: flipped', one, DOWN, 28)
    lab(ax, 8, 0.95, 'two laps: itself again', two, UP, 28)


def stamp(ax, x, y, up, a, s=0.42, lw=3.6, z=4):
    """One mark of the arrow: gold and up, or blue and down."""
    if a <= 0:
        return
    k = 1 if up else -1
    arrow(ax, x, y - k * s, x, y + k * s, a, UP if up else DOWN, lw=lw, head=20, zorder=z)


def wheels(fig, t, B):
    """A short ring and a long one roll along at one speed; each stamps its arrow once a lap."""
    a = at(t, B.s(1) - 0.05, 0.4) * (1 - at(t, B.s(2) - 0.35, 0.6))
    if a <= 0:
        return
    ax = cam(fig, zorder=1)
    c_short, c_long = cue(B, 1, 'short'), cue(B, 1, 'Make it long')
    c_hot, c_rate = cue(B, 1, 'a hot one'), cue(B, 1, 'is the rate')
    x0, v = 1.9, 1.50
    YT = (5.75, 1.85)
    for k, (R, y, start, name) in enumerate(((0.45, YT[0], c_short + 0.35, 'hot'), (1.35, YT[1], c_long + 0.35, 'cold'))):
        go = at(t, (B.s(1) - 0.05) if k == 0 else (c_long - 0.35), 0.9)
        if go <= 0:
            continue
        run = min(12.8, max(0.0, v * (t - start)))
        cx, cy, r = x0 + run, y + R, R
        if k == 0:                                             # the ring of the last beat shrinks to the short one
            cx, cy, r = lerp(CX, cx, go), lerp(CY, cy, go), lerp(RR, R, go)
        else:                                                  # and the long one grows out of the short one
            cx, cy, r = x0, lerp(YT[0] + 0.45, cy, go), lerp(0.45, R, go)
            cx += run
        aa = a * (go if k else 1)
        ax.plot([0.8, 15.4], [y, y], color=GREY, lw=2, alpha=0.7 * aa * go, zorder=2)
        laps = run / (2 * math.pi * R)
        for j in range(int(laps) + 1):
            X = x0 + 2 * math.pi * R * j
            new = (1.0 if j == 0 else at(laps, j, 0.10))
            stamp(ax, X, y - 0.53, j % 2 == 0, aa * go * new, s=0.37 * (1 + 0.35 * (1 - new)))
        q = np.linspace(0, 2 * math.pi, 160)
        glow(ax, cx + r * np.cos(q), cy + r * np.sin(q), RED, aa, lw=3.4, zorder=4)
        ps = -math.pi / 2 - 2 * math.pi * laps                 # the white point is on the ground once a lap
        ps = lerp(math.pi / 2, ps, go) if k == 0 and t < start else ps
        ax.plot([cx, cx + r * math.cos(ps)], [cy, cy + r * math.sin(ps)], color=DIM, lw=1.4, alpha=aa * go, zorder=3.5)
        glowdot(ax, cx + r * math.cos(ps), cy + r * math.sin(ps), WHITE, aa, ms=11, zorder=6)
        g = math.pi / 2 - math.pi * laps                       # the arrow it carries turns half as fast
        L = 0.62 * max(R, 0.62)
        for sg, col in ((-1, DOWN), (1, UP)):
            ax.plot([cx, cx + sg * L * math.cos(g)], [cy, cy + sg * L * math.sin(g)], color=col, lw=5, alpha=aa * go, zorder=5, solid_capstyle='round')
        arrow(ax, cx, cy, cx + 1.35 * L * math.cos(g), cy + 1.35 * L * math.sin(g), aa * go, UP, lw=5, head=22, zorder=5.2)
        lab(ax, 0.75, y + (1.75 if k == 0 else 2.35), name, a * at(t, c_hot + 0.35 * k - 0.1, 0.5), HEAT if k == 0 else '#8fa8c8', 30, ha='left')
    ra = a * at(t, c_rate - 0.45, 0.5)
    if ra > 0:                                                 # the same stretch of track under both
        X = x0 + 2 * math.pi * 1.35
        for y in YT:
            ax.add_patch(mp.Rectangle((x0 - 0.3, y - 0.98), X - x0 + 0.6, 0.90, fc=YELLOW, ec='none', alpha=0.15 * ra, zorder=1.5))
        lab(ax, X + 0.45, YT[0] - 0.53, 'three flips', ra, HEAT, 28, ha='left')
        lab(ax, X + 0.45, YT[1] - 0.53, 'one flip', ra, '#8fa8c8', 28, ha='left')


# ========================================================================================================== beats 2 to 4: the box

def black_hole(ax, x, y, r, col, a, z=6):
    if a <= 0 or r <= 0:
        return
    for k in (3, 2, 1):
        ax.add_patch(mp.Circle((x, y), r + 0.05 * k, fc=col, ec='none', alpha=0.13 * a, zorder=z))
    ax.add_patch(mp.Circle((x, y), r, fc='#000000', ec=col, lw=3.4, alpha=a, zorder=z + 0.1))


def two_things(ax, t, B, to_blue, to_gold):
    """The flip as a trade: two beads change places; then they go to their two holes."""
    c = lambda f: cue(B, 2, f)
    a = at(t, B.s(2) - 0.25, 0.4)
    if a <= 0 or t > c('large one') + 0.4:
        return
    u = ease((t - c('trades') + 0.35) / 1.5)
    g1, g2 = at(t, c('Shut') + 0.3, 1.6), at(t, c('Shut') + 0.5, 1.8)
    p = np.array([5.6 + 4.8 * u, 4.6 + 1.0 * math.sin(math.pi * u)])
    q = np.array([10.4 - 4.8 * u, 4.6 - 1.0 * math.sin(math.pi * u)])
    p, q = lerp(p, np.array(to_blue, float), g1), lerp(q, np.array(to_gold, float), g2)
    flip_arrow(ax, (5.6, 4.95), (10.4, 4.95), a * (1 - at(t, c('Shut') - 0.1, 0.5)), rad=-0.42, lw=4, head=32)
    glowdot(ax, p[0], p[1], BLUE, a * (1 - at(t, c('a small one') - 0.2, 0.5)), ms=20, zorder=7)
    glowdot(ax, q[0], q[1], GOLD, a * (1 - at(t, c('large one') - 0.2, 0.5)), ms=20, zorder=7)


@lru_cache(maxsize=1)
def slides():
    """Holes of the wrong size: each slides down the landscape (dr/dt = -F'), off the hill to nothing or into the valley."""
    out = []
    for r in (0.215, 0.36, 1.46):
        p = [r]
        for _ in range(240):
            r = max(0.0, r - 0.045 * slope(r, LAM0))
            p.append(r)
        out.append(np.array(p))
    return out


def box(fig, t, B):
    a = at(t, B.s(2) - 0.1, 0.8) * (1 - at(t, B.s(5) - 0.25, 0.7))
    if a <= 0:
        return
    ax = cam(fig, zorder=1)
    c = lambda i, f: cue(B, i, f)
    lab(ax, 0.6, 8.48, 'the box: anti-de Sitter space, four dimensions', a * at(t, c(2, 'Shut') - 0.1, 0.6), GREY, 22, ha='left')
    lam = keyed(t, [(c(4, 'Cool') + 0.1, LAM0), (c(4, 'hill and valley meet') + 0.35, LAMC)])
    r1, r2 = two_sizes(lam)
    up = at(t, B.s(3) - 0.45, 1.3)                             # the landscape makes room for its slope
    y0, sf = lerp(5.0, 6.40, up), lerp(9.0, 5.2, up)
    x0, sx = 2.1, 7.9
    X = lambda r: x0 + sx * np.asarray(r, float)
    Y = lambda r: y0 + sf * land(np.asarray(r, float), lam)
    r = np.linspace(0, 1.5, 400)
    draw_in = at(t, c(2, 'Shut') - 0.25, 1.5)
    two_things(ax, t, B, (X(r1), Y(r1) + 0.4), (X(r2), Y(r2) + 0.9))
    r = r[Y(r) < 8.0]
    x, y = X(r), Y(r)
    m = max(2, int(len(r) * draw_in))
    floor = lerp(1.2, 4.75, up)
    ax.fill_between(x[:m], floor, y[:m], color='#182033', alpha=0.95 * a, lw=0, zorder=1.4)
    glow(ax, x[:m], y[:m], WHITE, a * min(1, draw_in * 4), lw=3.6, zorder=3)
    arrow(ax, X(1.12), floor - 0.32, X(1.5), floor - 0.32, a * draw_in * (1 - up), GREY, lw=2, head=16)
    lab(ax, X(1.08), floor - 0.32, 'size of the hole', a * draw_in * (1 - up), GREY, 22, ha='right')
    # only two sizes balance: any other slides
    gt = t - c(2, 'at a fixed') + 0.2
    ga = a * at(gt, 0, 0.4) * (1 - at(t, c(2, 'a small one') - 0.1, 0.5))
    if ga > 0:
        for p in slides():
            k = min(len(p) - 1, max(0, int((gt - 0.35) * 42)))
            for j in range(5):
                u = p[max(0, k - 5 * j)]
                black_hole(ax, float(X(u)), float(Y(u)) + 0.5 * max(0.12, u), 0.42 * max(0.10, u), GREY, ga * (0.95 if j == 0 else 0.10) * min(1.0, 0.15 + 8 * u), 5)
    # the two holes
    s1, s2 = at(t, c(2, 'a small one') - 0.25, 0.6), at(t, c(2, 'large one') - 0.25, 0.6)
    R = lambda s: lerp(0.62, 0.44, up) * s
    one = at(t, c(4, 'the two holes are one') - 0.35, 0.5)
    tr = (t - c(2, 'The flip trades') - 0.15) / 1.5            # they trade places once
    tr = ease(tr) if tr < 1 else 0.0
    for s, sg, col, vis in ((r1, 1, SPIN, s1), (r2, -1, GOLD, s2)):
        p, z = s, 6
        if tr > 0:
            o = r2 if sg == 1 else r1
            u = lerp(s, o, tr)
            hx, hy = X(u), lerp(Y(s) + R(s), Y(o) + R(o), tr) + sg * 1.05 * math.sin(math.pi * tr) * (1 if sg == 1 else 0.55)
            black_hole(ax, hx, hy, R(u), mix(col, GOLD if sg == 1 else SPIN, tr), a, z + (sg == 1))
            continue
        bob = 0.05 * math.sin(3.2 * t + s * 9) * (1 - one)     # each sits still, but only just
        px = p + 0.010 * math.sin(2.6 * t + 7 * s) * (1 - one)
        black_hole(ax, X(px), Y(px) + R(s) * (1 + 0.12) + max(0, bob) * 0.3, R(s) * (0.4 + 0.6 * vis), mix(col, YELLOW, one), a * vis, z)
    lab(ax, X(r1) - 0.1, Y(r1) + 2 * R(r1) + 0.55, 'small', a * s1 * (1 - at(t, c(2, 'The flip trades') - 0.3, 0.4)), SPIN, 26)
    lab(ax, X(r2), Y(r2) + 2 * R(r2) + 0.5, 'large', a * s2 * (1 - at(t, c(2, 'The flip trades') - 0.3, 0.4)), GOLD, 26)
    fa = a * at(t, c(2, 'The flip trades') + 1.5, 0.5) * (1 - at(t, B.s(3) - 0.5, 0.4))
    flip_arrow(ax, (X(r1) + 0.35, Y(r1) + 0.55), (X(r2) - 0.2, Y(r2) + 2.1 * R(r2)), fa, rad=-0.35)
    # what it costs: the drop
    ca = at(t, c(2, 'the climb') - 0.15, 0.6)
    sweep = keyed(t, [(c(3, 'and the pocket') - 0.55, 0.0), (c(3, 'is the cost') + 0.25, 1.0)])      # a cursor from hill to valley
    if B.on(3) and t < c(3, 'and the pocket') - 0.55:
        sweep = 0.0
    if not B.on(3):
        sweep = 1.0
    s_ = lerp(r1, r2, sweep)
    xb = 14.6
    ya, yb = float(Y(r1)), float(Y(s_))
    if ca > 0:
        ax.plot([X(r1), xb + 0.25], [ya, ya], color=COST, lw=1.6, ls=(0, (4, 4)), alpha=0.8 * a * ca, zorder=2.5)
        ax.plot([X(s_), xb + 0.25], [yb, yb], color=COST, lw=1.6, ls=(0, (4, 4)), alpha=0.8 * a * ca, zorder=2.5)
        ax.plot([xb, xb], [yb, ya], color=COST, lw=13, alpha=a * ca, solid_capstyle='butt', zorder=5)
        lab(ax, xb, ya + 0.38, 'cost', a * ca * (1 - one), COST, 26)
    # the slope, on its own line
    sa = at(t, c(3, 'The slope') - 0.1, 0.8)
    if sa > 0 and t < B.s(5) - 0.25:                           # from there on the ladder has this curve
        y1, ss = 2.75, 2.5
        S = lambda q: y1 + ss * slope(np.asarray(q, float), lam)
        d = at(t, c(3, 'The slope') + 0.1, 1.5)
        q = np.linspace(0.03, 1.36, 400)
        n = max(2, int(400 * d))
        ax.plot([1.6, 14.0], [y1, y1], color=GREY, lw=2, alpha=0.8 * a * sa, zorder=2)
        u = np.linspace(r1, s_, 120)
        pk = at(t, c(3, 'and the pocket') - 0.55, 0.2)
        if pk > 0:
            ax.fill_between(X(u), S(u), y1, color=COST, alpha=0.55 * a * pk, lw=0, zorder=2.2)
        vis = S(q)[:n] < 4.62
        glow(ax, X(q)[:n][vis], S(q)[:n][vis], WHITE, a * sa, lw=3.4, zorder=3)
        if d < 1:                                              # the slope is read off the landscape at a running point
            g = q[n - 1]
            hh = 0.075
            ax.plot(X([g - hh, g + hh]), [Y(g) - hh * sf * slope(g, lam), Y(g) + hh * sf * slope(g, lam)], color=YELLOW, lw=5, alpha=a, zorder=6.5, solid_capstyle='round')
            ax.plot([X(g)] * 2, [min(float(S(g)), 4.62), float(Y(g))], color=YELLOW, lw=1.6, alpha=0.7 * a, zorder=2.4)
            glowdot(ax, float(X(g)), min(float(S(g)), 4.62), YELLOW, a, ms=11)
        ka = at(t, c(3, 'It crosses') - 0.1, 0.6)
        for s, col in ((r1, SPIN), (r2, GOLD)):
            ax.plot([X(s)] * 2, [y1, Y(s)], color=col, lw=2.2, ls=(0, (5, 4)), alpha=0.85 * a * ka * (1 - 0.6 * one), zorder=2.4)
            glowdot(ax, float(X(s)), y1, col, a * ka, ms=14, zorder=7)
        if 0 < sweep < 1:
            ax.plot([X(s_)] * 2, [float(S(s_)), float(Y(s_))], color=COST, lw=2.4, alpha=a, zorder=4)
            glowdot(ax, float(X(s_)), yb, COST, a, ms=10, zorder=7)
        lab(ax, 1.55, 4.35, 'slope', a * at(t, c(3, 'landscape') - 0.3, 0.5) * (1 - at(t, B.s(4) - 1.0, 0.5)), WHITE, 26, ha='right')
        lab(ax, X((r1 + r2) / 2), y1 - 0.62, 'cost', a * at(t, c(3, 'is the cost') - 0.1, 0.4) * (1 - at(t, c(4, 'shrinks') - 0.2, 0.5)), WHITE, 26)
    # the thermometer: its foot is zero
    th = a * at(t, B.s(4) - 0.4, 0.6)
    if th > 0:
        xt, yt, h = 0.95, 1.35, 2.75
        ax.add_patch(mp.FancyBboxPatch((xt - 0.13, yt), 0.26, h, boxstyle='round,pad=0.05', fc='#161b26', ec=GREY, lw=2, alpha=th, zorder=5))
        lv = lam / 4.6
        ax.add_patch(mp.Rectangle((xt - 0.12, yt), 0.24, h * lv, fc=HEAT, ec='none', alpha=0.9 * th, zorder=5.2))
        wm = at(t, c(4, 'But even') - 0.1, 0.5)
        glowdot(ax, xt, yt + h * lv, HEAT, th * wm, ms=12 + 3 * math.sin(6 * t), zorder=6)
        lab(ax, xt, yt - 0.34, 'zero', th * wm, GREY, 22)
        lab(ax, xt + 0.35, yt + h * lv, 'still warm', th * wm, HEAT, 26, ha='left')
    lab(ax, 8.9, 1.05, 'the flip is free', a * at(t, c(4, 'the flip is free') - 0.1, 0.5), COST, 28)


# ======================================================================================================= beats 5 to 10: the ladder

XB, SX, Y2 = 8.0, 1.70, 3.0                                    # the blue rail, a unit of distance, the bottom rung
yd = lambda D: Y2 + 0.80 * (D - 2)
xr = lambda r: XB + SX * (np.asarray(r, float) - 0.5)
RUNGS = (8, 6, 4, 3, 2)
HX, HY = 3.35, 5.20                                            # the hole, and the discs


def rung_at(t, B):
    """Which rung we stand on: a real number, 8 down to 2."""
    c = lambda f: cue(B, 8, f)
    return keyed(t, [(c('Five') - 0.35, 8.0), (c('Five') + 0.35, 6.0), (c('Three') - 0.35, 6.0), (c('Three') + 0.35, 4.0), (c('Two') - 0.35, 4.0), (c('Two') + 0.35, 3.0), (c('The outer one') - 0.1, 3.0), (B.e(8) - 0.3, 2.42),
                     (cue(B, 9, 'At the bottom') + 0.1, 2.42), (cue(B, 9, "there's no rim") + 0.6, 2.0)])


def globe(ax, q, t, a, sc=0.78, zorder=3):
    """The hole of the rung with horizons q/2 and 1/2, drawn by the distance r: gold shell cut open, blue inside, both turning at Kerr's rates."""
    if a <= 0:
        return
    M, sp = (q + 1) / 4, math.sqrt(q) / 2
    rp, rm = q / 2, 0.5
    S = Scene3(rot3(0.0, 0.36), HX, HY, sc)
    mid = math.pi / 2
    sweep_surface(S, lambda T: np.full_like(T, rp), 0.0, GOLD, mid, 0.95, 1.0, sp / (2 * M * rp) * 7 * t, nth=30, nph=70)
    sweep_surface(S, lambda T: np.full_like(T, rm), 0.0, BLUE, mid, 0.0, 1.0, sp / (2 * M * rm) * 7 * t, nth=20, nph=50)
    S.draw(ax, a, zorder=zorder)


def tracks(ax, t, t0, a):
    """One lap outside, seven inside, on the same stretch of imaginary time."""
    if a <= 0:
        return
    xa, L, run = 0.95, 5.2, np.clip((t - t0) / 3.0, 0, 1)
    for y, col, n in ((1.92, GOLD, 1), (1.02, BLUE, 7)):
        ax.plot([xa, xa + L], [y, y], color=col, lw=2.2, alpha=0.55 * a, zorder=3)
        for j in range(n + 1):
            f = j / n
            if run >= f - 1e-6:
                k = 1 if j % 2 == 0 else -1
                arrow(ax, xa + L * f, y - 0.30 * k, xa + L * f, y + 0.30 * k, a, col, lw=3.4, head=17, zorder=5)
        if 0 < run < 1:
            glowdot(ax, xa + L * run, y, RED, a, ms=9, zorder=6)


def discs(ax, q, a, HX=HX, HY=HY, inner=1.0, blue_in=1.0, heat=1.0, extra=0.0):
    """The outer horizon's area as a gold disc, the inner's laid on it: what it covers is the spin's part, the bare rim the heat's."""
    if a <= 0:
        return
    R = 2.35
    Ro = R * math.sqrt(1 + extra)
    ri = R / math.sqrt(q) * math.sqrt(inner)
    ax.add_patch(mp.Circle((HX, HY), Ro, fc=mix('#5d4a24', '#8c2f28', heat), ec=GOLD, lw=4, alpha=a, zorder=3))
    if extra > 0:
        ax.add_patch(mp.Annulus((HX, HY), Ro, max(1e-3, Ro - R), fc=HEAT, ec='none', alpha=a, zorder=3.4))
    if blue_in > 0:
        u = ease(blue_in)
        bx, by = lerp(HX - 4.6, HX, u), HY + 0.8 * math.sin(math.pi * u)
        ax.add_patch(mp.Circle((bx, by), ri, fc=mix(BLUE, '#1f4a63', 0.35), ec=BLUE, lw=3.2, alpha=a, zorder=4))


def share_bar(ax, q, a, both=1.0, HX=HX, gap=0.0):
    """Spin's part and heat's part of the outer area, end to end: one."""
    if a <= 0:
        return
    x0, L, y, h = HX - 2.5, 5.0, 1.35, 0.5
    s = L / q
    ax.add_patch(mp.Rectangle((x0 - gap, y), s, h, fc=SPIN, ec='none', alpha=a, zorder=4))
    ax.add_patch(mp.Rectangle((x0 + s + gap, y), L - s, h, fc=HEAT, ec='none', alpha=a * both, zorder=4))
    ax.add_patch(mp.Rectangle((x0, y), L, h, fc='none', ec=WHITE, lw=2.4, alpha=a * both * (1 - min(1, 3 * gap)), zorder=5))


def ladder(fig, t, B):
    s5 = B.s(5)
    if t < s5 - 0.25:
        return
    ax = cam(fig, zorder=1)
    c = lambda i, f: cue(B, i, f)
    D = rung_at(t, B)
    q = D - 1
    end = at(t, c(9, 'And trading') - 0.4, 0.9)                 # what is not the last rung leaves
    quiet = at(t, c(6, 'Lay the inner') - 0.5, 0.8) * (1 - at(t, B.s(8) - 0.15, 0.6))      # the discs have the floor
    # the parabola of the box, already touching, travels to the top rung and opens
    go = at(t, s5 - 0.25, 1.2)
    y = lerp(2.75, yd(D), go)
    w = (xr(q / 2) - xr(0.5)) * at(t, s5 + 0.55, 1.2)
    mid = lerp(2.1 + 7.9 / math.sqrt(3), XB + w / 2, go)
    kk = lerp(3 * 2.5 / 7.9 ** 2, lerp(0.62, 0.36, (D - 2) / 6), go)
    x = np.linspace(-6, 6, 700)
    yc = y + kk * (x * x - w * w / 4)
    top = lerp(4.6, 8.25, go)
    pic = 1 - 0.72 * at(t, c(5, 'stand them') + 0.6, 0.8) * (1 - at(t, c(9, 'there\'s no rim') - 0.2, 1.0))      # bright at both ends of the climb
    m = (yc < min(top, y + 5.0))
    glow(ax, mid + x[m], yc[m], WHITE, pic * (1 - quiet), lw=3.0, zorder=3)
    ax.plot([lerp(1.6, XB, go), lerp(14.0, XB + max(w, 0), go)], [y, y], color=GREY, lw=2.0, alpha=0.8 * (1 - go), zorder=2)
    ln = at(t, c(9, "there's no rim") - 0.1, 1.2)
    ax.plot([XB - 6.0 * ln, XB + 6.0 * ln], [Y2, Y2], color=GREY, lw=2.0, alpha=0.8 * ln, zorder=2)
    # the ladder: rails and rungs
    la = at(t, c(5, 'on a ladder') - 0.2, 0.9) * (1 - end) * (1 - quiet)
    if la > 0:
        g = at(t, c(5, 'on a ladder') - 0.1, 1.5)
        dd = 8 - 6 * g
        ax.plot([XB, XB], [yd(8) + 0.45, yd(dd)], color=BLUE, lw=5, alpha=0.75 * la, zorder=2.6, solid_capstyle='round')
        ax.plot([xr(3.5) + 0.45 * SX * 0.5 / 0.8, xr((dd - 1) / 2)], [yd(8) + 0.45, yd(dd)], color=GOLD, lw=5, alpha=0.75 * la, zorder=2.6, solid_capstyle='round')
        for d in RUNGS:
            on = at(8 - dd, 8 - d - 0.2, 0.5) if d < 8 else 1.0
            here = max(0.0, 1 - abs(D - d) / 0.6)
            ax.plot([XB, xr((d - 1) / 2)], [yd(d)] * 2, color=mix('#6d7484', WHITE, here), lw=3.0 + 3.0 * here, alpha=la * on, zorder=2.7)
            if d > 2:
                lab(ax, xr((d - 1) / 2) + 0.42, yd(d), f'{d - 1} : 1', la * on * (0.45 + 0.55 * here) * at(t, c(5, 'seven times as far') - 0.3 if d == 8 else B.s(8) - 0.1, 0.6), GOLD if here > 0.4 else GREY, 24, ha='left')
    # the inner rail is plumb, the outer one leans in: a light runs down each as it is named
    for i, fr, dur, col, X in ((8, 'The inner horizon never', 2.3, BLUE, lambda d: XB), (8, 'The outer one', 2.6, GOLD, lambda d: xr((d - 1) / 2))):
        u = (t - c(i, fr)) / dur
        if 0 < u < 1:
            for j in range(9):
                v = max(0.0, u - 0.018 * j)
                glowdot(ax, X(8 - 6 * v), yd(8 - 6 * v), col, la * (0.9 - 0.1 * j) * min(1, 6 * (1 - u)), ms=17 - 1.4 * j, r=2, zorder=6.4)
    u = (t - c(9, 'Both horizons') - 0.05) / 1.5                # and at the foot of the ladder the two lights meet
    if 0 < u < 1.35:
        for j in range(9):
            v = min(1.0, max(0.0, u - 0.022 * j))
            for col, x_ in ((BLUE, XB), (GOLD, xr((7 - 6 * v) / 2))):
                glowdot(ax, x_, yd(8 - 6 * v), col, la * (0.9 - 0.1 * j) * min(1, 6 * (1.35 - u)), ms=17 - 1.4 * j + 10 * max(0.0, u - 1), r=2, zorder=6.4)
    # how far out: the inner distance, laid end to end from the centre
    ca = la * at(t, c(5, 'the outer') - 0.4, 0.6) * (1 - at(t, c(5, 'And the inside') + 0.4, 0.7))
    if ca > 0:
        ax.plot([xr(0)] * 2, [yd(8) - 0.75, yd(8) + 0.45], color=WHITE, lw=2.2, ls=(0, (4, 4)), alpha=0.8 * ca, zorder=2.6)
        lab(ax, xr(0), yd(8) - 1.05, 'centre', ca, WHITE, 22)
        n = 7 * np.clip((t - c(5, 'seven times as far') + 0.25) / 1.5, 0, 1)
        for j in range(7):
            f = min(1.0, max(0.0, n - j))
            if f > 0:
                X0 = xr(0.5 * j)
                hop = np.linspace(0, math.pi * f, 20)
                ax.plot(X0 + SX * 0.25 * (1 - np.cos(hop)), yd(8) - 0.10 - 0.42 * np.sin(hop), color=BLUE, lw=4, alpha=ca, zorder=6.2, solid_capstyle='round')
    sp = at(t, c(6, 'the space between') - 0.15, 0.5) * (1 - quiet) * at(float(xr(q / 2)) - XB, 0.28, 0.35)      # it closes with the gap
    if sp > 0:
        glow(ax, [XB + 0.12, xr(q / 2) - 0.12], [y, y], HEAT, sp, lw=6.5 + 2.0 * math.sin(5 * t), zorder=5.5)
    # the two horizons on the rung we stand on
    pb = 0.0 if t < s5 + 0.5 else 1.0
    same = at(t, c(9, 'And trading') + 0.1, 0.5) * (1 - at(t, B.s(10) - 0.3, 0.5))
    gm = 14 if w > 0.05 else 11
    glowdot(ax, mid - w / 2, y, BLUE, 1 - quiet, ms=14, zorder=6)
    glowdot(ax, mid + w / 2, y, GOLD, 1 - quiet, ms=gm, zorder=6.5)
    if same > 0:                                               # trading them changes nothing
        ph = 2 * math.pi * ease((t - c(9, 'And trading') - 0.2) / 2.4)
        for k, col in ((0, BLUE), (1, GOLD)):
            glowdot(ax, XB + 0.8 * same * math.cos(ph + math.pi * (1 - k)), Y2 + 0.42 * same * math.sin(ph + math.pi * (1 - k)), col, 0.95 * same, ms=14, zorder=6.8)
    ha = at(t, c(8, 'at one half') - 0.55, 0.5) * (1 - end)
    lab(ax, XB - 0.35, yd(5.4), r'$\frac{1}{2}$', ha, BLUE, 44, ha='right')
    lab(ax, XB, yd(8) + 0.75, 'inner', at(t, c(5, 'as the inner') - 0.2, 0.5) * (1 - at(t, B.s(6) - 0.2, 0.5)), BLUE, 24)
    lab(ax, xr(3.5) + 0.35, yd(8) + 0.75, 'outer', at(t, c(5, 'the outer') - 0.1, 0.5) * (1 - at(t, B.s(6) - 0.2, 0.5)), GOLD, 24)
    # left: the hole itself, then its two areas
    s6 = c(6, 'Lay the inner')
    ga = at(t, c(5, 'stand them') - 0.1, 0.9) * (1 - at(t, s6 - 0.35, 0.7))
    globe(ax, q, t, ga)
    lab(ax, 0.6, 8.35, 'drawn by distance from the centre', ga * at(t, c(5, 'stand them') + 0.8, 0.6), GREY, 20, ha='left')
    ta = ga * at(t, c(5, 'seven times as hot') - 0.2, 0.5)
    tracks(ax, t, c(5, 'seven flips') - 0.15, ta)
    lab(ax, 0.62, 2.55, 'flips', ta * at(t, c(5, 'seven flips') - 0.2, 0.4), WHITE, 24, ha='left')
    da = at(t, s6 - 0.2, 0.6) * (1 - at(t, c(9, 'and the hole') + 0.1, 0.8))
    heat = at(t, c(6, 'The rim') - 0.1, 0.7)
    bl = 0.0 if t < s6 else 0.02 + 0.98 * float(np.clip((t - c(6, 'on the outer') + 0.45) / 1.2, 0, 1))
    # beat 7: the ledger
    s, dm, wk, ht, A = ledger()
    f = float(np.clip((t - c(7, 'the hole gains') + 0.1) / (c(7, 'accounts for') - c(7, 'the hole gains') + 0.3), 0, 1))
    back = at(t, B.s(8) - 0.5, 0.7)
    ex = float(np.interp(f, s, A)) / A[0] - 1
    hx = lerp(HX, 8.0, at(t, s6 + 0.1, 1.0)) if t < B.s(7) - 0.5 else lerp(lerp(8.0, 5.0, at(t, B.s(7) - 0.5, 1.0)), HX, at(t, B.s(8) - 0.5, 0.9))
    discs(ax, q, da, HX=hx, heat=heat, blue_in=bl, inner=1 + (float(np.interp(f, s, inner_area())) - 1) * (1 - back), extra=ex * (1 - back))
    sh = da * (at(t, c(6, 'What it covers') - 0.2, 0.5) * (1 - at(t, B.s(7) - 0.3, 0.5)) + at(t, B.s(8) + 0.2, 0.5))
    lab(ax, hx, 2.32, 'share of the outer area', sh, GREY, 22)
    lab(ax, hx, HY, 'spin', da * at(t, c(6, "the spin's") - 0.2, 0.5) * (1 - at(t, B.s(7) - 0.2, 0.5)), WHITE, 28)
    lab(ax, hx, HY + 1.62, 'heat', da * at(t, c(6, "is the heat's") - 0.1, 0.5) * (1 - at(t, B.s(7) - 0.2, 0.5)), WHITE, 28)
    ba = da * at(t, c(6, "the spin's") - 0.1, 0.5) * (1 - at(t, B.s(7) - 0.1, 0.5) + at(t, B.s(8) - 0.1, 0.5))
    share_bar(ax, q, ba, both=heat, HX=hx, gap=1.1 * (1 - at(t, c(6, 'Together') + 0.1, 1.5)))
    lab(ax, hx, 0.98, 'one', da * at(t, c(6, 'always make one') + 0.1, 0.5) * (1 - at(t, B.s(7) - 0.2, 0.5)), WHITE, 26)
    if B.on(7) or t > B.s(7) - 0.3:
        book(ax, t, B, f, s, dm, wk, ht, hx)
    # beat 9: the ring opens out
    rg = at(t, c(9, 'perfectly cold') - 0.3, 0.6) * (1 - end)
    if rg > 0:
        u = float(np.clip((t - c(9, 'Its ring') + 0.25) / 3.6, 0, 1))
        R = 1.35 * math.exp(5.2 * u ** 1.6)
        yb = 3.65
        ph = np.linspace(-math.pi, math.pi, 4001) if R < 12 else np.linspace(-12 / R, 12 / R, 600)
        X, Y = HX + R * np.sin(ph), yb + R * (1 - np.cos(ph))
        m = (X > -0.5) & (X < 6.1) & (Y < 9.5)
        glow(ax, np.where(m, X, np.nan), np.where(m, Y, np.nan), RED, rg, lw=3.4, zorder=3)
        bx = HX - 1.2 + min(2.9, 0.42 * (t - c(9, 'perfectly cold')))       # the arrow creeps, and never comes round
        an = math.asin(np.clip((bx - HX) / R, -1, 1))
        by = yb + R * (1 - math.cos(an))
        arrow(ax, bx, by - 0.45, bx, by + 0.75, rg, UP, lw=6, head=28, zorder=6)
        glowdot(ax, bx, by, WHITE, rg, ms=12, zorder=7)
    lab(ax, HX, 2.55, 'no flip', rg * at(t, c(9, 'nothing comes back') - 0.1, 0.5), UP, 28)
    lab(ax, XB, 1.75, 'costs nothing', at(t, c(9, 'costs nothing') - 0.2, 0.5) * (1 - at(t, B.s(10) + 0.1, 0.5)), COST, 28)
    # beat 10: a universe that stands still, on the touching point
    still = at(t, c(10, 'A universe') - 0.1, 0.8) * (1 - at(t, B.e(10) - 0.95, 0.6))
    if still > 0:
        cosmos(ax, XB, Y2 + 1.62, 0.95, still, yaw=0.3 + 0.12 * (t - B.s(10)))
        lab(ax, XB + 2.0, Y2 + 0.95, "like Einstein's, 1917,\nwith light for his dust", still * at(t, c(10, 'Einstein') - 0.1, 0.5), WHITE, 26, ha='left')


@lru_cache(maxsize=1)
def galaxies():
    g = np.random.default_rng(5)
    n = 90
    th, ph = np.arccos(g.uniform(-1, 1, n)), g.uniform(0, 2 * math.pi, n)
    return np.column_stack([np.sin(th) * np.cos(ph), np.cos(th), np.sin(th) * np.sin(ph)]), g.uniform(5, 26, n)


def cosmos(ax, x, y, r, a, col=GOLD, yaw=0.3):
    """A small round universe with its galaxies; it keeps its size."""
    P, m = galaxies()
    q = P @ rot3(yaw, 0.35).T
    ax.add_patch(mp.Circle((x, y), r, fc='#15203a', ec=col, lw=3, alpha=a, zorder=7))
    c = np.ones((len(m), 4))
    c[:, 3] = np.where(q[:, 2] > 0, 0.95, 0.3) * a
    ax.scatter(x + 0.93 * r * q[:, 0], y + 0.93 * r * q[:, 1], s=m, c=c, lw=0, zorder=7.2)


def book(ax, t, B, f, s, dm, wk, ht, HX):
    """What fell in, and where it went: the two columns stay level."""
    c = lambda fr: cue(B, 7, fr)
    a = at(t, c('Throw') - 0.2, 0.6) * (1 - at(t, B.s(8) - 1.05, 0.5))
    # something falls in
    u = np.clip((t - c('Throw') + 0.05) / 0.95, 0, 1)
    if 0 < u < 1:
        for j in range(8):
            v = max(0.0, u - 0.03 * j)
            ax.plot([lerp(0.4, HX - 1.5, v ** 1.4)], [lerp(8.0, HY + 1.4, v)], 'o', ms=16 - 1.6 * j, color=WHITE, alpha=(0.9 - 0.1 * j) * a, mec='none', zorder=8)
    if a <= 0:
        return
    x0, y0, H, w = 10.4, 1.75, 20.0, 1.2
    ax.plot([x0 - 0.3, x0 + 2 * w + 0.62], [y0, y0], color=GREY, lw=2.2, alpha=a, zorder=4)
    g = lambda A: float(np.interp(f, s, A)) * H
    M_, W_, Q_ = g(dm), g(wk), g(ht)
    x1 = x0 + w + 0.32                                          # the mass on the right, where it went on the left
    ax.add_patch(mp.Rectangle((x1, y0), w, M_, fc=GOLD, ec='none', alpha=a, zorder=4))
    b1, b2 = at(t, c('Part of that') - 0.15, 0.6), at(t, c('The rest is heat') - 0.15, 0.6)
    # the first law is a statement about one small step: at the end the stack is dealt out again, step by step, each with its own spin and its own heat
    m = (t - c('for each small') + 0.3) / 2.2
    if m <= 0:
        ax.add_patch(mp.Rectangle((x0, y0), w, W_ * b1, fc=SPIN, ec='none', alpha=a, zorder=4))
        ax.add_patch(mp.Rectangle((x0, y0 + W_ * b1), w, Q_ * b2, fc=HEAT, ec='none', alpha=a, zorder=4))
    else:
        n = 8
        W8, Q8, M8 = (np.interp(np.linspace(0, 1, n + 1), s, A) * H for A in (wk, ht, dm))
        for j in range(n):
            v = ease((m - 0.6 * j / n) / 0.4)
            dw, dq = W8[j + 1] - W8[j], Q8[j + 1] - Q8[j]
            ax.add_patch(mp.Rectangle((x0, y0 + lerp(W8[j], M8[j], v)), w, dw, fc=SPIN, ec='none', alpha=a, zorder=4))
            ax.add_patch(mp.Rectangle((x0, y0 + lerp(W8[-1] + Q8[j], M8[j] + dw, v)), w, dq, fc=HEAT, ec='none', alpha=a, zorder=4.1))
            if j:
                ax.plot([x0 - 0.12, x1 + w + 0.12], [y0 + M8[j]] * 2, color=BG, lw=3.4, alpha=a * v, zorder=5)
    lab(ax, x1 + w / 2, y0 - 0.38, 'mass', a * at(t, c('gains mass') - 0.1, 0.5), GOLD, 28)
    for nm, y, h_, f_ in (('spin', y0 + W_ / 2, W_, b1), ('heat', y0 + W_ + Q_ / 2, Q_, b2)):
        lab(ax, x0 + w / 2, y, nm, a * f_ * at(h_, 0.45, 0.3) * (1 - at(m, -0.12, 0.12)), BG, 26)
    e = a * b2 * at(t, c('accounts for') + 0.2, 0.5)
    if e > 0:
        ax.plot([x0 - 0.3, x1 + w + 0.3], [y0 + M_] * 2, color=WHITE, lw=2.6, alpha=e, zorder=6)
        # the heat is the rim of new area
        ax.add_patch(mp.FancyArrowPatch((HX + 2.3, HY + 1.35), (x0 - 0.08, y0 + W_ + Q_ * 0.62), arrowstyle='-|>', mutation_scale=24, lw=3.0, color=HEAT, alpha=e * (1 - at(m, -0.1, 0.2)),
                                        connectionstyle='arc3,rad=-0.22', shrinkA=4, shrinkB=2, zorder=8))
        lab(ax, HX, 1.95, 'new area', e, HEAT, 28)
    lab(ax, 11.75, 7.6, 'proved', a * at(t, c('proves this') - 0.1, 0.5), GREEN, 28)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    if t >= B.e(10) - 0.35:                                    # the join: exactly the shared picture
        crossing(cam(fig), gap=0.0)
        return
    carried(fig, t, B)
    wheels(fig, t, B)
    box(fig, t, B)
    ladder(fig, t, B)
