"""Mining the hole.

The idea: one right triangle. Its long side is a spinning hole's mass, one leg is locked behind the outer horizon's area, the other is
spin; mining swings the mass down onto the locked leg. Dropped onto the mass, the corner cuts it in the ratio of the two horizons, and at
the edge the cut is at one half. The same triangle is then a sheet of the gauge lattice (its two levels are the two horizons, and the
share that could be mined bounds every loop), and its angle is one plaquette, a page of a book whose other pages are a hole's further
planes of spin: two more dimensions each.

Claims:
- in the ergosphere both senses of light round the hole go the hole's way; at its edge one stands still: the rates are the two null
  directions of the metric on a circle, (-g_tf +- sqrt(g_tf^2 - g_tt g_ff))/g_ff -> Vendor/Whole/Dec30/ShannonGravity/MirrorRing.lean
  light_round_iff, bwd_sign; d_t spacelike exactly there:
  Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean kerr_dt_pos_iff, kerr_dt_ergoregion. (Light is led round by mirrors: a circle
  is not a free path.)
- the tipping wedge is those two rates; red: the directions in it with negative energy -(g_tt + g_tf w), which exist exactly where
  d_t has left the wedge -> classical, from the same metric; split_neg_iff
- the split: a body of unit mass and energy at a turning point breaks into two flashes at turning points, energies (1 +- sqrt(2M/r))/2,
  one negative exactly inside the ergosphere -> PenroseProcess.lean split_energies, split_neg_iff, split_roots. Drawn at a = 0.99 M,
  r = 1.25 M: the three equatorial geodesics integrated from Carter's radial equation (Dec24/GravityLaw/KerrGeodesic/Carter.lean
  radial_equation), in Kerr-Schild coordinates; the body starts at rest far away. That no more than 20.7% can be gained this way:
  escape_le (not said)
- the hole then loses mass and spin -> penrose_step (L of the piece that falls in is computed: negative)
- the area does not shrink: Hawking's area theorem, classical physics (a hole that radiates loses area: 'short of quantum effects'); what it says about a step: area_grows_iff, area_fixed_iff
- M^2 = M_irr^2 + J^2/(4 M_irr^2), M_irr^2 = A+/16pi, and the other leg squared is A-/16pi -> christodoulou :104, irrSqInner_eq_rot,
  mass_sq_two_horizons. So the squares on the legs are the two areas (over 16 pi). Mining at fixed area is the limit of best steps
  (area_fixed_iff); then the gold circle, radius sqrt(r+^2 + a^2) = 2 M_irr, does not move
- the foot of the height cuts the long side as the squares of the legs, r+ : r- -> irrShare_eq, irrShare_area (shares of M^2), with
  Euclid's theorem; the height is a/2, so the corner on its half circle is the spin. One half exactly at the edge: irrShare_eq_half_iff.
  On the hole of a prime the share is the larger root over the sum: irrShare_hole
- the lattice here is SU(2), not the strong force's SU(3): the bound needs a centre element z, z^2 = 1, acting as -1 (hzz, hωχ of wilson_le_mined')
- a sheet's two levels (no flux, flux) are a hole's horizons at every coupling, on tori of even side
  -> SheetBound.lean sheet_pair_is_hole; Dec25/ToricCode/SheetHole.lean sheet_levels_flux
- every rectangle R x T (sides the lattice's side over powers of two, T at most half) has |<W>| <= C (mined share)^(RT/n^2)
  -> SheetBound.lean:94 wilson_le_mined'. The bars are share^(RT/n^2), without C
- quarks confined would need the share to fall exponentially in the sheet's area -> SheetBound.lean:21-25 (what is not here). Proved for SU(2) at strong coupling -> Dec25/ToricCode/WilsonArea.lean:82
  pairStiff_sheet_le, :94 wilson_area_strong; at weak coupling -> open (VortexArea; README claim 2)
- at strong coupling confinement holds for any number of colours: every SU(N), N >= 2, one constant for all of them, the rectangles as above, |<W>| <= (N^2 + 1) (1152 eps)^(RT),
  eps = 1 - e^(-2 beta), 576 eps <= 1/2 -> Dec25/ToricCode/CentreArea.lean:78 wilson_area_strong_su, from :63
  wilson_area_strong_centre (any group with a scalar centre element of prime order); the cost of the twist itself, for every power of it: :50 centre_deficit_area. "Confinement" is Wilson's criterion for still quarks: loops fall with
  their area. The ring of colours: the twist is multiplication by a root of one, drawn as the step from each colour to the next -> schematic
- the shares drawn for the growing sheet are those of SU(2) on the two-dimensional torus, sum over odd k of W_k^A over the sum over all k,
  W_k = I_(k+1)(b)/I_1(b), b = 20, where the fall is a theorem -> TorusSheet.lean torus_stiffness_le_tension; labelled on screen
- the angle at the corner: cos = M_irr/M = r/sqrt(r^2 + a^2), the half trace of the SU(2) plaquette (r + i a)/sqrt(r^2 + a^2)
  -> MyersPerryProcess.lean mpIrr_ratio, mpIrr_share_kerr; Dec25/WeakCoupling/GluedHole.lean plane, c0_plane (a reading of each plane at the horizon)
- in 2n + 2 dimensions a hole can spin in n planes at once, each at its own rate -> Myers and Perry 1986, classical; the tree's horizonFn takes
  any spins a_1 .. a_n, and any set of turns is some hole's: GluedHole.lean:140 every_glue_is_a_hole. Drawn first as the hole: Kerr's skins (M = 3/2,
  a = sqrt 5/2) with a belt of dust for each plane; each belt starts still and turns without moving the others. Schematic, said on screen: the
  planes meet in one point only, which three dimensions cannot show; the rates are not to scale, and the skin drawn stays Kerr's outer one, closed
  into the gold ball with turning meridians that p3_ladder draws for the same hole
- each plane of a Myers-Perry hole reads as one plaquette, and one more adds two dimensions; kappa r + 1/2 = sum of cos^2
  -> GluedHole.lean:78 temperature_is_plaquettes, :109 glue_plane, every_glue_is_a_hole. A reading of the horizon, not a claim that a
  lattice state is a hole
- cold exactly when the squares add to one half; with all spins equal (the bars; unequal spins are not covered by mpIrr_extremal): 1/sqrt(2), 1/2, 1/sqrt(6) of the mass is locked in 4, 6, 8 dimensions
  -> MyersPerryProcess.lean planes_share, mpIrr_extremal, cell_numbers
Changed from the last cut: (27 December) beat 6 says what strong coupling is, twists loosely held; beat 7 says plaquette in words, the twist round one square. (26 December) confinement at strong coupling for any number of colours, end of beat 6. Before that: the higher-dimensional hole is shown before its pages, spinning in one plane, then two, then three, and each plane lifts
off it to become its page; the area meter is gone (nothing said what it was); the squares on the legs of the triangle are the discs of the two
horizons, carried over; the sheet grows while the share dies; every picture is timed on its word.
"""
from engine import TAIL, cue as word_at
from kit import *
from sec.p3_kerr import draw_hole, skin, striped, SA
from sec.p3_focus import first_bundle

TITLE = 'Mining a black hole'
BEATS = [
    ("A spinning hole is a flywheel. Run light both ways round a ring of mirrors. Far out, the two flashes part. Close in, space is dragged "
     "so hard that both go the same way.", 0.6),
    ("In there, energy can be negative. Seen from far off, energy counts how a thing moves through far-off time. Inside the shell, that time "
     "has tipped out of every possible future, and whatever fights the drag hard enough counts for less than nothing.", 0.3),
    ("So let something fall in and split. One piece drops through the horizon owing energy. The other climbs out with more than you sent in, "
     "and the hole pays, in mass and in spin.", 0.5),
    ("How much can you take? Short of quantum effects, the outer horizon's area can never shrink. So draw the mass as the long side of a "
     "right triangle. One leg is locked behind that area. The other is spin. Mine the spin, and the mass swings down onto the leg it can't pass.", 0.5),
    ("Drop a line from the right angle, and it cuts the mass in two, in the ratio of the two horizons, the two roots. More spin lifts the "
     "corner round its circle. At the top, the cold edge, the cut falls at exactly one half.", 0.3),
    ("Now take a sheet of the lattice, for the strong force's simplest cousin. It too has two levels, with flux and without, and they make the "
     "same triangle. Its rectangular loops are held below a power of the spin's share, and the power grows with the loop's area.", 0.2),
    ("So quarks there stay confined if that share dies away exponentially with the sheet's area. Where the twists are loosely held, which "
     "is called strong coupling, that's proved, and confinement holds for any number of colours. Where they're held tight, it's open.", 0.4),
    "This hole turns in one plane. Read its spin as an angle, and it's something we know: the twist round one square of the grid.",
    ("Add two dimensions, and a hole can turn in a second plane, at its own speed. Add two more: a third. Each plane reads as one more square, "
     "glued on along a shared edge.", 0.2),
    ("The squared shadows of the turns add up, and what stands above one half is the heat.", 0.8),
    "Cold is one half again, now split among the planes. So the more ways a hole can spin, the more of it you can mine. But why does a horizon "
    "hold light at all? Follow a bundle of light as it begins to close.",
]


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.15) / d)


M0, A0, R0 = 1.0, 0.99, 1.25                    # the hole and the place of the split
SHARE0 = (1 + math.sqrt(1 - A0 * A0)) / 2       # its locked share of M^2


# ------------------------------------------------------------------------------------------------------------ geodesics

def Del(r):
    return r * r - 2 * M0 * r + A0 * A0


def split_constants():
    s = math.sqrt(Del(R0))
    e1 = (1 + math.sqrt(2 * M0 / R0)) / 2
    e2 = 1 - e1
    l1 = e1 * R0 * R0 / (s + A0) + A0 * e1
    l2 = e2 * R0 * R0 / (A0 - s) + A0 * e2
    return e1, l1, e2, l2


def radial(E, L, mu, out, rstop, h=2e-3):
    acc = lambda r: (E * (r * r + A0 * A0) - A0 * L) * 2 * E * r - (r - M0) * ((L - A0 * E) ** 2 + mu * r * r) - Del(r) * mu * r
    r, w, R, W = R0, 0.0, [R0], [0.0]
    while (r < rstop) if out else (r > rstop):
        k1 = (w, acc(r))
        k2 = (w + h / 2 * k1[1], acc(r + h / 2 * k1[0]))
        k3 = (w + h / 2 * k2[1], acc(r + h / 2 * k2[0]))
        k4 = (w + h * k3[1], acc(r + h * k3[0]))
        r += h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        w += h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        R.append(r)
        W.append(w)
    return np.array(R), np.array(W), h


def track(R, W, h, E, L, mu):
    """The angle and the time of Kerr-Schild coordinates along a radial motion."""
    P = E * (R * R + A0 * A0) - A0 * L
    K = (L - A0 * E) ** 2 + mu * R * R
    q = np.where(W <= 0, K / (P - W), (P + W) / Del(R))
    c = lambda f: np.concatenate([[0], np.cumsum((f[1:] + f[:-1]) / 2 * h)])
    return c((L - A0 * E) + A0 * q), c(A0 * (L - A0 * E) + P + 2 * M0 * R * q)


def prepare(work):
    f = data_path(work, 'p3_penrose.npz')
    if os.path.exists(f):
        return
    e1, l1, e2, l2 = split_constants()
    l0 = l1 + l2
    out = {}
    R, W, h = radial(1.0, l0, 1.0, True, 16.0)
    R, W = R[::-1], -W[::-1]
    ph, ta = track(R, W, h, 1.0, l0, 1.0)
    out['in'] = np.stack([R, ph - ph[-1], ta - ta[-1]])
    R, W, h = radial(e1, l1, 0.0, True, 16.0)
    ph, ta = track(R, W, h, e1, l1, 0.0)
    out['out'] = np.stack([R, ph, ta])
    R, W, h = radial(e2, l2, 0.0, False, 0.90)
    ph, ta = track(R, W, h, e2, l2, 0.0)
    out['neg'] = np.stack([R, ph, ta])
    np.savez(f, **out)


@lru_cache(maxsize=1)
def orbits():
    d = np.load(data_path(workdir(), 'p3_penrose.npz'))
    off = math.radians(-100)
    res = {}
    for k in ('in', 'out', 'neg'):
        r, ph, ta = d[k]
        z = (r + 1j * A0) * np.exp(1j * (ph + off))
        res[k] = (z.real, z.imag, ta, r)
    return res


# ------------------------------------------------------------------------------------------------------ the hole from above

def horizons(M, a):
    d = math.sqrt(max(0.0, M * M - a * a))
    return M + d, M - d


def null_rates(M, a, r):
    """The two rates of light led round the circle r, and the rate at which energy changes sign."""
    gtt, gtf, gff = -(1 - 2 * M / r), -2 * M * a / r, r * r + a * a + 2 * M * a * a / r
    s = math.sqrt(gtf * gtf - gtt * gff)
    return (-gtf - s) / gff, (-gtf + s) / gff, -gtt / gtf


def circle(ax, cx, cy, R, color, lw=2.0, a=1.0, z=3, **kw):
    th = np.linspace(0, 2 * math.pi, 181)
    ax.plot(cx + R * np.cos(th), cy + R * np.sin(th), color=color, lw=lw, alpha=min(1, a), zorder=z, **kw)


def top(ax, cx, cy, sc, M, a, t, al, rate=2.6, shell=1.0, inner=True, z=2):
    """The hole seen down its axis: Kerr-Schild radii sqrt(r^2 + a^2)."""
    if al <= 0:
        return
    rp, rm = horizons(M, a)
    Rp, Rm, Re = (sc * math.sqrt(x * x + a * a) for x in (rp, rm, 2 * M))
    ax.add_patch(mp.Circle((cx, cy), Re, fc=PURPLE, alpha=0.20 * al * shell, lw=0, zorder=z))
    circle(ax, cx, cy, Re, PURPLE, 2.4, 0.95 * al * shell, z + 0.1)
    ax.add_patch(mp.Circle((cx, cy), Rp, fc='#05060a', alpha=al, lw=0, zorder=z + 0.2))
    w = a / (rp * rp + a * a) * rate * t
    for k in range(8):                                                       # marks on the skin, turning with it
        p = w + 2 * math.pi * k / 8
        ax.plot([cx + 0.86 * Rp * math.cos(p), cx + 0.985 * Rp * math.cos(p)], [cy + 0.86 * Rp * math.sin(p), cy + 0.985 * Rp * math.sin(p)],
                color=GOLD, lw=3, alpha=0.9 * al, zorder=z + 0.3)
    circle(ax, cx, cy, Rp, GOLD, 4.0, al, z + 0.4)
    if inner and Rm > 0.02:
        circle(ax, cx, cy, Rm, BLUE, 3.0, 0.9 * al, z + 0.3)


def bead(ax, cx, cy, R, p0, p, color, al, ms=12):
    """A flash on a ring, with the way it has come."""
    n = 40
    s = np.linspace(p0, p, n)
    if abs(p - p0) > 1.5:
        s = np.linspace(p - 1.5 * np.sign(p - p0), p, n)
    x, y = cx + R * np.cos(s), cy + R * np.sin(s)
    c = np.concatenate([np.tile(rgb(color), (n - 1, 1)), (np.linspace(0, 0.8, n - 1) * al)[:, None]], 1)
    ax.add_collection(LineCollection(np.stack([np.stack([x[:-1], y[:-1]], 1), np.stack([x[1:], y[1:]], 1)], 1), colors=c, linewidths=5, zorder=7))
    glowdot(ax, x[-1], y[-1], color, al, ms=ms, r=2, zorder=8)


# --------------------------------------------------------------------------------------------------------- the frame

def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    heading(ax, 'Mining a black hole', B.win(0, 0))
    if t < B.s(2) + 1.0:
        act_drag(ax, t, B)
    if B.s(2) - 0.4 < t < B.s(3) + 0.6:
        act_split(ax, t, B)
    if B.s(3) - 0.1 < t < land(B) + 0.6:
        act_triangle(ax, t, B)
    if B.s(5) - 0.1 < t < B.s(7) + 0.6:
        act_sheet(ax, t, B)
    if t > B.s(7) - 0.1:
        act_book(ax, t, B)


RINGS = ((3.6, 'far'), (2.0, 'edge'), (1.42, 'near'))


def act_drag(ax, t, B):
    s0, s1, s2 = B.s(0), B.s(1), B.s(2)
    c_run, c_far, c_close, c_same = (cue(B, 0, f) for f in ('Run light', 'Far out', 'Close in', 'both go'))
    al = 1 - ease((t - s2) / 0.8)
    cx, sc = keyed(t, [(s1 - 0.2, (8.0, 0.98)), (s1 + 1.4, (4.55, 0.98))])
    cy = 4.45
    # the hole of the last section, swung round until we look down its axis
    tip = keyed(t, [(c_run - 1.3, 0.0), (c_run + 0.5, 1.0)])
    if tip < 1:
        draw_hole(ax, 1.5, lerp(SA, 1.5 * A0, tip), 8.0, lerp(4.5, cy, tip), lerp(1.42, 0.98 / 1.5, tip), t, al=min(1.0, (1 - tip) / 0.35),
                  pitch=lerp(0.42, math.pi / 2, tip), dust=1 - tip, shell=1.0)
    top(ax, cx, cy, sc, M0, A0, t, al * ease((tip - 0.55) / 0.4))
    # light led both ways round the rings, let go together: once far out, then again with the two rings close in
    dim = 1 - 0.75 * ease((t - s1) / 1.0)
    life = 5.2
    if t < c_close:
        u, f = t - c_run - 0.5, min(1.0, max(0.0, (c_close - t) / 0.4))
    else:
        u = (t - c_close) % life
        f = min(1.0, max(0.0, (life - u) / 0.5))
    f *= min(1.0, max(0.0, u / 0.3)) * al
    u = max(0.0, u)
    for r, nm in RINGS:
        R = sc * math.sqrt(r * r + A0 * A0)
        show = at(t, c_run + 0.2, 0.7) if nm == 'far' else at(t, c_close, 0.5)
        lo, hi, _ = null_rates(M0, A0, r)
        if nm == 'far':
            circle(ax, cx, cy, R, GREY, 1.6, 0.7 * al * show, 3, ls=(0, (2, 5)))
        p0 = math.pi / 2
        k = 2.1
        fd = 0.45 if nm == 'far' and t > c_close else 1.0
        bead(ax, cx, cy, R, p0, p0 + hi * k * u, GREEN, f * show * dim * fd)
        bead(ax, cx, cy, R, p0, p0 + lo * k * u, WHITE, f * show * dim * fd)
    k = B.win(0, 0)
    txt(ax, cx + 3.15, cy + 3.1, 'they part', at(t, c_far + 0.5) * (1 - at(t, c_close + 0.3)), size=28, color=WHITE)
    a2 = at(t, c_same - 0.3) * k
    txt(ax, cx - 2.75, cy - 3.35, 'dragged the same way', a2, size=28, color=PURPLE, ha='right')
    arrow(ax, cx - 2.7, cy - 3.1, cx - 1.45, cy - 1.75, a=a2, color=PURPLE, lw=2.4, head=16)
    if B.on(1):
        act_wedge(ax, t, B, cx, cy, sc, al)


def act_wedge(ax, t, B, cx, cy, sc, al):
    """The possible futures at one place, as light allows them; the place moves in through the shell."""
    c_far, c_in, c_tip, c_every, c_fight = (cue(B, 1, f) for f in ('Seen from', 'Inside', 'has tipped', 'every possible', 'whatever fights'))
    a1 = at(t, B.s(1) + 0.5, 0.8) * al
    r = keyed(t, [(c_far + 0.6, 3.6), (c_in, 2.0), (c_in + 0.4, 2.0), (c_every, 1.36)])
    lo, hi, zero = null_rates(M0, A0, r)
    # the place, on the map
    R = sc * math.sqrt(r * r + A0 * A0)
    p = math.radians(38)
    px, py = cx + R * math.cos(p), cy + R * math.sin(p)
    glowdot(ax, px, py, YELLOW, a1, ms=13, zorder=9)
    # the wedge: across is the way round, up is far-off time
    X0, Y0, H, k = 10.9, 1.5, 5.3, 8.2
    P = lambda w, h=1.0: (X0 + k * w * h, Y0 + H * h)
    ax.plot([px, X0 - 0.25], [py, Y0 + 0.1], color=YELLOW, lw=1.2, ls=(0, (3, 5)), alpha=0.5 * a1, zorder=1)
    ax.add_patch(mp.Polygon([(X0, Y0), P(lo), P(hi)], closed=True, fc=GREEN, alpha=0.16 * a1, lw=0, zorder=2))
    if zero > lo:                                                           # inside the shell: a sliver of negative energy
        ax.add_patch(mp.Polygon([(X0, Y0), P(lo), P(zero)], closed=True, fc=RED, alpha=0.45 * a1, lw=0, zorder=2.2))
    n = 13
    run = (t * 0.45) % 1.0
    for j in range(n):
        w = lo + (hi - lo) * j / (n - 1)
        c = RED if w < zero and zero > lo else GREEN
        x, y = P(w)
        ax.plot([X0, x], [Y0, y], color=c, lw=1.2, alpha=0.5 * a1, zorder=3)
        for h in ((run + 0.0) % 1, (run + 0.5) % 1):
            qx, qy = P(w, h)
            ax.plot([qx], [qy], 'o', ms=5, color=c, alpha=a1 * math.sin(math.pi * h), mec='none', zorder=4)
    glow(ax, [X0, P(hi)[0]], [Y0, P(hi)[1]], GREEN, a=a1, lw=3.2, r=2)
    glow(ax, [X0, P(lo)[0]], [Y0, P(lo)[1]], WHITE, a=a1, lw=3.2, r=2)
    out = ease((2.0 - r) / 0.15)
    arrow(ax, X0, Y0, X0, Y0 + H + 0.35, a=a1, color=mix(YELLOW, RED, out), lw=4, head=24, zorder=6)
    glowdot(ax, X0, Y0, YELLOW, a1, ms=11, zorder=7)
    txt(ax, X0 - 0.2, Y0 + H + 0.8, 'far-off time', a1, size=24, color=mix(YELLOW, RED, out), ha='center')
    txt(ax, X0 + 2.2, Y0 + 1.5, 'every\npossible\nfuture', a1 * (1 - out), size=26, color=GREEN)
    a3 = at(t, c_fight, 0.7) * a1
    txt(ax, X0 + 1.9, Y0 + 1.1, 'energy\nbelow zero', a3, size=28, color=RED)


# ----------------------------------------------------------------------------------------------------------- the split

def act_split(ax, t, B):
    s2, e2 = B.s(2), B.e(2)
    L = e2 - s2
    al = ease((t - s2 + 0.3) / 0.8) * (1 - ease((t - e2 + 0.1) / 0.6))
    O = orbits()
    ts = cue(B, 2, 'split') + 0.2                                           # the moment of the split
    c_owe, c_climb, c_more, c_pay = (cue(B, 2, f) for f in ('owing', 'climbs', 'more than', 'the hole pays'))
    cx, cy, sc = keyed(t, [(s2 - 0.3, (4.55, 4.45, 0.98)), (ts, (6.6, 4.4, 1.9)), (c_owe + 0.4, (6.6, 4.4, 1.9)), (c_more + 0.8, (6.4, 4.3, 0.80))])
    top(ax, cx, cy, sc, M0, A0, t, al, inner=False)
    X = lambda x: cx + sc * x
    Y = lambda y: cy + sc * y
    e1, l1, en, ln = split_constants()
    # the body: its own clock runs evenly for the eye
    x, y, ta, r = O['in']
    p = min(1.0, max(0.0, (t - s2 + 0.3) / (ts - s2 + 0.3)))
    m = max(2, int(p * len(x)))
    ghost = 1 - 0.65 * ease((t - ts) / 1.0)
    ax.plot(X(x[:m]), Y(y[:m]), color=WHITE, lw=2.4, alpha=0.75 * al * ghost, zorder=5, clip_on=True)
    if p < 1:
        glowdot(ax, X(x[m - 1]), Y(y[m - 1]), WHITE, al, ms=16, zorder=9)
    else:
        fl = math.exp(-((t - ts) / 0.35) ** 2)
        glowdot(ax, X(x[-1]), Y(y[-1]), YELLOW, al * fl, ms=30, zorder=9)
        # out with more
        x, y, ta, r = O['out']
        q = min(1.0, (t - ts) / (e2 - 0.3 - ts))
        m = max(2, int(q * len(x)))
        glow(ax, X(x[:m]), Y(y[:m]), GREEN, a=al, lw=3.2, r=2, zorder=6)
        glowdot(ax, X(x[m - 1]), Y(y[m - 1]), GREEN, al if q < 1 else 0, ms=17, zorder=9)
        # in, owing
        x, y, ta, r = O['neg']
        q = min(1.0, (t - ts) / 2.6)
        m = max(2, int(q * len(x)))
        glow(ax, X(x[:m]), Y(y[:m]), RED, a=al * (1 - 0.6 * ease((t - ts - 2.8) / 1.0)), lw=3.2, r=2, zorder=6)
        glowdot(ax, X(x[m - 1]), Y(y[m - 1]), RED, al * (1 - ease((t - ts - 2.0) / 0.6)), ms=14, zorder=9)
    # the ledger
    la = ease((t - s2 - 0.3) / 0.8) * al
    bx, y0, u = 13.0, 2.7, 4.1
    ax.plot([bx - 0.8, bx + 2.3], [y0, y0], color=GREY, lw=2, alpha=la, zorder=6)
    ax.plot([bx - 0.8, bx + 2.3], [y0 + u] * 2, color=WHITE, lw=1.6, ls=(0, (4, 4)), alpha=0.8 * la, zorder=6)
    ax.add_patch(mp.Rectangle((bx - 0.55, y0), 0.8, u, color=WHITE, alpha=0.9 * la * ghost, zorder=6))
    txt(ax, bx - 0.15, y0 + u + 0.4, 'sent in', la, size=22, color=WHITE, ha='center')
    g, g2 = at(t, c_climb, 1.2), at(t, c_owe - 0.4, 0.9)
    if g2 > 0:
        ax.add_patch(mp.Rectangle((bx + 0.95, y0), 0.8, u * e1 * g, color=GREEN, alpha=0.95 * la, zorder=6))
        ax.add_patch(mp.Rectangle((bx + 0.95, y0 + u * en * g2), 0.8, -u * en * g2, color=RED, alpha=0.95 * la, zorder=6))
        txt(ax, bx + 1.35, y0 + u * e1 + 0.4, 'out', at(t, c_more - 0.3) * la, size=24, color=GREEN, ha='center')
        txt(ax, bx + 1.35, y0 + u * en - 0.42, 'owed', at(t, c_owe) * la, size=24, color=RED, ha='center')
        txt(ax, bx + 0.75, 1.15, 'the hole pays', at(t, c_pay) * la, size=26, color=GOLD, ha='center')


# --------------------------------------------------------------------------------------------------------- the triangle

@lru_cache(maxsize=1)
def torus_shares():
    """SU(2) on the two-dimensional torus of A plaquettes: the share of the sector with flux."""
    from scipy.special import ive
    b, k = 20.0, np.arange(0, 60)
    W = ive(k + 1, b) / ive(1, b)
    f = lambda A: float((W[1::2] ** A).sum() / (W ** A).sum())
    return {n: f(n * n) for n in range(1, 13)}


def sheet_side(t, B):
    """The side of the sheet as beat 6 grows it, two squares at a time (the bound is proved for even sides)."""
    c0, c1 = cue(B, 6, 'if that share'), cue(B, 6, "Where they're held")
    return 4 + 2 * sum(ease((t - lerp(c0, c1, k / 4)) / 1.1) for k in range(4))


def mined_of(n):
    T = torus_shares()
    k = int(n)
    if n == k:
        return T[k]
    return math.exp(lerp(math.log(T[k]), math.log(T[k + 1]), n - k))


def tri_state(t, B):
    """(locked share of M^2) in beats 4 to 7."""
    s5, s6, s7 = B.s(5), B.s(6), B.s(7)
    c_lift, c_top, c_edge = cue(B, 4, 'More spin'), cue(B, 4, 'At the top'), cue(B, 4, 'the cold edge')
    if t < s5 + 0.6:
        return keyed(t, [(c_lift - 1.0, SHARE0 + 0.12), (c_lift, 0.93), (c_lift + 0.3, 0.93), (c_edge + 0.7, 0.5), (s5 + 0.6, 0.5)])
    m = mined_of(sheet_side(t, B)) if t > s6 else torus_shares()[4]
    v = lerp(0.5, 1 - m, at(t, cue(B, 5, 'with flux'), 1.6))
    return lerp(v, SHARE0 + 0.12, ease((t - s7) / 0.8))


def land(B):
    """When the turn by the triangle's angle lands on its page."""
    return cue(B, 7, 'the twist round') - 0.1


def act_triangle(ax, t, B):
    s3, s4, s5, s6, s7 = B.s(3), B.s(4), B.s(5), B.s(6), B.s(7)
    ld = land(B)
    fly = ld - 1.7
    if t < s4 + 0.4:
        mine_triangle(ax, t, B)
    if t < s4 - 0.0:
        return
    # from standing on the locked leg to lying on the mass: turn, then flip over
    x0, y0, D = keyed(t, [(s4, (8.2, 3.75, 4.35)), (s4 + 1.4, (4.4, 5.3, 7.0)), (s4 + 2.6, (3.0, 2.15, 10.0)), (s5, (3.0, 2.15, 10.0)), (s5 + 1.4, (9.2, 3.2, 5.6)),
                          (fly, (9.2, 3.2, 5.6)), (ld, dial_home())])
    sh = tri_state(t, B)
    psi = math.acos(math.sqrt(sh))
    rot = keyed(t, [(s4, 1.0), (s4 + 1.5, 0.0), (fly, 0.0), (ld - 0.1, 1.0)]) * psi
    flip = -math.cos(math.pi * ease((t - s4 - 1.3) / 1.2)) * math.cos(math.pi * ease((t - fly - 0.1) / 1.3))  # -1: corner below the mass; +1: above
    al = ease((t - s4) / 0.4) * (1 - ease((t - ld) / 0.5))
    O = np.array([x0, y0])
    e = np.array([math.cos(rot), math.sin(rot)])
    n = np.array([-e[1], e[0]])
    Q = O + D * e
    F = O + D * sh * e
    h = D * math.sqrt(sh * (1 - sh))
    C = F + flip * h * n
    up = ease((t - s4 - 2.2) / 0.8)
    # its half circle
    ring = 1 - ease((t - fly + 0.2) / 0.6)
    if up * ring > 0:
        th = np.linspace(0, math.pi, 160)
        px, py = partial(x0 + D / 2 - D / 2 * np.cos(th), y0 + D / 2 * np.sin(th), up)
        ax.plot(px, py, color=YELLOW, lw=2.4, alpha=0.75 * al * ring, zorder=2)
    ax.add_patch(mp.Polygon([O, C, Q], closed=True, fc=WHITE, alpha=0.05 * al, lw=0, zorder=1))
    glow(ax, [O[0], C[0]], [O[1], C[1]], GOLD, a=al, lw=5, r=2, zorder=4)
    glow(ax, [C[0], Q[0]], [C[1], Q[1]], BLUE, a=al, lw=5, r=2, zorder=4)
    # the mass, cut by the line dropped from the corner
    c_cut, c_out = max(s4 + 2.4, cue(B, 4, 'it cuts')), cue(B, 4, 'two horizons')
    cut = at(t, c_cut, 0.9) * ring
    ax.plot([O[0], Q[0]], [O[1], Q[1]], color=WHITE, lw=6, alpha=al, solid_capstyle='round', zorder=4.2)
    if cut > 0:
        ax.plot([C[0], C[0] + (F[0] - C[0]) * cut], [C[1], C[1] + (F[1] - C[1]) * cut], color=WHITE, lw=3, ls=(0, (3, 2)), alpha=0.9 * al, zorder=4.1)
        c2 = at(t, c_cut + 0.8)
        ax.plot([O[0], lerp(O[0], F[0], c2)], [O[1], O[1]], color=GOLD, lw=9, alpha=al * ring * min(1, c2 * 4), solid_capstyle='butt', zorder=4.5)
        ax.plot([lerp(Q[0], F[0], c2), Q[0]], [O[1], O[1]], color=BLUE, lw=9, alpha=al * ring * min(1, c2 * 4), solid_capstyle='butt', zorder=4.5)
        a4 = c2 * al * ring * (1 - ease((t - s5 + 0.2) / 0.6))
        txt(ax, (O[0] + F[0]) / 2, y0 - 0.55, 'outer horizon', a4 * at(t, c_out - 0.3), size=26, color=GOLD, ha='center')
        if sh < 0.9:
            txt(ax, (F[0] + Q[0]) / 2, y0 - 0.55, 'inner', a4 * at(t, c_out + 0.1) * ease((0.9 - sh) / 0.08), size=26, color=BLUE, ha='center')
    glowdot(ax, C[0], C[1], WHITE, al, ms=13, zorder=6)
    fold = at(t, cue(B, 4, 'the cut falls') - 0.1, 1.5) * (1 - at(t, s5 - 0.1, 0.4)) * (sh < 0.51)
    if fold > 0:                                                            # the outer part, folded over the cut, covers the inner one exactly
        g = math.pi * (1 - fold)
        low = y0 - 0.17 * ease((fold - 0.8) / 0.2)
        glow(ax, [F[0], F[0] + D * sh * math.cos(g)], [low, low + D * sh * math.sin(g)], GOLD, a=al * min(1, 5 * fold), lw=6, r=1, zorder=4.7)
    # the spin lifts the corner; the mirror at one half
    if t < s5 + 0.6 and up > 0:
        a5 = al * (1 - ease((t - s5) / 0.6))
        k = at(t, cue(B, 4, 'More spin')) * (1 - at(t, cue(B, 4, 'the cut falls') - 0.3, 0.4)) * a5
        txt(ax, C[0] - 0.65, (C[1] + y0) / 2, 'spin', k, size=26, color=WHITE, ha='center')
        top(ax, 2.35, 6.75, 0.62, 1.0, 2 * math.sqrt(sh * (1 - sh)), t, up * a5)
        edge = at(t, cue(B, 4, 'the cold edge') - 0.2) * a5
        ax.plot([x0 + D / 2] * 2, [y0 - 0.2, y0 + D / 2 + 0.55], color=YELLOW, lw=3, alpha=edge, zorder=3)
        txt(ax, x0 + D / 2, y0 + D / 2 + 0.95, 'the cold edge', edge, size=26, color=YELLOW, ha='center')
        txt(ax, x0 + D / 2, y0 - 1.1, '½', edge * at(t, cue(B, 4, 'exactly')), size=38, color=YELLOW, ha='center')
        txt(ax, x0 + D, y0 - 1.15, 'shares of the mass squared', at(t, c_out) * a5, size=20, color=GREY, ha='right')
    # the angle in the corner, for the plaquette
    if t > s7 - 0.2:
        k = at(t, cue(B, 7, 'Read its spin') - 0.3) * al
        g0, g1 = rot, rot + flip * psi
        wedge(ax, O[0], O[1], 0.24 * D + 0.35, min(g0, g1), max(g0, g1), k)


def wedge(ax, x, y, R, a0, a1, al, color=YELLOW):
    if al <= 0:
        return
    th = np.linspace(a0, a1, 40)
    ax.add_patch(mp.Polygon(np.column_stack([np.append(x + R * np.cos(th), x), np.append(y + R * np.sin(th), y)]), closed=True, fc=color,
                            alpha=0.40 * al, lw=0, zorder=5))
    ax.plot(x + R * np.cos(th), y + R * np.sin(th), color=color, lw=4, alpha=al, zorder=5.1)


def disc_to_square(ax, cx, cy, R, x, y, w, u, color, al):
    """The disc of a horizon lets go of the hole and becomes the square on its leg: its area, up to one scale."""
    if al <= 0:
        return
    th = np.linspace(0, 2 * math.pi, 161) + 0.25 * math.pi
    m = np.maximum(np.abs(np.cos(th)), np.abs(np.sin(th)))
    e = ease(u)
    r = lerp(R, w / 2, e) * lerp(np.ones_like(th), 1 / m, e)
    X, Y = lerp(cx, x + w / 2, e) + r * np.cos(th), lerp(cy, y + w / 2, e) + r * np.sin(th)
    ax.add_patch(mp.Polygon(np.column_stack([X, Y]), closed=True, fc=color, alpha=0.22 * al, lw=0, zorder=5))
    ax.plot(X, Y, color=color, lw=2.6, alpha=0.8 * al * (1 - 0.6 * e), zorder=5)


def mine_triangle(ax, t, B):
    """Beat 3: the hole from above, spinning down; beside it the triangle on its locked leg, with the squares on the legs."""
    s3, e3, s4 = B.s(3), B.e(3), B.s(4)
    c_area, c_shrink, c_mass, c_leg, c_lock, c_spin, c_mine, c_onto = (cue(B, 3, f) for f in (
        'the outer', 'can never', 'the mass as', 'One leg', 'locked', 'The other', 'Mine', "can't pass"))
    al = ease((t - s3) / 0.8) * (1 - ease((t - s4 + 0.1) / 0.5))
    mir = math.sqrt(SHARE0)                                                 # locked mass, M = 1 at the start
    b0 = math.sqrt(1 - SHARE0)                                              # the spin leg at the start
    # mining, in steps: each takes a piece of the spin leg
    q = min(1.0, max(0.0, (t - c_mine - 0.2) / (c_onto + 0.3 - c_mine)))
    n = 6
    st = (math.floor(q * n) + ease((q * n) % 1.0 / 0.7)) / n if q < 1 else 1.0
    b = b0 * (1 - st)
    M = math.sqrt(mir * mir + b * b)
    a = 2 * mir * b / M
    # the hole
    cx, cy, sc = keyed(t, [(s3, (6.4, 4.3, 0.80)), (s3 + 2.6, (8.0, 4.5, 1.65)), (c_mass - 1.0, (8.0, 4.5, 1.65)), (c_mass + 0.5, (3.65, 4.45, 1.33))])
    top(ax, cx, cy, sc, M, a, t, al)
    rp, rm = horizons(M, a)
    Rp, Rm = sc * math.sqrt(rp * rp + a * a), sc * math.sqrt(rm * rm + a * a)
    # its outer area lights up, and stays the same
    f = at(t, c_area) * al * (1 - at(t, c_leg - 0.1, 0.3))
    ax.add_patch(mp.Circle((cx, cy), Rp, fc=GOLD, alpha=(0.20 + 0.10 * math.sin(3.2 * (t - c_area))) * f, lw=0, zorder=2.9))
    txt(ax, cx, cy, 'outer area', f * at(t, c_area + 0.1), size=30 * sc / 1.65, color=GOLD, ha='center', zorder=9, slide=0)
    if 0 < q < 1:                                                           # what is carried off
        u = (q * n) % 1.0
        for j in range(3):
            p = 2.1 * j + 1.3 * math.floor(q * n)
            R = lerp(2.0, 3.9, u) * sc * 0.8
            glowdot(ax, cx + R * math.cos(p + 0.5 * u), cy + R * math.sin(p + 0.5 * u), GREEN, al * (1 - u), ms=11, r=2, zorder=8)
    # the triangle
    D = 4.35
    x0, y0 = 8.2, 3.75
    g = D * mir
    a0 = at(t, c_mass, 0.8) * al
    a1 = at(t, c_leg, 0.6) * al
    a2 = at(t, c_spin, 0.6) * al
    P = (x0 + g, y0)
    Q = (x0 + g, y0 + D * b)
    w = D * b
    if a1 > 0:
        disc_to_square(ax, cx, cy, sc * math.sqrt(rp * rp + a * a), x0, y0 - g, g, (t - c_leg) / 1.2, GOLD, a1)
        glow(ax, [x0, P[0]], [y0, y0], GOLD, a=a1, lw=5, r=2, zorder=4)
        txt(ax, x0 + g / 2, y0 - g / 2, 'locked', at(t, c_lock + 0.4) * al, size=30, color=GOLD, ha='center')
    if a2 > 0:
        disc_to_square(ax, cx, cy, Rm, P[0], y0, w, (t - c_spin) / 1.2, BLUE, a2)
        if w > 0.02:
            glow(ax, [P[0], Q[0]], [P[1], Q[1]], BLUE, a=a2, lw=5, r=2, zorder=4)
        k = at(t, c_spin + 0.8) * al * ease((w - 1.5) / 0.5)
        txt(ax, P[0] + w / 2, y0 + w / 2 + 0.25, 'spin', k, size=30, color=BLUE, ha='center')
        txt(ax, P[0] + w / 2, y0 + w / 2 - 0.45, 'inner area', k, size=22, color=BLUE, ha='center')
    if a0 > 0:
        # where the mass was, and the arc it swings along
        ang0, ang = math.atan2(b0, mir), math.atan2(b, mir)
        if q > 0:
            ax.plot(x0 + D * np.cos(np.linspace(0, ang0, 60)), y0 + D * np.sin(np.linspace(0, ang0, 60)), color=GREY, lw=1.6, ls=(0, (3, 4)),
                    alpha=0.8 * al, zorder=2)
            tip = np.array([x0 + D * M * math.cos(ang), y0 + D * M * math.sin(ang)])
            end = np.array([x0 + D * math.cos(ang), y0 + D * math.sin(ang)])
            glow(ax, [tip[0], end[0]], [tip[1], end[1]], GREEN, a=al * ease(q * 5), lw=6, r=2, zorder=4)
            txt(ax, x0 + D + 0.25, y0, 'mined', at(t, c_onto - 0.2, 0.5) * al, size=28, color=GREEN)
        g0 = ease(a0 / max(al, 1e-6))
        glow(ax, [x0, lerp(x0, Q[0], g0)], [y0, lerp(y0, Q[1], g0)], WHITE, a=a0, lw=6, r=2, zorder=5)
        mx, my = lerp(x0, Q[0], 0.46), lerp(y0, Q[1], 0.46)
        txt(ax, mx - 0.35, my + 0.42, 'mass', a0, size=30, color=WHITE, ha='right')


# ------------------------------------------------------------------------------------------------------------- the sheet

COLOURS = (GOLD, BLUE, PINK, TEAL, PURPLE, '#f0883e', GREEN)


def colour_ring(ax, x, y, r, u, a):
    """The colours on a ring, two, then three, and on; the twist that costs area moves each one to the next."""
    a = a * at(u, 0.0, 0.5)
    if a <= 0:
        return
    n = 2 + sum(ease((u - 0.75 - 0.6 * j) / 0.4) for j in range(5))
    m = int(math.ceil(n - 1e-6))
    th = 0.9 * u
    q = np.linspace(0, 2 * math.pi, 80)
    ax.plot(x + r * np.cos(q), y + r * np.sin(q), color=GREY, lw=1.8, alpha=0.7 * a, zorder=4)
    for k in range(m):                                                      # a new colour comes in from the first one's place, and the others make room
        w = th + math.pi / 2 + 2 * math.pi * min(k, n - 1e-9) / n
        glowdot(ax, x + r * math.cos(w), y + r * math.sin(w), COLOURS[k], a, ms=14, r=2, zorder=6)


def act_sheet(ax, t, B):
    s5, s6, s7 = B.s(5), B.s(6), B.s(7)
    c_cous, c_two, c_flux, c_wo, c_same, c_loop, c_held, c_share, c_pow, c_area = (cue(B, 5, f) for f in (
        'simplest', 'It too', 'with flux', 'without', 'the same', 'Its rect', 'held below', "the spin's share", 'and the power', "the loop's"))
    al = ease((t - s5 - 0.6) / 0.9) * (1 - ease((t - s7 + 0.1) / 0.6))
    if al <= 0:
        return
    n = sheet_side(t, B) if t > s6 else 4.0
    share = mined_of(n) if t > s6 else torus_shares()[4]
    sway = 0.10 * math.sin(0.55 * (t - s5))                                 # the eye drifts round the sheet
    R = rot3(0.62 + sway, 0.72)
    cell = 1.22 * 4 / lerp(4.0, n, 0.80)                                    # and draws back as it grows
    cx, cy = 4.4, 4.75
    pt = lambda x, z, y=0.0: (lambda q: (cx + cell * q[..., 0], cy + cell * q[..., 1]))(
        np.stack(np.broadcast_arrays(np.asarray(x, float), np.asarray(y, float), np.asarray(z, float)), -1) @ R.T)
    N = int(math.ceil(n - 1e-6))
    half = n / 2
    # the sheet
    q = pt(np.array([-half, half, half, -half]), np.array([-half, -half, half, half]))
    ax.add_patch(mp.Polygon(np.column_stack(q), closed=True, fc=PURPLE, alpha=0.13 * al * ease((t - s5 - 1.6) / 1.6), lw=0, zorder=1))
    for k in range(N + 1):
        v = min(half, -half + k)
        for a, b in ((np.full(2, v), np.array([-half, half])), (np.array([-half, half]), np.full(2, v))):
            x, y = pt(a, b)
            f = ease((t - s5 - 0.9 - 0.42 * k) / 0.9)                       # ruled one line after another
            ax.plot([x[0], lerp(x[0], x[1], f)], [y[0], lerp(y[0], y[1], f)], color=GREY, lw=1.8, alpha=0.8 * al * min(1, 5 * f), zorder=2)
    # flux through it: the level that costs
    fl = at(t, c_flux - 0.3, 0.4) * (1 - at(t, c_wo + 0.1, 0.3) + 0.35 * at(t, c_same + 0.6, 0.8)) * al * min(1.0, share / torus_shares()[4])
    if fl > 0.03:
        for i in range(N):
            for j in range(N):
                x, z = -half + i + 0.5, -half + j + 0.5
                if x > half or z > half:
                    continue
                u = (t * 0.8 + 0.37 * i + 0.21 * j) % 1.0
                x0, y0 = pt(x, z, lerp(-0.7, 0.2, u))
                x1, y1 = pt(x, z, lerp(0.0, 0.9, u))
                arrow(ax, float(x0), float(y0), float(x1), float(y1), a=fl * math.sin(math.pi * u), color=BLUE, lw=3, head=15, zorder=5)
    # the two levels are the triangle's two shares
    x0, y0, D = 9.2, 3.2, 5.6
    off = 1 - at(t, s6 + 0.2)
    txt(ax, x0 + 0.40 * D, y0 - 0.55, 'without flux', at(t, c_wo) * al * off, size=26, color=GOLD, ha='center')
    txt(ax, x0 + D + 0.1, y0 - 0.55, 'with flux', at(t, c_flux) * al * off, size=26, color=BLUE, ha='right')
    F = x0 + D * (1 - share)
    lit = at(t, c_share - 0.2, 0.4) * (1 - at(t, c_share + 1.6, 0.5)) * al
    glow(ax, [F, x0 + D], [y0, y0], BLUE, a=lit, lw=13, r=3, zorder=4.6)
    txt(ax, 0.8, 7.75, 'SU(2)', at(t, c_cous) * (1 - at(t, c_loop)) * al, size=28, color=PURPLE)
    # a loop on the sheet and the ceiling over it
    w, h = 1.0, 1.0
    for t0, a, b in ((c_share + 0.3, 2, 1), (c_pow, 2, 2), (c_area - 0.3, 4, 2)):
        e = at(t, t0, 0.7)
        w, h = lerp(w, a, e), lerp(h, b, e)
    la = at(t, c_loop + 0.2) * al
    if la > 0:
        gx = gz = -2.0 * n / 4 if n > 4 else -2.0
        wx, wz = w * n / 4, h * n / 4
        X, Y = pt(np.array([gx, gx + wx, gx + wx, gx, gx]), np.array([gz, gz, gz + wz, gz + wz, gz]), 0.02)
        ax.add_patch(mp.Polygon(np.column_stack([X, Y]), closed=True, fc=TEAL, alpha=0.30 * la, lw=0, zorder=3))
        glow(ax, X, Y, TEAL, a=la, lw=5, r=2, zorder=4)
        v = (t * 0.35) % 1.0                                                # round the loop
        dx, dy = partial(X, Y, max(1e-3, v))
        glowdot(ax, dx[-1], dy[-1], TEAL, la, ms=9, r=2, zorder=6)
        # the ceiling: share^(area of the loop over the area of the sheet)
        cap = share ** (w * h / 16.0)
        u, yb = 5.2, 7.75
        lb = at(t, c_held - 0.2) * al
        ax.plot([x0, x0 + u], [yb, yb], color=DIM, lw=12, alpha=lb, solid_capstyle='round', zorder=3)
        ax.plot([x0, x0 + u * cap], [yb, yb], color=TEAL, lw=12, alpha=lb, solid_capstyle='round', zorder=4)
        txt(ax, x0, yb + 0.55, 'the loop stays below', lb, size=26, color=TEAL)
        txt(ax, x0 + u, yb - 0.45, 'up to a fixed factor', lb, size=20, color=GREY, ha='right')
    txt(ax, 4.4, 1.05, 'shares computed on the two-dimensional lattice', at(t, c_same) * al, size=20, color=GREY, ha='center')
    if t > s6:
        c_col = cue(B, 6, 'any number')
        txt(ax, 9.7, 2.32, 'strong coupling: proved', at(t, cue(B, 6, "that's proved") - 0.4) * al, size=28, color=GREEN)
        txt(ax, 9.7, 1.77, 'for any number of colours', at(t, c_col - 0.1) * al, size=24, color=GREEN)
        txt(ax, 9.7, 1.05, 'held tight: open', at(t, cue(B, 6, "Where they're held") + 0.1) * al, size=28, color=RED)
        colour_ring(ax, 8.75, 2.02, 0.50, t - c_col + 0.3, al)
        txt(ax, 0.7, 8.25, 'loosely held:', at(t, cue(B, 6, 'loosely held') - 0.1) * al, size=26, color=WHITE)
        txt(ax, 3.22, 8.25, 'strong coupling', at(t, cue(B, 6, 'strong coupling') - 0.1) * al, size=26, color=GREEN)


# --------------------------------------------------------------------------------------------- the hole that spins in more planes

PAGE = (TEAL, PURPLE, PINK)                     # the planes of spin and their pages
HOLE = (3.85, 4.55, 0.76)                       # where the hole stands, and its scale
BELT = (2.98, 3.80)                             # a plane of spin is drawn as a belt round the horizon, between these radii
RATE = (1.25, -2.1, 0.8)                        # each plane turns at a speed of its own


def plane_axes(k):
    """Two directions spanning the k-th plane of spin in the shadow: the first lies flat, as Kerr's; the others stand, turned like their pages."""
    if k == 0:
        return np.array([1.0, 0, 0]), np.array([0, 0, -1.0])
    a = math.radians(AZ[k])
    return np.array([math.cos(a), 0, math.sin(a)]), np.array([0, 1.0, 0])


def spinning(t, B):
    """How far each plane of spin has come in, and the angle it has turned: a new plane comes in still, then starts to turn."""
    t0 = (B.s(7) - 0.4, cue(B, 8, 'second plane') - 0.5, cue(B, 8, 'a third') - 0.3)
    wait = (0.0, 0.9, 0.6)
    return [ease((t - x) / 0.7) for x in t0], [w * max(0.0, t - x - d) for w, x, d in zip(RATE, t0, wait)]


def belt(ax, H, k, phase, al, lit=0.0):
    """Dust carried round the hole in one plane: the half behind the horizon is hidden by it, the half in front is not."""
    if al <= 0:
        return
    e1, e2 = plane_axes(k)
    col = PAGE[k]
    P = lambda r, th: H.project(np.multiply.outer(r * np.cos(th), e1) + np.multiply.outer(r * np.sin(th), e2))
    z1, z2 = (H.R @ e1)[2], (H.R @ e2)[2]
    mid = math.atan2(z2, z1)                                                # the angle nearest the eye
    for m, z, f in ((mid, 5.0, 1.0), (mid + math.pi, 2.0, 0.55)):
        th = np.linspace(m - math.pi / 2, m + math.pi / 2, 60)
        q = np.concatenate([P(BELT[1], th), P(BELT[0], th[::-1])])
        ax.add_patch(mp.Polygon(q[:, :2], closed=True, fc=col, alpha=(0.20 + 0.14 * lit) * al * f, lw=0, zorder=z))
        for r in BELT:
            q = P(r, th)
            ax.plot(q[:, 0], q[:, 1], color=col, lw=2.4, alpha=0.95 * al * f, zorder=z + 0.1)
    r = sum(BELT) / 2
    for j in range(8):
        th = phase + 2 * math.pi * j / 8
        tail = np.linspace(-0.42 * np.sign(RATE[k]) * min(1.0, abs(phase)), 0, 10) + th
        q = P(r, tail)
        fr = q[-1, 2] > 0
        f = al * (1.0 if fr else 0.5)
        c = np.concatenate([np.tile(rgb(WHITE), (9, 1)), (np.linspace(0, 0.9, 9) * f)[:, None]], 1)
        ax.add_collection(LineCollection(np.stack([q[:-1, :2], q[1:, :2]], 1), colors=c, linewidths=3.4, zorder=5.3 if fr else 2.3))
        ax.plot(q[-1, 0], q[-1, 1], 'o', ms=6.5, color=WHITE, alpha=f, mec='none', zorder=5.4 if fr else 2.4)


def gold_ball(ax, cx, cy, sc, turn, cut, al):
    """The outer horizon alone, closed up to a wedge of half-width `cut`, with five meridians that turn with it (as in p3_ladder)."""
    T, Ph = np.meshgrid(np.linspace(0, math.pi, 34), np.linspace(math.pi / 2 + cut, 2.5 * math.pi - cut, 90), indexing='ij')
    S = Scene3(rot3(0.0, 0.42), cx, cy, sc)
    S.surface(*skin(2.5, T, SA, Ph), GOLD, colors=striped(GOLD, Ph, turn, dark=lerp(1.0, 0.72, cut / 0.95)), spec=0.35, ambient=0.40)
    S.draw(ax, a=al, zorder=4)
    m = np.linspace(0.22, math.pi - 0.22, 40)
    for q0 in np.linspace(0, 2 * math.pi, 6)[:-1]:
        q = S.project(1.01 * np.stack(skin(2.5, m, SA, np.full_like(m, q0 - turn)), 1))
        f = q[:, 2] > 0
        if f.sum() > 1:
            ax.plot(np.where(f, q[:, 0], np.nan), np.where(f, q[:, 1], np.nan), color='#7a4d14', lw=3.0, alpha=0.8 * al * (1 - cut / 0.95), zorder=4.2)


def act_hole(ax, t, B):
    """The spinning hole itself: turning in one plane, then in a second that the first never touches, then in a third."""
    s7, s8, s9 = B.s(7), B.s(8), B.s(9)
    al = ease((t - s7 + 0.1) / 0.8) * (1 - ease((t - s9 + 0.4) / 0.7))
    if al <= 0:
        return
    cx, cy, sc = HOLE
    show, phase = spinning(t, B)
    lone = 1 - ease((t - s8) / 0.9)                                         # the glass shell is Kerr's own
    H = Scene3(rot3(0.0, 0.42), cx, cy, sc)
    if lone > 0:                                                            # first the hole as Kerr's section left it, cut open toward the eye
        draw_hole(ax, 1.5, SA, cx, cy, sc, t, al=al * min(1.0, 3 * lone), pitch=0.42, dust=0.0, shell=0.8 * lone, ring=0.0,
                  rate=RATE[0] * (2.5 ** 2 + SA ** 2) / SA)
    if lone < 1:                                                            # then the cut closes: the gold ball the ladder will meet again
        gold_ball(ax, cx, cy, sc, phase[0], 0.95 * lone, al * min(1.0, 3 * (1 - lone)))
    c1 = cue(B, 7, 'one plane.')
    for k in range(3):
        belt(ax, H, k, phase[k], show[k] * al, lit=math.exp(-((t - c1 - 0.3) / 0.7) ** 2) if k == 0 else 1 - ease((t - lift_times(B)[k][0]) / 0.6))
    n = 4 + 2 * (t > cue(B, 8, 'two dimensions')) + 2 * (t > cue(B, 8, 'two more'))
    pop = sum(math.exp(-((t - x - 0.15) / 0.22) ** 2) for x in (cue(B, 8, 'two dimensions'), cue(B, 8, 'two more')))
    txt(ax, cx, 0.98, f'{n} dimensions', al * at(t, s7 + 0.4), size=30 + 6 * pop, color=YELLOW, ha='center')
    k = at(t, s8 + 0.5) * al
    txt(ax, cx, 8.32, "Myers and Perry's hole, 1986", k, size=26, color=GOLD, ha='center')
    txt(ax, cx, 7.85, 'schematic: the planes really meet in one point', k * at(t, cue(B, 8, 'second plane')), size=20, color=GREY, ha='center')


# -------------------------------------------------------------------------------------------------------------- the book

DIAL, HALF, WIDE = 1.12, 1.45, 3.2              # a page: its dial, half its height, its width
AZ, TILT = (6, 141, 241), 0.50


def eye(t, B):
    """Where the book stands: beside the hole its pages come from, then beside its meters."""
    s8, s9 = B.s(8), B.s(9)
    c = cue(B, 8, 'Each plane')
    return keyed(t, [(c - 0.6, (9.4, 4.5, 1.30)), (c + 1.0, (11.3, 4.4, 1.14)), (s9 - 0.3, (11.3, 4.4, 1.14)), (s9 + 1.1, (4.7, 4.3, 1.05))])


def dial_home():
    """The middle of the first page's dial as it first appears, and its radius on the screen."""
    c = math.cos(math.radians(AZ[0]))
    S = Scene3(rot3(0.0, TILT), 9.4, 4.5, 1.30)
    q = S.project(np.array([WIDE / 2 * c, 0.0, WIDE / 2 * math.sin(math.radians(AZ[0]))]))
    return float(q[0]), float(q[1]), 1.45 * DIAL


def lift_times(B):
    """For each plane: when it lifts off the hole, and when it has become its page."""
    ld, c, g = land(B), cue(B, 8, 'Each plane'), cue(B, 8, 'glued on')
    return (ld - 1.7, ld), (c - 0.1, cue(B, 8, 'one more square') + 0.5), (c + 0.9, g + 0.5)


def turns(t, B):
    """The squared shadows of the pages, and how far each has come from the hole to its place."""
    s9, s10 = B.s(9), B.s(10)
    c = [SHARE0 + 0.12, 0.74, 0.58]
    wob = ease((t - s9 - 2.0) / 0.8) * (1 - ease((t - s10 - 0.1) / 0.6))
    for k in range(3):
        c[k] += 0.17 * wob * math.sin(1.5 * (t - s9) + 2.1 * k)
    cold = ease((t - s10 - 0.2) / 1.6)
    c = [lerp(v, 1 / 6, cold) for v in c]
    return c, [ease((t - a) / (b - a)) for a, b in lift_times(B)], cold


def act_book(ax, t, B):
    s7, s8, s9, s10 = B.s(7), B.s(8), B.s(9), B.s(10)
    act_hole(ax, t, B)
    c, up, cold = turns(t, B)
    c_but = cue(B, 10, 'But why')
    al = 1 - ease((t - c_but - 0.5) / 0.9)
    lift = lift_times(B)
    if al > 0 and t > lift[0][0]:
        ex, ey, es = eye(t, B)
        S, H0 = Scene3(rot3(0.0, TILT), ex, ey, es), Scene3(rot3(0.0, 0.42), *HOLE)
        spin = 0.10 * math.sin(0.5 * max(0.0, t - s7 - 5.0))
        H, Wd, r = HALF, WIDE, DIAL
        az = [math.radians(d) + spin for d in AZ]
        for k in sorted(range(3), key=lambda k: math.sin(az[k])):
            g = up[k]
            if g <= 0:
                continue
            z = 5.6 + 0.8 * math.sin(az[k]) if g < 1 else 3 + math.sin(az[k])
            # the page's own frame: the middle of its dial, and its two directions, carried from the plane of spin to the book
            d = np.array([math.cos(az[k]), 0, math.sin(az[k])])
            q = S.project(np.stack([Wd / 2 * d, (Wd / 2 + 1) * d, Wd / 2 * d + [0, 1, 0]]))[:, :2]
            e1, e2 = plane_axes(k)
            h = H0.project(np.stack([0 * e1, e1, e2]))[:, :2]
            f0 = BELT[1] / DIAL
            o = lerp(h[0], q[0], g)
            U, V = lerp(f0 * (h[1] - h[0]), q[1] - q[0], g), lerp(f0 * (h[2] - h[0]), q[2] - q[0], g)
            P = lambda u, v: o + np.multiply.outer(np.asarray(u, float), U) + np.multiply.outer(np.asarray(v, float), V)
            sq = ease((g - 0.55) / 0.45)                                    # the square closes round it as it comes in
            th = np.linspace(0, 2 * math.pi, 90)
            disc = P(r * np.cos(th), r * np.sin(th))
            ax.add_patch(mp.Polygon(disc, closed=True, fc=PAGE[k], alpha=0.30 * al * (1 - sq) * min(1, 6 * g), lw=0, zorder=z))
            ax.plot(disc[:, 0], disc[:, 1], color=mix(PAGE[k], WHITE, sq), lw=lerp(3.0, 1.4, sq), alpha=lerp(1.0, 0.55, sq) * al, zorder=z + 0.2)
            a = al * sq
            if a <= 0:
                continue
            w = Wd / 2 * lerp(0.75, 1.0, sq)
            hh = H * lerp(0.80, 1.0, sq)
            box = np.array([[-w, -hh], [w, -hh], [w, hh], [-w, hh], [-w, -hh]])
            q = P(box[:, 0], box[:, 1])
            ax.add_patch(mp.Polygon(q, closed=True, fc=PAGE[k], ec=PAGE[k], alpha=0.22 * a, lw=0, zorder=z))
            ax.plot(q[:, 0], q[:, 1], color=PAGE[k], lw=3, alpha=a, zorder=z + 0.1, solid_joinstyle='round')
            # the turn on the page, and its shadow
            psi = math.acos(math.sqrt(c[k]))
            tour = t - (lift[k][1] + 0.5)
            if tour > 0 and t < s9 + 0.2:                                   # carried once round the square, the arrow comes back turned
                m = min(1.0, (tour % 3.0) / 2.1)
                psi *= m
                ex_, ey_ = partial(box[:, 0], box[:, 1], max(1e-3, m))
                q = P(ex_, ey_)
                f = a * min(1.0, (3.0 - tour % 3.0) / 0.4, max(0.0, (s9 + 0.2 - t) / 0.3))
                glow(ax, q[:, 0], q[:, 1], WHITE, a=0.8 * f, lw=4, r=2, zorder=z + 0.5)
                glowdot(ax, q[-1, 0], q[-1, 1], WHITE, f, ms=12, r=2, zorder=z + 0.6)
            th = np.linspace(0, psi, 30)
            q = P(np.append(r * np.cos(th), 0), np.append(r * np.sin(th), 0.0))
            ax.add_patch(mp.Polygon(q, closed=True, fc=YELLOW, alpha=0.35 * a, lw=0, zorder=z + 0.2))
            q = P(np.array([0, r * math.cos(psi)]), np.array([0.0, r * math.sin(psi)]))
            ax.plot(q[:, 0], q[:, 1], color=WHITE, lw=4, alpha=a, zorder=z + 0.4, solid_capstyle='round')
            q = P(np.array([r * math.cos(psi)] * 2), np.array([r * math.sin(psi), 0.0]))
            ax.plot(q[:, 0], q[:, 1], color=GREY, lw=1.6, ls=(0, (2, 2)), alpha=a, zorder=z + 0.3)
            q = P(np.array([0, r * math.cos(psi)]), np.zeros(2))
            lit = math.exp(-((t - cue(B, 9, 'shadows') - 0.2) / 0.5) ** 2)
            glow(ax, q[:, 0], q[:, 1], GOLD, a=a, lw=8 + 5 * lit, r=1 + 2 * (lit > 0.05), zorder=z + 0.35)
            # the shadow goes over to the meter
            go = (t - cue(B, 9, 'of the turns') - 0.35 * k) / 1.0
            if 0 < go < 1:
                x, y, w_, h_ = slot(k, c, up)
                e = ease(go)
                v = np.array([0.0, 0.07])
                bar = np.array([q[0] - v, q[1] - v, q[1] + v, q[0] + v]) if q[1][0] > q[0][0] else np.array([q[1] - v, q[0] - v, q[0] + v, q[1] + v])
                box_ = np.array([[x, y], [x + w_, y], [x + w_, y + h_], [x, y + h_]])
                ax.add_patch(mp.Polygon(lerp(bar, box_, e), closed=True, color=GOLD, alpha=0.9 * al, lw=0, zorder=8))
        q = S.project(np.array([[0, -H - 0.15, 0], [0, H + 0.15, 0]]))
        glow(ax, q[:, 0], q[:, 1], WHITE, a=al * ease((up[1] - 0.85) / 0.15), lw=6, r=2, zorder=3.05)
        k7 = at(t, land(B) + 0.5) * (1 - at(t, s8 + 0.2)) * al
        txt(ax, 11.45, 1.75, 'once round the square', k7, size=26, color=WHITE, ha='center')
        txt(ax, ex, 8.0, '8 dimensions', al * at(t, s9 + 1.2), size=30, color=YELLOW, ha='center')
        act_meter(ax, t, B, c, up, al)
    # the next question: a bundle of light as it begins to close
    b = ease((t - c_but - 0.7) / 0.8)
    if b > 0:
        first_bundle(ax, b, t - (B.e(10) + TAIL) - 0.6)


BX, BY, BU, BW = 9.9, 1.75, 2.45, 1.5           # the meter: its corner, its height for one, its width


def slot(k, c, up):
    """The k-th block of the meter: corner, width, height."""
    return BX, BY + sum(BU * c[j] * up[j] for j in range(k)), BW, BU * c[k] * up[k]


def act_meter(ax, t, B, c, up, al):
    """Heat: the squares of the shadows, stacked against one half. Then what can be mined at the edge."""
    s10 = B.s(10)
    c_turns, c_above = cue(B, 9, 'of the turns'), cue(B, 9, 'above one half')
    hm = at(t, c_turns, 0.5) * al
    if hm <= 0:
        return
    got = [at(t, c_turns + 0.85 + 0.35 * k, 0.2) for k in range(3)]
    tot = 0.0
    for k in range(3):
        x, y, w, h = slot(k, c, up)
        ax.add_patch(mp.Rectangle((x, y + 0.03), w, max(0, h - 0.06), fc=GOLD, alpha=0.9 * al * got[k], lw=0, zorder=4))
        ax.add_patch(mp.Rectangle((x - 0.24, y + 0.03), 0.17, max(0, h - 0.06), fc=PAGE[k], alpha=al * got[k], lw=0, zorder=4))
        tot += c[k] * up[k] * got[k]
    yh, y = BY + BU * 0.5, BY + BU * tot
    ax.plot([BX - 0.45, BX + BW + 0.45], [yh, yh], color=YELLOW, lw=4, alpha=hm, zorder=6)
    txt(ax, BX - 0.6, yh, '½', hm, size=36, color=YELLOW, ha='right')
    if tot > 0.505:
        xx = BX + BW + 0.32
        ha = at(t, c_above) * al
        ax.plot([xx, xx], [yh + 0.08, y], color=RED, lw=7, alpha=ha, zorder=5, solid_capstyle='butt')
        txt(ax, xx + 0.25, (yh + y) / 2, 'heat', ha * ease((tot - 0.52) / 0.15), size=30, color=RED)
    txt(ax, BX + BW / 2, BY - 0.45, 'shadows, squared', hm, size=22, color=GREY, ha='center')
    txt(ax, BX + BW / 2, yh + 0.5, 'cold', al * at(t, s10 + 1.4), size=30, color=BLUE, ha='center')
    c_more, c_mine = cue(B, 10, 'the more ways'), cue(B, 10, 'the more of it')
    for j, k in enumerate((1, 2, 3)):
        f = at(t, c_more - 0.2 + 0.45 * j, 0.7) * al
        x, y0, u = 12.9 + 1.0 * j, 2.2, 4.4
        lock = 1 / math.sqrt(2 * k)
        g = at(t, c_mine + 0.25 * j - 0.3, 0.9)
        ax.add_patch(mp.Rectangle((x - 0.34, y0), 0.68, u * lerp(1.0, lock, g), color=GOLD, alpha=0.9 * f, zorder=4))
        ax.add_patch(mp.Rectangle((x - 0.34, y0 + u * lerp(1.0, lock, g)), 0.68, u * (1 - lock) * g, color=GREEN, alpha=0.9 * f, zorder=4))
        txt(ax, x, y0 + u + 0.35, f'{100 * (1 - lock):.0f}%', f * g, size=24, color=GREEN, ha='center')
        txt(ax, x, y0 - 0.4, str(2 * k + 2), f, size=26, color=YELLOW, ha='center')
    txt(ax, 13.9, 1.2, 'dimensions', at(t, c_more) * al, size=22, color=YELLOW, ha='center')
    txt(ax, 13.9, 7.85, 'can be mined,\nequal spins', at(t, c_mine) * al, size=24, color=GREEN, ha='center', linespacing=1.1)
