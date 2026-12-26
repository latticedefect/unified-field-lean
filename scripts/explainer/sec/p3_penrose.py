"""Mining the hole.

The idea: one right triangle. Its long side is a spinning hole's mass, one leg is locked behind the outer horizon's area, the other is
spin; mining swings the mass down onto the locked leg. Dropped onto the mass, the corner cuts it in the ratio of the two horizons, and at
the edge the cut is at one half. The same triangle is then a sheet of the gauge lattice (its two levels are the two horizons, and the
share that could be mined bounds every loop), and its angle is one plaquette, a page of a book whose other pages are a hole's further
planes of spin: two more dimensions each.

Claims:
- in the ergosphere both senses of light round the hole go the hole's way; at its edge one stands still: the rates are the two null
  directions of the metric on a circle, (-g_tf +- sqrt(g_tf^2 - g_tt g_ff))/g_ff -> classical; d_t spacelike exactly there:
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
- the shares drawn for the growing sheet are those of SU(2) on the two-dimensional torus, sum over odd k of W_k^A over the sum over all k,
  W_k = I_(k+1)(b)/I_1(b), b = 20, where the fall is a theorem -> TorusSheet.lean torus_stiffness_le_tension; labelled on screen
- the angle at the corner: cos = M_irr/M = r/sqrt(r^2 + a^2), the half trace of the SU(2) plaquette (r + i a)/sqrt(r^2 + a^2)
  -> MyersPerryProcess.lean mpIrr_ratio, mpIrr_share_kerr; Dec25/WeakCoupling/GluedHole.lean plane, c0_plane (a reading of each plane at the horizon)
- each plane of a Myers-Perry hole is one plaquette; one more adds two dimensions; kappa r + 1/2 = sum of cos^2; area = product of 1/cos^2
  -> GluedHole.lean:78 temperature_is_plaquettes, :101 area_is_plaquettes, :109 glue_plane, every_glue_is_a_hole. A reading of the horizon,
  not a claim that a lattice state is a hole
- cold exactly when the squares add to one half; with all spins equal (the bars; unequal spins are not covered by mpIrr_extremal): 1/sqrt(2), 1/2, 1/sqrt(6) of the mass is locked in 4, 6, 8 dimensions
  -> MyersPerryProcess.lean planes_share, mpIrr_extremal, cell_numbers
Changed from the last cut: new section. The old scene's hinged planes had no meters; here heat and area are computed from the turns.
"""
from kit import *

TITLE = 'Mining a black hole'
BEATS = [
    ("A spinning hole is a flywheel. Run light both ways round a ring of mirrors. Far out, the two flashes part. Close in, space is dragged "
     "so hard that both go the same way.", 1.0),
    ("In there, energy can be negative. Seen from far off, energy counts how a thing moves through far-off time. Inside the shell, that time "
     "has tipped out of every possible future, and whatever fights the drag hard enough counts for less than nothing.", 0.6),
    ("So let something fall in and split. One piece drops through the horizon owing energy. The other climbs out with more than you sent in, "
     "and the hole pays, in mass and in spin.", 1.6),
    ("How much can you take? Short of quantum effects, the outer horizon's area can never shrink. So draw the mass as the long side of a "
     "right triangle. One leg is locked behind that area. The other is spin. Mine the spin, and the mass swings down onto the leg it can't pass.", 1.2),
    ("Drop a line from the right angle, and it cuts the mass in two, in the ratio of the two horizons, the two roots. More spin lifts the "
     "corner round its circle. At the top, the cold edge, the cut falls at exactly one half.", 0.8),
    ("Now take a sheet of the lattice, for the strong force's simplest cousin. It too has two levels, with flux and without, and they make the "
     "same triangle. Its rectangular loops are held below a power of the spin's share, and the power grows with the loop's area.", 0.4),
    ("So quarks there stay confined if that share dies away exponentially with the sheet's area. Where the coupling is strong, that's proved. "
     "Where it's weak, it's open.", 0.6),
    "Look at the angle in the corner. Read a turn by that angle as one plaquette, one square of the lattice. In higher dimensions a hole spins "
    "in several planes, and each plane reads as one more square, glued on along a shared edge.",
    ("Every square adds two dimensions. The squared shadows of the turns add up, and what stands above one half is the heat.", 1.2),
    "Cold is one half again, now split among the planes. So the more ways a hole can spin, the more of it you can mine. But why does a horizon "
    "hold light at all? Follow a bundle of light as it begins to close.",
]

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
    if B.s(2) - 0.1 < t < B.s(3) + 0.6:
        act_split(ax, t, B)
    if B.s(3) - 0.1 < t < B.s(7) + 4.3:
        act_triangle(ax, t, B)
    if B.s(5) - 0.1 < t < B.s(7) + 0.6:
        act_sheet(ax, t, B)
    if t > B.s(7) + 0.2:
        act_book(ax, t, B)


RINGS = ((3.6, 'far'), (2.0, 'edge'), (1.42, 'near'))


def act_drag(ax, t, B):
    s1, s2 = B.s(1), B.s(2)
    al = B.a(0, 0.8) * (1 - ease((t - s2) / 0.8))
    cx, sc = keyed(t, [(s1 - 0.2, (8.0, 0.98)), (s1 + 1.4, (4.55, 0.98))])
    cy = 4.45
    top(ax, cx, cy, sc, M0, A0, t, al)
    # light led both ways round three rings, let go together
    life = 5.2
    u = ((t - B.s(0) - 1.0) % life)
    f = min(1.0, max(0.0, u / 0.3), max(0.0, (life - u) / 0.5)) * al * (1 if t > B.s(0) + 1.0 else 0)
    dim = 1 - 0.75 * ease((t - s1) / 1.0)
    L0 = B.e(0) - B.s(0)
    for r, nm in RINGS:
        R = sc * math.sqrt(r * r + A0 * A0)
        show = {'far': B.q(0, 0.6, 0.8), 'edge': B.q(0, 0.62 * L0, 0.8), 'near': B.q(0, 0.62 * L0, 0.8)}[nm]
        lo, hi, _ = null_rates(M0, A0, r)
        if nm == 'far':
            circle(ax, cx, cy, R, GREY, 1.6, 0.7 * al * show, 3, ls=(0, (2, 5)))
        p0 = math.pi / 2
        k = 2.1
        bead(ax, cx, cy, R, p0, p0 + hi * k * u, GREEN, f * show * dim)
        bead(ax, cx, cy, R, p0, p0 + lo * k * u, WHITE, f * show * dim)
    k = B.win(0, 0)
    txt(ax, cx + 3.15, cy + 3.1, 'they part', B.q(0, 0.45 * L0, 0.8) * k, size=26, color=WHITE)
    a2 = B.q(0, 0.80 * L0, 0.8) * k
    txt(ax, cx - 2.75, cy - 3.45, 'dragged the same way', a2, size=26, color=PURPLE, ha='right')
    arrow(ax, cx - 2.7, cy - 3.2, cx - 1.45, cy - 1.75, a=a2, color=PURPLE, lw=2.4, head=16)
    if B.on(1):
        act_wedge(ax, t, B, cx, cy, sc, al)


def act_wedge(ax, t, B, cx, cy, sc, al):
    """The possible futures at one place, as light allows them; the place moves in through the shell."""
    s1 = B.s(1)
    L = B.e(1) - s1
    a1 = ease((t - s1 - 1.0) / 0.8) * al
    r = keyed(t, [(s1 + 0.28 * L, 3.6), (s1 + 0.58 * L, 2.0), (s1 + 0.76 * L, 1.36)])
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
    a3 = ease((t - s1 - 0.80 * L) / 0.7) * a1
    txt(ax, X0 + 1.9, Y0 + 1.1, 'energy\nbelow zero', a3, size=28, color=RED)


# ----------------------------------------------------------------------------------------------------------- the split

def act_split(ax, t, B):
    s2, e2 = B.s(2), B.e(2)
    L = e2 - s2
    al = ease((t - s2) / 0.8) * (1 - ease((t - e2 + 0.1) / 0.6))
    O = orbits()
    ts = s2 + 0.42 * L                                                      # the moment of the split
    cx, cy, sc = keyed(t, [(s2 + 0.2, (4.55, 4.45, 0.98)), (s2 + 0.18 * L, (6.6, 4.4, 1.0)), (ts - 0.3, (6.6, 4.4, 1.9)), (ts + 0.9, (6.6, 4.4, 1.9)),
                               (s2 + 0.80 * L, (6.4, 4.3, 0.80))])
    top(ax, cx, cy, sc, M0, A0, t, al, inner=False)
    X = lambda x: cx + sc * x
    Y = lambda y: cy + sc * y
    e1, l1, en, ln = split_constants()
    # the body: its own clock runs evenly for the eye
    x, y, ta, r = O['in']
    p = min(1.0, max(0.0, (t - s2 - 0.3) / (ts - s2 - 0.3)))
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
        q = min(1.0, (t - ts) / (0.40 * L))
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
    la = ease((t - s2 - 0.8) / 0.8) * al
    bx, y0, u = 13.0, 2.7, 4.1
    ax.plot([bx - 0.8, bx + 2.3], [y0, y0], color=GREY, lw=2, alpha=la, zorder=6)
    ax.plot([bx - 0.8, bx + 2.3], [y0 + u] * 2, color=WHITE, lw=1.6, ls=(0, (4, 4)), alpha=0.8 * la, zorder=6)
    ax.add_patch(mp.Rectangle((bx - 0.55, y0), 0.8, u, color=WHITE, alpha=0.9 * la * ghost, zorder=6))
    txt(ax, bx - 0.15, y0 + u + 0.4, 'sent in', la, size=22, color=WHITE, ha='center')
    g = ease((t - ts) / 1.4)
    if g > 0:
        ax.add_patch(mp.Rectangle((bx + 0.95, y0), 0.8, u * e1 * g, color=GREEN, alpha=0.95 * la, zorder=6))
        ax.add_patch(mp.Rectangle((bx + 0.95, y0 + u * en * g), 0.8, -u * en * g, color=RED, alpha=0.95 * la, zorder=6))
        k = ease((t - ts - 1.2) / 0.6) * la
        txt(ax, bx + 1.35, y0 + u * e1 + 0.4, 'out', k, size=24, color=GREEN, ha='center')
        txt(ax, bx + 1.35, y0 + u * en - 0.42, 'owed', k, size=24, color=RED, ha='center')
        k = ease((t - s2 - 0.76 * L) / 0.6) * la
        txt(ax, bx + 0.75, 1.15, 'the hole pays', k, size=26, color=GOLD, ha='center')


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
    """The side of the sheet as beat 6 grows it."""
    s6 = B.s(6)
    return 4 + 2 * (ease((t - s6 - 0.6) / 1.2) + ease((t - s6 - 2.6) / 1.2))


def mined_of(n):
    T = torus_shares()
    k = int(n)
    if n == k:
        return T[k]
    return math.exp(lerp(math.log(T[k]), math.log(T[k + 1]), n - k))


def tri_state(t, B):
    """(locked share of M^2) in beats 4 to 7."""
    s4, s5, s6 = B.s(4), B.s(5), B.s(6)
    L4 = B.e(4) - s4
    if t < s5 + 0.6:
        return keyed(t, [(s4 + 0.34 * L4, SHARE0 + 0.12), (s4 + 0.52 * L4, 0.93), (s4 + 0.56 * L4, 0.93), (s4 + 0.80 * L4, 0.5), (s5 + 0.6, 0.5)])
    m = mined_of(sheet_side(t, B)) if t > s6 else torus_shares()[4]
    s7 = B.s(7)
    v = lerp(0.5, 1 - m, ease((t - s5 - 0.30 * (B.e(5) - s5)) / 1.2))
    return lerp(v, SHARE0 + 0.12, ease((t - s7) / 0.8))


def act_triangle(ax, t, B):
    s3, s4, s5, s6, s7 = B.s(3), B.s(4), B.s(5), B.s(6), B.s(7)
    if t < s4 + 0.4:
        mine_triangle(ax, t, B)
    if t < s4 - 0.0:
        return
    L4 = B.e(4) - s4
    # from standing on the locked leg to lying on the mass: turn, then flip over
    x0, y0, D = keyed(t, [(s4, (8.2, 3.75, 4.35)), (s4 + 1.4, (4.4, 5.3, 7.0)), (s4 + 2.6, (3.0, 2.15, 10.0)), (s5, (3.0, 2.15, 10.0)), (s5 + 1.4, (9.2, 3.2, 5.6)),
                          (s7, (9.2, 3.2, 5.6)), (s7 + 1.2, (3.4, 2.4, 9.2)), (s7 + 2.1, (3.4, 2.4, 9.2)),
                          (s7 + 3.7, dial_home())])
    sh = tri_state(t, B)
    psi = math.acos(math.sqrt(sh))
    rot = keyed(t, [(s4, 1.0), (s4 + 1.5, 0.0), (s7 + 2.1, 0.0), (s7 + 3.6, 1.0)]) * psi
    flip = -math.cos(math.pi * ease((t - s4 - 1.3) / 1.2)) * math.cos(math.pi * ease((t - s7 - 2.2) / 1.2))  # -1: corner below the mass; +1: above
    al = ease((t - s4) / 0.4) * (1 - ease((t - s7 - 3.7) / 0.5))
    O = np.array([x0, y0])
    e = np.array([math.cos(rot), math.sin(rot)])
    n = np.array([-e[1], e[0]])
    Q = O + D * e
    F = O + D * sh * e
    h = D * math.sqrt(sh * (1 - sh))
    C = F + flip * h * n
    up = ease((t - s4 - 2.2) / 0.8)
    # its half circle
    ring = 1 - ease((t - s7 - 1.9) / 0.6)
    if up * ring > 0:
        th = np.linspace(0, math.pi, 160)
        px, py = partial(x0 + D / 2 - D / 2 * np.cos(th), y0 + D / 2 * np.sin(th), up)
        ax.plot(px, py, color=YELLOW, lw=2.4, alpha=0.75 * al * ring, zorder=2)
    ax.add_patch(mp.Polygon([O, C, Q], closed=True, fc=WHITE, alpha=0.05 * al, lw=0, zorder=1))
    glow(ax, [O[0], C[0]], [O[1], C[1]], GOLD, a=al, lw=5, r=2, zorder=4)
    glow(ax, [C[0], Q[0]], [C[1], Q[1]], BLUE, a=al, lw=5, r=2, zorder=4)
    # the mass, cut by the line dropped from the corner
    cut = ease((t - s4 - 2.6) / 0.9) * ring
    ax.plot([O[0], Q[0]], [O[1], Q[1]], color=WHITE, lw=6, alpha=al, solid_capstyle='round', zorder=4.2)
    if cut > 0:
        ax.plot([C[0], C[0] + (F[0] - C[0]) * cut], [C[1], C[1] + (F[1] - C[1]) * cut], color=WHITE, lw=3, ls=(0, (3, 2)), alpha=0.9 * al, zorder=4.1)
        c2 = ease((t - s4 - 3.3) / 0.6)
        ax.plot([O[0], lerp(O[0], F[0], c2)], [O[1], O[1]], color=GOLD, lw=9, alpha=al * ring * min(1, c2 * 4), solid_capstyle='butt', zorder=4.5)
        ax.plot([lerp(Q[0], F[0], c2), Q[0]], [O[1], O[1]], color=BLUE, lw=9, alpha=al * ring * min(1, c2 * 4), solid_capstyle='butt', zorder=4.5)
        a4 = c2 * al * ring * (1 - ease((t - s5 + 0.2) / 0.6))
        txt(ax, (O[0] + F[0]) / 2, y0 - 0.55, 'outer horizon', a4, size=26, color=GOLD, ha='center')
        if sh < 0.9:
            txt(ax, (F[0] + Q[0]) / 2, y0 - 0.55, 'inner', a4 * ease((0.9 - sh) / 0.08), size=26, color=BLUE, ha='center')
    glowdot(ax, C[0], C[1], WHITE, al, ms=13, zorder=6)
    # the spin lifts the corner; the mirror at one half
    if t < s5 + 0.6 and up > 0:
        a5 = al * (1 - ease((t - s5) / 0.6))
        k = ease((t - s4 - 0.44 * L4) / 0.6) * a5
        txt(ax, C[0] - 0.65, (C[1] + y0) / 2, 'spin', k, size=26, color=WHITE, ha='center')
        top(ax, 2.35, 6.75, 0.62, 1.0, 2 * math.sqrt(sh * (1 - sh)), t, up * a5)
        edge = ease((t - s4 - 0.76 * L4) / 0.7) * a5
        ax.plot([x0 + D / 2] * 2, [y0 - 0.2, y0 + D / 2 + 0.55], color=YELLOW, lw=3, alpha=edge, zorder=3)
        txt(ax, x0 + D / 2, y0 + D / 2 + 0.95, 'the cold edge', edge, size=26, color=YELLOW, ha='center')
        txt(ax, x0 + D / 2, y0 - 1.1, '½', edge, size=36, color=YELLOW, ha='center')
        txt(ax, x0 + D, y0 - 1.15, 'shares of the mass squared', c4(t, s4) * a5, size=18, color=GREY, ha='right')
    # the angle in the corner, for the plaquette
    if t > s7 - 0.2:
        k = ease((t - s7 - 0.2) / 0.8) * al
        g0, g1 = rot, rot + flip * psi
        wedge(ax, O[0], O[1], 0.24 * D + 0.35, min(g0, g1), max(g0, g1), k)


def c4(t, s4):
    return ease((t - s4 - 3.6) / 0.8)


def wedge(ax, x, y, R, a0, a1, al, color=YELLOW):
    if al <= 0:
        return
    th = np.linspace(a0, a1, 40)
    ax.add_patch(mp.Polygon(np.column_stack([np.append(x + R * np.cos(th), x), np.append(y + R * np.sin(th), y)]), closed=True, fc=color,
                            alpha=0.40 * al, lw=0, zorder=5))
    ax.plot(x + R * np.cos(th), y + R * np.sin(th), color=color, lw=4, alpha=al, zorder=5.1)


def mine_triangle(ax, t, B):
    """Beat 3: the hole from above, spinning down; beside it the triangle on its locked leg, with the squares on the legs."""
    s3, e3, s4 = B.s(3), B.e(3), B.s(4)
    L = e3 - s3
    al = ease((t - s3) / 0.8) * (1 - ease((t - s4 + 0.1) / 0.5))
    mir = math.sqrt(SHARE0)                                                 # locked mass, M = 1 at the start
    b0 = math.sqrt(1 - SHARE0)                                              # the spin leg at the start
    # mining, in steps: each takes a piece of the spin leg
    q = min(1.0, max(0.0, (t - s3 - 0.66 * L) / (0.24 * L)))
    n = 6
    st = (math.floor(q * n) + ease((q * n) % 1.0 / 0.7)) / n if q < 1 else 1.0
    b = b0 * (1 - st)
    M = math.sqrt(mir * mir + b * b)
    a = 2 * mir * b / M
    # the hole
    cx, cy, sc = keyed(t, [(s3, (6.4, 4.3, 0.80)), (s3 + 1.3, (8.0, 4.5, 1.65)), (s3 + 0.22 * L, (8.0, 4.5, 1.65)), (s3 + 0.34 * L, (3.65, 4.45, 1.33))])
    top(ax, cx, cy, sc, M, a, t, al)
    if 0 < q < 1:                                                           # what is carried off
        u = (q * n) % 1.0
        for j in range(3):
            p = 2.1 * j + 1.3 * math.floor(q * n)
            R = lerp(2.0, 3.9, u) * sc * 0.8
            glowdot(ax, cx + R * math.cos(p + 0.5 * u), cy + R * math.sin(p + 0.5 * u), GREEN, al * (1 - u), ms=11, r=2, zorder=8)
    k = ease((t - s3 - 0.10 * L) / 0.7) * al * (1 - ease(q * 6))
    txt(ax, cx, cy, 'this area\ndoes not\nshrink', k, size=24 * sc / 1.33, color=GOLD, ha='center', zorder=9, linespacing=1.15)
    # the triangle
    D = 4.35
    x0, y0 = 8.2, 3.75
    g = D * mir
    a0 = ease((t - s3 - 0.30 * L) / 0.8) * al
    a1 = ease((t - s3 - 0.44 * L) / 0.8) * al
    a2 = ease((t - s3 - 0.56 * L) / 0.8) * al
    P = (x0 + g, y0)
    Q = (x0 + g, y0 + D * b)
    if a1 > 0:
        ax.add_patch(mp.Rectangle((x0, y0 - g * a1 / max(al, 1e-6)), g, g * a1 / max(al, 1e-6), fc=GOLD, alpha=0.22 * a1, lw=0, zorder=1))
        glow(ax, [x0, P[0]], [y0, y0], GOLD, a=a1, lw=5, r=2, zorder=4)
        txt(ax, x0 + g / 2, y0 - 1.35, 'locked', a1, size=30, color=GOLD, ha='center')
        txt(ax, x0 + g / 2, y0 - 2.05, 'outer area', a1, size=20, color=GOLD, ha='center')
    if a2 > 0:
        w = D * b
        ax.add_patch(mp.Rectangle((P[0], y0), w, w, fc=BLUE, alpha=0.22 * a2, lw=0, zorder=1))
        if w > 0.02:
            glow(ax, [P[0], Q[0]], [P[1], Q[1]], BLUE, a=a2, lw=5, r=2, zorder=4)
        k = a2 * ease((w - 1.9) / 0.5)
        txt(ax, P[0] + w / 2, y0 + w / 2 + 0.3, 'spin', k, size=30, color=BLUE, ha='center')
        txt(ax, P[0] + w / 2, y0 + w / 2 - 0.4, 'inner area', k, size=20, color=BLUE, ha='center')
    if a0 > 0:
        # where the mass was, and the arc it swings along
        ang0, ang = math.atan2(b0, mir), math.atan2(b, mir)
        if q > 0:
            th = np.linspace(ang, ang0, 60)
            ax.plot(x0 + D * np.cos(np.linspace(0, ang0, 60)), y0 + D * np.sin(np.linspace(0, ang0, 60)), color=GREY, lw=1.6, ls=(0, (3, 4)),
                    alpha=0.8 * al, zorder=2)
            tip = np.array([x0 + D * M * math.cos(ang), y0 + D * M * math.sin(ang)])
            end = np.array([x0 + D * math.cos(ang), y0 + D * math.sin(ang)])
            glow(ax, [tip[0], end[0]], [tip[1], end[1]], GREEN, a=al * ease(q * 5), lw=6, r=2, zorder=4)
            k = ease((t - s3 - 0.88 * L) / 0.5) * al
            txt(ax, x0 + D + 0.25, y0, 'mined', k, size=28, color=GREEN)
        glow(ax, [x0, Q[0]], [y0, Q[1]], WHITE, a=a0, lw=6, r=2, zorder=5)
        mx, my = lerp(x0, Q[0], 0.46), lerp(y0, Q[1], 0.46)
        txt(ax, mx - 0.35, my + 0.42, 'mass', a0, size=30, color=WHITE, ha='right')


# ------------------------------------------------------------------------------------------------------------- the sheet

def act_sheet(ax, t, B):
    s5, e5, s6, e6, s7 = B.s(5), B.e(5), B.s(6), B.e(6), B.s(7)
    L5 = e5 - s5
    al = ease((t - s5 - 0.8) / 1.0) * (1 - ease((t - s7 + 0.1) / 0.6))
    if al <= 0:
        return
    n = sheet_side(t, B) if t > s6 else 4.0
    share = mined_of(n) if t > s6 else torus_shares()[4]
    R = rot3(0.62, 0.72)
    cell = keyed(t, [(s6 + 0.4, 1.22), (s6 + 3.8, 0.68)])
    cx, cy = 4.4, 4.75
    pt = lambda x, z, y=0.0: (lambda q: (cx + cell * q[..., 0], cy + cell * q[..., 1]))(
        np.stack(np.broadcast_arrays(np.asarray(x, float), np.asarray(y, float), np.asarray(z, float)), -1) @ R.T)
    N = int(math.ceil(n))
    half = n / 2
    # the sheet
    q = pt(np.array([-half, half, half, -half]), np.array([-half, -half, half, half]))
    ax.add_patch(mp.Polygon(np.column_stack(q), closed=True, fc=PURPLE, alpha=0.13 * al, lw=0, zorder=1))
    for k in range(N + 1):
        v = min(half, -half + k)
        for a, b in ((np.full(2, v), np.array([-half, half])), (np.array([-half, half]), np.full(2, v))):
            x, y = pt(a, b)
            ax.plot(x, y, color=GREY, lw=1.6, alpha=0.75 * al, zorder=2)
    # flux through it: the level that costs
    fl = ease((t - s5 - 0.16 * L5) / 0.8) * al
    k5 = 1 - ease((t - s5 - 0.50 * L5) / 0.6)
    for i in range(N):
        for j in range(N):
            x, z = -half + i + 0.5, -half + j + 0.5
            if x > half or z > half:
                continue
            u = (t * 0.8 + 0.37 * i + 0.21 * j) % 1.0
            g = fl * math.sin(math.pi * u) * (0.35 + 0.65 * k5) * max(0.12, min(1.0, 2.5 * share))
            x0, y0 = pt(x, z, lerp(-0.7, 0.3, u))
            x1, y1 = pt(x, z, lerp(-0.2, 0.8, u))
            arrow(ax, float(x0), float(y0), float(x1), float(y1), a=g, color=BLUE, lw=2.4, head=11, zorder=5)
    # the two levels are the triangle's two shares
    a2 = ease((t - s5 - 0.24 * L5) / 0.8) * al
    x0, y0, D = 9.2, 3.2, 5.6
    F = x0 + D * (1 - share)
    if t > s5 + 1.5:
        txt(ax, x0 + 0.42 * D, y0 - 0.55, 'without flux', a2, size=24, color=GOLD, ha='center')
        txt(ax, x0 + D + 0.1, y0 - 0.55, 'with', a2, size=24, color=BLUE, ha='right')
    txt(ax, 0.8, 7.75, 'SU(2)', ease((t - s5 - 1.4) / 0.8) * al, size=28, color=PURPLE)
    # a loop on the sheet and the ceiling over it
    s = B.t - s5
    steps = [(0.52, 1, 1), (0.64, 2, 1), (0.76, 2, 2), (0.88, 4, 2)]
    w, h = 0.0, 0.0
    for f, a, b in steps:
        e = ease((s - f * L5) / 0.7)
        w, h = lerp(w if w else a, a, e) if e > 0 else w, lerp(h if h else b, b, e) if e > 0 else h
    if w > 0:
        la = ease((s - 0.52 * L5) / 0.6) * al
        lx, lz = -2.0, -2.0
        gx, gz = lx * n / 4 if n > 4 else lx, lz * n / 4 if n > 4 else lz
        wx, wz = w * n / 4, h * n / 4
        X, Y = pt(np.array([gx, gx + wx, gx + wx, gx, gx]), np.array([gz, gz, gz + wz, gz + wz, gz]), 0.02)
        ax.add_patch(mp.Polygon(np.column_stack([X, Y]), closed=True, fc=TEAL, alpha=0.30 * la, lw=0, zorder=3))
        glow(ax, X, Y, TEAL, a=la, lw=5, r=2, zorder=4)
        # the ceiling: share^(area of the loop over the area of the sheet)
        cap = share ** (w * h / 16.0)
        bx, by, H = 15.1, 6.75, 0.0
        u = 5.2
        yb = 7.75
        ax.plot([x0, x0 + u], [yb, yb], color=DIM, lw=12, alpha=la, solid_capstyle='round', zorder=3)
        ax.plot([x0, x0 + u * cap], [yb, yb], color=TEAL, lw=12, alpha=la, solid_capstyle='round', zorder=4)
        txt(ax, x0, yb + 0.55, 'the loop stays below', la, size=24, color=TEAL)
        txt(ax, x0 + u, yb - 0.42, 'up to a fixed factor', la, size=18, color=GREY, ha='right')
    txt(ax, 4.5, 1.0, 'shares computed on the two-dimensional lattice', ease((t - s5 - 0.3 * L5) / 0.8) * al, size=18, color=GREY, ha='center')
    if t > s6:
        L6 = e6 - s6
        k = ease((t - s6 - 0.50 * L6) / 0.6) * al
        txt(ax, x0 + D / 2, 1.75, 'strong coupling: proved', k, size=26, color=GREEN, ha='center')
        k = ease((t - s6 - 0.76 * L6) / 0.6) * al
        txt(ax, x0 + D / 2, 1.05, 'weak coupling: open', k, size=26, color=RED, ha='center')


# -------------------------------------------------------------------------------------------------------------- the book

DIAL, HALF, WIDE = 1.12, 1.45, 3.2              # a page: its dial, half its height, its width
AZ, TILT = (6, 141, 241), 0.50


def eye(t, B):
    """Where the book stands: alone in the middle, then beside its meters."""
    s7, e7, s8 = B.s(7), B.e(7), B.s(8)
    L7 = e7 - s7
    return keyed(t, [(s7 + 0.62 * L7, (5.4, 4.5, 1.45)), (s7 + 0.80 * L7, (8.0, 4.5, 1.30)), (s8 + 0.6, (8.0, 4.4, 1.30)), (s8 + 2.2, (4.7, 4.3, 1.05))])


def dial_home():
    """The middle of the first page's dial as it first appears, and its radius on the screen."""
    c = math.cos(math.radians(AZ[0]))
    S = Scene3(rot3(0.0, TILT), 5.4, 4.5, 1.45)
    q = S.project(np.array([WIDE / 2 * c, 0.0, WIDE / 2 * math.sin(math.radians(AZ[0]))]))
    return float(q[0]), float(q[1]), 1.45 * DIAL


def turns(t, B):
    """The squared shadows of the pages, and how far each is glued on."""
    s7, e7, s8, e8, s9 = B.s(7), B.e(7), B.s(8), B.e(8), B.s(9)
    L7, L8 = e7 - s7, e8 - s8
    c = [SHARE0 + 0.12, 0.74, 0.58]
    wob = ease((t - s8 - 0.45 * L8) / 0.8) * (1 - ease((t - s9 - 0.1) / 0.6))
    for k in range(3):
        c[k] += 0.17 * wob * math.sin(1.5 * (t - s8) + 2.1 * k)
    cold = ease((t - s9 - 0.3) / 2.2)
    c = [lerp(v, 1 / 6, cold) for v in c]
    glue = [1.0, ease((t - s7 - 0.70 * L7) / 1.1), ease((t - s8 - 0.02 * L8) / 1.1)]
    return c, glue, cold


def act_book(ax, t, B):
    s7, s8, s9, e9 = B.s(7), B.s(8), B.s(9), B.e(9)
    L9 = e9 - s9
    c, glue, cold = turns(t, B)
    end = 1 - ease((t - s9 - 0.60 * L9) / 0.8)
    al = ease((t - s7 - 3.0) / 0.9) * end
    if al > 0:
        ex, ey, es = eye(t, B)
        S = Scene3(rot3(0.0, TILT), ex, ey, es)
        spin = 0.10 * math.sin(0.5 * max(0.0, t - s7 - 5.0))
        H, Wd = HALF, WIDE
        az = [math.radians(d) + spin for d in AZ]
        cols = [TEAL, PURPLE, PINK]
        P = lambda k, u, v: S.project(np.stack(np.broadcast_arrays(np.asarray(u, float) * math.cos(az[k]), np.asarray(v, float),
                                                                   np.asarray(u, float) * math.sin(az[k])), -1))
        for k in sorted(range(3), key=lambda k: math.sin(az[k])):
            g = glue[k]
            if g <= 0:
                continue
            z = 3 + math.sin(az[k])
            gap = 2.2 * (1 - g)                                             # it slides in and meets the shared edge
            a = al * g
            u0, u1 = gap, gap + Wd
            q = P(k, np.array([u0, u1, u1, u0]), np.array([-H, -H, H, H]))
            ax.add_patch(mp.Polygon(q[:, :2], closed=True, fc=cols[k], ec=cols[k], alpha=0.22 * a, lw=0, zorder=z))
            q = P(k, np.array([u0, u1, u1, u0, u0]), np.array([-H, -H, H, H, -H]))
            ax.plot(q[:, 0], q[:, 1], color=cols[k], lw=3, alpha=a, zorder=z + 0.1, solid_joinstyle='round')
            # the turn on the page, and its shadow
            um, r = (u0 + u1) / 2, DIAL
            psi = math.acos(math.sqrt(c[k]))
            tour = t - (s7 + 4.4) if k == 0 else t - (s7 + 0.78 * (B.e(7) - s7)) if k == 1 else t - s8 - 1.4
            if tour > 0 and t < s8 + (3.6 if k == 2 else 2.2):              # carried once round the square, the arrow comes back turned
                v = (tour % 3.0) / 2.1
                m = min(1.0, v)
                psi *= m
                e4 = np.array([[u0, -H], [u1, -H], [u1, H], [u0, H], [u0, -H]])
                ex_, ey_ = partial(e4[:, 0], e4[:, 1], max(1e-3, m))
                q = P(k, ex_, ey_)
                f = a * min(1.0, (3.0 - tour % 3.0) / 0.4)
                glow(ax, q[:, 0], q[:, 1], WHITE, a=0.8 * f, lw=4, r=2, zorder=z + 0.5)
                glowdot(ax, q[-1, 0], q[-1, 1], WHITE, f, ms=12, r=2, zorder=z + 0.6)
            th = np.linspace(0, 2 * math.pi, 90)
            q = P(k, um + r * np.cos(th), r * np.sin(th))
            ax.plot(q[:, 0], q[:, 1], color=WHITE, lw=1.4, alpha=0.55 * a, zorder=z + 0.2)
            th = np.linspace(0, psi, 30)
            q = P(k, np.append(um + r * np.cos(th), um), np.append(r * np.sin(th), 0.0))
            ax.add_patch(mp.Polygon(q[:, :2], closed=True, fc=YELLOW, alpha=0.35 * a, lw=0, zorder=z + 0.2))
            q = P(k, np.array([um, um + r * math.cos(psi)]), np.array([0.0, r * math.sin(psi)]))
            ax.plot(q[:, 0], q[:, 1], color=WHITE, lw=4, alpha=a, zorder=z + 0.4, solid_capstyle='round')
            q2 = P(k, np.array([um + r * math.cos(psi)] * 2), np.array([r * math.sin(psi), 0.0]))
            ax.plot(q2[:, 0], q2[:, 1], color=GREY, lw=1.6, ls=(0, (2, 2)), alpha=a, zorder=z + 0.3)
            q = P(k, np.array([um, um + r * math.cos(psi)]), np.zeros(2))
            ax.plot(q[:, 0], q[:, 1], color=GOLD, lw=8, alpha=a, zorder=z + 0.35, solid_capstyle='butt')
        q = S.project(np.array([[0, -H - 0.15, 0], [0, H + 0.15, 0]]))
        glow(ax, q[:, 0], q[:, 1], WHITE, a=al * max(glue[1], 0.0), lw=6, r=2, zorder=3.05)
        k7 = ease((t - s7 - 4.6) / 0.7) * (1 - ease((t - s7 - 0.66 * (B.e(7) - s7)) / 0.6)) * al
        txt(ax, 7.7, 1.5, 'once round the square', k7, size=26, color=WHITE, ha='center')
        # dimensions
        nd = 4 + 2 * (glue[1] > 0.6) + 2 * (glue[2] > 0.6)
        pop = max(math.exp(-((g - 0.7) / 0.2) ** 2) for g in glue[1:])
        txt(ax, ex if t > s8 else keyed(t, [(s7 + 0.62 * (B.e(7) - s7), 7.7), (s7 + 0.80 * (B.e(7) - s7), 8.0)]), 8.0, f'{nd} dimensions', al, size=32 + 6 * pop, color=YELLOW, ha='center')
        # heat: the squares of the shadows, stacked against one half
        hm = ease((t - s8 - 0.30 * (B.e(8) - s8)) / 0.8) * al
        if hm > 0:
            bx, y0, u, w = 10.4, 1.75, 2.45, 1.1
            y = y0
            tot = sum(ck * g for ck, g in zip(c, glue))
            for k in range(3):
                hk = u * c[k] * glue[k]
                ax.add_patch(mp.Rectangle((bx, y + 0.03), w, max(0, hk - 0.06), fc=GOLD, alpha=0.9 * hm, lw=0, zorder=4))
                ax.add_patch(mp.Rectangle((bx - 0.2, y + 0.03), 0.14, max(0, hk - 0.06), fc=cols[k], alpha=hm, lw=0, zorder=4))
                y += hk
            yh = y0 + u * 0.5
            ax.plot([bx - 0.45, bx + w + 0.45], [yh, yh], color=YELLOW, lw=4, alpha=hm, zorder=6)
            txt(ax, bx - 0.6, yh, '½', hm, size=32, color=YELLOW, ha='right')
            if tot > 0.505:
                xx = bx + w + 0.32
                ax.plot([xx, xx], [yh + 0.08, y], color=RED, lw=5, alpha=hm, zorder=5, solid_capstyle='butt')
                txt(ax, xx + 0.25, (yh + y) / 2, 'heat', hm * ease((tot - 0.52) / 0.15), size=28, color=RED)
            txt(ax, bx + w / 2, y0 - 0.45, 'shadows, squared', hm, size=20, color=GREY, ha='center')
            txt(ax, bx + w / 2, yh + 0.45, 'cold', hm * ease((t - s9 - 2.2) / 0.6), size=28, color=BLUE, ha='center')
        # the area: one factor from each page
        am = ease((t - s8 - 0.55 * (B.e(8) - s8)) / 0.8) * al * (1 - ease((t - s9) / 0.6))
        if am > 0:
            pr = math.prod(1 / (ck if g > 0.5 else 1) for ck, g in zip(c, glue))
            R = 0.55 * math.sqrt(pr)
            ax.add_patch(mp.Circle((14.1, 4.6), R, fc=GOLD, alpha=0.25 * am, lw=0, zorder=3))
            circle(ax, 14.1, 4.6, R, GOLD, 4, am, 4)
            txt(ax, 14.1, 2.6, 'area', am, size=26, color=GOLD, ha='center')
            txt(ax, 14.1, 2.05, 'one factor a page', am, size=20, color=GREY, ha='center')
        # how much can be mined at the edge
        mm = ease((t - s9 - 0.24 * L9) / 0.8) * al
        if mm > 0:
            for j, k in enumerate((1, 2, 3)):
                f = ease((t - s9 - 0.24 * L9 - 0.45 * j) / 0.8) * al
                x, y0, u = 13.3 + 0.9 * j, 2.2, 4.4
                lock = 1 / math.sqrt(2 * k)
                ax.add_patch(mp.Rectangle((x - 0.3, y0), 0.6, u * lock, color=GOLD, alpha=0.9 * f, zorder=4))
                ax.add_patch(mp.Rectangle((x - 0.3, y0 + u * lock), 0.6, u * (1 - lock) * ease(f), color=GREEN, alpha=0.9 * f, zorder=4))
                txt(ax, x, y0 + u + 0.35, f'{100 * (1 - lock):.0f}%', f, size=22, color=GREEN, ha='center')
                txt(ax, x, y0 - 0.4, str(2 * k + 2), f, size=24, color=YELLOW, ha='center')
            txt(ax, 14.2, y0 - 0.95, 'dimensions', mm, size=20, color=YELLOW, ha='center')
            txt(ax, 14.2, y0 + u + 1.2, 'can be mined,\nequal spins', mm, size=24, color=GREEN, ha='center', linespacing=1.1)
    # the next question: a bundle of light at a horizon
    b = ease((t - s9 - 0.62 * L9) / 1.0)
    if b > 0:
        u = min(1.0, (t - s9 - 0.62 * L9) / (0.38 * L9 + 1.0))
        X = np.linspace(0.6, 0.6 + 14.8 * ease_out(u) * 0.86, 120)
        for h in np.linspace(-1, 1, 11):
            y = 4.5 + 2.6 * h * (1 - 0.62 * (np.clip(X - 3.0, 0, None) / 12.4) ** 1.6)
            glow(ax, X, y, GREEN, a=0.85 * b, lw=2.6, r=2, zorder=3)
            glowdot(ax, X[-1], y[-1], GREEN, b, ms=9, r=2, zorder=5)
