"""What agreement costs, and the mirror that proves Riemann.

In the flat price a cluster that must agree costs its average reach, the rubber band around it, so a point inside the band is free. The
proof's trick is to make such a point expensive. Hold a long list at points above a line, shuffle it, let only points below the line know
the shuffle, and show the shuffled list at a point inside the band. For the price that point lies on a second sheet of the plane, glued to
the first only where the shuffle is known. The price is at least what it is with the sheets swung fully open, and then the second sheet's
upper half is the mirror image of the first: the free point is on the far side, and the band must stretch. Every entry pays that toll, and pays
it again for each digit it is read to, so the price per entry has no limit; an excess of primes, which a zero off the line would cause, puts a ceiling on it. The viewer should leave having
SEEN why the cost has no limit, and what a counterexample would cap.

Claims (ERH/ = Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/, Tr/ = .../NumberTheory/Transcendence/, ABC/ = .../NumberTheory/ABC/):
- a cluster sharing one letter costs its width: the mean reach, up to a fixed factor half the length of the band -> `Flat.width`
  (Tr/Tensor/Flat/Defs.lean), `val_shared` (ERH/Price/Sum.lean:113), `width_eq_angular` (ERH/Angular/Width.lean), `width_eq_w844658`
  (Vendor/Whole/Dec25/PictureJoins/PlaneWidth.lean:163), Cauchy's formula (classical). A point inside the band adds nothing -> classical
- the set-up: the list b on the holdings K1, the shuffle on the controls S, the shuffled list shown at (-1, 1) -> `baseView`, `permuted`,
  `MirrorBound` (ERH/Reflection/Mirror/Spec.lean); S lies in the closed lower half-plane and has two points of the axis on either side of
  the holdings -> `MirrorData` (Mirror/Data.lean). The holdings drawn satisfy its conditions (upper half-plane, `zero_cone`)
- two copies of the plane glued along S -> `Pages` (Mirror/Pages.lean); the shuffled copy is priced on the second page -> `Twist.double`,
  `Twist.statement` (Mirror/TwistMain.lean), `sites` in Mirror/Bound.lean
- the true price is at least the price of a fitted one in which the two copies of the point (0, 1) are 2 apart, the most the axis allows ->
  `unfold_pages : UnfoldPages` (Mirror/FitUnfoldProof.lean); used in `lower`, Mirror/Bound.lean
- once they are 2 apart the two upper halves form one flat strip, the second reflected in the axis -> `strip_chart` (Mirror/Strip.lean); so the
  new point sits at (-1, -1) -> `reflected`, `mixed_le` (Mirror/Cross.lean)
- the extra cost per entry of the list is at least (the integral of P1 - P0 over the cone 0 < P0 < P1, minus 5/T) times log q ->
  `mirrorBound` (Mirror/Main.lean); the integral is (sqrt 2 - 1)/2 = 0.207 (computed). The band on screen, before and after, is computed:
  4.225 and 4.778 for the holdings drawn
- the swinging sheets in three dimensions -> schematic drawing of the end state, which is exact; three half-planes on one axis
- the toll is per entry, for lists long enough (`n` eventually) -> `MirrorBound`, Mirror/Spec.lean:36
- the price that grows is the price per entry (`gain` divides by the number of entries, ERH/Comparison/Gain.lean:62), as each entry is read to
  more digits; a longer list changes nothing. Every digit pays again -> the pulse uses the mirror for each digit (`digits`, ERH/Resonance/Integration/Digits.lean:224), and the gain
  telescopes: `quota` rises by a fixed amount per digit, less shrinking losses (ERH/DigitSum/Invariant.lean:34), `Attainable.step` (DigitSum/Successor.lean)
- no limit -> `gainLowerBound : GainLowerBound` (ERH/Comparison/UnboundedGain.lean, Gain.lean)
- a whole number divisible by prime powers whose product exceeds its size is zero -> `total_drop_le` (Vendor/Whole/Dec12/OpenaiErh/
  OneSitePrice.lean:107), classical; the same with "cheap" for "zero", for the price that `exists_price` provides -> `ColdPrice.height` (ERH/Price/Height/Spec.lean, stated through high
  powers of the tensor), `Menu` (ABC/HeightPrice/Spec.lean), Alpöge's `w039973.liouville` (Ports/AlpogeZeros/AlpogeZeros/P/M82827.lean)
- normally the primes of a stretch balance the size of one entry (`Admissible.height`, ERH/Comparison/Gain.lean, is a bound for each entry): the main terms cancel exactly, and the excess tips them -> `seed_surplus`
  (ERH/Activation/High/Seed.lean:144, field `enough`), read in intake/raw/plans_2026-12-12/openai_erh/reading/ARITHMETIC_BOUND_B_high_excess.md
- a zero off the line gives a class of primes in excess at arbitrarily large scales -> `PrimeTarget` (ERH/Primes/Target.lean)
- with that excess the price has a ceiling (5 per entry of the list) -> `arithmeticBound` (ERH/Activation/Theorem.lean:109)
- ceiling against no limit: contradiction -> `critical_line_of_comparison` (ERH/Comparison/CriticalLine.lean)
- the primes on the beam, their extra ones, and the heights of the price column -> schematic drawing (said on screen)
- abc is about an endless supply of triples bad by a fixed margin: a long enough list of them, far enough out and well spaced, cannot exist ->
  `Forbidden` (ABC/Rational/ListBound.lean:55), `reduction` (ABC/Rational/Reduction.lean); single bad triples do exist, as the one on screen
- their saving lets one marked copy hide among m copies for a fixed fee -> `MarkedBound`, `markingCost` (ABC/Cost/
  MarkedSpec.lean), through `Menu`; the plane charges for its position, known at three corners A, M, T, their width times log m -> `focus`,
  `Activation` (ABC/Cost/FocusSpec.lean), `Final.mismatch` (FinalNumbers.lean); together `price_jump`, `no_transport` (ABC/Cost/Main.lean). The
  heights of the two bars are schematic; the triple shown, 2 + 3^10 * 109 = 23^5, is real
- Riemann and abc call on one existence theorem for the price -> `Price.Height.exists_price`, `HeightPrice.exists_price`, both through
  `heightObstruction` (ERH/Price/TensorHeight.lean:47); the flat prices were set up for e and pi -> comment in Tr/Tensor/Flat/Defs.lean. The proofs
  about e and pi are not on disk, only their statements and this shared price
Left out: the fan of angular sectors that splits a value (ERH/Reflection/Fan), the pulse that makes the shuffle out of multiplications
(ERH/Resonance), the cone of directions that is read (ERH/Comparison/Aperture.lean). The proof runs over every number field and a class of primes, not only
over the rationals.
Changed from the last cut: "the price balances at every place" is an inequality (`ColdPrice.ProductFormulaAt`), and "Riemann, abc and
transcendence are one call" now shows what the call is for: the mirror and the ceiling are new, the list of three laws has moved to the next section.
"""
from kit import *
from sec.p2_tensor import Stage

TITLE = 'What agreement costs'
BEATS = [
    ("So in the flat price, a wire costs its length. And a whole cluster that must agree costs its average reach, on the same scale. Turn a straight edge "
     "all the way round it, and the edges wrap it like a rubber band. A point inside the band costs nothing more.", 0.8),
    ("Now the trick that proves Riemann. Hold a long list of numbers at points above a line. Shuffle it, and tell only the points below the line how. "
     "Then show the shuffled list at one more point, inside the band.", 0.6),
    "It looks free. But without the shuffle, nothing above can use that list. So for the price, the new point sits on a second sheet, "
    "joined to the first only where the shuffle is known.",
    ("And the true price is at least what you would pay with the second sheet swung fully open. Its upper half now lies flat, as a mirror image, "
     "and the point that looked free is on the far side. The band has to stretch.", 1.2),
    "That stretch is a toll on every entry of the list. Now give each entry more digits. Every new digit pays the toll again, "
    "and the price per entry climbs past any limit.",
    ("The primes say otherwise. A whole number divisible by more than its size can only be zero. With the right price, tensors obey the same rule, "
     "with cheap in place of zero.", 0.6),
    "Normally, the primes in a stretch just balance the size of one entry. A zero off the line would, again and again, crowd a few more "
    "into a stretch. The beam tips, and the price per entry gets a ceiling.",
    ("A ceiling from the primes, no limit in the plane. Both can't hold. So there is no such zero.", 0.8),
    ("An endless supply of bad abc triples breaks the same way. Far enough out, they would let you hide a marked copy in a pile for a fixed fee, "
     "while the plane charges for its place, more and more as the pile grows.", 0.6),
    ("One price, under Riemann, under abc, under questions about e and pi. And a second proof arrives at the same charge.", 0.8),
]

PTS = np.array([[-1.6, -0.6], [-0.4, 1.4], [1.3, 1.0], [1.7, -0.7], [0.2, -1.5], [-0.9, 0.3], [0.6, 0.2]])
PT2 = np.array([[-1.0, -0.9], [-0.7, 0.8], [0.9, 1.1], [1.1, -0.5], [0.1, 0.1]])


def hull(P):
    from scipy.spatial import ConvexHull
    return P[ConvexHull(P).vertices]


def band_length(H):
    return float(np.hypot(*(np.roll(H, -1, 0) - H).T).sum())


def reach(P, th):
    """How far the points stand out in the directions th."""
    th = np.atleast_1d(th)
    return np.max(P @ np.vstack([np.cos(th), np.sin(th)]), axis=0)


def closed(H):
    return np.vstack([H, H[:1]])


def dots(ax, P, a, letter=None, color=GOLD, fs=16, r=0.21, zorder=7):
    for x, y in P:
        ax.add_patch(mp.Circle((x, y), r, fc='#1a2233', ec=color, lw=2, alpha=min(1, a), zorder=zorder))
        if letter:
            ax.text(x, y - 0.01, letter, fontsize=fs, color=color, ha='center', va='center_baseline', alpha=min(1, a), zorder=zorder + 0.1)


# ---------------------------------------------------------------------------------------------------------------------- the reach

def draw_reach(ax, t, B):
    a = B.q(0, 0.0, 0.8) * (1 - B.q(1, -0.2, 0.7))
    if a <= 0:
        return
    u, L = B.u(0), B.e(0) - B.s(0)
    k = 1.45
    C = np.array([4.6, 4.4])
    P = PTS * k
    let = 'acbd'[int(t / 0.9) % 4]
    s0, s1 = 0.36 * L, 0.74 * L
    sweep = 2 * math.pi * ease((u - s0) / (s1 - s0))
    done = ease((u - s1) / 0.8)
    # every edge laid so far, like string art
    ths = np.arange(0, sweep + 1e-9, 2 * math.pi / 96)
    if len(ths) > 1:
        h = reach(P, ths)
        U = np.column_stack([np.cos(ths), np.sin(ths)])
        T = np.column_stack([-U[:, 1], U[:, 0]])
        o = C + h[:, None] * U
        S = np.stack([o - 2.3 * T, o + 2.3 * T], axis=1)
        ax.add_collection(LineCollection(S, colors=[np.append(rgb(TEAL), 0.26 * a * (1 - 0.55 * done))], linewidths=1.1, zorder=2))
    H = closed(hull(P)) + C
    ax.plot(H[:, 0], H[:, 1], color=TEAL, lw=5, alpha=a * done, zorder=5, solid_joinstyle='round')
    ax.fill(H[:, 0], H[:, 1], color=TEAL, alpha=0.10 * a * done, zorder=1)
    # first a wire: two points, and its length; then the other points join them
    k0 = ease((u - 0.17 * L) / 0.8)
    dots(ax, P[[0, 2]] + C, a, let)
    dots(ax, np.delete(P, [0, 2], 0) + C, a * k0, let)
    w = a * (1 - k0)
    if w > 0:
        q0, q1 = P[0] + C, P[2] + C
        glow(ax, [q0[0], q1[0]], [q0[1], q1[1]], GOLD, w, lw=5, r=2, zorder=4)
        ax.plot([9.6, 9.6 + float(np.hypot(*(q1 - q0))) * ease((u - 0.5) / 1.0)], [4.4, 4.4], color=TEAL, lw=14, alpha=w, solid_capstyle='butt')
        txt(ax, 9.6, 5.0, 'its length: the price', w * ease((u - 0.8) / 0.8), size=26, color=TEAL, slide=0)
    # a point inside the band changes nothing
    ins = ease((u - 0.87 * L) / 0.6)
    if ins > 0:
        dots(ax, np.array([[-0.35, -0.55]]) * k + C, a * ins, let, color=PURPLE)
        txt(ax, 12.4, 1.25, 'one more point inside: no change', a * ins, size=24, color=PURPLE, ha='center')
    on = ease((u - 0.26 * L) / 0.7) * (1 - done) * a
    th = sweep
    hh = float(reach(P, th)[0])
    e = np.array([math.cos(th), math.sin(th)])
    n = np.array([-e[1], e[0]])
    f = C + hh * e
    if on > 0:
        ax.plot(*zip(f - 2.9 * n, f + 2.9 * n), color=WHITE, lw=4, alpha=on, zorder=6, solid_capstyle='round')
        arrow(ax, *C, *f, on, color=YELLOW, lw=3, head=20, zorder=6)
    ax.plot(*C, '+', color=YELLOW, ms=12, mew=2, alpha=a * ease((u - 0.26 * L) / 0.7), zorder=6)
    # the reach, direction by direction, and its average
    ga = ease((u - 0.28 * L) / 0.7) * a
    x0, x1, y0, ky = 9.6, 15.2, 2.5, 1.15
    x = np.linspace(0, 2 * math.pi, 241)
    r = reach(P, x)
    av = band_length(hull(P)) / (2 * math.pi)                              # Cauchy: the mean of the reach is the band over 2 pi
    lev = ease((u - s1 - 0.1) / 1.2)
    m = x <= sweep + 1e-9
    X = x0 + (x1 - x0) * x / (2 * math.pi)
    Y = y0 + ky * lerp(r, av, lev)
    ax.plot([x0, x1], [y0, y0], color=GREY, lw=1.6, alpha=ga)
    if m.sum() > 1:
        ax.fill_between(X[m], y0, Y[m], color=TEAL, alpha=0.42 * ga, lw=0, zorder=2)
        glow(ax, X[m], Y[m], TEAL, ga, lw=3, r=2)
    if on > 0:
        xx = x0 + (x1 - x0) * th / (2 * math.pi)
        ax.plot([xx, xx], [y0, y0 + ky * hh], color=YELLOW, lw=3, alpha=on, zorder=6)
    txt(ax, (x0 + x1) / 2, y0 - 0.5, 'direction', ga, size=20, color=GREY, ha='center', slide=0)
    txt(ax, x0, 6.0, 'reach', ga * (1 - ease(2.5 * lev)), size=24, color=YELLOW, slide=0)
    txt(ax, (x0 + x1) / 2, y0 + ky * av + 0.5, 'average reach, scaled: the price', ga * ease(2 * lev - 1), size=26, color=TEAL, ha='center')


def beam(ax, cx, cy, W, left, right, th, a, bw=1.15):
    """The seesaw with a stack at each end: stacks are [(height, label, colour, alpha), ...] from the bottom up."""
    ax.add_patch(mp.Polygon([(cx - 0.42, cy - 0.85), (cx + 0.42, cy - 0.85), (cx, cy)], closed=True, color=GREY, alpha=a, zorder=3))
    c, s = math.cos(th), math.sin(th)
    ax.plot([cx - (W / 2 + 0.7) * c, cx + (W / 2 + 0.7) * c], [cy - (W / 2 + 0.7) * s, cy + (W / 2 + 0.7) * s], color=WHITE, lw=5, alpha=a, zorder=4,
            solid_capstyle='round')
    out = []
    for sgn, stack in ((-1, left), (1, right)):
        base = np.array([cx + sgn * W / 2 * c, cy + sgn * W / 2 * s])
        up, al = np.array([-s, c]), np.array([c, s])
        z = 0.05
        for hh, lab, col, aa in stack:
            q = [base + al * dx * bw / 2 + up * dz for dx, dz in ((-1, z), (1, z), (1, z + hh), (-1, z + hh))]
            ax.add_patch(mp.Polygon(q, closed=True, fc=col, ec=BG, lw=2.5, alpha=a * aa, zorder=5))
            m = base + up * (z + hh / 2)
            if lab and hh > 0.22:
                ax.text(m[0], m[1], lab, fontsize=24, color=BG, ha='center', va='center', alpha=a * aa, zorder=6, rotation=math.degrees(th))
            z += hh
        out.append(base + up * z)
    return out



# ------------------------------------------------------------------------------------------------------------------- the mirror

HOLD = np.array([[0, 0], [-1.9, 0.35], [-1.7, 1.75], [-0.2, 2.1], [1.25, 1.6]])       # above the line, and above the diagonal
CTRL = np.array([[-2.45, 0], [0, 0], [2.45, 0], [-1.3, -1.25], [1.2, -1.05]])         # on the line and below
NEW = np.array([-1.0, 1.0])
MIRRORED = NEW * [1, -1]
BAND0 = band_length(hull(HOLD)) / 2
BAND1 = band_length(hull(np.vstack([HOLD, MIRRORED]))) / 2
LIST = ['3', '8', '1', '6', '4']
LCOL = [GOLD, '#ff9d5c', GREEN, BLUE, PINK]
SHUF = [2, 4, 0, 3, 1]                                                     # entry i goes to place SHUF[i]
EXT = 2.75                                                                 # half the width of a sheet


def strip(ax, x, y, order, a, c=0.58, fs=22, zorder=8, border=None):
    """The list as a row of tiles; order[k] = which entry stands in place k."""
    if a <= 0:
        return
    for k, i in enumerate(order):
        ax.add_patch(mp.Rectangle((x + k * c, y - c / 2), 0.92 * c, 0.92 * c, fc=LCOL[i], ec='none', alpha=min(1, a), zorder=zorder))
        ax.text(x + (k + 0.46) * c, y - 0.04 * c, LIST[i], fontsize=fs, color=BG, ha='center', va='center', alpha=min(1, a), zorder=zorder + 0.1)


def sheet(ax, st, f, y0, y1, color, a, fill=0.16, zorder=2, lines=0.45):
    """The part y0 <= y <= y1 of a page, carried into space by f(x, y) -> (x, y, z)."""
    if a <= 0:
        return
    q = np.array([f(x, y) for x, y in ((-EXT, y0), (EXT, y0), (EXT, y1), (-EXT, y1))])
    X, Y = st(q[:, 0], q[:, 1], q[:, 2])
    ax.fill(X, Y, color=color, alpha=fill * a, zorder=zorder, lw=0)
    seg = []
    for x in np.linspace(-EXT, EXT, 12):
        seg.append([f(x, y0), f(x, y1)])
    for y in np.linspace(y0, y1, max(2, int(round((y1 - y0) / 0.5)) + 1)):
        seg.append([f(-EXT, y), f(EXT, y)])
    seg = np.array(seg, float)
    X, Y = st(seg[..., 0], seg[..., 1], seg[..., 2])
    ax.add_collection(LineCollection(np.stack([X, Y], axis=-1), colors=[np.append(rgb(color), lines * a)], linewidths=1.1, zorder=zorder + 0.1))
    ax.plot(np.append(X[0], X[11][::-1]), np.append(Y[0], Y[11][::-1]), color=color, lw=0, alpha=0)


def flat3(x, y):
    return x, y, 0.0


def draw_mirror(ax, t, B):
    """Beats 1 to 3: the list, the shuffle, the second sheet, and its unfolding."""
    a = B.q(1, 0.0, 0.8) * (1 - B.q(4, -0.2, 0.7))
    if a <= 0:
        return
    u1, L1 = B.u(1), B.e(1) - B.s(1)
    u2, L2 = B.u(2), B.e(2) - B.s(2)
    u3, L3 = B.u(3), B.e(3) - B.s(3)
    ti = ease((u2 - 0.10 * L2) / 1.8)                                      # from straight above to a slant
    phi = 0.62 * ease((u2 - 0.52 * L2) / 1.8) + (math.pi - 0.62) * ease((u3 - 0.10 * L3) / (0.36 * L3))
    psi = 1.35 * ease((u3 - 0.10 * L3) / (0.36 * L3))
    back = 0.55 * ease((u3 - 0.50 * L3) / 1.4)                             # then rise a little, to see the flat strip
    st = Stage(tilt=0.98 * ti - back, yaw=-0.30 * ti + 0.10 * ti * math.sin(0.25 * t), cx=lerp(4.5, 7.2, ti), cy=lerp(4.35, 4.0, ti) + 1.45 * back,
               sc=lerp(1.32, 1.62, ti) - 0.55 * back, persp=0.045 * ti)

    def up(x, y):
        return x, y * math.cos(phi), y * math.sin(phi)

    def low(x, y):
        return x, y * math.cos(psi), y * math.sin(psi)

    on = ease((u1 - 0.02 * L1) / 0.8)
    two = ease((u2 - 0.44 * L2) / 0.8)                                     # the second sheet is there
    hang = 1 - 0.80 * ease((phi - 1.6) / 1.2)
    sheet(ax, st, low, -2.0, 0.0, GOLD, a * on * hang, fill=0.10 + 0.10 * two, zorder=1.0, lines=0.30)
    sheet(ax, st, flat3, 0.0, 2.6, '#4d6a8f', a * on, fill=0.22, zorder=1.4)
    sheet(ax, st, up, 0.0, 2.6, PURPLE, a * two, fill=0.30, zorder=3.0, lines=0.7)
    X, Y = st([-EXT, EXT], [0, 0])
    glow(ax, X, Y, YELLOW, a * on, lw=3.5, r=2, zorder=3.4)

    def P3(p, f):
        x, y = st(*f(*p))
        return float(x), float(y)

    # the band around the holdings; once the second sheet lies flat it reaches for the mirrored point
    gr = ease((u3 - 0.66 * L3) / 1.6)
    H0 = hull(HOLD)
    near = np.array([-0.95, 0.17])                                         # the place of the band nearest the mirrored point
    H1 = hull(np.vstack([HOLD, lerp(near, MIRRORED, gr)])) if gr > 0 else H0
    b = ease((u1 - 0.12 * L1) / 0.9) if B.on(1) else 0
    for H, col, al, fl in ((H1, TEAL, 1.0, 0.16),):
        c = closed(H)
        x, y = st(c[:, 0], c[:, 1])
        glow(ax, x, y, col, a * b * al, lw=4.5, r=2, zorder=3.6)
        ax.fill(x, y, color=col, alpha=fl * a * b, zorder=1.6 if gr == 0 else 3.5, lw=0)
    if gr > 0:                                                             # the part it had to add
        c = closed(H0)
        x, y = st(c[:, 0], c[:, 1])
        ax.plot(x, y, color=TEAL, lw=1.8, ls=(0, (3, 3)), alpha=a * gr, zorder=3.7)
    for k, p in enumerate(HOLD):
        x, y = P3(p, flat3)
        glowdot(ax, x, y, GOLD, a * ease((u1 - 0.06 * L1 - 0.12 * k) / 0.6), ms=13, zorder=6)
    ck = ease((u1 - 0.46 * L1) / 0.7)
    for k, p in enumerate(CTRL):
        if k == 1:
            continue
        x, y = P3(p, low)
        pulse = 1 + 0.35 * two * max(0, math.sin(4 * t)) * (phi < 0.7)
        ax.plot([x], [y], 's', color=YELLOW, ms=12 * pulse, alpha=a * ck * (1 if CTRL[k, 1] == 0 else hang), mec=BG, zorder=6 if CTRL[k, 1] == 0 else 1.2 + 4 * (phi < 1.2))
    nk = ease((u1 - 0.76 * L1) / 0.7)
    if nk > 0:
        x, y = P3(NEW, up)
        glowdot(ax, x, y, PURPLE, a * nk, ms=16, zorder=7)
        ax.plot([x], [y], 'o', ms=16, mfc=PURPLE, mec=WHITE, mew=2, alpha=a * nk, zorder=7.2)
        gh = ease((phi - 0.5) / 0.6)
        if gh > 0:                                                         # where it looked to be
            x0, y0 = P3(NEW, flat3)
            ax.plot([x0], [y0], 'o', ms=15, mfc='none', mec=WHITE, mew=1.8, alpha=0.8 * a * gh, zorder=3.9)
            m = ease((u3 - 0.48 * L3) / 0.8)
            if m > 0:
                ax.plot([x0, lerp(x0, x, m)], [y0, lerp(y0, y, m)], color=WHITE, lw=2, ls=(0, (4, 3)), alpha=a * m, zorder=5.5)
                txt(ax, x - 0.4, y - 0.35, 'mirror image', a * m, size=26, color=WHITE, ha='right', slide=0, zorder=9)
    # beside it: the list, the shuffle, the shuffled list
    pa = a * (1 - ease((u2 - 0.05 * L2) / 0.8))
    if pa > 0:
        x0, c = 11.3, 0.72
        f1, f2, f3 = ease((u1 - 0.22 * L1) / 0.7), ease((u1 - 0.42 * L1) / 1.5), ease((u1 - 0.78 * L1) / 0.7)
        strip(ax, x0, 7.0, range(5), pa * f1, c=c, fs=26)
        for y, ff in ((7.0, f1), (2.95, f3)):
            txt(ax, x0 + 5 * c + 0.08, y - 0.05, '…', pa * ff, size=28, color=GREY, slide=0)
        txt(ax, x0 + 2.5 * c, 7.75, 'held above the line', pa * f1, size=22, color=GOLD, ha='center', slide=0)
        s = np.linspace(0, 1, 40)
        for i in range(5):
            X = x0 + (i + 0.46) * c + (SHUF[i] - i) * c * ease(s)
            Y = 6.55 - 3.2 * s
            glow(ax, *partial(X, Y, f2), LCOL[i], pa * min(1, 5 * f2), lw=5, r=1, zorder=5 + 0.1 * i)
        txt(ax, x0 - 0.35, 5.45, 'the shuffle:', pa * f2, size=22, color=YELLOW, ha='right', slide=0)
        txt(ax, x0 - 0.35, 5.0, 'known only below', pa * f2, size=22, color=YELLOW, ha='right', slide=0)
        inv = [SHUF.index(k) for k in range(5)]
        strip(ax, x0, 2.95, inv, pa * f3, c=c, fs=26)
        txt(ax, x0 + 2.5 * c, 2.2, 'shown at the new point', pa * f3, size=22, color=PURPLE, ha='center', slide=0)
    # what it costs
    ku, x0, y0 = 0.80, 11.0, 1.15
    c = a * ease((u1 - 0.80 * L1) / 0.7)
    ax.add_patch(mp.Rectangle((x0, y0 - 0.2), ku * BAND0, 0.4, fc=TEAL, ec='none', alpha=0.95 * c, zorder=8))
    ax.add_patch(mp.Rectangle((x0 + ku * BAND0, y0 - 0.2), ku * (BAND1 - BAND0) * gr, 0.4, fc=RED, ec='none', alpha=c, zorder=8))
    txt(ax, x0 - 0.2, y0, 'cost', c, size=24, color=TEAL, ha='right', slide=0, zorder=9)
    txt(ax, x0 + ku * (BAND0 + BAND1) / 2, y0 + 0.5, 'the toll', a * gr, size=24, color=RED, ha='center', slide=0, zorder=9)
    txt(ax, 0.6, 0.95, 'schematic', a * ease((phi - 0.05) / 0.2) * (1 - ease((phi - 2.9) / 0.2)), size=18, color=DIM, slide=0)
    lk = a * ease((u2 - 0.60 * L2) / 0.8) * (1 - ease((u3 - 0.02 * L3) / 0.6))
    txt(ax, 13.6, 7.6, 'the second sheet', lk, size=24, color=PURPLE, ha='center', slide=0)
    txt(ax, 13.2, 2.6, 'shared', lk, size=24, color=GOLD, ha='center', slide=0)


# ----------------------------------------------------------------------------------------------- the toll for every digit; the ceiling

def digits_at(t, B):
    """How many digits have been read: it only grows, and pauses under the ceiling."""
    u, L = B.u(4), B.e(4) - B.s(4)
    return keyed(t, [(B.s(4) + 0.10 * L, 1.0), (B.e(4) - 0.2, 26.0)])


def draw_toll(ax, t, B):
    """Beat 4: one unfolded sheet after another, each with its toll, and the price they add up to."""
    a = B.q(4, 0.0, 0.8) * (1 - B.q(5, -0.2, 0.7))
    if a <= 0:
        return
    n = digits_at(t, B)
    H1 = closed(hull(np.vstack([HOLD, MIRRORED])))
    H0 = closed(hull(HOLD))
    first = max(0, int(n) - 8)
    st = Stage(tilt=1.08, yaw=-0.40, cx=4.5, cy=2.6, sc=1.0, persp=0.075)
    for k in range(int(n), first - 1, -1):                                 # the newest sheet is the nearest; the older ones recede
        d = n - k                                                          # how far back it stands
        off = 4.9 * (d - 0.35)
        g = min(1.0, max(0.0, d / 0.5)) * min(1.0, max(0.0, (8.6 - d) / 2.0))
        if g <= 0:
            continue
        z = 2.0 + 0.0 * k - 0.1 * d
        q = np.array([[-EXT, -2.6], [EXT, -2.6], [EXT, 2.6], [-EXT, 2.6]])
        X, Y = st(q[:, 0], q[:, 1] + off)
        ax.fill(X[[0, 1, 2, 3]], Y[[0, 1, 2, 3]], color='#141a27', alpha=0.92 * a * g, zorder=z, lw=0)
        ax.plot(np.append(X, X[0]), np.append(Y, Y[0]), color='#4d6a8f', lw=1.5, alpha=a * g, zorder=z + 0.01)
        X, Y = st([-EXT, EXT], [off, off])
        ax.plot(X, Y, color=YELLOW, lw=2, alpha=0.8 * a * g, zorder=z + 0.02)
        X, Y = st(H1[:, 0], H1[:, 1] + off)
        ax.fill(X, Y, color=RED, alpha=0.55 * a * g, zorder=z + 0.03, lw=0)
        ax.plot(X, Y, color=RED, lw=2.5, alpha=a * g, zorder=z + 0.04)
        X, Y = st(H0[:, 0], H0[:, 1] + off)
        ax.fill(X, Y, color=mix(TEAL, BG, 0.55), alpha=a * g, zorder=z + 0.05, lw=0)
        ax.plot(X, Y, color=TEAL, lw=2.5, alpha=a * g, zorder=z + 0.06)
    column(ax, n, a, unit=min(0.42, 5.9 / max(n, 1)), limit=11)
    for i in range(5):
        entry(ax, 0.8, 7.75 - 0.52 * i, i, n, a, w=3.9)
    txt(ax, 0.8, 8.3, 'every entry, to more and more digits', a, size=22, color=WHITE, slide=0)
    txt(ax, 0.6, 0.95, 'schematic', a, size=18, color=DIM, slide=0)


DEEP = np.random.default_rng(7).integers(0, 10, size=(5, 40))
DEEP[:, 0] = [int(x) for x in LIST]


def entry(ax, x, y, i, n, a, w=5.0, c0=0.5):
    """Entry i of the list, known to n digits: a row of tiles in its colour."""
    m = int(math.ceil(n))
    c = min(c0, w / max(n, 1))
    for k in range(m):
        f = min(1.0, n - k)
        ax.add_patch(mp.Rectangle((x + k * c, y - 0.21), 0.92 * c, 0.42, fc=LCOL[i], ec='none', alpha=a * f * (1.0 if k == 0 else 0.62), zorder=8))
        if c > 0.24:
            ax.text(x + (k + 0.46) * c, y - 0.01, str(DEEP[i, k]), fontsize=18 if c > 0.4 else 13, color=BG, ha='center', va='center', alpha=a * f, zorder=8.1)


CX, CY = 13.6, 1.3                                                         # foot of the price column


def column(ax, n, a, unit, limit=None, color=RED):
    """The price: one block for each digit."""
    m = int(n)
    for k in range(m + 1):
        h = unit * min(1.0, n - k)
        if h > 0:
            ax.add_patch(mp.Rectangle((CX - 0.55, CY + unit * k), 1.1, h, fc=color, ec=BG, lw=min(2, 8 * unit), alpha=0.9 * a, zorder=4))
    ax.plot([CX - 0.9, CX + 0.9], [CY, CY], color=GREY, lw=2.5, alpha=a, zorder=5)
    txt(ax, CX, CY - 0.4, 'price per entry', a, size=22, color=RED, ha='center', slide=0)
    if limit:
        y = CY + unit * limit
        ax.plot([CX - 1.5, CX + 1.5], [y, y], color=WHITE, lw=2, ls=(0, (4, 3)), alpha=a, zorder=6)
        txt(ax, CX - 1.6, y, 'any limit', a, size=22, color=WHITE, ha='right', slide=0)


KB = 0.61                                                                 # height of a block per unit of log


def draw_primes(ax, t, B):
    """Beat 5: a number below 100 divisible by 8, 9 and 5 is zero; then the same beam for a tensor."""
    a = B.q(5, 0.0, 0.8) * (1 - B.q(6, -0.2, 0.7))
    if a <= 0:
        return
    u, L = B.u(5), B.e(5) - B.s(5)
    sw = ease((u - 0.55 * L) / 0.7)                                        # from numbers to tensors
    left, w = [], 0.0
    for k, (h, lab) in enumerate([(3 * math.log(2), r'$2^3$'), (2 * math.log(3), r'$3^2$'), (math.log(5), r'$5$')]):
        f1 = ease((u - 0.14 * L - 0.55 * k) / 0.5) * (1 - ease((u - 0.53 * L) / 0.5))
        f2 = ease((u - 0.62 * L - 0.40 * k) / 0.5)
        f = max(f1, f2)
        w += h * f
        left.append((KB * h, lab, BLUE, f))
    size = math.log(100)
    zero = ease((u - 0.42 * L) / 0.5) * (1 - sw)
    cheap = ease((u - 0.80 * L) / 0.8)
    th = math.atan(0.075 * (w - size * (1 - 0.7 * zero)))
    l, r = beam(ax, 8, 2.55, 8.4, left, [(KB * size * (1 - 0.94 * zero), '', GOLD, 1.0)], th, a)
    s1, s2 = ease(1 - 2 * sw), ease(2 * sw - 1)
    txt(ax, 3.8, 7.6, 'divisible by', a * s1, size=26, color=BLUE, ha='center', slide=0)
    txt(ax, 12.2, 7.6, 'a number below 100', a * s1, size=26, color=GOLD, ha='center', slide=0)
    txt(ax, r[0], r[1] + 0.65, '0', a * zero, size=60, color=GOLD, ha='center')
    txt(ax, 3.8, 7.6, 'cheap, up to multiples of', a * s2, size=26, color=BLUE, ha='center', slide=0)
    txt(ax, 12.2, 7.6, 'its size', a * s2, size=26, color=GOLD, ha='center', slide=0)
    if sw > 0:                                                             # the tensor in the middle: its price falls when the beam tips
        H = closed(hull(PTS)) * 0.62
        c = np.array([8.0, 5.7])
        q = lerp(1.0, 0.16, cheap)
        glow(ax, *(H * q + c).T, TEAL, a * sw, lw=4, r=2, zorder=5)
        ax.fill(*(H * q + c).T, color=TEAL, alpha=0.15 * a * sw)
        if cheap > 0:
            ax.plot(*(H + c).T, color=TEAL, lw=1.6, ls=(0, (3, 3)), alpha=0.5 * a * cheap)
        for P in PTS * 0.62 * q + c:
            ax.plot(*P, 'o', color=GOLD, ms=8, alpha=a * sw, zorder=6)
        txt(ax, 8, 4.45, 'cheap', a * cheap, size=30, color=TEAL, ha='center')


def draw_ceiling(ax, t, B):
    """Beats 6 and 7: the primes of a stretch against the size of the list; a zero leaves the line; the ceiling; and the contradiction."""
    a = B.q(6, 0.0, 0.8) * (1 - B.q(8, -0.2, 0.7))
    if a <= 0:
        return
    u, L = B.u(6), B.e(6) - B.s(6)
    v, L7 = B.u(7), B.e(7) - B.s(7)
    undo = ease((v - 0.66 * L7) / 0.9)                                     # the zero goes back to the line
    off = ease((u - 0.38 * L) / 1.2) * (1 - undo)
    # the line and its zeros
    zx = 1.75
    ax.plot([zx, zx], [4.9, 8.1], color=YELLOW, lw=3, alpha=a, zorder=3)
    for y in (5.2, 5.85, 7.05, 7.7):
        glowdot(ax, zx, y, WHITE, a, ms=8)
    for sg in (-1, 1):
        glowdot(ax, zx + sg * 0.75 * off, 6.45, mix(WHITE, RED, off), a, ms=11)
    # the primes in a stretch
    ps = primes_upto(400)
    ps = ps[(ps > 200) & (ps < 330)].astype(float)
    x0, x1, y0 = 3.6, 11.0, 6.3
    xs = x0 + (ps - 200) / 130 * (x1 - x0)
    ax.plot([x0 - 0.2, x1 + 0.2], [y0, y0], color=GREY, lw=2, alpha=a)
    for x in xs:
        ax.plot([x, x], [y0, y0 + 0.8], color=BLUE, lw=3.4, alpha=a, zorder=4)
    ex = np.linspace(6.35, 8.15, 9)
    for x in ex:
        ax.plot([x, x], [y0, y0 + 1.15 * off], color=RED, lw=3.4, alpha=a * min(1, 3 * off), zorder=4.2)
    txt(ax, (x0 + x1) / 2, 7.85, 'too many primes' if off > 0.02 else 'the primes in a stretch', a * (off if off > 0.02 else 1 - ease((u - 0.33 * L) / 0.5)),
        size=24, color=RED if off > 0.02 else BLUE, ha='center', slide=0)
    # they balance the size of the list; the extra ones tip it
    m = len(ps)
    hb = 2.1
    lay = [ease((u - 0.07 * L - 0.035 * k) / 0.5) for k in range(m)]
    r = ease((u - 0.56 * L) / 0.7) * (1 - undo)
    filled = sum(lay) / m
    th = lerp(-0.13, 0.0, filled) + 0.15 * ease((u - 0.62 * L) / 1.1) * (1 - undo)
    stack = [(hb / m * f, '', BLUE, f) for f in lay] + [(0.55 * r, '', RED, r)]
    bl, br = beam_fine(ax, 7.0, 2.0, 6.2, stack, hb, th, a)
    for k, x in enumerate(xs):                                             # each prime drops onto the beam
        f = lay[k]
        if 0 < f < 1:
            ax.plot([lerp(x, bl[0] - 0.5, f), lerp(x, bl[0] + 0.5, f)], [lerp(y0, bl[1], f)] * 2, color=BLUE, lw=3, alpha=0.7 * a, zorder=6)
    entry(ax, br[0] - 1.45, br[1] + 0.40, 0, 6, a, c0=0.48)
    txt(ax, 7.0 + 3.1, 0.92, 'the size of one entry', a, size=22, color=GOLD, ha='center', slide=0)
    # the price in the plane, and the ceiling
    n = keyed(t, [(B.s(6), 9.0), (B.s(7), 11.0), (B.s(7) + 0.26 * L7, 14.6), (B.s(7) + 0.64 * L7, 14.6), (B.e(7) + 0.3, 21.0)])
    unit = 0.30
    clash = ease((v - 0.22 * L7) / 0.5) * (1 - undo)
    column(ax, n, a, unit)
    yc = CY + unit * 13.0
    c = ease((u - 0.76 * L) / 0.8) * (1 - undo)
    ax.plot([CX - 1.7, CX + 1.7], [yc + 1.2 * (1 - c)] * 2, color=BLUE, lw=6, alpha=a * c, zorder=7)
    txt(ax, CX, yc + 1.2 * (1 - c) + (1.05 if clash > 0 else 0.42) + 0.0, 'the ceiling', a * c, size=24, color=BLUE, ha='center', slide=0, zorder=8)
    if clash > 0:
        pulse = 0.55 + 0.45 * math.sin(9 * v)
        ax.add_patch(mp.Rectangle((CX - 0.8, yc - 0.12), 1.6, 0.72, fc='none', ec=WHITE, lw=4, alpha=a * clash * pulse, zorder=9))
    txt(ax, 0.6, 0.95, 'schematic', a, size=18, color=DIM, slide=0)


def beam_fine(ax, cx, cy, W, stack, size, th, a):
    """The seesaw with a stack of many thin layers on the left and one block on the right."""
    return beam(ax, cx, cy, W, stack, [(size, '', GOLD, 1.0)], th, a)


# ----------------------------------------------------------------------------------------------------------------- abc: the marked copy

def draw_abc(ax, t, B):
    """Beat 8: a pile of copies, one of them marked; a fixed fee against a cost that grows with the pile."""
    a = B.q(8, 0.0, 0.8) * (1 - B.q(9, -0.2, 0.7))
    if a <= 0:
        return
    u, L = B.u(8), B.e(8) - B.s(8)
    # the triple, whose primes repeat
    f = ease((u - 0.03 * L) / 1.0)
    txt(ax, 3.2, 7.95, r'$2+3^{10}\cdot 109=23^{5}$', a * f, size=28, color=WHITE, ha='center', slide=0)
    txt(ax, 5.5, 7.95, 'a real one: they do exist', a * f, size=21, color=GREY, slide=0)
    for lab, n, x in (('3', 10, 2.9), ('23', 5, 5.9)):
        for k in range(n):
            g = ease(ease((u - 0.08 * L) / 1.2) * n - k)
            X, Y = x + (k % 5 - 2) * 0.5, 7.2 - 0.5 * (k // 5)
            ax.add_patch(mp.Rectangle((X - 0.22, Y - 0.22), 0.44, 0.44, fc=BLUE if k == 0 else RED, ec='none', alpha=a * g, zorder=4))
            ax.text(X, Y, lab, fontsize=15, color=BG, ha='center', va='center', alpha=a * g, zorder=5)
    # the pile doubles
    p = keyed(u, [(0.26 * L, 2.0), (0.97 * L, 8.0)])
    e = int(p + 1e-6)
    m = 2 ** e
    cols = 2 ** ((e + 1) // 2)
    rows = m // cols
    x0, y0, w, h = 0.9, 0.95, 5.6, 4.9
    c = min(w / cols, h / rows)
    ox, oy = x0 + (w - cols * c) / 2, y0 + (h - rows * c) / 2
    mk = (5 * m) // 8
    on = ease((u - 0.19 * L) / 0.7)
    q, col = [], []
    for k in range(m):
        X, Y = ox + (k % cols) * c, oy + (k // cols) * c
        q.append([(X + .08 * c, Y + .08 * c), (X + .92 * c, Y + .08 * c), (X + .92 * c, Y + .92 * c), (X + .08 * c, Y + .92 * c)])
        col.append(np.append(rgb(GOLD if k == mk else '#33415c'), a * on))
    ax.add_collection(PolyCollection(q, facecolors=col, edgecolors='none', zorder=3))
    M = np.array([ox + (mk % cols + 0.5) * c, oy + (mk // cols + 0.5) * c])
    # its place, known at three corners: a band around them
    tri = np.array([[8.1, 2.2], [9.0, 5.7], [10.9, 3.2]])
    g = ease((u - 0.52 * L) / 0.9)
    if g > 0:
        T = closed(tri)
        glow(ax, *partial(T[:, 0], T[:, 1], g), TEAL, a, lw=5, r=2, zorder=5)
        ax.fill(*tri.T, color=TEAL, alpha=0.12 * a * g)
        ax.plot([M[0], tri[0, 0]], [M[1], tri[0, 1]], color=GOLD, lw=2, ls=(0, (4, 3)), alpha=0.8 * a * g, zorder=4)
        for z in tri:
            ax.add_patch(mp.Circle(z, 0.36, fc='#1a2233', ec=GOLD, lw=2.4, alpha=a * g, zorder=8))
            ax.text(z[0], z[1] - 0.02, str(mk + 1), fontsize=19, color=GOLD, ha='center', va='center_baseline', alpha=a * g, zorder=9)
        txt(ax, 9.45, 6.55, 'which copy?', a * g, size=24, color=GOLD, ha='center', slide=0)
    # a fixed fee against width times the log of the pile
    y0, unit = 1.35, 0.72
    fee = 3.4 * unit
    fo = ease((u - 0.36 * L) / 0.7)
    for x, hh, cc, lab, al in ((12.7, fee, RED, 'the fee', fo), (14.5, p * unit * 0.86, TEAL, 'the plane', g)):
        ax.add_patch(mp.Rectangle((x - 0.45, y0), 0.9, hh, fc=cc, ec='none', alpha=0.9 * a * al, zorder=4))
        txt(ax, x, y0 - 0.42, lab, a * al, size=22, color=cc, ha='center', slide=0)
    ax.plot([11.9, 15.3], [y0, y0], color=GREY, lw=2.5, alpha=a * fo)
    ax.plot([12.25, 15.2], [y0 + fee] * 2, color=RED, lw=2, ls=(0, (4, 3)), alpha=a * g, zorder=5)
    txt(ax, 15.3, 8.2, 'schematic', a, size=18, color=DIM, ha='right', slide=0)


def draw_one(ax, t, B):
    a = B.q(9, 0.5, 0.8)
    if a <= 0:
        return
    u, L = B.u(9), B.e(9) - B.s(9)
    C = np.array([8.0, 4.4])
    k = 1.35
    P = PTS * k
    H = closed(hull(P)) + C
    glow(ax, *H.T, TEAL, a, lw=5, r=3, zorder=4)
    ax.fill(*H.T, color=TEAL, alpha=0.10 * a)
    dots(ax, P + C, a, 'acbd'[int(t / 0.9) % 4])
    for lab, y, side, t0 in (('Riemann', 6.6, -1, 0.10), ('abc', 4.4, -1, 0.16), ('e and π', 2.2, -1, 0.42)):
        f = ease((u - t0 * L) / 1.1)
        x1 = C[0] - 2.75
        x0 = 3.1
        s = np.linspace(0, 1, 60)
        X = x0 + (x1 - x0) * s
        Y = y + (C[1] - y) * ease(s)
        ax.plot(*partial(X, Y, f), color=TEAL, lw=3, alpha=0.9 * a * min(1, 3 * f), zorder=3)
        txt(ax, x0 - 0.2, y, lab, a * min(1, 2 * f), size=28, color=WHITE, ha='right', slide=0)
    # a second band, drawn by another hand, comes to rest on the first
    g = ease((u - 0.72 * L) / 0.8)
    m = ease((u - 0.80 * L) / 1.7)
    off = np.array([4.6 * (1 - m), 0.7 * math.sin(math.pi * (1 - m))])
    ax.plot(*(H + off).T, color=PURPLE, lw=5, ls=(0, (2.2, 1.2)) if m > 0.98 else '-', alpha=a * g, zorder=5)
    txt(ax, C[0] + 4.6, 7.4, 'another proof', a * g * (1 - m), size=26, color=PURPLE, ha='center', slide=0)


def draw(fig, t, B):
    ax = world(fig)
    draw_reach(ax, t, B)
    draw_mirror(ax, t, B)
    draw_toll(ax, t, B)
    draw_primes(ax, t, B)
    draw_ceiling(ax, t, B)
    draw_abc(ax, t, B)
    draw_one(ax, t, B)
    heading(ax, TITLE, B.a(0, 0.8) * (1 - B.q(1, -0.4, 0.8)))
