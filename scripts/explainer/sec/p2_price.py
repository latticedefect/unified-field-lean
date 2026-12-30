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
- the copies above are in the old order and cannot be matched with the new one: `baseView` gives the points of K1 the list alone and the points of S the shuffle
  alone; the order drawn moves every entry, so that no place agrees -> an example (`SHUF`); the framed outlines at the new point are the list asked for, not held
- two copies of the plane glued along S -> `Pages` (Mirror/Pages.lean); the shuffled copy is priced on the second page -> `Twist.double`,
  `Twist.statement` (Mirror/TwistMain.lean), `sites` in Mirror/Bound.lean
- the true price is at least the price of a fitted one in which the two copies of the point (0, 1) are 2 apart, the most the axis allows ->
  `unfold_pages : UnfoldPages` (Mirror/FitUnfoldProof.lean); used in `lower`, Mirror/Bound.lean
- once they are 2 apart the two upper halves form one flat strip, the second reflected in the axis -> `strip_chart` (Mirror/Strip.lean); so the
  new point sits at (-1, -1) -> `reflected`, `mixed_le` (Mirror/Cross.lean)
- the extra cost per entry of the list is at least (the integral of P1 - P0 over the cone 0 < P0 < P1, minus 5/T) times log q ->
  `mirrorBound` (Mirror/Main.lean); the integral is (sqrt 2 - 1)/2 = 0.207 (computed). The band on screen, before and after, is computed:
  4.225 and 4.778 for the holdings drawn. The coloured chips are the list where it is held or shown, the small crossing strands the shuffle
  where it is known; the red wires that break are the picture of `S` being the only place that knows it
- the swinging sheets in three dimensions -> schematic drawing of the end state, which is exact; three half-planes on one axis
- the toll is per entry, for lists long enough (`n` eventually) -> `MirrorBound`, Mirror/Spec.lean:36
- the price that grows is the price per entry (`gain` divides by the number of entries, ERH/Comparison/Gain.lean:62), as each entry is read to
  more digits; a longer list changes nothing. Every digit pays again -> the pulse uses the mirror for each digit (`digits`, ERH/Resonance/Integration/Digits.lean:224), and the gain
  telescopes: `quota` rises by a fixed amount per digit, less shrinking losses (ERH/DigitSum/Invariant.lean:34), `Attainable.step` (DigitSum/Successor.lean)
- no limit -> `gainLowerBound : GainLowerBound` (ERH/Comparison/UnboundedGain.lean, Gain.lean)
- "primes can set a limit": only when there are too many of them, as beat 6 says; without a zero off the line there is no ceiling, so not "the primes set a limit"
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
- the triples that run past are the coprime a + b = c up to 700 with c above the product of their primes, computed; the fixed margin of the proof
  is a stronger condition, on an endless list
- their saving lets one marked copy hide among m copies for a fee that does not depend on m -> `MarkedBound`, `markingCost` (ABC/Cost/
  MarkedSpec.lean), through `Menu`; for every m up to a size (`Scale.mstar`) that is fixed before the triples are chosen: hence "as big as you need", not "however big"; the plane charges for its position, known at three corners A, M, T, their width times log m -> `focus`,
  `Activation` (ABC/Cost/FocusSpec.lean), `Final.mismatch` (FinalNumbers.lean); together `price_jump`, `no_transport` (ABC/Cost/Main.lean). The
  cost of looking (`dist A T * log m` and the test's error, FocusSpec.lean) grows with the pile too, but more slowly than the plane's charge. The heights of the bars are schematic; the triple shown, 2 + 3^10 * 109 = 23^5, is real
- Riemann and abc call on one existence theorem for the price -> `Price.Height.exists_price`, `HeightPrice.exists_price`, both through
  `heightObstruction` (ERH/Price/TensorHeight.lean:47); the flat prices were set up for e and pi -> comment in Tr/Tensor/Flat/Defs.lean. The proofs
  about e and pi are not on disk, only their statements and this shared price
Left out: the fan of angular sectors that splits a value (ERH/Reflection/Fan), the pulse that makes the shuffle out of multiplications
(ERH/Resonance), the cone of directions that is read (ERH/Comparison/Aperture.lean). The proof runs over every number field and a class of primes, not only
over the rationals.
Changed from the last cut: "the price balances at every place" is an inequality (`ColdPrice.ProductFormulaAt`), and "Riemann, abc and
transcendence are one call" now shows what the call is for: the mirror and the ceiling are new, the list of three laws has moved to the next section.
Changed 27 December (script edit; this was the chapter nobody could follow by ear): beats 1 to 5 and 8 in plainer words, and their pictures with them. The entries of the
list are seen to change places; who is told and who is not is written beside the line; the old order and the new are held against each other; every digit's toll is carried
from its sheet to the price; one marked copy keeps its place while the pile grows round it, and the plane's charge passes first the fee, then the cost of looking.
Refined: "reach" is explained while the edge turns; the copies of the list and of the shuffle are seen going to their points; the marked copy's place
is said the way it is drawn (three corners must agree on it); every timing hangs on a word.
"""
from engine import cue as word_at
from kit import *
from sec.p2_tensor import Stage

TITLE = 'What agreement costs'
BEATS = [
    ("So in the flat price, a wire costs its length. A cluster that must agree costs its average reach, on the same scale. Turn a straight edge "
     "all the way round it: how far out it stands is the reach, and the edges wrap it like a rubber band. A point inside costs nothing more.", 0.3),
    ("Now the trick that proves Riemann. Take a long list of numbers, and hold a copy at each of these points, above a line. Now shuffle it, and tell "
     "only the points below the line how. Then ask to see the shuffled list at one more point, here, inside the band.", 0.4),
    ("Inside the band, it ought to be free. But the copies above are in the old order, and nothing up there can match them with the new one. "
     "So for the price, the new point lies on a second sheet, joined to the first only where the shuffle is known.", 0.3),
    ("Swing that sheet as far open as it goes. The true price is at least what you'd pay then. Its upper half lies flat, as a mirror image, "
     "and the point that looked free is on the far side. The band has to stretch.", 0.9),
    ("That stretch is a toll on every entry of the list. Read each entry to more digits, and every new digit pays the toll again. "
     "So the price per entry climbs past any limit.", 0.8),
    ("But primes can set a limit. A whole number divisible by more than its size can only be zero. With the right price, tables obey the same rule, "
     "with cheap in place of zero.", 0.4),
    "Normally, the primes in a stretch just balance the size of one entry. A zero off the line would, again and again, crowd a few more "
    "into a stretch. The beam tips, and the price per entry gets a ceiling.",
    ("A ceiling from the primes, no limit in the plane. Both can't hold. So there is no such zero.", 0.8),
    ("An endless supply of bad abc triples, bad by a fixed margin, breaks the same way. Far enough out, they'd let you hide one marked copy in a pile, "
     "as big as you need, for one fixed fee. But three corners must agree on where it sits, and what the plane charges for that grows with the pile. "
     "In the end it passes the fee, and the cost of looking.", 0.5),
    ("One price, under Riemann, under abc, under questions about e and pi. And a second proof arrives at the same charge.", 0.3),
]

PTS = np.array([[-1.6, -0.6], [-0.4, 1.4], [1.3, 1.0], [1.7, -0.7], [0.2, -1.5], [-0.9, 0.3], [0.6, 0.2]])
PT2 = np.array([[-1.0, -0.9], [-0.7, 0.8], [0.9, 1.1], [1.1, -0.5], [0.1, 0.1]])


def cue(B, i, frag):
    """The moment the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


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


def dots(ax, P, a, letter=None, color=GOLD, fs=22, r=0.27, zorder=7):
    for x, y in P:
        ax.add_patch(mp.Circle((x, y), r, fc='#1a2233', ec=color, lw=2, alpha=min(1, a), zorder=zorder))
        if letter:
            ax.text(x, y - 0.01, letter, fontsize=fs, color=color, ha='center', va='center_baseline', alpha=min(1, a), zorder=zorder + 0.1)


# ---------------------------------------------------------------------------------------------------------------------- the reach

def draw_reach(ax, t, B):
    """Beat 0: the plane of the last section turns to face us with one of its wires; then a cluster, a straight edge pushed against it, and its band."""
    a = 1 - B.q(1, -0.2, 0.7)
    if a <= 0:
        return
    t_len, t_clu, t_push = cue(B, 0, 'costs its length') - 0.1, cue(B, 0, 'A cluster') - 0.1, cue(B, 0, 'on the same scale') - 0.4
    t_turn, t_far = cue(B, 0, 'Turn a') + 0.5, cue(B, 0, 'how far out') - 0.1
    t_wrap, t_in = cue(B, 0, 'wrap it') - 0.1, cue(B, 0, 'A point inside') - 0.1
    t_avg = t_wrap - 0.4
    k = 1.45
    C = np.array([4.6, 4.4])
    P = PTS * k
    let = 'acbd'[int(t / 0.9) % 4]
    face = ease((t - 0.6) / 1.5)
    if face < 1:
        st = Stage(tilt=1.0 * (1 - face), yaw=0.2 * (1 - face), cx=lerp(8, C[0], face), cy=lerp(4.2, C[1], face), sc=1.15, persp=0.03 * (1 - face))
        st.grid(ax, a * (1 - face), half=10, step=0.72, reach=10, color='#2f6f66', lw=1.3)
    sweep = 2 * math.pi * ease((t - t_turn) / (t_avg + 0.5 - t_turn))
    lev = at(t, t_wrap + 0.4, 0.9)
    done = at(t, t_wrap, 1.0)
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
    glow(ax, *partial(H[:, 0], H[:, 1], done), TEAL, a * min(1, 5 * done), lw=5, r=2, zorder=5)
    ax.fill(H[:, 0], H[:, 1], color=TEAL, alpha=0.12 * a * done, zorder=1)
    # first a wire: two points, and its length; then the other points join them
    k0 = at(t, t_clu, 0.7)
    ends = P[[0, 2]] + C
    if face < 1:
        X, Y = st([-2.16, 2.16], [-2.16, 2.16])
        ends = lerp(np.column_stack([X, Y]), ends, face)
    dots(ax, ends, a, let)
    dots(ax, np.delete(P, [0, 2], 0) + C, a * k0, let)
    w = a * (1 - k0)
    if w > 0:
        q0, q1 = ends
        glow(ax, [q0[0], q1[0]], [q0[1], q1[1]], GOLD, w, lw=5, r=2, zorder=4)
        ax.plot([9.6, 9.6 + float(np.hypot(*(P[2] - P[0]))) * ease((t - t_len) / 0.9)], [4.4, 4.4], color=TEAL, lw=14, alpha=w * at(t, t_len, 0.3), solid_capstyle='butt')
        txt(ax, 9.6, 5.0, 'its length: the price', w * at(t, t_len + 0.1, 0.4), size=28, color=TEAL, slide=0)
    # a point inside the band changes nothing
    ins = at(t, t_in, 0.5)
    if ins > 0:
        dots(ax, np.array([[-0.35, -0.55]]) * k + C, a * ins, let, color=PURPLE)
        ax.add_patch(mp.Circle(np.array([-0.35, -0.55]) * k + C, 0.3 + 0.9 * at(t, t_in, 1.0), fill=False, ec=PURPLE, lw=3, alpha=a * (1 - at(t, t_in, 1.0)), zorder=6))
        txt(ax, 12.4, 1.2, 'one more point inside: no change', a * ins, size=24, color=PURPLE, ha='center')
    push = ease((t - t_push) / max(0.8, t_turn - t_push))
    on = at(t, t_push, 0.4) * (1 - at(t, t_wrap - 0.1, 0.5)) * a
    th = sweep
    hh = float(reach(P, th)[0])
    e = np.array([math.cos(th), math.sin(th)])
    n = np.array([-e[1], e[0]])
    f = C + (hh + 1.6 * (1 - push)) * e
    if on > 0:
        ax.plot(*zip(f - 2.9 * n, f + 2.9 * n), color=WHITE, lw=4.5, alpha=on, zorder=6, solid_capstyle='round')
        r = at(t, t_far, 0.5)
        if r > 0:
            arrow(ax, *C, *(C + hh * r * e), on * min(1, 3 * r), color=YELLOW, lw=3.4, head=22, zorder=6)
    ax.plot(*C, '+', color=YELLOW, ms=12, mew=2, alpha=a * at(t, t_push, 0.5), zorder=6)
    # the reach, direction by direction, and its average
    ga = at(t, t_far, 0.4) * a
    x0, x1, y0, ky = 9.6, 15.2, 2.5, 1.15
    x = np.linspace(0, 2 * math.pi, 241)
    r = reach(P, x)
    av = band_length(hull(P)) / (2 * math.pi)                              # Cauchy: the mean of the reach is the band over 2 pi
    m = x <= sweep + 1e-9
    X = x0 + (x1 - x0) * x / (2 * math.pi)
    Y = y0 + ky * lerp(r, av, lev)
    ax.plot([x0, x1], [y0, y0], color=GREY, lw=1.6, alpha=ga)
    if m.sum() > 1:
        ax.fill_between(X[m], y0, Y[m], color=TEAL, alpha=0.42 * ga, lw=0, zorder=2)
        glow(ax, X[m], Y[m], TEAL, ga, lw=3, r=2)
    if on > 0:
        xx = x0 + (x1 - x0) * th / (2 * math.pi)
        ax.plot([xx, xx], [y0, y0 + ky * hh], color=YELLOW, lw=4, alpha=on * at(t, t_far + 0.2, 0.5) * (1 - lev), zorder=6)
    txt(ax, (x0 + x1) / 2, y0 - 0.5, 'direction', ga, size=22, color=GREY, ha='center', slide=0)
    txt(ax, x0, 6.0, 'reach', ga * (1 - ease(2.5 * lev)), size=26, color=YELLOW, slide=0)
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
SHUF = [2, 3, 4, 1, 0]                                                     # entry i goes to place SHUF[i]; no entry keeps its place
ORDER = [SHUF.index(k) for k in range(5)]                                  # the new order: which entry stands in place k
EXT = 2.75                                                                 # half the width of a sheet


def strip(ax, x, y, order, a, c=0.58, fs=22, zorder=8, border=None):
    """The list as a row of tiles; order[k] = which entry stands in place k."""
    if a <= 0:
        return
    for k, i in enumerate(order):
        ax.add_patch(mp.Rectangle((x + k * c, y - c / 2), 0.92 * c, 0.92 * c, fc=LCOL[i], ec='none', alpha=min(1, a), zorder=zorder))
        ax.text(x + (k + 0.46) * c, y - 0.04 * c, LIST[i], fontsize=fs, color=BG, ha='center', va='center', alpha=min(1, a), zorder=zorder + 0.1)


LX = 11.5                                                                  # left end of the list beside the plane


def chips(ax, x, y, c, order, a, zorder=8.2, frame=None, empty=0.0):
    """The list in small: five coloured chips in a row, in a frame if it has a colour; `empty`: how far they are only outlines (asked for, not held)."""
    if a <= 0:
        return
    for k, i in enumerate(order):
        ax.add_patch(mp.Rectangle((x + k * c, y - c / 2), 0.88 * c, 0.88 * c, fc=mix(LCOL[i], BG, 0.80 * empty), ec=LCOL[i], lw=1.6, alpha=min(1, a), zorder=zorder))
    if frame:
        ax.add_patch(mp.Rectangle((x - 0.07, y - c / 2 - 0.07), 5 * c + 0.10, 0.88 * c + 0.14, fc=BG, ec=frame, lw=2.2, alpha=min(1, a), zorder=zorder - 0.1))


def knit(ax, x, y, w, a, zorder=8.2):
    """The shuffle in small: its crossing strands, w wide, about (x, y)."""
    if a <= 0:
        return
    s = np.linspace(0, 1, 16)
    for i in range(5):
        ax.plot(x + ((i + (SHUF[i] - i) * ease(s)) / 4 - 0.5) * w, y + (0.5 - s) * 0.8 * w, color=LCOL[i], lw=2.2, alpha=min(1, a), zorder=zorder)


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


def bump(t, t0, d):
    """A swell that comes and goes in d seconds."""
    return math.sin(math.pi * min(1.0, max(0.0, (t - t0) / d)))


def draw_mirror(ax, t, B):
    """Beats 1 to 3: the copies, the shuffle, who is told; the second sheet; and its unfolding."""
    a = B.q(1, 0.0, 0.8) * (1 - B.q(4, -0.2, 0.7))
    if a <= 0:
        return
    t_list, t_copy, t_line, t_shuf, t_tell, t_low = [cue(B, 1, w) - 0.15 for w in ('a long list', 'hold a copy', 'above a line', 'shuffle it', 'tell only', 'points below')]
    t_ask, t_one, t_here, t_in = [cue(B, 1, w) - 0.15 for w in ('ask to see', 'one more point', 'here, inside', 'inside the band')]
    t_free, t_old, t_no, t_tilt, t_two, t_join = [cue(B, 2, w) - 0.15 for w in ('it ought', 'But the copies', 'nothing up there', 'So for the price', 'a second sheet', 'joined to')]
    t_open, t_true, t_flat, t_mir, t_str = [cue(B, 3, w) - 0.15 for w in ('Swing that', 'The true price', 'Its upper half', 'as a mirror', 'The band has')]
    ti = at(t, t_tilt, 1.6)                                                # from straight above to a slant
    swing = ease((t - t_open - 0.2) / (t_flat + 0.2 - t_open))
    phi = 0.62 * at(t, t_two + 0.1, 1.5) + (math.pi - 0.62) * swing
    psi = 1.35 * swing
    back = 0.55 * at(t, t_flat - 0.2, 1.4)                             # then rise a little, to see the flat strip
    st = Stage(tilt=0.98 * ti - back, yaw=-0.30 * ti + 0.10 * ti * math.sin(0.25 * t), cx=lerp(4.5, 7.2, ti), cy=lerp(4.35, 4.0, ti) + 1.45 * back,
               sc=lerp(1.32, 1.62, ti) - 0.55 * back, persp=0.045 * ti)

    def up(x, y):
        return x, y * math.cos(phi), y * math.sin(phi)

    def low(x, y):
        return x, y * math.cos(psi), y * math.sin(psi)

    on = B.q(1, 0.0, 0.8)
    two = at(t, t_two, 0.7)                                     # the second sheet is there
    hang = 1 - 0.80 * ease((phi - 1.6) / 1.2)
    told = at(t, t_low, 0.7) * (1 - ti)                         # below the line it lights up: they have been told
    sheet(ax, st, low, -2.0, 0.0, GOLD, a * on * hang, fill=0.10 + 0.10 * two + 0.12 * told, zorder=1.0, lines=0.30)
    sheet(ax, st, flat3, 0.0, 2.6, '#4d6a8f', a * on, fill=0.22, zorder=1.4)
    sheet(ax, st, up, 0.0, 2.6, PURPLE, a * two, fill=0.30, zorder=3.0, lines=0.7)
    X, Y = st([-EXT, lerp(-EXT, EXT, at(t, B.s(1) + 0.3, 1.4))], [0, 0])
    glow(ax, X, Y, YELLOW, a * on, lw=3.5 + 3.5 * bump(t, t_line, 1.1), r=2, zorder=3.4)

    def P3(p, f):
        x, y = st(*f(*p))
        return float(x), float(y)

    # the band around the holdings; once the second sheet lies flat it reaches for the mirrored point
    gr = at(t, t_str, 1.6)
    H0 = hull(HOLD)
    near = np.array([-0.95, 0.17])                                         # the place of the band nearest the mirrored point
    H1 = hull(np.vstack([HOLD, lerp(near, MIRRORED, gr)])) if gr > 0 else H0
    b = at(t, t_line + 0.3, 0.9)
    c = closed(H1)
    x, y = st(c[:, 0], c[:, 1])
    glow(ax, x, y, TEAL, a * b, lw=4.5 + 3.5 * bump(t, t_in, 1.2) + 2.5 * bump(t, t_str, 1.6), r=2, zorder=3.6)
    ax.fill(x, y, color=TEAL, alpha=(0.16 + 0.16 * bump(t, t_in, 1.2)) * a * b, zorder=1.6 if gr == 0 else 3.5, lw=0)
    if gr > 0:                                                             # the part it had to add
        c = closed(H0)
        x, y = st(c[:, 0], c[:, 1])
        ax.plot(x, y, color=TEAL, lw=1.8, ls=(0, (3, 3)), alpha=a * gr, zorder=3.7)
    pa = a * (1 - at(t, t_tilt, 0.7))                                      # what is beside the plane, and the copies, while it faces us
    x0, c = LX, 0.72
    span = max(0.6, t_line - t_copy)
    for k, p in enumerate(HOLD):
        x, y = P3(p, flat3)
        tk = t_copy - 0.1 + 0.8 * span * k / 5
        glowdot(ax, x, y, GOLD, a * at(t, B.s(1) + 0.9 + 0.35 * k, 0.4), ms=13 + 6 * bump(t, cue(B, 1, 'these points') - 0.2 + 0.08 * k, 0.8), zorder=6)
        held = ease((t - tk) / 0.8)                                        # each point holds its own copy of the list, in the old order
        if held > 0 and pa > 0:
            z = lerp(np.array([x0, 7.0]), np.array([x, y]) + ([-0.40, 0.46] if k == 0 else [-0.75, 0.46]), held)
            z[1] += 0.5 * math.sin(math.pi * held) * (held < 1)
            hot = bump(t, t_old + 0.05 * k, 1.5)
            chips(ax, *z, lerp(c, 0.30, held) * (1 + 0.10 * hot), range(5), pa * min(1, 3 * held), frame=mix(GOLD, WHITE, 0.5 * hot) if held >= 1 and hot > 0.03 else None)
    tl = at(t, t_tell - 0.3, 0.5)
    for k, p in enumerate(CTRL):
        if k == 1:
            continue
        x, y = P3(p, low)
        pulse = 1 + 0.35 * two * max(0, math.sin(4 * t)) * (phi < 0.7) + 0.7 * bump(t, t_tell + 0.95 + 0.12 * k, 0.8)
        ax.plot([x], [y], 's', color=YELLOW, ms=12 * pulse, alpha=a * tl * (1 if CTRL[k, 1] == 0 else hang), mec=BG, zorder=6 if CTRL[k, 1] == 0 else 1.2 + 4 * (phi < 1.2))
    # what is asked for, and where
    nk = at(t, t_one, 0.4)
    if nk > 0:
        x, y = P3(NEW, up)
        r = (t - t_here) / 1.0
        if 0 < r < 1:
            ax.add_patch(mp.Circle((x, y), 0.25 + 0.9 * r, fill=False, ec=PURPLE, lw=4 * (1 - r) + 1, alpha=a * (1 - r), zorder=7))
        glowdot(ax, x, y, PURPLE, a * nk, ms=16, zorder=7)
        ax.plot([x], [y], 'o', ms=16, mfc=PURPLE, mec=WHITE, mew=2, alpha=a * nk, zorder=7.2)
        gh = ease((phi - 0.5) / 0.6)
        if gh > 0:                                                         # where it looked to be
            xg, yg = P3(NEW, flat3)
            ax.plot([xg], [yg], 'o', ms=15, mfc='none', mec=WHITE, mew=1.8, alpha=0.8 * a * gh, zorder=3.9)
            m = at(t, t_mir, 0.7)
            for q, X, Y in ((t - cue(B, 3, 'the point that') + 0.1, xg, yg), (t - cue(B, 3, 'the far side') + 0.1, x, y)):      # looked free here; is there
                if 0 < q < 1:
                    ax.add_patch(mp.Circle((X, Y), 0.2 + 0.8 * q, fill=False, ec=WHITE, lw=4 * (1 - q) + 1, alpha=a * (1 - q), zorder=7))
            q = ease((t - cue(B, 3, 'the point that') - 0.7) / 1.2)
            if 0 < q < 1:
                glowdot(ax, lerp(xg, x, q), lerp(yg, y, q), WHITE, a, ms=9, zorder=7.5)
            if m > 0:
                ax.plot([xg, lerp(xg, x, m)], [yg, lerp(yg, y, m)], color=WHITE, lw=2, ls=(0, (4, 3)), alpha=a * m, zorder=5.5)
                txt(ax, x - 0.4, y - 0.35, 'mirror image', a * m, size=26, color=WHITE, ha='right', slide=0, zorder=9)
    # nothing up there knows the shuffle: every wire tried from a copy breaks
    br = at(t, t_no, 0.4) * (1 - at(t, t_tilt, 0.6))
    if br > 0:
        x1, y1 = P3(NEW, up)
        for k, p in enumerate(HOLD):
            x, y = P3(p, flat3)
            f = ease((t - t_no - 0.08 * k) / 0.6)
            ax.plot([x, lerp(x, x1, 0.62 * f)], [y, lerp(y, y1, 0.62 * f)], color=RED, lw=3, ls=(0, (3, 2)), alpha=0.9 * a * br, zorder=5.8)
            if f > 0.9:
                ax.plot([lerp(x, x1, 0.70)], [lerp(y, y1, 0.70)], 'x', color=RED, ms=10, mew=3, alpha=a * br, zorder=6.8)
    if pa > 0:
        say_ = at(t, t_low + 0.1, 0.5) * (1 - at(t, t_free - 0.4, 0.5))
        txt(ax, 8.4, 6.05, 'not told', pa * say_, size=28, color=GREY, slide=0)
        txt(ax, 8.4, 3.05, 'told how', pa * say_, size=28, color=YELLOW, slide=0)
        # beside the plane: the list; its entries change places before our eyes; and what is asked for
        row, y1, y2 = at(t, t_list - 0.3, 0.5), 7.0, 2.95
        go = ease((t - t_shuf + 0.05) / 1.25)
        cmp_ = at(t, t_old - 0.1, 0.5)                                     # beat 2: the two orders held against each other
        strip(ax, x0, y1, range(5), pa * row * lerp(1.0, 0.45, go * (1 - cmp_)), c=c, fs=26)
        s = np.linspace(0, 1, 40)
        wires = pa * min(1, 5 * go) * (1 - cmp_)
        for i in range(5):
            X = x0 + (i + 0.46) * c + (SHUF[i] - i) * c * ease(s)
            Y = y1 - 0.45 - (y1 - y2 - 0.85) * s
            glow(ax, *partial(X, Y, go), LCOL[i], wires, lw=5, r=1, zorder=5 + 0.1 * i)
            if go > 0:
                x, y = x0 + (i + (SHUF[i] - i) * ease(go)) * c, lerp(y1, y2, go)
                ax.add_patch(mp.Rectangle((x, y - c / 2), 0.92 * c, 0.92 * c, fc=LCOL[i], ec=BG, lw=1.5, alpha=pa, zorder=9 + 0.1 * i))
                ax.text(x + 0.46 * c, y - 0.04 * c, LIST[i], fontsize=26, color=BG, ha='center', va='center', alpha=pa, zorder=9.05 + 0.1 * i)
        for y, ff in ((y1, row), (y2, at(t, t_shuf + 1.1, 0.4))):
            txt(ax, x0 + 5 * c + 0.08, y - 0.05, '…', pa * ff, size=28, color=GREY, slide=0)
        txt(ax, x0 + 2.5 * c, y1 + 0.75, 'the list', pa * row * (1 - at(t, t_shuf - 0.2, 0.3)), size=26, color=GOLD, ha='center', slide=0)
        txt(ax, x0 + 2.5 * c, y1 + 0.75, 'the copies above: old order', pa * cmp_, size=24, color=GOLD, ha='center', slide=0)
        txt(ax, x0 + 2.5 * c, y1 + 0.75, 'old order', pa * at(t, t_shuf + 0.2, 0.4) * (1 - at(t, t_old - 0.4, 0.3)), size=26, color=GREY, ha='center', slide=0)
        ask = at(t, t_ask, 0.5)
        txt(ax, x0 + 2.5 * c, y2 - 0.80, 'new order', pa * at(t, t_shuf + 1.1, 0.4) * (1 - at(t, t_ask - 0.3, 0.3)), size=26, color=GREY, ha='center', slide=0)
        txt(ax, x0 + 2.5 * c, y2 - 0.80, 'wanted: the new order', pa * ask, size=26, color=PURPLE, ha='center', slide=0)
        ax.add_patch(mp.Rectangle((x0 - 0.12, y2 - 0.5), 5 * c + 0.18, 0.98, fc='none', ec=PURPLE, lw=3 + 3 * bump(t, t_ask, 0.9), alpha=pa * ask, zorder=8))
        # the shuffle itself goes only to the points below
        tell = ease((t - t_tell - 0.15) / 1.0)
        if tell > 0:
            for k, p in enumerate(CTRL):
                if k != 1:
                    x, y = P3(p, low)
                    knit(ax, *lerp(np.array([x0 + 2.5 * c, 5.0]), np.array([x + (0.62 if x < 4.5 else -0.62), y - 0.42]), tell), lerp(3.0, 0.70, tell), pa * min(1, 3 * tell))
        want = ease((t - t_one - 0.1) / 0.9)                               # at the new point the list is only an outline: asked for, not there
        if want > 0:
            q = np.array(P3(NEW, up)) + [0.40, 0.0]
            chips(ax, *lerp(np.array([x0, y2]), q, want), lerp(c, 0.30, want), ORDER, pa * min(1, 3 * want), frame=PURPLE if want >= 1 else None, empty=want)
        # held against each other, no place agrees
        for k in range(5):
            x = x0 + (k + 0.46) * c
            f = at(t, t_old + 0.35 + 0.08 * k, 0.4)
            if f > 0:
                ax.plot([x, x], [y1 - 0.45, lerp(y1 - 0.45, y2 + 0.42, f)], color=GREY, lw=2.5, alpha=0.8 * pa * f, zorder=4)
            f = at(t, t_no + 0.12 * k, 0.3)
            if f > 0:
                z = 0.17 + 0.12 * (1 - f)
                for sg in (-1, 1):
                    ax.plot([x - z, x + z], [4.98 - sg * z, 4.98 + sg * z], color=RED, lw=5, alpha=pa * f, zorder=6, solid_capstyle='round')
    # what it costs
    ku, xc, yc = 0.80, 11.6, 1.15
    c = a * at(t, t_in + 0.2, 0.6)
    free = bump(t, t_free - 0.1, 1.6)
    ax.add_patch(mp.Rectangle((xc - 0.06, yc - 0.26), ku * BAND0 + 0.12, 0.52, fc='none', ec=WHITE, lw=3, alpha=free * c, zorder=8.5))
    txt(ax, xc + ku * BAND0 / 2, yc, 'no change', c * at(t, t_free - 0.2, 0.4) * (1 - at(t, t_old + 0.4, 0.4)), size=24, color=BG, ha='center', slide=0, zorder=9)
    ax.add_patch(mp.Rectangle((xc, yc - 0.2), ku * BAND0, 0.4, fc=TEAL, ec='none', alpha=0.95 * c, zorder=8))
    ax.add_patch(mp.Rectangle((xc + ku * BAND0, yc - 0.2), ku * (BAND1 - BAND0) * gr, 0.4, fc=RED, ec='none', alpha=c, zorder=8))
    txt(ax, xc - 0.2, yc, 'cost', c * (1 - at(t, t_true - 0.2, 0.4)), size=26, color=TEAL, ha='right', slide=0, zorder=9)
    q = c * at(t, t_true + 0.1, 0.4)
    txt(ax, xc - 0.2, yc, 'true price: at least', q, size=26, color=TEAL, ha='right', slide=0, zorder=9, bbox=dict(boxstyle='round,pad=0.2', fc=BG, ec='none', alpha=0.85 * q))
    txt(ax, xc + ku * (BAND0 + BAND1) / 2 - 0.3, yc + 0.5, 'the toll', a * gr, size=26, color=RED, ha='center', slide=0, zorder=9)
    txt(ax, 0.6, 0.95, 'schematic', a * ease((phi - 0.05) / 0.2) * (1 - ease((phi - 2.9) / 0.2)), size=20, color=GREY, slide=0)
    lk = a * (1 - at(t, t_open - 0.2, 0.5))
    txt(ax, 13.6, 7.6, 'the second sheet', lk * at(t, t_two, 0.5), size=26, color=PURPLE, ha='center', slide=0)
    txt(ax, 13.6, 2.6, 'joined here', lk * at(t, t_join, 0.5), size=26, color=GOLD, ha='center', slide=0)


# ----------------------------------------------------------------------------------------------- the toll for every digit; the ceiling

@lru_cache(maxsize=8)
def _reads(t2, t3, t4, t5, t6, end):
    """The moments at which each new digit is read: one at a time while the voice explains, then faster and faster."""
    T = [t2, t3, t4, t5]
    n, gap = 5, 0.62
    x = t6
    while x < end:
        T.append(x)
        x += gap
        gap = max(0.10, 0.86 * gap)
        n += 1
    return tuple(T)


def reads(B):
    c = lambda w: cue(B, 4, w)
    return _reads(c('Read each') + 0.35, c('more digits') + 0.05, c('and every new') + 0.35, c('pays the toll') + 0.05, c('again. So') + 0.25, B.e(4) + 0.4)


def digits_at(t, B):
    """How many digits have been read: a new one drops in at each of `reads`."""
    T = reads(B)
    return 1.0 + sum(ease((t - x) / 0.32) for x in T if x < t)


def draw_toll(ax, t, B):
    """Beat 4: for every digit an unfolded sheet with its toll, and the toll is a block of the price."""
    a = B.q(4, 0.0, 0.8) * (1 - B.q(5, -0.2, 0.7))
    if a <= 0:
        return
    T = (cue(B, 4, 'on every entry') - 0.2,) + reads(B)                    # when each digit's toll is paid; the first with the words
    n = digits_at(t, B)
    H1 = closed(hull(np.vstack([HOLD, MIRRORED])))
    H0 = closed(hull(HOLD))
    first = max(0, int(n) - 8)
    st = Stage(tilt=1.08, yaw=-0.40, cx=5.6, cy=2.6, sc=1.0, persp=0.075)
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
        hot = bump(t, T[k], 0.7) if k < len(T) else 0.0                    # its toll, as it is charged
        X, Y = st(H1[:, 0], H1[:, 1] + off)
        ax.fill(X, Y, color=RED, alpha=(0.55 + 0.45 * hot) * a * g, zorder=z + 0.03, lw=0)
        ax.plot(X, Y, color=RED, lw=2.5 + 4 * hot, alpha=a * g, zorder=z + 0.04)
        X, Y = st(H0[:, 0], H0[:, 1] + off)
        ax.fill(X, Y, color=mix(TEAL, BG, 0.55), alpha=a * g, zorder=z + 0.05, lw=0)
        ax.plot(X, Y, color=TEAL, lw=2.5, alpha=a * g, zorder=z + 0.06)
    # the price: one block for each digit, carried over from the sheet that charged it
    paid = sum(ease((t - x - 0.45) / 0.15) for x in T if x < t)
    unit = min(0.42, 6.3 / max(n, 1))
    lim = at(t, cue(B, 4, 'So the price') - 0.1, 0.6)
    column(ax, paid, a, unit=unit, limit=11 if lim > 0 else None, la=lim)
    X, Y = st([-1.05], [-0.42 + 4.9 * 0.65])
    for k, x in enumerate(T):
        u = (t - x - 0.05) / 0.5
        if 0 < u < 1 and (k < 7 or k % 2):
            p = lerp(np.array([float(X[0]), float(Y[0])]), np.array([CX, CY + unit * (paid + 0.5)]), ease(u)) + [0, 1.1 * math.sin(math.pi * u)]
            w, h = lerp(0.55, 1.1, u), lerp(0.30, unit, u)
            ax.add_patch(mp.Rectangle((p[0] - w / 2, p[1] - h / 2), w, h, fc=RED, ec=WHITE, lw=2, alpha=a * min(1, 5 * u), zorder=9))
    t_ev = cue(B, 4, 'every entry')
    for i in range(5):
        y = 7.55 - 0.66 * i
        entry(ax, 0.8, y, i, n, a, w=3.5)
        q = bump(t, t_ev - 0.1 + 0.14 * i, 0.7)                             # each entry pays its own toll
        for x in T[1:6]:                                                    # and again for each new digit
            q = max(q, 0.9 * bump(t, x + 0.05 * i, 0.55))
        if q > 0.02:
            c = min(0.64, 3.5 / max(n, 1))
            X1 = 0.8 + math.ceil(n) * c + 0.12
            ax.add_patch(mp.Rectangle((X1, y - 0.13), 0.62 * q, 0.26, fc=RED, ec='none', alpha=a * q, zorder=9))
    txt(ax, 0.8, 8.3, 'the list, read to more and more digits', a * at(t, T[1] - 0.2, 0.5), size=24, color=WHITE, slide=0)
    txt(ax, 0.6, 0.95, 'schematic', a, size=20, color=GREY, slide=0)


DEEP = np.random.default_rng(7).integers(0, 10, size=(5, 40))
DEEP[:, 0] = [int(x) for x in LIST]


def entry(ax, x, y, i, n, a, w=5.0, c0=0.64):
    """Entry i of the list, known to n digits: a row of tiles in its colour."""
    m = int(math.ceil(n))
    c = min(c0, w / max(n, 1))
    for k in range(m):
        f = min(1.0, n - k)
        ax.add_patch(mp.Rectangle((x + k * c, y - 0.28), 0.92 * c, 0.56, fc=LCOL[i], ec='none', alpha=a * f * (1.0 if k == 0 else 0.62), zorder=8))
        if c > 0.42:
            ax.text(x + (k + 0.46) * c, y - 0.01, str(DEEP[i, k]), fontsize=24, color=BG, ha='center', va='center', alpha=a * f, zorder=8.1)


CX, CY = 13.6, 1.3                                                         # foot of the price column


def column(ax, n, a, unit, limit=None, color=RED, la=1.0):
    """The price: one block for each digit."""
    m = int(n)
    for k in range(m + 1):
        h = unit * min(1.0, n - k)
        if h > 0:
            ax.add_patch(mp.Rectangle((CX - 0.55, CY + unit * k), 1.1, h, fc=color, ec=BG, lw=min(2, 8 * unit), alpha=0.9 * a, zorder=4))
    ax.plot([CX - 0.9, CX + 0.9], [CY, CY], color=GREY, lw=2.5, alpha=a, zorder=5)
    txt(ax, CX, CY - 0.4, 'price per entry', a, size=24, color=RED, ha='center', slide=0)
    if limit:
        y = CY + unit * limit
        ax.plot([CX - 1.5, CX + 1.5], [y, y], color=WHITE, lw=2, ls=(0, (4, 3)), alpha=a * la, zorder=6)
        txt(ax, CX - 1.6, y, 'any limit', a * la, size=24, color=WHITE, ha='right', slide=0)


KB = 0.61                                                                 # height of a block per unit of log


def draw_primes(ax, t, B):
    """Beat 5: a number below 100 divisible by 8, 9 and 5 is zero; then the same beam for a table."""
    a = B.q(5, 0.0, 0.8) * (1 - B.q(6, -0.2, 0.7))
    if a <= 0:
        return
    t_div, t_zero, t_sw, t_obey, t_cheap = [cue(B, 5, w) - 0.15 for w in ('divisible by', 'can only be zero', 'With the right', 'tables obey', 'with cheap')]
    sw = at(t, t_sw, 0.7)                                                  # from numbers to tables
    left, w = [], 0.0
    for k, (h, lab) in enumerate([(3 * math.log(2), r'$2^3$'), (2 * math.log(3), r'$3^2$'), (math.log(5), r'$5$')]):
        f1 = at(t, t_div + 0.42 * k, 0.45) * (1 - at(t, t_sw - 0.2, 0.5))
        f2 = at(t, t_obey + 0.32 * k, 0.45)
        f = max(f1, f2)
        w += h * f
        left.append((KB * h, lab, BLUE, f))
    size = math.log(100)
    zero = at(t, t_zero, 0.5) * (1 - sw)
    cheap = at(t, t_cheap, 0.8)
    th = math.atan(0.075 * (w - size * (1 - 0.7 * zero)) + 0.012 * math.sin(1.6 * t))
    l, r = beam(ax, 8, 2.55, 8.4, left, [(KB * size * (1 - 0.94 * zero), '', GOLD, 1.0)], th, a)
    s1, s2 = ease(1 - 2 * sw), ease(2 * sw - 1)
    txt(ax, 3.8, 7.6, 'divisible by', a * s1, size=28, color=BLUE, ha='center', slide=0)
    txt(ax, 12.2, 7.6, 'a number below 100', a * s1, size=28, color=GOLD, ha='center', slide=0)
    txt(ax, r[0], r[1] + 0.65, '0', a * zero, size=60, color=GOLD, ha='center')
    txt(ax, 3.8, 7.6, 'cheap, up to multiples of', a * s2, size=28, color=BLUE, ha='center', slide=0)
    txt(ax, 12.2, 7.6, 'its size', a * s2, size=28, color=GOLD, ha='center', slide=0)
    if sw > 0:                                                             # the table in the middle, its legs pinned: its price falls when the beam tips
        H = closed(hull(PTS)) * 0.62
        c = np.array([8.0, 5.7])
        q = lerp(1.0, 0.16, cheap)
        glow(ax, *(H * q + c).T, TEAL, a * sw, lw=4, r=2, zorder=5)
        ax.fill(*(H * q + c).T, color=TEAL, alpha=0.15 * a * sw)
        if cheap > 0:
            ax.plot(*(H + c).T, color=TEAL, lw=1.6, ls=(0, (3, 3)), alpha=0.5 * a * cheap)
        for P in PTS * 0.62 * q + c:
            ax.plot(*P, 'o', color=GOLD, ms=8, alpha=a * sw, zorder=6)
        txt(ax, 8, 4.35, 'cheap', a * cheap, size=32, color=TEAL, ha='center')


def draw_ceiling(ax, t, B):
    """Beats 6 and 7: the primes of a stretch against the size of the list; a zero leaves the line; the ceiling; and the contradiction."""
    a = B.q(6, 0.0, 0.8) * (1 - B.q(8, -0.2, 0.7))
    if a <= 0:
        return
    t_str, t_bal, t_off, t_few, t_tip, t_ceil = [cue(B, 6, w) - 0.15 for w in ('the primes in', 'just balance', 'A zero off', 'crowd a few', 'The beam tips', 'gets a ceiling')]
    t_no, t_both, t_so = [cue(B, 7, w) - 0.15 for w in ('no limit in', 'Both', 'So there is')]
    undo = at(t, t_so + 0.1, 0.9)                                          # the zero goes back to the line
    off = at(t, t_off + 0.1, 1.0) * (1 - undo)
    crowd = at(t, t_few, 0.8) * (1 - undo)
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
        ax.plot([x, x], [y0, y0 + 1.15 * crowd], color=RED, lw=3.4, alpha=a * min(1, 3 * crowd), zorder=4.2)
    txt(ax, (x0 + x1) / 2, 7.95, 'too many primes' if crowd > 0.02 else 'the primes in a stretch', a * (crowd if crowd > 0.02 else at(t, t_str, 0.4) * (1 - at(t, t_few - 0.4, 0.4))),
        size=26, color=RED if crowd > 0.02 else BLUE, ha='center', slide=0)
    # they balance the size of the list; the extra ones tip it
    m = len(ps)
    hb = 2.1
    lay = [at(t, t_str + 0.5 + (t_bal + 0.6 - t_str) / m * k, 0.6) for k in range(m)]
    r = at(t, t_few + 0.7, 0.6) * (1 - undo)
    filled = sum(lay) / m
    th = lerp(-0.13, 0.0, filled) + 0.15 * at(t, t_tip, 0.9) * (1 - undo) + 0.006 * math.sin(1.7 * t)
    stack = [(hb / m * f, '', BLUE, f) for f in lay] + [(0.55 * r, '', RED, r)]
    bl, br = beam_fine(ax, 7.0, 2.0, 6.2, stack, hb, th, a)
    for k, x in enumerate(xs):                                             # each prime drops onto the beam
        f = lay[k]
        if 0 < f < 1:
            ax.plot([lerp(x, bl[0] - 0.5, f), lerp(x, bl[0] + 0.5, f)], [lerp(y0, bl[1], f)] * 2, color=BLUE, lw=3, alpha=0.7 * a, zorder=6)
    entry(ax, br[0] - 1.45, br[1] + 0.42, 0, 5, a, c0=0.58)
    txt(ax, 7.0 + 3.1, 0.92, 'the size of one entry', a, size=24, color=GOLD, ha='center', slide=0)
    # the price in the plane, and the ceiling
    n = keyed(t, [(B.s(6), 9.0), (B.s(7), 11.0), (t_no, 11.4), (t_both + 0.2, 14.6), (t_so, 14.8), (B.e(7) + 0.3, 21.0)])
    unit = 0.30
    clash = at(t, t_both - 0.1, 0.4) * (1 - undo)
    column(ax, n, a, unit)
    yc = CY + unit * 13.0
    c = at(t, t_ceil, 0.7) * (1 - undo)
    ax.plot([CX - 1.7, CX + 1.7], [yc + 1.2 * (1 - c)] * 2, color=BLUE, lw=6, alpha=a * c, zorder=7)
    txt(ax, CX, yc + 1.2 * (1 - c) + 1.0, 'the ceiling', a * c, size=26, color=BLUE, ha='center', slide=0, zorder=8)
    if clash > 0:
        pulse = 0.55 + 0.45 * math.sin(9 * (t - t_both))
        ax.add_patch(mp.Rectangle((CX - 0.8, yc - 0.12), 1.6, 0.72, fc='none', ec=WHITE, lw=4, alpha=a * clash * pulse, zorder=9))
    txt(ax, 0.6, 0.95, 'schematic', a, size=20, color=GREY, slide=0)


def beam_fine(ax, cx, cy, W, stack, size, th, a):
    """The seesaw with a stack of many thin layers on the left and one block on the right."""
    return beam(ax, cx, cy, W, stack, [(size, '', GOLD, 1.0)], th, a)


# ----------------------------------------------------------------------------------------------------------------- abc: the marked copy

@lru_cache(maxsize=None)
def bad_triples(N=700):
    """Coprime a + b = c up to N with c larger than the product of the primes of abc, in order of c."""
    rad = np.ones(N + 1, int)
    for p in primes_upto(N):
        rad[p::p] *= int(p)
    return [(a, c - a, c) for c in range(3, N + 1) for a in range(1, (c + 1) // 2)
            if math.gcd(a, c) == 1 and int(rad[a]) * int(rad[c - a]) * int(rad[c]) < c]


def draw_abc(ax, t, B):
    """Beat 8: one marked copy in a pile that keeps growing; one fixed fee; three corners, and a charge that grows with the pile."""
    a = B.q(8, 0.0, 0.8) * (1 - B.q(9, -0.2, 0.7))
    if a <= 0:
        return
    t_far, t_pile, t_big, t_fee, t_tri, t_plane, t_grow, t_pass, t_look = [cue(B, 8, w) - 0.15 for w in (
        'Far enough', 'one marked', 'as big as', 'for one fixed', 'But three', 'what the plane', 'grows with', 'it passes', 'and the cost of')]
    # the triple, whose primes repeat
    f = at(t, B.s(8) + 0.1, 0.5)
    old = 1 - at(t, t_tri - 0.3, 0.5)                                      # the triples have done their work when the corners come
    roll = f * (1 - at(t, t_pile - 0.7, 0.6)) * a
    if roll > 0:                                                           # and they keep coming: every coprime a + b = c with c above its radical
        hits = bad_triples()
        z = 1.05 * (t - B.s(8))
        for k, (x, y, c) in enumerate(hits):
            Y = 1.2 + 0.86 * (z - k) + 3.4
            v = min(1, max(0, (Y - 0.9) / 0.8), 1) * min(1, max(0, (7.2 - Y) / 0.8))
            if v > 0:
                ax.text(11.6, Y, f'{x} + {y} = {c}', fontsize=28, color=mix(GREY, WHITE, v), ha='center', va='center', alpha=roll * v)
    txt(ax, 0.8, 7.95, r'$2+3^{10}\cdot 109=23^{5}$', a * f * old, size=30, color=WHITE, slide=0)
    txt(ax, 5.3, 7.95, 'a real one: they do exist', a * f * (1 - at(t, t_pile - 0.5, 0.4)), size=22, color=GREY, slide=0)
    for lab, n, x in (('3', 10, 2.12), ('23', 5, 5.85)):
        for k in range(n):
            g = ease(ease((t - B.s(8) - 0.5) / 2.4) * n - k)
            X, Y = x + (k % 5 - 2) * 0.62, 7.12 - 0.62 * (k // 5)
            ax.add_patch(mp.Rectangle((X - 0.28, Y - 0.28), 0.56, 0.56, fc=BLUE if k == 0 else RED, ec='none', alpha=a * g * old, zorder=4))
            ax.text(X, Y - 0.02, lab, fontsize=22, color=BG, ha='center', va='center', alpha=a * g * old, zorder=5)
    # the pile doubles and doubles; one copy in it is marked, and keeps its place while the others crowd in
    p = keyed(t, [(t_pile + 0.5, 0.0), (t_big, 1.0), (t_fee - 0.1, 5.0), (t_grow, 6.0), (B.e(8) - 0.6, 10.0)])
    e = int(p + 1e-6)
    cols, rows = 2 ** ((e + 1) // 2), 2 ** (e // 2)
    gx, gy, w, h = 0.9, 0.95, 5.6, lerp(4.4, 5.9, 1 - old)
    c = min(w / cols, h / rows, 1.5)
    ox, oy = gx + (w - cols * c) / 2, gy + (h - rows * c) / 2
    mc, mr = int(0.62 * cols), int(0.55 * rows)
    mk = mr * cols + mc
    on = at(t, t_pile - 0.2, 0.6)
    i, j = np.meshgrid(np.arange(cols), np.arange(rows))
    X, Y = ox + i.ravel() * c, oy + j.ravel() * c
    q = np.stack([np.column_stack([X + u * c, Y + v * c]) for u, v in ((.07, .07), (.93, .07), (.93, .93), (.07, .93))], axis=1)
    col = np.tile(np.append(rgb('#33415c'), a * on), (cols * rows, 1))
    col[mk, :3] = rgb(GOLD)
    ax.add_collection(PolyCollection(q, facecolors=col, edgecolors='none', zorder=3))
    M = np.array([ox + (mc + 0.5) * c, oy + (mr + 0.5) * c])
    r = max(0.30, 0.62 * c)
    ax.add_patch(mp.Circle(M, r * (1 + 0.08 * math.sin(4 * t)), fill=False, ec=GOLD, lw=2.6, alpha=a * on * ease((p - 1.5) / 1.5), zorder=6))
    txt(ax, gx + w / 2, 5.88, 'one marked copy in the pile', a * on * (1 - at(t, t_tri, 0.5)), size=24, color=GOLD, ha='center', slide=0)
    # its place, which three corners must agree on: a band around them
    tri = np.array([[8.1, 2.2], [9.0, 5.7], [10.9, 3.2]])
    g = at(t, t_tri, 0.9)
    if g > 0:
        T = closed(tri)
        ch = at(t, t_plane, 0.5)
        glow(ax, *partial(T[:, 0], T[:, 1], g), TEAL, a, lw=5 + 3 * bump(t, t_plane, 1.0), r=2, zorder=5)
        ax.fill(*tri.T, color=TEAL, alpha=(0.12 + 0.10 * ch) * a * g)
        for k, z in enumerate(tri):                                        # each corner is told where the marked copy sits
            u = ease((t - t_tri - 0.25 * k) / 0.8)
            ax.plot([M[0], lerp(M[0], z[0], u)], [M[1], lerp(M[1], z[1], u)], color=GOLD, lw=2, ls=(0, (4, 3)), alpha=0.7 * a * u, zorder=4)
            ax.add_patch(mp.Circle(z, 0.50, fc='#1a2233', ec=GOLD, lw=2.6, alpha=a * u, zorder=8))
            ax.text(z[0], z[1] - 0.02, str(mk + 1), fontsize=22, color=GOLD, ha='center', va='center_baseline', alpha=a * u, zorder=9)
        txt(ax, 9.45, 6.75, 'which copy?', a * g, size=26, color=GOLD, ha='center', slide=0)
    # a fixed fee, and the cost of looking, against the plane's charge, which grows by the same amount at every doubling
    y0, fee, look = 1.35, 2.35, 1.20 + 0.03 * p
    fo = at(t, t_fee, 0.6)
    plane = keyed(t, [(t_plane - 0.1, 0.0), (t_grow, 1.35), (t_pass + 0.75, fee), (t_look + 0.95, fee + look), (B.e(8) - 0.2, fee + look + 1.5)])
    lk = at(t, t_look - 0.55, 0.5)
    ax.add_patch(mp.Rectangle((12.25, y0), 0.9, fee * fo, fc=RED, ec='none', alpha=0.9 * a * fo, zorder=4))
    ax.add_patch(mp.Rectangle((12.25, y0 + fee + 0.05), 0.9, look * lk, fc=GOLD, ec='none', alpha=0.9 * a * lk, zorder=4))
    ax.add_patch(mp.Rectangle((14.05, y0), 0.9, plane, fc=TEAL, ec='none', alpha=0.9 * a, zorder=4))
    txt(ax, 12.7, y0 - 0.42, 'the fee', a * fo, size=24, color=RED, ha='center', slide=0)
    txt(ax, 12.7, y0 + fee + look + 0.40, 'looking', a * lk, size=24, color=GOLD, ha='center', slide=0)
    txt(ax, 14.5, y0 - 0.42, 'the plane', a * at(t, t_plane, 0.5), size=24, color=TEAL, ha='center', slide=0)
    ax.plot([11.9, 15.3], [y0, y0], color=GREY, lw=2.5, alpha=a * fo)
    ax.plot([13.15, 15.2], [y0 + fee] * 2, color=RED, lw=2, ls=(0, (4, 3)), alpha=a * at(t, t_plane, 0.5), zorder=5)
    ax.plot([13.15, 15.2], [y0 + fee + look] * 2, color=GOLD, lw=2, ls=(0, (4, 3)), alpha=a * lk, zorder=5)
    txt(ax, 15.3, 8.2, 'schematic', a, size=20, color=GREY, ha='right', slide=0)


def draw_one(ax, t, B):
    a = B.q(9, 0.0, 0.6)
    if a <= 0:
        return
    t_2 = cue(B, 9, 'And a second') - 0.1
    C = np.array([8.0, 4.4])
    k = 1.35
    P = PTS * k
    H = closed(hull(P)) + C
    glow(ax, *H.T, TEAL, a, lw=5, r=3, zorder=4)
    ax.fill(*H.T, color=TEAL, alpha=0.10 * a)
    dots(ax, P + C, a, 'acbd'[int(t / 0.9) % 4])
    for lab, y, t0 in (('Riemann', 6.6, cue(B, 9, 'under Riemann')), ('abc', 4.4, cue(B, 9, 'under abc')), ('e and π', 2.2, cue(B, 9, 'under questions'))):
        f = at(t, t0 - 0.1, 0.9)
        x1 = C[0] - 2.75
        x0 = 3.1
        s = np.linspace(0, 1, 60)
        X = x0 + (x1 - x0) * s
        Y = y + (C[1] - y) * ease(s)
        ax.plot(*partial(X, Y, f), color=TEAL, lw=3, alpha=0.9 * a * min(1, 3 * f), zorder=3)
        if f >= 1:                                                         # each of them calls on the same price
            q = (0.5 * (t - t0)) % 1
            glowdot(ax, float(np.interp(q, s, X)), float(np.interp(q, s, Y)), TEAL, a * min(1, 5 * q, 5 * (1 - q)), ms=9)
        txt(ax, x0 - 0.2, y, lab, a * min(1, 2 * f), size=30, color=WHITE, ha='right', slide=0)
    # a second band, drawn by another hand, comes to rest on the first
    g = at(t, t_2, 0.6)
    m = at(t, t_2 + 0.3, 1.9)
    off = np.array([4.6 * (1 - m), 0.7 * math.sin(math.pi * (1 - m))])
    ax.plot(*(H + off).T, color=PURPLE, lw=5, ls=(0, (2.2, 1.2)) if m > 0.98 else '-', alpha=a * g, zorder=5)
    txt(ax, C[0] + 4.6, 7.4, 'another proof', a * g * (1 - m), size=28, color=PURPLE, ha='center', slide=0)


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
