"""Black mirrors and ghosts: one upright line, the mirror, from the first frame to the last. Whatever stands before it splits into what lies along it (the
sum of a thing and its image) and what lies across it (their difference); along counts plus, across can count minus, and a thing that is its own image has
nothing across.

The viewer should come away knowing how a horizon can be a mirror (the usual ruler, the width, turns back at the throat; the length does not), what a Gram
matrix, a Krein index and a ghost are (the table of overlaps, the number of directions of negative squared length, one such direction, which would make a
chance negative), and why "every zero on the line" is "no ghosts" (a pair off the line brings one difference, and with it one minus).

Claims (T = theorem of the tree, C = classical, P = the authors' paper, N = computed here, S = schematic; TR = Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean,
GH = Vendor/Whole/Nov17/GhostHost.lean):
- the square of the rate of a clock at rest is 1 - 2m/r; it is zero at the horizon r = 2m and negative inside -> C (Schwarzschild). Drawn from the formula
- the funnel is the equator's slice of space, embedded: with r = 2m(1 + (x/4m)^2) the length x along the axis IS the height of the embedded funnel, x^2 = 8m(r - 2m)
  -> C (Flamm), N. The width r has its least value at x = 0 and grows on both sides; no x gives r < 2m -> elementary. Each ring stands for a sphere -> said on screen.
  While the funnel is up, the bars of the two rulers have its scale: the width less the throat's, x^2/8m, and the length x
- in x the square of the rate is (2m/r)(x/4m)^2: it touches zero and rises again, the same on both sides -> T TR:153 mirror_coordinate
- the rate drawn as one smooth curve, x/4m times the root of 2m/r, changes sign with x, so it is zero on the mirror -> TR:153 with T OddDirichlet.lean:34 odd_fixed. It is the smooth function
  that is odd (P, arXiv 2412.09558, appendix D: a(x) odd); a clock's rate is its size, and in the authors' mirror time runs forward on both sides (P, section III and appendix B.3), as the two clocks do
- black mirror: two outsides that meet on the horizon, mirror images, with no inside; the authors call it a proposal; the same outside, and the same temperature, since the
  circle of imaginary time closes with the same period -> P; the period for Kerr T TR:176 mirror_period. What falls in meets its own image at the horizon: their picture ("they suggest"), which they
  call speculative -> P section III. The fall is that of a stone dropped from rest far away, in its own time -> N. Their price, not said: two of the metric's numbers vanish at the seam -> P eq. 6
- the Gram matrix, and the ellipse of the mixtures of squared length one: for the table ((1, c), (c, 1)) the squared length of x a + y b is (1 + c)(x + y)^2/2 + (1 - c)(x - y)^2/2, so an
  ellipse for |c| < 1, open for c > 1; two arrows of length one never have c > 1 -> C (Cauchy and Schwarz), N: the arrows, the table and the curve are one number c
- the number of negative directions is the Krein index of the form -> C (for finitely many). For c > 1 it is one -> N
- Born's rule: a chance is a squared length -> C (Max Born, 1926); that a fixed mirror symmetry makes every squared length honest: T GH:81 krein_kappa_self
- a force with two carriers at the two crossings of a quadratic: 1/((X - A)(X - B)) is the difference of 1/(X - A) and 1/(X - B) over A - B, so they enter with opposite signs, because the
  curve goes down through the line at one and up at the other -> T TR:74 two_pole, :83 ghost_pole; gravity with four derivatives has such a pair, the graviton and a ghost
  -> C (Stelle 1977), P (2609.11750 eq. 58, 64)
- Bateman and Turok's theory (2607.00096), one scalar field with four derivatives, has a hidden symmetry that trades two null fields -> P, T TR:66 ghost_swap; a state that is even under the trade plus a part that is null and
  orthogonal to it has the squared length of the even part, so not negative (the null part does stick out across; it adds nothing) -> T GH:226 weakGhost_nonneg; that all chances are positive they prove at tree level ("lowest order") -> P. The three
  panels are three pairs of such fields; the arrows in them are examples -> S
- zeros: the mirror image of a zero at one half is 1 - conj(rho); a test wave's readings of a pair are A + iB at one and A - iB at the other, A = int g cosh(dt) cos(ct), B = int g sinh(dt) sin(ct),
  d the distance from the line, c the height -> T GH:246 coshPart_reflect, :255 sinhPart_reflect, Nov05/EFBridge.lean:10591. In Weil's balance each reading is
  multiplied by the conjugate of its partner's, so the pair counts A^2 - B^2 (twice, one for each) -> GH:54 krein, T GH:425 payment_eq_qHyp, :197 krein_ghost_self.
  So a pair off the line has the table ((0, 1), (1, 0)), index one; a zero on the line is its own partner, its table is (1), and it has none -> from GH:54 krein
- on the line B = 0 for every test wave -> T GH:431 sinhPart_eq_zero_of_helicity. Drawn: A across the mirror's length, B across it, for 90 test waves, computed from the two integrals for a pair at the
  height 23, as it slides from 0.32 off the line to the line -> N. Such a pair does not exist; the other beads are zeros of zeta -> N
- the Riemann hypothesis says that every zero is its own mirror image: no ghosts -> T GH:413 rh_iff_ghost_free. It is proved, not by this road (LIVE_PROOF.md, 2026-11-17: the ghost symmetry
  of a test wave is its positivity, so it gives no proof) -> T Theorems/Thm_RH_riemann_hypothesis
Not used: the mirror's radial equation is Friedmann's polynomial when the mass is taken out (TR:165 mirror_radial), and the shared recipe with Yang-Mills (Dec25/WeakCoupling/OnePrinciple.lean):
true, and each needs a picture of its own.
"""
from engine import cue as word_at
from kit import *
from p4_join import mirror
from sec.p3_billiard import lab, flip_arrow

TITLE = 'Black mirrors and ghosts'
BEATS = [
    ("Let this line be a black hole's horizon. What's behind it? The usual answer is an inside. Come closer, and a clock at rest runs slower, until at the "
     "horizon it stops. The curve goes on, down through the line.", 0.3),
    ("But space there is a funnel, and the usual ruler is its width. At the throat, that ruler turns back. Measure along the length instead, and "
     "nothing stops: the funnel opens again, into a second outside.", 0.3),
    ("On that ruler, the curve only touches the line, and climbs again. No length along the funnel gives the inside. And draw the rate itself without a "
     "kink: it changes sign in this mirror, so on the mirror it has to be zero. That's the horizon.", 0.3),
    ("Kostas Tzanavaris, Latham Boyle and Turok call it a black mirror. It's a proposal. From outside, it has the same pull and the same heat. Fall in, "
     "they suggest, and you'd never get through: every particle would meet its own mirror image there.", 0.3),
    ("But an image can count with a minus. Take two arrows, mirror images, and write down every overlap: their Gram matrix. It knows the length of "
     "every mixture, and the mixtures of length one make an ellipse.", 0.3),
    ("Let the overlap grow, and the ellipse stretches across the mirror. Push it past what real arrows allow, and it opens. Across the mirror, "
     "squared lengths have gone negative. Count such directions: that's the Krein index. Here, one.", 0.3),
    ("Quantum mechanics turns squared lengths into chances: Max Born's rule. A chance can't be negative, so such a direction is called a ghost. "
     "Some theories of gravity have one, a second carrier of their force: a curve crosses its line twice, once down, once up. So the two count "
     "with opposite signs.", 0.3),
    ("Sam Bateman and Turok found a simpler theory with ghosts, a single field, and a mirror hidden in it. What you can measure there looks the "
     "same in the mirror, up to pieces of length zero. Those pieces add nothing, so no chance is negative. That's proved to lowest order.", 0.3),
    ("Now put the mirror at one half, and suppose a zero of zeta stood off it. It would have a partner across. Read the pair with any test wave, "
     "and you get a point: how the two agree, along the mirror, and how they differ, across it. In Weil's balance each is multiplied by its "
     "partner's, so what differs counts as a minus. Index one. A ghost.", 0.3,
     "Now put the mirror at one half, and suppose a zero of zeta stood off it. It would have a partner across. Read the pair with any test wave, "
     "and you get a point: how the two agree, along the mirror, and how they differ, across it. In Vay's balance each is multiplied by its "
     "partner's, so what differs counts as a minus. Index one. A ghost."),
    ("Slide the pair onto the line. Now they agree, whatever wave you try, and nothing is left across. Every pair off the line would bring one ghost. So the "
     "Riemann hypothesis says: no ghosts. It's proved, by another road.", 0.4),
    ("Every zero sits on the mirror. So what are they the tones of?", 0.5),
]

CX, CY = 8.0, 4.4
SMAX = 1.36                                            # how far along the funnel is drawn, in units of 4m
KF = 2.55                                              # the funnel: world units per 4m
Q, FY = 3.2, 2.9                                       # the first ruler (the width) and the height of the curve
ZEROS = (14.134725, 21.022040, 25.010858, 30.424876, 32.935062)
HGT = 23.0                                             # the height of the pair that is off the line
NEG, POS = RED, GOLD


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.12) / d)


# ==================================================================================================================== data

DS = np.linspace(0, 0.32, 41)                          # the distance of the pair from the line


def prepare(work):
    path = data_path(work, 'p4_mirror.npz')
    if os.path.exists(path):
        return
    g = np.random.default_rng(5)
    n = 90
    T = np.linspace(-7, 7, 6001)
    dt = T[1] - T[0]
    W, P = [], []
    while len(W) < n:
        L = g.uniform(2.4, 6.5)                                             # an even wave under an even bump, near the pair's height
        om = HGT + g.uniform(-1.3, 1.3)
        w = np.where(np.abs(T) < L, np.cos(math.pi * np.clip(T / L, -1, 1) / 2) ** 2, 0.0) * np.cos(om * T) * g.choice([-1, 1])
        A = [float(np.sum(w * np.cosh(d * T) * np.cos(HGT * T)) * dt) for d in DS]
        B = [float(np.sum(w * np.sinh(d * T) * np.sin(HGT * T)) * dt) for d in DS]
        r = math.hypot(A[-1], B[-1])
        if r < 0.05:
            continue
        k = g.uniform(0.35, 1.0) / r                                        # every wave with a size of its own
        W.append(w[::10] * k)
        P.append(np.stack([np.array(B) * k, np.array(A) * k], 1))
    P = np.array(P)
    print('p4_mirror: readings with a negative count at 0.32:', int((np.abs(P[:, -1, 0]) > np.abs(P[:, -1, 1])).sum()), 'of', n, '| largest B on the line', float(np.abs(P[:, 0, 0]).max()),
          flush=True)
    np.savez(path, T=T[::10], W=np.array(W), P=P)


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p4_mirror.npz')))


# ======================================================================================================= beats 0 - 3: the black mirror

rate2 = lambda s: s * s / (1 + s * s)                  # the square of the rate of a clock at rest, s = x/4m
rate = lambda s: s / np.sqrt(1 + s * s)


def ring_at(t, B):
    """Where along the funnel we stand (s): in to the horizon, out again, in through the throat, and on."""
    c = lambda i, f, d=0.0: cue(B, i, f) + d
    return keyed(t, [(0.8, 1.46), (c(0, 'Come closer', 0.0), 1.22), (c(0, 'it stops', 0.1), 0.0), (c(1, 'But space', 0.2), 0.0), (c(1, 'the usual ruler', 0.2), 1.25), (c(1, 'its width', 0.6), 1.05),
                     (c(1, 'At the throat', 0.55), 0.0), (c(1, 'turns back', 0.75), -0.75), (c(1, 'Measure along', 0.1), -0.75), (c(1, 'nothing stops', -0.2), 0.75),
                     (c(1, 'a second outside', 0.4), -1.25), (c(2, 'On that ruler', 0.1), -1.25), (c(2, 'only touches', 0.4), 0.0), (c(2, 'climbs again', 0.7), 1.2)])


@lru_cache(maxsize=8)
def clock_angle(key, t1):
    """The turning of the clock that is carried down: the integral of its rate along the way. `key` = the moments (start, stop)."""
    a, b = key
    ts = np.arange(0, t1 + 4, 1 / 50)
    s = np.array([keyed(x, [(0.8, 1.46), (a, 1.22), (b, 0.0)]) for x in ts])
    return ts, np.cumsum(rate(s)) / 50 * 3.2


def clock(ax, x, y, r, th, a, col=GREEN):
    if a <= 0:
        return
    q = np.linspace(0, 2 * math.pi, 60)
    ax.add_patch(mp.Circle((x, y), r, fc=BG, ec='none', alpha=0.9 * a, zorder=8))
    ax.plot(x + r * np.cos(q), y + r * np.sin(q), color=col, lw=2.2, alpha=a, zorder=8.1)
    ax.plot([x, x + 0.8 * r * math.sin(th)], [y, y + 0.8 * r * math.cos(th)], color=WHITE, lw=3.2, alpha=a, zorder=8.2, solid_capstyle='round')
    ax.plot([x], [y], 'o', ms=4, color=WHITE, alpha=a, mec='none', zorder=8.2)


YAW, PITCH = 0.33, 0.16
KX = KF * math.cos(YAW)                                # the funnel's axis as it is seen


def funnel(ax, lo, hi, a, glass=0.42):
    """Flamm's funnel between the lengths lo and hi (units of 4m), its axis lying across the picture, the mirror upright through its throat."""
    if a <= 0 or hi - lo < 0.02:
        return None
    S = Scene3(rot3(YAW, PITCH), CX, CY, KF)
    n = max(3, int(26 * (hi - lo)))
    s, ph = np.meshgrid(np.linspace(lo, hi, n), np.linspace(0, 2 * math.pi, 49), indexing='ij')
    w = 0.5 * (1 + s * s)
    m = 0.5 * (s[:-1, :-1] + s[1:, :-1])[..., None]
    col = np.where(m > 0, rgb('#4f86c6'), rgb(PURPLE))
    S.surface(s, w * np.cos(ph), w * np.sin(ph), BLUE, a=glass, colors=np.broadcast_to(col, m.shape[:2] + (3,)), spec=0.18, ambient=0.45)
    S.draw(ax, a=a, zorder=2)
    for v in np.arange(math.ceil(lo / 0.35), math.floor(hi / 0.35) + 1) * 0.35:
        q = np.linspace(0, 2 * math.pi, 80)
        w0 = 0.5 * (1 + v * v)
        p = S.project(np.column_stack([np.full(80, v), w0 * np.cos(q), w0 * np.sin(q)]))
        ax.plot(p[:, 0], p[:, 1], color=mix(WHITE, BLUE if v > 0 else PURPLE, 0.45), lw=1.0, alpha=0.38 * a, zorder=2.2)
    return S


def hoop(ax, S, s, a, color, lw=3.6):
    q = np.linspace(0, 2 * math.pi, 100)
    w = 0.5 * (1 + s * s)
    p = S.project(np.column_stack([np.full(100, s), w * np.cos(q), w * np.sin(q)]))
    glow(ax, p[:, 0], p[:, 1], color, a, lw=lw, r=2, zorder=6)


def fall(u):
    """The place (s) of a stone dropped from rest far away, a share u of its own time from s = 1.42 to the horizon: r^(3/2) runs evenly."""
    w0 = (1 + 1.42 ** 2) ** 1.5
    return math.sqrt(max(0.0, (w0 + (1 - w0) * u) ** (2 / 3) - 1))


def part_hole(fig, t, B):
    a = 1 - by(t, B.s(4) + 0.0, 0.8)
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    c = lambda i, f, d=0.0: cue(B, i, f) + d
    s = ring_at(t, B)
    u = by(t, c(1, 'Measure along', 0.0), 1.5)                               # from the width to the length as the ruler
    qw = lerp(Q, KX / 2, by(t, c(1, 'a funnel', -0.3), 1.3))                 # the width less the throat's is 2m s^2, half of 4m s^2
    X = lambda v: lerp(CX + qw * v * v, CX + KX * v, u)
    show = by(t, B.s(0) + 0.9, 0.9) * a
    three = by(t, B.s(3) - 0.1, 0.6)
    # the line, and the curve over it
    ax.plot([0.5, 15.5], [CY, CY], color=GREY, lw=2.0, alpha=0.75 * show * (1 - 0.6 * three), zorder=3)
    mirror(ax)
    if t < B.s(1) + 1.2:
        k = 1 - by(t, B.s(1), 0.7)
        lab(ax, 12.6, CY - 0.45, 'outside', show * k, BLUE, 26)
        lab(ax, 5.0, CY + 0.4, 'inside', show * k * by(t, c(0, 'an inside', -0.1)), RED, 26)
        lab(ax, 15.3, CY + 1.2, "a clock's rate, squared", show * k * by(t, B.s(0) + 1.6), GREEN, 24, ha='right')
    going = by(t, B.s(0) + 1.1, 0.8)
    v = np.linspace(0.0, 1.47, 160)
    gone = by(t, c(2, 'the inside', 0.1), 0.9)
    odd = by(t, c(2, 'And draw the rate', 0.2), 1.0) * (1 - by(t, B.s(3) + 0.1, 0.8))
    cv = show * going * (1 - by(t, B.s(3) + 0.1, 0.8))
    if cv > 0:
        y = CY + FY * rate2(v)
        glow(ax, X(v), y, GREEN, cv * (1 - 0.65 * odd), lw=3.4, r=2, zorder=5)
        lft = u * by(t, c(1, 'Measure along', 0.9), 0.8)                       # beyond the throat the curve is the same again
        glow(ax, X(-v), y, GREEN, cv * lft * (1 - 0.65 * odd), lw=3.4, r=2, zorder=5)
        ins = by(t, c(0, 'The curve goes on', 0.0), 2.6)
        if ins > 0 and gone < 1:                                               # the inside: widths less than the throat's
            w = np.linspace(1.0, 0.43, 60)
            x1, y1 = partial(CX + qw * (w - 1), CY + FY * (1 - 1 / w), ins)
            glow(ax, x1 - 1.2 * gone, y1 - 1.6 * gone, RED, cv * (1 - gone) * (1 - 0.45 * by(t, B.s(1) + 0.2)), lw=3.4, r=2, zorder=5)
    dk = show * by(t, c(0, 'What', 0.0), 1.0) * (1 - by(t, B.s(1) + 0.3, 0.9))      # what is behind it: dark, until something is said to be there
    if dk > 0:
        im = np.zeros((1, 60, 4))
        im[..., :3], im[0, :, 3] = rgb(RED), 0.17 * dk * np.linspace(1, 0, 60) ** 1.2
        ax.imshow(im, extent=(-0.1, CX, -0.1, 9.1), aspect='auto', interpolation='bilinear', zorder=0.5)
    # the funnel, seen as far as we have walked
    f = by(t, c(1, 'a funnel', -0.3), 0.8) * a
    S = None
    if f > 0:
        lo = 0.0 if t < c(1, 'At the throat') else -SMAX if t > c(1, 'a second outside', 0.5) else -max(0.0, max(-ring_at(x, B) for x in np.arange(c(1, 'At the throat'), t + 0.02, 0.1)))
        S = funnel(ax, lo, SMAX, f)
        if S is None:
            return
        hoop(ax, S, 0.0, f, YELLOW, lw=3.0)
        lab(ax, 0.7, 0.98, 'each ring stands for a sphere', f * by(t, c(1, 'a funnel', 0.4)) * (1 - by(t, c(1, 'nothing stops', 0.0))), GREY, 20, ha='left')
        st = f * (1 - by(t, c(2, 'And draw the rate', 0.0)))
        if st > 0:
            hoop(ax, S, s, st, WHITE, lw=3.2)
            w = 0.5 * (1 + s * s)
            wr = st * by(t, c(1, 'the usual ruler', -0.2)) * (1 - by(t, c(1, 'Measure along', -0.1)))
            if wr > 0:                                                      # the width: the radius of the ring, laid on the ruler as well
                p = S.project(np.array([[s, 0, 0], [s, w, 0]]))
                arrow(ax, p[0, 0], p[0, 1], p[1, 0], p[1, 1], wr, WHITE, lw=3.4, head=20, zorder=7)
                lab(ax, p[1, 0] + 0.25, p[1, 1] + 0.3, 'width', wr, WHITE, 26, ha='left')
                glow(ax, [CX, X(s)], [CY - 0.16] * 2, WHITE, wr, lw=5.0, r=1, zorder=6)
            ln = st * by(t, c(1, 'Measure along', 0.6)) * (1 - by(t, B.s(2) + 0.2))
            if ln > 0:
                glow(ax, [CX, X(s)], [CY - 0.16] * 2, WHITE, ln, lw=5.0, r=1, zorder=6)
                lab(ax, 0.5 * (CX + X(s)), CY - 0.6, 'length', ln * ease(abs(s) / 0.5 - 0.6), WHITE, 26)
    # the clock that is carried in, and the point on the curve
    glowdot(ax, X(s), CY + FY * rate2(s), WHITE, cv * (1 - odd), ms=12, zorder=9)
    if t < B.s(1) + 0.8:
        k0 = (c(0, 'Come closer', 0.0), c(0, 'it stops', 0.1))
        ts, an = clock_angle(k0, B.e(0))
        clock(ax, X(s) + 0.15, CY + FY * rate2(s) + 1.15, 0.62, float(np.interp(t, ts, an)), cv * (1 - by(t, B.s(1), 0.5)))
    # its rate, not squared, drawn as one smooth curve: that curve changes sign in the mirror
    if odd > 0:
        v2 = np.linspace(-1.47, 1.47, 200)
        glow(ax, CX + KX * v2, CY + FY * rate(v2), WHITE, odd * a, lw=3.6, r=2, zorder=6)
        lab(ax, 15.3, CY + FY * 0.83 + 0.3, 'the rate, no kink', odd * a, WHITE, 26, ha='right')
        T = t - c(2, 'And draw the rate')
        for x, sg in ((-1.15, -1), (0.0, 0), (1.15, 1)):
            clock(ax, CX + 3.9 * np.sign(x), 1.25, 0.62, abs(sg) * 2.4 * T, odd * a)            # forward on both sides, at rest on the mirror
        glowdot(ax, CX, CY, YELLOW, odd * a * by(t, c(2, 'it has to be zero', -0.2)), ms=17, zorder=9)
    # the proposal
    if three > 0 and S is not None:
        lab(ax, 8.0, 8.66, 'Tzanavaris, Boyle and Turok, 2024: a proposal', a * by(t, c(3, 'Kostas', 0.3)), WHITE, 26)
        sp = a * by(t, B.s(3) + 0.1) * (1 - by(t, c(3, 'Fall in', 0.0)))
        for k in range(8):                                                     # things drift in from outside as they would for the hole
            z = ((0.23 * k + 0.35 * (t - B.s(3))) % 1.0)
            ph = 2.4 * k + 0.6
            v = fall(z)
            w = 0.5 * (1 + v * v)
            for g_, col in ((1, BLUE), (-1, PINK)):
                p = S.project(np.array([g_ * v, w * math.cos(ph), w * math.sin(ph)]))
                glowdot(ax, p[0], p[1], col, sp * math.sin(math.pi * z) * (1.0 if g_ > 0 else 0.6), ms=9, r=2, zorder=7)
        ht = a * by(t, c(3, 'the same heat', -0.2)) * (1 - by(t, c(3, 'Fall in', 0.2)))
        if ht > 0:                                                             # the circles of imaginary time, as long as the clock is fast, close on the mirror
            for v in np.linspace(0.05, 1.3, 9):
                R = float(rate(v)) * 0.95
                q = np.linspace(0, 2 * math.pi, 60)
                p = S.project(np.column_stack([np.full(60, v), R * np.cos(q), R * np.sin(q)]))
                ax.plot(p[:, 0], p[:, 1], color=RED, lw=2.6, alpha=0.95 * ht, zorder=7)
            lab(ax, 13.9, 1.1, 'its heat', ht, RED, 26)
        t0, t1 = c(3, 'Fall in', 0.1), c(3, 'its own mirror image', 0.3)
        g = a * by(t, t0, 0.4)
        if g > 0:
            v = fall(min(1.0, max(0.0, (t - t0) / (t1 - t0))))
            for sg, col in ((1, GOLD), (-1, PINK)):
                q = [S.project(np.array([sg * x, 0.5 * (1 + x * x) * math.cos(0.75), 0.5 * (1 + x * x) * math.sin(0.75)])) for x in np.linspace(v, 1.42, 40)]
                q = np.array(q)
                ax.plot(q[:, 0], q[:, 1], color=col, lw=2.4, alpha=0.55 * g, zorder=7)
                glowdot(ax, q[0, 0], q[0, 1], col, g, ms=15, zorder=9)
            hit = max(0.0, t - t1)
            if 0 < hit < 0.9:
                p = S.project(np.array([0, 0.5 * math.cos(0.75), 0.5 * math.sin(0.75)]))
                ax.add_patch(mp.Circle((p[0], p[1]), 0.3 + 1.6 * hit, fill=False, ec=WHITE, lw=3 * (1 - hit), alpha=a * (1 - hit / 0.9), zorder=9))


# ================================================================================================= beats 4 - 6: the table of overlaps

def overlap(t, B):
    c = lambda i, f, d=0.0: cue(B, i, f) + d
    return keyed(t, [(c(4, 'Take two arrows', 0.0), 0.02), (c(4, 'write down', 0.3), 0.20), (c(4, 'their Gram', 0.2), 0.50), (c(4, 'It knows', 0.0), 0.28), (c(5, 'Let the overlap', 0.0), 0.28), (c(5, 'across the mirror', 0.2), 0.93),
                     (c(5, 'Push it past', 0.2), 0.96), (c(5, 'it opens', 0.5), 1.45), (c(5, 'have gone negative', 0.5), 1.80), (c(5, 'the Krein index', 0.0), 1.30), (B.e(5) - 0.1, 1.45)])


def conic(c, U):
    """The mixtures of squared length one, (1 + c) S^2 + (1 - c) D^2 = 1, D across the mirror and S along it, as branches."""
    if c < 1 - 1e-6:
        q = np.linspace(0, 2 * math.pi, 400)
        return [(U * np.cos(q) / math.sqrt(1 - c), U * np.sin(q) / math.sqrt(1 + c))]
    d = np.linspace(-5, 5, 300) / U
    y = U * np.sqrt((1 + (c - 1) * d * d) / (1 + c))
    return [(U * d, y), (U * d, -y)]


def wedges(ax, cx, cy, c, L, a, clip=None, col=NEG):
    """The directions of negative squared length: |D| > |S| times the root of (1 + c)/(c - 1)."""
    if a <= 0 or c <= 1:
        return
    k = math.sqrt((c - 1) / (c + 1))
    for s in (-1, 1):
        p = mp.Polygon([(cx, cy), (cx + s * L, cy + k * L), (cx + s * L, cy - k * L)], closed=True, fc=col, ec='none', alpha=0.24 * a, zorder=1.5)
        ax.add_patch(p)
        if clip is not None:
            p.set_clip_path(clip)
        for g in (-1, 1):
            h, = ax.plot([cx, cx + s * L], [cy, cy + g * k * L], color=col, lw=1.8, alpha=0.8 * a, zorder=2)
            if clip is not None:
                h.set_clip_path(clip)


def part_gram(fig, t, B):
    a = by(t, B.s(4) + 0.3, 0.8)
    c = lambda i, f, d=0.0: cue(B, i, f) + d
    out = by(t, c(6, 'Some theories', -0.3), 0.8)
    if a <= 0 or out >= 1:
        return
    a *= 1 - out
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    g = overlap(t, B)
    U = 2.35
    real = 1 - by(t, c(5, 'real arrows', 0.2), 0.7)
    six = by(t, B.s(6) - 0.1, 0.7)
    box = mp.Rectangle((4.35, 0.75), 7.3, 7.6, transform=ax.transData)
    # the two arrows, mirror images, and their mixture of length one
    aside = by(t, c(4, 'It knows', -0.9), 1.3)
    ox, oy, R = lerp(8.0, 2.45, aside), lerp(1.7, 3.1, aside), lerp(4.6, 2.1, aside)
    ph = 0.5 * math.acos(min(1.0, g))
    la = a * (1 - six)
    ax.plot([ox, ox], [oy - 0.9, oy + 3.9], color=YELLOW, lw=1.8, alpha=0.55 * la * aside, zorder=2)
    for s_, col, w in ((1, GOLD, by(t, B.s(4) + 0.3)), (-1, BLUE, by(t, c(4, 'image can', 0.0), 0.8))):
        arrow(ax, ox, oy, ox + s_ * R * math.sin(ph) * w, oy + R * math.cos(ph) * w, la * w * lerp(0.25, 1, real), col, lw=4.6, head=26, zorder=5)
    dif = la * by(t, c(5, 'Let the overlap', -0.2)) * real
    ax.plot([ox - R * math.sin(ph), ox + R * math.sin(ph)], [oy + R * math.cos(ph)] * 2, color=RED, lw=3.0, ls=(0, (3, 2)), alpha=dif, zorder=4)
    lab(ax, ox, 1.45, 'no such arrows', la * by(t, c(5, 'real arrows', 0.1)), RED, 26)
    # the plane of the mixtures: how much of the one, how much of the other
    pl = a * by(t, c(4, 'It knows', -0.2))
    if pl > 0:
        for s_, col in ((1, GOLD), (-1, BLUE)):
            h, = ax.plot([CX - s_ * 3.6, CX + s_ * 3.6], [CY - 3.6, CY + 3.6], color=col, lw=1.6, alpha=0.40 * pl * (1 - six), zorder=2)
        wedges(ax, CX, CY, g, 3.65, pl, clip=box)
        dr = by(t, c(4, 'every mixture', 0.0), 3.4)
        for x, y in conic(g, U):
            if g < 1:
                k = max(2, int(round(dr * len(x))))
                x, y = x[:k], y[:k]
            h = ax.plot(CX + x, CY + y, color=WHITE, lw=3.6, alpha=pl * (1 - 0.6 * six), zorder=5, solid_capstyle='round')
            h[0].set_clip_path(box)
        if g < 0.9 and dr > 0:                                                # one mixture: a point here, an arrow there, always of length one
            q = 2 * math.pi * dr if dr < 1 else 0.9 * (t - c(4, 'every mixture') - 3.28) 
            D_, S_ = math.cos(q) / math.sqrt(1 - g), math.sin(q) / math.sqrt(1 + g)
            glowdot(ax, CX + U * D_, CY + U * S_, WHITE, pl * real, ms=12, zorder=7)
            vx, vy = math.sqrt(2) * D_ * math.sin(ph), math.sqrt(2) * S_ * math.cos(ph)
            arrow(ax, ox, oy, ox + R * vx, oy + R * vy, la * by(t, c(4, 'every mixture', 0.0)) * real, WHITE, lw=3.0, head=20, zorder=6)
        n = pl * by(t, c(5, 'squared', -0.4)) * (1 - six)
        lab(ax, CX + 2.75, CY + 0.02, 'negative', n, RED, 28)
        lab(ax, CX - 2.75, CY + 0.02, 'negative', n, RED, 28)
    # the table
    ta = la * by(t, c(4, 'write down', 0.0))
    if ta > 0:
        bx, bz, e = 12.55, 4.95, 1.22
        for i in range(2):
            for j in range(2):
                f = ta * by(t, c(4, 'write down', 0.1) + 0.35 * (2 * i + j), 0.4)
                v = 1.0 if i == j else g
                ax.add_patch(mp.Rectangle((bx + e * j, bz + e * (1 - i)), e - 0.08, e - 0.08, fc=mix('#1b2740', WHITE if i == j else (TEAL if g < 1 else RED), 0.20 + 0.25 * min(v, 1.4)), ec=GREY,
                                          lw=1.4, alpha=0.9 * f, zorder=4))
                lab(ax, bx + e * (j + 0.47), bz + e * (1 - i) + 0.57, '1' if i == j else f'{g:.2f}', f, WHITE, 28)
        for j, col in enumerate((GOLD, BLUE)):                                # which arrow each row and column belongs to
            arrow(ax, bx + e * (j + 0.47) - 0.16 * (1 - 2 * j), bz + 2 * e + 0.12, bx + e * (j + 0.47) + 0.16 * (1 - 2 * j), bz + 2 * e + 0.58, ta, col, lw=3.0, head=14)
            arrow(ax, bx - 0.46 - 0.16 * (1 - 2 * j) + 0.1, bz + e * (1 - j) + 0.35, bx - 0.46 + 0.16 * (1 - 2 * j) + 0.1, bz + e * (1 - j) + 0.81, ta, col, lw=3.0, head=14)
        lab(ax, bx + e, 8.3, 'the Gram matrix', ta * by(t, c(4, 'Gram matrix', -0.1)), WHITE, 28)
    # what the table says of the two special directions
    ba = la * by(t, c(5, 'Let the overlap', 0.0))
    if ba > 0:
        y0 = 2.35
        ax.plot([12.2, 15.3], [y0, y0], color=GREY, lw=1.8, alpha=ba, zorder=4)
        for x, v, nm in ((13.0, 1 + g, 'along'), (14.5, 1 - g, 'across')):
            ax.add_patch(mp.Rectangle((x - 0.38, y0 + min(0, 0.85 * v)), 0.76, abs(0.85 * v), color=POS if v > 0 else NEG, alpha=0.92 * ba, lw=0, zorder=5))
            lab(ax, x, y0 + (0.3 if v < 0 else -0.35), nm, ba, WHITE, 24)
        lab(ax, 13.75, 1.12, 'Krein index: one', ba * by(t, c(5, 'the Krein index', -0.1)), RED, 28)
    # Born's rule: a state is an arrow, its squared length the chance
    if six > 0:
        al = keyed(t, [(c(6, 'Quantum mechanics', 0.2), 0.0), (c(6, 'into chances', 0.0), 0.30), (c(6, "Max Born's rule", 0.4), 0.55), (c(6, "A chance can't", -0.1), 0.62),
                       (c(6, 'be negative', 0.3), 1.36), (c(6, 'a ghost', 0.4), math.pi / 2)])
        v = (1 + g) * math.cos(al) ** 2 + (1 - g) * math.sin(al) ** 2
        col = GOLD if v > 0 else RED
        ga = a * ease(2 * six - 1)
        arrow(ax, CX, CY, CX + 3.2 * math.sin(al), CY + 3.2 * math.cos(al), ga, col, lw=5.0, head=30, zorder=8)
        y0 = 3.6
        ax.plot([12.5, 15.1], [y0, y0], color=GREY, lw=1.8, alpha=ga, zorder=4)
        ax.add_patch(mp.Rectangle((13.3, y0 + min(0, 1.45 * v)), 1.0, abs(1.45 * v), color=col, alpha=0.92 * ga, lw=0, zorder=5))
        lab(ax, 13.8, 7.75, 'its chance', ga, WHITE, 28)
        lab(ax, 13.8, y0 + 0.4, 'below zero', ga * by(t, c(6, 'be negative', 0.2)), RED, 26)
        gh = by(t, c(6, 'a ghost', -0.2))
        lab(ax, CX + 3.2 * math.sin(al) + 0.3, CY + 3.2 * math.cos(al) + 0.28, 'a state', ga * (1 - by(t, c(6, 'be negative', -0.3))), GOLD, 28, ha='left')
        lab(ax, 2.35, CY, 'a ghost', ga * gh, RED, 40)


def part_carriers(fig, t, B):
    """The two crossings of a quadratic: down at the one, up at the other; so one over the curve has two poles of opposite sign."""
    c = lambda f, d=0.0: cue(B, 6, f) + d
    a = by(t, c('Some theories', 0.0), 0.8) * (1 - by(t, B.s(7) - 0.1, 0.7))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    y0, k = 4.4, 0.42
    g = keyed(t, [(c('Some theories', 0.2), 0.02), (c('a second carrier', 0.2), 2.35)]) + 0.22 * math.sin(1.7 * (t - c('a second carrier', 0.2))) * by(t, c('a second carrier', 0.2), 1.0)
    ax.plot([0.8, 15.2], [y0, y0], color=GREY, lw=2.0, alpha=0.8 * a, zorder=2)
    x = np.linspace(-6.2, 6.2, 500)
    y = k * (x * x - g * g)
    m = np.abs(y) < 3.7
    glow(ax, CX + x[m], y0 + y[m], WHITE, a, lw=3.4, r=2, zorder=4)
    dn, up = by(t, c('once down', -0.3)), by(t, c('once up', -0.3))
    sl = 2 * k * g
    bx = keyed(t, [(c('a curve crosses', -0.2), -3.9), (c('once down', 0.2), -g), (c('once up', 0.1), g), (c('So the two', 0.2), 3.7)])
    glowdot(ax, CX + bx, y0 + k * (bx * bx - g * g), WHITE, a * by(t, c('a curve crosses', -0.2), 0.4) * (1 - by(t, c('So the two', 0.1), 0.5)), ms=14, zorder=9)
    for s_, f, col in ((-1, dn, RED), (1, up, GOLD)):
        glowdot(ax, CX + s_ * g, y0, mix(WHITE, col, f), a * by(t, c('a second carrier', 0.0)), ms=17, zorder=7)
        n = math.hypot(1, sl)
        dx, dy = 1.05 / n, s_ * sl * 1.05 / n
        arrow(ax, CX + s_ * g - dx, y0 - dy, CX + s_ * g + dx, y0 + dy, a * f, col, lw=5.0, head=28, zorder=8)
    lab(ax, CX - g - 1.75, y0 + 0.95, 'down', a * dn, RED, 28)
    lab(ax, CX + g + 1.2, y0 - 0.5, 'up', a * up, GOLD, 28)
    op = by(t, c('So the two count', -0.2), 0.9)
    if op > 0:                                                                 # each carrier's share of one over the curve
        for s_, col in ((-1, RED), (1, GOLD)):
            for side in (-1, 1):
                u = np.linspace(0.13, 1.9, 120) * side
                yy = s_ * 0.42 / u
                ok = np.abs(yy) < 3.5
                ax.plot((CX + s_ * g + u)[ok], (y0 + yy)[ok], color=col, lw=2.8, alpha=0.75 * op * a, zorder=5)
        lab(ax, CX - g, 1.05, '–', a * op, RED, 60)
        lab(ax, CX + g, 1.05, '+', a * op, GOLD, 60)
        lab(ax, CX - g - 0.9, 1.05, 'ghost', a * op, RED, 28, ha='right')


# ======================================================================================================== beat 7: a mirror hidden in it

def part_hidden(fig, t, B):
    a = by(t, B.s(7) + 0.1, 0.8) * (1 - by(t, B.s(8) - 0.1, 0.7))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    c = lambda f, d=0.0: cue(B, 7, f) + d
    y0, L = 5.0, 2.0
    fl = keyed(t, [(c('looks the same', -0.4), 0.0), (c('in the mirror, up', 0.3), 1.0), (c('up to pieces', 0.3), 1.0), (c('of length zero', 0.6), 2.0), (c('no chance', 0.4), 2.0), (c("That's proved", 0.3), 3.0), (c("That's proved", 0.7), 3.0), (c('lowest order', 0.5), 4.0)])
    sg = math.cos(math.pi * fl)                                                  # the trade: left for right
    nul = by(t, c('Those pieces add', 0.0), 0.9)
    lens = (1.55, 1.05)
    for j, x in enumerate((3.0, 8.0, 13.0)):
        f = a * by(t, B.s(7) + 0.2 + 0.25 * abs(j - 1), 0.6)
        wedges(ax, x, y0, 1e6, L, f)
        if j != 1:
            glow(ax, [x, x], [y0 - L, y0 + L], YELLOW, f * by(t, c('a mirror hidden', -0.1)), lw=2.6, r=2, zorder=3)
        m = f * by(t, c('What you can measure', -0.2))
        w0 = f * (1 - by(t, c('What you can measure', -0.3), 0.5))
        th = 0.5 + 1.5 * j + (1.5 + 0.25 * j) * (t - B.s(7))
        ro = 1.5 / max(1.0, 0.8 + 0.5 * abs(math.sin(th)))
        arrow(ax, x, y0, x + ro * math.sin(th), y0 + ro * math.cos(th), w0, RED if abs(math.sin(th)) > abs(math.cos(th)) else GOLD, lw=4.6, head=24, zorder=6)
        if j < 2:
            arrow(ax, x, y0, x, y0 + lens[j], m, GOLD, lw=5.2, head=28, zorder=6)
        else:
            z = m * by(t, c('What you can measure', 0.2)) * (1 - 0.8 * nul)
            arrow(ax, x, y0, x + 1.35 * sg, y0 + 1.35, z, WHITE, lw=4.2, head=24, zorder=6)
            lab(ax, x, y0 - 2.45, 'length zero', z * by(t, c('up to pieces', 0.2)), WHITE, 26)
    if 0.02 < fl % 1.0 < 0.98:
        for x in (3.0, 8.0, 13.0):
            flip_arrow(ax, (x - 1.3, y0 + 2.25), (x + 1.3, y0 + 2.25), a * math.sin(math.pi * (fl % 1.0)), rad=-0.28, lw=3.0, head=22)
    nm = a * by(t, c('a mirror hidden', 0.2)) * (1 - by(t, c('looks the same', 0.0)))
    lab(ax, 8.0, 8.5, 'written as two fields, it trades them', nm, YELLOW, 26)
    # the chance: the squares of what lies along the mirror
    ca = a * by(t, c('up to pieces', -0.3))
    if ca > 0:
        X = 4.4
        for l in lens:
            w = 1.9 * l * l * by(t, c('up to pieces', -0.2), 0.7)
            ax.add_patch(mp.Rectangle((X, 1.35), w, 0.55, fc=GOLD, ec=BG, lw=1.5, alpha=0.95 * ca, zorder=5))
            X += w
        lab(ax, X + 0.25, 1.62, '+ 0', ca * by(t, c('add nothing', -0.2)), WHITE, 32, ha='left')
        ax.plot([4.4, 4.4], [1.1, 2.15], color=GREY, lw=2.2, alpha=ca, zorder=5)
        lab(ax, 4.15, 1.62, 'its chance', ca, WHITE, 26, ha='right')
    lab(ax, 8.0, 8.5, 'proved to lowest order', a * by(t, c("That's proved", 0.0)), GREEN, 28)
    lab(ax, 15.3, 0.98, 'schematic', a, GREY, 20, ha='right')


# ================================================================================================================== beats 8 - 10: zeta

STRIP, SW = 2.55, 1.55                                 # the strip of the zeros on the left: the place of its line, and half its width
FOOT = 1.40
zy = lambda g: 1.62 + (g - 12.0) * 0.297


def part_zeros(fig, t, B):
    a = by(t, B.s(8) + 0.0, 0.9)
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    c = lambda i, f, d=0.0: cue(B, i, f) + d
    d = D()
    ten = by(t, B.s(10) - 0.2, 1.1)
    end = 1 - by(t, c(10, 'the tones of', 0.45), 0.8)
    dl = keyed(t, [(c(9, 'Slide the pair', 0.0), 0.32), (c(9, 'Now they agree', 0.1), 0.0)])
    # the strip, its line at one half, the zeros on it, and the pair that would be off it
    sa = a * (1 - ten)
    ax.add_patch(mp.Rectangle((STRIP - SW, FOOT), 2 * SW, 8.15 - FOOT, fc='#161d2e', ec='none', alpha=sa, zorder=1))
    glow(ax, [STRIP, STRIP], [FOOT, 8.15], YELLOW, sa, lw=2.6, r=2, zorder=2)
    for x, s_ in ((STRIP - SW, '0'), (STRIP + SW, '1')):
        ax.plot([x, x], [FOOT, 8.15], color=DIM, lw=1.4, alpha=sa)
        lab(ax, x, 1.02, s_, sa, GREY, 24)
    lab(ax, STRIP, 1.02, '½', sa * by(t, c(8, 'one half', -0.2)), YELLOW, 28)
    for j, z in enumerate(ZEROS):
        f = by(t, c(8, 'a zero of zeta', -0.6) + 0.1 * j, 0.5)
        x = lerp(STRIP, CX, ten)
        glowdot(ax, x, zy(z), GOLD, a * f * end, ms=11 + 2.5 * ten * math.sin(5.0 * t + 1.7 * j), r=2, zorder=9)
        if ten > 0.5:                                                           # each one rings, on its own mirror
            u = np.linspace(-1, 1, 90)
            amp = 0.16 * math.cos((2.0 + 0.16 * z) * (t - B.s(10))) * ease(2 * ten - 1) * a * end
            ax.plot(CX + 2.6 * u, zy(z) + amp * np.cos(math.pi * u / 2) * np.sin(z * 0.30 * u * 3), color=GOLD, lw=2.0, alpha=0.6 * a * end * ease(2 * ten - 1), zorder=6)
    pr = sa * by(t, c(8, 'stood off it', -0.4)) * (1 - by(t, c(9, 'So the Riemann', 0.2), 0.9))
    if pr > 0:
        x1, x2 = STRIP + 2 * SW * dl, STRIP - 2 * SW * dl
        pa = by(t, c(8, 'a partner', -0.3))
        ax.plot([STRIP, lerp(STRIP, x1, 1)], [zy(HGT)] * 2, color=RED, lw=2.2, alpha=pr, zorder=5)
        ax.plot([STRIP, lerp(STRIP, x2, pa)], [zy(HGT)] * 2, color=RED, lw=2.2, alpha=pr * pa, zorder=5)
        on = ease(1 - dl / 0.04)
        glowdot(ax, x1, zy(HGT), mix(RED, GOLD, on), pr, ms=15, zorder=9)
        glowdot(ax, x2, zy(HGT), mix(RED, GOLD, on), pr * pa * (1 - on), ms=15, zorder=9)
        lab(ax, STRIP, 8.5, 'suppose', pr * (1 - by(t, c(9, 'So the Riemann', 0.0))), RED, 26)
    # the plane of the readings: along the mirror what the two share, across it how they differ
    pl = a * by(t, B.s(8) + 0.5, 0.9) * (1 - ten)
    if pl > 0:
        L = 3.45
        wedges(ax, CX, CY, 1e6, L, pl * (1 - 0.75 * by(t, c(9, 'nothing is left', 0.0), 0.9)))
        P = d['P']
        i = np.interp(dl, DS, np.arange(len(DS)))
        k = min(int(i), len(DS) - 2)
        p = P[:, k] + (P[:, k + 1] - P[:, k]) * (i - k)
        n = len(p)
        t0, t1 = c(8, 'you get a point', -0.2), c(8, 'A ghost', 0.3)
        first = 1.1                                                             # the first wave is shown slowly, then they come in a stream
        born = t0 + first * (np.arange(n) > 0) + (t1 - t0 - first) * (np.arange(n) / n) ** 0.8 * (np.arange(n) > 0)
        al = np.clip((t - born) / 0.25, 0, 1)
        neg = np.abs(p[:, 0]) > np.abs(p[:, 1])
        X, Y = CX + 0.95 * L * p[:, 0], CY + 0.95 * L * p[:, 1]
        for sel, col in ((neg, RED), (~neg, GOLD)):
            if sel.any():
                C = np.column_stack([np.broadcast_to(rgb(col), (sel.sum(), 3)), al[sel] * pl])
                ax.scatter(X[sel], Y[sel], s=70, c=C, lw=0, zorder=7)
                C[:, 3] *= 0.22
                ax.scatter(X[sel], Y[sel], s=260, c=C, lw=0, zorder=6)
        j = int(np.nonzero(al > 0)[0][-1]) if (al > 0).any() else 0
        if t < t1 + 0.4:
            f = pl * by(t, t0, 0.3) * (1 - by(t, t1 + 0.1, 0.3))
            ax.plot([CX, X[j]], [CY, CY], color=RED, lw=4.0, alpha=f, zorder=7.5)
            ax.plot([CX, CX], [CY, Y[j]], color=GOLD, lw=4.0, alpha=f, zorder=7.5)
            ax.plot([CX, X[j], X[j]], [Y[j], Y[j], CY], color=GREY, lw=1.4, ls=(0, (3, 3)), alpha=f, zorder=7)
            glowdot(ax, X[j], Y[j], WHITE, f, ms=13, zorder=8)
        # the wave in use
        wv = pl * by(t, c(8, 'any test wave', -0.4))
        jj = int(6.0 * max(0.0, t - c(9, 'whatever wave', 0.0))) % n if t > c(9, 'whatever wave', 0.0) else (j if t < t1 + 0.4 else n - 1)
        T, W = d['T'], d['W'][jj]
        W = W / np.abs(W).max()
        yw = 6.95
        ax.plot([12.35, 15.35], [yw, yw], color=DIM, lw=1.2, alpha=wv)
        m = np.abs(T) < 5.2
        ax.plot(13.85 + 1.5 * T[m] / 5.2, yw + 0.72 * W[m], color=TEAL, lw=1.3, alpha=wv, zorder=5)
        lab(ax, 13.85, 8.05, 'a test wave', wv, TEAL, 28)
        if t > c(9, 'whatever wave', 0.0):
            glowdot(ax, X[jj], Y[jj], WHITE, pl, ms=13, zorder=8)
        lab(ax, CX + 0.35, 8.15, 'agree', pl * by(t, c(8, 'how the two agree', -0.1)), GOLD, 28, ha='left')
        lab(ax, CX + 2.55, CY - 0.02, 'differ', pl * by(t, c(8, 'how they differ', -0.1)) * (1 - by(t, c(8, 'what differs counts', -0.4))), WHITE, 28)
        mi = pl * by(t, c(8, 'what differs counts', 0.0)) * (1 - by(t, c(9, 'Now they agree', 0.0)))
        for sg in (-1, 1):
            lab(ax, CX + 2.5 * sg, CY, 'minus', mi, WHITE, 30)
        # the table of the pair: each reading is multiplied by its partner's, none by itself; on the line the partner is the zero itself
        tb, one = pl * by(t, c(8, 'balance each', -0.1)), by(t, c(9, 'Now they agree', 0.0), 0.7)
        two, one = ease(1 - 2 * one), ease(2 * one - 1)                          # the two go before the one comes
        if tb > 0:
            e, bx, bz = 0.86, 13.85 - 0.86, 4.25
            for i in range(2):
                for j in range(2):
                    f = tb * two
                    v = int(i != j)
                    ax.add_patch(mp.Rectangle((bx + e * j, bz + e * (1 - i)), e - 0.06, e - 0.06, fc=mix('#1b2740', RED, 0.55 * v), ec=GREY, lw=1.3, alpha=0.9 * f, zorder=4))
                    lab(ax, bx + e * (j + 0.47), bz + e * (1 - i) + 0.40, str(v), f, WHITE, 28)
            ax.add_patch(mp.Rectangle((13.85 - e / 2, bz + e / 2), e - 0.06, e - 0.06, fc=mix('#1b2740', GOLD, 0.5), ec=GREY, lw=1.3, alpha=0.9 * tb * one, zorder=4))
            lab(ax, 13.85 - 0.03, bz + e / 2 + 0.40, '1', tb * one, WHITE, 28)
            lab(ax, 13.85, 3.85, 'each times its partner', tb * two, WHITE, 22)
            lab(ax, 13.85, 3.85, 'its own partner', tb * one, WHITE, 22)
        lab(ax, 13.85, 3.0, 'index one', pl * by(t, c(8, 'Index one', -0.1)) * (1 - by(t, c(9, 'Now they agree', -0.4))), RED, 32)
        lab(ax, 13.85, 3.0, 'index zero', pl * by(t, c(9, 'nothing is left', 0.0)), GOLD, 32)
    lab(ax, 13.85, 2.2, 'no ghosts: proved', a * by(t, c(9, 'no ghosts', -0.1)) * (1 - ten), GREEN, 28)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    if t < 0.62 or t > B.e(10) + 0.42:                                        # the picture both neighbours share
        mirror(cam(fig, 8, 4.5, 9))
        return
    part_hole(fig, t, B)
    if t > B.s(4) - 0.2:
        mirror(cam(fig, 8, 4.5, 9, zorder=1.5))
    part_gram(fig, t, B)
    part_carriers(fig, t, B)
    part_hidden(fig, t, B)
    part_zeros(fig, t, B)
    ax = cam(fig, 8, 4.5, 9, zorder=20)
    heading(ax, TITLE, B.q(0, 0.6, 0.6) * (1 - B.q(1, 0.0, 0.8)))
