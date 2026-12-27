"""Points on a curve: chord and tangent, then the original experiment of Birch and Swinnerton-Dyer.

The idea: solutions in fractions are a global thing, hard to exhaust. Reduce them modulo a prime and each one leaves a shadow on a small
grid, where counting is easy. A curve with more independent points looks crowded at prime after prime, so the product of (points over
prime) climbs, and its slope on Birch and Swinnerton-Dyer's own axes is the rank. The viewer should leave with: a fact about the whole
curve can be read one prime at a time, and the flatness of one function at its centre is the same number.

The four curves are the ones of smallest conductor with rank 0, 1, 2, 3, all of the shape y^2 + y = a cubic:
11a3 (x^3 - x^2), 37a1 (x^3 - x), 389a1 (x^3 + x^2 - 2x), 5077a1 (x^3 - 7x + 6).

Claims:
- a line through two fraction points of a cubic with whole coefficients meets it a third time in a fraction point -> classical (the sum of
  the three roots is rational); every chord drawn is computed from that rule in exact fractions (`add`): on 37a1, aP and bP give (a + b)P for the
  pairs in STEPS, then P and nP for n up to 35; in beat 3 the same rule on all four curves
- the number of digits of the n-th multiple grows like n^2 -> classical (the canonical height is a quadratic form); in the tree
  `RH.MordellWeil.canon` (Alpoge's height), its zeros are the torsion points; the digits drawn are the numerators of x(nP), n = 1..36,
  computed by Sage, drawn as one bar a point with the newest written out, and the outline is height(P) n^2 / log 10
- the rank is the number of independent starting points, points of finite order (the handful) set aside; finitely many build everything ->
  Mordell-Weil,
  `WeierstrassCurve.Affine.fg_point_of_numberField` (Vendor/Whole/Dec19/MordellWeil/Stoll)
- 11a3 has four fraction points and the point at infinity, nothing else; ranks 0, 1, 2, 3 -> computed (Sage)
- every fraction point leaves a shadow modulo a prime (its reduction) -> classical; on the grid of 5 all solutions drawn are shadows of the
  whole-number points drawn; the fraction points that fall on it are reduced exactly (denominators not divisible by 5)
- the slope of log(product of N_p/p over p <= X) against log log X is about the rank -> the experiment of Birch and Swinnerton-Dyer (1965),
  recomputed here for p < 10^6. As a limit law it is NOT what is proved (it would also need more than the rank statement); on screen the
  dashed guides have slopes exactly 0, 1, 2, 3 and the voice says "about"
- the order of vanishing of L(E, s) at the centre is the rank, for every elliptic curve over Q ->
  `RH.DensityFunctional.weakBSD_rat`, `order_curveL_eq_finrank` (Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean:44, 49), from
  `WeierstrassCurve.Affine.Rat.weakBSD` (Ports/OpenaiErh/OAI/NumberTheory/BSD/WeakBSD.lean)
- the rank is a residue of the counts at the primes ("read one prime at a time") -> `rank_density_curve_unconditional` (same file :55)
- flipping about the centre keeps the function or changes its sign, and the sign is (-1)^rank -> `sign_eq_neg_one_pow_rank`
  (WeakBSDApplied.lean:188); drawn: the completed function on the real axis, computed (Sage, Dokchitser), scaled to 1 at the right edge
- over the primes the misses (how far each count is from one point an hour, over or short) all but cancel: added up to x, each weighed by the logarithm of its prime,
  they come to at most a constant times x log^2 x, against about x^(3/2) if they all pulled one way ->
  Vendor/Whole/Dec26/CurveExplicit/CurvePrimeSum.lean:240 `curve_trace_sum_bound`, every elliptic curve over Q, no hypothesis. "All but": the little that is left is
  what the next beat collects. On screen the bars are the misses over 2 sqrt(p), their largest possible size (Hasse), for p < 3000, and the yellow line ("what is left") is the
  weighed sum so far over its largest possible size -> computed (Sage)
- a right triangle with fraction sides and area n exists exactly when y^2 = x^3 - n^2 x has infinitely many fraction points -> classical; from the statement above ->
  Vendor/Whole/Dec25/CongruentNumbers/SixModEight.lean:138 `isCongruent_of_mod_eight`: every squarefree n that leaves 5, 6 or 7 on division by 8 is such an area.
  Every whole number that does: write n = s^2 m with m squarefree; 4 does not divide n, so s is odd, s^2 leaves 1, and m leaves what n leaves; stretch the triangle of m
  by s -> classical, one line, not written in Lean. "Part of": the other remainders are not settled here
- the three triangles, sides (3/2, 20/3, 41/6), (3, 4, 5), (24/5, 35/12, 337/60) with areas 5, 6, 7 -> classical (Fibonacci's for 5), checked in exact fractions
  when the module loads
- the size of the first nonzero coefficient is predicted by the full formula, whose proof is open in general -> not claimed by the source (paper, section 1)
Changed from the last cut: the counting experiment is now the centre of the section (it was missing); the L-function is shown as the same
number read as flatness, on the completed function so the mirror is visible; "that is now proved" now says which part.
Brought up to date 26 December: the misses cancel (end of beat 5); the triangles (beat 9). What was beat 8 is now 8 to 10, and the hand-over is beat 11.
Refined 26 December: the chord rule runs again and again, in exact fractions, through four beats; the camera goes into the centre to show
flatness; starts on the last curve of the section before and ends on the first grid of the next.
"""
from fractions import Fraction
from kit import *
from engine import cue as word_at

TITLE = 'Points on a curve'
BEATS = [
    "Here's another equation, and its curve. Of all the points on it, how many have fractions for coordinates?",
    "Start with two that do. The line through them meets the curve a third time. Flip that point over, and go again. "
    "Two fractions leave the third no choice, so every new point is a fraction too.",
    ("The points keep coming, but they take more and more digits to write. The digits grow like the square of the step.", 0.5),
    ("On some curves you run dry after a handful. On others, apart from a handful like that, one starting point builds everything, or you "
     "need two, or three, or more. "
     "That number is the rank.", 0.4),
    ("In the nineteen sixties, Birch and Swinnerton-Dyer tried something easier. Wrap the numbers around a clock with a prime number of "
     "hours. Every fraction point leaves a shadow on the clock.", 0.4),
    ("So a curve with many of them should look crowded, at one prime after another. But only just: some counts run over, some fall short, and over all the "
     "primes the misses all but cancel.", 0.4),
    ("Divide each count by its prime, and multiply as you go. Four curves, and four slopes. Each slope is about the rank.", 0.9),
    ("One function gathers all of those counts, and at its centre the rank is how flat it lies. Rank zero misses the axis. "
     "One crosses it. Two touches and turns back. Three flattens as it passes through.", 0.3),
    "That these two numbers always agree is the part of the conjecture that's now proved, and checked by machine.",
    ("It settles part of an ancient puzzle: which whole numbers are the area of a right triangle with fraction sides? Every one that leaves five, six or seven "
     "when you divide it by eight.", 0.4),
    "Birch and Swinnerton-Dyer also predicted how steep that first bend is, and that part is still open in general.",
    ("So a fact about the whole curve can be read one place at a time. Physics does the same.", 0.8),
]



def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def ease_lin(x):
    return min(1.0, max(0.0, x))


RANK = ['#8b93a5', '#8fc7c0', '#e8b04a', '#ff8f45']                     # rank 0, 1, 2, 3: from cool to warm
CURVES = [('11a3', (0, -1, 0, 0)), ('37a1', (0, 0, -1, 0)), ('389a1', (0, 1, -2, 0)), ('5077a1', (0, 0, -7, 6))]
EQ = [r'$y^2+y=x^3-x^2$', r'$y^2+y=x^3-x$', r'$y^2+y=x^3+x^2-2x$', r'$y^2+y=x^3-7x+6$']
CUB = [np.array([1.0, a2, a4, a6]) for _, (_, a2, a4, a6) in CURVES]      # y^2 + y = x^3 + a2 x^2 + a4 x + a6
GEN = [[], [(0, 0)], [(-1, 1), (0, 0)], [(-2, 3), (-1, 3), (0, 2)]]        # independent starting points of each


# ------------------------------------------------------------------------------------------------------------- the data

def prepare(work):
    miss = data_path(work, 'p1_bsd_miss.npz')
    if not os.path.exists(miss):                                            # how far each count is from one point an hour: N_p - (p + 1) = -a_p
        from sage.all import EllipticCurve, prime_range
        ps = np.array([int(p) for p in prime_range(3000)], float)
        m = {}
        for k in (0, 3):
            ap = np.array([int(a) for a in EllipticCurve(CURVES[k][0]).aplist(3000)], float)
            m[f'm{k}'] = -ap / (2 * np.sqrt(ps))
            m[f'r{k}'] = np.cumsum(-ap * np.log(ps)) / np.cumsum(2 * np.sqrt(ps) * np.log(ps))
        np.savez(miss, p=ps, **m)
    out = data_path(work, 'p1_bsd.npz')
    if os.path.exists(out):
        return
    from sage.all import EllipticCurve, prime_range, cartesian_product_iterator
    d = {}
    X = 10 ** 6
    ps = prime_range(X)
    lp = np.log(np.array(ps, float))
    keep = np.unique(np.concatenate([np.arange(0, 400), np.geomspace(400, len(ps) - 1, 1500).astype(int)]))
    d['X'] = np.log(lp[keep])
    for k, (lab, _) in enumerate(CURVES):
        E = EllipticCurve(lab)
        assert E.ainvs()[0] == 0 and E.ainvs()[2] == 1 and E.rank() == k
        N, a = E.conductor(), E.aplist(X)
        num = np.array([int(p + 1 - q) if N % p else int(p - q) for p, q in zip(ps, a)], float)   # a bad prime: its nonsingular points
        d[f'Y{k}'] = np.cumsum(np.log(num) - lp)[keep]
        d[f'N{k}'] = np.array([int(p + 1 - q) for p, q in zip(ps[:15], a)])
        # fraction points of small height, as (x, y, height), nearest first
        pts = set()
        if k == 0:
            pts = {(float(T.xy()[0]), float(T.xy()[1]), 0.0) for T in E.torsion_points() if T != 0}
        else:
            G = [E(*g) for g in GEN[k]]
            r = {1: 16, 2: 5, 3: 3}[k]
            for c in cartesian_product_iterator([range(-r, r + 1)] * k):
                P = sum((ci * g for ci, g in zip(c, G)), E(0))
                if P != 0:
                    x, y = P.xy()
                    if abs(x) < 60:
                        pts.add((float(x), float(y), float(P.height())))
        d[f'P{k}'] = np.array(sorted(pts, key=lambda q: q[2]))
        # the completed function on the real axis about the centre
        L = E.lseries().dokchitser()
        u = np.linspace(-0.8, 0.8, 161)
        v = [float(N) ** ((1 + x) / 2) * (2 * math.pi) ** (-(1 + x)) * math.gamma(1 + x) * float(L(1 + x)) for x in u]
        d['u'], d[f'L{k}'] = u, np.array(v) / v[-1]
    E = EllipticCurve('37a1')
    P = E(0, 0)
    d['mult'] = np.array([[float(c) for c in (n * P).xy()] for n in range(1, 37)])
    d['digits'] = np.array([str(abs((n * P).xy()[0].numerator())) for n in range(1, 37)])
    d['h37'] = float(P.height())
    np.savez(out, **d)


@lru_cache(maxsize=None)
def D():
    z = np.load(data_path(workdir(), 'p1_bsd.npz'))
    return {k: z[k] for k in z.files}


@lru_cache(maxsize=None)
def branches(k, top=9.0):
    """The real pieces of curve k as polylines: an oval if there is one, and the open branch."""
    c = CUB[k].copy()
    c[3] += 0.25                                                          # (y + 1/2)^2 = cubic + 1/4
    r = np.roots(c)
    r = np.sort(r[np.abs(r.imag) < 1e-9].real)
    f = lambda x: np.sqrt(np.clip(np.polyval(c, x), 0, None))
    out = []
    if len(r) == 3:
        th = np.linspace(0, 2 * math.pi, 241)
        x = (r[0] + r[1]) / 2 - (r[1] - r[0]) / 2 * np.cos(th)
        out.append((x, -0.5 + np.sign(np.sin(th)) * f(x)))
    u = np.linspace(-1.9, 1.9, 401)
    x = r[-1] + u ** 2
    y = -0.5 + np.sign(u) * f(x)
    ok = np.abs(y + 0.5) < top
    out.append((x[ok], y[ok]))
    return out


def solutions(k, p):
    """The points of curve k modulo p, as an array of (x, y)."""
    x, y = np.meshgrid(np.arange(p), np.arange(p))
    c = CUB[k].astype(int)
    m = (y * y + y - (c[0] * x ** 3 + c[1] * x ** 2 + c[2] * x + c[3])) % p == 0
    return np.column_stack([x[m], y[m]])


def whole(k, lo=-4, hi=5):
    """The whole-number points of curve k with lo <= x < hi."""
    out = []
    for x in range(lo, hi):
        v = int(np.polyval(CUB[k].astype(int), x))
        out += [(x, y) for y in range(-12, 12) if y * y + y == v]
    return out


# --------------------------------------------------------------------------------------------- the rule, in exact fractions

def add(k, A, C):
    """The rule on curve k: the line through A and C (the tangent if they are one point), its third point, flipped. None is the point at infinity."""
    if A is None or C is None:
        return C if A is None else A
    (xa, ya), (xc, yc) = A, C
    _, a2, a4, _ = CURVES[k][1]
    if xa == xc:
        if ya + yc == -1:
            return None
        m = Fraction(3 * xa * xa + 2 * a2 * xa + a4) / (2 * ya + 1)
    else:
        m = Fraction(yc - ya) / (xc - xa)
    x = m * m - a2 - xa - xc
    return x, -1 - (ya + m * (x - xa))


@lru_cache(maxsize=None)
def multiples(n=16):
    """P, 2P, ..., nP on 37a1, as fractions."""
    P = (Fraction(0), Fraction(0))
    out = [None, P]
    for _ in range(n - 1):
        out.append(add(1, out[-1], P))
    return out


@lru_cache(maxsize=None)
def cascade(k):
    """The fraction points of curve k in the order the rule finds them: [(point, A, C)], A and C the two points whose chord gave it (None for a
    starting point)."""
    G = [(Fraction(x), Fraction(y)) for x, y in ([(0, 0)] if k == 0 else GEN[k])]
    if k == 0:                                                            # five points in a ring: P, 2P, 3P, 4P, infinity, and P again
        out, Q = [(G[0], None, None)], G[0]
        for _ in range(4):
            R = add(0, Q, G[0])
            out.append((R, Q, G[0]))
            Q = R
        return out
    r = {1: 13, 2: 4, 3: 2}[k]
    vec = [tuple(c) for c in np.array(np.meshgrid(*[np.arange(-r, r + 1)] * k)).reshape(k, -1).T.tolist() if any(c)]
    vec.sort(key=lambda c: (sum(abs(v) for v in c), sum(v < 0 for v in c)))
    pt, out = {}, []
    for c in vec:
        i = max(range(k), key=lambda j: abs(c[j]))
        s = 1 if c[i] > 0 else -1
        e = G[i] if s > 0 else (G[i][0], -1 - G[i][1])
        if sum(abs(v) for v in c) == 1:
            pt[c] = e
            out.append((e, None, None))
            continue
        b = tuple(v - s * (j == i) for j, v in enumerate(c))
        pt[c] = add(k, pt[b], e)
        out.append((pt[c], pt[b], e))
    return out


def chord(ax, k, T, A, C, a, box, lw=2.0, grow=1.0, color=WHITE):
    """The line of the rule through A and C on curve k, cut to `box` = (left, right, low, high), and the flip of its third point."""
    if a <= 0.02:
        return
    R = add(k, A, C)
    (x1, y1), (x2, y2) = (map(float, put(T, float(q[0]), float(q[1]))) for q in ((A, C) if A != C else (A, A)))
    if R is None:                                                         # the line is upright and never comes back: the point at infinity
        ax.plot([x1, x1], [max(box[2], min(y1, y2) - 0.3), lerp(max(y1, y2), box[3], grow)], color=color, lw=lw, alpha=a, zorder=2)
        return
    x3, y3 = map(float, put(T, float(R[0]), float(-1 - R[1])))
    xs = [x1, x2, x3]
    if A == C:
        m = (y3 - y1) / (x3 - x1) if abs(x3 - x1) > 1e-9 else 0.0
    else:
        m = (y2 - y1) / (x2 - x1)
    lo, hi = max(box[0], min(xs) - 0.35), min(box[1], max(xs) + 0.35)
    if abs(m) > 1e-9:
        p, q = sorted((x1 + (box[2] - y1) / m, x1 + (box[3] - y1) / m))
        lo, hi = max(lo, p), min(hi, q)
    if hi <= lo:
        return
    lo, hi = lerp(min(hi, max(lo, x1)), lo, grow), lerp(min(hi, max(lo, x1)), hi, grow)
    ax.plot([lo, hi], [y1 + m * (lo - x1), y1 + m * (hi - x1)], color=color, lw=lw, alpha=a, zorder=2, solid_capstyle='round')
    if box[0] < x3 < box[1]:
        y4 = float(put(T, float(R[0]), float(R[1]))[1])
        c, d = np.clip([y3, y4], box[2], box[3])
        ax.plot([x3, x3], [c, lerp(c, d, ease(2 * grow - 1))], color=YELLOW, lw=lw * 0.9, alpha=0.8 * a, zorder=2)


# ---------------------------------------------------------------------------------------------------------------- pieces

def put(T, x, y):
    cx, cy, sx, sy = T
    return cx + sx * np.asarray(x, float), cy + sy * np.asarray(y, float)


def curve(ax, k, T, color, a=1.0, lw=3.0, frac=1.0, lo=0.75, hi=8.3, halo=3, left=0.2, right=15.8):
    for x, y in branches(k):
        X, Y = put(T, x, y)
        X, Y = partial(X, Y, frac)
        Y = np.where((Y < lo) | (Y > hi) | (X < left) | (X > right), np.nan, Y)
        glow(ax, X, Y, color, a, lw=lw, r=halo)


def flip(ax, x, y0, y1, a, color=YELLOW, rad=0.55, lw=2.4):
    """The flip: always the same curved double arrow."""
    if a > 0:
        ax.add_patch(mp.FancyArrowPatch((x, y0), (x, y1), arrowstyle='<|-|>', mutation_scale=15, lw=lw, color=color, alpha=min(1, a),
                                        connectionstyle=f'arc3,rad={rad}', shrinkA=9, shrinkB=9, zorder=6))


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    c0, c1 = cue(B, 7, 'at its centre') - 0.1, cue(B, 7, 'Rank zero') - 0.5
    near, all4 = (8.0, 3.35, 2.3), (8.0, 4.5, 9.0)                          # into the centre and out again
    b3 = B.s(3)
    if t < c0 - 0.1:
        view = keyed(t, [(b3 + 0.9, all4), (b3 + 2.6, (5.1, 4.75, 7.3)), (cue(B, 3, 'one starting') - 0.3, (5.4, 4.75, 7.3)), (cue(B, 3, 'you need') - 0.2, (6.4, 4.7, 7.7)),
                         (cue(B, 3, 'or more') + 0.2, all4)])
    else:
        view = keyed(t, [(c0, all4), (c1 - 1.3, near), (c1 + 0.4, all4)])
    ax = cam(fig, *view)
    heading(ax, 'points on a curve', B.a(0, 0.8) * (1 - B.a(1, 0.8)))
    if t < B.e(2) + 0.9:
        chords(ax, t, B)
    if t > b3 - 0.1 and t < B.s(4) + 1.2:
        four(ax, t, B)
    if t > B.s(4) and t < B.s(6) + 1.6:
        clocks(ax, t, B)
    if t > B.s(6) and t < B.s(7):
        stack(ax, B)
    if t > B.s(6) and t < B.s(8) + 0.2:
        fan(ax, t, B)
    if t > B.s(9) - 0.1 and t < B.s(10) + 0.9:
        triangles(ax, t, B)
    if t > B.s(8) and t < B.s(11) + 0.9:
        agree(ax, t, B)
    if t > B.s(11):
        handover(ax, t, B)


# ---------------------------------------------------------------------------------------------- beats 0 to 2: the cascade

BIG, SIDE = (6.75, 4.75, 2.6, 0.93), (3.35, 4.75, 1.72, 0.86)
SLOT = [(2.2 + 3.87 * k, 5.3) for k in range(4)]
SMALL = [(-0.55, 1.05, 0.50), (-0.75, 0.98, 0.50), (-0.25, 0.74, 0.46), (-0.32, 0.46, 0.36)]


def slot(k):
    x0, sx, sy = SMALL[k]
    return (SLOT[k][0] + x0, SLOT[k][1] + 0.5 * sy, sx, sy)


CUBIC = (8.0, 3.75, 1.5)                                                 # where the section before leaves x^3 + y^3 = 1
STEPS = [(1, 3), (1, 4), (3, 4), (3, 5), (4, 5), (4, 7), (5, 7), (5, 8), (5, 9)]      # aP and bP give (a + b)P


@lru_cache(maxsize=1)
def cubic():
    x = np.linspace(-2.6, 2.6, 4000)
    y = np.cbrt(1 - x ** 3)
    ok = np.abs(y) < 1.95
    return resample(CUBIC[0] + CUBIC[2] * x[ok], CUBIC[1] + CUBIC[2] * y[ok], 700)


def frac(q):
    """A fraction in mathtext."""
    if q.denominator == 1:
        return str(q.numerator)
    return ('-' if q < 0 else '') + rf'\frac{{{abs(q.numerator)}}}{{{q.denominator}}}'


def chord_step(ax, T, a, b, u, big=True):
    """One step of the rule, slowly: the line through aP and bP, its third point, and the flip onto (a + b)P. u in 0..1."""
    M = multiples()
    (xa, ya), (xc, yc) = (tuple(map(float, M[n])) for n in (a, b))
    m = (yc - ya) / (xc - xa)
    x3 = m * m - xa - xc                                                 # 37a1 has no x^2 term: the roots add up to m^2
    y3 = ya + m * (x3 - xa)
    lo, hi = min(xa, xc, x3) - 0.35, max(xa, xc, x3) + 0.35
    s = ease(u / 0.35)
    X = np.array([xa + (lo - xa) * s, xa + (hi - xa) * s])
    fade = 1 - ease((u - 0.86) / 0.14)
    px, py = put(T, X, ya + m * (X - xa))
    glow(ax, px, py, WHITE, 0.9 * fade, lw=2.6, r=2, zorder=2)
    for n in (a, b):
        q = put(T, *map(float, M[n]))
        ax.plot(*q, 'o', ms=22, mfc='none', mec=WHITE, mew=2.4, alpha=ease(6 * u) * fade, zorder=6)
    qx, qy = map(float, put(T, x3, y3))
    ry = float(put(T, x3, -1 - y3)[1])
    a3, f = ease((u - 0.33) / 0.10), ease((u - 0.56) / 0.22)
    if 0 < (u - 0.36) / 0.3 < 1:
        w = (u - 0.36) / 0.3
        ax.add_patch(mp.Circle((qx, qy), 0.15 + 0.7 * w, fill=False, ec=WHITE, lw=3 * (1 - w), alpha=1 - w, zorder=6))
    mid = float(put(T, 0, -0.5)[1])
    ax.plot([put(T, -1.75, 0)[0], put(T, 2.95, 0)[0]], [mid] * 2, color=YELLOW, lw=1.6, ls=(0, (6, 5)), alpha=0.6 * ease((u - 0.5) / 0.1) * fade, zorder=1)
    ax.plot([qx, qx], [qy, lerp(qy, ry, f)], color=YELLOW, lw=2.6, alpha=0.9 * (f > 0) * fade, zorder=3)
    glowdot(ax, qx, lerp(qy, ry, f), mix(WHITE, GOLD, f), a3, ms=14)
    return qx, qy


def chords(ax, t, B):
    d = D()
    mult = d['mult']
    s1, s2, s3 = B.s(1), B.s(2), B.s(3)
    out = 1 - B.a(3, 0.8)
    T = keyed(t, [(s2 - 0.3, BIG), (s2 + 1.1, SIDE), (s3, SIDE), (s3 + 1.2, slot(1))])
    whole_a = 1.0 if t < s3 + 0.8 else 1 - B.q(3, 0.8, 0.4)
    # the first second: the last curve of the section before bends into this one, and its two points come along
    u = at(t, 0.45, 1.7)
    if u < 1:
        x, y = branches(1)[1]
        X, Y = put(T, x[::-1], y[::-1])
        ok = (Y > 0.75) & (Y < 8.3) & (X < 15.8)
        glow(ax, *morph(cubic(), (X[ok], Y[ok]), (t - 0.45) / 1.7), BLUE, 1.0, lw=3.5)
        for v in ((8.0 - 5.2, 8.0 + 5.2, CUBIC[1], CUBIC[1]), (8.0, 8.0, CUBIC[1] - 2.7, CUBIC[1] + 2.7)):
            ax.plot(v[:2], v[2:], color=DIM, lw=1.2, alpha=1 - ease(2 * u))
        x, y = branches(1)[0]
        glow(ax, *partial(*put(T, x, y), at(t, 0.9, 1.4)), BLUE, 1.0, lw=3.6)
    else:
        curve(ax, 1, T, BLUE if t < s3 else mix(BLUE, RANK[1], B.a(3, 1.0)), whole_a, lw=lerp(3.6, 2.4, B.q(3, 0, 1.2)))
    for (cx, cy), n in (((0, 1), 3), ((1, 0), 1)):
        x, y = put(T, *mult[n - 1])
        glowdot(ax, lerp(CUBIC[0] + CUBIC[2] * cx, float(x), u), lerp(CUBIC[1] + CUBIC[2] * cy, float(y), u), mix(YELLOW, GOLD, u), 1.0 if t < s3 else out, ms=14)
    many = cue(B, 0, 'how many') - 0.1
    txt(ax, *map(float, put(T, 0.55, 2.75)), EQ[1], B.q(0, 1.3, 0.8) * (1 - B.q(1, 0, 0.8)), size=34, color=BLUE, ha='center')
    if t < s1 + 0.6:                                                      # a point runs along the curve; here and there it is a pair of fractions
        v = (t - 2.1) / (s1 - 0.1 - 2.1)
        if 0 < v < 1:
            x, y = (np.concatenate(q) for q in zip(*branches(1)))
            X, Y = put(T, x, y)
            ok = (Y > 0.8) & (Y < 8.2)
            X, Y = X[ok], Y[ok]
            k = int(v * (len(X) - 1))
            glowdot(ax, X[k], Y[k], WHITE, ease(8 * v) * ease(8 * (1 - v)), ms=13)
        for i, n in enumerate((8, 5, 2, 7, 9, 13, 14, 4)):
            x, y = put(T, *mult[n - 1])
            on = at(t, many + 0.16 * i, 0.3) * (1 - B.q(1, -0.4, 0.6))
            if 0.8 < y < 8.2 and x < 15.4:
                glowdot(ax, x, y, GOLD, on, ms=13 + 8 * (1 - at(t, many + 0.16 * i + 0.1, 0.5)))
    if not B.on(1):
        return
    line, flip_, again = cue(B, 1, 'The line') - 0.1, cue(B, 1, 'Flip') - 0.1, cue(B, 1, 'go again') - 0.1
    third = cue(B, 1, 'a third') - 0.1
    M = multiples()
    lab = 1 - B.q(2, 0, 0.5)
    ends_ = np.concatenate([[line, again], np.linspace(again, s2 + 0.6, len(STEPS))[1:]])
    cur = len(STEPS) - 1 if t >= ends_[-1] else int(np.searchsorted(ends_, t, side='right')) - 1
    for k in range(min(len(STEPS), cur + 1) if t >= line else 0):         # the points already found
        n = sum(STEPS[k])
        if k < cur or t >= ends_[-1]:
            glowdot(ax, *put(T, *mult[n - 1]), GOLD, out if t > s3 else 1.0, ms=13)
    if line <= t < ends_[-1]:
        a, b = STEPS[cur]
        if cur == 0:                                                       # the first one waits for its words
            w = float(np.interp(t, [line, third, third + 0.5, flip_, again], [0, 0.33, 0.5, 0.55, 1.0]))
        else:
            w = (t - ends_[cur]) / (ends_[cur + 1] - ends_[cur])
        chord_step(ax, T, a, b, w)
        new = STEPS[cur] if w > 0.7 else STEPS[cur - 1] if cur else None    # the newest point, written out
        if new:
            q = M[sum(new)]
            txt(ax, 3.6, 1.75, rf'$\left({frac(q[0])},\;{frac(q[1])}\right)$', at(t, again - 0.4, 0.4) * lab, size=44, color=GOLD, ha='center', slide=0)
    for q, s_, dx, dy in ((mult[0], r'$(0,\,0)$', -1.15, 0.62), (mult[2], r'$(-1,\,-1)$', -1.9, -0.55)):
        x, y = map(float, put(T, *q))
        txt(ax, x + dx, y + dy, s_, B.q(1, 0.0, 0.5) * (1 - at(t, again - 0.4, 0.5)), size=30, color=GOLD)
    for k, q in enumerate((mult[0], mult[2])):                            # "start with two that do"
        w = (t - s1 - 0.05 - 0.45 * k) / 1.1
        if 0 < w < 1:
            ax.add_patch(mp.Circle(tuple(map(float, put(T, *q))), 0.2 + 1.1 * w, fill=False, ec=GOLD, lw=4 * (1 - w), alpha=1 - w, zorder=6))
    x, y = map(float, put(T, 2, 2))
    txt(ax, x + 0.4, y - 0.15, r'$(2,\,2)$', at(t, third + 0.35, 0.4) * (1 - at(t, flip_ + 0.3, 0.4)), size=30)
    if t > s2:
        box = (0.4, 7.7, 0.8, 8.2)
        n0, nmax = 14, 36
        prog = n0 + (nmax - n0) * ease_lin((t - s2 - 0.6) / (B.e(2) - 0.6 - s2 - 0.6))
        for n in range(1, int(prog) + 1):
            x, y = put(T, *mult[n - 1])
            new = max(0.0, 1 - (prog - n) / 2.5) if n > n0 else 0
            if 0.8 < y < 8.25 and x < 7.9:
                glowdot(ax, x, y, mix(GOLD, WHITE, new), out * (1 if n in map(sum, STEPS) or n < 5 or n > n0 else at(t, s2 + 0.2)), ms=9 + 8 * new, r=2)
            if new > 0.02 and prog < nmax and max(abs(float(v)) for v in (*mult[n - 2], *mult[n - 1])) < 60:
                (xa, ya), (xb, yb), (xn, yn) = (put(T, *q) for q in (mult[0], mult[n - 2], mult[n - 1]))
                m = float((yb - ya) / (xb - xa))
                xm = float(xn)
                lo, hi = sorted((box[0], box[1]))
                lo, hi = max(lo, min(float(xa), float(xb), xm) - 0.3), min(hi, max(float(xa), float(xb), xm) + 0.3)
                p, q = sorted((float(xa) + (box[2] - float(ya)) / m, float(xa) + (box[3] - float(ya)) / m))
                lo, hi = max(lo, p), min(hi, q)
                if hi > lo:
                    ax.plot([lo, hi], [float(ya) + m * (lo - float(xa)), float(ya) + m * (hi - float(xa))], color=WHITE, lw=2.2, alpha=0.85 * new * out, zorder=2)
                if box[0] < xm < box[1]:
                    c_, d_ = np.clip([float(ya) + m * (xm - float(xa)), float(yn)], box[2], box[3])
                    ax.plot([xm, xm], [c_, d_], color=YELLOW, lw=2.0, alpha=0.8 * new * out, zorder=2)
        # one bar for each point, as long as the top of its fraction, and the newest one written out under them
        cx, y0, dy, w = 11.6, 7.75, 0.168, 0.2405
        ar = out * B.q(2, 0.2, 0.6)
        for n in range(1, int(prog) + 1):
            L = w * len(str(d['digits'][n - 1]))
            ax.add_patch(mp.Rectangle((cx - L / 2, y0 - dy * n - 0.062), L, 0.124, color=mix(GOLD, WHITE, max(0, 1 - (prog - n) / 2.5)), alpha=0.85 * ar, lw=0))
        ax.text(cx, y0 - dy * int(prog) - 0.42, str(d['digits'][int(prog) - 1]), color=WHITE, fontsize=23, family='DejaVu Sans Mono', ha='center', va='center', alpha=ar)
        sq = cue(B, 2, 'The digits grow') - 0.1
        nn = np.linspace(0, prog, 120) * at(t, sq, 1.6)
        ww = 0.5 * w * (float(d['h37']) * nn ** 2 / math.log(10) + 1.3)
        for sg in (-1, 1):
            glow(ax, cx + sg * ww, y0 - dy * nn, YELLOW, 0.95 * out * at(t, sq, 0.4), lw=3.0, r=2)
        txt(ax, cx, 8.2, 'the top of each fraction', out * B.q(2, 0.4, 0.8), size=24, color=GREY, ha='center')


# ------------------------------------------------------------------------------------------------- beat 3: four curves

def four(ax, t, B):
    """The same rule on four curves, one after another: on the first it goes round in a ring, on the others it never stops."""
    out = 1 - B.q(4, 0, 0.9)
    s3 = B.s(3)
    start = [s3 + 0.35, cue(B, 3, 'one starting') - 0.2, cue(B, 3, 'you need two') - 0.1, cue(B, 3, 'or three') - 0.1]
    rank = cue(B, 3, 'That number') - 0.1
    stop = [cue(B, 3, 'On others') + 0.8, cue(B, 3, 'everything') + 0.8, rank + 0.5, rank + 0.9]
    live = [0.0] * 4
    for k in range(4):
        live[k] = at(t, start[k], 0.4) * (1 - at(t, start[k + 1] - 0.2, 0.5) if k < 3 else 1)
    lit = at(t, rank - 0.6, 0.6)
    for k in range(4):
        T = slot(k)
        gone = out if k in (1, 2) else float(not B.on(4))                # curves 0 and 3 are handed to the clocks
        f = max(0.30, live[k], lit) if t > s3 + 1.0 else 1.0
        a = (B.q(3, 0.8, 0.4) if k == 1 else B.q(3, 0.1 + 0.2 * k, 0.6)) * gone * lerp(1.0, f, at(t, s3 + 0.9, 0.5))
        box = (SLOT[k][0] - 1.9, SLOT[k][0] + 1.72, 2.6, 8.2)
        curve(ax, k, T, RANK[k], a if k in (1, 2) or not B.on(4) else 0, lw=2.4 + 0.8 * live[k], lo=box[2], hi=box[3], halo=2, left=box[0], right=box[1])
        gone = max(gone, 1 - B.q(4, 0, 0.35))
        C = cascade(k)
        vis = []
        for P, A, Q in C:
            if P is None:
                vis.append(None)
                continue
            x, y = map(float, put(T, float(P[0]), float(P[1])))
            vis.append((x, y) if box[0] < x < box[1] and box[2] < y < box[3] else None)
        if k == 0:                                                        # round and round the same five points, one of them at infinity
            n = (t - start[0]) / 0.42
            for i in range(4):
                glowdot(ax, *vis[i], GOLD, ease_lin(n - i) * gone * f, ms=11, r=2)
            j = int(n)
            if n > 0 and t < rank:
                i = j % 5
                P, A, Q = C[i] if i else (C[0][0], None, None)
                if A is not None:
                    chord(ax, 0, T, A, Q, live[0] * gone, box, lw=2.6, grow=ease(2.2 * (n - j)))
                if vis[i]:
                    ax.plot(*vis[i], 'o', ms=20, mfc='none', mec=WHITE, mew=2.6, alpha=live[0] * gone, zorder=7)
        else:
            m = min(len(C), {1: 26, 2: 60, 3: 90}[k])
            prog = m * ease_lin((t - start[k]) / (stop[k] - start[k]))
            for i in range(int(prog) + 1 if prog > 0 else 0):
                if i >= m:
                    break
                new = max(0.0, 1 - (prog - i) / (3 if k == 1 else 5))
                P, A, Q = C[i]
                if A is not None and new > 0 and prog < m:
                    chord(ax, k, T, A, Q, 0.9 * new * gone, box, lw=2.2)
                if vis[i]:
                    glowdot(ax, *vis[i], mix(GOLD, WHITE, new), gone * f, ms=7 + 5 * new, r=1)
            if k == 1 and t < start[1]:                                    # the points carried over from the beat before
                for i in range(0, m):
                    if vis[i]:
                        glowdot(ax, *vis[i], GOLD, B.q(3, 0.6, 0.5) * gone * f, ms=7, r=1)
        for i, g in enumerate(GEN[k]):
            on = at(t, start[k] + 0.12 * i, 0.3)
            ax.plot(*put(T, *g), 'o', ms=19, mfc='none', mec=WHITE, mew=2.6, alpha=on * gone, zorder=7)
            glowdot(ax, SLOT[k][0] - 0.32 * (len(GEN[k]) - 1) + 0.64 * i, 1.45, GOLD, on * out, ms=16)
        if k == 0:
            txt(ax, SLOT[0][0], 1.45, 'a handful', at(t, cue(B, 3, 'after a') - 0.1) * out, size=25, color=GREY, ha='center')
        u = at(t, rank + 0.25 * k, 0.4)
        ax.text(SLOT[k][0], 2.15, f'rank {k}', color=RANK[k], fontsize=34 + 10 * (1 - u), ha='center', va='center', alpha=u * out)


# --------------------------------------------------------------------------------------- beats 4 and 5: clocks and shadows

CELL = 0.80
HOME = {0: (2.3, 2.75), 3: (10.4, 2.75)}                                  # lower left corner of each clock grid, 5 cells wide
PR = [5, 7, 13, 17, 19, 23, 29]


def clocks(ax, t, B):
    out = 1 - B.q(6, 0.0, 1.2)
    w0, w1, sh = cue(B, 4, 'Wrap') - 0.1, cue(B, 4, 'clock with') - 0.1, cue(B, 4, 'Every fraction') - 0.1
    fx, fy = at(t, w0, w1 - w0), at(t, w1, sh - 0.4 - w1)                  # the plane folds onto one box: columns, then rows
    fold = fy
    if B.on(5) or t > B.s(5) - 0.01:
        march(ax, t, B, out)
        return
    for k in (0, 3):
        x0, y0 = HOME[k]
        w = 5 * CELL
        T1 = (x0 + CELL / 2, y0 + CELL / 2, CELL, CELL)                  # whole numbers sit in the middle of their cells
        zoom = B.q(4, 0.1, 2.9)
        T = tuple(lerp(p, q, zoom) for p, q in zip(slot(k), (T1[0], T1[1], CELL, CELL)))
        a = 1.0
        # the curve itself fades once the points are lifted off it
        curve(ax, k, T, RANK[k], a * (1 - 0.75 * zoom) * (1 - fx), lw=2.4, lo=lerp(2.6, 0.9, zoom), hi=lerp(8.2, 7.75, zoom), halo=1,
              left=0.3 if k == 0 else 7.95, right=lerp(SLOT[k][0] + 1.72, 7.6 if k == 0 else 15.7, zoom))
        g = B.q(4, 1.6, 1.8)
        cols = [mix(RANK[k], BG, 0.80), mix(RANK[k], BG, 0.88)]
        # the plane cut into boxes five by five, all sliding onto the box at the origin
        for i in range(-1, 2):
            for j in range(-2, 2):
                hx, hy = x0 + i * w * (1 - fx), y0 + j * w * (1 - fy)
                vis = 1.0 if (i, j) == (0, 0) else 0.75 * ((1 - ease((fx - 0.8) / 0.2)) if i else 1.0) * ((1 - ease((fy - 0.8) / 0.2)) if j else 1.0)
                x1, x2, y1, y2 = max(hx, 0.3 if k == 0 else 8.1), min(hx + w, 7.6 if k == 0 else 15.7), max(hy, 0.9), min(hy + w, 7.75)
                if x2 > x1 and y2 > y1:
                    ax.add_patch(mp.Rectangle((x1, y1), x2 - x1, y2 - y1, fc=cols[(i + j) % 2], ec=RANK[k], lw=1.6, alpha=g * vis, zorder=0.5))
        for m in range(1, 5):
            ax.plot([x0 + m * CELL] * 2, [y0, y0 + w], color=RANK[k], lw=0.8, alpha=0.35 * g, zorder=0.6)
            ax.plot([x0, x0 + w], [y0 + m * CELL] * 2, color=RANK[k], lw=0.8, alpha=0.35 * g, zorder=0.6)
        for (x, y) in whole(k):
            tx, ty = x // 5, y // 5
            X, Y = T[0] + T[2] * x - fx * tx * w * zoom, T[1] + T[3] * y - fy * ty * w * zoom
            if (0.3 if k == 0 else 7.9) < X < (7.6 if k == 0 else 15.7) and 0.9 < Y < 7.9:
                glowdot(ax, X, Y, GOLD, 1, ms=lerp(8, 17, zoom), r=2)
        for m in range(5):
            ax.text(x0 + (m + 0.5) * CELL, y0 - 0.36, str(m), color=GREY, fontsize=24, ha='center', va='center', alpha=ease((fold - 0.85) / 0.15))
            ax.text(x0 - 0.36, y0 + (m + 0.5) * CELL, str(m), color=GREY, fontsize=24, ha='center', va='center', alpha=ease((fold - 0.85) / 0.15))
        if t > sh:                                                        # fraction points come down off the curve, each onto its own hour
            q0 = at(t, sh, 0.5) * (1 - at(t, B.e(4) - 0.4, 0.4))
            curve(ax, k, (T1[0], T1[1], CELL, CELL), RANK[k], 0.55 * q0, lw=2.4, lo=0.9, hi=7.75, halo=1, left=0.3 if k == 0 else 7.95, right=7.6 if k == 0 else 15.7)
            S = [P for P, _, _ in cascade(k) if P is not None and P[0].denominator % 5 and -3 < P[0] < 7 and -2.3 < P[1] < 6.2]
            if k == 0:
                S = S * 6
            for i, P in enumerate(S):
                v = (t - sh - 0.2 - (0.30 if k == 0 else 0.10) * i) / 0.75
                if not 0 < v < 1.5 or t > B.e(4) - 0.1:
                    continue
                r = [int(c.numerator) * pow(int(c.denominator), -1, 5) % 5 for c in P]
                (xa, ya), (xb, yb) = (put((T1[0], T1[1], CELL, CELL), float(a_), float(b_)) for a_, b_ in (P, r))
                if not (0.3 if k == 0 else 7.95) < xa < (7.6 if k == 0 else 15.7) or not 0.9 < ya < 7.8:
                    continue
                w_ = ease((v - 0.25) / 0.6)
                glowdot(ax, lerp(xa, xb, w_), lerp(ya, yb, w_) + 0.8 * math.sin(math.pi * w_) * (abs(xa - xb) + abs(ya - yb) > 0.05), WHITE, q0 * (1 - ease((v - 1.1) / 0.4)), ms=11, r=2, zorder=7)
                if v > 0.85:
                    ax.add_patch(mp.Rectangle((x0 + r[0] * CELL, y0 + r[1] * CELL), CELL, CELL, color=GOLD, alpha=0.45 * (1.5 - v) / 0.65, lw=0, zorder=1))
        ax.text(x0 + w / 2, 8.2, ('rank 0', '', '', 'rank 3')[k], color=RANK[k], fontsize=28, ha='center', va='center', alpha=B.q(4, 1.2, 0.8))


def stack(ax, B):
    """The bars of beat 5 slide onto the axes of the product and stand on one another: adding heights is multiplying ratios."""
    d = D()
    u, gone = B.q(6, 0.0, 1.5), 1 - B.q(6, 1.9, 1.2)
    ps = np.array([2, 3, 5, 7, 11, 13, 17, 19, 23, 29])
    for k in (0, 3):
        x0, w = HOME[k][0], 5 * CELL
        Y = np.concatenate([[0], d[f'Y{k}'][:len(ps)]])
        for j, p in enumerate(ps):
            X1, W1 = FX(math.log(math.log(p))) - 0.09, 0.18
            y1, h1 = FY(Y[j]), FY(Y[j + 1]) - FY(Y[j])
            if p in PR:
                r = math.log(d[f'N{k}'][j] / p) * 1.05 * 1.75
                X0, W0, a = x0 + (PR.index(p) + 0.5) * w / len(PR) - 0.21, 0.42, gone
                y0, h0 = 1.75, r
            else:
                X0, W0, y0, h0, a = X1, W1, y1, h1, gone * B.q(6, 0.8, 0.7)
            y, h = lerp(y0, y1, u), lerp(h0, h1, u)
            ax.add_patch(mp.Rectangle((lerp(X0, X1, u), y + min(0, h)), lerp(W0, W1, u), abs(h), color=RANK[k], alpha=a, zorder=3))


def march(ax, t, B, out):
    """The two grids prime after prime, and the ratios (points over prime) as bars above or below one."""
    d = D()
    just = cue(B, 5, 'But only') - 0.1
    f = min(len(PR) - 1e-6, max(0.0, (B.u(5) - 0.5) / (just - B.s(5) - 0.3)) * len(PR))
    far = at(t, just - 0.1, 0.8)                                         # the grids give way to the misses at many primes
    i = int(f)
    up = B.q(5, 0.0, 1.0)                                                # the grids rise to make room for the bars
    for k in (0, 3):
        x0, y0 = HOME[k]
        w = 5 * CELL
        y0 = lerp(y0, 3.8, up)
        p = PR[i]
        c = w / p
        if far > 0:
            misses(ax, t, B, k, x0, w, far * out)
        a = out * (1 - far)
        ax.add_patch(mp.Rectangle((x0, y0), w, w, fc=mix(RANK[k], BG, 0.88), ec=RANK[k], lw=1.6, alpha=a, zorder=0.5))
        for m in range(1, p):
            ax.plot([x0 + m * c] * 2, [y0, y0 + w], color=RANK[k], lw=0.7, alpha=0.3 * a, zorder=0.6)
            ax.plot([x0, x0 + w], [y0 + m * c] * 2, color=RANK[k], lw=0.7, alpha=0.3 * a, zorder=0.6)
        for x, y in solutions(k, p):
            glowdot(ax, x0 + (x + 0.5) * c, y0 + (y + 0.5) * c, GOLD, a, ms=max(5.5, 17 * 5 / p), r=2)
        a = out
        ax.text(x0 + w / 2, 8.2, ('rank 0', '', '', 'rank 3')[k], color=RANK[k], fontsize=28, ha='center',
                va='center', alpha=a)
        # bars: points over prime, against one
        by, h = 1.75, 1.05
        ax.plot([x0 - 0.2, x0 + w + 0.2], [by, by], color=WHITE, lw=1.6, alpha=0.8 * up * a)
        for j in range(i + 1 if not B.on(6) else 0):                     # from beat 6 on `stack` carries them
            pi = PR[j]
            n = d[f'N{k}'][[2, 3, 5, 7, 11, 13, 17, 19, 23, 29].index(pi)]
            r = math.log(n / pi) * h * 1.75
            gr = ease((f - j) / 0.5)
            bx = x0 + (j + 0.5) * w / len(PR)
            ax.add_patch(mp.Rectangle((bx - 0.21, by + min(0, r * gr)), 0.42, abs(r) * gr, color=RANK[k], alpha=a, zorder=3))
            ax.text(bx, 0.98, str(pi), color=GREY, fontsize=22, ha='center', va='center', alpha=a * gr)
    ax.text(8.35, lerp(5.2, 5.9, up), str(PR[i]), color=WHITE, fontsize=44, ha='center', va='center', alpha=out * up * (1 - far))
    ax.text(8.35, lerp(5.2, 5.9, up) - 0.75, 'hours', color=GREY, fontsize=22, ha='center', va='center', alpha=out * up * (1 - far))
    q = far * out
    txt(ax, 8.35, 7.05, 'over', q * at(t, cue(B, 5, 'some counts') - 0.1, 0.4), size=26, color=WHITE, ha='center')
    txt(ax, 8.35, 4.75, 'short', q * at(t, cue(B, 5, 'some fall') - 0.1, 0.4), size=26, color=WHITE, ha='center')
    txt(ax, 8.35, 5.90, 'what is\nleft', q * at(t, cue(B, 5, 'over all') - 0.1, 0.4), size=24, color=YELLOW, ha='center')
    txt(ax, 8.35, 1.75, 'points,\nand one at infinity,\n÷ prime', up * out, size=22, color=GREY, ha='center')


@lru_cache(maxsize=1)
def missed():
    return dict(np.load(data_path(workdir(), 'p1_bsd_miss.npz')))


def misses(ax, t, B, k, x0, w, a):
    """End of beat 5: each count's miss, prime after prime, over or short of one point an hour; and what is left of the sum."""
    d = missed()
    c1, c2, c3 = (cue(B, 5, f) - 0.1 for f in ('some counts', 'some fall', 'over all'))
    mid, h = 5.90, 1.75
    n = len(d['p'])
    m = max(2, int(n * ease_lin((t - c1 + 0.3) / (c3 + 1.2 - c1))))
    X = x0 + w * (np.arange(n) + 0.5) / n
    v = d[f'm{k}'][:m]
    ax.add_patch(mp.Rectangle((x0, mid - h - 0.1), w, 2 * h + 0.2, fc=mix(RANK[k], BG, 0.90), ec=RANK[k], lw=1.4, alpha=a, zorder=0.5))
    for s, on in ((1, at(t, c1, 0.4)), (-1, at(t, c2, 0.4))):
        ok = s * v > 0
        S_ = np.stack([np.column_stack([X[:m][ok], np.full(ok.sum(), mid)]), np.column_stack([X[:m][ok], mid + h * v[ok]])], axis=1)
        ax.add_collection(LineCollection(S_, colors=RANK[k] if s > 0 else mix(RANK[k], BG, 0.25), linewidths=0.9, alpha=a * lerp(0.35, 0.85, on), zorder=2))
    ax.plot([x0, x0 + w], [mid, mid], color=WHITE, lw=1.6, alpha=0.8 * a, zorder=3)
    q = at(t, c3, 0.5)
    r = max(2, int(n * ease((t - c3) / 1.9)))
    if q > 0:
        glow(ax, X[:r], mid + h * d[f'r{k}'][:r], YELLOW, a * q, lw=3.4, r=2, zorder=5)
        glowdot(ax, X[r - 1], mid + h * d[f'r{k}'][r - 1], YELLOW, a * q, ms=11, zorder=6)


# ---------------------------------------------------------------------------------- beats 6 and 7: the fan, then the flatness

FX = lambda x: 2.0 + (x + 0.45) * 3.55                                   # log log p -> screen
FY = lambda y: 1.55 + y * 0.655                                          # log product -> screen


def target(k):
    """The completed L-function near the centre, on screen."""
    d = D()
    return 8.0 + d['u'] * 7.6, 3.15 + 3.6 * d[f'L{k}']


def fan(ax, t, B):
    d = D()
    top = cam(ax.figure, zorder=6)
    s7 = B.s(7)
    go, slopes, each = cue(B, 6, 'multiply') - 0.1, cue(B, 6, 'four slopes'), cue(B, 6, 'Each slope') - 0.1
    sweep = ease_lin((t - go) / (slopes + 0.3 - go))
    xm = d['X'][-1]
    head = d['X'][0] + (xm - d['X'][0]) * ease(sweep)
    morphing = B.q(7, 0.0, 1.8)
    a = B.q(6, 0.5, 0.8)
    ax6 = a * (1 - B.q(7, 0, 0.7))
    ax.plot([FX(-0.42), FX(xm) + 0.2], [FY(0)] * 2, color=GREY, lw=1.6, alpha=0.8 * ax6)
    for v, s in ((2, '2'), (10, '10'), (100, '100'), (1e4, r'$10^4$'), (1e6, r'$10^6$')):
        xx = FX(math.log(math.log(v)))
        ax.plot([xx] * 2, [FY(0) - 0.08, FY(0) + 0.08], color=GREY, lw=1.4, alpha=ax6)
        if v not in (100, 1e4):
            ax.text(xx, FY(0) - 0.42, s, color=GREY, fontsize=22, ha='center', va='center', alpha=ax6)
    ax.text(0.75, FY(4.9), 'the product so far', color=GREY, fontsize=22, rotation=90, ha='center', va='center', alpha=ax6)
    ax.text(9.9, FY(0) - 0.42, 'primes up to', color=GREY, fontsize=22, ha='center', va='center', alpha=ax6)
    for v in (10, 100, 1000, 10000):
        yy = FY(math.log(v))
        ax.plot([FX(-0.42), FX(xm)], [yy, yy], color=GREY, lw=0.7, alpha=0.18 * ax6)
        if v in (10, 1000):
            ax.text(FX(-0.42) - 0.1, yy, f'{v:,}', color=GREY, fontsize=22, ha='right', va='center', alpha=0.9 * ax6)
    hi = [0, 0, 0, 0]
    say = [cue(B, 7, 'Rank zero') - 0.1, cue(B, 7, 'One crosses') - 0.1, cue(B, 7, 'Two touches') - 0.1, cue(B, 7, 'Three') - 0.1, B.e(7) - 0.1]
    if B.on(7):
        hi = [at(t, say[k], 0.35) * (1 - at(t, say[k + 1] - 0.3, 0.3)) for k in range(4)]
        c = at(t, cue(B, 7, 'at its centre') - 0.9, 0.8)
        ax.plot([1.2, 14.8], [3.15] * 2, color=GREY, lw=2.0, alpha=0.8 * c)
        glow(ax, [8, 8], [0.95, 8.0], YELLOW, 0.65 * c, lw=1.8, r=2, zorder=1)
        txt(top, 8.2, 8.3, 'the centre', c, size=25, color=YELLOW)
    for k in range(4):
        y = d[f'Y{k}']
        n = int(np.searchsorted(d['X'], head, side='right'))
        px, py = FX(d['X'][:n]), FY(y[:n])
        if morphing > 0:
            qx, qy = target(k)
            px, py = morph((px, py), (qx, qy), (t - s7) / 1.8) if morphing < 1 else (qx, qy)
        dim = 1.0 if not B.on(7) or max(hi) == 0 else 0.28 + 0.72 * max(hi[k], 1 - max(hi))
        glow(ax, px, py, RANK[k], (a if n > 1 else 0) * dim, lw=3.4 + 1.6 * hi[k], r=2 + int(hi[k] > 0.5), zorder=4 + hi[k])
        if morphing == 0 and sweep > 0:
            glowdot(ax, px[-1], py[-1], RANK[k], a, ms=11 + 4 * (1 - at(t, slopes + 0.3, 0.5)))
        # a straight guide whose slope is exactly the rank, through the tail, drawn from left to right
        tail = d['X'] > math.log(math.log(2000))
        b = np.mean(y[tail] - k * d['X'][tail])
        g = at(t, each + 0.12 * k, 1.5)
        if g > 0 and t < s7 + 0.5:
            xs = np.array([max(0.62, (0.15 - b) / k if k else 0.6), xm + 0.12])
            xs[1] = lerp(xs[0], xs[1], g)
            ax.plot(FX(xs), FY(b + k * xs), color=WHITE, lw=2.4, ls=(0, (5, 4)), alpha=0.85 * (1 - B.q(7, 0, 0.5)), zorder=6)
            txt(ax, FX(xm) + 0.42, FY(b + k * (xm + 0.12)), f'slope {k}', at(t, each + 0.7 + 0.12 * k, 0.4) * (1 - B.q(7, 0, 0.5)), size=30, color=RANK[k])
        if hi[k] > 0:
            words = ['misses', 'crosses', 'touches, turns back', 'flattens, passes through'][k]
            qx, qy = target(k)
            v = ease_lin((t - say[k] - 0.05) / (say[k + 1] - say[k] - 0.35))   # a ball rolls along the curve, through the centre
            j = int(v * 160)
            ax.plot(qx[:j + 1], qy[:j + 1], color=WHITE, lw=3.0, alpha=0.7 * hi[k], zorder=6)
            glowdot(ax, qx[j], qy[j], WHITE, hi[k], ms=17, zorder=8)
            cy = 3.15 + 3.6 * d[f'L{k}'][80]
            ax.plot([8], [cy], 'o', ms=22, mfc='none', mec=WHITE, mew=2.5, alpha=hi[k], zorder=8)
            txt(ax, 8.45, cy - 0.68 if k else cy + 0.62, words, hi[k], size=32, color=RANK[k])
            txt(ax, 2.0, 7.4, f'rank {k}', hi[k], size=44, color=RANK[k])


# ------------------------------------------------------------------------------------------------------- beat 8: the two agree

def agree(ax, t, B):
    """Two counts of the same number for each curve: its starting points, and how flat its function lies. Then the size of the first bend."""
    d = D()
    hid = B.q(9, -0.1, 0.7) * (1 - B.q(10, 0.35, 0.7))                       # the triangles have the stage for beat 9
    out = (1 - B.q(11, 0, 0.8)) * (1 - hid)
    if out <= 0:
        return
    s8 = B.s(8)
    go = B.q(8, 0.0, 1.2)
    same, won, mach = cue(B, 8, 'always agree') - 0.2, cue(B, 8, 'now proved') - 0.1, cue(B, 8, 'checked by') - 0.1
    steep, still_ = B.s(10) - 0.2, cue(B, 10, 'still open') - 0.2
    op = at(t, steep - 0.6, 0.6)
    up = 1 - 0.45 * op                                                     # what is proved moves up and steps back while the open part takes the stage
    ye, y0, gain = lerp(4.42, 7.45, op), lerp(2.2, 3.55, op), lerp(0.36, 0.74, op)
    for k in range(4):
        cx = SLOT[k][0]
        T = (cx + SMALL[k][0] * 0.62, 6.75, SMALL[k][1] * 0.62, SMALL[k][2] * 0.55)
        curve(ax, k, T, RANK[k], go * out * (1 - ease(1.6 * op)), lw=2.4, lo=5.78, hi=8.25, halo=1)
        eq = at(t, same + 0.16 * k, 0.35)
        for i, g in enumerate(GEN[k]):                                     # the starting points drop into the count on the left
            x, y = map(float, put(T, *g))
            glowdot(ax, x, y, GOLD, go * out * (1 - ease(1.6 * op)), ms=12, r=2)
            v = (t - s8 - 0.75 - 0.10 * i) / 0.75
            if 0 < v < 1:
                glowdot(ax, lerp(x, cx - 0.8, ease(v)), lerp(y, 4.42, ease(v)), GOLD, 1.0, ms=12, r=2)
        # below: the function, shrunk from the big picture
        qx, qy = target(k)
        X = lerp(qx, cx + (qx - 8.0) * 0.235, go)
        Y = lerp(qy, y0 + (qy - 3.15) * gain, go)
        ax.plot([cx - 1.4, cx + 1.4], [y0] * 2, color=GREY, lw=1.4, alpha=0.7 * go * out)
        ax.plot([cx] * 2, [y0 - 2.9 * gain, y0 + 4.0 * gain], color=YELLOW, lw=1.4, alpha=0.6 * go * out)
        glow(ax, X, Y, RANK[k], out * lerp(1, 0.6, op), lw=3.0, r=2)
        v = (t - s8 - 0.9) / 1.1
        if 0 < v < 1:                                                      # and the ball reads the count on the right
            j = int(v * 160)
            glowdot(ax, X[j], Y[j], WHITE, min(1, 6 * v, 6 * (1 - v)), ms=12)
        num = at(t, s8 + 1.3, 0.4) * out * up
        ax.text(cx - 0.8, ye, str(k), color=RANK[k], fontsize=44, ha='center', va='center', alpha=num)
        ax.text(cx + 0.8, ye, str(k), color=RANK[k], fontsize=44, ha='center', va='center', alpha=num)
        scan = math.exp(-((t - mach - 0.32 * k) / 0.22) ** 2)              # checked, one after another
        ax.text(cx, ye + 0.03, '=', color=mix(GREEN, WHITE, 0.7 * scan), fontsize=54 + 26 * (1 - eq) + 22 * scan, ha='center', va='center', alpha=eq * out * up)
        if scan > 0.02:
            ax.add_patch(mp.FancyBboxPatch((cx - 1.25, ye - 0.44), 2.5, 0.92, boxstyle='round,pad=0.02,rounding_size=0.18', fill=False, ec=GREEN, lw=3, alpha=scan))
        # the size of the first bend: the leading term, drawn over the function near the centre
        rd = at(t, cue(B, 10, 'how steep') - 0.3, 0.6)
        if rd > 0:
            u, v = d['u'], d[f'L{k}']
            m = np.abs(u) < 0.34
            lead = [v[80], np.gradient(v, u)[80], 0, 0][k] if k < 2 else np.polyfit(u[np.abs(u) < 0.12], v[np.abs(u) < 0.12], 4)[4 - k]
            w = t - cue(B, 10, 'how steep') - 0.1                                             # steeper, less steep: which one is it? (the ghost); the red one is the true size
            f = 1 + 0.75 * math.sin(2.4 * w + 0.7 * k) if w > 0 else 1
            ug = np.linspace(-0.62, 0.62, 81)
            y = 3.6 * gain * lead * f * ug ** k
            y = np.where((y > 2.95) | (y < -2.6), np.nan, y)
            ax.plot(cx + ug * 7.6 * 0.235, y0 + y, color=RED, lw=3.0, ls=(0, (3, 2)), alpha=0.85 * rd * out, zorder=5.5)
            glow(ax, cx + u[m] * 7.6 * 0.235, y0 + 3.6 * gain * lead * u[m] ** k, RED, rd * out, lw=5, r=2, zorder=6)
    txt(ax, 8.0, ye + 0.98, 'proved', at(t, won, 0.4) * out * lerp(1, 0.7, op), size=36, color=GREEN, ha='center', slide=0)
    a = at(t, cue(B, 10, 'how steep') - 0.2, 0.5) * out
    txt(ax, 8.0, 0.95, 'how steep: predicted', a * (1 - at(t, still_ - 0.3, 0.3)), size=34, color=RED, ha='center', slide=0)
    txt(ax, 8.0, 0.95, 'how steep: open in general', a * at(t, still_, 0.3), size=34, color=RED, ha='center', slide=0)


# ------------------------------------------------------------------------------------------------------- beat 9: an ancient puzzle

TRI = {5: (Fraction(20, 3), Fraction(3, 2), Fraction(41, 6)), 6: (Fraction(4), Fraction(3), Fraction(5)), 7: (Fraction(24, 5), Fraction(35, 12), Fraction(337, 60))}
assert all(a * a + b * b == c * c and a * b / 2 == n for n, (a, b, c) in TRI.items())


def triangles(ax, t, B):
    """Right triangles with fraction sides and area 5, 6, 7; and the numbers in rows of eight, where the columns under 5, 6 and 7 light up whole."""
    a = B.q(9, 0.2, 0.7) * (1 - B.q(10, -0.1, 0.7))
    if a <= 0:
        return
    c_which, c_area, c_tri, c_fr, c_ev, c_div = (cue(B, 9, w) - 0.1 for w in ('which whole', 'the area', 'a right', 'fraction sides', 'Every one', 'when you'))
    c_n = [cue(B, 9, w) - 0.1 for w in ('five', 'six', 'seven')]
    s = 0.66
    place = {5: (1.55, 6.55), 6: (2.35, 3.95), 7: (2.05, 1.05)}
    col = {5: TEAL, 6: GOLD, 7: PINK}
    for j, n in enumerate((6, 5, 7)):                                    # three, four, five first; then the two that need fractions
        p, q, r = (float(v) for v in TRI[n])
        t0 = B.s(9) + 0.15 if n == 6 else c_fr - 0.5 + 0.3 * (j - 1)
        g = at(t, t0, 1.6 if n == 6 else 0.9)
        beat_ = math.exp(-((t - c_tri - 0.4) / 0.35) ** 2) if n == 6 else 0.0
        if g <= 0:
            continue
        x, y = place[n]
        V = np.array([(x, y), (x + s * p, y), (x, y + s * q), (x, y)])
        ax.fill(V[:, 0], V[:, 1], color=col[n], alpha=0.28 * a * at(t, t0 + 0.5, 0.5), lw=0, zorder=1)
        glow(ax, *partial(V[:, 0], V[:, 1], g), col[n], a, lw=3.4 + 3 * beat_, r=2, zorder=2)
        ax.plot([x, x + 0.24, x + 0.24], [y + 0.24, y + 0.24, y], color=col[n], lw=1.8, alpha=a * g, zorder=2)
        lab = a * at(t, t0 + (1.2 if n == 6 else 0.6), 0.4)
        for X, Y, v, ha in ((x + s * p / 2, y - 0.36, TRI[n][0], 'center'), (x - 0.18, y + s * q / 2, TRI[n][1], 'right'), (x + s * p / 2 + 0.15, y + s * q / 2 + 0.32, TRI[n][2], 'left')):
            txt(ax, X, Y, str(v), lab, size=25, ha=ha, slide=0)
        home = (x + s * p * 0.29, y + s * q * 0.31)
        i = n - 5
        f = ease((t - c_n[i] + 0.25) / 0.7)                               # its area goes to its place in the table
        X, Y = cell(n)
        hit = at(t, max(t0 + 0.8, c_area - 0.1), 0.4)
        ax.text(*home, str(n), color=WHITE, fontsize=28 if n != 5 else 24, ha='center', va='center', alpha=a * hit, zorder=4, fontweight='bold')
        if 0 < f < 1:
            glowdot(ax, lerp(home[0], X, f), lerp(home[1], Y, f) + 0.6 * math.sin(math.pi * f), col[n], a, ms=14, zorder=8)
    g = a * at(t, c_which - 0.2, 0.7)
    for n in range(1, 57):
        X, Y = cell(n)
        r = n % 8
        on = 0.0
        if r in (5, 6, 7):
            on = at(t, c_n[r - 5] + 0.40 + 0.11 * (n // 8), 0.35)
            ax.add_patch(mp.Rectangle((X - 0.37, Y - 0.37), 0.74, 0.74, fc=mix(BG, col[r], 0.55), ec=col[r], lw=1.4, alpha=g * on, zorder=2))
        ax.text(X, Y - 0.01, str(n), color=mix(GREY, WHITE, on), fontsize=24, ha='center', va='center', alpha=g * at(t, c_which - 0.2 + 0.02 * n, 0.3), zorder=3)
    txt(ax, cell(4)[0] + 0.41, 0.98, 'the whole numbers, in rows of eight', a * at(t, c_div, 0.5), size=24, color=GREY, ha='center')


def cell(n):
    return 8.75 + 0.86 * ((n - 1) % 8), 7.65 - 0.86 * ((n - 1) // 8)


# ------------------------------------------------------------------------------------------------ beat 11: one place at a time

def handover(ax, t, B):
    """The clock grids of the primes, lit one after another, become the squares of one grid: the grid the next section starts from."""
    a = B.q(11, 0.3, 0.7)
    phys = cue(B, 11, 'Physics') - 0.1
    first, last = cue(B, 11, 'the whole') - 0.2, cue(B, 11, 'at a time')
    m = at(t, phys, 1.1)                                                 # clocks -> one sheet of squares
    e = at(t, B.e(11) - 0.5, 0.9)                                         # -> bare lines right across the screen
    ps = [5, 7, 11, 13, 17, 19]
    S = 1.65                                                             # the next section's squares, at the place where it draws them
    for i, p in enumerate(ps):
        w0, col, row = 3.0, i % 3, i // 3
        x0, y0 = lerp(2.15 + 4.35 * col, 2.225 + 2 * S * col, m), lerp(4.85 - 3.85 * row, 0.375 + 2 * S * (1 - row), m)
        w = lerp(w0, 2 * S, m)
        t0 = lerp(first, last, i / 5)
        lit = at(t, t0, 0.4)
        c = mix(RANK[3], BLUE, m)
        ax.add_patch(mp.Rectangle((x0, y0), w, w, fc=mix(c, BG, 0.90 - 0.14 * lit), ec=c, lw=1.8 + 3 * math.exp(-((t - t0 - 0.3) / 0.3) ** 2), alpha=a * (1 - e)))
        for q in range(1, p):
            ax.plot([x0 + q * w / p] * 2, [y0, y0 + w], color=c, lw=0.6, alpha=0.30 * a * (1 - m))
            ax.plot([x0, x0 + w], [y0 + q * w / p] * 2, color=c, lw=0.6, alpha=0.30 * a * (1 - m))
        for x, y in solutions(3, p):
            glowdot(ax, x0 + (x + 0.5) * w / p, y0 + (y + 0.5) * w / p, GOLD, a * lit * (1 - m), ms=max(5, 11 * 5 / p) + 6 * (1 - lit), r=1)
        ax.text(x0 + w / 2, y0 + w + 0.32, str(p), color=GREY, fontsize=26, ha='center', va='center', alpha=a * lit * (1 - m))
        if m > 0:
            for q in (0.5, 1.0):
                ax.plot([x0 + q * w] * 2, [y0, y0 + w], color=c, lw=1.8, alpha=a * m * (1 - e))
                ax.plot([x0, x0 + w], [y0 + q * w] * 2, color=c, lw=1.8, alpha=a * m * (1 - e))
            for sx in (0.25, 0.75):
                for sy in (0.25, 0.75):
                    th = 2 * math.pi * (0.45 * t + 0.13 * i + 0.3 * sx) + np.linspace(0, 1.55 * math.pi, 40)
                    cx, cy = x0 + sx * w, y0 + sy * w
                    ax.plot(cx + 0.42 * np.cos(th), cy + 0.42 * np.sin(th), color=GOLD, lw=2.6, alpha=0.9 * a * m * (1 - e), solid_capstyle='round')
    if e > 0:
        for k in range(-7, 8):
            ax.plot([7.175 + S * k] * 2, [4.5 - 4.5 * e, 4.5 + 4.5 * e], color=GREY, lw=1.6, alpha=0.55 * e)
            ax.plot([8 - 8 * e, 8 + 8 * e], [3.675 + S * k] * 2, color=GREY, lw=1.6, alpha=0.55 * e)
