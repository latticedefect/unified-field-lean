"""The rank proof: distance between points is agreement at the primes, and a balance pins the rank from both sides.

The one geometric idea: lay the fraction points out as a lattice with their height as squared length. The square on a step is tiled exactly
by the primes at which its two ends agree (one tile of area log p for each shared digit), with a small remainder at infinity. So moving
conditions along the lattice has a price, one square for each independent direction, and only agreement at the primes can pay it. What the
primes can pay in all is the order of the zero. A second, separate proof goes the other way: the order of the zero is
missing room, and the missing room is directions.

One real curve throughout, y^2 + y = x^3 + x^2 - 2x (389a1, rank 2, the rank 2 curve of part one). It has good or one-component reduction
everywhere, so the height is exactly (sum over primes of shared digits times log p) + (a term at infinity).

Claims (P = Ports/OpenaiErh/OAI/NumberTheory; paper = intake/raw/plans_2026-12-20/bsd_rank/upstream/main.tex):
- the points form a lattice on which the height is a squared length -> P/RankCircuits/EC/Height.lean:17 `height_quad`, EC/Euclidean.lean;
  in the tree `RH.MordellWeil.canon`. Drawn: the true Gram matrix of 389a1 (Sage)
- near at a prime = in the same small disk, an ultrametric -> P/RankCircuits/EC/Disk.lean; drawn: x = 39 and x = 1/9, true 5-adic digits
- values of a function at two points that agree at a place agree there to the same depth -> P/RankCircuits/EC/Spray.lean:24 `Web.meets`;
  drawn with four polynomials with whole coefficients, values computed
- "questions" are the proof's requests: values, to so many digits, of its functions at the chosen points; two points that agree to depth k give two
  requests that share k digits -> P/RankCircuits/Rectangle/Sale.lean; the marks drawn as ? are schematic
- the shared digits are paid for once, k log p saved -> `RH.BsdRank.mem_quotN_iff_image`, `index_quotN`, `quotMod_localChange`
  (Vendor/Whole/Dec20/BsdRank/QuotientShtuka.lean); in the proof P/RankCircuits/Rectangle/Sale.lean `Sale.Discount` ("a request for m digits
  costs at most the naive cost, less savings"); paper, "Two congruences at one prime"
- all shared digits over all places add up to the height of the difference -> P/RankCircuits/EC/Depth.lean:26 `depth_deg`, :98 `pool_exp`,
  EC/Spray.lean `Web.degree`; it is the product formula (`rat_product_formula`, P/RankCircuits/Place/Product.lean:68)
- the remainder is at infinity, which covers what the primes do not -> P/RankCircuits/EC/Budget.lean ("pay excess at infinity"), `ticket`
- the price of sliding is one square for each of r perpendicular unit directions, r the number of independent points (an orthonormal basis
  for the height; the generators drawn in the lattice meet at about 125 degrees) -> P/RankCircuits/Assembly/Param.lean:39 `L = r θ^2 ...`,
  MW/Breeze/Coupons.lean `card`, `full_L`; paper, "Two estimates for the same change in height" (rows at least 2 rank, columns at most
  rank + the prime sum, so the prime sum is at least the rank); in Lean the finished inequality is `Palette.payoff`, `LayoutBound`,
  `CellLong` ("wide-span tests including rank debit"), P/RankCircuits/Window/Cell/Tests.lean. The single slide drawn is schematic
- at a prime a condition meets its image under Frobenius, a root of x^2 - a_p x + p -> P/RankCircuits/EC/Froben.lean `reduce_froben`,
  `froben_char`; `RH.BsdRank.frobModuli`, `trace_heckeOp_pow` (Vendor/Whole/Dec20/BsdRank/FrobeniusModuli.lean)
- the points Frobenius fixes are the counted ones -> P/RankCircuits/EC/Count.lean `fixed_set`, `start_degree`. Drawn: the "twin", the
  lift of the curve mod 5 with the same Frobenius (classical, Deuring): the plane modulo Z[w], w = (1 + sqrt(-11))/2, Frobenius = multiplication by w - 2,
  whose fixed points are the 9 points mod 5; each fixed point's path is a closed straight loop; matched to the clock by a group isomorphism.
  It is not the curve's own complex torus: 389a1 has no complex multiplication
- the savings over all primes come to the order of vanishing, so the rank is at most the order -> P/RankCircuits/Window/End/Large.lean:92
  `CellTests.radial`, P/RankCircuits/Analytic/HW/Radial.lean `estimate_iff`, `Radial.rankBound`; P/EllipticRank/Main.lean `arithmetic`.
  Drawn: the total of the paper's Corollary 16.1 for this curve, computed for p^j < 10^6 (1.99 at the end; it tends to the rank)
- a zero of order a makes a condition of strength q cost a |q|^2 more, and joint conditions lose a |q|^2 of w1 w2 ->
  P/BSD/RADCOM/C09/Energy/Statement.lean `PacketBound`, C09/Matrix/SpreadVol.lean; paper, "The loss of dimension". Drawn at w1 = w2 = 2
- from it, a directions to slide in, each returning near the origin at one prime -> C11/Stage.lean (`CalBase D a (Fin (4*a))`),
  C13/Stage.lean `exists_mix`, C14/SimultaneousReturns.lean
- a point that is not a fraction is moved by infinitely many primes -> C15/ExcludedPrime.lean `frequently_excluded`. Drawn: the 35 points of
  the oval with x = k/16, each prime flipping those whose y is not in its number system (true quadratic characters)
- the points found are independent, so the order is at most the rank -> P/BSD/RADCOM.lean `independent`, `lower`; together
  `WeierstrassCurve.Affine.Rat.weakBSD`, `RH.DensityFunctional.weakBSD_rat`
Refined 2026-12-26: every motion is timed on its word; "conditions" are called questions and drawn as such; the two shared fives travel from the tree
into the square; the motion of five is shown on the flat sheet first, then the sheet is rolled up; one label fewer in every picture.
Changed from the last cut: the old scene showed digits closing on -1/4 (nothing to do with a curve) and called them two families of points;
now the digits are those of two real points of the curve, what they add up to is shown, and both inequalities are drawn.
"""
from kit import *
import importlib
import engine
from engine import cue as word_at
import matplotlib.colors as mcol
from matplotlib.collections import EllipseCollection

TITLE = 'Distance is agreement'
BEATS = [
    "Why should counting at primes know how many independent points a curve has? Lay the points out as a lattice, where the squared length "
    "of a step is how hard it is to write down.",
    ("Now take two of them to one prime, five. There, near means sharing last digits: the same circle, then the same smaller circle inside "
     "it.", 0.4),
    "Any formula with whole numbers sends points that share a circle to values that share one too. So question both points, and part of the second answer "
    "is known already. Each shared digit is paid for once.",
    ("And here's the law. Add up everything two points share, at every prime, and you've nearly tiled the square on the step between them. "
     "What's left over sits at infinity.", 1.2),
    "So sliding the questions along the lattice has a price. Choose perpendicular directions, as many as there are independent points, and each "
    "costs one square. The bill is the rank.",
    ("What can pay it? Each prime has a motion of its own, and there the questions meet their own image. At five, it turns and stretches a flat sheet. "
     "Rolled up, that sheet is a twin of the curve at that prime. The points that come home are the ones the clock counted.", 0.6),
    ("So more points on the clock means more saved, and over all the primes the savings come to the flatness at the centre. "
     "One more independent point, and the bill couldn't be paid.", 0.3),
    "Then a second proof runs the other way. A flat centre leaves less room than there should be, and each order of flatness opens one "
    "perpendicular direction to slide in.",
    ("Each direction pins down a single point. Is it a fraction? Let one prime after another move the candidates. Whatever isn't a fraction "
     "gets moved, sooner or later. Only fractions stay.", 0.5),
    ("So the independent points are as many as the flatness, and never more. The next proof also nests small inside big, with squares of space.", 0.3),
]


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def on(t, t0, d=0.6):
    return ease((t - t0) / d)


def pulse(t, t0, d=0.9):
    return math.sin(math.pi * min(1.0, max(0.0, (t - t0) / d)))


def carry(fig, sid, t, d=1.1):
    """The last picture of the section before, dissolving over the first d seconds of this one."""
    if t >= d:
        return
    mod = importlib.import_module('sec.' + sid)
    if hasattr(mod, 'prepare'):
        mod.prepare(workdir())
    st, en, tot, _ = engine.voice(mod.BEATS, workdir(), sid)
    mod.draw(fig, tot - 0.45, engine.Beats(st, en, tot - 0.45))
    for x in fig.axes:
        x.set_zorder(x.get_zorder() - 100)
    cam(fig, zorder=-50).add_patch(mp.Rectangle((-1, -1), 18, 11, color=BG, alpha=ease(t / d), lw=0))


def questions(ax, X, Y, a, size=26, color=WHITE, spread=0.24):
    """A handful of questions sitting at one place: what the proof asks its functions."""
    if a <= 0:
        return
    for dx, dy in ((0, 1.9), (1.05, 1.2), (-1.05, 1.2)):
        ax.text(X + spread * dx, Y + spread * dy, '?', color=color, fontsize=size, ha='center', va='center', alpha=min(1, a), zorder=9, fontweight='bold')


CURVE = '#e8b04a'                                                        # the rank 2 curve, as in part one
R5 = math.sqrt(11) / 2
OM = complex(0.5, R5)                                                    # the sheet is the plane modulo 1 and OM
PI = OM - 2                                                              # the motion of the prime five: |PI|^2 = 5, trace -3
STEPS = [(4, 7), (2, 6), (3, 8)]                                 # the steps whose squares are tiled
A0, B0_ = (-2, -4), (2, 3)                                               # the two points: x = 39 and x = 1/9


# ------------------------------------------------------------------------------------------------------------- the data

def prepare(work):
    out = data_path(work, 'p2_bsd.npz')
    if os.path.exists(out):
        return
    from sage.all import EllipticCurve, ZZ, prime_range
    E = EllipticCurve('389a1')
    P, Q = E(-1, 1), E(0, 0)
    H = E.height_pairing_matrix([P, Q])
    d = {'gram': np.array([[float(H[i, j]) / 2 for j in range(2)] for i in range(2)])}
    pts, txts = [], []
    for m in range(-5, 6):
        for n in range(-8, 9):
            if (m, n) != (0, 0):
                x, y = (m * P + n * Q).xy()
                pts.append((m, n, float(x), float(y)))
                txts.append(str(x))
    d['pts'], d['xs'] = np.array(pts), np.array(txts)
    for (m, n) in set(STEPS):
        T = m * P + n * Q
        c = ZZ(T.xy()[0].denominator()).isqrt()
        tiles = [int(p) for p, k in c.factor() for _ in range(k)]
        h = float(T.height()) / 2
        inf = h - sum(math.log(p) for p in tiles)
        assert inf > 0
        d[f'tiles_{m}_{n}'] = np.array([h, inf] + tiles, float)
    # Corollary 16.1 of the paper: -sum A(p^j) log p / p^j (T - j log p) = (rank/2) T^2 + (log(2 pi/sqrt N) + gamma) T + O(1)
    X, N = 10 ** 6, 389
    ev = []
    for p, ap in zip(prime_range(X), E.aplist(X)):
        p, ap = int(p), int(ap)
        lp, a0, a1, q, j = math.log(p), 2, ap, p, 1
        while q < X:
            ev.append((j * lp, -(a1 if N % p else ap ** j) * lp / q))
            a0, a1, q, j = a1, ap * a1 - p * a0, q * p, j + 1
    ev = np.array(sorted(ev))
    Ts = np.linspace(0.75, math.log(X), 240)
    c = math.log(2 * math.pi / math.sqrt(N)) + 0.5772156649015329
    d['T'] = Ts
    d['save'] = np.array([(((ev[ev[:, 0] < T, 1] * (T - ev[ev[:, 0] < T, 0])).sum()) - c * T) / (T * T / 2) for T in Ts])
    L = E.lseries().dokchitser()
    u = np.linspace(-0.8, 0.8, 121)
    v = np.array([float(N) ** ((1 + x) / 2) * (2 * math.pi) ** (-(1 + x)) * math.gamma(1 + x) * float(L(1 + x)) for x in u])
    d['u'], d['Lam'] = u, v / v[-1]
    np.savez(out, **d)


@lru_cache(maxsize=None)
def D():
    z = np.load(data_path(workdir(), 'p2_bsd.npz'))
    return {k: z[k] for k in z.files}


@lru_cache(maxsize=None)
def basis():
    """The two generators as plane vectors with the true height pairing."""
    g = D()['gram']
    p = np.array([math.sqrt(g[0, 0]), 0.0])
    q = np.array([g[0, 1] / p[0], 0.0])
    q[1] = math.sqrt(g[1, 1] - q[0] ** 2)
    return p, q


def vec(m, n):
    p, q = basis()
    return m * p + n * q


# --------------------------------------------------------------------------------------------------------- small helpers

def clip01(x):
    return min(1.0, max(0.0, x))


def seg(x, a, b):
    """Eased progress of x from a to b."""
    return ease((x - a) / (b - a))


def poly(ax, P, color, a, ec=None, lw=1.4, zorder=3):
    ax.add_patch(mp.Polygon(P, closed=True, fc=color, ec=ec or BG, lw=lw, alpha=min(1, max(0, a)), zorder=zorder))


def squares(ax, x, y, s, n, color, a=1.0, th=0.0, label=None, zorder=4):
    """n unit squares (n may be fractional: the last one is filled part way up), side by side on a beam tilted by th."""
    c, si = math.cos(th), math.sin(th)
    rot = lambda u, v: (x + u * c - v * si, y + u * si + v * c)
    k, left = 0, n
    while left > 1e-3 and a > 0:
        h = min(1.0, left)
        u0, u1 = k * s * 1.06, k * s * 1.06 + s
        poly(ax, [rot(u0, 0), rot(u1, 0), rot(u1, h * s), rot(u0, h * s)], color, a, ec=mix(color, WHITE, 0.4), zorder=zorder)
        left, k = left - 1, k + 1


def squarify(areas):
    """A square of area sum(areas) cut into rectangles of the given areas: [(x, y, w, h)], in the given order (largest first)."""
    S = math.sqrt(sum(areas))
    x, y, w, h, out, todo = 0.0, 0.0, S, S, [], list(areas)
    while todo:
        side, row, best = min(w, h), [], 1e9
        while todo:
            r = row + [todo[0]]
            t = sum(r) / side
            worst = max(max(t / (q / t), (q / t) / t) for q in r)
            if row and worst > best:
                break
            best, row = worst, r
            todo.pop(0)
        t = sum(row) / side
        o = 0.0
        for q in row:
            out.append((x, y + o, t, q / t) if w >= h else (x + o, y, q / t, t))
            o += q / t
        if w >= h:
            x, w = x + t, w - t
        else:
            y, h = y + t, h - t
    return out


def draw(fig, t, B):
    carry(fig, 'p2_beal', t)
    ax = cam(fig)
    heading(ax, TITLE, on(t, 0.8, 0.6) * (1 - on(t, B.s(1) - 0.3, 0.6)), size=28)
    if t < B.s(5) + 1.0:
        lattice(ax, t, B)
    if B.s(1) - 0.05 < t < B.s(3) + 0.9:
        circles(ax, t, B)
    if B.s(2) < t < B.s(3) + 1.4:
        tree(ax, t, B)
    if B.s(3) - 0.3 < t < B.s(4) + 0.9:
        tiled(ax, t, B)
    if B.s(4) < t < B.s(7) + 1.4:
        balance(ax, t, B)
    if B.s(5) < t < B.s(6) + 0.9:
        motion(ax, t, B)
    if B.s(7) - 0.3 < t < B.s(8) + 1.2:
        room(ax, t, B)
    if B.s(8) - 0.3 < t < B.s(9) + 0.9:
        sieve(ax, t, B)
    if t > B.s(9) - 0.3:
        equal(ax, t, B)
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)


# ---------------------------------------------------------------------------------------------------- the lattice of points

HOMEL, NEARL = (8.2, 4.5, 2.05), (3.6, 5.35, 1.9)                        # (x, y, scale) of the lattice plane


def lat(t, B):
    return keyed(t, [(cue(B, 1, 'to one') - 0.1, HOMEL), (cue(B, 1, 'to one') + 1.2, (3.6, 4.6, 1.9)), (B.s(3) - 0.2, (3.6, 4.6, 1.9)), (B.s(3) + 0.8, NEARL),
                     (B.s(4) - 0.1, NEARL), (B.s(4) + 1.0, (7.6, 5.0, 2.6))])


def at(T, v):
    return T[0] + T[2] * v[0], T[1] + T[2] * v[1]


@lru_cache(maxsize=None)
def oval():
    """The curve's real points: the oval and the open branch."""
    c = np.array([1.0, 1.0, -2.0, 0.25])
    r = np.sort(np.roots(c).real)
    f = lambda x: np.sqrt(np.clip(np.polyval(c, x), 0, None))
    th = np.linspace(0, 2 * math.pi, 241)
    x = (r[0] + r[1]) / 2 - (r[1] - r[0]) / 2 * np.cos(th)
    u = np.linspace(-1.5, 1.5, 241)
    X = r[2] + u ** 2
    return (x, -0.5 + np.sign(np.sin(th)) * f(x)), (X, -0.5 + np.sign(u) * f(X))


def hop_times(B):
    """When the square on the step moves on to other steps (beat 3)."""
    t0 = cue(B, 3, 'at infinity')
    return [0.0, t0 + 1.05]


def lattice(ax, t, B):
    d = D()
    T = lat(t, B)
    c_lay = cue(B, 0, 'Lay the')
    go = on(t, c_lay - 0.1, 1.6)                                         # from the curve to the plane
    c_one, c_fly = cue(B, 1, 'to one'), cue(B, 4, 'The bill')
    a = 1.0
    a *= 1 - 0.93 * on(t, c_one + 0.2, 0.8) * (1 - on(t, B.s(3) - 0.1, 0.9))      # dimmed while we are at the prime five
    a *= 1 - on(t, c_fly - 1.0, 0.8)
    if a <= 0:
        return
    CV = (6.9, 4.7, 2.7, 0.98)
    dr = min(1.0, max(0.0, (t - 0.7) / 2.0))
    if go < 1:
        for x, y in oval():
            glow(ax, *partial(CV[0] + CV[2] * x, CV[1] + CV[3] * y, ease(dr)), CURVE, 1 - go, lw=3.6)
    foc = {A0, B0_}
    near = {(int(m), int(n)) for m, n, _, _ in d['pts']}
    far = [at(T, vec(m, n)) for m in range(-24, 25) for n in range(-24, 25) if (m, n) not in near]
    far = np.array([q for q in far if 0.3 < q[0] < 15.7 and 0.6 < q[1] < 8.6])
    al0 = 0.9 if t < B.s(3) else 0.55
    ax.plot(far[:, 0], far[:, 1], 'o', ms=6.6, color=GOLD, alpha=a * go * al0, mec='none', zorder=3)
    c_ind = cue(B, 0, 'how many')
    for k, (m, n, x, y) in enumerate(d['pts']):
        v = vec(m, n)
        X, Y = at(T, v)
        r2 = v @ v
        if go < 1:
            cx, cy = CV[0] + CV[2] * x, CV[1] + CV[3] * y
            on_ = 0.7 < cy < 8.4 and cx < 15.6
            s = on(t, c_ind - 0.2 + 0.16 * r2, 0.35)
            if on_:
                X, Y, al = lerp(cx, X, go), lerp(cy, Y, go), s
            else:
                al = go
        else:
            al = 1.0
        if 0.4 < X < 15.6 and 0.6 < Y < 8.6 and (t < B.s(1) + 0.4 or (int(m), int(n)) not in foc):
            ax.plot([X], [Y], 'o', ms=lerp(9, 6.6, go), color=GOLD, alpha=a * al * al0, mec='none', zorder=3)
    ox, oy = at(T, (0, 0))
    out0 = 1 - on(t, B.s(1) - 0.1, 0.5)
    # longer steps, longer numbers: the square on the step is how many digits its end takes
    if t < B.s(1) + 0.8:
        ax.plot([ox], [oy], 'o', ms=11, mfc='none', mec=WHITE, mew=2.2, alpha=a * go * out0, zorder=3)
        xs = {(int(m), int(n)): s for (m, n, _, _), s in zip(d['pts'], d['xs'])}
        c_sq, c_how = cue(B, 0, 'the squared'), cue(B, 0, 'how hard')
        for (v, sd, dx, dy, ha), t0 in zip((((-1, 1), 1, -0.25, 0.30, 'right'), ((0, 3), -1, -0.2, 0.42, 'right'), ((3, 2), -1, 0.3, 0.25, 'left')),
                                           (c_sq - 0.1, c_how - 0.2, c_how + 0.6)):
            s = on(t, t0, 0.6) * out0
            if s > 0:
                X, Y = at(T, vec(*v))
                e = np.array([X - ox, Y - oy])
                nn = np.array([-e[1], e[0]]) * sd
                g = on(t, t0 + 0.35, 0.6) * out0
                q = np.array([ox, oy])
                ax.add_patch(mp.Polygon([q, q + e, q + e + nn * g, q + nn * g], closed=True, fc=TEAL, ec=TEAL, lw=2, alpha=0.22 * g, zorder=2))
                arrow(ax, ox, oy, lerp(ox, X, s), lerp(oy, Y, s), s, color=WHITE, lw=2.8, head=18, zorder=6)
                txt(ax, X + dx, Y + dy, xs[v].replace('-', '−'), g, size=30, color=WHITE, ha=ha, zorder=8, bbox=dict(fc=BG, ec='none', pad=2.5, alpha=0.85 * g))
    # the two points we follow
    a2 = on(t, cue(B, 1, 'take two') - 0.1, 0.5) * (1 - on(t, B.s(4) - 0.1, 0.6))
    for v, s, c in ((A0, r'$39$', WHITE), (B0_, r'$\frac{1}{9}$', BLUE)):
        X, Y = at(T, vec(*v))
        if v == B0_ and B.on(3):
            a2 *= 1 - on(t, hop_times(B)[1] - 0.2, 0.25)
        if t < c_one + 0.1 or t > B.s(3) - 0.1:
            glowdot(ax, X, Y, c, a2 * (1 if t < c_one + 0.1 else on(t, B.s(3) - 0.1, 0.6)), ms=14)
            txt(ax, X - 0.32, Y + (0.05 if v == A0 else 0.15), s, a2, size=34, color=c, ha='right')


# ------------------------------------------------------------------------------------------------ circles inside circles

RHO, DIST = 0.335, 0.645
DA, DB = [4, 2, 1, 0, 0, 0, 0, 0], [4, 2, 0, 1, 2, 4, 3, 1]             # 39 and 1/9 at the prime five, last digit first


def digits5(num, den=1, k=8):
    M = 5 ** k
    v = num * pow(den, -1, M) % M
    return [v // 5 ** i % 5 for i in range(k)]


assert digits5(39) == DA and digits5(1, 9)[:7] == DB[:7]


def spot(digs):
    """The centre of the box named by its digits, in the unit disk."""
    x = y = 0.0
    for k, g in enumerate(digs):
        th = math.pi / 2 - 2 * math.pi * g / 5
        x += RHO ** k * DIST * math.cos(th)
        y += RHO ** k * DIST * math.sin(th)
    return np.array([x, y])


def nest(ax, C, R, focus, zoom, a, gold=(), depth=7, clipbox=(0.2, 15.8, 0.5, 8.7), window=None):
    """The boxes of the prime five about `focus`, magnified by `zoom`; `gold` lists the boxes (digit tuples) to highlight."""
    out = []

    def rec(digs, c, k):
        r = R * zoom * RHO ** k
        X, Y = C[0] + R * zoom * (c[0] - focus[0]), C[1] + R * zoom * (c[1] - focus[1])
        if r < 0.03 or X + r < clipbox[0] or X - r > clipbox[1] or Y + r < clipbox[2] or Y - r > clipbox[3] or k > depth:
            return
        out.append((X, Y, r, digs in gold, k))
        for g in range(5):
            th = math.pi / 2 - 2 * math.pi * g / 5
            rec(digs + (g,), c + RHO ** k * DIST * np.array([math.cos(th), math.sin(th)]), k + 1)

    rec((), np.zeros(2), 0)
    out = sorted((q for q in out if q[2] <= 60), key=lambda q: q[4])
    if not out or a <= 0:
        return
    X, Y, r = (np.array([q[i] for q in out]) for i in range(3))
    fc = [mcol.to_rgba(mix(GOLD, BG, 0.80) if q[3] else mix(BLUE, BG, 0.86 - 0.05 * min(q[4], 3)), a * (1.0 if q[3] else 0.75)) for q in out]
    ec = [mcol.to_rgba(GOLD if q[3] else BLUE, a * (1.0 if q[3] else 0.75)) for q in out]
    col = EllipseCollection(2 * r, 2 * r, np.zeros(len(r)), units='xy', offsets=np.column_stack([X, Y]), offset_transform=ax.transData,
                            facecolors=fc, edgecolors=ec, linewidths=[2.4 if q[3] else 1.1 for q in out], zorder=1)
    ax.add_collection(col)
    if window:
        win = mp.FancyBboxPatch((window[0], window[2]), window[1] - window[0], window[3] - window[2], boxstyle='round,pad=0,rounding_size=0.5',
                                fc='none', ec='none')
        col.set_clip_path(ax.add_patch(win))


def circles(ax, t, B):
    fA, fB = spot(DA), spot(DB)
    C, R = (5.2, 4.55), 3.75
    c_one, c_near, c_last = cue(B, 1, 'to one'), cue(B, 1, 'near means'), cue(B, 1, 'last digits')
    c_same, c_small = cue(B, 1, 'the same circle'), cue(B, 1, 'the same smaller')
    lev = on(t, c_same - 0.15, 1.1) + on(t, c_small - 0.15, 1.3)          # how many boxes deep we are
    zoom = RHO ** (-lev)
    focus = spot(DA[:2]) * min(1.0, lev)
    out = 1 - on(t, B.s(2) - 0.1, 0.6)
    if out > 0:
        a = on(t, c_one, 0.9) * out
        gold = [(4,)] if lev > 0.02 else []
        if lev > 1.02:
            gold.append((4, 2))
        nest(ax, C, R, focus, zoom, a, gold=gold, window=(0.9, 9.5, 0.75, 8.35), clipbox=(0.9, 9.5, 0.75, 8.35))
        s = on(t, c_one + 0.1, 1.5)
        ring = pulse(t, c_near - 0.1, 1.0)                                 # near: the two of them side by side
        for f, c, w in ((fA, WHITE, A0), (fB, BLUE, B0_)):
            X, Y = C[0] + R * zoom * (f[0] - focus[0]), C[1] + R * zoom * (f[1] - focus[1])
            if t >= c_one + 0.1:
                x0, y0 = at(HOMEL, vec(*w))
                glowdot(ax, lerp(x0, X, s), lerp(y0, Y, s) + 0.9 * math.sin(math.pi * s), c, out, ms=14, zorder=7)
        if ring > 0:
            m = (fA + fB) / 2
            ax.add_patch(mp.Circle((C[0] + R * (m[0] - focus[0]), C[1] + R * (m[1] - focus[1])), 0.42 + 0.5 * (1 - ring), fc='none', ec=YELLOW, lw=3,
                                   alpha=ring * out, zorder=8))
        # the last digits, coming in from the right
        shared = (on(t, c_same + 0.1, 0.6), on(t, c_small + 0.2, 0.6))
        for y, s_, dg, c in ((5.6, r'$39$', DA, WHITE), (4.2, r'$\frac{1}{9}$', DB, BLUE)):
            ad = on(t, c_near + 0.1, 0.5) * out
            txt(ax, 10.55, y, s_, ad, size=40, color=c, ha='center')
            txt(ax, 11.4, y, '…', ad, size=30, color=GREY, ha='center')
            for i in range(4):
                cc = mix(c, GOLD, shared[i]) if i < 2 else c
                k = on(t, c_last - 0.35 + 0.30 * i, 0.35)
                ax.text(14.6 - 0.80 * i, y + 0.3 * (1 - k), str(dg[i]), color=cc, fontsize=46, ha='center', va='center', alpha=out * k * (1 if i < 2 else 0.8))
        for i in range(2):
            if shared[i] > 0:
                ax.add_patch(mp.FancyBboxPatch((14.6 - 0.80 * i - 0.30, 3.65), 0.60, 2.52, boxstyle='round,pad=0.03,rounding_size=0.12',
                                               fc=mix(GOLD, BG, 0.75), ec=GOLD, lw=2.4, alpha=out * shared[i], zorder=0.5))
        txt(ax, 13.0, 7.0, 'written in fives', on(t, c_near + 0.2, 0.6) * out, size=28, color=GREY, ha='center')
    if B.s(2) < t < B.s(3):
        functions(ax, t, B)


FUN = [(r'$x^3+x^2-2x$', lambda x, M: x ** 3 + x ** 2 - 2 * x), (r'$x^2+1$', lambda x, M: x * x + 1),
       (r'$3x-7$', lambda x, M: 3 * x - 7), (r'$x^4+x$', lambda x, M: x ** 4 + x)]


def functions(ax, t, B):
    """Four functions with whole coefficients: the two values always share the box the two points share."""
    a = on(t, B.s(2) + 0.1, 0.6)
    c_f, c_q = cue(B, 2, 'formula'), cue(B, 2, 'So question')
    leave = on(t, c_q - 0.35, 0.6)
    M = 5 ** 8
    xa, xb = 39, pow(9, -1, M)
    CR, R = (12.1, 4.7), 2.75
    f = min(1.0, max(0.0, (t - c_f + 0.2) / (c_q - 0.4 - c_f))) * len(FUN)
    i = min(len(FUN) - 1, int(f))
    hop = ease(clip01((f - i) / 0.45))
    if leave < 1:
        nest(ax, CR, R, np.zeros(2), 1.0, a * (1 - leave), depth=3)
    val = lambda j, x: digits5(FUN[j][1](x, M) % M)
    b = spot(val(i, xa)[:2])
    q = a * (1 - leave)
    for x, c, src in ((xa, WHITE, DA), (xb, BLUE, DB)):                  # each point is carried across, and lands beside the other
        p0, p1 = spot(src), spot(val(i, x))
        X0, Y0 = 3.6 + R * p0[0], 4.7 + R * p0[1]
        X, Y = lerp(X0, CR[0] + R * p1[0], hop), lerp(Y0, CR[1] + R * p1[1], hop) + 1.2 * math.sin(math.pi * hop)
        glowdot(ax, X, Y, c, q, ms=10, r=2, zorder=8)
    ax.add_patch(mp.Circle((CR[0] + R * b[0], CR[1] + R * b[1]), R * RHO ** 2 * 1.25, fc='none', ec=GOLD, lw=3.6,
                           alpha=q * on(hop, 0.85, 0.15), zorder=7))
    arrow(ax, 6.7, 4.7, 9.0, 4.7, q, color=WHITE, lw=3, head=22)
    ax.text(7.85, 5.4, FUN[i][0], color=WHITE, fontsize=32, ha='center', va='center', alpha=q)


# --------------------------------------------------------------------------------- the same boxes, seen as a tree

ROOT, DY, SP = (5.6, 7.7), 2.0, (1.75, 1.15, 0.95)


def branch(digs):
    x, y = ROOT
    for k, g in enumerate(digs):
        x += (g - 2) * SP[k]
        y -= DY
    return x, y


def tree_tile(k):
    """Where the tile of the k-th shared digit hangs beside the trunk of the tree."""
    (x0, y0), (x1, y1) = branch(tuple(DA[:k])), branch(tuple(DA[:k + 1]))
    return (x0 + x1) / 2 + 1.40, (y0 + y1) / 2 + 0.15


def tree(ax, t, B):
    """The boxes of the prime five open up into a tree: a box is a branch point, a digit is a choice of branch."""
    c_q, c_part, c_each, c_paid = cue(B, 2, 'So question'), cue(B, 2, 'part of'), cue(B, 2, 'Each shared'), cue(B, 2, 'paid for')
    a = on(t, B.s(2) + 0.1, 0.6) * (1 - on(t, B.s(3), 0.7))
    w = on(t, c_q - 0.4, 1.2)                                            # boxes -> tree
    CL, R = (3.6, 4.7), 2.75
    pathA, pathB = tuple(DA[:3]), tuple(DB[:3])
    nodes = [()] + [(g,) for g in range(5)] + [(4, g) for g in range(5)] + [(4, 2, g) for g in range(5)]
    if w < 1:
        nest(ax, CL, R, np.zeros(2), 1.0, a * (1 - w), depth=3, gold=[(4,), (4, 2)])
    pos = {}
    for n in nodes:
        c = spot(n)
        x0, y0, r0 = CL[0] + R * c[0], CL[1] + R * c[1], R * RHO ** len(n)
        x1, y1 = branch(n)
        pos[n] = (lerp(x0, x1, w), lerp(y0, y1, w), lerp(r0, 0.13, w))
    if w > 0:
        for n in nodes[1:]:
            (x0, y0, _), (x1, y1, _) = pos[n[:-1]], pos[n]
            ax.plot([x0, x1], [y0, y1], color=BLUE, lw=1.6, alpha=0.55 * a * w, zorder=2)
        for n in nodes:
            x, y, r = pos[n]
            ax.add_patch(mp.Circle((x, y), r, fc=mix(BLUE, BG, 0.6), ec=BLUE, lw=1.2, alpha=a * w, zorder=3))
    fA, fB = spot(DA), spot(DB)
    for f, pth, c in ((fA, pathA, WHITE), (fB, pathB, BLUE)):
        x1, y1 = pos[pth][:2]
        X, Y = lerp(CL[0] + R * f[0], x1, w), lerp(CL[1] + R * f[1], y1, w)
        glowdot(ax, X, Y, c, a, ms=lerp(9, 14, w), r=2, zorder=8)
    # one question goes down to each point: the second runs over the first's own path
    for pth, t0, c, off, d_ in ((pathA, c_q + 0.75, WHITE, 0.0, 0.8), (pathB, c_part + 0.2, BLUE, 0.10, 1.3)):
        g = on(t, t0, d_)
        if g > 0:
            P = np.array([pos[pth[:k]][:2] for k in range(4)])
            x, y = partial(P[:, 0] + off, P[:, 1], g)
            glow(ax, x, y, c, a, lw=4.5, r=2, zorder=4)
            if g < 1:
                ax.text(x[-1] + 0.35, y[-1] + 0.15, '?', color=c, fontsize=40, ha='center', va='center', alpha=a, zorder=10, fontweight='bold')
    for k in range(2):                                                   # the shared trunk turns gold, one tile for each digit
        (x0, y0, _), (x1, y1, _) = pos[pathA[:k]], pos[pathA[:k + 1]]
        glow(ax, [x0, x1], [y0, y1], GOLD, a * on(t, c_part + 0.7 + 0.35 * k, 0.4), lw=8, r=3, zorder=6)
        g = on(t, c_each - 0.1 + 0.45 * k, 0.5)
        if g > 0 and t < B.s(3) + 0.1:
            c = tree_tile(k)
            h = 0.55 * g
            poly(ax, [(c[0] - h, c[1] - h), (c[0] + h, c[1] - h), (c[0] + h, c[1] + h), (c[0] - h, c[1] + h)], mix(GOLD, BG, 0.10 + 0.13 * k), on(t, c_each - 0.1 + 0.45 * k, 0.3), zorder=7)
            ax.text(*c, '5', color=BG, fontsize=34 * g + 1, ha='center', va='center', alpha=g, zorder=8)
    txt(ax, 11.7, 5.7, 'one tile for\neach shared digit', a * on(t, c_paid - 0.5, 0.5), size=30, color=GOLD)


# ------------------------------------------------------------------------------------------------- the square on a step

def tiled(ax, t, B):
    """The square on the step between two points, tiled by the primes where they agree, area log p for each digit."""
    d = D()
    c_add, c_two, c_ev, c_nt, c_left, c_inf = (cue(B, 3, w) for w in ('Add up', 'two points', 'at every', 'nearly tiled', "What's left", 'at infinity'))
    out = 1 - on(t, B.s(4) - 0.15, 0.7)
    T = lat(t, B)
    base = vec(*A0)
    hops = hop_times(B)                                                  # the square re-tiles as the far end hops to other points
    i = max(j for j in range(len(hops)) if t >= hops[j] or j == 0)
    w = on(t, hops[i], 0.55) if i else 1.0
    v1, v0 = vec(*STEPS[i]), vec(*STEPS[max(0, i - 1)])
    v = v0 + (v1 - v0) * w
    n = np.array([v[1], -v[0]])                                          # the square stands on the right of the step
    A, S = np.array(at(T, base)), T[2]
    grow = on(t, c_add - 0.7, 0.9)
    corner = [A, A + S * v, A + S * v + S * n * grow, A + S * n * grow]
    poly(ax, corner, mix(TEAL, BG, 0.80), out * grow, ec=TEAL, lw=2.4, zorder=2)
    run = min(1.0, max(0.0, (t - c_nt - 0.3) / (c_left - 0.4 - c_nt)))      # the edge of the square on the step is walked round
    if 0 < run < 1 and i == 0:
        cx = np.array(corner + [A])
        k = np.linspace(max(0.0, run - 0.16), run, 24) * 4
        j0 = np.minimum(k.astype(int), 3)
        W = cx[j0] + (cx[j0 + 1] - cx[j0]) * (k - j0)[:, None]
        glow(ax, W[:, 0], W[:, 1], WHITE, out * min(1, 8 * run, 8 * (1 - run)), lw=5, r=3, zorder=7)
    arrow(ax, *A, *(A + S * v * on(t, B.s(3), 0.7)), out * on(t, B.s(3), 0.4), color=WHITE, lw=3.4, head=20, zorder=6)
    if i:
        glowdot(ax, *(A + S * v), BLUE, out, ms=14)
    data = d['tiles_%d_%d' % STEPS[i]]
    ps = sorted((int(p) for p in data[2:]), reverse=True)
    if STEPS[i] == (4, 7):
        ps = [5, 5, 7, 2]
    areas = [math.log(p) for p in ps] + [data[1]]
    rects = squarify(areas)
    ev, en = v1 / np.linalg.norm(v1), np.array([v1[1], -v1[0]]) / np.linalg.norm(v1)
    P = lambda a, b: A + S * (ev * b + en * a)
    lands = (c_add + 0.1, c_add + 0.55, c_ev - 0.1, c_ev + 0.35, c_left + 0.1)
    for j, ((x, y, w_, h), p) in enumerate(zip(rects, ps + [0])):
        fl = i == 0 and j < 2                                            # the two fives arrive from the tree
        f = on(t, lands[j], 0.9 if fl else 0.55) if i == 0 else on(t, hops[i] + 0.35 + 0.09 * j, 0.3)
        if i + 1 < len(hops):
            f *= 1 - on(t, hops[i + 1] - 0.2, 0.25)
        if f <= 0 and not fl:
            continue
        c0 = np.array([x + w_ / 2, y + h / 2])
        g = f if not fl else 1.0
        q = [P(*(c0 + g * (np.array(e) - c0))) for e in ((x, y), (x + w_, y), (x + w_, y + h), (x, y + h))]
        m = P(*c0)
        if fl and f < 1 and t < hops[1] - 0.3:                           # from its place on the tree, turning into its place in the square
            k0 = tree_tile(j)
            sq = [(k0[0] - 0.55, k0[1] - 0.55), (k0[0] + 0.55, k0[1] - 0.55), (k0[0] + 0.55, k0[1] + 0.55), (k0[0] - 0.55, k0[1] + 0.55)]
            q = [np.array(e0) * (1 - f) + e1 * f for e0, e1 in zip((sq[0], sq[1], sq[2], sq[3]), (q[0], q[1], q[2], q[3]))]
            m = np.array(k0) * (1 - f) + m * f
        al = out if fl else out * f
        poly(ax, q, PURPLE if p == 0 else mix(GOLD, BG, 0.10 + 0.13 * (j % 3)), al * (1 if not (fl and i == 0 and t > hops[1] - 0.3) else f), zorder=4)
        sz = min(w_, h) * S
        if p and sz > 0.35:
            ax.text(*m, str(p), color=BG, fontsize=min(42, 26 * sz + 10), ha='center', va='center', alpha=out * (f if not (fl and t < hops[1] - 0.3) else 1), zorder=5)
        if p == 0:
            if i == 0:
                e = P(x + w_ / 2, y + h / 2)
                k = on(t, c_inf - 0.4, 0.5) * f * out
                ax.plot([e[0], 9.35], [e[1], e[1] - 0.25], color=PURPLE, lw=2, alpha=k)
                txt(ax, 9.5, e[1] - 0.25, 'at infinity', k, size=32, color=mix(PURPLE, WHITE, 0.45), zorder=8, bbox=dict(fc=BG, ec='none', pad=2.5, alpha=0.9 * k))
            elif sz > 0.3:
                ax.text(*m, r'$\infty$', color=WHITE, fontsize=24, ha='center', va='center', alpha=out * f, zorder=5)
    # the arithmetic anyone can check
    a = out * (1 - on(t, hops[1] - 0.3, 0.3))
    ax.add_patch(mp.FancyBboxPatch((10.5, 5.75), 4.9, 2.6, boxstyle='round,pad=0,rounding_size=0.2', fc=BG, ec='none', alpha=0.92 * out * on(t, B.s(3), 0.5), zorder=3))
    formula(ax, 12.95, 7.6, [(r'$39$', WHITE), (r'$-$', GREY), (r'$\frac{1}{9}$', BLUE), (r'$=$', WHITE), (r'$\frac{350}{9}$', WHITE)],
            a * on(t, c_add - 0.6, 0.6), size=40, gap=0.16)
    formula(ax, 12.95, 6.35, [(r'$350$', WHITE), (r'$=$', WHITE), (r'$5\cdot 5\cdot 7\cdot 2$', GOLD)], a * on(t, c_two, 0.6), size=40, gap=0.16)
    b = out * on(t, hops[1] - 0.1, 0.5)
    txt(ax, 12.95, 7.0, 'any step', b, size=36, color=WHITE, ha='center')


# --------------------------------------------------------------------------------------------- the bill and the balance

PIV, HALF, U = (8.0, 2.35), 5.4, 1.45


def beam(ax, th, a, zorder=3):
    c, s = math.cos(th), math.sin(th)
    ax.add_patch(mp.Polygon([(PIV[0] - 0.42, PIV[1] - 0.85), (PIV[0] + 0.42, PIV[1] - 0.85), PIV], closed=True, color=GREY, alpha=a, zorder=zorder))
    glow(ax, [PIV[0] - HALF * c, PIV[0] + HALF * c], [PIV[1] - HALF * s, PIV[1] + HALF * s], WHITE, a, lw=4, r=2, zorder=zorder)
    return lambda x, y=0.0: (PIV[0] + x * c - y * s, PIV[1] + x * s + y * c)


def balance(ax, t, B):
    d = D()
    if t < cue(B, 5, 'Each prime') + 0.7:
        # the questions slide along two perpendicular directions of the lattice; each slide leaves its square
        c_sl, c_per, c_each, c_bill, c_what = cue(B, 4, 'sliding'), cue(B, 4, 'perpendicular'), cue(B, 4, 'each costs'), cue(B, 4, 'The bill'), cue(B, 5, 'What can')
        T = lat(t, B)
        gone = 1 - on(t, cue(B, 5, 'Each prime') - 0.1, 0.6)
        s1, s2 = on(t, c_sl + 0.4, 2.6), on(t, c_per + 0.2, 2.9)
        fly = on(t, c_bill - 0.9, 1.2)
        S, o = T[2], np.array(at(T, (-0.55, -0.55)))
        wait = 0.025 * math.sin(4.2 * (t - c_what)) * on(t, c_what - 0.2, 0.4)           # nothing on the other side yet
        th = 0.12 * on(t, c_bill + 0.1, 0.7) + wait
        P = beam(ax, th, on(t, c_bill - 1.0, 0.7) * gone)
        for k, (s, x0, y0) in enumerate(((s1, o[0], o[1]), (s2, o[0] + S, o[1]))):
            if s <= 0:
                continue
            c0 = np.array([x0, y0 - S]) if k == 0 else np.array([x0, y0])                 # a unit square standing on the slide
            w, h = (S * s, S) if k == 0 else (S, S * s)
            tx, ty = P(-HALF + 0.25 + k * U * 1.06)
            x, y = lerp(c0[0], tx, fly), lerp(c0[1], ty, fly) + 0.4 * math.sin(math.pi * fly)
            sz = lerp(1.0, U / S, fly)
            c, si = math.cos(th * fly), math.sin(th * fly)
            hot = pulse(t, c_each - 0.1 + 0.55 * k, 0.8)
            q = [(0, 0), (w * sz, 0), (w * sz, h * sz), (0, h * sz)]
            poly(ax, [(x + a * c - b * si, y + a * si + b * c) for a, b in q], mix(TEAL, WHITE, 0.35 * hot), 0.9 * gone, ec=mix(TEAL, WHITE, 0.4 + 0.6 * hot),
                 lw=2 + 3 * hot, zorder=5)
        a = on(t, B.s(4) - 0.1, 0.6) * (1 - on(t, c_bill - 1.0, 0.5))
        questions(ax, o[0] + S * s1, o[1] + S * s2 + 0.12, a, size=34, spread=0.36)
        arrow(ax, o[0], o[1], o[0] + S * max(s1, 0.02), o[1], a * min(1, 4 * s1), color=WHITE, lw=3.4, head=20, zorder=6)
        if s2 > 0:
            arrow(ax, o[0] + S, o[1], o[0] + S, o[1] + S * s2, a * min(1, 4 * s2), color=WHITE, lw=3.4, head=20, zorder=6)
        txt(ax, 4.4, 4.75, 'the bill: rank', on(t, c_bill, 0.5) * gone, size=30, color=TEAL, ha='center')
        txt(ax, 11.6, 3.6, '?', on(t, c_what - 0.1, 0.4) * gone, size=60, color=GOLD, ha='center')
        txt(ax, 15.4, 0.95, 'schematic', on(t, B.s(4), 0.6) * gone * 0.9, size=20, color=GREY, ha='right')
        return
    if t < B.s(6) - 0.3:
        return
    # beat 6: the same bill, and what the primes pay
    c_more, c_come, c_flat, c_one, c_could = cue(B, 6, 'more points'), cue(B, 6, 'the savings'), cue(B, 6, 'the flatness'), cue(B, 6, 'One more'), cue(B, 6, "couldn't be")
    a = on(t, B.s(6) - 0.2, 0.7) * (1 - on(t, B.s(7) - 0.1, 0.7))
    T, sv = d['T'], d['save']
    pr = on(t, c_more, c_come + 0.5 - c_more)
    k = pr * (len(T) - 1)
    paid = float(np.interp(k, np.arange(len(T)), sv)) * min(1.0, pr / 0.06)
    third = on(t, c_one - 0.1, 0.8)
    over = on(t, c_one + 0.6, 0.6)
    shake = 0.02 * math.sin(7 * (t - c_could)) * math.exp(-1.2 * max(0.0, t - c_could)) * on(t, c_could, 0.2)
    th = 0.12 * (1 - min(1.0, paid / 2)) + 0.13 * over + shake
    P = beam(ax, th, a)
    x, y = P(-HALF + 0.25)
    squares(ax, x, y, U, 2, TEAL, a * 0.92, th=th)
    x, y = P(HALF - 0.25 - 2 * U * 1.06)
    squares(ax, x, y, U, paid, GOLD, a * 0.95, th=th)
    if third > 0:
        dx, dy = P(-HALF + 0.25 + 2 * U * 1.06, 2.2 * (1 - on(t, c_one, 0.8)))
        squares(ax, dx, dy, U, 1, RED, a * third, th=th)
    # the total of the savings as the primes go by
    top = a * (1 - 0.75 * third)
    x0, x1, y0, h = 3.6, 11.6, 5.45, 1.05
    X = lambda TT: x0 + (TT - T[0]) / (T[-1] - T[0]) * (x1 - x0)
    ax.plot([x0, x1], [y0, y0], color=GREY, lw=1.6, alpha=0.8 * top)
    for v, s in ((1000, r'$10^3$'), (1e6, r'$10^6$')):
        ax.plot([X(math.log(v))] * 2, [y0 - 0.08, y0 + 0.08], color=GREY, lw=1.6, alpha=top)
        ax.text(X(math.log(v)), y0 - 0.38, s, color=GREY, fontsize=22, ha='center', va='center', alpha=top)
    ax.text(x0 + 0.1, y0 - 0.38, 'primes up to', color=GREY, fontsize=22, ha='left', va='center', alpha=top)
    m = int(k) + 1
    glow(ax, X(T[:m]), y0 + h * sv[:m], GOLD, top, lw=3.6, r=2)
    glowdot(ax, X(T[m - 1]), y0 + h * sv[m - 1], GOLD, top, ms=12)
    f = top * on(t, c_flat - 0.3, 0.6)
    ax.plot([x0, x1 + 0.2], [y0 + 2 * h] * 2, color=YELLOW, lw=1.8, ls=(0, (5, 5)), alpha=0.8 * f)
    # the function of part one, touching its centre twice over
    lx, ly = 13.75, y0 + 2 * h - 0.45
    u_ = on(t, c_flat - 0.2, 0.9)
    glow(ax, *partial(lx + d['u'] * 1.7, ly + 1.15 * d['Lam'], u_), CURVE, f, lw=3.4, r=2)
    ax.plot([lx - 1.4, lx + 1.4], [ly, ly], color=GREY, lw=1.2, alpha=f)
    txt(ax, lx, ly - 0.5, 'flatness 2', f, size=28, color=CURVE, ha='center')
    lab = a * (1 - on(t, c_one - 0.2, 0.4))
    txt(ax, 4.4, 4.30, 'the bill: rank', lab, size=28, color=TEAL, ha='center')
    txt(ax, 11.6, 4.30, 'saved', lab * on(t, c_more + 0.6, 0.5), size=28, color=GOLD, ha='center')
    txt(ax, 11.6, 4.75, 'not enough', a * on(t, c_could - 0.1, 0.5), size=30, color=RED, ha='center')


# --------------------------------------------------------------------------------------------- the motion of the prime five

@lru_cache(maxsize=None)
def fixed():
    """The nine points the motion fixes: [(class k, winding (a, b), start (s, t) in the basis 1, OM)], shortest loops chosen."""
    w = PI - 1
    best = {}
    for a, b in sorted(((a, b) for a in range(-4, 5) for b in range(-4, 5)), key=lambda q: abs(q[0] + q[1] * OM)):
        k = (a + 3 * b) % 9                                              # w = OM - 3, so OM is 3 modulo w
        if k not in best:
            z = (a + b * OM) / w
            best[k] = ((a, b), (z.real - 0.5 * z.imag / R5, z.imag / R5))
    assert abs(abs(w) ** 2 - 9) < 1e-9 and len(best) == 9
    return [(k,) + best[k] for k in range(9)]


@lru_cache(maxsize=None)
def clock5():
    """k G for a generator G of the nine points modulo 5: affine points, or None at k = 0."""
    p = 5

    def add(P, Q):
        if P is None or Q is None:
            return P or Q
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2 and (y1 + y2 + 1) % p == 0:
            return None
        lam = (3 * x1 * x1 + 2 * x1 - 2) * pow(2 * y1 + 1, -1, p) if P == Q else (y2 - y1) * pow(x2 - x1, -1, p)
        x3 = (lam * lam - 1 - x1 - x2) % p
        return x3, (-(lam * (x3 - x1) + y1) - 1) % p

    for G in ((x, y) for x in range(p) for y in range(p) if (y * y + y - x ** 3 - x * x + 2 * x) % p == 0):
        out, P = [None], G
        while P is not None:
            out.append(P)
            P = add(P, G)
        if len(out) == 9:
            return out


def donut(s, t, R=2.25, r=0.95, lift=0.0):
    a, b = 2 * math.pi * np.asarray(s), 2 * math.pi * np.asarray(t)
    q = R + (r + lift) * np.cos(b)
    return np.stack([q * np.cos(a), (r + lift) * np.sin(b), q * np.sin(a)], axis=-1)


def rolled(s, t, w, R=2.25, r=0.95):
    """The flat sheet (w = 0) rolled into a tube (w = 1/2) and bent into a doughnut (w = 1); s, t in [-1/2, 1/2]."""
    w1, w2 = max(1e-3, min(1.0, 2 * w)), max(1e-3, min(1.0, 2 * w - 1))
    sx, sy = 2 * math.pi * R, 2 * math.pi * r
    ph = 2 * math.pi * t * w1
    rad = sy / (2 * math.pi * w1)
    y, z = rad * np.sin(ph), rad * (1 - np.cos(ph))                      # the tube
    z = z - r * w1
    if w2 <= 1e-3:
        return np.stack([s * sx, y, -z], axis=-1)
    al = 2 * math.pi * s * w2
    Rb = sx / (2 * math.pi * w2)
    return np.stack([(Rb - z) * np.sin(al), y, (Rb - z) * np.cos(al) - Rb + R * w2], axis=-1)


def motion(ax, t, B):
    c_each, c_roll, c_home, c_clock, c_ct = (cue(B, 5, w) for w in ('Each prime', 'Rolled up', 'The points', 'the ones', 'the clock'))
    c_mot = cue(B, 5, 'a motion')
    out = 1 - on(t, B.s(6) - 0.2, 0.7)
    # 1. the sheet: turned and stretched, it lands on itself, on one corner in five
    a = on(t, c_each - 0.1, 0.6) * (1 - on(t, c_roll - 0.2, 0.6)) * out
    if a > 0:
        C, S = (8.0, 4.35), 1.12
        turn = on(t, c_mot - 0.1, c_roll - 0.4 - c_mot)
        put = lambda z: (C[0] + S * z.real, C[1] + S * z.imag)
        W = np.exp(turn * np.log(PI))                                    # the motion, continuously
        rng = range(-9, 10)
        dim = 1 - 0.55 * turn
        for k in rng:
            for z0, z1 in ((k * OM - 9, k * OM + 9), (k - 9 * OM, k + 9 * OM)):
                (x0, y0), (x1, y1) = put(z0), put(z1)
                ax.plot([x0, x1], [y0, y1], color=BLUE, lw=1.4, alpha=0.55 * a * dim, zorder=1)
        for k in range(-9, 10):
            for z0, z1 in ((k * OM - 14, k * OM + 14), (k - 14 * OM, k + 14 * OM)):
                (x0, y0), (x1, y1) = put(W * z0), put(W * z1)
                ax.plot([x0, x1], [y0, y1], color=GOLD, lw=2.0, alpha=0.75 * a * seg(turn, 0.0, 0.15), zorder=2)
        for i in range(-12, 13):
            for j in range(-9, 10):
                x, y = put(W * (i + j * OM))
                if 0.3 < x < 15.7 and 0.6 < y < 8.5:
                    glowdot(ax, x, y, GOLD, a * seg(turn, 0.0, 0.15), ms=8, r=1, zorder=4)
        cell = [put(z) for z in (0, 1, 1 + OM, OM)]
        poly(ax, cell, BLUE, 0.35 * a, ec=BLUE, lw=2.5, zorder=3)
        big = [put(W * z) for z in (0, 1, 1 + OM, OM)]
        poly(ax, big, GOLD, 0.20 * a * seg(turn, 0, 0.1), ec=GOLD, lw=3, zorder=3)
        for z in (2.3 + 0.5j, -1.6 + 1.9j, 0.6 - 2.0j):                   # a condition, and where the motion carries it
            tr = [put(np.exp(q * np.log(PI)) * z) for q in np.linspace(0, turn, 40)]
            glow(ax, [q[0] for q in tr], [q[1] for q in tr], WHITE, 0.8 * a * min(1, 8 * turn), lw=2.0, r=1, zorder=5)
            k = a * on(t, c_each + 0.1, 0.5)
            for w_, c_ in ((z, GREY), (W * z, WHITE)):                    # a question, and its image
                X, Y = put(w_)
                ax.add_patch(mp.Circle((X, Y), 0.30, fc=BG, ec=c_, lw=2.4, alpha=k, zorder=6))
                ax.text(X, Y - 0.02, '?', color=c_, fontsize=28, ha='center', va='center', alpha=k, zorder=7, fontweight='bold')
    # 2. one piece of the sheet rolls up into the curve
    b = on(t, c_roll - 0.2, 0.5) * out
    if b <= 0:
        return
    w = on(t, c_roll - 0.05, 2.3)
    side = on(t, c_home - 0.9, 1.0)
    cx = lerp(8.0, 5.3, side)
    yaw, pitch = 0.35 + 0.10 * (t - B.s(5)), lerp(0.05, 0.92, seg(w, 0.35, 1.0))
    sc = lerp(0.62, 1.12, seg(w, 0.2, 1.0))
    S3 = Scene3(rot3(yaw * seg(w, 0.4, 1.0), pitch), cx, 4.5, sc)
    m, n = np.meshgrid(np.linspace(-0.5, 0.5, 61), np.linspace(-0.5, 0.5, 31), indexing='ij')
    chk = ((np.floor((m[:-1, :-1] + 0.5) * 12) + np.floor((n[:-1, :-1] + 0.5) * 6)) % 2)[..., None]
    cols = rgb(mix(BLUE, BG, 0.55)) * (1 - chk) + rgb(mix(BLUE, BG, 0.66)) * chk
    done = w >= 0.999
    if not done:
        G = rolled(m, n, w)
    else:
        G = donut(m, n)
    S3.surface(G[..., 0], G[..., 1], G[..., 2], BLUE, a=1.0, colors=cols, spec=0.22)
    go = on(t, c_home - 0.2, c_ct - 0.1 - c_home)                                              # everything moves
    if done:
        rng = np.random.default_rng(3)
        for q in range(14):                                              # most points end up somewhere new
            z0 = complex(rng.uniform(0, 1), 0) + rng.uniform(0, 1) * OM
            dz = PI * z0 - z0
            s0, t0 = z0.real - 0.5 * z0.imag / R5, z0.imag / R5
            ds, dt = dz.real - 0.5 * dz.imag / R5, dz.imag / R5
            ds, dt = ds - round(ds), dt - round(dt)                      # drawn by the shortest way to where it lands
            fade = on(t, c_home - 0.7, 0.4) * (1 - on(t, c_ct - 0.2, 0.5))
            if fade > 0.02:
                S3.ball(donut(s0 + go * ds, t0 + go * dt, lift=0.08), 0.085, WHITE, a=1.0 * (fade > 0.3), n=6, spec=0.1)
        close = [on(t, c_ct - 0.2 + 0.13 * k, 0.4) for k in range(9)]
        for k, (_, (wa, wb), (s0, t0)) in enumerate(fixed()):
            if t < c_home - 0.7:
                break
            S3.ball(donut(s0 + go * wa, t0 + go * wb, lift=0.08), 0.125, GOLD, n=8, spec=0.3)
            if (wa, wb) != (0, 0) and go > 0.02:
                tau = np.linspace(0, go, max(8, int(90 * go)))
                c = rgb(mix(mix(GOLD, BG, 0.45), YELLOW, close[k]))
                S3.tube(donut(s0 + wa * tau, t0 + wb * tau, lift=0.05), 0.03 + 0.02 * close[k], c, sides=6, closed=False, spec=0.15, bias=0.12)
    S3.draw(ax, a=b if b > 0.98 else b, zorder=3)
    txt(ax, cx, 1.0, 'a twin of the curve at five', on(t, cue(B, 5, 'a twin') - 0.1, 0.5) * out, size=28, color=BLUE, ha='center', zorder=8)
    # 3. the clock: the same nine points
    e = on(t, c_clock - 0.6, 0.7) * out
    if e > 0:
        x0, y0, c = 10.9, 2.35, 0.80
        ax.add_patch(mp.Rectangle((x0, y0), 5 * c, 5 * c, fc=mix(CURVE, BG, 0.88), ec=CURVE, lw=1.8, alpha=e, zorder=1))
        for k in range(1, 5):
            ax.plot([x0 + k * c] * 2, [y0, y0 + 5 * c], color=CURVE, lw=0.8, alpha=0.35 * e)
            ax.plot([x0, x0 + 5 * c], [y0 + k * c] * 2, color=CURVE, lw=0.8, alpha=0.35 * e)
        for k in range(5):
            ax.text(x0 + (k + 0.5) * c, y0 - 0.33, str(k), color=GREY, fontsize=22, ha='center', va='center', alpha=e)
            ax.text(x0 - 0.30, y0 + (k + 0.5) * c, str(k), color=GREY, fontsize=22, ha='center', va='center', alpha=e)
        for k, P in enumerate(clock5()):
            f = close[k] * out
            if P is None:
                glowdot(ax, x0 + 2.5 * c, y0 + 5 * c + 0.62, GOLD, f, ms=15)
                txt(ax, x0 + 2.5 * c + 0.4, y0 + 5 * c + 0.62, 'at infinity', f, size=22, color=GREY)
            else:
                glowdot(ax, x0 + (P[0] + 0.5) * c, y0 + (P[1] + 0.5) * c, GOLD, f, ms=15)
        txt(ax, x0 + 2.5 * c, 1.0, 'nine and nine', on(t, c_ct + 1.0, 0.5) * out, size=28, color=GOLD, ha='center')


# ------------------------------------------------------------------------------------------------------- backwards: room

def room(ax, t, B):
    """Two conditions of width two leave a two by two room; coupling them with strength q loses q x q for each order of the zero."""
    d = D()
    c_run, c_flat, c_less, c_each, c_perp, c_sl = (cue(B, 7, w) for w in ('runs the', 'A flat', 'leaves less', 'each order', 'one perp', 'to slide'))
    a = on(t, B.s(7) - 0.1, 0.7)
    out = 1 - on(t, B.s(8) - 0.2, 0.7)
    go = on(t, c_each, c_perp + 0.3 - c_each)
    s = 2.55
    x0, y0 = 8.6, 1.75
    q = on(t, c_less - 0.1, 1.5)
    # the flat function, with a ball that rolls to its flat centre and stays
    lx, ly = 3.7, 3.0
    gl = a * out * (1 - 0.6 * go)
    ax.plot([lx - 2.9, lx + 2.9], [ly, ly], color=GREY, lw=1.6, alpha=gl)
    glow(ax, [lx, lx], [ly - 0.8, ly + 3.6], YELLOW, 0.6 * gl, lw=1.8, r=2, zorder=1)
    X, Y = lx + d['u'] * 3.4, ly + 3.0 * d['Lam']
    glow(ax, *partial(X, Y, on(t, B.s(7) - 0.1, 1.2)), CURVE, gl, lw=4, r=3)
    u_ = max(0.0, t - c_run)
    ub = -0.72 * math.exp(-0.75 * u_) * math.cos(3.0 * u_)
    glowdot(ax, lx + 3.4 * ub, ly + 3.0 * float(np.interp(ub, d['u'], d['Lam'])) + 0.14, WHITE, gl * on(t, c_run, 0.3), ms=14, r=2, zorder=6)
    th = np.abs(d['u']) < 0.02 + 0.2 * on(t, c_flat, 0.8)
    glow(ax, X[th], Y[th], WHITE, gl * on(t, c_flat, 0.5), lw=5, r=3, zorder=5)
    txt(ax, lx, ly - 1.15, 'flat, twice over', gl * on(t, c_flat, 0.5), size=28, color=CURVE, ha='center')
    # the room and its two missing corners
    rm = a * out * on(t, B.s(7) + 0.3, 0.7)
    ax.add_patch(mp.Rectangle((x0, y0), 2 * s, 2 * s, fc=mix(BLUE, BG, 0.70), ec=BLUE, lw=2.4, alpha=rm * (1 - 0.8 * go), zorder=2))
    ax.plot([x0 + s] * 2, [y0, y0 + 2 * s], color=BLUE, lw=1.2, alpha=0.6 * rm * (1 - go), zorder=2.5)
    ax.plot([x0, x0 + 2 * s], [y0 + s] * 2, color=BLUE, lw=1.2, alpha=0.6 * rm * (1 - go), zorder=2.5)
    txt(ax, x0 + s, y0 + 2 * s + 0.45, 'room', rm * (1 - go), size=30, color=BLUE, ha='center')
    txt(ax, 15.4, 0.95, 'schematic', rm * 0.9, size=20, color=GREY, ha='right')
    if q > 0:
        sz = q * s
        o = np.array([x0 + s, y0 + s])                                   # where the two directions will meet
        c1, c2 = np.array([x0, y0]), np.array([x0 + 2 * s - sz, y0 + 2 * s - sz])
        for c, tgt in ((c1, o + np.array([0, -sz])), (c2, o + np.array([-sz, 0]))):
            p = c + (tgt - c) * go
            hole = [(c[0], c[1]), (c[0] + sz, c[1]), (c[0] + sz, c[1] + sz), (c[0], c[1] + sz)]
            poly(ax, hole, BG, out * (1 - 0.8 * go), ec=BLUE, zorder=2.7)
            pp = [(p[0], p[1]), (p[0] + sz, p[1]), (p[0] + sz, p[1] + sz), (p[0], p[1] + sz)]
            ax.add_patch(mp.Polygon(pp, closed=True, fc=GOLD, ec=mix(GOLD, WHITE, 0.4), lw=2, alpha=(0.25 + 0.65 * go) * out, zorder=4))
        w = on(t, c_perp + 0.1, 0.8) * out
        arrow(ax, o[0], o[1], o[0] + s * w, o[1], w, color=WHITE, lw=4, head=24, zorder=7)
        arrow(ax, o[0], o[1], o[0], o[1] + s * w, w, color=WHITE, lw=4, head=24, zorder=7)
        k = 0.3
        ax.plot([o[0] + k, o[0] + k, o[0]], [o[1], o[1] + k, o[1] + k], color=WHITE, lw=2, alpha=w, zorder=7)
        sl = max(0.0, t - c_sl + 0.2)                                    # and the questions slide in them, first one way, then the other
        m1, m2 = pulse(sl, 0.0, 1.4), pulse(sl, 1.2, 1.4)
        questions(ax, o[0] + s * 0.8 * m1, o[1] + s * 0.8 * m2 + 0.1, w * on(t, c_sl - 0.3, 0.3), size=34, spread=0.36)


# ---------------------------------------------------------------------------------------------- primes move the candidates

SP_ = [5, 7, 11, 13, 17, 19, 29]


@lru_cache(maxsize=None)
def candidates():
    """x = k/16 on the oval, (2y + 1)^2 = N(k)/64^2; for each, the first prime of SP_ that flips it (None: y is a fraction)."""
    out = []
    for k in range(-33, 3):
        N = 4 * k ** 3 + 64 * k ** 2 - 2048 * k + 4096
        if N > 0:
            hit = next((p for p in SP_ if pow(N, (p - 1) // 2, p) == p - 1), None)
            sq = math.isqrt(N) ** 2 == N
            assert (hit is None) == sq
            out.append((k / 16, -0.5 + math.sqrt(N) / 128, hit))
    return out


def sieve(ax, t, B):
    c_pin, c_isit, c_let, c_mv, c_only = cue(B, 8, 'Each direction'), cue(B, 8, 'Is it'), cue(B, 8, 'Let one'), cue(B, 8, 'move the'), cue(B, 8, 'Only')
    a = on(t, B.s(8) - 0.1, 0.6) * (1 - on(t, B.s(9) - 0.1, 0.6))
    T = (8.0 + 0.96 * 5.9, 5.0, 5.9, 1.62)
    f = lambda x, y: (T[0] + T[2] * x, T[1] + T[3] * y)
    (x, y), _ = oval()
    glow(ax, *f(x, y), CURVE, 0.75 * a, lw=3.2, r=2, zorder=1)
    o = (8.0, f(0, -0.5)[1])
    xm = [f(-2.2, -0.5), f(0.27, -0.5)]
    ax.plot([xm[0][0], xm[1][0]], [xm[0][1]] * 2, color=YELLOW, lw=1.8, ls=(0, (6, 5)), alpha=0.7 * a * on(t, c_let - 0.2, 0.6), zorder=1)
    # a direction sweeps round and leaves a candidate wherever it points
    sw = on(t, c_pin + 0.1, c_isit - 0.3 - c_pin)
    cs = candidates()
    ang = [math.atan2(f(q[0], q[1])[1] - o[1], f(q[0], q[1])[0] - o[0]) for q in cs]
    A = lerp(max(ang) + 0.1, min(ang) - 0.02, sw)
    ga = a * on(t, c_pin - 0.1, 0.4) * (1 - on(t, c_let - 0.1, 0.5))
    if ga > 0:
        n = min(range(len(cs)), key=lambda q: abs(ang[q] - A))
        X, Y = f(cs[n][0], cs[n][1])
        r_ = math.hypot(X - o[0], Y - o[1])
        arrow(ax, *o, o[0] + (r_ - 0.25) * math.cos(A), o[1] + (r_ - 0.25) * math.sin(A), ga, color=WHITE, lw=3.4, head=20)
    st, dt = c_let + 0.35, (c_only - 0.25 - c_let - 0.35) / len(SP_)
    u = (t - st) / dt
    i = min(len(SP_) - 1, max(0, int(u)))
    if u > -0.3:
        pa = a * (1 - on(t, c_only - 0.1, 0.5))
        ax.text(*o, str(SP_[i]), color=WHITE, fontsize=62, ha='center', va='center', alpha=pa * on(u, -0.25, 0.3), bbox=dict(fc=BG, ec='none', pad=8, alpha=pa), zorder=4)
        fl = on(u, i, 0.45)
        for sx in (-1, 1):
            ax.add_patch(mp.FancyArrowPatch((o[0] + 1.6 * sx, o[1] + 0.9), (o[0] + 1.6 * sx, o[1] - 0.9), arrowstyle='<|-|>', mutation_scale=22, lw=3.4,
                                            color=YELLOW, connectionstyle=f'arc3,rad={-0.5 * sx}', alpha=pa * (0.35 + 0.65 * (1 - abs(2 * fl - 1))),
                                            zorder=3))
    ask = pulse(t, c_isit - 0.1, 1.3)
    for (cx, cy, hit), an in zip(cs, ang):
        ap = 1.0 if A < an else 0.0
        X, Y = f(cx, cy)
        if hit is None:
            end = on(t, c_only - 0.1, 0.6)
            glowdot(ax, X, Y + 0.10 * ask, GOLD, a * ap, ms=lerp(12, 18, end) + 3 * ask, r=3 if end else 2, zorder=6)
            if (cx, round(cy, 6)) in ((-1.0, 1.0), (0.0, 0.0)):
                e = on(t, c_only + 0.1, 0.6)
                ax.plot([X], [Y], 'o', ms=30 + 20 * (1 - e), mfc='none', mec=WHITE, mew=2.8, alpha=a * e, zorder=7)
                n = math.hypot(X - o[0], Y - o[1])
                arrow(ax, *o, o[0] + (X - o[0]) * e * (1 - 0.42 / n), o[1] + (Y - o[1]) * e * (1 - 0.42 / n), a * e, color=WHITE, lw=3.4, head=20)
            continue
        j = SP_.index(hit)
        z = on(u, j, 0.5)
        gone = 1 - on(u, j + 0.6, 0.5)
        X, Y = f(cx, lerp(cy, -1 - cy, z))
        glowdot(ax, X, Y + 0.10 * ask, mix(GOLD, RED, min(1, 3 * z)), a * ap * gone, ms=12 + 3 * ask, r=1, zorder=5)
    c_wh = cue(B, 8, 'Whatever')
    txt(ax, 8.0, 1.0, 'moved: not a fraction', a * on(t, c_wh - 0.1, 0.5) * (1 - on(t, c_only - 0.3, 0.3)), size=30, color=RED, ha='center')
    txt(ax, 8.0, 1.0, 'never moved: a fraction', a * on(t, c_only, 0.5), size=30, color=GOLD, ha='center')


# --------------------------------------------------------------------------------------------- the two numbers are equal

def equal(ax, t, B):
    c_as, c_flat, c_next, c_nest, c_small, c_with = (cue(B, 9, w) for w in ('as many', 'the flatness', 'The next', 'nests', 'small inside', 'with squares'))
    a = on(t, B.s(9) - 0.1, 0.7)
    go = on(t, c_next - 0.2, 1.0)
    s = lerp(U, 2.0, go)
    beamfade = a * (1 - on(t, c_next - 0.4, 0.5))
    rock = 0.05 * math.exp(-0.9 * max(0.0, t - B.s(9))) * math.cos(3.2 * (t - B.s(9))) * (1 - go)
    P = lambda x, y=0.0: (PIV[0] + x * math.cos(rock) - y * math.sin(rock), PIV[1] + x * math.sin(rock) + y * math.cos(rock))
    if beamfade > 0:
        beam(ax, rock, beamfade)
        ax.text(8.0, 3.75, '=', color=GREEN, fontsize=90, ha='center', va='center', alpha=beamfade * on(t, c_as - 0.1, 0.5))
        txt(ax, PIV[0] - HALF + 0.25 + U, 4.45, 'rank', beamfade, size=32, color=TEAL, ha='center')
        txt(ax, PIV[0] + HALF - 0.25 - U, 4.45, 'flatness', beamfade * on(t, c_flat - 0.2, 0.5), size=32, color=GOLD, ha='center')
        txt(ax, 8.0, 6.0, 'proved both ways', beamfade * on(t, cue(B, 9, 'never') - 0.2, 0.5), size=32, color=GREEN, ha='center')
    # the four squares gather into one block; the block fills with smaller ones; and we go in, down to where the next section starts
    home = [P(-HALF + 0.25 + k * U * 1.06) for k in range(2)] + [P(HALF - 0.25 - 2 * U * 1.06 + k * U * 1.06) for k in range(2)]
    gx, gy = 6.0, 2.4
    goal = [(gx, gy + 2.0), (gx, gy), (gx + 2.0, gy + 2.0), (gx + 2.0, gy)]
    fine, fine2 = on(t, c_nest - 0.1, 0.7), on(t, c_small + 0.2, 0.8)
    end = B.e(9) + 0.5
    dive = ease((t - c_with + 0.3) / (end - c_with + 0.3))
    zoom = lerp(1.25, 1.92 / 0.5, dive)
    q0 = (8.0 - 0.25 * dive, 4.4)                                        # a small square ends centred across, on the middle line
    Z = lambda x, y: (8.0 + (x - q0[0]) * lerp(1, zoom, go), lerp(4.4, 4.5, dive) + (y - q0[1]) * lerp(1, zoom, go))
    for k in range(4):
        x, y = lerp(home[k][0], goal[k][0], go), lerp(home[k][1], goal[k][1], go)
        c = mix(TEAL if k < 2 else GOLD, BLUE, go)
        Q = [Z(x, y), Z(x + s, y), Z(x + s, y + s), Z(x, y + s)]
        poly(ax, Q, mix(c, BG, 0.62 * go), a * (1 if k < 2 else on(t, c_flat - 0.2, 0.5)), ec=mix(c, WHITE, 0.3), lw=2.4, zorder=4)
    if dive > 0:                                                         # the grid goes on past the block
        h = 0.5
        for i in range(-2, 10):
            for j in range(-2, 10):
                if 0 <= i < 8 and 0 <= j < 8:
                    continue
                X, Y = gx + i * h, gy + j * h
                poly(ax, [Z(X, Y), Z(X + h, Y), Z(X + h, Y + h), Z(X, Y + h)], mix(BLUE, BG, 0.62), a * dive, ec=BLUE, lw=1.4, zorder=4)
                th = 2 * math.pi * (0.3 * t + 0.21 * i + 0.13 * j) + np.linspace(0, 1.5 * math.pi, 30)
                C = Z(X + h / 2, Y + h / 2)
                r = 0.27 * h * zoom
                ax.plot(C[0] + r * np.cos(th), C[1] + r * np.sin(th), color=GOLD, lw=1.8 + 1.2 * dive, alpha=0.9 * a * dive, solid_capstyle='round', zorder=6)
    for lev, f, n in ((1, fine, 4), (2, fine2, 8)):
        if f > 0:
            h = 4.0 / n
            for i in range(1, n):
                if i % 2:
                    ax.plot(*zip(Z(gx + i * h, gy), Z(gx + i * h, gy + 4.0 * f)), color=BLUE, lw=2.0 / lev + 0.4, alpha=0.9 * a, zorder=5)
                    ax.plot(*zip(Z(gx, gy + i * h), Z(gx + 4.0 * f, gy + i * h)), color=BLUE, lw=2.0 / lev + 0.4, alpha=0.9 * a, zorder=5)
            for i in range(n):
                for j in range(n):
                    X, Y = Z(gx + (i + 0.5) * h, gy + (j + 0.5) * h)
                    if not (-1 < X < 17 and -1 < Y < 10):
                        continue
                    th = 2 * math.pi * (0.3 * t + 0.21 * i + 0.13 * j) + np.linspace(0, 1.5 * math.pi, 30)
                    r = 0.27 * h * zoom
                    ax.plot(X + r * np.cos(th), Y + r * np.sin(th), color=GOLD, lw=1.8 + 1.2 * dive, alpha=0.9 * a * f * (1 - fine2 if lev == 1 else 1),
                            solid_capstyle='round', zorder=6)


