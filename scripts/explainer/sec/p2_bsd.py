"""The rank proof: distance between points is agreement at the primes, and a balance pins the rank from both sides.

The one geometric idea: lay the fraction points out as a lattice with their height as squared length. The square on a step is tiled exactly
by the primes at which its two ends agree (one tile of area log p for each shared digit), with a small remainder at infinity. So moving
conditions along the lattice has a price, one square for each independent direction, and only agreement at the primes can pay it. What the
primes can pay in all is the order of the zero. Run backwards, the order of the zero is missing room, and the missing room is directions.

One real curve throughout, y^2 + y = x^3 + x^2 - 2x (389a1, rank 2, the rank 2 curve of part one). It has good or one-component reduction
everywhere, so the height is exactly (sum over primes of shared digits times log p) + (a term at infinity).

Claims (P = Ports/OpenaiErh/OAI/NumberTheory; paper = intake/raw/plans_2026-12-20/bsd_rank/upstream/main.tex):
- the points form a lattice on which the height is a squared length -> P/RankCircuits/EC/Height.lean:17 `height_quad`, EC/Euclidean.lean;
  in the tree `RH.MordellWeil.canon`. Drawn: the true Gram matrix of 389a1 (Sage)
- near at a prime = in the same small disk, an ultrametric -> P/RankCircuits/EC/Disk.lean; drawn: x = 39 and x = 1/9, true 5-adic digits
- values of a function at two points that agree at a place agree there to the same depth -> P/RankCircuits/EC/Spray.lean:24 `Web.meets`;
  drawn with four polynomials with whole coefficients, values computed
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
Changed from the last cut: the old scene showed digits closing on -1/4 (nothing to do with a curve) and called them two families of points;
now the digits are those of two real points of the curve, what they add up to is shown, and both inequalities are drawn.
"""
from kit import *
import matplotlib.colors as mcol
from matplotlib.collections import EllipseCollection

TITLE = 'Distance is agreement'
BEATS = [
    "Why should counting at primes know how many independent points a curve has? Lay the points out as a lattice, where the squared length "
    "of a step is how hard it is to write down.",
    ("Now take two of them to one prime, five. There, near means sharing last digits: the same circle, then the same smaller circle inside "
     "it.", 0.8),
    "Any formula with whole numbers sends points that share a circle to values that share one too. So ask about both, and the second answer "
    "is partly known. Each shared digit is paid for once.",
    ("And here's the law. Add up everything two points share, at every prime, and you've nearly tiled the square on the step between them. "
     "What's left over sits at infinity.", 3.0),
    "So sliding conditions along the lattice has a price. Choose perpendicular directions, as many as there are independent points, and each "
    "costs one square. The bill is the rank.",
    ("What can pay it? At each prime, conditions meet their own image under the prime's motion. At that prime the curve has a twin, rolled "
     "up from a flat sheet, and there the motion is a turn and a stretch. The points that come home are the ones the clock counted.", 0.8),
    ("So more points on the clock means more saved, and over all the primes the savings come to the flatness at the centre. "
     "One more independent point, and the bill couldn't be paid.", 0.4),
    "Then it runs backwards. A flat centre leaves conditions less room than they should have, and each order of flatness opens one "
    "perpendicular direction to slide in.",
    ("Each direction pins down a single point. Is it a fraction? Let one prime after another move the candidates. Whatever isn't a fraction "
     "gets moved, sooner or later. Only fractions stay.", 0.8),
    "So the independent points are as many as the flatness, and never more. The next proof also nests small inside big, with squares of space.",
]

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
    ax = world(fig)
    heading(ax, 'why the counts know the rank', B.a(0, 0.8) * (1 - B.a(1, 0.8)))
    if t < B.s(5) + 0.4:
        lattice(ax, t, B)
    if B.s(1) - 0.05 < t < B.s(3) + 0.9:
        circles(ax, t, B)
    if B.s(2) < t < B.s(3) + 1.4:
        tree(ax, t, B)
    if B.s(3) < t < B.s(4) + 0.9:
        tiled(ax, t, B)
    if B.s(4) < t < B.s(7) + 1.4:
        balance(ax, t, B)
    if B.s(5) < t < B.s(6) + 0.9:
        motion(ax, t, B)
    if B.s(7) < t < B.s(8) + 1.2:
        room(ax, t, B)
    if B.s(8) < t < B.s(9) + 0.9:
        sieve(ax, t, B)
    if t > B.s(9):
        equal(ax, t, B)


# ---------------------------------------------------------------------------------------------------- the lattice of points

HOMEL, NEARL = (8.2, 4.5, 2.05), (3.6, 5.35, 1.9)                        # (x, y, scale) of the lattice plane


def lat(t, B):
    return keyed(t, [(B.s(1) - 0.2, HOMEL), (B.s(1) + 1.2, (3.6, 4.6, 1.9)), (B.s(3), (3.6, 4.6, 1.9)), (B.s(3) + 1.0, NEARL),
                     (B.s(4), NEARL), (B.s(4) + 1.2, (4.4, 5.0, 1.9))])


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


def lattice(ax, t, B):
    d = D()
    T = lat(t, B)
    L0 = B.e(0) - B.s(0)
    go = B.q(0, 0.40 * L0, 2.0)                                          # from the curve to the plane
    a = 1.0
    a *= 1 - 0.93 * B.q(1, 1.2, 0.8) * (1 - B.q(3, 0.2, 0.9))            # dimmed while we are at the prime five
    a *= 1 - B.q(4, (B.e(4) - B.s(4)) * 0.62, 0.8)
    if a <= 0:
        return
    CV = (6.9, 4.9, 2.7, 0.98)
    if go < 1:
        for x, y in oval():
            glow(ax, *partial(CV[0] + CV[2] * x, CV[1] + CV[3] * y, B.q(0, 0.1, 1.8)), CURVE, 1 - go, lw=3.2)
    foc = {A0, B0_}
    near = {(int(m), int(n)) for m, n, _, _ in d['pts']}
    far = [at(T, vec(m, n)) for m in range(-24, 25) for n in range(-24, 25) if (m, n) not in near]
    far = np.array([q for q in far if 0.3 < q[0] < 15.7 and 0.6 < q[1] < 8.6])
    ax.plot(far[:, 0], far[:, 1], 'o', ms=6.2, color=GOLD, alpha=a * go * (0.85 if t < B.s(3) else 0.55), mec='none', zorder=3)
    for k, (m, n, x, y) in enumerate(d['pts']):
        v = vec(m, n)
        X, Y = at(T, v)
        r2 = v @ v
        if go < 1:
            cx, cy = CV[0] + CV[2] * x, CV[1] + CV[3] * y
            on = 0.7 < cy < 8.4 and cx < 15.6
            s = B.q(0, 0.8 + 0.25 * r2, 0.4)
            if on:
                X, Y, al = lerp(cx, X, go), lerp(cy, Y, go), s
            else:
                al = go
        else:
            al = 1.0
        if 0.4 < X < 15.6 and 0.6 < Y < 8.6 and (t < B.s(1) + 0.4 or (int(m), int(n)) not in foc):
            ax.plot([X], [Y], 'o', ms=6.2, color=GOLD, alpha=a * al * (0.85 if t < B.s(3) else 0.55), mec='none', zorder=3)
    ox, oy = at(T, (0, 0))
    ax.plot([ox], [oy], 'o', ms=9, mfc='none', mec=WHITE, mew=1.8, alpha=a * go * (1 - B.q(1, 0.2, 0.6)), zorder=3)
    # longer steps, longer numbers
    if t < B.s(1) + 0.8:
        xs = {(int(m), int(n)): s for (m, n, _, _), s in zip(d['pts'], d['xs'])}
        for i, (v, dx, dy, ha) in enumerate((((-1, 1), -0.2, 0.42, 'right'), ((3, 4), 0.25, 0.35, 'left'), ((-4, -1), -0.1, -0.5, 'center'),
                                             ((5, 3), 0.1, -0.5, 'center'))):
            s = seg(B.u(0) / L0, 0.58 + 0.08 * i, 0.66 + 0.08 * i) * (1 - B.q(1, 0, 0.6))
            if s > 0:
                X, Y = at(T, vec(*v))
                arrow(ax, ox, oy, lerp(ox, X, s), lerp(oy, Y, s), s, color=WHITE, lw=2.4, head=16)
                txt(ax, X + dx, Y + dy, xs[v].replace('-', '−'), s, size=24, color=mix(GOLD, WHITE, 0.4), ha=ha, zorder=8,
                    bbox=dict(fc=BG, ec='none', pad=2.5, alpha=0.9))
    # the two points we follow
    a2 = B.q(1, 0.1, 0.6) * (1 - B.q(4, 0.2, 0.7))
    fly = B.q(1, 1.3, 1.3) * (1 - B.q(3, 0.3, 0.9))
    for v, s, c in ((A0, r'$39$', WHITE), (B0_, r'$\frac{1}{9}$', BLUE)):
        X, Y = at(T, vec(*v))
        if v == B0_ and B.on(3):
            a2 *= 1 - seg(B.u(3) / (B.e(3) - B.s(3)), 0.67, 0.69)
        if t < B.s(1) + 1.3 or t > B.s(3) + 0.3:
            glowdot(ax, X, Y, c, a2, ms=13)
            txt(ax, X - 0.32, Y + (0.05 if v == A0 else 0.15), s, a2, size=30, color=c, ha='right')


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
    L1 = B.e(1) - B.s(1)
    u = B.u(1) / L1
    lev = 1.0 * seg(u, 0.50, 0.66) + 1.0 * seg(u, 0.74, 0.92)           # how many boxes deep we are
    zoom = RHO ** (-lev)
    focus = spot(DA[:2]) * min(1.0, lev)
    if t < B.s(2) + 0.7:
        a = B.q(1, 0.9, 0.8) * (1 - B.q(2, 0, 0.6))
        gold = [(4,)] if lev > 0.02 else []
        if lev > 1.02:
            gold.append((4, 2))
        nest(ax, C, R, focus, zoom, a, gold=gold, window=(0.9, 9.5, 0.75, 8.35), clipbox=(0.9, 9.5, 0.75, 8.35))
        for f, c, w in ((fA, WHITE, A0), (fB, BLUE, B0_)):
            X, Y = C[0] + R * zoom * (f[0] - focus[0]), C[1] + R * zoom * (f[1] - focus[1])
            s = B.q(1, 1.3, 1.3)
            x0, y0 = at(lat(t, B), vec(*w))
            glowdot(ax, lerp(x0, X, s), lerp(y0, Y, s), c, 1 - B.q(2, 0, 0.6), ms=13, zorder=7)
        # the last digits
        ad = B.q(1, 0.24 * L1, 0.8) * (1 - B.q(2, 0, 0.6))
        shared = (seg(u, 0.52, 0.60), seg(u, 0.76, 0.84))
        for y, s, dg, c in ((5.6, r'$39$', DA, WHITE), (4.2, r'$\frac{1}{9}$', DB, BLUE)):
            txt(ax, 10.6, y, s, ad, size=34, color=c, ha='center')
            txt(ax, 11.35, y, '…', ad, size=26, color=GREY, ha='center')
            for i in range(4):
                cc = mix(c, GOLD, shared[i]) if i < 2 else c
                ax.text(14.4 - 0.72 * i, y, str(dg[i]), color=cc, fontsize=40, ha='center', va='center', alpha=ad * (1 if i < 2 else 0.8))
        for i in range(2):
            if shared[i] > 0:
                ax.add_patch(mp.FancyBboxPatch((14.4 - 0.72 * i - 0.27, 3.72), 0.54, 2.38, boxstyle='round,pad=0.03,rounding_size=0.12',
                                               fc=mix(GOLD, BG, 0.75), ec=GOLD, lw=2, alpha=ad * shared[i], zorder=0.5))
        txt(ax, 12.9, 6.75, 'last digits, at five', ad, size=22, color=GREY, ha='center')
    if B.s(2) < t < B.s(3):
        functions(ax, t, B)


FUN = [(r'$x^3+x^2-2x$', lambda x, M: x ** 3 + x ** 2 - 2 * x), (r'$x^2+1$', lambda x, M: x * x + 1),
       (r'$3x-7$', lambda x, M: 3 * x - 7), (r'$x^4+x$', lambda x, M: x ** 4 + x)]


def functions(ax, t, B):
    """Four functions with whole coefficients: the two values always share the box the two points share."""
    L = B.e(2) - B.s(2)
    u = B.u(2) / L
    a = B.q(2, 0.2, 0.7)
    leave = seg(u, 0.46, 0.55)
    M = 5 ** 8
    xa, xb = 39, pow(9, -1, M)
    CL, CR, R = (3.6, 4.7), (12.1, 4.7), 2.75
    f = clip01((u - 0.08) / 0.38) * len(FUN)
    i = min(len(FUN) - 1, int(f))
    hop = ease(clip01((f - i) / 0.35))
    if leave < 1:
        nest(ax, CR, R, np.zeros(2), 1.0, a * (1 - leave), depth=3)
    val = lambda j, x: digits5(FUN[j][1](x, M) % M)
    for x, c in ((xa, WHITE), (xb, BLUE)):
        p1 = spot(val(i, x))
        p0 = spot(val(i - 1, x)) if i else np.array([0.0, 0.0])
        p = p0 + (p1 - p0) * hop
        glowdot(ax, CR[0] + R * p[0], CR[1] + R * p[1], c, a * (1 - leave), ms=9, r=2, zorder=8)
    b = spot(val(i, xa)[:2])
    ax.add_patch(mp.Circle((CR[0] + R * b[0], CR[1] + R * b[1]), R * RHO ** 2 * 1.25, fc='none', ec=GOLD, lw=3.2,
                           alpha=a * (1 - leave) * seg(hop, 0.8, 1.0), zorder=7))
    arrow(ax, 6.75, 4.7, 8.95, 4.7, a * (1 - leave), color=WHITE, lw=3, head=22)
    ax.text(7.85, 5.35, FUN[i][0], color=WHITE, fontsize=30, ha='center', va='center', alpha=a * (1 - leave))


# --------------------------------------------------------------------------------- the same boxes, seen as a tree

ROOT, DY, SP = (5.6, 7.7), 2.0, (1.75, 1.15, 0.95)


def branch(digs):
    x, y = ROOT
    for k, g in enumerate(digs):
        x += (g - 2) * SP[k]
        y -= DY
    return x, y


def tree(ax, t, B):
    """The boxes of the prime five open up into a tree: a box is a branch point, a digit is a choice of branch."""
    L = B.e(2) - B.s(2)
    u = B.u(2) / L
    a = B.q(2, 0.2, 0.7) * (1 - B.q(3, 0.3, 0.8))
    w = seg(u, 0.48, 0.66)                                               # boxes -> tree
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
    g1, g2 = seg(u, 0.66, 0.74), seg(u, 0.76, 0.86)                     # the first answer's path, then the second's
    for pth, g, c, off in ((pathA, g1, WHITE, 0.0), (pathB, g2, BLUE, 0.07)):
        if g > 0:
            P = np.array([pos[pth[:k]][:2] for k in range(4)])
            glow(ax, *partial(P[:, 0] + off, P[:, 1], g), c, a, lw=4, r=2, zorder=4)
    sh = seg(u, 0.84, 0.92)
    for k in range(2):                                                   # the shared trunk turns gold, one tile for each digit
        (x0, y0, _), (x1, y1, _) = pos[pathA[:k]], pos[pathA[:k + 1]]
        glow(ax, [x0, x1], [y0, y1], GOLD, a * sh, lw=8, r=3, zorder=6)
        txt(ax, 11.0, (y0 + y1) / 2, 'one shared digit: paid once', a * seg(u, 0.86 + 0.04 * k, 0.92 + 0.04 * k), size=24, color=GOLD)


# ------------------------------------------------------------------------------------------------- the square on a step

def tiled(ax, t, B):
    """The square on the step between two points, tiled by the primes where they agree, area log p for each digit."""
    d = D()
    L = B.e(3) - B.s(3)
    u = B.u(3) / L
    out = 1 - B.q(4, 0.1, 0.8)
    T = lat(t, B)
    base = vec(*A0)
    # which step: the square re-tiles as the far end hops to other points
    hops = [0.0, 0.69, 0.845]
    i = max(j for j in range(3) if u >= hops[j])
    w = seg(u, hops[i], hops[i] + 0.05) if i else 1.0
    v1, v0 = vec(*STEPS[i]), vec(*STEPS[max(0, i - 1)])
    v = v0 + (v1 - v0) * w
    n = np.array([v[1], -v[0]])                                          # the square stands on the right of the step
    A, S = np.array(at(T, base)), T[2]
    grow = seg(u, 0.36, 0.45)
    corner = [A, A + S * v, A + S * v + S * n * grow, A + S * n * grow]
    poly(ax, corner, mix(TEAL, BG, 0.80), out * grow, ec=TEAL, lw=2.4, zorder=2)
    arrow(ax, *A, *(A + S * v), out * B.q(3, 0.3, 0.6), color=WHITE, lw=3.4, head=20, zorder=6)
    if i:
        glowdot(ax, *(A + S * v), BLUE, out, ms=13)
    data = d['tiles_%d_%d' % STEPS[i]]
    ps = sorted((int(p) for p in data[2:]), reverse=True)
    if STEPS[i] == (4, 7):
        ps = [5, 5, 7, 2]
    areas = [math.log(p) for p in ps] + [data[1]]
    rects = squarify(areas)
    s = math.sqrt(sum(areas))
    ev, en = v1 / np.linalg.norm(v1), np.array([v1[1], -v1[0]]) / np.linalg.norm(v1)
    P = lambda a, b: A + S * (ev * b + en * a)
    for j, ((x, y, w_, h), p) in enumerate(zip(rects, ps + [0])):
        if i == 0:
            st = (0.07 + 0.045 * j) if j < 2 else (0.19 + 0.06 * (j - 2)) if p else 0.565
            f = seg(u, st, st + 0.06)
        else:
            f = seg(u, hops[i] + 0.035 + 0.008 * j, hops[i] + 0.06 + 0.008 * j)
        if i + 1 < len(hops):
            f *= 1 - seg(u, hops[i + 1] - 0.012, hops[i + 1] + 0.004)
        if f <= 0:
            continue
        c0 = np.array([x + w_ / 2, y + h / 2])
        q = [P(*(c0 + f * (np.array(e) - c0))) for e in ((x, y), (x + w_, y), (x + w_, y + h), (x, y + h))]
        if i == 0 and j < 2:                                             # the two fives arrive from the tree
            z = f
            k0 = branch(tuple(DA[:j + 1]))
            shift = np.array([k0[0], k0[1] + DY / 2]) - P(*c0)
            q = [e + shift * (1 - z) for e in q]
        col = PURPLE if p == 0 else mix(GOLD, BG, 0.10 + 0.13 * (j % 3))
        poly(ax, q, col, out * f, zorder=4)
        m = P(*c0)
        sz = min(w_, h) * S
        if p and sz > 0.35:
            ax.text(*m, str(p), color=BG, fontsize=min(40, 26 * sz + 8), ha='center', va='center', alpha=out * seg(f, 0.7, 1), zorder=5)
        if p == 0:
            e = P(x + w_, y + h / 2)
            if i == 0:
                ax.plot([m[0], 10.55], [m[1], m[1] - 0.25], color=PURPLE, lw=1.6, alpha=out * f)
                txt(ax, 10.7, m[1] - 0.25, 'the rest: at infinity', out * f, size=26, color=mix(PURPLE, WHITE, 0.35), zorder=8,
                    bbox=dict(fc=BG, ec='none', pad=2.5, alpha=0.9))
            elif sz > 0.3:
                ax.text(*m, r'$\infty$', color=WHITE, fontsize=22, ha='center', va='center', alpha=out * f, zorder=5)
    # the arithmetic anyone can check
    a = out * (1 - seg(u, 0.66, 0.69))
    for x_, y_, w_, h_ in ((10.6, 5.35, 4.7, 2.55),):
        ax.add_patch(mp.FancyBboxPatch((x_, y_), w_, h_, boxstyle='round,pad=0,rounding_size=0.2', fc=BG, ec='none', alpha=0.92 * out * seg(u, 0.04, 0.1), zorder=3))
    formula(ax, 12.95, 7.2, [(r'$39$', WHITE), (r'$-$', GREY), (r'$\frac{1}{9}$', BLUE), (r'$=$', WHITE), (r'$\frac{350}{9}$', WHITE)],
            a * seg(u, 0.05, 0.11), size=38, gap=0.16)
    formula(ax, 12.95, 5.95, [(r'$350$', WHITE), (r'$=$', WHITE), (r'$5\cdot 5\cdot 7\cdot 2$', GOLD)], a * seg(u, 0.12, 0.18), size=38, gap=0.16)
    b = out * seg(u, 0.69, 0.74)
    txt(ax, 12.95, 7.0, 'any step', b, size=32, color=WHITE, ha='center')
    txt(ax, 12.95, 6.2, 'the same law', b, size=32, color=GOLD, ha='center')


# --------------------------------------------------------------------------------------------- the bill and the balance

PIV, HALF, U = (8.0, 2.35), 5.4, 1.45


def beam(ax, th, a, zorder=3):
    c, s = math.cos(th), math.sin(th)
    ax.add_patch(mp.Polygon([(PIV[0] - 0.42, PIV[1] - 0.85), (PIV[0] + 0.42, PIV[1] - 0.85), PIV], closed=True, color=GREY, alpha=a, zorder=zorder))
    glow(ax, [PIV[0] - HALF * c, PIV[0] + HALF * c], [PIV[1] - HALF * s, PIV[1] + HALF * s], WHITE, a, lw=4, r=2, zorder=zorder)
    return lambda x, y=0.0: (PIV[0] + x * c - y * s, PIV[1] + x * s + y * c)


def balance(ax, t, B):
    d = D()
    L4, L6 = B.e(4) - B.s(4), B.e(6) - B.s(6)
    u4, u6 = B.u(4) / L4, B.u(6) / L6
    if t < B.s(5) + 0.8:
        # conditions slide along two perpendicular directions of the lattice; each slide leaves its square
        T = lat(t, B)
        gone = 1 - B.q(5, 0, 0.7)
        s1, s2 = seg(u4, 0.24, 0.40), seg(u4, 0.44, 0.60)
        fly = seg(u4, 0.68, 0.84)
        S, o = T[2], np.array(at(T, (-0.55, -0.55)))
        bt = seg(u4, 0.62, 0.74)
        P = beam(ax, 0.10 * seg(u4, 0.80, 0.96), bt * gone)
        th = 0.10 * seg(u4, 0.80, 0.96)
        for k, (s, x0, y0) in enumerate(((s1, o[0], o[1] - 0.0), (s2, o[0] + S, o[1]))):
            if s <= 0:
                continue
            # a unit square standing on the slide: below the first, right of the second
            c0 = np.array([x0, y0 - S]) if k == 0 else np.array([x0, y0])
            w, h = (S * s, S) if k == 0 else (S, S * s)
            tx, ty = P(-HALF + 0.25 + k * U * 1.06)
            x, y = lerp(c0[0], tx, fly), lerp(c0[1], ty, fly)
            sz = lerp(1.0, U / S, fly)
            c, si = math.cos(th * fly), math.sin(th * fly)
            q = [(0, 0), (w * sz, 0), (w * sz, h * sz), (0, h * sz)]
            poly(ax, [(x + a * c - b * si, y + a * si + b * c) for a, b in q], TEAL, 0.9 * gone, ec=mix(TEAL, WHITE, 0.4), lw=2, zorder=5)
        cl = [(0, 0), (0.17, 0.12), (-0.15, 0.13), (0.1, -0.16), (-0.13, -0.11)]
        a = seg(u4, 0.02, 0.1) * (1 - seg(u4, 0.63, 0.69))
        for (dx, dy) in cl:
            X, Y = o[0] + S * s1 + dx, o[1] + S * s2 + dy
            ax.plot([X, X], [Y, Y + 0.2], color=WHITE, lw=2, alpha=a, zorder=7)
            glowdot(ax, X, Y + 0.2, WHITE, a, ms=6, r=1, zorder=7)
        arrow(ax, o[0], o[1], o[0] + S * max(s1, 0.02), o[1], a, color=WHITE, lw=3.2, head=18, zorder=6)
        if s2 > 0:
            arrow(ax, o[0] + S, o[1], o[0] + S, o[1] + S * s2, a, color=WHITE, lw=3.2, head=18, zorder=6)
        txt(ax, 3.9, 4.6, 'the bill: one square for each direction', seg(u4, 0.82, 0.92) * gone, size=26, color=TEAL)
        txt(ax, 14.9, 1.1, 'schematic', seg(u4, 0.1, 0.2) * gone * 0.9, size=18, color=GREY, ha='right')
        return
    if t < B.s(6):
        return
    # beat 6: the same bill, and what the primes pay
    a = B.q(6, 0.1, 0.8) * (1 - B.q(7, 0.1, 0.9))
    T, sv = d['T'], d['save']
    pr = seg(u6, 0.14, 0.60)
    k = pr * (len(T) - 1)
    paid = float(np.interp(k, np.arange(len(T)), sv)) * min(1.0, pr / 0.06)
    third = seg(u6, 0.74, 0.80) * (1 - seg(u6, 0.92, 0.97))
    th = 0.10 * (1 - min(1.0, paid / 2)) + 0.13 * third
    P = beam(ax, th, a)
    x, y = P(-HALF + 0.25)
    squares(ax, x, y, U, 2, TEAL, a * 0.92, th=th)
    x, y = P(HALF - 0.25 - 2 * U * 1.06)
    squares(ax, x, y, U, paid, GOLD, a * 0.95, th=th)
    if third > 0:
        dx, dy = P(-HALF + 0.25 + 2 * U * 1.06, 1.9 * (1 - seg(u6, 0.74, 0.80)))
        squares(ax, dx, dy, U, 1, RED, a * third, th=th)
    # the total of the savings as the primes go by
    x0, x1, y0, h = 4.2, 12.6, 5.35, 1.08
    X = lambda TT: x0 + (TT - T[0]) / (T[-1] - T[0]) * (x1 - x0)
    ax.plot([x0, x1], [y0, y0], color=GREY, lw=1.6, alpha=0.8 * a)
    for v, s in ((10, '10'), (1000, r'$10^3$'), (1e6, r'$10^6$')):
        ax.text(X(math.log(v)), y0 - 0.33, s, color=GREY, fontsize=18, ha='center', va='center', alpha=a)
    ax.text(x0 - 0.2, y0 - 0.33, 'primes up to', color=GREY, fontsize=18, ha='right', va='center', alpha=a)
    m = int(k) + 1
    glow(ax, X(T[:m]), y0 + h * sv[:m], GOLD, a, lw=3.4, r=2)
    glowdot(ax, X(T[m - 1]), y0 + h * sv[m - 1], GOLD, a, ms=11)
    f = a * seg(u6, 0.50, 0.60)
    ax.plot([x0, x1 + 0.2], [y0 + 2 * h] * 2, color=YELLOW, lw=1.8, ls=(0, (5, 5)), alpha=0.8 * f)
    # the function of part one, touching its centre twice over
    lx, ly = 14.2, y0 + 2 * h - 0.35
    glow(ax, lx + d['u'] * 1.35, ly + 0.95 * d['Lam'], CURVE, f, lw=3, r=2)
    ax.plot([lx - 1.15, lx + 1.15], [ly, ly], color=GREY, lw=1.2, alpha=f)
    ax.plot([lx, lx], [ly - 0.35, ly + 0.95], color=YELLOW, lw=1.4, alpha=f)
    txt(ax, lx, ly - 0.65, 'flatness 2', f, size=22, color=CURVE, ha='center')
    txt(ax, x0 - 0.2, y0 + 2 * h, 'saved', f, size=22, color=GOLD, ha='right')
    txt(ax, 4.4, 4.28, 'the bill: rank', a * (1 - third), size=24, color=TEAL, ha='center')
    txt(ax, 11.6, 4.28, 'saved at the primes', a * seg(u6, 0.3, 0.4) * (1 - third), size=24, color=GOLD, ha='center')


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
    L = B.e(5) - B.s(5)
    u = B.u(5) / L
    out = 1 - B.q(6, 0, 0.8)
    # 1. the sheet: turned and stretched, it lands on itself, on one corner in five
    a = seg(u, 0.03, 0.08) * (1 - seg(u, 0.35, 0.40)) * out
    if a > 0:
        C, S = (8.0, 4.35), 1.12
        turn = seg(u, 0.13, 0.30)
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
            ax.plot(*put(z), 'o', ms=13, mfc='none', mec=WHITE, mew=2.2, alpha=a, zorder=6)
            glowdot(ax, *put(W * z), WHITE, a, ms=11, r=2, zorder=6)
        txt(ax, 0.75, 7.85, "five's motion, on a flat sheet: turn, and stretch", a * seg(turn, 0, 0.2), size=28, color=GOLD, zorder=9,
            bbox=dict(fc=BG, ec='none', pad=5, alpha=0.92))
    # 2. one piece of the sheet rolls up into the curve
    b = seg(u, 0.35, 0.40) * out
    if b <= 0:
        return
    w = seg(u, 0.38, 0.55)
    side = seg(u, 0.50, 0.58)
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
    go = seg(u, 0.60, 0.77)                                              # everything moves
    if done:
        rng = np.random.default_rng(3)
        for q in range(14):                                              # most points end up somewhere new
            z0 = complex(rng.uniform(0, 1), 0) + rng.uniform(0, 1) * OM
            dz = PI * z0 - z0
            s0, t0 = z0.real - 0.5 * z0.imag / R5, z0.imag / R5
            ds, dt = dz.real - 0.5 * dz.imag / R5, dz.imag / R5
            ds, dt = ds - round(ds), dt - round(dt)                      # drawn by the shortest way to where it lands
            fade = seg(u, 0.57, 0.60) * (1 - seg(u, 0.78, 0.82))
            if fade > 0.02:
                S3.ball(donut(s0 + go * ds, t0 + go * dt, lift=0.08), 0.085, WHITE, a=1.0 * (fade > 0.3), n=6, spec=0.1)
        close = [seg(u, 0.78 + 0.016 * k, 0.83 + 0.016 * k) for k in range(9)]
        for k, (_, (wa, wb), (s0, t0)) in enumerate(fixed()):
            if u < 0.57:
                break
            S3.ball(donut(s0 + go * wa, t0 + go * wb, lift=0.08), 0.125, GOLD, n=8, spec=0.3)
            if (wa, wb) != (0, 0) and go > 0.02:
                tau = np.linspace(0, go, max(8, int(90 * go)))
                c = rgb(mix(mix(GOLD, BG, 0.45), YELLOW, close[k]))
                S3.tube(donut(s0 + wa * tau, t0 + wb * tau, lift=0.05), 0.03 + 0.02 * close[k], c, sides=6, closed=False, spec=0.15, bias=0.12)
    S3.draw(ax, a=b if b > 0.98 else b, zorder=3)
    txt(ax, cx, 1.0, 'a twin of the curve at five', seg(u, 0.38, 0.43) * out, size=26, color=BLUE, ha='center', zorder=8)
    # 3. the clock: the same nine points
    e = seg(u, 0.66, 0.74) * out
    if e > 0:
        x0, y0, c = 10.9, 2.35, 0.80
        ax.add_patch(mp.Rectangle((x0, y0), 5 * c, 5 * c, fc=mix(CURVE, BG, 0.88), ec=CURVE, lw=1.8, alpha=e, zorder=1))
        for k in range(1, 5):
            ax.plot([x0 + k * c] * 2, [y0, y0 + 5 * c], color=CURVE, lw=0.8, alpha=0.35 * e)
            ax.plot([x0, x0 + 5 * c], [y0 + k * c] * 2, color=CURVE, lw=0.8, alpha=0.35 * e)
        for k in range(5):
            ax.text(x0 + (k + 0.5) * c, y0 - 0.3, str(k), color=GREY, fontsize=19, ha='center', va='center', alpha=e)
            ax.text(x0 - 0.28, y0 + (k + 0.5) * c, str(k), color=GREY, fontsize=19, ha='center', va='center', alpha=e)
        for k, P in enumerate(clock5()):
            f = seg(u, 0.78 + 0.016 * k, 0.83 + 0.016 * k) * out
            if P is None:
                glowdot(ax, x0 + 2.5 * c, y0 + 5 * c + 0.62, GOLD, f, ms=15)
                txt(ax, x0 + 2.5 * c + 0.35, y0 + 5 * c + 0.62, 'at infinity', f, size=19, color=GREY)
            else:
                glowdot(ax, x0 + (P[0] + 0.5) * c, y0 + (P[1] + 0.5) * c, GOLD, f, ms=15)
        txt(ax, x0 + 2.5 * c, 1.35, 'nine come home, nine counted', seg(u, 0.93, 0.97) * out, size=24, color=GOLD, ha='center')


# ------------------------------------------------------------------------------------------------------- backwards: room

def room(ax, t, B):
    """Two conditions of width two leave a two by two room; coupling them with strength q loses q x q for each order of the zero."""
    d = D()
    L = B.e(7) - B.s(7)
    u = B.u(7) / L
    a = B.q(7, 0.3, 0.9)
    out = 1 - B.q(8, 0, 0.8)
    go = seg(u, 0.74, 0.92)
    s = 2.55
    x0, y0 = 8.6, 1.75
    q = seg(u, 0.34, 0.60)
    # the flat function
    lx, ly = 3.7, 3.0
    gl = a * out * (1 - 0.6 * go)
    ax.plot([lx - 2.9, lx + 2.9], [ly, ly], color=GREY, lw=1.6, alpha=gl)
    glow(ax, [lx, lx], [ly - 0.8, ly + 3.6], YELLOW, 0.6 * gl, lw=1.8, r=2, zorder=1)
    X, Y = lx + d['u'] * 3.4, ly + 3.0 * d['Lam']
    glow(ax, X, Y, CURVE, gl, lw=4, r=3)
    th = np.abs(d['u']) < 0.02 + 0.2 * q
    glow(ax, X[th], Y[th], WHITE, gl * seg(u, 0.18, 0.28), lw=4, r=3, zorder=5)
    txt(ax, lx, ly - 1.15, 'flat, twice over', gl, size=24, color=CURVE, ha='center')
    # the room and its two missing corners
    ax.add_patch(mp.Rectangle((x0, y0), 2 * s, 2 * s, fc=mix(BLUE, BG, 0.70), ec=BLUE, lw=2.4, alpha=a * out * (1 - 0.8 * go), zorder=2))
    ax.plot([x0 + s] * 2, [y0, y0 + 2 * s], color=BLUE, lw=1.2, alpha=0.6 * a * out * (1 - go), zorder=2.5)
    ax.plot([x0, x0 + 2 * s], [y0 + s] * 2, color=BLUE, lw=1.2, alpha=0.6 * a * out * (1 - go), zorder=2.5)
    txt(ax, x0 + s, y0 + 2 * s + 0.42, 'room left for functions', a * out * (1 - go), size=24, color=BLUE, ha='center')
    txt(ax, x0 + s, 1.1, 'schematic', a * out * (1 - go) * 0.9, size=18, color=GREY, ha='center')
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
        w = seg(u, 0.86, 0.96) * out
        arrow(ax, o[0], o[1], o[0] + s * 1.0, o[1], w, color=WHITE, lw=4, head=24, zorder=7)
        arrow(ax, o[0], o[1], o[0], o[1] + s * 1.0, w, color=WHITE, lw=4, head=24, zorder=7)
        k = 0.3
        ax.plot([o[0] + k, o[0] + k, o[0]], [o[1], o[1] + k, o[1] + k], color=WHITE, lw=2, alpha=w, zorder=7)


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
    L = B.e(8) - B.s(8)
    u = B.u(8) / L
    a = B.q(8, 0.3, 0.8) * (1 - B.q(9, 0, 0.8))
    T = (8.0 + 0.96 * 5.9, 5.35, 5.9, 1.50)
    f = lambda x, y: (T[0] + T[2] * x, T[1] + T[3] * y)
    (x, y), _ = oval()
    glow(ax, *f(x, y), CURVE, 0.75 * a, lw=3.2, r=2, zorder=1)
    xm = [f(-2.2, -0.5), f(0.27, -0.5)]
    ax.plot([xm[0][0], xm[1][0]], [xm[0][1]] * 2, color=YELLOW, lw=1.8, ls=(0, (6, 5)), alpha=0.7 * a, zorder=1)
    st, dt = 0.26, 0.080
    i = min(len(SP_) - 1, max(0, int((u - st) / dt)))
    if u > st - 0.02:
        pa = a * (1 - seg(u, 0.90, 0.95))
        ax.text(8.0, 4.60, str(SP_[i]), color=WHITE, fontsize=58, ha='center', va='center', alpha=pa * seg(u, st - 0.02, st + 0.02))
        flip_ = seg(u, st + i * dt, st + (i + 0.45) * dt)
        for sx in (-1, 1):
            ax.add_patch(mp.FancyArrowPatch((8.0 + 1.5 * sx, 5.45), (8.0 + 1.5 * sx, 3.75), arrowstyle='<|-|>', mutation_scale=20, lw=3,
                                            color=YELLOW, connectionstyle=f'arc3,rad={-0.5 * sx}', alpha=pa * (0.35 + 0.65 * (1 - abs(2 * flip_ - 1))),
                                            zorder=3))
    for (cx, cy, hit) in candidates():
        ap = seg(u, 0.03 + 0.04 * (cx + 2) / 2, 0.10 + 0.04 * (cx + 2) / 2)
        if hit is None:
            X, Y = f(cx, cy)
            end = seg(u, 0.84, 0.92)
            glowdot(ax, X, Y, GOLD, a * ap, ms=lerp(12, 18, end), r=3 if end else 2, zorder=6)
            gen = (cx, round(cy, 6)) in ((-1.0, 1.0), (0.0, 0.0))
            if gen:
                ax.plot([X], [Y], 'o', ms=30, mfc='none', mec=WHITE, mew=2.8, alpha=a * end, zorder=7)
            continue
        j = SP_.index(hit)
        z = seg(u, st + j * dt, st + (j + 0.45) * dt)
        gone = 1 - seg(u, st + (j + 0.5) * dt, st + (j + 1.1) * dt)
        X, Y = f(cx, lerp(cy, -1 - cy, z))
        glowdot(ax, X, Y, mix(GOLD, RED, min(1, 3 * z)), a * ap * gone, ms=11, r=1, zorder=5)
    for gx, gy in ((-1.0, 1.0), (0.0, 0.0)):
        e = seg(u, 0.88, 0.97) * a
        x1, y1 = f(gx, gy)
        n = math.hypot(x1 - 8.0, y1 - 4.6)
        arrow(ax, 8.0, 4.6, 8.0 + (x1 - 8.0) * e * (1 - 0.42 / n), 4.6 + (y1 - 4.6) * e * (1 - 0.42 / n), e, color=WHITE, lw=3.4, head=20)
    txt(ax, 8.0, 1.35, 'moved by a prime: not a fraction', a * seg(u, st + 0.05, st + 0.12) * (1 - seg(u, 0.82, 0.87)), size=24, color=RED, ha='center')
    txt(ax, 8.0, 1.35, 'never moved: fractions', a * seg(u, 0.86, 0.92), size=26, color=GOLD, ha='center')


# --------------------------------------------------------------------------------------------- the two numbers are equal

def equal(ax, t, B):
    L = B.e(9) - B.s(9)
    u = B.u(9) / L
    a = B.q(9, 0.3, 0.8)
    go = seg(u, 0.46, 0.62)
    s = lerp(U, 2.0, go)
    beamfade = a * (1 - seg(u, 0.42, 0.50))
    if beamfade > 0:
        beam(ax, 0.0, beamfade)
        ax.text(8.0, 3.55, '=', color=GREEN, fontsize=80, ha='center', va='center', alpha=beamfade * seg(u, 0.16, 0.24))
        txt(ax, PIV[0] - HALF + 0.25 + U, 4.3, 'rank', beamfade, size=28, color=TEAL, ha='center')
        txt(ax, PIV[0] + HALF - 0.25 - U, 4.3, 'flatness', beamfade, size=28, color=GOLD, ha='center')
        txt(ax, 8.0, 5.6, 'both ways, checked by machine', beamfade * seg(u, 0.22, 0.32), size=26, color=GREEN, ha='center')
    # the four squares gather into one block, and the block fills with smaller ones
    home = [(PIV[0] - HALF + 0.25 + k * U * 1.06, PIV[1]) for k in range(2)] + [(PIV[0] + HALF - 0.25 - 2 * U * 1.06 + k * U * 1.06, PIV[1])
                                                                               for k in range(2)]
    gx, gy = 6.0, 2.4
    goal = [(gx, gy + 2.0), (gx, gy), (gx + 2.0, gy + 2.0), (gx + 2.0, gy)]
    fine = seg(u, 0.64, 0.74)
    fine2 = seg(u, 0.78, 0.88)
    zoom = 1 + 0.35 * seg(u, 0.62, 0.95)
    Z = lambda x, y: (8.0 + (x - 8.0) * lerp(1, zoom, go), 4.4 + (y - 4.4) * lerp(1, zoom, go))
    for k in range(4):
        x, y = lerp(home[k][0], goal[k][0], go), lerp(home[k][1], goal[k][1], go)
        c = mix(TEAL if k < 2 else GOLD, BLUE, go)
        P = [Z(x, y), Z(x + s, y), Z(x + s, y + s), Z(x, y + s)]
        poly(ax, P, mix(c, BG, 0.62 * go), a, ec=mix(c, WHITE, 0.3), lw=2.4, zorder=4)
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
                    th = 2 * math.pi * (0.3 * t + 0.21 * i + 0.13 * j) + np.linspace(0, 1.5 * math.pi, 30)
                    r = 0.27 * h * zoom
                    ax.plot(X + r * np.cos(th), Y + r * np.sin(th), color=GOLD, lw=1.8, alpha=0.9 * a * f * (1 - fine2 if lev == 1 else 1),
                            solid_capstyle='round', zorder=6)
