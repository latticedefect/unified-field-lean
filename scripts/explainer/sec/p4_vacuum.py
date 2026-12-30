"""Empty space with energy in it: why the energy of a curled-up M-theory vacuum is positive exactly on the mirror at one half, how narrow the room for
it is, the minimum the project certifies, and its fluxes in E eight.

The viewer should come away having seen one curve do it all: the size of the curled directions is a ball on a curve, the curve is our quadratic, its two
crossings meet at one half, leave the line along the mirror and lift the well clear of zero; a little further and the well opens.

In the picture x is the tightness (one over the cube of the size, in units of B/C), so the curve is x^6 (q - x + x^2), q = AC/B^2, and its crossings
are s and 1 - s with s (1 - s) = q: the vertical line at x = 1/2 IS the mirror. Heights are magnified (x^6 is small); the shape is exact.

Claims:
- dark energy has the same density everywhere and does not thin out, so expansion speeds up -> observation and classical cosmology
- M-theory has seven more directions; the energy of our empty space is the height of the potential at the rest point -> arXiv:2612.30255
- the first three terms: twist (curvature) a^2/4, flux l^2/4, sheets of negative tension -a l/2 (the paper's five-planes, orientifold planes, so not membranes), together ((a - l)/2)^2
  -> Vendor/Whole/Dec21/FrontierDeSitter/HeckeWell.lean:383 tension_completes_square; for every size of the first and third the curve only touches zero
  -> HeckeWell.lean:364 first_balance_extremal. Drawn: x^3 (sqrt A - sqrt B x)^2, and the two amplitudes divided by x^(3/2)
- three terms again: A x^6 - B x^7 + C x^8 -> HeckeWell.lean:50 radial_eq_pot, :56 pot_hecke. What they are: ReferencePotential.lean:46 refEnergy with the paper's scaling
  (X, Y as the 5/2 power of the size, the rest as the first): A = the magnetic field on the E8 wall (and what is left of the square), B = the Casimir energy less
  two fluxes, C = the third flux; recomputed here from the Lean's definitions: q = 0.25073
- a well below zero iff two crossings, at zero iff they meet, above zero iff none -> HeckeWell.lean:258 vacuum_regime; above zero iff s is on the line one half (off its centre)
  -> HartnollTurokVacuum.lean:59 vacuum_selberg
- negative vacuum energy: the universe falls back in the end; positive: it can stretch for ever, faster and faster -> classical cosmology (the inset is schematic)
- the window: 1/4 < q < 1/4 + 1/192 -> HeckeWell.lean:151 exists_well_iff, :301 paper_window, HartnollTurokVacuum.lean:79 window_selberg; drawn: the crossings climb to 0.0722
- G. Bruno De Luca, Eva Silverstein, Gonzalo Torroba, A Frontier de Sitter model in M theory, arXiv:2612.30255, 18 December 2026: checked on arXiv
- their reference potential, in all eleven fields with the whole winding sum, has a local minimum with 6.96e-35 < V < 7.04e-35
  -> ReferenceMinimum.lean:330 exists_deSitter_minimum; the step: higher on the boundary of a compact box than at its centre -> :100 interior, ReferenceGain.lean gain
  Drawn: the potential recomputed on the walls of that box (|y| <= 1/500, |dx|, |dy| <= 1/1000, |b| <= 1/10), on planes through its centre turning through all eleven
  directions; the heights of the rim are on a compressed scale (labelled), all above the centre
- scope: that M-theory realises it rests on the paper's assumptions -> its abstract; ReferenceMinimum.lean, module text. It is far larger than the measured one -> observation
- near a singularity such energies act as walls for a ball in ten directions -> Damour, Henneaux, Nicolai (cited in WallLattice.lean); each term is a wall:
  WallLattice.lean:64 energies_are_walls. The twist and the eight fluxes span five of the ten dimensions and stand behind the table's own ten sides (checked: each
  is a sum of several of the walls of Dec24/PlaneJoins/TriangleStar.lean:1105 starWall), so the five-sided room is schematic and is left open at its corners; the lattice of walls is E8 and one added plane -> :162 split_gram, :172 split_span; the plane of the step: Dec24/PlaneJoins/WallPlane.lean:308 kneser_walls
- the fold keeps eight fluxes -> FluxQuaternion.lean:61 kept_fluxes; all eight are shortest vectors of that E8 -> :538 flux_octavians (checked again in `prepare`)
- as quaternions they are (1 +- i +- j +- k)/2: real part one half -> :130 flux_units
- two kinds, swapped by u -> 1 - u, which for them is the conjugate -> FluxQuantumNumbers.lean:55 swap_sector, :58 quantum_numbers; the paper's own four fluxes
  are all of one kind -> FluxQuaternion.lean:313 reference_fluxes, FluxQuantumNumbers.lean:51 parity_sector
Not said: colour (FluxColour.lean: an assignment, and V.9's subject); that the small table is three of the big one's walls (it is a slice: AE3Star.lean:89).
27 December: "quaternion" is said in plain words, a number with one real part and three imaginary ones; three breaths.
"""
import itertools
from engine import cue as word_at
from kit import *
from p4_join import mirror, rose, e8_roots

TITLE = 'Empty space with energy in it'
BEATS = [
    ("Empty space isn't quite empty. Every litre holds the same tiny energy, and as space grows there are only more litres. So everything flies apart, faster and faster. "
     "Where could such energy come from?"),
    ("M-theory has seven more directions, curled up too small to see. Their size is a ball on a curve: where it rests is how big they are, and its height is the energy "
     "of empty space."),
    ("Three things push first: a twist in the curled space, a flux threaded through it, and sheets of negative tension. The sheets' share is twist times flux, so what's "
     "left is a square, on the gap between the two. And the gap can always close. Energy: exactly zero.", 0.6),
    ("The rest is far smaller, and again it comes in three: a field on a wall, one more flux, and between them the trembling of empty space, less two more fluxes. It's our quadratic "
     "again, but now the middle one is free."),
    ("More trembling, and the curve cuts the line twice. The ball rests below zero, and a universe like that falls back in the end.", 0.2),
    ("Less, and the crossings meet, at one half. Then they leave the line, up and down the mirror, and lift the well clear. The ball rests above zero: a universe that can "
     "stretch forever, as ours seems to.", 0.7),
    ("But the window is narrow. A little higher up the mirror, and the well opens. The ball rolls out, and the curled directions unwind.", 0.4),
    ("Does anything really sit there? This December, Bruno De Luca, Eva Silverstein and Gonzalo Torroba wrote down a curve with eleven knobs. The project has certified its "
     "well. Fence in a point: on every wall, in all eleven directions, the energy is higher than at the centre. So a lowest point is inside.", 0.6),
    ("It's above zero, by a number with thirty-four zeros after the point: tiny, and still far more than ours. One caution: that's their reference function. That M-theory "
     "really does this rests on their assumptions."),
    ("Near a Big Bang, the twist and each flux become a wall for a ball in ten directions. They all lie in one lattice we know: E eight, and the added plane of the step."),
    ("The curled space is folded, and eight fluxes survive. All eight are shortest vectors of that E eight. Write each as a number with one real part and "
     "three imaginary ones, and every real part is one half. Turn, and they're the "
     "corners of a cube, standing in the mirror. Two kinds, and our flip swaps them. Theirs are all of one."),
    ("So the mirror at one half is where the energy of nothing turns positive. Turok asks what else could sit behind a mirror.", 0.2),
]

TWIST, FLUX, MEMB, TREM = GOLD, BLUE, RED, TEAL
Q0, Q1 = 0.25, 0.25 + 1 / 192                          # the window
QP = 0.25073228517                                     # the paper's point, recomputed in prepare
KX, KV, YL = 25.0, 4.7e4, 3.15                         # units for one of tightness; for one of energy; where zero is
X_ = lambda x: 8 + KX * (np.asarray(x) - 0.5)
V_ = lambda q, x: x ** 6 * (q - x + x * x)


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.15) / d)


def lab(ax, x, y, s, a, color=WHITE, size=24, ha='center', va='center', z=12, **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va=va, zorder=z, **kw)


# ================================================================================================================= the data

L0 = np.array([267756.465904, 1317.228441, 29.492518, 19.515171, 197.912862, 14.839138, 31.272683])     # ReferenceChart.lean:26, ReferenceCentre.lean:28
D0 = 8960 / 14839138
BASIS = np.array([[20624, -616339, 280462, 543119, 550663, 1046211, 2115447, 104654], [0, 616684, 280431, 543162, 550644, -51592, 700206, 57315],
                  [0, 0, 561054, 150138, 289970, 233438, 759218, 53791], [0, 0, 0, 935915, -51974, 260623, 394769, 3585],
                  [0, 0, 0, 0, 431944, 250571, 416841, 31712], [0, 0, 0, 0, 0, 1097865, 1000592, 26712], [0, 0, 0, 0, 0, 0, 829415, 41255],
                  [0, 0, 0, 0, 0, 0, 0, 20686]]) / 1e6                                                    # ReferenceForm.lean:98
SIMPLE = np.array([[1, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, -1, 0], [0, 1, 0, 0, 0, 1, 0, 0, 1, 0],
                   [0, 0, 0, 1, 0, -1, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 1, 0, -1, 0, 0, 0]])
DELTA = np.array([2, 2, 2, 1, 1, 1, 1, 2, 2, 1])
FLUXES = list(itertools.product((1, 0), repeat=3))      # which of each pair of directions is a leg


def flux_wall(e):
    c = lambda k, p, q: p if e[k] else q
    return np.array([1, 1, 1, c(0, 0, 1), c(1, 0, 1), c(0, 1, 0), c(1, 1, 0), c(2, 0, 1), c(2, 1, 0), 0])


def pair(a, b):
    return a @ b - a.sum() * b.sum() / 9


def prepare(work):
    path = data_path(work, 'p4_vacuum.npz')
    if os.path.exists(path):
        return
    x, y, u, v, f, w, z = L0
    h, hp = np.arange(-14, 14) + 0.5, np.arange(0, 12) + 0.5
    t, s, a, b, c = np.meshgrid(h, h, hp, hp, hp, indexing='ij')
    m = (f * (t - 5 / 6 * s) - D0 * w * s) ** 2 + (w * s) ** 2 + (u * a) ** 2 + (v * b) ** 2 + (z * c) ** 2 < 200.0 ** 2
    W = [q[m] for q in (t, s, a, b, c)]

    def terms(p):
        x, y, u, v, f, w, z, dx, dy, dw, bb = p
        t, s, a, b, c = W
        S = 8 * (((f * (t - 5 / 6 * s) + dw * w * s) ** 2 + (w * s) ** 2 + (u * a) ** 2 + (v * b) ** 2 + (z * c) ** 2) ** -5.5).sum()
        l = 8 / (u * v * f * z)
        return [(4 * f / (x * y) - l) ** 2 / 4 + l * l * (dx * dx + dy * dy + dw * dw) / 4, (2 / 3 / (x * v * w * z) - l * dw * dx) ** 2 / 4,
                (2 / 3 / (y * u * w * z) + l * dw * dy) ** 2 / 4, ((79966 + 16 * bb * bb) / (x * y * f * z) - l * dx * dy) ** 2 / 4,
                2 / z * (1 / (3 * (x * u) ** 2) + 16 * bb * bb / (x * y) ** 2), 945 / math.pi ** 6 * S]

    def pot(p):
        T = terms(p)
        return 4 / math.pi * (sum(T[:5]) - T[5]) / np.prod(p[:7])

    def chart(yv, dx, dy, bb):
        zz = BASIS @ yv
        return np.concatenate([L0 * np.exp(zz[:7]), [dx, dy, (zz[7] - D0) * math.exp(zz[4] - zz[5]), bb]])

    V0 = pot(chart(np.zeros(8), 0, 0, 0))
    T = terms(chart(np.zeros(8), 0, 0, 0))
    A, Bm, C = T[0] + T[4], T[5] - T[1] - T[2], T[3]
    q = A * C / Bm ** 2

    def rise(d):                                                            # how much higher the wall is, in the direction d of eleven
        n = max(np.linalg.norm(d[:8]), abs(d[8]), abs(d[9]), abs(d[10]))
        d = d / n
        return pot(chart(d[:8] / 500, d[8] / 1000, d[9] / 1000, d[10] / 10)) / V0 - 1

    rng = np.random.default_rng(5)
    G = rng.normal(size=(11, 11))
    lam, Q = np.linalg.eig((G - G.T) / 2)
    P0 = np.linalg.qr(rng.normal(size=(11, 2)))[0]
    ph = np.linspace(0, 2 * math.pi, 48, endpoint=False)
    rim = []
    for k in range(70):
        E = np.real(Q @ np.diag(np.exp(lam * 0.030 * k)) @ np.linalg.inv(Q)) @ P0
        rim.append([rise(E[:, 0] * math.cos(g) + E[:, 1] * math.sin(g)) for g in ph])
    rim = np.array(rim)
    rand = np.array([rise(rng.normal(size=11)) for _ in range(4000)])
    axes = np.array([min(rise(s_ * np.eye(11)[k]) for s_ in (1, -1)) for k in range(11)])
    # the eight fluxes among the 240 shortest vectors of E8
    R, _ = e8_roots()
    pos = R[R @ np.array([1.0, 2.13, 4.71, 9.37, 19.1, 41.3, 83.7, 170.9]) > 0]
    sums = {tuple(np.round(p + r_, 3)) for p in pos for r_ in pos}
    S = np.array([r_ for r_ in pos if tuple(np.round(r_, 3)) not in sums])
    want = np.array([[pair(p, r_) for r_ in SIMPLE] for p in SIMPLE])
    have = S @ S.T

    def match(m):
        if len(m) == 8:
            return m
        for j in range(8):
            if j not in m and all(abs(have[j, m[i]] - want[len(m), i]) < 1e-9 for i in range(len(m))):
                r_ = match(m + [j])
                if r_:
                    return r_
    S = S[match([])]
    idx = []
    for e in FLUXES:
        wl = flux_wall(e)
        assert abs(pair(wl, DELTA)) < 1e-9 and abs(pair(wl, wl) - 2) < 1e-9
        c = np.linalg.solve(want, np.array([pair(wl, r_) for r_ in SIMPLE]))
        assert np.abs(c - np.round(c)).max() < 1e-9
        idx.append(int(np.argmin(np.abs(R - np.round(c) @ S).sum(1))))
        assert np.abs(R[idx[-1]] - np.round(c) @ S).sum() < 1e-9
    print('p4_vacuum: V0', V0, 'q', q, '| terms: square', T[0], 'flux 1, 2', T[1], T[2], 'flux 3', T[3], 'wall', T[4], 'Casimir', T[5],
          '| rise on the walls, least of', rim.size + len(rand), ':', min(rim.min(), rand.min()), 'most', rim.max(), 'along the axes', np.round(axes, 5),
          '| fluxes', idx, flush=True)
    np.savez(path, V0=V0, q=q, rim=rim, idx=np.array(idx), least=min(rim.min(), rand.min()))


@lru_cache(maxsize=1)
def D():
    d = dict(np.load(data_path(workdir(), 'p4_vacuum.npz')))
    d['g'] = 0.45 + 0.42 * np.log10(d['rim'] / d['rim'].min())                # the compressed heights of the rim
    return d


# ============================================================================================================= beat 0: the litres

@lru_cache(maxsize=1)
def galaxies():
    g = np.random.default_rng(4)
    return g.uniform(-1, 1, (90, 2)) * np.array([7.0, 3.6]), g.uniform(0.4, 1.0, 90)


def part_litres(fig, t, B):
    c1 = cue(B, 1, 'M-theory')
    a = 1 - by(t, c1 + 0.4, 0.9)
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    c_lit, c_grow, c_fly = cue(B, 0, 'Every litre'), cue(B, 0, 'as space grows'), cue(B, 0, 'So everything')
    s = 0.92                                                                 # a litre, always the same
    grow = keyed(t, [(c_grow - 0.2, 0.0), (c_fly + 0.3, 0.45), (B.e(0) - 0.3, 1.0)])
    c_first = B.s(0) + 0.9
    half = lerp(2.7, 9.5, max(0.0, grow)) if t > c_grow - 0.2 else 2.7 * by(t, c_first, 1.6)
    cy = 4.5
    if half > 0.02:
        i = np.arange(-10, 11)
        X, Y = np.meshgrid(i, np.arange(-5, 6))
        cx = 8 + s * (X + 0.5)
        yy = cy + s * Y
        d = np.maximum(np.abs(cx - 8), np.abs(yy - cy) * 1.05)
        al = np.clip((half - d) / 0.55, 0, 1)
        beat_ = 0.75 + 0.25 * np.sin(2.4 * t + 0.9 * X + 1.7 * Y)
        for x, y, q, b in zip(cx.ravel(), yy.ravel(), al.ravel(), beat_.ravel()):
            if q > 0.02:
                ax.add_patch(mp.Rectangle((x - s / 2 + 0.04, y - s / 2 + 0.04), s - 0.08, s - 0.08, fc=GREEN, ec=GREEN, lw=1.0, alpha=0.34 * q * b * a, zorder=1))
    P, m = galaxies()
    e = lerp(2.7, 9.5, max(0.0, grow)) / 7.0
    x, y = 8 + P[:, 0] * e, cy + P[:, 1] / 3.6 * 7.0 * e
    ok = (np.abs(x - 8) < half - 0.35) & (np.abs(y - cy) < half - 0.40)
    ax.scatter(x[ok], y[ok], s=16 + 60 * m[ok], color=WHITE, alpha=0.95 * a * by(t, c_first + 0.4, 1.0), lw=0, zorder=4)
    glow(ax, [8, 8], [0.9, 8.1], YELLOW, (1 - by(t, c_first + 0.2, 1.4)), lw=3.0, zorder=3)
    lab(ax, 8, 8.35, 'the same energy in every litre', a * by(t, c_lit + 0.6) * (1 - by(t, c_fly, 0.6)), GREEN, 28, bbox=dict(fc=BG, ec='none', alpha=0.85 * a * by(t, c_lit + 0.6) * (1 - by(t, c_fly, 0.6)), pad=7))


# ============================================================================================================ the curve and its ball

def xmin(q):
    return (7 + math.sqrt(max(0.0, 49 - 192 * q))) / 16


def ball(ax, x, y, a, z=9):
    glowdot(ax, x, y, WHITE, a, ms=19, zorder=z)


def ends(ax, a):
    """Which way along the line the curled directions are larger."""
    lab(ax, 0.55, YL - 0.42, 'larger', a, PURPLE, 24, ha='left')
    lab(ax, 15.5, YL - 0.42, 'smaller', a, PURPLE, 24, ha='right')


def curled(ax, cx, cy, size, a, t):
    """The curled directions, drawn as one small ring of circles: a schematic torus of the given size."""
    if a <= 0:
        return
    S = Scene3(rot3(0.5 * t, 0.62), cx, cy, size)
    U, W = np.meshgrid(np.linspace(0, 2 * math.pi, 40), np.linspace(0, 2 * math.pi, 18), indexing='ij')
    S.surface((1 + 0.42 * np.cos(W)) * np.cos(U), 0.42 * np.sin(W), (1 + 0.42 * np.cos(W)) * np.sin(U), PURPLE, ambient=0.36)
    S.draw(ax, a=a, zorder=5)


def universe(ax, cx, cy, R, a, kind, tau):
    """A patch of a universe in a round window: galaxies that fall back (kind -1) or are carried off faster and faster (+1)."""
    if a <= 0:
        return
    P, m = galaxies()
    s = math.sin(math.pi * min(1.0, 0.12 + 0.88 * tau)) if kind < 0 else 0.10 * math.exp(3.4 * tau)
    ax.add_patch(mp.Circle((cx, cy), R, fc='#10172a', ec=GREY, lw=1.8, alpha=a, zorder=6))
    q, g = np.sqrt((P[:, 0] + 7) / 14), (P[:, 1] / 3.6 + 1) * math.pi              # spread evenly over a disc
    x, y = R * s * q * np.cos(g), R * s * q * np.sin(g)
    ok = np.hypot(x, y) < R * 0.96
    ax.scatter(cx + x[ok], cy + y[ok], s=10 + 32 * m[ok], color=WHITE, alpha=0.95 * a, lw=0, zorder=7)


def part_first(fig, t, B):
    """Beats 1 and 2: the ball, and the first three terms."""
    c1, c_size, c_rest, c_height = (cue(B, 1, f) for f in ('M-theory', 'Their size', 'where it rests', 'its height'))
    a = by(t, c1 + 0.4, 0.8)
    out = by(t, cue(B, 3, 'The rest') + 0.2, 1.4)
    if a <= 0 or out >= 1:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    c_tw, c_fl, c_me, c_but, c_sq, c_gap, c_zero = (cue(B, 2, f) for f in ('a twist', 'a flux', 'sheets of', "The sheets'", 'a square', 'And the gap', 'exactly zero'))
    # the curve: x^3 (1 - k x)^2, its touching point at 1/k; k drifts to show that it always touches
    kk = 1.0 + 0.16 * math.sin(2.2 * (t - c_gap)) * by(t, c_gap, 0.5) * (1 - by(t, c_zero + 0.6, 0.8))
    f1 = lambda x: x ** 3 * (1 - kk * x) ** 2
    XX = lambda x: 8 + 8.4 * (np.asarray(x) - 1.0)
    sc = 42.0
    lift = keyed(t, [(c_me - 0.4, 0.8), (c_but + 1.2, 0.0)])                  # before we know better the curve floats at some height
    show = by(t, c_size - 0.1, 1.3)
    x = np.linspace(0.08, 1.75, 500)
    y = YL + sc * f1(x) + lift
    m = y < 8.6
    b = a * (1 - out)
    ax.plot([0.6, 0.6 + 14.8 * show], [YL, YL], color=GREY, lw=2.0, alpha=0.8 * b, zorder=2)
    g = partial(XX(x[m]), y[m], show)
    tw = by(t, c_tw - 0.4, 0.8)
    glow(ax, *g, WHITE, b, lw=3.4, zorder=4)
    lab(ax, 15.4, YL + 0.34, 'zero', b * show, GREY, 24, ha='right')
    # the ball swings and settles
    s = t - c_size - 0.8
    xb = 1.0 / kk + 0.34 * math.exp(-0.42 * max(0, s)) * math.cos(2.7 * max(0, s)) * (1 - by(t, c_tw, 0.6))
    probe = by(t, c_sq - 2.2, 0.8) * (1 - by(t, c_gap - 0.3, 0.5))
    if t > c_tw:
        xb = 1.0 / kk + (-0.24 + 0.20 * math.cos(1.6 * (t - c_sq) + math.pi)) * probe
    ba = by(t, c_size + 0.3)
    yb = YL + sc * f1(xb) + lift
    ball(ax, float(XX(xb)), yb + 0.16, b * ba)
    # the curled directions, as large as the ball says
    mv = by(t, c_size - 0.3, 1.2)
    curled(ax, lerp(8.0, 2.6, mv), lerp(4.9, 7.45, mv), lerp(0.25 + 1.45 * by(t, c1 + 0.5, 1.6), 0.60, mv) * (1.0 / xb) ** 1.2, b * (1 - tw), t)
    lab(ax, lerp(8.0, 2.6, mv), lerp(1.9, 6.3, mv), 'seven curled directions', b * (1 - tw), PURPLE, 24)
    lab(ax, lerp(8.0, 2.6, mv), lerp(1.4, 5.88, mv), 'schematic', b * (1 - tw), GREY, 20)
    r = by(t, c_rest) * (1 - tw) * b
    if r > 0:
        ax.plot([float(XX(xb))] * 2, [YL - 0.15, YL + 0.15], color=PURPLE, lw=4, alpha=r)
        lab(ax, 8, YL - 0.62, 'how big they are', r, PURPLE, 26)
        ends(ax, r)
        h = by(t, c_height) * (1 - tw) * b
        arrow(ax, 9.1, YL + 0.02, 9.1, YL + lift + 0.12, h, GREEN, lw=3.4, head=18)
        lab(ax, 9.35, YL + 0.45, 'the energy of empty space', h, GREEN, 26, ha='left')
    # twist and flux as heights, the square on their gap
    if tw > 0:
        y0, H = 4.75, 2.75
        t_a, f_a = by(t, c_tw - 0.1, 0.9), by(t, c_fl - 0.1, 0.9)
        xx = np.linspace(0.46, 1.27, 60)
        u = (1 - out) * a
        gx, gy = partial(XX(xx), np.full_like(xx, y0 + H), t_a)
        glow(ax, gx, gy, TWIST, u, lw=3.4, zorder=4)
        lab(ax, XX(0.46) - 0.2, y0 + H, 'twist', u * t_a, TWIST, 28, ha='right')
        gx, gy = partial(XX(xx), y0 + H * kk * xx, f_a)
        glow(ax, gx, gy, FLUX, u, lw=3.4, zorder=4)
        lab(ax, XX(0.46) - 0.2, y0 + H * 0.46, 'flux', u * f_a, FLUX, 28, ha='right')
        lab(ax, 13.6, 5.7, 'sheets:\ntwist times flux,\ntaken away', u * by(t, c_me) * (1 - by(t, c_zero + 1.0, 0.6)), MEMB, 24)
        q_ = by(t, c_sq - 0.5, 0.6)
        if q_ > 0:
            gap = H * (1 - kk * xb)
            X0 = float(XX(xb))
            ax.add_patch(mp.Rectangle((X0 - abs(gap) / 2, y0 + H - max(gap, 0)), abs(gap), abs(gap), fc='#aab4c8', ec=WHITE, lw=2.4, alpha=0.62 * u * q_, zorder=5))
            ax.plot([X0, X0], [yb + 0.4, y0 + H - max(gap, 0)], color=GREY, lw=1.4, ls=(0, (3, 4)), alpha=0.8 * u * q_, zorder=2)
        lab(ax, 8, YL - 0.62, 'only touches: energy zero', u * by(t, c_zero - 0.4), WHITE, 28)


# =========================================================================================================== beats 3 - 6: the well

def dial_q(t, B):
    """q = AC/B^2 along the chapter: less than a quarter is more trembling."""
    c_more, c_twice = cue(B, 4, 'More trembling'), cue(B, 4, 'cuts the line')
    c_less, c_meet, c_leave, c_clear = (cue(B, 5, f) for f in ('Less, and', 'the crossings meet', 'Then they leave', 'the well clear'))
    c_high = cue(B, 6, 'A little higher')
    c_open = cue(B, 6, 'the well opens')
    return keyed(t, [(c_more - 0.1, Q0), (c_twice + 0.7, 0.2471), (c_less - 0.1, 0.2471), (c_meet + 0.7, Q0), (c_leave - 0.1, Q0), (c_clear + 0.5, 0.2522), (c_high - 0.1, 0.2522),
                     (c_open + 0.1, Q1 + 0.0002), (B.e(6) - 0.1, Q1 + 0.0002), (cue(B, 7, 'sit there') + 0.2, QP)])


def part_well(fig, t, B):
    c3 = cue(B, 3, 'The rest')
    a = by(t, c3 + 0.6, 1.2)
    out = by(t, cue(B, 7, 'with eleven knobs') + 0.0, 0.9)
    if a <= 0 or out >= 1:
        return
    c_in, c_kn = cue(B, 7, 'Does anything') + 0.3, cue(B, 7, 'with eleven knobs')
    zoom = float(np.clip((t - c_in) / (c_kn + 0.6 - c_in), 0, 1))
    ax = cam(fig, lerp(8, 7.9, zoom), lerp(4.5, 3.75, zoom), lerp(9, 5.7, ease(zoom)), zorder=2)
    b = a * (1 - out)
    q = dial_q(t, B)
    c_field, c_one, c_trem, c_free = (cue(B, 3, f) for f in ('a field on', 'one more flux', 'the trembling', 'but now'))
    c_twice, c_below, c_fall = (cue(B, 4, f) for f in ('cuts the line', 'The ball rests', 'a universe like'))
    c_meet, c_half, c_leave, c_rest, c_str = (cue(B, 5, f) for f in ('the crossings meet', 'at one half', 'Then they leave', 'The ball rests', 'universe that can'))
    c_nar, c_open, c_unw = (cue(B, 6, f) for f in ('the window', 'the well opens', 'and the curled'))
    # the line of zero and the curve
    ax.plot([0.3, 15.7], [YL, YL], color=GREY, lw=2.0, alpha=0.8 * b, zorder=2)
    lab(ax, 15.6, YL + 0.34, 'zero', b * (1 - by(zoom, 0.17, 0.12)), GREY, 24, ha='right')
    x = np.linspace(0.19, 0.80, 900)
    y = YL + KV * V_(q, x)
    m = (y < 8.7) & (y > 0.7)
    glow(ax, X_(x[m]), y[m], WHITE, b, lw=3.4, zorder=4)
    neg = y < YL
    if neg.any():
        ax.fill_between(X_(x[neg]), y[neg], YL, color=RED, alpha=0.30 * b, lw=0, zorder=2)
    ends(ax, 0.75 * b * (1 - by(zoom, 0.17, 0.12)))
    # what the three terms are, where each one rules
    f = b * (1 - by(t, c_twice - 0.6, 0.6))
    lab(ax, 2.5, 5.6, 'a field on a wall', f * by(t, c_field), GOLD, 26)
    lab(ax, 12.7, 6.6, 'one more flux', f * by(t, c_one), BLUE, 26)
    lab(ax, 8.0, YL - 1.15, 'the trembling of empty space', f * by(t, c_trem), TREM, 26)
    lab(ax, 8.0, YL - 1.68, 'less two more fluxes', f * by(t, cue(B, 3, 'less two') - 0.1), BLUE, 24)
    k = by(t, c_trem - 0.1) * f
    for x0 in (7.0, 8.0, 9.0):
        arrow(ax, x0, YL - 0.20 + 0.07 * math.sin(6 * t + x0), x0, YL - 0.80 + 0.07 * math.sin(6 * t + x0), k, TREM, lw=3, head=18)
    # the knob: how much trembling
    ka = b * by(t, c_free - 0.2) * (1 - by(t, cue(B, 7, 'Does anything') + 0.3, 0.6))
    if ka > 0:
        x0, x1, yk = 11.6, 15.2, 1.55
        ax.plot([x0, x1], [yk, yk], color=DIM, lw=5, alpha=ka, solid_capstyle='round')
        pos = lerp(x1, x0, (q - 0.2467) / (0.2556 - 0.2467)) + 0.10 * math.sin(5 * t) * by(t, c_free, 0.4) * (1 - by(t, B.s(4) - 0.1, 0.3))
        glowdot(ax, pos, yk, TREM, ka, ms=17, zorder=8)
        lab(ax, x1, yk + 0.45, 'more trembling', ka, TREM, 22, ha='right')
    # the crossings: on the line, or off it along the mirror
    ca = b * by(t, c_twice - 0.4)
    e2 = 0.25 - q
    ma = b * by(t, c_half - 0.2, 0.8)
    glow(ax, [8, 8], [0.9, 8.1], YELLOW, 0.75 * ma, lw=2.4, zorder=1.5)
    lab(ax, 7.8, 7.85, 'one half', ma * (1 - by(t, cue(B, 7, 'Bruno') - 0.3)), YELLOW, 26, ha='right')
    if ca > 0:
        if e2 >= 0:
            r = math.sqrt(e2)
            pts = [(X_(0.5 + r), YL, GOLD), (X_(0.5 - r), YL, BLUE)]
        else:
            r = math.sqrt(-e2)
            pts = [(8.0, YL + KX * r, GOLD), (8.0, YL - KX * r, BLUE)]
            for _, yy, col in pts:
                ax.plot([8, 8], [YL, yy], color=col, lw=4.6, alpha=0.8 * ca, zorder=5)
        for px, py, col in pts:
            glowdot(ax, float(px), float(py), col, ca, ms=15, zorder=8)
    # the window on the mirror
    wa = b * by(t, c_nar - 0.1)
    if wa > 0:
        top = KX * math.sqrt(1 / 192)
        for s_ in (1, -1):
            ax.plot([7.62, 8.38], [YL + s_ * top] * 2, color=RED, lw=4.4, alpha=wa, zorder=7, solid_capstyle='round')
        lab(ax, 7.45, YL - top, 'the end of the window', wa, RED, 24, ha='right')
    # the ball
    if q < Q1:
        xb = xmin(q)
        swing = 0.055 * math.exp(-0.7 * max(0, t - c3 - 1.6)) * math.cos(3.2 * (t - c3 - 1.6)) + 0.006 * math.sin(2.6 * t) * (1 if q < 0.2545 else 0)
        xb = xb + swing
    else:
        tt = min(1.0, max(0.0, (t - c_open - 0.25) / 1.9))
        xb = 0.4375 - 0.235 * tt ** 2.2
        if t > B.e(6) - 0.15:
            xb = lerp(0.2025, xmin(QP), by(t, B.e(6) - 0.05, 0.7))
    if t > B.e(6) - 0.15 and q < Q1:
        xb = lerp(0.2025, xmin(q) + 0.016 * math.sin(2.8 * t), by(t, B.e(6) - 0.05, 0.7))
    ball(ax, float(X_(xb)), YL + KV * V_(q, xb) + 0.17, b * by(t, c3 + 0.9))
    h = KV * V_(q, xb)
    ea = b * by(t, c_rest + 0.1) * (1 - by(t, c_nar - 0.3)) + b * by(t, c_below + 0.1) * (1 - by(t, B.e(4) - 0.2, 0.5))
    if ea > 0 and abs(h) > 0.12:
        xa, col = 10.35, GREEN if h > 0 else RED
        ax.plot([float(X_(xb)), xa], [YL + h] * 2, color=col, lw=1.8, ls=(0, (4, 4)), alpha=0.8 * ea, zorder=3)
        arrow(ax, xa, YL, xa, YL + h, ea, col, lw=3.8, head=18, zorder=9)
        lab(ax, xa + 0.25, YL + (0.45 if h > 0 else -0.45), 'above zero' if h > 0 else 'below zero', ea, col, 26, ha='left')
    # what such a universe does
    ua = b * by(t, c_fall - 0.2) * (1 - by(t, B.e(4) - 0.1, 0.5))
    universe(ax, 13.6, 6.35, 1.55, ua, -1, min(1.0, max(0.0, (t - c_fall) / 3.2)))
    lab(ax, 13.6, 4.45, 'falls back', ua, RED, 26)
    ub = b * by(t, c_str - 0.3) * (1 - by(t, c_nar - 0.2, 0.5))
    universe(ax, 13.6, 6.35, 1.55, ub, 1, max(0.0, (t - c_str) / 4.6) % 1.3)
    lab(ax, 13.6, 4.45, 'stretches', ub, GREEN, 26)
    lab(ax, 13.6, 4.02, 'schematic', max(ua, ub), GREY, 20)
    # the curled directions unwind
    cu = b * by(t, c_open + 0.2) * (1 - by(t, B.e(6) - 0.2, 0.4))
    if cu > 0:
        g = by(t, c_unw - 0.2, 2.2)
        curled(ax, 13.2, 6.1, 0.45 + 1.15 * g, cu, t)
        lab(ax, 13.2, 3.95, 'schematic', cu, GREY, 20)
    lab(ax, 8.35, YL - 0.68, 'theirs', b * by(t, cue(B, 7, 'This December') - 0.1), WHITE, 26, ha='left')
    lab(cam(fig, 8, 4.5, 9, zorder=5), 4.3, 8.4, 'De Luca, Silverstein, Torroba   2026', b * by(t, cue(B, 7, 'Bruno') - 0.1), GREY, 24)


# ================================================================================================= beats 7 - 8: the box in eleven directions

def part_box(fig, t, B):
    c_el, c_cert, c_fence, c_wall, c_high, c_low = (cue(B, 7, f) for f in ('with eleven knobs', 'has certified', 'Fence in', 'on every wall', 'is higher', 'So a lowest'))
    a = by(t, c_el + 0.2, 0.9)
    out = by(t, cue(B, 9, 'Near a Big') - 0.1, 0.8)
    if a <= 0 or out >= 1:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    b = a * (1 - out)
    d = D()
    # eleven spokes: the knobs
    sp = b * (1 - by(t, c_fence - 0.3, 0.6))
    if sp > 0:
        for k in range(11):
            f = by(t, c_el + 0.2 + 0.09 * k, 0.5)
            th = math.pi / 2 + 2 * math.pi * k / 11 + 0.12 * (t - c_el)
            L = 2.9 * f
            ax.plot([8 - 0.0, 8 + L * math.cos(th)], [4.45, 4.45 + L * math.sin(th)], color=GREY, lw=2.4, alpha=0.8 * sp * f, zorder=2)
            r = 1.75 + 0.75 * math.sin(1.7 * t + 2.1 * k)
            glowdot(ax, 8 + r * f * math.cos(th), 4.45 + r * f * math.sin(th), PURPLE, sp * f, ms=12, zorder=5)
        ball(ax, 8, 4.45, sp)
        lab(ax, 8, 8.05, 'eleven knobs', sp * by(t, c_el + 0.6), PURPLE, 28)
    # the bowl: the energy over a plane through the centre, the plane turning through the eleven directions
    bo = b * by(t, c_fence + 0.2, 1.0)
    if bo <= 0:
        return
    back_ = by(t, cue(B, 8, "It's above") + 0.2, 1.0)
    k = (t - c_fence) * 7.0
    n = len(d['g'])
    k = k % (2 * (n - 1))
    k = k if k <= n - 1 else 2 * (n - 1) - k
    j = min(n - 2, int(k))
    g = lerp(d['g'][j], d['g'][j + 1], k - j)
    g = np.append(g, g[0])
    ph = np.linspace(0, 2 * math.pi, 49)
    r = np.linspace(0, 1, 13)[:, None]
    H = r ** 2 * g[None]
    cy, sc = lerp(2.55, 2.35, back_), lerp(3.0, 1.95, back_)
    S = Scene3(rot3(0.16 * (t - c_fence), 0.50), 8, cy, sc)
    c = np.clip((0.5 * (H[:-1, :-1] + H[1:, 1:])) / 1.5, 0, 1)[..., None]
    S.surface(r * np.cos(ph)[None], H * 1.15, r * np.sin(ph)[None], BLUE, colors=(1 - c) * rgb('#2a4f8f') + c * rgb('#e8b04a'), ambient=0.42, spec=0.2)
    S.draw(ax, a=bo * 0.94, zorder=3)
    w = by(t, c_wall - 0.1, 0.7)
    rim = S.project(np.column_stack([np.cos(ph), g * 1.15, np.sin(ph)]))
    foot = S.project(np.column_stack([np.cos(ph), 0 * ph, np.sin(ph)]))
    glow(ax, rim[:, 0], rim[:, 1], GOLD, bo * lerp(0.35, 1.0, w), lw=3.4, zorder=6)
    ax.plot(foot[:, 0], foot[:, 1], color=WHITE, lw=1.8, ls=(0, (4, 4)), alpha=0.75 * bo * w, zorder=2)
    for q in range(0, 48, 3):                                                  # from the centre's height up to the wall
        ax.plot([foot[q, 0], rim[q, 0]], [foot[q, 1], rim[q, 1]], color=GOLD, lw=2.0, alpha=0.7 * bo * w * by(t, c_high - 0.2), zorder=5 if rim[q, 2] > 0 else 2.5)
    p = S.project(np.array([[0.0, 0.03, 0.0]]))[0]
    ball(ax, p[0], p[1] + 0.1, bo, z=8)
    q = bo * (1 - back_)
    lab(ax, 8, 8.1, 'the walls: higher, whichever way you turn', q * by(t, c_high - 0.2), GOLD, 28)
    lab(ax, 13.4, 2.1, "the centre's height", q * w, WHITE, 24)
    lab(ax, 13.4, 1.5, 'rim heights compressed', q * w, GREY, 20)
    # how high it is
    if back_ > 0:
        c_zeros, c_far, c_caut, c_ref, c_ass = (cue(B, 8, f) for f in ('thirty-four', 'and still', 'One caution', "that's their", 'rests on'))
        s = '0.' + '0' * 34 + '7'
        m = int(2 + 35 * min(1.0, max(0.0, (t - c_zeros + 0.3) / 2.0)))
        x0 = 2.05
        for i, ch in enumerate(s[:m]):
            lab(ax, x0 + 0.325 * i + (0.0 if i < 1 else 0.02), 7.55, ch, b * back_, GREEN if ch == '7' else WHITE, 34 if ch != '7' else 40)
        lab(ax, 8, 6.6, "in Planck's units; what we measure is far smaller still", b * by(t, c_far - 0.2) * (1 - by(t, c_caut, 0.4)), GREY, 24)
        lab(ax, 8, 6.55, 'proved: for their reference function', b * by(t, c_ref - 0.2), GREEN, 28)
        lab(ax, 8, 5.85, 'M-theory itself: assumed', b * by(t, c_ass - 0.1), RED, 28)


# ======================================================================================================= beats 9 - 11: walls, E8, cube

CY_ = 4.5


def cube_pts(open_, yaw, swap):
    """The eight fluxes, (1 +- i +- j +- k)/2, on the page. open_ = 0: edge on, all on the mirror (real part one half); 1: the mirror's own space, seen as a cube."""
    E = np.array([[1 if q else -1 for q in e] for e in FLUXES], float) * (1 - 2 * swap)
    Q = E @ rot3(yaw, 0.46).T
    return 8 + 2.05 * Q[:, 0] * open_, CY_ + 2.05 * Q[:, 1], Q[:, 2]


def part_e8(fig, t, B):
    c_near, c_walls, c_lat, c_e8, c_plane = (cue(B, 9, f) for f in ('Near a Big', 'become a wall', 'They all lie', 'E eight', 'and the added'))
    c_fold, c_eight, c_among, c_quat, c_half, c_turn, c_kinds, c_flip = (cue(B, 10, f) for f in (
        'The curled', 'eight fluxes', 'All eight', 'Write each', 'every real part', 'Turn', 'Two kinds', 'our flip'))
    c_so, c_theirs = cue(B, 11, 'So the mirror'), cue(B, 10, 'Theirs')
    a = by(t, c_near, 0.7)
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    d = D()
    end = B.e(11) + 1.0
    # twist and fluxes as walls round a ball
    ta = a * (1 - by(t, c_lat - 0.1, 0.8))
    if ta > 0:
        n = 5
        cols = (TWIST, FLUX, FLUX, FLUX, FLUX)
        R = 2.75
        P = [complex(8, 4.55) + R * np.exp(1j * (math.pi / 2 + 2 * math.pi * k / n)) for k in range(n)]
        for k in range(n):
            f = by(t, c_near + 0.3 + 0.18 * k, 0.6)
            p, q = P[k], P[(k + 1) % n]
            mid, off = (p + q) / 2, (p + q) / 2 - complex(8, 4.55)
            sh = off / abs(off) * 2.2 * (1 - f)
            p, q = p + 0.09 * (q - p), q - 0.09 * (q - p)
            glow(ax, [p.real + sh.real, q.real + sh.real], [p.imag + sh.imag, q.imag + sh.imag], cols[k], ta * f, lw=5.0, zorder=4)
            o = mid + off / abs(off) * 0.55 + sh
            lab(ax, o.real, o.imag, 'twist' if k == 0 else 'flux', ta * f, cols[k], 24)
        zb = bounce(P, t - c_near)
        w = np.array([bounce(P, t - c_near - 0.04 * i) for i in range(18)])
        ax.plot(w.real, w.imag, color=WHITE, lw=2.4, alpha=0.5 * ta, zorder=5)
        ball(ax, zb.real, zb.imag, ta)
        lab(ax, 13.6, 1.3, 'schematic', ta, GREY, 20)
    # the rose, and the plane
    gone = by(t, c_quat - 0.2, 0.9)
    ra = a * by(t, c_lat + 0.3, 1.0) * (1 - gone)
    cx = lerp(5.6, 8.0, by(t, c_fold - 0.1, 0.9))
    turn = 0.10 * (t - c_e8)
    if ra > 0:
        dim = lerp(1.0, 0.42, by(t, c_eight - 0.1))
        rose(ax, turn=turn, a=ra * dim, cx=cx, cy=4.45, R=3.2, links=0.13)
        lab(ax, 1.75, 7.7, 'E eight', ra * by(t, c_e8 - 0.2) * (1 - by(t, c_fold - 0.1)), GOLD, 30)
    pa = a * by(t, c_plane - 0.3, 0.8) * (1 - by(t, c_fold - 0.1, 0.7))
    if pa > 0:
        px, py, s = 12.6, 4.45, 1.75
        lab(ax, 9.95, 4.45, '+', pa, WHITE, 48)
        for sg in (1, -1):
            glow(ax, [px - s, px + s], [py - sg * s, py + sg * s], GREEN, pa, lw=3.0, r=2, zorder=4)
        v = np.linspace(-1.2, 1.2, 60)
        for h in (0.45, 0.8):
            for sg in (1, -1):
                ax.plot(px + h * s * np.sinh(v) * 0.55, py + sg * h * s * np.cosh(v) * 0.55, color=BLUE, lw=1.8, alpha=0.8 * pa)
                ax.plot(px + sg * h * s * np.cosh(v) * 0.55, py + h * s * np.sinh(v) * 0.55, color=BLUE, lw=1.8, alpha=0.8 * pa)
        lab(ax, px, 7.2, 'the plane of the step', pa, GREEN, 26)
    # the eight fluxes: on the rose, on the mirror, a cube, on the mirror
    fa = a * by(t, c_eight - 0.2, 0.5)
    if fa > 0:
        _, P = e8_roots()
        c, s = math.cos(turn), math.sin(turn)
        rx = cx + 3.2 * (P[d['idx'], 0] * c - P[d['idx'], 1] * s)
        ry = 4.45 + 3.2 * (P[d['idx'], 0] * s + P[d['idx'], 1] * c)
        go = by(t, c_quat - 0.1, 1.3)
        shut = by(t, c_so + 0.1, 1.5)
        op = by(t, c_turn - 0.1, 1.6) * (1 - shut)
        yaw = 0.42 + 0.28 * max(0.0, t - c_turn)
        sw = by(t, c_flip - 0.2, 0.9) + by(t, c_flip + 0.9, 0.9)
        sw = sw if sw <= 1 else 2 - sw
        qx, qy, qz = cube_pts(op, yaw, sw)
        x, y = lerp(rx, qx, go), lerp(ry, qy, go)
        kind = np.array([1 if np.prod([1 if q else -1 for q in e]) > 0 else -1 for e in FLUXES])
        kc = by(t, c_kinds - 0.2)
        fade_ = 1 - by(t, c_so + 1.1, 0.9)
        glow(ax, [8, 8], [lerp(CY_, 0.9, go), lerp(CY_, 8.1, go)], YELLOW, a * by(t, c_quat + 0.3, 0.8) * lerp(1.0, 0.35, op), lw=3.0, zorder=2)
        if op > 0.02:
            for i, j in itertools.combinations(range(8), 2):
                n = sum(p != q for p, q in zip(FLUXES[i], FLUXES[j]))
                if n == 1:
                    ax.plot([x[i], x[j]], [y[i], y[j]], color=WHITE, lw=2.4, alpha=0.55 * op * fa, zorder=4)
                if n == 2 and kc > 0:
                    ax.plot([x[i], x[j]], [y[i], y[j]], color=GOLD if kind[i] > 0 else PURPLE, lw=2.0, alpha=0.75 * op * kc * fa, zorder=3.5)
        if go > 0.6:                                                            # the ruler of the real part
            f = fa * by(t, c_half - 0.5) * (1 - by(t, c_turn - 0.2, 0.5))
            ax.plot([3.6, 12.4], [0.98, 0.98], color=GREY, lw=2, alpha=f)
            for v, name in ((3.6, '0'), (8.0, 'one half'), (12.4, '1')):
                ax.plot([v, v], [0.86, 1.1], color=GREY, lw=2.4, alpha=f)
                lab(ax, v + (0.0 if name != 'one half' else 1.0), 1.36, name, f, YELLOW if name == 'one half' else GREY, 26)
            lab(ax, 12.4, 1.95, 'real part', f, GREY, 24)
        for i in np.argsort(qz):
            col = mix(BLUE, GOLD if kind[i] > 0 else PURPLE, kc)
            own = by(t, c_theirs - 0.2, 0.5) * (1 - by(t, c_so, 0.6))
            glowdot(ax, x[i], y[i], col, fa * fade_ * (1 - 0.72 * own * (kind[i] < 0)), ms=15 + 3 * qz[i] * op, zorder=7)
            if kind[i] > 0 and own > 0:
                ax.plot([x[i]], [y[i]], 'o', ms=34, mfc='none', mec=WHITE, mew=2.8, alpha=fa * own, zorder=8)
        lab(ax, 8, 8.35, 'eight fluxes', fa * (1 - go) * by(t, c_eight + 0.1), BLUE, 28)
        lab(ax, 13.0, 4.5, 'the four in\ntheirs', fa * by(t, c_theirs) * (1 - by(t, c_so - 0.1, 0.4)), GOLD, 28)
        ff = fa * by(t, c_flip - 0.3) * (1 - by(t, c_theirs - 0.3, 0.4))
        if ff > 0:
            ax.add_patch(mp.FancyArrowPatch((11.9, 3.4), (11.9, 5.6), arrowstyle='<|-|>', mutation_scale=26, lw=3.2, color=WHITE, alpha=min(1, ff),
                                            connectionstyle='arc3,rad=0.55', zorder=8))
            lab(ax, 13.25, 4.5, 'flip', ff, WHITE, 30)
    fin = a * by(t, c_so + 1.5) * (1 - by(t, end - 1.5, 0.7))
    if fin > 0:                                                                # the curve once more, for the last sentence: the well above zero, on the mirror
        x = np.linspace(0.19, 0.80, 700)
        up = by(t, cue(B, 11, 'turns positive') - 0.5, 1.2)
        q = lerp(Q0, 0.2522 + 0.0008 * math.sin(1.5 * (t - cue(B, 11, 'turns positive'))), up)
        y = YL + KV * V_(q, x)
        m = y < 8.7
        glow(ax, X_(x[m]), y[m], WHITE, fin, lw=3.0, zorder=3)
        ax.plot([0.3, 15.7], [YL, YL], color=GREY, lw=2.0, alpha=0.8 * fin, zorder=2)
        xb = xmin(q) + 0.010 * math.sin(2.6 * t)
        e = KX * math.sqrt(max(0.0, q - 0.25))
        for sg, col in ((1, GOLD), (-1, BLUE)):
            ax.plot([8, 8], [YL, YL + sg * e], color=col, lw=4.6, alpha=0.8 * fin, zorder=5)
            glowdot(ax, 8, YL + sg * e, col, fin, ms=15, zorder=8)
        ball(ax, float(X_(xb)), YL + KV * V_(q, xb) + 0.17, fin)


def bounce(P, s):
    """A ball in a polygon with straight walls, at the time s."""
    z, v = complex(8.3, 4.3), 3.1 * complex(math.cos(0.7), math.sin(0.7))
    s = max(0.0, s)
    n = len(P)
    for _ in range(60):
        best = None
        for k in range(n):
            p, e = P[k], P[(k + 1) % n] - P[k]
            nrm = 1j * e / abs(e)                                              # inward normal for corners listed anticlockwise
            vn = (v * nrm.conjugate()).real
            if vn < -1e-9:
                dist = ((z - p) * nrm.conjugate()).real - 0.2
                h = max(0.0, dist / -vn)
                if best is None or h < best[0]:
                    best = (h, nrm)
        if best is None or best[0] >= s:
            return z + v * s
        z, s = z + v * best[0], s - best[0]
        v = v - 2 * (v * best[1].conjugate()).real * best[1]
    return z


def draw(fig, t, B):
    base = world(fig)
    base.set_zorder(0)
    end = B.e(11) + 1.0
    if t < 0.55 or t > end - 0.62:
        mirror(base)
        return
    top = cam(fig, 8, 4.5, 9, zorder=6)
    heading(top, TITLE, by(t, 0.9, 0.8) * (1 - by(t, cue(B, 0, 'Every litre') - 0.3, 0.6)))
    part_litres(fig, t, B)
    part_first(fig, t, B)
    part_well(fig, t, B)
    part_box(fig, t, B)
    part_e8(fig, t, B)
