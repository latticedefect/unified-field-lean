"""The same universe on the billiard table: a universe whose curve misses the line is one point of the table's plane, its three contents stand in order there
like steps, and the walls are where two steps are level. Then the pair of turning points, scaled to add up to one, stands on the line at one half; a
quantum universe near its Bang is a blend of notes on that line; and the walls hold it because what changes sign in a mirror is zero on the mirror.

The viewer should come away knowing why the triangle has these three walls (it is the space of ordered triples), why "never turns back" is "on the
line at one half" (mirror images that add up to one have a half each), and why a wall lets nothing through.

Claims (T = theorem of the tree, C = classical, N = computed here, S = schematic; FB = Vendor/Whole/Dec18/TurokCmHartnollMp/FriedmannBilliard.lean,
HT = HartnollTurok.lean beside it, GL = Vendor/Whole/Dec24/GravityLaw):
- a universe of radiation r, curvature 3k and dark energy l only, whose curve misses the line ((3k)^2 < 4 l r), is a point of the upper half-plane, the root of
  l A^2 - 3k A + r in A = size squared -> T FB:42 pt, :69 turning_pt. The three bars are the three terms of Friedmann's equation at size one.
  Such a universe never turns back; the converse fails: a strongly open one (k < 0, two crossings at negative A) never turns back either, and has no such point
- its distance from the centre is the root of radiation over dark energy; its place to the side is curvature over twice dark energy
  -> T FB:62 pt_normSq, :44 pt_re. Drawn: the point is the crossing of that circle and that upright line
- on the table 0 <= 3k <= l <= r: the three stand in order -> T FB:138 billiard_pt; the walls: no curvature, 3k = l, l = r -> T FB:110 walls_pt
- radiation and dark energy trade places by the reflection in the circle; this is Turok's a -> 1/a -> T FB:151 pt_duality, SheetSwap.lean:88 duality.
  Only this wall is Turok's swap: the straight wall changes the sign of the curvature (:178 pt_flip), the third is 3k -> 2l - 3k, r -> r + l - 3k (:188)
- at the Bang the table orders the three exponents of the directions, b1 : b2 : b3 = 3k : 2l - 3k : 2r - 3k at the same point -> T FB:87 beta_pt. The moving
  bars are Einstein's vacuum solution of p3_billiard (its cached data), its three logarithms of the widths sorted, over their sum -> N
- what matches is the quadratic and its point; no theorem says a universe's contents and the shape near its Bang are one process -> FB docstring; said aloud
- the unit of size moves the point along its ray from the centre (r, k, l -> c r, k, l/c) -> C; scaled so that the pair adds up to one it is s = pt/(2 Re pt), with
  Re s = 1/2 -> T FB:247 wave_pt. "Closed": k > 0; at k = 0 there is no such scaling
- never turning is s = 1/2 + i e, e not 0; turning is s real and off the line; Einstein's static universe is both at one half
  -> T HT:159 turok_eq6_wdw, :187 einstein_static_bottom. The history beside it solves a'^2 = (r - 3k a^2 + l a^4)/3 from the Bang -> N
- a wave on the table has two weights that add to one, and the same relation s(1 - s) = l r/(3k)^2 -> T HT:159; for every note they are on the line
  -> T Dec21/BilliardBound/WaveDoor.lean:108 wave_on_half_line
- the notes are a complete basis, every state is evolved by a unitary group, each note only by a phase, and |state|^2 keeps its total
  -> T GL/Root/Complete.lean:47 evolution_complete, GL/Root/Path.lean:70 RootI; with the walls derived from the potential, Dec26/GeneratorSquare/Walls.lean:101
  RootI_quantised, and the generator's square plus a quarter the table's Laplacian, Square.lean:84 generator_sq
  Drawn: a state made of the first seven odd notes (Hejhal's method, `maass.py`), its height |state|^2, its clock log s run slowly -> N
- "a gap", "massive": every note's energy, and the whole spectrum of the generator, is at least sqrt(4 pi^2 - 1/4) = 6.263 -> T GL/Evolution.lean:216 energy_spectrum; massive in that
  sense only (the lowest energy stands off zero). The lowest note, 9.5337, is computed -> N, C (the first odd Maass form)
- "the chances add up to one at every moment": |state|^2 is a probability measure on the table at every time -> T GL/Evolution.lean:334 born_probability
- one wave is followed: the lowest odd note, always in the colours of p3_billiard.WAVE (blue below zero, gold above), its hand and its dot GOLD; the chances of a blend are cream.
  The four dials at the end are its pairs of roots at 2, 3, 5 and 7, cos = c_p/2 -> N. "Hear the primes": p3_billiard, HeckeWave.lean:154 exists_hecke_wave
- scope: one point of space (homogeneous, the closed vacuum universe, Bianchi IX); taken, not derived: the wave operator as the quantum constraint, and the sector
  that is odd when two directions trade names -> GL/QuantumWalls.lean, docstring. Many points: finite chains are proved (GL/ManyPoints), the whole of space is open
  (Root II) -> LIVE_PROOF.md section 3. The sheet of points is S, and says so
- one wall is a potential that grows without bound toward the Bang, and beyond it the wave tends to zero -> T GL/QuantumWalls.lean:113 quantum_walls. The Dirichlet problem is the limit at the Bang: the words say "near their
  Bang". Drawn: s^2 wallPot
  (GL/BianchiNine/Vacuum.lean:32) along the cut, s growing to 60 -> N; the wave beside it is the limit's, drawn between the walls only, and comes in when the cliff stands above its energy, 91
- the other walls: a function that changes sign under a reflection is zero on its mirror -> T OddDirichlet.lean:34 odd_fixed, HT:263 odd_automorphic_walls. The wall
  drawn is x = 1/2, whose reflection trades two directions -> T Vesica.lean:140 reflect_half. The curve is the lowest note along the height 1.02 -> N
"""
import cmath
from engine import cue as word_at
from kit import *
from p4_join import lifted, mirror
from sec.p3_billiard import DIRS, WAVE, F_FRONT, half_tile, lab, pline, pfill, flip_arrow, tiling

TITLE = 'The same universe on the billiard table'
BEATS = [
    ("One of them is up here, in the half-plane where our billiard table lives. So a universe whose curve misses the line is a single point.", 0.3),
    ("What it's made of puts it there. More radiation against dark energy, and it moves out. More curvature, and it moves to the side.", 0.3),
    ("On our table, the three stand in order, like steps. Take the lowest away, and the point is at the left wall. Level the top two: it's on the "
     "circle. Level the lower two: the third wall.", 0.3),
    ("Go through the circle, and the steps are out of order. The mirror puts them back: radiation and dark energy trade places. That's Turok's swap of "
     "large for small.", 0.4),
    ("At the Bang, this table ordered something else: how far three directions of space have been squeezed. That point bounces. A universe's contents stay "
     "put. The match is in the algebra, and it's exact.", 0.3),
    ("Now take the pair, one up, one down: mirror images. The unit of size is free, so choose it to make them add up to one. Then each must "
     "stand at exactly one half. Every closed universe that never turns lands on this line.", 0.3),
    ("Add curvature, and they come down the line, and touch: Einstein's universe, standing still. Add more, and they part along the real line, still "
     "adding up to one. This universe grows, stops, and falls back.", 0.3),
    ("A wave on the table carries a pair like that too. Near the Bang, a quantum universe is such a wave. Here's its lowest note, and we'll stay with this "
     "one. Its pair is on the line, as every note's is, so it can only turn.", 0.5),
    ("How fast it turns is its energy, and every note's energy stands at least a fixed step above zero. That's a gap: in that sense, this wave is massive. "
     "Any state is a blend of notes, each only turning, and the chances add up to one at every moment.", 0.6),
    ("That much is a theorem: quantum gravity, at one point of space. It's for empty, closed universes near their Bang, the same everywhere, with a choice of how to "
     "make them quantum. For all of space at once, it's open.", 0.3),
    ("Why does nothing leak? One wall is a cliff that grows without end. The others are mirrors. This one trades two directions of space, and we keep the "
     "waves that change sign when they trade. On the mirror itself nothing is traded, so the wave equals minus itself. It's zero.", 0.5),
    ("So these notes are pinned, and they hear the primes. What are they the sound of? Sean Hartnoll has an answer: a gas.", 0.3),
]

CURV, DARK, RADI = BLUE, PURPLE, GREEN                 # curvature, dark energy, radiation (light)
NAMES = ('curvature', 'dark energy', 'radiation')
COLS = (CURV, DARK, RADI)
NOTES = (9.5337, 12.1730, 14.3585, 16.1381, 16.6443, 18.1809, 19.4847)


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.12) / d)


# ================================================================================================================ the universe

def contents(t, B):
    """(3k, l, r) at time t: what the universe is made of, moved on the words."""
    c = lambda i, f, d=0.0: cue(B, i, f) + d
    a, b, s = (0.50, 1.0, 1.96), (0.62, 1.0, 1.72), (0.84, 1.0, 1.0228)
    keys = [(0.0, (0.50, 1.0, 1.960)),
            (c(1, 'More radiation', 0.1), a), (c(1, 'it moves out', 0.7), (0.50, 1.0, 3.30)), (c(1, 'More curvature', -0.5), (0.50, 1.0, 2.1)),
            (c(1, 'More curvature', 0.2), (0.50, 1.0, 2.1)), (c(1, 'to the side', 0.4), (0.92, 1.0, 2.1)), (c(2, 'On our table', 0.8), b),
            (c(2, 'Take the lowest', 0.1), b), (c(2, 'at the left wall', 0.1), (0.0, 1.0, 1.72)), (c(2, 'Level the top two', -0.4), (0.0, 1.0, 1.72)),
            (c(2, 'Level the top two', 0.15), (0.5, 1.0, 1.72)), (c(2, 'on the circle', 0.1), (0.5, 1.0, 1.0)), (c(2, 'Level the lower', -0.3), (0.5, 1.0, 1.0)),
            (c(2, 'Level the lower', 0.2), (0.6, 1.0, 1.6)), (c(2, 'the third wall', 0.1), (1.0, 1.0, 1.6)), (c(3, 'Go through', -0.3), (1.0, 1.0, 1.6)),
            (c(3, 'Go through', 0.5), (0.5, 1.0, 1.3)), (c(3, 'out of order', 0.0), (0.5, 1.45, 0.80)), (c(3, 'The mirror puts', 0.1), (0.5, 1.45, 0.80)),
            (c(3, 'trade places', 0.4), (0.5, 0.80, 1.45)), (c(3, "Turok's swap", -0.1), (0.5, 0.80, 1.45)),
            (c(3, "Turok's swap", 0.75), (0.5, 1.45, 0.80)), (c(3, 'large for small', 0.15), (0.5, 1.45, 0.80)), (c(3, 'large for small', 1.05), (0.5, 0.80, 1.45)),
            (c(4, 'At the Bang', 0.4), (0.5, 0.80, 1.45)), (c(4, "A universe's contents", -0.4), (0.62, 1.0, 1.72)),
            (c(5, 'Now take', -0.3), (0.62, 1.0, 1.72)), (c(5, 'Now take', 0.9), s)]
    return keyed(t, keys)


def pt(q):
    """The root in the upper half-plane of l A^2 - 3k A + r, or the pair of real roots as (larger, smaller)."""
    k3, l, r = q
    return complex(k3 / (2 * l), math.sqrt(max(0.0, 4 * l * r - k3 * k3)) / (2 * l))


def where(t, B):
    """The camera on the half-plane: the place of 0, the place of the real line, and the scale."""
    c5, c6, c7 = B.s(5), cue(B, 6, 'Add curvature'), B.s(7)
    return keyed(t, [(0.0, (7.35, 1.7, 2.6)), (B.s(1) - 0.6, (7.35, 1.7, 2.6)), (B.s(1) + 0.9, (10.6, 1.25, 2.85)), (B.s(2) + 0.6, (10.6, 1.25, 2.85)),
                     (B.s(2) + 1.8, (10.2, -1.75, 4.5)), (c5 - 0.3, (10.2, -1.75, 4.5)), (c5 + 1.3, (6.4, 4.4, 3.2)), (c6 + 0.2, (6.4, 4.4, 3.2)),
                     (cue(B, 6, 'and touch') - 0.2, (5.0, 4.4, 6.0)), (c7 - 0.2, (5.0, 4.4, 6.0))])


def place(z, v):
    return v[0] + v[2] * np.real(z), v[1] + v[2] * np.imag(z)


def history(q, n=500):
    """Size against light's own time from the Bang, a'^2 = (r - 3k a^2 + l a^4)/3; past a turning point it runs back. Stops at size 2.6 or time 7."""
    k3, l, r = q
    f = lambda a: (r - k3 * a * a + l * a ** 4) / 3
    g = lambda a: (-2 * k3 * a + 4 * l * a ** 3) / 6                       # the acceleration: it carries the motion through a turning point
    a, v, h, out = 0.0, math.sqrt(r / 3), 0.012, [(0.0, 0.0)]
    for j in range(1, 700):
        k1, m1 = v, g(a)
        k2, m2 = v + h / 2 * m1, g(a + h / 2 * k1)
        k3_, m3 = v + h / 2 * m2, g(a + h / 2 * k2)
        k4, m4 = v + h * m3, g(a + h * k3_)
        a, v = a + h / 6 * (k1 + 2 * k2 + 2 * k3_ + k4), v + h / 6 * (m1 + 2 * m2 + 2 * m3 + m4)
        if a < 0 or a > 2.6:
            break
        out.append((j * h, a))
    return np.array(out)


# ==================================================================================================================== data

def prepare(work):
    import sec.p3_billiard as pb
    pb.prepare(work)
    path = data_path(work, 'p4_table.npz')
    if os.path.exists(path):
        return
    import maass
    v = np.linspace(0, 1, 44) ** 1.1
    u = np.linspace(0, 0.5, 21)
    y0 = np.sqrt(1 - u ** 2)
    DX = np.broadcast_to(u[None], (44, 21)).copy()
    DY = y0 + (2.45 - y0) * v[:, None]
    # normalised on the half tile up to height 6 (the notes die away exponentially above it), and their overlaps
    gx, wx = np.polynomial.legendre.leggauss(26)
    gx, wx = 0.25 * (gx + 1), 0.25 * wx
    gy, wy = np.polynomial.legendre.leggauss(60)
    X, Y, WT = [], [], []
    for x, w in zip(gx, wx):
        lo = math.sqrt(1 - x * x)
        yy = lo + (6 - lo) * 0.5 * (gy + 1)
        X.append(np.full(60, x)); Y.append(yy); WT.append(w * 0.5 * (6 - lo) * wy / yy ** 2)
    X, Y, WT = (np.concatenate(q) for q in (X, Y, WT))
    waves, grid, gam = [], [], []
    for r0 in NOTES:
        R, c = maass.refine(r0)
        psi = pb.Wave(R, c)
        f = psi(X, Y)
        nrm = math.sqrt(float(WT @ f ** 2))
        waves.append(f / nrm)
        grid.append(psi(DX, DY) / nrm)
        gam.append(R)
    W = np.array(waves)
    G = (W * WT) @ W.T
    # a start: a lump of probability low on the left of the table, projected on the seven notes
    lump = np.exp(-(((X - 0.27) / 0.10) ** 2 + ((np.log(Y) - 0.42) / 0.20) ** 2))
    a = (W * WT) @ lump
    a = a / math.sqrt(float(a @ a))
    print('p4_table: gamma', np.round(gam, 5), '| overlaps off the diagonal at most', float(np.abs(G - np.eye(7)).max()), '| shares', np.round(a ** 2, 3), flush=True)
    np.savez(path, DX=DX, DY=DY, grid=np.array(grid), gam=np.array(gam), a=a, G=G)


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p4_table.npz')))


@lru_cache(maxsize=1)
def P3():
    return dict(np.load(data_path(workdir(), 'p3_billiard.npz')))


# ==================================================================================================================== pieces

def bars(ax, vals, a, cols=COLS, names=NAMES, na=1.0, x0=1.65, dx=1.95, y0=2.35, sc=1.55, w=0.86, level=None):
    """The three contents as steps; `level` = (i, j) ties two that are equal with a yellow line."""
    if a <= 0:
        return
    for m in range(8):                                                   # the plane is dimmed behind them
        ax.add_patch(mp.Rectangle((-0.1, -0.1), 6.6 + 0.16 * m, 9.2, color=BG, alpha=0.30 * a, lw=0, zorder=2.6))
    ax.plot([x0 - 0.9, x0 + 2 * dx + 0.9], [y0, y0], color=GREY, lw=1.8, alpha=0.9 * a, zorder=3)
    for k, h in enumerate(vals):
        x = x0 + k * dx
        ax.add_patch(mp.Rectangle((x - w / 2, y0 + min(0, sc * h)), w, abs(sc * h), color=cols[k], alpha=0.88 * a, lw=0, zorder=4))
        ax.plot([x - w / 2, x + w / 2], [y0 + sc * h] * 2, color=WHITE, lw=2.2, alpha=0.9 * a, zorder=5)
        lab(ax, x, y0 - 0.42, names[k], a * na, cols[k], 24)
    if level:
        i, j, la = level
        if la > 0:
            y = y0 + sc * 0.5 * (vals[i] + vals[j])
            ax.plot([x0 + i * dx - w / 2 - 0.12, x0 + j * dx + w / 2 + 0.12], [y, y], color=YELLOW, lw=4.0, alpha=la * a, zorder=6, solid_capstyle='round')


def plane_table(ax, v, a, lit=(0, 0, 0), fill=0.42, web=0.0):
    """The half-plane with our triangle in it; `lit` lights the walls x = 0, |z| = 1, x = 1/2."""
    if a <= 0:
        return
    tr = lambda z: v[0] + 1j * v[1] + v[2] * z
    ax.plot([0, 16], [v[1]] * 2, color=GREY, lw=2.0, alpha=0.8 * a, zorder=2)
    if web > 0:
        tiling(ax, 'plane', 7.0 * web, 0.75 * a, tr, fill=0.75, line=0.75)
    q = half_tile(1, n=60, top=60.0)
    pfill(ax, tr(q), F_FRONT, fill * a, z=2)
    n = 60
    arc = np.exp(1j * np.linspace(math.pi / 2, math.pi / 3, 40))
    for z, on in ((1j * np.geomspace(1, 60, n), lit[0]), (arc, lit[1]), (0.5 + 1j * np.geomspace(math.sqrt(3) / 2, 60, n), lit[2])):
        w = tr(z)
        pline(ax, w, '#a9c6f0', 0.9 * a, lw=2.4, z=3, g=False)
        if on > 0:
            pline(ax, w, YELLOW, on * a, lw=5.0, z=3.5)


# ================================================================================================================ beats 0 - 4

def bang(t, B):
    """The billiard's clock (log s) in beat 4: three trades while the voice speaks of the Bang."""
    c0, c1 = cue(B, 4, 'At the Bang'), cue(B, 4, "A universe's contents")
    return 2.6 + 4.6 * max(0.0, (t - c0) / (c1 - c0 + 0.4))


def part_table(fig, t, B):
    out = B.s(5) + 0.7
    if t > out:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    v = where(t, B)
    s0 = t - B.s(0)
    q = contents(t, B)
    z = pt(q)
    if t < 0.62:                                                         # the last picture of the chapter before
        lifted(ax)
        return
    leave = 1 - ease((t - B.s(5) + 0.1) / 0.7)
    c = lambda i, f, d=0.0: cue(B, i, f) + d
    tab = by(t, c(0, 'our billiard table', -0.5), 1.2)
    # which wall is being touched
    w0 = by(t, c(2, 'at the left wall', -0.2), 0.4) * (1 - by(t, c(2, 'Level the top two', 0.1), 0.4))
    w1 = by(t, c(2, 'on the circle', -0.2), 0.4) * (1 - by(t, c(2, 'Level the lower', 0.1), 0.4)) + by(t, c(3, 'The mirror puts', -0.1), 0.4) * (1 - by(t, B.s(4), 0.5))
    w2 = by(t, c(2, 'the third wall', -0.2), 0.4) * (1 - by(t, c(3, 'Go through', 0.1), 0.4))
    b4 = by(t, c(4, 'At the Bang', 0.1), 0.8) * (1 - by(t, c(4, "A universe's contents", -0.3), 0.7))
    b5 = by(t, c(4, 'At the Bang', 0.1), 0.8)                                  # the ball itself: it stays to the end of the beat
    d = P3()
    if b5 > 0 and leave > 0:                                             # the billiard's ball lights the wall it hits
        l = bang(t, B)
        f = complex(d['fz'][int(l * 100)])
        hit = [math.exp(-(x / 0.03) ** 2) for x in (f.real, abs(f) - 1, 0.5 - f.real)]
        w0, w1, w2 = (max(p, h * b5) for p, h in zip((w0, w1, w2), hit))
    plane_table(ax, v, max(tab, 0.0) * leave, lit=(w0, w1, w2), web=ease((s0 - 1.8) / 5.2))
    ax.plot([0, 16], [v[1]] * 2, color=GREY, lw=2.0, alpha=0.8 * leave, zorder=2)
    x, y = place(z, v)
    ox, oy = v[0], v[1]
    # how the contents place the point: a circle for radiation against dark energy, an upright line for the curvature
    g = by(t, c(1, 'More radiation', -0.3)) * (1 - by(t, c(2, 'On our table', 0.6), 0.8)) * leave
    if g > 0:
        th = np.linspace(math.radians(32), math.radians(148), 160)
        R = v[2] * abs(z)
        ax.plot(ox + R * np.cos(th), oy + R * np.sin(th), color=RADI, lw=2.6, alpha=0.9 * g, zorder=5)
        ax.plot([ox, x], [oy, y], color=RADI, lw=2.0, ls=(0, (4, 3)), alpha=0.8 * g, zorder=5)
        g2 = g * by(t, c(1, 'More curvature', -0.3))
        ax.plot([x, x], [oy, 8.7], color=CURV, lw=2.6, alpha=0.9 * g2, zorder=5)
        ax.plot([ox, x], [oy, oy], color=CURV, lw=6.0, alpha=0.95 * g2, zorder=6, solid_capstyle='butt')
        ax.plot([ox], [oy], 'o', ms=8, color=WHITE, alpha=g, mec='none', zorder=6)
    else:
        ax.plot([x, x], [oy, y], color=DIM, lw=1.6, ls=(0, (4, 4)), alpha=(1 - by(t, B.s(1) - 0.2)) * leave, zorder=4)
    # the point: the universe
    still = 1 - 0.75 * b4
    glowdot(ax, x, y, GOLD, leave * still, ms=16, zorder=8)
    lab(ax, x + 0.4, y + 0.32, 'a universe', by(t, c(0, 'a single point', -0.2)) * (1 - by(t, B.s(1) + 0.1)) * leave, GOLD, 28, ha='left')
    # through the circle and back
    m = by(t, c(3, 'out of order', -0.6), 0.5) * (1 - by(t, B.s(4) + 0.1, 0.5))
    if m > 0:
        z_in = pt((0.5, 1.45, 0.80))
        z_out = pt((0.5, 0.80, 1.45))
        p, r = place(z_in, v), place(z_out, v)
        sw = by(t, c(3, 'The mirror puts', 0.1), c(3, 'trade places', 0.4) - c(3, 'The mirror puts', 0.1))
        glowdot(ax, *p, RED, 0.8 * m, ms=11, zorder=7)
        if sw > 0:
            ax.plot([p[0], lerp(p[0], r[0], sw)], [p[1], lerp(p[1], r[1], sw)], color=YELLOW, lw=2.4, ls=(0, (4, 3)), alpha=0.95 * m, zorder=6)
            flip_arrow(ax, (p[0] + 0.1, p[1]), (r[0] + 0.1, r[1]), m * by(t, c(3, "Turok's swap", -0.2)), rad=0.75, lw=3.0, head=22)
            lab(ax, r[0] + 1.35, 0.5 * (p[1] + r[1]), 'large for small', m * by(t, c(3, "Turok's swap", -0.1)), WHITE, 26, ha='left')
    # the steps
    ba = by(t, c(1, "What it's made of", 0.1), 0.8) * leave
    lev = None
    if w0 + w1 + w2 > 0 and t < c(3, 'Go through', 0.4):
        lev = (1, 2, w1) if w1 > max(w0, w2) else (0, 1, w2) if w2 > w0 else None
    if b4 < 1:
        bars(ax, q, ba * (1 - b4), level=lev, na=ease(1 - 2.2 * b4))
        lab(ax, 3.6, 8.0, 'what it holds, at size one', ba * by(t, c(1, "What it's made of", 0.7)) * (1 - b4) * (1 - by(t, B.s(2) + 0.2)), WHITE, 24)
        lab(ax, 3.6, 8.0, 'in order, like steps', ba * (1 - b4) * by(t, c(2, 'in order', -0.1)) * (1 - by(t, c(2, 'Level the lower', 0.4))), WHITE, 26)
        lab(ax, 3.6, 8.0, 'out of order', ba * (1 - b4) * by(t, c(3, 'out of order', -0.1)) * (1 - by(t, c(3, 'The mirror puts', 0.2))), RED, 26)
    if b5 > 0 and leave > 0:                                             # the same steps, read at the Bang
        l = bang(t, B)
        k = int(l * 100)
        n = np.sort(d['n'][k])
        bars(ax, 3.1 * n, b4 * leave, cols=DIRS, names=('', '', ''))
        lab(ax, 3.6, 8.0, 'how far space is squeezed', b4 * leave, WHITE, 26)
        lab(ax, 3.6, 1.93, 'three directions', ease(2.2 * b4 - 1.2) * leave, WHITE, 24)
        j0 = max(260, k - 200)
        w = d['fz'][j0:k + 1]
        X, Y = place(w, v)
        if len(w) > 2:
            al = np.linspace(0, 1, len(w) - 1) ** 1.2 * 0.95 * b5 * leave
            ax.add_collection(LineCollection(np.stack([np.column_stack([X, Y])[:-1], np.column_stack([X, Y])[1:]], 1),
                                             colors=np.column_stack([np.broadcast_to(rgb(WHITE), (len(al), 3)), al]), linewidths=2.8, zorder=6))
        glowdot(ax, X[-1], Y[-1], WHITE, b5 * leave, ms=14, zorder=9)


# ================================================================================================================ beats 5 - 6

SWARM = [(0.13, 1.30), (0.24, 1.72), (0.70, 1.10), (0.95, 0.72), (1.25, 1.35), (1.45, 0.62), (0.62, 0.45), (0.33, 0.62), (1.7, 1.5), (0.85, 1.75)]


def eps2(t, B):
    """The square of the height of the pair on the line; negative once they have parted along the real line. The same number is l r/(3k)^2 - 1/4."""
    s = pt((0.84, 1.0, 1.0228))
    e0 = (s.imag / (2 * s.real)) ** 2
    c1, c2, c3 = cue(B, 6, 'Add curvature'), cue(B, 6, 'and touch'), cue(B, 6, 'Add more')
    return keyed(t, [(c1, e0), (c2 + 0.15, 0.0), (c3 + 0.1, 0.0), (c3 + 1.7, -0.115)])


def part_pair(fig, t, B):
    a = by(t, B.s(5) + 0.1, 0.9) * (1 - by(t, B.s(7) - 0.1, 0.7))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    v = where(t, B)
    c = lambda i, f, d=0.0: cue(B, i, f) + d
    z = pt(contents(t, B))
    grow = by(t, c(5, 'choose it to make', 0.0), 1.9)
    k0 = keyed(t, [(c(5, 'The unit of size', -0.3), 1.0), (c(5, 'The unit of size', 0.45), 0.62), (c(5, 'so choose', 0.0), 1.10), (c(5, 'choose it to make', 0.0), 1.0)])
    k = lerp(k0, 1 / (2 * z.real), grow)                                 # the change of the unit of size
    P = lambda w: place(w, v)
    oy = v[1]
    web = 0.45 * a * (1 - by(t, c(5, 'The unit of size', 0.2), 1.2))
    if web > 0:
        for m in (1, -1):                                                # and its mirror image under the line, where the other one is
            tiling(ax, 'plane', 7.0, web * (1 if m > 0 else by(t, c(5, 'one down', -0.3), 0.8)), lambda z: v[0] + 1j * oy + v[2] * (z if m > 0 else z.conj()), fill=0.6, line=0.7)
    ax.plot([0, 16], [oy, oy], color=GREY, lw=2.0, alpha=0.8 * a, zorder=2)
    # the line at one half
    line = by(t, c(5, 'Then each', -0.1), 0.8)
    if line > 0:
        glow(ax, [P(0.5)[0]] * 2, [oy - 3.75 * line, oy + 3.75 * line], YELLOW, a, lw=3.0, r=2, zorder=3)
    six = t >= B.s(6) - 0.2
    e2 = eps2(t, B)
    for w, s_, on in ((0, '0', by(t, B.s(5) + 0.9)), (1, '1', by(t, c(5, 'add up to one', -0.6))), (0.5, '½', line)):
        ax.plot([P(w)[0]] * 2, [oy - 0.13, oy + 0.13], color=WHITE, lw=2.4, alpha=a * on, zorder=5)
        lab(ax, P(w)[0] + (0.32 if w == 0.5 else 0), oy - 0.45, s_, a * on, YELLOW if w == 0.5 else WHITE, 26)
    if not six:
        p = z * k
        up, dn, tip = P(p), P(p.conjugate()), P(2 * p.real)
        o = P(0)
        mir = by(t, c(5, 'one down', -0.2), 0.7)
        y2 = lerp(up[1], dn[1], mir)
        for (x, y), col, f in ((up, GOLD, 1.0), ((dn[0], y2), BLUE, mir)):
            ax.plot([o[0], x], [o[1], y], color=col, lw=3.2, alpha=a * f, zorder=6, solid_capstyle='round')
        flip_arrow(ax, (up[0] + 0.15, up[1]), (dn[0] + 0.15, dn[1]), a * by(t, c(5, 'mirror images', -0.2)) * (1 - by(t, c(5, 'The unit of size', -0.1), 0.4)), rad=-0.42, lw=3.0, head=24)
        add = by(t, c(5, 'add up to one', -1.3), 0.7)
        if add > 0:                                                      # their sum: one arrow carried to the end of the other
            ax.plot([up[0], lerp(up[0], tip[0], add)], [up[1], lerp(up[1], tip[1], add)], color=BLUE, lw=2.2, ls=(0, (4, 3)), alpha=0.9 * a, zorder=5)
            ax.plot([dn[0], lerp(dn[0], tip[0], add)], [dn[1], lerp(dn[1], tip[1], add)], color=GOLD, lw=2.2, ls=(0, (4, 3)), alpha=0.9 * a, zorder=5)
            glowdot(ax, *tip, WHITE, a * ease((add - 0.7) / 0.3), ms=11, zorder=7)
        lab(ax, 11.4, oy + 0.42, 'the pair, added', a * add * (1 - grow), WHITE, 24)
        glowdot(ax, dn[0], y2, BLUE, a * mir, ms=15, zorder=8)
        glowdot(ax, *up, GOLD, a, ms=16, zorder=8)
        # every other universe goes the same way
        sw = by(t, c(5, 'Every closed', -0.2), 0.7)
        for j, (x, y) in enumerate(SWARM):
            f = by(t, c(5, 'lands on', -0.9) + 0.05 * j, 1.1)
            w = complex(x, y) * lerp(1.0, 0.5 / x, f)
            if abs(w.imag) > 1.46 and f > 0.9:
                continue
            for g in (w, w.conjugate()):
                X, Y = P(g)
                glowdot(ax, X, Y, GOLD if g is w or g.imag > 0 else BLUE, 0.8 * a * sw * (1 if abs(Y - oy) < 3.8 else 0), ms=8, r=2, zorder=6)
    else:
        if e2 >= 0:
            e = math.sqrt(e2)
            A, C = P(0.5 + 1j * e), P(0.5 - 1j * e)
        else:
            e = math.sqrt(-e2)
            A, C = P(0.5 + e), P(0.5 - e)
        for (x, y), col in ((C, BLUE), (A, GOLD)):
            glowdot(ax, x, y, col, a, ms=17, zorder=8)
        # the two still add up to one: the smaller laid beside the larger
        so = by(t, c(6, 'still adding up', -0.3), 0.7)
        if so > 0 and e2 < 0:
            yb = oy - 1.25
            for u0, u1, col in ((0, 0.5 + e, GOLD), (0.5 + e, 1.0, BLUE)):
                ax.plot([P(u0)[0], P(lerp(u0, u1, so))[0]], [yb, yb], color=col, lw=9, alpha=a, solid_capstyle='butt', zorder=6)
            for w in (0, 1):
                ax.plot([P(w)[0]] * 2, [yb - 0.2, oy], color=DIM, lw=1.4, alpha=a * so, zorder=4)
        # its history: size against time
        share = 0.25 + e2                                                # l r/(3k)^2, with l = 1 and r = 1.0228
        q = (math.sqrt(1.0228 / share), 1.0, 1.0228)
        H = history(q)
        ha = a * by(t, B.s(6) + 0.1, 0.8)
        bx, by_, sx, sy = 11.6, 5.05, 0.60, 1.18
        ax.plot([bx, bx + 3.7], [by_, by_], color=GREY, lw=1.6, alpha=ha)
        ax.plot([bx, bx], [by_, by_ + 2.9], color=GREY, lw=1.6, alpha=ha)
        lab(ax, bx + 3.7, by_ - 0.33, 'time', ha, GREY, 22, ha='right')
        lab(ax, bx - 0.18, by_ + 2.75, 'size', ha, GREY, 22, ha='right')
        ok = (H[:, 0] * sx < 3.6) & (H[:, 1] * sy < 2.8)
        X, Y = bx + sx * H[ok, 0], by_ + sy * H[ok, 1]
        col = YELLOW if abs(e2) < 1e-3 else GOLD if e2 >= 0 else RED
        ax.plot(X, Y, color=col, lw=2.0, alpha=0.45 * ha, zorder=5)
        back = t > c(6, 'This universe', -0.1)
        run = ease_out((t - B.s(6) - 0.2) / (c(6, 'standing still', 0.4) - B.s(6) - 0.2)) if not back else \
            max(0.0, min(1.0, (t - c(6, 'This universe', 0.0)) / (c(6, 'falls back', 0.5) - c(6, 'This universe', 0.0))))
        on = ha * (1 if back else 1 - by(t, c(6, "Einstein's universe", -0.3), 0.6))
        X2, Y2 = partial(X, Y, run)
        glow(ax, X2, Y2, col, on, lw=3.2, r=2, zorder=6)
        glowdot(ax, X2[-1], Y2[-1], WHITE, on, ms=10, zorder=7)
        flat = ha * by(t, c(6, "Einstein's universe", -0.3)) * (1 - by(t, c(6, 'Add more', 0.1), 0.5))
        if flat > 0:
            yf = by_ + sy * (1.0228 ** 0.25)
            glow(ax, [bx, bx + 3.6], [yf, yf], YELLOW, flat, lw=3.2, r=2, zorder=6)
            glowdot(ax, bx + 0.4 + 0.75 * max(0.0, t - c(6, "Einstein's universe", 0.0)), yf, WHITE, flat, ms=11, zorder=8)
        st = by(t, c(6, "Einstein's universe", -0.2)) * (1 - by(t, c(6, 'Add more', 0.3), 0.5))
        lab(ax, bx + 1.85, 8.35, 'never turns back', ha * (1 - by(t, c(6, "Einstein's universe", -0.5))), GOLD, 26)
        lab(ax, bx + 1.85, 8.35, 'stands still', ha * st, YELLOW, 26)
        lab(ax, bx + 1.85, 8.35, 'turns back', ha * by(t, c(6, 'This universe', -0.1)), RED, 26)


# ================================================================================================================ beats 7 - 9

LX, GY = 11.4, 0.365                                   # the line of the notes: its place, and the scale of the energies up it from zero
GAP = math.sqrt(4 * math.pi ** 2 - 0.25)               # no note is below this: 6.264


def gy(g):
    return 0.95 + GY * g


def tau(t, B):
    """The universe's own clock (log s), run slowly: the lowest note turns at 2.4 radians a second."""
    return 0.25 * max(0.0, t - B.s(7) - 0.4)


def colours(x):
    """The one wave of the film, always in these colours: blue below, gold above."""
    return WAVE(np.clip(0.5 + 0.5 * np.sign(x) * np.abs(x) ** 0.75, 0, 1))[..., :3]


def drum(ax, H, col, a, cx, cy, sc, spin=0.16):
    """The table lying down, with the height H over it."""
    if a <= 0:
        return
    d = D()
    S = Scene3(rot3(spin, -0.98) @ np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 1.0]]), cx, cy, sc)
    S.surface(d['DX'] - 0.25, d['DY'] - 1.62, H, GOLD, colors=col, ambient=0.55, spec=0.25)
    S.draw(ax, a=a, zorder=4)
    n = 50
    ys, yh, xs = np.geomspace(1.0, 2.45, n), np.geomspace(math.sqrt(3) / 2, 2.45, n), np.linspace(0, 0.5, 24)
    for x_, y_ in ((np.zeros(n), ys), (np.full(n, 0.5), yh), (xs, np.sqrt(1 - xs ** 2))):
        q = S.project(np.stack([x_ - 0.25, y_ - 1.62, np.zeros_like(x_)], -1))
        glow(ax, q[:, 0], q[:, 1], '#dfe7f5', a, lw=2.8, r=2, zorder=5 if q[:, 2].mean() > 0 else 3)


def mid(H):
    return 0.25 * (H[:-1, :-1] + H[1:, 1:] + H[:-1, 1:] + H[1:, :-1])


def state(t, B, blend):
    """Height and colour: the lowest note (the shadow of its hand), going over into the chances |state|^2 of the blend."""
    d = D()
    T = tau(t, B)
    one = d['grid'][0] / np.abs(d['grid'][0]).max() * math.cos(d['gam'][0] * T)
    H, c = 0.36 * one, colours(mid(one))
    if blend > 0:
        den = np.abs(np.tensordot(d['a'] * np.exp(-1j * d['gam'] * T), d['grid'], axes=1)) ** 2 / 26.0
        x = np.clip(mid(den) / 0.40, 0, 1)[..., None] ** 0.8
        H = lerp(H, den, blend)
        c = lerp(c, rgb('#1c2c4c') * (1 - x) + rgb('#f3e3c0') * x, blend)
    return H, c


def hand(ax, x, y, r, th, L, a, rim=YELLOW, col=GOLD, lw=3.4):
    q = np.linspace(0, 2 * math.pi, 80)
    ax.plot(x + r * np.cos(q), y + r * np.sin(q), color=rim, lw=1.8, alpha=0.9 * a, zorder=4)
    ax.plot([x, x + L * math.cos(th)], [y, y + L * math.sin(th)], color=col, lw=lw, alpha=a, zorder=5, solid_capstyle='round')


def part_quantum(fig, t, B):
    a = by(t, B.s(7) + 0.0, 0.7) * (1 - by(t, B.s(9) - 0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    d = D()
    c7 = lambda f, dd=0.0: cue(B, 7, f) + dd
    c8 = lambda f, dd=0.0: cue(B, 8, f) + dd
    T = tau(t, B)
    x = lerp(8.0, LX, by(t, B.s(7) + 0.2, 1.2))
    glow(ax, [x, x], [0.95, 8.15], YELLOW, a, lw=3.0, r=2, zorder=3)
    blend = by(t, c8('Any state', 0.0), 1.2)
    H, col = state(t, B, blend)
    drum(ax, H, col, a * by(t, B.s(7) + 0.3, 0.8), 4.15, lerp(4.6, 5.0, blend), 4.7)
    lab(ax, 4.4, 8.3, 'a quantum universe, near its Bang', a * by(t, c7('a quantum universe', -0.1)) * (1 - blend), WHITE, 26)
    lab(ax, 4.4, 8.3, 'the chance of each shape', a * by(t, c8('the chances', -0.4)), WHITE, 26)
    # the lowest note on its line, and its hand; the skin's height is the shadow of the hand
    y0 = gy(d['gam'][0])
    n0 = a * by(t, c7('its lowest note', -0.3))
    small = by(t, c8('How fast', 0.0), 0.9)
    glowdot(ax, x, y0, GOLD, n0, ms=13, zorder=6)
    r = lerp(1.05, 0.34, small)
    hx = x + lerp(1.9, 0.95, small)
    ax.plot([x, hx - r], [y0, y0], color=DIM, lw=1.4, alpha=n0, zorder=3)
    hand(ax, hx, y0, r, -d['gam'][0] * T, r, n0)
    lab(ax, x - 0.3, y0 + 0.36, 'the lowest note', n0 * by(t, c7('its lowest note', 0.1)) * (1 - small), GOLD, 26, ha='right')
    lab(ax, x + 0.28, 1.2, '½', a * (1 - small), YELLOW, 28, ha='left')
    # energy up the line, and the empty stretch at its foot
    e = a * by(t, c8('its energy', -0.4))
    if e > 0:
        ax.plot([x - 0.3, x + 0.3], [gy(0)] * 2, color=WHITE, lw=2.6, alpha=e, zorder=5)
        lab(ax, x + 0.5, gy(0) + 0.02, 'zero', e, WHITE, 24, ha='left')
        lab(ax, x - 0.3, 8.42, 'energy', e, WHITE, 24, ha='right')
        arrow(ax, x, 8.0, x, 8.62, e, YELLOW, lw=2.6, head=20)
    g = a * by(t, c8('at least a fixed step', -0.1), 0.8)
    if g > 0:
        ax.add_patch(mp.Rectangle((x - 0.62, gy(0)), 1.24, (gy(GAP) - gy(0)) * by(t, c8('at least a fixed step', -0.1), 0.8), fc=GREEN, ec='none', alpha=0.20 * g, zorder=2))
        ax.plot([x - 0.62, x + 0.62], [gy(GAP)] * 2, color=GREEN, lw=3.0, alpha=g, zorder=5)
        ax.add_patch(mp.FancyArrowPatch((x - 0.95, gy(0)), (x - 0.95, gy(GAP)), arrowstyle='<|-|>', mutation_scale=20, lw=2.6, color=GREEN, alpha=g, shrinkA=0, shrinkB=0,
                                        zorder=6))
        lab(ax, x + 0.85, 0.5 * (gy(0) + gy(GAP)) + 0.1, 'a gap', g * by(t, c8("That's a gap", -0.1)), GREEN, 30, ha='left')
    for j in range(1, 7):
        f = a * by(t, c8("every note's energy", -0.2) + 0.09 * j, 0.4)
        y = gy(d['gam'][j])
        s = 1 if j in (2, 4, 6) else -1                                  # the hands stand on alternating sides of the line
        glowdot(ax, x, y, GOLD, f, ms=9, r=2, zorder=6)
        ax.plot([x, x + s * 0.61], [y, y], color=DIM, lw=1.4, alpha=f, zorder=3)
        hand(ax, x + s * 0.95, y, 0.34, -d['gam'][j] * T, 0.34, f, rim=mix(GREY, YELLOW, blend), lw=2.8)
    # the total: the squares of the shares, laid end to end; turning does not change them
    ta = a * by(t, c8('Any state', 0.4))
    if ta > 0:
        X, Lb = 1.4, 6.0
        for j, w in enumerate(d['a']):
            L = Lb * float(w) ** 2
            ax.add_patch(mp.Rectangle((X, 1.75), L, 0.40, fc=mix('#f3e3c0', '#8a7a55', (j % 2) * 0.8), ec=BG, lw=1.0, alpha=ta, zorder=5))
            X += L
        ax.plot([1.4, 1.4, 7.4, 7.4], [2.32, 1.62, 1.62, 2.32], color=WHITE, lw=2.0, alpha=ta, zorder=6)
        lab(ax, 4.4, 1.26, 'all chances together: one', ta * by(t, c8('add up to one', -0.3)), WHITE, 24)


def part_space(fig, t, B):
    """One point of space has its table; for all of them at once it is open."""
    a = by(t, B.s(9) + 0.0, 0.7) * (1 - by(t, B.s(10) - 0.2, 0.6))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    c = lambda f, dd=0.0: cue(B, 9, f) + dd
    u = by(t, c('at one point', -0.9), 1.5)                                 # the table shrinks to one point of a sheet of points
    S = Scene3(rot3(0.35 + 0.05 * (t - B.s(9)), 0.60), 8.0, 4.72, 0.85)
    g = np.arange(-4, 5) * 1.25
    X, Z = np.meshgrid(g, g)
    q = S.project(np.stack([X, 0.55 * np.cos(0.5 * X) * np.cos(0.45 * Z) - 0.03 * (X ** 2 + Z ** 2), Z], -1))
    sa = a * by(t, c('at one point', -0.5), 1.2)
    al = by(t, c('For all of space', -0.1), 1.4)
    if sa > 0:
        for A in (q, np.swapaxes(q, 0, 1)):
            for r in A:
                ax.plot(r[:, 0], r[:, 1], color=mix(DIM, RED, 0.6 * al), lw=1.1 + 0.6 * al, alpha=0.6 * sa, zorder=2)
        h = half_tile(1, n=14, top=2.0)
        for o in np.argsort(q[..., 2].ravel()):
            i, j = divmod(int(o), 9)
            if i == 4 and j == 4:
                continue
            x, y, z = q[i, j]
            f = ease(2.2 * al - 0.22 * math.hypot(i - 4, j - 4))
            if f > 0:                                                    # a table at every point, each tugging on its neighbours
                k = 0.52 * (1 + 0.05 * z)
                w = x + 1j * (y + 0.22) + k * (h - complex(0.25, 1.2)) * cmath.exp(0.35j * math.sin(2.4 * t + 1.7 * i + 2.3 * j))
                ax.add_patch(mp.Polygon(np.column_stack([w.real, w.imag]), closed=True, fc=mix(BG, RED, 0.18), ec=RED, lw=2.0, alpha=0.9 * f * a, zorder=3))
            ax.plot([x], [y], 'o', ms=5, color=GREY, alpha=0.8 * sa * (1 - f), mec='none', zorder=3)
    x, y, _ = q[4, 4]
    H, col = state(t, B, 1.0)
    drum(ax, H, col, a, lerp(4.15, x, u), lerp(5.0, y + 1.05, u), lerp(4.7, 1.75, u))
    ax.plot([x, x], [y, y + 0.75], color=GREEN, lw=2.6, alpha=sa * u, zorder=3.8)
    glowdot(ax, x, y, GREEN, sa, ms=9, zorder=6)
    lab(ax, 8.0, 8.3, 'a theorem, at one point of space', a * by(t, c('at one point', -0.1)) * (1 - by(t, c('For all of space', -0.1))), GREEN, 28)
    for k, w in enumerate(('empty', 'closed', 'the same everywhere')):
        lab(ax, 0.75, 2.45 - 0.68 * k, w, a * by(t, c(w, -0.1)) * (1 - by(t, c('For all of space', -0.1))), WHITE, 26, ha='left')
    lab(ax, 15.3, 1.0, 'schematic', a * by(t, c('For all of space', 0.4)), GREY, 20, ha='right')
    lab(ax, 8.0, 8.3, 'all of space at once: open', a * by(t, c("it's open", -0.4)), RED, 28)


# =============================================================================================================== beats 10 - 11

SLICE, K = 1.02, 9.5                                   # the height of the cut across the table, and its scale: the mirror x = 1/2 at 8, the cliff x = 0 at 3.25


@lru_cache(maxsize=1)
def cut():
    d = P3()
    row = np.array([np.interp(SLICE, d['ys'], d['wave'][:, i]) for i in range(len(d['xs']))])
    m = (d['xs'] >= 0) & (d['xs'] <= 1)                                       # between the two cliffs; on them it is zero
    return np.concatenate([[-0.5], d['xs'][m] - 0.5, [0.5]]), np.concatenate([[0.0], row[m] / np.abs(row[m]).max(), [0.0]])


def cliff(x, s):
    """The potential of the curvature walls along the cut, s^2 times wallPot at the point x + i SLICE (BianchiNine/Vacuum.lean:32), s the approach to the Bang."""
    y = SLICE
    b = np.stack([s * x / y, s * (1 - x) / y, s * (x * (x - 1) + y * y) / y])
    e = np.exp(np.clip(-2 * b, -60, 12))
    return s * s * (0.5 * (e ** 2).sum(0) - e[0] * e[1] - e[1] * e[2] - e[2] * e[0])


def breathe(t, B):
    """The wave of the cut in time: kept away from zero, so that zero on the wall is seen to be the wall's."""
    return 0.72 + 0.28 * math.cos(2.6 * (t - B.s(10)))


def part_wall(fig, t, B):
    a = by(t, B.s(10) + 0.0, 0.8)
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=3)
    c = lambda i, f, dd=0.0: cue(B, i, f) + dd
    d = P3()
    end = 1 - by(t, c(11, 'a gas', 0.25), 0.9)                              # nothing but the mirror is left
    zoom = by(t, c(10, 'One wall', -0.7), 1.3)
    k = lerp(3.4, K, zoom)
    ox, oy = lerp(7.15, 8 - 0.5 * K, zoom), lerp(-0.9, 4.4 - SLICE * K, zoom)
    tr = lambda z: ox + 1j * oy + k * z
    amp = breathe(t, B)
    past = by(t, c(10, 'This one trades', -0.3), 0.7)                      # the table's mirror image, beyond the mirror
    im = np.zeros(d['wave'].shape + (4,))
    im[..., :3] = colours(d['wave'] * amp)
    side = np.where(d['xs'] < 0.5, 1.0, past) * ((d['xs'] > 0) & (d['xs'] < 1))
    dim = lerp(1.0, 0.42, by(t, c(10, 'grows without', -0.4), 0.8))
    im[..., 3] = side[None, :] * 0.95 * a * dim * (1 - by(t, B.s(11) + 0.1, 0.9))
    h = ax.imshow(im, extent=(ox + k * d['xs'][0], ox + k * d['xs'][-1], oy + k * d['ys'][0], oy + k * d['ys'][-1]), origin='lower', interpolation='bilinear', zorder=1,
                  aspect='auto')
    q = half_tile(1, n=60, top=60.0)
    both = np.concatenate([q[:-1], (1 - q.conj())[::-1]])                   # the triangle and its mirror image
    h.set_clip_path(mp.Polygon(np.column_stack([tr(both).real, tr(both).imag]), closed=True, transform=ax.transData))
    lt = a * end * (1 - by(t, B.s(11) + 0.1, 0.9))
    for z in (1j * np.geomspace(1, 60, 60), np.exp(1j * np.linspace(math.pi / 2, math.pi / 3, 40))):
        pline(ax, tr(z), WHITE, 0.75 * lt, lw=2.4, z=3, g=False)
        pline(ax, tr(1 - z.conj()), WHITE, 0.45 * lt * past, lw=2.0, z=3, g=False)
    ot = by(t, c(10, 'The others', -0.1), 0.5)
    ar = tr(np.exp(1j * np.linspace(math.pi / 2, math.pi / 3, 40)))
    pline(ax, ar, YELLOW, lt * ot * (1 - past), lw=4.5, z=3.4)
    # the cliff: the true potential, for a universe nearer and nearer its Bang
    cl = by(t, c(10, 'One wall', -0.1), 0.5)
    if cl > 0:
        s = min(60.0, 0.9 * math.exp(1.5 * max(0.0, t - c(10, 'One wall', 0.0))))      # at s = 18 it is above the note's own energy, 91, less than a hundredth beyond the wall
        X = np.linspace(-0.36, 0.5, 500)
        V = np.clip(cliff(X, s), 0, 40)
        Y = 4.4 + np.minimum(1.4 * V, 6)
        for g_, on in ((X, 1.0), (1 - X, past)):
            wx = 8 + K * (g_ - 0.5) if zoom >= 1 else ox + k * g_
            ax.fill_between(wx, 4.4 * zoom + (1 - zoom) * tr(1j * SLICE).imag, Y, where=V > 0.01, color=RED, alpha=0.13 * cl * lt * on, lw=0, zorder=2.4)
            m = (V > 0.02)
            ax.plot(wx[m], Y[m], color=RED, lw=4.0, alpha=cl * lt * on * 0.95, zorder=3.5)
    # the wall at one half: it becomes the shared mirror
    if zoom >= 1:
        mirror(ax, a=max(ot, 0.0) if t < c(11, 'So these') else 1.0)
    y_lo = tr(0.5 + 0.866j).imag
    pline(ax, np.array([tr(0.5).real + 1j * max(y_lo, 0.9 * zoom), tr(0.5).real + 1j * lerp(9.2, 8.1, zoom)]), WHITE, 0.75 * a * (1 - ot), lw=2.4, z=3, g=False)
    tw = by(t, c(10, 'trades two', -0.2)) * (1 - by(t, c(10, 'On the mirror itself', -0.3))) * a
    if tw > 0:                                                             # two directions, and the same two with their names traded
        flip_arrow(ax, (6.0, 7.35), (10.0, 7.35), tw, rad=-0.25, lw=3.2, head=26)
        for x, o in ((4.9, (0, 1)), (11.1, (1, 0))):
            for m, j in enumerate(o):
                ax.add_patch(mp.Rectangle((x - 0.62 + 0.68 * m, 6.75), 0.56, 0.55 + 0.75 * j, color=DIRS[j], alpha=0.95 * tw, lw=0, zorder=6))
    ca = by(t, c(10, 'One wall', 2.0), 0.8) * a * end * (1 - by(t, B.s(11) + 1.2, 0.8))
    if ca > 0:
        u, w = cut()
        ax.plot([0.4, 15.6], [4.4, 4.4], color=GREY, lw=1.4, alpha=0.7 * ca, zorder=2)
        for m, on in ((u <= 0.004, ca), (u >= -0.004, ca * past)):
            glow(ax, 8 + K * u[m], 4.4 + 2.2 * w[m] * amp, GOLD, on, lw=3.6, r=2, zorder=5)
        bar = by(t, c(10, 'we keep', -0.2), 0.7)
        r = keyed(t, [(c(10, 'change sign', 0.2), 2.45), (c(10, 'On the mirror itself', -0.4), 2.45), (c(10, 'minus itself', 0.35), 0.0)])
        for s, col in ((-1, GOLD), (1, PURPLE)):                          # two places, one the mirror image of the other, brought together
            v = 2.2 * float(np.interp(s * r / K, u, w)) * amp
            ax.plot([8 + s * r] * 2, [4.4, 4.4 + v], color=col, lw=8, alpha=0.9 * ca * bar, zorder=6, solid_capstyle='butt')
            glowdot(ax, 8 + s * r, 4.4 + v, col, ca * bar, ms=12, zorder=7)
        lk = ease((r - 1.2) / 0.8) * ca
        lab(ax, 8 - r, 4.4 - 0.42 * np.sign(float(np.interp(-r / K, u, w))), 'the wave', lk * by(t, c(10, 'change sign', 0.1)), GOLD, 28)
        lab(ax, 8 + r, 1.75, 'minus the wave', lk * by(t, c(10, 'when they trade', -0.1)), PURPLE, 28)
        lab(ax, 8.35, 4.95, 'zero', ca * by(t, c(10, "It's zero", -0.1), 0.4), WHITE, 36, ha='left')
    # the notes on the mirror, and what the lowest one hears at the first primes: its pair of roots at each, on the circle
    b = by(t, B.s(11) + 0.9, 0.8) * end
    if b > 0:
        dd = D()
        ys = [1.7, 2.7, 3.7, 4.55, 5.25, 6.2, 7.1]
        for j, y in enumerate(ys):
            glowdot(ax, 8.0, y, GOLD, b, ms=(14 if j == 0 else 9) + 2.0 * math.sin(4.0 * t + 1.3 * j), r=2, zorder=8)
        for j, (p, x, y) in enumerate(((2, 3.0, 6.2), (3, 13.0, 6.2), (5, 3.0, 2.7), (7, 13.0, 2.7))):
            f = b * by(t, c(11, 'hear the primes', -0.3) + 0.22 * j, 0.5)
            if f <= 0:
                continue
            th = math.acos(float(d['cn'][p - 1]) / 2)
            ax.plot([8.0, x], [ys[0], y], color=GOLD, lw=1.4, alpha=0.30 * f, zorder=3)
            R = 1.05
            z = np.linspace(0, 2 * math.pi, 90)
            ax.add_patch(mp.Circle((x, y), R, fc=BG, ec='none', alpha=f, zorder=3.5))
            glow(ax, x + R * np.cos(z), y + R * np.sin(z), YELLOW, 0.9 * f, lw=2.2, r=2, zorder=4)
            sw = by(t, c(11, 'hear the primes', -0.1) + 0.22 * j, 1.0)
            for sg, col in ((1, GOLD), (-1, BLUE)):
                e = R * cmath.exp(1j * sg * th * sw)
                ax.plot([x, x + e.real], [y, y + e.imag], color=col, lw=3.0, alpha=f, zorder=5, solid_capstyle='round')
                glowdot(ax, x + e.real, y + e.imag, col, f, ms=9, r=2, zorder=6)
            lab(ax, x + (1.6 if x < 8 else -1.6), y, str(p), f, WHITE, 38)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    if t > B.e(11) + 0.38:                                                 # the picture the next chapter opens on
        mirror(cam(fig, 8, 4.5, 9))
        return
    part_table(fig, t, B)
    part_pair(fig, t, B)
    part_quantum(fig, t, B)
    part_space(fig, t, B)
    part_wall(fig, t, B)
    ax = cam(fig, 8, 4.5, 9, zorder=20)
    heading(ax, TITLE, B.q(0, 0.6, 0.6) * (1 - B.q(1, 0.0, 0.8)))
