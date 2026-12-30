"""One tree: the end of the film. The question of the first part (six famous questions in one autumn: a coincidence?) is answered in one picture, the tree of the
opening, climbed down from the tips.

The stars of the sky fall into place as the lights at the tips. Down four branches come four changes, weighed on one beam; below them is one step, and the step is
the sky, zooming and turning either side of a mirror; four things the viewer has met land on that mirror, one yellow line; two branches are still open or
claimed; one has already borne fruit; then the camera draws back, as at the beginning, and the trunk lights from the root up. The viewer should come away
knowing what is theorem, what is likeness, what nobody has written, and why it was worth asking.

Claims (T = theorem of the tree, C = classical, N = computed here, S = schematic; each is a chapter's claim, and that chapter's docstring has the sources in full):
- six questions, one autumn -> p1_burst (dates there), p1_question. "Seemed to give way": the claim about fluids is claimed, and the voice keeps it so. Poincare's light
  is on the tree and is not one of the six
- the endings for zeros, sums, powers and ranks: a change at a few primes, weighed at every prime and at infinity, and the primes cannot win more than infinity pays
  -> p2_endings, beat 1: big picture 3.3, `total_drop_le` (Vendor/Whole/Dec12/OpenaiErh), `frey_szpiro_legs` (Dec14/AbsoluteShtuka), `flagMod_degChange` (Dec24/SpectralShtuka),
  `quotMod_degChange_eq_sum` (Dec20/BsdRank); for the zeros written at integers only (said there). The little pictures are the clips of p2_endings; the blocks on the beam -> S
- a change at one prime is a step; drawn: the square lattice, its sublattice at five and the lattice turned -> p3_object; T Vendor/Whole/Dec14/GaussianShtuka
- a step moves like the sky: on the state no step changes (light, p3_gap) it is a zoom, on a state inside the edge a turn -> T Vendor/Whole/Dec25/PenroseSky/Sky.lean vacuum_sky,
  ramanujan_iff_sky_turns, boost_sky. "Inside the edge" is a condition: for the billiard's notes it is open (p4_angles)
- the mirror at one half: the two exponents add to one, so the edge between zoom and turn is the exponent one half -> p3_quadratic (T Vendor/Whole/Nov16/LightCone.lean), p3_one
- the zeros are on it -> T RH.riemann_hypothesis. Drawn: the first ten zeros at their heights
- a cold hole's two horizons are both at one half -> T Vendor/Whole/Dec22/HartnollAdelic/HalfColdRung.lean:40 half_cold_rung_iff, :66 half_is_cold_rung (p4_flip): the size is chosen so that the two
  distances add to one, and then the inner one is at one half on every rung of p4_flip's ladder. Drawn by the distance alone
- a universe of radiation, curvature and dark energy that stands still has its pair of turning points together at one half -> T Vendor/Whole/Dec22/HartnollAdelic/ThermoHalf.lean:146 turok_cold_iff,
  Dec18/TurokCmHartnollMp/HartnollTurok.lean:187 einstein_static_bottom (p4_table; again the unit of size makes the pair add to one)
- a quantum universe, near its Bang and at one point of space, is a wave on the billiard table, and every note's pair is on the line -> T Dec21/BilliardBound/WaveDoor.lean:108 wave_on_half_line (p4_table).
  Drawn: the lowest note, Hejhal's numbers, from p4_table's data
- the strong force has a step of its own, one tick of time, and its gap is open where the twists are held tight -> p3_gap beats 5 and 9; LIVE_PROOF.md, Yang-Mills link 5. It is NOT said to be on the mirror
- water: the claimed collapse repeats smaller and turned -> claimed (Alpoege and Buckmaster, 20 November 2026), p1_fluids, p2_fluids; T for the symmetry alone, Dec25/HiggsTorus/HiggsTorus.lean TurnedPeriod.
  Drawn from its symmetry only
- average first: taken from the claimed proof about water into the gap of SU(2) on the lattice, from beta = 1/8 to 2/5, 3.2 times as far -> T Dec25/PatchGap/SlabSU2.lean:391 uniformGap_two_fifths against
  Dec25/SpectralWeight/SmallBoxTwo.lean:16; the credit: Dec25/PatchGap/PatchCriterion.lean, docstring; README. SU(2) is "the strong force's simplest cousin"; lattice, strong coupling, not the continuum
- "much of it is theorem", "a likeness", "one proof for all of it, nobody has written" -> p3_one beat 5; big picture 3.3 ("No single theorem has them all as instances"); README claim 6
- all animals share an ancestor -> C; the tree and its creatures are the drawing of p1_burst -> S. "May have a trunk": a claim, left as one
Written 27 December: new chapter; the tree of p3_one (taken out there) and the last two beats of p5_positive come here.
"""
from engine import cue as word_at
from kit import *
import clips
import p4_join as J
from sec.p1_burst import branches, draw_creature, TCOL, TIPS
from sec.p1_fluids import arms_rgb, grid
from sec.p2_endings import C as ENDINGS

TITLE = 'One tree'
BEATS = [
    ("We began with a tree, and an autumn when six famous questions seemed to give way together. Was that a coincidence?", 0.6),
    ("Climb down the branches. The zeros, the sums, the powers, the ranks: in each of those proofs, something is changed at a few primes, and weighed against "
     "infinity. And the primes never win more than infinity pays.", 0.6),
    ("Make that change at a single prime, and it's a step. And a step moves like the sky. The state we called light, it zooms. Every other state inside the "
     "edge, it turns. And between the two stands a mirror, at one half.", 0.7),
    ("That mirror kept coming back. The zeros can't leave it. A cold hole's horizons meet on it. A universe that stands still sits on it, and a quantum one has "
     "its notes pinned to it.", 0.9),
    ("The strong force has a step of its own, one tick of time, and whether its gap survives is still open. And water, if the claim stands, zooms and turns at "
     "once, all the way in.", 0.5),
    ("The tree has already borne something. An idea from the claimed proof about water, average first, went into the strong force's simplest cousin, and the "
     "range where its gap is proved more than tripled.", 0.5),
    ("So, is it one thing? Much of it is theorem. Some of it is a likeness, and we've said so each time. One proof for all of it, nobody has written. And why "
     "the primes should move like starlight, nobody knows.", 0.9),
    ("When life exploded, half a billion years ago, it looked like a dozen separate beginnings. It was one tree.", 1.5),
    ("This one may have a trunk too.", 3.4),
]
FORK, GROUND = (8.0, 2.52), 0.98
TIP = [(8.0 + 1.02 * x, 2.52 + 1.02 * y) for _, x, y, _ in TIPS]
NAME = ('Riemann', 'abc', 'Beal', 'ranks', 'Poincaré', 'Yang–Mills', 'fluids', None)
SPOT = ((1.0, 4.35), (1.75, 6.20), (4.25, 7.20), (7.0, 7.30))           # the four little pictures, beyond their tips
FORCE, WATER = (13.05, 6.8), (14.75, 4.10)                             # the two windows on the right
FIRST = 2.4                                                            # the note's hand: radians a second


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def label(ax, x, y, s, a, color=WHITE, size=24, ha='center', **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1.0, a), ha=ha, va='center', zorder=kw.pop('zorder', 12), **kw)


def prepare(work):
    clips.ensure(work, [c for c, *_ in ENDINGS[:4]])
    import sec.p4_table as table
    table.prepare(work)


@lru_cache(maxsize=1)
def note_data():
    return dict(np.load(data_path(workdir(), 'p4_table.npz')))


# ------------------------------------------------------------------------------------------------------------------------- the camera and the tree

def view(t, B):
    """What we look at: centre and height, in the tree's own units (the whole tree fills the frame at height nine)."""
    s = B.s
    return keyed(t, [(0.0, (8.0, 4.5, 9.0)), (s(1) - 0.3, (8.0, 4.5, 9.0)), (s(1) + 1.7, (5.55, 4.45, 7.7)), (s(2) - 0.3, (5.55, 4.45, 7.7)), (s(2) + 1.7, (8.0, 2.75, 3.6)),
                     (s(4) - 0.6, (8.0, 2.75, 3.6)), (s(4) + 1.1, (11.0, 4.65, 7.5)), (s(6) - 0.3, (11.0, 4.65, 7.5)), (s(6) + 1.6, (8.0, 4.5, 9.0)), (s(7) - 0.3, (8.0, 4.5, 9.0)),
                     (s(7) + 0.9, (8.0, 5.05, 7.9)), (cue(B, 7, 'It was one') - 0.2, (8.0, 5.05, 7.9)), (B.e(7) + 0.2, (8.0, 4.45, 9.0)), (B.e(8) + 1.0, (8.0, 4.35, 9.35))])


class View:
    """The page: the tree's units to the screen's."""

    def __init__(self, t, B):
        self.cx, self.cy, self.h = view(t, B)
        self.k = 9.0 / self.h

    def __call__(self, x, y):
        return 8.0 + (np.asarray(x) - self.cx) * self.k, 4.5 + (np.asarray(y) - self.cy) * self.k


@lru_cache(maxsize=None)
def wood():
    """The branches (from the fork outward) in the tree's units, and for each colour its strand of the trunk (from the fork down to its root)."""
    out = [(8.0 + 1.02 * x, 2.52 + 1.02 * y, st, i, trunk) for x, y, st, i, trunk in branches()]
    v = np.linspace(0, 1, 50)
    order = np.argsort([TIPS[i][1] for i in range(8)])
    strand = {}
    for n, i in enumerate(order):
        d = n - 3.5
        strand[int(i)] = (8.0 + 0.030 * d * np.sin(math.pi * np.minimum(1, 1.4 * v)) + 0.20 * d * v ** 5, lerp(2.52, GROUND, v))
    return out, strand


def tree(ax, V, inner=1.0, outer=1.0, twigs=1.0, a=1.0, dim=None, col=None):
    """The branches, drawn from the tips inward: `outer` is how much of each is there from its tip, `inner` stands for the rest down to the fork."""
    if a <= 0:
        return
    for x, y, st, i, trunk in wood()[0]:
        al = a * (1.0 if dim is None else dim[i])
        if al <= 0.01:
            continue
        c = TCOL[i] if col is None else col[i]
        if trunk:
            q = 0.22 * outer + 0.78 * inner
            if q <= 0.01:
                continue
            x, y = partial(x[::-1], y[::-1], q)
            X, Y = V(x, y)
            ax.plot(X, Y, color=c, lw=3.2, alpha=0.88 * al, solid_capstyle='round', zorder=2)
        elif twigs > 0:
            q = ease((twigs * 1.6 - 0.6 * (1 - st)) / 1.0) * (1.0 if st > 0.72 else ease((inner - 0.4) / 0.4))
            if q > 0.01:
                x, y = partial(x, y, q)
                X, Y = V(x, y)
                ax.plot(X, Y, color=c, lw=1.3, alpha=0.42 * al, solid_capstyle='round', zorder=1.9)


def trunk(ax, V, p, a, col=None, lw=3.0, ls='-'):
    """The strands below the fork, grown from the fork down (p from 0 to 1)."""
    if a <= 0 or p <= 0.01:
        return
    for i, (x, y) in wood()[1].items():
        x, y = partial(x, y, p)
        X, Y = V(x, y)
        ax.plot(X, Y, color=TCOL[i] if col is None else col, lw=lw, alpha=0.88 * a, solid_capstyle='round', ls=ls, zorder=2)


def main(i):
    return next((x, y) for x, y, st, k, tr in wood()[0] if tr and k == i)


def runner(ax, V, i, g, col, a=1.0, down=True, lw=5):
    """A light on its way along branch i: g from 0 to 1, from the tip to the fork (or up)."""
    if a <= 0 or not 0 < g < 1.12:
        return
    x, y = main(i)
    if down:
        x, y = x[::-1], y[::-1]
    x, y = partial(x, y, min(1.0, g))
    X, Y = V(x[-9:], y[-9:])
    glow(ax, X, Y, mix(col, WHITE, 0.5), a * (1 - ease((g - 1.0) / 0.12)), lw=lw, r=2, zorder=4)


def tips(ax, V, a, names=0.0, flare=None, only=None, ms=13):
    """The lights at the tips, and the names of the questions."""
    for i, (x, y) in enumerate(TIP):
        al = a * (1.0 if only is None else only[i])
        X, Y = V(x, y)
        f = 0.0 if flare is None else flare[i]
        if i == 6:                                           # claimed: an open ring
            if al > 0:
                ax.add_patch(mp.Circle((float(X), float(Y)), 0.15 + 0.05 * f, fc=BG, ec=TCOL[i], lw=3 + 2 * f, alpha=al, zorder=6))
        else:
            glowdot(ax, float(X), float(Y), mix(TCOL[i], WHITE, 0.35 + 0.5 * f), al, ms=ms * (1 + 0.8 * f), r=3, zorder=6)
        n = names if np.isscalar(names) else names[i]
        if NAME[i] and n > 0:
            ha = 'right' if i == 0 else 'left' if i in (5, 6) else 'center'
            dx, dy = {'right': (-0.30, 0.0), 'left': (0.32, 0.0), 'center': (0.0, 0.46)}[ha]
            label(ax, float(X) + dx, float(Y) + dy, NAME[i], a * n, RED if i == 6 else WHITE, 24, ha=ha)
            if i == 6:
                label(ax, float(X) + dx, float(Y) + dy - 0.42, 'claimed', a * n, RED, 22, ha=ha)


# ------------------------------------------------------------------------------------------------------------------------------ the scenes

def fall(ax, t, B, V):
    """Beat 0: the sky lets go of its stars; they fall into place at the ends of the branches, eight of them at the tips."""
    if t < 1.15:
        J.sky(ax)
        return
    tb, ts = cue(B, 0, 'with a tree'), cue(B, 0, 'six famous')
    if t > ts + 1.5:
        return
    th, ph, m = J.stars()
    x, y, z = J.on_sky(th, ph)
    ax.add_patch(mp.Circle((J.CX, J.CY), 3.3, fc='#0f1522', ec=DIM, lw=1.8, alpha=1 - at(t, 1.2, 0.9), zorder=1))
    px, py, _ = J.on_sky(0, 0)
    ax.plot([px], [py], 'o', ms=6, color=GOLD, alpha=1 - at(t, 1.2, 0.6), mec='none', zorder=4)
    ends = [(X[-1], Y[-1], i) for X, Y, st, i, tr in wood()[0] if not tr]
    big = np.argsort(-(m + (z > 0)))[:8]                       # the eight brightest in front go to the tips
    big = big[np.argsort(x[big])]
    tip = np.argsort([p[0] for p in TIP])
    goal = {int(s): (TIP[int(i)][0], TIP[int(i)][1], int(i)) for s, i in zip(big, tip)}
    n = len(m)
    late = (np.arange(n) * 0.618) % 1.0
    u = np.array([ease((t - 1.35 - 1.3 * l) / 1.25) for l in late])
    G = np.array([goal.get(k, ends[(7 * k) % len(ends)]) for k in range(n)], float)
    gx, gy = V(G[:, 0], G[:, 1])
    X = lerp(x, gx, u) + 0.35 * np.sin(math.pi * u) * np.cos(9 * late)
    Y = lerp(y, gy, u) + 0.55 * np.sin(math.pi * u)
    c = np.ones((n, 4))
    col = np.array([rgb(TCOL[int(i)]) for i in G[:, 2]])
    c[:, :3] = 1 + (col - 1) * (0.6 * u)[:, None]
    isbig = np.isin(np.arange(n), big)
    gone = np.where(isbig, 1 - at(t, ts + 0.6, 0.6), 1 - np.array([ease((t - 3.2 - 1.3 * l) / 1.0) for l in late]))
    c[:, 3] = np.where(z > 0, 0.95, 0.22 + 0.4 * u) * gone
    ax.scatter(X, Y, s=(4 + 46 * m) * (1 - 0.45 * u * ~isbig), c=c, lw=0, zorder=3)


FELL = (5, 0, 6, 1, 2, 3)                                    # the six, in the order in which they gave way


def begin(ax, t, B, V):
    """Beat 0, the tree in outline, and the six that gave way."""
    s1 = B.s(1)
    tb, ts, tg, tw = cue(B, 0, 'with a tree'), cue(B, 0, 'six famous'), cue(B, 0, 'seemed to'), cue(B, 0, 'Was that')
    if t < 1.6 or t > cue(B, 1, 'The zeros') + 0.8:
        return
    hit = [0.0] * 8
    said = [0.0] * 8
    for n, i in enumerate(FELL):
        w = t - (tg - 0.35 + 0.17 * n)
        hit[i] = math.exp(-((w - 0.2) / 0.22) ** 2)
        said[i] = at(t, tg - 0.35 + 0.17 * n, 0.5)
    ask = at(t, tw - 0.1, 0.5) * (1 - at(t, s1, 0.8))
    for i in FELL:                                           # do they belong together?
        hit[i] = max(hit[i], ask * (0.35 + 0.35 * math.sin(5 * t + 0.9 * i)))
    out = 1 - at(t, cue(B, 1, 'The zeros') - 0.2, 0.7)
    outer = at(t, tb + 0.8, 1.4)
    tree(ax, V, inner=at(t, cue(B, 1, 'Climb') - 0.05, 1.6), outer=outer, twigs=at(t, tb + 1.2, 1.4), a=out)
    tips(ax, V, at(t, tb + 0.5, 0.8) * out, names=[q * out for q in said], flare=hit)


def four(ax, t, B, V):
    """Beat 1: four branches, each with the picture its proof ends on; what each changes is dropped on one side of a beam, and infinity stands on the other."""
    s1, s2 = B.s(1), B.s(2)
    cz = [cue(B, 1, w) for w in ('The zeros', 'the sums', 'the powers', 'the ranks')]
    t0 = cz[0] - 0.2
    if t < t0 or t > s2 + 1.4:
        return
    leave = at(t, s2 - 0.2, 0.9)
    a = at(t, t0, 0.7) * (1 - leave)
    ch, few, we, inf, win, pays = (cue(B, 1, w) for w in ('something is', 'at a few', 'and weighed', 'infinity. And', 'never win', 'than infinity'))
    lit = [at(t, cz[i] - 0.1, 0.5) if i < 4 else 0.0 for i in range(8)]
    tree(ax, V, a=at(t, t0, 0.7) * (1 - at(t, s2 + 0.5, 0.8)), dim=[lerp(0.32, 1.0, q) for q in lit])
    for i in range(4):
        spec, name, col, _ = ENDINGS[i]
        q = at(t, cz[i] - 0.15, 0.6) * (1 - leave)
        if q <= 0.01:
            continue
        x, y = V(*SPOT[i])
        w = 2.25 * V.k
        clips.tile(ax, clips.clip(*spec), t + 0.9 * i, float(x), float(y) + 0.25 * (1 - q), w, q, border=mix(BG, TCOL[i], 0.85), zorder=7)
        label(ax, float(x), float(y) - w * 9 / 32 - 0.27, name, q, TCOL[i], 26)
        for n in range(3):                                   # what it changes runs down the branch
            runner(ax, V, i, (t - ch + 0.35 - 0.12 * i - 1.5 * n) / 1.15, TCOL[i], 1 - leave)
    # the beam at the fork
    b = at(t, ch - 0.7, 0.7) * (1 - at(t, s2 + 0.1, 0.7))
    if b <= 0:
        return
    k = V.k
    px, py = (float(v) for v in V(8.0, 1.95))
    drop = [ease((t - (ch + 0.80 + 0.12 * i)) / 0.35) for i in range(4)]
    H = (0.26, 0.22, 0.30, 0.20)
    left = sum(h * d for h, d in zip(H, drop))
    full = sum(H)
    pay = full * at(t, inf - 0.35, 0.8)
    push = 0.10 * sum(math.exp(-((t - (win + 0.55 * n)) / 0.17) ** 2) for n in range(3))          # they push again, and do not win
    tilt = 0.19 * (left - pay) + push
    L = 1.75 * k
    c, s = math.cos(tilt), math.sin(tilt)
    ax.add_patch(mp.Polygon([(px - 0.30, py - 0.62), (px + 0.30, py - 0.62), (px, py)], closed=True, color=GREY, alpha=b, zorder=4))
    ax.plot([px - L * c, px + L * c], [py - L * s, py + L * s], color=WHITE, lw=4, alpha=b, solid_capstyle='round', zorder=5)
    for side in (-1, 1):
        bx, by = px + side * 0.78 * L * c, py + side * 0.78 * L * s
        y = by + 0.03
        if side < 0:
            for i in range(4):
                h = 1.05 * H[i] * k
                yy = y + (1 - drop[i]) * 0.9
                ax.add_patch(mp.Rectangle((bx - 0.34, yy), 0.68, h * 0.94, color=TCOL[i], alpha=0.95 * b * drop[i], lw=0, zorder=5))
                y += h * drop[i]
        elif pay > 0.01:
            ax.add_patch(mp.Rectangle((bx - 0.34, y), 0.68, 1.05 * pay * k, color=YELLOW, alpha=0.95 * b, lw=0, zorder=5))
    label(ax, px - 0.78 * L - 0.15, py - 0.62, 'a few primes', b * at(t, few - 0.2, 0.5), WHITE, 24)
    label(ax, px + 0.78 * L, py - 0.58, r'$\infty$', b * at(t, inf - 0.35, 0.5), YELLOW, 38)
    label(ax, 0.6, 0.95, 'the blocks are schematic', b * at(t, ch, 0.6), GREY, 20, ha='left')


def lattice(ax, x, y, s, turn, gold, blue, a, R):
    """The square lattice, its points divisible by two plus i in gold, and the lattice turned onto them, in blue."""
    g = np.array([(i, j) for i in range(-9, 10) for j in range(-9, 10)], float)
    ing = (2 * g[:, 0] + g[:, 1]) % 5 == 0
    k = np.hypot(*g.T) * s <= R - 0.12
    ax.plot(x + s * g[k, 0], y + s * g[k, 1], 'o', color=GREY, ms=6, alpha=0.9 * a * (1 - 0.65 * gold), mec='none', zorder=4)
    f = turn * math.atan2(4, 3)
    c, d = math.cos(f), math.sin(f)
    p, q = c * g[:, 0] - d * g[:, 1], d * g[:, 0] + c * g[:, 1]
    k2 = np.hypot(p, q) * s <= R - 0.12
    if blue > 0:
        ax.plot(x + s * p[k2], y + s * q[k2], 'o', color=BLUE, ms=7, alpha=a * blue, mec='none', zorder=4.1)
    if gold > 0:
        m = k & ing
        for r, al in ((2.3, 0.14), (1.6, 0.2), (1.0, 1.0)):
            ax.plot(x + s * g[m, 0], y + s * g[m, 1], 'o', color=GOLD, ms=10 * r, alpha=al * a * gold, mec='none', zorder=4.2)


def the_line(ax, t, B):
    """The mirror of beat 2: the edge between zoom and turn. In beat 3 it is all that is left, and everything comes to it."""
    s3, s4 = B.s(3), B.s(4)
    tb = cue(B, 2, 'And between')
    m = at(t, tb - 0.1, 0.7) * (1 - at(t, s4 - 0.45, 0.6))
    if m <= 0:
        return
    long = at(t, s3 - 0.1, 0.9)
    y0, y1 = lerp(J.CY - 3.75 * at(t, tb - 0.1, 0.7), 0.9, long), lerp(J.CY + 3.75 * at(t, tb - 0.1, 0.7), 8.1, long)
    glow(ax, [8.0, 8.0], [y0, y1], YELLOW, m, lw=3.4, r=3, zorder=6)
    label(ax, 8.42, 8.32, '½', at(t, cue(B, 2, 'at one half') - 0.1, 0.4) * m, WHITE, 36)


def step_scene(ax, t, B, V):
    """Beat 2: where the branches meet there is one step; the step is the sky, and the sky has two ways to move, with a mirror between them."""
    s2, s3, s4 = B.s(2), B.s(3), B.s(4)
    if t < s2 - 0.2 or t > s4 + 1.3:
        return
    t1, tp, tk, tz, te, tu, tb = (cue(B, 2, w) for w in ('Make that', 'a single', 'And a step', 'it zooms', 'Every other', 'it turns', 'And between'))
    gone = at(t, s3 + 0.1, 0.9)                              # the ball fades behind the line, and comes back small at the fork
    back = at(t, s4 - 0.35, 1.0)
    fx, fy = (float(v) for v in V(*FORK))
    grow = at(t, s2 + 0.2, 1.7)
    R = lerp(lerp(0.25, 3.3, grow), 0.62, back)
    cx, cy = lerp(lerp(fx, J.CX, grow), fx, back), lerp(lerp(fy, J.CY, grow), fy, back)
    a = at(t, s2, 0.5) * lerp(lerp(1.0, 0.0, gone), 1.0, back)
    if t < s4 + 1.3 and t > s2 + 0.6:                        # the branches run into it
        tree(ax, V, a=0.55 * at(t, s2 + 0.6, 0.8) * (1 - at(t, s3 - 0.2, 0.7)), twigs=0)
    if a <= 0.01:
        return
    sky = at(t, tk + 0.1, 0.8)
    ax.add_patch(mp.Circle((cx, cy), R, fc='#0f1522', ec=DIM, lw=1.8, alpha=a, zorder=3))
    if sky < 1:
        lattice(ax, cx, cy, 0.62 * R / 3.3, at(t, tp + 0.75, 1.2), at(t, tp - 0.1, 0.6), at(t, tp + 0.55, 0.4), a * (1 - sky) * at(t, s2 + 0.3, 0.6), R)
        label(ax, 13.3, 4.75, 'one prime', a * at(t, tp - 0.1, 0.5) * (1 - sky), GOLD, 28)
        label(ax, 13.3, 4.05, 'one step', a * at(t, cue(B, 2, "it's a step") - 0.1, 0.5) * (1 - sky), BLUE, 28)
    if sky > 0:
        ball(ax, t, cx, cy, R, a * sky, tz, tu, tb)
    label(ax, 2.75, 5.6, 'light', a * at(t, cue(B, 2, 'The state we') + 0.2, 0.5) * (1 - gone), GOLD, 30)
    label(ax, 2.75, 4.9, 'zoom', a * at(t, tz - 0.1, 0.4) * (1 - gone), GOLD, 26)
    label(ax, 13.25, 5.6, 'inside the edge', a * at(t, te + 0.4, 0.5) * (1 - gone), YELLOW, 30)
    label(ax, 13.25, 4.9, 'turn', a * at(t, tu - 0.1, 0.4) * (1 - gone), YELLOW, 26)


def ball(ax, t, cx, cy, R, a, tz, tu, tb):
    """The sky as a ball: it zooms, then it turns; then each on its own side of the mirror."""
    th, ph, m = J.stars()
    zoom = 0.95 * math.sin(min(math.pi, 1.55 * max(0.0, t - tz + 0.15)))
    w = 0.85 * max(0.0, t - tu + 0.1)
    half = at(t, tb - 0.15, 0.8)
    px, py, _ = J.on_sky(0, 0, cx, cy, R)
    ax.plot([px], [py], 'o', ms=6 if R > 1 else 3, color=GOLD, alpha=a, mec='none', zorder=5)
    s = (4 + 46 * m) * (R / 3.3) ** 1.2
    if half <= 0:
        T, P = J.at_pole(th, ph, zoom, w)
        x, y, z = J.on_sky(T, P, cx, cy, R)
        c = np.ones((len(m), 4))
        c[:, 3] = np.where(z > 0, 0.95, 0.22) * a
        ax.scatter(x, y, s=s, c=c, lw=0, zorder=4)
        return
    u = t - tb + 0.15
    w0 = 0.85 * (tb - 0.05 - tu)
    lt = np.log(np.tan(th / 2)) + zoom
    zz = (lt + 3.5 - 0.55 * u) % 7.0 - 3.5                    # zooming for ever: the stars that reach the pole come in again at the other
    for side, T, P, T0, P0, col in ((-1, 2 * np.arctan(np.exp(zz)), ph + w0, 2 * np.arctan(np.exp(zz + 0.24)), ph + w0, GOLD), (1, th, ph + w, th, ph + w - 0.32, YELLOW)):
        x, y, d = J.on_sky(T, P, cx, cy, R)
        x0, y0, _ = J.on_sky(T0, P0, cx, cy, R)
        ok = (side * (x - cx) > 0.02 * R) & (side * (x0 - cx) > 0.02 * R) & (d > 0)
        c = np.column_stack([np.tile(rgb(col), (int(ok.sum()), 1)), np.full(int(ok.sum()), 0.75 * a * half)])
        ax.add_collection(LineCollection(np.stack([np.column_stack([x0, y0]), np.column_stack([x, y])], 1)[ok], colors=c, linewidths=2.0 if R > 1 else 0.9, zorder=3.8, capstyle='round'))
        for on, al in ((d > 0, 0.95), (d <= 0, 0.22 * (1 - half))):
            k = (side * (x - cx) > 0.02 * R) & on
            if al > 0.01:
                ax.scatter(x[k], y[k], s=s[k], color=WHITE, alpha=al * a, lw=0, zorder=4)


GAMMA = (14.1347, 21.0220, 25.0109, 30.4249, 32.9351, 37.5862, 40.9187, 43.3271, 48.0052, 49.7738)          # the first ten zeros


def land(ax, x, y, t, t0, col=YELLOW):
    """The moment something reaches the line."""
    u = (t - t0) / 0.8
    if 0 < u < 1:
        ax.add_patch(mp.Circle((x, y), 0.15 + 0.75 * ease_out(u), fill=False, ec=col, lw=4 * (1 - u), alpha=1 - u, zorder=9))


def mirror_scene(ax, t, B):
    """Beat 3: four things the film has met, each brought to the one yellow line."""
    s3, s4 = B.s(3), B.s(4)
    if t < s3 - 0.1 or t > s4 + 0.6:
        return
    a = 1 - at(t, s4 - 0.45, 0.7)
    tz, tl, th, tm, tu, tsit, tq, tn, tp = (cue(B, 3, w) for w in ('The zeros', 'leave it', 'A cold', 'horizons meet', 'A universe', 'sits on it', 'and a quantum', 'its notes', 'pinned'))
    # the zeros, in pairs either side, come in; pushed, they come back
    g = a * at(t, tz - 0.35, 0.5)
    if g > 0:
        for n, h in enumerate(GAMMA):
            y = 6.05 + 1.95 * (h - 14) / 36
            come = ease((t - tz + 0.25 - 0.03 * n) / 0.8)
            u = t - tl + 0.15
            d = 1.5 * (1 - come) + (0.42 * math.sin(math.pi * min(1.0, u / 0.7)) * (1 if n % 3 == 1 else 0.35) if 0 < u < 0.7 else 0.0)
            for sg in (1, -1):
                glowdot(ax, 8.0 + sg * d, y, WHITE, g, ms=9, r=2, zorder=8)
        for n in (0, 4, 9):
            land(ax, 8.0, 6.05 + 1.95 * (GAMMA[n] - 14) / 36, t, tz + 0.55 + 0.03 * n)
        label(ax, 8.6, 7.05, 'the zeros', g * at(t, tz + 0.2, 0.5), WHITE, 28, ha='left')
    # the hole: both horizons by their distance from its middle; the line is the distance one half
    g = a * at(t, th - 0.3, 0.6)
    if g > 0:
        x0, y, R = 6.75, 4.55, 1.25
        r = lerp(0.98, 0.5, at(t, th + 0.1, tm + 0.35 - th)) / 0.5 * R
        f = np.linspace(0, 2 * math.pi, 160)
        ax.add_patch(mp.Circle((x0, y), r, fc='#07080c', ec='none', alpha=g, zorder=4))
        glow(ax, x0 + r * np.cos(f), y + r * np.sin(f), GOLD, g, lw=3.6, r=2, zorder=5)
        glow(ax, x0 + (R - 0.05) * np.cos(f), y + (R - 0.05) * np.sin(f), BLUE, g, lw=3.2, r=2, zorder=5.2)
        for j in range(3):
            q = np.linspace(0, 0.8, 20) + 1.5 * t + 2 * math.pi * j / 3
            ax.plot(x0 + 0.62 * R * np.cos(q), y + 0.62 * R * np.sin(q), color=PURPLE, lw=2.4, alpha=0.8 * g, zorder=5)
        land(ax, 8.0, y, t, tm + 0.35)
        glowdot(ax, 8.0, y, GOLD, g * at(t, tm + 0.3, 0.3), ms=14, r=3, zorder=8)
        label(ax, 5.2, y, 'a cold hole', g * at(t, th, 0.5), WHITE, 28, ha='right')
    # the universe that stands still: its pair of turning points comes together on the line, and its size stops changing
    g = a * at(t, tu - 0.3, 0.6)
    if g > 0:
        y = 3.05
        c = at(t, tu + 0.2, tsit - tu + 0.1)
        e = 0.95 * (1 - c)
        r = 0.86 * (1 + 0.16 * (1 - c) * math.sin(5.0 * (t - tu)))
        cosmos(ax, 8.0 + r + 0.05, y, r, g, yaw=0.3 + 0.15 * t)
        for sg, col in ((1, GOLD), (-1, BLUE)):
            glowdot(ax, 8.0, y + sg * e, col, g, ms=14, r=3, zorder=8.5 + 0.1 * sg)
        land(ax, 8.0, y, t, tsit + 0.25)
        label(ax, 10.15, y, 'a universe standing still', g * at(t, tu + 0.1, 0.5), WHITE, 28, ha='left')
    # the note: a wave of the billiard table, and its pair, pinned to the line
    g = a * at(t, tq - 0.3, 0.6)
    if g > 0:
        drum(ax, math.cos(FIRST * t), g, 5.0, 1.72, 2.35)
        c = at(t, tn - 0.25, 0.8)
        for sg, col in ((1, GOLD), (-1, BLUE)):
            x, y = lerp(6.6, 8.0, c), 1.60 + 0.52 * sg
            glowdot(ax, x, y, col, g * at(t, tn - 0.3, 0.3), ms=14, r=3, zorder=8)
            land(ax, 8.0, y, t, tn + 0.45, col)
            k = at(t, tp - 0.05, 0.25)                       # the pins
            if k > 0:
                ax.plot([8.0 + lerp(0.9, 0.0, k), 8.0 + lerp(1.45, 0.55, k)], [y, y], color=WHITE, lw=4, alpha=g * k, zorder=8.6, solid_capstyle='round')
        label(ax, 8.85, 1.60, "a quantum universe's notes", g * at(t, tq + 0.1, 0.5), WHITE, 28, ha='left')
    label(ax, 0.6, 8.32, 'each pair measured so that it adds up to one', a * at(t, th + 0.3, 0.6), GREY, 22, ha='left')


@lru_cache(maxsize=1)
def galaxies():
    g = np.random.default_rng(5)
    n = 90
    th, ph = np.arccos(g.uniform(-1, 1, n)), g.uniform(0, 2 * math.pi, n)
    return np.column_stack([np.sin(th) * np.cos(ph), np.cos(th), np.sin(th) * np.sin(ph)]), g.uniform(5, 26, n)


def cosmos(ax, x, y, r, a, yaw):
    """The small round universe of p4_flip, with its galaxies."""
    P, m = galaxies()
    q = P @ rot3(yaw, 0.35).T
    ax.add_patch(mp.Circle((x, y), r, fc='#15203a', ec=GOLD, lw=3, alpha=a, zorder=7))
    c = np.ones((len(m), 4))
    c[:, 3] = np.where(q[:, 2] > 0, 0.95, 0.3) * a
    ax.scatter(x + 0.93 * r * q[:, 0], y + 0.93 * r * q[:, 1], s=m, c=c, lw=0, zorder=7.2)


def drum(ax, c, a, x, y, sc):
    """The billiard table lying down with its lowest note over it (p4_table's data and colours)."""
    from sec.p3_billiard import WAVE
    d = note_data()
    one = d['grid'][0] / np.abs(d['grid'][0]).max() * c
    mid = 0.25 * (one[:-1, :-1] + one[1:, 1:] + one[:-1, 1:] + one[1:, :-1])
    col = WAVE(np.clip(0.5 + 0.5 * np.sign(mid) * np.abs(mid) ** 0.75, 0, 1))[..., :3]
    S = Scene3(rot3(0.16, -0.98) @ np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 1.0]]), x, y, sc)
    S.surface(d['DX'] - 0.25, d['DY'] - 1.62, 0.36 * one, GOLD, colors=col, ambient=0.55, spec=0.25)
    S.draw(ax, a=a, zorder=4)
    n = 50
    ys, yh, xs = np.geomspace(1.0, 2.45, n), np.geomspace(math.sqrt(3) / 2, 2.45, n), np.linspace(0, 0.5, 24)
    for x_, y_ in ((np.zeros(n), ys), (np.full(n, 0.5), yh), (xs, np.sqrt(1 - xs ** 2))):
        q = S.project(np.stack([x_ - 0.25, y_ - 1.62, np.zeros_like(x_)], -1))
        ax.plot(q[:, 0], q[:, 1], color='#dfe7f5', lw=2.2, alpha=a, zorder=5)


def window(ax, x, y, r, a, col, dashed=True, t=0.0):
    ax.add_patch(mp.Circle((x, y), r, fc='#10131c', ec='none', alpha=a, zorder=6))
    ax.add_patch(mp.Circle((x, y), r, fill=False, ec=col, lw=3, ls=(-9 * t, (5, 3)) if dashed else '-', alpha=a, zorder=8))


def two_open(ax, t, B, V):
    """Beats 4 and 5: the branch of the strong force and the branch of water; and what one gave the other."""
    s4, s5, s6 = B.s(4), B.s(5), B.s(6)
    if t < s4 - 0.1 or t > s6 + 1.2:
        return
    tk, tg, to, tw, tc, tz = (cue(B, 4, w) for w in ('one tick', 'whether its gap', 'still open', 'And water', 'if the claim', 'zooms and'))
    ti, ta, ts, tr, tp = (cue(B, 5, w) for w in ('An idea', 'average first', 'went into', 'and the range', 'more than'))
    a = at(t, s4 + 0.2, 0.8) * (1 - at(t, s6 - 0.2, 0.7))
    dim = [0.30] * 5 + [1.0, lerp(0.35, 1.0, at(t, tw - 0.2, 0.6)), 0.30]
    whole = at(t, s6 - 0.2, 1.0)
    tree(ax, V, a=at(t, s4, 0.8) * (1 - whole), dim=dim)
    r = 1.17 * V.k
    # the strong force: one tick after another, the pattern over the even state dies; how far apart the two levels stay is what is asked
    x, y = (float(v) for v in V(*FORCE))
    f = a * at(t, s4 + 0.4, 0.6)
    if f > 0:
        window(ax, x, y, r, f, RED, t=t)
        T = max(0.0, t - tk + 0.3)
        n = int(T / 0.55) % 6
        u = np.linspace(-1, 1, 90)
        amp = 0.30 * 0.62 ** (n + ease(((T / 0.55) % 1.0) / 0.35) - 1) if T > 0 else 0.30
        glow(ax, x + 1.0 * u, 0 * u + y - 0.60, GREEN, f, lw=4, r=2, zorder=7)
        glow(ax, x + 1.0 * u, y + 0.32 + amp * np.sin(9 * u) * np.cos(math.pi * u / 2), GOLD, f, lw=3.2, r=2, zorder=7)
        for k in range(6):                                   # the ticks
            on = T > 0 and k <= n
            ax.plot([x - 0.45 + 0.18 * k] * 2, [y - 1.02, y - 0.86], color=YELLOW if on else DIM, lw=3, alpha=f, zorder=7)
        g = at(t, tg - 0.1, 0.5)
        if g > 0:
            ax.annotate('', (x + 0.62, y + 0.20), (x + 0.62, y - 0.52), arrowprops=dict(arrowstyle='<->', color=WHITE, lw=2.6, alpha=f * g, shrinkA=0, shrinkB=0), zorder=7.5)
        label(ax, x - r - 0.25, y + 0.35, 'the strong force', f, WHITE, 26, ha='right', bbox=dict(boxstyle='round,pad=0.12', fc=BG, ec='none', alpha=0.75 * f))
        label(ax, x - r - 0.25, y - 0.20, 'its gap: open', f * at(t, to - 0.3, 0.5) * (1 - at(t, tr - 0.6, 0.4)), RED, 26, ha='right', bbox=dict(boxstyle='round,pad=0.12', fc=BG, ec='none', alpha=0.75 * f * at(t, to - 0.3, 0.5) * (1 - at(t, tr - 0.6, 0.4))))
    # water: the claimed collapse, smaller at every beat and turned
    xw, yw = (float(v) for v in V(*WATER))
    w = a * at(t, tw - 0.3, 0.7)
    if w > 0:
        X, Y = grid(300, 300, -5.0, 5.0, -5.0, 5.0)
        run = max(0.0, t - tz + 0.4)
        tau = 2.0 ** -min(9.0, 0.95 * run) if t < s5 + 0.4 else 2.0 ** -((0.95 * (t - s5 - 0.4)) % 6.0)
        im = arms_rgb(X, Y, tau, r0=5.0, px=0.034)
        al = np.clip((4.9 - np.hypot(X, Y)) / 0.4, 0, 1)[..., None] * w * (1.0 if t < s5 + 0.2 else lerp(1.0, 0.75, at(t, s5 + 0.2, 0.5)))
        window(ax, xw, yw, r, w, RED, t=t)
        ax.imshow(np.concatenate([im, al], axis=2), extent=(xw - r, xw + r, yw - r, yw + r), origin='lower', zorder=7, interpolation='bilinear', aspect='auto')
        ax.set_xlim(0, 16)
        ax.set_ylim(0, 9)
        label(ax, xw, yw - r - 0.38, 'water: claimed', w, RED, 26)
    # average first: down one branch and up the other
    if t > ti - 0.2:
        q = (t - ti - 0.1) / max(1.0, ts + 0.3 - ti)           # down
        p = (t - ts - 0.2) / 1.2                              # and up
        carry = None
        if 0 < q <= 1:
            X_, Y_ = main(6)
            xx, yy = partial(X_[::-1], Y_[::-1], q)
            carry = V(xx[-1], yy[-1])
        elif q > 1 and p < 1:
            X_, Y_ = main(5)
            xx, yy = partial(X_, Y_, max(0.0, p)) if p > 0 else (X_[:1], Y_[:1])
            carry = V(xx[-1], yy[-1])
        if carry is not None:
            cx, cy = (float(v) for v in carry)
            glowdot(ax, cx, cy, YELLOW, a * min(1.0, 6 * max(q, 0.0)), ms=17, r=4, zorder=9)
            label(ax, cx - 0.35, cy - 0.55 if q < 1 else cy + 0.1, 'average first', a * at(t, ta - 0.2, 0.4), YELLOW, 28, ha='right')
        fr = a * at(t, tr - 0.35, 0.6)
        if fr > 0:                                           # the range: an eighth, then two fifths, on one scale
            tx, ty = (float(v) for v in V(*TIP[5]))
            glowdot(ax, tx, ty, GOLD, fr, ms=24 + 3 * math.sin(4 * t), r=4, zorder=8.5)
            x0, y0, k = 1.3, 6.35, 12.5
            g = at(t, tp - 0.15, 1.1)
            ax.plot([x0, x0 + 0.46 * k], [y0, y0], color=DIM, lw=2, alpha=fr, zorder=6)
            ax.add_patch(mp.Rectangle((x0, y0 + 0.05), 0.4 * k * g, 0.42, color=GREEN, alpha=0.45 * fr, lw=0, zorder=6))
            ax.add_patch(mp.Rectangle((x0, y0 + 0.05), 0.125 * k, 0.42, color=GREEN, alpha=0.95 * fr, lw=0, zorder=6.2))
            label(ax, x0, y0 + 0.85, 'where the gap is proved', fr, GREEN, 26, ha='left', bbox=dict(boxstyle='round,pad=0.12', fc=BG, ec='none', alpha=0.75 * fr))
            label(ax, x0, y0 - 0.38, 'the simplest cousin, on a grid', fr, GREY, 22, ha='left', bbox=dict(boxstyle='round,pad=0.12', fc=BG, ec='none', alpha=0.75 * fr))
            label(ax, x0 + 0.125 * k / 2, y0 + 0.26, 'before', fr, BG, 22, zorder=13)
            label(ax, x0 + (0.125 + 0.1375) * k, y0 + 0.26, 'averaged first', fr * at(t, tp + 0.6, 0.4), WHITE, 22, zorder=13)


@lru_cache(maxsize=1)
def night_stars(n=700):
    g = np.random.default_rng(26)
    return 11.5 * np.sqrt(g.uniform(0.0, 1, n)), g.uniform(0, 2 * math.pi, n), g.uniform(0.15, 1.0, n) ** 3


def night(ax, t, t0, a, c):
    """The stars, turning about the fork, and the primes among them."""
    if a <= 0:
        return
    r, f, m = night_stars()
    tail = 0.10 + 0.03 * max(0.0, t - t0)
    f = f + 0.10 * (t - t0)
    u = np.linspace(0, 1, 9)[None]
    ang = f[:, None] - tail * (1 - u)
    X, Y = c[0] + r[:, None] * np.cos(ang), c[1] + r[:, None] * np.sin(ang)
    ok = (Y[:, -1] > 0.4) & (Y[:, -1] < 9.3) & (np.abs(X[:, -1] - 8) < 8.4)
    k = int(ok.sum())
    ax.add_collection(LineCollection(np.stack([X, Y], -1)[ok], colors=np.column_stack([np.tile(rgb('#cfd8ea'), (k, 1)), a * (0.10 + 0.35 * m[ok])]), linewidths=0.8 + 1.4 * m[ok], zorder=1))
    ax.scatter(X[ok, -1], Y[ok, -1], s=2 + 30 * m[ok], c=np.column_stack([np.ones((k, 3)), a * (0.3 + 0.6 * m[ok])]), lw=0, zorder=1.1)
    for n, p in enumerate((2, 3, 5, 7, 11, 13, 17, 19)):
        q = math.radians(18 + 19.0 * n) + 0.10 * (t - t0)
        R = (6.9, 5.9, 6.3, 5.6, 5.9, 6.2, 5.8, 6.8)[n]
        s = np.linspace(q - tail - 0.10, q, 16)
        ax.plot(c[0] + R * np.cos(s), c[1] + R * np.sin(s), color=YELLOW, lw=2.4, alpha=0.7 * a, zorder=9)
        label(ax, c[0] + R * math.cos(q + 0.055), c[1] + R * math.sin(q + 0.055), str(p), a, YELLOW, 26)


def verdict(ax, t, B, V):
    """Beat 6: the whole tree: what is proved, what is a likeness, what nobody has written, and what nobody knows."""
    s6, s7 = B.s(6), B.s(7)
    if t < s6 - 0.2 or t > s7 + 0.8:
        return
    a = at(t, s6 - 0.1, 0.9) * (1 - at(t, s7 - 0.2, 0.7))
    th, tl, to, tn, tp, tk = (cue(B, 6, w) for w in ('Much of it', 'Some of it', 'One proof', 'nobody has', 'And why', 'nobody knows'))
    fx, fy = V(*FORK)
    night(ax, t, tp - 0.4, a * at(t, tp - 0.3, 0.9), (float(fx), float(fy)))
    done = at(t, th - 0.1, 0.9)
    far = at(t, tp - 0.45, 0.9)                              # the names step back for the stars
    tree(ax, V, a=a * (1 - 0.45 * far))
    for i in (0, 1, 2, 3, 4):                                # proved: a green light down each
        for n in range(2):
            runner(ax, V, i, (t - th + 0.1 - 0.13 * i - 1.7 * n) / 1.3, GREEN, a, lw=6)
        x, y = main(i)
        X, Y = V(*partial(x[::-1], y[::-1], done))
        ax.plot(X, Y, color=GREEN, lw=7, alpha=0.30 * a * done * (1 - 0.5 * at(t, tl - 0.2, 0.6)), solid_capstyle='round', zorder=1.8)
    tips(ax, V, a * (1 - 0.4 * far), names=1.0 - far)
    label(ax, 1.0, 7.9, 'theorem', a * at(t, th, 0.4) * (1 - at(t, tl - 0.35, 0.3)), GREEN, 30, ha='left')
    k = a * at(t, tl - 0.1, 0.8)
    if k > 0:                                                # likenesses: threads from branch to branch, dotted
        for i, j, u, v in ((0, 5, 0.62, 0.55), (1, 6, 0.50, 0.62), (3, 5, 0.70, 0.75), (2, 4, 0.60, 0.66), (0, 2, 0.80, 0.42), (4, 6, 0.45, 0.85)):
            p, q = (np.array([main(w)[0][int(39 * z)], main(w)[1][int(39 * z)]]) for w, z in ((i, u), (j, v)))
            s = np.linspace(0, 1, 40)[:, None]
            P = (1 - s) * p + s * q + np.array([0, 0.45]) * 4 * s * (1 - s)
            X, Y = V(*partial(P[:, 0], P[:, 1], at(t, tl - 0.1, 1.1)))
            ax.plot(X, Y, color=GOLD, lw=2.6, ls=(-6 * t, (1, 2.2)), alpha=0.85 * k * (1 - 0.6 * at(t, to - 0.1, 0.6)), zorder=3)
        label(ax, 1.0, 7.9, 'likeness', k * at(t, tl + 0.1, 0.4) * (1 - at(t, to - 0.35, 0.3)), GOLD, 30, ha='left')
    o = a * at(t, to - 0.1, 0.8)
    if o > 0:                                                # the trunk: an outline, and nothing in it
        outline(ax, V, o, t)
        label(ax, 8.9, 1.72, 'not written', o * at(t, tn - 0.1, 0.4) * (1 - at(t, tp + 0.2, 0.5)), WHITE, 28, ha='left')


def outline(ax, V, a, t, col=GREY):
    v = np.linspace(0, 1, 40)
    for sg in (1, -1):
        X, Y = V(8.0 + sg * (0.10 + 0.10 * np.sin(math.pi * np.minimum(1, 1.4 * v)) * 0.6 + 0.72 * v ** 5), lerp(2.52, GROUND, v))
        ax.plot(X, Y, color=col, lw=2.6, ls=(-7 * t, (4, 3)), alpha=a, zorder=3)


@lru_cache(maxsize=1)
def cells(n=170):
    g = np.random.default_rng(1)
    return np.column_stack([g.uniform(-3, 19, n), g.uniform(-0.17, 0.17, n), g.uniform(0, 6.28, n)])


def ribbon(ax, V, a, t):
    """The band of time of the opening, with its single cells."""
    if a <= 0:
        return
    X0, Y0 = V(-6, GROUND - 0.25)
    X1, Y1 = V(22, GROUND + 0.25)
    ax.add_patch(mp.Rectangle((float(X0), float(Y0)), float(X1 - X0), float(Y1 - Y0), color='#16324a', alpha=0.9 * a, lw=0, zorder=1))
    for y in (Y0, Y1):
        ax.plot([0, 16], [float(y)] * 2, color=BLUE, lw=1.2, alpha=0.55 * a, zorder=1.1)
    c = cells()
    X, Y = V(c[:, 0] + 0.03 * np.sin(1.4 * t + c[:, 2]), GROUND + c[:, 1])
    ax.scatter(X, Y, s=26 + 12 * np.sin(1.1 * t + 3 * c[:, 2]), color=TEAL, alpha=0.75 * a, lw=0, zorder=1.2)


def end(ax, t, B, V):
    """Beats 7 and 8: the tree of the opening, first as separate beginnings, then as one; and then this one, lit from the root."""
    s7, s8 = B.s(7), B.s(8)
    if t < s7 - 0.2:
        return
    tl, td, to, tt = cue(B, 7, 'half a billion'), cue(B, 7, 'a dozen'), cue(B, 7, 'It was one'), cue(B, 8, 'a trunk')
    ribbon(ax, V, at(t, s7, 0.9), t)
    one = at(t, to - 0.2, 1.1)                              # the branches run down and meet, and there is a trunk
    ours = at(t, s8 - 0.25, 0.9)                             # the creatures give way to the questions
    lift = (t - tt + 0.15) / 1.1                              # the light, from the root to the fork, and then on
    glowed = ease(lift)
    a = at(t, s7 - 0.1, 0.7)
    d0 = lerp(1.0, 0.40, ours * (1 - ease((lift - 0.8) / 0.8)))
    tree(ax, V, inner=one, outer=at(t, s7 + 0.1, 0.9), twigs=lerp(0.35, 1.0, one), a=a * d0)
    trunk(ax, V, at(t, to + 0.7, 0.7), a * lerp(1.0, 0.0, ours * (1 - glowed)))
    if ours > 0:
        outline(ax, V, a * ours * (1 - ease((lift - 0.6) / 0.5)), t)
    for i, (kind, x, y, r) in enumerate(TIPS):               # the creatures, alive
        q = ease((t - s7 - 0.1 - 0.10 * i) / 1.2)
        fade = 1 - ours
        if q > 0 and fade > 0:
            X, Y = V(8.0 + 1.13 * x + 0.10 * math.sin(1.3 * t + 2 * i), 2.52 + 1.10 * y + 0.24 + 0.09 * math.sin(1.7 * t + i))
            draw_creature(ax, kind, float(X), float(Y), 1.02 * r * V.k, q, TCOL[i], fade, spin=0.10 * math.sin(0.8 * t + i), t=t + i)
    if ours <= 0:
        return
    flare = [math.exp(-((lift - 2.05 - 0.03 * i) / 0.30) ** 2) for i in range(8)]
    tips(ax, V, ours, names=ours, flare=flare)
    if lift <= 0:
        return
    for i, (x, y) in wood()[1].items():                      # from the root up
        X, Y = V(*partial(x[::-1], y[::-1], min(1.0, lift)))
        glow(ax, X, Y, mix(TCOL[i], WHITE, 0.45), ease(3 * lift) * 0.95, lw=3.4, r=2, zorder=3)
    for x, y, st, i, tr in wood()[0]:                        # then along every branch, and it stays
        if tr:
            u = min(1.0, max(0.0, lift - 1.0))
            if u > 0:
                X, Y = V(*partial(x, y, u))
                glow(ax, X, Y, mix(TCOL[i], WHITE, 0.30), 0.95, lw=3.6, r=2, zorder=3)
        else:
            u = ease((lift - 1.0 - st) / 0.35)
            if u > 0:
                X, Y = V(*partial(x, y, u))
                ax.plot(X, Y, color=mix(TCOL[i], WHITE, 0.2), lw=1.8, alpha=0.75, zorder=2.9, solid_capstyle='round')
    X, Y = V(8.0, GROUND + 0.02)
    glowdot(ax, float(X), float(Y), WHITE, ease(3 * lift), ms=13 + 2 * math.sin(3 * t), r=4, zorder=4)
    if lift > 2.2:                                           # and light goes on running up it, slowly
        for i in range(8):
            g = ((lift - 2.2) * 0.42 - 0.09 * ((3 * i) % 8)) % 1.35
            runner(ax, V, i, g, TCOL[i], 0.8 * at(t, tt + 2.6, 0.8), down=False)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    V = View(t, B)
    fall(ax, t, B, V)
    begin(ax, t, B, V)
    four(ax, t, B, V)
    step_scene(ax, t, B, V)
    the_line(ax, t, B)
    mirror_scene(ax, t, B)
    two_open(ax, t, B, V)
    verdict(ax, t, B, V)
    end(ax, t, B, V)
    top = cam(fig, zorder=9)
    heading(top, TITLE, at(t, 1.7, 0.8) * (1 - at(t, B.e(0) - 0.6, 0.6)))
