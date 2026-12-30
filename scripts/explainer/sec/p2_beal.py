"""Beal: flags at every prime, and a plane with room for only two of them.

The proof in one picture. A difference of two fourth powers a^4 - b^4 = (a - b)(a + b)(a - ib)(a + ib) is a product of four lines of the
plane evaluated at one point. If a power p^m divides it, then at p the point (a, b) lies on one of the lines exactly, as seen on the
p^m x p^m torus: that is a flag (a line, with a depth). Two of the lines can be chosen at will; every other line is a combination of
those two, and adding scrambles primes. The proof's inequality is that budget: the flags at all primes together, repeats only, go no
deeper than about two lines' worth. In a counterexample every prime is repeated at least four times, on all four lines, and a little
more than half of each still counts: more than two. The viewer should come away with "a plane has only two directions".

The proof, last step first (all under Ports/OpenaiErh/OAI/NumberTheory/Beal):
1. Main.lean:31 `conjecture` <- Signatures.lean `conjecture_of_signature_families`: a counterexample makes a^x, b^y, c^z pairwise coprime
   (`PrimitiveSum`), and each exponent may be cut to 4 or an odd prime (`shrink`). No elliptic curve and no Galois representation enters.
2. Exponents >= 4 (Pair.lean `allFour`): with T = U + V the three powers, T < 2^74 (Cyclic/Rational.lean `c4`), then a verified search.
3. That bound: r^4 = X/Y with X = U, Y = -V, so 1 - r^4 = T/V. K is a Galois number field holding r and i, totally complex
   (Cyclic/Bridge.lean:35). The vector is y = (1 - r, i(1 + r)) (`Shape.row`); it lies on an integer line exactly when r^4 = 1.
4. At a prime with p^m || T, r is p^m-close to one fourth root of one (LocalNearest, `exists_near_target`), so y is p^m-close to one of the
   four lines and its p-derivative p^(m-1)-close (`TargetRow.slope`, `JBound`): the flag, of depth c = m, d = m - 1. At a prime of U or V the
   fourth root would cost 1 - v/4 (`Fiber.Pays`, `inactive`), nothing when v >= 4. All other primes carry the null flag.
5. Each flag may tip the plane's grid by a weight w: w/2 deeper along one coordinate, w/2 shallower along the other (`flagTaps`,
   Calibration/Move.lean `flagH`), as long as no line gets more than half of all the tipping (`Stable`). SpectralBound/Inequality.lean:21
   `inequality` then bounds the sum of the gains by the logarithm of the area spanned by y and its conjugates (`Input.j`), which is twice the
   logarithm of the length of y: two lines' worth. It is proved with the plane price of the ERH proof (Cone/PriceModel.lean).

Claims:
- a flag is a primitive integer line alpha of a 2 x 2 unimodular matrix with a depth c, planted at a finite place -> Spectral.lean `Flag`
- at p and level k, lying on the flag is lying in the lattice {z : p^k | cross z}, i.e. on the line of the torus (Z/p^k)^2
  -> Vendor/Whole/Dec24/SpectralShtuka/SpectralShtuka.lean `mem_flagLattice`, `fits_mem`; the depth is k log p, `flagMod_degChange`
- the toy: 17^4 - 8^4 = 9 * 25 * 353; the point (17, 8) is 17 - 8 = 9 steps along its row from the line a = b ("how far"), 17 + 8 = 25 from a = -b
  -> computed
- "every other line is a sum of those two": (a - b)^2 + (a + b)^2 = 2 (a^2 + b^2), here 9^2 + 25^2 = 2 * 353, 353 prime -> computed
- the fourth roots of one are lines of Z^2: 1, -1 the axes, i, -i the diagonals; six lines for the hexagonal form a^2 + ab + b^2
  -> Cyclic/Directions.lean `short`, `long_square`, `long_hex`; for r = e^(it) the line turns by t/2 -> computed from `Shape.row`
- a prime of the sum pins r to one line; a prime of the other two would cost, and is free at multiplicity >= 4 -> step 4 above; the beads of
  beat 6 (and of beats 0 and 8) are a schematic drawing, since no such triple exists
- the root drawn at first is the real picture of it: -a^x/b^y lies half a turn round, a fourth root of it an eighth of a turn round -> computed for one ratio
- the budget -> SpectralBound/Inequality.lean `inequality`, Cyclic/BridgeBounds.lean `Admissible.bound`, Cyclic/Global.lean `Global`; for fourth
  roots the size is log(sqrt U + sqrt V), about half of log T; one line's worth is a quarter of log T; one line alone: `total_depth`
- what counts of p^m per copy: 0 at m = 1, 0.359, 0.4997, 0.546 at m = 2, 3, 4 -> `counted` below, the formula Cyclic/Local.lean `score` at
  q = 21/8, c = m, d = m - 1, averaged over a short and a long flag; 0.54638 for m >= 4 is Cyclic/FiberNumbers.lean `valid_four`
- "some slack, worth less and less as the numbers grow": the grey block is the constant log(2)/2 + 2.020 of the next line, drawn in units of one line's
  worth, which is a quarter of log T; so it shrinks as the size of the sum moves along the axis -> `expense_four`, computed
- the seesaw: 0.54638 log T <= log(sqrt U + sqrt V) + 2.020, so T < 2^74 -> Cyclic/Rational.lean `c4`, `expense_four`; its tilt is computed
  from this formula, and that each of the four lines brings one line's worth holds up to a constant
- the sums below 2^74 are searched by a verified finite computation -> Pair/Rectangles.lean `rectFour`; the case 4, 4, 4 is Mathlib's Fermat
- signatures with a cube: the hexagonal grid (`c6`, `c3`) and descents (Fifth, TwoCubes, Edwards, Mordell, Klein), then finite checks -> Main.lean:31
- the sample of beat 7: all coprime a > b >= 1, a <= 1000, odd primes only (the constant already pays for the prime two) -> `prepare`
- 17 = 122 and 8 = 022 in base three, 103 = 10211 and 22 = 00211: the last digits agree as far as the power of three in a - b -> computed
Changed 2026-12-27 (script edit): room to breathe after beats 2, 4, 7 and 8.
Refined 2026-12-26: every motion is timed on its word; the flags are planted as flags (prime on the beads, one bead of depth for each copy); the point is
walked out and its steps counted; the slack of the wall is spoken; the seesaw tips and tips back with the size of the sum.
Changed from the last cut: "every place of a cleverly chosen number system", "tilts must balance", "one flag tilts too far" -> the flags are
lines with a depth; no single flag is at fault, all of them together exceed the budget; the field is Galois and totally complex (the notes said
CM); the inequality leaves a finite range (below 2^74 for exponents >= 4) which is searched. The ring of eight parallelograms is replaced.
"""
import math
from functools import lru_cache
import numpy as np
import matplotlib.patches as mp
from kit import *
import importlib
import engine
from engine import cue as word_at

TITLE = 'Beal: a plane has only two directions'
BEATS = [
    "Suppose Beal fails. Three powers, all above the square, share no prime, and two of them add up to the third. What breaks?",
    "Write it as a difference, and start with plain fourth powers. It splits into factors. Now plot the two numbers as one point. "
    "The first factor says how far it is from this line, the second, from that one.",
    ("Look through a single prime. It sees only remainders, so the plane wraps up into a doughnut. And there, the point lies exactly on the line.", 0.8),
    ("That is a flag: this prime, this line, and a depth, one step for every copy of the prime. Another prime can pin the same point to another line.", 0.2),
    ("You can choose two of the lines as you like. But in a plane, every other line is a sum of those two. And adding scrambles primes.", 0.8),
    "For other exponents, divide the two smaller powers and take a fourth root, in a number system big enough to hold it. "
    "The fourth roots of one play the part of the lines: the axes and the diagonals of a square grid.",
    "Now sort the primes. Every prime in the sum pins our root to one of those lines. Primes in the other two would charge a fee for taking a root. "
    "But each of them is there at least four times, so the root comes free.",
    ("Here is the wall the proof builds. Whatever the point, all its flags together, counting only repeats, go no deeper than about two lines' worth.", 0.7),
    ("A counterexample brings all four lines. Of each one, the proof can count a little more than half. And four of those are more than two.", 0.9),
    "There's some slack, worth less and less as the numbers grow. So past a certain size none can exist, and below it a computer has checked them all, but for "
    "three fourth powers, which Fermat did by hand. "
    "Cubes mostly go the same way, on a hexagonal grid, with some classical help.",
    ("Notice what close meant here: agreeing in more and more digits, written in that prime. The next proof lives on exactly that.", 0.3),
]


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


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


PC = {2: BLUE, 3: GOLD, 5: BLUE, 7: PINK}
PALE = '#c4c8d4'
A0, B0 = 17, 8


def bead(ax, x, y, p, r=0.3, a=1.0, c=None, z=6):
    if a <= 0.01:
        return
    c = c or PC.get(p, PALE)
    ax.add_patch(mp.Circle((x, y), r, facecolor=c, edgecolor=mix(c, '#000000', 0.35), lw=1.0, alpha=a, zorder=z))
    ax.add_patch(mp.Circle((x - 0.3 * r, y + 0.34 * r), 0.3 * r, color=WHITE, alpha=0.28 * a, lw=0, zorder=z + 0.05))
    if p:
        s = str(p)
        ax.text(x, y - 0.03 * r, s, color=BG, fontsize=r * (62 if len(s) == 1 else 48 if len(s) == 2 else 36 if len(s) == 3 else 26), ha='center',
                va='center', alpha=a, fontweight='bold', zorder=z + 0.1)


def formula(ax, x, y, parts, a=1.0, size=30, ha='center', gap=0.0):
    """Coloured pieces of mathtext on one baseline."""
    if a <= 0:
        return
    rend, inv, ws = ax.figure.canvas.get_renderer(), ax.transData.inverted(), []
    for s, _ in parts:
        tt = ax.text(0, 0, s, fontsize=size, alpha=0)
        bb = tt.get_window_extent(rend)
        ws.append(inv.transform((bb.x1, 0))[0] - inv.transform((bb.x0, 0))[0])
        tt.remove()
    X = x - ((sum(ws) + gap * (len(ws) - 1)) / 2 if ha == 'center' else 0)
    for (s, c), w in zip(parts, ws):
        ax.text(X, y - 0.0055 * size, s, fontsize=size, color=c, alpha=min(1, a), ha='left', va='baseline')
        X += w + gap


def row_xy(n, cx, cy, r, gap=2.25):
    return [(cx + (k - (n - 1) / 2) * gap * r, cy) for k in range(n)]


def factor(n):
    f, p = [], 2
    while p * p <= n:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 1
    return f + ([n] if n > 1 else [])


# ------------------------------------------------------------------------------------------------- the proof's own numbers

def counted(m):
    """What the proof counts of a prime power p^m, in units of log p (Local.score at q = 21/8, averaged over a short and a long flag)."""
    q = 21 / 8
    g = [2 * (math.exp(-s / 2) * math.sqrt(q) * math.sqrt((m - 1) * (m + 1)) - m) / (q - 1) for s in (0.0, math.log(2) / 2)]
    return max(0.0, sum(g) / 2)


J4 = counted(4) / 4                                   # 0.5464 (FiberNumbers.valid_four proves 0.54638)
LOSS = 0.5 * math.log(2) + 2.020                      # log(sqrt U + sqrt V) <= (log T + log 2)/2, plus expense_four


def prepare(work):
    path = data_path(work, 'p2_beal.npz')
    if os.path.exists(path):
        return
    N = 1000
    M = 2 * N * N + 1
    G = np.zeros(M + 1)                                # sum over odd p with p^m || n of counted(m) log p
    for p in primes_upto(int(math.isqrt(M)) + 1):
        if p == 2:
            continue
        v, m = p * p, 2
        while v <= M:
            G[v::v] += (counted(m) - counted(m - 1)) * math.log(p)
            v, m = v * p, m + 1
    rows = []
    for a in range(2, N + 1):
        b = np.arange(1, a)
        b = b[np.gcd(a, b) == 1]
        g = G[a - b] + G[a + b] + G[a * a + b * b]
        h = 0.5 * np.log(a * a + b * b)
        rows.append(np.stack([np.full(len(b), a), b, g / h], axis=1))
    R = np.concatenate(rows)
    np.savez(path, R=R)


@lru_cache(maxsize=1)
def sample():
    R = np.load(data_path(workdir(), 'p2_beal.npz'))['R']
    big = R[R[:, 0] > 60]
    top = big[np.argsort(-big[:, 2])]
    rng = np.random.default_rng(4)
    mid = big[rng.integers(0, len(big), 6)]
    show = [mid[0], top[60], mid[1], top[12], mid[2], top[5], mid[3], top[0]]
    return len(R), float(R[:, 2].max()), [(int(r[0]), int(r[1]), float(r[2])) for r in show]


# ------------------------------------------------------------------------------------------------------ the flag, as an object

def flag(ax, x, y, p, depth, col, a, t, pole=1.0, r=0.36, wave=1.0):
    """A flag planted at (x, y): the prime is written on its beads, one bead of depth for each copy, and a pennant in the line's colour."""
    if a <= 0 or pole <= 0:
        return
    H = 2.95 * pole
    ax.plot([x, x], [y, y + H], color=WHITE, lw=3.2, alpha=a, zorder=8, solid_capstyle='round')
    xs = np.linspace(0, 1.25, 30)
    wv = 0.10 * np.sin(5 * xs - 5 * t) * xs * wave
    f = ease((pole - 0.5) / 0.5)
    if f > 0:
        ax.fill_between(x + xs * f, y + H + wv, y + H - 0.78 + wv, color=col, alpha=0.95 * a * f, lw=0, zorder=8)
    for k in range(int(math.ceil(depth))):
        g = ease(min(1.0, depth - k))
        bead(ax, x, lerp(y + H - 0.4, y + 0.60 + 0.78 * k, g), p, r, a * min(1, 3 * g), c=col, z=9 + 0.2 * k)


# ---------------------------------------------------------------------------------------------------- beat 0: the suspects

TOWERS = [(4, 2, TEAL, r'$a^{\,x}$'), (5, 2, PURPLE, r'$b^{\,y}$'), (4, 4, PINK, r'$c^{\,z}$')]      # columns = exponent, rows = primes (schematic)
SLOT = (3.1, 8.0, 12.9)


def scene_suspect(ax, t, B):
    """Three towers of beads; no colour shared; two add up to the third; then the sum is rearranged into a difference."""
    t1 = cue(B, 1, 'and start')
    if t > t1 + 0.9:
        return
    out = 1 - at(t, t1 - 0.1, 0.8)
    swap = at(t, cue(B, 1, 'Write it') - 0.1, 1.1)
    r = 0.33
    c3, cs, ca, cp = cue(B, 0, 'Three'), cue(B, 0, 'share no'), cue(B, 0, 'two of them'), cue(B, 0, 'all above')
    w = max(0.0, t - cue(B, 0, 'What') + 0.1)                             # what breaks?
    shake = 0.10 * math.sin(21 * w) * math.exp(-2.0 * w) * (1 - swap)
    for g, (e, h, c, lab) in enumerate(TOWERS):
        cx = SLOT[g]
        ty = 0.0
        if g != 1:                                                      # a and c change places: a^x = c^z - b^y read from the left
            cx = lerp(SLOT[g], SLOT[2 - g], swap)
            ty = (1.4 if g == 0 else 2.2) * math.sin(math.pi * swap) * (1 if g == 2 else -0.0)
        ap0 = at(t, c3 - 0.15 + 0.32 * g, 0.7)
        pulse = 1 + 0.22 * math.sin(math.pi * min(1.0, max(0.0, (t - cs - 0.35 * g) / 0.55)))      # each tower's own primes, in turn
        for i in range(e):
            exp_ = math.sin(math.pi * min(1.0, max(0.0, (t - cp - 0.16 * i) / 0.5)))              # above the square: count the columns
            for k in range(h):
                ap = stagger((t - (c3 - 0.15 + 0.32 * g)) / 1.1, i * h + k, e * h, 0.7)
                cc = c if k % 2 == 0 else mix(c, WHITE, 0.45)
                bead(ax, cx + shake * (1 if g < 2 else -1.6) + (i - (e - 1) / 2) * 2.5 * r, 3.55 + ty + 2.2 * r * k + 0.6 * (1 - ap) + 0.16 * exp_, 0, r * pulse, out * ap, c=cc)
        txt(ax, cx, 2.05 + ty, lab, out * at(t, cue(B, 0, 'Beal') - 0.2 + 0.18 * g, 0.6), size=54, ha='center', va='baseline')
    plus = at(t, ca - 0.1, 0.5)
    for x, s0, s1 in ((5.55, '+', '='), (10.45, '=', '−')):
        s1 = '−' if x < 6 else '='
        txt(ax, x, 2.05, s0, out * plus * (1 - at(t, cue(B, 1, 'Write it'), 0.4)), size=46, color=GREY, ha='center', va='baseline')
        txt(ax, x, 2.05, s1, out * at(t, cue(B, 1, 'a difference') - 0.1, 0.5), size=46, color=GREY, ha='center', va='baseline')
    u = (t - ca - 0.1) / 1.7                                             # the two on the left fly over and make the third
    if 0 < u < 1.3:
        for n in range(18):
            w = u * 1.3 - 0.35 * n / 18
            if 0 < w < 1:
                x0 = SLOT[n % 2] + 0.5 * ((n * 7) % 5 - 2)
                X, Y = lerp(x0, SLOT[2], ease(w)), 4.6 + 1.9 * math.sin(math.pi * w)
                glowdot(ax, X, Y, TOWERS[n % 2][2], out * min(1, 6 * w, 6 * (1 - w)), ms=9, r=2, zorder=9)
    hit = math.sin(math.pi * min(1.0, max(0.0, (t - ca - 1.0) / 0.9)))
    if hit > 0:
        ax.add_patch(mp.Circle((SLOT[2], 4.65), 1.7 + 0.35 * hit, fc=PINK, alpha=0.16 * hit * out, lw=0, zorder=1))
    txt(ax, 8.0, 7.3, 'no prime in common', at(t, cs - 0.1, 0.5) * (1 - swap), size=32, color=RED, ha='center')
    txt(ax, 15.4, 0.95, 'schematic', out * ap0, size=20, color=DIM, ha='right')


# --------------------------------------------------------------------------------------------- beats 1, 2: the plane, wrapped

def scene_plane(ax, t, B):
    t0 = cue(B, 1, 'and start') + 0.2
    if t < t0:
        return
    c_pt, c_f1, c_f2 = cue(B, 1, 'plot'), cue(B, 1, 'The first'), cue(B, 1, 'this line') + 0.55
    c_look, c_rem, c_wrap = cue(B, 2, 'single prime'), cue(B, 2, 'It sees'), cue(B, 2, 'wraps up')
    if t > c_wrap + 0.7:
        return
    s = 0.385
    wrap = at(t, c_look - 0.2, 0.9)                          # tiles appear
    fold = at(t, c_rem + 0.1, 1.5)                           # tiles slide onto one
    zoom = at(t, c_rem + 0.9, c_wrap - c_rem - 1.0)
    s1 = lerp(s, 5.6 / 9, zoom)
    ox, oy = lerp(8.0 - s * 8.0, 8.0 - 4.5 * s1, zoom), lerp(3.7 - s * 5.2, 4.5 - 4.5 * s1, zoom)
    P = lambda x, y: (ox + s1 * x, oy + s1 * y)
    fade = 1 - at(t, c_wrap - 0.05, 0.35)
    # the formula: a^4 - b^4, and then its factors
    y1 = at(t, cue(B, 1, 'Now plot') - 0.3, 1.0)
    fa = at(t, t0, 0.6) * (1 - at(t, c_look - 0.4, 0.5))
    sp = at(t, cue(B, 1, 'It splits') - 0.1, 0.8)
    ha, hb = at(t, c_f1 - 0.1, 0.5), at(t, c_f2 - 0.1, 0.5)
    y, sz = lerp(4.9, 8.0, y1), lerp(58, 40, y1)
    grid = at(t, cue(B, 1, 'Now plot') - 0.2, 0.9)
    if fa > 0:
        if sp <= 0.01:
            formula(ax, 8.0, y, [(r'$a^4$', WHITE), (r'$-$', GREY), (r'$b^4$', WHITE)], fa, size=sz, gap=0.12)
        else:
            show = lambda c: mix(BG, c, sp)
            formula(ax, 8.0, y, [(r'$a^4$', WHITE), (r'$-$', GREY), (r'$b^4$', WHITE), (r'$=$', show(GREY)), (r'$(a-b)$', show(mix(WHITE, GOLD, ha))),
                                 (r'$(a+b)$', show(mix(WHITE, BLUE, hb))), (r'$(a^2+b^2)$', show(PALE))], fa, size=sz, gap=0.16)
    if grid <= 0:
        return
    ga = grid * (1 - fold)
    top = 7.45 if t < c_look - 0.4 else lerp(7.45, 9.0, at(t, c_look - 0.4, 0.6))      # the plane stops below the formula
    gx, gy = np.meshgrid(np.arange(-14, 32), np.arange(-7, 20))
    X, Y = P(gx.ravel(), gy.ravel())
    k = Y < top
    ax.scatter(X[k], Y[k], s=10, color=DIM, alpha=0.8 * ga, lw=0, zorder=1)
    clip = mp.Rectangle((0, 0), 16, top, transform=ax.transData)
    e = 40
    for sg, c, g, al in ((1, GOLD, at(t, c_f1 - 0.15, 0.8), 1 - fold), (-1, BLUE, at(t, c_f2 - 0.15, 0.8), 1 - wrap)):
        if g > 0 and al > 0:
            X, Y = np.array([-e * g, e * g]), np.array([-e * g, e * g]) * sg
            n0 = len(ax.lines)
            glow(ax, *P(X, Y), c, a=al * min(1, 3 * g), lw=3.4)
            for ln in ax.lines[n0:]:
                ln.set_clip_path(clip)
    if wrap > 0:                                             # the tiles of side 9 and their copies of the gold line slide onto one tile
        for i in range(-2, 4):
            for j in range(-1, 3):
                x0, y0 = 9 * i * (1 - fold), 9 * j * (1 - fold)
                own = (i, j) == (0, 0)
                al = wrap * (1.0 if own else 1 - fold) * fade
                X0, Y0 = P(x0, y0)
                ax.add_patch(mp.Rectangle((X0, Y0), 9 * s1, 9 * s1, fc='#1b2435', ec=GREY, lw=1.3, alpha=0.55 * al, zorder=1.5))
                ax.plot(*zip(P(x0, y0), P(x0 + 9, y0 + 9)), color=GOLD, lw=2.4 + 1.2 * fold, alpha=al, zorder=2)
        if fold > 0:
            kk = np.arange(0, 10)
            kx, ky = np.meshgrid(kk, kk)
            ax.scatter(*P(kx.ravel(), ky.ravel()), s=9 + 14 * zoom, color=GREY, alpha=0.7 * fold * fade, lw=0, zorder=2.2)
    # the point: walked out from the origin, then its steps to each line
    go = min(1.0, max(0.0, (t - c_pt - 0.1) / 1.5))
    da = 1 - at(t, c_look - 0.3, 0.5)
    if go > 0:
        g = ease(go) * (A0 + B0)
        xx, yy = min(g, A0), max(0.0, g - A0)
        if da > 0:
            ax.plot(*zip(P(0, 0), P(min(g, A0), 0)), color=YELLOW, lw=2.4, alpha=0.6 * da, zorder=3)
            if yy > 0:
                ax.plot(*zip(P(A0, 0), P(A0, yy)), color=YELLOW, lw=2.4, alpha=0.6 * da, zorder=3)
        px, py = P(xx - 9 * fold, yy)
        glowdot(ax, px, py, YELLOW, fade, ms=16, zorder=6)
        txt(ax, px + 0.35, py + 0.4, f'({A0}, {B0})', da * at(t, c_pt + 1.4, 0.4), size=28, color=YELLOW)
    three = at(t, c_look - 0.35, 0.7)                        # the nine steps turn into the prime they are made of
    for c0, d, dy, c, n in ((cue(B, 1, 'how far') - 0.1, 9, 0.17, GOLD, '9'), (c_f2 + 0.25, 25, -0.17, BLUE, '25')):
        m = min(1.0, max(0.0, (t - c0) / 1.2))
        if m <= 0:
            continue
        st = d * ease(m)
        q0, q = P(A0, B0 + 1.2 * dy), P(A0 - st, B0 + 1.2 * dy)
        ax.plot([q0[0], q[0]], [q0[1], q[1]], color=c, lw=5.5, alpha=da, zorder=4, solid_capstyle='butt')
        for j in range(int(st) + 1):
            X, Y = P(A0 - j, B0 + 1.2 * dy)
            ax.plot([X, X], [Y, Y + 0.16 * (1 if dy > 0 else -1)], color=c, lw=2.4, alpha=da, zorder=4)
        xm, ym = P(A0 - (4.5 if d == 9 else 17.5), B0)
        al = da if d != 9 else (1 - three) * (1 - at(t, c_rem, 0.1))
        txt(ax, xm, ym + (0.62 if d == 9 else -0.66), str(int(round(st))), al * min(1, 4 * m), size=34, color=c, ha='center', slide=0)
    if three > 0:
        xm, ym = P(A0 - 4.5, B0)
        gone = 1 - at(t, c_wrap - 0.1, 0.5)
        for k in range(2):
            bead(ax, lerp(xm, 1.9 + 1.05 * k, three), lerp(ym + 0.62, 7.7, three), 3, 0.46, min(1, 3 * three) * gone, z=8)


# ------------------------------------------------------------------------------------------------------------- the torus

R1, R2 = 1.95, 0.88                                       # the doughnut's two radii


def torus_pt(u, v, k1, k2, W, roll=0.0):
    """The square tile (u, v) in [0,1]^2 of side W, curled: k1 closes it into a tube, k2 closes the tube into a torus."""
    u, v = np.asarray(u, float), np.asarray(v, float)
    Lv = lerp(W, 2 * math.pi * R2, k1)
    Lu = lerp(W, 2 * math.pi * R1, k2)
    if k1 < 1e-3:
        y, z = Lv * (v - 0.5), np.zeros_like(v)
    else:
        rho, ph = Lv / (2 * math.pi * k1), 2 * math.pi * k1 * (v - 0.5) + roll
        y, z = rho * np.sin(ph), rho * np.cos(ph) - rho * (1 - k1)
    if k2 < 1e-3:
        return np.stack(np.broadcast_arrays(Lu * (u - 0.5), y, z), axis=-1)
    big, th = Lu / (2 * math.pi * k2), 2 * math.pi * k2 * (u - 0.5)
    return np.stack(np.broadcast_arrays((big + z) * np.sin(th), y, (big + z) * np.cos(th) - big * (1 - k2)), axis=-1)


def torus(ax, cx, cy, sc, n, sign, pt, col, k1, k2, W, yaw, pitch, a, roll=0.0, run=None):
    """The n x n torus with the flag's line v = sign * u through it and the point pt = (a, b) mod n; `run`: loops that a light has run along the line,
    from the point back to the point. Returns where the point is drawn."""
    S = Scene3(rot3(yaw * k2, pitch), cx, cy, sc)
    g = np.linspace(0, 1, 61), np.linspace(0, 1, 37)
    u, v = np.meshgrid(*g, indexing='ij')
    X = torus_pt(u, v, k1, k2, W, roll)
    S.surface(X[..., 0], X[..., 1], X[..., 2], '#31425f', a=1.0, spec=0.25, ambient=0.35)
    s = np.linspace(0, 1, 160)
    vv = s if sign > 0 else 1 - s

    def lift(u, v, d=0.045):
        """The surface point, moved off the surface along the outer normal."""
        e = 1e-3
        p = torus_pt(u, v, k1, k2, W, roll)
        nn = np.cross(torus_pt(u + e, v, k1, k2, W, roll) - p, torus_pt(u, v + e, k1, k2, W, roll) - p)
        nn /= np.linalg.norm(nn, axis=-1, keepdims=True)
        return p + d * nn, nn
    C, _ = lift(s, vv, 0.03)
    S.tube(C, 0.05, col, closed=False, sides=8, spec=0.4, ambient=0.55, bias=0.03)
    S.draw(ax, a=a)
    k = np.arange(n) / n
    ku, kv = (w.ravel() for w in np.meshgrid(k, k))
    Q, nn = lift(ku, kv, 0.02)
    nz = (nn @ S.R.T)[:, 2]
    # a dot is seen when its normal faces the eye (the far inner wall is hidden by the hole's rim only at grazing angles)
    pr = S.project(Q)
    al = np.clip(nz * 2.2, 0, 1)
    ax.scatter(pr[:, 0], pr[:, 1], s=(11 if n < 12 else 4) * (0.4 + 0.6 * al), color=GREY, alpha=0.75 * a * al, lw=0, zorder=4)
    q, nn = lift(np.array([pt[0] % n / n]), np.array([pt[1] % n / n]), 0.10)
    pr = S.project(q)[0]
    vis = float(np.clip(0.35 + 2.0 * (nn @ S.R.T)[0, 2], 0.25, 1))
    glowdot(ax, pr[0], pr[1], YELLOW, a * vis, ms=14 * (sc ** 0.5), zorder=6)
    if run is not None and run > 0:                       # a light runs round the line and comes back through the point
        ph = (pt[0] % n / n + run - np.linspace(0, 0.13, 9)) % 1.0
        q, nn = lift(ph, ph if sign > 0 else 1 - ph, 0.08)
        L, nz = S.project(q), (nn @ S.R.T)[:, 2]
        for j in range(9):
            ax.plot([L[j, 0]], [L[j, 1]], 'o', color=WHITE, ms=9 - 0.7 * j, alpha=float(a * np.clip(3 * nz[j], 0, 1) * (1 - j / 10)), mec='none', zorder=5.5)
    return pr[0], pr[1]


def scene_torus(ax, t, B):
    t0 = cue(B, 2, 'wraps up') + 0.1
    end = cue(B, 4, 'choose') + 0.4
    if t < t0 or t > end + 0.9:
        return
    gone = 1 - at(t, end - 0.2, 0.8)
    a = at(t, t0, 0.3) * gone
    k1, k2 = at(t, t0 + 0.1, 1.0), at(t, t0 + 0.9, 1.2)
    lies = cue(B, 2, 'the point lies')
    mv = at(t, B.s(3) - 0.2, 1.0)
    # the point is turned to the front while the voice is on it
    yaw = -2 * math.pi * (8 / 9 - 0.5) + 0.40 * math.sin(0.55 * (t - lies))
    sc, cx, cy = lerp(1.35, 1.12, mv), lerp(8.0, 4.2, mv), lerp(4.5, 3.75, mv)
    pitch, roll = 0.80 * k2, -1.35 * k2
    X, Y = torus(ax, cx, cy, sc, 9, 1, (A0, B0), GOLD, k1, k2, 5.6 / 1.35, yaw, pitch, a, roll=roll, run=(t - lies + 0.1) / 1.9 if t > lies - 0.1 else None)
    # its flag: the prime, the line, the depth
    dep = at(t, cue(B, 3, 'this prime') - 0.1, 0.5) + at(t, cue(B, 3, 'a depth') - 0.05, 0.8)
    flag(ax, X, Y, 3, dep, GOLD, gone, t, pole=at(t, cue(B, 3, 'a flag') - 0.25, 0.7))
    txt(ax, X - 0.5, Y + 0.98, 'depth 2', at(t, cue(B, 3, 'one step') - 0.1, 0.5) * gone, size=28, color=WHITE, ha='right', zorder=10)
    c5 = cue(B, 3, 'Another')
    if t > c5 - 0.7:
        c1, c2 = at(t, c5 - 0.6, 0.9), at(t, c5 + 0.1, 1.1)
        b2 = at(t, c5 - 0.7, 0.5) * gone
        yaw2 = -2 * math.pi * (17 / 25 - 0.5) + 0.35 * math.sin(0.55 * (t - c5 - 2.0))
        X, Y = torus(ax, 11.8, 3.75, 1.22, 25, -1, (A0, B0), BLUE, c1, c2, 4.4, yaw2, 0.80 * c2, b2, roll=2.35 * c2, run=(t - c5 - 1.4) / 1.9 if t > c5 + 1.4 else None)
        cp = cue(B, 3, 'pin the')
        flag(ax, X, Y, 5, 2 * at(t, cp + 0.4, 1.0), BLUE, gone, t, pole=at(t, cp - 0.1, 0.7))


# ------------------------------------------------------------------------------------- beat 4: two directions, and their sums

def scene_two(ax, t, B):
    t0, end = cue(B, 4, 'choose') - 0.1, cue(B, 5, 'divide') - 0.1
    a = at(t, t0, 0.7) * (1 - at(t, end - 0.15, 0.6))
    if a <= 0:
        return
    cx, cy, R = 4.5, 4.4, 3.45
    g = np.arange(-4, 5) * 0.8
    gx, gy = np.meshgrid(g, g)
    ax.scatter(cx + gx.ravel(), cy + gy.ravel(), s=12, color=DIM, alpha=0.8 * a, lw=0)
    e1, e2 = np.array([1.0, 1.0]) / math.sqrt(2), np.array([1.0, -1.0]) / math.sqrt(2)
    ct, ce = cue(B, 4, 'two of'), cue(B, 4, 'every other')
    for e, c, u in ((e1, GOLD, at(t, ct - 0.1, 0.6)), (e2, BLUE, at(t, ct + 0.4, 0.6))):
        ax.plot([cx - R * u * e[0], cx + R * u * e[0]], [cy - R * u * e[1], cy + R * u * e[1]], color=c, lw=2.4, alpha=0.6 * a)
        z = 2.2 * u * (1 + 0.35 * math.sin(2.6 * max(0.0, t - ct - 0.8)) * (1 if c == GOLD else -1) * (1 - at(t, ce - 0.4, 0.4)))      # any length of it
        arrow(ax, cx, cy, cx + z * e[0], cy + z * e[1], a * min(1, 3 * u), c, lw=4.5, head=26)
    s = at(t, ce - 0.1, 0.5)
    if s > 0:                                                             # any other line: so much of the gold, so much of the blue
        th = 0.35 + 1.05 * (t - ce)
        p, q = 2.5 * math.cos(th), 2.5 * math.sin(th)
        v = p * e1 + q * e2
        ax.plot([cx, cx + p * e1[0]], [cy, cy + p * e1[1]], color=GOLD, lw=6, alpha=0.8 * a * s, solid_capstyle='round', zorder=3)
        ax.plot([cx + p * e1[0], cx + v[0]], [cy + p * e1[1], cy + v[1]], color=BLUE, lw=6, alpha=0.8 * a * s, solid_capstyle='round', zorder=3)
        ax.plot([cx - 1.35 * v[0], cx + 1.35 * v[0]], [cy - 1.35 * v[1], cy + 1.35 * v[1]], color=WHITE, lw=2, alpha=0.5 * a * s)
        arrow(ax, cx, cy, cx + v[0], cy + v[1], a * s, WHITE, lw=4.5, head=26, zorder=5)
    # the same in numbers: the third factor is a sum of the first two, squared
    cs, cad = cue(B, 4, 'sum of'), cue(B, 4, 'adding')
    X = 12.1
    f = at(t, cs - 0.4, 0.6)
    formula(ax, X, 6.7, [(r'$(a-b)^2$', GOLD), (r'$+$', GREY), (r'$(a+b)^2$', BLUE), (r'$=$', GREY), (r'$2(a^2+b^2)$', WHITE)], a * f, size=32, gap=0.12)
    hit = cue(B, 4, 'scrambles') + 0.1
    fl = at(t, hit - 0.7, 0.7)
    r = 0.37
    if t < hit:
        for k, (x, y) in enumerate(row_xy(4, X - 2.0, 4.4, r, 2.12) + row_xy(4, X + 2.0, 4.4, r, 2.12)):
            bead(ax, lerp(x, X, fl ** 2), y, 3 if k < 4 else 5, r, a * stagger((t - cs) / 0.9, k, 8), c=GOLD if k < 4 else BLUE)
        txt(ax, X, 4.4, '+', a * at(t, cs + 0.3, 0.5) * (1 - fl), size=36, color=GREY, ha='center')
    else:
        w = (t - hit) / 1.6
        if w < 1:
            rng = np.random.default_rng(2)
            an, sp = rng.uniform(0, 2 * math.pi, 46), rng.uniform(0.4, 1.0, 46)
            ax.scatter(X + 3.0 * sp * ease_out(w) * np.cos(an), 4.4 + 3.0 * sp * ease_out(w) * np.sin(an), s=44 * (1 - w) + 2, color=WHITE,
                       alpha=a * (1 - w), lw=0)
        g_ = at(t, hit, 0.35)
        bead(ax, X - 0.8 - 0.25 * (1 - g_), 4.4, 2, 0.5, a * g_, c=PALE)
        bead(ax, X + 0.65 + 0.25 * (1 - g_), 4.4, 353, 0.8, a * g_)


# ----------------------------------------------------------------------- beats 5, 6 and 9: roots of one and the lines of a grid

GX_, GY_ = 11.7, 4.4                                                       # the centre of the grid of lines
CX_, CY_, CR_ = 4.1, 4.6, 2.35                                             # the circle of roots


def grid_lines(ax, a, hexa, drawn, lit=None):
    """The square grid (hexa = 0) or the hexagonal one (1) with its 4 (or 6) lines; drawn[j] in [0, 1] is how far line j is drawn."""
    s = lerp(0.95, 0.90, hexa)
    b2 = np.array([lerp(0, 0.5, hexa), lerp(1, 3 ** 0.5 / 2, hexa)])
    k = np.arange(-9, 10)
    m, n = np.meshgrid(k, k)
    x, y = s * (m + n * b2[0]), s * n * b2[1]
    ok = (np.abs(x) < 3.75) & (np.abs(y) < 3.35)
    ax.scatter(GX_ + x[ok], GY_ + y[ok], s=26, color=GREY, alpha=0.75 * a, lw=0)
    base = math.atan2(b2[1], b2[0])                       # the root 1 is the line of the second basis vector
    for nr, w in ((4, 1 - hexa), (6, hexa)):
        for j in range(nr):
            if w <= 0.01 or drawn[j] <= 0:
                continue
            d = base + math.pi * j / nr
            R = (3.55 if abs(math.sin(d)) < 0.9 else 3.3) * drawn[j]
            hot = lit[j] if lit else 0.0
            glow(ax, [GX_ - R * math.cos(d), GX_ + R * math.cos(d)], [GY_ - R * math.sin(d), GY_ + R * math.sin(d)], mix(GOLD, YELLOW, hot),
                 a=a * w * 0.9, lw=2.6 + 3.5 * hot)
    return base


def roots_circle(ax, a, nr, w, theta, lit=1.0, plane=1.0):
    """The unit circle in its plane, its nr roots of one, and a point on it."""
    ph = np.linspace(0, 2 * math.pi, 240)
    ax.plot(CX_ + CR_ * np.cos(ph), CY_ + CR_ * np.sin(ph), color=YELLOW, lw=2.4, alpha=0.8 * a * plane)
    ax.plot([CX_ - 2.95, CX_ + 2.95], [CY_, CY_], color=GREY, lw=1.4, alpha=a)
    ax.plot([CX_, CX_], [CY_ - 2.95 * plane, CY_ + 2.95 * plane], color=GREY, lw=1.4, alpha=a * plane)
    for j in range(nr):
        th = 2 * math.pi * j / nr
        l = lit[j] if isinstance(lit, (list, tuple)) else lit
        glowdot(ax, CX_ + CR_ * math.cos(th), CY_ + CR_ * math.sin(th), GOLD, a * w * l, ms=14)
    if theta is not None:
        zx, zy = CX_ + CR_ * math.cos(theta), CY_ + CR_ * math.sin(theta)
        ax.plot([CX_, zx], [CY_, zy], color=WHITE, lw=2.4, alpha=0.8 * a)
        glowdot(ax, zx, zy, WHITE, a, ms=14, zorder=7)


def spinning(ax, a, base, theta):
    """The line that belongs to e^(i theta): it turns half as fast."""
    d = base + theta / 2
    ax.plot([GX_ - 3.4 * math.cos(d), GX_ + 3.4 * math.cos(d)], [GY_ - 3.4 * math.sin(d), GY_ + 3.4 * math.sin(d)], color=WHITE, lw=2.8, alpha=a, zorder=5)


def scene_grid(ax, t, B):
    t0 = cue(B, 5, 'divide') - 0.2
    a = at(t, t0, 0.5) * (1 - at(t, B.e(6) - 0.35, 0.6))
    if a <= 0:
        return
    left = 1 - at(t, B.s(6) - 0.15, 0.6)
    c_root, c_sys, c_one, c_play = cue(B, 5, 'take a'), cue(B, 5, 'in a number'), cue(B, 5, 'The fourth'), cue(B, 5, 'play the')
    c_ax, c_di = cue(B, 5, 'the axes'), cue(B, 5, 'the diagonals')
    if left > 0:
        al = a * left
        r = at(t, c_root - 0.1, 0.7)
        # the quotient, then its root: a quarter of the way round
        formula(ax, CX_, 0.98 + 0.0 * r, [(r'$r^4$', mix(BG, WHITE, r)), (r'$=$', mix(BG, GREY, r)), (r'$-\,a^x\,/\;b^y$', TEAL)], al, size=36, gap=0.15)
        plane = at(t, c_sys - 0.1, 1.2)
        one = [at(t, c_one + 0.1 + 0.28 * j, 0.4) for j in range(4)]
        turn = min(1.0, max(0.0, (t - c_play - 0.1) / (c_di + 0.9 - c_play)))
        theta = 2 * math.pi * turn if t > c_one + 0.4 else None
        roots_circle(ax, al, 4, 1.0, theta, lit=one, plane=plane)
        q = 1 - at(t, c_one - 0.1, 0.6)
        if q > 0:                                          # -a^x/b^y sits half a turn round; its fourth root, an eighth of a turn
            f = at(t, c_root + 0.1, 1.2)
            ang = lerp(math.pi, math.pi / 4, f)
            rho = lerp(0.62, 0.62 ** 0.25, f)
            u = np.linspace(0, ang, 60)
            ax.plot(CX_ + 1.05 * np.cos(u), CY_ + 1.05 * np.sin(u), color=TEAL, lw=3, alpha=al * q * at(t, c_root - 0.3, 0.4))
            X, Y = CX_ + CR_ * rho * math.cos(ang), CY_ + CR_ * rho * math.sin(ang)
            ax.plot([CX_, X], [CY_, Y], color=TEAL, lw=2.4, alpha=0.8 * al * q)
            glowdot(ax, X, Y, TEAL, al * q, ms=15, zorder=7)
            txt(ax, X + 0.35, Y + 0.32, r'$r$', al * q * at(t, c_root + 0.9, 0.4), size=34, color=TEAL)
        for j, s in enumerate(('1', 'i', '−1', '−i')):
            w = 2 * math.pi * j / 4
            txt(ax, CX_ + 2.85 * math.cos(w) + (0.36 if j % 2 else 0), CY_ + 2.85 * math.sin(w) + (0.22 if j % 2 == 0 else 0), s, al * one[j], size=30,
                color=GOLD, ha='center')
    g = a * at(t, c_play - 0.4, 0.7)
    if g > 0:
        turn = min(1.0, max(0.0, (t - c_play - 0.1) / (c_di + 0.9 - c_play)))
        drawn = [at(turn, j / 4 - 0.04 * (j > 0), 0.05) if j else at(t, c_play - 0.2, 0.4) for j in range(4)]
        pul = lambda c0: math.sin(math.pi * min(1.0, max(0.0, (t - c0) / 1.0)))
        lit = [pul(c_ax), pul(c_di), pul(c_ax), pul(c_di)]
        c6 = cue(B, 6, 'Every prime')
        if t > c6:                                         # a line flares as its prime lands
            lit = [pul(c6 + 0.55 + 0.62 * k + 0.45) * 0.8 for k in range(4)]
        base = grid_lines(ax, g, 0.0, drawn, lit)
        if left > 0:
            spinning(ax, g * left * (1 - at(turn, 0.97, 0.03)), base, 2 * math.pi * turn)
    scene_sort(ax, t, B, a)


SORT = [(GOLD, 4), (BLUE, 5), (PURPLE, 4), (PINK, 6)]     # four primes of the sum with their multiplicities (schematic), one per line


def scene_sort(ax, t, B, a):
    """Beat 6: the primes of the sum are strung on the lines; the primes of the other two come in fours, and four become one."""
    if not B.on(6):
        return
    r = 0.27
    g = 2.12 * r
    c_ev, c_oth, c_fee, c_four, c_free = (cue(B, 6, w) for w in ('Every prime', 'Primes in', 'a fee', 'at least four', 'the root comes'))
    foc = at(t, c_oth - 0.1, 0.5)                                       # the other two come into focus
    root = at(t, c_free - 0.35, 0.9)
    rows = [(r'$a^x$', 7.35, [(GREEN, 4), (mix(GREEN, WHITE, 0.45), 4)]), (r'$b^y$', 5.95, [(TEAL, 4), (mix(TEAL, WHITE, 0.45), 4)])]
    q = at(t, B.s(6), 0.6)
    n = 0
    for name, y, groups in rows:
        dim = a * q * lerp(0.45, 1.0, foc)
        txt(ax, 1.15, y, name, dim, size=42, ha='center', slide=0)
        x = 2.2
        for c, m in groups:
            br = at(t, c_four - 0.1 + 0.22 * n, 0.35)                    # there are four of each
            for i in range(m):
                hop = 0.16 * math.sin(math.pi * min(1.0, max(0.0, (t - c_oth - 0.25 - 0.10 * (4 * n + i)) / 0.5))) \
                    + 0.16 * math.sin(math.pi * min(1.0, max(0.0, (t - c_fee - 0.35 - 0.10 * (4 * n + i)) / 0.5)))
                bead(ax, lerp(x + g * i, x + 1.5 * g, root), y + hop, 0, lerp(r, 0.40, root), dim, c=c, z=6 + i * 0.01)
            if br > 0 and root < 1:
                ax.add_patch(mp.FancyBboxPatch((x - 0.37, y - 0.42), 3 * g + 0.74, 0.84, boxstyle='round,pad=0,rounding_size=0.3', fc='none', ec=YELLOW, lw=2.6,
                                               alpha=a * br * (1 - root), zorder=9))
            x += g * m + 0.32
            n += 1
    fee = at(t, c_fee - 0.1, 0.4) * (1 - at(t, c_four - 0.1, 0.4))
    txt(ax, 7.75, 6.65, 'fee?', a * fee, size=34, color=RED, ha='center')
    txt(ax, 7.75, 6.65, 'free', a * at(t, c_free + 0.4, 0.4), size=36, color=GREEN, ha='center')
    top = a * q * (1 - 0.75 * foc)
    txt(ax, 1.15, 3.2, r'$c^z$', top, size=42, ha='center', slide=0)
    x, y = 2.2, 3.6
    base = math.pi / 2
    for k, (c, m) in enumerate(SORT):
        if k == 2:
            x, y = 2.2, 2.75
        f = min(1.0, max(0.0, (t - c_ev - 0.35 - 0.62 * k) / 1.0))
        d = base + (math.pi / 4) * k
        for i in range(m):
            tx, ty = GX_ + (0.95 + 0.52 * i) * math.cos(d), GY_ + (0.95 + 0.52 * i) * math.sin(d)
            fi = ease(1.4 * f - 0.4 * i / m)
            bead(ax, lerp(x + g * i, tx, fi), lerp(y, ty, fi) + 0.7 * math.sin(math.pi * fi), 0, r, a * q * (1 - 0.35 * foc), c=c, z=8)
        x += g * m + 0.35
    txt(ax, 15.4, 0.95, 'schematic', a * q, size=20, color=DIM, ha='right')


# ------------------------------------------------------------------------------------------------ beats 7 to 9: the seesaw

UNIT = 1.30                                               # world height of one line's worth
SEE = (8.0, 1.75)


def balance(ax, cx, cy, left, right, a, gain=0.55, width=9.4, limit=0.0, tremble=0.0):
    """The seesaw with a stack on each pan; left, right = [(height in units, colour, text)]. It tilts by the difference of the two sums.
    limit: an empty frame on the left pan, as high as the first two blocks on the right."""
    d = sum(b[0] for b in left) - sum(b[0] for b in right)
    th = max(-0.15, min(0.15, gain * d)) + tremble
    ax.add_patch(mp.Polygon([(cx - 0.45, cy - 0.75), (cx + 0.45, cy - 0.75), (cx, cy)], closed=True, color=GREY, alpha=a))
    c, s = math.cos(th), math.sin(th)
    H = width / 2
    ax.plot([cx - H * c, cx + H * c], [cy + H * s, cy - H * s], color=WHITE, lw=5, alpha=a, solid_capstyle='round')
    for side, st in ((-1, left), (1, right)):
        x, y = cx + side * (H - 1.35) * c, cy - side * (H - 1.35) * s
        put = lambda p, q: (x + p * c + q * s, y - p * s + q * c)
        up = 0.05
        for h, col, lab in st:
            hh = h * UNIT
            if hh <= 0.002:
                continue
            ax.add_patch(mp.Polygon([put(-0.95, up), put(0.95, up), put(0.95, up + hh), put(-0.95, up + hh)], closed=True, fc=col, ec=BG, lw=1.6,
                                    alpha=0.9 * a, zorder=3))
            if lab and hh > 0.36:
                ax.text(*put(0, up + hh / 2), lab, color=WHITE, fontsize=23, ha='center', va='center', alpha=a, rotation=-math.degrees(th), zorder=4)
            up += hh
        if side < 0 and limit > 0:
            z = 0.05 + 2 * UNIT
            ax.plot(*zip(put(-0.98, 0.05), put(-0.98, z), put(0.98, z), put(0.98, 0.05)), color=TEAL, lw=2.6, ls=(0, (4, 3)), alpha=limit * a, zorder=4)
    return th


def tipping_log10():
    """The size of the sum at which four lines, counted, outweigh two lines and the constant: J4 log T = log T / 2 + LOSS."""
    return LOSS / (J4 - 0.5) / math.log(10)


def scene_budget(ax, t, B):
    a = at(t, B.s(7) - 0.1, 0.7) * (1 - at(t, B.s(8) - 0.25, 0.5))
    if a <= 0:
        return
    n, best, show = sample()
    show = show[1:]
    c_wh, c_rep, c_no = cue(B, 7, 'Whatever'), cue(B, 7, 'counting only'), cue(B, 7, 'go no deeper')
    m = len(show)
    # the points come one after another; the best of all arrives with the words of the bound, and stays
    w = (c_no + 0.2 - c_wh) / (m - 1)
    u = max(0.0, (t - c_wh + 0.1) / w)
    k = min(m - 1, int(u))
    f = min(1.0, u - k)
    A, Bb, g = show[k]
    val = lerp(show[k - 1][2] if k else 0.0, g, ease(f / 0.6)) if u > 0 else 0.0
    b1, b2 = at(t, cue(B, 7, 'the wall') - 0.1, 0.5), at(t, cue(B, 7, 'the wall') + 0.25, 0.5)
    push = 0.02 * math.exp(-1.2 * max(0.0, t - c_no - 0.4)) * math.sin(6 * (t - c_no - 0.4)) if t > c_no + 0.4 else 0.0
    balance(ax, *SEE, [(val, GOLD, '')], [(b1, TEAL, ''), (b2, TEAL, '')], a, limit=at(t, c_wh - 0.2, 0.7), tremble=push)
    txt(ax, 13.75, 3.9, "two lines'\nworth", a * b2, size=28, color=TEAL, ha='left')
    if u <= 0:
        return
    last = k == m - 1
    al = a * min(1, 6 * f) * (1 if last else 1 - max(0.0, (f - 0.88) / 0.12))
    txt(ax, 0.8, 7.7, f'({A}, {Bb})', al, size=34, color=YELLOW, slide=0)
    F = {}
    for nn, c in ((A - Bb, GOLD), (A + Bb, BLUE), (A * A + Bb * Bb, PURPLE)):
        for p in factor(nn):
            F[(p, c)] = F.get((p, c), 0) + 1
    X = 3.9
    drop = at(t, c_rep - 0.1, 0.5)                                       # singles count for nothing: they fall away
    for (p, c), mm in F.items():
        rep = mm > 1 and p != 2
        r = 0.45 if rep else 0.26
        for _ in range(mm):
            bead(ax, X + r, 7.7 - (0 if rep else 0.9 * drop), p if rep else 0, r, al * (1 if rep else 0.75 * (1 - drop)), c=c if rep else GREY)
            X += 2.15 * r
        X += 0.14
    txt(ax, 3.9, 6.55, f'the best of {n:,} points', a * at(t, c_no + 0.5, 0.5), size=28, color=GOLD)


def scene_tip(ax, t, B):
    c_cube = cue(B, 9, 'Cubes')
    a = at(t, B.s(8) - 0.15, 0.5) * (1 - at(t, c_cube - 0.35, 0.6))
    if a <= 0:
        return
    c_all, c_half, c_and, c_more = cue(B, 8, 'all four'), cue(B, 8, 'a little'), cue(B, 8, 'And four'), cue(B, 8, 'more than two')
    c_each = cue(B, 8, 'Of each')
    c_slack, c_grow, c_past, c_below = cue(B, 9, 'some slack'), cue(B, 9, 'worth less'), cue(B, 9, 'past a'), cue(B, 9, 'below it')
    # the size of the sum, as a power of ten: big in beat 8; then from small to big, and past the tipping point
    size = keyed(t, [(B.s(9) - 0.45, 44.0), (c_slack + 0.25, 8.5), (c_grow, 8.5), (c_past + 0.2, tipping_log10() + 1.0), (c_past + 1.5, 57.0),
                     (c_below - 0.1, 57.0), (c_below + 1.0, 14.0), (c_cube - 0.4, 9.0)])
    h = size * math.log(10) / 4
    slack = LOSS / h
    cols = (GOLD, BLUE, PURPLE, PINK)
    fall = [at(t, c_and - 0.15 + 0.30 * k, 0.65) for k in range(4)]
    left = [(J4 if fall[k] > 0.98 else 0, cols[k], '') for k in range(4)]
    s9 = at(t, B.s(9) - 0.2, 0.5)
    # while the blocks land the beam is let go only at the last one
    balance(ax, *SEE, [b for b in left if b[0] > 0], [(1, TEAL, ''), (1, TEAL, ''), (slack, '#6b7280', 'slack' if s9 > 0.5 else '')], a,
            gain=lerp(0.55, 1.6, at(t, c_more - 0.35, 0.4)), limit=1 - at(t, c_and - 0.2, 0.4))
    for k in range(4):                                       # each line's worth: a stack of four beads, of which the proof counts J4
        x0 = 2.3 + 1.9 * k
        cb = at(t, c_all - 0.25 + 0.25 * k, 0.5)
        ap = cb * (1 - at(t, c_and - 0.2 + 0.30 * k, 0.25))
        cut = at(t, c_each - 0.1, c_half + 0.9 - c_each)
        y0, H = 5.55, 2.72
        if ap > 0:
            for j in range(4):
                bead(ax, x0, y0 + 0.32 + 0.68 * j + 0.5 * (1 - cb), 0, 0.32, a * ap, c=cols[k])
            hh = H * (1 - J4) * cut
            ax.add_patch(mp.Rectangle((x0 - 0.5, y0 + H - hh), 1.0, hh, color=BG, alpha=0.82 * a * ap, zorder=8, lw=0))
            ax.plot([x0 - 0.62, x0 + 0.62], [y0 + H - hh] * 2, color=WHITE, lw=2.6, alpha=a * ap * min(1, 3 * cut), zorder=9)
        f = fall[k]
        if 0 < f < 0.98:
            tx, ty = SEE[0] - (4.7 - 1.35), SEE[1] + 0.35 + UNIT * J4 * (k + 0.5)
            xx, yy = lerp(x0, tx, f), lerp(y0 + 0.7, ty, f ** 2)
            hw = 0.95 * (0.45 + 0.55 * f)
            ax.add_patch(mp.Rectangle((xx - hw, yy - UNIT * J4 / 2), 2 * hw, UNIT * J4, fc=cols[k], ec=BG, alpha=0.9 * a, zorder=6))
    txt(ax, 10.4, 7.0, 'a little more\nthan half counts', a * at(t, c_half, 0.5) * (1 - at(t, c_and + 0.6, 0.5)), size=30, color=WHITE)
    txt(ax, 13.75, 3.9, "two lines'\nworth", a * (1 - at(t, c_past - 0.2, 0.5)), size=28, color=TEAL, ha='left')
    txt(ax, 15.4, 0.95, 'schematic stacks', a * (1 - s9), size=20, color=DIM, ha='right', slide=0)
    if s9 > 0:                                               # the size axis with the tipping point
        ga = a * s9
        X = lambda s_: 1.4 + s_ * 13.2 / 60
        tp = tipping_log10()
        ax.plot([X(0), X(60)], [7.1] * 2, color=GREY, lw=2.4, alpha=ga)
        no, ck = at(t, c_past + 0.1, 0.5), at(t, c_below - 0.1, 0.8)
        if size > tp or no > 0:
            ax.add_patch(mp.Rectangle((X(tp), 6.96), (X(60) - X(tp)) * at(t, c_past + 0.2, 1.3), 0.28, color=RED, alpha=0.85 * ga, lw=0))
        ax.add_patch(mp.Rectangle((X(tp) - (X(tp) - X(0)) * ck, 6.96), (X(tp) - X(0)) * ck, 0.28, color=GREEN, alpha=0.8 * ga, lw=0))
        ax.plot([X(tp)] * 2, [6.75, 7.45], color=YELLOW, lw=3.4, alpha=ga * at(t, c_grow, 0.6))
        glowdot(ax, X(size), 7.1, WHITE, ga, ms=15, zorder=6)
        txt(ax, X(0), 7.75, 'size of the sum', ga * (1 - at(t, c_below - 0.7, 0.5)), size=26, color=GREY)
        txt(ax, 0.5 * (X(0) + X(tp)), 7.75, 'all checked', ck * a, size=28, color=GREEN, ha='center')
        txt(ax, 0.5 * (X(0) + X(tp)) - 0.35, 6.5, 'three fourth powers: Fermat', at(t, cue(B, 9, 'but for three') - 0.1, 0.6) * ck * a, size=22, color=GREY, ha='center')
        txt(ax, 0.5 * (X(tp) + X(60)), 7.75, 'impossible', no * a, size=28, color=RED, ha='center')
        txt(ax, 14.6, 6.35, 'every exponent four or more', ga * no, size=22, color=GREY, ha='right')
        txt(ax, X(tp), 6.3, r'$2^{74}$', ga * at(t, c_grow, 0.6), size=30, color=YELLOW, ha='center')


def scene_hex(ax, t, B):
    c0 = cue(B, 9, 'Cubes')
    a = at(t, c0 - 0.2, 0.6) * (1 - at(t, B.s(10) - 0.35, 0.5))
    if a <= 0:
        return
    hx = at(t, cue(B, 9, 'on a hexagonal') - 0.5, 1.0)          # the square grid leans over into the hexagonal one
    th = 1.15 * max(0.0, t - c0)
    roots_circle(ax, a, 4, 1 - hx, th)
    roots_circle(ax, a * hx, 6, 1.0, None)
    base = grid_lines(ax, a, hx, [1] * 6)
    spinning(ax, a, base, th)
    txt(ax, GX_, 8.15, 'six lines', a * at(hx, 0.5, 0.5), size=28, color=GOLD, ha='center')


# ------------------------------------------------------------------------------------------------------- beat 10: the digits

def digits(n, p, k):
    return [(n // p ** j) % p for j in range(k)][::-1]


def scene_digits(ax, t, B):
    a = at(t, B.s(10) - 0.1, 0.6)
    if a <= 0:
        return
    c_ag, c_dig, c_wr, c_next, c_that = (cue(B, 10, w) for w in ('agreeing', 'more digits', 'written in', 'The next', 'exactly that'))
    txt(ax, 8.95, 8.0, 'written in threes', a * at(t, c_wr - 0.1, 0.5), size=28, color=GREY, ha='center')
    for (x, y), t0, t1, yc in (((A0, B0), B.s(10) - 0.1, c_ag - 0.1, 6.1), ((103, 22), c_wr + 0.3, c_next - 0.2, 2.65)):
        ap = at(t, t0, 0.6)
        da, db = digits(x, 3, 5), digits(y, 3, 5)
        same = 0
        while same < 5 and da[4 - same] == db[4 - same]:
            same += 1
        beat_ = math.sin(math.pi * min(1.0, max(0.0, (t - c_that) / 1.0)))
        for j in range(5):
            X = 6.45 + 1.25 * j
            q = at(t, t1 + 0.5 * (4 - j), 0.4) if j >= 5 - same else 0
            if q > 0:
                g = 0.06 * math.sin(math.pi * min(1.0, max(0.0, (t - t1 - 0.5 * (4 - j)) / 0.6))) + 0.05 * beat_
                ax.add_patch(mp.FancyBboxPatch((X - 0.46 - g, yc - 1.14 - g), 0.92 + 2 * g, 2.28 + 2 * g, boxstyle='round,pad=0.02,rounding_size=0.16', fc=GOLD, ec='none',
                                               alpha=(0.30 + 0.25 * beat_) * a * ap * q))
            lead0 = [all(v == 0 for v in d[:j + 1]) and j < 4 for d in (da, db)]
            for d, dy, l0 in ((da, 0.58, lead0[0]), (db, -0.58, lead0[1])):
                txt(ax, X, yc + dy, str(d[j]), a * ap * lerp(0.25 if l0 else 1, 1, q), size=48, color=mix(WHITE, GOLD, q), ha='center', slide=0)
        for n_, dy in ((x, 0.58), (y, -0.58)):
            txt(ax, 4.2, yc + dy, str(n_), a * ap, size=42, color=YELLOW, ha='right')
            txt(ax, 5.0, yc + dy, '=', a * ap, size=32, color=GREY, ha='center')
        for j in range(same):                               # the pin's depth: one bead per digit of agreement
            q = at(t, t1 + 0.5 * j, 0.4)
            bead(ax, 13.5, yc - 1.12 + 0.75 * j, 3, 0.36, a * ap * q)


def draw(fig, t, B):
    carry(fig, 'p2_grh', t)
    ax = cam(fig)
    heading(ax, TITLE, at(t, 0.7, 0.6) * (1 - at(t, B.s(1) - 0.2, 0.5)), size=28)
    scene_suspect(ax, t, B)
    scene_plane(ax, t, B)
    scene_torus(ax, t, B)
    scene_two(ax, t, B)
    scene_grid(ax, t, B)
    scene_budget(ax, t, B)
    scene_tip(ax, t, B)
    scene_hex(ax, t, B)
    scene_digits(ax, t, B)
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
