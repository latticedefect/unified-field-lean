"""The generalised Riemann hypothesis: a surplus of one kind of prime, multiplied by the square root of links and turned into a lattice too
small to exist. The viewer should come away with the mechanism: whole numbers hold a volume up and dividing out primes pushes it down; at
each link of the proof's chain the numbers grow like a factorial (every prime once) and the primes of one kind divide back out twice over; so
the race between the two kinds is what is left, once per link, and a zero off the line would press the volume's ceiling through its floor.

The proof, last step first (N = `Ports/GrhCompact/New`):
 1. A zero rho right of the line is a pole of the transform of R(e^v), R = the weighted count of the non-split primes in one class less its
    expected value; so R(x) > x^(beta - 1) for arbitrarily large x, for every beta in (1/2, Re rho) -> N/Endgame/PrimeError.lean `primeError`,
    `isPolar_primeError`; Lib/Analytic/Landau/PolarLandau.lean `IsPolar.landau`; N/Endgame/OneSidedCriterion.lean `entireL_ne_zero_of_primeError_le`.
 2. R enters m times. In each of the m theta lifts of the definite chain the values are jets (Taylor coefficients) of theta functions of order
    about a: at infinity their square is of size a! (`Data.jetSize`), and at every prime p that does not split it is divisible by p to
    about 2a/p (N/Curve/LiveSum.lean `localAsk`, `gain`; N/Curve/JetDivisibility.lean); log a! has every prime power once, the depth has the
    non-split ones twice, and the difference is the main amount less R -> N/Columns/LocalStatement.lean `weylNormSq_Bmu_le`,
    `exists_indexDvd_Bmu_divisible`; gains add along the chain, N/Columns/ChainValuation.lean `gaugeLe_chain`; `Data.remainder_eq`.
 3. Ceiling: divided by those primes, nearly a basis of the rows (forms on an indefinite unitary group) is integral with small index at every prime
    and of covolume at most exp(n (h - m R + small)) at infinity -> N/Endgame/ShortAndEnough.lean `short_forms`, `enough_forms`, `heightPerRow_le`;
    N/Endgame/LongForms.lean `exists_family_covolumeSq_le`; the link between the two chains is N/Seesaw/SeesawTheorem.lean `Data.seesaw`.
 4. Floor: the volume z(theta) of the other chain is a product of m single-lift volumes; with a twist theta chosen for each prime, 1 is written as
    (z(theta)/z(1))^2 times (z(1)^2/z(theta)^2), of heights at most 2 (V + 2 delta + small) and 2 D (small - h) -> N/Rows/RowVolume.lean
    `volume_iota_eq_prod_liftVolume`, N/Rows/LiftVolumeHeight.lean `heightLe_liftVolume_ratio`, N/Heights/OneDeterminant.lean `one_determinant`,
    N/Endgame/LongForms.lean `integral_forms_long`.
 5. The number 1 has height >= 0 (product formula: its sizes at infinity and at all the primes cannot add up to less than nothing), so
    h <= h - m R + small, that is m R <= small with m >= sqrt(x), against 1 -> N/Heights/Heights.lean `HeightLe.nonneg`, `log_product_formula`;
    N/Main.lean `star_inequality`, `eventually_primeError_le_rpow`, `New.grh`.

Claims of the picture:
- "Of these three proofs, this one came first, in November": the three are this one, OpenAI's and that of Alpöge, an anonymous collaborator and Claude (the two sections
  before). Alpöge's Lean proof of this theorem: 20 November 2026 -> p1_burst; Ports/GrhCompact/NOTICE (the port is a rewriting of it, its five main statements unchanged);
  the other two were out on 7 December (Alpöge and others) and 12 December (OpenAI) -> math.mit.edu/~drew (alpoge-anon-claude, erh)
- In the race neither kind leads by much more than the square root: "much more" is a constant times log squared -> Vendor/Whole/Dec26/PrimesInAP/PrimesInAP.lean:462
  `psiAP_bound_uniform` (one constant for every modulus), Dec26/NFExplicit/VonKochTests.lean:61 `prime_race_four` (the race on screen, primes counted by their
  logarithm, their powers with them); the factor is written on the corridor.
  The curve drawn, here as in beat 1, is not the bare lead but the smoothed surplus the proof uses, R(x) sqrt(x): each prime power n weighed by 1/n - 1/x, blue less gold
- A prime 4k + 1 is the squared length of an arrow of the square grid, a prime 4k + 3 never is -> classical (Fermat). 2 is left out: it is
  reached and belongs to neither class. The proof's kinds are the primes that split or do not split in Q(sqrt(-d)), d a prime 7 mod 8, within a
  class mod N0; the square grid (d = 4) is the picture's stand-in. Blue = no arrow reaches it = does not split.
- The surplus drawn is R(x) sqrt(x) by the definition of `primeError` with the character mod 4: from the primes up to two million, and from the
  zeros of zeta and L(chi_4) (PARI) beyond and for the what-if; a zero rho enters with size 1/(rho (1 - rho)), as in `isPolar_primeError`.
- Two independent arrows with whole-number entries span at least one tile, since their determinant is a non-zero whole number -> classical; it is
  step 5 in the plane (the size at infinity of a non-zero whole number pays for its depth at the primes).
- The half-sized patch with entries one half, and the red patches, are what cannot be -> the same statement; pictures of an impossibility
- The box that opens one direction after another stands for "a vast number of dimensions" (it stops at eight) -> schematic drawing
- Two roads -> `Data.seesaw`: definite spaces X_0, ..., X_m then restriction to Y_m (`Data.Bmu`), or a Poincare series to the indefinite Y_0 and up
  the chain Y_0, ..., Y_m (`liftChainY`), Y_m definite. The saddle unbends: the negative directions of Y_j are the numbers k + j, k + j + 2, ...
  below k + m, one fewer at every second link, none at Y_m -> N/Exchange/GridParameters.lean:48 `signsY`. Drawn as one direction turning
  over: schematic.
- The two columns: the bricks are log p (1/n - 1/x) for the prime powers n = p^e <= x, once each on the left; on the right those with chi(n) = -1
  twice, powers of 2 once, chi(n) = 1 not at all (`lambdaClass`). The hatched brick is the rest of the expected amount, log x - const, which the
  proof pays with the period and the level prime (`mainAsk`, `chowlaSelbergConst`, `heightPerRow_le`). Right less left is R(x), exactly.
- The number of links lies between sqrt(x) and 2 sqrt(x) -> N/Data/AdmissibleData.lean `m_mem`; drawn sqrt(x), rounded. The ceiling falls by R(x) at each
  link: computed. The height of the room stands for the error terms (a small power of x) and is schematic; said on screen.
- In beat 1 the window slides on to larger numbers (e^5.7 to about e^24), the curve computed from the zeros throughout
- A stray pair makes R too large again and again; the x shown is one where its wave peaks -> computed; step 1.
- No zero of any Dirichlet L-function right of the line -> `New.grh`, `RH.generalized_riemann_hypothesis`.
- From link to link the lattice's lines move by at most one step at each chosen prime -> N/Seesaw/LinesStep.lean `Grading.HasNearLines.step`. That
  step (Kneser's) is a product of this proof's group elements -> `Vendor/Whole/Dec24/PlaneJoins/SplittingSpace.lean:800 spStep_moves`. The
  step drawn: the square grid turned by (3 + 4i)/5 shares with itself the sublattice (2 + i), one point in five, a line of the grid mod 5 -> computed.
Changed from the last cut: the chain, the sphere, the saddle and the two red walls were symbols with nothing moving them. Now each wall is what
one road does, the ceiling moves by the computed surplus, and the reason one link loses is on screen: a factorial against one kind of prime.
Changed 27 December (script edit): room to breathe; "it's proved" ends beat 8, and the bound on the race is beat 9 (the step is now beat 10).
Brought up to date 26 December: which proof came first; the bound on the race that opens the section, at the end of beat 8.
Refined: the last section's lattice squares up into the grid; one prime too many is tried and springs back; a line runs up the two columns as
they cancel; every timing hangs on a word.
"The volume of the whole chain is pinned" was loose: what is pinned is the volume of one lattice, reached along two chains.
"""
import numpy as np
from engine import cue as word_at
from kit import *
from sec.p2_tensor import Stage

TITLE = 'GRH: a volume pinned from both sides'
BEATS = [
    "Of these three proofs, this one came first, in November. Take the square grid. Some primes are the squared length of an arrow in it. The others never are. Do the two kinds stay level?",
    ("That race has zeros of its own. Put a pair off their line, and the primes no arrow reaches run up a surplus, again and again, "
     "far beyond the square root.", 0.3),
    ("The proof turns that surplus into something impossible. On a grid of whole numbers, two arrows that don't line up always span "
    "at least one tile.", 0.6),
    ("If a prime divides every entry, divide it out: the patch shrinks, and stays on the grid. So primes push a volume down, and "
     "whole numbers hold it up.", 0.7),
    ("The proof does this in a vast number of dimensions, and reaches one lattice by two roads: one through round spaces, one through "
     "a saddle that unbends, link by link, until it's round.", 0.3),
    ("Look at one link of the round road. The numbers in it grow like a factorial, where every prime has its share. What divides "
     "back out has none of the gold, and the blue primes' share twice over. If the two kinds are level, that cancels.", 0.3),
    ("If blue is ahead, each link comes out a hair too small. There are about as many links as the square root of how far you "
     "count, and every one lowers the ceiling on the volume.", 0.3),
    ("The saddle road gives the floor. With every zero on its line, there's room between the two. With a stray pair, the ceiling "
     "falls through.", 0.8),
    ("No lattice fits in there, so there's no stray pair, however you sort the primes by remainder. That's the generalised Riemann "
     "hypothesis, and it's proved.", 0.8),
    ("So in the race we began with, neither kind ever leads by much more than the square root.", 0.5),
    "From link to link, the lattice moves by at most a single step at any one prime. Keep that step in mind: part three is about it. "
    "Next, the same weighing, done with flags.",
]

def cue(B, i, frag):
    """The moment the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


STRIP = '#16202e'
SL, SR, MID = 4.7, 15.35, 4.5
LEAN = 0.25
WALL = 0.30                                  # height of the room, in the units of sqrt(x) R(x): schematic


def prepare(work):
    path = data_path(work, 'p2_grh.npz')
    if os.path.exists(path):
        return
    from sage.all import pari
    import mpmath as mpm
    out = {'ze': np.array([float(v) for v in pari('lfunzeros(1,200)')]), 'zl': np.array([float(v) for v in pari('lfunzeros(-4,200)')])}
    N = 2 * 10 ** 6
    lam, chi = np.zeros(N + 1), (0, 1, 0, -1)
    for p in primes_upto(N):
        q, p = int(p), int(p)
        while q <= N:
            lam[q] = math.log(p) * (1 - chi[q % 4])
            q *= p
    n = np.arange(N + 1)
    n[0] = 1
    A, C = np.cumsum(lam / n), np.cumsum(lam)
    L = lambda s: mpm.mpf(4) ** (-s) * (mpm.zeta(s, mpm.mpf(1) / 4) - mpm.zeta(s, mpm.mpf(3) / 4))
    const = float((L(1 + 1e-6) - L(1 - 1e-6)) / 2e-6 / (mpm.pi / 4)) - float(mpm.euler) - 1
    lx = np.linspace(math.log(100), math.log(N), 9000)
    x = np.exp(lx)
    k = np.floor(x).astype(int)
    out['lx'], out['T'] = lx, np.sqrt(x) * (A[k] - C[k] / x - lx - const)
    np.savez(path, **out)


@lru_cache(maxsize=None)
def D():
    return dict(np.load(data_path(workdir(), 'p2_grh.npz')))


def zwave(lx, b, g):
    """What the zero b + ig of L(chi) and its conjugate add to sqrt(x) R(x)."""
    r = complex(b, g)
    return -2 * np.real(np.exp((b - 0.5 + 1j * g) * lx) / (r * (1 - r)))


@lru_cache(maxsize=4)
def others(l0, l1, n):
    """sqrt(x) R(x) from all zeros but the two lowest of L(chi)."""
    lx = np.linspace(l0, l1, n)
    d = D()
    out = np.zeros(n)
    for g in d['ze']:
        out -= zwave(lx, 0.5, g)
    for g in d['zl'][2:]:
        out += zwave(lx, 0.5, g)
    return lx, out


def pair(lx, lift, d):
    """The two lowest zeros of L(chi): `lift` 1 = where they are, 0 = met; then `d` apart, one to each side."""
    z = D()['zl']
    gm = (z[0] + z[1]) / 2
    if d > 0:
        return zwave(lx, 0.5 + d, gm) + zwave(lx, 0.5 - d, gm)
    return zwave(lx, 0.5, gm + (z[0] - gm) * lift) + zwave(lx, 0.5, gm + (z[1] - gm) * lift)


@lru_cache(maxsize=None)
def peaks():
    """Points x where the computed surplus peaks: three for the honest room, one where the stray pair would peak."""
    d = D()
    out = []
    for lo, hi in ((150, 320), (1000, 3000), (1e4, 3e4)):
        m = (d['lx'] >= math.log(lo)) & (d['lx'] <= math.log(hi))
        i = np.nonzero(m)[0][d['T'][m].argmax()]
        out.append((float(d['lx'][i]), float(d['T'][i])))
    m = np.nonzero((d['lx'] >= math.log(4e5)) & (d['lx'] <= math.log(1.1e6)))[0]
    lx = d['lx'][m]
    extra = pair(lx, 0, LEAN) - pair(lx, 1, 0)
    j = (d['T'][m] + extra).argmax()
    out.append((float(lx[j]), float(d['T'][m][j])))
    return out


def strip(ax, x0, x1, y0, y1, a, line, g=20.0):
    """The strip of L(chi), heights -g to g; returns X(b), Y(h)."""
    X = lambda b: x0 + (x1 - x0) * b
    Y = lambda h: y0 + (y1 - y0) * (h + g) / (2 * g)
    ax.add_patch(mp.Rectangle((x0, y0), x1 - x0, y1 - y0, color=STRIP, alpha=a, lw=0, zorder=1))
    for b in (0, 1):
        ax.plot([X(b)] * 2, [y0, y1], color=DIM, lw=1.2, alpha=a, zorder=1.5)
    if line > 0.5:
        glow(ax, [X(0.5)] * 2, [y0, y1], YELLOW, a * line, lw=2.4, zorder=2)
    else:
        ax.plot([X(0.5)] * 2, [y0, y1], color=YELLOW, lw=1.8, alpha=a * line, zorder=2)
    for b, s in ((0, '0'), (0.5, '½'), (1, '1')):
        ax.text(X(b), y0 - 0.28, s, color=YELLOW if b == 0.5 else GREY, fontsize=22, ha='center', va='center', alpha=a)
    return X, Y


def zeros_on(ax, X, Y, a, lift, d, g=20.0):
    z = D()['zl']
    gm = (z[0] + z[1]) / 2
    for h in z[2:]:
        if h < g:
            for sg in (1, -1):
                glowdot(ax, X(0.5), Y(sg * h), WHITE, a, ms=7, r=2)
    for sg in (1, -1):
        if d > 0:
            glowdot(ax, X(0.5 + d), Y(sg * gm), RED, a, ms=12)
            glowdot(ax, X(0.5 - d), Y(sg * gm), PURPLE, a, ms=12)
        else:
            for h in z[:2]:
                glowdot(ax, X(0.5), Y(sg * (gm + (h - gm) * lift)), WHITE, a, ms=8 + 3 * (1 - lift), r=2)
    if d > 0:
        r, y = X(0.5 + d) - X(0.5), Y(gm) + 0.24
        for s in (1, -1):
            ax.add_patch(mp.FancyArrowPatch((X(0.5) - s * r, y), (X(0.5) + s * r, y), arrowstyle='-|>', mutation_scale=13, lw=1.8, color=WHITE,
                                            alpha=a * ease(d / 0.04), zorder=6, connectionstyle=f'arc3,rad={-0.5 * s}'))


# --------------------------------------------------------------------------------------------------------------------- the beats

def scene_grid(ax, t, B):
    """Beat 0: a circle of squared radius n grows over the grid; at a prime it either meets grid points or misses them all."""
    s, e = B.s(0), B.e(0)
    a = at(t, 0.05, 0.4) * (1 - ease((t - e + 0.1) / 0.6))
    if a <= 0:
        return
    t_sq, t_oth, t_lev = cue(B, 0, 'squared length') + 0.2, cue(B, 0, 'The others') - 0.1, cue(B, 0, 'Do the two') - 0.1
    t_take = cue(B, 0, 'Take the') - 0.1
    T = (t_take + 0.3, t_sq, t_oth, t_oth + 1.0, t_lev, e - 0.2)
    first = at(t, cue(B, 0, 'three proofs') - 0.1, 0.5) * (1 - at(t, t_take, 0.5))      # the three proofs, by date
    if first > 0:
        X = lambda day: 9.9 + 5.4 * day / 61                               # days since 1 November
        ax.plot([X(0), X(61)], [4.6, 4.6], color=DIM, lw=2.5, alpha=first, zorder=3)
        for day, c in ((19.5, YELLOW), (36.5, PURPLE), (41.5, TEAL)):
            q = at(t, cue(B, 0, 'came first') - 0.35, 0.4) if c == YELLOW else 0.75
            glowdot(ax, X(day), 4.6, c, first * q, ms=17 + 7 * math.exp(-1.6 * max(0.0, t - cue(B, 0, 'came first'))) if c == YELLOW else 12, r=3 if c == YELLOW else 1, zorder=5)
        txt(ax, X(46), 5.25, 'the last two', first, size=24, color=GREY, ha='center')
        txt(ax, X(17), 5.25, 'this one', first * at(t, cue(B, 0, 'came first') - 0.35, 0.4), size=30, color=YELLOW, ha='center')
        txt(ax, X(15), 4.02, 'November', first, size=24, color=GREY, ha='center')
        txt(ax, X(45.5), 4.02, 'December', first, size=24, color=GREY, ha='center')
    n = keyed(t, list(zip(T, (2.2, 5.4, 6.3, 11.6, 14.5, 47.0))))
    cx, cy = 5.0, 4.45
    u = keyed(t, list(zip(T, (1.30, 1.18, 1.14, 0.90, 0.84, 0.51))))
    K = int(4.6 / u) + 1
    g = np.arange(-K, K + 1)
    gx, gy = np.meshgrid(g, g)
    r2 = gx ** 2 + gy ** 2
    m = np.hypot(gx, gy) * u <= 4.1
    w = ease((t - 0.5) / 1.2)
    if w < 1:                                                               # the last section's lattice turns to face us and squares up
        st = Stage(tilt=0.85 * (1 - w), yaw=0.5 * (1 - w), cx=lerp(8.0, cx, w), cy=lerp(4.5, cy, w), sc=lerp(1.05, u, w), persp=0.04 * (1 - w))
        M = lerp(np.array([[1.0, 0.0], [0.35, 0.95]]), np.eye(2), w)
        a0 = 1 - ease((t - e + 0.1) / 0.6)
        Q = np.column_stack([gx.ravel(), gy.ravel()])
        d = np.hypot(*Q.T)
        X, Y = st(*(Q @ M).T)
        col = np.tile(np.append(rgb(mix(GOLD, DIM, w)), 1.0), (len(Q), 1))
        col[:, 3] = np.where(d * u <= 4.1, lerp(np.clip(1.25 - d / 4.75, 0, 1), 1.0, w), np.clip(1.25 - d / 4.75, 0, 1) * (1 - w)) * a0
        ax.scatter(X, Y, s=(3.5 + 2.5 * u) ** 2, c=col, edgecolors='none', zorder=2)
        x, y = st(*(np.array([[0, 0], [1, 0], [1, 1], [0, 1]]) @ M).T)
        ax.fill(x, y, color=GOLD, alpha=0.28 * (1 - w) * a0, zorder=1.9)
    else:
        ax.plot(cx + u * gx[m], cy + u * gy[m], 'o', ms=3.5 + 2.5 * u, color=DIM, alpha=a, mec='none', zorder=2)
    th = np.linspace(0, 2 * math.pi, 240)
    ps = [int(p) for p in primes_upto(61) if p > 2]
    hit, miss = [], []
    for p in ps:
        on = ease((n - p) / (0.05 * p) + 0.3)
        if on <= 0:
            continue
        gold = p % 4 == 1
        (hit if gold else miss).append((p, on))
        fresh = 1 - ease((n - p) / (0.12 * p + 0.8))
        r = u * math.sqrt(p)
        c = GOLD if gold else BLUE
        if gold:
            k = (r2 == p)
            ax.plot(cx + u * gx[k], cy + u * gy[k], 'o', ms=5 + 3 * u, color=GOLD, alpha=a * on, mec='none', zorder=4)
            ax.plot(cx + u * gx[k], cy + u * gy[k], 'o', ms=(5 + 3 * u) * 2.2, color=GOLD, alpha=a * on * 0.30 * fresh, mec='none', zorder=3.9)
        ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=c, lw=1.2 + 2.6 * fresh, alpha=a * on * (0.25 + 0.75 * fresh), zorder=3)
        if gold and fresh > 0:
            b, c2 = [(i, int(math.isqrt(p - i * i))) for i in range(1, 9) if i * i < p and math.isqrt(p - i * i) ** 2 == p - i * i][0]
            arrow(ax, cx, cy, cx + u * c2, cy + u * b, a * on * fresh, GOLD, lw=3.2, head=20, zorder=6)
    r = u * math.sqrt(n)
    ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=WHITE, lw=1.4, alpha=0.7 * a * at(t, t_take, 0.5), zorder=3.5)
    # the race
    for lane, y, c, name in ((hit, 5.85, GOLD, 'an arrow reaches it'), (miss, 3.25, BLUE, 'no arrow does')):
        q = lerp(0.35, 1.0, at(t, t_oth, 0.5)) if c == BLUE else 1.0           # the blue ones wait for their word
        txt(ax, 9.75, y + 0.95, name, a * q * at(t, t_sq - 0.5 if c == GOLD else t_take + 0.8, 0.5), size=26, color=c)
        ax.plot([9.75, 15.6], [y - 0.45] * 2, color=DIM, lw=1.2, alpha=a * at(t, t_take + 0.3, 0.8))
        for j, (p, on) in enumerate(lane):
            x = 10.10 + 0.72 * j
            ax.add_patch(mp.Circle((x, y), 0.34 * on, color=c, alpha=a * on * q, lw=0))
            ax.text(x, y - 0.02, str(p), color=BG, fontsize=23, ha='center', va='center', alpha=a * on * q, weight='bold')


def scene_race(ax, t, B):
    """Beat 1: the surplus of one kind in the corridor, and what a pair of zeros off the line would do to it."""
    s, e = B.s(1), B.e(1)
    L = e - s
    a = ease((t - s - 0.2) / 0.7) * (1 - ease((t - e + 0.2) / 0.6))
    if a <= 0:
        return
    t_put, t_off = cue(B, 1, 'Put a pair') - 0.2, cue(B, 1, 'off their line') - 0.1
    lift = 1 - ease((t - t_put) / max(0.4, t_off - t_put))
    d = 0.17 * at(t, t_off, 1.2)
    l0 = math.log(300)
    l1 = math.log(1e9)
    span = l1 - l0
    lx, rest = others(l0, l0 + 1.3 * span, 3900)                            # the count goes on: the window slides to larger and larger numbers
    k0 = int(3000 * 0.022 * max(0, t - s - 1.0))
    lx, rest = lx[k0:k0 + 3000], rest[k0:k0 + 3000]
    v = rest + pair(lx, lift, d)
    pos = SL + (SR - SL) * (lx - lx[0]) / span
    k = 1.25 / 0.16
    show = ease((t - s - 0.4) / 1.6)
    y = np.clip(MID + k * v, -0.5, 9.5)
    n = max(2, int(show * len(pos)))
    for sg in (1, -1):
        glow(ax, [SL, SR], [MID + sg * 1.25] * 2, YELLOW, 0.6 * a, lw=2, r=2)
    ax.fill_between([SL, SR], MID - 1.25, MID + 1.25, color=YELLOW, alpha=0.09 * a, lw=0, zorder=1)
    ax.plot(pos[:n], y[:n], color=RED, lw=1.8, alpha=a if d > 0 else 0, zorder=5)
    ax.plot(pos[:n], np.where(np.abs(v) <= 0.16, y, np.nan)[:n], color=GOLD, lw=1.8, alpha=a, zorder=5.1)
    plate = dict(facecolor=BG, edgecolor='none', alpha=0.85 * a * B.q(1, 0.6, 0.8), pad=4)
    txt(ax, SL + 0.1, MID + 1.25 + 0.42, 'more of the blue', a * B.q(1, 0.6, 0.8), size=24, color=BLUE, zorder=8, bbox=plate)
    txt(ax, SL + 0.1, MID - 1.25 - 0.42, 'more of the gold', a * B.q(1, 0.6, 0.8), size=24, color=GOLD, zorder=8, bbox=plate)
    X, Y = strip(ax, 0.95, 3.35, 1.15, 7.75, a, 0.6)
    zeros_on(ax, X, Y, a, lift, d)
    w = ease(d / 0.03)
    txt(ax, 2.15, 8.15, "the race's zeros", a * (1 - ease(2 * w)), size=24, ha='center')
    txt(ax, 2.15, 8.12, 'what if', a * w, size=26, color=RED, ha='center')


def grid(ax, cx, cy, u, box, a, color=DIM):
    """Grid points of spacing u with origin (cx, cy), inside box = (x0, x1, y0, y1)."""
    x0, x1, y0, y1 = box
    i = np.arange(math.ceil((x0 - cx) / u), math.floor((x1 - cx) / u) + 1)
    j = np.arange(math.ceil((y0 - cy) / u), math.floor((y1 - cy) / u) + 1)
    X, Y = np.meshgrid(cx + u * i, cy + u * j)
    ax.plot(X.ravel(), Y.ravel(), 'o', ms=2.0 + 3.2 * min(1.5, u), color=color, alpha=a, mec='none', zorder=2)


PAIRS = [((4, 1), (1, 3)), ((3, 1), (1, 3)), ((3, 1), (1, 2)), ((2, 1), (1, 2)), ((2, 0), (1, 1)), ((1, 0), (1, 1))]


def gauge(ax, a, level, tiles, shake=0.0):
    """The volume on a logarithmic scale, with its floor at one tile."""
    if a <= 0:
        return
    x, y0, y1 = 14.1, 1.75, 7.3
    Y = lambda v: y0 + (y1 - y0) * v / math.log(48)
    ax.plot([x, x], [y0, y1], color=GREY, lw=2, alpha=a)
    glow(ax, [x - 0.9, x + 0.9], [y0, y0], YELLOW, a * (0.75 + 0.25 * shake), lw=3 + 2 * shake)
    ax.text(x - 1.05, y0 - 0.02, 'one tile', color=YELLOW, fontsize=24, ha='right', va='center', alpha=a)
    y = Y(level)
    ax.add_patch(mp.Polygon([(x + 0.12, y), (x + 0.55, y + 0.22), (x + 0.55, y - 0.22)], closed=True, color=GOLD, alpha=a, zorder=5))
    ax.plot([x, x], [y0, y], color=GOLD, lw=6, alpha=0.8 * a, solid_capstyle='butt', zorder=4)
    ax.text(x - 0.85, max(y, y0 + 0.45), tiles, color=GOLD, fontsize=26, ha='right', va='center', alpha=a)
    ax.text(x, y1 + 0.45, 'volume', color=WHITE, fontsize=24, ha='center', va='center', alpha=a)


def scene_patch(ax, t, B):
    """Beats 2 and 3: the patch two whole-number arrows span; and dividing a prime out of it."""
    s2, s3, e3 = B.s(2), B.s(3), B.e(3)
    a = ease((t - s2 - 0.1) / 0.6) * (1 - ease((t - e3 + 0.2) / 0.6))
    if a <= 0:
        return
    L2, L3 = B.e(2) - s2, e3 - s3
    tr = ease((t - s3 + 0.5) / 1.0)                                      # from beat 2's grid to beat 3's
    # beat 2: arrows step through pairs of grid points
    T0 = cue(B, 2, 'two arrows') - 0.1
    step = (cue(B, 2, 'at least one') + 0.2 - T0) / 5
    f = min(len(PAIRS) - 1.0, max(0.0, (t - T0) / step))
    i = min(len(PAIRS) - 2, int(f))
    w = ease((f - i - 0.35) / 0.5)
    P, Q = np.array(PAIRS[i], float), np.array(PAIRS[i + 1], float)
    V = P + (Q - P) * w
    area = abs(np.linalg.det(V))
    near = PAIRS[i + 1] if w > 0.5 else PAIRS[i]
    tiles = round(abs(np.linalg.det(np.array(near, float))))
    # beat 3: (12, 6), (6, 6), then a 3 and a 2 divided out
    t_d1, t_d2, t_grid, t_push, t_hold = [cue(B, 3, w) - 0.1 for w in ('divide it out', 'the patch shrinks', 'and stays', 'primes push', 'whole numbers hold')]
    d1, d2 = at(t, t_d1, 0.8), at(t, t_d2, 0.8)
    fac = lerp(lerp(6.0, 2.0, d1), 1.0, d2)
    z = t - t_hold - 0.1                                                   # one prime too many: the patch would leave the grid, and springs back
    press = 0.5 * at(t, t_push, 0.8) * (1.0 if z < 0 else math.exp(-7 * z) * math.cos(11 * z))
    fac *= 1 - press
    M = np.array([[1, 0], [1, 1]], float)
    if tr > 0:
        V = V * (1 - tr) + M * fac * tr
        area = abs(np.linalg.det(V))
    zoom = at(t, t_grid - 0.2, 1.3)
    u = lerp(1.25, 0.50, tr) if tr < 1 else math.exp(lerp(math.log(0.50), math.log(1.55), zoom))
    ox, oy = lerp(2.6, 1.6, tr) + 1.6 * zoom, lerp(1.9, 1.9, tr) + 0.6 * zoom
    grid(ax, ox, oy, u, (0.7, 12.0, 0.95, 8.0), a * 0.95)
    # one tile
    ax.add_patch(mp.Rectangle((ox, oy), u, u, color=YELLOW, alpha=0.22 * a, lw=0, zorder=2.5))
    ax.add_patch(mp.Rectangle((ox, oy), u, u, fc='none', ec=YELLOW, alpha=0.9 * a, lw=2, zorder=2.6))
    p0 = np.array([ox, oy])
    A, C = p0 + u * V[0], p0 + u * V[1]
    up = at(t, cue(B, 2, 'On a grid'), 0.8)
    if up > 0:
        A, C = p0 + (A - p0) * up, p0 + (C - p0) * up
        ax.add_patch(mp.Polygon([p0, A, A + C - p0, C], closed=True, color=GOLD, alpha=0.30 * a * up, lw=0, zorder=3))
        ax.add_patch(mp.Polygon([p0, A, A + C - p0, C], closed=True, fc='none', ec=GOLD, alpha=0.6 * a * up, lw=1.6, zorder=3.1))
        arrow(ax, *p0, *A, a * up, GOLD, lw=3.6, head=22, zorder=6)
        arrow(ax, *p0, *C, a * up, BLUE, lw=3.6, head=22, zorder=6)
    # entries, while primes are divided out
    if tr > 0:
        k = 6 if d1 < 0.5 else 2 if d2 < 0.5 else 1
        for (vx, vy), tip, c, dx, dy in (((1, 0), A, GOLD, 0.1, -0.42), ((1, 1), C, BLUE, -0.75, 0.36)):
            ax.text(tip[0] + dx, tip[1] + dy, f'({vx * k}, {vy * k})' if press < 0.25 else f'(½, {"½" if vy else 0})', color=c if press < 0.25 else RED, fontsize=28, ha='left', va='center', alpha=a * tr, zorder=8)
        for q, d in ((3, d1), (2, d2)):
            fl = math.sin(math.pi * d) if 0 < d < 1 else 0
            if fl > 0:
                txt(ax, 2.2, 7.4, f'divide out the {q}', a * min(1, 1.8 * fl), size=32, color=WHITE)
    imp = at(t, cue(B, 2, 'into something') - 0.2, 0.5) * (1 - at(t, cue(B, 2, 'On a grid') - 0.1, 0.5)) * a
    if imp > 0:                                                            # what the surplus will be turned into: a patch smaller than a tile
        w = 1 + 0.06 * math.sin(5 * t)
        q = p0 + u * w * np.array([[0, 0], [0.55, 0.10], [0.75, 0.70], [0.20, 0.60]])
        ax.add_patch(mp.Polygon(q, closed=True, fc=RED, ec=RED, lw=3, alpha=0.7 * imp, zorder=6))
        txt(ax, p0[0] + 1.6 * u, p0[1] + 0.5 * u, 'smaller than one tile?', imp, size=28, color=RED, slide=0, zorder=8)
    ga = a * at(t, T0 - 0.5, 0.6)
    n = tiles if tr < 0.5 else round((6 if d1 < 0.5 else 2 if d2 < 0.5 else 1) ** 2)
    hold = at(t, t_hold, 0.4) * (1 - 0.6 * at(t, t_hold + 0.8, 0.8))
    gauge(ax, ga, math.log(max(1.0, area)), f'{n} tiles' if n > 1 else '', hold)
    pu = at(t, t_push, 0.5) * a
    if pu > 0:                                                             # pressed down from above, held from below
        q = 0.12 * math.sin(6 * t)
        for dx in (-0.55, 0.55):
            arrow(ax, 14.1 + dx, 3.35 + q, 14.1 + dx, 2.45 + q, pu, RED, lw=3.2, head=20)
            arrow(ax, 14.1 + dx, 0.72, 14.1 + dx, 1.12, a * at(t, t_hold, 0.4), YELLOW, lw=3, head=18)


def quad(ax, x, y, size, c, color, a, yaw, cut=True, fine=1.0):
    """The surface up = p^2 + c q^2 over a round patch: a bowl for c > 0, a saddle for c < 0; its level curve in yellow."""
    if a <= 0.01:
        return
    S = Scene3(rot3(yaw, 0.52), x, y - 0.25 * size, size)
    r, th = np.meshgrid(np.linspace(0, 1, int(8 * fine) + 1), np.linspace(0, 2 * math.pi, int(26 * fine) + 1))
    X, Z = r * np.cos(th), r * np.sin(th)
    S.surface(X, 0.75 * (X ** 2 + c * Z ** 2), Z, color, spec=0.25)
    S.draw(ax, a, zorder=4)
    if cut:
        q = 0.42
        ph = np.linspace(0, 2 * math.pi, 181)
        den = np.cos(ph) ** 2 + c * np.sin(ph) ** 2
        rr = np.sqrt(np.where(den > 1e-6, q / np.maximum(den, 1e-6), np.nan))
        rr[rr > 1] = np.nan
        P = S.project(np.stack([rr * np.cos(ph), np.full_like(ph, 0.75 * q + 0.012), rr * np.sin(ph)], axis=-1))
        ax.plot(P[:, 0], P[:, 1], color=YELLOW, lw=2.0 * min(1.3, size / 0.8), alpha=a, zorder=5)


def patch(ax, x, y, w, h, a, color=GOLD, skew=0.35):
    """The lattice, as one leaning cell with its grid points."""
    if a <= 0 or h <= 0:
        return
    k = skew * min(w, 1.2)
    c = [(x - w / 2 - k / 2, y - h / 2), (x + w / 2 - k / 2, y - h / 2), (x + w / 2 + k / 2, y + h / 2), (x - w / 2 + k / 2, y + h / 2)]
    ax.add_patch(mp.Polygon(c, closed=True, color=color, alpha=0.35 * a, lw=0, zorder=6))
    ax.add_patch(mp.Polygon(c, closed=True, fc='none', ec=color, alpha=a, lw=2, zorder=6.1))
    for q in c:
        ax.plot(*q, 'o', color=color, ms=6, alpha=a, mec='none', zorder=6.2)


NR = 7
FLOOR, CEIL = 1.95, 6.0


def road(k, sg):
    """Place of the k-th space on the upper (sg = 1) or lower (sg = -1) road."""
    u = k / (NR + 1)
    return lerp(1.75, 14.25, u), 4.55 + sg * 2.45 * math.sin(math.pi * u) ** 0.8


def box(ax, x, y, s, n, a, turn, color=GOLD):
    """The shadow of a box with n directions (n may be a fraction: the last one is still opening)."""
    if a <= 0:
        return
    m = int(math.ceil(n - 1e-9))
    th = [0.0, 0.5 * math.pi] + [0.5 * math.pi * ((0.618 * k) % 1) + (0.5 * math.pi if k % 2 else 0) for k in range(1, m - 1)]
    V = np.array([[math.cos(q + turn * (k > 1)), math.sin(q + turn * (k > 1))] for k, q in enumerate(th[:m])]) * s
    V[-1] *= ease(n - (m - 1))
    bits = (np.arange(2 ** m)[:, None] >> np.arange(m)) & 1
    P = (bits - 0.5) @ V + [x, y]
    seg = np.concatenate([np.stack([P[bits[:, k] == 0], P[bits[:, k] == 1]], axis=1) for k in range(m)])
    ax.add_collection(LineCollection(seg, colors=color, linewidths=lerp(2.6, 0.9, min(1, (n - 2) / 5)), alpha=a * lerp(1, 0.45, min(1, (n - 2) / 5)), zorder=3))


def scene_roads(ax, t, B):
    """Beat 4: two roads to one lattice, one through round spaces, one through a saddle that unbends link by link."""
    s4, s5 = B.s(4), B.s(5)
    t_reach, t_two, t_rnd, t_sad, t_link, t_unt = [cue(B, 4, w) - 0.15 for w in ('reaches one lattice', 'by two roads', 'one through round', 'one through a saddle', 'link by link', "until it's")]
    a = ease((t - s4 - 0.1) / 0.6) * (1 - ease((t - s5 - 0.1) / 0.7))
    if a <= 0:
        return
    # the tile of the beat before grows one new direction after another; the lattice both roads reach lives there
    t_vast = cue(B, 4, 'a vast number') - 0.3
    n = 2 + 6 * ease((t - t_vast) / max(1.0, t_reach - t_vast))
    q = at(t, t_reach - 0.1, 0.8)
    e = road(NR + 1, 1)
    box(ax, lerp(8.0, e[0], q), lerp(4.5, e[1] + 0.15, q), lerp(1.35, 0.2, q), n, a * (1 - at(t, t_reach + 0.4, 0.4)), 0.25 * (t - s4))
    th = np.linspace(0, NR + 1, 161)
    for sg, c in ((1, TEAL), (-1, PURPLE)):
        P = np.array([road(k, sg) for k in th])
        x, y = partial(P[:, 0], P[:, 1], ease((t - t_two + 0.2) / 1.6))
        ax.plot(x, y, color=c, lw=2.4, alpha=0.8 * a, zorder=2)
    yaw = 0.42 + 0.16 * math.sin(0.7 * (t - s4))
    for k in (0, NR + 1):
        quad(ax, *road(k, 1), 0.92, 1.0, TEAL, a * at(t, t_reach + (0.5 if k == 0 else -0.1), 0.6), yaw)
    end = at(t, t_reach, 0.5) * (1 - at(t, t_two + 0.6, 0.6)) * a                # the one lattice at the end of both
    if end > 0:
        patch(ax, road(NR + 1, 1)[0], road(NR + 1, 1)[1] + 0.15, 0.9, 0.6, end)
    for k in range(1, NR + 1):
        up = at(t, t_rnd + 0.16 * (k - 1), 0.4)
        quad(ax, *road(k, 1), 0.74, 1.0, TEAL, a * up, yaw)
        # each space on the lower road appears bent like the one before it, then gives up some of the bend
        lo = at(t, t_sad + (t_unt + 0.2 - t_sad) / NR * (k - 1), 0.5)
        c0, c1 = -1.0 + 1.8 * (max(k, 2) - 2) / (NR - 1), -1.0 + 1.8 * (k - 1) / (NR - 1)
        c = lerp(c0, c1, lo)
        quad(ax, *road(k, -1), 0.74, c, mix(PURPLE, TEAL, (c + 1) / 2), a * ease(3 * lo), yaw)
    go = keyed(t, [(t_link, 0.0), (B.e(4) + 0.1, NR + 1.0)])
    if go > 0:
        f = min(1.0, 4 * go) * a
        for sg in (1, -1):
            x, y = road(go, sg)
            patch(ax, x, y + 0.15, 0.62, 0.42, f)
        if go >= NR + 0.99:
            glowdot(ax, road(NR + 1, 1)[0], road(NR + 1, 1)[1] + 0.15, GOLD, a * 0.6, ms=30, r=2, zorder=5.5)
    txt(ax, 8, 8.35, 'round all the way', a * at(t, t_rnd, 0.5), size=26, color=TEAL, ha='center')
    txt(ax, 8, 0.92, 'a saddle, unbending', a * at(t, t_sad, 0.5), size=26, color=PURPLE, ha='center')
    txt(ax, 8, 4.55, 'two roads, one lattice', a * at(t, t_two - 0.1, 0.5), size=30, color=WHITE, ha='center')
    txt(ax, 15.4, 0.95, 'shapes: schematic', a * at(t, t_rnd, 0.6), size=20, color=GREY, ha='right')


@lru_cache(maxsize=None)
def bricks():
    """Shares of the prime powers n <= x in one link: (n, log p (1/n - 1/x)), by kind; and the rest of the expected amount."""
    lx, T = peaks()[0]
    x = math.exp(lx)
    kind = {1: [], 3: [], 0: []}
    for p in primes_upto(int(x)):
        q = int(p)
        while q <= x:
            kind[{1: 1, 3: 3}.get(q % 4, 0)].append((q, math.log(p) * (1 / q - 1 / x)))
            q *= int(p)
    for v in kind.values():
        v.sort()
    right = sum(h for _, h in kind[0]) + 2 * sum(h for _, h in kind[3])
    left = right - T / math.sqrt(x)                                      # the expected amount: log x - const
    return kind, left - sum(h for v in kind.values() for _, h in v), left, right


def scene_link(ax, t, B):
    """Beats 5 and 6 (start): one link. Left, what a factorial holds: every prime once. Right, what divides out: the blue primes twice."""
    s5, s6 = B.s(5), B.s(6)
    t_num, t_ev, t_div, t_none, t_tw, t_if, t_can = [cue(B, 5, w) - 0.15 for w in ('The numbers in', 'where every prime', 'What divides', 'has none of', "and the blue primes'", 'If the two', 'that cancels')]
    t_blue, t_hair, t_there = [cue(B, 6, w) - 0.15 for w in ('If blue is', 'a hair', 'There are about')]
    a = ease((t - s5 - 0.2) / 0.7) * (1 - at(t, t_there - 0.2, 0.6))
    if a <= 0:
        return
    txt(ax, 15.4, 8.45, "the square grid stands in for the proof's own number systems", a * ease((t - s5 - 1.6) / 0.8) * (1 - ease((t - s6 + 0.4) / 0.4)),
        size=20, color=GREY, ha='right')
    kind, rest, left, right = bricks()
    U = 5.75 / left
    base, wd = 1.55, 1.9
    # the round space of this link comes forward and steps aside
    z = ease((t - s5) / 1.6)
    x0, y0 = road(3, 1)
    quad(ax, lerp(x0, 2.35, z), lerp(y0, 5.6, z), lerp(0.74, 1.55, z), 1.0, TEAL, a, 0.42 + 0.16 * math.sin(0.7 * (t - B.s(4))), fine=1.6)
    txt(ax, 2.35, 3.75, 'one link', a * ease((t - s5 - 0.4) / 0.6) * (1 - at(t, t_ev, 0.5)), size=28, color=TEAL, ha='center')
    xl, xr = 6.3, 10.6
    ax.plot([xl - 1.4, xr + 1.4], [base, base], color=GREY, lw=2, alpha=a * z)
    grow = keyed(t, [(t_num, 0.0), (t_ev + 1.4, 1.0)])
    fly = keyed(t, [(t_div + 0.3, 0.0), (t_tw + 0.6, 0.55), (t_if - 0.1, 1.0)])
    # when they are level the two columns cancel, brick against brick: a line runs up both, and what is under it is spent
    lv = base + left * U * ease((t - t_if - 0.2) / max(1.0, t_can + 0.5 - t_if))

    def brick(x, y, h, c, al, label=None, hatch=None):
        if al <= 0 or h <= 0:
            return
        if t > t_if:
            al *= 1 - 0.72 * ease((lv - y - h / 2) / 0.25)
        ax.add_patch(mp.Rectangle((x - wd / 2, y), wd, h, fc=c, ec=BG, lw=min(1.6, 14 * h), alpha=al, zorder=4, hatch=hatch))
        if label and h > 0.33:
            ax.text(x, y + h / 2 - 0.01, label, color=BG, fontsize=min(24, 66 * h), ha='center', va='center', alpha=al, weight='bold', zorder=5)

    # left: grey, blue, gold, then the hatched rest
    y = base
    order = [(q, h, GREY) for q, h in kind[0]] + [(q, h, BLUE) for q, h in kind[3]] + [(q, h, GOLD) for q, h in kind[1]]
    n = len(order)
    tops, y_blue = [], None
    for i, (q, h, c) in enumerate(order):
        tops.append(y)
        drop = ease(grow * 1.6 - 0.6 * (y - base) / (left * U))
        brick(xl, y + 1.1 * (1 - drop), h * U, c, a * drop, str(q))
        y += h * U
    yg = y
    brick(xl, y, rest * U, DIM, a * ease((grow - 0.85) / 0.15), None, '///')
    # right: grey once, blue twice; each brick is a copy sliding across
    yr = base
    seq = [(q, h, GREY, tops[i], 0.0) for i, (q, h) in enumerate(kind[0])]
    off = len(kind[0])
    seq += [(q, h, BLUE, tops[off + i], 0.15) for i, (q, h) in enumerate(kind[3])]
    seq += [(q, h, BLUE, tops[off + i], 0.55) for i, (q, h) in enumerate(kind[3])]
    for q, h, c, ys, d0 in seq:
        f = ease((fly - d0) / 0.42)
        brick(lerp(xl, xr, f), lerp(ys, yr, f) + 0.5 * math.sin(math.pi * f), h * U, c, a * min(1.0, 3 * f), str(q))
        yr += h * U
    cap = a * at(t, t_num, 0.5)
    ax.text(xl, base - 0.42, 'how it grows', color=WHITE, fontsize=26, ha='center', va='center', alpha=cap)
    ax.text(xr, base - 0.42, 'what divides out', color=WHITE, fontsize=26, ha='center', va='center', alpha=a * at(t, t_div, 0.5))
    mid_b, mid_g = tops[off] + 0.5 * (tops[off + len(kind[3])] - tops[off]), 0.5 * (tops[off + len(kind[3])] + yg)
    lab = a * at(t, t_ev, 0.5) * (1 - at(t, t_div - 0.1, 0.4))
    ax.text(xl - 1.15, mid_b, 'blue', color=BLUE, fontsize=26, ha='right', va='center', alpha=lab)
    ax.text(xl - 1.15, mid_g, 'gold', color=GOLD, fontsize=26, ha='right', va='center', alpha=lab)
    ax.text(xl - 1.15, yg + rest * U / 2, 'a fixed rest', color=GREY, fontsize=22, ha='right', va='center', alpha=a * at(t, t_ev, 0.5))
    ax.text(xr + 1.15, mid_g - 0.5, 'no gold', color=GOLD, fontsize=28, ha='left', va='center', alpha=a * at(t, t_none, 0.4) * (1 - at(t, t_tw, 0.3)))
    b2 = a * at(t, t_tw + 0.4, 0.4)
    ax.text(xr + 1.15, (mid_g + mid_b) / 2, 'blue, twice', color=BLUE, fontsize=28, ha='left', va='center', alpha=b2 * (1 - ease((t - s6 + 0.2) / 0.4)))
    # level
    ytop = base + left * U
    ln = at(t, t_if, 0.4) * a
    glow(ax, [xl - wd / 2 - 0.15, xr + wd / 2 + 0.15], [min(lv, ytop)] * 2, YELLOW, ln, lw=2.6, r=2, zorder=6)
    # the lens: the tops of the two columns, eighty times larger
    ln = at(t, t_blue + 0.1, 0.6)
    if ln > 0:
        cx, cy, R = 14.0, 6.55, 1.3 * ln
        gap = 80 * (right - left) * U * at(t, t_blue + 0.7, 0.8)
        ax.plot([xr + wd / 2, cx - 0.8 * R], [ytop, cy + 0.6 * R], color=GREY, lw=1.2, alpha=a * ln, zorder=6)
        ax.plot([xr + wd / 2, cx - 0.8 * R], [ytop, cy - 0.6 * R], color=GREY, lw=1.2, alpha=a * ln, zorder=6)
        disc = mp.Circle((cx, cy), R, fc='#10141f', ec=WHITE, lw=2.4, alpha=a * ln, zorder=7)
        ax.add_patch(disc)
        for x1, x2, top, c in ((cx - R, cx - 0.06, cy - 0.35, DIM), (cx + 0.06, cx + R, cy - 0.35 + gap * ln, BLUE)):
            r = mp.Rectangle((x1, cy - R), x2 - x1, top - cy + R, fc=c, alpha=a * ln, lw=0, zorder=7.1)
            ax.add_patch(r)
            r.set_clip_path(disc)
        hl, = ax.plot([cx - R, cx + R], [cy - 0.35] * 2, color=YELLOW, lw=2, alpha=a * ln, zorder=7.2)
        hl.set_clip_path(disc)
        if gap > 0.1:
            arrow(ax, cx - 0.35, cy - 0.35, cx - 0.35, cy - 0.35 + gap * ln * (1 + 0.10 * math.sin(6 * t)), a * ln, RED, lw=3, head=16, zorder=7.4)
        ax.text(cx, cy - 1.80, 'the surplus,\n80 times larger', color=RED, fontsize=23, ha='center', va='center', alpha=a * ln, linespacing=1.1)


def scene_room(ax, t, B):
    """Beats 6 (end) to 8 (start): every link lowers the ceiling by its surplus; the other road is the floor; a stray pair makes them cross."""
    s6, s7, s8 = B.s(6), B.s(7), B.s(8)
    t_there, t_low = cue(B, 6, 'There are about') - 0.1, cue(B, 6, 'on the volume')
    t_flo, t_ev, t_room, t_str, t_falls = [cue(B, 7, w) - 0.15 for w in ('gives the floor', 'With every zero', "there's room", 'With a stray', 'the ceiling')]
    t_so, t_how = cue(B, 8, "so there's no") - 0.1, cue(B, 8, 'however you') - 0.1
    a = at(t, t_there, 0.7) * (1 - at(t, t_how - 0.2, 0.6))
    if a <= 0:
        return
    left, right = SL, SR - 0.2
    pk = peaks()
    stage = keyed(t, [(t_ev, 0.0), (t_str - 0.1, 3.0)])
    lx = float(np.interp(stage, range(4), [p[0] for p in pk]))
    total = float(np.interp(stage, range(4), [p[1] for p in pk]))
    m = int(round(math.exp(lx / 2)))
    lift = 1 - keyed(t, [(t_str, 0.0), (t_str + 0.4, 1.0), (t_so + 0.7, 1.0), (t_so + 1.0, 0.0)])
    d = LEAN * keyed(t, [(t_str + 0.4, 0.0), (t_falls + 1.1, 1.0), (t_so, 1.0), (t_so + 0.7, 0.0)])
    if lift < 1 or d > 0:
        total += float(pair(np.array([lx]), lift, d)[0] - pair(np.array([lx]), 1, 0)[0])
    unit = (CEIL - FLOOR) / WALL
    fall = keyed(t, [(t_there + 0.2, 0.0), (B.e(6) + 0.1, 1.0)])         # how far along the chain we have come
    fl = at(t, t_flo - 0.3, 0.9)                                         # the floor arrives

    def ceil(share):
        j = np.floor(np.minimum(share, fall) * m + 1e-6) if m < 90 else np.minimum(share, fall) * m
        return CEIL - unit * total * j / m
    sh = np.linspace(0, 1, 1400)
    X, Yc = lerp(left, right, sh), ceil(sh)
    broken = Yc[-1] < FLOOR
    ax.fill_between(X, FLOOR, np.maximum(Yc, FLOOR), color=GOLD, alpha=0.08 * a * fl, lw=0, zorder=1)
    if broken:
        ax.fill_between(X, np.maximum(Yc, 1.0), FLOOR, where=Yc < FLOOR, color=RED, alpha=0.40 * a, lw=0, zorder=2)
        ax.plot(X, np.where((Yc < FLOOR) & (Yc > 1.0), Yc, np.nan), color=RED, lw=3, alpha=a, zorder=5)
    seen = sh <= max(fall, 1e-3) if fall < 1 else np.ones_like(sh, bool)
    glow(ax, X[seen], np.where(Yc >= FLOOR, Yc, np.nan)[seen], TEAL, a, lw=3.2, zorder=5)
    glow(ax, [left, lerp(left, right, fl)], [FLOOR] * 2, YELLOW, a * fl, lw=3.2, zorder=4)
    # the links hang from the ceiling, and at each one a hair comes off
    lk = a * (1 - ease((m - 40) / 40))
    if lk > 0:
        yaw = 0.42 + 0.16 * math.sin(0.7 * (t - B.s(4)))
        for j in range(1, m + 1):
            age = fall * m - j
            if age < -0.6:
                continue
            xj, yj = lerp(left, right, j / m), float(ceil(j / m))
            on = lk * ease((age + 0.6) / 0.6)
            quad(ax, xj - 0.5 * (right - left) / m, yj + unit * total / m + 0.30, 0.24, 1.0, TEAL, on, yaw, cut=False, fine=0.7)
            if 0 <= age < 2.5 and fall < 1:
                arrow(ax, xj, yj + 0.75, xj, yj + 0.10, on * (1 - age / 2.5), RED, lw=2.4, head=13, zorder=6)
        # the other road under the floor, its saddle unbending
        for k in range(1, NR + 1):
            c = -1.0 + 1.8 * (k - 1) / (NR - 1)
            quad(ax, lerp(left, right, (k - 0.5) / NR), FLOOR - 0.36, 0.30, c, mix(PURPLE, TEAL, (c + 1) / 2),
                 lk * ease((fl - 0.12 * k) / 0.2), yaw, cut=False, fine=0.8)
    # the lattice has to fit where the two roads meet
    gap = max(0.0, float(ceil(1.0)) - FLOOR)
    if gap > 0.08:
        patch(ax, right - 0.95, FLOOR + gap / 2 + 0.06 * math.sin(2.4 * t) * min(1, gap), 1.0, 0.70 * min(gap, 3.4), a * fl, GOLD if gap > 1.2 else mix(RED, GOLD, gap / 1.2))
    big = 1 - lk / max(a, 1e-6)
    txt(ax, left + 0.1, CEIL + 0.95, 'ceiling: the round road', a, size=26, color=TEAL)
    txt(ax, left + 0.1, FLOOR - (1.0 - 0.5 * big), 'floor: the saddle road', a * fl, size=24, color=YELLOW, zorder=9)
    if broken:                                                             # the lattice would have to stand here, and cannot
        q = a * ease((-Yc[-1] + FLOOR) / 1.5)
        patch(ax, right - 0.95 + 0.07 * math.sin(26 * t), FLOOR + 0.95 + 0.35 * abs(math.sin(3.2 * t)), 1.0, 1.1, q, RED)
    n6 = a * at(t, cue(B, 6, 'the square root') - 0.1, 0.5)
    ax.text(right, 8.2, f'primes up to {int(round(math.exp(lx), -1)):,}:  {m} links', color=WHITE, fontsize=24, ha='right', va='center', alpha=n6)
    txt(ax, right, 7.68, 'height of the room: schematic', a * fl * 0.9, size=20, color=GREY, ha='right')
    X_, Y_ = strip(ax, 0.95, 3.35, 1.15, 7.75, a, 0.6)
    zeros_on(ax, X_, Y_, a, lift, d)
    wh = ease(d / 0.03)
    txt(ax, 2.15, 8.15, "the race's zeros", a * (1 - ease(2 * wh)), size=24, ha='center')
    txt(ax, 2.15, 8.12, 'what if', a * wh, size=26, color=RED, ha='center')
    if broken:
        txt(ax, 11.6, 4.4, 'no room', a * ease((-Yc[-1] + FLOOR) / 1.5), size=40, color=RED, ha='center')


@lru_cache(maxsize=None)
def wheel():
    p = primes_upto(4200).astype(float)
    return p[p > 5]


def scene_wheel(ax, t, B):
    """End of beat 8: the primes sorted by remainder, by several moduli in turn; every allowed spoke fills evenly."""
    e = B.s(9) + 0.1
    t_how, t_gen, t_pr = [cue(B, 8, w) - 0.15 for w in ('however you', "That's the gen", "it's proved")]
    a = at(t, t_how, 0.6) * (1 - ease((t - e + 0.1) / 0.6))
    s_ = max(a, at(t, t_how, 0.6) * (1 - ease((t - B.e(9) + 0.1) / 0.6)))      # the line stays for the race
    if s_ <= 0:
        return
    p = wheel()
    mods = (4, 5, 12)
    f = keyed(t, [(t_how + 0.9, 0.0), (t_how + 1.7, 1.0), (t_gen + 0.7, 1.0), (t_gen + 1.6, 2.0)])
    i = min(1, int(f))
    w = f - i

    def ang(N):
        r = p % N
        jit = ((p * 0.6180339887) % 1 - 0.5) * 0.62 * 2 * math.pi / N
        return math.pi / 2 - 2 * math.pi * r / N + jit
    A0, A1 = ang(mods[i]), ang(mods[i + 1])
    dA = (A1 - A0 + math.pi) % (2 * math.pi) - math.pi
    A = A0 + dA * ease(w) + 0.05 * (t - t_how)
    R = 3.45 * np.sqrt(p / 4200) * max(0.0, at(t, t_how, 1.1)) ** 0.5
    N = mods[int(round(f))]
    cls = sorted(set((p % N).astype(int)))
    pal = [GOLD, BLUE, TEAL, PURPLE]
    for j, c in enumerate(cls):
        k = p % N == c
        ax.plot(8 + R[k] * np.cos(A[k]), 4.45 + R[k] * np.sin(A[k]), 'o', ms=5, color=pal[j % 4], alpha=a, mec='none')
    ax.text(12.4, 6.6, f'by remainders\nof {N}', color=WHITE, fontsize=28, ha='left', va='center', alpha=a, linespacing=1.15)
    txt(ax, 12.4, 2.6, 'proved', a * at(t, t_pr, 0.4), size=36, color=GREEN)
    # the line again, every zero on it
    X_, Y_ = strip(ax, 0.95, 3.35, 1.15, 7.75, s_, 1.0)
    zeros_on(ax, X_, Y_, s_, 1.0, 0.0)
    txt(ax, 2.15, 8.15, 'on the line', s_, size=24, color=YELLOW, ha='center')


def scene_even(ax, t, B):
    """Beat 9: the race of beat 1 again, every zero on the line: it goes on and stays in the corridor (computed from the zeros)."""
    t0, e = B.s(9) - 0.1, B.e(9)
    a = at(t, t0 + 0.2, 0.6) * (1 - ease((t - e + 0.1) / 0.6))
    if a <= 0:
        return
    span = math.log(1e9) - math.log(300)
    l0 = math.log(300)
    lx, rest = others(l0, l0 + 1.3 * span, 3900)
    k0 = min(900, int(3000 * 0.060 * max(0.0, t - t0 - 0.8)))
    lx, rest = lx[k0:k0 + 3000], rest[k0:k0 + 3000]
    v = rest + pair(lx, 1.0, 0.0)
    pos = SL + (SR - SL) * (lx - lx[0]) / span
    n = max(2, int(ease((t - t0 - 0.2) / 1.5) * len(pos)))
    for sg in (1, -1):
        glow(ax, [SL, SR], [MID + sg * 1.25] * 2, YELLOW, a * (0.6 + 0.4 * at(t, cue(B, 9, 'the square root') - 0.2, 0.5)), lw=2.4, r=2)
    ax.fill_between([SL, SR], MID - 1.25, MID + 1.25, color=YELLOW, alpha=0.09 * a, lw=0, zorder=1)
    ax.plot(pos[:n], (MID + 1.25 / 0.16 * v)[:n], color=GOLD, lw=1.8, alpha=a, zorder=5)
    txt(ax, SL + 0.1, MID + 1.67, 'more of the blue', a, size=24, color=BLUE, zorder=8)
    txt(ax, SL + 0.1, MID - 1.67, 'more of the gold', a, size=24, color=GOLD, zorder=8)
    q = a * at(t, cue(B, 9, 'by much more') - 0.1, 0.5)
    txt(ax, SR, 7.35, 'proved: the square root,', q, size=28, color=GREEN, ha='right')
    txt(ax, SR, 6.80, 'up to a slowly growing factor', q, size=26, color=GREEN, ha='right')


def scene_step(ax, t, B):
    """Beat 10: one step, the square grid turned onto the fifth of its points it keeps; the kept points are a line mod 5."""
    s, e = B.s(10), B.e(10)
    L = e - s
    a = ease((t - s - 0.1) / 0.6)
    if a <= 0:
        return
    t_1, t_2, t_fl = cue(B, 10, 'moves by') - 0.1, cue(B, 10, 'Keep that') + 0.1, cue(B, 10, 'done with flags') - 0.5
    cx, cy, u = 8.0, 4.0, keyed(t, [(s, 0.95), (s + 0.4 * L, 0.74)])
    n = 14
    g = np.arange(-n, n + 1)
    x, y = [v.ravel().astype(float) for v in np.meshgrid(g, g)]
    # (3 + 4i)/5 = (2 + i)/(2 - i) carries (2 - i)L onto (2 + i)L; L and its image share (2 + i)L
    z = x + 1j * y
    q = z / (2 + 1j)
    gold = (np.abs(q.real - np.round(q.real)) < 1e-9) & (np.abs(q.imag - np.round(q.imag)) < 1e-9)
    ang = math.atan2(4, 3)
    two = t > t_2 - 0.3                                               # the second link starts from the first one's new grid
    r0 = np.exp(1j * ang) if two else 1.0
    z = z * r0
    turn = ease((t - (t_2 if two else t_1)) / 1.9) * ang
    show = ease((t - s - 0.05 * L) / 0.7) if not two else 1.0
    zz = z * np.exp(1j * turn)

    def pts(v, sel, col, ms, al, zo):
        X, Y = cx + u * v.real[sel], cy + u * v.imag[sel]
        k = (X > 0.4) & (X < 15.6) & (Y > 0.75) & (Y < 8.35)
        ax.plot(X[k], Y[k], 'o', ms=ms, color=col, alpha=al, mec='none', zorder=zo)
    allp = np.ones(len(z), bool)
    done = at(t, (t_2 if two else t_1) + 1.8, 0.5)
    pts(z, allp, DIM, 5, a * (1 - 0.25 * done), 2)
    pts(zz, allp, BLUE, 6, a * show * 0.95, 3)
    pts(z, gold, GOLD, 10, a * show, 4)
    ring = done * (0.55 + 0.45 * math.sin(3 * t))
    if ring > 0:
        pts(z, gold, GOLD, 22, 0.25 * a * ring, 3.9)
    # the tile before and after
    for v, col, zo in ((complex(r0), WHITE, 5), (complex(r0) * np.exp(1j * turn), BLUE, 5.1)):
        c = [0, v, v * (1 + 1j), v * 1j]
        ax.add_patch(mp.Polygon([(cx + u * complex(w).real, cy + u * complex(w).imag) for w in c], closed=True, fc=col, ec=col, lw=2,
                                alpha=a * (0.32 if col == WHITE else 0.45 * show), zorder=zo))
    if 0.05 < turn:
        th = np.linspace(0, turn, 60) + (ang if two else 0)
        r = 2.55 * u
        ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=WHITE, lw=2, alpha=a * (1 - done))
    box = a * ease((t - s - 0.10 * L) / 0.6)

    def label(x, y, st, al, size, col, ha='left'):
        if al > 0:
            ax.text(x, y, st, color=col, fontsize=size, ha=ha, va='center', alpha=al, zorder=9,
                    bbox=dict(facecolor=BG, edgecolor='none', alpha=0.85 * al, pad=5))
    label(0.75, 8.05, 'one step, at the prime 5' if not two else 'the next link, the next step', box, 28, WHITE)
    label(15.3, 8.05, 'kept', a * done * 1.0, 28, GOLD, 'right')
    label(15.3, 7.40, 'new', a * done * 1.0, 28, BLUE, 'right')
    # the kept points as a line with a flag on it
    fl = at(t, t_fl, 0.9)
    if fl > 0:
        v = np.array([2, 1]) / math.sqrt(5)
        v = np.array([v[0] * r0.real - v[1] * r0.imag, v[0] * r0.imag + v[1] * r0.real])
        X0, X1 = -7.6, lerp(-7.6, 7.6, fl)
        glow(ax, [cx + X0 * v[0], cx + X1 * v[0]], [cy + X0 * v[1], cy + X1 * v[1]], GOLD, a * fl, lw=3, zorder=6)
        tip = np.array([cx, cy]) + v * u * math.sqrt(5)
        pole = ease((fl - 0.4) / 0.6)
        ax.plot([tip[0]] * 2, [tip[1], tip[1] + 1.7 * pole], color=WHITE, lw=3, alpha=a * pole, zorder=8)
        xs = np.linspace(0, 1.3, 30)
        wv = 0.09 * np.sin(5 * xs - 5 * (t - s)) * xs
        ax.fill_between(tip[0] + xs, tip[1] + 1.7 * pole + wv - 0.02, tip[1] + 1.7 * pole - 0.75 + wv, color=GOLD, alpha=0.95 * a * pole, lw=0, zorder=8)


def draw(fig, t, B):
    ax = cam(fig)
    heading(ax, 'Sorting primes, and weighing a lattice', at(t, 0.8, 0.6) * (1 - at(t, cue(B, 0, 'The others') - 0.4, 0.5)))
    if t < B.e(0) + 0.6:
        scene_grid(ax, t, B)
    if B.s(1) - 0.1 < t < B.e(1) + 0.5:
        scene_race(ax, t, B)
    if B.s(2) - 0.1 < t < B.e(3) + 0.5:
        scene_patch(ax, t, B)
    if B.s(4) - 0.1 < t < B.s(5) + 1:
        scene_roads(ax, t, B)
    if B.s(5) - 0.1 < t < B.e(6):
        scene_link(ax, t, B)
    if B.s(6) < t < B.e(8):
        scene_room(ax, t, B)
    if B.s(8) < t < B.e(9) + 0.6:
        scene_wheel(ax, t, B)
        scene_even(ax, t, B)
    if B.on(10):
        scene_step(ax, t, B)
