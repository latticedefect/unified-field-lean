"""A gas of primes: one wave of the table taken apart into particles, one kind for each prime, and the question what single thing the pieces belong to.

The viewer should come away knowing why no single clock can hold a wave's hands at the primes: a clock can be tuned to agree with as many of them as
you like, but added up over all the primes at its own pitch the clock's sum runs off, and the wave's own stays put, because the wave's function is an
area under the wave and the wave fades at both ends. What the hands belong to is the wave.

Our wave is the lowest odd note of the table, R = 9.53369526, the one of p3_billiard, in p3_billiard's colours (gold one sign, blue the other). b(n) are its
Hecke-normalised coefficients: b(p) = lambda_p/sqrt p = 2 cos theta_p.

Claims:
- these notes are quantum states of a universe at one point of space (closed, empty, the same everywhere; one choice of quantisation)
  -> Vendor/Whole/Dec24/GravityLaw/Root/Complete.lean:47 evolution_complete, Root/Path.lean:70 RootI
- a gas with a pair for each prime, energy log p, opposite charges (particle and antiparticle); Hartnoll and Yang read each note as one: the pair is
  the gold hand and the blue -> Dec23/ChemicalPotential/ChargedGas.lean, module text and :176 gas_prime; The Conformal Primon Gas at the End of Time, arXiv:2502.02661 (2025), after Julia's primon gas; Vendor/Whole/Dec14/TensorPhysics/TensorPhysics.lean:147 potential_primon
- with one of each pair only: energies add, so primes multiply; every filling is one whole number and every whole number one filling -> classical (unique factorisation)
  Drawn: the filling n is a stack of blocks of heights log p, so its top is at log n
- the weighted sum over the fillings is zeta -> classical (Euler); drawn: bars n^(-s), s between 1.05 and 1.25
- both of each pair, turned by +theta_p and -theta_p: the wave's function -> Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean:339 HeckeWave.euler; drawn: bars b(n) n^(-s), real values
- a real price: the pile has no end exactly when it reaches the energy; for the even state that is at one temperature, the same for every prime
  -> Dec23/ChemicalPotential/ChargedGas.lean:88 pair_summable_iff, :198 photon_condenses. "Light" for the even state is this film's reading, not a theorem
  Drawn: arrow k is z^k with z = 2^(-1/2) e^m at that temperature; m runs along the real line to (log 2)/2, then up the imaginary one to theta_2
- an imaginary price is an angle -> ChargedGas.lean:209 ramanujan_iff_imaginary (an equivalence: |lambda| <= 2 sqrt q iff the price is imaginary)
- the wave falls short of light at every prime: proved -> Dec25/ColeyProblems/RamanujanBianchi.lean:321 lam_lt (|lambda_p| < p + 1, every odd Hecke wave)
- how far off the line it could still be: at most 7/32 of the way to light (Kim and Sarnak's exponent 7/64: classical, not in the Lean); the two circles stray to 0.21
- that it only turns: open, Dec24/GravityLaw/WaveRamanujan/Door.lean:74 RamanujanPetersson; true for this wave at the 1229 primes below 10^4: computed
- Hartnoll and Yang ask how the local characters combine into a global one (their eq. 117) -> as read in
  intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/HARTNOLL_READING.md; a clock of pitch t has the hand t log p at the prime p -> Dec18/TurokCmHartnollMp/Glue.lean:59 gl1_glue
- a clock can meet as many hands as you like, as closely as you like -> Kronecker's theorem (classical), from Dec13/PhaseIndependence/PrimeTouch.lean:73
  log_primes_linearIndependent. Drawn: pitch 21.226 (off by 0.013 at two and three), pitch 30.126 (off by at most 0.122 at two, three, five, seven);
  a ring counts as met within 0.14 radians (eight degrees)
- the two sums: b(p) p^(-1-it) and 2 cos(t log p) p^(-1-it), t = 30.126, all primes below 10^4 (the clock's on to 10^8) -> computed
- why one stays and the other runs: the wave's function is the integral of its slope along the wall x = 0, entire -> Dec22/HartnollAdelic/WaveLambda.lean:131 HeckeWave.lambda;
  a clock's is zeta(s - it) zeta(s + it), with a pole -> WaveNoGlue.lean:49 eisenstein_euler
  It fades up the neck by its Fourier series; z -> 1/conj z, the table's round mirror, swaps the two ends of the wall -> WaveMellin.lean:113 gx_S
- so no clock, at any pitch, for every odd Hecke wave of the table -> WaveNoGlue.lean:90 no_eisenstein, :251 no_global_character (also with a Dirichlet
  character of any level: WaveNoTwist.lean:345 no_twisted_eisenstein)
- the pitch and the hands at the primes give the whole wave -> WaveEuler.lean:315 wave_hasSum, WaveEuler.lean:33 HeckeRec (the recursion that gives b(n) from the b(p)).
  The hands alone fix the wave: Dec24/GravityLaw/WaveRamanujan/MultOneFull.lean:107 multiplicityOne.
  Drawn: the Fourier series with only the n built from the primes so far (after seven still 11 per cent off, all of it low down); with all primes to 479 it
  agrees with the wave to 10^-6 of its height
- the table is a slice of a bigger one, with ten directions -> Dec24/PlaneJoins/AE3Star.lean:89 ae3_in_star (its three mirrors are mirrors of the ten-dimensional
  one: two of the ten walls and E8's highest root), Dec22/HartnollAdelic/AE3Walls.lean:37 pair_eq_pairD; that the big one is M-theory's: Damour and Henneaux,
  cited in WallLattice.lean. The parallel sheets are a schematic drawing
27 December: "light" is the state no step changes, as it is named in Part III (p3_gap); breaths after the fillings, the handful of primes and the area.
"""
import cmath
from engine import cue as word_at
from kit import *
from p4_join import mirror
from sec import p3_billiard as bil

TITLE = 'A gas of primes'
BEATS = [
    ("A gas, made of primes. Take our wave, the lowest note of the table: one quantum state of a universe, at one point of space. Sean Hartnoll and Ming Yang found particles "
     "in it: a pair for each prime, with opposite charges, and the prime's logarithm for their energy."),
    ("Take one of each pair, and stack a few. Energies add, so the primes multiply: two, two and three make twelve. Every filling is a whole number, and every whole number is "
     "one filling.", 0.6),
    ("Let heavy fillings count for less, and add them up: that's Riemann's zeta function. Now count both of each pair, turned opposite ways by the wave's own angle, and you get "
     "the wave's own function."),
    ("Now give a particle a price, and turn it down. At one point, they pile in without end. That's light, the state that no step changes. Turn the price the "
     "imaginary way, and it's only an angle. Each one arrives turned, and the pile curls up."),
    ("Our wave always falls short of light: that's proved, at every prime. That it only ever turns is Ramanujan's bound: true wherever we've looked, and open."),
    ("So each prime holds one hand of the wave, and its mirror image. What single thing do they all belong to? Hartnoll and Yang asked just that. The first guess is a clock: one "
     "thread, wound past the primes at a steady rate."),
    ("Wind it faster, and it meets the hands at two and three. Faster still, the first four. You can match as many as you like, as closely as you like. So no handful of "
     "primes will settle it.", 0.6),
    ("Ask them all. Turn along with the clock, and add one arrow for each prime. The two sums set out together. Then the clock's arrows keep leaning one way, and "
     "it runs off, slowly, forever. The wave's sum stays home.", 0.3),
    ("It can't follow. The wave's function is an area: how steeply the wave leaves its wall, all the way along. It fades up the neck, and the table's mirror swaps the wall's two "
     "ends, so it fades at both. A clock's would blow up. So no clock will do: the project proves it, for every odd note.", 0.7),
    ("What the hands belong to is the wave. Start with nothing but its pitch. Put in the hand at two. At three. At five, and seven. And on, through all the primes. And the whole "
     "pattern grows back.", 0.3),
    ("One wave, on one table. And the table is only a slice of a bigger one, with ten directions. It belongs to M-theory.", 0.3),
]

PCOL = {2: YELLOW, 3: TEAL, 5: PINK, 7: PURPLE}                     # the colours of the blocks; gold and blue are kept for the pair
CLOCK = '#ff9d5c'                                      # the clock: a colour nothing else has here
T1, T2 = 21.226, 30.126                                # pitches of the clock: found by search, see prepare
HOME = 0.14
RINGS = (2, 3, 5, 7, 11, 13, 17, 19, 23)
STAGES = (1, 2, 3, 5, 7, 11, 13, 17, 479)
FX, FY = (-2.05, 2.05), (0.012, 2.3)
YEND = (0.9, 8.1)                                      # the ends of the mirror


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.15) / d)


def lab(ax, x, y, s, a, color=WHITE, size=24, ha='center', va='center', z=12, **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va=va, zorder=z, **kw)


# ================================================================================================================= the data

def factor(n):
    out = []
    for p in primes_upto(1000):
        while n % p == 0:
            n //= int(p)
            out.append(int(p))
        if n == 1:
            return out


def fold_gap(t, lp, th):
    """How far a clock of pitch t is from the nearer hand at each prime."""
    return np.abs(np.abs((t * lp + np.pi) % (2 * np.pi) - np.pi) - th)


def prepare(work):
    path = data_path(work, 'p4_gas.npz')
    if os.path.exists(path):
        return
    import maass
    bil.prepare(work)
    R, c0 = maass.refine(9.5337)
    psi = bil.Wave(R, c0)

    def coef(n):                                                        # Hejhal's second step, one coefficient
        Y = min(0.5, 8.0 / (2 * math.pi * n))
        Q = 9 * n + 24
        xs = (np.arange(Q) + 0.5) / (2 * Q)
        return 2.0 / Q * float(psi(xs, np.full(Q, Y)) @ np.sin(2 * math.pi * n * xs)) / (math.sqrt(Y) * maass.kbess(R, 2 * math.pi * n * Y)[0])

    P = primes_upto(10000)
    b = np.array([coef(int(p)) for p in P])
    rel = max(abs(coef(p * q) - b[list(P).index(p)] * b[list(P).index(q)]) for p, q in ((2, 499), (3, 997), (2, 4999), (7, 1409)))
    lp, th = np.log(P), np.arccos(np.clip(b / 2, -1, 1))
    # every coefficient from the ones at the primes
    N = 479
    bp = dict(zip(P.tolist(), b))
    c = np.zeros(N + 1)
    c[1] = 1.0
    big = np.ones(N + 1, int)
    for n in range(2, N + 1):
        f = factor(n)
        p, e = f[0], f.count(f[0])
        m = n // p ** e
        c[n] = c[p ** e] * c[m] if m > 1 else (bp[p] if e == 1 else bp[p] * c[p ** (e - 1)] - c[p ** (e - 2)])
        big[n] = f[-1]
    # the wave from the primes so far
    xs, ys = np.linspace(*FX, 800), np.linspace(*FY, 450)
    X, Y = np.meshgrid(xs, ys)
    g = psi(X, Y)
    top = np.abs(g).max()
    K = np.zeros((len(ys), N))
    for n in range(1, N + 1):
        m = 2 * math.pi * n * ys < 60
        if m.any():
            K[m, n - 1] = maass.kbess(R, 2 * math.pi * n * ys[m])
    S = np.sin(2 * math.pi * np.outer(np.arange(1, N + 1), xs))
    fields = [np.sqrt(ys)[:, None] * ((K * np.where(big[1:] <= p, c[1:], 0.0)) @ S) / top for p in STAGES]
    whole = float(np.abs(fields[-1] - g / top).max())
    # along the wall x = 0: the wave seen through the logarithm, and its slope across the wall
    u, q = np.linspace(-2.6, 2.6, 760), np.linspace(0.05, math.pi - 0.05, 300)
    U, Q = np.meshgrid(u, q)
    strip = psi(np.exp(U) * np.cos(Q), np.exp(U) * np.sin(Q)) / top
    yy = np.exp(u)
    h = np.zeros_like(u)
    for n in range(1, 200):
        m = 2 * math.pi * n * yy < 60
        if m.any():
            h[m] += c[n] * 2 * math.pi * n * yy[m] ** 1.5 * maass.kbess(R, 2 * math.pi * n * yy[m])
    odd = float(np.abs(h + h[::-1]).max() / np.abs(h).max())
    # the clock's sum past 10^4: a sieve in pieces
    marks, run, s = [10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8], [], 0.0
    base = primes_upto(10000)
    step = 10 ** 6
    pts = np.unique(np.round(np.geomspace(10 ** 4, 10 ** 8, 90)).astype(np.int64))
    got = []
    for lo in range(0, 10 ** 8, step):
        sv = np.ones(step, bool)
        if lo == 0:
            sv[:2] = False
        for p in base:
            sv[max(p * p, (lo + p - 1) // p * p) - lo::p] = False
        pr = lo + np.nonzero(sv)[0]
        l = np.log(pr)
        w = np.cumsum(2 * np.cos(T2 * l) / pr * np.exp(-1j * T2 * l))
        for x in pts[(pts > lo) & (pts <= lo + step)]:
            got.append((x, s + w[np.searchsorted(pr, x, 'right') - 1]))
        s += w[-1]
    print('p4_gas: relations', rel, '| largest |b(p)|', np.abs(b).max(), '| wave from its hands', whole, '| slope odd to', odd,
          '| clocks', fold_gap(T1, lp, th)[:3], fold_gap(T2, lp, th)[:5], '| clock sum at 10^8', s, flush=True)
    np.savez(path, P=P, b=b, th=th, c=c, R=R, xs=xs, ys=ys, fields=np.round(np.clip(np.array(fields), -1.2, 1.2) * 100).astype(np.int8), u=u, q=q,
             strip=strip.astype(np.float32), h=h / np.abs(h).max(), far=np.array([x for x, _ in got], float), farsum=np.array([w for _, w in got]))


@lru_cache(maxsize=1)
def G():
    d = dict(np.load(data_path(workdir(), 'p4_gas.npz')))
    lp = np.log(d['P'])
    d['note'] = np.concatenate([[0], np.cumsum(d['b'] / d['P'] * np.exp(-1j * T2 * lp))])
    d['clock'] = np.concatenate([[0], np.cumsum(2 * np.cos(T2 * lp) / d['P'] * np.exp(-1j * T2 * lp))])
    return d


def wave_colors(g):
    return bil.WAVE(np.clip(0.5 + 0.5 * np.sign(g) * np.abs(g) ** 0.75, 0, 1))


# ======================================================================================================== beats 0 - 2: the box

AX, Y0, SC = 1.75, 1.3, 1.62                            # the energy axis, its zero, units for one of energy
NMAX = 30
cx_ = lambda n: 2.75 + 0.425 * (n - 1)


def part_box(fig, t, B):
    a = 1 - by(t, cue(B, 3, 'Now give') + 0.1, 0.8)
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    c_wave, c_part, c_kind, c_log = (cue(B, 0, f) for f in ('Take our wave', 'found particles', 'a pair for each', 'logarithm'))
    c_stack, c_two, c_12, c_every, c_all = (cue(B, 1, f) for f in ('stack a few', 'two, two', 'twelve', 'Every filling', 'every whole number'))
    c_less, c_zeta, c_count, c_own = (cue(B, 2, f) for f in ('Let heavy', "Riemann's", 'Now count both', "wave's own function"))
    d = G()
    # the mirror goes to the left and becomes the scale of energy
    go = by(t, c_part - 0.1, 1.3)
    x = lerp(8.0, AX, go)
    y0, y1 = lerp(YEND[0], Y0 - 0.25, go), lerp(YEND[1], 7.75, go)
    glow(ax, [x, x], [y0, y1], YELLOW, a, lw=3.0, zorder=3)
    lab(ax, AX, 8.2, 'energy', go * a * by(t, c_log - 0.3), YELLOW, 24)
    # our wave
    wa = by(t, c_wave - 0.1, 0.9) * a
    small = by(t, c_kind - 0.2, 1.3)
    gone = 1 - by(t, c_every - 0.3, 0.6)
    back_ = by(t, c_count - 0.2, 0.7)
    if wa * max(gone, back_) > 0:
        cx, cy, sc = lerp(11.4, 13.7, small), lerp(4.2, 6.75, small), lerp(4.0, 1.35, small)
        amp = math.cos(4.2 * t)
        bil.drum(ax, amp, wa * max(gone, back_), 0.0, cx, cy, sc)
        lab(ax, lerp(11.4, 13.7, small), lerp(1.6, 5.35, small), 'our wave', wa * max(gone, back_), WHITE, 26)
    glowdot(ax, x, 4.5, WHITE, wa * (1 - by(t, c_part - 0.1, 0.5)), ms=13)
    if t < c_part + 0.6:
        f = wa * (1 - by(t, c_part - 0.4, 0.5))
        ax.plot([8.0, 9.6], [4.5, 4.3], color=GREY, lw=1.6, ls=(0, (3, 4)), alpha=0.8 * f)
    # its particles: a pair for each prime, gold and blue, flying from the wave to their level
    c_one = cue(B, 1, 'Take one')
    for k, p in enumerate((2, 3, 5, 7, 11)):
        f = by(t, c_part + 0.1 + 0.28 * k, 1.0)
        fa = by(t, c_part + 0.1 + 0.28 * k, 0.3) * a * (1 - by(t, c_stack - 0.1, 0.7))
        if fa <= 0:
            continue
        ye = Y0 + SC * math.log(p)
        ax.plot([AX, AX + 0.9 + 7.6 * f], [ye, ye], color=DIM, lw=1.4, alpha=0.8 * fa * f, zorder=1)
        away = by(t, c_one + 0.1, 0.7)
        for sg, col in ((1, GOLD), (-1, BLUE)):                             # opposite charges: they move opposite ways
            px = lerp(11.0 + 2.2 * small, 6.6 + sg * (0.55 + 1.35 * abs(math.sin(0.9 * t + 1.3 * k))), f)
            glowdot(ax, px, lerp(4.3 + 0.8 * math.sin(k), ye, f), col, fa * (1 - away if sg < 0 else 1), ms=15, r=2, zorder=7)
        lab(ax, AX - 0.45, ye, str(p), fa * by(t, c_kind + 0.2 + 0.15 * k, 0.4), WHITE, 26 if p < 11 else 24)
    # one filling: two, two and three
    stack_a = by(t, c_stack, 0.5) * a
    if stack_a > 0:
        shown = by(t, c_every - 0.2, 0.5)
        bars = by(t, c_less, 1.4)
        sign = by(t, cue(B, 2, 'turned opposite') + 0.1, 1.4)
        s = 1.15 + 0.10 * math.sin(1.6 * (t - c_less)) * by(t, c_less + 1.0, 1.0)       # the heat, up and down a little
        base = lerp(Y0, 3.9, sign)
        for n in range(1, NMAX + 1):
            f = factor(n) if n > 1 else []
            if n == 12:
                on = 1.0
            elif n in (2, 3, 6):
                on = by(t, {2: c_stack + 0.1, 3: c_stack + 0.4, 6: cue(B, 1, 'Energies add')}[n], 0.6)
            else:
                on = by(t, c_every - 0.1 + 0.085 * n, 0.5)
            if on <= 0:
                continue
            x0 = cx_(n)
            y = base
            wt = n ** -s
            val = float(d['c'][n]) * wt
            H = 4.9 * wt * (1 - sign) + sign * 3.3 * val
            if bars >= 1:                                                    # one bar
                col = '#dfe7f5'
                ax.add_patch(mp.Rectangle((x0 - 0.15, y + min(0, H)), 0.30, abs(H), fc=col, ec='none', alpha=0.92 * a, zorder=5))
                continue
            for j, p in enumerate(f):
                h = SC * math.log(p)
                if n == 12:
                    drop = by(t, (c_two + 0.05, c_two + 0.45, c_two + 0.95)[j], 0.45)
                else:
                    drop = on
                if drop <= 0:
                    continue
                hh = lerp(h, 4.9 * wt * h / (SC * math.log(n)), bars)
                yy = y + (1 - drop) * 1.4
                col = mix(PCOL.get(p, '#aab2c4'), '#dfe7f5', bars)
                ax.add_patch(mp.Rectangle((x0 - 0.15, yy + 0.02), 0.30, max(0.01, hh - 0.04 * (1 - bars)), fc=col, ec='none', alpha=0.92 * drop * a, zorder=5))
                if n == 12 and shown < 1:
                    lab(ax, x0 + 0.48, yy + hh / 2, str(p), drop * a * (1 - shown), col, 30)
                y += hh
            if n == 1:
                hh = 4.9 * bars
                ax.add_patch(mp.Rectangle((x0 - 0.15, Y0 + 0.02), 0.30, max(0.03, hh), fc='#dfe7f5', ec='none', alpha=0.92 * on * a, zorder=5))
            if n in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 25, 30):
                lab(ax, x0, Y0 - 0.33, str(n), on * a * (by(t, c_12, 0.4) if n == 12 else 1) * (1 - sign), WHITE, 22 if n != 12 or shown > 0.5 else 30)
        if bars < 1:
            f = by(t, c_12 - 0.1, 0.5) * (1 - bars) * a
            y12 = Y0 + SC * math.log(12)
            ax.plot([AX, lerp(AX, cx_(12), by(t, c_12 - 0.1, 0.6))], [y12, y12], color=WHITE, lw=1.8, ls=(0, (4, 4)), alpha=0.8 * f * (1 - 0.7 * shown), zorder=2)
            q = np.linspace(1, NMAX + 0.4, 200)
            k = by(t, c_all, 1.6)
            ax.plot(*partial(2.75 + 0.425 * (q - 1), Y0 + SC * np.log(q), k), color=WHITE, lw=2.0, alpha=0.6 * k * (1 - bars) * a, zorder=6)
        ax.plot([2.4, 15.4], [base, base], color=GREY, lw=1.6, alpha=0.8 * a * by(t, c_stack), zorder=2)
        lab(ax, 8.4, 6.9, 'every filling, added up:  zeta', by(t, c_zeta - 0.1) * (1 - by(t, c_count - 0.1, 0.5)) * a, WHITE, 30)
        lab(ax, 8.4, 5.75, "the wave's own function", by(t, c_own - 0.2) * a, WHITE, 30)
        c_turn = cue(B, 2, 'turned opposite')
        for k, p in enumerate((2, 3, 5, 7)):                                    # the pairs, opening by the wave's angle at each prime
            g = by(t, c_count + 0.1 + 0.1 * k, 0.5) * a
            if g <= 0:
                continue
            hx, hy, hr = 5.1 + 1.75 * k, 7.35, 0.62
            th = float(d['th'][k]) * by(t, c_turn - 0.1 + 0.08 * k, 1.2)
            w_ = np.linspace(0, 2 * math.pi, 90)
            ax.plot(hx + hr * np.cos(w_), hy + hr * np.sin(w_), color=YELLOW, lw=2.2, alpha=g, zorder=7)
            for sg, cl in ((1, GOLD), (-1, BLUE)):
                ax.plot([hx, hx + hr * math.cos(th)], [hy, hy + sg * hr * math.sin(th)], color=cl, lw=3.2, alpha=g, zorder=8, solid_capstyle='round')
                glowdot(ax, hx + hr * math.cos(th), hy + sg * hr * math.sin(th), cl, g, ms=9, r=2, zorder=9)
            lab(ax, hx + 0.72, hy - 0.62, str(p), g, WHITE, 24)


# ===================================================================================================== beats 3 - 4: the price

KX, KY, UX, UY = 4.4, 4.45, 2.35, 1.02                  # the plane of prices: centre, one step to light, one radian


def price(t, B):
    """The price at the prime two, as (real part over the step to light, angle)."""
    th = float(G()['th'][0])
    c0, c1, c2, c3 = (cue(B, 3, f) for f in ('turn it down', 'without end', 'Turn the price', "it's only an angle"))
    if t < c2 - 0.3:
        return keyed(t, [(c0 - 0.1, 0.0), (c1 - 0.2, 1.0)]), 0.0
    if t < c3 - 0.5:
        return keyed(t, [(c2 - 0.3, 1.0), (c3 - 0.5, 0.0)]), 0.0
    return 0.0, keyed(t, [(c3 - 0.5, 0.0), (B.e(3) - 0.9, th)])


def part_price(fig, t, B):
    a = by(t, cue(B, 3, 'Now give') + 0.4, 0.9)
    out = by(t, cue(B, 5, 'So each') + 0.2, 0.8)
    if a <= 0 or out >= 1:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    d = G()
    c_end, c_light, c_img, c_turned = (cue(B, 3, f) for f in ('they pile in', "That's light", 'Turn the price', 'Each one arrives'))
    c_short, c_proved, c_ram, c_open = (cue(B, 4, f) for f in ('falls short', "that's proved", 'only ever turns', 'and open'))
    # the scale of energy slides over and becomes the line of angles
    q = by(t, cue(B, 3, 'Now give') + 0.1, 1.3)
    x = lerp(AX, KX, q)
    lit = by(t, c_img + 0.1)
    glow(ax, [x, x], [lerp(Y0 - 0.25, KY - math.pi * UY, q), lerp(7.75, KY + math.pi * UY, q)], YELLOW, (1 - out) * (0.45 + 0.55 * max(1 - q, lit)), lw=3.0, zorder=3)
    b = a * (1 - out)
    ax.plot([KX - 1.25 * UX, KX + 1.25 * UX], [KY, KY], color=GREY, lw=2.0, alpha=b, zorder=2)
    f = b * (1 - by(t, c_short - 0.4))
    lab(ax, KX + 0.46 * UX, KY - 0.42, 'cheaper', f, GREY, 24)
    arrow(ax, KX + 0.10 * UX, KY - 0.78, KX + 0.86 * UX, KY - 0.78, f, GREY, lw=2, head=16)
    # light: where the price is all paid back
    li = by(t, c_end - 0.2)
    for s in (1, -1):
        f = b * (li if s > 0 else by(t, c_short - 0.3))
        ax.plot([KX + s * UX] * 2, [KY - 3.2, KY + 3.2], color=GREEN, lw=2.2, ls=(0, (5, 4)), alpha=0.9 * f, zorder=2)
    glowdot(ax, KX + UX, KY, GREEN, b * by(t, c_light - 0.3), ms=17, zorder=6)
    lab(ax, KX + UX + 0.2, KY + 0.45, 'light', b * by(t, c_light - 0.1), GREEN, 28, ha='left')
    lab(ax, KX + 0.22, KY + math.pi * UY + 0.32, 'only an angle', b * by(t, c_img + 0.9) * (1 - by(t, c_short - 0.4)), YELLOW, 24, ha='center')
    # the price at the prime two and what the particles do
    m, th = price(t, B)
    if t < B.e(3) + 0.6:
        f = b * (1 - by(t, B.e(3) - 0.2, 0.7))
        px, py = KX + UX * m, KY + UY * th
        glowdot(ax, 2 * KX - px, 2 * KY - py, BLUE, 0.8 * f, ms=11, r=2, zorder=7)               # the other one of the pair: the opposite price
        glowdot(ax, px, py, GOLD, f, ms=16, zorder=8)
        z = 2 ** (-0.5 + 0.5 * m) * cmath.exp(1j * th)
        U = 1.75
        w = complex(8.6, 3.9) + U * np.concatenate([[0], np.cumsum(z ** np.arange(0, 60))])
        come = (t - cue(B, 3, 'a price') + 0.4) / 0.22
        lab(ax, 8.6, 3.9 - 0.45, 'one more,\none more ...', f * by(t, cue(B, 3, 'a price') + 0.6) * (1 - by(t, c_img, 0.5)), GREY, 22, ha='left', va='top')
        for k in range(60):
            v = min(1.0, max(0.0, come - k))
            L = abs(w[k + 1] - w[k])
            if v <= 0 or L < 0.035 or w[k].real > 16.5:
                break
            e = w[k] + (w[k + 1] - w[k]) * v
            arrow(ax, w[k].real, w[k].imag, e.real, e.imag, f, WHITE if k == 0 else mix(YELLOW, GREEN, m), lw=5.0 if L > 0.3 else 3.0, head=min(24, 5 + 19 * L), zorder=6)
        if m > 0.93 and th == 0:                                             # more of them, forever: they keep running in
            for j in range(5):
                xr = 8.6 + (3.2 * (t - c_end) + 1.9 * j) % 9.5
                glowdot(ax, xr, 3.9, WHITE, f * by(t, c_end + 0.5) * min(1.0, (xr - 8.6) / 0.6), ms=9, r=2, zorder=9)
        if th > 0.3:
            e = complex(8.6, 3.9) + U / (1 - z)
            glowdot(ax, e.real, e.imag, YELLOW, f * by(t, c_turned + 1.6), ms=11, zorder=7)
    # every prime's price for our wave
    c4 = B.s(4)
    n = 25
    for k in range(n):
        f = by(t, c4 - 0.2 + 0.055 * k, 0.4) * b
        if f <= 0:
            continue
        th_ = float(d['th'][k])
        for s, col in ((1, GOLD), (-1, BLUE)):
            glowdot(ax, KX, KY + s * UY * th_, col, f * (0.95 if k < 9 else 0.7), ms=13 if k < 4 else 10, r=2, zorder=7)
    # the room there is, and the line it keeps to
    r = by(t, c_short - 0.3)
    if r > 0:
        for s in (1, -1):
            ax.add_patch(mp.Rectangle((KX, KY - 3.2), s * UX * 0.985 * r, 6.4, fc=GREEN, ec='none', alpha=0.10 * b, zorder=1))
        lab(ax, KX - UX - 0.2, KY + 0.45, 'light', b * r, GREEN, 28, ha='right')
        lab(ax, 11.7, 6.0, 'short of light,\nat every prime', b * by(t, c_short - 0.1), WHITE, 32)
        lab(ax, 11.7, 4.95, 'proved', b * by(t, c_proved, 0.4), GREEN, 34)
        lab(ax, 11.7, 3.55, 'on the line,\nat every prime', b * by(t, c_ram - 0.2), WHITE, 32)
        lab(ax, 11.7, 2.5, 'open', b * by(t, c_open, 0.4), RED, 34)
        # a hand could still stray off the line, but no farther than about a fifth of the way to light
        g = b * by(t, c_short + 0.2) * (1 - by(t, c_ram + 0.3, 0.8))
        gx = 0.21 * math.sin(1.9 * (t - c_short)) * (1 - by(t, c_ram - 0.4, 0.8))
        for sg in (1, -1):
            ax.plot([KX + sg * UX * gx], [KY], 'o', ms=17, mfc='none', mec=WHITE, mew=2.6, alpha=g, zorder=9)
        lab(ax, KX, 0.93, 'known so far: at most about a fifth of the way', b * by(t, c_short + 0.5), GREY, 22)
        pulse = 0.5 + 0.5 * math.sin(5 * t)
        ax.plot([KX, KX], [KY - math.pi * UY, KY + math.pi * UY], color=YELLOW, lw=9 + 7 * pulse, alpha=0.22 * b * by(t, c_ram - 0.2), zorder=2)


# =================================================================================================== beats 5 - 6: one thread?

CX0, KL, CYC, RAD = 0.2, 4.28, 4.45, 2.0


SWING = [1.3]                                          # how far the cylinder is turned toward the eye, set by the scene


def on_roll(l, ph, roll, sc=1.0, cy=CYC):
    """The place of the angle ph at the logarithm l: roll = 0 the flat sheet, 1 the cylinder. Returns x, y, depth."""
    l, ph = np.asarray(l, float), np.asarray(ph, float)
    x = CX0 + KL * l
    if roll <= 0.001:
        y, z = UY * ph, np.zeros_like(ph)
    else:
        r = RAD / roll                                                     # a sheet of the same width bent to a larger and larger radius
        g = ph * roll * lerp(UY / RAD, 1.0, roll ** 3)
        y, z = r * np.sin(g), r * (np.cos(g) - 1) + RAD * roll
        s = SWING[0] * ease((roll - 0.45) / 0.55)                          # then the roll is turned about its own axis
        y, z = y * math.cos(s) - z * math.sin(s), z * math.cos(s) + y * math.sin(s)
    return 8 + sc * (x - 0.20 * z - 8), cy + sc * (y * 0.96 + 0.20 * z), z


def pitch(t, B):
    c0, c1, c2 = cue(B, 5, 'one thread'), cue(B, 6, 'Wind it'), cue(B, 6, 'Faster still')
    return keyed(t, [(c0, 0.0), (B.e(5) - 0.4, 6.0), (c1, 6.0), (cue(B, 6, 'at two and') + 0.1, T1), (c2 - 0.05, T1), (cue(B, 6, 'first four') + 0.1, T2)])


def cylinder(ax, tt, a, roll, sc, cy, beads=1.0, thread=1.0, show=None, gaps=0.0, names=1.0):
    d = G()
    q = np.linspace(-math.pi, math.pi, 90)
    if 0 < roll < 1 or show is None:                                       # the sheet itself: its two edges come together and make the seam
        f = a * (1 - 0.72 * ease((roll - 0.9) / 0.1))
        for ph, col, w in ((-math.pi, YELLOW, 2.6), (math.pi, YELLOW, 2.6), (-math.pi / 2, DIM, 1.2), (0.0, DIM, 1.2), (math.pi / 2, DIM, 1.2)):
            x, y, _ = on_roll([0.46, 3.36], [ph] * 2, roll, sc, cy)
            ax.plot(x, y, color=col, lw=w, alpha=(0.9 if col == YELLOW else 0.6) * f, zorder=2.5)
    if roll > 0.2:
        for l in (0.46, 3.36):
            x, y, z = on_roll(l, q, roll, sc, cy)
            ax.plot(x, y, color=DIM, lw=1.6, alpha=0.8 * a, zorder=2)
        for s in (1, -1):
            x, y, _ = on_roll([0.46, 3.36], [s * math.pi / 2 + SWING[0]] * 2, roll, sc, cy)
            ax.plot(x, y, color=DIM, lw=1.4, alpha=0.6 * a * roll, zorder=2)
    for k, p in enumerate(RINGS):
        l = math.log(p)
        f = a * (1.0 if show is None else show[k])
        x, y, z = on_roll(l, q, roll, sc, cy)
        P = np.column_stack([x, y])
        al = np.clip(0.22 + 0.55 * (z[:-1] + RAD) / (2 * RAD), 0.15, 0.8) * f
        ax.add_collection(LineCollection(np.stack([P[:-1], P[1:]], 1), colors=np.column_stack([np.broadcast_to(rgb(WHITE), (89, 3)), al]), linewidths=1.8, zorder=3))
        if names > 0:
            lab(ax, 8 + sc * (CX0 + KL * l - 8), max(0.75, min(float(np.min(y)), cy - sc * RAD) - 0.52 * sc), str(p), names * f, WHITE, 26 if p < 10 else 23)
        for s, col in ((1, GOLD), (-1, BLUE)):
            bx, by_, bz = on_roll(l, s * float(d['th'][k]), roll, sc, cy)
            glowdot(ax, float(bx), float(by_), col, f * beads * float(np.clip(0.55 + 0.45 * bz / RAD, 0.4, 1)), ms=(15 if k < 4 else 12) * (0.55 + 0.45 * sc), r=2, zorder=8 if bz > 0 else 4)
    if thread > 0:
        l = np.linspace(0.46, 0.46 + 2.9 * thread, 2600)
        ph = (tt * l + math.pi) % (2 * math.pi) - math.pi
        x, y, z = on_roll(l, ph, roll, sc, cy)
        P = np.column_stack([x, y])
        ok = np.abs(np.diff(ph)) < 3
        al = np.clip(0.18 + 0.82 * (z[:-1] + RAD) / (2 * RAD), 0.16, 1.0) * a
        for lo, zz in ((True, 3.5), (False, 6)):
            m = ok & ((z[:-1] < 0) == lo)
            ax.add_collection(LineCollection(np.stack([P[:-1], P[1:]], 1)[m], colors=np.column_stack([np.broadcast_to(rgb(CLOCK), (m.sum(), 3)), al[m]]),
                                             linewidths=3.2 * (0.6 + 0.4 * sc), zorder=zz, capstyle='round'))
        for k, p in enumerate(RINGS):                                         # met, or missed
            l = math.log(p)
            ph = (tt * l + math.pi) % (2 * math.pi) - math.pi
            th = float(d['th'][k])
            if gaps <= 0 or 0.46 + 2.9 * thread < l:
                continue
            s = 1 if ph >= 0 else -1
            off = abs(abs(ph) - th)
            if off < HOME:
                x, y, z = on_roll(l, s * th, roll, sc, cy)
                f = 0.95 * a * gaps
                ax.plot([float(x)], [float(y)], 'o', ms=34 * (0.55 + 0.45 * sc), mfc='none', mec=GREEN, mew=3.2, alpha=f, zorder=10)
            else:
                g = np.linspace(ph, s * th, 40)
                x, y, z = on_roll(l, g, roll, sc, cy)
                ax.plot(x, y, color=RED, lw=5.0, alpha=0.8 * a * gaps * by(off, 0.3, 0.4), zorder=5, solid_capstyle='round')


def part_thread(fig, t, B):
    c_all = cue(B, 7, 'Ask them')
    a = by(t, cue(B, 5, 'So each') + 0.1, 0.7) * (1 - by(t, B.s(8) - 0.2, 0.7))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    c_hand, c_what, c_clock, c_thread, c_meets, c_four, c_match, c_no = (cue(B, i, f) for i, f in (
        (5, 'one hand'), (5, 'What single'), (5, 'a clock'), (5, 'one thread'), (6, 'at two and'), (6, 'first four'), (6, 'You can match'), (6, 'So no handful')))
    d = G()
    spread = by(t, cue(B, 5, 'So each') + 0.35, 1.3)
    roll = by(t, c_what - 0.1, 2.2)
    tuck = by(t, c_all + 0.1, 1.2)                                          # up out of the way for the sums
    if spread < 1:                                                         # the hands leave the line of angles, each for its own prime
        for k in range(25):
            for s, col in ((1, GOLD), (-1, BLUE)):
                x1 = CX0 + KL * math.log(int(d['P'][k]))
                f = a if k < 9 else a * (1 - spread)
                glowdot(ax, lerp(KX, x1, spread), KY + s * UY * float(d['th'][k]), col, f, ms=13, r=2, zorder=8)
        glow(ax, [KX, KX], [KY - math.pi * UY, KY + math.pi * UY], YELLOW, a * (1 - spread), lw=3, zorder=3)
        for k, p in enumerate(RINGS):
            x1 = lerp(KX, CX0 + KL * math.log(p), spread)
            ax.plot([x1, x1], [KY - math.pi * UY, KY + math.pi * UY], color=WHITE, lw=1.6, alpha=0.5 * a * spread, zorder=2)
            lab(ax, x1, KY - math.pi * UY - 0.55, str(p), a * spread, WHITE, 26 if p < 10 else 23)
        for s in (1, -1):
            ax.plot([CX0 + KL * 0.46, CX0 + KL * 3.36], [KY + s * math.pi * UY] * 2, color=YELLOW, lw=2.6, alpha=0.9 * a * by(spread, 0.6, 0.4), zorder=2)
        return
    SWING[0] = 1.30 + 0.25 * math.sin(0.55 * (t - B.s(5)))
    tt = pitch(t, B)
    gaps = by(t, c_meets - 0.1, 0.5) * (1 - by(t, cue(B, 6, 'Faster still') - 0.05, 0.3)) + by(t, c_four, 0.5)
    if t < c_all + 0.2 or tuck < 1 or True:
        sc, cy = lerp(1.0, 0.42, tuck), lerp(CYC, 7.55, tuck)
        lit = None
        if tuck > 0:
            i = walk_index(t, B)
            lit = [0.35 + 0.65 * (1.0 if i > k else 0.0) for k in range(9)]
            f = by(t, c_all + 0.2, 0.8)
            lit = [lerp(1.0, v, f) for v in lit]
        cylinder(ax, tt, a, roll, sc, cy, thread=by(t, c_thread - 0.1, 2.2), gaps=gaps * (1 - tuck), show=lit, names=1 - tuck)
    lab(ax, 8, 8.35, 'one hand for each prime, and its mirror image', a * by(t, c_hand + 0.4) * (1 - by(t, c_clock - 0.4)), WHITE, 28)
    lab(ax, 8, 7.9, 'one clock?', a * by(t, c_clock - 0.1) * (1 - by(t, c_all - 0.3)), CLOCK, 32)
    lab(ax, 13.6, 7.9, 'missed', a * by(t, c_match + 0.4) * (1 - by(t, c_all - 0.3)), RED, 26)
    lab(ax, 3.3, 7.9, 'met', a * by(t, c_meets + 0.2) * (1 - by(t, c_all - 0.3)), GREEN, 26)


# =========================================================================================================== beat 7: the sums

def walk_index(t, B):
    """How many primes are in at time t: slowly through the first few, then in a rush."""
    c0, c1, c2, c3 = cue(B, 7, 'add one arrow'), cue(B, 7, 'set out together'), cue(B, 7, 'Then the clock'), cue(B, 7, 'runs off')
    return float(np.interp(t, [c0 - 0.1, c1 + 1.0, c2 + 0.6, c3 - 0.2, c3 + 1.6], [0, 4, 9, 60, 1229]))


def part_sums(fig, t, B):
    a = by(t, cue(B, 7, 'Ask them') + 0.9, 0.7) * (1 - by(t, B.s(8) - 0.1, 0.7))
    if a <= 0:
        return
    d = G()
    c_run, c_home = cue(B, 7, 'runs off'), cue(B, 7, "The wave's sum")
    i = walk_index(t, B)
    far = by(t, c_run + 1.5, 2.6)                                           # past ten thousand: on to a hundred million
    # the camera: close at first, then back as the clock's sum runs
    k = keyed(t, [(cue(B, 7, 'set out together') + 0.4, 6.6), (cue(B, 7, 'Then the clock') + 1.0, 6.3), (c_run + 1.0, 6.0), (c_run + 3.4, 4.75)])
    x0 = keyed(t, [(cue(B, 7, 'set out together') + 0.4, 5.6), (cue(B, 7, 'Then the clock') + 1.0, 3.6), (c_run + 1.0, 2.2), (c_run + 3.4, 1.7)])
    ax = cam(fig, 8, 4.5, 9, zorder=3)
    tr = lambda w: (x0 + k * np.real(w), 1.55 + k * np.imag(w))
    ax.plot(*tr(np.array([0j])), 'o', ms=10, color=WHITE, alpha=a, zorder=9, mec='none')
    n = int(i)
    for w, col, name in ((d['clock'], CLOCK, 'clock'), (d['note'], '#dfe7f5', 'wave')):
        j = min(n, 40)
        for q in range(j + 1):
            if q >= len(w) - 1 or q > i:
                break
            v = min(1.0, i - q)
            if v <= 0:
                break
            x, y = tr(np.array([w[q], w[q] + (w[q + 1] - w[q]) * v]))
            L = math.hypot(x[1] - x[0], y[1] - y[0])
            c = col
            if L > 0.5:
                arrow(ax, x[0], y[0], x[1], y[1], a, c, lw=3.2 if name == 'wave' else 8.0, head=20 if name == 'wave' else 26, zorder=6 if name == 'wave' else 5)
            else:
                ax.plot(x, y, color=c, lw=3.2 if name == 'wave' else 5.0, alpha=a, zorder=6 if name == 'wave' else 5, solid_capstyle='round')
        if n > 40:
            x, y = tr(w[41:n + 1])
            ax.plot(x, y, color=col if name == 'clock' else '#dfe7f5', lw=3.4, alpha=a, zorder=5)
        tip = w[min(n, 1229)] + ((w[min(n, 1228) + 1] - w[min(n, 1228)]) * (i - n) if n < 1229 else 0)
        if name == 'clock' and far > 0:
            m = max(1, int(far * len(d['farsum'])))
            x, y = tr(np.concatenate([w[-1:], d['farsum'][:m]]))
            ax.plot(x, y, color=col, lw=3.4, alpha=a, zorder=5)
            tip = d['farsum'][m - 1]
        x, y = tr(np.array([tip]))
        glowdot(ax, x[0], y[0], col if name == 'clock' else WHITE, a, ms=15, zorder=9)
        if name == 'clock':
            f = by(t, cue(B, 7, 'Then the clock') + 0.3)
            lab(ax, min(14.6, x[0]), y[0] - 0.6, 'the clock', a * f, CLOCK, 28)
            arrow(ax, x[0] + 0.35, y[0], x[0] + 1.25, y[0], a * by(t, c_run + 3.4), CLOCK, lw=4, head=26)
        else:
            lab(ax, x[0] - 0.75, y[0] + 0.25, 'our wave', a * by(t, cue(B, 7, 'Then the clock') + 0.3), WHITE, 28, ha='right')
            r = by(t, c_home, 0.8)
            if r > 0:
                ax.add_patch(mp.Circle((x[0], y[0]), 0.62, fill=False, ec=WHITE, lw=2.4, alpha=0.8 * a * r, zorder=8))
    # how far the primes have come: each mark is twice the digits of the one before
    for e, name in ((1, 'primes to ten'), (2, 'a hundred'), (4, 'ten thousand'), (8, 'a hundred million')):
        nn = int(np.searchsorted(d['P'], 10 ** e)) if e < 8 else None
        reached = by(i, min(nn, 1200), 1.0) if e < 8 else by(far, 0.95, 0.1)
        if reached > 0:
            w = d['clock'][nn] if e < 8 else d['farsum'][-1]
            x, _ = tr(np.array([w]))
            f = a * reached * by(t, c_run - 0.6)
            ax.plot([x[0], x[0]], [1.15, 1.45], color=GREY, lw=2.2, alpha=f)
            lab(ax, x[0], 0.86, name, f, GREY, 22)


# ======================================================================================================= beat 8: the wave's wall

def part_wall(fig, t, B):
    c_start = cue(B, 9, 'Start with')
    a = by(t, B.s(8) + 0.0, 0.8) * (1 - by(t, c_start - 0.5, 0.6))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    d = G()
    c_area, c_wall, c_fade, c_blow, c_no = (cue(B, 8, f) for f in ('is an area', 'leaves its wall', 'It fades up', "A clock's would", 'So no clock'))
    c_swap, c_both = cue(B, 8, "the table's mirror"), cue(B, 8, 'so it fades at both')
    u = d['u']
    X = lambda v: 8 + 2.62 * np.asarray(v)
    y0, y1, ym = 4.95, 8.05, 6.5
    amp = 0.62 + 0.38 * math.cos(4.2 * (t - B.s(8)))
    im = wave_colors(d['strip'] * amp)
    im[..., 3] = a
    fade_ = np.clip((2.6 - np.abs(u)) / 0.35, 0, 1)
    im[..., 3] *= fade_[None]
    ax.imshow(im, extent=(X(-2.6), X(2.6), y0, y1), origin='lower', interpolation='bilinear', zorder=1, aspect='auto')
    w = by(t, c_wall - 0.2, 0.9)
    glow(ax, [X(0) - 6.8 * w, X(0) + 6.8 * w], [ym, ym], YELLOW, 0.95 * w * a, lw=3.0, zorder=5)
    lab(ax, X(2.42), ym + 0.36, 'the wall', w * a, YELLOW, 24, ha='right')
    # then the hands again, under the wave they belong to
    q = np.linspace(0, 2 * math.pi, 90)
    for k, p in enumerate(RINGS):
        f = by(t, B.s(9) + 0.05 + 0.10 * k, 0.5) * a
        if f <= 0:
            continue
        hx, hy, hr = 2.4 + 1.4 * k, 2.75, 0.52
        ax.plot([hx, 8 + 0.45 * (hx - 8)], [hy + hr, y0], color=GREY, lw=1.6, alpha=0.6 * f, zorder=1)
        ax.plot(hx + hr * np.cos(q), hy + hr * np.sin(q), color=YELLOW, lw=2.2, alpha=f, zorder=7)
        for sg, col in ((1, GOLD), (-1, BLUE)):
            ax.plot([hx, hx + hr * math.cos(d['th'][k])], [hy, hy + sg * hr * math.sin(d['th'][k])], color=col, lw=3.2, alpha=f, zorder=8, solid_capstyle='round')
        lab(ax, hx, hy - 0.95, str(p), f, WHITE, 24)
    a = a * (1 - by(t, B.s(9) - 0.25, 0.5))
    # the slope across the wall: the area
    yb, H = 2.65, 1.35
    ax.plot([1.2, 14.8], [yb, yb], color=GREY, lw=1.6, alpha=a * by(t, c_area - 0.5))
    k = by(t, c_area - 0.2, 1.6)
    n = int(k * len(u))
    if n > 2:
        h = d['h'] * H * amp
        x = X(u[:n])
        ax.fill_between(x, yb, yb + h[:n], where=h[:n] >= 0, color=GOLD, alpha=0.55 * a, lw=0, zorder=2)
        ax.fill_between(x, yb, yb + h[:n], where=h[:n] <= 0, color=BLUE, alpha=0.55 * a, lw=0, zorder=2)
        ax.plot(x, yb + h[:n], color='#dfe7f5', lw=3.0, alpha=a, zorder=4)
    for s, name, c_ in ((1, 'up the neck', c_fade), (-1, 'down to the floor', c_both)):
        f = by(t, c_ + 0.1) * a
        lab(ax, 8 + s * 5.6, yb - 0.55, name, f, GREY, 24)
        glow(ax, [8 + s * 4.4, 8 + s * 6.6], [yb, yb], WHITE, f, lw=3.6, zorder=5)
        lab(ax, 8 + s * 5.6, yb + 0.5, 'nothing', f, WHITE, 26)
    f = by(t, c_swap - 0.1) * (1 - by(t, c_blow - 0.45, 0.4)) * a
    if f > 0:                                                              # the table's round mirror: the middle of the wall, its two ends change places
        ax.plot([8, 8], [1.55, y1], color=YELLOW, lw=2.4, ls=(0, (5, 4)), alpha=f, zorder=6)
        ax.add_patch(mp.FancyArrowPatch((3.4, yb - 1.0), (12.6, yb - 1.0), arrowstyle='<|-|>', mutation_scale=26, lw=3.0, color=WHITE, alpha=min(1, f),
                                        connectionstyle='arc3,rad=0.10', zorder=8))
        w_ = by(t, c_swap + 0.2, 1.5)                                       # what is nothing at one end is carried to the other
        glowdot(ax, lerp(13.6, 2.4, w_), yb + 0.0, YELLOW, f, ms=12, zorder=9)
        lab(ax, 8.2, 0.98, "the table's mirror", f, YELLOW, 24, ha='left')
    lab(ax, 8, 4.42, 'how steeply it leaves the wall', a * by(t, c_wall) * (1 - by(t, c_both - 0.1, 0.4)), WHITE, 26, bbox=dict(fc=BG, ec='none', pad=4, alpha=a * by(t, c_wall) * (1 - by(t, c_both - 0.1, 0.4))))
    lab(ax, 8, 4.42, 'so the area is finite', a * by(t, c_both + 0.4) * (1 - by(t, c_no - 0.2)), WHITE, 28, bbox=dict(fc=BG, ec='none', pad=4, alpha=a * by(t, c_both + 0.4) * (1 - by(t, c_no - 0.2))))
    lab(ax, 8, 0.98, 'no clock, for every odd note:  proved', a * by(t, c_no + 0.1), GREEN, 30)
    # a clock's sum, as we just saw it, runs off
    g = by(t, c_blow + 0.05, 0.4) * (1 - by(t, c_no - 0.1, 0.5)) * a
    if g > 0:
        x = lerp(1.6, 15.2, by(t, c_blow - 0.1, 1.5))
        glow(ax, [1.6, x], [1.0, 1.0], CLOCK, g, lw=3.4, r=2, zorder=8)
        arrow(ax, x - 0.2, 1.0, x + 0.5, 1.0, g, CLOCK, lw=4, head=26, zorder=8)
        lab(ax, 3.6, 1.42, "a clock's runs off", g, CLOCK, 26)


# ============================================================================================= beats 9 - 10: the wave again, the slice

VX, VY, VH = 0.0, 1.13, 2.24
FK = 9 / VH
to_f = lambda z: (8 + FK * (np.real(z) - VX), 4.5 + FK * (np.imag(z) - VY))


def stage(t, B):
    c = [cue(B, 9, f) for f in ('hand at two', 'At three', 'At five', 'and seven', 'And on', 'all the primes')]
    T = [c[0] + 0.35, c[1] + 0.2, c[2] + 0.2, c[3] + 0.25, c[4] + 0.2, c[4] + 0.5, c[4] + 0.8, c[5] + 0.2]
    return sum(by(t, x, 0.8) for x in T), T


def part_grow(fig, t, B):
    a = by(t, cue(B, 9, 'Start with') - 0.3, 0.9)
    c_only, c_ten, c_m = cue(B, 10, 'And the table'), cue(B, 10, 'with ten'), cue(B, 10, 'It belongs')
    end = B.e(10) + 1.0
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    d = G()
    s, T = stage(t, B)
    j = min(len(STAGES) - 2, int(s))
    f = s - j
    field = ((1 - f) * d['fields'][j] + f * d['fields'][j + 1]) / 100.0
    amp = 0.70 + 0.30 * math.cos(3.0 * (t - B.s(9)))
    out = by(t, c_only - 0.4, 1.2)
    if out < 1:
        im = wave_colors(field * amp)
        im[..., 3] = a * (1 - out)
        x0, y0 = to_f(complex(FX[0], FY[0]))
        x1, y1 = to_f(complex(FX[1], FY[1]))
        ax.imshow(im, extent=(x0, x1, y0, y1), origin='lower', interpolation='bilinear', zorder=1, aspect='auto')
    # the hands as they go in
    lab(ax, 2.0, 8.2, 'its pitch', a * (1 - out) * (1 - by(t, T[0] - 0.5)), WHITE, 28)
    for k, p in enumerate((2, 3, 5, 7)):
        g = by(t, T[k] - 0.5, 0.4) * (1 - by(t, cue(B, 10, 'One wave') - 0.2)) * a
        if g <= 0:
            continue
        cx, cy, r = 1.35 + 1.75 * k, 7.75, 0.62
        ax.add_patch(mp.Circle((cx, cy), r + 0.18, fc=BG, ec='none', alpha=0.72 * g, zorder=6))
        q = np.linspace(0, 2 * math.pi, 90)
        ax.plot(cx + r * np.cos(q), cy + r * np.sin(q), color=YELLOW, lw=2.4, alpha=g, zorder=7)
        th = float(d['th'][k]) * by(t, T[k] - 0.4, 0.8)
        for sg, col in ((1, GOLD), (-1, BLUE)):
            ax.plot([cx, cx + r * math.cos(th)], [cy, cy + sg * r * math.sin(th)], color=col, lw=3.4, alpha=g, zorder=8, solid_capstyle='round')
        lab(ax, cx + 0.72, cy - 0.62, str(p), g, WHITE, 26)
    g = by(t, T[4] - 0.4, 0.5) * (1 - by(t, cue(B, 10, 'One wave') - 0.2)) * a
    if g > 0:                                                              # and all the others
        cx, cy, r = 1.35 + 1.75 * 4, 7.75, 0.62
        ax.add_patch(mp.Circle((cx, cy), r + 0.18, fc=BG, ec='none', alpha=0.72 * g, zorder=6))
        q = np.linspace(0, 2 * math.pi, 90)
        ax.plot(cx + r * np.cos(q), cy + r * np.sin(q), color=YELLOW, lw=2.4, alpha=g, zorder=7)
        for j in (-1, 0, 1):
            ax.plot([cx + 0.24 * j], [cy], 'o', ms=8 + 2 * math.sin(6 * t - 1.2 * j), color=WHITE, alpha=g, mec='none', zorder=8)
        lab(ax, cx + 0.95, cy, 'all the primes', g * by(t, T[7] - 0.3), WHITE, 26, ha='left', bbox=dict(fc=BG, ec='none', alpha=0.72 * g * by(t, T[7] - 0.3), pad=5))
    # the table in it, then the table as one sheet of many, then edge on: the mirror
    ta = by(t, cue(B, 10, 'on one table') - 0.3)
    if ta <= 0:
        return
    yt = np.geomspace(1.0, 2.24, 40)
    arc = np.exp(1j * np.linspace(math.pi / 2, math.pi / 3, 30))
    edge = np.concatenate([1j * yt[::-1], arc, 0.5 + 1j * np.geomspace(math.sqrt(3) / 2, 2.24, 40)])
    X, Y = to_f(edge)
    move = by(t, c_only - 0.4, 1.4)
    shut = by(t, end - 1.75, 1.15)
    turn = lerp(0.0, 1.02, move)                                             # radians turned about the vertical
    turn = lerp(turn, math.pi / 2, shut)
    cx0, cy0 = X.mean(), 4.5
    X2 = (X - to_f(0.25 + 0j)[0])
    k2 = lerp(1.0, 1.0, move)
    cx = lerp(to_f(0.25 + 0j)[0], 8.0, move)
    ylo, yhi = Y.min(), Y.max()
    Yn = lerp(1.0, 1.0, move) * Y
    Ys = lerp(Yn, YEND[0] + (Y - ylo) / (yhi - ylo) * (YEND[1] - YEND[0]), move)
    line = by(t, end - 0.75, 0.35)
    wide = lerp(1.0, 2.6, move)
    if line < 1:
        sheets = [(0, 1.0)] + [(s_, 0.9) for s_ in range(-6, 7) if s_ != 0]
        for s_, w_ in sorted(sheets, key=lambda q_: -abs(q_[0])):
            f = 1.0 if s_ == 0 else by(t, c_only + 0.5 + 0.13 * abs(s_), 0.6) * (1 - shut) * (0.62 - 0.07 * abs(s_))
            if f <= 0:
                continue
            xx = cx + wide * X2 * math.cos(turn) + s_ * 1.02 * math.sin(turn)
            yy = Ys + (0 if s_ == 0 else 0.05 * s_)
            if s_ == 0:
                ax.add_patch(mp.Polygon(np.column_stack([xx, yy]), closed=True, fc=mix('#20304e', '#2c4a78', move), ec='none', alpha=0.85 * ta * move * (1 - line), zorder=4))
                tile_wave(ax, d, amp, cx, wide, turn, move, ylo, yhi, ta * (1 - line))
            glow(ax, xx, yy, YELLOW if s_ == 0 else '#8fa6cf', ta * f * (1 - line), lw=3.4 if s_ == 0 else 2.0, r=2 if s_ == 0 else 1, zorder=6 if s_ == 0 else 3)
    lab(ax, 8, 8.5, 'our table', ta * by(t, c_only + 0.3) * (1 - by(t, end - 2.0, 0.5)), YELLOW, 28)
    lab(ax, 1.5, 8.3, 'schematic', ta * by(t, c_only + 0.5) * (1 - by(t, end - 2.0, 0.5)), GREY, 20)
    mirror(ax, a=line)


def tile_wave(ax, d, amp, cx, wide, turn, move, ylo, yhi, a):
    """The wave on the half tile, carried with it."""
    if a <= 0 or math.cos(turn) < 0.03:
        return
    xs, ys = d['xs'], d['ys']
    i = (xs >= 0) & (xs <= 0.5)
    im = wave_colors(d['fields'][-1][:, i] / 100.0 * amp)
    im[..., 3] = a
    X = lambda x: cx + wide * FK * (x - 0.25) * math.cos(turn)
    Yl = lambda y: 4.5 + FK * (y - VY)
    Y = lambda y: lerp(Yl(y), YEND[0] + (Yl(y) - ylo) / (yhi - ylo) * (YEND[1] - YEND[0]), move)
    h = ax.imshow(im, extent=(X(0.0), X(0.5), Y(ys[0]), Y(ys[-1])), origin='lower', interpolation='bilinear', zorder=5, aspect='auto')
    arc = np.exp(1j * np.linspace(math.pi / 2, math.pi / 3, 30))
    C = np.concatenate([[2.24j], arc, [0.5 + 2.24j]])
    h.set_clip_path(mp.Polygon(np.column_stack([X(C.real), Y(C.imag)]), closed=True, transform=ax.transData))


def draw(fig, t, B):
    base = world(fig)
    base.set_zorder(0)
    if t < 0.55:
        mirror(base)
        return
    top = cam(fig, 8, 4.5, 9, zorder=6)
    heading(top, TITLE, by(t, 0.9, 0.8) * (1 - by(t, cue(B, 0, 'found particles') - 0.4, 0.7)))
    part_box(fig, t, B)
    part_price(fig, t, B)
    part_thread(fig, t, B)
    part_sums(fig, t, B)
    part_wall(fig, t, B)
    part_grow(fig, t, B)
