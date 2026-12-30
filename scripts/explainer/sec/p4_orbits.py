"""Primes are loops (Alain Connes). Strike a loop and you can hear it two ways: as echoes, one for every lap, or as notes, the waves that fit it. Each prime
is such a loop, and Riemann's zeros are the notes: the two lists make one curve. So a table built from a few echoes already knows the notes: its quietest
sound is the one that misses them all, and falls silent on Riemann's zeros, always on the line.

The viewer should come away knowing why a prime is a loop (a ruler cut into p parts without end is the same ruler after a zoom by p, and not before), why the
zeros and the primes say the same thing (echoes and notes of one sound), and why a finite table's silences cannot leave the line (a stray pair would be a second
quietest sound).

Claims (T = theorem of the tree, C = classical, P = the authors' paper, N = computed here; paths under Vendor/Whole/ unless given):
- a loop of length l struck once: echoes at 0, l, 2l, ... are the sum of the notes 2 pi k / l -> C (Poisson's sum); beat 0 draws 25 notes on a loop of length log 2,
  pulses 0.022 wide. Its first five notes stand on the scale at their true heights
- a prime is a loop: the marks k / p^n are the same set after a stretch by c > 0 exactly when c is a power of p, so the zoom closes up first at p, and the loop is log p
  long -> T Nov08/Orbits.lean:84 stab_zInv_iff, :131 stab_zInv_exp_iff. That these are the closed loops of the space of Connes and Consani -> P (On the Jacobian
  of Spec Z, 6.3; Knots, primes and class field theory; `literature/papers/connes2026*.md`). Tick heights are drawn by spacing on the screen, so the drawing has the symmetry
  of the set. Rings and bars are to scale, lap against lap, and every runner keeps one speed (0.351 in log a second) from first to last
- the k-th lap of the loop of p weighs log p / sqrt(p^k) -> T Nov08/KnotsPrimes.lean:90 orbit_weight; both directions weigh the same -> :102 orbit_two_windings; the primes'
  part of Weil's form is the sum over these laps -> :135 primeComb_eq_orbits, :185 weilForm_eq_places. One loop's laps fall like one over the square root of the stretch
- Weil's formula -> T Theorems/Thm_RH_P2M_ConnesRZ_explicit_formula.lean ConnesRZ.explicit_formula; with every zero on the line (`RH.riemann_hypothesis`) it reads, for a
  bell e = 0.022 wide at u > 0: sum over n = p^k of log p / sqrt n * bell(u - log n) = 2 cosh(u/2) - e^(-u/2) / (1 - e^(-2u)) - 2 * sum of cos(g u) e^(-(e g)^2 / 2)
  over the zeros g > 0: the hum, less the zeros, is the loops. The hum is the pole and infinity's own place (T KnotsPrimes.lean:163 levy_density_hasSum). The minus: Connes reads the
  zeros as missing notes, an absorption spectrum -> P. Both sides are computed: with 100 zeros the bumps are 4.4 to 13.3 high, and the two sides differ by at most 0.009 (at the
  left end; 0.002 beyond u = 0.5) -> N
- "here it is again, as sound": it is part one's formula (sec/p1_riemann.py, beat 2: psi(x) = x - sum of x^rho / rho - log 2 pi - (1/2) log(1 - 1/x^2)), differentiated in u = log x and divided by
  sqrt x -> C. The step of psi at n = p^k, height log p, becomes the echo at log n of weight log p / sqrt n; the wave of a zero becomes the pure note e^(i g u); the ramp becomes e^(u/2), which is the
  hum up to the tail e^(-5u/2) / (1 - e^(-2u)) -> N (checked). So the two pictures lie on each other after two changes, both said on screen: the ruler goes from numbers to their logarithms, and each step is divided by
  the root of its number (and all by one common scale). The staircase and its hundred waves are drawn with part one's own functions, over 1 to 48, 0.55 high for its 0.40, and higher in the frame
- the other way: the loops shorter than U, tapered, heard at the pitch t (with the hum's share), are the sum over the zeros of a peak at each, about 9 / U wide; U runs from 1.05 to 4.1 -> T the
  same formula, N. Scaled to the frame's width
- the hum and the echoes shorter than some length, their table, its lowest state, and that its silences sit on zeta's zeros: A. Connes, C. Consani, H. Moscovici, Zeta Spectral Triples,
  arXiv 2511.22755 (27 November 2025) -> P; every number shown is computed here (`compute/receipts/2026-10-30_ground_state` had found it with another basis)
- the table: entries (b_m - b_n)/(m - n), m, n from -16 to 16, of Weil's form on sounds shorter than log x -> T Definitions/Def_U63_ConnesQuadProp41.lean:324 qWeil,
  Theorems/Thm_RH_ConnesVSQuad_specialQ_qWeil.lean; closed forms here, checked against the definition by quadrature -> N. Colour is the sign and size (compressed)
- loudness is that form, and it is the sum over the zeros of the square of the sound's answer there -> T Nov17/ZeroSidePolar.lean:32 weilForm_eq_zeroSide (smooth even sounds),
  with the Riemann hypothesis; checked with 813 zeros -> N. So the quietest sound is nearly silent at the zeros ("tries to"): the reason, not a theorem about how nearly
- the purple curve along the mirror is the sound's Fourier transform by height, divided by a positive function to even it out: its zeros are not touched
- window log 2.99, one echo (2): loudness 8.0e-8, first silence 14.13479 against 14.13473, 4.6 parts in a million; window log 6.99, echoes 2, 3, 2^2, 5: loudness 4.6e-25, first
  silence right to 22 digits -> N
- all its silences are on the line, if the lowest level is simple and its sound even -> T Vendor/Oct31/ConnesVSFull.lean:387 theorem_5_6_vendored (finite table), Theorems/
  Thm_RH_ConnesVS_theorem_6_1.lean and Thm_RH_ConnesVSQuad_theorem_6_1_weil.lean (whole table: isolated lowest level H2, even trial sounds H3): Connes and W. D. van
  Suijlekom, arXiv 2511.23257 (28 November 2025). For the tables shown the lowest level is simple and even, the next one 988 times louder, and all 32 zeros of the finite sum are real -> N
- the step that does it -> T ConnesVSFull.lean:102 real_roots_of_ker_vendored: divide a stray zero s out, v_j = x_j xi_j / (x_j - s) = a + i c; then Im s * (Q(a) + Q(c)) = 0 for Q the loudness above
  the lowest level, Q is never negative, so both a and c are on the lowest level, and one of them is not a multiple of the sound we had. In beat 8 the lowest level, the levels over it and their spacing (by
  powers of ten) are the table's own; how far the two sounds swing is schematic, that the swings cancel is the theorem
- before that, a "what if": the second and third silences of the same table moved together and then off the line, up to 3 units of pitch, to the scale of the mirror; sound, answers and loudness are computed
  from the table: 4.6e-25 becomes 1.9e-8 where they meet and 1.9e-7 at 3 units off (with one echo: 25 times louder where they meet, 28 at half a unit off, 94 at two) -> N. This moved sound
  is no longer the quietest; the argument is the theorem, not this
- that these silences tend to Riemann's zeros as the window grows is open: `hconv`, with H2 and H3 at every level, in Nov10/WireConnes.lean:272. The Riemann hypothesis is
  proved by another road -> `RH.riemann_hypothesis`. Connes and Consani's Sonin trace identity is only a statement in the tree and is not used
- Hilbert and Polya's dream: a self-adjoint operator with the zeros for its spectrum, which would force them onto the line -> C. The level beam stands for self-adjoint: schematic
- Laugesen's Dirac equation (Richard S. Laugesen, arXiv 2612.37040, 22 December 2026): its spectrum is exactly the zeros, and it is not self-adjoint, nor boundedly similar to it -> P;
  a solution at every real tuning -> T Dec25/ZetaDirac/DiracEigen.lean:95 dirac_first, :107 dirac_second; square integrable exactly at the zeros -> T EigenL2.lean:260 memLp_vD_iff. The curve is the
  second component, freed of its own turning: Re W / sqrt F. On any finite set of simple zeros another inner product balances it -> T KreinGram.lean:384 hpForm_span_pos,
  DiracEigen.lean:178 hpForm_dirac_symm; not for all at once in the usual one -> T MetricNotL2.lean:92. Not said in the voice
- the double cover by the golden field: over p, not 5, it comes back as chi_5(p) = 1 or -1 -> T KnotsPrimes.lean:279 chi5_monodromy, :203 fix_card_units, :497 card_components_mul_orderOf. The loops over
  p are the primes over p: two if x^2 = x + 1 has two roots modulo p, one, twice as long, if it has none, and one for p = 5 -> T Nov08/GoldenResidue.lean:820 maximal_split, :834 P_ne, :752
  maximal_inert, :788 maximal_ram, :802 c_ram. Modulo 11 the roots are 4 and 8, modulo 2 there is none -> N. One full turn of the pair stands for 1 and a half turn for -1: the turning
  itself is the drawing's, and side by side the two loops are not to scale (log 11 is 3.46 times log 2). The words name eleven and two only; five, where the rule has one double root, neither splits nor stays whole
Changed for the script edit, 27 December: beat 4 looks back to the staircase of part one and drops its steps onto the echoes; beat 10 says the rule first, then takes eleven and two one at a time, and only then
side by side; a breath after beats 0, 2 and 7; "forever" in one word.
New in Part IV. It opens and closes on the mirror.
"""
from engine import cue as word_at
from kit import *
import matplotlib.patheffects as pe
import p4_join as J

TITLE = 'Primes are loops'
BEATS = [
    ("Of loops, says Alain Connes, one for every prime. To hear why, strike one. The pulse runs round both ways, and comes home: an echo every "
     "lap. But the same sound is a stack of pure notes, the waves that fit the loop. One sound, heard two ways.", 0.8,
     "Of loops, says Alain Conn, one for every prime. To hear why, strike one. The pulse runs round both ways, and comes home: an echo every "
     "lap. But the same sound is a stack of pure notes, the waves that fit the loop. One sound, heard two ways."),
    ("So which loop is a prime? Take a ruler, cut into halves, and halves again, without end. Zoom in, and at exactly twice the "
     "size, it's the same ruler. You're home.", 0.1),
    ("Cut by threes, and nothing short of three brings it home. In the space that Connes and Caterina Consani study, that's a prime: a closed loop, as long "
     "as its logarithm.", 0.8,
     "Cut by threes, and nothing short of three brings it home. In the space that Conn and Caterina Consani study, that's a prime: a closed loop, as long "
     "as its logarithm."),
    ("Set a runner on every loop, all at one speed, and mark each time one gets home. Two. Three. Two again. Five. Every extra lap counts for less.", 0.2),
    ("And the notes? In part one, the waves of Riemann's zeros added up to the steps of the primes. Here it is again, as sound. Take a smooth hum, and take "
     "out one note for each zero. Ten. A hundred: the same echoes. That's Weil's formula: the hum, less the sum over the zeros, is the sum over the loops.", 0.2,
     "And the notes? In part one, the waves of Riemann's zeros added up to the steps of the primes. Here it is again, as sound. Take a smooth hum, and take "
     "out one note for each zero. Ten. A hundred: the same echoes. That's Vay's formula: the hum, less the sum over the zeros, is the sum over the loops."),
    ("Add up the loops instead, and the sound swells at the zeros. A few give only a blur.", 0.2),
    ("So Connes, Consani and Henri Moscovici listen differently. Keep the hum, and only the echoes up to some length. One table of numbers then tells how "
     "loud any sound that short will be. Ask for the quietest.", 0.0,
     "So Conn, Consani and Henri Moscovici listen differently. Keep the hum, and only the echoes up to some length. One table of numbers then tells how "
     "loud any sound that short will be. Ask for the quietest."),
    ("Loud means striking the zeros' notes, so the quietest sound tries to fall silent at each. With one echo in the table, its first silence is right "
     "to a few parts in a million. With three more, to twenty digits.", 0.8),
    ("Its silences all sit on the line. A pair that strayed could be divided out, leaving two sounds whose loudness, above the quietest, adds up to "
     "nothing. Neither can be below it, so both are just as quiet. But if the quietest stands alone, as it does here, and sounds the same backwards, "
     "that can't be: a theorem, by Connes and Walter van Suijlekom. Whether the match goes on forever is open.", 0.2,
     "Its silences all sit on the line. A pair that strayed could be divided out, leaving two sounds whose loudness, above the quietest, adds up to "
     "nothing. Neither can be below it, so both are just as quiet. But if the quietest stands alone, as it does here, and sounds the same backwards, "
     "that can't be: a theorem, by Conn and Walter van Soylekom. Whether the match goes on forever is open."),
    ("An older dream is named after Hilbert and Pólya: one operator, with the zeros for its tones, so evenly balanced that they'd have to lie on the "
     "line. Richard Laugesen's new equation has exactly those tones. The balance is what's missing.", 0.2),
    ("A loop can say more. Take the golden ratio's rule: a number whose square is itself plus one. Count in elevens, and two numbers obey it. So lay two strands "
     "along eleven's loop, and they close up as two. Count in twos, and none does. Round two's loop the strands change places, and only a second lap brings them "
     "home. That's how a prime splits, or doesn't.", 0.5),
    ("One loop for each prime. And as you go round, something turns.", 1.4),
]


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


HALO = [pe.withStroke(linewidth=5, foreground=BG)]


def lab(ax, x, y, s, a, color=WHITE, size=24, ha='center', va='center', z=30, **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1.0, a), ha=ha, va=va, zorder=z, path_effects=HALO, **kw)


# ------------------------------------------------------------------------------------------------------------ the numbers

EPS = 0.022                                         # width of an echo, in units of log
PRIMES = (2, 3, 5, 7, 11, 13)
NN = 16                                             # the table runs over -NN .. NN: 33 by 33
XS = (2.99, 6.99)                                   # the window: sounds shorter than log 2.99, then log 6.99


@lru_cache(maxsize=None)
def powers(top=60):
    """(n, p, k, log n, log p / sqrt n) for the prime powers n = p^k up to `top`."""
    out = []
    for p in primes_upto(top):
        q, k = int(p), 1
        while q <= top:
            out.append((q, int(p), k, math.log(q), math.log(int(p)) / math.sqrt(q)))
            q, k = q * int(p), k + 1
    return tuple(sorted(out))


def bell(u, e=EPS):
    return np.exp(-0.5 * (u / e) ** 2) / (e * math.sqrt(2 * math.pi))


def echoes(u, upto=99.0, soft=0.04, top=60):
    """The curve of the loops: at log n, for n = p^k, a bump of weight log p / sqrt(n). Only those with log n < upto."""
    y = np.zeros_like(u)
    for n, p, k, l, w in powers(top):
        a = ease((upto - l) / soft)
        if a > 0:
            y += a * w * bell(u - l)
    return y


def hum(u):
    """The smooth part: the pole's 2 cosh(u/2) less the real place's e^(-u/2) / (1 - e^(-2u)), smoothed like the rest."""
    return 2 * np.cosh(u / 2) * math.exp(EPS ** 2 / 8) - np.exp(-u / 2) / (1 - np.exp(-2 * u))


def taper(u, U):
    """An even bump on [-U, U], the overlap of a half wave with itself: its transform is a square, so never negative."""
    v = np.minimum(np.abs(u) / U, 1.0)
    return (1 - v) * np.cos(math.pi * v) + np.sin(math.pi * v) / math.pi


def swell(t, U):
    """The loops shorter than U heard at the pitches t: by Weil's formula the sum over the zeros of K(g - t) + K(g + t), K the transform of the taper."""
    from scipy.special import digamma
    n = 6000
    u = (np.arange(n) + 0.5) * U / n
    w = taper(u, U)
    lw = 2 * np.exp(-u / 2) / (1 - np.exp(-2 * u))
    c = np.cos(np.outer(t, u))
    tail = float(-np.log(np.tanh(U / 4)) + 2 * np.arctan(np.exp(-U / 2)))                # integral of lw beyond U
    y = (digamma(0.25) - math.log(math.pi) + tail) + (lw * (1 - w * c)).sum(1) * U / n + (4 * np.cosh(u / 2) * w * c).sum(1) * U / n
    for k, p, j, l, m in powers(int(math.exp(U)) + 1):
        if l < U:
            y -= 2 * m * float(taper(np.array(l), U)) * np.cos(t * l)
    return y / (8 * U / math.pi ** 2)


# the Weil table, from its definition: Definitions/Def_U63_ConnesQuadProp41.lean qWeil, every integral in closed form

def weil_table(mp, x, N):
    """b[n], d[n]: the entry (m, n) of the table is (b_m - b_n)/(m - n), and d_n on the diagonal (b odd, d even)."""
    from mpmath import mpf, mpc
    pi, L = mp.pi, mp.log(x)
    pr = [(mp.log(p) / mp.sqrt(n), mp.log(n)) for n, p, k, _, _ in powers() if n < x]
    a = [mpf(4 * k + 1) / 2 for k in range(int(mp.dps * 2.4 / (2 * float(L))) + 6)]
    ex = [mp.exp(-t * L) for t in a]
    half = (mpf(1) / 2, -mpf(1) / 2)
    b, d = [], []
    for n in range(N + 1):
        w = 2 * pi * n / L
        z = mpc(mpf(1) / 4, w / 2)
        psi0, psi1 = mp.psi(0, z), mp.psi(1, z)
        s = (psi0.imag - sum(2 * w * e / (t * t + w * w) for t, e in zip(a, ex))) / (2 * pi)
        s -= sum(w * (1 - mp.exp(c * L)) / (c * c + w * w) for c in half) / pi
        s -= sum(m * mp.sin(2 * pi * n * (1 - l / L)) for m, l in pr) / pi
        b.append(s)
        q = psi0.real - mp.log(pi) + sum(2 * t * e / (t * t + w * w) for t, e in zip(a, ex))
        q += (psi1.real / 2 - sum(2 * (t * t - w * w) / (t * t + w * w) ** 2 * e + 2 * t * L * e / (t * t + w * w) for t, e in zip(a, ex))) / L
        for c in half:
            g, r = mp.exp(c * L), c * c + w * w
            q += 2 * (c * (g - 1) / r - ((g - 1 + c * L * g) / r - 2 * c * c * (g - 1) / r ** 2) / L)
        q -= sum(2 * m * (1 - l / L) * mp.cos(2 * pi * n * (1 - l / L)) for m, l in pr)
        d.append(q)
    return b, d


def entry(b, d, m, n):
    B = lambda k: b[k] if k >= 0 else -b[-k]
    return d[abs(m)] if m == n else (B(m) - B(n)) / (m - n)


def halves(mp, b, d, N):
    """The table on the sounds that read the same backwards (basis e_0, (e_k + e_-k)/sqrt 2), and on those that change sign."""
    r = 1 / mp.sqrt(2)
    E, O = mp.matrix(N + 1, N + 1), mp.matrix(N, N)
    for i in range(N + 1):
        for j in range(N + 1):
            E[i, j] = (1 if i else r) * (1 if j else r) * (entry(b, d, i, j) + entry(b, d, i, -j))
            if i and j:
                O[i - 1, j - 1] = entry(b, d, i, j) - entry(b, d, i, -j)
    return E, O


def quietest(mp, E):
    from mpmath import mpf
    A, p = mp.LU_decomp(E)
    v = mp.matrix([mpf(1) / (1 + i) for i in range(E.rows)])
    for _ in range(9):
        v = mp.U_solve(A, mp.L_solve(A, v, p))
        v = v / mp.norm(v)
    return v if v[0] > 0 else -v


GT = np.linspace(0.4, 56, 700)                      # pitches at which a sound's answer is drawn


def answer(mp, v, L):
    """The transform of the sound v at the pitches GT, over the positive factor |s(s-1) Gamma(s/2)| at s = 1/2 + it, and evened out."""
    from mpmath import mpf, mpc
    xi = [v[0]] + [v[k] / mp.sqrt(2) for k in range(1, len(v))]
    out = []
    for t in GT:
        t = mpf(float(t))
        s, z = t * L / (2 * mp.pi), mpc(mpf(1) / 4, t / 2)
        f = mp.sin(mp.pi * s) * (-xi[0] / s + sum(2 * s * xi[j] / (j * j - s * s) for j in range(1, len(xi))))
        out.append(float(f / abs((t * t + mpf(1) / 4) * mp.gamma(z))))
    f = np.array(out)
    K = np.exp(-0.5 * ((GT[:, None] - GT[None]) / 3.0) ** 2)                 # its height evened out by the local mean of log |f|: where it is nought does not move
    return f / np.exp(K @ np.log(np.abs(f) + 1e-300) / K.sum(1)) / 2


@lru_cache(maxsize=None)
def even_out():
    from scipy.special import loggamma
    K = np.exp(-0.5 * ((GT[:, None] - GT[None]) / 3.0) ** 2)
    return K / K.sum(1, keepdims=True), np.log(GT ** 2 + 0.25) + np.real(loggamma(0.25 + 0.5j * GT))


def answer_loud(v, L):
    """The same in floating point: enough for a sound that is not nearly silent."""
    s = GT * L / (2 * math.pi)
    xi = np.concatenate([[v[0]], np.asarray(v[1:]) / math.sqrt(2)])
    j = np.arange(1, len(xi))
    f = np.sin(math.pi * s) * (-xi[0] / s + (2 * s[:, None] / (j * j - s[:, None] ** 2)) @ xi[1:])
    K, la = even_out()
    g = np.log(np.abs(f) + 1e-300) - la
    return np.sign(f) * np.exp(g - K @ g) / 2


def loudness(v, Q):
    w = np.concatenate([v[:0:-1] / math.sqrt(2), [v[0]], v[1:] / math.sqrt(2)])
    return float(w @ Q @ w)


def silence(mp, v, L, t0):
    from mpmath import mpf
    import mpmath
    xi = [v[0]] + [v[k] / mp.sqrt(2) for k in range(1, len(v))]

    def f(t):
        s = t * L / (2 * mp.pi)
        return -xi[0] / s + sum(2 * s * xi[j] / (j * j - s * s) for j in range(1, len(xi)))
    return mpmath.findroot(f, t0, tol=mpf(10) ** -50, maxsteps=80)


def prepare(work):
    path = data_path(work, 'p4_orbits_2.npz')
    if os.path.exists(path):
        return
    from mpmath import mp, mpf, eigsy
    from sage.all import pari
    out = {'zeros': np.array([float(v) for v in pari('lfunzeros(1,240)')])[:100]}
    mp.dps = 75
    # the quietest sound of every window from log 2.99 to log 6.99
    LL = np.linspace(math.log(XS[0]), math.log(XS[1]), 49)
    tab, st, ans, dig = [], [], [], []
    z1 = mpf(out['zeros'][0])
    for i, l in enumerate(LL):
        x = mpf('2.99') if i == 0 else mpf('6.99') if i == len(LL) - 1 else mp.exp(mpf(float(l)))
        L = mp.log(x)
        b, d = weil_table(mp, x, NN)
        E, O = halves(mp, b, d, NN)
        v = quietest(mp, E)
        z1 = silence(mp, v, L, z1)
        tab.append([[float(entry(b, d, m, n)) for n in range(-NN, NN + 1)] for m in range(-NN, NN + 1)])
        st.append([float(c) for c in v])
        ans.append(answer(mp, v, L))
        dig.append(mp.nstr(z1, 30))
        if i in (0, len(LL) - 1):
            out[f'even{int(i > 0)}'] = np.array([float(mp.log10(q)) for q in eigsy(E, eigvals_only=True)])
            out[f'odd{int(i > 0)}'] = np.array([float(mp.log10(q)) for q in eigsy(O, eigvals_only=True)])
    out.update(LL=LL, table=np.array(tab), state=np.array(st), answer=np.array(ans), digits=np.array(dig))
    out['true1'] = np.array(mp.nstr(mp.zetazero(1).imag, 30))
    # what if two silences left the line: the second and third of the last table, moved together (12 steps), then apart, off the line (12 steps to 3 units of pitch)
    z2, z3 = silence(mp, v, L, mpf(out['zeros'][1])), silence(mp, v, L, mpf(out['zeros'][2]))
    c = L / (2 * mp.pi)
    st, ans, loud = [], [], []
    for i in range(25):
        f, h, mid = mpf(min(i, 12)) / 12, mpf(max(0, i - 12)) / 4, (z2 + z3) / 2
        s_, t_ = (z2 + (mid - z2) * f) * c, (z3 + (mid - z3) * f) * c
        if h:
            s_, t_ = mp.mpc(mid, h) * c, mp.mpc(mid, -h) * c
        w = mp.matrix([v[k] * mp.re((k * k - s_ ** 2) * (k * k - t_ ** 2)) / ((k * k - (z2 * c) ** 2) * (k * k - (z3 * c) ** 2)) for k in range(NN + 1)])
        w = w / mp.norm(w)
        st.append([float(q) for q in w])
        ans.append(answer(mp, w, L))
        loud.append(float(mp.log10((w.T * E * w)[0])))
    out.update(stray_state=np.array(st), stray_answer=np.array(ans), stray_loud=np.array(loud))
    # the sound settles: v(s) = e^(-s Q) v(0), at the first window
    b, d = weil_table(mp, mpf('2.99'), NN)
    E, _ = halves(mp, b, d, NN)
    ev, V = eigsy(E)
    v0 = mp.matrix([mpf(c) for c in (0.35, -0.62, 0.55, 0.40, -0.33, 0.30, 0.18, -0.22, 0.12, 0.10, -0.08, 0.06, -0.05, 0.04, 0.03, -0.02, 0.02)])
    c = V.T * v0
    if c[0] * V[0, 0] < 0:
        c, v0 = -c, -v0
    ss = np.concatenate([[0.0], 10 ** np.linspace(-1.3, 4.2, 47)])
    st, ans, loud = [], [], []
    for s in ss:
        w = V * mp.matrix([c[i] * mp.exp(-mpf(float(s)) * ev[i]) for i in range(NN + 1)])
        w = w / mp.norm(w)
        st.append([float(q) for q in w])
        ans.append(answer(mp, w, mp.log(mpf('2.99'))))
        loud.append(float(mp.log10((w.T * E * w)[0])))
    out.update(settle_state=np.array(st), settle_answer=np.array(ans), settle_loud=np.array(loud))
    # the loops heard as pitches, for windows from 1.05 to 4.1
    out['UU'] = np.linspace(1.05, 4.1, 50)
    out['swell'] = np.array([swell(GT, U) for U in out['UU']])
    # Laugesen's solution: Re W(x) / sqrt F(x), W the integral of F(s) e^(2 i l s) up to x
    mp.dps = 40
    x = np.linspace(-0.8, 0.0, 6401)
    F = np.zeros_like(x)
    for n in range(1, 6):                                                    # F is even; the series is used where it converges fast, at -x
        F += 4 * (2 * math.pi ** 2 * n ** 4 * np.exp(-9 * x) - 3 * math.pi * n ** 2 * np.exp(-5 * x)) * np.exp(-math.pi * n ** 2 * np.exp(-4 * x))
    h = x[1] - x[0]
    out['lam'] = np.linspace(12.0, 27.0, 301)
    R = []
    for l in out['lam']:
        f = F * np.cos(2 * l * x)
        W = np.concatenate([[0], np.cumsum((f[1:] + f[:-1]) / 2)]) * h
        g = F * (-2 * l * np.sin(2 * l * x)) + np.gradient(F, h) * np.cos(2 * l * x)
        W = W - h * h / 12 * (g - g[0])                                      # Euler and Maclaurin's first correction
        s = mp.mpc(0.5, l)
        Xi = float((s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)).real)
        r = np.concatenate([W, (Xi - W[::-1])[1:]]) / np.sqrt(np.concatenate([F, F[::-1][1:]]))
        R.append(r[::8])
    out['lx'] = np.linspace(-0.8, 0.8, 12801)[::8]
    out['laug'] = np.array(R)
    np.savez(path, **out)


@lru_cache(maxsize=None)
def D():
    return dict(np.load(data_path(workdir(), 'p4_orbits_2.npz')))


# -------------------------------------------------------------------------------------------------------------- the stage

XM = 2.3                                            # the mirror, once it has moved over to be the scale of notes
ECHO, NOTE = BLUE, GOLD
TEN = 10


def GY(g):
    return 1.0 + 0.138 * np.asarray(g, float)


class Track:
    """The line of echoes: distance round (or time, at one speed) to the right, loudness up."""

    def __init__(self, y0, sy, umax=2.72):
        self.y0, self.sy, self.umax = y0, sy, umax

    def X(self, u):
        return 4.7 + 10.6 * np.asarray(u, float) / self.umax

    def grid(self, u0=0.0, u1=None, n=1500):
        return np.linspace(u0, self.umax if u1 is None else min(u1, self.umax), n)

    def floor(self, ax, a):
        if a > 0:
            ax.plot([4.7, 15.3], [self.y0] * 2, color=DIM, lw=1.8, alpha=a, zorder=2, solid_capstyle='round')

    def curve(self, ax, u, y, color, a, fill=0.0, lw=2.4, z=4):
        if a <= 0 or len(u) < 2:
            return
        x, v = self.X(u), self.y0 + self.sy * y
        if fill > 0:
            ax.fill_between(x, self.y0, v, color=color, alpha=fill * a, lw=0, zorder=z - 1)
        glow(ax, x, v, color, a, lw=lw, r=2, zorder=z)


def window(t, B):
    """How long a sound may be: log 2.99 (one echo fits), then up to log 6.99 (four do)."""
    LL = D()['LL']
    return keyed(t, [(cue(B, 7, 'With three more') - 0.1, LL[0]), (cue(B, 7, 'twenty') + 0.8, LL[-1])])


def track_at(t, B):
    s4, s5, s6 = B.s(4), B.s(5), B.s(6)
    y0, sy = keyed(t, [(cue(B, 4, 'Take a') - 0.15, (1.55, 0.135)), (cue(B, 4, 'Take a') + 1.0, (2.35, 0.32)), (s6 - 0.2, (2.35, 0.32)), (s6 + 1.0, (1.55, 0.135))])
    blur, op = cue(B, 5, 'A few'), cue(B, 8, 'Whether the match')
    um = keyed(t, [(s5 + 0.2, 2.72), (cue(B, 5, 'Add up') + 1.2, 4.2), (blur - 0.1, 4.2), (blur + 1.3, 2.72), (op, 2.72), (B.e(8), 4.6)])
    return Track(y0, sy, um)


NAMES = {2: '2', 3: '3', 4: '2²', 5: '5', 7: '7', 8: '2³', 9: '3²', 11: '11', 13: '13'}


def ticks(ax, T, a, upto=99.0, hot=None):
    for n, p, k, l, w in powers():
        if l > min(upto, T.umax - 0.03):
            break
        x = float(T.X(l))
        ax.plot([x, x], [T.y0 - 0.09, T.y0], color=GREY, lw=1.6, alpha=a, zorder=3)
        if n in NAMES:
            f = min(1.0, max(0.0, (float(T.X(0.134)) - 5.08) / 0.08)) if n in (7, 8, 9, 11, 13) else 1.0
            lab(ax, x, T.y0 - 0.38, NAMES[n], a * f, WHITE if hot is None or hot(n) else DIM, 23)


def mirror_at(ax, t, B):
    """The mirror: it opens the chapter, moves over to be the scale of notes, and comes back at the end."""
    s10, s11 = B.s(10), B.s(11)
    x = keyed(t, [(2.3, 8.0), (3.7, XM)])
    a = (1 - at(t, s10 - 0.2, 0.7)) * keyed(t, [(B.s(1), 1.0), (B.s(1) + 1.0, 0.35), (B.s(4) - 0.2, 0.35), (B.s(4) + 0.6, 1.0)])
    if a > 0:
        J.mirror(ax, a, cx=x)
    b = at(t, B.e(11) - 1.75, 0.55)
    if b > 0:
        J.mirror(ax, b)
    return x


def zeros_at(ax, t, a, x, color=WHITE, ms=9, loud=None):
    for k, g in enumerate(D()['zeros'][:TEN]):
        m = a if loud is None else a * (0.45 + 0.55 * loud[k])
        c = color if loud is None else mix(WHITE, RED, float(loud[k]))
        glowdot(ax, x, float(GY(g)), c, m, ms=ms * (1 if loud is None else 1 + 0.55 * float(loud[k])), r=2, zorder=8)


# ------------------------------------------------------------------------------------------------- beat 0: strike one loop

RX, RY, RCX, RCY = 3.5, 1.25, 10.0, 5.95
HOME = -1.15
LAP = math.log(2)


def ring_shape(ax, h, a, cx, cy, rx, ry, A, color=ECHO):
    """A loop seen at a slant, lifted by h(angle); a curtain hangs from the wave to the loop at rest."""
    q = np.linspace(0, 2 * math.pi, 361)
    x, y = cx + rx * np.cos(q), cy + ry * np.sin(q)
    v = y + A * h(q)
    if np.abs(v - y).max() > 0.01:
        ax.plot(x, y, color=DIM, lw=1.6, alpha=a, zorder=3)
        Q = np.stack([np.column_stack([x[:-1], y[:-1]]), np.column_stack([x[1:], y[1:]]), np.column_stack([x[1:], v[1:]]), np.column_stack([x[:-1], v[:-1]])], 1)
        ax.add_collection(PolyCollection(Q, facecolors=color, edgecolors='none', alpha=0.25 * a, zorder=3))
    glow(ax, x, v, color, a, lw=3.0, r=2, zorder=5)


def wrap(q):
    return (q + math.pi) % (2 * math.pi) - math.pi


def scene_strike(ax, t, B):
    s1 = B.s(1)
    if t > s1 + 0.1:
        return
    zs = D()['zeros'][:TEN]
    a = 1 - at(t, s1 - 0.45, 0.5)
    xm = keyed(t, [(2.3, 8.0), (3.7, XM)])
    ts, same, notes, two = cue(B, 0, 'The pulse') + 0.1, cue(B, 0, 'But the same'), cue(B, 0, 'pure notes'), cue(B, 0, 'One sound')
    # the zeros on the mirror, each one a tone
    for k, g in enumerate(zs):
        on = at(t, 0.95 + 0.09 * k, 0.4) * (1 - at(t, same - 0.6, 0.6))
        glowdot(ax, xm, float(GY(g)), WHITE, on, ms=9, r=2, zorder=8)
        w = (t - 0.95 - 0.09 * k) / 1.7
        if 0 < w < 1:
            u = np.linspace(0, 1, 260)
            for sg in (1, -1):
                ax.plot(xm + sg * u * 5.6 * w ** 0.6, GY(g) + 0.17 * np.sin(0.42 * g * 5.6 * w ** 0.6 * u - 9 * w) * (1 - u) * (1 - w), color=NOTE,
                        lw=2.2, alpha=min(1.0, 1.5 * (1 - w)), zorder=4)
    # the loop
    r = at(t, cue(B, 0, 'strike one') - 0.9, 0.9) * a
    if r <= 0:
        return
    speed = LAP / 1.16                                                       # one lap in 1.16 s
    u = max(0.0, (t - ts) * speed)
    lit = [ease((t - notes + 0.15 - 0.42 * k) / 0.4) for k in range(5)]      # the notes come in one by one
    st = at(t, same + 0.1, 0.8)
    back = at(t, two + 0.9, 0.7)
    sig = 0.20

    def h(q):
        p = 2 * math.pi * u / LAP
        q = q - HOME
        if t < ts:                                                           # the finger comes down
            return np.exp(-0.5 * (wrap(q) / sig) ** 2) * at(t, ts - 0.35, 0.35)
        run = 0.5 * (np.exp(-0.5 * (wrap(q - p) / sig) ** 2) + np.exp(-0.5 * (wrap(q + p) / sig) ** 2))
        k = max([j + 1 for j in range(5) if lit[j] > 0.5] + [1])
        wave = 0.42 * np.cos(k * q) * math.cos(2 * math.pi * 1.1 * (t - ts))
        s = st * (1 - back)
        return run * (1 - s) + wave * s
    ring_shape(ax, h, r, RCX, RCY, RX, RY, 1.45)
    hx, hy = RCX + RX * math.cos(HOME), RCY + RY * math.sin(HOME)
    ax.plot([hx, hx], [hy - 0.26, hy], color=WHITE, lw=3, alpha=r, zorder=6)
    lab(ax, hx, hy - 0.5, 'home', r, GREY, 23)
    # the echoes
    T = Track(1.55, 0.135)
    T.floor(ax, r)
    uu = T.grid(0, max(1e-3, u))
    y = sum(np.exp(-0.5 * ((uu - m * LAP) / EPS) ** 2) for m in range(5)) * 14
    T.curve(ax, uu, y, ECHO, r * at(t, ts, 0.2), fill=0.25)
    for m in range(1, 4):
        lab(ax, float(T.X(m * LAP)), 1.12, ('one lap', 'two laps', 'three laps')[m - 1], r * at(t, ts + m * LAP / speed, 0.3), GREY, 23)
    if u < T.umax:
        glowdot(ax, float(T.X(u)), T.y0, WHITE, r * at(t, ts, 0.2), ms=7, r=2)
    flash = math.exp(-((t - two - 0.45) / 0.35) ** 2)
    lab(ax, 15.3, 3.85, 'echoes', r * at(t, cue(B, 0, 'an echo'), 0.5) * (1 + 0 * flash), ECHO, 27 + 5 * flash, ha='right')
    # its notes: evenly spaced, since a whole number of waves has to fit
    fl2 = math.exp(-((t - two - 1.0) / 0.35) ** 2)
    lab(ax, XM, 8.48, 'notes', a * at(t, notes - 0.1, 0.5), NOTE, 27 + 5 * fl2)
    part = np.ones_like(T.grid())
    for k in range(1, 6):
        g = 2 * math.pi * k / LAP
        glowdot(ax, XM, float(GY(g)), NOTE, a * lit[k - 1], ms=12, r=3, zorder=9)
    full = ease((t - notes - 2.0) / 1.0)
    ug = T.grid()
    for k in range(1, 26):
        c = lit[k - 1] if k <= 5 else ease(full * 21 - (k - 5) + 1)
        part = part + 2 * c * np.cos(2 * math.pi * k * ug / LAP) * math.exp(-0.5 * (EPS * 2 * math.pi * k / LAP) ** 2)
    T.curve(ax, ug, part * EPS * math.sqrt(2 * math.pi) / LAP * 14, NOTE, a * lit[0], lw=2.2, z=6)


# ----------------------------------------------------------------------------------------- beats 1 and 2: a ruler that comes home

RUX, RUY, UNIT, RUW = 7.85, 6.15, 1.82, 7.5
DCX, DCY = 5.95, 6.15


def ruler(ax, p, z, a, down=False, color=ECHO, reveal=9.0, gold=0.0):
    """The marks k / p^n, all n: the longer the wider their spacing on the screen, so that a zoom by p gives back the same picture."""
    if a <= 0:
        return
    lp = math.log2(p)
    lz = math.log(z) / math.log(p)
    seg, wid, col = [], [], []
    c0 = np.array([*rgb(color), 1.0]) * (1 - gold) + np.array([*rgb(GOLD), 1.0]) * gold
    for n in range(-3, 14):
        sp = UNIT * z / p ** n
        if sp > 4 * RUW or sp < 0.045:
            continue
        e = (n - lz) * lp
        h = 1.55 / (1 + 2 ** (0.8 * (e - 0.8)))
        f = min(1.0, max(0.0, reveal - max(0, n))) * min(1.0, (sp - 0.045) / 0.05)
        if f <= 0:
            continue
        k = np.arange(1, int(RUW / sp) + 1)
        k = k[k % p != 0]
        for x in RUX + k * sp:
            seg.append([(x, RUY), (x, RUY + (-1 if down else 1) * h * f)])
            wid.append(max(1.0, 2.8 - 0.35 * e))
            c = c0.copy()
            c[3] = f * a * (0.55 if down else 1.0)
            col.append(c)
    seg.append([(RUX, RUY), (RUX, RUY + (-1 if down else 1) * 1.55)])
    wid.append(3.4)
    c = c0.copy()
    c[3] = a * (0.55 if down else 1.0)
    col.append(c)
    ax.add_collection(LineCollection(seg, colors=np.clip(col, 0, 1), linewidths=wid, zorder=5, capstyle='butt'))
    if not down:
        ax.plot([RUX, RUX + RUW], [RUY, RUY], color=GREY, lw=1.8, alpha=a, zorder=4)
        for v, s in ((0.25, '¼'), (0.5, '½'), (1, '1'), (2, '2'), (3, '3'), (4, '4')) if p == 2 else ((1 / 3, '1/3'), (1, '1'), (2, '2'), (3, '3'), (4, '4')):
            x = v * z * UNIT
            if x < RUW and (v >= 1 or reveal > 1):
                lab(ax, RUX + x, RUY + 1.9, s, a * min(1.0, max(0.0, (x - 0.55) / 0.3)) * min(1.0, (RUW - x) / 0.3 + 0.2), WHITE, 25)


def dial_loop(ax, share, a, r, cx=DCX, cy=DCY, home=0.0):
    q = np.linspace(0, 2 * math.pi, 200)
    glow(ax, cx + r * np.cos(q), cy + r * np.sin(q), mix(ECHO, GOLD, home), a, lw=3.0, r=2, zorder=5)
    ax.plot([cx + r - 0.13, cx + r + 0.13], [cy, cy], color=WHITE, lw=3, alpha=a, zorder=6)
    glowdot(ax, cx + r * math.cos(2 * math.pi * share), cy + r * math.sin(2 * math.pi * share), WHITE, a, ms=12, r=3, zorder=8)


R2 = 1.02                                          # the loop of two; that of p is log p / log 2 times as long


def scene_ruler(ax, t, B):
    s1, s2 = B.s(1), B.s(2)
    out = cue(B, 2, 'In the space') - 0.1
    a = at(t, s1 - 0.35, 0.6) * (1 - at(t, out, 0.6))
    if a <= 0:
        return
    T = Track(1.55, 0.135)
    # two
    tk, zi, hm, cut = cue(B, 1, 'Take a ruler') - 0.2, cue(B, 1, 'Zoom in') + 0.1, cue(B, 1, "it's the same ruler") + 0.1, cue(B, 1, 'cut into')
    a2 = at(t, tk, 0.6) * (1 - at(t, s2 - 0.3, 0.4))
    v = min(1.0, max(0.0, (t - zi) / (hm - zi)))
    z = 2 ** (v * v * (3 - 2 * v) * 0.6 + 0.4 * v)
    g2 = at(t, hm - 0.05, 0.25)
    rev = 0.05 + keyed(t, [(cut + 0.1, 0.95), (cut + 0.8, 1.95), (cue(B, 1, 'halves again') - 0.2, 1.95), (cue(B, 1, 'without end') + 0.5, 9.0)])
    ruler(ax, 2, z, a2, reveal=rev, gold=g2)
    ruler(ax, 2, 1.0, a2 * at(t, zi - 0.5, 0.5), down=True, color=GREY, reveal=9.0, gold=g2 * 0.8)
    # three
    cu, z0, z1 = s2 - 0.1, cue(B, 2, 'nothing short') - 0.1, cue(B, 2, 'home') + 0.15
    a3 = at(t, cu, 0.4) * (1 - at(t, out, 0.5))
    v3 = min(1.0, max(0.0, (t - z0) / (z1 - z0)))
    zz = 3 ** v3
    g3 = at(t, z1 - 0.05, 0.25)
    ruler(ax, 3, zz, a3, gold=g3)
    ruler(ax, 3, 1.0, a3, down=True, color=GREY, gold=g3 * 0.8)
    on3 = t > s2 - 0.1
    lab(ax, 15.3, 3.95, 'zoom  %.2f' % (zz if on3 else z), (a3 if on3 else a2) * (at(t, zi - 0.3) if not on3 else 1), mix(WHITE, GOLD, g3 if on3 else g2), 28, ha='right')
    # the loop: the struck ring turns to face us; one full zoom is once round
    m = at(t, s1 - 0.35, 1.0)
    share = (math.log(zz) / math.log(3)) if on3 else math.log(z) / math.log(2)
    r = R2 * lerp(1.0, math.log(3) / math.log(2), at(t, s2 - 0.1, 0.7))
    if m < 1:
        q = np.linspace(0, 2 * math.pi, 200)
        glow(ax, lerp(RCX, DCX, m) + lerp(RX, r, m) * np.cos(q), lerp(RCY, DCY, m) + lerp(RY, r, m) * np.sin(q), ECHO, 1.0, lw=3.0, r=2, zorder=5)
    else:
        dial_loop(ax, share, a, r, home=(g3 if on3 else g2 * (1 - at(t, s2 - 0.5, 0.3))))
    for t0, ok in ((hm, not on3), (z1, on3)):
        w = (t - t0) / 1.6
        if ok and 0 < w < 1:
            glow(ax, DCX + (r + 0.75 * w) * np.cos(np.linspace(0, 6.3, 160)), DCY + (r + 0.75 * w) * np.sin(np.linspace(0, 6.3, 160)), GOLD, a * (1 - w) ** 1.5, lw=2.2, r=1, zorder=4)
            glowdot(ax, DCX + r, DCY, GOLD, a * (1 - w), ms=14 + 14 * w, r=3, zorder=7)
    # and it lands on the line of echoes
    T.floor(ax, a)
    uu = T.grid()
    f = 0.30 + 0.70 * g2
    y = sum(np.exp(-0.5 * ((uu - k * LAP) / EPS) ** 2) for k in range(5)) * 14
    T.curve(ax, uu, y, ECHO, a * (1 - at(t, tk, 0.5)), fill=0.25)
    for p, g in ((2, g2), (3, g3)):
        l = math.log(p)
        T.curve(ax, uu[np.abs(uu - l) < 0.12], 14 * np.exp(-0.5 * ((uu[np.abs(uu - l) < 0.12] - l) / EPS) ** 2), ECHO, a * g, fill=0.3)
        lab(ax, float(T.X(l)), 1.17, str(p), a * g, WHITE, 25)
    if at(t, zi - 0.3) > 0:
        glowdot(ax, float(T.X(math.log(zz if on3 else z))), T.y0, WHITE, a * at(t, zi - 0.3), ms=8, r=2, zorder=8)


# --------------------------------------------------------------------------------------------------- beats 2 and 3: the running track

OCX, OCY, OK, OS = 9.6, 6.15, 1.78, 0.42


def oval(p, q=None, k=1.0):
    q = np.linspace(0, 2 * math.pi, 240) if q is None else q
    r = OK * math.log(p) * k
    return OCX + r * np.cos(q), OCY + OS * r * np.sin(q)


def scene_loops(ax, t, B):
    s2, s3, s4 = B.s(2), B.s(3), B.s(4)
    t0 = cue(B, 2, 'In the space') - 0.1
    a = at(t, t0, 0.5) * (1 - at(t, s4 - 0.15, 0.7))
    if a <= 0:
        return
    T = Track(1.55, 0.135)
    long_ = cue(B, 2, 'a closed loop') + 0.05
    u = min(2.72, max(0.0, 0.351 * (t - (cue(B, 3, 'Two.') - 1.97))))                # every runner at the same speed throughout
    rn = at(t, s3 - 0.1, 0.5)
    for i, p in enumerate(PRIMES):
        l = math.log(p)
        on = 1.0 if p == 3 else at(t, t0 + 0.35 + 0.62 * (i if p == 2 else i - 1), 0.7)
        if p == 3:                                                          # the loop that is already there lies down
            m = at(t, t0, 1.0)
            q = np.linspace(0, 2 * math.pi, 240)
            x3, y3 = oval(3, q)
            r3 = R2 * math.log(3) / math.log(2)
            x, y = lerp(DCX + r3 * np.cos(q), x3, m), lerp(DCY + r3 * np.sin(q), y3, m)
        else:
            x, y = oval(p, None, 0.6 + 0.4 * on)
        since = u - l * math.floor(u / l + 1e-9)
        fl = math.exp(-since / 0.10) if u >= l else 0.0
        glow(ax, x, y, mix(ECHO, GOLD, fl), a * on, lw=2.6 + 1.6 * fl, r=2, zorder=4)
        # laid out straight: as long as its logarithm
        f = at(t, long_ + 0.11 * i, 0.9)
        b = f * (1 - at(t, s3 - 0.1, 0.6))
        if b > 0:
            yb = T.y0 + 0.24 + 0.34 * i
            px, py = morph((x[:-1], y[:-1]), (np.linspace(4.7, float(T.X(l)), 60), np.full(60, yb)), min(1.0, (t - long_ - 0.11 * i) / 1.0), 200)
            glow(ax, px, py, ECHO, a * b, lw=3.0, r=2, zorder=5)
            lab(ax, float(T.X(l)) + 0.3, yb, str(p), a * b * ease(f * 3 - 2), WHITE, 23)
        lx = OCX + OK * l
        lab(ax, lx + (0.21 if p != 11 else -0.29), OCY + (-0.30 if p != 11 else 0.32), str(p), a * on, WHITE, 23)
        rn = at(t, s3 + 0.45 + 0.42 * i, 0.35)                              # they take their places one by one
        if rn > 0:
            q = 2 * math.pi * u / l
            tr = np.linspace(max(0.0, q - 0.9), q, 30)
            X, Y = oval(p, tr)
            grad_line(ax, X, Y, [(*rgb(WHITE), 0.75 * a * rn * (j / 29) ** 1.5) for j in range(29)], lw=4.5, zorder=5)
            X, Y = oval(p, np.array([q]))
            glowdot(ax, X[0], Y[0], WHITE, a * rn, ms=9, r=2, zorder=7)
    rn = at(t, s3 - 0.1, 0.5)
    ax.plot([OCX, OCX + OK * math.log(13) + 0.35], [OCY, OCY], color=GREY, lw=2.0, alpha=a * rn, zorder=3)
    lab(ax, OCX - 0.12, OCY, 'home', a * rn, GREY, 23, ha='right')
    # each time one comes home, an echo
    T.floor(ax, a if t < s4 - 0.1 else 0)
    ge = a if t < s4 - 0.15 else 0
    if u > 0 and ge > 0:
        uu = T.grid(0, u)
        T.curve(ax, uu, echoes(uu, soft=1e-6), ECHO, ge, fill=0.3)
        glowdot(ax, float(T.X(u)), T.y0, WHITE, ge * (1 - at(t, B.e(3) - 0.6, 0.4)), ms=8, r=2)
        ticks(ax, T, ge, upto=u)
        for n, p, k, l, w in powers(13):
            d = u - l
            if 0 <= d < 0.16:
                x0, y0 = OCX + OK * math.log(p), OCY
                ax.plot([x0, float(T.X(l))], [y0, T.y0 + T.sy * w * float(bell(0.0))], color=GOLD, lw=2.4, alpha=ge * (1 - d / 0.16), zorder=6)
    # every lap of the same loop counts for less: one over the square root of the stretch
    f = at(t, cue(B, 3, 'Every extra') - 0.1, 0.9)
    if f > 0 and ge > 0:
        v = np.linspace(LAP, LAP + (3 * LAP - LAP) * f, 80)
        ax.plot(T.X(v), T.y0 + T.sy * LAP * np.exp(-v / 2) * float(bell(0.0)), color=GOLD, lw=2.6, ls=(0, (4, 3)), alpha=ge, zorder=7)
        for k in (1, 2, 3):
            glowdot(ax, float(T.X(k * LAP)), T.y0 + T.sy * LAP * 2 ** (-k / 2) * float(bell(0.0)), GOLD, ge * ease(f * 3 - k + 1), ms=9, r=2, zorder=8)


# --------------------------------------------------------------------------------------------------- beats 4 and 5: the two lists

# the staircase of part one (sec/p1_riemann.py, beat 2), and how it turns into the echoes

SMID, SK = 6.95, 0.55


@lru_cache(maxsize=1)
def staircase():
    """Part one's staircase over 1 .. 48, less its ramp, in part one's own code: the curve, its steps (n, log p, foot), and the sum of n waves on a grid."""
    from sec.p1_riemann import stairs, wave
    X, Y, S = stairs(48)
    px, py = [], []
    for i in range(len(X) - 1):
        q = np.linspace(X[i], X[i + 1], 14 if X[i + 1] > X[i] else 2)
        px.append(q), py.append(np.linspace(Y[i], Y[i + 1], len(q)) - q)
    px, py = np.concatenate(px), np.concatenate(py)
    m = px >= 1
    xs = np.linspace(1.15, 48, 1500)
    lx = np.log(xs)
    W = np.stack([wave(lx, 0.5, g) for g in D()['zeros']]) * np.sqrt(xs)
    rest = -(math.log(2 * math.pi) + 0.5 * np.log1p(-xs ** -2.0))
    return px[m], py[m], [(n, w, h - w - n) for n, w, h in S], xs, rest, W


def waves_in(t, B):
    """How many of the zeros' waves lie on the staircase."""
    a = cue(B, 4, 'the waves of')
    return float(np.interp(t, [a, a + 0.5, cue(B, 4, 'added up') + 0.7], [0, 1, 100])) if t < cue(B, 4, 'Take a') else 0.0


def landing(t, B, n):
    """When the step at n lets go: one after another, on "Here it is again, as sound"."""
    return cue(B, 4, 'Here it is') + 0.42 + 0.085 * [q[0] for q in powers(13)].index(n)


def scene_steps(ax, t, B):
    """Part one's picture, and the same thing as sound. On a logarithmic ruler the step at n = p^k stands where the echo stands; its height is log p, and over sqrt(n) it is the
    echo's loudness. The ramp, treated the same way, is the hum (but for a small tail), and each zero's wave is one pure note."""
    s4 = B.s(4)
    here, take = cue(B, 4, 'Here it is'), cue(B, 4, 'Take a')
    a = at(t, s4 + 0.65, 0.6)
    if a <= 0 or t > take + 1.05:
        return
    px, py, S, xs, rest, W = staircase()
    T = track_at(t, B)
    m = at(t, here - 1.15, 1.25)                                             # the ruler is stretched
    P = lambda x: (1 - m) * (4.7 + 10.65 * (np.asarray(x, float) - 1) / 47) + m * T.X(np.log(x))
    # the ramp of part one, laid flat; it comes down as the hum
    f = at(t, take - 0.1, 0.9)
    u = np.linspace(0.3, 2.72, 200)
    x0, x1 = lerp(np.linspace(4.7, 15.35, 200), T.X(u), m), T.X(u)
    y = lerp(np.full(200, SMID), T.y0 + T.sy * hum(u), f)
    ax.plot(lerp(x0, x1, f), y, color=mix(YELLOW, GREY, f), lw=2.2, alpha=a * (1 - at(t, take + 0.8, 0.25)), zorder=3)
    lab(ax, 4.75, T.y0 + 1.08, 'the hum', a * at(t, take + 0.5, 0.4) * (1 - at(t, take + 0.8, 0.25)), GREY, 25, ha='left')
    # the staircase, blue; the waves of the zeros, gold
    st = a * (1 - at(t, here + 0.35, 0.8))
    if st > 0:
        X = P(px)
        q = X <= 15.36
        glow(ax, X[q], SMID + SK * py[q], ECHO, st, lw=2.6, r=2, zorder=4)
        n = waves_in(t, B)
        g = a * (1 - at(t, here - 0.35, 0.6))
        tx = a * (1 - at(t, here - 0.85, 0.35))
        if n > 0 and g > 0:
            y = SMID + SK * (rest + np.clip(n - np.arange(100), 0, 1) @ W)
            X = P(xs)
            q = X <= 15.36
            glow(ax, X[q], np.where(np.abs(y[q] - SMID) < 3.4, y[q], np.nan), NOTE, g * ease(n), lw=2.0, r=2, zorder=6)
            lab(ax, 15.3, 8.35, ('%d wave' if round(n) < 2 else '%d waves') % max(1, round(n)), tx * ease(n), NOTE, 28, ha='right')
        lab(ax, 4.75, 8.35, 'part one', tx, GREY, 24, ha='left')
        lab(ax, 15.3, 4.0, 'the primes', at(t, cue(B, 4, 'the steps of') - 0.1, 0.4) * (1 - at(t, here - 0.9, 0.4)), ECHO, 26, ha='right')
    lab(ax, 10.0, 8.35, 'a ruler of logarithms; each step divided by the root of its number', a * at(t, here - 0.5, 0.4) * (1 - at(t, take - 0.2, 0.4)), GREY, 23)
    # the steps: named, then dropped on their echoes
    hot = at(t, cue(B, 4, 'the steps of') - 0.1, 0.35)
    for n, w, foot in S:
        x = float(P(n))
        if x > 15.36 or hot <= 0:
            continue
        l = math.log(n)
        if l > 2.72:
            ax.plot([x, x], [SMID + SK * foot, SMID + SK * (foot + w)], color=WHITE, lw=3.2, alpha=hot * st, zorder=7)
            continue
        f = at(t, landing(t, B, n), 0.62)
        gone = 1 - at(t, landing(t, B, n) + 0.62, 0.35)
        if gone <= 0:
            continue
        wid, base = lerp(0.0016, EPS, f), lerp(SMID + SK * foot, T.y0, f)
        h = lerp(SK * w, T.sy * w / math.sqrt(n) * float(bell(0.0)), f)
        v = np.linspace(-0.09, 0.09, 61) if f > 0 else np.zeros(2)
        yy = base + h * np.exp(-0.5 * (v / wid) ** 2) if f > 0 else np.array([base, base + h])
        X = x + (float(T.X(1.0)) - 4.7) * v
        c = mix(WHITE, ECHO, at(t, landing(t, B, n) + 0.45, 0.4))
        if f > 0:
            k = np.abs(v) < 4 * wid
            ax.fill_between(X, base, yy, color=c, alpha=0.35 * hot * gone, lw=0, zorder=7)
            glow(ax, X[k], yy[k], c, hot * gone, lw=3.0, r=2, zorder=8)
        else:
            ax.plot(X, yy, color=c, lw=3.2, alpha=hot * a, zorder=7)


def scene_lists(ax, t, B):
    s4, s5, s6 = B.s(4), B.s(5), B.s(6)
    a = at(t, s4 - 0.15, 0.15) * (1 - at(t, B.e(8) - 0.3, 0.5))
    if a <= 0:
        return
    T = track_at(t, B)
    zs = D()['zeros']
    d = D()
    # the loops' curve, and how many of its loops are let in
    LL = d['LL']
    three = cue(B, 7, 'With three more')
    blur, addu, op = cue(B, 5, 'A few'), cue(B, 5, 'Add up'), cue(B, 8, 'Whether the match')
    U = keyed(t, [(addu, 1.05), (cue(B, 5, 'swells') + 0.5, 4.1), (blur, 4.1), (blur + 1.2, LL[0]), (three, LL[0]), (op, LL[-1]), (B.e(8), 4.4)])
    if three < t < op:
        U = window(t, B)
    T.floor(ax, a)
    uu = T.grid()
    cutting = at(t, addu - 0.5, 0.5)
    allin = echoes(uu)
    back = at(t, s4 + 0.5, 0.6)
    if back > 0 and t < landing(t, B, 13) + 0.9:
        T.curve(ax, uu, allin, ECHO, a * (1 - 0.86 * back), fill=0.30)
        lit = sum(at(t, landing(t, B, n) + 0.55, 0.12) * w * bell(uu - l) for n, p, k, l, w in powers(13))
        if np.max(lit) > 0:
            T.curve(ax, uu, lit, ECHO, a, fill=0.30)
    elif cutting < 1:
        T.curve(ax, uu, allin, ECHO, a * (1 - cutting), fill=0.30)
    if cutting > 0:
        T.curve(ax, uu, allin, ECHO, a * cutting * 0.16, fill=0.3, lw=1.6)
        T.curve(ax, uu, echoes(uu, upto=U), ECHO, a * cutting, fill=0.35)
    kh = cue(B, 6, 'Keep the hum')
    ha = a * at(t, kh - 0.1, 0.4) * (1 - at(t, B.s(8) - 0.2, 0.6))
    if ha > 0:
        ug = T.grid(0.3, U)
        new = 1 - at(t, kh + 1.2, 0.8)
        T.curve(ax, ug, hum(ug), mix(GREY, WHITE, new), ha * (0.7 + 0.3 * new), lw=2.0 + 1.6 * new, z=6)
        lab(ax, 4.75, T.y0 + 0.62, 'the hum', ha * new, WHITE, 25, ha='left')
    dimt = 1 - 0.7 * at(t, B.s(8), 0.6)
    ticks(ax, T, a * (1 if t < B.s(8) else dimt), hot=None if cutting < 0.5 else (lambda n: math.log(n) < U))
    # the zeros on their mirror
    if t < cue(B, 6, 'any sound'):
        n1, n10, n100 = cue(B, 4, 'take out') + 0.9, cue(B, 4, 'Ten.'), cue(B, 4, 'A hundred')
        n = float(np.interp(t, [cue(B, 4, 'take out') + 0.2, n1 + 0.3, n10 - 0.4, n10 + 0.5, n100 - 0.05, n100 + 1.4], [0, 1, 1, 10, 10, 100]))
        lift = 0.62 * at(t, cue(B, 4, 'the hum, less') - 0.1, 1.0) * (1 - at(t, cue(B, 4, 'is the sum over the loops') - 0.1, 0.9))
        land = math.exp(-((t - cue(B, 4, 'the sum over the loops') - 0.25) / 0.5) ** 2)
        zin = at(t, cue(B, 4, 'the notes') - 0.2, 0.7) * float(t < cue(B, 6, 'any sound') - 0.2)
        for k in range(TEN):
            on = ease(n - k)
            on *= 1 - at(t, s6, 0.8)
            on = max(on, ease(waves_in(t, B) - k) * (1 - at(t, cue(B, 4, 'Here it is') - 0.2, 0.6)))
            ru = math.exp(-((t - cue(B, 4, 'the sum over the zeros') - 0.1 * k) / 0.25) ** 2)
            glowdot(ax, XM, float(GY(zs[k])), mix(WHITE, NOTE, on), zin, ms=9 + 3 * on + 8 * ru, r=2, zorder=8)
        lab(ax, XM, 8.48, "Riemann's zeros", zin, WHITE, 25)
        ga = a * (1 - at(t, s5 - 0.1, 0.7))
        hs = at(t, cue(B, 4, 'Take a') + 0.75, 0.25) * ga                       # until then it is still part one's ramp, on its way down
        ug = T.grid(0.3)
        base = hum(ug)
        if hs > 0:
            T.curve(ax, ug, base, GREY, hs * (0.9 - 0.5 * ease(n / 3)), lw=2.2, z=3)
            hot = at(t, cue(B, 4, 'the hum') - 0.1, 0.3) * (1 - at(t, cue(B, 4, 'the hum') + 0.9, 0.5))
            if hot > 0:
                T.curve(ax, ug, base, WHITE, hs * hot, lw=3.0, z=8)
            lab(ax, 4.75, T.y0 + 1.08, 'the hum', hs * max(1 - ease(n * 1.5), hot), GREY, 25, ha='left')
        if n > 0 and ga > 0:
            k = np.arange(100)
            w = np.clip(n - k, 0, 1) * np.exp(-0.5 * (EPS * zs) ** 2)
            y = base - 2 * np.cos(np.outer(ug, zs)) @ w
            Track(T.y0 + lift, T.sy, T.umax).curve(ax, ug, y, NOTE, ga, lw=2.4 + 2.2 * land, z=6)
            if land > 0.02:
                T.curve(ax, uu, allin, ECHO, ga * land, fill=0.55, lw=3.4, z=7)
            top = min(n, 10.0)
            j = int(math.ceil(top)) - 1
            if n < 10.2:
                f = 1 - abs(2 * ((top - 1e-9) % 1.0) - 1) if n > 1 else 1.0
                ax.plot([XM, 5.87], [float(GY(zs[j])), T.y0 + T.sy * y[0]], color=NOTE, lw=2.0, alpha=0.55 * ga * f * (1 - at(t, n1 + 0.8, 0.4) * float(n <= 1)), zorder=3)
            lab(ax, 15.3, 8.05, ('%d note' if round(n) == 1 else '%d notes') % max(1, round(n)), ga * at(t, n1 - 0.2, 0.3) * (1 - at(t, cue(B, 4, "That's Vay") - 0.3)), NOTE, 32, ha='right')
        wf = at(t, cue(B, 4, 'the hum, less') - 0.2, 0.5) * ga
        if wf > 0:
            f1, f2 = at(t, cue(B, 4, 'the sum over the zeros') - 0.1, 0.4), at(t, cue(B, 4, 'the sum over the loops') - 0.1, 0.4)
            formula(ax, 10.0, 8.0, [('hum', GREY), ('   less   ', WHITE), ('all the zeros', mix(DIM, NOTE, f1)), ('   =   ', WHITE), ('all the loops', mix(DIM, ECHO, f2))], wf, size=32)
    # back again: the loops heard as pitches, along the mirror
    sw = at(t, addu - 0.2, 0.7) * (1 - at(t, s6 + 0.1, 0.8))
    if sw > 0:
        y = np.array([np.interp(U, d['UU'], d['swell'][:, j]) for j in range(0, len(GT))])
        m = (GT < 51.5) & (GT > 1.0)
        y = y / max(1e-9, y[m].max()) * keyed(t, [(addu, 1.2), (cue(B, 5, 'swells'), 1.95)])
        ax.fill_betweenx(GY(GT[m]), XM, XM + y[m], color=NOTE, alpha=0.28 * sw, lw=0, zorder=4)
        glow(ax, XM + y[m], GY(GT[m]), NOTE, sw, lw=2.4, r=2, zorder=5)
        x = float(T.X(U))
        if x < 15.4:
            glow(ax, [x, x], [T.y0 - 0.1, T.y0 + 4.6 * T.sy / 0.32], TEAL, sw * at(t, addu, 0.4), lw=2.4, r=2, zorder=5)


# ------------------------------------------------------------------------------------------- beats 6 to 8: the table and its quietest sound

TBX, TBY, TBS = 12.5, 5.15, 2.75


def picture(ax, Q, a):
    if a <= 0:
        return
    s = np.sign(Q) * np.abs(Q / np.abs(Q).max()) ** 0.45
    lo, mid, hi = rgb('#2f6fb0'), rgb('#10141f'), rgb('#ffd166')
    c = np.where(s[..., None] < 0, mid + (lo - mid) * (-s[..., None]), mid + (hi - mid) * s[..., None])
    im = np.concatenate([np.clip(c, 0, 1), np.full(s.shape + (1,), a)], axis=2)
    xl, yl = ax.get_xlim(), ax.get_ylim()
    ax.imshow(im, extent=(TBX, TBX + TBS, TBY, TBY + TBS), origin='upper', interpolation='nearest', zorder=4, aspect='auto')
    ax.set_xlim(xl), ax.set_ylim(yl)
    ax.add_patch(mp.Rectangle((TBX, TBY), TBS, TBS, fill=False, ec=GREY, lw=1.6, alpha=a, zorder=5))


def sound(v, L, n=400):
    """The sound itself on its window [0, L]."""
    u = np.linspace(0, L, n)
    y = v[0] + math.sqrt(2) * np.cos(2 * math.pi * np.outer(u, np.arange(1, len(v))) / L) @ v[1:]
    return u, y / np.abs(y).max()


def blend(A, x):
    i = int(min(len(A) - 2, max(0, math.floor(x))))
    f = min(1.0, max(0.0, x - i))
    return A[i] * (1 - f) + A[i + 1] * f


VARY = ((0.5, 0.2, -0.5, 0.1, 0.45, 0, -0.1) + (0,) * 10, (0.15, -0.3, 0.1, 0.7, -0.5, 0.25, 0.1, -0.15, 0.1) + (0,) * 8, (0.75, -0.3, -0.3, 0.15) + (0,) * 13,
        (0.1, 0.2, 0.6, -0.1, 0.2, -0.45, 0.3, 0.1, -0.25, 0.1, 0.1) + (0,) * 6)


def scene_table(ax, t, B):
    s6, s7, s8, s9 = B.s(6), B.s(7), B.s(8), B.s(9)
    a = at(t, s6, 0.6) * (1 - at(t, s9 - 0.45, 0.5))
    if a <= 0:
        return
    d = D()
    T = track_at(t, B)
    LL = d['LL']
    three, one, any_ = cue(B, 7, 'With three more'), cue(B, 7, 'With one echo'), cue(B, 6, 'any sound') - 0.2
    stray, op, no = cue(B, 8, 'A pair'), cue(B, 8, 'Whether the match'), cue(B, 8, "that can't be")
    gone = cue(B, 8, 'leaving') - 0.35
    L = window(t, B)
    j = (L - LL[0]) / (LL[-1] - LL[0]) * (len(LL) - 1)
    # the window: only echoes shorter than the sound
    wa = a * at(t, cue(B, 6, 'only the echoes') - 0.2, 0.6) * (1 - at(t, op - 0.1, 0.5)) * (1 - 0.6 * at(t, gone, 0.6))
    x1 = float(T.X(L))
    ax.fill_between([4.7, x1], T.y0, 4.0, color=TEAL, alpha=0.10 * wa, lw=0, zorder=1)
    glow(ax, [x1, x1], [T.y0 - 0.1, 4.0], TEAL, wa, lw=2.4, r=2, zorder=5)
    # how it settles: from any sound to the quietest one
    g0, g1 = cue(B, 7, 'so the quietest') - 0.2, cue(B, 7, 'at each') + 0.7
    v = min(1.0, max(0.0, (t - g0) / (g1 - g0)))
    loud = d['settle_loud']
    want = loud[0] + (loud[-1] - loud[0]) * ease(v)
    k = float(np.interp(-want, -loud, np.arange(len(loud))))
    done = t >= g1
    st = blend(d['state'], j) if done else blend(d['settle_state'], k)
    an = blend(d['answer'], j) if done else blend(d['settle_answer'], k)
    lv = float(np.interp(j, [0, len(LL) - 1], [d['even0'][0], d['even1'][0]])) if done else want
    if t < g0:
        w0 = np.array(VARY + (tuple(d['settle_state'][0]),))
        p = float(np.interp(t, [s6 + 0.6, cue(B, 6, 'Keep the hum') + 0.6, cue(B, 6, 'One table'), any_ + 0.2, cue(B, 6, 'will be') - 0.2, cue(B, 6, 'Ask for') + 0.5],
                            [0, 1, 1.0, 2, 3, 4]))
        i = min(3, int(p))
        f = ease(p - i)
        st = w0[i] / np.linalg.norm(w0[i]) * (1 - f) + w0[i + 1] / np.linalg.norm(w0[i + 1]) * f
        st = st / np.linalg.norm(st)
        an, lv = answer_loud(st, LL[0]), math.log10(loudness(st, d['table'][0]))
    # what if two of its silences moved together, and off the line: the sound, its answers and its loudness, from the same table
    pi_ = keyed(t, [(stray - 0.75, 0.0), (stray + 0.35, 12.0), (stray + 1.35, 24.0), (no, 24.0), (no + 0.6, 0.0)])
    if pi_ > 0:
        st, an, lv = blend(d['stray_state'], pi_), blend(d['stray_answer'], pi_), float(np.interp(pi_, np.arange(25), d['stray_loud']))
    # the table
    ta = a * at(t, cue(B, 6, 'One table') - 0.2, 0.7) * (1 - at(t, gone, 0.5))
    Q = blend(d['table'], j)
    if ta > 0:
        grow = at(t, cue(B, 6, 'One table') - 0.2, 1.1)
        r = np.abs(np.add.outer(np.arange(33), np.arange(33))) / 64
        Q = np.where(r <= grow * 1.02, Q, 0)
        picture(ax, Q, ta)
    # the sound, over its window
    sa = a * at(t, s6 + 0.5, 0.7) * (1 - at(t, gone, 0.5))
    if sa > 0:
        u, y = sound(st, L)
        yy = 6.55 + 1.15 * y * (0.93 + 0.07 * math.cos(9 * t))
        ax.plot([4.7, x1], [6.55, 6.55], color=DIM, lw=1.4, alpha=sa, zorder=2)
        ax.fill_between(T.X(u), 6.55, yy, color=PURPLE, alpha=0.22 * sa, lw=0, zorder=3)
        glow(ax, T.X(u), yy, PURPLE, sa, lw=2.8, r=2, zorder=5)
        for x in (4.7, x1):
            ax.plot([x, x], [4.0 if t < one else 5.2, 7.7], color=TEAL, lw=1.4, ls=(0, (4, 4)), alpha=0.5 * sa, zorder=2)
        # loudness
        sa = min(sa, at(t, any_, 0.5) * sa)
        lab(ax, TBX, 4.72, 'loudness', sa, WHITE, 23, ha='left')
        w = TBS * (lv + 26) / 27
        tone = mix(TEAL, RED, max(ease((lv + 7) / 7), ease(pi_ / 8)))
        ax.add_patch(mp.Rectangle((TBX, 4.28), TBS, 0.16, color=DIM, alpha=0.35 * sa, lw=0, zorder=3))
        ax.add_patch(mp.Rectangle((TBX, 4.28), w, 0.16, color=tone, alpha=sa, lw=0, zorder=4))
        lab(ax, TBX + TBS, 4.72, '%.2f' % 10 ** lv if lv > -1.5 else r'$10^{%d}$' % round(lv), sa, tone, 24, ha='right')
    # what it answers at every pitch, along the mirror
    zs = d['zeros']
    am = a * at(t, any_, 0.8)
    m = (GT > 1.2) & (GT < 51.0)
    if t >= any_:
        x = XM + 0.95 * an
        ff = am * (1 - 0.55 * at(t, gone, 0.5))
        ax.fill_betweenx(GY(GT[m]), XM, x[m], color=PURPLE, alpha=0.20 * ff, lw=0, zorder=4)
        glow(ax, x[m], GY(GT[m]), PURPLE, ff, lw=2.4, r=2, zorder=5)
        hit = np.clip(np.abs(np.interp(zs[:TEN], GT, an)) * 1.3, 0, 1) ** 0.8
        ri = a * at(t, s8 - 0.1, 0.5) * (1 - at(t, op, 0.5))
        for i in range(TEN):
            h = float(hit[i]) * at(t, any_, 0.8)
            glowdot(ax, XM, float(GY(zs[i])), mix(WHITE, RED, h), a, ms=9 + 4 * h, r=2, zorder=8)
            if ri > 0:                                                      # a ring round each silence; two of them stray
                g, off = float(zs[i]), 0.0
                if i in (1, 2):
                    g += (0.5 * (zs[1] + zs[2]) - g) * min(1.0, pi_ / 12)
                    off = 0.138 * max(0.0, pi_ - 12) / 4 * (1 if i == 1 else -1)
                c = RED if i in (1, 2) and pi_ > 0.5 else PURPLE
                ax.plot([XM + off], [float(GY(g))], 'o', ms=19, mfc='none', mec=c, mew=3.0, alpha=ri, zorder=9)
    w = (t - cue(B, 8, 'all sit') + 0.2) / 1.5
    if 0 < w < 1:
        glowdot(ax, XM, lerp(0.9, 8.1, w), YELLOW, a * math.sin(math.pi * w), ms=17, r=4, zorder=9)
    if t >= any_:
        lab(ax, XM, 8.48, "Riemann's zeros", a, WHITE, 25)
    lab(ax, 15.3, 8.36, 'Connes, Consani, Moscovici 2025; recomputed here', a * at(t, s7 + 0.2) * (1 - at(t, s8 - 0.1, 0.5)), GREY, 22, ha='right')
    # its first silence, digit by digit
    fs = a * at(t, cue(B, 7, 'its first silence') - 0.2, 0.4) * (1 - at(t, three - 0.1, 0.5))
    if fs > 0:
        y1 = float(GY(zs[0]))
        ax.plot([XM], [y1], 'o', ms=26 + 5 * math.sin(5 * t), mfc='none', mec=GOLD, mew=2.6, alpha=fs, zorder=10)
        f = at(t, cue(B, 7, 'its first silence') - 0.1, 0.7)
        ax.plot([XM + 0.35, lerp(XM + 0.35, 4.6, f)], [y1, lerp(y1, 4.42, f)], color=GOLD, lw=2.0, alpha=0.8 * fs, zorder=6)
    ec = math.exp(-((t - one - 0.55) / 0.4) ** 2) * a
    if ec > 0.02:
        glowdot(ax, float(T.X(LAP)), T.y0 + T.sy * LAP / math.sqrt(2) * float(bell(0.0)), WHITE, ec, ms=16, r=3, zorder=9)
    da = a * at(t, one - 0.1, 0.5) * (1 - at(t, s8 - 0.2, 0.5))
    if da > 0:
        true, got = str(d['true1']), str(d['digits'][int(round(j))])
        n = 0
        while n < 24 and true[n] == got[n]:
            n += 1
        y = 4.42
        sz = 31
        lab(ax, 4.75, 5.0, 'the first zero', da, GREY, 23, ha='left')
        for q, c in enumerate(true[:24]):
            on = q < n
            lab(ax, 4.85 + 0.235 * q, y, c, da * at(t, one + 0.5 + 0.07 * q, 0.2), GOLD if on else DIM, sz if on else sz - 3)
    if t > op - 0.2:
        f = at(t, op + 0.6, 0.5) * a
        lab(ax, 10.0, 7.2, 'does the match go on forever?', f, WHITE, 29)
        lab(ax, 10.0, 6.45, 'open', a * at(t, cue(B, 8, 'open.') - 0.1, 0.4), RED, 34)
        lab(ax, 10.0, 5.6, "Riemann's own zeros: on the line, proved by another road", f, GREY, 24)


FL = 5.3                                            # the height at which the lowest level is drawn


def scene_proof(ax, t, B):
    """Beat 8, the step of the proof: divide a stray silence out, and the loudness of the two sounds left, above the lowest level, adds up to nothing. Nothing is
    below that level, so both lie on it; and only one sound does."""
    s8, s9 = B.s(8), B.s(9)
    lv, ad, nt, both, alone, no, op = (cue(B, 8, f) for f in ('leaving', 'above the quietest', 'Neither can', 'so both', 'stands alone', "that can't be", 'Whether the match'))
    a = at(t, lv - 0.1, 0.5) * (1 - at(t, op - 0.1, 0.5))
    if a <= 0:
        return
    d = D()
    low, nxt = float(d['even1'][0]), float(d['odd1'][0])
    # the lowest level: nothing is under it
    x0, x1, px, hw = 5.0, 10.6, 7.9, 1.7
    push = at(t, nt, 0.4) * (1 - at(t, both + 0.6, 0.8))
    ax.fill_between([x0, x1], FL - 0.95, FL, color=GOLD, alpha=(0.05 + 0.16 * push) * a, lw=0, zorder=1)
    glow(ax, [x0, x1], [FL, FL], GOLD, a, lw=4.0 + 2.5 * push, r=3, zorder=4)
    e = math.floor(low)
    lab(ax, x1 + 0.2, FL - 0.02, r'the quietest,  $%.1f\times10^{%d}$' % (10 ** (low - e), e), a, GOLD, 24, ha='left')
    al = at(t, alone - 0.4, 0.7) * a
    Y = lambda q: FL + (q - low) / 25.0 * 2.75
    for q in list(d['even1'][1:]) + list(d['odd1']):
        if q < 0.05:
            ax.plot([x0, x1], [Y(q)] * 2, color=GREY, lw=2.4, alpha=al, zorder=3, solid_capstyle='round')
    lab(ax, x1 + 0.2, Y(nxt) + 0.12, 'a thousand times louder', al, GREY, 23, ha='left')
    lab(ax, x1 + 0.2, Y(0.0) - 0.05, 'louder', al * (1 - at(t, cue(B, 8, 'a theorem') - 0.4, 0.3)), GREY, 23, ha='left')
    glowdot(ax, 5.55, FL, GOLD, a, ms=15 + 4 * at(t, alone - 0.2) * (1 + math.sin(4 * t)) / 2, r=3, zorder=8)
    # the two sounds: as much above it as below, together nothing
    come = at(t, lv, 1.1)
    h = 0.72 * at(t, ad - 0.5, 0.8) * math.cos(1.45 * (t - ad)) if t < nt else 0.72 * math.cos(1.45 * (nt - ad)) * (1 - at(t, nt + 0.1, 0.9))
    beam = a * at(t, lv + 0.5, 0.6) * (1 - at(t, both, 0.6))
    if beam > 0:
        ax.add_patch(mp.Polygon([(px - 0.28, FL - 0.55), (px + 0.28, FL - 0.55), (px, FL)], closed=True, color=GREY, alpha=beam, zorder=5))
        ax.plot([px - hw, px + hw], [FL + h, FL - h], color=WHITE, lw=3.4, alpha=beam, zorder=6, solid_capstyle='round')
    y23 = float(GY(0.5 * (d['zeros'][1] + d['zeros'][2])))
    out = 1 - at(t, no + 0.35, 0.4)
    for sg in (-1, 1):
        xx, yy = lerp(XM + 0.41 * sg, px + sg * hw, come), lerp(y23, FL - sg * h, come) + 0.7 * math.sin(math.pi * come)
        if abs(h) > 0.06 and come > 0.95:
            arrow(ax, xx, FL, xx, yy, beam, TEAL if yy > FL else RED, lw=3.0, head=18, zorder=6)
            lab(ax, xx + 0.42 * sg, yy, '+' if yy > FL else '−', beam * min(1.0, abs(h) / 0.3), TEAL if yy > FL else RED, 34)
        ax.plot([xx], [yy], 'o', ms=17, mfc=BG, mec=RED, mew=3.4, alpha=a * out, zorder=9)
        c = at(t, no + 0.05, 0.2) * out
        for k in (1, -1):
            ax.plot([xx - 0.3, xx + 0.3], [yy - 0.3 * k, yy + 0.3 * k], color=RED, lw=4, alpha=a * c, zorder=10)
    # the same backwards: the sound turned over lands on itself
    sh = al * at(t, alone + 0.2, 0.5)
    if sh > 0:
        u, y = sound(d['state'][-1], d['LL'][-1])
        X = 13.87 + 1.35 * math.cos(math.pi * at(t, cue(B, 8, 'sounds the same') + 0.1, 1.1)) * (2 * u / d['LL'][-1] - 1)
        ax.fill_between(X, 6.15, 6.15 + y, color=PURPLE, alpha=0.2 * sh, lw=0, zorder=5)
        glow(ax, X, 6.15 + y, PURPLE, sh, lw=2.6, r=2, zorder=6)
    th = at(t, cue(B, 8, 'a theorem') - 0.1, 0.4) * a
    lab(ax, 13.87, 8.1, 'proved', th, GREEN, 32)
    lab(ax, 15.4, 7.6, 'Connes, van Suijlekom 2025', th, GREY, 22, ha='right')


# ------------------------------------------------------------------------------------------------------- beat 9: an equation tuned to a zero

def beam(ax, cx, cy, w, tilt, a, ls='-', color=WHITE, balls=(GOLD, BLUE)):
    """A seesaw with two equal weights."""
    if a <= 0:
        return
    c, q = math.cos(tilt), math.sin(tilt)
    k = w / 7
    ax.add_patch(mp.Polygon([(cx - 0.6 * k, cy - 1.2 * k), (cx + 0.6 * k, cy - 1.2 * k), (cx, cy)], closed=True, fc=GREY if ls == '-' else 'none', ec=GREY if ls == '-' else color,
                            ls=ls, lw=2.0, alpha=a, zorder=4))
    ax.plot([cx - w / 2 * c, cx + w / 2 * c], [cy - w / 2 * q, cy + w / 2 * q], color=color, lw=4.0 if ls == '-' else 2.6, ls=ls, alpha=a, zorder=5)
    for sg, b in zip((-1, 1), balls):
        x, y = cx + sg * w / 2 * c - q * 0.42 * k, cy + sg * w / 2 * q + c * 0.42 * k
        if ls == '-':
            glowdot(ax, x, y, b, a, ms=30 * k, r=3, zorder=6)
        else:
            ax.plot([x], [y], 'o', ms=30 * k, mfc='none', mec=color, mew=2.4, alpha=a, zorder=6)


def scene_tune(ax, t, B):
    s9, s10 = B.s(9), B.s(10)
    a = at(t, s9 - 0.1, 0.6) * (1 - at(t, s10 - 0.3, 0.5))
    if a <= 0:
        return
    d = D()
    zs = d['zeros']
    even, lie, eq, miss = cue(B, 9, 'evenly'), cue(B, 9, "they'd have"), cue(B, 9, 'Richard'), cue(B, 9, 'The balance')
    for k in range(TEN):
        f = math.exp(-max(0.0, t - cue(B, 9, 'the zeros') - 0.13 * k) / 0.6) * at(t, cue(B, 9, 'the zeros') + 0.13 * k - 0.05, 0.1)
        g = math.exp(-((t - lie - 0.1 * k) / 0.25) ** 2)
        glowdot(ax, XM, float(GY(zs[k])), mix(WHITE, NOTE if f > g else YELLOW, max(f, g)), a, ms=9 + 8 * max(f, g), r=2, zorder=8)
    lab(ax, XM, 8.48, "Riemann's zeros", a, WHITE, 25)
    # the dream: a balance so even that no tone could leave the line
    rock = 0.17 * math.cos(1.9 * (t - s9)) * (1 - ease((t - even + 1.2) / 1.7))
    beam(ax, 10.0, 4.6, 7.0, rock, a * at(t, s9 + 0.1, 0.7) * (1 - at(t, eq - 0.35, 0.5)))
    c = a * at(t, eq - 0.2, 0.6)
    if c <= 0:
        return
    beam(ax, 10.0, 7.55, 4.6, 0.10 * math.sin(2.3 * (t - miss)), c * at(t, miss - 0.1, 0.5), ls=(0, (4, 3)), color=RED)
    lab(ax, 12.9, 7.5, 'missing', c * at(t, cue(B, 9, 'missing') - 0.2, 0.3), RED, 30, ha='left')
    off, on = eq + 1.6, eq + 3.1
    l = keyed(t, [(off, zs[0]), (off + 0.7, 17.3), (on, 17.6), (on + 0.8, zs[1])])
    i = float(np.interp(l, d['lam'], np.arange(len(d['lam']))))
    lx = d['lx']
    if min(abs(l - z) for z in zs[:3]) < 1e-6:                              # exactly on a zero the right half is the left half turned over
        i0 = int(i)
        y = d['laug'][i0].copy()
        h = len(lx) // 2
        y[h:] = -y[:h + 1][::-1]
    else:
        y = blend(d['laug'], i)
    X = lambda x: 10.0 + 5.3 * x / 0.56
    m = np.abs(lx) <= 0.56
    Y = 4.75 + 30 * y
    ax.plot([4.7, 15.3], [4.75] * 2, color=DIM, lw=1.6, alpha=c, zorder=2)
    good = m & (np.abs(Y - 4.75) < 1.75)
    bad = m & (lx > 0.12) & ~good
    b0 = int(np.nonzero(bad)[0][0]) if bad.any() else None
    end = b0 if b0 is not None else int(np.nonzero(m)[0][-1]) + 1
    beg = int(np.nonzero(m)[0][0])
    p = at(t, eq - 0.15, 1.7)
    e2 = beg + int((end - beg) * p)
    glow(ax, X(lx[beg:e2]), Y[beg:e2], GREEN, c, lw=2.8, r=2, zorder=5)
    if b0 is not None:
        j = b0
        while j < len(lx) and abs(Y[j] - 4.75) < 3.6:
            j += 1
        glow(ax, X(lx[b0 - 1:j + 1]), np.clip(Y[b0 - 1:j + 1], 1.1, 8.3), RED, c, lw=3.4, r=3, zorder=6)
    ax.plot([XM - 0.55, XM + 0.55], [float(GY(l))] * 2, color=GREEN, lw=3.4, alpha=c, zorder=7, solid_capstyle='round')
    glowdot(ax, XM, float(GY(l)), GREEN, c, ms=15, r=3, zorder=9)
    out_ = on + 0.75                                         # two sparks run out along it, and nothing is left at either end
    for t1 in (out_, out_ + 1.2):
        w = (t - t1) / 1.3
        if 0 < w < 1 and b0 is None:
            for sg in (1, -1):
                q = int(np.searchsorted(lx, sg * 0.54 * w))
                glowdot(ax, float(X(lx[q])), float(Y[q]), WHITE, c * (1 - w) ** 0.6, ms=13, r=3, zorder=8)
    away = at(t, off + 0.3, 0.3) * (1 - at(t, on, 0.3))
    lab(ax, 13.5, 1.6, 'runs away', c * away, RED, 28, ha='right')
    f = at(t, on + 0.8, 0.4)
    lab(ax, 15.3, 3.95, 'fades out', c * f, GREEN, 28, ha='right')
    lab(ax, 4.7, 3.95, 'fades out', c * f, GREEN, 28, ha='left')


# ------------------------------------------------------------------------------------------------------- beat 10: two strands over a loop

def strand(half, ph0, n, R=1.62, w=0.36):
    """One strand of the double cover: `half` half-turns of the pair in one lap; ph0 = 0 or pi picks the strand."""
    q = np.asarray(n)
    s = half * q / 2 + ph0
    return np.column_stack([(R + w * np.cos(s)) * np.cos(q), w * np.sin(s), (R + w * np.cos(s)) * np.sin(q)])


def cover(ax, cx, cy, sc, a, half, core, grow, w, see, sway, bare=None):
    """One loop and its pair of strands: `core` the bare loop, `grow` how far round the strands are laid, a runner after w laps; `bare`: a runner on the bare loop."""
    if a <= 0.01:
        return
    g, b = np.array(rgb(GOLD)), np.array(rgb(BLUE))
    turn = rot3(-math.pi / 2, 0).T
    S = Scene3(rot3(sway, 0.80), cx, cy, sc)
    q = np.linspace(0, 2 * math.pi, 120)
    if core > 0:
        S.tube(np.column_stack([1.62 * np.cos(q), 0 * q, 1.62 * np.sin(q)]), 0.02 + 0.07 * core, ECHO, sides=8)
    if grow > 0:
        n = 160
        q = np.linspace(0, 2 * math.pi * grow, n)
        for st in (0, 1):
            if half == 2:
                col = np.tile(g if st == 0 else b, (n, 1))
            else:                                                           # one strand, two laps: its colour runs on from lap to lap
                f = 0.5 - 0.5 * np.cos(math.pi * (q / (2 * math.pi) + st))
                col = g[None] * (1 - f[:, None]) + b[None] * f[:, None]
            S.tube(strand(half, st * math.pi, q) @ turn, 0.085, GOLD, closed=False, colors=col, sides=8)
    if bare is not None and core > 0.02:
        q = 2 * math.pi * bare
        S.ball((np.array([[1.62 * math.cos(q), 0.0, 1.62 * math.sin(q)]]) @ turn)[0], 0.17 * core, WHITE)
    if see > 0:
        S.ball((strand(half, 0.0, np.array([2 * math.pi * w])) @ turn)[0], 0.20 * see, WHITE)
    S.draw(ax, a=a)
    if see > 0:
        H = S.project(strand(half, 0.0, np.array([0.0])) @ turn)[0]
        ax.plot([H[0]], [H[1]], 'o', ms=16.5 * sc, mfc='none', mec=WHITE, mew=2.2, alpha=0.8 * a * see, zorder=9)


def residues(ax, p, cx, y, gap, scan, a, size):
    """Counting in p: the numbers 0 .. p - 1, those whose square is themselves plus one lit."""
    if a <= 0:
        return
    for k in range(p):
        ok = (k * k - k - 1) % p == 0
        seen, fl = ease(scan - k + 0.5), math.exp(-((scan - k - 0.5) / 0.6) ** 2)
        lab(ax, cx + (k - (p - 1) / 2) * gap, y, str(k), a, mix(mix(GREY, (GOLD if k == 4 else BLUE) if ok else DIM, seen), WHITE, 0.6 * fl), size + (10 * seen if ok else 4 * fl))


def scene_cover(ax, t, B):
    s10, s11 = B.s(10), B.s(11)
    a = at(t, s10 - 0.2, 0.6) * (1 - at(t, s11 - 0.3, 0.6))
    if a <= 0:
        return
    rule, c11, two, lay, close, as2, c2, none, r2, chg, sec, home, spl = (cue(B, 10, f) for f in (
        'the golden', 'Count in elevens', 'two numbers', 'So lay', 'they close', 'as two', 'Count in twos', 'none does', "Round two's", 'change places', 'only a second', 'home', "That's how"))
    sway = 0.12 * math.sin(0.45 * (t - s10))
    lap = lambda u0, d: min(1.0, max(0.0, (t - u0) / d))
    both = at(t, spl - 0.35, 0.9)
    # the rule, first
    ru = a * at(t, rule - 0.1, 0.5) * (1 - at(t, spl - 0.8, 0.4))
    sq, it, pl = (at(t, cue(B, 10, f) - 0.1, 0.4) for f in ('square is', 'itself', 'plus one'))
    up = at(t, c11 - 0.75, 0.8)                                             # said inside the loop, then kept in the corner
    formula(ax, lerp(8.0, 2.35, up), lerp(5.95, 7.75, up), [(r'$x^2$', mix(DIM, GOLD, sq)), (r'$=$', WHITE), (r'$x$', mix(DIM, GOLD, it)), (r'$+\,1$', mix(DIM, GOLD, pl))], ru, size=lerp(56, 40, up), gap=0.12)
    # eleven: large and alone, then away, and back on the left at the end
    out = at(t, c2 - 0.45, 0.6)
    x11, a11 = (lerp(8.0, 5.6, out), a * (1 - out)) if t < spl - 0.5 else (lerp(2.4, 4.4, both), a * both)
    y_, s_ = (5.85, 1.85) if t < spl - 0.5 else (5.70, 1.47)
    grow = at(t, lay + 0.1, 1.9)
    cover(ax, x11, y_, s_, a11, 2, 1 - at(t, lay + 0.1, 1.4), grow, lap(close - 0.15, 1.45), at(t, close - 0.45, 0.3), sway, bare=0.36 * (t - s10))
    ca = a * at(t, c11 - 0.2, 0.5) * (1 - out)
    lab(ax, 2.9, 2.1, '11', ca, WHITE, 44)
    residues(ax, 11, 8.3, 2.1, 0.74, (t - c11 - 0.3) / 0.115, ca, 28)
    f = ca * at(t, two + 0.1, 0.4)
    formula(ax, 13.65, 6.5, [(r'$4^2=16\to 5=4+1$', GOLD)], f, size=25)
    formula(ax, 13.65, 5.75, [(r'$8^2=64\to 9=8+1$', BLUE)], ca * at(t, two + 0.45, 0.4), size=25)
    lab(ax, 8.3, 1.25, 'two loops', a * at(t, as2 - 0.1, 0.4) * (1 - out), WHITE, 29)
    # two: alone in its place, then to the right
    come = at(t, c2 - 0.2, 0.7)
    a2 = a * come
    if a2 > 0:
        w = lap(chg - 1.0, 1.3) + lap(sec + 0.05, home - sec + 0.1)
        g2 = at(t, r2 - 0.35, 1.35)
        cover(ax, lerp(lerp(10.4, 8.0, come), 11.6, both), lerp(5.85, 5.70, both), lerp(1.85, 1.47, both), a2, 1, 1 - at(t, r2 - 0.35, 1.0), g2, w, at(t, chg - 1.35, 0.3), sway, bare=0.62 * (t - c2))
        cb = a2 * at(t, c2 + 0.12, 0.4) * (1 - at(t, spl - 0.45, 0.5))
        lab(ax, 6.3, 2.1, '2', cb, WHITE, 44)
        residues(ax, 2, 8.3, 2.1, 0.9, (t - c2 - 0.35) / 0.4, cb, 32)
        lab(ax, 10.4, 2.1, 'none', cb * at(t, none - 0.1, 0.3), RED, 29)
        lab(ax, 8.3, 1.25, 'on the other strand', cb * at(t, chg + 0.25, 0.3) * (1 - at(t, home - 0.5, 0.3)), WHITE, 29)
        lab(ax, 8.3, 1.25, 'one loop, twice as long', cb * at(t, home - 0.1, 0.4), WHITE, 29)
    # both
    e = a * at(t, spl + 0.25, 0.4)
    lab(ax, 4.4, 2.75, '11 splits', e, WHITE, 33)
    lab(ax, 11.6, 2.75, "2 doesn't", a * at(t, cue(B, 10, "or doesn't") - 0.1, 0.3), WHITE, 33)
    lab(ax, 4.4, 1.95, 'two loops', e, GREY, 27)
    lab(ax, 11.6, 1.95, 'one loop, twice as long', a * at(t, spl + 0.25, 0.4), GREY, 27)
    lab(ax, 15.4, 0.92, 'not to scale', a * both, GREY, 20, ha='right')


# --------------------------------------------------------------------------------------------------- beat 11: the loops close into the mirror

def scene_close(ax, t, B):
    s11 = B.s(11)
    a = at(t, s11 - 0.25, 0.6) * (1 - at(t, B.e(11) - 1.35, 0.35))
    if a <= 0:
        return
    turn = cue(B, 11, 'And as you go') - 0.1
    th = (math.pi / 2) * ease((t - turn) / (B.e(11) - 1.45 - turn))
    c = math.cos(th)
    q = np.linspace(0, 2 * math.pi, 240)
    yc = 4.5
    for i, p in enumerate(PRIMES):
        on = at(t, s11 - 0.1 + 0.13 * i, 0.5) * a
        r = 3.6 * math.log(p) / math.log(13)
        col = mix(ECHO, YELLOW, ease(1.25 * th / (math.pi / 2) - 0.2))
        glow(ax, 8 + c * r * np.cos(q), yc + r * np.sin(q), col, on, lw=2.8, r=2, zorder=4)
        w = 2 * math.pi * (0.35 * (t - s11)) / math.log(p) * math.log(2) + math.pi / 2
        x, y = 8 + c * r * math.cos(w), yc + r * math.sin(w)
        fade_ = 1 - at(t, B.e(11) - 1.7, 0.4)
        ax.plot([8 + c * (r - 0.34) * math.cos(w), 8 + c * (r + 0.34) * math.cos(w)], [yc + (r - 0.34) * math.sin(w), yc + (r + 0.34) * math.sin(w)] if i < 5 else
                [yc + (r - 0.34) * math.sin(w), yc + r * math.sin(w)], color=GOLD, lw=3, alpha=on * fade_, zorder=5, solid_capstyle='round')
        glowdot(ax, x, y, GOLD, on * fade_, ms=11, r=2, zorder=7)


def draw(fig, t, B):
    ax = cam(fig)
    mirror_at(ax, t, B)
    scene_strike(ax, t, B)
    scene_ruler(ax, t, B)
    scene_loops(ax, t, B)
    scene_lists(ax, t, B)
    scene_steps(ax, t, B)
    scene_table(ax, t, B)
    scene_proof(ax, t, B)
    scene_tune(ax, t, B)
    scene_cover(ax, t, B)
    scene_close(ax, t, B)
