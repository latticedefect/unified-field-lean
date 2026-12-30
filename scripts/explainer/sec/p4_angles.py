"""Angles that move: what turns, as you go round a prime's loop, is a hand. The mirror at one half is bent into a circle, one wave of the billiard sits
on it as a pair of hands, and the chapter follows that wave: at one prime, at every prime, and as a crowd.

The idea: a hand can only turn, and everything follows from that. Go round again and it turns again, so the numbers at the powers of a prime are the
shadows of a turning spin, while the even state, which has no hand, flies off along the line and always wins. The hands of a curve never fall into step,
because each has a weight only on its own prime's scales. And still the crowd of hands has a shape, because a hand with a gap to its mirror image has a
whole sphere of ways to stand: the shape is the square of the gap. That gap is the heat of a lost hole. One hand is one turn of the sky.

Claims (T = theorem of the tree, C = classical, N = computed here; all paths under Vendor/Whole):
- the wave is the lowest odd note of the table, R = 9.533695, the one of p3_billiard, p4_table and p4_gas; its picture is p3_billiard's cache -> N
- the line at one half, wound on a circle by s -> p^(s - 1/2), one for each prime -> C; inside the bound the pair is e^(i theta) and e^(-i theta)
  -> T Dec13/BoostRotation/BoostRotation.lean:123 angle_of_ramanujan. The wave's hand at the prime 7 is at 111.9 degrees -> N
- once round the prime's loop, as long as log p, the hand turns by its angle -> T Dec24/PrimeLayer/WaveClocks.lean:396 matter_orbit; the clocks run at that rate
- the number at the k-th trip is the sum of the shadows cos((k - 2j) theta), j = 0..k, each place once
  -> T Dec24/PrimeLayer/SatoTate.lean:81 hecke_pow_eq_su2Char, :91 wave_coeff_pow (given the bound); BoostRotation.lean:258 su2Char (that sum), :361
  heckePow_rotation. Splitting every place in two and keeping each once is :282 su2Char_succ_succ
- a spinning particle with k + 1 states turns by the same list of angles: su2Char is the character of SU(2) at spin k/2 -> T :336 su2Char_mul_sin (Weyl)
- the even state's beads are at p^((k - 2j)/2), all on the line -> T :375 heckePow_boost, :402 vacuum_eq_boostChar. The picture zooms out by sqrt 7 at every trip,
  so the outermost bead stands still. Our wave is left behind ever further: |hand|/|even| <= (k + 1) p^(-k/2) -> T :408 long_range_decay (a wave on the circle, as
  this one is at 7 -> N)
- "no note ever beats the even state, at every prime": the note's number is strictly below p + 1, with no hypothesis
  -> T Dec25/ColeyProblems/RamanujanBianchi.lean:321 lam_lt; at every later trip it is at most the even state's -> :529 vacuum_every_rung_iff
- the question of beat 4 is about whole-number mixtures of the turns in one trip, not about the clocks' paces, angle over log p: so the clocks are stopped first and
  every hand is set where one trip puts it. Not known for the wave; the theorem below needs whole numbers -> its hypotheses
- strangers, for a curve: for distinct primes with p not dividing the curve's number, the angles and pi are independent over the rationals
  -> T Dec13/PhaseIndependence/AngleValuation.lean:220 heckeAngles_linearIndependent. The step that does it, :128 heckeAngles_mult_indep: at the
  prime p the two roots of p have different p-adic sizes (:62 norm_sq_le_of_norm_eq), at every other prime both are units (:44 norm_eq_one_of_add_mul).
  So on the scales of p only p's own hand weighs, and the others' trips, laid against it, cancel nothing; the blocks are the trips of each hand (2, 3, 1:
  an example). "One of them carries it all": the two roots multiply to
  p, and when p does not divide the curve's number one of them is a unit at p -> :62 with :96 satake_mul. Which one is a choice; drawn: the gold one
- the curve is y^2 + y = x^3 - x, the one of p3_quadratic; its numbers at 5, 7, 11 are -2, -1, -5 -> N (PARI). For p > 3 the condition fails only when the number is
  0, a hand at a quarter turn, as at 17, 19 and 257; at 2 and 3 this curve's hands are at 135 and 150 degrees, simple fractions of a turn as well -> N.
  Those are 0.32 per cent of the primes below 100000 for this curve -> N; for a curve with extra symmetry they are half of all (y^2 = x^3 - x: 50.1 per cent -> N), so
  the voice does not call them rare
- the crowd: the wave's hands at the 9592 primes below 100000, all on the circle (largest |2 cos| 1.9984) -> N, Hejhal's method and one fast sine transform;
  Hecke's relations hold to 2e-8, and the first hundred values agree with p3_billiard's. The curve's: 9591 primes (37, where the curve has a fault, left out)
- the shape sin^2: the gap 2 sin(theta) is a stick that may point any way in space; the turns of a given angle form a sphere of radius sin(theta)
  among all turns -> C; the density (2/pi) sin^2 -> T Dec14/HeckeAngleLaw/HeckeAngleLaw.lean:56 haar, :206 integral_su2Char_haar (Weyl's orthogonality)
- "a theorem, by Richard Taylor and others": Sato-Tate for elliptic curves over Q without complex multiplication -> C (Clozel, Harris,
  Shepherd-Barron, Taylor 2008 to 2010; Barnet-Lamb, Geraghty, Harris, Taylor 2011). Not in the tree for a curve
- "the average and the spread", if every hand is on the circle -> T SatoTate.lean:567 stMoment_one_of_edge with Dec25/WaveEdge/Edge.lean:23 waveEdge
  (its hypothesis, since proved; the two are not yet composed into one statement), and :379 stMoment_two. The means are weighted by p^(-s), s -> 1.
  Drawn: mean of cos 0, mean of cos^2 a quarter, so the arrow runs from 60 to 120 degrees. The third and fourth moments are known outside the tree, from the symmetric
  cube and fourth power (Kim and Shahidi 2002, Kim 2003) -> C, noted at Dec22/HartnollAdelic/SymPowerDoor.lean:14; not in the tree. The law itself, the full shape: open
- the heat of the hole whose horizons have the ratio e^(2 i theta) has the squared size 4 sin^2(theta) -> T Dec25/HoleComplexTime/HeatAndSpin.lean:238
  wave_heat: the square on the gap. For a real hole the same formula is 1 - r-/r+ -> :47 heat_share, cold when they meet. A reading: a hand is not a hole
- one prime is a turn of the sky by twice its angle; the even state zooms it by log p, log 7 = 1.946 as drawn -> T Dec25/PenroseSky/Sky.lean:361 vacuum_sky, :373 ramanujan_iff_sky_turns;
  the notes only turn it exactly when Ramanujan's bound holds -> :397 rp_iff_sky_turns; open
Changed from the brief: the first moment of a note is proved too (waveEdge), not only the second; independence of the angles is proved for whole numbers only,
so for the curve and not for the wave; at the primes 2 and 3 our curve's hands are not strangers to pi, so the picture weighs 5, 7 and 11.
Changed 27 December: beat 4 starts from the curve, gives the reason once, on one large set of scales (seven and eleven follow quickly), and ends on the wave, whose
wall of clocks comes back; a breath after the gap and after the heat.
The last sentence does not say Penrose was the first: that a moving observer's sky takes circles to circles is in Plummer (1910) already -> C.
"""
from engine import cue as word_at
from kit import *
from p4_join import at_pole, mirror, on_sky, sky, stars

TITLE = 'Angles that move'
BEATS = [
    ("What turns is a hand. Take our wave, and one prime. Bend the mirror into a circle, and the wave sits on it as a pair of hands, one up, one down. Go "
     "once round the prime's loop, and each hand has turned by its angle.", 0.6),
    ("Go round again, and each hand can go on, or back. So two trips end in three places, three trips in four. Count each place once, add up their shadows "
     "on the middle line, and that's the wave's number for that trip. A spinning particle turns in just this way.", 0.7),
    ("The even state has no hand. Its beads fly apart along the line, and with every trip they leave the wave further behind. That no note ever beats the even "
     "state is proved, at every prime. That's the gap again.", 0.9),
    ("Now set every prime going, like a wall of clocks. A loop is as long as the logarithm of its prime, so every hand keeps a pace of its own.", 1.0),
    ("Stop the clocks, and count trips. Could some mixture of turns, at different primes, ever come out even? For a curve, never. Five's two roots multiply to "
     "five, and one of them carries all of it. So on the scales of five, only five's own hand weighs anything, and nothing can cancel it. The same goes for "
     "seven, and for eleven. Leave out the primes whose hand rests at a simple fraction of a turn, and a curve's angles are strangers. That's proved. For our "
     "wave, nobody knows.", 0.6),
    ("And yet the crowd has a shape. Drop our wave's hands into bins, nearly ten thousand primes of them. Few pairs come close to meeting. Most stand wide "
     "open.", 0.6),
    ("Why that shape? Let the gap between the hands point any way in space. It sweeps out a sphere, and a wider gap has more room. So if every prime "
     "picked its turn blindly, the crowd would follow that room: the square of the gap.", 0.6),
    ("And that's what we see. A curve's hands do the same, and if it has no extra symmetry that's a theorem, by Richard Taylor and others. For our wave, if "
     "every hand is on the circle, the project has the average and the spread. The full shape is open.", 0.6),
    ("Now read the hands as the two horizons of a lost hole. When they touch, it's cold. The wider they stand, the more heat. The shape of the crowd is "
     "that heat, squared.", 0.9),
    ("So one prime is one turn of the sky. The even state zooms it. Our wave only turns it, if all its hands are on the circle, and that's still open. One "
     "man saw how much that sky can tell us: Roger Penrose.", 0.4),
]

CX, CY = 8.0, 4.4
C7 = -0.744941626                                               # the lowest odd note at the prime seven; prepare() checks it
CURVE = TEAL
TH7 = math.acos(C7 / 2)                                         # the wave's hand there: 111.9 degrees
EVEN = GREEN


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def lab(ax, x, y, s, a, color=WHITE, size=24, ha='center', **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va='center', zorder=20, **kw)


def chi(k, th):
    """su2Char k at th: the sum of the shadows."""
    return sum(math.cos((k - 2 * j) * th) for j in range(k + 1))


# ================================================================================================================= the numbers

def note_values(N):
    """c_p, p <= N prime, of the first odd wave of the modular table (c_1 = 1, so c_p = 2 cos of the hand's angle), by Hejhal's method: the low
    coefficients solve the small system of maass.py; the high ones are one sine transform of the wave at a height Y near R / (2 pi n)."""
    import maass
    from scipy.fft import dst
    from scipy.interpolate import CubicSpline
    R, c0 = maass.refine(9.5337)

    def table(lo, hi, n):
        u = np.linspace(lo, hi, n)
        return CubicSpline(u, np.concatenate([maass.kbess(R, w) for w in np.array_split(u, 40)]))
    Kin, Kout = table(5.3, 75, 9000), table(1.5, 12, 3000)

    def psi(x, y):
        s = np.zeros_like(x)
        for n in range(1, 13):
            u = 2 * np.pi * n * y
            m = u < 74
            s[m] += c0[n - 1] * np.sqrt(y[m]) * Kin(u[m]) * np.sin(2 * np.pi * n * x[m])
        return s

    def reduce(x, y):
        x, y = x.copy(), y.copy()
        for _ in range(400):
            x -= np.floor(x + 0.5)
            r = x * x + y * y
            m = r < 1 - 1e-14
            if not m.any():
                return x, y
            x[m], y[m] = -x[m] / r[m], y[m] / r[m]
        return x, y
    c, best = np.zeros(N + 1), np.zeros(N + 1)
    hi = N
    while hi > 12:
        for f in (1.0, 0.83, 0.69):
            Y, Q = R * f / (2 * math.pi * hi), max(60, int(4.2 * hi))
            x = (np.arange(Q) + 0.5) / (2 * Q)
            S = dst(psi(*reduce(x, np.full(Q, Y))), type=2) / Q
            n = np.arange(max(1, int(hi / 3.2)), hi + 1)
            K = Kout(2 * math.pi * n * Y)
            m = np.abs(K) > best[n]
            c[n[m]], best[n[m]] = (S[n - 1] / (math.sqrt(Y) * K))[m], np.abs(K)[m]
        hi //= 2
    c[1:9] = c0[:8]
    return R, c


def prepare(work):
    from sec import p3_billiard
    p3_billiard.prepare(work)                                   # the picture of the wave
    path = data_path(work, 'p4_angles.npz')
    if os.path.exists(path):
        return
    from sage.all import pari
    N = 100000
    P = np.array([int(p) for p in pari(f'primes([2,{N}])')])
    a = np.array([int(x) for x in pari('(E)->my(v=List());forprime(p=2,%d,listput(v,ellap(E,p)));Vec(v)' % N)(pari('ellinit([0,0,1,-1,0])'))])
    good = P != 37
    ca = a / np.sqrt(P)
    R, c = note_values(N)
    assert abs(c[7] - C7) < 1e-8
    q = P[(P > 5) & (P < 33000)]
    print('p4_angles: curve', good.sum(), 'primes, max', np.abs(ca[good]).max(), 'means of cos, cos^2', (ca[good] / 2).mean(), (ca[good] ** 2 / 4).mean(),
          '| note R', R, len(P), 'primes, max', np.abs(c[P]).max(), 'means', (c[P] / 2).mean(), (c[P] ** 2 / 4).mean(), 'Hecke',
          np.abs(c[2 * q] - c[2] * c[q]).max(), np.abs(c[3 * q] - c[3] * c[q]).max(), 'c4', abs(c[4] - c[2] ** 2 + 1), flush=True)
    np.savez(path, P=P[good], curve=np.arccos(np.clip(ca[good] / 2, -1, 1)), Pn=P, note=np.arccos(np.clip(c[P] / 2, -1, 1)), a=a[good])


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p4_angles.npz')))


# ===================================================================================================================== the dial

def face(ax, cx, cy, R, a, lw=2.6, axis=True, zorder=3, halo=True):
    if a <= 0:
        return
    q = np.linspace(0, 2 * math.pi, 181)
    if halo:
        glow(ax, cx + R * np.cos(q), cy + R * np.sin(q), YELLOW, a, lw=lw, zorder=zorder)
    else:
        ax.plot(cx + R * np.cos(q), cy + R * np.sin(q), color=YELLOW, lw=lw, alpha=min(1, a), zorder=zorder)
    if axis:
        e = 0.185 * R
        ax.plot([cx - R - e, cx + R + e], [cy, cy], color=DIM, lw=1.6, alpha=a, zorder=zorder - 1)


def hands(ax, cx, cy, R, th, a, lw=3.2, ms=12, zorder=4, r=3):
    if a <= 0:
        return
    for s, col in ((-1, BLUE), (1, GOLD)):
        x, y = cx + R * math.cos(th), cy + s * R * math.sin(th)
        ax.plot([cx, x], [cy, y], color=col, lw=lw, alpha=min(1, a), solid_capstyle='round', zorder=zorder)
        glowdot(ax, x, y, col, a, ms=ms, r=r, zorder=zorder + 1)
    ax.plot([cx], [cy], 'o', ms=0.5 * ms, color=WHITE, alpha=min(1, a), mec='none', zorder=zorder + 2)


def loop(ax, cx, cy, R, run, a, lw=2.0, ms=9, base=0.0):
    """The prime's loop, drawn round its dial, with a runner that has gone `run` times round."""
    if a <= 0:
        return
    r = R * 1.17
    q = np.linspace(0, 2 * math.pi, 181)
    ax.plot(cx + r * np.cos(q), cy + r * np.sin(q), color=GREY, lw=lw, alpha=0.55 * a, zorder=3)
    e = 2 * math.pi * (run % 1.0) if run > 0 else 0.0
    v = np.linspace(max(0.0, e - 1.3), e, 16)
    ax.add_collection(LineCollection(np.stack([np.column_stack([cx + r * np.cos(v[:-1]), cy + r * np.sin(v[:-1])]), np.column_stack([cx + r * np.cos(v[1:]), cy + r * np.sin(v[1:])])], 1),
                                     colors=[(1, 1, 1, a * x) for x in np.linspace(0, 0.9, 15)], linewidths=lw * 2.0, zorder=4))
    ax.plot([cx + r * math.cos(e)], [cy + r * math.sin(e)], 'o', ms=ms, color=WHITE, alpha=min(1, a), mec='none', zorder=6)


def wave_badge(ax, cx, cy, r, a, t, rim=GOLD):
    """Our wave, as the table chapter draws it on the half-plane, in a round window; it breathes."""
    if a <= 0:
        return
    from sec.p3_billiard import wave_map
    q = np.linspace(0, 2 * math.pi, 91)
    clip = cx + 1j * cy + r * np.exp(1j * q)
    k = r / 0.92                                                 # the window shows a piece of the plane 1.84 wide round 0.25 + 1.15 i
    wave_map(ax, math.cos(1.7 * t), a, view=(0.25 - (cx - 8) / k, 1.15 - (cy - 4.5) / k, 9 / k), clip=clip, z=3)
    ax.plot(clip.real, clip.imag, color=rim, lw=2.6, alpha=a, zorder=4)


@lru_cache(maxsize=1)
def curve_points():
    """y^2 + y = x^3 - x over the real numbers: the oval and the long branch."""
    x = np.concatenate([np.linspace(-1.1071599, 0.2695944, 90)])
    f = np.sqrt(np.maximum(0, x ** 3 - x + 0.25))
    oval = np.concatenate([np.column_stack([x, -0.5 + f]), np.column_stack([x[::-1], -0.5 - f[::-1]])])
    x = 0.8376 + np.linspace(0, 1.0, 80) ** 2 * 0.75
    f = np.sqrt(np.maximum(0, x ** 3 - x + 0.25))
    return oval, np.concatenate([np.column_stack([x[::-1], -0.5 - f[::-1]]), np.column_stack([x, -0.5 + f])])


def curve_badge(ax, cx, cy, r, a, rim=CURVE):
    if a <= 0:
        return
    q = np.linspace(0, 2 * math.pi, 91)
    ax.add_patch(mp.Circle((cx, cy), r, fc='#101a22', ec=rim, lw=2.6, alpha=a, zorder=3))
    for P in curve_points():
        x, y = cx + 0.60 * r * (P[:, 0] - 0.2), cy + 0.60 * r * (P[:, 1] + 0.5)
        m = np.hypot(x - cx, y - cy) < 0.96 * r
        ax.plot(np.where(m, x, np.nan), np.where(m, y, np.nan), color=rim, lw=3.0, alpha=a, zorder=4, solid_capstyle='round')


# ============================================================================================================ beat 0: bend the mirror

def bend(ax, t, B):
    if t > B.s(1) + 0.05:
        return
    t0 = cue(B, 0, 'Bend the')
    u = at(t, t0 + 0.1, 2.0)
    if u <= 0 and t < 0.55:
        mirror(ax)
        return
    R = 2.7
    k = max(u, 1e-5) / R
    half, y0 = lerp(3.6, math.pi * R, u), lerp(4.5, CY, u)
    v_ = np.linspace(-half, half, 400)
    Ax = lerp(CX, CX + R, u)
    pos = lambda v: (Ax - (1 - np.cos(v * k)) / k, y0 + np.sin(v * k) / k)
    x, y = pos(v_)
    glow(ax, x, y, YELLOW, 1.0, lw=lerp(3.0, 2.6, u), zorder=3)
    ax.plot([CX - R - 0.5, CX + R + 0.5], [CY, CY], color=DIM, lw=1.6, alpha=at(t, t0 + 1.7), zorder=2)
    wb = at(t, cue(B, 0, 'Take our') - 0.1, 0.8)
    wave_badge(ax, 2.55, 5.6, 1.55, wb, t)
    lab(ax, 2.55, 3.6, 'our wave', wb, GOLD, 26)
    lab(ax, CX + 0.98 * R, CY - 0.98 * R, 'prime 7', at(t, t0 + 1.6), GREY, 24, ha='left')
    # the pair: on the line first, then carried round to its angle; a hand is a turn, so it starts at the right and swings out as the voice names it
    pr = at(t, cue(B, 0, 'a hand') - 0.1, 0.6)
    c_sit, c_go = cue(B, 0, 'sits on it') - 0.1, cue(B, 0, 'Go once') - 0.05
    trip = np.clip((t - c_go - 0.2) / (cue(B, 0, 'has turned by') + 0.5 - c_go), 0, 1)
    swing = ease(trip)
    v = lerp(1.9 + 0.12 * math.sin(2.6 * t) * (1 - u), TH7 * R, u)
    for sg, col in ((-1, BLUE), (1, GOLD)):
        px, py = pos(np.array([sg * v]))
        h = at(t, c_sit, 0.6)
        glowdot(ax, px[0], py[0], col, pr, ms=12, zorder=6)
        if h > 0:
            ax.plot([CX, lerp(CX, px[0], h)], [CY, lerp(CY, py[0], h)], color=col, lw=3.2, alpha=h * (0.35 if 0 < trip < 1 else 1.0), solid_capstyle='round', zorder=5)
            ax.plot([CX], [CY], 'o', ms=6, color=WHITE, alpha=h, mec='none', zorder=7)
        if 0 < trip < 1:                                          # one trip: the hand's turn, from rest
            e = sg * TH7 * swing
            ax.plot([CX, CX + R * math.cos(e)], [CY, CY + R * math.sin(e)], color=col, lw=3.6, zorder=6, solid_capstyle='round')
            glowdot(ax, CX + R * math.cos(e), CY + R * math.sin(e), col, 1.0, ms=12, zorder=7)
    if trip > 0:
        ax.add_patch(mp.Wedge((CX, CY), 0.85, 0, math.degrees(TH7) * swing, color=GOLD, alpha=0.30, lw=0, zorder=2))
        ax.add_patch(mp.Wedge((CX, CY), 0.85, -math.degrees(TH7) * swing, 0, color=BLUE, alpha=0.30, lw=0, zorder=2))
        lab(ax, CX + 1.25, CY + 0.55, 'angle', at(t, cue(B, 0, 'by its angle') - 0.1, 0.4), WHITE, 26)
    loop(ax, CX, CY, R, trip, at(t, c_go - 0.3, 0.5))
    lab(ax, CX + 2.55, CY + 2.55, 'its loop', at(t, cue(B, 0, "the prime's loop") - 0.2, 0.5), GREY, 24, ha='left')


# ======================================================================================================== beats 1 and 2: step again

def trips(t, B):
    """The step k reached, the share of the way to the next, and the runner's trips so far, in beat 1."""
    T = [(cue(B, 1, 'Go round') + 0.2, 3.2), (cue(B, 1, 'three trips'), 1.5), (cue(B, 1, 'A spinning') - 0.3, 1.5), (cue(B, 1, 'turns in just') - 0.1, 1.5)]
    k = 1
    for q, d in T:
        if t >= q:
            x = (t - q) / d
            if x < 1:
                return k, ease(x), k + ease(x)
            k += 1
    return k, 0.0, float(k)


def stepping(ax, t, B):
    if not B.s(1) - 0.02 < t < B.s(2):
        return
    s = at(t, B.s(1) - 0.05, 1.1)
    cx, cy, R = lerp(CX, 4.3, s), lerp(CY, 4.7, s), lerp(2.7, 2.6, s)
    k, v, run = trips(t, B)
    gone = at(t, cue(B, 1, 'Go round') + 0.3, 0.6)
    wave_badge(ax, 2.55, 5.6, 1.55, 1 - at(t, B.s(1) - 0.05, 0.5), t)
    lab(ax, 2.55, 3.6, 'our wave', 1 - at(t, B.s(1) - 0.05, 0.5), GOLD, 26)
    lab(ax, cx + 0.98 * R, cy - 0.98 * R, 'prime 7', 1.0, GREY, 24, ha='left')
    face(ax, cx, cy, R, 1.0)
    loop(ax, cx, cy, R, run, 1.0)
    P = lambda th, r=1.0: (cx + r * R * math.cos(th), cy + r * R * math.sin(th))
    hands(ax, cx, cy, R, TH7, 1 - gone)
    ax.plot([cx], [cy], 'o', ms=6, color=WHITE, mec='none', zorder=6)
    col = lambda j, n: mix(GOLD, BLUE, j / max(1, n))
    # the places, each splitting into one on and one back; two that meet are one place
    ang = [(k - 2 * j) * TH7 for j in range(k + 1)]
    if v > 0:
        for j, th in enumerate(ang):
            for sg in (1, -1):
                e = th + sg * TH7 * v
                q = np.linspace(th, e, 40)
                ax.plot(cx + R * np.cos(q), cy + R * np.sin(q), color=GOLD if sg > 0 else BLUE, lw=7, alpha=0.40 * (1 - v ** 4), zorder=4, solid_capstyle='round')
                x, y = P(e)
                glowdot(ax, x, y, mix(col(j, k), col(j + (sg < 0), k + 1), v), gone if k == 1 else 1.0, ms=13, zorder=7)
    elif k > 1:
        for j, th in enumerate(ang):
            x, y = P(th)
            glowdot(ax, x, y, col(j, k), 1.0, ms=14, zorder=7)
    # each place once: a ring of light on it as it is counted
    c_count, c_num = cue(B, 1, 'Count each'), cue(B, 1, "that's the wave")
    c_two = cue(B, 1, 'three places')
    for j, th in enumerate(ang):
        g = max(math.sin(math.pi * np.clip((t - q0 - 0.3 * j) / 0.7, 0, 1)) for q0 in (c_count, c_two))
        if g > 0 and v == 0:
            x, y = P(th)
            ax.plot([x], [y], 'o', ms=26, mfc='none', mec=WHITE, mew=2.6, alpha=g, zorder=8)
    # the shadows on the middle line, laid head to tail, and their sum as a bar
    sh = at(t, cue(B, 1, 'their shadows') - 0.35, 0.6)
    fly = at(t, c_num - 0.35, 1.0)
    zx, zy, sc = 9.6, 4.7, 2.3
    late = t > c_num + 0.65
    if sh > 0 and v == 0 and k == 3:
        off = 0.0
        for j, th in enumerate(ang):
            c = math.cos(th)
            x, y = P(th)
            ax.plot([x, x], [y, lerp(y, cy, sh)], color=col(j, k), lw=2.2, ls=(0, (3, 3)), alpha=0.9, zorder=4)
            y0 = cy + 0.13 * (1.5 - j)
            xb = zx + (k - 1) * 1.12
            if sh > 0.5:
                g = (sh - 0.5) / 0.5
                ax.plot([cx, lerp(cx, x, g)], [y0, y0], color=col(j, k), lw=6, alpha=0.95, zorder=6, solid_capstyle='butt')
            if 0 < fly and not late:
                p0, p1 = (lerp(cx, xb, fly), lerp(y0, zy + sc * off, fly)), (lerp(x, xb, fly), lerp(y0, zy + sc * (off + c), fly))
                ax.plot([p0[0], p1[0]], [p0[1], p1[1]], color=col(j, k), lw=8, alpha=0.95, zorder=9, solid_capstyle='butt')
            off += c
    ch = at(t, cue(B, 1, 'add up') + 0.1, 0.7)
    if ch > 0:
        ax.plot([zx - 0.6, zx - 0.6 + 5.7 * ch], [zy, zy], color=GREY, lw=2, alpha=0.9, zorder=3)
        lab(ax, zx + 2.25, 7.85, "the wave's number, trip by trip", ch, WHITE, 24)
        for n in range(1, 6):
            if n < 3:
                g = at(t, cue(B, 1, 'add up') + 0.3 * n, 0.5)
            else:
                g = float(late) if n == 3 else (ease((v - 0.55) / 0.45) if n == k + 1 else float(n <= k))
            if g > 0:
                h, xb = chi(n, TH7), zx + (n - 1) * 1.12
                ax.add_patch(mp.Rectangle((xb - 0.3, zy + min(0, sc * h * g)), 0.6, abs(sc * h * g), fc=GOLD, alpha=0.92, lw=0, zorder=5))
                lab(ax, xb, zy - 0.36 if h > 0 else zy + 0.36, str(n), g, GREY, 22)


def even_state(ax, t, B):
    """The even state's beads fly along the line; the picture zooms out by sqrt 7 at every trip, so the outermost stays where it is."""
    a = at(t, B.s(2), 0.01) * (1 - at(t, B.s(3) + 0.1, 0.8))
    if a <= 0:
        return
    R0 = 2.6
    s = at(t, B.s(2), 1.0)
    cx, cy = lerp(4.3, 3.7, s), lerp(4.7, 4.5, s)
    T0 = cue(B, 2, 'The even') + 0.15
    ks = [cue(B, 2, 'fly apart') + 0.1, cue(B, 2, 'with every trip') - 0.1, cue(B, 2, 'further behind') - 0.4]
    ks += [cue(B, 2, 'That no note') + 0.2 + 1.55 * m for m in range(int((cue(B, 2, "That's the") - cue(B, 2, 'That no note')) / 1.55))]
    kk = 1 + sum(at(t, q, 1.4) for q in ks)
    q7 = math.sqrt(7)
    Rs = R0 * q7 ** (1 - kk)
    th = np.linspace(0, 2 * math.pi, 181)
    show = at(t, T0, 0.8) * a
    for m in range(1, 10):                                      # rings a fixed factor apart, so that the zoom can be seen
        r = Rs * q7 ** m
        if 0.12 < r < 12:
            ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=DIM, lw=1.3, alpha=0.55 * show, zorder=1)
    ax.plot([0.3, 15.7], [cy, cy], color=DIM, lw=1.8, alpha=a, zorder=2)
    face(ax, cx, cy, Rs, a, lw=2.6 if Rs > 0.5 else 1.8, axis=False)
    loop(ax, cx, cy, R0, 5.0, a * (1 - at(t, B.s(2), 0.6)))
    k = int(math.floor(kk + 1e-9))
    v = kk - k
    n, fade = 5, 1 - at(t, B.s(2) + 0.1, 0.8)
    for j in range(n + 1):
        e = (n - 2 * j) * TH7
        glowdot(ax, cx + Rs * math.cos(e), cy + Rs * math.sin(e), mix(GOLD, BLUE, j / n), a * fade, ms=14, zorder=6)
    # what the wave has reached after k trips: k + 1 places, all on the circle
    back = at(t, B.s(2) + 0.5, 0.7)
    for j in range(k + 1):
        for sg in ((1, -1) if v > 1e-6 else (0,)):
            e = (k - 2 * j + sg * v) * TH7
            if Rs > 0.04:
                glowdot(ax, cx + Rs * math.cos(e), cy + Rs * math.sin(e), mix(GOLD, BLUE, j / k), a * back, ms=max(3.0, 12 * min(1, Rs / 1.6)), r=2 if Rs > 0.3 else 1, zorder=6)
    pos = lambda e: cx + Rs * q7 ** e
    for j in range(k + 1):
        for sg in ((1, -1) if v > 1e-6 else (0,)):
            e = (k - 2 * j) + sg * v
            if pos(e) - cx > 0.12 or j == 0:
                glowdot(ax, pos(e), cy, EVEN, show, ms=15 if j == 0 and sg >= 0 else 11, zorder=8)
            if v > 1e-6 and abs(pos(e) - pos(k - 2 * j)) > 0.1:
                ax.plot([pos(k - 2 * j), pos(e)], [cy, cy], color=EVEN, lw=5, alpha=0.30 * show * (1 - v ** 4), zorder=4, solid_capstyle='round')
    glowdot(ax, cx, cy, GOLD, a * at(t, ks[2], 0.8), ms=6, r=2, zorder=5.5)
    lab(ax, pos(k + v), cy + 0.62, 'even state', show, EVEN, 26)
    lab(ax, cx, cy - max(Rs, 0.25) - 0.45, 'our wave', a * back, GOLD, 24)
    win = a * at(t, cue(B, 2, 'That no note') + 0.1, 0.6)
    lab(ax, 8.0, 7.9, 'no note beats it, at any prime: proved', win, GREEN, 28)
    g = a * at(t, cue(B, 2, "That's the") - 0.15, 0.6)
    if g > 0:
        x0, x1 = cx + Rs + 0.12, pos(k + v) - 0.25
        yy, xm = cy - 1.0, (cx + Rs + pos(k + v)) / 2
        for q in (x0, x1):
            arrow(ax, xm, yy, lerp(xm, q, g), yy, g, WHITE, lw=2.8, head=22)
        lab(ax, xm, yy - 0.45, 'gap', g, WHITE, 28)


# ================================================================================================= beats 3 and 4: the wall of clocks

COLS, ROWS = 7, 3
WALLP = [int(p) for p in primes_upto(73)]                       # the first 21 primes
TRIO = {5: 3.0, 7: 8.0, 11: 13.0}
TURNS = {5: 2, 7: 3, 11: 1}                                     # the mixture on trial: so many trips of each hand
OWN = {5: GOLD, 7: TEAL, 11: PURPLE}


def spot(k):
    return 1.75 + 2.08 * (k % COLS), 7.05 - 2.38 * (k // COLS)


def clock_time(t, B):
    """The clocks' own time, one speed for every runner."""
    return 0.95 * max(0.0, min(t, cue(B, 4, 'the clocks') + 0.1) - cue(B, 3, 'set every') - 0.35)


def trio(t, B):
    """Where the three clocks of the mixture stand: in the middle while it is made, higher up once the scales are there. Height, radius."""
    u = at(t, cue(B, 4, "Five's two") - 0.65, 0.7)
    return lerp(4.8, 6.35, u), lerp(1.55, 1.2, u)


def clocks(ax, t, B):
    """Beat 3: every clock runs. Beat 4: they stop, and count whole trips; three of them make a mixture, which one set of scales judges, prime by prime."""
    a = at(t, B.s(3) - 0.05, 0.7) * (1 - at(t, B.s(5) + 0.1, 0.7))
    if a <= 0:
        return
    d = D()
    T = clock_time(t, B)
    c_count, c_mix, c_curve, c_two, c_off, c_leave, c_str, c_proved, c_wave, c_nob = (cue(B, 4, f) for f in (
        'count trips', 'Could some', 'For a curve', "Five's two", 'So on the', 'Leave out', "a curve's angles", "That's proved", 'For our wave', 'nobody'))
    one = at(t, c_count - 0.1, 1.0)                                       # every runner comes home, every hand stands where one trip puts it
    ret = at(t, c_wave - 0.35, 0.9)                                       # at the end the wall is back, with the wave's hands
    pick = at(t, c_mix + 0.1, 1.1) * (1 - ret)
    mixed, curve, back = at(t, c_mix + 0.9, 2.1), at(t, c_curve - 0.1, 0.8), at(t, c_leave - 0.1, 0.9)
    trips = sum(at(t, c_str - 0.2 + 0.7 * n, 0.6) for n in range(4))          # the strangers count on, all together, and never line up
    zoom = at(t, B.s(3) - 0.05, 1.5)                                    # the little circle left of the line opens into the clock of seven
    aside = at(t, c_two - 0.2, 0.5) * (1 - at(t, c_off - 0.1, 0.4))           # five alone, while its roots are weighed
    for k, p in enumerate(WALLP):
        th = float(d['note'][d['Pn'] == p][0])
        x, y = spot(k)
        r = 0.74
        al = a * (stagger(at(t, B.s(3) + 0.1, 1.6), abs(k - 3), 18, 0.5) if p != 7 else 1.0)
        ang, run = th / math.log(p) * T, T / math.log(p)
        if one > 0:
            ang, run = lerp(th + (ang - th + math.pi) % (2 * math.pi) - math.pi, th, one), lerp(run, math.ceil(run), one)
        big = p in TRIO
        if p == 7:
            x, y, r = lerp(3.7, x, zoom), lerp(4.5, y, zoom), lerp(0.1, r, zoom)
        on = 0.0
        if big and t > c_mix:
            Y3, R3 = trio(t, B)
            x, y, r = lerp(x, TRIO[p], pick), lerp(y, Y3, pick), lerp(r, R3, pick)
            tc, n = float(d['curve'][d['P'] == p][0]), TURNS[p]
            ang = lerp(th * lerp(1, n, mixed), tc * lerp(n, 1, back), curve) + tc * trips
            run = lerp(1, n, mixed) + (1 - n) * back + trips
            if ret > 0:
                ang, run = lerp(th + (ang - th + math.pi) % (2 * math.pi) - math.pi, th, ret), 1.0
            al *= 1 - 0.72 * aside * (p != 5)
            on = pick
        elif not big:
            al *= 1 - pick
        if ret >= 1:                                                      # nobody knows: they count on, each its own number of trips
            more = sum(at(t, c_nob - 0.2 + 0.12 * ((5 * k) % 7) + 0.8 * n, 0.65) for n in range(3))
            ang, run = ang + th * more, 1.0 + more
        face(ax, x, y, r, al, lw=lerp(1.8, 2.6, on), halo=False)
        loop(ax, x, y, r, run, al, lw=1.4, ms=6)
        hands(ax, x, y, r, ang, al, lw=lerp(2.4, 3.2, on), ms=lerp(7, 11, on), r=1)
        lab(ax, x, y - 1.17 * r - 0.24, str(p), al * zoom, GREY, 22)
    cb = a * at(t, c_curve - 0.1, 0.5) * (1 - ret)
    curve_badge(ax, 0.95, 8.2, 0.58, cb)
    lab(ax, 1.75, 8.25, 'a curve', cb, CURVE, 26, ha='left')
    if c_mix < t < c_leave + 1.0:
        weighing(ax, t, B, a, aside)
    lab(ax, 8, 2.9, 'strangers: proved', a * at(t, c_proved - 0.1, 0.4) * (1 - ret), GREEN, 32)
    c_ex = cue(B, 4, 'the primes whose')
    ex = a * at(t, c_ex - 0.1, 0.5) * (1 - at(t, c_str - 0.1, 0.5))
    if ex > 0:                                                            # the exceptions: a hand at a quarter turn, home after four trips
        for x, p in ((5.6, 17), (8.0, 19), (10.4, 257)):
            face(ax, x, 2.75, 0.72, ex, lw=2.0, halo=False)
            n = (t - c_ex) / 0.75
            n = max(0, math.floor(n)) + ease((n % 1.0) / 0.6) if n > 0 else 0.0
            hands(ax, x, 2.75, 0.72, n * float(d['curve'][d['P'] == p][0]), ex, lw=2.6, ms=8, r=1)
            lab(ax, x, 1.72, str(p), ex, GREY, 22)
    dont = a * at(t, c_nob - 0.15, 0.4)
    if dont > 0:
        ax.text(8, 4.66, 'not known', fontsize=44, color=RED, alpha=dont, ha='center', va='center', zorder=22, bbox=dict(boxstyle='round,pad=0.5', fc=BG, ec=RED, lw=2, alpha=0.93 * dont))


def block(ax, x, y, color, a, text='', full=True):
    """One trip of a hand, as a block; on its own prime's scales it carries that prime."""
    if a <= 0:
        return
    ax.add_patch(mp.FancyBboxPatch((x - 0.21, y - 0.18), 0.42, 0.36, boxstyle='round,pad=0.02', fc=color if full else BG, ec='none' if full else color, lw=2.0,
                                   ls='-' if full else (0, (2, 2)), alpha=min(1, a), zorder=9))
    if text:
        ax.text(x, y - 0.01, text, fontsize=22, color=BG, alpha=min(1, a), ha='center', va='center', zorder=10)


def weighing(ax, t, B, a, aside):
    """One set of scales. First why five's hand weighs on it at all: of its two roots one carries the whole five. Then the mixture: five's trips weigh, the
    others' are laid against them and count for nothing. Then the same for seven, and for eleven."""
    c_mix, c_two, c_one, c_off, c_cancel, c_seven, c_eleven, c_leave = (cue(B, 4, f) for f in (
        'Could some', "Five's two", 'one of them', 'So on the', 'nothing can', 'The same goes', 'for eleven', 'Leave out'))
    Y3, R3 = trio(t, B)
    home = lambda p, j: (TRIO[p] + 1.17 * R3 + 0.32, Y3 - 0.6 + 0.5 * j)
    gone = 1 - at(t, c_leave - 0.1, 0.5)
    for p in TRIO:                                                          # the mixture: each hand's trips, counted beside its dial
        for j in range(TURNS[p]):
            block(ax, *home(p, j), OWN[p], a * gone * (1 - 0.72 * aside * (p != 5)) * at(t, c_mix + 0.9 + 1.9 * (j + 1) / TURNS[p], 0.3))
    lab(ax, home(5, 0)[0] + 0.05, Y3 - 1.05, 'trips', a * at(t, c_mix + 1.5, 0.4) * (1 - at(t, c_two - 0.2, 0.4)), GREY, 22)
    lv = a * at(t, c_two - 0.35, 0.6) * gone
    if lv <= 0:
        return
    X, Y, L = 8.0, 2.45, 3.4
    # which prime's scales they are, and how far the blocks have come down
    turns = [(5, c_off + 0.15, 0.75), (7, c_seven - 0.2, 0.4), (11, c_eleven + 0.12, 0.4)]
    now = 0
    for i, (p, t0, _) in enumerate(turns):
        if t >= t0 - 0.2 and i > 0:
            now = i
    p, t0, d0 = turns[now]
    drop = at(t, t0, d0)
    off = 1 - at(t, turns[now + 1][1] - 0.42, 0.22) if now < 2 else 1.0
    root = at(t, c_two - 0.1, 0.4) * (1 - at(t, c_off - 0.15, 0.35))              # the two roots of five
    load = at(t, c_one + 0.5, 0.45) * (1 - at(t, c_off - 0.1, 0.35))
    tip = load + at(t, t0 + d0 - 0.05, 0.35) * off
    al = 0.13 * tip + 0.05 * math.exp(-1.5 * max(0.0, t - c_two)) * math.sin(5 * (t - c_two)) * (t > c_two)
    on_beam = lambda e: (X + e * math.cos(al), Y + e * math.sin(al))
    ax.add_patch(mp.Polygon([(X - 0.42, Y - 0.85), (X + 0.42, Y - 0.85), (X, Y)], closed=True, color=GREY, alpha=lv, zorder=5))
    (x0, y0), (x1, y1) = on_beam(-L), on_beam(L)
    ax.plot([x0, x1], [y0, y1], color=WHITE, lw=4.2, alpha=lv, zorder=6, solid_capstyle='round')
    lab(ax, X, Y - 1.2, f'the scales of {p}', lv * min(1.0, abs(t - (t0 - 0.2)) / 0.2 if now else 1.0), WHITE, 26)
    if root > 0:
        d, w = at(t, c_two, 0.9), at(t, c_one - 0.05, 0.6)
        tc = TURNS[5] * float(D()['curve'][D()['P'] == 5][0])
        spots = {}
        for sg, col in ((-1, GOLD), (1, BLUE)):                            # its two beads come down from the dial, one to each side
            q = tc if sg < 0 else -tc
            e = on_beam(2.6 * sg)
            spots[sg] = (lerp(TRIO[5] + R3 * math.cos(q), e[0], d), lerp(Y3 + R3 * math.sin(q), e[1] + 0.26, d))
            glowdot(ax, *spots[sg], col, lv * root, ms=17, r=2, zorder=9)
        bx, by = lerp(X, spots[-1][0], w), lerp(Y + 1.05, spots[-1][1] + 0.5, w) + 0.35 * math.sin(math.pi * w)
        block(ax, bx, by, WHITE, lv * root * at(t, c_two + 0.6, 0.4), '5')
    if drop > 0:
        for j in range(TURNS[p]):                                           # its own trips on the left: each one carries the prime
            e = on_beam(-2.6 + 0.52 * j)
            q = home(p, j)
            block(ax, lerp(q[0], e[0], drop), lerp(q[1], e[1] + 0.24, drop), OWN[p], lv * off, str(p))
        rest = [(q, j) for q in TRIO if q != p for j in range(TURNS[q])]
        for i, (q, j) in enumerate(rest):                                    # all the others on the right: no weight, so nothing moves
            e = on_beam(2.3 + 0.52 * (i - (len(rest) - 1) / 2))
            h = home(q, j)
            hop = 0.16 * abs(math.sin(5.2 * (t - c_cancel) + 0.9 * i)) * at(t, c_off + 1.3, 0.3) * (1 - at(t, c_seven - 0.5, 0.3))
            block(ax, lerp(h[0], e[0], drop), lerp(h[1], e[1] + 0.24, drop) + hop, OWN[q], lv * off, full=False)
        lab(ax, 11.95, 3.85, 'no weight here', lv * off * at(t, c_off + 1.0, 0.4) * (now == 0), WHITE, 24)


# ============================================================================================================== beats 5 to 7: the crowd

BINS = 48


def shape(th):
    return 2 / math.pi * np.sin(th) ** 2


def pile(ax, x0, x1, y0, H, th, n, a, color, total=None, edge=True):
    """The histogram of the first n angles, as a share of all of them: height H is the density 2/pi."""
    if a <= 0 or n < 1:
        return
    h, e = np.histogram(th[:n], bins=BINS, range=(0, math.pi))
    y = h / ((total or len(th)) * (e[1] - e[0])) * H / (2 / math.pi)
    w = (x1 - x0) / BINS
    for i in range(BINS):
        if y[i] > 0:
            ax.add_patch(mp.Rectangle((x0 + i * w + 0.03 * w, y0), 0.94 * w, y[i], fc=color, lw=0, alpha=a, zorder=3))
    ax.plot([x0 - 0.15, x1 + 0.15], [y0, y0], color=GREY, lw=2, alpha=min(1, 1.4 * a), zorder=4)
    return y


def glyph(ax, x, y, r, th, a):
    face(ax, x, y, r, a, lw=1.8, axis=False, halo=False)
    hands(ax, x, y, r, th, a, lw=2.4, ms=7, r=1)


def crowd(ax, t, B):
    a = at(t, B.s(5) + 0.1, 0.8) * (1 - at(t, B.s(8) + 0.0, 0.9))
    if a <= 0:
        return
    d = D()
    th, N = d['note'], len(d['note'])
    X0, X1 = 1.7, 14.3
    c_few, c_most = cue(B, 5, 'Few pairs') - 0.1, cue(B, 5, 'Most stand') - 0.1
    c_let, c_sweep, c_wide, c_blind, c_sq = (cue(B, 6, f) for f in ('Let the gap', 'It sweeps', 'and a wider', 'So if every', 'the square of'))
    c_does, c_curve, c_sym, c_thm, c_our, c_if, c_avg, c_spr, c_rest = (cue(B, 7, f) for f in (
        "And that's", "A curve's", 'and if it has', "that's a theorem", 'For our wave', 'if every hand', 'the average', 'the spread', 'The full shape'))
    split = at(t, c_curve - 0.45, 1.0)
    low = at(t, B.s(6) - 0.1, 0.9)                                         # the pile sinks to make room for the sphere
    H = lerp(4.1, 2.75, low)
    y0 = lerp(2.25, 2.0, low)
    x0, x1 = X0, lerp(X1, 7.35, split)
    x0 = lerp(X0, 0.85, split)
    H = lerp(H, 4.0, split)
    y0 = lerp(y0, 2.35, split)
    run = np.clip((t - B.s(5) - 0.7) / (B.e(5) - 1.6 - B.s(5)), 0, 1)
    n = int(N * (0.12 * run + 0.88 * run ** 2.2))
    Xt = lambda q: x0 + (x1 - x0) * q / math.pi
    dimmed = 1 - 0.55 * low * (1 - at(t, c_does - 0.1, 0.5))
    ys = pile(ax, x0, x1, y0, H, th, n, a * dimmed, GOLD)
    # the newest primes on their way down
    if 0 < run < 1:
        g = np.random.default_rng(3)
        for i in range(70):
            ph = (t * 1.15 + i / 70.0) % 1.0
            j = min(N - 1, int(n + i * 7) % N)
            q = th[j]
            b = min(BINS - 1, int(q / math.pi * BINS))
            bot = y0 + (ys[b] if ys is not None else 0)
            y = lerp(8.3, bot, ph * ph)
            if y > bot:
                ax.plot([Xt(q)], [y], 'o', ms=5.5, color=GOLD, alpha=0.85 * a * min(1, 6 * ph), mec='none', zorder=5)
    # what the places on the axis mean
    gl = a * at(t, B.s(5) + 0.5, 0.8) * (1 - at(t, c_curve - 0.6, 0.5))
    yg = y0 - 0.72
    for q in (12, 48, 90, 132, 168):
        e = math.radians(q)
        em = 1.0
        if q in (12, 168):
            em = 1 + 0.35 * math.sin(math.pi * np.clip((t - c_few) / 1.6, 0, 1))
        if q == 90:
            em = 1 + 0.35 * math.sin(math.pi * np.clip((t - c_most) / 1.6, 0, 1))
        glyph(ax, Xt(e), yg, 0.42 * em, e, gl)
    bd = a * at(t, B.s(5) + 0.4, 0.8)
    bs = 1 - at(t, B.s(6) - 0.3, 0.5) * (1 - split)                          # out of the way of the sphere, back for the comparison
    wave_badge(ax, lerp(1.45, 1.35, split), lerp(7.55, 7.75, split), 0.75, bd * bs, t)
    lab(ax, 2.45, 7.55, '9,592 primes', a * at(t, cue(B, 5, 'nearly ten') - 0.1) * (1 - at(t, B.s(6) - 0.3, 0.5)), WHITE, 24, ha='left')
    # why: the gap may point any way
    s6 = a * at(t, B.s(6) + 0.2, 0.8) * (1 - at(t, c_does + 0.1, 0.7))
    if s6 > 0:
        keys = [(B.s(6), 1.05), (c_wide - 0.5, 1.05), (c_wide + 0.9, 2.0), (c_blind - 0.2, 0.06), (c_sq + 0.4, math.pi - 0.06)]
        q = keyed(t, keys)
        if t > c_blind - 0.2:                                               # an even walk along the axis while the curve is drawn
            q = lerp(0.06, math.pi - 0.06, np.clip((t - c_blind + 0.2) / (c_sq + 1.0 - c_blind + 0.2), 0, 1))
        R = 1.62
        cx, cy = Xt(q), 6.55
        spin = at(t, c_sweep - 0.2, 0.8)
        r = R * math.sin(q)
        # the pair on its circle, then only the stick between them, free in space
        ci = s6 * (1 - at(t, c_let + 0.3, 0.8))
        face(ax, cx - R * math.cos(q), cy, R, ci, lw=2.2, axis=True)
        hands(ax, cx - R * math.cos(q), cy, R, q, ci, lw=2.4, ms=10, r=2)
        S = Scene3(rot3(0.5, 0.35), cx, cy, 1.0)
        S.ball((0, 0, 0), max(r, 0.02), '#6fa8d6', a=1.0, n=17, ambient=0.42, spec=0.2)
        S.draw(ax, 0.34 * s6 * spin, zorder=4)
        tt = t - c_let
        rng = np.random.default_rng(5)
        z = rng.uniform(-1, 1, 170)
        ph = rng.uniform(0, 2 * math.pi, 170)
        pts = np.column_stack([np.sqrt(1 - z * z) * np.cos(ph), z, np.sqrt(1 - z * z) * np.sin(ph)])
        k = int(170 * np.clip((t - c_sweep + 0.4) / 1.5, 0, 1))
        qv = S.project(r * pts[:k])
        if k:
            ax.scatter(qv[:, 0], qv[:, 1], s=np.where(qv[:, 2] > 0, 16, 7), color=[mix(GOLD, BLUE, float(m)) for m in (np.arange(k) % 2)], alpha=0.85 * s6 * min(1, r / 0.5), lw=0, zorder=5)
        w1 = 2.1 * max(0.0, tt - 0.2)
        lean = at(t, c_let + 0.1, 1.0)
        tip = lean * (0.75 + 0.35 * math.sin(0.8 * w1))
        v = np.array([math.sin(tip) * math.cos(w1), math.cos(tip), math.sin(tip) * math.sin(w1)])
        base = np.linalg.inv(rot3(0.5, 0.35)) @ np.array([0, 1.0, 0])      # upright on the page at first
        v = lerp(base, v, lean)
        v = v / np.linalg.norm(v)
        e = S.project(np.stack([r * v, -r * v]))
        ax.plot(e[:, 0], e[:, 1], color=WHITE, lw=4.2, alpha=s6, zorder=6, solid_capstyle='round')
        glowdot(ax, e[0, 0], e[0, 1], GOLD, s6, ms=11, r=2, zorder=8 if e[0, 2] >= 0 else 5)
        glowdot(ax, e[1, 0], e[1, 1], BLUE, s6, ms=11, r=2, zorder=8 if e[1, 2] >= 0 else 5)
        lab(ax, cx + 1.75, 7.05, 'gap', s6 * at(t, c_let, 0.5) * (1 - at(t, c_sweep + 0.3, 0.5)), WHITE, 26)
        # the curve: the sphere's area, bin by bin
        if t > c_blind - 0.2:
            qq = np.linspace(0, q, 120)
            glow(ax, Xt(qq), y0 + H * np.sin(qq) ** 2, YELLOW, s6, lw=3.4, zorder=7)
            ax.plot([cx, cx], [y0 + H * math.sin(q) ** 2, cy - r], color=YELLOW, lw=1.8, ls=(0, (4, 4)), alpha=0.7 * s6, zorder=5)
            glowdot(ax, cx, y0 + H * math.sin(q) ** 2, YELLOW, s6, ms=10, r=2, zorder=9)
        lab(ax, 8.0, 8.45, 'room = the square of the gap', s6 * at(t, c_sq - 0.2, 0.6), YELLOW, 26)
    # and it is what we see; then a curve beside it
    c7 = a * at(t, c_does - 0.2, 0.5)
    if c7 > 0:
        qq = np.linspace(0, math.pi, 200)
        glow(ax, Xt(qq), y0 + H * np.sin(qq) ** 2, YELLOW, c7, lw=3.4 + 2.0 * math.sin(math.pi * np.clip((t - c_does + 0.1) / 0.9, 0, 1)), zorder=7)
    if split > 0:
        s = a * split
        n0, n1 = 8.65, 15.15
        run2 = np.clip((t - c_curve - 0.1) / 2.6, 0, 1)
        Xn = lambda v: n0 + (n1 - n0) * v / math.pi
        pile(ax, n0, n1, y0, H, d['curve'], int(len(d['curve']) * run2 ** 1.5), s, CURVE)
        q = np.linspace(0, math.pi, 200)
        glow(ax, Xn(q), y0 + H * np.sin(q) ** 2, YELLOW, s * at(t, c_curve + 1.9, 0.7), lw=3.4, zorder=7)
        curve_badge(ax, 9.15, 7.75, 0.75, s)
        lab(ax, 10.15, 7.75, 'a theorem', s * at(t, c_thm - 0.05, 0.4), GREEN, 28, ha='left')
        lab(ax, 2.35, 7.75, 'if on the circle', s * at(t, c_if - 0.05, 0.4) * (1 - at(t, c_rest - 0.6, 0.35)), WHITE, 24, ha='left')
        lab(ax, 2.35, 7.75, 'the full shape: open', s * at(t, c_rest - 0.2, 0.35), RED, 28, ha='left')
        av, sp = s * at(t, c_avg - 0.1, 0.4), s * at(t, c_spr - 0.1, 0.6)
        mx = Xt(math.pi / 2)
        ax.add_patch(mp.Polygon([(mx, y0 - 0.06), (mx - 0.26, y0 - 0.5), (mx + 0.26, y0 - 0.5)], closed=True, color=GREEN, alpha=av, zorder=8))
        lab(ax, mx, y0 - 0.82, 'average', av, GREEN, 24)
        if sp > 0:
            yy = y0 + 0.75
            for sg in (-1, 1):
                arrow(ax, mx, yy, lerp(mx, Xt(math.pi / 2 + sg * math.pi / 6), sp), yy, sp, BG, lw=3.4, head=24, zorder=9)
            lab(ax, mx, yy + 0.42, 'spread', sp, BG, 26)


# ================================================================================================================== beat 8: the heat

def heat_color(x):
    return mix('#3f7fbf', RED, x) if x > 0.5 else mix('#274b78', '#3f7fbf', 2 * x)


def heat(ax, t, B):
    a = at(t, B.s(8) + 0.15, 0.9) * (1 - at(t, B.s(9) + 0.9, 0.7))
    if a <= 0:
        return
    c_hor, c_touch, c_cold, c_wide, c_heat, c_shape, c_sq = (cue(B, 8, f) for f in ('the two horizons', 'they touch', 'cold', 'The wider', 'the more heat', 'The shape', 'that heat'))
    q = keyed(t, [(B.s(8), TH7), (c_touch - 1.2, TH7), (c_touch + 0.35, 0.05), (c_wide - 0.1, 0.05), (c_heat + 0.6, math.pi / 2), (c_shape - 0.1, math.pi / 2),
                  (c_shape + 1.2, 0.4), (B.e(8) - 0.2, TH7)])
    out = at(t, B.s(9) - 0.1, 1.1)                                       # the dial goes to the middle, for the sky
    R = lerp(2.15, 3.3, out)
    cx, cy = lerp(4.0, CX, out), lerp(4.6, CY, out)
    b = a * (1 - out)
    face(ax, cx, cy, R, a)
    s = math.sin(q)
    x = cx + R * math.cos(q)
    sq = b * at(t, c_wide - 0.3, 0.6)
    gapc = heat_color(s * s)
    if sq > 0 and s > 0.02:
        side = 2 * R * s
        ax.add_patch(mp.Rectangle((x, cy - R * s), side, side, fc=gapc, ec=gapc, lw=2.5, alpha=0.62 * sq, zorder=2.5))
    ax.plot([x, x], [cy - R * s, cy + R * s], color=mix(gapc, WHITE, 0.25), lw=7, alpha=b * at(t, c_hor - 0.2, 0.6), zorder=5, solid_capstyle='round')
    hands(ax, cx, cy, R, q, a)
    nm = b * at(t, c_hor - 0.1, 0.5) * (1 - at(t, c_touch - 0.9, 0.5))
    lab(ax, x - 0.35, cy + R * s + 0.45, 'outer horizon', nm, GOLD, 24)
    lab(ax, x - 0.35, cy - R * s - 0.45, 'inner horizon', nm, BLUE, 24)
    lab(ax, cx + R + 0.35, cy + 0.42, 'cold', b * at(t, c_cold - 0.15, 0.3) * (1 - at(t, c_wide - 0.1, 0.4)), '#6fa8d6', 30, ha='left')
    # the curve, with the square's area marked on it
    g = b * at(t, B.s(8) + 0.7, 0.8)
    x0, x1, y0, H = 9.95, 15.3, 2.2, 4.3
    X = lambda v: x0 + (x1 - x0) * v / math.pi
    if g > 0:
        d = D()
        pile(ax, x0, x1, y0, H, d['note'], len(d['note']), 0.85 * g * at(t, c_shape - 0.2, 0.7), GOLD)
        ax.plot([x0 - 0.1, x1 + 0.1], [y0, y0], color=GREY, lw=2, alpha=g, zorder=4)
        v = np.linspace(0, math.pi, 200)
        glow(ax, X(v), y0 + H * np.sin(v) ** 2, YELLOW, g, lw=3.2, zorder=6)
        ax.plot([X(q)] * 2, [y0, y0 + H * s * s], color=gapc, lw=6, alpha=g, zorder=7, solid_capstyle='butt')
        glowdot(ax, X(q), y0 + H * s * s, gapc, g, ms=13, zorder=9)
        lab(ax, (x0 + x1) / 2, 7.4, 'heat squared', b * at(t, c_sq - 0.2, 0.5), RED, 28)


# =================================================================================================================== beat 9: the sky

def the_sky(ax, t, B, total):
    a = at(t, B.s(9) + 0.5, 1.2)
    if a <= 0:
        return
    c_turn, c_even, c_note, c_open, c_man = (cue(B, 9, f) for f in ('one turn', 'The even', 'Our wave', "and that's", 'One man'))
    end = total - 0.75
    # one turn by twice the hand's angle; then the zoom out and back; then only turning, to come home to the picture of the cut
    w = 2 * TH7

    def motion(t):
        turn = keyed(t, [(c_turn - 0.35, 0.0), (c_turn + 1.5, w)]) if t < c_note - 0.2 else lerp(w, 4 * math.pi, ease(np.clip((t - c_note + 0.2) / (end - c_note + 0.2), 0, 1)))
        return keyed(t, [(c_even - 0.1, 0.0), (c_even + 1.35, math.log(7)), (c_note - 0.1, math.log(7)), (c_note + 1.3, 0.0)]), turn
    if t > end:
        sky(ax)
        return
    # where the brighter stars have just been
    th, ph, m = stars()
    back = np.linspace(0, 0.45, 8)
    path = [motion(t - u) for u in back]
    pick = np.argsort(-m)[:60]
    P = np.array([on_sky(*at_pole(th[pick], ph[pick], z, w_)) for z, w_ in path])          # moments x (x, y, depth) x stars
    move = float(np.abs(P[0, :2] - P[-1, :2]).max())
    if move > 0.02:
        for n in range(len(pick)):
            q = P[:, :2, n]
            if (P[:, 2, n] > 0).all():
                ax.add_collection(LineCollection(np.stack([q[:-1], q[1:]], 1), colors=[(1, 1, 1, 0.45 * a * (1 - x / 8)) for x in range(7)], linewidths=1.8, zorder=2.6))
    zoom, turn = motion(t)
    sky(ax, zoom=zoom, turn=turn, a=a)
    lab(ax, 1.0, 7.2, 'even state:\nzoom', at(t, c_even - 0.1, 0.5) * (1 - at(t, c_note - 0.2, 0.5)), EVEN, 28, ha='left')
    lab(ax, 1.0, 7.2, 'our wave:\nturn', at(t, c_note + 0.1, 0.5) * (1 - at(t, c_man + 0.4, 0.8)), GOLD, 28, ha='left')
    lab(ax, 1.0, 6.2, 'open', at(t, c_open - 0.05, 0.4) * (1 - at(t, c_man + 0.4, 0.8)), RED, 28, ha='left')


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig, 8, 4.5, 9)
    from engine import TAIL
    bend(ax, t, B)
    stepping(ax, t, B)
    even_state(ax, t, B)
    clocks(ax, t, B)
    crowd(ax, t, B)
    heat(ax, t, B)
    the_sky(ax, t, B, B.e(len(BEATS) - 1) + TAIL)
