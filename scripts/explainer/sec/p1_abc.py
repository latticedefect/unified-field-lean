"""Adding scrambles primes: abc, Beal and Fermat as one fact about the plus sign.

Multiplying two numbers joins their primes into one string; adding them (when they share no prime) destroys every one of those
primes and makes new ones. Powers do add up to powers, but by one trick: take a sum and multiply every term by the same number, so
the number you multiplied by is left in all three terms. Beal: every such sum carries that fingerprint. Fermat: with equal exponents
the shared prime divides back out, so there is nothing. abc: the same scrambling measured for every sum. The viewer should come away
knowing WHY the shared prime is there, and what "tilt the line" means.

Claims:
- 8 x 9 = 72 joins the beads 2,2,2 and 3,3; 8 + 9 = 17 has none of them -> computed (`factor`)
- if a, b share no prime, a + b has no prime of either -> classical (`Nat.Coprime`; used in OAI/NumberTheory/Beal/Signatures.lean `conjecture_of_sorted_exclusions`)
- the table of beat 2: every 2^i + 3^j, i <= 13, j <= 8, factored; the gold part of a disc is the share of the number (in logarithms) that
  sits in repeated copies of a prime -> computed (`table`)
- why the third number is not free: a, b and a + b are three lines of one plane and only two can be chosen. This is how the proof of abc is
  built: one polynomial in (x, y) asked to vanish along x, y and x + y at once -> ABC/Rational/Directions.lean `fromDir`,
  ABC/Count/Statement.lean `Strong`, `AuxBound`; what it gains at a prime power p^e is (e - 1)/2 per unit, so a prime that appears once
  gives nothing -> `Strong` (b), ABC/Rational/ProbesDivisor.lean `log_divisor_lb`; the gain beats the size of the sum when
  c > rad(abc) by a fixed share -> ABC/Rational/ProbesMain.lean `gain`; that is refuted by the price -> ABC/Cost/Main.lean `no_transport`
- none of the ten attempts of beat 3 (TRIES) adds up to a power; 5 + 27 = 32, 32 + 49 = 81 and 3 + 125 = 128 (beat 7) share no prime -> computed
- 1 + 8 = 9 times 3^3 is 3^3 + 6^3 = 3^5; 1 + 7 = 8 times 7^3 is 7^3 + 7^4 = 14^3; 1 + 1 = 2 times 2^9 is 2^9 + 8^3 = 4^5 -> computed
- "take any sum": for exponents x, y, z sharing no factor in pairs, a^i b^j c^k with i = -1 mod x, 0 mod yz (and cyclically) turns any
  a + b = c into an x-th plus a y-th equal to a z-th power -> classical (Chinese remainder theorem)
- Beal: a^x + b^y = c^z with x, y, z >= 3 forces a common prime -> Ports/OpenaiErh/OAI/NumberTheory/Beal/Main.lean:31 `conjecture`
- the scan of beat 5: every pair of perfect powers (exponents >= 3, the number 1 included) with sum up to 10^12: 198 sums are again such a
  power and all 198 share a prime -> computed in `prepare`
- Fermat from Beal: a shared prime divides out of a^n + b^n = c^n and leaves a smaller solution -> Vendor/Whole/Dec14/BealBridge/BealBridge.lean:36
  `fermatLastTheorem` (from OAI.NumberTheory.Beal.fermatLastTheorem); the towers of beat 6 are a schematic drawing
- abc, the form used: for every e > 0 only finitely many coprime a + b = c have c > rad(abc)^(1+e)
  -> Ports/OpenaiErh/OAI/NumberTheory/ABC/Main.lean:63 `abc`; in the log-log picture that is the line through the origin of slope 1 + e
- abc in every larger number system you get by adding a root (of any polynomial with fraction coefficients) to the fractions: these are the number fields, each
  of them made by one such root -> classical (primitive element); abc over all of them, one constant for each degree and each e > 0, with the size of the
  system's discriminant allowed for -> Vendor/Whole/Dec25/AlpogeP05Bridge/LogMax.lean:48 `uniformImpl` (proved in Alpöge's project 05). Two of the systems drawn (the square root of two, i, the cube
  root of two) have nothing in common but the fractions -> classical (their degrees over the fractions are 2, 2 and 3, and the first two differ); so a petal is the disc of
  the fractions and a lobe of its own, and two petals meet in the disc only (checked when the module loads) -> schematic drawing
- the cloud: all 15,198,742 coprime sums a < b, 3 <= c <= 10^4; the points above the line: all 1,268 with c < 10^6 -> computed in `prepare`
- the record triple 2 + 3^10 * 109 = 23^5 (Reyssat) -> classical; its place in the picture is computed
- x^3 + y^3 = 1 has only the two rational points (1, 0) and (0, 1) -> classical (Fermat at 3, Mathlib `fermatLastTheoremThree`)
Changed from the last cut: "the sum can't be much bigger than the product of those primes" is replaced by abc's own form (tilt the line
by any amount, finitely many above); the random 16,579-point sample is replaced by every sum up to ten thousand; the list of three Beal
identities is replaced by the trick that makes them and by the exhaustive scan.
Brought up to date 26 December: abc over every number field, as petals round the fractions.
Refined 26 December: timed on the words; opens on the last picture of the section before; the example of abc is drawn large and becomes the
first point of the plane; Fermat's towers fall when the voice says there are none.
"""
import math
from functools import lru_cache
import numpy as np
import matplotlib.patches as mp
from kit import *
from engine import cue as word_at

TITLE = 'Adding scrambles primes'
BEATS = [
    "Multiply two numbers, and their primes simply join up.",
    ("Add the same two numbers, and every one of those primes is gone. Something new appears, with no trace of what went in.", 0.6),
    "You get to choose two of the numbers. Make each one a single prime, repeated as often as you like. But then the third is decided for you, and it comes out as strangers.",
    ("So can two perfect powers, cubes or higher, ever add up to another one? They can, by a cheap trick. Take any sum, and multiply every term by the same number, "
     "picked so that each of them fills up to a perfect power.", 0.5),
    ("But the trick leaves a fingerprint. The prime you multiplied by now sits in all three.", 0.8),
    ("Beal's conjecture says there is no other way. Whenever powers above the square add up to another, all three share a prime.", 0.9),
    ("If the three exponents are equal, you can divide that shared prime straight back out, again and again, until nothing is shared. "
     "And that is forbidden, so there are no solutions at all: Fermat's last theorem.", 0.4),
    "The abc conjecture measures the same scrambling for every sum whose numbers share no prime. Take each prime involved just once, multiply those together, and compare with the sum.",
    ("Here is every such sum up to ten thousand. Nearly all of them fall far below the line where the two are equal. The few above it are freaks, "
     "built mostly from repeated primes.", 0.8),
    ("abc says they stay rare. Tilt the line up by any amount, however small, and only finitely many are ever left above it.", 0.9),
    "All of that is now proved, and abc in every larger number system you get by adding a root to the fractions. And there's another way to see an equation. Divide through by the right-hand side, and every solution becomes a point on a curve.",
]

PC = {2: BLUE, 3: TEAL, 5: PURPLE, 7: PINK}
PALE = '#c4c8d4'


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def factor(n):
    f, p = [], 2
    while p * p <= n:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 1
    return f + ([n] if n > 1 else [])


def bead(ax, x, y, p, r=0.3, a=1.0, c=None, ring=0.0, z=5):
    """A prime as a glossy bead with its number; `ring`: strength of a gold halo."""
    if a <= 0.01:
        return
    c = c or PC.get(p, PALE)
    if ring > 0:
        for k in (3, 2, 1):
            ax.add_patch(mp.Circle((x, y), r * (1 + 0.16 * k), color=GOLD, alpha=0.16 * a * ring, lw=0, zorder=z - 0.2))
    ax.add_patch(mp.Circle((x, y), r, facecolor=c, edgecolor=mix(c, '#000000', 0.35), lw=1.0, alpha=a, zorder=z))
    ax.add_patch(mp.Circle((x - 0.3 * r, y + 0.34 * r), 0.3 * r, color=WHITE, alpha=0.28 * a, lw=0, zorder=z + 0.05))
    if p:
        s = str(p)
        fs = r * (62 if len(s) == 1 else 50 if len(s) == 2 else 38)
        if fs < 19:                                    # too small to read: the colour says which prime it is
            return
        ax.text(x, y - 0.03 * r, s, color=BG, fontsize=fs, ha='center', va='center', alpha=a,
                fontweight='bold', zorder=z + 0.1)


def row_xy(n, cx, cy, r, gap=2.25):
    return [(cx + (k - (n - 1) / 2) * gap * r, cy) for k in range(n)]


def burst(ax, x, y, u, c=WHITE, seed=0, n=26, R=1.9):
    """Particles flying out of a collision, u in [0, 1]."""
    if u <= 0 or u >= 1:
        return
    rng = np.random.default_rng(seed)
    th, sp = rng.uniform(0, 2 * math.pi, n), rng.uniform(0.35, 1.0, n)
    d = R * sp * ease_out(u)
    ax.scatter(x + d * np.cos(th), y + d * np.sin(th), s=34 * (1 - u) + 2, color=c, alpha=0.9 * (1 - u), lw=0, zorder=6)
    ax.add_patch(mp.Circle((x, y), 0.2 + 1.1 * ease_out(u), color=WHITE, alpha=0.30 * (1 - u) ** 2, lw=0, zorder=4))


# ------------------------------------------------------------------------------------------------------------------ data

def radical(N):
    r, s = np.ones(N + 1, dtype=np.int64), np.ones(N + 1, bool)
    for p in range(2, N + 1):
        if s[p]:
            s[2 * p::p] = False
            r[p::p] *= p
    return r


FOG = (0.0, 28.0, 700, 0.0, 9.3, 232)      # the cloud's grid: log rad from, to, bins; log c from, to, bins


def prepare(work):
    path = data_path(work, 'p1_abc.npz')
    if os.path.exists(path):
        return
    # 1. every sum of two perfect powers (exponents >= 3) up to 10^12 that is again one
    N = 10 ** 12
    pw = {1}
    for x in range(3, 41):
        n = 2
        while n ** x <= N:
            pw.add(n ** x)
            n += 1
    P = np.array(sorted(pw), dtype=np.int64)
    pairs, sol = 0, []
    for c in P:
        a = P[P <= c // 2]
        b = c - a
        i = np.minimum(np.searchsorted(P, b), len(P) - 1)
        for x in a[P[i] == b]:
            g = math.gcd(int(x), int(c))
            sol.append((math.log10(int(c)), min(factor(g)) if g > 1 else 0))
    for k, a in enumerate(P):
        pairs += max(0, int(np.searchsorted(P, N - a, side='right')) - k)
    # 2. the cloud: every coprime a + b = c, a < b, 3 <= c <= 10^4
    M = 10 ** 4
    r = radical(10 ** 6)
    lr = np.log(r[:M + 1])
    x0, x1, nx, y0, y1, ny = FOG
    H, tot = np.zeros((ny, nx)), 0
    for c in range(3, M + 1):
        a = np.arange(1, (c + 1) // 2)
        a = a[np.gcd(a, c) == 1]
        tot += len(a)
        H[int((math.log(c) - y0) / (y1 - y0) * ny)] += np.histogram(lr[a] + lr[c - a] + lr[c], bins=nx, range=(x0, x1))[0]
    # 3. every coprime a + b = c < 10^6 with rad(abc) < c
    order = np.argsort(r[1:], kind='stable') + 1
    rs = r[order]
    hits = set()
    for c in range(3, 10 ** 6):
        m = c // r[c]
        if m < 2:
            continue
        a = order[:np.searchsorted(rs, math.isqrt(int(m)), side='right')]
        a = a[a < c]
        b = c - a
        for u, v in zip(*(w[r[a] * r[b] * r[c] < c] for w in (a, b))):
            if math.gcd(int(u), int(v)) == 1:
                hits.add((int(min(u, v)), int(max(u, v)), c, int(r[u] * r[v] * r[c])))
    hits = np.array(sorted(hits, key=lambda h: h[2]), dtype=np.int64)
    np.savez(path, sol=np.array(sol), pairs=pairs, H=H, tot=tot, hits=hits)


@lru_cache(maxsize=1)
def data():
    d = np.load(data_path(workdir(), 'p1_abc.npz'))
    return {k: d[k] for k in d.files}


# ------------------------------------------------------------------------------------------------------- beats 0 and 1

def scene_join(ax, t, B):
    """8 and 9: multiplied, their beads form one string; added, the beads collide, one new bead is left, and none of the old ones fits it."""
    a = at(t, 0.0, 0.3) * (1 - B.q(2, -0.5, 0.5))
    if a <= 0:
        return
    r, y = 0.66, 4.1
    hit = cue(B, 1, 'is gone')                          # the moment of the collision
    join = at(t, cue(B, 0, 'simply join') - 0.5, 1.1) * (1 - at(t, B.s(1) - 0.25, 0.9))
    fly = ease((t - hit + 0.75) / 0.75)
    gone = 1.0 if t > hit else 0.0
    A0, B0 = row_xy(3, 4.0, y, r), row_xy(2, 12.0, y, r)
    J = row_xy(5, 8.0, y, r)
    calm = at(t, cue(B, 0, 'simply join') - 0.5, 0.8) * (1 - at(t, B.s(1) + 0.5, 0.6))
    for k in range(5):
        x, yy = (A0 + B0)[k]
        x = lerp(x, J[k][0], join)
        x = lerp(x, 8.0, fly ** 2)
        bead(ax, x, yy + 0.06 * (1 - calm) * math.sin(7 * t + 1.9 * k), 2 if k < 3 else 3, r, a * (1 - gone), ring=0.8 * join)
    s = 1 - max(join, fly)
    txt(ax, 4.0, 6.2, '8', a * s, size=64, ha='center')
    txt(ax, 12.0, 6.2, '9', a * s, size=64, ha='center')
    plus = 1 - at(t, B.s(0) + 0.1, 0.5) if t < B.s(1) - 0.3 else at(t, B.s(1) + 0.05, 0.5)
    ax.text(8.0, 4.1, '×', fontsize=74, color=GREY, ha='center', va='center', alpha=a * s * (1 - plus), rotation=45 * plus)
    ax.text(8.0, 4.1, '+', fontsize=74, color=YELLOW, ha='center', va='center', alpha=a * s * plus)
    txt(ax, 8.0, 6.2, '72', a * join, size=64, ha='center')
    if gone:
        burst(ax, 8.0, y, (t - hit) / 1.3, seed=3, R=4.2, n=80)
        p = ease((t - hit) / 0.5)
        fit = cue(B, 1, 'with no trace') - 0.3
        up = at(t, fit - 0.3, 0.8)
        yy = lerp(y, 5.0, up)
        bead(ax, 8.0, yy, 17, 0.35 + 0.6 * p, a * p)
        txt(ax, 8.0, lerp(6.2, 7.0, up), '17', a * p, size=64, ha='center')
        for k in range(5):                              # each old bead comes back, is tried against the new one, and drops
            q = (t - fit - 0.30 * k) / 1.4
            if 0 < q < 1:
                x = J[k][0]
                h = 2.0 + 1.35 * math.sin(math.pi * min(1, q * 1.25)) - 3.0 * max(0, q - 0.8)
                bead(ax, lerp(x, 8.0 + 0.45 * (x - 8.0), math.sin(math.pi * q)), h, 2 if k < 3 else 3, 0.42, a * (1 - q ** 4))


# --------------------------------------------------------------------------------------------------------------- beat 2

GI, GJ = 13, 8                                            # the table: 2^1 .. 2^13 across, 3^1 .. 3^8 up


@lru_cache(maxsize=1)
def table():
    """For every 2^i + 3^j: its primes, and the share of its size that sits in repeated copies."""
    T = {}
    for i in range(1, GI + 1):
        for j in range(1, GJ + 1):
            f = factor(2 ** i + 3 ** j)
            T[i, j] = (f, sum(math.log(p) * (1 - 1 / f.count(p)) for p in f) / sum(math.log(p) for p in f))
    return T


PATH = [(3, 2), (8, 3), (4, 5), (10, 4), (7, 7), (5, 6), (7, 3)]       # the last two are added up: 761, and 155 = 5 x 31


def scene_strangers(ax, t, B):
    """Choose a column (a power of two) and a row (a power of three): the sum has no freedom left. Every cell is computed."""
    a = B.win(2, 2, 0.6)
    if a <= 0:
        return
    x0, y0, dx, dy = 1.75, 1.90, 0.66, 0.78
    X, Y = (lambda i: x0 + dx * (i - 1)), (lambda j: y0 + dy * (j - 1))
    T = table()
    third, out_ = cue(B, 2, 'But then') - 0.1, cue(B, 2, 'it comes out') - 0.3
    first = cue(B, 2, 'choose') - 0.3
    beats = [first + (third - 0.5 - first) * n / 5 for n in range(6)] + [out_]
    fill = min(1.0, max(0.0, (t - out_) / (B.e(2) - 0.6 - out_)))          # the third number, revealed in every cell
    on = a * at(t, beats[0] - 0.2)
    txt(ax, X(7), y0 - 1.0, 'a power of two', a * B.q(2, 0.2, 0.6), size=24, color=BLUE, ha='center')
    ax.text(x0 - 0.75, Y(4.5), 'a power of three', color=TEAL, fontsize=24, rotation=90, ha='center', va='center', alpha=a * B.q(2, 0.4, 0.6))
    for (i, j), (f, rep_) in T.items():
        ax.add_patch(mp.Circle((X(i), Y(j)), 0.07, color=DIM, alpha=0.8 * a * B.q(2, 0.0, 0.6), lw=0))
        u = ease(2.2 * fill - 1.2 * (i + j) / (GI + GJ))
        if u > 0:
            ax.add_patch(mp.Circle((X(i), Y(j)), 0.265 * u, color='#6d7382', alpha=a * u, lw=0, zorder=3))
            if rep_ > 0:                                    # repeated primes fill the disc from the middle, in gold
                ax.add_patch(mp.Circle((X(i), Y(j)), 0.265 * u * math.sqrt(rep_), color=GOLD, alpha=a * u, lw=0, zorder=4))
    txt(ax, X(7), 8.2, 'gold: primes that repeat in the sum', a * at(t, out_ + 0.6), size=24, color=GOLD, ha='center')
    # the chosen pair, moving over the table
    k = max([0] + [n for n, b in enumerate(beats) if t >= b])
    p0, p1 = PATH[max(0, k - 1)], PATH[k]
    m = at(t, beats[k], 0.6) if k else 1.0
    fi, fj = lerp(p0[0], p1[0], m), lerp(p0[1], p1[1], m)
    cx, cy = X(fi), Y(fj)
    ax.plot([cx, cx], [y0 - 0.45, cy], color=BLUE, lw=3, alpha=0.9 * on, zorder=2)
    ax.plot([x0 - 0.45, cx], [cy, cy], color=TEAL, lw=3, alpha=0.9 * on, zorder=2)
    ax.add_patch(mp.Circle((cx, cy), 0.36, fill=False, ec=YELLOW, lw=3.4, alpha=on, zorder=6))
    xr = 12.95
    for v, y, p, c in ((fi, 7.35, 2, BLUE), (fj, 5.35, 3, TEAL)):          # the two piles, a bead more or a bead less as the choice moves
        n = max(1, int(math.ceil(v - 1e-6)))
        r = min(0.40, 4.3 / (2.2 * n))
        for q, (bx, by) in enumerate(row_xy(n, xr, y, r, 2.2)):
            bead(ax, bx, by, p, r, on * min(1.0, v - q))
        txt(ax, xr, y - 0.78, rf'${p}^{{{int(round(v))}}}$', on, size=34, color=c, ha='center', slide=0)
    txt(ax, 10.35, 5.35, '+', on, size=40, color=GREY, ha='center', slide=0)
    txt(ax, 10.35, 2.75, '=', on, size=40, color=GREY, ha='center', slide=0)
    wait = on * (1 - at(t, third + 0.3, 0.4))
    ax.add_patch(mp.Circle((xr, 2.75), 0.62 + 0.05 * math.sin(6 * t), fill=False, ec=GREY, lw=2, ls=(0, (4, 4)), alpha=wait))
    txt(ax, xr, 2.75, '?', wait, size=44, color=GREY, ha='center', slide=0)
    t0 = third + 0.5 if k < 6 else out_ + 0.6
    if t > third + 0.3:
        out = on * at(t, t0, 0.35)
        burst(ax, xr, 2.75, (t - t0) / 1.0, seed=k, R=2.0, n=30)
        f = T[PATH[5] if k < 6 else p1][0]
        for (bx, by), p in zip(row_xy(len(f), xr, 2.75, 0.66), f):
            bead(ax, bx, by, p, 0.66, out, c=PALE)


# ------------------------------------------------------------------------------------------------------ beats 3, 4 (and 6)

def blocks(base, e, cx, y0, r):
    """Bead places of base^e as e equal columns: [(x, y, prime)], each column the primes of the base, bottom up."""
    f = factor(base)
    out = []
    for c in range(e):
        for j, p in enumerate(f):
            out.append((cx + (c - (e - 1) / 2) * 2.55 * r, y0 + j * 2.2 * r, p))
    return out


# (terms, multiplier prime and exponent, powers)
TRICKS = [((1, 8, 9), (3, 3), ((3, 3), (6, 3), (3, 5))), ((1, 7, 8), (7, 3), ((7, 3), (7, 4), (14, 3))),
          ((1, 1, 2), (2, 9), ((2, 9), (8, 3), (4, 5)))]


@lru_cache(maxsize=None)
def trick_moves(i, cxs, y, r):
    """For each term: its own beads [(start, end, prime, new)], matching beads of the term and of the multiplier to places in the blocks."""
    terms, (q, m), pows = TRICKS[i]
    res = []
    for n, (b, e), cx in zip(terms, pows, cxs):
        places = blocks(b, e, cx, y, r)
        old = factor(n)
        start = row_xy(max(1, len(old)), cx, y, r)
        used, mv = set(), []
        for p in sorted(set(old)):                       # the beads of the term keep their order from left to right, so none crosses another
            ks = [k for k in reversed(range(len(places))) if places[k][2] == p][:old.count(p)]
            used.update(ks)
            for st, k in zip([q for q, x in zip(start, old) if x == p], sorted(ks, key=lambda k: places[k][:2])):
                mv.append((st, places[k][:2], p, False))
        rest = [places[k] for k in range(len(places)) if k not in used]
        top = row_xy(len(rest), cx, y + 1.35 if len(rest) < 7 else y + 1.35, min(r, 1.7 / len(rest)))
        for st, (x, yy, p) in zip(top, rest):
            mv.append((st, (x, yy), p, True))
        res.append(mv)
    return res


TRIES = [((2, 3), (3, 3)), ((3, 3), (2, 6)), ((5, 3), (2, 4)), ((3, 4), (2, 5)), ((2, 7), (3, 3)), ((6, 3), (5, 3)), ((7, 3), (2, 3)), ((4, 3), (3, 4)),
         ((2, 8), (5, 3)), ((3, 5), (2, 4))]    # sums of two powers, none a power


def power_label(b, e):
    return rf'${b}^{{{e}}}$'


def trick_row(ax, i, y, r, cxs, a, fall, form, ring, size=40, ly=1.0, gold=0.0):
    """One trick: fall 0..1 the multiplier drops in; form 0..1 the beads regroup into columns; ring: the shared prime glows."""
    terms, (q, m), pows = TRICKS[i]
    mv = trick_moves(i, cxs, y, r)
    falls = fall if isinstance(fall, (list, tuple)) else (fall,) * 3
    for g, cx in enumerate(cxs):
        fall = falls[g]
        for st, en, p, new in mv[g]:
            f = fall if new else 1.0
            y0 = st[1] + (2.4 * (1 - ease(f)) if new else 0)
            x, yy = lerp(st[0], en[0], form), lerp(y0, en[1], form)
            bead(ax, x, yy, p, r, a * (ease(2 * f) if new else 1), c=GOLD if new else mix(PC.get(p, PALE), GOLD, gold if p == q else 0), ring=ring if p == q else 0)
        if terms[g] == 1:                                                  # the number one has no beads
            ax.add_patch(mp.Circle((cx, y), r, fill=False, ec=DIM, lw=1.5, ls=(0, (3, 3)), alpha=a * (1 - ease(2 * fall))))
        h = y - ly
        txt(ax, cx, h, str(terms[g]), a * (1 - ease(2 * form)), size=size, ha='center')
        txt(ax, cx + 0.45, h, rf'$\times\,{q}^{{{m}}}$', a * ease(2 * fall) * (1 - ease(2 * form)), size=size * 0.8, color=GOLD, ha='left')
        txt(ax, cx, h, power_label(*pows[g]), a * ease(2 * form - 1), size=size * 1.1, ha='center')
    for x, s in ((0.5 * (cxs[0] + cxs[1]), '+'), (0.5 * (cxs[1] + cxs[2]), '=')):
        txt(ax, x, y - ly, s, a, size=size * 0.9, color=GREY, ha='center')


def scene_trick(ax, t, B):
    a = B.win(3, 4, 0.6)
    if a <= 0:
        return
    take = cue(B, 3, 'Take any') - 0.2
    m0, m1 = cue(B, 3, 'multiply every'), cue(B, 3, 'picked so')                 # term after term, then all three regroup
    fall, form = [at(t, m0 + (m1 - 0.9 - m0) * g / 2, 1.1) for g in range(3)], at(t, m1 + 0.2, B.e(3) - 0.5 - m1)
    up = at(t, B.s(4) + 0.2, 1.1)
    mark, all3 = cue(B, 4, 'fingerprint') - 0.1, cue(B, 4, 'now sits') - 0.1
    more = [at(t, cue(B, 4, 'The prime') - 0.2 + 0.45 * k, 0.8) for k in range(2)]
    ring = at(t, mark, 0.6) * (0.75 + 0.25 * math.sin(5.0 * (t - mark)))
    y = lerp(4.6, 6.95, up)
    trick_row(ax, 0, y, lerp(0.40, 0.29, up), (3.0, 7.4, lerp(12.4, 11.9, up)), a * at(t, take, 0.7), fall, form, ring, size=lerp(48, 34, up), ly=lerp(1.35, 0.85, up),
              gold=at(t, mark, 0.6))
    qa = a * (1 - at(t, take - 0.5, 0.5))
    if qa > 0:                                                             # the question first: attempts that never close
        w = 0.62
        k = int((t - B.s(3)) / w)
        (b1, e1), (b2, e2) = TRIES[k % len(TRIES)]
        u = (t - B.s(3)) / w - k
        for (b, e), cx in (((b1, e1), 3.4), ((b2, e2), 7.4)):
            r = min(0.36, 3.5 / (2.55 * e))
            for x, y1, p in blocks(b, e, cx, 4.8, r):
                bead(ax, x, y1, p, r, qa * min(1, 5 * u))
            txt(ax, cx, 3.4, power_label(b, e), qa, size=50, ha='center', slide=0)
        for x, s_ in ((5.4, '+'), (9.6, '=')):
            txt(ax, x, 3.4, s_, qa, size=40, color=GREY, ha='center', slide=0)
        f = factor(b1 ** e1 + b2 ** e2)
        for (x, y1), p in zip(row_xy(len(f), 12.4, 4.8, 0.50), f):
            bead(ax, x, y1, p, 0.50, qa * min(1, max(0, 5 * u - 1.2)), c=PALE)
        txt(ax, 12.4, 3.4, 'a power?', qa, size=38, color=YELLOW, ha='center', slide=0)
    trick_row(ax, 1, 4.35, 0.27, (3.0, 7.4, 11.9), a * more[0], 1, 1, ring, size=34, ly=0.85, gold=1)
    trick_row(ax, 2, 1.85, 0.205, (3.05, 7.4, 11.9), a * more[1], 1, 1, ring, size=30, ly=0.72, gold=1)
    for k, (yy, q) in enumerate(((6.95, 3), (4.35, 7), (1.85, 2))):
        u = a * at(t, all3 + 0.15 * k, 0.5) * (more[k - 1] if k else 1)
        txt(ax, 14.6, yy + 0.35, 'shared', u, size=22, color=GOLD, ha='center')
        txt(ax, 14.6, yy - 0.30, str(q), u, size=44, color=GOLD, ha='center')


# --------------------------------------------------------------------------------------------------------------- beat 5

def scene_scan(ax, t, B):
    a = B.win(5, 5, 0.6)
    if a <= 0:
        return
    d = data()
    sol = d['sol']
    X = lambda l: 2.6 + (l - 0.8) * (12.4 / 11.3)
    Y = lambda p: 2.95 + (math.log(p) - math.log(2)) * 0.82
    L = B.e(5) - B.s(5)
    front = 0.8 + 11.4 * min(1.0, max(0.0, (B.u(5) - 0.5) / (L - 1.3)))
    y0 = 1.55
    ax.add_patch(mp.FancyBboxPatch((2.3, y0 - 0.42), 12.9, 0.84, boxstyle='round,pad=0.02,rounding_size=0.14', fc='#231419', ec=RED, lw=1.6, alpha=0.85 * a))
    txt(ax, 2.1, y0, 'none', a, size=22, color=RED, ha='right')
    for p in (2, 3, 5, 7, 13, 61, 631):
        ax.plot([2.5, 15.2], [Y(p)] * 2, color=DIM, lw=0.7, alpha=0.45 * a, zorder=1)
        if p not in (3, 7):
            txt(ax, 2.1, Y(p), str(p), a, size=22, color=GOLD, ha='right')
    txt(ax, 0.6, 8.35, 'the prime all three share', a, size=24, color=GOLD)
    for l, p in sol:
        if l > front:
            continue
        u = min(1.0, (front - l) / 0.25)
        x, y = X(l), Y(p) if p else y0
        ax.plot([x], [y], 'o', ms=11 + 12 * (1 - u), color=GOLD, mec='none', alpha=a * (0.35 + 0.5 * u), zorder=4)
    fx = X(min(front, 12.0))
    glow(ax, [fx, fx], [y0 - 0.4, 7.85], YELLOW, a=0.8 * a * (1 - B.q(5, L - 0.8, 0.6)), lw=1.6)
    seen = int((sol[:, 0] <= front).sum())
    bare = int(((sol[:, 0] <= front) & (sol[:, 1] == 0)).sum())
    txt(ax, 15.2, 8.35, f'{seen} sums of powers', a, size=24, color=WHITE, ha='right')
    txt(ax, 8.75, y0, f'{bare}', a, size=34, color=RED, ha='center')
    txt(ax, 8.6, 0.78, 'size of the sum, up to a million million', a, size=22, color=GREY, ha='center')


# --------------------------------------------------------------------------------------------------------------- beat 6

def scene_fermat(ax, t, B):
    """Three towers of n = 3 equal columns; the shared beads at their feet drop away from all of them alike (schematic)."""
    a = B.win(6, 6, 0.6)
    if a <= 0:
        return
    r, y0, dy = 0.31, 2.75, 0.68
    heights = (2, 3, 4)                                                    # own beads of a, b, c above the shared rows
    d0 = [cue(B, 6, 'straight back') - 0.4, cue(B, 6, 'again and') - 0.1, cue(B, 6, 'until nothing') - 0.1]
    drops = [at(t, x, 0.9) for x in d0]
    ban, none = cue(B, 6, 'And that is') - 0.1, cue(B, 6, 'there are no') - 0.1
    gone = sum(drops)
    off = min(1.0, max(0.0, (t - none) / 1.5))                             # there are none: the towers come apart
    rng = np.random.default_rng(6)
    for g, (cx, h) in enumerate(zip((3.0, 7.7, 12.6), heights)):
        for c in range(3):
            x = cx + (c - 1) * 2.6 * r
            for k in range(3):                                             # shared rows
                y = y0 + (k - sum(drops[:k])) * dy
                f = drops[k]
                bead(ax, x, y - 0.75 * f, 0, r * (1 - 0.35 * f), a * (1 - f) ** 1.5, c=GOLD, ring=(1 - f) * (0.8 + 0.2 * math.sin(4 * t)))
            for k in range(h):
                vx, vy, lag = rng.uniform(-3.0, 3.0), rng.uniform(1.0, 4.0), 0.25 * rng.random()
                q = max(0.0, off - lag) / (1 - lag)
                bead(ax, x + vx * q, y0 + (3 - gone + k) * dy + vy * q - 7.5 * q * q, 0, r, a * (1 - q) ** 0.7, c=(BLUE, TEAL, PURPLE)[g])
        txt(ax, cx, 1.35, (r'$a^{\,n}$', r'$b^{\,n}$', r'$c^{\,n}$')[g], a * (1 - 0.6 * off), size=50, ha='center', va='baseline')
    for x, s in ((5.35, '+'), (10.15, '=')):
        txt(ax, x, 1.35, s, a * (1 - 0.6 * off), size=42, color=GREY, ha='center', va='baseline')
    e = at(t, ban, 0.8)
    if e > 0:
        ax.add_patch(mp.Rectangle((8.0 - 6.5 * e, y0 - 0.60), 13.0 * e, 0.06, color=RED, alpha=a * e))
        txt(ax, 8.0, 7.6, 'nothing shared: Beal forbids it', a * e * (1 - at(t, none, 0.4)), size=32, color=RED, ha='center')
    txt(ax, 8.0, 7.6, 'the shared prime comes out of all three alike', a * at(t, d0[0], 0.8) * (1 - at(t, ban - 0.4, 0.5)), size=28, color=GOLD, ha='center')
    txt(ax, 8.0, 7.6, 'no solutions', a * at(t, none + 0.4), size=40, color=RED, ha='center')
    last = at(t, cue(B, 6, "Fermat's") - 0.2, 0.8)
    txt(ax, 8.0, 4.6, "Fermat's last theorem", a * last, size=48, color=YELLOW, ha='center')
    txt(ax, 15.4, 0.95, 'schematic', a * (1 - last), size=20, color=GREY, ha='right')


# ------------------------------------------------------------------------------------------------------------ beats 7-9

LABELS = {(3, 125): (r'$3+5^3=2^7$', -0.35, 0.75, 'right'), (1, 8): (r'$1+2^3=3^2$', -0.25, 0.85, 'center'),
          (1, 2400): (r'$1+2^5{\cdot}3{\cdot}5^2=7^4$', -0.6, 0.6, 'right')}


@lru_cache(maxsize=1)
def fog_image():
    H = data()['H']
    v = np.log1p(H) / math.log1p(H.max())
    c0, c1 = rgb('#1d3f66'), rgb('#9fe3f5')
    img = np.zeros(H.shape + (4,))
    img[..., :3] = c0 + (c1 - c0) * v[..., None]
    img[..., 3] = np.where(H > 0, 0.25 + 0.75 * v ** 0.8, 0)
    return img


@lru_cache(maxsize=1)
def H_cum():
    H = data()['H'].sum(axis=1)
    return np.concatenate([[0], np.cumsum(H)]) * float(data()['tot']) / H.sum()


def H_upto(lc):
    """How many of the sums lie below the height lc (log of the sum)."""
    y0, y1, ny = FOG[3:]
    return np.interp(lc, np.linspace(y0, y1, ny + 1), H_cum())


def scene_abc(ax, t, B):
    a = B.win(7, 9, 0.6)
    if a <= 0:
        return
    d = data()
    # the view of the plane (log of the primes' product, log of the sum): scale and origin
    few, comp, tilt = cue(B, 8, 'The few') - 0.2, cue(B, 7, 'and compare') - 0.1, cue(B, 9, 'Tilt') - 0.1
    s, ox, oy = keyed(t, [(few, (0.52, 1.35, 1.45)), (few + 1.8, (0.68, 1.35, 1.45)), (B.s(9), (0.72, 1.35, 1.45)), (B.s(9) + 1.6, (0.42, 1.35, 1.45))])
    X, Y = (lambda x: ox + s * x), (lambda y: oy + s * y)
    aa = a * at(t, comp, 0.8)
    ax.plot([ox, 15.5], [oy, oy], color=DIM, lw=1.6, alpha=aa)
    ax.plot([ox, ox], [oy, 8.2], color=DIM, lw=1.6, alpha=aa)
    txt(ax, 15.4, oy - 0.45, 'each prime once, multiplied together', aa, size=23, color=GREY, ha='right')
    ax.text(ox - 0.42, 7.4, 'the sum', fontsize=23, color=GREY, alpha=aa, rotation=90, ha='center', va='center')

    eps = 0.0
    if B.on(9):
        eps = 0.42 * ease((t - tilt) / (B.e(9) - 0.2 - tilt))
    # the line sum = product^(1 + eps)
    top = (8.15 - oy) / s
    xe = min(top / (1 + eps), (15.4 - ox) / s)
    la = a * at(t, comp + 0.9, 1.1)
    if eps > 0:
        ax.plot([ox, X(min(top, 27))], [oy, Y(min(top, 27))], color=YELLOW, lw=1.6, ls=(0, (6, 5)), alpha=0.55 * a)
        ax.fill([ox, X(top), X(xe)], [oy, Y(top), Y(xe * (1 + eps))], color=YELLOW, alpha=0.10 * a, lw=0)
    glow(ax, *partial([ox, X(xe)], [oy, Y(xe * (1 + eps))], la if la < 1 else 1), YELLOW, a=min(1, la * 1.5), lw=2.6)

    # beat 7: 3 + 125 = 128, its beads, and its two measurements, which become its place in the plane
    b7 = a * (1 - B.q(8, -0.2, 0.7))
    lx, ly = math.log(30), math.log(128)
    if b7 > 0:
        once, prod = cue(B, 7, 'just once') - 0.4, cue(B, 7, 'multiply those') - 0.1
        fly = at(t, comp + 0.1, 1.1)
        up = b7 * (1 - at(t, comp, 0.7))
        R = 0.44
        t1 = cue(B, 7, 'the same scrambling') - 0.1
        t2 = cue(B, 7, 'whose numbers') - 0.1
        for (n1, n2, n3), u0, u1 in (((5, 27, 32), B.s(7) + 0.1, t1), ((32, 49, 81), t1, t2)):       # two other sums go by first
            u = up * at(t, u0, 0.35) * (1 - at(t, u1 - 0.3, 0.3))
            for n, cx in ((n1, 2.9 if n1 == 32 else 1.9), (n2, 7.0 if n1 == 32 else 5.3), (n3, 11.5)):
                txt(ax, cx, 7.1, str(n), u, size=58, ha='center')
                for x, y in row_xy(len(factor(n)), cx, 5.55, R, 2.2):
                    bead(ax, x, y, factor(n)[0], R, u)
            txt(ax, 5.05 if n1 == 32 else 3.6, 7.1, '+', u, size=50, color=GREY, ha='center')
            txt(ax, 8.8, 7.1, '=', u, size=50, color=GREY, ha='center')
        for g, (n, cx) in enumerate(((3, 1.9), (125, 5.3), (128, 11.5))):
            app = at(t, t2 + 0.25 * g, 0.5)
            f = factor(n)
            for k, (x, y) in enumerate(row_xy(len(f), cx, 5.55, R, 2.2)):
                wave_ = 0.10 * math.sin(3 * t - 0.8 * k - g) * (1 - at(t, once, 0.5))
                bead(ax, x, y + 0.4 * (1 - app) + wave_, f[k], R, up * app * (1 if k == 0 else 1 - 0.75 * at(t, once, 0.7)))
            if n != 128:
                txt(ax, cx, 7.1, str(n), up * app, size=58, ha='center')
            else:                                                          # the sum goes to its height
                txt(ax, lerp(cx, ox + 0.65, fly), lerp(7.1, Y(ly) + 0.38, fly), '128', b7 * app, size=lerp(58, 28, fly), ha='center', slide=0)
            if g:
                txt(ax, (3.1, 7.55)[g - 1], 7.1, '+='[g - 1], up * app, size=50, color=GREY, ha='center')
        dn = at(t, once + 0.2, 1.1)
        for (n, cx), tx, p in zip(((3, 1.9), (125, 5.3), (128, 11.5)), (5.2, 6.6, 8.0), (3, 5, 2)):
            x0 = row_xy(len(factor(n)), cx, 5.55, R, 2.2)[0][0]
            if dn > 0:
                tx = tx + 0.24 * (tx - 6.6) * -at(t, prod, 0.6)
                bead(ax, lerp(x0, tx, dn), lerp(5.55, 3.1, dn), p, 0.55, up * min(1, 3 * dn))
        pr = at(t, prod + 0.2, 0.6)
        txt(ax, 9.1, 3.1, '=', up * pr, size=50, color=GREY, ha='center')
        txt(ax, lerp(10.4, X(lx), fly), lerp(3.1, oy - 0.45, fly), '30', b7 * pr, size=lerp(58, 28, fly), ha='center', slide=0)
        m = at(t, comp + 1.0, 0.8)
        ax.plot([X(lx)] * 2, [oy, lerp(oy, Y(ly), m)], color=GREY, lw=1.8, ls=(0, (4, 4)), alpha=b7 * min(1, 3 * m))
        ax.plot([ox, lerp(ox, X(lx), m)], [Y(ly)] * 2, color=GREY, lw=1.8, ls=(0, (4, 4)), alpha=b7 * min(1, 3 * m))
        glowdot(ax, X(lx), Y(ly), RED, b7 * ease(2 * m - 1), ms=14 + 14 * (1 - m))
    eq_ = at(t, comp + 1.4) * (1 - at(t, few, 0.6))
    txt(ax, X(9.6) + 0.45, Y(9.0), 'equal', a * eq_, size=26, color=YELLOW)

    # beat 8: every sum, growing with its size; then beat 9 fades it to a hint
    if B.on(8):
        far = cue(B, 8, 'far below')
        grow = at(t, B.s(8) + 0.1, far + 1.9 - B.s(8))
        x0, x1, nx, y0, y1, ny = FOG
        img = fog_image()
        n = max(1, int(ny * grow ** 0.7))
        fa = a * (1 - 0.35 * at(t, few, 0.8)) * (1 - 0.5 * B.q(9, 0.2, 1.2))
        ax.imshow(img[:n], extent=(X(x0), X(x1), Y(y0), Y(y0 + (y1 - y0) * n / ny)), origin='lower', aspect='auto', alpha=fa, zorder=2,
                  interpolation='bilinear')
        h = d['hits']
        lc, lrad = np.log(h[:, 2]), np.log(h[:, 3])
        lim = lerp(math.log(10 ** 4), math.log(10 ** 6), B.q(9, 0.3, 1.6))
        show = (lc <= (y0 + (y1 - y0) * n / ny)) if not B.on(9) else (lc <= lim)
        up = lc > (1 + eps) * lrad + 1e-9
        xx, yy = X(lrad), Y(lc)
        for sel, c, al, sz in ((show & up, RED, 0.95, 26), (show & ~up, BLUE, 0.35, 12)):
            ax.scatter(xx[sel], yy[sel], s=sz, color=c, alpha=al * a, lw=0, zorder=5)
        rec = (math.log(2 * 3 * 109 * 23), math.log(23 ** 5))              # 2 + 3^10 * 109 = 23^5
        ra = a * B.q(9, 1.6, 0.8)
        if ra > 0:
            glowdot(ax, X(rec[0]), Y(rec[1]), RED, ra, ms=11 + 2 * math.sin(4 * t))
            txt(ax, X(rec[0]) - 0.35, Y(rec[1]) + 0.1, r'$2+3^{10}{\cdot}109=23^5$', ra, size=24, ha='right')
            txt(ax, X(rec[0]) - 0.35, Y(rec[1]) - 0.42, 'the steepest known', ra, size=22, color=GREY, ha='right')
        t8 = cue(B, 8, 'built mostly') - 0.4
        for n8, ((u, v), (s_, dx, dy, ha)) in enumerate(LABELS.items()):
            c = u + v
            la8 = a * at(t, t8 + 0.55 * n8, 0.5) * (1 - B.q(9, 0.0, 0.8))
            k = int(np.nonzero((h[:, 0] == u) & (h[:, 1] == v))[0][0]) if u + v < 10 ** 4 else None
            if k is None or la8 <= 0:
                continue
            px, py = xx[k], yy[k]
            ax.plot([px, px + dx], [py, py + dy], color=GREY, lw=1.4, alpha=la8)
            q8 = (t - t8 - 0.55 * n8) / 0.9
            if 0 < q8 < 1:
                ax.add_patch(mp.Circle((px, py), 0.1 + 0.6 * q8, fill=False, ec=RED, lw=3 * (1 - q8), alpha=1 - q8, zorder=6))
            txt(ax, px + dx - (0.08 if ha == 'right' else 0), py + dy + (0.2 if ha == 'center' else 0), s_, la8, size=26, ha=ha)
        fb = a * at(t, cue(B, 8, 'every such') - 0.1) * (1 - at(t, few, 0.6))
        n8 = int(H_upto(lerp(y0, y1, grow ** 0.7)))
        txt(ax, 12.2, 7.6, f'{n8:,} sums', fb * ease(n8 / 100), size=36, color=BLUE, ha='center')
        txt(ax, 12.2, 6.95, 'no shared prime', fb * ease(n8 / 100), size=26, color=BLUE, ha='center')
        if B.on(9):
            cnt = int((show & up).sum())
            ca = a * B.q(9, 0.5, 0.7)
            txt(ax, 15.2, 4.9, f'{cnt:,}', ca, size=64, color=RED, ha='right')
            txt(ax, 15.2, 3.95, 'above the line, among', ca, size=24, color=GREY, ha='right')
            txt(ax, 15.2, 3.45, 'sums up to a million', ca, size=24, color=GREY, ha='right')


# -------------------------------------------------------------------------------------------------------------- beat 10

FR = 1.15                                                   # the disc of the fractions


def petal(q=1.0, n=361):
    """The outline of one larger system along the x axis, a share q grown: the disc of the fractions together with a lobe (an ellipse, 1.45 from the centre)."""
    an = np.linspace(-math.pi, math.pi, n)
    a, b, c = lerp(0.60, 2.35, q), lerp(0.90, 1.05, q), lerp(0.0, 1.45, q)
    A, H, C = (np.cos(an) / a) ** 2 + (np.sin(an) / b) ** 2, -c * np.cos(an) / a ** 2, (c / a) ** 2 - 1
    r = np.maximum(FR, (-H + np.sqrt(np.maximum(0.0, H * H - A * C))) / A)
    return r * np.cos(an), r * np.sin(an)


_r = np.hypot(*petal())[:-1]                                # one radius for each degree: two petals a third of a turn apart share the disc, and no more
assert np.minimum(_r, np.roll(_r, 120)).max() <= FR + 1e-9 and _r.min() >= FR - 1e-9


def scene_curve(ax, t, B):
    a = B.a(10, 0.8)
    if a <= 0:
        return
    see, div, pt = cue(B, 10, 'another way') - 0.3, cue(B, 10, 'Divide') - 0.1, cue(B, 10, 'becomes') - 0.2
    big = cue(B, 10, 'and abc in') - 0.1
    pet = [cue(B, 10, w) - 0.1 for w in ('larger', 'you get', 'adding a')]
    out_ = 1 - at(t, see - 0.4, 0.5)
    mv = at(t, big, 0.9)
    disc = mv * out_
    if disc > 0:                                                 # the fractions, and larger systems that hold them, one for each root added
        th = np.linspace(0, 2 * math.pi, 121)
        for k, (an, root, col) in enumerate(((90, r'$\sqrt{2}$', BLUE), (210, r'$i$', TEAL), (330, r'$\sqrt[3]{2}$', PURPLE))):
            q = at(t, pet[k], 0.8)
            c, s = math.cos(math.radians(an)), math.sin(math.radians(an))
            u, v = petal(q)
            X, Y = 8 + u * c - v * s, 3.95 + u * s + v * c
            ax.fill(X, Y, color=col, alpha=0.16 * q * out_, lw=0, zorder=1)
            glow(ax, X, Y, col, 0.8 * q * out_, lw=2.6, r=2, zorder=2)
            lx, ly = 8 + 2.55 * c * q, 3.95 + 2.55 * s * q
            txt(ax, lx, ly, root, q * out_, size=40, ha='center', zorder=5)
            p = at(t, pet[k] + 0.7, 0.4) * out_
            tx, ty = 8 + 4.35 * c, 3.95 + 4.35 * s - (0.0 if k else 0.25)
            if k == 0:
                tx, ty = 9.9, 6.9
            ax.plot(*partial([tx - 0.27, tx - 0.06, tx + 0.33], [ty, ty - 0.21, ty + 0.27], p), color=GREEN, lw=6, alpha=p, solid_capstyle='round', solid_joinstyle='round')
        ax.fill(8 + 1.15 * np.cos(th), 3.95 + 1.15 * np.sin(th), color=mix(BG, GOLD, 0.30), alpha=disc, lw=0, zorder=3)
        ax.plot(8 + 1.15 * np.cos(th), 3.95 + 1.15 * np.sin(th), color=GOLD, lw=2.6, alpha=disc, zorder=3.1)
        txt(ax, 8.0, 3.45, 'the fractions', disc, size=22, color=GOLD, ha='center', zorder=6)
        txt(ax, 15.3, 0.95, 'schematic', disc, size=20, color=GREY, ha='right')
    for k, name in enumerate(('Beal', 'Fermat', 'abc')):
        u = B.q(10, 0.15 + 0.3 * k, 0.5) * (out_ if k == 2 else 1 - mv)
        x = (3.6, 7.9, 12.2)[k]
        if k == 2:
            txt(ax, lerp(x, 8.0, mv), lerp(5.0, 4.2, mv), name, u, size=lerp(52, 40, mv), ha='center', zorder=6)
            u *= 1 - mv
        else:
            txt(ax, x, 5.0, name, u, size=52, ha='center')
        ax.plot(*partial([x - 0.45, x - 0.1, x + 0.55], [3.6, 3.25, 4.05], u), color=GREEN, lw=8, alpha=u, solid_capstyle='round', solid_joinstyle='round')
    a *= at(t, see, 0.7)
    d1, d2 = at(t, div + 0.2, 1.2), at(t, cue(B, 10, 'every solution') - 0.3, 1.6)
    y = lerp(4.6, 7.5, d1)
    for k, (x, s, c) in enumerate(((5.15, r'$a^3$', BLUE), (6.55, r'$+$', GREY), (7.95, r'$b^3$', TEAL), (9.35, r'$=$', GREY), (10.85, r'$c^3$', GOLD))):
        txt(ax, x, y, s, a * at(t, see + 0.32 * k, 0.55) * (1 - ease(2 * d1)), size=72, color=c, ha='center', slide=0.5)
    formula(ax, 8.0, y, [(r'$(a/c)^3$', BLUE), (r'$+$', GREY), (r'$(b/c)^3$', TEAL), (r'$=$', GREY), (r'$1$', GOLD)], a * ease(2 * d1 - 1), size=46, gap=0.22)
    if d2 > 0:
        cx, cy, s = CUBIC
        ax.plot([cx - 5.2 * d2, cx + 5.2 * d2], [cy, cy], color=DIM, lw=1.2, alpha=a * d2)
        ax.plot([cx, cx], [cy - 2.7 * d2, cy + 2.7 * d2], color=DIM, lw=1.2, alpha=a * d2)
        x, yy = cubic()
        px, py = partial(cx + s * x, cy + s * yy, d2)
        glow(ax, px, py, BLUE, a=a, lw=3.4)
        v = 0.5 + 0.5 * math.cos(math.pi * min(1.0, max(0.0, (t - pt) / 2.6)))      # a point runs along the curve, through the two that are fractions
        k = int(lerp(0.12, 0.88, 1 - v) * (len(x) - 1))
        glowdot(ax, cx + s * x[k], cy + s * yy[k], WHITE, a * at(t, pt, 0.4), ms=13)
        for k, (u, v) in enumerate(((0, 1), (1, 0))):
            hot = at(t, pt + 0.95 + 0.4 * k, 0.4)
            glowdot(ax, cx + s * u, cy + s * v, YELLOW, a * hot, ms=15)


CUBIC = (8.0, 3.75, 1.5)                                    # where the last curve sits: the next section starts from it


@lru_cache(maxsize=1)
def cubic():
    """x^3 + y^3 = 1, as points equally far apart."""
    x = np.linspace(-2.6, 2.6, 4000)
    y = np.cbrt(1 - x ** 3)
    ok = np.abs(y) < 1.95
    return resample(x[ok], y[ok], 700)


def draw(fig, t, B):
    ax = world(fig)
    heading(ax, TITLE, B.a(0, 0.8) * (1 - at(t, cue(B, 1, 'Something'), 0.8)))
    scene_join(ax, t, B)
    scene_strangers(ax, t, B)
    scene_trick(ax, t, B)
    scene_scan(ax, t, B)
    scene_fermat(ax, t, B)
    scene_abc(ax, t, B)
    scene_curve(ax, t, B)
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
