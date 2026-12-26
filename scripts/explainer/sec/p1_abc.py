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
- the cloud: all 15,198,742 coprime sums a < b, 3 <= c <= 10^4; the points above the line: all 1,268 with c < 10^6 -> computed in `prepare`
- the record triple 2 + 3^10 * 109 = 23^5 (Reyssat) -> classical; its place in the picture is computed
- x^3 + y^3 = 1 has only the two rational points (1, 0) and (0, 1) -> classical (Fermat at 3, Mathlib `fermatLastTheoremThree`)
Changed from the last cut: "the sum can't be much bigger than the product of those primes" is replaced by abc's own form (tilt the line
by any amount, finitely many above); the random 16,579-point sample is replaced by every sum up to ten thousand; the list of three Beal
identities is replaced by the trick that makes them and by the exhaustive scan.
"""
import math
from functools import lru_cache
import numpy as np
import matplotlib.patches as mp
from kit import *

TITLE = 'Adding scrambles primes'
BEATS = [
    "Primes tell you how a number is built by multiplying. Multiply two numbers, and their primes simply join up.",
    ("Add the same two numbers, and every one of those primes is gone. Something new appears, with no trace of what went in.", 0.6),
    "Here is why it matters. You get to choose two of the numbers, and you can make each one a single prime, repeated as often as you like. But then the third is decided for you, and it comes out as strangers.",
    ("So can two perfect powers, cubes or higher, ever add up to another one? They can, by a cheap trick. Take any sum, and multiply every term by the same number, "
     "picked so that each of them fills up to a perfect power.", 1.6),
    ("But the trick leaves a fingerprint. The prime you multiplied by now sits in all three.", 1.2),
    ("Beal's conjecture says there is no other way. Whenever powers above the square add up to another, all three share a prime.", 1.2),
    ("If the three exponents are equal, you can divide that shared prime straight back out, again and again, until nothing is shared. "
     "And that is forbidden, so there are no solutions at all: Fermat's last theorem.", 0.4),
    "The abc conjecture measures the same scrambling for every sum whose numbers share no prime. Take each prime involved just once, multiply those together, and compare with the sum.",
    ("Here is every such sum up to ten thousand. Nearly all of them fall far below the line where the two are equal. The few above it are freaks, "
     "built mostly from repeated primes.", 0.8),
    ("abc says they stay rare. Tilt the line up by any amount, however small, and only finitely many are ever left above it.", 1.4),
    "All of that is now proved. And it changes how you see an equation. Divide through by the right-hand side, and every solution becomes a point on a curve.",
]

PC = {2: BLUE, 3: TEAL, 5: PURPLE, 7: PINK}
PALE = '#c4c8d4'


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
        ax.text(x, y - 0.03 * r, s, color=BG, fontsize=r * (62 if len(s) == 1 else 48 if len(s) == 2 else 34), ha='center', va='center', alpha=a,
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
    a = B.a(0, 0.6) * (1 - B.q(2, -0.5, 0.5))
    if a <= 0:
        return
    r, y = 0.66, 4.1
    L = B.e(0) - B.s(0)
    join = B.q(0, 0.50 * L, 1.3) * (1 - B.q(1, -0.35, 0.9))
    hit = B.s(1) + 2.0                                  # the moment of the collision
    fly = ease((t - hit + 0.75) / 0.75)
    gone = 1.0 if t > hit else 0.0
    A0, B0 = row_xy(3, 4.0, y, r), row_xy(2, 12.0, y, r)
    J = row_xy(5, 8.0, y, r)
    for k in range(5):
        x, yy = (A0 + B0)[k]
        app = stagger(B.q(0, 0.3, 1.8), k, 5, 0.6)
        x = lerp(x, J[k][0], join)
        x = lerp(x, 8.0, fly ** 2)
        bead(ax, x, yy + 0.25 * (1 - app), 2 if k < 3 else 3, r, a * app * (1 - gone))
    s = 1 - max(join, fly)
    txt(ax, 4.0, 6.2, '8', a * s, size=64, ha='center')
    txt(ax, 12.0, 6.2, '9', a * s, size=64, ha='center')
    plus = B.q(1, 0.3, 0.7)
    ax.text(8.0, 4.1, '×', fontsize=74, color=GREY, ha='center', va='center', alpha=a * s * (1 - plus), rotation=45 * plus)
    ax.text(8.0, 4.1, '+', fontsize=74, color=YELLOW, ha='center', va='center', alpha=a * s * plus)
    txt(ax, 8.0, 6.2, '72', a * join, size=64, ha='center')
    if gone:
        burst(ax, 8.0, y, (t - hit) / 1.3, seed=3, R=4.2, n=80)
        p = ease((t - hit) / 0.5)
        up = B.q(1, 3.2, 0.8)
        yy = lerp(y, 5.0, up)
        bead(ax, 8.0, yy, 17, 0.35 + 0.6 * p, a * p)
        txt(ax, 8.0, lerp(6.2, 7.0, up), '17', a * p, size=64, ha='center')
        for k in range(5):                              # each old bead comes back, is tried against the new one, and drops
            q = (t - B.s(1) - 3.7 - 0.38 * k) / 1.5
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


PATH = [(3, 2), (7, 3), (5, 6), (10, 4), (9, 7)]


def scene_strangers(ax, t, B):
    """Choose a column (a power of two) and a row (a power of three): the sum has no freedom left. Every cell is computed."""
    a = B.win(2, 2, 0.6)
    if a <= 0:
        return
    L = B.e(2) - B.s(2)
    x0, y0, dx, dy = 1.75, 1.70, 0.66, 0.80
    X, Y = (lambda i: x0 + dx * (i - 1)), (lambda j: y0 + dy * (j - 1))
    T = table()
    fill = B.q(2, 0.52 * L, 0.40 * L)                       # the third number, revealed in every cell
    for i in range(1, GI + 1):
        ap = stagger(B.q(2, 0.3, 1.2), i, GI, 0.7)
        txt(ax, X(i), y0 - 0.75, rf'$2^{{{i}}}$', a * ap, size=18, color=BLUE, ha='center')
    for j in range(1, GJ + 1):
        ap = stagger(B.q(2, 0.9, 1.2), j, GJ, 0.7)
        txt(ax, x0 - 0.75, Y(j), rf'$3^{{{j}}}$', a * ap, size=18, color=TEAL, ha='center')
    for (i, j), (f, rep_) in T.items():
        ax.add_patch(mp.Circle((X(i), Y(j)), 0.07, color=DIM, alpha=0.8 * a * B.q(2, 0.6, 0.8), lw=0))
        u = ease(2.2 * fill - 1.2 * (i + j) / (GI + GJ))
        if u > 0:
            ax.add_patch(mp.Circle((X(i), Y(j)), 0.265 * u, color='#6d7382', alpha=a * u, lw=0, zorder=3))
            if rep_ > 0:                                    # repeated primes fill the disc from the middle, in gold
                ax.add_patch(mp.Circle((X(i), Y(j)), 0.265 * u * math.sqrt(rep_), color=GOLD, alpha=a * u, lw=0, zorder=4))
    txt(ax, x0 - 0.3, 8.25, 'gold: primes that repeat in the sum', a * B.q(2, 0.62 * L, 0.8), size=20, color=GOLD)
    # the chosen pair, moving over the table
    s = max(0.0, (t - B.s(2) - 0.16 * L) / (0.84 * L)) * len(PATH)
    k = min(len(PATH) - 1, int(s))
    v = min(1.0, s - k)
    p0, p1 = PATH[max(0, k - 1)], PATH[k]
    m = ease(v / 0.35) if k else 1.0
    cx, cy = lerp(X(p0[0]), X(p1[0]), m), lerp(Y(p0[1]), Y(p1[1]), m)
    on = a * B.q(2, 0.14 * L, 0.6)
    ax.plot([cx, cx], [y0 - 0.45, cy], color=BLUE, lw=2.4, alpha=0.8 * on, zorder=2)
    ax.plot([x0 - 0.45, cx], [cy, cy], color=TEAL, lw=2.4, alpha=0.8 * on, zorder=2)
    ax.add_patch(mp.Circle((cx, cy), 0.33, fill=False, ec=YELLOW, lw=3, alpha=on, zorder=6))
    i, j = p1
    r, xr = 0.27, 12.75
    go = on * ease(v / 0.25) * (1 if k == len(PATH) - 1 else 1 - max(0.0, (v - 0.92) / 0.08))
    for n, y, p, c in ((i, 7.2, 2, None), (j, 5.7, 3, None)):
        for q, (bx, by) in enumerate(row_xy(n, xr, y, min(r, 2.55 / (2.25 * n) * 2), 2.15)):
            bead(ax, bx, by, p, min(r, 2.55 / (2.25 * n) * 2), go)
    txt(ax, xr, 6.45, '+', go, size=32, color=GREY, ha='center', slide=0)
    txt(ax, xr, 4.75, '=', go, size=32, color=GREY, ha='center', slide=0)
    out = on * ease((v - 0.42) / 0.2) * (1 if k == len(PATH) - 1 else 1 - max(0.0, (v - 0.92) / 0.08))
    burst(ax, xr, 3.7, (v - 0.38) / 0.45, seed=k, R=1.3, n=18)
    f = T[i, j][0]
    for (bx, by), p in zip(row_xy(len(f), xr, 3.7, 0.45), f):
        bead(ax, bx, by, p, 0.45, out, c=GOLD if f.count(p) > 1 else PALE)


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
        for p, st in zip(old, start):
            k = next(k for k in reversed(range(len(places))) if k not in used and places[k][2] == p)
            used.add(k)
            mv.append((st, places[k][:2], p, False))
        rest = [places[k] for k in range(len(places)) if k not in used]
        top = row_xy(len(rest), cx, y + 1.35 if len(rest) < 7 else y + 1.35, min(r, 1.7 / len(rest)))
        for st, (x, yy, p) in zip(top, rest):
            mv.append((st, (x, yy), p, True))
        res.append(mv)
    return res


TRIES = [((2, 3), (3, 3)), ((3, 3), (2, 6)), ((5, 3), (2, 4)), ((3, 4), (2, 5)), ((2, 7), (3, 3)), ((6, 3), (5, 3)), ((7, 3), (2, 3))]    # sums of two powers, none a power


def power_label(b, e):
    return rf'${b}^{{{e}}}$'


def trick_row(ax, i, y, r, cxs, a, fall, form, ring, size=40, ly=1.0, gold=0.0):
    """One trick: fall 0..1 the multiplier drops in; form 0..1 the beads regroup into columns; ring: the shared prime glows."""
    terms, (q, m), pows = TRICKS[i]
    mv = trick_moves(i, cxs, y, r)
    for g, cx in enumerate(cxs):
        for st, en, p, new in mv[g]:
            f = fall if new else 1.0
            y0 = st[1] + (2.4 * (1 - ease(f)) if new else 0)
            x, yy = lerp(st[0], en[0], form), lerp(y0, en[1], form)
            bead(ax, x, yy, p, r, a * (ease(2 * f) if new else 1), c=GOLD if new else mix(PC.get(p, PALE), GOLD, gold if p == q else 0), ring=ring if p == q else 0)
        if terms[g] == 1:                                                  # the number one has no beads
            ax.add_patch(mp.Circle((cx, y), r, fill=False, ec=DIM, lw=1.5, ls=(0, (3, 3)), alpha=a * (1 - ease(2 * fall))))
        h = y - ly
        txt(ax, cx, h, str(terms[g]), a * (1 - form), size=size, ha='center')
        txt(ax, cx + 0.55, h, rf'$\times\,{q}^{{{m}}}$', a * ease(2 * fall) * (1 - form), size=size * 0.7, color=GOLD, ha='left')
        txt(ax, cx, h, power_label(*pows[g]), a * form, size=size * 1.1, ha='center')
    for x, s in ((0.5 * (cxs[0] + cxs[1]), '+'), (0.5 * (cxs[1] + cxs[2]), '=')):
        txt(ax, x, y - ly, s, a, size=size * 0.9, color=GREY, ha='center')


def scene_trick(ax, t, B):
    a = B.win(3, 4, 0.6)
    if a <= 0:
        return
    L = B.e(3) - B.s(3)
    fall, form = B.q(3, 0.55 * L, 1.7), B.q(3, 0.79 * L, 1.7)
    up = B.q(4, 0.0, 1.1)
    more = [B.q(4, 0.9 + 0.5 * k, 0.8) for k in range(2)]
    ring = B.q(4, 0.1, 0.8) * (0.75 + 0.25 * math.sin(4.0 * (t - B.s(4))))
    # the question first: two stacks of power columns that do not close
    y = lerp(4.6, 6.75, up)
    trick_row(ax, 0, y, lerp(0.36, 0.27, up), (3.0, 7.4, 12.4), a * B.q(3, 0.30 * L, 0.8), fall, form, ring, size=lerp(44, 34, up), ly=lerp(1.35, 0.85, up), gold=B.q(4, 0.1, 0.8))
    qa = a * (1 - B.q(3, 0.27 * L, 0.6))
    if qa > 0:                                                             # the question first: attempts that never close
        w = 0.62
        k = int((t - B.s(3)) / w)
        (b1, e1), (b2, e2) = TRIES[k % len(TRIES)]
        u = (t - B.s(3)) / w - k
        for (b, e), cx in (((b1, e1), 3.4), ((b2, e2), 7.4)):
            for x, y1, p in blocks(b, e, cx, 4.8, 0.32):
                bead(ax, x, y1, p, 0.32, qa * min(1, 5 * u))
            txt(ax, cx, 3.4, power_label(b, e), qa, size=46, ha='center', slide=0)
        for x, s_ in ((5.4, '+'), (9.6, '=')):
            txt(ax, x, 3.4, s_, qa, size=38, color=GREY, ha='center', slide=0)
        f = factor(b1 ** e1 + b2 ** e2)
        for (x, y1), p in zip(row_xy(len(f), 12.4, 4.8, 0.45), f):
            bead(ax, x, y1, p, 0.45, qa * min(1, max(0, 5 * u - 1.2)), c=PALE)
        txt(ax, 12.4, 3.4, 'a power?', qa, size=36, color=YELLOW, ha='center', slide=0)
    trick_row(ax, 1, 4.15, 0.27, (3.0, 7.4, 12.4), a * more[0], 1, 1, ring, size=34, ly=0.85, gold=1)
    trick_row(ax, 2, 1.70, 0.205, (3.05, 7.4, 12.4), a * more[1], 1, 1, ring, size=30, ly=0.70, gold=1)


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
    front = 0.8 + 11.4 * B.q(5, 0.8, L - 2.6)
    y0 = 1.55
    ax.add_patch(mp.FancyBboxPatch((2.3, y0 - 0.42), 12.9, 0.84, boxstyle='round,pad=0.02,rounding_size=0.14', fc='#231419', ec=RED, lw=1.6, alpha=0.85 * a))
    txt(ax, 2.1, y0, 'none', a, size=22, color=RED, ha='right')
    for p in (2, 3, 5, 7, 13, 61, 631):
        ax.plot([2.5, 15.2], [Y(p)] * 2, color=DIM, lw=0.7, alpha=0.45 * a, zorder=1)
        txt(ax, 2.1, Y(p), str(p), a, size=20, color=GOLD, ha='right')
    txt(ax, 0.6, 8.35, 'the prime all three share', a, size=24, color=GOLD)
    for l, p in sol:
        if l > front:
            continue
        u = min(1.0, (front - l) / 0.25)
        x, y = X(l), Y(p) if p else y0
        ax.plot([x], [y], 'o', ms=11 + 12 * (1 - u), color=GOLD, mec='none', alpha=a * (0.35 + 0.5 * u), zorder=4)
    fx = X(min(front, 12.0))
    glow(ax, [fx, fx], [y0 - 0.4, 7.85], YELLOW, a=0.8 * a * (1 - B.q(5, L - 1.8, 0.6)), lw=1.6)
    seen = int((sol[:, 0] <= front).sum())
    bare = int(((sol[:, 0] <= front) & (sol[:, 1] == 0)).sum())
    txt(ax, 15.2, 8.35, f'{seen} sums of powers', a, size=24, color=WHITE, ha='right')
    txt(ax, 8.75, y0, f'{bare}', a, size=34, color=RED, ha='center')
    txt(ax, 8.6, 0.72, 'size of the sum, up to a million million', a, size=18, color=GREY, ha='center')


# --------------------------------------------------------------------------------------------------------------- beat 6

def scene_fermat(ax, t, B):
    """Three towers of n = 3 equal columns; the shared beads at their feet drop away from all of them alike (schematic)."""
    a = B.win(6, 6, 0.6)
    if a <= 0:
        return
    L = B.e(6) - B.s(6)
    r, y0, dy = 0.34, 2.6, 0.76
    heights = (2, 3, 4)                                                    # own beads of a, b, c above the shared rows
    drops = [B.q(6, (0.16 + 0.15 * k) * L, 0.12 * L) for k in range(3)]
    gone = sum(drops)
    for g, (cx, h) in enumerate(zip((3.0, 7.7, 12.6), heights)):
        for c in range(3):
            x = cx + (c - 1) * 2.6 * r
            for k in range(3):                                             # shared rows
                y = y0 + (k - sum(drops[:k])) * dy
                f = drops[k]
                bead(ax, x, y - 0.55 * f, 0, r * (1 - 0.35 * f), a * (1 - f) ** 1.5, c=GOLD, ring=1 - f)
            for k in range(h):
                bead(ax, x, y0 + (3 - gone + k) * dy, 0, r, a, c=(BLUE, TEAL, PURPLE)[g])
        txt(ax, cx, 1.25, (r'$a^{\,n}$', r'$b^{\,n}$', r'$c^{\,n}$')[g], a, size=46, ha='center', va='baseline')
    for x, s in ((5.35, '+'), (10.15, '=')):
        txt(ax, x, 1.25, s, a, size=40, color=GREY, ha='center', va='baseline')
    e = B.q(6, 0.68 * L, 0.8)
    if e > 0:
        w = 13.0
        ax.add_patch(mp.Rectangle((8.0 - w / 2 * e, y0 - 0.62), w * e, 0.05, color=RED, alpha=a * e))
        txt(ax, 8.0, 7.35, 'nothing shared: Beal forbids it', a * e, size=30, color=RED, ha='center')
    txt(ax, 8.0, 7.35, 'the shared prime comes out of all three alike', a * B.q(6, 0.10 * L, 0.8) * (1 - e), size=26, color=GOLD, ha='center')
    txt(ax, 15.4, 0.95, 'schematic', a, size=14, color=DIM, ha='right')


# ------------------------------------------------------------------------------------------------------------ beats 7-9

LABELS = {(3, 125): (r'$3+5^3=2^7$', -0.35, 0.75, 'right'), (1, 8): (r'$1+2^3=3^2$', -0.25, 0.85, 'center'),
          (1, 2400): (r'$1+2^5{\cdot}3{\cdot}5^2=7^4$', -0.6, 0.6, 'right'), (1, 4374): (r'$1+2{\cdot}3^7=5^4{\cdot}7$', -0.6, 1.0, 'right'),
          (343, 59049): (r'$7^3+3^{10}=2^{11}{\cdot}29$', -0.6, 0.6, 'right')}


@lru_cache(maxsize=1)
def fog_image():
    H = data()['H']
    v = np.log1p(H) / math.log1p(H.max())
    c0, c1 = rgb('#1d3f66'), rgb('#9fe3f5')
    img = np.zeros(H.shape + (4,))
    img[..., :3] = c0 + (c1 - c0) * v[..., None]
    img[..., 3] = np.where(H > 0, 0.25 + 0.75 * v ** 0.8, 0)
    return img


def scene_abc(ax, t, B):
    a = B.win(7, 9, 0.6)
    if a <= 0:
        return
    d = data()
    L8, L9 = B.e(8) - B.s(8), B.e(9) - B.s(9)
    # the view of the plane (log of the primes' product, log of the sum): scale and origin
    s, ox, oy = keyed(t, [(B.s(8) + 0.62 * L8, (0.52, 1.35, 1.25)), (B.s(8) + 0.62 * L8 + 2.0, (0.70, 1.35, 1.25)),
                          (B.s(9), (0.70, 1.35, 1.25)), (B.s(9) + 1.6, (0.43, 1.35, 1.25))])
    X, Y = (lambda x: ox + s * x), (lambda y: oy + s * y)
    aa = a * B.q(7, 2.0, 1.0)
    ax.plot([ox, 15.5], [oy, oy], color=DIM, lw=1.4, alpha=aa)
    ax.plot([ox, ox], [oy, 8.2], color=DIM, lw=1.4, alpha=aa)
    txt(ax, 15.4, oy - 0.38, 'each prime once, multiplied together', aa, size=18, color=GREY, ha='right')
    ax.text(ox - 0.42, 7.6, 'the sum', fontsize=18, color=GREY, alpha=aa, rotation=90, ha='center', va='center')

    eps = 0.0
    if B.on(9):
        eps = 0.42 * B.q(9, 0.36 * L9, 0.58 * L9)
    # the line sum = product^(1 + eps)
    top = (8.15 - oy) / s
    xe = min(top / (1 + eps), (15.4 - ox) / s)
    la = a * B.q(7, 3.6, 1.2)
    if eps > 0:
        ax.plot([ox, X(min(top, 27))], [oy, Y(min(top, 27))], color=YELLOW, lw=1.6, ls=(0, (6, 5)), alpha=0.55 * a)
        ax.fill([ox, X(top), X(xe)], [oy, Y(top), Y(xe * (1 + eps))], color=YELLOW, alpha=0.10 * a, lw=0)
    glow(ax, *partial([ox, X(xe)], [oy, Y(xe * (1 + eps))], la if la < 1 else 1), YELLOW, a=min(1, la * 1.5), lw=2.6)

    # beat 7: 3 + 125 = 128, its beads, and its two measurements
    b7 = a * (1 - B.q(8, -0.2, 0.7))
    lx, ly = math.log(30), math.log(128)
    if b7 > 0:
        for g, (n, cx) in enumerate(((3, 8.6), (125, 10.25), (128, 13.6))):
            app = B.q(7, 0.2 + 0.25 * g, 0.6)
            f = factor(n)
            for k, (x, y) in enumerate(row_xy(len(f), cx, 7.0, 0.235)):
                bead(ax, x, y, f[k], 0.235, b7 * app * (1 if k == 0 else 1 - 0.72 * B.q(7, 4.2, 0.8)))
            txt(ax, cx, 7.85, str(n), b7 * app, size=34, ha='center')
            if g:
                txt(ax, (9.35, 11.75)[g - 1], 7.85, '+='[g - 1], b7 * app, size=30, color=GREY, ha='center')
        dn = B.q(7, 4.6, 1.2)
        for (n, cx), tx, p in zip(((3, 8.6), (125, 10.25), (128, 13.6)), (11.55, 12.25, 10.85), (3, 5, 2)):
            x0 = row_xy(len(factor(n)), cx, 7.0, 0.235)[0][0]
            if dn > 0:
                bead(ax, lerp(x0, tx, dn), lerp(7.0, 4.4, dn), p, 0.29, b7 * min(1, 3 * dn))
        txt(ax, 12.85, 4.4, '= 30', b7 * B.q(7, 5.6, 0.7), size=32, ha='left')
        m = B.q(7, 6.4, 1.6)
        ax.plot([X(lx * m)] * 2, [oy, Y(ly * m)], color=GREY, lw=1.4, ls=(0, (4, 4)), alpha=b7 * min(1, 3 * m))
        ax.plot([ox, X(lx * m)], [Y(ly * m)] * 2, color=GREY, lw=1.4, ls=(0, (4, 4)), alpha=b7 * min(1, 3 * m))
        glowdot(ax, X(lx * m), Y(ly * m), RED, b7 * min(1, 3 * m), ms=13)
        txt(ax, X(lx), oy - 0.38, '30', b7 * B.q(7, 7.4, 0.6), size=22, ha='center')
        txt(ax, ox + 0.12, Y(ly) + 0.32, '128', b7 * B.q(7, 7.4, 0.6), size=22, ha='left')
        txt(ax, X(9.6) + 0.35, Y(9.0), 'equal', la * (1 - B.q(8, 0, 0.6)), size=22, color=YELLOW)

    # beat 8: every sum, growing with its size; then beat 9 fades it to a hint
    if B.on(8):
        grow = B.q(8, 0.2, 0.42 * L8)
        x0, x1, nx, y0, y1, ny = FOG
        img = fog_image()
        n = max(1, int(ny * grow ** 0.7))
        fa = a * (1 - 0.65 * B.q(9, 0.2, 1.2))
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
        ra = a * B.q(9, 1.4, 0.8)
        if ra > 0:
            glowdot(ax, X(rec[0]), Y(rec[1]), RED, ra, ms=9)
            txt(ax, X(rec[0]) - 0.35, Y(rec[1]) + 0.1, r'$2+3^{10}{\cdot}109=23^5$', ra, size=24, ha='right')
            txt(ax, X(rec[0]) - 0.35, Y(rec[1]) - 0.38, 'the steepest known', ra, size=18, color=GREY, ha='right')
        la8 = a * B.q(8, 0.70 * L8, 0.8) * (1 - B.q(9, 0.0, 0.8))
        for (u, v), (s_, dx, dy, ha) in LABELS.items():
            c = u + v
            k = int(np.nonzero((h[:, 0] == u) & (h[:, 1] == v))[0][0]) if u + v < 10 ** 4 else None
            if k is None or la8 <= 0:
                continue
            px, py = xx[k], yy[k]
            ax.plot([px, px + dx], [py, py + dy], color=GREY, lw=1.2, alpha=la8)
            txt(ax, px + dx - (0.08 if ha == 'right' else 0), py + dy + (0.2 if ha == 'center' else 0), s_, la8, size=23, ha=ha)
        fb = a * B.q(8, 0.30 * L8, 1.0) * (1 - B.q(8, 0.60 * L8, 0.6))
        txt(ax, 12.0, 7.3, f'{int(d["tot"]):,} sums, no shared prime', fb, size=28, color=BLUE, ha='center')
        if B.on(9):
            cnt = int((show & up).sum())
            ca = a * B.q(9, 1.6, 0.7)
            txt(ax, 15.2, 4.6, f'{cnt:,}', ca, size=54, color=RED, ha='right')
            txt(ax, 15.2, 3.75, 'above the line, among sums', ca, size=20, color=GREY, ha='right')
            txt(ax, 15.2, 3.33, 'up to a million', ca, size=20, color=GREY, ha='right')


# -------------------------------------------------------------------------------------------------------------- beat 10

def scene_curve(ax, t, B):
    a = B.a(10, 0.8)
    if a <= 0:
        return
    L = B.e(10) - B.s(10)
    for k, name in enumerate(('Beal', 'Fermat', 'abc')):
        u = B.q(10, 0.15 + 0.3 * k, 0.5) * (1 - B.q(10, 0.27 * L, 0.6))
        x = (3.6, 7.9, 12.2)[k]
        txt(ax, x, 4.6, name, u, size=44, ha='center')
        ax.plot([x - 0.35, x - 0.1, x + 0.4], [3.45, 3.2, 3.8], color=GREEN, lw=6, alpha=u, solid_capstyle='round', solid_joinstyle='round')
    a *= B.q(10, 0.31 * L, 0.7)
    d1, d2 = B.q(10, 0.52 * L, 1.0), B.q(10, 0.66 * L, 2.0)
    y = lerp(4.6, 7.5, d1)
    formula(ax, 8.0, y, [(r'$a^3$', BLUE), (r'$+$', GREY), (r'$b^3$', TEAL), (r'$=$', GREY), (r'$c^3$', GOLD)], a * (1 - d1), size=64, gap=0.3)
    formula(ax, 8.0, y, [(r'$(a/c)^3$', BLUE), (r'$+$', GREY), (r'$(b/c)^3$', TEAL), (r'$=$', GREY), (r'$1$', GOLD)], a * d1, size=46, gap=0.22)
    if d2 > 0:
        cx, cy, s = 8.0, 3.75, 1.5
        ax.plot([cx - 5.2, cx + 5.2], [cy, cy], color=DIM, lw=1.2, alpha=a * d2)
        ax.plot([cx, cx], [cy - 2.7, cy + 2.7], color=DIM, lw=1.2, alpha=a * d2)
        x = np.linspace(-2.6, 2.6, 900)
        yy = np.cbrt(1 - x ** 3)
        ok = np.abs(yy) < 1.95
        px, py = partial(cx + s * x[ok], cy + s * yy[ok], d2)
        glow(ax, px, py, BLUE, a=a, lw=3.4)
        for k, (u, v) in enumerate(((0, 1), (1, 0))):
            glowdot(ax, cx + s * u, cy + s * v, YELLOW, a * B.q(10, 0.66 * L + 1.0 + 0.35 * k, 0.5), ms=14)


def draw(fig, t, B):
    ax = world(fig)
    heading(ax, TITLE, B.a(0, 0.8) * (1 - B.q(1, 0, 0.8)))
    scene_join(ax, t, B)
    scene_strangers(ax, t, B)
    scene_trick(ax, t, B)
    scene_scan(ax, t, B)
    scene_fermat(ax, t, B)
    scene_abc(ax, t, B)
    scene_curve(ax, t, B)
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
