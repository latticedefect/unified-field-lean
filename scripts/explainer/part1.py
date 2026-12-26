"""Part I of the animated cut: the explosion, and the results taken as true (STORYBOARD_3B1B.md, Part I).

  /usr/local/bin/sage -python scripts/explainer/part1.py <workdir> [scene numbers 1-7]
"""
import json, math, os, sys
from functools import lru_cache
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from anim import (BG, WHITE, GREY, DIM, BLUE, YELLOW, GREEN, RED, TEAL, GOLD, PURPLE, ease, ease_out, lerp, world, panel, txt,  # noqa: E402
                  partial, stagger, mix, spiral, star)


@lru_cache(maxsize=None)
def D():
    with open(os.path.join(os.environ['EXPLAINER_WORK'], 'part1_data.json')) as fh:
        return json.load(fh)


@lru_cache(maxsize=None)
def primes_upto(N=100000):
    s = np.ones(N + 1, bool)
    s[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if s[p]:
            s[p * p::p] = False
    return np.nonzero(s)[0]


def heading(ax, s, a, color=YELLOW):
    txt(ax, 0.6, 8.35, s, a, size=26, color=color)


# =====================================================================================================================
# I.1  A burst

S1 = [
    "About half a billion years ago, life on Earth did something strange.",
    "For billions of years it had been simple. Then, in what was geologically an instant, almost every basic body plan appeared at once. We call it the Cambrian explosion.",
    "Mathematics just had one.",
    "Some of its most famous problems stood for decades, and some for centuries.",
    "This year, they started falling within months of each other. And the proofs weren't just written: they were checked, line by line, by machine.",
    "In this series, we're going to take those results at face value. We'll assume every one of them is true, use them, and ask what they mean together.",
]

YEAR = lambda y: 1.0 + (y - 1600) / (2030 - 1600) * 14.0
# (year, label, pin end, label anchor dx, label y, ha)
PINS = [(1637, "Fermat's last theorem", 6.0, 0.0, 6.4, 'center'), (1859, 'the Riemann hypothesis', 6.0, 0.0, 6.4, 'center'),
        (1965, 'Birch–Swinnerton-Dyer', 3.0, -0.12, 2.65, 'right'), (1985, 'abc', 6.9, -0.12, 7.2, 'right'),
        (1993, 'Beal', 2.0, -0.12, 1.65, 'right'), (2000, 'Yang–Mills\nNavier–Stokes', 6.0, 0.12, 6.55, 'left')]


@lru_cache(maxsize=None)
def burst_tree(cx, cy, seed, depth=5, spread=1.0):
    """A branching burst: list of (polyline, depth, tip)."""
    rng = np.random.default_rng(seed)
    out = []

    def grow(x, y, ang, length, d):
        n = 12
        bend = rng.normal(0, 0.25)
        xs, ys = [x], [y]
        a = ang
        for _ in range(n):
            a += bend / n
            x += length / n * math.cos(a)
            y += length / n * math.sin(a)
            xs.append(x)
            ys.append(y)
        out.append((np.array(xs), np.array(ys), d, d == depth))
        if d < depth:
            for s in (-1, 1):
                grow(x, y, a + s * rng.uniform(0.25, 0.6) * spread, length * rng.uniform(0.6, 0.78), d + 1)

    for k in range(7):
        grow(cx, cy, math.pi / 2 + (k - 3) * 0.42 * spread, 1.1, 1)
    return out


def draw_burst(ax, cx, cy, p, seed, color_a, color_b, scale=1.0, depth=5, glyphs=True):
    tree = burst_tree(cx, cy, seed, depth)
    for (xs, ys, d, tip) in tree:
        lo, hi = (d - 1) / depth, d / depth
        f = (p - lo) / (hi - lo)
        if f <= 0:
            continue
        X, Y = partial(cx + (xs - cx) * scale, cy + (ys - cy) * scale, min(1, f))
        ax.plot(X, Y, color=mix(color_a, color_b, d / depth), lw=2.4 - 0.35 * d, alpha=0.9, solid_capstyle='round')
        if tip and glyphs and f >= 1:
            g = (p - hi) / 0.15
            if g > 0:
                h = int(abs(hash((round(xs[-1], 3), round(ys[-1], 3)))) % 3)
                r = 0.13 * scale * ease(g)
                if h == 0:
                    gx, gy = spiral(X[-1], Y[-1], r)
                elif h == 1:
                    gx, gy = star(X[-1], Y[-1], r)
                else:
                    gx = X[-1] + r * np.linspace(-1, 1, 5)
                    gy = Y[-1] + 0 * gx
                    ax.plot(gx, gy, 'o', ms=3, color=color_b, alpha=ease(g))
                    continue
                ax.plot(gx, gy, color=color_b, lw=1.2, alpha=ease(g))


def scene1(fig, t, B):
    ax = world(fig)
    morph = B.p(2, 2.0)                   # 0: deep time, 1: the timeline of problems
    # the ribbon
    y0, y1 = 4.25, 4.75
    a_rib = B.a(0, 1.2)
    ax.fill_between([0.8, 15.2], y0, y1, color=mix('#1d2a44', '#2a2f3a', morph), alpha=a_rib, lw=0)
    if morph < 1:
        am = a_rib * (1 - morph)
        txt(ax, 0.8, 3.9, 'four billion years ago', am, size=13, color=GREY)
        txt(ax, 15.2, 3.9, 'today', am, size=13, color=GREY, ha='right')
        rng = np.random.default_rng(3)
        for k in range(14):
            x = (0.9 + (rng.uniform(0, 12) + 0.25 * t) % 12.0)
            ax.plot([x], [rng.uniform(y0 + 0.08, y1 - 0.08)], 'o', ms=rng.uniform(3, 6), color=BLUE, alpha=0.6 * am)
        if B.on(1):
            cx = 15.2 - 14.4 * 538 / 4000
            draw_burst(ax, cx, 4.5, B.p(1, 6.0), 7, BLUE, YELLOW, scale=0.85)
            if B.u(1) > 4.5:
                txt(ax, cx, 8.2, 'the Cambrian explosion', (1 - morph) * ease((B.u(1) - 4.5) / 0.8), size=22, color=YELLOW, ha='center')
    if morph > 0:
        am = morph
        # year ticks
        for y in (1600, 1700, 1800, 1900, 2000):
            ax.plot([YEAR(y)] * 2, [y0 - 0.12, y0], color=GREY, lw=1, alpha=am)
            txt(ax, YEAR(y), y0 - 0.45, str(y), am, size=12, color=GREY, ha='center')
        for k, (yr, lab, end, dx, ly, ha) in enumerate(PINS):
            pk = stagger(B.p(3, 4.5), k, len(PINS), 0.75) if B.on(3) else 0
            if pk <= 0:
                continue
            gold = B.p(4, 3.0) if B.on(4) else 0
            col = mix(GREY, GOLD, stagger(gold, k, len(PINS), 0.5))
            x = YEAR(yr)
            up = end > 4.5
            top = lerp(4.75 if up else 4.25, end, ease(pk))
            ax.plot([x, x], [4.5, top], color=col, lw=1.5, alpha=pk)
            ax.plot([x], [top], 'o', ms=8, color=col, alpha=pk)
            lines = lab.count('\n')
            txt(ax, x + dx, ly + (0.15 * lines if up else 0), lab, pk, size=14, color=WHITE, ha=ha, linespacing=1.1)
            txt(ax, x + dx, ly + (0.15 * lines + 0.42 if up else -0.38), str(yr), pk, size=11, color=GREY, ha=ha)
        if B.on(4):
            draw_burst(ax, YEAR(2026), 4.5, B.p(4, 5.0), 11, GOLD, YELLOW, scale=0.45, depth=4)
            txt(ax, YEAR(2026), 1.15, 'this year', B.a(4, 1.0), size=16, color=GOLD, ha='center')
            txt(ax, YEAR(2026), 0.7, 'checked by machine', ease((B.u(4) - 3.0) / 1.0), size=13, color=GREY, ha='center')
    if B.on(5):
        a5 = B.a(5, 1.5)
        ax.fill_between([0, 16], 7.55, 8.9, color=BG, alpha=0.85 * a5, lw=0)
        txt(ax, 8, 8.25, 'The Cambrian explosion of mathematics', a5, size=30, color=WHITE, ha='center')
        txt(ax, 8, 7.75, 'Part I · the results, taken as true', a5, size=16, color=GREY, ha='center')


# =====================================================================================================================
# I.2  The Riemann hypothesis

S2 = [
    "First, the Riemann hypothesis.",
    "Count the primes up to any point, and you get a staircase.",
    "There's a smooth curve that predicts it remarkably well. The question is how far the real staircase can stray from it.",
    "The answer is: as little as it possibly could. Only by about the square root.",
    "That precision comes from a hidden set of numbers, the zeros of the zeta function. Each zero adds one wave, and together the waves rebuild the staircase, in a slightly reweighted form.",
    "The Riemann hypothesis says that every one of those zeros stands on a single line.",
    "And the same is now true for every number system of this kind. That's the extended Riemann hypothesis.",
]


@lru_cache(maxsize=None)
def psi_exact(xmax=50.0):
    """Chebyshev's psi: jumps of log p at every prime power."""
    pw = []
    for p in primes_upto(int(xmax) + 1):
        q = p
        while q <= xmax:
            pw.append((q, math.log(p)))
            q *= p
    pw.sort()
    xs, ys, tot = [1.0], [0.0], 0.0
    for q, w in pw:
        xs += [q, q]
        ys += [tot, tot + w]
        tot += w
    xs.append(xmax)
    ys.append(tot)
    return np.array(xs, float), np.array(ys, float)


def psi_wave(xs, N):
    z = D()['zeros'][:N]
    out = xs - math.log(2 * math.pi) - 0.5 * np.log(1 - xs ** -2.0)
    lx = np.log(xs)
    for g in z:
        rho = complex(0.5, g)
        out -= 2 * np.real(np.exp(rho * lx) / rho)
    return out


def scene2(fig, t, B):
    ax = world(fig)
    heading(ax, 'The Riemann hypothesis', B.a(0, 0.8))
    d = D()
    P = primes_upto()
    if B.on(1) and not B.on(4):
        if not B.on(3):
            zoom = B.p(2, 4.0) if B.on(2) else 0.0
            xmax = math.exp(lerp(math.log(100), math.log(10000), zoom))
            pa = panel(fig, (0.08, 0.12, 0.84, 0.70), (0, xmax), (0, 1.12 * np.searchsorted(P, xmax)))
            pa.set_xlabel('up to this number', color=GREY, fontsize=13)
            pa.set_ylabel('how many primes', color=GREY, fontsize=13)
            pp = P[P <= xmax]
            X = np.repeat(pp, 2)[1:]
            Y = np.repeat(np.arange(1, len(pp) + 1), 2)[:-1]
            X = np.concatenate([[0, pp[0]], X, [xmax]])
            Y = np.concatenate([[0, 0], Y, [len(pp)]])
            Xp, Yp = partial(X, Y, B.p(1, 3.5))
            pa.plot(Xp, Yp, color=BLUE, lw=2)
            if B.on(2):
                lx, ly = np.array(d['li_x']), np.array(d['li_y'])
                m = lx <= xmax
                cx, cy = partial(lx[m], ly[m], B.p(2, 1.5))
                pa.plot(cx, cy, color=YELLOW, lw=2.2, alpha=0.95)
                pa.text(xmax * 0.97, 1.05 * len(pp), 'the smooth guess', color=YELLOW, fontsize=14, ha='right', alpha=B.a(2))
                pa.text(xmax * 0.97, 0.93 * len(pp), 'the primes', color=BLUE, fontsize=14, ha='right', alpha=B.a(2))
        else:
            # the difference, with the square-root band
            lx, ly = np.array(d['li_x']), np.array(d['li_y'])
            pi_l = np.searchsorted(P, lx, side='right')
            diff = pi_l - ly
            pa = panel(fig, (0.08, 0.12, 0.84, 0.70), (0, 100000), (-130, 130))
            pa.axhline(0, color=YELLOW, lw=1.5)
            pa.set_xlabel('up to this number', color=GREY, fontsize=13)
            pa.set_ylabel('primes minus the smooth guess', color=GREY, fontsize=13)
            a3 = B.a(3, 1.0)
            bx = lx[lx >= 2657]
            band = np.sqrt(bx) * np.log(bx) / (8 * math.pi)
            pa.fill_between(bx, -band, band, color=YELLOW, alpha=0.18 * ease(B.p(3, 2.0)), lw=0)
            cx, cy = partial(lx, diff, B.p(3, 3.0))
            pa.plot(cx, cy, color=BLUE, lw=1.6)
            pa.text(99000, 110, 'about the square root', color=YELLOW, fontsize=15, ha='right', alpha=ease(B.p(3, 2.0)))
    if B.on(4) and not B.on(6):
        # waves rebuilding the staircase, zeros appearing on the strip
        L = B.ends[4] - B.starts[4]
        N = int(round(lerp(0, 100, ease_out(B.u(4) / (0.9 * L)))))
        pa = panel(fig, (0.06, 0.12, 0.60, 0.70), (1.5, 50), (-2, 56))
        pa.set_xlabel('up to this number', color=GREY, fontsize=13)
        X, Y = psi_exact()
        pa.plot(X, Y, color=BLUE, lw=2.2, alpha=0.9)
        xs = np.linspace(1.6, 50, 1600)
        if N > 0:
            pa.plot(xs, psi_wave(xs, N), color=YELLOW, lw=1.4)
        pa.text(2.5, 51, 'the staircase, each prime weighted by its logarithm', color=BLUE, fontsize=12, alpha=B.a(4))
        pa.text(2.5, 46.5, f'built from {N} zeros', color=YELLOW, fontsize=13, alpha=B.a(4))
        sa = panel(fig, (0.73, 0.12, 0.23, 0.70), (0, 1), (0, 240))
        sa.set_xticks([0, 0.5, 1])
        sa.set_xticklabels(['0', '½', '1'])
        sa.set_yticks([])
        sa.fill_between([0, 1], 0, 240, color='#16202e', lw=0)
        glow = B.p(5, 1.5) if B.on(5) else 0
        sa.axvline(0.5, color=YELLOW, lw=1 + 3 * glow, alpha=0.3 + 0.7 * glow)
        z = d['zeros'][:N]
        sa.plot([0.5] * len(z), z, 'o', ms=4, color=WHITE)
        sa.set_title('the zeros', color=GREY, fontsize=13)
        if B.on(5):
            sa.text(0.53, 225, 'every one on\nthis line', color=YELLOW, fontsize=12, alpha=glow, va='top')
    if B.on(6):
        a6 = B.a(6, 1.0)
        for k, lab in enumerate(['the rationals', 'the Gaussian integers', 'every number field']):
            ak = stagger(B.p(6, 2.5), k, 3, 0.6)
            x0 = 3.0 + 4.6 * k
            ax.fill_between([x0, x0 + 2.4], 1.6, 7.0, color='#16202e', alpha=ak, lw=0)
            ax.plot([x0 + 1.2] * 2, [1.6, 7.0], color=YELLOW, lw=3, alpha=ak)
            txt(ax, x0 + 1.2, 1.1, lab, ak, size=15, color=WHITE, ha='center')
        txt(ax, 8, 7.55, 'the same line, for every number system of this kind', a6, size=20, color=YELLOW, ha='center')


# =====================================================================================================================
# I.3  abc, Beal and Fermat

S3 = [
    "Next, a family of problems about a quiet war between adding and multiplying.",
    "Take two numbers that add up to a third, and break each one into its primes.",
    "If all three are built from just a few primes, repeated over and over, the abc conjecture says the sum can't be much bigger than the product of those primes.",
    "Here are thousands of such sums. Almost all of them sit far below the line where the sum would equal that product. Only a rare few ever poke above it, and never far.",
    "Adding scrambles the prime structure. You can't get something very structured out of an addition for free.",
    "Beal's conjecture goes further. If one perfect power plus another equals a third, with every exponent bigger than two, then all three must share a prime.",
    "And when the three exponents are the same, that's Fermat's last theorem.",
]

PCOL = {2: BLUE, 3: TEAL, 5: RED, 7: GREEN, 11: PURPLE, 13: GOLD}


def factor(n):
    f, p = [], 2
    while p * p <= n:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 1
    if n > 1:
        f.append(n)
    return f


def beads(ax, x, y, n, a, glow=None, r=0.16, label=True):
    fs = factor(n)
    for k, p in enumerate(fs):
        c = PCOL.get(p, GREY)
        g = glow is not None and p == glow
        ax.add_patch(__import__('matplotlib').patches.Circle((x + k * 2.3 * r, y), r, color=c, alpha=a, ec=GOLD if g else 'none',
                                                             lw=2.5 if g else 0))
        if r >= 0.14:
            ax.text(x + k * 2.3 * r, y, str(p), color=BG, fontsize=9, ha='center', va='center', alpha=a, fontweight='bold')
    if label:
        txt(ax, x - 0.35, y, f'{n:,}', a, size=16, color=WHITE, ha='right')
    return x + len(fs) * 2.3 * r


def scene3(fig, t, B):
    ax = world(fig)
    heading(ax, 'abc, Beal and Fermat', B.a(0, 0.8))
    d = D()
    if B.on(1) and not B.on(5):
        # the triple 3 + 125 = 128 as beads, then its point among thousands
        a1 = B.a(1, 0.8) * (1 - (B.p(3, 1.0) if B.on(3) else 0) * 0.0)
        for k, n in enumerate((3, 125, 128)):
            ak = stagger(B.p(1, 2.0), k, 3, 0.6)
            beads(ax, 2.3, 6.6 - 1.0 * k, n, ak, r=0.17)
            if k < 2:
                txt(ax, 0.8, 6.1 - 1.0 * k, '+' if k == 0 else '=', ak, size=20, color=GREY, ha='center')
        if B.on(2):
            a2 = B.a(2, 1.0)
            txt(ax, 0.9, 3.4, 'the distinct primes:', a2, size=15, color=GREY)
            for k, p in enumerate((2, 3, 5)):
                ax.add_patch(__import__('matplotlib').patches.Circle((4.25 + 0.42 * k, 3.4), 0.17, color=PCOL[p], alpha=a2))
                ax.text(4.25 + 0.42 * k, 3.4, str(p), color=BG, fontsize=9, ha='center', va='center', alpha=a2, fontweight='bold')
            txt(ax, 0.9, 2.8, 'their product, against the sum', a2, size=15, color=GREY)
        # the scatter
        if B.on(2):
            pa = panel(fig, (0.50, 0.12, 0.46, 0.70), (0.0, 22.0), (0.5, 8.5))
            pa.set_xlabel('product of the distinct primes (log scale)', color=GREY, fontsize=12)
            pa.set_ylabel('the sum (log scale)', color=GREY, fontsize=12)
            pa.set_xticks([])
            pa.set_yticks([])
            xs = np.linspace(0.5, 8.5, 10)
            pa.plot(xs, xs, color=YELLOW, lw=1.6, alpha=B.a(2))
            pa.text(8.6, 8.1, 'sum = product', color=YELLOW, fontsize=12, ha='left', alpha=B.a(2))
            if B.on(3):
                pa.text(21.5, 1.0, 'almost every sum: down here', color=BLUE, fontsize=12, ha='right', alpha=B.a(3, 1.5))
            pts = np.array(d['abc'])
            if B.on(3):
                nshow = int(len(pts) * ease_out(B.p(3, 4.0)))
                sub = pts[:nshow]
                hit = sub[:, 2] > 1
                pa.scatter(sub[~hit, 0], sub[~hit, 1], s=4, color=BLUE, alpha=0.45, lw=0)
                pa.scatter(sub[hit, 0], sub[hit, 1], s=9, color=RED, alpha=0.9, lw=0)
            hx, hy = math.log(30), math.log(128)
            pa.plot([hx], [hy], 'o', ms=10, color=GOLD, mec=WHITE, mew=1, alpha=B.a(2))
            pa.annotate('3 + 125 = 128', (hx, hy), (hx + 0.6, hy + 1.6), color=GOLD, fontsize=12, alpha=B.a(2),
                        arrowprops=dict(arrowstyle='->', color=GOLD, alpha=B.a(2)))
            if B.on(4):
                txt(ax, 0.9, 1.6, 'adding scrambles the primes', B.a(4, 1.0), size=20, color=YELLOW)
    if B.on(5):
        a5 = B.a(5, 0.8)
        ex = [((3, 3), (6, 3), (3, 5), 3), ((7, 3), (7, 4), (14, 3), 7), ((2, 9), (8, 3), (4, 5), 2)]
        for k, (A, Bb, C, g) in enumerate(ex):
            ak = stagger(B.p(5, 4.0), k, 3, 0.6) if not B.on(6) else 1.0
            y = 6.7 - 1.45 * k
            col = 0.6
            for j, ((base, e), sym) in enumerate(((A, ''), (Bb, '+'), (C, '='))):
                xx = 1.3 + 4.9 * j
                txt(ax, xx, y + 0.5, rf'${base}^{{{e}}}$', ak, size=20, color=WHITE, ha='left')
                if sym:
                    txt(ax, xx - 0.55, y + 0.15, sym, ak, size=20, color=GREY, ha='center')
                beads(ax, xx + 0.15, y - 0.05, base ** e, ak, glow=g, r=0.11, label=False)
            txt(ax, 15.4, y + 0.2, 'all share a prime', ak * ease((B.u(5) - 4.5) / 1.0), size=13, color=GOLD, ha='right')
        if B.on(6):
            a6 = B.a(6, 1.0)
            ax.fill_between([0, 16], 0.3, 2.6, color=BG, alpha=a6, lw=0)
            # the famous near miss: two cubes against a third, one unit short
            import matplotlib.patches as mp
            def cube(x0, y0, s, c, a):
                dx, dy = 0.45 * s, 0.25 * s
                ax.add_patch(mp.Polygon([(x0, y0), (x0 + s, y0), (x0 + s, y0 + s), (x0, y0 + s)], closed=True, color=c, alpha=0.55 * a))
                ax.add_patch(mp.Polygon([(x0, y0 + s), (x0 + dx, y0 + s + dy), (x0 + s + dx, y0 + s + dy), (x0 + s, y0 + s)], closed=True,
                                        color=c, alpha=0.8 * a))
                ax.add_patch(mp.Polygon([(x0 + s, y0), (x0 + s + dx, y0 + dy), (x0 + s + dx, y0 + s + dy), (x0 + s, y0 + s)], closed=True,
                                        color=c, alpha=0.35 * a))
            u = 0.13
            cube(2.0, 0.5, 9 * u, BLUE, a6)
            txt(ax, 3.9, 1.1, '+', a6, size=22, color=GREY, ha='center')
            cube(4.4, 0.5, 10 * u, TEAL, a6)
            txt(ax, 6.7, 1.1, 'misses', a6, size=16, color=GREY, ha='center')
            cube(7.5, 0.5, 12 * u, RED, a6)
            ax.add_patch(mp.Rectangle((9.0, 0.5), u, u, color=GOLD, alpha=a6))
            txt(ax, 9.25, 0.62, 'by one little cube', a6, size=13, color=GOLD)
            txt(ax, 11.6, 1.6, 'equal exponents: Fermat', a6, size=18, color=YELLOW)


# =====================================================================================================================
# I.4  Birch and Swinnerton-Dyer

S4 = [
    "Then curves.",
    "On an elliptic curve, a few rational points can generate infinitely many more. Draw a line through two of them, and it meets the curve at a third.",
    "Keep going, and new points cascade out along the curve.",
    "How many independent starting points do you need? That number is the rank.",
    "Birch and Swinnerton-Dyer predicted you could read it from a completely different object: a function built by counting the curve's points, prime by prime.",
    "The rank is how flat that function is at one special point. For a curve of rank zero, the function misses zero. Rank one, it passes through. Rank two, it just grazes it.",
    "That is now proved for every elliptic curve over the rational numbers.",
]


def curve37():
    xs = np.linspace(-1.2, 3.6, 2400)
    disc = 1 + 4 * (xs ** 3 - xs)
    ok = disc >= 0
    up = np.where(ok, (-1 + np.sqrt(np.where(ok, disc, 0))) / 2, np.nan)
    dn = np.where(ok, (-1 - np.sqrt(np.where(ok, disc, 0))) / 2, np.nan)
    return xs, up, dn


def scene4(fig, t, B):
    ax = world(fig)
    heading(ax, 'Birch and Swinnerton-Dyer', B.a(0, 0.8))
    d = D()
    if B.on(1) and not B.on(4):
        pa = panel(fig, (0.08, 0.12, 0.62, 0.72), (-1.6, 3.8), (-4.0, 3.2))
        pa.set_xticks([])
        pa.set_yticks([])
        xs, up, dn = curve37()
        a1 = B.a(1, 0.8)
        for Y in (up, dn):
            m = ~np.isnan(Y)
            # the two real pieces
            breaks = np.where(np.diff(m.astype(int)) != 0)[0]
            idx = np.split(np.arange(len(xs)), breaks + 1)
            for seg in idx:
                seg = seg[m[seg]]
                if len(seg) > 1:
                    pa.plot(xs[seg], Y[seg], color=BLUE, lw=2.2, alpha=a1)
        pa.text(3.5, 2.9, r'$y^2+y=x^3-x$', color=BLUE, fontsize=16, ha='right', alpha=a1)
        pts = d['pts37']
        P, Q, R = (0.0, -1.0), (1.0, -1.0), (-1.0, -1.0)
        if B.u(1) > 2.0:
            a = ease((B.u(1) - 2.0) / 0.8)
            for p_ in (P, Q):
                pa.plot([p_[0]], [p_[1]], 'o', ms=10, color=YELLOW, mec=WHITE, mew=0.8, alpha=a)
        if B.u(1) > 4.0:
            f = ease((B.u(1) - 4.0) / 1.5)
            pa.plot([lerp(0, -1.5, f), lerp(1, 3.6, f)], [-1, -1], color=WHITE, lw=1.2, alpha=0.8)
        if B.u(1) > 5.5:
            a = ease((B.u(1) - 5.5) / 0.8)
            pa.plot([R[0]], [R[1]], 'o', ms=9, color=WHITE, alpha=a)
            pa.axhline(-0.5, color=GREY, ls=':', lw=1, alpha=0.6 * a)
            pa.annotate('', (-1, 0), (-1, -1), arrowprops=dict(arrowstyle='->', color=GOLD, lw=1.5, alpha=a))
            pa.plot([-1], [0], 'o', ms=10, color=YELLOW, mec=WHITE, mew=0.8, alpha=a)
        if B.on(2):
            n_show = 3 + int(9 * ease(B.p(2, 4.0)))
            for k, (x, y) in enumerate(pts[:n_show]):
                if -1.6 < x < 3.8 and -4 < y < 3.2:
                    pa.plot([x], [y], 'o', ms=9, color=YELLOW, mec=WHITE, mew=0.6)
                    pa.text(x + 0.06, y + 0.14, f'{k + 1}P', color=GREY, fontsize=10)
        if B.on(3):
            txt(ax, 12.2, 5.8, 'one starting point', B.a(3), size=18, color=YELLOW)
            txt(ax, 12.2, 5.1, 'generates them all:', B.a(3), size=18, color=YELLOW)
            txt(ax, 12.2, 4.2, 'rank one', B.a(3, 1.0), size=28, color=WHITE)
    if B.on(4):
        pa = panel(fig, (0.10, 0.17, 0.78, 0.64), (0.55, 1.45), (-0.08, 0.42))
        pa.axhline(0, color=GREY, lw=1)
        pa.axvline(1.0, color=DIM, lw=1, ls=':')
        pa.set_xlabel('the special point is in the middle', color=GREY, fontsize=13)
        pa.set_yticks([0])
        pa.set_xticks([1.0])
        pa.set_xticklabels([''])
        for k, (lab, col, rk) in enumerate((('11a1', GREEN, 'rank zero'), ('37a1', YELLOW, 'rank one'), ('389a1', RED, 'rank two'))):
            s = np.array(d['L'][lab]['s'])
            v = np.array(d['L'][lab]['v'])
            ak = stagger(B.p(4, 4.0), k, 3, 0.6) if not B.on(5) else 1.0
            X, Y = partial(s, v, ak)
            pa.plot(X, Y, color=col, lw=2.4)
            if ak > 0.95:
                pa.text(s[-1] + 0.005, v[-1], rk, color=col, fontsize=14, va='center')
        if B.on(5):
            for k, (yy, lab) in enumerate(((0.254, 'misses zero'), (0.0, 'passes through'), (0.0, 'grazes it'))):
                ak = stagger(B.p(5, 6.0), k, 3, 0.7)
                pa.plot([1.0], [yy], 'o', ms=10, color=WHITE, alpha=ak)
            pa.text(1.02, 0.285, 'misses zero', color=GREEN, fontsize=13, alpha=stagger(B.p(5, 6.0), 0, 3, 0.7))
            pa.text(1.02, -0.035, 'passes through  ·  grazes', color=WHITE, fontsize=13, alpha=stagger(B.p(5, 6.0), 2, 3, 0.7))
        txt(ax, 8, 8.0 - 0.5, 'a function built from counting points, prime by prime', B.a(4, 1.0), size=17, color=GREY, ha='center')
        if B.on(6):
            txt(ax, 8, 0.4, 'proved for every elliptic curve over the rationals', B.a(6, 1.0), size=20, color=YELLOW, ha='center')


# =====================================================================================================================
# I.5  Yang–Mills

S5 = [
    "Now physics.",
    "Yang–Mills theory is the mathematics behind the strong force, the force that holds atomic nuclei together. Physicists have used it for seventy years.",
    "But nobody had built it as a rigorous mathematical object in four dimensions.",
    "The new proof starts from a grid of tiny squares, each one carrying a twist.",
    "It shows that as the grid gets finer and finer, the theory settles down to a limit, with every property a quantum field theory is required to have.",
    "And the force grows weaker at short distances, just as physicists measured.",
    "The famous second half of the problem, the mass gap, isn't part of it. We'll come back to that.",
]


def twist_field(n, t, rough):
    rng = np.random.default_rng(n)
    i, j = np.meshgrid(np.arange(n) + 0.5, np.arange(n) + 0.5)
    smooth = 1.6 * np.sin(2 * math.pi * (i / n) + 0.4 * t) * np.cos(2 * math.pi * (j / n) - 0.3 * t)
    return smooth + rough * rng.normal(0, 1, (n, n)) * (1 + 0.15 * np.sin(t + i))


def scene5(fig, t, B):
    ax = world(fig)
    heading(ax, 'Yang–Mills exists', B.a(0, 0.8))
    if B.on(1) and not B.on(3):
        a1 = B.a(1, 1.0)
        # a nucleus: three quarks tied by flux tubes
        cx, cy = 8, 4.6
        pts = [(cx + 1.4 * math.cos(a), cy + 1.4 * math.sin(a)) for a in (math.pi / 2, math.pi / 2 + 2.1, math.pi / 2 + 4.2)]
        for k in range(3):
            x1, y1 = pts[k]
            x2, y2 = pts[(k + 1) % 3]
            ww = 0.08 * math.sin(3 * t + k)
            xs = np.linspace(x1, x2, 60)
            ys = np.linspace(y1, y2, 60) + ww * np.sin(np.linspace(0, 3 * math.pi, 60))
            ax.plot(xs, ys, color=YELLOW, lw=4, alpha=0.5 * a1)
        for (x, y), c in zip(pts, (RED, GREEN, BLUE)):
            ax.plot([x], [y], 'o', ms=26, color=c, alpha=a1)
        txt(ax, 8, 1.7, 'the strong force: quarks held by tubes of field', a1, size=17, color=GREY, ha='center')
        if B.on(2):
            txt(ax, 8, 1.1, 'in four dimensions, never built rigorously', B.a(2, 1.0), size=17, color=WHITE, ha='center')
    if B.on(3) and not B.on(5):
        L4 = B.ends[4] - B.starts[4] if B.on(4) else 1
        level = 0 if not B.on(4) else min(3, int(4 * B.u(4) / (0.85 * L4)))
        n = [6, 12, 24, 48][level]
        rough = [0.9, 0.5, 0.25, 0.12][level]
        size = 6.0
        x0, y0 = 1.2, 1.2
        th = twist_field(n, t, rough)
        a3 = B.a(3, 1.0)
        import matplotlib
        cmap = matplotlib.colormaps['twilight']
        for i in range(n):
            for j in range(n):
                c = cmap((th[j, i] / (2 * math.pi)) % 1.0)
                ax.add_patch(__import__('matplotlib').patches.Rectangle((x0 + i * size / n, y0 + j * size / n), size / n * 0.92,
                                                                       size / n * 0.92, color=c, alpha=0.85 * a3))
        if n <= 12:
            for i in range(n):
                for j in range(n):
                    xc, yc = x0 + (i + 0.46) * size / n, y0 + (j + 0.46) * size / n
                    r = 0.32 * size / n
                    ax.plot([xc, xc + r * math.cos(th[j, i])], [yc, yc + r * math.sin(th[j, i])], color=WHITE, lw=1.2, alpha=a3)
        txt(ax, x0 + size / 2, 7.65, 'a grid of tiny squares, each with a twist', a3, size=16, color=GREY, ha='center')
        if B.on(4):
            a4 = B.a(4, 1.0)
            pa = panel(fig, (0.58, 0.18, 0.36, 0.55), (0, 4), (0.55, 1.05))
            pa.set_xticks([0, 1, 2, 3])
            pa.set_xticklabels(['coarse', '', '', 'fine'])
            pa.set_yticks([])
            pa.set_title('one measured quantity, as the grid refines', color=GREY, fontsize=13)
            vals = [0.98, 0.84, 0.795, 0.783]
            k = level + 1
            pa.plot(range(k), vals[:k], 'o-', color=YELLOW, lw=2, ms=8, alpha=a4)
            pa.axhline(0.779, color=GREY, ls=':', lw=1, alpha=a4)
            pa.text(3.9, 0.76, 'the limit', color=GREY, fontsize=12, ha='right', alpha=a4)
            txt(ax, 13.0, 1.0, '(illustration)', a4, size=11, color=DIM, ha='center')
    if B.on(5):
        a5 = B.a(5, 1.0)
        pa = panel(fig, (0.10, 0.18, 0.62, 0.60), (0.5, 100), (0, 0.65))
        pa.set_xscale('log')
        Q = np.logspace(math.log10(0.5), 2, 400)
        lam = 0.25
        alpha_s = 1 / ((11 - 2 * 6 / 3) / (4 * math.pi) * np.log(Q ** 2 / lam ** 2))
        X, Y = partial(np.log10(Q), alpha_s, B.p(5, 3.0))
        pa.plot(10 ** X, Y, color=YELLOW, lw=2.6)
        pa.set_xlabel('energy  (short distances to the right)', color=GREY, fontsize=13)
        pa.set_ylabel('strength of the force', color=GREY, fontsize=13)
        pa.set_yticks([])
        pa.text(80, 0.55, 'weaker at short distances', color=YELLOW, fontsize=15, ha='right', alpha=a5)
        if B.on(6):
            a6 = B.a(6, 1.0)
            ax.text(13.6, 6.6, 'mass gap:\nstill open', color=RED, fontsize=22, ha='center', va='center', alpha=a6,
                    bbox=dict(boxstyle='round,pad=0.4', fc='none', ec=RED, alpha=a6, lw=2))


# =====================================================================================================================
# I.6  Navier–Stokes

S6 = [
    "And fluids.",
    "The Navier–Stokes equations describe water and air.",
    "The question was whether a smooth flow, left completely alone, can ever develop an infinitely sharp spike.",
    "The new claim, which experts are still checking, says yes. There are calm flows, with no outside force, that tighten into a singularity in a finite time.",
]


def scene6(fig, t, B):
    ax = world(fig)
    heading(ax, 'Navier–Stokes', B.a(0, 0.8))
    T0 = B.s(3)
    L3 = B.ends[3] - B.starts[3]
    Tb = T0 + 0.8 * L3                    # the moment of the singularity in the picture
    if B.on(1):
        a1 = B.a(1, 1.0)
        pa = fig.add_axes((0.08, 0.12, 0.58, 0.72))
        pa.set_facecolor(BG)
        pa.set_xlim(-2, 2)
        pa.set_ylim(-1.4, 1.4)
        pa.set_aspect('equal')
        pa.axis('off')
        if B.on(3):
            tau = max(1e-3, (Tb - t) / (Tb - T0))
        else:
            tau = 1.0
        r0 = 0.9 * math.sqrt(tau)
        Y, X = np.mgrid[-1.4:1.4:60j, -2:2:85j]
        R2 = X ** 2 + Y ** 2
        vt = (1 - np.exp(-R2 / r0 ** 2)) / np.maximum(np.sqrt(R2), 1e-3)
        U, V = -Y / np.maximum(np.sqrt(R2), 1e-3) * vt, X / np.maximum(np.sqrt(R2), 1e-3) * vt
        om = np.exp(-R2 / r0 ** 2) / r0 ** 2
        pa.imshow(om, extent=(-2, 2, -1.4, 1.4), origin='lower', cmap='magma', alpha=0.85 * a1, vmin=0, vmax=8)
        pa.streamplot(X, Y, U, V, color=WHITE, density=1.0, linewidth=0.6, arrowsize=0.6)
        if B.on(3) and t >= Tb:
            f = ease((t - Tb) / 0.4) * (1 - ease((t - Tb - 0.6) / 1.0))
            ax.fill_between([0, 16], 0, 9, color=WHITE, alpha=0.9 * f, lw=0)
        txt(ax, 5.5, 0.6, 'illustration: a swirl tightening (the real construction is three-dimensional)', a1, size=11, color=DIM,
            ha='center')
        # the spin meter
        mx = fig.add_axes((0.73, 0.18, 0.2, 0.6))
        mx.set_facecolor(BG)
        mx.set_xlim(0, 1)
        mx.set_ylim(0, 1)
        mx.axis('off')
        level = min(1.0, (1 / max(tau, 1e-3) - 1) / 30.0) if B.on(3) else 0.03
        mx.add_patch(__import__('matplotlib').patches.Rectangle((0.35, 0.05), 0.3, 0.9, fc='none', ec=GREY, lw=1.5, alpha=a1))
        mx.add_patch(__import__('matplotlib').patches.Rectangle((0.35, 0.05), 0.3, 0.9 * level, color=RED, alpha=a1))
        mx.text(0.5, -0.04, 'how hard\nit spins', color=GREY, fontsize=13, ha='center', va='top', alpha=a1)
        if level >= 1:
            mx.text(0.5, 1.0, '∞', color=RED, fontsize=30, ha='center', va='bottom')
    if B.on(2):
        txt(ax, 13.3, 8.35, 'a smooth flow, left alone:', B.a(2, 1.0), size=16, color=GREY, ha='center')
        txt(ax, 13.3, 7.85, 'can it blow up?', B.a(2, 1.0), size=20, color=WHITE, ha='center')
    if B.on(3):
        txt(ax, 13.3, 0.45, 'claimed: yes  (still being checked)', ease((B.u(3) - 1.0) / 1.0), size=16, color=YELLOW, ha='center')


# =====================================================================================================================
# I.7  The question

S7 = [
    "So: primes, sums of powers, curves, the strong force, and fluids, all at once.",
    "Is that a coincidence of timing, or are these really connected?",
    "To find out, we'll open the proofs one by one, and look at what makes each of them work.",
]


def mini(ax, k, x, y, a):
    """Tiny icons of the six results."""
    import matplotlib.patches as mp
    if k == 0:   # zeros on a line
        ax.plot([x, x], [y - 0.6, y + 0.6], color=YELLOW, lw=2, alpha=a)
        for g in (-0.45, -0.15, 0.1, 0.32, 0.5):
            ax.plot([x], [y + g], 'o', ms=4, color=WHITE, alpha=a)
    elif k == 1:  # beads
        for j, c in enumerate((BLUE, TEAL, RED, RED, BLUE)):
            ax.add_patch(mp.Circle((x - 0.5 + 0.25 * j, y), 0.1, color=c, alpha=a))
    elif k == 2:  # curve
        s = np.linspace(-1, 1, 100)
        ax.plot(x + 0.55 * s, y + 0.45 * np.sign(s) * np.sqrt(np.abs(s ** 3 - 0.3 * s + 0.15)), color=BLUE, lw=2, alpha=a)
    elif k == 3:  # grid
        for i in range(4):
            for j in range(4):
                ax.add_patch(mp.Rectangle((x - 0.5 + 0.25 * i, y - 0.5 + 0.25 * j), 0.22, 0.22, color=PURPLE if (i + j) % 2 else TEAL,
                                          alpha=0.8 * a))
    elif k == 4:  # vortex
        gx, gy = spiral(x, y, 0.55, turns=3)
        ax.plot(gx, gy, color=RED, lw=1.8, alpha=a)
    elif k == 5:  # cubes
        for j, s in enumerate((0.35, 0.4, 0.5)):
            ax.add_patch(mp.Rectangle((x - 0.7 + 0.5 * j, y - 0.3), s, s, color=(BLUE, TEAL, RED)[j], alpha=0.7 * a))


def scene7(fig, t, B):
    ax = world(fig)
    labels = ['Riemann', 'abc', 'Birch–Swinnerton-Dyer', 'Yang–Mills', 'Navier–Stokes', 'Beal and Fermat']
    pos = [(8 + 4.6 * math.cos(math.pi / 2 + 2 * math.pi * k / 6), 4.85 + 2.7 * math.sin(math.pi / 2 + 2 * math.pi * k / 6)) for k in range(6)]
    for k, (x, y) in enumerate(pos):
        ak = stagger(B.p(0, 3.5), k, 6, 0.6)
        mini(ax, k, x, y + 0.15, ak)
        txt(ax, x, y - 0.75, labels[k], ak, size=14, color=WHITE, ha='center')
    if B.on(1):
        rng = np.random.default_rng(5)
        pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
        for n, (i, j) in enumerate(pairs):
            ak = stagger(B.p(1, 3.0), n, len(pairs), 0.8) * 0.35
            (x1, y1), (x2, y2) = pos[i], pos[j]
            mx, my = (x1 + x2) / 2 + rng.normal(0, 0.6), (y1 + y2) / 2 + rng.normal(0, 0.6)
            s = np.linspace(0, 1, 40)
            ax.plot((1 - s) ** 2 * x1 + 2 * s * (1 - s) * mx + s ** 2 * x2, (1 - s) ** 2 * y1 + 2 * s * (1 - s) * my + s ** 2 * y2,
                    color=GOLD, lw=1, alpha=ak)
        txt(ax, 8, 4.85, '?', B.a(1, 1.0), size=60, color=YELLOW, ha='center')
    if B.on(2):
        txt(ax, 8, 0.45, 'next: how they were proved', B.a(2, 1.0), size=18, color=GREY, ha='center')


SCENES = {1: ('scene1', S1), 2: ('scene2', S2), 3: ('scene3', S3), 4: ('scene4', S4), 5: ('scene5', S5), 6: ('scene6', S6),
          7: ('scene7', S7)}


def compute_data(work):
    """Zeta zeros, the smooth guess li, abc triples, L-functions of three curves, multiples of a point on 37a1."""
    path = os.path.join(work, 'part1_data.json')
    if os.path.exists(path):
        return
    import mpmath
    from sage.all import EllipticCurve
    out = {'zeros': [float(mpmath.zetazero(k).imag) for k in range(1, 101)]}
    lx = np.concatenate([np.linspace(2, 10000, 1500), np.linspace(10000, 100000, 1500)[1:]])
    out['li_x'] = lx.tolist()
    out['li_y'] = [float(mpmath.li(x)) for x in lx]
    # abc triples with c <= 3000, a < b, coprime
    N = 3000
    rad = np.ones(N + 1, dtype=np.int64)
    for p in primes_upto(N):
        rad[p::p] *= p
    rows = []
    rng = np.random.default_rng(1)
    for c in range(3, N + 1):
        a = np.arange(1, (c + 1) // 2)
        b = c - a
        ok = np.gcd(a, b) == 1
        a, b = a[ok], b[ok]
        r = rad[a] * rad[b] * rad[c]
        q = math.log(c) / np.log(r)
        keep = (q > 1) | (rng.random(len(a)) < 0.012)
        for ai, ri, qi in zip(a[keep], r[keep], q[keep]):
            rows.append((math.log(ri), math.log(c), float(qi)))
    rng.shuffle(rows)
    out['abc'] = rows
    out['L'] = {}
    for lab in ('11a1', '37a1', '389a1'):
        E = EllipticCurve(lab)
        L = E.lseries().dokchitser()
        s = np.linspace(0.6, 1.4, 81)
        out['L'][lab] = {'s': s.tolist(), 'v': [float(L(float(x))) for x in s]}
    E = EllipticCurve('37a1')
    P = E(0, -1)
    pts = []
    for n in range(1, 13):
        x, y = (n * P).xy()
        pts.append((float(x), float(y)))
    out['pts37'] = pts
    with open(path, 'w') as fh:
        json.dump(out, fh)
    print('data written', len(rows), 'abc points', flush=True)


if __name__ == '__main__':
    work = sys.argv[1]
    os.makedirs(work, exist_ok=True)
    os.environ['EXPLAINER_WORK'] = work
    compute_data(work)
    import engine
    which = [int(x) for x in sys.argv[2:]] or sorted(SCENES)
    outs = []
    for k in which:
        name, beats = SCENES[k]
        out, starts = engine.render_scene('part1', name, beats, work, captions=False)
        outs.append(out)
    if len(outs) > 1:
        engine.join(outs, os.path.join(work, 'part1_' + '_'.join(map(str, which)) + '.mp4'))
