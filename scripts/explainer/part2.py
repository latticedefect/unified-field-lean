"""Part II of the animated cut: how they were proved (STORYBOARD_3B1B.md, Part II): the seesaw, the code, the geometric tensor,
then the proofs one by one.

  /usr/local/bin/sage -python scripts/explainer/part2.py <workdir> [scene numbers 1-11]
"""
import math, os, sys
from functools import lru_cache
import numpy as np
import matplotlib.patches as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from anim import (BG, WHITE, GREY, DIM, BLUE, YELLOW, GREEN, RED, TEAL, GOLD, PURPLE, ease, ease_out, lerp, world, panel, txt,  # noqa: E402
                  partial, stagger, mix)
from part1 import heading, primes_upto  # noqa: E402

PHI = (1 + 5 ** 0.5) / 2


def seesaw(ax, cx, cy, vals, labels, shown, a, width=10.0, scale=0.9, tilt_gain=0.05, value_labels=None):
    """A beam on a pivot; at each peg a bar of height vals[k] (up or down); the beam tilts with the sum of the shown bars."""
    n = len(vals)
    s = sum(vals[k] * min(1.0, max(0.0, shown - k)) for k in range(n))
    th = math.atan(tilt_gain * s)
    ax.add_patch(mp.Polygon([(cx - 0.35, cy - 0.6), (cx + 0.35, cy - 0.6), (cx, cy)], closed=True, color=GREY, alpha=a))
    xs = np.linspace(-width / 2, width / 2, n)
    bx = cx + xs * math.cos(th)
    by = cy + xs * math.sin(th)
    ax.plot([cx - width / 2 * math.cos(th) - 0.3, cx + width / 2 * math.cos(th) + 0.3],
            [cy - width / 2 * math.sin(th), cy + width / 2 * math.sin(th)], color=WHITE, lw=3, alpha=a)
    for k in range(n):
        f = min(1.0, max(0.0, shown - k))
        if f <= 0:
            continue
        h = vals[k] * scale * ease(f)
        col = GOLD if vals[k] > 0 else BLUE
        ax.add_patch(mp.Rectangle((bx[k] - 0.3, by[k] + min(0, h)), 0.6, abs(h), color=col, alpha=0.85 * a))
        ax.text(bx[k], by[k] - 0.35 - (abs(h) if h < 0 else 0), labels[k], color=WHITE, fontsize=16, ha='center', va='top', alpha=a * f)
        if value_labels:
            ax.text(bx[k], by[k] + (h + 0.25 if h > 0 else 0.25), value_labels[k], color=GREY, fontsize=12, ha='center', alpha=a * f)
    return th


# =====================================================================================================================
# II.1  The shape of a global proof

S1 = [
    "Before we open any single proof, here's a pattern to watch for.",
    "Every fraction has a size at each prime. Being divisible by a prime makes it small there, and having that prime underneath makes it big.",
    "It also has its ordinary size, the one we usually mean.",
    "Multiply all of those sizes together, and you always get exactly one. Nothing is gained at one place that isn't lost at another.",
    "Keep this seesaw in mind. The proofs keep ending on it.",
]

X12 = [math.log(1 / 4), math.log(1 / 3), math.log(5), math.log(7), math.log(12 / 35)]


def scene1(fig, t, B):
    ax = world(fig)
    heading(ax, 'The shape of a global proof', B.a(0, 0.8))
    txt(ax, 8, 7.2, r'$\frac{12}{35}$', B.a(1, 0.8), size=44, color=WHITE, ha='center')
    shown = 0.0
    if B.on(1):
        shown = 4.0 * ease(B.p(1, 6.0))
    if B.on(2):
        shown = 4.0 + ease(B.p(2, 2.0))
    labs = ['at 2', 'at 3', 'at 5', 'at 7', 'ordinary']
    vl = ['1/4', '1/3', '5', '7', '12/35']
    th = seesaw(ax, 8, 3.6, X12, labs, shown, B.a(1, 0.8), value_labels=vl)
    if B.on(1):
        txt(ax, 13.6, 7.2, 'small where it is divisible,', B.a(1, 1.0), size=14, color=BLUE, ha='center')
        txt(ax, 13.6, 6.75, 'big where the prime is underneath', B.a(1, 1.0), size=14, color=GOLD, ha='center')
    if B.on(3):
        a3 = B.a(3, 1.0)
        lev = abs(th) < 0.01
        txt(ax, 8, 1.4, 'multiply them all:  exactly one', a3, size=24, color=YELLOW, ha='center')
        if lev:
            txt(ax, 8, 0.75, 'the seesaw is level', a3, size=15, color=GREY, ha='center')
    if B.on(4):
        txt(ax, 2.2, 6.0, 'every global proof\nends on a balance', B.a(4, 1.0), size=18, color=WHITE, ha='center')


# =====================================================================================================================
# II.2  The code

S2 = [
    "To see how these proofs work, we need two ingredients. The first is a code.",
    "Start with the simplest piece of information there is: one bit. Its sign table is a tiny square: plus everywhere, except a minus where both switches are on.",
    "Now copy the square into a bigger one, with a sign-flipped copy in one corner. And again. And again.",
    "Read each row as a string of bits. These are codewords, and any two of them disagree in at least four places, so a couple of errors can't turn one into another. Three steps in, this is the extended Hamming code.",
    "Turn the codewords into points in eight dimensions, fill in around them, and you get the E eight lattice. Here are its shortest vectors, seen from just the right angle.",
    "One level up, a longer code, the Golay code, gives the Leech lattice in twenty-four dimensions. Everything here grows out of one bit.",
]


def hadamard(k):
    H = np.array([[1]])
    for _ in range(k):
        H = np.block([[H, H], [H, -H]])
    return H


@lru_cache(maxsize=None)
def e8_coxeter():
    """The 240 roots of E8 projected to its Coxeter plane, with their ring index."""
    roots = []
    import itertools
    for i, j in itertools.combinations(range(8), 2):
        for si in (1, -1):
            for sj in (1, -1):
                v = np.zeros(8)
                v[i], v[j] = si, sj
                roots.append(v)
    for signs in itertools.product((0.5, -0.5), repeat=8):
        if sum(1 for s in signs if s < 0) % 2 == 0:
            roots.append(np.array(signs))
    R = np.array(roots)
    simple = [0.5 * np.array([1, -1, -1, -1, -1, -1, -1, 1.0])]
    e = np.eye(8)
    simple.append(e[0] + e[1])
    for k in range(6):
        simple.append(e[k + 1] - e[k])
    C = np.eye(8)
    for a in simple:
        C = C @ (np.eye(8) - 2 * np.outer(a, a) / (a @ a))
    w, V = np.linalg.eig(C)
    k = int(np.argmin(np.abs(np.angle(w) - 2 * math.pi / 30)))
    v = V[:, k]
    u1, u2 = np.real(v), np.imag(v)
    u1 /= np.linalg.norm(u1)
    u2 -= (u2 @ u1) * u1
    u2 /= np.linalg.norm(u2)
    P = np.stack([R @ u1, R @ u2], axis=1)
    r = np.round(np.hypot(P[:, 0], P[:, 1]), 4)
    rings = np.searchsorted(np.unique(r), r)
    return P, rings, len(R)


@lru_cache(maxsize=None)
def golay_generator():
    """The extended Golay code: generator [I | J − A], A the adjacency matrix of the icosahedron."""
    pts = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            pts += [(0, s1, s2 * PHI), (s1, s2 * PHI, 0), (s2 * PHI, 0, s1)]
    P = np.array(pts, float)
    D = np.linalg.norm(P[:, None] - P[None], axis=2)
    A = (np.abs(D - 2) < 1e-9).astype(int)
    Bm = 1 - A
    return np.hstack([np.eye(12, dtype=int), Bm])


def tile_matrix(ax, M, x0, y0, cell, a, cols=(GOLD, BLUE), signs=True, highlight_row=None):
    n, m = M.shape
    for i in range(n):
        for j in range(m):
            v = M[i, j]
            c = cols[0] if v > 0 else cols[1]
            al = a * (1.0 if highlight_row is None or highlight_row == i else 0.35)
            ax.add_patch(mp.Rectangle((x0 + j * cell, y0 - (i + 1) * cell), cell * 0.92, cell * 0.92, color=c, alpha=al))
            if signs and cell > 0.35:
                ax.text(x0 + (j + 0.46) * cell, y0 - (i + 0.54) * cell, '+' if v > 0 else '−', color=BG, fontsize=13 if cell > 0.6 else 9,
                        ha='center', va='center', alpha=al, fontweight='bold')


def scene2(fig, t, B):
    ax = world(fig)
    heading(ax, 'Ingredient one: a code', B.a(0, 0.8))
    if B.on(1) and not B.on(4):
        # the one bit, then its doublings
        level = 1
        if B.on(2):
            level = 1 + min(2, int(3 * B.u(2) / (0.85 * (B.ends[2] - B.starts[2]))))
        H = hadamard(level)
        n = H.shape[0]
        cell = {2: 1.1, 4: 0.8, 8: 0.6}[n]
        x0, y0 = 1.3, 7.3
        tile_matrix(ax, H, x0, y0, cell, B.a(1, 0.8))
        if level == 1:
            txt(ax, x0 - 0.2, y0 - 0.55, 'off', B.a(1), size=13, color=GREY, ha='right')
            txt(ax, x0 - 0.2, y0 - 1.65, 'on', B.a(1), size=13, color=GREY, ha='right')
            txt(ax, x0 + 0.5, y0 + 0.3, 'off', B.a(1), size=13, color=GREY, ha='center')
            txt(ax, x0 + 1.6, y0 + 0.3, 'on', B.a(1), size=13, color=GREY, ha='center')
        if B.on(3):
            # rows as codewords, with mismatches between two of them
            a3 = B.a(3, 1.0)
            k = int(B.u(3) / 1.2) % 8
            words = (H < 0).astype(int)
            ys = y0 - 0.2
            for r in range(8):
                s = ''.join(str(b) for b in words[r])
                ax.text(7.2, ys - r * 0.6, s, color=WHITE if r in (k, (k + 3) % 8) else GREY, fontsize=19, family='DejaVu Sans Mono',
                        alpha=a3, va='center')
            w1, w2 = words[k], words[(k + 3) % 8]
            for j in range(8):
                if w1[j] != w2[j]:
                    ax.add_patch(mp.Rectangle((7.17 + j * 0.322, ys - 8 * 0.6 + 0.1), 0.28, 0.08, color=RED, alpha=a3))
            txt(ax, 7.2, ys - 8 * 0.6 - 0.45, 'two rows always differ in at least four places', a3, size=14, color=RED)
            txt(ax, 7.2, ys + 0.75, 'the extended Hamming code', a3, size=20, color=YELLOW)
    if B.on(4) and not B.on(5):
        P, rings, n = e8_coxeter()
        a4 = B.a(4, 1.2)
        cols = [BLUE, TEAL, GREEN, YELLOW, GOLD, RED, PURPLE, WHITE]
        rot = 0.05 * t
        Rm = np.array([[math.cos(rot), -math.sin(rot)], [math.sin(rot), math.cos(rot)]])
        Q = P @ Rm.T
        sc = 3.3 / np.max(np.hypot(Q[:, 0], Q[:, 1]))
        grow = ease(B.p(4, 3.0))
        for i in range(len(Q)):
            x, y = 8 + sc * Q[i, 0] * grow, 4.3 + sc * Q[i, 1] * grow
            ax.plot([x], [y], 'o', ms=5, color=cols[rings[i] % 8], alpha=a4)
        txt(ax, 8, 0.45, f'the {n} shortest vectors of E8, in its Coxeter plane', a4, size=15, color=GREY, ha='center')
    if B.on(5):
        a5 = B.a(5, 1.0)
        G = golay_generator()
        tile_matrix(ax, G * 2 - 1, 1.0, 7.0, 0.42, a5, cols=(GOLD, '#1f2a3a'), signs=False)
        txt(ax, 1.0, 1.6, 'the Golay code: twelve words of length twenty-four generate it', a5, size=15, color=GREY)
        txt(ax, 12.8, 4.6, 'the Leech lattice', a5, size=24, color=YELLOW, ha='center')
        txt(ax, 12.8, 4.0, 'twenty-four dimensions', a5, size=15, color=GREY, ha='center')
        txt(ax, 8, 0.6, 'everything here grows out of one bit', ease((B.u(5) - 3.5) / 1.0), size=18, color=WHITE, ha='center')


# =====================================================================================================================
# II.3  The geometric tensor

S3 = [
    "The second ingredient is a geometric tensor.",
    "A tensor is just a box of numbers with legs, one leg for each index. Plug two tensors together, leg to leg, and you get a new one.",
    "The new idea in these proofs is to pin every leg to a point in the plane. A tensor becomes a constellation: data laid out in space.",
    "And our code fits right in. Put one copy of the bit's sign table at each of a few points, and the whole code is a tensor of exactly this kind, one bit sitting at each site.",
    "This is the object the proofs put a price on. And the code behaves beautifully under that price. Transforming by it never makes the price go up. At every odd prime it changes nothing, and at the prime two it costs one small notch per bit.",
]


def node(ax, x, y, legs, a, color=TEAL, r=0.35, leg_len=0.8, label=None):
    ax.add_patch(mp.Circle((x, y), r, color=color, alpha=a))
    ends = []
    for ang in legs:
        ex, ey = x + (r + leg_len) * math.cos(ang), y + (r + leg_len) * math.sin(ang)
        ax.plot([x + r * math.cos(ang), ex], [y + r * math.sin(ang), ey], color=WHITE, lw=2, alpha=a)
        ends.append((ex, ey))
    if label:
        ax.text(x, y, label, color=BG, fontsize=13, ha='center', va='center', alpha=a, fontweight='bold')
    return ends


SITES = [(9.0, 5.8), (11.6, 3.4), (13.4, 6.2), (8.6, 2.6), (12.2, 7.6)]


def scene3(fig, t, B):
    ax = world(fig)
    heading(ax, 'Ingredient two: a geometric tensor', B.a(0, 0.8))
    if B.on(1) and not B.on(2):
        a1 = B.a(1, 0.8)
        j = ease((B.u(1) - 3.0) / 2.0)
        x1, x2 = lerp(5.0, 6.6, j), lerp(11.0, 9.4, j)
        node(ax, x1, 4.5, [math.pi * 0.75, math.pi, math.pi * 1.25, 0], a1, color=TEAL, label='T')
        node(ax, x2, 4.5, [math.pi, 0.4, -0.4], a1, color=PURPLE, label='S')
        if j >= 1:
            txt(ax, 8, 2.6, 'joined leg to leg: a new tensor', a1, size=16, color=GREY, ha='center')
        txt(ax, 8, 7.2, 'a box of numbers with legs', a1, size=18, color=WHITE, ha='center')
    if B.on(2):
        a2 = B.a(2, 0.8)
        # the plane
        for gx in np.arange(7.5, 15.5, 1.0):
            ax.plot([gx, gx], [1.6, 8.0], color='#1b2130', lw=1, alpha=a2)
        for gy in np.arange(1.6, 8.5, 1.0):
            ax.plot([7.5, 15.0], [gy, gy], color='#1b2130', lw=1, alpha=a2)
        txt(ax, 11.25, 1.1, 'the plane', a2, size=13, color=GREY, ha='center')
        f = ease(B.p(2, 3.0))
        if not B.on(3):
            # a tensor's legs fly to points of the plane
            src = (3.5, 4.5)
            node(ax, src[0], src[1], [], a2, color=TEAL, label='T')
            for k, (sx, sy) in enumerate(SITES[:4]):
                ex, ey = lerp(src[0] + 0.6 * math.cos(k * 1.6), sx, f), lerp(src[1] + 0.6 * math.sin(k * 1.6), sy, f)
                ax.plot([src[0], ex], [src[1], ey], color=WHITE, lw=1.4, alpha=0.6 * a2)
                ax.plot([ex], [ey], 'o', ms=10, color=YELLOW, alpha=a2)
            txt(ax, 3.5, 2.6, 'each leg pinned to a point', a2, size=15, color=WHITE, ha='center')
    if B.on(3):
        a3 = B.a(3, 1.0)
        for k, (sx, sy) in enumerate(SITES[:3]):
            ak = stagger(B.p(3, 3.0), k, 3, 0.6)
            tile_matrix(ax, hadamard(1), sx - 0.55, sy + 0.55, 0.55, ak, signs=True)
            ax.text(sx, sy - 0.85, f'bit {k + 1}', color=GREY, fontsize=12, ha='center', alpha=ak)
        txt(ax, 3.6, 6.2, 'the code, laid out:', a3, size=17, color=WHITE, ha='center')
        txt(ax, 3.6, 5.6, 'one bit at each site', a3, size=17, color=YELLOW, ha='center')
    if B.on(4):
        a4 = B.a(4, 1.0)
        # three meters: one odd prime unchanged, the prime two dips one notch per bit, never up
        for k, (lab, col, drop) in enumerate((('odd prime', TEAL, 0), ('the prime two', GOLD, 3), ('it never goes up', GREY, None))):
            if drop is None:
                txt(ax, 3.6, 2.0, lab, a4, size=16, color=WHITE, ha='center')
                continue
            x0 = 1.6 + 2.4 * k
            ax.add_patch(mp.Rectangle((x0, 2.6), 0.7, 2.4, fc='none', ec=GREY, lw=1.5, alpha=a4))
            lvl = 2.2 - (0.45 * drop * ease(B.p(4, 4.0)) if drop else 0)
            ax.add_patch(mp.Rectangle((x0, 2.6), 0.7, lvl, color=col, alpha=a4))
            for nn in range(1, 4):
                ax.plot([x0 - 0.1, x0], [2.6 + 2.2 - 0.45 * nn] * 2, color=GREY, lw=1, alpha=a4 * (1 if drop else 0))
            ax.text(x0 + 0.35, 5.3, lab, color=col, fontsize=13, ha='center', alpha=a4)
        txt(ax, 11.25, 0.45, 'the object the proofs put a price on', a4, size=16, color=YELLOW, ha='center')


# =====================================================================================================================
# II.4  The price (OpenAI)

S4 = [
    "OpenAI's proofs of the Riemann hypothesis, of abc, and of a batch of results about transcendental numbers share one engine.",
    "They put a price on these constellations. Shine a light from one direction, and see how far the constellation reaches. Do it from every direction, and add it all up: that total reach, scaled by a fixed factor, is the price.",
    "It behaves like an honest price. Combine two constellations, and the prices add. Tie loose ends together, and the price never goes up. Spread the points out, and the price grows in proportion.",
    "The key fact is that such a price exists on every number system, and it balances on the seesaw, at every prime and at infinity.",
    "Riemann, abc and the transcendence results are all one call to that same fact.",
]

PTS = np.array([[-1.6, -0.6], [-0.4, 1.4], [1.3, 1.0], [1.7, -0.7], [0.2, -1.5], [-0.9, 0.3], [0.6, 0.2]])


def support(P, th):
    u = np.array([math.cos(th), math.sin(th)])
    return float(np.max(P @ u))


def hull(P):
    from scipy.spatial import ConvexHull
    h = ConvexHull(P)
    return P[h.vertices]


def scene4(fig, t, B):
    ax = world(fig)
    heading(ax, 'Riemann, abc, transcendence: one price', B.a(0, 0.8))
    cx, cy = 5.0, 4.4
    P = PTS
    if B.on(0):
        for k, (x, y) in enumerate(P):
            ax.plot([cx + x], [cy + y], 'o', ms=11, color=YELLOW, alpha=B.a(0, 1.0))
            for ang in (0.6 + k, 2.4 + k):
                ax.plot([cx + x, cx + x + 0.3 * math.cos(ang)], [cy + y, cy + y + 0.3 * math.sin(ang)], color=WHITE, lw=1, alpha=0.6 * B.a(0, 1.0))
    if B.on(1) and not B.on(2):
        L = B.ends[1] - B.starts[1]
        sweep = 2 * math.pi * ease(B.u(1) / (0.85 * L))
        th = sweep
        h = support(P, th)
        u = np.array([math.cos(th), math.sin(th)])
        # the light, and the support line where the constellation ends in that direction
        ax.annotate('', (cx + 2.9 * u[0], cy + 2.9 * u[1]), (cx + 3.8 * u[0], cy + 3.8 * u[1]), arrowprops=dict(arrowstyle='<-', color=WHITE, lw=2))
        nrm = np.array([-u[1], u[0]])
        p0 = np.array([cx, cy]) + h * u
        ax.plot([p0[0] - 2.4 * nrm[0], p0[0] + 2.4 * nrm[0]], [p0[1] - 2.4 * nrm[1], p0[1] + 2.4 * nrm[1]], color=TEAL, lw=1.5)
        ax.plot([cx, p0[0]], [cy, p0[1]], color=GOLD, lw=2.5)
        # the envelope of support lines so far: the rubber band appears
        ths = np.linspace(0, sweep, max(2, int(120 * sweep / (2 * math.pi))))
        H = hull(P)
        for k in range(len(H)):
            a1, a2 = H[k], H[(k + 1) % len(H)]
            d = a2 - a1
            nn = np.array([d[1], -d[0]])
            ang = math.atan2(nn[1], nn[0]) % (2 * math.pi)
            if ang <= sweep:
                ax.plot([cx + a1[0], cx + a2[0]], [cy + a1[1], cy + a2[1]], color=TEAL, lw=2, alpha=0.7)
        # the running average of the reach
        pa = panel(fig, (0.58, 0.30, 0.36, 0.45), (0, 2 * math.pi), (0, 2.6))
        pa.set_xticks([0, math.pi, 2 * math.pi])
        pa.set_xticklabels(['', 'direction', ''])
        pa.set_yticks([])
        hs = [support(P, x) for x in ths]
        pa.plot(ths, hs, color=GOLD, lw=2)
        avg = float(np.mean(hs)) if len(hs) > 1 else hs[0]
        pa.axhline(avg, color=YELLOW, ls='--', lw=1.4)
        pa.set_title('how far it reaches, direction by direction', color=GREY, fontsize=13)
        pa.text(2 * math.pi * 0.98, avg + 0.1, 'average so far', color=YELLOW, fontsize=12, ha='right')
    if B.on(2) and not B.on(3):
        a2 = B.a(2, 1.0)
        H = hull(P)
        per = lambda Q: float(np.sum(np.hypot(*(np.roll(Q, -1, 0) - Q).T)))
        for k in range(len(H)):
            a1_, a2_ = H[k], H[(k + 1) % len(H)]
            ax.plot([cx + a1_[0], cx + a2_[0]], [cy + a1_[1], cy + a2_[1]], color=TEAL, lw=2, alpha=a2)
        u = B.u(2)
        # three laws, one after another
        laws = [('combine: prices add', 0.0), ('tie off: never up', 3.5), ('spread out: in proportion', 6.5)]
        for k, (lab, t0) in enumerate(laws):
            txt(ax, 11.6, 6.6 - 1.4 * k, lab, ease((u - t0) / 0.8), size=18, color=WHITE, ha='center')
        base = per(H) / 2
        bars = [(base, base * 0.8, base * 1.8, 'add'), (base, base * 0.75, None, 'down'), (base, None, None, 'scale')]
        # combine
        f0 = ease(u / 2.0)
        ax.add_patch(mp.Rectangle((9.3, 5.8), 0.5 * base * 0.6, 0.35, color=GOLD, alpha=a2))
        ax.add_patch(mp.Rectangle((9.3 + 0.5 * base * 0.6, 5.8), 0.5 * base * 0.48 * f0, 0.35, color=YELLOW, alpha=a2 * f0))
        # tie off
        f1 = ease((u - 3.5) / 2.0)
        ax.add_patch(mp.Rectangle((9.3, 4.4), 0.5 * base * lerp(0.6, 0.45, f1), 0.35, color=GOLD, alpha=a2 * ease((u - 3.5) / 0.5)))
        # spread
        f2 = ease((u - 6.5) / 2.0)
        sc = lerp(1.0, 1.5, f2)
        ax.add_patch(mp.Rectangle((9.3, 3.0), 0.5 * base * 0.6 * sc, 0.35, color=GOLD, alpha=a2 * ease((u - 6.5) / 0.5)))
        if f2 > 0:
            for (x, y) in P:
                ax.plot([cx + sc * x], [cy + sc * y], 'o', ms=6, color=WHITE, alpha=0.5 * f2)
    if B.on(3) and not B.on(4):
        a3 = B.a(3, 1.0)
        seesaw(ax, 11.5, 3.6, [-0.9, 1.3, -0.7, 0.8, -0.5], ['2', '3', '5', '7', '∞'], 5 * ease(B.p(3, 4.0)), a3, width=6.0,
               tilt_gain=0.08)
        txt(ax, 11.5, 6.9, 'the price balances at every place,', a3, size=16, color=WHITE, ha='center')
        txt(ax, 11.5, 6.4, 'on every number system', a3, size=16, color=YELLOW, ha='center')
    if B.on(4):
        a4 = B.a(4, 1.0)
        for k, lab in enumerate(['Riemann', 'abc', 'transcendence']):
            y = 6.6 - 1.4 * k
            s = np.linspace(0, 1, 60)
            xs = 9.2 + 4.0 * s
            ys = y + (4.6 - y) * ease(np.clip((s - 0.2) / 0.6, 0, 1))
            X, Y = partial(xs, ys, ease(B.p(4, 3.0)))
            ax.plot(X, Y, color=[BLUE, RED, GREEN][k], lw=3, alpha=a4)
            txt(ax, 9.0, y, lab, a4, size=16, color=WHITE, ha='right')
        txt(ax, 13.6, 4.6, 'one lemma', ease((B.u(4) - 2.5) / 1.0), size=20, color=YELLOW, ha='left')


# =====================================================================================================================
# II.5  Alpöge: the same price

S5 = [
    "Levent Alpöge proved the Riemann hypothesis independently, together with Artin's conjecture and dozens of related statements.",
    "His proof defines its price differently: half the length of the rubber band around the points.",
    "It looks like a different idea. But add up the reach over every direction, and you get exactly the length of the band. Take half of each, and the two prices agree: two definitions, one number.",
    "Then his proof measures a lattice at every prime and at infinity, and checks that the measurements balance.",
    "Two proofs, written independently, running on the same engine.",
]


def scene5(fig, t, B):
    ax = world(fig)
    heading(ax, "Alpöge's proof: the same price", B.a(0, 0.8))
    P = PTS
    H = hull(P)
    per = float(np.sum(np.hypot(*(np.roll(H, -1, 0) - H).T)))
    if B.on(1) and not B.on(3):
        for side, (cx, lab, col) in enumerate(((4.2, 'half the total reach', GOLD), (11.8, 'half the band', TEAL))):
            a = B.a(1, 0.8) if side == 1 or B.on(2) else (B.a(1, 0.8) if side == 1 else 0)
            if side == 0 and not B.on(2):
                continue
            cy = 4.8
            for (x, y) in P:
                ax.plot([cx + x], [cy + y], 'o', ms=9, color=YELLOW, alpha=a)
            if side == 1:
                f = ease(B.p(1, 3.0))
                Hc = np.vstack([H, H[:1]])
                X, Y = partial(cx + Hc[:, 0], cy + Hc[:, 1], f)
                ax.plot(X, Y, color=TEAL, lw=2.5, alpha=a)
                val = per / 2 * f
            else:
                L = B.ends[2] - B.starts[2]
                sweep = 2 * math.pi * ease(B.u(2) / (0.7 * L))
                ths = np.linspace(0, max(sweep, 1e-3), 200)
                hs = np.array([support(P, x) for x in ths])
                # the reach direction by direction, as a ring growing round
                ax.plot(cx + hs * np.cos(ths), cy + hs * np.sin(ths), color=GOLD, lw=1.5, alpha=a)
                th = sweep
                u = np.array([math.cos(th), math.sin(th)])
                hh = support(P, th)
                ax.plot([cx, cx + hh * u[0]], [cy, cy + hh * u[1]], color=GOLD, lw=2.5, alpha=a)
                val = 0.5 * float(np.trapezoid(hs, ths)) if sweep > 1e-3 else 0.0
            # the meter
            ax.add_patch(mp.Rectangle((cx - 1.8, 1.2), 3.6, 0.45, fc='none', ec=GREY, lw=1.2, alpha=a))
            ax.add_patch(mp.Rectangle((cx - 1.8, 1.2), 3.6 * val / (per / 2 * 1.05), 0.45, color=col, alpha=a))
            txt(ax, cx, 2.1, lab, a, size=16, color=col, ha='center')
            txt(ax, cx, 0.7, f'{val:.4f}', a, size=14, color=WHITE, ha='center', family='DejaVu Sans Mono')
        if B.on(2) and B.u(2) > 0.75 * (B.ends[2] - B.starts[2]):
            txt(ax, 8, 7.6, 'the same number', ease((B.u(2) - 0.75 * (B.ends[2] - B.starts[2])) / 0.6), size=24, color=YELLOW, ha='center')
    if B.on(3):
        a3 = B.a(3, 1.0)
        seesaw(ax, 8, 4.0, [0.9, -0.6, 1.1, -0.8, -0.6], ['at 2', 'at 3', 'at 5', 'at 7', 'at ∞'], 5 * ease(B.p(3, 4.0)), a3,
               width=9.0, tilt_gain=0.08)
        txt(ax, 8, 7.1, 'a lattice, measured at every place', a3, size=18, color=WHITE, ha='center')
    if B.on(4):
        txt(ax, 8, 1.2, 'written independently: one engine', B.a(4, 1.0), size=22, color=YELLOW, ha='center')


# =====================================================================================================================
# II.6  GRH for Dirichlet

S6 = [
    "The generalised Riemann hypothesis, for the functions that count primes in arithmetic progressions, has its own proof.",
    "It builds a chain of lattices, running between two kinds of geometry: one round and closed, one saddle-shaped and open.",
    "The volume of the whole chain is pinned, from above and from below.",
    "And that pinning is what forces the zeros onto the line. Each link of the chain is a step of the kind we'll meet in Part three.",
]


def scene6(fig, t, B):
    ax = world(fig)
    heading(ax, 'GRH for Dirichlet: a chain pinned at both ends', B.a(0, 0.8))
    if B.on(0) and not B.on(1):
        # primes in two progressions, racing evenly
        a0 = B.a(0, 0.8)
        P = primes_upto(20000)
        N = int(lerp(50, 20000, ease(B.p(0, 6.0))))
        pp = P[(P <= N) & (P > 2)]
        c1 = np.cumsum(pp % 4 == 1)
        c3 = np.cumsum(pp % 4 == 3)
        pa = panel(fig, (0.10, 0.14, 0.80, 0.64), (0, 20000), (0, 1200))
        pa.plot(pp, c1, color=GOLD, lw=2)
        pa.plot(pp, c3, color=BLUE, lw=2)
        pa.set_xlabel('up to this number', color=GREY, fontsize=13)
        pa.text(19500, 1150, 'primes one more than a multiple of four', color=GOLD, fontsize=13, ha='right', alpha=a0)
        pa.text(19500, 1080, 'primes one less than a multiple of four', color=BLUE, fontsize=13, ha='right', alpha=a0)
    if B.on(1):
        a1 = B.a(1, 1.0)
        # left: a sphere (round, closed); right: a saddle (open); a chain of links between
        th = np.linspace(0, 2 * math.pi, 100)
        ax.plot(2.4 + 1.2 * np.cos(th), 4.6 + 1.2 * np.sin(th), color=TEAL, lw=2, alpha=a1)
        ax.plot(2.4 + 1.2 * np.cos(th), 4.6 + 0.35 * np.sin(th), color=TEAL, lw=1, alpha=0.6 * a1)
        txt(ax, 2.4, 2.9, 'round, closed', a1, size=14, color=TEAL, ha='center')
        s = np.linspace(-1, 1, 60)
        for c in (-0.6, 0, 0.6):
            ax.plot(13.6 + 1.3 * s, 4.6 + c + 0.6 * s ** 2 * (1 if c >= 0 else -1), color=PURPLE, lw=1.5, alpha=a1)
        ax.plot(13.6 + 0 * s, 4.6 + 1.2 * s, color=PURPLE, lw=1, alpha=0.6 * a1)
        txt(ax, 13.6, 2.9, 'saddle, open', a1, size=14, color=PURPLE, ha='center')
        nlinks = 9
        for k in range(nlinks):
            ak = stagger(B.p(1, 4.0), k, nlinks, 0.7)
            x = 4.2 + k * 0.95
            ang = 0.5 if k % 2 else -0.5
            e = mp.Ellipse((x, 4.6), 1.1, 0.55, angle=math.degrees(ang) * 0.0 + (90 if k % 2 else 0), fc='none',
                           ec=mix(TEAL, PURPLE, k / (nlinks - 1)), lw=2.5, alpha=ak)
            ax.add_patch(e)
    if B.on(2):
        a2 = B.a(2, 1.0)
        squeeze = ease(B.p(2, 3.0))
        top, bot = lerp(7.6, 6.0, squeeze), lerp(1.6, 3.2, squeeze)
        ax.plot([3.8, 12.2], [top, top], color=RED, lw=3, alpha=a2)
        ax.plot([3.8, 12.2], [bot, bot], color=RED, lw=3, alpha=a2)
        txt(ax, 8, top + 0.3, 'at most', a2, size=13, color=RED, ha='center')
        txt(ax, 8, bot - 0.3, 'at least', a2, size=13, color=RED, ha='center')
        txt(ax, 5.2, 0.55, 'the volume of the chain: pinned', a2, size=17, color=WHITE, ha='center')
    if B.on(3):
        a3 = B.a(3, 1.0)
        ax.add_patch(mp.Rectangle((10.2, 0.2), 0.8, 1.2, color='#16202e', alpha=a3))
        ax.plot([10.6, 10.6], [0.2, 1.4], color=YELLOW, lw=3, alpha=a3)
        for g in (0.35, 0.65, 0.9, 1.15):
            ax.plot([10.6], [g], 'o', ms=4, color=WHITE, alpha=a3)
        txt(ax, 11.2, 0.8, 'zeros forced onto the line', a3, size=15, color=YELLOW)
        txt(ax, 0.6, 0.55, 'schematic', a3, size=11, color=DIM)


# =====================================================================================================================
# II.7  Beal: flags

S7 = [
    "Beal's conjecture is proved with flags.",
    "At every place of a cleverly chosen number system, the proof plants a flag: a line inside a plane. And it measures how the flag tilts.",
    "The tilts must balance over all the places.",
    "A counterexample would force one flag to tilt too far, and the balance would break.",
]


def flag(ax, x, y, tilt, a, col=GOLD):
    w, h = 0.9, 0.6
    sk = 0.3
    ax.add_patch(mp.Polygon([(x - w / 2, y - h / 2), (x + w / 2, y - h / 2), (x + w / 2 + sk, y + h / 2), (x - w / 2 + sk, y + h / 2)],
                            closed=True, color='#1f2a3a', alpha=a, ec=GREY, lw=1))
    L = 0.55
    ax.plot([x + sk / 2 - L * math.cos(tilt), x + sk / 2 + L * math.cos(tilt)], [y - L * math.sin(tilt) * 0.55, y + L * math.sin(tilt) * 0.55],
            color=col, lw=3, alpha=a)


def scene7(fig, t, B):
    ax = world(fig)
    heading(ax, 'Beal: flags at every place', B.a(0, 0.8))
    n = 8
    rng = np.random.default_rng(2)
    tilts = rng.uniform(-0.9, 0.9, n)
    tilts -= tilts.mean()
    bad = B.p(3, 3.0) if B.on(3) else 0.0
    tl = tilts.copy()
    tl[2] += 1.6 * bad
    if B.on(1):
        for k in range(n):
            ang = 2 * math.pi * k / n
            x, y = 5.0 + 3.0 * math.cos(ang), 4.5 + 2.6 * math.sin(ang)
            ak = stagger(B.p(1, 4.0), k, n, 0.6)
            flag(ax, x, y, tl[k] * ease(B.p(1, 6.0)), ak, col=RED if (k == 2 and bad > 0.3) else GOLD)
        txt(ax, 5.0, 4.5, 'the places of\na number system', B.a(1, 1.0), size=14, color=GREY, ha='center')
    if B.on(2):
        a2 = B.a(2, 1.0)
        vals = list(tl[:5] * 1.2)
        seesaw(ax, 12.2, 3.6, vals + [-sum(vals) + 1.6 * bad * 1.2 * (1 if bad else 0)], [''] * 6, 6 * ease(B.p(2, 3.0)), a2, width=5.0,
               tilt_gain=0.12, scale=0.8)
        txt(ax, 12.2, 6.6, 'the tilts balance', a2 * (1 - bad), size=18, color=YELLOW, ha='center')
    if B.on(3):
        txt(ax, 12.2, 6.6, 'a counterexample breaks it', B.a(3, 1.0), size=18, color=RED, ha='center')
        txt(ax, 0.6, 0.5, 'schematic', B.a(3), size=11, color=DIM)


# =====================================================================================================================
# II.8  BSD rank: digits that agree

S8 = [
    "The rank part of Birch and Swinnerton-Dyer is proved by watching points agree.",
    "Written in the number system of a prime, numbers have digits that run off to the left, and being close means agreeing in more and more of the last digits.",
    "Two families of points on the curve can agree to more and more of those digits. Each extra digit of agreement is a saving.",
    "Weighed against everything else on the seesaw, the savings pin the rank to the flatness of the function.",
]


def padic_digits(num, den, p, k):
    """The last k base-p digits of the p-adic expansion of num/den (den prime to p)."""
    mod = p ** k
    v = (num * pow(den, -1, mod)) % mod
    out = []
    for _ in range(k):
        out.append(v % p)
        v //= p
    return out[::-1]


def scene8(fig, t, B):
    ax = world(fig)
    heading(ax, 'Birch–Swinnerton-Dyer: digits that agree', B.a(0, 0.8))
    p, k = 5, 14
    if B.on(1):
        a1 = B.a(1, 1.0)
        target = padic_digits(-1, 4, p, k)
        txt(ax, 1.0, 7.1, 'in the five-adic numbers, these sums close in on minus a quarter:', a1, size=15, color=GREY)
        nrow = 1 + int(5 * ease(B.p(1, 5.0)))
        for r in range(nrow):
            m = 2 * r + 2
            num = sum(p ** i for i in range(m))
            digs = padic_digits(num, 1, p, k)
            agree = 0
            for d1, d2 in zip(digs[::-1], target[::-1]):
                if d1 != d2:
                    break
                agree += 1
            y = 6.2 - 0.65 * r
            for j, dg in enumerate(digs):
                good = j >= k - agree
                ax.text(2.4 + 0.55 * j, y, str(dg), color=YELLOW if good else GREY, fontsize=18, family='DejaVu Sans Mono', ha='center',
                        alpha=a1, va='center')
            ax.text(1.6, y, '…', color=GREY, fontsize=16, alpha=a1, va='center', ha='center')
        y = 6.2 - 0.65 * 6
        for j, dg in enumerate(target):
            ax.text(2.4 + 0.55 * j, y, str(dg), color=WHITE, fontsize=18, family='DejaVu Sans Mono', ha='center', alpha=a1, va='center')
        ax.text(10.4, y, '= −¼', color=WHITE, fontsize=16, alpha=a1, va='center')
        txt(ax, 10.4, 6.2 - 0.65 * 2, 'agreeing in\nmore last digits', a1, size=14, color=YELLOW)
    if B.on(2):
        a2 = B.a(2, 1.0)
        ax.add_patch(mp.Rectangle((11.6, 4.6), 3.8, 2.6, fc='none', ec=GREY, lw=1, alpha=a2))
        n = int(1 + 6 * ease(B.p(2, 5.0)))
        for j in range(n):
            ax.add_patch(mp.Rectangle((11.8 + 0.5 * j, 5.0), 0.38, 0.38 + 0.25 * j, color=GOLD, alpha=a2))
        txt(ax, 13.5, 7.5, 'each digit: a saving', a2, size=15, color=GOLD, ha='center')
        txt(ax, 0.6, 0.5, 'the digits are exact; the savings are schematic', a2, size=11, color=DIM)
    if B.on(3):
        a3 = B.a(3, 1.0)
        seesaw(ax, 13.3, 2.4, [1.0, -0.6, -0.4], ['savings', 'the rest', ''], 3 * ease(B.p(3, 3.0)), a3, width=3.2, tilt_gain=0.1,
               scale=0.6)
        txt(ax, 6.0, 0.6, 'the rank = the flatness of the function', a3, size=18, color=YELLOW, ha='center')


# =====================================================================================================================
# II.9  Yang–Mills: a construction

S9 = [
    "The Yang–Mills proof is a construction.",
    "It starts from Wilson's grid of twists, makes the grid finer and finer inside a box of fixed size, and proves that the statistics settle down.",
    "From the limit, it rebuilds a quantum field theory that satisfies the axioms such a theory must satisfy, with the force weakening at short distances, exactly as physicists expect.",
    "What it doesn't prove is the mass gap: that the lightest thing the theory can make still has mass. That half is still open.",
]


def scene9(fig, t, B):
    ax = world(fig)
    heading(ax, 'Yang–Mills: a construction', B.a(0, 0.8))
    from part1 import twist_field
    import matplotlib
    cmap = matplotlib.colormaps['twilight']
    if B.on(1) and not B.on(3):
        L = B.ends[1] - B.starts[1]
        level = min(3, int(4 * B.u(1) / (0.85 * L)))
        n = [4, 8, 16, 32][level]
        th = twist_field(n, t, [0.8, 0.45, 0.25, 0.12][level])
        x0, y0, size = 1.0, 1.3, 5.8
        a1 = B.a(1, 1.0)
        for i in range(n):
            for j in range(n):
                ax.add_patch(mp.Rectangle((x0 + i * size / n, y0 + j * size / n), size / n * 0.9, size / n * 0.9,
                                          color=cmap((th[j, i] / (2 * math.pi)) % 1.0), alpha=0.85 * a1))
        ax.add_patch(mp.Rectangle((x0 - 0.05, y0 - 0.05), size + 0.05, size + 0.05, fc='none', ec=WHITE, lw=2, alpha=a1))
        txt(ax, x0 + size / 2, 7.55, 'a box of fixed size; the grid inside gets finer', a1, size=14, color=GREY, ha='center')
    if B.on(2) and not B.on(3):
        a2 = B.a(2, 1.0)
        items = ['correlations between points', 'symmetry and positivity (the axioms)', 'energy and momentum flow', 'weaker at short distances']
        for k, s in enumerate(items):
            ak = stagger(B.p(2, 6.0), k, len(items), 0.7)
            ax.text(8.4, 6.4 - 1.0 * k, '✓', color=GREEN, fontsize=22, alpha=ak, va='center')
            txt(ax, 9.0, 6.4 - 1.0 * k, s, ak, size=17, color=WHITE)
    if B.on(3):
        a3 = B.a(3, 1.0)
        # what a mass gap means: the energies of the theory, with and without a gap
        for side, (x0, lab, gap) in enumerate(((3.0, 'no gap: energies down to zero', False), (10.0, 'a mass gap: nothing below a threshold', True))):
            ax.plot([x0, x0 + 3.5], [1.6, 1.6], color=WHITE, lw=2, alpha=a3)
            txt(ax, x0 - 0.2, 1.6, 'vacuum', a3, size=12, color=GREY, ha='right')
            levels = np.linspace(2.4 if gap else 1.7, 7.0, 40 if not gap else 26)
            for lv in levels:
                ax.plot([x0, x0 + 3.5], [lv, lv], color=TEAL if gap else BLUE, lw=1, alpha=0.6 * a3)
            if gap:
                ax.annotate('', (x0 + 3.9, 2.4), (x0 + 3.9, 1.6), arrowprops=dict(arrowstyle='<->', color=YELLOW, lw=2, alpha=a3))
                txt(ax, x0 + 4.1, 2.0, 'gap', a3, size=14, color=YELLOW)
            txt(ax, x0 + 1.75, 7.6, lab, a3, size=14, color=WHITE, ha='center')
        ax.text(8, 0.6, 'the mass gap: still open', color=RED, fontsize=20, ha='center', alpha=a3)


# =====================================================================================================================
# II.10  Navier–Stokes: follow the collapse

S10 = [
    "The Navier–Stokes claim is built differently.",
    "First, find on a computer an approximate flow that collapses onto a point.",
    "Then prove that a true flow stays inside a narrow tube around it, with every error bounded rigorously, all the way to the collapse, where its spinning blows up.",
    "Experts are still checking it. And unlike the others, it doesn't end on a balance.",
]


def scene10(fig, t, B):
    ax = world(fig)
    heading(ax, 'Navier–Stokes: follow the collapse', B.a(0, 0.8))
    if B.on(1):
        a1 = B.a(1, 1.0)
        pa = panel(fig, (0.10, 0.16, 0.66, 0.62), (0, 1.0), (0, 12))
        pa.set_xlabel('time', color=GREY, fontsize=13)
        pa.set_ylabel('how hard the flow spins', color=GREY, fontsize=13)
        pa.set_xticks([])
        pa.set_yticks([])
        T = 0.92
        tt = np.linspace(0, 0.905, 400)
        approx = 1.0 / (T - tt) ** 0.85 * 0.6
        X, Y = partial(tt, approx, ease(B.p(1, 4.0)))
        pa.plot(X, Y, color=BLUE, lw=2.4, alpha=a1)
        pa.axvline(T, color=RED, ls=':', lw=1.5, alpha=a1)
        pa.text(T + 0.01, 11.3, 'collapse', color=RED, fontsize=13, alpha=a1)
        pa.text(0.03, 11.0, 'the computed, approximate flow', color=BLUE, fontsize=13, alpha=a1)
        if B.on(2):
            f = ease(B.p(2, 6.0))
            m = tt <= 0.905 * f + 1e-9
            w = 0.25 + 0.15 * tt
            pa.fill_between(tt[m], approx[m] * (1 - w[m] * 0.3), approx[m] * (1 + w[m] * 0.3), color=YELLOW, alpha=0.18, lw=0)
            true = approx * (1 + 0.04 * np.sin(18 * tt))
            pa.plot(tt[m], true[m], color=YELLOW, lw=1.6)
            pa.text(0.03, 10.0, 'the true flow, kept inside a rigorous tube', color=YELLOW, fontsize=13, alpha=B.a(2))
        txt(ax, 6.3, 0.45, 'illustration', a1, size=11, color=DIM, ha='center')
    if B.on(3):
        a3 = B.a(3, 1.0)
        ax.text(13.6, 5.0, 'still being\nchecked', color=YELLOW, fontsize=20, ha='center', va='center', alpha=a3)
        ax.text(13.6, 3.2, 'no balance\nat the end', color=GREY, fontsize=16, ha='center', va='center', alpha=a3)


# =====================================================================================================================
# II.11  The same move

S11 = [
    "Now look at how these proofs end.",
    "Riemann, abc, Beal and Birch–Swinnerton-Dyer all close on the same move: something changes at finitely many primes, it's measured at every place, and the measurements balance.",
    "Four of them can be written as one picture: a lattice that changes at a single prime, and balances against infinity.",
    "Navier–Stokes is a different animal, and the Yang–Mills construction connects through its gap.",
    "So what is that object, a lattice changed at a prime? And why would it have anything to do with physics?",
]


def mini_seesaw(ax, x, y, a, s=0.5):
    ax.add_patch(mp.Polygon([(x - 0.15 * s * 2, y - 0.3 * s), (x + 0.15 * s * 2, y - 0.3 * s), (x, y)], closed=True, color=GREY, alpha=a))
    ax.plot([x - 1.2 * s, x + 1.2 * s], [y, y], color=YELLOW, lw=2.5, alpha=a)


def gauss_icon(ax, x, y, a, s=0.35, turn=1.0):
    w = complex(3, 4) / 5
    rot = complex(math.cos(turn * math.atan2(4, 3)), math.sin(turn * math.atan2(4, 3)))
    for i in range(-3, 4):
        for j in range(-3, 4):
            z = complex(i, j)
            if abs(z) <= 3.2:
                ax.plot([x + s * z.real], [y + s * z.imag], 'o', ms=3, color=GREY, alpha=a)
                zr = rot * z
                ax.plot([x + s * zr.real], [y + s * zr.imag], 'o', ms=3, color=BLUE, alpha=0.8 * a)
                if (2 * i + j) % 5 == 0 and (2 * j - i) % 5 == 0:
                    ax.plot([x + s * z.real], [y + s * z.imag], 'o', ms=6, color=GOLD, alpha=a)


def scene11(fig, t, B):
    ax = world(fig)
    heading(ax, 'The same move, again and again', B.a(0, 0.8))
    cards = ['Riemann', 'abc', 'Beal', 'Birch–Swinnerton-Dyer', 'Yang–Mills', 'Navier–Stokes']
    merge = ease(B.p(2, 3.0)) if B.on(2) else 0.0
    for k, lab in enumerate(cards):
        ak = stagger(B.p(0, 2.5), k, 6, 0.6)
        x0 = 1.3 + 2.45 * k
        y0 = 5.4
        lab_a = ak
        if k < 4:
            x0 = lerp(x0, 3.4 + 0.25 * k, merge)
            y0 = lerp(y0, 3.2 + 0.08 * k, merge)
            lab_a = ak * (1 - merge) if k < 3 else ak
        ax.add_patch(mp.FancyBboxPatch((x0 - 1.05, y0 - 0.9), 2.1, 1.8, boxstyle='round,pad=0.05', fc='#161b26', ec=GREY, lw=1, alpha=ak))
        txt(ax, x0, y0 + 0.5, lab if not (k == 3 and merge > 0.5) else 'four proofs', lab_a, size=12 if len(lab) > 12 else 14, color=WHITE,
            ha='center')
        if k < 4 and B.on(1):
            mini_seesaw(ax, x0, y0 - 0.35, stagger(B.p(1, 4.0), k, 4, 0.6))
    if B.on(2):
        a2 = merge
        gauss_icon(ax, 8.4, 3.3, a2, s=0.4)
        ax.annotate('', (6.9, 3.3), (5.0, 3.3), arrowprops=dict(arrowstyle='->', color=YELLOW, lw=2, alpha=a2))
        txt(ax, 8.4, 1.3, 'a lattice changed at one prime, balanced', a2, size=15, color=YELLOW, ha='center')
    if B.on(3):
        a3 = B.a(3, 1.0)
        ax.plot([11.1, 11.1], [4.5, 3.0], color=GREY, ls=':', lw=1.5, alpha=a3 * 0.0)
        txt(ax, 11.1 + 2.45 * 0, 7.6, '', a3)
        txt(ax, 13.55, 7.1, 'a different animal', a3, size=13, color=GREY, ha='center')
        txt(ax, 11.1, 7.1, 'connects through its gap', a3, size=13, color=GREY, ha='center')
    if B.on(4):
        txt(ax, 8, 0.6, 'what is this object, and why does it look like physics?', B.a(4, 1.0), size=19, color=WHITE, ha='center')


SCENES = {1: ('scene1', S1), 2: ('scene2', S2), 3: ('scene3', S3), 4: ('scene4', S4), 5: ('scene5', S5), 6: ('scene6', S6),
          7: ('scene7', S7), 8: ('scene8', S8), 9: ('scene9', S9), 10: ('scene10', S10), 11: ('scene11', S11)}

if __name__ == '__main__':
    work = sys.argv[1]
    os.makedirs(work, exist_ok=True)
    os.environ['EXPLAINER_WORK'] = work
    import engine
    which = [int(x) for x in sys.argv[2:]] or sorted(SCENES)
    outs = []
    for k in which:
        name, beats = SCENES[k]
        out, starts = engine.render_scene('part2', name, beats, work, captions=False)
        outs.append(out)
    if len(outs) > 1:
        engine.join(outs, os.path.join(work, 'part2_' + '_'.join(map(str, which)) + '.mp4'))
