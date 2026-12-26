"""The Cambrian explosion, in life and in mathematics: one ribbon of time, read twice.

The viewer comes away with a shape: a very long quiet line and then a burst, first for life, then, on the same ribbon with the years
changed, for six famous questions. The second burst is shown by zooming into the last sliver of the line until eight weeks fill the
screen; it is drawn to scale, from the dates.

Claims:
- life began close to four billion years ago and stayed small and mostly single-celled for about three billion years -> classical
- the Cambrian explosion, about 540 million years ago, produced most animal body plans still alive -> classical
- the years the questions were asked: Riemann 1859; Birch and Swinnerton-Dyer 1965; abc 1985 (Oesterlé, Masser); Beal 1993; Yang–Mills
  existence and Navier–Stokes as Clay problems 2000; Fermat 1637, proved by Wiles in 1994 -> classical
- Yang–Mills existence, OpenAI, 28 October 2026 -> intake/raw/yangmills_ym/submissions/openai-20261028
- the Riemann hypothesis, Levent Alpöge, 20 November 2026, certified by the Lean FRO and the Mathlib Initiative -> CLAUDE.md;
  leanprover-community.github.io/blog/posts/riemann-hypothesis
- Navier–Stokes blowup, Alpöge and Buckmaster, 20 November 2026 -> claimed, unreviewed
- abc: Alpöge and collaborators 7 December, OpenAI 12 December 2026 -> intake/raw/plans_2026-12-14/abc_port/NOTES.md; en.wikipedia.org/wiki/Abc_conjecture
- Beal, OpenAI, 14 December 2026 -> intake/raw/plans_2026-12-14/beal_port/NOTES.md
- the rank part of Birch and Swinnerton-Dyer, OpenAI, 19 December 2026 -> CLAUDE.md; thenextweb.com/news/openai-birch-swinnerton-dyer-rank-conjecture-proof
- the animals and the branching are drawings, not a phylogeny -> schematic drawing
Changed from the last cut: Fermat's last theorem no longer falls this year (it fell in 1994); each question is a line from the year it was
asked to the day it fell, to scale; the claimed one is drawn as claimed; the burst is shown by a true zoom from four centuries to eight weeks.
"""
from kit import *

TITLE = 'A Cambrian explosion'
BEATS = [
    "Half a billion years ago, life on Earth did something strange.",
    "For about three billion years before that, it had stayed small and simple: single cells, dividing. Then, in what was geologically an instant, most of the body plans we still see today appeared together. It's called the Cambrian explosion.",
    ("Mathematics has just had one.", 1.6),
    ("Here are some of its most famous questions, each drawn as a line from the year it was asked. They sat open for decades. The oldest of them, about the prime numbers, waited more than a century and a half.", 0.4),
    ("Now look closely at the end of the line, at this autumn.", 0.8),
    ("In about eight weeks, one after another, they gave way.", 1.6),
    "Nearly all of them came with a proof written out in full, so that a computer could check every single step. The claim about fluids is still being checked by experts.",
    "In this series, we'll take them all at face value. What do they say? How were they proved? And why do they seem to be talking to each other?",
]

RIB = 3.0                                              # height of the ribbon


# ------------------------------------------------------------------------------------------------ body plans, as line drawings

def _circ(cx, cy, r, n=40, a0=0.0, a1=2 * math.pi, ry=None):
    t = np.linspace(a0, a1, n)
    return cx + r * np.cos(t), cy + (ry or r) * np.sin(t)


@lru_cache(maxsize=None)
def creature(kind):
    """Polylines in the unit square [-1, 1]^2."""
    L = []
    if kind == 'shell':                                # a chambered spiral
        t = np.linspace(0, 5.2 * math.pi, 260)
        r = 0.045 * np.exp(0.19 * t)
        k = 0.98 / r[-1]
        x, y = k * r * np.cos(t), k * r * np.sin(t)
        L.append((x, y))
        for i in range(150, 260, 9):
            j = max(0, i - 100)
            L.append((np.array([x[i], x[j]]), np.array([y[i], y[j]])))
    elif kind == 'trilobite':
        L.append(_circ(0, 0, 0.62, 80, ry=0.98))
        L.append((np.array([0.0, 0.0]), np.array([0.55, -0.95])))
        for y in np.linspace(0.42, -0.78, 9):
            w = 0.62 * math.sqrt(max(0, 1 - (y / 0.98) ** 2))
            s = np.linspace(-1, 1, 20)
            L.append((w * s, y - 0.10 * (s ** 2)))
        L.append(_circ(-0.28, 0.66, 0.09, 20))
        L.append(_circ(0.28, 0.66, 0.09, 20))
    elif kind == 'star':
        t = np.linspace(0, 2 * math.pi, 200)
        r = 0.42 + 0.55 * np.abs(np.cos(2.5 * t)) ** 1.6
        L.append((r * np.sin(t), r * np.cos(t)))
        for k in range(5):
            a = 2 * math.pi * k / 5
            L.append((np.array([0, 0.8 * math.sin(a)]), np.array([0, 0.8 * math.cos(a)])))
    elif kind == 'worm':
        for i in range(12):
            u = i / 11
            cx, cy = -0.86 + 1.72 * u, 0.32 * math.sin(6.0 * u)
            r = 0.17 * (1 - 0.5 * abs(u - 0.4))
            L.append(_circ(cx, cy, r, 24))
            L.append((np.array([cx, cx - 0.05]), np.array([cy - r, cy - r - 0.16])))
    elif kind == 'jelly':
        L.append(_circ(0, 0.15, 0.75, 40, 0, math.pi, ry=0.72))
        s = np.linspace(-0.75, 0.75, 60)
        L.append((s, 0.15 + 0.06 * np.sin(20 * s)))
        for k in range(6):
            x0 = -0.6 + 0.24 * k
            v = np.linspace(0, 1, 30)
            L.append((x0 + 0.07 * np.sin(7 * v + k), 0.12 - 1.05 * v))
    elif kind == 'fish':
        s = np.linspace(-0.75, 0.95, 60)
        h = 0.34 * np.sqrt(np.clip(1 - ((s - 0.15) / 0.82) ** 2, 0, 1))
        L.append((s, h))
        L.append((s, -h))
        L.append((np.array([-0.66, -0.98, -0.86, -0.98, -0.66]), np.array([0.02, 0.36, 0.0, -0.36, -0.02])))
        L.append((np.array([-0.6, 0.7]), np.array([0.0, 0.0])))
        for x in np.linspace(-0.45, 0.5, 8):
            L.append((np.array([x, x - 0.10]), np.array([0, 0.22])))
            L.append((np.array([x, x - 0.10]), np.array([0, -0.22])))
        L.append(_circ(0.74, 0.08, 0.05, 16))
    elif kind == 'sponge':
        s = np.linspace(-0.9, 0.9, 40)
        w = 0.32 + 0.16 * np.cos(2.2 * s + 0.4)
        L.append((w, s))
        L.append((-w, s))
        L.append(_circ(0, 0.9, 0.24, 30, ry=0.08))
        for k, y in enumerate(np.linspace(-0.7, 0.65, 6)):
            for x in np.linspace(-0.2, 0.2, 3) + 0.05 * (-1) ** k:
                L.append(_circ(x, y, 0.045, 12))
    elif kind == 'crab':
        L.append(_circ(0, 0, 0.55, 60, ry=0.40))
        for k in range(4):
            for s in (-1, 1):
                y0 = -0.25 + 0.14 * k
                L.append((np.array([s * 0.48, s * 0.80, s * 0.98]), np.array([y0, y0 + 0.12 - 0.05 * k, y0 - 0.22])))
        for s in (-1, 1):
            L.append((np.array([s * 0.38, s * 0.62, s * 0.52, s * 0.72, s * 0.62]), np.array([0.30, 0.62, 0.82, 0.92, 0.62])))
    return L


def draw_creature(ax, kind, x, y, s, p, color, a=1.0, spin=0.0, lw=1.7):
    if p <= 0 or a <= 0:
        return
    c, d = math.cos(spin), math.sin(spin)
    for k, (px, py) in enumerate(creature(kind)):
        qx, qy = partial(px, py, ease(min(1, p * 1.4 - 0.02 * k)))
        if len(qx) > 1:
            ax.plot(x + s * (c * qx - d * qy), y + s * (d * qx + c * qy), color=color, lw=lw, alpha=a, solid_capstyle='round')


TIPS = [('sponge', -5.6, 1.6, 0.62), ('jelly', -4.9, 3.6, 0.75), ('star', -2.9, 4.6, 0.72), ('shell', -0.7, 4.5, 0.78),
        ('trilobite', 1.5, 4.6, 0.78), ('crab', 3.4, 3.7, 0.72), ('worm', 4.3, 1.9, 0.78), ('fish', -2.7, 2.5, 0.75)]
TCOL = [GREEN, TEAL, YELLOW, GOLD, '#e39a4a', RED, PINK, BLUE]


@lru_cache(maxsize=None)
def branches(seed=4):
    """One trunk per body plan from the origin, with twigs: [(polyline, start share)], relative to the burst's root."""
    rng = np.random.default_rng(seed)
    out = []
    for i, (_, x, y, _) in enumerate(TIPS):
        u = np.linspace(0, 1, 40)
        mx, my = 0.15 * x, 0.62 * y
        bx = 2 * u * (1 - u) * mx + u ** 2 * x
        by = 2 * u * (1 - u) * my + u ** 2 * y
        out.append((bx, by, 0.0, i, True))
        for _k in range(9):
            j = int(rng.integers(9, 34))
            ang = math.atan2(by[j + 1] - by[j], bx[j + 1] - bx[j]) + rng.choice([-1, 1]) * rng.uniform(0.4, 1.0)
            ln = rng.uniform(0.35, 1.0)
            v = np.linspace(0, 1, 14)
            cur = rng.uniform(-0.5, 0.5)
            out.append((bx[j] + ln * v * np.cos(ang + cur * v), by[j] + ln * v * np.sin(ang + cur * v), j / 40, i, False))
    return out


def draw_burst(ax, x0, y0, p, a, s=1.0, creatures=True, t=0.0):
    if p <= 0 or a <= 0:
        return
    for bx, by, st, i, trunk in branches():
        q = ease((p * 1.25 - 0.8 * st) / 0.55)
        if q <= 0:
            continue
        x, y = partial(bx, by, q)
        ax.plot(x0 + s * x, y0 + s * y, color=TCOL[i], lw=2.6 if trunk else 1.1, alpha=a * (0.85 if trunk else 0.45), solid_capstyle='round')
    if creatures:
        for i, (kind, x, y, r) in enumerate(TIPS):
            draw_creature(ax, kind, x0 + s * (x * 1.12), y0 + s * (y * 1.12 + 0.25), s * r, ease((p - 0.45 - 0.03 * i) / 0.5), TCOL[i], a,
                          spin=0.10 * math.sin(0.8 * t + i))


# ----------------------------------------------------------------------------------------------------------------- the questions

def _day(m, d):
    """A day of 2026 as a fraction of a year."""
    return 2026 + (sum([31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][:m - 1]) + d - 0.5) / 365


# name, asked, settled, height above the ribbon, colour, day label
QS = [('Yang–Mills exists', 2000, _day(10, 28), 4.95, PURPLE, '28 October'),
      ('the Riemann hypothesis', 1859, _day(11, 20), 4.10, BLUE, '20 November'),
      ('Navier–Stokes', 2000, _day(11, 20), 3.25, RED, '20 November'),
      ('abc', 1985, _day(12, 7), 2.40, TEAL, '7 December'),
      ('Beal', 1993, _day(12, 14), 1.55, GOLD, '14 December'),
      ('Birch and Swinnerton-Dyer', 1965, _day(12, 19), 0.70, GREEN, '19 December')]
W0, W1 = (1788.0, 2046.0), (_day(10, 14), _day(12, 31))      # the two windows of years


def window(u):
    """The years on screen when the zoom is a share u done: the width shrinks geometrically, the end of the line stays in view."""
    w0, w1 = W0[1] - W0[0], W1[1] - W1[0]
    w = w0 * (w1 / w0) ** u
    s = (w - w1) / (w0 - w1)                                 # the centre moves with the width, so the motion looks like one zoom
    c = (W1[0] + W1[1]) / 2 + s * ((W0[0] + W0[1]) / 2 - (W1[0] + W1[1]) / 2)
    return c - w / 2, c + w / 2


def draw(fig, t, B):
    life = 1 - B.q(2, 0.2, 1.2)
    # ---- act one: deep time. x runs 0..40 over four billion years; the camera travels along it.
    if life > 0:
        travel = min(1.0, max(0.0, (t - 0.3) / (B.s(1) + 6.6 - 0.3))) ** 1.15
        out = B.q(1, 7.2, 3.0)
        cx = lerp(2.2, 34.6, travel)
        cx, cy, h = lerp(cx, 34.6, out), lerp(RIB - 0.12, 4.9, out), lerp(2.5, 9.0, out)
        ax = cam(fig, cx, cy, h)
        gyr = lambda x: 4.0 * (1 - x / 40.0)
        ax.add_patch(mp.Rectangle((0, RIB - 0.34), 40, 0.68, color='#16324a', alpha=0.9 * life, lw=0))
        ax.plot([0, 40], [RIB + 0.34] * 2, color=BLUE, lw=1.0, alpha=0.5 * life)
        ax.plot([0, 40], [RIB - 0.34] * 2, color=BLUE, lw=1.0, alpha=0.5 * life)
        rng = np.random.default_rng(1)
        n = 150
        X, Y, ph = rng.uniform(0, 34.4, n), rng.uniform(-0.24, 0.24, n), rng.uniform(0, 1, n)
        view = (cx - h, cx + h)
        for k in range(n):                                   # cells that pinch in two, over and over
            if not view[0] < X[k] < view[1]:
                continue
            c = (0.22 * t + ph[k]) % 1.0
            d = 0.05 * ease((c - 0.45) / 0.5)
            x, y = X[k] + 0.03 * math.sin(t + k), RIB + Y[k] + 0.03 * math.sin(0.7 * t + 2 * k)
            for sgn in ((-1, 1) if d > 0 else (0,)):
                ax.add_patch(mp.Circle((x + sgn * d, y), 0.052, facecolor=TEAL, edgecolor='#b8f0e2', lw=0.6, alpha=0.75 * life))
        for g in range(4, 0, -1):
            x = 40 * (1 - g / 4.0)
            ax.plot([x, x], [RIB - 0.34, RIB - 0.5], color=GREY, lw=1.2, alpha=0.8 * life)
            ax.text(x, RIB - 0.62, f'{g} billion years ago', color=GREY, fontsize=18, ha='center' if g < 4 else 'left', va='top', alpha=life)
        ax.text(40, RIB - 0.62, 'today', color=GREY, fontsize=18, ha='center', va='top', alpha=life)
        p = B.q(1, 6.9, 5.6)
        p = max(0.0, min(1.0, (t - B.s(1) - 6.9) / 5.0))
        draw_burst(ax, 34.6, RIB + 0.34, p, life, s=0.88, t=t)
        if p > 0:
            glowdot(ax, 34.6, RIB + 0.3, YELLOW, life * (1 - 0.6 * p), ms=16)
        a = B.q(1, 12.0, 0.9) * life
        txt(ax, 34.6, 0.95, 'the Cambrian explosion', a, size=30, color=YELLOW, ha='center')
        counter = B.a(0, 0.8) * (1 - out) * life
        if counter > 0:
            v = gyr(min(cx, 34.6))
            ax2 = cam(fig, zorder=2)
            ax2.text(15.2, 8.1, f'{v:.1f} billion years ago', color=WHITE, fontsize=24, ha='right', va='center', alpha=counter)
    # ---- act two: the same ribbon, four centuries long; then the zoom into its last sliver.
    math_a = B.q(2, 0.9, 1.4)
    ring = B.q(7, 0.6, 2.4)
    line_a = math_a * (1 - ring)
    if math_a <= 0:
        return
    ax = cam(fig, zorder=1)
    u = ease((t - B.s(4) - 0.5) / (B.e(4) - B.s(4) - 0.3)) if B.on(4) else 0.0
    y0, y1 = window(u)
    X = lambda y: 0.5 + 15.0 * (y - y0) / (y1 - y0)
    base = 1.15
    ax.add_patch(mp.Rectangle((0.0, base - 0.16), 16.0, 0.32, color='#1d2638', alpha=line_a, lw=0))
    # ticks: years while the window is wide, then days
    span = y1 - y0
    for step, lo, hi in ((50, 60, 1e9), (10, 14, 120), (1, 1.6, 20)):
        f = line_a * ease((span - lo) / (0.6 * lo)) * (ease((hi - span) / (0.5 * hi)) if hi < 1e8 else 1)
        if f <= 0.02:
            continue
        for yr in range(int(math.ceil(y0 / step) * step), int(y1) + 1, step):
            if yr <= 2026 + (step < 50):
                ax.plot([X(yr)] * 2, [base - 0.16, base - 0.28], color=GREY, lw=1.2, alpha=f)
                ax.text(X(yr), base - 0.36, str(yr), color=GREY, fontsize=18, ha='center', va='top', alpha=f)
    f = line_a * ease((0.9 - span) / 0.6)
    if f > 0.02:
        for m, name in ((10, 'October'), (11, 'November'), (12, 'December')):
            s, e = _day(m, 1), _day(m, 31)
            for d in range(1, 32):
                x = X(_day(m, d) - 0.5 / 365)
                if 0 < x < 16:
                    ax.plot([x, x], [base - 0.16, base - (0.30 if d == 1 else 0.20)], color=GREY, lw=1.6 if d == 1 else 0.7, alpha=f)
            c = min(15.0, max(1.3, X((s + e) / 2)))
            ax.text(c, base - 0.38, name + ' 2026' * (m == 11), color=GREY, fontsize=20, ha='center', va='top', alpha=f)
    # the sweep of the years in beat 3: a line only exists up to the sweeping year
    sweep = lerp(1800, 2026.75, ease(min(1, B.u(3) / 9.0))) if B.on(3) else 1800
    now = lerp(sweep, W1[1], ease((t - B.s(5) + 0.2) / (B.e(5) - B.s(5) - 0.6))) if B.on(5) else sweep
    if B.on(3) and u < 0.05:
        ax.plot([X(sweep)] * 2, [base, 7.6], color=GREY, lw=1.0, ls=(0, (2, 4)), alpha=0.6 * math_a * (1 - B.q(3, 9.0, 1.0)))
    if B.on(5):
        k = 1 - B.q(5, B.e(5) - B.s(5) - 0.8, 0.8)
        ax.plot([X(now)] * 2, [base, 7.7], color=WHITE, lw=1.2, alpha=0.5 * k)
    for i, (name, asked, end, dy, col, day) in enumerate(QS):
        y = base + 0.35 + dy * 1.22
        if now < asked:
            continue
        fell = now >= end
        claimed = name == 'Navier–Stokes'
        x0_, x1_ = max(-0.2, X(asked)), X(min(now, end))
        la = math_a * (1 - ring)
        if x1_ > x0_ and la > 0:
            ax.plot([x0_, x1_], [y, y], color=mix(DIM, col, 0.75 if fell else 0.35), lw=5, alpha=la, solid_capstyle='butt')
        if B.on(6) and la > 0:                               # the machine reads each proof through, step by step
            n = max(4, int((x1_ - 0.95) / 0.115))
            q = (B.u(6) - 0.4 - 0.35 * i) / 4.6
            xs = np.linspace(0.6, x1_ - 0.35, n)
            lim = 0.62 if claimed else 1.0                     # the claim about fluids: not read to the end yet
            k = int(n * min(lim, max(0.0, q)))
            if k > 0:
                ax.plot(xs[:k], np.full(k, y), '|', color=RED if claimed else GREEN, ms=11, mew=2.0, alpha=la)
                if q < lim or claimed:
                    ax.plot([xs[k - 1]], [y], 'o', color=WHITE, ms=8, alpha=la * (0.6 + 0.4 * math.sin(9 * t)))
        if x0_ > 0:
            ax.plot([x0_], [y], 'o', color=mix(DIM, col, 0.5), ms=9, alpha=la)
        near = ease((span - 30) / 60)                        # the question's name, at its beginning, while the window is wide
        if near * la > 0.02:
            ax.text(x0_ - 0.22, y, name, color=WHITE, fontsize=21, ha='right', va='center', alpha=near * la * ease((now - asked) / 6))
            ax.text(x0_ + 0.16, y + 0.30, str(asked), color=GREY, fontsize=16, ha='left', va='center', alpha=near * la * ease((now - asked) / 6))
        far = ease((1.2 - span) / 0.8)
        if far * la > 0.02 and not fell:
            ax.text(0.75, y + 0.36, name, color=GREY, fontsize=20, ha='left', va='center', alpha=far * la)
        if fell:
            age = ease((now - end) / 0.012)
            pop = 1 - ease((now - end) / 0.03)
            ang = math.pi / 2 - 2 * math.pi * i / 6
            tx, ty = 8 + 3.0 * math.cos(ang), 4.5 + 2.7 * math.sin(ang)
            px, py = lerp(X(end), tx, ring), lerp(y, ty, ring)
            if claimed:
                ax.add_patch(mp.Circle((px, py), 0.16, fill=False, ec=col, lw=3, alpha=math_a))
            else:
                glowdot(ax, px, py, YELLOW, math_a, ms=15 + 9 * pop, r=4)
            if pop > 0:
                ax.add_patch(mp.Circle((px, py), 0.2 + 1.3 * (1 - pop), fill=False, ec=col, lw=2.0, alpha=0.7 * pop))
            ax.text(0.75, y + 0.36, name, color=WHITE, fontsize=22, ha='left', va='center', alpha=la)
            ax.text(px + 0.32, py, day + (', claimed' if claimed else ''), color=col if claimed else YELLOW, fontsize=20, ha='left', va='center',
                    alpha=la * age * (1 - ease(4 * ring)))
            if ring > 0.55:
                ha = 'center' if abs(math.cos(ang)) < 0.3 else ('left' if math.cos(ang) > 0 else 'right')
                off = 0.0 if ha == 'center' else 0.38 * (1 if ha == 'left' else -1)
                ax.text(px + off, py + (0.55 * (1 if math.sin(ang) > 0 else -1) if ha == 'center' else 0), name, color=WHITE, fontsize=22, ha=ha,
                        va='center', alpha=(ring - 0.55) / 0.45)
    # Fermat, the precedent: a thin line that ended in 1994
    if B.on(3) and u < 0.5:
        y = base + 0.35 + 5.75 * 1.22
        e = min(sweep, 1994.8)
        la = math_a * (1 - u * 2) * 0.8
        ax.plot([-0.2, X(e)], [y, y], color=mix(DIM, GREY, 0.3), lw=2.5, alpha=la, solid_capstyle='butt')
        if sweep > 1994.8:
            ax.plot([X(1994.8)], [y], 'o', color=GREY, ms=8, alpha=la)
        ax.text(0.7, y + 0.30, "Fermat's last theorem, asked in 1637, fell in 1994", color=GREY, fontsize=18, ha='left', va='center', alpha=la * B.a(3, 1.0))
    if ring > 0:                                             # threads between the six, faint and unexplained
        P = [(8 + 3.0 * math.cos(math.pi / 2 - 2 * math.pi * i / 6), 4.5 + 2.7 * math.sin(math.pi / 2 - 2 * math.pi * i / 6)) for i in range(6)]
        n = 0
        for i in range(6):
            for j in range(i + 1, 6):
                q = B.q(7, 3.0 + 0.28 * n, 1.6)
                n += 1
                if q > 0:
                    ax.plot([P[i][0], lerp(P[i][0], P[j][0], q)], [P[i][1], lerp(P[i][1], P[j][1], q)], color=GOLD, lw=1.3,
                            alpha=0.35 + 0.2 * math.sin(1.7 * t + n), zorder=1)
    k = B.win(2, 2, 0.8)
    if k > 0:
        txt(ax, 8, 5.2, 'The Cambrian explosion of mathematics', k * B.q(2, 1.1, 1.0), size=36, color=WHITE, ha='center')
