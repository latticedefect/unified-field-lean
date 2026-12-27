"""The Cambrian explosion, in life and in mathematics: one ribbon of time, read twice.

The viewer comes away with a shape: a very long quiet line and then a burst, first for life, then, on the same ribbon with the years
changed, for seven famous questions, one of them answered a generation ago. The film opens on the burst itself, runs the ribbon back to the single cells, and comes forward to the
burst again. Then one zoom into the last sliver of the same ribbon, from a billion years to two centuries, and another, from two centuries
to eight weeks; both are drawn to scale, from the dates.

Claims:
- life began close to four billion years ago and stayed small and mostly single-celled for about three billion years -> classical
- the Cambrian explosion, about 540 million years ago, produced most animal body plans still alive -> classical
- the years the questions were asked: Riemann 1859; Birch and Swinnerton-Dyer 1965; abc 1985 (Oesterlé, Masser); Beal 1993; Yang–Mills
  existence and Navier–Stokes as Clay problems 2000 -> classical; "more than a century and a half": the counter runs from 1859 to 2026
- Poincaré asked it in 1904: a closed three-dimensional space in which every loop can be pulled shut is the three-sphere; Perelman's three papers,
  November 2002 to July 2003, prove it with Richard Hamilton's Ricci flow (and surgery, not said here) -> classical; of the seven questions shown it is
  the only one answered before 2026
- the space of beat 4: a rotationally symmetric three-dimensional space, each circle standing for a sphere, and its Ricci flow, computed in `prepare` by the
  solver of p3_ricci; it rounds off without pinching (its narrowest place is 0.75 of its shoulder at the start, gone half way) and vanishes at 0.274; the eye
  moves closer as it shrinks -> computed; the loops are drawn on the surface that stands in for it
- Yang–Mills existence, OpenAI, 28 October 2026 -> intake/raw/yangmills_ym/submissions/openai-20261028
- the Riemann hypothesis, Levent Alpöge, 20 November 2026, certified by the Lean FRO and the Mathlib Initiative -> CLAUDE.md;
  leanprover-community.github.io/blog/posts/riemann-hypothesis
- Navier–Stokes blowup, Alpöge and Buckmaster, 20 November 2026 -> claimed; "a file that isn't public": the certificate whose hash the paper gives is not in
  the repository (README of github.com/tristanbuckmaster/navier-stokes, read again 26 December 2026; Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean:47)
- one dimension up loops are not enough: a sphere times a sphere is closed, four-dimensional, lets every loop be pulled shut, and is no sphere; if every sphere in it can be
  pulled shut as well, it has the shape (the homotopy type) of the four-sphere -> classical (Hurewicz, Whitehead). The loop and the sphere that close on screen ->
  schematic drawing. "For smooth spaces, a machine-checked claim says no": a smooth closed four-dimensional space with the homotopy type of the four-sphere that is not
  smoothly the four-sphere; OpenAI, 4 December 2026, and a second Lean proof by Levent Alpöge, 7 December; both checked by Andrew Sutherland
  (math.mit.edu/~drew/exotic4sphere, 8 December 2026) -> claimed: the written papers have no outside review yet (arXiv:2612.09805; Nature, by way of
  thenextweb.com); nothing of it is in the tree. The ring on the line stands at 4 December
- five parts: what the results say, how they were proved, how they are connected, then two parts that go deeper (Turok, Hartnoll and Connes in the fourth, Penrose in
  the fifth) -> the plan of the film; the well with four floors is a drawing of "deeper"
- abc: Alpöge and collaborators 7 December, OpenAI 12 December 2026 -> intake/raw/plans_2026-12-14/abc_port/NOTES.md; en.wikipedia.org/wiki/Abc_conjecture
- Beal, OpenAI, 14 December 2026 -> intake/raw/plans_2026-12-14/beal_port/NOTES.md
- the rank part of Birch and Swinnerton-Dyer, OpenAI, 19 December 2026 -> CLAUDE.md; thenextweb.com/news/openai-birch-swinnerton-dyer-rank-conjecture-proof
- the animals and the branching are drawings, not a phylogeny -> schematic drawing
Changed from the last cut: Fermat's last theorem no longer falls this year (it fell in 1994); each question is a line from the year it was
asked to the day it fell, to scale; the claimed one is drawn as claimed; the burst is shown by a true zoom from two centuries to eight weeks.
Poincaré (26 December, Tom: "you missed the poinclair in the intro"): his line, 1904 to 2003, his question and Perelman's flow, and his place in the middle of the ring.
Brought up to date 26 December: the fluid claim's missing file; the smooth question one dimension up; the five parts and their guides.
Refined 26 December: opens on the burst; Fermat's line is gone (nobody said what it was, and it was older than "the oldest of them").
"""
import os
from kit import *
from engine import cue as word_at

TITLE = 'A Cambrian explosion'
BEATS = [
    "Half a billion years ago, life on Earth did something strange.",
    "For about three billion years before that, it had stayed small and simple: single cells, dividing. Then, in what was geologically an instant, most of the body plans we still see today appeared together. It's called the Cambrian explosion.",
    ("Mathematics has just had one.", 1.6),
    ("Here are some of its most famous questions, each a line from the year it was asked. They sat open for decades. The oldest of them, about the prime numbers, waited more than a century and a half.", 0.4),
    "Only one had ever fallen. In nineteen oh four, Henri Poincaré asked: if a closed space of three dimensions lets every loop be pulled "
    "shut, must it be a sphere? Almost a century later, Grigori Perelman proved it must, with a flow that rounds space off. Keep that flow in mind. "
    "One dimension up, ask it of spheres as well as loops. Then, for smooth spaces, a machine-checked claim says no.",
    ("Now look closely at the end of the line, at this autumn.", 0.4),
    ("In about eight weeks, one after another, the rest gave way.", 1.4),
    "Nearly all came with a proof written out in full, so a computer could check every step. The claim about fluids still rests on a file that isn't public.",
    ("In five parts, we take them at face value. What do they say? How were they proved? Why do they seem to talk to each other? Then we go deeper, guided by "
     "the work of Neil Turok, Sean Hartnoll, Alain Connes and Roger Penrose.", 0.0,
     "In five parts, we take them at face value. What do they say? How were they proved? Why do they seem to talk to each other? Then we go deeper, guided by "
     "the work of Neil Turok, Sean Hartnoll, Alain Conn and Roger Penrose."),                      # Siri reads "Connes" with a z at the end
]

RIB = 3.0                                              # height of the ribbon


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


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


def alive(kind, x, y, t):
    """The animal's own way of moving: a tail beat, a bell that pulses, a body that ripples."""
    if kind == 'fish':
        return x, y + 0.075 * (1.0 - x) * np.sin(4 * x - 8 * t)
    if kind == 'worm':
        return x, y + 0.15 * np.sin(5 * x - 5 * t)
    if kind == 'jelly':
        q = math.sin(3.2 * t)
        return np.where(y > 0.05, x * (1 + 0.14 * q), x + 0.10 * np.sin(6 * y + 5 * t)), np.where(y > 0.05, y * (1 - 0.12 * q), y)
    if kind == 'star':
        r, a = np.hypot(x, y), np.arctan2(y, x) + 0.45 * np.hypot(x, y) * math.sin(2.1 * t) + 0.25 * t
        return r * np.cos(a), r * np.sin(a)
    if kind == 'shell':
        a = 0.35 * math.sin(1.5 * t)
        return x * math.cos(a) - y * math.sin(a), x * math.sin(a) + y * math.cos(a)
    if kind == 'trilobite':
        return x + 0.10 * np.sin(4 * y - 5 * t), y
    if kind == 'crab':
        return x + 0.16 * math.sin(3 * t) + np.where(y > 0.4, 0.10 * np.sign(x) * math.sin(7 * t), 0), y + np.where(y < -0.2, 0.06 * np.sin(9 * t + 9 * x), 0)
    return x * (1 + 0.05 * math.sin(2 * t)), y * (1 + 0.06 * math.sin(2 * t + 1))


def draw_creature(ax, kind, x, y, s, p, color, a=1.0, spin=0.0, lw=2.0, t=0.0):
    if p <= 0 or a <= 0:
        return
    c, d = math.cos(spin), math.sin(spin)
    for k, (px, py) in enumerate(creature(kind)):
        px, py = alive(kind, px, py, t)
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


def draw_burst(ax, x0, y0, p, a, s=1.0, creatures=True, t=0.0, k=1.0):
    """`k` thickens the lines; for p between 0 and 1 the tree is growing (or, run backwards, folding up)."""
    if p <= 0 or a <= 0:
        return
    for bx, by, st, i, trunk in branches():
        q = ease((p * 1.25 - 0.8 * st) / 0.55)
        if q <= 0:
            continue
        x, y = partial(bx, by, q)
        ax.plot(x0 + s * x, y0 + s * y, color=TCOL[i], lw=k * (3.2 if trunk else 1.3), alpha=a * (0.85 if trunk else 0.45), solid_capstyle='round')
    if creatures:
        for i, (kind, x, y, r) in enumerate(TIPS):
            draw_creature(ax, kind, x0 + s * (x * 1.12 + 0.10 * math.sin(1.3 * t + 2 * i)), y0 + s * (y * 1.12 + 0.25 + 0.09 * math.sin(1.7 * t + i)),
                          1.12 * s * r, ease((p - 0.30 - 0.03 * i) / 0.45), TCOL[i], a, spin=0.10 * math.sin(0.8 * t + i), t=t + i)


ROOT, NOW = 34.6, 40.0                                 # the Cambrian and today on the ribbon of beats 0 to 2 (one unit is a hundred million years)


@lru_cache(maxsize=None)
def cells(n=230):
    rng = np.random.default_rng(1)
    return np.column_stack([np.concatenate([rng.uniform(0.2, 5.0, 60), rng.uniform(0, 34.4, n - 60)]), rng.uniform(-0.23, 0.23, n), rng.uniform(0, 1, n)])


def draw_cells(ax, t, view, a):
    """Single cells that swell, pinch in two, and drift apart, over and over."""
    for k, (x, y, ph) in enumerate(cells()):
        if not view[0] < x < view[1]:
            continue
        c = (0.30 * t + ph) % 1.0
        d = 0.105 * ease((c - 0.35) / 0.45)            # how far the second half has pulled away
        x, y = x + 0.02 * math.sin(1.4 * t + k), RIB + y + 0.02 * math.sin(1.1 * t + 2 * k)
        th = 2.4 * k
        for off, al in ((0.0, 1.0), (d, 1 - ease((c - 0.86) / 0.14))) if d > 0 else ((0.0, 1.0),):
            px, py, r = x + off * math.cos(th), y + off * math.sin(th) * 0.6, 0.05 + 0.012 * ease(c / 0.35) * (1 - ease((c - 0.5) / 0.3))
            ax.add_patch(mp.Circle((px, py), r, facecolor=TEAL, edgecolor='#b8f0e2', lw=0.9, alpha=0.72 * a * al, zorder=3))
            ax.add_patch(mp.Circle((px, py), 0.36 * r, facecolor='#0f4a43', lw=0, alpha=0.85 * a * al, zorder=3.1))


def years(w):
    """A span of years in words."""
    for u, name in ((1e9, 'billion'), (1e6, 'million'), (1e3, 'thousand')):
        if w >= u:
            v = w / u
            return f'{v:.1f} {name}' if v < 10 and u == 1e9 else f'{v:.0f} {name}'
    return f'{w:.0f}'


def deep_time(fig, t, B):
    """Beats 0 to 2: the burst, the run back to the single cells, the run forward to the burst, and the zoom into today."""
    r0, r1 = B.s(1) - 0.15, cue(B, 1, 'stayed')                        # the run back
    boom = cue(B, 1, 'an instant') - 0.15
    z0, z1 = B.s(2) + 0.15, B.e(2) - 0.15
    cx = keyed(t, [(r0, ROOT), (r1, 1.75)]) if t < r1 else lerp(1.75, ROOT, min(1.0, (t - r1) / (boom - r1)) ** 1.7)
    if t < boom:
        cy, h = keyed(t, [(0.0, (3.55, 3.0)), (2.6, (4.95, 8.8)), (r0, (4.95, 8.6)), (r1, (RIB - 0.06, 1.35)), (r1 + 1.6, (RIB - 0.06, 1.55)), (boom, (RIB + 0.25, 2.9))])
    else:
        cy, h = keyed(t, [(boom, (RIB + 0.25, 2.9)), (boom + 2.6, (4.9, 9.0))])
    p = min(1.0, max(0.0, (t - 0.30) / 2.7)) * (1 - ease((t - r0) / 1.0)) if t < boom - 0.3 else max(0.0, min(1.0, (t - boom) / 3.4))
    p = p ** 0.75
    u = ease((t - z0) / (z1 - z0))                                     # the zoom into the end of the ribbon
    if u > 0:
        zoom_in(fig, t, B, u, p)
        return
    ax = cam(fig, cx, cy, h)
    ax.add_patch(mp.Rectangle((0, RIB - 0.34), NOW, 0.68, color='#16324a', alpha=0.9, lw=0, zorder=1))
    for y in (RIB + 0.34, RIB - 0.34):
        ax.plot([0, NOW], [y, y], color=BLUE, lw=1.2, alpha=0.55, zorder=1.1)
    draw_cells(ax, t, (cx - 0.95 * h, cx + 0.95 * h), 1.0)
    glowdot(ax, ROOT, RIB + 0.30, YELLOW, (1 - 0.5 * p) if (t < r0 + 1.0 or t > boom - 0.6) else 0, ms=16 + 6 * math.sin(6 * t), r=4)
    for s0 in (0.30, boom):                                            # the flash of the burst
        q = (t - s0) / 1.3
        if 0 < q < 1:
            ax.add_patch(mp.Circle((ROOT, RIB + 0.34), 5.5 * ease_out(q), fill=False, ec=YELLOW, lw=3 * (1 - q), alpha=0.6 * (1 - q), zorder=2))
    draw_burst(ax, ROOT, RIB + 0.34, p, 1.0, s=0.88, t=t)
    ax2 = cam(fig, zorder=2)
    ago = B.q(0, 0.0, 0.6) * (1 - at(t, boom + 0.3))
    ax2.text(8.0, 1.15, f'{max(0.54, 4.0 * (1 - cx / 40.0)):.1f} billion years ago', color=WHITE, fontsize=30, ha='center', va='center', alpha=ago)
    end = at(t, boom + 2.2, 0.8)
    if end > 0:
        ax2.text(8.0, 1.86, 'half a billion years ago', color=GREY, fontsize=22, ha='center', va='center', alpha=end)
        ax2.text(13.4, 1.86, 'today', color=GREY, fontsize=22, ha='center', va='center', alpha=end)
    txt(ax2, 8.0, 1.0, 'the Cambrian explosion', at(t, cue(B, 1, "It's called") - 0.1, 0.8), size=34, color=YELLOW, ha='center')


def zoom_in(fig, t, B, u, p):
    """Beat 2: the same ribbon, its last billion years stretched until two centuries fill the screen; the burst is left behind."""
    ax = cam(fig)
    w0, w1 = 1.5e9, W0[1] - W0[0]                                      # years across the fifteen units of the ribbon in view
    w = w0 * (w1 / w0) ** u
    today = 0.5 + 15.0 * (_day(12, 26) - W0[0]) / w1
    tx = lerp(13.4, today, ease(3 * u))                                # where today sits on the screen
    y, hh = lerp(2.6, BASE, ease(1.4 * u)), lerp(0.34, 0.16, ease(1.4 * u))
    ax.add_patch(mp.Rectangle((0, y - hh), lerp(13.4, 16.0, ease(4 * u)), 2 * hh, color=mix('#16324a', '#1d2638', 2 * u), alpha=0.95, lw=0, zorder=1))
    X = lambda ago: tx - 15.0 * ago / w
    gone = 1 - ease((u - 0.02) / 0.07)
    if gone > 0:
        draw_burst(ax, X(5.4e8), y + hh, p, gone, s=0.88 * (w0 / w) ** 0.35, t=t, k=1 + 4 * u)
        for x, yy, _ in cells():
            q = X((NOW - x) * 1e8)
            if q > 0:
                ax.plot([q], [y + yy * hh / 0.34], 'o', color=TEAL, ms=4, alpha=0.7 * gone, mec='none', zorder=2)
    for k in range(1, 10):                                             # marks at every ten, hundred, thousand years, and so on, before today
        step = 10.0 ** k
        gap = 15.0 * step / w
        if 0.25 < gap < 40:
            al = ease((gap - 0.25) / 0.6) * (1 - ease((u - 0.86) / 0.12))
            for j in range(0, int(tx / gap) + 1):
                x = tx - j * gap
                ax.plot([x, x], [y - hh, y - hh - lerp(0.10, 0.24, ease(gap / 3))], color=GREY, lw=1.6, alpha=0.9 * al, zorder=2)
    glow(ax, [tx, tx], [y - hh, y + hh], YELLOW, 0.9 * (1 - ease((u - 0.8) / 0.2)), lw=3, r=2)
    ax.text(8.0, y + 0.95, f'the last {years(w)} years', color=GREY, fontsize=28, ha='center', va='center', alpha=ease(8 * u) * (1 - ease((u - 0.93) / 0.07)))
    k = at(t, cue(B, 2, 'just'), 0.7) * (1 - at(t, B.e(2) - 0.5, 0.5))
    txt(ax, 8, 5.4, 'The Cambrian explosion of mathematics', k, size=38, color=WHITE, ha='center')


# ----------------------------------------------------------------------------------------------------------------- the questions

def _day(m, d):
    """A day of 2026 as a fraction of a year."""
    return 2026 + (sum([31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][:m - 1]) + d - 0.5) / 365


# name, asked, settled, height above the ribbon, colour, day label
QS = [('Yang–Mills exists', 2000, _day(10, 28), 4.32, PURPLE, '28 October'),
      ('the Riemann hypothesis', 1859, _day(11, 20), 3.58, BLUE, '20 November'),
      ('Navier–Stokes', 2000, _day(11, 20), 2.84, RED, '20 November'),
      ('abc', 1985, _day(12, 7), 2.10, TEAL, '7 December'),
      ('Beal', 1993, _day(12, 14), 1.36, GOLD, '14 December'),
      ('Birch and Swinnerton-Dyer', 1965, _day(12, 19), 0.62, GREEN, '19 December')]
PO = (1904.0, 2003.3, 5.06, PINK)                          # Poincaré's question and Perelman's answer (November 2002 to July 2003): asked, answered, height, colour
W0, W1 = (1825.0, 2047.0), (_day(10, 14), _day(12, 31))      # the two windows of years


def window(u):
    """The years on screen when the zoom is a share u done: the width shrinks geometrically, the end of the line stays in view."""
    w0, w1 = W0[1] - W0[0], W1[1] - W1[0]
    w = w0 * (w1 / w0) ** u
    s = (w - w1) / (w0 - w1)                                 # the centre moves with the width, so the motion looks like one zoom
    c = (W1[0] + W1[1]) / 2 + s * ((W0[0] + W0[1]) / 2 - (W1[0] + W1[1]) / 2)
    return c - w / 2, c + w / 2


BASE = 1.15                                            # height of the second ribbon


def ring_place(i, k=1.0):
    a = math.pi / 2 - 2 * math.pi * i / 6
    return a, 8 + 3.5 * k * math.cos(a), 4.55 + 2.85 * k * math.sin(a)


FLOORS = ((8.0, 6.95, 4.7, 1.05), (8.0, 5.20, 3.85, 0.86), (8.0, 3.75, 3.15, 0.70), (8.0, 2.55, 2.58, 0.57), (8.0, 1.55, 2.12, 0.46))      # the well: centre and half axes
GUIDES = ('Neil Turok', 'Sean Hartnoll', 'Alain Connes', 'Roger Penrose')


def mouth(i):
    """The i-th question on the rim of the well that the ring opens into: a twelfth of a turn on, so that no thread runs behind a name."""
    a = math.pi / 2 - 2 * math.pi * (i + 0.5) / 6
    cx, cy, rx, ry = FLOORS[0]
    return cx + rx * math.cos(a), cy + ry * math.sin(a)


def well(ax, t, B, deep, end):
    """End of beat 8: the ring tips over and is the mouth of a well; the light of the six questions runs down it, one floor for each guide."""
    a = deep * (1 - ease(1.8 * end))
    if a <= 0:
        return
    say = [cue(B, 8, g.split()[0]) - 0.12 for g in GUIDES]
    down = float(np.interp(t, [cue(B, 8, 'deeper') - 0.1] + [s + 0.25 for s in say], [0.0, 1.0, 2.0, 3.0, 4.0]))      # how far the light has come
    th = np.linspace(0, 2 * math.pi, 121)
    for k, (cx, cy, rx, ry) in enumerate(FLOORS):
        on = 1.0 if k == 0 else ease((down - k + 0.45) / 0.45)
        if on <= 0:
            continue
        hot = math.exp(-((t - say[k - 1] - 0.3) / 0.45) ** 2) if k else 0.0
        col = mix(GOLD, YELLOW, hot)
        ax.fill(cx + rx * np.cos(th), cy + ry * np.sin(th), color=col, alpha=(0.05 + 0.12 * hot) * a * on, lw=0, zorder=1.2 + 0.1 * k)
        glow(ax, cx + rx * np.cos(th), cy + ry * np.sin(th), col, a * on * (0.35 + 0.45 * hot), lw=2.0 + 1.5 * hot, r=2, zorder=1.3 + 0.1 * k)
        if k:
            now = max((j for j in range(4) if t >= say[j]), default=0) + 1
            ax.text(cx, cy, GUIDES[k - 1], color=mix(GREY, WHITE, 1.0 if k == now else 0.35), fontsize=30 - 1.6 * k, ha='center', va='center', alpha=a * at(t, say[k - 1], 0.35), zorder=6,
                    bbox=dict(boxstyle='round,pad=0.12', fc=BG, ec='none', alpha=0.75 * a * at(t, say[k - 1], 0.35)))
    for i in range(6):                                                 # the six threads, and the light on its way down them
        K = np.linspace(0, down, 60)
        P = np.array([[np.interp(v, range(5), [f[j] for f in FLOORS]) for j in range(4)] for v in K])
        an = math.pi / 2 - 2 * math.pi * (i + 0.5) / 6
        x, y = P[:, 0] + P[:, 2] * math.cos(an), P[:, 1] + P[:, 3] * math.sin(an)
        ax.plot(x, y, color=GOLD, lw=2.0, alpha=0.55 * a, zorder=1.25, solid_capstyle='round')
        if down > 0.02:
            glowdot(ax, x[-1], y[-1], GOLD, a, ms=9, r=3, zorder=5)


def prepare(work):
    """The space of beat 4: two balls joined by a wide neck, and its Ricci flow, computed by the solver of p3_ricci. It rounds off and never pinches."""
    path = data_path(work, 'p1_burst.npz')
    if os.path.exists(path):
        return
    from sec import p3_ricci as R
    d, R1, R2, neck, n = 0.95, 1.0, 0.80, 0.55, 121
    Z = np.linspace(-d - R1, d + R2, 8001)
    ball = lambda c, q: np.sqrt(np.clip(q * q - (Z - c) ** 2, 0, None))
    r = np.maximum(np.maximum(ball(-d, R1), ball(d, R2)), np.where(np.abs(Z) < d, neck, 0.0))
    z, r = R._soften(*R._even(Z, r, 181)[:2], 150)
    z, r, L = R._even(z, r, n)
    run = R.neck_flow(R._poles(r.copy(), L / (n - 1)), L)
    z = [R._profile(psi, L) for _, psi, L in run]
    np.savez(path, t=np.array([q[0] for q in run]), z=np.array([a - a[-1] / 2 for a in z]), r=np.array([q[1] for q in run]))


@lru_cache(maxsize=1)
def lump():
    return dict(np.load(data_path(workdir(), 'p1_burst.npz')))


def poincare(fig, ax, t, B, X, a, ring, end, deep):
    """Beat 4: the one line that had already ended. Loops are pulled shut on a lumpy space, the flow rounds it off, and the point it shrinks to is
    the end of the line. Returns how much of the light it takes from the other lines."""
    asked, done, dy, col = PO
    y = BASE + 0.24 + dy * 1.22
    c_only, c_04, c_if, c_loop, c_shut, c_must = (cue(B, 4, w) for w in ('Only one', 'In nineteen', 'if a closed', 'lets every', 'pulled', 'must it'))
    c_cent, c_per, c_flow, c_keep, c_up, c_smooth, c_claim = (cue(B, 4, w) for w in ('Almost a', 'Grigori', 'proved it', 'Keep that', 'One dimension', 'for smooth',
                                                                                     'a machine-checked'))
    s3, open_ = B.s(3), cue(B, 3, 'They sat')
    sweep = float(np.interp(t, [s3 - 0.2, s3 + 0.9, cue(B, 3, 'each a line'), cue(B, 3, 'asked') + 0.3, open_ + 1.7], [1825, 1861, 1955, 2000, 2026.8]))
    if sweep < asked:
        return 0.0
    here = at(t, c_only - 0.15, 0.6) * (1 - at(t, B.e(4) - 0.5, 0.7))
    c_him, c_fell = cue(B, 4, 'Henri') - 0.2, cue(B, 4, 'ever fallen')
    ball = at(t, c_him, 0.6) * (1 - at(t, B.e(4) - 0.5, 0.5))
    old = at(t, cue(B, 3, 'The oldest') - 0.1, 0.6) * (1 - at(t, c_only - 0.2, 0.5))
    la = a * (1 - 0.7 * old) * (1 - ring)
    x0_, x1_ = X(asked), X(min(sweep, done))
    land = c_keep + 0.10                                               # the space has shrunk to a point, and the point is the end of the line
    if la > 0 and x1_ > -0.5:
        ax.plot([max(-0.2, x0_), x1_], [y, y], color=mix(DIM, col, 0.55 + 0.45 * here), lw=5 + 2 * here, alpha=la, solid_capstyle='butt')
        ax.plot([x0_], [y], 'o', color=col, ms=10, alpha=la)
        ax.text(x0_ - 0.08, y + 0.38, "Poincaré's conjecture", color=WHITE, fontsize=23, ha='left', va='center', alpha=la * ease((sweep - asked) / 4))
        if sweep > done:
            glowdot(ax, X(done), y, YELLOW, la, ms=15 + 12 * math.exp(-1.5 * max(0.0, t - land)) * (t > land), r=4)
            for age in ((t - land) / 1.2, (t - c_fell) / 1.6):
                if not 0 < age < 1:
                    continue
                draw_burst(ax, X(done), y, min(1.0, 1.3 * age), 1 - ease((age - 0.6) / 0.4), s=0.30, creatures=False, k=0.7)
        q = min(1.0, max(0.0, (t - c_cent + 0.1) / (c_per - c_cent + 0.3)))      # the years it waited
        if q > 0:
            glowdot(ax, lerp(x0_, X(done), q), y, WHITE, here * (q < 1), ms=12)
        ax.text(X(done) + 0.36, y, 'Perelman, 2003', color=YELLOW, fontsize=23, ha='left', va='center', alpha=la * here * at(t, c_per - 0.1, 0.5) * (1 - at(t, c_up - 0.35, 0.4)))
        q = at(t, c_up + 0.15, 1.1) * here                             # one dimension up: the line goes on to this December, and stops at a claim
        if q > 0:
            x4 = X(_day(12, 4))
            ax.plot([X(done), lerp(X(done), x4, q)], [y, y], color=RED, lw=4, ls=(0, (2.2, 1.6)), alpha=la * q, zorder=3)
            r4 = at(t, c_up + 1.0, 0.4) * here
            ax.add_patch(mp.Circle((x4, y), 0.155, fc=BG, ec=RED, lw=3, alpha=la * r4, zorder=6))
            both = at(t, cue(B, 4, 'ask it') - 0.3, 0.5) * (1 - at(t, c_claim - 0.2, 0.5)) * here
            if both > 0:                                               # what is asked one dimension up: every loop, and every sphere, can be pulled shut
                cx_ = cam(fig, zorder=4)
                gs, gl = ease((t - cue(B, 4, 'spheres as') - 0.15) / 1.3), ease((t - cue(B, 4, 'loops. Then') - 0.05) / 1.1)
                w = np.linspace(0, 2 * math.pi, 161)
                r_ = 1.25 * (1 - gl) * (1 + 0.10 * np.sin(3 * w + 2 * t))
                if gl < 0.985:
                    glow(cx_, 4.9 + 1.15 * r_ * np.cos(w), 3.55 + r_ * np.sin(w), GOLD, both, lw=5, r=2)
                glowdot(cx_, 4.9, 3.55, GOLD, both * ease((gl - 0.80) / 0.15), ms=11)
                if gs < 0.985:
                    Sb = Scene3(rot3(0.4 + 0.3 * t, 0.35), 11.1, 3.55, 1.0)
                    Sb.ball((0, 0, 0), 1.25 * (1 - gs), GOLD, n=16)
                    Sb.draw(cx_, 0.9 * both)
                glowdot(cx_, 11.1, 3.55, GOLD, both * ease((gs - 0.80) / 0.15), ms=11)
                txt(cx_, 4.9, 1.65, 'every loop closes', both, size=26, color=WHITE, ha='center')
                txt(cx_, 11.1, 1.65, 'every sphere too', both, size=26, color=WHITE, ha='center')
            txt(ax, 14.95, y + 0.34, 'one dimension up, smooth', la * here * at(t, c_smooth - 0.1, 0.5), size=23, color=WHITE, ha='right')
            txt(ax, x4, y - 0.36, 'claimed: no', la * here * at(t, c_claim - 0.1, 0.5), size=24, color=RED, ha='center')
        ax.text(x0_ + 0.25, y - 0.42, '1904', color=GREY, fontsize=22, ha='center', va='center', alpha=la * here * at(t, c_04 - 0.1, 0.5))
    for i, (_, y_asked, _, dy_, col_, _) in enumerate(QS):                 # a light runs along each of the others to today, and finds no end
        u = (t - c_only - 0.10 * i) / 2.1
        if 0 < u < 1:
            yy = BASE + 0.24 + dy_ * 1.22
            glowdot(ax, lerp(X(y_asked), X(2026.8), ease(u)), yy, mix(col_, WHITE, 0.6), a * min(1, 5 * (1 - u)), ms=11, r=3, zorder=5)
    if ball > 0:
        from sec import p3_ricci as R
        d = lump()
        flow = min(1.0, max(0.0, (t - c_flow + 0.1) / (land - 0.45 - c_flow)))
        k = (1 - (1 - flow) ** 2.2) * (len(d['t']) - 2)                     # quickly at first, slowly at the end, where it gets round
        i = int(k)
        z, rr = (d[w][i] + (k - i) * (d[w][i + 1] - d[w][i]) for w in 'zr')
        come = ease((t - c_him) / 2.6)                                    # it grows out of the year the question was asked
        go = ease((t - land + 0.45) / 0.45)                              # the last of it runs to the end of the line
        big = 1.75 * (float(d['r'][0].max()) / max(0.05, float(rr.max()))) ** 0.80     # the eye moves closer as it shrinks
        cx, cy = lerp(lerp(x0_, 8.0, come), X(done), go), lerp(lerp(y, 3.75, come), y, go)
        sc = big * come * (1 - 0.97 * go)
        rot = rot3(0.36 + 0.10 * math.sin(0.5 * t), 0.36, 0.0)
        bx = cam(fig, zorder=4)
        if go < 0.97:
            Sc = Scene3(rot, cx, cy, sc)
            R.lathe(Sc, *R.thin(z, rr, 61), '#4f86c6')
            Sc.draw(bx, ball)
            c = np.linspace(0, 2 * math.pi, 121)
            rings = at(t, c_cent, 0.7) * (1 - go)                          # circles that show how round it is getting
            if rings > 0:
                for x in np.linspace(z[0], z[-1], 11)[1:-1]:
                    h = float(np.interp(x, z, rr))
                    q = Sc.project(np.column_stack([np.full(121, x), h * np.cos(c), h * np.sin(c)]))
                    on = (np.column_stack([np.zeros(121), np.cos(c), np.sin(c)]) @ rot.T)[:, 2] > 0
                    bx.plot(np.where(on, q[:, 0], np.nan), np.where(on, q[:, 1], np.nan), color='#bcd6f5', lw=1.5, alpha=0.7 * ball * rings, zorder=5)
            lp = at(t, c_loop - 0.5, 0.5) * (1 - at(t, c_cent - 0.2, 0.5)) * ball
            if lp > 0:                                                    # two loops slide off, one over each end, and close
                for j, (a0, a1) in enumerate(((0.10, z[-1]), (-0.45, z[0]))):
                    g = ease((t - c_loop - 0.25 * j) / (c_shut + 0.9 - c_loop))
                    x = lerp(a0, a1, g)
                    xx = np.clip(x + 0.08 * (1 - g) * np.sin((3 + j) * c + 2 * t), z[0], z[-1])
                    hh = np.interp(xx, z, rr) + 0.025
                    q = Sc.project(np.column_stack([xx, hh * np.cos(c), hh * np.sin(c)]))
                    if g < 0.995:
                        on = (np.column_stack([np.zeros(121), np.cos(c), np.sin(c)]) @ rot.T)[:, 2] > 0
                        glow(bx, np.where(on, q[:, 0], np.nan), np.where(on, q[:, 1], np.nan), GOLD, lp, lw=4.6, r=2, zorder=6)
                    else:
                        glowdot(bx, q[0, 0], q[0, 1], GOLD, lp, ms=11, zorder=7)
            m = at(t, c_must - 0.15, 0.6) * (1 - at(t, c_flow - 0.2, 0.5)) * ball      # must it be this?
            if m > 0:
                w = np.linspace(0, 2 * math.pi, 160)
                bx.plot(cx + 1.42 * sc * np.cos(w + 0.2 * t), cy + 1.42 * sc * np.sin(w + 0.2 * t), color=WHITE, lw=2.6, ls=(0, (5, 4)), alpha=0.85 * m, zorder=8)
                bx.text(cx + 1.42 * sc + 0.35, cy + 0.9, '?', color=WHITE, fontsize=44, ha='left', va='center', alpha=m)
        else:
            glowdot(bx, cx, cy, WHITE, 1 - ease((t - land) / 0.4), ms=12, r=3)
        note = at(t, c_if + 0.4, 0.6) * (1 - at(t, c_keep - 0.8, 0.5)) * ball
        bx.text(8.0, 6.62, 'a surface standing in for a space of three dimensions', color=GREY, fontsize=20, ha='center', va='center', alpha=note)
    if ring > 0:                                                           # among the others it stands in the middle: it is answered, and it comes back
        px, py = lerp(-0.6, 8.0, ring), lerp(y, 4.55, ring)
        da = ring * (1 - ease(1.6 * end)) * (1 - ease(2 * deep))
        glowdot(ax, px, py, YELLOW, da, ms=15, r=4)
        ax.text(px, py - 0.55, 'Poincaré', color=WHITE, fontsize=25, ha='center', va='center', alpha=da * ease((ring - 0.55) / 0.45), zorder=7)
        ax.text(px, py - 1.0, '2003', color=GREY, fontsize=22, ha='center', va='center', alpha=da * ease((ring - 0.55) / 0.45), zorder=7)
    return here * (lerp(0.45, 0.97, at(t, c_him + 0.6, 1.4) * ball) + 0.03 * at(t, c_up - 0.3, 0.6) * ball)


def draw(fig, t, B):
    if t < B.e(2) - 0.15:
        deep_time(fig, t, B)
        return
    c0, c1 = cue(B, 7, 'The claim') - 0.4, B.s(8) + 0.2                       # closer, while the unchecked one is read
    p0 = cue(B, 4, 'One dimension') - 0.2                                     # and closer while the one line goes on
    ax = cam(fig, *keyed(t, [(p0, (8.0, 4.5, 9.0)), (p0 + 1.4, (10.3, 6.95, 5.6)), (B.e(4) - 0.35, (10.35, 7.0, 5.5)), (B.s(5) + 0.75, (8.0, 4.5, 9.0)),
                             (c0, (8.0, 4.5, 9.0)), (c0 + 2.6, (7.0, 4.75, 7.4)), (c1, (6.85, 4.75, 7.1)), (c1 + 1.6, (8.0, 4.5, 9.0))]), zorder=1)
    u = ease((t - cue(B, 5, 'look') + 0.1) / (B.e(5) - cue(B, 5, 'look')))
    y0, y1 = window(u)
    X = lambda y: 0.5 + 15.0 * (y - y0) / (y1 - y0)
    s7 = B.s(8)
    ring = at(t, cue(B, 8, 'five parts') - 0.1, 1.9)
    deep = at(t, cue(B, 8, 'Then we go') - 0.15, 1.1)          # the ring tips over into the mouth of a well
    end = at(t, B.e(8) - 0.25, 1.0)                            # the last picture: one light sets off along a line, which is where the next section starts
    line_a = 1 - ring
    ax.add_patch(mp.Rectangle((0.0, BASE - 0.16), 16.0, 0.32, color='#1d2638', alpha=line_a, lw=0))
    span = y1 - y0
    for step, lo, hi in ((50, 60, 1e9), (10, 14, 120), (1, 1.6, 20)):      # years while the window is wide, then months
        f = line_a * ease((span - lo) / (0.6 * lo)) * (ease((hi - span) / (0.5 * hi)) if hi < 1e8 else 1)
        if f <= 0.02:
            continue
        for yr in range(int(math.ceil(y0 / step) * step), int(y1) + 1, step):
            if yr <= 2026 + (step < 50):
                ax.plot([X(yr)] * 2, [BASE - 0.16, BASE - 0.28], color=GREY, lw=1.2, alpha=f)
                if step > 1 or span > 4 and yr % 2 == 0:
                    ax.text(X(yr), BASE - 0.36, str(yr), color=GREY, fontsize=22, ha='center', va='top', alpha=f)
    f = line_a * ease((0.9 - span) / 0.6) * (1 - at(t, cue(B, 7, 'The claim') - 0.4, 0.8))
    if f > 0.02:
        for m, name in ((10, 'October'), (11, 'November'), (12, 'December')):
            s, e = _day(m, 1), _day(m, 31)
            for d in range(1, 32):
                x = X(_day(m, d) - 0.5 / 365)
                if 0 < x < 16:
                    ax.plot([x, x], [BASE - 0.16, BASE - (0.30 if d == 1 else 0.20)], color=GREY, lw=1.6 if d == 1 else 0.7, alpha=f)
            ax.text(min(15.0, max(1.3, X((s + e) / 2))), BASE - 0.38, name + ' 2026' * (m == 11), color=GREY, fontsize=22, ha='center', va='top', alpha=f)
    # the years go by: a line only exists up to the sweeping year
    s3, open_ = B.s(3), cue(B, 3, 'They sat')
    T0 = _day(10, 20)
    sweep = float(np.interp(t, [s3 - 0.2, s3 + 0.9, cue(B, 3, 'each a line'), cue(B, 3, 'asked') + 0.3, open_ + 1.7], [1825, 1861, 1955, 2000, T0]))
    now = lerp(sweep, W1[1], min(1.0, max(0.0, (t - B.s(6) + 0.1) / (B.e(6) - B.s(6) - 0.2)))) if B.on(6) else sweep
    k = (1 - at(t, open_ + 1.7, 0.6))
    if k > 0:
        ax.plot([X(sweep)] * 2, [BASE, 7.9], color=WHITE, lw=1.4, ls=(0, (2, 4)), alpha=0.7 * k)
        ax.text(X(sweep), 8.55, str(int(sweep)), color=WHITE, fontsize=30, ha='center', va='center', alpha=k * at(t, s3, 0.5))
    if B.on(6):
        ax.plot([X(now)] * 2, [BASE, 7.7], color=WHITE, lw=1.4, alpha=0.6 * (1 - at(t, B.e(6) - 0.6, 0.6)))
    old = at(t, cue(B, 3, 'The oldest') - 0.1, 0.6) * (1 - at(t, B.s(4) - 0.2, 0.6))            # the one that waited longest
    fluid = at(t, cue(B, 7, 'The claim') - 0.15, 0.6) * (1 - at(t, s7, 0.6))                       # the one still being read
    r0, r1 = cue(B, 7, 'a proof written') - 0.1, cue(B, 7, 'step') + 0.5                         # the machine reads each proof through
    say = [cue(B, 8, 'What do') - 0.1, cue(B, 8, 'How were') - 0.1]
    talk = cue(B, 8, 'Why do') - 0.2
    dark = poincare(fig, ax, t, B, X, line_a if ring <= 0 else 1.0, ring, end, deep)
    line_a *= 1 - dark
    for i, (name, asked, fell_on, dy, col, day) in enumerate(QS):
        y = BASE + 0.24 + dy * 1.22
        if now < asked:
            continue
        fell = now >= fell_on
        claimed = name == 'Navier–Stokes'
        focus = 1 - 0.70 * old * (asked != 1859) - 0.70 * fluid * (not claimed)
        x0_, x1_ = max(-0.2, X(asked)), X(min(now, fell_on))
        la = line_a * focus
        if x1_ > x0_ and la > 0:
            ax.plot([x0_, x1_], [y, y], color=mix(DIM, col, 0.85 if fell else 0.45 + 0.4 * old), lw=5 + 2 * old * (asked == 1859), alpha=la, solid_capstyle='butt')
        if t > r0 and la > 0:
            n = max(4, int((x1_ - 0.95) / 0.115))
            q = (t - r0) / (r1 - r0)
            if claimed:                                                    # not read to the end yet: the reader goes back and forth
                q = min(q, 0.62) if q < 0.62 or t < cue(B, 7, 'The claim') else 0.62 - 0.14 * (1 - math.cos(2.2 * (t - cue(B, 7, 'The claim'))))
            xs = np.linspace(0.6, x1_ - 0.35, n)
            k = int(n * min(1.0, max(0.0, q)))
            if k > 0:
                m = int(n * min(0.62, max(0.0, (t - r0) / (r1 - r0)))) if claimed else k
                ax.plot(xs[:m], np.full(m, y), '|', color=RED if claimed else GREEN, ms=12, mew=2.2, alpha=la)
                if q < 1 or claimed:
                    glowdot(ax, xs[k - 1], y, WHITE, la, ms=9, r=2)
        if x0_ > 0:
            ax.plot([x0_], [y], 'o', color=mix(DIM, col, 0.7), ms=10, alpha=la)
        if la > 0:
            ax.text(max(0.75, x0_ - 0.08), y + 0.38, name, color=WHITE, fontsize=23, ha='left', va='center', alpha=la * ease((now - asked) / 4))
        if asked == 1859:                                                  # how long it waited, counted along its own line
            q = min(1.0, max(0.0, (t - cue(B, 3, 'about the prime')) / (B.e(3) - cue(B, 3, 'about the prime') - 0.2)))
            v = lerp(1859, 2026.8, q)
            k = old * (q > 0)
            glowdot(ax, X(v), y, WHITE, k, ms=12)
            ax.text(max(8.4, X(v) + 0.1), y + 0.42, f'{int(v - 1859)} years', color=YELLOW, fontsize=28, ha='right', va='center', alpha=k)
        if not fell:
            continue
        age = t - (B.s(6) - 0.1 + (fell_on - T0) / (W1[1] - T0) * (B.e(6) - B.s(6) - 0.2))       # seconds since it fell
        ang, tx, ty = ring_place(i)
        named = (1 - ease(2.5 * deep)) * (1 - ease(2 * end))
        tx, ty = lerp(tx, mouth(i)[0], deep), lerp(ty, mouth(i)[1], deep)
        px, py = lerp(X(fell_on), tx, ring), lerp(y, ty, ring)
        if i == 1:
            px, py = lerp(px, 1.2, end), lerp(py, 1.35, end)
        da = (1 - end if i != 1 else 1.0) * lerp(focus, 1, ring)
        if claimed:
            ax.add_patch(mp.Circle((px, py), 0.18, fc=BG, ec=col, lw=3, alpha=da, zorder=6))
        else:
            glowdot(ax, px, py, mix(YELLOW, WHITE, end), da, ms=lerp(15 + 12 * max(0.0, 1 - age), 9, end), r=4)
            draw_burst(ax, px, py, min(1.0, 1.2 * age), 1 - ease((age - 0.8) / 1.0), s=0.30, creatures=False, k=0.7)
        for s0 in say:                                                     # each question of the voice runs once round the six
            q = (t - s0 - 0.13 * i) / 0.8
            if 0 < q < 1:
                ax.add_patch(mp.Circle((px, py), 0.2 + 0.75 * q, fill=False, ec=col, lw=4 * (1 - q), alpha=1 - q))
        lab = line_a * (1 - ease(3 * ring)) * focus
        if claimed:
            ax.text(px + 0.36, py, 'claimed', color=col, fontsize=24, ha='left', va='center', alpha=lab * ease(4 * age))
        else:
            ax.text(px + 0.36, py, day, color=YELLOW, fontsize=22, ha='left', va='center', alpha=lab * ease(4 * age) * (1 - ease((age - 1.7) / 0.7)))
        if ring > 0.55:
            ha = 'center' if abs(math.cos(ang)) < 0.3 else ('left' if math.cos(ang) > 0 else 'right')
            off = 0.0 if ha == 'center' else 0.45 * (1 if ha == 'left' else -1)
            ax.text(tx + off, ty + (0.62 * (1 if math.sin(ang) > 0 else -1) if ha == 'center' else 0), name.replace('and S', 'and\nS'), color=WHITE, fontsize=25, ha=ha,
                    va='center', alpha=(ring - 0.55) / 0.45 * named)
            if claimed:
                ax.text(tx + off, ty - 0.52, 'claimed', color=col, fontsize=22, ha=ha, va='center', alpha=(ring - 0.55) / 0.45 * named)
    if t > talk:                                                           # threads between the six, with something passing along each: not explained yet
        P = [(lerp(ring_place(i)[1], mouth(i)[0], deep), lerp(ring_place(i)[2], mouth(i)[1], deep)) for i in range(6)] + [(8.0, lerp(4.55, FLOORS[0][1], deep))]
        n = 0
        for i in range(7):
            for j in range(i + 1, 7):
                if (i, j) == (0, 3):                              # it would run through the middle one
                    continue
                q = at(t, talk + 0.09 * n, 0.8)
                a = q * (1 - ease(1.6 * end)) * (1 - 0.65 * deep) * (1 - deep * (j == 6))
                n += 1
                if a <= 0:
                    continue
                ax.plot([P[i][0], lerp(P[i][0], P[j][0], q)], [P[i][1], lerp(P[i][1], P[j][1], q)], color=GOLD, lw=1.6, alpha=0.45 * a, zorder=1)
                v = (0.55 * (t - talk) + 0.37 * n) % 1.0
                v = v if n % 2 else 1 - v
                if q > 0.95:
                    glowdot(ax, lerp(P[i][0], P[j][0], v), lerp(P[i][1], P[j][1], v), GOLD, a * math.sin(math.pi * v), ms=7, r=2, zorder=2)
    well(ax, t, B, deep, end)
    if end > 0:
        ax.plot([1.2, lerp(1.2, 15.35, end)], [1.35, 1.35], color=DIM, lw=1.5, alpha=end, zorder=1)
