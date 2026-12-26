"""The question: is there one mechanism underneath? Six live pictures from the sections before, and what they share.

The viewer comes away with one observation that the rest of the video is about: each of these questions is about a whole thing (all the
primes, every solution, a whole field, a whole flow), and each is measured one place at a time. So what matters is what the places owe
each other. The six pictures shrink to rows of places; one place is pushed; the row turns into a beam on a pivot, which is where Part II
starts.

Claims:
- the zeros of zeta, the staircase and the prime sums are built one prime at a time (the Euler product, the explicit formula) -> classical
- abc and Beal are statements about the primes dividing each term -> classical
- the L-function of a curve is a product over primes of local counts -> classical; `order_curveL_eq_finrank` for the rank
- Yang–Mills on a lattice is a product of one weight per little square -> classical (Wilson)
- a flow follows each parcel of fluid along its path -> classical
- that the places of a number must balance is the product formula -> classical, shown in `p2_balance`
- the rows of places are a drawing of the idea, not data -> schematic drawing
Changed from the last cut: the ring of six icons with threads and a question mark asserted a link and showed nothing; now the six moving
pictures themselves come back, and the shared shape is drawn out of them.
"""
from kit import *
import clips

TITLE = 'The question'
BEATS = [
    ("So here they are: the primes, sums of powers, points on curves, the strong force, and water.", 0.6),
    ("Six questions from corners of mathematics that hardly ever speak to each other, and six answers within a few weeks, one of them still being "
     "checked. Is that a coincidence?", 0.4),
    ("Look at how each one is asked. The primes come in one at a time. A sum of powers is taken apart prime by prime. A curve's points are "
     "counted at each prime in turn. The force is built up from one little square at a time, and a flow is followed parcel by parcel.", 0.5),
    ("What we want to know is always about the whole thing. What we can measure is always one place at a time.", 0.8),
    ("So the real question is what the places owe each other. If something changes at one of them, what has to give at the others?", 1.4),
    "That turns out to be what the proofs are about. Let's open them.",
]
# section, beat, from second, to second, frames; the row of places it becomes; colour
CLIPS = [(('p1_riemann', 4, 1.0, 6.0, 40), 'primes', BLUE), (('p1_abc', 2, 1.0, 6.0, 40), 'primes', TEAL),
         (('p1_abc', 4, 1.0, 6.0, 40), 'primes', GOLD), (('p1_bsd', 2, 1.0, 6.0, 40), 'primes', GREEN),
         (('p1_yangmills', 2, 1.0, 6.0, 40), 'squares', PURPLE), (('p1_fluids', 2, 1.0, 6.0, 40), 'parcels', RED)]
P = [2, 3, 5, 7, 11, 13, 17, 19, 23]


def prepare(work):
    clips.ensure(work, [c for c, _, _ in CLIPS])


def draw(fig, t, B):
    ax = cam(fig)
    sh = ease((t - B.s(2)) / 1.6) if B.on(2) else 0.0           # the pictures move to the left and shrink
    whole = B.q(3, 0.3, 1.6)
    push = B.q(4, 1.2, 1.6)
    beam = B.q(4, 5.2, 2.0)
    for i, (spec, kind, col) in enumerate(CLIPS):
        gx, gy = 2.95 + 5.05 * (i % 3), 6.35 - 3.35 * (i // 3)
        ry = 8.0 - 1.24 * i
        cx, cy, w = lerp(gx, 1.75, sh), lerp(gy, ry, sh), lerp(4.85, 1.95, sh)
        gone = 1 - beam
        a = B.q(0, 0.5 + 0.75 * i, 0.9) * gone
        clips.tile(ax, clips.clip(*spec), t + 1.3 * i, cx, cy, w, a, border=mix(BG, col, 0.75))
        if not B.on(2):
            continue
        for k in range(9):                                       # its places, one at a time
            q = B.q(2, 1.6 + 1.75 * i + 0.13 * k, 0.5)
            if q <= 0:
                continue
            x = 3.75 + 1.02 * k
            y = ry
            if whole > 0:                                        # and the whole they add up to
                pulse = 0.5 + 0.5 * math.sin(2.4 * t - 0.7 * k - i)
                x2 = lerp(x, x + 0.10 * pulse, whole)
            else:
                x2 = x
            aa = q * (1 - beam)
            if kind == 'primes':
                ax.add_patch(mp.Circle((x2, y), 0.36 * ease_out(q), facecolor=mix(BG, col, 0.28), edgecolor=col, lw=2, alpha=aa))
                ax.text(x2, y - 0.02, str(P[k]), color=WHITE, fontsize=17, ha='center', va='center', alpha=aa)
            elif kind == 'squares':
                th = 0.9 * math.sin(1.1 * t + 1.7 * k)
                ax.add_patch(mp.Rectangle((x2 - 0.34, y - 0.34), 0.68, 0.68, facecolor=mix(BG, col, 0.28), edgecolor=col, lw=2, alpha=aa))
                ax.plot([x2 - 0.22 * math.cos(th), x2 + 0.22 * math.cos(th)], [y - 0.22 * math.sin(th), y + 0.22 * math.sin(th)], color=WHITE,
                        lw=2.4, alpha=aa)
            else:
                u = np.linspace(0, 2 * math.pi * 1.6, 60)
                r = 0.05 + 0.30 * u / u[-1]
                ax.plot(x2 + r * np.cos(u + 1.6 * t + k), y + r * np.sin(u + 1.6 * t + k), color=col, lw=2.2, alpha=aa)
        if whole > 0:
            x = 14.45
            glow(ax, np.linspace(12.5, 13.85, 20), np.full(20, ry), col, 0.6 * whole * (1 - beam), lw=2, r=2)
            glowdot(ax, x, ry, col, whole * (1 - beam), ms=20 + 3 * math.sin(2 * t + i))
    if whole > 0 and beam < 1:
        txt(ax, 7.8, 0.72, 'one place at a time', whole * (1 - beam), size=24, color=GREY, ha='center')
        txt(ax, 14.45, 0.72, 'the whole', whole * (1 - beam), size=24, color=GREY, ha='center')
    # one row grows into a beam on a pivot: push one place and something else has to give
    if B.on(4):
        g = beam
        y0 = lerp(8.0 - 1.24 * 2, 4.9, ease(B.u(4) / 2.0))
        if g > 0:
            give = ease((t - B.s(4) - 7.6) / 3.0)                 # the others answer, and the beam comes level again
            th = 0.17 * (1 - give) * ease((t - B.s(4) - 5.8) / 1.2)
            cx, cy = 8.0, 4.7
            ax.add_patch(mp.Polygon([(cx - 0.6, cy - 1.15), (cx + 0.6, cy - 1.15), (cx, cy)], closed=True, color=GREY, alpha=g))
            L = 6.4
            glow(ax, [cx - L * math.cos(th), cx + L * math.cos(th)], [cy - L * math.sin(th), cy + L * math.sin(th)], WHITE, g, lw=4, r=2)
            for k in range(9):
                s = -5.6 + 1.4 * k
                x, y = cx + s * math.cos(th), cy + s * math.sin(th)
                if k == 2:
                    h = 1.5
                    ax.add_patch(mp.Rectangle((x - 0.36, y + 0.03), 0.72, h, color=GOLD, alpha=0.9 * g))
                ax.text(x, y - 0.45, str(P[k]) if k < 8 else '...', color=WHITE, fontsize=22, ha='center', va='top', alpha=g)
                if k != 2:
                    b = max(0.0, 0.10 + 0.16 * (k - 2) + 0.10 * math.sin(2.2 * t + 1.3 * k)) * give
                    ax.add_patch(mp.Rectangle((x - 0.36, y + 0.03), 0.72, b, fill=False, ec=BLUE, lw=2.4, ls=(0, (3, 3)), alpha=0.85 * g * give))
            txt(ax, 8.0, 7.6, 'what has to give?', g, size=34, color=YELLOW, ha='center')
