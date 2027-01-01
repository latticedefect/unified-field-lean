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
- six answers in under eight weeks (28 October to 19 December 2026); five of them written out as proofs that a computer checked -> CLAUDE.md, and the dates and sources
  in p1_burst; the sixth, the fluid, rests on a certificate that is public since 31 December 2026 and still being checked by a second program; OpenAI has a second proof, 28 December 2026 -> p1_fluids
Changed from the last cut: the ring of six icons with threads and a question mark asserted a link and showed nothing; now the six moving
pictures themselves come back, and the shared shape is drawn out of them.
Changed 27 December (script edit): six are counted, so six are named.
Refined 26 December: timed on the words; six places to a row, large enough to read on a phone; the row being spoken of is the one that is lit;
starts on the six frames the section before ends on.
"""
from kit import *
from engine import cue as word_at
import clips

TITLE = 'The question'
BEATS = [
    ("So here they are: the primes, sums, sums of powers, points on curves, the strong force, and water.", 0.6),
    ("Six questions from corners of mathematics that hardly ever speak to each other, and six answers within a few weeks: five checked by machine, one "
     "still missing a file. Is that a coincidence?", 0.4),
    ("Look at how each one is asked. The primes come in one at a time. A sum of powers is taken apart prime by prime. A curve's points are "
     "counted at each prime in turn. The force is built up from one little square at a time, and a flow is followed parcel by parcel.", 0.5),
    ("What we want to know is always about the whole thing. What we can measure is always one place at a time.", 0.8),
    ("So the real question is what the places owe each other. If something changes at one of them, what has to give at the others?", 0.7),
    "That turns out to be what the proofs are about. Let's open them.",
]
# section, beat, from second, to second, frames; the row of places it becomes; colour
CLIPS = [(('p1_riemann', 4, 1.0, 6.0, 40), 'primes', BLUE), (('p1_abc', 2, 4.0, 9.0, 40), 'primes', TEAL),
         (('p1_abc', 4, 3.0, 5.6, 24), 'primes', GOLD), (('p1_bsd', 2, 1.0, 6.0, 40), 'primes', GREEN),
         (('p1_yangmills', 2, 1.0, 6.0, 40), 'squares', PURPLE), (('p1_fluids', 7, 9.0, 16.0, 40), 'parcels', RED)]
P = [2, 3, 5, 7, 11, 13]
NAMES = ['the primes', 'sums,', 'sums of', 'points on', 'the strong', 'and water']                  # beat 0: the words that call each picture up
ROWS = ['The primes', 'A sum of', 'taken apart', "A curve's", 'The force', 'and a flow']                # beat 2: the words that open each row


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def prepare(work):
    clips.ensure(work, [c for c, _, _ in CLIPS])


def place(ax, kind, col, k, x, y, r, a, t):
    """One place of a row: a prime, a little square with its twist, a parcel of fluid."""
    if a <= 0:
        return
    if kind == 'primes':
        ax.add_patch(mp.Circle((x, y), r, facecolor=mix(BG, col, 0.30), edgecolor=col, lw=2.4, alpha=a))
        ax.text(x, y - 0.02, str(P[k]), color=WHITE, fontsize=25, ha='center', va='center', alpha=a)
    elif kind == 'squares':
        th = 0.9 * math.sin(1.4 * t + 1.7 * k)
        ax.add_patch(mp.Rectangle((x - r, y - r), 2 * r, 2 * r, facecolor=mix(BG, col, 0.30), edgecolor=col, lw=2.4, alpha=a))
        arrow(ax, x - 0.65 * r * math.cos(th), y - 0.65 * r * math.sin(th), x + 0.75 * r * math.cos(th), y + 0.75 * r * math.sin(th), a, WHITE, lw=2.6, head=15)
    else:
        u = np.linspace(0, 2 * math.pi * 1.6, 60)
        q = 0.05 + (r - 0.05) * u / u[-1]
        ax.plot(x + q * np.cos(u + 1.9 * t + k), y + q * np.sin(u + 1.9 * t + k), color=col, lw=2.8, alpha=a)


def draw(fig, t, B):
    ax = cam(fig)
    sh = at(t, B.s(2) - 0.2, 1.5)                                # the pictures move to the left and shrink
    whole, local = at(t, cue(B, 3, 'the whole') - 0.2, 0.9), at(t, cue(B, 3, 'one place') - 0.2, 0.7)
    owe, change, give_ = cue(B, 4, 'owe each') - 0.3, cue(B, 4, 'changes at') - 0.2, cue(B, 4, 'what has') - 0.1
    beam = at(t, cue(B, 4, 'If something') - 0.5, 1.2)
    five, check, chance = cue(B, 1, 'five checked') - 0.1, cue(B, 1, 'still missing') - 0.2, cue(B, 1, 'a coincidence') - 0.3
    lone = at(t, check, 0.5) * (1 - at(t, chance - 0.4, 0.5))
    starts = [cue(B, 2, f) - 0.1 for f in ROWS]
    for i, (spec, kind, col) in enumerate(CLIPS):
        gx, gy, ry = 2.95 + 5.05 * (i % 3), 6.35 - 3.35 * (i // 3), 7.95 - 1.27 * i
        cx, cy, w = lerp(gx, 1.75, sh), lerp(gy, ry, sh), lerp(4.85, 1.95, sh)
        gone = 1 - beam
        called = at(t, cue(B, 0, NAMES[i]) - 0.15, 0.5)
        flash = math.exp(-((t - cue(B, 0, NAMES[i]) - 0.25) / 0.35) ** 2)
        both = math.exp(-((t - chance - 0.35 - 0.12 * i) / 0.3) ** 2)          # is that a coincidence?
        dim = 1 - 0.65 * lone * (i != 5)
        clips.tile(ax, clips.clip(*spec), t + 1.3 * i, cx, cy, w, (called if i < 5 else 0.45 + 0.55 * called) * gone * dim)
        h = w * 9 / 16
        ax.add_patch(mp.FancyBboxPatch((cx - w / 2, cy - h / 2), w, h, boxstyle='round,pad=0,rounding_size=0.12', fill=False,
                                       ec=mix(mix(BG, col, 0.75), WHITE, 0.6 * max(flash, both)), lw=2 + 5 * max(flash, both, 0.6 * lone * (i == 5)), alpha=gone * dim, zorder=2.1))
        tick = at(t, five + 0.14 * i, 0.4) * gone * (1 - ease(2 * sh)) if i < 5 else 0.0
        if tick > 0:                                             # checked by machine
            px, py = cx + 0.5 * w - 0.48, cy - 0.5 * h + 0.42
            ax.add_patch(mp.Circle((px, py), 0.33, fc=BG, ec=GREEN, lw=2.5, alpha=0.9 * tick * dim, zorder=4))
            ax.plot(*partial([px - 0.15, px - 0.04, px + 0.17], [py - 0.01, py - 0.13, py + 0.14], tick), color=GREEN, lw=4.5, alpha=tick * dim, zorder=4.1,
                    solid_capstyle='round', solid_joinstyle='round')
        if i == 5:
            c = gone * (1 - ease(2 * sh))
            txt(ax, cx, cy - 0.375 * h, 'claimed', c, size=26, color=RED, ha='center', slide=0, zorder=4,
                bbox=dict(boxstyle='round,pad=0.2', fc=BG, ec='none', alpha=0.85 * c))
        if not B.on(2):
            continue
        after = at(t, starts[i + 1], 0.5) if i < 5 else 0.0                  # the row being spoken of is the bright one
        lit = 1 - 0.55 * max(after, 0.0) * (1 - at(t, B.s(3) - 0.3))
        for k in range(6):                                       # its places, one at a time
            q = at(t, starts[i] + 0.20 * k, 0.4)
            wave_ = 0.5 + 0.5 * math.sin(4.0 * t - 1.0 * k - 0.6 * i)
            place(ax, kind, col, k, 4.0 + 1.5 * k, ry, 0.46 * ease_out(q) * (1 + 0.10 * local * wave_), q * gone * lit, t)
            z = (t - owe - 0.10 * k - 0.05 * i) / 0.9                       # what the places owe each other
            if k < 5 and z > 0 and gone > 0:
                ax.add_patch(mp.FancyArrowPatch((4.0 + 1.5 * k, ry + 0.44), (5.5 + 1.5 * k, ry + 0.44), arrowstyle='<|-|>', mutation_scale=13, lw=2.2, color=YELLOW,
                                                alpha=ease(2 * z) * gone * 0.9, connectionstyle='arc3,rad=-0.45', shrinkA=3, shrinkB=3, zorder=4))
        if whole > 0:
            glow(ax, *partial([12.1, 13.75], [ry, ry], whole), col, 0.6 * whole * gone, lw=2.4, r=2)
            glowdot(ax, 14.45, ry, col, at(t, cue(B, 3, 'the whole') + 0.3, 0.6) * gone, ms=22 + 5 * math.sin(2.6 * t + i))
    txt(ax, 14.45, 0.72, 'the whole', whole * gone, size=28, color=WHITE, ha='center')
    txt(ax, 7.75, 0.72, 'one place at a time', local * gone, size=28, color=WHITE, ha='center')
    # one row becomes a beam on a pivot: change one place, and something else has to give
    if beam > 0:
        g = beam
        answer = at(t, give_ + 0.6, 2.6)                          # the others answer, and the beam comes level again
        th = 0.17 * (1 - answer) * at(t, change + 0.35, 0.9)
        cx, cy = 8.0, 4.4
        ax.add_patch(mp.Polygon([(cx - 0.6, cy - 1.15), (cx + 0.6, cy - 1.15), (cx, cy)], closed=True, color=GREY, alpha=g))
        L = 6.5
        glow(ax, [cx - L * math.cos(th), cx + L * math.cos(th)], [cy - L * math.sin(th), cy + L * math.sin(th)], WHITE, g, lw=5, r=2)
        for k in range(8):
            s = -5.6 + 1.6 * k
            x, y = cx + s * math.cos(th), cy + s * math.sin(th)
            ax.text(x, y - 0.5, str(P[k]) if k < 6 else ('17', '...')[k - 6], color=GOLD if k == 2 else WHITE, fontsize=28, ha='center', va='top', alpha=g)
            if k == 2:
                q = at(t, change, 0.6)
                ax.add_patch(mp.Rectangle((x - 0.42, y + 0.04 + 1.6 * (1 - q)), 0.84, 1.7, color=GOLD, alpha=0.9 * g * q))
            else:
                b = max(0.0, 0.10 + 0.20 * (k - 2) + 0.12 * math.sin(2.6 * t + 1.3 * k)) * answer
                ax.add_patch(mp.Rectangle((x - 0.42, y + 0.04), 0.84, b, fill=False, ec=BLUE, lw=3, ls=(0, (3, 2)), alpha=0.9 * g * answer))
        txt(ax, 8.0, 7.5, 'what has to give?', g * at(t, give_), size=40, color=YELLOW, ha='center')
