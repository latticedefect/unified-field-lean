"""The balance: why a number's sizes, measured one place at a time, always cancel. A fraction is a set of prime beads. Its ordinary
size is all the beads in one heap; its size at a prime is that prime's beads, read backwards, on that prime's own peg. So the two
arms of the seesaw carry the same beads, and it is level for a reason the viewer can see. Then the use: a whole number that is very
divisible has to be big, so one that is very divisible and small cannot exist.

Claims:
- log N is the sum over primes of v_p(N) log p: a number's ordinary size is its prime beads added up
  -> Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean: log_eq_sum_localDeg
- the size of x at p is p^(-v_p(x)): each factor p makes it p times smaller there -> classical (Mathlib padicNorm);
  OneSitePrice.lean: log_padic_int
- the product of all the sizes of a nonzero x is one -> Mathlib NumberTheory/NumberField/ProductFormula.lean: prod_abs_eq_one
- a nonzero whole number divisible by p^m_p at each p of a set has sum m_p log p <= log |N|: too divisible and too small is zero
  -> RH.StepanovM5.sum_mult_log_le_log_abs, Vendor/Whole/Dec12/OpenaiErh/OneSitePrice.lean: total_drop_le, levelZ_price
- the number-theory proofs ahead (ERH, abc, Beal, the rank, GRH) each close on a balance over all places
  -> dag/plans/2026-12-25_big_picture.md 3.3 (table of the balances, with their Lean names)
- the bead weights, the heights of the arms and the tilt are computed: a bead weighs log p, the tilt is the sum of what has landed;
  a balloon (a prime underneath) counts minus log p
- the red number is a schematic drawing: no particular proof's number; the dashed beads are the ones its other arm would need and has no room for
- the word at the end, 10010110, is a word of the extended Hamming code (every face of the cube even) -> checked in p2_code, which starts from it
Changed 27 December (script edit): room to breathe after beats 5, 6 and 8.
Changed from the last cut: the bars that happened to add to zero are replaced by the beads themselves, landing on both arms; the use
in a proof (a number too divisible and too small) is shown instead of asserted.
"""
from engine import cue as word_at
from kit import *

TITLE = 'Why the seesaw is always level'
BEATS = [
    "Most of the proofs ahead finish the same way: on a balance that has to come out level. So first, let's see why it always does.",
    "Take a fraction, and break it into primes. Each prime is a bead, and a bigger prime is a heavier bead. The ones underneath divide, so they're balloons. They lift.",
    ("Its ordinary size is all of those beads in one heap. Multiplying numbers just piles up their weights.", 0.4),
    "But there's another way to measure a number, one for each prime. The prime five sees only fives. And it reads them backwards: the more fives in a number, the smaller it counts.",
    "Backwards means they go on the other arm. So every prime gets its own peg, and takes its own beads.",
    ("Now look at the two sides. They're the same beads. One side is a heap, the other is sorted. That's the whole reason it's level.", 0.9),
    ("Change the number however you like, and the new bead lands on both sides at once. You can't touch one prime without something else giving.", 0.8),
    "Here's how a proof uses that. Suppose something impossible existed, and out of it you could build a whole number, not zero, that's divisible by far too much, and yet is small.",
    ("Small means there's no room for the beads it needs. One arm is loaded, the other can't answer, and the beam can't level. So there was no such number, and the impossible thing never existed.", 0.8),
    "All the craft is in building that number. It starts with a code.",
]

BEAM_Y, HALF, POST, SLAB = 1.85, 4.6, 0.80, 0.52
LX, RX = 8 - HALF, 8 + HALF
PEGS = {2: -2.32, 3: -1.20, 5: 0.0, 7: 1.24, 11: 2.44}
RAD = lambda p: 0.38 * math.sqrt(math.log(p))
TILT = 0.075


def cue(B, i, frag):
    """The moment the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def resp(x):
    """How much of a weight's pull the beam shows x seconds after it lands: a damped swing that settles at 1."""
    return 0.0 if x <= 0 else 1 - math.exp(-3.4 * x) * (math.cos(6.5 * x) + 0.52 * math.sin(6.5 * x))


class Bead:
    """One copy of a prime: sign +1 (a bead) or -1 (a balloon), on side 'L' (its peg) or 'R' (the heap)."""

    def __init__(self, p, sign, side, slot, src, t0, land, off=None, red=False):
        self.p, self.sign, self.side, self.slot, self.src, self.t0, self.land, self.off, self.red = p, sign, side, slot, src, t0, land, off, red


def zoom(ax):
    """How much closer the camera is than the full frame: lettering grows with it."""
    lo, hi = ax.get_ylim()
    return 9 / (hi - lo)


def ball(ax, x, y, r, col, a, label=None, z=5, fs=None):
    if a <= 0:
        return
    ax.add_patch(mp.Circle((x, y), r * 1.35, color=col, alpha=0.10 * a, lw=0, zorder=z))
    for k in range(12):
        f = k / 11
        ax.add_patch(mp.Circle((x - 0.24 * r * f, y + 0.26 * r * f), r * (1 - 0.72 * f), color=mix(mix(col, BG, 0.30), mix(col, WHITE, 0.45), f),
                               alpha=a if k == 0 else a * 0.30, lw=0, zorder=z + 0.01 * k))
    if label:
        ax.text(x, y - 0.01, label, fontsize=(fs or 22 + 14 * (r - 0.29)) * zoom(ax), color=BG, ha='center', va='center', alpha=a, zorder=z + 0.1,
                fontweight='bold')


def balloon(ax, x, y, r, a, label, tie=None, z=5, col=BLUE, sway=0.0):
    if a <= 0:
        return
    if tie is not None:
        u = np.linspace(0, 1, 24)
        ax.plot(x + (tie[0] - x) * u + 0.07 * np.sin(2 * math.pi * u + sway), y - r * 1.15 + (tie[1] - y + r * 1.15) * u, color=GREY, lw=1.4,
                alpha=0.8 * a, zorder=z - 0.1)
    ax.add_patch(mp.Polygon([(x - 0.09, y - r * 1.28), (x + 0.09, y - r * 1.28), (x, y - r * 1.02)], color=mix(col, BG, 0.2), alpha=a, zorder=z, lw=0))
    for k in range(12):
        f = k / 11
        ax.add_patch(mp.Ellipse((x - 0.25 * r * f, y + 0.30 * r * f), 2 * r * (1 - 0.74 * f), 2.24 * r * (1 - 0.74 * f),
                                color=mix(mix(col, BG, 0.25), mix(col, WHITE, 0.5), f), alpha=a if k == 0 else a * 0.30, lw=0, zorder=z + 0.01 * k))
    ax.text(x, y - 0.01, label, fontsize=(22 + 14 * (r - 0.29)) * zoom(ax), color=BG, ha='center', va='center', alpha=a, zorder=z + 0.1, fontweight='bold')


def arms(theta):
    """Tray centres (x, y) at the two ends of the beam."""
    c, s = math.cos(theta), math.sin(theta)
    return (8 - HALF * c, BEAM_Y + HALF * s + POST), (8 + HALF * c, BEAM_Y - HALF * s + POST)


def draw_beam(ax, theta, a, shown_pegs, red=0.0, captions=1.0, trays=1.0, lit=(0.0, 0.0, 0.0)):
    (xl, yl), (xr, yr) = arms(theta)
    col = mix(WHITE, RED, red)
    if lit[1] > 0.02:
        glow(ax, [xl, xr], [yl - POST, yr - POST], YELLOW, lit[1] * a, lw=6, zorder=2.8)
    ax.add_patch(mp.Polygon([(7.55, BEAM_Y - 0.85), (8.45, BEAM_Y - 0.85), (8, BEAM_Y)], closed=True, color=GREY, alpha=a, lw=0, zorder=2))
    ax.plot([xl, xr], [yl - POST, yr - POST], color=col, lw=4.5, alpha=a, solid_capstyle='round', zorder=3)
    ax.plot([8], [BEAM_Y], 'o', ms=8, color=col, alpha=a, zorder=3.1)
    for x, y, w, li in ((xl, yl, 5.75, lit[0]), (xr, yr, 4.4, lit[2])):
        if trays <= 0:
            break
        ax.plot([x, x], [y - POST, y - SLAB], color=col, lw=4, alpha=a * trays, zorder=2.9)
        ax.add_patch(mp.FancyBboxPatch((x - w / 2 + 0.1, y - SLAB + 0.1), w - 0.2, SLAB - 0.2, boxstyle='round,pad=0.1,rounding_size=0.12', fc='#1a2030',
                                       ec=mix(col, YELLOW, li), lw=2.4 + 2.6 * li, alpha=a * trays, zorder=3.2))
    for p, f in shown_pegs.items():
        if f > 0:
            ax.plot([xl + PEGS[p]] * 2, [yl, yl + 2.5 * f], color=GREY, lw=2.4, alpha=0.55 * a * min(1, f * 2), zorder=3, solid_capstyle='round')
            txt(ax, xl + PEGS[p], yl - SLAB / 2 - 0.02, str(p), a * f, size=22, color=WHITE, ha='center', slide=0, zorder=3.4)
    if captions > 0:
        txt(ax, xl - 2.85, yl - SLAB - 0.32, 'size at each prime', captions * a * max([0] + list(shown_pegs.values())), size=22, color=GREY, slide=0)
        txt(ax, xr, yr - SLAB / 2 - 0.02, 'ordinary size', captions * a, size=22, color=WHITE, ha='center', slide=0, zorder=3.4)


# where each prime of 12/35 sits in the broken-up fraction at the top, and its place in the heap
TOP = {(2, 0): (7.15, 7.35), (2, 1): (7.85, 7.35), (3, 0): (8.65, 7.35), (5, 0): (7.45, 5.95), (7, 0): (8.55, 5.95), (11, 0): (10.0, 7.35), (5, 1): (11.5, 7.35)}
HEAP = {(2, 0): (-1.55, RAD(2)), (2, 1): (-0.98, RAD(2)), (3, 0): (-1.27, 0.94), (5, 0): (0.42, 2.45), (7, 0): (1.55, 2.75), (11, 0): (-0.12, RAD(11)), (5, 1): (0.75, RAD(5))}
BEADS = [(2, 0, 1), (2, 1, 1), (3, 0, 1), (5, 0, -1), (7, 0, -1)]


def t_five(B):
    """When the second new bead, a five, leaves the top."""
    return cue(B, 6, "You can't") + 0.55


def schedule(B):
    """Every bead copy with its flight times, and every pull on the beam (time, signed weight; positive is the right arm down)."""
    beads, pulls = [], []
    for k, (p, n, sg) in enumerate(BEADS):
        t0 = cue(B, 2, 'all of those') - 0.2 + 0.62 * k
        beads.append(Bead(p, sg, 'R', n, TOP[p, n], t0, t0 + 0.9, HEAP[p, n]))
        pulls.append((t0 + 0.9, sg * math.log(p)))
        t0 = cue(B, 4, 'So every prime') + 0.35 + 0.55 * k
        beads.append(Bead(p, sg, 'L', n, TOP[p, n], t0, t0 + 0.9, None))
        pulls.append((t0 + 0.9, -sg * math.log(p)))
    for p, n, t0 in ((11, 0, cue(B, 6, 'the new bead') - 0.15), (5, 1, t_five(B))):
        for side in 'RL':
            beads.append(Bead(p, 1, side, n, TOP[p, n], t0, t0 + 1.1, HEAP[p, n] if side == 'R' else None))
            pulls.append((t0 + 1.1, (1 if side == 'R' else -1) * math.log(p)))
    return beads, pulls


# the impossible number: far too many beads on the pegs, and room for three small ones on the other arm
RED_L = [(2, k) for k in range(4)] + [(3, k) for k in range(3)] + [(5, 0), (5, 1), (7, 0), (7, 1), (11, 0)]
RED_R = [(2, -1.25), (2, -0.6), (3, 0.12)]


def red_times(B):
    s = cue(B, 7, "that's divisible") - 0.1
    z = cue(B, 7, 'and yet') + 0.1
    return [(p, k, s + 0.17 * i) for i, (p, k) in enumerate(RED_L)], [(p, dx, z + 0.25 * i) for i, (p, dx) in enumerate(RED_R)]


def fly(src, dst, u, lift):
    e = ease(u)
    return src[0] + (dst[0] - src[0]) * e, src[1] + (dst[1] - src[1]) * e + lift * math.sin(math.pi * e)


def draw(fig, t, B):
    t_lvl, t_up, t_brk = cue(B, 0, 'come out level'), cue(B, 0, 'So first') - 0.1, cue(B, 1, 'break it') - 0.1
    cx, cy, h = keyed(t, [(B.s(0) + 1.0, (8, 1.706, 6.47)), (t_lvl, (8, 3.6, 8.6)), (t_up, (8, 3.7, 8.6)), (B.s(1) + 0.5, (8, 6.15, 5.2)), (B.e(1) - 0.7, (8, 6.15, 5.2)),
                              (B.s(2) + 0.8, (8, 4.5, 9)), (B.s(9) - 0.2, (8, 4.5, 9)), (B.e(9), (8, 4.7, 6.6))])
    ax = cam(fig, cx, cy, h)
    heading(cam(fig, zorder=2), 'The balance', at(t, 0.5, 0.8) * (1 - at(t, t_up, 0.6)))
    beads, pulls = schedule(B)
    t_clear = B.s(7) + 1.3                                   # the first number leaves
    t_gone = cue(B, 8, 'no such number') + 0.1               # the impossible number is gone
    s = sum(w * resp(t - tl) for tl, w in pulls) if t < t_clear else 0.0
    redL, redR = red_times(B)
    if t >= t_clear:
        s = -sum(math.log(p) * resp(t - tl - 0.5) for p, k, tl in redL) + sum(math.log(p) * resp(t - tl - 0.5) for p, dx, tl in redR)
        s *= 1 - resp(t - t_gone)
    # an empty beam rocks and comes to rest as the voice says level
    rock = 0.17 * (1 - ease(t / (t_lvl + 0.4))) * math.cos(1.9 * t) if t < B.e(0) else 0.0
    theta = 0.235 * math.tanh(TILT / 0.235 * s) + rock
    red = 0.0
    if t > B.s(8):
        red = at(t, cue(B, 8, 'One arm is'), 1.6) * (1 - ease((t - t_gone) / 0.8))
    dim_beam = 1 - 0.75 * (B.q(3, 0, 0.8) - B.q(4, -0.5, 0.8)) if t < B.s(5) else 1.0
    a_beam = at(t, 0.1, 0.5) * dim_beam
    t_peg = cue(B, 4, 'So every prime') - 0.35
    pegs = {p: at(t, t_peg + 0.12 * i, 0.5) for i, p in enumerate((2, 3, 5, 7))}
    pegs[11] = at(t, cue(B, 6, 'the new bead') - 0.5, 0.6)
    pegs = {p: f * (1 - B.q(9, 0, 0.8)) for p, f in pegs.items()}
    bump = lambda f, d=1.5: math.sin(math.pi * min(1, max(0, (t - cue(B, 5, f) + 0.15) / d))) if B.on(5) and not B.on(6) else 0.0
    draw_beam(ax, theta, a_beam, pegs, red, captions=B.q(2, 0, 0.8) * (1 - B.q(9, 0, 0.8)), trays=at(t, B.s(0) + 1.2, 1.2),
              lit=(bump('the other is sorted'), max(bump("That's the whole", 2.6), math.sin(math.pi * min(1, max(0, (t - t_gone - 1.3) / 2.2)))), bump('One side is a heap')))
    (xl, yl), (xr, yr) = arms(theta)

    # the fraction, whole and then broken into beads
    a_top = at(t, B.s(1) - 0.5, 0.6) * (1 - B.q(7, 0.1, 1.2))
    if a_top > 0:
        br = at(t, t_brk, 1.0)
        t_bead, t_heavy, t_und, t_bal = cue(B, 1, 'is a bead'), cue(B, 1, 'a bigger prime') - 0.1, cue(B, 1, 'The ones underneath') - 0.1, cue(B, 1, "they're balloons") - 0.15
        if br < 1:
            for sy, lab, y0 in ((1, '12', 7.35), (-1, '35', 5.95)):
                txt(ax, 8, y0, lab, a_top * (1 - br), size=46 * zoom(ax), ha='center')
        wbar = lerp(0.75, 1.75, br)
        ax.plot([8 - wbar, 8 + wbar + 2.6 * B.q(6, 0.0, 0.8)], [6.65, 6.65], color=WHITE, lw=2.6, alpha=a_top, solid_capstyle='round')
        order = [(2, 0), (2, 1), (3, 0), (5, 0), (7, 0)]
        for i, (p, n) in enumerate(order):
            x, y = TOP[p, n]
            f = at(t, t_brk + 0.10 * i, 0.8)
            x, y = lerp(8, x, f), y
            if i:                                                # the bigger the prime, the heavier it lands
                y -= 0.5 * (RAD(p) / RAD(7)) ** 2 * math.sin(math.pi * min(1, max(0, (t - t_heavy - 0.34 * (i - 1)) / 0.55)))
            focus = at(t, cue(B, 3, 'The prime five') - 0.1, 0.5) * (1 - B.q(4, -0.3, 0.6)) if t < B.s(5) else 0.0
            al = a_top * f * (1 - 0.85 * focus * (p != 5))
            if p == 5 and n == 0:
                al *= 1 - at(t, t_five(B) + 1.1, 0.5)
            if p in (5, 7):
                bob = 0.05 * math.sin(1.7 * t + p) + 0.10 * at(t, cue(B, 1, 'They lift') - 0.1, 0.6) * (1 - at(t, B.s(2), 0.7))
                y -= 0.10 * math.sin(math.pi * min(1, max(0, (t - t_und) / 0.6)))
                fl = at(t, t_bal, 0.8)                       # they become balloons as the voice says so
                if fl < 0.5:
                    ball(ax, x, y, RAD(p), mix(GREY, BLUE, 2 * fl), al, str(p))
                else:
                    balloon(ax, x, y + bob, RAD(p), al, str(p), tie=(x, y - 1.05), sway=1.3 * t)
            else:
                ball(ax, x, y, RAD(p), mix(GREY, GOLD, at(t, t_bead, 0.8)), al, str(p))
        for (p, n), t0 in (((11, 0), cue(B, 6, 'Change the') + 0.1), ((5, 1), t_five(B) - 0.6)):
            f = at(t, t0, 0.6) if B.on(6) else 0.0
            if f > 0:
                x, y = TOP[p, n]
                gone = at(t, t_five(B) + 1.1, 0.5) if (p, n) == (5, 1) else 0
                ball(ax, x, y, RAD(p) * f, GOLD, a_top * f * (1 - gone), str(p))
                txt(ax, x - RAD(p) - 0.27, y, '×', a_top * f * (1 - gone), size=24, color=GREY, ha='center')

    # the copies in flight and at rest
    fade = 1 - B.q(7, 0.1, 1.2)
    if fade > 0 and t < t_clear:
        cancel = at(t, t_five(B) + 1.1, 0.5) if t > B.s(6) else 0.0
        t_same = cue(B, 5, 'the same beads') - 0.1
        quiet = 1 - 0.75 * (B.q(3, 0, 0.8) - B.q(4, -0.5, 0.8)) if t < B.s(5) else 1.0
        for b in beads:
            if t < b.t0:
                continue
            r = RAD(b.p)
            if b.side == 'R':
                dst = (xr + b.off[0], yr + b.off[1] + 0.03)
                tie = (xr + 0.95, yr)
            else:
                y = yl + 0.03 + (r + 2 * r * b.slot if b.sign > 0 else 2.55 + 0.35 * (b.p == 7))
                if (b.p, b.slot) == (5, 1):
                    y = yl + 0.03 + r
                dst = (xl + PEGS[b.p], y)
                tie = (xl + PEGS[b.p], yl)
            u = min(1.0, (t - b.t0) / (b.land - b.t0))
            x, y = fly(b.src, dst, u, 0.5)
            a = fade * quiet
            if b.p == 5:                                     # the new five meets the old balloon and both go
                a *= 1 - cancel
            pulse = 0.0
            if B.on(5) and not B.on(6):
                k = [(2, 0), (2, 1), (3, 0), (5, 0), (7, 0)].index((b.p, b.slot)) if b.p < 11 and (b.p, b.slot) != (5, 1) else 9
                pulse = math.exp(-((t - t_same - 0.2 - 0.48 * k) / 0.32) ** 2) + 0.8 * bump('One side is a heap') * (b.side == 'R') + 0.8 * bump('the other is sorted') * (b.side == 'L')
            col = GOLD if b.sign > 0 else BLUE
            if pulse > 0.02:
                ax.add_patch(mp.Circle((x, y), r * 1.75, color=YELLOW, alpha=0.38 * pulse, lw=0, zorder=4))
            if b.sign > 0:
                ball(ax, x, y, r, col, a, str(b.p))
            else:
                balloon(ax, x, y + 0.04 * math.sin(1.7 * t + b.p), r, a, str(b.p), tie=tie if u >= 1 else (x, y - 1.0), sway=1.3 * t + b.p)
        # twins: an arc from each bead in the heap to its copy on the pegs
        if B.on(5) and not B.on(6):
            for k, (p, n, sg) in enumerate(BEADS):
                q = math.exp(-((t - t_same - 0.2 - 0.48 * k) / 0.42) ** 2)
                if q > 0.02:
                    r = RAD(p)
                    x0, y0 = xl + PEGS[p], yl + (r + 2 * r * n if sg > 0 else 2.55 + 0.35 * (p == 7))
                    x1, y1 = xr + HEAP[p, n][0], yr + HEAP[p, n][1]
                    uu = np.linspace(0, 1, 60)
                    glow(ax, x0 + (x1 - x0) * uu, y0 + (y1 - y0) * uu + 1.1 * np.sin(math.pi * uu), YELLOW, 0.8 * q, lw=2.0, zorder=3.6)
        if cancel > 0 and cancel < 1:
            for x, y in ((xl + PEGS[5], yl + 1.6), (xr + 0.6, yr + 1.6)):
                ax.add_patch(mp.Circle((x, y), 0.3 + 1.0 * cancel, fill=False, ec=WHITE, lw=2, alpha=0.7 * (1 - cancel)))

    # how the prime five measures: 1, 5, 25, 125 with area |n|_5
    t_more = cue(B, 3, 'And it reads') + 0.2
    a3 = at(t, t_more, 0.5) * (1 - B.q(4, -0.4, 0.4)) if t < B.s(5) else 0.0
    if a3 > 0:
        y0 = 4.05
        txt(ax, 2.0, y0, 'seen from five', a3, size=24, color=GOLD, ha='center')
        for k in range(4):
            f = ease((t - t_more - 0.3 - 0.85 * k) / 0.6)
            if f <= 0:
                continue
            x = 4.35 + 1.75 * k
            size = 5.0 ** (-k)
            r = 0.72 * math.sqrt(size)
            ball(ax, x, y0, r * (1 + 0.6 * (1 - f)), BLUE, a3 * f)
            txt(ax, x, y0 - 1.0, str(5 ** k), a3 * f, size=24, ha='center')
            if k:
                arrow(ax, x - 0.98 + 0.18 * (k == 1), y0, x - 0.42, y0, a=0.7 * a3 * f, color=GREY, lw=1.6, head=12)

    # the impossible number
    if t > B.s(7) - 0.2:
        a7 = at(t, cue(B, 7, 'Suppose') - 0.2, 0.8) * (1 - ease((t - t_gone) / 0.8))
        shake = 0.05 * at(t, cue(B, 8, 'the beam') - 0.1, 0.8) * math.sin(40 * t)
        if a7 > 0:
            blow = 1 + 0.5 * ease((t - t_gone) / 0.8)
            for k in range(3):
                th = np.linspace(0, 2 * math.pi, 160)
                rr = (0.86 + 0.06 * np.sin(5 * th + 2.1 * t + k) + 0.05 * np.sin(3 * th - 1.3 * t + 2 * k)) * blow
                ax.plot(8 + shake + rr * np.cos(th), 6.75 + rr * np.sin(th), color=RED, lw=2.2, alpha=0.55 * a7)
            txt(ax, 8 + shake, 6.75, '?', a7, size=44, color=RED, ha='center', slide=0)
            txt(ax, 8, 8.12, 'a whole number, not zero', a7 * at(t, cue(B, 7, 'a whole number') - 0.1, 0.5), size=24, color=RED, ha='center')
            txt(ax, 15.4, 0.95, 'schematic', a7, size=20, color=GREY, ha='right', slide=0)
        live = 1 - ease((t - t_gone) / 0.6)
        for p, k, tl in redL:
            u = (t - tl) / 0.55
            if u > 0 and live > 0:
                r = RAD(p) * 0.92
                x, y = fly((8, 6.75), (xl + PEGS[p], yl + 0.03 + r + 2 * r * k), min(1, u), 0.3)
                ball(ax, x, y, r, mix(GOLD, RED, 0.45), live * min(1, u * 3), str(p))
        for p, dx, tl in redR:
            u = (t - tl) / 0.55
            if u > 0 and live > 0:
                r = RAD(p) * 0.92
                x, y = fly((8, 6.75), (xr + dx, yr + 0.03 + r), min(1, u), 0.3)
                ball(ax, x, y, r, mix(GOLD, RED, 0.45), live * min(1, u * 3), str(p))
        lid = at(t, cue(B, 7, 'and yet') - 0.2, 0.6) * live
        if lid > 0:                                          # small: a low ceiling over the heap
            yc = yr + 0.95
            ax.plot([xr - 1.95, xr - 1.95, xr + 1.95, xr + 1.95], [yr + 0.06, yc, yc, yr + 0.06], color=TEAL, lw=3, alpha=lid, solid_joinstyle='round')
            txt(ax, xr + 1.12, yr + 0.5, 'small', lid, size=24, color=TEAL, ha='center', slide=0)
        # the beads that would be needed there, with nowhere to go
        t_need = cue(B, 8, 'no room') - 0.2
        need = at(t, t_need, 0.8) * live
        if need > 0:
            rng = np.random.default_rng(4)
            for i, (p, k) in enumerate(RED_L[2:4] + RED_L[5:]):
                r = RAD(p) * 0.92
                x = xr - 1.7 + 1.12 * (i % 4 + (i == 8)) + 0.1 * rng.uniform(-1, 1)
                w = (t - t_need - 0.5 - 0.13 * (i % 4)) / 1.15       # they drop, hit the lid and are thrown back, again and again
                y = yr + 0.95 + r + 0.95 * (i // 4) + 0.95 * (abs(math.cos(math.pi * w)) if w > 0 else 1.0) + 0.1 * rng.uniform(-1, 1)
                ax.add_patch(mp.Circle((x, y), r, fill=False, ec=RED, lw=1.8, ls=(0, (4, 3)), alpha=0.85 * need, zorder=5))
                ax.text(x, y, str(p), color=RED, fontsize=22, ha='center', va='center', alpha=0.85 * need, zorder=5)

    # hand over: a word of a code settles on the level beam
    if B.on(9):
        word = (1, 0, 0, 1, 0, 1, 1, 0)                          # it passes the test of the next section: every face of the cube even
        t9 = cue(B, 9, 'It starts') - 0.35
        for k, w in enumerate(word):
            f = at(t, t9 + 0.08 * k, 0.6)
            if f > 0:
                x, y = 8 + 1.05 * (k - 3.5), 5.0 + 1.0 * (1 - f)
                ax.add_patch(mp.FancyBboxPatch((x - 0.4, y - 0.4), 0.8, 0.8, boxstyle='round,pad=0,rounding_size=0.12', fc=GOLD if w else '#1b2030',
                                               ec=GOLD if w else GREY, lw=1.6, alpha=f))
                ax.text(x, y, str(w), color=BG if w else GREY, fontsize=26 * zoom(ax), ha='center', va='center', alpha=f, fontweight='bold')
