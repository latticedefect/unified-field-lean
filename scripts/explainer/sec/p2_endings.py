"""How the proofs end: the real pictures of the sections before come back, and their last steps are laid side by side.

The viewer comes away with three groups. Four endings that the project has written as one and the same move: a lattice changed at finitely many
primes, weighed at every place, the changes adding up to nothing. Two that end on a balance of the same kind but have not been written that way.
And two, the force and the fluid, that end on a threshold instead: something must never cross, or finally does. Then the move itself is isolated:
one lattice, one prime, a drop and a rise that cancel; that is the object Part III opens with.

Claims:
- OpenAI's proofs for zeros (the extended Riemann hypothesis), abc, Beal and the rank: their closing step written in the project as the degree
  balance of a lattice modification -> dag/plans/2026-12-25_big_picture.md §3.3 table: `total_drop_le`, `levelZ_manySite` (Vendor/Whole/Dec12/OpenaiErh),
  `frey_szpiro_legs` (Vendor/Whole/Dec14/AbsoluteShtuka), `flagMod_degChange`, `sum_delta_rat` (Vendor/Whole/Dec24/SpectralShtuka),
  `quotMod_degChange_eq_sum` (Vendor/Whole/Dec20/BsdRank). For the zeros it is written at integers, at one site and at many; not in general.
- Alpöge's proof and the proof of GRH for Dirichlet's functions close on a product-formula inequality; not written as the step in the project ->
  big picture §3.3, "The two left are Alpöge's and grh-compact's. No single theorem has the six as instances."
- the change of size at a prime is the power of the prime in the index, times its logarithm; the total is zero when balanced ->
  Vendor/Whole/Dec14/AbsoluteShtuka: `degChange_eq_sum`, `AbsShtuka.balanced_legs`
- the gap and the count of stretched lines are controlled by one lemma about crossing a threshold -> Vendor/Whole/Dec25/IndexFlow/Crossing.lean
  not_hasNeg_of_crossing, gap_of_stretch_bound; Vendor/Whole/Dec25/VortexJoins/VortexStretch.lean:169 not_above_of_stretch
- the Navier–Stokes blowup -> claimed, unreviewed
- the bars on each beam are a drawing of the balance, not measured values; the square lattice and its turn at five are computed -> schematic drawing;
  `Dec14/GaussianShtuka`
Changed from the last cut: six cards with little seesaws are replaced by the sections' own moving pictures, and the count is right: four written as
one move, two not yet, two that end on a threshold.
"""
from kit import *
import clips

TITLE = 'How the proofs end'
BEATS = [
    ("Now put the endings side by side.", 1.0),
    ("Zeros, sums, powers, ranks: four proofs, and each of them stops at the same place. Something has been changed at a few primes. The change is "
     "weighed at every prime, and at infinity. And the primes can never win more than infinity pays.", 0.8),
    ("The project has written those four endings out as one move, on one kind of object: a lattice that changes at a few primes, where whatever is "
     "lost at one place is made up at another.", 1.2),
    ("Two more proofs, Alpöge's, and the one with the chain of lattices, end on a balance of the same sort. Nobody has written those in this form yet.", 0.5),
    ("The force and the fluid end differently. There, everything hangs on whether something ever crosses a threshold: the count you've just seen.", 0.8),
    ("So strip the four endings down to what they share. One lattice. One prime. It gets sparser, it gets denser, and the two cancel.", 1.6),
    "What is that object, a lattice changed at a single prime? And why would it have anything to do with physics?",
]
# section, beat, from, to, frames, name, colour, group
C = [(('p2_price', 3, 1.0, 9.0, 40), 'zeros', BLUE, 0), (('p2_price', 8, 2.5, 9.0, 40), 'sums', TEAL, 0),
     (('p2_beal', 8, 0.5, 7.5, 40), 'powers', GOLD, 0), (('p2_bsd', 6, 0.5, 8.5, 40), 'ranks', GREEN, 0),
     (('p2_alpoge', 3, 1.0, 9.0, 40), "Alpöge's proof", PURPLE, 1), (('p2_grh', 7, 0.5, 8.0, 40), 'the chain', PURPLE, 1),
     (('p2_yangmills', 7, 3.0, 10.0, 40), 'the force', RED, 2), (('p2_fluids', 1, 1.0, 9.0, 40), 'the fluid', RED, 2)]
PRIMES = ['2', '3', '5', '7', '11', '13', '$\\infty$']
# which places move in each of the four, drawn only: primes lose or gain, infinity makes up the rest
BARS = [[0.45, -0.8, 0.5, 0.0, -0.75, 0.0], [-0.55, -0.4, 0.0, -0.3, 0.0, 0.0], [0.0, -0.7, 0.0, 0.45, 0.0, -0.5], [0.0, 0.0, -0.95, 0.0, 0.0, 0.0]]


def prepare(work):
    clips.ensure(work, [c for c, *_ in C])


def beam(ax, cx, cy, w, vals, shown, a, col, fs=17, labels=True):
    """A small balance: bars at the places, infinity last and chosen to cancel the rest."""
    v = list(vals) + [-sum(vals)]
    n = len(v)
    part = sum(v[k] * min(1, max(0, shown - k)) for k in range(n))
    th = math.atan(0.10 * part)
    xs = np.linspace(-w / 2, w / 2, n)
    ax.add_patch(mp.Polygon([(cx - 0.2, cy - 0.42), (cx + 0.2, cy - 0.42), (cx, cy)], closed=True, color=GREY, alpha=a))
    L = w / 2 + 0.15
    ax.plot([cx - L * math.cos(th), cx + L * math.cos(th)], [cy - L * math.sin(th), cy + L * math.sin(th)], color=WHITE, lw=2.6, alpha=a, solid_capstyle='round')
    for k in range(n):
        f = min(1, max(0, shown - k))
        x, y = cx + xs[k] * math.cos(th), cy + xs[k] * math.sin(th)
        if labels:
            ax.text(x, y - 0.12 - (abs(v[k]) * 0.8 * f if v[k] < 0 else 0), PRIMES[k], color=WHITE if k == n // 2 else GREY, fontsize=fs, ha='center', va='top', alpha=a, zorder=6)
        if f > 0 and abs(v[k]) > 1e-9:
            h = 0.8 * v[k] * ease(f)
            ax.add_patch(mp.Rectangle((x - 0.13, y + min(0, h)), 0.26, abs(h), color=YELLOW if k == n - 1 else col, alpha=0.9 * a, lw=0))


def lattice(ax, cx, cy, s, turn, gold, a, R=2.6, n=9, blue=1.0, ms=1.0):
    """The square lattice, the multiples of two plus i in gold, and the lattice turned by the angle of (2 + i)/(2 - i)."""
    g = np.array([(i, j) for i in range(-n, n + 1) for j in range(-n, n + 1)], float)
    in_g = (2 * g[:, 0] + g[:, 1]) % 5 == 0
    k = np.hypot(g[:, 0], g[:, 1]) * s <= R
    ax.plot(cx + s * g[k, 0], cy + s * g[k, 1], 'o', color=GREY, ms=5 * ms, alpha=0.9 * a, mec='none')
    th = turn * math.atan2(4, 3)
    x, y = g[:, 0] * math.cos(th) - g[:, 1] * math.sin(th), g[:, 0] * math.sin(th) + g[:, 1] * math.cos(th)
    k2 = np.hypot(x, y) * s <= R
    if blue > 0:
        ax.plot(cx + s * x[k2], cy + s * y[k2], 'o', color=BLUE, ms=5.5 * ms, alpha=a * blue, mec='none')
    m = k & in_g
    if gold > 0:
        for r, al in ((2.4, 0.12), (1.7, 0.18), (1.0, 1.0)):
            ax.plot(cx + s * g[m, 0], cy + s * g[m, 1], 'o', color=GOLD, ms=10 * r * ms, alpha=al * a * gold, mec='none')


def draw(fig, t, B):
    ax = cam(fig)
    heading(ax, 'How the proofs end', B.a(0, 0.8) * (1 - B.q(2, 0, 1)))
    out = 1 - B.q(5, 0.0, 1.4)
    four = B.q(1, 0.0, 1.4)
    drop = B.q(2, 0.3, 1.6)
    for i, (spec, name, col, grp) in enumerate(C):
        gx, gy = 2.2 + 3.87 * (i % 4), 5.95 - 2.95 * (i // 4)
        a = B.q(0, 0.3 + 0.16 * i, 0.8) * out
        if grp == 0:
            x, y, w = 2.2 + 3.87 * i, lerp(gy, 6.55, four), lerp(3.6, 3.45, four)
        elif grp == 1:
            k = B.q(3, 0.0, 1.2)
            a *= lerp((1 - four) ** 4, 1.0, k)
            x, y, w = (gx, gy, 3.6) if k <= 0 else (5.1 + 5.8 * (i - 4), 1.72, 2.9)
            a *= 1 - B.q(4, 0.0, 0.9)
        else:
            k = B.q(4, 0.4, 1.2)
            a *= lerp((1 - four) ** 4, 1.0, k)
            x, y, w = (gx, gy, 3.6) if k <= 0 else (3.7 + 8.6 * (i - 6), 1.72, 2.9)
        if a > 0.01:
            clips.tile(ax, clips.clip(*spec), t + 0.9 * i, x, y, w, a, border=mix(BG, col, 0.8))
            ax.text(x, y - w * 9 / 32 - 0.24, name, color=col if grp != 2 else WHITE, fontsize=22, ha='center', va='center', alpha=a)
        if grp == 0 and four > 0:                                 # the ending of each: a balance over all the places
            sh = 7.2 * min(1.0, max(0.0, (B.u(1) - 2.6 - 0.35 * i) / 5.5)) if B.on(1) else 0
            beam(ax, x, 3.95, 2.9, BARS[i], sh, four * out, col)
            m = B.q(2, 0.6 + 0.3 * i, 1.2) * (1 - B.q(3, 0.0, 0.8))      # one kind of object under all four: a lattice, stepping
            if m > 0:
                w = (B.u(2) - 2.6 - 0.25 * i) / 3.4
                lattice(ax, x, 1.72, 0.27, ease(w % 1.0) if w > 0 else 0.0, B.q(2, 1.8 + 0.25 * i, 0.8), m, R=1.08, n=5, blue=B.q(2, 2.4 + 0.25 * i, 0.6), ms=0.62)
    txt(ax, 15.4, 8.45, 'the bars are schematic', four * out, size=18, color=GREY, ha='right')
    if B.on(3) and out > 0:                                       # two that balance too, not written yet
        q = B.q(3, 3.6, 1.2) * (1 - B.q(4, 0.0, 0.9))
        for x in (5.1, 10.9):
            ax.plot([x, x], [2.62, 2.92], color=GREY, lw=2.4, ls=(0, (2, 2)), alpha=q)
        txt(ax, 8, 1.75, 'not yet\nwritten this way', q, size=20, color=GREY, ha='center', linespacing=1.3)
    if B.on(4) and out > 0:                                       # a count, a threshold, a crossing
        q = B.q(4, 2.4, 1.2) * out
        x0, y0, w = 5.6, 1.1, 4.8
        ax.plot([x0, x0 + w], [y0 + 0.95] * 2, color=YELLOW, lw=2.4, alpha=q)
        ax.text(x0 + w / 2, y0 + 1.22, 'the threshold', color=YELLOW, fontsize=19, ha='center', alpha=q)
        s = np.linspace(0, 1, 60)
        for j, (b, amp) in enumerate(((0.2, 0.18), (0.45, 0.22), (0.62, 0.20))):
            yy = y0 + b + amp * np.sin(5 * s + 1.3 * j + 0.9 * t)
            ax.plot(x0 + w * s, np.minimum(yy, y0 + 0.9), color=[TEAL, BLUE, PURPLE][j], lw=2.4, alpha=q)
    # what they share, alone on the screen
    if B.on(5):
        q = B.q(5, 0.8, 1.4)
        turn = B.q(5, 5.0, 2.6)
        gold = B.q(5, 2.8, 1.0)
        z = B.q(6, 0.0, B.e(6) - B.s(6) + 1.0)
        cx = lerp(5.2, 8.0, z * 0.0)
        lattice(ax, cx, 4.5, 0.62 * (1 + 0.12 * z), turn, gold, q, R=3.35, blue=B.q(5, 4.6, 0.8))
        # its balance: one prime down, up again
        bx, by = 12.2, 4.5
        dn, up = B.q(5, 3.2, 1.0), B.q(5, 6.4, 1.4)
        th = 0.20 * (dn - up)
        L = 2.1
        ax.add_patch(mp.Polygon([(bx - 0.35, by - 0.75), (bx + 0.35, by - 0.75), (bx, by)], closed=True, color=GREY, alpha=q))
        ax.plot([bx - L * math.cos(th), bx + L * math.cos(th)], [by + L * math.sin(th) * -1, by + L * math.sin(th)], color=WHITE, lw=4, alpha=q, solid_capstyle='round')
        for sg, v, c, lab in ((-1, dn, GOLD, 'sparser'), (1, up, BLUE, 'denser')):
            x, y = bx + sg * 1.6 * math.cos(th), by + sg * 1.6 * math.sin(th)
            ax.add_patch(mp.Rectangle((x - 0.32, y + 0.03), 0.64, 1.35 * v, color=c, alpha=0.9 * q, lw=0))
            ax.text(x, y - 0.35, lab, color=c, fontsize=23, ha='center', va='top', alpha=q * min(1, 2 * v))
        txt(ax, bx, 7.2, 'at one prime', B.q(5, 3.4, 1.0), size=28, color=WHITE, ha='center')
