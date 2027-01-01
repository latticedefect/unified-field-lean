"""How the proofs end: the real pictures of the sections before come back, and their last steps are laid side by side.

It is drawn as one motion: the last section's threshold has become four beams; the changes appear on them, are weighed, and level out; the lattices under
them slide into one; the other endings pass on either side of it; and the camera goes into that one lattice.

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
- the Navier–Stokes blowup -> claimed, unreviewed; its sources in p1_fluids
- the bars on each beam are a drawing of the balance, not measured values; the square lattice and its turn at five are computed -> schematic drawing;
  `Dec14/GaussianShtuka`
Refined 2026-12-26: one motion in place of a grid of tiles; timed on the words; the fluid carries the word claimed; the last frame is the one Part III opens on.
Changed from the last cut: six cards with little seesaws are replaced by the sections' own moving pictures, and the count is right: four written as
one move, two not yet, two that end on a threshold.
"""
from kit import *
import importlib
import clips
import engine
from engine import cue as word_at

TITLE = 'How the proofs end'
BEATS = [
    ("Now put the endings side by side.", 0.2),
    ("Zeros, sums, powers, ranks: four proofs, and each of them turns at the same place. Something has been changed at a few primes. The change is "
     "weighed at every prime, and at infinity. And the primes can never win more than infinity pays.", 0.3),
    ("The project has written those four endings out as one move, on one kind of object: a lattice that changes at a few primes, where whatever is "
     "lost at one place is made up at another. For the zeros, so far, only over the whole numbers.", 0.4),
    ("Two more proofs, Alpöge's, and the one with the chain of lattices, end on a balance of the same sort. Nobody has written those in this form yet.", 0.2),
    ("The force and the fluid don't end on a balance. For the gap, everything hangs on whether something ever crosses a threshold: the count "
     "you've just seen. That's still open.", 0.3),
    ("So strip the four endings down to what they share. One lattice. One prime. It gets sparser, it gets denser, and the two cancel.", 0.6),
    "What is that object, a lattice changed at a single prime? And why would it have anything to do with physics?",
]


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def on(t, t0, d=0.6):
    return ease((t - t0) / d)


def pulse(t, t0, d=0.9):
    return math.sin(math.pi * min(1.0, max(0.0, (t - t0) / d)))


def carry(fig, sid, t, d=1.1):
    """The last picture of the section before, dissolving over the first d seconds of this one."""
    if t >= d:
        return
    mod = importlib.import_module('sec.' + sid)
    if hasattr(mod, 'prepare'):
        mod.prepare(workdir())
    st, en, tot, _ = engine.voice(mod.BEATS, workdir(), sid)
    mod.draw(fig, tot - 0.45, engine.Beats(st, en, tot - 0.45))
    for x in fig.axes:
        x.set_zorder(x.get_zorder() - 100)
    cam(fig, zorder=-50).add_patch(mp.Rectangle((-1, -1), 18, 11, color=BG, alpha=ease(t / d), lw=0))


# section, beat, from, to, frames, name, colour, group
C = [(('p2_price', 3, 1.0, 9.0, 40), 'zeros', BLUE, 0), (('p2_price', 8, 2.5, 9.0, 40), 'sums', TEAL, 0),
     (('p2_beal', 8, 1.8, 8.2, 40), 'powers', GOLD, 0), (('p2_bsd', 6, 0.5, 8.5, 40), 'ranks', GREEN, 0),
     (('p2_alpoge', 3, 1.0, 9.0, 40), "Alpöge's proof", PURPLE, 1), (('p2_grh', 7, 0.5, 8.0, 40), 'the chain', PURPLE, 1),
     (('p2_yangmills', 7, 3.0, 10.5, 40), 'the force', RED, 2), (('p2_fluids', 1, 4.0, 12.0, 40), 'the fluid: claimed', RED, 2)]
PRIMES = ['2', '3', '5', '7', '11', '13', '$\\infty$']
# which places move in each of the four, drawn only: primes lose or gain, infinity makes up the rest
BARS = [[0.45, -0.8, 0.5, 0.0, -0.75, 0.0], [-0.55, -0.4, 0.0, -0.3, 0.0, 0.0], [0.0, -0.7, 0.0, 0.45, 0.0, -0.5], [0.0, 0.0, -0.95, 0.0, 0.0, 0.0]]


def prepare(work):
    clips.ensure(work, [c for c, *_ in C])


def beam(ax, cx, cy, w, vals, shown, a, col, fs=22, labels=1.0, inf=1.0, sway=0.0, sweep=None):
    """A small balance: bars at the places, infinity last and chosen to cancel the rest; `sweep` in [0, 1] is a light that runs along the places."""
    v = list(vals) + [-sum(vals)]
    n = len(v)
    f = [min(1.0, max(0.0, shown - 0.6 * k)) for k in range(n - 1)] + [inf]
    part = sum(v[k] * ease(f[k]) for k in range(n))
    th = math.atan(0.10 * part + sway)
    xs = np.linspace(-w / 2, w / 2, n)
    ax.add_patch(mp.Polygon([(cx - 0.2, cy - 0.42), (cx + 0.2, cy - 0.42), (cx, cy)], closed=True, color=GREY, alpha=a))
    L = w / 2 + 0.15
    ax.plot([cx - L * math.cos(th), cx + L * math.cos(th)], [cy - L * math.sin(th), cy + L * math.sin(th)], color=WHITE, lw=2.6, alpha=a, solid_capstyle='round')
    for k in range(n):
        x, y = cx + xs[k] * math.cos(th), cy + xs[k] * math.sin(th)
        hot = 0.0 if sweep is None else math.exp(-((sweep * (n - 1) - k) / 0.55) ** 2) * (1 if 0 < sweep < 1.12 else 0)
        h = 0.95 * v[k] * ease(f[k])
        if labels > 0 and k in (0, n - 1):
            ax.text(x, y - 0.14 - max(0.0, -h), PRIMES[k], color=YELLOW if k == n - 1 else mix(GREY, WHITE, hot), fontsize=fs + (4 if k == n - 1 else 0), ha='center', va='top',
                    alpha=a * labels, zorder=6)
        ax.plot([x, x], [y - 0.06, y + 0.06], color=GREY, lw=1.6, alpha=a * labels, zorder=2)
        if abs(h) > 1e-3:
            ax.add_patch(mp.Rectangle((x - 0.15, y + min(0, h)), 0.30, abs(h), color=mix(YELLOW if k == n - 1 else col, WHITE, 0.55 * hot), alpha=0.92 * a, lw=0, zorder=5))
        if hot > 0.05:
            glowdot(ax, x, y, WHITE, a * hot, ms=9, r=2, zorder=7)


def lattice(ax, cx, cy, s, turn, gold, a, R=2.6, n=9, blue=1.0, ms=1.0, halo=0.0):
    """The square lattice, the multiples of two plus i in gold, and the lattice turned by the angle of (2 + i)/(2 - i)."""
    if a <= 0:
        return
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
        for r, al in ((2.4 + 0.9 * halo, 0.12 + 0.05 * halo), (1.7 + 0.4 * halo, 0.18), (1.0, 1.0)):
            ax.plot(cx + s * g[m, 0], cy + s * g[m, 1], 'o', color=GOLD, ms=10 * r * ms, alpha=al * a * gold, mec='none')


XB = [2.2 + 3.87 * i for i in range(4)]                                    # the four beams, where the last section left them
YB = 3.95
LC, LR, LS = (8.0, 1.62), 1.25, 1.25 * 0.62 / 3.35                          # the one lattice under them: centre, radius, spacing


def step_of(t, B):
    """(gold, blue, turn) of the one lattice: its step while the four slide together, then taken back, then the step again, large."""
    c_ch, c_lost, c_made, c_one, c_sp, c_de = (cue(B, 2, 'that changes'), cue(B, 2, 'whatever is'), cue(B, 2, 'made up'), cue(B, 5, 'One lattice'), cue(B, 5, 'gets sparser'),
                                               cue(B, 5, 'gets denser'))
    if t < cue(B, 5, 'So strip') - 0.3:
        return on(t, c_lost - 0.1, 0.7), on(t, c_made - 0.7, 0.4), on(t, c_made - 0.4, 1.7)
    if t < c_one + 0.2:
        q = 1 - on(t, cue(B, 5, 'So strip') - 0.2, 1.2)
        return q, q, 1.0
    return on(t, c_sp - 0.1, 0.6), on(t, c_de - 0.5, 0.4), on(t, c_de - 0.25, 1.9)


def draw(fig, t, B):
    carry(fig, 'p2_fluids', t)
    c_z = [cue(B, 1, w) for w in ('Zeros', 'sums', 'powers', 'ranks')]
    c_ch, c_few, c_we, c_inf, c_win = (cue(B, 1, w) for w in ('Something', 'at a few', 'weighed', 'at infinity', 'never win'))
    c_same = cue(B, 1, 'the same place') - 0.1
    c_mv, c_ob, c_lat, c_to, c_lost = (cue(B, 2, w) for w in ('one move', 'one kind', 'a lattice', 'that changes', 'whatever is'))
    c_alp, c_cha, c_end, c_nob = (cue(B, 3, w) for w in ("Alpöge", 'the one with', 'end on', 'Nobody'))
    c_fo, c_fl, c_thr, c_cr, c_cnt = (cue(B, 4, w) for w in ('The force', 'the fluid', 'everything', 'something ever', 'the count'))
    c_st, c_1l, c_1p, c_sp, c_de, c_ca = (cue(B, 5, w) for w in ('So strip', 'One lattice', 'One prime', 'gets sparser', 'gets denser', 'the two cancel'))
    # the camera: still while the pictures gather, then into the one lattice until it stands where Part III finds it
    k = on(t, c_st - 0.1, c_1l + 0.5 - c_st)
    f = 3.35 / LR
    h = 9.0 * (1 / f) ** k
    m = (9.0 - h) / (9.0 - 9.0 / f)
    ax = cam(fig, lerp(8.0, LC[0] + (8 - 5.2) / f, m), lerp(4.5, LC[1], m), h)
    ui = cam(fig, zorder=5)
    zoom = 9.0 / h
    out = 1 - on(t, c_st + 0.1, 1.0)
    aside = 1 - 0.55 * on(t, B.s(3) - 0.1, 0.8)                            # the four step back while the others pass
    # the four: their pictures, their balances, and the lattices under them, sliding into one
    sl = on(t, c_ob - 0.2, c_to + 0.3 - c_ob)
    for i in range(4):
        spec, name, col, _ = C[i]
        x = XB[i]
        q = on(t, c_z[i] - 0.15, 0.6)
        a = q * out * aside
        if a > 0.01:
            y = 6.55 + 0.5 * (1 - q)
            clips.tile(ax, clips.clip(*spec), t + 0.9 * i, x, y, 3.45, a, border=mix(BG, col, 0.8))
            ax.text(x, y - 3.45 * 9 / 32 - 0.27, name, color=col, fontsize=28, ha='center', va='center', alpha=a)
        sh = 6.0 * ease((t - c_ch - 0.4 - 0.18 * i) / (c_we - c_ch))
        rock = 0.05 * math.sin(2.4 * (t - 0.4) + 0.7 * i) * math.exp(-0.5 * max(0.0, t - 0.4)) * ease((t - 0.3) / 0.6)
        same = 0.03 * math.sin(5.0 * (t - c_same)) * math.exp(-0.7 * max(0.0, t - c_same)) if t > c_same else 0.0     # all four at the same place
        win = 0.035 * math.sin(6.0 * (t - c_win)) * math.exp(-0.9 * max(0.0, t - c_win)) if t > c_win else 0.0      # they push, and do not win
        mv2 = 0.03 * math.sin(3.0 * (t - c_lost)) * math.exp(-0.5 * max(0.0, t - c_lost)) if t > c_lost else 0.0
        beam(ax, x, YB, 2.9, BARS[i], sh, out * aside, col, labels=on(t, 1.0 + 0.1 * i, 0.6), inf=on(t, c_inf - 0.1, 0.9), sway=rock + same + win + mv2,
             sweep=(t - c_we + 0.1) / (c_inf + 0.35 - c_we))
        la = on(t, c_mv - 0.3 + 0.16 * i, 0.6)
        if la > 0 and sl < 1:
            lattice(ax, lerp(x, LC[0], sl), LC[1], LS, 0.0, 0.0, la, R=LR, n=5, blue=0.0, ms=0.56)
        if la > 0:                                                         # each beam hangs on to the lattice it weighs
            ax.plot([x, lerp(x, LC[0] + 0.25 * (i - 1.5), sl)], [YB - 0.55 - 0.35 * (i == 9), LC[1] + LR + 0.12], color=col, lw=2, alpha=0.6 * la * out * aside * (1 - 0.6 * on(t, B.s(3), 0.6)), zorder=1)
    gold, blue, turn = step_of(t, B)
    if sl >= 1:
        big = on(t, c_st, c_1l + 0.4 - c_st)
        dim = 1 - 0.75 * on(t, B.s(4) + 0.2, 0.8) * (1 - on(t, c_st - 0.1, 0.8))
        grow = 1 + 0.12 * on(t, B.s(6) - 0.2, B.e(6) - B.s(6) + 0.2)
        halo = pulse(t, cue(B, 6, 'changed at') - 0.1, 1.4) + pulse(t, cue(B, 6, 'physics') - 0.3, 1.4)
        lattice(ax, *LC, LS * grow, turn, gold, dim, R=LR, blue=blue, ms=lerp(0.56, 1.0, big), halo=halo)
    txt(ui, 15.4, 8.4, 'the bars are schematic', on(t, c_ch, 0.6) * out, size=20, color=GREY, ha='right')
    # two that balance too, and are not written this way yet; then two that end on a threshold
    for i, c_, lab_c in ((4, c_alp, PURPLE), (5, c_cha, PURPLE), (6, c_fo, WHITE), (7, c_fl, WHITE)):
        spec, name, col, grp = C[i]
        left = i % 2 == 0
        leave = on(t, B.s(4) - 0.2, 0.6) if grp == 1 else on(t, c_st - 0.1, 0.6)
        q = on(t, c_ - 0.35, 0.8)
        a = q * (1 - leave)
        if a <= 0.01:
            continue
        side = -1 if left else 1
        x = LC[0] + side * 5.85 + side * 2.5 * (1 - q) + side * 2.0 * leave
        clips.tile(ax, clips.clip(*spec), t + 0.9 * i, x, 1.98, 2.95, a, border=mix(BG, col, 0.8))
        ax.text(x, 0.80, name, color=mix(col, WHITE, 0.35) if grp == 1 else lab_c, fontsize=26, ha='center', va='center', alpha=a)
        if grp == 1:
            bx = LC[0] + side * 3.15
            e = on(t, c_end - 0.1 + 0.2 * (i - 4), 0.6)
            beam(ax, bx, 1.55, 1.5, [0.0, -0.5, 0.0, 0.35, -0.3, 0.0] if left else [-0.35, 0.0, -0.35, 0.0, 0.0, 0.0], 6 * ease((t - c_end) / 1.0), a * e, col, labels=0,
                 inf=on(t, c_end + 0.7, 0.6))
            w = on(t, c_nob + 0.2, 0.9)                                    # reaching for the lattice, and not there yet
            xa, xb = bx - side * 0.9, LC[0] + side * (LR + 0.15)
            ax.plot([xa, lerp(xa, xb, 0.55 * w)], [1.62, 1.62], color=GREY, lw=3, ls=(0, (2, 1.6)), alpha=a * w)
            txt(ax, bx - side * 0.15, 2.75, 'not yet', a * on(t, cue(B, 3, 'yet') - 0.3, 0.4), size=28, color=GREY, ha='center')
    th = on(t, c_thr - 0.2, 0.8) * (1 - on(t, c_st - 0.1, 0.5))
    if th > 0:                                                             # a count, a threshold, a crossing
        x0, x1, y0 = 3.85, 11.95, 2.35
        ax.plot([x0, lerp(x0, x1, th)], [y0, y0], color=YELLOW, lw=4, alpha=th, zorder=6)
        txt(ax, 6.3, y0 + 0.33, 'the threshold', th * on(t, c_cr - 0.1, 0.5), size=26, color=YELLOW, ha='center', zorder=7,
            bbox=dict(fc=BG, ec='none', pad=2.5, alpha=0.8 * th))
        s = np.linspace(0, 1, 90)
        rise = on(t, c_cr - 0.1, 1.6) * (1 - 0.25 * on(t, c_cr + 1.7, 0.8))
        for j, (b_, amp) in enumerate(((-1.35, 0.16), (-0.95, 0.18), (-0.62, 0.14))):
            yy = y0 + b_ + amp * np.sin(5 * s + 1.3 * j + 1.4 * t)
            if j == 2:
                yy = yy + 0.60 * rise * np.exp(-((s - 0.62) / 0.13) ** 2)   # one of them goes for it
            n = max(2, int(90 * th))
            ax.plot(x0 + (x1 - x0) * s[:n], yy[:n], color=[TEAL, BLUE, RED][j], lw=3, alpha=th, zorder=5)
            if j == 2:
                p = int(yy.argmax())
                ax.plot([x0 + (x1 - x0) * s[p]], [min(y0, yy[p])], 'o', ms=26, mfc='none', mec=WHITE, mew=2.8, alpha=th * on(t, c_cr + 0.9, 0.5), zorder=8)
    # what they share: one lattice, one prime, a drop and a rise
    q = on(t, c_1p - 0.3, 0.6)
    if q > 0:
        bx, by = 12.2, 4.5
        dn, up = on(t, c_sp - 0.1, 0.8), on(t, c_de + 0.1, 1.4)
        ask = 0.03 * math.sin(5 * (t - B.s(6))) * math.exp(-0.7 * max(0.0, t - B.s(6))) if t > B.s(6) else 0.0
        th = 0.20 * (dn - up) + 0.05 * math.sin(5 * (t - c_ca)) * math.exp(-1.6 * max(0.0, t - c_ca)) * on(t, c_ca, 0.15) + ask
        L = 2.1
        ui.add_patch(mp.Polygon([(bx - 0.35, by - 0.75), (bx + 0.35, by - 0.75), (bx, by)], closed=True, color=GREY, alpha=q))
        ui.plot([bx - L * math.cos(th), bx + L * math.cos(th)], [by - L * math.sin(th), by + L * math.sin(th)], color=WHITE, lw=4, alpha=q, solid_capstyle='round')
        for sg, v, c, lab in ((-1, dn, GOLD, 'sparser'), (1, up, BLUE, 'denser')):
            x, y = bx + sg * 1.6 * math.cos(th), by + sg * 1.6 * math.sin(th)
            ui.add_patch(mp.Rectangle((x - 0.32, y + 0.03), 0.64, 1.35 * v, color=c, alpha=0.9 * q, lw=0))
            ui.text(x, y - 0.35, lab, color=c, fontsize=23, ha='center', va='top', alpha=q * min(1, 2 * v))
        txt(ui, bx, 7.2, 'at one prime', on(t, c_1p - 0.1, 0.5), size=28, color=WHITE, ha='center')
    ui.set_xlim(0, 16)
    ui.set_ylim(0, 9)
