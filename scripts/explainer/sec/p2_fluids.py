"""Follow the collapse. How one proves that a flow becomes infinite when no computer can follow it to the end: zoom in exactly as fast as it
collapses, and the endless collapse is a short loop; hold on to the loop; average the term with no sign before friction has to absorb it. Two of
the ideas are at work in the project's gauge theory: that averaging, and one count that can only change at a crossing.

Claims:
- On a camera that zooms at the collapse rate the flow repeats: two sets of nineteen waves turn against each other by one arm in each period of
  logarithmic time -> claimed, unreviewed (Alpoege and Buckmaster, version of 31 December 2026, section 1.1 and Appendix C; arXiv:2612.09131, section 11); the symmetry
  W(s + P, y) = R W(s, R^-1 y) is TurnedPeriod in Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean:350, and each set of waves is `arms` there, with arms_half_spacing for the turn by half a spacing after half a beat
- "One short loop": seen on all scales together, a path that comes home unturned after its period is one circle -> Vendor/Whole/Jan01/LightVortex/ReturnTorus.lean limits_circle_pure; if the turn never closed it would be a torus, limits_torus
- The arms on screen -> illustration with that symmetry (sec/p1_fluids.py, arms_rgb), not their profile
- An exact loop lies near the computed one, by certified error bounds -> claimed; their repository's README (read 1 January 2027: the certificate is public since 31 December 2026 (1.4 TB, huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate), with the program that verifies it). Their own run
  ended in PASS; "still being checked" is the second program, in Julia, 514 of 866 conditions on 1 January 2027. OpenAI's proof of 28 December does not use this loop (its paper IV, section 1.1)
- Most wobbles die, finitely many directions grow, and the start is adjusted to cancel those -> claimed (arXiv:2612.09131, section 11; .lake/ym_gap/PLAN.md,
  "finitely many bad directions"); the fan of starts is the classical shooting argument in one growing direction, computed for a linear model
- What stretching does to a small wobble about the profile has no sign at a point; averaged over a period and round the axis it is small enough for
  friction to absorb (this is about the wobble, not the profile, whose own stretching wins) -> claimed: their Appendix B.2, stretch_mean_bound, quoted in Vendor/Whole/Dec25/PatchGap/PatchCriterion.lean:17; the map on screen is illustrative
- Averaging the four links of a square first took the project's SU(2) gap from 1/8 to 2/5 -> uniformGap_two_fifths
  (Vendor/Whole/Dec25/PatchGap/SlabSU2.lean:391) against smallBox_two_eighth
  (Vendor/Whole/Dec25/SpectralWeight/SmallBoxTwo.lean:16, the one-box inequality); the idea is credited there to their
  paper, none of their code is used; strong coupling, on the lattice, uniform in the volume; not the continuum gap
- The number of directions stretched past a threshold cannot rise if at the threshold the stretching is below the threshold's growth
  -> Vendor/Whole/Dec25/VortexJoins/VortexStretch.lean:169 not_above_of_stretch; the drop on screen is one linear flow F' = G F, tr G = 0
- The same lemma for levels: a level is the factor by which a state is kept in one step of time, so higher dies away more slowly and the vacuum is on
  top; at most one above the threshold is a gap -> Vendor/Whole/Dec25/IndexFlow/Crossing.lean:194 gap_of_stretch_bound, on
  not_hasNeg_of_crossing (:153); finite-dimensional, so the gap of the continuum needs it on every finer grid; that the Yang-Mills levels meet the condition at the threshold -> open
- the picture of beat 7 is that flow: three lengths, their volume kept, the shell's own growth at the crossing larger than the length's (0.30 against
  0.03 in the logarithm) -> computed
- Neither statement says anything about solutions of Navier-Stokes; the join with the rest is by method, and the proof does not end on the balance
Changed 2026-12-27 (script edit): room to breathe after beats 1, 4, 5 and 7.
Brought up to date 2027-01-01: the certificate is public; beat 3 and two labels have new words.
Refined 2026-12-26: every motion is timed on its word; "claimed" stays on screen from the first picture of the claim to the last; one thing at a time and
half the labels; the counted directions are drawn on the ball; the threshold turns into the four balances the next section opens on.
Changed from the last cut: it drew a curve in a tube with no reason why a proof could follow a collapse, and took the profile for a steady one. The
profile repeats with a turn. OpenAI's engineered force and its spiralling core belong to another construction and are not used here.
"""
from kit import *
import importlib
import engine
from engine import cue as word_at
from sec.p1_fluids import arms_rgb, grid, heat, HOT, ARMS, STEP

TITLE = 'Follow the collapse'
BEATS = [
    "How could anyone prove that a flow becomes infinite? A computer can follow the claimed collapse for a while. But soon the heart of the "
    "whirl is smaller than one square of its grid.",
    ("So zoom in, exactly as fast as the flow collapses. On that camera nothing runs away. Two sets of waves turn against each other, and after "
     "one beat, every arm stands where its neighbour stood.", 0.8),
    "So the claimed collapse becomes one short loop of film. A computer can find a loop, and a proof can hold on to it.",
    "The computed loop is only almost right. So they bound every error, and claim that an exact loop lies close by, inside a thin tube. The file "
    "behind that step is public now, and still being checked.",
    ("Then a real flow has to fall in step. Most wobbles die away, a few grow. Start a little high and you drift off above, a little low and you "
     "drift off below. So somewhere in between is a start that stays.", 0.8),
    ("The danger is that stretching feeds the wobbles. Here it feeds them, there it starves them. So they average it first, over one beat and all the "
     "way round. What is left, they claim, is small enough for friction to absorb.", 0.7),
    "That idea has travelled. In the project's gauge theory, the four links of a square tug with no fixed sign. Averaged first, they gave a gap on "
    "the lattice over more than three times the range it had before.",
    ("One counting argument serves both worlds. Stretch a ball of water inside a growing shell, and count the directions that poke out. That count "
     "changes only when a direction meets the shell. If the shell grows faster there, the count never rises.", 0.7),
    ("Count energy levels instead. A count that stays at one, on every finer grid, is the Yang–Mills gap. Whether the levels always pass that test is "
     "open. So fluids join this story by method. The other proofs share more: the way they end.", 0.0,
     "Count energy levels instead. A count that stays at one, on every finer grid, is the Yang Mills gap. Whether the levels always pass that test is "
     "open. So fluids join this story by method. The other proofs share more: the way they end."),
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


# ------------------------------------------------------------------------------------------------------ beats 0 to 2: the camera

BEAT = 3.0                                       # seconds of one repeat on the zooming camera


N1 = 8                                           # halvings of the time left when the core (6.7 sqrt(tau) wide) is inside one square (0.8)


def log_time(t, B):
    """s = -log(time left): first ordinary time runs, then s itself runs at a steady pace, a beat starting on the words 'after one beat'."""
    ca = cue(B, 1, 'after one') - 0.1
    t0 = B.s(0) + 0.2
    t1 = ca - BEAT * max(1, round((ca - cue(B, 0, 'smaller')) / BEAT))
    s1 = N1 * STEP
    if t < t1:
        u = max(0.0, (t - t0) / (t1 - t0))
        return -math.log(1 - (1 - math.exp(-s1)) * u)
    return s1 + STEP * (t - t1) / BEAT


WIDE = 1.75                                      # how much wider than the core the camera looks once it has caught up


def view(s, kappa, w=720, half=(5.0, 3.9), r0=6.0):
    """The flow at log-time s seen by a camera that has caught up with a share kappa of the collapse."""
    h = int(w * half[1] / half[0])
    X, Y = grid(w, h, -half[0], half[0], -half[1], half[1])
    tau, z = math.exp(-s), math.exp(-0.5 * kappa * s) * lerp(1.0, WIDE, kappa)
    im = arms_rgb(X * z, Y * z, tau, r0=r0, px=2 * half[0] / w * z)
    if kappa > 0:                                  # speeds are measured on the camera's clock too, so the colours stay
        im2 = arms_rgb(X * z, Y * z, tau, r0=r0, px=2 * half[0] / w * z, zoomed=True)
        im = im + (im2 - im) * kappa
    return im


@lru_cache(maxsize=32)
def film(k, n):
    """Frame k of n of one repeat, as a small round picture."""
    m = 150
    H = 3.6 * 2.0
    X, Y = grid(m, m, -H, H, -H, H)
    s = N1 * STEP + STEP * k / n
    z = math.exp(-0.5 * s)
    im = arms_rgb(X * z, Y * z, math.exp(-s), r0=6.0, px=2 * H / m * z, zoomed=True)
    al = np.clip((H - np.hypot(X, Y)) / 0.24, 0, 1)
    return np.concatenate([im, al[..., None]], axis=2)


CY = 4.6


def camera(ax, ui, t, B):
    c_pc, c_heart, c_small = cue(B, 0, 'A computer'), cue(B, 0, 'the heart'), cue(B, 0, 'smaller')
    c_zoom, c_ex, c_two, c_af = cue(B, 1, 'zoom in'), cue(B, 1, 'exactly'), cue(B, 1, 'Two sets'), cue(B, 1, 'after one')
    c_short, c_find, c_hold = cue(B, 2, 'one short'), cue(B, 2, 'A computer'), cue(B, 2, 'a proof')
    out = on(t, B.s(2) - 0.1, 1.4)
    a = 1 - on(t, B.s(2) + 0.7, 0.6)
    if a > 0:
        s = log_time(t, B)
        k = on(t, c_zoom - 0.1, 2.6)
        lay = on(t, c_ex - 0.1, 1.4)               # make room for the outside view
        cx, cy, hw, hh = lerp(8.0, 5.6, lay), CY, lerp(7.4, 4.9, lay), lerp(3.35, 3.55, lay)
        im = view(s, k, half=(hw, hh))
        X, Y = grid(im.shape[1], im.shape[0], -1, 1, -1, 1)
        al = np.clip((1.05 - np.hypot(X, Y)) / 0.22, 0, 1) * a
        sc = lerp(1.0, 0.16, out)
        px, py = lerp(cx, 8.0, out), lerp(cy, 4.4 + 2.85, out)
        ax.imshow(np.concatenate([im, al[..., None]], axis=2), extent=(px - hw * sc, px + hw * sc, py - hh * sc, py + hh * sc), origin='lower', zorder=2,
                  interpolation='bilinear')
        gr = on(t, c_pc - 0.1, 0.9) * (1 - on(t, c_zoom + 0.3, 1.2))
        if gr > 0:                                 # what the computer keeps: one value for each square
            c = 0.8
            xs, ys = np.arange(-7.2, 7.21, c), np.arange(-2.4, 2.41, c)
            z = math.exp(-0.5 * k * s) * lerp(1.0, WIDE, k)
            XX, YY = np.meshgrid(xs, ys)
            co = arms_rgb(XX * 1.0, YY * 1.0, math.exp(-s), r0=6.0, px=0.05)
            inside = np.hypot(XX / 7.4, YY / 3.3) < 0.98
            mag = 1 / z
            for (i, j), ok in np.ndenumerate(inside):
                if ok and abs(XX[i, j]) * mag < 8.5 and abs(YY[i, j]) * mag < 5:
                    ax.add_patch(mp.Rectangle((8 + (XX[i, j] - c / 2) * mag, CY + (YY[i, j] - c / 2) * mag), c * mag, c * mag, fc=co[i, j], ec='#2a3142', lw=1.0,
                                              alpha=0.93 * gr if not (i == len(ys) // 2 and j == len(xs) // 2) else 0.35 * gr, zorder=3))
            mid = c * mag * (1 + 0.5 * pulse(t, c_small - 0.1, 1.0))
            ax.add_patch(mp.Rectangle((8 - mid / 2, CY - mid / 2), mid, mid, fc='none', ec=RED, lw=4, alpha=gr * on(t, c_heart - 0.1, 0.5), zorder=5))
        fr = (s / STEP) - N1
        f = on(t, c_two - 0.1, 0.6) * (1 - on(t, B.s(2) - 0.1, 0.5))
        if f > 0 and fr > 0:                       # one arm followed in each wave, from its own place to its neighbour's
            r = 2.45
            n0 = math.floor(fr)
            for sg, c_, r_ in ((1, GOLD, r), (-1, WHITE, r * 1.3)):
                A = 4 * math.pi / STEP
                th0 = -sg * A * 0.5 * math.log((r_ * WIDE / 6.0) ** 2 + 0.18) / ARMS      # the crest of this wave at that radius
                sp = 2 * math.pi / ARMS * sg
                for m_ in range(ARMS):
                    q = th0 + 2 * math.pi * m_ / ARMS
                    ax.plot([cx + r_ * math.cos(q)], [cy + r_ * math.sin(q)], 'o', ms=5, color=c_, alpha=0.45 * f, mec='none', zorder=6)
                th = th0 + sp * np.linspace(n0, fr, 30)
                glow(ax, cx + r_ * np.cos(th), cy + r_ * np.sin(th), c_, f, lw=4, r=2, zorder=7)
                glowdot(ax, cx + r_ * math.cos(th[-1]), cy + r_ * math.sin(th[-1]), c_, f, ms=14, zorder=8)
                q = th0 + sp * (n0 + 1)            # where the neighbour stood
                hit = on(t, c_af - 0.1, 0.4) * f
                ax.plot([cx + r_ * math.cos(q)], [cy + r_ * math.sin(q)], 'o', ms=24, mfc='none', mec=c_, mew=2.8, alpha=hit, zorder=8)
        b = on(t, c_ex + 0.4, 0.8) * (1 - on(t, B.s(2) - 0.1, 0.5))
        if b > 0:                                  # outside: the same moment without the zoom; the square is what the camera sees
            lx, ly, L = 13.35, 5.0, 1.95
            Xs, Ys = grid(220, 220, -L, L, -L, L)
            big = 2.0 ** (0.5 * (fr % 1.0))
            im3 = arms_rgb(Xs * 1.0, Ys * 1.0, 2.0 ** -(4 + fr % 1.0), r0=6.0, px=2 * L / 220 * 1.0)
            al = np.clip((L - np.hypot(Xs, Ys)) / 0.12, 0, 1) * b
            ax.imshow(np.concatenate([im3, al[..., None]], axis=2), extent=(lx - L, lx + L, ly - L, ly + L), origin='lower', zorder=2, interpolation='bilinear')
            for j in range(5):
                f_ = 1.55 / big * 2.0 ** (-0.5 * (j - 1))
                if f_ < 1.6:
                    ax.add_patch(mp.Rectangle((lx - f_, ly - f_ * hh / hw), 2 * f_, 2 * f_ * hh / hw, fc='none', ec=GOLD if j == 1 else GREY, lw=2.6 if j == 1 else 0.9,
                                              alpha=b * (0.95 if j == 1 else 0.35 * min(1, 1.6 - f_ + 0.4)), zorder=6))
            txt(ui, lx, 2.5, 'seen from outside', b, size=24, color=GREY, ha='center', slide=0)
        txt(ui, 15.4, 8.35, 'drawn from its symmetry only', on(t, 1.4, 0.8) * (1 - out), size=20, color=GREY, ha='right', slide=0)
    # beat 2: one repeat as a loop of film
    c = on(t, B.s(2) + 0.7, 0.8) * (1 - on(t, B.s(3) + 0.1, 0.8))
    if c > 0:
        n, R = 11, 2.85
        roll = -2 * math.pi * (t - B.s(2)) / 11.0
        shr = on(t, B.s(3) - 0.3, 1.1)
        th = np.linspace(0, 2 * math.pi, 200)
        for dr in (-0.86, 0.86):
            ax.plot(8 + (R + dr * (1 - shr)) * 1.32 * np.cos(th), 4.4 + (R + dr * (1 - shr)) * np.sin(th), color=DIM, lw=1.6, alpha=c, zorder=1)
        for k in range(n):
            q = math.pi / 2 - 2 * math.pi * (k + 0.0) / n + roll
            u = on(t, B.s(2) + 0.7 + (c_short + 0.6 - B.s(2) - 0.7) * k / n, 0.6)
            x, y, h = 8 + R * 1.32 * math.cos(q), 4.4 + R * math.sin(q), 0.74 * (1 - shr) * u
            if h > 0.02:
                ax.imshow(np.concatenate([film(k, n)[..., :3], film(k, n)[..., 3:] * c], axis=2), extent=(x - h, x + h, y - h, y + h), origin='lower', zorder=3)
        g = on(t, c_find - 0.1, 1.7)               # found: gone once round; held: the ring closes
        if g > 0:
            hold = on(t, c_hold + 0.3, 0.7)
            q = math.pi / 2 + roll - 2 * math.pi * np.linspace(0, g, 160)
            for dr in (-0.86, 0.86):
                rr = R + dr * (1 - shr) * (1 - 0.04 * hold)
                glow(ax, 8 + rr * 1.32 * np.cos(q), 4.4 + rr * np.sin(q), GOLD, c, lw=2.4 + 2.4 * hold, r=2, zorder=5)
        e = c * on(t, c_short + 0.5, 0.5) * (1 - shr)
        txt(ui, 8.0, 4.45, 'the last picture\nis the first again', e, size=30, color=GOLD, ha='center', slide=0)


# ------------------------------------------------------------------------------------------------------------ beats 3 and 4: the tube

def tube_(ax, ui, t, B):
    c_only, c_bound, c_ex, c_thin, c_file = (cue(B, 3, w) for w in ('is only', 'they bound', 'an exact', 'inside a', 'is public now'))
    a = on(t, B.s(3) + 0.1, 0.8) * (1 - on(t, B.s(4) - 0.2, 0.8))
    if a > 0:
        th = np.linspace(0, 2 * math.pi, 181)[:-1]
        S = Scene3(rot3(0.25 + 0.07 * (t - B.s(3)), 0.95), 8.0, 4.2, 1.06, persp=0.03)
        exact = np.column_stack([3.75 * np.cos(th), 0.45 * np.sin(2 * th), 3.75 * np.sin(th)])
        sh = 1 + 0.9 * math.sin(9 * (t - c_only)) * math.exp(-1.1 * max(0.0, t - c_only)) * on(t, c_only, 0.2)       # almost right
        wob = 0.17 * sh * np.column_stack([np.cos(5 * th) * np.cos(th), np.sin(7 * th + 1), np.cos(5 * th) * np.sin(th)])
        S.tube(exact + wob, 0.05, BLUE, sides=6)
        g = on(t, c_ex - 0.1, 0.9)
        S.draw(ax, a, zorder=3)
        if g > 0:
            S2 = Scene3(S.R, S.cx, S.cy, S.sc, persp=0.03)
            S2.tube(exact, 0.075, GOLD, sides=8)
            S2.draw(ax, a * g, zorder=5)
            p = S.project(exact[[int(180 * ((0.16 * (t - c_ex)) % 1.0)) % 180]])[0]
            glowdot(ax, p[0], p[1], WHITE, a * g, ms=10, zorder=7)
        w = on(t, c_bound - 0.1, 0.8)
        if w > 0:
            S3 = Scene3(S.R, S.cx, S.cy, S.sc, persp=0.03)
            S3.tube(exact, lerp(lerp(1.25, 0.8, w), 0.42, on(t, c_thin - 0.5, 0.9)), TEAL, a=0.16, sides=18)
            S3.draw(ax, a * w * 1.6, zorder=6)
        txt(ui, 8.0, 5.0, 'computed', a * on(t, B.s(3) + 0.3, 0.5), size=30, color=BLUE, ha='center', slide=0)
        txt(ui, 8.0, 4.3, 'exact, they claim', a * g, size=30, color=GOLD, ha='center', slide=0)
        txt(ui, 8.0, 3.4, 'file public, still being checked', a * on(t, c_file - 0.1, 0.5), size=28, color=RED, ha='center', slide=0)
    b = on(t, B.s(4) + 0.2, 0.8) * (1 - on(t, B.s(5) - 0.1, 0.6))
    if b > 0:                                      # the tube unrolled along time: d' = m d + a wobble that dies
        c_most, c_few, c_high, c_ab, c_low, c_bel, c_some, c_stay = (cue(B, 4, w) for w in ('Most wobbles', 'a few', 'Start a', 'above', 'a little low', 'below',
                                                                                         'somewhere', 'a start that'))
        x0, x1, y0, H = 2.2, 15.0, 4.4, 1.75
        mu, damp, w0 = 0.62, 0.75, 0.52
        tt = np.linspace(0, 7, 300)
        X = x0 + (x1 - x0) * tt / 7
        ax.fill_between([x0, x1], y0 - H, y0 + H, color=TEAL, alpha=0.13 * b, lw=0)
        for s_ in (-1, 1):
            ax.plot([x0, x1], [y0 + s_ * H] * 2, color=TEAL, lw=1.8, alpha=0.8 * b)
        ax.plot([x0, x1], [y0, y0], color=GOLD, lw=2.2, alpha=0.55 * b, ls=(0, (6, 5)))
        def path(d):
            return d * np.exp(mu * tt) + w0 * np.exp(-damp * tt) * np.cos(4.2 * tt)
        def one(d, p, lw, al):
            y = path(d)
            m = tt <= 7 * p
            stop = np.nonzero(np.abs(y) > H * 1.9)[0]
            if len(stop):
                m &= tt <= tt[stop[0]]
            out_ = np.nonzero((np.abs(y) > H) & (tt > 0.8))[0]
            k = int(out_[0]) if len(out_) else len(tt)
            i1 = np.nonzero(m)[0][-1] + 1 if m.any() else 0
            ax.plot(X[:min(k, i1)], y0 + y[:min(k, i1)], color=WHITE, lw=lw, alpha=al)
            if i1 > k:
                ax.plot(X[k - 1:i1], y0 + y[k - 1:i1], color=RED, lw=lw, alpha=al)
            if 0 < p < 1 and 0 < i1 < len(tt) and (not len(stop) or i1 <= stop[0]):
                ax.plot([X[i1 - 1]], [y0 + y[i1 - 1]], 'o', ms=8, color=WHITE if i1 <= k else RED, alpha=al, mec='none', zorder=5)
        first = 0.30 * on(t, B.s(4) + 0.7, c_high - B.s(4) - 0.9)          # together at first: the wobble dies
        up, dn = 0.70 * on(t, c_high, c_ab + 0.5 - c_high), 0.70 * on(t, c_low, c_bel + 0.4 - c_low)
        later = on(t, c_some - 0.2, 0.7)
        for d in np.linspace(-0.62, 0.62, 8):
            foc = lerp(0.9, 0.22, later)
            one(d, first + (up if d > 0 else dn), 2.2, b * foc)
            ax.plot([X[0]], [y0 + d + w0], 'o', ms=8, color=WHITE, alpha=b * foc, mec='none')
        for j in range(6):                         # close in from both sides
            u = on(t, c_some - 0.1 + 0.28 * j, 0.8)
            for s_ in (-1, 1):
                if u > 0:
                    one(s_ * 0.155 * 2.0 ** -(j + 1), u, 1.8, 0.65 * b)
        g = on(t, c_stay - 0.3, 1.2)
        if g > 0:
            m = tt <= 7 * g
            glow(ax, X[m], y0 + path(0)[m], GOLD, b, lw=4)
            glowdot(ax, X[0], y0 + w0, GOLD, b, ms=14)
        txt(ui, 1.95, y0, 'the loop', b, size=26, color=GOLD, ha='right', slide=0)
        arrow(ax, 12.6, 0.98, 15.0, 0.98, b, GREY, lw=2, head=16)
        txt(ui, 12.4, 0.98, 'time', b, size=24, color=GREY, ha='right', slide=0)


# ------------------------------------------------------------------------------------------- beats 5 and 6: average first, then absorb

MODES = [(3, 1, 0.4, 0.42), (-2, 2, 2.1, 0.40), (5, -1, 1.0, 0.36), (1, 3, 0.2, 0.30), (-4, -2, 4.0, 0.30)]      # angle, time, phase, size
MEAN, FRICTION = 0.22, 0.62


def stretch_map(TH, SS, w, ws=None):
    """An illustrative stretching rate over the angle and the time in one period, averaged over windows that are shares w (angle) and ws (time)."""
    ws = w if ws is None else ws
    f = np.full(np.broadcast(TH, SS).shape, MEAN)
    for k, n, p, c in MODES:
        f = f + c * np.sinc(k * w) * np.sinc(n * ws) * np.cos(k * TH + n * SS + p)
    return f


@lru_cache(maxsize=1)
def extremes():
    """Where the unaveraged map is largest and smallest."""
    g = np.linspace(0.12, 0.88, 120) * 2 * math.pi
    TH, SS = np.meshgrid(g, g)
    f = stretch_map(TH, SS, 0.0)
    i, j = np.unravel_index(f.argmax(), f.shape), np.unravel_index(f.argmin(), f.shape)
    return (TH[i], SS[i]), (TH[j], SS[j])


def averaging(ax, ui, t, B):
    a = on(t, B.s(5) - 0.1, 0.7) * (1 - on(t, B.s(6) + 0.3, 0.5))
    if a <= 0:
        return
    c_feed, c_here, c_there, c_av, c_beat, c_all, c_left, c_fr = (cue(B, 5, w) for w in ('feeds the', 'Here it', 'there it', 'average it', 'one beat', 'all the way',
                                                                                       'What is left', 'friction'))
    w, ws = on(t, c_all - 0.1, 1.5), on(t, c_beat - 0.1, 0.9)
    x0, x1, y0, y1 = MAPBOX
    TH, SS = grid(260, 200, 0, 2 * math.pi, 0, 2 * math.pi)
    ph = 0.45 * min(0.0, t - c_here + 0.4)                               # the pattern drifts until the voice points at it
    f = stretch_map(TH + ph, SS, w, ws)
    u = np.clip(f / 1.5, -1, 1)[..., None]
    bg = rgb('#12151f')
    im = np.where(u > 0, bg + (rgb(RED) - bg) * np.abs(u), bg + (rgb(BLUE) - bg) * np.abs(u))
    gone = on(t, B.s(6) - 0.2, 0.6)
    ax.imshow(im, extent=(x0, x1, y0, y1), origin='lower', aspect='auto', alpha=a * (1 - gone), zorder=2, interpolation='bilinear')
    q = 1 - gone
    # the window: on a place that feeds, on one that starves, then opened over the whole of it
    hi_, lo_ = extremes()
    m = on(t, c_there - 0.5, 0.7)
    st = 0.25 * (1 - on(t, c_here - 0.5, 0.5))
    pt = np.array([lerp(hi_[0], lo_[0], m) + st * math.sin(2.1 * t), lerp(hi_[1], lo_[1], m) + st * math.cos(1.7 * t)])
    px, py = x0 + (x1 - x0) * pt[0] / (2 * math.pi), y0 + (y1 - y0) * pt[1] / (2 * math.pi)
    ww, wh = max(0.55, w * (x1 - x0)), max(0.55, ws * (y1 - y0))
    qx, qy = lerp(px, 0.5 * (x0 + x1), w), lerp(py, 0.5 * (y0 + y1), ws)
    k = on(t, c_feed, 0.5) * q
    ax.add_patch(mp.Rectangle((qx - ww / 2, qy - wh / 2), ww, wh, fc='none', ec=WHITE, lw=3.4, alpha=a * k, zorder=5))
    txt(ui, 0.5 * (x0 + x1), y0 - 0.45, 'all the way round', a * q * on(t, c_all - 0.1, 0.4), size=26, color=WHITE, ha='center', slide=0)
    txt(ui, x0 - 0.35, 0.5 * (y0 + y1), 'one beat', a * q * on(t, c_beat - 0.1, 0.4), size=26, color=WHITE, ha='center', rotation=90, slide=0)
    # the meter: the value in the window, and what friction can take
    mx, my, mh = 11.6, 3.7, 2.0
    ax.plot([mx, mx], [my - 1.45 * mh, my + 2.0 * mh], color=DIM, lw=2.4, alpha=a * q)
    ax.plot([mx - 0.3, mx + 0.3], [my, my], color=GREY, lw=2, alpha=a * q)
    v = float(stretch_map(np.array([[pt[0]]]), np.array([[pt[1]]]), w, ws)[0, 0])
    fy = my + mh * FRICTION
    fr = on(t, c_left, 0.6)
    ax.add_patch(mp.Rectangle((mx - 1.5, my - 1.45 * mh), 3.0, (fy - my + 1.45 * mh) * fr, color=TEAL, alpha=0.16 * a * q, lw=0))
    ax.plot([mx - 1.5, mx + 1.5], [fy, fy], color=TEAL, lw=3.4 + 4 * pulse(t, c_fr - 0.1, 1.0), alpha=a * q * fr)
    # a bar from nothing to the value: red feeds, blue starves
    col = RED if v > 0.02 else BLUE
    col = mix(col, GOLD, min(w, ws))
    ax.add_patch(mp.Rectangle((mx - 0.24, my + min(0, mh * v)), 0.48, abs(mh * v), color=col, alpha=0.75 * a * k, lw=0, zorder=4))
    glowdot(ax, mx, my + mh * v, col, a * k, ms=16, zorder=6)
    txt(ui, mx + 1.7, fy, 'friction', a * q * on(t, c_left + 0.2, 0.5), size=30, color=TEAL, slide=0)
    ex = 1 - on(t, c_av - 0.2, 0.5)
    txt(ui, mx + 0.6, my + 1.35 * mh, 'feeds', a * q * ex * on(t, c_here - 0.1, 0.4) * (1 - 0.6 * m), size=32, color=RED, slide=0)
    txt(ui, mx + 0.6, my - 1.0 * mh, 'starves', a * q * ex * on(t, c_there - 0.1, 0.4), size=32, color=BLUE, slide=0)
    txt(ui, 15.4, 8.35, 'illustration', a * q, size=20, color=GREY, ha='right', slide=0)


MAPBOX = (1.6, 8.8, 1.75, 7.35)


def plaquette(ax, ui, t, B):
    c_four, c_tug, c_av, c_gave, c_more, c_range = (cue(B, 6, w) for w in ('the four', 'tug with', 'Averaged', 'they gave', 'more than', 'the range'))
    a = on(t, B.s(6) - 0.1, 0.5) * (1 - on(t, B.s(7) - 0.1, 0.6))
    if a <= 0:
        return
    w = on(t, c_av - 0.1, 1.2)
    sq = on(t, B.s(6) + 0.1, 1.1)                  # the window of the last picture becomes a square of the grid
    h = 2.0
    x0_, x1_, y0_, y1_ = MAPBOX
    xa_, xb_, ya_, yb_ = lerp(x0_, 4.2 - h, sq), lerp(x1_, 4.2 + h, sq), lerp(y0_, 4.6 - h, sq), lerp(y1_, 4.6 + h, sq)
    P = [(xa_, ya_), (xb_, ya_), (xb_, yb_), (xa_, yb_)]
    ax.add_patch(mp.Rectangle((xa_, ya_), xb_ - xa_, yb_ - ya_, color=mix('#12151f', GOLD, 0.35 * w), alpha=0.8 * a, lw=0, zorder=2))
    lat = a * on(t, cue(B, 6, "In the") - 0.2, 0.4)                       # the grid this square belongs to
    L_ = on(t, cue(B, 6, "In the") - 0.2, 1.3)
    if lat > 0:
        for z in (2.2, 6.2):
            for sg, e in ((1, 8.1), (-1, 1.1)):
                y = 4.6 + 2.0 * sg
                ax.plot([z, z], [y, lerp(y, e, L_)], color=DIM, lw=3, alpha=0.8 * lat, zorder=1)
        for z in (2.6, 6.6):
            for sg, e in ((1, 7.6), (-1, 0.8)):
                x = 4.2 + 2.0 * sg
                ax.plot([x, lerp(x, e, L_)], [z, z], color=DIM, lw=3, alpha=0.8 * lat, zorder=1)
    mid = []
    for k in range(4):
        (xa, ya), (xb, yb) = P[k], P[(k + 1) % 4]
        lit = pulse(t, c_four - 0.1 + 0.28 * k, 0.6)                     # the four links, one by one
        glow(ax, [xa, xb], [ya, yb], mix(WHITE, YELLOW, lit), a, lw=lerp(3.4, 6, sq) + 5 * lit, r=1 + int(lit > 0.1), zorder=4)
        ax.plot([xa], [ya], 'o', ms=14 * sq + 0.1, color=WHITE, alpha=a, zorder=5, mec='none')
        mid.append(((xa + xb) / 2, (ya + yb) / 2))
    pl = on(t, c_tug - 0.3, 0.6)
    n = 0
    for i in range(4):                             # the six pairs of links, each pulling with a sign that keeps changing
        for j in range(i + 1, 4):
            v = (math.sin((1.7 + 0.31 * n) * (t - B.s(6)) + 2.1 * n) + 0.25) * (1 - w) + 0.18 * w
            n += 1
            (xa, ya), (xb, yb) = mid[i], mid[j]
            bow = 0.32 if (j - i) == 2 and i == 0 else -0.32 if (j - i) == 2 else 0.0
            u = np.linspace(0, 1, 30)
            nx, ny = -(yb - ya), xb - xa
            ln = math.hypot(nx, ny)
            x = xa + (xb - xa) * u + bow * nx / ln * np.sin(math.pi * u)
            y = ya + (yb - ya) * u + bow * ny / ln * np.sin(math.pi * u)
            glow(ax, x, y, mix(RED if v > 0 else BLUE, GOLD, w), a * pl, lw=1.4 + 5.5 * abs(v), r=2, zorder=3)
    # the range of couplings where the project proves a gap: before, and after averaging
    x0, x1 = 8.3, 14.6
    X = lambda b: x0 + (x1 - x0) * b / 0.4
    g = a * on(t, c_gave - 0.3, 0.6)
    e1, e2 = on(t, c_gave - 0.2, 0.7), on(t, c_more - 0.5, c_range - c_more + 0.6)
    for y, b, e, lab in ((3.35, 1 / 8, e1, r'$\frac{1}{8}$'), (5.0, 2 / 5, e2, r'$\frac{2}{5}$')):
        if e <= 0:
            continue
        ax.plot([x0, x0], [y - 0.35, y + 0.35], color=GREY, lw=2, alpha=g)
        glow(ax, [X(0), X(b * e)], [y, y], GREEN if b > 0.2 else GREY, g, lw=14, r=2)
        txt(ui, X(b * e) + 0.35, y, lab, g * on(e, 0.8, 0.2), size=36, color=WHITE, slide=0)
    txt(ui, x0, 4.02, 'before', g * e1, size=26, color=GREY, slide=0)
    txt(ui, x0, 5.75, 'averaged first', g * on(e2, 0.05, 0.3), size=26, color=GREEN, slide=0)
    txt(ui, x0, 7.2, 'gap proved on the lattice, SU(2)', g, size=28, color=GREEN, slide=0)
    txt(ui, x0, 2.3, 'bar: how far from strong coupling', g, size=22, color=GREY, slide=0)


# ------------------------------------------------------------------------------------------------------- beats 7 and 8: one count

LEV = [(0.36, 0.52), (0.24, 0.03)]               # log stretch of two axes: start and rate; the third makes the volume stay
THR = (0.07, 0.30)                               # log of the shell: start and rate


def counting(ax, ui, t, B):
    a = on(t, B.s(7) - 0.1, 0.7)
    if a <= 0:
        return
    c_ball, c_shell, c_count, c_that, c_meet, c_if, c_nev = (cue(B, 7, w) for w in ('Stretch a', 'inside a', 'count the', 'That count', 'meets the', 'If the shell',
                                                                                  'never rises'))
    c_lev, c_one, c_gap, c_wh, c_open, c_so, c_oth, c_way = (cue(B, 8, w) for w in ('energy levels', 'stays at', 'is the Yang', 'Whether the', 'open', 'So fluids',
                                                                                  'The other', 'the way'))
    sc = (LEV[1][0] - THR[0]) / (THR[1] - LEV[1][1])                       # when a direction meets the shell
    s = keyed(t, [(c_ball - 0.1, 0.0), (c_count + 0.4, 0.22), (c_meet + 0.35, sc), (c_nev + 0.6, 1.40), (B.e(7) + 0.4, 1.55)])
    g = on(t, B.s(8) - 0.1, 1.1)                   # the third length leaves, the levels stay; the gauge field starts with one level above
    back = on(t, c_so - 0.1, 0.9)                  # the two pictures again side by side: one method
    end = on(t, c_oth - 0.1, 1.2)
    fin = 1 - on(t, c_oth - 0.3, 0.7)
    lev = [LEV[0], (lerp(LEV[1][0], -0.12, g), lerp(LEV[1][1], 0.10, g))]
    ls = [c + r_ * s for c, r_ in LEV]
    ls.append(-sum(ls))
    wl = THR[0] + THR[1] * s
    mv = on(t, c_that - 0.3, 1.0)                  # the ball makes room for its graph
    see = max(1 - g, back) * fin
    if see > 0:
        S = Scene3(rot3(0.75 + 0.55 * math.sin(0.35 * (t - B.s(7)) - 0.5), 0.28), lerp(8.0, 4.0, mv), 4.6, lerp(1.85, 1.10, ease(s / 1.55)), persp=0.03)
        u, v = np.meshgrid(np.linspace(0, 2 * math.pi, 57), np.linspace(0, math.pi, 37))
        A_ = [math.exp(x) for x in ls]
        X, Y, Z = A_[0] * np.cos(u) * np.sin(v), A_[1] * np.cos(v), A_[2] * np.sin(u) * np.sin(v)
        r = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
        rq = 0.25 * (r[:-1, :-1] + r[1:, :-1] + r[:-1, 1:] + r[1:, 1:])
        sh = on(t, c_shell - 0.1, 0.8)
        m = np.clip((rq - math.exp(wl)) / 0.03, 0, 1)[..., None] * sh
        S.surface(X, Y, Z, BLUE, colors=rgb(BLUE) * (1 - m) + rgb(RED) * m)
        S.draw(ax, a * see, zorder=3)
        if sh > 0:
            S2 = Scene3(S.R, S.cx, S.cy, S.sc, persp=0.03)
            S2.ball((0, 0, 0), math.exp(wl) * (0.6 + 0.4 * sh), YELLOW, a=0.13, n=16)
            S2.draw(ax, a * see * sh, zorder=4)
        ct = on(t, c_count - 0.1, 0.5) * see * a
        if ct > 0:                                 # the three directions themselves
            for k in range(3):
                e = np.zeros(3)
                e[k] = 1
                out_ = ls[k] > wl
                for sg in (-1, 1):
                    p, q = S.project(np.array([sg * e * A_[k], sg * e * A_[k] * 1.0 + sg * e * 0.55 / S.sc]))
                    front = (S.R @ (sg * e))[2] > -0.35 or k < 2
                    al = ct * (1.0 if front else 0.0) * (1 if out_ else 0.55)
                    if math.hypot(q[0] - p[0], q[1] - p[1]) > 0.08:
                        arrow(ax, p[0], p[1], q[0], q[1], al, RED if out_ else WHITE, lw=4.5 if out_ else 2.6, head=24 if out_ else 16, zorder=6)
        cnt = 2 if s < sc else 1
        hop = pulse(t, c_meet + 0.35, 0.8)
        cxn = lerp(8.0, 4.0, mv)
        formula(ui, cxn, 1.05, [('poking out: ', GREY), (str(cnt), RED)], ct * (1 - back) * (1 - g), size=34 + 10 * hop)
    # the same three numbers against time
    sh = lerp(0.0, -4.2, g * (1 - back))
    x0, x1 = 9.2 + sh, 14.6 + sh + 2.2 * g * (1 - back)
    Xf = lambda q: x0 + (x1 - x0) * q / 1.55
    Yf = lambda y: 4.5 + 2.35 * y
    b = a * mv
    q = np.linspace(0, s if g == 0 else 1.55, 60)
    cols = (GREEN, BLUE, BLUE)
    for k in range(3):
        third = 1 - g if k == 2 else 1.0
        yy = (lev[k][0] + lev[k][1] * q) if k < 2 else -(lev[0][0] + lev[1][0] + (lev[0][1] + lev[1][1]) * q)
        above = yy > THR[0] + THR[1] * q
        for m, c in ((above, RED), (~above, BLUE)):
            if m.any():
                z = np.where(m, yy, np.nan)
                glow(ax, Xf(q), Yf(z), mix(c, cols[k], g), b * fin * third, lw=4, r=2)
        glowdot(ax, Xf(q[-1]), Yf(yy[-1]), mix(RED if above[-1] else BLUE, cols[k], g), b * fin * third, ms=10)
        if k < 2:
            txt(ui, Xf(1.55) + 0.3, Yf(lev[k][0] + lev[k][1] * 1.55), ('the vacuum', 'next level')[k], b * g * fin * (1 - back), size=28, color=cols[k], slide=0)
    # the shell's own line; at the end it becomes a beam, and the beam four of them
    yy = THR[0] + THR[1] * q
    steep = pulse(t, c_if + 0.2, 1.6)
    if end <= 0:
        glow(ax, Xf(q), Yf(yy), YELLOW, b, lw=4 + 4 * steep + 3 * pulse(t, c_so, 1.4), r=2, zorder=5)
    txt(ui, Xf(0) - 0.05, Yf(THR[0]) - 0.45, 'the shell', b * (1 - g), size=28, color=YELLOW, ha='left', slide=0)
    txt(ui, Xf(0) - 0.25, Yf(THR[0]) - 0.05, 'threshold', b * g * fin * (1 - back), size=28, color=YELLOW, ha='right', slide=0)
    ax.text(x0 - 0.55, 4.5, 'length of each direction', color=GREY, fontsize=22, rotation=90, ha='center', va='center', alpha=b * (1 - g))
    if s > sc:
        k = ease((s - sc) / 0.12)
        ax.plot([Xf(sc)], [Yf(THR[0] + THR[1] * sc)], 'o', ms=lerp(38, 20, k) + 10 * steep, mfc='none', mec=WHITE, mew=3, alpha=b * fin * (1 - g), zorder=7)
    one = b * g * fin * on(t, c_one - 0.1, 0.4) * (1 - back)
    formula(ui, 8.0, 7.75, [('above the threshold: ', GREY), ('1', GREEN)], one * (1 - on(t, c_wh, 0.5)), size=30 + 6 * pulse(t, c_one, 0.8))
    gap = g * fin * on(t, c_gap - 0.1, 0.5) * (1 - back)
    if gap > 0:
        x = Xf(1.42)
        ya, yb = Yf(LEV[0][0] + LEV[0][1] * 1.42), Yf(lev[1][0] + lev[1][1] * 1.42)
        ax.add_patch(mp.FancyArrowPatch((x, yb + 0.08), (x, ya - 0.08), arrowstyle='<|-|>', mutation_scale=24, lw=3.4, color=GOLD, alpha=gap, shrinkA=0, shrinkB=0, zorder=6))
        txt(ui, x - 0.25, 0.74 * ya + 0.26 * yb, 'gap', gap, size=32, color=GOLD, ha='right', slide=0)
    txt(ui, 1.4, 1.35, 'higher: dies away more slowly', g * fin * on(t, B.s(8) + 0.6, 0.6) * (1 - on(t, c_gap - 0.2, 0.5)), size=24, color=GREY, slide=0)
    c_ev = cue(B, 8, 'on every')
    sw = (t - c_ev + 0.1) / (c_wh - c_ev)                                  # checked at one step after another: always one above
    if 0 < sw < 1 and g > 0.9:
        w_ = 1.55 * ease(sw)
        x = Xf(w_)
        ax.plot([x, x], [Yf(-0.45), Yf(1.05)], color=GREY, lw=2, alpha=one, zorder=2)
        glowdot(ax, x, Yf(LEV[0][0] + LEV[0][1] * w_), GREEN, one, ms=14, zorder=7)
    bad = g * fin * on(t, c_wh - 0.1, 0.4) * (1 - back)                    # what is not excluded for the gauge field
    if bad > 0:
        z = np.linspace(0, 1, 60)
        x = Xf(0.45) + (Xf(1.25) - Xf(0.45)) * z
        y = Yf(-0.50) + (Yf(0.55) - Yf(-0.50)) * z ** 1.3
        n_ = int(60 * on(t, c_wh, c_open - c_wh + 0.2)) + 1
        ax.plot(x[:n_], y[:n_], color=RED, lw=4, ls=(0, (4, 3)), alpha=bad, zorder=6)
        glowdot(ax, x[min(59, n_ - 1)], y[min(59, n_ - 1)], RED, bad, ms=12, zorder=7)
        txt(ui, Xf(0.75), Yf(-0.62), 'can this happen?', bad, size=28, color=RED, slide=0)
        txt(ui, Xf(0.75), Yf(-0.92), 'open', g * fin * on(t, c_open - 0.1, 0.4) * (1 - back), size=36, color=RED, slide=0)
    if end > 0:
        four = on(t, c_way - 0.3, 1.0)
        w0 = 0.16 * math.exp(-1.0 * max(0.0, t - c_oth - 1.0)) * math.cos(2.8 * (t - c_oth - 1.0)) * end * (1 - four)
        z = np.linspace(-1, 1, 60)
        for i in range(4):                         # a quarter of the beam each, until there are four
            Lx, Ly = 8.0 + 7.6 * (np.linspace(i, i + 1, 60) / 4 - 0.5), np.full(60, 4.4)
            Ly = Ly + (Lx - 8.0) * w0
            Qx, Qy = 2.2 + 3.87 * i + 1.6 * z, np.full(60, 3.95)
            if end < 1:
                q0 = np.linspace(1.55 * i / 4, 1.55 * (i + 1) / 4, 60)
                Lx, Ly = Xf(q0) * (1 - end) + Lx * end, Yf(THR[0] + THR[1] * q0) * (1 - end) + Ly * end
            glow(ax, lerp(Lx, Qx, four), lerp(Ly, Qy, four), mix(YELLOW, WHITE, four), a, lw=lerp(4, 2.6, four), r=2 if four < 1 else 1, zorder=5)
            px, py = lerp(8.0, 2.2 + 3.87 * i, four), lerp(4.4, 3.95, four)
            w_, h_ = lerp(0.45, 0.2, four), lerp(0.75, 0.42, four)
            ax.add_patch(mp.Polygon([(px - w_, py - h_), (px + w_, py - h_), (px, py)], closed=True, color=GREY, alpha=end * a, zorder=3))


def draw(fig, t, B):
    carry(fig, 'p2_yangmills', t)
    ax = cam(fig, zorder=0)
    ui = cam(fig, zorder=10)
    heading(ui, 'How do you follow something to infinity?', on(t, 0.8, 0.6) * (1 - on(t, B.s(1) - 0.2, 0.5)), size=28)
    txt(ui, 0.6, 8.35, 'claimed, still being checked', on(t, B.s(1) + 0.2, 0.6) * (1 - on(t, B.s(6) - 0.2, 0.5)), size=24, color=YELLOW, slide=0)
    if t < B.s(4):
        camera(ax, ui, t, B)
    if B.on(3):
        tube_(ax, ui, t, B)
    if t > B.s(5) - 0.1:
        averaging(ax, ui, t, B)
    if t > B.s(6) - 0.1:
        plaquette(ax, ui, t, B)
    if t > B.s(7) - 0.1:
        counting(ax, ui, t, B)
    for x in (ax, ui):
        x.set_xlim(0, 16)
        x.set_ylim(0, 9)


