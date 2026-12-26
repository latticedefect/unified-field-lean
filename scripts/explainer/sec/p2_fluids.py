"""Follow the collapse. How one proves that a flow becomes infinite when no computer can follow it to the end: zoom in exactly as fast as it
collapses, and the endless collapse is a short loop; hold on to the loop; average the term with no sign before friction has to absorb it. Two of
the ideas are at work in the project's gauge theory: that averaging, and one count that can only change at a crossing.

Claims:
- On a camera that zooms at the collapse rate the flow repeats: two sets of nineteen waves turn against each other by one arm in each period of
  logarithmic time -> claimed, unreviewed (Alpoege and Buckmaster, 20 November 2026), as read in arXiv:2612.09131, section 11; the symmetry
  W(s + P, y) = R W(s, R^-1 y) is TurnedPeriod in Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean:350
- The arms on screen -> illustration with that symmetry (sec/p1_fluids.py, arms_rgb), not their profile
- An exact loop lies near the computed one, by certified error bounds; the certificate is not public -> claimed; their repository's README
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
- Neither statement says anything about solutions of Navier-Stokes; the join with the rest is by method, and the proof does not end on the balance
Changed from the last cut: it drew a curve in a tube with no reason why a proof could follow a collapse, and took the profile for a steady one. The
profile repeats with a turn. OpenAI's engineered force and its spiralling core belong to another construction and are not used here.
"""
from kit import *
from sec.p1_fluids import arms_rgb, grid, heat, HOT, ARMS, STEP

TITLE = 'Follow the collapse'
BEATS = [
    "How could anyone prove that a flow becomes infinite? A computer can follow the claimed collapse for a while. But soon the heart of the "
    "whirl is smaller than one square of its grid.",
    ("So zoom in, exactly as fast as the flow collapses. On that camera nothing runs away. Two sets of waves turn against each other, and after "
     "one beat, every arm stands where its neighbour stood.", 1.5),
    "The endless collapse has become one short loop of film. A computer can find a loop, and a proof can hold on to it.",
    "The computed loop is only almost right. So they bound every error, and claim that an exact loop lies close by, inside a thin tube. The file "
    "behind that step is not public yet.",
    "Then a real flow has to fall in step. Most wobbles die away, a few grow. Start a little high and you drift off above, a little low and you "
    "drift off below. So somewhere in between is a start that stays.",
    ("The danger is that stretching feeds the wobbles. Here it feeds them, there it starves them. So they average it first, over one beat and all the "
     "way round. What is left, they claim, is small enough for friction to absorb.", 0.5),
    "That idea has travelled. In the project's gauge theory, the four links of a square tug with no fixed sign. Averaged first, they gave a gap on "
    "the lattice over more than three times the range it had before.",
    "One counting argument serves both worlds. Stretch a ball of water inside a growing shell, and count the directions that poke out. That count "
    "changes only when a direction meets the shell. If the shell grows faster there, the count never rises.",
    ("Count energy levels instead. A count that stays at one, on every finer grid, is the Yang–Mills gap. Whether the levels always pass that test is "
     "open. So fluids join this story by method. The other proofs share more: the way they end.", 0.0,
     "Count energy levels instead. A count that stays at one, on every finer grid, is the Yang Mills gap. Whether the levels always pass that test is "
     "open. So fluids join this story by method. The other proofs share more: the way they end."),
]


# ------------------------------------------------------------------------------------------------------ beats 0 to 2: the camera

BEAT = 3.4                                       # seconds of one repeat on the zooming camera


N1 = 8                                           # halvings of the time left when the core (6.7 sqrt(tau) wide) is inside one square (0.8)


def log_time(t, B):
    """s = -log(time left): first ordinary time runs, then s itself runs at a steady pace."""
    t0, t1 = B.s(0) + 0.8, B.s(0) + 6.6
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
    out = B.q(2, 0.0, 1.6)
    a = B.a(0, 1.0) * (1 - B.q(2, 0.9, 0.8))
    if a > 0:
        s = log_time(t, B)
        k = B.q(1, 0.6, 3.0)
        lay = B.q(1, 3.4, 1.2)                     # make room for the outside view
        cx, cy, hw, hh = lerp(8.0, 5.6, lay), CY, lerp(7.4, 4.9, lay), lerp(3.35, 3.55, lay)
        im = view(s, k, half=(hw, hh))
        X, Y = grid(im.shape[1], im.shape[0], -1, 1, -1, 1)
        al = np.clip((1.05 - np.hypot(X, Y)) / 0.22, 0, 1) * a
        sc = lerp(1.0, 0.16, out)
        px, py = lerp(cx, 8.0, out), lerp(cy, 4.4 + 2.85, out)
        ax.imshow(np.concatenate([im, al[..., None]], axis=2), extent=(px - hw * sc, px + hw * sc, py - hh * sc, py + hh * sc), origin='lower', zorder=2,
                  interpolation='bilinear')
        gr = B.q(0, 2.6, 1.0) * (1 - B.q(1, 0.9, 1.2))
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
            mid = c * mag
            ax.add_patch(mp.Rectangle((8 - mid / 2, CY - mid / 2), mid, mid, fc='none', ec=RED, lw=3, alpha=gr * B.q(0, 6.6, 0.6), zorder=5))
            txt(ui, 8.0, 0.82, 'the heart of the whirl, inside one square', gr * B.q(0, 6.9, 0.7), size=22, color=RED, ha='center', slide=0)
        b = ease((lay - 0.7) / 0.3) * (1 - B.q(2, 0.0, 0.7))
        if b > 0:                                  # one arm followed in each wave, and the view from outside
            fr = ((s / STEP) - N1)
            r = 2.45
            n0 = math.floor(fr)
            for sg, c_, r_ in ((1, GOLD, r), (-1, WHITE, r * 1.3)):
                A = 4 * math.pi / STEP
                th0 = -sg * A * 0.5 * math.log((r_ * WIDE / 6.0) ** 2 + 0.18) / ARMS      # the crest of this wave at that radius
                th = th0 + 2 * math.pi / ARMS * np.linspace(min(fr, n0 + 0.0), fr, 30) * sg
                x, y = cx + r_ * np.cos(th), cy + r_ * np.sin(th)
                for m_ in range(ARMS):
                    q = th0 + 2 * math.pi * m_ / ARMS
                    ax.plot([cx + r_ * math.cos(q)], [cy + r_ * math.sin(q)], 'o', ms=4, color=c_, alpha=0.35 * b, mec='none', zorder=6)
                glow(ax, x, y, c_, b, lw=3, r=2, zorder=7)
                glowdot(ax, x[-1], y[-1], c_, b, ms=11, zorder=8)
            # outside: the same moment without the zoom; the square is what the camera sees
            lx, ly, L = 13.35, 5.2, 1.95
            Xs, Ys = grid(220, 220, -L, L, -L, L)
            big = 2.0 ** (0.5 * (fr % 1.0))
            im3 = arms_rgb(Xs * 1.0, Ys * 1.0, 2.0 ** -(4 + fr % 1.0), r0=6.0, px=2 * L / 220 * 1.0)
            al = np.clip((L - np.hypot(Xs, Ys)) / 0.12, 0, 1) * b
            ax.imshow(np.concatenate([im3, al[..., None]], axis=2), extent=(lx - L, lx + L, ly - L, ly + L), origin='lower', zorder=2, interpolation='bilinear')
            for j in range(5):
                f_ = 1.55 / big * 2.0 ** (-0.5 * (j - 1))
                if f_ < 1.6:
                    ax.add_patch(mp.Rectangle((lx - f_, ly - f_ * hh / hw), 2 * f_, 2 * f_ * hh / hw, fc='none', ec=GOLD if j == 1 else GREY, lw=2.4 if j == 1 else 0.9,
                                              alpha=b * (0.95 if j == 1 else 0.35 * min(1, 1.6 - f_ + 0.4)), zorder=6))
            txt(ui, lx, 2.75, 'from outside,', b, size=20, color=GREY, ha='center', slide=0)
            txt(ui, lx, 2.32, 'the camera shrinks', b, size=20, color=GREY, ha='center', slide=0)
            txt(ui, 5.6, 0.82, 'on the zooming camera', b, size=20, color=GREY, ha='center', slide=0)
        txt(ui, 15.4, 8.35, 'drawn from its symmetry only', B.q(0, 0.8, 1) * (1 - out), size=18, color=GREY, ha='right', slide=0)
    # beat 2: one repeat as a loop of film
    c = B.q(2, 0.9, 1.0) * (1 - B.q(3, 0.6, 1.0))
    if c > 0:
        n, R = 11, 2.85
        roll = -2 * math.pi * (t - B.s(2)) / 11.0
        shr = B.q(3, 0.0, 1.4)
        th = np.linspace(0, 2 * math.pi, 200)
        for dr in (-0.86, 0.86):
            ax.plot(8 + (R + dr * (1 - shr)) * 1.32 * np.cos(th), 4.4 + (R + dr * (1 - shr)) * np.sin(th), color=DIM, lw=1.6, alpha=c, zorder=1)
        for k in range(n):
            q = math.pi / 2 - 2 * math.pi * (k + 0.0) / n + roll
            u = ease(B.q(2, 0.9 + 0.12 * k, 0.8))
            x, y, h = 8 + R * 1.32 * math.cos(q), 4.4 + R * math.sin(q), 0.74 * (1 - shr) * u
            if h > 0.02:
                ax.imshow(np.concatenate([film(k, n)[..., :3], film(k, n)[..., 3:] * c], axis=2), extent=(x - h, x + h, y - h, y + h), origin='lower', zorder=3)
        q0 = math.pi / 2 + 2 * math.pi * 0.5 / n + roll
        x, y = 8 + R * 1.32 * math.cos(q0), 4.4 + R * math.sin(q0)
        nx, ny = math.cos(q0) * 1.0, math.sin(q0) * 1.0
        e = c * B.q(2, 2.9, 0.8) * (1 - shr)
        ax.plot([x - nx * 0.8, x + nx * 0.95], [y - ny * 0.8, y + ny * 0.95], color=GOLD, lw=3, alpha=e, zorder=6)
        txt(ui, 8.0, 4.68, 'the last frame is the first again,', e, size=20, color=GOLD, ha='center', slide=0)
        txt(ui, 8.0, 4.22, "every arm in its neighbour's place", e, size=20, color=GOLD, ha='center', slide=0)


# ------------------------------------------------------------------------------------------------------------ beats 3 and 4: the tube

def tube_(ax, ui, t, B):
    a = B.q(3, 0.7, 1.0) * (1 - B.q(4, 0.0, 1.2))
    if a > 0:
        th = np.linspace(0, 2 * math.pi, 181)[:-1]
        S = Scene3(rot3(0.25 + 0.05 * (t - B.s(3)), 0.95), 8.0, 4.4, 1.0, persp=0.03)
        exact = np.column_stack([3.75 * np.cos(th), 0.45 * np.sin(2 * th), 3.75 * np.sin(th)])
        wob = 0.17 * np.column_stack([np.cos(5 * th) * np.cos(th), np.sin(7 * th + 1), np.cos(5 * th) * np.sin(th)])
        S.tube(exact + wob, 0.05, BLUE, sides=6)
        g = B.q(3, 4.6, 1.2)
        S.draw(ax, a, zorder=3)
        if g > 0:
            S2 = Scene3(S.R, S.cx, S.cy, S.sc, persp=0.03)
            S2.tube(exact, 0.075, GOLD, sides=8)
            S2.draw(ax, a * g, zorder=5)
        w = B.q(3, 2.4, 1.4)
        if w > 0:
            S3 = Scene3(S.R, S.cx, S.cy, S.sc, persp=0.03)
            S3.tube(exact, lerp(1.1, 0.42, w), TEAL, a=0.16, sides=18)
            S3.draw(ax, a * w * 1.6, zorder=6)
        txt(ui, 1.0, 7.3, 'the computed loop', a * B.q(3, 1.0, 0.8), size=22, color=BLUE, slide=0)
        txt(ui, 1.0, 6.8, 'every error bounded', a * w, size=22, color=TEAL, slide=0)
        txt(ui, 1.0, 6.3, 'an exact loop inside', a * g, size=22, color=GOLD, slide=0)
    b = B.q(4, 0.5, 1.0) * (1 - B.q(5, 0.0, 0.7))
    if b > 0:                                      # the tube unrolled along time: d' = m d + a wobble that dies
        L4 = B.e(4) - B.s(4)
        x0, x1, y0, H = 2.0, 14.6, 4.4, 1.55
        mu, damp, w0 = 0.62, 0.75, 0.52
        tt = np.linspace(0, 7, 300)
        X = x0 + (x1 - x0) * tt / 7
        ax.fill_between([x0, x1], y0 - H, y0 + H, color=TEAL, alpha=0.13 * b, lw=0)
        for s_ in (-1, 1):
            ax.plot([x0, x1], [y0 + s_ * H] * 2, color=TEAL, lw=1.8, alpha=0.8 * b)
        ax.plot([x0, x1], [y0, y0], color=GOLD, lw=2.2, alpha=0.55 * b, ls=(0, (6, 5)))
        grow = B.q(4, 1.2, 5.0)
        lines = list(np.linspace(-0.62, 0.62, 9))
        def path(d):
            return d * np.exp(mu * tt) + w0 * np.exp(-damp * tt) * np.cos(4.2 * tt)
        def one(d, p, lw, al, col=None):
            y = path(d)
            m = tt <= 7 * p
            stop = np.nonzero(np.abs(y) > H * 1.9)[0]
            if len(stop):
                m &= tt <= tt[stop[0]]
            c_ = col or RED
            inside = np.abs(y) <= H
            k = len(tt) if inside.all() else int(np.nonzero(~inside & (tt > 0.8))[0][0]) if (~inside & (tt > 0.8)).any() else len(tt)
            i1 = np.nonzero(m)[0][-1] + 1 if m.any() else 0
            ax.plot(X[:min(k, i1)], y0 + y[:min(k, i1)], color=col or WHITE, lw=lw, alpha=al)
            if i1 > k:
                ax.plot(X[k - 1:i1], y0 + y[k - 1:i1], color=c_, lw=lw, alpha=al)
        later = B.q(4, 0.60 * L4, 0.8)
        for d in lines:
            if abs(d) > 1e-9:
                one(d, grow, 1.8, b * lerp(0.85, 0.28, later))
                ax.plot([X[0]], [y0 + d + w0], 'o', ms=6, color=WHITE, alpha=b * lerp(0.9, 0.35, later), mec='none')
        for j in range(7):                         # close in from both sides
            u = B.q(4, 0.60 * L4 + 0.38 * j, 0.9)
            for s_ in (-1, 1):
                if u > 0:
                    one(s_ * 0.155 * 2.0 ** -(j + 1), u, 1.6, 0.6 * b, None)
        g = B.q(4, 0.80 * L4, 1.6)
        if g > 0:
            m = tt <= 7 * g
            glow(ax, X[m], y0 + path(0)[m], GOLD, b, lw=3.4)
            glowdot(ax, X[0], y0 + w0, GOLD, b)
        txt(ui, x0, 1.95, 'start', b, size=20, color=GREY, ha='center', slide=0)
        txt(ui, x1, 1.95, 'later', b, size=20, color=GREY, ha='right', slide=0)
        txt(ui, 14.6, 7.85, 'drifts off above', b * B.q(4, 0.42 * L4, 0.8), size=20, color=RED, ha='right', slide=0)
        txt(ui, 14.6, 0.98, 'drifts off below', b * B.q(4, 0.52 * L4, 0.8), size=20, color=RED, ha='right', slide=0)
        txt(ui, 1.55, y0, 'the loop', b, size=20, color=GOLD, ha='right', slide=0)


# ------------------------------------------------------------------------------------------- beats 5 and 6: average first, then absorb

MODES = [(3, 1, 0.4, 0.42), (-2, 2, 2.1, 0.40), (5, -1, 1.0, 0.36), (1, 3, 0.2, 0.30), (-4, -2, 4.0, 0.30)]      # angle, time, phase, size
MEAN, FRICTION = 0.22, 0.62


def stretch_map(TH, SS, w):
    """An illustrative stretching rate over the angle and the time in one period, averaged over a window that is a share w of each."""
    f = np.full(np.broadcast(TH, SS).shape, MEAN)
    for k, n, p, c in MODES:
        f = f + c * np.sinc(k * w) * np.sinc(n * w) * np.cos(k * TH + n * SS + p)
    return f


def averaging(ax, ui, t, B):
    a = B.q(5, 0.3, 0.8) * (1 - B.q(6, 0.0, 0.7))
    if a <= 0:
        return
    L = B.e(5) - B.s(5)
    w = B.q(5, 0.38 * L, 0.42 * L)
    x0, x1, y0, y1 = 1.5, 8.7, 1.75, 7.35
    TH, SS = grid(260, 200, 0, 2 * math.pi, 0, 2 * math.pi)
    f = stretch_map(TH, SS, w)
    u = np.clip(f / 1.5, -1, 1)[..., None]
    bg = rgb('#12151f')
    im = np.where(u > 0, bg + (rgb(RED) - bg) * np.abs(u), bg + (rgb(BLUE) - bg) * np.abs(u))
    ax.imshow(im, extent=(x0, x1, y0, y1), origin='lower', aspect='auto', alpha=a, zorder=2, interpolation='bilinear')
    ax.add_patch(mp.Rectangle((x0, y0), x1 - x0, y1 - y0, fc='none', ec=DIM, lw=1.5, alpha=a, zorder=3))
    txt(ui, 5.1, 1.35, 'all the way round', a, size=20, color=GREY, ha='center', slide=0)
    txt(ui, 1.2, 4.55, 'one beat', a, size=20, color=GREY, ha='center', rotation=90, slide=0)
    # a probe wanders over the map; the window opens around it
    pt = np.array([math.pi * (1 + 0.72 * math.sin(0.9 * (t - B.s(5)) + 0.4)), math.pi * (1 + 0.68 * math.sin(1.37 * (t - B.s(5)) + 1.1))])
    px, py = x0 + (x1 - x0) * pt[0] / (2 * math.pi), y0 + (y1 - y0) * pt[1] / (2 * math.pi)
    ww, wh = max(0.32, w * (x1 - x0)), max(0.32, w * (y1 - y0))
    qx, qy = lerp(px, 0.5 * (x0 + x1), w), lerp(py, 0.5 * (y0 + y1), w)
    ax.add_patch(mp.Rectangle((qx - ww / 2, qy - wh / 2), ww, wh, fc='none', ec=WHITE, lw=2.6, alpha=a, zorder=5))
    # the meter: the value in the window, the range over all windows, and what friction can take
    mx, my, mh = 12.0, 3.6, 2.0
    ax.plot([mx, mx], [my - 1.5 * mh, my + 2.05 * mh], color=DIM, lw=2, alpha=a)
    ax.plot([mx - 0.3, mx + 0.3], [my, my], color=GREY, lw=1.6, alpha=a)
    lo, hi = float(f.min()), float(f.max())
    ax.add_patch(mp.Rectangle((mx - 0.22, my + mh * lo), 0.44, mh * (hi - lo), color=GREY, alpha=0.35 * a, lw=0))
    v = float(stretch_map(np.array([[pt[0]]]), np.array([[pt[1]]]), w)[0, 0])
    over = v > FRICTION
    fy = my + mh * FRICTION
    ax.add_patch(mp.Rectangle((mx - 1.5, my - 1.5 * mh), 3.0, fy - my + 1.5 * mh, color=TEAL, alpha=0.10 * a, lw=0))
    ax.plot([mx - 1.5, mx + 1.5], [fy, fy], color=TEAL, lw=3, alpha=a)
    glowdot(ax, mx, my + mh * v, RED if over else (BLUE if v < 0 else GOLD), a, ms=14)
    txt(ui, mx + 1.65, fy, 'friction', a, size=22, color=TEAL, slide=0)
    txt(ui, mx - 0.5, my + 1.95 * mh, 'feeds the wobble', a, size=20, color=RED, ha='right', slide=0)
    txt(ui, mx - 0.5, my - 1.3 * mh, 'starves it', a, size=20, color=BLUE, ha='right', slide=0)
    txt(ui, mx + 0.45, my + mh * MEAN - 0.32, 'the average', a * ease((w - 0.85) / 0.15), size=22, color=GOLD, slide=0)
    txt(ui, 15.4, 8.35, 'illustration', a, size=18, color=GREY, ha='right', slide=0)


def plaquette(ax, ui, t, B):
    a = B.q(6, 0.4, 0.8) * (1 - B.q(7, 0.0, 0.7))
    if a <= 0:
        return
    L = B.e(6) - B.s(6)
    w = B.q(6, 0.52 * L, 0.16 * L)
    cx, cy, h = 4.2, 4.95, 2.0
    P = [(cx - h, cy - h), (cx + h, cy - h), (cx + h, cy + h), (cx - h, cy + h)]
    ax.add_patch(mp.Rectangle((cx - h, cy - h), 2 * h, 2 * h, color=mix('#12151f', GOLD, 0.35 * w), alpha=0.8 * a, lw=0, zorder=2))
    mid = []
    for k in range(4):
        (xa, ya), (xb, yb) = P[k], P[(k + 1) % 4]
        ax.plot([xa, xb], [ya, yb], color=WHITE, lw=6, alpha=a, zorder=4, solid_capstyle='round')
        ax.plot([xa], [ya], 'o', ms=13, color=WHITE, alpha=a, zorder=5, mec='none')
        mid.append(((xa + xb) / 2, (ya + yb) / 2))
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
            glow(ax, x, y, lerp_col(v, w), a, lw=1.2 + 4.5 * abs(v), r=2, zorder=3)
    # the range of couplings where the project proves a gap
    x0, x1, y = 8.3, 15.0, 5.0
    X = lambda b: x0 + (x1 - x0) * b / 0.5
    ax.plot([x0, x1 + 0.2], [y, y], color=DIM, lw=2.5, alpha=a)
    first, second = B.q(6, 2.0, 0.9), B.q(6, 0.66 * L, 0.18 * L)
    end = lerp(lerp(0, 1 / 8, first), 2 / 5, second)
    if end > 0:
        glow(ax, [X(0), X(end)], [y, y], GREEN, a, lw=9, r=2)
    for b, lab, on in ((1 / 8, r'$\frac{1}{8}$', first), (2 / 5, r'$\frac{2}{5}$', second)):
        ax.plot([X(b)] * 2, [y - 0.28, y + 0.28], color=WHITE, lw=2.4, alpha=a * on, zorder=6)
        txt(ui, X(b), y - 0.85, lab, a * on, size=30, color=WHITE, ha='center', slide=0)
    txt(ui, x0, y + 0.85, 'gap proved on the lattice, SU(2)', a * first, size=22, color=GREEN, slide=0)
    txt(ui, x0, y - 0.85, '0', a, size=24, color=GREY, ha='center', slide=0)
    txt(ui, 11.65, y - 1.75, 'how far from strong coupling', a, size=20, color=GREY, ha='center', slide=0)
    txt(ui, cx, 2.25, 'averaged round the square' if w > 0.5 else 'each pair at its worst', a * abs(2 * w - 1), size=22, color=GOLD if w > 0.5 else GREY, ha='center', slide=0)


def lerp_col(v, w):
    c = RED if v > 0 else BLUE
    return mix(c, GOLD, w)


# ------------------------------------------------------------------------------------------------------- beats 7 and 8: one count

LEV = [(0.36, 0.52), (0.24, 0.03)]               # log stretch of two axes: start and rate; the third makes the volume stay
THR = (0.07, 0.30)                               # log of the shell: start and rate


def counting(ax, ui, t, B):
    a = B.q(7, 0.4, 0.8)
    if a <= 0:
        return
    L7 = B.e(7) - B.s(7)
    s = 1.55 * B.q(7, 2.6, L7 - 3.4)
    g = B.q(8, 0.0, 1.2)                           # the drop leaves, the levels stay; the gauge field starts with one level above
    lev = [LEV[0], (lerp(LEV[1][0], -0.12, g), lerp(LEV[1][1], 0.10, g))]
    ls = [c + r * s for c, r in lev]
    ls.append(-sum(ls))
    wl = THR[0] + THR[1] * s
    end = B.q(8, 10.9, 1.5)
    if g < 1:
        S = Scene3(rot3(0.55 + 0.10 * (t - B.s(7)), 0.28), 4.3, 4.6, lerp(1.75, 1.18, ease(s / 1.55)), persp=0.03)
        u, v = np.meshgrid(np.linspace(0, 2 * math.pi, 57), np.linspace(0, math.pi, 37))
        ax_ = [math.exp(x) for x in ls]
        X, Y, Z = ax_[0] * np.cos(u) * np.sin(v), ax_[1] * np.cos(v), ax_[2] * np.sin(u) * np.sin(v)
        r = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
        rq = 0.25 * (r[:-1, :-1] + r[1:, :-1] + r[:-1, 1:] + r[1:, 1:])
        m = np.clip((rq - math.exp(wl)) / 0.03, 0, 1)[..., None]
        S.surface(X, Y, Z, BLUE, colors=rgb(BLUE) * (1 - m) + rgb(RED) * m)
        S.draw(ax, a * (1 - g), zorder=3)
        S2 = Scene3(S.R, S.cx, S.cy, S.sc, persp=0.03)
        S2.ball((0, 0, 0), math.exp(wl), YELLOW, a=0.13, n=16)
        S2.draw(ax, a * (1 - g) * B.q(7, 1.6, 0.8), zorder=4)
        txt(ui, 4.3, 1.15, 'the shell', a * (1 - g) * B.q(7, 1.6, 0.8), size=22, color=YELLOW, ha='center', slide=0)
    # the same three numbers as levels against time
    sh = lerp(0.0, -4.2, g)
    x0, x1 = 9.0 + sh, 14.6 + sh + 2.2 * g
    Xf = lambda q: x0 + (x1 - x0) * q / 1.55
    Yf = lambda y: 4.7 + 2.35 * y
    b = a * B.q(7, 2.0, 0.8)
    q = np.linspace(0, s if g == 0 else 1.55, 60)
    names = ('the vacuum', 'the next level', '')
    cols = (GREEN, BLUE, BLUE)
    fin = 1 - end
    for k in range(3):
        yy = (lev[k][0] + lev[k][1] * q) if k < 2 else -(lev[0][0] + lev[1][0] + (lev[0][1] + lev[1][1]) * q)
        above = yy > THR[0] + THR[1] * q
        for m, c in ((above, RED), (~above, BLUE)):
            if m.any():
                z = np.where(m, yy, np.nan)
                glow(ax, Xf(q), Yf(z), mix(c, cols[k], g), b * fin, lw=3.4, r=2)
        glowdot(ax, Xf(q[-1]), Yf(yy[-1]), mix(RED if above[-1] else BLUE, cols[k], g), b * fin, ms=9)
        txt(ui, Xf(q[-1]) + 0.3, Yf(yy[-1]), names[k], b * g * fin, size=22, color=cols[k], slide=0)
    # the shell's own line; at the end it becomes a beam
    yy = THR[0] + THR[1] * q
    P = (Xf(q), Yf(yy))
    if end > 0:
        P = morph(P, (np.linspace(4.2, 11.8, 60), np.full(60, 4.4)), end, n=60)
        tl = 0.16 * math.exp(-1.1 * max(0.0, t - B.s(8) - 11.8)) * math.cos(2.6 * (t - B.s(8) - 11.8)) * end
        P = (P[0], P[1] + (P[0] - 8.0) * tl)
        ax.add_patch(mp.Polygon([(7.55, 3.65), (8.45, 3.65), (8.0, 4.4)], closed=True, color=GREY, alpha=end, zorder=3))
    glow(ax, P[0], P[1], YELLOW, b, lw=3.6, r=2, zorder=5)
    txt(ui, Xf(0) - 0.2, Yf(THR[0]) - 0.35, 'shell' if g < 0.5 else 'threshold', b * abs(2 * g - 1) * fin, size=20, color=YELLOW, ha='right' if g > 0.5 else 'left', slide=0)
    sc = (LEV[1][0] - THR[0]) / (THR[1] - LEV[1][1])
    if s > sc:
        k = ease((s - sc) / 0.12)
        ax.plot([Xf(sc)], [Yf(THR[0] + THR[1] * sc)], 'o', ms=lerp(34, 17, k), mfc='none', mec=WHITE, mew=2.6, alpha=b * fin * (1 - g), zorder=7)
    cnt = 2 if s < sc and g < 0.5 else 1
    cxn, cyn = (11.8, 7.75) if g < 0.5 else (8.0, 7.75)
    e = b * abs(2 * g - 1) * fin * B.q(7, 3.0, 0.8)
    formula(ui, cxn, cyn, [('outside the shell: ' if g < 0.5 else 'above the threshold: ', GREY), (str(cnt), RED if g < 0.5 else GREEN)], e, size=26)
    gap = g * fin * B.q(8, 2.0, 0.8)
    if gap > 0:
        x = Xf(1.42)
        ya, yb = Yf(LEV[0][0] + LEV[0][1] * 1.42), Yf(lev[1][0] + lev[1][1] * 1.42)
        ax.add_patch(mp.FancyArrowPatch((x, yb + 0.08), (x, ya - 0.08), arrowstyle='<|-|>', mutation_scale=18, lw=2.4, color=GOLD, alpha=gap, shrinkA=0, shrinkB=0, zorder=6))
        txt(ui, x - 0.2, 0.74 * ya + 0.26 * yb, 'gap', gap, size=24, color=GOLD, ha='right', slide=0)
    txt(ui, 1.4, 1.3, 'higher: dies away more slowly', g * fin * B.q(8, 1.4, 0.8), size=20, color=GREY, slide=0)
    bad = g * fin * B.q(8, 6.4, 0.8)               # what is not excluded for the gauge field
    if bad > 0:
        z = np.linspace(0, 1, 60)
        x = Xf(0.55) + (Xf(1.30) - Xf(0.55)) * z
        y = Yf(-0.36) + (Yf(0.55) - Yf(-0.36)) * z ** 1.3
        n_ = int(60 * B.q(8, 6.4, 1.6)) + 1
        ax.plot(x[:n_], y[:n_], color=RED, lw=3, ls=(0, (4, 4)), alpha=bad, zorder=6)
        txt(ui, 15.4, 3.75, 'never crosses upward?  open', bad, size=22, color=RED, ha='right', slide=0)


def draw(fig, t, B):
    ax = cam(fig, zorder=0)
    ui = cam(fig, zorder=10)
    heading(ui, 'How do you follow something to infinity?', B.a(0, 0.8) * (1 - B.q(1, 0.0, 0.8)))
    txt(ui, 0.6, 8.35, 'claimed, still being checked', B.win(3, 5), size=22, color=YELLOW, slide=0)
    if not B.on(4):
        camera(ax, ui, t, B)
    if B.on(3):
        tube_(ax, ui, t, B)
    if B.on(5):
        averaging(ax, ui, t, B)
    if B.on(6):
        plaquette(ax, ui, t, B)
    if B.on(7):
        counting(ax, ui, t, B)
