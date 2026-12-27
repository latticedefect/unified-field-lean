"""The same charge from the other side: half the rubber band is the average reach, and shadows show why.

Alpöge's proof starts from the same crossing, and what it charges a cluster comes out as half the length of the band around it. The reach one way
plus the reach the other way is the cluster's shadow; the band throws the same shadow, and its pieces cover that shadow twice, front and back.
Every straight piece throws the same wave of shadow as the light turns, scaled by its length. Slide the waves into step and they stack to the
band itself, laid out straight and halved. The viewer should leave knowing WHY the two pictures give one number (Cauchy's formula), what has and
has not been joined between the two proofs, and where Alpöge's goes next.

Claims:
- another proof, by Levent Alpöge, an anonymous collaborator and Claude (not "the second": the one of the next section came before both) -> ATTRIBUTION.md; the GRH proof of the next section is a rewriting of
  Alpöge's Lean proof -> Ports/GrhCompact/NOTICE
- it starts from the crossing that no small sum of side networks can imitate -> `w423685 : w026558` (Ports/AlpogeZeros/AlpogeZeros/P/
  M91195.lean:9, M32970.lean:28); every one of its target theorems reaches it, 1,733 modules under all 56 -> dag/plans/2026-12-25_big_picture.md section 2 ("One engine under all of it"). What it shares
  with OpenAI's proof is the crossing and the charge, not the rest of the machine: so "its engine starts from the same crossing"
- that engine also proved Emil Artin's conjecture of 1923, that his L-functions have no poles -> Vendor/Whole/Dec24/AlpogePortTargets/ArtinDedekind.lean:51
  `artinHolomorphy` (every irreducible representation other than the trivial one, every Galois extension of number fields), a target of project-zeros; the year -> classical
- its price of a shared letter is `w844658` times log M -> `w383758` (P/M11015.lean); `w844658` is DEFINED as half the reach added over the angle
  (P/M82827.lean:25). So both proofs charge an average reach, and that the two averages (over a Gaussian, over the angle) are one number is
  machine-checked -> `width_eq_w844658`, Vendor/Whole/Dec25/PictureJoins/PlaneWidth.lean:163, with `w830936_shared_eq_label_cost`
- the added reach is half the length of the band -> Cauchy's formula, classical, not machine-checked here; it is what the picture shows
- shadow = reach one way + reach the other way = half the sum of the pieces' shadows -> classical; checked at every frame by construction
- in beat 4 both arms turn together and each bar is half of the reach added up so far, computed; that the two charges are one number is the checked
  statement `width_eq_w844658` above (label: checked)
- the number on screen, 4.7688, is computed twice: from the lengths of the pieces, and from the reach in closed form over the arc of
  directions in which each point is the outermost (they agree to 15 digits)
- every price of the first kind over the rationals obeys the rules of the second -> `toFlat`, with `toV412880` (Vendor/Whole/Dec25/PictureJoins/
  PriceMap.lean); the converse map is not written, because Alpöge's sum rule is weaker (same file, docstring) -> open
- stretching the plane scales the cost -> `ColdPrice.hom`, `toFlat_homogeneous`; letting go of a point never raises it -> `mono_kernel`,
  `priceVal_mono` (PriceMap.lean); the bars on both sides are half the band, computed
- the proof measures a lattice over the rationals at every prime and at infinity -> `v827334` (P/M17294.lean); what is given up at the primes, weighed
  by their logarithms, is at most the size at infinity -> `w988133.star` (P/M64137.lean:179)
- the gauges and the beam in that beat -> schematic drawing (said on screen)
Changed from the last cut: 4.7690 against 4.7688 was integration error, both are 4.7688; the "same number" is now explained by a classical theorem, and
not claimed as checked; "two
proofs running on the same engine" is replaced by what is proved (same starting crossing, same width, one-way map between the prices).
Brought up to date 26 December: "another proof", not a second one; Artin's conjecture, as a line from the year it was asked, the way the opening draws them.
Refined: the cluster of the last section turns into the crossing and back; the long beat about what is checked is two beats, each with its own motion.
"""
from engine import cue as word_at
from kit import *
from sec.p2_tensor import Stage, CORNER, N, strands, bundle, flow, GAP_
from sec.p1_burst import draw_burst
from sec.p2_price import PTS, hull, closed, reach, dots, beam

TITLE = 'The same charge, found twice'
BEATS = [
    ("There's another proof, by Levent Alpöge, an anonymous collaborator and Claude, and its engine starts from the same crossing. "
     "What it charges for a cluster comes out as half the length of the rubber band.", 0.3),
    ("Why should that be the average reach? Think of shadows. The reach one way, plus the reach the other way, "
     "is the cluster's shadow. And the band throws exactly the same one.", 0.4),
    ("Now take the band apart into its straight pieces. As the light turns, each piece's shadow swells and shrinks in the same rhythm. "
     "Only its length and its starting moment are its own.", 0.2),
    ("Over a whole turn, the starting moment can't matter. So slide the waves into step. "
     "They stack up to the band itself, laid out straight and cut in half. Two pictures, one number.", 0.6),
    "That picture is a classical theorem. What the project has checked by machine is that both proofs charge the same average reach.",
    ("And any price of OpenAI's flat kind, on tables of fractions, obeys Alpöge's rules. Stretch the plane, and the cost stretches. Let go of a point, "
     "and it can only fall. The way back is still unwritten.", 0.3),
    ("From there Alpöge's proof goes its own way, to a lattice measured at every prime and at infinity. "
     "What it gives up at all the primes together is never more than its ordinary size. The same engine also proved a conjecture of Emil Artin's that "
     "had stood for a century.", 0.4),
    "So, two proofs that share a crossing, and charge a cluster the same. The next one, which also goes back to Alpöge, has no price at all. "
    "It weighs the lattices themselves.",
]


def cue(B, i, frag):
    """The moment the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


K = 1.12                                                                   # scale of the cluster
C = np.array([4.35, 4.55])
D = 2.65                                                                   # how far the wall stands from the middle
H = hull(PTS)                                                              # corners of the band, anticlockwise
E = np.roll(H, -1, 0) - H
LEN = np.hypot(*E.T)
BETA = np.arctan2(E[:, 1], E[:, 0])
PCOL = [GOLD, BLUE, GREEN, PINK, YELLOW, '#ff9d5c', '#b9a2ff'][:len(LEN)]
HALF_BAND = float(LEN.sum() / 2)


def half_reach():
    """Half the integral of the reach over a full turn, in closed form: corner k is outermost between the normals of its two edges."""
    s, n = 0.0, len(H)
    for k in range(n):
        a0, a1 = [math.atan2(-E[j][0], E[j][1]) for j in ((k - 1) % n, k)]
        while a1 < a0:
            a1 += 2 * math.pi
        s += H[k][0] * (math.sin(a1) - math.sin(a0)) - H[k][1] * (math.cos(a1) - math.cos(a0))
    return s / 2


HALF_REACH = half_reach()
assert abs(HALF_REACH - HALF_BAND) < 1e-12


def frame(th):
    """Directions along the wall and toward the light."""
    return np.array([math.cos(th), math.sin(th)]), np.array([-math.sin(th), math.cos(th)])


def front_at(s, e, n):
    """How high (toward the light) the band stands over the point s of the wall, or None where the light passes."""
    x, y = H @ e, H @ n
    best = None
    for k in range(len(H)):
        j = (k + 1) % len(H)
        lo, hi = sorted((x[k], x[j]))
        if lo <= s <= hi and hi > lo:
            f = (s - x[k]) / (x[j] - x[k])
            v = y[k] + f * (y[j] - y[k])
            best = v if best is None else max(best, v)
    return best


def light(ax, th, a, pieces=0.0, arrows=(0.0, 0.0), band=1.0, apart=0.0, flash=0.0):
    """The cluster, its band, the light and the wall with the shadow on it."""
    if a <= 0:
        return
    e, n = frame(th)
    for s in np.linspace(-2.35, 2.35, 27):
        v = front_at(s, e, n)
        p0 = C + K * s * e + 2.55 * n
        p1 = C + K * s * e + (K * v if v is not None else -D) * n
        ax.plot([p0[0], p1[0]], [p0[1], p1[1]], color=YELLOW, lw=1.5, alpha=0.30 * a, zorder=1)
    w0, w1 = C - D * n - 2.35 * K * e, C - D * n + 2.35 * K * e
    ax.plot([w0[0], w1[0]], [w0[1], w1[1]], color=GREY, lw=2.5, alpha=a, zorder=2)
    # the shadow; then its pieces, the front ones on one layer and the back ones on another
    lo, hi = float((H @ e).min()), float((H @ e).max())
    s0, s1 = C - D * n + K * lo * e, C - D * n + K * hi * e
    ax.plot([s0[0], s1[0]], [s0[1], s1[1]], color=mix(TEAL, WHITE, 0.7 * flash), lw=10 + 8 * flash, alpha=a * (1 - pieces), zorder=3, solid_capstyle='butt')
    for v in (lo, hi):                                                     # the last rays past the cluster
        q = H[int(np.argmin(np.abs(H @ e - v)))]
        p0, p1 = C + K * q, C - D * n + K * v * e
        ax.plot([p0[0], p1[0]], [p0[1], p1[1]], color=TEAL, lw=1.6, ls=(0, (4, 3)), alpha=0.8 * a, zorder=2)
    if pieces > 0:
        for k in range(len(H)):
            p, q = H[k], H[(k + 1) % len(H)]
            out = np.array([E[k][1], -E[k][0]]) @ n
            lay = -D - (0.0 if out > 0 else 0.19)
            u0, u1 = C + lay * n + K * (p @ e) * e, C + lay * n + K * (q @ e) * e
            ax.plot([u0[0], u1[0]], [u0[1], u1[1]], color=PCOL[k], lw=8, alpha=a * pieces, zorder=3.2, solid_capstyle='butt')
    if band > 0:
        for k in range(len(H)):
            o = 0.32 * apart * np.array([E[k][1], -E[k][0]]) / LEN[k]
            p, q = C + K * H[k] + o, C + K * H[(k + 1) % len(H)] + o
            ax.plot([p[0], q[0]], [p[1], q[1]], color=PCOL[k] if pieces > 0.5 else PURPLE, lw=lerp(5, 7, pieces), alpha=a * band, zorder=5,
                    solid_capstyle='round')
    for v, ar in ((hi, arrows[0]), (lo, arrows[1])):
        if ar > 0:
            t1 = C + K * v * e * max(0.05, ar)
            arrow(ax, *C, *t1, a * min(1, 3 * ar), color=YELLOW, lw=3.4, head=22, zorder=6.5)
            ax.plot([t1[0] - 0.55 * n[0], t1[0] + 0.55 * n[0]], [t1[1] - 0.55 * n[1], t1[1] + 0.55 * n[1]], color=YELLOW, lw=2.4, alpha=a * ar,
                    zorder=6)


# the graph on the right
X0, X1, Y0, KY = 9.3, 15.1, 1.75, 1.10
TH = np.linspace(0, math.pi, 241)
XS = X0 + (X1 - X0) * TH / math.pi
SHADOW = reach(PTS, TH) + reach(PTS, TH + math.pi)


def wave(k, slide=0.0):
    """Half of piece k's shadow; `slide` moves it into step with sin."""
    d = (BETA[k] + math.pi / 2 + math.pi / 2) % math.pi - math.pi / 2
    return 0.5 * LEN[k] * np.abs(np.cos(TH + slide * d - BETA[k]))


HOME = [3, 0, 1, 2, 2, 0, 1]                                                # the corner of the crossing each point of the cluster gathers at
C0, K0 = np.array([8.0, 4.4]), 1.35                                         # where the last section left the cluster


def draw_start(ax, t, B):
    """Beat 0: the cluster of the last section keeps the second proof's band; its points gather into the crossing and come out of it again."""
    a = 1 - B.q(1, -0.3, 0.7)
    if a <= 0:
        return
    t_x, t_same, t_ch, t_half = [cue(B, 0, w) - 0.15 for w in ('and its engine', 'same crossing', 'What it', 'half the length')]
    m1, m2 = at(t, t_x - 0.2, 0.9), at(t, t_ch - 0.1, 0.9)
    P0, P1 = PTS * K0 + C0, PTS * K + C
    Q = 2.0 * CORNER[HOME] + [8.0, 4.5]
    P = lerp(lerp(P0, Q, m1), P1, m2)
    # the two bands of the last picture; one stays, and a light runs round it
    b = a * (1 - at(t, t_x - 0.3, 0.6))
    if b > 0:
        Hc = closed(H) * K0 + C0
        ax.plot(Hc[:, 0], Hc[:, 1], color=TEAL, lw=5, alpha=b * (1 - at(t, 1.2, 0.8)), zorder=4)
        glow(ax, Hc[:, 0], Hc[:, 1], PURPLE, b, lw=5, r=3, zorder=4.2)
        q = (0.30 * t) % 1
        x, y = partial(Hc[:, 0], Hc[:, 1], q)
        glowdot(ax, x[-1], y[-1], WHITE, b, ms=10, zorder=7.5)
        for k, (w, f) in enumerate((('Levent Alpöge', 'Levent'), ('an anonymous collaborator', 'an anonymous'), ('Claude', 'Claude'))):
            txt(ax, 10.85, 6.0 - 0.75 * k, w, b * at(t, cue(B, 0, f) - 0.15, 0.4), size=24, color=PURPLE, slide=0)
    # the crossing
    g = at(t, t_same - 0.5, 1.0)
    w = g * (1 - at(t, t_ch - 0.2, 0.6)) * a
    if w > 0:
        st = Stage(cx=8.0, cy=4.5, sc=2.0)
        st.grid(ax, w, half=2, step=0.5, reach=2.4)
        for (i, j), col, z in (((1, 3), YELLOW, 3), ((0, 2), GOLD, 3.4)):
            full = bundle(CORNER[i], CORNER[j], N, GAP_, 0.60)
            strands(ax, st, [np.column_stack(partial(q[:, 0], q[:, 1], g)) for q in full], col, [w] * N, 3.2, zorder=z)
            if g >= 1:
                flow(ax, st, full, t, [w] * N)
    dots(ax, P, a, 'acbd'[int(t / 0.9) % 4])
    # the band again, rolled out, and halved
    ro = at(t, t_ch + 0.9, max(1.0, t_half - t_ch - 0.5))
    hv = at(t, t_half + 0.2, 0.7)
    if ro > 0:
        Hc = closed(H) * K + C
        X, Y = partial(Hc[:, 0], Hc[:, 1], ro)
        glow(ax, X, Y, PURPLE, a * min(1, 4 * ro), lw=5, r=3, zorder=5)
        W = 0.62 * 2 * HALF_BAND * ro
        ax.plot([9.2, 9.2 + W], [4.9, 4.9], color=PURPLE, lw=12, alpha=a * lerp(1, 0.25, hv) * min(1, 4 * ro), solid_capstyle='butt')
        ax.plot([9.2, 9.2 + W / 2], [4.9, 4.9], color=PURPLE, lw=12, alpha=a * hv, solid_capstyle='butt', zorder=4)
        txt(ax, 9.2, 5.6, 'the band, rolled out', a * ro * (1 - hv), size=26, color=PURPLE, slide=0)
        txt(ax, 9.2, 5.6, 'the charge: half of it', a * ease(2 * hv - 1), size=26, color=PURPLE, slide=0)


def draw_shadow(ax, t, B):
    a = B.q(1, 0.0, 0.8) * (1 - at(t, cue(B, 4, 'What the project') - 0.5, 0.7))
    if a <= 0:
        return
    t_think, t_one, t_oth, t_sh, t_band = [cue(B, 1, w) - 0.15 for w in ('Think of', 'The reach one', 'plus the reach', "is the cluster's", 'And the band')]
    t_apart, t_turn = cue(B, 2, 'into its straight') - 0.1, cue(B, 2, 'As the light') - 0.1
    t_slide, t_stack, t_two = [cue(B, 3, w) - 0.15 for w in ('So slide', 'They stack', 'Two pictures')]
    letter = 'acbd'[int(t / 0.9) % 4]
    th1 = math.pi * ease((t - t_sh - 0.5) / (B.e(1) - 0.2 - t_sh - 0.5))
    th2 = math.pi * ease((t - t_turn) / (B.e(2) - 0.2 - t_turn))
    pc = at(t, t_apart - 0.5, 0.7)
    fly = at(t, t_stack, 1.5)
    la = a * (1 - B.q(3, 0.1, 0.8))
    th = th2 if B.on(2) else th1
    if la > 0:
        f = lambda q, d: math.sin(math.pi * min(1, max(0, (t - q) / d)))
        light(ax, th if th < math.pi else 0.0, la * (at(t, t_think - 0.2, 0.7) if not B.on(2) else 1), pieces=pc,
              arrows=(at(t, t_one, 0.6) * (1 - pc), at(t, t_oth, 0.6) * (1 - pc)), band=at(t, t_band, 0.6) if not B.on(2) else 1,
              apart=f(t_apart, 2.0), flash=f(t_sh, 0.9))
    if fly < 1 and la < a:
        for k in range(len(H)):
            p, q = C + K * H[k], C + K * H[(k + 1) % len(H)]
            ax.plot([p[0], q[0]], [p[1], q[1]], color=PCOL[k], lw=7, alpha=(a - la) * (1 if fly == 0 else 0.25), zorder=5, solid_capstyle='round')
    dots(ax, PTS * K + C, a * (1 - 0.0 * fly), letter)
    # graph: the shadow, direction by direction
    ga = a * at(t, t_sh, 0.7)
    ax.plot([X0, X1], [Y0, Y0], color=GREY, lw=1.6, alpha=ga)
    txt(ax, (X0 + X1) / 2, Y0 - 0.45, 'the light turns', ga, size=22, color=GREY, ha='center', slide=0)
    f1 = 1 - B.q(2, 0.0, 0.8)
    if f1 > 0 and th1 > 0:
        m = TH <= th1 + 1e-9
        ax.fill_between(XS[m], Y0, Y0 + KY * SHADOW[m], color=TEAL, alpha=0.35 * ga * f1, lw=0)
        glow(ax, XS[m], Y0 + KY * SHADOW[m], TEAL, ga * f1, lw=3.5, r=2)
        txt(ax, X0, 6.75, "the cluster's shadow", ga * f1, size=26, color=TEAL, slide=0)
    if not B.on(2):
        return
    # one wave for each piece: in rows, then stacked, then slid into step
    mg = B.q(3, 0.5, 1.2)
    sl = ease((t - t_slide) / max(1.2, t_stack - t_slide))
    rows = Y0 + np.arange(len(H)) * 1.12 + 0.05
    lb = a * at(t, t_turn, 0.6) * (1 - mg)
    txt(ax, (X0 + X1) / 2, 8.15, "half of each piece's shadow:", lb, size=24, color=WHITE, ha='center', slide=0)
    txt(ax, (X0 + X1) / 2, 7.68, 'front and back both cover it', lb, size=22, color=GREY, ha='center', slide=0)
    base = np.zeros_like(TH)
    m = TH <= (th2 if not B.on(3) else math.pi) + 1e-9
    for k in range(len(H)):
        w = KY * wave(k, sl)
        lo = lerp(np.full_like(TH, rows[k]), Y0 + base, mg)
        up = lo + w * lerp(1.0, 1.0, mg)
        if m.sum() > 1:
            ax.fill_between(XS[m], lo[m], up[m], color=PCOL[k], alpha=lerp(0.45, 0.80, mg) * a, lw=0, zorder=3)
            ax.plot(XS[m], up[m], color=PCOL[k], lw=2.6, alpha=a, zorder=4)
        ax.plot([X0, X1], [rows[k]] * 2, color=DIM, lw=1, alpha=0.6 * a * (1 - mg) * pc, zorder=2)
        base = base + w
    out = mg * (1 - sl)
    if out > 0.02:                                                         # the stack is the shadow curve of the beat before
        ax.plot(XS, Y0 + KY * SHADOW, color=TEAL, lw=4.5, alpha=a * ease(2 * mg - 1) * (1 - ease(2 * sl)), zorder=6)
        txt(ax, X0, 6.75, 'stacked: the shadow', a * ease(2 * mg - 1) * (1 - ease(3 * sl)), size=24, color=TEAL, slide=0)
    # the peak of the stack is the band, cut into its pieces and halved
    if fly > 0:
        xm, z = (X0 + X1) / 2, Y0
        for k in range(len(H)):
            h = KY * 0.5 * LEN[k]
            p0, p1 = C + K * H[k], C + K * H[(k + 1) % len(H)]
            fk = ease(fly * 1.5 - 0.5 * k / max(1, len(H) - 1))
            q0, q1 = lerp(p0, np.array([xm, z]), fk), lerp(p1, np.array([xm, z + h]), fk)
            ax.plot([q0[0], q1[0]], [q0[1], q1[1]], color=BG, lw=17, alpha=a * fk, zorder=7.9, solid_capstyle='butt')
            ax.plot([q0[0], q1[0]], [q0[1], q1[1]], color=PCOL[k], lw=lerp(7, 12, fk), alpha=a, zorder=8, solid_capstyle='butt')
            z += h
    n = at(t, t_two, 0.5)
    txt(ax, C[0], 1.6, 'a classical theorem', a * B.q(4, -0.1, 0.4), size=28, color=GREY, ha='center', slide=0)
    txt(ax, 11.75, 7.55, 'half the band', a * n, size=26, color=PURPLE, ha='right', slide=0)
    txt(ax, 11.95, 7.55, f'{HALF_BAND:.4f}', a * n, size=30, color=WHITE, slide=0)
    txt(ax, 11.75, 8.15, 'average reach, scaled', a * n, size=26, color=TEAL, ha='right', slide=0)
    txt(ax, 11.95, 8.15, f'{HALF_REACH:.4f}', a * n, size=30, color=WHITE, slide=0)


def draw_map(ax, t, B):
    """Beats 4 and 5: both proofs charge the average reach; every price of the first kind is one of the second; the way back is open."""
    t0 = cue(B, 4, 'What the project') - 0.1
    a = at(t, t0, 0.8) * (1 - B.q(6, -0.2, 0.7))
    if a <= 0:
        return
    t_both, t_eq = cue(B, 4, 'both proofs') - 0.2, cue(B, 4, 'the same average') - 0.1
    t_any, t_st, t_let, t_back = [cue(B, 5, w) - 0.15 for w in ('And any price', 'Stretch the plane', 'Let go of', 'The way back')]
    # both arms turn at once and add up what they meet: half of the reach over a full turn
    sweep = 2 * math.pi * ease((t - t0 - 0.3) / (B.e(4) - 0.5 - t0))
    arm = 1 - at(t, t_any - 0.1, 0.4)
    # the rules, as motions, on both sides at once
    sc = keyed(t, [(t_st, 0.92), (t_st + 1.0, 1.24), (t_st + 1.3, 1.24), (t_let, 1.12)])
    go = at(t, t_let + 0.1, 1.0)
    k = 3                                                                  # the point let go
    P = PTS.copy()
    P[k] = lerp(PTS[k], np.delete(PTS, k, 0).mean(axis=0), go)
    Hn = hull(P)
    cost = float(np.hypot(*(np.roll(Hn, -1, 0) - Hn).T).sum() / 2) * sc
    if sweep < 2 * math.pi - 1e-6:
        x = np.linspace(0, sweep, 400)
        r = reach(PTS, x)
        cost = 0.92 * float(((r[1:] + r[:-1]) / 2 * np.diff(x)).sum() / 2)
    for cx, col, lab in ((3.7, TEAL, "OpenAI's price"), (12.3, PURPLE, "Alpöge's price")):
        c = np.array([cx, 5.0])
        for q in np.arange(-3, 3.01, 1.0):                                 # the plane under it, stretching along
            z = q * sc
            if abs(z) <= 3.05:
                ax.plot([cx + z] * 2, [c[1] - 2.55, c[1] + 2.9], color='#33425f', lw=1.2, alpha=a, zorder=0.5)
                if -2.55 <= z <= 2.9:
                    ax.plot([cx - 3.05, cx + 3.05], [c[1] + z] * 2, color='#33425f', lw=1.2, alpha=a, zorder=0.5)
        Hc = closed(Hn) * sc + c
        if go > 0:
            ax.plot(*(closed(H) * sc + c).T, color=col, lw=1.8, ls=(0, (3, 3)), alpha=0.5 * a * go, zorder=3)
        glow(ax, *Hc.T, col, a, lw=5, r=3, zorder=4)
        ax.fill(*Hc.T, color=col, alpha=0.10 * a)
        if arm > 0:
            e = np.array([math.cos(sweep), math.sin(sweep)])
            n = np.array([-e[1], e[0]])
            f = c + sc * float(reach(PTS, sweep)[0]) * e
            arrow(ax, *c, *f, a * arm, color=YELLOW, lw=3.4, head=22, zorder=7.5)
            ax.plot([f[0] - 1.1 * n[0], f[0] + 1.1 * n[0]], [f[1] - 1.1 * n[1], f[1] + 1.1 * n[1]], color=WHITE, lw=3.4, alpha=a * arm, zorder=7.4)
        dots(ax, np.delete(PTS, k, 0) * sc + c, a, 'acbd'[int(t / 0.9) % 4])
        dots(ax, PTS[k:k + 1] * sc + c, a * (1 - go), 'acbd'[int(t / 0.9) % 4])
        ax.add_patch(mp.Rectangle((cx - 2.4, 1.72), 0.82 * cost, 0.40, fc=col, ec='none', alpha=0.95 * a, zorder=5))
        txt(ax, cx, 1.2, lab, a, size=28, color=col, ha='center', slide=0)
    q = at(t, t_eq, 0.4) * (1 - at(t, t_any - 0.2, 0.4)) * a
    txt(ax, 8, 5.0, '=', q, size=64, color=GREEN, ha='center', slide=0)
    txt(ax, 8, 6.3, 'checked', q, size=28, color=GREEN, ha='center', slide=0)
    f = at(t, t_any + 0.1, 1.0)
    s = np.linspace(0, 1, 60)
    x, y = partial(6.85 + 2.3 * s, 5.55 + 0.75 * np.sin(math.pi * s), f)
    glow(ax, x, y, GREEN, a * min(1, 4 * f), lw=5, r=2)
    if f > 0.97:
        arrow(ax, x[-6], y[-6], x[-1] + 0.1, y[-1] - 0.07, a, color=GREEN, lw=5, head=30, zorder=6)
        q = (0.55 * (t - t_any)) % 1
        u = np.linspace(0, 1, len(x))
        glowdot(ax, float(np.interp(q, u, x)), float(np.interp(q, u, y)), WHITE, a * min(1, 5 * q, 5 * (1 - q)), ms=8, zorder=6)
    txt(ax, 8, 6.8, 'proved', a * f, size=28, color=GREEN, ha='center', slide=0)
    g = at(t, t_back, 0.9)
    x, y = partial(9.15 - 2.3 * s, 4.4 - 0.75 * np.sin(math.pi * s), g)
    ax.plot(x, y, color=RED, lw=4, ls=(0, (2, 2)), alpha=a * min(1, 4 * g))
    txt(ax, 8, 3.15, 'open', a * g, size=28, color=RED, ha='center', slide=0)


GAUGE = [('2', 0.62), ('3', 0.30), ('5', 0.0), ('7', 0.44), ('11', 0.16)]


def lattice(ax, st, a, M, n=5, color=GOLD, ms=6.0, cell=True):
    """Points of the lattice with basis the rows of M, fading outward, and one cell."""
    if a <= 0:
        return
    g = np.arange(-n, n + 1)
    I = np.array([(i, j) for i in g for j in g], float) @ M
    d = np.hypot(*I.T)
    X, Y = st(I[:, 0], I[:, 1])
    al = np.clip(1.25 - d / (n * 0.95), 0, 1) * min(1, a)
    col = np.tile(np.append(rgb(color), 1.0), (len(I), 1))
    col[:, 3] = al
    ax.scatter(X, Y, s=ms ** 2, c=col, edgecolors='none', zorder=4)
    if cell:
        q = np.array([[0, 0], M[0], M[0] + M[1], M[1]])
        x, y = st(q[:, 0], q[:, 1])
        ax.fill(x, y, color=color, alpha=0.28 * a, zorder=3)
        ax.plot(np.append(x, x[0]), np.append(y, y[0]), color=color, lw=2.5, alpha=a, zorder=4)


def draw_lattice(ax, t, B):
    """Beats 6 and 7: a lattice, a gauge at each prime, and the beam (schematic); then the lattices alone."""
    a = B.q(6, 0.0, 0.8)
    if a <= 0:
        return
    t_pr, t_inf, t_give, t_all, t_nev = [cue(B, 6, w) - 0.15 for w in ('at every prime', 'at infinity', 'What it gives', 'at all the primes', 'is never more')]
    t_x, t_cl, t_nx, t_no, t_we = [cue(B, 7, w) - 0.15 for w in ('a crossing', 'charge a cluster', 'The next one', 'has no price', 'It weighs')]
    go = at(t, t_nx - 0.1, 1.3)
    st = Stage(tilt=0.85, yaw=0.5 + 0.10 * math.sin(0.2 * t), cx=lerp(3.9, 8.0, go), cy=lerp(5.2, 4.5, go), sc=lerp(0.92, 1.05, go), persp=0.04)
    M0 = np.array([[1.0, 0.0], [0.35, 0.95]])
    lattice(ax, st, a, M0)
    t_eng, t_art, t_cen = [cue(B, 6, w) - 0.15 for w in ('The same engine', 'a conjecture of', 'had stood')]
    r = a * at(t, t_art - 0.2, 0.5) * (1 - B.q(7, -0.1, 0.7))              # Artin's question, a line from the year it was asked, as in the opening
    if r > 0:
        x0, x1, y = 8.7, 14.4, 4.6
        z = at(t, t_cen - 0.1, 1.2)
        ax.plot([x0, lerp(x0, x1, z)], [y, y], color=PURPLE, lw=6, alpha=r, solid_capstyle='butt', zorder=4)
        ax.plot([x0], [y], 'o', ms=11, color=PURPLE, alpha=r, zorder=5)
        txt(ax, x0 - 0.08, y + 0.50, "Artin's conjecture", r, size=30, slide=0)
        txt(ax, x0, y - 0.50, '1923', r, size=26, color=GREY, ha='center', slide=0)
        if z >= 1:
            w = t - t_cen - 1.1
            glowdot(ax, x1, y, YELLOW, r, ms=16 + 10 * math.exp(-1.5 * w), r=4, zorder=6)
            draw_burst(ax, x1, y, min(1.0, 1.3 * w), r * (1 - ease((w - 0.9) / 0.6)), s=0.36, creatures=False, k=0.8)
            txt(ax, x1, y - 0.50, '2026', r * ease(w / 0.4), size=26, color=YELLOW, ha='center', slide=0)
    b = a * (1 - at(t, t_eng - 0.1, 0.6))
    if b > 0:
        x0, y0, top = 8.6, 4.6, 2.55
        ax.plot([x0 - 0.3, x0 + 5 * 1.25 + 0.1], [y0 + top] * 2, color=GOLD, lw=3, alpha=b * at(t, t_inf, 0.5), zorder=5)
        txt(ax, x0 + 5 * 1.25 + 0.2, y0 + top + 0.42, 'at infinity', b * at(t, t_inf, 0.5), size=26, color=GOLD, ha='right', slide=0)
        fall = ease((t - t_all) / max(1.0, t_nev + 0.3 - t_all))
        base = 0.0
        stack = []
        for k, (p, gap) in enumerate(GAUGE):
            f = at(t, t_pr - 0.2 + 0.20 * k, 0.5)
            x = x0 + 1.25 * k
            h = top * (1 - gap)
            ax.add_patch(mp.Rectangle((x, y0), 0.8, h * f, fc=TEAL, ec='none', alpha=0.8 * b, zorder=4))
            txt(ax, x + 0.4, y0 - 0.38, p, b * f, size=26, color=WHITE, ha='center', slide=0)
            gh = top * gap
            if gh > 0:
                # the part given up: hatched above the bar, then carried to the beam
                ax.add_patch(mp.Rectangle((x, y0 + h), 0.8, gh, fc='none', ec=BLUE, lw=1.8, ls=(0, (3, 2)), alpha=b * at(t, t_give, 0.5), zorder=4))
                src, dst = np.array([x, y0 + h]), np.array([5.35, 2.05 + 0.40 * base])
                fk = ease(fall * 1.5 - 0.5 * k / (len(GAUGE) - 1))
                q = lerp(src, dst, fk)
                w, hh = lerp(0.8, 1.15, fk), lerp(gh, 0.40 * gh, fk)
                if fk < 1:
                    ax.add_patch(mp.Rectangle(q, w, hh, fc=BLUE, ec=BG, lw=2, alpha=0.9 * b * at(t, t_give, 0.5), zorder=7))
                stack.append((0.40 * gh * (fk >= 1), '', BLUE, 1.0 * (fk >= 1)))
                base += gh
        s = at(t, t_give + 0.5, 0.7)
        got = sum(q[0] for q in stack)
        size = 1.75
        beam(ax, 8.6, 1.75, 6.0, stack, [(size, '', GOLD, 1.0)], math.atan(0.11 * (got - size) + 0.010 * math.sin(1.8 * t)), b * s)
        txt(ax, 3.2, 1.35, 'given up at the primes', b * s, size=24, color=BLUE, ha='center', slide=0)
        txt(ax, 13.3, 1.35, 'ordinary size', b * s, size=24, color=GOLD, ha='center', slide=0)
        txt(ax, 15.3, 0.85, 'schematic', b, size=20, color=GREY, ha='right', slide=0)
    # what the two proofs share, one on each side of the lattice
    side = lambda q: at(t, q, 0.6) * (1 - at(t, t_nx - 0.2, 0.5))
    f = side(t_x)
    if f > 0:
        stx = Stage(cx=8.6, cy=4.6, sc=1.35)
        for (i, j), col in (((1, 3), YELLOW), ((0, 2), GOLD)):
            seg = bundle(CORNER[i], CORNER[j], N, GAP_, 0.60)
            strands(ax, stx, seg, col, [f] * N, 2.4, zorder=5)
            flow(ax, stx, seg, t, [f] * N, ms=5)
        for k in range(4):
            glowdot(ax, 8.6 + 1.35 * CORNER[k, 0], 4.6 + 1.35 * CORNER[k, 1], (GOLD, YELLOW, GOLD, YELLOW)[k], f, ms=11)
    f = side(t_cl)
    if f > 0:
        c = np.array([13.0, 4.6])
        ax.fill(*(closed(H) * 0.95 + c).T, color=PURPLE, alpha=0.10 * f)
        glow(ax, *(closed(H) * 0.95 + c).T, TEAL, f, lw=5, r=2, zorder=4)
        ax.plot(*(closed(H) * 0.95 + c).T, color=PURPLE, lw=5, ls=(0, (2.2, 1.2)), alpha=f, zorder=5)
        dots(ax, PTS * 0.95 + c, f, 'acbd'[int(t / 0.9) % 4], fs=22, r=0.25)
    # a chain of lattices, for the next section
    if go > 0:
        for k, x in ((-2, 1.3), (-1, 4.4), (1, 11.6), (2, 14.7)):
            f = at(t, t_no if abs(k) == 1 else t_we - 0.2, 1.0)
            c, s_ = math.cos(0.42 * k), math.sin(0.42 * k)
            sq = np.diag([1.24 ** k, 1.24 ** -k])                            # same area, another shape
            Mk = M0 @ np.array([[c, s_], [-s_, c]]) @ sq
            stk = Stage(tilt=0.85, yaw=0.5 + 0.10 * math.sin(0.2 * t), cx=x, cy=4.5, sc=0.62 if abs(k) == 1 else 0.44, persp=0.04)
            lattice(ax, stk, f, Mk, n=4, color=GOLD if k < 0 else BLUE, ms=4.5)


def draw(fig, t, B):
    ax = world(fig)
    draw_start(ax, t, B)
    draw_shadow(ax, t, B)
    draw_map(ax, t, B)
    draw_lattice(ax, t, B)
    heading(ax, TITLE, B.a(0, 0.8) * (1 - B.q(1, 0.0, 0.8)))
