"""A whirl that pulls itself tight. Why a fluid might blow up: pull a tube of spinning water and it thins and spins faster; press the
flow flat and there is nothing to pull; in space whirls pull on each other, so the spin can raise the rate at which it grows, and then
infinitely many doublings can fit before one fixed moment. The viewer should leave knowing the loop, and why it can end in finite time.

Claims:
- A stretched tube of water keeps its volume and its circulation, so radius^2 * length and spin * radius^2 stay put: spin ~ length
  -> classical (Helmholtz, Kelvin; no friction); in the tree the line of vorticity is carried by the deformation, w = F w0
  (Vendor/Whole/Dec25/VortexJoins/VortexStretch.lean, module docstring "What it says of a fluid")
- In a flat flow nothing can be pulled: the line across the plane does not move -> VortexStretch.lean:269 planar_line_fixed;
  each drop keeps its spin without friction (said on screen), and friction never raises the largest spin -> classical (2D vorticity equation, maximum principle)
- A flow with no strain stretches nothing -> VortexStretch.lean:259 norm_eq_of_antisymm (background, not spoken)
- A stretched whirl keeps its circulation, so far away its pull is unchanged; it is stronger only close by, where the core has shrunk -> classical
- Whirls pull on each other -> classical; the picture is computed: two thin vortex filaments under the regularised Biot-Savart law
- Steady growth, y' = c y, already feeds itself, at a fixed rate, and doubles in equal times; when the rate climbs with y, y' = y^2 doubles in halves of the time before and is infinite at 1/y(0)
  -> classical; Vendor/Whole/Dec25/PenroseFocusing/Focusing.lean:57 focusing is the bound. That a whirl feeds itself like y' = y^2 is a model
- Under a steady outside pull friction and stretching balance and the core keeps one width -> classical (Burgers' vortex, exact solution)
- A smooth flow with nobody stirring can collapse in finite time (not a small calm one: small smooth flows are known never to blow up, classical) -> two sources. (1) Alpoege and Buckmaster, 20 November 2026, paper in the version of 31 December; "the file it rests on" is the
  numerical certificate (README of github.com/tristanbuckmaster/navier-stokes, read 1 January 2027: the certificate is public since 31 December 2026 (1.4 TB, huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate), with the program that verifies it; they report a complete run that ended in PASS). "Still being checked": a second program, in Julia,
  had 514 of 866 conditions on 1 January 2027 (github.com/tristanbuckmaster/navier-stokes-certificate-julia). That the certificate satisfies its conditions is not part of their Lean. (2) "A second proof": OpenAI, Robust blowup in unforced 3D Navier-Stokes I to V, 28 December 2026
  (openai/math, family 388), independent of the first, with a Lean statement for every viscosity; named in the tree, their Lean not built here -> Vendor/Whole/Dec31/FluidBreakdown/FluidBreakdown.lean UnforcedBreakdown, breakdown_every_viscosity, not_navierStokesA_openai. No outside review of either was found.
  The tree itself proves no blow-up
- It repeats itself, smaller and turned: nineteen spiral arms, two wave patterns turning against each other by one arm spacing in each period of
  logarithmic time, lengths like the root of the time left -> their paper, section 1.1 and Appendix C (and arXiv:2612.09131, section 11): the arms end in nineteen vortices,
  the period is about 0.36, after half of it the field is turned by pi/19, half an arm spacing, and a half-turn about a level axis exchanges the two patterns;
  the symmetry is TurnedPeriod in Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean, a wave of m arms is `arms` there, and arms turned by half their spacing have the vortex's value 4 -> arms_half_spacing
- Light on the three-sphere has two hands too: one hand alone is a steady flow of a fluid on the three-sphere, and two hands of one frequency push each other, which no pressure holds
  -> Vendor/Whole/Jan01/LightVortex/SteadyLight.lean light_flow, hands_push (background, not spoken). That the two patterns of the collapse are those two hands is a likeness, not a theorem
- The picture of the arms -> illustration: a made-up field with exactly that symmetry, not their profile; that each repeat takes half the time of
  the one before is the drawing's choice (in theirs a period multiplies the time left by e^(-0.36), about 0.70, and lengths by about 0.84)
Changed from the last cut: the old picture was a flat swirl tightening, which is the one case where the spin cannot grow. Now the tube is in
space, the flat case is shown to be the calm one, the finite time comes from the halving steps of the stairs, and the claimed collapse is drawn
as what it is said to be, a picture that repeats inside itself; no engineered force (that is OpenAI's September result, a different construction).
Refined 26 December: opens looking down the whirl of the section before and swings round to the tube; a magnifier on the last moment shows that
the halving steps never run out; the claimed collapse now runs to the end of its sentence; ends as the sixth small picture of the next section.
Brought up to date 1 January 2027: the certificate is public, OpenAI's second proof, the measured period, where the two patterns stand in the tree. The voice of beat 7 and its label are new words.
"""
from kit import *
from engine import cue as word_at

TITLE = 'A whirl that pulls itself tight'
BEATS = [
    "Water swirls too. Leave it alone, with nobody stirring. Could it ever whip itself into an infinitely fast whirl, in a finite time?",
    ("Take a tube of spinning water, and pull on its ends. The water inside has to go somewhere, so the tube gets thinner. And like a "
     "skater pulling in their arms, it spins faster.", 0.5),
    ("Now take a flow that is flat, like a soap film. There is no length to pull on. Each drop keeps the spin it started with, and the "
     "flow only carries it around.", 0.4),
    "In open space, whirls pull on each other. Each one winds the other up and stretches it. A stretched whirl is thinner and spins "
    "faster, so close beside it the pull is harder.",
    "That is a loop: the faster it spins, the faster the spin grows. Ordinary growth doubles at a steady pace. It gets huge, but at any moment it is still finite.",
    ("When the rate climbs along with the spin, each doubling can take half as long as the one before. Then all of them, infinitely many, fit in before one "
     "fixed moment.", 0.8),
    "Friction fights back. The thinner the whirl, the faster it smears out, and under a steady pull from outside, the two call a truce.",
    ("Levent Alpöge and Tristan Buckmaster claim that a perfectly smooth flow, left alone, can win that fight. Theirs collapses in repeats: the same "
     "picture again, smaller, every arm moved on to its neighbour's place, in less and less time. The file it rests on is public now, and still being checked. OpenAI has a second proof.", 0.6,
     "Levent Alpoga and Tristan Buckmaster claim that a perfectly smooth flow, left alone, can win that fight. Theirs collapses in repeats: the same "
     "picture again, smaller, every arm moved on to its neighbour's place, in less and less time. The file it rests on is public now, and still being checked. OpenAI has a second proof."),
    "Remember that loop. Light runs into it too. But first, look at all six, side by side.",
]


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


HOT = '#d77fb0'                                  # the middle of the spin colours, blue -> pink -> red


def heat(u):
    u = min(1.0, max(0.0, u))
    return mix(BLUE, HOT, 2 * u) if u < 0.5 else mix(HOT, RED, 2 * u - 1)


# ----------------------------------------------------------------------------------------------------- data computed once

def flat_flow():
    """Patches of constant spin carried by their own flow in the plane (vortex blobs, no friction)."""
    rng, P, W = np.random.default_rng(3), [], []
    h = 0.075
    for cx, cy, r, w in ((-1.15, 0.0, 0.78, 1.0), (1.05, 0.25, 0.70, 0.62), (0.1, -1.75, 0.5, 0.3)):
        g = np.arange(-r, r + h, h)
        X, Y = np.meshgrid(g, g)
        m = X ** 2 + Y ** 2 <= r * r
        P.append(np.column_stack([cx + X[m], cy + Y[m]]))
        W.append(np.full(m.sum(), w))
    P, W = np.concatenate(P), np.concatenate(W)
    tr = rng.uniform((-5.6, -3.1), (5.6, 3.1), (420, 2))
    Q, G, d2 = np.concatenate([P, tr]), W * h * h * 6.0, (1.6 * h) ** 2

    def vel(Q):
        dx, dy = Q[:, None, 0] - Q[None, :len(W), 0], Q[:, None, 1] - Q[None, :len(W), 1]
        k = G / (2 * math.pi * (dx ** 2 + dy ** 2 + d2))
        return np.column_stack([-(k * dy).sum(1), (k * dx).sum(1)])
    out, dt = [Q.copy()], 0.02
    for n in range(260):
        for _ in range(4):
            Q = Q + dt * vel(Q + 0.5 * dt * vel(Q))
        out.append(Q.copy())
    return np.array(out, dtype=np.float32), W


def filaments():
    """Two thin vortices at right angles, each carried by the flow of both (regularised Biot-Savart)."""
    n = 520
    s = np.linspace(-1, 1, n)
    s = 7.5 * (0.45 * s + 0.55 * s ** 3)
    A = np.column_stack([s, 0 * s, 0 * s + 0.62])
    Bf = np.column_stack([0 * s, s, 0 * s - 0.62])
    X, Gam, d2, dt = np.stack([A, Bf]), (1.6, 1.6), 0.30 ** 2, 0.03
    L0 = np.linalg.norm(np.diff(X, axis=1), axis=2)

    def vel(X):
        P, V = X.reshape(-1, 3), 0
        for k in (0, 1):
            dl, m = np.diff(X[k], axis=0), 0.5 * (X[k][1:] + X[k][:-1])
            r = P[:, None] - m[None]
            V = V + Gam[k] / (4 * math.pi) * (np.cross(dl[None], r) / ((r ** 2).sum(-1) + d2)[..., None] ** 1.5).sum(1)
        V = V.reshape(X.shape).copy()
        return V
    out, st = [X.copy()], [np.ones_like(L0)]
    for n_ in range(230):
        for _ in range(2):
            X = X + dt * vel(X + 0.5 * dt * vel(X))
        out.append(X.copy())
        st.append(np.linalg.norm(np.diff(X, axis=1), axis=2) / L0)
    return np.array(out, dtype=np.float32), np.array(st, dtype=np.float32)


def prepare(work):
    f = data_path(work, 'p1_fluids.npz')
    if not os.path.exists(f):
        Q, W = flat_flow()
        X, st = filaments()
        np.savez(f, Q=Q, W=W, X=X, st=st)


@lru_cache(maxsize=None)
def data():
    d = np.load(data_path(workdir(), 'p1_fluids.npz'))
    return {k: d[k] for k in d.files}


# ------------------------------------------------------------------------------------------------------------- the tube

R0, OM0 = 0.95, 1.1                              # radius and turning rate of the tube at stretch 1


@lru_cache(maxsize=None)
def spin_phase(t1, d1, t2, d2, top, n=6000, tmax=60.0):
    """The angle turned: the stretch runs from 1 to top over (t1, t1 + d1) and back over (t2, t2 + d2); the rate is OM0 * stretch."""
    tt = np.linspace(0, tmax, n)
    st = 1 + (top - 1) * (ease((tt - t1) / d1) - ease((tt - t2) / d2))
    return tt, st, np.concatenate([[0], np.cumsum(0.5 * (st[1:] + st[:-1]) * np.diff(tt))]) * OM0


def barrel(S, L, r, ph, hot, a=1.0, nx=26, nth=48, waist=None, caps=True):
    """A tube of water of length L and radius r along x, striped so that its turning shows."""
    x, th = np.linspace(-L / 2, L / 2, nx), np.linspace(0, 2 * math.pi, nth + 1)
    X, T = np.meshgrid(x, th, indexing='ij')
    rr = np.full(nx, r) if waist is None else waist(x)
    Y, Z = rr[:, None] * np.cos(T), rr[:, None] * np.sin(T)
    tm = 0.5 * (th[1:] + th[:-1])
    band = 0.5 + 0.5 * np.sign(np.sin(4 * (tm - ph)))
    hh = np.full(nx - 1, hot) if np.isscalar(hot) else 0.5 * (hot[1:] + hot[:-1])
    base = np.array([rgb(heat(h)) for h in hh])
    col = base[:, None, :] * (0.45 + 0.55 * band)[None, :, None]
    S.surface(X, Y, Z, BLUE, a=a, colors=col)
    if caps:
        for e in (0, -1):
            rad = np.linspace(0, rr[e], 5)
            R_, T_ = np.meshgrid(rad, th, indexing='ij')
            cc = np.broadcast_to((base[e][None] * (0.35 + 0.6 * band)[:, None])[None], (4, nth, 3))
            S.surface(np.full_like(R_, x[e]), R_ * np.cos(T_), R_ * np.sin(T_), BLUE, a=a, colors=cc)
            ring = np.column_stack([np.full(60, x[e]), rr[e] * np.cos(np.linspace(0, 2 * math.pi, 61)[:-1]),
                                    rr[e] * np.sin(np.linspace(0, 2 * math.pi, 61)[:-1])])
            S.tube(ring, 0.035, GOLD, a=a, sides=6)


def drops(ax, S, t, L, stretch, a, n=80, seed=5):
    """Drops carried round the tube at the speed of a whirl of fixed circulation, with short tails; those behind are drawn behind."""
    if a <= 0:
        return
    rng = np.random.default_rng(seed)
    x0, r0, p0 = rng.uniform(-0.5, 0.5, n), 1.12 + 1.5 * rng.random(n) ** 1.5, rng.uniform(0, 2 * math.pi, n)
    om = OM0 * (R0 / r0) ** 2 * 1.4
    s = np.linspace(-0.75, 0, 14)[None]
    ph = p0[:, None] + om[:, None] * (t + s)
    P = np.stack([np.broadcast_to(x0[:, None] * L, ph.shape), r0[:, None] * np.cos(ph), r0[:, None] * np.sin(ph)], axis=-1)
    Q = S.project(P)
    for q in Q:
        front = q[-1, 2] > 0
        ax.plot(q[:, 0], q[:, 1], color=BLUE, lw=1.6, alpha=0.55 * a, zorder=6 if front else 1, solid_capstyle='round')
        ax.plot(q[-1:, 0], q[-1:, 1], 'o', color=WHITE, ms=3.6, alpha=0.9 * a, zorder=6 if front else 1, mec='none')


def gauges(ax, st, a, y=1.3):
    """Three bars: length, width, spin, as multiples of what they were."""
    if a <= 0:
        return
    for k, (name, v, c) in enumerate((('length', st, WHITE), ('width', st ** -0.5, WHITE), ('spin', st, heat((st - 1) / 3.2)))):
        x0 = (2.35, 7.0, 10.7)[k]
        txt(ax, x0 - 0.18, y, name, a, size=26, color=GREY, ha='right', slide=0)
        ax.add_patch(mp.Rectangle((x0, y - 0.18), 0.62, 0.36, fc='none', ec=GREY, lw=1.4, alpha=a))
        ax.add_patch(mp.Rectangle((x0, y - 0.18), 0.62 * v, 0.36, color=c, alpha=0.9 * a, lw=0))


# ------------------------------------------------------------------------------------------------------------ the frame

LAP = 1.35                                       # seconds of the first lap of the loop


def ring_loop(ax, t, B, a):
    """The loop itself: spin, pull, stretch, spin. The runner goes round at a steady pace; in beat 5 each lap takes half as long."""
    m = at(t, cue(B, 4, 'Ordinary') - 0.6, 1.0)
    cx, cy, r = lerp(8.0, 3.1, m), lerp(4.5, 6.75, m), lerp(2.2, 0.95, m)
    al = a * B.q(4, 0.0, 0.7)
    c = RED if B.on(5) else BLUE
    th = np.linspace(0, 2 * math.pi, 121)
    ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=DIM, lw=2, alpha=al)
    fs = lerp(32, 23, m)
    for k, (w, ha, dx, dy) in enumerate((('spins faster', 'center', 0, 0.50), ('pulls harder close by', 'left', 0.25, -0.22), ('stretches', 'right', -0.25, -0.22))):
        q = math.pi / 2 - 2 * math.pi * k / 3
        ax.plot([cx + r * math.cos(q)], [cy + r * math.sin(q)], 'o', ms=lerp(12, 7, m), color=WHITE, alpha=al)
        txt(ax, cx + r * math.cos(q) + dx, cy + r * math.sin(q) + dy * lerp(1, 0.75, m), w, al * (1 - (at(t, cue(B, 5, 'each doubling') - 0.4) if B.on(5) else 0)), size=fs, color=WHITE, ha=ha, slide=0)
    if B.on(5):                                    # the lap number is the number of doublings on the red curve
        lap = doublings(t, B)
    else:
        lap = (t - B.s(4)) / LAP
    q = math.pi / 2 - 2 * math.pi * (lap - np.linspace(0.30, 0, 30))
    for k in range(29):
        ax.plot(cx + r * np.cos(q[k:k + 2]), cy + r * np.sin(q[k:k + 2]), color=c, lw=lerp(6, 4, m), alpha=al * (k / 29) ** 1.5, solid_capstyle='butt')
    glowdot(ax, cx + r * math.cos(q[-1]), cy + r * math.sin(q[-1]), c, al, ms=lerp(13, 9, m))


def doublings(t, B):
    """Beat 5: how many doublings the red curve has made: three while the rule is said, then faster and faster, all the rest."""
    a, b, c = cue(B, 5, 'each doubling') - 0.5, cue(B, 5, 'Then all') - 0.2, cue(B, 5, 'one fixed') + 0.3
    return 3.0 * min(1.0, max(0.0, (t - a) / (b - a))) + 8.5 * min(1.0, max(0.0, (t - b) / (c - b))) ** 1.4


def lens(ax, ui, t, B, a, x0, y0):
    """A magnifier on the last moment: the halving steps look the same however far in it goes, so they never run out."""
    q = a * at(t, cue(B, 5, 'infinitely') - 0.3)
    if q <= 0:
        return
    cx, cy, R = 13.1, 3.55, 1.75
    for y in (cy + 0.55 * R, cy - 0.83 * R):
        ui.plot([x0 + 0.08, cx - math.sqrt(max(0.0, R * R - (y - cy) ** 2))], [y0, y], color=GREY, lw=1.4, alpha=0.7 * q, zorder=10)
    ui.add_patch(mp.Circle((x0, y0), 0.17, fill=False, ec=WHITE, lw=2, alpha=q, zorder=11))
    disc = mp.Circle((cx, cy), R, fc='#10141d', ec=WHITE, lw=3, alpha=q, zorder=10)
    ui.add_patch(disc)
    w = 1.3 * (t - cue(B, 5, 'infinitely') + 0.3)                          # doublings of the magnification
    wall = cx + 0.72 * R
    for j in range(40):
        l, r = wall - 1.5 * R * 2.0 ** (w - j), wall - 1.5 * R * 2.0 ** (w - j - 1)
        if r < cx - R or wall - l < 0.02:
            continue
        p = mp.Rectangle((max(l, cx - R), cy - 0.32), max(0.0, r - max(l, cx - R)) - min(0.04, 0.1 * (r - l)), 0.64, color=heat(min(1.0, j / 6)), alpha=0.95 * q, lw=0, zorder=10.5)
        ui.add_patch(p)
        p.set_clip_path(disc)
    ui.plot([wall] * 2, [cy - 1.05, cy + 1.05], color=RED, lw=3, ls=(0, (3, 2)), alpha=q, zorder=10.6)


def stairs(ax, ui, t, B):
    """Beats 4 and 5: the same doublings as stairs; equal treads, then treads that halve against a wall."""
    a = B.win(4, 5)
    if a <= 0:
        return
    f5 = B.q(5, 0.0, 1.4)
    U, x0, y0 = 5.6, 1.7, 1.45                    # one unit of time, the start of the stairs
    H = 1.02                                      # one doubling
    X, Y = lambda s: x0 + U * s, lambda k: y0 + H * k
    ring_loop(ui, t, B, a)
    grow0, grow1 = cue(B, 4, 'doubles') - 0.3, B.e(4) - 0.1
    a0, a = a, a * at(t, cue(B, 4, 'Ordinary') - 0.3, 0.8)
    p = min(1.0, max(0.0, (t - grow0) / (grow1 - grow0)))
    ax.plot([X(0), X(2.32)], [Y(0)] * 2, color=DIM, lw=1.6, alpha=a)
    for j in range(4):                             # each riser is one doubling
        txt(ui, X(0.5 * (j + 1)) + 0.12, Y(j + 0.5), '×2', a * ease((p * 2.15 - 0.5 * (j + 1)) / 0.1)
            * (1 - B.q(5, 0.0, 1.0)), size=26, color=BLUE, slide=0)
    txt(ui, 14.9, 1.0, 'time', a, size=26, color=GREY, ha='right', slide=0)
    txt(ui, 1.45, 2.2, 'spin', a, size=26, color=GREY, ha='right', slide=0)
    # steady growth: first doubling at one half, like the other one; then the same again and again
    dim = 1 - 0.65 * f5
    sx, k = 2.15 * p, np.arange(0, 5)
    px, py = [X(0)], [Y(0)]
    for j in k:
        px += [X(0.5 * (j + 1)), X(0.5 * (j + 1))]
        py += [Y(j), Y(j + 1)]
    m = sx
    xs = np.linspace(0, m, 200)
    glow(ax, X(xs), Y(2 * xs), BLUE, a * dim, lw=3)
    for j in range(5):
        s = 0.5 * (j + 1)
        g = ease((m - 0.5 * j) / 0.12)
        if g > 0:
            e = min(s, m)
            ax.plot([X(0.5 * j), X(e)], [Y(j)] * 2, color=BLUE, lw=1.6, alpha=0.55 * a * dim)
            if m >= s:
                ax.plot([X(s)] * 2, [Y(j), Y(j + 1)], color=BLUE, lw=1.6, alpha=0.55 * a * dim)
    if p > 0:
        glowdot(ax, X(m), Y(2 * m), BLUE, a * dim)
        txt(ui, 14.9, Y(0.9), 'each doubling takes as long as the last', at(t, cue(B, 4, 'steady') - 0.2) * a * (1 - f5), size=26, color=BLUE, ha='right', slide=0)
    # growth that feeds itself: y = 1/(1 - s), 2^k at s = 1 - 2^-k
    if B.on(5):
        kk = doublings(t, B)
        s = 1 - 2.0 ** -kk
        w = at(t, cue(B, 5, 'one fixed') - 0.2, 0.7)
        ax.plot([X(1)] * 2, [Y(-0.25), Y(13)], color=RED, lw=2.2, ls=(0, (5, 4)), alpha=a * w)
        q = np.linspace(0, kk, 400)
        glow(ax, X(1 - 2.0 ** -q), Y(q), RED, a, lw=3.4)
        for j in range(12):
            if kk > j:
                e = min(1 - 2.0 ** -(j + 1), s)
                ax.add_patch(mp.Rectangle((X(1 - 2.0 ** -j), Y(0) - 0.30), X(e) - X(1 - 2.0 ** -j) - 0.02, 0.2, color=heat(j / 5), alpha=0.9 * a, lw=0))
                ax.plot([X(1 - 2.0 ** -j), X(e)], [Y(j)] * 2, color=RED, lw=1.6, alpha=0.7 * a)
                if s >= 1 - 2.0 ** -(j + 1):
                    ax.plot([X(1 - 2.0 ** -(j + 1))] * 2, [Y(j), Y(j + 1)], color=RED, lw=1.6, alpha=0.7 * a)
        glowdot(ax, X(s), Y(kk), RED, a)
        half = at(t, cue(B, 5, 'half as long') - 0.3)
        txt(ui, X(0.0), 4.85, 'each doubling takes', half * a, size=26, color=RED, slide=0)
        txt(ui, X(0.0), 4.30, 'half as long as the last', half * a, size=26, color=RED, slide=0)
        txt(ui, X(1) + 0.3, 7.0, 'a model', at(t, B.s(5) + 0.3) * a, size=24, color=GREY, slide=0)
        txt(ui, X(1) + 0.3, 7.65, 'infinite, at a finite time', w * a, size=32, color=RED, slide=0)
        lens(ax, ui, t, B, a, X(1), Y(0) - 0.2)


# ---------------------------------------------------------------- a collapse that repeats: nineteen arms, two waves against each other

ARMS, STEP = 19, math.log(2)                     # arms as reported; the log-time step (time left halves) is chosen for the picture


def arms_rgb(X, Y, tau, r0=2.0, px=0.02, zoomed=False, twist=0.0):
    """An illustrative field with the reported symmetry of the claimed profile, at the time tau before the collapse (1 at the start).

    With s = -log tau and rho = r/(r0 sqrt tau): two waves of 19 arms, cos(19 th +- (A log rho - phi)), phi = 2 pi s/STEP, A = 4 pi/STEP. After
    one step of s each wave has turned by one arm spacing, one forward, one backward; far out the phase is a function of r alone, so the
    outer arms stand still while the middle collapses. Colour: how fast it spins, 1/r^2 outside the core, 1/tau inside."""
    r2 = (X ** 2 + Y ** 2) / r0 ** 2
    r2 = r2 + 1e-9
    th = np.arctan2(Y, X) + twist
    A = 4 * math.pi / STEP
    s = -math.log(tau)
    rho2 = r2 / tau
    lr = 0.5 * np.log(rho2 + 0.18)                # log rho, smoothed in the core
    ph = 2 * math.pi * s / STEP
    f = np.cos(ARMS * th + A * lr - ph) + 0.5 * np.cos(ARMS * th - A * lr + ph)
    core = rho2 ** 2 / (0.10 + rho2 ** 2)
    fine = np.clip((np.sqrt(r2) * r0 / (16 * px)) ** 2, 0, 1)             # arms finer than the pixels fade to a glow
    f = np.clip(0.5 + 0.62 * f, 0, 1) ** 1.6 * core * fine + 0.75 * np.exp(-rho2 / 0.16) + 0.5 * (1 - fine) * core
    hot = -0.5 * np.log2(r2 + 0.5 * tau) if not zoomed else -0.5 * np.log2(rho2 + 0.5)
    u = np.clip((hot + (0.3 if not zoomed else 1.1)) / (4.6 if not zoomed else 2.2), 0, 1)[..., None]
    c0, c1, c2 = rgb(BLUE), rgb(HOT), rgb(RED)
    col = np.where(u < 0.5, c0 + (c1 - c0) * 2 * u, c1 + (c2 - c1) * (2 * u - 1))
    bg = rgb('#0b0e16')
    return bg + (col - bg) * np.clip(f, 0, 1)[..., None]


@lru_cache(maxsize=4)
def grid(w, h, x0, x1, y0, y1):
    return np.meshgrid(np.linspace(x0, x1, w), np.linspace(y0, y1, h))


def truce(ax, ui, t, B):
    """Beat 6: a whirl held by a steady outside pull keeps one width (Burgers' vortex, an exact solution); then a look down its axis."""
    turn = B.q(7, 0.0, 1.5)
    a = B.win(6, 7) * (1 - B.q(7, 1.0, 0.9))
    if a <= 0:
        return
    core = 0.62
    S = Scene3(rot3(lerp(0.42 - 0.10 * B.q(6, 0, 12), math.pi / 2, turn), lerp(0.30, 0, turn)), 8.0, 4.55, lerp(1.0, 1.4, turn), persp=0.03 * (1 - turn))
    barrel(S, 12.8, core, OM0 * 1.5 * (t - B.s(6)), 0.0, a=0.99, nx=60, caps=False)
    S.draw(ax, a)
    rng, g, n = np.random.default_rng(11), 0.62, 70   # drops of the exact flow: r falls as exp(-g s/2), x grows as exp(g s)
    life = 7.5
    off, side, p0, h0 = rng.random(n) * life, rng.choice([-1, 1], n), rng.uniform(0, 2 * math.pi, n), 0.05 + 0.10 * rng.random(n)
    tau = np.linspace(-0.5, 0, 9)[None] + ((t - B.s(6) + 20 + off) % life)[:, None]
    r = 3.6 * np.exp(-g * tau / 2)
    swirl = 2.3 * np.cumsum((1 - np.exp(-(r / core) ** 2)) / r ** 2, axis=1) * (0.5 / 8) + p0[:, None] + 2.3 / (g * 3.6 ** 2) * np.exp(g * tau[:, :1])
    q = S.project(np.stack([side[:, None] * h0[:, None] * np.exp(g * tau), r * np.cos(swirl), r * np.sin(swirl)], axis=-1))
    fd = np.clip(tau[:, -1] / 0.6, 0, 1) * np.clip((life - tau[:, -1]) / 0.8, 0, 1) * a
    for j in range(n):
        z = 6 if q[j, -1, 2] > 0 else 1
        ax.plot(q[j, :, 0], q[j, :, 1], color=WHITE, lw=1.5, alpha=0.5 * fd[j], zorder=z, solid_capstyle='round')
        ax.plot(q[j, -1:, 0], q[j, -1:, 1], 'o', ms=3.4, color=WHITE, alpha=0.95 * fd[j], zorder=z, mec='none')
    lab = 1 - B.q(7, 0.0, 0.5)
    aa, ab = at(t, cue(B, 6, 'under a steady') - 0.1) * lab, at(t, B.s(6) + 0.1) * lab
    push = lambda w0: 0.16 * math.sin(3.2 * t + w0)                       # the two pulls take turns, and neither wins
    for s_ in (-1, 1):
        arrow(ax, 8.0, 4.55 + s_ * (1.85 + push(0)), 8.0, 4.55 + s_ * (0.86 + push(0)), aa, color=GOLD, lw=4.5, head=28, zorder=8)
        for dx in (-2.3, 2.3):
            y1 = 4.55 + s_ * 0.62 + 0.13 * dx
            arrow(ax, 8 + dx, y1, 8 + dx, y1 + s_ * (1.05 - push(0)), ab, color=TEAL, lw=4.5, head=28, zorder=8)
    txt(ui, 8.0, 6.95, 'the pull squeezes', aa, size=28, color=GOLD, ha='center', slide=0)
    txt(ui, 10.65, 3.0, 'friction smears', at(t, cue(B, 6, 'the faster') - 0.1) * lab, size=28, color=TEAL, slide=0)


def collapse(ax, ui, t, B):
    """Beats 7 and 8: the claimed collapse, drawn with its reported symmetry; its time bar has the halving steps of the stairs; then light."""
    if not B.on(7):
        return
    a = B.q(7, 0.9, 1.2)
    t0 = B.s(7) + 1.4
    T = B.e(7) - 0.5 - t0                         # the time left runs out evenly, so each repeat takes half as long as the one before
    tau = max(2.0 ** -11, min(1.0, 1 - (t - t0) / T))
    away = at(t, cue(B, 8, 'Light') - 0.8, 1.4)                             # the claimed picture gives way to light, and comes back to be the sixth of six
    ray = away * (1 - at(t, cue(B, 8, 'But first') - 0.3, 1.0))
    fade_ = a * (1 - ray)
    if fade_ > 0:
        X, Y = grid(960, 540, -8.0, 8.0, -4.5, 4.5)
        im = arms_rgb(X, Y, tau, r0=6.0, px=16 / 960)
        w = np.clip(1.25 - np.hypot(X / 7.4, Y / 4.3) ** 4, 0, 1)[..., None]
        w = w * np.clip((Y + 3.55) / 0.5, 0, 1)[..., None]
        ax.imshow(np.concatenate([im, w * fade_], axis=2), extent=(0, 16, 0, 9), origin='lower', zorder=2, interpolation='bilinear')
        # the time bar: one block for each repeat, each half as long as the one before
        x0, x1, y = 4.6, 11.4, 1.0
        done = 1 - tau
        ab = B.q(7, 2.2, 0.8) * (1 - away)
        for k in range(9):
            b0, b1 = 1 - 2.0 ** -k, 1 - 2.0 ** -(k + 1)
            ax.add_patch(mp.Rectangle((x0 + (x1 - x0) * b0, y), (x1 - x0) * (b1 - b0) * 0.97, 0.22, fc='none', ec=DIM, lw=1, alpha=ab, zorder=6))
            if done > b0:
                ax.add_patch(mp.Rectangle((x0 + (x1 - x0) * b0, y), (x1 - x0) * (min(b1, done) - b0) * 0.97, 0.22, color=heat(k / 5), alpha=ab, lw=0, zorder=6))
        ax.plot([x1, x1], [y - 0.1, y + 0.32], color=RED, lw=2.5, alpha=ab, zorder=7)
        txt(ui, x0 - 0.2, y + 0.11, 'repeats', ab, size=26, color=GREY, ha='right', slide=0)
        txt(ui, 0.6, 8.35, 'claimed, still being checked', B.q(7, 1.2, 0.8) * (1 - away), size=30, color=YELLOW, slide=0)
        txt(ui, 15.4, 8.35, 'drawn from its symmetry only', B.q(7, 1.6, 1.0) * (1 - away), size=20, color=GREY, ha='right', slide=0)
    cx = lerp(8.0, 11.2, ease(ray))
    glowdot(ax, cx, 4.5, RED, ease((0.03 - tau) / 0.03), ms=9 + 1.5 * math.sin(5 * t), r=4, zorder=9)
    if ray > 0:                                    # another thing that closes in on one point
        S = Scene3(rot3(0.32, 0.30), cx, 4.5, 1.35, persp=0.03)
        u = at(t, cue(B, 8, 'Light') - 0.6, 1.6)
        for p_ in np.linspace(0, 2 * math.pi, 25)[:-1]:
            e = S.project(np.array([[-6.4, 1.75 * math.cos(p_), 1.75 * math.sin(p_)], [0, 0, 0]]))
            ax.plot([e[0, 0], e[0, 0] + (e[1, 0] - e[0, 0]) * u], [e[0, 1], e[0, 1] + (e[1, 1] - e[0, 1]) * u], color=GREEN, lw=1.8, alpha=0.45 * ray, zorder=7)
        for k in range(5):                         # wavefronts running in to the focus
            f = ((t - B.s(8)) * 0.42 + k / 5) % 1.0
            c_ = np.linspace(0, 2 * math.pi, 61)
            e = S.project(np.column_stack([np.full(61, -6.4 * (1 - f)), 1.75 * (1 - f) * np.cos(c_), 1.75 * (1 - f) * np.sin(c_)]))
            glow(ax, e[:, 0], e[:, 1], GREEN, ray * min(1, 6 * f), lw=2.2, r=2, zorder=8)
        txt(ui, 5.6, 7.7, 'light', ray * at(t, cue(B, 8, 'Light') - 0.1) * (1 - at(t, cue(B, 8, 'But first') - 0.2, 0.4)), size=34, color=GREEN, ha='center', slide=0)


def draw(fig, t, B):
    six = at(t, cue(B, 8, 'look at all') - 0.2, 1.3)        # the last picture shrinks into its place among six
    r_ = lerp(1.0, 4.85 / 16, six)
    rect = (lerp(0.5, 13.05 / 16, six) - r_ / 2, lerp(0.5, 3.0 / 9, six) - r_ / 2, r_, r_)
    if six > 0:
        fr = cam(fig, zorder=20)
        for i, c in enumerate((BLUE, TEAL, GOLD, GREEN, PURPLE, RED)):
            gx, gy = 2.95 + 5.05 * (i % 3), 6.35 - 3.35 * (i // 3)
            q = six if i == 5 else at(t, cue(B, 8, 'all six') + 0.12 * i, 0.5)
            w, h = 4.85, 4.85 * 9 / 16
            if i == 5:
                gx, gy, w, h = 16 * (rect[0] + r_ / 2), 9 * (rect[1] + r_ / 2), 16 * r_, 9 * r_
            fr.add_patch(mp.FancyBboxPatch((gx - w / 2, gy - h / 2), w, h, boxstyle='round,pad=0,rounding_size=0.12', fill=False, ec=mix(BG, c, 0.75), lw=2, alpha=q))
        txt(fr, 13.05, 1.98, 'claimed', at(t, cue(B, 8, 'side by') - 0.1), size=26, color=RED, ha='center', slide=0,
            bbox=dict(boxstyle='round,pad=0.2', fc=BG, ec='none', alpha=0.85 * at(t, cue(B, 8, 'side by') - 0.1)))
    ax = cam(fig, zorder=0, rect=rect)
    ui = cam(fig, zorder=10, rect=rect)
    heading(ui, 'Can water spin itself to infinity?', B.a(0, 0.8) * (1 - B.q(1, 0.0, 0.8)))
    # beats 0 to 2: one tube
    a = 1 - B.q(2, 3.0, 1.2)
    t1 = cue(B, 1, 'its ends') - 0.1
    d1 = cue(B, 1, 'faster') + 0.1 - t1
    tt, sts, phs = spin_phase(t1, d1, B.s(2) + 0.1, 1.8, 4.2)
    st, ph = np.interp(t, tt, sts), np.interp(t, tt, phs)
    turn = max(B.q(2, 0.6, 2.4), 1 - at(t, 0.9, 2.6))                       # swing round to look down the axis
    if a > 0:
        yaw = lerp(0.62 - 0.10 * math.sin(0.25 * t), math.pi / 2, turn)
        S = Scene3(rot3(yaw, lerp(0.30, 0.0, turn)), 8.0, lerp(4.6, 4.5, turn), lerp(keyed(t, [(B.s(0), 1.55), (B.s(1) + 1.5, 1.75), (B.s(1) + 7.0, 1.10), (B.s(2) + 0.1, 1.10), (B.s(2) + 1.8, 1.7)]), 1.36, turn), persp=0.02 * (1 - turn))
        L, r = 2.9 * st, R0 * st ** -0.5
        barrel(S, L, r, ph, (st - 1) / 3.2, a=0.99)
        S.draw(ax, a * at(t, 1.0, 1.2), zorder=3)
        drops(ax, S, t, L, st, a * (1 - 0.6 * B.q(1, 0.5, 1.5)))
        rings = 1 - at(t, 0.8, 1.2)                # the whirl the section before ended on
        if rings > 0:
            q = np.linspace(0, 2 * math.pi, 121)
            for r0, c in ((3.22, GOLD), (2.35, BLUE), (1.61, BLUE), (1.0, BLUE), (0.54, BLUE)):
                glow(ax, 8 + r0 * np.cos(q), 4.45 + r0 * np.sin(q), c, rings * (0.85 if c == GOLD else 0.55), lw=2.4, r=2)
        pull = at(t, cue(B, 1, 'pull on') - 0.2) * (1 - B.q(2, 0, 0.6))
        if pull > 0:
            for s_ in (-1, 1):
                e = S.project(np.array([[s_ * (L / 2 + 0.25), 0, 0], [s_ * (L / 2 + 1.35), 0, 0]]))
                arrow(ax, e[0, 0], e[0, 1], e[1, 0], e[1, 1], pull, color=WHITE, lw=5, head=32, zorder=8)
        gauges(ui, st, at(t, t1 - 0.3) * (1 - B.q(2, 0.6, 0.8)))
        txt(ui, 8.0, 2.15, 'the same water inside', at(t, cue(B, 1, 'The water inside') - 0.1) * (1 - at(t, cue(B, 1, 'And like') + 0.4)), size=26, color=GOLD, ha='center', slide=0)
    # beat 2: the plane
    b = B.q(2, 3.0, 1.2) * (1 - B.q(3, 0, 0.7))
    if b > 0:
        d = data()
        Q, W = d['Q'], d['W']
        f = min(len(Q) - 1.001, max(0.0, (t - B.s(2) - 3.0) * 25))
        i = int(f)
        q = Q[i] + (Q[i + 1] - Q[i]) * (f - i)
        n, sc = len(W), 1.36
        g_ = (4.5 + sc * q[n:, 1] > 1.75)
        ax.scatter(8 + sc * q[n:, 0][g_], 4.5 + sc * q[n:, 1][g_], s=9, color=GREY, alpha=0.45 * b, lw=0, zorder=2)
        for w in np.unique(W):
            m = np.nonzero(W == w)[0]
            m = m[4.5 + sc * q[m, 1] > 1.75]
            ax.scatter(8 + sc * q[m, 0], 4.5 + sc * q[m, 1], s=30, color=heat((w - 0.3) / 0.8), alpha=0.95 * b, lw=0, zorder=3)
        k = np.nonzero(W == 1.0)[0][37]            # one drop, followed
        px, py = 8 + sc * q[k, 0], 4.5 + sc * q[k, 1]
        lo = max(0, i - 45)
        ax.plot(8 + sc * Q[lo:i + 1, k, 0], 4.5 + sc * Q[lo:i + 1, k, 1], color=GOLD, lw=2, alpha=0.8 * b, zorder=5)
        ax.plot([px], [py], 'o', ms=13, mfc='none', mec=GOLD, mew=2.6, alpha=b, zorder=6)
        txt(ui, 0.7, 1.35, 'colour: how fast each drop spins', b, size=23, color=GREY, slide=0)
        txt(ui, 15.3, 1.35, 'without friction: carried around, never raised', b * at(t, cue(B, 2, 'Each drop') - 0.1), size=23, color=GOLD, ha='right', slide=0)
    # beat 3: two whirls in space
    c = B.q(3, 0.1, 0.9) * (1 - B.q(4, 0, 0.7))
    if c > 0:
        d = data()
        X, sts = d['X'], d['st']
        L3 = B.e(3) - B.s(3)
        f = min(len(X) - 1.001, max(0.0, (t - B.s(3) - 0.8) / (L3 - 1.2) * (len(X) - 1)))
        i = int(f)
        P = X[i] + (X[i + 1] - X[i]) * (f - i)
        s_ = sts[i] + (sts[i + 1] - sts[i]) * (f - i)
        S = Scene3(rot3(0.75 - 0.05 * (t - B.s(3)), 0.36), 8.0, 4.6, 1.45 + 0.1 * B.span(3), persp=0.03)
        for j in (0, 1):
            m = slice(8, -8, 2)
            z = np.concatenate([s_[j], s_[j][-1:]])[m]
            col = np.array([rgb(heat((v - 1) / 2.2)) for v in z])
            S.tube(P[j][m], 0.25 / np.sqrt(np.maximum(z, 0.7)), BLUE, closed=False, colors=col, sides=12)
        S.draw(ax, c)
        txt(ui, 15.4, 1.2, 'two whirls, each carried by the flow of both', c * B.q(3, 0.8, 1.0), size=23, color=GREY, ha='right', slide=0)
    stairs(ax, ui, t, B)
    truce(ax, ui, t, B)
    collapse(ax, ui, t, B)
