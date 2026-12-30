"""The Ricci flow: the billiard's universe under the other law. One push, read as a change of speed, makes the shape bounce forever; read as a
speed, it makes the shape round and ends it in a finite time.

The viewer should come away knowing why the flow rounds and ends things (nothing can overshoot, and curvature feeds itself by light's focusing
law), what that has to do with the light cone (outside it the flow closes down onto the cone, inside it opens forever), why it answers
Poincare's question, and that the notch of the Yang-Mills section is this flow on the group's own three-sphere.

Claims (T = theorem of the tree, C = classical, N = computed here; HF = Vendor/Whole/Dec25/HalphenFlow, PF = Vendor/Whole/Dec25/PenroseFocusing,
VJ = Vendor/Whole/Dec25/VortexJoins):
- one push, two laws: `wallForce` is the acceleration of the logarithms of the three widths in Einstein's vacuum equations and their velocity in
  the Ricci flow -> T HF/ClosedUniverse.lean:124 one_force_two_laws, :101 isRicciFlow_still_iff. Both in the clock of the billiard; in its own
  clock the flow has the same push divided by the square of the volume. The Ricci blob is drawn against its own clock, its arrows scaled to the largest
- the start: widths 1 : 1.35 : 1.73, the worked example of ClosedUniverse.lean's docstring -> N, life 1.8322 (docstring 1.83), bound 2.254
- Einstein's blob: b'' = wallForce(b) with the constraint, toward the Bang, by `sec.p3_billiard.universe` -> N; the constraint holds to 1.3e-3 at worst
  and 1.6e-12 in the median, and an independent integration, run to log s = 2.4 (the first three bounces), gives the same shape to 4e-4. The starting speeds are a choice (the constraint
  leaves a circle of them). Drawn on a log scale without the overall shrinking; at the start that is the true shape
- "again and again": every such solution with three different widths approaches a billiard -> T Dec24/GravityLaw/BianchiNine.lean:188 approach, :243
  approach_inside_iff; that the bounces never stop -> C. Under Einstein's law this universe shrinks away too: what never rests is its shape
- the table's point is a function of -b, the logarithms in a chosen unit of length; both balls use the same unit -> the drawing's choice. On the table
  even a blob that shrank without changing its shape would drift to the middle; so the right-hand beads stand at the differences of the
  logarithms, the shape alone, and it is they that show the rounding. The two laws run on clocks of their own, as the screen says
- nothing overshoots: the unevenness never grows and the order of the widths is kept -> T HF/ClosedUniverse.lean:210 aniso_antitone, :222
  aniso_rate_neg, HF/WholeLife.lean:302 order_kept; ends round -> T HF/EveryUniverse.lean:223 uni_ends_round. "The longest gives way first" -> N
  (at the start the other two widths still grow a little)
- gone in a finite time when the curvature starts positive -> T HF/UniverseLife.lean:22 universe_life (less than 3/(2 R(0)))
- curvature feeds itself by the focusing law rho' = rho^2 -> T PF/RicciFocus.lean:61 einstein_flow_is_ray, for spaces curved alike everywhere; for the
  uneven blob R' = 2 |Ric|^2 -> T HF/ClosedUniverse.lean:231 scal_rate; one proof bounds both lives -> T RicciFocus.lean:130 ricci_life
- of blobs that start with equal scalar curvature ("overall curvature") the round one lasts longest -> the bound with T VJ/RoundThree.lean:141 roundThree_posDef_iff (R = 6, life
  1/4 = 3/12). Drawn: scalar curvature 1 at the start, lives 0.768, 1.219, 1.5; the green outline is the mean width -> N.
  False at equal volume: widths 1 : 1 : 6 last 1.445 times as long as the round blob -> N
- the light cone: in flat space-time with two directions of space, q = x^2 + y^2 - z^2. The surface q = R^2 has Ric = + g/R^2 and flows by
  R^2 -> R^2 - 2t; the bowl q = -L^2 is the half-plane, Ric = - g/L^2, and flows by L^2 -> L^2 + 2t; so q falls at the rate 2 on both sides, and
  Penrose's position -1/(2 lambda) is -q/2 -> C, recomputed here from the metric tensors; NOT in the tree, which has the abstract statements:
  T VJ/RicciHomothety.lean:118 isRicciFlow_of_isEinstein, :203 halfPlane_ricciFlow, :215 tile_area_flow, RicciFocus.lean:68 flow_position, :74
  flow_ends_iff, :84 halfPlane_position. Showing the flow as nested surfaces is the picture's choice: only the inner metric is determined
- the lines on the outer surface are light rays, slope 45 degrees at every size -> C (computed); the same ruled surface as the twisted bundle in p3_focus
- the flow keeps every light cone -> T RicciFocus.lean:163 cone_iff, :173 ricci_on_null, for Einstein metrics only (a change of scale); false in general
- curvature here is that of the metric space-time induces; to the eye both surfaces curve otherwise -> said on screen
- the bowl's tiles are drawn about the centre of the billiard's table; in gold that table, 0 < x < 1, |z - 1/2| > 1/2, with its three walls, as in beat 0
- it is not one flow running through the cone: the outer surface has one direction of time, the bowl none. One rule on each side, one clock
- Poincare's question, about closed spaces of three dimensions; Hamilton's flow (1982); Perelman's surgery and proof (2002 to 2003) -> C, not in the tree
  and not claimed by the project
- when every loop can be pulled shut the flow with surgery is gone in a finite time, and what goes is spheres -> C (Perelman 2003; Colding and
  Minicozzi). A piece that is all neck and cap need not get round first, so the voice says "a sphere as it goes", of its kind, not of its shape
- one dimension up loops are not enough: a sphere times a sphere is closed, four-dimensional, lets every loop be pulled shut, and is no sphere; if every sphere in it can be
  pulled shut as well, it has the shape (the homotopy type) of the four-sphere -> C (Hurewicz, Whitehead). The loop and the sphere that close on screen, and the ball in the dashed
  ring that stands for the space in question -> schematic, said on screen. "A machine-checked claim says no, for smooth spaces": a smooth closed four-dimensional space with the
  homotopy type of the four-sphere that is not smoothly the four-sphere; OpenAI, 4 December 2026, and a second Lean proof by Levent Alpöge, 7 December; both checked by Andrew
  Sutherland (math.mit.edu/~drew/exotic4sphere, 8 December 2026) -> claimed: the written papers have no outside review yet (arXiv:2612.09805); nothing of it is in the tree (moved here from
  p1_burst). As a space without its smoothness it is a sphere (Freedman, 1982): hence "for smooth spaces"
- the dumbbell: the Ricci flow of a three-dimensional space ds^2 + psi^2 (round two-sphere), pinch included -> N (`neck_flow`; on the round sphere it
  gives the exact radius to 2e-4 and the end at 0.2494, exact 0.25). The cut is made by hand, with a round cap: a stand-in for Perelman's
- loops on surfaces stand in for loops in three-dimensional spaces -> schematic, said on screen
- the twists of one side form a three-sphere -> C (SU(2)); its curvature is one number times its metric -> T .lake/ym_gap/YMGap/RicciFlow.lean:94
  ricciForm_eq (Milnor's formula taken as the definition). A step to a coarser grid is the flow of the leading term, exactly -> T :154
  hatBeta_coarse; of the coupling itself up to a bounded drift ("nearly") -> T :179 transfer_ricci. The coupling is the size squared: even notches
- the existence proof follows the flow only down to its reference level, whose size squared is above 650000 -> RicciFlow.lean, "What this is and is not",
  and extinction_gt; the leading term continued would vanish -> T :210 flow_extinction. Past the line on the bars nothing is proved, so bars, grid
  and sphere are ghosts there; how many bars stand before the line is the drawing's choice. A gap: open, and no gap follows from the flow
- "the tighter they're held, the bigger it is": the size squared is the coupling's inverse, so the sphere is drawn growing while the spread keeps its size;
  the yellow blocks are the notch, the same drop at every step -> hatBeta_coarse, schematic in scale
- the spread of the twists has a fixed size when the sphere is measured by the coupling -> C (leading order at weak coupling); drawing schematic
- the two laws meet: the squared widths under the flow solve Einstein's equations with the force times -4, a rate 2i of time -> T HF/ImaginaryTime.lean:97
  flow_mixmasterAt; the converse is false (the flow is some of the solutions), hence "contain"
- the light that runs inward over the rings is the same life again, from the start to the end -> the drawing
- the nested blobs are a patch of four-dimensional vacuum -> T HF/Instanton.lean:280 flow_ricci_flat. Drawn: semi-axes 2 e^(2c), the fourth distance is twice the
  flow's own time (N dt = 2 ds, from :276 instanton) -> N. Laid flat the rings are a map: true
  only for the round blob, whose space is flat -> T HF/Graviton.lean:450 flat_iff_round. The arrow runs from the outer ring to the end, along the
  short axis: 3.645 drawn, 3.664 true. Only a patch: outward from this blob the space goes on for 0.68 and there its curvature is infinite -> N
- the whole life is a point sliding down the middle line of the half-plane -> T HF/WholeLife.lean:284 ricci_flow_whole_life (one Moebius map, the point
  stays on the axis), HF/ModularUniverse.lean:195 uni_shape. It carries the ratio of the differences of the three faces, so it is not the point
  the same blob has on the billiard's table ("read another way"). Down, from 0.845 to 0.508, and it stops at an ordinary point -> N, lambda checked against theta functions to 1e-15, one Moebius map to 4e-9
- the grid of the point iy is the rectangle 1 by y -> C
Not used: the unevenness is the scale squared times E4 (HF/UniverseCurve.lean:66 theta_invariants), which counts E8's points
(Vendor/Nov02/CascadeBridge.lean:848 thetaE8MF_eq_E4_vendored); true, checked, and it needs a picture of its own.
Changed from the last cut: (27 December) the claim one dimension up comes here from p1_burst, at the end of beat 6; beat 7 goes back to three dimensions in words. The section was new
on 26 December.
"""
from engine import cue as word_at
from kit import *
from sec.p3_billiard import (C_R, RHO, fold_arr, DIRS, CEN, RAD, WALLS, big_triangle, to_disc, tiles, tiling, to_plane, universe, pline, pfill,
                             lab)

TITLE = 'The flow that rounds space off'
BEATS = [
    ("That ball never settles down. Draw its universe as a blob with three widths. Curvature pushes on each. For Einstein, a push changes the "
     "speed, so as it all shrinks the widths overshoot and trade, again and again.", 0.6),
    ("Now let the very same push be the speed. Nothing overshoots. The longest width gives way first, the blob grows rounder as it shrinks, and in "
     "a finite time it's gone. That's the Ricci flow.", 0.7),
    ("Why must it end? The tighter space curves, the faster it tightens: the runaway law that focused our light. Among blobs that start with the "
     "same overall curvature, the round one lasts longest.", 0.7),
    ("Light shows it too. Straight light rays, woven round one point of flat space-time, make a narrow waist, like our twisted bundle. Let it flow. "
     "Every ray keeps its slope and slides in, until all of them lie on the light cone. There it ends.", 0.7),
    ("Inside the cone is a bowl: Henri Poincaré's half-plane, the home of our billiard table. It curves the other way, so the same flow, at the same "
     "pace, opens it forever.", 1.0),
    ("A sphere closes instead. Poincaré asked: if a closed space of three dimensions lets every loop be pulled shut, must it be a sphere? On a "
     "doughnut, some loops catch.", 0.6),
    ("Richard Hamilton's idea was to let the space flow until it's round. A neck may pinch first. Grigori Perelman showed how to cut there and go "
     "on. If every loop pulls shut, every piece is gone in a finite time, and each one is a sphere as it goes. So it was a sphere all along. "
     "One dimension up, with spheres pulled shut as well as loops, a machine-checked claim says no, for smooth spaces.", 0.7),
    ("Back in three dimensions, that sphere is also inside the simplest Yang–Mills theory: it's all the twists one side of the grid can have, and the tighter they're "
     "held, the bigger it is. Step back to a coarser grid, and it shrinks, nearly as this flow shrinks a sphere. That was the notch. The existence "
     "proof follows it only part of the way down. Whether there's a gap is decided further on, and that's open.", 0.8),
    ("The two laws even meet. Turn Einstein's time imaginary, into one more direction of space, and his equations contain the flow: the shrinking "
     "blobs nest, and fill a patch of empty world, in four dimensions.", 0.7),
    ("Read another way, the blob's whole life is a point sliding down Poincaré's half-plane, one shape of grid after another. So what do all the "
     "grids look like together?", 1.2),
]



def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def word(B, i, frag):
    """The same, counted from the start of the beat."""
    return cue(B, i, frag) - B.s(i)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


SIDES = (1.0, 1.35, 1.73)                             # the tree's worked example (HalphenFlow/ClosedUniverse.lean, docstring)
KAPPA = 1.5                                           # the unit of length: the logarithms -b of the three sides add up to this at the start
PHI0 = 0.52                                           # the direction in which Einstein's universe starts, on the table
FLOW = '#5b9bd5'                                      # the blob and the ball of the Ricci flow


# =============================================================================================================== the two laws

def push(b):
    """wallForce of the tree (BianchiNine/Vacuum.lean:36), b the logarithms of the three widths."""
    A = np.exp(2 * np.asarray(b, float))
    return np.stack([0.5 * ((A[..., (i + 1) % 3] - A[..., (i + 2) % 3]) ** 2 - A[..., i] ** 2) for i in range(3)], -1)


def ric(b):
    return -push(b) / np.exp(2 * np.sum(b, -1))[..., None]


def flow(sides, n=600):
    """The Ricci flow b' = -Ric of the three widths, in its own time; n moments evenly spaced in time, the last one at the end."""
    b, s, out = np.log(np.asarray(sides, float)), 0.0, []
    while b.mean() > -9:
        out.append([s, *b])
        h = 0.004 * min(math.exp(2 * b.max()), 1 / np.abs(ric(b)).max())
        k1 = -ric(b)
        k2 = -ric(b + h / 2 * k1)
        k3 = -ric(b + h / 2 * k2)
        k4 = -ric(b + h * k3)
        b, s = b + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4), s + h
    P = np.array(out)
    t = np.linspace(0, s, n)
    return t, np.stack([np.interp(t, P[:, 0], np.exp(2 * P[:, i])) for i in (1, 2, 3)], 1) ** 0.5       # e^(2b) is nearly linear at the end


def agm_K(k):
    a, b = 1.0, math.sqrt(1 - k * k)
    for _ in range(40):
        a, b = (a + b) / 2, math.sqrt(a * b)
    return math.pi / 2 / a


def height(w):
    """The height y of the universe's point iy: lambda(iy) = (p - q)/(p - r), p > q > r the products of two squared widths."""
    A = np.sort(np.asarray(w, float) ** 2)
    p, q, r = A[1] * A[2], A[2] * A[0], A[0] * A[1]
    lam = (p - q) / (p - r)
    return agm_K(math.sqrt(1 - lam)) / agm_K(math.sqrt(lam))


# ===================================================================== the neck: a three-dimensional space with an axis, under the flow

def _poles(psi, h):
    for a, b in ((1, 2), (-2, -3)):                    # psi is odd in the distance from each pole, with slope one there
        psi[a] = h - (2 * h - psi[b]) / 8
    psi[0] = psi[-1] = 0
    return psi


def neck_flow(psi, L, stop=None, rec=0.0012):
    """Ricci flow of ds^2 + psi(s)^2 (round two-sphere): psi_t = psi_ss - (1 - psi_s^2)/psi, lengths stretching at the rate 2 psi_ss/psi.
    Returns [(t, psi on an even grid, length)]."""
    n, t, out = len(psi), 0.0, [(0.0, psi.copy(), L)]
    x, j = np.linspace(0, 1, n), np.arange(n)
    mid = (j > n // 4) & (j < 3 * n // 4)
    while t < 1:
        h = L / (n - 1)
        dt, p = 0.12 * h * h, psi[1:-1]
        ss, d = (psi[2:] - 2 * p + psi[:-2]) / h ** 2, (psi[2:] - psi[:-2]) / (2 * h)
        k = ss / p
        k = np.concatenate([[(4 * k[0] - k[1]) / 3], k, [(4 * k[-1] - k[-2]) / 3]])
        v = np.concatenate([[0], np.cumsum((k[1:] + k[:-1]) * h)])
        psi = psi.copy()
        psi[1:-1] += dt * (ss - (1 - d ** 2) / p - d * (v[1:-1] - x[1:-1] * v[-1]))
        L += dt * v[-1]
        psi = _poles(psi, L / (n - 1))
        t += dt
        if t > out[-1][0] + rec:
            out.append((t, psi.copy(), L))
        if (stop and psi[mid].min() < stop) or psi.max() < 0.05:
            return out + [(t, psi.copy(), L)]
    return out


def _even(z, r, n):
    s = np.concatenate([[0], np.cumsum(np.hypot(np.diff(z), np.diff(r)))])
    S = np.linspace(0, s[-1], n)
    return np.interp(S, s, z), np.interp(S, s, r), s[-1]


def _soften(z, r, steps):
    for _ in range(steps):
        Z, R = np.concatenate([[z[1]], z, [z[-2]]]), np.concatenate([[-r[1]], r, [-r[-2]]])
        z, r = z + 0.24 * (Z[2:] - 2 * z + Z[:-2]), r + 0.24 * (R[2:] - 2 * r + R[:-2])
        r[0] = r[-1] = 0
    return z, r


def _profile(psi, L):
    """The curve in the plane whose surface of revolution has these circles at these distances."""
    h = L / (len(psi) - 1)
    return np.concatenate([[0], np.cumsum(np.sqrt(np.clip(1 - (np.diff(psi) / h) ** 2, 0, None)) * h)])


def neck_data():
    d, R1, R2, neck = 1.18, 1.0, 0.78, 0.30
    Z = np.linspace(-d - R1, d + R2, 8001)
    ball = lambda c, R: np.sqrt(np.clip(R * R - (Z - c) ** 2, 0, None))
    r = np.maximum(np.maximum(ball(-d, R1), ball(d, R2)), np.where(np.abs(Z) < d, neck * (1 + 0.1 * (2 * Z / d) ** 2), 0.0))
    z, r = _soften(*_even(Z, r, 241)[:2], 160)
    z, r, L = _even(z, r, 161)
    one = neck_flow(_poles(r.copy(), L / 160), L, stop=0.045)
    M = 161
    def at_neck(psi, L):
        z = _profile(psi, L)
        j = np.arange(len(z))
        return z, int(np.argmin(np.where((j > M // 4) & (j < 3 * M // 4), psi, 9)))
    whole = []
    for t, psi, L in one:
        z, i = at_neck(psi, L)
        whole.append((z - z[i], psi))
    # the surgery: cut where the neck is 0.13 wide, close each end with a round cap
    z, r = whole[-1]
    i = int(np.argmin(np.abs(z)))
    parts = []
    for sg in (-1, 1):
        a, b = (z[:i + 1], r[:i + 1]) if sg < 0 else (-z[i:][::-1], r[i:][::-1])
        k = np.nonzero(b > 0.13)[0][-1]
        th = np.linspace(0, math.pi / 2, 24)[1:]
        a = np.concatenate([a[:k + 1], a[k] + b[k] * np.sin(th)])
        b = np.concatenate([b[:k + 1], b[k] * np.cos(th)])
        a, b = _soften(*_even(a, b, 141)[:2], 60)
        a, b, L = _even(a, b, 141)
        run = neck_flow(_poles(b.copy(), L / 140), L)
        tip = a[-1]
        fr = []
        for t, psi, L in run:
            q = _profile(psi, L)
            c = 0.5 * (a[0] + tip)                      # each piece keeps its middle where it was
            fr.append((t, sg * -1 * (q - q[-1] / 2 + c), psi))
        parts.append(fr)
    return [t for t, *_ in one], whole, parts


def prepare(work):
    path = data_path(work, 'p3_ricci.npz')
    if os.path.exists(path):
        return
    logs = np.log(SIDES)
    unit = (KAPPA + logs.sum()) / 3
    be = unit - logs                                   # -b at the start, in the billiard's coordinates
    s0 = math.sqrt(be[0] * be[1] + be[1] * be[2] + be[2] * be[0])
    U = universe(be[0] / (be[0] + be[1]), s0 / (be[0] + be[1]), PHI0, s0, 24.0)
    ell = U[:, 0] - U[0, 0]
    keep = np.concatenate([[True], np.diff(np.maximum.accumulate(ell)) > 1e-9])
    ell, U = ell[keep], U[keep]
    L = np.arange(0, 22, 0.01)
    beta = np.stack([np.interp(L, ell, U[:, 1 + i]) for i in range(3)], 1)
    ub, uv = U[:, 1:4], U[:, 4:7]                       # the constraint of Einstein's equations, on the integrator's own points
    con = np.abs((uv ** 2).sum(1) - uv.sum(1) ** 2 + 0.5 * np.exp(-4 * ub).sum(1) - sum(np.exp(-2 * (ub[:, i] + ub[:, (i + 1) % 3])) for i in range(3)))
    con = con / uv.sum(1) ** 2
    raw = push(-ub) / uv.sum(1)[:, None] ** 2             # the push, against the square of the overall speed; the strongest within 0.05 of log s,
    kick = np.zeros((len(L), 3))                          # so that the short late ones are seen
    for j, x in enumerate(L):
        m = slice(np.searchsorted(ell, x - 0.05), np.searchsorted(ell, x + 0.05) + 1)
        kick[j] = raw[m][np.abs(raw[m]).max(1).argmax()]
    # the flow from the same three widths, and the three lives
    t1, w1 = flow(SIDES)
    R0 = lambda s: float(ric(np.log(np.asarray(s, float))).sum())
    lives = {}
    for name, sides in (('a', (0.5, 1.3, 1.6)), ('b', SIDES), ('c', (1.0, 1.0, 1.0))):
        t, w = flow(sides)
        lives[name] = np.column_stack([t * R0(sides), w * math.sqrt(R0(sides))])
    y = np.array([height(w) for w in w1[:-1:3]])
    tn, whole, parts = neck_data()
    npz = dict(L=L, beta=beta, kick=kick, t1=t1, w1=w1, unit=unit, y=y, la=lives['a'], lb=lives['b'], lc=lives['c'],
               tn=np.array(tn), zn=np.array([a for a, _ in whole]), rn=np.array([b for _, b in whole]))
    for k, fr in enumerate(parts):
        npz[f'tp{k}'], npz[f'zp{k}'], npz[f'rp{k}'] = (np.array([f[i] for f in fr]) for i in range(3))
    # what the round sphere does in the neck solver: gone at one quarter
    n = 121
    test = neck_flow(np.sin(np.linspace(0, math.pi, n)), math.pi)
    print('p3_ricci: constraint', con.max(), 'median', np.median(con), '| life', t1[-1], 'bound', 1.5 / R0(SIDES), 'R0', R0(SIDES), '| lives in units of 1/R0',
          [round(float(lives[k][-1, 0]), 3) for k in 'abc'], '| height', y[0], '->', y[-1], '| sphere test',
          max(abs(p.max() - math.sqrt(1 - 4 * t)) for t, p, _ in test[:-3]), 'gone', test[-1][0], '| pinch', tn[-1], 'pieces last',
          npz['tp0'][-1], npz['tp1'][-1], flush=True)
    np.savez(path, **npz)


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p3_ricci.npz')))


def pick(A, x):
    """The row x (a real number) of an array, interpolated."""
    x = min(max(x, 0.0), len(A) - 1.0001)
    k = int(x)
    return A[k] + (A[k + 1] - A[k]) * (x - k)


# ==================================================================================================================== pieces

def _super(nu, nv, e):
    pw = lambda x: np.sign(np.round(x, 12)) * np.abs(np.round(x, 12)) ** e
    u, v = np.meshgrid(np.linspace(0, 2 * math.pi, nu), np.linspace(0, math.pi, nv))
    return np.stack([pw(np.cos(u)) * pw(np.sin(v)), pw(np.cos(v)), pw(np.sin(u)) * pw(np.sin(v))], -1)


def blob(ax, cx, cy, w, sc, a, color=FLOW, R=None, square=2.0, rings=1.0, pushes=None, pa=1.0, zorder=3, fine=(41, 21)):
    """The universe: three widths w as an ellipsoid (square = 2) or, for large `square`, the last section's box; a coloured ring round each pair of
    widths' section, and arrows for the push on each width."""
    if a <= 0 or max(w) * sc < 0.012:
        return
    w = np.asarray(w, float)
    ex = 2 / square
    pw = lambda x: np.sign(x) * np.abs(x) ** ex              # the superellipsoid by its own angles, so that a box keeps its edges
    P = _super(*fine, ex) * w
    S = Scene3(R, cx, cy, sc)
    S.surface(P[..., 0], P[..., 1], P[..., 2], color, a=1.0, spec=0.25, ambient=0.34)
    # arrows behind the blob first
    tips = []
    if pushes is not None and pa > 0:
        for i in range(3):
            for sg in (-1, 1):
                e = np.zeros(3)
                e[i] = sg
                m = pushes[i]
                if abs(m) < 0.03:
                    continue
                p0, p1 = e * (w[i] + 0.10 / sc * 0.9), e * (w[i] + (0.10 + 0.60 * abs(m)) / sc)
                q = S.project(np.stack([p0, p1] if m > 0 else [p1, p0]))
                tips.append((q, i))
        for q, i in tips:
            if q[:, 2].mean() <= 0:
                arrow(ax, q[0, 0], q[0, 1], q[1, 0], q[1, 1], 0.55 * a * pa, WHITE, lw=3.4, head=19, zorder=zorder - 1)
    S.draw(ax, a, zorder=zorder)
    if rings > 0:
        th = np.linspace(0, 2 * math.pi, 121)
        N = np.stack([np.zeros_like(th), np.cos(th), np.sin(th)], -1)
        for i in range(3):
            m = np.roll(N, i, axis=-1)
            q = S.project(pw(m) * w * 1.004)
            vis = ((np.sign(m) * np.abs(m) ** (2 - ex) / w) @ R.T)[:, 2] > 0      # the side we see
            for on, al in ((vis, 0.95),):
                x, y = np.where(on, q[:, 0], np.nan), np.where(on, q[:, 1], np.nan)
                ax.plot(x, y, color=DIRS[i], lw=3.4, alpha=min(1, al * a * rings), zorder=zorder + 0.2, solid_capstyle='round')
    for q, i in tips:
        if q[:, 2].mean() > 0:
            arrow(ax, q[0, 0], q[0, 1], q[1, 0], q[1, 1], a * pa, WHITE, lw=3.8, head=22, zorder=zorder + 1)


def shape(n):
    """The widths drawn for Einstein's universe: a log scale with the overall shrinking taken out; at the start it is the true shape."""
    return np.exp(KAPPA * (1 / 3 - np.asarray(n)))


def rails(ax, cx, cy, off, a, half=1.75, gap=0.42, words=1.0):
    """Three beads, one for each width, `off` its distance on a log scale from the mean: on the dashed line all three are equal."""
    if a <= 0:
        return
    ax.plot([cx, cx], [cy - 1.62 * gap, cy + 1.62 * gap], color=WHITE, lw=1.8, alpha=0.8 * a, ls=(0, (4, 4)), zorder=4)
    for i in range(3):
        y = cy + (1 - i) * gap
        ax.plot([cx - half, cx + half], [y, y], color=DIM, lw=1.6, alpha=a, zorder=3)
        x = cx + np.clip(off[i] * 2 / 0.75, -1, 1) * half * 0.98
        glowdot(ax, x, y, DIRS[i], a, ms=13, r=2, zorder=6)
    y = cy - 0.93
    lab(ax, cx, y, 'all equal', a, WHITE, 22)
    lab(ax, cx - half + 0.1, y, 'narrow', a * words, GREY, 22)
    lab(ax, cx + half, y, 'wide', a * words, GREY, 22)


# =============================================================================================================== beats 0 and 1

VIEW_R = lambda t: rot3(0.62 + 0.10 * math.sin(0.23 * t), 0.42)


def table(ax, cx, cy, rad, a, lw=4.2):
    k = rad / RAD
    T = lambda z: complex(cx, cy) + k * (to_disc(z) - CEN)
    pfill(ax, T(big_triangle()), '#1b2740', 0.95 * a, z=1.5)
    ax.add_patch(mp.Circle((cx, cy), rad, fill=False, ec=GREY, lw=1.2, alpha=0.45 * a, zorder=1.4))
    for i in range(3):
        pline(ax, T(WALLS[i]), DIRS[i], a, lw=lw, z=3)
    return T


def on_table(b):
    s = np.sqrt(b[..., 0] * b[..., 1] + b[..., 1] * b[..., 2] + b[..., 2] * b[..., 0])
    return (b[..., 0] + 1j * s) / (b[..., 0] + b[..., 1])


def trail(ax, w, color, a, lw=2.8, fade=1.2):
    if len(w) < 2 or a <= 0:
        return
    P = np.stack([w.real, w.imag], -1)
    al = np.linspace(0.05, 1, len(w) - 1) ** fade * 0.9 * a
    ax.add_collection(LineCollection(np.stack([P[:-1], P[1:]], 1), colors=np.column_stack([np.broadcast_to(rgb(color), (len(al), 3)), al]),
                                     linewidths=lw, zorder=4, capstyle='round'))


def clock(t, B):
    """log s of Einstein's universe: slowed down through one strong push; at beat 1 it is wound back to the start and runs again."""
    s0, s1 = max(0.0, t - B.s(0) + 0.4), t - B.s(1)
    k = word(B, 0, 'Curvature') + 0.3                        # the strong push is slowed down when the voice speaks of it
    run = lambda x: float(np.interp(x, [0, k, k + 2.8, 40], [0, 2.1, 2.62, 2.62 + 0.72 * (37.2 - k)]))
    if s1 < 0:
        return run(s0)
    if s1 < 1.1:
        return run(B.s(1) - B.s(0) + 0.4) * (1 - ease(s1 / 1.1))
    return float(np.interp(s1 - word(B, 1, 'Nothing') + 0.3, [0, 2.0, 40], [0, 0.9, 0.9 + 0.72 * 38]))


def two_laws(fig, t, B):
    a = 1 - B.q(2, 0.0, 0.7)
    if a <= 0:
        return
    d = D()
    s0, s1 = t - B.s(0), t - B.s(1)
    dr, cu, ein, pc, so = (word(B, 0, f) for f in ('Draw', 'Curvature', 'For Einstein', 'a push changes', 'so as it'))
    zoom = ease((s1 + 0.4) / 1.4)
    ax = cam(fig, lerp(5.35, 8.0, zoom), lerp(4.45, 4.5, zoom), lerp(7.3, 9.0, zoom), zorder=1)
    ui = cam(fig, 8, 4.5, 9, zorder=3)
    l = clock(t, B)
    b = pick(d['beta'], l * 100)
    n = b / b.sum()
    go = ease((s0 - dr + 0.15) / 1.4)                             # the table makes room for the blob
    cx, cy, rad = lerp(5.35, 8.0, go), 4.85, 2.75
    ta = a                                                    # p3_billiard ends on this table, so it is there from the first frame
    T = table(ax, cx, cy, rad, ta)
    # Einstein's ball
    k = int(l * 100)
    w = T(on_table(d['beta'][max(0, k - 420):k + 1:2]))
    trail(ax, w, GOLD, ta)
    p = T(complex(on_table(b)))
    glowdot(ax, p.real, p.imag, GOLD, a, ms=15, zorder=7)
    R = VIEW_R(t)
    # its universe
    ba = ease((s0 - dr) / 0.8) * a
    sq = 2 + 10 * (1 - ease((s0 - word(B, 0, 'as a blob') + 0.1) / 1.2))              # the last section's box, then a blob
    kick = pick(d['kick'], l * 100)
    arrows = np.tanh(5.0 * kick) * ease((s0 - cu + 0.15) / 0.6)
    blob(ax, 2.85, 5.6 - 0.05 * (sq - 2), shape(n), 0.93 - 0.012 * (sq - 2), ba, '#c79a48', R=R, square=sq, pushes=arrows)
    ra = ease((s0 - so + 0.15) / 0.6) * a
    rails(ax, 2.85, 2.25, 1 / 3 - n, ra, words=1 - B.q(1, 0.0, 0.6))
    lab(ax, 2.85, 3.2, 'a push on each width', ease((s0 - cu + 0.1) / 0.5) * (1 - ease((s0 - ein) / 0.4)) * a, WHITE, 24)
    lab(ax, 2.85, 3.2, 'push = change of speed', ease((s0 - pc + 0.15) / 0.5) * a, GOLD, 24)
    # the start, marked, and the second law from it
    ma = ease((s1 - 0.7) / 0.5) * a
    if ma > 0:
        q = T(complex(on_table(d['beta'][0])))
        ax.plot([q.real], [q.imag], 'o', ms=17, mfc='none', mec=WHITE, mew=2.2, alpha=0.8 * ma, zorder=6)
        f0, f1 = word(B, 1, 'Nothing') - 0.3, word(B, 1, 'gone') + 0.05
        f = np.clip((s1 - f0) / (f1 - f0), 0, 1)
        x = f * (len(d['t1']) - 1)
        w1 = pick(d['w1'], x)
        be = d['unit'] - np.log(np.maximum(d['w1'][:max(2, int(x) + 1)], 1e-5))
        path = T(on_table(be))
        trail(ax, path, FLOW, ma, lw=4.4, fade=0.4)
        p = path[-1] if x >= 1 else T(complex(on_table(be[0])))
        gone = ease((f - 0.985) / 0.015)
        glowdot(ax, p.real, p.imag, FLOW, ma, ms=15, zorder=8)
        g = np.sqrt(np.prod(SIDES) ** (2 / 3))
        lg = np.log(np.maximum(w1, 1e-5))
        P = push(np.log(np.maximum(w1, 1e-5)))
        P = P / np.abs(P).max()
        blob(ax, 13.15, 5.6, w1 / g, 0.93, ma * (1 - gone), FLOW, R=R, pushes=P * 0.8 * min(1, w1.max()), pa=ease((s1 - 1.2) / 0.6))
        fl = ease((s1 - f1 + 0.05) / 0.12) * (1 - ease((s1 - f1 - 0.7) / 1.2))
        glowdot(ax, 13.15, 5.6, RED, fl * a, ms=16, r=4, zorder=9)
        rails(ax, 13.15, 2.25, (lg - lg.mean()) / KAPPA, ma, words=0.0)
        lab(ax, 13.15, 3.2, 'push = speed', ma, FLOW, 24)
        lab(ax, 8.0, 1.5, 'same start, same push,\neach on its own clock', ma, WHITE, 22)
    lab(ui, 0.6, 8.3, "left: a log scale, the overall shrinking taken out;  right: true sizes", ease((s1 - 1.0) / 0.8) * a, GREY, 20, ha='left')


# ================================================================================================================ beat 2: the lives

def heat(w, w0):
    x = float(np.clip(math.log(max(1.0, (np.prod(w0) / np.prod(w)) ** (2 / 3))) / math.log(60), 0, 1))
    return mix(FLOW, '#c58fc9', 2 * x) if x < 0.5 else mix('#c58fc9', '#ff7a5c', 2 * x - 1)


def lives(fig, t, B):
    a = B.q(2, 0.0, 0.8) * (1 - B.q(3, -0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    d, s = D(), t - B.s(2)
    x0, x1, sc = 2.2, 13.75, 0.80
    X = lambda u: x0 + (x1 - x0) * u / 1.5
    go = cue(B, 2, 'The tighter') + 0.6
    now = 1.5 * np.clip((t - go) / (cue(B, 2, 'longest') + 0.1 - go), 0, 1)
    R = VIEW_R(t)
    for k, (key, y, start) in enumerate((('la', 7.05, 0.9), ('lb', 4.65, 0.0), ('lc', 2.2, 1.3))):
        A = d[key]
        aa = a * ease((s - start) / 0.8)
        end = A[-1, 0]
        u = min(now, end)
        m = A[:, 0] <= u + 1e-9
        r = A[:, 1:].prod(1) ** (1 / 3)                     # the mean width
        q = np.linspace(0, end, 90)
        rq = np.interp(q, A[:, 0], r ** 2) ** 0.5
        on = q <= u
        for sg in (-1, 1):
            ax.plot(X(q), y + sg * sc * rq, color=GREEN, lw=1.3, alpha=0.22 * aa, zorder=2)
            glow(ax, X(q[on]), y + sg * sc * rq[on], GREEN, aa, lw=2.4, r=2, zorder=3)
        for j in range(1, 9):                                # moments already passed
            v = j * 1.5 / 9
            if v < u - 0.02 and v < end:
                rr = float(np.interp(v, A[:, 0], r ** 2)) ** 0.5
                th = np.linspace(0, 2 * math.pi, 60)
                ax.plot(X(v) + 0.26 * sc * rr * np.cos(th), y + sc * rr * np.sin(th), color=GREEN, lw=1.4, alpha=0.45 * aa, zorder=2.5)
        w = np.array([np.interp(u, A[:, 0], A[:, 1 + i] ** 2) for i in range(3)]) ** 0.5
        done = now >= end - 1e-6
        if not done:
            blob(ax, X(u), y, w, sc, aa, heat(w, A[0, 1:]), R=R, zorder=5)
        else:
            glowdot(ax, X(end), y, RED, aa, ms=13, r=4, zorder=8)
    for y, name in ((7.05, 'very\nuneven'), (4.65, 'uneven'), (2.2, 'round')):
        lab(ax, 0.62, y, name, a * ease((s - word(B, 2, 'Among') + 0.1) / 0.5), WHITE, 22, ha='left')
    wall = ease((s - word(B, 2, 'the round one') + 0.15) / 0.7) * a
    lab(ax, 0.62, 8.42, 'same scalar curvature at the start', a * ease((s - word(B, 2, 'that start') + 0.15) / 0.6), WHITE, 22, ha='left')
    ax.plot([X(1.5)] * 2, [1.05, 8.05], color=YELLOW, lw=2.4, alpha=0.9 * wall, ls=(0, (5, 5)), zorder=1.8)
    lab(ax, X(1.5) + 0.22, 7.0, 'the longest\na life\ncan be', wall, YELLOW, 22, ha='left')
    arrow(ax, X(0), 0.98, X(0.32), 0.98, a * ease((s - 1.4) / 0.6), GREY, lw=1.8, head=14)
    lab(ax, X(0.36), 0.98, 'time of the flow', a * ease((s - 1.4) / 0.6), GREY, 22, ha='left')


# ============================================================================================================ beats 3 and 4: the cone

FLAT = 'flat space-time:\ntwo directions of space,\ntime upward'
H3 = 2.35                                                    # how far up and down the cone is drawn
H4 = 3.75                                                    # and how far up in beat 4
R2, L2 = 1.9, 0.42                                           # the squared distances at the start, outside and inside


def cone_view(t, B):
    u = ease((t - B.s(4) + 0.5) / 1.9)
    return rot3(0.25 + 0.07 * (t - B.s(3)), lerp(0.24, 0.40, u)), 6.6, lerp(4.45, 1.95, u), lerp(1.36, 1.24, u)


def split(ax, q, color, lw, a, zorder=3, back=0.35):
    """A polyline in space, the far half fainter."""
    f = q[:, 2] > 0
    for on, al, z in ((~f, back, zorder - 1), (f, 1.0, zorder)):
        if on.any():
            m = on | np.roll(on, 1) | np.roll(on, -1)
            ax.plot(np.where(m, q[:, 0], np.nan), np.where(m, q[:, 1], np.nan), color=color, lw=lw, alpha=min(1, a * al), zorder=z, solid_capstyle='round')


def the_cone(ax, S, a, lo=-H3, hi=H3, color=YELLOW, n=32):
    if a <= 0:
        return
    for th in np.arange(n) * 2 * math.pi / n:
        q = S.project(np.array([[lo * math.cos(th), lo, lo * math.sin(th)], [0, 0, 0], [hi * math.cos(th), hi, hi * math.sin(th)]]))
        for i in (0, 1):
            f = q[i:i + 2, 2].mean() > 0
            ax.plot(q[i:i + 2, 0], q[i:i + 2, 1], color=color, lw=1.5, alpha=a * (0.6 if f else 0.25), zorder=2.2)
    c = np.linspace(0, 2 * math.pi, 121)
    for h in (lo, hi):
        if abs(h) > 0.01:
            split(ax, S.project(np.column_stack([h * np.cos(c), np.full(121, h), h * np.sin(c)])), color, 2.4, a, zorder=3)


def weave(ax, S, r2, a, t, dots=1.0, n=34):
    """The surface at the fixed distance sqrt(r2) from the point: its straight lines, which are light rays."""
    if a <= 0:
        return
    r = math.sqrt(max(r2, 0))
    for k in range(n):
        th = 2 * math.pi * k / n
        c, s_ = math.cos(th), math.sin(th)
        P = lambda h: np.array([r * c - h * s_, h, r * s_ + h * c])
        q = S.project(np.stack([P(h) for h in np.linspace(-H3, H3, 41)]))
        split(ax, q, GREEN, 2.0, 0.9 * a, zorder=3.4)
        if dots > 0:
            h = -H3 + ((0.42 * t + 0.618 * k) % 1.0) * 2 * H3
            p = S.project(P(h)[None])[0]
            ax.plot([p[0]], [p[1]], 'o', ms=6, color='#d8f5c6', alpha=a * dots * (1.0 if p[2] > 0 else 0.4), mec='none', zorder=5)
    c = np.linspace(0, 2 * math.pi, 121)
    for h, lw in ((-H3, 2.4), (0.0, 2.8), (H3, 2.4)):
        rr = math.sqrt(r * r + h * h)
        split(ax, S.project(np.column_stack([rr * np.cos(c), np.full(121, h), rr * np.sin(c)])), GREEN, lw, a, zorder=4)


@lru_cache(maxsize=1)
def bowl_edges():
    """The sides of the half tiles, as points of the disc."""
    out = []
    for dist, Z, col in tiles('disc'):
        if col == C_R:                                     # every side belongs to one tile of this colour
            m = dist < 4.2
            w = 1j * (Z[m] - RHO) / (Z[m] - RHO.conjugate())
            out += [r for r in np.concatenate([w, w[:, :1]], 1)]
    return out


def bowl(ax, S, l2, a, lift=1.0, rim=2.45, table=0.0, turn=0.0):
    """The points at the fixed distance sqrt(l2) inside the cone, coloured by the half-plane's half tiles; `lift` = 0 is the flat disc, from which
    each point is thrown up along the line from (0, -L)."""
    if a <= 0:
        return
    L, ph = math.sqrt(l2), complex(math.cos(turn), math.sin(turn))
    dm = math.asinh(rim / L)

    def put(w):                                             # a point of the disc on the bowl; up in the disc is away from us
        q = np.abs(w) ** 2
        k, v = 2 * L / (1 - q), w * ph
        return np.stack([lerp(L, k, lift) * v.real, lift * L * (1 + q) / (1 - q), -lerp(L, k, lift) * v.imag], -1)

    rr = np.tanh(np.linspace(1e-3, dm, 72) / 2)
    th = np.linspace(0, 2 * math.pi, 241)
    W = rr[:, None] * np.exp(1j * th)[None]
    P = put(W)
    light, gold = 0.0, 0.0                                  # the share of each small patch in a light tile, and in the billiard's table
    for u in (1 / 6, 1 / 2, 5 / 6):
        for v in (1 / 6, 1 / 2, 5 / 6):
            c = (1 - v) * ((1 - u) * W[:-1, :-1] + u * W[1:, :-1]) + v * ((1 - u) * W[:-1, 1:] + u * W[1:, 1:])
            v_ = c / 1j
            z = (RHO - RHO.conjugate() * v_) / (1 - v_)     # back to the half-plane, then into the table
            light = light + (fold_arr(z.real, z.imag)[0] > 0) / 9
            gold = gold + ((z.real > 0) & (z.real < 1) & (np.abs(z - 0.5) > 0.5)) / 9
    col = lerp(rgb('#1b3762'), rgb('#4a82c4'), light[..., None])
    col = lerp(col, rgb(GOLD), (0.72 * gold * table)[..., None])
    S.surface(P[..., 0], P[..., 1], P[..., 2], '#4a82c4', colors=col, ambient=0.52, spec=0.10)
    S.draw(ax, a, zorder=3.6)
    # the rim, and the sides of the tiles where we can see them: inside the bowl above its near rim, outside below it
    t_ = np.linspace(0, 2 * math.pi, 181)
    q = S.project(put(np.tanh(dm / 2) * np.exp(1j * t_)))
    ax.plot(q[:, 0], q[:, 1], color=BLUE, lw=2.6, alpha=a, zorder=3.8)
    mx, my, hx, hy = q[:, 0].mean(), 0.5 * (q[:, 1].max() + q[:, 1].min()), np.ptp(q[:, 0]) / 2, max(1e-6, np.ptp(q[:, 1]) / 2)

    def seen(w):                                            # a line on the bowl, where nothing of the bowl is in front of it
        w = np.where(np.abs(w) < np.tanh(dm / 2), w, np.nan)
        X = put(w)
        N = np.stack([-X[:, 0], np.hypot(np.hypot(X[:, 0], X[:, 2]), L), -X[:, 2]], -1) @ S.R.T       # the side that looks up
        p = S.project(X)
        within = ((p[:, 0] - mx) / hx) ** 2 + ((p[:, 1] - my) / hy) ** 2 < 1
        return np.where(((N[:, 2] > 0) == within)[:, None], p, np.nan)[:, :2]

    segs = [seen(w) for w in bowl_edges() if (np.abs(w) < np.tanh(dm / 2)).sum() > 1]
    if table > 0:                                            # its three walls, in the colours of the three directions, over the edge of the gold
        for i, z in enumerate((1j * np.geomspace(1e-3, 1e3, 500), 1 + 1j * np.geomspace(1e-3, 1e3, 500),
                               0.5 + 0.5 * np.exp(1j * math.pi / (1 + np.geomspace(1e-3, 1e3, 500))))):
            q = seen(1j * (z - RHO) / (z - RHO.conjugate()))
            ax.plot(q[:, 0], q[:, 1], color=DIRS[i], lw=4.6, alpha=a * table, zorder=3.75, solid_capstyle='round')
    ax.add_collection(LineCollection(segs, colors=[(0.66, 0.82, 0.98, 0.55 * a)], linewidths=0.9, zorder=3.7))


def gauge(ax, a, out=None, inn=None, oa=1.0, ia=1.0, x=13.6, y=4.75, k=0.62):
    """The signed squared distance from the point: outside above, inside below, the light cone at zero."""
    if a <= 0:
        return
    ax.plot([x, x], [y - 3.8, y + 1.9], color=GREY, lw=2, alpha=a, zorder=4)
    ax.plot([x - 0.3, x + 0.3], [y, y], color=YELLOW, lw=4, alpha=a, zorder=5)
    lab(ax, x + 0.5, y, 'light cone', a, YELLOW, 22, ha='left')
    lab(ax, x + 0.5, y + 1.3, 'outside', a * oa, GREEN, 22, ha='left')
    if out is not None:
        glowdot(ax, x, y + k * max(out, 0.0), GREEN if out > 0 else RED, a * oa, ms=14, zorder=8)
    if inn is not None:
        lab(ax, x + 0.5, y - 1.3, 'inside', a * ia, BLUE, 22, ha='left')
        glowdot(ax, x, y - k * inn, BLUE, a * ia, ms=14, zorder=8)


def light_cone(fig, t, B):
    a = B.q(3, 0.0, 0.8) * (1 - B.q(5, -0.5, 0.7))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    s3, s4 = t - B.s(3), t - B.s(4)
    L3, L4 = B.e(3) - B.s(3), B.e(4) - B.s(4)
    R, cx, cy, sc = cone_view(t, B)
    S = Scene3(R, cx, cy, sc, persp=0.02)
    # beat 3: the outer surface closes onto the cone
    t0, t1 = cue(B, 3, 'Let it flow') - B.s(3) + 0.2, cue(B, 3, 'There it ends') - B.s(3)
    f = np.clip((s3 - t0) / (t1 - t0), 0, 1)
    r2 = R2 * (1 - f)
    p = S.project(np.zeros((1, 3)))[0]
    a3 = a * (1 - ease((s4 + 0.3) / 0.8))
    glowdot(ax, p[0], p[1], WHITE, a * (1 - 0.7 * ease((s4 - 1.0) / 1.0)), ms=9, r=2, zorder=6)
    weave(ax, S, r2, a3 * ease((s3 - 0.3) / 1.6), t)
    the_cone(ax, S, a3 * ease((s3 - t0 + 1.1) / 1.0) * 0.8)
    hit = ease((s3 - t1) / 0.4)
    the_cone(ax, S, a3 * hit)
    glowdot(ax, p[0], p[1], RED, a3 * hit, ms=13, r=4, zorder=9)
    ga = a * ease((s3 - t0 + 1.2) / 0.9)
    if s4 < 0:
        gauge(ax, ga, out=r2)
        lab(ax, 0.6, lerp(4.5, 3.2, ease((s4 + 0.5) / 1.9)), FLAT, a * ease((s3 - word(B, 3, 'round one') + 0.1) / 0.7), GREY, 22, ha='left')
        return
    # beat 4: the bowl, and both surfaces on one clock
    hp, hm, cv, sm = (word(B, 4, f) for f in ('Henri', 'the home', 'It curves', 'so the same'))
    lift = ease((s4 - 0.6) / 1.9)
    run = max(0.0, s4 - sm)
    tau = run / (L4 - 0.5 - sm) * 2.6                      # flow time
    l2 = L2 + 2 * tau
    the_cone(ax, S, a * ease((s4 - 0.2) / 0.9) * 0.75, lo=0.0, hi=H4)
    bowl(ax, S, l2, a * ease((s4 - 0.1) / 0.8), lift=max(lift, 1e-3), table=ease((s4 - hm + 0.15) / 0.7), turn=-(0.25 + 0.07 * (B.s(4) + 0.6 * L4 - B.s(3))) - 0.12 + math.pi)
    again = ease((s4 - sm + 0.8) / 0.6)
    q2 = R2 - 2 * tau
    ghost = again * (1 - ease((0.25 - q2) / 0.25)) if q2 < 0.25 else again
    if ghost > 0 and q2 > 0:
        c = np.linspace(0, 2 * math.pi, 121)
        for h in (0.0, 0.9, 1.8, 2.7, H4):
            rr = math.sqrt(q2 + h * h)
            split(ax, S.project(np.column_stack([rr * np.cos(c), np.full(121, h), rr * np.sin(c)])), GREEN, 2.0, 0.75 * a * ghost, zorder=4.2)
    lab(ax, 6.6, 8.15, "Poincaré's half-plane", a * ease((s4 - hp + 0.15) / 0.7), BLUE, 26)
    lab(ax, 0.6, lerp(4.5, 3.2, ease((s4 + 0.5) / 1.9)), FLAT, ga * (1 - ease((s4 - 3.6) / 0.6)), GREY, 22, ha='left')
    lab(ax, 0.6, 2.4, 'curvature as space-time\nmeasures it, not as\nthe eye does', a * ease((s4 - cv + 0.1) / 0.6), BLUE, 22, ha='left')
    lab(ax, 15.5, 7.35, 'two surfaces, one clock', a * ease((s4 - word(B, 4, 'at the same pace') + 0.15) / 0.6), WHITE, 22, ha='right')
    gauge(ax, ga, out=max(q2, 0.0) if again > 0 else 0.0, inn=l2, oa=1.0, ia=ease((s4 - cv + 0.1) / 0.6))


# ====================================================================================================== beats 5 and 6: Poincare, Perelman

def lathe(S, z, r, color, nth=45):
    th = np.linspace(0, 2 * math.pi, nth)
    S.surface(np.repeat(z[:, None], nth, 1), r[:, None] * np.cos(th)[None], r[:, None] * np.sin(th)[None], color, spec=0.22, ambient=0.34)


def thin(z, r, m=61):
    z, r, _ = _even(z, r, m)
    return z, r


def poincare(fig, t, B):
    a = B.q(5, 0.1, 0.6) * (1 - B.q(7, 0.0, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    d = D()
    s5, s6 = t - B.s(5), t - B.s(6)
    td = cue(B, 5, 'On a doughnut') - B.s(5)
    mid = max(ease((s6 + 0.4) / 1.6), 1 - ease((s5 - td + 1.7) / 1.2))   # in the middle until the doughnut comes
    R = rot3(0.36 + 0.05 * math.sin(0.4 * t), 0.36, 0.0)
    cx, cy, sc = lerp(4.55, 8.0, mid), 4.65, lerp(1.45, 2.15, mid)
    S = Scene3(R, cx, cy, sc)
    # the flow of the first space
    go = np.clip((s6 - 0.9) / (word(B, 6, 'pinch') - 0.5), 0, 1)
    tc, tw = word(B, 6, 'cut there'), word(B, 6, 'So it was')
    after = np.clip((s6 - tc - 0.75) / (tw - 0.35 - tc - 0.75), 0, 1)
    back = ease((s6 - tw + 0.25) / 0.6)
    col = '#4f86c6'
    c = np.linspace(0, 2 * math.pi, 121)
    if after <= 0:
        x = go ** 0.9 * (len(d['tn']) - 1)
        z, r = pick(d['zn'], x), pick(d['rn'], x)
        zz, rr = thin(z, r, 61)
        lump = ease((s5 - word(B, 5, 'Poincaré asked') + 0.1) / 1.0)
        if lump < 1:                                          # first the round one, closing; then a lumpy one of the same kind
            th, q = np.linspace(0, math.pi, 61), 1.18 * math.sqrt(1 - 0.8 * np.clip((s5 - 0.2) / 1.4, 0, 1))
            zz, rr = lerp(-q * np.cos(th), zz, lump), lerp(q * np.sin(th), rr, lump)
        lathe(S, zz, rr, col)
        S.draw(ax, a)
        rings = ease((s6 - 0.2) / 0.8)
        if rings > 0:
            for x in np.linspace(z[0], z[-1], 13)[1:-1]:
                h = float(np.interp(x, z, r))
                q = S.project(np.column_stack([np.full(121, x), h * np.cos(c), h * np.sin(c)]))
                n = np.column_stack([np.zeros(121), np.cos(c), np.sin(c)]) @ R.T
                on = n[:, 2] > 0
                ax.plot(np.where(on, q[:, 0], np.nan), np.where(on, q[:, 1], np.nan), color='#bcd6f5', lw=1.5, alpha=0.7 * a * rings, zorder=4)
        pinch = ease((go - 0.93) / 0.07)
        q = S.project(np.zeros((1, 3)))[0]
        glowdot(ax, q[0], q[1], RED, a * pinch, ms=11, r=4, zorder=8)
        cut_ = ease((s6 - tc + 0.1) / 0.55)
        if cut_ > 0:                                          # the cut: two short strokes across the neck
            for sg in (-1, 1):
                ax.plot([q[0] + sg * 0.16] * 2, [q[1] - 0.62 * cut_, q[1] + 0.62 * cut_], color=YELLOW, lw=3.4, alpha=a, zorder=9)
    elif back < 1:
        T = max(d['tp0'][-1], d['tp1'][-1])
        for k in (0, 1):
            tt = after * T
            q = S.project(np.zeros((1, 3)))[0]
            if tt < d[f'tp{k}'][-1]:
                x = float(np.interp(tt, d[f'tp{k}'], np.arange(len(d[f'tp{k}']))))
                z, r = pick(d[f'zp{k}'], x), pick(d[f'rp{k}'], x)
                S1 = Scene3(R, cx, cy, sc)
                off = (-1 if k == 0 else 1) * 0.12 * ease(after / 0.15)
                lathe(S1, *thin(z + off, r), col)
                S1.draw(ax, a * (1 - back))
            else:
                z = d[f'zp{k}'][-1].mean() + (-1 if k == 0 else 1) * 0.12
                q = S.project(np.array([[z, 0, 0]]))[0]
                glowdot(ax, q[0], q[1], RED, a * (1 - back) * (1 - ease((tt - d[f'tp{k}'][-1]) / 0.03) * 0.5), ms=12, r=4, zorder=8)
    if back > 0:                                              # the first space again, and the round sphere it is
        u = ease((s6 - tw - 0.2) / 1.2)
        z, r = thin(d['zn'][0], d['rn'][0], 61)
        th = np.linspace(0, math.pi, 61)
        z, r = lerp(z, -1.18 * np.cos(th), u), lerp(r, 1.18 * np.sin(th), u)
        S2 = Scene3(R, cx, cy, sc)
        lathe(S2, z, r, col)
        S2.draw(ax, a * back)
    # one dimension up: the same question, asked of loops and of spheres; the answer is a claim
    tu, tl_, tn_ = word(B, 6, 'One dimension'), word(B, 6, 'with spheres'), word(B, 6, 'claim says no')
    up = ease((s6 - tu + 0.15) / 0.6) * (1 - ease((s6 - (B.e(6) - B.s(6)) + 0.75) / 0.6))
    if up > 0:
        w = np.linspace(0, 2 * math.pi, 161)
        gs, gl = ease((s6 - tl_ - 0.1) / 1.4), ease((s6 - word(B, 6, 'as well as loops') + 0.1) / 1.3)
        r_ = 1.15 * (1 - gl) * (1 + 0.10 * np.sin(3 * w + 2 * t))
        if gl < 0.985:
            glow(ax, 2.7 + 1.1 * r_ * np.cos(w), cy + r_ * np.sin(w), GOLD, a * up, lw=4.6, r=2)
        glowdot(ax, 2.7, cy, GOLD, a * up * ease((gl - 0.80) / 0.15), ms=12)
        if gs < 0.985:
            Sb = Scene3(rot3(0.4 + 0.3 * t, 0.35), 13.3, cy, 1.0)
            Sb.ball((0, 0, 0), 1.15 * (1 - gs), GOLD, n=16)
            Sb.draw(ax, 0.9 * a * up)
        glowdot(ax, 13.3, cy, GOLD, a * up * ease((gs - 0.80) / 0.15), ms=12)
        no = ease((s6 - tn_ + 0.1) / 0.5)
        ax.plot(8 + 2.62 * np.cos(w + 0.2 * t), cy + 2.62 * np.sin(w + 0.2 * t), color=mix(WHITE, RED, no), lw=2.8, ls=(0, (5, 4)), alpha=0.9 * a * up, zorder=8)
        lab(ax, 8.0, 7.9, 'one dimension up', a * up, WHITE, 26)
        lab(ax, 2.7, 2.75, 'every loop closes', a * up * ease((s6 - word(B, 6, 'as well as loops') + 0.1) / 0.5), GOLD, 24)
        lab(ax, 13.3, 2.75, 'every sphere too', a * up * ease((s6 - tl_ + 0.1) / 0.5), GOLD, 24)
        lab(ax, 8.0, 1.45, 'so, a sphere? For smooth spaces, claimed: no', a * up * no, RED, 26)
        lab(ax, 15.4, 8.45, 'schematic', a * up, GREY, 20, ha='right')
    lab(ax, 15.4, 1.05, 'a computed flow, cut and capped by hand; each circle stands for a sphere',
        ease((s6 - 0.5) / 0.8) * (1 - ease((s6 - tw + 0.4) / 0.5)) * a,
        GREY, 20, ha='right')
    lab(ax, 8.0, 7.9, "Poincaré's conjecture, proved by Perelman, 2002–2003", ease((s6 - word(B, 6, 'and go on') + 0.1) / 0.7) * (1 - ease((s6 - tu + 0.6) / 0.45)) * a, GREEN, 24)
    # beat 5: loops
    la = a * (1 - ease((s6 + 0.5) / 0.8))
    if la <= 0:
        return
    z, r = d['zn'][0], d['rn'][0]
    tl = word(B, 5, 'lets every')
    for j, (st, x0, x1, colr) in enumerate(((tl, 0.02, z[-1], GOLD), (tl + 0.35, -0.55, z[0], GOLD))):
        g = ease((s5 - st) / 2.0)
        x = lerp(x0, x1, g)
        h = float(np.interp(x, z, r))
        wob = 0.05 * (1 - g) * np.sin(3 * c + 2 * t) if j == 0 else 0.10 * (1 - g) * np.sin(4 * c - 1.6 * t)
        xx = np.clip(x + wob, z[0], z[-1])
        hh = np.interp(xx, z, r) + 0.025
        q = S.project(np.column_stack([xx, hh * np.cos(c), hh * np.sin(c)]))
        q[:, 2] = (np.column_stack([np.zeros(121), np.cos(c), np.sin(c)]) @ R.T)[:, 2]
        ap = la * ease((s5 - tl + 1.3) / 0.6)
        if g < 0.999:
            split(ax, q, colr, 4.6, ap, zorder=6, back=0.0)
        else:
            glowdot(ax, q[0, 0], q[0, 1], colr, ap, ms=12, zorder=7)
    # the doughnut
    ta = la * ease((s5 - td + 1.0) / 0.7)
    if ta > 0:
        Rt = rot3(0.2 + 0.05 * math.sin(0.4 * t), 0.82)
        T = Scene3(Rt, 11.75, 4.65, 1.36)
        Ro, ri = 1.42, 0.62
        u, v = np.meshgrid(np.linspace(0, 2 * math.pi, 49), np.linspace(0, 2 * math.pi, 23))
        tor = lambda u, v, e=0.0: np.stack([(Ro + (ri + e) * np.cos(v)) * np.cos(u), (ri + e) * np.sin(v), (Ro + (ri + e) * np.cos(v)) * np.sin(u)], -1)
        P = tor(u, v)
        T.surface(P[..., 0], P[..., 1], P[..., 2], '#6f5aa8', spec=0.22, ambient=0.34)
        T.draw(ax, ta)
        g = ease((s5 - td - 0.1) / 1.1)
        v0 = lerp(0.9, 2.42, g)                               # from the outer shoulder in to the tight circle round the hole
        vv = v0 + (1 - g) * 0.22 * np.sin(5 * c + 1.5 * t)
        q = T.project(tor(c, vv, 0.03))
        nr = np.stack([np.cos(vv) * np.cos(c), np.sin(vv), np.cos(vv) * np.sin(c)], -1) @ Rt.T
        on = nr[:, 2] > 0
        catch = ease((s5 - td - 1.1) / 0.4)
        cl = mix(GOLD, RED, catch)
        ap = ta * ease((s5 - td + 0.5) / 0.5)
        beat = 1 + 0.25 * catch * math.sin(9 * t)
        glow(ax, np.where(on, q[:, 0], np.nan), np.where(on, q[:, 1], np.nan), cl, ap, lw=4.6 * beat, r=2, zorder=6)
        ax.plot(np.where(on, np.nan, q[:, 0]), np.where(on, np.nan, q[:, 1]), color=cl, lw=3.0, alpha=0.45 * ap, zorder=6, ls=(0, (2, 2)))
        lab(ax, 11.75, 1.95, 'caught on the hole', ta * catch, RED, 24)
    lab(ax, cx, 1.75, 'every loop pulls shut', la * ease((s5 - word(B, 5, 'be pulled') + 0.1) / 0.6), GOLD, 24)
    lab(ax, 8.0, 7.75, 'surfaces standing in for three-dimensional spaces', la * ease((s5 - 2.4) / 0.7), GREY, 20)


# ================================================================================================================ beat 7: the gauge group

LEV = (6.0, 5.0, 4.0, 3.0, 2.0, 1.0)                          # the squared size at each step back; the notch is one unit
GRID = (32, 16, 8, 4, 2, 1)
STOP = 3                                                      # the last level of the picture that the existence proof reaches


@lru_cache(maxsize=1)
def jitter():
    rng = np.random.default_rng(4)
    return rng.normal(0, 1, (240, 2))


def group(fig, t, B):
    a = B.q(7, 0.0, 0.9) * (1 - B.q(8, -0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    s = t - B.s(7)
    # which step
    c = lambda f: cue(B, 7, f) - B.s(7)
    marks = [c('Step back') + 0.4, c('and it shrinks') + 0.2, c('nearly') + 1.0, c('Whether') + 0.2, c('Whether') + 1.4]     # three steps the proof takes; two
    past = ease((s - c('Whether') + 0.2) / 0.6)               # beyond it, drawn as ghosts
    tight = c('and the tighter')
    lev, frac = 0, 0.0
    for k, m in enumerate(marks):
        if s >= m:
            lev, frac = k, ease((s - m) / 0.65)
    q2 = lerp(LEV[lev], LEV[lev + 1], frac) if s >= marks[0] else lerp(4.0, LEV[0], ease((s - tight - 0.7) / 1.7))      # held tighter: bigger
    rho = 1.02 * math.sqrt(q2)
    cx, cy = 8.45, 4.75
    unit = 1.02
    # the grid
    x0, y0, W = 1.0, 2.85, 3.8
    ga = a * ease((s - c('inside') + 0.15) / 0.8)
    si = ease((s - c('one side') + 0.15) / 0.5)               # one side singled out, when it is named
    for k, n in enumerate(GRID):
        vis = 0.0
        if s < marks[0]:
            vis = float(k == 0)
        else:
            vis = (1 - frac) if k == lev else (frac if k == lev + 1 else 0.0)
        if vis <= 0:
            continue
        e = x0 + W * np.arange(n + 1) / n
        f = y0 + W * np.arange(n + 1) / n
        seg = [[(x, y0), (x, y0 + W)] for x in e] + [[(x0, y), (x0 + W, y)] for y in f]
        ax.add_collection(LineCollection(seg, colors=[(*rgb('#7fa8d8'), 0.85 * ga * vis * (1 if k <= STOP else 0.6))], linewidths=1.0 + 2.2 / math.sqrt(n),
                                         linestyles='-' if k <= STOP else (0, (4, 4)), zorder=3))
        i, j = (n * 5) // 8, (n * 5) // 8                      # one side, singled out
        X, Y = x0 + W * i / n, y0 + W * j / n
        w = W / n
        if n == 1:
            X, Y = x0, y0 + W
        glow(ax, [X, X + w], [Y, Y], GOLD, ga * vis * si, lw=5.0, r=2, zorder=5)
        mx, my = X + w / 2, Y
        la = ga * vis * ease((s - c('one side') - 0.4) / 0.7)
        for sg in (-1, 1):
            ax.plot([mx, cx - 0.18 * rho], [my, cy + sg * rho * 0.985], color=GOLD, lw=1.3, alpha=0.45 * la, zorder=2)
    lab(ax, x0 + W / 2, y0 - 0.5, 'one side of the grid', ga * si * (1 - ease((s - marks[0]) / 0.6)), GOLD, 22)
    # the sphere of twists, with the jitter at one fixed size
    sa = a * (1 - 0.62 * past)
    R = rot3(0.36 + 0.05 * math.sin(0.4 * t) + 0.12 * s, 0.36)
    S = Scene3(R, cx, cy, 1.0)
    grow = lerp(1.18 * 2.15 / (unit * math.sqrt(4.0)), 1.0, ease(s / 1.6))
    pos = lerp(8.0, cx, ease(s / 1.2))
    S.cx = pos
    S.ball((0, 0, 0), rho * grow, '#4f86c6', n=26, ambient=0.34, spec=0.22)
    S.draw(ax, sa, zorder=3)
    J = jitter()
    sig = 0.62 * unit
    wob = np.column_stack([J[:, 0] + 0.35 * np.sin(1.7 * t + 9 * J[:, 1]), J[:, 1] + 0.35 * np.cos(1.9 * t + 7 * J[:, 0])]) * sig
    ang = np.hypot(wob[:, 0], wob[:, 1])
    u = wob / np.maximum(ang, 1e-9)[:, None]
    f = ang / (rho * grow)
    c0 = np.array([0.15, 0.30, 1.0])
    c0 /= np.linalg.norm(c0)
    e1 = np.cross([0, 1, 0], c0)
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(c0, e1)
    p = np.cos(f)[:, None] * c0 + np.sin(f)[:, None] * (u[:, :1] * e1 + u[:, 1:] * e2)
    ja = a * ease((s - tight + 0.3) / 0.7) * (1 - 0.35 * past)
    m = p[:, 2] > 0.02
    ax.scatter(pos + 1.01 * rho * grow * p[m, 0], cy + 1.01 * rho * grow * p[m, 1], s=30, facecolors=[(*rgb('#ffe2a0'), 0.85 * ja)], edgecolors='none', zorder=5)
    lab(ax, cx, 1.6, 'every twist it can have: a sphere', a * ease((s - c("it's all") + 0.1) / 0.6) * (1 - ease((s - tight + 0.4) / 0.4)), WHITE, 24)
    lab(ax, cx, 1.6, 'the spread stays the same size', ja * (1 - ease((s - c('The existence')) / 0.6)), '#ffe2a0', 24)
    # the old sizes, as circles: their areas drop by one notch each
    th = np.linspace(0, 2 * math.pi, 140)
    for k in range(lev + (1 if s >= marks[0] else 0)):
        r = unit * math.sqrt(LEV[k])
        ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=GOLD, lw=1.6, alpha=0.5 * a, zorder=2.6, ls=(0, (5, 5)))
    # the stair
    bx, by, bw, bh = 12.0, 2.55, 0.42, 0.72
    ba = a * ease((s - marks[0] + 0.7) / 0.7)
    ax.plot([bx - 0.2, bx + 6 * (bw + 0.05) + 0.35], [by, by], color=GREY, lw=1.6, alpha=ba)
    for k in range(6):
        on = 1.0 if (k == 0 or k <= lev) else (frac if k == lev + 1 and s >= marks[0] else 0.0)
        X = bx + k * (bw + 0.05)
        if k <= STOP:
            ax.add_patch(mp.Rectangle((X, by), bw, bh * LEV[k], fc=GOLD, ec='none', alpha=0.72 * ba * on, zorder=3))
        else:
            ax.add_patch(mp.Rectangle((X, by), bw, bh * LEV[k], fc='none', ec=GOLD, lw=2.0, ls=(0, (3, 2)), alpha=0.8 * ba * on, zorder=3))
    nt = a * ease((s - c('That was') + 0.3) / 0.4) * (1 - ease((s - c('only part') + 0.5) / 0.4))
    if nt > 0:                                                # one notch: the drop from bar to bar, always the same
        for k in range(3):
            X, up = bx + (k + 1) * (bw + 0.05) + bw / 2, 0.10 * math.sin(6 * s + k)
            ax.add_patch(mp.Rectangle((X - bw / 2, by + bh * LEV[k + 1]), bw, bh, fc=YELLOW, ec='none', alpha=(0.45 + up) * nt, zorder=3.2))
        lab(ax, bx + 4 * (bw + 0.05) + 0.1, by + 4.4 * bh, 'a notch', nt, YELLOW, 24, ha='left')
    stop = a * ease((s - c('only part')) / 0.6)
    X = bx + (STOP + 1) * (bw + 0.05) - 0.03
    ax.plot([X, X], [by - 0.25, by + 3.05], color=WHITE, lw=2.6, alpha=stop, zorder=6)
    lab(ax, X + 0.12, by + 2.62, 'the proof\nstops here', stop, WHITE, 22, ha='left')
    lab(ax, bx + 1.4, by + 6 * bh + 0.42, 'its size, squared', ba, GOLD, 22)
    end = a * ease((s - marks[4] - 0.5) / 0.6)
    X = bx + 6 * (bw + 0.05) + 0.12
    glowdot(ax, X, by, RED, end, ms=12, r=4, zorder=8)
    lab(ax, X - 0.05, by - 0.48, 'gone?', end, RED, 22)
    lab(ax, bx + 1.45, by - 1.25, 'the gap: open', a * ease((s - c('and that') + 0.1) / 0.5), RED, 28)
    lab(ax, 15.4, 8.3, 'SU(2); schematic: an ordinary sphere stands in, the notch is not to scale', a * ease((s - 2.2) / 0.8), GREY, 20, ha='right')


# ============================================================================================================ beats 8 and 9: the two laws meet

def nested(fig, t, B):
    a = B.q(8, 0.0, 0.9) * (1 - B.q(9, -0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    d = D()
    s = t - B.s(8)
    T = d['t1'][-1]
    lie = ease((s - word(B, 8, 'into one more') + 0.3) / 2.2)                    # time lies down and becomes a direction of space
    N = 15
    up = np.clip((s - 0.3) / 3.0, 0, 1) * N
    pitch = lerp(0.42, math.pi / 2, lie)
    R = rot3(0.0, pitch)
    c = np.linspace(0, 2 * math.pi, 141)
    cx, cy, sc = 8.2, lerp(2.75, 4.65, lie), 0.72
    ts = word(B, 8, 'contain') - 0.2            # flat, the life runs again, from the outer ring in, and again
    run = ((s - ts) / 1.7) % 1.0 if s > ts else 0.0
    for k in range(N):
        on = min(1.0, max(0.0, up - k))
        if on <= 0:
            continue
        f = k / N
        w = pick(d['w1'], f * (len(d['w1']) - 1)) ** 2         # the widths squared
        h = 2 * f * T                                          # the fourth direction: twice the flow's time
        P = np.column_stack([2 * w[2] * np.cos(c), np.full(141, h * (1 - lie)), 2 * w[1] * np.sin(c)])
        q = P @ R.T
        x, y = cx + sc * q[:, 0], cy + sc * q[:, 1] * 1.0
        col = mix(FLOW, WHITE, 0.55 * f)
        lit = math.exp(-((run * (N + 2) - 1 - k) / 0.9) ** 2) if run > 0 else 0.0
        full = ease(((s - ts) / 1.7 - k / N) * 3) if s > ts else 0.0        # what the light has passed is filled
        ax.add_patch(mp.Polygon(np.column_stack([x, y]), closed=True, fc=mix(mix('#14233b', '#2c5a92', f), '#3f78b8', 0.55 * full), ec='none', alpha=0.55 * a * on,
                                zorder=2 + 0.05 * k))
        glow(ax, x, y, mix(col, WHITE, lit), a * on, lw=2.4 + 4 * lit, r=1, zorder=2.02 + 0.05 * k)
    if up < N - 0.05:                                         # the blob itself, shrinking as it climbs, leaves the rings behind
        f = up / N
        w = pick(d['w1'], f * (len(d['w1']) - 1)) ** 2
        c0 = np.array([[0, 2 * f * T, 0]]) @ R.T
        blob(ax, cx + sc * c0[0, 0], cy + sc * c0[0, 1], (2 * w[2], 2 * w[0], 2 * w[1]), sc, a * ease((s - 0.1) / 0.6) * 0.96, FLOW, R=R, rings=0.0, zorder=5)
    # the end, where the last blob is a point
    top = np.array([[0, 2 * T * (1 - lie), 0]]) @ R.T
    ea = a * ease((s - 3.2) / 0.4)
    glowdot(ax, cx + sc * top[0, 0], cy + sc * top[0, 1], RED, ea, ms=11, r=3, zorder=6)
    # the axis of time
    # up while it stands; laid down it runs along the short axis from the outer ring to the end, whose distance 2T it has to within one part in 200
    foot, tip = (np.array([lerp(-6.9, 0.0, lie), h, z]) @ R.T for h, z in ((0.0, 2 * T * lie), (2 * T * (1 - lie), 0.0)))
    tip = foot + (tip - foot) * (1 - 0.05 * lie)
    arrow(ax, cx + sc * foot[0], cy + sc * foot[1], cx + sc * tip[0], cy + sc * tip[1], a * ease((s - word(B, 8, 'Turn') + 0.15) / 0.7), YELLOW, lw=3.8, head=24, zorder=7)
    lab(ax, cx + sc * tip[0] - 0.25, cy + sc * tip[1] + 0.1, 'time', a * ease((s - word(B, 8, 'Turn') + 0.05) / 0.7) * (1 - ease((lie - 0.05) / 0.3)), YELLOW, 24, ha='right')
    lab(ax, cx, cy - sc * 2 * T - 0.42, 'one more direction of space', a * ease((lie - 0.7) / 0.3), YELLOW, 24)
    va = a * at(t, cue(B, 8, 'fill a patch') - 0.1, 0.7)
    lab(ax, 8.2, 8.0, "a patch of empty four-dimensional world: it solves Einstein's equations", va, GREEN, 24)
    lab(ax, 0.6, 0.95, 'each ring is one whole blob, its widths squared; a map, not to scale', a * ease((s - 1.4) / 0.8), GREY, 20, ha='left')


def grid_of(ax, cx, cy, y, sc, a, m=4, ms=8, color=WHITE, cell=True, rot=0.0):
    i, j = np.meshgrid(np.arange(-m, m + 1), np.arange(-m, m + 1))
    z = (i + 1j * y * j).ravel() / math.sqrt(y) * np.exp(1j * rot)
    k = np.abs(z) < m * 0.80
    w = complex(cx, cy) + sc * z[k]
    ax.plot(w.real, w.imag, 'o', ms=ms, color=color, alpha=a, mec='none', zorder=6, ls='none')
    if cell:
        q = complex(cx, cy) + sc * np.array([0, 1, 1 + 1j * y, 1j * y]) / math.sqrt(y) * np.exp(1j * rot)
        ax.add_patch(mp.Polygon(np.column_stack([q.real, q.imag]), closed=True, fc=GOLD, ec=GOLD, lw=2.4, alpha=0.38 * a, zorder=5))


def slide(fig, t, B):
    a = B.q(9, 0.0, 0.9)
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    d = D()
    s = t - B.s(9)
    tm = word(B, 9, 'So what')
    many = ease((s - tm + 0.1) / 1.0)
    f = np.clip((s - 1.0) / (tm - 1.4), 0, 0.999)
    y = float(np.interp(f, np.linspace(0, 1, len(d['y'])), d['y']))
    view = (-0.02, 0.86, 1.72)
    P = lambda z: to_plane(z, view) + 3.0
    b = a * (1 - many)
    if b > 0:
        clip = mp.Rectangle((6.35, 0.9), 9.1, 7.4, transform=ax.transData, fc='none', ec='none')
        ax.add_patch(clip)
        n0 = len(ax.collections)
        tiling(ax, 'plane', 5.4, b, P, line=0.8)
        for c in ax.collections[n0:]:
            c.set_clip_path(clip)
        x = P(0j).real
        yy = lambda h: P(1j * h).imag
        ax.plot([x, x], [max(0.9, yy(0.02)), 8.3], color=YELLOW, lw=2.0, alpha=0.7 * b, zorder=4)
        glow(ax, [x, x], [yy(d['y'][0]), yy(y)], GOLD, b, lw=4.5, r=2, zorder=5)
        glowdot(ax, x, yy(y), GOLD, b, ms=17, zorder=8)
        w = pick(d['w1'], f * (len(d['w1']) - 1))
        g = np.prod(SIDES) ** (1 / 3)
        blob(ax, 3.1, 6.45, w / g, 1.0, b, FLOW, R=VIEW_R(t))
        glowdot(ax, 3.1, 6.45, RED, b * ease((f - 0.985) / 0.01), ms=13, r=4, zorder=7)
        lab(ax, 6.65, 7.95, "Poincaré's half-plane", b * ease((s - 0.6) / 0.7), BLUE, 22, ha='left')
        lab(ax, 3.1, 0.92, 'the grid of that point', b * ease((s - word(B, 9, 'one shape') + 0.15) / 0.6), WHITE, 22)
    # its grid, then many
    grid_of(ax, lerp(3.1, 1.35 + 1.9 * 3, many), lerp(3.05, 6.95 - 1.8 * 1, many), y, lerp(0.56, 0.36, many), a * ease((s - 0.5) / 0.7), m=3, ms=lerp(8, 4.2, many),
            cell=many < 0.5)
    if many > 0:
        rng = np.random.default_rng(3)
        for k in range(32):
            hh, rt, sh = 0.75 + 0.9 * rng.random(), rng.random() * 3, rng.random()
            if k == 11:
                continue
            on = ease((s - tm + 0.1 - 0.05 * ((k * 7) % 16)) / 0.7)
            gx, gy = 1.35 + 1.9 * (k % 8), 6.95 - 1.8 * (k // 8)
            i, j = np.meshgrid(np.arange(-4, 5), np.arange(-4, 5))
            z = ((i + (sh - 0.5 + 1j * hh) * j) / math.sqrt(hh)).ravel() * np.exp(1j * (rt + 0.1 * t))
            z = z[np.abs(z) < 2.3]
            ax.plot(gx + 0.36 * z.real, gy + 0.36 * z.imag, 'o', ms=4.2, color=BLUE, alpha=a * on * 0.9, mec='none', ls='none', zorder=5)


def draw(fig, t, B):
    base = world(fig)
    base.set_zorder(0)
    top = cam(fig, 8, 4.5, 9, zorder=6)
    heading(top, TITLE, B.a(0, 0.8) * (1 - B.q(0, 8.0, 1.0)))
    two_laws(fig, t, B)
    lives(fig, t, B)
    light_cone(fig, t, B)
    poincare(fig, t, B)
    group(fig, t, B)
    nested(fig, t, B)
    slide(fig, t, B)
