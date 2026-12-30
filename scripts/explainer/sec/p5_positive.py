"""One minus sign: the light cone, the table of overlaps, Weil's form, and the last turn of time.

The idea: a form with exactly one minus has a rule (whatever is square to an arrow that counts minus counts plus), and that one rule is the light cone, Hodge's
theorem on a curve times itself, and the Riemann hypothesis for the waves that the primes weigh. One picture carries it all the way: the cone y^2 = (1 + c) x^2 +
(1 - c) z^2 with its floor. While both numbers are positive it stands; when one goes negative a second direction counts minus, and the cone falls over. The viewer
should come away knowing why "never a second minus" is what holds the roots on their circle, what is proved about it and what is open. Then the minus is turned
into a plus, and the cone closes into the sky on which the last chapter opens.

Claims (T = theorem of the tree, C = classical, N = computed here):
- steps in space count plus, in time minus, light nothing; what is square to an arrow inside the cone lies outside it -> C (reversed Cauchy-Schwarz); T
  Vendor/Whole/Dec24/PlaneJoins/TriangleStar.lean:1191 walls_hodge for the lattice E8 + plane. Drawn exactly: arrow and floor are orthogonal for x^2 + z^2 - y^2
- the table of overlaps of any arrows there has at most one negative eigenvalue -> C (Sylvester). The table and bars are computed from the arrows drawn
- squared lengths as chances (Born's rule) must be positive -> C (quantum mechanics); on the floor they are, by the rule above
- Hodge's index theorem on a curve times itself: rows and columns together count plus, everything square to them minus (the picture has the signs turned round, and says so); hence Weil's bound -> C (Hodge; Weil);
  T Vendor/Nov02/CastelnuovoSeveri.lean:38 castelnuovo_severi, :56 weil_bound, from that rule as a hypothesis. The step and standing still are not on the floor themselves; what is
  left when their rows and columns are taken out is, and there, for a curve of genus one, m steps and n times standing still make 2 (q m^2 + a m n + n^2) with the sign turned (recomputed from the crossing numbers): positive exactly when a^2 < 4 q,
  the quadratic of Part III with its roots on the circle. Drawn for q = 5, a = -2 (y^2 = x^3 - x), then with a pushed to the edge and past it.
  The square with its two crossing lines -> schematic drawing
- Weil's form on waves: H0(g, h) = the part of infinity minus sum over n = p^k of log p / sqrt n times the overlap of g with h slid by log n; the kernel Phi of xi has
  H0(Phi, Phi) = -1/2 and H0(Phi, g) = - (the even state's share of g) -> T Vendor/Whole/Nov21/HodgeKernel/HodgeKernel.lean:332 H0_kernel_self, poleMoment_eq_neg_H0,
  weilForm_eq_H0. The part at infinity is in the table and not in the voice
- the Riemann hypothesis says that every wave square to the even state counts plus, so there is no second minus -> T Vendor/Nov01/WeilHodge.lean rh_iff_weilHodgeIndex
  (Weil), HodgeKernel.lean:344 hodgeIndex_iff_stability, :370; and it is proved -> RH.riemann_hypothesis
- the waves, their overlaps, table and bars -> N: Phi and five smooth waves on |w| < log(6)/2, H0 recomputed from the definition; H0(Phi, Phi) = -0.500000, the five count
  1.198, 1.115, 0.755, 0.458, 0.046. The bars are drawn with their sizes compressed
- "a zero off the line would be a ghost, a second minus": the converse of the same theorem; the falling cone is the exact picture of one floor number going from plus to minus
- a finite table for every prime, with one minus and no second: the supersingular curves at the prime p, their steps at another prime q, and the form 4q |u|^2 - |T u|^2 -> T
  Vendor/Whole/Dec23/FltInputs/EveryLevel.lean:21 ramanujan_every_level (Ramanujan's bound there, no hypothesis left open) with
  Vendor/Whole/Dec18/TurokCmHartnollMp/GeneralSeat.lean:203 ghost_is_photon (minus on the even state, not minus on anything square to it). Theorems/Thm_RH_PencilGaps_pencilGram_card_negEigen_le_one.lean
  and Thm_RH_KreinLanger_kernel_card_negEigen_le_one.lean say it for any vectors, but take that bound as a field of their tower. Drawn: the tables at p = 23, 47, 71 for steps at two,
  computed with Sage: -1 once, all others between 1.7 and 8
- for the billiard's notes: a finite sum of chances for every spin (every symmetric power) is the same as Ramanujan's bound -> T Vendor/Whole/Dec26/RootInputs/BornIsRamanujan.lean rp_iff_symPowBorn, and
  Dec25/ColeyProblems/RamanujanBianchi.lean SymPowBorn (the squares |A(n)|^2, weighed by n to a power beyond one, add up): an equivalence, no progress on it; the bound itself is open.
  Drawn at the prime two: the floor of spin k/2 has the k + 1 numbers r^(k - 2j) at the angles (k - 2j) theta, and a finite sum keeps them inside the circle of radius root 2; theta from the
  first odd note's computed value -1.0683 at two; the size r = 1.12 off the circle is made up ("suppose"). The note's own is on the circle, as far as computed
- the last turn: x^2 + z^2 + s y^2 = w^2 with s from -1 to 1 -> computed; that time turned imaginary changes the sign -> C (Wick)
Changed 27 December (the film read as one script): the ladder of cones is cut with its picture; the last two beats, the tree and the stars, are now the chapter
p5_tree; this one ends on the sky at rest; "a storey of spin" is "every spin there is", in the voice and on the labels; the rule of beat 1 and the one bar of beat 2
have a pause after them, and beat 2 is split for it.
"""
from engine import cue as word_at, TAIL
from kit import *
import p4_join as J

TITLE = 'One minus sign'
BEATS = [
    ("One minus sign. A step through space counts plus, a step through time counts minus, and light is where they cancel. What can one minus do?", 0.2),
    ("It brings a rule. Take any arrow inside the cone, and the floor that's square to it. Tip the arrow, and the floor tips to meet it, but it can never get "
     "in. One arrow counts minus, its whole floor counts plus.", 0.9),
    ("You can see that without the cone. Take any arrows, and write down every pair's overlap: the Gram table again, and its index. Add as many arrows as you "
     "like. At most one bar ever hangs down, never a second.", 0.8),
    ("And on the floor every squared length is a fair chance, as Born's rule needs.", 0.7),
    ("André Weil's curves obey it. Multiply a curve by itself, and count how curves on that surface cross. The one odd direction is the rows and columns together. "
     "Drop two curves onto its floor, a step at one prime and standing still, and the shape of that floor is our quadratic. The floor can never change sign, so the "
     "two roots can't leave the circle.", 0.4,
     "André Vay's curves obey it. Multiply a curve by itself, and count how curves on that surface cross. The one odd direction is the rows and columns together. "
     "Drop two curves onto its floor, a step at one prime and standing still, and the shape of that floor is our quadratic. The floor can never change sign, so the "
     "two roots can't leave the circle."),
    ("For the primes themselves, the arrows are waves. Their table weighs how they overlap, slid by the logarithm of every prime, and of its powers. One wave hangs "
     "down: the one whose tones are zeta itself. The Riemann hypothesis says it's the only one.", 0.3),
    ("A zero off the line would be a ghost: a second bar drops, and the cone falls over. Every prime has a finite table of its own, and there it's proved: never "
     "more than one. For all the waves at once it's Riemann's hypothesis, and that's proved too.", 0.3),
    ("For the billiard's notes, ask that the chances add up to something finite, for every spin there is, and you've asked for exactly Ramanujan's bound. That one's "
     "still open.", 0.5),
    ("Now turn time one last time. The minus becomes a plus, the cone closes, and every direction is alike. A sky.", 1.2),
]
PLUS, MINUS = TEAL, GOLD


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def label(ax, x, y, s, a, color=WHITE, size=24, ha='center', **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1.0, a), ha=ha, va='center', zorder=kw.pop('zorder', 12), **kw)


# ------------------------------------------------------------------------------------------------------------------ data: Weil's form on real waves

def weil_waves():
    """The kernel of xi and five waves on |w| < log(6)/2 that hold none of the even state, square to each other for Weil's form without its pole term."""
    from scipy.special import digamma
    L, N = 3.2, 4096
    w = np.linspace(-L, L, N + 1)
    dw = w[1] - w[0]
    tau = np.linspace(0, 120, 4001)
    C = np.cos(np.outer(tau, w))
    k = np.real(digamma(0.25 + 0.5j * tau)) - math.log(math.pi)
    lam = []
    for p in primes_upto(700):
        q = int(p)
        while math.log(q) < 2 * L:
            lam.append((math.log(q), math.log(p) / math.sqrt(q)))
            q *= int(p)

    def H0(g, h):
        s = np.trapezoid((C @ g) * (C @ h) * k, tau) * dw * dw / math.pi
        for l, c in lam:
            s -= c * dw * (np.sum(g * np.interp(w + l, w, h, left=0, right=0)) + np.sum(h * np.interp(w + l, w, g, left=0, right=0)))
        return float(s)

    u, xi = np.abs(w), np.zeros_like(w)
    for n in range(1, 9):
        xi += 2 * (2 * math.pi ** 2 * n ** 4 * np.exp(4.5 * u) - 3 * math.pi * n * n * np.exp(2.5 * u)) * np.exp(-math.pi * n * n * np.exp(2 * u))
    A = math.log(6) / 2
    b, m = np.zeros_like(w), u < A
    b[m] = np.exp(1 - 1 / (1 - (w[m] / A) ** 2))
    G = np.array([b * np.cos(math.pi * j * w / A) for j in range(3, 10)])
    M = G @ np.exp(-w / 2) * dw
    Z = np.linalg.svd(M[None])[2][1:].T                      # the combinations with no even state in them
    H = np.array([[H0(g, h) for h in G] for g in G])
    e, V = np.linalg.eigh(Z.T @ H @ Z)
    F = np.vstack([xi] + [(Z @ V[:, -j]) @ G for j in range(1, 6)])
    T = np.array([[H0(g, h) for h in F] for g in F])
    d = np.diag(T)
    assert abs(d[0] + 0.5) < 1e-6 and (d[1:] > 0.04).all() and np.abs(T - np.diag(d)).max() < 1e-6
    return w[::4], F[:, ::4], d


def finite_tables():
    """The supersingular curves at p and their steps at two, as the symmetric table 8 - T^2 in the weights that make T symmetric."""
    from sage.all import SupersingularModule, ZZ
    out = {}
    for p in (23, 47, 71):
        C = np.array(SupersingularModule(ZZ(p)).hecke_matrix(2).list(), float)
        n = int(round(len(C) ** 0.5))
        C = C.reshape(n, n)
        C = C if np.allclose(C.sum(1), 3) else C.T
        w, V = np.linalg.eig(C.T)
        m = np.real(V[:, int(np.argmin(abs(w - 3)))])
        m = m / m.sum()
        assert (m > 0).all() and np.allclose(C.sum(1), 3) and np.allclose(m[:, None] * C, (m[:, None] * C).T)
        S = np.sqrt(m)[:, None] * C / np.sqrt(m)[None]
        A = 8 * np.eye(n) - S @ S
        e = np.linalg.eigvalsh(A)
        assert abs(e[0] + 1) < 1e-9 and (e[1:] > 1.7).all()
        out[f'T{p}'] = 0.5 * (A + A.T)
    return out


def prepare(work):
    f = data_path(work, 'p5_positive.npz')
    if os.path.exists(f):
        return
    w, F, d = weil_waves()
    np.savez(f, w=w, F=F, d=d, **finite_tables())


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p5_positive.npz')))


# --------------------------------------------------------------------------------------------------------------------------- the cone and its floor

def null_dirs(l1, l2, n=145):
    """The cone y^2 = l1 x^2 + l2 z^2 (l1 > 0) as closed or open curves of directions, scaled to one Euclidean length: a list of (n x 3)."""
    q = np.linspace(0, 2 * math.pi, n)
    if l2 > 1e-3:
        k = 1 / np.sqrt(l1 * np.cos(q) ** 2 + l2 * np.sin(q) ** 2)
        d = np.column_stack([k * np.cos(q), np.ones(n), k * np.sin(q)])
        return [d / np.linalg.norm(d, axis=1, keepdims=True) * s for s in (1, -1)]
    m = max(-l2, 1e-3)
    k = 1 / np.sqrt(np.cos(q) ** 2 + m * np.sin(q) ** 2)
    d = np.column_stack([np.full(n, 1 / math.sqrt(l1)), k * np.cos(q), k * np.sin(q)])
    return [d / np.linalg.norm(d, axis=1, keepdims=True) * s for s in (1, -1)]


def lorentz(ax, a, cx=J.CX, cy=J.CY, sc=1.0, l1=1.0, l2=1.0, yaw=0.35, pitch=0.30, color=GREEN, disc=None, disc_a=0.0, disc_col=PLUS, zorder=3, apex=True):
    """The cone y^2 = l1 x^2 + l2 z^2 with (if asked) a disc through its apex spanned by two arrows; at l1 = l2 = 1 it is the shared picture."""
    S = Scene3(rot3(yaw, pitch), cx, cy, sc)
    if a <= 0:
        return S
    L = 3.0 * math.sqrt(2)
    C = null_dirs(l1, l2)
    r = np.linspace(0.007, 1, 16)
    for d in C:
        P = r[:, None, None] * L * d[None]
        S.surface(P[..., 0], P[..., 1], P[..., 2], color, a=0.30, spec=0.15)
    if disc is not None and disc_a > 0:
        u, v = disc
        rr, q = np.meshgrid(np.linspace(0.0, 1, 10), np.linspace(0, 2 * math.pi, 61), indexing='ij')
        P = rr[..., None] * (np.cos(q)[..., None] * u + np.sin(q)[..., None] * v)
        S.surface(P[..., 0], P[..., 1], P[..., 2], disc_col, a=0.42 * disc_a, spec=0.10, ambient=0.6)
    S.draw(ax, a=a, zorder=zorder)
    for d in C:
        p = S.project(L * d)
        ax.plot(p[:, 0], p[:, 1], color=color, lw=2.6, alpha=a, zorder=zorder + 1)
    if disc is not None and disc_a > 0:
        q = np.linspace(0, 2 * math.pi, 121)[:, None]
        p = S.project(np.cos(q) * u + np.sin(q) * v)
        ax.plot(p[:, 0], p[:, 1], color=disc_col, lw=2.4, alpha=a * disc_a, zorder=zorder + 1)
    if apex:
        glowdot(ax, cx, cy, WHITE, a, ms=9, zorder=zorder + 2)
    return S


def shot(ax, S, v, a, col, lw=4.6, head=24, zorder=7):
    """An arrow from the apex."""
    if a <= 0:
        return None
    q = S.project(np.asarray(v, float))
    if math.hypot(q[0] - S.cx, q[1] - S.cy) > 0.08:
        arrow(ax, S.cx, S.cy, q[0], q[1], a, col, lw=lw, head=head, zorder=zorder)
    return q


def scale_bar(ax, x, y, v, a, k=2.0, w=0.75, lab=True):
    """One squared length: up for plus, down for minus."""
    if a <= 0:
        return
    ax.plot([x - 0.9, x + 0.9], [y, y], color=GREY, lw=2.4, alpha=a, zorder=4)
    col = PLUS if v >= 0 else MINUS
    ax.add_patch(mp.Rectangle((x - w / 2, y + min(0, k * v)), w, max(0.02, abs(k * v)), color=col, alpha=0.9 * a, lw=0, zorder=5))
    if lab:
        label(ax, x + 1.15, y + 1.15, '+', a * (0.35 + 0.65 * (v > 0.04)), PLUS, 40)
        label(ax, x + 1.15, y - 1.15, '−', a * (0.35 + 0.65 * (v < -0.04)), MINUS, 40)


def rule_scene(fig, t, B):
    """Beats 0 and 1: what counts plus and what counts minus; an arrow and its floor."""
    if t > B.s(2) + 1.2:
        return
    ax = cam(fig)
    if t < 1.15:
        J.cone(ax)
        return
    ts, tt, tl, tw = cue(B, 0, 'A step through space'), cue(B, 0, 'a step through time'), cue(B, 0, 'and light'), cue(B, 0, 'What can')
    ta, tf, tp, tn, to = cue(B, 1, 'Take any arrow'), cue(B, 1, 'and the floor'), cue(B, 1, 'Tip the'), cue(B, 1, 'but it can'), cue(B, 1, 'One arrow')
    go = at(t, B.s(2) - 0.2, 1.2)                            # it makes room for the table
    cx, sc = lerp(J.CX, 3.7, go), lerp(1.0, 0.80, go)
    # beat 0: one arrow swings from space through light to time
    al = 0.0 + 0.5 * math.pi * at(t, tt - 0.35, 0.9) - 0.25 * math.pi * at(t, tl - 0.1, 0.8) + 0.25 * math.pi * at(t, tw + 0.2, 1.0)
    first = at(t, ts - 0.2, 0.5)
    # beat 1: tipped by the rapidity v toward the azimuth f, with the floor square to it
    u = t - tp
    v = 1.25 * math.sin(1.25 * max(0.0, u)) * (1 - at(t, to + 1.6, 1.2)) if t > tp else 0.0
    f = 0.9 * max(0.0, u) * 0.55
    h = np.array([math.cos(f), 0.0, math.sin(f)])
    one = B.on(1)
    if one:
        H = math.cosh(v) * np.array([0, 1.0, 0]) + math.sinh(v) * h
        q = -1.0
    else:
        H = np.array([math.cos(al), math.sin(al), 0.0])
        q = math.cos(2 * al)
    H = H / np.linalg.norm(H)
    e1 = math.cosh(v) * h + math.sinh(v) * np.array([0, 1.0, 0])
    e1 /= np.linalg.norm(e1)
    e2 = np.array([-math.sin(f), 0.0, math.cos(f)])
    fl = at(t, tf - 0.2, 0.9)
    S = lorentz(ax, float(go < 1), cx, J.CY, sc, disc=(3.1 * e1 * max(fl, 1e-3), 3.1 * e2 * max(fl, 1e-3)), disc_a=fl * lerp(1.0, 0.25, go))
    a = 1 - go
    col = mix(PLUS, MINUS, 0.5 - 0.5 * math.cos(2 * al)) if not one else MINUS
    if not one and abs(q) < 0.10:
        col = GREEN
    shot(ax, S, 2.95 * H * first, a * first, col)
    # beside it, what the arrow counts, and what an arrow running round the floor counts
    g = a * at(t, ts - 0.2, 0.6)
    if not one or t < ta + 0.1:
        scale_bar(ax, 13.1, 4.4, q, g)
        for s, c, w in ((ts, PLUS, 'space'), (tt, MINUS, 'time'), (tl, GREEN, 'light')):
            nxt = {ts: tt, tt: tl, tl: tw + 0.4}[s]
            label(ax, 13.1, 7.35, w, g * at(t, s - 0.1, 0.35) * (1 - at(t, nxt - 0.35, 0.3)), c, 30)
    if one:
        b = a * at(t, ta - 0.1, 0.5)
        run = 1.5 * (t - tf)
        w = np.cos(run) * e1 + np.sin(run) * e2
        eu = w / np.linalg.norm(w)
        qf = eu[0] ** 2 + eu[2] ** 2 - eu[1] ** 2
        qa = H[0] ** 2 + H[2] ** 2 - H[1] ** 2
        shot(ax, S, 2.75 * eu * fl, a * fl, PLUS, lw=3.8, head=20)
        scale_bar(ax, 12.2, 4.4, qa, b, lab=False)
        scale_bar(ax, 14.2, 4.4, qf, b * fl, lab=False)
        label(ax, 12.2, 1.75, 'the arrow', b, MINUS, 24)
        label(ax, 14.2, 7.0, 'its floor', b * fl, PLUS, 24)


# ------------------------------------------------------------------------------------------------------------------- the table and its bars

def table(ax, x, y, s, T, a, grown=None):
    """The table of overlaps: a square a pair, teal for plus, gold for minus, the size of the square its strength."""
    n = len(T)
    if a <= 0 or n == 0:
        return
    c = s / max(n, 1)
    m = np.abs(T).max() + 1e-9
    for i in range(n):
        for j in range(n):
            g = 1.0 if grown is None else min(grown[i], grown[j])
            if g <= 0:
                continue
            X, Y = x - s / 2 + c * (j + 0.5), y + s / 2 - c * (i + 0.5)
            ax.add_patch(mp.Rectangle((X - 0.46 * c, Y - 0.46 * c), 0.92 * c, 0.92 * c, fc='#161c29', ec='none', alpha=a * g, zorder=3))
            r = 0.46 * c * (abs(T[i, j]) / m) ** 0.4 * g
            ax.add_patch(mp.Rectangle((X - r, Y - r), 2 * r, 2 * r, color=PLUS if T[i, j] >= 0 else MINUS, alpha=(0.95 if i == j else 0.72) * a, lw=0, zorder=4))


def bars(ax, x, y, w, ev, a, h=1.75, ghost=None, bw=None):
    """The table's own numbers, the one that hangs down first; sizes compressed. `ghost`: the index of a bar drawn red when it hangs."""
    if a <= 0:
        return
    n = len(ev)
    ax.plot([x - w / 2, x + w / 2], [y, y], color=GREY, lw=2.6, alpha=a, zorder=5)
    c = w / n
    bw = 0.62 * c if bw is None else bw
    for i, v in enumerate(ev):
        k = h * math.tanh(1.1 * abs(v)) ** 0.6 * (1 if v > 0 else -1)
        X = x - w / 2 + c * (i + 0.5)
        if abs(v) < 1e-6:
            continue
        col = PLUS if v > 0 else RED if i == ghost else MINUS
        ax.add_patch(mp.Rectangle((X - bw / 2, y + min(0, k)), bw, abs(k), color=col, alpha=0.92 * a, lw=0, zorder=4.5))


def swarm(t):
    """Seven arrows that wander; the first is always inside the cone."""
    out = []
    for i in range(7):
        ph = 2.399 * i + (0.35 + 0.07 * i) * t * (-1) ** i
        up = (1.0, -0.35, 0.55, 1.25, 0.1, -0.7, 0.75)[i] + 0.35 * math.sin(0.9 * t + 1.7 * i)
        rad = (0.35, 1.2, 0.95, 0.6, 1.25, 0.9, 1.05)[i] + 0.12 * math.sin(1.1 * t + i)
        out.append((rad * math.cos(ph), up, rad * math.sin(ph)))
    return np.array(out)


ETA = np.diag([1.0, -1.0, 1.0])


def table_scene(fig, t, B):
    """Beats 2 and 3: arrows in the cone, their table, and the table's own numbers."""
    a = float(t >= B.s(2) + 1.0) * (1 - at(t, B.s(4) - 0.2, 0.8))          # the cone has just arrived here
    if a <= 0:
        return
    ax = cam(fig)
    tk, tw, ti, tm, to, tn = (cue(B, 2, f) for f in ('Take any', 'and write', 'and its index', 'Add as many', 'At most one bar', 'never a second'))
    tf, tb = cue(B, 3, 'on the floor'), cue(B, 3, "as Born's")
    fl = at(t, tf - 0.2, 0.8)
    out = at(t, B.s(2) + 1.2, 0.9) * (1 - at(t, tf - 0.5, 0.8))       # without the cone: only the arrows stay
    S = lorentz(ax, a * (1 - 0.80 * out), 3.7, J.CY, 0.80, disc=(3.1 * np.array([1.0, 0, 0]), 3.1 * np.array([0, 0, 1.0])), disc_a=(0.25 + 0.75 * fl) * (1 - out) ** 0.5)
    glowdot(ax, S.cx, S.cy, WHITE, a * out, ms=9, zorder=5)
    V = swarm(t - B.s(2))
    g = [at(t, B.s(2) + 1.0 + 0.3 * i, 0.6) if i < 3 else at(t, tm - 0.1 + 0.42 * (i - 3), 0.5) for i in range(7)]
    n = max(3, sum(x > 0.01 for x in g))
    dim = 1 - fl
    for i in range(7):
        s = float(V[i] @ ETA @ V[i])
        if g[i] > 0:
            shot(ax, S, V[i] / np.linalg.norm(V[i]) * 2.8 * g[i], a * g[i] * dim, MINUS if s < 0 else PLUS, lw=3.6, head=18, zorder=6)
    T = V[:n] @ ETA @ V[:n].T
    ta = a * at(t, tw - 0.2, 0.7) * dim
    table(ax, 9.7, 4.4, 3.9, T, ta, grown=[1.0 if i < 3 else g[i] for i in range(n)])
    label(ax, 9.7, 6.8, 'every pair', ta, WHITE, 24)
    W = np.sqrt(np.clip(np.array(g[:n]), 1e-6, 1))
    ev = np.linalg.eigvalsh(T * W[:, None] * W[None])
    ev = np.concatenate([ev[:1], np.sort(ev[1:])[::-1]])
    ev = np.where(np.abs(ev) < 1e-7, 0, ev)
    b = a * at(t, ti - 0.2, 0.7) * dim
    pulse = 1 + 0.10 * math.sin(6 * (t - to)) * at(t, to - 0.1, 0.3) * (1 - at(t, tf - 0.4, 0.4))
    bars(ax, 13.85, 4.4, 3.2, ev, b, h=1.9 * pulse)
    label(ax, 13.3, 1.7, 'index: one', b * at(t, to - 0.1, 0.5), MINUS, 26)
    # the floor: an arrow of length one, its two shadows, and their squares filling one whole
    if fl > 0:
        f = 0.9 * (t - tf) + 0.4
        d = np.array([math.cos(f), 0, math.sin(f)])
        shot(ax, S, 2.9 * d, a * fl, WHITE, lw=4.4, head=22, zorder=8)
        for e, col in ((np.array([1.0, 0, 0]), PLUS), (np.array([0, 0, 1.0]), BLUE)):
            c = float(d @ e)
            p, q = S.project(2.9 * d), S.project(2.9 * c * e)
            ax.plot([S.cx, q[0]], [S.cy, q[1]], color=col, lw=5, alpha=a * fl, zorder=7, solid_capstyle='round')
            ax.plot([p[0], q[0]], [p[1], q[1]], color=GREY, lw=1.6, ls=(0, (3, 3)), alpha=a * fl, zorder=6.5)
        x0, w, h = 9.0, 5.2, 0.95
        c2 = math.cos(f) ** 2
        for x1, x2, col in ((0, c2, PLUS), (c2, 1, BLUE)):
            ax.add_patch(mp.Rectangle((x0 + w * x1, 4.0), w * (x2 - x1), h, color=col, alpha=0.9 * a * fl, lw=0, zorder=9))
        ax.add_patch(mp.Rectangle((x0, 4.0), w, h, fill=False, ec=WHITE, lw=2.6, alpha=a * fl, zorder=10))
        label(ax, x0 + w / 2, 5.55, 'two squared shadows', a * fl, WHITE, 26)
        label(ax, x0 + w / 2, 3.35, 'chances that make one whole', a * at(t, tb - 0.4, 0.5), WHITE, 26)


# ------------------------------------------------------------------------------------------------------------------------------- curves

def floor_axes():
    """The step (over root q) and standing still, on the floor whose own directions are x and z."""
    r = math.sqrt(0.5)
    return np.array([r, 0.0, r]), np.array([r, 0.0, -r])


def weil_scene(fig, t, B):
    """Beat 4: rows and columns, a step and standing still, on a curve times itself; the floor they span, and the roots on their circle."""
    s, e = B.s(4), B.s(5)
    a = at(t, s - 0.1, 0.8) * (1 - at(t, e - 0.2, 0.7))
    if a <= 0:
        return
    ax = cam(fig)
    tm, tc, to, tr, tf, ts, tz, tq, tn, tl = (cue(B, 4, f) for f in ('Multiply', 'and count', 'The one odd', 'the rows', 'Drop two', 'a step at', 'and standing', 'and the shape',
                                                                     'The floor can', "can't leave"))
    c0 = -2 / (2 * math.sqrt(5))
    c = c0 + (0.97 - c0) * at(t, tq + 0.5, 1.7) + 0.21 * at(t, tn - 0.05, 0.6) - (1.18 - c0) * at(t, tl - 0.55, 0.9)
    bad = c > 1
    ask = at(t, tq - 0.1, 0.7)
    l1, l2 = (1 + c, 1 - c) if ask > 0 else (1.0, 1.0)
    l1, l2 = lerp(1.0, l1, ask), lerp(1.0, l2, ask)
    S = lorentz(ax, a, 3.7, J.CY, 0.80, l1=l1, l2=l2, yaw=0.35 + 0.10 * math.sin(0.6 * (t - s)), color=RED if bad else GREEN,
                disc=(3.1 * np.array([1.0, 0, 0]), 3.1 * np.array([0, 0, 1.0])), disc_a=0.4 + 0.5 * at(t, tf - 0.2, 0.6))
    # the level curves of the floor's own form
    if ask > 0:
        for v in (0.6, 1.5, 2.8):
            f = np.linspace(0, 2 * math.pi, 181)
            d = l1 * np.cos(f) ** 2 + l2 * np.sin(f) ** 2
            with np.errstate(divide='ignore', invalid='ignore'):
                r = np.where(d > 0, np.sqrt(v / d), np.nan)
            r = np.where(r < 3.05, r, np.nan)
            p = S.project(np.column_stack([r * np.cos(f), 0 * f, r * np.sin(f)]))
            ax.plot(p[:, 0], p[:, 1], color=RED if bad else WHITE, lw=2.0, alpha=0.8 * a * ask, zorder=4.6)
    up = at(t, tr + 0.2, 0.8)
    shot(ax, S, (0, 2.9 * up, 0), a * up, MINUS)
    label(ax, 3.7, 8.05, 'rows and columns', a * up * (1 - 0.7 * at(t, tq, 0.6)), MINUS, 24)
    label(ax, 3.7, 0.98, 'signs turned round', a * at(t, tr, 0.6), GREY, 22)
    m, n = floor_axes()
    k1, k2 = at(t, ts + 0.1, 0.7), at(t, tz + 0.1, 0.7)
    for v, k, col in ((m, k1, BLUE), (n, k2, PLUS)):         # each comes down onto the floor, its rows and columns taken out
        k0 = at(t, tf - 0.1 + (0.35 if col == PLUS else 0.0), 0.5) * (1 - at(t, tq + 0.2, 0.6))
        if k0 > 0:
            top = 2.35 * v + np.array([0, 1.75, 0])
            u = S.project(top)
            shot(ax, S, top, a * k0 * (1 - 0.65 * k), col, lw=3.4, head=18)
            w = S.project(top * np.array([1, 1 - k, 1]))
            ax.plot([u[0], w[0]], [u[1], w[1]], color=col, lw=2.2, ls=(0, (3, 3)), alpha=a * k0 * k, zorder=6)
    p = shot(ax, S, 2.9 * m * k1, a * k1, BLUE)
    if p is not None:
        label(ax, p[0] + 0.55, p[1] - 0.42, 'step', a * k1, BLUE, 24)
    p = shot(ax, S, 2.9 * n * k2, a * k2, PLUS)
    if p is not None:
        label(ax, p[0] + 0.7, p[1] + 0.30, 'stay', a * k2, PLUS, 24)
    # the surface, as a square: left and right sides glued, top and bottom glued
    sq = a * at(t, tm - 0.1, 0.8) * (1 - at(t, tq - 0.1, 0.7))
    if sq > 0:
        x0, y0, w = 9.2, 1.9, 5.0
        ax.add_patch(mp.Rectangle((x0, y0), w, w, fc='#141b29', ec=WHITE, lw=2.4, alpha=sq, zorder=2))
        g = at(t, tm + 0.3, 1.0)
        lit = at(t, to - 0.1, 0.5)
        back = 1 - 0.65 * at(t, tf - 0.2, 0.6)
        for i in range(5):
            f = (i + 0.5) / 5 + 0.05 * math.sin(0.9 * t + i)
            for hor in (0, 1):
                q = at(t, tm + 0.4 + 0.10 * i, 0.7)
                X, Y = ([x0, x0 + w * q], [y0 + w * f] * 2) if hor else ([x0 + w * f] * 2, [y0, y0 + w * q])
                ax.plot(X, Y, color=mix(GREY, MINUS, lit), lw=lerp(1.8, 3.0, lit * back), alpha=sq * back, zorder=3)
        u1, u2 = at(t, tc - 0.2, 0.9), at(t, tc + 0.4, 0.9)
        z = np.linspace(0, 1, 121)
        glow(ax, x0 + w * z[:int(120 * u1) + 1], y0 + w * z[:int(120 * u1) + 1], PLUS, sq * u1 * lerp(0.75, 1.0, k2), lw=3.6, r=2, zorder=5)
        for j in range(3):                                   # the graph of a step, wrapped round: y = 3 x
            X = (j + z) / 3
            K = int(120 * min(1.0, max(0.0, 3 * u2 - j))) + 1
            if u2 > 0 and K > 1:
                glow(ax, x0 + w * X[:K], y0 + w * z[:K], BLUE, sq * u2 * lerp(0.75, 1.0, k1), lw=3.6, r=2, zorder=5)
        hit = at(t, tc + 1.2, 0.5) * (1 - at(t, to, 0.5))
        for x in (0.0, 0.5):
            glowdot(ax, x0 + w * x, y0 + w * x, WHITE, sq * hit, ms=14 + 2 * math.sin(6 * t), r=3, zorder=8)
        label(ax, x0 + w / 2, 7.4, 'a curve times itself', sq * at(t, tm + 0.4, 0.6), WHITE, 26)
        label(ax, 15.4, 0.98, 'schematic', sq, GREY, 20, ha='right')
    dl = a * at(t, tq + 0.1, 0.8)
    if dl > 0:                                               # the two roots
        cx, cy, R = 11.2, 4.4, 1.95
        f = np.linspace(0, 2 * math.pi, 160)
        glow(ax, cx + R * np.cos(f), cy + R * np.sin(f), YELLOW, dl, lw=3.4)
        ax.plot([cx - R - 0.6, cx + R + 2.3], [cy, cy], color=DIM, lw=1.8, alpha=dl)
        if abs(c) <= 1:
            th = math.acos(c)
            pts = [(R * math.cos(th), R * math.sin(th)), (R * math.cos(th), -R * math.sin(th))]
        else:
            v = math.acosh(c)
            pts = [(R * math.exp(v), 0.0), (R * math.exp(-v), 0.0)]
        for (x, y), col in zip(pts, (GOLD, BLUE)):
            glowdot(ax, cx + x, cy + y, RED if bad else col, dl, ms=18, r=4, zorder=8)
        label(ax, cx, 7.4, 'its two roots', dl, WHITE, 26)
        label(ax, cx, 1.35, 'a second minus', dl * at(t, tn + 0.1, 0.3) * (1 - at(t, tl - 0.4, 0.4)), RED, 28)


# --------------------------------------------------------------------------------------------------------------------------------- waves

def curve_at(ax, x, y, w, h, g, a, col=WHITE, lw=2.6, span=1.35, fill=None, zorder=8):
    """A wave as a small graph centred at (x, y)."""
    W = D()['w']
    m = np.abs(W) < span
    X, Y = x + w / 2 * W[m] / span, y + h / 2 * g[m]
    if fill:
        ax.fill_between(X, y, Y, color=fill, alpha=0.25 * a, lw=0, zorder=zorder - 0.2)
    ax.plot(X, Y, color=col, lw=lw, alpha=a, zorder=zorder, solid_capstyle='round')


@lru_cache(maxsize=1)
def unit_waves():
    F = D()['F']
    return F / np.abs(F).max(1, keepdims=True)


def mixing(t):
    """Six waves mixed from the six, slowly changing: any six will do."""
    K = np.array([[math.sin(1.3 * i + 2.1 * j + 0.25 * t * (1 + 0.3 * ((i + j) % 3))) for j in range(6)] for i in range(6)])
    return np.eye(6) + 0.55 * K


def waves_scene(fig, t, B):
    """Beats 5 and 6: the arrows are waves; their table; the one that hangs down; and what a zero off the line would do."""
    s4, s5, s6 = B.s(5), B.s(6), B.s(7)
    a = at(t, s4 - 0.1, 0.8) * (1 - at(t, s6 - 0.2, 0.7))
    if a <= 0:
        return
    ax = cam(fig)
    tw, tt, tl, to, tz, tr = (cue(B, 5, f) for f in ('the arrows are', 'Their table', 'slid by', 'One wave', 'the one whose', 'The Riemann'))
    tg, tb, tc, tf, tm, ta, tp = (cue(B, 6, f) for f in ('would be', 'a second bar', 'and the cone', 'Every prime', "and there it's", 'For all the', "and that's proved"))
    fall = at(t, tb - 0.1, 0.9) - at(t, tf + 0.2, 0.9)
    l2 = 1 - 1.75 * at(t, tb + 0.15, 1.1) + 1.75 * at(t, tf + 0.2, 0.9)
    bad = l2 < 0
    S = lorentz(ax, a, 3.7, J.CY, 0.80, l2=l2, yaw=0.35 + 0.35 * fall, color=RED if bad else mix(GREEN, RED, fall), disc=(3.1 * np.array([1.0, 0, 0]), 3.1 * np.array([0, 0, 1.0])),
                disc_a=0.5 * (1 - 0.7 * fall))
    U = unit_waves()
    on = at(t, tw - 0.2, 0.6)
    wv = 1 - at(t, tf + 0.1, 0.4) * (1 - at(t, ta - 0.1, 0.4))
    q = shot(ax, S, (0, 2.9, 0), a * on, MINUS)
    curve_at(ax, 3.7, 7.72, 2.3, 1.15, U[0], a * wv * at(t, tw, 0.6), MINUS, lw=3.4, fill=MINUS)
    hang = 1 + 0.12 * math.sin(6 * (t - to)) * at(t, to - 0.1, 0.3) * (1 - at(t, tz + 1.2, 0.5))
    for i, (v, col) in enumerate((((1.0, 0, 0), PLUS), ((0, 0, 1.0), RED if fall > 0.55 else PLUS))):
        p = shot(ax, S, 2.9 * np.array(v), a * on, col)
        if p is not None:
            dx, dy = ((0.55, 0.75), (0.05, -0.85))[i]
            curve_at(ax, p[0] + dx, p[1] + dy, 1.7, 0.95, U[i + 1], a * wv * at(t, tw + 0.2 + 0.2 * i, 0.6), col)
    # one wave against another, slid by the logarithm of two, three, four, five
    sl = a * at(t, tt - 0.2, 0.6) * (1 - at(t, to - 0.35, 0.6))
    if sl > 0:
        W = D()['w']
        x0, y0, k = 10.0, 4.6, 1.55
        logs = [math.log(n) for n in (2, 3, 4, 5)]
        u = max(0.0, t - tl + 0.1) / max(0.5, (to - 0.35 - tl) / 4)
        j = min(3, int(u))
        pos = 0.0 if u <= 0 else lerp(logs[j - 1] if j else 0.0, logs[j], ease((u - j) / 0.45))
        g = U[1]
        m = np.abs(W) < 0.92
        h = np.interp(W - pos, W, U[2])
        glow(ax, x0 + k * W[m], y0 + 1.25 * g[m], PLUS, sl, lw=3.0, r=2, zorder=5)
        ax.plot(x0 + k * (W[m] + pos), y0 + 1.25 * U[2][m], color=BLUE, lw=3.0, alpha=sl, zorder=5)
        o = np.abs(W) < 0.92
        o &= np.abs(W - pos) < 0.92
        if o.sum() > 2:
            ax.fill_between(x0 + k * W[o], y0, y0 + 1.25 * (g * h)[o] * 1.6, color=YELLOW, alpha=0.6 * sl, lw=0, zorder=6)
        ax.plot([x0 - 1.7, x0 + 4.6], [y0, y0], color=DIM, lw=1.6, alpha=sl, zorder=3)
        yb = 2.2
        ax.plot([x0, x0 + k * 1.9], [yb, yb], color=GREY, lw=2.2, alpha=sl, zorder=4)
        for n, l in zip((2, 3, 4, 5), logs):
            c = YELLOW if abs(pos - l) < 0.02 else GREY
            ax.plot([x0 + k * l] * 2, [yb - 0.14, yb + 0.14], color=c, lw=3, alpha=sl, zorder=5)
            label(ax, x0 + k * l, yb - 0.5, str(n), sl, c, 24)
        glowdot(ax, x0 + k * pos, yb, YELLOW, sl, ms=13, r=3, zorder=6)
        label(ax, x0 + 1.2, 7.0, 'overlap, slid', sl, WHITE, 26)
        label(ax, x0 - 0.35, yb, 'log', sl, GREY, 24, ha='right')
    # the table of six waves
    tb_ = a * at(t, to - 0.3, 0.7)
    d = D()['d'].copy()
    if tb_ > 0:
        M = mixing(0.8 * (t - to))
        dd = d.copy()
        dd[2] = lerp(d[2], -0.55, fall)
        T = M @ np.diag(dd) @ M.T
        fin = at(t, tf + 0.45, 0.4) * (1 - at(t, ta - 0.45, 0.35))          # the waves step aside for the finite tables
        way = 1 - at(t, tf + 0.1, 0.35) * (1 - at(t, ta - 0.1, 0.4))
        table(ax, 9.7, 4.4, 3.9, T, tb_ * way)
        label(ax, 9.7, 6.8, 'six waves', tb_ * way, WHITE, 24)
        ev = np.linalg.eigvalsh(T)
        bars(ax, 13.85, 4.4, 3.2, ev, tb_ * way, h=1.9 * hang, ghost=1)
        if fin > 0:
            step = max(0.7, (ta - 0.45 - tf - 0.45) / 3)
            for k, p in enumerate((23, 47, 71)):
                v = fin * (at(t, tf + 0.45 + k * step, 0.3) if k else 1.0) * (1 - at(t, tf + 0.45 + (k + 1) * step - 0.3, 0.3) if k < 2 else 1.0)
                if v > 0:
                    Tp = D()[f'T{p}']
                    table(ax, 9.7, 4.4, 3.9, Tp, tb_ * v)
                    label(ax, 9.7, 6.8, f'the prime {p}', tb_ * v, WHITE, 24)
                    bars(ax, 13.85, 4.4, 3.2, np.linalg.eigvalsh(Tp) / 3, tb_ * v, h=1.9)
        only = at(t, tr + 0.4, 0.5) * (1 - at(t, s5 - 0.1, 0.4))
        label(ax, 13.6, 1.75, 'one, and only one', tb_ * only, MINUS, 26)
        label(ax, 13.6, 1.75, 'a ghost', tb_ * at(t, tg, 0.4) * (1 - at(t, tf + 0.2, 0.4)), RED, 30)
        label(ax, 11.6, 1.45, 'a finite table for each prime: proved', tb_ * at(t, tm - 0.2, 0.4) * (1 - at(t, ta - 0.3, 0.3)), GREEN, 26)
        label(ax, 13.6, 1.75, 'all waves: proved', tb_ * at(t, tp - 0.2, 0.4), GREEN, 28)


# ------------------------------------------------------------------------------------------------------------------------------- every spin

def storeys_scene(fig, t, B):
    """Beat 7: at the prime two, the numbers of one spin after another, stacked; a leak too small to see at the bottom breaks the wall higher up."""
    a = at(t, B.s(7) - 0.1, 0.8) * (1 - at(t, B.s(8) - 0.2, 0.7))
    if a <= 0:
        return
    ax = cam(fig)
    tf, te, tx, to = (cue(B, 7, f) for f in ('ask that', 'for every', 'exactly', "That one's"))
    th = math.acos(-1.06833337 / 2)
    r = lerp(1.12, 1.0, at(t, tx - 0.5, 1.4))
    n = 9
    cx, R, sq = 6.3, 1.55, 0.26
    f = np.linspace(0, 2 * math.pi, 90)
    wall = math.sqrt(2) * R
    Y = lambda k: 1.35 + 0.78 * k
    turn = 0.35 * (t - B.s(7))
    for x in (-wall, wall):
        ax.plot([cx + x] * 2, [Y(0) - 0.2, Y(n - 1) + 0.35], color=WHITE, lw=2.4, ls=(0, (5, 4)), alpha=0.8 * a, zorder=2)
    for k in range(n):
        g = at(t, B.s(7) + 0.1 + (te + 0.3 - B.s(7)) * k / 8, 0.5)
        if g <= 0:
            continue
        ax.plot(cx + wall * np.cos(f), Y(k) + sq * wall * np.sin(f), color=GREY, lw=1.2, alpha=0.5 * a * g, zorder=2)
        ax.plot(cx + R * np.cos(f), Y(k) + sq * R * np.sin(f), color=YELLOW, lw=2.2, alpha=0.8 * a * g, zorder=3)
        for j in range(k + 1):
            m = k - 2 * j
            z = r ** m * np.exp(1j * (m * th + turn))
            out = abs(z) > math.sqrt(2) + 1e-9
            col = RED if out else GOLD if m > 0 else BLUE if m < 0 else WHITE
            glowdot(ax, cx + R * z.real, Y(k) + sq * R * z.imag, col, a * g, ms=13 if out else 10, r=3 if out else 2, zorder=6 + 0.1 * (z.imag < 0))
    v = a * at(t, te + 0.1, 0.6)                             # the highest spin drawn, from above
    if v > 0:
        X, Y0, k1 = 12.6, 4.6, 0.60
        ax.plot(X + k1 * R * np.cos(f), Y0 + k1 * R * np.sin(f), color=YELLOW, lw=2.6, alpha=v, zorder=3)
        ax.plot(X + k1 * wall * np.cos(f), Y0 + k1 * wall * np.sin(f), color=WHITE, lw=2.2, ls=(0, (5, 4)), alpha=0.8 * v, zorder=3)
        for j in range(n):
            m = n - 1 - 2 * j
            z = r ** m * np.exp(1j * (m * th + turn))
            out = abs(z) > math.sqrt(2) + 1e-9
            glowdot(ax, X + k1 * R * z.real, Y0 + k1 * R * z.imag, RED if out else GOLD if m > 0 else BLUE if m < 0 else WHITE, v, ms=13 if out else 10, r=3 if out else 2, zorder=6)
        label(ax, X, Y0 - 2.75, 'the highest, from above', v * (1 - at(t, to - 0.3, 0.3)), GREY, 22)
    leak = at(t, te + 0.2, 0.5) * (1 - at(t, tx - 0.6, 0.5))
    label(ax, 12.6, 7.95, 'suppose a small leak', a * leak, RED, 26)
    label(ax, 12.6, 7.95, 'on the circle, for every spin', a * at(t, tx + 0.3, 0.5), YELLOW, 26)
    label(ax, 3.5, Y(0), 'no spin', a, GREY, 22, ha='right')
    label(ax, 3.5, Y(n - 1), 'more spin', a * at(t, te + 0.4, 0.5), GREY, 22, ha='right')
    arrow(ax, 2.9, Y(0) + 0.5, 2.9, Y(n - 1) - 0.5, a * at(t, te - 0.2, 0.6), GREY, lw=2.2, head=16)
    label(ax, 12.6, 2.1, 'for every note: open', a * at(t, to - 0.1, 0.5), RED, 30)
    label(ax, 15.4, 0.98, 'the prime two', a, GREY, 22, ha='right')


# ----------------------------------------------------------------------------------------------------------------------- the turn

def quadric(ax, a, s, w, cx=J.CX, cy=J.CY, yaw=0.35, pitch=0.30, col=GREEN, al=0.30):
    """The surface x^2 + z^2 + s y^2 = w^2: the cone at s = -1, w = 0; a ball at s = 1."""
    S = Scene3(rot3(yaw, pitch), cx, cy, 1.0)
    H = 3.0 if s <= 0 else min(3.0 + 0.3 * s, w / math.sqrt(s))
    u = np.sin(np.linspace(-0.5 * math.pi, 0.5 * math.pi, 41)) if s > 0 else np.linspace(-1, 1, 41)
    y = H * u
    r = np.sqrt(np.clip(w * w - s * y * y, 0, None))
    q = np.linspace(0, 2 * math.pi, 73)
    S.surface(r[:, None] * np.cos(q)[None], np.repeat(y[:, None], 73, 1), r[:, None] * np.sin(q)[None], col, a=al, spec=0.15)
    S.draw(ax, a, zorder=3)
    for i in (0, -1):
        if r[i] > 0.02:
            p = S.project(np.column_stack([r[i] * np.cos(q), np.full(73, y[i]), r[i] * np.sin(q)]))
            ax.plot(p[:, 0], p[:, 1], color=col, lw=2.6, alpha=a, zorder=4)
    for f in np.arange(12) * math.pi / 6 + 0.1:
        p = S.project(np.column_stack([r * math.cos(f), y, r * math.sin(f)]))
        ax.plot(p[:, 0], p[:, 1], color=col, lw=1.4, alpha=0.45 * a, zorder=3.5)


def turn_scene(fig, t, B):
    """Beat 8: the sign goes from minus to plus, and the cone closes into the ball of the sky."""
    a = at(t, B.s(8) - 0.2, 0.7)
    if a <= 0:
        return
    ax = cam(fig)
    end = B.e(8) + TAIL - 0.7                                # from here on exactly the shared picture
    if t >= end:
        J.sky(ax)
        return
    tn, tm, tc, ts = (cue(B, 8, f) for f in ('Now turn', 'The minus', 'the cone closes', 'A sky'))
    x = ease((t - tm + 0.2) / (tc + 1.1 - tm))
    s = -1 + 2 * x
    w = 3.3 * ease(1.35 * x)
    sky = at(t, ts - 0.7, 1.1)
    quadric(ax, a * (1 - sky), s, w, yaw=0.35 + 0.25 * (t - B.s(8)), pitch=lerp(0.30, 0.42, x), al=lerp(0.30, 0.20, x))
    glowdot(ax, J.CX, J.CY, WHITE, a * (1 - at(t, tm, 0.8)), ms=9, zorder=6)
    slow = 1 - min(1.0, max(0.0, (t - ts + 0.7) / (end - ts + 0.7)))
    J.sky(ax, a=a * sky, turn=-0.9 * slow * slow)               # it comes to rest
    # the sign itself
    g = a * at(t, tn, 0.6) * (1 - at(t, ts - 0.8, 0.6))
    X, Y, r = 13.2, 4.4, 0.95
    f = math.pi * x
    q = np.linspace(0, 2 * math.pi, 80)
    ax.plot(X + r * np.cos(q), Y + r * np.sin(q), color=DIM, lw=2, alpha=g)
    u = np.linspace(0, max(f, 1e-3), 40)
    glow(ax, X + r * np.cos(math.pi - u), Y + r * np.sin(math.pi - u), YELLOW, g, lw=3.2, r=2)
    glowdot(ax, X + r * math.cos(math.pi - f), Y + r * math.sin(math.pi - f), WHITE, g, ms=13, r=3)
    label(ax, X - r - 0.42, Y, '−', g * (1 - 0.6 * x), MINUS, 40)
    label(ax, X + r + 0.42, Y, '+', g * (0.4 + 0.6 * x), PLUS, 40)
    label(ax, X, Y - 1.55, 'time', g, GREY, 26)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    rule_scene(fig, t, B)
    table_scene(fig, t, B)
    weil_scene(fig, t, B)
    waves_scene(fig, t, B)
    storeys_scene(fig, t, B)
    turn_scene(fig, t, B)
    ax = cam(fig, zorder=9)
    heading(ax, TITLE, at(t, 1.6, 0.8) * (1 - at(t, B.e(0) - 0.6, 0.6)))
