"""Gluing flux: why a flux cannot end, who can notice it, and why that holds two charges together.

The idea is one count. A line of flux can be pushed aside for nothing, so only a whole sheet of squares with no gap can notice it; the line could come
down over any tile of the floor, so the sheet has a square over every tile, and its shadow covers the floor; each square of the sheet has a price, and
at strong coupling the price beats the number of ways to crumple it. So the line passes unnoticed, a loop of two charges is scrambled, and the fading goes
by its area. The viewer should leave knowing why the area comes in (the shadow), and why the argument stops when the coupling is weak.

Claims:
- a turn on every side; the flux of a square is what fails to close; two squares glued along a side: the side is run once each way and cancels -> classical
  (Stokes; the holonomies multiply once carried to a common corner); in the tree Vendor/Whole/Dec23/CubeGlue/CubeFlux.lean merge, cap_up. Drawn: turns that add
- six squares closed into a box have no rim, so what goes in comes out -> classical (Bianchi); mod 2: Dec25/ToricCode/FaceDistance.lean wrapAt_cube (a box has no flux)
- turning the sign of one side bends the line round it, and at every coupling the sum over all fields does not change (moving is free; having a line is another matter) -> Dec25/ToricCode/TwistDeletion.lean wordZ_eq_of_sub_eq, integral_openTerm_of_undoesW
  (link signs preserve the measure). Every move drawn is one such flip: the four squares round one side
- if a line cost nothing to have (an assumption, said so): each line through a loop of a two-colour quark flips its sign, and free lines cancel it, by a fixed factor for each square enclosed -> a reading, labelled 'a picture, not the proof'
  (classical picture of 't Hooft and of Mack and Petkova); drawn: independent points, for which the mean sign is exp(-2 density area) exactly. The theorem that carries the step on the lattice:
  the loop is bounded by the share that notices, to the power of its area over the sheet's: Dec24/PenroseProcess/WilsonStiffness.lean:104 wilson_le_stiffness
  (Tomboulis-Yaffe, Nov17/YmGapNewer/KanazawaEndgame.lean:704)
- a square either does not care about the line or, with a share at most 1 - exp(-2 beta), notices it -> TwistDeletion.lean plaqWeight_sub_le, sum_superset_openTerm_le
- the line gets past a set of noticing squares exactly when the set contains no closed sheet that it crosses an odd number of times
  -> Dec25/ToricCode/OddSheets.lean exists_undoesW_iff. Drawn: random squares, the line's way round them found by search; a sheet with a hole; the hole closed
- a sheet has a square over every tile of the floor, because the line's crossings are odd at every place -> FaceDistance.lean wrapAt_eq_wrap, sq_le_weight;
  OddSheets.lean sq_le_card_of_mem_oddSheets; the flat one attains it: plane_mem_oddSheets
- the sheets drawn: closed (even at every side), connected, odd over every tile, checked in `prepare`; made from the flat one by adding and removing boxes
  (every closed sheet of the class is the flat one plus boxes: Dec23/CubeGlue/LatticeCode.lean codeword_decomp)
- at most a fixed factor more sheets for each further square, a fixed price for each square; price below choice: all of them weigh at most
  L^2 (576 eps)^(L^2), once 576 eps is at most a half -> OddSheets.lean card_oddSheetsOf_plane_le, sum_oddSheetsOf_plane_le; TwistArea.lean twist_deficit_area. The chart draws these bounds, at 576 eps = 0.02 and then at 432
- the loop of two charges then fades with its area, on the lattice at strong coupling, for every SU(N), N >= 2 -> Dec25/ToricCode/CentreArea.lean wilson_area_strong_su
  (rectangles in a plane with time whose sides are the box's over powers of two). That this is what holds two charges together is the classical reading of the loop
- weak coupling: eps tends to 1 and the bound says nothing; open -> TwistArea.lean "What is not here"; LIVE_PROOF.md; dag/STATE.md "Now"
- half the sum and half the difference of the two weights (without and with the line) are the horizons of a hole; the share that notices is twice 1 - irrShare, the spin's
  share of the mass squared; the loops are bounded by that share, so its closing fast enough is enough (one direction only: WilsonStiffness.lean wilson_le_mined) -> Dec25/ToricCode/SheetHole.lean word_hole, seam_hole_le; Dec24/PenroseProcess/StiffnessAreaLaw.lean:219
  vortex_deficit_eq_mined. Two colours. Drawn: the bound X^(L^2) on the ratio of the horizons, X = 0.8, L = 2 to 6
- two colours only (SU(3) has three single units that combine, CubeGlue/Colour.lean:366 baryon): four boxes meet at a square, and their fluxes, whole numbers, integrate to zero unless they add up to an even number
  -> CubeFlux.lean four_cubes; Dec24/InversionPath/FourCorners.lean:837 four_flux_even
- the same rule on the six faces of a cube -> FourCorners.lean:274 e8_cube_faces (shown in the next chapter)
The box is drawn in three dimensions; the lattice of the theorems has four, and the line is there a sheet of its own. Said on screen, as is that far more squares
are drawn than notice at the coupling of the chart (a share of 0.085 drawn, 0.02/576 meant); the weak box and the weak chart agree (0.75).
Changed after an independent check: 'free to move' is kept apart from 'free to have'; the hole and the even rule say two colours; bounds are called bounds.
27 December: strong and weak coupling are said as twists held loosely and tightly (Part II's word); the two terms stay on screen.
"""
from engine import cue as word_at
from kit import *
import p4_join as J

TITLE = 'Gluing flux'
BEATS = [
    ("Put a turn on every side of a grid, and go round one square. What doesn't close is the flux.", 0.3),
    ("Glue on a second square. The side they share is walked once each way, so it cancels, and only the rim counts. Fold six into a box, and "
     "there's no rim left. Whatever flux goes in must come out.", 0.6),
    ("So a line of flux can't end. But flip the sign of one side, and the line bends round it, for free: added up over all fields, nothing has changed. "
     "So it can wander anywhere.", 0.3),
    ("Take two charges, made together, pulled apart, and brought back. With two colours, every line inside their loop flips its sign. "
     "Suppose a line costs nothing even to have. Then there are almost as many minuses as pluses, every step apart costs the same again, and the pair never comes free.", 0.1),
    ("So does a line cost anything? Only if some square notices it. When the twists are loosely held, few do, and it slips between them. "
     "To catch it takes a full sheet, right across the whole grid. One tear, and it's through.", 0.1),
    ("The line could come down anywhere, so the sheet needs a square above every tile of the floor. Crumple it as you like: "
     "its shadow still covers the floor. No sheet is smaller than the flat one.", 0.7),
    ("There are many more crumpled ones. But each extra square allows at most a fixed number of times more choices, and each has its price. "
     "When price beats choice, all the sheets together weigh less than a bound that shrinks with every tile of the floor.", 0.3),
    ("So the line goes unnoticed, and the charges stay together. On a grid, with the twists held loosely, that's proved, for any number of colours. "
     "Hold them tighter, and more squares notice, until nearly all do. The count wins long before that, and this argument goes silent. That case is open.", 0.2),
    ("Stay with two colours. Weigh the grid without the line, and with it, and read half the sum and half the difference as a hole's two horizons. "
     "What the sheets notice is twice the spin's share, the part Penrose could mine. If the inner horizon closes fast enough as the floor grows, the charges are confined.", 0.2),
    ("One more rule for two colours. In four dimensions, four boxes meet at every square, each with a whole number of units. "
     "Together they must be even, or the picture counts for nothing.", 0.2),
    ("Even at every face. Put a bit on each corner of a cube, ask every face to be even, and see what is left.", 0.1),
]

L, H = 7, 7                                                     # the box of the sheets: L x L tiles, H high; the far sides are joined
SHEET, FLUX, NOTE = GOLD, BLUE, '#ffe9a8'
FACE = '#1c2436'


def cue(B, i, frag):
    """The moment the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def bump(t, t0, d=0.8):
    """Up and down once over d seconds."""
    return math.sin(math.pi * min(1.0, max(0.0, (t - t0) / d)))


# ------------------------------------------------------------------------------------------------------------ closed sheets
# A sheet is the boundary of a set of filled boxes (everything near the floor filled, everything near the top empty), so it is closed by construction, and
# the line that comes down over any tile crosses it an odd number of times. One move adds or takes away one box.

DIRS = [(0, 0, -1), (0, 0, 1), (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)]


def nb(c, d):
    return (c[0] + d[0]) % L, (c[1] + d[1]) % L, c[2] + d[2]


def crumple(n_batches=60, K=0.30, seed=4, lo=1, hi=H - 1, per=9):
    """States of the sheet and the moves between them: a Metropolis walk on the number of squares, a few boxes at a time, no two of them touching."""
    g = np.random.default_rng(seed)
    F = np.zeros((L, L, H), bool)
    F[:, :, :3] = True
    out, moves = [F.copy()], []
    cells = [(i, j, k) for i in range(1, L - 1) for j in range(1, L - 1) for k in range(lo, hi)]      # the rim stays flat, so the far sides match
    for b in range(n_batches):
        done, mv = [], []
        kk = K if b > 6 else 0.16
        for q in g.permutation(len(cells)):
            if len(mv) >= per:
                break
            c = cells[q]
            if any(max(min((c[0] - e[0]) % L, (e[0] - c[0]) % L), min((c[1] - e[1]) % L, (e[1] - c[1]) % L), abs(c[2] - e[2])) <= 1 for e in done):
                continue
            full = [F[nb(c, d)] for d in DIRS]
            s = sum(full)
            if not 1 <= s <= 5:                                  # no loose bubbles
                continue
            dE = (6 - 2 * s) if not F[c] else (2 * s - 6)
            if dE > 0 and g.random() > math.exp(-2 * kk * dE):
                continue
            G = F.copy()
            G[c] = ~G[c]
            for e in done:
                G[e] = ~G[e]
            if not connected(G):
                continue
            d = next(m for m in (0, 2, 3, 4, 5, 1) if full[m])   # the box grows out of (or back into) this filled neighbour
            mv.append((*c, d, int(not F[c])))
            done.append(c)
        for e in done:
            F[e] = ~F[e]
        out.append(F.copy())
        moves.append(mv)
    return np.array(out), moves


def faces_of(F):
    """The squares of the sheet: (axis, i, j, k), the square on the low side of the box (i, j, k) across that axis."""
    r = []
    for ax in range(3):
        G = F ^ np.roll(F, 1, axis=ax)
        if ax == 2:
            G[:, :, 0] = False
        r += [(ax, *q) for q in np.argwhere(G)]
    return r


def sides_of(f):
    ax, i, j, k = f
    p = [i, j, k]
    o = [m for m in range(3) if m != ax]
    r = []
    for u, v in (o, o[::-1]):
        a = list(p)
        r.append((u, *[a[0] % L, a[1] % L, a[2]]))
        a[v] += 1
        r.append((u, *[a[0] % L, a[1] % L, a[2]]))
    return r


def connected(F):
    fs = faces_of(F)
    par = {}

    def find(x):
        while par.setdefault(x, x) != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for q, f in enumerate(fs):
        for s in sides_of(f):
            par[find(('f', q))] = find(s)
    return len({find(('f', q)) for q in range(len(fs))}) == 1


def check_sheet(F):
    """Closed, connected, crossed an odd number of times over every tile, at least as many squares as the floor. Returns the number of squares."""
    fs = faces_of(F)
    cnt = {}
    for f in fs:
        for s in sides_of(f):
            cnt[s] = cnt.get(s, 0) + 1
    assert all(v % 2 == 0 for v in cnt.values())
    assert connected(F)
    up = np.zeros((L, L), int)
    for ax, i, j, k in fs:
        if ax == 2:
            up[i, j] += 1
    assert (up % 2 == 1).all() and len(fs) >= L * L
    return len(fs), up


def way_down(S, a, b, stop=None):
    """The shortest way for the line from the top box over the tile (a, b) down to its bottom box, through no square of S and never through the box's sides."""
    from collections import deque
    s, e = (a, b, H - 1), (a, b, 0)
    prev, Q = {s: None}, deque([s])
    while Q:
        c = Q.popleft()
        if c == e:
            r = [c]
            while prev[r[-1]] is not None:
                r.append(prev[r[-1]])
            return r[::-1]
        for ax, sg in ((2, -1), (0, 1), (0, -1), (1, 1), (1, -1), (2, 1)):
            n = list(c)
            n[ax] += sg
            n = tuple(n)
            if not (0 <= n[0] < L and 0 <= n[1] < L and 0 <= n[2] < H) or n in prev:
                continue
            f = (ax, *(c if sg < 0 else n))
            if f in S:
                continue
            prev[n] = c
            Q.append(n)
    return None


def prepare(work):
    p = data_path(work, 'p5_flux.npz')
    if os.path.exists(p):
        return
    st, mv = crumple()
    n = np.array([check_sheet(F)[0] for F in st])
    flat = np.array([(b, *m) for b, r in enumerate(mv) for m in r])
    g = np.random.default_rng(21)                                # squares that notice, scattered: six sets, and a way past each
    allf = [(ax, i, j, k) for ax in range(3) for i in range(L) for j in range(L) for k in range(H) if (i, j, k)[ax] > 0]
    sets, ways = [], []
    while len(sets) < 6:
        S = {f for f in allf if g.random() < 0.085}
        w = way_down(S, 3, 3)
        if w is None or not 10 <= len(w) <= 18 or not any((2, 3, 3, k) in S for k in range(1, H)):
            continue
        sets.append(S)
        ways.append(w)
    np.savez(p, st=st, mv=flat, n=n, sets=np.array([(q, *f) for q, S in enumerate(sets) for f in sorted(S)]),
             ways=np.array([(q, *c) for q, w in enumerate(ways) for c in w]))


@lru_cache(maxsize=1)
def D():
    d = dict(np.load(data_path(workdir(), 'p5_flux.npz')))
    return d


# -------------------------------------------------------------------------------------------------------- drawing in the box

class View:
    """Grid places (i, j, k), k up, to the page. pitch = pi/2 looks straight down, with i to the right and j up the page."""

    def __init__(self, yaw, pitch, cx, cy, sc, c0, persp=0.0):
        self.R, self.cx, self.cy, self.sc, self.c0, self.persp = rot3(yaw, pitch), cx, cy, sc, np.asarray(c0, float), persp
        self.polys, self.z, self.fc, self.ec, self.lw = [], [], [], [], []

    def __call__(self, P):
        d = np.asarray(P, float) - self.c0
        Q = np.stack([d[..., 0], d[..., 2], -d[..., 1]], -1) @ self.R.T
        f = 1 / (1 - self.persp * Q[..., 2])
        return np.stack([self.cx + self.sc * Q[..., 0] * f, self.cy + self.sc * Q[..., 1] * f, Q[..., 2]], -1)

    def quads(self, P, color, a=1.0, edge='#0b0e16', lw=1.0, amb=0.34, bias=0.0):
        """Lit squares: P is (n, 4, 3) in grid places; color a hex or an (n, 3) array; a a number or n numbers."""
        P = np.asarray(P, float)
        if not len(P):
            return
        q = self(P)
        d = P - self.c0
        W = np.stack([d[..., 0], d[..., 2], -d[..., 1]], -1) @ self.R.T
        nr = np.cross(W[:, 2] - W[:, 0], W[:, 3] - W[:, 1])
        nr /= np.linalg.norm(nr, axis=1, keepdims=True) + 1e-12
        s = amb + (1 - amb) * np.abs(nr @ LIGHT)
        c = np.broadcast_to(rgb(color) if isinstance(color, str) else np.asarray(color, float), (len(P), 3))
        a = np.broadcast_to(np.asarray(a, float), (len(P),))
        e = rgb(edge)
        for m in range(len(P)):
            if a[m] <= 0.004:
                continue
            self.polys.append(q[m, :, :2])
            self.z.append(q[m, :, 2].mean() + bias)
            self.fc.append((*np.clip(c[m] * s[m], 0, 1), a[m]))
            self.ec.append((*e, min(1.0, 0.9 * a[m] + 0.05)) if lw else (0, 0, 0, 0))
            self.lw.append(lw)

    def line(self, P, color, a=1.0, lw=4.0, halo=True, bias=0.05):
        """A curve that passes behind and in front of the squares."""
        if a <= 0:
            return
        q = self(np.asarray(P, float))
        c = rgb(color)
        for m in range(len(q) - 1):
            z = (q[m, 2] + q[m + 1, 2]) / 2 + bias
            if halo:
                self.polys.append(q[[m, m + 1], :2]); self.z.append(z - 0.01); self.fc.append((0, 0, 0, 0)); self.ec.append((*c, 0.16 * a)); self.lw.append(lw * 3.2)
            self.polys.append(q[[m, m + 1], :2]); self.z.append(z); self.fc.append((0, 0, 0, 0)); self.ec.append((*c, a)); self.lw.append(lw)

    def poly(self, P, color, a=1.0, bias=0.06):
        if a <= 0:
            return
        q = self(np.asarray(P, float))
        self.polys.append(q[:, :2]); self.z.append(q[:, 2].mean() + bias); self.fc.append((*rgb(color), a)); self.ec.append((0, 0, 0, 0)); self.lw.append(0)

    def draw(self, ax, zorder=3):
        if not self.polys:
            return
        o = np.argsort(self.z, kind='stable')
        ax.add_collection(PolyCollection([self.polys[m] for m in o], facecolors=[self.fc[m] for m in o], edgecolors=[self.ec[m] for m in o],
                                         linewidths=[self.lw[m] for m in o], closed=True, capstyle='round', joinstyle='round', zorder=zorder))


def square_of(ax, i, j, k):
    """The four corners of the square on the low side of the box (i, j, k) across the axis."""
    p = np.array([i, j, k], float)
    u, v = [np.eye(3)[m] for m in range(3) if m != ax]
    return np.array([p, p + u, p + u + v, p + v])


def sheet_quads(F, mv=(), u=1.0):
    """The squares of the sheet F with the moves `mv` a share u of the way done."""
    mv = [tuple(int(x) for x in m) for m in mv]
    skip = {m[:3] for m in mv}
    Q = []
    for ax in range(3):
        G = F ^ np.roll(F, 1, axis=ax)
        if ax == 2:
            G[:, :, 0] = False
        for c in np.argwhere(G):
            lowc = list(c)
            lowc[ax] = (lowc[ax] - 1) % F.shape[ax]
            if tuple(c) in skip or tuple(lowc) in skip:
                continue
            Q.append(square_of(ax, *c))
            if ax < 2 and c[ax] == 0:                            # the side of the box is joined to the far side: show the wall at both
                e = [int(x) for x in c]
                e[ax] = L
                Q.append(square_of(ax, *e))
    for i, j, k, d, add in mv:
        c = (i, j, k)
        f = ease(u) if add else 1 - ease(u)
        g = -np.array(DIRS[d], float)                            # the way the box grows
        ax = int(np.argmax(np.abs(g)))
        o = np.array(c, float)
        base = o if g.sum() > 0 else o + np.abs(g)
        e1, e2 = [np.eye(3)[m] for m in range(3) if m != ax]
        oo = o * (1 - np.abs(g)) + base * np.abs(g)
        far = F[nb(c, tuple(int(x) for x in g))]
        if f < 1 or not far:
            p = oo + f * g
            Q.append([p, p + e1, p + e1 + e2, p + e2])
        if far and f < 1:
            p = oo + g
            Q.append([p, p + e1, p + e1 + e2, p + e2])
        for d2 in DIRS:
            if abs(np.dot(d2, g)) > 0:
                continue
            full = F[nb(c, d2)]
            a, b = (f, 1.0) if full else (0.0, f)
            if b - a < 1e-3:
                continue
            m = int(np.argmax(np.abs(d2)))
            w = e1 + e2 - np.abs(np.array(d2, float))            # the other way along the wall
            p = oo + (np.abs(np.array(d2, float)) if sum(d2) > 0 else 0)
            Q.append([p + a * g, p + a * g + w, p + b * g + w, p + b * g])
    return np.array(Q, float).reshape(-1, 4, 3)


def moves_of(b):
    m = D()['mv']
    return [tuple(r[1:]) for r in m[m[:, 0] == b]]


def sheet_at(s):
    """The sheet at the place s along the walk (whole numbers are states): its squares, how many there are at the last state, the state."""
    st = D()['st']
    b = int(min(len(st) - 1, max(0, math.floor(s))))
    u = s - b
    if u <= 0 or b >= len(st) - 1:
        return sheet_quads(st[b]), int(D()['n'][b]), st[b]
    return sheet_quads(st[b], moves_of(b), u), int(D()['n'][b if u < 0.5 else b + 1]), st[b if u < 0.5 else b + 1]


def soft(P, n=2):
    """Round the corners of a lattice path."""
    P = np.asarray(P, float)
    for _ in range(n):
        A, C = P[:-1], P[1:]
        M = np.empty((2 * len(A), 3))
        M[0::2], M[1::2] = 0.75 * A + 0.25 * C, 0.25 * A + 0.75 * C
        P = np.vstack([P[:1], M, P[-1:]])
    return P


def even_out(P, n=140):
    P = np.asarray(P, float)
    d = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(P, axis=0), axis=1))])
    s = np.linspace(0, d[-1], n)
    return np.stack([np.interp(s, d, P[:, m]) for m in range(3)], 1)


def centre(c):
    return np.asarray(c, float) + 0.5


def wires(ax, V, n, m, h, a, color=GREY, lw=1.2, zorder=2):
    """The sides of a grid of n x m x h boxes, nearer ones brighter."""
    if a <= 0:
        return
    S = []
    for i in range(n + 1):
        for j in range(m + 1):
            S.append([(i, j, 0), (i, j, h)])
    for k in range(h + 1):
        for j in range(m + 1):
            S.append([(0, j, k), (n, j, k)])
        for i in range(n + 1):
            S.append([(i, 0, k), (i, m, k)])
    q = V(np.array(S, float))
    z = q[..., 2].mean(1)
    f = (z - z.min()) / (np.ptp(z) + 1e-9)
    c = np.zeros((len(S), 4))
    c[:, :3] = rgb(color)
    c[:, 3] = a * (0.16 + 0.42 * f)
    ax.add_collection(LineCollection(q[..., :2], colors=c, linewidths=lw * (0.8 + 0.7 * f), zorder=zorder))


def frame(ax, V, a, h=H, color=GREY, zorder=2):
    """The twelve sides of the whole box."""
    if a <= 0:
        return
    C = np.array([(i, j, k) for i in (0, L) for j in (0, L) for k in (0, h)], float)
    for p in range(8):
        for q in range(p):
            if (C[p] != C[q]).sum() == 1:
                r = V(C[[p, q]])
                ax.plot(r[:, 0], r[:, 1], color=color, lw=1.6, alpha=0.55 * a, zorder=zorder)


def floor(ax, V, a, lit=None, color=SHEET, zorder=1.5):
    """The tiles of the floor; `lit` (L x L, 0 to 1) is the sheet's shadow on them."""
    if a <= 0:
        return
    P = np.array([square_of(2, i, j, 0) for i in range(L) for j in range(L)])
    q = V(P)[..., :2]
    lit = np.zeros((L, L)) if lit is None else lit
    c = np.array([rgb(FACE) + (0.62 * rgb(color) - rgb(FACE)) * x for x in lit.ravel()])
    ax.add_collection(PolyCollection(q, facecolors=np.column_stack([np.clip(c, 0, 1), np.full(L * L, a)]), edgecolors=[(*rgb('#0b0e16'), a)], linewidths=1.6, zorder=zorder))


def label(ax, x, y, s, a, color=WHITE, size=26, ha='center', zorder=9):
    if a > 0:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va='center', zorder=zorder)


# ----------------------------------------------------------------------------------------- acts 0 and 1: a square, two, a box

TURNS = np.array([0.62, 0.40, 0.74, 0.46])                      # the turns on the four sides (radians); the ramp climbs with them
CLIMB = 0.42                                                    # height of the ramp for one radian
SQ = np.array([(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)], float)


def ramp(f):
    """The place on the ramp a share f (0 to 4 sides) of the way round, and the turn so far."""
    k = min(3, int(f))
    u = f - k
    th = TURNS[:k].sum() + TURNS[k] * u
    p = SQ[k] + (SQ[k + 1] - SQ[k]) * u
    return p, th


def act_ramp(fig, t, B):
    t1 = cue(B, 0, 'go round') - 0.2
    tg = cue(B, 0, "What doesn't") - 0.1
    tl = B.s(1) - 0.25
    if t < min(0.9, t1 - 0.3):
        J.loop(cam(fig))
        return
    ax = cam(fig)
    flat = at(t, tl, 0.8)
    tilt = at(t, min(0.9, t1 - 0.3), 1.6)
    yaw, pitch, sc, c0, cx = pose_box(t, B)
    V = View(yaw, pitch, cx, 4.4, sc, c0)
    up = CLIMB * (1 - flat)
    P = np.column_stack([SQ, np.zeros(5)])
    q = V(P)
    glow(ax, q[:, 0], q[:, 1], GOLD, 1.0, lw=3.4 - 1.4 * tilt * (1 - flat), zorder=2)
    for k in range(4):                                           # the four arrows of the shared picture
        m, d = (P[k] + P[k + 1]) / 2, (P[k + 1] - P[k])
        a0, a1 = V(np.array([m - 0.047 * d, m + 0.07 * d]))
        arrow(ax, a0[0], a0[1], a1[0], a1[1], 1 - 0.75 * tilt * (1 - flat), color=GOLD, lw=3.0, head=22, zorder=4)
        ax.plot([q[k, 0]], [q[k, 1]], 'o', ms=9, color=WHITE, mec='none', zorder=5)
    f = 4 * ease((t - t1) / max(1.5, tg - t1 + 0.3))
    if f > 0.01 and flat < 1:
        n = np.linspace(0, f, max(3, int(40 * f)))
        pts = [ramp(x) for x in n]
        R = np.array([(*p, up * th) for p, th in pts])
        base = np.array([(*p, 0.0) for p, th in pts])
        for m in range(len(R) - 1):                              # the wall under the ramp
            V.poly([base[m], base[m + 1], R[m + 1], R[m]], GOLD, 0.20 * (1 - flat), bias=0)
        V.line(R, GOLD, 1 - flat, lw=4.2)
        V.draw(ax)
        r = V(R[-1])
        glowdot(ax, r[0], r[1], WHITE, 1 - flat, ms=11, zorder=7)
        tot = TURNS.sum()
        g = at(t, tg, 0.6) * (1 - flat)
        if g > 0:                                                # what does not close
            a, b = V(np.array([(0, 0, 0), (0, 0, up * tot)]))
            glow(ax, [a[0], lerp(a[0], b[0], g)], [a[1], lerp(a[1], b[1], g)], FLUX, g, lw=6, zorder=6)
        al = at(t, t1 - 0.1, 0.5) * (1 - flat)                   # the same number as an angle
        x, y, rr = 13.0, 4.7, 1.25
        th = pts[-1][1]
        c = np.linspace(0, 2 * math.pi, 100)
        ax.plot(x + rr * np.cos(c), y + rr * np.sin(c), color=GREY, lw=1.8, alpha=al)
        w = np.linspace(math.pi / 2, math.pi / 2 - th, 40)
        ax.add_patch(mp.Polygon(np.column_stack([np.append(x, x + rr * np.cos(w)), np.append(y, y + rr * np.sin(w))]), closed=True,
                                fc=mix(GOLD, FLUX, g), ec='none', alpha=0.35 * al))
        ax.plot([x, x], [y, y + rr], color=GREY, lw=3, alpha=al)
        arrow(ax, x, y, x + rr * math.cos(math.pi / 2 - th), y + rr * math.sin(math.pi / 2 - th), al, color=mix(WHITE, FLUX, g), lw=4, head=20)
        label(ax, x, y - 1.75, 'the turn so far' if g < 0.5 else 'the flux', al * abs(2 * g - 1), color=GREY if g < 0.5 else FLUX, size=26)


def pose_box(t, B):
    """The eye over beats 0 to 2: straight down on one square, then tilted, round the net, and low before the box."""
    t1 = min(0.9, cue(B, 0, 'go round') - 0.5)
    tg, tf, tc = cue(B, 1, 'Glue on') - 0.6, cue(B, 1, 'Fold six') - 0.5, cue(B, 1, "there's no rim") - 0.3
    t2 = B.s(2) - 0.3
    K = [(t1, (0.0, math.pi / 2, 3.4, 0.5, 0.5, 0.0, 8.0)), (t1 + 1.6, (0.55, 0.62, 3.5, 0.5, 0.5, 0.35, 6.9)), (tg, (0.55, 0.62, 3.5, 0.5, 0.5, 0.30, 6.9)),
         (tg + 1.3, (0.16, 1.05, 3.0, 1.0, 0.5, 0.0, 8.0)), (tf, (0.16, 1.05, 3.0, 1.0, 0.5, 0.0, 8.0)), (tf + 1.0, (0.40, 0.80, 2.2, 1.0, 0.5, 0.1, 8.0)),
         (tc + 0.6, (0.62, 0.40, 2.7, 0.5, 0.5, 0.5, 8.0)), (t2, (0.70, 0.40, 2.7, 0.5, 0.5, 0.5, 8.0)), (t2 + 1.6, (0.62, 0.34, 1.02, 0.5, 0.5, 0.5, 8.0))]
    y, p, s, a, b, c, x = keyed(t, K)
    return y, p, s, (a, b, c), x


def wall(k, d, y, ph, ps=None):
    """A point at the distance d from the hinge of the k-th wall (east, north, west, south), y along it, the wall raised by ph. With `ps`: on the lid beyond."""
    if ps is None:
        r, z = d * math.cos(ph), d * math.sin(ph)
    else:
        r, z = math.cos(ph) + d * math.cos(ph + ps), math.sin(ph) + d * math.sin(ph + ps)
    return [(1 + r, y, z), (1 - y, 1 + r, z), (-r, 1 - y, z), (y, -r, z)][k]


def act_fold(fig, t, B):
    """Squares glued along sides: what is walked both ways goes. Every side that is left is drawn."""
    ts = B.s(1) - 0.25
    if t < ts or t > B.s(2) + 2.2:
        return
    ax = cam(fig)
    yaw, pitch, sc, c0, cx = pose_box(t, B)
    V = View(yaw, pitch, cx, 4.4, sc, c0)
    t2, tcan, trim = cue(B, 1, 'Glue on') - 0.1, cue(B, 1, 'so it cancels') - 0.1, cue(B, 1, 'only the rim') - 0.1
    tf, tn, tio = cue(B, 1, 'Fold six') - 0.1, cue(B, 1, "there's no rim") - 0.2, cue(B, 1, 'Whatever flux') - 0.1
    ph = math.pi / 2 * ease((t - tf - 0.9) / max(0.6, tn - tf - 1.0))
    ps = math.pi / 2 * ease((t - tn + 0.25) / 0.8)
    come = {'E': at(t, t2, 0.9), 'N': at(t, tf, 0.5), 'W': at(t, tf + 0.12, 0.5), 'S': at(t, tf + 0.24, 0.5), 'T': at(t, tf + 0.36, 0.5)}
    seam = at(t, tn - 0.35, 0.35)
    shut = at(t, tn + 0.35, 0.35)
    glue = {'E': at(t, tcan, 0.6), 'N': come['N'] ** 4, 'W': come['W'] ** 4, 'S': come['S'] ** 4, 'T': come['T'] ** 4}
    C = [(0, 0), (1, 0), (1, 1), (0, 1)]
    F = {'C': np.array([(x, y, 0.0) for x, y in C])}
    for k, n in enumerate('ENWS'):
        if come[n] > 0:
            off = 1.1 * (1 - come[n]) * np.array([(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0)][k], float)
            F[n] = np.array([wall(k, d, y, ph) for d, y in C]) + off
    if come['T'] > 0:
        F['T'] = np.array([wall(0, d, y, ph, ps) for d, y in C]) + 1.1 * (1 - come['T']) * np.array([1.0, 0, 0])
    # sides of a square in the order hinge-parallel: 0 = side y = 0, 1 = far, 2 = side y = 1, 3 = hinge
    gone = {('C', 1): glue['E'], ('C', 2): glue['N'], ('C', 3): glue['W'], ('C', 0): glue['S'], ('E', 3): glue['E'], ('N', 3): glue['N'], ('W', 3): glue['W'],
            ('S', 3): glue['S'], ('E', 1): glue['T'], ('T', 3): glue['T']}
    for n in 'ENWS':
        gone[n, 0] = gone[n, 2] = seam
    for s in (('N', 1), ('W', 1), ('S', 1), ('T', 0), ('T', 1), ('T', 2)):
        gone[s] = shut
    out = at(t, B.s(2) + 0.2, 1.2)
    for n, Q in F.items():
        a = 1.0 if n in 'C' else come[n]
        V.quads([Q], '#4a5f8a', 0.42 * a * (1 - out), edge='#8fa3c8', lw=1.6)
        m = Q.mean(0)
        I = Q + 0.085 * (m - Q) / 0.7071 * 1.0
        nr = np.cross(Q[1] - Q[0], Q[3] - Q[0])
        eye = V.R.T @ np.array([0, 0, 1.0])
        nr = nr * (1 if nr @ np.array([eye[0], -eye[2], eye[1]]) > 0 else -1) * 0.012
        for s in range(4):
            al = a * (1 - gone.get((n, s), 0.0))
            hot = (n, s) in (('C', 1), ('E', 3)) and cue(B, 1, 'The side they') - 0.1 < t < tcan + 0.7
            if al <= 0.01:
                continue
            p, q = I[s] + nr, I[(s + 1) % 4] + nr
            col = YELLOW if hot else GOLD
            V.line([p, q], col, al, lw=5 if hot else 3.6, halo=hot, bias=0.08)
            d = q - p
            w = np.cross(nr / np.linalg.norm(nr), d)
            o = (p + q) / 2
            V.poly([o + 0.13 * d, o - 0.05 * d + 0.075 * w, o - 0.05 * d - 0.075 * w], col, al, bias=0.10)
    # the flux through the finished box
    io = ease((t - tio) / 1.4)
    if io > 0:
        top, bot = 1.9 + 4 * out, -0.9 - 4 * out
        z = top + (bot - top) * io
        V.line(np.array([(0.5, 0.5, x) for x in np.linspace(top, z, 40)]), FLUX, 1.0, lw=5)
        for w in (1.0, 0.0):                                     # where it goes in and comes out
            if z < w and out < 1:
                V.line(np.array([(0.5 + 0.13 * math.cos(x), 0.5 + 0.13 * math.sin(x), w) for x in np.linspace(0, 6.2832, 24)]), FLUX, 1 - out, lw=2.4, bias=0.1)
    V.draw(ax)
    th = cue(B, 1, 'The side they') - 0.1
    if th < t < tcan + 0.5:                                      # the shared side, walked once each way
        u = ((t - th) / 1.3) % 1
        for x, y in ((0.94, 0.08 + 0.84 * u), (1.06, 0.92 - 0.84 * u)):
            p = V(np.array([x, y, 0.02]))
            glowdot(ax, p[0], p[1], WHITE, at(t, th, 0.3) * (1 - at(t, tcan, 0.4)), ms=10, r=2)
    if trim < t < tf + 0.1:                                      # a bead round the rim of the two
        u = ((t - trim) / 2.2 * 6) % 6
        R = np.array([(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1), (0, 0)], float)
        k = int(u)
        p = V(np.array([*(R[k] + (R[k + 1] - R[k]) * (u - k)), 0.0]))
        glowdot(ax, p[0], p[1], WHITE, at(t, trim, 0.3) * (1 - at(t, tf - 0.2, 0.3)), ms=11)


# ---------------------------------------------------------------------------------------------- act 2: the line in the grid

N2 = 2                                                          # boxes on each side of the first one


@lru_cache(maxsize=1)
def wander(n=30, seed=8):
    """A line through the grid and the flips of single sides that move it: a list of (before, after, the side flipped), the lines matched box by box."""
    g = np.random.default_rng(seed)
    P = [np.array((0, 0, k)) for k in range(N2, -N2 - 1, -1)]
    D3 = [np.array(d) for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))]
    out = []
    ok = lambda c: max(abs(c[0]), abs(c[1])) <= N2 and abs(c[2]) < N2
    while len(out) < n:
        keys = {tuple(p) for p in P}
        if out:
            m = int(g.integers(1, len(P) - 2))
        else:
            m = 2                                                # the first one just under the first box, toward the eye
        e = D3[int(g.integers(4))] if out else np.array((1, 0, 0))
        A, C = P[m], P[m + 1]
        if out and g.random() < 0.72:                            # round a corner, or straighten
            if m + 2 < len(P) and tuple(P[m + 2] - C) != tuple(C - A):
                X = A + P[m + 2] - C
                if tuple(X) not in keys and ok(X):
                    Q = P[:m + 1] + [X] + P[m + 2:]
                    out.append((P, Q, side(A, C, P[m + 2], X)))
                    P = Q
                    continue
                if m + 3 < len(P) and abs(P[m + 3] - A).sum() == 1 and len(P) > 9 and g.random() < 0.6:
                    out.append((P, P[:m + 1] + [A, P[m + 3]] + P[m + 3:], side(A, C, P[m + 2], P[m + 3])))
                    P = P[:m + 1] + P[m + 3:]
                    continue
            continue
        if abs(e @ (C - A)) > 0 or len(P) > 12:
            continue
        X, Y = A + e, C + e
        if tuple(X) in keys or tuple(Y) in keys or not (ok(X) and ok(Y)):
            continue
        Q = P[:m + 1] + [X, Y] + P[m + 1:]
        out.append((P[:m + 1] + [A, C] + P[m + 1:], Q, side(A, C, X, Y)))
        P = Q
    return out


def side(*c):
    """The side that four boxes share, as its two ends."""
    c = np.array(c)
    m = c.mean(0) + 0.5
    ax = int(np.argmin(np.ptp(c, axis=0)))
    e = 0.5 * np.eye(3)[ax]
    return np.array([m - e, m + e])


def act_grid(fig, t, B):
    t0 = B.s(2) - 0.1
    tdown = B.s(3) - 0.2
    if t < t0 or t > tdown + 1.3:
        return
    ax = cam(fig)
    yaw, pitch, sc, c0, cx = pose_box(t, B)
    dn = at(t, tdown, 1.2)
    yaw = lerp(yaw + 0.05 * (t - t0), 0.0, dn)
    V = View(yaw, lerp(pitch, math.pi / 2, dn), lerp(cx, 5.9, dn), lerp(4.4, 4.7, dn), sc, c0)
    o = np.array([-N2, -N2, -N2], float)

    class W:                                                     # the grid is centred on the first box
        def __new__(cls, P):
            return V(np.asarray(P, float) + o)
    n = 2 * N2 + 1
    al = at(t, t0 + 0.5, 1.2) * (1 - at(t, tdown + 0.5, 0.7))
    wires(ax, W, n, n, n, 1.15 * al)
    M = wander()
    tb, tfree = cue(B, 2, 'But flip') - 0.1, cue(B, 2, 'So it can wander') - 0.2
    first = cue(B, 2, 'the line bends') - 0.1
    ends = lambda P: np.vstack([[P[0] + np.array([0, 0, 1.4])], P, [P[-1] - np.array([0, 0, 1.4])]]) + 0.5
    if t < first:
        Q, S, u = ends(np.array(M[0][0], float)), M[0][2], 0.0
        hot = at(t, tb, 0.4)
    else:
        step = 0.23
        k = 0 if t < tfree else 1 + int((t - tfree) / step)
        if k >= len(M):
            k, u = len(M) - 1, 1.0
        else:
            u = ease((t - first) / 0.8) if k == 0 else ease(((t - tfree) - (k - 1) * step) / (0.95 * step))
        a, b, S = M[k]
        Q = ends(np.array(a, float) * (1 - u) + np.array(b, float) * u)
        hot = 1.0 if k == 0 else 1 - 0.6 * u
    line = even_out(soft(Q, 3), 120)
    V.line(line, FLUX, 1 - at(t, tdown + 0.4, 0.6), lw=5)
    if hot > 0 and dn < 0.3:                                     # the side whose sign is turned
        V.line(S, RED, hot * (1 - 3 * dn), lw=6)
    V.draw(ax)
    if t < first + 1.2 and hot > 0:
        p = V(S.mean(0))
        label(ax, p[0] + 0.42, p[1] + 0.32, '$-$', hot * (1 - at(t, first + 0.8, 0.4)), color=RED, size=36)
    if dn < 0.5:
        s = (0.42 * t) % 1
        p = V(line[int(s * (len(line) - 1))])
        glowdot(ax, p[0], p[1], WHITE, 1 - 2 * dn, ms=8, r=2)
    label(ax, 13.4, 1.25, 'top and bottom are joined', at(t, t0 + 1.4) * (1 - at(t, tfree, 0.5)), color=GREY, size=22)


# ----------------------------------------------------------------------------------------- act 3: two charges and their loop

TILE, RHO, TALL = 1.02, 0.115, 3                                # a tile on the page, lines per tile, how long the pair lasts (tiles)
PX, PY = 5.9, 4.95


@lru_cache(maxsize=1)
def drift(seed=5):
    g = np.random.default_rng(seed)
    n = int(round(RHO * 15 * 11))
    return g.uniform((-1.8, -1.0), (13.5, 10.2), (n, 2)), g.uniform(0.5, 1.15, (n, 2, 3)), g.uniform(0, 6.283, (n, 2, 3)), g.uniform(0.25, 0.6, (n, 2, 3))


def lines_at(t):
    """Where the lines come through the page: independent points that wander."""
    b, w, f, a = drift()
    return b + (a * np.sin(w * 1.5 * t + f)).sum(-1)


def act_loop(fig, t, B):
    t0, t1 = B.s(3) + 0.1, B.s(4) + 0.5
    if t < t0 or t > t1:
        return
    ax = cam(fig)
    al = at(t, t0 + 0.1, 0.8) * (1 - at(t, B.s(4) - 0.4, 0.8))
    x0, x1, y0, y1 = 0.6, 11.2, 1.9, 8.0
    for x in np.arange(PX - 0.5 * TILE - 5 * TILE, x1 + 0.1, TILE):
        if x > x0 - 0.1:
            ax.plot([x, x], [y0, y1], color=DIM, lw=1.2, alpha=0.6 * al, zorder=1)
    for y in np.arange(PY - 1.5 * TILE - 1 * TILE, y1 + 0.1, TILE):
        if y > y0 - 0.1:
            ax.plot([x0, x1], [y, y], color=DIM, lw=1.2, alpha=0.6 * al, zorder=1)
    ta, tp, tb = cue(B, 3, 'made together') - 0.1, cue(B, 3, 'pulled apart') - 0.1, cue(B, 3, 'brought back') + 0.5
    tin, tm, te = cue(B, 3, 'every line') - 0.1, cue(B, 3, 'Then there are') - 0.1, cue(B, 3, 'every step') - 0.1
    tn = cue(B, 3, 'and the pair') - 0.1
    w = 2.0 + 4.0 * at(t, tm + 0.5, 2.2) - 5.0 * at(t, te - 0.7, 0.6)
    steps = [te + 0.15 + (tn + 0.6 - te) * q / 5 for q in range(6)]
    w += sum(at(t, s, 0.4) for s in steps[1:])
    w = max(1.0, w)
    hx, hy = w * TILE / 2, TALL * TILE / 2
    cx = PX
    c = np.array([(cx, PY - hy), (cx + hx, PY - hy), (cx + hx, PY + hy), (cx, PY + hy)])
    P = lines_at(t)
    vis = (P[:, 0] > x0) & (P[:, 0] < x1) & (P[:, 1] > y0) & (P[:, 1] < y1)
    inside = (abs(P[:, 0] - cx) < hx) & (abs(P[:, 1] - PY) < hy)
    run = ease((t - ta) / max(1.0, tb - ta)) if t < tb else 1.0
    live = at(t, tin, 0.4)
    odd = inside.sum() % 2 == 1 and live > 0.3
    col = mix(WHITE, PURPLE if odd else GOLD, live)
    for s in (1, -1):                                            # the two charges, out, up and back
        X, Y = [cx, cx + s * hx, cx + s * hx, cx], [PY - hy, PY - hy, PY + hy, PY + hy]
        x, y = partial(X, Y, run)
        glow(ax, x, y, col, al, lw=4.5, zorder=4)
        if run < 1:
            glowdot(ax, x[-1], y[-1], WHITE, al, ms=13, zorder=6)
        else:
            L_ = 2 * hx + 2 * hy
            q = (1.1 * (t - tb)) % 2.2 / 1.6
            if q < 1:
                x, y = partial(X, Y, q)
                glowdot(ax, x[-1], y[-1], WHITE, al, ms=11, zorder=6)
    if live > 0:
        ax.add_patch(mp.Rectangle((cx - hx, PY - hy), 2 * hx, 2 * hy, fc=col, ec='none', alpha=0.16 * al * live, zorder=2))
        label(ax, cx, PY, '$-$' if odd else '$+$', 0.95 * al * live, color=col, size=54, zorder=5)
    for (x, y), v, i in zip(P, vis, inside):
        if v:
            glowdot(ax, x, y, FLUX, al * (1.0 if i or live < 0.5 else 0.65), ms=9, r=2, zorder=5.5)
    # the share of plus and of minus, over all the places the lines may take
    m = at(t, tm, 0.5) * al
    if m > 0:
        pl = (1 + math.exp(-2 * RHO * w * TALL)) / 2
        X0, W_ = 1.9, 8.0
        ax.add_patch(mp.Rectangle((X0, 1.02), W_ * pl, 0.42, fc=GOLD, ec='none', alpha=0.9 * m, zorder=4))
        ax.add_patch(mp.Rectangle((X0 + W_ * pl, 1.02), W_ * (1 - pl), 0.42, fc=PURPLE, ec='none', alpha=0.9 * m, zorder=4))
        ax.plot([X0 + W_ / 2] * 2, [0.92, 1.54], color=WHITE, lw=2.4, alpha=m, zorder=5)
        label(ax, X0 - 0.35, 1.23, '$+$', m, color=GOLD, size=30)
        label(ax, X0 + W_ + 0.35, 1.23, '$-$', m, color=PURPLE, size=30)
    label(ax, 5.9, 8.33, 'a picture, not the proof', al * at(t, tin), color=GREY, size=22)
    arrow(ax, 11.6, 3.5, 11.6, 6.2, al * at(t, ta, 0.5), color=GREY, lw=2.4, head=18)
    label(ax, 11.6, 6.55, 'time', al * at(t, ta, 0.5), color=GREY, size=22)
    k = at(t, te - 0.1, 0.4) * al                                # the price, one equal block for each step apart
    if k > 0:
        bx, by, bh = 12.7, 1.7, 0.84
        for q in range(6):
            f = at(t, steps[q], 0.35)
            if f > 0:
                ax.add_patch(mp.Rectangle((bx, by + q * bh + 0.5 * (1 - f)), 1.5, bh - 0.09, fc=TEAL, ec='none', alpha=0.9 * f * k, zorder=4))
        label(ax, bx + 0.75, by + 6 * bh + 0.45, 'the price', k, color=TEAL, size=26)


# ------------------------------------------------------------------------------------- acts 4 and 5: who notices, the shadow

def big(t, B, ty=0.0):
    return View(0.58 + 0.03 * math.sin(0.35 * t), 0.40, 8.0, 4.47, 0.715, (L / 2, L / 2, H / 2))


@lru_cache(maxsize=None)
def scatter(q):
    s = D()['sets']
    return np.array([square_of(*r[1:]) for r in s[s[:, 0] == q]])


@lru_cache(maxsize=None)
def slip(q):
    w = D()['ways']
    P = np.array([centre(r[1:]) for r in w[w[:, 0] == q]])
    P = np.vstack([P[:1] + [0, 0, 0.9], P, P[-1:] - [0, 0, 0.9]])
    return even_out(soft(P, 3))


GAP_S = 2                                                       # the state of the sheet in which it is caught and torn


@lru_cache(maxsize=1)
def torn():
    """The sheet with one gap near the eye: the squares that go (all over four tiles of the floor), and the line's way through, checked to meet nothing else."""
    F = D()['st'][GAP_S]
    fs = set(faces_of(F))
    tiles = [(3, 0), (4, 0), (3, 1), (4, 1)]
    hole = {f for f in fs if (f[0] == 2 and f[1:3] in tiles) or (f[0] == 0 and f[1] == 4 and f[2] in (0, 1)) or (f[0] == 1 and f[2] == 1 and f[1] in (3, 4))}
    way = [(3, 3, k) for k in (6, 5)] + [(3, 2, 5), (3, 1, 5)] + [(3, 1, k) for k in (4, 3, 2, 1, 0)] + [(3, 2, 0), (3, 3, 0)]
    for a, b in zip(way, way[1:]):
        ax = next(m for m in range(3) if a[m] != b[m])
        assert (ax, *max(a, b)) not in fs - hole
    P = np.array([centre(c) for c in way])
    P = np.vstack([P[:1] + [0, 0, 0.9], P, P[-1:] - [0, 0, 0.9]])
    return hole, even_out(soft(P, 3))


def straight(i, j):
    return even_out(np.array([(i, j, H + 0.4), (i, j, -0.4)]))


def crossings(F, i, j):
    """The heights at which the line over the tile (i, j) meets the sheet."""
    i, j = int(np.clip(i, 0, L - 1)), int(np.clip(j, 0, L - 1))
    c = F[i, j]
    return [k for k in range(1, H) if c[k] != c[k - 1]]


def sparks(ax, V, F, x, y, a, t):
    for k in crossings(F, x, y):
        p = V(np.array([x, y, k]))
        for r in range(3):
            u = (1.4 * t + r / 3) % 1
            ax.add_patch(mp.Ellipse((p[0], p[1]), 1.7 * u, 0.75 * u, fc='none', ec=WHITE, lw=2.4, alpha=0.8 * a * (1 - u), zorder=8))
        glowdot(ax, p[0], p[1], WHITE, a, ms=11, zorder=8)


ROAM = [(3.5, 3.5), (1.5, 1.5), (5.5, 0.5), (6.5, 4.5), (2.5, 5.5), (0.5, 3.5), (3.5, 1.5)]


def act_sheet(fig, t, B):
    t0, t6 = B.s(4) - 0.1, B.s(6) - 0.1
    if t < t0 or t > t6 + 0.9:
        return
    ax = cam(fig)
    V = big(t, B)
    tf, ts, tw = cue(B, 4, 'When the twists') - 0.1, cue(B, 4, 'it slips') - 0.2, cue(B, 4, 'To catch it') - 0.1
    tall, tgap, thr = cue(B, 4, 'a full sheet') - 0.1, cue(B, 4, 'One tear') - 0.1, cue(B, 4, "it's through") - 0.35
    any_, tile, cr = cue(B, 5, 'come down anywhere') - 0.4, cue(B, 5, 'a square above') - 0.2, cue(B, 5, 'Crumple it') - 0.1
    sh, no = cue(B, 5, 'its shadow') - 0.1, cue(B, 5, 'No sheet') - 0.1
    al = at(t, t0, 0.8) * (1 - at(t, t6 - 0.1, 0.7))
    frame(ax, V, al)
    # the sheet's place along its walk
    top = 26.0
    s = GAP_S if t < cr else min(top, GAP_S + (t - cr) / max(0.1, no - 0.1 - cr) * (top - GAP_S))
    if t > no:
        s = top * (1 - ease((t - no) / 1.2))
    Q, n, F = sheet_at(s)
    lit = np.zeros((L, L))
    if t > any_:                                                 # the tiles the line has been over, then all of them
        for i in range(L):
            for j in range(L):
                lit[i, j] = 0.85 * at(t, tile + 0.10 * math.hypot(i - 3, j - 3), 0.4)
    floor(ax, V, al, lit)
    on = at(t, tall, 0.7)
    hole, through = torn()
    gap = at(t, tgap, 0.4) * (1 - at(t, B.s(5) - 0.1, 0.5))
    line, spark, xy = None, 0.0, (3.5, 3.5)
    if t < tf + 0.4:                                             # one square in the way, and it notices
        one = at(t, cue(B, 4, 'Only if some') - 0.1, 0.5) * (1 - at(t, tf - 0.1, 0.4))
        V.quads([square_of(2, 3, 3, 4)], SHEET, 0.95 * al * one)
        hit1 = one * at(t, cue(B, 4, 'notices it') - 0.1, 0.3)
        if hit1 > 0.02:
            p = V(np.array([3.5, 3.5, 4.0]))
            for r in range(3):
                w_ = (1.4 * t + r / 3) % 1
                ax.add_patch(mp.Ellipse((p[0], p[1]), 2.2 * w_, 1.0 * w_, fc='none', ec=WHITE, lw=2.6, alpha=0.85 * hit1 * al * (1 - w_), zorder=8))
            glowdot(ax, p[0], p[1], WHITE, hit1 * al, ms=12, zorder=8)
    if t < tw + 0.2:                                             # a few squares notice; the line goes round them
        beat_ = max(0.55, (tw - ts) / 4)
        k = 0 if t < ts else min(4, int((t - ts) / beat_))
        u = 0.0 if t < ts else ease(((t - ts) - k * beat_) / (0.55 * beat_))
        a0 = at(t, tf, 0.5) * (1 - at(t, tw - 0.1, 0.5)) * al
        V.quads(scatter(k), SHEET, 0.9 * a0 * (1 - u))
        if u > 0:
            V.quads(scatter(k + 1), SHEET, 0.9 * a0 * u)
        w0 = straight(3.5, 3.5) if t < tf else slip(k)
        line = w0 + (slip(k + 1) - w0) * u
        if t < ts:
            line = straight(3.5, 3.5) + (slip(0) - straight(3.5, 3.5)) * at(t, tf + 0.1, 0.6)
    elif t < B.s(5) - 0.1 or t < any_:
        back = at(t, tw + 0.2, 0.5)
        p0 = slip(min(5, 5))
        line = p0 + (straight(3.5, 3.5) - p0) * back
        go = at(t, tgap + 0.25, max(0.5, thr - tgap)) * (1 - at(t, B.s(5) - 0.1, 0.5))
        line = line + (through - line) * go
        spark = on * (1 - at(t, tgap + 0.1, 0.25)) + at(t, B.s(5) + 0.3, 0.3)
    else:                                                        # it comes down over one tile after another
        q = (t - any_) / 0.75
        k = int(q)
        a, b = np.array(ROAM[k % len(ROAM)]), np.array(ROAM[(k + 1) % len(ROAM)])
        p = a + (b - a) * ease((q - k) / 0.6)
        xy, line, spark = tuple(p), straight(*p), 1.0
    if on > 0:
        keep = [m for m in range(len(Q))]
        a = np.full(len(Q), 0.93 * al)
        if s == GAP_S:
            H_ = {tuple(square_of(*h).mean(0)) for h in hole}
            a = np.array([al * 0.93 * ((1 - gap) if tuple(q_.mean(0)) in H_ else 1.0) for q_ in Q])
            r = np.hypot(*(Q.mean(1)[:, :2] - 3.5).T)
            a *= np.array([ease((t - tall - 0.11 * x) / 0.4) for x in r])
        V.quads(Q[keep], SHEET, a)
    roam = 1 - 0.0 * at(t, no, 0.5)
    V.line(line, FLUX, al * roam, lw=5)
    V.draw(ax)
    if spark > 0.02:
        sparks(ax, V, F, *xy, spark * al, t)
    if gap > 0.02:                                               # the rim of the gap
        r = V(np.array([(3, 0, 3), (5, 0, 3), (5, 2, 3), (3, 2, 3), (3, 0, 3)], float))
        glow(ax, r[:, 0], r[:, 1], RED, al * gap, lw=3, r=2, zorder=7)
    # a bead that falls along the line, as far as it can
    if t < tall or (gap > 0.5 and t > thr - 0.2):
        u = (0.62 * (t - t0)) % 1 if t < tall else min(1.0, (t - thr + 0.2) / 1.2)
        p = V(line[int(u * (len(line) - 1))])
        glowdot(ax, p[0], p[1], WHITE, al * at(t, t0 + 0.6, 0.4) * (1 - at(t, tall - 0.3, 0.3) if t < tall else 1), ms=10, zorder=8)
    elif spark > 0.5:
        c = crossings(F, *xy)
        u = ((t - t0) / 0.9) % 1
        p = V(np.array([*xy, lerp(H + 0.4, c[-1], u * u)]))
        glowdot(ax, p[0], p[1], WHITE, al, ms=9, zorder=8)
    k = at(t, tile + 0.3, 0.5) * al
    label(ax, 2.05, 1.75, f'floor: {L * L}', k, color=mix(SHEET, WHITE, 0.25), size=28)
    label(ax, 2.05, 6.2, f'sheet: {n if t > cr else int(D()["n"][GAP_S])}', k, color=SHEET, size=28)
    label(ax, 15.4, 1.1, 'drawn one dimension down', at(t, t0 + 1.0) * al, color=GREY, size=22, ha='right')
    label(ax, 15.4, 8.2, 'far more squares drawn than notice', at(t, tf + 0.4) * (1 - at(t, tw + 0.2, 0.5)) * al, color=GREY, size=22, ha='right')


# --------------------------------------------------------------------------------------- acts 6 and 7: the price and the choice

LG = math.log10
STRONG, WEAK = 0.02, 576 * 0.75                                 # 576 times the share that notices
CX0, CX1, CY0, CSC, NMAX = 8.7, 15.0, 4.75, 3.0 / 320, 110


def chart(ax, a, t, r, side_, show, tag):
    """The bounds, in powers of ten, against the number of squares n: choices L^2 576^(n - 1), price (r / 576)^n, and their product."""
    if a <= 0:
        return
    X = lambda n: CX0 + (CX1 - CX0) * n / NMAX
    Y = lambda v: CY0 + CSC * v
    ax.plot([X(0), X(NMAX)], [Y(0)] * 2, color=GREY, lw=1.8, alpha=a, zorder=2)
    n0 = side_ ** 2
    ax.add_patch(mp.Rectangle((X(0), 1.6), X(n0) - X(0), 6.2, fc='#141a27', ec='none', alpha=0.9 * a * show[0], zorder=1))
    ax.plot([X(n0)] * 2, [1.6, 7.8], color=SHEET, lw=2.2, ls=(0, (4, 4)), alpha=a * show[0], zorder=2)
    n = np.linspace(n0, NMAX, 90)
    ch, pr = 2 * LG(max(2.0, side_)) + (n - 1) * LG(576), n * LG(r / 576)
    for v, c, w, s, word, up in ((ch, GOLD, 4, show[1], 'choices, at most', 1), (pr, TEAL, 4, show[2], 'price', -1), (ch + pr, mix(WHITE, RED, tag), 5.5, show[3], 'all together', 1)):
        if s <= 0:
            continue
        m = (Y(v) > 1.65) & (Y(v) < 7.75)
        if m.sum() < 2:
            continue
        x, y = partial(X(n[m]), Y(v[m]), s)
        glow(ax, x, y, c, a, lw=w, r=2, zorder=4)
        room = 1.0
        if word == 'all together':                               # when the two lines close up, one word is enough
            room = min(1.0, max(0.0, (Y(ch[-1]) - Y((ch + pr)[-1]) - 1.6) / 0.8))
        q = 0.62 * m.sum()
        k = int(np.nonzero(m)[0][0] + q)
        sl = math.degrees(math.atan2(Y(v[k]) - Y(v[k - 1]), X(n[k]) - X(n[k - 1])))
        o = 0.36 * (up if not (word == 'price' and sl > -20) else -1)
        ax.text(X(n[k]) - o * math.sin(math.radians(sl)), Y(v[k]) + o * math.cos(math.radians(sl)), word, fontsize=25, color=c, alpha=min(1, a * s ** 4) * room, rotation=sl,
                rotation_mode='anchor', ha='center', va='center', zorder=7)
    label(ax, X(0) + 0.42, Y(0) + 0.27, 'one', a, color=GREY, size=22)
    if show[3] > 0.6:
        y = min(7.8, Y(ch[0] + pr[0]))
        glowdot(ax, X(n0), y, mix(WHITE, RED, tag), a, ms=14, zorder=6)
    label(ax, (CX0 + CX1) / 2, 1.18, 'squares in the sheet', a, color=GREY, size=22)
    ax.text(CX0 - 0.28, 4.7, 'weight, in powers of ten', fontsize=22, color=GREY, alpha=a, rotation=90, ha='center', va='center', zorder=7)
    arrow(ax, CX0 - 0.28, 6.85, CX0 - 0.28, 7.75, a, color=GREY, lw=2, head=14)
    return X, Y


def act_count(fig, t, B):
    t0 = B.s(6) - 0.3
    t8 = B.s(8) - 0.1
    if t < t0 or t > t8 + 0.8:
        return
    ax = cam(fig)
    al = at(t, t0 + 0.1, 0.7) * (1 - at(t, t8, 0.7))
    tc, tp, tb = cue(B, 6, 'But each extra') - 0.2, cue(B, 6, 'each has its price') - 0.2, cue(B, 6, 'When price') - 0.1
    tsum, tadd = cue(B, 6, 'all the sheets') - 0.1, cue(B, 6, 'weigh less') - 0.1
    tl, tq = cue(B, 7, 'So the line') - 0.1, cue(B, 7, 'the charges stay') - 0.1
    tpr, tw, tn = cue(B, 7, "that's proved") - 0.2, cue(B, 7, 'Hold them tighter') - 0.1, cue(B, 7, 'nearly all') - 0.1
    tcw, top = cue(B, 7, 'The count wins') - 0.1, cue(B, 7, 'That case') - 0.1
    small = 1 - at(t, tl - 0.4, 0.7)
    if small > 0:                                                # many sheets, each a real one
        mv = at(t, tc - 0.2, 1.0)
        for q in range(15):
            r_, c_ = divmod(q, 5)
            x, y = lerp(1.95 + 3.03 * c_, 1.35 + 1.50 * c_, mv), lerp(6.95 - 2.55 * r_, 6.5 - 1.95 * r_, mv)
            g = at(t, t0 + 0.2 + 0.07 * ((q * 7) % 15), 0.5) * al * small
            if q == 7:
                g = max(g, al * small)
            if g <= 0:
                continue
            s = 0.0 if q == 7 else 1 + (q * 5) % 13 + 1.1 * max(0.0, t - t0 - 0.5)
            V = View(0.58, 0.55, x, y, lerp(0.30, 0.150, mv), (L / 2, L / 2, 3))
            V.quads(sheet_at(min(s, 59.9))[0], SHEET, 0.95 * g, lw=0.35)
            V.draw(ax)
    else:                                                        # the box again: few squares notice, then nearly all
        V = View(0.58 + 0.07 * math.sin(0.5 * t), 0.40, 4.3, 4.75, 0.56, (L / 2, L / 2, H / 2))
        g = al * at(t, tl + 0.2, 0.6)
        frame(ax, V, g)
        floor(ax, V, g)
        p = lerp(0.085, WEAK / 576, ease((t - tw - 0.2) / 3.4))
        U, Qa = crowd()
        m = U < p
        V.quads(Qa[m], mix(SHEET, RED, 0.55 * at(t, tn, 1.0)), 0.88 * g * np.clip((p - U[m]) / 0.03, 0, 1))
        k = at(t, tw, 0.8)
        way = lane()
        V.line(way + (straight(3.5, 3.5) - way) * k, FLUX, g, lw=4.5)
        V.draw(ax)
        if k < 0.3:
            u = (0.55 * (t - tl)) % 1
            q = V(way[int(u * (len(way) - 1))])
            glowdot(ax, q[0], q[1], WHITE, g * (1 - 3 * k), ms=9, r=2)
    sd = 4.0 + sum(at(t, tadd + 0.2 + 0.55 * q, 0.35) for q in range(3)) - 2.0 * at(t, tl - 0.3, 0.8)
    r = math.exp(lerp(math.log(STRONG), math.log(WEAK), ease((t - tw - 0.2) / 3.4)))
    show = (at(t, tc + 0.5, 0.6), at(t, tc + 0.6, 0.9), at(t, tp, 0.9), at(t, tb, 0.8))
    red = min(1.0, max(0.0, math.log(r) / 0.8))                  # red as soon as the count wins
    chart(ax, al * at(t, tc + 0.2, 0.7), t, r, sd, show, red)
    if t > tc + 0.4:                                             # the floor: no sheet is to the left of it
        a = al * at(t, tc + 0.6, 0.4) * (1 - at(t, tl - 0.4, 0.4))
        k = int(round(sd))
        X = CX0 + (CX1 - CX0) * sd * sd / NMAX
        for i in range(k):
            for j in range(k):
                ax.add_patch(mp.Rectangle((X - 0.045 * k + 0.09 * i, 7.88 + 0.09 * j), 0.074, 0.074, fc=SHEET, ec='none', alpha=0.95 * a, zorder=8))
    label(ax, 12.0, 8.25, 'proved', al * at(t, tpr, 0.4) * (1 - at(t, tw, 0.4)), color=GREEN, size=34)
    label(ax, 12.0, 8.25, 'open', al * at(t, top, 0.4), color=RED, size=34)
    label(ax, 4.3, 8.25, 'strong coupling', al * at(t, tl + 0.3) * (1 - at(t, tw, 0.4)), color=GREY, size=26)
    label(ax, 4.3, 8.25, 'weak coupling', al * at(t, tw + 0.5), color=GREY, size=26)
    label(ax, 4.3, 1.18, 'far more squares drawn than notice', al * at(t, tl + 0.5) * (1 - at(t, tw + 0.4, 0.5)), color=GREY, size=22)


@lru_cache(maxsize=1)
def crowd(seed=33):
    g = np.random.default_rng(seed)
    f = [(ax, i, j, k) for ax in range(3) for i in range(L) for j in range(L) for k in range(H) if (i, j, k)[ax] > 0]
    U = g.random(len(f))
    return U, np.array([square_of(*x) for x in f])


@lru_cache(maxsize=1)
def lane(seed=33):
    """The line's way past the squares of `crowd` that notice at the start."""
    g = np.random.default_rng(seed)
    f = [(ax, i, j, k) for ax in range(3) for i in range(L) for j in range(L) for k in range(H) if (i, j, k)[ax] > 0]
    U = g.random(len(f))
    w = way_down({x for x, u in zip(f, U) if u < 0.085}, 3, 3)
    P = np.array([centre(c) for c in w])
    P = np.vstack([P[:1] + [0, 0, 0.9], P, P[-1:] - [0, 0, 0.9]])
    return even_out(soft(P, 3))


# --------------------------------------------------------------------------------------------------- act 8: the sheet's hole

def act_hole(fig, t, B):
    t0, t9 = B.s(8) - 0.1, B.s(9) - 0.1
    if t < t0 or t > t9 + 0.7:
        return
    ax = cam(fig)
    al = at(t, t0 + 0.2, 0.7) * (1 - at(t, t9 - 0.1, 0.7))
    tw, th, td, tr = cue(B, 8, 'and with it') - 0.1, cue(B, 8, 'half the sum') - 0.1, cue(B, 8, 'half the difference') - 0.1, cue(B, 8, 'two horizons') - 0.1
    ts, tm, tc = cue(B, 8, 'What the sheets') - 0.1, cue(B, 8, 'twice') - 0.1, cue(B, 8, 'If the inner') + 0.3
    sd = 2.0 + 0.55 * at(t, t0 + 1.5, 1.0) * 0 + sum(at(t, tc + 0.45 * q, 0.4) for q in range(4))
    q = 0.8 ** (sd * sd)                                         # inner over outer horizon, the bound of seam_hole_le
    Z = 6.0                                                      # the weight without the line, on the page
    W = Z * (1 - q) / (1 + q)
    x0, ya, yb, h = 0.95, 6.3, 4.9, 0.62
    ax.add_patch(mp.Rectangle((x0, ya), Z * at(t, t0 + 0.4, 0.8), h, fc=WHITE, ec='none', alpha=0.85 * al))
    ax.add_patch(mp.Rectangle((x0, yb), W * at(t, tw, 0.8), h, fc='#8fa3c8', ec='none', alpha=0.9 * al))
    label(ax, x0, ya + 1.0, 'without the line', al * at(t, t0 + 0.4), color=WHITE, size=24, ha='left')
    label(ax, x0, yb - 0.38, 'with the line', al * at(t, tw), color='#8fa3c8', size=24, ha='left')
    g = at(t, td, 0.5) * al                                      # the difference, in two halves
    rp_, rm_ = (Z + W) / 2, (Z - W) / 2
    for k in range(2):
        ax.add_patch(mp.Rectangle((x0 + W + k * rm_, yb), max(0.0, rm_ - 0.03), h, fc=BLUE, ec='none', alpha=(0.85 if k == 0 or t > ts else 0.45) * g))
    s = at(t, th, 0.5) * al
    y2 = 2.6
    ax.add_patch(mp.Rectangle((x0, y2), rp_ * at(t, th, 0.7), h, fc=GOLD, ec='none', alpha=0.9 * s))
    ax.add_patch(mp.Rectangle((x0, y2 - 0.85), rm_, h, fc=BLUE, ec='none', alpha=0.9 * at(t, td + 0.3, 0.5) * al))
    label(ax, x0 + rp_ + 0.2, y2 + h / 2, 'half the sum', at(t, th + 0.4, 0.4) * al * (1 - at(t, ts, 0.4)), color=GOLD, size=24, ha='left')
    label(ax, x0 + rm_ + 0.2, y2 - 0.85 + h / 2, 'half the difference', at(t, td + 0.3, 0.5) * al * (1 - at(t, ts, 0.4)), color=BLUE, size=24, ha='left')
    # the box on the scales, then the hole with those two radii
    cx, cy, sc = 11.4, 4.45, 0.46
    bx = al * at(t, t0 + 0.3, 0.6) * (1 - at(t, th - 0.2, 0.7))
    if bx > 0:
        V = View(0.58 + 0.10 * (t - t0), 0.40, cx, cy, 0.52, (L / 2, L / 2, H / 2))
        frame(ax, V, 1.4 * bx)
        floor(ax, V, bx)
        g_ = at(t, tw, 0.5)
        if g_ > 0:
            P_ = straight(3.5, 3.5)
            V.line(P_[int((1 - g_) * 130):], FLUX, bx * g_, lw=4.5)
        V.draw(ax)
    label(ax, 14.6, 8.2, 'two colours', al * at(t, t0 + 0.3), color=GREY, size=22)
    o = at(t, tr - 0.2, 0.8)
    if o > 0:
        c = np.linspace(0, 2 * math.pi, 200)
        spin = 2 * math.sqrt(rp_ * rm_) / (rp_ + rm_)
        ax.add_patch(mp.Circle((cx, cy), sc * rp_ * o, fc='#07090e', ec='none', alpha=al, zorder=3))
        glow(ax, cx + sc * rp_ * o * np.cos(c), cy + sc * rp_ * o * np.sin(c), GOLD, al * o, lw=4, zorder=4)
        rb = sc * rm_ * at(t, tr + 0.1, 0.8)
        ax.add_patch(mp.Circle((cx, cy), rb, fc=BLUE, ec='none', alpha=0.30 * al, zorder=4))
        glow(ax, cx + rb * np.cos(c), cy + rb * np.sin(c), BLUE, al * o, lw=4, zorder=5)
        for k in range(9):                                       # dust carried round, slower as the spin goes
            a0 = 2.4 * k + 0.9 * spin * t
            r = sc * (rp_ + 0.55 + 0.42 * (k % 3))
            u = np.linspace(a0 - 0.75 * spin - 0.05, a0, 20)
            grad_line(ax, cx + r * np.cos(u), cy + r * np.sin(u), [(1, 1, 1, 0.75 * al * o * z) for z in np.linspace(0, 1, 19)], lw=2.6, zorder=4)
    label(ax, x0 + W + rm_, yb + h + 0.34, 'noticed: at most this much', at(t, ts, 0.5) * al * (1 - at(t, tc + 0.3, 0.4)), color=BLUE, size=24)
    label(ax, x0 + rm_ + 0.2, y2 - 0.85 + h / 2, "the spin's share, at most", at(t, tm, 0.5) * al * (1 - at(t, tc + 0.5, 0.4)), color=BLUE, size=24, ha='left')
    label(ax, x0, y2 - 0.85 + h / 2, 'almost no spin left', at(t, tc + 1.3, 0.5) * al, color=BLUE, size=24, ha='left')
    a = at(t, tc - 0.2, 0.5) * al                                # the floor grows
    k = int(round(sd))
    for i in range(k):
        for j in range(k):
            ax.add_patch(mp.Rectangle((15.35 + 0.14 * i - 0.14 * k, 1.35 + 0.14 * j), 0.12, 0.12, fc=SHEET, ec='none', alpha=0.95 * a))
    label(ax, 15.35, 1.08, 'floor', a, color=SHEET, size=22, ha='right')


# ---------------------------------------------------------------------------------------- acts 9 and 10: four boxes, the cube

FOUR = [(1, 0, 1, 0), (1, 1, 1, 0), (1, 1, 2, 0), (1, 1, 0, 0)]
WORD = (1, 1, 0, 0, 0, 0, 1, 1)                                 # two opposite sides of the cube: every face is even


def act_four(fig, t, B):
    t0, te = B.s(9) - 0.1, B.s(10) - 0.15
    if t < t0 or t > te + 0.05:
        return
    ax = cam(fig)
    al = at(t, t0 + 0.1, 0.7)
    tb, ta, tn = cue(B, 9, 'four boxes') - 0.2, cue(B, 9, 'each with a') - 0.1, cue(B, 9, 'or the picture') - 0.1
    gather = at(t, te - 1.0, 0.95)
    side_ = lerp(1.9, 3.1, gather)
    c = np.array([8.0, 4.4])
    face = np.array([(-1, -1), (1, -1), (1, 1), (-1, 1)]) * side_ / 2
    d = [np.array(v) for v in ((3.0, 1.55), (-3.0, 1.55), (-3.0, -1.55), (3.0, -1.55))]
    k = 0 if t < ta else 2 if t < tn else 1 if t < tn + 1.3 else 3
    f = FOUR[k]
    ok = sum(f) % 2 == 0
    sw = at(t, {0: tb + 0.6, 2: ta, 1: tn, 3: tn + 1.3}[k], 0.35)
    col = GREEN if ok else RED
    out = 1 - gather
    for m in range(4):
        o = (at(t, t0 + 0.5, 0.7) if m % 2 == 0 else at(t, tb + 0.05 * m, 0.7)) * out      # two boxes meet at a square; with a fourth direction, four
        if o <= 0:
            continue
        far = face + d[m] * o
        for i in range(4):
            j = (i + 1) % 4
            q = np.array([face[i], face[j], far[j], far[i]]) + c
            ax.add_patch(mp.Polygon(q, closed=True, fc='#4a5f8a', ec='none', alpha=0.13 * al * out, zorder=2))
            ax.plot(*q[[0, 3]].T, color=WHITE, lw=1.8, alpha=0.75 * al * out, zorder=3)
            ax.plot(*q[[2, 3]].T, color=WHITE, lw=1.8, alpha=0.75 * al * out, zorder=3)
        for w in range(f[m]):                                    # units of flux on this box, running into the shared square
            e = (w - (f[m] - 1) / 2) * 0.5 * np.array([-d[m][1], d[m][0]]) / np.hypot(*d[m])
            p0, p1 = c + e + d[m] * 0.97 * o, c + e + d[m] * 0.12
            glow(ax, [p0[0], p1[0]], [p0[1], p1[1]], FLUX, al * sw * out, lw=4.5, r=2, zorder=5)
            u = (1.1 * t + 0.37 * w + 0.2 * m) % 1
            glowdot(ax, *(p0 + (p1 - p0) * u), WHITE, al * sw * out, ms=8, r=2, zorder=6)
        n = c + d[m] + np.array([1.4 * np.sign(d[m][0]), 0])
        g = c + face[[2, 3, 0, 1][m]]                            # its number goes to a corner of the square
        p = n + (g - n) * gather
        if t > ta - 0.1:
            label(ax, p[0], p[1], str(f[m]), al * at(t, ta, 0.4) * out, color=FLUX, size=34)
    sq = np.vstack([face, face[:1]]) + c
    ax.add_patch(mp.Polygon(face + c, closed=True, fc=YELLOW if t < ta else col, ec='none', alpha=(0.40 if t < ta else 0.45) * al * out, zorder=4))
    ax.plot(sq[:, 0], sq[:, 1], color=WHITE, lw=3.2, alpha=al * 0.9, zorder=4.2)
    if gather > 0:                                               # the four corners, as the cube will have them
        for x, y in face + c:
            ax.plot([x], [y], 'o', ms=15, mfc=BG, mec=GREY, mew=2.4, alpha=gather * al, zorder=5)
    label(ax, 8.0, 1.05, 'even: it can count' if ok else 'odd: it counts for nothing', al * at(t, cue(B, 9, 'Together they'), 0.4) * sw * out, color=col, size=28)
    label(ax, 13.6, 1.05, 'four dimensions, drawn flat', al * at(t, tb + 0.6) * out, color=GREY, size=22)
    label(ax, 14.6, 8.2, 'two colours', al * out, color=GREY, size=22)


def act_cube(fig, t, B):
    te = B.s(10) - 0.15
    if t < te:
        return
    ax = cam(fig)
    tb, tf, ts = cue(B, 10, 'Put a bit') - 0.05, cue(B, 10, 'ask every') - 0.1, cue(B, 10, 'and see') + 0.55
    o = ease((t - te) / 1.3)
    if t > ts + 0.55:
        J.cube(ax)
        return
    k = [ease((t - tb - 0.09 * q) / 0.25) for q in range(8)]
    off = at(t, ts, 0.5)
    q = J.cube(ax, yaw=0.62 * o, pitch=0.42 * o)
    for i in np.argsort(q[:, 2]):
        if WORD[i] and k[i] > 0:
            ax.plot([q[i, 0]], [q[i, 1]], 'o', ms=(15 + 2.0 * q[i, 2]) * k[i], color=GOLD, alpha=1 - off, mec='none', zorder=5)
    FC = [(0, 1), (2, 1), (1, 1), (0, 0), (2, 0), (1, 0)]
    dt = max(0.22, (ts - tf) / 6.5)
    for m, (ax_, v) in enumerate(FC):                            # each face in turn: an even number of its corners is filled
        a = bump(t, tf + m * dt, 1.35 * dt)
        if a > 0.02:
            i = [x for x in range(8) if J.CUBE[x, ax_] == 2 * v - 1]
            i = [i[0], i[1], i[3], i[2]]
            assert sum(WORD[x] for x in i) % 2 == 0
            ax.add_patch(mp.Polygon(q[i, :2], closed=True, fc=GREEN, ec='none', alpha=0.42 * a, zorder=2.5))


def draw(fig, t, B):
    if t < B.s(1) + 0.55:
        act_ramp(fig, t, B) if t < B.s(1) - 0.25 else None
    act_fold(fig, t, B)
    act_grid(fig, t, B)
    act_loop(fig, t, B)
    act_sheet(fig, t, B)
    act_count(fig, t, B)
    act_hole(fig, t, B)
    act_four(fig, t, B)
    act_cube(fig, t, B)
    ax = cam(fig, zorder=5)
    heading(ax, 'Gluing flux', at(t, 0.9, 0.6) * (1 - at(t, B.s(1) + 0.5, 0.6)))
