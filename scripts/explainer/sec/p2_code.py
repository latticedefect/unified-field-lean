"""A code is a stencil: throw points of a grid away by a rule, and the ones that stay have more room.

One idea carries the section. Keep only the grid points whose coordinates pass a parity rule; the survivors are further apart, so
the balls on them can grow. What is lost (fewer balls) against what is won (bigger balls) is a tie in the plane, a win in space, and
a bigger win the higher the dimension and the better the rule. The gauge on the right measures exactly that, in every scene. The
rule for eight dimensions is seen on a cube (every face even), the one for twenty-four fails in one place (two steps along an axis),
and one step at the prime two mends it. The viewer should leave knowing why a code makes a dense lattice, and what "a step" does.

Claims:
- plane: the even-sum points are half of the grid, sqrt 2 further apart: half the balls, twice the area each -> computed here, classical
- space: the even-sum points are the cannonball (face-centred cubic) stacking; ball volume times 2 sqrt 2 = 2.83 -> computed, classical
- the sign table of one bit, doubled three times, and its rows (with their opposites) as the extended Hamming code
  -> Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean: code_eq_tpow, code_rows, code_succ
- E8 = the integer vectors on the corners of a cube whose six faces have even sums
  -> Vendor/Whole/Dec24/InversionPath/FourCorners.lean:274 e8_cube_faces
- a passing pattern of odd corners has at least four (one odd corner spoils three faces, two spoil two) -> the 16 words counted here;
  weight 4: CodeDescent.lean RMc_minWeight, lam_norm_ge
- 240 shortest vectors survive (of the 1136 grid vectors of that length and the 576 shorter ones) -> CodeDescent.lean:1108
  units_tower; the 1712 grid vectors are listed and tested here; the picture is the projection to E8's Coxeter plane
- nothing in eight dimensions packs tighter -> Vendor/Whole/Dec24/PackingJoins/Viazovska.lean:61 spherePackingConstant_eight
- the Golay code has no pattern with fewer than eight odd places -> Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean golayLeech_wcount
- its lattice keeps exactly 48 short vectors, two steps along an axis -> LeechLattice.lean:772 constrA_golayLeech_roots; Dec14/CodeLadder/CodeLadder.lean:920 norm4_iff
- a sum divisible by four removes all 48 (their sum is 2 or -2) -> LeechLattice.lean:781 leechHalf_no_roots
- keep that half, add the points halfway along (-3, 1, ..., 1): that is the Leech lattice, a neighbour step at two
  -> Vendor/Whole/Dec24/PlaneJoins/LeechPlane.lean:115 leechQ_eq_neighbour; leechQ_min:199 (nothing short)
- 195408 vectors of the next length before, 196560 after (98256 kept, 98304 new) -> counted here from the 4096 code words;
  196560: LeechLattice.lean:1408 leechMin_ncard
- the balls then grow by sqrt 2, 4096 times the volume -> Vendor/Whole/Dec24/PackingJoins/NiemeierKissing.lean:120 niemeierPacking_density
- nothing in twenty-four dimensions packs tighter -> Vendor/Whole/Dec24/PackingJoins/LeechOptimal.lean:72 spherePackingConstant_twentyFour
- the gauge: fullness against the plain grid = (points kept) x (growth of the ball) -> computed: 1, 1.41, 16, 4096, 16777216
- in the twenty-four dimensional picture the distance from the centre is the true length; the direction is a flat projection, and the
  crowded rings are samples -> schematic drawing, said on screen
Changed from the last cut: the code was a list of facts beside a matrix; now it is the rule that picks the points. The Golay code
was shown as if it gave the Leech lattice by itself: its lattice still has 48 short vectors, and the step at two is what removes them.
"""
import itertools
from matplotlib.collections import EllipseCollection
from engine import beat
from kit import *

TITLE = 'A code is a stencil'
BEATS = [
    ("How do you pack tightly in a space nobody can picture? Start with a grid, a ball on every point, and cut a stencil: keep a point "
     "only if its coordinates add up to an even number.", 0.3),
    ("The ones that stay have more room, so they grow. In the plane it's a tie: half as many balls, each twice the size.", 0.4),
    ("In space, the same rule wins. Half of them go, the rest nearly triple in volume, and there's the grocer's pile of oranges.", 1.0),
    ("Higher up you need a finer stencil, and it grows out of one bit. A little table of signs, doubled, and doubled again. "
     "Every row after the first paints half the corners of a cube.", 0.3),
    ("So here's the rule in eight dimensions. Write the coordinates on the corners of a cube, and every face must add up to an even "
     "number. One odd corner spoils three faces. It takes four to pass.", 0.3),
    ("So whatever passes is far apart. Here are the shortest points of that grid, and here is what gets through: E eight, the tightest "
     "packing there is in eight dimensions.", 1.2),
    ("In twenty-four, there's a longer stencil, the Golay code, and its patterns have at least eight odd places. But it has a blind "
     "spot. Two steps along one axis: nothing is odd, so it passes. Forty-eight short arrows are left.", 0.2),
    ("One more step, at the prime two. Make the coordinates add up to a multiple of four, and all forty-eight go at once. "
     "Then new points move in, halfway between the old.", 0.8),
    ("Nothing short is left, so the balls grow again. That's the Leech lattice, the tightest packing in twenty-four dimensions.", 0.8),
    ("Throw out half, bring in half, at one prime. Remember that move. And next, the proofs take this box of signs and give it legs.",
     0.3),
]

GOLAY = """100000100111001000010100 010000100001011100011000 001000100100010000011110 000100100010000100011101
000010100110001100001010 000000001111000000001111 000000000101010101010101 000001100011010100000110 000000000000111100001111
000000000011001100110011 000000110101011000000011 000000000110011010011001"""          # golayLeech, LeechLattice.lean:355


def cue(B, i, frag):
    """The moment (seconds) the voice reaches `frag` in beat i, by its place in the sentence."""
    text, pause, said = beat(BEATS[i])
    k = said.index(frag)
    return B.s(i) + (B.e(i) - B.s(i) - 0.45 - pause) * k / len(said)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


# ------------------------------------------------------------------------------------------------------------------- the data

def golay_words():
    G = np.array([[int(c) for c in w] for w in GOLAY.split()])
    M = np.array(list(itertools.product((0, 1), repeat=12)))
    return M @ G % 2


def e8_data():
    """Every grid vector y of Z^8 with y.y <= 4, whether it passes the six faces of the cube, and its shadow in E8's Coxeter plane."""
    V = np.array([v for v in itertools.product((-2, -1, 0, 1, 2), repeat=8) if 0 < sum(c * c for c in v) <= 4])
    bits = np.array([[x >> k & 1 for k in range(3)] for x in range(8)])
    ok = np.ones(len(V), bool)
    for k in range(3):
        for b in (0, 1):
            ok &= V[:, bits[:, k] == b].sum(1) % 2 == 0
    R = V[ok].astype(float)
    assert len(R) == 240 and (R ** 2).sum(1).min() == 4
    f = R @ np.array([1.0, 2.13, 4.71, 9.37, 19.1, 41.3, 83.7, 170.9])
    pos = R[f > 0]
    S = {tuple(v) for v in pos}
    dec = {tuple(a + b) for a in pos for b in pos}
    simple = np.array([v for v in pos if tuple(v) not in dec])
    assert len(simple) == 8 and len(S) == 120
    C = np.eye(8)
    for a in simple:
        C = C @ (np.eye(8) - 2 * np.outer(a, a) / (a @ a))
    w, U = np.linalg.eig(C)
    k = int(np.argmin(np.abs(np.angle(w) - 2 * math.pi / 30)))
    u1, u2 = np.real(U[:, k]), np.imag(U[:, k])
    u1 /= np.linalg.norm(u1)
    u2 -= (u2 @ u1) * u1
    u2 /= np.linalg.norm(u2)
    P = np.column_stack([V @ u1, V @ u2])
    I = np.nonzero(ok)[0]
    G = R @ R.T
    E = np.array([(I[i], I[j]) for i in range(240) for j in range(i) if G[i, j] == 2])
    return P, ok, (V ** 2).sum(1), E


def leech_data(n=1500, seed=5):
    """The step at two on the Golay code's lattice, on the two shortest shells: counts, and samples of the longer shell."""
    W = golay_words()
    wt = W.sum(1)
    assert sorted(set(wt)) == [0, 8, 12, 16, 24]
    oct_ = W[wt == 8]
    before = len(oct_) * 2 ** 8 + math.comb(24, 2) * 4
    kept = len(oct_) * 2 ** 7 + math.comb(24, 2) * 4
    new = len(W) * 24
    rng = np.random.default_rng(seed)
    ang = np.exp(1j * math.pi * np.arange(24) / 24)

    def signed(par):                       # an octad with signs: sum = 8 - 2 (number of minus signs)
        out = []
        while len(out) < n:
            o = oct_[rng.integers(len(oct_))]
            s = rng.choice((-1, 1), 24)
            y = o * s
            if (y.sum() % 4 == 0) == par:
                out.append(y)
        return np.array(out)

    keep, drop = signed(True), signed(False)
    halves = []
    while len(halves) < n:                 # half of an odd vector: 1/2 (+-1, ..., +-3, ...), the signs a code word
        w = W[rng.integers(len(W))]
        x = np.where(w == 1, -1, 1)
        i = rng.integers(24)
        x[i] *= -3
        assert x.sum() % 8 == 4 and x @ x == 32
        halves.append(x / 2)
    A = lambda Y: np.angle(np.asarray(Y) @ ang)
    ex = oct_[rng.integers(len(oct_), size=6)]
    return dict(counts=np.array([48, before, kept, new]), keep=A(keep), drop=A(drop), new=A(halves), octads=ex)


def prepare(work):
    p = data_path(work, 'p2_code.npz')
    if os.path.exists(p):
        return
    P, ok, N, E = e8_data()
    np.savez(p, P=P, ok=ok, N=N, E=E, **leech_data())


@lru_cache(maxsize=None)
def D():
    return dict(np.load(data_path(workdir(), 'p2_code.npz')))


# ---------------------------------------------------------------------------------------------------------------- the drawing

def balls(ax, P, r, cols, R, cx, cy, sc, zorder=3, layers=15):
    """Shaded balls at the points P (n x 3), drawn far to near."""
    P, r, cols = np.asarray(P, float), np.asarray(r, float), np.asarray(cols, float)
    m = r > 0.01
    P, r, cols = P[m], r[m], cols[m]
    if not len(P):
        return
    Q = P @ R.T
    o = np.argsort(Q[:, 2])
    Q, r, cols = Q[o], r[o] * sc, cols[o]
    u = np.linspace(0, 1, layers)
    size = np.concatenate([[1.0], (1 - u[1:]) ** 0.75 * 0.97 + 0.03])
    lum = 0.22 + 0.80 * u ** 0.8
    d = 2 * r[:, None] * size
    off = np.stack([cx + sc * Q[:, 0:1] - 0.30 * r[:, None] * u, cy + sc * Q[:, 1:2] + 0.38 * r[:, None] * u], axis=-1).reshape(-1, 2)
    c = np.clip(cols[:, None, :] * lum[None, :, None] + 0.35 * (u[None, :, None] ** 6), 0, 1).reshape(-1, 3)
    ax.add_collection(EllipseCollection(d.ravel(), d.ravel(), np.zeros(d.size), units='xy', offsets=off, offset_transform=ax.transData,
                                        facecolors=c, edgecolors='none', zorder=zorder))


def tilt(phi, beta):
    ca, sa, cb, sb = math.cos(phi), math.sin(phi), math.cos(beta), math.sin(beta)
    return np.array([[1, 0, 0], [0, cb, -sb], [0, sb, cb]]) @ np.array([[ca, -sa, 0], [sa, ca, 0], [0, 0, 1]])


def meter(ax, v, a, label, x=15.0, y0=1.35, y1=7.3):
    """How full space is against the plain grid, in doublings (0 to 24)."""
    if a <= 0:
        return
    ax.add_patch(mp.FancyBboxPatch((x - 0.62, y0 - 0.38), 1.24, y1 - y0 + 1.5, boxstyle='round,pad=0.05,rounding_size=0.15', fc=BG, ec='none',
                                   alpha=0.78 * a, zorder=8))
    ax.add_patch(mp.Rectangle((x - 0.13, y0), 0.26, y1 - y0, fc='#1b2130', ec='none', alpha=a, zorder=9))
    for k in range(0, 25, 4):
        y = y0 + (y1 - y0) * k / 24
        ax.plot([x - 0.23, x - 0.13], [y, y], color=DIM, lw=1.2, alpha=a, zorder=9)
    y = y0 + (y1 - y0) * v / 24
    ax.add_patch(mp.Rectangle((x - 0.13, y0), 0.26, max(0.03, y - y0), fc=GOLD, ec='none', alpha=a, zorder=9.5))
    ax.plot([x - 0.3, x + 0.3], [y, y], color=YELLOW, lw=2.5, alpha=a, zorder=9.6)
    ax.text(x, y1 + 0.88, 'how full,\nagainst the grid', color=GREY, fontsize=13, ha='center', va='center', alpha=a, zorder=10, linespacing=1.05)
    ax.text(x, y + 0.26, label, color=YELLOW, fontsize=17, ha='center', va='center', alpha=a, zorder=10)


def fmt(v):
    """The gauge's number, shown only when the gauge is at rest on one of the section's values."""
    if min(abs(v - w) for w in (0, 0.5, 4, 12, 24)) > 0.02:
        return ''
    m = 2 ** (round(2 * v) / 2)
    return '×1' if m < 1.02 else f'×{m:.1f}' if m < 9.5 else f'×{int(round(m)):,}'


def odd_hit(vals, face):
    return int(sum(vals[i] for i in face)) % 2 == 1


FACES = [[x for x in range(8) if (x >> k & 1) == b] for k in range(3) for b in (0, 1)]


def cube_xy(cx, cy, s, yaw, pitch, dims=3, u=1.0):
    """The corners of a point, edge, square or cube (the last direction opened by u)."""
    R = rot3(yaw, pitch)
    out = []
    for x in range(8):
        p = np.array([(2 * (x >> k & 1) - 1) if k < dims else 0 for k in range(3)], float)
        if dims <= 3 and dims > 0:
            k = dims - 1
            p[k] = (2 * (x >> k & 1) - 1) * u
        out.append(R @ p)
    Q = np.array(out)
    return np.column_stack([cx + s * Q[:, 0], cy + s * Q[:, 1], Q[:, 2]])


def cube(ax, X, dims, a, vals=None, faces=0.0, size=1.0, show_vals=0.0, u=1.0):
    """Edges, corners (blue and large when odd), and faces lit green (even sum) or red (odd sum)."""
    n = 2 ** dims
    if faces > 0 and vals is not None:
        for f in FACES:
            q = X[[f[0], f[1], f[3], f[2]], :2]
            bad = odd_hit(vals, f)
            ax.add_patch(mp.Polygon(q, closed=True, fc=RED if bad else GREEN, ec='none', alpha=(0.30 if bad else 0.12) * faces * a, zorder=2))
    for x in range(n):
        for k in range(dims):
            y = x ^ (1 << k)
            if x < y:
                ax.plot(X[[x, y], 0], X[[x, y], 1], color=WHITE, lw=2.0, alpha=a * (0.75 if k < dims - 1 else 0.75 * u), zorder=3)
    for x in range(n):
        o = vals is not None and int(vals[x]) % 2 != 0
        if o:
            glowdot(ax, X[x, 0], X[x, 1], BLUE, a, ms=20 * size, zorder=5)
        else:
            ax.plot([X[x, 0]], [X[x, 1]], 'o', color='#aab0bd', ms=9 * size, alpha=a, mec=BG, zorder=5)
        if show_vals > 0:
            d = X[x, :2] - X[:, :2].mean(0)
            d = d / (np.linalg.norm(d) + 1e-9) * 0.62
            ax.text(X[x, 0] + d[0], X[x, 1] + d[1], str(int(vals[x])).replace('-', '−'), color=BLUE if o else WHITE, fontsize=26, ha='center',
                    va='center', alpha=a * show_vals, zorder=6)


def sign_table(ax, n, u, x0, y0, size, a, row=None):
    """The sign table of n bits, its last doubling opened by u in [0, 1] (n = 1 is the bit itself)."""
    N = 2 ** (n - 1)
    H = np.array([[1]])
    for _ in range(n - 1):
        H = np.block([[H, H], [H, -H]])
    c = size / (N * (1 + u))
    fs = 30 * c * 0.8
    for by in (0, 1):
        for bx in (0, 1):
            if (bx or by) and u <= 0:
                continue
            for i in range(N):
                for j in range(N):
                    v = H[i, j] * (-1 if bx and by and u > 0.55 else 1)
                    if bx and by and 0.35 < u < 0.75:
                        k = abs(u - 0.55) / 0.2
                    else:
                        k = 1.0
                    x, y = x0 + (j + bx * N * u) * c, y0 - (i + by * N * u) * c
                    r = i + by * N
                    al = a * (1.0 if row is None or row == r else 0.32)
                    ax.add_patch(mp.Rectangle((x + 0.04 * c, y - c + 0.04 * c + (1 - k) * 0.46 * c), 0.92 * c, 0.92 * c * k, fc=GOLD if v > 0 else BLUE, ec='none',
                                              alpha=al, zorder=4 - bx - by))
                    if k > 0.8 and fs > 9:
                        ax.text(x + 0.5 * c, y - 0.52 * c, '+' if v > 0 else '−', color=BG, fontsize=fs, ha='center', va='center', alpha=al,
                                fontweight='bold', zorder=4.5 - bx - by)
    if row is not None:
        ax.add_patch(mp.Rectangle((x0, y0 - (row + 1) * c), size, c, fc='none', ec=WHITE, lw=2.2, alpha=a, zorder=6))
    return c


# ------------------------------------------------------------------------------------------------------------------ the scenes

def grid_scene(fig, t, B):
    """Beats 0 to 2: balls on the plane grid, the stencil, the swelling, then the same in space."""
    a = 1 - at(t, B.e(2) - 0.5, 0.5)
    if a <= 0:
        return
    t_keep, t_grow = cue(B, 0, 'keep a point'), cue(B, 1, 'so they grow') - 0.2
    t3 = B.s(2) - 0.8                                            # the balls are back and the pile stands before the voice says who goes
    t_cut, t_swell = cue(B, 2, 'Half of them') + 0.1, cue(B, 2, 'nearly triple') - 0.1
    R1 = 2 ** 0.5 / 2
    c0, cg, cd = rgb('#9fb0cc'), rgb(GOLD), rgb('#5d6880')
    if t < t3 + 0.9:                                             # the plane
        w = at(t, t3, 0.85)                                       # everything goes back, and the far balls leave
        i, j = np.meshgrid(np.arange(-10, 11), np.arange(-6, 7), indexing='ij')
        i, j = i.ravel(), j.ravel()
        even = (i + j) % 2 == 0
        d = np.hypot(i, j)
        show = np.array([ease((t - 0.15 - 0.09 * x) / 0.6) for x in d])
        cut = np.array([ease((t - t_keep - 0.4 - 0.10 * x) / 0.7) for x in d]) * (1 - w)
        grow = ease((t - t_grow) / 1.8) * (1 - w)
        far = np.where(np.abs(i) + np.abs(j) > 4, w, 0)
        r = np.where(even, 0.5 + (R1 - 0.5) * grow, 0.5 * (1 - cut)) * show * (1 - far)
        col = np.where(even[:, None], c0 + (cg - c0) * cut[:, None], c0 + (cd - c0) * cut[:, None])
        beta, z = -1.08 * ease((t - t3 - 0.2) / 1.9), 0.0
        P = np.column_stack([i, j, np.zeros(len(i))])
    if t >= t3 + 0.9:                                            # space: the same rule on a pile
        lim = 4
        P = np.array([(i, j, k) for k in range(5) for i in range(-lim, lim + 1) for j in range(-lim, lim + 1) if abs(i) + abs(j) + k <= lim], float)
        even = P.sum(1) % 2 == 0
        k = P[:, 2]
        rise = np.array([ease((t - t3 - 0.9 - 0.2 * q) / 0.6) for q in k])
        cut = np.array([ease((t - t_cut - 0.12 * (4 - q)) / 0.8) for q in k])
        grow = ease((t - t_swell) / 1.6)
        r = np.where(even, 0.5 + (R1 - 0.5) * grow, 0.5 * (1 - cut)) * np.where(k == 0, 1, rise)
        col = np.where(even[:, None], c0 + (cg - c0) * cut[:, None], c0 + (cd - c0) * cut[:, None])
        P[:, 2] = k + (1 - rise) * 1.6
        beta = -1.08 * ease((t - t3 - 0.2) / 1.9)
    phi = 0.80 * ease((t - t3 - 0.2) / 7.0) + 0.05 * max(0, t - t3 - 1.0)
    sc = lerp(0.92, 1.03, ease((t - t3 - 0.3) / 3.0))
    cy = lerp(4.3, 3.55, ease((t - t3 - 0.3) / 2.4))
    ax = cam(fig, 8, 4.5, 9)
    fade = rgb(BG)
    balls(ax, P, r, fade + (col - fade) * a, tilt(phi, beta), lerp(8, 7.4, ease((t - t3) / 2)), cy, sc)
    v = 0.5 * ease((t - t_swell) / 1.6)
    if t < t3 + 0.5:                                             # half the balls, each twice the area: down a half, back to even
        v = 0.0
    meter(ax, v, min(at(t, t_grow - 0.6), a), fmt(v))
    if t < t3 + 0.6:
        s = min(at(t, cue(B, 1, "it's a tie") - 0.2), 1 - at(t, t3, 0.5))
        note(ax, 7.4, 0.95, [('half as many', WHITE), ('  ×  ', GREY), ('twice the size', GOLD), ('  =  a tie', YELLOW)], s)
    s = at(t, t_swell + 1.2) * a
    note(ax, 7.4, 0.95, [('half as many', WHITE), ('  ×  ', GREY), ('2.8 times the size', GOLD), ('  =  a win', YELLOW)], s)
    ta = at(t, t_keep, 0.5) * (1 - at(t, B.s(1) + 0.6, 0.6))
    note(ax, 7.4, 0.95, [('keep it if  ', WHITE), ('$x+y$', GOLD), ('  is even', WHITE)], ta)


def note(ax, x, y, parts, a, size=26):
    """A line of coloured words on a dark plate."""
    if a <= 0:
        return
    n = sum(len(s.replace('$', '')) for s, _ in parts)
    ax.add_patch(mp.FancyBboxPatch((x - 0.092 * n - 0.2, y - 0.3), 0.184 * n + 0.4, 0.6, boxstyle='round,pad=0.08,rounding_size=0.2', fc=BG, ec='none',
                                   alpha=0.82 * a, zorder=6))
    fig = ax.figure
    rend = fig.canvas.get_renderer()
    inv = ax.transData.inverted()
    ws = []
    for s, _ in parts:
        tt = ax.text(0, 0, s, fontsize=size, alpha=0)
        bb = tt.get_window_extent(rend)
        lead = (len(s) - len(s.lstrip(' '))) + (len(s) - len(s.rstrip(' ')))
        ws.append(inv.transform((bb.x1, 0))[0] - inv.transform((bb.x0, 0))[0] + (0 if '$' in s else 0.0 * lead))
        tt.remove()
    X = x - sum(ws) / 2
    for (s, c), w in zip(parts, ws):
        ax.text(X, y, s, fontsize=size, color=c, alpha=min(1, a), ha='left', va='center', zorder=7)
        X += w


def bit_scene(fig, t, B):
    """Beat 3: the table of one bit doubles while the edge becomes a square and a cube; then the rows paint corners."""
    a = min(at(t, B.s(3) + 0.1, 0.6), 1 - at(t, B.e(3) - 0.35, 0.4))
    if a <= 0:
        return
    ax = cam(fig)
    t1, t2, t3, t4 = B.s(3) + 0.5, cue(B, 3, 'doubled,'), cue(B, 3, 'doubled again'), cue(B, 3, 'Every row')
    n, u = (1, ease((t - t1) / 1.1)) if t < t2 else (2, ease((t - t2) / 1.0)) if t < t3 else (3, ease((t - t3) / 1.1))
    row = None
    if t > t4:
        row = min(7, 1 + int((t - t4) / max(0.3, (B.e(3) - 0.5 - t4) / 7)))
    size = lerp(3.6, 5.4, ease((t - t2 + 0.2) / 2.6)) if n > 1 else 3.6
    x0, y0 = 4.0 - size / 2, 4.35 + size / 2
    sign_table(ax, n, u, x0, y0, size * (1 if n > 1 or u >= 1 else (1 + u) / 2), a, row)
    yaw, pitch = 0.45 + 0.10 * (t - B.s(3)), 0.38
    dims = n
    s = lerp(1.9, 1.75, ease((t - t2) / 3))
    flat = 1 - ease((t - t3) / 1.1) if n == 3 else 1.0
    X = cube_xy(11.4, 4.35, s, yaw * (1 - flat) + 0.0, pitch * (1 - flat), dims, u)
    vals = None
    if row is not None:
        vals = [bin(x & row).count('1') for x in range(8)]
    cube(ax, X, dims, a, vals=vals, u=u)
    if t < t2 + 0.3 and u > 0.5:
        al = a * (1 - at(t, t2, 0.3)) * at(t, t1 + 0.7, 0.4)
        ax.text(X[0, 0], X[0, 1] - 0.55, 'off', color=GREY, fontsize=26, ha='center', alpha=al)
        ax.text(X[1, 0], X[1, 1] - 0.55, 'on', color=GREY, fontsize=26, ha='center', alpha=al)
        ax.text(11.4, 5.5, 'one bit', color=WHITE, fontsize=30, ha='center', alpha=al)


TESTS = ([1, 1, 1, 1, 0, 0, 2, 0], [1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 1, 1, 0])


def cube_scene(fig, t, B):
    """Beat 4: eight coordinates on the corners of a cube; a face is red when its corners add up to an odd number."""
    a = min(at(t, B.s(4) - 0.1, 0.6), 1 - at(t, B.e(4) - 0.3, 0.4))
    if a <= 0:
        return
    ax = cam(fig)
    tn, tf = cue(B, 4, 'Write the') - 0.2, cue(B, 4, 'every face')
    t1, t2 = cue(B, 4, 'One odd corner') - 0.1, cue(B, 4, 'It takes four')
    k = 0 if t < t1 else 1 if t < t2 - 0.8 else 2 if t < t2 + 0.1 else 3
    tk = [B.s(4), t1, t2 - 0.8, t2 + 0.1][k]
    vals = TESTS[k]
    X = cube_xy(8.0, 4.75, 1.85, 0.60 + 0.13 * (t - B.s(4)), 0.40)
    lit = at(t, tf, 0.8) if k == 0 else at(t, tk + 0.25, 0.35)
    cube(ax, X, 3, a, vals=vals, faces=lit, show_vals=at(t, tn, 0.6))
    bad = sum(odd_hit(vals, f) for f in FACES)
    if lit > 0.3:
        col = RED if bad else GREEN
        s = {0: 'every face is even: it stays', 3: 'three faces are odd: out', 2: 'two faces are odd: out'}[bad]
        ax.text(8.0, 0.98, s, color=col, fontsize=28, ha='center', va='center', alpha=a * lit)


def e8_scene(fig, t, B):
    """Beat 5: the shortest vectors of the eight dimensional grid, in E8's Coxeter plane, and the ones the stencil keeps."""
    a = min(at(t, B.s(5) - 0.05, 0.6), 1 - at(t, B.e(5) - 0.5, 0.5))
    if a <= 0:
        return
    ax = cam(fig)
    d = D()
    P, ok, N, E = d['P'], d['ok'], d['N'], d['E']
    t0, t1, t2 = cue(B, 5, 'Here are the shortest'), cue(B, 5, 'here is what'), cue(B, 5, 'E eight')
    th = 0.045 * (t - B.s(5))
    Q = P @ np.array([[math.cos(th), math.sin(th)], [-math.sin(th), math.cos(th)]])
    sc = 3.75 / np.hypot(*P[ok].T).max()
    grow = ease((t - B.s(5) - 0.1) / 2.4)
    X = np.array([7.4, 4.35]) + sc * Q * grow
    out = ease((t - t1) / 1.3)
    f = 1 + 0.9 * out
    Xo = np.array([7.4, 4.35]) + (X[~ok] - np.array([7.4, 4.35])) * f
    if out < 1:
        ax.scatter(Xo[:, 0], Xo[:, 1], s=13, color=mix('#9fb0cc', RED, min(1, 3 * out)), alpha=0.62 * a * (1 - out), linewidths=0, zorder=3)
    e = ease((t - t1 - 0.8) / 2.0)
    if e > 0:
        ax.add_collection(LineCollection(X[E], colors=BLUE, linewidths=0.5, alpha=0.13 * e * a, zorder=2))
    rr = np.hypot(*P[ok].T)
    rk = np.searchsorted(np.unique(rr.round(4)), rr.round(4))
    cols = [mix('#fff3cf', GOLD, k / 5) for k in rk]
    ax.scatter(X[ok, 0], X[ok, 1], s=lerp(13, 62, out), color=[mix('#9fb0cc', c, out) for c in cols], alpha=a * lerp(0.62, 1, out), linewidths=0, zorder=4)
    s1 = min(at(t, t0, 0.5), 1 - at(t, t1 + 0.2, 0.5)) * a
    s2 = at(t, t1 + 1.2, 0.6) * a
    ax.text(0.7, 7.55, f'{len(P):,}', color='#c4cfe2', fontsize=34, alpha=s1)
    ax.text(0.7, 7.05, 'grid points within\ndistance two', color=GREY, fontsize=20, alpha=s1, va='top')
    ax.text(0.7, 7.55, f'{int(ok.sum())}', color=GOLD, fontsize=34, alpha=s2)
    ax.text(0.7, 7.05, 'get through', color=GREY, fontsize=20, alpha=s2, va='top')
    ax.text(0.7, 1.75, r'$E_8$', color=GOLD, fontsize=40, alpha=at(t, t2, 0.6) * a)
    ax.text(0.7, 1.25, 'its shadow in the plane', color=GREY, fontsize=18, alpha=at(t, t2, 0.6) * a, va='top')
    v = 0.5 + 3.5 * ease((t - t1 - 0.6) / 2.0)
    meter(ax, v, a, fmt(v))


CC, RS = (5.0, 4.35), 1.30          # centre and scale of the twenty-four dimensional picture


def ring(ax, th, r, col, a, s=5, z=3, wob=None):
    if a <= 0 or not len(th):
        return
    ax.scatter(CC[0] + r * np.cos(th), CC[1] + r * np.sin(th), s=s, color=col, alpha=min(1, a), linewidths=0, zorder=z)


def leech_scene(fig, t, B):
    """Beats 6 to 8: every grid axis is a spoke; distance from the centre is true length."""
    a = min(at(t, B.s(6) - 0.05, 0.6), 1 - at(t, B.s(9) + 0.2, 0.7))
    if a <= 0:
        return
    ax = cam(fig)
    d = D()
    n48, before, kept, new = [int(x) for x in d['counts']]
    r1, r2 = 2 * RS, 8 ** 0.5 * RS
    th48 = math.pi * np.arange(48) / 24
    tg, tb, tt = cue(B, 6, 'the Golay'), cue(B, 6, 'But it has'), cue(B, 6, 'Two steps')
    tf = cue(B, 6, 'Forty-eight')
    ts, tgo, tn = cue(B, 7, 'Make the'), cue(B, 7, 'and all forty'), cue(B, 7, 'Then new') + 0.1
    tG = cue(B, 8, 'so the balls')
    axes_in = at(t, B.s(6), 1.0)
    gone = ease((t - tgo - 0.2) / 1.0)
    come = ease((t - tn - 0.3) / 1.6)
    for k in range(48):                                         # the twenty-four axes, both ways
        ax.plot([CC[0], CC[0] + 4.05 * axes_in * math.cos(th48[k])], [CC[1], CC[1] + 4.05 * axes_in * math.sin(th48[k])], color='#28324a',
                lw=1.0, alpha=a * (1 - 0.65 * come), zorder=1)
    for r in (r1, r2):
        x = np.linspace(0, 2 * math.pi, 200)
        ax.plot(CC[0] + r * np.cos(x), CC[1] + r * np.sin(x), color='#33405e', lw=1.1, alpha=a * axes_in, zorder=1)
    jit = np.random.default_rng(1).normal(0, 0.035, (3, 1500))
    # the longer shell
    s_in = at(t, tf + 0.2, 1.2)
    ring(ax, d['keep'], r2 + jit[0], mix('#9fb0cc', GOLD, ease((t - ts) / 1.0)), 0.75 * a * s_in, s=9)
    ring(ax, d['drop'], (r2 + jit[1]) * (1 + 0.35 * gone), mix('#9fb0cc', RED, min(1, 2 * ease((t - ts) / 1.0))), 0.75 * a * s_in * (1 - gone), s=9)
    if come > 0:                                                # new points: halfway to an old one twice as far
        ring(ax, d['new'], (r2 + jit[2]) * (0.35 + 0.65 * come), BLUE, 0.85 * a * come, s=9)
        lines = [x for x in d['new'] if abs(math.sin(x)) < 0.42][:7]
        la = a * come * (1 - at(t, tn + 2.6, 0.8))
        for x in lines:
            c, s = math.cos(x), math.sin(x)
            ax.plot([CC[0], CC[0] + 2 * r2 * come * c], [CC[1], CC[1] + 2 * r2 * come * s], color=GOLD, lw=1.3, alpha=0.6 * la, zorder=2)
            glowdot(ax, CC[0] + 2 * r2 * c, CC[1] + 2 * r2 * s, GOLD, la, ms=9)
            glowdot(ax, CC[0] + r2 * c, CC[1] + r2 * s, BLUE, la, ms=11)
    # a word of the code: eight odd places
    if tg <= t < tb + 0.4:
        k = int((t - tg) / 0.75) % 6
        f = ((t - tg) / 0.75) % 1
        al = a * min(1, 4 * f, 4 * (1 - f)) * (1 - at(t, tb, 0.4))
        for m, j in enumerate(np.nonzero(d['octads'][k])[0]):
            j = j + 24 * ((m * 3 + k) % 2)                       # an odd place may be +1 or -1
            glow(ax, [CC[0], CC[0] + RS * math.cos(th48[j])], [CC[1], CC[1] + RS * math.sin(th48[j])], BLUE, al, lw=3)
            glowdot(ax, CC[0] + RS * math.cos(th48[j]), CC[1] + RS * math.sin(th48[j]), BLUE, al, ms=10)
        ax.text(9.75, 6.6, 'a pattern of the code:', color=GREY, fontsize=20, alpha=a * at(t, tg) * (1 - at(t, tb, 0.4)))
        ax.text(9.75, 6.1, 'eight odd places', color=BLUE, fontsize=24, alpha=a * at(t, tg) * (1 - at(t, tb, 0.4)))
    # the blind spot
    if t >= tt - 0.1:
        for k in range(48):
            j = (k * 5 + 2) % 48
            s = at(t, tt, 0.9) if k == 0 else at(t, tf - 0.3 + 0.03 * k, 0.35)
            s2 = s * (1 - gone)
            if s2 <= 0:
                continue
            c, si = math.cos(th48[j]), math.sin(th48[j])
            rr = r1 * s
            col = mix(WHITE, RED, 1 if t > tgo else 0.0)
            ax.plot([CC[0], CC[0] + rr * c], [CC[1], CC[1] + rr * si], color=col, lw=3.4 if k == 0 else 2.0, alpha=a * s2 * (1 if k == 0 else 0.75), zorder=4)
            glowdot(ax, CC[0] + rr * c, CC[1] + rr * si, col, a * s2, ms=12 if k == 0 else 9)
            if k in (0, 12, 24, 36):                             # a neighbour's ball: it stops the one in the middle
                ax.add_patch(mp.Circle((CC[0] + r1 * c, CC[1] + r1 * si), r1 / 2, fc='none', ec=GOLD, lw=1.8, alpha=0.7 * a * s2 * at(t, tf + 0.9, 0.5), zorder=4.5))
            if k == 0 and t < tf + 0.4:
                ax.plot([CC[0] + rr / 2 * c], [CC[1] + rr / 2 * si], 'o', color=BG, mec=WHITE, mew=2, ms=8, alpha=a * s2, zorder=6)
        s = at(t, tt, 0.5) * (1 - at(t, ts - 0.2, 0.4)) * a
        ax.text(9.75, 6.6, 'two steps along one axis:', color=GREY, fontsize=20, alpha=s)
        ax.text(9.75, 6.1, 'nothing is odd', color=WHITE, fontsize=24, alpha=s)
    # the balls: half the shortest distance
    g = ease((t - tG) / 1.8)
    r0 = lerp(r1 / 2, r2 / 2, g)
    sb = at(t, tf + 0.6, 0.8) * a
    if sb > 0:
        balls(ax, [(0, 0, 0)], [r0], [rgb(BG) + (rgb(GOLD) - rgb(BG)) * sb], np.eye(3), CC[0], CC[1], 1.0, zorder=5 if t > tgo + 0.8 else 2.5, layers=16)
    # counts
    lab = lambda y, s, c, al, f=24: ax.text(9.75, y, s, color=c, fontsize=f, alpha=max(0, min(1, al)) * a, va='center')
    c1 = at(t, tf + 0.6, 0.6)
    lab(3.75, 'short', GREY, c1, 20)
    lab(3.25, '48', WHITE, c1 * (1 - at(t, tgo + 0.2, 0.3)), 30)
    lab(3.25, '0', GOLD, at(t, tgo + 0.6, 0.4), 30)
    lab(2.45, 'next length', GREY, c1, 20)
    lab(1.95, f'{before:,}', '#c4cfe2', c1 * (1 - at(t, tgo + 0.2, 0.3)), 30)
    lab(1.95, f'{kept:,}', GOLD, at(t, tgo + 0.6, 0.4) * (1 - at(t, tn + 0.6, 0.3)), 30)
    lab(1.95, f'{kept + new:,}', GOLD, at(t, tn + 1.0, 0.4), 30)
    s = at(t, ts, 0.6) * (1 - at(t, tn - 0.1, 0.4))
    lab(6.6, 'the sum must be a multiple of 4', GREY, s, 20)
    lab(6.1, 'two is not', RED, s * at(t, tgo - 0.3, 0.4), 24)
    s = at(t, tn + 0.3, 0.6) * (1 - at(t, tG - 0.2, 0.4))
    lab(6.6, 'new points,', GREY, s, 20)
    lab(6.1, 'halfway to old ones', BLUE, s, 24)
    lab(6.1, 'the Leech lattice', GOLD, at(t, cue(B, 8, "That's the Leech"), 0.6), 30)
    ax.text(9.75, 0.62, 'distance from the centre: true length;\ndirections flattened, the rings are samples', color=DIM, fontsize=14, alpha=a * axes_in,
            va='center', linespacing=1.15)
    v = 4 + 8 * ease((t - tb + 1.6) / 1.6) + 12 * g
    meter(ax, v, a * (1 - at(t, B.s(9), 0.5)), fmt(v), y0=1.35, y1=7.3)


def crystal(ax, cx, cy, sc, a, out, come):
    """The move in a flat crystal, x^2 + xy + 6y^2: half of its points leave (odd x + y), as many enter halfway along (1, 1)."""
    e1, e2 = np.array([1.0, 0.0]), np.array([0.5, 23 ** 0.5 / 2])
    i, j = np.meshgrid(np.arange(-12, 13), np.arange(-1, 2), indexing='ij')
    i, j = i.ravel(), j.ravel()
    P, even = i[:, None] * e1 + j[:, None] * e2, (i + j) % 2 == 0
    r = 0.05 * np.hypot(*P.T)
    o, n = ease(1.4 * out - r), ease(1.4 * come - r)
    bg = rgb(BG)

    def put(Q, d, col, z):
        x = np.clip((8.2 - np.abs(sc * Q[:, 0])) / 1.2, 0, 1) * (np.abs(sc * Q[:, 1]) < 3.6) * a
        balls(ax, np.column_stack([Q, np.zeros(len(Q))]), 0.5 * d * (x > 0.01), bg + (col - bg) * x[:, None], np.eye(3), cx, cy, sc, zorder=z)

    put(P[even], np.ones(even.sum()), np.tile(rgb(GOLD), (even.sum(), 1)), 3)
    if out < 1:
        put(P[~even], 1 - o[~even], rgb(GOLD) + (rgb(RED) - rgb(GOLD)) * ease(3 * o[~even])[:, None], 3)
    if come > 0:
        put(P[even] + (e1 + e2) / 2 * n[even][:, None], n[even], np.tile(rgb(BLUE), (even.sum(), 1)), 2.9)


def last_scene(fig, t, B):
    """Beat 9: the move once more, in a flat crystal; then the box of signs grows its legs."""
    if t < B.s(9) + 0.2:
        return
    ax = cam(fig)
    tb = cue(B, 9, 'And next')
    a = at(t, B.s(9) + 0.1, 0.5) * (1 - at(t, tb - 0.1, 0.5))
    if a > 0:
        crystal(ax, 8, 4.4, 1.28, a, at(t, B.s(9) + 0.2, 1.5), at(t, cue(B, 9, 'bring in'), 1.7))
    b = at(t, tb, 0.7)
    if b > 0:
        g = ease((t - cue(B, 9, 'give it legs') + 0.4) / 1.0)
        for (x0, y0, x1) in ((5.7, 4.4, 3.2), (10.3, 4.4, 12.8)):
            glow(ax, [x0, lerp(x0, x1, g)], [y0, y0], WHITE, b * g, lw=4, zorder=2)
            glowdot(ax, lerp(x0, x1, g), y0, GOLD, b * g, ms=13)
        sign_table(ax, 3, 1.0, 8 - 2.3, 4.4 + 2.3, 4.6, b)


def draw(fig, t, B):
    grid_scene(fig, t, B)
    bit_scene(fig, t, B)
    cube_scene(fig, t, B)
    e8_scene(fig, t, B)
    leech_scene(fig, t, B)
    last_scene(fig, t, B)
    ax = cam(fig, zorder=9)
    a = min(B.a(0, 0.8), 1 - at(t, B.e(0), 0.8))
    if a > 0:
        ax.add_patch(mp.FancyBboxPatch((0.45, 7.98), 4.0, 0.72, boxstyle='round,pad=0.05,rounding_size=0.2', fc=BG, ec='none', alpha=0.85 * a))
    heading(ax, TITLE, a)
