"""A code is a stencil: throw points of a grid away by a rule, and the ones that stay have more room.

One idea carries the section. Keep only the grid points whose coordinates pass a parity rule; the survivors are further apart, so
the balls on them can grow. What is lost (fewer balls) against what is won (bigger balls) is a tie in the plane, a win in space, and
a bigger win the higher the dimension and the better the rule. The gauge on the right measures exactly that, in every scene. The
rule for eight dimensions is seen on a cube (every face even), the one for twenty-four fails in one place (two steps along an axis),
and one step at the prime two mends it. The viewer should leave knowing why a code makes a dense lattice, and what "a step" does.

Claims:
- plane: the even-sum points are half of the grid, sqrt 2 further apart: half the balls, twice the area each -> computed here, classical;
  the numbers on the balls are x + y, and the stencil's holes stand exactly over the even ones
- space: the even-sum points are the cannonball (face-centred cubic) stacking; ball volume times 2 sqrt 2 = 2.83 -> computed, classical
- the sign table of one bit, doubled three times, and its rows (with their opposites) as the extended Hamming code
  -> Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean: code_eq_tpow, code_rows, code_succ; one doubling = a copy across, both copied down, the
  corner copy with its signs flipped (code_succ); a row's minus signs are the corners it paints, joined by lines
- E8 = the integer vectors on the corners of a cube whose six faces have even sums
  -> Vendor/Whole/Dec24/InversionPath/FourCorners.lean:274 e8_cube_faces
- a passing pattern of odd corners has at least four (one odd corner spoils three faces; adding the others one by one spoils four, three,
  none) -> counted on screen by the code; the 16 words counted here;
  weight 4: CodeDescent.lean RMc_minWeight, lam_norm_ge
- 240 shortest vectors survive (of the 1136 grid vectors of that length and the 576 shorter ones) -> CodeDescent.lean:1108
  units_tower; the 1712 grid vectors are listed and tested here; the picture is the projection to E8's Coxeter plane
- nothing in eight dimensions packs tighter -> Vendor/Whole/Dec24/PackingJoins/Viazovska.lean:61 spherePackingConstant_eight
- the Golay code has no pattern with fewer than eight odd places -> Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean golayLeech_wcount
- its lattice keeps exactly 48 short vectors, two steps along an axis -> LeechLattice.lean:772 constrA_golayLeech_roots; Dec14/CodeLadder/CodeLadder.lean:920 norm4_iff
- a sum divisible by four removes all 48 (their sum is 2 or -2) -> LeechLattice.lean:781 leechHalf_no_roots
- keep that half, add the points halfway along (-3, 1, ..., 1): that is the Leech lattice, a neighbour step at two
  -> Vendor/Whole/Dec24/PlaneJoins/LeechPlane.lean:115 leechQ_eq_neighbour; leechQ_min:199 (nothing short)
- 196560 nearest points in the end (98256 kept, 98304 new) -> counted here from the 4096 code words; LeechLattice.lean:1408 leechMin_ncard
- the balls then grow by sqrt 2, 4096 times the volume -> Vendor/Whole/Dec24/PackingJoins/NiemeierKissing.lean:120 niemeierPacking_density
- nothing in twenty-four dimensions packs tighter -> Vendor/Whole/Dec24/PackingJoins/LeechOptimal.lean:72 spherePackingConstant_twentyFour
- the gauge: fullness against the plain grid = (points kept) x (growth of the ball) -> computed: 1, 1.41, 16, 4096, 16777216
- in the twenty-four dimensional picture the distance from the centre is the true length; the direction is a flat projection (it turns slowly,
  and that means nothing), and the crowded ring is a sample -> schematic drawing, said on screen; the neighbours' balls drawn as circles are a few
  of them, at the true distance
Changed from the last cut: the code was a list of facts beside a matrix; now it is the rule that picks the points. The Golay code
was shown as if it gave the Leech lattice by itself: its lattice still has 48 short vectors, and the step at two is what removes them.
Refined: a real stencil slides over the grid; the table is copied and flipped as it is said; faces are added up one by one; every timing hangs on a word.
"""
import itertools
from matplotlib.collections import EllipseCollection
from matplotlib.path import Path
from engine import cue as word_at
from kit import *

TITLE = 'A code is a stencil'
BEATS = [
    ("How do you pack tightly in a space nobody can picture? Start with a grid, a ball on every point, and cut a stencil: keep a point "
     "only if its coordinates add up to an even number.", 0.2),
    ("The ones that stay have more room, so they grow. In the plane it's a tie: half as many balls, each twice the size.", 0.3),
    ("In space, the same rule wins. Half of them go, the rest nearly triple in volume, and there's the grocer's pile of oranges.", 0.4),
    ("Higher up you need a finer stencil, and it grows out of one bit. Take a little table of signs. Copy it across, and down, and flip "
     "the signs in the corner. Then again. Every row after the first paints half the corners of a cube.", 0.2),
    ("In eight dimensions, write the coordinates on the corners of a cube. Every face must add up to an even number. "
     "One odd corner spoils three faces. It takes four to pass.", 0.3),
    ("So whatever passes is far apart. Here are the shortest points of that grid, and here is what gets through: E eight, the tightest "
     "packing there is in eight dimensions.", 0.6),
    ("In twenty-four, there's a longer stencil, the Golay code. Its patterns have no odd places, or at least eight. But it has a blind "
     "spot. Two steps along one axis: nothing is odd, so it passes. Forty-eight short arrows are left.", 0.2),
    ("One more step, at the prime two. Make the coordinates add up to a multiple of four, and all forty-eight go at once. "
     "Then new points move in, halfway between the old.", 0.4),
    ("Nothing short is left, so the balls grow again. That's the Leech lattice, the tightest packing in twenty-four dimensions.", 0.4),
    "Throw out half, bring in half, at one prime. Remember that move. Next, the proofs take this box of signs and give it legs.",
]

GOLAY = """100000100111001000010100 010000100001011100011000 001000100100010000011110 000100100010000100011101
000010100110001100001010 000000001111000000001111 000000000101010101010101 000001100011010100000110 000000000000111100001111
000000000011001100110011 000000110101011000000011 000000000110011010011001"""          # golayLeech, LeechLattice.lean:355


def cue(B, i, frag):
    """The moment the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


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


def meter(ax, v, a, label, base=0.0, x=14.6, y0=1.55, y1=7.2):
    """How full space is against the plain grid, in doublings (0 to 24)."""
    if a <= 0:
        return
    ax.add_patch(mp.FancyBboxPatch((x - 1.15, y0 - 0.75), 2.3, y1 - y0 + 1.85, boxstyle='round,pad=0.05,rounding_size=0.15', fc=BG, ec='none',
                                   alpha=0.82 * a * base, zorder=8))
    ax.add_patch(mp.Rectangle((x - 0.15, y0), 0.30, y1 - y0, fc='#1b2130', ec='none', alpha=a, zorder=9))
    for k in range(0, 25, 4):
        y = y0 + (y1 - y0) * k / 24
        ax.plot([x - 0.27, x - 0.15], [y, y], color=DIM, lw=1.2, alpha=a, zorder=9)
    y = y0 + (y1 - y0) * v / 24
    ax.add_patch(mp.Rectangle((x - 0.15, y0), 0.30, max(0.03, y - y0), fc=GOLD, ec='none', alpha=a, zorder=9.5))
    ax.plot([x - 0.36, x + 0.36], [y, y], color=YELLOW, lw=3, alpha=a, zorder=9.6)
    ax.text(x, y1 + 0.80, 'how full', color=GREY, fontsize=22, ha='center', va='center', alpha=a, zorder=10)
    ax.text(x, y + 0.32, label, color=YELLOW, fontsize=23, ha='center', va='center', alpha=a, zorder=10)
    ax.text(x, y0 - 0.38, 'plain grid', color=GREY, fontsize=22, ha='center', va='center', alpha=a * base, zorder=10)


def fmt(v):
    """The gauge's number, shown only when the gauge is at rest on one of the section's values."""
    if min(abs(v - w) for w in (0, 0.5, 4, 12, 24)) > 0.02:
        return ''
    m = 2 ** (round(2 * v) / 2)
    return '×1' if m < 1.02 else f'×{m:.1f}' if m < 9.5 else f'×{int(round(m)):,}'


def note(ax, x, y, parts, a, size=28):
    """A line of coloured words on a dark plate: parts = [(words, colour, how far it has come in), ...]."""
    if a <= 0 or max(p[2] for p in parts) <= 0:
        return
    rend = ax.figure.canvas.get_renderer()
    inv = ax.transData.inverted()
    ws = []
    for s, _, _ in parts:
        tt = ax.text(0, 0, s, fontsize=size, alpha=0)
        bb = tt.get_window_extent(rend)
        ws.append(inv.transform((bb.x1, 0))[0] - inv.transform((bb.x0, 0))[0])
        tt.remove()
    W = sum(ws)
    ax.add_patch(mp.FancyBboxPatch((x - W / 2 - 0.2, y - 0.3), W + 0.4, 0.6, boxstyle='round,pad=0.08,rounding_size=0.2', fc=BG, ec='none',
                                   alpha=0.85 * a * min(1, parts[0][2]), zorder=6))
    X = x - W / 2
    for (s, c, p), w in zip(parts, ws):
        ax.text(X, y, s, fontsize=size, color=c, alpha=min(1, a * p), ha='left', va='center', zorder=7)
        X += w


def odd_hit(vals, face):
    return int(sum(vals[i] for i in face)) % 2 == 1


FACES = [[x for x in range(8) if (x >> k & 1) == b] for k in range(3) for b in (0, 1)]


# ------------------------------------------------------------------------------------------------------------------ the scenes

PL = np.array([8.0, 4.3])                                        # where the origin of the plane grid stands
GR = 0.92                                                        # one step of the grid
WORD = (1, 0, 0, 1, 0, 1, 1, 0)                                  # the word the last section ended on; it passes on the cube


def plate(ax, off, a):
    """The stencil itself: a dark sheet with a round hole over every point whose coordinates have an even sum, pushed aside by `off`."""
    if a <= 0:
        return
    th = np.linspace(0, 2 * math.pi, 25)
    ring = np.column_stack([np.cos(th), np.sin(th)]) * 0.5 * GR * 1.05
    c = PL + off
    V, C = [np.array([(-15, -9), (15, -9), (15, 9), (-15, 9), (-15, -9)]) + c], [[Path.MOVETO] + [Path.LINETO] * 3 + [Path.CLOSEPOLY]]
    for i in range(-15, 16):
        for j in range(-8, 9):
            q = c + GR * np.array([i, j])
            if (i + j) % 2 == 0 and -1 < q[0] < 17 and -1 < q[1] < 10 and abs(i) * GR < 14.4 and abs(j) * GR < 8.4:
                V.append(ring[::-1] + q)
                C.append([Path.MOVETO] + [Path.LINETO] * 23 + [Path.CLOSEPOLY])
    ax.add_patch(mp.PathPatch(Path(np.vstack(V), np.concatenate(C)), fc='#1c2436', ec='#5a6886', lw=1.4, alpha=0.95 * a, zorder=4))


def grid_scene(fig, t, B):
    """Beats 0 to 2: balls on the plane grid, the stencil, the swelling, then the same in space; the pile shrinks to one point at the end."""
    t_end = B.s(3) - 0.15
    t_bit = cue(B, 3, 'one bit') - 0.25
    if t > t_bit + 0.1:
        return
    t_pt, t_ball = cue(B, 0, 'Start with') - 0.1, cue(B, 0, 'a ball on') - 0.1
    t_cut0, t_sum, t_keep = cue(B, 0, 'cut a stencil') - 0.2, cue(B, 0, 'its coordinates') - 0.15, cue(B, 0, 'an even number') - 0.05
    t_grow, t_half, t_twice = cue(B, 1, 'so they grow') - 0.1, cue(B, 1, 'half as many') - 0.15, cue(B, 1, 'each twice') - 0.15
    t3 = B.s(2) - 0.8                                            # the balls are back and the pile stands before the voice says who goes
    t_cut, t_swell = cue(B, 2, 'Half of them') - 0.1, cue(B, 2, 'the rest nearly') + 0.1
    t_or = cue(B, 2, 'pile of oranges')
    R1 = 2 ** 0.5 / 2
    c0, cg, cd, co = rgb('#9fb0cc'), rgb(GOLD), rgb('#5d6880'), rgb('#f08a2c')
    ax = cam(fig, 8, 4.5, 9)
    if t < t3 + 0.9:                                             # the plane
        w = at(t, t3, 0.85)                                       # everything goes back, and the far balls leave
        i, j = np.meshgrid(np.arange(-10, 11), np.arange(-6, 7), indexing='ij')
        i, j = i.ravel(), j.ravel()
        even = (i + j) % 2 == 0
        d = np.hypot(i, j)
        show = np.array([0.16 * ease((t - t_pt - 0.07 * x) / 0.4) + 0.84 * ease((t - t_ball - 0.09 * x) / 0.6) for x in d])
        cut = np.array([ease((t - t_keep - 0.06 * x) / 0.7) for x in d]) * (1 - w)
        grow = ease((t - t_grow) / 1.7) * (1 - w)
        far = np.where(np.abs(i) + np.abs(j) > 4, w, 0)
        r = np.where(even, 0.5 + (R1 - 0.5) * grow, 0.5 * (1 - cut)) * show * (1 - far)
        col = np.where(even[:, None], c0 + (cg - c0) * cut[:, None], c0 + (cd - c0) * cut[:, None])
        beta = -1.08 * ease((t - t3 - 0.2) / 1.9)
        P = np.column_stack([i, j, np.zeros(len(i))])
        # the eight places of the last section's word round off into points of the grid
        go = ease((t - 1.0) / max(0.5, t_pt - 1.1))
        al = 1 - ease((t - t_pt - 0.1) / 0.5)
        if al > 0:
            for k, bit in enumerate(WORD):
                x, y = lerp(8 + 1.43 * (k - 3.5), PL[0] + GR * (k - 4), go), lerp(4.91, PL[1], go)
                s = lerp(1.09, 0.16 * GR, ease(go * 1.1))
                ax.add_patch(mp.FancyBboxPatch((x - s / 2, y - s / 2), s, s, boxstyle=f'round,pad=0,rounding_size={lerp(0.16, 0.5, go) * s:.3f}',
                                               fc=mix(GOLD if bit else '#1b2030', '#9fb0cc', go), ec=mix(GOLD if bit else GREY, '#9fb0cc', go), lw=1.8,
                                               alpha=al, zorder=5))
                if go < 0.6:
                    ax.text(x, y, str(bit), color=BG if bit else GREY, fontsize=lerp(35, 10, go), ha='center', va='center', alpha=1 - go / 0.6,
                            fontweight='bold', zorder=5.1)
    else:                                                        # space: the same rule on a pile
        lim = 4
        P = np.array([(i, j, k) for k in range(5) for i in range(-lim, lim + 1) for j in range(-lim, lim + 1) if abs(i) + abs(j) + k <= lim], float)
        even = P.sum(1) % 2 == 0
        k = P[:, 2]
        rise = np.array([ease((t - t3 - 0.9 - 0.2 * q) / 0.6) for q in k])
        cut = np.array([ease((t - t_cut - 0.12 * (4 - q)) / 0.8) for q in k])
        grow = ease((t - t_swell) / 1.5)
        r = np.where(even, 0.5 + (R1 - 0.5) * grow, 0.5 * (1 - cut)) * np.where(k == 0, 1, rise)
        ce = cg + (co - cg) * ease((t - t_or) / 0.8)
        col = np.where(even[:, None], c0 + (ce - c0) * cut[:, None], c0 + (cd - c0) * cut[:, None])
        P[:, 2] = k + (1 - rise) * 1.6
        beta = -1.08 * ease((t - t3 - 0.2) / 1.9)
    phi = 0.80 * ease((t - t3 - 0.2) / 5.0) + 0.14 * max(0, t - t3 - 1.0)
    end = at(t, t_end, t_bit - t_end)                                       # the pile runs together into one point, where the bit will stand
    sc = lerp(lerp(GR, 1.03, ease((t - t3 - 0.3) / 3.0)), 0.05, end)
    cx, cy = lerp(lerp(8, 7.2, ease((t - t3) / 2)), CUBE1[0], end), lerp(lerp(PL[1], 3.55, ease((t - t3 - 0.3) / 2.4)), CUBE1[1], end)
    balls(ax, P, r, col, tilt(phi, beta), cx, cy, sc)
    if t < t3:
        off = 1 - ease((t - t_cut0) / 1.5)
        if t > t_cut0:
            plate(ax, np.array([15.5, 0.0]) * off, 1 - at(t, t_keep + 0.15, 0.8))
        n = at(t, t_sum, 0.3) * (1 - at(t, B.s(1) - 0.1, 0.4))
        if n > 0:                                                # what each point's coordinates add up to
            for i in range(-4, 5):
                for j in range(-2, 3):
                    q = ease((t - t_sum - 0.09 * math.hypot(i, j)) / 0.4) * n
                    e = (i + j) % 2 == 0
                    q *= 1 if e else 1 - at(t, t_keep + 0.15, 0.5)
                    if q > 0:
                        ax.text(PL[0] + GR * i, PL[1] + GR * j, str(i + j).replace('-', '−'), fontsize=24, color='#141821' if e else '#8b96ad', ha='center',
                                va='center', alpha=q, zorder=5, fontweight='bold' if e else 'normal')
        # the empty places, then the old size inside the new one
        g = math.sin(math.pi * min(1, max(0, (t - t_half) / 1.5)))
        h = at(t, t_twice, 0.5)
        th = np.linspace(0, 2 * math.pi, 40)
        for i in range(-8, 9):
            for j in range(-4, 5):
                e = (i + j) % 2 == 0
                if (e and h > 0) or (not e and g > 0.02):
                    ax.plot(PL[0] + GR * (i + 0.5 * np.cos(th)), PL[1] + GR * (j + 0.5 * np.sin(th)), color=BG if e else '#9fb0cc', lw=2.2 if e else 2.0,
                            ls=(0, (3, 2)), alpha=0.9 * h if e else 0.9 * g, zorder=5)
    v = 0.5 * ease((t - t_swell) / 1.5)
    if t < t3 + 0.5:                                             # half the balls, each twice the area: back to even
        v = 0.0
    meter(ax, v, min(at(t, t_grow - 0.5), 1 - at(t, t_end, 0.8)), fmt(v), base=1.0)
    if t < t3 + 0.6:
        note(ax, 7.2, 0.98, [('half as many', WHITE, at(t, t_half, 0.4)), ('  ×  ', GREY, at(t, t_twice, 0.4)), ('twice the size', GOLD, at(t, t_twice, 0.4)),
                             ('  =  a tie', YELLOW, at(t, t_twice + 0.6, 0.4))], 1 - at(t, t3, 0.5))
        note(ax, 7.2, 0.98, [('keep it if  ', WHITE, 1), ('$x+y$', GOLD, 1), ('  is even', WHITE, 1)], at(t, t_sum + 0.3, 0.4) * (1 - at(t, B.s(1) - 0.1, 0.5)))
    note(ax, 7.2, 0.98, [('half as many', WHITE, at(t, t_cut + 0.2, 0.4)), ('  ×  ', GREY, at(t, t_swell + 0.3, 0.4)),
                         ('2.8 times the size', GOLD, at(t, t_swell + 0.3, 0.4)), ('  =  a win', YELLOW, at(t, t_swell + 1.1, 0.4))], 1 - at(t, t_end, 0.8))


CUBE1, CUBE2 = (11.3, 4.45), (8.0, 5.0)                          # the cube beside the table, and alone


def cube_xy(cx, cy, s, yaw, pitch, dims=3, u=1.0):
    """The corners of a point, edge, square or cube (the last direction opened by u)."""
    R = rot3(yaw, pitch)
    out = []
    for x in range(8):
        p = np.array([(2 * (x >> k & 1) - 1) if k < dims else 0 for k in range(3)], float)
        if dims > 0:
            k = dims - 1
            p[k] = (2 * (x >> k & 1) - 1) * u
        out.append(R @ p)
    Q = np.array(out)
    return np.column_stack([cx + s * Q[:, 0], cy + s * Q[:, 1], Q[:, 2]])


def cube(ax, X, dims, a, vals=None, faces=None, sums=None, show=None, u=1.0):
    """Edges, corners (blue and large when odd), faces lit green (even sum) or red (odd sum) as far as `faces[k]`, and the corners' numbers."""
    n = 2 ** dims
    for k, f in enumerate(FACES):
        if faces is None or faces[k] <= 0:
            continue
        q = X[[f[0], f[1], f[3], f[2]], :2]
        bad = odd_hit(vals, f)
        hot = sums is not None and sums[k] > 0
        ax.add_patch(mp.Polygon(q, closed=True, fc=RED if bad else GREEN, ec='none', alpha=((0.30 if bad else 0.12) + 0.28 * (sums[k] if hot else 0)) *
                                faces[k] * a, zorder=2))
        if hot:
            c = q.mean(0)
            ax.text(*c, str(int(sum(vals[i] for i in f))), color=RED if bad else GREEN, fontsize=40, ha='center', va='center', alpha=a * sums[k], zorder=7,
                    fontweight='bold')
    for x in range(n):
        for k in range(dims):
            y = x ^ (1 << k)
            if x < y:
                ax.plot(X[[x, y], 0], X[[x, y], 1], color=WHITE, lw=2.2, alpha=a * (0.75 if k < dims - 1 else 0.75 * u), zorder=3)
    for x in range(n):
        o = vals is not None and int(vals[x]) % 2 != 0
        if o:
            glowdot(ax, X[x, 0], X[x, 1], BLUE, a, ms=20, zorder=5)
        else:
            ax.plot([X[x, 0]], [X[x, 1]], 'o', color='#aab0bd', ms=10, alpha=a, mec=BG, zorder=5)
        if show is not None and show[x] > 0:
            d = X[x, :2] - X[:, :2].mean(0)
            d = d / (np.linalg.norm(d) + 1e-9) * 0.62
            ax.text(X[x, 0] + d[0], X[x, 1] + d[1], str(int(vals[x])), color=BLUE if o else WHITE, fontsize=30, ha='center', va='center', alpha=a * show[x],
                    zorder=6)


def sign_table(ax, n, across, down, flip, cx, cy, s0, s1, a, row=None):
    """The sign table of n bits (N x N, N = 2^n) and the doubling under way: a copy slides across, both slide down, and the corner copy flips.
    s0, s1: its width before and after. Returns the cell size and the place of the upper left corner."""
    N = 2 ** n
    H = np.array([[1]])
    for _ in range(n):
        H = np.block([[H, H], [H, -H]])
    c = lerp(s0 / N, s1 / (2 * N), (across + down) / 2)
    x0, y0 = cx - N * (1 + across) * c / 2, cy + N * (1 + down) * c / 2
    fs = min(40, 36 * c)
    k = abs(2 * flip - 1)
    for by in (0, 1):
        for bx in (0, 1):
            if (bx and across <= 0) or (by and down <= 0):
                continue
            for i in range(N):
                for j in range(N):
                    corner = bx and by
                    v = H[i, j] * (-1 if corner and flip > 0.5 else 1)
                    x, y = x0 + (j + bx * N * across) * c, y0 - (i + by * N * down) * c
                    h = k if corner else 1.0
                    al = a * (1.0 if row is None or row == i + by * N else 0.30)
                    ax.add_patch(mp.Rectangle((x + 0.04 * c, y - c / 2 - 0.46 * c * h), 0.92 * c, 0.92 * c * h, fc=GOLD if v > 0 else BLUE, ec='none',
                                              alpha=al, zorder=4 - bx - by))
                    if h > 0.6 and fs > 20 and (N > 1 or across > 0.9 or across <= 0) and (not bx or across > 0.9) and (not by or down > 0.9):
                        ax.text(x + 0.5 * c, y - 0.52 * c, '+' if v > 0 else '−', color=BG, fontsize=fs, ha='center', va='center', alpha=al,
                                fontweight='bold', zorder=4.5 - bx - by)
    if row is not None:
        ax.add_patch(mp.Rectangle((x0, y0 - (row + 1) * c), 2 * N * c, c, fc='none', ec=WHITE, lw=2.6, alpha=a, zorder=6))
    return c, x0, y0


TESTS = ([1, 1, 1, 1, 0, 0, 2, 0], [1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1, 0])
COUNT = ['every face is even: it stays', 'one', 'two', 'three', 'four', 'five', 'six']


def bit_scene(fig, t, B):
    """Beats 3 and 4: one bit; its table doubles while the edge becomes a square and a cube; the rows paint corners; then the faces are tested."""
    if t < B.s(3) - 0.1 or t > B.s(5) + 0.9:
        return
    ax = cam(fig)
    t_bit, t_tab = cue(B, 3, 'one bit') - 0.25, cue(B, 3, 'little table') - 0.2
    ta, td, tf = cue(B, 3, 'Copy it') - 0.1, cue(B, 3, 'and down') - 0.05, cue(B, 3, 'and flip') + 0.05
    t2, t4 = cue(B, 3, 'Then again') - 0.05, cue(B, 3, 'Every row') + 0.1
    t5 = B.e(3) - 0.35                                           # the table leaves, the cube takes the frame
    mv = at(t, t5, 1.0)
    out = at(t, B.s(5) + 0.1, 0.8)
    row = None
    if t4 < t < t5 + 0.6:
        row = min(7, 1 + int((t - t4) / max(0.2, (t5 - 0.2 - t4) / 7)))
    # the cube
    dims, u = (1, ease((t - t_bit) / 0.8)) if t < ta else (2, ease((t - ta) / 1.2)) if t < t2 else (3, ease((t - t2) / 1.2))
    tilted = ease((t - t2) / 1.2)
    yaw, pitch = (0.62 + 0.30 * math.sin(0.75 * (t - t2))) * tilted, 0.40 * tilted
    s = lerp(1.75, 1.95, mv) * (1 - 0.95 * out)
    X = cube_xy(lerp(CUBE1[0], CUBE2[0], mv), lerp(CUBE1[1], CUBE2[1], mv), s, yaw, pitch, dims, u)
    vals = [bin(x & row).count('1') for x in range(8)] if row is not None else [bin(x & 7).count('1') % 2 for x in range(8)] if t > t4 else None
    show = faces = sums = None
    lab = 0.0
    bad = 0
    if t >= t5:
        tw, te = cue(B, 4, 'write the') + 0.1, cue(B, 4, 'Every face') - 0.05
        t_ok, t1, t9 = cue(B, 4, 'an even number'), cue(B, 4, 'One odd corner') - 0.1, cue(B, 4, 'It takes four') - 0.1
        k = 0 if t < t1 else 1 if t < t9 else 2 if t < t9 + 0.4 else 3 if t < t9 + 0.8 else 4
        if t > tw or k:
            old = vals
            w = [ease((t - tw - 0.16 * x) / 0.35) for x in range(8)]
            vals = [TESTS[k][x] if w[x] > 0.3 or k else old[x] for x in range(8)]
            show = w
        if k == 0:
            dt = (t_ok + 0.2 - te) / 6                            # one face after another, with its sum
            faces = [ease((t - te - q * dt) / 0.25) for q in range(6)]
            sums = [f * (1 - ease((t - te - (q + 1) * dt - 0.05) / 0.25)) for q, f in enumerate(faces)]
            lab = at(t, t_ok, 0.4)
        else:
            tk = [t1, t9, t9 + 0.4, t9 + 0.8][k - 1]
            bad = sum(odd_hit(vals, f) for f in FACES)
            order = [q for q in range(6) if odd_hit(vals, FACES[q])]
            faces = [ease((t - tk - (0.30 * order.index(q) if k == 1 and q in order else 0.0)) / 0.25) for q in range(6)]
            lab = at(t, tk + (0.8 if k == 1 else 0.0), 0.3)
    cube(ax, X, dims, 1 - out, vals=vals, faces=faces, sums=sums, show=show, u=u)
    if lab > 0:
        ax.text(8.0, 0.98, COUNT[bad] + (f' {"face is" if bad == 1 else "faces are"} odd: out' if bad else ''), color=RED if bad else GREEN, fontsize=30, ha='center',
                va='center', alpha=lab * (1 - out))
    if t < ta + 0.3:                                             # a bit is off or on: the light runs between its two ends
        al = at(t, t_bit + 0.4, 0.4) * (1 - at(t, ta - 0.1, 0.3))
        f = 0.5 - 0.5 * math.cos(2.6 * max(0, t - t_bit - 0.6))
        glowdot(ax, lerp(X[0, 0], X[1, 0], f), X[0, 1], mix('#5d6880', BLUE, f), al, ms=22, zorder=6)
        ax.text(X[0, 0], X[0, 1] - 0.7, 'off', color=WHITE if f < 0.5 else DIM, fontsize=28, ha='center', va='center', alpha=al)
        ax.text(X[1, 0], X[1, 1] - 0.7, 'on', color=WHITE if f >= 0.5 else DIM, fontsize=28, ha='center', va='center', alpha=al)
        ax.text(CUBE1[0], 5.75, 'one bit', color=WHITE, fontsize=30, ha='center', va='center', alpha=al)
    # the table
    a = at(t, t_tab, 0.5) * (1 - at(t, t5, 0.5))
    if a <= 0:
        return
    C = (4.2, CUBE1[1])
    if t < ta:
        g = ease((t - t_tab) / 0.9)
        c, x0, y0 = sign_table(ax, 0, g, g, ease((t - t_tab - 0.6) / 0.5), *C, 1.7, 3.4, a)
        al = a * at(t, t_tab + 0.7, 0.4) * (1 - at(t, ta - 0.25, 0.25))
        for k, w in enumerate(('off', 'on')):
            ax.text(x0 + (k + 0.5) * c, y0 + 0.32, w, color=GREY, fontsize=24, ha='center', va='center', alpha=al)
            ax.text(x0 - 0.2, y0 - (k + 0.5) * c, w, color=GREY, fontsize=24, ha='right', va='center', alpha=al)
    elif t < t2:
        sign_table(ax, 1, ease((t - ta) / 0.6), ease((t - td) / 0.6), ease((t - tf) / 0.7), *C, 3.4, 4.6, a)
    else:
        c, x0, y0 = sign_table(ax, 2, ease((t - t2) / 0.45), ease((t - t2 - 0.4) / 0.45), ease((t - t2 - 0.8) / 0.5), *C, 4.6, 5.8, a, row)
        if row is not None:                                      # the row's minus signs are the corners it paints
            for x in range(8):
                if vals[x] % 2:
                    ax.plot([x0 + (x + 0.5) * c, X[x, 0]], [y0 - (row + 0.5) * c, X[x, 1]], color=BLUE, lw=1.8, alpha=0.38 * a, zorder=5.5)


def e8_scene(fig, t, B):
    """Beat 5: the shortest vectors of the eight dimensional grid, in E8's Coxeter plane, and the ones the stencil keeps."""
    a = min(at(t, B.s(5) + 0.1, 0.6), 1 - at(t, B.e(5) - 0.35, 0.5))
    if a <= 0:
        return
    ax = cam(fig)
    d = D()
    P, ok, N, E = d['P'], d['ok'], d['N'], d['E']
    t0, t1, t2 = cue(B, 5, 'Here are the') - 0.1, cue(B, 5, 'here is what') - 0.1, cue(B, 5, 'E eight') - 0.1
    th = 0.11 * (t - B.s(5))
    Q = P @ np.array([[math.cos(th), math.sin(th)], [-math.sin(th), math.cos(th)]])
    sc = 3.75 / np.hypot(*P[ok].T).max()
    C = np.array([lerp(8.0, 7.3, ease((t - B.s(5)) / 1.5)), lerp(5.0, 4.35, ease((t - B.s(5)) / 1.5))])
    grow = ease((t - B.s(5) - 0.2) / (t0 + 1.4 - B.s(5)))
    X = C + sc * Q * grow
    out = ease((t - t1) / 1.2)
    Xo = C + (X[~ok] - C) * (1 + 0.9 * out)
    if out < 1:
        ax.scatter(Xo[:, 0], Xo[:, 1], s=13, color=mix('#9fb0cc', RED, min(1, 3 * out)), alpha=0.62 * a * (1 - out), linewidths=0, zorder=3)
    e = ease((t - t1 - 0.7) / 1.6)
    if e > 0:
        ax.add_collection(LineCollection(X[E], colors=BLUE, linewidths=0.5, alpha=0.13 * e * a, zorder=2))
    rr = np.hypot(*P[ok].T)
    rk = np.searchsorted(np.unique(rr.round(4)), rr.round(4))
    wave = 1 + 1.3 * np.exp(-((rr / rr.max() * 1.6 - (t - t2 - 0.2)) / 0.22) ** 2)     # a wave of light runs outward as it gets its name
    cols = [mix('#9fb0cc', mix('#fff3cf', GOLD, k / 5), out) for k in rk]
    ax.scatter(X[ok, 0], X[ok, 1], s=lerp(13, 62, out) * wave, color=cols, alpha=a * lerp(0.62, 1, out), linewidths=0, zorder=4)
    s1 = min(at(t, t0 + 0.3, 0.5), 1 - at(t, t1 + 0.1, 0.4)) * a
    s2 = at(t, t1 + 0.7, 0.5) * a
    ax.text(0.7, 7.55, f'{len(P):,}', color='#c4cfe2', fontsize=38, alpha=s1)
    ax.text(0.7, 7.25, 'grid points within\ndistance two', color=GREY, fontsize=23, alpha=s1, va='top')
    ax.text(0.7, 7.55, f'{int(ok.sum())}', color=GOLD, fontsize=38, alpha=s2)
    ax.text(0.7, 7.25, 'get through', color=GREY, fontsize=23, alpha=s2, va='top')
    ax.text(0.7, 1.75, r'$E_8$', color=GOLD, fontsize=44, alpha=at(t, t2, 0.5) * a)
    ax.text(0.7, 1.42, 'its shadow', color=GREY, fontsize=22, alpha=at(t, t2, 0.5) * a, va='top')
    v = 0.5 + 3.5 * ease((t - t1 - 0.5) / 1.8)
    meter(ax, v, a * at(t, B.s(5) + 0.6, 0.6), fmt(v))


CC, RS = (4.7, 4.4), 1.07          # centre and scale of the twenty-four dimensional picture


def ring(ax, th, r, col, a, s=5, z=3):
    if a <= 0 or not len(th):
        return
    ax.scatter(CC[0] + r * np.cos(th), CC[1] + r * np.sin(th), s=s, color=col, alpha=min(1, a), linewidths=0, zorder=z)


def leech_scene(fig, t, B):
    """Beats 6 to 8: every grid axis is a line through the centre; distance from the centre is true length."""
    a = min(at(t, B.s(6) - 0.05, 0.6), 1 - at(t, B.s(9) - 0.1, 0.6))
    if a <= 0:
        return
    ax = cam(fig)
    d = D()
    n48, before, kept, new = [int(x) for x in d['counts']]
    r1, r2 = 2 * RS, 8 ** 0.5 * RS
    ph = 0.045 * (t - B.s(6))                                    # the whole picture turns slowly: its directions mean nothing
    th48 = math.pi * np.arange(48) / 24 + ph
    tg, tp, tb, tt = cue(B, 6, 'the Golay') - 0.1, cue(B, 6, 'Its patterns') - 0.1, cue(B, 6, 'But it has') - 0.1, cue(B, 6, 'Two steps') - 0.15
    to, tf = cue(B, 6, 'nothing is odd') - 0.1, cue(B, 6, 'Forty-eight') - 0.15
    ts, tgo, tn = cue(B, 7, 'Make the') - 0.1, cue(B, 7, 'and all forty') + 0.1, cue(B, 7, 'Then new') - 0.05
    tG, tL = cue(B, 8, 'so the balls') - 0.05, cue(B, 8, "That's the Leech") - 0.1
    axes_in = at(t, B.s(6), 1.2)
    gone = ease((t - tgo - 0.1) / 1.0)
    come = ease((t - tn - 0.2) / 1.6)
    for k in range(48):                                         # the twenty-four axes, both ways, opening one after another
        g = ease((t - B.s(6) - 0.03 * (k % 24)) / 0.7)
        ax.plot([CC[0], CC[0] + 4.05 * g * math.cos(th48[k])], [CC[1], CC[1] + 4.05 * g * math.sin(th48[k])], color='#34415f',
                lw=1.3, alpha=a * (1 - 0.65 * come), zorder=1)
    x = np.linspace(0, 2 * math.pi, 200)
    ax.plot(CC[0] + r1 * np.cos(x), CC[1] + r1 * np.sin(x), color='#33405e', lw=1.1, alpha=a * at(t, tt), zorder=1)
    jit = np.random.default_rng(1).normal(0, 0.035, (3, 1500))
    # the longer shell
    s_in = at(t, ts - 0.4, 0.9)
    tw = ease((t - ts - 0.4) / 0.8)
    ring(ax, d['keep'] + ph, r2 + jit[0], mix('#9fb0cc', GOLD, tw), 0.75 * a * s_in, s=9)
    ring(ax, d['drop'] + ph, (r2 + jit[1]) * (1 + 0.35 * gone), mix('#9fb0cc', RED, tw), 0.75 * a * s_in * (1 - gone), s=9)
    if come > 0:                                                # new points: halfway to an old one twice as far
        ring(ax, d['new'] + ph, (r2 + jit[2]) * (0.35 + 0.65 * come), BLUE, 0.85 * a * come, s=9)
        lines = [x for x in d['new'] if abs(math.sin(x)) < 0.42][:7]
        la = a * come * (1 - at(t, tG - 0.3, 0.6))
        for x in lines:
            c, s = math.cos(x + ph), math.sin(x + ph)
            ax.plot([CC[0], CC[0] + 2 * r2 * come * c], [CC[1], CC[1] + 2 * r2 * come * s], color=GOLD, lw=1.6, alpha=0.6 * la, zorder=2)
            if CC[0] + 2 * r2 * c < 13.2:
                glowdot(ax, CC[0] + 2 * r2 * c, CC[1] + 2 * r2 * s, GOLD, la, ms=9)
            glowdot(ax, CC[0] + r2 * c, CC[1] + r2 * s, BLUE, la, ms=12)
    lab = lambda y, s, c, al, f=24: ax.text(9.4, y, s, color=c, fontsize=f, alpha=max(0, min(1, al)) * a, va='center', zorder=7)
    lab(6.75, '24 axes,', GREY, at(t, B.s(6) + 0.3, 0.5) * (1 - at(t, tp - 0.25, 0.3)))
    lab(6.15, 'laid out flat', WHITE, at(t, B.s(6) + 0.3, 0.5) * (1 - at(t, tp - 0.25, 0.3)), 30)
    # words of the code: eight odd places each
    if tp <= t < tb + 0.4:
        k = int((t - tp) / 0.8) % 6
        f = ((t - tp) / 0.8) % 1
        al = a * min(1, 5 * f, 5 * (1 - f)) * (1 - at(t, tb, 0.3))
        for m, j in enumerate(np.nonzero(d['octads'][k])[0]):
            j = j + 24 * ((m * 3 + k) % 2)                       # an odd place may be +1 or -1
            g = ease(4 * f - 0.05 * m)
            glow(ax, [CC[0], CC[0] + RS * g * math.cos(th48[j])], [CC[1], CC[1] + RS * g * math.sin(th48[j])], BLUE, al, lw=4)
            glowdot(ax, CC[0] + RS * g * math.cos(th48[j]), CC[1] + RS * g * math.sin(th48[j]), BLUE, al, ms=13)
    s = at(t, tp, 0.4) * (1 - at(t, tb, 0.3))
    lab(6.75, 'a pattern of the code:', GREY, s)
    lab(6.15, 'eight odd places', BLUE, s, 30)
    lab(6.45, 'a blind spot', RED, at(t, tb + 0.1, 0.4) * (1 - at(t, tt - 0.1, 0.3)), 30)
    # the blind spot: two steps along one axis, then every axis, both ways
    if t >= tt - 0.1:
        for k in range(48):
            j = (k * 5 + 2) % 48
            s = 0.5 * at(t, tt, 0.4) + 0.5 * at(t, tt + 0.55, 0.4) if k == 0 else at(t, tf - 0.05 + 0.028 * k, 0.35)
            s2 = min(1, 3 * s) * (1 - gone)
            if s2 <= 0:
                continue
            c, si = math.cos(th48[j]), math.sin(th48[j])
            rr = r1 * s * (1 + 0.5 * gone)
            col = mix(WHITE, RED, at(t, tgo - 0.3, 0.3))
            ax.plot([CC[0], CC[0] + rr * c], [CC[1], CC[1] + rr * si], color=col, lw=4.5 if k == 0 else 2.2, alpha=a * s2 * (1 if k == 0 else 0.75), zorder=4)
            glowdot(ax, CC[0] + rr * c, CC[1] + rr * si, col, a * s2, ms=14 if k == 0 else 9)
            if k in (0, 12, 24, 36):                             # a neighbour's ball: it stops the one in the middle
                ax.add_patch(mp.Circle((CC[0] + r1 * c, CC[1] + r1 * si), r1 / 2, fc='none', ec=GOLD, lw=2.2, alpha=0.8 * a * s2 * at(t, tf + 1.2, 0.5), zorder=4.5))
            if k == 0 and t < tf + 0.6:
                for q in (0.5, 1.0):
                    if s >= q - 0.02:
                        ax.plot([CC[0] + r1 * q * c], [CC[1] + r1 * q * si], 'o', color=BG, mec=WHITE, mew=2.4, ms=11, alpha=a * s2, zorder=6)
        s = at(t, tt, 0.4) * (1 - at(t, tf - 0.1, 0.3))
        lab(6.75, 'two steps along one axis:', GREY, s)
        lab(6.15, 'nothing is odd', WHITE, s * at(t, to, 0.3), 30)
        s = at(t, tf, 0.4) * (1 - at(t, ts - 0.1, 0.3))
        lab(6.75, f'{n48} short arrows:', WHITE, s, 30)
        lab(6.15, 'the ball has no room', GOLD, s * at(t, tf + 1.2, 0.4), 26)
    # the balls: half the shortest distance; in the end they touch the new neighbours
    g = ease((t - tG) / 1.6)
    r0 = lerp(r1 / 2, r2 / 2, g)
    sb = at(t, tf + 1.0, 0.7) * a
    if sb > 0 and t < B.s(9) - 0.1:                              # from there the crystal takes the ball over
        balls(ax, [(0, 0, 0)], [r0], [rgb(BG) + (rgb(GOLD) - rgb(BG)) * sb], np.eye(3), CC[0], CC[1], 1.0, zorder=4.4, layers=16)
    nb = at(t, tG + 0.2, 0.9) * a
    for k in range(6):
        ax.add_patch(mp.Circle((CC[0] + r2 * math.cos(ph + k * math.pi / 3), CC[1] + r2 * math.sin(ph + k * math.pi / 3)), r0, fc='none', ec=GOLD, lw=2.4,
                               alpha=0.8 * nb, zorder=4.5))
    s = at(t, ts, 0.4) * (1 - at(t, tn - 0.15, 0.3))
    lab(6.75, 'the sum must be', GREY, s)
    lab(6.15, 'a multiple of 4', WHITE, s, 30)
    lab(5.45, 'here it is 2 or −2: out', RED, s * at(t, tgo - 0.3, 0.3), 26)
    s = at(t, tn + 0.1, 0.4) * (1 - at(t, tG - 0.2, 0.3))
    lab(6.75, 'new points,', GREY, s)
    lab(6.15, 'halfway to old ones', BLUE, s, 30)
    lab(6.75, 'nothing short is left', GREY, at(t, tG - 0.1, 0.4) * (1 - at(t, tL - 0.1, 0.3)))
    lab(6.45, 'the Leech lattice', GOLD, at(t, tL, 0.5), 34)
    lab(5.65, f'{kept + new:,} nearest', WHITE, at(t, tL + 0.9, 0.5), 28)
    lab(1.05, 'lengths true, directions flattened', GREY, axes_in, 20)
    lab(1.50, 'the ring is a sample,', GREY, at(t, ts - 0.4), 20)
    v = 4 + 8 * ease((t - tp - 0.3) / 1.6) + 12 * g
    meter(ax, v, a, fmt(v))


def crystal(ax, cx, cy, sc, a, out, come, settle=0.0):
    """The move in a flat crystal, x^2 + xy + 6y^2: half of its points leave (odd x + y), as many enter halfway along (1, 1)."""
    e1, e2 = np.array([1.0, 0.0]), np.array([0.5, 23 ** 0.5 / 2])
    i, j = np.meshgrid(np.arange(-12, 13), np.arange(-1, 2), indexing='ij')
    i, j = i.ravel(), j.ravel()
    P, even = i[:, None] * e1 + j[:, None] * e2, (i + j) % 2 == 0
    r = 0.05 * np.hypot(*P.T)
    o, n = ease(1.4 * out - r), ease(1.4 * come - r)
    bg = rgb(BG)

    def put(Q, d, col, z, keep=None):
        x = np.clip((8.2 - np.abs(sc * Q[:, 0])) / 1.2, 0, 1) * (np.abs(sc * Q[:, 1]) < 3.6) * a
        if keep is not None:
            x = np.where(keep, 1.0 * (a > 0), x)                  # the ball in the middle has been there all along
        balls(ax, np.column_stack([Q, np.zeros(len(Q))]), 0.5 * d * (x > 0.01), bg + (col - bg) * x[:, None], np.eye(3), cx, cy, sc, zorder=z)

    mid = (np.abs(P[even]) < 1e-9).all(1)
    put(P[even], np.ones(even.sum()), np.tile(rgb(GOLD), (even.sum(), 1)), 3, mid)
    if out < 1:
        put(P[~even], 1 - o[~even], rgb(GOLD) + (rgb(RED) - rgb(GOLD)) * ease(3 * o[~even])[:, None], 3)
    if come > 0:
        put(P[even] + (e1 + e2) / 2 * n[even][:, None], n[even], np.tile(rgb(mix(BLUE, GOLD, settle)), (even.sum(), 1)), 2.9)


def last_scene(fig, t, B):
    """Beat 9: the move once more, in a flat crystal; then the box of signs grows its legs."""
    s0 = B.s(9) - 0.1
    if t < s0:
        return
    ax = cam(fig)
    ti, tr, tb, tl = cue(B, 9, 'bring in') - 0.1, cue(B, 9, 'Remember') - 0.1, cue(B, 9, 'take this box') - 0.45, cue(B, 9, 'give it legs') - 0.1
    a = at(t, s0 + 0.1, 0.6) * (1 - at(t, tb - 0.5, 0.45))
    k = at(t, s0, 0.7)                                           # the big ball of the last picture becomes the crystal's middle one
    if k < 1:
        balls(ax, [(0, 0, 0)], [lerp(8 ** 0.5 * RS / 2, 0.64, k)], [rgb(GOLD)], np.eye(3), lerp(CC[0], 8, k), lerp(CC[1], 4.4, k), 1.0, zorder=5, layers=16)
    if a > 0:
        crystal(ax, 8, 4.4, 1.28, a * (k >= 0.3), at(t, s0 + 0.5, 1.4), at(t, ti, 1.5), at(t, tr + 0.2, 1.2))
    if t > tb - 0.5:
        u = (t - tb) / 0.42                                      # its middle ball squares off into one sign, which doubles three times
        g = ease((t - tl) / 0.9)
        n = int(min(2, max(0, u)))
        f = ease(u - n)
        w = [0.9, 1.7, 3.2, 4.8]
        for (x0, x1) in ((5.7, 3.0), (10.3, 13.0)):
            glow(ax, [x0, lerp(x0, x1, g)], [4.4, 4.4], WHITE, g, lw=5, zorder=1.5)
            glowdot(ax, lerp(x0, x1, g), 4.4, GOLD, g, ms=16)
        sign_table(ax, n, f, f, ease(2 * f - 1), 8, 4.4, w[n], w[n + 1], at(t, tb - 0.45, 0.4))


def draw(fig, t, B):
    grid_scene(fig, t, B)
    bit_scene(fig, t, B)
    e8_scene(fig, t, B)
    leech_scene(fig, t, B)
    last_scene(fig, t, B)
    ax = cam(fig, zorder=9)
    a = min(at(t, 1.4, 0.6), 1 - at(t, cue(B, 0, 'cut a stencil') - 0.5, 0.5))
    if a > 0:
        ax.add_patch(mp.FancyBboxPatch((0.45, 7.98), 4.0, 0.72, boxstyle='round,pad=0.05,rounding_size=0.2', fc=BG, ec='none', alpha=0.85 * a))
    heading(ax, TITLE, a)
