"""What bounces on the triangle: a universe near its Big Bang, first as a ball, then as a wave, then as a gas of primes.

The viewer should come away knowing that the table is the space of shapes of a universe (the box and the ball are one integration of
Einstein's equations), why a note sits on the line one half (a drum with no leak has real frequencies), and why a wave on this table
carries one dial setting for each prime (a sum over neighbours that is always the same multiple).

Claims:
- run toward the Bang, a vacuum universe has one direction that stretches and two that squeeze, and they trade at a bounce
  -> Vendor/Whole/Dec24/GravityLaw/Root/Path.lean:70 RootI (kasner_isVacuum_iff, BianchiTwo.bounce_law, bkl_is_taub_transition)
  Drawn: b'' = wallForce(b), dewitt(b') + wallPot(b) = 0 (BianchiNine/Vacuum.lean:32, :36, :242 bianchiNine_gauge_isVacuum_iff) integrated once;
  the box's sides are exp(2.2 (1/3 - beta_i/sum beta)), beta = -b: a log scale with the overall shrinking taken out; the ball is
  planePt(beta) (BianchiNine/HalfPlane.lean:36)
- the table has three walls, one for each direction; ordering the directions folds it to the half tile
  -> BianchiNine.lean:52 table_of_bianchiNine, :69 configuration_space
- in empty, closed space, the same at every point (vacuum Bianchi IX), the equations almost always settle onto the billiard
  -> BianchiNine.lean:188 approach (every limit of rescalings is a billiard), :243 approach_inside_iff (it is inside the table exactly
  when no two scale factors are equal: that is the "almost always"). In the picture the solution and the ideal ball are compared
  in `prepare`; their largest distance over the unfolded stretch is stored as `gap`
- unfolded, the path is one geodesic, a half circle -> BianchiNine.lean:188 approach (last clause, UnitGeodesic); classical unfolding
- Boyle and Turok's universe has a mirror sheet, a -> -a, and a duality a -> 1/a (equal constants)
  -> Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean:33 turokX_inv and its docstring, Dec25/AeonCurve/Crossover.lean:197 epochPoint_sheet
- the two together are a -> -1/a, the flip -> Vendor/Whole/Dec26/HalfTurns/HalfTurns.lean:99 sky_crossM, :144 crossM_mul_sheetM,
  :157 quaternion_relations. The rim is only our ruler for the size. On the rim of the half-plane they are the reflections in the edges x = 0 and |z| = 1: elementary
- the wave vanishes on the walls and fills the plane by reflection -> Vendor/Whole/Dec21/BilliardBound/HeckeWave.lean:154 exists_hecke_wave
  Drawn: the lowest odd wave, R = 9.5337, by Hejhal's method (scripts/explainer/maass.py)
- every note is on the line one half: no leak makes its eigenvalue s(1 - s) real, and a real one below a quarter would still be off the
  line (a slow note, s between 0 and 1); the table is too narrow for that, the eigenvalue is at least 4 pi^2
  -> Dec21/BilliardBound/WaveDoor.lean:90 eigenvalue_ge, :108 wave_on_half_line. Drawn: the bar up to sqrt(4 pi^2 - 1/4) = 6.26; the evolution is unitary, with
  frequency Im s -> Dec24/GravityLaw/Evolution.lean:216 energy_spectrum, Root/Complete.lean:47 evolution_complete
- no note slips away up the neck: for a basis of odd Hecke waves, each of size one, the part above the height Y >= 1 is at most 2^32 Y^(-1/4), the same bound for
  every wave, so for any share there is one height that serves them all -> Dec25/NoEscape/Join.lean:30 cusp_integral_le, :54 noEscape. Drawn: the first seven notes
  (Hejhal's method, `neck_data`) up to y = 3.6, and for each the share that lies above a height, by the table's own area; a higher note does reach farther up. That the notes
  spread evenly in the limit is open (`LimitsAreArea`) and is not said
- from Einstein's equations to these notes in one theorem -> Dec24/GravityLaw/Root/Path.lean:70 RootI, 45 clauses with no hypothesis; with the walls derived from the
  potential and the energy's square plus a quarter as the table's Laplacian: Dec26/GeneratorSquare/Walls.lean:101 RootI_quantised (:88 quantised_table), AnyFamily.lean:60
  generator_sq_all, :108 wheelerDeWitt_all (every state evolves by the quantised constraint). Its scope: one point of space, that is, universes that are empty, closed and the same at every
  point (said in beat 1), near the Bang. "Once you choose how to make it quantum": the wave operator of the DeWitt metric, its ordering, and the sector odd under
  the relabellings are taken, not derived (LIVE_PROOF.md, 1, "What RootI does not say"). It is a conjunction of theorems. All points of space at once: open, `RootII`. The field of points
  under the frame -> schematic
- a grid has p + 1 sublattices of index p; the sum of the wave over them is lambda_p times the wave -> HeckeWave.lean:154 (last clauses),
  Dec24/GravityLaw/CoverJoins.lean:50 coverOp_eq_heckeOp. Drawn: every point of the right-hand plot is computed at that moment's z
- the dial's number is always short of the number of neighbours, for every odd note and every prime, |lambda_p| < p + 1 -> Dec25/ColeyProblems/RamanujanBianchi.lean:321
  lam_lt. Drawn at the prime two: the line there would be if the wave were the same at all three neighbours as here; then the far end p + 1 on the axis of the circle, where
  the edge is 2 sqrt p, at the primes up to 17 (it runs off the page). Ramanujan's bound is the stronger one, |lambda_p| <= 2 sqrt p
- for this wave the roots are on the circle at every prime drawn (2 to 97) -> computed (Hejhal); for every wave and prime: open,
  Dec24/GravityLaw/WaveRamanujan/Door.lean:74 RamanujanPetersson
- the gas is Hartnoll and Yang's; trying it on the flat (constant) wave is the project's: its dial stands at p + 1, past the edge
  2 sqrt p -> Dec13/ShtukaRungs/ShtukaRungs.lean:52 photon_hecke_poly (the tree's nickname for it is the photon; it is not light).
  At each prime its particles pile up without end exactly at s = 1, the same s for all primes
  -> Dec23/ChemicalPotential/ChargedGas.lean:198 photon_condenses; inside the edge the potential is imaginary, a phase -> :209
  ramanujan_iff_imaginary; the pair of phases converges down to s = 1/2 -> :186 prime_summable_iff (real part 0), :247 pole_re
  Drawn: arrow k of a chain is x^k, x = p^(1-s) for the flat wave, p^(1/2-s) e^(+-i theta_p) for this wave, 1/s the temperature
  (Hartnoll and Yang, The Conformal Primon Gas at the End of Time, 2025)
  The loose balls on the levels before the arrows stand for the particles; where they are along a level means nothing. Arrows are added one at a time
- the last picture is the ball of beats 0 to 2 again, on the table with three walls that the next section opens on: the same solution, moved by one of
  the table's six symmetries (a turn, a mirror or both, the three directions renamed), so that it ends where that section's ball begins

Changed from the last cut: the neck, the road and the far end are new (end of beat 5, beat 6, start of beat 8), 26 December.
Before that: the pictures are timed on their words; the whole ruler of sizes is carried by each reflection; the last beat folds the
half table out to the table with three walls. Before that: three bars on sine curves stood for the universe; now box and ball are one solution. "Swapping the sheets is the
very same flip that swaps the horizons" was wrong as stated: the sheet swap is a -> -a, the exchange of the two turning points (and of the
horizons) is a -> 1/a, and the flip is the product. "The pole of the zeta function is a condensation, all the light piling into one state"
is replaced by what is proved: at s = 1 the quanta of the flat wave condense, at each prime. The dial setting was a picture of one number; now it is
measured, as the slope of a line that the moving point draws.
"""
import cmath
from matplotlib.collections import PolyCollection as _PC
from matplotlib.colors import LinearSegmentedColormap
from engine import TAIL, cue as word_at
from kit import *

TITLE = 'A universe on a billiard table'
BEATS = [
    ("What bounces on that table? A universe. Run one back toward its Big Bang: one direction stretches while two squeeze, until curvature "
     "pushes back, and they trade.", 0.8),
    ("Follow only the shape, and it's a ball on a table with three walls, one for each direction. If space is empty, closed and the same at "
     "every point, Einstein's equations almost always settle onto exactly this.", 0.2),
    ("Forget which direction is which, and the table folds down to our triangle. Unfold the mirrors instead, and the zigzag is one perfect "
     "arc.", 2.2),
    ("Latham Boyle and Neil Turok put a mirror image behind the Bang. Use the rim as a ruler for the universe's size. One edge of the triangle "
     "reflects it through the Bang, another trades large for small. Both together are our flip.", 0.6),
    ("Make the ball quantum, and it's a wave, held still at the walls like a drum skin. Fold out the mirrors, and one note fills the plane.", 0.6),
    ("Nothing leaks through the walls, and the table is too narrow for a slow note, so none can swell or die away. That pins every note to the "
     "line at one half. And no note slips away up the neck, however high its pitch.", 0.5),
    ("And the whole road, from Einstein's equations to these notes, is now one theorem: quantum gravity near the Bang, at a single point of empty "
     "space, once you choose how to make it quantum.", 0.7),
    ("And the table knows the primes. Inside a grid sit three grids twice as sparse. Add the wave over those three neighbours, and you always "
     "get the same multiple of the wave where you stand: a dial setting.", 0.4),
    ("Every prime gives one, always short of the number of neighbours: that's proved. And for this note, at every prime we've computed, the roots "
     "land on the circle. Whether they always do, for every note, is Ramanujan's question here. It's open.", 0.3),
    ("Sean Hartnoll and Ming Yang read this as a gas, a particle for each prime. Try it on a wave that's flat everywhere, out past the edge. Each "
     "extra one adds in the same direction, and at one temperature every prime piles up without end. Inside the edge, each arrives turned, and the sum curls up.", 0.4),
    ("So the table's points are shapes of grids, and its notes hear the primes. And the ball just goes on bouncing. What would bring it to rest?", 0.5),
]

DIRS = ('#f0883e', '#e0559b', TEAL)                  # the three directions of space
C_R, C_L, C_LINE = '#20304e', '#121929', '#41588a'
F_FRONT, F_BACK = '#4f86c6', '#6f5aa8'
WAVE = LinearSegmentedColormap.from_list('wave', [(0, '#7fd8ee'), (0.28, '#2b7fa6'), (0.5, '#0f1420'), (0.72, '#a87424'), (1, '#ffd27a')])
RHO = cmath.exp(1j * math.pi / 3)
START = (0.660243, 1.237399, 4.652720, 4.0)          # x, y, direction, s of the universe that is drawn
KAPPA = 2.2


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def by(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.15) / d)


# ============================================================================================================ the universe

def _force(b):
    e = [math.exp(-2 * x) if x < 400 else 0.0 for x in b]
    return [0.5 * (e[i] ** 2 - (e[(i + 1) % 3] - e[(i + 2) % 3]) ** 2) for i in range(3)]


def _pot(b):
    e = [math.exp(-2 * x) if x < 400 else 0.0 for x in b]
    return 0.5 * sum(x * x for x in e) - (e[0] * e[1] + e[1] * e[2] + e[2] * e[0])


def _dw(v):
    return sum(x * x for x in v) - sum(v) ** 2


def _on_cone(b, v, pot):
    """v moved along b until dewitt(v) + pot = 0: the constraint."""
    A, B_, C = _dw(b), 2 * (sum(p * q for p, q in zip(v, b)) - sum(v) * sum(b)), _dw(v) + pot
    D = math.sqrt(B_ * B_ - 4 * A * C)
    eps = min([(-B_ + D) / (2 * A), (-B_ - D) / (2 * A)], key=abs)
    return [p + eps * q for p, q in zip(v, b)]


def universe(x, y, phi, s0, length, step=0.05):
    """Vacuum Bianchi IX toward the singularity, beta = -b: RK4 while a wall term is on, straight flight while all are off."""
    S2 = lambda b: b[0] * b[1] + b[1] * b[2] + b[2] * b[0]
    f = lambda s, x, y: [s * x / y, s * (1 - x) / y, s * (x * (x - 1) + y * y) / y]
    b, h = f(s0, x, y), 1e-6
    dx, dy = y * math.cos(phi), y * math.sin(phi)
    v = [b[i] + (p - q) / (2 * h) for i, (p, q) in enumerate(zip(f(s0, x + h * dx, y + h * dy), f(s0, x - h * dx, y - h * dy)))]
    k = sum(v)
    v = _on_cone(b, [c / k for c in v], _pot(b))
    out, end = [], math.log(s0) + length
    for _ in range(80000):
        ell = 0.5 * math.log(S2(b))
        out.append([ell] + b + v)
        if ell > end:
            break
        wall = 9.0 - 0.5 * math.log(sum(v))                              # beyond it a wall term is below e^-36 of the motion's energy
        if min(b) > wall + 1e-9 or (min(b) > wall - 1e-6 and v[b.index(min(b))] > 0):
            v = _on_cone(b, v, 0.0)
            ts = [(b[i] - wall) / -v[i] for i in range(3) if v[i] < 0 and b[i] > wall]
            T, u, bb = (min(ts) if ts else 1e30), 0.0, b
            while u < T and out[-1][0] <= end:
                u = min(T, u + 0.02 * (sum(b) + u * sum(v)) / sum(v))
                bb = [b[i] + u * v[i] for i in range(3)]
                out.append([0.5 * math.log(S2(bb))] + bb + v)
            b = [c - 1e-9 if abs(c - wall) < 1e-6 else c for c in bb]
            continue
        h = step / max(abs(c) for c in v)
        ad = lambda p, q, s: [p[i] + s * q[i] for i in range(3)]
        k1b, k1v = v, _force(b)
        k2b, k2v = ad(v, k1v, h / 2), _force(ad(b, k1b, h / 2))
        k3b, k3v = ad(v, k2v, h / 2), _force(ad(b, k2b, h / 2))
        k4b, k4v = ad(v, k3v, h), _force(ad(b, k3b, h))
        b = [b[i] + h / 6 * (k1b[i] + 2 * k2b[i] + 2 * k3b[i] + k4b[i]) for i in range(3)]
        v = [v[i] + h / 6 * (k1v[i] + 2 * k2v[i] + 2 * k3v[i] + k4v[i]) for i in range(3)]
    return np.array(out)


def fold(z):
    """z moved into the half tile 0 <= x <= 1/2, |z| >= 1, and the list of moves that did it."""
    moves = []
    for _ in range(300):
        n = math.floor(z.real + 0.5)
        if n:
            z -= n
            moves.append(('T', n))
        if z.real < 0:
            z = -z.conjugate()
            moves.append(('M', 0))
        if abs(z) >= 1 - 1e-12:
            return z, moves
        z = 1 / z.conjugate()
        moves.append(('C', 0))
    return z, moves


def redo(w, moves):
    for k, n in moves:
        w = w - n if k == 'T' else (-w.conjugate() if k == 'M' else 1 / w.conjugate())
    return w


def unmove(w, moves):
    for k, n in reversed(moves):
        w = w + n if k == 'T' else (-np.conj(w) if k == 'M' else 1 / np.conj(w))
    return w


def fold_arr(x, y):
    x, y = x.copy(), y.copy()
    for _ in range(80):
        x = x - np.floor(x + 0.5)
        r = x * x + y * y
        bad = r < 1 - 1e-13
        if not bad.any():
            break
        x[bad], y[bad] = -x[bad] / r[bad], y[bad] / r[bad]
    return x, y


# ================================================================================================================ the wave

class Wave:
    """An odd wave from its spectral parameter and first coefficients; the Bessel factors are tabulated once."""

    def __init__(self, R, c):
        import maass
        self.n = np.arange(1, len(c) + 1)
        self.c = c
        self.yy = np.concatenate([np.linspace(0.86, 3.2, 5000), np.linspace(3.2, 40, 6000)[1:]])
        self.K = np.zeros((len(c), len(self.yy)))
        for k, n in enumerate(self.n):
            for s0 in range(0, len(self.yy), 1500):
                self.K[k, s0:s0 + 1500] = c[k] * maass.kbess(R, 2 * math.pi * n * self.yy[s0:s0 + 1500])

    def __call__(self, x, y):
        x, y = np.asarray(x, float), np.asarray(y, float)
        fx, fy = fold_arr(x.ravel(), y.ravel())
        out = np.zeros(fx.shape)
        for k, n in enumerate(self.n):
            out += np.interp(fy, self.yy, self.K[k], right=0.0) * np.sin(2 * math.pi * n * fx)
        return (out * np.sqrt(fy)).reshape(x.shape)


def coeffs(R, psi, N):
    """c_1 .. c_N from the wave's values on low horizontal lines (Hejhal's second step)."""
    import maass
    out = []
    for n in range(1, N + 1):
        Y = min(0.5, 8.0 / (2 * math.pi * n))
        Q = 9 * n + 24
        xs = (np.arange(Q) + 0.5) / (2 * Q)
        v = psi(xs, np.full(Q, Y))
        out.append(2.0 / Q * float(v @ np.sin(2 * math.pi * n * xs)) / (math.sqrt(Y) * maass.kbess(R, 2 * math.pi * n * Y)[0]))
    return np.array(out)


WX, WY = (-3.05, 3.05), (0.012, 3.2)
NOTES = (9.5337, 12.1730, 14.3585, 16.1381, 16.6443, 18.1809, 19.4847)


def zwalk(t):
    """The wandering point of the neighbours' beat."""
    t = np.asarray(t, float)
    return 0.40 * np.sin(1.15 * t + 0.55), 1.22 + 0.27 * np.sin(1.93 * t + 0.4)


def neighbours(x, y, p):
    """The p + 1 shapes of the sublattices of index p in the grid of shape x + iy."""
    return [(p * x, p * y)] + [((x + j) / p, y / p) for j in range(p)]


NECK = 3.6                                          # how far up the neck the skin of beat 5 is drawn


def neck_data():
    """The first seven notes over the half tile up to the height NECK, each with its top at one; and how much of each lies farther up than a height,
    by the table's own area."""
    import maass
    u = np.linspace(0, 0.5, 19)
    v = np.linspace(0, 1, 66)
    lo = np.sqrt(1 - u ** 2)
    Y = lo + (NECK - lo) * v[:, None]
    xs, ys = np.linspace(0, 0.5, 161), np.concatenate([np.linspace(0.8661, 1, 25), np.linspace(1, 6, 420)[1:]])
    H, S = [], []
    for r0 in NOTES:
        R, c = maass.refine(r0)
        n = np.arange(1, len(c) + 1)
        K = np.array([maass.kbess(R, 2 * math.pi * k * Y.ravel()).reshape(Y.shape) for k in n])
        h = np.sqrt(Y) * np.einsum('k,kvu,ku->vu', c, K, np.sin(2 * math.pi * np.outer(n, u)))
        H.append(h / h.flat[np.abs(h).argmax()])
        K = np.array([maass.kbess(R, 2 * math.pi * k * ys) for k in n])
        f = np.sqrt(ys)[:, None] * ((c[:, None] * K).T @ np.sin(2 * math.pi * np.outer(n, xs)))
        d = np.array([np.where(xs ** 2 + y * y >= 1, q * q, 0).sum() / y ** 2 for y, q in zip(ys, f)])
        C = np.concatenate([[0], np.cumsum((d[1:] + d[:-1]) / 2 * np.diff(ys))])
        S.append(1 - C / C[-1])
    print('p3_billiard, neck: share of each note above 2, 3, 3.6:', [[round(float(np.interp(y, ys, q)), 4) for y in (2, 3, NECK)] for q in S], flush=True)
    return dict(NY=Y, NX=np.broadcast_to(u, Y.shape), NH=np.array(H), ys=ys, NS=np.array(S))


def prepare(work):
    path = data_path(work, 'p3_billiard_neck.npz')
    if not os.path.exists(path):
        np.savez(path, **neck_data())
    path = data_path(work, 'p3_billiard.npz')
    if os.path.exists(path):
        return
    import maass
    # the universe, resampled evenly in ell = log s
    U = universe(*START, 27.0)
    ell = U[:, 0] - U[0, 0]
    keep = np.concatenate([[True], np.diff(np.maximum.accumulate(ell)) > 1e-9])
    ell, U = ell[keep], U[keep]
    L = np.arange(0, 26.5, 0.01)
    nb = U[:, 1:4] / U[:, 1:4].sum(1, keepdims=True)
    n_i = np.stack([np.interp(L, ell, nb[:, i]) for i in range(3)], 1)
    p_i = np.stack([np.interp(L, ell, U[:, 4 + i] / U[:, 4:7].sum(1)) for i in range(3)], 1)
    b = U[:, 1:4]
    s = np.sqrt(b[:, 0] * b[:, 1] + b[:, 1] * b[:, 2] + b[:, 2] * b[:, 0])
    zx, zy = np.interp(L, ell, b[:, 0] / (b[:, 0] + b[:, 1])), np.interp(L, ell, s / (b[:, 0] + b[:, 1]))
    z = zx + 1j * zy
    # the unfolded arc through the highest folded point between ell = 16 and 24
    fz = np.array([fold(w)[0] for w in z])
    win = (L > 16) & (L < 24)
    k = np.nonzero(win)[0][np.argmax(fz[win].imag)]
    y0, moves = fz[k].imag, fold(z[k])[1]
    same = np.abs(p_i - p_i[k]).max(1) < 1e-9
    k0, k1 = k, k
    while same[k0 - 1]:
        k0 -= 1
    while same[k1 + 1]:
        k1 += 1
    a, q = redo(z[k0 + (k1 - k0) // 8], moves), redo(z[k1 - (k1 - k0) // 8], moves)     # two points of one flight fix the circle
    c = (abs(q) ** 2 - abs(a) ** 2) / (2 * (q.real - a.real))
    r = abs(a - c)
    sg = 1.0 if q.real > a.real else -1.0
    l0 = L[k] - sg * math.atanh((redo(z[k], moves).real - c) / r)
    J = np.arange(int((l0 - 3.4) * 100), int((l0 + 3.4) * 100), 10)
    J = J[(J > 0) & (J < len(L))]
    gap = 0.0
    for j in J:
        w = c + sg * r * math.tanh(L[j] - l0) + 1j * r / math.cosh(L[j] - l0)
        a, q = fold(w)[0], fz[j]
        gap = max(gap, math.acosh(1 + abs(a - q) ** 2 / (2 * a.imag * q.imag)))
    # the wave
    R, c0 = maass.refine(9.5337)
    psi = Wave(R, c0)
    cn = coeffs(R, psi, 100)
    xs, ys = np.linspace(*WX, 760), np.linspace(*WY, 400)
    X, Y = np.meshgrid(xs, ys)
    g = psi(X, Y)
    top = np.abs(g).max()
    v = np.linspace(0, 1, 46) ** 1.1
    u = np.linspace(0, 0.5, 19)
    y0_ = np.sqrt(1 - u ** 2)
    DX = np.broadcast_to(u[None], (46, 19))
    DY = y0_ + (2.55 - y0_) * v[:, None]
    drum = psi(DX, DY) / top
    # the sums over neighbours along the walk
    T = np.linspace(0, 24, 1201)
    wx, wy = zwalk(T)
    here = psi(wx, wy) / top
    sums = np.stack([sum(psi(a, b_) for a, b_ in neighbours(wx, wy, p)) / top for p in (2, 3, 5, 7)])
    notes = [maass.refine(r0)[0] for r0 in NOTES]
    rel = [abs(cn[3] - cn[1] ** 2 + 1), abs(cn[5] - cn[1] * cn[2]), max(abs(cn[2 * p - 1] - cn[1] * cn[p - 1]) for p in (3, 5, 7, 11, 13, 47))]
    lam = np.array([math.sqrt(p) * cn[p - 1] for p in (2, 3, 5, 7)])
    print('p3_billiard: arc r, c, top', r, c, l0, 'gap', gap, '| R', R, 'c2, c3', cn[1], cn[2], 'relations', rel,
          'neighbours', [float(np.abs(sums[k] - lam[k] * here).max()) for k in range(4)], '| max |c_p|',
          max(abs(cn[p - 1]) for p in primes_upto(100)), '| notes', np.round(notes, 6), flush=True)
    np.savez(path, L=L, n=n_i, p=p_i, z=z, fz=fz, arc=np.array([r, c, l0, sg]), gap=gap, wave=(g / top).astype(np.float32), xs=xs, ys=ys, DX=DX,
             DY=DY, drum=drum, cn=cn, T=T, here=here, sums=sums, notes=np.array(notes), R=R)


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p3_billiard.npz')))


@lru_cache(maxsize=1)
def ND():
    return dict(np.load(data_path(workdir(), 'p3_billiard_neck.npz')))


# ================================================================================================================= pieces

def lab(ax, x, y, s, a, color=WHITE, size=22, ha='center', va='center', z=9, **kw):
    if a > 0:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1, a), ha=ha, va=va, zorder=z, **kw)


def flip_arrow(ax, p, q, a, rad=0.5, color=WHITE, lw=2.4, head=18, z=8):
    """The flip, everywhere in the film: one curved double arrow."""
    if a > 0:
        ax.add_patch(mp.FancyArrowPatch(p, q, arrowstyle='<|-|>', mutation_scale=head, lw=lw, color=color, alpha=min(1, a),
                                        connectionstyle=f'arc3,rad={rad}', shrinkA=10, shrinkB=10, zorder=z))


def half_tile(sign=1, top=60.0, n=14):
    y1 = np.geomspace(top, 1.0, n)
    th = np.linspace(math.pi / 2, math.pi / 3, n // 2 + 2)
    y2 = np.geomspace(math.sqrt(3) / 2, top, n)
    z = np.concatenate([1j * y1, np.exp(1j * th)[1:-1], 0.5 + 1j * y2])
    return z if sign > 0 else -z.conj()


@lru_cache(maxsize=None)
def tiles(kind):
    """Half tiles as (distance, complex vertices, colour): 'plane' those that show in the half-plane window, 'disc' those nearest i."""
    rows = []
    z0 = 1.35j if kind == 'plane' else 1j
    cs = range(0, 10) if kind == 'plane' else range(0, 15)
    for c in cs:
        for d in range(-40, 41):
            if math.gcd(c, d) != 1 or (c == 0 and d != 1):
                continue
            a = 1 if c == 0 else (pow(d, -1, c) if c > 1 else 0)
            b = 0 if c == 0 else (a * d - 1) // c
            w = (a * z0 + b) / (c * z0 + d)
            for n in range(-7, 8) if kind == 'plane' else range(-16, 17):
                x, y = w.real + n, w.imag
                dist = math.acosh(1 + (x * x + (y - z0.imag) ** 2) / (2 * y * z0.imag))
                if (abs(x) > 5.2 or y < 0.022) if kind == 'plane' else dist > 5.1:
                    continue
                rows.append((dist, a + n * c, b + n * d, c, d))
    rows.sort()
    A = np.array(rows)
    out = []
    big = A[:, 0] < 3.4
    for sel, n in ((big, 44), (~big, 12)):
        M = A[sel]
        for sign, col in ((1, C_R), (-1, C_L)):
            z = half_tile(sign, n=n)[None]
            out.append((M[:, 0], (M[:, 1:2] * z + M[:, 2:3]) / (M[:, 3:4] * z + M[:, 4:5]), col))
    return out


def tiling(ax, kind, reach, a, tr, fill=1.0, line=0.9, zorder=1):
    """The half tiles within `reach`, their vertices carried by tr (complex -> complex)."""
    if a <= 0:
        return
    for dist, Z, c in tiles(kind):
        k = np.clip((reach - dist) / 0.8, 0, 1)
        on = k > 0
        if on.any():
            w = tr(Z[on])
            m = on.sum()
            fc = np.concatenate([np.broadcast_to(rgb(c), (m, 3)), (k[on] * a * fill)[:, None]], 1)
            ec = np.concatenate([np.broadcast_to(rgb(C_LINE), (m, 3)), (k[on] * a * line)[:, None]], 1)
            ax.add_collection(_PC(np.stack([w.real, w.imag], -1), facecolors=fc, edgecolors=ec, linewidths=0.8, zorder=zorder))


def pline(ax, w, color, a, lw=3.0, z=5, g=True):
    if a <= 0:
        return
    if g:
        glow(ax, w.real, w.imag, color, a, lw=lw, r=2, zorder=z)
    else:
        ax.plot(w.real, w.imag, color=color, lw=lw, alpha=min(1, a), zorder=z, solid_capstyle='round')


def pfill(ax, w, color, a, z=2):
    if a > 0:
        ax.add_patch(mp.Polygon(np.stack([w.real, w.imag], -1), closed=True, fc=color, ec='none', alpha=min(1, a), zorder=z))


# where things sit in the 16 x 9 world, as complex maps from the half-plane
CEN = complex(11.35, 4.45)                          # the round table of beat 1
RAD = 3.55
VIEW = (0.41, 1.36, 3.05)                           # the half-plane window of beat 2: centre and height


def to_disc(z):
    """The table with its three corners evenly spaced: the centre of the triangle goes to the centre, infinity to the top."""
    return CEN + RAD * 1j * (z - RHO) / (z - RHO.conjugate())


def to_plane(z, view=VIEW):
    k = 9 / view[2]
    return complex(8, 4.5) + k * (z - complex(view[0], view[1]))


def bend(z, base, u, view, cen, rad):
    """Between the window `view` of the half-plane (u = 0) and the disc about `base` (u = 1), through Moebius maps: the straight edge
    of the half-plane bends into the rim."""
    d = 2j * base.imag
    k = lerp(9 / view[2], rad / (2 * base.imag), u)
    c = lerp(to_plane(base, view), cen, u)
    return c + k * d * (z - base) / (d + u * (z - base))


def to_rim(z, cen=complex(8, 4.45), rad=3.35, th=0.0):
    """The half-plane as a disc about i: 0 at the bottom, infinity at the top, 1 on the right."""
    return cen + rad * cmath.exp(1j * th) * 1j * (z - 1j) / (z + 1j)


WALLS = (1j * np.geomspace(1e-4, 1e4, 120), 1 + 1j * np.geomspace(1e-4, 1e4, 120), 0.5 + 0.5 * np.exp(1j * np.pi * (1 / (1 + np.geomspace(1e-4, 1e4, 120)))))


def big_triangle():
    return np.concatenate([WALLS[0][::-1], WALLS[2], WALLS[1]])


# ============================================================================================================== beats 0 - 2

def clock(t, B):
    """ell = log s, the time of the billiard."""
    l0 = D()['arc'][2]
    un = cue(B, 2, 'Unfold')                             # at 4.86 and 5.51 it hits a wall: the push and the trade the voice names
    return float(keyed_lin(t, [(0.0, 0.0), (cue(B, 0, 'pushes back') + 0.2, 4.86), (cue(B, 0, 'they trade') + 0.3, 5.51), (un + 0.9, l0 - 3.3), (un + 1.3, l0 - 3.3),
                               (un + 6.0, l0 + 3.1)]))


def keyed_lin(t, keys):
    ts, vs = zip(*keys)
    return np.interp(t, ts, vs)


def at(name, l):
    d = D()
    x = min(max(l * 100, 0), len(d['L']) - 1.001)
    k = int(x)
    return d[name][k] + (d[name][k + 1] - d[name][k]) * (x - k)


def box(ax, t, l, cx, cy, sc, a, names=1.0, stars=1.0):
    """The universe: a box of galaxies whose three sides are the three scale factors."""
    if a <= 0:
        return
    n, p = at('n', l), at('p', l)
    Ls = np.exp(KAPPA * (1 / 3 - n))
    R = rot3(0.62 + 0.10 * math.sin(0.23 * t), 0.42)
    persp = 0.055

    def P(v):
        q = np.asarray(v, float) * Ls @ R.T
        f = 1 / (1 - persp * q[..., 2:3])
        return cx + sc * q[..., 0] * f[..., 0], cy + sc * q[..., 1] * f[..., 0], q[..., 2]

    cols = [mix('#9fb0cc', c, names) for c in DIRS]
    # galaxies
    g = np.linspace(-0.8, 0.8, 5)
    G = np.stack(np.meshgrid(g, g, g, indexing='ij'), -1).reshape(-1, 3)
    x, y, z = P(G)
    dz = (z - z.min()) / (np.ptp(z) + 1e-9)
    ax.scatter(x, y, s=stars * (10 + 26 * dz), c='#cfd8ea', alpha=None, lw=0, zorder=4, edgecolors='none',
               facecolors=np.column_stack([np.broadcast_to(rgb('#cfd8ea'), (len(x), 3)), a * (0.25 + 0.6 * dz)]))
    # faces and edges
    for ax_i in range(3):
        j, k = (ax_i + 1) % 3, (ax_i + 2) % 3
        for sj in (-1, 1):
            for sk in (-1, 1):
                e = np.zeros((2, 3))
                e[:, j], e[:, k], e[0, ax_i], e[1, ax_i] = sj, sk, -1, 1
                x, y, z = P(e)
                front = z.mean() > -0.05 * Ls.max() or True
                b = 0.45 + 0.55 * (z.mean() > 0)
                glow(ax, x, y, cols[ax_i], a * b, lw=3.6, r=2, zorder=5 if z.mean() > 0 else 3)
    # which way each side is going: the one with the negative exponent stretches
    for i in range(3):
        for s in (-1, 1):
            u, v = np.zeros(3), np.zeros(3)
            m = min(1.0, abs(p[i]) * 1.4 + 0.25)
            base, tip = 1 + 0.16 / Ls[i], 1 + (0.16 + 0.62 * m) / Ls[i]
            u[i], v[i] = s * base, s * tip
            if p[i] > 0:
                u, v = v, u
            x, y, z = P(np.stack([u, v]))
            arrow(ax, x[0], y[0], x[1], y[1], a * (0.95 if s > 0 or True else 0.5), cols[i], lw=4.2 if p[i] < 0 else 2.6, head=24 if p[i] < 0 else 15,
                  zorder=6)


def part_universe(fig, t, B):
    if t > B.s(3) + 1.6:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=1)
    d = D()
    l = clock(t, B)
    r2, c2, l0, sg = d['arc']
    k = min(int(l * 100), len(d['L']) - 1)
    s2, fo, un_ = t - B.s(2), t - cue(B, 2, 'the table folds'), t - cue(B, 2, 'Unfold')
    # the box, first alone, then beside the table
    m = ease((t - B.e(0) + 0.9) / 1.8)
    s0 = t - B.s(0)
    ba = ease((s0 - 1.5) / 0.7) * (1 - ease((fo - 0.1) / 1.0))
    back = 1 + 0.20 * (1 - ease((s0 - 2.4) / 3.0))
    if s0 < 2.6:                                                     # the table and the ball the last section left; the box comes out of the ball
        first = 1 - ease((s0 - 1.7) / 0.7)
        q = 8 + 4.5j + 5.2 * (half_tile(1, n=60, top=16.0) - complex(0.25, 1.45))
        pfill(ax, q, F_FRONT, 0.92 * first, z=2)
        pline(ax, q[59:91], YELLOW, first, lw=3.6, z=3, g=False)
        pline(ax, q[:60], '#a9bbd8', first, lw=2.4, z=3, g=False)
        pline(ax, q[90:], WHITE, first, lw=2.4, z=3, g=False)
        w = complex(at('fz', l))
        bx, by = 8 + 5.2 * (w.real - 0.25), 4.5 + 5.2 * (w.imag - 1.45)
        go = ease((s0 - 1.3) / 0.8)
        glowdot(ax, lerp(bx, 8.0, go), lerp(by, 4.65, go), GOLD, first, ms=16 + 60 * go, zorder=7)
        back *= lerp(0.15, 1.0, ease((s0 - 1.5) / 0.9))
    box(ax, t, l, lerp(8.0, 3.95, m), lerp(4.65, 4.6, m), lerp(1.45, 1.22, m) * back, ba, names=1 - ease((s2 - 0.3) / 1.4))
    lab(ax, 15.4, 1.12, 'sizes on a log scale, the overall shrinking taken out', B.q(0, 3.6, 0.8) * (1 - B.q(1, 0.0, 0.8)), GREY, 20, ha='right')
    ta = B.q(1, 0.2, 1.0)
    if ta <= 0:
        return
    # the round table, folded to one sixth, carried to the half-plane, unfolded
    u = ease((un_ + 1.0) / 1.6)
    tr = lambda z: bend(z, RHO, 1 - u, VIEW, CEN, RAD)
    six = ease((fo + 1.1) / 1.2)
    big = ta * (1 - ease((fo - 0.2) / 1.1))
    if big > 0:
        pfill(ax, tr(big_triangle()), '#1b2740', 0.95 * big, z=1.5)
        ax.add_patch(mp.Circle((CEN.real, CEN.imag), RAD, fill=False, ec=GREY, lw=1.2, alpha=0.45 * big, zorder=1.4))
        p = at('p', l)
        nn = at('n', l)
        for i in range(3):
            hit = math.exp(-(nn[i] / 0.035) ** 2)
            pline(ax, tr(WALLS[i]), mix('#9fb0cc', DIRS[i], 1 - ease((s2 - 0.3) / 1.4)), big, lw=4.5 + 7 * hit, z=3)
        # the trail in the round table
        j0 = max(0, k - 330)
        w = tr(d['z'][j0:k + 1:2])
        if len(w) > 2:
            al = np.linspace(0, 1, len(w) - 1) ** 1.2 * 0.9 * big
            ax.add_collection(LineCollection(np.stack([np.stack([w.real, w.imag], -1)[:-1], np.stack([w.real, w.imag], -1)[1:]], 1),
                                             colors=np.column_stack([np.broadcast_to(rgb(GOLD), (len(al), 3)), al]), linewidths=2.6, zorder=4))
        b = tr(complex(at('z', l)))
        glowdot(ax, b.real, b.imag, GOLD, big, ms=15, zorder=7)
    if six > 0:
        arcs = [0.5 + 1j * np.geomspace(0.5, 1e4, 90), np.exp(1j * np.linspace(math.pi / 2, 1e-3, 90)), 1 + np.exp(1j * np.linspace(math.pi / 2, math.pi - 1e-3, 90))]
        ma = six * (1 - ease((fo - 0.6) / 0.9))
        for w in arcs:
            pline(ax, tr(w), WHITE, 0.8 * ma, lw=1.8, z=3.2, g=False)
    # the half tile
    ha = ease((fo + 0.2) / 1.0) * ta
    un = ease((un_ - 0.5) / 0.5)
    fade3 = 1 - ease((t - B.s(3)) / 0.6)
    if ha > 0:
        reach = 7.0 * ease((un_ - 0.6) / 2.0)
        tiling(ax, 'plane', reach, un * fade3, to_plane, line=0.8)
        q = half_tile(1, n=60, top=400.0)
        pfill(ax, tr(q), F_FRONT, 0.50 * ha * fade3, z=2)
        pline(ax, tr(q), '#a9c6f0', 0.9 * ha * fade3, lw=2.2, z=3, g=False)
        # the folded ball and its zigzag
        j0 = max(0, k - 330)
        kk = np.arange(j0, k + 1, 1)
        w = tr(d['fz'][kk])
        if len(w) > 3:
            al = np.linspace(0, 1, len(w) - 1) ** 1.2 * 0.9 * ha * fade3
            ax.add_collection(LineCollection(np.stack([np.stack([w.real, w.imag], -1)[:-1], np.stack([w.real, w.imag], -1)[1:]], 1),
                                             colors=np.column_stack([np.broadcast_to(rgb(GOLD), (len(al), 3)), al]), linewidths=2.4, zorder=4))
        b = tr(complex(at('fz', l)))
        glowdot(ax, b.real, b.imag, GOLD, ha * fade3, ms=14, zorder=7)
    if un > 0:
        ax.plot([0, 16], [to_plane(0j).imag] * 2, color=GREY, lw=1.4, alpha=0.8 * un * fade3, zorder=3)
        g = lambda x: c2 + sg * r2 * np.tanh(x - l0) + 1j * r2 / np.cosh(x - l0)
        full = ease((un_ - 5.4) / 1.2)
        xs = np.linspace(l0 - 3.3, l, 200)
        if full > 0:
            xs = np.linspace(l0 - 3.3 - 4 * full, l + 4 * full, 260)
        pline(ax, to_plane(g(xs)), YELLOW, un * fade3, lw=3.2, z=5)
        w = complex(g(l))
        # the tile it is in
        q = unmove(half_tile(1, n=50, top=200.0), fold(w)[1])
        pfill(ax, to_plane(q), F_FRONT, 0.45 * un * fade3 * (1 - full), z=2)
        b = to_plane(w)
        glowdot(ax, b.real, b.imag, YELLOW, un * fade3 * (1 - full), ms=14, zorder=7)


# ================================================================================================================== beat 3

def ring(ax, a_size, a, th=0.0, color=BLUE, z=6):
    """A small round universe of size a_size (any sign) outside the rim, at its place."""
    if a <= 0:
        return
    w = to_rim(complex(a_size, 0), th=th) if abs(a_size) < 1e6 else to_rim(1e6j, th=th)
    cen = complex(8, 4.45)
    r = 0.07 + 0.46 * (2 / math.pi * math.atan(abs(a_size))) ** 1.3
    p = cen + (w - cen) * (1 + (0.24 + r) / 3.35)
    for k in range(6):
        f = k / 5
        ax.add_patch(mp.Circle((p.real - 0.26 * r * f, p.imag + 0.28 * r * f), r * (1 - 0.74 * f), color=mix(mix(color, BG, 0.45), mix(color, WHITE, 0.35), f),
                               alpha=a if k == 0 else 0.55 * a, lw=0, zorder=z))
    return w, p


def part_mirror(fig, t, B):
    a = B.q(3, 0.0, 0.5) * (1 - B.q(4, 0.0, 0.9))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    s = t - B.s(3)
    c_mir, c_bang, c_rim, c_one, c_an, c_both = (cue(B, 3, f) for f in ('a mirror image', 'the Bang', 'Use the rim', 'One edge', 'another trades', 'Both'))
    u = ease((s - 0.1) / 1.7)
    spin = math.pi * by(t, c_both + 0.2, 2.0)
    tr = (lambda z: bend(z, 1j, u, VIEW, complex(8, 4.45), 3.35)) if u < 1 else (lambda z: to_rim(z, th=spin))
    tiling(ax, 'disc', 7.0, a, tr, line=0.8)
    ax.add_patch(mp.Circle((8, 4.45), 3.35, fc='#1a2740', ec='none', alpha=a * ease((s - 1.2) / 0.6), zorder=0.9))
    q = half_tile(1, n=60, top=400.0)
    pfill(ax, tr(q), F_FRONT, 0.55 * a, z=2)
    rim = B.q(3, 1.0, 0.7) * a
    th = np.linspace(0, 2 * math.pi, 240)
    ax.plot(8 + 3.35 * np.cos(th), 4.45 + 3.35 * np.sin(th), color=GREY, lw=2.0, alpha=0.9 * rim, zorder=3)
    # the sizes around the rim: our sheet on the right, its mirror image on the left
    go, mi = by(t, B.s(3) + 1.1, 1.3), by(t, c_mir + 0.2, 1.3)
    A = 0.42
    for k, sz in enumerate(np.tan(np.linspace(0.07, 0.86, 8) * math.pi / 2)):
        rule = math.exp(-((t - c_rim - 0.3 - 0.26 * k) / 0.22) ** 2)          # read off as sizes, from the Bang up
        f = a * (0.62 + 0.38 * rule) * (1 - 0.45 * by(t, c_both - 0.3))
        ring(ax, sz, f * min(1.0, max(0.0, go * 8 - k)), color=mix(BLUE, WHITE, 0.7 * rule), z=4)
        ring(ax, -sz, f * min(1.0, max(0.0, mi * 8 - k)), color=mix(PURPLE, WHITE, 0.7 * rule), z=4)
    lab(ax, 8.0, 0.72, 'the Bang', rim * by(t, c_bang - 0.2), WHITE, 26)
    lab(ax, 8.0, 8.17, 'endless size', rim * by(t, c_rim + 1.6), WHITE, 24)
    glowdot(ax, 8.0, 4.45 - 3.35, WHITE, rim * by(t, c_bang - 0.2), ms=10)
    lab(ax, 13.2, 6.6, 'our side', rim * by(t, B.s(3) + 1.3), BLUE, 26)
    lab(ax, 2.8, 6.6, 'the mirror side', rim * by(t, c_mir + 0.2), PURPLE, 26)
    # the two edges and what they do to one universe
    e1 = by(t, c_one - 0.1) * (1 - 0.6 * by(t, c_an)) * a
    e2 = by(t, c_an - 0.1) * a
    fin = by(t, c_both - 0.2, 0.5)
    pline(ax, tr(1j * np.geomspace(1, 1e4, 80)), YELLOW, e1 * (1 - fin), lw=4.5, z=5)
    pline(ax, tr(np.exp(1j * np.linspace(math.pi / 2, math.pi / 3, 40))), YELLOW, e2 * (1 - fin), lw=4.5, z=5)
    pline(ax, tr(1j * np.geomspace(1e-4, 1e4, 120)), YELLOW, 0.45 * e1 * (1 - fin), lw=1.8, z=4.8, g=False)
    pline(ax, tr(np.exp(1j * np.linspace(1e-3, math.pi - 1e-3, 120))), YELLOW, 0.45 * e2 * (1 - fin), lw=1.8, z=4.8, g=False)
    m1, m2 = by(t, c_one + 0.6, 1.9), by(t, c_an + 0.2, 1.6)
    hero = rim * by(t, c_one - 0.7)
    # the whole ruler goes with it: each size to its image, first through the Bang, then large for small
    for x0, x1, mm in ((lambda v: v, lambda v: -v, m1), (lambda v: -v, lambda v: -1 / v, m2)):
        if 0 < mm < 1:
            for sz in np.tan(np.linspace(0.07, 0.86, 8) * math.pi / 2):
                (_, p), (_, q_) = ring(ax, x0(sz), 1e-9), ring(ax, x1(sz), 1e-9)
                rr = [0.07 + 0.46 * (2 / math.pi * math.atan(abs(f(sz)))) ** 1.3 for f in (x0, x1)]
                e = p + (q_ - p) * mm
                ax.plot([p.real, e.real], [p.imag, e.imag], color=YELLOW, lw=1.2, alpha=0.35 * a * math.sin(math.pi * mm), zorder=5)
                ax.add_patch(mp.Circle((e.real, e.imag), lerp(rr[0], rr[1], mm), color=mix(BLUE, PURPLE, mm) if mm is m1 else PURPLE, alpha=0.75 * a * min(1, 5 * mm, 5 * (1 - mm)),
                                       lw=0, zorder=6))
    ring(ax, A, hero, color=GOLD, z=7)
    # the mirror moves along the straight line between the two places
    if m1 > 0:
        (_, p0), (_, p1), (_, p2) = ring(ax, A, 1e-9), ring(ax, -A, 1e-9), ring(ax, -1 / A, 1e-9)
        ring(ax, -A, hero * ease((m1 - 0.8) / 0.2), color=PURPLE, z=7)
        ring(ax, -1 / A, hero * ease((m2 - 0.8) / 0.2), color=GOLD, z=7)
        for p, q_, mm in ((p0, p1, m1), (p1, p2, m2)):
            if 0 < mm:
                e = p + (q_ - p) * mm
                fa = hero * (1 - fin)
                ax.plot([p.real, e.real], [p.imag, e.imag], color=YELLOW, lw=2.2, alpha=0.9 * fa, zorder=6, ls=(0, (4, 3)))
        ff = by(t, c_both) * a
        flip_arrow(ax, (p0.real, p0.imag), (p2.real, p2.imag), ff, rad=0.22, lw=3.2, head=26)
        lab(ax, 9.55, 5.55, 'flip', ff, WHITE, 30)


# ================================================================================================================== beat 4

DRUMV = (0.0, 1.38, 3.05)


def wave_map(ax, amp, a, reach=None, view=DRUMV, clip=None, z=1):
    """The wave on the half-plane window as colour, `amp` its size at this instant."""
    if a <= 0:
        return
    d = D()
    g = d['wave'] * amp
    im = WAVE(np.clip(0.5 + 0.5 * np.sign(g) * np.abs(g) ** 0.75, 0, 1))
    al = np.full(g.shape, a)
    if reach is not None:
        al = al * np.clip((reach - d_from()) / 0.5, 0, 1)
    im[..., 3] = al
    x0, x1 = to_plane(complex(WX[0], 0), view).real, to_plane(complex(WX[1], 0), view).real
    y0, y1 = to_plane(complex(0, WY[0]), view).imag, to_plane(complex(0, WY[1]), view).imag
    h = ax.imshow(im, extent=(x0, x1, y0, y1), origin='lower', interpolation='bilinear', zorder=z, aspect='auto')
    if clip is not None:
        h.set_clip_path(mp.Polygon(np.stack([clip.real, clip.imag], -1), closed=True, transform=ax.transData))
    return h


@lru_cache(maxsize=1)
def d_from():
    """Hyperbolic distance of each pixel from a point of the half tile."""
    d = D()
    X, Y = np.meshgrid(d['xs'], d['ys'])
    return np.arccosh(1 + ((X - 0.25) ** 2 + (Y - 1.35) ** 2) / (2 * Y * 1.35))


def drum(ax, amp, a, flat, cx, cy, sc, view=DRUMV, frame=1.0):
    """The half tile as a skin held at its walls, height = the wave; flat = 1 lies in the plane of the picture. Returns the projection."""
    d = D()
    roll, tilt, yaw = -math.pi / 2 * (1 - flat), -0.95 * (1 - flat), 0.16 * (1 - flat)
    ca, sa = math.cos(roll), math.sin(roll)
    R = rot3(yaw, tilt) @ np.array([[ca, -sa, 0], [sa, ca, 0], [0, 0, 1]])
    S = Scene3(R, cx, cy, sc)
    P = lambda x, y, h=0.0: np.stack([x - 0.25, y - 1.70, h * np.ones_like(x)], -1)
    if a > 0:
        H = d['drum'] * amp * 0.40 * (1 - flat)
        g = 0.25 * (d['drum'][:-1, :-1] + d['drum'][1:, 1:] + d['drum'][:-1, 1:] + d['drum'][1:, :-1]) * amp
        col = WAVE(np.clip(0.5 + 0.5 * np.sign(g) * np.abs(g) ** 0.75, 0, 1))[..., :3]
        S.surface(d['DX'] - 0.25, d['DY'] - 1.70, H, WHITE, colors=np.maximum(col, 0.10), ambient=lerp(0.55, 1.0, flat), spec=0.35 * (1 - flat))
        S.draw(ax, a=a, zorder=4)
        n = 60
        ys, yh, xs = np.geomspace(1.0, 2.55, n), np.geomspace(math.sqrt(3) / 2, 2.55, n), np.linspace(0, 0.5, 24)
        for x, y in ((np.zeros(n), ys), (np.full(n, 0.5), yh), (xs, np.sqrt(1 - xs ** 2))):
            q = S.project(P(x, y))
            near = q[:, 2].mean() > 0
            glow(ax, q[:, 0], q[:, 1], '#dfe7f5', a * frame, lw=3.2, r=2, zorder=5 if near else 3)
    return lambda x, y: S.project(P(x, y))


OM = 4.2


def note(t, B):
    """The height of the note at time t, for beats 4 to 6: steady, except while the ghost of beat 5 is off the line."""
    return math.cos(OM * (t - B.s(4)))


DRUM0 = (8.2, 4.35, 6.6)                                    # where the drum stands: centre and scale


def part_wave(fig, t, B):
    a = B.q(4, 0.0, 0.8) * (1 - B.q(5, -0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    s, cf = t - B.s(4), cue(B, 4, 'Fold out') - B.s(4)
    flat = ease((s - cf) / 1.2)
    amp = note(t, B) * ease((s - 1.3) / 0.8)
    k = 9 / DRUMV[2]
    p = to_plane(complex(0.25, 1.70), DRUMV)
    come = ease(s / 1.3)
    da = ease((s - 1.0) / 0.5) * (1 - ease((s - cf - 1.3) / 0.5)) * (1 - B.q(5, -0.1, 0.8))
    if da > 0 or come < 1:
        at_ = drum(ax, amp, da, flat, lerp(DRUM0[0], p.real, flat), lerp(DRUM0[1], p.imag, flat), lerp(DRUM0[2], k, flat))
        if s < 1.6:                                                # the triangle leaves the round table and lies down as the skin
            z = half_tile(1, n=60, top=2.55)
            q = at_(z.real, z.imag)
            w0 = to_rim(half_tile(1, n=60, top=400.0), th=math.pi)
            w = w0 + (q[:, 0] + 1j * q[:, 1] - w0) * come
            pfill(ax, w, F_FRONT, 0.75 * (1 - ease((s - 1.0) / 0.5)), z=3.5)
    sp = ease((s - cf - 1.0) / 2.2)
    if sp > 0:
        wave_map(ax, amp, a * ease((s - cf - 1.0) / 0.4), reach=0.4 + 6.5 * sp)
        tiling(ax, 'plane', 7.0 * sp, a, lambda z: to_plane(z, DRUMV), fill=0.0, line=0.55, zorder=3)
        ax.plot([0, 16], [to_plane(0j, DRUMV).imag] * 2, color=GREY, lw=1.4, alpha=0.8 * a, zorder=3)


# ================================================================================================================== beat 5

def ghost(t, c):
    """How far the ghost note is moved off the line one half; c: when the voice says it swells, dies away, and is pinned."""
    c0, c1, c2 = c
    return keyed(t, [(c0 - 0.5, 0.0), (c0 - 0.1, 0.33), (c1 - 0.2, 0.33), (c1 + 0.05, 0.0), (c1 + 0.1, 0.0), (c1 + 0.4, -0.34), (c2 + 0.5, -0.34), (c2 + 0.9, 0.0)])


@lru_cache(maxsize=4)
def swell(c, t1):
    """The size of the note: its logarithm grows at the rate of the distance from the line."""
    ts = np.arange(c[0] - 10.0, t1 + 4, 1 / 60)
    dv = np.array([ghost(x, c) for x in ts])
    return ts, np.exp(np.cumsum(2.4 * dv / 60))


def skin(ax, k, amp, a, cx, cy, sc, top, hold=0.0):
    """The table as a skin, laid on its side with its neck to the right, up to the height `top`: note number k (between two whole numbers, a blend)
    at the size amp. Returns the projection."""
    d = ND()
    ca, sa = math.cos(-math.pi / 2), math.sin(-math.pi / 2)
    S = Scene3(rot3(0.16, -0.95) @ np.array([[ca, -sa, 0], [sa, ca, 0], [0, 0, 1]]), cx, cy, sc)
    P = lambda x, y, h=0.0: S.project(np.stack([x - 0.25, y - 1.70, h * np.ones_like(x)], -1))
    if a > 0:
        q = int(k)
        H = lerp(d['NH'][q], d['NH'][min(q + 1, len(d['NH']) - 1)], k - q) * amp
        m = max(4, int(np.searchsorted(d['NY'][:, 0], top)))
        X, Y, H = d['NX'][:m], d['NY'][:m], H[:m]
        g = 0.25 * (H[:-1, :-1] + H[1:, 1:] + H[:-1, 1:] + H[1:, :-1])
        col = WAVE(np.clip(0.5 + 0.5 * np.sign(g) * np.abs(g) ** 0.75, 0, 1))[..., :3]
        S.surface(X - 0.25, Y - 1.70, 0.40 * H, WHITE, colors=np.maximum(col, 0.10), ambient=0.55, spec=0.35)
        S.draw(ax, a=a, zorder=4)
        n = 60
        for x, y in ((np.zeros(n), np.geomspace(1.0, top, n)), (np.full(n, 0.5), np.geomspace(math.sqrt(3) / 2, top, n)),
                     (np.linspace(0, 0.5, 24), np.sqrt(1 - np.linspace(0, 0.5, 24) ** 2))):
            q = P(x, y)
            glow(ax, q[:, 0], q[:, 1], '#dfe7f5', a, lw=3.2 * min(1.0, sc / 3.0) ** 0.5, r=2, zorder=5 if q[:, 2].mean() > 0 else 3)
            glow(ax, q[:, 0], q[:, 1], YELLOW, a * hold, lw=5.5, r=3, zorder=6)
    return P


ST = ((2.30, 5.15), (6.05, 5.15), (9.85, 5.15), (13.85, 5.15))   # beat 6: where the four stages of the road stand


def part_half(fig, t, B):
    """Beat 5; the skin and the line of the notes stay for beat 6 and shrink into the last two stages of its road."""
    a = B.q(5, 0.0, 0.9) * (1 - B.q(7, -0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    b = B.s(5)
    c_nar, c_slow, c_sw, c_die, c_pin, c_neck = (cue(B, 5, f) for f in ('too narrow', 'a slow note', 'none can swell', 'or die', 'That pins', 'And no note'))
    c_neck -= 0.35
    ts, E = swell((c_sw, c_die, c_pin), B.e(6))
    f = lambda x: np.interp(x, ts, E) * np.cos(OM * (x - B.s(4)))
    off = ghost(t, (c_sw, c_die, c_pin))
    col = mix(GOLD, RED, min(1, abs(off) / 0.2))
    s = t - b
    go = ease((t - B.s(6) - 0.05) / 1.1)                                             # to the road
    r5 = a * (1 - ease((t - B.s(6) + 0.1) / 0.6))                                    # what belongs to beat 5 alone
    ne = ease((t - c_neck) / 1.0)                                                    # the eye draws back along the neck
    hold = ease((s - 0.1) / 0.5) * (1 - ease((s - 1.7) / 0.6))                       # the walls light up: nothing gets through
    step = [c_neck + 1.0 + 0.42 * k for k in range(6)]
    k = sum(ease((t - x) / 0.34) for x in step)                                      # one note after another, higher and higher
    k = lerp(k, 0.0, go)
    sc = lerp(lerp(4.6, 3.0, ne), 1.62, go)
    at_ = skin(ax, k, float(f(t)) * 0.75, a, lerp(lerp(4.85, 3.40, ne), ST[2][0] + 0.0, go), lerp(lerp(5.0, 5.35, ne), ST[2][1], go), sc, lerp(2.55, NECK, ne * (1 - go)), hold)
    na = by(t, c_nar - 0.4, 0.5) * (1 - by(t, c_sw - 0.4, 0.5)) * r5                      # how narrow the table is
    if na > 0:
        q = at_(np.array([0.02, 0.48]), np.array([2.0, 2.0]))
        ax.add_patch(mp.FancyArrowPatch(tuple(q[0, :2]), tuple(q[1, :2]), arrowstyle='<|-|>', mutation_scale=20, lw=3.2, color=WHITE, alpha=na,
                                        shrinkA=0, shrinkB=0, zorder=8))
        lab(ax, q[:, 0].mean() + 0.22, q[:, 1].mean() + 0.02, 'too narrow', na, WHITE, 24, ha='left')
    # its history
    x0, x1, y0 = 0.9, 8.6, 1.95
    ha = r5 * (1 - ne)
    if ha > 0:
        xs = np.linspace(t - 5.0, t, 400)
        X = x1 - (t - xs) * (x1 - x0) / 5.0
        ax.plot([x0, x1], [y0, y0], color=DIM, lw=1.2, alpha=ha)
        glow(ax, X, y0 + 0.40 * f(xs), col, ha, lw=2.8, r=2)
        glowdot(ax, x1, y0 + 0.40 * float(f(t)), col, ha, ms=11)
    # under the neck: how much of each note lies farther up. Every one comes down to nothing
    nk = ne * r5
    if nk > 0:
        d = ND()
        m = (d['ys'] > 0.9) & (d['ys'] <= NECK)
        X = at_(np.full(m.sum(), 0.25), d['ys'][m])[:, 0]
        yb, h = 1.55, 1.75
        ax.plot([X[0], X[-1] + 0.35], [yb, yb], color=DIM, lw=1.4, alpha=nk)
        for q in range(7):
            v = 1.0 if q == 0 else ease((t - step[q - 1]) / 0.34)
            new = max(0.0, 1 - abs(k - q))
            glow(ax, X, yb + h * d['NS'][q][m], mix(DIM, GOLD, 0.35 + 0.65 * new), nk * v * (0.55 + 0.45 * new), lw=1.8 + 1.6 * new, r=2 if new > 0.3 else 0)
        lab(ax, X[-1] + 0.35, yb + 1.55, 'how much of it\nlies farther up', nk * by(t, c_neck + 0.8), GREY, 22, ha='right')
        q = at_(np.array([0.5, 0.5]), np.array([2.75, NECK]))
        w = at_(np.array([0.25, 0.25]), np.array([NECK - 0.02, NECK + 0.28]))
        lab(ax, q[0, 0], q[0, 1] + 1.75, 'the neck, without end', nk * by(t, c_neck + 0.5), WHITE, 24)
        arrow(ax, w[0, 0], w[0, 1], w[1, 0], w[1, 1], nk * by(t, c_neck + 0.5), WHITE, lw=3, head=22)
        lab(ax, X[0], yb - 0.42, 'one bound for every note: proved', nk * by(t, cue(B, 5, 'however high') - 0.1), GREEN, 24, ha='left')
    # the plane of its two numbers
    d = D()
    cx, w, yb, yt = lerp(11.9, ST[3][0], go), lerp(1.45, 0.78, go), lerp(1.35, ST[3][1] - 1.35, go), lerp(7.95, ST[3][1] + 1.35, go)
    ms = lerp(1.0, 0.62, go)
    gy = lambda g: yb + (yt - yb) * g / 21.0
    ax.add_patch(mp.Rectangle((cx - w, yb), 2 * w, yt - yb, fc='#161d2e', ec='none', alpha=a, zorder=1))
    for x, s_ in ((cx - w, '0'), (cx + w, '1')):
        ax.plot([x, x], [yb, yt], color=DIM, lw=1.4, alpha=a)
        lab(ax, x, yb - 0.32, s_, r5, GREY, 24)
    glow(ax, [cx, cx], [yb, yt], YELLOW, a, lw=3.0, r=2, zorder=2)
    # a slow note has a small real eigenvalue: its two numbers part along the bottom, off the line. The table's width bars that whole zone
    part = by(t, c_slow - 0.4, 0.7)
    bar = by(t, c_slow + 0.5, 0.9)
    sa = by(t, c_slow - 0.5, 0.3) * (1 - bar) * a
    if sa > 0:
        for sg in (-1, 1):
            glowdot(ax, cx + sg * 0.62 * w * part, yb, RED, sa, ms=13)
        ax.plot([cx - 0.62 * w * part, cx + 0.62 * w * part], [yb, yb], color=RED, lw=2.4, alpha=sa, zorder=4)
        lab(ax, cx + w + 0.2, yb + 0.25, 'a slow note', sa * part, RED, 22, ha='left')
    if bar > 0:
        top = yb + (gy(math.sqrt(4 * math.pi ** 2 - 0.25)) - yb) * bar
        ax.add_patch(mp.Rectangle((cx - w, yb), 2 * w, top - yb, fc=mix(BG, RED, 0.30), ec='none', alpha=0.95 * a, zorder=3))
        ax.plot([cx - w, cx + w], [top, top], color=RED, lw=2.2, alpha=a, zorder=3.1)
        lab(ax, cx + w + 0.2, yb + 0.95, "doesn't fit", bar * r5 * (1 - ne), GREY, 22, ha='left')
    lab(ax, cx, yb - 0.32, '½', a, YELLOW, lerp(28, 24, go))
    gx = cx + 2 * w * off
    rest = d['notes'][0]
    if abs(off) > 0.01:
        glowdot(ax, cx, gy(rest), GOLD, 0.35 * a, ms=9, r=1)
        ax.plot([cx, gx], [gy(rest)] * 2, color=col, lw=2, alpha=0.8 * a, zorder=4)
    glowdot(ax, gx, gy(rest), col, a, ms=14 * ms)
    for q, g in enumerate(d['notes'][1:]):
        v = by(t, c_pin + 0.9 + 0.13 * q, 0.4)
        glowdot(ax, cx, gy(g), GOLD, a * v, ms=12 * ms)
    if nk > 0:                                                                       # the one that is sounding
        ax.plot([cx], [np.interp(k, range(7), [gy(g) for g in d['notes']])], 'o', ms=24, mfc='none', mec=WHITE, mew=2.6, alpha=nk, zorder=8)
    wa = ease(abs(off) / 0.3) * r5
    lab(ax, cx + w + 0.2, gy(rest) + 0.2, 'swells' if off > 0 else 'dies away', wa, RED, 24, ha='left')
    lab(ax, cx + w + 0.2, gy(rest) - 0.62, 'only with\na leak', wa, GREY, 24, ha='left')
    lab(ax, cx + w + 0.2, gy(16.0), 'the notes', by(t, c_pin + 1.0, 0.5) * r5, GOLD, 24, ha='left')


# ================================================================================================================== beat 6

def part_road(fig, t, B):
    """The road in one picture: Einstein's box, the ball on the table, the wave, its notes. One theorem holds all four stages; it is about one point of
    space; and one link, from the ball to the wave, is a choice."""
    a = B.q(6, 0.3, 0.8) * (1 - B.q(7, -0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2.5)
    c_ein, c_not, c_one, c_qg, c_pt, c_ch, c_how = (cue(B, 6, f) for f in ("from Einstein's", 'to these notes', 'is now one', 'quantum gravity', 'at a single', 'once you choose', 'how to make'))
    d = D()
    l = 2.0 + 0.85 * (t - B.s(6))
    box(ax, t, l, *ST[0], 0.55, a, names=1.0, stars=0.25)
    # the ball on the half tile: the same solution
    z = half_tile(1, n=60, top=2.35)
    put = lambda q: complex(*ST[1]) + 1.65 * (q - complex(0.25, 1.62))
    pfill(ax, put(z), F_FRONT, 0.40 * a, z=2)
    pline(ax, np.append(put(z), put(z)[:1]), '#dfe7f5', a, lw=2.4, z=3, g=False)
    n = int(l * 100)
    w = put(d['fz'][max(0, n - 330):n + 1:2])
    al = np.linspace(0, 1, len(w) - 1) ** 1.2 * 0.9 * a
    P = np.stack([w.real, w.imag], -1)
    ax.add_collection(LineCollection(np.stack([P[:-1], P[1:]], 1), colors=np.column_stack([np.broadcast_to(rgb(GOLD), (len(al), 3)), al]), linewidths=2.2, zorder=4))
    q = put(complex(at('fz', l)))
    glowdot(ax, q.real, q.imag, GOLD, a, ms=12, zorder=7)
    # the links, lit by a light that goes from the first stage to the last
    G = ((3.85, 5.15), (6.95, 8.05), (11.70, 12.80))
    run = min(1.0, max(0.0, (t - c_ein + 0.1) / (c_not + 0.75 - c_ein)))
    y = ST[0][1]
    X = lerp(ST[0][0], ST[3][0], run)
    ch = by(t, c_ch, 0.5)
    for i, (x0, x1) in enumerate(G):
        lit = ease((X - x0) / (x1 - x0))
        c = mix(GREEN, YELLOW, ch) if i == 1 else GREEN
        ax.plot([x0, x1], [y, y], color=GREY, lw=2, alpha=0.5 * a, ls=(0, (2, 3)), zorder=3)
        if lit > 0:
            pulse = 1 + (0.45 * ch * (1 + math.sin(6 * (t - c_ch))) if i == 1 else 0)
            arrow(ax, x0, y, x0 + (x1 - x0) * lit, y, a, c, lw=4.2 * pulse, head=26, zorder=5)
    if 0 < run < 1:
        glowdot(ax, X, y, WHITE, a * math.sin(math.pi * run) ** 0.3, ms=15, zorder=8)
    first = 1 - by(t, c_one + 0.2)
    lab(ax, ST[0][0], 3.05, "Einstein's equations", a * by(t, c_ein) * first, WHITE, 24)
    lab(ax, ST[3][0], 3.05, 'the notes', a * by(t, c_not) * first, GOLD, 24)
    for i, name in ((1, 'a ball'), (2, 'a wave')):
        lab(ax, ST[i][0], 3.05, name, a * by(t, c_ein + 0.5 * i) * (first + (1 - first) * ch), WHITE, 24)
    # one theorem round all of it
    fr = by(t, c_one, 1.1)
    if fr > 0:
        x0, x1, y0, y1 = 0.62, 15.38, 2.62, 7.30
        FX, FY = partial([8, x1, x1, x0, x0, 8], [y1, y1, y0, y0, y1, y1], fr)
        glow(ax, FX, FY, GREEN, a, lw=3.2, r=2, zorder=6)
        lab(ax, 8, 7.85, 'one theorem', a * by(t, c_one + 0.3), GREEN, 30)
    # space as a field of points; the theorem stands over one of them
    sp = by(t, c_pt - 0.5, 0.8) * a
    if sp > 0:
        for r in range(3):
            y_, u = 0.98 + 0.42 * r, 0.92 - 0.10 * r
            for c in range(-7, 8):
                if (r, c) != (1, 0):
                    ax.plot([8 + u * c], [y_], 'o', ms=8 - 1.4 * r, color=GREY, alpha=0.75 * sp, mec='none', zorder=4)
        for x in (0.62, 15.38):
            ax.plot([8, lerp(8, x, sp / max(a, 1e-6))], [1.40, lerp(1.40, 2.62, sp / max(a, 1e-6))], color=GOLD, lw=1.6, alpha=0.6 * sp, zorder=3)
        glowdot(ax, 8, 1.40, GOLD, sp, ms=15, zorder=8)
        ax.text(8.0, 2.13, 'near the Bang, one point of empty space', color=GOLD, fontsize=24, ha='center', va='center', alpha=sp, zorder=9,
                bbox=dict(fc=BG, ec='none', pad=2, alpha=sp))
    lab(ax, sum(G[1]) / 2, y + 0.62, 'a choice', a * ch, YELLOW, 26)


# ================================================================================================================== beat 7

NV = (0.62, 1.42, 3.3)
LAM = lambda p: math.sqrt(p) * float(D()['cn'][p - 1])


def circle_from(B):
    """When the circle takes over from the lines, in beat 8."""
    return cue(B, 8, 'And for this') - 0.1


def walk_t(t, B):
    return max(0.0, t - cue(B, 7, 'Add the wave') - 1.0)


def sublattice(ax, x, y, j, a, cx, cy, sc, col, cell=True):
    """The grid of shape x + iy, with one of its three sublattices of index two lit: j = 0 every other row, 1 every other column,
    2 the diagonal ones."""
    z = complex(x, y)
    m, n = np.meshgrid(np.arange(-7, 8), np.arange(-5, 6))
    w = m + n * z
    ok = (np.abs(w.real) < 3.15) & (np.abs(w.imag) < 2.95)
    m, n, w = m[ok], n[ok], w[ok]
    sel = (n % 2 == 0) if j == 0 else (m % 2 == 0) if j == 1 else ((m + n) % 2 == 0)
    ax.plot(cx + sc * w.real, cy + sc * w.imag, 'o', ms=6, color=GREY, alpha=0.75 * a, mec='none', zorder=5)
    ax.plot(cx + sc * w.real[sel], cy + sc * w.imag[sel], 'o', ms=13, color=col, alpha=a, mec='none', zorder=6)
    if not cell:
        return
    b = [(1, 2 * z), (2, z), (2, 1 + z)][j]
    P = np.array([0, b[0], b[0] + b[1], b[1]])
    ax.add_patch(mp.Polygon(np.stack([cx + sc * P.real, cy + sc * P.imag], -1), closed=True, fc=col, ec=col, alpha=0.20 * a, lw=0, zorder=4))
    P = np.append(P, 0)
    ax.plot(cx + sc * P.real, cy + sc * P.imag, color=col, lw=2.4, alpha=0.9 * a, zorder=5)


def part_primes(fig, t, B):
    a = B.q(7, 0.0, 0.9) * (1 - ease((t - circle_from(B) + 0.2) / 0.9))
    if a <= 0:
        return
    bx = cam(fig, 8, 4.5, 9, zorder=1)
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    d = D()
    s = t - B.s(7)
    P = lambda z: to_plane(z, NV) - 3.05
    plane = a
    edge = 9.75
    h = wave_map(bx, 0.9, 0.62 * plane, view=(NV[0] + 3.05 / (9 / NV[2]), NV[1], NV[2]))
    h.set_clip_path(mp.Rectangle((0, 0), edge, 9, transform=bx.transData))
    y0 = P(0j).imag
    ax.plot([0, edge], [y0, y0], color=GREY, lw=1.4, alpha=0.8 * plane)
    wt = walk_t(t, B)
    x, y = (float(q) for q in zwalk(wt))
    z = P(complex(x, y))
    glowdot(ax, z.real, z.imag, WHITE, B.q(7, 1.0, 0.6) * a, ms=15, zorder=8)
    c_in, c_three, c_add, c_same = (cue(B, 7, f) for f in ('Inside a grid', 'three grids', 'Add the wave', 'the same multiple'))
    when = [c_three - 0.5 + 0.75 * j for j in range(3)]
    lit = [by(t, x) for x in when]
    pull = [((t - c_add) / 0.9) % 1.0 if t > c_add else 0.0 for _ in when]
    order = [neighbours(x, y, 2)[0], neighbours(x, y, 2)[1], neighbours(x, y, 2)[2]]
    cols = [GOLD, TEAL, PINK]
    for j in range(3):
        if lit[j] > 0:
            q = P(complex(*order[j]))
            e = z + (q - z) * lit[j]
            ax.plot([z.real, e.real], [z.imag, e.imag], color=cols[j], lw=2.6, alpha=0.9 * a, zorder=6)
            glowdot(ax, q.real, q.imag, cols[j], a * ease((lit[j] - 0.7) / 0.3), ms=13, zorder=7)
            if pull[j] > 0:                                              # their values run in and are added
                e = q + (z - q) * pull[j]
                ax.plot([e.real], [e.imag], 'o', ms=9, color=WHITE, alpha=a * math.sin(math.pi * pull[j]), mec='none', zorder=7.5)
    # the grid and its three halves
    ga = by(t, c_in - 1.0, 0.8) * a * (1 - by(t, c_add + 0.7, 0.6))
    if ga > 0:
        j = 0 if t < when[1] else 1 if t < when[2] else 2
        c0 = complex(12.87, 4.85)
        if t < when[0]:
            zz = complex(x, y)
            m, n = np.meshgrid(np.arange(-7, 8), np.arange(-5, 6))
            w = (m + n * zz).ravel()
            w = w[(np.abs(w.real) < 3.15) & (np.abs(w.imag) < 2.95)]
            ax.plot(c0.real + 0.88 * w.real, c0.imag + 0.88 * w.imag, 'o', ms=6, color=GREY, alpha=ga, mec='none')
        else:
            sublattice(ax, x, y, j, ga, c0.real, c0.imag, 0.88, cols[j])
        lab(ax, c0.real, 1.55, 'the grid where you stand' if t < when[0] else 'a grid inside, twice as sparse', ga, WHITE, 24)
    # the measurement
    ma = by(t, c_add + 1.2) * a
    if ma > 0:
        plot_lines(ax, t, B, ma, wt)
        lab(ax, 12.85, 1.02, 'always one slope: the dial', a * by(t, c_same + 0.5) * (1 - B.q(8, 0.0, 0.5)), YELLOW, 26)
        far = by(t, cue(B, 8, 'always short'), 0.9) * ma                    # were the wave the same at all three neighbours as here, the line would be this steep
        if far > 0:
            u = np.array([-1.0, 1.0]) * 1.80 * far
            cx, cy = 12.85, 4.55
            ax.fill_between(cx + np.array([-1.80, 0, 1.80]), cy - np.array([1.0, 0, 1.0]) * 1.80 * 3 * 1.35 / 2.35, cy + np.array([1.0, 0, 1.0]) * 1.80 * 3 * 1.35 / 2.35,
                            color=YELLOW, alpha=0.07 * far, lw=0, zorder=1)
            ax.plot(cx + u, cy + u * 3 * 1.35 / 2.35, color=YELLOW, lw=3, ls=(0, (4, 3)), alpha=far, zorder=4)
            lab(ax, cx - 0.69, cy - 2.68, 'all three\nalike', far, YELLOW, 22)
            lab(ax, cx, 0.98, 'at the prime two,\nnever that steep: proved', a * by(t, cue(B, 8, "that's proved") - 0.3), GREEN, 24)


def plot_lines(ax, t, B, a, wt):
    d = D()
    cx, cy, ux, uy = 12.85, 4.55, 2.35, 1.35
    ax.plot([cx - 2.7, cx + 2.7], [cy, cy], color=DIM, lw=1.4, alpha=a)
    ax.plot([cx, cx], [cy - 3.1, cy + 3.1], color=DIM, lw=1.4, alpha=a)
    lab(ax, cx + 2.75, cy + 0.33, 'the wave here', a, WHITE, 22, ha='right')
    lab(ax, cx + 0.12, cy + 3.25, 'added over the neighbours', a, WHITE, 22)
    k = min(int(wt * 50), len(d['T']) - 1)
    alone = 1 - 0.8 * by(t, cue(B, 8, 'always short') - 0.1, 0.7)                 # the limit shown is the prime two's: the other primes' lines step back
    for i, (p, col) in enumerate(zip((2, 3, 5, 7), (YELLOW, TEAL, PINK, BLUE))):
        on = 1.0 if i == 0 else B.q(8, 0.05 + 0.25 * i, 0.4)
        if on <= 0 or k < 2:
            continue
        X, Y = cx + ux * d['here'][:k + 1], cy + uy * d['sums'][i][:k + 1]
        on *= 1.0 if i == 0 else alone
        glow(ax, X, Y, col, a * on, lw=3.2, r=2, zorder=4)
        glowdot(ax, X[-1], Y[-1], WHITE if i == 0 else col, a * on, ms=11, zorder=6)


# ================================================================================================================== beat 8

def part_circle(fig, t, B):
    t0 = circle_from(B)
    a = ease((t - t0) / 0.9) * (1 - B.q(9, -0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=3)
    d = D()
    cx, cy, r = 8.0, 4.95, 2.85
    grow = ease((t - t0) / 1.0)
    th = np.linspace(0, 2 * math.pi * grow, 200)
    glow(ax, cx + r * np.cos(th), cy + r * np.sin(th), YELLOW, a, lw=3.0, r=2)
    yb, reach = 1.50, 7.1
    ax.plot([cx - reach, cx + reach], [yb, yb], color=GREY, lw=1.6, alpha=a)
    for sg in (-1, 1):
        ax.plot([cx + sg * r] * 2, [yb - 0.14, yb + 0.14], color=YELLOW, lw=3, alpha=a)
        ax.plot([cx + sg * r] * 2, [yb, cy], color=YELLOW, lw=1.0, alpha=0.35 * a, ls=(0, (3, 4)))
    lab(ax, cx + r - 0.12, yb + 0.36, 'edge', a, YELLOW, 24, ha='right')
    lab(ax, cx - r + 0.12, yb + 0.36, 'edge', a, YELLOW, 24, ha='left')
    ps = [int(p) for p in primes_upto(100)]
    c_every, c_open = (cue(B, 8, f) for f in ('for every note', "It's open"))
    prog = (t - t0 - 0.8) / (c_open - 0.4 - t0 - 0.8) * len(ps)
    # the far end: the number of neighbours, p + 1, on the same axis. It stands outside the edge and moves out from prime to prime
    k = min(len(ps) - 1.001, max(0.0, prog - 0.5))
    far = [r * (p + 1) / (2 * math.sqrt(p)) for p in ps]
    x = lerp(far[int(k)], far[int(k) + 1], ease((k - int(k)) / 0.8))
    fa = a * by(t, t0 + 0.5) * (1 - ease((x - reach + 0.5) / 0.5))
    for sg in (-1, 1):
        ax.plot([cx + sg * x] * 2, [yb - 0.26, yb + 0.26], color=WHITE, lw=4, alpha=fa, zorder=6)
        lab(ax, cx + sg * x, yb - 0.55, 'far end', fa, WHITE, 22)
    cur = None
    for k, p in enumerate(ps):
        f = min(1.0, max(0.0, prog - k))
        if f <= 0:
            continue
        c = float(d['cn'][p - 1]) / 2                                   # cos theta_p
        x, y = r * c, r * math.sqrt(1 - c * c)
        new = max(0.0, 1 - (prog - k - 1) / 1.6) if prog > k + 1 else 1.0
        for sgn, col in ((1, GOLD), (-1, BLUE)):
            glowdot(ax, cx + x, cy + sgn * y, col, a * f * (0.6 + 0.4 * new), ms=9 + 7 * new, r=3 if new > 0.2 else 1)
        ax.plot([cx + x] * 2, [yb, cy + y], color=WHITE, lw=1.4, alpha=0.7 * a * f * new, zorder=3)
        ax.plot([cx + x], [yb], 'o', ms=7, color=WHITE, alpha=a * f * (0.45 + 0.55 * new), mec='none', zorder=5)
        cur = p
    if cur:
        lab(ax, 2.7, 5.05, str(cur), a, WHITE, 54)
        lab(ax, 2.7, 5.95, 'at the prime', a, GREY, 24)
    lab(ax, 13.3, 6.55, 'every note, every prime', by(t, t0 + 0.8) * a, WHITE, 26)
    lab(ax, 13.3, 5.75, 'never at the far end:\nproved', by(t, t0 + 1.0) * a, GREEN, 26)
    lab(ax, 13.3, 4.45, 'always on the circle:\nopen', by(t, c_open - 0.2, 0.4) * a, RED, 26)


# ================================================================================================================== beat 9

GAS = (2, 3, 5, 7)


def part_gas(fig, t, B):
    a = B.q(9, -0.4, 0.6) * (1 - B.q(10, -0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    s = t - B.s(9)
    c_part, c_try, c_past, c_each, c_temp, c_pile, c_ins, c_turn, c_curl = (cue(B, 9, f) for f in (
        'a particle', 'Try it', 'out past', 'Each extra', 'at one temp', 'every prime piles', 'Inside the', 'each arrives', 'the sum curls'))
    beta = lerp(1.9, 1.0, ease((t - c_each - 0.4) / (c_temp + 0.5 - c_each)))          # one over the temperature
    yp = lambda p: 1.85 + 3.55 * (math.log(p) - math.log(2))
    d = D()
    xl, u, right = 2.25, 1.05, 8.5
    n = np.arange(0, 60)
    for k, p in enumerate(GAS):
        f = B.q(9, 0.1 + 0.35 * k, 0.6) * a
        y = yp(p)
        ax.plot([xl - 0.35, right], [y, y], color=DIM, lw=1.4, alpha=0.9 * f)
        lab(ax, xl - 0.75, y, str(p), f, WHITE, 28)
        # the flat wave: arrow n is x^n, all the same way
        la = by(t, c_try + 0.7 + 0.1 * k) * a
        # its particle, loose on its own level until the gas is tried on a wave
        fr = B.q(9, 0.7 + 0.35 * k, 0.6) * a * (1 - by(t, c_try + 0.8 + 0.1 * k, 0.5))
        home = by(t, c_try - 0.3, 1.1)
        xf = lerp(xl + 0.5 * (right - xl) * (1 + 0.9 * math.sin((1.9 - 0.25 * k) * s + 1.7 * k)), xl + 0.5, home)
        glowdot(ax, xf, y, WHITE, fr, ms=15, zorder=6)
        st = u * (p ** (1 - beta)) ** n
        X = xl + np.concatenate([[0], np.cumsum(st)])
        for j in range(60):
            if X[j] > right or st[j] < 0.03:
                break
            v = 1.0 if j == 0 else by(t, c_each - 0.1 + 0.3 * j + 0.05 * k, 0.3)       # one more particle, one more arrow
            if v <= 0:
                break
            arrow(ax, X[j], y, min(X[j] + (X[j + 1] - X[j]) * v, right + 0.5), y, la, WHITE if j == 0 else GREEN, lw=4.2, head=min(20, 5 + 15 * st[j]), zorder=5)
        # the wave: the same arrows, each turned by the angle of its prime
        wa = by(t, c_ins + 0.2 + 0.08 * k) * a
        th = math.acos(float(d['cn'][p - 1]) / 2)
        zf = p ** (0.5 - beta) * cmath.exp(1j * th * by(t, c_turn - 0.2 + 0.08 * k, 2.0))
        if wa > 0:
            ax.plot([11.2, 15.3], [y, y], color=DIM, lw=1.4, alpha=0.9 * wa)
            W = 11.9 + 1j * y + 1.75 * np.concatenate([[0], np.cumsum(zf ** n)])
            for j in range(60):
                L_ = abs(W[j + 1] - W[j])
                if L_ < 0.03 or W[j].real > 15.5:
                    break
                arrow(ax, W[j].real, W[j].imag, W[j + 1].real, W[j + 1].imag, wa, WHITE if j == 0 else GOLD, lw=4.0 if j < 4 else 2.6,
                      head=min(20, 5 + 12 * L_) if L_ > 0.13 else 1, zorder=5 + 0.01 * j)
            e = 11.9 + 1j * y + 1.75 / (1 - zf)
            glowdot(ax, e.real, e.imag, YELLOW, wa * by(t, c_curl + 0.6, 0.5), ms=9, zorder=7)
    # the levels are prices: a prime costs its logarithm
    ea = B.q(9, 0.0, 0.6) * a
    arrow(ax, 1.08, 1.85, 1.08, 6.95, ea, GREY, lw=1.8, head=16)
    lab(ax, 1.3, 7.3, 'energy', ea, GREY, 24)
    # the flat wave's dial, p + 1 against the edge 2 sqrt p: out past the edge at every prime
    fa = by(t, c_past - 0.9) * (1 - by(t, c_ins - 0.7)) * a
    if fa > 0:
        cx, cy, r = 11.35, 4.4, 1.85
        th = np.linspace(0, 2 * math.pi, 160)
        ax.plot(cx + r * np.cos(th), cy + r * np.sin(th), color=YELLOW, lw=2.2, alpha=0.55 * fa)
        ax.plot([cx - r - 0.5, cx + 1.75 * r], [cy, cy], color=GREY, lw=1.6, alpha=fa)
        for sg in (-1, 1):
            ax.plot([cx + sg * r] * 2, [cy - 0.15, cy + 0.15], color=YELLOW, lw=3, alpha=fa)
        out = by(t, c_past - 0.4, 1.0)
        for k, p in enumerate(GAS):
            glowdot(ax, cx + r * (p + 1) / (2 * math.sqrt(p)) * out, cy, GREEN, fa, ms=11, r=2, zorder=6)
        lab(ax, cx + r + 0.12, cy + 0.42, 'past the edge', fa * by(t, c_past + 0.4, 0.5), GREEN, 24, ha='left')
    # the thermometer
    ta = by(t, c_each - 0.9, 0.7) * a
    lab(ax, 0.62, 1.3, 'heat', ta, mix(BLUE, RED, (1 / beta - 1 / 2.8) / (1 - 1 / 2.8)), 24)
    y0, y1 = 1.85, 6.55
    ax.add_patch(mp.FancyBboxPatch((0.42, y0), 0.2, y1 - y0, boxstyle='round,pad=0.03,rounding_size=0.12', fc='#161d2e', ec=GREY, lw=1.4, alpha=ta))
    hot = (1 / beta - 1 / 2.8) / (1 - 1 / 2.8)
    ax.add_patch(mp.FancyBboxPatch((0.45, y0 + 0.02), 0.14, (y1 - y0 - 0.1) * hot, boxstyle='round,pad=0.0,rounding_size=0.07', fc=mix(BLUE, RED, hot),
                                   ec='none', alpha=ta))
    lab(ax, 5.4, 7.95, 'the flat wave', by(t, c_try + 0.5) * a, GREEN, 30)
    lab(ax, 5.4, 7.35, 'without end, at every prime', by(t, c_pile + 0.3) * a, WHITE, 24)
    lab(ax, 13.0, 7.95, 'our wave', by(t, c_ins + 0.1) * a, GOLD, 30)


# ================================================================================================================== beat 10

NEXT = (complex(8, 4.993), 3.39)                    # where the next section's table stands: centre and radius
L_END = 16.83                                       # there the ball is as good as where that section's ball starts, and flies the same way
START_NEXT = 0.618583 + 0.649117j                   # on the table: the point of the widths 1, 1.35, 1.73


@lru_cache(maxsize=1)
def turn_out():
    """The ball's path on the whole table, moved by a symmetry of the table so that it ends at the next section's start."""
    d = D()
    end = fold(d['z'][int(L_END * 100)])[1]
    back_ = fold(START_NEXT)[1]
    return np.array([unmove(redo(z, end), back_) for z in d['z']])


def turn_at(l):
    """The table's symmetry (a list of moves) that takes the ball at l into the half tile, and whether it only turns the table."""
    m = fold(turn_out()[int(l * 100)])[1]
    flips = sum(k != 'T' for k, _ in m)
    ang = cmath.phase((to_disc(unmove(0.2 + 1.3j, m)) - CEN) / (to_disc(0.2 + 1.3j) - CEN))
    return m, flips % 2 == 0, ang


def part_close(fig, t, B):
    a = B.q(10, 0.0, 1.0)
    if a <= 0:
        return
    bx = cam(fig, 8, 4.5, 9, zorder=1)
    ax = cam(fig, 8, 4.5, 9, zorder=2)
    d = D()
    s = t - B.s(10)
    view = (0.25, 1.75, 2.75)
    c_notes, c_ball = cue(B, 10, 'and its notes'), cue(B, 10, 'And the ball')
    ell = lambda x: L_END + 0.8 * (x - B.e(10) - TAIL)
    l = ell(t)
    # the half tile opens into the table with three walls: the moment is chosen (within a second) so that this only turns it
    lu = ell(c_ball - 0.1)
    while not turn_at(lu)[1]:
        lu += 0.01
    moves, _, ang = turn_at(lu)
    tu = B.e(10) + TAIL + (lu - L_END) / 0.8
    u, op = by(t, tu, 1.5), by(t, tu + 0.15, 1.1)
    cen, rad = NEXT
    off = -4.6

    def tr(z):
        dd = 2j * RHO.imag
        k = lerp(9 / view[2], rad / (2 * RHO.imag), u)
        c = lerp(to_plane(RHO, view) + off, cen, u)
        return c + cmath.exp(1j * ang * u) * k * dd * (z - RHO) / (dd + u * (z - RHO))

    q = half_tile(1, n=60, top=30.0 if u <= 0 else 400.0)
    if u < 0.5:
        h = wave_map(bx, math.cos(OM * s), 0.95 * a * (1 - by(t, tu - 0.5, 0.5)), view=(view[0] - off / (9 / view[2]), view[1], view[2]), clip=tr(q))
    pfill(ax, tr(q), F_FRONT, 0.35 * a * by(t, tu - 0.5, 0.5) * (1 - op), z=2)
    pline(ax, tr(q), '#dfe7f5', a * (1 - op), lw=3.0, z=4)
    inv = lambda w: redo(w, moves)                                    # from the table as it will stand to the half tile's own place
    if op > 0:
        pfill(ax, tr(inv(big_triangle())), '#1b2740', 0.95 * op, z=1.5)
        ax.add_patch(mp.Circle((cen.real, cen.imag), rad, fill=False, ec=GREY, lw=1.2, alpha=0.45 * by(t, tu + 1.1, 0.7), zorder=1.4))
        nn = np.abs(np.array([(tr(complex(inv(turn_out()[int(l * 100)]))) - tr(inv(w))) for w in WALLS])).min(1)
        for i in range(3):
            pline(ax, tr(inv(WALLS[i])), DIRS[i], op, lw=4.2 * 9 / 7.3 + 7 * math.exp(-(nn[i] / 0.13) ** 2), z=3)
    # the ball and where it has been
    k = int(l * 100)
    j0 = max(0, k - 330)
    w = d['fz'][j0:k + 1:2] if t < tu else inv(turn_out()[j0:k + 1:2])
    if t >= tu:
        w = np.where((np.arange(j0, k + 1, 2) < lu * 100), d['fz'][j0:k + 1:2], w) if op < 0.05 else w
    w = tr(w)
    al = np.linspace(0, 1, len(w) - 1) ** 1.2 * 0.9 * a
    ax.add_collection(LineCollection(np.stack([np.stack([w.real, w.imag], -1)[:-1], np.stack([w.real, w.imag], -1)[1:]], 1),
                                     colors=np.column_stack([np.broadcast_to(rgb(GOLD), (len(al), 3)), al]), linewidths=2.8, zorder=5))
    x = l * 100 - k
    path = d['fz'] if t < tu else inv(turn_out()[k:k + 2])
    p = tr(complex(path[k] + (path[k + 1] - path[k]) * x if t < tu else path[0] + (path[1] - path[0]) * x))
    glowdot(ax, p.real, p.imag, GOLD, a, ms=17, zorder=7)
    # the grid of that point; and its three sparser grids, one after another
    g = a * (1 - by(t, tu - 0.5, 0.6))
    if g > 0:
        z = complex(d['fz'][k])
        c = complex(10.9, 4.6)
        f = 1.12 / math.sqrt(z.imag)
        if t > c_notes:
            j = min(2, int((t - c_notes) / 0.6))
            sublattice(ax, z.real, z.imag, j, g, c.real, c.imag, f, (GOLD, TEAL, PINK)[j], cell=False)
        else:
            m, n = np.meshgrid(np.arange(-7, 8), np.arange(-5, 6))
            w = (m + n * z).ravel()
            w = w[(np.abs(w.real) < 3.15) & (np.abs(w.imag) < 2.95)]
            ax.plot(c.real + f * w.real, c.imag + f * w.imag, 'o', ms=9, color=WHITE, alpha=0.95 * g, mec='none', zorder=6)
        ax.plot([p.real + 0.35, c.real - 3.9], [p.imag, c.imag], color=GOLD, lw=1.4, ls=(0, (3, 5)), alpha=0.6 * g, zorder=3)


def draw(fig, t, B):
    base = world(fig)
    base.set_zorder(0)
    top = cam(fig, 8, 4.5, 9, zorder=6)
    heading(top, 'A universe on a billiard table', B.a(0, 0.8) * (1 - B.q(1, 0.0, 1.0)))
    part_universe(fig, t, B)
    part_mirror(fig, t, B)
    part_wave(fig, t, B)
    part_half(fig, t, B)
    part_road(fig, t, B)
    part_primes(fig, t, B)
    part_circle(fig, t, B)
    part_gas(fig, t, B)
    part_close(fig, t, B)
