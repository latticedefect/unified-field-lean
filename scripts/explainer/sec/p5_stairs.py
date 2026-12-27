"""The impossible staircase: Penrose's tribar, the light of a hole, and Escher's Print Gallery are one thing that fails to close.

The idea: an eye cannot tell larger-and-farther from smaller-and-nearer. So a spiral that is the same factor larger after every turn, seen from its tip, is a
closed ring, and a staircase on it climbs for ever. For a drawing of joined pieces the same: every piece may be slid along the lines of sight, so a misfit
can be moved from joint to joint, but the product once round never changes, and the thing can be built exactly when it is one. For the light of a hole that
product is its heat. Escher's picture keeps the misfit and spreads it evenly, by the hole's one complex period.

Claims:
- the light near the edge of a spinning hole is the same picture, larger by e^(2 pi kappa/Omega), after every turn
  -> Vendor/Whole/Dec25/HoleComplexTime/ComplexTime.lean ray_turn; Dec25/PenroseSky/Sky.lean hole_sky_turn. The shared spiral has the factor 1.9
- on a cone, seen from the tip: points (rho, angle) of the spiral on a cone of half angle 38 degrees, drawn by an eye that moves to the tip; there rho drops
  out, so all turns coincide -> computed; that the cone is a way to draw the plane spiral, not the shape of space, is said ("draw it on a cone")
- the staircase: twelve unit steps, flights of 4, 4, 2, 2; the plan does not close, but what is left over points at the eye -> computed; a closed flight
  that rises at every step cannot exist: Dec25/PenroseFigures/ImpossibleStaircase.lean staircase
- L. S. Penrose and R. Penrose, Impossible objects, British Journal of Psychology 49, 1958 -> classical. Oscar Reutersvärd had drawn such a staircase before
  them, in 1937; the film says who published this one, not that they were first
- the tribar: three solid beams at right angles; the end of the third stands 1.363 times as far from the good eye point as the start of the first and is
  cut as much thicker; each beam is cut along the lines of sight where another passes in front in the drawing. Every frame is these solids drawn pixel by
  pixel; from the good point it is closed, from anywhere else not. Sliding a beam to s times its distance (and size) leaves
  the drawing alone: at most 2 edge pixels of 117,466 differ (rounding), and the small picture on screen is drawn afresh from the good point all the while
- mend one corner and the gap moves on; the product of the misfits decides -> possible_iff (the partial products of its proof are the distances chosen one
  after another), same_class_iff (another choice of distances never changes it), tribar. "Penrose's own answer": R. Penrose, On the cohomology of impossible
  figures, 1991 -> the module text
- the hole: one turn cut into steps is impossible exactly when kappa is not 0; at full spin it closes -> hole_staircase, kerr_impossible,
  full_spin_possible; its logarithm is kappa times the time of one turn, 2 pi/Omega: the heat added up over one turn -> spiral_class, log_turn. The bars:
  2 pi kappa/Omega and kappa (M = 1), each over its value at a = 0.99; they are not the same number, they vanish together
- the picture in itself: our own four drawings, each in the middle quarter of the one before, so the whole repeats at 4^4 = 256 -> drawn here; nothing of
  Escher's is copied
- unrolled by the logarithm it has two periods, log 256 (zoom) and 2 pi i (turn); multiplied by 2 pi i/(2 pi i + log 256) their sum becomes 2 pi i, and the
  exponential closes it with no jump (the factor turns by 41.43 degrees and shrinks to 0.7498, a quarter less) -> escher, escher_straightens; de Smit and Lenstra, Notices of the AMS 50, 2003; that Escher's print is so made is their reading
- once round is 256 times deeper: the plain picture beside it is the same point carried back -> computed
- the tilt is the direction of the hole's complex period: 2 pi i/(kappa + i Omega) lies at the angle atan(sqrt(M^2 - a^2)/a) from the axis of time
  -> kerr_complex_period, escher_is_period; for the factor 256 that is a/M = 0.7498 -> print_gallery ("three quarters")
"""
from engine import cue as word_at
from kit import *
from p4_join import spiral, loop, e8_roots, CX, CY
from sec.p3_penrose import top, horizons

TITLE = 'The impossible staircase'
BEATS = [
    "Here's that spiral. After every turn, the light is further from the edge by the same factor: the same picture, only larger. Now draw it on a cone, and "
    "bring your eye to the tip.",
    ("From there, larger and farther look alike. Every turn lands on the one before, and the spiral closes into a ring. Put steps on it, and you climb "
     "for ever, and arrive where you began.", 1.2),
    "That's the staircase Roger Penrose published with his father Lionel, in nineteen fifty-eight. So what is wrong with it? Take a simpler one, just three "
    "beams. Every corner is fine.",
    ("It's no trick of the pencil, either. These are three solid beams, cut to fit, seen from the one place where they seem to close. Step aside, and there's the gap.", 0.6),
    ("An eye sees directions, never distances. So slide a beam along your line of sight, let it grow as it goes, and the drawing doesn't change. Mend one "
     "corner that way, and the gap moves to the next. Mend that one, and it moves on.", 0.4),
    ("That was Penrose's own answer. Go once round, and multiply the misfits. If they make one, the thing can be built. If they don't, no choice of distances "
     "will ever help. Nothing is wrong at any corner. It's the loop that fails.", 0.3),
    ("Now the hole. The misfit is how much its light has grown after one turn. Spin the hole faster, and the misfit shrinks. At full spin it's gone, the ring "
     "closes, and the figure can be built. But full spin is where the hole is perfectly cold. So what fails to close is the heat, added up over one turn.", 0.4),
    ("Escher put a misfit into a picture. Here's one of ours: a gallery, in its frame a black hole, in the hole E eight, in that a staircase, and in its "
     "courtyard the gallery again, two hundred and fifty-six times smaller.", 0.3),
    ("Unroll it, with zoom running one way and turn the other, and it's wallpaper. Now tilt the wallpaper, and shrink it by a quarter, until one zoom "
     "and one turn together point straight up, and roll it back. Walk round once, and you're one gallery deeper, and nowhere does the picture jump.", 0.8),
    "That's how Bart de Smit and Hendrik Lenstra read Escher's Print Gallery. And the tilt is one we know: the direction of a spinning hole's single "
    "complex period, for a hole with three quarters of full spin.",
    "The misfit is still there. It's only spread so evenly that no one can point to it. Something that is fine at every joint, and fails only round the loop. "
    "Physics has a name for it: flux.",
]


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0 + 0.15) / d)


def gone(t, t0, d=0.5):
    return 1 - ease((t - t0) / d)


STEP = 1.9                                          # the spiral of the shared picture: this much larger after every turn
N = 12                                              # steps in a turn


# --------------------------------------------------------------------------------------------------------- an eye that can go anywhere

class Eye:
    """A camera at C looking along v, `right` to the right: a point at the depth d is drawn 1/d as large."""

    def __init__(self, C, v, right, F, cx=CX, cy=CY):
        self.C, self.v = np.asarray(C, float), np.asarray(v, float) / np.linalg.norm(v)
        r = np.asarray(right, float)
        r = r - (r @ self.v) * self.v
        self.r = r / np.linalg.norm(r)
        self.u = np.cross(self.r, self.v)
        self.F, self.cx, self.cy = F, cx, cy

    def __call__(self, P):
        Q = np.asarray(P, float) - self.C
        d = Q @ self.v
        s = np.where(d > 1e-3, self.F / np.maximum(d, 1e-3), np.nan)
        return self.cx + s * (Q @ self.r), self.cy + s * (Q @ self.u), d


def eye_glyph(ax, x, y, a, s=0.34, side=1, color=WHITE):
    """An eye, looking to the right (side = 1) or into the page (side = 0)."""
    if a <= 0:
        return
    q = np.linspace(-1, 1, 40)
    lid = s * 0.55 * (1 - q * q)
    ax.add_patch(mp.Polygon(np.column_stack([np.append(x + s * q, x + s * q[::-1]), np.append(y + lid, y - lid[::-1])]), closed=True, fc=BG, ec=color, lw=2.4,
                            alpha=a, zorder=12))
    ax.add_patch(mp.Circle((x + 0.25 * s * side, y), 0.36 * s, fc=BLUE, ec='none', alpha=a, zorder=12.1))
    ax.add_patch(mp.Circle((x + 0.32 * s * side, y), 0.17 * s, fc='#05060a', ec='none', alpha=a, zorder=12.2))


# --------------------------------------------------------------------------------------------------------------- the staircase, drawn

BETA = math.radians(48)
VIEW = np.array([math.cos(BETA) / math.sqrt(2), math.sin(BETA), math.cos(BETA) / math.sqrt(2)])     # toward the eye
SR, SU = np.array([1, 0, -1]) / math.sqrt(2), np.array([-math.sin(BETA) / math.sqrt(2), math.cos(BETA), -math.sin(BETA) / math.sqrt(2)])


@lru_cache(maxsize=None)
def flights(n=(4, 4, 2, 2)):
    """A flight of steps toward the eye, two, then away, away: the plan does not close, but what is left over points straight at the eye, so in the
    drawing the last step lands on the first. Returns the steps' places and the rise of one step."""
    d = n[0] - n[2]
    assert n[1] - n[3] == d
    m = sum(n)
    h = d * math.sqrt(2) * math.tan(BETA) / m
    P, p = [], np.zeros(3)
    for k, e in zip(n, ((0, 0, 1), (1, 0, 0), (0, 0, -1), (-1, 0, 0))):
        for _ in range(k):
            P.append(p.copy())
            p = p + np.array(e, float) + np.array([0, h, 0])
    assert abs(p @ SR) < 1e-9 and abs(p @ SU) < 1e-9
    return np.array(P), h


def order_of(n):
    m, near = sum(n), n[0] + n[1]
    a, b = list(range(1, near)), list(range(m - 1, near, -1))
    out = [0]
    while a or b:
        if a:
            out.append(a.pop(0))
        if b:
            out.append(b.pop(0))
    return out + [near]


def stairs(ax, cx, cy, sc, a=1.0, n=(4, 4, 2, 2), thick=1.6, zorder=3, tread='#f0dcae', left='#3f7f8f', right='#24505e', lift=None):
    """The closed staircase as the eye sees it. Returns the middles of the treads on the page. `lift`: how far each step has come up (0 to 1)."""
    P, h = flights(n)
    c = P.mean(0) + np.array([0, -thick / 2, 0])
    pr = lambda q: (cx + sc * ((np.asarray(q) - c) @ SR), cy + sc * ((np.asarray(q) - c) @ SU))
    if a > 0:
        for i in order_of(n):
            f = 1.0 if lift is None else lift[i]
            if f <= 0:
                continue
            p, th = P[i], thick * f
            q = lambda x, y, z: np.column_stack(pr(p + np.column_stack([np.array(x) - 0.5, np.array(y), np.array(z) - 0.5])))
            g = min(h, th)                                                  # the rise of one step, marked at the top of each wall
            for poly, col in ((q([1, 1, 1, 1], [0, 0, -th, -th], [0, 1, 1, 0]), right), (q([0, 1, 1, 0], [0, 0, -th, -th], [1, 1, 1, 1]), left),
                              (q([1, 1, 1, 1], [0, 0, -g, -g], [0, 1, 1, 0]), mix(right, GOLD, 0.45)), (q([0, 1, 1, 0], [0, 0, -g, -g], [1, 1, 1, 1]), mix(left, GOLD, 0.45)),
                              (q([0, 1, 1, 0], [0, 0, 0, 0], [0, 0, 1, 1]), tread)):
                ax.add_patch(mp.Polygon(poly, closed=True, fc=col, ec='#101820', lw=1.0, alpha=a * min(1, 3 * f), zorder=zorder))
    x, y = pr(P)
    return np.column_stack([x, y])


# ------------------------------------------------------------------------------------------------------------- solids, pixel by pixel

def clip_poly(P, n, d):
    """The part of the convex polygon P with n.x <= d."""
    s = P @ n - d
    out = []
    for k in range(len(P)):
        a, b, sa, sb = P[k], P[(k + 1) % len(P)], s[k], s[(k + 1) % len(P)]
        if sa <= 1e-10:
            out.append(a)
        if (sa < -1e-10 and sb > 1e-10) or (sa > 1e-10 and sb < -1e-10):
            out.append(a + (b - a) * sa / (sa - sb))
    return np.array(out) if len(out) > 2 else None


def clip_solid(F, n, d):
    """The part of a convex solid (a list of faces) with n.x <= d, with its new face."""
    out, rim = [], []
    for P in F:
        Q = clip_poly(P, n, d)
        if Q is not None:
            out.append(Q)
            rim += [q for q in Q if abs(q @ n - d) < 1e-7]
    if not out:
        return None
    if len(rim) >= 3:
        rim = np.array(rim)
        c = rim.mean(0)
        e = rim[np.argmax(np.linalg.norm(rim - c, axis=1))] - c
        if np.linalg.norm(e) > 1e-9:
            e /= np.linalg.norm(e)
            g = np.cross(n / np.linalg.norm(n), e)
            o = np.argsort(np.arctan2((rim - c) @ g, (rim - c) @ e))
            R = [rim[o[0]]]
            for k in o[1:]:
                if np.linalg.norm(rim[k] - R[-1]) > 1e-7:
                    R.append(rim[k])
            if len(R) >= 3:
                out.append(np.array(R))
    return out


def box(V):
    """The six faces of a solid with eight corners V[x][y][z]."""
    f = lambda *k: np.array([V[i] for i in k], float)
    return [f((0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 0, 1)), f((1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 0, 1)), f((0, 0, 0), (1, 0, 0), (1, 0, 1), (0, 0, 1)),
            f((0, 1, 0), (1, 1, 0), (1, 1, 1), (0, 1, 1)), f((0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)), f((0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1))]


def raster(solids, E, W, H, ppu, lamp=(0.60, 1.0, 0.36), mid=None):
    """Convex faces drawn pixel by pixel, the nearest kept: solids = [(faces, rgb, alpha-free)], in a W x H window round `mid`."""
    nx, ny = int(W * ppu), int(H * ppu)
    img, best = np.zeros((ny, nx, 4), np.float32), np.full((ny, nx), np.inf, np.float32)
    mx, my = mid or (E.cx, E.cy)
    x0, y0 = mx - W / 2, my - H / 2
    for faces, col in solids:
        col = np.asarray(col, float)
        for P in faces:
            X, Y, D = E(P)
            if np.isnan(X).any():
                continue
            i0, i1 = max(0, int((X.min() - x0) * ppu)), min(nx, int((X.max() - x0) * ppu) + 2)
            j0, j1 = max(0, int((Y.min() - y0) * ppu)), min(ny, int((Y.max() - y0) * ppu) + 2)
            if i1 <= i0 or j1 <= j0:
                continue
            gx, gy = x0 + (np.arange(i0, i1) + 0.5) / ppu, y0 + (np.arange(j0, j1) + 0.5) / ppu
            area = 0.5 * np.sum(X * np.roll(Y, -1) - np.roll(X, -1) * Y)
            if abs(area) < 1e-6:
                continue
            sg = 1 if area > 0 else -1
            ok = np.ones((len(gy), len(gx)), bool)
            for k in range(len(X)):
                k2 = (k + 1) % len(X)
                ex, ey = X[k2] - X[k], Y[k2] - Y[k]
                if ex * ex + ey * ey < 1e-14:
                    continue
                ok &= sg * (ex * (gy[:, None] - Y[k]) - ey * (gx[None, :] - X[k])) >= -1e-9
            n = np.zeros(3)
            for k in range(1, len(P) - 1):
                n += np.cross(P[k] - P[0], P[k + 1] - P[0])
            n /= np.linalg.norm(n) + 1e-15
            den = (n @ E.v) + (gx[None, :] - E.cx) / E.F * (n @ E.r) + (gy[:, None] - E.cy) / E.F * (n @ E.u)
            with np.errstate(divide='ignore', invalid='ignore'):
                lam = ((P[0] - E.C) @ n) / den
            ok &= lam > 0
            b = best[j0:j1, i0:i1]
            ok &= lam < b - 1e-6
            shade = lamp[0] * n[0] ** 2 + lamp[1] * n[1] ** 2 + lamp[2] * n[2] ** 2
            b[ok] = lam[ok]
            img[j0:j1, i0:i1][ok] = (*np.clip(col * shade, 0, 1), 1.0)
    return img


def show(ax, img, cx, cy, W, H, a=1.0, zorder=3):
    if a <= 0:
        return
    im = img
    if a < 1:
        im = img.copy()
        im[..., 3] *= a
    lim = ax.get_xlim(), ax.get_ylim()
    ax.imshow(im, extent=(cx - W / 2, cx + W / 2, cy - H / 2, cy + H / 2), origin='lower', zorder=zorder, interpolation='antialiased')
    ax.set_xlim(lim[0]); ax.set_ylim(lim[1])


# -------------------------------------------------------------------------------------------------------- the tribar, a solid thing

LB, FAR, HW = 4.4, 21.0, 0.44                       # the length of a beam between corners, the distance of the one good eye point, half a beam's width
DIR = np.ones(3) / math.sqrt(3)
E0 = -FAR * DIR
LAM = 1 + LB * math.sqrt(3) / FAR                   # how much farther the last corner is than the first
RIGHT = np.array([-2.0, 1.0, 1.0]) / math.sqrt(6)


def hull(P):
    """The outline of points of the page, counterclockwise."""
    P = sorted(map(tuple, P))
    def half(Q):
        h = []
        for p in Q:
            while len(h) > 1 and (h[-1][0] - h[-2][0]) * (p[1] - h[-2][1]) - (h[-1][1] - h[-2][1]) * (p[0] - h[-2][0]) <= 1e-12:
                h.pop()
            h.append(p)
        return h[:-1]
    return np.array(half(P) + half(P[::-1]))


@lru_cache(maxsize=1)
def tribar():
    """Three solid beams. From E0, and from nowhere else, they look like one closed triangle: the end of the third stands LAM times as far as the start of
    the first, and is cut LAM times as thick. Each beam is cut along the lines of sight where the drawing shows another in front of it, so that in the
    drawing no two of them overlap. Returns three lists of convex solids, corners first at E0."""
    w, n = HW, LB
    def cube(x, y, z):
        return {(i, j, k): np.array([x[i], y[j], z[k]], float) for i in (0, 1) for j in (0, 1) for k in (0, 1)}
    A = cube((-w, n + w), (-w, w), (-w, w))
    Bm = cube((n - w, n + w), (w, n + w), (-w, w))
    s = {0: -1, 1: 1}
    C = {(i, j, k): (np.array([n + w * s[i], n + w * s[j], w]) if k == 0 else np.array([n + LAM * w * s[i], n + LAM * w * s[j], n - LAM * w]))
         for i in (0, 1) for j in (0, 1) for k in (0, 1)}
    good = Eye(E0, DIR, RIGHT, 1.0, 0, 0)
    pieces = []
    for me, front in ((A, C), (Bm, A), (C, Bm)):
        X, Y, _ = good(np.array(list(front.values())))
        H = hull(np.column_stack([X, Y]))
        solids, rest = [], [box(me)]
        for k in range(len(H)):                    # outside the k-th side of the outline, inside the ones before
            p, q = H[k], H[(k + 1) % len(H)]
            a, b = good.v + p[0] * good.r + p[1] * good.u, good.v + q[0] * good.r + q[1] * good.u
            nrm = np.cross(a, b)
            nrm /= np.linalg.norm(nrm)
            m = H.mean(0)
            if nrm @ (good.v + m[0] * good.r + m[1] * good.u) < 0:
                nrm = -nrm                         # points into the outline
            new = []
            for S in rest:
                out = clip_solid(S, nrm, nrm @ E0)
                if out:
                    solids.append(out)
                inn = clip_solid(S, -nrm, -(nrm @ E0))
                if inn:
                    new.append(inn)
            rest = new
        pieces.append(solids)
    return pieces


COLS = (GOLD, BLUE, TEAL)
JOINTS = (np.array([LB, HW, 0.0]), np.array([LB, LB, HW]), np.array([0.0, 0.0, -HW]))           # beam 1 to 2, 2 to 3, 3 to 1 (as seen on beam 1)


def slid(s):
    """The three beams, each slid along the lines of sight to s times its distance from the good eye point."""
    return [([E0 + s[k] * (f - E0) for S in tribar()[k] for f in S], rgb(COLS[k])) for k in range(3)]


def orbit_eye(yaw, pitch, dist, F, cx, cy, target):
    """The eye carried round the target from the good point."""
    up = np.cross(RIGHT, DIR)
    cy_, sy, cp, sp = math.cos(yaw), math.sin(yaw), math.cos(pitch), math.sin(pitch)
    v = cp * (cy_ * DIR + sy * RIGHT) - sp * up
    r = cy_ * RIGHT - sy * DIR
    return Eye(np.asarray(target, float) - dist * v, v, r, F, cx, cy)


def from_good(k):
    """What the good eye sees when the beams have been slid by k."""
    return raster(slid(k), Eye(E0, DIR, RIGHT, FAR, 0, 0), 12, 12, 110)


@lru_cache(maxsize=1)
def close_up():
    """The square that holds the drawing, close."""
    j, i = np.nonzero(from_good((1, 1, 1))[..., 3])
    c, d, h = (i.min() + i.max()) // 2, (j.min() + j.max()) // 2, int(0.53 * max(np.ptp(i), np.ptp(j)))
    return slice(d - h, d + h), slice(c - h, c + h)


def seen(k=(1, 1, 1)):
    """The same, cut close and square."""
    return from_good(k)[close_up()]


# --------------------------------------------------------------------------------------------- the picture that holds itself, 256 times smaller

S_ = 256.0
L_ = math.log(S_)
ALPHA = 2j * math.pi / (2j * math.pi + L_)            # the tilt that makes one zoom and one turn together into one turn
PX = 1024


def paint(work):
    """The four pictures, each in the window of the one before: a gallery, a hole, E8 in its Coxeter plane, a staircase. Window: a quarter of the size."""
    from matplotlib.backends.backend_agg import FigureCanvasAgg
    from matplotlib.figure import Figure
    out = []
    def page(bg):
        fig = Figure(figsize=(8, 8), dpi=PX / 8)
        FigureCanvasAgg(fig)
        ax = fig.add_axes((0, 0, 1, 1)); ax.set_xlim(-1, 1); ax.set_ylim(-1, 1); ax.axis('off'); fig.patch.set_facecolor(bg)
        return fig, ax
    def done(fig):
        fig.canvas.draw()
        out.append(np.asarray(fig.canvas.buffer_rgba())[::-1, :, :3].copy())
    def light(ax, lo, hi, cx, cy, r, z=0):
        q = np.linspace(-1, 1, 200)
        X, Y = np.meshgrid(q, q)
        g = np.exp(-((X - cx) ** 2 + (Y - cy) ** 2) / r ** 2)[..., None]
        ax.imshow(rgb(lo) * (1 - g) + rgb(hi) * g, extent=(-1, 1, -1, 1), origin='lower', zorder=z, interpolation='bilinear')
        ax.set_xlim(-1, 1); ax.set_ylim(-1, 1)
    # 1. the gallery
    fig, ax = page('#231c2b')
    light(ax, '#2a2033', '#86604f', 0, 0.10, 0.95)
    fl = -0.62
    ax.add_patch(mp.Rectangle((-1, -1), 2, 1 + fl, fc='#5a3d28', zorder=1))
    for x in np.linspace(-3.4, 3.4, 18):
        ax.plot([x * 0.42, x * 1.05], [fl, -1.0], color='#3a2718', lw=2.2, zorder=1.1)
    ax.add_patch(mp.Rectangle((-1, fl), 2, 0.045, fc='#e8dcc0', zorder=1.2))
    ax.add_patch(mp.Rectangle((-1, 0.90), 2, 0.10, fc='#1a1420', zorder=1.2))
    def frame(cx, cy, w, h, b, inner):
        for k, c in enumerate(('#f2c766', '#a8741f', '#c98f2e', '#7d5414')):
            s0 = [(-1, 1), (1, 1), (1, -1), (-1, -1)][k]; s1 = [(1, 1), (1, -1), (-1, -1), (-1, 1)][k]
            ax.add_patch(mp.Polygon([(cx + s0[0] * (w + b), cy + s0[1] * (h + b)), (cx + s1[0] * (w + b), cy + s1[1] * (h + b)), (cx + s1[0] * w, cy + s1[1] * h),
                                     (cx + s0[0] * w, cy + s0[1] * h)], closed=True, fc=c, ec='#3a2508', lw=1, zorder=2))
        ax.add_patch(mp.Rectangle((cx - w, cy - h), 2 * w, 2 * h, fc=inner, zorder=2.1))
    frame(0, 0, 0.25, 0.25, 0.075, '#000000')
    frame(-0.70, 0.06, 0.17, 0.20, 0.035, '#101521')
    frame(0.70, 0.06, 0.17, 0.20, 0.035, '#101521')
    im = seen()
    ax.imshow(im, extent=(-0.70 - 0.15, -0.70 + 0.15, 0.06 - 0.15, 0.06 + 0.15), origin='lower', zorder=2.3, interpolation='antialiased')
    q = math.pi / 2 + 2 * math.pi * np.arange(6) / 5
    P = np.column_stack([0.70 + 0.13 * np.cos(q), 0.05 + 0.13 * np.sin(q)])
    for k in range(5):
        ax.plot(*zip(P[k], P[(k + 2) % 5]), color=BLUE, lw=2, zorder=2.3)
    ax.plot(P[:, 0], P[:, 1], color=GOLD, lw=3.5, zorder=2.4)
    for x in (-0.70, 0, 0.70):                                              # lamps over the pictures
        w = 0.30 if x == 0 else 0.20
        ax.add_patch(mp.Polygon([(x - 0.05, 0.86), (x + 0.05, 0.86), (x + w, 0.36), (x - w, 0.36)], closed=True, fc='#ffe9b0', alpha=0.10, zorder=1.5))
        ax.add_patch(mp.Rectangle((x - 0.06, 0.85), 0.12, 0.05, fc='#e8dcc0', zorder=2))
    def person(x, y, h, c):
        ax.add_patch(mp.Ellipse((x, y), 0.34 * h, 0.05 * h, fc='#000000', alpha=0.35, zorder=2.8))
        ax.add_patch(mp.Polygon([(x - 0.075 * h, y), (x - 0.015 * h, y), (x, y + 0.38 * h), (x + 0.015 * h, y), (x + 0.075 * h, y), (x + 0.12 * h, y + 0.78 * h), (x + 0.05 * h, y + 0.84 * h),
                                 (x - 0.05 * h, y + 0.84 * h), (x - 0.12 * h, y + 0.78 * h)], closed=True, fc=c, ec='none', zorder=3))
        ax.add_patch(mp.Circle((x, y + 0.92 * h), 0.075 * h, fc=c, zorder=3))
    person(-0.36, -0.84, 0.52, '#120d18'); person(-0.20, -0.86, 0.36, '#1c1322')
    done(fig)
    # 2. the hole, from above
    fig, ax = page('#0a0d18')
    g = np.random.default_rng(5)
    x, y = g.uniform(-1, 1, 420), g.uniform(-1, 1, 420)
    ax.scatter(x, y, s=g.uniform(0.4, 3.2, 420) ** 2, color='#dfe6ff', alpha=0.8, lw=0, zorder=1)
    a = 0.95
    sc = 0.31 / math.sqrt(2 * horizons(1, a)[0])
    for r in np.linspace(1.55, 5.2, 15):                                    # dust, dragged at Kerr's own rates
        w = 2 * a / (r * (r * r + a * a) + 2 * a * a)
        R = sc * math.sqrt(r * r + a * a)
        for j in range(7):
            p0 = g.uniform(0, 2 * math.pi)
            q = np.linspace(p0, p0 + 0.35 + 3.2 * w, 40)
            c = np.concatenate([np.tile(rgb('#ffcf7a' if r < 2.6 else '#ff9a5c' if r < 3.8 else '#c96f8f'), (39, 1)), np.linspace(0, 0.95, 39)[:, None]], 1)
            X, Y = R * np.cos(q), R * np.sin(q)
            ax.add_collection(LineCollection(np.stack([np.column_stack([X[:-1], Y[:-1]]), np.column_stack([X[1:], Y[1:]])], 1), colors=c, linewidths=7.5, zorder=2))
    ax.add_patch(mp.Circle((0, 0), sc * math.sqrt(4 + a * a), fc=PURPLE, alpha=0.33, zorder=3))
    ax.add_patch(mp.Circle((0, 0), sc * math.sqrt(4 + a * a), fc='none', ec=PURPLE, lw=5, zorder=3.1))
    ax.add_patch(mp.Circle((0, 0), 0.31, fc='#000000', ec=GOLD, lw=9, zorder=4))
    done(fig)
    # 3. E8 in its Coxeter plane
    fig, ax = page('#0c2326')
    light(ax, '#071517', '#1d5a58', 0, 0, 0.75)
    V, P = e8_roots()
    P = 0.94 * P
    i, j = np.nonzero(np.triu(np.abs(V @ V.T - 1) < 1e-9))
    ax.add_collection(LineCollection(np.stack([P[i], P[j]], 1), colors=TEAL, linewidths=0.7, alpha=0.35, zorder=2))
    ax.scatter(P[:, 0], P[:, 1], s=150, color=GOLD, lw=0, zorder=3)
    ax.add_patch(mp.Circle((0, 0), 0.99, fc='none', ec=GOLD, lw=7, zorder=4))
    ax.add_patch(mp.Circle((0, 0), 0.25, fc='#000000', ec='none', zorder=5))
    done(fig)
    # 4. the staircase
    fig, ax = page('#1b2a44')
    light(ax, '#121c30', '#4a6a9a', 0, 0.1, 0.8)
    n = (12, 12, 9, 9)
    Q = stairs(ax, 0, -0.03, 0.112, 1.0, n=n, thick=1.7, zorder=2)
    for k in (3, 17, 33):
        ax.add_patch(mp.Circle((Q[k, 0], Q[k, 1] + 0.045), 0.030, fc='#ffffff', ec='none', zorder=6))
    ax.add_patch(mp.Rectangle((-0.27, -0.27), 0.54, 0.54, fc=GOLD, ec='#5a3b0c', lw=3, zorder=7))
    done(fig)
    np.save(data_path(work, 'p5_stairs_pics.npy'), np.array(out))


def prepare(work):
    if not os.path.exists(data_path(work, 'p5_stairs_pics.npy')):
        paint(work)


@lru_cache(maxsize=1)
def stack():
    """The pictures at six sizes, all in one long table, and where each starts."""
    A = np.load(data_path(workdir(), 'p5_stairs_pics.npy')).astype(np.float32) / 255
    flat, off, size = [], np.zeros((4, 6), int), []
    pos = 0
    B_ = A
    for q in range(6):
        size.append(B_.shape[1])
        for k in range(4):
            off[k, q] = pos
            flat.append(B_[k].reshape(-1, 3))
            pos += B_.shape[1] ** 2
        m = B_.shape[1] // 2
        B_ = B_.reshape(4, m, 2, m, 2, 3).mean((2, 4))
    return np.concatenate(flat), off, np.array(size)


ROUND = np.array([False, False, True, True])          # which pictures stand in a round window


def pic(z, step):
    """The colour of the picture at log z, for pixels that are `step` apart in log z. The picture is the same at 256 z."""
    T, off, size = stack()
    m = np.exp(np.mod(z.real, L_) - L_)
    c, s = np.cos(z.imag), np.sin(z.imag)
    x, y = m * c, m * s
    k = np.floor(-np.log(np.maximum(np.maximum(np.abs(x), np.abs(y)), 1e-9)) / math.log(4)).astype(int)
    f = 4.0 ** k
    x, y, r, lev = x * f, y * f, m * f, k % 4
    out = ROUND[lev] & (r > 1)
    x, y, r, lev = np.where(out, x / 4, x), np.where(out, y / 4, y), np.where(out, r / 4, r), np.where(out, (lev - 1) % 4, lev)
    q = np.clip(np.log2(np.maximum(r * step * PX / 2, 1.0)), 0, 5).round().astype(int)
    n = size[q]
    X, Y = np.clip((x + 1) / 2 * n - 0.5, 0, n - 1.001), np.clip((y + 1) / 2 * n - 0.5, 0, n - 1.001)
    i, j = X.astype(int), Y.astype(int)
    u, v = (X - i)[..., None].astype(np.float32), (Y - j)[..., None].astype(np.float32)
    b = off[lev, q] + j * n + i
    return (T[b] * (1 - u) + T[b + 1] * u) * (1 - v) + (T[b + n] * (1 - u) + T[b + n + 1] * u) * v


PPU = 84


def plate(x0, x1, y0, y1, ppu=None):
    ppu = ppu or PPU
    nx, ny = int((x1 - x0) * ppu), int((y1 - y0) * ppu)
    return np.meshgrid(x0 + (np.arange(nx) + 0.5) / ppu, y0 + (np.arange(ny) + 0.5) / ppu)


def lay(ax, im, a, ext, zorder=3):
    ax.imshow(np.concatenate([im, np.broadcast_to(np.asarray(a, np.float32)[..., None] if np.ndim(a) else np.full(im.shape[:2] + (1,), a, np.float32), im.shape[:2] + (1,))], -1),
              extent=ext, origin='lower', zorder=zorder, interpolation='bilinear')
    ax.set_xlim(0, 16); ax.set_ylim(0, 9)


LAID = complex(math.log(4.8), math.radians(72))        # how the finished picture is laid: zoomed and turned so that the visitors stand upright


def gallery(ax, cx, cy, h, a, twist=1.0, zoom=0.0, corner=1.0, zorder=3, round_=False, back=0.0):
    """The picture in a square of half-side h. twist 0: plain, held `zoom` deep; twist 1: closed up by the power map. `back`: moved on along its own spiral."""
    if a <= 0:
        return
    X, Y = plate(cx - h, cx + h, cy - h, cy + h)
    w = ((X - cx) + 1j * (Y - cy)) / h
    z = np.log(np.where(np.abs(w) < 1e-6, 1e-6, w))
    step = 1 / (PPU * h) / np.maximum(np.abs(w), 1e-3)
    if twist:
        im = pic((z + LAID) / ALPHA + back * L_, step / abs(ALPHA))
    else:
        im = pic(z - zoom, step)
    al = a if not round_ else a * np.clip((1 - np.abs(w)) * h * PPU / 2, 0, 1)
    lay(ax, im, al, (cx - h, cx + h, cy - h, cy + h), zorder)
# ------------------------------------------------------------------------------------------------------------------ the acts

def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    c2, s6, s7 = cue(B, 2, 'Take a'), B.s(6), B.s(7)
    if t < 0.62:
        spiral(ax)
        return
    if t < cue(B, 1, 'Put steps') + 1.6:
        act_cone(ax, t, B)
    if cue(B, 1, 'Put steps') - 0.2 < t < c2 + 0.8:
        act_steps(ax, t, B)
    if c2 - 0.1 < t < s6 + 0.7:
        act_bar(ax, t, B)
    if s6 - 0.2 < t < s7 + 0.7:
        act_heat(ax, t, B)
    if t > s7 - 0.1:
        act_print(ax, t, B)


# ------------------------------------------------------------------------------------------------------- a spiral, a cone, and a ring

K = math.log(STEP) / (2 * math.pi)
U_END = math.log(2.65 / 0.10) / K                    # where the shared spiral leaves its picture: 0.95 + 2.65 = 3.6 from the middle
RING = 2.75                                          # the ring the eye sees from the tip
HALF = math.radians(38)                              # the cone's half angle


def act_cone(ax, t, B):
    s1 = B.s(1)
    c_turn, c_same, c_large, c_cone, c_eye, c_tip = (cue(B, 0, f) for f in ('After every', 'the same picture', 'only larger', 'Now draw', 'bring your', 'the tip'))
    c_look, c_lands, c_ring, c_put = (cue(B, 1, f) for f in ('larger and', 'Every turn', 'closes into', 'Put steps'))
    al = gone(t, c_put - 0.12, 0.15)
    g = ease((t - c_large + 0.4) / 1.0)                                     # the hole draws back to a point: distance from the edge is all that is left
    z = keyed(t, [(c_same - 0.1, 0.0), (c_cone - 0.1, 1.0)]) + max(0.0, t - c_look) * 0.10       # and the picture grows by one step
    al_ = lerp(math.pi / 2, HALF, ease((t - c_cone - 0.2) / 1.6))
    psi, dist, F, tz, pit = keyed(t, [(c_cone - 0.1, (0.0, 60.0, 60.0, 0.0, 0.0)), (c_cone + 1.5, (1.15, 24.0, 33.0, 1.45, 0.16)), (c_tip + 0.2, (1.05, 24.0, 34.5, 1.45, 0.14)),
                                      (c_ring + 0.3, (0.0, 0.0, RING / math.tan(HALF), 0.0, 0.0))])
    v = np.array([-math.sin(psi) * math.cos(pit), -math.sin(pit), -math.cos(psi) * math.cos(pit)])
    E = Eye(np.array([0, 0, -tz]) - dist * v, v, (math.cos(psi), 0, -math.sin(psi)), F)
    r0, sc = 0.95 * (1 - g), lerp(1.0, 3.6 / 2.65, g)
    far = ease((t - c_cone) / 1.5)
    def place(u):
        """The spiral at the winding u, grown by z steps: on the page, with its depth."""
        rho = r0 + sc * 0.10 * np.exp(K * u) * STEP ** z
        return E(np.column_stack([rho * math.sin(al_) * np.cos(u), rho * math.sin(al_) * np.sin(u), -rho * math.cos(al_)])), rho
    top_u = U_END - 2 * math.pi * z + 2 * math.pi * 0.0
    u = np.linspace(top_u - 14 * math.pi, top_u, 2600)
    (x, y, d), rho = place(u)
    ok = d > 0.02
    glow(ax, np.where(ok, x, np.nan), np.where(ok, y, np.nan), GREEN, al, lw=2.6, r=2, zorder=3)
    # the cone itself
    c = far * (1 - ease((t - c_tip - 0.7) / 1.4)) * al
    if c > 0:
        q = np.linspace(0, 2 * math.pi, 40)
        for rr in (3.6, 1.9, 1.0):
            X, Y, D = E(np.column_stack([rr * math.sin(al_) * np.cos(q), rr * math.sin(al_) * np.sin(q), np.full_like(q, -rr * math.cos(al_))]))
            ax.plot(X, Y, color=GREY, lw=1.4, alpha=0.5 * c, zorder=1.5)
        for a in np.linspace(0, 2 * math.pi, 13)[:-1]:
            X, Y, D = E(np.array([[0, 0, 0], [3.6 * math.sin(al_) * math.cos(a), 3.6 * math.sin(al_) * math.sin(a), -3.6 * math.cos(al_)]], float))
            ax.plot(X, Y, color=GREY, lw=1.0, alpha=0.35 * c, zorder=1.4)
        X, Y, D = E(np.zeros(3))
        eye_glyph(ax, float(X) - 0.42, float(Y), c * at(t, c_eye - 0.7), s=0.42)
    # beads, one at every step of a turn, each as large as it is far
    b0 = at(t, c_turn + 0.1, 0.8)
    n = N * 6
    j = np.arange(n)
    ub = top_u - 2 * math.pi * j / N
    # the beads keep to their places on the turning picture: whole steps from a fixed one
    first = math.ceil((U_END - top_u) * N / (2 * math.pi) - 1e-9)
    ub = U_END - 2 * math.pi * (j + first) / N
    (x, y, d), rho = place(ub)
    size = 0.085 * rho * F / np.maximum(d, 1e-3)
    same = (j + first) % N == 0                                             # those on one line out of the middle
    for k in np.argsort(-d):
        if d[k] < 0.02 or size[k] < 0.006 or not np.isfinite(x[k]):
            continue
        a = al * min(1.0, 4 * b0 - 3.0 * (0 if same[k] else 0.75)) if b0 < 1 else al
        if a > 0:
            ax.add_patch(mp.Circle((x[k], y[k]), size[k], fc=GOLD if same[k] else '#e9e2cf', ec='#101820', lw=1.0, alpha=a, zorder=4 + 0.001 * k))
    # the hole
    if g < 1:
        ax.add_patch(mp.Circle((CX, CY), 0.95 * (1 - g), fc='#000000', ec=GOLD, lw=3.2, zorder=6))
    k = at(t, c_turn + 0.5) * gone(t, c_cone - 0.3) * al
    txt(ax, 12.1, 5.6, 'once round,', k, size=28, color=YELLOW, slide=0)
    txt(ax, 12.1, 5.0, 'the same factor', k, size=28, color=YELLOW, slide=0)
    k = at(t, c_look) * gone(t, c_ring - 0.2) * al
    txt(ax, 12.2, CY, 'larger and farther\nlook alike', k, size=28, color=YELLOW, linespacing=1.15, slide=0)
    if 0.62 < t < c_turn + 0.4:                                             # light, on its way out
        uu = U_END - 2 * math.pi * 2.6 * (1 - ease((t - 0.62) / (c_turn + 0.2 - 0.62)))
        (x, y, _), _ = place(np.array([uu]))
        glowdot(ax, x[0], y[0], GREEN, min(1.0, (t - 0.62) / 0.3) * gone(t, c_turn + 0.1, 0.3), ms=14, zorder=7)
    if c_turn + 0.4 < t < c_same + 0.2:                                      # once round, from one gold bead to the next, and again
        v = 3.0 * min(1.0, (t - c_turn - 0.4) / (c_same - 0.3 - c_turn - 0.4))
        uu = np.linspace(max(0.0, v - 0.9), v, 80)
        (x, y, _), _ = place(U_END - 2 * math.pi * (3 - uu))
        k = gone(t, c_same - 0.2, 0.4)
        glow(ax, x, y, YELLOW, 0.9 * k, lw=4.5, r=2, zorder=5.5)
        glowdot(ax, x[-1], y[-1], YELLOW, k, ms=14, zorder=6.5)
        for q in range(int(v) + 1):                                         # how far from the edge it was, each time it came by
            (x, y, _), rho = place(np.array([U_END - 2 * math.pi * (3 - q)]))
            e = np.array([math.cos(U_END), math.sin(U_END)])
            ax.plot([CX + 0.95 * e[0], x[0]], [CY + 0.95 * e[1], y[0]], color=YELLOW, lw=3.0, alpha=0.9 * k, zorder=6.3)
    if t > c_ring:                                                          # round, and round again: one closed ring
        q = -0.6 + 3.4 * (t - c_ring) + np.linspace(-1.1, 0, 40)
        glow(ax, CX + RING * np.cos(q), CY + RING * np.sin(q), YELLOW, al * at(t, c_ring + 0.3), lw=6, r=2, zorder=4.5)


# --------------------------------------------------------------------------------------------------------------------- the steps

SX, SY, SS = 8.0, 4.65, 1.16


def act_steps(ax, t, B):
    c_put, c_climb, c_ever, c_that, c_simple = cue(B, 1, 'Put steps'), cue(B, 1, 'you climb'), cue(B, 1, 'for ever'), B.s(2), cue(B, 2, 'Take a')
    out = ease((t - c_simple + 0.1) / 0.8)
    Q = stairs(ax, 0, 0, 1.0, 0)
    m = len(Q)
    sc = SS * (1 - 0.35 * out)
    al = 1 - out
    # each bead goes to its step, then the steps rise
    P = np.column_stack([SX + sc * Q[:, 0], SY + sc * Q[:, 1]])
    go = ease((t - c_put + 0.1) / 1.0)
    lift = np.array([ease((t - c_put - 0.7 - 0.05 * i) / 0.45) for i in range(m)])
    stairs(ax, SX, SY, sc, al, lift=lift)
    if go < 1 or lift.min() < 1:
        b = np.mod(U_END - 2 * math.pi * np.arange(m) / m, 2 * math.pi)
        qa = np.mod(np.arctan2(Q[:, 1], Q[:, 0]), 2 * math.pi)
        o = np.argsort(b)
        k0 = int(np.argmin([np.sum(np.abs(np.angle(np.exp(1j * (b[np.roll(o, k)] - qa))))) for k in range(m)]))
        b = b[np.roll(o, k0)]
        for i in range(m):
            x, y = lerp(CX + RING * math.cos(b[i]), P[i, 0], go), lerp(CY + RING * math.sin(b[i]), P[i, 1], go)
            ax.add_patch(mp.Circle((x, y), lerp(0.085 / math.sin(HALF) * RING, 0.16, go), fc='#e9e2cf', ec='#101820', lw=1, alpha=al * (1 - lift[i]) * at(t, c_put, 0.3), zorder=8))
    # someone climbing, for ever
    if t > c_climb - 0.2:
        w = (t - c_climb + 0.2) / 0.34
        i, f = int(w) % m, w % 1.0
        e = ease(min(1.0, f / 0.75))
        x, y = lerp(P[i, 0], P[(i + 1) % m, 0], e), lerp(P[i, 1], P[(i + 1) % m, 1], e) + 0.16 + 0.42 * math.sin(math.pi * min(1.0, f / 0.75))
        for k in range(1, 6):                                               # the steps just taken
            j = (i - k + 1) % m
            if w > k - 1:
                ax.add_patch(mp.Circle((P[j, 0], P[j, 1]), 0.10, fc=YELLOW, alpha=al * 0.55 * (1 - k / 6), lw=0, zorder=8))
        glowdot(ax, x, y, YELLOW, al * at(t, c_climb), ms=17, zorder=10)
    k = at(t, cue(B, 2, 'Roger')) * al
    txt(ax, SX, 0.98, 'Lionel and Roger Penrose, 1958', k, size=26, color=YELLOW, ha='center', slide=0)


# -------------------------------------------------------------------------------------------------------------------- the three beams

@lru_cache(maxsize=1)
def middle():
    """The point of the page at which the good eye sees the middle of the drawing, as a direction."""
    X, Y, _ = Eye(E0, DIR, RIGHT, 1.0, 0, 0)(np.concatenate([f for S in tribar()[0] + tribar()[1] for f in S]))
    return (X.min() + X.max()) / 2, (Y.min() + Y.max()) / 2


def slide_at(t, B):
    """How far each beam has been slid along the lines of sight, times its first distance."""
    c_slide, c_grow, c_mend, c_moves, c_next, c_on = (cue(B, 4, f) for f in ('So slide', 'the drawing', 'Mend one', 'the gap moves', 'Mend that', 'it moves on'))
    c_mult = cue(B, 5, 'multiply the')
    q = 1 / LAM
    k3 = keyed(t, [(c_slide + 0.2, 1.0), (c_grow, 1.05), (c_grow + 0.6, 1.05), (c_mend, 1.0), (c_mend + 0.2, 1.0), (c_moves + 1.1, q)])
    k2 = keyed(t, [(c_next + 0.1, 1.0), (c_on + 1.0, q)])
    k1 = 1.0
    if t > c_mult - 0.6:                                                    # any distances at all: a misfit at every joint
        g = ease((t - c_mult + 0.6) / 0.8) * gone(t, B.e(5) - 1.0, 0.9)
        v = max(0.0, t - cue(B, 5, 'no choice') + 0.2)                      # first held, so that the three can be read; then anything goes
        d1, d2, d3 = (g * (c + 0.09 * math.sin(f * v)) for c, f in ((-0.10, 2.3), (0.10, 1.7), (0.0, 2.9)))
        k1, k2, k3 = k1 * math.exp(d1), k2 * math.exp(d2), k3 * math.exp(d3)
    return k1, k2, k3


def misfits(k):
    """At each joint, how many times farther the next beam is than this one."""
    return k[1] / k[0], k[2] / k[1], k[0] / (LAM * k[2])


def act_bar(ax, t, B):
    s3, s4, s5, s6 = B.s(3), B.s(4), B.s(5), B.s(6)
    c_simple, c_corner = cue(B, 2, 'Take a'), cue(B, 2, 'Every corner')
    c_solid, c_one, c_step, c_gap = (cue(B, 3, f) for f in ('These are', 'the one place', 'Step aside', 'and there'))
    al = at(t, c_simple + 0.1, 0.8) * gone(t, s6 - 0.1, 0.7)
    k = slide_at(t, B)
    # the eye's way: from the one good point, round to the side
    yaw, pitch, dist, F, cx, cy, tz = keyed(t, [(c_step - 0.1, (0.0, 0.0, FAR, 1.34 * FAR, 8.0, 4.5, 0.0)), (c_gap + 0.9, (-0.95, 0.22, FAR + 3, 1.10 * (FAR + 3), 8.3, 4.3, 0.0)),
                                                (s4 - 0.1, (-1.12, 0.25, FAR + 3, 1.10 * (FAR + 3), 8.3, 4.3, 0.0)), (s4 + 2.0, SIDE)])
    good = t < c_step - 0.05
    base = FAR + LB / math.sqrt(3) * 1.5                                    # the middle of the thing, in depth
    if good:
        mx, my = middle()
        roll = 0.10 * math.sin(0.55 * (t - c_simple))
        E = Eye(E0, DIR, math.cos(roll) * RIGHT + math.sin(roll) * np.cross(RIGHT, DIR), F)
        w = complex(mx, my) * complex(math.cos(roll), -math.sin(roll))
        E.cx, E.cy = cx - F * w.real, cy - F * w.imag
    else:
        mx, my = middle()
        a = ease((t - c_step + 0.1) / 1.6)
        E1 = E0 + base * (DIR + mx * RIGHT + my * np.cross(RIGHT, DIR))     # a point in the middle of the drawing
        E = orbit_eye(yaw, pitch, dist, F, cx, cy, E1 + tz * DIR)
        if a < 1:                                                           # leave the good point without a jump
            v = lerp(DIR, E.v, a)
            C = lerp(E0, E.C, a)
            E = Eye(C, v, lerp(RIGHT, E.r, a), lerp(1.34 * FAR, E.F, a), 0, 0)
            X, Y, _ = E(E1)
            E.cx, E.cy = lerp(8.0, cx, a) - float(X), lerp(4.5, cy, a) - float(Y)
    q = 1.1 * max(0.0, t - c_solid) if t < c_step + 1.0 else 0.0            # a lamp carried round it, so that it is seen to be solid
    g = at(t, c_solid, 0.8) * gone(t, c_step - 0.6, 0.6)
    lamp = tuple(lerp(b, 0.62 + 0.42 * math.cos(2.4 * q + o), g) for b, o in zip((0.60, 1.0, 0.36), (2.2, 0.0, 4.2)))
    im = raster(slid(k), E, 16, 9, 80, lamp, mid=(8.0, 4.5))
    spot = at(t, c_corner - 0.2, 0.4) * gone(t, c_solid - 0.6, 0.5)
    show(ax, im, 8.0, 4.5, 16, 9, al * (1 - 0.72 * spot))
    if spot > 0:                                                            # one corner at a time
        w = min(2.999, max(0.0, (t - c_corner + 0.1) / max(0.3, (c_solid - 0.4 - c_corner) / 3)))
        c3 = [np.array([LB, 0, 0.0]), np.array([LB, LB, 0.0]), np.array([0.0, 0, 0])]
        yy, xx = np.mgrid[0:im.shape[0], 0:im.shape[1]]
        for i in range(3):
            f = spot * (1.0 if int(w) == i else 0.0)
            if f <= 0:
                continue
            X, Y, _ = E(c3[i])
            X, Y = float(X), float(Y)
            r = np.hypot((xx + 0.5) / 80 - X, (yy + 0.5) / 80 - Y)
            m = im.copy()
            m[..., 3] *= np.clip((1.25 - r) / 0.06, 0, 1)
            show(ax, m, 8.0, 4.5, 16, 9, al * f, zorder=4)
            th = np.linspace(0, 2 * math.pi, 100)
            glow(ax, X + 1.25 * np.cos(th), Y + 1.25 * np.sin(th), GREEN, al * f, lw=3, r=2, zorder=5)
            txt(ax, X + (1.5 if X > 8.2 else -1.5 if X < 7.8 else 1.5), Y + 0.5, 'fine', al * f, size=30, color=GREEN, ha='left' if X > 7.8 else 'right', slide=0)
    # the gap
    f = al * at(t, c_gap + 0.4) * gone(t, s4 + 0.3)
    side = al * at(t, s4 + 0.8, 1.0)
    fs = misfits(k)
    ends = [(E0 + k[i] * (JOINTS[i] - E0), E0 + (k[(i + 1) % 3] if i < 2 else LAM * k[2]) * (JOINTS[i] - E0)) for i in range(3)]
    ends[2] = (E0 + k[0] * (JOINTS[2] - E0), E0 + LAM * k[2] * (JOINTS[2] - E0))
    for i in range(3):
        if abs(math.log(fs[i])) < 0.004:
            continue
        a = max(f if i == 2 else 0.0, side)
        if a > 0:
            X, Y, _ = E(np.array(ends[i]))
            glow(ax, X, Y, RED, a, lw=4.5, r=2, zorder=6)
            for x, y in zip(X, Y):
                ax.plot([x], [y], 'o', ms=8, color=RED, alpha=a, mec='none', zorder=6.2)
    if f > 0:
        X, Y, _ = E(np.array(ends[2]))
        txt(ax, float(X.mean()) + 0.2, float(Y.mean()) + 0.55, 'the gap', f, size=30, color=RED, ha='center', slide=0)
    if side > 0:
        act_sight(ax, t, B, E, k, fs, side)


SIDE = (-2.35, 0.30, 13.0, 13.0, 9.5, 3.6, 0.0)


def act_sight(ax, t, B, E, k, fs, a):
    """From the side: the eye, its lines of sight, the beams strung on them; what the eye sees; and the misfits, multiplied once round."""
    s4, s5 = B.s(4), B.s(5)
    c_dir, c_draw = cue(B, 4, 'An eye'), cue(B, 4, 'the drawing')
    X, Y, _ = E(E0)
    X, Y = float(X), float(Y)
    for J in JOINTS:                                                        # the lines of sight through the three joints
        P = E0 + np.array([[0.02], [1.75]]) * (J - E0)
        x, y, _ = E(P)
        ax.plot(x, y, color=GREY, lw=1.6, ls=(0, (4, 4)), alpha=0.65 * a, zorder=2)
    eye_glyph(ax, X - 0.30, Y, a, s=0.42)
    # what the eye sees, drawn afresh from the good point with the beams where they now are: it never changes
    im = seen(k)
    w = 1.38
    b = a * at(t, c_dir + 0.6, 0.8)
    ix, iy = 2.15, 7.05
    ax.add_patch(mp.Rectangle((ix - w, iy - w), 2 * w, 2 * w, fc='#0f1522', ec=GREY, lw=1.8, alpha=0.95 * b, zorder=7))
    show(ax, im, ix, iy, 2 * w * 0.86, 2 * w * 0.86, b, zorder=7.5)
    lit = math.exp(-((t - c_draw - 0.8) / 0.6) ** 2)
    ax.add_patch(mp.Rectangle((ix - w, iy - w), 2 * w, 2 * w, fc='none', ec=YELLOW, lw=4, alpha=b * lit, zorder=7.6))
    txt(ax, ix + w + 0.25, iy + 1.12, 'what the eye sees', b * gone(t, s5 + 0.2), size=26, color=GREY, slide=0)
    # the misfits, multiplied: lengths here are logarithms, so once round they stack
    c_mult, c_one, c_dont, c_none, c_wrong, c_loop = (cue(B, 5, f) for f in ('multiply the', 'If they make', "If they don't", 'no choice', 'Nothing is', "It's the loop"))
    m = a * at(t, c_mult - 0.5, 0.7)
    if m > 0:
        bx, by, u = 8.3, 6.3, 3.5
        ax.plot([bx - 0.35, bx + 1.15], [by, by], color=WHITE, lw=2.4, alpha=m, zorder=8)
        y = by
        tot = sum(math.log(v) for v in fs)
        for i, v in enumerate(fs):
            h = -u * math.log(v) * at(t, c_mult + 0.25 * i, 0.5)
            ax.add_patch(mp.Rectangle((bx + 0.26 * i, min(y, y + h)), 0.22, abs(h), fc=(RED, PINK, '#ff9a7a')[i], alpha=0.95 * m, lw=0, zorder=8))
            y += h
        ax.plot([bx - 0.35, bx + 1.15], [y, y], color=RED, lw=3, alpha=m * at(t, c_mult + 0.8), zorder=8)
        txt(ax, bx + 1.3, y, f'once round: \u00d7 {1 / math.exp(tot):.2f}', m * at(t, c_mult + 0.8), size=28, color=RED, slide=0)
        txt(ax, bx + 1.3, by, '\u00d7 1: can be built', m * at(t, c_one), size=26, color=GREEN, slide=0)
    c_go = s5 + 0.1
    if c_go - 0.1 < t < c_loop + 0.2:                                       # someone sent once round, along the beams and over the gaps
        ch = [E0 + k[0] * (np.array([0, 0, 0.0]) - E0), E0 + k[0] * (np.array([LB, 0, 0.0]) - E0), E0 + k[0] * (JOINTS[0] - E0), E0 + k[1] * (JOINTS[0] - E0),
              E0 + k[1] * (np.array([LB, LB, 0.0]) - E0), E0 + k[1] * (JOINTS[1] - E0), E0 + k[2] * (JOINTS[1] - E0), E0 + LAM * k[2] * (JOINTS[2] - E0),
              E0 + k[0] * (JOINTS[2] - E0), E0 + k[0] * (np.array([0, 0, 0.0]) - E0)]
        x, y, _ = E(np.array(ch))
        w = ((t - c_go) / 2.7) % 1.0
        qx, qy = partial(x, y, max(1e-3, w))
        m_ = resample(qx, qy, 60)
        ax.plot(*m_, color=WHITE, lw=3, alpha=0.75 * a * min(1, (1 - w) / 0.1), zorder=8.5)
        glowdot(ax, qx[-1], qy[-1], YELLOW, a, ms=16, zorder=9)
    z = a * at(t, c_loop - 0.1, 0.5)
    if z > 0:                                                               # the loop itself, run round
        th = -2 * math.pi * ((t - c_loop) / 1.6) % (2 * math.pi)
        q = np.linspace(0, 1.6 * math.pi, 60) + th
        glow(ax, ix + 0.62 * np.cos(q), iy - 0.12 + 0.62 * np.sin(q), RED, z, lw=4, r=2, zorder=9)


# ------------------------------------------------------------------------------------------------------------------- the hole's misfit

SLOW = 0.99                                          # the spin the hole starts from, over full spin: one turn on is still in the picture


def heat_of(s):
    D = math.sqrt(max(0.0, 1 - s * s))
    return D / (2 * (1 + D))


def act_heat(ax, t, B):
    s6, s7 = B.s(6), B.s(7)
    c_hole, c_mis, c_grown, c_spin, c_shr, c_full, c_gone, c_close, c_built, c_but, c_cold, c_so, c_heat = (cue(B, 6, f) for f in (
        'the hole', 'The misfit', 'has grown', 'Spin the', 'the misfit shr', 'At full spin', "it's gone", 'closes', 'can be built', 'But full', 'perfectly cold', 'So what', 'is the heat'))
    c_turn_ = cue(B, 6, 'over one')
    al = at(t, s6 + 0.1, 0.8) * gone(t, s7 - 0.1, 0.7)
    s = keyed(t, [(c_spin - 0.1, SLOW), (c_shr + 0.6, 0.996), (c_full - 0.1, 0.996), (c_gone + 0.7, 1.0), (c_so - 0.2, 1.0), (c_so + 1.0, 0.992), (c_turn_, 0.992), (c_turn_ + 1.2, 1.0)])
    lam = 2 * math.pi * math.sqrt(max(0.0, 1 - s * s)) / s                  # the logarithm of the growth in one turn
    cx, cy, r0 = 5.0, 4.4, 1.15
    w = 0.9
    turned = 0.9 * (t - s6)
    lo = -min(60.0, max(10.0, 2 * math.pi * 2.6 / max(lam, 1e-6) / math.pi)) * math.pi
    u = np.linspace(lo if lam > 1e-3 else -2 * math.pi, 2 * math.pi * min(12.0, math.log(3.2) / max(lam, 1e-3) + 1), 6000)
    r = r0 + w * np.exp(lam * u / (2 * math.pi))
    m = r < 3.62
    glow(ax, cx + r[m] * np.cos(u[m]), cy + r[m] * np.sin(u[m]), GREEN, al, lw=2.8, r=2, zorder=3)
    # the light itself, on its way out
    for k in range(5):
        uu = -4 * math.pi + ((turned * 2.2 + k * 1.7 * math.pi) % (8 * math.pi))
        rr = r0 + w * math.exp(lam * uu / (2 * math.pi))
        if rr < 3.62:
            glowdot(ax, cx + rr * math.cos(uu), cy + rr * math.sin(uu), GREEN, al * min(1, (3.62 - rr) / 0.3), ms=9, r=2, zorder=5)
    ax.add_patch(mp.Circle((cx, cy), r0, fc='#000000', ec=GOLD, lw=3.6, alpha=al, zorder=6))
    for k in range(8):
        p = 1.5 * s * turned + 2 * math.pi * k / 8
        ax.plot([cx + 0.80 * r0 * math.cos(p), cx + 0.95 * r0 * math.cos(p)], [cy + 0.80 * r0 * math.sin(p), cy + 0.95 * r0 * math.sin(p)], color=GOLD, lw=3, alpha=0.9 * al, zorder=6.1)
    # the misfit: from one turn to the next, on one line
    r1 = r0 + w * math.exp(lam)
    a = al * at(t, c_mis)
    if r1 - r0 - w > 0.01:
        glow(ax, [cx + r0 + w, cx + min(r1, 3.62)], [cy, cy], RED, a, lw=5.5, r=2, zorder=7)
    glowdot(ax, cx + r0 + w, cy, WHITE, a, ms=11, r=2, zorder=7.5)
    if r1 < 3.62:
        glowdot(ax, cx + r1, cy, WHITE, a, ms=11, r=2, zorder=7.5)
    shut = max(at(t, c_gone + 0.85, 0.4) * gone(t, c_so - 0.3, 0.3), at(t, c_turn_ + 1.35, 0.4))     # only once the ring has closed
    # the two of them, side by side
    x0, y0, H = 11.0, 1.9, 4.6
    k1, k2 = al * at(t, c_grown), al * at(t, c_but, 0.6)
    top_l = 2 * math.pi * math.sqrt(1 - SLOW ** 2) / SLOW
    for x, v, a_, nm in ((x0, lam / top_l, k1, 'misfit'), (x0 + 2.4, heat_of(s) / heat_of(SLOW), k2, 'heat')):
        ax.add_patch(mp.Rectangle((x - 0.42, y0), 0.84, H, fc='#161b26', ec=GREY, lw=1.8, alpha=a_, zorder=3))
        ax.add_patch(mp.Rectangle((x - 0.42, y0), 0.84, H * v, fc=RED, alpha=0.95 * a_, lw=0, zorder=4))
        txt(ax, x, y0 + H + 0.45, nm, a_, size=30, color=RED, ha='center', slide=0)
    k = al * at(t, c_heat - 0.3, 0.5)
    txt(ax, x0 + 1.2, y0 - 1.0, 'they vanish together', k, size=26, color=WHITE, ha='center', slide=0)
    txt(ax, cx, 8.3, 'it closes: it can be built', al * at(t, max(c_close, c_gone + 0.85)) * gone(t, c_so - 0.3, 0.3), size=28, color=GREEN, ha='center', slide=0)
    txt(ax, cx, 0.98, 'full spin', al * shut, size=28, color=GOLD, ha='center', slide=0)
    txt(ax, x0 + 2.4, y0 - 0.45, 'cold', al * at(t, c_cold) * shut, size=28, color=BLUE, ha='center', slide=0)


# ------------------------------------------------------------------------------------------------------------------- the print gallery

S0 = 1.12                                            # the wallpaper's scale: one turn is 7 high
MOVE = LAID - ALPHA * L_                             # the same laying, one whole zoom along, so that the corner of the pattern stays in the frame


def paper(ax, tau, s, a, xc, sc, inside=1.0, edge=1.0):
    """The picture unrolled. tau = 1: rolled up, a square picture round its middle; tau = 0: flat, the logarithm: across is zoom, up is turn. s: how far the
    paper has been tilted (1: all the way). `inside`: how far the paper outside one roll is hidden; `edge`: the same for what lies past the picture's rim."""
    X, Y = plate(0, 16, 0, 9)
    u = ((X - xc) + 1j * (Y - CY)) / sc
    if tau > 1e-3:
        w = 1 + tau * u
        w = np.where(np.abs(w) < 1e-9, 1e-9, w)
        z = np.log(w) / tau
        dz = 1 / (PPU * sc) / np.abs(w)
    else:
        z, dz = u, 1 / (PPU * sc)
    f = ALPHA ** s
    im = pic((z + s * MOVE) / f, dz / abs(f))
    al = np.full(X.shape, float(a), np.float32)
    band = np.clip((math.pi - np.abs(z.imag)) / np.maximum(dz, 1e-9) + 0.5, 0, 1)
    rim = -np.log(np.maximum(np.abs(np.cos(z.imag)), np.abs(np.sin(z.imag))))
    rgt = np.clip((rim - z.real) / np.maximum(dz, 1e-9) + 0.5, 0, 1)
    al = al * ((1 - inside) + inside * band) * ((1 - edge) + edge * rgt)
    lay(ax, im, al, (0, 16, 0, 9), 3)


def rimmed(ax, x0, y0, x1, y1, a, color, lw, head, zorder):
    """An arrow with an even dark rim, to stand out on the paper."""
    from matplotlib.patheffects import Normal, Stroke
    if a <= 0:
        return
    p = mp.FancyArrowPatch((x0, y0), (x1, y1), arrowstyle='-|>', mutation_scale=head, lw=lw, color=color, alpha=min(1, a), shrinkA=0, shrinkB=0, zorder=zorder)
    p.set_path_effects([Stroke(linewidth=lw + 6, foreground='#05060a', alpha=min(1, a)), Normal()])
    ax.add_patch(p)


def act_print(ax, t, B):
    s7, s8, s9, s10 = B.s(7), B.s(8), B.s(9), B.s(10)
    c = [cue(B, 7, f) for f in ('a gallery', 'in its frame', 'in the hole', 'in that', 'in its courtyard', 'the gallery again', 'two hundred')]
    c_un, c_zoom, c_turn, c_wall, c_tilt, c_one, c_up, c_roll, c_walk, c_deep, c_seam = (cue(B, 8, f) for f in (
        'Unroll it', 'with zoom', 'and turn', "it's wall", 'Now tilt', 'one zoom', 'straight', 'roll it back', 'Walk round', 'one gallery', 'and nowhere'))
    l4 = math.log(4)
    H0 = 3.5
    if t < c_un - 0.2:
        z = keyed(t, [(s7, -0.42), (c[0], 0.0), (c[1] - 0.3, 0.0), (c[1] + 0.8, l4 * 0.93), (c[2] - 0.2, l4 * 1.0), (c[2] + 0.8, 2 * l4), (c[3] - 0.1, 2.02 * l4), (c[3] + 0.8, 3 * l4), (c[4] - 0.1, 3.02 * l4),
                      (c[5] + 0.7, 3.80 * l4), (c_un - 0.25, 4 * l4)])
        gallery(ax, CX, CY, H0, at(t, s7 + 0.1, 0.8), twist=0, zoom=z)
        if t > c[6] - 0.6:
            k = at(t, c[6]) * gone(t, c_un - 0.4)
            txt(ax, 12.0, CY, '256 times\nsmaller', k, size=32, color=YELLOW, linespacing=1.15, slide=0)
        return
    # unrolled, tilted, rolled up again
    if t < c_walk - 0.2:
        tau = keyed(t, [(c_un - 0.2, 1.0), (c_un + 1.1, 0.0), (c_roll - 0.1, 0.0), (c_roll + 1.5, 1.0)])
        xc = keyed(t, [(c_un - 0.2, CX + H0), (c_un + 1.1, CX + S0 * L_ / 2), (c_roll - 0.1, CX + S0 * L_ / 2), (c_roll + 1.5, CX + H0)])
        sc = keyed(t, [(c_un - 0.2, H0), (c_un + 1.1, S0), (c_roll - 0.1, S0), (c_roll + 1.5, H0)])
        s = ease((t - c_tilt - 0.2) / (c_up - c_tilt + 0.2))
        out = at(t, c_wall - 0.2, 0.9) * gone(t, c_roll - 1.0, 0.8)         # the paper beyond the one roll
        paper(ax, tau, s, 1.0, xc, sc, inside=1 - 0.80 * out, edge=1 - 0.80 * out)
        f = ALPHA ** s
        P = lambda q: (lambda w: (xc + S0 * w.real, CY + S0 * w.imag))(q * f - s * MOVE)
        o = -L_ - 1j * math.pi
        on = gone(t, c_roll - 0.5, 0.4)
        for v, col, t0, nm, off in ((L_, GOLD, c_zoom, 'zoom', 0.40), (2j * math.pi, BLUE, c_turn, 'turn', 0.62)):
            k = at(t, max(t0 - 0.1, c_un + 0.9)) * on
            (x0, y0), (x1, y1) = P(o), P(o + v)
            rimmed(ax, x0, y0, x1, y1, k, col, 6, 32, 8.1)
            xm, ym = (x0 + x1) / 2, (y0 + y1) / 2
            n = np.array([y1 - y0, x0 - x1]) / math.hypot(x1 - x0, y1 - y0) * (1 if nm == 'zoom' else -1)
            tt = ax.text(xm - off * 1.0 * n[0] * (1 if nm == 'zoom' else -1) * (1 if nm == 'zoom' else -1), ym - off * n[1], nm, fontsize=30, color=col, ha='center', va='center', alpha=k, zorder=9)
            tt.set_bbox(dict(facecolor='#05060a', alpha=0.72 * k, edgecolor='none', pad=4))
        k = at(t, c_one - 0.1) * on
        (x0, y0), (x1, y1) = P(o), P(o + L_ + 2j * math.pi)
        rimmed(ax, x0, y0, x1, y1, k, GREEN, 7.5, 36, 8.3)
        return
    # closed up: walk round it once
    cx = keyed(t, [(c_walk - 0.2, CX), (c_walk + 0.9, 4.75), (s10 - 0.2, 4.75), (s10 + 1.0, CX)])
    c_some, c_loop, c_joint = cue(B, 10, 'Something'), cue(B, 10, 'round the loop'), cue(B, 10, 'fine at')
    end = ease((t - c_some + 0.2) / 1.6)
    h = lerp(H0, 1.7, end)
    drift = max(0.0, t - s9 - 0.3) / 16.0                                   # it goes on into itself, along its own spiral
    if end < 1:
        gallery(ax, cx, CY, h, 1 - ease((t - c_some - 0.5) / 1.1), twist=1, back=-drift)
    go = ease((t - c_walk - 0.5) / max(0.5, c_seam + 1.1 - c_walk - 0.5))
    w = at(t, c_walk) * gone(t, s9 + 0.1, 0.6)
    if w > 0:
        th0, R = math.radians(236), 0.70
        q = th0 - 2 * math.pi * np.linspace(0, go, max(2, int(120 * go) + 2))
        glow(ax, cx + h * R * np.cos(q), CY + h * R * np.sin(q), WHITE, 0.9 * w, lw=4, r=2, zorder=6)
        th = th0 - 2 * math.pi * go
        glowdot(ax, cx + h * R * math.cos(th), CY + h * R * math.sin(th), YELLOW, w, ms=18, zorder=8)
        # the same walk in the plain picture: round once, and down by 256
        z = (complex(math.log(R), th0 - 2 * math.pi * go) + LAID) / ALPHA
        ix, iy, ih = 12.55, CY, 2.35
        ir = 0.62
        w *= at(t, c_walk + 0.75, 0.5)                                      # once the print has moved aside
        gallery(ax, ix, iy, ih, w, twist=0, zoom=-(z.real - math.log(ir)), zorder=4)
        q = z.imag
        glowdot(ax, ix + ih * ir * math.cos(q), iy + ih * ir * math.sin(q), YELLOW, w, ms=16, zorder=8)
        ax.add_patch(mp.Rectangle((ix - ih, iy - ih), 2 * ih, 2 * ih, fc='none', ec=GREY, lw=2, alpha=w, zorder=5))
        txt(ax, ix, iy + ih + 0.42, 'the plain picture', w, size=26, color=GREY, ha='center', slide=0)
    # the tilt is the hole's period
    d = at(t, cue(B, 9, 'And the tilt'), 0.8) * gone(t, s10 - 0.1, 0.6)
    k = at(t, s9 + 1.0) * gone(t, cue(B, 9, 'And the tilt') - 0.3)
    txt(ax, 12.5, 5.2, 'Print Gallery, Escher, 1956', k, size=28, color=YELLOW, ha='center', slide=0)
    txt(ax, 12.5, 4.5, 'read by de Smit and Lenstra, 2003', k, size=24, color=GREY, ha='center', slide=0)
    if d > 0:
        c_per, c_three = cue(B, 9, 'the direction'), cue(B, 9, 'for a hole')
        dx, dy, R = 10.75, 4.55, 3.1
        sp = lerp(0.02, 2 * math.pi / math.sqrt(4 * math.pi ** 2 + L_ ** 2), ease((t - c_per + 0.2) / (c_three + 0.4 - c_per)))
        ang = math.atan2(math.sqrt(1 - sp * sp), sp)
        arrow(ax, dx, dy, dx + R + 0.5, dy, d, color=GREY, lw=2, head=16, zorder=3)
        arrow(ax, dx, dy, dx, dy + R + 0.4, d, color=GREY, lw=2, head=16, zorder=3)
        txt(ax, dx + R + 0.5, dy - 0.38, 'time', d, size=26, color=GREY, ha='right', slide=0)
        txt(ax, dx + 0.18, dy + R + 0.38, 'heat', d, size=26, color=RED, slide=0)
        q = np.linspace(0, math.pi / 2, 60)
        ax.plot(dx + R * np.cos(q), dy + R * np.sin(q), color=YELLOW, lw=2.4, alpha=0.8 * d, zorder=3)
        al_ = float(np.angle(ALPHA))
        ax.plot([dx, dx + (R + 0.35) * math.cos(al_)], [dy, dy + (R + 0.35) * math.sin(al_)], color=GREEN, lw=3, ls=(0, (4, 3)), alpha=d, zorder=4)
        tt = ax.text(dx + (R + 0.5) * math.cos(al_), dy + (R + 0.5) * math.sin(al_), 'the tilt', fontsize=26, color=GREEN, alpha=d, va='bottom')
        x, y = dx + R * math.cos(ang), dy + R * math.sin(ang)
        glow(ax, [dx, x], [dy, y], GOLD, d * at(t, c_per - 0.3), lw=5, r=2, zorder=5)
        glowdot(ax, x, y, GOLD, d * at(t, c_per - 0.3), ms=15, zorder=6)
        top(ax, 11.6, 2.35, 0.62, 1.0, sp, t, d * at(t, c_per - 0.3), inner=False)
        txt(ax, 13.3, 2.35, '3/4 of\nfull spin', d * at(t, c_three), size=28, color=GOLD, slide=0)
    if end > 0:
        q = min(1.0, max(0.0, (t - c_joint) / (cue(B, 10, 'flux') + 0.2 - c_joint)))
        loop(ax, a=ease((t - c_some - 0.2) / 0.5), upto=max(1e-3, q) if q < 1 else 1.0)
