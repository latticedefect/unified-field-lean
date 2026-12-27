"""The pictures that neighbouring chapters of Parts IV and V share: a chapter ends on one and the next opens on the same one, in the same place, so
the cut between them cannot be seen. Every function draws at rest when called with its defaults; that is the picture both chapters must show at the cut.
"""
import itertools
from kit import *

CX, CY = 8.0, 4.4


def at_pole(th, ph, zoom=0.0, turn=0.0):
    """A star at the angle th from the pole and ph round it, for an observer boosted toward the pole with the rapidity `zoom` and turned by `turn`:
    w = tan(th/2) e^(i ph) goes to e^(-zoom + i turn) w (the pole is where the stars gather)."""
    return 2 * np.arctan(np.tan(np.asarray(th, float) / 2) * math.exp(-zoom)), np.asarray(ph, float) + turn


def on_sky(th, ph, cx=CX, cy=CY, R=3.3, tilt=0.42):
    """The place of a star on the picture of the sky: the sphere of directions seen from outside, its pole up and tipped to the eye. Returns x, y, depth."""
    th, ph = np.asarray(th, float), np.asarray(ph, float)
    x, y, z = np.sin(th) * np.cos(ph), np.cos(th), np.sin(th) * np.sin(ph)
    return cx + R * x, cy + R * (y * math.cos(tilt) - z * math.sin(tilt)), y * math.sin(tilt) + z * math.cos(tilt)


@lru_cache(maxsize=None)
def stars(n=420, seed=11):
    g = np.random.default_rng(seed)
    return np.arccos(g.uniform(-1, 1, n)), g.uniform(0, 2 * math.pi, n), g.uniform(0.25, 1.0, n) ** 2


def sky(ax, zoom=0.0, turn=0.0, a=1.0, cx=CX, cy=CY, R=3.3, tilt=0.42, zorder=2):
    """The sky: a glass ball of directions with its stars; `zoom` gathers them at the pole, `turn` turns them round it. IV.1 is made of it; IV.7 ends on it, V.1 opens on it."""
    if a <= 0:
        return
    ax.add_patch(mp.Circle((cx, cy), R, fc='#0f1522', ec=DIM, lw=1.8, alpha=a, zorder=zorder))
    th, ph, m = stars()
    th, ph = at_pole(th, ph, zoom, turn)
    x, y, z = on_sky(th, ph, cx, cy, R, tilt)
    c = np.ones((len(m), 4))
    c[:, 3] = np.where(z > 0, 0.95, 0.22) * a
    ax.scatter(x, y, s=4 + 46 * m, c=c, lw=0, zorder=zorder + 1)
    px, py, _ = on_sky(0, 0, cx, cy, R, tilt)
    ax.plot([px], [py], 'o', ms=6, color=GOLD, alpha=a, mec='none', zorder=zorder + 2)


def dial(ax, th=math.radians(62), a=1.0, cx=CX, cy=CY, R=2.7, hand=GOLD, mirror=BLUE, zorder=3):
    """The dial: a circle with a hand at the angle th and its mirror image below. IV.1 ends on it, IV.2 opens on it."""
    if a <= 0:
        return
    q = np.linspace(0, 2 * math.pi, 240)
    glow(ax, cx + R * np.cos(q), cy + R * np.sin(q), YELLOW, a, lw=2.6, zorder=zorder)
    ax.plot([cx - R - 0.5, cx + R + 0.5], [cy, cy], color=DIM, lw=1.6, alpha=a, zorder=zorder - 1)
    for s, col in ((1, hand), (-1, mirror)):
        if col is None:
            continue
        x, y = cx + R * math.cos(th), cy + s * R * math.sin(th)
        ax.plot([cx, x], [cy, y], color=col, lw=3.2, alpha=a, solid_capstyle='round', zorder=zorder + 1)
        glowdot(ax, x, y, col, a, ms=12, zorder=zorder + 2)
    ax.plot([cx], [cy], 'o', ms=6, color=WHITE, alpha=a, mec='none', zorder=zorder + 2)


def ring(ax, th=math.pi / 2, a=1.0, cx=CX, cy=CY, R=2.7, zorder=3):
    """The ring of imaginary time: once round is one over the temperature. A bead at the angle th. IV.2 ends on it, IV.3 opens on it."""
    if a <= 0:
        return
    q = np.linspace(0, 2 * math.pi, 240)
    glow(ax, cx + R * np.cos(q), cy + R * np.sin(q), RED, a, lw=3.2, zorder=zorder)
    glowdot(ax, cx + R * math.cos(th), cy + R * math.sin(th), WHITE, a, ms=13, zorder=zorder + 2)


def crossing(ax, gap=0.0, a=1.0, cx=CX, y0=3.0, k=0.62, w=5.2, zorder=3):
    """The quadratic over its line, with its two crossings `gap` to the left (blue) and right (gold) of the middle; at gap 0 it touches: the cold hole. A negative
    `gap` is a pair off the line, up and down. IV.3 ends on it at gap 0, IV.4 opens on it."""
    if a <= 0:
        return
    ax.plot([cx - w - 0.8, cx + w + 0.8], [y0, y0], color=GREY, lw=2.0, alpha=0.8 * a, zorder=zorder - 1)
    s = gap * abs(gap)
    x = np.linspace(-w, w, 300)
    y = k * (x * x - s)
    m = y < 5.0
    glow(ax, cx + x[m], y0 + y[m], WHITE, a, lw=3.0, zorder=zorder)
    if gap >= 0:
        glowdot(ax, cx - gap, y0, BLUE, a, ms=14, zorder=zorder + 2)
        glowdot(ax, cx + gap, y0, GOLD, a, ms=14 if gap > 0.02 else 11, zorder=zorder + 3)
    else:
        glowdot(ax, cx, y0 - gap, GOLD, a, ms=14, zorder=zorder + 2)
        glowdot(ax, cx, y0 + gap, BLUE, a, ms=14, zorder=zorder + 2)


def lifted(ax, h=3.4, a=1.0, cx=CX, y0=1.7, zorder=3):
    """A point that has left the real line, at the height h over it. IV.4 ends on it, IV.5 opens on it and fills in the half-plane above the line."""
    if a <= 0:
        return
    ax.plot([0, 16], [y0, y0], color=GREY, lw=2.0, alpha=0.8 * a, zorder=zorder - 1)
    ax.plot([cx, cx], [y0, y0 + h], color=DIM, lw=1.6, ls=(0, (4, 4)), alpha=a, zorder=zorder - 1)
    glowdot(ax, cx, y0 + h, GOLD, a, ms=15, zorder=zorder + 2)


def mirror(ax, a=1.0, cx=CX, y0=0.9, y1=8.1, zorder=3):
    """The mirror: the vertical line at one half. IV.5 ends on it, IV.6 opens on it; IV.6 ends on it, IV.7 opens on it."""
    glow(ax, [cx, cx], [y0, y1], YELLOW, a, lw=3.0, zorder=zorder)


def hole(ax, t=0.0, a=1.0, spin=0.9, cx=CX, cy=CY, sc=1.75, **kw):
    """The spinning hole of Part III, cut open: outer horizon gold, inner blue, the shell purple. V.1 ends on it, V.2 opens on it. t is the time in seconds since the cut, so
    let it run on across the cut: V.1 calls it with t = (time - end of V.1), V.2 with t = its own time."""
    from sec.p3_kerr import draw_hole
    draw_hole(ax, 1.0, spin, cx, cy, sc, 40.0 + t, al=a, **kw)


def spiral(ax, turn=0.0, a=1.0, cx=CX, cy=CY, r0=0.95, R=3.6, step=1.9, zorder=3):
    """Light creeping out from the edge of a spinning hole, from above: the hole in the middle, one green spiral that is `step` times larger after every turn.
    V.2 ends on it, V.3 opens on it."""
    if a <= 0:
        return
    k = math.log(step) / (2 * math.pi)
    u = np.linspace(-14 * math.pi, 14 * math.pi, 4000)
    r = r0 + 0.10 * np.exp(k * u)
    m = r < R
    ph = u + turn
    glow(ax, cx + r[m] * np.cos(ph[m]), cy + r[m] * np.sin(ph[m]), GREEN, a, lw=2.6, r=2, zorder=zorder)
    ax.add_patch(mp.Circle((cx, cy), r0, fc='#000000', ec=GOLD, lw=3.2, alpha=a, zorder=zorder + 1))


def loop(ax, a=1.0, cx=CX, cy=CY, s=3.4, upto=1.0, colors=(GOLD, GOLD, GOLD, GOLD), zorder=3):
    """One square of the lattice: four sides, each an arrow, run round once. V.3 ends on it, V.4 opens on it."""
    if a <= 0:
        return
    P = [(-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1)]
    for k in range(4):
        f = min(1.0, max(0.0, 4 * upto - k))
        if f <= 0:
            continue
        (x0, y0), (x1, y1) = P[k], P[k + 1]
        x0, y0, x1, y1 = cx + s * x0 / 2, cy + s * y0 / 2, cx + s * x1 / 2, cy + s * y1 / 2
        xe, ye = lerp(x0, x1, f), lerp(y0, y1, f)
        glow(ax, [x0, xe], [y0, ye], colors[k], a, lw=3.4, zorder=zorder)
        if f > 0.6:
            mx, my = lerp(x0, x1, 0.5), lerp(y0, y1, 0.5)
            dx, dy = (x1 - x0) / s, (y1 - y0) / s
            arrow(ax, mx - 0.16 * dx, my - 0.16 * dy, mx + 0.24 * dx, my + 0.24 * dy, a, color=colors[k], lw=3.0, head=22, zorder=zorder + 1)
    for x, y in P[:4]:
        ax.plot([cx + s * x / 2], [cy + s * y / 2], 'o', ms=9, color=WHITE, alpha=a, mec='none', zorder=zorder + 2)


CUBE = np.array([[x >> k & 1 for k in range(3)] for x in range(8)], float) * 2 - 1


def cube(ax, yaw=0.62, a=1.0, cx=CX, cy=CY, sc=1.55, pitch=0.42, bits=None, face=None, zorder=3):
    """A cube of the lattice: eight corners, twelve sides; `bits` (eight 0/1) fills the corners, `face` = (axis, 0 or 1) lights a face. V.4 ends on it, V.5 opens on it.
    Returns the eight corners on the page (n x 3: x, y, depth)."""
    S = Scene3(rot3(yaw, pitch), cx, cy, sc)
    q = S.project(CUBE)
    if a <= 0:
        return q
    if face is not None:
        i = [k for k in range(8) if CUBE[k, face[0]] == 2 * face[1] - 1]
        i = [i[0], i[1], i[3], i[2]]
        ax.add_patch(mp.Polygon(q[i, :2], closed=True, fc=GOLD, ec='none', alpha=0.28 * a, zorder=zorder - 1))
    for i in range(8):
        for k in range(3):
            j = i ^ (1 << k)
            if i < j:
                d = 0.5 + 0.5 * math.tanh(0.6 * (q[i, 2] + q[j, 2]))
                ax.plot(q[[i, j], 0], q[[i, j], 1], color=WHITE, lw=2.0 + 1.6 * d, alpha=(0.35 + 0.55 * d) * a, solid_capstyle='round', zorder=zorder)
    for i in np.argsort(q[:, 2]):
        on = bits is not None and bits[i]
        ax.plot([q[i, 0]], [q[i, 1]], 'o', ms=15 + 2.0 * q[i, 2], mfc=GOLD if on else BG, mec=GOLD if on else GREY, mew=2.4, alpha=a, zorder=zorder + 1)
    return q


@lru_cache(maxsize=1)
def e8_roots():
    """The 240 shortest vectors of E8 (length^2 = 2) and their places in its Coxeter plane, the outermost at distance 1."""
    V = [v for v in itertools.product((-1, 0, 1), repeat=8) if sum(c * c for c in v) == 2]
    V += [tuple(c / 2 for c in v) for v in itertools.product((-1, 1), repeat=8) if sum(c < 0 for c in v) % 2 == 0]
    V = np.array(V, float)
    pos = V[V @ np.array([1.0, 2.13, 4.71, 9.37, 19.1, 41.3, 83.7, 170.9]) > 0]
    sums = {tuple(np.round(p + q, 3)) for p in pos for q in pos}
    C = np.eye(8)
    for r in [v for v in pos if tuple(np.round(v, 3)) not in sums]:
        C = C @ (np.eye(8) - np.outer(r, r))
    w, U = np.linalg.eig(C)
    z = U[:, int(np.argmin(np.abs(np.angle(w) - 2 * math.pi / 30)))]
    e1 = np.real(z) / np.linalg.norm(np.real(z))
    e2 = np.imag(z) - (np.imag(z) @ e1) * e1
    P = np.column_stack([V @ e1, V @ (e2 / np.linalg.norm(e2))])
    P /= np.hypot(*P.T).max()
    P = P @ np.array([[math.cos(q0 := -math.atan2(P[np.hypot(*P.T).argmax(), 1], P[np.hypot(*P.T).argmax(), 0])), math.sin(q0)], [-math.sin(q0), math.cos(q0)]])
    return V, P


def rose(ax, turn=0.0, a=1.0, cx=CX, cy=CY, R=3.35, links=0.16, zorder=3):
    """E8's 240 shortest vectors in its Coxeter plane, eight rings of thirty. V.5 ends on it, V.6 opens on it."""
    if a <= 0:
        return
    V, P = e8_roots()
    c, s = math.cos(turn), math.sin(turn)
    x, y = cx + R * (P[:, 0] * c - P[:, 1] * s), cy + R * (P[:, 0] * s + P[:, 1] * c)
    if links > 0:
        i, j = np.nonzero(np.triu(np.abs(V @ V.T - 1) < 1e-9))
        ax.add_collection(LineCollection(np.stack([np.column_stack([x[i], y[i]]), np.column_stack([x[j], y[j]])], 1), colors=TEAL, linewidths=0.35, alpha=links * a, zorder=zorder - 1))
    ax.scatter(x, y, s=34, color=GOLD, alpha=0.95 * a, lw=0, zorder=zorder)


def pentagon(ax, a=1.0, cx=CX, cy=CY, R=3.1, turn=0.0, diagonals=0.0, zorder=3):
    """A regular pentagon, a corner up; `diagonals` (0 to 1) draws its five diagonals. V.6 ends on it, V.7 opens on it. Returns its corners."""
    q = math.pi / 2 + turn + 2 * math.pi * np.arange(5) / 5
    P = np.column_stack([cx + R * np.cos(q), cy + R * np.sin(q)])
    if a > 0:
        C = np.vstack([P, P[:1]])
        glow(ax, C[:, 0], C[:, 1], GOLD, a, lw=3.2, zorder=zorder)
        for k in range(5):
            if diagonals > 0:
                p, r = P[k], P[(k + 2) % 5]
                ax.plot([p[0], lerp(p[0], r[0], diagonals)], [p[1], lerp(p[1], r[1], diagonals)], color=BLUE, lw=2.2, alpha=0.9 * a, zorder=zorder - 1)
            ax.plot([P[k, 0]], [P[k, 1]], 'o', ms=9, color=WHITE, alpha=a, mec='none', zorder=zorder + 2)
    return P


RAY = ((5.4, 2.4), (10.6, 6.4))


def ray(ax, a=1.0, run=1.0, zorder=3):
    """Two events joined by one ray of light. V.7 ends on it, V.8 opens on it."""
    if a <= 0:
        return
    (x0, y0), (x1, y1) = RAY
    ex, ey = 1.6 * (x1 - x0) / 5.2, 1.6 * (y1 - y0) / 5.2
    glow(ax, [x0 - ex, x0 - ex + run * (x1 - x0 + 2 * ex)], [y0 - ey, y0 - ey + run * (y1 - y0 + 2 * ey)], GREEN, a, lw=3.0, zorder=zorder)
    glowdot(ax, x0, y0, GOLD, a, ms=15, zorder=zorder + 2)
    glowdot(ax, x1, y1, BLUE, a, ms=15, zorder=zorder + 2)


def cone(ax, yaw=0.35, a=1.0, cx=CX, cy=CY, sc=1.0, pitch=0.30, up=3.0, color=GREEN, zorder=3):
    """The light cone of one event: past and future, time up. V.8 ends on it, V.9 opens on it. Returns the Scene3 frame, for things drawn inside it."""
    S = Scene3(rot3(yaw, pitch), cx, cy, sc)
    if a <= 0:
        return S
    h, ph = np.meshgrid(np.linspace(0.02, up, 16), np.linspace(0, 2 * math.pi, 60), indexing='ij')
    for s in (1, -1):
        S.surface(h * np.cos(ph), s * h, h * np.sin(ph), color, a=0.30, spec=0.15)
    S.draw(ax, a=a, zorder=zorder)
    q = np.linspace(0, 2 * math.pi, 120)
    for s in (1, -1):
        p = S.project(np.column_stack([up * np.cos(q), np.full_like(q, s * up), up * np.sin(q)]))
        ax.plot(p[:, 0], p[:, 1], color=color, lw=2.6, alpha=a, zorder=zorder + 1)
    glowdot(ax, cx, cy, WHITE, a, ms=9, zorder=zorder + 2)
    return S


if __name__ == '__main__':                                # one sheet of all the shared pictures: p4_join.py out.png
    import sys
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    F = [sky, dial, ring, crossing, lifted, mirror, hole, spiral, loop, cube, rose, pentagon, ray, cone]
    fig = plt.figure(figsize=(25.6, 14.4), dpi=60)
    fig.patch.set_facecolor(BG)
    for k, f in enumerate(F):
        ax = fig.add_axes([(k % 4) / 4 + 0.002, 0.75 - (k // 4) / 4 + 0.002, 0.246, 0.246])
        ax.set_facecolor(BG); ax.set_xlim(0, 16); ax.set_ylim(0, 9); ax.set_xticks([]); ax.set_yticks([])
        f(ax)
        ax.text(0.4, 8.3, f.__name__, color=YELLOW, fontsize=20)
    fig.savefig(sys.argv[1], facecolor=BG)
