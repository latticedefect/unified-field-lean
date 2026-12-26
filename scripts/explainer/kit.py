"""The drawing kit of the animated explainer: a camera, glowing lines, morphs, lit surfaces and tubes in three dimensions.

A section module (`sec/<id>.py`) exports TITLE, BEATS and draw(fig, t, B), and optionally prepare(work) for data computed once.
Everything here draws into matplotlib axes; colours and easing come from anim.py.
"""
import math, os
from functools import lru_cache
import numpy as np
import matplotlib.patches as mp
from matplotlib.collections import LineCollection, PolyCollection
from anim import (BG, WHITE, GREY, DIM, BLUE, YELLOW, GREEN, RED, TEAL, GOLD, PURPLE, PINK, ease, ease_out, lerp, world, panel, txt,  # noqa: F401
                  partial, stagger, mix, spiral, star)

PHI = (1 + 5 ** 0.5) / 2


def data_path(work, name):
    os.makedirs(f'{work}/data', exist_ok=True)
    return f'{work}/data/{name}'


def workdir():
    return os.environ['EXPLAINER_WORK']


# ---------------------------------------------------------------------------------------------------------------- camera

def cam(fig, cx=8.0, cy=4.5, h=9.0, rect=(0, 0, 1, 1), zorder=0):
    """An axes filling `rect`, looking at (cx, cy), h world units high, equal aspect: move cx, cy, h with t to pan and zoom."""
    ax = fig.add_axes(rect, zorder=zorder)
    fw, fh = fig.get_size_inches()
    w = h * (rect[2] * fw) / (rect[3] * fh)
    ax.set_xlim(cx - w / 2, cx + w / 2)
    ax.set_ylim(cy - h / 2, cy + h / 2)
    ax.set_facecolor((0, 0, 0, 0))
    ax.axis('off')
    return ax


def keyed(t, keys):
    """Eased interpolation through [(time, value or tuple), ...]: the camera path of a scene."""
    if t <= keys[0][0]:
        return keys[0][1]
    for (t0, a), (t1, b) in zip(keys, keys[1:]):
        if t < t1:
            x = ease((t - t0) / max(1e-9, t1 - t0))
            if isinstance(a, (tuple, list)):
                return tuple(p + (q - p) * x for p, q in zip(a, b))
            return a + (b - a) * x
    return keys[-1][1]


def heading(ax, s, a, color=YELLOW, x=0.6, y=8.35, size=26):
    txt(ax, x, y, s, a, size=size, color=color)


# ----------------------------------------------------------------------------------------------------------------- lines

def glow(ax, x, y, color, a=1.0, lw=3.0, r=3, zorder=3, **kw):
    """A line with a soft halo."""
    if a <= 0:
        return
    for k in range(r, 0, -1):
        ax.plot(x, y, color=color, lw=lw * (1 + 1.6 * k), alpha=min(1, a) * 0.10, solid_capstyle='round', zorder=zorder, **kw)
    ax.plot(x, y, color=color, lw=lw, alpha=min(1, a), solid_capstyle='round', zorder=zorder + 0.1, **kw)


def glowdot(ax, x, y, color, a=1.0, ms=11, r=3, zorder=5):
    if a <= 0:
        return
    for k in range(r, 0, -1):
        ax.plot([x], [y], 'o', color=color, ms=ms * (1 + 0.7 * k), alpha=min(1, a) * 0.12, mec='none', zorder=zorder)
    ax.plot([x], [y], 'o', color=color, ms=ms, alpha=min(1, a), mec='none', zorder=zorder + 0.1)


def arrow(ax, x0, y0, x1, y1, a=1.0, color=WHITE, lw=2.2, head=14, zorder=4):
    if a <= 0:
        return
    ax.add_patch(mp.FancyArrowPatch((x0, y0), (x1, y1), arrowstyle='-|>', mutation_scale=head, lw=lw, color=color, alpha=min(1, a),
                                    shrinkA=0, shrinkB=0, zorder=zorder))


def grad_line(ax, x, y, colors, lw=3.0, a=1.0, zorder=3):
    """A polyline whose segments carry their own colours (list of hex or an (n-1, 3|4) array)."""
    P = np.column_stack([x, y])
    ax.add_collection(LineCollection(np.stack([P[:-1], P[1:]], axis=1), colors=colors, linewidths=lw, alpha=a, zorder=zorder, capstyle='round'))


def resample(x, y, n):
    """n points of a polyline, equally spaced by arc length."""
    x, y = np.asarray(x, float), np.asarray(y, float)
    d = np.concatenate([[0], np.cumsum(np.hypot(np.diff(x), np.diff(y)))])
    s = np.linspace(0, d[-1], n)
    return np.interp(s, d, x), np.interp(s, d, y)


def morph(P, Q, u, n=400):
    """The polyline a share u of the way from P = (x, y) to Q = (x, y), matched by arc length."""
    px, py = resample(*P, n)
    qx, qy = resample(*Q, n)
    u = ease(u)
    return px + (qx - px) * u, py + (qy - py) * u


def formula(ax, x, y, parts, a=1.0, size=30, ha='center', gap=0.0):
    """Coloured pieces of mathtext on one line: parts = [(r'$x^2$', WHITE), (r'$-\\lambda x$', GOLD), ...]."""
    if a <= 0:
        return
    fig = ax.figure
    rend = fig.canvas.get_renderer()
    ws = []
    inv = ax.transData.inverted()
    for s, _ in parts:
        tt = ax.text(0, 0, s, fontsize=size, alpha=0)
        bb = tt.get_window_extent(rend)
        ws.append(inv.transform((bb.x1, 0))[0] - inv.transform((bb.x0, 0))[0])
        tt.remove()
    W = sum(ws) + gap * (len(ws) - 1)
    X = x - (W / 2 if ha == 'center' else 0 if ha == 'left' else W)
    for (s, c), w in zip(parts, ws):
        ax.text(X, y, s, fontsize=size, color=c, alpha=min(1, a), ha='left', va='center')
        X += w + gap


# ------------------------------------------------------------------------------------------------------ three dimensions

def rot3(yaw, pitch, roll=0.0):
    ca, sa, cb, sb, cc, sc = math.cos(yaw), math.sin(yaw), math.cos(pitch), math.sin(pitch), math.cos(roll), math.sin(roll)
    Ry = np.array([[ca, 0, sa], [0, 1, 0], [-sa, 0, ca]])
    Rx = np.array([[1, 0, 0], [0, cb, -sb], [0, sb, cb]])
    Rz = np.array([[cc, -sc, 0], [sc, cc, 0], [0, 0, 1]])
    return Rz @ Rx @ Ry


def rgb(c):
    return np.array([int(c[i:i + 2], 16) for i in (1, 3, 5)], float) / 255


LIGHT = np.array([-0.45, 0.65, 0.62]) / np.linalg.norm([-0.45, 0.65, 0.62])


class Scene3:
    """Lit quads from any number of surfaces, tubes and lines, drawn back to front together (so knots pass over and under).

      S = Scene3(rot3(yaw, pitch), cx, cy, scale)       # x right, y up, z toward the eye after the rotation
      S.surface(X, Y, Z, BLUE)                          # grids of the same shape
      S.tube(P, 0.05, GOLD)                             # a tube around the space curve P (n x 3)
      S.draw(ax)
    """

    def __init__(self, R, cx=8.0, cy=4.5, scale=1.0, persp=0.0):
        self.R, self.cx, self.cy, self.sc, self.persp = R, cx, cy, scale, persp
        self.quads, self.cols, self.z = [], [], []

    def project(self, P):
        Q = np.asarray(P, float) @ self.R.T
        f = 1.0 / (1.0 - self.persp * Q[..., 2:3])
        return np.concatenate([self.cx + self.sc * Q[..., :1] * f, self.cy + self.sc * Q[..., 1:2] * f, Q[..., 2:3]], axis=-1)

    def surface(self, X, Y, Z, color, a=1.0, spec=0.35, ambient=0.28, two_sided=True, colors=None, bias=0.0):
        """`colors`: optional (m-1, n-1, 3) rgb per quad. `bias` moves the whole surface in the depth order."""
        P = np.stack([X, Y, Z], axis=-1) @ self.R.T
        V = np.stack([P[:-1, :-1], P[:-1, 1:], P[1:, 1:], P[1:, :-1]], axis=2)
        nrm = np.cross(V[:, :, 2] - V[:, :, 0], V[:, :, 3] - V[:, :, 1])
        nrm /= np.linalg.norm(nrm, axis=-1, keepdims=True) + 1e-12
        d = nrm @ LIGHT
        d = np.abs(d) if two_sided else np.clip(d, 0, 1)
        h = LIGHT + np.array([0, 0, 1.0])
        h /= np.linalg.norm(h)
        s = np.abs(nrm @ h) ** 24
        base = colors if colors is not None else np.broadcast_to(rgb(color) if isinstance(color, str) else np.asarray(color), d.shape + (3,))
        c = np.clip(base * (ambient + (1 - ambient) * d)[..., None] + spec * s[..., None], 0, 1)
        f = 1.0 / (1.0 - self.persp * V[..., 2])
        XY = np.stack([self.cx + self.sc * V[..., 0] * f, self.cy + self.sc * V[..., 1] * f], axis=-1)
        ok = np.isfinite(XY).all(axis=(2, 3))
        self.quads.append(XY[ok])
        self.cols.append(np.concatenate([c[ok], np.full((ok.sum(), 1), a)], axis=1))
        self.z.append(V[..., 2].mean(axis=2)[ok] + bias)

    def tube(self, P, r, color, a=1.0, sides=10, closed=True, colors=None, bias=0.0, **kw):
        """`colors`: optional (n, 3) rgb along the curve."""
        P = np.asarray(P, float)
        if closed and np.allclose(P[0], P[-1]):
            P = P[:-1]
        n = len(P)
        T = (np.roll(P, -1, 0) - np.roll(P, 1, 0)) if closed else np.gradient(P, axis=0)
        T /= np.linalg.norm(T, axis=1, keepdims=True) + 1e-12
        N = np.zeros_like(P)
        v = np.cross(T[0], [0.3, 0.5, 0.8])
        N[0] = v / np.linalg.norm(v)
        for i in range(1, n):
            v = N[i - 1] - T[i] * (N[i - 1] @ T[i])
            N[i] = v / (np.linalg.norm(v) + 1e-12)
        Bn = np.cross(T, N)
        if closed:                                     # spread the frame's leftover twist along the curve
            v = N[-1] - T[0] * (N[-1] @ T[0])
            ang = math.atan2(v @ Bn[0], v @ N[0])
            w = -ang * np.arange(n) / n
            N, Bn = N * np.cos(w)[:, None] + Bn * np.sin(w)[:, None], -N * np.sin(w)[:, None] + Bn * np.cos(w)[:, None]
        th = np.linspace(0, 2 * math.pi, sides + 1)
        rr = np.broadcast_to(np.asarray(r, float), (n,))
        G = P[:, None, :] + rr[:, None, None] * (np.cos(th)[None, :, None] * N[:, None, :] + np.sin(th)[None, :, None] * Bn[:, None, :])
        if closed:
            G = np.concatenate([G, G[:1]], axis=0)
        cc = None
        if colors is not None:
            cc = np.repeat(np.asarray(colors)[:G.shape[0] - 1, None, :], sides, axis=1)
        self.surface(G[..., 0], G[..., 1], G[..., 2], color, a=a, colors=cc, bias=bias, **kw)

    def ball(self, c, r, color, a=1.0, n=14, **kw):
        u, v = np.meshgrid(np.linspace(0, 2 * math.pi, 2 * n), np.linspace(0, math.pi, n))
        self.surface(c[0] + r * np.cos(u) * np.sin(v), c[1] + r * np.cos(v), c[2] + r * np.sin(u) * np.sin(v), color, a=a, **kw)

    def draw(self, ax, a=1.0, zorder=3):
        if not self.quads or a <= 0:
            return
        q, c, z = np.concatenate(self.quads), np.concatenate(self.cols), np.concatenate(self.z)
        o = np.argsort(z)
        c = c[o].copy()
        c[:, 3] *= a
        solid = c[:, 3].min() > 0.98
        ax.add_collection(PolyCollection(q[o], facecolors=c, edgecolors=c if solid else 'none', linewidths=0.35 if solid else 0,
                                         antialiaseds=True, zorder=zorder))


# ---------------------------------------------------------------------------------------- objects used by several sections

@lru_cache(maxsize=None)
def primes_upto(N=100000):
    s = np.ones(N + 1, bool)
    s[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if s[p]:
            s[p * p::p] = False
    return np.nonzero(s)[0]


def roots(lam, q=5.0):
    """The two roots of x^2 - lam x + q, larger (or upper) first."""
    d = lam * lam - 4 * q
    if d <= 0:
        return complex(lam / 2, math.sqrt(-d) / 2), complex(lam / 2, -math.sqrt(-d) / 2)
    return complex(lam / 2 + math.sqrt(d) / 2, 0), complex(lam / 2 - math.sqrt(d) / 2, 0)


def seesaw(ax, cx, cy, vals, labels, shown, a, width=10.0, scale=0.9, tilt_gain=0.05, value_labels=None, fs=20):
    """A beam on a pivot; at each peg a bar of height vals[k] (up or down); the beam tilts with the sum of the shown bars."""
    n = len(vals)
    s = sum(vals[k] * min(1.0, max(0.0, shown - k)) for k in range(n))
    th = math.atan(tilt_gain * s)
    ax.add_patch(mp.Polygon([(cx - 0.35, cy - 0.6), (cx + 0.35, cy - 0.6), (cx, cy)], closed=True, color=GREY, alpha=a))
    xs = np.linspace(-width / 2, width / 2, n)
    bx, by = cx + xs * math.cos(th), cy + xs * math.sin(th)
    L = width / 2 + 0.3
    ax.plot([cx - L * math.cos(th), cx + L * math.cos(th)], [cy - L * math.sin(th), cy + L * math.sin(th)], color=WHITE, lw=3, alpha=a)
    for k in range(n):
        f = min(1.0, max(0.0, shown - k))
        if f <= 0:
            continue
        h = vals[k] * scale * ease(f)
        ax.add_patch(mp.Rectangle((bx[k] - 0.3, by[k] + min(0, h)), 0.6, abs(h), color=GOLD if vals[k] > 0 else BLUE, alpha=0.85 * a))
        if labels:
            ax.text(bx[k], by[k] - 0.35 - (abs(h) if h < 0 else 0), labels[k], color=WHITE, fontsize=fs, ha='center', va='top', alpha=a * f)
        if value_labels:
            ax.text(bx[k], by[k] + (h + 0.25 if h > 0 else 0.25), value_labels[k], color=GREY, fontsize=fs - 3, ha='center', alpha=a * f)
    return th
