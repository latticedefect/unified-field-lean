"""Motion helpers for the animated cut: a 16 x 9 world, eased progress, curves that draw themselves, text that slides in."""
import math
import numpy as np

BG = '#0d0f14'
WHITE, GREY, DIM = '#ececec', '#9aa0ad', '#5c6270'
BLUE, YELLOW, GREEN, RED, TEAL, GOLD, PURPLE, PINK = ('#58c4dd', '#f4d345', '#83c167', '#fc6255', '#5cd0b3', '#e8b04a',
                                                      '#9a72ac', '#d147bd')


def ease(x):
    if isinstance(x, np.ndarray):
        x = np.clip(x, 0.0, 1.0)
    else:
        x = min(1.0, max(0.0, x))
    return x * x * (3 - 2 * x)


def ease_out(x):
    x = min(1.0, max(0.0, x))
    return 1 - (1 - x) ** 3


def lerp(a, b, t):
    return a + (b - a) * t


def world(fig, rect=(0, 0, 1, 1)):
    """A full-canvas axes in world units 16 x 9, equal aspect, no frame."""
    fig.patch.set_facecolor(BG)
    ax = fig.add_axes(rect)
    ax.set_facecolor(BG)
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
    ax.set_aspect('equal')
    ax.axis('off')
    return ax


def panel(fig, rect, xlim, ylim, equal=False):
    ax = fig.add_axes(rect)
    ax.set_facecolor(BG)
    ax.set_xlim(*xlim)
    ax.set_ylim(*ylim)
    if equal:
        ax.set_aspect('equal')
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)
    for s in ('left', 'bottom'):
        ax.spines[s].set_color(DIM)
    ax.tick_params(colors=GREY, labelsize=11)
    return ax


def txt(ax, x, y, s, a, size=20, color=WHITE, ha='left', va='center', slide=0.18, **kw):
    """Text that fades in while sliding up a little."""
    if a <= 0:
        return None
    return ax.text(x, y - slide * (1 - ease(a)), s, fontsize=size, color=color, alpha=min(1.0, a), ha=ha, va=va, **kw)


def partial(x, y, frac):
    """The first `frac` of a polyline, by arc length."""
    x, y = np.asarray(x, float), np.asarray(y, float)
    if frac >= 1:
        return x, y
    if frac <= 0 or len(x) < 2:
        return x[:1], y[:1]
    d = np.concatenate([[0], np.cumsum(np.hypot(np.diff(x), np.diff(y)))])
    L = frac * d[-1]
    k = int(np.searchsorted(d, L))
    k = max(1, min(k, len(x) - 1))
    t = (L - d[k - 1]) / max(1e-12, d[k] - d[k - 1])
    xe, ye = x[k - 1] + t * (x[k] - x[k - 1]), y[k - 1] + t * (y[k] - y[k - 1])
    return np.append(x[:k], xe), np.append(y[:k], ye)


def stagger(p, k, n, spread=0.6):
    """Progress of the k-th of n items when the whole group is at progress p, items starting one after another."""
    if n <= 1:
        return ease(p)
    w = 1 - spread
    s = spread * k / (n - 1)
    return ease((p - s) / w)


def mix(c1, c2, t):
    """Blend two hex colours."""
    a = np.array([int(c1[i:i + 2], 16) for i in (1, 3, 5)])
    b = np.array([int(c2[i:i + 2], 16) for i in (1, 3, 5)])
    c = (a + (b - a) * min(1, max(0, t))).astype(int)
    return '#%02x%02x%02x' % tuple(c)


def spiral(cx, cy, r, turns=2.5, n=120):
    t = np.linspace(0, 2 * math.pi * turns, n)
    rr = r * t / t[-1]
    return cx + rr * np.cos(t), cy + rr * np.sin(t)


def star(cx, cy, r, k=5, n=200):
    t = np.linspace(0, 2 * math.pi, n)
    rr = r * (0.55 + 0.45 * np.cos(k * t))
    return cx + rr * np.cos(t), cy + rr * np.sin(t)
