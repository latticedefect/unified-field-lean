"""The explainer video, 2D cut: scenes built beat by beat (see STORYBOARD.md and engine.py).

  /usr/local/bin/sage -python scripts/explainer/video2d.py <workdir> 1 2 …
"""
import math, os, sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from engine import BG, INK, DIM, GOLD, BLUE, RED, GREEN, lean, render_scene, join  # noqa: E402

Q = 5.0
EDGE = 2 * math.sqrt(Q)


def title(fig, text):
    fig.text(0.04, 0.935, text, fontsize=21, color=INK, va='center')


def eq(fig, x, y, s, B, i, size=25, color=INK, d=0.6, ha='left'):
    """A formula that fades in when beat i starts."""
    a = B.a(i, d)
    if a > 0:
        fig.text(x, y, s, fontsize=size, color=color, alpha=a, ha=ha, va='center')


def note(fig, x, y, s, B, i, size=14, color=DIM, ha='left'):
    a = B.a(i, 0.6)
    if a > 0:
        fig.text(x, y, s, fontsize=size, color=color, alpha=a, ha=ha, va='center')


def roots(lam, q=Q):
    disc = lam * lam - 4 * q
    if disc <= 0:
        im = math.sqrt(-disc) / 2
        return complex(lam / 2, im), complex(lam / 2, -im)
    r = math.sqrt(disc) / 2
    return complex(lam / 2 + r, 0), complex(lam / 2 - r, 0)


# ---------------------------------------------------------------------------------------------------------------------
# Scene 1. One quadratic per prime

S1 = [
    "Everything in this tree starts from one quadratic, one for each prime q.",
    "Lambda is the number that a step at the prime gives back: its Hecke eigenvalue.",
    "Call its two roots alpha and beta. They add up to lambda, and they multiply to q.",
    "The quadratic formula gives them: lambda, plus or minus the square root of lambda squared minus four q, all over two.",
    "Take q equal to five. When lambda squared is less than twenty, that square root is imaginary, so the two roots are complex conjugates.",
    "Then alpha times its conjugate is q. So both roots have size exactly root q: they lie on this circle.",
    "As lambda changes, the two roots move around the circle.",
    "At lambda equals two root q, they meet on the real axis. The inequality, lambda squared at most four q, is Ramanujan's bound.",
    "Past it, the square root is real, and the roots split apart along the line.",
    "At lambda equals q plus one, they are one and q. That value belongs to the state that every step leaves alone; the tree reads it as light.",
    "Which side of this edge something lives on is the question the rest of the video keeps asking.",
]


def lam1(B):
    if not B.on(4):
        return None
    if not B.on(6):
        return 2.0
    if not B.on(7):
        return 2.0 - 5.6 * math.sin(math.pi * B.span(6))
    if not B.on(8):
        return 2.0 + (EDGE - 2.0) * B.p(7, 2.2)
    if not B.on(9):
        return EDGE + (5.2 - EDGE) * B.p(8, 2.0)
    return 5.2 + 0.8 * B.p(9, 1.6)


def scene1(fig, t, B):
    title(fig, '1 · One quadratic for each prime')
    eq(fig, 0.05, 0.80, r'$x^2-\lambda\,x+q$', B, 0, size=40)
    note(fig, 0.05, 0.725, r'$q$: a prime        $\lambda$: the Hecke eigenvalue at $q$', B, 1, size=17, color=INK)
    eq(fig, 0.05, 0.645, r'$\alpha+\beta=\lambda,\qquad \alpha\beta=q$', B, 2)
    eq(fig, 0.05, 0.545, r'$\alpha,\ \beta=\dfrac{\lambda\pm\sqrt{\lambda^2-4q}}{2}$', B, 3)
    eq(fig, 0.05, 0.445, r'$q=5:\quad \lambda^2<20\ \Rightarrow\ \beta=\bar\alpha$', B, 4)
    eq(fig, 0.05, 0.365, r'$|\alpha|^2=\alpha\bar\alpha=q\ \Rightarrow\ |\alpha|=|\beta|=\sqrt{5}$', B, 5)
    if B.on(7):
        a = B.a(7, 0.8)
        fig.text(0.05, 0.27, r'$\lambda^2\leq 4q$', fontsize=30, color=GOLD, alpha=a, va='center',
                 bbox=dict(boxstyle='round,pad=0.35', fc='none', ec=GOLD, alpha=a))
        fig.text(0.20, 0.27, "Ramanujan's bound", fontsize=19, color=GOLD, alpha=a, va='center')
    eq(fig, 0.05, 0.19, r'$\lambda=q+1:\quad \{\alpha,\beta\}=\{1,\ q\}$', B, 9, size=23)
    note(fig, 0.05, 0.14, 'the value every step leaves alone (the tree reads it as light)', B, 9, size=14)

    # the complex plane
    if B.on(3):
        ax = fig.add_axes([0.53, 0.25, 0.43, 0.62])
        ax.set_facecolor(BG)
        ax.set_xlim(-3.3, 6.6)
        ax.set_ylim(-3.1, 3.1)
        ax.set_aspect('equal')
        for s in ax.spines.values():
            s.set_visible(False)
        ax.set_xticks([])
        ax.set_yticks([])
        al = B.a(3, 0.8)
        ax.axhline(0, color=DIM, lw=0.9, alpha=al)
        ax.axvline(0, color=DIM, lw=0.9, alpha=al)
        for k in range(-3, 7):
            ax.plot([k, k], [-0.06, 0.06], color=DIM, lw=0.8, alpha=al)
            if k in (1, 5):
                ax.text(k, -0.32, str(k), color=DIM, fontsize=12, ha='center', alpha=al)
        ax.text(6.45, 0.15, 'Re', color=DIM, fontsize=12, alpha=al)
        ax.text(0.12, 2.85, 'Im', color=DIM, fontsize=12, alpha=al)
        if B.on(5):
            th = np.linspace(0, 2 * np.pi, 400)
            ax.plot(math.sqrt(Q) * np.cos(th), math.sqrt(Q) * np.sin(th), color=GOLD, lw=1.6, alpha=0.85 * B.a(5, 1.0))
            ax.text(-1.75, 1.75, r'$|x|=\sqrt{5}$', color=GOLD, fontsize=15, alpha=B.a(5, 1.0), ha='right')
        lam = lam1(B)
        if lam is not None:
            a1, b1 = roots(lam)
            ar = B.a(4, 0.6)
            for z, lab, dy in ((a1, r'$\alpha$', 0.28), (b1, r'$\beta$', -0.42)):
                ax.plot([z.real], [z.imag], 'o', ms=11, color=GOLD, alpha=ar, mec=INK, mew=0.8)
                ax.text(z.real + 0.16, z.imag + dy, lab, color=INK, fontsize=17, alpha=ar)
            on_circle = lam * lam <= 4 * Q + 1e-12
            txt = (rf'$\lambda={lam:+.3f}$' + '\n' + rf'$|\alpha|={abs(a1):.6f}$' if on_circle else
                   rf'$\lambda={lam:+.3f}$' + '\n' + rf'$\alpha={a1.real:.3f},\ \beta={b1.real:.3f}$')
            ax.text(6.5, -2.95, txt, color=INK, fontsize=14, ha='right', va='bottom', alpha=ar)
        if B.on(10):
            a10 = B.a(10, 0.8)
            ax.text(-2.6, -2.6, r'$\lambda^2\leq 4q$: on the circle', color=GOLD, fontsize=14, alpha=a10)
            ax.plot([math.sqrt(Q), 6.4], [0, 0], color=RED, lw=3, alpha=0.7 * a10)
            ax.text(3.0, 0.45, r'$\lambda^2>4q$: on the line', color=RED, fontsize=14, alpha=a10)
        # the slider of lambda
        sx = fig.add_axes([0.56, 0.155, 0.37, 0.05])
        sx.set_xlim(-5.0, 6.6)
        sx.set_ylim(-1, 1)
        sx.axis('off')
        if B.on(4):
            s_al = B.a(4, 0.6)
            sx.plot([-5, 6.6], [0, 0], color=DIM, lw=1, alpha=s_al)
            if B.on(7):
                sx.fill_between([-EDGE, EDGE], -0.35, 0.35, color=GOLD, alpha=0.22 * B.a(7, 0.8), lw=0)
            for v, lab in ((-EDGE, r'$-2\sqrt{q}$'), (EDGE, r'$2\sqrt{q}$'), (6.0, r'$q+1$')):
                sx.plot([v, v], [-0.3, 0.3], color=DIM, lw=1, alpha=s_al)
                sx.text(v, -0.95, lab, color=DIM, fontsize=12, ha='center', alpha=s_al)
            sx.text(-5.0, 0.55, r'$\lambda$', color=INK, fontsize=15, alpha=s_al)
            if lam is not None:
                sx.plot([lam], [0], 'o', ms=9, color=GOLD, alpha=s_al)
    if B.on(7) and not B.on(9):
        lean(fig, ['RH.ErgoTemp.ergo_outside_iff_ramanujan'], B.a(7))


# ---------------------------------------------------------------------------------------------------------------------
# Scene 2. The same quadratic is a black hole

S2 = [
    "Now a spinning black hole. Its horizons are where this function vanishes: r squared, minus two M r, plus a squared, for mass M and spin a.",
    "Choose the mass to be lambda over four, and the spin to be root q over two.",
    "Then delta, written in the variable x equal to two r, is exactly our quadratic, divided by four.",
    "So the horizons sit at half the roots: r plus is alpha over two, and r minus is beta over two.",
    "At lambda equals q plus one, that is five halves and one half: two real horizons.",
    "When the hole has two real horizons, the tree proves its thermodynamics. Its left and right temperatures are r plus, plus or minus r minus, over four pi a,",
    "and the two roots are root q, times two pi, times the sum and the difference of those temperatures.",
    "Its entropy is a quarter of its area. The two horizons' entropies multiply to two pi J, squared. And alpha times beta is q.",
    "And the first law holds, with the area computed from the metric itself.",
    "Now lower lambda. The two horizons close in, and meet when lambda squared equals four q: the extremal hole, at zero temperature.",
    "Below that edge, inside Ramanujan's bound, there is no real horizon at all. The hole is spun past extremal.",
]


def lam2(B):
    if not B.on(9):
        return 6.0
    if not B.on(10):
        return 6.0 + (EDGE - 6.0) * B.p(9, 0.75 * (B.ends[9] - B.starts[9]))
    return EDGE + (3.6 - EDGE) * B.p(10, 2.5)


def scene2(fig, t, B):
    title(fig, '2 · The same quadratic is a black hole')
    eq(fig, 0.05, 0.82, r'$\Delta(r)=r^2-2Mr+a^2$', B, 0, size=28)
    note(fig, 0.05, 0.765, "Kerr: the horizons are the zeros of $\\Delta$", B, 0, size=15)
    eq(fig, 0.05, 0.69, r'$M=\dfrac{\lambda}{4},\qquad a=\dfrac{\sqrt{q}}{2}$', B, 1)
    eq(fig, 0.05, 0.585, r'$\Delta(r)=\frac{1}{4}\left((2r)^2-\lambda\,(2r)+q\right)$', B, 2)
    eq(fig, 0.05, 0.495, r'$r_+=\dfrac{\alpha}{2},\qquad r_-=\dfrac{\beta}{2}$', B, 3)
    note(fig, 0.36, 0.495, r'$\lambda=6:\ r_\pm=\frac{5}{2},\ \frac{1}{2}$', B, 4, size=19, color=INK)
    eq(fig, 0.05, 0.405, r'$T_L=\dfrac{r_++r_-}{4\pi a},\qquad T_R=\dfrac{r_+-r_-}{4\pi a}$', B, 5, size=22)
    eq(fig, 0.05, 0.32, r'$\alpha,\ \beta=\sqrt{q}\cdot 2\pi\,(T_L\pm T_R)$', B, 6, size=22)
    note(fig, 0.39, 0.32, r'$(\lambda^2\geq 4q)$', B, 6, size=16)
    eq(fig, 0.05, 0.245, r'$S=\dfrac{A}{4},\qquad S_+S_-=(2\pi J)^2,\qquad \alpha\beta=q$', B, 7, size=21)
    eq(fig, 0.05, 0.17, r'$dA=\dfrac{8\pi}{\kappa}\left(dM-\Omega\,dJ\right)$', B, 8, size=21)
    eq(fig, 0.30, 0.17, r'$\lambda^2=4q:\ r_+=r_-=a,\ T=0$', B, 9, size=19, color=GOLD)
    if B.on(10):
        fig.text(0.30, 0.125, r'$\lambda^2<4q:\ \mathrm{disc}\,\Delta=\frac{\lambda^2-4q}{16}<0$', fontsize=19, color=GOLD,
                 alpha=B.a(10), va='center')

    lam = lam2(B)
    M, a = lam / 4, math.sqrt(Q) / 2
    disc = M * M - a * a
    # the graph of Delta
    if B.on(0):
        ax = fig.add_axes([0.60, 0.56, 0.36, 0.32])
        ax.set_facecolor(BG)
        al = B.a(0, 0.8)
        r = np.linspace(0, 3.0, 400)
        ax.plot(r, r * r - 2 * M * r + a * a, color=GOLD, lw=2, alpha=al)
        ax.axhline(0, color=DIM, lw=0.9, alpha=al)
        ax.set_xlim(0, 3.0)
        ax.set_ylim(-1.1, 1.8)
        ax.set_xticks([0, 0.5, 1, 1.5, 2, 2.5, 3])
        ax.set_yticks([])
        ax.tick_params(labelsize=11, colors=DIM)
        for s in ('top', 'right', 'left'):
            ax.spines[s].set_visible(False)
        ax.text(2.95, 1.6, r'$\Delta(r)$', color=GOLD, fontsize=15, ha='right', alpha=al)
        ax.text(2.95, -0.95, r'$r$', color=DIM, fontsize=13, ha='right', alpha=al)
        if disc >= -1e-12 and B.on(3):
            rp, rm = M + math.sqrt(max(disc, 0)), M - math.sqrt(max(disc, 0))
            for v, lab in ((rp, r'$r_+$'), (rm, r'$r_-$')):
                ax.plot([v], [0], 'o', ms=8, color=INK, alpha=B.a(3))
                ax.text(v, 0.22, lab, color=INK, fontsize=14, ha='center', alpha=B.a(3))
        ax.text(0.05, 1.6, rf'$\lambda={lam:.3f}$', color=INK, fontsize=13, alpha=al)
    # the two horizons
    if B.on(3):
        bx = fig.add_axes([0.62, 0.17, 0.32, 0.34])
        bx.set_facecolor(BG)
        bx.set_xlim(-3.2, 3.2)
        bx.set_ylim(-1.75, 1.75)
        bx.set_aspect('equal')
        bx.axis('off')
        al = B.a(3)
        th = np.linspace(0, 2 * np.pi, 300)
        bx.plot([0], [0], 'o', ms=3, color=DIM, alpha=al)
        if disc > 1e-9:
            rp, rm = M + math.sqrt(disc), M - math.sqrt(disc)
            sc = 0.62
            bx.plot(sc * rp * np.cos(th), sc * rp * np.sin(th), color=GOLD, lw=2, alpha=al)
            bx.plot(sc * rm * np.cos(th), sc * rm * np.sin(th), color=BLUE, lw=2, alpha=al)
            bx.text(sc * rp * 0.75, sc * rp * 0.75, r'$r_+$', color=GOLD, fontsize=14, alpha=al)
            bx.text(sc * rm * 0.75 + 0.05, sc * rm * 0.75 + 0.05, r'$r_-$', color=BLUE, fontsize=13, alpha=al)
        elif disc > -1e-9:
            sc = 0.62
            bx.plot(sc * a * np.cos(th), sc * a * np.sin(th), color=GOLD, lw=2.4, alpha=al)
            bx.text(0, -1.55, 'extremal: one horizon, $T=0$', color=GOLD, fontsize=13, ha='center', alpha=al)
        else:
            sc = 0.62
            bx.plot(sc * a * np.cos(th), sc * a * np.sin(th), color=DIM, lw=1, ls='--', alpha=al)
            bx.text(0, -1.55, 'no real horizon', color=GOLD, fontsize=14, ha='center', alpha=al)
    # numbers, while the temperatures are on screen
    if B.on(5) and not B.on(9):
        rp, rm = M + math.sqrt(disc), M - math.sqrt(disc)
        tl, tr = (rp + rm) / (4 * math.pi * a), (rp - rm) / (4 * math.pi * a)
        al_, be_ = math.sqrt(Q) * 2 * math.pi * (tl + tr), math.sqrt(Q) * 2 * math.pi * (tl - tr)
        txt = rf'$T_L={tl:.4f},\ T_R={tr:.4f}$'
        if B.on(6):
            txt += '\n' + rf'$\sqrt{{5}}\,2\pi(T_L\pm T_R)={al_:.6f},\ {be_:.6f}$'
        fig.text(0.62, 0.115, txt, fontsize=13.5, color=INK, alpha=B.a(5), va='bottom')
    names = []
    if B.on(2) and not B.on(5):
        names = ['RH.HeckeHoles.kerrDelta_hole']
    elif B.on(5) and not B.on(7):
        names = ['RH.KerrCFT.frobenius_of_temps']
    elif B.on(7) and not B.on(8):
        names = ['RH.FabricEntropy.cardy_eq_area', 'entropy_product']
    elif B.on(8) and not B.on(9):
        names = ['RH.GravityLaw.Horizon.first_law_of_metric']
    lean(fig, names)


# ---------------------------------------------------------------------------------------------------------------------
# shared pieces for scenes 3–9

from functools import lru_cache  # noqa: E402
import maass  # noqa: E402

SQ5 = math.sqrt(Q)


def plane(fig, rect, xlim, ylim, alpha=1.0, ticks=True):
    """The upper half-plane, Euclidean picture, equal aspect."""
    ax = fig.add_axes(rect)
    ax.set_facecolor(BG)
    ax.set_xlim(*xlim)
    ax.set_ylim(*ylim)
    ax.set_aspect('equal')
    for s in ax.spines.values():
        s.set_visible(False)
    ax.set_xticks([])
    ax.set_yticks([])
    ax.axhline(0, color=DIM, lw=0.9, alpha=alpha)
    ax.axvline(0, color=DIM, lw=0.7, alpha=0.6 * alpha)
    return ax


def table_outline(ax, alpha=1.0, color=GOLD, lw=1.6, top=3.0, fill=0.0, mirror=False):
    th = np.linspace(math.pi / 3, math.pi / 2, 100)
    xs = np.concatenate([[0.5], np.cos(th)[::-1][::-1]])
    arc_x, arc_y = np.cos(th), np.sin(th)
    ax.plot([0.5, 0.5], [math.sqrt(3) / 2, top], color=color, lw=lw, alpha=alpha)
    ax.plot([0, 0], [1, top], color=color, lw=lw, alpha=alpha)
    ax.plot(arc_x, arc_y, color=color, lw=lw, alpha=alpha)
    if fill > 0:
        X = np.concatenate([[0, 0], arc_x[::-1], [0.5, 0.5]])
        Y = np.concatenate([[top, 1], arc_y[::-1], [math.sqrt(3) / 2, top]])
        ax.fill(X, Y, color=color, alpha=fill * alpha, lw=0)
    if mirror:
        ax.plot([-0.5, -0.5], [math.sqrt(3) / 2, top], color=DIM, lw=0.8, alpha=0.6 * alpha)
        ax.plot(-arc_x, arc_y, color=DIM, lw=0.8, alpha=0.6 * alpha)


@lru_cache(maxsize=None)
def wave(R0):
    R, c = maass.refine(R0)
    return R, c, maass.checks(R, c)


@lru_cache(maxsize=None)
def wave_grid(R0, nx=150, ny=230, ytop=2.25):
    R, c, _ = wave(R0)
    xs = np.linspace(-0.5, 0.5, nx)
    ys = np.linspace(math.sqrt(3) / 2 - 0.01, ytop, ny)
    g = maass.grid(R, c, xs, ys)
    X, Y = np.meshgrid(xs, ys)
    g[X * X + Y * Y < 1] = np.nan
    g /= np.nanmax(np.abs(g))
    return xs, ys, g


@lru_cache(maxsize=None)
def billiard(nb=420, h=0.004, z0=(0.31, 1.33), th0=-0.93):
    """The geodesic flow of the table with reflection in its three walls: x' = y cos th, y' = y sin th, th' = -cos th."""
    def f(s):
        x, y, th = s
        return np.array([y * math.cos(th), y * math.sin(th), -math.cos(th)])
    s = np.array([z0[0], z0[1], th0])
    pts, bounces = [(s[0], s[1])], [0]
    while len(bounces) <= nb:
        k1 = f(s); k2 = f(s + h / 2 * k1); k3 = f(s + h / 2 * k2); k4 = f(s + h * k3)
        s = s + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        x, y, th = s
        hit = False
        if x < 0:
            s = np.array([-x, y, math.pi - th]); hit = True
        elif x > 0.5:
            s = np.array([1 - x, y, math.pi - th]); hit = True
        elif x * x + y * y < 1:
            r2 = x * x + y * y
            phi = math.atan2(y, x)
            s = np.array([x / r2, y / r2, 2 * phi + math.pi - th]); hit = True
        pts.append((s[0], s[1]))
        if hit:
            bounces.append(len(pts) - 1)
    return np.array(pts), bounces


def hecke_points(z, p, k):
    """The primitive Hecke points of index p^k: (p^(k-i) z + b)/p^i, folded into the table."""
    out = []
    for i in range(k + 1):
        for b in range(p ** i):
            if 0 < i < k and b % p == 0:
                continue
            w = (p ** (k - i) * z + b) / p ** i
            x, y = maass.reduce(w.real, w.imag)
            out.append(complex(abs(x), y))
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Scene 3. One flip

S3 = [
    "Swapping the two roots, alpha to q over alpha, swaps the two horizons. Because r plus times r minus equals a squared, the swap is r goes to a squared over r.",
    "Now place each horizon on the upper half plane, at the point i times r over a.",
    "At lambda equals q plus one, r plus over a is root q, and r minus over a is one over root q: the points i root five and i over root five.",
    "The flip, tau goes to minus one over tau, sends i r plus over a to i a over r plus, which is i r minus over a. It exchanges the two horizons, for every hole that has two.",
    "The inner horizon of the prime's own hole is the fixed point of Fricke's involution of level q: tau goes to minus one over q tau.",
    "Now spin the hole past extremal. The horizons become complex: r equals M plus or minus i times the root of a squared minus M squared, and each has size exactly a.",
    "So the points i r over a have size one. As lambda falls, the two points meet at i, then leave the axis and travel along the unit circle.",
    "That circle is one wall of the modular table, which comes next.",
    "The tree proves that Ramanujan's bound for its waves is the same statement as: every wave's horizon points lie on this circle. It is an equivalent form. For these waves, the bound itself is still open.",
]


def lam3(B):
    if not B.on(6):
        return 6.0
    L = B.ends[6] - B.starts[6]
    u = B.u(6)
    if u < 0.4 * L:
        return 6.0 + (EDGE - 6.0) * B.p(6, 0.4 * L)
    v = min(1.0, (u - 0.4 * L) / (0.5 * L))
    v = v * v * (3 - 2 * v)
    return EDGE + (1.2 - EDGE) * v


def horizon_points(lam):
    M, a = lam / 4, SQ5 / 2
    d = M * M - a * a
    if d >= 0:
        rp, rm = M + math.sqrt(d), M - math.sqrt(d)
        return complex(0, rp / a), complex(0, rm / a)
    s = math.sqrt(-d)
    return complex(-s / a, M / a), complex(s / a, M / a)


def scene3(fig, t, B):
    title(fig, '3 · One flip')
    eq(fig, 0.05, 0.82, r'$\alpha\ \mapsto\ q/\alpha$', B, 0, size=26)
    eq(fig, 0.05, 0.745, r'$r_+r_-=a^2\quad\Rightarrow\quad r\ \mapsto\ a^2/r$', B, 0, size=24)
    eq(fig, 0.05, 0.665, r'$z_\pm=i\,r_\pm/a$', B, 1, size=24)
    eq(fig, 0.05, 0.595, r'$\lambda=q+1:\quad z_+=i\sqrt{5},\quad z_-=i/\sqrt{5}$', B, 2, size=22)
    eq(fig, 0.05, 0.515, r'$S(\tau)=-\dfrac{1}{\tau}:\quad S\!\left(\dfrac{ir_+}{a}\right)=\dfrac{ia}{r_+}=\dfrac{ir_-}{a}$', B, 3, size=22)
    eq(fig, 0.05, 0.425, r'$W_q(\tau)=-\dfrac{1}{q\tau}:\quad W_5\!\left(\dfrac{i}{\sqrt{5}}\right)=\dfrac{i}{\sqrt{5}}$', B, 4, size=22)
    eq(fig, 0.05, 0.335, r'$\lambda^2<4q:\ r_\pm=M\pm i\sqrt{a^2-M^2},\quad |r_\pm|^2=a^2$', B, 5, size=21)
    eq(fig, 0.05, 0.265, r'$\Rightarrow\ |z_\pm|=1$', B, 6, size=22, color=GOLD)
    if B.on(8):
        a8 = B.a(8)
        fig.text(0.05, 0.19, r'Ramanujan–Petersson  $\Leftrightarrow$  every wave’s points lie on $|z|=1$', fontsize=18, color=INK, alpha=a8, va='center')
        fig.text(0.05, 0.145, 'an equivalent form, proved; the bound itself is open for these waves', fontsize=14, color=RED, alpha=a8,
                 va='center')
    if B.on(1):
        al = B.a(1, 0.8)
        ax = plane(fig, [0.55, 0.15, 0.42, 0.75], (-1.7, 1.7), (-0.05, 2.65), alpha=al)
        th = np.linspace(0, math.pi, 300)
        ax.plot(np.cos(th), np.sin(th), color=DIM, lw=1.0, ls=':', alpha=al)
        if B.on(7):
            table_outline(ax, alpha=B.a(7, 0.8), fill=0.12, top=2.6)
            ax.text(0.27, 2.35, 'the table', color=GOLD, fontsize=13, ha='center', alpha=B.a(7))
        lam = lam3(B)
        zp, zm = horizon_points(lam)
        ap = B.a(1)
        for z, lab, col in ((zp, r'$z_+$', GOLD), (zm, r'$z_-$', BLUE)):
            ax.plot([z.real], [z.imag], 'o', ms=10, color=col, mec=INK, mew=0.7, alpha=ap)
            ax.text(z.real + 0.09, z.imag + 0.06, lab, color=col, fontsize=15, alpha=ap)
        if B.on(3) and not B.on(5):
            v = B.span(3)
            ly = math.log(SQ5) * (1 - 2 * v)
            for y0, col in ((math.exp(ly), GOLD), (math.exp(-ly), BLUE)):
                ax.plot([0], [y0], 'o', ms=8, color=col, alpha=0.45 * (1 - abs(2 * v - 1)) * B.a(3))
            ax.plot([0], [1], 'x', ms=8, color=INK, alpha=B.a(3))
            ax.text(0.08, 0.93, r'$S$ fixes $i$', color=INK, fontsize=12, alpha=B.a(3))
        if B.on(4) and not B.on(6):
            ax.plot([0], [1 / SQ5], 'o', ms=20, mfc='none', mec=GOLD, mew=1.5, alpha=B.a(4))
            ax.text(-0.12, 1 / SQ5 - 0.02, r'$W_5$ fixes it', color=GOLD, fontsize=12, ha='right', alpha=B.a(4))
        if B.on(6):
            ax.text(1.65, 2.55, rf'$\lambda={lam:.3f}$' + '\n' + rf'$|z_+|={abs(zp):.6f}$', color=INK, fontsize=13, ha='right',
                    va='top', alpha=B.a(6))
    names = []
    if B.on(0) and not B.on(1):
        names = ['RH.InversionPath.kerr_inversion']
    elif B.on(3) and not B.on(4):
        names = ['RH.HoleComplexTime.flip_swaps_horizons']
    elif B.on(4) and not B.on(5):
        names = ['RH.HoleComplexTime.rung_fricke']
    elif B.on(5) and not B.on(7):
        names = ['RH.HoleComplexTime.horizon_wall']
    elif B.on(8):
        names = ['RH.HoleComplexTime.rp_iff_circle']
    lean(fig, names)


# ---------------------------------------------------------------------------------------------------------------------
# Scene 4. One table

S4 = [
    "That table is the region of the upper half plane with real part between zero and one half, above the unit circle. It is open to the top.",
    "Its geometry is hyperbolic: lengths are divided by the height y, the straight lines are vertical lines and semicircles centred on the real axis, and its area is pi over six.",
    "The tree derives from Einstein's vacuum equations that, near its singularity, a homogeneous universe moves like a ball on this table, bouncing off its three walls.",
    "And it proves that the motion is ergodic: a typical path fills the table evenly.",
    "Now quantise, with the wave operator of the DeWitt metric and the walls as a boundary condition. The states are waves psi on the table, eigenfunctions of the Laplacian with eigenvalue s times one minus s, vanishing on the walls.",
    "Here is the first of them, computed: a sum of Bessel functions times sines, with s equal to one half plus i times nine point five three three seven.",
    "For every such wave, the real part of s is one half. And the waves are Hecke: psi at p z, plus psi at the p points z plus j over p, is lambda p times psi at z.",
    "That lambda p is the lambda of our quadratic. For this wave, lambda two is about minus one point five one, and the two roots of its quadratic lie on the circle of radius root two. Summing a wave over a Kerr hole's covers of degree p is this same operator.",
]


def scene4(fig, t, B):
    title(fig, '4 · One table')
    eq(fig, 0.05, 0.82, r'$0<\mathrm{Re}\,z<\frac{1}{2},\quad |z|>1$', B, 0, size=24)
    eq(fig, 0.05, 0.745, r'$ds^2=\dfrac{dx^2+dy^2}{y^2},\qquad \mathrm{area}=\dfrac{\pi}{6}$', B, 1, size=22)
    note(fig, 0.05, 0.665, "Einstein's vacuum equations  →  Bianchi IX  →  a billiard on the table", B, 2, size=16, color=INK)
    note(fig, 0.05, 0.62, 'the billiard flow is ergodic', B, 3, size=16, color=INK)
    eq(fig, 0.05, 0.545, r'$\Delta\psi=s(1-s)\,\psi,\quad \Delta=-y^2(\partial_x^2+\partial_y^2),\quad \psi=0$ on the walls', B, 4, size=19)
    eq(fig, 0.05, 0.46, r'$\psi(z)=\sum_{n\geq1}c_n\sqrt{y}\,K_{i\gamma}(2\pi ny)\,\sin(2\pi nx)$', B, 5, size=21)
    note(fig, 0.05, 0.405, r'$s=\frac{1}{2}+i\gamma,\quad \gamma=9.53369526\ldots$  (computed here by Hejhal’s method)', B, 5, size=15)
    eq(fig, 0.05, 0.335, r'$\mathrm{Re}\,s=\frac{1}{2},\qquad \psi(pz)+\sum_{j=0}^{p-1}\psi\!\left(\frac{z+j}{p}\right)=\lambda_p\,\psi(z)$', B, 6, size=20)
    R, c, ck = wave(9.5337)
    lam2_ = math.sqrt(2) * c[1]
    if B.on(6):
        fig.text(0.05, 0.265, rf'check, $p=2,3$: relative error ${ck["hecke_clause_rel"]:.0e}$;   $c_4-c_2^2+1={ck["c4_minus_c2sq_plus1"]:.0e}$',
                 fontsize=14, color=DIM, alpha=B.a(6), va='center')
    if B.on(7):
        a7 = B.a(7)
        al_, be_ = roots(lam2_, 2.0)
        fig.text(0.05, 0.215, rf'$\lambda_2=\sqrt{{2}}\,c_2={lam2_:.4f}:\quad x^2-\lambda_2x+2,\quad |\alpha|=|\beta|={abs(al_):.6f}=\sqrt{{2}}$',
                 fontsize=19, color=GOLD, alpha=a7, va='center')
        fig.text(0.05, 0.17, "covers of degree p of a Kerr hole, summed  =  the Hecke operator at p", fontsize=15, color=INK, alpha=a7,
                 va='center')
    # the table
    al = B.a(0, 0.8)
    ax = plane(fig, [0.60, 0.13, 0.37, 0.78], (-0.56, 0.62), (0.72, 2.3), alpha=al)
    if B.on(5):
        xs, ys, g = wave_grid(9.5337)
        a5 = B.a(5, 1.2)
        ax.pcolormesh(xs, ys, g, cmap='RdYlBu_r', vmin=-1, vmax=1, shading='auto', alpha=0.9 * a5, rasterized=True)
        ax.contour(xs, ys, np.nan_to_num(g, nan=0.0), levels=[0], colors=[INK], linewidths=0.6, alpha=0.6 * a5)
        X, Y = np.meshgrid(xs, ys)
    table_outline(ax, alpha=al, top=2.3, mirror=True, fill=0.0 if B.on(5) else 0.10)
    ax.text(0.30, 0.83, r'$|z|=1$', color=GOLD, fontsize=12, ha='center', alpha=al)
    ax.text(-0.04, 2.15, r'$x=0$', color=GOLD, fontsize=12, ha='right', alpha=al)
    ax.text(0.54, 2.15, r'$x=\frac{1}{2}$', color=GOLD, fontsize=12, alpha=al)
    if B.on(1) and not B.on(5):
        a1 = B.a(1)
        for cx, r in ((0.25, 1.3), (0.75, 1.05), (-0.2, 1.15)):
            th = np.linspace(0, math.pi, 200)
            ax.plot(cx + r * np.cos(th), r * np.sin(th), color=BLUE, lw=0.8, alpha=0.5 * a1 * (0 if B.on(2) else 1))
    if B.on(2) and not B.on(5):
        pts, bounces = billiard()
        if not B.on(3):
            nb = 1 + int(10 * B.span(2))
            end = bounces[min(nb, len(bounces) - 1)]
            frac = (B.span(2) * 10) % 1
            k = bounces[min(nb - 1, len(bounces) - 1)] + int(frac * (end - bounces[min(nb - 1, len(bounces) - 1)]))
            ax.plot(pts[:k, 0], pts[:k, 1], color=INK, lw=1.0, alpha=0.85)
            ax.plot([pts[k, 0]], [pts[k, 1]], 'o', ms=8, color=GOLD)
        else:
            nb = 11 + int((len(bounces) - 12) * B.span(3))
            k = bounces[nb]
            ax.plot(pts[:k, 0], pts[:k, 1], color=INK, lw=0.5, alpha=0.35)
            ax.plot([pts[k, 0]], [pts[k, 1]], 'o', ms=7, color=GOLD)
            ax.text(0.6, 0.76, f'{nb} bounces', color=INK, fontsize=12, ha='right', alpha=B.a(3))
    names = []
    if B.on(1) and not B.on(2):
        names = ['RH.GravityLaw.WeylLaw.area_tile']
    elif B.on(2) and not B.on(4):
        names = ['RH.GravityLaw.Root.RootI', 'GaussErgodic.billiard_ergodic']
    elif B.on(4) and not B.on(6):
        names = ['RH.GravityLaw.Root.RootI']
    elif B.on(6) and not B.on(7):
        names = ['RH.BilliardBound.HeckeWave.half', 'exists_hecke_wave']
    elif B.on(7):
        names = ['RH.GravityLaw.CoverJoins.coverOp_eq_heckeOp']
    lean(fig, names)


# ---------------------------------------------------------------------------------------------------------------------
# Scene 5. Where a wave can put its mass

S5 = [
    "Now a question about the waves. As the energy grows, does each wave spread out evenly over the table?",
    "That is quantum unique ergodicity. For these waves it is a theorem of Lindenstrauss, with Soundararajan's work on the cusp: the mass of the j-th wave tends to six over pi times the area.",
    "In the tree, Soundararajan's half is proved, and Lindenstrauss's half is an open input. Today we built the first pieces of his route.",
    "His route runs through the Hecke points. From a point z, take p to the k minus i, times z, plus b, all over p to the i.",
    "The primitive ones at level k number p plus one, times p to the k minus one. They are the spheres of a tree with p plus one branches at every point.",
    "For a Hecke wave, the sums over these spheres keep a conserved energy, so two neighbouring spheres always hold a definite share of psi at z, set only by p and lambda p. Here, for the first wave and the prime two, they hold more than the bound requires.",
    "Then a kernel tuned to energy T. The tree's trace formula gives its value at the origin as the density of the spectrum: one over four pi, times the integral of h of r, times r tanh pi r.",
    "With h peaked at T, that value grows like T. So no wave can put more than a multiple of T of its mass at any point away from the walls.",
    "The next step of the route is counting the Hecke points that come back near z.",
]

Z5 = complex(0.27, 1.25)


@lru_cache(maxsize=None)
def spread_check():
    R, c, _ = wave(9.5337)
    p, k = 2, 1
    lam = math.sqrt(2) * c[1]
    f = lambda w: maass.psi(R, c, w.real, w.imag) ** 2
    lhs = 0.0
    for kk in (k, k + 1):
        for i in range(kk + 1):
            for b in range(p ** i):
                if 0 < i < kk and b % p == 0:
                    continue
                lhs += f((p ** (kk - i) * Z5 + b) / p ** i)
    cpl = p / (p + 1) * ((p + 1) ** 2 - lam ** 2) / (p ** 2 * (1 + abs(lam) / (2 * math.sqrt(p))))
    return lhs / f(Z5), cpl


@lru_cache(maxsize=None)
def tuned_curve(T=20.0, delta=0.5):
    u = np.linspace(-delta, delta, 2001)[1:-1]
    phi = np.exp(-1 / (1 - (u / delta) ** 2))
    du = u[1] - u[0]
    r = np.linspace(0, 2 * T, 900)
    ph = lambda xi: np.sum(phi * np.cos(np.outer(xi, u)), axis=1) * du
    h = (ph(r - T) + ph(r + T)) / 2
    return r, h, np.sum(phi) * du


def scene5(fig, t, B):
    title(fig, '5 · Where a wave can put its mass')
    eq(fig, 0.05, 0.80, r'$|\psi_j|^2\,d\mu\ \longrightarrow\ \dfrac{6}{\pi}\,d\mu\qquad(\mathrm{Im}\,s_j\to\infty)$', B, 1, size=23)
    if B.on(2):
        fig.text(0.05, 0.725, 'Soundararajan (no escape): proved in Lean', fontsize=15, color=GREEN, alpha=B.a(2), va='center')
        fig.text(0.05, 0.69, 'Lindenstrauss (limits are area): an open input', fontsize=15, color=RED, alpha=B.a(2), va='center')
    eq(fig, 0.05, 0.615, r'$\dfrac{p^{k-i}z+b}{p^{i}}$', B, 3, size=24)
    eq(fig, 0.21, 0.615, r'$|S_k|=(p+1)\,p^{k-1}:\ 3,\ 6,\ 12$', B, 4, size=21)
    eq(fig, 0.05, 0.525, r'$\sum_{S_k}|\psi|^2+\sum_{S_{k+1}}|\psi|^2\ \geq\ \dfrac{p}{p+1}\cdot\dfrac{(p+1)^2-\lambda_p^2}{p^2\,(1+|\lambda_p|/2\sqrt{p})}\,|\psi(z)|^2$',
       B, 5, size=18)
    if B.on(5):
        ratio, cpl = spread_check()
        fig.text(0.05, 0.455, rf'first wave, $p=2$, $k=1$:  left $= {ratio:.3f}\,|\psi(z)|^2\ \geq\ {cpl:.3f}\,|\psi(z)|^2$', fontsize=16,
                 color=GOLD, alpha=B.a(5), va='center')
    eq(fig, 0.05, 0.375, r'$k(0)=\dfrac{1}{4\pi}\int h(r)\,r\tanh(\pi r)\,dr$', B, 6, size=22)
    eq(fig, 0.05, 0.285, r'$k_2(0)\leq A+B\,|T|\ \Rightarrow\ |\psi_j(a)|^2\leq C\,|\mathrm{Im}\,s_j|$', B, 7, size=21, color=GOLD)
    note(fig, 0.05, 0.225, 'at every point a at distance ε from the walls, for every wave above a fixed height', B, 7, size=14)
    note(fig, 0.05, 0.165, 'next: count the Hecke points that return near z', B, 8, size=17, color=INK)

    if not B.on(6):
        # the two waves' densities, then the Hecke points on the first
        if not B.on(3):
            for k, (R0, x0) in enumerate(((9.5337, 0.56), (14.3585, 0.78))):
                ax = plane(fig, [x0, 0.16, 0.20, 0.72], (-0.04, 0.54), (0.8, 2.3), alpha=B.a(0))
                xs, ys, g = wave_grid(R0)
                half = xs >= 0
                ax.pcolormesh(xs[half], ys, g[:, half] ** 2, cmap='magma', vmin=0, vmax=1, shading='auto', alpha=B.a(0, 1.0),
                              rasterized=True)
                table_outline(ax, alpha=B.a(0), top=2.3)
                ax.text(0.25, 0.86, rf'$\gamma={wave(R0)[0]:.4f}$', color=INK, fontsize=12, ha='center', alpha=B.a(0))
            fig.text(0.77, 0.12, r'$|\psi|^2$ for the first and third odd waves', fontsize=13, color=DIM, ha='center', alpha=B.a(0))
        else:
            ax = plane(fig, [0.58, 0.14, 0.39, 0.76], (-0.08, 1.0), (0.8, 3.0), alpha=B.a(3))
            xs, ys, g = wave_grid(9.5337)
            half = xs >= 0
            ax.pcolormesh(xs[half], ys, g[:, half] ** 2, cmap='magma', vmin=0, vmax=1, shading='auto', alpha=0.55, rasterized=True)
            table_outline(ax, alpha=1.0, top=3.0)
            ax.text(0.99, 0.86, 'points with y > 3 lie\nhigher in the cusp', color=DIM, fontsize=11, ha='right')
            ax.plot([Z5.real], [Z5.imag], 'o', ms=10, color=INK, mec=BG)
            ax.text(Z5.real + 0.02, Z5.imag + 0.05, r'$z$', color=INK, fontsize=15)
            for k, col in ((1, GOLD), (2, BLUE), (3, GREEN)):
                if k == 1 or B.on(4):
                    a = B.a(3) if k == 1 else B.a(4, 0.6 + 0.4 * k)
                    hp = hecke_points(Z5, 2, k)
                    ax.plot([w.real for w in hp], [w.imag for w in hp], 'o', ms=7, color=col, alpha=a, mec=BG)
                    ax.text(0.99, 2.9 - 0.12 * k, rf'$k={k}$: {len(hp)} points', color=col, fontsize=13, ha='right', alpha=a)
            if B.on(4):
                tx = fig.add_axes([0.455, 0.565, 0.11, 0.11])
                tx.set_xlim(-1.2, 1.2); tx.set_ylim(-1.2, 1.2); tx.set_aspect('equal'); tx.axis('off')
                a4 = B.a(4)
                tx.plot([0], [0], 'o', ms=5, color=INK, alpha=a4)
                for i in range(3):
                    t1 = 2 * math.pi * i / 3 + math.pi / 2
                    p1 = (0.45 * math.cos(t1), 0.45 * math.sin(t1))
                    tx.plot([0, p1[0]], [0, p1[1]], color=GOLD, lw=1, alpha=a4)
                    for j in (-1, 1):
                        t2 = t1 + j * 0.5
                        p2 = (0.85 * math.cos(t2), 0.85 * math.sin(t2))
                        tx.plot([p1[0], p2[0]], [p1[1], p2[1]], color=BLUE, lw=1, alpha=a4)
                        for m in (-1, 1):
                            t3 = t2 + m * 0.22
                            p3 = (1.15 * math.cos(t3), 1.15 * math.sin(t3))
                            tx.plot([p2[0], p3[0]], [p2[1], p3[1]], color=GREEN, lw=0.8, alpha=a4)
    else:
        r, h, I = tuned_curve()
        ax = fig.add_axes([0.58, 0.40, 0.38, 0.42])
        ax.set_facecolor(BG)
        a6 = B.a(6)
        ax.fill_between([19, 21], -0.02, 0.2, color=GOLD, alpha=0.18 * a6, lw=0)
        ax.plot(r, h, color=GOLD, lw=2, alpha=a6)
        ax.axhline(I / 8, color=BLUE, ls='--', lw=1, alpha=a6)
        ax.set_xlim(0, 40); ax.set_ylim(-0.03, 0.2)
        ax.set_yticks([]); ax.tick_params(labelsize=11, colors=DIM)
        for s in ('top', 'right', 'left'):
            ax.spines[s].set_visible(False)
        ax.text(39, 0.18, r'$h(r)=\hat g_T(r),\ T=20$', color=GOLD, fontsize=14, ha='right', alpha=a6)
        ax.text(1, I / 8 + 0.006, r'$(\int\varphi)/8$', color=BLUE, fontsize=12, alpha=a6)
        ax.text(20, -0.025, 'band |r − T| ≤ 1', color=GOLD, fontsize=11, ha='center', alpha=a6)
        if B.on(7):
            bx = fig.add_axes([0.58, 0.14, 0.38, 0.2])
            bx.set_facecolor(BG)
            a7 = B.a(7)
            dens = h * h * r * np.tanh(np.pi * r) / (4 * np.pi)
            bx.fill_between(r, 0, dens, color=BLUE, alpha=0.5 * a7, lw=0)
            bx.set_xlim(0, 40); bx.set_yticks([]); bx.tick_params(labelsize=11, colors=DIM)
            for s in ('top', 'right', 'left'):
                bx.spines[s].set_visible(False)
            bx.text(0.5, dens.max() * 0.9, r'$\frac{1}{4\pi}h^2\,r\tanh\pi r$:  area $=k_2(0)\approx\frac{T}{4}\int\varphi^2$', color=BLUE,
                    fontsize=13, ha='left', alpha=a7)
    names = []
    if B.on(2) and not B.on(3):
        names = ['RH.GravityLaw.ClassicalLimit.noEscape']
    elif B.on(4) and not B.on(5):
        names = ['RH.QUE.card_heckeSet']
    elif B.on(5) and not B.on(6):
        names = ['RH.QUE.wave_pair_spread']
    elif B.on(6) and not B.on(7):
        names = ['RH.QUE.kinv_zero_spec']
    elif B.on(7):
        names = ['RH.QUE.weyl_size', 'local_weyl_table']
    lean(fig, names)


# ---------------------------------------------------------------------------------------------------------------------
# Scene 6. The ladder

S6 = [
    "A second thread. The Grassmannian of three-planes in b plus four dimensions has a cluster seed: a grid of two rows and b columns, joined by arrows.",
    "Its form puts a two on the diagonal, and a one for every arrow.",
    "Now take the singularity z squared, plus x cubed, plus y to the b plus one. Sebastiani and Thom's formula builds its lattice from two chains, as a tensor product.",
    "Change the signs on a checkerboard, and the two matrices agree, entry by entry. The tree proves this for every b.",
    "Climbing the ladder, b equals one, two, three and four give the lattices A two, D four, E six and E eight.",
    "The fourth is E eight, the same lattice as the icosians. Classically, the link of z squared plus x cubed plus y to the fifth is Poincaré's homology sphere.",
    "For b from one to six, the determinants are three, four, three, one, zero, one, and then they repeat every six rungs. And every six rungs, the lattice gains one more E eight plus two hyperbolic planes.",
]


def grid_quiver(a, b):
    N = a * b
    Bm = np.zeros((N, N), dtype=int)
    arrows = []
    def add(u, v):
        Bm[u, v] += 1; Bm[v, u] -= 1; arrows.append((u, v))
    for i in range(a):
        for j in range(b):
            u = i * b + j
            if i + 1 < a: add(u, u + b)
            if j + 1 < b: add(u, u + 1)
            if i + 1 < a and j + 1 < b: add(u + b + 1, u)
    return Bm, arrows


def milnor(b):
    se = lambda n: np.eye(n, dtype=int) - np.eye(n, k=1, dtype=int)
    V = np.kron(se(2), se(b))
    return V + V.T


def idet(M):
    from fractions import Fraction
    A = [[Fraction(int(x)) for x in row] for row in M]
    n, d = len(A), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return int(d)


DYNKIN = {
    1: ('A_2', [(0, 0), (1, 0)], [(0, 1)]),
    2: ('D_4', [(0, 0), (1, 0), (1.7, 0.6), (1.7, -0.6)], [(0, 1), (1, 2), (1, 3)]),
    3: ('E_6', [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (2, 0.8)], [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]),
    4: ('E_8', [(k, 0) for k in range(7)] + [(4, 0.8)], [(k, k + 1) for k in range(6)] + [(4, 7)]),
}


def matrix_panel(fig, rect, M, alpha, title_, cmap_vals=True):
    ax = fig.add_axes(rect)
    ax.set_facecolor(BG)
    n = M.shape[0]
    col = {2: GOLD, 1: RED, -1: BLUE}
    for r in range(n):
        for c in range(n):
            v = int(M[r, c])
            if v:
                ax.add_patch(__import__('matplotlib').patches.Rectangle((c, n - 1 - r), 0.92, 0.92, color=col.get(v, GREEN), alpha=alpha))
    ax.set_xlim(-0.2, n + 0.1); ax.set_ylim(-0.2, n + 0.1); ax.set_aspect('equal'); ax.axis('off')
    ax.text(n / 2, n + 0.5, title_, color=INK, fontsize=13, ha='center', alpha=alpha)
    return ax


def scene6(fig, t, B):
    title(fig, '6 · The ladder')
    b = 4
    eq(fig, 0.05, 0.82, r'seed of $\mathrm{Gr}(3,\,b+4)$:  a $2\times b$ grid', B, 0, size=22)
    eq(fig, 0.05, 0.74, r'its form:  $2I+|B|$', B, 1, size=22)
    eq(fig, 0.05, 0.655, r'$z^2+x^3+y^{b+1}:\quad V=V(x^3)\otimes V(y^{b+1}),\quad V(x^{n+1})=I-N$', B, 2, size=19)
    eq(fig, 0.05, 0.575, r"$(-1)^{i+j}\,(V+V^{\top})\,(-1)^{i'+j'}\ =\ 2I+|B|$", B, 3, size=21, color=GOLD)
    eq(fig, 0.05, 0.49, r'$b=1,2,3,4:\quad A_2,\ D_4,\ E_6,\ E_8$', B, 4, size=22)
    note(fig, 0.05, 0.425, r'$b=4$: $E_8$ = the icosian lattice;  classically its link is Poincaré’s homology sphere', B, 5, size=15, color=INK)
    if B.on(6):
        dets = [idet(milnor(k)) for k in range(1, 13)]
        a6 = B.a(6)
        fig.text(0.05, 0.345, 'b = 1 … 6:   det = ' + ', '.join(str(abs(d)) for d in dets[:6]) + ';   then the same again', fontsize=16,
                 color=GOLD, alpha=a6, va='center')
        dx_ = fig.add_axes([0.58, 0.22, 0.38, 0.5])
        dx_.set_facecolor(BG)
        bs = list(range(1, 19))
        ds = [abs(idet(milnor(k))) for k in bs]
        for k0 in range(0, 18, 6):
            dx_.axvspan(k0 + 0.5, k0 + 6.5, color=GOLD if (k0 // 6) % 2 == 0 else BLUE, alpha=0.06 * a6, lw=0)
        dx_.plot(bs, ds, '-o', color=GOLD, ms=7, lw=1.2, alpha=a6)
        dx_.set_xticks(bs); dx_.set_yticks([0, 1, 3, 4]); dx_.tick_params(labelsize=11, colors=DIM)
        for s in ('top', 'right'):
            dx_.spines[s].set_visible(False)
        dx_.set_xlabel(r'$b$', color=INK, fontsize=14); dx_.set_ylabel(r'$\det$', color=INK, fontsize=14)
        dx_.text(4, 1.25, r'$E_8$', color=GOLD, fontsize=13, ha='center', alpha=a6)
        dx_.text(10, 1.25, r'$E_8^2\oplus U^2$', color=GOLD, fontsize=13, ha='center', alpha=a6)
        dx_.text(16, 1.25, r'$E_8^3\oplus U^4$', color=GOLD, fontsize=13, ha='center', alpha=a6)
        fig.text(0.05, 0.255, r'$\mathrm{grid}(2,\,b+6)\ \cong\ \mathrm{grid}(2,\,b)\ \oplus\ E_8\oplus U\oplus U$', fontsize=21, color=INK,
                 alpha=a6, va='center')
    # the grid quiver
    if B.on(0) and not B.on(4):
        ax = fig.add_axes([0.60, 0.62, 0.34, 0.22])
        ax.set_xlim(-0.5, b - 0.5); ax.set_ylim(-1.6, 0.6); ax.axis('off')
        a0 = B.a(0)
        Bm, arrows = grid_quiver(2, b)
        pos = {i * b + j: (j, -i) for i in range(2) for j in range(b)}
        for u, v in arrows:
            (x1, y1), (x2, y2) = pos[u], pos[v]
            ax.annotate('', xy=(x2 - 0.12 * (x2 - x1), y2 - 0.12 * (y2 - y1)), xytext=(x1 + 0.12 * (x2 - x1), y1 + 0.12 * (y2 - y1)),
                        arrowprops=dict(arrowstyle='->', color=BLUE, lw=1.3, alpha=a0))
        for u, (x, y) in pos.items():
            ax.plot([x], [y], 'o', ms=12, color=GOLD, alpha=a0)
        ax.text(b - 0.5, 0.5, rf'$b={b}$', color=INK, fontsize=14, ha='right', alpha=a0)
    if B.on(1) and not B.on(4):
        Bm, _ = grid_quiver(2, b)
        G = 2 * np.eye(2 * b, dtype=int) + np.abs(Bm)
        matrix_panel(fig, [0.56, 0.17, 0.17, 0.32], G, B.a(1), r'$2I+|B|$')
    if B.on(2) and not B.on(4):
        S = milnor(b)
        sg = np.array([(-1) ** ((u // b) + (u % b)) for u in range(2 * b)])
        v = B.p(3, 1.5) if B.on(3) else 0.0
        shown = S if v < 0.5 else (sg[:, None] * S * sg[None, :])
        matrix_panel(fig, [0.77, 0.17, 0.17, 0.32], shown, B.a(2), r'$V+V^{\top}$' if v < 0.5 else r'signed $V+V^{\top}$')
        if B.on(3):
            Bm, _ = grid_quiver(2, b)
            G = 2 * np.eye(2 * b, dtype=int) + np.abs(Bm)
            diff = int(np.sum((sg[:, None] * S * sg[None, :]) != G))
            fig.text(0.755, 0.13, f'entries that differ: {diff} of {4 * b * b}', fontsize=13, color=GOLD, ha='center', alpha=B.a(3, 1.6))
    if B.on(4) and not B.on(6):
        for k in range(1, 5):
            if B.on(4) and B.u(4) >= 0.9 * (k - 1) or B.on(5):
                a = B.a(4, 0.6 + 0.9 * (k - 1)) if not B.on(5) else 1.0
                name, nodes, edges = DYNKIN[k]
                ax = fig.add_axes([0.58, 0.80 - 0.165 * k, 0.38, 0.13])
                ax.set_xlim(-0.6, 7.2); ax.set_ylim(-0.9, 1.2); ax.axis('off')
                for (i, j) in edges:
                    ax.plot([nodes[i][0], nodes[j][0]], [nodes[i][1], nodes[j][1]], color=DIM, lw=1.5, alpha=a)
                for (x, y) in nodes:
                    ax.plot([x], [y], 'o', ms=11, color=GOLD if k == 4 else BLUE, alpha=a, mec=INK, mew=0.6)
                ax.text(-0.5, -0.75, rf'$b={k}$:  ${name}$', color=INK, fontsize=14, alpha=a)
    names = []
    if B.on(3) and not B.on(4):
        names = ['RH.GrassmannCluster.milnor_ladder']
    elif B.on(5) and not B.on(6):
        names = ['RH.GrassmannCluster.milnor_icosian']
    elif B.on(6):
        names = ['RH.GrassmannCluster.milnor_det', 'ladder_step']
    lean(fig, names)


# ---------------------------------------------------------------------------------------------------------------------
# Scene 7. The glue and the balance

S7 = [
    "The holes at different primes are tied together in finitely many classes. For even lattices of determinant one, there is one class in rank eight, two in rank sixteen, and twenty-four in rank twenty-four.",
    "At a prime p, Kneser's step takes a lattice to its p-neighbours. At rank sixteen, the numbers of steps between the two lattices make a two by two matrix.",
    "On the uniform vector, one one, the step's energy is zero: every step leaves it alone. The tree reads it as the vacuum, and as light.",
    "The other eigenvector, four hundred five, minus two hundred eighty-six, has energy six hundred ninety-one times t of p, where t of p is the number of steps from E eight plus E eight to D sixteen plus, divided by four hundred five. That is the gap, at every prime.",
    "How far a step pushes everything off the vacuum is the one number that matters. The same kind of number is Ramanujan's bound on supersingular curves, and the mass gap of a lattice gauge theory, which the tree proves at strong coupling.",
    "And everything balances. Take twelve over thirty-five, and measure its size at every prime and at infinity.",
    "At two it is a quarter, at three a third, at five it is five, at seven, seven, and at infinity, twelve over thirty-five. The product is one.",
    "Every global proof in the tree closes this way: a change at finitely many primes, measured at every place, adding to zero. The proofs ported into the tree, of the Riemann hypothesis, abc, Beal's conjecture, and the rank part of Birch and Swinnerton-Dyer, are among them.",
]


def scene7(fig, t, B):
    title(fig, '7 · The glue and the balance')
    # the classes
    if not B.on(5):
        ax = fig.add_axes([0.04, 0.50, 0.44, 0.36])
        ax.set_xlim(0, 25); ax.set_ylim(0, 3.4); ax.axis('off')
        a0 = B.a(0)
        rows = [(2.8, 1, 'rank 8', [r'$E_8$']), (1.8, 2, 'rank 16', [r'$E_8\oplus E_8$', r'$D_{16}^+$']), (0.8, 24, 'rank 24', [])]
        for y, n, lab, names in rows:
            ax.text(0, y, lab, color=DIM, fontsize=14, va='center', alpha=a0)
            for k in range(n):
                x = 4.5 + k * (0.8 if n == 24 else 3.5)
                ax.plot([x], [y], 'o', ms=9 if n == 24 else 13, color=GOLD, alpha=a0)
                if names:
                    ax.text(x, y + 0.35, names[k], color=INK, fontsize=13, ha='center', alpha=a0)
            ax.text(25.6, y, f'{n}', color=GOLD, fontsize=15, ha='right', va='center', alpha=a0)
        ax.text(4.5, 0.25, '23 Niemeier lattices and Leech', color=DIM, fontsize=12, alpha=a0)
        if B.on(1):
            a1 = B.a(1)
            gx = fig.add_axes([0.52, 0.42, 0.44, 0.44])
            gx.set_xlim(-1.6, 1.6); gx.set_ylim(-1.3, 1.3); gx.set_aspect('equal'); gx.axis('off')
            for x, lab in ((-0.9, r'$E_8\oplus E_8$'), (0.9, r'$D_{16}^+$')):
                gx.plot([x], [0], 'o', ms=34, color=GOLD, alpha=a1)
                gx.text(x, -0.42, lab, color=INK, fontsize=15, ha='center', alpha=a1)
            gx.annotate('', xy=(0.62, 0.12), xytext=(-0.62, 0.12), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2, alpha=a1,
                                                                                    connectionstyle='arc3,rad=-0.25'))
            gx.annotate('', xy=(-0.62, -0.12), xytext=(0.62, -0.12), arrowprops=dict(arrowstyle='->', color=BLUE, lw=2, alpha=a1,
                                                                                     connectionstyle='arc3,rad=-0.25'))
            gx.text(0, 0.62, r'$N_{01}(p)=405\,t(p)$', color=BLUE, fontsize=14, ha='center', alpha=a1)
            gx.text(0, -0.78, r'$N_{10}(p)=286\,t(p)$', color=BLUE, fontsize=14, ha='center', alpha=a1)
        eq(fig, 0.05, 0.40, r'$H(p)\,(1,1)=0$', B, 2, size=24)
        note(fig, 0.30, 0.40, 'the vacuum: left alone by every step', B, 2, size=15, color=INK)
        eq(fig, 0.05, 0.32, r'$H(p)\,(405,-286)=691\,t(p)\,(405,-286)$', B, 3, size=23, color=GOLD)
        note(fig, 0.05, 0.26, r'$t(p)$ = (steps from $E_8\oplus E_8$ to $D_{16}^+$)/405, a whole number;  the gap, at every prime', B, 3, size=14)
        if B.on(4):
            a4 = B.a(4)
            for k, s in enumerate(['the same kind of number:', '·  Ramanujan’s bound for the supersingular step',
                                   '·  the mass gap of a lattice gauge theory (proved at β ≤ 1/160)']):
                fig.text(0.05, 0.205 - 0.038 * k, s, fontsize=14.5, color=INK, alpha=a4, va='center')
    else:
        # the product formula for 12/35
        x = 12 / 35
        places = [('2', 1 / 4), ('3', 1 / 3), ('5', 5.0), ('7', 7.0), ('∞', x)]
        eq(fig, 0.05, 0.82, r'$x=\dfrac{12}{35}=\dfrac{2^2\cdot 3}{5\cdot 7}$', B, 5, size=26)
        if B.on(6):
            L = B.ends[6] - B.starts[6]
            shown = min(5, 1 + int(5 * B.u(6) / (0.8 * L)))
            ax = fig.add_axes([0.50, 0.22, 0.44, 0.62])
            ax.set_facecolor(BG)
            vals = [math.log(v) for _, v in places]
            for k in range(shown):
                col = GOLD if vals[k] > 0 else BLUE
                ax.bar(k, vals[k], color=col, width=0.6, alpha=B.a(6))
                ax.text(k, vals[k] + (0.08 if vals[k] > 0 else -0.2), f'{places[k][1]:.4g}' if k < 4 else '12/35', color=INK,
                        fontsize=13, ha='center', alpha=B.a(6))
            ax.axhline(0, color=DIM, lw=1)
            ax.set_xticks(range(5)); ax.set_xticklabels([r'$|x|_2$', r'$|x|_3$', r'$|x|_5$', r'$|x|_7$', r'$|x|_\infty$'], fontsize=15)
            ax.tick_params(colors=INK); ax.set_yticks([])
            for s in ('top', 'right', 'left'):
                ax.spines[s].set_visible(False)
            ax.set_ylim(-1.9, 2.3); ax.set_xlim(-0.6, 4.6)
            ax.text(-0.5, 2.1, r'$\log|x|_v$', color=DIM, fontsize=14)
            if shown == 5:
                tot = sum(vals)
                prod = 1.0
                for _, v in places:
                    prod *= v
                fig.text(0.05, 0.66, r'$\prod_v |x|_v=\frac{1}{4}\cdot\frac{1}{3}\cdot 5\cdot 7\cdot\frac{12}{35}=1$', fontsize=24, color=GOLD,
                         alpha=B.a(6), va='center')
                fig.text(0.05, 0.585, rf'$\sum_v\log|x|_v={tot:+.1e}$', fontsize=17, color=DIM, alpha=B.a(6), va='center')
        if B.on(7):
            a7 = B.a(7)
            lines = ['a change at finitely many primes,', 'measured at every place,', 'adds to zero',
                     '', 'ported into the tree and closing this way:', 'the Riemann hypothesis, abc, Beal,', 'the rank part of Birch–Swinnerton-Dyer']
            for k, s in enumerate(lines):
                fig.text(0.05, 0.48 - 0.045 * k, s, fontsize=16, color=INK if k < 3 else DIM, alpha=a7, va='center')
    names = []
    if B.on(0) and not B.on(1):
        names = ['RH.WittEight.mordellRank8', 'wittRank16', 'niemeier']
    elif B.on(2) and not B.on(4):
        names = ['RH.D16Rung.massGap_lattices_691 (with wittRank16)']
    elif B.on(4) and not B.on(5):
        names = ['RH.TransferOperator.uniformGap_small']
    elif B.on(7):
        names = ['RH.riemann_hypothesis', 'OAI…abc', 'OAI…Beal', 'weakBSD']
    lean(fig, names)


# ---------------------------------------------------------------------------------------------------------------------
# Scene 8. One object

S8 = [
    "So what is the object? Start with the Gaussian integers: a square lattice in the plane.",
    "Pi equals two plus i has norm five. Multiplying by pi gives a sublattice, pi L, of index five.",
    "Now turn the whole lattice by pi over pi bar, which is three plus four i over five, a number of size one. That gives a new lattice, L prime.",
    "L and L prime meet in exactly pi L, which has index five in each. The change is at one prime, and it is balanced.",
    "With infinity as a second place and a Frobenius equation, this is the tree's shtuka over the rationals. It exists with no hypothesis at ranks two, four and eight.",
    "Its step at a prime p is a Lorentz boost of rapidity log p, in one added plane. So E eight plus E eight, and D sixteen plus, different at rank sixteen, are one lattice at rank eighteen.",
    "Read that step's quadratic as arithmetic, and it is Frobenius and Ramanujan. As gravity, the horizons of a spinning hole. As spectral theory, waves on one billiard table.",
    "As gauge theory, the Yang–Mills torus, whose area transform is gamma of s times zeta of two s. As topology, a ladder of singularities that reaches E eight.",
    "One family of holes, one for each prime, exchanged by one flip, measured by one rapidity, glued into lattices whose changes balance over every place.",
]


@lru_cache(maxsize=None)
def gauss_count(Rbox=30):
    """Points of L, of L' = (3+4i)/5 L and of L ∩ L' in a disc: the index of the intersection in each."""
    w = complex(3, 4) / 5
    L = [complex(a, b) for a in range(-80, 81) for b in range(-80, 81)]
    inL = [z for z in L if abs(z) <= Rbox]
    Lp = [w * z for z in L if abs(w * z) <= Rbox]
    both = [z for z in Lp if abs(z.real - round(z.real)) < 1e-9 and abs(z.imag - round(z.imag)) < 1e-9]
    piL = [z for z in inL if ((2 * z.real + z.imag) % 5 == 0 and (2 * z.imag - z.real) % 5 == 0)]   # z/(2+i) in Z[i]
    return len(inL), len(Lp), len(both), len(piL), set((round(z.real), round(z.imag)) for z in both) == set((round(z.real), round(z.imag)) for z in piL)


def scene8(fig, t, B):
    title(fig, '8 · One object')
    w = complex(3, 4) / 5
    if not B.on(6):
        ax = fig.add_axes([0.52, 0.12, 0.45, 0.78])
        ax.set_facecolor(BG); ax.set_xlim(-6.2, 6.2); ax.set_ylim(-5.2, 5.2); ax.set_aspect('equal'); ax.axis('off')
        a0 = B.a(0)
        P = [(a, b) for a in range(-9, 10) for b in range(-9, 10)]
        ax.plot([a for a, b in P], [b for a, b in P], 'o', ms=4.5, color=DIM, alpha=a0)
        if B.on(1):
            a1 = B.a(1)
            M = [(a, b) for a, b in P if (2 * a + b) % 5 == 0 and (2 * b - a) % 5 == 0]
            ax.plot([a for a, b in M], [b for a, b in M], 'o', ms=9, color=GOLD, alpha=a1)
            # a fundamental square of pi L: 0, pi, pi + i pi, i pi
            sq = [0, complex(2, 1), complex(1, 3), complex(-1, 2), 0]
            ax.plot([z.real for z in sq], [z.imag for z in sq], color=GOLD, lw=1.4, alpha=a1)
            ax.text(0.5, 1.5, 'area 5', color=GOLD, fontsize=12, alpha=a1)
        if B.on(2):
            v = B.p(2, 2.5)
            rot = complex(math.cos(v * math.atan2(4, 3)), math.sin(v * math.atan2(4, 3)))
            Z = [rot * complex(a, b) for a, b in P]
            ax.plot([z.real for z in Z], [z.imag for z in Z], 'o', ms=4.5, color=BLUE, alpha=0.9 * B.a(2))
        if B.on(3):
            a3 = B.a(3)
            M = [(a, b) for a, b in P if (2 * a + b) % 5 == 0 and (2 * b - a) % 5 == 0]
            ax.plot([a for a, b in M], [b for a, b in M], 'o', ms=13, mfc='none', mec=INK, mew=1.2, alpha=a3)
    eq(fig, 0.05, 0.82, r'$L=\mathbb{Z}[i]$', B, 0, size=26)
    eq(fig, 0.05, 0.745, r'$\pi=2+i,\quad N(\pi)=5,\quad [L:\pi L]=5$', B, 1, size=22)
    eq(fig, 0.05, 0.665, r'$L^{\prime}=\dfrac{\pi}{\bar\pi}\,L,\qquad \dfrac{\pi}{\bar\pi}=\dfrac{3+4i}{5},\quad \left|\dfrac{\pi}{\bar\pi}\right|=1$', B, 2, size=21)
    eq(fig, 0.05, 0.575, r'$L\cap L^{\prime}=\pi L,\qquad [L:\pi L]=[L^{\prime}:\pi L]=5$', B, 3, size=22, color=GOLD)
    if B.on(3):
        nL, nLp, nboth, npi, same = gauss_count()
        fig.text(0.05, 0.515, f'count in a disc of radius 30:  |L| = {nL},  |L′| = {nLp},  |L ∩ L′| = {nboth},  = πL: {same}', fontsize=13,
                 color=DIM, alpha=B.a(3), va='center')
    note(fig, 0.05, 0.455, 'legs 5 and ∞, degree balanced, a Frobenius equation:', B, 4, size=15, color=INK)
    note(fig, 0.05, 0.42, 'the shtuka over ℚ   (ranks 2, 4, 8: no hypothesis)', B, 4, size=15, color=GOLD)
    if B.on(5) and not B.on(6):
        a5 = B.a(5)
        fig.text(0.05, 0.37, r'step at $p$ = a Lorentz boost of rapidity $\log p$ in one added plane', fontsize=16, color=INK, alpha=a5, va='center')
        fig.text(0.05, 0.325, r'$E_8\oplus E_8\ \not\cong\ D_{16}^+$ at rank 16,   one lattice at rank 18', fontsize=17, color=GOLD, alpha=a5, va='center')
        hx = fig.add_axes([0.06, 0.13, 0.36, 0.16])
        hx.set_facecolor(BG); hx.set_xlim(0, 6); hx.set_ylim(0, 2.2); hx.axis('off')
        xs = np.linspace(0.45, 6, 200)
        hx.plot(xs, 1 / xs, color=BLUE, lw=1.4, alpha=a5)
        p_ = 2.0
        v = B.p(5, 3.0)
        for x0 in (0.5, 0.8, 1.2):
            x1 = x0 * p_ ** v
            hx.plot([x1], [1 / x1], 'o', ms=7, color=GOLD, alpha=a5)
        hx.text(5.9, 0.35, r'$(x,y)\mapsto(px,\ y/p)$,  $xy$ fixed', color=INK, fontsize=12, ha='right', alpha=a5)
    if B.on(6):
        items = [(6, 'arithmetic', r'Frobenius roots $\alpha,\beta$;  Ramanujan $\lambda^2\leq 4q$'),
                 (6, 'gravity', r'the two horizons of Kerr, $M=\lambda/4$, $a=\sqrt{q}/2$'),
                 (6, 'spectral', r'Hecke waves on one table, $\mathrm{Re}\,s=\frac{1}{2}$'),
                 (7, 'gauge theory', r'Yang–Mills torus:  $\int_0^\infty t^{s-1}\,Z(t)\,dt=\Gamma(s)\,\zeta(2s)$'),
                 (7, 'topology', r'the ladder of singularities up to $E_8$')]
        for k, (bi, lab, s) in enumerate(items):
            if B.on(bi):
                a = B.a(bi, 0.6 + 0.9 * (k % 3 if bi == 6 else k - 3))
                y = 0.80 - 0.075 * k
                fig.text(0.47, y, lab, fontsize=16, color=GOLD, alpha=a, va='center')
                fig.text(0.585, y, s, fontsize=16, color=INK, alpha=a, va='center')
        if B.on(8):
            a8 = B.a(8, 1.0)
            fig.text(0.75, 0.30, 'one family of holes, one for each prime,\nexchanged by one flip,  measured by one rapidity,\n'
                     'glued into lattices whose changes\nbalance over every place', fontsize=19, color=GOLD, alpha=a8, ha='center',
                     va='center', linespacing=1.45)
    names = []
    if B.on(1) and not B.on(4):
        names = ['RH.GaussianShtuka.gaussShtukaInf']
    elif B.on(4) and not B.on(5):
        names = ['RH.AbsoluteShtuka.AbsShtuka', 'RH.HurwitzShtuka.doubling_run']
    elif B.on(5) and not B.on(6):
        names = ['RH.D16Rung.map_nbrIso', 'e8e8_d16_one_lattice']
    elif B.on(7) and not B.on(8):
        names = ['RH.YangMillsTheta.mellin_ymTorus']
    lean(fig, names)


# ---------------------------------------------------------------------------------------------------------------------
# Scene 9. What is open

S9 = [
    "What is not done yet.",
    "The Yang–Mills mass gap at weak coupling.",
    "Ramanujan's bound for the waves on the table.",
    "Lindenstrauss's theorem in Lean, where the next piece is the Hecke return count.",
    "The coupling has to run with the scale, which is where the two big targets meet.",
    "And the object above rank twenty-four.",
    "Every other claim in this video is a named theorem in the repository, checked by Lean, with nothing assumed beyond its three standard axioms.",
]


def scene9(fig, t, B):
    title(fig, '9 · What is open')
    items = ['the Yang–Mills mass gap at weak coupling', 'Ramanujan–Petersson for the waves on the table',
             'Lindenstrauss in Lean: next, the Hecke return count', 'the coupling has to run with the scale',
             'the object above rank 24']
    for k, s in enumerate(items):
        if B.on(k + 1):
            a = B.a(k + 1)
            fig.text(0.12, 0.76 - 0.085 * k, '○', fontsize=22, color=RED, alpha=a, va='center')
            fig.text(0.16, 0.76 - 0.085 * k, s, fontsize=22, color=INK, alpha=a, va='center')
    if B.on(6):
        a6 = B.a(6, 1.0)
        fig.text(0.5, 0.25, 'every other claim: a named theorem in the repository, checked by Lean', fontsize=20, color=GOLD, alpha=a6,
                 ha='center', va='center')
        fig.text(0.5, 0.195, 'axioms: propext, Classical.choice, Quot.sound', fontsize=15, color=DIM, alpha=a6, ha='center', va='center',
                 family='DejaVu Sans Mono')


SCENES = {1: ('scene1', S1), 2: ('scene2', S2), 3: ('scene3', S3), 4: ('scene4', S4), 5: ('scene5', S5),
          6: ('scene6', S6), 7: ('scene7', S7), 8: ('scene8', S8), 9: ('scene9', S9)}

if __name__ == '__main__':
    work = sys.argv[1]
    which = [int(x) for x in sys.argv[2:]] or sorted(SCENES)
    os.makedirs(work, exist_ok=True)
    outs = []
    for k in which:
        name, beats = SCENES[k]
        out, starts = render_scene('video2d', name, beats, work)
        outs.append(out)
    if len(outs) > 1:
        join(outs, f'{work}/explainer_' + '_'.join(map(str, which)) + '.mp4')
