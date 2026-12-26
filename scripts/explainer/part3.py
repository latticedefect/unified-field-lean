"""Part III of the animated cut: how they are connected (STORYBOARD_3B1B.md, Part III).

  /usr/local/bin/sage -python scripts/explainer/part3.py <workdir> [scene numbers 1-8]
"""
import cmath, itertools, math, os, sys
from functools import lru_cache
import numpy as np
import matplotlib.patches as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from anim import (BG, WHITE, GREY, DIM, BLUE, YELLOW, GREEN, RED, TEAL, GOLD, PURPLE, ease, ease_out, lerp, world, panel, txt,  # noqa: E402
                  partial, stagger, mix)
from part1 import heading  # noqa: E402

Q = 5.0
SQ = math.sqrt(Q)
EDGE = 2 * SQ
PHI = (1 + 5 ** 0.5) / 2


@lru_cache(maxsize=None)
def DATA():
    return dict(np.load(os.path.join(os.environ['EXPLAINER_WORK'], 'part3_data.npz')))


# =====================================================================================================================
# III.1  The object

S1 = [
    "Here is the object, on the simplest lattice there is.",
    "Take the square grid of Gaussian integers, and pick out the multiples of two plus i. They form a sparser grid, five times sparser.",
    "Now turn the original grid by exactly the right angle. The new grid passes through every point of the sparse one, and through nothing else of the old grid.",
    "We went down by a factor of five and came back up by a factor of five, at the prime five and nowhere else. The change balances.",
    "That's the object: a lattice changed at a single prime, balanced against infinity. Over function fields it's called a shtuka, the engine of the Langlands program there. The tree builds it over the ordinary rational numbers, in two, four and eight dimensions.",
    "And every change at a prime comes with a number.",
]


def in_piL(a, b):
    return (2 * a + b) % 5 == 0 and (2 * b - a) % 5 == 0


def scene1(fig, t, B):
    ax = world(fig)
    heading(ax, 'The object: a lattice changed at one prime', B.a(0, 0.8))
    cx, cy, s = 8.0, 4.3, 0.55
    pts = [(a, b) for a in range(-9, 10) for b in range(-6, 7)]
    a0 = B.a(0, 1.0)
    for a, b in pts:
        x, y = cx + s * a, cy + s * b
        if 0.5 < x < 15.5 and 0.6 < y < 7.9:
            ax.plot([x], [y], 'o', ms=5, color=GREY, alpha=a0)
    if B.on(1):
        a1 = B.a(1, 1.0)
        for a, b in pts:
            if in_piL(a, b):
                x, y = cx + s * a, cy + s * b
                if 0.5 < x < 15.5 and 0.6 < y < 7.9:
                    ax.plot([x], [y], 'o', ms=12, color=GOLD, alpha=a1)
        sq = [0, complex(2, 1), complex(1, 3), complex(-1, 2), 0]
        ax.plot([cx + s * z.real for z in sq], [cy + s * z.imag for z in sq], color=GOLD, lw=1.6, alpha=a1)
        txt(ax, cx + s * 0.6, cy + s * 1.55, '5', a1, size=13, color=GOLD, ha='center')
    if B.on(2):
        f = ease(B.p(2, 3.5))
        ang = f * math.atan2(4, 3)
        rot = complex(math.cos(ang), math.sin(ang))
        for a, b in pts:
            z = rot * complex(a, b)
            x, y = cx + s * z.real, cy + s * z.imag
            if 0.5 < x < 15.5 and 0.6 < y < 7.9:
                ax.plot([x], [y], 'o', ms=6, color=BLUE, alpha=0.9 * B.a(2))
        if f >= 1:
            for a, b in pts:
                if in_piL(a, b):
                    x, y = cx + s * a, cy + s * b
                    if 0.5 < x < 15.5 and 0.6 < y < 7.9:
                        ax.plot([x], [y], 'o', ms=17, mfc='none', mec=WHITE, mew=1.2, alpha=ease((B.u(2) - 3.5) / 1.0))
    if B.on(3):
        a3 = B.a(3, 1.0)
        ax.add_patch(mp.FancyBboxPatch((0.5, 5.2), 3.4, 2.2, boxstyle='round,pad=0.1', fc=BG, ec=GREY, alpha=a3, zorder=5))
        txt(ax, 2.2, 6.9, 'down: five times sparser', a3, size=14, color=GOLD, ha='center', zorder=6)
        txt(ax, 2.2, 6.3, 'up: five times denser', a3, size=14, color=BLUE, ha='center', zorder=6)
        txt(ax, 2.2, 5.6, 'balanced', a3, size=18, color=YELLOW, ha='center', zorder=6)
    if B.on(4):
        a4 = B.a(4, 1.0)
        ax.add_patch(mp.FancyBboxPatch((11.4, 5.0), 4.2, 2.6, boxstyle='round,pad=0.1', fc=BG, ec=GREY, alpha=a4, zorder=5))
        txt(ax, 13.5, 7.1, 'a shtuka over ℚ', a4, size=20, color=YELLOW, ha='center', zorder=6)
        txt(ax, 13.5, 6.45, 'legs: the prime and ∞', a4, size=14, color=WHITE, ha='center', zorder=6)
        txt(ax, 13.5, 5.85, 'dimensions 2, 4 and 8', a4, size=14, color=WHITE, ha='center', zorder=6)
        txt(ax, 13.5, 5.3, 'no assumptions', a4, size=14, color=GREY, ha='center', zorder=6)
    if B.on(5):
        txt(ax, 8, 0.4, '…and every change at a prime comes with a number', B.a(5, 1.0), size=18, color=WHITE, ha='center')


# =====================================================================================================================
# III.2  One quadratic per prime, and its edge

S2 = [
    "Each step at a prime carries a number, and that number sets up a little quadratic, one for each prime. Think of it as a dial.",
    "Whatever the setting, the two roots of the quadratic multiply to the prime. So as the dial turns, the pair slides along a curve where their product stays fixed.",
    "Turn far enough, and the two roots crash into each other.",
    "They can't pass each other on the real line, so they step off it, into the complex plane, as mirror images.",
    "A number times its mirror image is its length squared. The product is still the prime, so both roots now have the same length. They're trapped on a circle.",
    "Measure sizes as powers of the prime. Swapping the roots reflects that power around one half, and the circle sits exactly at the mirror. That edge is Ramanujan's bound.",
]


def roots(lam, q=Q):
    d = lam * lam - 4 * q
    if d <= 0:
        return complex(lam / 2, math.sqrt(-d) / 2), complex(lam / 2, -math.sqrt(-d) / 2)
    return complex(lam / 2 + math.sqrt(d) / 2, 0), complex(lam / 2 - math.sqrt(d) / 2, 0)


def lam_dial(B):
    if not B.on(1):
        return 9.0
    if not B.on(2):
        return lerp(9.0, 6.2, ease(B.p(1, 4.0)))
    if not B.on(3):
        return lerp(6.2, EDGE, ease(B.p(2, 2.5)))
    if not B.on(4):
        return lerp(EDGE, 2.0, ease(B.p(3, 3.0)))
    return 2.0 - 3.2 * math.sin(math.pi * min(1.0, B.span(4)))


def scene2(fig, t, B):
    ax = world(fig)
    heading(ax, 'One quadratic per prime, and its edge', B.a(0, 0.8))
    lam = lam_dial(B)
    al, be = roots(lam)
    # the dial
    a0 = B.a(0, 1.0)
    dx, dy = 1.6, 6.2
    ax.add_patch(mp.Circle((dx, dy), 0.75, fc='#161b26', ec=GREY, lw=2, alpha=a0))
    ang = math.pi / 2 - (lam + 9) / 18 * 1.6 * math.pi
    ax.plot([dx, dx + 0.6 * math.cos(ang)], [dy, dy + 0.6 * math.sin(ang)], color=YELLOW, lw=3, alpha=a0)
    txt(ax, dx, dy - 1.1, 'the dial', a0, size=14, color=GREY, ha='center')
    txt(ax, dx, dy + 1.05, r'$x^2-\lambda x+5$', a0, size=16, color=WHITE, ha='center')
    if not B.on(3):
        # the plane of root pairs, with the curve where the product stays five
        pa = panel(fig, (0.30, 0.13, 0.42, 0.72), (0, 9), (0, 9), equal=True)
        pa.set_xticks([])
        pa.set_yticks([])
        pa.set_xlabel('one root', color=GREY, fontsize=13)
        pa.set_ylabel('the other root', color=GREY, fontsize=13)
        a1 = B.a(1, 1.0)
        xs = np.linspace(0.56, 9, 300)
        pa.plot(xs, Q / xs, color=TEAL, lw=2, alpha=a1)
        pa.plot([0, 9], [0, 9], color=DIM, lw=1, ls=':', alpha=a1)
        pa.text(8.8, Q / 8.8 + 0.3, 'product = 5', color=TEAL, fontsize=13, ha='right', alpha=a1)
        if al.imag == 0:
            pa.plot([al.real], [be.real], 'o', ms=12, color=YELLOW, alpha=B.a(0, 1.0))
            pa.plot([be.real], [al.real], 'o', ms=8, color=YELLOW, alpha=0.4 * B.a(0, 1.0))
        if B.on(2) and abs(al.imag) < 1e-9 and abs(al.real - be.real) < 0.05:
            pa.text(SQ + 0.3, SQ - 0.6, 'they collide', color=RED, fontsize=14)
    else:
        # the complex plane unfolds upward
        unfold = ease(B.p(3, 1.5))
        pa = panel(fig, (0.30, 0.13, 0.42, 0.72), (-3.6, 3.6), (-3.6 * max(unfold, 0.02), 3.6 * max(unfold, 0.02)))
        pa.set_aspect('auto')
        pa.axhline(0, color=GREY, lw=1)
        pa.axvline(0, color=GREY, lw=0.6)
        pa.set_xticks([])
        pa.set_yticks([])
        pa.text(3.5, 0.15 * max(unfold, 0.05), 'real', color=GREY, fontsize=12, ha='right')
        if unfold > 0.3:
            pa.text(0.1, 3.3 * unfold, 'imaginary', color=GREY, fontsize=12, alpha=unfold)
        if B.on(4):
            th = np.linspace(0, 2 * math.pi, 200)
            pa.plot(SQ * np.cos(th), SQ * np.sin(th), color=YELLOW, lw=1.8, alpha=B.a(4, 1.0))
            pa.annotate('', (al.real, al.imag), (0, 0), arrowprops=dict(arrowstyle='->', color=GOLD, lw=2))
            pa.annotate('', (be.real, be.imag), (0, 0), arrowprops=dict(arrowstyle='->', color=GOLD, lw=2))
            pa.text(-3.4, 3.2, 'length × length = 5', color=GOLD, fontsize=13)
        for z, lab in ((al, 'root'), (be, 'mirror')):
            pa.plot([z.real], [z.imag], 'o', ms=12, color=YELLOW, mec=WHITE, mew=0.8)
    # the exponent ruler
    if B.on(5):
        a5 = B.a(5, 1.0)
        x0, x1, y = 11.6, 15.4, 3.6
        ax.plot([x0, x1], [y, y], color=WHITE, lw=2, alpha=a5)
        for v, lab in ((0, '0'), (0.5, '½'), (1, '1')):
            xx = lerp(x0, x1, v)
            ax.plot([xx, xx], [y - 0.12, y + 0.12], color=WHITE, lw=2, alpha=a5)
            txt(ax, xx, y - 0.45, lab, a5, size=16 if lab == '½' else 13, color=YELLOW if lab == '½' else GREY, ha='center')
        # the roots' exponents as the dial runs from far to the edge, in a loop
        u = (B.u(5) % 4.0) / 4.0
        lam5 = lerp(7.5, EDGE, ease(min(1, u * 1.4)))
        a5r, b5r = roots(lam5)
        sa = math.log(abs(a5r)) / math.log(Q)
        sb = math.log(abs(b5r)) / math.log(Q)
        for sv in (sa, sb):
            ax.plot([lerp(x0, x1, sv)], [y + 0.35], 'v', ms=11, color=GOLD, alpha=a5)
        ax.plot([lerp(x0, x1, 0.5)] * 2, [y - 0.1, y + 1.2], color=YELLOW, lw=1.2, ls=':', alpha=a5)
        txt(ax, (x0 + x1) / 2, y + 1.55, 'swap = reflect around ½', a5, size=14, color=WHITE, ha='center')
        txt(ax, (x0 + x1) / 2, 2.2, "the circle is at ½:", a5, size=15, color=YELLOW, ha='center')
        txt(ax, (x0 + x1) / 2, 1.7, "Ramanujan's bound", a5, size=17, color=YELLOW, ha='center')
    if B.on(1):
        txt(ax, 13.5, 7.3 if not B.on(5) else 7.6, f'dial at {lam:+.2f}', B.a(1, 1.0), size=13, color=GREY, ha='center',
            family='DejaVu Sans Mono')


# =====================================================================================================================
# III.3  The quadratic is a black hole

S3 = [
    "This quadratic isn't only number theory. Squeeze its graph sideways, and it becomes the formula for the horizons of a spinning black hole.",
    "The dial sets the hole's mass, and the prime sets its spin. Its two horizons, the outer one and the inner one, are exactly the two roots, cut in half.",
    "When the hole has two real horizons, all of black-hole thermodynamics comes along: two temperatures, an entropy equal to a quarter of its area, and the first law.",
    "Now turn the dial toward the edge. The horizons close in, and the hole gets colder. Right at Ramanujan's edge they meet: the extremal black hole, spinning as fast as a black hole can, at zero temperature.",
    "Push past it, and the horizons are gone. That's exactly where the roots moved onto the circle.",
    "Even each zero of the zeta function has a place here. It's the horizon of a black hole spun past its limit, by exactly the height of the zero.",
    "And black holes in higher dimensions, which spin in several planes at once, are built from the plaquettes of Yang–Mills theory. Read each spinning plane at the horizon as one plaquette. The temperature and the area come out of the plaquettes, and gluing on one more plaquette adds two dimensions.",
]


def lam_hole(B):
    if not B.on(3):
        return 6.0
    if not B.on(4):
        return lerp(6.0, EDGE, ease(B.p(3, 0.7 * (B.ends[3] - B.starts[3]))))
    return lerp(EDGE, 3.4, ease(B.p(4, 3.0)))


def scene3(fig, t, B):
    ax = world(fig)
    heading(ax, 'First glimpse: a spinning black hole', B.a(0, 0.8))
    lam = lam_hole(B)
    M, a = lam / 4, SQ / 2
    if not B.on(5):
        sq = ease(B.p(0, 3.0))
        pa = panel(fig, (0.06, 0.16, 0.40, 0.66), (0, 6.2), (-2.5, 5))
        pa.set_yticks([])
        pa.axhline(0, color=GREY, lw=1)
        r = np.linspace(0, 6.2, 400)
        # the quadratic in x, squeezed by two into Kerr's function of r
        xs = r * lerp(1.0, 2.0, sq)
        val = (xs ** 2 - lam * xs + Q) / lerp(1.0, 4.0, sq)
        pa.plot(r, val, color=YELLOW if sq < 1 else GOLD, lw=2.4)
        pa.set_xlabel('x' if sq < 0.5 else 'distance from the centre', color=GREY, fontsize=13)
        disc = M * M - a * a
        if B.on(1) and disc > 1e-9:
            for rr in (M + math.sqrt(disc), M - math.sqrt(disc)):
                pa.plot([rr], [0], 'o', ms=10, color=WHITE)
        pa.text(6.0, 4.5, 'the quadratic' if sq < 0.5 else "Kerr's horizon function", color=GOLD, fontsize=14, ha='right')
        # the hole
        hx = fig.add_axes((0.52, 0.16, 0.30, 0.66))
        hx.set_facecolor(BG)
        hx.set_xlim(-3.2, 3.2)
        hx.set_ylim(-3.6, 3.6)
        hx.set_aspect('equal')
        hx.axis('off')
        if B.on(1):
            a1 = B.a(1, 1.0)
            th = np.linspace(0, 2 * math.pi, 300)
            # ergoregion: an oblate surface out to 2M at the equator
            hx.fill(2 * M * 1.05 * np.cos(th), (M + math.sqrt(max(M * M - a * a, 0)) + 0.25) * np.sin(th), color='#2a1f3a', alpha=0.6 * a1)
            if disc > 1e-9:
                rp, rm = M + math.sqrt(disc), M - math.sqrt(disc)
                hx.fill(rp * np.cos(th), rp * np.sin(th), color='#05060a', alpha=a1)
                hx.plot(rp * np.cos(th), rp * np.sin(th), color=GOLD, lw=2.4, alpha=a1)
                hx.plot(rm * np.cos(th), rm * np.sin(th), color=BLUE, lw=2.0, alpha=a1)
                hx.text(rp * 0.72, rp * 0.78, 'outer', color=GOLD, fontsize=12, alpha=a1)
                hx.text(rm * 0.6, -rm * 0.2, 'inner', color=BLUE, fontsize=11, alpha=a1)
            elif disc > -1e-9:
                hx.plot(a * np.cos(th), a * np.sin(th), color=GOLD, lw=3, alpha=a1)
                hx.text(0, -3.2, 'extremal: zero temperature', color=YELLOW, fontsize=13, ha='center', alpha=a1)
            else:
                hx.plot([0], [0], 'o', ms=6, color=RED, alpha=a1)
                hx.plot(a * np.cos(th), a * np.sin(th), color=DIM, lw=1, ls='--', alpha=a1)
                hx.text(0, -3.2, 'no horizon left', color=RED, fontsize=13, ha='center', alpha=a1)
            # the swirl
            for k in range(6):
                ph = t * 0.8 + k * math.pi / 3
                rr = 2.6
                hx.plot([rr * math.cos(ph)], [0.5 * rr * math.sin(ph)], 'o', ms=3, color=WHITE, alpha=0.4 * a1)
        # the thermometer
        if B.on(2):
            a2 = B.a(2, 1.0)
            disc = M * M - a * a
            T = (math.sqrt(max(disc, 0)) / (2 * math.pi * (2 * M * (M + math.sqrt(max(disc, 0)))))) if disc > 0 else 0.0
            T0 = math.sqrt(M * M - a * a) / (2 * math.pi * 2 * M * (M + math.sqrt(M * M - a * a))) if False else 0.06
            lvl = min(1.0, T / 0.06)
            ax.add_patch(mp.FancyBboxPatch((14.2, 2.2), 0.5, 4.0, boxstyle='round,pad=0.05', fc='none', ec=GREY, lw=1.5, alpha=a2))
            ax.add_patch(mp.Rectangle((14.25, 2.25), 0.4, 3.9 * lvl, color=RED, alpha=a2))
            txt(ax, 14.45, 1.7, 'temperature', a2, size=12, color=GREY, ha='center')
            items = ['two temperatures', 'entropy = area / 4', 'the first law']
            for k, s in enumerate(items):
                if not B.on(3):
                    txt(ax, 13.6, 7.6 - 0.5 * k, s, stagger(B.p(2, 4.0), k, 3, 0.6), size=14, color=WHITE, ha='right')
        if B.on(4):
            ins = fig.add_axes((0.84, 0.66, 0.14, 0.24))
            ins.set_facecolor(BG)
            ins.set_xlim(-3, 3)
            ins.set_ylim(-3, 3)
            ins.set_aspect('equal')
            ins.axis('off')
            th = np.linspace(0, 2 * math.pi, 100)
            ins.plot(SQ * np.cos(th), SQ * np.sin(th), color=YELLOW, lw=1.2)
            r1, r2 = roots(lam)
            for z in (r1, r2):
                ins.plot([z.real], [z.imag], 'o', ms=6, color=YELLOW)
            ins.set_title('the roots', color=GREY, fontsize=11)
    if B.on(5) and not B.on(6):
        a5 = B.a(5, 1.0)
        # a zero on the critical line as the horizon of a hole of mass one half spun past its limit
        pa = panel(fig, (0.08, 0.16, 0.36, 0.66), (0, 1), (0, 40))
        pa.set_xticks([0, 0.5, 1])
        pa.set_xticklabels(['0', '½', '1'])
        pa.axvline(0.5, color=YELLOW, lw=2)
        for g in (14.13, 21.02, 25.01, 30.42, 32.94, 37.59):
            pa.plot([0.5], [g], 'o', ms=6, color=WHITE)
        pa.plot([0.5], [14.13], 'o', ms=14, mfc='none', mec=GOLD, mew=2)
        pa.set_title('zeros of zeta', color=GREY, fontsize=13)
        hx = fig.add_axes((0.52, 0.16, 0.40, 0.66))
        hx.set_facecolor(BG)
        hx.set_xlim(-4, 4)
        hx.set_ylim(-3.2, 3.2)
        hx.set_aspect('equal')
        hx.axis('off')
        th = np.linspace(0, 2 * math.pi, 200)
        hx.plot(0.5 * np.cos(th), 0.5 * np.sin(th), color=DIM, ls='--', lw=1)
        hx.plot([0], [0], 'o', ms=7, color=RED)
        for k in range(16):
            ph = t * 2.5 + k * math.pi / 8
            hx.plot([1.6 * math.cos(ph)], [1.6 * math.sin(ph) * 0.4], 'o', ms=3, color=GOLD, alpha=0.7)
        hx.text(0, -2.4, 'mass one half, spun past its limit by the height of the zero', color=WHITE, fontsize=13, ha='center', alpha=a5)
        hx.text(0, 2.5, 'no horizon: an over-spun hole', color=RED, fontsize=13, ha='center', alpha=a5)
    if B.on(6):
        a6 = B.a(6, 1.0)
        # Myers–Perry: planes of rotation read as plaquettes glued along one link
        L = B.ends[6] - B.starts[6]
        nplanes = 1 + min(3, int(4 * B.u(6) / (0.8 * L)))
        cx, cy = 6.0, 4.3
        ax.plot([cx, cx], [cy - 1.6, cy + 1.6], color=WHITE, lw=3, alpha=a6)
        txt(ax, cx, cy - 2.0, 'the shared link', a6, size=13, color=GREY, ha='center')
        cols = [GOLD, TEAL, PURPLE, RED]
        for k in range(nplanes):
            ang = -0.5 + k * 0.85
            dxp, dyp = 2.6 * math.cos(ang), 0.9 * math.sin(ang)
            fk = ease((B.u(6) - k * 0.8 * L / 4) / 0.8)
            poly = [(cx, cy - 1.6), (cx + dxp * fk, cy - 1.6 + dyp * fk), (cx + dxp * fk, cy + 1.6 + dyp * fk), (cx, cy + 1.6)]
            ax.add_patch(mp.Polygon(poly, closed=True, color=cols[k], alpha=0.35 * a6, ec=cols[k], lw=2))
            # its spin
            mx, my = cx + 0.55 * dxp * fk, cy + 0.55 * dyp * fk
            ph = t * 2 + k
            ax.annotate('', (mx + 0.35 * math.cos(ph + 0.8), my + 0.35 * math.sin(ph + 0.8)), (mx + 0.35 * math.cos(ph), my + 0.35 * math.sin(ph)),
                        arrowprops=dict(arrowstyle='->', color=WHITE, lw=1.2, alpha=a6 * fk))
        txt(ax, 11.8, 6.0, f'{nplanes} plane{"s" if nplanes > 1 else ""} of spin', a6, size=20, color=WHITE, ha='center')
        txt(ax, 11.8, 5.2, f'{2 * nplanes + 2} dimensions', a6, size=24, color=YELLOW, ha='center')
        txt(ax, 11.8, 3.9, 'each plane: one plaquette', a6, size=15, color=GREY, ha='center')
        txt(ax, 11.8, 3.4, 'temperature and area from the plaquettes', a6, size=15, color=GREY, ha='center')
        txt(ax, 11.8, 2.6, 'one more plaquette: two more dimensions', a6, size=15, color=GOLD, ha='center')


# =====================================================================================================================
# III.4  The horizons live on a modular curve

S4 = [
    "Put each horizon on the upper half of the complex plane: one high up, one low down.",
    "Now apply the modular flip. The whole plane swirls around one point, until the outside is inside, and the two horizons trade places.",
    "And the two horizons aren't just two points. Each one is the shape of a torus, a doughnut, and the two doughnuts are exactly the same shape. The hole's two horizons are one point of a famous space: the modular curve.",
    "For the hole of the prime itself, the inner horizon sits exactly at the fixed point of a second flip, named after Fricke.",
    "Spin the hole past its limit, and the horizons slide onto the unit circle.",
    "Now keep flipping and shifting. One curved triangle copies itself across the whole plane.",
    "Fold the copies back up and glue the edges, and the plane rolls into a surface: the modular curve itself. For a family of K3 surfaces in the tree, the right group has ninety-six tiles, and they roll up into a surface with three handles.",
]


def mobius(M, z):
    a, b, c, d = M
    return (a * z + b) / (c * z + d)


def rot_i(theta):
    return (math.cos(theta), -math.sin(theta), math.sin(theta), math.cos(theta))


def horizon_pts(lam):
    M, a = lam / 4, SQ / 2
    d = M * M - a * a
    if d >= 0:
        return complex(0, (M + math.sqrt(d)) / a), complex(0, (M - math.sqrt(d)) / a)
    s = math.sqrt(-d)
    return complex(-s / a, M / a), complex(s / a, M / a)


@lru_cache(maxsize=None)
def fund_domain(ytop=4.0, n=60):
    th = np.linspace(math.pi / 3, 2 * math.pi / 3, n)
    arc = np.exp(1j * th)[::-1]          # from rho + 1 ... no: from e^{i pi/3} to e^{2 i pi/3}
    pts = [complex(0.5, ytop)] + list(np.exp(1j * th)) + [complex(-0.5, ytop)]
    return np.array(pts)


@lru_cache(maxsize=None)
def tessellation(depth=9):
    """Images of the fundamental domain under words in S, T, T^-1, with their word length."""
    S = (0, -1, 1, 0)
    T = (1, 1, 0, 1)
    Ti = (1, -1, 0, 1)
    mul = lambda A, B_: (A[0] * B_[0] + A[1] * B_[2], A[0] * B_[1] + A[1] * B_[3], A[2] * B_[0] + A[3] * B_[2], A[2] * B_[1] + A[3] * B_[3])
    seen = {}
    frontier = [((1, 0, 0, 1), 0)]
    key = lambda M: tuple(np.sign(M[0] or M[2] or 1) * np.array(M))
    seen[key((1, 0, 0, 1))] = 0
    out = [((1, 0, 0, 1), 0)]
    while frontier:
        nxt = []
        for M, d in frontier:
            if d >= depth:
                continue
            for g in (S, T, Ti):
                N = mul(M, g)
                k = key(N)
                if k in seen:
                    continue
                F = fund_domain(ytop=2.6)
                img = np.array([mobius(N, z) for z in F])
                if np.min(img.real) > 3.8 or np.max(img.real) < -3.8 or np.max(img.imag) < 0.05:
                    continue
                seen[k] = d + 1
                out.append((N, d + 1))
                nxt.append((N, d + 1))
        frontier = nxt
    tiles = []
    F = fund_domain(ytop=2.6)
    for M, d in out:
        img = np.array([mobius(M, z) for z in F])
        tiles.append((img, d, (np.sign(M[0] * M[3] - M[1] * M[2]))))
    return tiles


def genus3(ax, cx, cy, w, h, a, t):
    """A surface with three handles, drawn with its three holes."""
    th = np.linspace(0, 2 * math.pi, 300)
    X = cx + w * np.cos(th)
    Y = cy + h * np.sin(th) * (1 + 0.25 * np.cos(3 * th))
    ax.fill(X, Y, color='#22314a', alpha=a)
    ax.plot(X, Y, color=TEAL, lw=2, alpha=a)
    for k in range(3):
        hx = cx + (k - 1) * w * 0.55
        hw, hh = w * 0.16, h * 0.28
        s = np.linspace(-1, 1, 60)
        ax.plot(hx + hw * s, cy + hh * 0.35 * (s ** 2 - 1) * -1 - 0.02, color=TEAL, lw=1.6, alpha=a)
        ax.plot(hx + hw * 0.8 * s, cy - hh * 0.25 * (s ** 2 - 1) * -1 + 0.08, color=TEAL, lw=1.6, alpha=a)


def scene4(fig, t, B):
    ax = world(fig)
    heading(ax, 'Second glimpse: a modular curve', B.a(0, 0.8))
    if not B.on(5):
        pa = fig.add_axes((0.30, 0.12, 0.66, 0.74))
        pa.set_facecolor(BG)
        pa.set_xlim(-3.0, 3.0)
        pa.set_ylim(-0.05, 3.0)
        pa.set_aspect('equal')
        pa.axis('off')
        pa.axhline(0, color=GREY, lw=1)
        theta = math.pi / 2 * ease(B.p(1, 4.0)) if B.on(1) else 0.0
        if B.on(2):
            theta = math.pi / 2 + math.pi / 2 * ease(B.p(2, 2.5))
        Mth = rot_i(theta)
        # the grid, carried by the swirl
        gcol = '#24304a'
        for x0 in np.arange(-3, 3.01, 0.5):
            ys = np.linspace(0.02, 3.2, 120)
            z = mobius(Mth, x0 + 1j * ys) if theta else x0 + 1j * ys
            pa.plot(z.real, z.imag, color=gcol, lw=1)
        for y0 in (0.25, 0.5, 1.0, 1.5, 2.0, 2.5):
            xs = np.linspace(-6, 6, 300)
            z = mobius(Mth, xs + 1j * y0) if theta else xs + 1j * y0
            pa.plot(z.real, z.imag, color=gcol, lw=1)
        th = np.linspace(0, math.pi, 200)
        pa.plot(np.cos(th), np.sin(th), color=YELLOW, lw=1.5, alpha=0.8)
        lam = 6.0 if not B.on(4) else lerp(6.0, 1.4, ease(B.p(4, 4.0)))
        zp, zm = horizon_pts(lam)
        if theta:
            zp, zm = mobius(Mth, zp), mobius(Mth, zm)
        for z, col, lab in ((zp, GOLD, 'outer horizon'), (zm, BLUE, 'inner horizon')):
            pa.plot([z.real], [z.imag], 'o', ms=12, color=col, mec=WHITE, mew=0.8, alpha=B.a(0, 1.0))
            pa.text(z.real + 0.12, z.imag + 0.05, lab, color=col, fontsize=13, alpha=B.a(0, 1.0))
        pa.plot([0], [1], 'x', ms=9, color=WHITE, alpha=B.a(1))
        if B.on(3) and not B.on(4):
            a3 = B.a(3, 1.0)
            pa.plot([0], [1 / SQ], 'o', ms=24, mfc='none', mec=GOLD, mew=2, alpha=a3)
            pa.text(-0.15, 1 / SQ, "Fricke's flip fixes it", color=GOLD, fontsize=13, ha='right', alpha=a3)
        if B.on(4):
            pa.text(2.9, 2.75, 'past the limit: on the circle', color=YELLOW, fontsize=14, ha='right', alpha=B.a(4, 1.0))
        if B.on(2) and not B.on(3):
            # two tori, one per horizon: lattices spanned by 1 and the point; the same shape
            a2 = B.a(2, 1.0)
            for k, (tau, col) in enumerate(((complex(0, SQ), GOLD), (complex(0, 1 / SQ), BLUE))):
                x0, y0 = 0.8 + 2.8 * 0, 0
            tx = fig.add_axes((0.03, 0.18, 0.24, 0.62))
            tx.set_facecolor(BG)
            tx.set_xlim(-1.3, 1.3)
            tx.set_ylim(-2.2, 2.6)
            tx.set_aspect('equal')
            tx.axis('off')
            v = ease((B.u(2) - 4.0) / 3.0)
            for k, (w1, w2, col, yo) in enumerate(((1, SQ, GOLD, 0.6), (1, 1 / SQ, BLUE, -1.6))):
                if k == 1:
                    # rescale by root five and turn a quarter: it becomes the first one
                    s_ = lerp(1.0, SQ, v)
                    ang = lerp(0, math.pi / 2, v)
                    corners = [complex(0, 0), complex(w1, 0), complex(w1, w2), complex(0, w2)]
                    corners = [s_ * c * complex(math.cos(ang), math.sin(ang)) for c in corners]
                    corners = [c - (corners[2]) / 2 for c in corners]
                    xs = [c.real for c in corners] + [corners[0].real]
                    ys = [c.imag + yo for c in corners] + [corners[0].imag + yo]
                else:
                    xs = [-0.5, 0.5, 0.5, -0.5, -0.5]
                    ys = [yo - w2 / 2 + 0.8, yo - w2 / 2 + 0.8, yo + w2 / 2 + 0.8, yo + w2 / 2 + 0.8, yo - w2 / 2 + 0.8]
                    ys = [y_ * 0.55 for y_ in ys]
                tx.fill(xs, ys, color=col, alpha=0.3 * a2)
                tx.plot(xs, ys, color=col, lw=2, alpha=a2)
            tx.text(0, -2.1, 'the same shape', color=YELLOW, fontsize=13, ha='center', alpha=a2 * v)
    if B.on(5):
        a5 = B.a(5, 1.0)
        roll = ease(B.p(6, 3.0)) if B.on(6) else 0.0
        pa = fig.add_axes((0.04, 0.10, 0.92, 0.76))
        pa.set_facecolor(BG)
        pa.set_xlim(-3.6, 3.6)
        pa.set_ylim(-0.05, 2.6)
        pa.set_aspect('equal')
        pa.axis('off')
        pa.axhline(0, color=GREY, lw=1)
        tiles = tessellation()
        grow = 9 * ease(B.p(5, 6.0))
        for img, d, sgn in tiles:
            if d > grow:
                continue
            al_ = min(1.0, grow - d + 0.01) * a5 * (1 - 0.85 * roll)
            col = TEAL if (d % 2 == 0) else PURPLE
            pa.fill(img.real, img.imag, color=col, alpha=0.18 * al_, lw=0)
            pa.plot(img.real, img.imag, color=col, lw=0.7, alpha=0.8 * al_)
        F = fund_domain(ytop=2.6)
        pa.fill(F.real, F.imag, color=GOLD, alpha=0.35 * a5)
        pa.plot(F.real, F.imag, color=GOLD, lw=2, alpha=a5)
        if roll > 0:
            pa.annotate('', (0.48, 1.8), (-0.48, 1.8), arrowprops=dict(arrowstyle='<->', color=WHITE, lw=1.5, alpha=roll))
            pa.text(0, 1.95, 'glue', color=WHITE, fontsize=12, ha='center', alpha=roll)
            # the rolled-up surfaces
            sx = fig.add_axes((0.62, 0.18, 0.34, 0.6))
            sx.set_facecolor(BG)
            sx.set_xlim(-2, 2)
            sx.set_ylim(-2, 2.4)
            sx.set_aspect('equal')
            sx.axis('off')
            th = np.linspace(0, 2 * math.pi, 200)
            r = 0.9 + 0.0 * th
            X, Y = r * np.cos(th), r * np.sin(th)
            spike = np.exp(-((th - math.pi / 2) / 0.12) ** 2) * 0.9
            sx.fill((r + spike) * np.cos(th) - 1.0, (r + spike) * np.sin(th) + 1.0, color='#22314a', alpha=roll)
            sx.plot((r + spike) * np.cos(th) - 1.0, (r + spike) * np.sin(th) + 1.0, color=GOLD, lw=2, alpha=roll)
            sx.text(-1.0, -0.25, 'a sphere with a cusp', color=GOLD, fontsize=12, ha='center', alpha=roll)
            k3 = ease((B.u(6) - 5.0) / 2.0)
            genus3(sx, 0.6, -1.2, 1.3, 0.6, k3, t)
            sx.text(0.6, -2.0, 'the K3 family: three handles', color=TEAL, fontsize=12, ha='center', alpha=k3)


# =====================================================================================================================
# III.5  The early universe plays billiards, and the primes are a gas

S5 = [
    "Cut one tile in half, and you have a billiard table. A ball on it bounces forever.",
    "Unfold the bounces into the neighbouring tiles, and its path straightens into one smooth arc.",
    "That table isn't a toy. Follow Einstein's equations for a universe that stretches differently in different directions back toward its Big Bang, and the shape of that universe moves exactly like this ball.",
    "Neil Turok and Latham Boyle picture the Big Bang as a mirror between two sheets of the universe. Swapping the sheets is the very same flip that swaps the horizons, and the roots.",
    "Now make the ball quantum. It becomes a wave, and the table plays notes. Here's the lowest one. Since the table tiles the plane, so does the wave.",
    "Every note sits on the line of one half. And from any point there are special neighbours, one more than the prime. Averaging the wave over them gives a dial setting. So every note hands us a quadratic, and a black hole, for every prime.",
    "Ramanujan's conjecture says every one of those dials lands inside the edge. For these waves, that's still open.",
    "Sean Hartnoll and Ming Yang saw that the quantum version of this billiard, near the end of time, turns the primes into a gas: each prime an energy level, with charged particles. In that gas, Ramanujan's edge is where the chemical potential turns imaginary, and the pole of the zeta function is a condensation, all the light piling into one state.",
]


@lru_cache(maxsize=None)
def geodesic(reflect, nsteps=9000, h=0.004, z0=(0.31, 1.33), th0=-0.93):
    def f(s):
        x, y, th = s
        return np.array([y * math.cos(th), y * math.sin(th), -math.cos(th)])
    s = np.array([z0[0], z0[1], th0])
    pts = [(s[0], s[1])]
    for _ in range(nsteps):
        k1 = f(s); k2 = f(s + h / 2 * k1); k3 = f(s + h / 2 * k2); k4 = f(s + h * k3)
        s = s + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        if reflect:
            x, y, th = s
            if x < 0:
                s = np.array([-x, y, math.pi - th])
            elif x > 0.5:
                s = np.array([1 - x, y, math.pi - th])
            elif x * x + y * y < 1:
                r2 = x * x + y * y
                s = np.array([x / r2, y / r2, 2 * math.atan2(y, x) + math.pi - th])
        pts.append((s[0], s[1]))
        if not reflect and (abs(s[0]) > 3.2 or s[1] < 0.03):
            break
    return np.array(pts)


def table_outline(ax, a, top=2.4, col=GOLD):
    th = np.linspace(math.pi / 3, math.pi / 2, 60)
    ax.plot(np.cos(th), np.sin(th), color=col, lw=2, alpha=a)
    ax.plot([0, 0], [1, top], color=col, lw=2, alpha=a)
    ax.plot([0.5, 0.5], [math.sqrt(3) / 2, top], color=col, lw=2, alpha=a)


def scene5(fig, t, B):
    ax = world(fig)
    heading(ax, 'Third glimpse: a billiard at the Big Bang, and a gas of primes', B.a(0, 0.8))
    if not B.on(3):
        pa = fig.add_axes((0.04, 0.10, 0.58, 0.76))
        pa.set_facecolor(BG)
        pa.set_xlim(-2.2, 2.2)
        pa.set_ylim(0.0, 2.5)
        pa.set_aspect('equal')
        pa.axis('off')
        if B.on(1):
            for img, d, sgn in tessellation():
                pa.plot(img.real, img.imag, color='#26324a', lw=0.7, alpha=B.a(1, 1.0))
        table_outline(pa, B.a(0, 1.0))
        P = geodesic(True)
        k = int(len(P) * ease(B.p(0, 0.95 * (B.ends[0] - B.starts[0])))) if not B.on(1) else len(P) // 3
        pa.plot(P[:max(k, 2), 0], P[:max(k, 2), 1], color=WHITE, lw=0.9, alpha=0.8 * (1 - (B.a(1) * 0.6)))
        if not B.on(1):
            pa.plot([P[max(k - 1, 0), 0]], [P[max(k - 1, 0), 1]], 'o', ms=8, color=GOLD)
        if B.on(1):
            U = geodesic(False)
            X, Y = partial(U[:, 0], U[:, 1], ease(B.p(1, 4.0)))
            pa.plot(X, Y, color=YELLOW, lw=2.2)
            pa.text(-2.1, 2.3, 'unfolded: one smooth arc', color=YELLOW, fontsize=14, alpha=B.a(1))
        if B.on(2):
            a2 = B.a(2, 1.0)
            txt(ax, 12.6, 6.6, "Einstein's equations,", a2, size=17, color=WHITE, ha='center')
            txt(ax, 12.6, 6.0, 'run back toward the Big Bang:', a2, size=17, color=WHITE, ha='center')
            txt(ax, 12.6, 5.2, 'the shape of space is this ball', a2, size=17, color=YELLOW, ha='center')
            # three stretching directions
            for k, c in enumerate((RED, GREEN, BLUE)):
                ph = t * (1.0 + 0.3 * k) + k * 2.1
                L_ = 0.9 + 0.6 * math.sin(ph)
                ang = math.pi / 2 + k * 2 * math.pi / 3
                ax.plot([12.6, 12.6 + L_ * math.cos(ang)], [3.0, 3.0 + L_ * math.sin(ang)], color=c, lw=4, alpha=a2, solid_capstyle='round')
    if B.on(3) and not B.on(4):
        a3 = B.a(3, 1.0)
        # two sheets mirrored at the Big Bang, and three swaps that are one flip
        s = np.linspace(-1, 1, 100)
        for sg, col in ((1, BLUE), (-1, PURPLE)):
            ax.fill_between(3.5 + 2.6 * s, 4.4 + sg * (0.2 + 1.6 * s ** 2) - 0.08, 4.4 + sg * (0.2 + 1.6 * s ** 2) + 0.08, color=col, alpha=a3)
        ax.plot([0.8, 6.2], [4.4, 4.4], color=YELLOW, lw=1.5, ls=':', alpha=a3)
        txt(ax, 6.4, 4.4, 'the Big Bang', a3, size=14, color=YELLOW)
        txt(ax, 3.5, 7.1, 'two sheets, mirror images', a3, size=15, color=WHITE, ha='center')
        swaps = [('the sheets', 'm  ↔  1/m'), ('the horizons', 'r  ↔  a²/r'), ('the roots', 'α  ↔  q/α')]
        for k, (lab, f) in enumerate(swaps):
            ak = stagger(B.p(3, 5.0), k, 3, 0.6)
            y = 6.4 - 1.5 * k
            txt(ax, 10.2, y, lab, ak, size=17, color=WHITE, ha='right')
            txt(ax, 10.6, y, f, ak, size=19, color=GOLD)
        txt(ax, 12.0, 1.4, 'one flip', ease((B.u(3) - 5.0) / 1.0), size=24, color=YELLOW, ha='center')
    if B.on(4) and not B.on(7):
        D = DATA()
        g = D['wave']
        xs, ys = D['wave_x'], D['wave_y']
        a4 = B.a(4, 1.2)
        pa = fig.add_axes((0.03, 0.10, 0.62, 0.76))
        pa.set_facecolor(BG)
        pa.set_xlim(xs[0], xs[-1])
        pa.set_ylim(ys[0], ys[-1])
        pa.set_aspect('equal')
        pa.axis('off')
        spread = ease((B.u(4) - 2.0) / 3.0)
        mask = np.abs(np.asarray(xs)[None, :]) <= lerp(0.5, 3.0, spread)
        gm = np.where(mask, g, np.nan)
        pa.pcolormesh(xs, ys, gm, cmap='RdYlBu_r', vmin=-1, vmax=1, shading='auto', alpha=0.95 * a4, rasterized=True)
        table_outline(pa, a4, top=ys[-1], col=WHITE)
        if B.on(5):
            a5 = B.a(5, 1.0)
            z = complex(0.27, 1.25)
            pts1 = [2 * z, z / 2, (z + 1) / 2]
            pa.plot([z.real], [z.imag], 'o', ms=10, color=WHITE, mec=BG)
            for w in pts1:
                pa.plot([z.real, w.real], [z.imag, w.imag], color=WHITE, lw=1.4, alpha=a5)
                pa.plot([w.real], [w.imag], 'o', ms=8, color=GOLD, mec=BG, alpha=a5)
                for w2 in (2 * w, w / 2, (w + 1) / 2):
                    if abs(w2 - z) > 1e-6:
                        f2 = ease((B.u(5) - 3.0) / 2.0)
                        pa.plot([w.real, w2.real], [w.imag, w2.imag], color=GREY, lw=0.8, alpha=a5 * f2)
                        pa.plot([w2.real], [w2.imag], 'o', ms=5, color=TEAL, alpha=a5 * f2)
            # the dial setting and its roots
            lam2 = float(D['lam2'])
            ins = fig.add_axes((0.70, 0.40, 0.26, 0.42))
            ins.set_facecolor(BG)
            ins.set_xlim(-2.2, 2.2)
            ins.set_ylim(-2.2, 2.2)
            ins.set_aspect('equal')
            ins.axis('off')
            th = np.linspace(0, 2 * math.pi, 100)
            ins.plot(math.sqrt(2) * np.cos(th), math.sqrt(2) * np.sin(th), color=YELLOW, lw=1.5, alpha=a5)
            r1, r2 = roots(lam2, 2.0)
            for zz in (r1, r2):
                ins.plot([zz.real], [zz.imag], 'o', ms=9, color=YELLOW, alpha=a5)
            ins.set_title('this note, the prime two:\nits dial lands inside the edge', color=GREY, fontsize=12)
            txt(ax, 13.3, 2.6, 'every note: on the line of ½', a5, size=15, color=WHITE, ha='center')
        if B.on(6):
            ax.text(13.3, 1.6, "Ramanujan for every note:\nstill open", color=RED, fontsize=17, ha='center', va='center', alpha=B.a(6, 1.0))
    if B.on(7):
        a7 = B.a(7, 1.0)
        primes = [2, 3, 5, 7, 11, 13, 17, 19]
        rng = np.random.default_rng(4)
        cond = ease((B.u(7) - 0.62 * (B.ends[7] - B.starts[7])) / 2.0)
        for k, p in enumerate(primes):
            y = 1.2 + 0.85 * math.log(p) * 1.8
            ax.plot([1.2, 7.8], [y, y], color=GREY, lw=1, alpha=a7)
            ax.text(0.95, y, f'{p}', color=GREY, fontsize=12, ha='right', va='center', alpha=a7)
            nq = int(3 + 4 * (1 - cond) * math.exp(-0.25 * k))
            for j in range(nq):
                x = 1.6 + (rng.uniform(0, 6) + 0.4 * t * (1 + 0.1 * j)) % 6.0
                ch = rng.choice([1, -1])
                ax.plot([x], [y + 0.12 * ch], 'o', ms=7, color=GOLD if ch > 0 else BLUE, alpha=a7 * (1 - cond))
        if cond > 0:
            for j in range(30):
                x = 1.6 + 6.0 * j / 30
                ax.plot([x], [1.2 + 0.85 * math.log(2) * 1.8], 'o', ms=8, color=YELLOW, alpha=a7 * cond)
        txt(ax, 4.5, 7.7, 'each prime an energy level; charges plus and minus', a7, size=14, color=WHITE, ha='center')
        txt(ax, 12.0, 6.2, "inside Ramanujan's edge:", a7, size=16, color=WHITE, ha='center')
        txt(ax, 12.0, 5.6, 'the chemical potential is imaginary', a7, size=16, color=YELLOW, ha='center')
        txt(ax, 12.0, 4.2, 'at the pole of zeta:', ease((B.u(7) - 0.6 * (B.ends[7] - B.starts[7])) / 1.0), size=16, color=WHITE, ha='center')
        txt(ax, 12.0, 3.6, 'condensation', ease((B.u(7) - 0.6 * (B.ends[7] - B.starts[7])) / 1.0), size=22, color=YELLOW, ha='center')
        txt(ax, 0.6, 0.45, 'schematic of the gas', a7, size=11, color=DIM)


# =====================================================================================================================
# III.6  The space of all lattices is the outside of a knot

S6 = [
    "Every lattice in the plane has a shape, and the shapes of lattices are exactly the points of our table. Slide the lattice, and its shape walks around the table.",
    "Now take every lattice at once, every shape and every rotation. That's a three-dimensional space, and a classical theorem says exactly what it is: the three-sphere, with a trefoil knot drilled out of it.",
    "The knot traces the curve where y squared equals x cubed. Change the powers, and the knot winds tighter, rung by rung.",
    "Around each knot, space comes apart into surfaces, fanned like the pages of a book around its spine.",
    "On each page there are loops, and the way they link with each other is a lattice. At the first rung it's the hexagonal lattice, then D four, then E six, and at the fourth rung, E eight: the same E eight that one bit built in Part two.",
    "There, the whole space is Poincaré's homology sphere, made from a dodecahedron with opposite faces glued with a twist.",
    "And here's the twist: the tree proves the same ladder of lattices comes out of the Grassmannian, the space Nima Arkani-Hamed uses to compute how particles scatter.",
    "The Euler product of the primes, the thing that defines zeta, unfolds as an alternating sum over Grassmannians too. And the faces of the associahedron, the shape of tree-level scattering, add up to the moments of the very same gap.",
]


def rot3(a, b):
    ca, sa, cb, sb = math.cos(a), math.sin(a), math.cos(b), math.sin(b)
    Ry = np.array([[ca, 0, sa], [0, 1, 0], [-sa, 0, ca]])
    Rx = np.array([[1, 0, 0], [0, cb, -sb], [0, sb, cb]])
    return Rx @ Ry


def draw_curve3(ax, P, R, cx, cy, sc, col, a, lw=2.6):
    Q_ = P @ R.T
    X, Y, Z = cx + sc * Q_[:, 0], cy + sc * Q_[:, 1], Q_[:, 2]
    zmin, zmax = Z.min(), Z.max()
    for i in range(len(X) - 1):
        d = (Z[i] - zmin) / (zmax - zmin + 1e-9)
        ax.plot(X[i:i + 2], Y[i:i + 2], color=mix('#3b4258', col, 0.35 + 0.65 * d), lw=lw * (0.6 + 0.6 * d), alpha=a, solid_capstyle='round')


@lru_cache(maxsize=None)
def link_curve(b, N=500):
    n = b + 1
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        (lo, hi) = (mid, hi) if mid * mid + mid ** (2 * n / 3) < 1 else (lo, mid)
    rho = (lo + hi) / 2
    sig = rho ** (n / 3)
    d = math.gcd(3, n)
    comps = []
    for k in range(d):
        P = []
        for i in range(N + 1):
            tt = 2 * math.pi * i / N
            beta = 3 * tt / d
            alpha = (math.pi + n * beta + 2 * math.pi * k) / 3
            x, y = sig * cmath.exp(1j * alpha), rho * cmath.exp(1j * beta)
            s = 1 - x.imag
            P.append((x.real / s, y.real / s, y.imag / s))
        P = np.array(P)
        comps.append(P)
    allp = np.vstack(comps)
    c = allp.mean(axis=0)
    r = np.max(np.linalg.norm(allp - c, axis=1))
    return [(C - c) / r for C in comps]


DYN = {1: ('A_2', [(0, 0), (1, 0)], [(0, 1)]), 2: ('D_4', [(0, 0), (1, 0), (1.7, 0.6), (1.7, -0.6)], [(0, 1), (1, 2), (1, 3)]),
       3: ('E_6', [(k, 0) for k in range(5)] + [(2, 0.8)], [(k, k + 1) for k in range(4)] + [(2, 5)]),
       4: ('E_8', [(k, 0) for k in range(7)] + [(4, 0.8)], [(k, k + 1) for k in range(6)] + [(4, 7)])}


def dynkin(ax, k, x0, y0, s, a, col):
    name, nodes, edges = DYN[k]
    for i, j in edges:
        ax.plot([x0 + s * nodes[i][0], x0 + s * nodes[j][0]], [y0 + s * nodes[i][1], y0 + s * nodes[j][1]], color=GREY, lw=1.5, alpha=a)
    for (x, y) in nodes:
        ax.plot([x0 + s * x], [y0 + s * y], 'o', ms=9, color=col, mec=WHITE, mew=0.5, alpha=a)
    ax.text(x0 - 0.3, y0, rf'${name}$', color=WHITE, fontsize=16, ha='right', va='center', alpha=a)


@lru_cache(maxsize=None)
def dodecahedron():
    V = []
    for s in itertools.product((1, -1), repeat=3):
        V.append(s)
    for s1, s2 in itertools.product((1, -1), repeat=2):
        V += [(0, s1 / PHI, s2 * PHI), (s1 / PHI, s2 * PHI, 0), (s2 * PHI, 0, s1 / PHI)]
    V = np.array(V, float)
    E = [(i, j) for i in range(20) for j in range(i + 1, 20) if abs(np.linalg.norm(V[i] - V[j]) - 2 / PHI) < 1e-6]
    return V / np.max(np.linalg.norm(V, axis=1)), E


@lru_cache(maxsize=None)
def associahedron():
    """Loday's realisation for the hexagon: 14 triangulations, flips as edges, projected to 3D."""
    n = 6
    diags = [(i, j) for i in range(n) for j in range(i + 2, n) if not (i == 0 and j == n - 1)]
    cross = lambda d, e: (d[0] < e[0] < d[1] < e[1]) or (e[0] < d[0] < e[1] < d[1])
    tris = [T for T in itertools.combinations(diags, 3) if not any(cross(d, e) for d, e in itertools.combinations(T, 2))]
    edges_poly = {(i, i + 1) for i in range(n - 1)} | {(0, n - 1)}
    pts = []
    for T in tris:
        E = edges_poly | set(T)
        triangles = [c for c in itertools.combinations(range(n), 3) if all(tuple(sorted(p)) in E for p in itertools.combinations(c, 2))]
        x = []
        for i in range(1, n - 1):
            tri = [c for c in triangles if c[1] == i]
            j, _, k = tri[0]
            x.append((i - j) * (k - i))
        pts.append(x)
    P = np.array(pts, float)
    P -= P.mean(axis=0)
    U, S_, Vt = np.linalg.svd(P, full_matrices=False)
    P3 = P @ Vt[:3].T
    P3 /= np.max(np.linalg.norm(P3, axis=1))
    E = [(a_, b_) for a_ in range(len(tris)) for b_ in range(a_ + 1, len(tris)) if len(set(tris[a_]) & set(tris[b_])) == 2]
    return P3, E


def scene6(fig, t, B):
    ax = world(fig)
    heading(ax, 'The space of all lattices is the outside of a knot', B.a(0, 0.8))
    if not B.on(1):
        a0 = B.a(0, 1.0)
        # a lattice shearing, and its shape walking in the table
        u = B.u(0)
        tau = complex(0.25 * math.sin(0.7 * u), 1.15 + 0.35 * math.cos(0.5 * u))
        for i in range(-4, 5):
            for j in range(-3, 4):
                z = i + j * tau
                x, y = 3.6 + 0.7 * z.real, 4.4 + 0.7 * z.imag
                if 0.5 < x < 7.0 and 1.0 < y < 7.8:
                    ax.plot([x], [y], 'o', ms=6, color=BLUE, alpha=a0)
        txt(ax, 3.7, 0.9, 'a lattice', a0, size=15, color=GREY, ha='center')
        pa = fig.add_axes((0.55, 0.12, 0.38, 0.74))
        pa.set_facecolor(BG)
        pa.set_xlim(-0.7, 0.7)
        pa.set_ylim(0.75, 2.0)
        pa.set_aspect('equal')
        pa.axis('off')
        th = np.linspace(math.pi / 3, 2 * math.pi / 3, 60)
        pa.plot(np.cos(th), np.sin(th), color=GOLD, lw=2, alpha=a0)
        pa.plot([-0.5, -0.5], [math.sqrt(3) / 2, 2], color=GOLD, lw=2, alpha=a0)
        pa.plot([0.5, 0.5], [math.sqrt(3) / 2, 2], color=GOLD, lw=2, alpha=a0)
        pa.plot([tau.real], [tau.imag], 'o', ms=12, color=YELLOW)
        pa.text(0, 0.8, 'its shape, in the table', color=GREY, fontsize=13, ha='center', alpha=a0)
    if B.on(1) and not B.on(5):
        a1 = B.a(1, 1.0)
        R = rot3(0.35 * t, 0.5 + 0.15 * math.sin(0.3 * t))
        rung = 1
        if B.on(2):
            rung = 1 + min(3, int(4 * B.u(2) / (0.85 * (B.ends[2] - B.starts[2]))))
        if B.on(3):
            rung = 1
        comps = link_curve(rung)
        cx, cy, sc = 5.2, 4.3, 2.6
        if not B.on(3):
            th = np.linspace(0, 2 * math.pi, 200)
            ax.plot(cx + 3.2 * np.cos(th), cy + 3.2 * np.sin(th), color='#2a3550', lw=1.5, alpha=a1)
            txt(ax, cx, 0.65, 'the three-sphere, minus the knot', a1, size=14, color=GREY, ha='center')
        for k, C in enumerate(comps):
            draw_curve3(ax, C, R, cx, cy, sc, [GOLD, RED, BLUE][k % 3], a1)
        if B.on(2) and not B.on(3):
            txt(ax, 12.2, 6.6, [r'$x^3+y^2=0$', r'$x^3+y^3=0$', r'$x^3+y^4=0$', r'$x^3+y^5=0$'][rung - 1], B.a(2, 0.6), size=22, color=WHITE,
                ha='center')
            txt(ax, 12.2, 5.9, ['the trefoil', 'three linked circles', 'a tighter torus knot', 'tighter still'][rung - 1], B.a(2), size=16,
                color=GREY, ha='center')
        if B.on(1) and not B.on(2):
            txt(ax, 12.2, 6.2, 'every shape, every rotation:', a1, size=16, color=WHITE, ha='center')
            txt(ax, 12.2, 5.6, 'the outside of a trefoil', a1, size=20, color=YELLOW, ha='center')
        if B.on(3):
            a3 = B.a(3, 1.0)
            D = DATA()
            P3, arg = D['pages_xyz'], D['pages_arg']
            for j in range(3):
                theta = (0.45 * t + 2 * math.pi * j / 3) % (2 * math.pi) - math.pi
                m = np.abs(((arg - theta + math.pi) % (2 * math.pi)) - math.pi) < 0.05
                Qp = P3[m] @ R.T
                ax.scatter(cx + sc * Qp[:, 0], cy + sc * Qp[:, 1], s=2, color=[TEAL, PURPLE, GREEN][j], alpha=0.35 * a3, lw=0)
            txt(ax, 12.2, 6.2, 'space fans into pages', a3, size=18, color=WHITE, ha='center')
            txt(ax, 12.2, 5.6, 'around the knot', a3, size=18, color=GREY, ha='center')
        if B.on(4):
            a4 = B.a(4, 1.0)
            for k in range(1, 5):
                ak = stagger(B.p(4, 6.0), k - 1, 4, 0.7)
                dynkin(ax, k, 10.6, 5.0 - 1.0 * k, 0.55, ak, GOLD if k == 4 else BLUE)
            txt(ax, 12.2, 0.4, 'how the loops on a page link', a4, size=14, color=GREY, ha='center')
    if B.on(5) and not B.on(6):
        a5 = B.a(5, 1.0)
        V, E = dodecahedron()
        R = rot3(0.4 * t, 0.6)
        Vq = V @ R.T
        cx, cy, sc = 5.0, 4.3, 2.8
        for i, j in E:
            d = (Vq[i, 2] + Vq[j, 2]) / 2
            ax.plot([cx + sc * Vq[i, 0], cx + sc * Vq[j, 0]], [cy + sc * Vq[i, 1], cy + sc * Vq[j, 1]], color=mix('#3b4258', GOLD, 0.5 + 0.5 * d),
                    lw=1.5 + d, alpha=a5)
        txt(ax, 11.6, 5.8, "Poincaré's homology sphere:", a5, size=18, color=WHITE, ha='center')
        txt(ax, 11.6, 5.2, 'a dodecahedron, opposite faces', a5, size=16, color=GREY, ha='center')
        txt(ax, 11.6, 4.7, 'glued with a twist', a5, size=16, color=GREY, ha='center')
        dynkin(ax, 4, 9.6, 3.0, 0.5, a5, GOLD)
    if B.on(6) and not B.on(7):
        a6 = B.a(6, 1.0)
        # the 2 x b grids of the Grassmannian, next to the Dynkin diagrams they give
        for k in range(1, 5):
            ak = stagger(B.p(6, 5.0), k - 1, 4, 0.6)
            y = 7.0 - 1.45 * k
            for i in range(2):
                for j in range(k):
                    ax.plot([1.6 + 0.45 * j], [y + 0.25 - 0.5 * i], 'o', ms=8, color=TEAL, alpha=ak)
                    if j + 1 < k:
                        ax.annotate('', (1.6 + 0.45 * (j + 1) - 0.08, y + 0.25 - 0.5 * i), (1.6 + 0.45 * j + 0.08, y + 0.25 - 0.5 * i),
                                    arrowprops=dict(arrowstyle='->', color=GREY, lw=0.8, alpha=ak))
                ax.annotate('', (1.6 + 0.45 * 0, y - 0.25 + 0.06), (1.6, y + 0.25 - 0.06), arrowprops=dict(arrowstyle='->', color=GREY, lw=0.8, alpha=ak))
            ax.annotate('', (5.6, y), (4.0, y), arrowprops=dict(arrowstyle='->', color=YELLOW, lw=1.5, alpha=ak))
            dynkin(ax, k, 7.0, y, 0.5, ak, GOLD if k == 4 else BLUE)
        txt(ax, 2.4, 7.6, 'the Grassmannian', a6, size=16, color=TEAL, ha='center')
        txt(ax, 12.8, 5.0, "Arkani-Hamed's arena", a6, size=17, color=WHITE, ha='center')
        txt(ax, 12.8, 4.4, 'for particle scattering', a6, size=15, color=GREY, ha='center')
    if B.on(7):
        a7 = B.a(7, 1.0)
        P3, E = associahedron()
        R = rot3(0.35 * t, 0.4)
        Pq = P3 @ R.T
        cx, cy, sc = 4.8, 4.3, 2.6
        for i, j in E:
            d = (Pq[i, 2] + Pq[j, 2]) / 2
            ax.plot([cx + sc * Pq[i, 0], cx + sc * Pq[j, 0]], [cy + sc * Pq[i, 1], cy + sc * Pq[j, 1]], color=mix('#3b4258', TEAL, 0.5 + 0.5 * d),
                    lw=1.4 + d, alpha=a7)
        for i in range(len(Pq)):
            ax.plot([cx + sc * Pq[i, 0]], [cy + sc * Pq[i, 1]], 'o', ms=5, color=YELLOW, alpha=a7)
        txt(ax, 4.8, 0.75, f'the associahedron: {len(Pq)} corners, {len(E)} edges', a7, size=14, color=GREY, ha='center')
        txt(ax, 11.8, 6.6, 'the Euler product of the primes:', a7, size=16, color=WHITE, ha='center')
        txt(ax, 11.8, 6.0, 'an alternating sum over Grassmannians', a7, size=16, color=YELLOW, ha='center')
        txt(ax, 11.8, 4.6, 'its faces, weighted by dimension,', ease((B.u(7) - 4.0) / 1.0), size=16, color=WHITE, ha='center')
        txt(ax, 11.8, 4.0, 'add up to moments of the gap', ease((B.u(7) - 4.0) / 1.0), size=16, color=YELLOW, ha='center')


# =====================================================================================================================
# III.7  The gap, the gauge theory and strings

S7 = [
    "On the network of lattices, one state is untouched by every step: the even spread over all of them. Call it the vacuum, or light.",
    "Everything else shrinks a little at every step, and how much it shrinks is the one number that matters: the gap.",
    "For the two lattices in sixteen dimensions, the tree computes it exactly, at every prime. For curves over finite fields, it's Ramanujan's bound. And in Yang–Mills theory it's the mass gap, proved at strong coupling, and still open at the weak coupling of the real world.",
    "One more surprise: each step is secretly a Lorentz boost, special relativity in one extra plane.",
    "So the two sixteen-dimensional lattices, which look different, are one lattice in eighteen dimensions. And the Leech lattice joins its cousin in twenty-six: the dimensions where string theory lives.",
    "Even the sign of the vacuum energy shows up. For the M-theory potential in the tree, a positive cosmological constant is the same condition as the line of one half.",
]


def scene7(fig, t, B):
    ax = world(fig)
    heading(ax, 'The gap, the gauge theory, and strings', B.a(0, 0.8))
    if not B.on(3):
        n = 24
        cx, cy, R = 4.6, 4.3, 2.8
        pos = [(cx + R * math.cos(2 * math.pi * k / n), cy + R * math.sin(2 * math.pi * k / n)) for k in range(n)]
        rng = np.random.default_rng(6)
        pat = rng.normal(0, 1, n)
        pat -= pat.mean()
        steps = B.u(1) / 1.2 if B.on(1) else 0.0
        amp = 0.72 ** steps
        a0 = B.a(0, 1.0)
        for i in range(n):
            for j in (i + 5, i + 7):
                j %= n
                ax.plot([pos[i][0], pos[j][0]], [pos[i][1], pos[j][1]], color='#232b3c', lw=0.8, alpha=a0)
        for k, (x, y) in enumerate(pos):
            v = 0.55 + (0.45 * pat[k] * amp if B.on(1) else 0)
            ax.plot([x], [y], 'o', ms=10 + 8 * max(0, v), color=mix(BLUE, YELLOW, min(1, max(0, v))), alpha=a0)
        txt(ax, cx, 0.75, 'the vacuum: the same on every lattice', a0, size=14, color=YELLOW, ha='center')
        if B.on(1):
            txt(ax, 11.6, 6.8, 'everything else shrinks', B.a(1, 1.0), size=18, color=WHITE, ha='center')
            txt(ax, 11.6, 6.2, 'step after step:  the gap', B.a(1, 1.0), size=18, color=YELLOW, ha='center')
        if B.on(2):
            a2 = B.a(2, 1.0)
            rows = [('lattices in sixteen dimensions', 'computed, every prime', GREEN), ('curves over finite fields', "Ramanujan's bound", GREEN),
                    ('Yang–Mills, strong coupling', 'proved', GREEN), ('Yang–Mills, the real world', 'open', RED)]
            for k, (a_, b_, c_) in enumerate(rows):
                ak = stagger(B.p(2, 6.0), k, 4, 0.7)
                txt(ax, 9.0, 4.9 - 0.8 * k, a_, ak, size=15, color=WHITE)
                txt(ax, 15.4, 4.9 - 0.8 * k, b_, ak, size=15, color=c_, ha='right')
            txt(ax, 0.6, 0.35, 'the shrinking is schematic', a2, size=11, color=DIM)
    if B.on(3) and not B.on(5):
        a3 = B.a(3, 1.0)
        pa = panel(fig, (0.08, 0.14, 0.42, 0.70), (0, 6), (0, 6), equal=True)
        pa.set_xticks([])
        pa.set_yticks([])
        xs = np.linspace(0.18, 6, 300)
        for c in (0.5, 1.0, 2.0, 3.0):
            pa.plot(xs, c / xs, color='#2c3a55', lw=1.2)
        p = 2.0
        f = (B.u(3) % 3.0) / 3.0
        sc = p ** ease(f)
        for x0, c in ((0.6, 1.0), (1.0, 2.0), (0.8, 0.5)):
            x = x0 * sc
            pa.plot([x], [c / x], 'o', ms=10, color=GOLD)
        pa.set_title('a boost: stretch one way, squeeze the other', color=GREY, fontsize=13)
        txt(ax, 12.0, 6.0, 'the step at a prime', a3, size=18, color=WHITE, ha='center')
        txt(ax, 12.0, 5.4, 'is a Lorentz boost', a3, size=20, color=YELLOW, ha='center')
        txt(ax, 12.0, 4.6, 'in one extra plane', a3, size=16, color=GREY, ha='center')
    if B.on(4) and not B.on(5):
        a4 = B.a(4, 1.0)
        for k, (l1, l2, n0, n1) in enumerate(((r'$E_8\oplus E_8$', r'$D_{16}^{+}$', '16', '18'), ('Leech', 'its rooted cousin', '24', '26'))):
            y = 2.6 - 1.3 * k
            f = ease((B.u(4) - 1.5 * k) / 2.0)
            txt(ax, lerp(9.6, 11.0, f), y, l1, a4, size=15, color=BLUE, ha='center')
            txt(ax, lerp(14.2, 12.8, f), y, l2, a4, size=15, color=PURPLE, ha='center')
            txt(ax, 11.9, y - 0.45, f'one lattice in {n1} dimensions', a4 * f, size=13, color=YELLOW, ha='center')
        txt(ax, 11.9, 0.35, '10, 18, 26: the dimensions of string theory', ease((B.u(4) - 4.0) / 1.0), size=14, color=GREY, ha='center')
    if B.on(5):
        a5 = B.a(5, 1.0)
        pa = panel(fig, (0.10, 0.16, 0.48, 0.64), (0, 6), (-0.6, 2.0))
        pa.set_xticks([])
        pa.set_yticks([0])
        x = np.linspace(0.3, 6, 300)
        V = 0.5 + 1.2 * (x - 2.5) ** 2 / (1 + 0.6 * (x - 2.5) ** 2) - 0.25 * np.exp(-((x - 4.5) / 0.6) ** 2)
        X, Y = partial(x, V, ease(B.p(5, 3.0)))
        pa.plot(X, Y, color=TEAL, lw=2.4)
        pa.axhline(0, color=GREY, lw=1)
        pa.plot([2.5], [0.5], 'o', ms=10, color=YELLOW)
        pa.text(2.6, 0.62, 'a minimum above zero', color=YELLOW, fontsize=13)
        pa.set_xlabel('the size of the extra dimensions', color=GREY, fontsize=12)
        pa.set_ylabel('vacuum energy', color=GREY, fontsize=12)
        txt(ax, 12.4, 5.8, 'positive vacuum energy', a5, size=18, color=WHITE, ha='center')
        txt(ax, 12.4, 5.2, '=', a5, size=18, color=WHITE, ha='center')
        txt(ax, 12.4, 4.6, 'the line of one half', a5, size=20, color=YELLOW, ha='center')
        txt(ax, 0.6, 0.35, 'schematic potential', a5, size=11, color=DIM)


# =====================================================================================================================
# III.8  One mechanism

S8 = [
    "So, back to the question: are these proofs secretly one proof?",
    "Here's the picture the tree builds. One object: a lattice changed at a prime, which carries one quadratic per prime. And that quadratic is also a black hole.",
    "One flip that swaps its two roots, whose mirror is one half: the coldest black hole, the wall of the table, the line where every note sits.",
    "One balance over every prime and infinity, which the big proofs all close with.",
    "The problems overlap because they're questions about the same object. And the physics isn't borrowed: black holes, the bouncing early universe, Yang–Mills plaquettes and string dimensions are that object seen from different sides.",
    "What's still open is exactly where the picture says to look: whether every note of the table stays inside the edge, whether the gap survives at weak coupling, and what lives beyond twenty-four dimensions.",
]


def scene8(fig, t, B):
    ax = world(fig)
    heading(ax, 'One mechanism', B.a(0, 0.8))
    cx, cy = 8.0, 4.4
    gather = 0.0
    words = [(1, 'one object', -4.6, 2.2, GOLD), (2, 'one flip', 4.6, 2.2, BLUE), (3, 'one balance', -4.6, -2.2, GREEN)]
    th = np.linspace(0, 2 * math.pi, 200)
    a0 = B.a(0, 1.0)
    ax.plot(cx + 1.3 * np.cos(th), cy + 1.3 * np.sin(th), color=YELLOW, lw=2.5, alpha=a0)
    for z in (complex(0.5, 1.2), complex(0.5, -1.2)):
        ax.plot([cx + z.real], [cy + z.imag], 'o', ms=10, color=YELLOW, alpha=a0)
    txt(ax, cx, cy, '½', a0, size=26, color=YELLOW, ha='center')
    for bi, w, dx, dy, col in words:
        if B.on(bi):
            a = B.a(bi, 1.0)
            x, y = cx + lerp(dx, dx * 0.55, gather), cy + lerp(dy, dy * 0.75, gather)
            txt(ax, x, y, w, a, size=24, color=col, ha='center')
            ax.plot([x * 0.7 + cx * 0.3, cx + 1.4 * np.sign(dx)], [y * 0.7 + cy * 0.3, cy + 0.5 * np.sign(dy)], color=col, lw=1, alpha=0.4 * a)
    if B.on(1):
        a1 = B.a(1, 1.0)
        txt(ax, cx - 4.6, cy + 1.45, 'a lattice changed at a prime;', a1, size=13, color=GREY, ha='center')
        txt(ax, cx - 4.6, cy + 1.05, 'its quadratic is a black hole', a1, size=13, color=GREY, ha='center')
    if B.on(2):
        a2 = B.a(2, 1.0)
        txt(ax, cx + 4.6, cy + 1.45, 'mirror at ½: the coldest hole,', a2, size=13, color=GREY, ha='center')
        txt(ax, cx + 4.6, cy + 1.05, 'the table, every note', a2, size=13, color=GREY, ha='center')
    if B.on(3):
        txt(ax, cx - 4.6, cy - 2.95, 'over every prime and infinity', B.a(3, 1.0), size=13, color=GREY, ha='center')
    if B.on(4):
        a4 = B.a(4, 1.0)
        sides = ['black holes', 'the early universe', 'Yang–Mills plaquettes', 'string dimensions']
        for k, s in enumerate(sides):
            ang = math.pi * (0.15 + 0.7 * k / 3)
            txt(ax, cx + 4.6 + 0.0 * k, cy - 1.6 - 0.45 * k, s, stagger(B.p(4, 5.0), k, 4, 0.6), size=14, color=WHITE, ha='center')
    if B.on(5):
        a5 = B.a(5, 1.0)
        ax.fill_between([0, 16], 0, 1.85, color=BG, alpha=a5, lw=0)
        opens = ['every note inside the edge?', 'the gap at weak coupling?', 'beyond twenty-four dimensions?']
        for k, s in enumerate(opens):
            ak = stagger(B.p(5, 5.0), k, 3, 0.6)
            ax.text(1.6 + 4.6 * k, 1.0, '○', color=RED, fontsize=18, ha='center', va='center', alpha=ak)
            txt(ax, 1.9 + 4.6 * k, 1.0, s, ak, size=15, color=WHITE)


SCENES = {1: ('scene1', S1), 2: ('scene2', S2), 3: ('scene3', S3), 4: ('scene4', S4), 5: ('scene5', S5), 6: ('scene6', S6),
          7: ('scene7', S7), 8: ('scene8', S8)}


def compute_data(work):
    """The first odd wave on a window of the plane (folded by the modular group), its Hecke eigenvalue at two, and the
    Milnor pages of x^3 + y^2 on the three-sphere."""
    path = os.path.join(work, 'part3_data.npz')
    if os.path.exists(path):
        return
    import maass
    R, c = maass.refine(9.5337)
    xs = np.linspace(-2.0, 2.0, 300)
    ys = np.linspace(0.25, 2.45, 170)
    # fold every grid point into the standard domain, then evaluate the expansion in vectorised chunks
    pts = []
    for y in ys:
        for x in xs:
            pts.append(maass.reduce(float(x), float(y)))
    pts = np.array(pts)
    n = np.arange(1, len(c) + 1)
    vals = np.zeros(len(pts))
    for s0 in range(0, len(pts), 3000):
        chunk = pts[s0:s0 + 3000]
        acc = np.zeros(len(chunk))
        for k, nk in enumerate(n):
            acc += c[k] * maass.kbess(R, 2 * math.pi * nk * chunk[:, 1]) * np.sin(2 * math.pi * nk * chunk[:, 0])
        vals[s0:s0 + 3000] = np.sqrt(chunk[:, 1]) * acc
    g = vals.reshape(len(ys), len(xs))
    g /= np.max(np.abs(g))
    # pages of the Milnor fibration of x^3 + y^2
    eta = np.linspace(0.02, math.pi / 2 - 0.02, 46)
    al = np.linspace(0, 2 * math.pi, 110, endpoint=False)
    be = np.linspace(0, 2 * math.pi, 110, endpoint=False)
    E, A, Bb = np.meshgrid(eta, al, be, indexing='ij')
    X = np.cos(E) * np.exp(1j * A)
    Y = np.sin(E) * np.exp(1j * Bb)
    f = X ** 3 + Y ** 2
    arg = np.angle(f).ravel()
    s = (1 - X.imag).ravel()
    xyz = np.stack([X.real.ravel() / s, Y.real.ravel() / s, Y.imag.ravel() / s], axis=1)
    keep = np.linalg.norm(xyz, axis=1) < 3.0
    comps = link_curve(1)
    raw = []
    for k in range(1):
        pass
    # scale like the knot: the knot's own normalisation
    nn = 2
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        (lo, hi) = (mid, hi) if mid * mid + mid ** (2 * nn / 3) < 1 else (lo, mid)
    rho = (lo + hi) / 2
    sig = rho ** (nn / 3)
    K = []
    for i in range(400):
        tt = 2 * math.pi * i / 400
        beta = 3 * tt
        alpha = (math.pi + nn * beta) / 3
        x, y = sig * cmath.exp(1j * alpha), rho * cmath.exp(1j * beta)
        ss = 1 - x.imag
        K.append((x.real / ss, y.real / ss, y.imag / ss))
    K = np.array(K)
    cen = K.mean(axis=0)
    r = np.max(np.linalg.norm(K - cen, axis=1))
    xyz = (xyz[keep] - cen) / r
    np.savez_compressed(path, wave=g, wave_x=xs, wave_y=ys, lam2=math.sqrt(2) * c[1], pages_xyz=xyz.astype(np.float32),
                        pages_arg=arg[keep].astype(np.float32))
    print('part3 data written', g.shape, xyz.shape, flush=True)


if __name__ == '__main__':
    work = sys.argv[1]
    os.makedirs(work, exist_ok=True)
    os.environ['EXPLAINER_WORK'] = work
    compute_data(work)
    import engine
    which = [int(x) for x in sys.argv[2:]] or sorted(SCENES)
    outs = []
    for k in which:
        name, beats = SCENES[k]
        out, starts = engine.render_scene('part3', name, beats, work, captions=False)
        outs.append(out)
    if len(outs) > 1:
        engine.join(outs, os.path.join(work, 'part3_' + '_'.join(map(str, which)) + '.mp4'))
