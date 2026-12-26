"""The Riemann hypothesis: every zero is one wave in the primes, and how far the zero sits from the middle line is how fast its
wave grows. The viewer should come away seeing that "all zeros on the line" and "the primes are as even as they can be" are one
sentence: slide a mirror pair of zeros off the line and the right-hand wave must break out of the square-root corridor; slide
it back and the wobble outgrows the square root by at most a slowly growing factor (log squared is proved; a fixed corridor is only what the computed range shows).

Claims:
- The staircase that steps up by log p at every prime p and every power of p is Chebyshev's psi, and it runs along the ramp
  y = x -> classical (prime number theorem); drawn from the sieve, up to one million.
- The wobble psi(x) - x is minus the sum over the zeros rho of x^rho / rho, less log 2 pi and (1/2) log(1 - 1/x^2) -> classical
  (Riemann, von Mangoldt); beat 2 draws its first hundred terms on the bare staircase.
- The corridor of beats 4 to 7 draws the tree's own form, which converges absolutely: the staircase averaged over a short stretch from x to
  x + h, (psi_1(x + h) - psi_1(x)) / h = x + h/2 - sum of ((x + h)^(rho + 1) - x^(rho + 1)) / (h rho (rho + 1)) + small, here h = 0.03 x ->
  `Vendor/Whole/Dec26/NFExplicit/RieszVonKoch.lean:126 rieszKernel`, `:208 riesz_rect` (residues at 1 and at every zero of the rectangle),
  `:642 riesz_error`, `:801 psi1_sub_bounds` (back to psi). Averaging multiplies the wave of rho by a constant and leaves its growth
  x^(Re rho) and its pitch as they are. The blue curve is the same average taken over the actual primes.
- One zero b + ig and its conjugate give the wave 2 |x^rho / rho| cos(g log x - arg rho): g is the pitch, x^b the growth -> the formula.
- On the line the growth is exactly sqrt(x), so in units of sqrt(x), against log x, every wave is a pure tone -> the formula.
- Zeros off the line come as b + ig, 1 - b + ig and their conjugates -> classical (functional equation and conjugation). Two zeros on
  the line can leave it only by meeting first -> classical (that symmetry, and zeros moving continuously).
- What if two were off the line: the drawn curve is the same sum over the first hundred zeros with the two lowest ones moved. It is
  labelled "what if" on screen. No such zeros exist -> `Theorems/`, `RH.riemann_hypothesis`.
- The corridor drawn is plus or minus sqrt(x). The real wobble stays in it wherever it has been computed past 11 (up to 10^19) ->
  classical (Buethe). What is proved for all large x has an extra factor: C sqrt(x) log^2 x ->
  `Vendor/Whole/Dec26/NFExplicit/VonKochTests.lean:41 psiBound_of_numberFields`.
- The square-root bound (in that form, or with any x^(1/2 + eps), or from one side only) gives back the Riemann hypothesis, so the two
  are one statement -> `Vendor/Whole/Dec12/VonKoch/VonKoch.lean:137 riemannHypothesis_of_psiBound`, `:146 riemannHypothesis_of_psi_sub_le`.
- "As even as they can be": the wobble does reach the size of sqrt(x) again and again, since there are zeros on the line -> classical.
- The Riemann hypothesis is proved -> `RH.riemann_hypothesis`; for every number field -> `Ports/OpenaiErh/OAI/NumberTheory/
  ExtendedRiemannHypothesis/Main.lean:16 dedekindZeta_criticalLine`, `RH.AlpogePortErh.erh`; the square-root error for the primes of
  every number field -> `NFExplicit/RieszVonKoch.lean:931 psiBoundK_all`.
- The wall of strips: the zeros below height 30 of seven Dedekind zeta functions (PARI's lfunzeros), and below each strip the wobble
  (psi_K(x) - x) / sqrt(x) for x from 10 to 10^5, from the splitting of the primes in that field -> computed.
Changed from the last cut: the statement "every zero stands on a line" is now shown as a reason. The band was sqrt(x) log(x) / 8 pi drawn on
pi(x) - li(x) while the waves were drawn for psi: two different staircases; now there is one, psi, throughout.
"""
import numpy as np
from kit import *

TITLE = 'The Riemann hypothesis'
BEATS = [
    "How evenly are the primes spread? Walk along the numbers, and at every prime, and every power of a prime, take a step up, "
    "as tall as that prime's logarithm.",
    ("Stand back, and the staircase becomes a straight ramp. Take the ramp away, and what's left is the wobble.", 0.6),
    ("Riemann found what the wobble is made of. Every zero in this strip is one wave. Add up the first hundred, "
     "and the steps of the primes appear.", 0.8),
    ("How high a zero sits sets how fast its wave wiggles. How far across it sits sets how fast its wave grows.", 1.6),
    ("On the middle line, every wave grows exactly as fast as the square root. So measure in square roots, and each one runs level, "
     "inside one straight corridor.", 0.8),
    ("What if a zero sat somewhere else? They can only leave the line as mirror pairs. Two neighbours meet, and part, "
     "one to each side.", 0.6),
    ("The left one fades. The right one grows faster than the square root, so however little it leans, go far enough, "
     "and it breaks through the wall.", 1.6),
    ("Slide them back, and the wobble never again outgrows the square root by more than a sliver. Every zero on the line, and primes as even as they can be: that's one sentence, "
     "said twice. It's the Riemann hypothesis, and it's now proved.", 0.3),
    "The same goes for every number system of this kind. Each has its own primes, its own zeros, and one line down the middle.",
    "But primes are about how numbers multiply. What happens to them when you add?",
]

FIELDS = [('x', 'whole\nnumbers'), ('x^2+1', r'with $\sqrt{-1}$'), ('x^2+x+1', r'with $\sqrt{-3}$'), ('x^2-x-1', r'with $\sqrt{5}$'),
          ('x^3-2', r'with $\sqrt[3]{2}$'), ('x^4+x^3+x^2+x+1', 'with fifth\nroots of 1'), ('x^4+1', 'with eighth\nroots of 1')]


ETA = 0.03                               # the corridor averages the staircase from x to 1.03 x


def cycles(k, p):
    """Residue degrees of the primes over p in the k-th field (ramified primes: one prime of degree 1 each)."""
    if k == 0:
        return [1]
    if k == 1:
        return [1] if p == 2 else [1, 1] if p % 4 == 1 else [2]
    if k == 2:
        return [1] if p == 3 else [1, 1] if p % 3 == 1 else [2]
    if k == 3:
        return [1] if p == 5 else [1, 1] if p % 5 in (1, 4) else [2]
    if k == 4:
        return [1] if p in (2, 3) else [1, 2] if p % 3 == 2 else [1, 1, 1] if pow(2, (p - 1) // 3, p) == 1 else [3]
    if k == 5:
        f = {1: 1, 4: 2, 2: 4, 3: 4, 0: 1}[p % 5]
        return [1] if p == 5 else [f] * (4 // f)
    return [1] if p == 2 else [1] * 4 if p % 8 == 1 else [2] * 2


def prepare(work):
    path = data_path(work, 'p1_riemann.npz')
    if os.path.exists(path):
        return
    from sage.all import pari
    out = {'zeros': np.array([float(v) for v in pari('lfunzeros(1,240)')])[:100]}
    N = 10 ** 6
    lam = np.zeros(N + 1)
    for p in primes_upto(N):
        q, p = int(p), int(p)
        while q <= N:
            lam[q] = math.log(p)
            q *= p
    x = np.exp(np.linspace(math.log(10), math.log(N), 6000))
    out['wx'] = x
    M = 10 ** 5
    xs = np.exp(np.linspace(math.log(10), math.log(M), 900))
    for k, (poly, _) in enumerate(FIELDS):
        out[f'z{k}'] = np.array([float(v) for v in pari('lfunzeros(lfuncreate(%s),30)' % poly)])
        lam = np.zeros(M + 1)
        for p in primes_upto(M):
            p = int(p)
            fs, q, e = cycles(k, p), p, 1
            while q <= M:
                lam[q] += math.log(p) * sum(f for f in fs if e % f == 0)
                q, e = q * p, e + 1
        c = np.cumsum(lam)
        out[f'w{k}'] = (c[np.floor(xs).astype(int)] - xs) / np.sqrt(xs)
    # the wobble averaged from x to (1 + ETA) x: psi_1 is the running integral of psi
    N2 = int(N * (1 + ETA)) + 2
    lam = np.zeros(N2 + 1)
    for p in primes_upto(N2):
        q, p = int(p), int(p)
        while q <= N2:
            lam[q] = math.log(p)
            q *= p
    c0, c1 = np.cumsum(lam), np.cumsum(lam * np.arange(N2 + 1))
    psi1 = lambda y: y * c0[np.floor(y).astype(int)] - c1[np.floor(y).astype(int)]
    out['wy'] = ((psi1(x * (1 + ETA)) - psi1(x)) / (ETA * x) - x * (1 + ETA / 2)) / np.sqrt(x)
    np.savez(path, **out)


@lru_cache(maxsize=None)
def D():
    return dict(np.load(data_path(workdir(), 'p1_riemann.npz')))


@lru_cache(maxsize=None)
def stairs(xmax=1100):
    """The staircase as a polyline, and its steps (n, log of the prime below it, height reached)."""
    st = []
    for p in primes_upto(xmax):
        q = int(p)
        while q <= xmax:
            st.append((q, math.log(p)))
            q *= int(p)
    st.sort()
    X, Y, h, S = [0.0], [0.0], 0.0, []
    for q, w in st:
        X += [q, q]
        Y += [h, h + w]
        h += w
        S.append((q, w, h))
    return np.array(X + [xmax], float), np.array(Y + [h], float), S


def wave(lx, b, g):
    """The wave of the zero b + ig (with its conjugate), divided by sqrt(x)."""
    return -2 * np.real(np.exp((b - 0.5 + 1j * g) * lx) / complex(b, g))


def mean_wave(lx, b, g):
    """The same wave after averaging from x to (1 + ETA) x: the kernel ((x + h)^(rho+1) - x^(rho+1)) / (h rho (rho+1))."""
    r = complex(b, g)
    return -2 * np.real(np.exp((r - 0.5) * lx) * ((1 + ETA) ** (r + 1) - 1) / (ETA * r * (r + 1)))


def mean_wobble(lx, zs):
    out = -(math.log(2 * math.pi) + 0.5 * np.log1p(-np.exp(-2 * lx))) * np.exp(-lx / 2)
    for g in zs:
        out = out + mean_wave(lx, 0.5, g)
    return out


def wobble(lx, zs):
    """(psi(x) - x) / sqrt(x) from the zeros on the line at heights zs."""
    out = -(math.log(2 * math.pi) + 0.5 * np.log1p(-np.exp(-2 * lx))) * np.exp(-lx / 2)
    for g in zs:
        out = out + wave(lx, 0.5, g)
    return out


@lru_cache(maxsize=8)
def rest(l0, l1, n):
    """Grid of log x and the wobble of zeros 3 to 100 on it."""
    lx = np.linspace(l0, l1, n)
    return lx, mean_wobble(lx, D()['zeros'][2:])


# ----------------------------------------------------------------------------------------------------------- pieces of the stage

STRIP = '#16202e'


class Strip:
    """The critical strip between 0 and 1 across, heights g0 to g1 up, in the box (x0, y0) to (x1, y1)."""

    def __init__(self, x0, x1, y0, y1, g0, g1):
        self.x0, self.x1, self.y0, self.y1, self.g0, self.g1 = x0, x1, y0, y1, g0, g1

    def X(self, b):
        return self.x0 + (self.x1 - self.x0) * b

    def Y(self, g):
        return self.y0 + (self.y1 - self.y0) * (np.asarray(g) - self.g0) / (self.g1 - self.g0)

    def frame(self, ax, a, line=0.35, marks=True, fs=18):
        if a <= 0:
            return
        ax.add_patch(mp.Rectangle((self.x0, self.y0), self.x1 - self.x0, self.y1 - self.y0, color=STRIP, alpha=a, lw=0, zorder=1))
        for b in (0, 1):
            ax.plot([self.X(b)] * 2, [self.y0, self.y1], color=DIM, lw=1.2, alpha=a, zorder=1.5)
        m = self.X(0.5)
        if line > 0.4:
            glow(ax, [m, m], [self.y0, self.y1], YELLOW, a * line, lw=2.4, zorder=2)
        else:
            ax.plot([m, m], [self.y0, self.y1], color=YELLOW, lw=1.8, alpha=a * line, zorder=2)
        if marks:
            for b, s in ((0, '0'), (0.5, '½'), (1, '1')):
                ax.text(self.X(b), self.y0 - 0.28, s, color=YELLOW if b == 0.5 else GREY, fontsize=fs, ha='center', va='center', alpha=a)

    def dots(self, ax, g, a=1.0, b=0.5, color=WHITE, ms=7, r=2):
        for h in np.atleast_1d(g):
            if self.g0 <= h <= self.g1:
                glowdot(ax, self.X(b), float(self.Y(h)), color, a, ms=ms, r=r)


def clipped(x, y, lo, hi):
    y = np.array(y, float)
    y[(y < lo) | (y > hi)] = np.nan
    return x, y


SL, SR, MID = 4.7, 15.35, 4.55          # the stage beside the strip


# ------------------------------------------------------------------------------------------------------------------- the section

def scene_stairs(ax, t, B):
    """Beats 0 to 2: the staircase, the ramp, the wobble, the wobble as a sum of waves."""
    X, Y, S = stairs()
    s0, s1, s2 = B.s(0), B.s(1), B.s(2)
    flat = ease((t - s1 - 4.3) / 1.8)
    tozoom = ease((t - s2 + 0.2) / 2.0)
    # window: numbers from xa to xb across [sl, SR]; heights in the ramp view and in the flat view
    xb = math.exp(keyed(t, [(s0, math.log(12.5)), (s0 + 7.5, math.log(15.5)), (s1 - 0.3, math.log(44)), (s1 + 3.2, math.log(1000)),
                            (s2 - 0.2, math.log(1000)), (s2 + 1.8, math.log(48))]))
    xa = 1.0 * tozoom
    sl = lerp(1.2, SL, tozoom)
    sx = lambda x: sl + (SR - sl) * (np.asarray(x) - xa) / (xb - xa)
    k = lerp(0.088, 0.40, tozoom)
    base = 1.35
    ramp = lambda v: base + 6.3 * np.asarray(v) / xb
    sy = lambda x, v: (1 - flat) * ramp(v) + flat * (MID + k * (np.asarray(v) - np.asarray(x)))

    a = 1 - ease((t - B.e(2) + 0.5) / 0.6)
    if a <= 0:
        return
    walk = min(xb, keyed(t, [(s0 + 0.6, 0.0), (s0 + 7.5, 13.6), (s1 - 0.2, 43.0), (s1 + 3.0, 1000.0)]))
    m = X <= walk + 1e-9
    px, py = np.append(X[m], walk), np.append(Y[m], np.interp(walk, X[m], Y[m]) if m.sum() < 2 else Y[m][-1])
    if xa > 0:                                          # start the curve at the left edge of the stage
        keep = px > xa
        px, py = np.append(xa, px[keep]), np.append(np.interp(xa, X[:2], Y[:2]), py[keep])
    # the ground: whole numbers, primes in gold
    ground = 1 - ease((t - s1) / 0.8)
    if ground > 0:
        ax.plot([sx(0), SR], [base, base], color=DIM, lw=1.5, alpha=ground)
        for q, w, h in S:
            if q > xb or q > 44:
                break
            pr = abs(w - math.log(q)) < 1e-9
            on = ease((walk - q) * 2 + 0.2)
            f = ground * (1 if q <= 16 or pr else 0) * ease((44 - xb) / 12 + (1 if q <= 16 else 0))
            ax.plot([sx(q)], [base], 'o', ms=6 if pr else 4, color=GOLD if pr else GREY, alpha=ground * (0.35 + 0.65 * on), mec='none')
            if q <= 13:
                ax.text(sx(q), base - 0.33, str(q), color=GOLD if pr else GREY, fontsize=21 if pr else 17, ha='center', va='center',
                        alpha=ground * max(0.0, 1 - max(0, xb - 15.5) / 9) * (0.4 + 0.6 * on))
            hot = ease((walk - q) * 3) * (1 - ease((walk - q - 1.2) / 2.5))
            if hot > 0 and q <= 44:
                glow(ax, [sx(q)] * 2, [ramp(h - w), ramp(h)], GOLD, hot * ground, lw=4, zorder=6)
                if q <= 13:
                    ax.text(sx(q) - 0.15, ramp(h - w / 2), r'$\log %d$' % round(math.exp(w)), color=GOLD, fontsize=20, ha='right',
                            va='center', alpha=hot * ground, zorder=7)
    # the ramp; ramp and wobble are dimmed while the waves are introduced one by one
    u2 = t - s2
    dim = 1 - 0.78 * ease((u2 - 1.6) / 0.8) * (1 - ease((u2 - 6.0) / 1.2))
    ar = B.q(1, 1.2, 1.4)
    if ar > 0:
        xx = np.linspace(max(xa, 0), xb, 60)
        ax.plot(sx(xx), sy(xx, xx), color=YELLOW, lw=2.2, alpha=a * ar * (1 - 0.45 * tozoom) * min(1.0, dim + 0.12))
        txt(ax, 11.2, 7.75, 'the ramp', ar * (1 - ease(flat * 3)), size=22, color=YELLOW, ha='right')
    glow(ax, sx(px), sy(px, py), BLUE, a * dim, lw=2.6, r=2, zorder=4)
    if walk < 999 and t < s1 + 3.2:
        glowdot(ax, sx(walk), sy(walk, py[-1]), WHITE, a, ms=8)
    txt(ax, 9.0, 1.15, 'the wobble', flat * B.win(1, 1), size=24, color=BLUE, ha='center')
    if not B.on(2):
        return
    # the strip and the score: one row per zero, at the zero's own height
    z = D()['zeros']
    g1 = keyed(t, [(s2 + 5.8, 57.0), (B.e(2) - 1.4, 240.0)])
    st = Strip(0.95, 3.35, 1.15, 7.75, 0, g1)
    ast = a * tozoom
    st.frame(ax, ast)
    txt(ax, 2.15, 8.1, 'the zeros', ast, size=21, color=WHITE, ha='center')
    xs = np.linspace(1.15, 48, 1500)
    lx = np.log(xs)
    col = ease((u2 - 5.6) / 1.6)
    nr = 11
    for j in range(nr):
        on = ease((u2 - 1.8 - 0.30 * j) / 0.5)
        if on <= 0:
            continue
        glowdot(ax, st.X(0.5), float(st.Y(z[j])), WHITE, ast * on, ms=8, r=2)
        w = wave(lx, 0.5, z[j]) * np.sqrt(xs) * k
        yy = lerp(float(Strip(0, 1, 1.15, 7.75, 0, 57).Y(z[j])), MID, col) + w
        fx, fy = partial(sx(xs), yy, ease((u2 - 1.8 - 0.30 * j) / 1.3)) if on < 1 or u2 < 7 else (sx(xs), yy)
        ax.plot(fx, fy, color=GOLD, lw=1.8, alpha=a * on * (0.95 - 0.95 * ease((col - 0.55) / 0.45)), zorder=3)
    if col > 0.5:
        n = int(round(keyed(t, [(s2 + 7.0, 11.0), (B.e(2) - 1.3, 100.0)])))
        ax.plot([st.X(0.5)] * (n - nr if n > nr else 0), st.Y(z[nr:n]), 'o', ms=4.5, color=WHITE, alpha=ast, mec='none', zorder=5)
        yy = MID + k * np.sqrt(xs) * wobble(lx, z[:n])
        xx, yy = clipped(sx(xs), yy, 1.0, 8.2)
        glow(ax, xx, yy, GOLD, a * ease((col - 0.5) / 0.5), lw=2.0, r=2, zorder=6)
        txt(ax, SR, 7.95, f'{n} waves', a * ease((col - 0.5) / 0.5), size=24, color=GOLD, ha='right')
        txt(ax, SR, 1.15, 'the primes', a * ease((col - 0.5) / 0.5), size=22, color=BLUE, ha='right')


def scene_one(ax, t, B):
    """Beats 3 and 4: one zero and its wave; then the band straightens and every wave is a level tone."""
    s3, s4 = B.s(3), B.s(4)
    a = ease((t - s3 + 0.1) / 0.6) * (1 - ease((t - s4 - 8.6) / 0.7))
    fall = ease((t - s4 - 8.0) / 1.1)                   # the tones drop together: their sum is the next picture
    if a <= 0:
        return
    L3 = B.e(3) - s3
    g = keyed(t, [(s3 + 0.5, 14.13), (s3 + 1.8, 33.0), (s3 + 0.48 * L3, 14.13)])
    b = keyed(t, [(s3 + 0.52 * L3, 0.5), (s3 + 0.72 * L3, 0.70), (s3 + 0.84 * L3, 0.36), (s3 + 0.99 * L3, 0.5)])
    st = Strip(0.95, 3.35, 1.15, 7.75, 0, 40)
    st.frame(ax, a, line=0.35 + 0.65 * B.a(4, 1.0))
    txt(ax, 2.15, 8.1, 'one zero', a * (1 - ease((t - s4 - 4.4) / 0.5)), size=21, color=WHITE, ha='center')
    x, y = st.X(b), float(st.Y(g))
    m = ease((t - s4 - 3.6) / 2.2)                      # the straightening
    far = ease((t - s4 - 5.6) / 1.6)
    l0, l1 = lerp(0.0, math.log(10), far), lerp(math.log(300), math.log(1e6), far)
    lx = np.linspace(l0, l1, 2400) if m > 0 else np.log(np.linspace(1, 300, 1600))
    xs = np.exp(lx)
    lin = (xs - 1) / 299
    pos = SL + (SR - SL) * ((1 - m) * np.minimum(lin, 1e3) + m * (lx - l0) / (l1 - l0)) if m < 1 else SL + (SR - SL) * (lx - l0) / (l1 - l0)
    K = 1.15 * 14.13 / 2 / math.sqrt(300)               # the first wave reaches 1.15 units at 300
    unit = (1 - m) * K * np.sqrt(xs) + m * 0.9 * 14.13 / 2
    rows = ease((t - s4 - 6.4) / 0.9)
    z = D()['zeros']
    y0 = lerp(lerp(MID, float(st.Y(z[0])), rows), MID, fall)
    size = 1 - 0.45 * rows
    # the envelope of this zero's wave
    env = 2 * np.exp((b - 0.5) * lx) / abs(complex(b, g)) * unit * size
    ec = YELLOW if B.on(4) else GREY
    for sg in (1, -1):
        xx, yy = clipped(pos, y0 + sg * env, 0.9, 8.3)
        ax.plot(xx, yy, color=ec, lw=1.8 if B.on(4) else 1.4, alpha=a * (0.35 + 0.5 * B.a(4)), ls='-' if B.on(4) else (0, (6, 5)), zorder=3)
    if B.on(4):
        ax.fill_between(pos, np.clip(y0 - env, 0.9, 8.3), np.clip(y0 + env, 0.9, 8.3), color=YELLOW, alpha=0.10 * a * B.a(4), lw=0, zorder=2)
        txt(ax, 9.9, 7.4, 'the square root', a * B.q(4, 0.8, 0.8) * (1 - ease((t - s4 - 3.5) / 0.6)), size=26, color=YELLOW, ha='center')
        txt(ax, 9.9, 7.4, 'measured in square roots', a * ease((t - s4 - 4.1) / 0.7) * (1 - rows), size=26, color=YELLOW, ha='center')
    xx, yy = clipped(pos, y0 + wave(lx, b, g) * unit * size, 0.9, 8.3)
    glow(ax, xx, yy, GOLD, a, lw=2.8 - 1.0 * rows, r=2, zorder=5)
    glowdot(ax, x, y, WHITE, a, ms=12 - 3 * rows)
    # what moves: height and pitch, then across and growth
    h1 = ease((t - s3 - 0.3) / 0.5) * (1 - ease((t - s3 - 0.49 * L3) / 0.4)) * a
    h2 = ease((t - s3 - 0.50 * L3) / 0.5) * (1 - ease((t - B.e(3) + 0.1) / 0.4)) * a
    if h1 > 0:
        for d in (1, -1):
            arrow(ax, x + 0.42, y + 0.05 * d, x + 0.42, y + 0.75 * d, h1, WHITE, lw=2.4, head=16)
        txt(ax, 9.9, 7.75, 'height: how fast it wiggles', h1, size=26, ha='center')
    if h2 > 0:
        for d in (1, -1):
            arrow(ax, x + 0.18 * d, y + 0.42, x + 0.85 * d, y + 0.42, h2, WHITE, lw=2.4, head=16)
        txt(ax, 9.9, 7.75, 'distance across: how fast it grows', h2, size=26, ha='center')
    # the other tones, each at its zero's height
    if rows > 0:
        for j in range(1, 6):
            on = ease((t - s4 - 6.3 - 0.18 * j) / 0.5) * a
            if on <= 0:
                continue
            yj = float(st.Y(z[j]))
            glowdot(ax, st.X(0.5), yj, WHITE, on, ms=9, r=2)
            yj = lerp(yj, MID, fall)
            e = 2 / z[j] * unit * size
            ax.fill_between(pos, yj - e, yj + e, color=YELLOW, alpha=0.10 * on, lw=0, zorder=2)
            ax.plot(pos, yj + wave(lx, 0.5, z[j]) * unit * size, color=GOLD, lw=1.4, alpha=on, zorder=4)


LEAN, FAR = 0.11, math.log(1e12)          # how far the pair leans, and how far out the corridor is followed


def scene_corridor(ax, t, B):
    """Beats 4 (end) to 7: the corridor, the pair leaving the line, the wall broken, the wall holding."""
    s4, s5, s6, s7 = B.s(4), B.s(5), B.s(6), B.s(7)
    a = ease((t - s4 - 8.5) / 0.9) * (1 - ease((t - B.e(7) + 0.5) / 0.6))
    if a <= 0:
        return
    z = D()['zeros']
    gm = (z[0] + z[1]) / 2
    L5 = B.e(5) - s5
    meet = keyed(t, [(s5 + 0.42 * L5, 0.0), (s5 + 0.66 * L5, 1.0), (s7 + 1.5, 1.0), (s7 + 2.6, 0.0)])
    d = keyed(t, [(s5 + 0.68 * L5, 0.0), (B.e(5), LEAN), (s7 + 0.2, LEAN), (s7 + 1.5, 0.0)])
    L6 = B.e(6) - s6
    l1 = keyed(t, [(s6 + 0.28 * L6, math.log(1e6)), (s6 + 0.74 * L6, FAR), (s7 + 3.2, FAR), (B.e(7), math.log(1e20))])
    UNIT = keyed(t, [(s6 + 0.1 * L6, 2.15), (s6 + 0.5 * L6, 1.2), (s7 + 0.8, 1.2), (s7 + 2.8, 2.0)])       # one square root, on screen
    l0 = math.log(20)
    n = 4200 if l1 < 14 else 7000
    lx, others = rest(l0, l1, n) if l1 in (math.log(1e6), FAR) else (np.linspace(l0, l1, n), None)
    if others is None:
        others = mean_wobble(lx, z[2:])
    pos = SL + (SR - SL) * (lx - l0) / (l1 - l0)
    lift = 1 - meet
    ga, gb = gm + (z[0] - gm) * lift, gm + (z[1] - gm) * lift
    if d > 0:
        pair = mean_wave(lx, 0.5 + d, gm) + mean_wave(lx, 0.5 - d, gm)
    else:
        pair = mean_wave(lx, 0.5, ga) + mean_wave(lx, 0.5, gb)
    tot = others + pair
    # walls
    same = B.q(7, 3.0, 1.0)
    out = np.nanmax(np.abs(tot)) > 1.0
    for sg in (1, -1):
        y = MID + sg * UNIT
        glow(ax, [SL, SR], [y, y], YELLOW, a * (0.55 + 0.45 * same), lw=2.0 + 1.6 * same, r=2 + int(2 * same), zorder=3)
    ax.fill_between([SL, SR], MID - UNIT, MID + UNIT, color=YELLOW, alpha=0.09 * a, lw=0, zorder=1)
    # the real primes, as far as the sieve went
    wx, wy = np.log(D()['wx']), D()['wy']
    wx, wy = wx[wx >= l0], wy[wx >= l0]
    real = 1 - ease((l1 - math.log(1e6)) / 1.5)
    if real > 0:
        ax.plot(SL + (SR - SL) * (wx - l0) / (l1 - l0), MID + UNIT * wy, color=BLUE, lw=3.4, alpha=a * real * 0.6, zorder=4)
    y = MID + UNIT * tot
    inside = np.where(np.abs(tot) <= 1.0, y, np.nan)
    ax.plot(pos, np.clip(y, 0.75, 8.25), color=RED, lw=1.5, alpha=a * (1.0 if out else 0.0), zorder=5)
    ax.plot(pos, inside, color=GOLD, lw=1.6 if l1 < 20 else 1.1, alpha=a, zorder=5.1)
    if out:
        ax.fill_between(pos, MID + UNIT, np.clip(np.maximum(y, MID + UNIT), 0, 8.25), color=RED, alpha=0.28 * a, lw=0, zorder=4.5)
        ax.fill_between(pos, MID - UNIT, np.clip(np.minimum(y, MID - UNIT), 0.75, 9), color=RED, alpha=0.28 * a, lw=0, zorder=4.5)
    # the sides mean something
    sides = B.win(6, 6) * a
    txt(ax, SL + 0.1, MID + UNIT + 0.42, 'too many primes', max(sides, B.q(5, 0.0, 0.8) * (1 - B.a(7)) * a), size=20, color=GREY)
    txt(ax, SL + 0.1, MID - UNIT - 0.42, 'too few', max(sides, B.q(5, 0.0, 0.8) * (1 - B.a(7)) * a), size=20, color=GREY)
    txt(ax, 10.0, MID - UNIT - 0.42, 'averaged over a short stretch', a * B.q(4, 9.0, 0.6) * (1 - B.q(6, 0.0, 0.8)), size=18, color=GREY, ha='center')
    # how far along
    for e in range(1, 21):
        p = SL + (SR - SL) * (e * math.log(10) - l0) / (l1 - l0)
        if p <= SR + 0.01 and e % 3 == 0:
            f = 1.0
            ax.plot([p, p], [1.02, 1.14], color=DIM, lw=1.2, alpha=a * f)
            name = {3: 'a thousand', 6: 'a million', 9: 'a billion', 12: 'a trillion', 18: 'a billion billion'}.get(e)
            if name:
                ax.text(min(p, SR), 0.84, name, color=GREY, fontsize=18, ha='right' if p > 14.3 else 'center', va='center', alpha=a * f)
    # the strip: both halves, so a pair off the line is four zeros
    g0 = keyed(t, [(s5 - 0.2, 0.0), (s5 + 1.2, -27.0)])
    g1 = keyed(t, [(s5 - 0.2, 40.0), (s5 + 1.2, 27.0)])
    st = Strip(0.95, 3.35, 1.15, 7.75, g0, g1)
    st.frame(ax, a, line=0.4 + 0.6 * same)
    if g0 < 0:
        ax.plot([st.x0, st.x1], [st.Y(0)] * 2, color=DIM, lw=1, alpha=a * ease(-g0 / 20), ls=(0, (4, 4)))
    for h in z[2:8]:
        st.dots(ax, [h, -h], a, ms=8)
    hot = ease(d / 0.02)
    for sg in (1, -1):
        if d > 0:
            st.dots(ax, sg * gm, a, b=0.5 + d, color=RED, ms=12, r=3)
            st.dots(ax, sg * gm, a, b=0.5 - d, color=PURPLE, ms=12, r=3)
        else:
            c = mix(WHITE, RED, 0.0)
            st.dots(ax, [sg * ga, sg * gb], a, color=c, ms=8 + 4 * B.q(5, 0.3 * L5, 0.6) * (1 - B.q(7, 2.4, 0.6)), r=2)
    if hot > 0:
        y = float(st.Y(gm))
        r = st.X(0.5 + d) - st.X(0.5)
        for (p, q) in (((-r, 0.22), (r, 0.22)), ((r, 0.22), (-r, 0.22))):
            ax.add_patch(mp.FancyArrowPatch((st.X(0.5) + p[0], y + p[1]), (st.X(0.5) + q[0], y + q[1]), arrowstyle='-|>', mutation_scale=13,
                                            lw=1.8, color=WHITE, alpha=a * hot, zorder=6,
                                            connectionstyle=f'arc3,rad={-0.55 if p[0] < 0 else 0.55}'))
        txt(ax, 2.15, 8.12, 'what if', a * hot, size=26, color=RED, ha='center')
    title = a * (1 - hot) * B.q(4, 8.4, 0.8)
    txt(ax, 2.15, 8.1, 'the zeros', title * (1 - ease(3 * same)), size=21, ha='center')
    txt(ax, 10.0, 7.45, 'every wave at once', a * B.q(4, 8.6, 0.8) * (1 - B.a(5, 0.6)), size=25, color=GOLD, ha='center')
    txt(ax, SR, MID - UNIT - 0.42, 'the primes', a * B.q(4, 8.6, 0.8) * real, size=22, color=BLUE, ha='right')
    if same > 0:
        u = ((t - s7 - 4.0) / 2.6) % 1.0
        if t > s7 + 4.0:
            f = a * math.sin(math.pi * u) ** 0.5
            glowdot(ax, st.X(0.5), lerp(st.y0, st.y1, u), YELLOW, f, ms=9, r=3, zorder=7)
            for sg in (1, -1):
                glowdot(ax, lerp(SL, SR, u), MID + sg * UNIT, YELLOW, f, ms=9, r=3, zorder=7)
        txt(ax, 2.15, 8.1, 'on the line', a * ease(2 * same - 1), size=22, color=YELLOW, ha='center')
        txt(ax, 10.0, 7.3, 'as even as they can be', a * same, size=28, color=YELLOW, ha='center')
        txt(ax, 10.0, 2.12, 'the square root, up to a factor that grows slower than any power', a * same, size=18, color=GREY, ha='center')
        ax.add_patch(mp.FancyArrowPatch((3.55, 8.12), (7.05, 7.5), arrowstyle='<|-|>', mutation_scale=18, lw=2.2, color=YELLOW,
                                        alpha=a * same, connectionstyle='arc3,rad=-0.12', zorder=6))
        txt(ax, 10.0, 1.5, 'proved', a * ease((t - B.e(7) + 1.9) / 0.6), size=30, color=GREEN, ha='center')


def scene_wall(ax, t, B):
    """Beat 8: seven number systems, each with its zeros on its own line and its primes in their corridor."""
    a = B.q(8, 0.0, 0.7) * (1 - B.q(9, -0.1, 0.6))
    if a <= 0:
        return
    d = D()
    L = B.e(8) - B.s(8)
    for k, (_, name) in enumerate(FIELDS):
        x0 = keyed(t, [(B.s(8) + 0.2, 0.95), (B.s(8) + 2.0, 0.62 + 2.14 * k)])
        ak = a * (1.0 if k == 0 else ease((t - B.s(8) - 0.5 - 0.22 * k) / 0.8))
        w = keyed(t, [(B.s(8) + 0.2, 2.4), (B.s(8) + 2.0, 1.86)])
        st = Strip(x0, x0 + w, 3.35, 7.95, 0, 30)
        st.frame(ax, ak, line=0.45 + 0.55 * B.q(8, 0.72 * L, 1.0), marks=False)
        z = d[f'z{k}']
        for j, h in enumerate(z):
            on = ease((t - B.s(8) - 1.2 - 0.12 * k - 2.2 * h / 30) / 0.35)
            if on > 0:
                glowdot(ax, st.X(0.5), float(st.Y(h)), WHITE, ak * on, ms=5.5, r=2)
        ax.text(x0 + w / 2, 1.30, name, color=WHITE if k else YELLOW, fontsize=19, ha='center', va='center', linespacing=1.0,
                alpha=ak * ease((t - B.s(8) - 1.5 - 0.1 * k) / 0.6))
        # the primes of this field in their corridor (its height: the field's degree, in square roots)
        n = {0: 1, 1: 2, 2: 2, 3: 2, 4: 3, 5: 4, 6: 4}[k]
        v, h = d[f'w{k}'], 0.42
        cx = np.linspace(x0, x0 + w, len(v))
        on = ease((t - B.s(8) - 1.0 - 0.2 * k) / 1.6)
        ax.fill_between([x0, x0 + w], 2.42 - h, 2.42 + h, color=YELLOW, alpha=0.10 * ak, lw=0)
        for sg in (1, -1):
            ax.plot([x0, x0 + w], [2.42 + sg * h] * 2, color=YELLOW, lw=1.3, alpha=0.7 * ak)
        fx, fy = partial(cx, 2.42 + h * np.clip(v / n, -1.05, 1.05), on)
        ax.plot(fx, fy, color=BLUE, lw=1.3, alpha=ak)


PC = {2: BLUE, 3: TEAL, 17: GOLD}


def scene_beads(ax, t, B):
    """Beat 9: multiplying pools the beads, adding makes a new one."""
    a = B.q(9, 0.4, 0.6)
    if a <= 0:
        return
    s = B.s(9)
    L = B.e(9) - s
    pool = ease((t - s - 1.5) / 1.0)
    add = ease((t - s - 0.56 * L) / 0.9)

    def bead(x, y, p, al=1.0, r=0.36):
        if al <= 0:
            return
        ax.add_patch(mp.Circle((x, y), r * 1.25, color=PC[p], alpha=0.16 * al * a, lw=0))
        ax.add_patch(mp.Circle((x, y), r, color=PC[p], alpha=al * a, lw=0))
        ax.text(x, y - 0.02, str(p), color=BG, fontsize=24, ha='center', va='center', alpha=al * a, weight='bold')

    for row, y, op in ((0, 6.1, r'$\times$'), (1, 2.9, r'$+$')):
        vis = 1.0 if row == 0 else ease((t - s - 0.42 * L) / 0.6)
        if vis <= 0:
            continue
        ax.text(5.45, y, op, color=WHITE, fontsize=40, ha='center', va='center', alpha=a * vis)
        ax.text(8.95, y, r'$=$', color=WHITE, fontsize=40, ha='center', va='center', alpha=a * vis * (pool if row == 0 else add))
        for j, p in enumerate((2, 2, 2, 3, 3)):
            x = (2.3 + 0.95 * j) if j < 3 else (6.65 + 0.95 * (j - 3))
            bead(x, y, p, vis)
            if row == 0 and pool > 0:
                bead(lerp(x, 10.2 + 0.95 * j, pool), y + 1.25 * math.sin(math.pi * pool), p, 1.0)
        ax.text(3.25, y - 0.82, '8', color=GREY, fontsize=26, ha='center', va='center', alpha=a * vis)
        ax.text(7.12, y - 0.82, '9', color=GREY, fontsize=26, ha='center', va='center', alpha=a * vis)
        if row == 0:
            ax.text(12.1, y - 0.82, '72', color=GREY, fontsize=26, ha='center', va='center', alpha=a * pool)
        elif add > 0:
            for r in (1.7, 1.35):
                ax.add_patch(mp.Circle((12.1, y), 0.5 * r * (1 + 0.25 * math.sin(3 * (t - s))), color=GOLD, alpha=0.10 * a * add, lw=0))
            bead(12.1, y, 17, add, r=0.5)


def draw(fig, t, B):
    ax = cam(fig)
    heading(ax, 'The Riemann hypothesis', B.a(0, 0.8) * (1 - ease((t - B.s(2) + 0.6) / 0.6)))
    if t < B.e(2) + 0.2:
        scene_stairs(ax, t, B)
    if B.s(3) - 0.2 < t < B.s(5):
        scene_one(ax, t, B)
    if B.s(4) + 7 < t < B.e(7) + 0.2:
        scene_corridor(ax, t, B)
    if B.s(8) - 0.1 < t < B.e(8) + 0.7:
        scene_wall(ax, t, B)
    if B.on(9):
        scene_beads(ax, t, B)
