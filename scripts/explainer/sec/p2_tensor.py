"""Tables pinned to the plane: a tensor is a relation between far-apart points.

A table of numbers has legs, one for each index. Pin the legs of the identity table to two points and the table is a wire: a demand that two
distant places hold the same letter. The code of the last section needs no wires at all: it is one small sign tile at each point, so it is
free however far the points are moved apart. What does cost something is agreement at a distance, and the test case is two thick wires
joining opposite corners of a square. The viewer should leave knowing WHY the crossing cannot be faked by one network of wires along the
sides (each corner has only so many strands to share out, so one of the two cuts runs short), that many fakes added together need
exponentially many copies, that a fair price must therefore charge the crossing more, and that the flat plane comes out of this.

Claims:
- a wire is the identity table, 1 where the two letters agree and 0 elsewhere -> Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Tensor
  (`wire`, `Layout.wire`); Alpöge's version is `w472680` (Ports/AlpogeZeros/AlpogeZeros/P/M64375.lean)
- joining two wires sums over the middle letter and leaves one wire (identity times identity) -> classical
- the code's sign table is the product of one 2 x 2 tile per bit -> Vendor/Whole/Dec12/OpenaiErh/CodeTensor.lean:43 `code_eq_tpow`
- each tile sits at its own point, no wire between points ("pure") -> CodeTensor.lean:55 `code_pure`
- a tensor made of such local pieces, entries of size at most 1, costs nothing in the plane price -> Ports/OpenaiErh/OAI/NumberTheory/
  ExtendedRiemannHypothesis/Price/Basic.lean:166 `val_pure_le_zero`, with `val_nonneg` (used together in
  Vendor/Whole/Dec25/PictureJoins/PriceMap.lean `priceVal_onePoint`)
- applying the code never raises a price; at every odd prime it leaves every price as it was -> CodeTensor.lean `price_walsh_le`,
  `price_walsh_eq_of_v_two`
- the crossing is the table with entry 1 where x0 = x2 and x1 = x3, letters of N bits at the four corners -> Ports/AlpogeZeros/AlpogeZeros/
  P/M32970.lean:11 `w747749`; OpenAI's is the same array, Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean:70
- a fake is a table at each corner and wires along the four sides, p bits on one pair of opposite sides and N - p on the other,
  so no corner has more strands than in the crossing (the budget is part of the statement: `width : u + v <= w`, PatchCrossing.lean:43) ->
  M32970.lean:14 `w737099`; PatchCrossing.lean:40 `Term` (u + v <= w)
- both wires of the crossing pass through either cut (rank 2^(2N)), the fake sends at most 2p through one cut and 2(N - p) through the
  other -> classical (rank of a flattening), drawn from p; checked on small cases
- a sum of fakes approximating the crossing needs more than 2^(d N) of them, for some d > 0 and infinitely many N -> `w423685 : w026558`
  (Ports/AlpogeZeros/AlpogeZeros/P/M91195.lean:9) and OpenAI's `NoCrossing` (PatchCrossing.lean:80, proved as `noCrossing` in
  ExtendedRiemannHypothesis/Price/TensorHeight.lean)
- the count of copies on screen, 2^((sqrt 2 - 1) N) rounded up, is a lower bound for EXACT sums over the rationals; it follows from the price
  laws (crossing 2 sqrt 2 N, each fake at most 2N, J copies add at most width times log J with width 2: Alpöge's `w375358`,
  M11015.lean) -> derived here, labelled "exact sums"; the theorem's own d is not named, and also covers approximate sums
- what "fair" says in beat 9 is the law for sums, `IsPrice.sup` with `IsPrice.mono` (Separation.lean:29: a sum of a few things costs at most the dearest); a price
  in the sense of the proof also adds up over tables set side by side (`IsPrice.mul`), which is not said. The three tables on screen really add up to the fourth
  (computed); their bars are schematic
- if thick copies of x are sums of few fakes made from y, no fair price charges x more than y -> `IsPrice.mono` (Transcendence/Tensor/Tropical/
  Separation.lean:29, with `Tx`, Trajectory.lean:146); if they are not, some fair price charges x more -> `Stable.compare` (Trajectory.lean:277), read
  backwards; for one exact fake that would be false (Separation.lean:431 weak_separate gives no strict inequality);
  fair prices as such always exist (the zero price, `isPrice_zero`, Separation.lean:129)
- a fair price that tells the crossing from the sides exists because the crossing cannot be faked: if every price let them pass for each
  other, there would be a cheap fake -> `w404808` and `w026558.w481863 : w026558 -> w219943` (P/M84683.lean:24, 75), `w219943` (P/M64375.lean:168:
  the two diagonals together cost more than either pair of opposite sides); OpenAI's `Square.tx`, `Square.crossingRule`, `nonTree`
  (Transcendence/Tensor/Tropical/Crossing.lean). The other direction is the price laws, `w457423` (P/M37296.lean)
- on a tree the crossing costs no more than the dearer pair of sides (the four-point condition) -> `NonTree`, WireGeometry/Defs.lean; classical;
  on the tree drawn the two lengths are equal, computed
- one price that is not tree-like gives prices whose distances are those of the flat plane -> `MetricResults.plane` (WireGeometry/Defs.lean,
  proved as `MetricResults.assemblyStep`); Alpöge: `w219943.w284285` (P/M16933.lean:14)
- the trunk opening into a rectangle is the tight span of four points; for the unit square its sides are sqrt 2 - 1 -> classical
Changed from the last cut: "at the prime two it costs one small notch per bit" was wrong (the price can only DROP there, by at most one bit
per point, `price_walsh_two_adic`); that line is gone. The node-and-legs diagram is replaced by a table that turns into a wire; the
code is shown as the product of its tiles, and free; the crossing and its cuts are new.
Changed 27 December (script edit): what a fair price is, said before it is used, with a picture of its own: a few tables, their sum, and a bar that stops at the dearest.
Refined: the sentence about fair prices is split in two steps; beads run along the strands to show what a cut lets through; the count of fakes
keeps growing to the end; every timing hangs on a word.
"""
from engine import cue as word_at
from kit import *

TITLE = 'Tables pinned to the plane'
BEATS = [
    "How can a ruler say anything about prime numbers? First you need something made of numbers that also has a shape.",
    ("Take a table. Its two sides are its legs. Choose a row on one leg, a column on the other, and read off the entry.", 0.4),
    ("This table says one only when the two letters match. So pin its legs to two distant points. "
     "The table has become a wire: a demand that two far-off places agree.", 1.0),
    ("Join two wires, and add up over every letter the middle could hold. Only one lets both ends agree, "
     "so the middle drops out, and you have one longer wire.", 0.2),
    ("Now our code. Its big table of signs looks tangled, but it is one small tile at each point. "
     "Every bit is handled where it stands.", 0.8),
    ("So the code is free, however far apart the points are.", 1.0),
    "What does cost something is agreement at a distance. Here are two thick wires, joining opposite corners of a square. They have to cross.",
    ("Could you fake that with wires along the sides? Slice the square. The crossing sends everything through, whichever way you cut. "
     "But give each corner no more strands than the crossing had, and it must share them out, so what one cut gains, the other loses.", 0.9),
    "Add up many fakes and you can repair the damage. But as the wires thicken, the number you need explodes. These proofs grow out of that theorem.",
    ("So put prices on tables. A price is fair if, whenever a few tables add up to a thing, it charges the thing no more than the dearest of them. "
     "And whenever a few won't do, some fair price does charge it more. So some fair price charges more for the crossing than for any of its fakes.", 0.7),
    ("On a tree, the diagonals would share the trunk with two of the sides, and cost no more. So the trunk has to open into a sheet, "
     "and out comes a price whose distances are those of the flat plane.", 1.0),
]

LET = 'abcd'
N = 6                     # strands in each thick wire
FAKE = PURPLE


def cue(B, i, frag):
    """The moment the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


# ------------------------------------------------------------------------------------------------- shared with the next two sections

class Stage:
    """The plane, seen from above (tilt 0) or at a slant; points are (x, y, height)."""

    def __init__(self, tilt=0.0, yaw=0.0, cx=8.0, cy=4.5, sc=1.0, persp=0.0):
        c, s = math.cos(yaw), math.sin(yaw)
        self.R = rot3(0.0, -tilt) @ np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]])
        self.cx, self.cy, self.sc, self.persp = cx, cy, sc, persp

    def __call__(self, x, y, z=0.0):
        x, y, z = np.broadcast_arrays(np.asarray(x, float), np.asarray(y, float), np.asarray(z, float))
        Q = np.stack([x, y, z], axis=-1) @ self.R.T
        f = 1.0 / (1.0 - self.persp * Q[..., 2])
        return self.cx + self.sc * Q[..., 0] * f, self.cy + self.sc * Q[..., 1] * f

    def scene(self):
        return Scene3(self.R, self.cx, self.cy, self.sc, self.persp)

    def grid(self, ax, a, half=8, step=1.0, color='#2a3650', reach=None, lw=1.0, zorder=0.5):
        """Grid lines that fade with the distance from the middle."""
        if a <= 0:
            return
        reach = reach or half
        k = np.arange(-half, half + 1e-9, step)
        u = np.linspace(-half, half, 41)
        segs, al = [], []
        for c in k:
            for X, Y in ((u, np.full_like(u, c)), (np.full_like(u, c), u)):
                px, py = self(X, Y)
                P = np.stack([px, py], axis=-1)
                segs.append(np.stack([P[:-1], P[1:]], axis=1))
                xm, ym = (X[1:] + X[:-1]) / 2, (Y[1:] + Y[:-1]) / 2
                al.append(np.clip(1.15 - np.hypot(xm, ym) / reach, 0, 1))
        al = np.concatenate(al)
        col = np.tile(np.append(rgb(color), 1.0), (len(al), 1))
        col[:, 3] = al * min(1, a)
        keep = al > 0.01
        ax.add_collection(LineCollection(np.concatenate(segs)[keep], colors=col[keep], linewidths=lw, zorder=zorder))

    def arc(self, p, q, h=0.0, n=40):
        """A curve from p to q in the plane, lifted to height h in the middle (n x 3)."""
        s = np.linspace(0, 1, n)
        return np.column_stack([p[0] + (q[0] - p[0]) * s, p[1] + (q[1] - p[1]) * s, 4 * h * s * (1 - s)])


def peg(ax, st, p, a, letter=None, color=WHITE, r=0.30, fs=22, zorder=8, face='#1a2233'):
    """A point of the plane with, if given, the letter it holds."""
    if a <= 0:
        return
    x, y = st(p[0], p[1])
    x, y = float(x), float(y)
    if letter is None:
        glowdot(ax, x, y, color, a, ms=9, zorder=zorder)
        return
    ax.add_patch(mp.Circle((x, y), r, fc=face, ec=color, lw=2.4, alpha=min(1, a), zorder=zorder))
    ax.text(x, y - 0.02, letter, fontsize=fs, color=color, ha='center', va='center_baseline', alpha=min(1, a), zorder=zorder + 0.1)


def bundle(p, q, n, gap, shrink=0.0):
    """n strands from p to q that fan out of p, run parallel and gather again at q: list of (k, 2) polylines."""
    p, q = np.asarray(p, float), np.asarray(q, float)
    L = np.linalg.norm(q - p)
    d = (q - p) / L
    m = np.array([-d[1], d[0]])
    s = np.concatenate([np.linspace(0, shrink, 9), np.linspace(L - shrink, L, 9)])
    w = np.concatenate([ease(np.linspace(0, 1, 9)), ease(np.linspace(1, 0, 9))])
    return [p + s[:, None] * d + (w * gap * (k - (n - 1) / 2))[:, None] * m for k in range(n)]


CORNER = np.array([[-1, 1], [1, 1], [1, -1], [-1, -1]], float)      # 0 1 / 3 2, in the order around the square


# ---------------------------------------------------------------------------------------------------------------- pieces

def table(ax, x0, y0, c, M, a, colors, lw=1.2, zorder=3, edge='#0d0f14'):
    """A matrix of cells, upper left corner at (x0, y0); colors(i, j) -> colour."""
    if a <= 0:
        return
    m, n = M.shape
    q, col = [], []
    for i in range(m):
        for j in range(n):
            x, y = x0 + j * c, y0 - i * c
            q.append([(x, y), (x + c, y), (x + c, y - c), (x, y - c)])
            col.append(np.append(rgb(colors(M[i, j])), min(1, a)))
    ax.add_collection(PolyCollection(q, facecolors=col, edgecolors=edge, linewidths=lw, zorder=zorder))


ONE, ZERO = GOLD, '#1d2536'
SIGN = {1: GOLD, -1: BLUE}


def id_color(v):
    return ONE if v else ZERO


def steps(u, seq, dt, t0=0.0):
    """The item of seq showing at time u, each held for dt seconds, and how long it has been there."""
    k = max(0, min(len(seq) - 1, int((u - t0) / dt)))
    return seq[k], (u - t0) - k * dt


def draw_open(ax, t, B):
    """Beat 0: the box of signs of the last section breaks up into loose primes; a ruler finds nothing to measure; they gather into a table."""
    a = 1 - at(t, B.s(1) - 0.05, 0.5)
    if a <= 0:
        return
    t_rule, t_need, t_shape = cue(B, 0, 'ruler') - 0.5, cue(B, 0, 'First you need') + 0.1, cue(B, 0, 'made of numbers') + 0.1
    ps = primes_upto(60)[:16]
    home = np.array([[2.6 + (i % 8) * 1.55 + 0.25 * math.sin(7.0 * i), 3.4 + 2.6 * (i // 8) + 0.55 * math.cos(3.1 * i)] for i in range(16)])
    br = ease((t - 0.45) / 1.2)
    if br < 1:                                                              # 8 x 8 signs with two legs, as the last section left them
        H = np.array([[-1 if bin(i & j).count('1') % 2 else 1 for j in range(8)] for i in range(8)])
        for (x0, x1) in ((5.7, 3.0), (10.3, 13.0)):
            glow(ax, [x0, x1], [4.4, 4.4], WHITE, 1 - ease(3 * br), lw=5, zorder=1.5)
            glowdot(ax, x1, 4.4, GOLD, 1 - ease(3 * br), ms=16)
        for i in range(8):
            for j in range(8):
                x, y = 8 + 0.6 * (j - 3.5), 4.4 - 0.6 * (i - 3.5)
                if i % 2 == 0 and j % 2 == 0:
                    q = home[4 * (i // 2) + j // 2]
                else:
                    q = np.array([8 + 2.6 * (x - 8), 4.4 + 2.2 * (y - 4.4)])
                x, y = lerp(x, q[0], br), lerp(y, q[1], br)
                ax.add_patch(mp.Rectangle((x - 0.28, y - 0.28), 0.56, 0.56, fc=SIGN[int(H[i, j])], ec='none', alpha=1 - br, zorder=3))
    g = ease((t - t_shape) / 1.5)
    c = 1.05
    x0, y0 = 8 - 2 * c, 4.6 + 2 * c
    na = ease((t - 0.9) / 0.7) * a
    for i in range(16):
        r, k = divmod(i, 4)
        tx, ty = x0 + (k + 0.5) * c, y0 - (r + 0.5) * c
        f = ease((g - 0.02 * i) / 0.66)
        x = lerp(home[i, 0] + 0.10 * math.sin(1.1 * t + i), tx, f)
        y = lerp(home[i, 1] + 0.10 * math.cos(0.9 * t + 2 * i), ty, f)
        n = 1 if r == k else 0
        if f > 0.02:
            ax.add_patch(mp.Rectangle((x - c / 2, y - c / 2), c, c, fc=id_color(n), ec=BG, lw=1.2, alpha=a * f, zorder=3))
        ax.text(x, y, str(ps[i]), fontsize=28, color=GREY, ha='center', va='center', alpha=na * (1 - ease(2 * f)), zorder=5)
        ax.text(x, y, str(n), fontsize=26, color=BG if n else GREY, ha='center', va='center', alpha=a * ease(2 * f - 1), zorder=5)
    # the ruler goes over the numbers and finds nothing to measure
    ra = a * at(t, t_rule, 0.4) * (1 - at(t, t_need, 0.6))
    if ra > 0:
        w = ease((t - t_rule) / (t_need + 0.4 - t_rule))
        rx = lerp(1.2, 9.2, w)
        rot = math.radians(lerp(16, -10, w))
        R = np.array([[math.cos(rot), -math.sin(rot)], [math.sin(rot), math.cos(rot)]])
        q = (np.array([[0, 0], [5.6, 0], [5.6, 0.62], [0, 0.62]]) @ R.T) + [rx, 4.5]
        ax.add_patch(mp.Polygon(q, closed=True, fc=YELLOW, ec='none', alpha=0.20 * ra, zorder=6))
        ax.add_patch(mp.Polygon(q, closed=True, fc='none', ec=YELLOW, lw=2, alpha=ra, zorder=6))
        for k in range(1, 28):
            h = 0.30 if k % 5 == 0 else 0.17
            s = (np.array([[0.2 * k, 0.62], [0.2 * k, 0.62 - h]]) @ R.T) + [rx, 4.5]
            ax.plot(s[:, 0], s[:, 1], color=YELLOW, lw=1.6, alpha=ra, zorder=6.1)


A_, B_ = (-3.9, -0.6), (3.9, 0.9)            # the two far points of the wire
M_ = (0.3, -2.2)


def legs_at(t, keys):
    """What a leg holds, moving from letter to letter: keys = [(time, letter), ...], each move 0.35 s."""
    v = keys[0][1]
    for t0, q in keys[1:]:
        v = v + (q - v) * ease((t - t0) / 0.35)
    return v


def draw_table_wire(ax, t, B):
    """Beats 1 to 3: the table and its legs, pulled apart into a wire; two wires joined."""
    a = B.q(1, -0.3, 0.6) * (1 - B.q(4, -0.4, 0.7))
    if a <= 0:
        return
    t_leg, t_row, t_col, t_read = [cue(B, 1, w) - 0.15 for w in ('Its two sides', 'a row', 'a column', 'read off')]
    t_mat, t_pin, t_wire = cue(B, 2, 'when the two') - 0.1, cue(B, 2, 'So pin') + 0.1, cue(B, 2, 'has become a wire') - 0.1
    f = ease((t - t_pin) / max(1.2, t_wire + 0.3 - t_pin))                  # legs fly to their points
    st = Stage(tilt=0.95, yaw=0.10 * math.sin(0.12 * t), cx=8, cy=4.3, sc=1.45, persp=0.035)
    st.grid(ax, a * f, half=9, reach=8.5)
    c0 = 1.05
    c = c0 * (1 - 0.94 * f)
    # what the two legs hold: first the row leg moves, then the column leg; then both look for a match
    e = B.e(2)
    ag = cue(B, 2, 'far-off places')
    va = legs_at(t, [(0, 3), (t_leg + 0.7, 0), (t_row + 0.1, 2), (t_mat - 0.6, 1), (t_mat + 0.9, 3), (t_wire + 0.6, 0), (e - 0.35, 1)])
    vb = legs_at(t, [(0, 3), (t_leg + 1.2, 0), (t_col + 0.1, 1), (t_mat + 0.3, 2), (t_mat + 1.2, 3), (t_wire + 1.1, 1), (ag, 2), (ag + 0.6, 0), (e - 0.35, 1)])
    ia, ib = int(round(va)), int(round(vb))
    same = abs(va - vb) < 0.05
    x0, y0 = 8 - 2 * c, 4.6 + 2 * c
    ka = (x0 - 2.0, y0 - (va + 0.5) * c)
    kb = (x0 + (vb + 0.5) * c, y0 + 1.35)
    pa, pb = [np.array(st(*p)).astype(float) for p in (A_, B_)]
    ea, eb = lerp(np.array(ka), pa, f), lerp(np.array(kb), pb, f)
    ta = a * (1 - ease((f - 0.55) / 0.4))
    if ta > 0:
        M = np.eye(4, dtype=int)
        table(ax, x0, y0, c, M, ta, id_color)
        for i in range(4):
            for j in range(4):
                if f < 0.25:
                    ax.text(x0 + (j + .5) * c, y0 - (i + .5) * c, str(M[i, j]), fontsize=26, color=BG if i == j else GREY, ha='center',
                            va='center', alpha=ta * (1 - 4 * f), zorder=4)
        off = 1 - ease(4 * f)
        s1, s2, s3 = [at(t, q, 0.35) * off * a for q in (t_row, t_col, t_read)]
        ax.add_patch(mp.Rectangle((x0, y0 - (va + 1) * c), 4 * c, c, fc=WHITE, ec='none', alpha=0.20 * s1, zorder=4))
        ax.add_patch(mp.Rectangle((x0 + vb * c, y0 - 4 * c), c, 4 * c, fc=WHITE, ec='none', alpha=0.20 * s2, zorder=4))
        ax.add_patch(mp.Rectangle((x0 + vb * c, y0 - (va + 1) * c), c, c, fc='none', ec=WHITE, lw=4, alpha=s3, zorder=5))
        # the entry read off
        txt(ax, 12.6, 4.6, '1' if same else '0', s3, size=64, color=GOLD if same else GREY, ha='center', slide=0)
        arrow(ax, x0 + 4 * c + 0.35, 4.6, 11.7, 4.6, s3 * 0.8, color=GREY, lw=2)
        lg = at(t, t_leg + 0.2, 0.5) * (1 - B.q(2, 0, 0.6))
        txt(ax, ka[0], ka[1] - 0.72, 'a leg', lg, size=24, color=GREY, ha='center', slide=0)
        txt(ax, kb[0] + 0.6, kb[1], 'a leg', lg, size=24, color=GREY, slide=0)
    # legs
    lit = GOLD if same else '#5a5238'
    la = a * at(t, t_leg, 0.5)
    if not B.on(3):
        if f < 1:
            mid = np.array([8.0, 4.6])
            j1 = np.array([x0, ka[1]]) * (1 - f) + mid * f
            j2 = np.array([kb[0], y0]) * (1 - f) + mid * f
            for p, q in ((ea, j1), (j2, eb)):
                glow(ax, [p[0], q[0]], [p[1], q[1]], mix(WHITE, lit, f), la, lw=3 + 2 * f, r=2, zorder=2.5)
        if f >= 1:
            P = st.arc(A_, B_, 0.0)
            X, Y = st(P[:, 0], P[:, 1], P[:, 2])
            glow(ax, X, Y, lit, la, lw=6 if same else 4, r=3 if same else 1, zorder=2.5)
        mx, my = lerp(8.0, float((pa[0] + pb[0]) / 2), f), lerp(4.6, float((pa[1] + pb[1]) / 2), f)
        aw = at(t, t_wire + 0.2, 0.4) * (1 - at(t, e - 0.5, 0.3)) * a
        txt(ax, mx, my + 0.85, 'they agree' if same else 'they differ', aw, size=30, color=GOLD if same else GREY, ha='center', slide=0)
    else:
        t0, t1, t2, t3 = B.s(3), cue(B, 3, 'add up') + 0.1, cue(B, 3, 'Only one') - 0.1, cue(B, 3, 'the middle drops') - 0.1
        step = (t2 - t1) / 4                                 # the middle tries its letters between t1 and t2
        bend = ease((t - t0) / 1.1) * (1 - ease((t - t3) / 1.3))
        gone = at(t, t3, 0.7)
        s0 = np.array([(A_[0] + B_[0]) / 2, (A_[1] + B_[1]) / 2])
        m = s0 + (np.array(M_) - s0) * bend
        k = int((t - t1) / step) if t1 <= t < t2 else (-1 if t < t1 else 4)
        im = max(0, min(k, 3))
        for (p, q) in ((A_, m), (m, B_)):
            X, Y = st([p[0], q[0]], [p[1], q[1]])
            ok = k == 4 or (k == -1 and t < t0 + 0.7) or (0 <= k < 4 and im == 1)    # dark until the middle letter agrees
            glow(ax, X, Y, GOLD if ok else '#5a5238', a, lw=6 if ok else 4, r=3 if ok else 1, zorder=2.5)
        show = at(t, t0 + 0.5, 0.5) * (1 - gone)
        peg(ax, st, m, a * show, LET[im if k != 4 else 1], color=GOLD if k == 4 or im == 1 else WHITE, r=0.34, fs=24)
        # the sum over the middle letter
        out = 1 - at(t, t3 + 0.5, 0.6)
        for q in range(4):
            on = at(t, t1 + q * step, 0.3) * out
            x = 5.6 + 1.6 * q
            hot = k == q or (k == 4 and q == 1)
            txt(ax, x, 7.45, LET[q], a * show, size=26, color=WHITE if hot else GREY, ha='center', slide=0)
            txt(ax, x, 6.72, '1' if q == 1 else '0', a * on, size=34, color=GOLD if q == 1 else GREY, ha='center')
            if q < 3:
                txt(ax, x + 0.8, 6.72, '+', a * at(t, t1 + (q + 1) * step, 0.3) * out, size=26, color=GREY, ha='center')
        txt(ax, 11.5, 6.72, '=  1', a * at(t, t2, 0.4) * out, size=34, color=GOLD, ha='left')
    la2 = a * at(t, t_leg + 0.1, 0.5)
    ecol = GOLD if (same and (B.on(2))) else WHITE
    for z, l in ((ea, ia), (eb, ib)):
        ax.add_patch(mp.Circle(z, 0.36, fc='#1a2233', ec=ecol, lw=2.6, alpha=la2, zorder=8))
        ax.text(z[0], z[1] - 0.02, LET[l], fontsize=26, color=ecol, ha='center', va='center_baseline', alpha=la2, zorder=9)


SITE3 = np.array([[-1.5, 0.9], [1.4, 1.1], [0.0, -1.3]])
WORD = [((0, 1, 1), (1, 0, 1)), ((1, 1, 1), (1, 0, 1)), ((1, 1, 0), (1, 1, 1)), ((1, 0, 1), (0, 1, 1)), ((1, 1, 1), (1, 1, 1))]


def quad(st, c, s, i, j, z=0.0):
    """Cell (i, j) of a 2 x 2 tile lying in the plane, centred on c, cell size s."""
    x = c[0] + (j - 1) * s
    y = c[1] + (1 - i) * s
    X, Y = st([x, x + s, x + s, x], [y, y, y - s, y - s], z)
    return np.column_stack([X, Y])


def draw_code(ax, t, B):
    """Beats 4 and 5: the code as one tile at each point, and free."""
    a = B.q(4, -0.2, 0.7) * (1 - B.q(6, -0.2, 0.7))
    if a <= 0:
        return
    t_big, t_tile, t_bit = B.s(4) + 0.2, cue(B, 4, 'it is one small') - 0.1, cue(B, 4, 'Every bit') - 0.2
    sl = B.q(5, -0.2, 1.1)                                    # the big table leaves, the plane takes the frame
    t_far = cue(B, 5, 'however far') - 0.2
    spread = 1 + 1.15 * at(t, t_far, max(1.0, B.e(5) - 0.3 - t_far))
    st = Stage(tilt=0.80, yaw=0.14 * math.sin(0.15 * t), cx=lerp(4.3, 7.2, sl), cy=lerp(4.2, 4.1, sl), sc=lerp(1.30, 1.12, sl), persp=0.03)
    st.grid(ax, a, half=9, reach=lerp(4.6, 8.0, sl))
    # the word being read
    (A, X), age = steps(t, WORD, (B.e(4) - t_bit) / 5, t_bit)
    read = at(t, t_bit, 0.4) * (1 - sl)
    s = 0.62
    order = np.argsort(-SITE3[:, 1])
    for k in order:
        ak = at(t, t_tile + 0.30 * k, 0.9)                    # each tile comes out of the big table and lands on its point
        c = SITE3[k] * spread + (np.array([5.0, 0.4]) - SITE3[k]) * (1 - ak)
        for i in range(2):
            for j in range(2):
                v = -1 if i * j else 1
                hot = read > 0.5 and (i, j) == (A[k], X[k])
                q = quad(st, c, s, i, j)
                dim = 0.42 if read > 0.5 and not hot else 0.95
                ax.add_patch(mp.Polygon(q, closed=True, fc=SIGN[v], ec=BG, lw=1.5, alpha=a * ak * dim, zorder=4))
                if hot:
                    ax.add_patch(mp.Polygon(q, closed=True, fc='none', ec=WHITE, lw=3, alpha=a * read, zorder=5))
    # the big table, doubled once for each tile
    H = np.array([[1, 1], [1, -1]])
    g = 0.95 * (1 - sl) * a
    x0, y0, W = 9.0, 7.3, 5.0
    M = np.array([[1]])
    for k in range(3):
        M2 = np.kron(M, H)
        fk = at(t, t_big + 0.7 * k, 0.6)
        if fk > 0:
            c = W / 8
            n = len(M2)
            table(ax, x0, y0, c, M2, g * fk, lambda v: SIGN[int(v)], lw=1.0, zorder=3 + 0.01 * k)
        M = M2
    if read > 0.02:
        r, q = A[0] * 4 + A[1] * 2 + A[2], X[0] * 4 + X[1] * 2 + X[2]
        c = W / 8
        ax.add_patch(mp.Rectangle((x0, y0 - (r + 1) * c), W, c, fc=WHITE, ec='none', alpha=0.13 * read * a, zorder=4))
        ax.add_patch(mp.Rectangle((x0 + q * c, y0 - W), c, W, fc=WHITE, ec='none', alpha=0.13 * read * a, zorder=4))
        ax.add_patch(mp.Rectangle((x0 + q * c, y0 - (r + 1) * c), c, c, fc='none', ec=WHITE, lw=3.5, alpha=read * a, zorder=5))
        # three signs, multiplied, are the big table's sign
        vs = [-1 if A[k] * X[k] else 1 for k in range(3)]
        for k in range(4):
            v = vs[k] if k < 3 else int(np.prod(vs))
            x = 9.35 + 1.25 * k
            ax.add_patch(mp.Rectangle((x - 0.30, 1.14), 0.60, 0.60, fc=SIGN[v], ec=WHITE if k == 3 else 'none', lw=2.5, alpha=read * a, zorder=5))
            ax.text(x, 1.44, '+' if v > 0 else '−', fontsize=26, color=BG, ha='center', va='center', alpha=read * a, zorder=6)
            if k < 3:
                ax.text(x + 0.62, 1.44, '×' if k < 2 else '=', fontsize=24, color=GREY, ha='center', va='center', alpha=read * a, zorder=6)
    # free against not free: a wire between two of the points, and two bars
    w = at(t, cue(B, 5, 'free') - 0.2, 0.6) * a
    if w > 0:
        p, q = SITE3[0] * spread, SITE3[1] * spread
        X_, Y_ = st(*[np.array([p[k], q[k]]) for k in (0, 1)])
        glow(ax, X_, Y_, GOLD, 0.95 * w, lw=5, r=2, zorder=3)
        d = float(np.hypot(*(p - q)))
        bx = 13.0
        for x, h, lab, col in ((bx, 0.62 * d, 'a wire', GOLD), (bx + 1.6, 0.0, 'the code', WHITE)):
            ax.plot([x - 0.42, x + 0.42], [2.0, 2.0], color=GREY, lw=2, alpha=w)
            ax.add_patch(mp.Rectangle((x - 0.32, 2.0), 0.64, h, color=TEAL, alpha=0.9 * w, zorder=4))
            txt(ax, x, 1.55, lab, w, size=23, color=col, ha='center', slide=0)
            if h == 0:
                txt(ax, x, 2.35, '0', w, size=26, color=TEAL, ha='center', slide=0)
        txt(ax, bx + 0.8, 7.0, 'cost', w, size=26, color=TEAL, ha='center', slide=0)


# ------------------------------------------------------------------------------------------------- the crossing and its fakes

SQ = dict(cx=5.6, cy=4.35, sc=2.45)                     # where the square stands for the cuts (seen from above)


def share(t, B):
    """How many of the N strands of each corner go along the top and the bottom."""
    t1, t2, t3 = cue(B, 7, 'share them out'), cue(B, 7, 'what one cut'), cue(B, 7, 'the other loses')
    return keyed(t, [(t1 - 0.2, N), (t2 - 0.3, N / 2), (t2 + 0.1, N / 2), (t3 + 0.1, 0), (t3 + 0.5, 0), (B.e(7) + 0.3, N / 2)])


def flow(ax, st, segs, t, alphas, color=WHITE, ms=6):
    """Beads running along the strands: what the wires carry from end to end."""
    X, Y, C = [], [], []
    for q, (s, al) in enumerate(zip(segs, alphas)):
        if al <= 0.02:
            continue
        d = np.concatenate([[0], np.cumsum(np.hypot(*np.diff(s, axis=0).T))])
        for f in (0.0, 0.5):
            u = (0.42 * t + f + 0.17 * q) % 1
            x, y = st(np.interp(u * d[-1], d, s[:, 0]), np.interp(u * d[-1], d, s[:, 1]))
            X.append(float(x))
            Y.append(float(y))
            C.append(np.append(rgb(color), min(1, al) * min(1, 6 * u, 6 * (1 - u))))
    if X:
        ax.scatter(X, Y, s=ms ** 2, c=C, edgecolors='none', zorder=4.5)


def strands(ax, st, segs, color, alphas, lw=3.0, zorder=3):
    ln, col = [], []
    for s, al in zip(segs, alphas):
        if al <= 0.01:
            continue
        x, y = st(s[:, 0], s[:, 1])
        ln.append(np.column_stack([x, y]))
        col.append(np.append(rgb(color), min(1, al)))
    if ln:
        ax.add_collection(LineCollection(ln, colors=[np.append(c[:3], c[3] * 0.18) for c in col], linewidths=lw * 2.6, zorder=zorder))
        ax.add_collection(LineCollection(ln, colors=col, linewidths=lw, zorder=zorder + 0.1, capstyle='round'))


GAP_ = 0.062


def crossing(ax, st, a, lw=3.0, n=N, colors=(GOLD, YELLOW), t=None):
    if t is not None:
        for i, j in ((1, 3), (0, 2)):
            flow(ax, st, bundle(CORNER[i], CORNER[j], n, GAP_, 0.60), t, [a] * n)
    strands(ax, st, bundle(CORNER[1], CORNER[3], n, GAP_, 0.60), colors[1], [a] * n, lw, zorder=3)
    strands(ax, st, bundle(CORNER[0], CORNER[2], n, GAP_, 0.60), colors[0], [a] * n, lw, zorder=3.4)


def sides(ax, st, a, p, lw=3.0, n=N, t=None):
    """p strands on the top and on the bottom side, n - p on the left and on the right."""
    for (i, j), k in (((0, 1), p), ((3, 2), p), ((1, 2), n - p), ((0, 3), n - p)):
        al = [a * min(1, max(0, k - q)) for q in range(n)]
        strands(ax, st, bundle(CORNER[i], CORNER[j], n, GAP_, 0.36), FAKE, al, lw)
        if t is not None:
            flow(ax, st, bundle(CORNER[i], CORNER[j], n, GAP_, 0.36), t, al)


def tally(ax, x, y, got, need, a, vertical=False, c=0.30, color=GOLD):
    """`need` slots, `got` of them filled."""
    for k in range(need):
        f = min(1, max(0, got - k))
        px, py = (x, y - (need - 1) * c / 2 + k * c) if vertical else (x - (need - 1) * c / 2 + k * c, y)
        ax.add_patch(mp.Rectangle((px - 0.42 * c, py - 0.42 * c), 0.84 * c, 0.84 * c, fc='none', ec=RED if f < 0.5 else color, lw=1.6,
                                  alpha=a * (0.9 if f < 0.5 else 1), zorder=6))
        ax.add_patch(mp.Rectangle((px - 0.42 * c, py - 0.42 * c), 0.84 * c, 0.84 * c, fc=color, ec='none', alpha=a * f, zorder=6))


def draw_crossing(ax, t, B):
    """Beats 6 and 7: two wires through each other; the two cuts."""
    a = B.q(6, -0.1, 0.7) * (1 - B.q(8, 0.0, 0.9))
    if a <= 0:
        return
    t_side, t_cut, t_way, t_give = [cue(B, 7, w) - 0.15 for w in ('wires along', 'Slice the', 'whichever way', 'But give')]
    t_w = cue(B, 6, 'two thick wires') - 0.15
    dn = at(t, cue(B, 6, 'They have to cross') + 0.2, 1.5)                                       # the camera rises until it looks straight down
    st = Stage(tilt=1.02 * (1 - dn), yaw=(0.55 - 0.16 * B.u(6)) * (1 - dn), cx=lerp(8, SQ['cx'], dn), cy=lerp(4.1, SQ['cy'], dn),
               sc=lerp(3.0, SQ['sc'], dn), persp=0.05 * (1 - dn))
    st.grid(ax, a, half=4, step=0.5, reach=lerp(3.6, 2.2, dn))
    grow = [at(t, t_w, 1.3), at(t, t_w + 0.9, 1.3)]
    if dn < 1:
        S = st.scene()
        for (i, j), h, col, g in (((1, 3), 0.10, YELLOW, grow[1]), ((0, 2), 0.55, GOLD, grow[0])):
            if g > 0.02:
                P = st.arc(CORNER[i], CORNER[j], h * (1 - dn), n=46)
                m = max(3, int(g * 46))
                for off in range(N):
                    th = 2 * math.pi * off / N
                    d = (CORNER[j] - CORNER[i]) / np.linalg.norm(CORNER[j] - CORNER[i])
                    pinch = np.sin(np.linspace(0, math.pi, 46)) ** 0.4
                    Q = P + 0.085 * pinch[:, None] * (np.array([-d[1], d[0], 0]) * math.cos(th) + np.array([0, 0, 1]) * (1 + math.sin(th)))
                    S.tube(Q[:m], 0.030, col, a=a * (1 - dn), sides=6, closed=False)
        S.draw(ax, zorder=4)
    fk = at(t, t_side, 0.6) * (1 - at(t, t_cut, 0.4)) + at(t, t_give, 0.6)      # the fake: proposed, then tested
    real = dn * (1 - 0.88 * at(t, t_give - 0.1, 0.7)) * (1 - 0.6 * at(t, t_side, 0.6) * (1 - at(t, t_cut, 0.4)))
    if B.on(7) or dn > 0:
        crossing(ax, st, a * real, t=t)
        if fk > 0:
            sides(ax, st, a * min(1, fk), share(t, B), t=t)
    names = [B.q(6, 0.1 + 0.35 * k, 0.6) for k in range(4)]
    for k in range(4):
        peg(ax, st, CORNER[k], a * names[k], 'xyxy'[k] if dn < 0.5 else None, color=(GOLD, YELLOW, GOLD, YELLOW)[k], r=0.36, fs=26)
    # the cuts
    c1, c2 = at(t, t_cut + 0.1, 0.6), at(t, t_way, 0.6)
    if c1 > 0:
        cx, cy, s = SQ['cx'], SQ['cy'], SQ['sc']
        p = share(t, B)
        test = at(t, t_give, 0.7)
        g1, g2 = lerp(2 * N, 2 * p, test), lerp(2 * N, 2 * (N - p), test)
        col = mix(GOLD, FAKE, test)
        ax.plot([cx, cx], [cy - 1.42 * s * c1, cy + 1.42 * s * c1], color=WHITE, lw=2.4, ls=(0, (4, 3)), alpha=a * c1, zorder=5)
        ax.plot([cx - 1.42 * s * c2, cx + 1.42 * s * c2], [cy, cy], color=WHITE, lw=2.4, ls=(0, (4, 3)), alpha=a * c2, zorder=5)
        for y, f, g, lab in ((6.2, c1, g1, 'through the upright cut'), (3.2, c2, g2, 'through the level cut')):
            txt(ax, 12.4, y + 0.75, lab, a * f, size=24, color=GREY, ha='center')
            tally(ax, 12.4, y, g, 2 * N, a * f, c=0.42, color=col)
        lab = 'the crossing' if test < 0.5 else 'wires along the sides'
        txt(ax, 12.4, 7.9, lab, a * c1 * abs(2 * test - 1), size=28, color=GOLD if test < 0.5 else FAKE, ha='center', slide=0)


def draw_many(ax, t, B):
    """Beat 8: fakes added together; how many an exact sum needs, at least, as the wires thicken."""
    a = B.q(8, 0.2, 0.8) * (1 - B.q(9, -0.2, 0.7))
    if a <= 0:
        return
    t_th = cue(B, 8, 'But as the') - 0.1
    n = keyed(t, [(B.s(8) + 0.4, 2.0), (t_th, 6.0), (B.e(8) - 0.6, 24.0)])
    n = float(int(n + 1e-6))
    J = max(1, math.ceil(2 ** ((math.sqrt(2) - 1) * n) - 1e-9))
    out = 0.0
    # the crossing on the left, thickening
    st = Stage(cx=SQ_C[0], cy=SQ_C[1], sc=SQ_H)
    st.grid(ax, a * 0.8, half=2, step=0.5, reach=1.9)
    lw = 1.3
    for (i, j), col, z in (((1, 3), YELLOW, 3), ((0, 2), GOLD, 3.4)):
        m = int(math.ceil(n))
        strands(ax, st, bundle(CORNER[i], CORNER[j], m, 0.027, 0.85), col, [a * min(1, max(0, n - q)) for q in range(m)], lw, zorder=z)
    for k in range(4):
        peg(ax, st, CORNER[k], a, None, color=(GOLD, YELLOW, GOLD, YELLOW)[k])
    txt(ax, 6.1, 4.4, '=', a * (1 - out), size=44, color=GREY, ha='center', slide=0)
    # the fakes on the right: J little squares in a block that shrinks to keep them all in view
    x0, x1, y0, y1 = 7.0, 15.2, 1.5, 7.6
    cols = max(1, math.ceil(math.sqrt((J + 1) * (x1 - x0) / (y1 - y0))))     # one cell more, for the "and so on"
    c = min((x1 - x0) / cols, (y1 - y0) / math.ceil((J + 1) / cols))
    rng = np.random.default_rng(1)
    seg, col = [], []
    for k in range(J):
        r, q = divmod(k, cols)
        p = rng.uniform(0.12, 0.88)
        mx, my = x0 + (q + 0.5) * c + ((x1 - x0) - cols * c) / 2, y1 - (r + 0.5) * c
        h = 0.30 * c
        P = CORNER * h + [mx, my]
        for (i, j), w in (((0, 1), p), ((3, 2), p), ((1, 2), 1 - p), ((0, 3), 1 - p)):
            seg.append(P[[i, j]])
            col.append(np.append(rgb(FAKE), (0.25 + 0.75 * w) * a * (1 - 0.75 * out)))
    lw = np.clip(4.2 * c, 1.2, 5)
    ax.add_collection(LineCollection(seg, colors=col, linewidths=lw, zorder=3, capstyle='round'))
    r, q = divmod(J, cols)                                                 # J is only a lower bound, so the sum goes on
    ax.text(x0 + q * c + ((x1 - x0) - cols * c) / 2 + 0.06, y1 - (r + 0.5) * c, '+ …', fontsize=28, color=WHITE, ha='left', va='center', alpha=a, zorder=6)
    if c > 0.9:
        for k in range(J - 1):
            r, q = divmod(k, cols)
            if q < cols - 1:
                ax.text(x0 + (q + 1) * c + ((x1 - x0) - cols * c) / 2, y1 - (r + 0.5) * c, '+', fontsize=26, color=GREY, ha='center', va='center',
                        alpha=a, zorder=4)
    txt(ax, 3.4, 1.55, f'wires {n:.0f} strands thick', a, size=24, color=GOLD, ha='center', slide=0)
    txt(ax, 11.1, 0.98, f'at least {J} fakes  (exact sums)', a * (1 - out), size=24, color=FAKE, ha='center', slide=0)


# ------------------------------------------------------------------------------------- a fair price, and the plane that comes out of it

def ribbon(ax, p, q, w, a, color=TEAL, zorder=2, al=0.45):
    """The paint a wire of width w needs between p and q."""
    p, q = np.asarray(p, float), np.asarray(q, float)
    d = (q - p) / (np.linalg.norm(q - p) + 1e-12)
    m = np.array([-d[1], d[0]]) * w / 2
    ax.add_patch(mp.Polygon([p + m, q + m, q - m, p - m], closed=True, fc=color, ec='none', alpha=al * min(1, max(0, a)), zorder=zorder))


FAKE2 = mix(PURPLE, WHITE, 0.45)
SQ_H, SQ_C = 1.5, np.array([3.4, 4.4])


TAB = [np.array(m) for m in (                                              # three tables and what they add up to: every lit place of the sum comes from one of them
    [[1, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]])]
PRICE = (1.35, 2.45, 0.85)                                                 # schematic; the second is the dearest


def draw_fair(ax, t, B):
    """The first half of beat 9: a few tables add up to a thing, and a fair price never charges the thing more than the dearest of them."""
    t_put, t_few, t_add, t_thing, t_dear, t_out = [cue(B, 9, w) - 0.1 for w in ('put prices', 'a few tables', 'add up to', 'it charges', 'the dearest', 'And whenever')]
    a = at(t, t_put - 0.3, 0.6) * (1 - at(t, t_out - 0.2, 0.5))
    if a <= 0:
        return
    xs, y0, c = (7.35, 9.45, 11.55, 14.25), 1.75, 0.38
    cols = (BLUE, PINK, GREEN)
    go = ease((t - t_add + 0.1) / 1.2)                                     # copies of the three slide together into the sum
    for k, (x, M, p) in enumerate(zip(xs, TAB, PRICE)):
        f = at(t, t_put - 0.1 + 0.25 * k, 0.5) * a
        hot = math.sin(math.pi * min(1, max(0, (t - t_few - 0.12 * k) / 0.8)))
        for moving in (False, True):
            if moving and not 0 < go <= 1:
                continue
            X = lerp(x, xs[3], go) if moving else x
            for i in range(4):
                for j in range(4):
                    on = M[i][j]
                    if moving and not on:
                        continue
                    ax.add_patch(mp.Rectangle((X + (j - 2) * c, 6.15 + (1 - i) * c), 0.90 * c, 0.90 * c, fc=cols[k] if on else '#232b3b', ec='none', alpha=f, zorder=5 if moving else 4))
        h = p * at(t, t_put + 0.3 + 0.25 * k, 0.7)
        dear = at(t, t_dear, 0.4) * (k == 1)
        ax.add_patch(mp.Rectangle((x - 0.42, y0), 0.84, h, fc=mix(TEAL, YELLOW, dear), ec=WHITE if hot > 0.05 else 'none', lw=3 * hot, alpha=0.9 * f, zorder=4))
        if k < 2:
            txt(ax, (x + xs[k + 1]) / 2, 6.34, '+', f, size=34, color=GREY, ha='center', slide=0)
    q = a * at(t, t_add, 0.6)
    txt(ax, (xs[2] + xs[3]) / 2 + 0.02, 6.34, '=', q, size=34, color=GREY, ha='center', slide=0)
    for i in range(4):
        for j in range(4):
            ax.add_patch(mp.Rectangle((xs[3] + (j - 2) * c, 6.15 + (1 - i) * c), 0.90 * c, 0.90 * c, fc='#232b3b', ec='none', alpha=q, zorder=3.5))
    ax.plot([6.6, 15.2], [y0, y0], color=GREY, lw=2, alpha=a)
    txt(ax, 6.6, y0 - 0.42, 'prices', a, size=24, color=TEAL, slide=0)
    txt(ax, 15.2, y0 - 0.42, 'schematic', a, size=20, color=GREY, ha='right', slide=0)
    # the thing's own bar pushes up against the dearest, and may not pass
    u = t - t_thing
    if u > 0:
        h = PRICE[1] * min(1.0, ease(u / 1.1)) * (1 - 0.16 * abs(math.sin(2.2 * max(0.0, u - 1.1))))
        ax.add_patch(mp.Rectangle((xs[3] - 0.42, y0), 0.84, h, fc=TEAL, ec='none', alpha=0.9 * a, zorder=4))
        m = at(t, t_thing + 0.3, 0.6)
        ax.plot([xs[1] - 0.42, lerp(xs[1], 15.1, m)], [y0 + PRICE[1] + 0.03] * 2, color=YELLOW, lw=2.6, ls=(0, (4, 3)), alpha=a * m, zorder=6)
    txt(ax, 11.6, y0 + PRICE[1] + 0.42, 'no more than the dearest', a * at(t, t_dear, 0.4), size=26, color=YELLOW, ha='center', slide=0)


def draw_square(ax, t, B):
    """Beat 9: if every fair price took the crossing for a fake, one could be swapped for the other; none can, so a price tells them apart."""
    a = B.q(9, 0.0, 0.8) * (1 - B.q(10, -0.2, 0.7))
    if a <= 0:
        return
    t_ask, t_more, t_so = cue(B, 9, 'And whenever') - 0.1, cue(B, 9, 'some fair price does') - 0.1, cue(B, 9, 'So some') - 0.1
    t_f = t_ask + 0.45
    draw_fair(ax, t, B)
    h, C = SQ_H, SQ_C
    V = CORNER * h + C
    st = Stage(cx=C[0], cy=C[1], sc=h)
    st.grid(ax, a, half=2, step=0.5, reach=1.9)
    g = 0.115                                                              # one strand's share of the paint
    p = 3 + 2.2 * math.sin(0.9 * (t - B.s(9)))                             # which fake does not matter: the strip is always N thick
    x0, yc, yf = 6.8, 5.75, 3.05
    s, d = 2 * h, 2 * h * math.sqrt(2)
    fly = ease((t - t_f) / 1.2)
    here = at(t, B.s(9) + 0.3, 1.0)                                        # on the square the fake lies ready beside the crossing
    # the fake: top and bottom make a strip p thick, left and right a strip N - p thick; together always N thick and two sides long
    for (i, j), slot, top in (((0, 1), 0, True), ((3, 2), 1, True), ((0, 3), 0, False), ((1, 2), 1, False)):
        w = (p if top else N - p) * g
        ribbon(ax, V[i], V[j], w, a * here, color=FAKE if top else FAKE2, al=0.85)
        yy = yf + N * g / 2 - w / 2 if top else yf - N * g / 2 + w / 2
        P0, P1_ = np.array([x0 + slot * s, yy]), np.array([x0 + (slot + 1) * s, yy])
        q0, q1 = lerp(V[i], P0, fly), lerp(V[j], P1_, fly)
        ribbon(ax, q0, q1, w * 0.97, a * ease(3 * fly), color=FAKE if top else FAKE2, al=0.95, zorder=4)
    ax.plot([x0 + s] * 2, [yf - N * g / 2, yf + N * g / 2], color=BG, lw=2.5, alpha=a * fly, zorder=5)
    txt(ax, x0, yf - 0.85, 'the fake', a * fly, size=26, color=FAKE, slide=0)
    # the crossing: two diagonals
    fd = ease((t - t_ask + 0.05) / 1.2)
    d = lerp(s, d, at(t, t_more + 0.2, 1.2))                             # the same length as the fake, until a price tells them apart
    for (i, j), slot, col in (((0, 2), 0, GOLD), ((1, 3), 1, YELLOW)):
        ribbon(ax, V[i], V[j], N * g, a, color=col, al=0.55 + 0.35 * math.sin(math.pi * min(1, max(0, (t - t_so) / 1.6))), zorder=1.5)
        P0, P1_ = np.array([x0 + slot * d, yc]), np.array([x0 + (slot + 1) * d, yc])
        ribbon(ax, lerp(V[i], P0, fd), lerp(V[j], P1_, fd), N * g * 0.98, a * ease(3 * fd), color=col, al=0.95, zorder=4)
    txt(ax, x0, yc + 0.85, 'the crossing', a * fd, size=26, color=GOLD, slide=0)
    m = at(t, t_more + 1.0, 0.6) * a
    q = at(t, t_ask + 0.9, 0.4) * (1 - at(t, t_more + 0.2, 0.4)) * a
    txt(ax, x0 + s, (yc + yf) / 2, 'a few fakes won\'t do', q, size=26, color=WHITE, ha='center', slide=0)
    if m > 0:
        for x in (x0 + 2 * s, x0 + 2 * d):
            ax.plot([x, x], [yf - 0.55, yc + 0.5], color=WHITE, lw=1.8, ls=(0, (4, 3)), alpha=m, zorder=6)
        arrow(ax, x0 + s + d, 4.4, x0 + 2 * d, 4.4, m, color=WHITE)
        arrow(ax, x0 + s + d, 4.4, x0 + 2 * s, 4.4, m, color=WHITE)
        txt(ax, x0 + 2 * s - 0.2, 4.4, 'some fair price charges the crossing more', m, size=24, color=WHITE, ha='right', slide=0)
    for k in range(4):
        if not B.on(10):                                                   # from there on the corners belong to the tree
            glowdot(ax, V[k, 0], V[k, 1], (GOLD, YELLOW, GOLD, YELLOW)[k], B.q(9, 0.0, 0.8), ms=13, zorder=7)


LEAF = np.array([[-1, 1], [1, 1], [1, -1], [-1, -1]], float)


def draw_tree(ax, t, B):
    """Four leaves on a trunk; the trunk opens into a rectangle (the tight span of four points), and the rectangle into a plane."""
    a = B.q(10, 0.0, 0.3)
    if a <= 0:
        return
    t_d, t_s, t_no = cue(B, 10, 'the diagonals') - 0.1, cue(B, 10, 'two of the sides') - 0.3, cue(B, 10, 'cost no more') - 0.1
    t_op, t_bl, t_fl = cue(B, 10, 'has to open') - 0.1, cue(B, 10, 'and out comes') - 0.3, cue(B, 10, 'whose distances') - 0.1
    u, v = B.u(10), t - t_op                                               # the tree, then (v) the sheet
    op = ease(v / 1.3)                                                     # the trunk opens
    bl = at(t, t_bl, 1.8)                                                  # and the sheet spreads
    k = 2.35
    tw = lerp(1.15, 0.72, op)                                              # half the trunk
    th = 0.72 * op
    st = Stage(tilt=1.0 * bl, yaw=0.28 * bl * math.sin(0.25 * v), cx=8, cy=lerp(4.75, 4.2, bl), sc=lerp(1, 1.15, bl), persp=0.03 * bl)
    leaf = LEAF * [k, 0.88 * k]
    node_ = LEAF * [tw, 1] * [1, th]
    grow = ease((u - 0.2) / 1.1)
    fl = at(t, t_fl, 1.5)
    # the plane
    if bl > 0:
        st.grid(ax, a * bl, half=10, step=0.72 * 1.0, reach=1 + 9.5 * bl, color='#2f6f66', lw=1.3)
    if op > 0:
        X, Y = st(*(node_ * (1 + 0.0 * bl)).T)
        ax.fill(X, Y, color=TEAL, alpha=0.32 * op * a * (1 - 0.8 * fl), zorder=1)
        ax.plot(np.append(X, X[0]), np.append(Y, Y[0]), color=TEAL, lw=4, alpha=op * a * (1 - bl) ** 0.7, zorder=3)
    ta = a * grow
    bad = at(t, t_no, 0.4) * (1 - at(t, t_op - 0.3, 0.5))                  # so it is no home for the price: the trunk shakes red
    if op < 1:
        X, Y = st([-tw, tw], [0, 0])
        Y = Y + 0.05 * bad * math.sin(30 * t)
        ax.plot(X, Y, color=mix(TEAL, RED, bad), lw=9 + 12 * bad, alpha=ta * (1 - op), solid_capstyle='round', zorder=2)
    for i in range(4):
        q = lerp(node_[i], leaf[i], grow)
        X, Y = st([node_[i, 0], q[0]], [node_[i, 1], q[1]])
        ax.plot(X, Y, color=TEAL, lw=9, alpha=ta * (1 - bl), solid_capstyle='round', zorder=2)
    # the diagonals run along the trunk; so do two of the sides
    r1 = at(t, t_d, 1.3) * (1 - at(t, t_op - 0.5, 0.6))
    r2 = at(t, t_s, 1.2) * (1 - at(t, t_op - 0.5, 0.6))
    for (i, j), off, col, r in (((0, 2), 0.13, GOLD, r1), ((1, 3), 0.045, YELLOW, r1), ((0, 1), 0.215, FAKE, r2), ((3, 2), -0.13, FAKE, r2)):
        if r <= 0:
            continue
        si = off if LEAF[i, 1] > 0 else off
        path = np.array([leaf[i], [math.copysign(tw, leaf[i, 0]), 0], [math.copysign(tw, leaf[j, 0]), 0], leaf[j]])
        path = path + [0, si]
        x, y = partial(path[:, 0], path[:, 1], r)
        X, Y = st(x, y)
        ax.plot(X, Y, color=col, lw=4, alpha=a * min(1, 4 * r), zorder=4, solid_joinstyle='round', solid_capstyle='round')
    # their lengths, laid out: two arms, trunk, two arms, trunk
    arm = float(np.hypot(*(leaf[1] - [tw, 0]))) if op < 0.02 else 0
    if op < 0.02:
        tot = 4 * arm + 4 * tw
        ku = 8.6 / tot
        for y, col, r, lab in ((1.72, GOLD, r1, 'the crossing'), (1.08, FAKE, r2, 'two of the sides')):
            ax.add_patch(mp.Rectangle((5.4, y - 0.19), ku * tot * r, 0.38, fc=col, ec='none', alpha=0.95 * a * min(1, 3 * r), zorder=5))
            txt(ax, 5.2, y, lab, a * min(1, 2 * r), size=24, color=col, ha='right', slide=0)
    # in the sheet the diagonals are the long way: straight lines in the plane
    if fl > 0:
        for (i, j), col in (((0, 2), GOLD), ((1, 3), YELLOW)):
            X, Y = st(*np.array([LEAF[i], LEAF[j]]).T * 2.16 * [[1], [1]])
            x, y = partial(X, Y, fl)
            glow(ax, x, y, col, a, lw=5, r=3, zorder=5)
        for i in range(4):
            j = (i + 1) % 4
            X, Y = st(*np.array([LEAF[i], LEAF[j]]).T * 2.16)
            ax.plot(*partial(X, Y, fl), color=FAKE, lw=4, alpha=0.9 * a, zorder=4)
    for i in range(4):
        q = lerp(leaf[i], LEAF[i] * 2.16, bl)
        X, Y = st(*q)
        X, Y = lerp(CORNER[i] * SQ_H + SQ_C, np.array([float(X), float(Y)]), ease(u / 1.1))
        glowdot(ax, X, Y, (GOLD, YELLOW, GOLD, YELLOW)[i], 1.0, ms=13, zorder=8)
    txt(ax, 8, 7.75, 'prices along a tree', a * grow * (1 - ease(v / 0.6)), size=28, color=TEAL, ha='center', slide=0)
    txt(ax, 8, 8.0, 'the flat plane', a * at(t, cue(B, 10, 'the flat plane') - 0.1, 0.5), size=30, color=TEAL, ha='center', slide=0)


def draw(fig, t, B):
    ax = world(fig)
    draw_open(ax, t, B)
    draw_table_wire(ax, t, B)
    draw_code(ax, t, B)
    draw_crossing(ax, t, B)
    draw_many(ax, t, B)
    draw_square(ax, t, B)
    draw_tree(ax, t, B)
    heading(ax, TITLE, B.a(0, 0.8) * (1 - B.q(2, 0, 0.8)))
