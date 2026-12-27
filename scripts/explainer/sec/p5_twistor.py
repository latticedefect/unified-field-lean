"""Light first: Penrose's twistors, one function on the rays of light, and everything a spinning hole does read off it.

The idea: a point of space is a sphere of rays, so a function on rays is, at every place, a function on a sphere. Where it is zero it picks rays; how steeply it
leaves zero there is the complex distance from the hole; and one over it, summed along a loop that keeps the two picked rays apart, is one over that slope. The sum
solves Dirac's equation because each ray's share belongs to the ray. The viewer should come away having seen the sum stay put while the loop bends, the slope go flat
where the two rays meet (the ring), and the sum turn into electricity and gravity when the function is squared and cubed.

Claims (T = theorem of the tree; DT = Vendor/Whole/Dec26/DiracTwistor, PT = Vendor/Whole/Dec25/PenroseTwistor/KerrTwistor.lean):
- a point is the sphere of the rays through it; two points have a ray in common exactly when their interval is zero
  -> T Vendor/Whole/Dec25/PositiveGeometry/PenroseLightCone.lean share_ray_iff, bracket_eq_interval. Drawn: the gap between the two spheres is the
  interval of the two events beside them; that the space of rays is drawn as a plane with round spheres in it -> schematic drawing, said on screen
- a function of the ray, set to zero, gives rays that are straight and do not shear -> T PT:55 kerr_theorem (the easy half of Kerr's theorem; that the two
  derivatives are "straight" and "no shear" is Newman and Penrose's reading)
- a simple (linear) function picks one ray through every place: Robinson's congruence, its rays through one flat disc at one moment -> C (computed:
  Y = (i - z)/(x - i y)). Two of its rays never meet, since every event is on one only; a small round bundle stays round -> T PT:55 kerr_theorem, with the
  reading above; the yellow ring is computed from the rays themselves, seen across its middle ray (out of round by the ring's finite size only)
- the next simplest (this quadratic) picks two: the two special families of light of a spinning hole, one going in, one leaving -> T PT kerr_shear_free, quadric_roots;
  DT/RotorSpinor.lean kerr_rotor_rel (the outgoing one is the null vector of the tree's vacuum metric). Drawn with the mass switched off:
  straight lines on the hyperboloids of the spheroidal angle, all through the ring's disc
- without spin the two are opposite, with spin they lean together -> T DT/RotorSpinor.lean kerr_two_rotors, kerr_opposite_iff
- how steeply the function leaves zero at a mark is the distance from the hole as a complex number: with the rays taken as spinors its derivative there is
  2 (r - i a cos(theta)), and its size grows by |r - i a cos(theta)| for each radian on the sphere -> T PT quadric_roots, DT/KerrSpinor.lean:76 quadric_factor, complex_distance (a
  resting point mass seen from a complex place; kerr_dt_eq_re); the graph is the function's size once round the sphere through both marks, computed. The angle between the
  marks alone does not give it: without spin it is a half turn at every distance. Zero exactly on the ring, where the marks meet -> T PT distance_eq_zero_iff
- one over the function, summed round a loop that keeps the two marks apart, is one over that distance, whatever the loop -> T DT/KerrSpinor.lean:101 kerr_value.
  Drawn: the integral itself, partial sums and all, over the loop drawn (at forty random places and loops its end agreed with 1/(r - i a cos(theta)) to one part in five hundred)
- each ray's share is constant along the ray -> T DT/CarterTwistor.lean quadric_ray; summed, that is Dirac's equation without mass, for one hand ->
  T DT/DiracTwistor.lean:178 weyl_field, DT/KerrSpinor.lean:127 kerr_spinor (off the ring and the axis; for the first power the spinor depends on the axis
  chosen). Penrose 1969; new in the tree. The hands drawn over the slice are 1/(r - i a cos(theta)), its first component
- the square gives Coulomb's law from a complex place -> T DT/HoleFields.lean:231 hole_photon, DT/Maxwell.lean maxwell_iff. That its real part is the electric field of a
  spinning hole with a charge, the hole's pull left out -> C (Newman and others, 1965). Its source is the ring together with a disc of the opposite charge, so on the axis it is zero one
  spin above the middle and points the other way below that (recomputed); the lines drawn are that real part, some of them from the ring to the disc
- the cube gives the hole's curvature -> T DT/HoleFields.lean hole_graviton_is_weyl (the flat field of spin two is, up to a factor, Psi_2 of the curved metric);
  the ovals are small circles under the tide, the real part of the second derivatives of one over the distance (strength compressed for the eye)
- in imaginary time the curvature is two numbers, one for each hand, each with its own centre, at the heights minus the spin and plus the spin, so the spin is
  how far each has moved (they are two spins apart) -> T DT/TwoHands.lean:210 hand_values, kretschmann_kerrNUT (N = 0), DT/SelfDualKerr.lean:112 real_distance. The way between, one ring sliding up and one down a sphere: the place where the distance vanishes
  when the shift i a is turned to a real one -> DT/SelfDualKerr.lean:116 centre_moved, computed. In real time the two centres are at complex places
- Dirac's equation with rest mass, round the hole, comes apart into distance and angle, because mass times the complex distance is a function of the one plus a
  function of the other -> T DT/DiracSeparation.lean dirac_separation, twistor_eigen. The net drawn is the level lines of that distance's two parts
- none of this fixes the strength of light: with the charge alone there is a bound electron for every strength below a limit -> T DT/ChargedElectron.lean:214
  electron_bound, alpha_of_bound. The cloud is that state's density. (A hole with a horizon holds no electron: T horizon_none; the cloud is round a charge)
- all the rays through one event make its cone; signs: one of time, the rest space -> the definition
Not claimed: that a twistor space exists for the curved hole; the converse of Kerr's theorem; the value of the fine-structure constant.
"""
from engine import cue as word_at
from kit import *
import p4_join as J

TITLE = 'Light first'
BEATS = [
    "Rays first, then. Forget the two points, and keep the ray.",
    ("What's a point now? The place where rays meet. One comes through from every direction, so a point is a whole sphere of rays.", 0.4),
    ("And two points are two spheres. They touch, in one ray, exactly when light can join the points. That's Roger Penrose's twistor space: light is "
     "there first, and space is read off it.", 0.4),
    ("Now put one function on it: a number for every ray. Keep only the rays where it's zero. A simple one picks one ray through every place. They wind "
     "round each other and never meet, and a round bundle of them stays round.", 0.7),
    ("The next simplest picks two. And for this one, they're two special families of light round a spinning black hole: one going in, one leaving.", 0.7),
    ("Stand somewhere, and look at your own sphere. Two marks: one in, one out. Without spin, they'd be opposite. Spin leans them together. And how steeply the "
     "function leaves zero at a mark gives your distance from the hole, as a complex number. At the ring, the marks meet.", 0.6),
    ("Now take one over the function. It shoots up at both marks. Walk a loop between them, and add it up. Bend the loop however you like: the sum "
     "stays put. It's one over that distance.", 0.8),
    ("Do that everywhere, and space fills with a field. A ray's share belongs to the ray, not to the place you see it from. Add that up round the loop, and "
     "it's Dirac's equation, for a particle with no mass.", 0.5),
    ("Square it before you add, and out comes the electric field of a spinning hole with a charge. Cube it: the hole's tide, the way its gravity stretches "
     "things. One function, and all of them are in it.", 0.6),
    ("And the spin? Turn time imaginary again, and the ring comes apart into two, one for each hand of the curvature, each closing on a centre of its "
     "own. The spin is how far each one has moved.", 0.6),
    ("A real electron has mass. Its equation still comes apart, into distance and angle, because that complex distance is one plus the other. But how strongly "
     "light holds an electron, none of this says. Up to a limit, any strength will do.", 0.4),
    ("So light came first, and places, particles and gravity were read off it. All the rays through one point make a cone: one direction of time, and the "
     "rest is space. In eight dimensions, the rest is seven.", 1.9),
]
IN, OUT, SPIN1, SPIN2 = BLUE, GOLD, TEAL, PINK


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


def label(ax, x, y, s, a, color=WHITE, size=24, ha='center', **kw):
    if a > 0.01:
        ax.text(x, y, s, fontsize=size, color=color, alpha=min(1.0, a), ha=ha, va='center', zorder=kw.pop('zorder', 12), **kw)


# ----------------------------------------------------------------------------------------------------------- the hole's two rays

def kerr(a, P):
    """At the place P = (x, y, z): the complex distance r - i a cos(theta) and the two roots Y of Kerr's quadric (out, in)."""
    x, y, z = (float(v) for v in P)
    b = x * x + y * y + z * z - a * a
    r = math.sqrt(max(0.0, (b + math.sqrt(b * b + 4 * a * a * z * z)) / 2))
    rho = complex(r, -a * z / r if r > 1e-9 else 0.0)
    w = complex(x, -y)
    return rho, (rho - complex(z, -a)) / w, (-rho - complex(z, -a)) / w


def way(Y):
    """The direction in space of the light with the number Y."""
    n = 1 + abs(Y) ** 2
    return np.array([2 * Y.real, 2 * Y.imag, 1 - abs(Y) ** 2]) / n


def sc3(V):
    """Mathematics (z up) to the picture's axes (y up, z toward the eye), the same handedness."""
    V = np.asarray(V, float)
    return np.stack([V[..., 0], V[..., 2], -V[..., 1]], -1)


def spinor(n):
    """Unit vectors to spinors (1, Y) scaled to size one."""
    th, f = np.arccos(np.clip(n[..., 2], -1, 1)), np.arctan2(n[..., 1], n[..., 0])
    return np.cos(th / 2) + 0j, np.sin(th / 2) * np.exp(1j * f)


def phi(a, P, s0, s1):
    """Kerr's quadric at the place P, on a spinor."""
    x, y, z = P
    return (x - 1j * y) * s1 ** 2 + 2 * (z - 1j * a) * s0 * s1 - (x + 1j * y) * s0 ** 2


def the_loop(a, P, wob, n=481, twist=0.0):
    """A closed path on the sphere of rays that keeps the two marks apart, and the running sum of 1/Phi along it (over i pi: it ends on 1/(r - i a cos(theta)))."""
    rho, Y1, Y2 = kerr(a, P)
    m = way(Y1) - way(Y2)
    m /= np.linalg.norm(m)
    e1 = np.cross(m, [0.2, 0.3, 0.93])
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(m, e1)
    ph = np.linspace(0, 2 * math.pi, n)
    w = wob * (0.7 * np.sin(3 * ph + twist) + 0.5 * np.sin(2 * ph - 1.7 * twist))
    N = np.cos(w)[:, None] * (np.cos(ph)[:, None] * e1 + np.sin(ph)[:, None] * e2) + np.sin(w)[:, None] * m
    s0, s1 = spinor(N)
    F = phi(a, P, s0, s1)
    d = (0.5 * (s0[1:] + s0[:-1]) * np.diff(s1) - 0.5 * (s1[1:] + s1[:-1]) * np.diff(s0)) * 0.5 * (1 / F[1:] + 1 / F[:-1])
    return N, np.concatenate([[0], np.cumsum(d)]) / (1j * math.pi), rho


# ------------------------------------------------------------------------------------------------------------------ data

def e_lines(a=1.0):
    """The electric field of the charged ring, Re (x, y, z - i a)/rho^3, in the half slice x > 0: its lines from far away to the disc."""
    def E(X, Z):
        q = X * X + (Z - 1j * a) ** 2
        rho = np.sqrt(q)
        rho = np.where(rho.real < 0, -rho, rho)
        return (X / rho ** 3).real, ((Z - 1j * a) / rho ** 3).real
    c = np.concatenate([[-0.985], np.linspace(-1, 1, 25)[1:-1], [0.985]])
    X, Z = 7.5 * np.sqrt(1 - c * c), 7.5 * c
    out, live = [np.column_stack([X, Z])], np.ones(len(c), bool)
    for _ in range(1100):
        ex, ez = E(X, Z)
        n = np.hypot(ex, ez) + 1e-12
        h = 0.008
        mx, mz = X - h / 2 * ex / n, Z - h / 2 * ez / n
        ex, ez = E(mx, mz)
        n = np.hypot(ex, ez) + 1e-12
        nx, nz = X - h * ex / n, Z - h * ez / n
        live &= ~((nz * Z <= 0) & (np.abs(c) > 1e-9)) & (nx > 0) & (np.hypot(nx - a, nz) > 0.03)
        X, Z = np.where(live, nx, X), np.where(live, nz, Z)
        out.append(np.column_stack([X, Z]))
    # and those that leave the ring inward and end on the disc, followed back from the disc
    pick = []
    for w in (0.16, 0.36, 0.56, 0.76):
        x, z, L = w * a, 1e-4, []
        for _ in range(6000):
            ex, ez = E(x, z)
            n = math.hypot(ex, ez) + 1e-12
            ex, ez = E(x - 0.001 * ex / n, z - 0.001 * ez / n)
            n = math.hypot(ex, ez) + 1e-12
            x, z = x - 0.002 * ex / n, z - 0.002 * ez / n
            L.append((float(x), float(z)))
            if z <= 0 or math.hypot(x - a, z) < 0.03:
                break
        pick.append(np.array(L)[::-1])
    m = max(len(L) for L in pick)
    pick = np.array([np.column_stack([np.interp(np.linspace(0, 1, m), np.linspace(0, 1, len(L)), L[:, i]) for i in (0, 1)]) for L in pick])
    return np.array(out)[::6], pick


def cloud():
    """Electrons of the lowest bound state of a charge alone, for a row of strengths: radii (times the rest mass) of fixed shares, and directions."""
    from scipy.stats import gamma
    rng = np.random.default_rng(7)
    n = 900
    al = np.linspace(0.12, 0.97, 60)
    u = (rng.permutation(n) + 0.5) / n
    R = np.array([gamma.ppf(u, 2 * math.sqrt(1 - x * x) + 1, scale=1 / (2 * x)) for x in al])
    v = rng.normal(size=(n, 3))
    return al, R, v / np.linalg.norm(v, axis=1, keepdims=True)


def prepare(work):
    f = data_path(work, 'p5_twistor.npz')
    if os.path.exists(f):
        return
    al, R, v = cloud()
    lines, inner = e_lines()
    np.savez(f, lines=lines, inner=inner, al=al, R=R, v=v)


@lru_cache(maxsize=1)
def D():
    return dict(np.load(data_path(workdir(), 'p5_twistor.npz')))


# ------------------------------------------------------------------------------------------------------ rays, points and spheres

@lru_cache(maxsize=1)
def fan(n=70):
    """Directions spread evenly over the sphere; the first is replaced by the ray of the shared picture."""
    k = np.arange(n) + 0.5
    th, f = np.arccos(1 - 2 * k / n), math.pi * (1 + 5 ** 0.5) * k
    return np.column_stack([np.sin(th) * np.cos(f), np.cos(th), np.sin(th) * np.sin(f)])


def glass(ax, x, y, r, col, a, zorder=3):
    """A sphere of rays seen from outside: a glass ball with a few of its rays as dots."""
    if a <= 0:
        return
    for k, q in enumerate(np.linspace(1, 0.12, 9)):
        ax.add_patch(mp.Circle((x - 0.18 * r * (1 - q), y + 0.22 * r * (1 - q)), r * q, fc=mix('#131a29', col, 0.05 + 0.055 * k), ec='none', alpha=0.55 * a, zorder=zorder))
    ax.add_patch(mp.Circle((x, y), r, fc='none', ec=col, lw=2.4, alpha=a, zorder=zorder + 0.2))


def dots_on(ax, x, y, r, R, col, a, zorder=4, s=26, skip=0):
    q = fan() @ R.T
    c = np.tile(np.append(rgb(col), 1.0), (len(q), 1))
    c[:, 3] = np.where(q[:, 2] > 0, 0.95, 0.25) * a
    ax.scatter(x + r * q[skip:, 0], y + r * q[skip:, 1], s=s, c=c[skip:], lw=0, zorder=zorder)


def ray_scene(fig, t, B):
    """Beats 0 to 2: the ray, the point as a sphere of rays, two spheres that share a ray exactly when light joins the points."""
    s3 = B.s(3)
    if t > s3 + 0.6:
        return
    ax = cam(fig)
    tf, tk = cue(B, 0, 'Forget'), cue(B, 0, 'and keep')
    if t < 1.15:
        J.ray(ax)
        return
    (x0, y0), (x1, y1) = J.RAY
    d = np.array([x1 - x0, y1 - y0]) / math.hypot(x1 - x0, y1 - y0)
    gone = at(t, tf, 0.7)
    b1, tm, te, tw = B.s(1), cue(B, 1, 'The place'), cue(B, 1, 'One comes'), cue(B, 1, 'so a point')
    c = np.array([8.0, 4.4])
    leave = at(t, B.s(2) - 0.2, 0.9)
    a = 1 - leave
    # the ray, and light running along it
    L = lerp(4.1, 3.9, at(t, te, 1.0))
    grown = at(t, te, 2.4)
    if a > 0:
        if t < te + 0.05:
            q = np.array([c - 4.09 * d, c + 4.09 * d])
            glow(ax, q[:, 0], q[:, 1], GREEN, a, lw=3.0 + 1.2 * at(t, tk, 0.4), zorder=3)
            for j in range(3):
                f = (0.42 * (t - 1.0) + j / 3) % 1.0
                p = c + d * lerp(-4.09, 4.09, f)
                glowdot(ax, p[0], p[1], WHITE, a * gone * math.sin(math.pi * f) ** 0.5, ms=8, r=2)
        for (x, y), col in (((x0, y0), GOLD), ((x1, y1), BLUE)):
            glowdot(ax, x, y, col, a * (1 - gone), ms=15 + 14 * gone, zorder=5)
        # the place where they meet: every direction, turning
        if t >= te - 0.4:
            yaw = 0.30 * max(0.0, t - te - 0.4) * at(t, te + 0.4, 1.0)
            R = rot3(yaw, 0.0)
            V = fan().copy()
            V[0] = (d[0], d[1], 0.0)
            ball = at(t, tw + 0.3, 0.9)
            seg, col, Q = [], [], V @ R.T
            for k in range(len(V)):
                g = at(t, te - 0.1 + (0 if k == 0 else 0.25 + 1.9 * ((k * 0.618) % 1.0)), 0.7) if k else 1.0
                r1 = lerp(L, 3.35, ball) * g
                seg.append([c - r1 * Q[k, :2], c + r1 * Q[k, :2]])
                al = (0.85 if k == 0 else 0.30 + 0.30 * abs(Q[k, 2])) * (1 if k == 0 else g) * lerp(1.0, 0.55, ball)
                col.append(tuple(rgb(GREEN)) + (a * al,))
            ax.add_collection(LineCollection(seg, colors=col, linewidths=[3.6] + [1.9] * (len(V) - 1), zorder=3))
            if ball > 0:
                glass(ax, c[0], c[1], 2.45, GREEN, 0.85 * a * ball, zorder=2.4)
                q = Q * 2.45
                cc = np.tile(np.append(rgb('#d8f5c6'), 1.0), (len(q), 1))
                cc[:, 3] = np.where(q[:, 2] > 0, 1.0, 0.3) * a * ball
                ax.scatter(c[0] + q[:, 0], c[1] + q[:, 1], s=np.where(np.arange(len(q)) == 0, 150, 42), c=cc, lw=0, zorder=5)
                label(ax, 11.3, 6.55, 'one point:', a * ball, GOLD, 26, ha='left')
                label(ax, 11.3, 6.0, 'a sphere of rays', a * ball, WHITE, 26, ha='left')
        glowdot(ax, c[0], c[1], GOLD, a * at(t, tm - 0.1, 0.5), ms=15, zorder=8)
    # two events beside their two spheres
    if t > B.s(2) - 0.2:
        a = at(t, B.s(2) - 0.1, 0.8) * (1 - at(t, s3 - 0.25, 0.7))
        tt, tx = cue(B, 2, 'They touch'), cue(B, 2, 'exactly when')
        tp, tl, tr = cue(B, 2, 'That\'s Roger'), cue(B, 2, 'light is'), cue(B, 2, 'and space')
        g0 = np.array([2.3, 2.7])                            # the gold event; the blue one slides at one height, then along the ray
        on = at(t, tx - 0.35, 1.0)
        sl = 0.75 * at(t, tp, 1.6) - 1.0 * at(t, tl, 1.8)
        dx = lerp(3.45, 2.0, on) + 0.45 * math.sin(2.2 * (t - B.s(2))) * (1 - on) + sl
        dt = 2.0 + sl
        b0 = g0 + np.array([dx, dt])
        s2 = dx * dx - dt * dt                               # their interval
        ax.plot([g0[0] - 1.1, g0[0] + 4.3], [g0[1] - 1.1, g0[1] + 4.3], color=GREEN, lw=lerp(1.8, 3.4, on), alpha=a * lerp(0.35, 1.0, on), zorder=2)
        if on < 1:
            ax.plot([g0[0], b0[0]], [g0[1], b0[1]], color=GREY, lw=2.0, ls=(0, (4, 4)), alpha=0.8 * a * (1 - on), zorder=2)
        if on > 0:
            for j in range(3):
                f = (0.5 * t + j / 3) % 1.0
                p = g0 + f * np.array([dx, dx])
                glowdot(ax, p[0], p[1], WHITE, a * on * math.sin(math.pi * f), ms=7, r=2)
        glowdot(ax, *g0, GOLD, a, ms=15)
        glowdot(ax, *b0, BLUE, a, ms=15)
        arrow(ax, 0.95, 2.3, 0.95, 4.1, 0.8 * a, GREY, lw=2, head=14)
        label(ax, 1.15, 4.35, 'time', 0.9 * a, GREY, 22)
        r = 1.62
        gap = 0.55 * math.tanh(0.22 * max(0.0, s2))
        pg = np.array([lerp(8.0, 10.15, at(t, B.s(2) - 0.1, 1.2)), 4.5])
        rg = lerp(2.45, r, at(t, B.s(2) - 0.1, 1.2))
        R = rot3(0.30 * (t - te), 0.15)
        glass(ax, *pg, rg, GOLD, a)
        dots_on(ax, *pg, rg, R, GOLD, a)
        w = 0.30 * math.sin(0.5 * (t - B.s(2)))              # the blue one rolls round the gold one a little, always at the distance of the interval
        pb = pg + (rg + r + gap) * np.array([math.cos(w), math.sin(w)])
        ab = a * at(t, B.s(2) + 0.35, 0.7)
        glass(ax, *pb, r, BLUE, ab)
        dots_on(ax, *pb, r, R.T, BLUE, ab)
        hit = on * (1 if s2 < 0.02 else 0)
        p = pg + rg * np.array([math.cos(w), math.sin(w)])
        glowdot(ax, *p, GREEN, a * hit, ms=17 + 3 * math.sin(5 * t), r=4, zorder=9)
        label(ax, 4.2, 1.05, 'two events', a, WHITE, 24)
        label(ax, 11.8, 1.05, 'the space of rays', a, WHITE, 24)
        label(ax, 11.8, 7.35, 'one ray in common', a * hit, GREEN, 26)
        label(ax, 15.4, 0.95, 'schematic', a, GREY, 20, ha='right')


# --------------------------------------------------------------------------------------------- the fields of rays, in real space

def rob(P):
    """Robinson's congruence at one moment: the direction of its ray at each place."""
    x, y, z = np.moveaxis(np.asarray(P, float), -1, 0)
    D_ = x * x + y * y + z * z + 1
    return np.stack([-2 * (x * z + y), 2 * (x - y * z), x * x + y * y - z * z - 1], -1) / D_[..., None]


@lru_cache(maxsize=1)
def robinson():
    """Its rays through a flat disc: rings of places, and the directions there."""
    P = [np.zeros((1, 3))]
    for r, n in ((0.24, 6), (0.48, 10), (0.70, 14)):
        f = 2 * math.pi * (np.arange(n) + 0.5 * (n % 2)) / n
        P.append(np.column_stack([r * np.cos(f), r * np.sin(f), 0 * f]))
    return np.vstack(P), np.concatenate([np.full(len(p), i) for i, p in enumerate(P)])


def bundle(s, p0=(0.40, -0.40, 0.0), eps=0.12, n=49):
    """A round bundle of its rays, a time s later: the points, all at one moment."""
    p0 = np.array(p0)
    n0 = rob(p0)
    e1 = np.cross(n0, [0.1, 0.2, 0.97])
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(n0, e1)
    f = np.linspace(0, 2 * math.pi, n)
    Q = p0 + eps * (np.cos(f)[:, None] * e1 + np.sin(f)[:, None] * e2)
    X = Q + s * rob(Q)
    c = p0 + s * n0
    return X - ((X - c) @ n0)[:, None] * n0, c             # seen face on: laid in the plane across the middle ray


def straight(ax, S, P, N, L0, L1, t, col, a, lw=2.2, beads=True, speed=0.35, ends=True):
    """Straight rays through the places P along N, from -L0 to L1, nearer ones brighter, with light running along them."""
    if a <= 0:
        return
    A, C = S.project(P - L0 * N), S.project(P + L1 * N)
    z = 0.5 * (A[:, 2] + C[:, 2])
    al = 0.30 + 0.60 * np.clip((z + 1.6) / 3.2, 0, 1)
    c = np.column_stack([np.tile(rgb(col), (len(P), 1)), a * al])
    ax.add_collection(LineCollection(np.stack([A[:, :2], C[:, :2]], 1), colors=c, linewidths=lw, capstyle='round', zorder=3))
    if beads:
        f = (speed * t + 0.618 * np.arange(len(P))) % 1.0
        q = S.project(P + (f * (L0 + L1) - L0)[:, None] * N)
        c = np.column_stack([np.tile(rgb('#ffffff'), (len(P), 1)), a * al * np.sin(math.pi * f) ** 0.5])
        ax.scatter(q[:, 0], q[:, 1], s=26, c=c, lw=0, zorder=5)


def twist_scene(fig, t, B):
    """Beat 3: a number for every ray, the one ray where it is zero, and that ray at every place."""
    a = at(t, B.s(3) - 0.05, 0.6) * (1 - at(t, B.s(4) - 0.15, 0.8))
    if a <= 0:
        return
    ax = cam(fig)
    tn, tz, ts, tw, tr = (cue(B, 3, f) for f in ('a number', 'Keep only', 'A simple one', 'They wind', 'and a round'))
    go = at(t, ts - 0.1, 1.5)
    P0 = np.array([0.85, -0.35, 0.30])
    m = sc3(rob(P0))
    S = Scene3(rot3(math.atan2(-m[0], m[2]) + 0.62 - 0.16 * (t - B.s(3)), lerp(0.36, 0.20, go)), 8.0, 4.4, 1.0)
    s1 = a * (1 - at(t, ts + 0.2, 1.0))
    if s1 > 0:                                               # one place: its sphere of rays, coloured by the size of the number
        n0 = rob(P0)
        th, f = np.meshgrid(np.linspace(0, math.pi, 37), np.linspace(0, 2 * math.pi, 73), indexing='ij')
        n = np.stack([np.sin(th) * np.cos(f), np.sin(th) * np.sin(f), np.cos(th)], -1)
        size = np.sqrt(np.clip((1 - n @ n0) / 2, 0, 1))       # a linear function on the rays of one place has the size of the chord to its zero
        v = at(t, tn - 0.2, 0.8)
        lit = 1 - at(t, tz - 0.1, 0.9)
        c = rgb('#17202f') + (rgb(TEAL) - rgb('#17202f')) * (v * lit * size[..., None] ** 1.1)
        cm = 0.25 * (c[:-1, :-1] + c[1:, :-1] + c[1:, 1:] + c[:-1, 1:])
        G = sc3(2.45 * n)
        T = Scene3(S.R, 8.0, 4.4, 1.0)
        T.surface(G[..., 0], G[..., 1], G[..., 2], TEAL, colors=cm, spec=0.18, ambient=0.75)
        T.draw(ax, s1, zorder=3)
        q = T.project(sc3(np.array([-3.6 * n0, 2.45 * n0, 3.6 * n0])))
        k = at(t, tz + 0.2, 0.7)
        front = q[1, 2] > 0
        glow(ax, [q[1, 0], lerp(q[1, 0], q[2, 0], k)], [q[1, 1], lerp(q[1, 1], q[2, 1], k)], GREEN, s1 * k, lw=3.4, zorder=5 if front else 2)
        glowdot(ax, q[1, 0], q[1, 1], WHITE, s1 * v * (1 if front else 0.4), ms=13, r=3, zorder=6)
        label(ax, q[1, 0] + 0.45, q[1, 1] + 0.30, 'zero here', s1 * k, WHITE, 26, ha='left')
        label(ax, 11.2, 2.5, 'a number for every ray', s1 * v * lit, TEAL, 24, ha='left')
    if go > 0:
        P, shell = robinson()
        N = rob(P)
        S = Scene3(S.R, 8.0, 4.4, 2.35)
        w = at(t, tw - 0.1, 0.8)
        t0 = ts + 0.4
        for k in range(4):                                   # ring after ring, from the middle ray outward
            m = shell == k
            straight(ax, S, sc3(P[m]), sc3(N[m]), 1.7, 1.7, t, mix(GREEN, TEAL, 0.3 * k), a * at(t, t0 - 0.1 + 0.30 * k, 0.8) * 0.8, lw=2.9 if k else 4.0, beads=False)
        # one flash: a flat disc of light, all at one moment, going through
        sh = 1.55 * math.sin(0.95 * (t - t0) - 0.9)
        q = S.project(sc3(P + sh * N))
        g = np.array([at(t, t0 + 0.4 + 0.30 * k, 0.6) for k in shell])
        ax.scatter(q[:, 0], q[:, 1], s=34, c=np.column_stack([np.ones((len(P), 3)), a * g * (0.55 + 0.45 * (q[:, 2] > 0))]), lw=0, zorder=5)
        for k in range(1, 4):
            f = np.linspace(0, 2 * math.pi, 97)
            X = (0, 0.24, 0.48, 0.70)[k] * np.column_stack([np.cos(f), np.sin(f), 0 * f])
            X = S.project(sc3(X + sh * rob(X)))
            ax.plot(X[:, 0], X[:, 1], color=WHITE, lw=1.3, alpha=0.45 * a * at(t, t0 + 0.4 + 0.30 * k, 0.6), zorder=4.5)
        b = a * at(t, tr - 0.15, 0.5)
        if b > 0:
            X, c = bundle(sh)
            q = S.project(sc3(X))
            ax.add_patch(mp.Polygon(q[:, :2], closed=True, fc=YELLOW, ec='none', alpha=0.25 * b, zorder=6))
            glow(ax, q[:, 0], q[:, 1], YELLOW, b, lw=3.6, r=3, zorder=6.5)
        label(ax, 0.7, 1.35, 'one ray through\nevery place,\nat one moment', a * at(t, cue(B, 3, 'through every') + 0.3, 0.6), GREEN, 24, ha='left', linespacing=1.1)
        label(ax, 12.6, 1.35, 'round stays round', b, YELLOW, 24)


SPIN = 1.0


def kerr_rays(th0, n, down=False, off=0.0):
    """The straight rays on one hyperboloid: where they cross the ring's disc, and their directions."""
    f = 2 * math.pi * (np.arange(n) + off) / n
    s, c = math.sin(th0), math.cos(th0) * (-1 if down else 1)
    P = SPIN * s * np.column_stack([np.cos(f), np.sin(f), 0 * f])
    N = np.column_stack([-s * np.sin(f), s * np.cos(f), np.full(n, c)])
    return sc3(P), sc3(N)


PLACE = np.array([0.95, -0.95, 0.42])                         # where we stand, in the units of the spin


def the_ring(ax, S, a, lw=4.0, col=RED, z=0.0, r=SPIN, zorder=4.2):
    if a <= 0:
        return
    f = np.linspace(0, 2 * math.pi, 121)
    q = S.project(sc3(np.column_stack([r * np.cos(f), r * np.sin(f), np.full(121, z)])))
    fr = q[:, 2] >= 0 if r > 0.05 else np.ones(121, bool)
    ax.plot(q[:, 0], q[:, 1], color=col, lw=lw * 0.8, alpha=0.45 * a, zorder=zorder - 2)
    glow(ax, np.where(fr, q[:, 0], np.nan), np.where(fr, q[:, 1], np.nan), col, a, lw=lw, r=2, zorder=zorder)


def stand_view(t, B):
    """The camera of beats 4 and 5: round the hole, then beside it."""
    u = at(t, B.s(5) - 0.1, 1.4)
    yaw = lerp(0.25 + 0.17 * (t - B.s(4)), 0.55, u)
    return Scene3(rot3(yaw, 0.40), lerp(8.0, 3.35, u), lerp(4.25, 4.45, u), lerp(1.55, 0.92, u))


def hole_rays(fig, t, B):
    """Beats 4 and 5: the two rays through every place; then your own sphere with its two marks, and a walk to the ring."""
    s5 = B.s(5)
    a = at(t, B.s(4) - 0.35, 0.8) * (1 - at(t, B.s(6) + 0.1, 0.8))
    if a <= 0:
        return
    ax = cam(fig)
    S = stand_view(t, B)
    tp, ti, to, tb = cue(B, 4, 'picks two'), cue(B, 4, 'one going in'), cue(B, 4, 'one leaving'), cue(B, 4, 'round a spinning')
    near = at(t, s5 - 0.1, 1.2)
    dim = lerp(1.0, 0.30, near)
    li, lo = at(t, ti - 0.1, 0.8), at(t, to - 0.1, 0.8)
    pick = at(t, tp - 0.2, 0.6)
    for th0, n in ((0.42, 9), (0.80, 14), (1.16, 18)):
        g = at(t, B.s(4) - 0.9 + 0.5 * th0, 1.2)
        for down in (False, True):
            P, N = kerr_rays(th0, n, down, 0.5 * down)
            straight(ax, S, P, N, 2.75 * g, 0.0, t, IN, a * dim * lerp(0.35, 0.95, li) * (1.0 if not down else 0.75), lw=2.0, beads=li > 0.5, speed=0.45)
            straight(ax, S, P, N, 0.0, 2.75 * g, t, OUT, a * dim * lerp(0.35, 0.95, lo) * (1.0 if not down else 0.75), lw=2.0, beads=lo > 0.5, speed=0.45)
    the_ring(ax, S, a * lerp(at(t, B.s(4) + 0.6, 0.8), 1.0, near), lw=4.5)
    label(ax, 2.7, 1.55, 'in', a * li * (1 - near), IN, 30)
    label(ax, 13.3, 7.3, 'out', a * lo * (1 - near), OUT, 30)
    label(ax, 15.4, 0.95, 'mass switched off', a * at(t, tb, 0.6) * (1 - near), GREY, 20, ha='right')
    # the place, its two rays
    tm, tn, tl, tg, tc, tr = (cue(B, 5, f) for f in ('Two marks', 'Without', 'Spin leans', 'how steeply', 'as a complex', 'At the ring'))
    sp = lerp(1.0, 0.0, at(t, tn - 0.5, 0.8)) + at(t, tl - 0.1, 1.5)
    walk = at(t, tr - 0.5, 1.7)
    p1 = SPIN * np.array([math.cos(-0.7853981), math.sin(-0.7853981), 0.0]) * 1.012
    P = PLACE + (p1 - PLACE) * walk + np.array([0.0, 0.0, 0.10 * math.sin(math.pi * walk)])
    P = P * (1 + 1.0 * at(t, tg + 0.7, 1.5) - 1.0 * at(t, tr - 1.7, 1.4))          # farther out, and back: the slope answers
    rho, Y1, Y2 = kerr(max(1e-6, sp), P)
    d1, d2 = way(Y1), way(Y2)
    q = S.project(sc3(P))
    vis = max(pick * (1 - near), near)
    for d, col in ((d2, IN), (d1, OUT)):                     # each the way its light travels
        e = S.project(sc3(P + lerp(1.35, 1.6, near) * d))
        glow(ax, [q[0], e[0]], [q[1], e[1]], col, a * vis, lw=4.0, r=3, zorder=7)
        if math.hypot(e[0] - q[0], e[1] - q[1]) > 0.15:
            u = 1 + 0.22 / math.hypot(e[0] - q[0], e[1] - q[1])
            arrow(ax, q[0], q[1], q[0] + u * (e[0] - q[0]), q[1] + u * (e[1] - q[1]), a * vis, col, lw=3, head=24, zorder=7.5)
    glowdot(ax, q[0], q[1], WHITE, a * vis, ms=13, zorder=9)
    if near <= 0:
        return
    b = a * near
    cx, cy, R = 8.25, 4.95, lerp(0.15, 1.72, near)
    ax.plot([q[0], cx - 0.3 * R], [q[1], cy + R * 0.95], color=DIM, lw=1.4, alpha=b, zorder=1.5)
    ax.plot([q[0], cx - 0.3 * R], [q[1], cy - R * 0.95], color=DIM, lw=1.4, alpha=b, zorder=1.5)
    glass(ax, cx, cy, R, GREY, b, zorder=2)
    m1, m2 = sc3(d1) @ S.R.T, sc3(d2) @ S.R.T                # both marks are where the light is going
    mk = at(t, tm - 0.1, 0.5)
    om = math.acos(max(-1, min(1, float(m1 @ m2))))
    sl = b * at(t, tg - 0.3, 0.7)
    f = sc3(np.array([-P[1], P[0], 0.0])) @ S.R.T            # the two lean toward the way the hole turns; the circle through both
    f = f - (f @ m1) * m1
    f /= np.linalg.norm(f)
    ss = np.linspace(-1.35, 2 * math.pi - 1.35, 181)
    if sl > 0:
        A = np.cos(ss)[:, None] * m1 + np.sin(ss)[:, None] * f
        fr = A[:, 2] > 0
        ax.plot(cx + R * A[:, 0], cy + R * A[:, 1], color=WHITE, lw=1.6, alpha=0.30 * sl, zorder=5)
        ax.plot(np.where(fr, cx + R * A[:, 0], np.nan), np.where(fr, cy + R * A[:, 1], np.nan), color=WHITE, lw=2.8, alpha=0.85 * sl, zorder=5.5)
    met, was = at(t, tr + 0.75, 0.4), at(t, tr + 0.3, 0.35)    # the old labels leave before the new ones come
    for m, col, nm in ((m1, OUT, 'out'), (m2, IN, 'in')):
        g = 1.0 if m[2] > -0.05 else 0.8
        ax.plot([cx, cx + R * m[0]], [cy, cy + R * m[1]], color=col, lw=2.6, alpha=0.7 * b * mk, zorder=4)
        glowdot(ax, cx + R * m[0], cy + R * m[1], col, b * mk * g, ms=16, r=4, zorder=8)
        k = 1.27 + 0.5 * (1 - math.hypot(m[0], m[1]))
        label(ax, cx + k * R * m[0] + (0.0 if abs(m[0]) > 0.2 else 0.4), cy + k * R * m[1], nm, b * mk * g * (1 - at(t, tr, 0.5)), col, 28)
    glowdot(ax, cx, cy, WHITE, b, ms=7, r=2, zorder=5)
    label(ax, cx, 2.45, 'your sphere of rays', b * (1 - was), GREY, 22)
    if sl > 0:                                               # the size of the function, once round through both marks; its slope at a mark
        x0, y0, kx, ky = 11.35, 3.55, 4.1 / (2 * math.pi), 0.72
        X = lambda u: x0 + kx * (u + 1.35)
        amp = 2 * math.sqrt(abs(rho) ** 2 / max(1e-9, math.sin(om / 2) ** 2)) if om > 1e-3 else 2.0
        y = ky * amp * np.abs(np.sin(ss / 2) * np.sin((ss - om) / 2))
        ax.plot([x0 - 0.1, x0 + 4.2], [y0, y0], color=GREY, lw=2.0, alpha=sl, zorder=3)
        glow(ax, X(ss), y0 + y, WHITE, sl, lw=3.0, r=2, zorder=5)
        w = 0.72                                             # both sides of the mark, as steep as the function there
        for sg in (1, -1):
            ax.plot([X(0), X(sg * w)], [y0, y0 + ky * abs(rho) * w], color=YELLOW, lw=5.5, alpha=sl, solid_capstyle='round', zorder=6)
        glowdot(ax, X(0), y0, OUT, sl, ms=14, r=3, zorder=8)
        glowdot(ax, X(om), y0, IN, sl, ms=14, r=3, zorder=7.5)
        label(ax, x0 + 2.05, 7.55, 'the function, once round', sl, WHITE, 24)
        label(ax, X(0) + 0.1, y0 - 0.50, 'how steep', sl * (1 - was), YELLOW, 24)
        label(ax, X(0) + 0.1, y0 - 0.50, 'flat', sl * met, RED, 26)
    # that slope as a complex number: a hand that turns, the distance
    c = b * at(t, tc - 0.5, 0.6)
    if c > 0:
        ox, oy, k = 13.35, 1.75, 0.95
        ax.plot([ox - 0.25, ox + 2.2], [oy, oy], color=DIM, lw=1.6, alpha=c)
        ax.plot([ox, ox], [oy - 0.75, oy + 0.75], color=DIM, lw=1.6, alpha=c)
        arrow(ax, ox, oy, ox + k * rho.real + 1e-3, oy + k * rho.imag, c, YELLOW, lw=3.8, head=18)
        label(ax, ox - 0.45, oy, 'distance', c, YELLOW, 24, ha='right')
    hit = b * met
    m = m1 + m2
    m = m / (np.linalg.norm(m) + 1e-9)
    glowdot(ax, cx + R * m[0], cy + R * m[1], RED, hit, ms=22, r=5, zorder=9)
    glowdot(ax, q[0], q[1], RED, hit, ms=16, r=4, zorder=10)
    label(ax, cx, 2.45, 'at the ring', hit, RED, 26)


# ------------------------------------------------------------------------------------------------------------- the sum round a loop

HERE = np.array([0.95, -1.25, 0.62])                          # the place of the sum


def sum_scene(fig, t, B):
    """Beat 6: the sphere of rays of one place with one over the function as its height, a loop between the two peaks, and the running sum of the loop."""
    a = at(t, B.s(6) - 0.05, 0.8) * (1 - at(t, B.s(7) - 0.1, 0.7))
    if a <= 0:
        return
    ax = cam(fig)
    tu, tl, ta, tb, ts, tg = (cue(B, 6, f) for f in ('It shoots', 'Walk a loop', 'and add', 'Bend', 'the sum', "It's one over"))
    P = HERE * lerp(1.0, 0.0, 0)
    up = at(t, tu - 0.3, 1.0)
    close = 0.0
    N0, I0, rho = the_loop(1.0, P, 0.0)
    _, Y1, Y2 = kerr(1.0, P)
    u1, u2 = way(Y1), way(Y2)
    V = rot3(0.10 + 0.12 * math.sin(0.5 * (t - B.s(6))), 0.18) @ _look(u1, u2)
    cx, cy, R = 4.9, 4.4, 1.9
    # the grid closes in on both marks: rings |Y - Y1| / |Y - Y2| = constant
    lg = np.linspace(-1, 1, 74)
    lg = 3.6 * np.sign(lg) * np.abs(lg) ** 1.15
    q_ = np.exp(lg)[:, None] * np.exp(1j * np.linspace(0, 2 * math.pi, 73))[None]
    q_ = q_ * math.sqrt((1 + abs(Y1) ** 2) / (1 + abs(Y2) ** 2))      # the middle ring is where the two marks are equally far
    s0, s1 = 1 - q_, Y1 - q_ * Y2
    nn = np.abs(s0) ** 2 + np.abs(s1) ** 2
    w_ = 2 * np.conj(s0) * s1 / nn
    n = np.stack([w_.real, w_.imag, (np.abs(s0) ** 2 - np.abs(s1) ** 2) / nn], -1)
    F = np.abs(phi(1.0, P, s0, s1)) / nn
    top = 1.9
    h = np.minimum(top, 0.16 / np.maximum(F, 1e-9)) * up
    G = sc3(n) * (R * (1 + h))[..., None]
    c = np.where((lg < 0)[:, None, None], rgb(GOLD), rgb(BLUE))
    c = rgb('#22304a') + (c - rgb('#22304a')) * np.clip(1.6 * h, 0, 1)[..., None] ** 0.8
    c = c + (rgb(BG) - c) * np.clip((h / top - 0.42) / 0.50, 0, 1)[..., None]        # it goes on for ever: the peak fades out
    cm = 0.25 * (c[:-1, :-1] + c[1:, :-1] + c[1:, 1:] + c[:-1, 1:])
    keep = (h[:-1, 0] < 0.97 * top) | (h[1:, 0] < 0.97 * top)
    lo_, hi_ = np.nonzero(keep)[0][[0, -1]]
    G, cm = G[lo_:hi_ + 2], cm[lo_:hi_ + 1]
    S = Scene3(V, cx, cy, 1.0)
    S.surface(G[..., 0], G[..., 1], G[..., 2], GOLD, colors=cm, spec=0.10, ambient=0.55)
    S.draw(ax, a, zorder=3)
    for u, col in ((u1, OUT), (u2, IN)):
        q = S.project(sc3(u) * R)
        glowdot(ax, q[0], q[1], col, a * (1 - up), ms=16, zorder=6)
    # the loop and its sum
    run = np.clip((t - tl - 0.1) / max(1.0, tb - tl - 0.5), 0, 1)
    wob = 0.42 * at(t, tb - 0.1, 0.7)
    tw = 1.5 * max(0.0, t - tb)
    N, I, _ = the_loop(1.0, P, wob, twist=tw)
    k = max(2, int(run * (len(N) - 1)) + 1)
    on = a * at(t, tl - 0.2, 0.4)
    s0, s1 = spinor(N)
    hh = 0.16 / np.abs(phi(1.0, P, s0, s1)) * up
    q = S.project(sc3(N) * (R * (1.02 + hh))[:, None])
    fr = q[:, 2] > -0.2
    ax.plot(q[:k, 0], q[:k, 1], color=WHITE, lw=2.0, alpha=0.30 * on, zorder=2.5)
    X, Y_ = np.where(fr, q[:, 0], np.nan), np.where(fr, q[:, 1], np.nan)
    glow(ax, X[:k], Y_[:k], WHITE, on, lw=3.8, r=2, zorder=5)
    if run < 1:
        glowdot(ax, q[k - 1, 0], q[k - 1, 1], WHITE, on * (1.0 if fr[k - 1] else 0.4), ms=14, r=3, zorder=7)
    # the running sum in the plane of complex numbers
    ox, oy, kk = 10.6, 3.3, 5.0
    pa = a * at(t, ta - 0.6, 0.7)
    if pa > 0:
        ax.plot([ox - 0.7, ox + 4.4], [oy, oy], color=DIM, lw=1.8, alpha=pa)
        ax.plot([ox, ox], [oy - 1.3, oy + 3.6], color=DIM, lw=1.8, alpha=pa)
        x, y = ox + kk * I.real, oy + kk * I.imag
        glow(ax, x[:k], y[:k], WHITE, pa, lw=3.0, r=2, zorder=5)
        glowdot(ax, x[k - 1], y[k - 1], WHITE, pa * (1 - 0.9 * (run >= 1)), ms=11, r=2, zorder=6)
        end = pa * at(t, tl + (tb - tl - 0.5) + 0.05, 0.4)
        e = 1 / rho
        glowdot(ax, ox + kk * e.real, oy + kk * e.imag, YELLOW, end, ms=17 + 2.5 * math.sin(5 * t), r=4, zorder=8)
        label(ax, ox + 1.9, oy - 1.75, 'the running sum', pa, WHITE, 24)
        gg = pa * at(t, tg - 0.1, 0.5)
        if gg > 0:
            arrow(ax, ox, oy, ox + kk * e.real * 0.93, oy + kk * e.imag * 0.93, gg, YELLOW, lw=3.4, head=20)
        label(ax, 15.4, oy + kk * e.imag + 0.62, 'one over the distance', gg, YELLOW, 26, ha='right')
    label(ax, 4.9, 0.98, 'height: one over the function', a * up, GREY, 22)


def _look(u1, u2):
    """A rotation of the picture that puts the two marks left and right, a little toward the eye."""
    a, b = sc3(u1), sc3(u2)
    e = (a - b) / np.linalg.norm(a - b)
    m = a + b
    f = m - (m @ e) * e
    f /= np.linalg.norm(f) + 1e-12
    M = np.stack([e, np.cross(f, e), f])                     # e to the right, f to the eye
    return rot3(0.0, 0.0) @ M


# -------------------------------------------------------------------------------------------------------- the slice through the hole

CS, KS = (8.0, 4.4), 1.28                                     # where the slice is drawn, and its scale (the spin is one)


def page(X, Z, c=CS, k=KS):
    return c[0] + k * np.asarray(X), c[1] + k * np.asarray(Z)


def far(X, Z, a=1.0):
    """The complex distance on the slice y = 0, the branch with a positive real part."""
    r = np.sqrt(np.asarray(X, float) ** 2 + (np.asarray(Z, float) - 1j * a) ** 2)
    return np.where(r.real < 0, -r, r)


@lru_cache(maxsize=1)
def places():
    x, z = np.meshgrid(np.arange(-15, 16) * 0.38, np.arange(-8, 9) * 0.38 + 0.0, indexing='ij')
    x, z = x.ravel(), z.ravel() + 1e-6
    ok = np.hypot(np.abs(x) - 1, z) > 0.12
    return x[ok], z[ok]


def ring_cut(ax, a, c=CS, k=KS, disc=1.0):
    for s in (1, -1):
        glowdot(ax, c[0] + s * k, c[1], RED, a, ms=12, r=3, zorder=8)
    ax.plot([c[0] - k, c[0] + k], [c[1], c[1]], color=RED, lw=1.8, ls=(0, (2, 3)), alpha=0.6 * a * disc, zorder=4)


def slice_scene(fig, t, B):
    """Beats 7 and 8: a hand at every place; a place's rays with their shares; then the square and the cube."""
    s7, s8, s9 = B.s(7), B.s(8), B.s(9)
    a = at(t, s7 - 0.05, 0.8) * (1 - at(t, s9 - 0.1, 0.7))
    if a <= 0:
        return
    ax = cam(fig)
    tn, tad, td, tm = cue(B, 7, "A ray's share"), cue(B, 7, 'Add that up'), cue(B, 7, "it's Dirac"), cue(B, 7, 'for a particle')
    tq, tc, to = cue(B, 8, 'and out comes') - 0.1, cue(B, 8, 'Cube'), cue(B, 8, 'One function')
    zoom = at(t, tn - 0.3, 0.9) * (1 - at(t, td - 0.4, 0.8))
    ring_cut(ax, a * (1 - 0.8 * zoom))
    e2, e3 = at(t, tq, 0.9), at(t, tc - 0.05, 0.9)
    x, z = places()
    rho = far(x, z)
    # hands: 1/rho; when it is squared the angle doubles and the size squares, then the lines take over
    g = np.clip((t - s7 - 0.1 - 0.16 * np.hypot(x, z)) / 0.6, 0, 1)
    g = g * g * (3 - 2 * g)
    ha = a * (1 - 0.86 * zoom) * (1 - at(t, tq + 0.3, 0.8))
    pw = 1 + at(t, s8 + 0.05, 1.0)
    if ha > 0:
        v = rho ** (-pw)
        L = 0.40 * np.tanh(1.1 * np.abs(v)) ** 0.7 * g
        u = v / np.abs(v) * L
        X, Z = page(x, z)
        c = np.column_stack([np.array([rgb(GOLD) + (rgb(WHITE) - rgb(GOLD)) * 0.25 for _ in x]), ha * (0.35 + 0.65 * np.clip(np.abs(rho) ** -1.0, 0, 1))])
        ax.quiver(X, Z, u.real, u.imag, angles='xy', scale_units='xy', scale=1.0 / 1.15, color=c, width=0.0023, headwidth=4.2, headlength=5, headaxislength=4.4, pivot='mid', zorder=5)
    go = a * at(t, td - 0.2, 0.6) * (1 - at(t, tq - 0.2, 0.5))
    if go > 0:                                               # walk round the ring, and the hand turns with you
        for u in np.linspace(0.55, 0, 12):
            f = 1.45 * (t - td - u) + 0.6
            p = page(math.sqrt(1.85 ** 2 + 1) * math.sin(f), 1.85 * math.cos(f))
            if u > 0:
                glowdot(ax, p[0], p[1], YELLOW, 0.5 * go * (1 - u / 0.55), ms=8, r=0, zorder=6)
        v = 1 / complex(far(math.sqrt(1.85 ** 2 + 1) * math.sin(f), 1.85 * math.cos(f)))
        h = 1.15 * v / abs(v)
        ax.add_patch(mp.Circle(p, 0.80, fc=BG, ec=YELLOW, lw=2.4, alpha=0.92 * go, zorder=6.5))
        arrow(ax, p[0] - h.real / 2, p[1] - h.imag / 2, p[0] + h.real / 2, p[1] + h.imag / 2, go, YELLOW, lw=5, head=26, zorder=7)
    label(ax, 8.0, 8.05, "Dirac's equation, no mass", a * at(t, td - 0.1, 0.6) * (1 - at(t, s8, 0.5)), WHITE, 28, bbox=dict(boxstyle='round,pad=0.15', fc=BG, ec='none', alpha=0.85 * a))
    label(ax, 15.4, 0.98, 'a slice; the ring cuts it twice', a * at(t, s7 + 0.8, 0.6) * (1 - zoom) * (1 - at(t, s8, 0.5)), GREY, 22, ha='right', bbox=dict(boxstyle='round,pad=0.15', fc=BG, ec='none', alpha=0.85 * a * (1 - zoom)))
    if zoom > 0:                                             # one place: seven of its rays, each with its share, which it carries unchanged
        P = np.array([1.35, -0.9, 0.85])
        N, I, r0 = the_loop(1.0, P, 0.0, n=8)
        Nf, If, _ = the_loop(1.0, P, 0.0, n=701)
        If = If[::100]
        sh = np.diff(If)
        mid = Nf[50::100]
        S = Scene3(rot3(-0.25 + 0.05 * (t - tn), 0.32), 5.3, 4.4, 1.0)
        join = at(t, tad - 0.1, 1.3)
        cx, cy = 5.3, 4.4
        k1 = 5.6
        for j in range(7):
            e = S.project(sc3(mid[j]) * 3.4)[:2] - np.array([cx, cy])
            ax.plot([cx - e[0], cx + e[0]], [cy - e[1], cy + e[1]], color=GREEN, lw=2.2, alpha=0.75 * zoom * a, zorder=5)
            h = np.array([sh[j].real, sh[j].imag]) * k1
            for m in (0, 1):                                 # its hand, twice, riding along
                f = ((0.22 * (t - tn) + 0.11 * j + 0.5 * m) % 1.0) * 2 - 1
                p = np.array([cx, cy]) + e * f
                al = zoom * a * (1 - join) * math.cos(0.5 * math.pi * f) ** 0.4
                arrow(ax, p[0] - h[0] / 2, p[1] - h[1] / 2, p[0] + h[0] / 2, p[1] + h[1] / 2, al, GOLD, lw=3.2, head=15, zorder=7)
            if join > 0:                                     # the hands laid end to end
                o = np.array([10.3, 3.5]) + k1 * np.array([If[j].real, If[j].imag])
                p = np.array([cx, cy]) + (o - np.array([cx, cy])) * at(t, tad - 0.1 + 0.12 * j, 1.0)
                arrow(ax, p[0], p[1], p[0] + h[0], p[1] + h[1], zoom * a * join, GOLD, lw=3.2, head=15, zorder=7)
        if join > 0:
            o, e = np.array([10.3, 3.5]), k1 * np.array([(1 / r0).real, (1 / r0).imag])
            arrow(ax, o[0], o[1], o[0] + e[0], o[1] + e[1], zoom * a * at(t, tad + 1.3, 0.5), YELLOW, lw=4.5, head=22, zorder=8)
        glowdot(ax, cx, cy, WHITE, zoom * a, ms=14, zorder=9)
        label(ax, 5.3, 0.98, 'each ray keeps its share', zoom * a, GREEN, 24)
        label(ax, 11.9, 2.65, 'add them up', zoom * a * join, YELLOW, 24)
    if e2 > 0 and e3 < 1:                                    # the electric field of the charged ring
        b = a * e2 * (1 - e3)
        Ln = D()['lines']
        n = max(2, int(len(Ln) * lerp(0.35, 1.0, at(t, tq, 1.3))))
        for j in range(Ln.shape[1]):
            X, Z = Ln[:, j, 0], Ln[:, j, 1]
            for s in (1, -1):
                xx, zz = page(s * X[::-1], Z[::-1])
                ax.plot(xx[:n], zz[:n], color=YELLOW, lw=2.2, alpha=0.75 * b, zorder=4)
                f = (0.30 * t + 0.618 * j) % 1.0
                i = int(f * (len(xx) - 1))
                ax.plot([xx[i]], [zz[i]], 'o', color=WHITE, ms=5.5, mec='none', alpha=b * math.sin(math.pi * f), zorder=5)
        for L in D()['inner']:
            for s in (1, -1):
                for v in (1, -1):
                    xx, zz = page(s * L[:, 0], v * L[:, 1])
                    k = max(2, int(len(xx) * at(t, tq + 0.3, 1.0)))
                    ax.plot(xx[:k], zz[:k], color=YELLOW, lw=2.2, alpha=0.75 * b, zorder=4)
                    f = (0.45 * t + 0.31 * L[-1, 0]) % 1.0
                    i = int(f * (len(xx) - 1))
                    ax.plot([xx[i]], [zz[i]], 'o', color=WHITE, ms=5.5, mec='none', alpha=b * math.sin(math.pi * f), zorder=5)
        label(ax, 8.0, 8.05, 'squared: the electric field of a charged hole', b, YELLOW, 28, bbox=dict(boxstyle='round,pad=0.15', fc=BG, ec='none', alpha=0.8 * b))
    if e3 > 0:                                               # the tide: small circles pulled into ovals
        b = a * e3
        F = np.stack([x + 0j, z - 1j], -1)
        r5, r3 = rho ** -5, rho ** -3
        E = 3 * F[:, :, None] * F[:, None, :] * r5[:, None, None] - np.eye(2)[None] * r3[:, None, None]
        E = E.real
        w, U = np.linalg.eigh(E)
        breathe = 0.80 + 0.20 * math.sin(2.6 * (t - tc))
        st = 0.62 * np.tanh(1.3 * np.abs(w)) ** 0.75 * np.sign(w) * e3 * breathe
        ax_ = 0.165 * (1 + st)
        X, Z = page(x, z)
        ang = np.degrees(np.arctan2(U[:, 1, 1], U[:, 0, 1]))
        from matplotlib.collections import EllipseCollection
        s = np.clip(np.abs(st).max(1) / 0.6, 0, 1)
        col = rgb('#4b5a78') + (rgb(TEAL) - rgb('#4b5a78')) * s[:, None]
        ax.add_collection(EllipseCollection(2 * ax_[:, 1], 2 * ax_[:, 0], ang, units='xy', offsets=np.column_stack([X, Z]), offset_transform=ax.transData,
                                            facecolors=np.column_stack([col, np.full(len(x), 0.45 * b)]), edgecolors=np.column_stack([col, np.full(len(x), b)]), linewidths=1.6, zorder=5))
        label(ax, 8.0, 8.05, "cubed: the hole's tide", b * (1 - at(t, to, 0.5)), TEAL, 28, bbox=dict(boxstyle='round,pad=0.15', fc=BG, ec='none', alpha=0.8 * b))
    k = a * at(t, to - 0.1, 0.5)
    if k > 0:
        for j, (s, col) in enumerate((('light rays', GREEN), ('a massless particle', GOLD), ('electricity', YELLOW), ('gravity', TEAL))):
            label(ax, (2.2, 6.0, 9.9, 13.2)[j], 8.05, s, a * at(t, to + 0.22 * j, 0.4), col, 26, bbox=dict(boxstyle='round,pad=0.15', fc=BG, ec='none', alpha=0.8 * k))


# ------------------------------------------------------------------------------------------------------------------- the two hands

def hands_scene(fig, t, B):
    """Beat 9: the ring, as the shift i a is turned to a real one, comes apart into two circles of one sphere, one sliding up, one down, to two points."""
    a = at(t, B.s(9) - 0.1, 0.8) * (1 - at(t, B.s(10) - 0.1, 0.7))
    if a <= 0:
        return
    ax = cam(fig)
    ti, ta, th, tc, ts = (cue(B, 9, f) for f in ('Turn time', 'and the ring', 'one for each', 'each closing', 'The spin is'))
    f = 0.5 * math.pi * np.clip(0.50 * at(t, ta, 1.6) + 0.50 * at(t, tc - 0.1, 1.5), 0, 1)
    S = Scene3(rot3(0.3 + 0.12 * (t - B.s(9)), lerp(0.30, 0.26, at(t, ti, 1.0))), 8.0, 4.4, lerp(1.28, 2.6, at(t, B.s(9) - 0.1, 1.5)))
    n = at(t, ta - 0.6, 0.8)
    u, v = np.meshgrid(np.linspace(0, math.pi, 25), np.linspace(0, 2 * math.pi, 49), indexing='ij')
    if n > 0:
        T = Scene3(S.R, S.cx, S.cy, S.sc)
        T.surface(np.sin(u) * np.cos(v), np.cos(u), np.sin(u) * np.sin(v), '#3a4660', a=0.16, spec=0.10)
        T.draw(ax, a * n, zorder=1.5)
    r, z = math.cos(f), math.sin(f)
    both = at(t, ta - 0.1, 0.5)
    if both < 1:
        the_ring(ax, S, a * (1 - both), lw=5)
    for s, col in ((1, SPIN1), (-1, SPIN2)):
        the_ring(ax, S, a * both, lw=5, col=col, z=s * z, r=r)
        tr = s * 2.2 * t                                     # each hand turns its own way
        for j in range(3):
            g = tr + 2 * math.pi * j / 3 + np.linspace(0, 0.55 * s, 14)
            q = S.project(sc3(np.column_stack([r * np.cos(g), r * np.sin(g), np.full(14, s * z)])))
            if q[:, 2].mean() > -0.15 * r and r > 0.12:
                ax.plot(q[:, 0], q[:, 1], color=WHITE, lw=3.0, alpha=a * both * 0.9, zorder=6, solid_capstyle='round')
                arrow(ax, q[-2, 0], q[-2, 1], q[-1, 0], q[-1, 1], a * both, WHITE, lw=2, head=15, zorder=6.5)
        c = S.project(sc3(np.array([0, 0, s * z])))
        glowdot(ax, c[0], c[1], col, a * at(t, tc + 0.9, 0.6), ms=17, r=4, zorder=8)
        label(ax, 11.6, 4.4 + s * lerp(1.0, 2.0, z), ('one hand', 'the other hand')[s < 0], a * at(t, th - 0.1, 0.5), col, 26, ha='left')
    p = a * at(t, ts - 0.1, 0.5)
    if p > 0:
        y0, y1 = S.project(sc3(np.array([0, 0, -1.0])))[1], S.project(sc3(np.array([0, 0, 1.0])))[1]
        g = at(t, ts - 0.1, 0.9)
        m = 0.5 * (y0 + y1)
        ax.plot([8.0 - 2.6, 8.0 + 2.6], [m, m], color=RED, lw=2, ls=(0, (3, 3)), alpha=0.8 * p, zorder=6)       # where the ring was
        for y, k in ((y1 - 0.18, 1.0), (y0 + 0.18, 0.5)):
            arrow(ax, 8.0, m, 8.0, lerp(m, y, max(g, 0.12)), p * k, WHITE, lw=4, head=24, zorder=7)
        glowdot(ax, 8.0, m, WHITE, p, ms=8, r=2, zorder=8)
        label(ax, 7.7, lerp(m, y1, 0.5), 'spin', p, WHITE, 30, ha='right')
    label(ax, 2.7, 7.35, 'imaginary time', a * at(t, ti - 0.1, 0.6), YELLOW, 26)
    glow(ax, *_quarter(2.7, 6.2, 0.62, f), YELLOW, a * at(t, ti - 0.1, 0.6), lw=3.0, r=2)
    ax.add_patch(mp.Circle((2.7, 6.2), 0.62, fc='none', ec=DIM, lw=1.6, alpha=a * at(t, ti - 0.1, 0.6)))
    glowdot(ax, 2.7 + 0.62 * math.cos(f), 6.2 + 0.62 * math.sin(f), WHITE, a * at(t, ti - 0.1, 0.6), ms=11, r=2)


def _quarter(x, y, r, f):
    g = np.linspace(0, max(f, 1e-3), 30)
    return x + r * np.cos(g), y + r * np.sin(g)


# ----------------------------------------------------------------------------------------------------- the electron, and light's strength

def electron_scene(fig, t, B):
    """Beat 10: the two families of lines of the complex distance's two parts slide apart; then the bound cloud, for one strength after another."""
    a = at(t, B.s(10) - 0.1, 0.8) * (1 - at(t, B.s(11) - 0.2, 0.7))
    if a <= 0:
        return
    ax = cam(fig)
    tc, td, tn, tb, th, tu, tw = (cue(B, 10, f) for f in ('Its equation', 'into distance', 'and angle', 'because that', 'But how', 'Up to', 'any strength'))
    net = a * (1 - at(t, th - 0.2, 0.8))
    apart = at(t, tc + 0.2, 1.4)
    if net > 0:
        w = at(t, tb - 0.1, 0.7)
        f = np.linspace(0, 2 * math.pi, 161)
        cl, cr = (lerp(8.0, 4.3, apart), 4.4), (lerp(8.0, 11.7, apart), 4.4)
        ph = 0.35 * (t - B.s(10))
        for j in range(9):                                   # equal distance: ellipses round the cut ring
            r = 0.32 * j + 0.32 * (ph % 1.0) + 1e-3
            fade = min(1.0, 3 * r) * min(1.0, 3.0 * (3.0 - r))
            if fade > 0:
                x, y = page(np.sqrt(r * r + 1) * np.sin(f), r * np.cos(f), cl, 0.98)
                ax.plot(x, y, color=GOLD, lw=2.4, alpha=net * fade, zorder=3)
        for j in range(12):                                  # equal angle: hyperbolas through the disc
            g = math.pi * (j + 0.5 * math.sin(0.6 * t) * 0.5 + 0.5) / 12
            s = np.linspace(-2.9, 2.9, 81)
            r = np.abs(s)
            for sg in (1, -1):
                x, y = page(sg * np.sqrt(s * s + 1) * math.sin(g), s * math.cos(g), cr, 0.98)
                ax.plot(x, y, color=GREEN, lw=2.2, alpha=0.85 * net, zorder=3)
        for c in (cl, cr):
            ring_cut(ax, net, c, 0.98, disc=0.0)
        label(ax, 4.3, 0.98, 'distance', net * at(t, td + 0.1, 0.5), GOLD, 28)
        label(ax, 11.7, 0.98, 'angle', net * at(t, tn, 0.5), GREEN, 28)
        label(ax, 8.0, 4.4, '+', net * w, WHITE, 60)
        label(ax, 8.0, 8.05, 'the complex distance', net * w, WHITE, 28)
    at_ = a * at(t, th - 0.1, 0.9)
    if at_ > 0:
        d = D()
        lo, hi = 0.17, 0.96
        u = t - th
        v = 0.5 - 0.5 * math.cos(1.15 * max(0.0, u - 0.3))
        al = lerp(lo, hi, v)
        R = _radii(al)
        T = rot3(0.5 * t, 0.35)
        q = d['v'] @ T.T * (0.27 * R)[:, None]
        near = np.clip((q[:, 2] / 4 + 1) / 2, 0.15, 1)
        m = np.hypot(q[:, 0], q[:, 1]) < 3.3
        c = np.column_stack([np.tile(rgb('#9fd8ea'), (len(q), 1)), 0.75 * at_ * near])
        ax.scatter(8.0 + q[m, 0], 5.0 + q[m, 1], s=15, c=c[m], lw=0, zorder=4)
        glowdot(ax, 8.0, 5.0, GOLD, at_, ms=13, zorder=6)
        x = lambda s: 3.6 + 8.2 * s
        ax.plot([x(0), x(1)], [1.35, 1.35], color=GREY, lw=3.4, alpha=at_, solid_capstyle='round', zorder=5)
        ax.plot([x(1)] * 2, [1.10, 1.60], color=RED, lw=3.6, alpha=at_, zorder=5)
        label(ax, x(1) + 0.25, 1.35, 'limit', at_ * at(t, tu - 0.1, 0.4), RED, 24, ha='left')
        glowdot(ax, x(al), 1.35, WHITE, at_, ms=17, r=4, zorder=7)
        label(ax, 3.35, 1.35, "light's strength", at_, WHITE, 24, ha='right')


def _radii(al):
    d = D()
    k = np.searchsorted(d['al'], al)
    k = min(max(1, k), len(d['al']) - 1)
    f = (al - d['al'][k - 1]) / (d['al'][k] - d['al'][k - 1])
    return d['R'][k - 1] + (d['R'][k] - d['R'][k - 1]) * f


# ------------------------------------------------------------------------------------------------------------------------ the cone

def recall(ax, t, B, a):
    """What was read off the rays, in the words of the voice: places, particles, gravity, each at the end of a ray."""
    if a <= 0:
        return
    from matplotlib.collections import EllipseCollection
    back = at(t, cue(B, 11, 'All the rays') - 0.5, 0.8)
    for k, (word, (x, y), col, nm) in enumerate((('places', (3.1, 4.4), GOLD, 'places'), ('particles', (8.0, 7.05), WHITE, 'particles'), ('gravity', (12.9, 4.4), TEAL, 'gravity'))):
        g = at(t, cue(B, 11, word) - 0.55, 0.7) * (1 - back)
        if g <= 0.01:
            continue
        c0 = np.array([J.CX, J.CY])
        c = c0 + (np.array([x, y]) - c0) * g
        glow(ax, [c0[0], c[0]], [c0[1], c[1]], GREEN, a * g, lw=3.0, r=2, zorder=2)
        q = 1.15 * g
        ax.add_patch(mp.Circle(c, q, fc=BG, ec='none', alpha=a, zorder=2.5))
        if k == 0:
            glass(ax, c[0], c[1], q, GOLD, a * g)
            dots_on(ax, c[0], c[1], q, rot3(0.5 * t, 0.3), GOLD, a * g, s=16)
        else:
            X, Z = np.meshgrid(np.linspace(-1, 1, 7), np.linspace(-1, 1, 7))
            m = np.hypot(X, Z) < 1.04
            X, Z = X[m] * 2.1, Z[m] * 2.1 + 1e-3
            v = 1 / far(X, Z)
            if k == 1:
                h = v / np.abs(v) * 0.30 * np.tanh(1.2 * np.abs(v)) ** 0.6 * g
                ax.quiver(c[0] + q * X / 2.1, c[1] + q * Z / 2.1, h.real, h.imag, angles='xy', scale_units='xy', scale=1, color=GOLD, alpha=a * g, width=0.0026, headwidth=4,
                          headlength=4.6, headaxislength=4, pivot='mid', zorder=5)
            else:
                F = np.stack([X + 0j, Z - 1j], -1)
                E = (3 * F[:, :, None] * F[:, None, :] * (v ** 5)[:, None, None] - np.eye(2)[None] * (v ** 3)[:, None, None]).real
                w, U = np.linalg.eigh(E)
                st = 0.60 * np.tanh(1.3 * np.abs(w)) ** 0.75 * np.sign(w) * (0.8 + 0.2 * math.sin(3 * t))
                ax.add_collection(EllipseCollection(0.30 * g * (1 + st[:, 1]), 0.30 * g * (1 + st[:, 0]), np.degrees(np.arctan2(U[:, 1, 1], U[:, 0, 1])), units='xy',
                                                    offsets=np.column_stack([c[0] + q * X / 2.1, c[1] + q * Z / 2.1]), offset_transform=ax.transData, facecolors=mix(BG, TEAL, 0.4),
                                                    edgecolors=TEAL, linewidths=1.6, alpha=a * g, zorder=5))
        label(ax, c[0], c[1] - (1.65 if k != 1 else -1.45 + 0.0), nm, a * g, col, 26) if k != 1 else label(ax, c[0] + 1.5, c[1], nm, a * g, GOLD, 26, ha='left')


def cone_scene(fig, t, B):
    """Beat 11: one point, all the rays through it, the cone; time up, space across, and seven directions of it."""
    s = B.s(11)
    if t < s - 0.1:
        return
    ax = cam(fig)
    tr, tc, to, tp, te, tv = (cue(B, 11, f) for f in ('All the rays', 'make a cone', 'one direction', 'and the rest is space', 'In eight', 'is seven'))
    end = B.e(11) - 0.95                                     # from here on exactly the shared picture
    full = at(t, tc - 0.3, 1.0)
    S = J.cone(ax, a=full)
    if t >= end:
        return
    off = 1 - at(t, end - 0.7, 0.6)
    recall(ax, t, B, 1 - full)
    glowdot(ax, J.CX, J.CY, WHITE, (1 - full) * at(t, s - 0.1, 0.6), ms=lerp(14, 9, full), zorder=6)
    n = 30
    g = np.array([at(t, tr - 0.2 + 1.3 * ((7 * k) % n) / n, 0.8) for k in range(n)])
    f = 2 * math.pi * np.arange(n) / n + 0.25 * (t - s)
    la = off * (1 - 0.55 * full)
    seg, col = [], []
    for k in range(n):
        d = np.array([math.cos(f[k]), 1.0, math.sin(f[k])]) * 3.0 * g[k]
        q = S.project(np.array([-d, d]))
        seg.append(q[:, :2])
        col.append(tuple(rgb(GREEN)) + (la * min(1.0, 2 * g[k]) * 0.9,))
        h = ((0.35 * t + 0.618 * k) % 1.0) * 2 - 1
        p = S.project(d * h)
        ax.plot([p[0]], [p[1]], 'o', color=WHITE, ms=5, mec='none', alpha=la * g[k] * (1 - abs(h)) ** 0.5, zorder=6)
    if la > 0:
        ax.add_collection(LineCollection(seg, colors=col, linewidths=2.2, zorder=3.5))
    w = off * at(t, to - 0.1, 0.6)
    if w > 0:
        arrow(ax, J.CX, J.CY, J.CX, J.CY + 3.0 * at(t, to - 0.1, 0.7), w, GOLD, lw=5, head=26, zorder=8)
        label(ax, J.CX + 0.35, J.CY + 3.15, 'time', w, GOLD, 28, ha='left')
    m = off * at(t, tp - 0.1, 0.6)
    if m > 0:                                                # the directions of space: three, then seven
        sev = at(t, te + 0.1, 0.9)
        for k in range(7):
            g_ = at(t, tp - 0.1 + 0.12 * k, 0.6) if k < 3 else at(t, te + 0.15 + 0.16 * (k - 3), 0.5)
            q0 = 2 * math.pi * k / 3 if k < 3 else 2 * math.pi * (k - 3 + 0.5) / 4
            q1 = 2 * math.pi * {0: 0, 1: 2, 2: 5, 3: 1, 4: 3, 5: 4, 6: 6}[k] / 7
            an = lerp(q0, q1 if k else 0.0, sev) + 0.35
            d = np.array([math.cos(an), 0.0, math.sin(an)]) * 3.7 * g_
            q = S.project(d)
            if g_ > 0.05:
                arrow(ax, J.CX, J.CY, q[0], q[1], m * g_, BLUE, lw=4.0, head=20, zorder=7.5)
        label(ax, J.CX + 4.2, J.CY - 0.1, 'space', m * (1 - sev), BLUE, 28, ha='left')
        label(ax, J.CX + 4.2, J.CY - 0.1, 'seven of space', m * sev, BLUE, 28, ha='left')


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ray_scene(fig, t, B)
    twist_scene(fig, t, B)
    hole_rays(fig, t, B)
    sum_scene(fig, t, B)
    slice_scene(fig, t, B)
    hands_scene(fig, t, B)
    electron_scene(fig, t, B)
    cone_scene(fig, t, B)
    ax = cam(fig, zorder=9)
    heading(ax, TITLE, at(t, 1.6, 0.8) * (1 - at(t, B.e(1) - 0.6, 0.6)))
