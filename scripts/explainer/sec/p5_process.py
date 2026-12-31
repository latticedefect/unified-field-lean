"""Paying in spin: the Penrose process, to the bottom.

The idea: two pictures. First a line with a mirror at one half: a body that bursts into two flashes shares its worth between them, half plus and half
minus half its speed past a lamp held still. On the shell that speed is the speed of light, so the flash behind is worth nothing; deeper, less than
nothing. Then a map, spin across and mass up, with its lines of equal area: a hole may not drop below its line, so the only way to lose mass is a thin
wedge; and the wedge is the shell, its two sides a burst at the outer rim and a burst at the horizon. Walks, the primes' holes and waves are moves on
that one map. Beyond p3_penrose (the event, the triangle, the sheet): why the flash behind is worth less, and why the whole trade is one wedge.

Claims:
- the opening hole is the shared picture (M = 1, a = 0.9); it is speeded up to a = 0.99 as we swing round to look down its axis
- the flash of a lamp at rest: the null directions of the metric on the equator, each followed at its first speed for a while ("drawn large"): a circle
  dragged round; the lamp is inside it outside the shell, on its rim exactly on the shell, r = 2M -> d_t is null there: Dec24/PenroseProcess/PenroseProcess.lean
  kerr_dt, kerr_dt_pos_iff; the rates: Dec30/ShannonGravity/MirrorRing.lean light_round_iff (p3_penrose null_rates)
- the burst: a body of unit mass and unit energy (at rest far away) at a turning point at r breaks into two flashes at turning points: energies
  E = (1 +- sqrt(2M/r))/2, so sum 1 and product (1 - 2M/r)/4, a quarter of the squared rate of a clock at rest -> PenroseProcess.lean split_energies,
  split_energies_metric, split_roots. sqrt(2M/r) is the body's speed past something at rest there: E = gamma sqrt(-g_tt) = 1 -> classical, two lines. (No
  body can be at rest inside the shell, so the lamp that marks the place goes out there, and the same number is more than one.) So the pair lies evenly about one half: a parabola on its side, against
  1/r; "half each far out" is its tip, r -> infinity
- the flash behind is worth nothing on the shell and less inside -> split_neg_iff; "at most about a fifth more, this way": escape_le, escape_extremal,
  numbers (20.7%). The statement is for this burst; other ways of splitting are not covered by it. The burst drawn at r = 1.25 gains 13%
- the orbits: three bursts at r = 3.2, 2, 1.25, a = 0.99: body and both flashes integrated from Carter's radial equation
  (Dec24/GravityLaw/KerrGeodesic/Carter.lean radial_equation), in Kerr-Schild coordinates. The Lean constructs no orbit
- the map: lines of equal area M^2 = m^2 + J^2/(4 m^2) -> christodoulou; the edge J = M^2 -> angMom_le_mass_sq; each line meets the edge at one point,
  J = 2 m^2, and touches it: (J/2m - m)^2 = 0, algebra; no horizon past it -> classical
- "the area can't shrink": Hawking's area theorem, classical physics, hence "quantum effects aside"; along any change it grows exactly when dM >= Omega dJ
  -> area_grows_iff, area_fixed_iff (Dec24/GravityLaw/Horizon/AreaLaw.lean first_law). To lose mass costs spin -> penrose_step
- the wedge is the shell: the flash behind has E = w L with w = (a - sqrt D)/(r^2 + a^2 - a sqrt D), D = r^2 - 2Mr + a^2 (from Turning, the step in the
  proof of split_energies), and w is the rate at which light aimed backwards is carried round there, the smaller root of g(d_t + w d_phi) = 0: light at a
  turning point has E = w L. So the tilt of the move is that rate: 0 at the rim, r = 2M, Omega = a/(r+^2 + a^2), the slope of the line of equal area, at the
  horizon; it is why the lamp of beat 0 and the wave of beat 8 obey the same rule. MirrorRing.lean flash_rate, wedge, debt_is_paid. The flash is drawn held
  on its circle, at the clock of the marks on the hole
- perfect steps from full spin end at M/sqrt 2: 29.3% taken -> extractable_extremal, numbers; the shell closes with the spin (r+ -> 2M). Eight dimensions, three
  equal spins, at the extremal spin: 59.2% -> MyersPerryProcess.lean cell_irr, cell_numbers (mass parameter). Only for equal spins: with one spin alone, which
  has no greatest value there, the locked part goes to nothing (computed from Myers and Perry's formulas)
- the sloppy walk: every burst a fifth of the way from the horizon to the rim: dM/dJ = w, integrated: ends at 0.880 of the mass, 12% taken -> computed
- the primes' holes: M : a = (q + 1)/4 : sqrt q/2, roots q and 1, drawn at one mass; share of the mass SQUARED that is locked = q/(q + 1), larger root over the sum, the rest is the spin's (irrSqInner_eq_rot);
  the resting masses on the map are the square roots
  -> irrShare_photon, irrShare_hole; a/M = 2 sqrt q/(q + 1) falls with q -> algebra
- a wave (scalar) of frequency w and winding m moves the hole by a multiple of (dJ, dM) = (m, w): slope w/m, the turning of its pattern. Below the line
  exactly when w < m Omega -> superradiant_iff_area; then it comes back larger and the hole's move is a Penrose step -> Dec24/GravityLaw/Greybody/
  ModeStability.lean holeR_gt_one, HoleArea.lean superradiance_is_penrose_step, hole_area_change (the area grows by a square either way)
- the wave drawn: the l = m = 1 solution of the tree's radial equation (Greybody/Potential.lean Qr), ingoing at the horizon, a = 0.95, on the equator in
  Kerr-Schild coordinates; "back" is |R|^2 computed, at most about 0.3% more for this wave. One solution at each speed, mixed between computed speeds
- light near the edge leaves on a spiral -> Dec25/HoleComplexTime/ComplexTime.lean ray, ray_turn; the shared picture grows 1.9 times a turn (a/M = 0.995 in
  distance from the edge). "Knew it already, as a staircase": L. S. and R. Penrose, British Journal of Psychology 49, 1958; the process is Penrose 1969
Not used from the spec: the complex time running up (penrose_process_time) against the Ricci flow (universe_hole_flow): it needs a time the film has not
introduced, and the match of universes to holes there is a definition.
"""
from engine import cue as word_at
from kit import *
from p4_join import hole, spiral, CX, CY
from sec.p3_kerr import draw_hole
from sec.p3_penrose import top, null_rates, circle, horizons

TITLE = 'Paying in spin'
BEATS = [
    ("What is so special about that shell? Hold a lamp still, and let it flash. Near the hole, space is dragged round, and the flash goes with it. "
     "On the shell, the lamp sits on the very edge of its own light. Just to stand still takes the speed of light.", 0.3),
    ("Now let something fall, and at the bottom of its swing burst into two flashes, one ahead, one behind. Far out, each carries half of its worth. "
     "Closer in, it's moving faster, so the one ahead takes more, and the one behind gets less.", 0.2),
    ("On the shell, where standing still takes the speed of light, the flash behind is worth nothing. Deeper still, it's worth less than nothing. "
     "The hole swallows a debt, and the other flash climbs out with more than fell in: this way, at most about a fifth more.", 0.4),
    ("So what did the hole pay? Put every hole on one map: spin across, mass up. Each line joins holes whose horizons have equal area, and each just touches the edge. "
     "Past the edge there's too much spin for a horizon.", 0.2),
    ("Quantum effects aside, the area can't shrink, so your hole may never drop below its line. To lose mass, it has to leave through this thin wedge, "
     "and every way out costs spin.", 0.3),
    ("And that wedge is the shell. The move tilts by how fast the swallowed light goes round. At the outer rim it stands still, so the hole slides along "
     "the top: it loses spin, and you get nothing. At the horizon it turns with the hole, and the move runs along its line. Nothing is wasted.", 0.4),
    ("Start from the fastest hole, take only perfect steps, and it glides down its line until it stops turning. That's all there was to take: a little "
     "under a third, and in eight dimensions, spun equally in every plane, nearer three fifths. Be sloppy, and it ends on a higher line, with more locked in for good.", 0.3),
    ("The primes' holes are on this map too. Of the mass squared, what stays locked is the larger root's share. The bigger the prime, the slower its hole "
     "turns, and the less there is to take.", 0.2),
    ("A wave that turns with the hole can do it too. Swallowed, it would move the hole up and to the right, and the slower its pattern turns, the flatter the move. Slower than "
     "the hole itself, and the move would fall below the line. That's forbidden. All that's left is the opposite move, out through the wedge, and the wave "
     "comes back larger than it went in.", 0.3),
    ("What does get out near the edge leaves on a spiral. And Penrose knew that spiral already, as a staircase.", 0.0),
]


def cue(B, i, frag):
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    """In over d seconds, from just before t0."""
    return ease((t - t0 + 0.15) / d)


def gone(t, t0, d=0.5):
    return 1 - ease((t - t0) / d)


M0, A0 = 1.0, 0.99                                  # the hole of the bursts
BURST = (3.2, 2.0, 1.25)                            # outside the shell, on it, inside it
AM = 0.95                                           # the hole on the map
SLOPPY = 0.2                                        # how far up the shell the sloppy bursts are: a fifth of the way from the horizon to the rim


# ------------------------------------------------------------------------------------------------------------ computed from the metric

def Del(M, a, r):
    return r * r - 2 * M * r + a * a


def split(M, a, r):
    """Energies and spins of the two flashes of a unit body of unit energy at a turning point at r: E = (1 +- sqrt(2M/r))/2, and
    E (r^2 + a^2) - a L = +- sqrt(Del) (L - a E) with Y1 Y2 = -r^2/4 for Y = L - a E (the steps of split_energies)."""
    s = math.sqrt(max(0.0, Del(M, a, r)))
    e1 = (1 + math.sqrt(2 * M / r)) / 2
    y1 = e1 * r * r / (a + s)
    e2, y2 = 1 - e1, -r * r / (4 * y1)
    return e1, y1 + a * e1, e2, y2 + a * e2


def behind_rate(M, a, r):
    """Energy over spin of the flash behind: the slope of the hole's move on the map. Nothing at the rim, the hole's own rate at the horizon."""
    s = math.sqrt(max(0.0, Del(M, a, r)))
    return (a - s) / (r * r + a * a - a * s)


def path(E, L, mu, R0, out, rstop, h=2e-3):
    """An equatorial geodesic from its turning point R0 (Carter's radial equation, differentiated), in Kerr-Schild coordinates: r, angle."""
    M, a = M0, A0
    acc = lambda r: (E * (r * r + a * a) - a * L) * 2 * E * r - (r - M) * ((L - a * E) ** 2 + mu * r * r) - Del(M, a, r) * mu * r
    r, w, R, W = R0, 0.0, [R0], [0.0]
    if abs(acc(r)) < 1e-9:
        w = 1e-6 if out else -1e-6
    while ((r < rstop) if out else (r > rstop)) and len(R) < 60000:
        k1 = (w, acc(r)); k2 = (w + h / 2 * k1[1], acc(r + h / 2 * k1[0]))
        k3 = (w + h / 2 * k2[1], acc(r + h / 2 * k2[0])); k4 = (w + h * k3[1], acc(r + h * k3[0]))
        r += h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        w += h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        R.append(r); W.append(w)
    return np.array(R), np.array(W), h


def angle(R, W, h, E, L, mu):
    M, a = M0, A0
    P = E * (R * R + a * a) - a * L
    K = (L - a * E) ** 2 + mu * R * R
    q = np.where(W <= 0, K / (P - W), (P + W) / Del(M, a, R))
    f = (L - a * E) + a * q
    return np.concatenate([[0], np.cumsum((f[1:] + f[:-1]) / 2 * h)])


def separation(a, om, m, l, N=24):
    """The separation constant of the scalar wave (Greybody.hole_wave's angular equation), in spherical harmonics."""
    ls = np.arange(abs(m), abs(m) + N)
    C = np.zeros((N, N))
    for i, L in enumerate(ls[:-1]):
        C[i, i + 1] = C[i + 1, i] = math.sqrt(((L + 1) ** 2 - m * m) / (4.0 * (L + 1) ** 2 - 1))
    H = np.diag(ls * (ls + 1.0) - 2 * a * om * m) + a * a * om * om * (np.eye(N) - C @ C)
    return float(np.linalg.eigvalsh(H[:N - 3, :N - 3])[l - abs(m)])


def mode(M, a, om, m, l, rs):
    """The solution of the radial equation (Greybody.Qr) that is purely ingoing at the horizon, on the radii rs, in ingoing Kerr-Schild
    coordinates, and |R|^2 - 1, what comes back less what was sent."""
    from scipy.integrate import solve_ivp
    d = math.sqrt(M * M - a * a)
    rp, rm = M + d, M - d
    lam, k = separation(a, om, m, l), om - m * a / (2 * M * rp)
    De = lambda r: (r - rp) * (r - rm)
    V = lambda r: De(r) / (r * r + a * a) ** 2 * (lam + (De(r) + 2 * r * (r - M)) / (r * r + a * a) - 3 * r * r * De(r) / (r * r + a * a) ** 2)
    Q = lambda r: (om - m * a / (r * r + a * a)) ** 2 - V(r)
    g = lambda r, y: [y[1] * (r * r + a * a) / De(r), -Q(r) * y[0] * (r * r + a * a) / De(r)]
    far = 400 / om
    s = solve_ivp(g, (rp + 1e-6, far), [1 + 0j, -1j * k], rtol=1e-9, atol=1e-12, method='DOP853', dense_output=True)
    u, up, q = s.y[0, -1], s.y[1, -1], math.sqrt(Q(far))
    A, Bk = (u + 1j * up / q) / 2, (u - 1j * up / q) / 2
    u = s.sol(rs)[0]
    km, kp = (rp - rm) / (2 * (rm * rm + a * a)), (rp - rm) / (2 * (rp * rp + a * a))
    star = rs + np.log(rs - rp) / (2 * kp) - np.log(rs - rm) / (2 * km)
    sharp = a / (rp - rm) * np.log((rs - rp) / (rs - rm))
    # e^(-i om t + i m phi) with t = t_KS + r - r*, phi = phi_KS - r#
    return u / np.sqrt(rs * rs + a * a) * np.exp(-1j * om * (rs - star) - 1j * m * sharp) / abs(A), abs(Bk / A) ** 2 - 1


def walk(M, J, f, n=3000):
    """The hole's way down the map when every burst is a share f of the way from the horizon to the rim: dM/dJ = behind_rate."""
    out, h = [(J, M)], J / n
    def g(J, M):
        a = J / M
        rp = M + math.sqrt(max(0.0, M * M - a * a))
        return behind_rate(M, a, rp + f * (2 * M - rp))
    for _ in range(n):
        k1 = g(J, M); k2 = g(J - h / 2, M - h / 2 * k1); k3 = g(J - h / 2, M - h / 2 * k2); k4 = g(max(J - h, 1e-12), M - h * k3)
        M -= h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        J -= h
        out.append((max(J, 0.0), M))
    return np.array(out)


WX = np.array([2.0, 1.7, 1.45, 1.25, 1.1, 0.99, 0.9, 0.8, 0.7, 0.6])      # the wave's pattern speed over the hole's own
WR = np.linspace(1.3125, 9.0, 420)


def prepare(work):
    f = data_path(work, 'p5_process.npz')
    if os.path.exists(f):
        return
    out = {}
    for k, R0 in enumerate(BURST):
        e1, l1, e2, l2 = split(M0, A0, R0)
        for nm, E, L, mu, away, stop in (('in', 1.0, l1 + l2, 1.0, True, 17.0), ('out', e1, l1, 0.0, True, 17.0), ('neg', e2, l2, 0.0, False, 0.9)):
            R, W, h = path(E, L, mu, R0, away, stop)
            if nm == 'in':
                R, W = R[::-1], -W[::-1]
            ph = angle(R, W, h, E, L, mu)
            if nm == 'in':
                ph = ph - ph[-1]
            s = max(1, len(R) // 900)
            out[f'{nm}{k}'] = np.stack([np.append(R[::s], R[-1]), np.append(ph[::s], ph[-1])])
    out['sloppy'] = walk(1.0, 1.0, SLOPPY)[::25]
    Om = AM / (2 * (1 + math.sqrt(1 - AM * AM)))
    F, G = zip(*(mode(1.0, AM, x * Om, 1, 1, WR) for x in WX))
    out['field'], out['gain'] = np.array(F), np.array(G)
    np.savez(f, **out)


@lru_cache(maxsize=1)
def data():
    d = np.load(data_path(workdir(), 'p5_process.npz'))
    return {k: d[k] for k in d.files}


@lru_cache(maxsize=None)
def orbit(nm, k):
    r, ph = data()[f'{nm}{k}']
    z = (r + 1j * A0) * np.exp(1j * (ph + math.radians(TURNED[k])))
    return z.real, z.imag


TURNED = (0, 0, 0)                                  # each burst is drawn with the map turned, so that both flashes stay on the left of the frame


# ------------------------------------------------------------------------------------------------------------------- the frame

def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    ax = cam(fig)
    s1, s3 = B.s(1), B.s(3)
    if t < s3 + 1.5:
        act_hole(ax, t, B)
    if t < s1 + 0.7:
        act_lamp(ax, t, B)
    if s1 - 0.2 < t < s3 + 0.8:
        act_burst(ax, t, B)
        act_worth(ax, t, B)
    if t > s3 - 0.1:
        act_map(fig, t, B)
    if t > B.s(9) - 0.7:
        act_spiral(ax, t, B)


def place(t, B):
    """Centre and scale of the hole seen down its axis, before the map."""
    s1, s3 = B.s(1), B.s(3)
    return keyed(t, [(0.6, (CX, CY, 1.75)), (2.6, (4.9, 4.4, 1.30)), (s1 - 0.1, (4.9, 4.4, 1.30)), (s1 + 1.2, (5.6, 4.4, 0.86)),
                     (cue(B, 1, 'two flashes') - 0.5, (5.6, 4.4, 0.86)), (cue(B, 1, 'two flashes') + 0.6, (4.15, 4.4, 0.86)),
                     (cue(B, 2, 'Deeper') - 0.4, (4.15, 4.4, 0.86)), (cue(B, 2, 'Deeper') + 0.9, (4.15, 4.4, 1.15)),
                     (s3 - 0.1, (4.15, 4.4, 1.15)), (s3 + 0.9, (*pt(*HOME), 0.17))])


def act_hole(ax, t, B):
    if t < 0.62:
        hole(ax, t)
        return
    tip = ease((t - 0.62) / 2.0)
    cx, cy, sc = place(t, B)
    spin = lerp(0.9, A0, tip)
    if tip < 1:
        draw_hole(ax, 1.0, spin, cx, cy, sc, 40.0 + t, al=min(1.0, (1 - tip) / 0.35), pitch=lerp(0.36, math.pi / 2, tip), dust=1 - tip)
    al = ease((tip - 0.5) / 0.4) * gone(t, B.s(3) + 1.0, 0.4)
    top(ax, cx, cy, sc, M0, spin, t, al, inner=False)


# ------------------------------------------------------------------------------------------------------------------- the lamp

LAMP = (5.2, 2.9, 2.0)


def front(r, u, n=72):
    """The edge of a flash let go at (r, 0), u units of far-off time later: all the ways light can leave (the null directions of the metric on the
    equator), each followed at its first speed. Offsets in radius and in angle."""
    lo, hi, _ = null_rates(M0, A0, r)
    w = (lo + hi) / 2 - (hi - lo) / 2 * np.cos(np.linspace(0, 2 * math.pi, n))
    gff = r * r + A0 * A0 + 2 * M0 * A0 * A0 / r
    v = np.sqrt(np.maximum(0, (w - lo) * (hi - w)) * gff * Del(M0, A0, r)) / r * np.where(np.arange(n) < n / 2, 1, -1)
    return u * v, u * w


def flash(ax, cx, cy, sc, r, u, a, th0, lw=3.0, fill=0.10):
    dr, dp = front(r, u)
    R = sc * np.sqrt(np.maximum(0.1, r + dr) ** 2 + A0 * A0)
    x, y = cx + R * np.cos(th0 + dp), cy + R * np.sin(th0 + dp)
    ax.add_patch(mp.Polygon(np.column_stack([x, y]), closed=True, fc=GREEN, alpha=fill * a, lw=0, zorder=6))
    glow(ax, x, y, GREEN, a, lw=lw, r=2, zorder=6.2)


def act_lamp(ax, t, B):
    c_hold, c_fl, c_near, c_drag, c_shell, c_edge, c_just = (cue(B, 0, f) for f in (
        'Hold a', 'let it', 'Near the', 'the flash goes', 'On the shell', 'on the very', 'Just to'))
    al = at(t, c_hold) * gone(t, B.s(1) - 0.1)
    if al <= 0:
        return
    cx, cy, sc = place(t, B)
    th0 = 0.0
    r = keyed(t, [(c_near - 0.5, LAMP[0]), (c_near + 0.5, LAMP[1]), (c_shell - 0.5, LAMP[1]), (c_shell + 0.5, LAMP[2])])
    R = sc * math.sqrt(r * r + A0 * A0)
    x, y = cx + R * math.cos(th0), cy + R * math.sin(th0)
    # the line the lamp hangs on
    ax.plot([x, 16.2], [y, y], color=GREY, lw=1.8, alpha=0.7 * al, zorder=5)
    # flashes, let go again and again where it hangs; the last one at each place stays, faint
    stops = [(c_fl, c_near - 0.6, LAMP[0], 1.7), (c_near + 0.55, c_shell - 0.6, LAMP[1], 1.7), (c_shell + 0.55, B.s(1) + 0.3, LAMP[2], 1.9)]
    for k, (t0, t1, rr, big) in enumerate(stops):
        if t < t0:
            continue
        per = 1.5
        u = (min(t, t1) - t0) / per
        v = u % 1.0
        live = gone(t, t1, 0.4)
        n = int(u)
        if live > 0:
            flash(ax, cx, cy, sc, rr, big * ease_out(v), al * live * (1 if v < 0.75 else (1 - v) / 0.25), th0)
        if n >= 1 or t > t1:
            flash(ax, cx, cy, sc, rr, big, al * (0.35 if t > t1 else 0.22), th0, lw=1.8, fill=0.04)
            if t > t1:
                q = sc * math.sqrt(rr * rr + A0 * A0)
                ax.plot([cx + q * math.cos(th0)], [cy + q * math.sin(th0)], 'o', ms=8, mfc=BG, mec=WHITE, mew=1.8, alpha=0.7 * al, zorder=8)
    glowdot(ax, x, y, YELLOW, al, ms=14, zorder=9)
    txt(ax, cx, cy + sc * 2.24 + 0.4, 'the shell', at(t, c_shell) * al, size=26, color=PURPLE, ha='center')
    txt(ax, 9.3, 1.9, 'standing still takes\nthe speed of light', at(t, c_just) * al, size=30, color=YELLOW, linespacing=1.15)


# ------------------------------------------------------------------------------------------------------------------- the burst

def bursts(B):
    """(which, falls from, bursts at, gone by)"""
    return ((0, B.s(1) + 0.3, cue(B, 1, 'burst'), cue(B, 1, 'Closer in') - 0.2),
            (1, cue(B, 1, 'takes more') - 0.3, cue(B, 2, 'the speed of'), cue(B, 2, 'Deeper') + 0.6),
            (2, cue(B, 2, 'Deeper') - 0.3, cue(B, 2, 'less than nothing') + 0.1, B.s(3) + 0.1))


def act_burst(ax, t, B):
    cx, cy, sc = place(t, B)
    clip = mp.Rectangle((0, 0), 8.55, 9, transform=ax.transData)
    dep = depth(t, B)
    if dep > 0.02:                                                          # where it bursts: the circle that comes in
        R = sc * math.sqrt(1 / dep ** 2 + A0 * A0)
        if R < 12 and t < cue(B, 2, 'this way'):
            th = np.linspace(0, 2 * math.pi, 200)
            ln, = ax.plot(cx + R * np.cos(th), cy + R * np.sin(th), color=WHITE, lw=1.6, ls=(0, (3, 5)),
                          alpha=0.6 * at(t, B.s(1) + 0.6) * gone(t, cue(B, 2, 'The hole swallows')), zorder=4)
            ln.set_clip_path(clip)
    c_close, c_deep = cue(B, 1, 'Closer in'), cue(B, 2, 'Deeper')
    lamp = 0.75 * at(t, c_close + 0.2, 0.6) * gone(t, c_deep - 0.1, 0.4)
    if lamp > 0 and dep > 0.02:                                             # a lamp held still where it will burst; past the shell none can be
        z = (1 / dep + 1j * A0) * sc
        if abs(z) < 5.2:
            glowdot(ax, cx + z.real, cy + z.imag, YELLOW, lamp, ms=12, zorder=8)
    for k, t0, tb, t1 in bursts(B):
        al = at(t, t0, 0.5) * gone(t, t1)
        if al <= 0 or t < t0:
            continue
        P = lambda nm: (cx + sc * orbit(nm, k)[0], cy + sc * orbit(nm, k)[1])
        def run(nm, p, col, a, lw=3.2):
            x, y = P(nm)
            m = max(2, int(min(1.0, p) * len(x)))
            for w, q in ((lw * 2.4, 0.12), (lw, 1.0)):
                ln, = ax.plot(x[:m], y[:m], color=col, lw=w, alpha=q * a, zorder=6, solid_capstyle='round')
                ln.set_clip_path(clip)
            return x[m - 1], y[m - 1]
        x, y = P('in')
        n0 = int(np.argmax(np.hypot(x - cx, y - cy) < 7.6))                 # it comes in from the rim of the picture
        p = min(1.0, max(0.0, (t - t0) / (tb - t0)))
        m = n0 + max(2, int(p * (len(x) - n0)))
        ln, = ax.plot(x[n0:m], y[n0:m], color=WHITE, lw=2.4, alpha=0.75 * al * (1 - 0.6 * ease((t - tb) / 1.0)), zorder=5)
        ln.set_clip_path(clip)
        if p < 1:
            glowdot(ax, x[m - 1], y[m - 1], WHITE, al, ms=16, zorder=9)
            continue
        glowdot(ax, x[-1], y[-1], YELLOW, al * math.exp(-((t - tb) / 0.35) ** 2), ms=30, zorder=9)
        q = (t - tb) / (3.0 if k < 2 else max(3.0, cue(B, 2, 'this way') - tb))
        gx, gy = run('out', q ** 1.0, GREEN, al)
        if q < 1 and gx < 8.4:
            glowdot(ax, gx, gy, GREEN, al, ms=16, zorder=9)
        if k == 2:                                                          # what this one gained: (sqrt(2M/r) - 1)/2 at r = 1.25 M
            txt(ax, max(0.7, gx + 0.55), lerp(min(8.15, gy), 7.55, ease((1.6 - gx) / 0.9)), f'+ {100 * (split(M0, A0, BURST[2])[0] - 1):.0f}%', al * at(t, cue(B, 2, 'with more')), size=26, color=GREEN, slide=0)
        q = (t - tb) / 2.4
        gx, gy = run('neg', q, RED, al * (1 - 0.45 * ease(q - 1)))
        glowdot(ax, gx, gy, RED, al * gone(t, tb + 1.9), ms=14, zorder=9)


# ------------------------------------------------------------------------------------------------- what the two flashes are worth

GX, GW, GY, GH = 9.4, 4.7, 2.35, 4.3                # across: one over the radius of the burst, from 0 to 1/M; up: energy, from nothing to all of it


def depth(t, B):
    c_far, c_close, c_shell, c_deep, c_less, c_most = (cue(B, 1, 'Far out'), cue(B, 1, 'Closer in'), cue(B, 2, 'the speed of'), cue(B, 2, 'Deeper'),
                                                       cue(B, 2, 'less than nothing'), cue(B, 2, 'this way'))
    return keyed(t, [(c_far - 0.6, 1 / BURST[0]), (c_far + 1.0, 0.0), (c_close + 0.1, 0.0), (c_shell, 0.5), (c_deep, 0.5), (c_less + 0.1, 1 / BURST[2]),
                     (c_most, 1 / BURST[2]), (c_most + 1.2, 1.0)])


def act_worth(ax, t, B):
    c_two, c_ah, c_be, c_half, c_noth, c_less, c_most, c_fifth = (cue(B, 1, 'two flashes'), cue(B, 1, 'one ahead'), cue(B, 1, 'one behind'), cue(B, 1, 'half of'),
        cue(B, 2, 'worth nothing'), cue(B, 2, 'less than nothing'), cue(B, 2, 'this way'), cue(B, 2, 'about a fifth'))
    al = at(t, c_two - 0.2, 0.8) * gone(t, B.s(3) - 0.1, 0.7)
    if al <= 0:
        return
    Y = lambda e: GY + GH * e
    X = lambda d: GX + GW * d
    dep = depth(t, B)
    # nothing, half, all
    for e, c, s, w, t0 in ((0, GREY, 'nothing', 2.4, c_two), (1, GREY, 'all of it', 1.8, c_two), (0.5, YELLOW, 'half', 2.4, c_half - 0.2)):
        a = al * at(t, t0)
        ax.plot([GX, GX + GW], [Y(e)] * 2, color=c, lw=w, alpha=0.9 * a, zorder=3, ls='-' if e != 0.5 else (0, (6, 4)))
        txt(ax, GX + GW + 0.18, Y(e), s, a, size=24, color=c, slide=0)
    ax.add_patch(mp.Rectangle((GX, Y(-0.27)), GW, GH * 0.27, fc=RED, alpha=0.10 * al * at(t, c_less - 0.4), lw=0, zorder=1))
    # the shell and the horizon, on the way in
    rp = horizons(1.0, lerp(A0, 1.0, ease((t - c_most) / 1.1)))[0]
    sh = al * at(t, cue(B, 2, 'On the shell') - 0.6)
    ax.plot([X(0.5)] * 2, [Y(-0.27), Y(1.24)], color=PURPLE, lw=2.6, alpha=sh, zorder=2)
    txt(ax, X(0.5) - 0.18, Y(1.24) - 0.05, 'the shell', sh * gone(t, c_most), size=24, color=PURPLE, ha='right', slide=0)
    hz = al * at(t, cue(B, 2, 'Deeper'))
    ax.plot([X(1 / rp)] * 2, [Y(-0.27), Y(1.24)], color=GOLD, lw=2.6, alpha=hz, zorder=2)
    # the two worths: a parabola lying on its side, its axis the mirror at one half
    d = np.linspace(0, max(1e-4, dep), 160)
    v = np.sqrt(2 * d)
    # after the look far out the pair is let go again from one half
    for s, c, a in ((1, GREEN, at(t, c_ah - 0.2)), (-1, RED, at(t, c_be - 0.2))):
        glow(ax, X(d), Y(0.5 + s * v / 2), c, al * a, lw=3.6, r=2, zorder=5)
        glowdot(ax, X(dep), Y(0.5 + s * v[-1] / 2), c, al * a, ms=17, zorder=8)
    ax.plot([X(dep)] * 2, [Y(0.5 - v[-1] / 2), Y(0.5 + v[-1] / 2)], color=WHITE, lw=1.8, alpha=0.7 * al * at(t, c_be), zorder=4)
    f = al * gone(t, c_most - 0.2)
    off = ease((dep - 0.20) / 0.10)                                         # clear of the lines of all and of nothing
    ya, yb = Y(0.5 + v[-1] / 2) + 0.42, Y(0.5 - v[-1] / 2) - 0.44
    ya, yb = max(ya, lerp(ya, Y(1) + 0.42, off)), min(yb, lerp(yb, Y(0) - 0.46, off))
    lx = X(dep) + lerp(0.90, -0.35, ease((dep - 0.55) / 0.2))
    txt(ax, lx, ya, 'ahead', f * at(t, c_ah) * ease((dep - 0.12) / 0.1), size=26, color=GREEN, ha='center', slide=0)
    txt(ax, lx, yb, 'behind', f * at(t, c_be) * ease((dep - 0.12) / 0.1), size=26, color=RED, ha='center', slide=0)
    # how much more
    k = al * at(t, max(c_fifth - 0.1, c_most + 1.2))
    top_ = 0.5 + v[-1] / 2
    ax.plot([X(1.0) + 0.02] * 2, [Y(1), Y(top_)], color=GREEN, lw=9, alpha=k, solid_capstyle='butt', zorder=6)
    txt(ax, X(1.0) + 0.1, Y(1.33), '+ 20.7%', k, size=30, color=GREEN, ha='right', slide=0)
    txt(ax, X(1.0) - 0.1, Y(-0.27) - 0.38, 'the fastest hole', al * at(t, c_most + 0.9), size=24, color=GOLD, ha='center', slide=0)
    txt(ax, GX, Y(-0.27) - 0.38, 'deeper  \u2192', al * at(t, c_two) * gone(t, c_most), size=22, color=GREY, slide=0)


# ---------------------------------------------------------------------------------------------------------------------- the map

MX, MJ, MY, MM = 1.75, 7.5, 1.30, 5.95


def pt(J, M):
    return MX + MJ * J, MY + MM * M


def irr(J, M=1.0):
    return math.sqrt((M * M + math.sqrt(max(0.0, M ** 4 - J * J))) / 2)


def line_of(m, j0=0.0, j1=None, n=120):
    """The holes of irreducible mass m: M^2 = m^2 + J^2/(4 m^2), from no spin to the edge, J = 2 m^2."""
    J = np.linspace(j0, 2 * m * m if j1 is None else j1, n)
    return J, np.sqrt(m * m + J * J / (4 * m * m))


def rate_h(a, M=1.0):
    """The rate at which the horizon turns; the slope of the line of equal area at the hole."""
    return a / (2 * M * (M + math.sqrt(max(0.0, M * M - a * a))))


HOLES = [(a * M * M, M) for M, aa in ((0.30, (0.0, 0.8)), (0.52, (0.0, 0.5, 0.95)), (0.76, (0.0, 0.4, 0.75, 0.97)), (1.0, (0.0, 0.3, 0.6, 0.95))) for a in aa]
HOME = (AM, 1.0)                                    # your hole
PRIMES = (2, 3, 5, 7, 13, 31)
INS = (12.75, 3.35)                                 # where the hole itself is shown beside its map


def icon(ax, J, M, t, a, sc=0.17, zorder=7, ticks=5):
    """A hole on the map: its outer horizon to scale, turning at its own rate."""
    if a <= 0:
        return
    x, y = pt(J, M)
    s = J / M
    R = sc * math.sqrt(2 * M * (M + math.sqrt(max(0.0, M * M - s * s))))
    ax.add_patch(mp.Circle((x, y), R, fc='#05060a', ec=GOLD, lw=2.4, alpha=a, zorder=zorder))
    w = 2.6 * rate_h(s, M) * t
    for k in range(ticks):
        p = w + 2 * math.pi * k / ticks
        ax.plot([x + 0.45 * R * math.cos(p), x + 0.85 * R * math.cos(p)], [y + 0.45 * R * math.sin(p), y + 0.85 * R * math.sin(p)], color=GOLD, lw=1.8,
                alpha=0.9 * a, zorder=zorder + 0.1)


def wheel(ax, x, y, R, w, a):
    """A hole from above, turned by w."""
    if a <= 0:
        return
    ax.add_patch(mp.Circle((x, y), R, fc='#05060a', ec=GOLD, lw=2.6, alpha=a, zorder=7))
    for k in range(3):
        p = w + 2 * math.pi * k / 3
        ax.plot([x + 0.2 * R * math.cos(p), x + 0.85 * R * math.cos(p)], [y + 0.2 * R * math.sin(p), y + 0.85 * R * math.sin(p)], color=GOLD, lw=2.6, alpha=0.95 * a, zorder=7.1)


def eye(t, B):
    s4, s6, s7, s8 = B.s(4), B.s(6), B.s(7), B.s(8)
    full, near = (8.0, 4.5, 9.0), (8.05, 5.72, 5.55)
    return keyed(t, [(s4 + 0.3, full), (s4 + 2.3, near), (s6 - 0.2, near), (s6 + 1.0, full), (cue(B, 6, 'it glides') + 1.0, full), (cue(B, 6, 'nearer three'), (6.7, 5.05, 7.7)), (cue(B, 6, 'with more') + 0.6, (6.4, 5.3, 7.3)), (s7 + 0.8, full), (s8 - 0.4, full), (s8 + 1.2, near)])


def wave_speed(t, B):
    """The turning of the wave's pattern over the hole's own."""
    c_up, c_slow, c_flat, c_than, c_fall = (cue(B, 8, f) for f in ('it would move', 'and the slower', 'the flatter', 'Slower than', 'would fall'))
    return keyed(t, [(c_slow, 1.9), (c_flat + 0.7, 1.12), (c_than, 1.12), (c_fall, 0.72)])


def act_map(fig, t, B):
    s3, s4, s5, s6, s7, s8, s9 = (B.s(i) for i in range(3, 10))
    al = at(t, s3 + 0.3, 0.9) * gone(t, s9 - 0.1, 0.8)
    if al <= 0:
        return
    ax, ui = cam(fig, *eye(t, B), zorder=2), cam(fig, zorder=3)
    c_spin, c_mass, c_line, c_touch, c_past, c_no = (cue(B, 3, f) for f in ('spin across', 'mass up', 'Each line', 'each just', 'Past the', 'for a horizon'))
    # the axes
    x0, y0 = pt(0, 0)
    g = at(t, s3 + 0.5, 0.9)
    arrow(ax, x0, y0, x0 + 13.4 * max(0.02, g), y0, al * g, color=GREY, lw=2.2, head=18, zorder=2)
    g2 = at(t, s3 + 0.7, 0.9)
    arrow(ax, x0, y0, x0, y0 + 7.0 * max(0.02, g2), al * g2, color=GREY, lw=2.2, head=18, zorder=2)
    zoomed = ease((9.0 - ax.get_ylim()[1] + ax.get_ylim()[0]) / 1.5)
    txt(ax, 15.1, y0 + 0.35, 'spin', al * at(t, c_spin - 0.1) * (1 - zoomed) * (gone(t, s7 - 0.3) + at(t, s8 - 0.2)), size=26, color=GREY, ha='right', slide=0)
    txt(ax, x0 + 0.2, 8.25, 'mass', al * at(t, c_mass - 0.1) * (1 - zoomed), size=26, color=GREY, slide=0)
    # past the edge
    j = np.linspace(0, 1.75, 200)
    ed = at(t, c_touch, 1.0)
    ex, ey = pt(j, np.sqrt(j))
    px, py = partial(ex, ey, max(1e-3, ed))
    glow(ax, px, py, YELLOW, al * min(1, 4 * ed), lw=4, r=2, zorder=4)
    dead = at(t, c_past, 0.9) * al
    ax.add_patch(mp.Polygon(np.column_stack([np.append(ex, [20, 20]), np.append(ey, [ey[-1], y0])]), closed=True, fc='#000000', alpha=0.45 * dead, lw=0, zorder=1.5))
    txt(ax, 12.6, 5.6, 'too much spin:\nno horizon', dead * gone(t, s4 + 0.2), size=28, color=GREY, ha='center', linespacing=1.15, slide=0)
    txt(ax, 11.6, 8.3, 'the edge', at(t, c_touch + 0.4) * gone(t, s4 + 0.2) * al, size=26, color=YELLOW, ha='right', slide=0)
    # the lines of equal area
    for k, m in enumerate(np.arange(0.2, 0.96, 0.1)):
        f = at(t, c_line - 0.1 + 0.16 * k, 1.0)
        if f <= 0:
            continue
        J, M = line_of(m)
        X, Y = partial(*pt(J, M), f)
        ax.plot(X, Y, color=GOLD, lw=2.0, alpha=0.42 * al * min(1, 4 * f), zorder=2.5)
        b = at(t, c_touch + 0.35 + 0.14 * k, 0.3) * gone(t, s4 + 0.4)
        tx, ty = pt(2 * m * m, math.sqrt(2) * m)
        glowdot(ax, tx, ty, YELLOW, al * b, ms=8, r=2, zorder=5)
    # holes, all over it
    ic = at(t, s3 + 0.9, 0.6) * gone(t, s4 + 0.2) * al
    for k, (J, M) in enumerate(HOLES):
        icon(ax, J, M, t, ic * at(t, cue(B, 3, 'Put every') + 0.10 * k, 0.4) if k < len(HOLES) - 1 else al * at(t, s3 + 1.0, 0.4) * gone(t, s4 + 0.2))
    if s4 - 0.3 < t < s6 + 1.2:
        act_wedge(ax, ui, t, B, al)
    if s6 - 0.3 < t < s7 + 0.8:
        act_walk(ax, ui, t, B, al)
    if s7 - 0.2 < t < s8 + 0.7:
        act_primes(ax, ui, t, B, al)
    if t > s8 - 0.3:
        act_wave(ax, ui, t, B, al)


def rules(ax, a_line, a_red, a_wedge, home=HOME):
    """The hole's own line, what lies under it, and the wedge between the line and the level of its mass."""
    m = irr(*home)
    J, M = line_of(m)
    X, Y = pt(J, M)
    glow(ax, X, Y, GOLD, a_line, lw=4.2, r=2, zorder=5)
    if a_red > 0:
        j = np.linspace(2 * m * m, 0, 120)
        ex, ey = pt(j, np.sqrt(j))
        ax.add_patch(mp.Polygon(np.column_stack([np.append(X, ex), np.append(Y, ey)]), closed=True, fc=RED, alpha=0.24 * a_red, lw=0, zorder=2.2))
    if a_wedge > 0:
        J, M = line_of(m, 0.0, home[0])
        X, Y = pt(J, M)
        ax.add_patch(mp.Polygon(np.column_stack([np.append(X, MX), np.append(Y, pt(0, home[1])[1])]), closed=True, fc=GREEN, alpha=0.38 * a_wedge, lw=0, zorder=2.3))
        ax.plot([MX, X[-1]], [pt(0, home[1])[1]] * 2, color=WHITE, lw=2, ls=(0, (5, 4)), alpha=0.9 * a_wedge, zorder=4)


def shoot(ax, slope, L, color, a, back=True, lw=5):
    """A move of the hole on the map, of the given mass over spin; `back`: toward less spin."""
    x, y = pt(*HOME)
    d = np.array([MJ, MM * slope])
    d = d / np.linalg.norm(d) * L * (-1 if back else 1)
    arrow(ax, x + 0.14 * d[0], y + 0.14 * d[1], x + d[0], y + d[1], a, color=color, lw=lw, head=30, zorder=8)
    return x + d[0], y + d[1]


def act_wedge(ax, ui, t, B, al):
    s4, s5, s6 = B.s(4), B.s(5), B.s(6)
    c_your, c_never, c_lose, c_thin, c_cost = (cue(B, 4, f) for f in ('so your', 'never drop', 'To lose', 'through this', 'every way'))
    c_rim, c_slide, c_loses, c_hor, c_along = (cue(B, 5, f) for f in ('At the outer', 'the hole slides', 'it loses', 'At the horizon', 'the move runs'))
    c_tilt = cue(B, 5, 'The move tilts')
    a = al * at(t, s4 - 0.1) * gone(t, s6 + 0.3, 0.7)
    rules(ax, a * at(t, c_your - 0.3), a * at(t, c_never - 0.2) * (1 + 0.8 * math.exp(-((t - c_never - 0.5) / 0.5) ** 2)), a * at(t, c_thin - 0.3))
    icon(ax, *HOME, t, a, sc=0.17, zorder=9)
    x, y = pt(*HOME)
    lv = a * at(t, c_lose - 0.1)
    if t < c_thin + 0.3:                                                    # the level of its mass
        ax.plot([lerp(x, MX, at(t, c_lose, 0.9)), x], [y, y], color=WHITE, lw=2, ls=(0, (5, 4)), alpha=0.9 * lv, zorder=4)
    Om = rate_h(AM)
    # a push straight down, thrown back by the line
    q = (t - c_never - 0.1) / 1.1
    if 0 < q < 1:
        r = math.sin(math.pi * q)
        arrow(ax, x - 0.2, y - 0.2, x - 0.2 - 1.0 * r, y - 0.2 - 1.15 * r, a * min(1, 4 * r), color=RED, lw=5, head=26, zorder=8)
    # the ways out: swept through the wedge
    if c_cost - 0.3 < t < s5 + 0.3:
        sw = 0.5 - 0.5 * math.cos(2.6 * (t - c_cost))
        shoot(ax, Om * sw, 1.5, GREEN, a * at(t, c_cost) * gone(t, s5 - 0.2, 0.4))
    # the shell beside it: the place of the burst, and the move it makes
    b = a * at(t, s5 + 0.1, 0.7)
    if b <= 0:
        return
    cx, cy = INS
    sc = 0.92
    ui.add_patch(mp.Circle((cx, cy), 2.62, fc=BG, ec=DIM, lw=1.6, alpha=0.96 * b, zorder=1))
    top(ui, cx, cy, sc, 1.0, AM, t, b, inner=False)
    rp = horizons(1.0, AM)[0]
    where = lambda q: keyed(q, [(c_rim - 0.5, 1.55), (c_rim + 0.4, 2.0), (c_hor - 0.3, 2.0), (c_hor + 0.9, rp + 1e-4)])
    go = ease((t - c_hor + 0.3) / 1.2)
    r = where(t)
    R = sc * math.sqrt(r * r + AM * AM)
    k = b * at(t, c_tilt - 0.1)
    circle(ui, cx, cy, R, WHITE, 1.6, 0.6 * k, 6, ls=(0, (3, 4)))
    # the swallowed flash, going round as fast as light aimed backwards is carried at that distance (the clock of the marks on the hole). That rate is its
    # energy over its spin, and so the slope of the move on the map: one number, drawn twice
    slope = behind_rate(1.0, AM, r)
    ts = np.arange(c_tilt, t, 0.04)
    ph = 2.3 + 2.6 * 0.04 * float(np.sum([behind_rate(1.0, AM, where(q)) for q in ts]))
    col = mix(mix(GREEN, PURPLE, ease((r - 1.80) / 0.15)), GREEN, go)
    tail = 1.0 * slope / Om
    if tail > 0.02:
        q = np.linspace(ph - tail, ph, 30)
        glow(ui, cx + R * np.cos(q), cy + R * np.sin(q), RED, 0.9 * k, lw=4, r=2, zorder=8)
        w = R + 0.28                                                        # its rate, as an arrow of the colour of the move
        q = np.linspace(ph + 0.05, ph + 0.05 + 0.85 * slope / Om, 24)
        ui.plot(cx + w * np.cos(q), cy + w * np.sin(q), color=col, lw=4, alpha=k, zorder=8.5)
        e = q[-1]
        arrow(ui, cx + w * math.cos(e - 0.02), cy + w * math.sin(e - 0.02), cx + w * math.cos(e + 0.10), cy + w * math.sin(e + 0.10), k, color=col, lw=3, head=20, zorder=8.6)
    glowdot(ui, cx + R * math.cos(ph), cy + R * math.sin(ph), RED, k, ms=15, zorder=9)
    glowdot(ui, cx + R * math.cos(ph), cy + R * math.sin(ph), YELLOW, k * math.exp(-((t - c_tilt - 0.1) / 0.3) ** 2), ms=28, zorder=9.1)
    tip = shoot(ax, slope, 1.75, col, k)
    lit = k * (1 - go) * at(t, c_slide, 0.4)
    glow(ax, [MX, x], [y, y], PURPLE, 0.8 * lit, lw=5, r=2, zorder=4.4)
    circle(ui, cx, cy, sc * math.sqrt(4 + AM * AM), PURPLE, 6, 0.8 * lit, 5)
    lit = k * go * at(t, c_along - 0.6, 0.4)
    J, M = line_of(irr(*HOME), 0.0, AM)
    glow(ax, *pt(J, M), GOLD, 0.8 * lit, lw=7, r=3, zorder=5.2)
    circle(ui, cx, cy, sc * math.sqrt(rp * rp + AM * AM), GOLD, 8, 0.9 * lit, 5)
    txt(ax, pt(0.42, 1)[0], y + 0.33, 'spin lost, no energy won', k * (1 - go) * at(t, c_loses), size=26, color=PURPLE, ha='center', slide=0)
    lx, ly = pt(0.42, float(np.interp(0.42, J, M)))
    txt(ax, lx, ly - 0.42, 'nothing wasted', k * go * at(t, c_along + 0.4), size=28, color=GOLD, ha='center', slide=0)


def act_walk(ax, ui, t, B, al):
    s6, s7 = B.s(6), B.s(7)
    c_fast, c_take, c_glide, c_stop, c_all, c_third, c_eight, c_fifths, c_slop, c_high, c_more = (cue(B, 6, f) for f in (
        'the fastest', 'take only', 'it glides', 'stops turning', "That's all", 'under a third', 'in eight', 'nearer three', 'Be sloppy', 'on a higher', 'with more'))
    a = al * at(t, s6 - 0.1) * gone(t, s7 - 0.1, 0.6)
    m = math.sqrt(0.5)
    J, M = line_of(m)
    glow(ax, *pt(J, M), GOLD, a * at(t, c_take - 0.2), lw=4.2, r=2, zorder=5)
    # the perfect walk, in small steps
    n = 14
    q = min(1.0, max(0.0, (t - c_take - 0.2) / (c_stop + 0.4 - c_take - 0.2)))
    st = (math.floor(q * n) + ease((q * n % 1.0) / 0.7)) / n if q < 1 else 1.0
    j = 1.0 - st
    h = (lerp(AM, 1.0, ease((t - s6 - 0.1) / max(0.4, c_take - s6 - 0.3))), 1.0) if q <= 0 else (j, math.sqrt(m * m + j * j / (4 * m * m)))
    bar = gone(t, s7, 0.4) * a
    if q > 0:
        for k in range(n + 1):
            if 1 - k / n >= j - 1e-6:
                x, y = pt(1 - k / n, math.sqrt(m * m + (1 - k / n) ** 2 / (4 * m * m)))
                ax.plot([x], [y], 'o', ms=6, color=WHITE, alpha=0.8 * a, mec='none', zorder=6)
        # what comes off flies to the scale of mass
        u = q * n % 1.0
        if q < 1:
            x, y = pt(*h)
            glowdot(ax, lerp(x, MX, ease(u)), lerp(y, y + 0.12, ease(u)), GREEN, a * math.sin(math.pi * min(1, u * 1.05)) ** 0.5, ms=10, r=2, zorder=8)
        glow(ax, [MX, MX], [pt(0, h[1])[1], pt(0, 1)[1]], GREEN, bar, lw=11, r=1, zorder=6)
        ax.plot([MX, pt(1, 1)[0]], [pt(0, 1)[1]] * 2, color=GREY, lw=1.4, ls=(0, (3, 5)), alpha=0.7 * a, zorder=2.6)
        txt(ax, MX - 0.42, pt(0, 0.854)[1], '29%', bar * at(t, c_all) * gone(t, c_slop - 0.1), size=26, color=GREEN, ha='right', slide=0)
    e = at(t, c_eight - 0.1, 0.9)
    if e > 0:                                                               # eight dimensions, three equal spins: 1/sqrt 6 of the mass is locked
        y1, y2 = pt(0, m)[1], pt(0, 1 / math.sqrt(6))[1]
        ax.plot([MX, MX], [y1, lerp(y1, y2, e)], color=TEAL, lw=11, alpha=bar, zorder=6, solid_capstyle='butt')
        tt = ax.text(3.9, pt(0, 0.40)[1], 'eight dimensions,\nthree equal spins: 59%', fontsize=24, color=TEAL, va='center', alpha=min(1, bar * at(t, c_fifths - 0.4) * gone(t, c_high)), zorder=7)
        tt.set_bbox(dict(facecolor=BG, alpha=0.75 * tt.get_alpha(), edgecolor='none', pad=3))
    icon(ax, *h, t, a * (1 - 0.6 * at(t, c_slop)), sc=0.17, zorder=9)
    # the hole itself, slowing: with its spin the shell goes too
    b = a * at(t, s6 + 0.5, 0.8)
    sp = h[0] / h[1]
    ui.add_patch(mp.Circle((INS[0], 3.95), 2.35, fc=BG, ec=DIM, lw=1.6, alpha=0.96 * b, zorder=1))
    top(ui, INS[0], 3.95, 0.86, h[1], min(sp, h[1]), t, b, inner=False)
    txt(ui, INS[0], 3.95 + 2.72, 'spin gone, shell gone', b * at(t, c_stop + 0.2) * gone(t, c_slop - 0.2), size=26, color=PURPLE, ha='center', slide=0)
    # the sloppy walk
    P = data()['sloppy']
    q = ease((t - c_slop) / (c_high + 0.6 - c_slop))
    if q > 0:
        jj = 1 - q
        o = np.argsort(P[:, 0])
        g = np.linspace(jj, 1, 60)
        X, Y = pt(g, np.interp(g, P[o, 0], P[o, 1]))
        glow(ax, X, Y, RED, a, lw=4, r=2, zorder=6)
        icon(ax, jj, float(np.interp(jj, P[o, 0], P[o, 1])), t, a, sc=0.17, zorder=9.5)
        me = float(P[o[0], 1])
        J, M = line_of(me)
        glow(ax, *pt(J, M), GOLD, a * at(t, c_high + 0.2), lw=3.4, r=2, zorder=4.6)
        k = a * at(t, c_more)
        ax.annotate('', pt(0.055, me), pt(0.055, m), arrowprops=dict(arrowstyle='<->', color=RED, lw=3, alpha=min(1, k)), zorder=8)
        txt(ax, pt(0.09, 0)[0], pt(0, (me + m) / 2)[1], 'locked in', k, size=28, color=RED, slide=0)


def act_primes(ax, ui, t, B, al):
    s7, s8 = B.s(7), B.s(8)
    c_too, c_lock, c_larger, c_big, c_slow, c_less = (cue(B, 7, f) for f in ('are on', 'Of the mass', 'the larger', 'The bigger', 'the slower', 'the less'))
    a = al * at(t, s7) * gone(t, s8 - 0.1, 0.6)
    for k, q in enumerate(PRIMES):
        f = a * at(t, s7 + 0.1 + 0.13 * k, 0.4)
        J0 = 2 * math.sqrt(q) / (q + 1)
        m = math.sqrt(q / (q + 1))
        J, M = line_of(m, 0.0, J0)
        g = ease((t - c_lock - 0.10 * k) / 2.4)
        x, y = pt(J0, 1.0)
        ax.plot(*pt(J, M), color=GOLD, lw=2.6, alpha=0.75 * f * at(t, c_lock - 0.3), zorder=4)
        jj = J0 * (1 - g)
        icon(ax, jj, math.sqrt(m * m + jj * jj / (4 * m * m)), t, f, sc=lerp(0.15, 0.030, ease((g - 0.55) / 0.45)), zorder=9, ticks=5 if g < 0.8 else 0)
        txt(ax, x, y + 0.62, str(q), f, size=28, color=WHITE, ha='center', slide=0)
        # the shares of the mass squared: the larger root of the two over their sum
        bx, by, bh = 11.35 + 0.68 * k, 3.15, 2.65
        b = a * at(t, c_lock + 0.2 + 0.1 * k)
        ax.add_patch(mp.Rectangle((bx - 0.24, by), 0.48, bh * m * m, fc=GOLD, alpha=0.95 * b, lw=0, zorder=5))
        c = b * at(t, c_larger)
        ax.add_patch(mp.Rectangle((bx - 0.24, by + bh * m * m), 0.48, bh * (1 - m * m), fc=BLUE, alpha=0.95 * c, lw=0, zorder=5))
        txt(ax, bx, by - 0.38, str(q), b, size=24, color=WHITE, ha='center', slide=0)
        w = a * at(t, c_big + 0.16 * k, 0.4)                                # its hole, before anything was taken, turning at its own rate
        wheel(ax, bx, 6.95, 0.27, 2.6 * 1.6 * rate_h(J0) * (t - s7), w)
        lit = math.exp(-((t - c_less - 0.2 - 0.16 * k) / 0.25) ** 2)
        ax.add_patch(mp.Rectangle((bx - 0.30, by + bh * m * m - 0.05), 0.60, bh * (1 - m * m) + 0.10, fc='none', ec=WHITE, lw=3, alpha=a * lit, zorder=6))
    b = a * at(t, c_lock + 0.3)
    txt(ax, 13.05, 6.18, 'locked', b, size=26, color=GOLD, ha='right', slide=0)
    txt(ax, 13.05, 2.22, 'shares of the mass squared,', b, size=22, color=GREY, ha='center', slide=0)
    txt(ax, 13.05, 1.80, 'holes drawn at one mass', b, size=22, color=GREY, ha='center', slide=0)
    txt(ax, 13.3, 6.18, 'spin', a * at(t, c_larger + 0.4), size=26, color=BLUE, slide=0)


@lru_cache(maxsize=2)
def plate(n=230, rmax=5.0):
    x = np.linspace(-rmax, rmax, n)
    X, Y = np.meshgrid(x, x)
    R2 = X * X + Y * Y
    r = np.sqrt(np.maximum(0, R2 - AM * AM))
    ph = np.arctan2(Y, X) - np.arctan2(AM, np.maximum(r, 1e-6))
    ok = r > 1.3125
    edge = np.clip((rmax - np.sqrt(R2)) / 0.5, 0, 1)
    return r, ph, ok, edge


def field(x, turned):
    """The computed wave on the equator: one turn of phase round the hole, its pattern turned by `turned`."""
    d = data()
    o = WX[::-1]
    k = min(len(o) - 2, max(0, int(np.searchsorted(o, x) - 1)))
    u = (x - o[k]) / (o[k + 1] - o[k])
    F = d['field'][::-1]
    n = int(np.searchsorted(WR, 3.6))                                      # the crest is read off at the hand
    f = (1 - u) * F[k] * np.exp(-1j * np.angle(F[k][n])) + u * F[k + 1] * np.exp(-1j * np.angle(F[k + 1][n]))
    r, ph, ok, edge = plate()
    v = np.interp(r, WR, f.real) + 1j * np.interp(r, WR, f.imag)
    z = (v * np.exp(1j * (ph - turned))).real
    return np.where(ok, z / 0.55, 0.0), edge


def act_wave(ax, ui, t, B, al):
    s8, s9 = B.s(8), B.s(9)
    c_sw, c_up, c_slow, c_flat, c_than, c_fall, c_forb, c_opp, c_out, c_back, c_larger = (cue(B, 8, f) for f in (
        'Swallowed', 'it would move', 'and the slower', 'the flatter', 'Slower than', 'would fall', "That's forb", 'the opposite', 'out through', 'the wave comes', 'larger than'))
    a = al * at(t, s8 + 0.1)
    Om = rate_h(AM)
    x = wave_speed(t, B)
    rules(ax, a, a * (0.5 + 0.5 * at(t, c_fall - 0.4)), a * at(t, c_opp - 0.2))
    icon(ax, *HOME, t, a, sc=0.17, zorder=9)
    bad = ease((1.0 - x) / 0.12)
    turn_ = at(t, c_opp, 0.7)
    if turn_ < 0.5:
        shoot(ax, x * Om, 1.9 * (1 - 2 * turn_) * at(t, c_up - 0.2, 0.7) + 1e-3, mix(GREEN, RED, bad), a * at(t, c_up - 0.2), back=False)
    else:
        shoot(ax, x * Om, 1.9 * (2 * turn_ - 1) + 1e-3, GREEN, a)
    # the hole and the wave round it, from above
    cx, cy = INS
    sc = 0.50
    b = a * gone(t, s9 - 0.4, 0.8)
    ui.add_patch(mp.Circle((cx, cy), 2.62, fc=BG, ec=DIM, lw=1.6, alpha=0.96 * b, zorder=1))
    ts = np.arange(s8, t + 0.04, 0.04)
    turned = 2.6 * Om * float(np.sum([wave_speed(q, B) for q in ts])) * 0.04 if len(ts) else 0.0
    w = b * at(t, s8 + 0.3, 0.8)
    if w > 0:
        z, edge = field(x, turned)
        z = np.clip(z, -1, 1)
        im = np.zeros(z.shape + (4,))
        im[..., :3] = np.where((z > 0)[..., None], rgb(GREEN), rgb('#1f4e63'))
        im[..., 3] = np.abs(z) ** 0.8 * edge * 0.85 * w
        ui.imshow(im, extent=(cx - 5 * sc, cx + 5 * sc, cy - 5 * sc, cy + 5 * sc), origin='lower', zorder=2, interpolation='bilinear')
        ui.set_xlim(0, 16); ui.set_ylim(0, 9)
    top(ui, cx, cy, sc, 1.0, AM, t, b, inner=False, shell=0.6, z=3)
    # two hands: the crest of the wave, and a mark on the hole
    R0, R1 = sc * 1.95, 2.42
    for p, c in ((turned + math.atan2(AM, 3.6), GREEN), (2.6 * Om * (t - s8), GOLD)):
        ui.plot([cx + R0 * math.cos(p), cx + R1 * math.cos(p)], [cy + R0 * math.sin(p), cy + R1 * math.sin(p)], color=c, lw=5, alpha=w, zorder=7, solid_capstyle='round')
    txt(ui, 10.2, 1.75, 'hole', w, size=26, color=GOLD, ha='right', slide=0)
    txt(ui, 10.2, 1.20, 'the simplest wave (scalar)', w, size=26, color=GREEN, ha='right', slide=0)
    # what was sent, and what comes back
    d = data()
    gain = float(np.interp(x, WX[::-1], d['gain'][::-1]))
    L, bx, by = 2.5, 12.0, 6.98
    for k, (s, v, c) in enumerate((('sent', 1.0, GREY), ('back', 1 + gain, GREEN))):
        y = by - 0.55 * k
        ui.add_patch(mp.Rectangle((bx, y - 0.17), L * v, 0.34, fc=c, alpha=0.95 * w, lw=0, zorder=5))
        txt(ui, bx - 0.15, y, s, w, size=24, color=c, ha='right', slide=0)
    txt(ui, bx + L + 0.12, by - 0.55, f'+{100 * gain:.1f}%', w * at(t, c_larger - 0.3) * (gain > 0), size=26, color=GREEN, slide=0)


# ------------------------------------------------------------------------------------------------------------- and out on a spiral

def act_spiral(ax, t, B):
    s9 = B.s(9)
    c_out, c_sp, c_pen = (cue(B, 9, f) for f in ('does get', 'on a spiral', 'And Penrose'))
    u = ease((t - s9 + 0.4) / 1.2)
    if u <= 0:
        return
    if u < 1:
        x, y, r = lerp(INS[0], CX, u), lerp(INS[1], CY, u), lerp(0.5 * 1.63, 0.95, u)
        ax.figure.axes[-1].add_patch(mp.Circle((x, y), r, fc='#000000', ec=GOLD, lw=3.2, zorder=20))
        return
    top_ = cam(ax.figure, zorder=5)
    go = ease((t - c_out + 0.3) / (c_pen + 0.6 - c_out))
    spiral(top_, R=lerp(0.955, 3.6, go))
    k_ = math.log(1.9) / (2 * math.pi)                                      # a light on its way out along it, gone before the cut
    v = (t - c_pen - 0.2) / max(0.5, B.e(9) - 0.1 - c_pen - 0.2)
    if 0 < v < 1:
        uu = math.log(2.65 / 0.10) / k_ - 2 * math.pi * 3.2 * (1 - v)
        r = 0.95 + 0.10 * math.exp(k_ * uu)
        glowdot(top_, CX + r * math.cos(uu), CY + r * math.sin(uu), GREEN, min(1, 6 * v, 6 * (1 - v)), ms=14, zorder=8)
