#!/usr/bin/env python3
"""scripts/rootsview.py — write dag/viewer/roots.html: Root I and Root II in 3D, and the split of Root II, animated.

Root I (`RH.GravityLaw.Root.RootI`, a theorem of 45 clauses): one point of space near the singularity is a billiard on the modular
table, and its quantum states are the odd Hecke waves, zero on the three walls, evolving unitarily. Drawn: the first two odd waves of
the table as surfaces, computed on every run by the collocation of `compute/sage/gravity_law/WaveBasis/verify/num.py` (same
conventions, `sage -python`, mpmath), checked there against the Laplacian, the Hecke operators at 2 and 3 and the walls, and the
generator stops if a residual is large; their superposition evolves with each wave at its frequency `R`; a classical ball moves on
the geodesics of the table and reflects at the walls.

Root II (`RH.GravityLaw.Root.RootII`, a statement, not proved): all the points of a circle at once, the Gowdy space-times. Drawn: a
ring of `n` tables, one per lattice point, whose points follow the classical Gowdy wave-map equations into the half-plane
(`isWaveMap_halfPlane_iff`, `z = Q + i e^{−P}`) with the coupling `e^{−2τ}` of neighbours, computed in the browser; the points are
shown in the table, reduced by `PGL₂(ℤ)`. The split (`RootIISplit`): the circle's average on a central table (the even fields) and the
mean-zero part round the circle as a ribbon (the odd fields), scaled by `1/√(ħZ)` with `Z = zLog`. The quantum states: the lattice of
Root II at `N = 3, 4, 5` points, each point's states truncated to the first three odd Hecke waves (the finite approximations of
`Root/Galerkin.lean`), the coupling `d(z_i, z_{i+1})²` of `ManyPoints` integrated over the table, the couplings `e^{−2τ}/(ħZ)²` and the
rate `ħZ(n+1)/2L` of the Gowdy metric, evolved exactly in each small step from the lowest state or from a made state; computed by
numpy in the same Sage run, with the orthonormality of the waves on the quadrature grid checked. These are pictures of the objects the
statements are about, computed from the definitions; the quantum field of Root II is not known to exist.

Statuses: `#print axioms` on the theorems named on the page, `--axioms` rewrites dag/viewer/roots.axioms.out. No library, no network.
Run from the repo root with /usr/bin/python3."""
import hashlib, html, json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import dec25view, viewer_nav   # the theorem parser and the axiom runner; the list of pages

OUT = P('dag', 'viewer', 'roots.html')
AXF = P('dag', 'viewer', 'roots.axioms.out')
G = 'Vendor/Whole/Dec24/GravityLaw/'
FILES = [G + f + '.lean' for f in ['Root/Path', 'Root/OpenInputs', 'BianchiNine', 'WaveBasis', 'Root/Complete', 'ManyPoints',
                                    'Root/Lattice', 'Root/LatticeFlow', 'Gowdy/WaveMap', 'Gowdy', 'Gowdy/Ricci', 'HoleLimit']] + \
    ['Vendor/Whole/Dec21/BilliardBound/HeckeWave.lean'] + ['Vendor/Whole/Dec26/GeneratorSquare/' + f + '.lean' for f in ['Square', 'Walls', 'WheelerDeWitt', 'AnyFamily']] + \
    ['Vendor/Whole/Dec25/RootIILimit/' + f + '.lean' for f in ['Existence', 'SplitStatement', 'SplitGap', 'SplitHeat', 'Moves', 'FlipLaw', 'SplitTied', 'SplitFloor', 'ThermalCollapse',
                                                    'SpeedExact', 'KickSign', 'DirQuiet', 'HeatShort', 'HeatDrop', 'KickMoves']] + \
    ['Vendor/Whole/Dec30/FreeString/' + f + '.lean' for f in ['Core', 'Theory', 'Roots', 'Energies', 'Light']]
CITED = ['RootI', 'rootI_conditional', 'table_of_bianchiNine', 'exists_hecke_wave', 'exists_waveBasis', 'evolution_complete',
         'generator_sq_all', 'walls_resolvent', 'wheelerDeWitt_all', 'RootI_quantised',
         'many_points', 'gowdy_eps', 'gowdy_decouples', 'flow_decouples', 'isWaveMap_halfPlane_iff', 'points_decouple',
         'gowdy_isVacuum_iff', 'tilt_isVacuum', 'exists_isLimit_gowdy', 'not_adm_constTest', 'renSplit_zLog', 'split_Z_zero',
         'split_root_gap_bound', 'split_no_small_heat', 'static_no_classical', 'lowest_not_followed', 'gowdy_first_law',
         'gRen_rate', 'gRen_eps', 'many_points_vacuum', 'not_rootIISplitTied', 'split_heat_floor', 'split_heat_square',
         'thermal_collapse', 'thermal_weight_tendsto_one', 'zLog_heat_linear', 'log_point', 'heat_short', 'smeared_dead', 'long_dead',
         'comm_exact', 'still_of_dirQuiet', 'split_dir_moves', 'split_insertion_free', 'heat_ceiling', 'kick_moves',
         'continuumCore', 'circleExistence', 'rootIInputs_iff_area', 'rootII_iff', 'rootIIRen_iff', 'no_mass_gap', 'light_on_tables', 'cm_is_light',
         'grid_goes_massless']
STD = {'propext', 'Classical.choice', 'Quot.sound'}

WAVES = r'''
from mpmath import mp, mpf, mpc, besselk, sin, pi, sqrt, matrix, lu_solve, diff
import json
mp.dps = 20
def wave(R, M=12, Q=30, Y=mpf('.6')):
    R = mpf(R)
    W = lambda n, x, y: sqrt(y) * besselk(mpc(0, R), 2*pi*n*y).real * sin(2*pi*n*x)
    def pull(x, y):
        while True:
            x = x - mp.nint(x); r = x*x + y*y
            if r >= 1 - mpf(10)**-20: return x, y
            x, y = -x/r, y/r
    A = matrix(M, M)
    pts = [(mpf(2*j-1)/(4*Q),) + pull(mpf(2*j-1)/(4*Q), Y) for j in range(1, Q+1)]
    for n in range(1, M+1):
        for l in range(1, M+1):
            s = sum(W(l, x2, y2) * sin(2*pi*n*x) for x, x2, y2 in pts) * 2 / Q
            A[n-1, l-1] = (sqrt(Y) * besselk(mpc(0, R), 2*pi*n*Y).real if n == l else 0) - s
    B = matrix(M-1, M-1); c = matrix(M-1, 1)
    for i in range(1, M):
        c[i-1] = -A[i, 0]
        for j in range(1, M): B[i-1, j-1] = A[i, j]
    a = [mpf(1)] + list(lu_solve(B, c))
    psi = lambda x, y: sum(a[n-1] * W(n, x, y) for n in range(1, M+1))
    x0, y0 = mpf('.23'), mpf('1.2')
    L = -y0**2 * (diff(lambda x: psi(x, y0), x0, 2) + diff(lambda y: psi(x0, y), y0, 2))
    lap = L / psi(x0, y0) - (mpf(1)/4 + R*R)
    f = lambda x, y: psi(*pull(x, y))
    hecke = [abs((f(p*x0, p*y0) + sum(f((x0+j)/p, y0/p) for j in range(p))) / psi(x0, y0) - sqrt(p) * a[p-1]) for p in (2, 3)]
    wall = abs(psi(mpf('.3'), sqrt(1 - mpf('.09'))) / psi(x0, y0))
    NX, NY, YMAX = 24, 30, 2.2
    grid = []
    for i in range(NX + 1):
        x = mpf(i) / (2 * NX); yb = sqrt(1 - x*x); row = []
        for j in range(NY + 1):
            row.append(float(psi(x, yb + (mpf(YMAX) - yb) * j / NY)))
        grid.append(row)
    return {'R': float(R), 'a': [float(v) for v in a], 'lap': float(lap), 'hecke': [float(h) for h in hecke], 'wall': float(wall),
            'grid': grid, 'NX': NX, 'NY': NY, 'YMAX': YMAX}
RS = ['9.53369526135355755434', '12.1730083246781', '14.3585095182']
WV = [wave(R) for R in RS]
import numpy as np, math
def values(R, a, X, Y):
    R = mpf(R); out = np.zeros(len(X))
    for n, an in enumerate(a, start=1):
        if abs(an) < 1e-14: continue
        k = np.array([float(sqrt(y) * besselk(mpc(0, R), 2*pi*n*y).real) if 2*math.pi*n*y < float(R) + 40 else 0.0 for y in Y])
        out += an * k * np.sin(2*np.pi*n*X)
    return out
# the quadrature grid of the tile, dmu = dx dy / y^2 = dx du / y with u = log y
NXq, NYq, YQ = 30, 44, 3.2
X, Y, W = [], [], []
for x in (np.arange(NXq) + 0.5) / (2*NXq):
    u0, u1 = math.log(math.sqrt(1 - x*x)), math.log(YQ)
    for j in range(NYq):
        u = u0 + (u1 - u0) * (j + 0.5) / NYq; X.append(x); Y.append(math.exp(u)); W.append((1/(2*NXq)) * ((u1 - u0)/NYq) / math.exp(u))
X, Y, W = np.array(X), np.array(Y), np.array(W)
PSI = np.array([values(w['R'], w['a'], X, Y) for w in WV])
G = (PSI * W) @ PSI.T
gram_off = float(np.max(np.abs(G / np.sqrt(np.outer(np.diag(G), np.diag(G))) - np.eye(len(RS)))))
ev, U = np.linalg.eigh(G); Gm = U @ np.diag(ev ** -0.5) @ U.T
PHI = Gm @ PSI
K = len(RS); E1 = np.array([0.25 + w['R'] ** 2 for w in WV])
F = (PHI * W * np.log(Y)) @ PHI.T
D2 = np.arccosh(1 + ((X[:, None] - X[None, :]) ** 2 + (Y[:, None] - Y[None, :]) ** 2) / (2 * Y[:, None] * Y[None, :])) ** 2
P2 = np.einsum('ap,cp->acp', PHI, PHI) * W
DD = np.einsum('acp,pq,bdq->abcd', P2, D2, P2)
# the cards: the orthonormal waves on a coarse grid of (x, log y)
CX, CU = 9, 14; cx, cy = [], []
for i in range(CX):
    x = 0.5 * i / (CX - 1); u0, u1 = math.log(math.sqrt(1 - x*x)), math.log(YQ)
    for j in range(CU):
        cx.append(x); cy.append(math.exp(u0 + (u1 - u0) * j / (CU - 1)))
CARD = Gm @ np.array([values(w['R'], w['a'], np.array(cx), np.array(cy)) for w in WV])
def build(N):
    dim = K ** N; idx = np.array(np.unravel_index(np.arange(dim), [K] * N)).T
    H0 = E1[idx].sum(1); V = np.zeros((dim, dim)); F0 = np.zeros((dim, dim))
    for s in range(dim):
        for i in range(N):
            j = (i + 1) % N; a, b = idx[s, i], idx[s, j]
            for c in range(K):
                for d in range(K):
                    tt = idx[s].copy(); tt[i] = c; tt[j] = d
                    V[s, np.ravel_multi_index(tt, [K] * N)] += DD[a, b, c, d]
        for c in range(K):
            tt = idx[s].copy(); tt[0] = c; F0[s, np.ravel_multi_index(tt, [K] * N)] += F[idx[s, 0], c]
    return idx, H0, V, F0
def run(N, hb, start, s0=6.0, tau0=-2.5, tau1=2.5, h=0.002, every=40, L=2 * math.pi):
    idx, H0, V, F0 = build(N); n = N - 1
    Z = 1 / (1 + hb * math.log(n + 1)); rate = hb * Z * (n + 1) / (2 * L)
    eps = lambda tau: math.exp(-2 * tau) / (hb * Z) ** 2
    Hd = np.diag(H0)
    w, U = np.linalg.eigh(Hd + eps(tau0) * V); psi = U[:, 0].astype(complex)
    if start == 'made':
        a, B = np.linalg.eigh(F0); psi = B @ (np.exp(1j * s0 * a) * (B.T @ psi))
    snaps = []; tau = tau0; steps = int(round((tau1 - tau0) / h)); work = 0.0
    for k in range(steps + 1):
        if k % every == 0:
            w, U = np.linalg.eigh(Hd + eps(tau) * V); c = U.T @ psi; p = np.abs(c) ** 2
            T4 = psi.reshape([K] * N); rho = []
            for i in range(N):
                M = np.moveaxis(T4, i, 0).reshape(K, -1); r = M @ M.conj().T
                rho.append([round(float(r[a, b].real), 5) for a in range(K) for b in range(K)])
            snaps.append({'t': round(tau, 3), 'e': float('%.4g' % eps(tau)), 'p': [round(float(x), 5) for x in p[:8]],
                          'heat': round(float(p @ (w - w[0])), 5), 'lev': [round(float(x), 3) for x in (w[:8] - w[0])],
                          'v': round(float(np.real(psi.conj() @ (V @ psi))), 6), 'v0': round(float(U[:, 0] @ (V @ U[:, 0])), 6), 'w': round(work, 6), 'rho': rho})
        if k == steps: break
        w2, U2 = np.linalg.eigh(rate * (Hd + eps(tau + h / 2) * V)); va = float(np.real(psi.conj() @ (V @ psi)))
        psi = U2 @ (np.exp(-1j * h * w2) * (U2.T @ psi)); vb = float(np.real(psi.conj() @ (V @ psi))); v0 = float(U2[:, 0] @ (V @ U2[:, 0]))
        work += (eps(tau + h) - eps(tau)) * ((va + vb) / 2 - v0); tau += h
    free = sorted(set(round(float(x), 3) for x in (H0 - H0.min())))[:8]
    return {'N': N, 'hb': hb, 'start': start, 'Z': round(Z, 5), 'rate': round(rate, 5), 'free': free, 'snaps': snaps}
runs = [run(N, hb, st) for N in (3, 4, 5) for hb in (0.5, 1.0) for st in ('vacuum', 'made')]
Q = {'E': [round(float(x), 4) for x in E1], 'gram_off': gram_off, 'hop': round(float(DD[1, 0, 0, 1]), 5), 'self': round(float(DD[0, 0, 0, 0]), 5),
     'card': {'CX': CX, 'CU': CU, 'v': [[round(float(x), 4) for x in row] for row in CARD]}, 'runs': runs}
print('WAVEJSON' + json.dumps({'waves': WV[:2], 'quantum': Q}))
'''


def waves():
    # the numbers depend on the program WAVES and nothing else, and it runs for minutes: its answer is kept in scripts/data under the program's own hash,
    # so a build that has not changed it reads the file; every check below is made on the numbers each time, kept or new
    key = hashlib.sha256(WAVES.encode()).hexdigest()[:16]
    kept = P('scripts', 'data', f'roots_waves_{key}.json')
    if os.path.exists(kept):
        d = json.load(open(kept, encoding='utf-8'))
    else:
        try:                                             # Sage that does not start says so in half a minute, not at the end of the long run
            subprocess.run(['/usr/local/bin/sage', '-python', '-c', '0'], stdin=subprocess.DEVNULL, capture_output=True, timeout=30, check=True)
        except (subprocess.SubprocessError, OSError) as e:
            sys.exit(f'roots: Sage does not start on this machine ({type(e).__name__}); the page was not rebuilt')
        r = subprocess.run(['/usr/local/bin/sage', '-python', '-c', WAVES], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=900)
        m = re.search(r'WAVEJSON(.*)', r.stdout)
        if not m:
            sys.exit('roots: Sage gave no waves:\n' + r.stderr[-2000:])
        d = json.loads(m.group(1))
        with open(kept, 'w', encoding='utf-8') as h:
            json.dump(d, h)
    ws = d['waves']
    if d['quantum']['gram_off'] > 1e-3:
        sys.exit(f"roots: the waves are not orthonormal on the quadrature grid: {d['quantum']['gram_off']}")
    for w in ws:
        scale = max(abs(v) for row in w['grid'] for v in row)
        if abs(w['lap']) > 1e-6 or max(w['hecke']) > 1e-6 or w['wall'] > 1e-6:
            sys.exit(f"roots: the wave at R = {w['R']} fails its checks: Laplacian {w['lap']}, Hecke {w['hecke']}, wall {w['wall']}")
        w['grid'] = [[round(v / scale, 4) for v in row] for row in w['grid']]
    return ws, d['quantum']


def main():
    thms = [t for t in dec25view.theorems(FILES) if t['s'] in CITED]
    if '--axioms' in sys.argv:
        dec25view.run_axioms(thms, FILES, AXF)
    ax = dec25view.read_axioms(AXF)
    for t in thms:
        t['ax'] = ax.get(t['n'])
    for c in CITED:
        if not any(t['s'] == c and t['ax'] is not None and set(t['ax']) <= STD for t in thms):
            sys.exit(f'roots: {c} is not found with the standard axioms in {os.path.relpath(AXF, ROOT)}; run with --axioms')
    dec25view.need('Vendor/Whole/Dec25/RootIILimit/WindowCore.lean', 'def zLog (ħ : ℝ) (n : ℕ) : ℝ := 1 / (1 + ħ * Real.log ((n : ℝ) + 1))')
    dec25view.need(G + 'Root/Lattice.lean', 'eps (gCl ħ) n τ = Real.exp (-2 * τ) / ħ ^ 2', 'def cCl (_ : ℝ) (_ : ℕ) (τ : ℝ) : ℝ := Real.exp (-τ)')
    dec25view.need(G + 'Gowdy/WaveMap.lean', '`(Q, e^(−P))` is a wave map into `(dx² + dy²)/y²`', '−e^(−2τ) dτ² + dθ² + e^(−2τ) dχ²')
    dec25view.need('Vendor/Whole/Dec25/RootIILimit/SplitStatement.lean', 'def RootIISplit : Prop := ∀ T : WaveSystem ℕ, CircleExistence T ∧ GowdyExistenceSplit T')
    dec25view.need(G + 'Root/Theory.lean', 'def RootII : Prop := ∀ T : WaveSystem ℕ, CircleExistence T ∧ GowdyExistence T')
    ws, qd = waves()
    for r in qd['runs']:   # the first law of gowdy_first_law, on the truncated lattice: d heat / d tau = -2 eps (<V> - <V>_0), summed step by step
        s = r['snaps']
        r['firstlaw'] = float('%.3g' % max(abs(b['w'] - (b['heat'] - s[0]['heat'])) / (1 + abs(b['heat'])) for b in s))
        if r['firstlaw'] > 1e-2:
            sys.exit(f"roots: the first law misses by {r['firstlaw']} at N = {r['N']}, hbar = {r['hb']}, {r['start']}")
    data = {'thms': thms, 'waves': ws, 'quantum': qd}
    css = dec25view.src('scripts/towerbenchview.py')
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    page = HTML.replace('__CSS__', css).replace('__NAV__', viewer_nav.nav_for('roots.html')).replace('__DATA__', blob)
    with open(OUT, 'w', encoding='utf-8') as h:
        h.write(page)
    print(f"roots: {len(thms)} theorems named, all on the standard axioms; waves at R = {', '.join(str(round(w['R'], 6)) for w in ws)}, "
          f"a(2) = {', '.join(str(round(w['a'][1], 6)) for w in ws)}; quantum lattice: {len(qd['runs'])} runs, orthonormal to "
          f"{qd['gram_off']:.1e}, first law to {max(r['firstlaw'] for r in qd['runs']):.1e}; wrote dag/viewer/roots.html ({os.path.getsize(OUT) // 1024} KB)")
    viewer_nav.main()


HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Root I and Root II, in 3D</title>
__CSS__
<style>
:root{--s1:#257de0;--s2:#f47230;--s3:#00b894}
@media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s1:#338ced;--s2:#e76624;--s3:#00a888}}
:root[data-theme="dark"]{--s1:#338ced;--s2:#e76624;--s3:#00a888}
canvas.v3{width:100%;display:block;cursor:grab;border-radius:8px;background:var(--soft)} canvas.v3:active{cursor:grabbing}
.ctl{display:flex;gap:14px;flex-wrap:wrap;align-items:center;margin:8px 0;font-size:13px}
input[type=range]{width:150px}
code{font-family:var(--mono);font-size:12.5px}
.ok{color:#2f7d4f} .bad{color:var(--hi)}
.tag{display:inline-block;font-size:12px;padding:1px 8px;border-radius:10px;border:1px solid var(--line);margin-left:6px;vertical-align:2px}
.tag.thm{border-color:#2f7d4f;color:#2f7d4f} .tag.open{border-color:var(--hi);color:var(--hi)}
.st td,.st th{text-align:left;vertical-align:top} .st td:last-child{white-space:nowrap}
h3{font-size:15px;margin:0 0 6px}
.wavy{display:grid;grid-template-columns:1fr 1fr;gap:18px;margin:14px 0 4px;max-width:960px}.wavy svg{width:100%;height:auto;display:block}@media(max-width:760px){.wavy{grid-template-columns:1fr}}
</style>
</head>
<body>
<header>
  <h1>Root I and Root II, in 3D</h1>
  <nav class="sec"><a href="#what">What is drawn</a><a href="#root1">Root I</a><a href="#root2">Root II</a><a href="#quantum">Its quantum states</a><a href="#split">The split</a><a href="#statements">Statements</a></nav>
  <details><summary>Pages ▾</summary><nav>__NAV__</nav></details>
</header>
<main>
<section id="what"><h2>What is drawn</h2>
<div class="card">
<p style="margin-top:0"><b>Root I</b><span class="tag thm">a theorem</span> is one point of space near the singularity. The universe there moves as a
billiard on the modular table <span class="mono">PGL₂(ℤ)\ℍ</span>, the region <span class="mono">0 ≤ x ≤ ½, x² + y² ≥ 1</span>, and its quantum states are the odd
Hecke waves, zero on the three walls, each evolving at its own frequency (<code>RH.GravityLaw.Root.RootI</code>, 45 clauses).
<b>Root II</b><span class="tag thm">a theorem</span> is all the points of a circle at once, the Gowdy space-times: a copy of the table
at every point of the circle, with neighbouring points coupled by <span class="mono">e^{−2τ}</span>, which tends to 0 toward the singularity, where the points
decouple into independent billiards. As <span class="mono">ħ → 0</span>, with ever more points, the quantum lattices follow every solution of Einstein’s equations in the table, and what they follow solves
the equations for its two waves (<code>RH.GravityLaw.EinsteinLimit.rootIIJoint</code>); with total momentum zero and no ripples in the states, all of Einstein’s vacuum equations (<code>rootIIVacuum</code>). Its earlier form <span class="tag open">open</span> asks for a field at a fixed <span class="mono">ħ</span>, the points taken to infinity
(<code>RH.GravityLaw.Root.RootII</code>); <b>the split</b> is how that form has to be written: the average of the field round the circle apart from the waves round it (<code>RootIISplit</code>).</p>
<p class="note" style="margin-bottom:0">These are pictures of the objects the statements are about, computed from the definitions, not theorems. The waves are
the real first two odd Hecke waves of the table, computed by the tree's own collocation and checked against the Laplacian, two Hecke operators and the walls.
The ring follows the classical Gowdy equations, the wave map into the half-plane that the tree states, which Root II proves to be its classical limit. The quantum field
at a fixed <span class="mono">ħ</span> is not known to exist; its fluctuation size and the split are drawn to scale from the definitions of <span class="mono">Z</span> and of the
admissible test functions, not from a solution. Drag to turn a picture; scroll to zoom.</p>
</div></section>

<section id="root1"><h2>Root I: one point of space</h2>
<div class="row">
<div class="card grow" style="min-width:460px"><canvas id="cv1" class="v3"></canvas>
<div class="ctl"><label>show <select id="w1mode"><option value="2">the two waves together, evolving</option><option value="0">the first odd wave, R = 9.5337</option><option value="1">the second odd wave, R = 12.1730</option></select></label>
<label><input type="checkbox" id="ball" checked> the classical billiard</label><label>speed <input id="sp1" type="range" min="0" max="2" step="0.05" value="0.6"></label>
<button id="pause1">pause</button></div>
<div class="legend"><span><i class="sw" style="background:var(--lo)"></i>wave below 0</span><span><i class="sw" style="background:var(--mid);border:1px solid var(--line)"></i>0</span><span><i class="sw" style="background:var(--hi)"></i>above 0</span><span><i class="sw" style="background:var(--ink);border-radius:6px"></i>the ball and its path</span></div></div>
<div class="card grow"><div class="kv" id="kv1"></div>
<p class="note">The table's three walls are where the wave is zero: <span class="mono">x = 0</span>, <span class="mono">x = ½</span> and the arc
<span class="mono">|z| = 1</span>; the cusp runs off to the back, cut at <span class="mono">y = 2.2</span>. Each wave is
<span class="mono">Σ a(n) √y K_{iR}(2πny) sin 2πnx</span> with Hecke's coefficients, <span class="mono">a(2) = −1.0683…</span> for the first. In the time
<span class="mono">log s</span> each wave turns at its frequency <span class="mono">R</span> (<code>evolution_complete</code>), so two waves together change shape: that
is the quantum evolution of one point. The generator's square is the Laplacian less ¼ as operators on all of <span class="mono">L²</span>, domains included
(<code>generator_sq_all</code>); the walls of the quantised constraint give its resolvent (<code>walls_resolvent</code>, <code>RootI_quantised</code>); and every state in the domain of the Laplacian solves the Wheeler–DeWitt equation <span class="mono">(∂_τ² + Δ − ¼)Φ = 0</span> (<code>wheelerDeWitt_all</code>). Left of the quantisation: that the
whole equation with the walls' potential follows this evolution at late times. The ball is the classical motion, a geodesic of the half-plane
reflected at the walls (<code>table_of_bianchiNine</code>, <code>approach</code>); it leaves through the cusp, above the
cut, and comes back down, the long excursions of the billiard. That the waves of high frequency follow the ball, the classical limit, is
<code>LimitsAreArea</code>, open; <code>NoEscape</code>, its other half, is proved.</p></div>
</div></section>

<section id="root2"><h2>Root II: the circle of tables</h2>
<div class="row">
<div class="card grow" style="min-width:460px"><canvas id="cv2" class="v3"></canvas>
<div class="ctl"><label>points n <input id="nn" type="range" min="8" max="48" step="4" value="24"></label><span class="mono" id="nnout"></span>
<label>ħ <input id="hb" type="range" min="0.05" max="2" step="0.05" value="0.5"></label><span class="mono" id="hbout"></span>
<label><input type="checkbox" id="showsplit" checked> the split</label><button id="pause2">pause</button><button id="restart">start again</button></div>
<div class="legend"><span><i class="sw" style="background:var(--s1);border-radius:6px"></i>a point of the circle, in its table</span><span><i class="sw" style="background:var(--ink)"></i>neighbours, coupled by e^{−2τ}</span>
<span><i class="sw" style="background:var(--s2);border-radius:6px"></i>the circle's average (even fields)</span><span><i class="sw" style="background:var(--s3)"></i>the mean-zero waves (odd fields)</span></div></div>
<div class="card grow"><div class="kv" id="kv2"></div>
<p class="note">Each card is a copy of the table at one of <span class="mono">n</span> points of the circle; the card's height is <span class="mono">log y</span>.
Each point moves by the classical Gowdy equations, the wave map <span class="mono">z = Q + i e^{−P}</span> into the half-plane (<code>isWaveMap_halfPlane_iff</code>,
<code>gowdy_isVacuum_iff</code>): <span class="mono">P_ττ = e^{−2τ}P_θθ + e^{2P}(Q_τ² − e^{−2τ}Q_θ²)</span>, <span class="mono">Q_ττ = e^{−2τ}Q_θθ − 2(P_τQ_τ − e^{−2τ}P_θQ_θ)</span>,
on the lattice, shown reduced into the table. The lines between neighbours fade with the coupling <span class="mono">e^{−2τ}</span>: toward the singularity
the points decouple and each bounces in its own table, as Root I's billiard (<code>points_decouple</code>; on the quantum lattice
<code>gowdy_decouples</code>, <code>flow_decouples</code>, with the coupling <span class="mono">e^{−2τ}/ħ²</span>, <code>gowdy_eps</code>). The halo round each point is
the size of a quantum fluctuation in the window's units, <span class="mono">√(ħZ)</span>, with <span class="mono">Z = zLog(ħ, n) = 1/(1 + ħ log(n + 1))</span>,
the tree's witness that the window is not empty.</p></div>
</div></section>

<section id="root2proved"><h2>Root II, proved</h2>
<div class="card"><p class="note" style="margin:0">Take the lattice above with Planck’s constant <span class="mono">ħ</span>, nothing renormalised, on <span class="mono">⌈ħ^(−1/49)⌉ + 1</span> points, and let
<span class="mono">ħ → 0</span>. <b>Every solution is followed:</b> each periodic Gowdy solution of Einstein’s vacuum equations has unit states of bounded energy in which every field, a function of the points averaged round the
circle, has the value it has on the solution, for as long as the points stay in one copy of the table (<code>everySolution_rate</code>). <b>What is followed is a solution:</b> whatever periodic metric such states
follow there solves Einstein’s equations for <span class="mono">P</span> and <span class="mono">Q</span> (<code>onlySolutions_rate</code>). Together, with no hypothesis: <code>rootIIJoint</code>, confirmed by an independent checker.</p>
<p class="note">The second half is a symmetry. The motions <span class="mono">z ↦ z + s</span> and <span class="mono">z ↦ e^s z</span> of the half plane move all the points together and leave the lattice unchanged. Their two
currents are conserved, they are linear in the velocities, and in the limit the two conservation laws are Einstein’s two equations (<code>fieldEquations_of_weakLaw</code>). The walls of the table break the symmetry; the part of
a state that is fast enough to matter there is split off at the start (<code>exists_slow</code>). The equations for <span class="mono">λ</span>, with the momentum constraint, are not among
them, so what such states follow need not be a vacuum metric (<code>followed_not_vacuum</code>).</p>
<p class="note"><b>All of Einstein’s vacuum equations.</b> The momentum constraint is a condition on the states. Ask that at every time their energy above the lowest tends to the energy of the metric’s waves, so that they carry no
ripples the fields do not see, and that their total momentum round the circle tends to zero. Such states follow every Gowdy vacuum metric in the table (<code>everyVacuum_rate</code>), and what they follow is, with some periodic
<span class="mono">λ</span>, a solution of all of Einstein’s vacuum equations (<code>onlyVacuum_rate</code>). Together, with no hypothesis: <code>rootIIVacuum</code>.</p>
<p class="note"><b>With light in it, and no condition on the states.</b> Let streams of light run round the circle, one each way. Then the metrics that states of bounded energy follow in the table are exactly the Gowdy metrics that solve Einstein’s equations with
this light as the source (<code>RH.RipplesLight.rootII_light</code>, no hypothesis). The light carries the momentum that the metric’s waves lack (<code>light_momentum</code>), and no less light would do (<code>light_least</code>). <a href="universelight.html">See the ring that will not close.</a></p>
<p class="note"><b>Superpositions are mixtures.</b> States that follow two different metrics become orthogonal as <span class="mono">ħ → 0</span>, and a superposition shows in every field the mean over its metrics with the weights <span class="mono">|aᵢ|²</span>, the phases gone
(<code>RH.UniverseMix.orthogonal</code>, <code>superposition</code>, <code>rootII_mix</code>). Which universe is found is not said.</p>
<p class="note"><b>Across the walls.</b> The walls of the table are marks of the labels on the torus, and gravity has one set of labels for all of space (<code>RH.LatticeWork.axes_fixed</code>). Take the lattice whose points are relabelled
together, and not each by itself. On as many points as before it follows every periodic Gowdy vacuum metric, whatever walls it crosses, as long as at no time a relabelling leaves the whole universe as it is
(<code>RH.GravityLaw.UnfoldedLimit.everySolutionU</code>, <code>unfolded_follows</code>, no hypothesis). One that crosses the wall <span class="mono">|z| = 1</span> is worked out (<code>wavy_followed</code>).</p>
<p class="note"><b>And back.</b> The states that do this have bounded energy. Turn the question round, and ask what such states can follow: every periodic metric they follow solves Einstein’s equations for its two waves, whatever walls it crosses, if no open piece of space and time lies on them. Both halves together are one theorem
(<code>RH.GravityLaw.UnfoldedOnly.rootIIUnfolded</code>, no hypothesis), and the universe drawn below is in both (<code>wavy_both</code>). With the energy of those waves and no momentum round the circle, what they follow solves all of Einstein’s vacuum equations, and every such universe is followed (<code>rootIIVacuumUnfolded</code>, <code>wavy_vacuum_both</code>). So the walls were never in the way of gravity. They were in the way of the first proof, which gave every point of space its own labels.</p>
<div class="wavy"><div><svg id="wavy1" viewBox="0 0 430 430" role="img" aria-label="the shapes of a universe crossing the copies of the table"></svg><p class="note"><b>On the labels.</b> The shapes of one vacuum universe, round its circle, at one time: the line
<span class="mono">x = ¼</span>, <span class="mono">log y = τ − m(τ) cos θ</span> (<code>wavyPt_im</code>). The thin lines are walls; each colour change is a wall crossed.</p></div>
<div><svg id="wavy2" viewBox="0 0 430 430" role="img" aria-label="the same universe folded into one copy of the table"></svg><p class="note"><b>Without the labels.</b> The same shapes folded into one copy of the table: at each wall the line turns back. Nothing happens to the universe there; only its name changes.</p></div></div>
<div class="ctl"><label>time τ <input id="wavyt" type="range" min="0" max="1" step="0.01" value="0.3"></label><span class="mono" id="wavyo"></span></div>
<p class="note"><b>Open:</b> universes that lie along a wall; the momentum constraint for those that cross one; a fixed <span class="mono">ħ</span>; metrics with no symmetry.</p></div>
</section>

<section id="continuum"><h2>The continuum of points, proved</h2>
<div class="card"><p class="note" style="margin:0">At small coupling the circle of tables moves as a free closed string. Its renormalised vertex operators
<span class="mono">cos(p_v log height / g_n)</span>, <span class="mono">p_v = 1/(v + 1)</span>, have the two uniform bounds and, in every limit, the clauses
SpeedOne, Interacting and Clustering (<code>continuumCore</code>), for every wave system and with no hypothesis. The limit has a Hilbert space with a cyclic
vacuum and a unitary evolution (<code>circleExistence</code>). So on constantterm/gln's statements Root I's inputs are Lindenstrauss's theorem alone
(<code>rootIInputs_iff_area</code>), and Root II at a fixed <span class="mono">ħ</span> is its Gowdy half: the circle at a coupling that changes with time (<code>rootII_iff</code>,
<code>rootIIRen_iff</code>). What survives in the limit is one massless free field. It has no mass gap (<code>no_mass_gap</code>), every solution of the
continuum clauses loses its lattice gap (<code>grid_goes_massless</code>), and its one massless wave is the network's light, the wave that is the same at
every table (<code>light_on_tables</code>, <code>cm_is_light</code>). The table's curvature and walls do not survive in it.</p></div>
</section>

<section id="quantum"><h2>Root II's quantum states, on a few points</h2>
<div class="row">
<div class="card grow" style="min-width:460px"><canvas id="cv3" class="v3"></canvas>
<div class="ctl"><label>points <select id="qN"><option>3</option><option>4</option><option selected>5</option></select></label>
<label>ħ <select id="qh"><option value="0.5">0.5</option><option value="1" selected>1</option></select></label>
<label>start <select id="qs"><option value="made" selected>a made state: an insertion at point 0</option><option value="vacuum">the lowest state</option></select></label>
<button id="pause3">pause</button></div>
<div class="ctl"><label>time τ <input id="qt" type="range" min="0" max="1000" step="1" value="0" style="width:260px"></label><span class="mono" id="qtout"></span>
<label>speed <input id="qsp" type="range" min="0.05" max="1.5" step="0.05" value="0.35"></label></div>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>each point's probability over its table</span><span><i class="sw" style="background:var(--s2)"></i>bar: how far the point is from its lowest wave</span><span><i class="sw" style="background:var(--ink)"></i>neighbours, by the strength of the coupling</span></div></div>
<div class="card grow"><div class="kv" id="kv3"></div>
<p class="note">This is the lattice of Root II itself, on 3 to 5 points, with each point's states cut to the first three odd Hecke waves of the
table, <span class="mono">R = 9.5337, 12.1730, 14.3585</span>: the finite approximations the tree's existence proof is built on (<code>Root/Galerkin.lean</code>).
The Hamiltonian is <span class="mono">Σᵢ −yᵢ²Δᵢ + ε Σᵢ d(zᵢ, zᵢ₊₁)²</span> (<code>many_points</code>), the distance being the true hyperbolic one, integrated over
the table; the coupling is <span class="mono">ε = e^{−2τ}/(ħZ)²</span> and the rate <span class="mono">ħZ(n + 1)/2L</span> (<code>gRen_eps</code>, <code>gRen_rate</code>),
<span class="mono">Z = zLog</span>, <span class="mono">L = 2π</span>, and the state is evolved exactly over each small step. A made state is the lowest state with
the phase <span class="mono">e^{i s log y}</span> of an observable put in at point 0 (<code>latMade</code> with a test function at one point). Watch it: while the
coupling is strong the insertion spreads round the circle; as <span class="mono">e^{−2τ}</span> dies the pattern freezes and each point keeps its own wave,
the decoupling at the singularity (<code>gowdy_decouples</code>). Started in the lowest state, the state does not stay there
(<code>lowest_not_followed</code>): it flips into higher levels, and the heat, the energy above the lowest level, follows the first law
(<code>gowdy_first_law</code>), checked below against the work <span class="mono">−2ε(⟨V⟩ − ⟨V⟩₀)</span>. A truncated, small lattice: a picture of the
theory's finite stages, not of its limit, which is not known to exist.</p></div>
</div>
<div class="row" style="margin-top:14px">
<div class="card grow"><h3>Flips: the chance of the lowest level</h3><svg id="qp" viewBox="0 0 420 200"></svg></div>
<div class="card grow"><h3>Heat and the first law</h3><svg id="qheat" viewBox="0 0 420 200"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s2)"></i>heat ⟨H⟩ − λ₀</span><span>dashed: ∫ −2ε(⟨V⟩ − ⟨V⟩₀) dτ</span></div></div>
<div class="card grow"><h3>The levels decouple</h3><svg id="qlev" viewBox="0 0 420 200"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>λₖ − λ₀ of the lattice</span><span>ticks at the right: the uncoupled sums</span></div></div>
</div></section>

<section id="split"><h2>The split: the average apart from the waves</h2>
<div class="row">
<div class="card grow" style="min-width:420px"><h3>The field round the circle, now</h3><svg id="splitsvg" viewBox="0 0 640 260"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>P at each point of the circle</span><span><i class="sw" style="background:var(--s2)"></i>its average: the even field</span>
<span><i class="sw" style="background:var(--s3);opacity:.5"></i>the mean-zero part: the odd field</span><span>dashed: a test function of mean zero</span></div></div>
<div class="card grow"><p class="note" style="margin-top:0">Why the split. The coupling has to run to zero, <span class="mono">Z → 0</span>, wherever the limit fields exist
(<code>split_Z_zero</code>), so the waves are read in units of their own fluctuation, a slope up to <span class="mono">C/√(ħZ)</span>, which grows. Scaled that way,
the average round the circle has no limit field, because a constant test function meets it (<code>not_hasFields_scaled</code>). So <code>RootIISplit</code> splits
the fields: the even field <span class="mono">2k</span> is the observable itself, with bounded slope, against any test function, and carries the average and the
classical limit; the odd field <span class="mono">2k + 1</span> may be steep and is tested only against functions of mean zero (<code>Adm</code>), so a constant test
function never meets it (<code>not_adm_constTest</code>). What it leaves open is one quantity: the even fields move with the classical solution only if the heat
of the made states grows at least like <span class="mono">1/(ħZ)</span>; with less, there are no data, whatever the odd fields do
(<code>split_no_small_heat</code>, <code>static_no_classical</code>).</p>
<p class="note">Two choices of the split are now settled. <b>Tying</b> the steep fields to the plain ones by exactly <span class="mono">1/√Z</span>
leaves no data at all: once the waves are normalised so that they have a limit, the plain field has no waves left and cannot follow a classical wave
that varies round the circle (<code>not_rootIISplitTied</code>, with no hypothesis). So the steep fields have to be a family of their own. <b>The heat floor</b> would have to hold, if the fields of the split exist, in the forms the argument allows: at one of finitely many small <span class="mono">ħ</span>, as small as one likes, for all large
<span class="mono">n</span> (<code>split_heat_floor</code>), while from above the heat is at most of the size <span class="mono">(n + 1)²</span>
(<code>split_heat_square</code>). From the thermal side, with Z bounded below, which the split forbids: below a fixed temperature the thermal states fall onto the lowest state exponentially in the
number of points, and at a fixed inverse temperature the entropy of the points wins and the lowest state is lost (<code>thermal_collapse</code>,
<code>thermal_weight_tendsto_one</code>).</p>
<h3 style="margin-top:12px">The heat the average needs</h3><svg id="heatsvg" viewBox="0 0 520 220"></svg>
<p class="note">The line is <span class="mono">1/(ħZ) = 1/ħ + log(n + 1)</span> at <span class="mono">Z = zLog</span>, against the number of points on a log scale,
the dot at the current <span class="mono">n</span>. Whether the heat on the lattice grows that fast is the open question; it is not computed here.</p>
<p class="note">On the free linear lattice it is computed. There the heat is of the size <span class="mono">log n</span>, the size this line asks for, so at
<span class="mono">Z = zLog</span> the floor holds (<code>zLog_heat_linear</code>, <code>log_point</code>); but all of it sits in waves shorter than any fixed wave,
and a field smeared with bounded weights neither moves nor fluctuates (<code>heat_short</code>, <code>smeared_dead</code>, <code>long_dead</code>). On the
interacting lattice the commutator with an insertion is exact (<code>comm_exact</code>), an insertion stands still when the gradient of the made states along it
vanishes, so a moving field needs that gradient (<code>still_of_dirQuiet</code>, <code>split_dir_moves</code>), an insertion adds no classical energy to states whose
classical energy is bounded (<code>split_insertion_free</code>), the evolution alone adds at most the drop of the lowest energy (<code>heat_ceiling</code>), and a kicked insertion moves at every number of points, with
nothing uniform in <span class="mono">n</span> (<code>kick_moves</code>). A reading,
not a theorem: what a smeared field needs is <span class="mono">ħZ</span> times the heat of the long waves, and that energy would have to come from the evolution
between the insertions.</p></div>
</div></section>

<section id="statements"><h2>Statements</h2>
<div class="card"><table class="st" id="sttab"></table><p class="note" id="stnote"></p>
<p class="note">Statements that are not theorems: the earlier forms of Root II, at a fixed <span class="mono">ħ</span>, <code>RH.GravityLaw.Root.RootII</code>, <code>RootIIRen</code> and <code>RootIISplit</code> (named <code>Prop</code>s, neither proved nor refuted), and one of Root I's four inputs: <code>LimitsAreArea</code>, Lindenstrauss's published theorem, not yet in Lean. <code>ContinuumCore</code> is a theorem since 30 December (<code>RH.GravityLaw.FreeString.continuumCore</code>: at small coupling the circle of tables is a free string, and the limit is one free field). The other two are proved: <code>RamanujanPetersson</code> and <code>WaveZerosOnLine</code> follow from constantterm/gln's theorem on Maass forms, whose Lean Andrew Sutherland's comparator accepted on 30 December and whose files are not compiled here (<code>RH.GLnWaves.ramanujan_of_gln</code>, <code>waveZerosOnLine_of_gln</code>), and the classical limit is what is left (<code>RH.GravityLaw.FreeString.rootIInputs_iff_area</code>). Of the inputs that <code>rootI_conditional</code> lists, <code>WaveEdge</code> and <code>NoEscape</code> are theorems since 25 December.</p></div></section>
<footer class="note" style="margin:20px 0">Generated by <code>scripts/rootsview.py</code>: the waves by Sage on every run, the statuses from
<code>dag/viewer/roots.axioms.out</code>; the ring and the split are computed in the browser.</footer>
</main>
<div id="tip" style="position:fixed;z-index:20;display:none;max-width:420px;background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:8px 10px;font-size:13px;pointer-events:none"></div>
<script>
const D = __DATA__;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const code = s => esc(s).replace(/`([^`]+)`/g, '<code>$1</code>').replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>');
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
function hex(c) { c = c.replace('#', ''); if (c.length === 3) c = c.split('').map(x => x + x).join(''); return [0, 2, 4].map(i => parseInt(c.slice(i, i + 2), 16)); }
function mix(a, b, t) { return a.map((x, i) => Math.round(x + (b[i] - x) * t)); }
const rgb = (c, a) => a === undefined ? `rgb(${c[0]},${c[1]},${c[2]})` : `rgba(${c[0]},${c[1]},${c[2]},${a})`;
let COL = {};
function readColours() { COL = {lo: hex(css('--lo')), mid: hex(css('--mid')), hi: hex(css('--hi')), ink: hex(css('--ink')), muted: hex(css('--muted')), s1: hex(css('--s1')), s2: hex(css('--s2')), s3: hex(css('--s3')), line: hex(css('--line')), panel: hex(css('--panel'))}; }
readColours(); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', readColours);
function div(v) { v = Math.max(-1, Math.min(1, v)); return v < 0 ? mix(COL.mid, COL.lo, -v) : mix(COL.mid, COL.hi, v); }

/* ---------- a small 3D view: perspective, drag to turn, scroll to zoom ---------- */
function View(cv, ratio, yaw, pitch, dist) {
  const v = {yaw, pitch, dist, auto: 0};
  function size() { const W = cv.clientWidth, H = Math.round(W * ratio), d = devicePixelRatio || 1; cv.width = W * d; cv.height = H * d; cv.style.height = H + 'px'; v.W = W; v.H = H; v.c = cv.getContext('2d'); v.c.setTransform(d, 0, 0, d, 0, 0); }
  size(); addEventListener('resize', size);
  let drag = null;
  cv.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY]; cv.setPointerCapture(e.pointerId); });
  cv.addEventListener('pointermove', e => { if (!drag) return; v.yaw += (e.clientX - drag[0]) * 0.01; v.pitch = Math.max(-0.2, Math.min(1.45, v.pitch + (e.clientY - drag[1]) * 0.01)); drag = [e.clientX, e.clientY]; });
  cv.addEventListener('pointerup', () => drag = null);
  cv.addEventListener('wheel', e => { e.preventDefault(); v.dist = Math.max(1.6, Math.min(9, v.dist * (1 + e.deltaY * 0.001))); }, {passive: false});
  v.p = ([x, y, z]) => {
    const cy = Math.cos(v.yaw), sy = Math.sin(v.yaw); let X = cy * x + sy * z, Z = -sy * x + cy * z;
    const cp = Math.cos(v.pitch), sp = Math.sin(v.pitch); const Y = cp * y - sp * Z; Z = sp * y + cp * Z;
    const d = v.dist + Z, f = v.H * 0.95 / d; return [v.W / 2 + X * f, v.H / 2 - Y * f, d];
  };
  return v;
}

/* ---------- Root I: the waves on the table ---------- */
const WV = D.waves, NX = WV[0].NX, NY = WV[0].NY, YM = WV[0].YMAX;
const tx = x => (x - 0.25) * 3.2, tz = y => (y - 1.55) * 1.7;
function ybase(x) { return Math.sqrt(1 - x * x); }
function gridPt(i, j) { const x = i / (2 * NX), y = ybase(x) + (YM - ybase(x)) * j / NY; return [x, y]; }
const v1 = View($('cv1'), 0.68, -0.55, 0.62, 3.4);
let t1 = 0, run1 = true;
const ball = {x: 0.21, y: 1.35, vx: 0.83, vy: 0.56, trail: []};
(function () { const s = Math.hypot(ball.vx, ball.vy); ball.vx *= ball.y / s; ball.vy *= ball.y / s; })();
function geoStep(b, h) {   // unit-speed geodesic of dx² + dy² over y², reflected at the three walls
  const f = s => [s[2], s[3], 2 * s[2] * s[3] / s[1], (s[3] * s[3] - s[2] * s[2]) / s[1]];
  let s = [b.x, b.y, b.vx, b.vy];
  const k1 = f(s), k2 = f(s.map((v, i) => v + h / 2 * k1[i])), k3 = f(s.map((v, i) => v + h / 2 * k2[i])), k4 = f(s.map((v, i) => v + h * k3[i]));
  s = s.map((v, i) => v + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]));
  let [x, y, vx, vy] = s;
  if (x < 0) { x = -x; vx = -vx; }
  if (x > 0.5) { x = 1 - x; vx = -vx; }
  const r = Math.hypot(x, y); if (r < 1) { const nx = x / r, ny = y / r, d = vx * nx + vy * ny; vx -= 2 * d * nx; vy -= 2 * d * ny; x /= r * r; y /= r * r; }
  const sp = Math.hypot(vx, vy); vx *= y / sp; vy *= y / sp;
  Object.assign(b, {x, y, vx, vy});
}
function waveAt(w, x, y) {   // bilinear in the grid
  if (y > YM) return 0; const i = Math.min(NX - 1e-9, x * 2 * NX), j = Math.min(NY - 1e-9, Math.max(0, (y - ybase(x)) / (YM - ybase(x)) * NY));
  const i0 = Math.floor(i), j0 = Math.floor(j), a = i - i0, b = j - j0, g = WV[w].grid;
  return (1 - a) * ((1 - b) * g[i0][j0] + b * g[i0][j0 + 1]) + a * ((1 - b) * g[i0 + 1][j0] + b * g[i0 + 1][j0 + 1]);
}
function height(mode, x, y, t) {
  if (mode === 2) return 0.5 * (waveAt(0, x, y) * Math.cos(WV[0].R * t) + waveAt(1, x, y) * Math.cos(WV[1].R * t));
  return waveAt(mode, x, y) * Math.cos(WV[mode].R * t);
}
function drawRoot1() {
  const v = v1, c = v.c, mode = +$('w1mode').value; c.clearRect(0, 0, v.W, v.H);
  const H = 1.0, quads = [];
  const val = [];
  for (let i = 0; i <= NX; i++) { val.push([]); for (let j = 0; j <= NY; j++) { const g0 = WV[0].grid[i][j], g1 = WV[1].grid[i][j];
    val[i].push(mode === 2 ? 0.5 * (g0 * Math.cos(WV[0].R * t1) + g1 * Math.cos(WV[1].R * t1)) : (mode === 0 ? g0 : g1) * Math.cos(WV[mode].R * t1)); } }
  const W3 = (i, j) => { const [x, y] = gridPt(i, j); return [tx(x), H * val[i][j], tz(y)]; };
  for (let i = 0; i < NX; i++) for (let j = 0; j < NY; j++) {
    const P = [W3(i, j), W3(i + 1, j), W3(i + 1, j + 1), W3(i, j + 1)], S = P.map(v.p);
    const e1 = P[1].map((a, k) => a - P[0][k]), e2 = P[3].map((a, k) => a - P[0][k]);
    const n = [e1[1] * e2[2] - e1[2] * e2[1], e1[2] * e2[0] - e1[0] * e2[2], e1[0] * e2[1] - e1[1] * e2[0]], nl = Math.hypot(...n) || 1;
    const shade = 0.72 + 0.28 * Math.abs((n[0] * -0.3 + n[1] * 0.9 + n[2] * -0.3) / nl);
    const vv = (val[i][j] + val[i + 1][j] + val[i + 1][j + 1] + val[i][j + 1]) / 4;
    quads.push({S, d: (S[0][2] + S[1][2] + S[2][2] + S[3][2]) / 4, col: div(vv * 2.6).map(x => Math.round(x * shade))});
  }
  quads.sort((a, b) => b.d - a.d);
  quads.forEach(q => { c.beginPath(); q.S.forEach((s, k) => k ? c.lineTo(s[0], s[1]) : c.moveTo(s[0], s[1])); c.closePath(); c.fillStyle = rgb(q.col); c.fill(); c.strokeStyle = rgb(q.col); c.lineWidth = 0.6; c.stroke(); });
  // the walls, at height 0
  c.strokeStyle = rgb(COL.ink, 0.75); c.lineWidth = 1.5; c.beginPath();
  const wall = [];
  for (let k = 0; k <= 20; k++) { const a = Math.PI / 2 - (Math.PI / 6) * k / 20; wall.push([Math.cos(a), Math.sin(a)]); }
  wall.push([0.5, YM]); wall.push([0, YM]); wall.push([0, 1]);
  wall.forEach(([x, y], k) => { const s = v.p([tx(x), 0, tz(y)]); k ? c.lineTo(s[0], s[1]) : c.moveTo(s[0], s[1]); }); c.stroke();
  c.fillStyle = rgb(COL.muted); c.font = '12px ' + css('--sans');
  [[0, 1.7, 'x = 0'], [0.5, 1.4, 'x = ½'], [0.3, 0.94, '|z| = 1'], [0.25, YM, 'cusp ↑']].forEach(([x, y, s]) => { const p = v.p([tx(x), 0.02, tz(y)]); c.fillText(s, p[0] + 4, p[1] - 4); });
  if ($('ball').checked) {
    c.strokeStyle = rgb(COL.ink, 0.55); c.lineWidth = 1.5; c.beginPath(); let on = false;
    ball.trail.forEach(([x, y, hgt]) => { if (y > YM) { on = false; return; } const s = v.p([tx(x), hgt + 0.015, tz(y)]); on ? c.lineTo(s[0], s[1]) : c.moveTo(s[0], s[1]); on = true; }); c.stroke();
    if (ball.y <= YM) { const s = v.p([tx(ball.x), H * height(mode, ball.x, ball.y, t1) + 0.02, tz(ball.y)]); c.beginPath(); c.arc(s[0], s[1], 5, 0, 7); c.fillStyle = rgb(COL.ink); c.fill(); c.strokeStyle = rgb(COL.panel); c.lineWidth = 2; c.stroke(); }
  }
  $('kv1').innerHTML = `<span>shown</span><b>${mode === 2 ? 'the two waves together' : 'wave ' + (mode + 1)}</b><span>frequencies R</span><b>${WV[0].R.toFixed(6)}, ${WV[1].R.toFixed(6)}</b>` +
    `<span>eigenvalue ¼ + R²</span><b>${(0.25 + WV[0].R ** 2).toFixed(4)}, ${(0.25 + WV[1].R ** 2).toFixed(4)}</b><span>a(2), a(3) of the first</span><b>${WV[0].a[1].toFixed(6)}, ${WV[0].a[2].toFixed(6)}</b>` +
    `<span>time log s</span><b>${t1.toFixed(3)}</b><span>checks (Laplacian, T₂, T₃, wall)</span><b>${WV.map(w => Math.max(Math.abs(w.lap), ...w.hecke, w.wall).toExponential(1)).join(', ')}</b>`;
}

/* ---------- Root II: the classical Gowdy lattice ---------- */
const v2 = View($('cv2'), 0.68, -0.4, 0.5, 4.6);
let GS = null, run2 = true;
function gowdyInit(n) {
  const th = Array.from({length: n}, (_, j) => 2 * Math.PI * j / n);
  GS = {n, tau: 0, P: th.map(t => 0.1 + 0.55 * Math.cos(t) + 0.2 * Math.sin(2 * t)), Q: th.map(t => 0.35 * Math.sin(t) + 0.12 * Math.cos(3 * t)),
        Pt: th.map(t => 0.55 + 0.25 * Math.cos(2 * t) - 0.15 * Math.sin(t)), Qt: th.map(t => 0.5 * Math.cos(t) + 0.2 * Math.sin(3 * t))};
}
function gowdyRHS(s, tau) {
  const n = s.P.length, dth = 2 * Math.PI / n, e = Math.exp(-2 * tau), Ptt = new Array(n), Qtt = new Array(n);
  for (let j = 0; j < n; j++) {
    const a = (j + n - 1) % n, b = (j + 1) % n;
    const Pth = (s.P[b] - s.P[a]) / (2 * dth), Qth = (s.Q[b] - s.Q[a]) / (2 * dth);
    const Pthth = (s.P[b] - 2 * s.P[j] + s.P[a]) / (dth * dth), Qthth = (s.Q[b] - 2 * s.Q[j] + s.Q[a]) / (dth * dth);
    const e2P = Math.exp(2 * s.P[j]);
    Ptt[j] = e * Pthth + e2P * (s.Qt[j] * s.Qt[j] - e * Qth * Qth);
    Qtt[j] = e * Qthth - 2 * (s.Pt[j] * s.Qt[j] - e * Pth * Qth);
  }
  return {P: s.Pt, Q: s.Qt, Pt: Ptt, Qt: Qtt};
}
function gowdyStep(h) {
  const s = GS, add = (a, k, c) => ({P: a.P.map((v, i) => v + c * k.P[i]), Q: a.Q.map((v, i) => v + c * k.Q[i]), Pt: a.Pt.map((v, i) => v + c * k.Pt[i]), Qt: a.Qt.map((v, i) => v + c * k.Qt[i])});
  const k1 = gowdyRHS(s, s.tau), k2 = gowdyRHS(add(s, k1, h / 2), s.tau + h / 2), k3 = gowdyRHS(add(s, k2, h / 2), s.tau + h / 2), k4 = gowdyRHS(add(s, k3, h), s.tau + h);
  ['P', 'Q', 'Pt', 'Qt'].forEach(f => { s[f] = s[f].map((v, i) => v + h / 6 * (k1[f][i] + 2 * k2[f][i] + 2 * k3[f][i] + k4[f][i])); });
  s.tau += h;
  if (!s.P.every(Number.isFinite) || !s.Q.every(Number.isFinite) || s.tau > 9) gowdyInit(s.n);
}
function reduce(x, y) {   // into the table 0 ≤ x ≤ ½, x² + y² ≥ 1, by PGL₂(ℤ)
  for (let k = 0; k < 200; k++) { x -= Math.round(x); if (x < 0) x = -x; const r = x * x + y * y; if (r >= 1 - 1e-12) break; x /= r; y /= r; }
  return [x, y];
}
const LV0 = Math.log(Math.sqrt(3) / 2), LV1 = Math.log(8);
function cardPt(j, n, x, y, R0) {   // a point of the table on the card of point j
  const phi = 2 * Math.PI * j / n, c = Math.cos(phi), s = Math.sin(phi), u = (x - 0.25) * 0.5, w = Math.min(1, (Math.log(y) - LV0) / (LV1 - LV0));
  return [R0 * c - u * s, -0.35 + w * 0.95, R0 * s + u * c];
}
function zLog(hb, n) { return 1 / (1 + hb * Math.log(n + 1)); }
function drawRoot2() {
  const v = v2, c = v.c, n = GS.n, hb = +$('hb').value, Z = zLog(hb, n), sc = Math.sqrt(hb * Z); c.clearRect(0, 0, v.W, v.H);
  const R0 = 1.55, items = [];
  const pts = GS.P.map((P, j) => reduce(GS.Q[j], Math.exp(-P)));
  const outline = [];
  for (let k = 0; k <= 10; k++) { const a = Math.PI / 2 - (Math.PI / 6) * k / 10; outline.push([Math.cos(a), Math.sin(a)]); }
  outline.push([0.5, 8]); outline.push([0, 8]); outline.push([0, 1]);
  for (let j = 0; j < n; j++) {
    const S = outline.map(([x, y]) => v.p(cardPt(j, n, x, y, R0)));
    items.push({d: S.reduce((a, s) => a + s[2], 0) / S.length + 0.01, draw: () => { c.beginPath(); S.forEach((s, k) => k ? c.lineTo(s[0], s[1]) : c.moveTo(s[0], s[1])); c.closePath(); c.fillStyle = rgb(COL.panel, 0.55); c.fill(); c.strokeStyle = rgb(COL.line); c.lineWidth = 1; c.stroke(); }});
    const p = v.p(cardPt(j, n, pts[j][0], Math.min(pts[j][1], 8), R0)), f = v.H * 0.95 / p[2];
    items.push({d: p[2] - 0.01, draw: () => { c.beginPath(); c.arc(p[0], p[1], Math.max(2, sc * 0.95 / (LV1 - LV0) * f), 0, 7); c.fillStyle = rgb(COL.s1, 0.13); c.fill();
      c.beginPath(); c.arc(p[0], p[1], 4, 0, 7); c.fillStyle = rgb(COL.s1); c.fill(); c.strokeStyle = rgb(COL.panel); c.lineWidth = 1.5; c.stroke(); }});
  }
  const alpha = Math.exp(-GS.tau);
  for (let j = 0; j < n; j++) { const a = v.p(cardPt(j, n, pts[j][0], Math.min(pts[j][1], 8), R0)), b = v.p(cardPt((j + 1) % n, n, pts[(j + 1) % n][0], Math.min(pts[(j + 1) % n][1], 8), R0));
    items.push({d: (a[2] + b[2]) / 2, draw: () => { c.beginPath(); c.moveTo(a[0], a[1]); c.lineTo(b[0], b[1]); c.strokeStyle = rgb(COL.ink, 0.85 * alpha); c.lineWidth = 1.5; c.stroke(); }}); }
  if ($('showsplit').checked) {
    const Pm = GS.P.reduce((a, b) => a + b, 0) / n, Qm = GS.Q.reduce((a, b) => a + b, 0) / n, zm = reduce(Qm, Math.exp(-Pm));
    const cen = (x, y) => [(x - 0.25) * 1.1, -0.2 + Math.min(1, (Math.log(y) - LV0) / (LV1 - LV0)) * 1.2, 0];
    const S = outline.map(([x, y]) => v.p(cen(x, y))), q = v.p(cen(zm[0], Math.min(zm[1], 8)));
    items.push({d: S.reduce((a, s) => a + s[2], 0) / S.length, draw: () => { c.beginPath(); S.forEach((s, k) => k ? c.lineTo(s[0], s[1]) : c.moveTo(s[0], s[1])); c.closePath(); c.fillStyle = rgb(COL.panel, 0.7); c.fill(); c.strokeStyle = rgb(COL.s2); c.lineWidth = 1.5; c.stroke();
      c.beginPath(); c.arc(q[0], q[1], 7, 0, 7); c.fillStyle = rgb(COL.s2); c.fill(); c.strokeStyle = rgb(COL.panel); c.lineWidth = 2; c.stroke(); }});
    const rib = GS.P.map((P, j) => { const phi = 2 * Math.PI * j / n, h = Math.max(-0.6, Math.min(0.6, 0.06 * (P - Pm) / sc)); return v.p([0.95 * Math.cos(phi), -0.55 + h, 0.95 * Math.sin(phi)]); });
    const base = GS.P.map((_, j) => { const phi = 2 * Math.PI * j / n; return v.p([0.95 * Math.cos(phi), -0.55, 0.95 * Math.sin(phi)]); });
    for (let j = 0; j < n; j++) { const k = (j + 1) % n; items.push({d: (rib[j][2] + rib[k][2]) / 2, draw: () => { c.beginPath(); c.moveTo(base[j][0], base[j][1]); c.lineTo(rib[j][0], rib[j][1]); c.lineTo(rib[k][0], rib[k][1]); c.lineTo(base[k][0], base[k][1]); c.closePath(); c.fillStyle = rgb(COL.s3, 0.35); c.fill();
      c.beginPath(); c.moveTo(rib[j][0], rib[j][1]); c.lineTo(rib[k][0], rib[k][1]); c.strokeStyle = rgb(COL.s3); c.lineWidth = 2; c.stroke(); }}); }
  }
  items.sort((a, b) => b.d - a.d); items.forEach(it => it.draw());
  $('nnout').textContent = n; $('hbout').textContent = hb.toFixed(2);
  $('kv2').innerHTML = `<span>time τ</span><b>${GS.tau.toFixed(2)}</b><span>coupling of neighbours e^{−2τ}</span><b>${Math.exp(-2 * GS.tau).toExponential(2)}</b>` +
    `<span>on the quantum lattice, e^{−2τ}/ħ²</span><b>${(Math.exp(-2 * GS.tau) / hb / hb).toExponential(2)}</b><span>Z = zLog(ħ, n)</span><b>${Z.toFixed(4)}</b>` +
    `<span>fluctuation √(ħZ)</span><b>${sc.toFixed(4)}</b><span>heat the average needs, 1/(ħZ)</span><b>${(1 / (hb * Z)).toFixed(3)}</b>`;
}
function drawSplit() {
  const sv = $('splitsvg'), n = GS.n, NS = 'http://www.w3.org/2000/svg'; sv.innerHTML = '';
  const X0 = 40, X1 = 620, Ym = 130, mean = GS.P.reduce((a, b) => a + b, 0) / n, span = Math.max(1e-9, ...GS.P.map(p => Math.abs(p - mean))), Y = p => Ym - 90 * (p - mean) / span, X = j => X0 + (X1 - X0) * j / n;
  const mk = (t, a) => { const e = document.createElementNS(NS, t); for (const k in a) e.setAttribute(k, a[k]); sv.appendChild(e); return e; };
  let d = `M${X(0)} ${Ym}`; for (let j = 0; j <= n; j++) d += `L${X(j)} ${Y(GS.P[j % n])}`; d += `L${X(n)} ${Ym}Z`;
  mk('path', {d, fill: 'var(--s3)', 'fill-opacity': 0.3});
  mk('line', {x1: X0, x2: X1, y1: Ym, y2: Ym, stroke: 'var(--s2)', 'stroke-width': 2.5});
  let l = ''; for (let j = 0; j <= n; j++) l += (j ? 'L' : 'M') + X(j) + ' ' + Y(GS.P[j % n]); mk('path', {d: l, stroke: 'var(--s1)', 'stroke-width': 2, fill: 'none'});
  let tf = ''; for (let k = 0; k <= 200; k++) tf += (k ? 'L' : 'M') + (X0 + (X1 - X0) * k / 200) + ' ' + (Ym + 100 - 18 * Math.sin(2 * Math.PI * k / 200 * 2)); mk('path', {d: tf, stroke: 'var(--muted)', 'stroke-width': 1.5, 'stroke-dasharray': '6 4', fill: 'none'});
  const t1 = mk('text', {x: X0, y: 16, fill: 'var(--muted)', 'font-size': 12}); t1.textContent = `P round the circle at τ = ${GS.tau.toFixed(2)}: average ${mean.toFixed(3)}, largest departure ${span.toFixed(3)}`;
  const t2 = mk('text', {x: X1, y: 252, fill: 'var(--muted)', 'font-size': 12, 'text-anchor': 'end'}); t2.textContent = 'θ round the circle →';
}
function drawHeat() {
  const sv = $('heatsvg'), NS = 'http://www.w3.org/2000/svg', hb = +$('hb').value; sv.innerHTML = '';
  const X0 = 50, X1 = 500, Y0 = 180, Y1 = 14, LN = Math.log(1e6), f = n => 1 / hb + Math.log(n + 1), top = f(1e6) * 1.1, X = n => X0 + (X1 - X0) * Math.log(n) / LN, Y = h => Y0 - (Y0 - Y1) * h / top;
  const mk = (t, a, s) => { const e = document.createElementNS(NS, t); for (const k in a) e.setAttribute(k, a[k]); if (s) e.textContent = s; sv.appendChild(e); return e; };
  [1, 10, 100, 1e3, 1e4, 1e5, 1e6].forEach(n => { mk('line', {x1: X(n), x2: X(n), y1: Y1, y2: Y0, stroke: 'var(--grid)'}); mk('text', {x: X(n), y: Y0 + 16, fill: 'var(--muted)', 'font-size': 11, 'text-anchor': 'middle'}, n >= 1e3 ? (n / 1e3) + 'K' : n); });
  [0, top / 2, top].forEach(h => mk('text', {x: X0 - 6, y: Y(h) + 4, fill: 'var(--muted)', 'font-size': 11, 'text-anchor': 'end'}, h.toFixed(1)));
  let d = ''; for (let k = 0; k <= 120; k++) { const n = Math.exp(LN * k / 120); d += (k ? 'L' : 'M') + X(n) + ' ' + Y(f(n)); } mk('path', {d, stroke: 'var(--s2)', 'stroke-width': 2, fill: 'none'});
  const n0 = GS.n; mk('circle', {cx: X(n0), cy: Y(f(n0)), r: 5, fill: 'var(--s2)', stroke: 'var(--panel)', 'stroke-width': 2});
  mk('text', {x: X1, y: Y(f(1e6)) - 8, fill: 'var(--ink)', 'font-size': 12, 'text-anchor': 'end'}, '1/(ħZ), the heat the average needs');
  mk('text', {x: (X0 + X1) / 2, y: Y0 + 34, fill: 'var(--muted)', 'font-size': 12, 'text-anchor': 'middle'}, 'number of points n');
}

/* ---------- Root II's quantum states ---------- */
const QD = D.quantum, CXg = QD.card.CX, CUg = QD.card.CU, CV = QD.card.v;
const v3 = View($('cv3'), 0.68, -0.35, 0.45, 4.3);
let qrun = null, qi = 0, run3 = true, qmax = 1;
function pickRun() {
  const N = +$('qN').value, hb = +$('qh').value, st = $('qs').value;
  qrun = QD.runs.find(r => r.N === N && Math.abs(r.hb - hb) < 1e-9 && r.start === st); qi = 0;
  qmax = 0; qrun.snaps.forEach(s => s.rho.forEach(r => { for (let g = 0; g < CXg * CUg; g++) qmax = Math.max(qmax, dens(r, g)); }));
  qrun.work = qrun.snaps.map(s => s.w);
}
function dens(r, g) { let s = 0; for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) s += r[3 * a + b] * CV[a][g] * CV[b][g]; return Math.max(0, s); }
function snapAt(x) { const S = qrun.snaps, k = Math.max(0, Math.min(S.length - 2, Math.floor(x))), f = Math.min(1, Math.max(0, x - k)), A = S[k], B = S[k + 1];
  const lerp = (u, v) => u + (v - u) * f; return {t: lerp(A.t, B.t), e: lerp(A.e, B.e), heat: lerp(A.heat, B.heat), p0: lerp(A.p[0], B.p[0]), gap: lerp(A.lev[1], B.lev[1]),
    rho: A.rho.map((r, i) => r.map((v, j) => lerp(v, B.rho[i][j]))), k, f}; }
function drawQuantum() {
  const v = v3, c = v.c, N = qrun.N, s = snapAt(qi); c.clearRect(0, 0, v.W, v.H);
  const R0 = 1.25, items = [], wv = 0.95, hv = 1.1;
  const at = (j, x, u) => { const phi = 2 * Math.PI * j / N - Math.PI / 2, cc = Math.cos(phi), ss = Math.sin(phi), uu = (x - 0.25) * wv * 2; return [R0 * cc - uu * ss, -0.5 + u * hv, R0 * ss + uu * cc]; };
  for (let j = 0; j < N; j++) {
    const r = s.rho[j];
    for (let i = 0; i < CXg - 1; i++) for (let k = 0; k < CUg - 1; k++) {
      const g = i * CUg + k, x0 = 0.5 * i / (CXg - 1), x1 = 0.5 * (i + 1) / (CXg - 1), u0 = k / (CUg - 1), u1 = (k + 1) / (CUg - 1);
      const P = [at(j, x0, u0), at(j, x1, u0), at(j, x1, u1), at(j, x0, u1)].map(v.p);
      const d = (dens(r, g) + dens(r, g + CUg) + dens(r, g + CUg + 1) + dens(r, g + 1)) / 4 / qmax;
      items.push({d: (P[0][2] + P[2][2]) / 2, draw: () => { c.beginPath(); P.forEach((q, m) => m ? c.lineTo(q[0], q[1]) : c.moveTo(q[0], q[1])); c.closePath();
        c.fillStyle = rgb(mix(COL.panel, COL.s1, Math.min(1, Math.sqrt(d)))); c.fill(); c.strokeStyle = rgb(mix(COL.panel, COL.s1, Math.min(1, Math.sqrt(d)))); c.lineWidth = 0.5; c.stroke(); }});
    }
    const ex = Math.max(0, 1 - r[0]), b0 = v.p(at(j, 0.25, -0.12)), b1 = v.p(at(j, 0.25, -0.12 - 1.6 * ex));
    const lab = v.p(at(j, 0.25, 1.06));
    items.push({d: b0[2] - 0.05, draw: () => { c.beginPath(); c.moveTo(b0[0], b0[1]); c.lineTo(b1[0], b1[1]); c.strokeStyle = rgb(COL.s2); c.lineWidth = 7; c.lineCap = 'round'; c.stroke(); c.lineCap = 'butt';
      c.fillStyle = rgb(COL.muted); c.font = '11px ' + css('--sans'); c.fillText('point ' + j, lab[0] - 18, lab[1]); }});
  }
  const hopA = Math.min(1, s.e * Math.abs(QD.hop) / 3);
  for (let j = 0; j < N; j++) { const a = v.p(at(j, 0.5, 0.35)), b = v.p(at((j + 1) % N, 0.0, 0.35));
    items.push({d: (a[2] + b[2]) / 2, draw: () => { c.beginPath(); c.moveTo(a[0], a[1]); c.lineTo(b[0], b[1]); c.strokeStyle = rgb(COL.ink, 0.15 + 0.8 * hopA); c.lineWidth = 1 + 3 * hopA; c.stroke(); }}); }
  items.sort((a, b) => b.d - a.d); items.forEach(it => it.draw());
  $('qtout').textContent = 'τ = ' + s.t.toFixed(2);
  $('kv3').innerHTML = `<span>time τ</span><b>${s.t.toFixed(2)}</b><span>coupling ε = e^{−2τ}/(ħZ)²</span><b>${s.e.toExponential(2)}</b><span>Z = zLog, rate ħZ(n+1)/2L</span><b>${qrun.Z.toFixed(4)}, ${qrun.rate.toFixed(4)}</b>` +
    `<span>chance of the lowest level</span><b>${s.p0.toFixed(4)}</b><span>heat ⟨H⟩ − λ₀</span><b>${s.heat.toFixed(3)}</b><span>gap λ₁ − λ₀ (uncoupled: ${qrun.free[1].toFixed(2)})</span><b>${s.gap.toFixed(2)}</b>` +
    `<span>first law, worst relative miss</span><b>${qrun.firstlaw.toExponential(1)}</b><span>waves orthonormal to</span><b>${QD.gram_off.toExponential(1)}</b>`;
}
function plot(id, series, yFn, opts) {
  const sv = $(id), NSv = 'http://www.w3.org/2000/svg', S = qrun.snaps; sv.innerHTML = '';
  const X0 = 44, X1 = opts.right || 400, Y0 = 170, Y1 = 12, t0 = S[0].t, t1 = S[S.length - 1].t;
  let lo = Infinity, hi = -Infinity; series.forEach(se => se.y.forEach(y => { lo = Math.min(lo, y); hi = Math.max(hi, y); })); if (opts.lo !== undefined) lo = opts.lo; if (opts.hi !== undefined) hi = Math.max(hi, opts.hi); if (hi - lo < 1e-9) hi = lo + 1;
  const X = t => X0 + (X1 - X0) * (t - t0) / (t1 - t0), Y = y => Y0 - (Y0 - Y1) * (y - lo) / (hi - lo);
  const mk = (tg, a, tx) => { const e = document.createElementNS(NSv, tg); for (const k in a) e.setAttribute(k, a[k]); if (tx !== undefined) e.textContent = tx; sv.appendChild(e); return e; };
  [lo, (lo + hi) / 2, hi].forEach(y => { mk('line', {x1: X0, x2: X1, y1: Y(y), y2: Y(y), stroke: 'var(--grid)'}); mk('text', {x: X0 - 5, y: Y(y) + 4, fill: 'var(--muted)', 'font-size': 10, 'text-anchor': 'end'}, opts.fmt ? opts.fmt(y) : y.toFixed(2)); });
  [-2, -1, 0, 1, 2].forEach(t => mk('text', {x: X(t), y: Y0 + 15, fill: 'var(--muted)', 'font-size': 10, 'text-anchor': 'middle'}, t));
  mk('text', {x: X1, y: Y0 + 28, fill: 'var(--muted)', 'font-size': 10, 'text-anchor': 'end'}, 'τ →');
  series.forEach(se => { let d = ''; se.y.forEach((y, k) => d += (k ? 'L' : 'M') + X(S[k].t).toFixed(1) + ' ' + Y(y).toFixed(1)); mk('path', {d, stroke: se.col, 'stroke-width': se.w || 2, fill: 'none', 'stroke-dasharray': se.dash || ''}); });
  if (opts.ticks) opts.ticks.forEach(y => { if (y <= hi) { mk('line', {x1: X1 + 2, x2: X1 + 10, y1: Y(y), y2: Y(y), stroke: 'var(--muted)', 'stroke-width': 1.5}); } });
  const s = snapAt(qi); mk('line', {x1: X(s.t), x2: X(s.t), y1: Y1, y2: Y0, stroke: 'var(--muted)', 'stroke-width': 1.5, 'stroke-dasharray': '6 4'});
}
function drawQPlots() {
  const S = qrun.snaps;
  plot('qp', [{y: S.map(s => s.p[0]), col: 'var(--s1)'}], null, {fmt: y => y.toFixed(3)});
  plot('qheat', [{y: S.map(s => s.heat), col: 'var(--s2)'}, {y: qrun.work.map(w => w + S[0].heat), col: 'var(--ink)', dash: '6 4', w: 1.5}], null, {fmt: y => y.toFixed(2)});
  const levs = []; for (let k = 1; k < 8; k++) levs.push({y: S.map(s => s.lev[k]), col: 'var(--s1)', w: 1.5});
  plot('qlev', levs, null, {lo: 0, right: 390, ticks: qrun.free.slice(1), fmt: y => y.toFixed(0)});
}
['qN', 'qh', 'qs'].forEach(id => $(id).addEventListener('change', () => { pickRun(); drawQPlots(); }));
$('qt').addEventListener('input', () => { qi = +$('qt').value / 1000 * (qrun.snaps.length - 1); drawQPlots(); });
$('pause3').onclick = () => { run3 = !run3; $('pause3').textContent = run3 ? 'pause' : 'play'; };
pickRun(); drawQPlots();

/* ---------- statements ---------- */
(function () {
  const STD = ['propext', 'Classical.choice', 'Quot.sound'];
  const rows = ['<tr><th>statement</th><th>what it says</th><th>status</th></tr>'];
  D.thms.forEach(t => rows.push(`<tr><td><code>${esc(t.n)}</code></td><td>${code(t.d)}</td><td>${t.ax && t.ax.every(a => STD.includes(a)) ? '<span class="ok">✓ standard axioms</span>' : '<span class="bad">' + esc((t.ax || ['no axiom line']).join(', ')) + '</span>'}</td></tr>`));
  $('sttab').innerHTML = rows.join(''); $('stnote').textContent = `${D.thms.length} theorems named on this page, each read from #print axioms.`;
})();

/* ---------- the loop ---------- */
gowdyInit(+$('nn').value);
$('nn').addEventListener('input', () => gowdyInit(+$('nn').value));
$('restart').onclick = () => gowdyInit(+$('nn').value);
$('pause1').onclick = () => { run1 = !run1; $('pause1').textContent = run1 ? 'pause' : 'play'; };
$('pause2').onclick = () => { run2 = !run2; $('pause2').textContent = run2 ? 'pause' : 'play'; };
let last = performance.now(), frame = 0;
function loop(now) {
  const dt = Math.min(0.05, (now - last) / 1000); last = now; frame++;
  if (run1) { t1 += dt * 0.12 * +$('sp1').value; for (let k = 0; k < 4; k++) geoStep(ball, dt * 0.25 * +$('sp1').value + 1e-4); ball.trail.push([ball.x, ball.y, 1.0 * height(+$('w1mode').value, ball.x, ball.y, t1)]); if (ball.trail.length > 600) ball.trail.shift(); }
  if (run2) for (let k = 0; k < 4; k++) gowdyStep(0.005);
  if (run3) { qi += dt * 12 * +$('qsp').value; if (qi > qrun.snaps.length - 1) qi = 0; $('qt').value = Math.round(qi / (qrun.snaps.length - 1) * 1000); }
  drawRoot1(); drawRoot2(); drawQuantum(); if (frame % 3 === 0) { drawSplit(); drawHeat(); }
  if (frame % 6 === 0) drawQPlots();
  requestAnimationFrame(loop);
}
requestAnimationFrame(loop);

/* ---------- the universe that crosses the walls (Examples.lean: wavyPt, wavy_crosses, wavy_followed) ---------- */
(() => { const el = id => document.getElementById(id), W = 430, H = 430, lo = -5.2, hi = 7.3, X = x => 34 + (W - 50) * x / .5, Y = u => H - 30 - (H - 46) * (u - lo) / (hi - lo), cols = ['var(--s1)', 'var(--s2)', 'var(--s3)'];
  const mode = t => { let s = 0; const n = 400; for (let k = 0; k < n; k++) s += Math.cos(Math.exp(-t) * Math.sin(2 * Math.PI * (k + .5) / n)); return s * 2 * Math.PI / n; };
  const flips = [([x, y]) => [-x, y], ([x, y]) => [1 - x, y], ([x, y]) => { const r = x * x + y * y; return [x / r, y / r]; }];
  const fold = (x, y) => { let n = 0; for (let k = 0; k < 400; k++){ if (x < -1e-12){ [x, y] = flips[0]([x, y]); n++; } else if (x > .5 + 1e-12){ [x, y] = flips[1]([x, y]); n++; } else if (x * x + y * y < 1 - 1e-12){ [x, y] = flips[2]([x, y]); n++; } else break; } return [x, y, n]; };
  // the walls inside the strip 0 ≤ x ≤ ½: a point is on one where the number of folds changes along a row
  const walls = (() => { let d = ''; const rows = 330, colsN = 260, g = []; for (let j = 0; j <= rows; j++){ const u = lo + (hi - lo) * j / rows, r = []; for (let i = 0; i <= colsN; i++) r.push(fold(.5 * i / colsN * .9999 + .00002, Math.exp(u))[2]); g.push(r); }
    for (let j = 0; j < rows; j++) for (let i = 0; i < colsN; i++) if (g[j][i] !== g[j][i + 1] || g[j][i] !== g[j + 1][i]) d += `M${X(.5 * (i + .5) / colsN).toFixed(1)} ${Y(lo + (hi - lo) * (j + .5) / rows).toFixed(1)}h1.2`; return `<path d="${d}" stroke="var(--muted)" stroke-width="1.2" opacity=".55"/>`; })();
  const frame = `<rect x="${X(0)}" y="${Y(hi)}" width="${X(.5) - X(0)}" height="${Y(lo) - Y(hi)}" fill="none" stroke="var(--line)"/>` + [[0, '0'], [.25, '¼'], [.5, '½']].map(([x, l]) => `<text x="${X(x)}" y="${H - 10}" text-anchor="middle" font-size="13" fill="var(--muted)">${l}</text>`).join('') + [-4, 0, 4].map(u => `<text x="${X(0) - 7}" y="${Y(u) + 4}" text-anchor="end" font-size="12" fill="var(--muted)">${u}</text>`).join('') + `<text x="${X(0) + 6}" y="${Y(hi) + 16}" font-size="12" fill="var(--muted)">log y</text>`;
  const one = (() => { let d = ''; for (let i = 0; i <= 80; i++){ const x = .5 * i / 80; d += (i ? 'L' : 'M') + X(x).toFixed(1) + ' ' + Y(.5 * Math.log(1 - x * x)).toFixed(1); } return `<path d="${d}V${Y(hi)}H${X(0)}Z" fill="var(--soft,rgba(128,140,180,.14))" stroke="var(--ink)" stroke-width="1.6"/>`; })();
  const draw = () => { const t = +el('wavyt').value, m = mode(t), N = 900, runs = []; let cur = null; for (let i = 0; i <= N; i++){ const u = t - m * Math.cos(Math.PI * i / N), y = Math.exp(u), f = fold(.25, y); if (!cur || cur.n !== f[2]){ if (cur) cur.p.push([.25, u, f[0], Math.log(f[1])]); cur = {n: f[2], p: []}; runs.push(cur); } cur.p.push([.25, u, f[0], Math.log(f[1])]); }
    const line = (a, b) => runs.map((r, k) => `<polyline points="${r.p.map(q => X(q[a]).toFixed(1) + ',' + Y(q[b]).toFixed(1)).join(' ')}" fill="none" stroke="${cols[k % 3]}" stroke-width="4" stroke-linecap="round"/>`).join(''), dot = (x, u, l, dx) => `<circle cx="${X(x)}" cy="${Y(u)}" r="6" fill="var(--ink)"/><text x="${X(x) + dx}" y="${Y(u) + 5}" font-size="13" fill="var(--ink)" text-anchor="${dx < 0 ? 'end' : 'start'}">${l}</text>`, a = fold(.25, Math.exp(t - m)), b = fold(.25, Math.exp(t + m));
    el('wavy1').innerHTML = one + walls + frame + line(0, 1) + dot(.25, t - m, 'θ = 0', 11) + dot(.25, t + m, 'θ = π', 11);
    el('wavy2').innerHTML = one + frame + line(2, 3) + dot(a[0], Math.log(a[1]), 'θ = 0', a[0] > .3 ? -11 : 11) + dot(b[0], Math.log(b[1]), 'θ = π', b[0] > .3 ? -11 : 11);
    el('wavyo').textContent = `τ = ${t.toFixed(2)}: ${runs.length - 1} walls between θ = 0 and θ = π`; };
  el('wavyt').addEventListener('input', draw); draw(); })();
</script>
</body>
</html>
"""

if __name__ == '__main__':
    main()
