#!/usr/bin/env python3
"""scripts/kerrbenchview.py — write dag/viewer/kerrbench.html, the workbench of dag/viewer/kerr.html (until 30 December 2026 it was that page; the story is now
scripts/kerrview.py, and every instrument is kept here as it was): the Kerr Γ-factor of RH.Thesis.Kerr and the kerr_235 receipt.

The page draws, in the browser (float64), Γ(¼ + it/2) through its sealed polar form: its phase θ(t), its phase velocity
θ′ = k/2 (the Weil form's archimedean kernel), the turn e^{iθ(t)} that takes ζ(½ + it) to Hardy's real Z(t), and θ(T)/π + 1
against the zeros of ζ found on the line (sign changes of Z(t), ζ by Euler–Maclaurin). Those are pictures of the definitions, not receipts and not statuses. The all-or-nothing
table is read from the kerr_235 receipt's data file. Every status shown comes from dag/routes.jsonl.
No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

NAMED = [
    'RH.Thesis.Kerr.gammaFactor_polar', 'RH.Thesis.Kerr.rsTheta_hasDerivAt', 'RH.Counting.B.theta_eq_rsTheta_add_int',
    'RH.Stitch.TransferStep.widen_core', 'RH.Counting.C.hardy_real', 'RH.Counting.C.zeta_critical_polar',
    'RH.Counting.C.zeta_critical_zero_iff_hardyZ', 'RH.Counting.C.Zr_eq_amp_mul_hardyZ', 'RH.Hardy.hardy_zeta',
    'RH.BerryKeating.Plancherel.throat_spectral_gamma', 'RH.Thesis.Throat.throatN', 'RH.Thesis.Throat.throatN_pair', 'RH.Thesis.Throat.throatN_posDef',
    'RH.Thesis.Throat.throat', 'RH.FoldOrbits.rungDefinite_iff_completed', 'RH.Counting.A.throat_eq_thermal',
    'Thermo47.D3_min_eq_cuboct', 'Thermo47.cuboct_kissing', 'Thermo47.theta_D3_2', 'Thermo47.theta_D3_4', 'Thermo47.theta_D3_6',
    'Thermo47.theta_D3_8', 'RH.FoldOrbits.re_rungRefl', 'RH.BerryKeating.Plancherel.throat_spectral_gammaR',
]
# the throat tower (Tom 2026-12-29, "that great in the vierwer please"): whole-file modules not yet in routes.jsonl, each checked to be declared
JT = 'Vendor/Whole/Dec29/JacobiThroat/'
WHOLE = {**{'RH.JacobiThroat.' + t: JT + 'ThroatN.lean' for t in ['jacobiR', 'towerR', 'FR', 'cR_sq_le', 'norm_evolutionR_sub_le', 'jacobi_throatR',
                                                              'throat_integers', 'throat_gaussian', 'throat_hurwitz', 'throat_octavian']},
         'RH.JacobiThroat.jacobi_throat_gamma': JT + 'Spectral.lean', 'RH.JacobiThroat.jacobi_throat': JT + 'JacobiThroat.lean',
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/ThroatNodes.lean' for t in ['iteratedDeriv_throat', 'cut_tower_gauss', 'throat_point', 'throat_flips']},
         'RH.KerrPhase.rung_phase_gaussian_state': 'Vendor/Whole/Dec29/KerrPhase/GaussianPhase.lean',
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/GaussianMoments.lean' for t in ['norm_Gamma_half_sq', 'gaussian_moments', 'gaussian_cut_gauss']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/HigherMoments.lean' for t in ['integral_sech_conv', 'hurwitz_moments', 'octavian_moments', 'hurwitz_cut_gauss', 'octavian_cut_gauss']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/IntegerMoments.lean' for t in ['integrable_pow_g1', 'integers_moments', 'integers_cut_gauss']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/LadderMoments.lean' for t in ['gN_add_four', 'deriv_deriv_thrN', 'ladder_step', 'ladder_moments', 'lattice_rungs_gauss']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/PlancherelN.lean' for t in ['mellin_fN', 'autocorr_rN', 'throatN_spectral_exp']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/AllRankMoments.lean' for t in ['allrank_moments', 'allrank_cut_gauss', 'rank_three_moments']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/ThroatGap.lean' for t in ['throat_decay', 'Gc_holo', 'Gc_pole', 'gap_eq_strip', 'throat_strip_fixed']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/ThroatLadder.lean' for t in ['Gc_pole_ladder', 'Gc_residue', 'Gc_holo_band', 'stripOf_iff', 'throat_strip_iff', 'connected_strip_iff', 'throat_ladder']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/ThroatResidues.lean' for t in ['Gc_residue_neg', 'throat_levels', 'level_weight_sign', 'residue_weight', 'throat_residue_sum', 'fourier_eq_residue_sum']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/LatticeLevels.lean' for t in ['lattice_throat_poisson', 'lattice_throat_shells', 'zero_shell_is_integral', 'lattice_throat_levels', 'e8_lattice_levels', 'golay_lattice_levels']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/LeechThroat.lean' for t in ['leech_throat_poisson', 'leech_shells', 'leech_throat_shells', 'leech_throat_levels', 'code_minus_leech', 'golay_minus_leech']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/LeechMinimal.lean' for t in ['discriminant_imag', 'deltaR_pos', 'code_minus_leech_real', 'leech_throat_lt_code', 'golay_minus_leech_real']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/LatticeThroat24.lean' for t in ['lat_throat_hasSum', 'lat_minus_leech', 'leech_throat_le', 'lat_throat_eq_leech_iff', 'lat_throat_minimal_iff_rootless']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/ConwayLeech.lean' for t in ['conway_leech', 'lat_throat_minimal_iff_leech', 'throat_minimal_iff_optimal', 'niemeier_throat_class23']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/SiegelWeilThroat.lean' for t in ['siegel_weil_theta', 'mass_throat_eisenstein', 'mass_minus_leech', 'leech_lt_mass', 'siegel_weil_throat']},
         **{'RH.ThroatNodes.' + t: 'Vendor/Whole/Dec29/ThroatNodes/GaloisThroat.lean' for t in ['lat_throat_shells', 'shell_tau', 'shell_frobenius', 'shell_deligne', 'galois_throat']},
         **{'RH.GLnGalois.' + t: 'Vendor/Whole/Dec29/GLnGalois/' + f for t, f in [('isEigenform_delta', 'Delta.lean'), ('deligneDelta_of_gln', 'Representation.lean'), ('deligneBound_of_gln', 'Bound.lean')]}}
REC = 'compute/receipts/2026-10-31_kerr_235'


def primes_below(x):
    return [p for p in range(2, int(x) + 1) if p < x and all(p % q for q in range(2, int(p ** 0.5) + 1))]


SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')
SUP = str.maketrans('0123456789', '⁰¹²³⁴⁵⁶⁷⁸⁹')


def niemeier_table():
    """The 24 classes of RH.Rank24Ladder.niemeier, read from the Lean file: name, Coxeter number h, roots 24h (niemeier_roots)."""
    with open(P('Vendor', 'Whole', 'Dec14', 'Rank24Ladder', 'Rank24Ladder.lean'), encoding='utf-8') as f:
        src = f.read()
    body = src.split('def niemeier : List NiemeierClass :=', 1)[1].split('theorem niemeier_length', 1)[0]
    cox = lambda t, n: {'A': n + 1, 'D': 2 * n - 2, 'E6': 12, 'E7': 18, 'E8': 30}[t] if t in 'AD' else {'E6': 12, 'E7': 18, 'E8': 30}[t]
    out = []
    for m in re.finditer(r'⟨\[([^\]]*)\],\s*\d+⟩|⟨List\.replicate (\d+) \((A|D) (\d+)\),\s*\d+⟩|a1Class|leechClass', body):
        if m.group(0) == 'leechClass':
            comps = []
        elif m.group(0) == 'a1Class':
            comps = [('A', 1)] * 24
        elif m.group(2):
            comps = [(m.group(3), int(m.group(4)))] * int(m.group(2))
        else:
            comps = [(c[0], int(c[1])) if c[0] else (c[2], 0) for c in re.findall(r'(A|D) (\d+)|(E6|E7|E8)', m.group(1))]
        hs = {cox(t, n) for t, n in comps}
        assert len(hs) <= 1, comps
        h = hs.pop() if hs else 0
        if not comps:
            name = 'Leech'
        else:
            name, i = '', 0
            while i < len(comps):
                j = i
                while j < len(comps) and comps[j] == comps[i]:
                    j += 1
                t, n = comps[i]
                name += (t + str(n).translate(SUB) if t in 'AD' else 'E' + t[1].translate(SUB)) + (str(j - i).translate(SUP) if j - i > 1 else '')
                i = j
        out.append({'name': name, 'h': h, 'roots': 24 * h})
    assert len(out) == 24 and out[-1]['name'] == 'Leech' and out[-2]['roots'] == 48, out
    return out


def main():
    with open(P('dag', 'routes.jsonl'), encoding='utf-8') as f:
        R = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    nodes = {n: (None if n not in R else {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'],
                                          'ro': R[n]['reaches_open']}) for n in NAMED}
    missing = [n for n in NAMED if nodes[n] is None]
    for n, fp in WHOLE.items():
        with open(P(fp), encoding='utf-8') as f:
            assert re.search(r'^(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+' + re.escape(n.rsplit('.', 1)[1]) + r'\b', f.read(), re.M), (n, fp)
    with open(P(REC, 'data', 'kerr_235.json'), encoding='utf-8') as f:
        K = json.load(f)
    with open(P(REC, 'RESULTS.md'), encoding='utf-8') as f:
        m = re.match(r'VERDICT:\s*([A-Z]+)', f.readline())
    verdict = m.group(1) if m else None
    A = [{'x': r['x'], 'l': r['lambda_free']} for r in K['A']]
    B = [{'x': r['x'], 'P': r['P'], 'l': r['lambda_free']} for r in K['B']]
    xs = [a['x'] for a in A]
    # the receipt's own layout: every B level is an A level, and each B row ends at the largest prime below x (ζ's comb)
    for x in sorted({b['x'] for b in B}):
        assert any(abs(x - a) < 1e-9 for a in xs), x
        assert max(b['P'] for b in B if abs(b['x'] - x) < 1e-9) == primes_below(x)[-1], x
    for a in A:
        if not any(abs(b['x'] - a['x']) < 1e-9 for b in B):
            assert set(primes_below(a['x'])) <= {2, 3, 5}, a['x']
    blob = json.dumps({'nodes': nodes, 'A': A, 'B': B, 'verdict': verdict, 'rec': REC, 'whole': WHOLE, 'niemeier': niemeier_table()},
                      ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'kerrbench.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    print(f'kerrbenchview: {len(NAMED) - len(missing)} named statements found, missing: {missing or "none"}; '
          f'kerr_235 verdict {verdict}, {len(A)} levels, {len(B)} transfer cells; '
          f'wrote dag/viewer/kerrbench.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>The throat’s workbench</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --zero:#e87ba4; --zero-ink:#b0406b; --arch:#2a78d6; --band:rgba(98,102,110,.10);
  --div-neg:#e34948; --div-mid:#f0efec; --div-pos:#2a78d6;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
  --serif:"Iowan Old Style","Palatino Linotype",Palatino,"Book Antiqua",Georgia,serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --zero:#d55181; --zero-ink:#ee8db0; --arch:#3987e5; --band:rgba(154,160,168,.12);
    --div-neg:#e66767; --div-mid:#383835; --div-pos:#3987e5;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --zero:#d55181; --zero-ink:#ee8db0; --arch:#3987e5; --band:rgba(154,160,168,.12);
  --div-neg:#e66767; --div-mid:#383835; --div-pos:#3987e5;
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.55 var(--sans)}
a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:5px 12px;
  display:flex;flex-wrap:nowrap;gap:10px;align-items:center}
header h1{font-size:14px;margin:0;font-weight:650;white-space:nowrap}
header nav{display:flex;gap:2px}
header nav.sec{flex:1;min-width:0;overflow-x:auto;white-space:nowrap;scrollbar-width:thin;
  -webkit-mask-image:linear-gradient(90deg,#000 94%,transparent);mask-image:linear-gradient(90deg,#000 94%,transparent)}
header nav a{padding:3px 8px;border-radius:6px;color:var(--ink);font-size:13px;white-space:nowrap}
header nav a:hover{background:var(--soft);text-decoration:none}
header details{position:relative;flex:none}
header summary{list-style:none;cursor:pointer;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;white-space:nowrap}
header summary::-webkit-details-marker{display:none}
header details nav{position:absolute;right:0;top:calc(100% + 6px);flex-direction:column;background:var(--panel);border:1px solid var(--line);
  border-radius:10px;padding:6px;box-shadow:0 6px 24px rgba(0,0,0,.16);min-width:200px}
@media (max-width:600px){header h1{display:none}}
html{scroll-padding-top:calc(var(--hdr,38px) + 10px)}
.spacer{flex:1}
main{max-width:1180px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 44px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
.lede{color:var(--muted);margin:0 0 14px;max-width:860px}
.mono,code{font-family:var(--mono);font-size:12.5px}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-rests{color:var(--open);border-color:var(--open)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-missing{color:var(--muted);border-color:var(--muted)}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart svg{display:block;width:100%;overflow:visible}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.grid-sp{display:grid;grid-template-columns:minmax(0,1.35fr) minmax(0,1fr);gap:14px;align-items:start}
@media (max-width:860px){.grid2,.grid-sp{grid-template-columns:1fr}}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax line{stroke:var(--grid);stroke-width:1}
.zero{stroke:var(--muted);stroke-width:1}
.lbl{fill:var(--ink);font-size:11.5px;font-family:var(--sans)}
.lbl.muted{fill:var(--muted)}
.controls{display:flex;flex-wrap:wrap;gap:12px 28px;align-items:center;margin:0 0 12px}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:240px;flex:1}
.ctl label{font-size:13px;color:var(--muted)}
.ctl label b{color:var(--ink);font-variant-numeric:tabular-nums;font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.stats{display:grid;grid-template-columns:1fr 1fr;gap:10px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:0}
.stat b{display:block;font-size:19px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px}
.stat.wide{grid-column:1 / -1}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;color:var(--muted);font-size:13px;margin:8px 0 0;align-items:center}
.sw{display:inline-block;width:18px;height:3px;border-radius:2px;vertical-align:3px;margin-right:6px}
.dot{display:inline-block;width:9px;height:9px;border-radius:50%;vertical-align:0;margin-right:6px;box-shadow:0 0 0 1.5px var(--panel)}
.chip{display:inline-block;width:14px;height:14px;border-radius:3px;vertical-align:-2px;margin-right:6px}
.ramp{display:inline-block;width:110px;height:10px;border-radius:3px;vertical-align:-1px;margin:0 6px}
.facts div{margin:5px 0;font-size:14px}
.facts ul{margin:4px 0 0;padding-left:20px} .facts li{margin:4px 0}
table.data{border-collapse:collapse;font-size:12px;font-family:var(--mono);margin-top:8px}
table.data th,table.data td{border:1px solid var(--line);padding:2px 6px;text-align:right;white-space:nowrap}
table.data th{color:var(--muted);font-weight:600}
details summary{cursor:pointer;color:var(--muted);font-size:13px;margin-top:8px}
.tw{overflow-x:auto}
.btn{font:inherit;font-size:13px;padding:6px 16px;border:1px solid var(--line);border-radius:8px;background:var(--panel);color:var(--ink);cursor:pointer}
.btn:hover{background:var(--soft)}
.seg{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden;vertical-align:middle}
.seg button{font:inherit;font-size:13px;padding:6px 12px;border:0;background:var(--panel);color:var(--ink);cursor:pointer}
.seg button+button{border-left:1px solid var(--line)}
.seg button.on{background:var(--ink);color:var(--panel)}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:360px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>The throat’s workbench</h1>
  <nav class="sec"><a href="#spiral-s">Spiral</a><a href="#zeta-s">Into ζ</a><a href="#arrows-s">Arrows</a><a href="#dimk-s">Dimensions</a><a href="#t3-s">Throat 3D</a><a href="#tw-s">Throat tower</a><a href="#rk-s">Every rank</a><a href="#lk-s">Leech</a><a href="#gl-s">Galois</a><a href="#fcc-s">Kerr in fcc</a><a href="#phase-s">Phase and zeros</a><a href="#all-s">All or nothing</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a><a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="flow.html">Flow</a><a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="graph.html#/live">Statement graph →</a></nav></details>
</header>
<main>
  <p class="note" style="margin-top:0">The story that goes with these instruments is <a href="kerr.html">The throat</a>. They are kept here as they were built, from November to 29 December 2026.</p>

<section id="spiral-s">
  <h2>The Kerr factor turns backward, then forward</h2>
  <p class="lede">The repository's Kerr object is Γ(¼ + it/2), the archimedean factor of ζ on the critical line (s/2 = ¼ + it/2
  at s = ½ + it). Its size is the throat |Γ(¼ + it/2)|² and its phase is the Riemann–Siegel θ(t). Three sealed statements hold it
  together; the spiral below is the first two drawn.</p>
  <div class="card facts" id="kfacts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="ts">draw t from 0 to T = <b id="tv"></b></label><input id="ts" type="range" min="8" max="170" step="0.5" value="50"></div>
  </div></div>
  <div class="grid-sp">
    <div class="chart"><h4>√throat · e<sup>iθ(t)</sup>, the factor turned by e<sup>−i(t/2) log π</sup></h4>
      <div class="cap">log-polar: the angle is θ(t); the distance from the centre is ln|Γ(¼)| − ln|Γ(¼ + it/2)|, how far the factor has shrunk (about πt/4). Rings mark t.</div>
      <div id="c-spiral"></div>
      <div class="legend"><span><span class="sw" style="background:var(--div-neg)"></span>backward (retrograde): k &lt; 0, θ falls</span>
        <span><span class="sw" style="background:var(--arch)"></span>forward (prograde): k &gt; 0, θ rises</span>
        <span><span class="dot" style="background:var(--zero)"></span>zeros of ζ on the line, at their heights, labelled θ(γ)/π (up to 16 zeros; hover for more)</span>
        <span><span class="dot" style="background:var(--panel);box-shadow:0 0 0 1.5px var(--ink)"></span>θ a multiple of π (Gram points), on the horizontal dotted axis (right: 0, ±2π, …; left: ±π, ±3π, …)</span>
        <span>vertical dotted axis: θ = π/2 + nπ, half way between Gram points</span>
        <span><span class="chip" style="width:10px;height:10px;background:var(--ink);border-radius:2px"></span>p: here θ′ = log p, the spiral turns as fast as the arrow of the prime p</span></div>
    </div>
    <div>
      <div class="stats" id="sp-stats"></div>
      <p class="note" id="sp-note"></p>
    </div>
  </div>
</section>

<section id="zeta-s">
  <h2>Turning the Kerr factor into ζ</h2>
  <p class="lede">On the critical line ζ(½ + it) is a curve in the complex plane, and it passes through 0 at every zero. Multiply it
  by the Kerr phase e<sup>iθ(t)</sup>, the angle of the spiral above, and every point of the curve lands on the real axis: the result
  is Hardy's real function Z(t). Slide the turn from u = 0 (ζ itself) to u = 1 (Z). The colour is the sign of Z(t), so each loop of ζ
  between two zeros folds onto one half of the real axis.</p>
  <div class="card facts" id="zfacts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="us">multiply ζ(½ + it) by e<sup>iuθ(t)</sup>: u = <b id="uv"></b></label><input id="us" type="range" min="0" max="1" step="0.01" value="0"></div>
    <button class="btn" id="play" type="button">Turn ζ into Z</button>
  </div><p class="note" style="margin:6px 0 0">t runs from 0 to T, the T set in the spiral section.</p></div>
  <div class="grid-sp">
    <div class="chart"><h4>e<sup>iuθ(t)</sup> · ζ(½ + it) in the complex plane</h4><div class="cap" id="turn-cap"></div><div id="c-turn"></div>
      <div class="legend"><span><span class="sw" style="background:var(--div-pos)"></span>Z(t) &gt; 0</span><span><span class="sw" style="background:var(--div-neg)"></span>Z(t) &lt; 0</span>
        <span><span class="dot" style="background:var(--panel);box-shadow:0 0 0 1.5px var(--ink)"></span>0: the curve passes here at every zero</span></div></div>
    <div><div class="stats" id="zt-stats"></div><p class="note" id="zt-note"></p></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>Z(t) against θ(t)/π: where the zeros show up in the Kerr phase</h4><div class="cap" id="zp-cap"></div><div id="c-zp"></div>
    <div class="legend"><span><span class="sw" style="background:var(--div-pos)"></span>Z(t) &gt; 0</span><span><span class="sw" style="background:var(--div-neg)"></span>Z(t) &lt; 0</span>
      <span><span class="dot" style="background:var(--zero)"></span>a zero, labelled with θ(γ)/π</span><span>vertical lines at whole numbers: Gram points gₙ, θ = nπ</span></div></div>
  <p class="note" id="zp-note"></p>
</section>

<section id="arrows-s">
  <h2>The integers as arrows, the Kerr phase as the turn</h2>
  <p class="lede">Euler–Maclaurin writes ζ(½ + it) as the sum of the terms n<sup>−½−it</sup> for n &lt; N plus one correction. Turned by the
  Kerr phase, term n is an arrow of length n<sup>−½</sup> pointing at the angle θ(t) − t log n; the first arrow, n = 1, is the Kerr
  phase itself. Laid head to tail the arrows end on the real axis, at Z(t), and the chain closes at 0 exactly when t is a zero. The
  primes are labelled. Arrow n turns at the rate θ′(t) − log n, so it stands still where θ′ = log n, at t ≈ 2πn²: the arrows of
  n &gt; √(t/2π) turn backward, the ones below turn forward, and the slow ones between make the big loops.</p>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="as">t = <b id="av"></b></label><input id="as" type="range" min="0" max="170" step="0.01" value="14.1347"></div>
    <button class="btn" id="aplay" type="button">Play</button><button class="btn" id="anext" type="button">Next zero</button>
    <div><span style="font-size:13px;color:var(--muted);margin-right:8px">colour by</span><span class="seg" id="amode"><button type="button" data-m="prime" class="on">primes</button><button type="button" data-m="spin">spin</button></span></div>
  </div></div>
  <div class="grid-sp">
    <div class="chart"><h4>e<sup>iθ(t)</sup> · n<sup>−½−it</sup>, head to tail</h4><div class="cap" id="ar-cap"></div><div id="c-arrows"></div>
      <div class="legend" id="ar-legend"></div></div>
    <div><div class="stats" id="ar-stats"></div><p class="note" id="ar-note"></p></div>
  </div>
</section>

<section id="phase-s">
  <h2>The phase counts the zeros</h2>
  <p class="lede">The phase velocity θ′ is half the archimedean kernel k, the same k that weighs ĝ² in the Weil form; it is
  negative below t ≈ 6.29, which is the backward stretch of the spiral. The phase divided by π, plus one, is the smooth count of
  the zeros up to height T: N(T) = θ(T)/π + 1 + S(T) with S small. Each half turn of the spiral is one Gram interval, and the
  zeros fall one to an interval most of the time.</p>
  <div class="grid2">
    <div class="chart"><h4>Phase velocity θ′(t) = k(t)/2</h4><div class="cap">k(τ) = Re ψ(¼ + iτ/2) − log π, the archimedean kernel of the Weil form</div><div id="c-vel"></div></div>
    <div class="chart"><h4>Principal and continuous phase</h4><div class="cap">rsTheta uses the principal arg Γ and jumps by 2π; the counting θ is continuous</div><div id="c-ph"></div>
      <div class="legend"><span><span class="sw" style="background:var(--ink)"></span>θ, continuous (RH.Counting.B.theta)</span><span><span class="sw" style="background:var(--arch)"></span>rsTheta, principal arg</span></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>θ(T)/π + 1 against the zeros found on the line</h4><div class="cap" id="cnt-cap"></div><div id="c-cnt"></div>
    <div class="legend"><span><span class="sw" style="background:var(--zero)"></span>N₀(T), zeros found on the line</span><span><span class="sw" style="background:var(--arch)"></span>θ(T)/π + 1 (dashed)</span><span>| Gram points g<sub>n</sub>, θ(g<sub>n</sub>) = nπ</span></div></div>
  <p class="note" id="ph-note"></p>
</section>

<section id="dimk-s">
  <h2>The Kerr factor and its throat across dimensions, and the flip</h2>
  <p class="lede">The Kerr factor of dimension D is Γ(D/4 + it/2): D = 1 is Riemann's Γ(¼ + it/2) above, and in general it is the Γ-factor a rung-D spectrum carries on its
  corner line Re w = D/4. Its throat is |Γ(D/4 + it/2)|², the spectrum of the D-dimensional throat sech(x)<sup>D/2</sup>. The flip t ↦ −t, the functional equation's mirror on
  the line, sends the factor to its conjugate: same size, opposite phase. So the flip reverses the spiral's handedness and leaves the throat exactly where it is, while a change of
  dimension reshapes both. As D grows the backward stretch shrinks, and past D ≈ 14.5 it is gone: the factor turns forward from the start.</p>
  <div class="card facts" id="dk-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="dkd">dimension D = <b id="dkdv"></b></label><input id="dkd" type="range" min="1" max="32" step="0.05" value="1"></div>
    <div><span class="seg" id="dkseg"></span></div>
    <button class="btn" id="dkplay" type="button">Change dimension</button><button class="btn" id="dkflip" type="button">Flip t ↦ −t</button><button class="btn" id="dkloop" type="button">Keep flipping</button>
  </div></div>
  <div class="grid-sp">
    <div class="chart"><h4>π<sup>−it/2</sup>Γ(D/4 + it/2) in log-polar form, for −40 ≤ t ≤ 40</h4><div class="cap" id="dk-cap"></div><div id="c-dkspiral"></div>
      <div class="legend"><span><span class="sw" style="background:var(--arch)"></span>t ≥ 0, turning forward</span><span><span class="sw" style="background:var(--div-neg)"></span>its backward stretch, where k_D &lt; 0</span><span><span class="sw" style="background:var(--muted)"></span>t ≤ 0: the mirror image</span></div></div>
    <div><div class="stats" id="dk-stats"></div>
      <div class="chart" style="margin-top:14px"><h4>Where the backward stretch dies</h4><div class="cap">k_D(0) = ψ(D/4) − log π against D: negative means the factor starts by turning backward</div><div id="c-dkk0"></div></div></div>
  </div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4>The throat in t: |Γ(D/4 + it/2)|² / |Γ(D/4)|²</h4><div class="cap">log scale; dashed: D = 1. The flip leaves this curve fixed: it is even in t</div><div id="c-dkthroat"></div></div>
    <div class="chart"><h4>The throat in x: sech(x)<sup>D/2</sup></h4><div class="cap">the D-dimensional throat (throatN); dashed: D = 1, Riemann's √sech; the two pictures are a Fourier pair</div><div id="c-dkx"></div></div>
  </div>
  <p class="note" id="dk-note"></p>
</section>

<section id="t3-s">
  <h2>The throat in 3D</h2>
  <p class="lede">The throat is an overlap: the sealed <span class="mono">throatN</span> says that in D dimensions the dilation by a and the dilation by b
  overlap by sech(a − b)<sup>D/2</sup>, the same number for every pair the same distance apart. Turn the overlap upside down and spin it round the
  x-axis: the surface of radius r(x) = cosh(x)<sup>D/2</sup> is narrowest at x = 0, where the overlap with the undilated function is 1, and flares
  out as the overlap dies. At D = 2 it is exactly the catenoid r = cosh x. As D grows the waist stays at radius 1 and the mouths open faster.
  The flip x ↦ −x carries each ring through the waist to the other mouth and leaves every overlap where it was.</p>
  <div class="card facts" id="t3-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="t3d">dimension D = <b id="t3dv"></b></label><input id="t3d" type="range" min="1" max="16" step="0.05" value="2"></div>
    <div class="ctl"><label for="t3a">ring a = <b id="t3av"></b></label><input id="t3a" type="range" min="-1" max="1" step="0.01" value="-0.55"></div>
    <div class="ctl"><label for="t3b">ring b = <b id="t3bv"></b></label><input id="t3b" type="range" min="-1" max="1" step="0.01" value="0.3"></div>
    <div class="ctl"><label for="t3u">the flip x ↦ −x: <b id="t3uv"></b> of the way</label><input id="t3u" type="range" min="0" max="1" step="0.01" value="0"></div>
    <button class="btn" id="t3flip" type="button">Flip x ↦ −x</button><button class="btn" id="t3loop" type="button">Keep flipping</button><button class="btn" id="t3spin" type="button">Stop spinning</button>
  </div></div>
  <div class="grid-sp">
    <div class="chart"><h4>r(x) = cosh(x)<sup>D/2</sup> = 1 / throat, spun round the x-axis</h4><div class="cap">drag to turn; rings coloured by the overlap sech(x)<sup>D/2</sup> with the waist (red 1, blue small); the two marked rings are a and b, as fractions of the half-length shown</div>
      <div id="w-t3"><canvas id="c-t3" style="display:block;touch-action:none;cursor:grab"></canvas></div></div>
    <div><div class="stats" id="t3-stats"></div><p class="note" id="t3-note"></p></div>
  </div>
</section>

<section id="tw-s">
  <h2>The throat as a tower: the disc, the levels, the climb</h2>
  <p class="lede">The throat is also the end of a ladder. Put levels 0, 1, 2, … in a row and join level m − 1 to level m with weight
  b<sub>m</sub> = √(m(m − 1 + n/2)): that is the Jacobi tower of rank n, the boost of su(1,1) in its discrete series of index k = n/4. Start on the bottom level
  and run the tower for a time u. The state stays on one curve: it is the point z = i·tanh u of the unit disc, walking out along a geodesic, with weight
  c<sub>m</sub>² tanh<sup>2m</sup>u · sech<sup>n</sup>u on level m, c<sub>m</sub>² = (n/2)<sub>m</sub>/m!. What stays on the bottom level is sech(u)<sup>n/2</sup> = (1/√cosh u)<sup>n</sup>,
  the throat of the section above. Cut the ladder at level N and the cut tower follows the throat until the state's weight reaches the cut, then
  bounces back; the error is at most |u|(n + 1)2<sup>n</sup>(N + 1)<sup>n+1</sup>tanh(|u|)<sup>N+1</sup>, which goes to zero, so the towers converge to the throat.
  On the ladder of number systems, n = 1, 2, 4, 8 give b<sub>m</sub> = √(m(m − ½)), m, √(m(m + 1)), √(m(m + 3)): the integers, the Gaussian integers, the
  Hurwitz quaternions and the octavians, with throats 1/√cosh u, sech u, sech² u and sech⁴ u. Raise N and watch the cut tower hold the throat further out.</p>
  <div class="card facts" id="tw-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div><span class="seg" id="twseg"></span></div>
    <div class="ctl"><label for="twu">time u = <b id="twuv"></b></label><input id="twu" type="range" min="0" max="3" step="0.01" value="1.2"></div>
    <div class="ctl"><label for="twn">cut at level N = <b id="twnv"></b></label><input id="twn" type="range" min="2" max="40" step="1" value="8"></div>
    <button class="btn" id="twplay" type="button">Run the tower</button>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4>The state on the disc: z = i·tanh u</h4><div class="cap" id="tw-cap1"></div><div id="w-tw1"><canvas id="c-tw1" style="display:block"></canvas></div></div>
    <div class="chart"><h4>Its weight on each level</h4><div class="cap" id="tw-cap2"></div><div id="w-tw2"><canvas id="c-tw2" style="display:block"></canvas></div></div>
  </div>
  <div class="grid-sp" style="margin-top:14px">
    <div class="chart"><h4>What stays on the bottom level: the throat, and the tower cut at N</h4><div class="cap" id="tw-cap3"></div><div id="w-tw3"><canvas id="c-tw3" style="display:block"></canvas></div></div>
    <div><div class="stats" id="tw-stats"></div></div>
  </div>
  <p class="note" id="tw-note"></p>
</section>

<section id="rk-s">
  <h2>Every rank: the throat, its Gamma measure, and the tower's Gauss nodes</h2>
  <p class="lede">Pick a rank n. The throat of rank n is cosh(x)<sup>−n/2</sup>, the overlap of the n-dimensional Gaussian with its own dilation. It is the
  Fourier transform of one measure on the line: cN·|Γ(n/4 + it/2)|², with cN = 2<sup>n/2</sup>/(4πΓ(n/2)). That is the Kerr factor's Gamma measure at
  n/4, the real part of Γ's argument. The proof runs the tree's rank-1 Mellin–Plancherel argument on the half-line profile
  v<sup>(n−1)/2</sup>e<sup>−πv²</sup> of the n-dimensional Gaussian: the power v<sup>(n−1)/2</sup> shifts the Mellin variable by (n − 1)/2, and that moves the Gamma
  factor from Γ(¼ + it/2) to Γ(n/4 + it/2). The tower b<sub>m</sub> = √(m(m − 1 + n/2)) is that measure's three-term recurrence. Cut at N, its N + 1
  eigenvalues are distinct and its weights positive, and they are the measure's Gauss rule: they integrate every tʲ, j ≤ 2N + 1, exactly. Below, the
  stems are the eigenvalues, each drawn at its weight divided by its local spacing, so a Gauss rule shows as stems close to the curve; the two end stems, whose spacing is one-sided, stand above it. The
  table compares the moments three ways, and they agree. Ranks 1, 2, 4 and 8 are the integers, Gaussian integers, Hurwitz quaternions and octavians;
  the ladder does not stop there.</p>
  <div class="card facts" id="rk-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div><span class="seg" id="rkseg"></span></div>
    <div class="ctl"><label for="rkn">rank n = <b id="rknv"></b></label><input id="rkn" type="range" min="1" max="40" step="1" value="3"></div>
    <div class="ctl"><label for="rkN">cut at level N = <b id="rkNv"></b></label><input id="rkN" type="range" min="1" max="20" step="1" value="6"></div>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4>The measure cN·|Γ(n/4 + it/2)|² and the cut tower's eigenvalues</h4><div class="cap" id="rk-cap1"></div><div id="w-rk1"><canvas id="c-rk1" style="display:block"></canvas></div></div>
    <div class="chart"><h4>Its Fourier transform: the throat cosh(x)<sup>−n/2</sup>, and the Gauss rule</h4><div class="cap" id="rk-cap2"></div><div id="w-rk2"><canvas id="c-rk2" style="display:block"></canvas></div></div>
  </div>
  <div class="grid-sp" style="margin-top:14px">
    <div class="chart"><h4>The half-line profile v<sup>(n−1)/2</sup>e<sup>−πv²</sup>: the rank is its power</h4><div class="cap" id="rk-cap3"></div><div id="w-rk3"><canvas id="c-rk3" style="display:block"></canvas></div></div>
    <div><div class="stats" id="rk-stats"></div><div id="rk-table" style="margin-top:12px"></div></div>
  </div>
  <p class="note" id="rk-note"></p>
</section>

<section id="lk-s">
  <h2>The throat over the Leech lattice, and over the 24 lattices of its rank</h2>
  <p class="lede">Put the throat's integrand (U<sub>a</sub>ξ₂₄)(U<sub>b</sub>ξ₂₄) on the points of an even unimodular lattice L of ℝ<sup>24</sup> and add,
  instead of integrating it. By Poisson (the S law of the lattice's theta function, proved in the port) the sum is the integral throat
  cosh(a − b)<sup>−12</sup> times Θ<sub>L</sub> at the dual point i/s, with s = e<sup>2a</sup> + e<sup>2b</sup>. For the Leech lattice Θ = E₄³ − 720Δ, whose shells hold
  1, 0, 196560, 16773120, … vectors: the zero shell is the integral throat itself, and there is nothing at the first shell, because Leech has no roots.
  Every other lattice of rank 24 is Leech plus its number of roots times Δ, and Δ is positive on the imaginary axis, so each root raises the throat by
  the same amount and the Leech lattice is the minimum. Below, the 24 classes of the tree's table are placed by their root counts 24h; they lie on one
  line, whose foot is Leech. Move a and b to make the two Gaussians wide (both small) or narrow.</p>
  <div class="card facts" id="lk-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="lka">a = <b id="lkav"></b></label><input id="lka" type="range" min="-3" max="2" step="0.01" value="-0.4"></div>
    <div class="ctl"><label for="lkb">b = <b id="lkbv"></b></label><input id="lkb" type="range" min="-3" max="2" step="0.01" value="-0.8"></div>
    <div class="ctl"><label for="lkc">compare with</label> <select id="lkc"></select></div>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4>The throat over each of the 24 lattices, against its number of roots</h4><div class="cap" id="lk-cap1"></div><div id="w-lk1"><canvas id="c-lk1" style="display:block"></canvas></div></div>
    <div class="chart"><h4>Shell by shell: Leech and the lattice chosen</h4><div class="cap" id="lk-cap2"></div><div id="w-lk2"><canvas id="c-lk2" style="display:block"></canvas></div></div>
  </div>
  <div class="grid-sp" style="margin-top:14px">
    <div class="chart"><h4>From wide to narrow: how far each lattice throat is from the integral</h4><div class="cap" id="lk-cap3"></div><div id="w-lk3"><canvas id="c-lk3" style="display:block"></canvas></div></div>
    <div><div class="stats" id="lk-stats"></div><div id="lk-galois" style="margin-top:12px"></div></div>
  </div>
  <p class="note" id="lk-note"></p>
</section>

<section id="gl-s">
  <h2>The Galois side: what each root carries, prime by prime</h2>
  <p class="lede"><b>What the throat sees.</b> Over every even unimodular lattice of ℝ<sup>24</sup> the throat is the Leech throat plus r copies of one
  correction, r the number of roots (the section above). Shell by shell that correction is Ramanujan's numbers τ(m): the lattice's m-th shell holds
  r·τ(m) more vectors than Leech's, proved in the tree with no hypothesis. The τ(m) are the coefficients of Δ = q∏(1 − qⁿ)²⁴: 1, −24, 252, −1472, 4830, …</p>
  <p class="lede"><b>Why τ(p) is a trace.</b> The Galois group of ℚ̄ over ℚ is the group of all symmetries of the algebraic numbers. For each prime p it
  contains an element, Frobenius at p, which acts like raising to the p-th power modulo p. Deligne (1969) gave this group an action on a two-dimensional
  space over the ℓ-adic numbers in which Frobenius at p, for p ≠ ℓ, is a 2×2 matrix with trace τ(p) and determinant p¹¹. That is the Galois representation of Δ, the
  case of the Langlands correspondence that matches the modular form Δ with a representation of the Galois group. In the tree it is
  <span class="mono">DeligneDelta</span>; the tree obtains it, with the trace, from two statements of the constantterm/gln development, carried as hypotheses because they are
  not compiled here.</p>
  <p class="lede"><b>Why each prime is a rotation.</b> A 2×2 matrix with trace τ(p) and determinant p¹¹ has eigenvalues p<sup>11/2</sup>e<sup>±iθ<sub>p</sub></sup>
  exactly when |τ(p)| ≤ 2p<sup>11/2</sup>, and Deligne's bound says this holds at every prime. That bound is proved here in two halves, on <a href="tau.html">the τ page</a>. So τ(p) = 2p<sup>11/2</sup> cos θ<sub>p</sub>: scaled by
  p<sup>11/2</sup>, Frobenius at p is a rotation by an angle θ<sub>p</sub>. The left figure puts the two eigenvalues of every prime up to N on the unit circle,
  computed here from Δ itself; none leaves it. The middle figure shows how the angles spread: like (2/π) sin²θ, the Sato–Tate law, the Haar measure of
  SU(2). For Δ that law is a theorem of Barnet-Lamb, Geraghty, Harris and Taylor (2011) and is not in the tree; the tree has it for the billiard's waves
  on the same gln statements.</p>
  <p class="lede"><b>Back on the throat.</b> A lattice with r roots exceeds Leech at its p-th shell by r·τ(p) = r·2p<sup>11/2</sup> cos θ<sub>p</sub>: r copies of
  the same rotation. Divide by Deligne's bound 2r p<sup>11/2</sup> and every lattice with roots gives the same number, cos θ<sub>p</sub> (the right figure):
  the Galois representation is one object, and the 23 lattices with roots differ only in how many copies of it they carry. The Leech lattice carries none.</p>
  <div class="card facts" id="gl-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="glN">primes up to N = <b id="glNv"></b></label><input id="glN" type="range" min="50" max="1200" step="10" value="600"></div>
    <div class="ctl"><label for="glk">prime p = <b id="glkv"></b></label><input id="glk" type="range" min="0" max="20" step="1" value="0"></div>
    <div class="ctl"><label for="glc">lattice</label> <select id="glc"></select></div>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4>Each prime's Frobenius, scaled by p<sup>11/2</sup>: two points on the unit circle</h4><div class="cap" id="gl-cap1"></div><div id="w-gl1"><canvas id="c-gl1" style="display:block"></canvas></div></div>
    <div class="chart"><h4>How the angles θ<sub>p</sub> spread: Sato–Tate, (2/π) sin²θ</h4><div class="cap" id="gl-cap2"></div><div id="w-gl2"><canvas id="c-gl2" style="display:block"></canvas></div></div>
  </div>
  <div class="grid-sp" style="margin-top:14px">
    <div class="chart"><h4>On the throat: each prime shell's imprint divided by Deligne's bound</h4><div class="cap" id="gl-cap3"></div><div id="w-gl3"><canvas id="c-gl3" style="display:block"></canvas></div></div>
    <div><div class="stats" id="gl-stats"></div></div>
  </div>
  <p class="note" id="gl-note"></p>
</section>

<section id="fcc-s">
  <h2>A Kerr hole in the fcc lattice: orbits and the flip</h2>
  <p class="lede">An illustration, not a theorem. The fcc lattice is D3, the 3-dimensional rung, so put the rung-3 Kerr hole at its centre:
  M = ¾, a = √2/2, inner horizon r₋ = ½, outer horizon r₊ = 1. Scale the lattice so its 12 nearest neighbours, the cuboctahedron, sit on the outer
  horizon; the next shells (6, 24, 12 points) sit at √2, √3, 2. Each point orbits the spin axis at the frame-dragging rate ω(r) = 2Ma/(r³ + a²r + 2Ma²),
  which at r₊ is the horizon's own Ω<sub>H</sub> = 2/(3√2). The flip r ↦ 2M − r swaps the horizons: it puts the 12 nearest neighbours on the inner
  horizon and sends the shells beyond 2M = 3/2 through the centre to the far side.</p>
  <div class="card facts" id="fcc-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="fccn">shells = <b id="fccnv"></b></label><input id="fccn" type="range" min="1" max="4" step="1" value="3"></div>
    <button class="btn" id="fccflip" type="button">Flip r ↦ 2M − r</button><button class="btn" id="fccloop" type="button">Keep flipping</button><button class="btn" id="fccorb" type="button">Stop orbiting</button><button class="btn" id="fccspin" type="button">Stop turning</button>
  </div></div>
  <div class="grid-sp">
    <div class="chart"><h4>fcc shells round the rung-3 Kerr hole</h4><div class="cap">drag to turn; wire spheres: r₋ = ½ and r₊ = 1; vertical line: the spin axis; colours: shell 1 (12), 2 (6), 3 (24), 4 (12)</div>
      <div id="w-fcc"><canvas id="c-fcc" style="display:block;touch-action:none;cursor:grab"></canvas></div></div>
    <div><div class="stats" id="fcc-stats"></div><p class="note" id="fcc-note"></p></div>
  </div>
</section>

<section id="all-s">
  <h2>All or nothing: the cell {2, 3, 5}</h2>
  <p class="lede" id="all-lede"></p>
  <div class="chart">
    <h4>λ<sub>free</sub> by level and prime set</h4><div class="cap">each row a level x; each column adds the next prime P, S = primes ≤ P; click a row to plot it below</div>
    <div id="c-heat"></div>
    <div class="legend"><span><span class="chip" style="background:var(--div-pos)"></span>holds: λ<sub>free</sub> ≥ −10⁻⁹ (the float floor)</span>
      <span>negative<span class="ramp" id="ramp"></span>from −10⁻⁶ to −1.3 (log scale)</span>
      <span>ζ the complete set, every prime below x</span><span>▼ adding P lowered λ<sub>free</sub></span></div>
    <details><summary>Table</summary><div class="tw" id="heat-table"></div></details>
  </div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4 id="line-h"></h4><div class="cap">λ<sub>free</sub> as the primes go in one at a time</div><div id="c-line"></div></div>
    <div class="card facts" id="all-facts"></div>
  </div>
</section>

<footer>Generated by <span class="mono">scripts/kerrbenchview.py</span>; statuses from <span class="mono">dag/routes.jsonl</span>; the table from
<span class="mono" id="recpath"></span><span class="mono">/data/kerr_235.json</span>. Γ by Stirling's series after shifting, ψ by its
asymptotic series, ζ(½ + it) by Euler–Maclaurin, zeros by sign changes of Hardy's Z(t) and bisection, all float64 in this
browser: pictures of the definitions, not receipts and not statuses.</footer>
</main>
<div id="tip"></div>
<script>
const D = /*__DATA__*/;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => n.split('.').slice(-1)[0];
const NODE = n => D.nodes[n] || null;
const vlink = n => { const x = NODE(n); return 'graph.html#/' + (x && (x.d || x.e) ? 'door' : 'node') + '/' + encodeURIComponent(n); };
function badges(n){ const x = NODE(n); if (!x) return '<span class="badge b-missing">not in Lean data</span>';
  let s = x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>';
  if (!x.o && x.ro.length) s += `<span class="badge b-rests">rests on ${x.ro.length} open</span>`;
  if (x.l) s += '<span class="badge b-live">live</span>';
  if (x.e) s += '<span class="badge b-equiv">⟺ RH</span>'; else if (x.d) s += '<span class="badge b-door">door</span>'; return s; }
const ref = n => `<a class="mono" style="font-size:11.5px" href="${vlink(n)}">${esc(short(n))}</a> ${badges(n)}`;
const tip = $('tip');
function showTip(html, ev){ tip.innerHTML = html; tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
function hideTip(){ tip.style.display = 'none'; }
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]'); if (el) showTip(el.getAttribute('data-tip'), ev); else hideTip(); });

// ---------- Γ, ψ, θ ----------
const LNPI = Math.log(Math.PI), TAU = 2 * Math.PI;
function lgam(x, y){ // log Γ(x + iy) for x > 0: shift to x ≥ 10, then Stirling; the branch is continuous in y with value real at y = 0
  let sr = 0, si = 0; while (x < 10){ sr += 0.5 * Math.log(x * x + y * y); si += Math.atan2(y, x); x += 1; }
  const lr = 0.5 * Math.log(x * x + y * y), li = Math.atan2(y, x);
  let re = (x - 0.5) * lr - y * li - x + 0.5 * Math.log(TAU), im = (x - 0.5) * li + y * lr - y;
  const d = x * x + y * y, ir = x / d, ii = -y / d, z2r = ir * ir - ii * ii, z2i = 2 * ir * ii;
  let pr = ir, pi = ii; for (const c of [1/12, -1/360, 1/1260, -1/1680, 1/1188, -691/360360, 1/156]){ re += c * pr; im += c * pi; const nr = pr * z2r - pi * z2i; pi = pr * z2i + pi * z2r; pr = nr; }
  return [re - sr, im - si]; }
const L0 = lgam(0.25, 0)[0];
const thetaC = t => lgam(0.25, t / 2)[1] - t / 2 * LNPI;                 // the continuous phase (RH.Counting.B.theta)
const argP = a => a - TAU * Math.ceil((a - Math.PI) / TAU);              // principal value in (−π, π], as Complex.arg
const rsTheta = t => argP(lgam(0.25, t / 2)[1]) - t / 2 * LNPI;          // RH.Thesis.Kerr.rsTheta
const lnThroat = t => 2 * lgam(0.25, t / 2)[0];
const rad = t => L0 - lgam(0.25, t / 2)[0];
function digammaRe(x, y){ let acc = 0; while (x < 12){ acc -= x / (x * x + y * y); x += 1; }
  const r2 = x * x + y * y, ix = x / r2, iy = -y / r2; let re = 0.5 * Math.log(r2) - 0.5 * ix;
  const w2r = ix * ix - iy * iy, w2i = 2 * ix * iy, C = [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12];
  let pr = w2r, pi = w2i; for (const c of C){ re -= c * pr; const nr = pr * w2r - pi * w2i; pi = pr * w2i + pi * w2r; pr = nr; } return re + acc; }
const kArch = t => digammaRe(0.25, t / 2) - LNPI;

// ---------- ζ on the line, Hardy's Z, the zeros ----------
const BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510, 43867/798, -174611/330, 854513/138, -236364091/2730];
const FACT = [1]; for (let i = 1; i <= 30; i++) FACT[i] = FACT[i - 1] * i;
const BF = BERN.map((b, k) => b / FACT[2 * k + 2]);
function zetaHalf(t){ // ζ(½ + it), Euler–Maclaurin with N ≈ t/π + 12 and twelve Bernoulli terms
  const sr = 0.5, si = t, N = Math.floor(t / Math.PI) + 12; let re = 0, im = 0;
  for (let n = 1; n < N; n++){ const l = Math.log(n), m = 1 / Math.sqrt(n); re += m * Math.cos(t * l); im -= m * Math.sin(t * l); }
  const lN = Math.log(N), mN = 1 / Math.sqrt(N), Nsr = mN * Math.cos(t * lN), Nsi = -mN * Math.sin(t * lN);
  const ar = N * Nsr, ai = N * Nsi, dr = -0.5, di = t, dd = dr * dr + di * di;
  re += (ar * dr + ai * di) / dd; im += (ai * dr - ar * di) / dd; re += Nsr / 2; im += Nsi / 2;
  let pr = sr, pi = si, Tr = Nsr / N, Ti = Nsi / N;
  for (let k = 0; k < 12; k++){ re += BF[k] * (pr * Tr - pi * Ti); im += BF[k] * (pr * Ti + pi * Tr);
    for (const j of [2 * k + 1, 2 * k + 2]){ const qr = sr + j, nr = pr * qr - pi * si, ni = pr * si + pi * qr; pr = nr; pi = ni; }
    Tr /= N * N; Ti /= N * N; }
  return [re, im]; }
const Zh = t => { const [r, i] = zetaHalf(t), th = thetaC(t); return Math.cos(th) * r - Math.sin(th) * i; };
const TMAX = 172, ZEROS = [];
(function findZeros(){ let t = 1, prev = Zh(t);
  while (t < TMAX){ const st = Math.min(0.05, 0.08 * TAU / Math.log(Math.max(t, 7) / TAU)), t2 = Math.min(TMAX, t + st), z2 = Zh(t2);
    if (prev * z2 < 0){ let a = t, b = t2, fa = prev; for (let i = 0; i < 48; i++){ const m = (a + b) / 2, fm = Zh(m); if (fa * fm <= 0) b = m; else { a = m; fa = fm; } } ZEROS.push((a + b) / 2); }
    t = t2; prev = z2; } })();
// samples on a fine grid, the turning point k = 0, the crossings θ = nπ, the jumps of the principal arg
const DT = 0.01, NS = Math.round(TMAX / DT), ST = new Float64Array(NS + 1), STH = new Float64Array(NS + 1), SR = new Float64Array(NS + 1), SK = new Float64Array(NS + 1), SRS = new Float64Array(NS + 1);
for (let i = 0; i <= NS; i++){ const t = i * DT, [lr, li] = lgam(0.25, t / 2); ST[i] = t; STH[i] = li - t / 2 * LNPI; SR[i] = L0 - lr; SK[i] = kArch(t); SRS[i] = argP(li) - t / 2 * LNPI; }
const TSTAR = (() => { let a = 4, b = 9; for (let i = 0; i < 60; i++){ const m = (a + b) / 2; if (kArch(m) < 0) a = m; else b = m; } return (a + b) / 2; })();
const THMIN = thetaC(TSTAR);
const GRAM = [], JUMPS = [];
for (let i = 1; i < NS; i++){ const f1 = Math.floor(STH[i] / Math.PI), f2 = Math.floor(STH[i + 1] / Math.PI);
  if (f1 !== f2){ const n = Math.max(f1, f2); let a = ST[i], b = ST[i + 1]; const g = t => thetaC(t) - n * Math.PI, ga = g(a);
    for (let k = 0; k < 50; k++){ const m = (a + b) / 2; if (g(m) * ga > 0) a = m; else b = m; } GRAM.push({t: (a + b) / 2, n, back: (a + b) / 2 < TSTAR}); }
  if (Math.abs(SRS[i + 1] - SRS[i]) > Math.PI) JUMPS.push(ST[i + 1]); }
const N0 = t => { let n = 0; for (const g of ZEROS) if (g < t) n++; else break; return n; };
const idx = t => Math.min(NS, Math.max(0, Math.round(t / DT)));
const fmtE = (v, d) => { const e = Math.floor(Math.log10(Math.abs(v))); return (v / 10 ** e).toFixed(d) + 'e' + e; };
const sup = s => String(s).replace(/-/g, '−');

// ---------- chart kit ----------
function niceTicks(lo, hi, n){ const span = hi - lo || 1, s0 = span / n, p = Math.pow(10, Math.floor(Math.log10(s0))), e = s0 / p;
  const st = (e >= 5 ? 10 : e >= 2 ? 5 : e >= 1 ? 2 : 1) * p, out = []; for (let v = Math.ceil(lo / st) * st; v <= hi + 1e-12; v += st) out.push(+v.toPrecision(12)); return out; }
const fmtT = v => Math.abs(v) >= 1e4 || (Math.abs(v) < 1e-2 && v !== 0) ? v.toExponential(0) : +v.toPrecision(3) + '';
function frame(W, H, m, x, y, opt){ opt = opt || {};
  const sx = v => m.l + (v - x[0]) / (x[1] - x[0]) * (W - m.l - m.r), sy = v => m.t + (1 - (v - y[0]) / (y[1] - y[0])) * (H - m.t - m.b);
  let s = '<g class="ax">';
  for (const v of (opt.yt || niceTicks(y[0], y[1], opt.ny || 4))){ const Y = sy(v); s += `<line x1="${m.l}" x2="${W - m.r}" y1="${Y}" y2="${Y}"/><text x="${m.l - 6}" y="${Y + 3.5}" text-anchor="end">${opt.yfmt ? opt.yfmt(v) : sup(fmtT(v))}</text>`; }
  for (const v of (opt.xt || niceTicks(x[0], x[1], Math.max(3, Math.floor(W / 80))))){ const X = sx(v); s += `<text x="${X}" y="${H - m.b + 16}" text-anchor="middle">${opt.xfmt ? opt.xfmt(v) : fmtT(v)}</text>`; }
  s += '</g>'; if (y[0] < 0 && y[1] > 0) s += `<line class="zero" x1="${m.l}" x2="${W - m.r}" y1="${sy(0)}" y2="${sy(0)}"/>`;
  if (opt.xlab) s += `<text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">${opt.xlab}</text>`;
  return {sx, sy, s}; }
const path = (pts, sx, sy) => pts.map((p, i) => (i ? 'L' : 'M') + sx(p[0]).toFixed(1) + ',' + sy(p[1]).toFixed(1)).join('');
function crosshair(box, W, m, x, read){ const svg = box.querySelector('svg'); const xh = document.createElementNS('http://www.w3.org/2000/svg', 'line');
  xh.setAttribute('y1', m.t); xh.setAttribute('y2', svg.viewBox.baseVal.height - m.b); xh.setAttribute('style', 'stroke:var(--muted);display:none'); svg.appendChild(xh);
  svg.addEventListener('pointermove', ev => { if (ev.target.closest('[data-tip]')) return; const r = svg.getBoundingClientRect(), px = (ev.clientX - r.left) * W / r.width;
    if (px < m.l || px > W - m.r){ xh.style.display = 'none'; return; } const xv = x[0] + (px - m.l) / (W - m.l - m.r) * (x[1] - x[0]);
    xh.setAttribute('x1', px); xh.setAttribute('x2', px); xh.style.display = ''; showTip(read(xv), ev); ev.stopPropagation(); });
  svg.addEventListener('pointerleave', () => { xh.style.display = 'none'; hideTip(); }); }
function hex(v){ v = getComputedStyle(document.documentElement).getPropertyValue(v).trim(); return [1, 3, 5].map(i => parseInt(v.slice(i, i + 2), 16)); }
const mix = (a, b, u) => 'rgb(' + a.map((c, i) => Math.round(c + (b[i] - c) * u)).join(',') + ')';

// ---------- section 1: the spiral ----------
let TT = 50, HOV = null;
function renderFacts(){
  $('kfacts').innerHTML = `<div>${ref('RH.Thesis.Kerr.gammaFactor_polar')}: Γ(¼ + it/2) = √throat(t) · e<sup>i(θ(t) + (t/2) log π)</sup>. Turning by
      e<sup>−i(t/2) log π</sup> leaves √throat · e<sup>iθ(t)</sup>: a point whose angle is the phase θ and whose size is the throat.</div>
    <div>${ref('RH.Thesis.Kerr.rsTheta_hasDerivAt')}: θ′(t) = k(t)/2 wherever Γ(¼ + it/2) is off the negative real axis, where k is the Weil form's
      archimedean kernel. So the spiral turns at half the speed of k, and backward where k is negative.</div>
    <div>${ref('RH.Counting.B.theta_eq_rsTheta_add_int')}: the continuous phase used to count zeros equals this θ up to a whole number of turns,
      θ<sub>count</sub>(t) = rsTheta(t) + 2πk.</div>`; }
function stats(t){ const i = idx(t), th = STH[i], k = SK[i], lt = lnThroat(t), n0 = N0(t);
  $('sp-stats').innerHTML = [[`t = ${t.toFixed(2)}`, HOV === null ? 'the end of the drawn spiral (hover the curve to move)' : 'the point under the pointer', true],
    [th.toFixed(4), `θ(t), the phase (${(th / Math.PI).toFixed(3)}π)`], [(k / 2).toFixed(4), `θ′(t) = k(t)/2: ${k < 0 ? 'turning backward' : 'turning forward'}`],
    [fmtE(Math.exp(lt), 3), 'throat |Γ(¼ + it/2)|²'], [`${(rad(t)).toFixed(3)}`, 'ln|Γ(¼)| − ln|Γ(¼ + it/2)|, the radius drawn'],
    [`${n0}`, `zeros found on the line with γ < t`], [(th / Math.PI + 1).toFixed(3), 'θ(t)/π + 1, the smooth count']]
    .map(([v, l, w]) => `<div class="stat${w ? ' wide' : ''}"><b>${v}</b><span>${l}</span></div>`).join(''); }
function renderSpiral(){
  $('tv').textContent = TT.toFixed(1);
  const box = $('c-spiral'), W = Math.max(300, Math.min(box.clientWidth, 620)), H = W, cx = W / 2, cy = H / 2, pad = 30, rmax = rad(TT), sc = (W / 2 - pad) / rmax;
  const XY = (r, th) => [cx + sc * r * Math.cos(th), cy - sc * r * Math.sin(th)];
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto">`;
  for (const tv of niceTicks(0, TT, 4)){ if (tv <= 0 || tv > TT) continue; const rr = sc * rad(tv);
    s += `<circle cx="${cx}" cy="${cy}" r="${rr.toFixed(1)}" style="fill:none;stroke:var(--grid)"/><text x="${cx + 4}" y="${(cy - rr - 3).toFixed(1)}" class="lbl muted" style="font-size:10.5px">t = ${tv}</text>`; }
  s += `<line x1="${pad - 18}" x2="${W - pad + 18}" y1="${cy}" y2="${cy}" style="stroke:var(--muted);stroke-dasharray:2 4;opacity:.7"/>`;
  s += `<line x1="${cx}" x2="${cx}" y1="${pad - 18}" y2="${H - pad + 18}" style="stroke:var(--muted);stroke-dasharray:1 5;opacity:.6"/>`;
  const n = idx(TT), ks = idx(TSTAR), seg = (a, b) => { const out = []; for (let i = a; i <= b; i++){ const [X, Y] = XY(SR[i], STH[i]); out.push((i > a ? 'L' : 'M') + X.toFixed(1) + ',' + Y.toFixed(1)); } return out.join(''); };
  s += `<path d="${seg(0, Math.min(ks, n))}" style="fill:none;stroke:var(--div-neg);stroke-width:2;stroke-linecap:round"/>`;
  if (n > ks) s += `<path d="${seg(ks, n)}" style="fill:none;stroke:var(--arch);stroke-width:1.6;stroke-linejoin:round"/>`;
  const [Xs, Ys] = XY(rad(TSTAR), THMIN);
  s += `<g data-tip="${esc(`t ≈ ${TSTAR.toFixed(4)}: k = 0, so θ′ = 0<br>θ turns from falling to rising at its minimum θ = ${THMIN.toFixed(4)}`)}"><circle cx="${Xs}" cy="${Ys}" r="10" fill="transparent"/>
    <rect x="${Xs - 4.5}" y="${Ys - 4.5}" width="9" height="9" transform="rotate(45 ${Xs} ${Ys})" style="fill:var(--ink);stroke:var(--panel);stroke-width:1.5"/></g>`;
  for (const g of GRAM){ if (g.t > TT) break; const [X, Y] = XY(rad(g.t), g.n * Math.PI);
    const lab = g.back ? `θ = ${sup(g.n)}π at t = ${g.t.toFixed(4)}, on the backward stretch` : `Gram point g<sub>${sup(g.n)}</sub> = ${g.t.toFixed(4)}: θ = ${sup(g.n)}π`;
    s += `<g data-tip="${esc(lab)}"><circle cx="${X}" cy="${Y}" r="8" fill="transparent"/><circle cx="${X}" cy="${Y}" r="3.2" style="fill:var(--panel);stroke:var(--ink);stroke-width:1.5"/></g>`; }
  const nzs = ZEROS.filter(z => z <= TT).length;
  ZEROS.forEach((z, k) => { if (z > TT) return; const th = thetaC(z), [X, Y] = XY(rad(z), th);
    s += `<g data-tip="${esc(zeroTip(k))}"><circle cx="${X}" cy="${Y}" r="9" fill="transparent"/>
      <circle cx="${X}" cy="${Y}" r="4.5" style="fill:var(--zero);stroke:var(--panel);stroke-width:1.5"/></g>`;
    if (nzs <= 16){ const ux = Math.cos(th), uy = -Math.sin(th), lx = X + 17 * ux, ly = Y + 17 * uy + 4;
      s += `<text x="${lx.toFixed(1)}" y="${ly.toFixed(1)}" text-anchor="middle" class="lbl" style="font-size:10.5px;font-weight:600;paint-order:stroke;stroke:var(--panel);stroke-width:3px">${sup((th / Math.PI).toFixed(2))}</text>`; } });
  for (const q of STILL){ if (q.t > TT) continue; const [X, Y] = XY(rad(q.t), thetaC(q.t)), ux = Math.cos(thetaC(q.t)), uy = -Math.sin(thetaC(q.t));
    s += `<g data-tip="${esc(`t = ${q.t.toFixed(3)} (2π·${q.p}² = ${(TAU * q.p * q.p).toFixed(3)}): θ′ = log ${q.p} = ${Math.log(q.p).toFixed(4)}<br>the spiral turns as fast as the arrow of ${q.p}, which stands still here`)}"><circle cx="${X}" cy="${Y}" r="9" fill="transparent"/>
      <rect x="${X - 4}" y="${Y - 4}" width="8" height="8" rx="1.5" style="fill:var(--ink);stroke:var(--panel);stroke-width:1.5"/></g>
      <text x="${(X - 15 * ux).toFixed(1)}" y="${(Y - 15 * uy + 4).toFixed(1)}" text-anchor="middle" class="lbl" style="font-size:11.5px;font-weight:700;paint-order:stroke;stroke:var(--panel);stroke-width:3px">${q.p}</text>`; }
  s += `<circle cx="${cx}" cy="${cy}" r="2.5" style="fill:var(--ink)"/><text x="${cx + 6}" y="${cy + 14}" class="lbl muted" style="font-size:10.5px">t = 0</text>`;
  s += `<circle id="sp-mark" r="6" style="fill:none;stroke:var(--ink);stroke-width:2;display:none"/></svg>`;
  box.innerHTML = s;
  const svg = box.querySelector('svg'), mk = $('sp-mark');
  svg.addEventListener('pointermove', ev => { if (ev.target.closest('[data-tip]')) return; const r = svg.getBoundingClientRect(), px = (ev.clientX - r.left) * W / r.width, py = (ev.clientY - r.top) * H / r.height;
    let best = -1, bd = 1e9; for (let i = 0; i <= n; i += 2){ const [X, Y] = XY(SR[i], STH[i]), d = (X - px) ** 2 + (Y - py) ** 2; if (d < bd){ bd = d; best = i; } }
    if (bd > 400){ mk.style.display = 'none'; hideTip(); return; }
    const t = ST[best], [X, Y] = XY(SR[best], STH[best]); mk.setAttribute('cx', X); mk.setAttribute('cy', Y); mk.style.display = ''; HOV = t; stats(t);
    showTip(`t = ${t.toFixed(2)}<br>θ = ${STH[best].toFixed(4)} (${(STH[best] / Math.PI).toFixed(3)}π)<br>θ′ = k/2 = ${(SK[best] / 2).toFixed(4)}`, ev); ev.stopPropagation(); });
  svg.addEventListener('pointerleave', () => { mk.style.display = 'none'; HOV = null; stats(TT); hideTip(); });
  stats(TT);
  const nz = ZEROS.filter(z => z <= TT).length, ng = GRAM.filter(g => g.t <= TT && !g.back).length;
  $('sp-note').innerHTML = `From t = 0 to ${TSTAR.toFixed(2)} the spiral turns backward through ${(-THMIN / Math.PI * 180).toFixed(0)}° (θ falls to ${THMIN.toFixed(3)}), because
    k(0) = ${SK[0].toFixed(4)} &lt; 0 and θ′ = k/2. After that k &gt; 0 and it turns forward faster and faster, about ½ log(t/2π) radians per unit of t.
    Up to T = ${TT.toFixed(1)}: ${nz} zeros found on the line, ${ng} Gram points on the forward branch, and θ(T)/π + 1 = ${(thetaC(TT) / Math.PI + 1).toFixed(2)}.`; }

function zeroTip(k){ const z = ZEROS[k], q = thetaC(z) / Math.PI;
  return `zero ${k + 1}: ρ = ½ + ${z.toFixed(6)}i<br>θ(γ)/π = ${sup(q.toFixed(4))}<br>θ(γ)/π + 1 − (${k + 1} − ½) = ${sup((q + 1 - (k + 0.5)).toFixed(4))}`; }

// ---------- turning ζ by the Kerr phase ----------
const DZ = 2 * DT, NZ = Math.round(TMAX / DZ), ZR = new Float64Array(NZ + 1), ZI = new Float64Array(NZ + 1), ZTH = new Float64Array(NZ + 1), ZZ = new Float64Array(NZ + 1);
for (let i = 0; i <= NZ; i++){ const [r, im] = zetaHalf(i * DZ), th = STH[2 * i]; ZR[i] = r; ZI[i] = im; ZTH[i] = th; ZZ[i] = Math.cos(th) * r - Math.sin(th) * im; }
let U = 0, PLAY = 0;
function signRuns(n, xy, i0){ // paths of constant sign of Z, as [d, sign]
  const out = []; let cur = null, d = '';
  for (let i = i0 || 0; i <= n; i++){ const sg = ZZ[i] >= 0 ? 1 : -1, [X, Y] = xy(i), pt = X.toFixed(1) + ',' + Y.toFixed(1);
    if (sg !== cur){ if (cur !== null){ d += 'L' + pt; out.push([d, cur]); } d = 'M' + pt; cur = sg; } else d += 'L' + pt; }
  if (cur !== null) out.push([d, cur]); return out; }
const runPaths = (runs, w) => runs.map(([d, sg]) => `<path d="${d}" style="fill:none;stroke:${sg > 0 ? 'var(--div-pos)' : 'var(--div-neg)'};stroke-width:${w};stroke-linejoin:round"/>`).join('');
function renderZFacts(){
  $('zfacts').innerHTML = `<div>${ref('RH.Counting.C.hardy_real')}: e<sup>iθ(t)</sup> · ζ(½ + it) = Z(t), a real number, for every real t. This is the turn at u = 1.</div>
    <div>${ref('RH.Counting.C.zeta_critical_polar')}: read the other way, ζ(½ + it) = e<sup>−iθ(t)</sup> · Z(t): on the line ζ is Hardy's Z turned back by the Kerr phase.</div>
    <div>${ref('RH.Counting.C.zeta_critical_zero_iff_hardyZ')}: ζ(½ + it) = 0 exactly when Z(t) = 0, so the zeros on the line are the sign changes of Z.</div>
    <div>${ref('RH.Counting.C.Zr_eq_amp_mul_hardyZ')}: with the Kerr size as well, the completed Λ(½ + it) = π<sup>−s/2</sup>Γ(s/2)ζ(s) at s = ½ + it has real part
      π<sup>−1/4</sup>|Γ(¼ + it/2)| · Z(t). The whole Kerr factor times ζ is the completed ζ, and its size never vanishes, so it has the same zeros.</div>
    <div>${ref('RH.Hardy.hardy_zeta')}: above every height there is a zero on the line (Hardy).</div>`; }
function renderTurn(){
  $('uv').textContent = U.toFixed(2);
  const box = $('c-turn'), W = Math.max(300, Math.min(box.clientWidth, 560)), H = W, cx = W / 2, cy = H / 2, pad = 26, n = Math.min(NZ, Math.round(TT / DZ));
  let R = 0; for (let i = 0; i <= n; i++) R = Math.max(R, Math.hypot(ZR[i], ZI[i])); R *= 1.08;
  const sc = (W / 2 - pad) / R, WR = new Float64Array(n + 1), WI = new Float64Array(n + 1); let imax = 0;
  for (let i = 0; i <= n; i++){ const a = U * ZTH[i], c = Math.cos(a), si = Math.sin(a); WR[i] = c * ZR[i] - si * ZI[i]; WI[i] = si * ZR[i] + c * ZI[i]; imax = Math.max(imax, Math.abs(WI[i])); }
  const xy = i => [cx + sc * WR[i], cy - sc * WI[i]];
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto"><g class="ax">`;
  for (const v of niceTicks(-R, R, 4)){ if (Math.abs(v) < 1e-12) continue; const X = cx + sc * v, Y = cy - sc * v;
    s += `<line x1="${X}" x2="${X}" y1="${pad - 10}" y2="${H - pad + 10}"/><line x1="${pad - 10}" x2="${W - pad + 10}" y1="${Y}" y2="${Y}"/>
      <text x="${X}" y="${cy + 14}" text-anchor="middle">${sup(v)}</text><text x="${cx - 5}" y="${Y + 3.5}" text-anchor="end">${sup(v)}i</text>`; }
  s += `</g><line x1="${pad - 14}" x2="${W - pad + 14}" y1="${cy}" y2="${cy}" style="stroke:var(--muted)"/><line x1="${cx}" x2="${cx}" y1="${pad - 14}" y2="${H - pad + 14}" style="stroke:var(--muted)"/>`;
  s += `<text x="${W - pad + 12}" y="${cy - 6}" text-anchor="end" class="lbl muted" style="font-size:10.5px">Re</text><text x="${cx + 6}" y="${pad - 4}" class="lbl muted" style="font-size:10.5px">Im</text>`;
  s += runPaths(signRuns(n, xy), U > 0.995 ? 2.4 : 1.6);
  const [Xs, Ys] = xy(0); s += `<circle cx="${Xs}" cy="${Ys}" r="3" style="fill:var(--ink)"/><text x="${Xs}" y="${Ys - 8}" text-anchor="middle" class="lbl muted" style="font-size:10.5px">t = 0</text>`;
  s += `<circle cx="${cx}" cy="${cy}" r="5" style="fill:var(--panel);stroke:var(--ink);stroke-width:1.8"/><circle id="tu-mark" r="6" style="fill:none;stroke:var(--ink);stroke-width:2;display:none"/></svg>`;
  box.innerHTML = s;
  const svg = box.querySelector('svg'), mk = $('tu-mark');
  svg.addEventListener('pointermove', ev => { const r = svg.getBoundingClientRect(), px = (ev.clientX - r.left) * W / r.width, py = (ev.clientY - r.top) * H / r.height;
    let best = -1, bd = 1e9; for (let i = 0; i <= n; i++){ const [X, Y] = xy(i), d = (X - px) ** 2 + (Y - py) ** 2; if (d < bd){ bd = d; best = i; } }
    if (bd > 300){ mk.style.display = 'none'; hideTip(); return; } const [X, Y] = xy(best); mk.setAttribute('cx', X); mk.setAttribute('cy', Y); mk.style.display = '';
    const cpx = (a, b) => `${sup(a.toFixed(4))} ${b < 0 ? '−' : '+'} ${Math.abs(b).toFixed(4)}i`;
    showTip(`t = ${(best * DZ).toFixed(2)}<br>ζ(½ + it) = ${cpx(ZR[best], ZI[best])}<br>θ(t) = ${ZTH[best].toFixed(4)}<br>turned: ${cpx(WR[best], WI[best])}<br>Z(t) = ${sup(ZZ[best].toFixed(4))}`, ev); ev.stopPropagation(); });
  svg.addEventListener('pointerleave', () => { mk.style.display = 'none'; hideTip(); });
  const nz = N0(TT);
  $('turn-cap').textContent = `t from 0 to ${TT.toFixed(1)}; each point turned by the angle u·θ(t)` + (U > 0.995 ? ': the whole curve now lies on the real axis' : '');
  $('zt-stats').innerHTML = [[`u = ${U.toFixed(2)}`, U < 0.005 ? 'ζ(½ + it) itself' : U > 0.995 ? 'turned all the way: Hardy\'s Z(t)' : 'part of the way from ζ to Z', true],
    [U > 0.995 ? sup(fmtE(imax || 1e-300, 1)) : imax.toFixed(3), 'largest |imaginary part| on the curve'],
    [`${nz}`, 'passes through 0: the zeros found on the line'],
    [sup(fmtE(Math.exp(lgam(0.25, TT / 2)[0]) * Math.pow(Math.PI, -0.25), 3)), `π<sup>−1/4</sup>|Γ(¼ + iT/2)|, the Kerr size at T`],
    [sup(ZR[0].toFixed(5)), 'ζ(½), where the curve starts (t = 0)']]
    .map(([v, l, w]) => `<div class="stat${w ? ' wide' : ''}"><b>${v}</b><span>${l}</span></div>`).join('');
  $('zt-note').innerHTML = `Turning keeps every point's distance from 0, so the curve passes through 0 at the same t for every u: the zeros do not move. What the
    Kerr phase does is fold the loops of ζ onto the real line, so that each zero becomes a plain sign change of a real function. At u = 1 the imaginary part left is
    float error in this browser's ζ, not part of the mathematics (${ref('RH.Counting.C.hardy_real')}).`; }
function renderZP(){
  const box = $('c-zp'), W = Math.max(300, box.clientWidth), H = 250, m = {l: 44, r: 14, t: 24, b: 34};
  const i0 = Math.ceil(TSTAR / DZ), n = Math.min(NZ, Math.round(TT / DZ));
  let ym = 0; for (let i = i0; i <= n; i++) ym = Math.max(ym, Math.abs(ZZ[i])); ym *= 1.18;
  const x0 = ZTH[i0] / Math.PI, x1 = ZTH[n] / Math.PI, ints = []; for (let k = Math.ceil(x0); k <= x1; k++) ints.push(k);
  const step = Math.max(1, Math.ceil(ints.length / Math.max(4, Math.floor(W / 46))));
  const f = frame(W, H, m, [x0, x1], [-ym, ym], {xt: ints.filter(k => k % step === 0), xfmt: v => sup(v), xlab: 'θ(t)/π'});
  let s = `<svg viewBox="0 0 ${W} ${H}">`;
  for (const k of ints) s += `<line x1="${f.sx(k)}" x2="${f.sx(k)}" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--grid)"/>`;
  s += f.s + runPaths(signRuns(n, i => [f.sx(ZTH[i] / Math.PI), f.sy(ZZ[i])], i0), 1.8);
  const zs = []; ZEROS.forEach((z, k) => { if (z >= TSTAR && z <= TT) zs.push(k); });
  zs.forEach((k, j) => { const q = thetaC(ZEROS[k]) / Math.PI, X = f.sx(q), Y = f.sy(0);
    s += `<g data-tip="${esc(zeroTip(k))}"><circle cx="${X}" cy="${Y}" r="9" fill="transparent"/><circle cx="${X}" cy="${Y}" r="4.5" style="fill:var(--zero);stroke:var(--panel);stroke-width:1.5"/></g>`;
    if (zs.length <= 20) s += `<text x="${X}" y="${j % 2 ? Y + 19 : Y - 10}" text-anchor="middle" class="lbl" style="font-size:10.5px;font-weight:600;paint-order:stroke;stroke:var(--panel);stroke-width:3px">${sup(q.toFixed(2))}</text>`; });
  box.innerHTML = s + '</svg>';
  crosshair(box, W, m, [x0, x1], x => { let a = i0, b = n; while (b - a > 1){ const c = (a + b) >> 1; if (ZTH[c] / Math.PI < x) a = c; else b = c; }
    return `θ/π = ${sup(x.toFixed(3))}<br>t = ${(a * DZ).toFixed(2)}<br>Z(t) = ${sup(ZZ[a].toFixed(4))}`; });
  let one = 0, tot = 0; for (let k = Math.ceil(x0); k + 1 <= x1; k++){ tot++; const c = zs.filter(j => { const q = thetaC(ZEROS[j]) / Math.PI; return q >= k && q < k + 1; }).length; if (c === 1) one++; }
  $('zp-cap').textContent = `the forward branch, t from ${TSTAR.toFixed(2)} to ${TT.toFixed(1)}; ${zs.length} zeros` + (zs.length > 20 ? ' (hover them for θ(γ)/π)' : ', each labelled with θ(γ)/π') + `; ${one} of ${tot} whole Gram intervals hold exactly one zero`;
  $('zp-note').innerHTML = `Measured in the Kerr phase, the n-th zero shows up near θ/π = n − 3/2, half way between two Gram points: just below it the count is n − 1, just
    above it n, and θ/π + 1 is the smooth count. Its distance from n − 3/2 is the small correction S in N(T) = θ(T)/π + 1 + S(T) (in each zero's tooltip). Between
    consecutive Gram points Z usually changes sign once, so the colours mostly alternate from one whole number to the next.`; }

// ---------- the integers as arrows ----------
const isPrimeN = n => { if (n < 2) return false; for (let q = 2; q * q <= n; q++) if (n % q === 0) return false; return true; };
function chainAt(t){ const th = thetaC(t), N = Math.floor(t / Math.PI) + 12, P = [[0, 0]]; let x = 0, y = 0;
  for (let n = 1; n < N; n++){ const a = th - t * Math.log(n), r = 1 / Math.sqrt(n); x += r * Math.cos(a); y += r * Math.sin(a); P.push([x, y]); }
  const [zr, zi] = zetaHalf(t), c = Math.cos(th), si = Math.sin(th); P.push([c * zr - si * zi, si * zr + c * zi]); return {P, N, th}; }
const tStill = n => { const L = 2 * Math.log(n); let a = TSTAR, b = 4000; for (let i = 0; i < 80; i++){ const m = (a + b) / 2; if (kArch(m) < L) a = m; else b = m; } return (a + b) / 2; };
const STILL = [2, 3, 5, 7].map(p => ({p, t: tStill(p)}));
let TA = 14.134725, APLAY = 0, AMODE = 'prime';
const AR_TAIL = `<span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--ink) 0 4px,transparent 4px 7px)"></span>the Euler–Maclaurin correction</span>
  <span><span class="dot" style="background:var(--panel);box-shadow:0 0 0 1.5px var(--ink)"></span>the end: Z(t), on the real axis</span>`;
function renderArrows(){
  $('av').textContent = TA.toFixed(3);
  const box = $('c-arrows'), W = Math.max(300, Math.min(box.clientWidth, 560)), H = W, cx = W / 2, cy = H / 2, pad = 22, {P, N, th} = chainAt(TA);
  let ext = 0; for (const [x, y] of P) ext = Math.max(ext, Math.abs(x), Math.abs(y)); const AR = Math.max(1.5, Math.ceil(ext * 1.12 * 2) / 2), sc = (W / 2 - pad) / AR;
  const X = v => cx + sc * v, Y = v => cy - sc * v;
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto"><defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse"><path d="M0,1 L10,5 L0,9 z" style="fill:context-stroke"/></marker></defs><g class="ax">`;
  for (const v of niceTicks(-AR, AR, 4)){ if (Math.abs(v) < 1e-12) continue;
    s += `<line x1="${X(v)}" x2="${X(v)}" y1="${pad - 8}" y2="${H - pad + 8}"/><line x1="${pad - 8}" x2="${W - pad + 8}" y1="${Y(v)}" y2="${Y(v)}"/><text x="${X(v)}" y="${cy + 14}" text-anchor="middle">${sup(v)}</text>`; }
  s += `</g><line x1="${pad - 12}" x2="${W - pad + 12}" y1="${cy}" y2="${cy}" style="stroke:var(--muted)"/><line x1="${cx}" x2="${cx}" y1="${pad - 12}" y2="${H - pad + 12}" style="stroke:var(--muted);opacity:.5"/>`;
  s += `<text x="${W - pad + 10}" y="${cy - 6}" text-anchor="end" class="lbl muted" style="font-size:10.5px">Re</text>`;
  let lab = '';
  const vel = kArch(TA) / 2; let nf = 0, nb = 0;
  for (let n = N - 1; n >= 1; n--){ const [x0, y0] = P[n - 1], [x1, y1] = P[n], pr = isPrimeN(n), a = th - TA * Math.log(n), rate = vel - Math.log(n);
    if (rate >= 0) nf++; else nb++;
    const col = AMODE === 'spin' ? (rate >= 0 ? 'var(--arch)' : 'var(--div-neg)') : n === 1 ? 'var(--ink)' : pr ? 'var(--arch)' : 'var(--muted)', w = n === 1 ? 2.4 : pr ? 2 : AMODE === 'spin' ? 1.4 : 1.1;
    const tipH = `n = ${n}${n === 1 ? ': the Kerr phase' : pr ? ' (prime)' : ''}<br>length n<sup>−½</sup> = ${(1 / Math.sqrt(n)).toFixed(4)}<br>angle θ − t log n = ${(((a % TAU) + TAU) % TAU / Math.PI).toFixed(3)}π<br>turning ${rate < 0 ? 'backward' : 'forward'} at ${Math.abs(rate).toFixed(3)} rad per unit t`;
    s += `<g data-tip="${esc(tipH)}"><line x1="${X(x0)}" y1="${Y(y0)}" x2="${X(x1)}" y2="${Y(y1)}" style="stroke:transparent;stroke-width:9"/><line x1="${X(x0).toFixed(1)}" y1="${Y(y0).toFixed(1)}" x2="${X(x1).toFixed(1)}" y2="${Y(y1).toFixed(1)}" style="stroke:${col};stroke-width:${w};stroke-linecap:round"${n <= 12 ? ' marker-end="url(#ah)"' : ''}/></g>`;
    if (pr && n <= 47 && sc / Math.sqrt(n) >= 13){ const mx = (X(x0) + X(x1)) / 2, my = (Y(y0) + Y(y1)) / 2, dx = X(x1) - X(x0), dy = Y(y1) - Y(y0), L = Math.hypot(dx, dy) || 1, off = n < 12 ? 11 : 8;
      lab += `<text x="${(mx - dy / L * off).toFixed(1)}" y="${(my + dx / L * off + 3.5).toFixed(1)}" text-anchor="middle" class="lbl" style="font-size:${n < 12 ? 11.5 : 9.5}px;font-weight:650;paint-order:stroke;stroke:var(--panel);stroke-width:3px">${n}</text>`; } }
  const [xa, ya] = P[N - 1], [xe, ye] = P[N];
  s += `<g data-tip="${esc(`the Euler–Maclaurin correction for n ≥ ${N}, turned by the Kerr phase`)}"><line x1="${X(xa)}" y1="${Y(ya)}" x2="${X(xe)}" y2="${Y(ye)}" style="stroke:transparent;stroke-width:9"/><line x1="${X(xa)}" y1="${Y(ya)}" x2="${X(xe)}" y2="${Y(ye)}" style="stroke:var(--ink);stroke-width:1.6;stroke-dasharray:4 3"/></g>`;
  s += lab + `<circle cx="${cx}" cy="${cy}" r="2.5" style="fill:var(--ink)"/><circle cx="${X(xe)}" cy="${Y(ye)}" r="5.5" style="fill:var(--panel);stroke:var(--ink);stroke-width:2"/>`;
  s += `<text x="${X(xe)}" y="${Y(ye) + 20}" text-anchor="middle" class="lbl" style="font-weight:650;paint-order:stroke;stroke:var(--panel);stroke-width:3px">Z = ${sup(xe.toFixed(3))}</text></svg>`;
  box.innerHTML = s;
  let near = ZEROS[0]; for (const z of ZEROS) if (Math.abs(z - TA) < Math.abs(near - TA)) near = z;
  const kz = ZEROS.indexOf(near), cut = Math.sqrt(TA / TAU);
  $('ar-cap').textContent = `t = ${TA.toFixed(3)}: ${N - 1} arrows and the correction` + (AMODE === 'spin' ? `; ${nf} turning counterclockwise, ${nb} clockwise` : '; primes up to 47 labelled where the arrow is long enough') + '; the scale follows the chain';
  $('ar-legend').innerHTML = (AMODE === 'spin'
    ? `<span><span class="sw" style="background:var(--arch)"></span>turns counterclockwise, θ′ − log n &gt; 0: n &lt; e<sup>θ′</sup> = ${Math.exp(vel).toFixed(2)}</span><span><span class="sw" style="background:var(--div-neg)"></span>turns clockwise, the way every bare term n<sup>−it</sup> turns: n &gt; ${Math.exp(vel).toFixed(2)}</span>`
    : `<span><span class="sw" style="background:var(--ink)"></span>n = 1: the Kerr phase e<sup>iθ(t)</sup></span><span><span class="sw" style="background:var(--arch)"></span>a prime p, labelled</span><span><span class="sw" style="background:var(--muted)"></span>other n</span>`) + AR_TAIL;
  $('ar-stats').innerHTML = [[`Z(t) = ${sup(xe.toFixed(4))}`, Math.abs(xe) < 5e-4 ? 'the chain closes at 0: a zero of ζ' : 'where the chain ends, on the real axis', true],
    [sup(fmtE(Math.abs(ye) || 1e-300, 1)), 'imaginary part at the end (float error)'], [`${N - 1}`, 'arrows n = 1 … N − 1'],
    [`${cut.toFixed(2)}`, '√(t/2π): arrows below it turn forward, above it backward'],
    [`${near.toFixed(4)}`, `nearest zero (zero ${kz + 1}), θ/π = ${sup((thetaC(near) / Math.PI).toFixed(2))}`]]
    .map(([v, l, w]) => `<div class="stat${w ? ' wide' : ''}"><b>${v}</b><span>${l}</span></div>`).join('');
  $('ar-note').innerHTML = `The arrow of n stands still at the t where θ′(t) = log n: ${STILL.filter(q => q.t <= 170).map(q => `${q.p} at t = ${q.t.toFixed(2)}`).join(', ')}
    (2πp² = ${STILL.filter(q => q.t <= 170).map(q => (TAU * q.p * q.p).toFixed(2)).join(', ')}); those points are marked on the spiral and on the velocity chart.
    The correction is needed because the series does not converge on the line; with it the chain ends at e<sup>iθ</sup>ζ(½ + it) = Z(t)
    (${ref('RH.Counting.C.hardy_real')}). Play it, or jump from zero to zero.` + (AMODE === 'spin' ? ` <b>Spin:</b> every term n<sup>−it</sup> of ζ turns clockwise at log n; the Kerr phase turns
    counterclockwise at θ′(t) = ${vel.toFixed(4)}. Turned by it, arrow n turns at θ′ − log n: the ${nf} with log n &lt; θ′ (n below e<sup>θ′</sup> ≈ √(t/2π)) are carried round
    counterclockwise, the ${nb} others still turn clockwise. The two senses never cancel arrow by arrow, yet the chain always ends on the real axis: Z(t) is its own
    mirror image.` + (vel < 0 ? ' Here t is inside the backward stretch (θ′ &lt; 0): the Kerr phase itself turns clockwise, and so does every arrow.' : '') : ''); }

// ---------- section 2: phase and zeros ----------
function renderPhase(){
  const n = idx(TT), ks = idx(TSTAR), m = {l: 44, r: 12, t: 12, b: 30};
  // velocity
  const b1 = $('c-vel'), W1 = Math.max(280, b1.clientWidth), H1 = 230;
  let lo = 0, hi = 0; for (let i = 0; i <= n; i += 5){ lo = Math.min(lo, SK[i] / 2); hi = Math.max(hi, SK[i] / 2); }
  const f = frame(W1, H1, m, [0, TT], [lo * 1.12, hi * 1.15 + 0.1], {xlab: 't'});
  const pts = (a, b, arr, sc) => { const o = []; for (let i = a; i <= b; i += 2) o.push([ST[i], arr[i] * sc]); return o; };
  let s = `<svg viewBox="0 0 ${W1} ${H1}">` + f.s;
  s += `<rect x="${f.sx(0)}" y="${m.t}" width="${f.sx(TSTAR) - f.sx(0)}" height="${H1 - m.t - m.b}" style="fill:var(--band)"/>`;
  s += `<path d="${path(pts(0, ks, SK, 0.5), f.sx, f.sy)}" style="fill:none;stroke:var(--div-neg);stroke-width:2"/><path d="${path(pts(ks, n, SK, 0.5), f.sx, f.sy)}" style="fill:none;stroke:var(--arch);stroke-width:2"/>`;
  s += `<g data-tip="${esc(`k(${TSTAR.toFixed(4)}) = 0: the turning point`)}"><circle cx="${f.sx(TSTAR)}" cy="${f.sy(0)}" r="8" fill="transparent"/><circle cx="${f.sx(TSTAR)}" cy="${f.sy(0)}" r="4" style="fill:var(--ink);stroke:var(--panel);stroke-width:1.5"/></g>`;
  s += `<text x="${f.sx(TSTAR) + 8}" y="${f.sy(0) + 16}" class="lbl">k = 0 at t ≈ ${TSTAR.toFixed(2)}</text>`;
  for (const q of STILL){ const L = Math.log(q.p); if (L > hi * 1.15 + 0.1) continue;
    s += `<line x1="${m.l}" x2="${W1 - m.r}" y1="${f.sy(L)}" y2="${f.sy(L)}" style="stroke:var(--muted);stroke-dasharray:3 4"/><text x="${m.l + 4}" y="${f.sy(L) - 4}" class="lbl muted" style="font-size:10.5px">log ${q.p}</text>`;
    if (q.t <= TT) s += `<g data-tip="${esc(`θ′ = log ${q.p} at t = ${q.t.toFixed(3)} (2π·${q.p}² = ${(TAU * q.p * q.p).toFixed(3)}): the arrow of ${q.p} stands still`)}"><circle cx="${f.sx(q.t)}" cy="${f.sy(L)}" r="9" fill="transparent"/><rect x="${f.sx(q.t) - 4}" y="${f.sy(L) - 4}" width="8" height="8" rx="1.5" style="fill:var(--ink);stroke:var(--panel);stroke-width:1.5"/></g>`; }
  s += `<text x="${f.sx(0) + 6}" y="${f.sy(SK[0] / 2) + 14}" class="lbl muted">k(0)/2 = ${(SK[0] / 2).toFixed(3)}</text>`;
  b1.innerHTML = s + '</svg>';
  crosshair(b1, W1, m, [0, TT], t => { const k = kArch(t); return `t = ${t.toFixed(2)}<br>k(t) = ${k.toFixed(4)}<br>θ′ = k/2 = ${(k / 2).toFixed(4)}: ${k < 0 ? 'backward' : 'forward'}`; });
  // principal and continuous
  const b2 = $('c-ph'); let l2 = 0, h2 = 0; for (let i = 0; i <= n; i += 5){ l2 = Math.min(l2, STH[i], SRS[i]); h2 = Math.max(h2, STH[i], SRS[i]); }
  const g2 = frame(W1, H1, m, [0, TT], [l2 - 1, h2 + 1], {xlab: 't'});
  let t2 = `<svg viewBox="0 0 ${W1} ${H1}">` + g2.s, d = '', pen = false;
  for (let i = 0; i <= n; i++){ const X = g2.sx(ST[i]).toFixed(1), Y = g2.sy(SRS[i]).toFixed(1); d += (pen && Math.abs(SRS[i] - SRS[i - 1]) < Math.PI ? 'L' : 'M') + X + ',' + Y; pen = true; }
  t2 += `<path d="${d}" style="fill:none;stroke:var(--arch);stroke-width:1.5"/>`;
  t2 += `<path d="${path(pts(0, n, STH, 1), g2.sx, g2.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/>`;
  for (const j of JUMPS){ if (j > TT) break; const X = g2.sx(j);
    t2 += `<g data-tip="${esc(`t = ${j.toFixed(3)}: Γ(¼ + it/2) on the negative real axis, outside the slit plane; the principal arg jumps by 2π and rsTheta_hasDerivAt does not apply`)}"><rect x="${X - 4}" y="${H1 - m.b - 12}" width="8" height="12" fill="transparent"/><line x1="${X}" x2="${X}" y1="${H1 - m.b - 7}" y2="${H1 - m.b}" style="stroke:var(--arch);stroke-width:1.5"/></g>`; }
  b2.innerHTML = t2 + '</svg>';
  crosshair(b2, W1, m, [0, TT], t => { const a = thetaC(t), b = rsTheta(t); return `t = ${t.toFixed(2)}<br>θ = ${a.toFixed(4)}<br>rsTheta = ${b.toFixed(4)}<br>difference = ${Math.round((a - b) / TAU)} · 2π`; });
  // the count
  const b3 = $('c-cnt'), W3 = Math.max(280, b3.clientWidth), H3 = 220, m3 = {l: 40, r: 12, t: 10, b: 30};
  const nz = N0(TT), f3 = frame(W3, H3, m3, [0, TT], [Math.min(-0.5, THMIN / Math.PI + 0.8), Math.max(nz, thetaC(TT) / Math.PI + 1) * 1.08 + 0.5], {xlab: 'T'});
  const st = [[0, 0]]; ZEROS.forEach((g, k) => { if (g > TT) return; st.push([g, k]); st.push([g, k + 1]); }); st.push([TT, nz]);
  let t3 = `<svg viewBox="0 0 ${W3} ${H3}">` + f3.s;
  for (const g of GRAM){ if (g.t > TT) break; if (g.back) continue; const X = f3.sx(g.t);
    t3 += `<g data-tip="${esc(`Gram point g<sub>${sup(g.n)}</sub> = ${g.t.toFixed(4)}: θ/π + 1 = ${g.n + 1}`)}"><rect x="${X - 4}" y="${H3 - m3.b - 12}" width="8" height="12" fill="transparent"/><line x1="${X}" x2="${X}" y1="${H3 - m3.b - 8}" y2="${H3 - m3.b}" style="stroke:var(--ink);stroke-width:1.5"/></g>`; }
  t3 += `<path d="${path(pts(0, n, STH, 1 / Math.PI).map(p => [p[0], p[1] + 1]), f3.sx, f3.sy)}" style="fill:none;stroke:var(--arch);stroke-width:2;stroke-dasharray:5 4"/>`;
  t3 += `<path d="${path(st, f3.sx, f3.sy)}" style="fill:none;stroke:var(--zero);stroke-width:2"/>`;
  b3.innerHTML = t3 + '</svg>';
  crosshair(b3, W3, m3, [0, TT], T => { const gs = GRAM.filter(g => !g.back && g.t <= T); const last = gs.length ? gs[gs.length - 1] : null;
    return `T = ${T.toFixed(2)}<br>N₀(T) = ${N0(T)}<br>θ(T)/π + 1 = ${(thetaC(T) / Math.PI + 1).toFixed(3)}` + (last ? `<br>last Gram point g<sub>${sup(last.n)}</sub> = ${last.t.toFixed(3)}` : ''); });
  // Gram intervals with exactly one zero
  const G = GRAM.filter(g => !g.back && g.t <= TT); let one = 0; for (let i = 0; i + 1 < G.length; i++){ const c = ZEROS.filter(z => z >= G[i].t && z < G[i + 1].t).length; if (c === 1) one++; }
  $('cnt-cap').textContent = `T from 0 to ${TT.toFixed(1)}; ${Math.max(0, G.length - 1)} whole Gram intervals [gₙ, gₙ₊₁), ${one} of them with exactly one zero`;
  $('ph-note').innerHTML = `The ticks on the right-hand chart are the points where Γ(¼ + it/2) lies on the negative real axis: the principal arg jumps there, and
    that is the only place the hypothesis of ${ref('RH.Thesis.Kerr.rsTheta_hasDerivAt')} fails. Between two ticks rsTheta and the counting θ differ by the same
    whole number of turns, as ${ref('RH.Counting.B.theta_eq_rsTheta_add_int')} says. The count chart uses the exact phase from Γ, so it starts at t = 0: θ/π + 1 begins at 1
    and dips to ${(THMIN / Math.PI + 1).toFixed(3)} on the backward stretch before the first zero at ${ZEROS[0].toFixed(4)}.`; }

// ---------- section 3: all or nothing ----------
const PR = [...new Set(D.B.map(r => r.P))].sort((a, b) => a - b);
const isPrime = n => { if (n < 2) return false; for (let q = 2; q * q <= n; q++) if (n % q === 0) return false; return true; };
const primesBelow = x => { const o = []; for (let p = 2; p < x; p++) if (isPrime(p)) o.push(p); return o; };
const ROWS = D.A.map(a => { const cells = D.B.filter(r => Math.abs(r.x - a.x) < 1e-9).sort((p, q) => p.P - q.P).map(r => ({P: r.P, l: r.l}));
  const cellOnly = !cells.length; if (cellOnly) cells.push({P: 5, l: a.l});
  cells.forEach((c, i) => { c.complete = i === cells.length - 1; c.prev = i ? cells[i - 1] : null; c.worse = !!c.prev && c.l < c.prev.l; c.holds = c.l >= -1e-9; });
  return {x: a.x, cells, cellOnly, below: primesBelow(a.x)}; });
let SEL = ROWS.length - 1;
const fmtL = v => Math.abs(v) < 1e-3 ? sup(fmtE(v, 1)) : sup(v.toFixed(3));
function cellTip(r, c){ const S = r.cellOnly ? '{2, 3, 5}' : `primes ≤ ${c.P}`, miss = r.below.filter(p => p > c.P);
  let h = `x = ${r.x.toFixed(2)}, S = ${S}<br>λ<sub>free</sub> = ${fmtL(c.l)}`;
  h += r.cellOnly ? '<br>every prime below x is in {2, 3, 5}: this is ζ\'s own comb' : c.complete ? '<br>the complete set: ζ\'s own comb' : `<br>missing: ${miss.join(', ')}`;
  if (c.prev) h += `<br>adding ${c.P}: ${fmtL(c.prev.l)} → ${fmtL(c.l)}${c.worse ? ', lower' : ''}`;
  return h; }
function renderHeat(){
  const box = $('c-heat'), W = Math.max(320, box.clientWidth), lw = 84, top = 26, ch = 30, gap = 2, cw = (W - lw - 4) / PR.length, H = top + ROWS.length * (ch + gap) + 4;
  const neg = hex('--div-neg'), mid = hex('--div-mid'), pos = hex('--div-pos'), lmax = Math.log10(1.4);
  const fill = c => c.holds ? mix(mid, pos, 0.85) : mix(mid, neg, Math.max(0.16, Math.min(1, (Math.log10(-c.l) + 6) / (lmax + 6))));
  $('ramp').style.background = `linear-gradient(90deg, ${mix(mid, neg, 0.16)}, ${mix(mid, neg, 1)})`;
  let s = `<svg viewBox="0 0 ${W} ${H}">`;
  PR.forEach((p, j) => s += `<text x="${(lw + (j + 0.5) * cw).toFixed(1)}" y="${top - 9}" text-anchor="middle" class="lbl muted" style="font-size:11px">${j ? '+' : 'P = '}${p}</text>`);
  ROWS.forEach((r, i) => { const y = top + i * (ch + gap), sel = i === SEL;
    s += `<g style="cursor:pointer" data-row="${i}"><rect x="0" y="${y}" width="${lw - 4}" height="${ch}" rx="6" style="fill:${sel ? 'var(--soft)' : 'transparent'}"/>
      <text x="8" y="${y + ch / 2 + 4}" class="lbl" style="font-weight:${sel ? 700 : 500}">x = ${r.x.toFixed(2)}</text></g>`;
    PR.forEach((p, j) => { const c = r.cells.find(c => c.P === p), X = lw + j * cw;
      if (!c){ if (p < r.x) return; s += `<rect x="${X + 1}" y="${y + 1}" width="${cw - gap - 2}" height="${ch - 2}" rx="4" style="fill:none;stroke:var(--line);stroke-dasharray:2 3"/>`; return; }
      s += `<g data-row="${i}" data-tip="${esc(cellTip(r, c))}" style="cursor:pointer"><rect x="${X}" y="${y}" width="${cw - gap}" height="${ch}" rx="4" style="fill:${fill(c)}"/>`;
      if (c.complete || c.worse){ const gx = X + (cw - gap) / 2, gy = y + ch / 2; s += `<circle cx="${gx}" cy="${gy}" r="8.5" style="fill:var(--panel)"/><text x="${gx}" y="${gy + (c.complete ? 4.5 : 3.5)}" text-anchor="middle" class="lbl" style="font-size:${c.complete ? 12.5 : 10}px;font-weight:650">${c.complete ? 'ζ' : '▼'}</text>`; }
      s += '</g>'; }); });
  box.innerHTML = s + '</svg>';
  box.querySelectorAll('[data-row]').forEach(el => el.addEventListener('click', () => { SEL = +el.getAttribute('data-row'); renderHeat(); renderLine(); }));
  // the table view
  let t = '<table class="data"><tr><th>x</th>' + PR.map(p => `<th>P = ${p}</th>`).join('') + '</tr>';
  for (const r of ROWS) t += `<tr><th>${r.x.toFixed(2)}</th>` + PR.map(p => { const c = r.cells.find(c => c.P === p); return `<td${c && c.complete ? ' style="font-weight:700"' : ''}>${c ? fmtL(c.l) : ''}</td>`; }).join('') + '</tr>';
  $('heat-table').innerHTML = t + '</table><p class="note">P = 5 on the rows x = 2.99 and 4.48 is the cell {2, 3, 5}, which there already contains every prime below x. Bold: the complete set.</p>'; }
function renderLine(){
  const r = ROWS[SEL], box = $('c-line'), W = Math.max(280, box.clientWidth), H = 240, m = {l: 48, r: 14, t: 18, b: 32}, n = r.cells.length;
  $('line-h').innerHTML = `x = ${r.x.toFixed(2)}: ${r.cellOnly ? 'the cell is already complete' : `from {2, 3, 5} to every prime below x`}`;
  const lo = Math.min(-0.05, ...r.cells.map(c => c.l)) * 1.15, f = frame(W, H, m, [-0.5, Math.max(0.5, n - 0.5)], [lo, Math.max(0.12, -lo * 0.12)], {xt: r.cells.map((c, i) => i), xfmt: i => (i ? '+' : '') + r.cells[i].P, xlab: 'prime added'});
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s;
  s += `<path d="${path(r.cells.map((c, i) => [i, c.l]), f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/>`;
  r.cells.forEach((c, i) => { const X = f.sx(i), Y = f.sy(c.l);
    s += `<g data-tip="${esc(cellTip(r, c))}"><circle cx="${X}" cy="${Y}" r="10" fill="transparent"/><circle cx="${X}" cy="${Y}" r="4.5" style="fill:${c.holds ? 'var(--div-pos)' : 'var(--div-neg)'};stroke:var(--panel);stroke-width:2"/></g>`;
    if (c.worse) s += `<text x="${X}" y="${Y + 18}" text-anchor="middle" class="lbl" style="font-size:10.5px">▼ +${c.P}</text>`;
    if (c.complete) s += `<text x="${X - 6}" y="${Y - 10}" text-anchor="end" class="lbl" style="font-size:11px">ζ: ${fmtL(c.l)}</text>`; });
  const pen = r.cells.length > 1 ? r.cells[r.cells.length - 2] : null;
  if (pen && !pen.holds){ const i = r.cells.length - 2; s += `<text x="${f.sx(i) - 8}" y="${f.sy(pen.l) + 20}" text-anchor="end" class="lbl" style="font-size:11px">one prime short: ${fmtL(pen.l)}</text>`; }
  box.innerHTML = s + '</svg>'; }
function renderAllText(){
  $('recpath').textContent = D.rec;
  $('all-lede').innerHTML = `The receipt <span class="mono">kerr_235</span> (2026-10-31) asked whether a Kerr cell made of the places ∞, 2, 3, 5 is photon-free positive at every
    level, with the other primes then added one at a time. For a set S of primes the prime comb keeps Λ(n) only at powers of primes in S, and λ<sub>free</sub> is the least
    eigenvalue of the photon-free form at level x (receipt photon_norm's harness). Verdict: <span class="mono">${esc(D.verdict || '—')}</span>.`;
  const worse = []; ROWS.forEach(r => r.cells.forEach(c => { if (c.worse) worse.push(`+${c.P} at x = ${r.x.toFixed(2)} (${fmtL(c.prev.l)} → ${fmtL(c.l)})`); }));
  const last = ROWS[ROWS.length - 1], pen = last.cells[last.cells.length - 2];
  $('all-facts').innerHTML = `<div><b>What the table says</b></div><ul>
    <li><b>All or nothing.</b> At each level positivity holds for the complete set of primes below x and for no smaller initial set. One prime short still costs a definite
      amount: at x = ${last.x.toFixed(2)}, S = primes ≤ ${pen.P} (only ${last.below.filter(p => p > pen.P).join(', ')} missing) gives ${fmtL(pen.l)}.</li>
    <li><b>Not monotone.</b> Adding a prime can lower λ<sub>free</sub>: ${worse.join('; ')}.</li>
    <li>So positivity at a level is not built prime by prime. The step ${ref('RH.Stitch.TransferStep.widen_core')}, closed on 13 December, climbs by levels instead, from PFLevel n,
      whose comb has every prime up to n.</li></ul>
    <div><b>What it did not test.</b> The receipt's scope note (added after Tom: "one kerr holds all the primes together") says this run tests the prime-by-prime
      reading, which the thesis itself excludes. It does not test the Kerr packing wave: one coherent wave over every tooth n &lt; P, summed before squaring, in two
      orientations with shares P/(P + n) and n/(P + n). The all-or-nothing finding is consistent with that picture; the verdict stands for the reading tested.</div>
    <p class="note">RESULTS.md's reading calls the x = 54.60, P = 47 entry "47 missing"; that set is the primes ≤ 47, so the one prime missing is 53.</p>`; }

// ---------- wiring ----------
let raf = 0;
$('ts').addEventListener('input', e => { TT = +e.target.value; cancelAnimationFrame(raf); raf = requestAnimationFrame(() => { renderSpiral(); renderTurn(); renderZP(); renderPhase(); }); });
$('us').addEventListener('input', e => { cancelAnimationFrame(PLAY); U = +e.target.value; renderTurn(); });
$('play').addEventListener('click', () => { cancelAnimationFrame(PLAY); const u0 = U > 0.995 ? 0 : U, t0 = performance.now(), dur = 2600 * (1 - u0);
  const step = now => { const a = Math.min(1, (now - t0) / dur); U = u0 + (1 - u0) * (0.5 - 0.5 * Math.cos(Math.PI * a)); $('us').value = U; renderTurn(); if (a < 1) PLAY = requestAnimationFrame(step); else { U = 1; $('us').value = 1; renderTurn(); } };
  PLAY = requestAnimationFrame(step); });
$('as').addEventListener('input', e => { cancelAnimationFrame(APLAY); $('aplay').textContent = 'Play'; TA = +e.target.value; renderArrows(); });
$('amode').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { AMODE = b.dataset.m; $('amode').querySelectorAll('button').forEach(x => x.classList.toggle('on', x === b)); renderArrows(); }));
$('anext').addEventListener('click', () => { cancelAnimationFrame(APLAY); $('aplay').textContent = 'Play'; const z = ZEROS.find(g => g > TA + 1e-4); if (z && z <= 170){ TA = z; $('as').value = z; renderArrows(); } });
$('aplay').addEventListener('click', () => { if ($('aplay').textContent === 'Pause'){ cancelAnimationFrame(APLAY); $('aplay').textContent = 'Play'; return; }
  $('aplay').textContent = 'Pause'; if (TA >= 169.9) TA = 0; let last = performance.now();
  const step = now => { TA = Math.min(170, TA + (now - last) / 1000 * 1.2); last = now; $('as').value = TA; renderArrows(); if (TA < 170) APLAY = requestAnimationFrame(step); else $('aplay').textContent = 'Play'; };
  APLAY = requestAnimationFrame(step); });
// ---------- the Kerr factor across dimensions ----------
let DKD = 1, DKU = 0, DKANIM = 0, DKLOOP = false, DKPLAY = 0;
const kD = (D, t) => digammaRe(D / 4, t / 2) - LNPI;
const DSTAR = (() => { let a = 1, b = 32; for (let i = 0; i < 60; i++){ const m = (a + b) / 2; if (kD(m, 0) < 0) a = m; else b = m; } return (a + b) / 2; })();
function dkTstar(D){ if (kD(D, 0) >= 0) return null; let a = 0, b = 60; for (let i = 0; i < 60; i++){ const m = (a + b) / 2; if (kD(D, m) < 0) a = m; else b = m; } return (a + b) / 2; }
function dkFourier(D, x){ // c_D ∫ |Γ(D/4 + it/2)|² cos(xt) dt, c_D = 2^{D/2−1}/(2π Γ(D/2)); should equal sech(x)^{D/2}
  const lg0 = lgam(D / 2, 0)[0], h = 0.01, T = 160; let s = 0; for (let i = 0; i <= T / h; i++){ const t = i * h, w = (i === 0 ? 0.5 : 1); s += w * Math.exp(2 * lgam(D / 4, t / 2)[0]) * Math.cos(x * t); }
  return 2 * s * h * Math.exp((D / 2 - 1) * Math.log(2) - Math.log(TAU) - lg0); }
function renderDkFacts(){
  $('dk-facts').innerHTML = `<div>${ref('RH.BerryKeating.Plancherel.throat_spectral_gamma')}: 1/√cosh x = (√2/(4π√π))∫|Γ(¼ + it/2)|² cos(xt) dt, the D = 1 throat and its spectrum, the Kerr factor's size.
      ${ref('RH.Thesis.Throat.throatN')} and ${ref('RH.Thesis.Throat.throatN_pair')}: the throat of the D-dimensional Gaussian is ⟨ξ_D|U_x|ξ_D⟩ = (1/√cosh x)<sup>D</sup> = sech(x)<sup>D/2</sup>; ${ref('RH.Thesis.Throat.throatN_posDef')}: it is positive-definite in every dimension.</div>
    <div>${ref('RH.Thesis.Kerr.gammaFactor_polar')} and ${ref('RH.Thesis.Kerr.rsTheta_hasDerivAt')}: at D = 1 the factor is √throat·e<sup>i(θ + (t/2) log π)</sup> and θ′ = k/2. ${ref('RH.FoldOrbits.rungDefinite_iff_completed')}: a rung's completed spectrum
      (2π)<sup>−w</sup>Γ(w)·ζ(w)ζ(w − D/2 + 1) is read on its corner line w = D/4 + it, where its Γ-factor is the dimension-D Kerr factor. The Fourier pair for general D is the classical
      ∫sech(x)<sup>a</sup>e<sup>ixt</sup>dx = 2<sup>a−1</sup>|Γ((a + it)/2)|²/Γ(a) with a = D/2, checked numerically below; at D = 1 it is the sealed statement.</div>`; }
function renderDk(){
  $('dkdv').textContent = DKD.toFixed(2);
  $('dkseg').innerHTML = [1, 2, 4, 8, 16, 24, 32].map(d => `<button type="button" class="${Math.abs(DKD - d) < 0.01 ? 'on' : ''}" data-d="${d}">${d}</button>`).join('');
  $('dkseg').querySelectorAll('button').forEach(b => b.onclick = () => { cancelAnimationFrame(DKPLAY); DKD = +b.dataset.d; $('dkd').value = DKD; renderDk(); });
  const D = DKD, T = 40, N = 1600, l0 = lgam(D / 4, 0)[0], ts = TAU, tstar = dkTstar(D);
  const pt = t => { const [lr, li] = lgam(D / 4, t / 2); return [l0 - lr, li - t / 2 * LNPI]; };   // radius, angle θ_D(t)
  const box = $('c-dkspiral'), W = Math.max(280, Math.min(box.clientWidth, 560)), H = W, c = W / 2, rmax = l0 - lgam(D / 4, T / 2)[0], sc = (W / 2 - 16) / rmax;
  const XY = (rho, th) => [c + sc * rho * Math.cos(th), c - sc * rho * Math.sin(th) * (1 - 2 * DKU)];
  const seg = (t0, t1, col, w, op) => { let d = ''; for (let i = 0; i <= N / 2; i++){ const t = t0 + (t1 - t0) * i / (N / 2), [rho, th] = pt(t), [x, y] = XY(rho, th); d += (i ? 'L' : 'M') + x.toFixed(1) + ',' + y.toFixed(1); } return `<path d="${d}" style="fill:none;stroke:${col};stroke-width:${w};opacity:${op}"/>`; };
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto"><line x1="8" x2="${W - 8}" y1="${c}" y2="${c}" style="stroke:var(--muted);stroke-dasharray:2 4;opacity:.6"/>`;
  s += seg(0, -T, 'var(--muted)', 1.2, 0.55);
  if (tstar){ s += seg(0, tstar, 'var(--div-neg)', 2, 1); s += seg(tstar, T, 'var(--arch)', 1.5, 1); } else s += seg(0, T, 'var(--arch)', 1.5, 1);
  s += `<circle cx="${c}" cy="${c}" r="3" style="fill:var(--ink)"/>`;
  if (DKU > 0.001) s += `<text x="10" y="18" class="lbl" style="font-weight:650">t ↦ −t: ${(100 * DKU).toFixed(0)}% of the way${Math.abs(DKU - 0.5) < 0.03 ? ': flat on the axis, the two branches meet' : ''}</text>`;
  box.innerHTML = s + '</svg>';
  $('dk-cap').textContent = `D = ${D.toFixed(2)}: angle θ_D(t) = arg Γ(D/4 + it/2) − (t/2) log π, distance ln|Γ(D/4)| − ln|Γ(D/4 + it/2)|` + (tstar ? `; backward until t = ${tstar.toFixed(3)}` : '; no backward stretch');
  // k_D(0) against D
  const b2 = $('c-dkk0'), W2 = Math.max(260, b2.clientWidth), H2 = 170, m = {l: 40, r: 12, t: 10, b: 28}, f = frame(W2, H2, m, [1, 32], [-5.6, 1.6], {xt: [1, 4, 8, 16, 24, 32], xlab: 'D'});
  const kp = []; for (let i = 0; i <= 200; i++){ const d = 1 + 31 * i / 200; kp.push([d, kD(d, 0)]); }
  let t2 = `<svg viewBox="0 0 ${W2} ${H2}">` + f.s + `<path d="${path(kp, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.8"/>`;
  t2 += `<circle cx="${f.sx(DSTAR)}" cy="${f.sy(0)}" r="4" style="fill:var(--ink)"/><text x="${f.sx(DSTAR) + 6}" y="${f.sy(0) - 6}" class="lbl halo" style="font-size:11px">D* = ${DSTAR.toFixed(3)}</text>`;
  t2 += `<circle cx="${f.sx(D)}" cy="${f.sy(kD(D, 0))}" r="5.5" style="fill:var(--arch);stroke:var(--panel);stroke-width:1.5"/>`;
  b2.innerHTML = t2 + '</svg>';
  // throat in t
  const b3 = $('c-dkthroat'), W3 = Math.max(260, b3.clientWidth), H3 = 210, m3 = {l: 44, r: 12, t: 10, b: 28}, f3 = frame(W3, H3, m3, [0, T], [-30, 0.5], {xlab: 't', yt: [-30, -20, -10, 0]});
  const thr = (d, t) => 2 * (lgam(d / 4, t / 2)[0] - lgam(d / 4, 0)[0]) / Math.LN10, p1 = [], pd = [];
  for (let i = 0; i <= 200; i++){ const t = T * i / 200; p1.push([t, Math.max(-30, thr(1, t))]); pd.push([t, Math.max(-30, thr(D, t))]); }
  let t3 = `<svg viewBox="0 0 ${W3} ${H3}">` + f3.s.replace(/text-anchor="end">(−?\d+)<\/text>/g, (mm, v) => 'text-anchor="end">10<tspan baseline-shift="super" font-size="8">' + v + '</tspan></text>');
  t3 += `<path d="${path(p1, f3.sx, f3.sy)}" style="fill:none;stroke:var(--muted);stroke-width:1.4;stroke-dasharray:5 4"/><path d="${path(pd, f3.sx, f3.sy)}" style="fill:none;stroke:var(--arch);stroke-width:2"/>`;
  b3.innerHTML = t3 + '</svg>';
  // throat in x
  const b4 = $('c-dkx'), W4 = Math.max(260, b4.clientWidth), f4 = frame(W4, H3, m3, [-4, 4], [0, 1.05], {xlab: 'x'}), q1 = [], qd = [];
  for (let i = 0; i <= 200; i++){ const x = -4 + 8 * i / 200; q1.push([x, Math.pow(1 / Math.cosh(x), 0.5)]); qd.push([x, Math.pow(1 / Math.cosh(x), D / 2)]); }
  b4.innerHTML = `<svg viewBox="0 0 ${W4} ${H3}">` + f4.s + `<path d="${path(q1, f4.sx, f4.sy)}" style="fill:none;stroke:var(--muted);stroke-width:1.4;stroke-dasharray:5 4"/><path d="${path(qd, f4.sx, f4.sy)}" style="fill:none;stroke:var(--arch);stroke-width:2"/></svg>`;
  const fx = dkFourier(D, 0.7), ex = Math.pow(1 / Math.cosh(0.7), D / 2), thmin = tstar ? pt(tstar)[1] : 0;
  $('dk-stats').innerHTML = [[D.toFixed(2), 'dimension D'], [tstar ? tstar.toFixed(3) : 'none', 'end of the backward stretch t*_D'], [tstar ? thmin.toFixed(3) : '—', 'θ_D at its lowest'],
    [kD(D, 0).toFixed(3), 'k_D(0) = ψ(D/4) − log π'], [Math.abs(fx - ex).toExponential(1), 'Fourier check at x = 0.7: |c_D∫|Γ|²cos − sech^(D/2)|']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('dk-note').innerHTML = `What changes with D: the factor's size falls more slowly (the t-throat widens) while the x-throat sech(x)<sup>D/2</sup> narrows, as a Fourier pair must; and the backward stretch, which at D = 1
    runs to t = 6.29, shortens until it vanishes at D* = ${DSTAR.toFixed(3)}, where ψ(D/4) = log π. What the flip does: Γ(D/4 − it/2) is the conjugate of Γ(D/4 + it/2), so the t ≤ 0 branch is the mirror image of the
    t ≥ 0 one; <b>Flip</b> folds one onto the other through the real axis, reversing the turning direction, while both throat charts stay put. The dimensions where this matters on the other pages: 8 (E8),
    16 (D16⁺), 24 (Leech), 32; D = 1 is ζ's own factor.`; }
$('dkd').addEventListener('input', e => { cancelAnimationFrame(DKPLAY); DKD = +e.target.value; renderDk(); });
$('dkplay').addEventListener('click', () => { cancelAnimationFrame(DKPLAY); const t0 = performance.now(); let last = 0;
  const step = now => { const a = Math.min(1, (now - t0) / 14000), e = 0.5 - 0.5 * Math.cos(2 * Math.PI * a); if (now - last > 40 || a === 1){ last = now; DKD = 1 + 31 * e; $('dkd').value = DKD; renderDk(); } if (a < 1) DKPLAY = requestAnimationFrame(step); };
  DKPLAY = requestAnimationFrame(step); });
const dkStop = () => { if (DKLOOP){ DKLOOP = false; $('dkloop').textContent = 'Keep flipping'; $('dkloop').classList.remove('on'); } cancelAnimationFrame(DKANIM); };
$('dkflip').addEventListener('click', () => { dkStop(); const from = DKU > 0.5 ? 1 : 0, to = 1 - from, t0 = performance.now(); let last = 0;
  const step = now => { const a = Math.min(1, (now - t0) / 2000); if (now - last > 30 || a === 1){ last = now; DKU = from + (to - from) * (0.5 - 0.5 * Math.cos(Math.PI * a)); renderDk(); } if (a < 1) DKANIM = requestAnimationFrame(step); };
  DKANIM = requestAnimationFrame(step); });
$('dkloop').addEventListener('click', () => { const on = !DKLOOP; dkStop(); if (!on) return; DKLOOP = true; $('dkloop').textContent = 'Stop flipping'; $('dkloop').classList.add('on');
  const t0 = performance.now() - Math.acos(1 - 2 * DKU) / Math.PI * 2000; let last = 0;
  const step = now => { if (now - last > 33){ last = now; DKU = 0.5 - 0.5 * Math.cos(Math.PI * (now - t0) / 2000); renderDk(); } if (DKLOOP) DKANIM = requestAnimationFrame(step); };
  DKANIM = requestAnimationFrame(step); });

// ---------- the throat in 3D ----------
const T3 = {D: 2, yaw: 0.7, pitch: 0.38, spin: true, a: -0.55, b: 0.3, u: 0, loop: false, drag: null, raf: 0, dirty: true, t0: 0, run: 0};
const T3R = 4;                                                       // the mouths are drawn out to radius 4
const t3X = D => Math.acosh(Math.pow(T3R, 2 / D));                   // half-length where cosh(x)^{D/2} = 4
function t3hex(v){ v = getComputedStyle(document.documentElement).getPropertyValue(v).trim(); return [1, 3, 5].map(i => parseInt(v.slice(i, i + 2), 16)); }
function t3col(o, al){ const a = t3hex('--arch'), b = t3hex('--div-neg'); return `rgba(${a.map((c, i) => Math.round(c + (b[i] - c) * o)).join(',')},${al})`; }
function drawT3(){
  const wrap = $('w-t3'), W = Math.max(280, Math.min(wrap.clientWidth, 760)), H = Math.round(W * 0.6), dpr = window.devicePixelRatio || 1, cv = $('c-t3');
  if (cv.width !== Math.round(W * dpr) || cv.height !== Math.round(H * dpr)){ cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); cv.style.width = W + 'px'; cv.style.height = H + 'px'; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H);
  const D = T3.D, X = t3X(D), sc = Math.min(W / (2 * X + 2.2) , H / (2 * T3R + 1.2)) * 0.95, cy = Math.cos(T3.yaw), sy = Math.sin(T3.yaw), cp = Math.cos(T3.pitch), sp = Math.sin(T3.pitch);
  const P = (x, y, z) => { const x1 = x * cy + z * sy, z1 = -x * sy + z * cy, y1 = y * cp - z1 * sp, z2 = y * sp + z1 * cp; return [W / 2 + x1 * sc, H / 2 - y1 * sc, z2]; };
  const NX = 44, NP = 48, ring = (x, col, lw) => { const r = Math.pow(Math.cosh(x), D / 2); g.beginPath();
    for (let k = 0; k <= NP; k++){ const f = 2 * Math.PI * k / NP, p = P(x, r * Math.cos(f), r * Math.sin(f)); k ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); }
    g.strokeStyle = col; g.lineWidth = lw; g.stroke(); };
  g.lineWidth = 0.8;                                                 // meridians
  for (let k = 0; k < 16; k++){ const f = 2 * Math.PI * k / 16; g.beginPath();
    for (let i = 0; i <= NX; i++){ const x = -X + 2 * X * i / NX, r = Math.pow(Math.cosh(x), D / 2), p = P(x, r * Math.cos(f), r * Math.sin(f)); i ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); }
    g.strokeStyle = 'rgba(128,128,128,0.28)'; g.stroke(); }
  for (let i = 0; i <= NX; i++){ const x = -X + 2 * X * i / NX; ring(x, t3col(Math.pow(1 / Math.cosh(x), D / 2), 0.75), 1); }
  const e = 0.5 - 0.5 * Math.cos(Math.PI * T3.u), mv = v => v * (1 - 2 * e);   // the flip x ↦ −x, animated: a ↦ −a through the waist
  const xa = mv(T3.a) * X, xb = mv(T3.b) * X;
  ring(xa, getComputedStyle(document.documentElement).getPropertyValue('--zero').trim(), 3); ring(xb, getComputedStyle(document.documentElement).getPropertyValue('--ink').trim(), 3);
  const pa = P(xa, Math.pow(Math.cosh(xa), D / 2) + 0.35, 0), pb = P(xb, Math.pow(Math.cosh(xb), D / 2) + 0.35, 0);
  g.font = '12px ' + getComputedStyle(document.body).fontFamily; g.fillStyle = getComputedStyle(document.documentElement).getPropertyValue('--ink').trim();
  g.fillText('a', pa[0] - 3, pa[1]); g.fillText('b', pb[0] - 3, pb[1]);
  const ov = Math.pow(1 / Math.cosh(xa - xb), D / 2);
  $('t3dv').textContent = D.toFixed(2); $('t3av').textContent = (mv(T3.a)).toFixed(2); $('t3bv').textContent = (mv(T3.b)).toFixed(2);
  $('t3-stats').innerHTML = [[ov.toFixed(5), 'overlap of the dilations by a and b: sech(a − b)^{D/2}'], ['1', 'waist radius, at x = 0'],
    [X.toFixed(3), 'half-length shown, where the radius reaches 4'], [(xa - xb).toFixed(3), 'a − b (the flip changes its sign, not the overlap)']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('t3-note').innerHTML = (Math.abs(D - 2) < 0.03 ? 'D = 2: the surface is the catenoid r = cosh x. ' : '') + `Every overlap sech(x<sub>i</sub> − x<sub>j</sub>)<sup>D/2</sup> between rings makes a positive semidefinite matrix (throat_posDef); its Fourier transform is the t-throat |Γ(¼ + it/2)|² at D = 1 (throat_spectral_gamma). The surface is a picture of that function, drawn in this browser.`;
}
function t3Loop(now){ if (!document.hidden){ if (T3.spin && !T3.drag){ T3.yaw += 0.004; T3.dirty = true; }
    if (T3.loop){ const c = ((now - T3.t0) / 1600) % 2; T3.u = c > 1 ? 2 - c : c; T3.dirty = true; }
    if (T3.dirty){ drawT3(); $('t3u').value = T3.u; $('t3uv').textContent = Math.round(100 * T3.u) + '%'; T3.dirty = false; } } T3.raf = requestAnimationFrame(t3Loop); }
function t3Flip(){ T3.loop = false; $('t3loop').textContent = 'Keep flipping'; const from = T3.u, to = from > 0.5 ? 0 : 1, t0 = performance.now(), id = ++T3.run;
  const step = now => { if (id !== T3.run) return; const a = Math.min(1, (now - t0) / 1600); T3.u = from + (to - from) * a; T3.dirty = true; if (a < 1) requestAnimationFrame(step); }; requestAnimationFrame(step); }
function renderT3Facts(){
  $('t3-facts').innerHTML = [
    ['The overlap of ξ with its dilation by x is 1/√cosh x', ['RH.Thesis.Throat.throat', 'RH.Counting.A.throat_eq_thermal']],
    ['In D dimensions the dilations by a and b overlap by (1/√cosh(a − b))^D = sech(a − b)^{D/2}', ['RH.Thesis.Throat.throatN', 'RH.Thesis.Throat.throatN_pair']],
    ['The overlaps make positive semidefinite matrices; 1/√cosh x is the Fourier transform of |Γ(¼ + it/2)|²', ['RH.Thesis.Throat.throatN_posDef', 'RH.BerryKeating.Plancherel.throat_spectral_gamma']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(ref).join(' · ')}</div>`).join('');
}
$('t3d').addEventListener('input', e => { T3.D = +e.target.value; T3.dirty = true; });
$('t3a').addEventListener('input', e => { T3.a = +e.target.value; T3.u = 0; T3.dirty = true; });
$('t3b').addEventListener('input', e => { T3.b = +e.target.value; T3.u = 0; T3.dirty = true; });
$('t3flip').addEventListener('click', t3Flip);
$('t3u').addEventListener('input', e => { T3.run++; T3.loop = false; $('t3loop').textContent = 'Keep flipping'; T3.u = +e.target.value; T3.dirty = true; });
$('t3loop').addEventListener('click', () => { T3.loop = !T3.loop; $('t3loop').textContent = T3.loop ? 'Stop flipping' : 'Keep flipping'; T3.t0 = performance.now() - T3.u * 1600; });
$('t3spin').addEventListener('click', () => { T3.spin = !T3.spin; $('t3spin').textContent = T3.spin ? 'Stop spinning' : 'Spin'; });
$('c-t3').addEventListener('pointerdown', e => { T3.drag = {x: e.clientX, y: e.clientY, yaw: T3.yaw, pitch: T3.pitch}; e.target.setPointerCapture(e.pointerId); e.target.style.cursor = 'grabbing'; });
$('c-t3').addEventListener('pointermove', e => { if (!T3.drag) return; T3.yaw = T3.drag.yaw + (e.clientX - T3.drag.x) * 0.01; T3.pitch = Math.max(-1.4, Math.min(1.4, T3.drag.pitch + (e.clientY - T3.drag.y) * 0.01)); T3.dirty = true; });
$('c-t3').addEventListener('pointerup', e => { T3.drag = null; e.target.style.cursor = 'grab'; });
renderT3Facts(); T3.raf = requestAnimationFrame(t3Loop); addEventListener('resize', () => { T3.dirty = true; });

// ---------- a Kerr hole in the fcc lattice ----------
const FM = 0.75, FA = Math.SQRT1_2, FOMEGA = r => 2 * FM * FA / (r * r * r + FA * FA * r + 2 * FM * FA * FA);   // equatorial frame dragging
const FCC = (() => { const pts = []; for (let x = -3; x <= 3; x++) for (let y = -3; y <= 3; y++) for (let z = -3; z <= 3; z++){
  const n2 = x * x + y * y + z * z; if (n2 === 0 || n2 > 8 || (x + y + z) % 2) continue; pts.push({v: [x * FA, y * FA, z * FA], shell: n2 / 2, ang: 0}); } return pts; })();
const FC = {n: 3, yaw: 0.6, pitch: 0.42, spin: true, orbit: true, u: 0, loop: false, drag: null, dirty: true, t0: 0, last: 0};
function drawFcc(now){
  const wrap = $('w-fcc'), W = Math.max(280, Math.min(wrap.clientWidth, 760)), H = Math.round(W * 0.66), dpr = window.devicePixelRatio || 1, cv = $('c-fcc');
  if (cv.width !== Math.round(W * dpr) || cv.height !== Math.round(H * dpr)){ cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); cv.style.width = W + 'px'; cv.style.height = H + 'px'; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H);
  const sc = Math.min(W, H) / 5.0, cy = Math.cos(FC.yaw), sy = Math.sin(FC.yaw), cp = Math.cos(FC.pitch), sp = Math.sin(FC.pitch);
  const P = (x, y, z) => { const x1 = x * cy + y * sy, y1 = -x * sy + y * cy, zz = z * cp - y1 * sp, d = z * sp + y1 * cp; return [W / 2 + x1 * sc, H / 2 - zz * sc, d]; };   // z is the spin axis
  const cs = getComputedStyle(document.documentElement), col = v => cs.getPropertyValue(v).trim();
  const sphere = (r, c) => { g.strokeStyle = c; g.lineWidth = 0.8;
    for (let k = 1; k < 6; k++){ const th = Math.PI * k / 6, z = r * Math.cos(th), rr = r * Math.sin(th); g.beginPath();
      for (let j = 0; j <= 48; j++){ const f = 2 * Math.PI * j / 48, p = P(rr * Math.cos(f), rr * Math.sin(f), z); j ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); } g.stroke(); }
    for (let k = 0; k < 6; k++){ const f = Math.PI * k / 6; g.beginPath();
      for (let j = 0; j <= 48; j++){ const th = 2 * Math.PI * j / 48, p = P(r * Math.sin(th) * Math.cos(f), r * Math.sin(th) * Math.sin(f), r * Math.cos(th)); j ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); } g.stroke(); } };
  sphere(0.5, 'rgba(232,123,164,0.45)'); sphere(1, 'rgba(42,120,214,0.40)');
  const a0 = P(0, 0, -2.2), a1 = P(0, 0, 2.2); g.strokeStyle = col('--muted'); g.lineWidth = 1; g.setLineDash([4, 4]); g.beginPath(); g.moveTo(a0[0], a0[1]); g.lineTo(a1[0], a1[1]); g.stroke(); g.setLineDash([]);
  const dt = FC.last ? Math.min(0.05, (now - FC.last) / 1000) : 0; FC.last = now;
  const e = 0.5 - 0.5 * Math.cos(Math.PI * FC.u), shellCol = ['#e34948', '#f0a020', '#2a9d6f', '#7c5cd6'];
  const drawn = [];
  for (const q of FCC){ if (q.shell > FC.n) continue;
    const r0 = Math.hypot(...q.v), rf = 2 * FM - r0, r = r0 + (rf - r0) * e, sgn = r / r0;   // radial flip, through the centre when 2M − r < 0
    if (FC.orbit) q.ang += FOMEGA(Math.max(Math.abs(r), 0.2)) * dt * 2.2;
    const ca = Math.cos(q.ang), sa = Math.sin(q.ang), x = (q.v[0] * ca - q.v[1] * sa) * sgn, y = (q.v[0] * sa + q.v[1] * ca) * sgn, z = q.v[2] * sgn;
    drawn.push([P(x, y, z), shellCol[q.shell - 1]]); }
  drawn.sort((a, b) => a[0][2] - b[0][2]).forEach(([p, c]) => { g.beginPath(); g.arc(p[0], p[1], 4.2, 0, 2 * Math.PI); g.fillStyle = c; g.fill(); g.strokeStyle = col('--panel'); g.lineWidth = 1; g.stroke(); });
  $('fccnv').textContent = FC.n;
  const counts = [12, 6, 24, 12].slice(0, FC.n), radii = [1, Math.SQRT2, Math.sqrt(3), 2].slice(0, FC.n);
  $('fcc-stats').innerHTML = [[counts.join(' + ') + ' = ' + counts.reduce((a, b) => a + b, 0), 'points shown, shell by shell (D3 theta coefficients)'],
    [FOMEGA(1).toFixed(4), 'ω at r₊ = 1, equal to Ω_H = 2/(3√2) = ' + (2 / (3 * Math.SQRT2)).toFixed(4)],
    [radii.map(r => (2 * FM - r).toFixed(3)).join(', '), 'shell radii after the flip r ↦ 3/2 − r (negative: through the centre)'],
    [(e * 100).toFixed(0) + '%', 'flip progress']].map(([v, l]) => `<div class="stat"><b style="font-size:15px">${v}</b><span>${l}</span></div>`).join('');
  $('fcc-note').textContent = 'The flip sends the 12 nearest neighbours from r₊ = 1 to r₋ = ½ and the inner horizon to the outer: r₋ + r₊ = 2M. Orbit speeds use the equatorial frame-dragging rate at each point\'s radius; drawn in this browser as an illustration of the rung-3 numbers.';
}
function fccLoop(now){ if (!document.hidden){ if (FC.spin && !FC.drag) FC.yaw += 0.003; if (FC.loop){ const c = ((now - FC.t0) / 1800) % 2; FC.u = c > 1 ? 2 - c : c; } drawFcc(now); } else FC.last = 0; requestAnimationFrame(fccLoop); }
function fccFlip(){ FC.loop = false; $('fccloop').textContent = 'Keep flipping'; const from = FC.u, to = from > 0.5 ? 0 : 1, t0 = performance.now();
  const step = now => { const a = Math.min(1, (now - t0) / 1800); FC.u = from + (to - from) * a; if (a < 1) requestAnimationFrame(step); }; requestAnimationFrame(step); }
function renderFccFacts(){
  $('fcc-facts').innerHTML = [
    ['The minimal vectors of D3 (fcc) are the cuboctahedron, 12 of them, at mutual inner product ≤ 1', ['Thermo47.D3_min_eq_cuboct', 'Thermo47.cuboct_kissing']],
    ['The first four D3 shells hold 12, 6, 24, 12 points', ['Thermo47.theta_D3_2', 'Thermo47.theta_D3_4', 'Thermo47.theta_D3_6', 'Thermo47.theta_D3_8']],
    ['The rung reflection w ↦ D/2 − w swaps the two horizons of rung D', ['RH.FoldOrbits.re_rungRefl']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(ref).join(' · ')}</div>`).join('');
}
$('fccn').addEventListener('input', e => { FC.n = +e.target.value; });
$('fccflip').addEventListener('click', fccFlip);
$('fccloop').addEventListener('click', () => { FC.loop = !FC.loop; $('fccloop').textContent = FC.loop ? 'Stop flipping' : 'Keep flipping'; FC.t0 = performance.now() - FC.u * 1800; });
$('fccorb').addEventListener('click', () => { FC.orbit = !FC.orbit; $('fccorb').textContent = FC.orbit ? 'Stop orbiting' : 'Orbit'; });
$('fccspin').addEventListener('click', () => { FC.spin = !FC.spin; $('fccspin').textContent = FC.spin ? 'Stop turning' : 'Turn'; });
$('c-fcc').addEventListener('pointerdown', e => { FC.drag = {x: e.clientX, y: e.clientY, yaw: FC.yaw, pitch: FC.pitch}; e.target.setPointerCapture(e.pointerId); });
$('c-fcc').addEventListener('pointermove', e => { if (!FC.drag) return; FC.yaw = FC.drag.yaw + (e.clientX - FC.drag.x) * 0.01; FC.pitch = Math.max(-1.4, Math.min(1.4, FC.drag.pitch + (e.clientY - FC.drag.y) * 0.01)); });
$('c-fcc').addEventListener('pointerup', () => { FC.drag = null; });
renderFccFacts(); requestAnimationFrame(fccLoop);
// ---------- the throat tower (RH.JacobiThroat): computed here in float64 from the definitions ----------
const TW = {n: 2, u: 1.2, N: 8, run: 0, cut: null, key: ''};
const TWNAME = {1: 'integers', 2: 'Gaussian integers', 4: 'Hurwitz quaternions', 8: 'octavians'};
const twb = (n, m) => Math.sqrt(m * (m - 1 + n / 2));                                   // RH.JacobiThroat.bR n m
const wref = n => `<span class="mono" style="font-size:11.5px" title="${esc(D.whole[n])}">${esc(short(n))}</span> <span class="badge b-missing" title="${esc(D.whole[n])}">in Lean</span>`;
function twFit(id, cid, ratio){ const wrap = $(id), W = Math.max(260, Math.min(wrap.clientWidth, 640)), H = Math.round(W * ratio), dpr = window.devicePixelRatio || 1, cv = $(cid);
  if (cv.width !== Math.round(W * dpr) || cv.height !== Math.round(H * dpr)){ cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); cv.style.width = W + 'px'; cv.style.height = H + 'px'; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H); return {g, W, H}; }
const twCol = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
const twWeights = (n, u, M) => { const t2 = Math.tanh(u) ** 2, out = []; let c2 = 1, p = Math.pow(1 / Math.cosh(u), n);   // c_m² t^{2m} sech^n
  for (let m = 0; m <= M; m++){ out.push(c2 * p); c2 *= (n / 2 + m) / (m + 1); p *= t2; } return out; };
// the cut tower e^{iuJ_N} e₀ by RK4 on ψ' = iJψ, sampled on the grid u = 0, h, …, 3
function twCut(n, N){ const key = n + ':' + N; if (TW.key === key) return TW.cut; const K = 600, h = 3 / K, re = new Float64Array(N + 1), im = new Float64Array(N + 1); re[0] = 1;
  const b = [0]; for (let m = 1; m <= N; m++) b.push(twb(n, m));
  const f = (xr, xi, dr, di) => { for (let m = 0; m <= N; m++){ let jr = 0, ji = 0; if (m > 0){ jr += b[m] * xr[m - 1]; ji += b[m] * xi[m - 1]; } if (m < N){ jr += b[m + 1] * xr[m + 1]; ji += b[m + 1] * xi[m + 1]; } dr[m] = -ji; di[m] = jr; } };
  const k = Array.from({length: 8}, () => new Float64Array(N + 1)), tr = new Float64Array(N + 1), ti = new Float64Array(N + 1);
  const amp = [1], lev = [Array.from(re, (x, i) => x * x + im[i] * im[i])];
  for (let s = 1; s <= K; s++){
    f(re, im, k[0], k[1]); for (let m = 0; m <= N; m++){ tr[m] = re[m] + h / 2 * k[0][m]; ti[m] = im[m] + h / 2 * k[1][m]; }
    f(tr, ti, k[2], k[3]); for (let m = 0; m <= N; m++){ tr[m] = re[m] + h / 2 * k[2][m]; ti[m] = im[m] + h / 2 * k[3][m]; }
    f(tr, ti, k[4], k[5]); for (let m = 0; m <= N; m++){ tr[m] = re[m] + h * k[4][m]; ti[m] = im[m] + h * k[5][m]; }
    f(tr, ti, k[6], k[7]); for (let m = 0; m <= N; m++){ re[m] += h / 6 * (k[0][m] + 2 * k[2][m] + 2 * k[4][m] + k[6][m]); im[m] += h / 6 * (k[1][m] + 2 * k[3][m] + 2 * k[5][m] + k[7][m]); }
    amp.push(re[0]); lev.push(Array.from(re, (x, i) => x * x + im[i] * im[i])); }
  TW.key = key; TW.cut = {amp, lev, K, h}; return TW.cut; }
function drawTW(){
  const n = TW.n, u = TW.u, N = TW.N, t = Math.tanh(u), cut = twCut(n, N), idx = Math.min(cut.K, Math.round(u / cut.h));
  const ink = twCol('--ink'), mut = twCol('--muted'), acc = twCol('--accent'), zer = twCol('--zero'), line = twCol('--line'), band = twCol('--band'), sans = twCol('--sans');
  { const {g, W, H} = twFit('w-tw1', 'c-tw1', 1), c = W / 2, R = W / 2 - 16;
    g.fillStyle = band; g.beginPath(); g.arc(c, c, R, 0, TAU); g.fill(); g.strokeStyle = ink; g.lineWidth = 1.4; g.stroke();
    g.font = '11px ' + sans;
    for (let j = 1; j <= 5; j++){ const r = Math.tanh(j / 2) * R; g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.arc(c, c, r, 0, TAU); g.stroke(); if (j <= 3){ g.fillStyle = mut; g.fillText('u = ' + (j / 2), c + r * 0.5 + 4, c + r * 0.866 - 3); } }
    g.strokeStyle = line; g.setLineDash([3, 4]); g.beginPath(); g.moveTo(c, c + R); g.lineTo(c, c - R); g.stroke(); g.setLineDash([]);
    g.strokeStyle = acc; g.lineWidth = 3; g.beginPath(); g.moveTo(c, c); g.lineTo(c, c - t * R); g.stroke();
    g.fillStyle = ink; g.beginPath(); g.arc(c, c, 3, 0, TAU); g.fill(); g.fillStyle = zer; g.beginPath(); g.arc(c, c - t * R, 6, 0, TAU); g.fill();
    g.fillStyle = ink; g.font = '600 12px ' + sans; g.fillText('z = i·tanh u = ' + t.toFixed(4) + 'i', c + 10, c - t * R + 4); g.fillStyle = mut; g.font = '11px ' + sans; g.fillText('bottom level, z = 0', c + 8, c + 14); }
  { const {g, W, H} = twFit('w-tw2', 'c-tw2', 1), M = Math.max(24, Math.min(60, Math.max(Math.ceil(n / 2 * Math.sinh(u) ** 2 * 3 + 12), N + 6))), w = twWeights(n, u, M), lv = cut.lev[idx];
    const L = 34, B = H - 28, T = 22, sx = (W - L - 10) / (M + 1), ymax = Math.max(1e-9, ...w, ...lv) * 1.08, Y = v => B - (B - T) * v / ymax;
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(W - 8, B); g.stroke();
    for (let m = 0; m <= M; m++){ g.fillStyle = m > N ? zer : acc; g.globalAlpha = m > N ? 0.75 : 0.85; g.fillRect(L + m * sx + 1, Y(w[m]), Math.max(1, sx - 2), B - Y(w[m])); } g.globalAlpha = 1;
    g.fillStyle = ink; for (let m = 0; m <= N && m <= M; m++){ g.beginPath(); g.arc(L + (m + 0.5) * sx, Y(lv[m]), 2.6, 0, TAU); g.fill(); }
    const xc = L + (N + 1) * sx; g.strokeStyle = zer; g.setLineDash([4, 3]); g.beginPath(); g.moveTo(xc, T - 6); g.lineTo(xc, B); g.stroke(); g.setLineDash([]);
    g.fillStyle = zer; g.font = '600 11px ' + sans; g.fillText('cut, N = ' + N, Math.min(xc + 4, W - 70), T + 4);
    g.fillStyle = mut; g.font = '11px ' + sans; g.fillText('level m', W - 52, B + 18); for (let m = 0; m <= M; m += 10) g.fillText(String(m), L + (m + 0.3) * sx, B + 14); }
  { const {g, W, H} = twFit('w-tw3', 'c-tw3', 0.55), L = 36, B = H - 26, T = 14, X = v => L + (W - L - 10) * v / 3, Y = v => B - (B - T) * (v + 1.05) / 2.1;
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(W - 8, B); g.moveTo(L, Y(0)); g.lineTo(W - 8, Y(0)); g.stroke();
    g.fillStyle = mut; g.font = '11px ' + sans; [-1, 0, 1].forEach(v => g.fillText(String(v), 8, Y(v) + 4)); [0, 1, 2, 3].forEach(v => g.fillText(v === 3 ? 'u = 3' : String(v), X(v) - (v === 3 ? 26 : 3), B + 15));
    g.strokeStyle = acc; g.lineWidth = 2.6; g.beginPath(); for (let j = 0; j <= 300; j++){ const x = 3 * j / 300, v = Math.pow(1 / Math.cosh(x), n / 2); j ? g.lineTo(X(x), Y(v)) : g.moveTo(X(x), Y(v)); } g.stroke();
    g.strokeStyle = zer; g.lineWidth = 1.6; g.setLineDash([5, 3]); g.beginPath(); for (let j = 0; j <= cut.K; j += 2){ const x = j * cut.h; j ? g.lineTo(X(x), Y(cut.amp[j])) : g.moveTo(X(x), Y(cut.amp[j])); } g.stroke(); g.setLineDash([]);
    g.strokeStyle = ink; g.lineWidth = 1; g.beginPath(); g.moveTo(X(u), T); g.lineTo(X(u), B); g.stroke();
    g.fillStyle = ink; g.beginPath(); g.arc(X(u), Y(Math.pow(1 / Math.cosh(u), n / 2)), 4, 0, TAU); g.fill(); }
  const thr = Math.pow(1 / Math.cosh(u), n / 2), tow = cut.amp[idx], w = twWeights(n, u, 400), past = Math.max(0, 1 - w.slice(0, N + 1).reduce((a, b) => a + b, 0));
  const lb = Math.log10(Math.max(1e-300, u)) + Math.log10(n + 1) + n * Math.log10(2) + (n + 1) * Math.log10(N + 1) + (N + 1) * Math.log10(Math.max(1e-300, t));
  const fmt = v => Math.abs(v) < 1e-3 && v !== 0 ? v.toExponential(2) : v.toFixed(4);
  $('tw-stats').innerHTML = [[String(n / 4), 'index k = n/4 of the discrete series'], [[1, 2, 3].map(m => twb(n, m).toFixed(3)).join(', '), 'b₁, b₂, b₃'],
    [thr.toFixed(5), 'throat sech(u)^(n/2)'], [tow.toFixed(5), 'tower cut at N, bottom level'], [fmt(Math.abs(thr - tow)), 'their difference'],
    [u > 0 ? '10^' + lb.toFixed(1) : '0', 'the proved bound on the whole state'], [fmt(past), 'weight past the cut, uncut state'], [(n / 2 * Math.sinh(u) ** 2).toFixed(3), 'mean level (n/2)·sinh² u']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('tw-cap1').textContent = `rank n = ${n}, the ${TWNAME[n] || 'rank ' + n}: circles of hyperbolic radius 2u for u = ½, 1, …; at u = ${u.toFixed(2)} the state is ${t.toFixed(3)} of the way to the edge`;
  $('tw-cap2').innerHTML = `bars: the uncut state's weights c<sub>m</sub>² tanh<sup>2m</sup>u sech<sup>n</sup>u (red past the cut); dots: the tower cut at N = ${N}`;
  $('tw-cap3').innerHTML = `solid: sech(u)<sup>${n}/2</sup>; dashed: ⟨e₀, e<sup>iuJ<sub>N</sub></sup>e₀⟩ for the tower cut at N = ${N}, by Runge–Kutta here; the line is u = ${u.toFixed(2)}`; }
function renderTW(){
  $('twseg').innerHTML = [1, 2, 4, 8].map(n => `<button type="button" class="${TW.n === n ? 'on' : ''}" data-n="${n}">n = ${n}, ${TWNAME[n]}</button>`).join('');
  $('twseg').querySelectorAll('button').forEach(b => b.onclick = () => { TW.n = +b.dataset.n; renderTW(); });
  $('twuv').textContent = TW.u.toFixed(2); $('twnv').textContent = TW.N; drawTW(); }
function renderTWFacts(){
  $('tw-facts').innerHTML = [
    [`The tower of rank n, b<sub>m</sub> = √(m(m − 1 + n/2)), is self-adjoint when it is cut at any level; ${wref('RH.JacobiThroat.jacobiR')}, ${wref('RH.JacobiThroat.towerR')}`],
    [`The state at time u is F<sub>m</sub> = c<sub>m</sub> i<sup>m</sup> tanh<sup>m</sup>u (1/√cosh u)<sup>n</sup>, with c<sub>m</sub>² ≤ (m + 1)<sup>n</sup>; ${wref('RH.JacobiThroat.FR')}, ${wref('RH.JacobiThroat.cR_sq_le')}`],
    [`Cut at N, ‖e<sup>iuJ<sub>N</sub></sup>e₀ − F<sup>N</sup>(u)‖ ≤ |u|(n + 1)2<sup>n</sup>(N + 1)<sup>n+1</sup>tanh(|u|)<sup>N+1</sup>, so the towers converge to (1/√cosh u)<sup>n</sup>; ${wref('RH.JacobiThroat.norm_evolutionR_sub_le')}, ${wref('RH.JacobiThroat.jacobi_throatR')}, ${wref('RH.JacobiThroat.jacobi_throat')}`],
    [`The four rungs; ${wref('RH.JacobiThroat.throat_integers')}, ${wref('RH.JacobiThroat.throat_gaussian')}, ${wref('RH.JacobiThroat.throat_hurwitz')}, ${wref('RH.JacobiThroat.throat_octavian')}`],
    [`The limit is cN times the Fourier transform of |Γ(n/4 + it/2)|²; ${wref('RH.ThroatNodes.throatN_spectral_exp')}, at rank 1 ${ref('RH.BerryKeating.Plancherel.throat_spectral_gammaR')}, ${ref('RH.Thesis.Throat.throatN')}, ${wref('RH.JacobiThroat.jacobi_throat_gamma')}`],
    [`The tower's moments are the throat's derivatives, d<sup>j</sup>/du<sup>j</sup> (1/√cosh u)<sup>n</sup> at 0 = i<sup>j</sup>⟨e₀, J<sup>j</sup>e₀⟩; cut at N its eigenvalues are distinct and its weights positive, and they are the throat's Gauss nodes to degree 2N + 1 (at rank 2 the moments are the Euler numbers 1, 1, 5, 61); with them the throat is a positive point of the amplituhedron whose word reads exactly k flips, wherever none of its brackets is zero; ${wref('RH.ThroatNodes.iteratedDeriv_throat')}, ${wref('RH.ThroatNodes.cut_tower_gauss')}, ${wref('RH.ThroatNodes.throat_point')}, ${wref('RH.ThroatNodes.throat_flips')}`],
    [`At rank 2 the moments are those of the measure itself: |Γ(½ + it/2)|² = π/cosh(πt/2), and ⟨e₀, J<sup>j</sup>e₀⟩ = (1/2π)∫ t<sup>j</sup>|Γ(½ + it/2)|² dt, so the rank-2 cut tower is the Gauss rule of that measure; ${wref('RH.ThroatNodes.norm_Gamma_half_sq')}, ${wref('RH.ThroatNodes.gaussian_moments')}, ${wref('RH.ThroatNodes.gaussian_cut_gauss')}`],
    [`At ranks 4 and 8 the moments are those of |Γ(1 + it/2)|² = (πt/2)/sinh(πt/2) and |Γ(2 + it/2)|² = (1 + t²/4)|Γ(1 + it/2)|²: the rank-4 weight is the rank-2 weight convolved with itself (∫ sech a sech(B − a) da = 2B/sinh B), and the cut towers are the Gauss rules of those measures; ${wref('RH.ThroatNodes.integral_sech_conv')}, ${wref('RH.ThroatNodes.hurwitz_moments')}, ${wref('RH.ThroatNodes.octavian_moments')}, ${wref('RH.ThroatNodes.hurwitz_cut_gauss')}, ${wref('RH.ThroatNodes.octavian_cut_gauss')}`],
    [`At rank 1 every moment of |Γ(¼ + it/2)|² is finite (the tree's |Im z|<sup>k</sup>|Γ(z)| ≤ Γ(Re z + k)), and differentiating the Plancherel identity gives the tower's moments, so the bridge's cut tower is the Gauss rule of that measure: all four rungs are closed; ${wref('RH.ThroatNodes.integrable_pow_g1')}, ${wref('RH.ThroatNodes.integers_moments')}, ${wref('RH.ThroatNodes.integers_cut_gauss')}`],
    [`Above the division algebras one step climbs four ranks: |Γ(n/4 + 1 + it/2)|² = ((n/4)² + t²/4)|Γ(n/4 + it/2)|², and on the throat that factor is (n/4)² − ¼d²/du², taking sech<sup>n/2</sup> to a multiple of sech<sup>n/2+2</sup>; so every rank n ≢ 3 (mod 4) is closed, the lattice ranks 16, 24 and 32 among them; ${wref('RH.ThroatNodes.gN_add_four')}, ${wref('RH.ThroatNodes.deriv_deriv_thrN')}, ${wref('RH.ThroatNodes.ladder_step')}, ${wref('RH.ThroatNodes.ladder_moments')}, ${wref('RH.ThroatNodes.lattice_rungs_gauss')}`],
    [`At every rank: the throat cosh(x)<sup>−n/2</sup> is (2<sup>n/2</sup>/(4πΓ(n/2))) ∫ e<sup>−ixt</sup>|Γ(n/4 + it/2)|² dt, by the rank-1 Mellin–Plancherel proof run on the half-line profile v<sup>(n−1)/2</sup>e<sup>−πv²</sup> of the n-dimensional Gaussian; so at every rank the tower's moments are that measure's and the cut tower is its Gauss rule, ranks 3, 7, 11, … included; ${wref('RH.ThroatNodes.mellin_fN')}, ${wref('RH.ThroatNodes.autocorr_rN')}, ${wref('RH.ThroatNodes.throatN_spectral_exp')}, ${wref('RH.ThroatNodes.allrank_moments')}, ${wref('RH.ThroatNodes.allrank_cut_gauss')}`],
    [`At rank 2, run for a rung's touching rapidity y = ½ log(D − 1), the state keeps amplitude Ω₋ on the bottom level and has moved weight κ₋² off it: the horizon's twist and boost, as a state of the tower; ${wref('RH.KerrPhase.rung_phase_gaussian_state')}`],
  ].map(([t]) => `<div>${t}</div>`).join('');
  $('tw-note').innerHTML = `<b>The dilation.</b> The throat is the overlap of the Gaussian with its own dilation x ↦ e<sup>u</sup>x (${ref('RH.Thesis.Throat.throatN')}). Read classically
    (Tom: "the dilation is Ricci flow"; for a hyperbolic surface the tree proves it on the spectrum, ricciEigen_dilation, and for the Gaussian no Lean statement says it): the Gaussian on ℝ<sup>n</sup> is the shrinking soliton of Ricci flow, the flat metric
    with potential |x|²/4τ, whose flow is exactly this rescaling; the throat is how far the flow has carried the Gaussian from itself, and the disc's tanh u
    is the same distance read in the tower. <b>The twist.</b> The state at z = i·tanh u carries the phase i<sup>m</sup> on level m, a quarter turn per level, and
    what stays on the bottom level is real. On the spectral side the throat's Fourier transform is |Γ(n/4 + it/2)|² up to a constant, the squared modulus of the Kerr factor; the Kerr
    factor's phase, the twist θ(t) of the spiral at the top of this page, is odd under t ↦ −t while the throat is even. On the critical line the functional
    equation is t ↦ −t: it keeps the dilation and reverses the twist. The light-cone reading of the same split, boost against twist, is on the geometry
    page's Myers–Perry section.`; }
$('twu').addEventListener('input', e => { TW.u = +e.target.value; renderTW(); });
$('twn').addEventListener('input', e => { TW.N = +e.target.value; renderTW(); });
$('twplay').addEventListener('click', () => { const id = ++TW.run, t0 = performance.now(); const step = now => { if (id !== TW.run) return; const a = Math.min(1, (now - t0) / 6000); TW.u = 3 * a; $('twu').value = TW.u; renderTW(); if (a < 1) requestAnimationFrame(step); }; requestAnimationFrame(step); });
addEventListener('resize', () => drawTW());
renderTWFacts(); renderTW();
// ---------- every rank (RH.ThroatNodes.PlancherelN, AllRankMoments): computed here in float64 from the definitions ----------
const RK = {n: 3, N: 6, key: '', mom: null};
const RKNAME = {1: 'integers', 2: 'Gaussian integers', 4: 'Hurwitz quaternions', 8: 'octavians', 24: 'the Leech lattice\'s rank'};
const rkC = n => Math.exp((n / 2) * Math.LN2 - Math.log(4 * Math.PI) - lgam(n / 2, 0)[0]);   // cN n = 2^{n/2}/(4πΓ(n/2))
const rkW = (n, t) => rkC(n) * Math.exp(2 * lgam(n / 4, t / 2)[0]);                         // cN |Γ(n/4 + it/2)|²
function rkTower(n, N){ // the tower cut at N: eigenvalues and weights (first components squared), by Jacobi rotations
  const m = N + 1, A = Array.from({length: m}, () => new Float64Array(m)), V = Array.from({length: m}, (_, i) => { const r = new Float64Array(m); r[i] = 1; return r; });
  for (let i = 0; i < N; i++){ const b = twb(n, i + 1); A[i][i + 1] = b; A[i + 1][i] = b; }
  for (let sweep = 0; sweep < 200; sweep++){
    let off = 0; for (let p = 0; p < m; p++) for (let q = p + 1; q < m; q++) off += A[p][q] ** 2;
    if (off < 1e-26) break;
    for (let p = 0; p < m; p++) for (let q = p + 1; q < m; q++){
      if (Math.abs(A[p][q]) < 1e-300) continue;
      const th = 0.5 * Math.atan2(2 * A[p][q], A[q][q] - A[p][p]), c = Math.cos(th), s = Math.sin(th);
      for (let k = 0; k < m; k++){ const a1 = A[k][p], a2 = A[k][q]; A[k][p] = c * a1 - s * a2; A[k][q] = s * a1 + c * a2; }
      for (let k = 0; k < m; k++){ const a1 = A[p][k], a2 = A[q][k]; A[p][k] = c * a1 - s * a2; A[q][k] = s * a1 + c * a2; }
      for (let k = 0; k < m; k++){ const v1 = V[k][p], v2 = V[k][q]; V[k][p] = c * v1 - s * v2; V[k][q] = s * v1 + c * v2; } } }
  const out = []; for (let i = 0; i < m; i++) out.push({x: A[i][i], w: V[0][i] * V[0][i]});
  return out.sort((a, b) => a.x - b.x); }
function rkTowerMoment(n, j){ let v = [1]; for (let s = 0; s < j; s++){ const w = new Array(v.length + 1).fill(0);   // ⟨e₀, Jʲ e₀⟩ of the uncut tower
    for (let m = 0; m < w.length; m++){ let a = 0; if (m >= 1 && m - 1 < v.length) a += twb(n, m) * v[m - 1]; if (m + 1 < v.length) a += twb(n, m + 1) * v[m + 1]; w[m] = a; } v = w; } return v[0]; }
function rkIntegralMoments(n){ // cN ∫ tʲ |Γ(n/4 + it/2)|² dt, j = 0, 2, 4, 6, by the midpoint rule
  const L = 90 + 2 * n, h = 0.01, out = [0, 0, 0, 0];
  for (let t = -L + h / 2; t < L; t += h){ const w = rkW(n, t) * h, t2 = t * t; out[0] += w; out[1] += w * t2; out[2] += w * t2 * t2; out[3] += w * t2 * t2 * t2; }
  return out; }
function drawRK(){
  const n = RK.n, N = RK.N, nodes = rkTower(n, N);
  const ink = twCol('--ink'), mut = twCol('--muted'), acc = twCol('--accent'), zer = twCol('--zero'), line = twCol('--line'), sans = twCol('--sans');
  const xmax = Math.max(nodes[nodes.length - 1].x * 1.12, 4 * Math.sqrt(n / 2), 3);
  { const {g, W, H} = twFit('w-rk1', 'c-rk1', 0.75), L = 40, B = H - 24, T = 12, X = v => L + (W - L - 10) * (v + xmax) / (2 * xmax);
    let ymax = 0; const pts = []; for (let j = 0; j <= 400; j++){ const t = -xmax + 2 * xmax * j / 400, y = rkW(n, t); pts.push([t, y]); if (y > ymax) ymax = y; }
    const stems = nodes.map((p, i) => { const lo = i > 0 ? nodes[i - 1].x : p.x - (nodes[1] ? nodes[1].x - nodes[0].x : 1), hi = i < nodes.length - 1 ? nodes[i + 1].x : p.x + (nodes.length > 1 ? nodes[nodes.length - 1].x - nodes[nodes.length - 2].x : 1);
      return {x: p.x, h: p.w / ((hi - lo) / 2)}; });
    ymax = Math.max(ymax, ...stems.map(s => s.h)) * 1.1; const Y = v => B - (B - T) * v / ymax;
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(W - 8, B); g.stroke();
    g.strokeStyle = acc; g.lineWidth = 2.4; g.beginPath(); pts.forEach(([t, y], j) => j ? g.lineTo(X(t), Y(y)) : g.moveTo(X(t), Y(y))); g.stroke();
    g.strokeStyle = zer; g.fillStyle = zer; g.lineWidth = 2;
    for (const s of stems){ g.beginPath(); g.moveTo(X(s.x), B); g.lineTo(X(s.x), Y(s.h)); g.stroke(); g.beginPath(); g.arc(X(s.x), Y(s.h), 3.5, 0, TAU); g.fill(); }
    g.fillStyle = mut; g.font = '11px ' + sans; g.fillText('t', W - 16, B + 16); g.fillText((-xmax).toFixed(1), L - 6, B + 16); g.fillText(xmax.toFixed(1), W - 40, B + 16); }
  { const {g, W, H} = twFit('w-rk2', 'c-rk2', 0.75), L = 40, B = H - 24, T = 12, X = v => L + (W - L - 10) * v / 3, Y = v => B - (B - T) * (v + 1.05) / 2.1;
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(W - 8, B); g.moveTo(L, Y(0)); g.lineTo(W - 8, Y(0)); g.stroke();
    g.fillStyle = mut; g.font = '11px ' + sans; [-1, 0, 1].forEach(v => g.fillText(String(v), 10, Y(v) + 4)); [0, 1, 2, 3].forEach(v => g.fillText(v === 3 ? 'x = 3' : String(v), X(v) - (v === 3 ? 26 : 3), B + 15));
    g.strokeStyle = acc; g.lineWidth = 2.6; g.beginPath(); for (let j = 0; j <= 300; j++){ const x = 3 * j / 300, v = Math.pow(Math.cosh(x), -n / 2); j ? g.lineTo(X(x), Y(v)) : g.moveTo(X(x), Y(v)); } g.stroke();
    g.strokeStyle = zer; g.lineWidth = 1.7; g.setLineDash([5, 3]); g.beginPath();
    for (let j = 0; j <= 300; j++){ const x = 3 * j / 300; let v = 0; for (const p of nodes) v += p.w * Math.cos(x * p.x); j ? g.lineTo(X(x), Y(v)) : g.moveTo(X(x), Y(v)); } g.stroke(); g.setLineDash([]); }
  { const {g, W, H} = twFit('w-rk3', 'c-rk3', 0.55), L = 36, B = H - 24, T = 12, X = v => L + (W - L - 10) * v / 3;
    const prof = (k, v) => Math.pow(v, (k - 1) / 2) * Math.exp(-Math.PI * v * v); let m1 = 0, mn = 0;
    for (let j = 1; j <= 300; j++){ const v = 3 * j / 300; m1 = Math.max(m1, prof(1, v)); mn = Math.max(mn, prof(n, v)); }
    const Y = v => B - (B - T) * v / 1.08;
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(W - 8, B); g.stroke();
    g.strokeStyle = mut; g.lineWidth = 1.5; g.setLineDash([4, 3]); g.beginPath(); for (let j = 0; j <= 300; j++){ const v = 3 * j / 300, y = prof(1, Math.max(v, 1e-9)) / m1; j ? g.lineTo(X(v), Y(y)) : g.moveTo(X(v), Y(y)); } g.stroke(); g.setLineDash([]);
    g.strokeStyle = acc; g.lineWidth = 2.6; g.beginPath(); for (let j = 0; j <= 300; j++){ const v = 3 * j / 300, y = prof(n, Math.max(v, 1e-9)) / mn; j ? g.lineTo(X(v), Y(y)) : g.moveTo(X(v), Y(y)); } g.stroke();
    g.fillStyle = mut; g.font = '11px ' + sans; [0, 1, 2, 3].forEach(v => g.fillText(String(v), X(v) - 3, B + 15)); g.fillText('v', W - 14, B - 6); }
  const key = n; if (RK.key !== key){ RK.key = key; RK.mom = rkIntegralMoments(n); }
  const fmt = v => Math.abs(v) >= 1e7 ? v.toExponential(6) : String(Number(v.toPrecision(9)));
  const rows = [0, 2, 4, 6].map((j, r) => { const tw = rkTowerMoment(n, j), gs = nodes.reduce((a, p) => a + p.w * Math.pow(p.x, j), 0), it = RK.mom[r];
    return `<tr><td>${j}</td><td class="mono">${fmt(tw)}</td><td class="mono" style="color:${j <= 2 * N + 1 ? 'inherit' : 'var(--muted)'}">${fmt(gs)}</td><td class="mono">${fmt(it)}</td></tr>`; }).join('');
  $('rk-table').innerHTML = `<table class="tbl" style="width:100%;font-size:13px;border-collapse:collapse"><thead><tr><th style="text-align:left">j</th><th style="text-align:left">tower ⟨e₀, Jʲe₀⟩</th><th style="text-align:left">Gauss rule ∑wᵢλᵢʲ</th><th style="text-align:left">cN∫tʲ|Γ|²dt</th></tr></thead><tbody>${rows}</tbody></table><div class="cap" style="margin-top:4px">the Gauss column is exact for j ≤ 2N + 1 = ${2 * N + 1}; greyed past it</div>`;
  $('rk-stats').innerHTML = [[String(n), 'rank n' + (RKNAME[n] ? ', ' + RKNAME[n] : '')], [(n / 4).toFixed(2), 'n/4, the real part of Γ’s argument'], [rkC(n).toPrecision(5), 'cN = 2^(n/2)/(4πΓ(n/2))'], [String(N + 1), 'Gauss nodes, the cut tower\'s eigenvalues'], [(n / 2).toFixed(1), 'gap: the throat dies at rate n/2, the half-width of the density\'s pole-free strip; ½ per dimension'], ['π/2', 'the throat\'s own strip |Im x| < π/2, the same at every rank'], ['2', 'the ladder\'s spacing: the density\'s poles i(n/2 + 2k) are 2 apart, the strip beside the throat\'s own leading level'], [[0, 1, 2, 3].map(k => { let c = 1; for (let j = 0; j < k; j++) c *= -(n / 2 + j) / (j + 1); return Number(c.toPrecision(4)); }).join(', '), 'the first level weights ÷ 2^(n/2): C(−n/2, k), alternating; the throat is Σ 2^(n/2) C(−n/2, k) e^(−(n/2 + 2k)x)']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('rk-cap1').innerHTML = `rank ${n}: curve cN·|Γ(${(n / 4).toFixed(2)} + it/2)|²; stems the ${N + 1} eigenvalues of the tower cut at N = ${N}, each at weight ÷ local spacing`;
  $('rk-cap2').innerHTML = `solid: cosh(x)<sup>−${n}/2</sup>; dashed: ∑ wᵢ cos(xλᵢ) over the ${N + 1} nodes, which agrees near 0 to order 2N + 1`;
  $('rk-cap3').innerHTML = `solid: v<sup>(${n} − 1)/2</sup>e<sup>−πv²</sup>; dashed: the rank-1 Gaussian e<sup>−πv²</sup> (each scaled to height 1)`; }
function renderRK(){
  $('rkseg').innerHTML = [1, 2, 3, 4, 8, 16, 24, 32].map(n => `<button type="button" class="${RK.n === n ? 'on' : ''}" data-n="${n}">${n}</button>`).join('');
  $('rkseg').querySelectorAll('button').forEach(b => b.onclick = () => { RK.n = +b.dataset.n; $('rkn').value = RK.n; renderRK(); });
  $('rknv').textContent = RK.n + (RKNAME[RK.n] ? ' (' + RKNAME[RK.n] + ')' : ''); $('rkNv').textContent = RK.N; drawRK(); }
function renderRKFacts(){
  $('rk-facts').innerHTML = [
    [`The Mellin transform of the half-line profile v<sup>(n−1)/2</sup>e<sup>−πv²</sup> is Γℝ(s + (n − 1)/2)/2, and its multiplicative autocorrelation is a constant times cosh<sup>−n/2</sup>; ${wref('RH.ThroatNodes.mellin_fN')}, ${wref('RH.ThroatNodes.autocorr_rN')}`],
    [`The rank-n Plancherel identity: cosh(x)<sup>−n/2</sup> = (2<sup>n/2</sup>/(4πΓ(n/2))) ∫ e<sup>−ixt</sup>|Γ(n/4 + it/2)|² dt; ${wref('RH.ThroatNodes.throatN_spectral_exp')}`],
    [`At every rank n ≥ 1 the tower's moments are that measure's, and the cut tower is its Gauss rule; ${wref('RH.ThroatNodes.allrank_moments')}, ${wref('RH.ThroatNodes.allrank_cut_gauss')}, ${wref('RH.ThroatNodes.rank_three_moments')}`],
    [`The four rungs found one by one, and the step up by four ranks; ${wref('RH.ThroatNodes.integers_moments')}, ${wref('RH.ThroatNodes.gaussian_moments')}, ${wref('RH.ThroatNodes.hurwitz_moments')}, ${wref('RH.ThroatNodes.octavian_moments')}, ${wref('RH.ThroatNodes.gN_add_four')}, ${wref('RH.ThroatNodes.ladder_step')}`],
    [`The Gauss nodes carry the measure's positive point of the amplituhedron; ${wref('RH.ThroatNodes.cut_tower_gauss')}, ${wref('RH.ThroatNodes.throat_point')}`],
    [`Gap = strip: the throat dies at the rate n/2, and the density continued off the line, Γ(n/4 + iz/2)Γ(n/4 − iz/2), is holomorphic on |Im z| < n/2 and unbounded at i·n/2, so the gap grows by ½ per dimension; the throat's own strip |Im x| < π/2 does not move (cosh(iπ/2) = 0); ${wref('RH.ThroatNodes.throat_decay')}, ${wref('RH.ThroatNodes.Gc_holo')}, ${wref('RH.ThroatNodes.Gc_pole')}, ${wref('RH.ThroatNodes.gap_eq_strip')}, ${wref('RH.ThroatNodes.throat_strip_fixed')}`],
    [`The ladder: the density has a simple pole at every ±i(n/2 + 2k), residue ∓2i(−1)<sup>k</sup>Γ(n/2 + k)/k! there, and is holomorphic everywhere else. In GapStrip's strip form the throat's strip is exactly n/2 above a vacuum of value 1 and exactly 2 with its own leading level as the vacuum: the first rung and the spacing; ${wref('RH.ThroatNodes.Gc_pole_ladder')}, ${wref('RH.ThroatNodes.Gc_residue')}, ${wref('RH.ThroatNodes.Gc_residue_neg')}, ${wref('RH.ThroatNodes.Gc_holo_band')}, ${wref('RH.ThroatNodes.stripOf_iff')}, ${wref('RH.ThroatNodes.connected_strip_iff')}, ${wref('RH.ThroatNodes.throat_strip_iff')}, ${wref('RH.ThroatNodes.throat_ladder')}`],
    [`The throat is the sum of its residues: for x > 0, cosh(x)<sup>−n/2</sup> = Σ<sub>k</sub> 2<sup>n/2</sup> C(−n/2, k) e<sup>−(n/2 + 2k)x</sup>, the weights alternating in sign, and each term is cN·(−2πi) times the residue of e<sup>−ixz</sup>G(z) at −i(n/2 + 2k); so ∫ e<sup>−ixt</sup>G(t) dt = −2πi Σ residues. Proved through the binomial series of (1 + e<sup>−2x</sup>)<sup>−n/2</sup>, not by moving the line; ${wref('RH.ThroatNodes.throat_levels')}, ${wref('RH.ThroatNodes.level_weight_sign')}, ${wref('RH.ThroatNodes.Gc_residue_neg')}, ${wref('RH.ThroatNodes.residue_weight')}, ${wref('RH.ThroatNodes.throat_residue_sum')}, ${wref('RH.ThroatNodes.fourier_eq_residue_sum')}`],
    [`Over a code's lattice: for a doubly-even self-dual code of length n = 8l, the throat's integrand summed over the code's lattice is the integral throat cosh(a − b)<sup>−n/2</sup> times the lattice's theta function at the dual point i/(e<sup>2a</sup> + e<sup>2b</sup>), by the theta function's S law. Its zero shell is the integral, and level by level it is a double series over the ladder's levels and the lattice's shells: 1, 240, 2160 for E<sub>8</sub> at rank 8, and 1, 48, 195408 for the Golay code at rank 24; ${wref('RH.ThroatNodes.lattice_throat_poisson')}, ${wref('RH.ThroatNodes.zero_shell_is_integral')}, ${wref('RH.ThroatNodes.lattice_throat_shells')}, ${wref('RH.ThroatNodes.lattice_throat_levels')}, ${wref('RH.ThroatNodes.e8_lattice_levels')}, ${wref('RH.ThroatNodes.golay_lattice_levels')}`],
    [`Over the Leech lattice at rank 24: the throat is cosh(a − b)<sup>−12</sup> (E<sub>4</sub><sup>3</sup> − 720Δ)(i/(e<sup>2a</sup> + e<sup>2b</sup>)), with shells 1, 0, 196560: no roots, so there is no correction at the first shell. Every rank-24 code lattice exceeds it by cosh(a − b)<sup>−12</sup> r(1) Δ(i/s), and 48 Δ for Golay; ${wref('RH.ThroatNodes.leech_throat_poisson')}, ${wref('RH.ThroatNodes.leech_shells')}, ${wref('RH.ThroatNodes.leech_throat_levels')}, ${wref('RH.ThroatNodes.code_minus_leech')}, ${wref('RH.ThroatNodes.golay_minus_leech')}`],
    [`Δ is a positive real number on the imaginary axis, so the Leech throat is strictly below the throat over every rank-24 code lattice: by cosh(a − b)<sup>−12</sup> (48 + 16A<sub>4</sub>) Δ(i/s), at least 48 of those units, and Golay attains 48; ${wref('RH.ThroatNodes.discriminant_imag')}, ${wref('RH.ThroatNodes.deltaR_pos')}, ${wref('RH.ThroatNodes.code_minus_leech_real')}, ${wref('RH.ThroatNodes.leech_throat_lt_code')}, ${wref('RH.ThroatNodes.golay_minus_leech_real')}`],
    [`Every even unimodular lattice of ℝ<sup>24</sup>: its throat is the Leech throat plus cosh(a − b)<sup>−12</sup> r<sub>L</sub>(1) Δ(i/s), so it depends on the lattice only through its root count, and it is the minimum exactly when the lattice is rootless, at every (a, b) at once; ${wref('RH.ThroatNodes.lat_throat_hasSum')}, ${wref('RH.ThroatNodes.lat_minus_leech')}, ${wref('RH.ThroatNodes.leech_throat_le')}, ${wref('RH.ThroatNodes.lat_throat_eq_leech_iff')}, ${wref('RH.ThroatNodes.lat_throat_minimal_iff_rootless')}`],
    [`By the tree's Niemeier theorem the rootless lattice is the Leech lattice, so the throat is minimal exactly at Leech, and among the 24 Niemeier classes exactly at class 23, the one whose packing is optimal: the throat and the packing choose the same lattice; ${wref('RH.ThroatNodes.conway_leech')}, ${wref('RH.ThroatNodes.lat_throat_minimal_iff_leech')}, ${wref('RH.ThroatNodes.throat_minimal_iff_optimal')}, ${wref('RH.ThroatNodes.niemeier_throat_class23')}`],
  ].map(([t]) => `<div>${t}</div>`).join('');
  $('rk-note').innerHTML = `Everything here is computed in the browser from the definitions: the measure from log Γ by Stirling, the nodes by diagonalizing the cut tower, the
    tower moments by its recursion, the integral by the midpoint rule on [−(90 + 2n), 90 + 2n]. The agreement of the three columns is the theorem, read at
    the screen's precision. One constant, 2<sup>n/2</sup>/(4πΓ(n/2)), covers every rank: √2/(4π√π) at 1, 1/2π at 2, 1/π at 4, 2/3π at 8.`; }
$('rkn').addEventListener('input', e => { RK.n = +e.target.value; renderRK(); });
$('rkN').addEventListener('input', e => { RK.N = +e.target.value; renderRK(); });
addEventListener('resize', () => drawRK());
renderRKFacts(); renderRK();
// ---------- the throat over Leech (RH.ThroatNodes.LeechThroat, LeechMinimal, LatticeThroat24, ConwayLeech): computed here from the definitions ----------
const LK = {a: -0.4, b: -0.8, c: 22};
const NIEM = D.niemeier;                                                                  // RH.Rank24Ladder.niemeier, roots 24h
const lkSig = (k, m) => { let t = 0; for (let d = 1; d <= m; d++) if (m % d === 0) t += Math.pow(d, k); return t; };
const lkTau = (() => { const M = 12, c = new Float64Array(M + 1); c[0] = 1;              // Δ = q ∏ (1 − qⁿ)²⁴: τ(m) is the coefficient of q^m
  for (let n = 1; n <= M; n++) for (let r = 0; r < 24; r++) for (let k = M; k >= n; k--) c[k] -= c[k - n];
  const t = new Float64Array(M + 2); for (let k = 0; k <= M; k++) t[k + 1] = c[k]; return t; })();
const lkShell = m => m === 0 ? 1 : Math.round(65520 * (lkSig(11, m) - lkTau[m]) / 691);  // r_Λ(m), RH.PlaneJoins.leechQ_shell_sigma
const lkShellL = (r1, m) => m === 0 ? 1 : lkShell(m) + r1 * lkTau[m];                     // r_L(m) = r_Λ(m) + r_L(1) τ(m), RH.PlaneJoins.lattice_count
function lkForms(y){ // log Θ_Leech(iy) = log(E₄³ − 720Δ) and log Δ(iy); below y = 1 by the weight-12 S law f(iy) = y^{−12} f(i/y)
  let sh = 0; if (y < 1){ sh = -12 * Math.log(y); y = 1 / y; }
  const q = Math.exp(-2 * Math.PI * y); let e4 = 1, qn = 1; for (let n = 1; n <= 24; n++){ qn *= q; e4 += 240 * lkSig(3, n) * qn; }
  let lp = 0; qn = 1; for (let n = 1; n <= 80; n++){ qn *= q; lp += 24 * Math.log1p(-qn); }
  const ld = -2 * Math.PI * y + lp; return {lt: Math.log(e4 ** 3 - 720 * Math.exp(ld)) + sh, ld: ld + sh}; }
const lkLogCosh = x => { const u = Math.abs(x); return u + Math.log1p(Math.exp(-2 * u)) - Math.LN2; };
function lkAt(a, b){ const s = Math.exp(2 * a) + Math.exp(2 * b), f = lkForms(1 / s), li = -12 * lkLogCosh(a - b);
  return {s, li, lt: f.lt, ld: f.ld, logT: r1 => li + f.lt + Math.log1p(r1 * Math.exp(f.ld - f.lt))}; }   // log throat over a lattice with r1 roots
function lkDepart(a, b, r1){ // log₁₀(Θ_L(i/s) − 1): Leech's part from its shells Σ_{m≥2} r_Λ(m) qᵐ where q is small, so nothing cancels
  const s = Math.exp(2 * a) + Math.exp(2 * b), y = 1 / s, f = lkForms(y);
  if (y >= 1){ const q = Math.exp(-2 * Math.PI * y); let t = 0; for (let m = 2; m <= 12; m++) t += lkShell(m) * Math.pow(q, m); return Math.log10(t + r1 * Math.exp(f.ld)); }
  return Math.log10(Math.exp(f.lt) + r1 * Math.exp(f.ld) - 1); }
const lkFmt = v => Math.abs(v) >= 1e5 || (Math.abs(v) < 1e-3 && v !== 0) ? v.toExponential(4) : String(Number(v.toPrecision(6)));
function drawLK(){
  const ink = twCol('--ink'), mut = twCol('--muted'), acc = twCol('--accent'), zer = twCol('--zero'), line = twCol('--line'), sans = twCol('--sans');
  const {a, b} = LK, P0 = lkAt(a, b), C = NIEM[LK.c], rmax = 1150;
  const ratio = r1 => Math.exp(P0.lt) + r1 * Math.exp(P0.ld);                            // lattice throat ÷ integral throat = Θ_L(i/s)
  { const {g, W, H} = twFit('w-lk1', 'c-lk1', 0.75), L = 56, B = H - 26, T = 14, Rr = W - 12;
    const y0 = 1, y1 = Math.max(ratio(rmax), 1 + 1e-9) * 1.02 + (ratio(rmax) - 1) * 0.04, X = r => L + (Rr - L) * r / rmax, Y = v => B - (B - T) * (v - y0) / (y1 - y0 || 1);
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(Rr, B); g.stroke();
    g.setLineDash([5, 4]); g.strokeStyle = mut; g.beginPath(); g.moveTo(L, Y(1)); g.lineTo(Rr, Y(1)); g.stroke(); g.setLineDash([]);
    g.strokeStyle = acc; g.lineWidth = 2; g.beginPath(); g.moveTo(X(0), Y(ratio(0))); g.lineTo(X(rmax), Y(ratio(rmax))); g.stroke();
    NIEM.forEach((L1, i) => { g.fillStyle = i === LK.c ? zer : (L1.roots === 0 ? acc : ink); g.beginPath(); g.arc(X(L1.roots), Y(ratio(L1.roots)), i === LK.c || L1.roots === 0 ? 5 : 3, 0, 7); g.fill(); });
    { const rb = 65520 / 691, xm = X(rb), ym = Y(ratio(rb)); g.fillStyle = mut; g.beginPath(); g.moveTo(xm, ym - 6); g.lineTo(xm + 6, ym); g.lineTo(xm, ym + 6); g.lineTo(xm - 6, ym); g.closePath(); g.fill();
      g.font = '11px ' + sans; g.fillText('genus mean (Siegel–Weil): E₁₂, at 65520/691 ≈ 94.8 roots', Math.min(xm + 10, Rr - 300), ym - 26); }
    g.fillStyle = mut; g.font = '11px ' + sans; [0, 240, 480, 720, 960].forEach(r => g.fillText(String(r), X(r) - 8, B + 15)); g.fillText('roots', Rr - 30, B + 15);
    g.fillText(lkFmt(y1), 4, T + 8); g.fillText('1', L - 12, Y(1) + 4); g.fillText('the integral throat', Rr - 112, Y(1) - 6);
    g.fillStyle = acc; g.fillText('Leech: ' + lkFmt(ratio(0)), X(0) + 8, Y(ratio(0)) - 12);
    g.fillStyle = zer; g.fillText(C.name + ': ' + lkFmt(ratio(C.roots)), Math.min(X(C.roots) + 10, Rr - 150), Y(ratio(C.roots)) + 16); }
  { const {g, W, H} = twFit('w-lk2', 'c-lk2', 0.75), L = 46, B = H - 26, T = 14, M = 6, q = Math.exp(-2 * Math.PI / P0.s);
    const terms = []; for (let m = 0; m <= M; m++) terms.push([lkShell(m) * Math.pow(q, m), lkShellL(C.roots, m) * Math.pow(q, m)]);
    const logs = terms.flat().filter(v => v > 0).map(Math.log10), lo = Math.floor(Math.min(...logs)) - 0.5, hi = Math.max(0, Math.ceil(Math.max(...logs))) + 0.3;
    const bw = (W - L - 12) / (M + 1), Y = v => B - (B - T) * (Math.log10(v) - lo) / (hi - lo);
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(W - 8, B); g.stroke();
    terms.forEach(([u, v], m) => { const x = L + m * bw + bw * 0.12;
      if (u > 0){ g.fillStyle = acc; g.fillRect(x, Y(u), bw * 0.36, B - Y(u)); } else { g.fillStyle = acc; g.font = '11px ' + sans; g.fillText('0', x + bw * 0.12, B - 4); }
      if (v > 0){ g.strokeStyle = zer; g.lineWidth = 1.6; g.strokeRect(x + bw * 0.40, Y(v), bw * 0.36, B - Y(v)); }
      g.fillStyle = mut; g.font = '11px ' + sans; g.fillText(String(m), x + bw * 0.3, B + 15); });
    g.fillStyle = mut; for (let e = Math.ceil(lo); e <= Math.floor(hi); e += Math.max(1, Math.round((hi - lo) / 5))) { g.fillText('1e' + e, 4, Y(Math.pow(10, e)) + 4); }
    g.fillText('shell m', W - 56, T + 10); }
  { const {g, W, H} = twFit('w-lk3', 'c-lk3', 0.55), L = 50, B = H - 26, T = 12, Rr = W - 10, A0 = -3, A1 = 2, K = 200;
    const pts = []; for (let j = 0; j <= K; j++){ const aa = A0 + (A1 - A0) * j / K; pts.push([aa, lkDepart(aa, b, 0), lkDepart(aa, b, C.roots)]); }
    const vals = pts.flatMap(p => [p[1], p[2]]).filter(Number.isFinite), lo = Math.min(...vals), hi = Math.max(...vals);
    const X = v => L + (Rr - L) * (v - A0) / (A1 - A0), Y = v => B - (B - T) * (v - lo) / (hi - lo || 1);
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(Rr, B); g.stroke();
    if (lo < 0 && hi > 0){ g.setLineDash([5, 4]); g.strokeStyle = mut; g.beginPath(); g.moveTo(L, Y(0)); g.lineTo(Rr, Y(0)); g.stroke(); g.setLineDash([]); }
    [[2, zer], [1, acc]].forEach(([k, col]) => { g.strokeStyle = col; g.lineWidth = 2; g.beginPath();
      pts.forEach((p, j) => j ? g.lineTo(X(p[0]), Y(p[k])) : g.moveTo(X(p[0]), Y(p[k]))); g.stroke(); });
    g.strokeStyle = ink; g.lineWidth = 1; g.beginPath(); g.moveTo(X(a), T); g.lineTo(X(a), B); g.stroke();
    g.fillStyle = mut; g.font = '11px ' + sans; [-3, -2, -1, 0, 1, 2].forEach(v => g.fillText(String(v), X(v) - 4, B + 15)); g.fillText('a', Rr - 10, B - 6);
    g.fillText('10^' + hi.toFixed(0), 4, T + 8); g.fillText('10^' + lo.toFixed(0), 4, B);
    g.fillStyle = acc; g.fillText('Leech', X(A0) + 6, Y(pts[0][1]) - 6); g.fillStyle = zer; g.fillText(C.name, X(A0) + 6, Y(pts[0][2]) - 6); }
  const exc = Math.exp(P0.li + P0.ld);
  $('lk-stats').innerHTML = [[lkFmt(P0.s), 's = e^{2a} + e^{2b}; the dual point is i/s'], [lkFmt(Math.exp(P0.li)), 'the integral throat cosh(a − b)^(−12)'],
    [lkFmt(Math.exp(P0.logT(0))), 'the Leech throat'], [lkFmt(Math.exp(P0.lt)), 'Leech ÷ integral = Θ_Leech(i/s) = (E₄³ − 720Δ)(i/s)'],
    [lkFmt(Math.exp(P0.ld)), 'Δ(i/s), positive'], [lkFmt(exc), 'each root adds cosh(a − b)^(−12) Δ(i/s)'],
    [lkFmt(Math.exp(P0.logT(C.roots))), C.name + ' (' + C.roots + ' roots): Leech + ' + C.roots + ' × that'],
    [lkFmt(Math.exp(P0.li) * ratio(65520 / 691)), 'the mass-weighted mean over the 24 = cosh(a − b)^(−12) E₁₂(i/s) (Siegel–Weil); Leech + (65520/691) × that']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('lk-galois').innerHTML = `<table class="tbl" style="width:100%;font-size:13px;border-collapse:collapse"><thead><tr><th style="text-align:left">prime p</th><th style="text-align:left">${C.name}'s shell minus Leech's: r τ(p)</th><th style="text-align:left">Deligne's bound 2 r p<sup>11/2</sup></th><th style="text-align:left">cos θ<sub>p</sub> = τ(p)/(2p<sup>11/2</sup>)</th></tr></thead><tbody>` +
    [2, 3, 5, 7, 11].map(p => { const t = lkTau[p], b = 2 * Math.pow(p, 5.5); return `<tr><td>${p}</td><td class="mono">${(C.roots ? C.roots * t : 0).toLocaleString('en-US')}</td><td class="mono">${C.roots ? '± ' + lkFmt(C.roots * b) : '0 (no roots)'}</td><td class="mono">${(t / b).toFixed(5)}</td></tr>`; }).join('') +
    `</tbody></table><div class="cap" style="margin-top:4px">the roots' imprint on the p-th shell is r times the Frobenius trace τ(p) of Δ's ℓ-adic Galois representation; Leech (r = 0) carries none</div>`;
  $('lk-cap1').innerHTML = `lattice throat ÷ integral throat for each class, against its roots 24h; the line has slope Δ(i/s) = ${lkFmt(Math.exp(P0.ld))} and its foot is Leech; dashed: the integral`;
  $('lk-cap2').innerHTML = `bars r(m) q<sup>m</sup>, q = e<sup>−2π/s</sup> = ${lkFmt(Math.exp(-2 * Math.PI / P0.s))}: filled Leech (1, 0, 196560, …), outlined ${C.name}; shell 0 is the integral, shell 1 the roots`;
  $('lk-cap3').innerHTML = `log₁₀(lattice throat ÷ integral throat − 1) over a, at b = ${b.toFixed(2)}. Where the throat is wide (a and b well below 0) Leech departs from the integral only at second order, 196560 q²${C.roots ? `, and ${C.name} at first order, ${C.roots} q` : ''} (q = e<sup>−2π/s</sup>)${C.roots ? ', so the roots are the gap between the curves' : ''}. Where it is narrow: both are far from the integral, and the lattice sees only its origin`; }
function renderLK(){ $('lkav').textContent = LK.a.toFixed(2); $('lkbv').textContent = LK.b.toFixed(2); drawLK(); }
function renderLKFacts(){
  $('lkc').innerHTML = NIEM.map((L1, i) => `<option value="${i}"${i === LK.c ? ' selected' : ''}>${L1.name} (${L1.roots} roots)</option>`).join('');
  $('lk-facts').innerHTML = [
    [`The throat over the Leech lattice is cosh(a − b)<sup>−12</sup> (E₄³ − 720Δ)(i/s), by the port's S law (Poisson for even unimodular lattices of ℝ<sup>24</sup>) and the tree's theta function of Leech; its shells are 1, 0, 196560; ${wref('RH.ThroatNodes.leech_throat_poisson')}, ${wref('RH.ThroatNodes.leech_shells')}, ${wref('RH.ThroatNodes.leech_throat_levels')}`],
    [`Over every even unimodular lattice of ℝ<sup>24</sup> the throat is the Leech throat plus r(1) cosh(a − b)<sup>−12</sup> Δ(i/s), and Δ is a positive real on the imaginary axis; ${wref('RH.ThroatNodes.lat_minus_leech')}, ${wref('RH.ThroatNodes.discriminant_imag')}, ${wref('RH.ThroatNodes.deltaR_pos')}`],
    [`Siegel–Weil on the throat: weighted by 1/|Aut|, with the orders from the tree's table of Conway and Sloane's values, the mean of the 24 theta series is the Eisenstein series E₁₂, so the mean throat is cosh(a − b)<sup>−12</sup> E₁₂(i/s), and the Leech throat is exactly (65520/691) cosh(a − b)<sup>−12</sup> Δ(i/s) below it: the diamond on the line; ${wref('RH.ThroatNodes.siegel_weil_theta')}, ${wref('RH.ThroatNodes.mass_throat_eisenstein')}, ${wref('RH.ThroatNodes.mass_minus_leech')}, ${wref('RH.ThroatNodes.leech_lt_mass')}`],
    [`The Galois side: shell by shell a lattice exceeds Leech by r τ(m), and on constantterm/gln's statements (hypotheses, not compiled in the tree) τ(p) is the trace of Frobenius at p in Δ's ℓ-adic Galois representation outside a finite set of primes, so each such shell's imprint is r times a Frobenius trace. At every prime it is at most 2r p<sup>11/2</sup>: Deligne's bound, on the same statements, and without them in the two halves of <a href="tau.html">the τ page</a>; ${wref('RH.ThroatNodes.shell_tau')}, ${wref('RH.ThroatNodes.shell_frobenius')}, ${wref('RH.ThroatNodes.shell_deligne')}, ${wref('RH.GLnGalois.isEigenform_delta')}, ${wref('RH.GLnGalois.deligneDelta_of_gln')}, ${wref('RH.GLnGalois.deligneBound_of_gln')}`],
    [`So the throat is minimal exactly at the lattices with no roots, which by the tree's Niemeier theorem are the Leech lattice alone, and among the 24 classes exactly at the one whose sphere packing is optimal; ${wref('RH.ThroatNodes.lat_throat_minimal_iff_leech')}, ${wref('RH.ThroatNodes.niemeier_throat_class23')}, ${wref('RH.ThroatNodes.golay_minus_leech_real')}`],
  ].map(([t]) => `<div>${t}</div>`).join('');
  $('lk-note').innerHTML = `Computed in the browser from the definitions: E₄ from σ₃, Δ from its product q ∏(1 − qⁿ)²⁴, both at y = 1/s and, below y = 1, by the
    weight-12 S law; the Leech shells from 65520(σ₁₁(m) − τ(m))/691 (leechQ_shell_sigma), the other lattices' from r<sub>L</sub>(m) = r<sub>Λ</sub>(m) + r<sub>L</sub>(1) τ(m)
    (lattice_count); the 24 root counts 24h read from the tree's table RH.Rank24Ladder.niemeier when the page is built.`; }
$('lka').addEventListener('input', e => { LK.a = +e.target.value; renderLK(); });
$('lkb').addEventListener('input', e => { LK.b = +e.target.value; renderLK(); });
$('lkc').addEventListener('change', e => { LK.c = +e.target.value; renderLK(); });
addEventListener('resize', () => drawLK());
renderLKFacts(); renderLK();
// ---------- the Galois side of Δ (RH.ThroatNodes.GaloisThroat; RH.GLnGalois): τ exactly, in BigInt, from Δ's product ----------
const GL = {N: 600, k: 0, c: 22, tau: null, primes: null};
function glInit(){ if (GL.tau) return; const M = 1200;
  const sig = new Array(M + 1).fill(0n); for (let d = 1; d <= M; d++) for (let m = d; m <= M; m += d) sig[m] += BigInt(d);
  const a = [1n]; for (let n = 1; n < M; n++){ let t = 0n; for (let k = 1; k <= n; k++) t += sig[k] * a[n - k]; a.push(-24n * t / BigInt(n)); }   // ∏(1 − qᵏ)²⁴: n aₙ = −24 Σ σ(k) a_{n−k}
  GL.tau = [0n]; for (let n = 1; n <= M; n++) GL.tau.push(a[n - 1]);                                                                      // τ(n) = a_{n−1}
  const isP = new Array(M + 1).fill(true); isP[0] = isP[1] = false; for (let i = 2; i * i <= M; i++) if (isP[i]) for (let j = i * i; j <= M; j += i) isP[j] = false;
  GL.primes = []; for (let p = 2; p <= M; p++) if (isP[p]) GL.primes.push(p); }
const glCos = p => Number(GL.tau[p]) / (2 * Math.pow(p, 5.5));                     // cos θ_p = τ(p)/(2p^{11/2})
function drawGL(){ glInit();
  const ink = twCol('--ink'), mut = twCol('--muted'), acc = twCol('--accent'), zer = twCol('--zero'), line = twCol('--line'), sans = twCol('--sans');
  const ps = GL.primes.filter(p => p <= GL.N), sel = GL.primes[GL.k], C = NIEM[GL.c], cs = ps.map(glCos), th = cs.map(c => Math.acos(Math.max(-1, Math.min(1, c))));
  { const {g, W, H} = twFit('w-gl1', 'c-gl1', 0.9), cx = W / 2, cy = H / 2, R = Math.min(W, H) * 0.4;
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(cx - R - 14, cy); g.lineTo(cx + R + 14, cy); g.moveTo(cx, cy - R - 14); g.lineTo(cx, cy + R + 14); g.stroke();
    g.strokeStyle = mut; g.lineWidth = 1.2; g.beginPath(); g.arc(cx, cy, R, 0, 7); g.stroke();
    g.fillStyle = acc; g.globalAlpha = 0.55; th.forEach(t => { [t, -t].forEach(u => { g.beginPath(); g.arc(cx + R * Math.cos(u), cy - R * Math.sin(u), 2.4, 0, 7); g.fill(); }); }); g.globalAlpha = 1;
    const ts = Math.acos(Math.max(-1, Math.min(1, glCos(sel)))); g.fillStyle = zer; [ts, -ts].forEach(u => { g.beginPath(); g.arc(cx + R * Math.cos(u), cy - R * Math.sin(u), 6, 0, 7); g.fill(); });
    g.strokeStyle = zer; g.setLineDash([4, 3]); g.beginPath(); g.moveTo(cx + R * Math.cos(ts), cy - R * Math.sin(ts)); g.lineTo(cx + R * Math.cos(ts), cy + R * Math.sin(ts)); g.stroke(); g.setLineDash([]);
    g.fillStyle = mut; g.font = '11px ' + sans; g.fillText('1', cx + R + 4, cy - 4); g.fillText('−1', cx - R - 18, cy - 4);
    g.fillStyle = zer; g.fillText('p = ' + sel + ': e^(±iθ)', cx + R * Math.cos(ts) + 8, cy - R * Math.sin(ts) - 8); g.fillText('cos θ', cx + R * Math.cos(ts) - 14, cy + 14); }
  { const {g, W, H} = twFit('w-gl2', 'c-gl2', 0.9), L = 40, B = H - 26, T = 14, Rr = W - 10, nb = 12, cnt = new Array(nb).fill(0);
    th.forEach(t => { cnt[Math.min(nb - 1, Math.floor(t / Math.PI * nb))]++; });
    const dens = t => (2 / Math.PI) * Math.sin(t) ** 2 * ps.length * (Math.PI / nb), ymax = Math.max(...cnt, dens(Math.PI / 2)) * 1.12;
    const X = t => L + (Rr - L) * t / Math.PI, Y = v => B - (B - T) * v / ymax;
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.lineTo(Rr, B); g.stroke();
    cnt.forEach((c, i) => { g.fillStyle = acc; g.globalAlpha = 0.75; g.fillRect(X(i * Math.PI / nb) + 1, Y(c), (Rr - L) / nb - 2, B - Y(c)); }); g.globalAlpha = 1;
    g.strokeStyle = zer; g.lineWidth = 2; g.beginPath(); for (let j = 0; j <= 200; j++){ const t = Math.PI * j / 200; j ? g.lineTo(X(t), Y(dens(t))) : g.moveTo(X(t), Y(dens(t))); } g.stroke();
    g.fillStyle = mut; g.font = '11px ' + sans; [['0', 0], ['π/2', Math.PI / 2], ['π', Math.PI]].forEach(([l, t]) => g.fillText(l, X(t) - 6, B + 15)); g.fillText('θ_p', Rr - 22, B - 6);
    g.fillText(String(Math.round(ymax)), 4, T + 8); }
  { const {g, W, H} = twFit('w-gl3', 'c-gl3', 0.5), L = 40, B = H - 28, T = 12, Rr = W - 10, show = GL.primes.slice(0, 15), bw = (Rr - L) / show.length, Y = v => T + (B - T) * (1 - v) / 2;
    g.strokeStyle = line; g.lineWidth = 1; g.beginPath(); g.moveTo(L, T); g.lineTo(L, B); g.stroke();
    g.setLineDash([5, 4]); g.strokeStyle = mut; [1, -1].forEach(v => { g.beginPath(); g.moveTo(L, Y(v)); g.lineTo(Rr, Y(v)); g.stroke(); }); g.setLineDash([]);
    g.strokeStyle = line; g.beginPath(); g.moveTo(L, Y(0)); g.lineTo(Rr, Y(0)); g.stroke();
    show.forEach((p, i) => { const v = C.roots ? glCos(p) : 0, x = L + i * bw + bw * 0.2; g.fillStyle = p === sel ? zer : acc; g.fillRect(x, Math.min(Y(v), Y(0)), bw * 0.6, Math.abs(Y(v) - Y(0)) || 1);
      g.fillStyle = mut; g.font = '10px ' + sans; g.fillText(String(p), x, B + 14); });
    g.fillStyle = mut; g.font = '11px ' + sans; g.fillText('+1', 6, Y(1) + 4); g.fillText('−1', 6, Y(-1) + 4); g.fillText('0', 14, Y(0) + 4); g.fillText('prime p', Rr - 44, B + 26); }
  const tp = GL.tau[sel], b = 2 * Math.pow(sel, 5.5), cmax = Math.max(...cs.map(Math.abs));
  $('gl-stats').innerHTML = [[sel, 'the prime p chosen'], [tp.toLocaleString('en-US'), 'τ(p): the trace of Frobenius at p'], [lkFmt(Math.pow(sel, 11)), 'p¹¹: its determinant'],
    [lkFmt(glCos(sel)), 'cos θ_p = τ(p)/(2p^{11/2})'], [(Math.acos(glCos(sel)) * 180 / Math.PI).toFixed(3) + '°', 'θ_p, the angle of the rotation'],
    [C.roots ? (BigInt(C.roots) * tp).toLocaleString('en-US') : '0', C.name + ': its p-th shell minus Leech\'s, r τ(p), r = ' + C.roots],
    [C.roots ? '± ' + lkFmt(C.roots * b) : '0', 'Deligne\'s bound for that, 2r p^{11/2}'], [lkFmt(cmax), 'largest |cos θ_p| for p ≤ ' + GL.N + ' (Deligne: at most 1)']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('gl-cap1').innerHTML = `the eigenvalues e<sup>±iθ<sub>p</sub></sup> of Frobenius over p<sup>11/2</sup>, for the ${ps.length} primes p ≤ ${GL.N}; red: p = ${sel}, whose cos θ is the dashed foot`;
  $('gl-cap2').innerHTML = `histogram of θ<sub>p</sub> for the ${ps.length} primes p ≤ ${GL.N}; curve: (2/π) sin²θ, the Sato–Tate law (computed here; for Δ a theorem of 2011, not in the tree)`;
  $('gl-cap3').innerHTML = C.roots ? `${C.name} (r = ${C.roots}): (its p-th shell − Leech's)/(2r p<sup>11/2</sup>) = cos θ<sub>p</sub> for the first 15 primes; the same bars for every lattice with roots, inside Deligne's band ±1` : `Leech: no roots, so no imprint at any prime`; }
function renderGL(){ $('glNv').textContent = GL.N; $('glkv').textContent = (glInit(), GL.primes[GL.k]); drawGL(); }
function renderGLFacts(){
  $('glc').innerHTML = NIEM.map((L1, i) => `<option value="${i}"${i === GL.c ? ' selected' : ''}>${L1.name} (${L1.roots} roots)</option>`).join('');
  $('gl-facts').innerHTML = [
    [`Shell by shell a lattice exceeds Leech by r τ(m), with no hypothesis; ${wref('RH.ThroatNodes.shell_tau')}, ${wref('RH.ThroatNodes.lat_throat_shells')}`],
    [`Δ is an eigenform of weight 12 with eigenvalues τ(p)/p<sup>11/2</sup>, with no hypothesis; Deligne's ℓ-adic representation of Δ on two of constantterm/gln's statements (hypotheses), and |τ(p)| ≤ 2p<sup>11/2</sup> on them too, or without them in the two halves of the τ page; ${wref('RH.GLnGalois.isEigenform_delta')}, ${wref('RH.GLnGalois.deligneDelta_of_gln')}, ${wref('RH.GLnGalois.deligneBound_of_gln')}`],
    [`So each prime shell's imprint is r times a Frobenius trace, outside a finite set of primes, and at most 2r p<sup>11/2</sup> at every prime; ${wref('RH.ThroatNodes.shell_frobenius')}, ${wref('RH.ThroatNodes.shell_deligne')}, ${wref('RH.ThroatNodes.galois_throat')}`],
  ].map(([t]) => `<div>${t}</div>`).join('');
  $('gl-note').innerHTML = `Computed in the browser: τ(1), …, τ(1200) exactly, in integers, from the logarithmic derivative of ∏(1 − qᵏ)²⁴ (n aₙ = −24 Σ σ(k) a<sub>n−k</sub>),
    the primes by a sieve; θ<sub>p</sub> = arccos(τ(p)/(2p<sup>11/2</sup>)). That every cos θ<sub>p</sub> lies in [−1, 1] is checked on screen for the primes shown and
    is Deligne's theorem for all; in the tree it is proved in two halves that Lean cannot yet load together (the τ page), and it also follows from the gln statements. The lattices' root counts come from the tree's table, as above.`; }
$('glN').addEventListener('input', e => { GL.N = +e.target.value; renderGL(); });
$('glk').addEventListener('input', e => { GL.k = +e.target.value; renderGL(); });
$('glc').addEventListener('change', e => { GL.c = +e.target.value; renderGL(); });
addEventListener('resize', () => drawGL());
renderGLFacts(); renderGL();



renderDkFacts(); renderDk();
renderFacts(); renderSpiral(); renderZFacts(); renderTurn(); renderZP(); renderArrows(); renderPhase(); renderAllText(); renderHeat(); renderLine();
let rz = 0; const onRZ = () => { clearTimeout(rz); rz = setTimeout(() => { renderDk(); renderSpiral(); renderTurn(); renderZP(); renderArrows(); renderPhase(); renderHeat(); renderLine(); }, 120); }; addEventListener('resize', onRZ); if (window.ResizeObserver) new ResizeObserver(onRZ).observe(document.querySelector('main'));

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
