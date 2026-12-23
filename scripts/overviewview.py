#!/usr/bin/env python3
"""scripts/overviewview.py — write dag/viewer/overview.html: one map of the whole record. Every area (ζ and L-functions, gauge theory,
black holes, Brandt graphs and the shtuka, codes and lattices, the billiard and the M-theory vacuum, the holes placed, the
arithmetic of abc / Frey / BSD) is joined to three hubs: the Hecke quadratic X² − λX + q, the rapidity ½ log q, and the modular
table. Each link is labelled by the Lean statements that make it; each statement is looked up in dag/graph.jsonl and
dag/routes.jsonl (its module, its open flag), and the generator stops if one is missing. The counts of dependency edges between
areas are read from dag/graph.jsonl by namespace. No library. Run from the repo root with /usr/bin/python3."""
import collections, html, json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

# areas: (key, title, page, namespace prefixes)
AREAS = [
    ('zeta', 'ζ and L-functions', 'zeros.html', ['RH', 'RH.TieOut', 'RH.Thesis.Xi', 'RH.Golden', 'RH.PhotonSector', 'RH.OpenAIERH', 'RH.ProofStitch',
     'RH.AlpoClose', 'RH.KnotsPrimes', 'RH.DedekindLine', 'RH.Hub', 'RH.Stitch', 'RH.ConnectLeeYang', 'RH.Thesis.Transfer',
     'RH.Thesis.PhotonFree', 'RH.SelbergHalf']),
    ('gauge', 'Gauge theory', 'torus.html', ['RH.WilsonLoops', 'RH.WilsonBessel', 'RH.WilsonHecke', 'RH.WilsonEdgeODE', 'RH.WilsonTorus',
     'RH.MigdalJoin', 'RH.ClassGaugeBridge', 'RH.HeckeGauge', 'RH.HeckeAngleLaw', 'RH.YangMillsTheta', 'RH.SU3Torus', 'RH.EisensteinCount', 'YMCentre',
     'YangMills', 'YMIRBasin', 'StatementsV3', 'RH.YMDictionary', 'RH.BrandtLoops', 'RH.TensorLoops']),
    ('holes', 'Black holes', 'physics.html', ['RH.HeckeHoles', 'RH.KerrCFT', 'RH.HorizonHecke', 'RH.HorizonFreeEnergy', 'RH.FabricEntropy',
     'RH.KerrComplexTime', 'RH.KerrOfRH', 'RH.HawkingPage', 'RH.HawkingRungs', 'RH.ModularHole', 'RH.ModularHoleZ', 'RH.LadderHoles',
     'RH.RungHoles', 'RH.GlobalHoles', 'RH.Rank24Holes', 'RH.PrimonAverage']),
    ('rapidity', 'The rapidity ½ log q', 'physics.html', ['RH.BoostRotation', 'RH.DoubleCopy', 'RH.LucasDiophantine', 'RH.TreeTrapping',
     'RH.GapSurvival', 'RH.TouchStep', 'RH.ExchangeCoupling', 'RH.TensorPhysics']),
    ('shtuka', 'Brandt graphs, shtuka', 'shtuka.html', ['RH.ShtukaFamily', 'RH.AbsoluteShtuka', 'RH.GlobalShtuka', 'RH.HurwitzShtuka',
     'RH.GaussianShtuka', 'RH.ShtukaMassLaw', 'RH.ShtukaThree', 'RH.ShtukaRungs', 'RH.ShtukaRH', 'RH.CdBalance', 'RH.GluedGenus',
     'RH.Rank16Holonomy', 'RH.Rank24Ladder', 'RH.EsTower', 'RH.BrandtTower', 'RH.HeckeTau', 'RH.MassCongruence', 'RH.HeckeLeeYang',
     'RH.VertexWalks', 'RH.EichlerRelation']),
    ('codes', 'Codes and lattices', 'codes.html', ['RH.CodeLadder', 'RH.CodeDescent', 'RH.Turyn', 'RH.TwistLadder', 'RH.PrimeLadder',
     'RH.LeechLattice', 'RH.CodeZeta', 'RH.E8Anisotropy', 'RH.LisiTriality', 'RH.OpenAIERH.Tensor', 'RH.E8Modular', 'RH.E8Harmonic']),
    ('cosmos', 'Billiard, M-theory vacuum', 'shtuka.html', ['RH.BilliardBound', 'RH.HartnollTurok', 'RH.HartnollTurokVacuum',
     'RH.FriedmannBilliard', 'RH.ReferenceWell', 'RH.DeSitterWell', 'RH.WallLattice', 'RH.WallFlux', 'RH.FluxQuaternion',
     'RH.FluxQuantumNumbers', 'RH.RamifiedFrobenius', 'RH.PizerOrder', 'RH.QuaternionRung', 'RH.SheetSwap', 'RH.VacuumUniverse',
     'RH.HeckeDimension']),
    ('placed', 'The holes placed', 'torus.html', ['RH.HolePlacement', 'RH.HoleRotation']),
    ('arith', 'abc, Frey, Beal, BSD', 'index.html#/live', ['RH.AbcRow', 'RH.AbcEffective', 'RH.AbcSubspace', 'RH.BealBridge', 'RH.FreyStitch',
     'RH.FreyCollapse', 'RH.MordellWeil', 'RH.BsdRank', 'RH.FLTRamanujan', 'RH.ERHBridge']),
]

# the links: (from, to, short label, plain sentence, Lean statements)
LINKS = [
    ('holes', 'quad', 'horizon = Hecke factor', 'A black hole\'s horizon equation is the Hecke quadratic of a prime: its horizons are the Frobenius roots over 2.',
     ['RH.HeckeHoles.kerrDelta_hole', 'RH.HorizonHecke.horizon_is_hecke_factor']),
    ('shtuka', 'quad', 'Frobenius at ℓ', 'On the shtuka\'s genus, Frobenius at each prime ℓ is the Hecke polynomial X² − aX + ℓ; Ramanujan\'s Δ gives a hole at every prime.',
     ['RH.ShtukaRungs.shtuka_rungs', 'RH.LadderHoles.tau_hole_iff']),
    ('codes', 'quad', 'code zeta = holes', 'The zeta functions of the Hamming and Golay codes factor into holes of degree 2.',
     ['RH.CodeZeta.hamming_hole', 'RH.CodeZeta.golay_holes']),
    ('cosmos', 'quad', 'vacuum = Hecke factor', 'The M-theory volume potential is the Hecke quadratic; the sign of the vacuum energy is the regime of the hole.',
     ['RH.DeSitterWell.pot_hecke', 'RH.DeSitterWell.vacuum_regime']),
    ('placed', 'quad', 'root √q e^δ', 'Each hole is glued by its Frobenius root √q e^δ, a root of X² − 2√q cosh δ X + q.',
     ['RH.HoleRotation.root_quadratic']),
    ('quad', 'rapidity', 'λ = 2√q cosh δ', 'The photon is λ = q + 1 = 2√q cosh(½ log q); matter is the same formula at imaginary rapidity.',
     ['RH.BoostRotation.vacuum_eq', 'RH.HoleRotation.photon_root']),
    ('gauge', 'rapidity', 'W₁ = sech η', 'The gauge coupling matched to degree q has Wilson weight 2√q/(q + 1) = sech(½ log q); as q → 1 it is the continuum.',
     ['RH.ClassGaugeBridge.couplingStar_spec', 'RH.YangMillsTheta.tendsto_matchedCoupling_mul_sq']),
    ('holes', 'rapidity', 'temperatures, horizon ratio', 'The Kerr/CFT temperatures of a prime\'s hole are cosh and sinh of the rapidity; its horizon ratio is q = e^{2η}.',
     ['RH.KerrCFT.photon_temps', 'RH.TensorPhysics.band_eq_horizon_ratio']),
    ('zeta', 'rapidity', 'touch ½ log p', 'A prime\'s touch is ½ log p; its periodic orbit has length log p.',
     ['RH.TouchStep.touch_eq', 'RH.KnotsPrimes.orbit_weight']),
    ('gauge', 'shtuka', 'Hecke = Wilson loops', 'The Brandt graph\'s Hecke operators act as Wilson-loop characters; every cusp mode lies below the Wilson area law.',
     ['RH.BrandtLoops.cusp_below_wilson', 'RH.WilsonEdgeODE.wilson_sandwich']),
    ('gauge', 'zeta', 'torus → ζ', 'The SU(2) lattice torus has a continuum limit whose area transform is Γ(s) ζ(2s); SU(3)\'s is Γ(s) 3^s (ζ L(χ₋₃) − ζ(2s)): its Casimir is the Eisenstein norm, and the ideals of ℤ[ω] count the lattice points.',
     ['RH.YangMillsTheta.lattice_yangMills_zeta', 'RH.EisensteinCount.mellin_su3Torus_eq']),
    ('shtuka', 'zeta', 'shtuka → L', 'The shtuka\'s Frobenius determinants are Euler factors; the two outside proofs meet on one shtuka.',
     ['RH.ShtukaRH.shtuka_rh', 'RH.ProofStitch.shtuka_picture_proved']),
    ('codes', 'shtuka', 'codes build rungs', 'Doubly-even self-dual codes give the even unimodular lattices of the shtuka\'s rungs; Leech counts the rank-16 gap with 691.',
     ['RH.CodeLadder.even_unimodular_of_code', 'RH.PrimeLadder.three_ladders', 'RH.Rank24Ladder.gap16_leech']),
    ('cosmos', 'codes', 'fluxes are E₈ roots', 'The vacuum\'s fluxes are roots of E₈, and E₈\'s first departure from roundness is Ramanujan\'s τ.',
     ['RH.WallLattice.fluxes_in_E8', 'RH.LisiTriality.e8_defect_eq_tau_all']),
    ('cosmos', 'table', 'Hecke wave', 'On Hartnoll–Yang\'s table a wave exists that is a Hecke eigenfunction at every prime, on Re s = ½; de Sitter is the critical line.',
     ['RH.BilliardBound.exists_hecke_wave', 'RH.HartnollTurokVacuum.vacuum_selberg', 'RH.QuaternionRung.hurwitz_hecke']),
    ('cosmos', 'zeta', 'wave → L(Sym²)', 'Every odd Hecke wave on the table has Fourier coefficients C₁ b(n) with Hecke\'s recursion and an entire completed L-function with a functional equation, which is never ζ(s − it) ζ(s + it); its Rankin–Selberg integral against E(z, σ) is ζ(σ) L(Sym², σ)/ζ(2σ) on σ > 1, so b(n) is Ramanujan on average.',
     ['RH.BilliardBound.HeckeWave.coeff_numbers', 'RH.BilliardBound.HeckeWave.fe', 'RH.BilliardBound.HeckeWave.no_global_character',
      'RH.BilliardBound.HeckeWave.rankin_symSq', 'RH.BilliardBound.HeckeWave.rankin_average']),
    ('holes', 'zeta', 'cold rung = Re s = ½', 'The half of every dimension, (D − 1)/2 = planes + ½, is the zero-temperature rung: Hawking\'s κ = Ω·2πT_R, the right temperature, the gap between the horizons and the Myers–Perry ratio − ½ all vanish exactly at D = 2, where the Frobenius swap is time reversal on Re s = ½; the left temperature\'s rapidity is s − ½, Hartnoll\'s gas converges on Re s > ½, and Turok\'s static universe is the cold hole.',
     ['RH.HawkingRungs.half_is_cold_rung', 'RH.HawkingRungs.cold_rung_wired', 'RH.HawkingRungs.kap_eq_omg_mul_tR',
      'RH.HawkingRungs.twoPi_tL_rpow', 'RH.HawkingRungs.gas_half_line', 'RH.HawkingRungs.turok_cold_iff']),
    ('placed', 'table', 'hole = point of the table', 'A hole glued with rotation is a torus whose shape is a point of the table; distance between holes is hyperbolic.',
     ['RH.HoleRotation.shape_turn', 'RH.HoleRotation.cosh_dist_holes']),
    ('zeta', 'table', 'Re s = ½', 'An eigenvalue above ¼ on the table is exactly Re s = ½.',
     ['RH.SelbergHalf.selberg_iff']),
    ('placed', 'zeta', 'one dimension per prime', 'A prime\'s hole is a loop of length log p; two primes never share one line.',
     ['RH.HolePlacement.holeBand_fundamental', 'RH.HolePlacement.short_band_two_primes']),
    ('arith', 'zeta', 'abc, Frey, Beal', 'OpenAI\'s abc is Alpöge\'s height form at ℚ and Szpiro for Frey curves; Beal lands on the shtuka\'s Szpiro line; Mordell–Weil on the tree\'s curves.',
     ['RH.AbcRow.abc_iff_height_rat', 'RH.FreyStitch.abc_iff_freySzpiro', 'RH.BealBridge.beal_on_shtuka', 'RH.MordellWeil.fg_and_canon_pos']),
    ('shtuka', 'quad', 'Lee–Yang circle', 'Every Hecke gluing with reciprocity is a Lee–Yang Ising model: its zeros lie on the unit circle.',
     ['RH.HeckeLeeYang.leeYang_circle']),
]

LABEL_T = {('codes', 'quad'): 0.2, ('cosmos', 'zeta'): 0.3}   # where along a link its label sits, when the middle is taken

HUBS = {'quad': ('The Hecke quadratic', 'X² − λX + q'), 'rapidity': ('The rapidity', 'η = ½ log q'), 'table': ('The table', 'PGL₂(ℤ)\\ℍ')}
POS = {'zeta': (500, 62), 'quad': (500, 300), 'rapidity': (335, 445), 'table': (665, 445),
       'gauge': (120, 200), 'holes': (880, 200), 'shtuka': (120, 450), 'codes': (230, 630), 'arith': (850, 62),
       'placed': (770, 630), 'cosmos': (880, 450)}


def main():
    G = {(j := json.loads(l))['name']: j for l in open(P('dag', 'graph.jsonl'), encoding='utf-8') if l.strip()}
    R = {(j := json.loads(l))['name']: j for l in open(P('dag', 'routes.jsonl'), encoding='utf-8') if l.strip()}
    # resolve the statements; '*suffix' picks the one statement with that last component in an area's namespaces
    missing, links = [], []
    for a, b, lab, sent, names in LINKS:
        got = []
        for n in names:
            if n.startswith('*'):
                hit = [x for x in G if x.endswith('.' + n[1:]) and x.startswith('RH.BsdRank')]
                n = hit[0] if hit else n
            if n not in G:
                missing.append(n)
                continue
            r = R.get(n, {})
            got.append({'n': n, 'm': G[n]['module'], 'open': bool(r.get('open'))})
        links.append({'a': a, 'b': b, 'l': lab, 's': sent, 'L': got, 't': LABEL_T.get((a, b), 0.5)})
    if missing:
        sys.exit(f'overview: statements not on the map: {missing}')
    # areas by longest namespace prefix
    pref = sorted(((p, k) for k, _, _, ps in AREAS for p in ps), key=lambda x: -len(x[0]))
    def area(ns):
        for p, k in pref:
            if ns == p or (p != 'RH' and ns.startswith(p + '.')):
                return k
        return None
    ar = {n: area(g['namespace']) for n, g in G.items()}
    count = collections.Counter(v for v in ar.values() if v)
    edges = collections.Counter()
    for n, g in G.items():
        a = ar[n]
        for d in g['deps']:
            b = ar.get(d)
            if a and b and a != b:
                edges[tuple(sorted((a, b)))] += 1
    data = {'areas': [{'k': k, 't': t, 'page': pg, 'ns': ps, 'c': count.get(k, 0)} for k, t, pg, ps in AREAS],
            'hubs': {k: {'t': t, 's': s} for k, (t, s) in HUBS.items()}, 'pos': POS, 'links': links,
            'edges': [{'a': a, 'b': b, 'c': c} for (a, b), c in sorted(edges.items(), key=lambda x: -x[1])],
            'total': len(G)}
    css = open(P('scripts', 'towerview.py'), encoding='utf-8').read()
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'overview.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(HTML.replace('__CSS__', css).replace('__DATA__', blob))
    print(f'overview: {len(AREAS)} areas, {len(links)} links, {sum(len(l["L"]) for l in links)} statements '
          f'({sum(1 for l in links for x in l["L"] if x["open"])} open); {sum(count.values())} statements in the areas, '
          f'{sum(edges.values())} dependency edges between them; wrote dag/viewer/overview.html ({os.path.getsize(out) // 1024} KB)')


HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Overview: how it fits together</title>
__CSS__
<style>
.ln{stroke:var(--edge);stroke-width:2;fill:none;cursor:pointer} .ln:hover,.ln.on{stroke:var(--accent);stroke-width:3.5}
.lt{fill:var(--muted);font:11px var(--sans);pointer-events:none} .lbg{fill:var(--bg);opacity:.9}
.nd{cursor:pointer} .nd rect{fill:var(--panel);stroke:var(--line);stroke-width:1.4} .nd:hover rect{stroke:var(--accent);stroke-width:2.4}
.nd text{fill:var(--ink);font:600 13px var(--sans)} .nd text.s{fill:var(--muted);font:11px var(--sans)}
.hb ellipse{fill:var(--photon-bg);stroke:var(--photon);stroke-width:1.8} .hb text{fill:var(--ink);font:600 13px var(--sans)} .hb text.s{font:12px var(--mono);font-weight:400}
.zt rect{stroke:var(--hi);stroke-width:2}
#tip{position:fixed;z-index:20;display:none;max-width:440px;background:var(--panel);border:1px solid var(--line);border-radius:8px;
  padding:8px 10px;font-size:13px;box-shadow:0 6px 24px rgba(0,0,0,.18);pointer-events:none}
code{font-family:var(--mono);font-size:12px} .ok{color:#2f7d4f} .bad{color:var(--hi)}
#links td,#links th,#mx td,#mx th{text-align:left;vertical-align:top}
</style>
</head>
<body>
<header>
  <h1>Overview</h1>
  <nav class="sec"><a href="#map">The map</a><a href="#links-sec">Every link</a><a href="#counts">Edges between areas</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="torus.html">Holes, tori and ζ</a><a href="physics.html">The physics</a><a href="shtuka.html">Shtuka</a><a href="codes.html">Codes</a><a href="kerr.html">Kerr</a><a href="loops.html">Loops</a><a href="zeros.html">Zeros</a><a href="routes.html">Routes</a><a href="index.html#/live">Statement graph</a></nav></details>
</header>
<div id="tip"></div>
<main>
<section id="map"><h2>How it fits together</h2>
<div class="card">
  <p style="margin-top:0">Every area of the record meets the others at three places. <b>The Hecke quadratic</b> <span class="mono">X² − λX + q</span>:
  a prime's Hecke operator, a black hole's horizon equation, a factor of a code's zeta function, the potential of the M-theory vacuum.
  <b>The rapidity</b> <span class="mono">½ log q</span>: the photon's stretch, the gauge coupling, the touch of a prime's hole, the length of its
  orbit. <b>The table</b> <span class="mono">PGL₂(ℤ)\ℍ</span>: the billiard near a singularity, where the Hecke wave lives and where every hole
  sits as a torus. ζ and its L-functions are where the lines land. Hover a link for the Lean statements that make it; click an area to open
  its page.</p>
  <svg id="map-svg" viewBox="0 0 1000 670"></svg>
  <p class="note" id="mapnote"></p>
</div></section>

<section id="links-sec"><h2>Every link</h2>
<div class="card" style="overflow-x:auto"><table id="links"></table></div></section>

<section id="counts"><h2>Edges between areas</h2>
<div class="card" style="overflow-x:auto"><p class="note" style="margin-top:0">Dependency edges between the areas' statements, read from
<span class="mono">dag/graph.jsonl</span> (a statement's area is its namespace's). They count how much Lean already joins two areas, the
links above included.</p><table id="mx"></table></div></section>
</main>
<script>
const D = __DATA__;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const A = {}; D.areas.forEach(a => A[a.k] = a);
const title = k => A[k] ? A[k].t : D.hubs[k].t;
const st = x => x.open ? '<span class="bad">open</span>' : '<span class="ok">closed in Lean</span>';
function box(k) { const [x, y] = D.pos[k]; return {x, y, w: Math.max(k === 'zeta' ? 230 : 180, A[k].t.length * 7.6 + 24), h: k === 'zeta' ? 56 : 52}; }
function draw() {
  let s = '';
  D.links.forEach((l, i) => {
    const [x1, y1] = D.pos[l.a], [x2, y2] = D.pos[l.b], mx = (x1 + x2) / 2, my = (y1 + y2) / 2;
    s += `<path class="ln" data-i="${i}" d="M${x1} ${y1} Q ${mx + (y2 - y1) * 0.08} ${my - (x2 - x1) * 0.08} ${x2} ${y2}"/>`;
  });
  Object.entries(D.hubs).forEach(([k, h]) => { const [x, y] = D.pos[k];
    const c = A[k] ? `<text class="s" text-anchor="middle" x="${x}" y="${y + 30}" style="font:11px var(--sans);fill:var(--muted)">${A[k].c} statements</text>` : '';
    s += `<g class="hb"><ellipse cx="${x}" cy="${y + (A[k] ? 6 : 0)}" rx="100" ry="${A[k] ? 42 : 36}"/><text text-anchor="middle" x="${x}" y="${y - 3}">${esc(h.t)}</text><text class="s" text-anchor="middle" x="${x}" y="${y + 15}">${esc(h.s)}</text>${c}</g>`; });
  D.areas.forEach(a => { if (D.hubs[a.k]) return; const b = box(a.k);
    s += `<g class="nd ${a.k === 'zeta' ? 'zt' : ''}" data-k="${a.k}"><rect x="${b.x - b.w / 2}" y="${b.y - b.h / 2}" width="${b.w}" height="${b.h}" rx="10"/>` +
      `<text text-anchor="middle" x="${b.x}" y="${b.y - 3}">${esc(a.t)}</text><text class="s" text-anchor="middle" x="${b.x}" y="${b.y + 15}">${a.c} statements</text></g>`; });
  D.links.forEach((l, i) => {
    const [x1, y1] = D.pos[l.a], [x2, y2] = D.pos[l.b], mx = x1 + (x2 - x1) * l.t + (y2 - y1) * 0.04, my = y1 + (y2 - y1) * l.t - (x2 - x1) * 0.04;
    const w = l.l.length * 5.6 + 8;
    s += `<rect class="lbg" x="${mx - w / 2}" y="${my - 9}" width="${w}" height="15" rx="4"/><text class="lt" text-anchor="middle" x="${mx}" y="${my + 2}">${esc(l.l)}</text>`;
  });
  $('map-svg').innerHTML = s;
  const tip = $('tip'), show = (e, h) => { tip.innerHTML = h; tip.style.display = 'block'; tip.style.left = Math.min(e.clientX + 14, innerWidth - 460) + 'px'; tip.style.top = (e.clientY + 14) + 'px'; };
  $('map-svg').querySelectorAll('.ln').forEach(p => { const l = D.links[+p.dataset.i];
    p.addEventListener('mousemove', e => show(e, `<b>${esc(title(l.a))} — ${esc(title(l.b))}</b><br>${esc(l.s)}<br>` + l.L.map(x => `<code>${esc(x.n)}</code> ${st(x)}`).join('<br>')));
    p.addEventListener('mouseleave', () => tip.style.display = 'none'); });
  $('map-svg').querySelectorAll('.nd').forEach(g => { const a = A[g.dataset.k];
    g.addEventListener('mousemove', e => show(e, `<b>${esc(a.t)}</b>: ${a.c} statements<br><span class="muted">${esc(a.ns.join(', '))}</span><br>click to open <code>${esc(a.page)}</code>`));
    g.addEventListener('mouseleave', () => tip.style.display = 'none');
    g.addEventListener('click', () => location.href = a.page); });
  const n = D.links.reduce((t, l) => t + l.L.length, 0), o = D.links.reduce((t, l) => t + l.L.filter(x => x.open).length, 0);
  $('mapnote').textContent = `${D.links.length} links resting on ${n} statements, ${n - o} closed in Lean and ${o} open; ` +
    `${D.areas.reduce((t, a) => t + a.c, 0)} of the map's ${D.total} statements fall in these areas.`;
}
function tables() {
  $('links').innerHTML = '<tr><th>between</th><th>what it says</th><th>Lean</th></tr>' + D.links.map(l =>
    `<tr><td>${esc(title(l.a))} — ${esc(title(l.b))}</td><td>${esc(l.s)}</td><td>${l.L.map(x => `<code>${esc(x.n)}</code> ${st(x)}`).join('<br>')}</td></tr>`).join('');
  $('mx').innerHTML = '<tr><th>areas</th><th>edges</th></tr>' + D.edges.map(e => `<tr><td>${esc(title(e.a))} — ${esc(title(e.b))}</td><td class="mono">${e.c}</td></tr>`).join('');
}
draw(); tables();
</script>
</body>
</html>
"""

if __name__ == '__main__':
    main()
