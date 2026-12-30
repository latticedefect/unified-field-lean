#!/usr/bin/env python3
"""scripts/viewer_nav.py — the one frame of every page of dag/viewer: its menu, the strip at its top, the links at its foot, one page width.

SECTIONS below is the one list of pages: section, page, title, kind, and one line saying what the page holds, what is proved and what is open.
From it every page gets
  - the Pages menu, grouped by section, inside `<details><summary>Pages ▾</summary><nav …>…</nav></details>`;
  - a strip at the top of its text: the way back to the overview, the section, the kind of page, and the line;
  - at its foot, the page before and the page after in its section;
and overviewview.py draws the site's contents from the same list. The kinds are
  now      about what the tree proves today; kept current;
  picture  objects drawn from their definitions; the theorems beside them are cited;
  record   what was found on the dates it names; its statuses are of that date, and the line says what has changed since.

THE TEMPLATE of a subject page (scripts/notepage.py writes them; hodgeview.py is the pattern to copy), in this order:
  1. the question, in ordinary words, with what is proved and what is not in a marked box;
  2. the statement: the Lean definitions copied from the files on every run, each term explained beside them;
  3. the pictures, each computed in the page from the definitions, each with the theorem it shows;
  4. what follows from it, and what it shares with the other pages;
  5. what is missing;
  6. the theorems on the page, with the words of their Lean files; every one on the three standard axioms, or the generator stops.

This script writes only what is named above and three blocks of its own: `#vnav-css` before `</head>`, `#vnav-top` and `#vnav-foot`, and
`#vnav-js` before `</body>`. Run it after any generator: `/usr/bin/python3 scripts/viewer_nav.py`. A new page is added to SECTIONS; a page
not listed there, or listed and missing, stops the script.

2026-12-27 (Tom: "can you make sure the nav is all good"): the menu stays inside the window, in three columns, or one column that scrolls on a
narrow screen. 2026-12-28 (Tom: "I like the style but pick a comprehnsive template and ensure its good"): the sections, the strip and the foot.
No library."""
import glob, html, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VIEW = os.path.join(ROOT, 'dag', 'viewer')

RH_CLOSED = 'The Riemann hypothesis was still open in this tree when it was written; it was closed on 13 December 2026.'
SECTIONS = [
    ('start', 'Start here', 'What the project is, and the ways into it.', [
        ('overview.html', 'Overview', 'now', 'What is proved, what is open, every page of the site, and how the parts fit together.'),
        ('film.html', 'The film', 'picture', 'The project told in five animated parts, just under two hours. Finished on 26 December 2026; what came later is not in it.'),
        ('gallery.html', 'The gallery', 'picture', 'Each picture is computed in your browser from the definitions its caption names, and rests on theorems with only the standard axioms.'),
        ('notebook.html', 'Notebook', 'now', 'The running record, section by section, beside the Lean statements it quotes, with live figures.'),
        ('state.html', 'The state map', 'now', 'The project’s working map, <span class="mono">dag/STATE.md</span>, word for word. Its first section and the rows of §5 are current; §§1, 3, 4 and 7 to 10 are the history of the Riemann hypothesis.'),
    ]),
    ('subjects', 'Subjects', 'One page for each body of work, all on one plan: the question, the statement in Lean, the pictures, what is missing, the theorems.', [
        ('shtuka.html', 'The shtuka over ℚ', 'now', '<b>Proved:</b> the candidate definition is met, with nothing assumed, at ranks 2, 4 and 8. <b>Open:</b> one object at every rank; at rank 16 two hypotheses are left.'),
        ('yangmills.html', 'The Yang–Mills gap', 'now', '<b>Proved:</b> a mass gap on the four-dimensional lattice, the same for every large volume, for SU(2) up to β = 2/5, where the one-box criterion now holds too, and every SU(N) up to β = 1/14; and at weak coupling a gap for SU(2) on a small torus with a unit of flux, of a fixed number of sites. In the light layer existence with a mass gap at SU(3) follows from Tom\'s door, Alpöge and Sussman\'s cube bound along the families, and one inequality on their constant, K n⁴ < 1/1280; their proof\'s constant is at least log 2 + 2 per block, so the input is restated: with the vacuum part\'s n⁻⁵ decay kept, the fluctuation part of log Z at the passage settling faster than n⁻⁴ between two tori gives the gap; for SU(2) the descent from the passage takes at most 4P + 8 log P + 118 Migdal–Kadanoff steps to the proved flat end, a box of bounded physical size from one comparison at the junction and one at each step; with Wilson\'s own weight at the passage coupling the junction is a compression of Wilson\'s theory by the passage block, and the rest is finitely many comparisons at that one coupling; below a coefficient of 1/16 Migdal–Kadanoff outruns the true theory, and every long chain of those comparisons is false against a finite mass; the end of the chain is proved at the tree\'s own entry, and between the entry and the crossover the box follows from slab losses through a forgetting rate that does not see the volume. <b>Open:</b> weak coupling, and with it the continuum: one Wilson chain from β = 2/5 to the bare coupling, at any rate up to the passage coupling and above it at a fall that runs with the two-loop coupling, so that the block keeps its physical size.'),
        ('roots.html', 'Quantum gravity: Root I and Root II', 'now', '<b>Proved:</b> Root I, gravity at one point of space, 45 clauses with no hypothesis. <b>Open:</b> Root II, a whole circle of points at once.'),
        ('hartnoll.html', 'Hartnoll and Yang', 'now', '<b>Proved:</b> the billiard at a singularity, its quantum waves and their evolution. <b>Open:</b> Ramanujan’s bound and the zeros for those waves, the classical limit, the continuum of points.'),
        ('turok.html', 'Boyle and Turok', 'now', '<b>Proved:</b> the classical background of their universe, from Einstein’s equations, when its two sheets are twisted, its gravitational entropy with a first law, and the entropy of its radiation, which decides whether it turns back. <b>Not in Lean:</b> that the entropy counts states; the full quantum theory of its fields.'),
        ('hodge.html', 'Hodge classes', 'now', '<b>Proved:</b> on every power of one elliptic curve, in the exterior-algebra model of its cohomology, every rational Hodge class comes from divisors; the model\'s Frobenius eigenvalues are the roots of x² − a x + q, which are the Frobenius roots on the real étale H¹ (AxiomMath\'s Weil conjectures, compiled here) of the curve, which is now a scheme with its points over every finite extension. <b>Open:</b> other varieties.'),
        ('tau.html', 'Ramanujan’s τ', 'now', '<b>Proved:</b> Deuring’s count of curves by trace, Eichler–Selberg for τ(n) at every n, and τ’s tower over every finite field 𝔽<sub>pⁿ</sub>, from point counts and class numbers; Ramanujan’s bound |τ(p)| ≤ 2p<sup>11/2</sup> from the tower by Weil II on the surface 4A³ + 27B² ≠ 0. <b>Open:</b> one Lean statement of the bound, which waits on twenty names that two ports share.'),
        ('bsd.html', 'Birch and Swinnerton-Dyer', 'now', '<b>Proved</b> (OpenAI’s proof, compiled here): over ℚ the order of L(E, s) at s = 1 is the rank. <b>Open:</b> the leading coefficient, and other number fields.'),
        ('density.html', 'Density functionals', 'now', '<b>Proved:</b> the densities at the primes determine a wave, and a rank can be read off them; each density is the charged gas at an imaginary potential and a ratio of the fabric hole\'s temperatures; their product over all the primes vanishes at the centre to order rank + 1; at σ → 0 their joint law is the Satake point; each density is the unique minimiser of entropy plus the gas\'s imaginary-potential energy, and the minima multiply to 1/ζ(2σ). for a family of states, a Kohn–Sham system of independent primes reproduces every one-prime density, and on the networks the interaction between two primes vanishes with the level. the ground-state energy of all the primes is lowest at the critical line σ = ½. in Connes and van Suijlekom\'s form a prime\'s density is the diagonal of its Satake traces, the trace is the density at 0, so the L-function is ζ(2σ) times a product of traces, and their Theorem 6.1 holds with every hypothesis proved at the top state e₀. σ is the defect: the purity of each density is coth(σ log p), the doubling defect of one Bose mode of energy log p, and over all the primes the defects add up to the primon gas\'s 2 log ζ(2σ) − log ζ(4σ). it is the Yang–Mills box defect: on a prime\'s mode the one-box test passes exactly when p^2σ > 159, and its rate tends to the gap log p. all of it is a function of the condensate fraction 1 − p^−2σ, and the condensate of all the primes, 1/ζ(2σ), evaporates at the critical line. that condensate is the neutral channel of Hartnoll and Yang\'s gas, a photon of each charge per pair, and it evaporates at s = 1, where the photon condenses at every prime. that condensation is the +1 of rank + 1: the order of the product of a curve\'s densities plus the order of the photon\'s L-function at s = 1 is the rank. at the centre each density is the condensate fraction 1 − 1/p over N_p/p, so with RH for L(E, s) proved and Mertens\' third theorem proved, the deep form at the centre alone gives the truncated product (log x)^−(rank+1). under OpenAI\'s strong BSD statement, the leading coefficient of the product of a curve\'s densities at the centre is 2·ΩR|Ш|∏c_p/(|T|²G(1)): the BSD quotient from the curve, 2 from the photon\'s residue ½. the densities at the primes fix |Ш| = L*(E,1)|T|²/(ΩR∏c_p), by Hohenberg–Kohn and strong BSD, with Cassels\' invariance as a corollary; the critical free energy splits into the residual entropy log 2 + log Ω + log R + log |Ш| + log ∏c_p − 2 log |T|; Ш is the ground-state degeneracy of Carlson and Kim\'s arithmetic BF theory, whose partition function counts flat fields, and the densities fix it. an alternating perfect pairing makes the order a square through a Lagrangian subgroup, |G| = |L|·|G/L| = |L|², the toric code\'s |e|·|m|; with the Cassels–Tate pairing |Ш| and the analytic L*|T|²/(ΩR∏c_p) are squares. in the strong form Ш ≅ M × M, two copies e and m: OpenAI\'s Double.alternating, ported unchanged and compiled, with each copy the size of a Lagrangian. <b>Open:</b> Carlson and Kim\'s BF counts over ℚ, with the real place; the deep form at the centre of L(E, s), one log beyond RH; a ground state that sees the wave, locating the zeros of its own L-function (in Connes and van Suijlekom\'s form the levels ±n pair up, so only e₀ is isolated); the interaction beyond the first harmonics.'),
        ('strings.html', 'Strings and M-theory', 'now', '<b>Proved:</b> theorems about the lattices and the potential that string theory uses. <b>Not in the tree:</b> the strings themselves.'),
        ('penrose.html', 'Penrose', 'now', '<b>Proved:</b> theorems about eight of his ideas. <b>Hypotheses, not claims:</b> that gravity collapses the wavefunction, and that our universe followed another.'),
        ('arkanihamed.html', 'Arkani-Hamed', 'now', '<b>Proved:</b> a point of the amplituhedron has exactly k sign flips wherever none of its brackets is zero, so his k is a Morse index; on zeros of L-functions the flips are a binary word that marks the gaps holding a root of the window’s polynomial, for m = 2 and m = 4; the Gamma measure of the Kerr factor, |Γ(n/4 + it/2)|² at every rank, is a positive point of the shape through the Gauss nodes of its tower, and its code reads k; the loops of his four-particle amplitude are points of space-time, and his u variables sit on every triangulation. <b>Open:</b> any link from the shapes to a theory of particles.'),
        ('amplituhedron.html', 'The amplituhedron', 'now', '<b>Proved:</b> the shapes, their dimensions and faces, and the wavefunction of every tree diagram. <b>Open:</b> the form of the amplituhedron beyond polygons, and its link to the theory.'),
        ('hysteresis.html', 'Hysteresis and condensation', 'now', '<b>Proved:</b> the width of a black hole’s hysteresis loop is the spectral gap of a network. <b>Not proved here:</b> that no eigenvalue lies inside it.'),
        ('collatz.html', 'The Collatz map', 'now', '<b>Proved:</b> no second loop with one or two runs of odd steps, and almost every number falls. <b>Open:</b> the conjecture, in both of its halves.'),
    ]),
    ('objects', 'Objects, drawn', 'The things the theorems are about, computed from their definitions.', [
        ('physics.html', 'The hole of a prime', 'picture', 'Each prime as a spinning black hole: its horizons, its temperature, and the band where the critical strip sits.'),
        ('kerr.html', 'The Kerr factor', 'picture', 'The Gamma factor of ζ on the critical line and its throat: the throat at every rank, over the 24 lattices of rank 24 with Leech its minimum, Siegel–Weil, and the Galois side of Δ.'),
        ('flow.html', 'Flip, flow, triangles', 'picture', 'The swap of the two horizons acting on ζ and on the primes, the Ricci flow on a network, and the (2, 3, n) triangles.'),
        ('torus.html', 'Holes, tori and ζ', 'picture', 'From lattice gauge theory on a torus to ζ, and from a prime’s hole to a point of the modular table.'),
        ('geometry.html', 'Groups and geometry', 'picture', 'ℤ², ℤ⁴ and E₈ as spectra, and walks, throats and Wilson loops drawn from the Lean definitions.'),
        ('unfold.html', 'The doubling, the jitterbug, E₈', 'picture', 'Shapes built by one doubling move from a point to dimension 32, and the two golden roots. E₈ seen from any four of its dimensions, at the typical rapidity log φ; shell by shell, every view departs from round by Ramanujan’s τ(n) in the fourth power, by τ and ΔE₄ in the sixth, and by τ, ΔE₄, ΔE₆ and ΔE₈ in the eighth. The 144 pair patterns of the cuboctahedron: 36 pinned at the walls, 7 of them standing waves.'),
        ('codes.html', 'Codes: Hamming, Fano, Golay', 'picture', 'The codes under E₈ and the Leech lattice, word by word.'),
        ('levels.html', 'One motion: D from 2 to 36', 'picture', 'One dimension on one slider, and what every object does as it moves.'),
        ('cusp.html', 'Light and matter on the networks', 'picture', 'The eigenvalues of the supersingular networks at 58 prime levels. The bound is now a theorem at every prime level.'),
        ('brandt.html', 'Which levels map into which', 'picture', 'Exact joins between the networks at different prime levels.'),
        ('tower.html', 'The tower', 'picture', 'A wave of light crossing the levels of the icosian tower.'),
        ('loops.html', 'Loops: the determinant and its traces', 'picture', 'A determinant over the primes, expanded in loops.'),
        ('frey3d.html', 'The Frey curve over Spec ℤ', 'picture', 'The curve of a + b = c, one fibre for each prime, with its Frobenius checked against a published table.'),
    ]),
    ('rh', 'The Riemann hypothesis in this tree', 'Proved. OpenAI’s proof of the extended Riemann hypothesis is ported here and closes the project’s own reduction.', [
        ('math.html', 'The proof as mathematics', 'now', '<b>Proved:</b> RiemannHypothesis, with no open statement under it. The page follows the project’s own reduction down to the step that the ported proof closes.'),
        ('zeros.html', 'Zeros and the Weil form', 'picture', 'One number computed from the primes and from the zeros, and what a zero off the line would do to it.'),
        ('graph.html#/live', 'Statement graph', 'now', 'Every theorem of the project, 81,593 of them, and what each one uses, as Lean printed them on 29 December 2026. The file is 35 MB.'),
        ('routes.html', 'Routes to the Riemann hypothesis', 'record', 'Record of November 2026: thirty ways the project tried to reach the Riemann hypothesis, each with the hypothesis it needed. ' + RH_CLOSED),
        ('holes.html', 'What was open, and what is left', 'record', 'Record of November 2026: the statements that were open around the proof. None is under the Riemann hypothesis now; the few left are side statements. ' + RH_CLOSED),
        ('step.html', 'The step, measured', 'record', 'Record of 13 to 15 November 2026: computations on the step from one level to the next. ' + RH_CLOSED),
    ]),
    ('dates', 'By date', 'What was added, and when.', [
        ('dec28.html', 'New in Lean: 27 and 28 December', 'now', 'The theorems of the two days that carry the story, drawn, each with its axioms.'),
        ('dec25.html', 'New in Lean: 25 December', 'record', 'Record of 25 and 26 December 2026. The Yang–Mills page and the pages by subject carry what came after.'),
        ('dec13.html', 'New in Lean: 13 December', 'record', 'Record of 13 December 2026, the day the Riemann hypothesis was closed here. The generalised one followed on 14 December, after this page.'),
        ('new.html', 'New in Lean: 20 and 21 November', 'record', 'Record of 20 and 21 November 2026. ' + RH_CLOSED),
        ('results.html', 'New results: 8 to 17 November', 'record', 'Record of 8 to 17 November 2026. ' + RH_CLOSED),
        ('orbits.html', 'Orbits and log 2, log 3, log 5', 'record', 'Record of 11 to 15 November 2026: five computations on orbits of spinning holes, none of them a proof, with the verdict each one recorded.'),
    ]),
]
KIND = {'now': 'Current', 'picture': 'Pictures', 'record': 'Record'}
PAGES = [(h, t) for _, _, _, ps in SECTIONS for h, t, _, _ in ps]                        # (address, title), in the order of the menu
file_of = lambda h: h.split('#')[0]
ENTRY = {file_of(h): (sec, h, t, kind, line) for sec, _, _, ps in SECTIONS for h, t, kind, line in ps}
SECTION = {k: (t, d) for k, t, d, _ in SECTIONS}

# the pages with no header of the common kind: the menu's place on the window, or None for the end of the page's own header
PLACE = {'frey3d.html': 'top:12px;right:14px', 'sketch_integers.html': 'top:19px;left:229px', 'sketch_projection.html': 'top:19px;left:229px',
         'sketch_shtuka3d.html': 'top:19px;left:197px', 'sketch_shtuka.html': None}
# pages kept in the repository as they were, not in the menu and not published (.github/workflows/viewer.yml). Tom 2026-12-28, of the shtuka and
# Leech pages: "seems misplaced and a bad page a crank share vs. a notesbook"
SKETCH = 'sketch_'

MENU = re.compile(r'(<details)(?: class="vpages")?(><summary>Pages ▾</summary>\s*<nav\b[^>]*>)(.*?)(</nav>\s*</details>)', re.S)
OWN = re.compile(r'<(style|script|div|nav) id="vnav-(?:css|js|top|foot)"[^>]*>.*?</\1>\n', re.S)

CSS = '''<style id="vnav-css">
.vnav{position:fixed;z-index:80}
details.vpages{position:relative;flex:none;margin:0}
details.vpages>summary{list-style:none;cursor:pointer;font:13px/1.5 var(--sans,system-ui,sans-serif);padding:3px 10px;border:1px solid var(--line,var(--rule,#8886));border-radius:6px;white-space:nowrap;color:var(--ink)}
.vnav details.vpages>summary{background:var(--bg)}
details.vpages>summary::-webkit-details-marker{display:none}
details.vpages>nav{position:absolute;right:0;left:auto;top:calc(100% + 6px);z-index:80;display:block;box-sizing:border-box;width:min(740px,calc(100vw - 16px));max-height:calc(100vh - 70px);
  overflow:hidden auto;overscroll-behavior:contain;margin:0;padding:8px;column-count:3;column-gap:4px;text-align:left;white-space:normal;
  background:linear-gradient(var(--panel,transparent),var(--panel,transparent)),var(--bg,#fff);border:1px solid var(--line,var(--rule,#8886));border-radius:10px;box-shadow:0 6px 24px rgba(0,0,0,.28);pointer-events:auto}
details.vpages>nav a{display:block;break-inside:avoid;margin:0;padding:5px 9px;border-radius:6px;font:13px/1.35 var(--sans,system-ui,sans-serif);color:var(--ink);white-space:normal;text-decoration:none}
details.vpages>nav div{margin:0 0 6px}
details.vpages>nav strong{display:block;break-after:avoid;margin:0;padding:6px 9px 2px;font:600 12px/1.35 var(--sans,system-ui,sans-serif);color:var(--muted,var(--mute))}
details.vpages>nav a:hover,details.vpages>nav a:focus-visible{background:var(--soft,rgba(128,140,180,.22));text-decoration:none}
#vnav-top,#vnav-foot{box-sizing:border-box;font:14px/1.5 var(--sans,system-ui,sans-serif);color:var(--ink)}
#vnav-top{margin:0 0 30px;padding:0 0 14px;border-bottom:1px solid var(--line,var(--rule))}
#vnav-top p{margin:0;max-width:900px} #vnav-top a,#vnav-foot a{color:var(--accent,var(--c2));text-decoration:none} #vnav-top a:hover,#vnav-foot a:hover{text-decoration:underline}
#vnav-top .vcrumb{color:var(--muted,var(--mute));font-size:13px;margin:0 0 5px}
#vnav-top .vk{display:inline-block;margin:0 9px 0 0;padding:0 8px;border-radius:999px;font-size:12px;font-weight:600;line-height:19px;vertical-align:1px}
.vk-now{color:#1f6b40;background:#e4f3ea} .vk-picture{color:#2450b8;background:#e8eeff} .vk-record{color:#8a5a0c;background:#fdf1d6}
@media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .vk-now{color:#7fd6a3;background:#1b2d22}:root:not([data-theme="light"]) .vk-picture{color:#93b4ff;background:#1c2540}:root:not([data-theme="light"]) .vk-record{color:#f2c35b;background:#33290f}}
:root[data-theme="dark"] .vk-now{color:#7fd6a3;background:#1b2d22}:root[data-theme="dark"] .vk-picture{color:#93b4ff;background:#1c2540}:root[data-theme="dark"] .vk-record{color:#f2c35b;background:#33290f}
#vnav-foot{display:flex;flex-wrap:wrap;gap:6px 24px;justify-content:space-between;margin:34px 0 14px;padding:14px 0 0;border-top:1px solid var(--line,var(--rule))} #vnav-foot span:empty{display:none}
#vnav-foot small{display:block;font-size:12px;color:var(--muted,var(--mute))} #vnav-foot span:last-child{text-align:right;margin-left:auto}
@media (max-width:700px){#vnav-top{margin-bottom:22px}details.vpages>nav{width:min(340px,calc(100vw - 16px));column-count:1}details.vpages>nav a{padding:9px 10px;font-size:15px}
  main table,#stage~* table{display:block;max-width:100%;overflow-x:auto}main :is(div,p,label,section,span,figure){min-width:0;max-width:100%}main .grow,main .card{min-width:0!important}main .grow{flex-basis:100%}main .card{overflow-x:auto}main :is(.ax,.muted,.note,.legend span){white-space:normal;overflow-wrap:anywhere}main :is(.ctl,.controls,.legend,.seg,label){flex-wrap:wrap}main :is(code,.mono,.thm,p,b,a,td,summary){overflow-wrap:anywhere}main select{max-width:100%}}
</style>
'''
JS = '''<script id="vnav-js">
// the Pages menu opens inside the window, whatever it hangs from; it closes on a click elsewhere, on Escape, or on a link
document.querySelectorAll('details.vpages').forEach(D => { const n = D.querySelector('nav'), s = D.querySelector('summary');
  const place = () => { if (!D.open) return; const b = s.getBoundingClientRect(), d = D.getBoundingClientRect(), W = document.documentElement.clientWidth;
    const x = Math.max(8, Math.min(b.right - n.offsetWidth, W - n.offsetWidth - 8)); n.style.right = 'auto'; n.style.left = (x - d.left) + 'px';
    n.style.maxHeight = Math.max(160, innerHeight - b.bottom - 16) + 'px'; };
  D.addEventListener('toggle', place); addEventListener('resize', place);
  document.addEventListener('click', e => { if (D.open && !D.contains(e.target)) D.open = false; });
  document.addEventListener('keydown', e => { if (e.key === 'Escape' && D.open){ D.open = false; s.focus(); } });
  n.addEventListener('click', e => { if (e.target.closest('a')) D.open = false; }); });
</script>
'''


def nav_for(page):
    """The menu of a page: every section with its pages, less the page itself; a page not built yet is not listed."""
    out = []
    for _, title, _, ps in SECTIONS:
        links = ''.join(f'<a href="{h}">{html.escape(t)}</a>' for h, t, _, _ in ps if file_of(h) != page and os.path.exists(os.path.join(VIEW, file_of(h))))
        if links:
            out.append(f'<div><strong>{html.escape(title)}</strong>{links}</div>')
    return ''.join(out)


def top_for(page):
    """The strip at the top of a page: where it is, what kind of page it is, and what is proved and open on it."""
    sec, _, _, kind, line = ENTRY[page]
    home = 'Unified Field Lean' if page == 'overview.html' else '<a href="overview.html">Overview</a>'
    return (f'<div id="vnav-top"><p class="vcrumb">{home} › {html.escape(SECTION[sec][0])}</p>'
            f'<p><span class="vk vk-{kind}">{KIND[kind]}</span>{line}</p></div>\n')


def foot_for(page):
    """The page before and the page after, in the order of the menu, inside the section."""
    ps = [p for k, _, _, q in SECTIONS if k == ENTRY[page][0] for p in q]
    i = [file_of(p[0]) for p in ps].index(page)
    side = lambda p, w: f'<span><small>{w}</small><a href="{p[0]}">{html.escape(p[1])}</a></span>'
    return ('<nav id="vnav-foot" aria-label="Neighbouring pages">' + (side(ps[i - 1], 'Before') if i else '<span></span>')
            + (side(ps[i + 1], 'Next') if i + 1 < len(ps) else side(('overview.html', 'Every page'), 'Overview')) + '</nav>\n')


def frame(page, s):
    """The menu's title in the page's header and tab; the strip as the first thing in its text; the foot as the last thing before its footer."""
    if page not in ENTRY:
        return s
    title = html.escape(ENTRY[page][2])
    s = re.sub(r'<title>.*?</title>', lambda m: f'<title>{title}</title>', s, count=1, flags=re.S)
    if page != 'frey3d.html':
        s = re.sub(r'(<header>\s*<h1>).*?(</h1>)', lambda m: m.group(1) + title + m.group(2), s, count=1, flags=re.S)
    if page == 'graph.html':                             # the graph draws its own pages inside <main>
        return s
    if page == 'frey3d.html':                            # written by hand, with bands in place of <main>; the \n* keeps a run from adding a blank line
        s = re.sub(r'(<header class="band">\s*<div class="wrap">)\n*', lambda m: m.group(1) + '\n' + top_for(page), s, count=1)
        return re.sub(r'(<footer\b[^>]*>\s*<div class="wrap">)\n*', lambda m: m.group(1) + '\n' + foot_for(page), s, count=1)
    m = re.search(r'<main\b[^>]*>\n?', s)
    s = s[:m.end()] + top_for(page) + s[m.end():]
    e = s.rindex('</main>')
    f = s.rfind('<footer', m.end(), e)
    k = f if f >= 0 else e
    return s[:k] + foot_for(page) + s[k:]


def give_menu(page, s):
    """A page with no menu gets one: at the end of its own header, or fixed on the window where PLACE says."""
    box = '<details class="vpages"><summary>Pages ▾</summary><nav aria-label="Pages"></nav></details>'
    if PLACE[page] is None:
        return s.replace('</header>', '  ' + box + '\n</header>', 1)
    return re.sub(r'(<body[^>]*>\n?)', lambda m: m.group(1) + f'<div class="vnav" style="{PLACE[page]}">{box}</div>\n', s, count=1)


def main():
    have = {os.path.basename(f) for f in glob.glob(os.path.join(VIEW, '*.html'))}
    missing = [h for h, _ in PAGES if file_of(h) not in have]
    unlisted = sorted(h for h in have - {file_of(h) for h, _ in PAGES} - {'index.html'} if not h.startswith(SKETCH))   # index.html is the site's door
    if missing or unlisted:
        sys.exit(f'viewer_nav: PAGES names missing pages {missing}; pages not in PAGES {unlisted}')
    changed = []
    for page in sorted(have - {'index.html'}):
        path = os.path.join(VIEW, page)
        s = open(path, encoding='utf-8').read()
        t = OWN.sub('', s)
        if not MENU.search(t):
            if page not in PLACE:
                sys.exit(f'viewer_nav: {page} has no Pages menu and no entry in PLACE')
            t = give_menu(page, t)
        if len(MENU.findall(t)) != 1 or '</head>' not in t or '</body>' not in t:
            sys.exit(f'viewer_nav: {page}: {len(MENU.findall(t))} menus, or no </head> or </body>')
        t = MENU.sub(lambda m: m.group(1) + ' class="vpages"' + m.group(2) + nav_for(page) + m.group(4), t)
        t = frame(page, t)
        i = t.index('</head>')
        t = t[:i] + CSS + t[i:]
        j = t.rindex('</body>')
        t = t[:j] + JS + t[j:]
        if t != s:
            open(path, 'w', encoding='utf-8').write(t)
            changed.append(page)
    print(f'viewer_nav: {len(PAGES)} pages listed, a menu on every one; {len(changed)} files written')


if __name__ == '__main__':
    main()
