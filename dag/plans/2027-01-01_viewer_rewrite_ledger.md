# Viewer rewrite: the ledger, page by page

Started 2027-01-01. Tom: "go through the viewer pages", "make this not look like slop and update them", "strike the balance up front of relatable which I think it does, but then steer back to key results and so what and add the deep mathematics", "you will need to read and understand this so do page by page", "I need a good (non crank slop writing style)".

## The order of a rewritten page

1. **The question**, two short paragraphs in ordinary words: the first with no symbols, the second naming the objects by their standard names and saying what is proved.
2. **The theorem**, in a box: hypotheses, statement, attribution, Lean names, axioms. Then its refinements, one line each with the Lean name.
3. **Figure 1**, computed in the page from the definitions, with a caption that says what is computed and which theorem it shows.
4. **What it gives**: what the result is used for, in the tree and outside it; what was cited before and is now proved.
5. **The proof**, in numbered steps with the Lean name of each step, in standard terminology; then the geometric or physical reading, marked as a reading.
6. **Scope**: proved in Lean; what is classical and what is new; not proved here.
7. **The theorems on the page**, with the words of their Lean files.

Style: declarative sentences, standard terms, no toy metaphors after the first paragraph, no second person in the body, one or two figures, proved statements kept apart from readings.
Titles, credits and the strength of claims are not changed without Tom's yes (a new title is proposed in chat, old beside new).

## State

A page is **rewritten** only after its Lean statements and the folder's notes were read, and it was opened in the browser at desktop and phone width with `scripts/viewer_check.sh` clean.

| page | title | generator | KB | state |
|---|---|---|---|---|
| | **Start here** | | | |
| `story.html` | The whole story | `scripts/storyview.py` | 71 | to do |
| `overview.html` | Overview | `scripts/overviewview.py` | 304 | to do |
| `film.html` | The film | `scripts/filmview.py` | 147 | to do |
| `gallery.html` | The gallery | `scripts/galleryview.py` | 307 | to do |
| `notebook.html` | Notebook | `scripts/notebookview.py` | 7031 | to do |
| `state.html` | The state map | `scripts/stateview.py` | 2181 | to do |
| | **Nine questions** | | | |
| `thesis4.html` | 4. What is space made of? | `scripts/thesis4view.py` | 71 | to do |
| `chapter5.html` | 5. Why does anything move? | `scripts/chapter5view.py` | 79 | to do |
| `thesis6.html` | 6. Why 137? | `scripts/thesis6view.py` | 54 | to do |
| `chapter7.html` | 7. What makes things heavy? | `scripts/chapter7view.py` | 83 | to do |
| `chapter8.html` | 8. Why these forces? | `scripts/chapter8view.py` | 93 | to do |
| `chapter9.html` | 9. How strong is strong? | `scripts/chapter9view.py` | 104 | to do |
| `chapter10.html` | 10. Where does the line on the mug come from? | `scripts/chapter10view.py` | 88 | to do |
| `chapter11.html` | 11. What happens when you look? | `scripts/chapter11view.py` | 93 | to do |
| `thesis12.html` | 12. What is gravity? | `scripts/thesis12view.py` | 58 | to do |
| | **Numbers** | | | |
| `themap.html` | The map between two geometries | `scripts/themapview.py` | 100 | to do |
| `integers.html` | Meet the integers | `scripts/integersview.py` | 57 | to do |
| `surfacewave.html` | The wave on the modular surface | `scripts/surfacewaveview.py` | 101 | to do |
| `coin.html` | Does nature flip coins? | `scripts/coinview.py` | 77 | to do |
| `jl167.html` | Fifteen curves, fourteen waves | `scripts/jl167view.py` | 92 | to do |
| `twocounts.html` | How can you count a walk without walking it? | `scripts/twocountsview.py` | 61 | **rewritten 01-01.** Read whole, proofs included: all 40 files of `Vendor/Whole/Jan01/EichlerTrace/` (Defs, Assembly, Parts A, B, C, D0, D1, D2, D3 with a–h, s, t, u, u1, u2, v1–v6, D4 with a–c, E, F with a–d, Lepton, Axioms), the plan `2027-01-01_eichler_trace_formula.md`, join 807. The reading changed the page: the mass formula is deduced from the supersingular count (Part C), not the other way; the embedding theorem is a fibration over the local factor at `p` with fibre the idelic Picard group (D3f, D3u, D3h, D3v); `Tr B(ℓ)²` is a count of factorisations through the `ℓ + 1` cosets (Part F); steps 1 and 2 hold for every order. Five widgets cut to two figures. Title kept; a standard title waits for Tom's yes. |
| `turntable.html` | Every L-function on one turntable | `scripts/turntableview.py` | 41 | to do |
| `balance.html` | The balance that never goes negative | `scripts/balanceview.py` | 46 | to do |
| `shortsteps.html` | Every zero from one short step | `scripts/shortstepsview.py` | 46 | to do |
| `weilgap.html` | The Weil form in a box | `scripts/weilgapview.py` | 39 | to do |
| `primongas.html` | The primon gas right of the line | `scripts/primongasview.py` | 71 | to do |
| `shtuka.html` | The shtuka over ℚ | `scripts/shtukaview.py` | 62 | to do |
| `bsd.html` | Birch and Swinnerton-Dyer | `scripts/bsdview.py` | 60 | to do |
| `tau.html` | Ramanujan’s τ | `scripts/tauview.py` | 57 | to do |
| `density.html` | Density functionals | `scripts/densityview.py` | 202 | to do |
| `hodge.html` | Hodge classes | `scripts/hodgeview.py` | 55 | to do |
| `stir.html` | Numbers that stir | `scripts/stirview.py` | 43 | to do |
| `silent.html` | The silent primes | `scripts/silentview.py` | 41 | to do |
| `pairhole.html` | A pair of primes as a black hole | `scripts/pairholeview.py` | 114 | to do |
| `collatz.html` | The Collatz map | `scripts/collatzview.py` | 93 | to do |
| | **Gravity** | | | |
| `roots.html` | Quantum gravity: Root I and Root II | `scripts/rootsview.py` | 488 | to do |
| `einsteinlaw.html` | Could gravity have been different? | `scripts/einsteinlawview.py` | 86 | to do |
| `universelight.html` | The light a universe needs | `scripts/universelightview.py` | 77 | to do |
| `latticegravity.html` | Einstein’s equation on a lattice | `scripts/latticegravityview.py` | 139 | to do |
| `hartnoll.html` | Hartnoll and Yang | `scripts/hartnollview.py` | 226 | to do |
| `relabel.html` | Forget the axes | `scripts/relabelview.py` | 42 | to do |
| `onepast.html` | Two universes, one past | `scripts/onepastview.py` | 41 | to do |
| `lastlight.html` | The last light of a black hole | `scripts/lastlightview.py` | 45 | to do |
| `carter.html` | Carter’s constant | `scripts/carterview.py` | 51 | to do |
| `racket.html` | The tennis racket | `scripts/racketview.py` | 101 | to do |
| `gaugeuniverse.html` | A universe filled with an SU(2) field | `scripts/gaugeuniverseview.py` | 45 | to do |
| `roundspace.html` | What does a closed universe sound like? | `scripts/roundspaceview.py` | 92 | to do |
| `limits.html` | Where the equations give out | `scripts/limitsview.py` | 51 | to do |
| `flip.html` | The flip and the two hands of light | `scripts/flipview.py` | 82 | to do |
| `flux.html` | The flux and the golden ladder | `scripts/fluxview.py` | 102 | to do |
| `heat.html` | Time fixes heat | `scripts/heatview.py` | 45 | to do |
| `timearrow.html` | Why does time only go one way? | `scripts/timearrowview.py` | 75 | to do |
| `hysteresis.html` | Hysteresis and condensation | `scripts/hysteresisview.py` | 77 | to do |
| `turok.html` | Boyle and Turok | `scripts/turokview.py` | 278 | to do |
| `tunnel.html` | How do you get through a wall? | `scripts/tunnelview.py` | 71 | to do |
| `penrose.html` | Penrose | `scripts/penroseview.py` | 69 | to do |
| | **The forces** | | | |
| `yangmills.html` | The Yang–Mills gap | `scripts/yangmillsview.py` | 157 | to do |
| `plaquette.html` | A prime is a plaquette | `scripts/plaquetteview.py` | 51 | to do |
| `thirds.html` | Why do quarks have a third of a charge? | `scripts/thirdsview.py` | 82 | to do |
| `strings.html` | Strings and M-theory | `scripts/stringsview.py` | 74 | to do |
| `arkanihamed.html` | Arkani-Hamed | `scripts/arkanihamedview.py` | 111 | to do |
| `amplituhedron.html` | The amplituhedron | `scripts/amplituhedronview.py` | 180 | to do |
| | **The chapters in full** | | | |
| `runaway.html` | Fifteen prisoners and a runaway | `scripts/runawayview.py` | 40 | to do |
| `quarks.html` | The quarks of chapter 7 | `scripts/quarksview.py` | 134 | to do |
| `thesis5.html` | Chapter 5 in full: the Brandt Hamiltonian | `scripts/thesis5view.py` | 134 | to do |
| `thesis7.html` | Chapter 7 in full: the mass spectrum | `scripts/thesis7view.py` | 77 | to do |
| `thesis8.html` | Chapter 8 in full: the gauge group | `scripts/thesis8view.py` | 83 | to do |
| `thesis9.html` | Chapter 9 in full: the strong force, Yang–Mills and QED | `scripts/thesis9view.py` | 123 | to do |
| `thesis10.html` | Chapter 10 in full: the Lagrangian | `scripts/thesis10view.py` | 322 | to do |
| `thesis11.html` | Chapter 11 in full: quantum mechanics from the flip | `scripts/thesis11view.py` | 81 | to do |
| `chain.html` | The derivation chain, in Lean | `scripts/chainview.py` | 94 | to do |
| `icosian.html` | The icosians and ABC stacking | `scripts/icosianview.py` | 57 | to do |
| | **Objects, drawn** | | | |
| `physics.html` | The hole of a prime | `scripts/physicsview.py` | 57 | to do |
| `kerr.html` | The throat | `scripts/kerrview.py` | 79 | to do |
| `kerrbench.html` | The throat’s workbench | `scripts/kerrbenchview.py` | 185 | to do |
| `flow.html` | Flip, flow, triangles | `scripts/flowview.py` | 98 | to do |
| `torus.html` | Holes, tori and ζ | `scripts/torusview.py` | 76 | to do |
| `geometry.html` | One minus sign | `scripts/geometryview.py` | 76 | to do |
| `geombench.html` | The geometry workbench | `scripts/geombenchview.py` | 725 | to do |
| `unfold.html` | The shadows of E₈ | `scripts/unfoldview.py` | 106 | to do |
| `unfoldbench.html` | The workbench of E₈ | `scripts/unfoldbenchview.py` | 200 | to do |
| `codes.html` | Codes: Hamming, Fano, Golay | `scripts/codesview.py` | 66 | to do |
| `spherepacking.html` | Sphere packing: the proof in the tree and its joins | `scripts/spherepackingview.py` | 212 | to do |
| `codebound.html` | Codes below the MRRW bound | `scripts/codeboundview.py` | 37 | to do |
| `levels.html` | One motion | `scripts/levelsview.py` | 79 | to do |
| `bench.html` | The workbench of One motion | `scripts/benchview.py` | 288 | to do |
| `cusp.html` | Light and matter on the networks | `scripts/cuspview.py` | 118 | to do |
| `brandt.html` | Which levels map into which | `scripts/brandtview.py` | 94 | to do |
| `tower.html` | The tower | `scripts/towerview.py` | 82 | to do |
| `towerbench.html` | The tower’s workbench | `scripts/towerbenchview.py` | 128 | to do |
| `loops.html` | Loops | `scripts/loopsview.py` | 77 | to do |
| `frey.html` | a + b = c | `scripts/freyview.py` | 60 | to do |
| `frey3d.html` | The Frey curve over Spec ℤ | `?` | 70 | to do |
| | **The Riemann hypothesis in this tree** | | | |
| `math.html` | How it was proved | `scripts/mathview.py` | 58 | to do |
| `mathbench.html` | Our road, level by level | `scripts/mathbenchview.py` | 75 | to do |
| `zeros.html` | Zeros and the Weil form | `scripts/zerosview.py` | 62 | to do |
| `graph.html` | Statement graph | `?` | 38670 | to do |
| `routes.html` | Routes to the Riemann hypothesis | `scripts/routesview.py` | 2865 | record of its date: leave |
| `holes.html` | What was open, and what is left | `scripts/holesview.py` | 99 | record of its date: leave |
| `step.html` | The step, measured | `scripts/stepview.py` | 185 | record of its date: leave |
| | **By date** | | | |
| `dec30.html` | New in Lean: 30 December | `scripts/dec30view.py` | 185 | to do |
| `dec29.html` | New in Lean: 29 December | `scripts/dec29view.py` | 95 | to do |
| `dec28.html` | New in Lean: 27 and 28 December | `scripts/dec28view.py` | 139 | record of its date: leave |
| `dec25.html` | New in Lean: 25 December | `scripts/dec25view.py` | 1397 | record of its date: leave |
| `dec13.html` | New in Lean: 13 December | `scripts/dec13view.py` | 232 | record of its date: leave |
| `new.html` | New in Lean: 20 and 21 November | `scripts/newview.py` | 164 | record of its date: leave |
| `results.html` | New results: 8 to 17 November | `scripts/resultsview.py` | 429 | record of its date: leave |
| `orbits.html` | Orbits and log 2, log 3, log 5 | `scripts/orbitsview.py` | 127 | record of its date: leave |

## Order of work

1. The pages written as stories on 31 December and 1 January, under Numbers, Gravity and The forces (`coin`, `timearrow`, `tunnel`, `thirds`, `roundspace`, `einsteinlaw`, `jl167`, `turntable`, `balance`, `shortsteps`, `stir`, `silent`, `universelight`, `relabel`, `onepast`, `lastlight`, `racket`, `gaugeuniverse`, `limits`, `heat`, `plaquette`, `runaway`).
2. The nine thesis chapters (`thesis4`, `chapter5`, `thesis6`, `chapter7` to `chapter11`, `thesis12`): here the proved statements and the chapter's readings are set apart on every page.
3. `story.html` and `overview.html`, last, from the rewritten pages.
4. The older subject pages (`bsd`, `yangmills`, `roots`, `hodge`, ...): already theorem first; each gets the result and the so-what at the top, and its statuses checked against `LIVE_PROOF.md` §§1–4 and `dag/STATE.md` "Now".
5. Pictures and workbenches: captions only. Records: left as they are.

## Notes for the pass

- `scripts/viewer_nav.py` and 100 pages under `dag/viewer/` carry other sessions' uncommitted changes. A page is committed by path, with HEAD's menu line put back.
- A generator is run without `--axioms` unless a cited name is new; a new name is linked to its file and the folder's own `Axioms.lean`.
- Tom, 2027-01-01, during the pass: "alot of stuff is stale and can be updated there is pretty massive proofs", "live proof is stale", "READ the fuckign math". So a page's statuses are taken from the Lean and the joins record, not from `LIVE_PROOF.md`; where `LIVE_PROOF.md` §§1–4 or `dag/STATE.md` "Now" disagree with the Lean, their rows are brought current in the same pass. The Lean behind a page is read whole, proofs included, before the page is written.
