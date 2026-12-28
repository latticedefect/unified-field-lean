Boyle, Teuscher, Turok, *The Big Bang as a Mirror: a Solution of the Strong CP Problem*, arXiv:2208.10396 (v1, 22 Aug 2022); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2022_boyle_teuscher_turok_big_bang_as_mirror_strong_CP_2208.10396.txt` (380 lines, whole), with `…_big_bang_as_mirror_strong_CP.md` for the prose.

## Read in full against the tree, 2026-12-28

**The text copy.** The numbered equations (1a)–(13c) survive in the `.txt`; the multi-index ones, (4a,b), (6a,b), and the
transformation laws (12a–c), (13a–c), have their indices scattered over several lines and were read off the fragments.
The Milne-coordinate action in the last section is unnumbered and legible. Fig. 1 is absent (caption survives). The `.md`
drops the equations.

### (a) What the paper does

**Setting.** The two-sheeted picture of 1803.08928/2109.06204: near the bang `a(τ) ∝ τ`, `g ∼ a²η`, continued to a mirror
universe at `τ < 0`. Signature `(+, −, −, −)`, two-component spinors, `σ^µ = (I, σʲ)`, `σ̄^µ = (I, −σʲ)`.

**Derived (kinematics of mirrors).**
- At a mirror with unit normal `n^µ`, Lorentz covariance forces the Dirac-type boundary condition (1a,b)
  `n_{αα̇}χ̄^{α̇} = ξϕ_α`, `n̄^{α̇α}ϕ_α = ξ′χ̄^{α̇}`, `n_{αα̇} = n_µ(σ^µ)_{αα̇}`, with `ξξ′ = n²`: a left-chiral `ϕ` paired
  with a right-chiral `χ̄`.
- Charge conjugates (2a,b). Setting `χ̄ = ϕ̄` gives the Majorana-type condition (3).
- Higher spin, `(m/2, n/2)` paired with `(n/2, m/2)`: (4a,b), `ξξ′ = (n²)^{m+n}` (5), conjugates (6a,b), Majorana type
  (7). Comparing (7) with its conjugate: **consistency needs `(−n²)^{m+n} = 1`**, so for fermions (`m + n` odd) a
  Majorana-type condition is possible only for a spacelike normal (the AdS boundary). The bang has a timelike normal, so
  every fermion must be paired with a different field. Check: `(m, n) = (2, 0)` with `ξ = 1` is the electric mirror
  `n × E = n·B = 0`.

**Derived (gauge compatibility).** With the Higgs, `uL ≡ ĥ′†qL`, `dL ≡ ĥ†qL`, `νL ≡ ĥ′†lL`, `eL ≡ ĥ†lL` (9a,b) transform
exactly like `uR, dR, νR, eR` (table (8)), so the Dirac-type conditions (10a,b) at `n^µ = (1, 0)` are gauge invariant:
reflecting conditions at the bang are fixed by Lorentz and gauge symmetry, and they require right-handed neutrinos.

**Proposed (strong CP).** In the left-right symmetric model `SU(3) × SU(2)_L × SU(2)_R × U(1)_{B−L}` (Hall–Harigaya),
(11a,b) and an antilinear CT that swaps each field with its L↔R partner across the bang (12a–c), with
`R^µ_ν = diag(−1, 1, 1, 1)` the reflection through the bang. Invariance under it forces hermitian Yukawas `Y = Y†` and
forbids `θGG̃`; T alone would force real Yukawas, contradicting data. The classical equations are symmetric under the
linear map (13a–c), and its invariant solutions obey (10).

**Back to the Standard Model.** Gauge groups on the two sheets are identified with L↔R swapped; the natural fields are
`h̃_{L,R}`; the SM limit `|⟨h̃_R⟩| → ∞` is compatible with the reflection. With a Weyl lift `g = Ω²g̃` and near-bang
truncation, the action becomes `∫V_c(−n⁻¹(3Ω̇² − Ω²h̄̇²) − nr)dτ`; in global coordinates `(Φ, H) = Ω(cosh(h̄/√3),
sinh(h̄/√3))` it is `∫V_c(−3n⁻¹(Φ̇² − Ḣ²) − nr)dτ`, whose solutions are straight timelike lines. The symmetry extends to
`Ω(τ) → −Ω(−τ)`, `Φ → −Φ(−τ)`, `H → −H(−τ)`; symmetric solutions pass through the origin and never enter the antigravity
region; `h̄` tends to a constant (Neumann) at the bang.

**Open, by their words.** The quantum CT-symmetric ensemble, whether all analytic saddles are time-symmetric, the
gravitational entanglement entropy, the perturbations.

### (b) The overlap table

| Paper | What it says | The library: name, `file:line`, statement | Relation | Difference |
|---|---|---|---|---|
| (1), (5), (7): `n_{αα̇} = n_µσ^µ`, `n n̄ = n²` | a 4-vector as a 2×2 matrix whose determinant is its square | `RH.PenroseSky.event`, `Vendor/Whole/Dec25/PenroseSky/Sky.lean:45`: "`event (t x y z : ℝ) := !![(t + z : ℝ), x + Complex.I * y; x - Complex.I * y, (t - z : ℝ)]`"; `event_det`, `:47`: "`(event t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ)`" | same object, different statement | the Lean uses it for Lorentz maps of the sky; it has no spinor boundary conditions and no `(−n²)^{m+n} = 1` |
| `R^µ_ν = diag(−1, 1, 1, 1)`, reflection through the bang | the mirror reverses conformal time | `RH.GravityLaw.Friedmann.reversal`, `Vendor/Whole/Dec24/GravityLaw/Friedmann/Swaps.lean:48`: "`reversal (p : Coord 4) : Coord 4 := fun i => if i = 0 then -p 0 else p i`"; `pullback_reversal_of_odd`, `:81`: "`(h : ∀ t, a (-t) = -a t) (K : ℝ) : pullback reversal (flrw a K) = flrw a K`" | same statement | the Lean's is the classical isometry of the metric; the antilinear CT on fields (12) is not in the tree |
| the sheet swap as a spacetime map | the bang is a temporal mirror, not a spatial one | `RH.HalfTurns.move_sheetM`, `Vendor/Whole/Dec26/HalfTurns/HalfTurns.lean:133`: "`move sheetM (event t x y z) = event t (-x) (-y) z`", where `sheetM` (`:84`) is called "Boyle and Turok's sheet swap `a ↦ −a`" | disagreement | `move A X = A X Aᴴ` (`Sky.lean:126`) keeps `X` positive semidefinite, so no such map reverses time; `sheetM` turns space by `π` about `z`. The paper's mirror is `R = diag(−1, 1, 1, 1)`, combined with an antilinear CT. The two share only `a ↦ −a` on the scale factor |
| the classical saddles, `Ω(τ) → −Ω(−τ)` | symmetric solutions pass through the origin of field space | `RH.GravityLaw.Friedmann.exists_two_sheeted`, `…/Friedmann/Solutions.lean:107`: "`∃ a : ℝ → ℝ, ∃ ε > 0, ContDiffOn ℝ 2 a (Ioo (-ε) ε) ∧ a 0 = 0 ∧ deriv a 0 = √(8 * Real.pi * G * ρ₀ / 3) ∧ (∀ t ∈ Ioo (-ε) ε, -a (-t) = a t) ∧ …`"; `IsUniverse.sheetSwap`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:220` | same object, different statement | the paper's system has two fields `(Ω, h̄)` with `Λ = K = 0` near the bang (straight lines in `(Φ, H)`); the Lean has the scale factor alone, with `Λ` and `K`. The antigravity region and the Neumann `h̄` are not in the tree |
| (8)–(10) | SM fermions pair L with R through the Higgs; reflecting conditions need `ν_R` | none | — | no Standard Model representation content in the tree's Lean (searched `rg -i 'hypercharge|SU\(2\)_L|Yukawa|left-right'`: two hits, a docstring remark on the measured hypercharge coupling in `Vendor/Whole/Dec26/JitterbugPhase/ThreeCopies.lean:19` and the same word in `Vendor/Whole/Dec26/ScratchAlpha/EdgeOfLight.lean:9`; neither is representation content) |
| (12)–(13) | CT forces `Y = Y†`, kills `θGG̃` | none | — | `rg -i 'strong CP|theta term|θ_QCD|axion'`: no hit |
| AdS boundary | Majorana-type conditions at a spacelike-normal mirror | `RH.GravityLaw.AdsHole.action_euclid`, `Vendor/Whole/Dec24/GravityLaw/AdsHole/Action.lean:178` | analogy only | the tree has the AdS black hole's Euclidean action, no spinor boundary conditions |

### (c) Where each answers the other

**The library answers** nothing that the paper leaves open. It does settle a question about its own reading of the paper.
The sheet swap cannot be a Lorentz transformation of `SL(2, ℂ)` acting on events, because those preserve the time cone.
The paper's mirror reverses time. So the tree's half-turn reading of the sheet swap is a statement about the number `a`,
not about the bang as a mirror.

**The paper has, the library lacks.** The spinor boundary conditions (1)–(7) and the consistency rule
`(−n²)^{m+n} = 1`; the gauge-compatible pairing (9)–(10); the LRSM, the antilinear CT and the strong-CP argument; the
two-field classical saddles and antigravity. The September note's own route to `θ = 0` (`O_h` symmetry,
`2_where_ours_fills_and_grows.md`, Q18) has no Lean.

### (d) What is going on

This paper is about the bang as a time-reversing mirror for fields of every spin. The tree has the mirror only as a
classical isometry of the metric: `reversal` is `R = diag(−1, 1, 1, 1)`, and an odd scale factor makes it an isometry
(`pullback_reversal_of_odd`); the odd background through `a = 0` exists (`exists_two_sheeted`). The spinor algebra of
(1)–(7) is built on the same object as the tree's `PenroseSky.event` (a 4-vector as a hermitian 2×2 matrix, determinant
`n²`). The tree uses it only for proper Lorentz maps `X ↦ AXAᴴ`, which cannot reverse time. That is where the tree's
reading of Boyle and Turok's sheet swap as a half-turn stops. On the scale factor, `a ↦ −a` is the half-turn
`w ↦ −w` of the Riemann sphere (`sky_sheetM`). On spacetime, `sheetM` is a rotation by `π` about an axis
(`move_sheetM`). The paper's sheet swap is `η ↦ −η` together with an antilinear swap of L and R. The physics of this paper,
the Dirac-type pairing and its consequence for strong CP, is in that antilinear part, and the tree has none of it.
