Boyle, Finn, Turok, *CPT-Symmetric Universe*, arXiv:1803.08928 (v3, 2 Dec 2018; PRL 121, 251301); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2018_boyle_finn_turok_CPT_symmetric_universe.txt` (336 lines, whole), with `…_CPT_symmetric_universe.md` for the prose.

## Read in full against the tree, 2026-12-28

**The text copy.** All nine numbered equations survive in the `.txt`. The two matrices (7) and (8) are broken across lines;
read off the fragments, (7) is `(a₊(+k,h), b₊†(−k,h))ᵀ = [[cos λ, i sin λ], [i sin λ, cos λ]] (a₋(+k,h), b₋†(−k,h))ᵀ` and (8)
is the same with `λ → λ/2` and `i → ∓i`, acting on `(a±, b±†)`. The mass estimate before (135 of the companion) is
`m_dm ∼ [(ρ_dm,0/s₀)(2π)³ m_pl^{3/2}]^{2/5}`; the exponent `3/2` sits on a separate line. The `.md` copy drops (1)–(9) as
images. (`TUROK_READING.md` read the `.md` and so had no equations; they are all here.)

### (a) What the paper does

**Setting.** QFT on a classical curved background. The background is the spatially flat, radiation-dominated FRW metric
`g = a²(τ)η`, `a ∝ τ`, followed analytically through `τ = 0` to `−∞ < τ < ∞`; the extended metric has the extra isometry
`τ → −τ`. Matter is the Standard Model with three right-handed neutrinos, coupled to Einstein gravity.

**The hypothesis (proposed, not derived).** The state of the universe does not violate CPT: the tetrad obeys
(1) `e^a_μ(τ, x) = −e^a_μ(−τ, x)`, and the quantum state is CPT invariant.

**Derived from (1), classically** (items i–v):
- i) `a(−τ) = −a(τ)`, `a ∝ τ` at the bang; the bang is "a topologically enforced singularity" and bounces with
  `a_min > 0` are "misguided".
- ii) scalar: `R'' + 2(z'/z)R' + c_s²k²R = 0`, near the bang `R = τ⁻¹[A sin(c_s kτ) + B cos(c_s kτ)]`; (1) sets `B = 0`,
  the mode singular at the bang, leaving the mode that gives the CMB acoustic phases. Density perturbations grow away from
  the bang on both sides, so the thermodynamic arrow points away from it in both directions.
- iii) vector: `σ_g' + 2(a'/a)σ_g = 0`, `σ_g = C/τ²`; (1) forces `σ_g = 0` (no primordial vorticity).
- iv) tensor: `γ'' + 2(a'/a)γ' + k²γ = 0`, `γ = τ⁻¹[A sin kτ + B cos kτ]`; (1) sets `B = 0`.
- v) `e^a_μ(0, x) = 0`; with Stueckelberg's reading of antiparticles the contracting half is an anti-universe, a pair
  `UŪ` "emerging from nothing".

**Derived, quantum.** The Dirac field on `a²η`: (2a) `L = √−g[iΨ̄e^μ_aγ^a∇_μΨ − mΨ̄Ψ]` = (2b) `iψ̄∂̸ψ − μψ̄ψ` with (3)
`ψ = a^{3/2}Ψ`, `μ = am`; (4) `(i∂̸ − μ)ψ = 0`, and `μ` is odd because `a` is. Mode expansion (5); in and out
positive-frequency bases related by (6) `ψ₋ = αψ₊ + βψ₊^c`, `α = cos λ(k)`, `β = i sin λ(k)`, `λ(−k) = −λ(k)`; the
Bogoliubov map (7). CPT exchanges the two vacua, `|0±⟩ = CPT|0∓⟩`, so neither is CPT invariant. The half-angle rotation (8)
defines `|0₀⟩` with `CPT|0₀⟩ = |0₀⟩`; it is one of an `SO(2)` family of CPT-invariant "η-vacua", preferred because it
minimises the asymptotic particle number and energy (derived in the companion 1803.08930).

**Applied to the Standard Model.** A `Z₂`, `ν_{R,1} → −ν_{R,1}`, makes one right-handed neutrino stable and decouples it
(the first column of the Yukawa matrix vanishes; proposed). Near the bang (9) `(i∂̸ − μ)N₁ = 0`, `μ = γτ`,
`γ = (m_dm/m_pl)√ρ₁`. WKB: `|ω'/ω²|` peaks at `∼ γ/k²`; modes `k ≪ γ^{1/2}` flip from positive to negative frequency
(`|sin λ| ≈ 1`), modes `k ≫ γ^{1/2}` do not. The late-time density is `n_dm = (2πa)⁻³Σ∫d³k |sin(λ/2)|²
∼ (2π)⁻³(m_dm/m_pl)^{3/2}ρ^{3/4}`.

**Fitted to data.** `m_dm = 4.8 × 10⁸ GeV` is the mass that reproduces the observed dark-matter density
(`ρ_dm,0 ∼ 9.7 × 10⁻⁴⁸ GeV⁴`, `s₀ ∼ 2.3 × 10⁻³⁸ GeV³`); the precise number is computed in the companion.

**Predictions** (from the model, not fitted): light neutrinos Majorana; one exactly massless; no primordial long-wavelength
gravitational waves (massless fields have in and out vacua that agree); leptogenesis from the other two `ν_R`, with opposite
asymmetry on the two sides of the bang. **Open, by their words:** the fully quantum `UŪ` picture; how the flat
radiation background arises (deferred to Boyle–Turok); the trace anomaly and back-reaction at the bang; the Standard Model
to the Planck scale; the quark-sector `Z₂` and strong CP.

### (b) The overlap table

| Paper | What it says | The library: name, `file:line`, statement | Relation | Difference |
|---|---|---|---|---|
| (1), i) | the scale factor is odd, `a(−τ) = −a(τ)`, `a ∝ τ` at the bang | `RH.GravityLaw.Friedmann.exists_two_sheeted`, `Vendor/Whole/Dec24/GravityLaw/Friedmann/Solutions.lean:107`: "`(hr : 0 < 8 * Real.pi * G * ρ₀) : ∃ a : ℝ → ℝ, ∃ ε > 0, ContDiffOn ℝ 2 a (Ioo (-ε) ε) ∧ a 0 = 0 ∧ deriv a 0 = √(8 * Real.pi * G * ρ₀ / 3) ∧ (∀ t ∈ Ioo (-ε) ε, -a (-t) = a t) ∧ IsUniverse Λ K G ρ₀ a (Ioo 0 ε) ∧ IsUniverse Λ K G ρ₀ a (Ioo (-ε) 0)`" | the paper's statement is a special case of ours | the paper imposes oddness as CPT; the Lean gets it from ODE uniqueness (the flow `(a, a') ↦ (a', (2Λa³ − 3Ka)/3)` is odd in `a`), for every `Λ`, `K`; local in `η`, `C²` only, and the exported statement is existence |
| the isometry `τ → −τ` | the extended metric `a²(τ)η` with `a` odd is invariant under `τ → −τ` | `RH.GravityLaw.Friedmann.pullback_reversal_of_odd`, `…/Friedmann/Swaps.lean:81`: "`(h : ∀ t, a (-t) = -a t) (K : ℝ) : pullback reversal (flrw a K) = flrw a K`" | same statement | the Lean states it for the metric `flrw a K` (any curvature); the paper's condition (1) is on the tetrad, which the tree does not have |
| universe/anti-universe pair | the two halves are reflections of each other | `RH.GravityLaw.Friedmann.IsUniverse.sheetSwap`, `Vendor/Whole/Dec24/GravityLaw/Friedmann.lean:220`: "`(h : IsUniverse Λ K G ρ₀ a I) : IsUniverse Λ K G ρ₀ (fun t => -a (-t)) {t \| -t ∈ I}`"; with `einstein_sheetSwap_iff`, `…/Friedmann/Swaps.lean:121` | same statement | the Lean's is the classical map of solutions of Einstein's equations with radiation; the Stueckelberg reading (anti-universe) is not formalised |
| v) | `e^a_μ(0, x) = 0` | `RH.OddDirichlet.odd_fixed`, `Vendor/Whole/Dec18/TurokCmHartnollMp/OddDirichlet.lean:34`: "`(f : α → R) (σ : α → α) (hodd : ∀ x, f (σ x) = -f x) {p : α} (hp : σ p = p) : f p = 0`" | same statement | trivially so: `f(0) = −f(0)`. `exists_two_sheeted`'s `a 0 = 0` is the non-trivial form |
| i), "no bounce" | bounces with `a_min > 0` are misguided | `RH.GravityLaw.Friedmann.close_to_flat_universe_iff`, `Friedmann.lean:125`: "`(hL : 0 < Λ) (hK : 0 < K) : (3 * K) ^ 2 < 4 * Λ * radConst G ρ₀ ↔ ∀ (a : ℝ → ℝ) (I : Set ℝ), IsUniverse Λ K G ρ₀ a I → ∀ t ∈ I, deriv a t ≠ 0`"; and `far_from_flat_universe_iff`, `Friedmann.lean:167` (a bounce exists iff `4Λ·8πGρ₀ < (3K)²`) | same object, different statement | the paper's claim is a consequence of CPT; the Lean says when a bounce exists at all: never for close-to-flat universes (`Λ, K > 0` in the statement), always for far-from-flat ones, which are not the paper's background |
| ii)–iv) | the reflection kills the mode singular at the bang in scalar, vector and tensor perturbations | `RH.HartnollTurok.odd_axis`, `Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean:303`: "`(D : ℝ) (ξ : ℂ → ℂ) (h : ∀ s, ξ (((D - 1 : ℝ) : ℂ) - s) = -ξ s) : ξ (spinAxis D : ℂ) = 0`" | analogy only | parity selection on a different variable; the tree has no cosmological perturbation theory (`R`, `σ_g`, `γ_ij`) |
| (6), (7) | the vacuum mismatch is a Bogoliubov rotation; late observers see particles "for the same reason that distant observers see Hawking radiation" | `RH.GravityLaw.Bogoliubov.hawking_kerr`, `Vendor/Whole/Dec24/GravityLaw/Bogoliubov.lean:39`: the mean number of particles in the outgoing packets of frequency `ω − mΩ₊` "tends to `1/(e^{(ω − mΩ₊)/T} − 1)`, `T = κ₊/2π`" | analogy only (the paper's own) | Kerr horizon modes and a thermal law; the paper's coefficient comes from a mass odd in `τ` and is not thermal |
| (8) | the CPT-invariant vacuum sits at half the Bogoliubov angle between the in and out vacua that CPT exchanges | `RH.HalfTurns.frob_is_boosted_dual`, `Vendor/Whole/Dec26/HalfTurns/HalfTurns.lean:276`: "`sky (frobM q) w = sky (boost ((Real.log q / 2 : ℝ) : ℂ)) (sky dualM (sky (boost ((-(Real.log q / 2) : ℝ) : ℂ)) w))`" | analogy only | same geometry (the fixed frame of an exchange of two frames a rapidity `λ` apart is at `λ/2`), different objects: Fock vacua there, a Möbius map of the sphere here |
| (9), the dark matter | `μ = γτ`, `n_dm ∝ (m_dm/m_pl)^{3/2}s`, `m_dm = 4.8 × 10⁸ GeV` | none | — | no Lean on spinors in FRW, neutrinos or relic abundances |

**Not in the tree** (searched: `rg -i 'neutrino|Majorana|seesaw|leptogenesis|Stueckelberg|dilaton|tetrad|vierbein'` over
`Vendor Theorems Definitions`): the tetrad, spinors on FRW, the Bogoliubov map of (7), the η-vacua, the neutrino sector.
The only `neutrino` hits are `Vendor/Whole/Dec26/DiracTwistor/` (the massless spin-½ field of a twistor function), and
the `tetrad` hits (`Vendor/Whole/Dec25/ShellTwoAdic/TetradTau.lean`, `Vendor/Whole/Dec24/PackingJoins/NiemeierGlue.lean`)
are tetrads of lattice coordinates; none is this paper's object. `Majorana`, `leptogenesis`, `Stueckelberg`, `dilaton`: no hit.

### (c) Where each answers the other

**The library answers.** The paper posits oddness as the classical half of CPT. The Lean shows it is not an extra
condition: the solution of the field equations through `a = 0` with `a' = √(8πGρ₀/3) ≠ 0` is odd, for any `Λ` and `K`
(`exists_two_sheeted`; the proof runs the swapped curve through `ODE_solution_unique_of_eventually`). So the content of the
CPT hypothesis is in the quantum state, not in the background. The reflection is also a symmetry of the equations with
`Λ ≠ 0` and `K ≠ 0` (`einstein_sheetSwap_iff`), where the paper assumes flat radiation. And the "no bounce" remark has a
sharp form: a close-to-flat universe never turns (`close_to_flat_universe_iff`), so it must reach `a = 0`.

**The paper has, the library lacks.** The tetrad and spinors; the in/out vacua, their exchange by CPT and the half-angle
vacuum (8); the mode analysis of ii)–iv); the Bogoliubov coefficient for `μ = γτ`; the neutrino model and its numbers.

### (d) What is going on

The tree has the classical skeleton of this paper and nothing of its quantum body. The skeleton is one fact: the second-order
Friedmann equation is odd in `a`, so continuing a radiation universe through `a = 0` produces an odd scale factor, the
metric `a²η` is then even, and `η ↦ −η` is an isometry. The paper's (1) and i) are that fact, imposed; the tree derives it
from the Einstein tensor (`exists_two_sheeted`, `pullback_reversal_of_odd`). Everything that makes the paper physics, the
Fock vacua, their exchange under CPT and the half-angle vacuum that CPT fixes, has no counterpart in Lean. The tree's other
readings of this paper do not reach it. The Brandt-167 Frobenius swap and its golden odd plane (`RH.SheetSwap.odd_iff_golden`)
are a finite involution with an odd sector; reading the golden plane as the paper's odd tetrad is identification only
(`TUROK_READING.md` says so). The half-turn of `RH.HalfTurns` acts on the number `a`, not on the tetrad or the state. The
honest join is the classical one above, and it already carries the answer that matters here: oddness at the bang costs
nothing classically, so the one real hypothesis of the paper is the CPT-invariant vacuum.
