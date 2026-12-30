import Vendor.Whole.Dec30.WaveSystem.Plancherel

/-!
# Layer 2c, Track E2: the Laplacian in the Eisenstein transform, `Δ = ¼ + t²`

Track E2 of layer 2c of the wave system (`dag/plans/2026-12-30_wave_system.md`, "2c: the Eisenstein transform"). The
hyperbolic Laplacian maps the pseudo-Eisenstein series of a profile `P` to that of `P.lap` (`Smooth.lean`), and in the
Eisenstein transform it is multiplication by `¼ + t²` (here).

## Found table (tree hits, read before any Lean; Track E2 as a whole)

| file | name | statement | how used |
|---|---|---|---|
| `WaveSystem/Profile.lean` | `Profile`, `Profile.h`, `Profile.lap`, `hhat`, `eisT` | `h(y) = k(log y)`; `P.lap = k′ − k″`; `ĥ(s) = ∫ k e^{−su}`; `eisT P t = ĥ(½+it) + φ(½−it) ĥ(½−it)` | by name throughout |
| `WaveSystem/TrackD2/Transform.lean` | **`hhat_lap`** | `hhat P.lap s = s(1 − s) hhat P s` | `eisT_lap`, `hhat_lap_one` |
| `WaveSystem/TrackD2/LineForm.lean` | `eisT_mul_conj`, `integrable_P1`, `integrable_P2` | `eisT_h conj eisT_g = P₁(t) + P₁(−t) + P₂(t) + P₂(−t)`, each integrable | `integrable_eisT_mul` |
| `WaveSystem/Plancherel.lean` | **`plancherel_pseis`**, `norm_sq_pseis`, `eisCoeff`, `eisCoeff_eq` | `⟪Ψ_g, Ψ_h⟫ = (3/2π) ĥ_h(1) conj ĥ_g(1) + (1/8π) ∫ eisT_h conj eisT_g`; `‖Ψ_h‖²` | `plancherel_lap`, `inner_lap_symm`, `inner_lap_ge`; `Join.lean` |
| `WaveSystem/TrackD1/Pseis.lean` | `pseis`, `pseisH`, `pseisH_ae`, `summable_pseis`, `h_low`, `exists_support`, `im_smul_cases`, `measurable_pseis` | `Ψ_P = Σ_W 1_{strip}(gz) h(Im gz)` and its class in `L²(tile)` | `Lattice.lean` (the identification), `Join.lean` |
| `Vendor/Whole/Dec22/HartnollAdelic/ShimuraMellin.lean` | `im_rho`, `generic`, `ae_generic`, `bijective_bot`, `botW`, `inStrip`, `bezoutMat`, `eisW_eq_half_tsum` | `Im(ρ(A)z) = Im z/|cz+d|²`; at a generic point `(g, ±) ↦ ±(c, d)` is a bijection `inStrip z × Bool ≃` coprime pairs: the cosets `W∞\W` by bottom rows | `Lattice.lean`: the coset sum is written over coprime pairs, as the tree's `eisensteinE` is |
| `WaveSystem/TrackD1/LatticeSum.lean` | `im_div_normSq_botW`, `tsum_strip_cpow` (its proof pattern) | the lattice summand at the bottom row of `g` is `Im(gz)`; the `W`-sum is the lattice sum at generic points | `Lattice.lean` (`pseisS_eq_pseis` follows `tsum_strip_cpow`) |
| `Definitions/Def_RH_Triangle_Scattering.lean` | `eisensteinE`, `hypLap` | `E(z, s) = ½ Σ_{(c,d)=1} (y/|cz+d|²)^s`; `Δ F = −y²(∂ₓ² + ∂ᵧ²) F` | the encoding of `pseisS`; `Local.lean` |
| `Vendor/Whole/Dec24/GravityLaw/ManyPoints/Moebius.lean` | `lap1`, `C2`, **`lap1_W`**, **`C2_W`**, `hypLap_congr` | `Δ` commutes with every `g ∈ W` on `C²` functions | `Smooth.lean`: each term `h(Im gz)` |
| `Vendor/Whole/Dec24/GravityLaw/ManyPoints/Symmetry.lean` | **`lap1_sum`** | `Δ Σ_{j∈s} φ_j = Σ Δφ_j`, and the sum is `C²` | `Smooth.lean` |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Laplacian.lean` | `hypLap_smul` | `Δ(c F) = c ΔF` | `Smooth.lean` |
| `Vendor/Nov01/Scattering.lean` | `hypLap_constantTerm_vendored` | `Δ(a y^s + b y^{1−s}) = s(1−s)(…)`, the `y`-only computation | the pattern of `lap1_h` |
| `Vendor/Whole/Dec21/BilliardBound/` | `W`, `rho`, `rep`, `rho_rep`, `rep_smul`, `wel`, `wel_smul`, `tile`, `finite_meet` | the reflection group and its matrices | `Lattice.lean` (`W`-invariance by `rep`) |
| Mathlib | `EisensteinSeries.r_mul_max_le`, `r_lower_bound_on_verticalStrip`, `mem_gammaSet_one`, `IsOpenEmbedding.map_nhds_eq`, `Filter.EventuallyEq.deriv`, `tsum_eq_sum` | `r(z)‖v‖ ≤ |cz+d|`, uniform on vertical strips | local finiteness, locality of `Δ` |

Searched (`rg --no-ignore` over `Vendor`, `Theorems`, `Definitions`, `Ports`, `intake`, `.lake/{ym_gap,alpo,alpoge_dl,flt_fetch}`
for `pseisS`, `lap_pseis`, `hypLap.*pseis`, `pseudoEisenstein`, `incompleteEisenstein`, `Winf`, `Γ∞`, `rightRel`,
`stabili[sz]er.*cusp`, `hypLap_congr`, `EventuallyEq.*hypLap`, `contDiff_tsum`, `locallyFinite_support`): no Laplacian of a
pseudo-Eisenstein series, no smooth (indicator-free) version, no local congruence for `hypLap`. D1's `pseis` and the plan
record the open step "`hypLap (pseis P) = pseis P.lap` (needs a locally constant choice of coset representatives)"; it is
closed here by the lattice encoding of the cosets.

## Here (step 1, the transform side)

* **`eisT_lap`**: `eisT P.lap t = (¼ + t²) eisT P t` (from `hhat_lap`: `s(1 − s) = ¼ + t²` at `s = ½ ± it`).
* **`hhat_lap_one`**: `hhat P.lap 1 = 0`: `Δ` kills the constant.
* `integrable_eisT_mul`: `eisT_h conj eisT_g` is integrable.
* **`plancherel_lap`**: `⟪Ψ_g, Ψ_{h.lap}⟫ = (1/8π) ∫ (¼ + t²) eisT_h(t) conj eisT_g(t) dt`.
* **`inner_lap_symm`**: `⟪Ψ_{g.lap}, Ψ_h⟫ = ⟪Ψ_g, Ψ_{h.lap}⟫`: `Δ` is symmetric on the pseudo-Eisenstein series.
* **`inner_lap_ge`**: `re ⟪Ψ_h, Ψ_{h.lap}⟫ ≥ ¼ · (1/8π) ∫ ‖eisT_h‖²`, and **`inner_lap_ge_norm`**:
  `re ⟪Ψ_h, Ψ_{h.lap}⟫ ≥ ¼ (‖Ψ_h‖² − (3/2π)‖ĥ(1)‖²)`, the spectral gap `¼` off the constants.

## What is not here

The automorphic side, `Δ Ψ_P = Ψ_{P.lap}` for the smooth series (`Local.lean`, `Lattice.lean`, `Smooth.lean`), and the
statement for the assembly (`Join.lean`). The isometry of the Eisenstein transform is Track E1's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE2

open Complex MeasureTheory
open scoped ComplexConjugate Real
open RH.WaveSystem.TrackD1 (pseisH)

/-- `s(1 − s) = ¼ + t²` at `s = ½ + it`. -/
theorem casimir_line (t : ℝ) : (1 / 2 + t * I) * (1 - (1 / 2 + t * I)) = ((1 / 4 + t ^ 2 : ℝ) : ℂ) := by
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- `s(1 − s) = ¼ + t²` at `s = ½ − it`. -/
theorem casimir_line' (t : ℝ) : (1 / 2 - t * I) * (1 - (1 / 2 - t * I)) = ((1 / 4 + t ^ 2 : ℝ) : ℂ) := by
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **The Laplacian in the Eisenstein transform is multiplication by `¼ + t²`.** -/
theorem eisT_lap (P : Profile) (t : ℝ) : eisT P.lap t = ((1 / 4 + t ^ 2 : ℝ) : ℂ) * eisT P t := by
  unfold eisT
  rw [TrackD2.hhat_lap, TrackD2.hhat_lap, casimir_line, casimir_line']
  ring

/-- **`Δ` kills the constant**: `hhat P.lap 1 = 0`. -/
theorem hhat_lap_one (P : Profile) : hhat P.lap 1 = 0 := by
  rw [TrackD2.hhat_lap]
  ring

/-- The Gram density on the line is integrable. -/
theorem integrable_eisT_mul (g h : Profile) : Integrable fun t : ℝ => eisT h t * conj (eisT g t) := by
  have i1 := TrackD2.integrable_P1 g h
  have i2 := TrackD2.integrable_P2 g h
  have hI : Integrable fun t : ℝ =>
      TrackD2.P1 g h t + TrackD2.P1 g h (-t) + TrackD2.P2 g h t + TrackD2.P2 g h (-t) :=
    ((i1.add i1.comp_neg).add i2).add i2.comp_neg
  refine hI.congr (Filter.Eventually.of_forall fun t => ?_)
  exact (TrackD2.eisT_mul_conj g h t).symm

/-- **Plancherel for `⟪Ψ_g, ΔΨ_h⟫`**: `⟪Ψ_g, Ψ_{h.lap}⟫ = (1/8π) ∫ (¼ + t²) eisT_h(t) conj eisT_g(t) dt`; the constant has no
share. -/
theorem plancherel_lap (g h : Profile) :
    inner ℂ (pseisH g) (pseisH h.lap) =
      (1 / (8 * π) : ℂ) * ∫ t : ℝ, ((1 / 4 + t ^ 2 : ℝ) : ℂ) * eisT h t * conj (eisT g t) := by
  rw [plancherel_pseis, hhat_lap_one]
  simp only [eisT_lap, mul_zero, zero_mul, zero_add]

/-- **`Δ` is symmetric on the pseudo-Eisenstein series**: `⟪Ψ_{g.lap}, Ψ_h⟫ = ⟪Ψ_g, Ψ_{h.lap}⟫`. -/
theorem inner_lap_symm (g h : Profile) : inner ℂ (pseisH g.lap) (pseisH h) = inner ℂ (pseisH g) (pseisH h.lap) := by
  rw [plancherel_lap, plancherel_pseis, hhat_lap_one]
  simp only [map_zero, mul_zero, zero_add, eisT_lap, map_mul, Complex.conj_ofReal]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  ring

/-- The integrand of `⟪Ψ_h, ΔΨ_h⟫` is real: `(¼ + t²) ‖eisT_h‖²`. -/
theorem lap_density (h : Profile) (t : ℝ) :
    ((1 / 4 + t ^ 2 : ℝ) : ℂ) * eisT h t * conj (eisT h t) = (((1 / 4 + t ^ 2) * ‖eisT h t‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem integrable_lap_density (h : Profile) : Integrable fun t : ℝ => (1 / 4 + t ^ 2) * ‖eisT h t‖ ^ 2 := by
  refine (integrable_eisT_mul h h.lap).norm.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [eisT_lap, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

theorem integrable_norm_sq_eisT (h : Profile) : Integrable fun t : ℝ => ‖eisT h t‖ ^ 2 := by
  refine (integrable_eisT_mul h h).norm.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [norm_mul, RCLike.norm_conj]
  ring

/-- `re ⟪Ψ_h, ΔΨ_h⟫ = (1/8π) ∫ (¼ + t²) ‖eisT_h‖²`. -/
theorem re_inner_lap (h : Profile) :
    (inner ℂ (pseisH h) (pseisH h.lap)).re = 1 / (8 * π) * ∫ t : ℝ, (1 / 4 + t ^ 2) * ‖eisT h t‖ ^ 2 := by
  rw [plancherel_lap]
  simp only [lap_density]
  rw [integral_complex_ofReal]
  have e : (1 / (8 * π) : ℂ) = ((1 / (8 * π) : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The spectral gap `¼` on the continuous part**: `re ⟪Ψ_h, ΔΨ_h⟫ ≥ ¼ · (1/8π) ∫ ‖eisT_h‖²`. -/
theorem inner_lap_ge (h : Profile) :
    1 / 4 * (1 / (8 * π) * ∫ t : ℝ, ‖eisT h t‖ ^ 2) ≤ (inner ℂ (pseisH h) (pseisH h.lap)).re := by
  rw [re_inner_lap]
  have hmono : ∫ t : ℝ, 1 / 4 * ‖eisT h t‖ ^ 2 ≤ ∫ t : ℝ, (1 / 4 + t ^ 2) * ‖eisT h t‖ ^ 2 := by
    refine integral_mono ((integrable_norm_sq_eisT h).const_mul _) (integrable_lap_density h) fun t => ?_
    simp only
    have := sq_nonneg (‖eisT h t‖)
    nlinarith [sq_nonneg t]
  rw [integral_const_mul] at hmono
  have hπ : 0 < 1 / (8 * π) := by positivity
  nlinarith

/-- **The spectral gap off the constants**: `re ⟪Ψ_h, ΔΨ_h⟫ ≥ ¼ (‖Ψ_h‖² − (3/2π) ‖ĥ(1)‖²)`, where `(3/2π)‖ĥ(1)‖²` is the
square of the projection of `Ψ_h` on the constants. -/
theorem inner_lap_ge_norm (h : Profile) :
    1 / 4 * (‖pseisH h‖ ^ 2 - 3 / (2 * π) * ‖hhat h 1‖ ^ 2) ≤ (inner ℂ (pseisH h) (pseisH h.lap)).re := by
  rw [norm_sq_pseis]
  have := inner_lap_ge h
  linarith

end RH.WaveSystem.TrackE2
