import Vendor.Whole.Dec30.WaveSystem.TrackH1.Truncate
import Vendor.Whole.Dec30.WaveSystem.TrackE1.HalfLine

/-!
# Wave system, Track J1, module 1: every wave in the Lax–Phillips space `K` of the modular surface dies out

Plan: `dag/plans/2026-12-30_wave_system.md`, section "After L5: chasing Lax–Phillips further", item J1. Tom, 2026-12-30:
"shouldnl't we chase lax philips more", "Deploy the cusp forms and the graph with a cusp".

## Found-table (Track J1 as a whole; searched 2026-12-30 before any Lean)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports` (and `lean_local_search` over every folder) by the
objects: `outRep_Z`, `norm_Z`, `tendsto_Z`, `Z τ x → 0`, `Iio (-τ)`, `KopE`, `psiE`, `gradE_sq`, `wirtinger_half`, `ctHalf`,
`constant term`, `cusp`, `mem_cusp_iff`, `orthogonal_pseis`, `integral_tile_pseis_coord`, `lintegral_strip_le`, `EvenF`,
`Sym`, `integral_half`, `opk`, `opk_smul`, `affM`, `uu_gl`, `integral_H`, `crd`, `vadd`, `modular_T_smul`, `coe_J_smul`,
`tail_sq`, `mass_bound`, `lintegral_table`, `lintegral_tile`, `compact_gram`, `Pop_near`, `Pop_compact`, `uvec`, `ell`,
`psi_near`, `finite_dimensional_eigenspace`, `orthogonalComplement_iSup_eigenspaces_eq_bot`, `IsCompactOperator.codRestrict`,
`exists_eigen_in`, `ctFun`, `constantTermL2`, `rconv`.

| file | name | statement | how used |
|---|---|---|---|
| `TrackH1/Truncate.lean` | **`outRep_Z`**, `outRep_mem_DmL2` | `x ∈ K`, `τ ≥ 0`: `outRep (Z τ x) =ᵐ 1_{u<0} (outRep x)(u − τ)` | module 1 (`norm_Z_sq`) |
| `TrackF2/TransRep.lean` | `outRep : En ≃ₗᵢ L2R` | the outgoing translation representation, unitary | module 1 |
| `TrackE1/HalfLine.lean` | **`norm_sq_Lp`** | `‖g‖² = ∫ ‖g‖²` in `L²(μ)` | module 1 |
| `TrackG2/Surface.lean`, `Definitions/Def_RH_Triangle_Scattering.lean` | `surface`, `LaxPhillips.K`, `Z`, `IsEigen` | the surface's system | module 1 |
| `TrackC2/EvenExt.lean` | `extE`, `EvenF`, `EE`, `measurable_EE`, `even_EE`, `locInt_EE`, `local_L1E`, `psiE`, `psiE_smooth`, `psiE_even`, `psiE_continuous`, `psiE_add`, `psiE_smul`, `memLp_psiE`, **`KopE`**, `KopE_ae`, `EE_KopE`, **`KopE_symm`**, **`gradE_sq`** | the even extension, the smoothing operator `KopE f = [op Φ₀ (EE f)]`, self-adjoint; energy `≤ C²‖f‖²` | modules 2–5 |
| `TrackC2/Wirtinger.lean` | **`wirtinger_half`** | `4π² ∫₀^{½}|g|² ≤ ∫₀^{½}|g′|²` for zero-mean `g` | module 4 (tail bound) |
| `TrackC2/Symmetry.lean` | `Sym`, **`integral_half`**, `coe_T_smul`, `coe_S_smul` | for `Sym F` continuous, `∫₀^{½} F(x+iy) = ½ ∫₀¹ F(x+iy)` | module 3 |
| `Plancherel.lean` | **`cusp`**, **`mem_cusp_iff`** | `cusp = (span Ψ)ᗮ`; `f ∈ cusp ↔ ctHalf f = 0` a.e. on `y > 0` | modules 3–5 |
| `TrackD1/Orthogonal.lean` | `ctHalf`, **`orthogonal_iff_forall`** | `ctHalf f y = ∫₀^{½} extE f (x+iy) dx`; `f ∈ (span Ψ)ᗮ ↔ ∀ P, ⟪Ψ_P, f⟫ = 0` | module 3 |
| `TrackD1/Unfold.lean` | `cpt`, `coe_cpt`, `cpt_re`, `cpt_im`, `measurable_cpt`, **`integral_tile_pseis_coord`**, **`lintegral_strip_le`** | unfolding `∫_tile conj(F) Ψ_P = ∫_{y>0} y⁻² (∫₀^{½} conj F(x+iy)) h(y)`; integrability on the strip | module 3 (`KopE_mem_cusp`) |
| `TrackD1/Pseis.lean` | `pseis`, `pseisH`, `pseisH_ae`, `enorm_window`, `measurable_h` | the pseudo-Eisenstein series | module 3 |
| `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/PointPair.lean` | **`opk`**, **`opk_smul`**, `affM`, `affM_coe`, `affM_det`, `crd`, `upP`, **`integral_H`** | `opk k F z = ∫ F w k(uu z w)`; it commutes with every real matrix of positive determinant; `w ↦ yw + x`; `∫_ℍ G(crd w) = ∫_{y>0} y⁻² G` | module 2: the translation step and the null-set step |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Operator.lean` | `uu_gl` | `uu (g z) (g w) = uu z w`, `det g > 0` | through `opk_smul` |
| `Vendor/Whole/Dec21/BilliardBound/` | `tile`, `table`, `W`, `exists_W_SL`, `exists_W_J`, `H`, `op`, `Phi0`, `hb`, `hb_cut`, `Cut.bounded`, `Cut.zero_of_dist`, `uu_nonneg`, `continuous_uu`, `LocInt`, `inner_eq`, `lintegral_table`, `lintegral_tile`, `table_subset_upper`, `px`, `hasDerivAt_px`, `continuousOn_px`, `aemeasurable_table`, `cusp` (the region), `measurableSet_cusp`, **`compact_gram`**, `coe_eq`, `kernel_support`, `tail_sq`, `Pop_near`, `psi_near`, `psi_bound`, `ell`, `uvec` | the odd sector: `Pop_near`/`Pop_compact` are the skeleton of module 5, `tail_sq` of module 4, `psi_near`…`uvec` copied for `psiE` | by name, and as templates |
| Mathlib | `ContinuousLinearMap.finite_dimensional_eigenspace`, `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`, `IsCompactOperator.codRestrict`, `integral_smul_eq_self`, `Function.Periodic.intervalIntegral_add_eq`, `integral_integral_swap`, `Measure.quasiMeasurePreserving_snd`, `measurableEmbedding_subRight`, `tendsto_integral_filter_of_dominated_convergence` | the compact self-adjoint spectral theorem; Fubini; periodicity | modules 1, 2, 5 |
| `Ports/AlpogeRow0b/GroundTheory/AutomorphicForms/CuspidalDiscreteness/` | `constantTermL2`, `ctFun`, `rconv`, `rconv_mul_right`, `ae_ctFun_congr` | Alpöge's adelic `GL_n` constant term and right convolution | read: the idea that convolution commutes with translation is the route of module 2; adelic, not used by name |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Joint.lean` | `exists_eigen_in` | a compact symmetric operator nonzero on a closed invariant subspace has an eigenvector there | read; module 5 uses Mathlib's spectral theorem directly |

**Not found anywhere** (all folders, by every name and formula above): the decay `Z(τ)x → 0` on `K`; the constant term of a
point-pair smoothing (`∫₀¹ op Φ F(x + iy) dx`) in any form; `KopE` mapping `cusp` to `cusp`; a tail bound or compactness for
the even sector.

## What the tree already has on decay (read; this module does not reprove them)

* `Vendor/Nov01/Scattering.lean`: `LaxPhillips.norm_Z_le_vendored` (`‖Z t x‖ ≤ ‖x‖`) and `rh_iff_LP_decay_vendored`
  (`Theorems/Thm_RH_Paths_Scattering_LaxPhillips_rh_iff_LP_decay.lean`): RH iff every eigenvector decays at rate `¼`.
* `TrackG2/Surface.lean`: `surface_norm_Z_le`, `surface_rh_iff_decay` (the same for the surface; unconditional in
  `ModularSpectrum.lean`, `surface_rh_iff_decay`).
* `Vendor/Whole/Dec30/LatticeHP/LatticeGenerator.lean`: `RH.LatticeGenerator.lp_decay` (the model semigroup on `ℓ²` over the
  resonances decays at rate `¼`).
* `TrackH1/Eigen.lean`: `eigen_exp` (every eigenvalue has `Re μ < 0`, by the exponential functional equation).

These are statements about eigenvectors or about the norm bound `‖Z‖ ≤ 1`. New here: the exact energy formula `norm_Z_sq` and
the decay `tendsto_Z` of **every** vector of `K`, not only of eigenvectors (strong stability of the compressed semigroup).

## This module

* **`norm_Z_sq`**: for `x ∈ K`, `τ ≥ 0`, `‖Z(τ)x‖² = ∫_{v < −τ} |outRep x (v)|²`: the compressed wave keeps exactly the part of
  its outgoing profile that has not yet crossed `u = −τ`.
* **`tendsto_Z`**: `Z(τ)x → 0` as `τ → ∞`, for every `x ∈ K` (dominated convergence on the tail of an `L²` profile).
* `norm_Z_antitone`: the energy left in `K` never increases.
* **`isEigen_re_neg`**: every eigenvalue of the surface's semigroup has `Re μ < 0`, from the decay alone (a second route to
  H1's `Re μ < 0`, without the functional equation).
* `eq_zero_of_norm_Z`: a vector of `K` whose energy never leaks out of `K` is `0`.

## What is not here

A rate: the decay is not uniform on the unit ball of `K` (the eigenvectors decay at exactly `e^{−τ/4}`, `Resonances.lean`); a
uniform rate would need completeness of the resonance vectors in `K`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ1

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate Topology

open RH.WaveSystem.TrackB (L2R)
open RH.WaveSystem.TrackF2 (En outRep)
open RH.WaveSystem.TrackG2 (surface)

theorem integrable_sq (g : L2R) : Integrable fun v : ℝ => ‖(g : ℝ → ℂ) v‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)

/-- **The energy left in `K`**: for `x ∈ K` and `τ ≥ 0`, `‖Z(τ)x‖² = ∫_{v < −τ} |outRep x (v)|²`. -/
theorem norm_Z_sq {x : En} (hx : x ∈ surface.K) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖surface.Z τ x‖ ^ 2 = ∫ v in Iio (-τ), ‖(outRep x : ℝ → ℂ) v‖ ^ 2 := by
  rw [← LinearIsometryEquiv.norm_map outRep, TrackE1.norm_sq_Lp]
  have h1 : ∫ u, ‖(outRep (surface.Z τ x) : ℝ → ℂ) u‖ ^ 2 =
      ∫ u, (Iio (0 : ℝ)).indicator (fun u => ‖(outRep x : ℝ → ℂ) (u - τ)‖ ^ 2) u := by
    refine integral_congr_ae ?_
    filter_upwards [TrackH1.outRep_Z hx hτ] with u hu
    rw [hu]
    by_cases h : u ∈ Iio (0 : ℝ)
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
      norm_num
  rw [h1, integral_indicator measurableSet_Iio]
  have e : (fun u : ℝ => u - τ) ⁻¹' Iio (-τ) = Iio 0 := by
    ext u; simp
  have h2 := (measurePreserving_sub_right (volume : Measure ℝ) τ).setIntegral_preimage_emb
    (measurableEmbedding_subRight τ) (fun v => ‖(outRep x : ℝ → ℂ) v‖ ^ 2) (Iio (-τ))
  rw [e] at h2
  exact h2

/-- The tail integral of an integrable function tends to `0`. -/
theorem tendsto_tail {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun τ : ℝ => ∫ v in Iio (-τ), g v) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ)) (l := atTop)
    (F := fun τ : ℝ => (Iio (-τ)).indicator g) (f := fun _ => (0 : ℝ)) (fun v => ‖g v‖)
    (Eventually.of_forall fun τ => (hg.aestronglyMeasurable.indicator measurableSet_Iio))
    (Eventually.of_forall fun τ => ae_of_all _ fun v => by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_self' (fun _ _ => norm_nonneg _) v)
    hg.norm
    (ae_of_all _ fun v => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (-v)] with τ hτ
      rw [indicator_of_notMem (show v ∉ Iio (-τ) from fun h => by simp only [mem_Iio] at h; linarith)])
  rw [integral_zero] at h
  refine h.congr fun τ => ?_
  rw [integral_indicator measurableSet_Iio]

/-- **Every wave in `K` dies out**: `Z(τ)x → 0` as `τ → ∞`, for every `x ∈ K`. -/
theorem tendsto_Z {x : En} (hx : x ∈ surface.K) : Tendsto (fun τ => surface.Z τ x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun τ => ‖surface.Z τ x‖ ^ 2) atTop (𝓝 0) := by
    refine (tendsto_tail (integrable_sq (outRep x))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    rw [norm_Z_sq hx hτ]
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun τ => ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- **The energy left in `K` never increases.** -/
theorem norm_Z_antitone {x : En} (hx : x ∈ surface.K) {τ τ' : ℝ} (hτ : 0 ≤ τ) (hle : τ ≤ τ') :
    ‖surface.Z τ' x‖ ≤ ‖surface.Z τ x‖ := by
  have h : ‖surface.Z τ' x‖ ^ 2 ≤ ‖surface.Z τ x‖ ^ 2 := by
    rw [norm_Z_sq hx (hτ.trans hle), norm_Z_sq hx hτ]
    exact setIntegral_mono_set (integrable_sq (outRep x)).integrableOn
      (ae_of_all _ fun v => by positivity) (Iio_subset_Iio (neg_le_neg hle)).eventuallyLE
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **Every eigenvalue decays**: `surface.IsEigen μ → Re μ < 0`, from `tendsto_Z` alone. -/
theorem isEigen_re_neg {μ : ℂ} (h : surface.IsEigen μ) : μ.re < 0 := by
  obtain ⟨x, hK, h0, hx⟩ := h
  by_contra hc
  push Not at hc
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 h0
  have h1 : ∀ τ : ℝ, 0 ≤ τ → ‖x‖ ≤ ‖surface.Z τ x‖ := by
    intro τ hτ
    rw [hx τ hτ, norm_smul, Complex.norm_exp]
    have : (μ * τ).re = μ.re * τ := by simp
    rw [this]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc hτ))
  have h2 := (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_Z hK)).eventually (gt_mem_nhds hx0)
  obtain ⟨τ, hτ1, hτ2⟩ := (h2.and (eventually_ge_atTop 0)).exists
  linarith [h1 τ hτ2]

/-- **No energy stays in `K` forever**: if `‖Z(τ)x‖ = ‖x‖` for every `τ ≥ 0`, then `x = 0`. -/
theorem eq_zero_of_norm_Z {x : En} (hx : x ∈ surface.K) (h : ∀ τ : ℝ, 0 ≤ τ → ‖surface.Z τ x‖ = ‖x‖) : x = 0 := by
  have h1 := tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_Z hx)
  have h2 : Tendsto (fun τ => ‖surface.Z τ x‖) atTop (𝓝 ‖x‖) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    rw [h τ hτ]
  exact norm_eq_zero.1 (tendsto_nhds_unique h2 h1)

end RH.WaveSystem.TrackJ1
