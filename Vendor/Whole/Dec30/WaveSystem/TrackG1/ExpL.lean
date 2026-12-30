import Vendor.Whole.Dec30.WaveSystem.TrackB.HalfLine

/-!
# Wave system, layer L5, Track G1, module 1: the constraint vector `e^{u/2} 1_{u<0}`

Plan: `dag/plans/2026-12-30_wave_system.md`, section "L5: the Lax–Phillips system of the surface". Tom, 2026-12-30:
"Commit F2, then build D±, K and the Lax–Phillips system of the surface". Track G1 proves the analytic heart of L5: the
outgoing and incoming spaces are orthogonal (`scat_orth`, module 6); Track G2 builds the Lax–Phillips structure from it.

## Found-table (tree hits, read before any Lean; Track G1 as a whole)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports intake .lake/ym_gap` by the objects: `scat_orth`,
`Paley.?Wiener`, `e^{u/2}`, `exp (u / 2)`, `Iio 0).indicator`, `betaIntegral`, `Gamma_mul_Gamma_eq_betaIntegral`,
`norm_riemannZeta_le_of_two_le_re`, `norm_phi`, `phi_bdd`, `ofRealProfile`, `toLp_fourierInv_eq`,
`ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `: Profile where`.

| file | name | statement | how used |
|---|---|---|---|
| `TrackF2/TransRep.lean` | `Rf`, `Rf_apply`, **`scat`**, `scat_apply`, `MSc`, `mSc`, **`outRep_eq_scat`** | `Rf = FT ∘ dil 2π`, `(Rf G)(u) = (2π)^{−½}∫ G(t)e^{−iut}dt`; `scat = Rf ∘ φ(½ + i·) ∘ Rf⁻¹`; `outRep = scat ∘ inRep` | module 5 (the inner product on the Fourier side), module 6 (`D₊ ⊥ D₋`) |
| `TrackF2/Dilation.lean` | `dil`, `dil_apply`, `dil_dil`, `dilIso_eq_one`, `coeFn_dil`, `ae_comp_mul`, `sqc` | `(dil c f)(x) = √c f(cx)` | module 5 (`Rf⁻¹` of a test function) |
| `TrackF2/Modulation.lean` | `coeFn_mulU` | multiplication operators a.e. | module 5 |
| `TrackF2/Outgoing.lean` | `kapS`, `fourierInv_kapS` | the pattern `𝓕⁻(tilt Q σ)(x) = ĥ(σ − 2πx i)` via `Real.fourierInv_eq_fourier_neg`, `fourier_tilt` | module 5 follows it with `σ = 0` |
| `TrackB/HalfLine.lean` | **`DmL2`**, `mem_DmL2`, **`mem_DmL2_orth_iff`**, `expFun`, `expL2`, `inner_expL2` | `DmL2 = {f = 0 on (0,∞)}`, `DmL2ᗮ = {f = 0 on (−∞,0)}`; `e_μ = 1_{x≥0}e^{conj(μ)x}` | here (the pattern of `expL`), modules 6, 7 |
| `TrackE1/Transform.lean` | `FT`, `uL` (`= phiT(½ − it)`), `uL_eq` | the unitary `L²` Fourier transform; the line scattering coefficient | module 5 |
| `TrackE1/ProfileSpace.lean` | `Module ℂ Profile`, `k_sub`, `k_smul`, `hhat_sub`-style linearity | profiles form a vector space | module 6 (the constrained combination `χ − λχ₀`) |
| `TrackD2/Contour.lean` | **`contour`**, `conjP`, `hhat_conjP` | for `σ > 1`: `∫ φ ĥ_h conj ĥ_g(σ − it) = 2π(3/π)ĥ_h(1)conj ĥ_g(1) + ∫ (same on ½)` | module 4: the line moves from `½` to `σ`; the residue is `ĥ_g(1)`, killed by the constraint |
| `TrackD2/PhiStrip.lean` | `phiT`, `phiT_of_ne`, `norm_phiT_line` | `φ` with `φ(½) = −1`, modulus one on the line | modules 2, 5 |
| `TrackD2/Transform.lean` | `differentiable_hhat`, **`hhat_lap`**, `integrable_k`, `continuous_k`, `tilt`, `tilt_smooth`, `tilt_compact` | `ĥ_{P.lap}(s) = s(1 − s)ĥ(s)` | module 3: decay `1/(1 + t²)` uniformly deep in the half-plane |
| `TrackD2/Parseval.lean` | **`fourier_tilt`** | `𝓕(k e^{−σ·})(ξ) = ĥ(σ + 2πξ i)` | module 5 |
| `WaveSystem/Profile.lean` | `Profile`, `hhat`, `Profile.lap` | `ĥ(s) = ∫ k(u)e^{−su}du` | throughout |
| `WaveSystem/PhiBound.lean` | `norm_phi_le`, `norm_phi_le_two_mul` | `‖φ(s)‖ ≤ 1 + (2σ−1)/|t|` | read; inside D2's `contour` (horizontal edges) |
| `TrackD1/Orthogonal.lean` | **`ofRealProfile`** | a real test function as a profile | module 6 (test functions for the fundamental lemma) |
| `Vendor/P2M/Sol/S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.lean:147,170` | `norm_riemannZeta_le_of_two_le_re`, `norm_riemannZeta_ge_of_two_le_re` | `2 − π²/6 ≤ ‖ζ(s)‖ ≤ π²/6` on `Re s ≥ 2` | module 2 |
| `Vendor/FLT/Definitions/Def_AutomorphicForm_EisensteinScattering.lean` | `completedRiemannZeta_eq_mul_Gammaℝ` | `Λ(s) = ζ(s) Γℝ(s)` | module 2 |
| `.lake/ym_gap/RHClose/GammaHalfStep.lean` | `Bh`, `Bh_eq_Gamma`, `norm_sq_le` | `B(ν, ½) = Γ(ν)Γ(½)/Γ(ν + ½)`; `‖B(ν,½)‖² ≤ 3π/(2 Re ν)` for `Re ν ≥ 6` | read: the same Beta route; it sits in a separate Lake project, so module 2 proves the cruder `‖B(u,½)‖ ≤ ∫₀¹(1−x)^{−½}` for `Re u ≥ 1` directly |
| `.lake/ym_gap/YMGap/GapSupport.lean` | `YM.Paley.supports_above` | bounded holomorphic `F` on the closed upper half-plane with `‖F z‖ ≤ Ce^{−Δ Im z}` and `F(p) = ∫ e^{i x p}dμ` gives `supp μ ⊆ {x ≥ Δ}` | read: the Paley–Wiener support lemma for measures; here `φ` has a pole at `s = 1` and the objects are `L²` classes, so the support is read off by the fundamental lemma on half-lines instead |
| `TrackG2/Spaces.lean` (parallel) | `expFun`, `expL`, `inner_expL`, `ScatOrth` | the same constraint vector, and G1's statement as a hypothesis | here: `expFun` is written with the same body, so `TrackG1.expL` and `TrackG2.expL` agree by unfolding |
| Mathlib (stretch) | `dslope`, `differentiableAt_dslope_of_ne`, **`Complex.differentiableOn_dslope`**, `integral_integral_swap`, `Integrable.mul_prod`, `integral_exp_mul_complex_Iic`, `completedRiemannZeta_one_sub` | | modules 8, 9: the zero of `φ` at `1 − ρ/2` removes the pole of `1/(s₀ − s)`; Fubini identifies `Rf⁻¹` of the exponential |
| Mathlib | `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `betaIntegral_convergent`, `Gamma_one_half_eq`, `Gammaℝ_def`, `norm_cpow_eq_rpow_re_of_pos`, `SchwartzMap.toLp_fourierInv_eq`, `SchwartzMap.fourierInv_coe`, `Real.fourierInv_eq_fourier_neg`, `HasCompactSupport.toSchwartzMap`, **`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`**, `integral_univ_inv_one_add_sq`, `Filter.EventuallyEq.deriv` | | modules 2–6 |

**Not found anywhere** (all folders, by every name and formula above): the orthogonality of `L²[0,∞)` and `scat` of the
constrained `L²(−∞,0]`; a bound on `φ` for `Re s ≥ 3/2` uniform in `Im s`; one-sided exponential decay of profile transforms.
The new work is the join.

## Here (module 1)

* `expFun u = e^{u/2} 1_{u<0}`, **`expL`** its class in `L²(ℝ)` (the same body as `TrackG2.expFun`).
* **`inner_expL`**: `⟪expL, g⟫ = ∫_{u<0} e^{u/2} g(u) du`; **`expL_mem_DmL2`**: `expL` is supported in `(−∞, 0]`.

## What is not here

The bound on `φ` far right (module 2), the one-sided decay of transforms (module 3), the line shift (module 4), the Fourier
side of `⟪f, scat g⟫` (module 5), `scat_orth` (module 6), the general contour (module 7), the transform of the resonance
exponential (module 8), resonance vectors (module 9).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate

open RH.WaveSystem.TrackB (L2R DmL2 mem_DmL2)

/-- `u ↦ e^{u/2} 1_{u<0}`. -/
def expFun (u : ℝ) : ℂ := (Iio (0 : ℝ)).indicator (fun u => ((Real.exp (u / 2) : ℝ) : ℂ)) u

theorem expFun_of_neg {u : ℝ} (hu : u < 0) : expFun u = ((Real.exp (u / 2) : ℝ) : ℂ) :=
  Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu) _

theorem expFun_of_nonneg {u : ℝ} (hu : 0 ≤ u) : expFun u = 0 :=
  Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from not_lt.mpr hu) _

theorem memLp_expFun : MemLp expFun 2 volume := by
  have hmeas : AEStronglyMeasurable expFun volume :=
    (Measurable.indicator (by fun_prop) measurableSet_Iio).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have e : (fun x => ‖expFun x‖ ^ 2) = (Iio (0 : ℝ)).indicator fun x => Real.exp x := by
    funext x
    by_cases hx : x < 0
    · rw [expFun_of_neg hx, Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx), Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
      congr 1
      ring
    · rw [expFun_of_nonneg (not_lt.mp hx), Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hx)]
      simp
  rw [e, integrable_indicator_iff measurableSet_Iio]
  exact (integrableOn_exp_Iic 0).mono_set Iio_subset_Iic_self

/-- **The constraint vector** `expL = e^{u/2} 1_{u<0}` in `L²(ℝ)`: pairing with it is the residue of `φ(½ + it)` at
`s = 1` (module 6). -/
def expL : L2R := memLp_expFun.toLp _

theorem coeFn_expL : (expL : ℝ → ℂ) =ᵐ[volume] expFun := memLp_expFun.coeFn_toLp

/-- **`⟪expL, g⟫ = ∫_{u<0} e^{u/2} g(u) du`.** -/
theorem inner_expL (g : L2R) :
    ⟪expL, g⟫_ℂ = ∫ u in Iio (0 : ℝ), ((Real.exp (u / 2) : ℝ) : ℂ) * (g : ℝ → ℂ) u := by
  rw [L2.inner_def, ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expL] with u hu
  rw [hu]
  by_cases h : u < 0
  · rw [expFun_of_neg h, Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from h), RCLike.inner_apply,
      Complex.conj_ofReal]
    exact mul_comm _ _
  · rw [expFun_of_nonneg (not_lt.mp h), Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from h), inner_zero_left]

/-- `expL` is supported in `(−∞, 0]`. -/
theorem expL_mem_DmL2 : expL ∈ DmL2 := by
  rw [mem_DmL2]
  filter_upwards [coeFn_expL] with u hu hpos
  rw [hu, expFun_of_nonneg hpos.le]

/-- `expL ≠ 0`: it is `e^{u/2} ≠ 0` on all of `(−∞, 0)`. -/
theorem expL_ne_zero : expL ≠ 0 := by
  intro h
  have h1 : expFun =ᵐ[volume] (0 : ℝ → ℂ) := by
    have h0 := coeFn_expL
    rw [h] at h0
    exact h0.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)))
  have h2 : volume {x : ℝ | ¬ expFun x = (0 : ℝ → ℂ) x} = 0 := ae_iff.mp h1
  have h3 : Iio (0 : ℝ) ⊆ {x : ℝ | ¬ expFun x = (0 : ℝ → ℂ) x} := fun x hx => by
    show ¬ expFun x = 0
    rw [expFun_of_neg hx]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have := measure_mono (μ := (volume : Measure ℝ)) h3
  rw [h2, Real.volume_Iio] at this
  exact absurd this (by simp)

end RH.WaveSystem.TrackG1
