import Vendor.Whole.Dec30.WaveSystem.TrackB.Translation
import Vendor.Whole.Dec30.WaveSystem.TrackE1.HalfLine

/-!
# Wave system, layer L3, Track F2, module 1: multiplication operators and the modulation group on `L²(ℝ)`

Plan: `dag/plans/2026-12-30_wave_system.md`, section "L3: the wave group on the continuous part", step 4 (the energy space in
spectral coordinates, the free wave group on `L²(ℝ)`, the translation representation). Tom, 2026-12-30: "Commit E1 and the
join, then build the wave group on the continuous part".

## Found-table (tree and Mathlib, searched 2026-12-30)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports Solutions intake .lake/ym_gap .lake/alpo` by the
objects: `fourierTransformₗᵢ`, `fourierIntegral_comp_add_right`, `Lp.fourier`, `modulation`, `translation representation`,
`energy space`, `outgoing`, `mulOp`, `Lp ℂ 2 … ≃ₗᵢ`, `cexp … toLp`, `Real.fourierChar`, `compSubConstCLM`, `WithLp 2`.

| file | name | statement | how used here |
|---|---|---|---|
| `Vendor/Whole/Dec30/WaveSystem/TrackB/Translation.lean` | `L2R`, **`transl`**, `coeFn_transl`, `transl_add`, `transl_zero`, `ae_eq_comp_sub` | `transl t : L²(ℝ) ≃ₗᵢ L²(ℝ)`, `(transl t f)(x) = f(x − t)` a.e. | the translation group; modules 2, 5, 7 |
| `Vendor/Whole/Dec30/WaveSystem/TrackB/HalfLine.lean` | `DmL2`, `mem_DmL2`, `mem_DmL2_orth_iff` | incoming subspace `{f = 0 on (0,∞)}`; `f ∈ Dmᗮ ↔ f = 0 on (−∞,0)` | modules 7, 8: outgoing cusp data lands in `DmL2ᗮ`, incoming in `DmL2` |
| `Vendor/Whole/Dec30/WaveSystem/TrackE1/HalfLine.lean` | `L2p`, **`norm_sq_Lp`**, `resL`, `resL_ae`, `mp_neg_half`, `rt2`, `irt2`, `rt2_mul_irt2`, `norm_rt2_sq`, **`eisHalf`**, `eisHalf_pseis_ae` | `L²((0,∞))`; `‖g‖² = ∫‖g‖²`; restriction; `Neg` measure-preserving `Iio → Ioi`; `√2`; `eisHalf : Hc ≃ₗᵢ L2p`, `↦ (4π)^{−½} eisT P` | modules 1, 4, 6, 7 |
| `Vendor/Whole/Dec30/WaveSystem/TrackE1/Transform.lean` | `L2`, `uL`, `continuous_uL`, `norm_uL`, `ae_ne_zero`, `QcL`, `hL_neg` | `uL t = φ(½ − it)` (continuous, unimodular) | module 5 (scattering multipliers), 6, 7 |
| `Vendor/Whole/Dec30/WaveSystem/TrackE1/Range.lean` | `ae_comp_neg`, `uL_neg_eq`, `uL_mul_uL_neg`, `phi_mul_line` | `uL(−t) = φ(½ + it)`, `uL t · uL(−t) = 1` | module 5, 7 |
| `Vendor/Whole/Dec30/WaveSystem/TrackE1/LineDense.lean` | `FT` | `Lp.fourierTransformₗᵢ ℝ ℂ` | modules 2, 5 |
| `Vendor/Whole/Dec30/WaveSystem/ContinuousSpectrum.lean` | **`eisHalf_lap`**, `QcL_eq` | `eisHalf (QcL P.lap) = (¼ + t²) eisHalf (QcL P)` a.e. on `t > 0` | module 6 (`t·û ∈ L²`, energy identity) |
| `Vendor/Whole/Dec30/WaveSystem/TrackD2/Parseval.lean` | **`fourier_tilt`** | `𝓕(k e^{−σ·})(ξ) = ĥ(σ + 2πξ i)` | module 7 |
| `Vendor/Whole/Dec30/WaveSystem/TrackD2/Transform.lean` | `tilt`, `tilt_smooth`, `tilt_compact`, **`hhat_deriv`** | `∫ f′ e^{−su} = s ∫ f e^{−su}` | module 7 (`ĥ` of the velocity profile) |
| `Vendor/Whole/Dec24/TransferCluster/SlicePair.lean` | `mulOp`, `memLp_mul`, `mulOp_ae` | multiplication by a continuous real function on the real `L²(μ)` of a compact space | the template of `mulL` here (real scalars and a compact space: not usable as it stands) |
| `Vendor/Nov02/LPMargin.lean` (docstring) | — | cusp: `u = y^{½} v(log y)`, `v_tt = v_rr`, the wave group is translation in `r = log y`, `D±` | the picture checked in module 7 |
| `.lake/ym_gap/YM/Work/C14.lean` | `modulation_eq`, … | modulation of probes for distributions (a different object) | not used |
| Mathlib | `Lp.fourierTransformₗᵢ`, `SchwartzMap.toLp_fourier_eq`, `SchwartzMap.toLp_fourierInv_eq`, `SchwartzMap.denseRange_toLpCLM`, `SchwartzMap.compSubConstCLM`, `VectorFourier.fourierIntegral_comp_add_right`, `Real.fourierInv_eq_fourier_neg`, `DenseRange.equalizer`, `Lp.compMeasurePreservingₗᵢ`, `WithLp.prod_norm_sq_eq_of_L2`, `Real.map_volume_mul_left`, `tendsto_integral_filter_of_dominated_convergence` | | modules 1–7 |

**Not found anywhere** (all folders, by every name and formula above): multiplication by `e^{iτt}` on `L²(ℝ)` as a group; the
`L²` Fourier transform intertwining translation and modulation (Track B's report listed it as missing from Mathlib); a
dilation unitary on `L²(ℝ)`; an energy space or translation representation for the automorphic wave equation.

## This module

* `mulL μ g`: multiplication by a measurable `g` with `‖g‖ ≤ 1` on `L²(μ)`, a continuous linear map (`coeFn_mulL`,
  `mulL_mulL`, `mulL_one`); `mulU μ g`: for `‖g‖ = 1` it is a unitary (`coeFn_mulU`, `mulU_mul`).
* `chr τ t = e^{iτt}` and **`modL2 τ : L²(ℝ) ≃ₗᵢ L²(ℝ)`**, `(modL2 τ G)(t) = e^{iτt} G(t)`: **`modL2_add`**, **`modL2_zero`**,
  and **`continuous_modL2`** (strong continuity, by dominated convergence).

Convention: `modL2 τ` multiplies by `e^{iτt}` (physics sign), so the free wave group in spectral coordinates is `modL2 τ`
itself (module 4); Mathlib's character is `𝐞(x) = e^{2πix}`, so `𝐞(τt/2π) = chr τ t`.

## What is not here

The Fourier transform (module 2), the dilation (module 3). Modules: 1 `Modulation`, 2 `FourierShift`, 3 `Dilation`,
4 `Energy`, 5 `TransRep`, 6 `Automorphic`, 7 `Outgoing`, 8 `Incoming`, and `Axioms`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF2

open MeasureTheory Set Filter Complex
open scoped Topology

open RH.WaveSystem.TrackB (L2R transl coeFn_transl)

/-! ## 1. Multiplication by a bounded function -/

section mul

variable (μ : Measure ℝ)

theorem memLp_mul {g : ℝ → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) (f : Lp ℂ 2 μ) :
    MemLp (fun x => g x * f x) 2 μ :=
  (Lp.memLp f).of_le (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x))

/-- **Multiplication by a measurable `g` with `‖g‖ ≤ 1`** on `L²(μ)`. -/
def mulL (g : ℝ → ℂ) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul μ hg hb f).toLp _
      map_add' := fun f f' => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul μ hg hb (f + f')), Lp.coeFn_add f f',
          Lp.coeFn_add ((memLp_mul μ hg hb f).toLp _) ((memLp_mul μ hg hb f').toLp _),
          MemLp.coeFn_toLp (memLp_mul μ hg hb f), MemLp.coeFn_toLp (memLp_mul μ hg hb f')] with x h1 h2 h3 h4 h5
        rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul μ hg hb (c • f)), Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul μ hg hb f).toLp _), MemLp.coeFn_toLp (memLp_mul μ hg hb f)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1 fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_mul μ hg hb f)] with x hx
      change ‖((memLp_mul μ hg hb f).toLp _ : Lp ℂ 2 μ) x‖ ≤ 1 * ‖f x‖
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

variable {μ}

theorem coeFn_mulL {g : ℝ → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) (f : Lp ℂ 2 μ) :
    (mulL μ g hg hb f : ℝ → ℂ) =ᵐ[μ] fun x => g x * f x :=
  MemLp.coeFn_toLp (memLp_mul μ hg hb f)

theorem mulL_mulL {g g' : ℝ → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) (hg' : Measurable g')
    (hb' : ∀ x, ‖g' x‖ ≤ 1) (f : Lp ℂ 2 μ) :
    mulL μ g hg hb (mulL μ g' hg' hb' f) =
      mulL μ (fun x => g x * g' x) (hg.mul hg') (fun x => by
        rw [norm_mul]; exact mul_le_one₀ (hb x) (norm_nonneg _) (hb' x)) f := by
  apply Lp.ext
  filter_upwards [coeFn_mulL hg hb (mulL μ g' hg' hb' f), coeFn_mulL hg' hb' f,
    coeFn_mulL (g := fun x => g x * g' x) (hg.mul hg') (fun x => by
      rw [norm_mul]; exact mul_le_one₀ (hb x) (norm_nonneg _) (hb' x)) f] with x h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

theorem mulL_one (hg : Measurable fun _ : ℝ => (1 : ℂ)) (hb : ∀ x : ℝ, ‖(fun _ : ℝ => (1 : ℂ)) x‖ ≤ 1)
    (f : Lp ℂ 2 μ) : mulL μ (fun _ => 1) hg hb f = f := by
  apply Lp.ext
  filter_upwards [coeFn_mulL hg hb f] with x hx
  rw [hx, one_mul]

theorem norm_mulL {g : ℝ → ℂ} (hg : Measurable g) (h1 : ∀ x, ‖g x‖ = 1) (f : Lp ℂ 2 μ) :
    ‖mulL μ g hg (fun x => (h1 x).le) f‖ = ‖f‖ := by
  change ‖(memLp_mul μ hg (fun x => (h1 x).le) f).toLp _‖ = ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by rw [norm_mul, h1, one_mul])

theorem norm_conj_eq {g : ℝ → ℂ} (h1 : ∀ x, ‖g x‖ = 1) (x : ℝ) : ‖(starRingEnd ℂ) (g x)‖ = 1 := by
  rw [RCLike.norm_conj, h1]

theorem mul_conj_eq_one {g : ℝ → ℂ} (h1 : ∀ x, ‖g x‖ = 1) (x : ℝ) : g x * (starRingEnd ℂ) (g x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  norm_num

theorem measurable_conj_comp {g : ℝ → ℂ} (hg : Measurable g) : Measurable fun x => (starRingEnd ℂ) (g x) :=
  Complex.continuous_conj.measurable.comp hg

theorem mulL_conj_right {g : ℝ → ℂ} (hg : Measurable g) (h1 : ∀ x, ‖g x‖ = 1) (f : Lp ℂ 2 μ) :
    mulL μ g hg (fun x => (h1 x).le)
      (mulL μ (fun x => (starRingEnd ℂ) (g x)) (measurable_conj_comp hg) (fun x => (norm_conj_eq h1 x).le) f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_mulL hg (fun x => (h1 x).le)
      (mulL μ (fun x => (starRingEnd ℂ) (g x)) (measurable_conj_comp hg) (fun x => (norm_conj_eq h1 x).le) f),
    coeFn_mulL (g := fun x => (starRingEnd ℂ) (g x)) (measurable_conj_comp hg) (fun x => (norm_conj_eq h1 x).le) f]
    with x hx1 hx2
  rw [hx1, hx2, ← mul_assoc, mul_conj_eq_one h1, one_mul]

/-- **Multiplication by a unimodular measurable function is a unitary of `L²(μ)`.** -/
def mulU (μ : Measure ℝ) (g : ℝ → ℂ) (hg : Measurable g) (h1 : ∀ x, ‖g x‖ = 1) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (mulL μ g hg fun x => (h1 x).le).toLinearMap
      norm_map' := norm_mulL hg h1 }
    fun f => ⟨mulL μ (fun x => (starRingEnd ℂ) (g x)) (measurable_conj_comp hg)
        (fun x => (norm_conj_eq h1 x).le) f, mulL_conj_right hg h1 f⟩

theorem mulU_apply (g : ℝ → ℂ) (hg : Measurable g) (h1 : ∀ x, ‖g x‖ = 1) (f : Lp ℂ 2 μ) :
    mulU μ g hg h1 f = mulL μ g hg (fun x => (h1 x).le) f := rfl

theorem coeFn_mulU (g : ℝ → ℂ) (hg : Measurable g) (h1 : ∀ x, ‖g x‖ = 1) (f : Lp ℂ 2 μ) :
    (mulU μ g hg h1 f : ℝ → ℂ) =ᵐ[μ] fun x => g x * f x :=
  coeFn_mulL hg (fun x => (h1 x).le) f

theorem norm_mul_one {g g' : ℝ → ℂ} (h1 : ∀ x, ‖g x‖ = 1) (h1' : ∀ x, ‖g' x‖ = 1) (x : ℝ) :
    ‖g x * g' x‖ = 1 := by
  rw [norm_mul, h1, h1', one_mul]

theorem mulU_mul {g g' : ℝ → ℂ} (hg : Measurable g) (h1 : ∀ x, ‖g x‖ = 1) (hg' : Measurable g')
    (h1' : ∀ x, ‖g' x‖ = 1) (f : Lp ℂ 2 μ) :
    mulU μ (fun x => g x * g' x) (hg.mul hg') (norm_mul_one h1 h1') f = mulU μ g hg h1 (mulU μ g' hg' h1' f) := by
  apply Lp.ext
  filter_upwards [coeFn_mulU (fun x => g x * g' x) (hg.mul hg') (norm_mul_one h1 h1') f,
    coeFn_mulU g hg h1 (mulU μ g' hg' h1' f),
    coeFn_mulU g' hg' h1' f] with x h2 h3 h4
  rw [h2, h3, h4, mul_assoc]

end mul

/-! ## 2. The modulation group on `L²(ℝ)` -/

/-- The character `t ↦ e^{iτt}`. -/
def chr (τ t : ℝ) : ℂ := cexp (((τ * t : ℝ) : ℂ) * I)

theorem norm_chr (τ t : ℝ) : ‖chr τ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_chr (τ : ℝ) : Continuous (chr τ) := by
  unfold chr
  fun_prop

theorem measurable_chr (τ : ℝ) : Measurable (chr τ) := (continuous_chr τ).measurable

theorem chr_add (τ σ t : ℝ) : chr (τ + σ) t = chr τ t * chr σ t := by
  unfold chr
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chr_zero (t : ℝ) : chr 0 t = 1 := by
  simp [chr]

theorem chr_mul_comm (τ t : ℝ) : chr τ t = chr t τ := by
  unfold chr
  rw [mul_comm τ t]

/-- `e^{iθ} = cos θ + i sin θ`. -/
theorem chr_eq_cos_sin (τ t : ℝ) : chr τ t = (Real.cos (τ * t) : ℂ) + (Real.sin (τ * t) : ℂ) * I := by
  unfold chr
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- **The modulation group**: `(modL2 τ G)(t) = e^{iτt} G(t)`, a unitary of `L²(ℝ)`. -/
def modL2 (τ : ℝ) : L2R ≃ₗᵢ[ℂ] L2R := mulU volume (chr τ) (measurable_chr τ) (norm_chr τ)

theorem coeFn_modL2 (τ : ℝ) (G : L2R) : (modL2 τ G : ℝ → ℂ) =ᵐ[volume] fun t => chr τ t * G t :=
  coeFn_mulU _ _ _ G

/-- **`modL2` is a group**: `modL2 (τ + σ) = modL2 τ ∘ modL2 σ`. -/
theorem modL2_add (τ σ : ℝ) (G : L2R) : modL2 (τ + σ) G = modL2 τ (modL2 σ G) := by
  apply Lp.ext
  filter_upwards [coeFn_modL2 (τ + σ) G, coeFn_modL2 τ (modL2 σ G), coeFn_modL2 σ G] with t h1 h2 h3
  rw [h1, h2, h3, chr_add, mul_assoc]

theorem modL2_zero (G : L2R) : modL2 0 G = G := by
  apply Lp.ext
  filter_upwards [coeFn_modL2 0 G] with t h
  rw [h, chr_zero, one_mul]

theorem norm_sq_modL2_sub (τ τ₀ : ℝ) (G : L2R) :
    ‖modL2 τ G - modL2 τ₀ G‖ ^ 2 = ∫ t, ‖chr τ t - chr τ₀ t‖ ^ 2 * ‖G t‖ ^ 2 := by
  rw [TrackE1.norm_sq_Lp]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (modL2 τ G) (modL2 τ₀ G), coeFn_modL2 τ G, coeFn_modL2 τ₀ G] with t h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, ← sub_mul, norm_mul, mul_pow]

theorem norm_chr_sub_le (τ τ₀ t : ℝ) : ‖chr τ t - chr τ₀ t‖ ≤ 2 := by
  calc ‖chr τ t - chr τ₀ t‖ ≤ ‖chr τ t‖ + ‖chr τ₀ t‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_chr, norm_chr]; norm_num

/-- **Strong continuity of the modulation group**: `τ ↦ modL2 τ G` is continuous (dominated convergence, with the bound
`4‖G‖²`). -/
theorem continuous_modL2 (G : L2R) : Continuous fun τ => modL2 τ G := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hG2 : Integrable fun t => ‖G t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
  have hint : Tendsto (fun τ => ∫ t, ‖chr τ t - chr τ₀ t‖ ^ 2 * ‖G t‖ ^ 2) (𝓝 τ₀)
      (𝓝 (∫ t, ‖chr τ₀ t - chr τ₀ t‖ ^ 2 * ‖G t‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 4 * ‖G t‖ ^ 2) ?_ ?_ (hG2.const_mul 4) ?_
    · refine Eventually.of_forall fun τ => ?_
      exact ((((continuous_chr τ).sub (continuous_chr τ₀)).norm.pow 2).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable G).norm.pow 2)
    · refine Eventually.of_forall fun τ => Eventually.of_forall fun t => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have h := norm_chr_sub_le τ τ₀ t
      have h2 : ‖chr τ t - chr τ₀ t‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (chr τ t - chr τ₀ t)]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    · refine Eventually.of_forall fun t => ?_
      have hc : Continuous fun τ : ℝ => ‖chr τ t - chr τ₀ t‖ ^ 2 * ‖G t‖ ^ 2 := by
        have : Continuous fun τ : ℝ => chr τ t := by
          unfold chr
          fun_prop
        fun_prop
      exact hc.tendsto τ₀
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    integral_zero] at hint
  have e : (fun τ => ‖modL2 τ G - modL2 τ₀ G‖) =
      fun τ => Real.sqrt (∫ t, ‖chr τ t - chr τ₀ t‖ ^ 2 * ‖G t‖ ^ 2) := by
    funext τ
    rw [← norm_sq_modL2_sub, Real.sqrt_sq (norm_nonneg _)]
  rw [e, ← Real.sqrt_zero]
  exact hint.sqrt

end RH.WaveSystem.TrackF2
