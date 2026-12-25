import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Eigenvalues
import Vendor.Whole.Dec21.BilliardBound.Operator

/-!
# Operators with a nonnegative square-integrable kernel

`Y` is a measurable space with an s-finite measure `ν`, `K : Y → Y → [0, ∞]` a measurable kernel.

* `kc ν K L`: the composition `∫ K(x, z) L(z, y) dν(z)`. `hsq ν K = ∫∫ K²`.
* `HasK ν A K`: the bounded operator `A` of the complex `L²(ν)` has the kernel `K`, and `∫∫ K² < ∞`.
* `HasK.comp`: the composition of the operators has the composition of the kernels. `HasK.add`: the sum. `HasK.mul_left`: a weight.
* `HasK.tsum_enorm`: `∑ ‖A e_i‖² = ∫∫ K²` over any countable Hilbert basis. `HasK.hasSum_inner`: the pairing `∑ ⟪A e_i, B e_i⟫ = ∫∫ K L`.
* `HasK.compact`: such an operator is compact. `exists_hasK`: every measurable `K ≥ 0` with `∫∫ K² < ∞` has an operator.

The measurable, unbounded version of `RH.TransferOperator.kerOp` (`Vendor/Whole/Dec23/TransferOperator/KernelOperator.lean`), which asks
for a continuous kernel on a compact space; the table is not compact and the loops in time are only a measure space. Used by name:
`RH.BilliardBound.eLpNorm_sq`; `ManyPoints.countable_of_orthonormal`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open MeasureTheory Filter Set Function RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate InnerProductSpace

variable {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]

/-- The composition of two kernels. -/
def kc (K L : Y → Y → ℝ≥0∞) : Y → Y → ℝ≥0∞ := fun x y => ∫⁻ z, K x z * L z y ∂ν

/-- `∫∫ K²`. -/
def hsq (K : Y → Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, K x y ^ 2 ∂ν ∂ν

variable {ν} {K L : Y → Y → ℝ≥0∞}

theorem measurable_kc (hK : Measurable (uncurry K)) (hL : Measurable (uncurry L)) : Measurable (uncurry (kc ν K L)) := by
  have h : Measurable fun p : (Y × Y) × Y => K p.1.1 p.2 * L p.2 p.1.2 :=
    (hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul (hL.comp (measurable_snd.prodMk measurable_fst.snd))
  exact h.lintegral_prod_right'

theorem lint_cs {f g : Y → ℝ≥0∞} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ x, f x * g x ∂ν) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂ν) * ∫⁻ x, g x ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  have k : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [mul_pow, k, k]

theorem kc_sq_le (hK : Measurable (uncurry K)) (hL : Measurable (uncurry L)) (x y : Y) :
    kc ν K L x y ^ 2 ≤ (∫⁻ z, K x z ^ 2 ∂ν) * ∫⁻ z, L z y ^ 2 ∂ν :=
  lint_cs (hK.of_uncurry_left).aemeasurable (hL.of_uncurry_right).aemeasurable

theorem measurable_row (hK : Measurable (uncurry K)) : Measurable fun x => ∫⁻ y, K x y ^ 2 ∂ν :=
  (show Measurable (uncurry fun x y => K x y ^ 2) from hK.pow_const 2).lintegral_prod_right'

theorem measurable_col (hK : Measurable (uncurry K)) : Measurable fun y => ∫⁻ x, K x y ^ 2 ∂ν :=
  (show Measurable (uncurry fun x y => K x y ^ 2) from hK.pow_const 2).lintegral_prod_left'

theorem hsq_swap (hK : Measurable (uncurry K)) : ∫⁻ y, ∫⁻ x, K x y ^ 2 ∂ν ∂ν = hsq ν K :=
  (lintegral_lintegral_swap (f := fun x y => K x y ^ 2) (hK.pow_const 2).aemeasurable).symm

theorem hsq_kc_le (hK : Measurable (uncurry K)) (hL : Measurable (uncurry L)) : hsq ν (kc ν K L) ≤ hsq ν K * hsq ν L := by
  calc hsq ν (kc ν K L) ≤ ∫⁻ x, ∫⁻ y, (∫⁻ z, K x z ^ 2 ∂ν) * ∫⁻ z, L z y ^ 2 ∂ν ∂ν ∂ν :=
        lintegral_mono fun x => lintegral_mono fun y => kc_sq_le hK hL x y
    _ = ∫⁻ x, (∫⁻ z, K x z ^ 2 ∂ν) * hsq ν L ∂ν := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul _ (measurable_col hL), hsq_swap hL]
    _ = _ := lintegral_mul_const _ (measurable_row hK)

/-! ## 1. Rows -/

theorem ae_row (hK : Measurable (uncurry K)) (h : hsq ν K ≠ ∞) : ∀ᵐ x ∂ν, ∫⁻ y, K x y ^ 2 ∂ν < ∞ :=
  ae_lt_top (measurable_row hK) h

theorem ae_fin (hK : Measurable (uncurry K)) {x : Y} (h : ∫⁻ y, K x y ^ 2 ∂ν < ∞) : ∀ᵐ y ∂ν, K x y < ∞ := by
  filter_upwards [ae_lt_top (hK.of_uncurry_left.pow_const 2) h.ne] with y hy
  exact (ENNReal.pow_lt_top_iff (n := 2)).1 hy |>.resolve_right two_ne_zero

theorem enorm_toReal {a : ℝ≥0∞} (h : a < ∞) : ‖((a.toReal : ℝ) : ℂ)‖ₑ = a := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne]

theorem enorm_toReal_le (a : ℝ≥0∞) : ‖((a.toReal : ℝ) : ℂ)‖ₑ ≤ a := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem memLp_row (hK : Measurable (uncurry K)) {x : Y} (h : ∫⁻ y, K x y ^ 2 ∂ν < ∞) :
    MemLp (fun y => (((K x y).toReal : ℝ) : ℂ)) 2 ν := by
  refine ⟨(Complex.measurable_ofReal.comp hK.of_uncurry_left.ennreal_toReal).aestronglyMeasurable, lt_top_iff_ne_top.2 fun htop => ?_⟩
  have e := eLpNorm_sq (fun y => (((K x y).toReal : ℝ) : ℂ)) ν
  rw [htop, ENNReal.top_pow two_ne_zero] at e
  exact ((lintegral_mono fun y => pow_le_pow_left' (enorm_toReal_le (K x y)) 2).trans_lt h).ne e.symm

theorem enormsq_Lp (f : Lp ℂ 2 ν) : ‖f‖ₑ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν := by rw [Lp.enorm_def, eLpNorm_sq]

/-- The row `y ↦ K(x, y)` as a vector. -/
theorem exists_row (hK : Measurable (uncurry K)) {x : Y} (h : ∫⁻ y, K x y ^ 2 ∂ν < ∞) :
    ∃ r : Lp ℂ 2 ν, ‖r‖ₑ ^ 2 = ∫⁻ y, K x y ^ 2 ∂ν ∧ ∀ f : Lp ℂ 2 ν, ⟪r, f⟫_ℂ = ∫ y, ((K x y).toReal : ℂ) * f y ∂ν := by
  refine ⟨(memLp_row hK h).toLp _, ?_, fun f => ?_⟩
  · rw [enormsq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_row hK h).coeFn_toLp, ae_fin hK h] with y a b
    rw [a, enorm_toReal b]
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_row hK h).coeFn_toLp] with y a
    rw [a, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

theorem parseval {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : HilbertBasis ι ℂ E) (r : E) :
    HasSum (fun i => ‖⟪e i, r⟫_ℂ‖ ^ 2) (‖r‖ ^ 2) := by
  have h2 := Complex.hasSum_re (e.hasSum_inner_mul_inner r r)
  have e1 : (⟪r, r⟫_ℂ).re = ‖r‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [e1] at h2
  refine h2.congr_fun fun k => ?_
  rw [← inner_conj_symm (e k) r, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, RCLike.norm_conj]

theorem enorm_sq_eq {E : Type*} [SeminormedAddCommGroup E] (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem tsum_enorm_of_hasSum {ι E : Type*} [SeminormedAddCommGroup E] {f : ι → E} {a : ℝ} (h : HasSum (fun i => ‖f i‖ ^ 2) a) :
    ∑' i, ‖f i‖ₑ ^ 2 = ENNReal.ofReal a := by
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]
  exact tsum_congr fun i => enorm_sq_eq _

theorem hasSum_of_tsum_enorm {ι E : Type*} [SeminormedAddCommGroup E] {f : ι → E} {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∑' i, ‖f i‖ₑ ^ 2 = a) : HasSum (fun i => ‖f i‖ ^ 2) a.toReal := by
  have h1 : ∑' i, ENNReal.ofReal (‖f i‖ ^ 2) = a := by rw [← h]; exact tsum_congr fun i => (enorm_sq_eq _).symm
  have h2 := ENNReal.hasSum_toReal (f := fun i => ENNReal.ofReal (‖f i‖ ^ 2)) (by rw [h1]; exact ha)
  rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top), h1] at h2
  exact h2.congr_fun fun i => (ENNReal.toReal_ofReal (by positivity)).symm

/-! ## 2. Operators with a kernel -/

variable (ν) in
/-- **The operator `A` has the nonnegative, square-integrable kernel `K`.** -/
structure HasK (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (K : Y → Y → ℝ≥0∞) : Prop where
  meas : Measurable (uncurry K)
  fin : hsq ν K ≠ ∞
  ae : ∀ f : Lp ℂ 2 ν, (A f : Y → ℂ) =ᵐ[ν] fun x => ∫ y, ((K x y).toReal : ℂ) * f y ∂ν

variable {A B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}

/-- **`∑ ‖A e_i‖² = ∫∫ K²`** over a countable Hilbert basis. -/
theorem HasK.tsum_enorm (h : HasK ν A K) {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    ∑' i, ‖A (e i)‖ₑ ^ 2 = hsq ν K := by
  simp only [enormsq_Lp]
  rw [← lintegral_tsum fun i => ((Lp.aestronglyMeasurable (A (e i))).enorm.pow_const 2)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_row h.meas h.fin, ae_all_iff.2 fun i => h.ae (e i)] with x hx hA
  obtain ⟨r, h1, h2⟩ := exists_row h.meas hx
  simp only [hA, ← h2]
  rw [← h1, enorm_sq_eq, ← tsum_enorm_of_hasSum (parseval e r)]
  refine tsum_congr fun i => ?_
  rw [← inner_conj_symm, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]

theorem HasK.hasSum (h : HasK ν A K) {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    HasSum (fun i => ‖A (e i)‖ ^ 2) (hsq ν K).toReal := hasSum_of_tsum_enorm h.fin (h.tsum_enorm e)

theorem lint_row_mul_ne_top (hK : Measurable (uncurry K)) {x : Y} (h : ∫⁻ y, K x y ^ 2 ∂ν < ∞) {g : Y → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hg2 : ∫⁻ y, g y ^ 2 ∂ν ≠ ∞) : ∫⁻ y, K x y * g y ∂ν < ∞ := by
  have h1 := (lint_cs (ν := ν) hK.of_uncurry_left.aemeasurable hg).trans_lt (ENNReal.mul_lt_top h (lt_top_iff_ne_top.2 hg2))
  exact (ENNReal.pow_lt_top_iff.1 h1).resolve_right two_ne_zero

theorem enormsq_ne_top (f : Lp ℂ 2 ν) : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν ≠ ∞ := by
  rw [← enormsq_Lp]; exact ENNReal.pow_ne_top enorm_ne_top

theorem integrable_row_mul (hK : Measurable (uncurry K)) {x : Y} (h : ∫⁻ y, K x y ^ 2 ∂ν < ∞) (f : Lp ℂ 2 ν) :
    Integrable (fun y => ((K x y).toReal : ℂ) * f y) ν := by
  refine ⟨(memLp_row hK h).1.mul (Lp.aestronglyMeasurable f), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_)
    (lint_row_mul_ne_top hK h (Lp.aestronglyMeasurable f).enorm (enormsq_ne_top f))
  rw [enorm_mul]
  exact mul_le_mul_left (enorm_toReal_le _) _

/-- **The kernel of a composition.** -/
theorem HasK.comp (hA : HasK ν A K) (hB : HasK ν B L) : HasK ν (A ∘L B) (kc ν K L) where
  meas := measurable_kc hA.meas hB.meas
  fin := ne_top_of_le_ne_top (ENNReal.mul_ne_top hA.fin hB.fin) (hsq_kc_le hA.meas hB.meas)
  ae f := by
    have hrow2 := ae_row (measurable_kc hA.meas hB.meas)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hA.fin hB.fin) (hsq_kc_le hA.meas hB.meas))
    filter_upwards [hA.ae (B f), ae_row hA.meas hA.fin, hrow2] with x h1 hx hx2
    have hfm := (Lp.aestronglyMeasurable f)
    have hm : AEStronglyMeasurable (uncurry fun z y => ((K x z).toReal : ℂ) * (((L z y).toReal : ℂ) * f y)) (ν.prod ν) := by
      refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_ (hfm.comp_snd))
      · exact (Complex.measurable_ofReal.comp (hA.meas.of_uncurry_left.comp measurable_fst).ennreal_toReal).aestronglyMeasurable
      · exact (Complex.measurable_ofReal.comp hB.meas.ennreal_toReal).aestronglyMeasurable
    have hint : Integrable (uncurry fun z y => ((K x z).toReal : ℂ) * (((L z y).toReal : ℂ) * f y)) (ν.prod ν) := by
      refine ⟨hm, ?_⟩
      have hle : ∫⁻ z, ∫⁻ y, ‖((K x z).toReal : ℂ) * (((L z y).toReal : ℂ) * f y)‖ₑ ∂ν ∂ν ≤
          ∫⁻ z, K x z * ∫⁻ y, L z y * ‖f y‖ₑ ∂ν ∂ν := by
        refine lintegral_mono fun z => ?_
        have hmz : AEMeasurable (fun y => L z y * ‖f y‖ₑ) ν := hB.meas.of_uncurry_left.aemeasurable.mul hfm.enorm
        rw [← lintegral_const_mul'' _ hmz]
        refine lintegral_mono fun y => ?_
        simp only [enorm_mul]
        gcongr <;> exact enorm_toReal_le _
      rw [HasFiniteIntegral, lintegral_prod _ hm.enorm]
      refine hle.trans_lt (lint_row_mul_ne_top hA.meas hx ?_ ?_)
      · exact (hB.meas.aemeasurable.mul (hfm.comp_snd).enorm : AEMeasurable
          (uncurry fun z y => L z y * ‖f y‖ₑ) (ν.prod ν)).lintegral_prod_right'
      · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hB.fin (enormsq_ne_top f)) ?_
        rw [hsq, ← lintegral_mul_const _ (measurable_row hB.meas)]
        exact lintegral_mono fun z => lint_cs hB.meas.of_uncurry_left.aemeasurable hfm.enorm
    rw [ContinuousLinearMap.comp_apply, h1]
    calc ∫ z, ((K x z).toReal : ℂ) * (B f) z ∂ν = ∫ z, ∫ y, ((K x z).toReal : ℂ) * (((L z y).toReal : ℂ) * f y) ∂ν ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hB.ae f] with z hz
          rw [hz, integral_const_mul]
      _ = ∫ y, ∫ z, ((K x z).toReal : ℂ) * (((L z y).toReal : ℂ) * f y) ∂ν ∂ν := integral_integral_swap hint
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_fin (measurable_kc hA.meas hB.meas) hx2] with y hy
          have hme : Measurable fun z => K x z * L z y := hA.meas.of_uncurry_left.mul hB.meas.of_uncurry_right
          have e1 : (kc ν K L x y).toReal = ∫ z, (K x z * L z y).toReal ∂ν :=
            (integral_toReal hme.aemeasurable (ae_lt_top hme hy.ne)).symm
          simp only [← mul_assoc]
          rw [integral_mul_const, e1, ← integral_complex_ofReal]
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun z => by simp [ENNReal.toReal_mul])

theorem HasK.add (hA : HasK ν A K) (hB : HasK ν B L) : HasK ν (A + B) (fun x y => K x y + L x y) := by
  have hfin : hsq ν (fun x y => K x y + L x y) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := 2 * hsq ν K + 2 * hsq ν L)
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hA.fin, ENNReal.mul_ne_top (by simp) hB.fin⟩) ?_
    have h2 : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
      have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
      norm_num at this
      rwa [mul_add] at this
    have ha : Measurable (uncurry fun x y => 2 * K x y ^ 2) := (hA.meas.pow_const 2).const_mul 2
    calc _ ≤ ∫⁻ x, ∫⁻ y, (2 * K x y ^ 2 + 2 * L x y ^ 2) ∂ν ∂ν := lintegral_mono fun x => lintegral_mono fun y => h2 _ _
      _ = ∫⁻ x, (2 * ∫⁻ y, K x y ^ 2 ∂ν) + 2 * ∫⁻ y, L x y ^ 2 ∂ν ∂ν := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_add_left (ha.of_uncurry_left (x := x)), lintegral_const_mul _ (hA.meas.of_uncurry_left.pow_const 2),
            lintegral_const_mul _ (hB.meas.of_uncurry_left.pow_const 2)]
      _ = _ := by
          rw [lintegral_add_left ((measurable_row hA.meas).const_mul 2), lintegral_const_mul _ (measurable_row hA.meas),
            lintegral_const_mul _ (measurable_row hB.meas)]
          rfl
  refine ⟨hA.meas.add hB.meas, hfin, fun f => ?_⟩
  filter_upwards [hA.ae f, hB.ae f, Lp.coeFn_add (A f) (B f), ae_row hA.meas hA.fin, ae_row hB.meas hB.fin] with x a b c d e
  rw [_root_.add_apply, c, Pi.add_apply, a, b, ← integral_add (integrable_row_mul hA.meas d f) (integrable_row_mul hB.meas e f)]
  refine integral_congr_ae ?_
  filter_upwards [ae_fin hA.meas d, ae_fin hB.meas e] with y u v
  rw [ENNReal.toReal_add u.ne v.ne]
  push_cast
  ring

/-- **The Hilbert–Schmidt pairing.** -/
theorem HasK.hasSum_inner (hA : HasK ν A K) (hB : HasK ν B L) {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    HasSum (fun i => (⟪A (e i), B (e i)⟫_ℂ).re) (∫⁻ x, ∫⁻ y, K x y * L x y ∂ν ∂ν).toReal := by
  have h := (((hA.add hB).hasSum e).sub ((hA.hasSum e).add (hB.hasSum e))).mul_left (1 / 2)
  have hm : Measurable (uncurry fun x y => K x y * L x y) := hA.meas.mul hB.meas
  have key : hsq ν (fun x y => K x y + L x y) = (hsq ν K + hsq ν L) + 2 * ∫⁻ x, ∫⁻ y, K x y * L x y ∂ν ∂ν := by
    have hp : ∀ F : Y → Y → ℝ≥0∞, Measurable (uncurry F) → ∫⁻ x, ∫⁻ y, F x y ∂ν ∂ν = ∫⁻ p, F p.1 p.2 ∂(ν.prod ν) := fun F hF =>
      (lintegral_prod _ hF.aemeasurable).symm
    unfold hsq
    rw [hp _ ((hA.meas.add hB.meas).pow_const 2), hp _ (hA.meas.pow_const 2), hp _ (hB.meas.pow_const 2), hp _ hm,
      ← lintegral_const_mul (μ := ν.prod ν) (f := fun p : Y × Y => K p.1 p.2 * L p.1 p.2) 2 hm,
      ← lintegral_add_left (μ := ν.prod ν) (f := fun p : Y × Y => K p.1 p.2 ^ 2) (hA.meas.pow_const 2),
      ← lintegral_add_left (μ := ν.prod ν) (f := fun p : Y × Y => K p.1 p.2 ^ 2 + L p.1 p.2 ^ 2)
        ((hA.meas.pow_const 2).add (hB.meas.pow_const 2))]
    exact lintegral_congr fun p => by ring
  have hfin : 2 * ∫⁻ x, ∫⁻ y, K x y * L x y ∂ν ∂ν ≠ ∞ :=
    ne_top_of_le_ne_top (hA.add hB).fin (by rw [key]; exact le_add_self)
  have hv : (∫⁻ x, ∫⁻ y, K x y * L x y ∂ν ∂ν).toReal =
      1 / 2 * ((hsq ν fun x y => K x y + L x y).toReal - ((hsq ν K).toReal + (hsq ν L).toReal)) := by
    rw [key, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hA.fin, hB.fin⟩) hfin, ENNReal.toReal_add hA.fin hB.fin, ENNReal.toReal_mul]
    simp
  rw [hv]
  refine h.congr_fun fun i => ?_
  rw [_root_.add_apply, @norm_add_sq ℂ]
  simp only [RCLike.re_to_complex]
  ring

/-- **An operator with a square-integrable kernel is compact.** -/
theorem HasK.compact [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] (h : HasK ν A K) : IsCompactOperator A := by
  classical
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  have : Countable w := ManyPoints.countable_of_orthonormal e.orthonormal
  have hS := h.hasSum e
  let P : Finset w → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := fun s => ∑ k ∈ s, (innerSL ℂ (e k)).smulRight (A (e k))
  have hPc : ∀ s, IsCompactOperator (P s) := fun s => by
    have h1 : ∀ k, IsCompactOperator ((innerSL ℂ (e k)).smulRight (A (e k)) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) := fun k => by
      have h2 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ (A (e k))) :=
        isCompactOperator_of_locallyCompactSpace_rng _
      exact h2.comp_clm (innerSL ℂ (e k))
    exact Submodule.sum_mem (compactOperator (RingHom.id ℂ) (Lp ℂ 2 ν) (Lp ℂ 2 ν)) fun k _ => h1 k
  have hPa : ∀ s f, P s f = ∑ k ∈ s, ⟪e k, f⟫_ℂ • A (e k) := fun s f => by simp only [P, sum_apply]; rfl
  let R : Finset w → ℝ := fun s => √(∑' k : {k // k ∉ s}, ‖A (e k)‖ ^ 2)
  have hR : Tendsto R atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_tsum_compl_atTop_zero fun k => ‖A (e k)‖ ^ 2)
    rwa [Real.sqrt_zero] at h1
  have hb : ∀ s, ‖A - P s‖ ≤ R s := fun s => ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => by
    have h1 : HasSum (fun k => ⟪e k, f⟫_ℂ • A (e k)) (A f) := by
      have := (e.hasSum_repr f).mapL A
      refine this.congr_fun fun k => ?_
      rw [map_smul, HilbertBasis.repr_apply_apply]
    refine le_of_tendsto (((h1.sub (hasSum_sum_of_ne_finset_zero (f := fun k => if k ∈ s then ⟪e k, f⟫_ℂ • A (e k) else 0) (s := s)
      fun k hk => if_neg hk)).norm)) (Eventually.of_forall fun t => ?_) |>.trans' (le_of_eq ?_)
    · have e1 : ∑ k ∈ t, (⟪e k, f⟫_ℂ • A (e k) - if k ∈ s then ⟪e k, f⟫_ℂ • A (e k) else 0) =
          ∑ k ∈ t.filter (· ∉ s), ⟪e k, f⟫_ℂ • A (e k) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ s <;> simp [hk]
      rw [e1]
      calc ‖∑ k ∈ t.filter (· ∉ s), ⟪e k, f⟫_ℂ • A (e k)‖ ≤ ∑ k ∈ t.filter (· ∉ s), ‖A (e k)‖ * ‖⟪e k, f⟫_ℂ‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_smul, mul_comm])
        _ ≤ √(∑ k ∈ t.filter (· ∉ s), ‖A (e k)‖ ^ 2) * √(∑ k ∈ t.filter (· ∉ s), ‖⟪e k, f⟫_ℂ‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ R s * ‖f‖ := by
            refine mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            · have h2 : Summable fun k : {k // k ∉ s} => ‖A (e k)‖ ^ 2 := hS.summable.subtype _
              have h3 := h2.sum_le_tsum (Finset.univ.map ⟨fun k : {k // k ∈ t.filter (· ∉ s)} => (⟨k.1, (Finset.mem_filter.1 k.2).2⟩ :
                {k // k ∉ s}), fun a b hab => Subtype.ext (congrArg (fun q : {k // k ∉ s} => q.1) hab)⟩) fun _ _ => by positivity
              refine le_trans (le_of_eq ?_) h3
              rw [Finset.sum_map]
              exact (Finset.sum_coe_sort (t.filter (· ∉ s)) fun k => ‖A (e k)‖ ^ 2).symm
            · refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
              exact sum_le_hasSum _ (fun _ _ => by positivity) (parseval e f)
    · rw [sub_apply, hPa]
      congr 2
      exact Finset.sum_congr rfl fun k hk => (if_pos hk).symm
  have hlim : Tendsto P atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun s => norm_nonneg _) (fun s => by rw [norm_sub_rev]; exact hb s) hR
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hPc)

/-- **Every nonnegative measurable kernel with `∫∫ K² < ∞` has an operator.** -/
theorem exists_hasK (hK : Measurable (uncurry K)) (hfin : hsq ν K ≠ ∞) : ∃ A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, HasK ν A K := by
  have hm : ∀ f : Lp ℂ 2 ν, AEStronglyMeasurable (fun x => ∫ y, ((K x y).toReal : ℂ) * f y ∂ν) ν := fun f => by
    have h1 : StronglyMeasurable (uncurry fun x y => ((K x y).toReal : ℂ) * f y) :=
      (Complex.measurable_ofReal.comp hK.ennreal_toReal).stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
    exact h1.integral_prod_right'.aestronglyMeasurable
  have hb : ∀ f : Lp ℂ 2 ν, ∫⁻ x, ‖∫ y, ((K x y).toReal : ℂ) * f y ∂ν‖ₑ ^ 2 ∂ν ≤ hsq ν K * ‖f‖ₑ ^ 2 := fun f => by
    rw [hsq, ← lintegral_mul_const _ (measurable_row hK), enormsq_Lp]
    refine lintegral_mono fun x => (pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun y => ?_)) 2).trans (lint_cs hK.of_uncurry_left.aemeasurable (Lp.aestronglyMeasurable f).enorm)
    rw [enorm_mul]
    exact mul_le_mul_left (enorm_toReal_le _) _
  have hmem : ∀ f : Lp ℂ 2 ν, MemLp (fun x => ∫ y, ((K x y).toReal : ℂ) * f y ∂ν) 2 ν := fun f => by
    refine ⟨hm f, lt_top_iff_ne_top.2 fun htop => ?_⟩
    have e := eLpNorm_sq (fun x => ∫ y, ((K x y).toReal : ℂ) * f y ∂ν) ν
    rw [htop, ENNReal.top_pow two_ne_zero] at e
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (ENNReal.pow_ne_top enorm_ne_top)) (hb f) e.symm
  let A₀ : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_row hK hfin] with x hx
        rw [Pi.add_apply, ← integral_add (integrable_row_mul hK hx f) (integrable_row_mul hK hx g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
  refine ⟨A₀.mkContinuous (√(hsq ν K).toReal) fun f => ?_, hK, hfin, fun f => (hmem f).coeFn_toLp⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have h1 : ‖A₀ f‖ₑ ^ 2 ≤ hsq ν K * ‖f‖ₑ ^ 2 := by
    rw [enormsq_Lp]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hb f)
    filter_upwards [(hmem f).coeFn_toLp] with x hx
    exact congrArg (fun a : ℂ => ‖a‖ₑ ^ 2) hx
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin (ENNReal.pow_ne_top enorm_ne_top)) h1
  simpa [ENNReal.toReal_mul] using h2

/-- A bounded operator is determined by its kernel. -/
theorem HasK.unique (hA : HasK ν A K) (hB : HasK ν B K) : A = B :=
  ContinuousLinearMap.ext fun f => Lp.ext ((hA.ae f).trans (hB.ae f).symm)

theorem HasK.congr (h : HasK ν A K) {K' : Y → Y → ℝ≥0∞} (hK' : Measurable (uncurry K')) (e : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, K x y = K' x y) :
    HasK ν A K' := by
  refine ⟨hK', ?_, fun f => (h.ae f).trans ?_⟩
  · have : hsq ν K' = hsq ν K := lintegral_congr_ae (e.mono fun x hx => lintegral_congr_ae (hx.mono fun y hy => by simp only [hy]))
    rw [this]; exact h.fin
  · filter_upwards [e] with x hx
    exact integral_congr_ae (hx.mono fun y hy => by simp only [hy])

/-- **Multiplication by a measurable weight `0 ≤ w ≤ 1`.** -/
theorem exists_mul (w : Y → ℝ) (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) :
    ∃ M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, ∀ f, (M f : Y → ℂ) =ᵐ[ν] fun x => (w x : ℂ) * f x := by
  have hmem : ∀ f : Lp ℂ 2 ν, MemLp (fun x => (w x : ℂ) * f x) 2 ν := fun f => by
    refine MemLp.of_le (Lp.memLp f) ((Complex.measurable_ofReal.comp hw).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 x)
  let M₀ : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx]; simp only [Pi.add_apply]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  refine ⟨M₀.mkContinuous 1 fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_, fun f => (hmem f).coeFn_toLp⟩
  filter_upwards [(hmem f).coeFn_toLp] with x hx
  have hx' : (M₀ f : Y → ℂ) x = (w x : ℂ) * f x := hx
  rw [hx', norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 x)]
  exact mul_le_mul_of_nonneg_right (h1 x) (norm_nonneg _)

theorem HasK.mul_left (h : HasK ν A K) {w : Y → ℝ} (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1)
    {M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hM : ∀ f, (M f : Y → ℂ) =ᵐ[ν] fun x => (w x : ℂ) * f x) :
    HasK ν (M ∘L A) (fun x y => ENNReal.ofReal (w x) * K x y) := by
  refine ⟨(ENNReal.measurable_ofReal.comp (hw.comp measurable_fst)).mul h.meas, ?_, fun f => ?_⟩
  · refine ne_top_of_le_ne_top h.fin (lintegral_mono fun x => lintegral_mono fun y => pow_le_pow_left' ?_ 2)
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (h1 x))
  · filter_upwards [hM (A f), h.ae f] with x a b
    rw [ContinuousLinearMap.comp_apply, a, b, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 x)]
    push_cast
    ring

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.HasK.comp
#print axioms RH.GravityLaw.CircleBox.HasK.hasSum_inner
#print axioms RH.GravityLaw.CircleBox.HasK.compact
#print axioms RH.GravityLaw.CircleBox.exists_hasK
