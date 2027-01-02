import Vendor.Whole.Dec23.TransferOperator.KernelChain
import Vendor.Whole.Jan01.Bottleneck.Cheeger

/-!
# The gap of a positive kernel is that its vacuum has no bottleneck

Tom, 2027-01-01: "port Lerch and Cheeger, then join them".

`K` is a symmetric continuous kernel on a compact space, `K ≥ c > 0`, whose operator `T` is positive: the hypotheses of
`RH.TransferOperator.exists_hasRatio`, which the transfer operator of the lattice has at every coupling.

* `IsVacuum μ K lam Ω`: `Ω > 0` is continuous, of norm one, with `∫ K(x, y) Ω(y) = lam Ω(x)`.
* `flow`, `weight`: `K(x, y) Ω(x) Ω(y)` on pairs and `lam Ω²` on points. The flow is symmetric with marginal the weight.
* `KernelNoBottleneck μ K h`: a set that the vacuum gives at most half its weight sends out, in one step, at least `h` times its
  weight.
* `jump_eq`: the energy of the jumps of `f` is `lam ‖fΩ‖² − ⟪fΩ, T (fΩ)⟫`.
* **`hasRatio_of_noBottleneck`**: no bottleneck below `h` gives the spectral ratio `1 − h²/2` (Cheeger).
* **`noBottleneck_of_hasRatio`**: a ratio `r < 1` leaves no bottleneck below `(1 − r)/2`.

ym_gap has the step before this on OpenAI's slice (`YangMills.SpectralTriple.slice_gap_iff_poincare`: the gap is a Poincaré
inequality for the jumps in the measure `Ω²`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.Bottleneck

open MeasureTheory Filter Topology Set RH.TransferOperator
open scoped ENNReal

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- **The vacuum of a kernel**: a positive continuous eigenfunction of norm one. -/
structure IsVacuum (K : C(X × X, ℝ)) (lam : ℝ) (Ω : C(X, ℝ)) : Prop where
  lam_pos : 0 < lam
  pos : ∀ x, 0 < Ω x
  eigen : ∀ x, ∫ y, K (x, y) * Ω y ∂μ = lam * Ω x
  unit : ∫ x, Ω x ^ 2 ∂μ = 1

/-- **No bottleneck below `h`**: a set of at most half the vacuum's weight sends out, in one step, at least `h` times its weight. -/
def KernelNoBottleneck (K : C(X × X, ℝ)) (h : ℝ) : Prop :=
  ∃ (lam : ℝ) (Ω : C(X, ℝ)), IsVacuum μ K lam Ω ∧ ∀ A : Set X, MeasurableSet A → ∫ x in A, Ω x ^ 2 ∂μ ≤ 1 / 2 →
    h * (lam * ∫ x in A, Ω x ^ 2 ∂μ) ≤ ∫ p in A ×ˢ Aᶜ, K p * (Ω p.1 * Ω p.2) ∂(μ.prod μ)

/-- The weight of a density. -/
theorem real_withDensity {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ρ : Y → ℝ} (hρ : Integrable ρ ν)
    (h0 : ∀ y, 0 ≤ ρ y) {A : Set Y} (hA : MeasurableSet A) :
    (ν.withDensity fun y ↦ ENNReal.ofReal (ρ y)).real A = ∫ y in A, ρ y ∂ν := by
  rw [measureReal_def, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hρ.integrableOn (Eventually.of_forall h0),
    ENNReal.toReal_ofReal (integral_nonneg h0)]

/-- An integral against a density. -/
theorem integral_withDensity' {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ρ : Y → ℝ} (hρ : Measurable ρ)
    (h0 : ∀ y, 0 ≤ ρ y) (F : Y → ℝ) :
    ∫ y, F y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (ρ y)) = ∫ y, ρ y * F y ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (h0 y)]

section vacuum

variable {μ}
variable {K : C(X × X, ℝ)} {lam : ℝ} {Ω : C(X, ℝ)}

/-- The flow of one step in the vacuum. -/
def flow (μ : Measure X) (K : C(X × X, ℝ)) (Ω : C(X, ℝ)) : Measure (X × X) :=
  (μ.prod μ).withDensity fun p ↦ ENNReal.ofReal (K p * (Ω p.1 * Ω p.2))

/-- The weight of the vacuum. -/
def weight (μ : Measure X) (lam : ℝ) (Ω : C(X, ℝ)) : Measure X :=
  μ.withDensity fun x ↦ ENNReal.ofReal (lam * Ω x ^ 2)

theorem cont_flow (K : C(X × X, ℝ)) (Ω : C(X, ℝ)) : Continuous fun p : X × X ↦ K p * (Ω p.1 * Ω p.2) := by fun_prop

theorem cont_weight (lam : ℝ) (Ω : C(X, ℝ)) : Continuous fun x ↦ lam * Ω x ^ 2 := by fun_prop

theorem int_cont {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [SecondCountableTopology Y] (ν : Measure Y) [IsFiniteMeasure ν] {ρ : Y → ℝ} (hρ : Continuous ρ) : Integrable ρ ν :=
  hρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

instance : IsFiniteMeasure (flow μ K Ω) :=
  isFiniteMeasure_withDensity_ofReal (int_cont (μ.prod μ) (cont_flow K Ω)).2

instance : IsFiniteMeasure (weight μ lam Ω) :=
  isFiniteMeasure_withDensity_ofReal (int_cont μ (cont_weight lam Ω)).2

variable (hv : IsVacuum μ K lam Ω) (hK : ∀ x y, K (x, y) = K (y, x)) (hK0 : ∀ p, 0 ≤ K p)

include hv hK0 in
theorem flow_nonneg (p : X × X) : 0 ≤ K p * (Ω p.1 * Ω p.2) :=
  mul_nonneg (hK0 p) (mul_nonneg (hv.pos _).le (hv.pos _).le)

include hv in
theorem weight_nonneg (x : X) : 0 ≤ lam * Ω x ^ 2 := mul_nonneg hv.lam_pos.le (sq_nonneg _)

include hv in
theorem weight_real {A : Set X} (hA : MeasurableSet A) : (weight μ lam Ω).real A = lam * ∫ x in A, Ω x ^ 2 ∂μ := by
  rw [weight, real_withDensity (int_cont μ (cont_weight lam Ω)) (weight_nonneg hv) hA, integral_const_mul]

include hv in
theorem weight_univ : (weight μ lam Ω).real univ = lam := by
  rw [weight_real hv MeasurableSet.univ, Measure.restrict_univ, hv.unit, mul_one]

include hv hK0 in
theorem flow_real {A : Set (X × X)} (hA : MeasurableSet A) :
    (flow μ K Ω).real A = ∫ p in A, K p * (Ω p.1 * Ω p.2) ∂(μ.prod μ) :=
  real_withDensity (int_cont (μ.prod μ) (cont_flow K Ω)) (flow_nonneg hv hK0) hA

include hv hK0 in
/-- The marginal of the flow is the weight: `Ω` is an eigenfunction. -/
theorem flow_fst : (flow μ K Ω).map Prod.fst = weight μ lam Ω := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA]
  have h1 : (flow μ K Ω).real (Prod.fst ⁻¹' A) = (weight μ lam Ω).real A := by
    rw [flow_real hv hK0 (measurable_fst hA), weight_real hv hA, ← prod_univ,
      setIntegral_prod _ (int_cont (μ.prod μ) (cont_flow K Ω)).integrableOn, Measure.restrict_univ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have h2 : ∀ y, K (x, y) * (Ω x * Ω y) = Ω x * (K (x, y) * Ω y) := fun y ↦ by ring
    simp only [h2]
    rw [integral_const_mul, hv.eigen]
    ring
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

include hK in
/-- The flow is symmetric. -/
theorem flow_swap : (flow μ K Ω).map Prod.swap = flow μ K Ω := by
  ext A hA
  rw [Measure.map_apply measurable_swap hA, flow, withDensity_apply _ (measurable_swap hA), withDensity_apply _ hA]
  have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).setLIntegral_comp_preimage hA
    (cont_flow K Ω).measurable.ennreal_ofReal
  rw [← h]
  refine lintegral_congr fun p ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [show K p.swap = K p from hK p.2 p.1, mul_comm (Ω p.2)]

include hv hK hK0 in
/-- **The energy of the jumps**: `½ ∫∫ (f(x) − f(y))² K(x, y) Ω(x) Ω(y) = lam ‖fΩ‖² − ⟪fΩ, T (fΩ)⟫`. -/
theorem jump_eq {f : X → ℝ} (hf : Measurable f) {g : L2 μ} (hg : (g : X → ℝ) =ᵐ[μ] fun x ↦ f x * Ω x) :
    Integrable f (weight μ lam Ω) ∧ Integrable (fun x ↦ f x ^ 2) (weight μ lam Ω) ∧
      ∫ x, f x ∂(weight μ lam Ω) = lam * inner ℝ (cls μ Ω) g ∧
      ∫ x, f x ^ 2 ∂(weight μ lam Ω) = lam * ‖g‖ ^ 2 ∧
      1 / 2 * ∫ p, (f p.1 - f p.2) ^ 2 ∂(flow μ K Ω) = lam * ‖g‖ ^ 2 - inner ℝ g (kerOp μ K g) := by
  have hwm : Measurable fun x ↦ lam * Ω x ^ 2 := (cont_weight lam Ω).measurable
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := (Lp.memLp g).integrable_sq
  have i2 : Integrable (fun x ↦ f x ^ 2) (weight μ lam Ω) := by
    rw [weight, integrable_withDensity_iff hwm.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hg2.const_mul lam).congr ?_
    filter_upwards [hg] with x hx
    rw [hx, ENNReal.toReal_ofReal (weight_nonneg hv x)]
    ring
  have i1 : Integrable f (weight μ lam Ω) :=
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 i2).integrable (by norm_num)
  have e1 : ∫ x, f x ∂(weight μ lam Ω) = lam * inner ℝ (cls μ Ω) g := by
    rw [weight, integral_withDensity' hwm (weight_nonneg hv), L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg, cls_ae μ Ω] with x hx h2
    rw [hx, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have e2 : ∫ x, f x ^ 2 ∂(weight μ lam Ω) = lam * ‖g‖ ^ 2 := by
    rw [weight, integral_withDensity' hwm (weight_nonneg hv), ← real_inner_self_eq_norm_sq, L2.inner_def,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨i1, i2, e1, e2, ?_⟩
  have hfst := flow_fst hv hK0
  have hsw := flow_swap (μ := μ) (Ω := Ω) hK
  have f2 := hf.pow_const 2
  have j1 := integrable_fst hfst f2 i2
  have j2 := integrable_snd hfst hsw f2 i2
  have j3 : Integrable (fun p : X × X ↦ f p.1 * f p.2) (flow μ K Ω) := by
    refine (j1.add j2).mono' ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (f p.1 + f p.2), sq_nonneg (f p.1 - f p.2), sq_nonneg (f p.1), sq_nonneg (f p.2)]
  have e3 : ∫ p, f p.1 * f p.2 ∂(flow μ K Ω) = inner ℝ g (kerOp μ K g) := by
    rw [flow, integral_withDensity' (cont_flow K Ω).measurable (flow_nonneg hv hK0), inner_kerOp]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hg,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hg] with p h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
    ring
  have h4 : (fun p : X × X ↦ (f p.1 - f p.2) ^ 2) = fun p ↦ f p.1 ^ 2 + f p.2 ^ 2 - 2 * (f p.1 * f p.2) := by
    funext p; ring
  have j12 : Integrable (fun p : X × X ↦ f p.1 ^ 2 + f p.2 ^ 2) (flow μ K Ω) := j1.add j2
  rw [h4, integral_sub j12 (j3.const_mul 2), integral_add j1 j2, integral_const_mul, integral_fst hfst f2,
    integral_snd hfst hsw f2, e2, e3]
  ring

end vacuum

/-- A positive symmetric operator whose form is at most `s ‖f‖²` on a subspace it keeps has norm at most `s` there. -/
theorem norm_le_of_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H}
    (hsymm : ∀ f g, inner ℝ (T f) g = inner ℝ f (T g)) (hpos : ∀ f, 0 ≤ inner ℝ f (T f)) {s : ℝ} {f : H}
    (h1 : inner ℝ f (T f) ≤ s * ‖f‖ ^ 2) (h2 : inner ℝ (T f) (T (T f)) ≤ s * ‖T f‖ ^ 2) : ‖T f‖ ≤ s * ‖f‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hfp : 0 < ‖f‖ := norm_pos_iff.2 hf
  have hs : 0 ≤ s := by
    have := (hpos f).trans h1
    by_contra hneg
    nlinarith [mul_pos (neg_pos.2 (not_le.1 hneg)) (pow_pos hfp 2)]
  rcases eq_or_lt_of_le (norm_nonneg (T f)) with h0 | h0
  · rw [← h0]; positivity
  -- the form on `f − t (T f)` is nonnegative for every `t`
  have hq : ∀ t : ℝ, 0 ≤ s * ‖f‖ ^ 2 - 2 * t * ‖T f‖ ^ 2 + t ^ 2 * (s * ‖T f‖ ^ 2) := fun t ↦ by
    have h3 := hpos (f - t • T f)
    have h4 : inner ℝ (f - t • T f) (T (f - t • T f)) =
        inner ℝ f (T f) - 2 * t * ‖T f‖ ^ 2 + t ^ 2 * inner ℝ (T f) (T (T f)) := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, ← hsymm f (T f), real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    rw [h4] at h3
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]
  rcases eq_or_lt_of_le hs with h5 | h5
  · have h6 := hq 1
    rw [← h5] at h6
    nlinarith [pow_pos h0 2]
  have h6 := hq (1 / s)
  have h7 : s * ‖f‖ ^ 2 - 2 * (1 / s) * ‖T f‖ ^ 2 + (1 / s) ^ 2 * (s * ‖T f‖ ^ 2) = s * ‖f‖ ^ 2 - ‖T f‖ ^ 2 / s := by
    field_simp; ring
  rw [h7] at h6
  have h8 : ‖T f‖ ^ 2 ≤ (s * ‖f‖) ^ 2 := by
    have h9 : ‖T f‖ ^ 2 / s ≤ s * ‖f‖ ^ 2 := by linarith
    rw [div_le_iff₀ h5] at h9
    nlinarith
  exact le_of_sq_le_sq h8 (by positivity)

section main

variable {μ}
variable {K : C(X × X, ℝ)}

/-- **No bottleneck gives the gap**, by Cheeger's inequality: the spectral ratio is at most `1 − h²/2`. -/
theorem hasRatio_of_noBottleneck (hK : ∀ x y, K (x, y) = K (y, x)) (hK0 : ∀ p, 0 ≤ K p)
    (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {h : ℝ} (hh : 0 < h) (hb : KernelNoBottleneck μ K h) :
    HasRatio (kerOp μ K) (1 - h ^ 2 / 2) := by
  obtain ⟨lam, Ω, hv, hA⟩ := hb
  have hnb : NoBottleneck (flow μ K Ω) (weight μ lam Ω) h := fun A hAm hhalf ↦ by
    rw [weight_real hv hAm, weight_univ hv] at hhalf
    have h1 : ∫ x in A, Ω x ^ 2 ∂μ ≤ 1 / 2 := by
      have := hv.lam_pos
      by_contra hcon
      nlinarith [mul_pos this (sub_pos.2 (not_le.1 hcon))]
    rw [weight_real hv hAm, flow_real hv hK0 (hAm.prod hAm.compl)]
    exact hA A hAm h1
  have hT : kerOp μ K (cls μ Ω) = lam • cls μ Ω := by
    rw [← cls_act]
    have : act μ K Ω = lam • Ω := by
      ext x; rw [act_apply, hv.eigen]; rfl
    rw [this]; exact map_smul (ContinuousMap.toLp 2 μ ℝ) lam Ω
  have hform : ∀ g : L2 μ, inner ℝ (cls μ Ω) g = 0 →
      inner ℝ g (kerOp μ K g) ≤ (1 - h ^ 2 / 2) * lam * ‖g‖ ^ 2 := fun g hg0 ↦ by
    have hm : Measurable fun x ↦ g x / Ω x := (Lp.stronglyMeasurable g).measurable.div Ω.continuous.measurable
    obtain ⟨i1, i2, e1, e2, e3⟩ := jump_eq hv hK hK0 hm (g := g)
      (Eventually.of_forall fun x ↦ (div_mul_cancel₀ _ (hv.pos x).ne').symm)
    have h2 := cheeger (flow_fst hv hK0) (flow_swap hK) hh hnb hm i1 i2 (by rw [e1, hg0, mul_zero])
    rw [e2, e3] at h2
    linarith
  have hsymm : ∀ f g : L2 μ, inner ℝ (kerOp μ K f) g = inner ℝ f (kerOp μ K g) := kerOp_symm μ hK
  refine ⟨lam, cls μ Ω, hv.lam_pos, ?_, hT, fun f hf ↦ ?_⟩
  · have h3 : ‖cls μ Ω‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_cls, ← hv.unit]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (sq (Ω x)).symm)
    nlinarith [norm_nonneg (cls μ Ω)]
  · refine norm_le_of_form hsymm hpos (hform f hf) (hform _ ?_)
    rw [← hsymm, hT, inner_smul_left, hf, mul_zero]

/-- **The vacuum of a positive kernel with a gap is a positive function.** -/
theorem exists_vacuum {c : ℝ} (hc : 0 < c) (hKc : ∀ p, c ≤ K p) (hK : ∀ x y, K (x, y) = K (y, x)) {r : ℝ} (hr : r ≤ 1)
    (h : HasRatio (kerOp μ K) r) : ∃ (lam : ℝ) (Ω : C(X, ℝ)), IsVacuum μ K lam Ω ∧
      ∀ f, inner ℝ (cls μ Ω) f = 0 → ‖kerOp μ K f‖ ≤ r * lam * ‖f‖ := by
  obtain ⟨lam, v, hl, hv1, hvT, hf⟩ := h
  have hsymm : ∀ f g : L2 μ, inner ℝ (kerOp μ K f) g = inner ℝ f (kerOp μ K g) := kerOp_symm μ hK
  -- `lam` is the top of the form
  have htop : ∀ g : L2 μ, inner ℝ g (kerOp μ K g) ≤ lam * ‖g‖ ^ 2 := fun g ↦ by
    set a := inner ℝ v g with ha
    set w := g - a • v with hw
    have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv1, one_pow]
    have hvw : inner ℝ v w = 0 := by rw [hw, inner_sub_right, inner_smul_right, hvv, ← ha]; ring
    have hg : g = a • v + w := by rw [hw]; abel
    have h1 : inner ℝ w (kerOp μ K w) ≤ lam * ‖w‖ ^ 2 := by
      have h2 := (real_inner_le_norm w (kerOp μ K w)).trans
        (mul_le_mul_of_nonneg_left (hf w hvw) (norm_nonneg w))
      have h3 : r * lam * ‖w‖ ^ 2 ≤ 1 * lam * ‖w‖ ^ 2 := by gcongr
      nlinarith
    have h4 : ‖g‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hg, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_smul_right, hvv, hvw, real_inner_comm v w, hvw,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; ring
    have h5 : inner ℝ g (kerOp μ K g) = lam * a ^ 2 + inner ℝ w (kerOp μ K w) := by
      have h6 : inner ℝ v (kerOp μ K w) = 0 := by rw [← hsymm, hvT, inner_smul_left, hvw, mul_zero]
      rw [hg, map_add, map_smul, hvT, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hvv, h6,
        real_inner_comm v w, hvw]
      simp only [conj_trivial]; ring
    rw [h5, h4]; linarith
  have hsq := int_abs_sq_le μ hc hKc htop (u := v)
    (by rw [hvT, inner_smul_right, real_inner_self_eq_norm_sq])
  -- choose the sign
  obtain ⟨u, hu1, huT, huf, hu0⟩ : ∃ u : L2 μ, ‖u‖ = 1 ∧ kerOp μ K u = lam • u ∧
      (∀ f, inner ℝ u f = 0 → ‖kerOp μ K f‖ ≤ r * lam * ‖f‖) ∧ ∫ x, |u x| ∂μ = ∫ x, u x ∂μ := by
    have hnn : 0 ≤ ∫ x, |v x| ∂μ := integral_nonneg fun x ↦ abs_nonneg _
    have hle : ∫ x, v x ∂μ ≤ ∫ x, |v x| ∂μ :=
      integral_mono (integrable_L2 μ v) (integrable_L2 μ v).abs fun x ↦ le_abs_self _
    have hle' : -∫ x, v x ∂μ ≤ ∫ x, |v x| ∂μ := by
      rw [← integral_neg]
      exact integral_mono (integrable_L2 μ v).neg (integrable_L2 μ v).abs fun x ↦ neg_le_abs _
    rcases le_total 0 (∫ x, v x ∂μ) with hs | hs
    · exact ⟨v, hv1, hvT, hf, le_antisymm (abs_le_of_sq_le_sq' hsq hs).2 hle⟩
    · refine ⟨-v, by rw [norm_neg, hv1], by rw [map_neg, hvT, smul_neg], fun f h0 ↦ hf f ?_, ?_⟩
      · rw [inner_neg_left] at h0; linarith
      · have e1 : ∫ x, |(-v : L2 μ) x| ∂μ = ∫ x, |v x| ∂μ := integral_congr_ae (by
          filter_upwards [Lp.coeFn_neg v] with x hx
          rw [hx, Pi.neg_apply, abs_neg])
        have e2 : ∫ x, (-v : L2 μ) x ∂μ = -∫ x, v x ∂μ := by
          rw [← integral_neg]
          exact integral_congr_ae (by filter_upwards [Lp.coeFn_neg v] with x hx; rw [hx, Pi.neg_apply])
        rw [e1, e2]
        refine le_antisymm ?_ hle'
        have hsq' : (∫ x, |v x| ∂μ) ^ 2 ≤ (-∫ x, v x ∂μ) ^ 2 := by rw [neg_sq]; exact hsq
        exact (abs_le_of_sq_le_sq' hsq' (by linarith)).2
  have hun : ∀ᵐ x ∂μ, 0 ≤ u x := by
    have h1 : ∫ x, (|u x| - u x) ∂μ = 0 := by
      rw [integral_sub (integrable_L2 μ u).abs (integrable_L2 μ u), hu0, sub_self]
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.2 (le_abs_self (u x)))
      ((integrable_L2 μ u).abs.sub (integrable_L2 μ u))).1 h1
    filter_upwards [h2] with x hx
    have hx' : |u x| - u x = 0 := hx
    have := abs_nonneg (u x)
    linarith
  have hup : 0 < ∫ x, u x ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hun) fun h0 ↦ ?_
    have h1 := (integral_eq_zero_iff_of_nonneg_ae hun (integrable_L2 μ u)).1 h0.symm
    have h2 : u = 0 := by
      apply Lp.ext
      filter_upwards [h1, Lp.coeFn_zero ℝ 2 μ] with x hx hx0
      rw [hx0]; exact hx
    rw [h2, norm_zero] at hu1
    exact zero_ne_one hu1
  obtain ⟨Ω, hΩ, hact⟩ := exists_continuous_eigen μ K hl.ne' huT
  have hae := cls_ae μ Ω
  rw [hΩ] at hae
  have heig : ∀ x, ∫ y, K (x, y) * Ω y ∂μ = lam * Ω x := fun x ↦ by
    rw [← act_apply, hact]; rfl
  have hΩi : Integrable (fun x ↦ Ω x) μ := int_cont μ Ω.continuous
  have hpt : ∀ x, 0 < Ω x := fun x ↦ by
    have h1 : c * ∫ y, Ω y ∂μ ≤ ∫ y, K (x, y) * Ω y ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hΩi.const_mul c) (int_cont μ (by fun_prop)) ?_
      filter_upwards [hun, hae] with y hy hy'
      exact mul_le_mul_of_nonneg_right (hKc _) (hy' ▸ hy)
    have h2 : ∫ y, Ω y ∂μ = ∫ y, u y ∂μ := integral_congr_ae (by filter_upwards [hae] with y hy; exact hy.symm)
    rw [heig, h2] at h1
    exact (mul_pos_iff_of_pos_left hl).1 (lt_of_lt_of_le (mul_pos hc hup) h1)
  refine ⟨lam, Ω, ⟨hl, hpt, heig, ?_⟩, by rw [hΩ]; exact huf⟩
  have h3 : ∫ x, Ω x * Ω x ∂μ = 1 := by
    rw [← inner_cls, hΩ, real_inner_self_eq_norm_sq, hu1, one_pow]
  rw [← h3]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ sq (Ω x))

/-- **A gap leaves no bottleneck**: the ratio `r` gives `h = (1 − r)/2`. -/
theorem noBottleneck_of_hasRatio {c : ℝ} (hc : 0 < c) (hKc : ∀ p, c ≤ K p) (hK : ∀ x y, K (x, y) = K (y, x)) {r : ℝ}
    (hr : r ≤ 1) (h : HasRatio (kerOp μ K) r) : KernelNoBottleneck μ K ((1 - r) / 2) := by
  have hK0 : ∀ p, 0 ≤ K p := fun p ↦ hc.le.trans (hKc p)
  obtain ⟨lam, Ω, hv, hf⟩ := exists_vacuum hc hKc hK hr h
  have hnb : NoBottleneck (flow μ K Ω) (weight μ lam Ω) ((1 - r) / 2) := by
    refine noBottleneck_of_gap (flow_fst hv hK0) (flow_swap hK) (by linarith) fun f hfm ⟨C, hC⟩ h0 ↦ ?_
    have hmem : MemLp (fun x ↦ f x * Ω x) 2 μ := by
      refine MemLp.of_bound (hfm.mul Ω.continuous.measurable).aestronglyMeasurable (C * ‖Ω‖)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hC x) (Ω.norm_coe_le_norm x) (norm_nonneg _) ((abs_nonneg _).trans (hC x))
    obtain ⟨-, -, e1, e2, e3⟩ := jump_eq hv hK hK0 hfm (g := hmem.toLp _) hmem.coeFn_toLp
    rw [e1] at h0
    have h1 : inner ℝ (cls μ Ω) (hmem.toLp _) = 0 := by
      rcases mul_eq_zero.1 h0 with h2 | h2
      · exact absurd h2 hv.lam_pos.ne'
      · exact h2
    have h3 := (real_inner_le_norm (hmem.toLp _) (kerOp μ K (hmem.toLp _))).trans
      (mul_le_mul_of_nonneg_left (hf _ h1) (norm_nonneg _))
    rw [e2, e3]
    nlinarith
  refine ⟨lam, Ω, hv, fun A hA hhalf ↦ ?_⟩
  have h1 := hnb A hA (by
    rw [weight_real hv hA, weight_univ hv]
    nlinarith [hv.lam_pos])
  rwa [weight_real hv hA, flow_real hv hK0 (hA.prod hA.compl)] at h1

end main

end RH.Bottleneck
