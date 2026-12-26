import Vendor.Whole.Dec25.WeakCoupling.SharedLink
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Two plaquettes glued along a link, for U(1): the drop tends to zero

The same gluing as `Vendor/Whole/Dec25/WeakCoupling/TwoPlaquettes.lean` with angles for links: the plaquettes are `p = a + u` and `q = b - u`, the weight is
`e^{β (cos p + cos q)}`, the current is `β (sin p + sin q)`, and the larger plaquette `p + q = a + b` does not contain the shared link `u`.

* **`gluedDrop_le`**: for `β > 0` the drop is at most `64/β`. **`tendsto_gluedDrop`**: it tends to `0` as `β → ∞`.

For SU(2) it tends to `2`. The current of U(1) is, up to an error of size `1/β` in the mean square, a function of the larger plaquette alone. The constant
`64` is not sharp: the computed drop is close to `1/(4β)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink.U1

open MeasureTheory ProbabilityTheory RH.ScaleSplit Filter Topology

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The circle of angles. -/
abbrev T1 := AddCircle (2 * Real.pi)

/-- Its Haar probability. -/
abbrev haar : Measure T1 := AddCircle.haarAddCircle

def ucos (t : T1) : ℝ := Real.Angle.cos t
def usin (t : T1) : ℝ := Real.Angle.sin t

lemma continuous_ucos : Continuous ucos := Real.Angle.continuous_cos
lemma continuous_usin : Continuous usin := Real.Angle.continuous_sin

lemma sq_add_sq (t : T1) : usin t ^ 2 + ucos t ^ 2 = 1 := by
  have := Real.Angle.cos_sq_add_sin_sq t
  simp only [ucos, usin]; linarith

lemma usin_add (s t : T1) : usin (s + t) = usin s * ucos t + ucos s * usin t := Real.Angle.sin_add s t

lemma integrable_circle {f : T1 → ℝ} (hf : Continuous f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_circle (f : T1 → ℝ) : ∫ t, f t ∂haar = (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, f (t : T1) := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) f]
  congr 2; ring

/-- The normalization of one plaquette. -/
def Z (β : ℝ) : ℝ := ∫ t, Real.exp (β * ucos t) ∂haar

lemma continuous_weight (β : ℝ) : Continuous fun t => Real.exp (β * ucos t) := Real.continuous_exp.comp (continuous_const.mul continuous_ucos)

lemma Z_pos (β : ℝ) : 0 < Z β := by
  rw [Z]
  exact integral_exp_pos (integrable_circle (continuous_weight β))

/-- `β E[sin²] = E[cos] ≤ 1`. -/
lemma sin_sq_le (β : ℝ) : β * ∫ t, usin t ^ 2 * Real.exp (β * ucos t) ∂haar ≤ Z β := by
  have hd : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt (fun t => Real.exp (β * Real.cos t) * Real.sin t)
      (Real.cos t * Real.exp (β * Real.cos t) - β * (Real.sin t ^ 2 * Real.exp (β * Real.cos t))) t := fun t _ => by
    have ha := ((Real.hasDerivAt_cos t).const_mul β).exp.mul (Real.hasDerivAt_sin t)
    refine ha.congr_deriv ?_
    ring
  have i1 : IntervalIntegrable (fun t => Real.cos t * Real.exp (β * Real.cos t)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => Real.sin t ^ 2 * Real.exp (β * Real.cos t)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub (i2.const_mul β))
  rw [intervalIntegral.integral_sub i1 (i2.const_mul β), intervalIntegral.integral_const_mul] at h
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, mul_zero, sub_zero] at h
  have h1 : β * ∫ t, usin t ^ 2 * Real.exp (β * ucos t) ∂haar = ∫ t, ucos t * Real.exp (β * ucos t) ∂haar := by
    rw [integral_circle, integral_circle, mul_left_comm]
    congr 1
    exact (sub_eq_zero.mp h).symm
  rw [h1, Z]
  refine integral_mono (integrable_circle (continuous_ucos.mul (continuous_weight β))) (integrable_circle (continuous_weight β)) fun t => ?_
  have h2 : ucos t ≤ 1 := by nlinarith [sq_add_sq t, sq_nonneg (usin t), sq_nonneg (ucos t - 1)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h2

/-- `β² E[(1 - cos)²] ≤ 16`. -/
lemma one_sub_cos_sq_le {β : ℝ} (hβ : 0 < β) : β ^ 2 * ∫ t, (1 - ucos t) ^ 2 * Real.exp (β * ucos t) ∂haar ≤ 16 * Z β := by
  have hp : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, β ^ 2 * ((1 - Real.cos t) ^ 2 * Real.exp (β * Real.cos t)) ≤
      8 * Real.exp (β * Real.cos (t / 2)) := fun t ht => by
    have hc : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])
    have hc1 := Real.cos_le_one (t / 2)
    have ht2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
    have h0 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
    have hq := Real.quadratic_le_exp_of_nonneg (x := β * (1 - Real.cos t) / 2) (by positivity)
    have h1 : β ^ 2 * (1 - Real.cos t) ^ 2 ≤ 8 * Real.exp (β * (1 - Real.cos t) / 2) := by nlinarith [mul_nonneg hβ.le h0]
    have h2 : β * (1 - Real.cos t) / 2 + β * Real.cos t ≤ β * Real.cos (t / 2) := by
      rw [ht2]; nlinarith [mul_nonneg hβ.le (mul_nonneg hc (sub_nonneg.mpr hc1))]
    calc β ^ 2 * ((1 - Real.cos t) ^ 2 * Real.exp (β * Real.cos t)) = β ^ 2 * (1 - Real.cos t) ^ 2 * Real.exp (β * Real.cos t) := by ring
      _ ≤ 8 * Real.exp (β * (1 - Real.cos t) / 2) * Real.exp (β * Real.cos t) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 8 * Real.exp (β * (1 - Real.cos t) / 2 + β * Real.cos t) := by rw [Real.exp_add]; ring
      _ ≤ _ := by linarith [Real.exp_le_exp.mpr h2]
  have hc : Continuous fun t : ℝ => Real.exp (β * Real.cos t) := by fun_prop
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h1 : β ^ 2 * ∫ t in (-Real.pi)..Real.pi, (1 - Real.cos t) ^ 2 * Real.exp (β * Real.cos t) ≤
      8 * ∫ t in (-Real.pi)..Real.pi, Real.exp (β * Real.cos (t / 2)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hle ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) hp
  have h2 : ∫ t in (-Real.pi)..Real.pi, Real.exp (β * Real.cos (t / 2)) = 2 * ∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.exp (β * Real.cos t) := by
    have := intervalIntegral.integral_comp_div (a := -Real.pi) (b := Real.pi) (fun t => Real.exp (β * Real.cos t)) (two_ne_zero (α := ℝ))
    simpa using this
  have h3 : ∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.exp (β * Real.cos t) ≤ ∫ t in (-Real.pi)..Real.pi, Real.exp (β * Real.cos t) :=
    intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (Eventually.of_forall fun t => (Real.exp_pos _).le) (hc.intervalIntegrable _ _)
  rw [Z, integral_circle, integral_circle, mul_left_comm, mul_left_comm (16 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  have e1 : (∫ t in (-Real.pi)..Real.pi, (1 - ucos (t : T1)) ^ 2 * Real.exp (β * ucos (t : T1))) =
      ∫ t in (-Real.pi)..Real.pi, (1 - Real.cos t) ^ 2 * Real.exp (β * Real.cos t) := rfl
  have e2 : (∫ t in (-Real.pi)..Real.pi, Real.exp (β * ucos (t : T1))) = ∫ t in (-Real.pi)..Real.pi, Real.exp (β * Real.cos t) := rfl
  rw [e1, e2]
  linarith

variable {O : Type*} [MeasurableSpace O]

def energy (a b : O → T1) (β : ℝ) (x : O × T1) : ℝ := β * (ucos (a x.1 + x.2) + ucos (b x.1 - x.2))

/-- The Gibbs state of the outer links and the shared link. -/
def glued (ρ : Measure O) (a b : O → T1) (β : ℝ) : Measure (O × T1) := (ρ.prod haar).tilted (energy a b β)

/-- The twist current. -/
def current (a b : O → T1) (β : ℝ) (x : O × T1) : ℝ := β * (usin (a x.1 + x.2) + usin (b x.1 - x.2))

/-- The part of the current's variance removed by integrating the shared link. -/
def gluedDrop (ρ : Measure O) (a b : O → T1) (β : ℝ) : ℝ :=
  ∫ x, (Var[current a b β; glued ρ a b β | MeasurableSpace.comap Prod.fst inferInstance]) x ∂(glued ρ a b β)

variable {ρ : Measure O} [IsProbabilityMeasure ρ] {a b : O → T1}

section
variable (hab : MeasurePreserving (fun o => (a o, b o)) ρ (haar.prod haar))
include hab

lemma meas_a : Measurable a := measurable_fst.comp hab.measurable
lemma meas_b : Measurable b := measurable_snd.comp hab.measurable

/-- **Gluing.** The two plaquettes are independent and Haar distributed. -/
theorem glue_preserving : MeasurePreserving (fun x : O × T1 => (a x.1 + x.2, b x.1 - x.2)) (ρ.prod haar) (haar.prod haar) := by
  have h1 : MeasurePreserving (fun x : O × T1 => (x.2, x.1)) (ρ.prod haar) (haar.prod ρ) := Measure.measurePreserving_swap
  have h2 : MeasurePreserving (fun y : T1 × O => (y.1, (a y.2 + y.1, b y.2 - y.1))) (haar.prod ρ) (haar.prod (haar.prod haar)) := by
    refine (MeasurePreserving.id haar).skew_product (g := fun u o => (a o + u, b o - u)) ?_ (Eventually.of_forall fun u => ?_)
    · exact (((meas_a hab).comp measurable_snd).add measurable_fst).prodMk (((meas_b hab).comp measurable_snd).sub measurable_fst)
    · exact (((measurePreserving_add_right haar u).prod (measurePreserving_sub_right haar u)).comp hab).map_eq
  exact (measurePreserving_snd.comp h2).comp h1

lemma meas_current (β : ℝ) : Measurable (current a b β) :=
  (((continuous_usin.measurable.comp measurable_fst).add (continuous_usin.measurable.comp measurable_snd)).comp
    (glue_preserving hab).measurable).const_mul β

lemma integral_glue (F : T1 → T1 → ℝ) (hF : Continuous (Function.uncurry F)) :
    ∫ x : O × T1, F (a x.1 + x.2) (b x.1 - x.2) ∂(ρ.prod haar) = ∫ p, ∫ q, F p q ∂haar ∂haar := by
  have h := glue_preserving hab
  have hi : Integrable (Function.uncurry F) (haar.prod haar) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ x : O × T1, F (a x.1 + x.2) (b x.1 - x.2) ∂(ρ.prod haar)
      = ∫ y, Function.uncurry F y ∂(haar.prod haar) := by
        rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]; rfl
    _ = _ := integral_prod _ hi

omit hab [IsProbabilityMeasure ρ] [MeasurableSpace O] in
lemma weight_eq (β : ℝ) (x : O × T1) :
    Real.exp (energy a b β x) = Real.exp (β * ucos (a x.1 + x.2)) * Real.exp (β * ucos (b x.1 - x.2)) := by
  rw [energy, ← Real.exp_add]; ring_nf

lemma norm_eq (β : ℝ) : ∫ x, Real.exp (energy a b β x) ∂(ρ.prod haar) = Z β ^ 2 := by
  simp only [weight_eq β]
  rw [integral_glue hab (fun p q => Real.exp (β * ucos p) * Real.exp (β * ucos q))
    (((continuous_weight β).comp continuous_fst).mul ((continuous_weight β).comp continuous_snd))]
  simp only [integral_const_mul, integral_mul_const]
  rw [Z, sq]

lemma prob (β : ℝ) : IsProbabilityMeasure (glued ρ a b β) := by
  refine isProbabilityMeasure_tilted ?_
  by_contra hn
  have h := norm_eq hab β
  rw [integral_undef hn] at h
  exact (pow_pos (Z_pos β) 2).ne h

lemma mean_glue (β : ℝ) (F : T1 → T1 → ℝ) (hF : Continuous (Function.uncurry F)) :
    ∫ x, F (a x.1 + x.2) (b x.1 - x.2) ∂(glued ρ a b β) =
      (∫ p, (∫ q, F p q * Real.exp (β * ucos q) ∂haar) * Real.exp (β * ucos p) ∂haar) / Z β ^ 2 := by
  rw [glued, integral_tilted, norm_eq hab β]
  have e : ∀ x : O × T1, (Real.exp (energy a b β x) / Z β ^ 2) • F (a x.1 + x.2) (b x.1 - x.2) =
      (Z β ^ 2)⁻¹ * ((fun p q => F p q * Real.exp (β * ucos q) * Real.exp (β * ucos p)) (a x.1 + x.2) (b x.1 - x.2)) := fun x => by
    rw [weight_eq β, smul_eq_mul]; ring
  simp only [e]
  rw [integral_const_mul, integral_glue hab (fun p q => F p q * Real.exp (β * ucos q) * Real.exp (β * ucos p))
    ((hF.mul ((continuous_weight β).comp continuous_snd)).mul ((continuous_weight β).comp continuous_fst))]
  simp only [integral_mul_const]
  rw [div_eq_inv_mul]

omit hab [IsProbabilityMeasure ρ] [MeasurableSpace O] in
lemma abs_usin_le (t : T1) : |usin t| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_add_sq t, sq_nonneg (ucos t)]

lemma memLp_current (β : ℝ) : MemLp (current a b β) 2 (glued ρ a b β) := by
  have := prob hab β
  refine MemLp.of_bound (meas_current hab β).aestronglyMeasurable (|β| * 2) (Eventually.of_forall fun x => ?_)
  rw [current, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg β)
  linarith [abs_usin_le (a x.1 + x.2), abs_usin_le (b x.1 - x.2)]

/-- **For U(1) the drop of one gluing is at most `64/β`.** -/
theorem gluedDrop_le {β : ℝ} (hβ : 0 < β) : gluedDrop ρ a b β ≤ 64 / β := by
  have := prob hab β
  have hg0 : Measurable fun o => β * usin (a o + b o) :=
    (continuous_usin.measurable.comp ((meas_a hab).add (meas_b hab))).const_mul β
  have hgm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : O × T1 → O) inferInstance] fun x : O × T1 => β * usin (a x.1 + b x.1) :=
    (hg0.comp (comap_measurable (Prod.fst : O × T1 → O))).stronglyMeasurable
  have hg : MemLp (fun x : O × T1 => β * usin (a x.1 + b x.1)) 2 (glued ρ a b β) := by
    refine MemLp.of_bound (hg0.comp measurable_fst).aestronglyMeasurable |β| (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg β) (abs_usin_le _)
  have h := condVar_le_of_fit (μ := glued ρ a b β) (measurable_fst : Measurable (Prod.fst : O × T1 → O)).comap_le (memLp_current hab β) hg hgm
  refine h.trans ?_
  set S : ℝ := ∫ t, usin t ^ 2 * Real.exp (β * ucos t) ∂haar with hS
  set W : ℝ := ∫ t, (1 - ucos t) ^ 2 * Real.exp (β * ucos t) ∂haar with hW
  have e : ∀ x : O × T1, (current a b β x - β * usin (a x.1 + b x.1)) ^ 2 =
      (fun p q => (β * (usin p + usin q - usin (p + q))) ^ 2) (a x.1 + x.2) (b x.1 - x.2) := fun x => by
    have : a x.1 + b x.1 = (a x.1 + x.2) + (b x.1 - x.2) := by abel
    simp only [current, this]; ring
  have hs := continuous_usin
  have hc := continuous_ucos
  simp only [e]
  rw [mean_glue hab β (fun p q => (β * (usin p + usin q - usin (p + q))) ^ 2) (by simp only [Function.uncurry_def]; fun_prop)]
  have hi : ∀ p : T1, ∫ q, (β * (usin p + usin q - usin (p + q))) ^ 2 * Real.exp (β * ucos q) ∂haar ≤
      2 * β ^ 2 * W * usin p ^ 2 + 2 * β ^ 2 * S * (1 - ucos p) ^ 2 := fun p => by
    have i1 : Integrable (fun q => (2 * β ^ 2 * usin p ^ 2) * ((1 - ucos q) ^ 2 * Real.exp (β * ucos q))) haar :=
      (integrable_circle (by fun_prop)).const_mul _
    have i2 : Integrable (fun q => (2 * β ^ 2 * (1 - ucos p) ^ 2) * (usin q ^ 2 * Real.exp (β * ucos q))) haar :=
      (integrable_circle (by fun_prop)).const_mul _
    calc ∫ q, (β * (usin p + usin q - usin (p + q))) ^ 2 * Real.exp (β * ucos q) ∂haar
        ≤ ∫ q, ((2 * β ^ 2 * usin p ^ 2) * ((1 - ucos q) ^ 2 * Real.exp (β * ucos q)) +
            (2 * β ^ 2 * (1 - ucos p) ^ 2) * (usin q ^ 2 * Real.exp (β * ucos q))) ∂haar := by
          refine integral_mono (integrable_circle (by fun_prop)) (i1.add i2) fun q => ?_
          have hw := (Real.exp_pos (β * ucos q)).le
          simp only [usin_add]
          have key : (β * (usin p + usin q - (usin p * ucos q + ucos p * usin q))) ^ 2 ≤
              2 * β ^ 2 * usin p ^ 2 * (1 - ucos q) ^ 2 + 2 * β ^ 2 * (1 - ucos p) ^ 2 * usin q ^ 2 := by
            nlinarith [sq_nonneg (β * (usin p * (1 - ucos q) - usin q * (1 - ucos p)))]
          nlinarith [mul_le_mul_of_nonneg_right key hw]
      _ = _ := by rw [integral_add i1 i2, integral_const_mul, integral_const_mul, ← hS, ← hW]; ring
  have j1 : Integrable (fun p => (2 * β ^ 2 * W) * (usin p ^ 2 * Real.exp (β * ucos p))) haar := (integrable_circle (by fun_prop)).const_mul _
  have j2 : Integrable (fun p => (2 * β ^ 2 * S) * ((1 - ucos p) ^ 2 * Real.exp (β * ucos p))) haar :=
    (integrable_circle (by fun_prop)).const_mul _
  have hZ := Z_pos β
  have hS1 : β * S ≤ Z β := sin_sq_le β
  have hW1 : β ^ 2 * W ≤ 16 * Z β := one_sub_cos_sq_le hβ
  have hS0 : 0 ≤ S := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hW0 : 0 ≤ W := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hout : ∫ p, (∫ q, (β * (usin p + usin q - usin (p + q))) ^ 2 * Real.exp (β * ucos q) ∂haar) * Real.exp (β * ucos p) ∂haar ≤
      4 * β ^ 2 * S * W := by
    calc _ ≤ ∫ p, ((2 * β ^ 2 * W) * (usin p ^ 2 * Real.exp (β * ucos p)) + (2 * β ^ 2 * S) * ((1 - ucos p) ^ 2 * Real.exp (β * ucos p))) ∂haar := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) (j1.add j2) (Eventually.of_forall fun p => ?_)
          · exact mul_nonneg (integral_nonneg fun q => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
          · have := mul_le_mul_of_nonneg_right (hi p) (Real.exp_pos (β * ucos p)).le
            simp only
            linarith
      _ = _ := by rw [integral_add j1 j2, integral_const_mul, integral_const_mul, ← hS, ← hW]; ring
  rw [div_le_div_iff₀ (pow_pos hZ 2) hβ]
  have h1 : (β * S) * (β ^ 2 * W) ≤ Z β * (16 * Z β) := mul_le_mul hS1 hW1 (mul_nonneg (sq_nonneg β) hW0) hZ.le
  nlinarith [mul_le_mul_of_nonneg_right hout hβ.le]

/-- **For U(1) the drop of one gluing tends to `0`.** -/
theorem tendsto_gluedDrop : Tendsto (fun β => gluedDrop ρ a b β) atTop (𝓝 0) := by
  have h64 : Tendsto (fun β : ℝ => 64 / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h64
    (Eventually.of_forall fun β => condVar_integral_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ using gluedDrop_le hab hβ

end

end RH.SharedLink.U1

end
