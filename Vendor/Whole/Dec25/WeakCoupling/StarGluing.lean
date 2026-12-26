import Vendor.Whole.Dec25.WeakCoupling.StarMoments
import Vendor.Whole.Dec25.WeakCoupling.RowDoubling

/-!
# Any number of plaquettes glued on one link, for SU(2): the drop from below

In `d` dimensions `2 (d - 1)` plaquettes meet at a link: two in a sheet, four in three dimensions, six in four. Here `k` plaquettes `P_j = A_j u` meet at the
link `u`, with Wilson's weight, and a twist puts `t_j` on plaquette `j`. A plaquette that runs through `u` backwards is read backwards, which changes the sign
of its `t_j`: a uniform twist in one plane is `t = (1, -1, 0, …, 0)`. `starDrop` is the part of the variance of the twist current removed by integrating `u`.

* `star_glue`, `star_preserving`: with Haar outer links the plaquettes on a link are independent, however many there are.
* **`trial_center`**: with `S = ∑ P_j` and `B = ∑ t_j P_j`, the component along the axis of `S × B + (2/β) B` averages to zero over `u`, whatever the outer
  links are.
* **`starDrop_ge`**: for `β > 0` the drop is at least `2 |t|² m / (k m + 2/β)`, `m = meanPlaq β`.

The limit as `β → ∞` is in `StarLimit`; U(1) is in `StarGluingU1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.Compactified (halfReTr)

/-! ### The test function averages to zero over the shared link -/

lemma I_c1 (β : ℝ) : I β C1 = 0 := I_odd β fun U => c1_inv U
lemma I_c2 (β : ℝ) : I β C2 = 0 := I_odd β fun U => c2_inv U
lemma I_c3 (β : ℝ) : I β C3 = 0 := I_odd β fun U => c3_inv U
lemma I_02 (β : ℝ) : I β (C0 * C2) = 0 := I_odd β fun U => by
  simp only [ContinuousMap.mul_apply, C0_apply, C2_apply, c0_inv, c2_inv]; ring
lemma I_03 (β : ℝ) : I β (C0 * C3) = 0 := I_odd β fun U => by
  simp only [ContinuousMap.mul_apply, C0_apply, C3_apply, c0_inv, c3_inv]; ring

/-- Every quaternion is a multiple of a unit one. -/
lemma exists_polar (x0 x1 x2 x3 : ℝ) : ∃ (r : ℝ) (g : SUN 2), x0 = r * c0 g ∧ x1 = r * c1 g ∧ x2 = r * c2 g ∧ x3 = r * c3 g := by
  set s : ℝ := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  rcases hs0.eq_or_lt with h | h
  · have h' : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 0 := by rw [← hs]; exact h.symm
    refine ⟨0, 1, ?_, ?_, ?_, ?_⟩ <;> rw [zero_mul] <;>
      nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
  · have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr h
    have hq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
    refine ⟨Real.sqrt s, su2 (x0 / Real.sqrt s) (x1 / Real.sqrt s) (x2 / Real.sqrt s) (x3 / Real.sqrt s) ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, div_pow, div_pow, hq2, ← add_div, ← add_div, ← add_div, ← hs, div_self h.ne']
    all_goals simp only [c0_su2, c1_su2, c2_su2, c3_su2]; field_simp

/-- The test function: the cross product of the sum of the plaquettes with their twisted sum, along the axis, and a multiple of the current. -/
def trial {k : ℕ} (β : ℝ) (t : Fin k → ℝ) (P : Fin k → SUN 2) : ℝ := cross c2 c3 (fun _ => 1) t P + (2 / β) * lf c1 t P

lemma continuous_trial {k : ℕ} (β : ℝ) (t : Fin k → ℝ) : Continuous (trial β t) :=
  (continuous_cross continuous_c2 continuous_c3 _ t).add (continuous_const.mul (continuous_lf continuous_c1 t))

/-- **Whatever the other links are, the test function averages to zero over the shared link.** -/
theorem trial_center {k : ℕ} {β : ℝ} (hβ : β ≠ 0) (t : Fin k → ℝ) (A : Fin k → SUN 2) :
    ∫ u, trial β t (fun j => A j * u) * Real.exp (∑ j, β * halfReTr (A j * u)) ∂(sunHaar 2) = 0 := by
  obtain ⟨r, g, h0, h1, h2, h3⟩ := exists_polar (∑ j, c0 (A j)) (∑ j, c1 (A j)) (∑ j, c2 (A j)) (∑ j, c3 (A j))
  have s0 : ∀ v, ∑ j, c0 (A j * (g⁻¹ * v)) = r * c0 v := fun v => by
    have e : c0 v = c0 (g * (g⁻¹ * v)) := by rw [mul_inv_cancel_left]
    rw [e, c0_mul g]; simp only [c0_mul (A _), sum_sub_distrib, ← sum_mul, h0, h1, h2, h3]; ring
  have s2 : ∀ v, ∑ j, c2 (A j * (g⁻¹ * v)) = r * c2 v := fun v => by
    have e : c2 v = c2 (g * (g⁻¹ * v)) := by rw [mul_inv_cancel_left]
    rw [e, c2_mul g]; simp only [c2_mul (A _), sum_sub_distrib, sum_add_distrib, ← sum_mul, h0, h1, h2, h3]; ring
  have s3 : ∀ v, ∑ j, c3 (A j * (g⁻¹ * v)) = r * c3 v := fun v => by
    have e : c3 v = c3 (g * (g⁻¹ * v)) := by rw [mul_inv_cancel_left]
    rw [e, c3_mul g]; simp only [c3_mul (A _), sum_sub_distrib, sum_add_distrib, ← sum_mul, h0, h1, h2, h3]; ring
  set n0 := ∑ j, t j * c0 (A j * g⁻¹) with hn0
  set n1 := ∑ j, t j * c1 (A j * g⁻¹) with hn1
  set n2 := ∑ j, t j * c2 (A j * g⁻¹) with hn2
  set n3 := ∑ j, t j * c3 (A j * g⁻¹) with hn3
  have b1 : ∀ v, ∑ j, t j * c1 (A j * (g⁻¹ * v)) = n0 * c1 v + n1 * c0 v - n2 * c3 v + n3 * c2 v := fun v => by
    rw [hn0, hn1, hn2, hn3, sum_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← mul_assoc, c1_mul]; ring
  have b2 : ∀ v, ∑ j, t j * c2 (A j * (g⁻¹ * v)) = n2 * c0 v - n3 * c1 v + n0 * c2 v + n1 * c3 v := fun v => by
    rw [hn0, hn1, hn2, hn3, sum_mul, sum_mul, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← mul_assoc, c2_mul]; ring
  have b3 : ∀ v, ∑ j, t j * c3 (A j * (g⁻¹ * v)) = n2 * c1 v + n3 * c0 v + n0 * c3 v - n1 * c2 v := fun v => by
    rw [hn0, hn1, hn2, hn3, sum_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [← mul_assoc, c3_mul]; ring
  rw [← integral_mul_left_eq_self (fun u => trial β t (fun j => A j * u) * Real.exp (∑ j, β * halfReTr (A j * u))) g⁻¹]
  have hI : ∫ v, trial β t (fun j => A j * (g⁻¹ * v)) * Real.exp (∑ j, β * halfReTr (A j * (g⁻¹ * v))) ∂(sunHaar 2) =
      I (β * r) (((-(r * n1)) • (C2 * C2) + (-(r * n1)) • (C3 * C3)) + (r * n2) • (C1 * C2) + (r * n3) • (C1 * C3) + (r * n3) • (C0 * C2) +
        (-(r * n2)) • (C0 * C3) + (2 / β * n1) • C0 + (2 / β * n0) • C1 + (2 / β * n3) • C2 + (-(2 / β * n2)) • C3) := by
    rw [I_apply]
    congr 1; ext v
    have hw : Real.exp (∑ j, β * halfReTr (A j * (g⁻¹ * v))) = plaqWeight (β * r) v := by
      rw [plaqWeight, ← mul_sum, halfReTr_eq v]
      simp only [halfReTr_eq]
      rw [s0]; ring_nf
    rw [hw]
    congr 1
    simp only [trial, cross, lf, one_mul, s2, s3, b1, b2, b3, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul,
      C0_apply, C1_apply, C2_apply, C3_apply]
    ring
  rw [hI]
  simp only [map_add, map_smul, smul_eq_mul, I_22, I_33, I_12, I_13, I_02, I_03, I_c1, I_c2, I_c3]
  rw [show I (β * r) C0 = K (β * r) from rfl, ← beta_N]
  field_simp
  ring

/-! ### The star of a link -/

section Star

variable {O : Type*} [MeasurableSpace O] {k : ℕ}

/-- The plaquettes on the link `u`: `A j` is the product of the other links of plaquette `j`, all read so that `u` comes last. -/
def star (A : O → Fin k → SUN 2) (x : O × SUN 2) : Fin k → SUN 2 := fun j => A x.1 j * x.2

/-- The Gibbs state of the outer links and the shared link. -/
def starLaw (ρ : Measure O) (A : O → Fin k → SUN 2) (β : ℝ) : Measure (O × SUN 2) :=
  (ρ.prod (sunHaar 2)).tilted fun x => ∑ j, β * halfReTr (star A x j)

/-- The current of a twist that puts `t j` on plaquette `j`. -/
def starCurrent (A : O → Fin k → SUN 2) (β : ℝ) (t : Fin k → ℝ) (x : O × SUN 2) : ℝ := β * lf tw t (star A x)

/-- The part of the current's variance removed by integrating the shared link. -/
def starDrop (ρ : Measure O) (A : O → Fin k → SUN 2) (β : ℝ) (t : Fin k → ℝ) : ℝ :=
  ∫ x, (Var[starCurrent A β t; starLaw ρ A β | MeasurableSpace.comap Prod.fst inferInstance]) x ∂(starLaw ρ A β)

variable {ρ : Measure O} [IsProbabilityMeasure ρ] {A : O → Fin k → SUN 2}
variable (hA : MeasurePreserving A ρ (Measure.pi fun _ : Fin k => sunHaar 2))
include hA

/-- **Gluing.** With Haar outer links, the plaquettes on a link are independent and Haar distributed, however many there are. -/
theorem star_glue : MeasurePreserving (star A) (ρ.prod (sunHaar 2)) (Measure.pi fun _ : Fin k => sunHaar 2) := by
  have hm : Measurable (Function.uncurry fun (u : SUN 2) (o : O) => fun j : Fin k => A o j * u) := by
    refine measurable_pi_lambda _ fun j => ?_
    exact ((measurable_pi_apply j).comp (hA.measurable.comp measurable_snd)).mul measurable_fst
  have h2 := (MeasurePreserving.id (sunHaar 2)).skew_product (μc := ρ) (μd := Measure.pi fun _ : Fin k => sunHaar 2) hm
    (Eventually.of_forall fun u => ((measurePreserving_pi (fun _ : Fin k => sunHaar 2) (fun _ => sunHaar 2) fun _ =>
      measurePreserving_mul_right (sunHaar 2) u).comp hA).map_eq)
  exact (measurePreserving_snd.comp h2).comp Measure.measurePreserving_swap

/-- With Wilson's weight they are independent with one plaquette's law each. -/
theorem star_preserving (β : ℝ) : MeasurePreserving (star A) (starLaw ρ A β) (Measure.pi fun _ : Fin k => plaqLaw β) := by
  have hE : Measurable fun P : Fin k → SUN 2 => ∑ j, β * halfReTr (P j) :=
    Finset.measurable_sum _ fun j _ => (continuous_halfReTr.measurable.comp (measurable_pi_apply j)).const_mul β
  have h := tilted_map (star_glue hA) hE
  rw [pi_tilted (sunHaar 2) (f := fun U => β * halfReTr U) (integrable_sunHaar (continuous_plaqWeight β)) k] at h
  exact h

lemma star_prob (β : ℝ) : IsProbabilityMeasure (starLaw ρ A β) := by
  have := plaq_prob β
  have h := (star_preserving hA β).measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  exact ⟨by simpa using h⟩

lemma star_mean (β : ℝ) {F : (Fin k → SUN 2) → ℝ} (hF : Continuous F) :
    ∫ x, F (star A x) ∂(starLaw ρ A β) = ∫ P, F P ∂(Measure.pi fun _ : Fin k => plaqLaw β) := by
  have h := star_preserving hA β
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

lemma star_memLp (β : ℝ) {F : (Fin k → SUN 2) → ℝ} (hF : Continuous F) : MemLp (fun x => F (star A x)) 2 (starLaw ρ A β) := by
  have := star_prob hA β
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound (hF.measurable.comp (star_glue hA).measurable).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _ (Set.mem_univ _))

lemma current_memLp (β : ℝ) (t : Fin k → ℝ) : MemLp (starCurrent A β t) 2 (starLaw ρ A β) :=
  star_memLp hA β (F := fun P => β * lf tw t P) (continuous_const.mul (continuous_lf continuous_c1 t))

/-- The test function averages to zero with the outer links held. -/
lemma star_trial_zero {β : ℝ} (hβ : β ≠ 0) (t : Fin k → ℝ) :
    (starLaw ρ A β)[fun x => trial β t (star A x) | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[starLaw ρ A β] 0 := by
  have := star_prob hA β
  have hle : MeasurableSpace.comap (Prod.fst : O × SUN 2 → O) inferInstance ≤ (inferInstance : MeasurableSpace (O × SUN 2)) := measurable_fst.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle ((star_memLp hA β (continuous_trial β t)).integrable one_le_two)
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero).symm
  obtain ⟨T, hT, rfl⟩ := hs
  simp only [integral_zero]
  set Z := ∫ x, Real.exp (∑ j, β * halfReTr (star A x j)) ∂(ρ.prod (sunHaar 2)) with hZ
  have hset : (Prod.fst : O × SUN 2 → O) ⁻¹' T = T ×ˢ Set.univ := by ext x; simp
  have hc : Continuous fun P : Fin k → SUN 2 => Real.exp (∑ j, β * halfReTr (P j)) / Z * trial β t P := by
    refine ((Real.continuous_exp.comp ?_).div_const Z).mul (continuous_trial β t)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_halfReTr.comp (continuous_apply j))
  have hint : Integrable (fun x : O × SUN 2 => Real.exp (∑ j, β * halfReTr (star A x j)) / Z * trial β t (star A x)) (ρ.prod (sunHaar 2)) :=
    ((star_glue hA).integrable_comp hc.aestronglyMeasurable).mpr (pi_integrable hc)
  rw [starLaw, setIntegral_tilted, hset]
  simp only [smul_eq_mul, ← hZ]
  rw [setIntegral_prod _ hint.integrableOn]
  symm
  refine (setIntegral_congr_fun hT fun o _ => ?_).trans (integral_zero _ _)
  have h := trial_center hβ t (A o)
  calc _ = ∫ u, Z⁻¹ * (trial β t (fun j => A o j * u) * Real.exp (∑ j, β * halfReTr (A o j * u))) ∂(sunHaar 2) := by
        rw [Measure.restrict_univ]; congr 1; ext u
        rw [show star A (o, u) = fun j => A o j * u from rfl]; ring
    _ = _ := by rw [integral_const_mul, h, mul_zero]

omit hA in
/-- A function that reversing every plaquette turns into its negative has mean zero. -/
lemma pi_odd (β : ℝ) {F : (Fin k → SUN 2) → ℝ} (hF : Continuous F) (h : ∀ P, F (fun j => (P j)⁻¹) = -F P) :
    ∫ P, F P ∂(Measure.pi fun _ : Fin k => plaqLaw β) = 0 := by
  have := plaq_prob β
  have hi : MeasurePreserving (fun U : SUN 2 => U⁻¹) (plaqLaw β) (plaqLaw β) :=
    tilted_preserving (Measure.measurePreserving_inv (sunHaar 2)) (continuous_halfReTr.measurable.const_mul β) (fun U => by rw [halfReTr_inv])
  have hp := measurePreserving_pi (fun _ : Fin k => plaqLaw β) (fun _ => plaqLaw β) fun _ => hi
  have e : ∫ P, F P ∂(Measure.pi fun _ : Fin k => plaqLaw β) = -∫ P, F P ∂(Measure.pi fun _ : Fin k => plaqLaw β) := by
    conv_lhs => rw [← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, ← integral_neg]
    congr 1; ext P; exact h P
  linarith

omit hA in
lemma lf_inv (f : SUN 2 → ℝ) (h : ∀ U, f U⁻¹ = -f U) (t : Fin k → ℝ) (P : Fin k → SUN 2) : lf f t (fun j => (P j)⁻¹) = -lf f t P := by
  simp only [lf, h, mul_neg, sum_neg_distrib]

/-- The second moment of one coordinate of a plaquette is `m/β`. -/
lemma plaq_sq {β : ℝ} (hβ : β ≠ 0) : ∫ U, c1 U * c1 U ∂(plaqLaw β) = meanPlaq β / β := by
  have h : ∫ U, (C1 * C1) U ∂(plaqLaw β) = N β / Zβ β := plaq_mean β (C1 * C1)
  rw [show (fun U => c1 U * c1 U) = fun U => (C1 * C1) U from rfl, h, meanPlaq, ← beta_N]
  field_simp

/-- **`k` plaquettes on one link: the drop is at least `2|t|² m / (k m + 2/β)`.** -/
theorem starDrop_ge {β : ℝ} (hβ : 0 < β) (t : Fin k → ℝ) :
    2 * (∑ j, t j ^ 2) * meanPlaq β / (k * meanPlaq β + 2 / β) ≤ starDrop ρ A β t := by
  have := plaq_prob β
  have := star_prob hA β
  have hle : MeasurableSpace.comap (Prod.fst : O × SUN 2 → O) inferInstance ≤ (inferInstance : MeasurableSpace (O × SUN 2)) := measurable_fst.comap_le
  set T := ∑ j, t j ^ 2 with hT
  set q := ∫ U, c1 U * c1 U ∂(plaqLaw β) with hq
  have hqm : q = meanPlaq β / β := plaq_sq hA hβ.ne'
  have hm0 := meanPlaq_nonneg hβ.le
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ starDrop ρ A β t := condVar_integral_nonneg _
  have m1 : ∫ U, c1 U ∂(plaqLaw β) = 0 := (plaq_mean β C1).trans (by rw [I_c1, zero_div])
  have m2 : ∫ U, c2 U ∂(plaqLaw β) = 0 := (plaq_mean β C2).trans (by rw [I_c2, zero_div])
  have m3 : ∫ U, c3 U ∂(plaqLaw β) = 0 := (plaq_mean β C3).trans (by rw [I_c3, zero_div])
  have m23 : ∫ U, c2 U * c3 U ∂(plaqLaw β) = 0 := (plaq_mean β (C2 * C3)).trans (by rw [I_23, zero_div])
  have q1 : q = N β / Zβ β := plaq_mean β (C1 * C1)
  have q2 : ∫ U, c2 U * c2 U ∂(plaqLaw β) = q := (plaq_mean β (C2 * C2)).trans (by rw [I_22, q1])
  have q3 : ∫ U, c3 U * c3 U ∂(plaqLaw β) = q := (plaq_mean β (C3 * C3)).trans (by rw [I_33, q1])
  have cc := continuous_cross continuous_c2 continuous_c3 (fun _ : Fin k => (1 : ℝ)) t
  have cl := continuous_lf continuous_c1 t
  have odd1 : ∫ P, lf c1 t P * cross c2 c3 (fun _ => 1) t P ∂(Measure.pi fun _ : Fin k => plaqLaw β) = 0 :=
    pi_odd β (F := fun P => lf c1 t P * cross c2 c3 (fun _ => 1) t P) (cl.mul cc) fun P => by
      simp only [cross, lf_inv c1 c1_inv, lf_inv c2 c2_inv, lf_inv c3 c3_inv]; ring
  have sqL : ∫ P, lf c1 t P * lf c1 t P ∂(Measure.pi fun _ : Fin k => plaqLaw β) = T * q := by
    rw [mean_lf_mul continuous_c1 continuous_c1 m1 m1]
    congr 1; exact sum_congr rfl fun j _ => (sq (t j)).symm
  have sqC := mean_cross (ν := plaqLaw β) continuous_c2 continuous_c3 m2 m3 m23 k (fun _ => 1) t
  rw [q2, q3] at sqC
  have e1 : ∫ x, starCurrent A β t x * trial β t (star A x) ∂(starLaw ρ A β) = 2 * (T * q) := by
    rw [show (fun x => starCurrent A β t x * trial β t (star A x)) = fun x => (fun P => (β * lf c1 t P) * trial β t P) (star A x) from rfl,
      star_mean hA β (F := fun P => (β * lf c1 t P) * trial β t P) ((continuous_const.mul cl).mul (continuous_trial β t))]
    have i1 := (pi_integrable (ν := plaqLaw β) (cl.mul cc)).const_mul β
    have i2 := (pi_integrable (ν := plaqLaw β) (cl.mul cl)).const_mul 2
    calc _ = ∫ P, (β * (lf c1 t P * cross c2 c3 (fun _ => 1) t P) + 2 * (lf c1 t P * lf c1 t P)) ∂(Measure.pi fun _ : Fin k => plaqLaw β) := by
          congr 1; ext P; rw [trial]; field_simp
      _ = _ := by
          have h := integral_add i1 i2
          simp only [Pi.mul_apply] at h
          rw [h, integral_const_mul, integral_const_mul, odd1, sqL]; ring
  have e2 : ∫ x, trial β t (star A x) ^ 2 ∂(starLaw ρ A β) ≤ 2 * q * T * (k * q + 2 / β ^ 2) := by
    rw [star_mean hA β (F := fun P => trial β t P ^ 2) ((continuous_trial β t).pow 2)]
    have i1 := pi_integrable (ν := plaqLaw β) (cc.pow 2)
    have i2 := (pi_integrable (ν := plaqLaw β) (cl.mul cc)).const_mul (4 / β)
    have i3 := (pi_integrable (ν := plaqLaw β) (cl.mul cl)).const_mul (4 / β ^ 2)
    calc _ = ∫ P, ((cross c2 c3 (fun _ => 1) t P ^ 2 + 4 / β * (lf c1 t P * cross c2 c3 (fun _ => 1) t P)) + 4 / β ^ 2 * (lf c1 t P * lf c1 t P))
            ∂(Measure.pi fun _ : Fin k => plaqLaw β) := by
          congr 1; ext P; rw [trial]; field_simp; ring
      _ = 2 * q * q * ((∑ _j : Fin k, (1 : ℝ) ^ 2) * T - (∑ j, 1 * t j) ^ 2) + 4 / β ^ 2 * (T * q) := by
          have h12 := i1.add i2
          have h := integral_add h12 i3
          have h' := integral_add i1 i2
          simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at h h'
          rw [h, h', integral_const_mul, integral_const_mul, odd1, sqL, sqC]; ring
      _ ≤ _ := by
          simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul]
          have hs := mul_nonneg (mul_self_nonneg q) (sq_nonneg (∑ j, t j))
          have : 4 / β ^ 2 * (T * q) = 2 * q * T * (2 / β ^ 2) := by ring
          rw [this]; nlinarith
  have hYm : AEStronglyMeasurable[(inferInstance : MeasurableSpace (O × SUN 2))] (fun x => trial β t (star A x)) (starLaw ρ A β) :=
    (star_memLp hA β (continuous_trial β t)).aestronglyMeasurable
  have h := trial_le hle le_rfl (current_memLp hA β t) (star_memLp hA β (continuous_trial β t)) hYm (star_trial_zero hA hβ.ne' t)
  have hself : (starLaw ρ A β)[starCurrent A β t | (inferInstance : MeasurableSpace (O × SUN 2))] = starCurrent A β t := by
    have hms : Measurable (starCurrent A β t) :=
      (continuous_const.mul (continuous_lf continuous_c1 t) : Continuous fun P => β * lf tw t P).measurable.comp (star_glue hA).measurable
    exact condExp_of_stronglyMeasurable le_rfl hms.stronglyMeasurable ((current_memLp hA β t).integrable one_le_two)
  rw [hself, e1] at h
  have h' : (2 * (T * q)) ^ 2 ≤ starDrop ρ A β t * (2 * q * T * (k * q + 2 / β ^ 2)) := h.trans (mul_le_mul_of_nonneg_left e2 hD0)
  have hden : 0 < k * meanPlaq β + 2 / β := by positivity
  rw [div_le_iff₀ hden]
  have hq0 : 0 ≤ q := by rw [hqm]; positivity
  rcases (mul_nonneg hq0 hT0).eq_or_lt with h0 | h0
  · have : T * meanPlaq β = 0 := by
      have e : q * T * β = T * meanPlaq β := by rw [hqm]; field_simp
      rw [← e, ← h0, zero_mul]
    calc 2 * T * meanPlaq β = 0 := by rw [mul_assoc, this, mul_zero]
      _ ≤ _ := mul_nonneg hD0 hden.le
  · have h3 : (2 * (q * T)) * (2 * (q * T)) ≤ (2 * (q * T)) * (starDrop ρ A β t * (k * q + 2 / β ^ 2)) := by nlinarith
    have h4 : 2 * (q * T) ≤ starDrop ρ A β t * (k * q + 2 / β ^ 2) := le_of_mul_le_mul_left h3 (by linarith)
    have e5 : 2 * T * meanPlaq β = β * (2 * (q * T)) := by rw [hqm]; field_simp
    have e6 : starDrop ρ A β t * (k * meanPlaq β + 2 / β) = β * (starDrop ρ A β t * (k * q + 2 / β ^ 2)) := by rw [hqm]; field_simp
    rw [e5, e6]
    exact mul_le_mul_of_nonneg_left h4 hβ.le

end Star

end RH.SharedLink

end
