import Vendor.Whole.Dec25.WeakCoupling.SharedLink

/-!
# Two plaquettes glued along a link: what integrating the shared link removes from the twist cost, for SU(2)

The plaquettes are `P = A u` and `Q = u⁻¹ B`. `u` is the shared link, `A` and `B` are the products of the other links, and `P Q = A B` is the larger
plaquette, which does not contain `u`. The weight is Wilson's, `e^{β (½tr P + ½tr Q)}`. The current of the twist along a fixed axis is
`X = β (tw P + tw Q)`, with `tw` the component of the quaternion along that axis. `gluedDrop` is the mean variance of `X` with the outer links held: the
drop of `RH.ScaleSplit` for this one gluing.

* The move used is `u ↦ B u⁻¹ A⁻¹`, of the shared link alone. It sends `(P, Q)` to `(P Q P⁻¹, P)`, so the current does not feel it when `P` and `Q` commute.
* **`two_mul_sq_le_gluedDrop`**, **`gluedDrop_le`**: for `β > 0`, `2 m² ≤ drop ≤ 6 m - 4 m²`, with `m = meanPlaq β` the mean of `½tr` over one plaquette.
* **`tendsto_gluedDrop`**: the drop tends to `2` as `β → ∞`. `half_le_gluedDrop`: it is at least `1/2` for `β ≥ 3`.
* `glued_cost_le`: the cost of the twist is at most its starting value minus `2 m²`.
* `sixLinks`: the outer links may be six, three on each plaquette.

One gluing of two plaquettes, no more: nothing here is about a four-dimensional block, where a link lies in six plaquettes. For U(1) the same drop tends to
zero (`TwoPlaquettesU1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology
open YMCentre.Compactified (halfReTr)

variable {O : Type*} [MeasurableSpace O]

/-- The energy of the two glued plaquettes, with the sign of the exponent. -/
def energy (a b : O → SUN 2) (β : ℝ) (x : O × SUN 2) : ℝ := β * (halfReTr (a x.1 * x.2) + halfReTr (x.2⁻¹ * b x.1))

/-- The Gibbs state of the outer links and the shared link. -/
def glued (ρ : Measure O) (a b : O → SUN 2) (β : ℝ) : Measure (O × SUN 2) := (ρ.prod (sunHaar 2)).tilted (energy a b β)

/-- The twist current. -/
def current (a b : O → SUN 2) (β : ℝ) (x : O × SUN 2) : ℝ := β * (tw (a x.1 * x.2) + tw (x.2⁻¹ * b x.1))

/-- The part of the current's variance removed by integrating the shared link. -/
def gluedDrop (ρ : Measure O) (a b : O → SUN 2) (β : ℝ) : ℝ :=
  ∫ x, (Var[current a b β; glued ρ a b β | MeasurableSpace.comap Prod.fst inferInstance]) x ∂(glued ρ a b β)

/-- The move of the shared link that keeps the outer links and the weight. -/
def swap (a b : O → SUN 2) (x : O × SUN 2) : O × SUN 2 := (x.1, b x.1 * x.2⁻¹ * (a x.1)⁻¹)

lemma swap_P (a b : O → SUN 2) (x : O × SUN 2) :
    a (swap a b x).1 * (swap a b x).2 = (a x.1 * x.2) * (x.2⁻¹ * b x.1) * (a x.1 * x.2)⁻¹ := by
  simp only [swap]; group

lemma swap_Q (a b : O → SUN 2) (x : O × SUN 2) : (swap a b x).2⁻¹ * b (swap a b x).1 = a x.1 * x.2 := by
  simp only [swap]; group

lemma energy_swap (a b : O → SUN 2) (β : ℝ) (x : O × SUN 2) : energy a b β (swap a b x) = energy a b β x := by
  rw [energy, swap_P, swap_Q, halfReTr_conj, energy]; ring

variable {ρ : Measure O} [IsProbabilityMeasure ρ] {a b : O → SUN 2}

section
variable (hab : MeasurePreserving (fun o => (a o, b o)) ρ ((sunHaar 2).prod (sunHaar 2)))
include hab

lemma meas_a : Measurable a := measurable_fst.comp hab.measurable
lemma meas_b : Measurable b := measurable_snd.comp hab.measurable

/-- **Gluing.** With the outer links Haar distributed, the two plaquettes are independent and Haar distributed. -/
theorem glue_preserving : MeasurePreserving (fun x : O × SUN 2 => (a x.1 * x.2, x.2⁻¹ * b x.1)) (ρ.prod (sunHaar 2))
    ((sunHaar 2).prod (sunHaar 2)) := by
  have h1 : MeasurePreserving (fun x : O × SUN 2 => (x.2, x.1)) (ρ.prod (sunHaar 2)) ((sunHaar 2).prod ρ) := Measure.measurePreserving_swap
  have h2 : MeasurePreserving (fun y : SUN 2 × O => (y.1, (a y.2 * y.1, y.1⁻¹ * b y.2))) ((sunHaar 2).prod ρ)
      ((sunHaar 2).prod ((sunHaar 2).prod (sunHaar 2))) := by
    refine (MeasurePreserving.id (sunHaar 2)).skew_product (g := fun u o => (a o * u, u⁻¹ * b o)) ?_ (Eventually.of_forall fun u => ?_)
    · exact (((meas_a hab).comp measurable_snd).mul measurable_fst).prodMk (measurable_fst.inv.mul ((meas_b hab).comp measurable_snd))
    · exact (((measurePreserving_mul_right (sunHaar 2) u).prod (measurePreserving_mul_left (sunHaar 2) u⁻¹)).comp hab).map_eq
  exact (measurePreserving_snd.comp h2).comp h1

theorem swap_preserving : MeasurePreserving (swap a b) (ρ.prod (sunHaar 2)) (ρ.prod (sunHaar 2)) := by
  refine (MeasurePreserving.id ρ).skew_product (g := fun o u => b o * u⁻¹ * (a o)⁻¹) ?_ (Eventually.of_forall fun o => ?_)
  · exact (((meas_b hab).comp measurable_fst).mul measurable_snd.inv).mul ((meas_a hab).comp measurable_fst).inv
  · exact (((measurePreserving_mul_right (sunHaar 2) (a o)⁻¹).comp (measurePreserving_mul_left (sunHaar 2) (b o))).comp
      (Measure.measurePreserving_inv (sunHaar 2))).map_eq

lemma meas_energy (β : ℝ) : Measurable (energy a b β) :=
  (((continuous_halfReTr.measurable.comp measurable_fst).add (continuous_halfReTr.measurable.comp measurable_snd)).comp
    (glue_preserving hab).measurable).const_mul β

lemma meas_current (β : ℝ) : Measurable (current a b β) :=
  (((continuous_c1.measurable.comp measurable_fst).add (continuous_c1.measurable.comp measurable_snd)).comp
    (glue_preserving hab).measurable).const_mul β

/-- An integral over the outer links and the shared link is a double integral over the two plaquettes. -/
lemma integral_glue (F : SUN 2 → SUN 2 → ℝ) (hF : Continuous (Function.uncurry F)) :
    ∫ x : O × SUN 2, F (a x.1 * x.2) (x.2⁻¹ * b x.1) ∂(ρ.prod (sunHaar 2)) = ∫ P, ∫ Q, F P Q ∂(sunHaar 2) ∂(sunHaar 2) := by
  have h := glue_preserving hab
  have hi : Integrable (Function.uncurry F) ((sunHaar 2).prod (sunHaar 2)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ x : O × SUN 2, F (a x.1 * x.2) (x.2⁻¹ * b x.1) ∂(ρ.prod (sunHaar 2))
      = ∫ y, Function.uncurry F y ∂((sunHaar 2).prod (sunHaar 2)) := by
        rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]; rfl
    _ = _ := integral_prod _ hi

lemma weight_eq (β : ℝ) (x : O × SUN 2) :
    Real.exp (energy a b β x) = plaqWeight β (a x.1 * x.2) * plaqWeight β (x.2⁻¹ * b x.1) := by
  rw [energy, plaqWeight, plaqWeight, ← Real.exp_add]; ring_nf

lemma norm_eq (β : ℝ) : ∫ x, Real.exp (energy a b β x) ∂(ρ.prod (sunHaar 2)) = Zβ β ^ 2 := by
  simp only [weight_eq hab β]
  rw [integral_glue hab (fun P Q => plaqWeight β P * plaqWeight β Q)
    (((continuous_plaqWeight β).comp continuous_fst).mul ((continuous_plaqWeight β).comp continuous_snd))]
  simp only [integral_const_mul, integral_mul_const]
  rw [Zβ, sq]

lemma prob (β : ℝ) : IsProbabilityMeasure (glued ρ a b β) := by
  refine isProbabilityMeasure_tilted ?_
  by_contra hn
  have h := norm_eq hab β
  rw [integral_undef hn] at h
  exact (pow_pos (Zβ_pos β) 2).ne h

/-- A mean in the glued state is a double mean over the two plaquettes. -/
lemma mean_glue (β : ℝ) (F : SUN 2 → SUN 2 → ℝ) (hF : Continuous (Function.uncurry F)) :
    ∫ x, F (a x.1 * x.2) (x.2⁻¹ * b x.1) ∂(glued ρ a b β) =
      (∫ P, (∫ Q, F P Q * plaqWeight β Q ∂(sunHaar 2)) * plaqWeight β P ∂(sunHaar 2)) / Zβ β ^ 2 := by
  rw [glued, integral_tilted, norm_eq hab β]
  have e : ∀ x : O × SUN 2, (Real.exp (energy a b β x) / Zβ β ^ 2) • F (a x.1 * x.2) (x.2⁻¹ * b x.1) =
      (Zβ β ^ 2)⁻¹ * ((fun P Q => F P Q * plaqWeight β Q * plaqWeight β P) (a x.1 * x.2) (x.2⁻¹ * b x.1)) := fun x => by
    rw [weight_eq hab β, smul_eq_mul]; ring
  simp only [e]
  rw [integral_const_mul, integral_glue hab (fun P Q => F P Q * plaqWeight β Q * plaqWeight β P)
    ((hF.mul ((continuous_plaqWeight β).comp continuous_snd)).mul ((continuous_plaqWeight β).comp continuous_fst))]
  simp only [integral_mul_const]
  rw [div_eq_inv_mul]

lemma memLp_current (β : ℝ) : MemLp (current a b β) 2 (glued ρ a b β) := by
  have := prob hab β
  refine MemLp.of_bound (meas_current hab β).aestronglyMeasurable (|β| * 2) (Eventually.of_forall fun x => ?_)
  rw [current, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg β)
  have h : ∀ U : SUN 2, |tw U| ≤ 1 := fun U => by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sum_sq U, sq_nonneg (c0 U), sq_nonneg (c2 U), sq_nonneg (c3 U)]
  linarith [h (a x.1 * x.2), h (x.2⁻¹ * b x.1)]

/-! ### The bound from below -/

lemma tw_sub_conj (P Q : SUN 2) : tw Q - tw (P * Q * P⁻¹) =
    (2 * (c2 P ^ 2 + c3 P ^ 2)) * c1 Q + (-(2 * (c1 P * c2 P + c0 P * c3 P))) * c2 Q + (-(2 * (c1 P * c3 P - c0 P * c2 P))) * c3 Q := by

  have h := sum_sq P
  simp only [tw, c1_mul, c0_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv]
  linear_combination (-(c1 Q)) * h

lemma lower_mean (β : ℝ) : ∫ x, (current a b β x - current a b β (swap a b x)) ^ 2 ∂(glued ρ a b β) = 8 * (β * N β) ^ 2 / Zβ β ^ 2 := by
  have e : ∀ x : O × SUN 2, (current a b β x - current a b β (swap a b x)) ^ 2 =
      (fun P Q => (β * (tw Q - tw (P * Q * P⁻¹))) ^ 2) (a x.1 * x.2) (x.2⁻¹ * b x.1) := fun x => by
    simp only [current, swap_P, swap_Q]; ring
  simp only [e]
  rw [mean_glue hab β (fun P Q => (β * (tw Q - tw (P * Q * P⁻¹))) ^ 2)]
  · congr 1
    have h1 : ∀ P : SUN 2, ∫ Q, (β * (tw Q - tw (P * Q * P⁻¹))) ^ 2 * plaqWeight β Q ∂(sunHaar 2) =
        4 * β ^ 2 * N β * (C2 * C2 + C3 * C3) P := fun P => by
      have h := I_quad β 0 (β * (2 * (c2 P ^ 2 + c3 P ^ 2))) (β * (-(2 * (c1 P * c2 P + c0 P * c3 P))))
        (β * (-(2 * (c1 P * c3 P - c0 P * c2 P))))
      rw [I_apply] at h
      calc _ = _ := by
            congr 1; ext Q
            rw [tw_sub_conj hab]
            simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, C1_apply, C2_apply, C3_apply]
            ring
        _ = _ := h
        _ = _ := by
            simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, C2_apply, C3_apply]
            linear_combination (4 * β ^ 2 * N β * (c2 P ^ 2 + c3 P ^ 2)) * sum_sq P
    simp only [h1, mul_assoc (4 * β ^ 2 * N β)]
    rw [integral_const_mul, ← I_apply, map_add, I_22, I_33]; ring
  · have hc := continuous_c1
    simp only [Function.uncurry_def]
    fun_prop

/-- **The drop is at least twice the square of the mean plaquette.** -/
theorem two_mul_sq_le_gluedDrop (β : ℝ) : 2 * meanPlaq β ^ 2 ≤ gluedDrop ρ a b β := by
  have : IsProbabilityMeasure ((ρ.prod (sunHaar 2)).tilted (energy a b β)) := prob hab β
  have h := move_le_condVar (c := (Prod.fst : O × SUN 2 → O)) measurable_fst
    (tilted_preserving (swap_preserving hab) (meas_energy hab β) (energy_swap a b β)) (fun _ => rfl) (memLp_current hab β)
  have h2 := lower_mean hab β
  rw [glued] at h2
  rw [h2, beta_N] at h
  have e : 2 * meanPlaq β ^ 2 = (8 * K β ^ 2 / Zβ β ^ 2) / 4 := by rw [meanPlaq, div_pow]; ring
  rw [e, gluedDrop, glued]
  linarith

/-! ### The bound from above -/

lemma upper_mean (β : ℝ) : ∫ x, (current a b β x - β * tw (a x.1 * b x.1)) ^ 2 ∂(glued ρ a b β) =
    β ^ 2 * (2 * N β * H β + 2 * N β ^ 2) / Zβ β ^ 2 := by
  have e : ∀ x : O × SUN 2, (current a b β x - β * tw (a x.1 * b x.1)) ^ 2 =
      (fun P Q => (β * (tw P + tw Q - tw (P * Q))) ^ 2) (a x.1 * x.2) (x.2⁻¹ * b x.1) := fun x => by
    have : a x.1 * b x.1 = (a x.1 * x.2) * (x.2⁻¹ * b x.1) := by group
    simp only [current, this]; ring
  simp only [e]
  rw [mean_glue hab β (fun P Q => (β * (tw P + tw Q - tw (P * Q))) ^ 2)]
  · congr 1
    have h1 : ∀ P : SUN 2, ∫ Q, (β * (tw P + tw Q - tw (P * Q))) ^ 2 * plaqWeight β Q ∂(sunHaar 2) =
        ((β ^ 2 * H β) • (C1 * C1) + (β ^ 2 * N β) • ((1 - C0) * (1 - C0) + C2 * C2 + C3 * C3)) P := fun P => by
      have h := I_quad β (β * c1 P) (β * (1 - c0 P)) (β * (-c3 P)) (β * c2 P)
      rw [I_apply] at h
      calc _ = _ := by
            congr 1; ext Q
            simp only [tw, c1_mul, ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
              ContinuousMap.one_apply, smul_eq_mul, C0_apply, C1_apply, C2_apply, C3_apply]
            ring
        _ = _ := h
        _ = _ := by
            simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
              ContinuousMap.one_apply, smul_eq_mul, C0_apply, C1_apply, C2_apply, C3_apply]
            ring
    simp only [h1]
    rw [← I_apply]
    simp only [map_add, map_smul, smul_eq_mul, I_22, I_33]
    rw [show I β (C1 * C1) = N β from rfl, show I β ((1 - C0) * (1 - C0)) = H β from rfl]; ring
  · have hc := continuous_c1
    simp only [Function.uncurry_def]
    fun_prop

theorem gluedDrop_le {β : ℝ} (hβ : 0 ≤ β) : gluedDrop ρ a b β ≤ 6 * meanPlaq β - 4 * meanPlaq β ^ 2 := by
  have := prob hab β
  have hg0 : Measurable fun o => β * tw (a o * b o) :=
    (continuous_c1.measurable.comp ((meas_a hab).mul (meas_b hab))).const_mul β
  have hgm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : O × SUN 2 → O) inferInstance] fun x : O × SUN 2 => β * tw (a x.1 * b x.1) :=
    (hg0.comp (comap_measurable (Prod.fst : O × SUN 2 → O))).stronglyMeasurable
  have hg : MemLp (fun x : O × SUN 2 => β * tw (a x.1 * b x.1)) 2 (glued ρ a b β) := by
    refine MemLp.of_bound (hg0.comp measurable_fst).aestronglyMeasurable |β| (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg β) ?_
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sum_sq (a x.1 * b x.1), sq_nonneg (c0 (a x.1 * b x.1)), sq_nonneg (c2 (a x.1 * b x.1)), sq_nonneg (c3 (a x.1 * b x.1))]
  have h := condVar_le_of_fit (μ := glued ρ a b β) (measurable_fst : Measurable (Prod.fst : O × SUN 2 → O)).comap_le (memLp_current hab β) hg hgm
  rw [upper_mean hab β, H_eq] at h
  refine h.trans ?_
  have hZ := Zβ_pos β
  have hN := N_nonneg β
  have hb := beta_gap β
  have hK := beta_N β
  have hK0 : 0 ≤ K β := by rw [← hK]; exact mul_nonneg hβ hN
  have e : 6 * meanPlaq β - 4 * meanPlaq β ^ 2 = (6 * K β * Zβ β - 4 * K β ^ 2) / Zβ β ^ 2 := by rw [meanPlaq]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hZ 2).le
  have : β ^ 2 * (2 * N β * (2 * (Zβ β - K β) - 3 * N β) + 2 * N β ^ 2) = 4 * (β * N β) * (β * (Zβ β - K β)) - 4 * (β * N β) ^ 2 := by ring
  rw [this, hK]
  nlinarith [mul_le_mul_of_nonneg_left hb hK0]

/-- **The drop of one gluing tends to `2` as the coupling goes to zero (`β → ∞`).** -/
theorem tendsto_gluedDrop : Tendsto (fun β => gluedDrop ρ a b β) atTop (𝓝 2) := by
  have hm := tendsto_meanPlaq
  have h1 : Tendsto (fun β => 2 * meanPlaq β ^ 2) atTop (𝓝 2) := by simpa using (hm.pow 2).const_mul 2
  have h2 : Tendsto (fun β => 6 * meanPlaq β - 4 * meanPlaq β ^ 2) atTop (𝓝 2) := by
    have := (hm.const_mul 6).sub ((hm.pow 2).const_mul 4)
    norm_num at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (Eventually.of_forall (two_mul_sq_le_gluedDrop hab)) ?_
  filter_upwards [eventually_ge_atTop 0] with β hβ using gluedDrop_le hab hβ

/-- However weak the coupling, the drop is at least `1/2`. -/
theorem half_le_gluedDrop {β : ℝ} (hβ : 3 ≤ β) : 1 / 2 ≤ gluedDrop ρ a b β := by
  have h1 := meanPlaq_ge (β := β) (by linarith)
  have h2 : 3 / (2 * β) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : 1 / 2 ≤ meanPlaq β := by linarith
  have := two_mul_sq_le_gluedDrop hab β
  nlinarith

/-- The cost of the twist after the gluing is counted: at most its starting value minus `2 m²`. -/
theorem glued_cost_le (β A : ℝ) : A - Var[current a b β; glued ρ a b β] ≤ A - 2 * meanPlaq β ^ 2 := by
  have := prob hab β
  have h := integral_condVar_add_variance_condExp (μ := glued ρ a b β) (measurable_fst : Measurable (Prod.fst : O × SUN 2 → O)).comap_le
    (memLp_current hab β)
  have h1 := two_mul_sq_le_gluedDrop hab β
  have h2 := variance_nonneg ((glued ρ a b β)[current a b β | MeasurableSpace.comap (Prod.fst : O × SUN 2 → O) inferInstance]) (glued ρ a b β)
  rw [gluedDrop] at h1
  linarith

end

/-! ### Six outer links -/

lemma mul_preserving : MeasurePreserving (fun x : SUN 2 × SUN 2 => x.1 * x.2) ((sunHaar 2).prod (sunHaar 2)) (sunHaar 2) :=
  measurePreserving_snd.comp (measurePreserving_prod_mul (sunHaar 2) (sunHaar 2))

/-- Three links in a row multiply to a Haar distributed element. -/
lemma mul_three_preserving : MeasurePreserving (fun x : SUN 2 × SUN 2 × SUN 2 => x.1 * (x.2.1 * x.2.2))
    ((sunHaar 2).prod ((sunHaar 2).prod (sunHaar 2))) (sunHaar 2) :=
  mul_preserving.comp ((MeasurePreserving.id (sunHaar 2)).prod mul_preserving)

/-- The six outer links of two glued plaquettes, three on each, are outer links in the sense of this file. -/
theorem sixLinks : MeasurePreserving
    (fun x : (SUN 2 × SUN 2 × SUN 2) × (SUN 2 × SUN 2 × SUN 2) => (x.1.1 * (x.1.2.1 * x.1.2.2), x.2.1 * (x.2.2.1 * x.2.2.2)))
    (((sunHaar 2).prod ((sunHaar 2).prod (sunHaar 2))).prod ((sunHaar 2).prod ((sunHaar 2).prod (sunHaar 2))))
    ((sunHaar 2).prod (sunHaar 2)) := mul_three_preserving.prod mul_three_preserving

/-- **Two plaquettes of four links each, glued along one link: the drop tends to `2`.** -/
theorem tendsto_gluedDrop_sixLinks : Tendsto (fun β => gluedDrop
    (((sunHaar 2).prod ((sunHaar 2).prod (sunHaar 2))).prod ((sunHaar 2).prod ((sunHaar 2).prod (sunHaar 2))))
    (fun x => x.1.1 * (x.1.2.1 * x.1.2.2)) (fun x => x.2.1 * (x.2.2.1 * x.2.2.2)) β) atTop (𝓝 2) := tendsto_gluedDrop sixLinks

end RH.SharedLink

end
