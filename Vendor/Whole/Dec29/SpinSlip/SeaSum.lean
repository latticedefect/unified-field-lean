import Vendor.Whole.Dec29.SpinSlip.SeaBoost

/-!
# The sum over Dirac's sea is one integral over the size of the momentum

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics.

* `seaSum m P q`: the drop in the sea's energy for each volume and each `v²`, for a weak field `v e^{iqx}` and its conjugate: twice `∫ d³p/(2π)³` of the mixing over `E₁ + E₂`, over all the pairs with rest energy up to `2√(m² + P²)`.
* **`seaSum_boost`**: in the pairs' rest frames it is `2 ∫ d³p/(2π)³ q²(1 − p₃²/E²)/(E(q² + 4E²))` over the ball `|p| ≤ P`, by `line_sum` for each line along the field.
* **`seaSum_radial`**: so it is `(q²/π²) ∫₀^P r² (1 − r²/3E²)/(E(q² + 4E²)) dr`, `E = √(m² + r²)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology
open scoped ENNReal

/-- Momenta: the two parts across the field, and the part along it. -/
abbrev Mom := (ℝ × ℝ) × ℝ

/-- `m²` and the square of the part across. -/
def across2 (m : ℝ) (r : ℝ × ℝ) : ℝ := m ^ 2 + (r.1 ^ 2 + r.2 ^ 2)

theorem across2_pos {m : ℝ} (hm : 0 < m) (r : ℝ × ℝ) : 0 < across2 m r := by unfold across2; positivity

/-- The pairs with rest energy up to `2√(m² + P²)`. -/
def pairsUpTo (m P q : ℝ) : Set Mom := {x | (left (across2 m x.1) q x.2 + right (across2 m x.1) q x.2) ^ 2 - q ^ 2 ≤ 4 * (m ^ 2 + P ^ 2)}

/-- **The sea's answer to a weak field**, cut at the pairs' rest energy `2√(m² + P²)`. -/
def seaSum (m P q : ℝ) : ℝ :=
  ∫ x in pairsUpTo m P q, 2 / (2 * π) ^ 3 * (mix (across2 m x.1) q x.2 / (left (across2 m x.1) q x.2 + right (across2 m x.1) q x.2))

theorem left_meas (m q : ℝ) : Measurable fun x : Mom => left (across2 m x.1) q x.2 := by unfold left across2; fun_prop
theorem right_meas (m q : ℝ) : Measurable fun x : Mom => right (across2 m x.1) q x.2 := by unfold right across2; fun_prop
theorem mix_meas (m q : ℝ) : Measurable fun x : Mom => mix (across2 m x.1) q x.2 := by
  unfold mix
  refine measurable_const.sub (Measurable.div ?_ ((left_meas m q).mul (right_meas m q)))
  unfold across2; fun_prop

theorem mix_nonneg {a : ℝ} (ha : 0 < a) (q z : ℝ) : 0 ≤ mix a q z / (left a q z + right a q z) := by
  obtain ⟨k, rfl⟩ := boost_surj ha q z
  have h := boost_mixing ha q k
  have h1 := boost_rate_pos ha q k
  have he := rest_pos ha k
  have hW := pairE_pos ha q k
  have h2 : 0 ≤ q ^ 2 * (1 - k ^ 2 / rest a k ^ 2) / (rest a k * pairE a q k ^ 2) := by
    have : k ^ 2 / rest a k ^ 2 ≤ 1 := by rw [div_le_one (by positivity), rest_sq ha]; linarith
    have h3 : 0 ≤ 1 - k ^ 2 / rest a k ^ 2 := by linarith
    positivity
  rw [← h] at h2
  exact nonneg_of_mul_nonneg_right h2 h1

/-- Tonelli, over a region. -/
theorem slices {S : Set Mom} (hS : MeasurableSet S) {f : Mom → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in S, f x = ∫⁻ r, ∫⁻ z in {z | (r, z) ∈ S}, f (r, z) := by
  rw [← lintegral_indicator hS, Measure.volume_eq_prod, lintegral_prod _ (hf.indicator hS).aemeasurable]
  refine lintegral_congr fun r => ?_
  have hr : MeasurableSet {z | (r, z) ∈ S} := measurable_prodMk_left hS
  rw [← lintegral_indicator hr]; rfl

/-- The ball. -/
def ball3 (P : ℝ) : Set Mom := {x | x.1.1 ^ 2 + x.1.2 ^ 2 + x.2 ^ 2 ≤ P ^ 2}

/-- What is summed in the pairs' rest frames. -/
def calm (m q : ℝ) (x : Mom) : ℝ := q ^ 2 * (1 - x.2 ^ 2 / rest (across2 m x.1) x.2 ^ 2) / (rest (across2 m x.1) x.2 * pairE (across2 m x.1) q x.2 ^ 2)

theorem calm_meas (m q : ℝ) : Measurable (calm m q) := by unfold calm rest pairE across2; fun_prop

theorem calm_nonneg {m : ℝ} (hm : 0 < m) (q : ℝ) (x : Mom) : 0 ≤ calm m q x := by
  have ha := across2_pos hm x.1
  have he := rest_pos ha x.2
  have hW := pairE_pos ha q x.2
  have : x.2 ^ 2 / rest (across2 m x.1) x.2 ^ 2 ≤ 1 := by rw [div_le_one (by positivity), rest_sq ha]; linarith
  have h3 : 0 ≤ 1 - x.2 ^ 2 / rest (across2 m x.1) x.2 ^ 2 := by linarith
  unfold calm; positivity

/-- An integral of something positive over a region, line by line along the field. -/
theorem by_lines {S : Set Mom} (hS : MeasurableSet S) {f : Mom → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) :
    ∫ x in S, f x = (∫⁻ r, ∫⁻ z in {z | (r, z) ∈ S}, ENNReal.ofReal (f (r, z))).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable, slices hS hf.ennreal_ofReal]

theorem pairs_meas (m P q : ℝ) : MeasurableSet (pairsUpTo m P q) :=
  measurableSet_le ((((left_meas m q).add (right_meas m q)).pow_const 2).sub measurable_const) measurable_const

theorem ball_meas (P : ℝ) : MeasurableSet (ball3 P) := measurableSet_le (by fun_prop) (by fun_prop)

/-- The mixing over the pair's energy. -/
def share (m q : ℝ) (x : Mom) : ℝ := mix (across2 m x.1) q x.2 / (left (across2 m x.1) q x.2 + right (across2 m x.1) q x.2)

theorem share_meas (m q : ℝ) : Measurable (share m q) := (mix_meas m q).div ((left_meas m q).add (right_meas m q))

theorem one_line {m : ℝ} (hm : 0 < m) (P q : ℝ) (r : ℝ × ℝ) :
    ∫⁻ z in {z | (r, z) ∈ pairsUpTo m P q}, ENNReal.ofReal (share m q (r, z)) = ∫⁻ z in {z | (r, z) ∈ ball3 P}, ENNReal.ofReal (calm m q (r, z)) := by
  have e2 : {z | (r, z) ∈ ball3 P} = {k | across2 m r + k ^ 2 ≤ m ^ 2 + P ^ 2} := by
    ext z; simp only [ball3, across2, mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [e2]
  exact line_sum (across2_pos hm r) q (m ^ 2 + P ^ 2)

/-- **The sum in the pairs' rest frames.** -/
theorem seaSum_boost {m : ℝ} (hm : 0 < m) (P q : ℝ) : seaSum m P q = 2 / (2 * π) ^ 3 * ∫ x in ball3 P, calm m q x := by
  have h1 : seaSum m P q = 2 / (2 * π) ^ 3 * ∫ x in pairsUpTo m P q, share m q x := integral_const_mul _ _
  rw [h1, by_lines (pairs_meas m P q) (share_meas m q) fun x => mix_nonneg (across2_pos hm x.1) q x.2, by_lines (ball_meas P) (calm_meas m q) (calm_nonneg hm q)]
  simp only [one_line hm]

/-! ## The ball -/

/-- Space with its length. -/
abbrev Sp := EuclideanSpace ℝ (Fin 3)

/-- The same momentum, as a point of space. -/
def toMom : Sp ≃ᵐ Mom :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow).trans MeasurableEquiv.prodComm)

theorem toMom_apply (x : Sp) : toMom x = ((x 0, x 1), x 2) := rfl

theorem toMom_vol : MeasurePreserving toMom := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h4 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
  exact h4.comp (h3.comp (h2.comp h1))

theorem sp_norm (x : Sp) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Over a ball the three directions share alike. -/
theorem share_alike {B : ℝ → ℝ} (P : ℝ) (i j : Fin 3) : ∫ x in Metric.closedBall (0 : Sp) P, x i ^ 2 * B ‖x‖ = ∫ x in Metric.closedBall (0 : Sp) P, x j ^ 2 * B ‖x‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have he : MeasurePreserving e := e.measurePreserving
  have h := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding (fun x : Sp => x j ^ 2 * B ‖x‖) (Metric.closedBall 0 P)
  have hs : e ⁻¹' Metric.closedBall 0 P = Metric.closedBall 0 P := by ext x; simp
  rw [hs] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
  have h1 : (e x) j = x i := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  simp only [h1, e.norm_map]

theorem radial_ball {f : ℝ → ℝ} {P : ℝ} (hP : 0 ≤ P) : ∫ x in Metric.closedBall (0 : Sp) P, f ‖x‖ = 4 * π * ∫ r in (0 : ℝ)..P, r ^ 2 * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure Sp) (fun r => if r ≤ P then f r else 0)
  have h1 : ∫ x : Sp, (if ‖x‖ ≤ P then f ‖x‖ else 0) = ∫ x in Metric.closedBall (0 : Sp) P, f ‖x‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [indicator, Metric.mem_closedBall]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ 2 • (if y ≤ P then f y else 0) = ∫ r in (0 : ℝ)..P, r ^ 2 * f r := by
    rw [intervalIntegral.integral_of_le hP, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases h0 : 0 < y <;> by_cases h3 : y ≤ P <;> simp [indicator, h0, h3]
  have h4 : (volume : Measure Sp).real (Metric.ball 0 1) = 4 / 3 * π := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  rw [h1, finrank_euclideanSpace_fin, h4, show 3 - 1 = 2 from rfl, h2] at h
  rw [h]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring

/-- The energy at the momentum `r`. -/
def en (m r : ℝ) : ℝ := √(m ^ 2 + r ^ 2)

theorem en_pos {m : ℝ} (hm : 0 < m) (r : ℝ) : 0 < en m r := sqrt_pos.2 (by positivity)
theorem en_sq {m : ℝ} (hm : 0 < m) (r : ℝ) : en m r ^ 2 = m ^ 2 + r ^ 2 := sq_sqrt (by positivity)
theorem en_cont (m : ℝ) : Continuous (en m) := by unfold en; fun_prop

/-- **The sum over the sea as one integral.** -/
theorem seaSum_radial {m : ℝ} (hm : 0 < m) {P : ℝ} (hP : 0 ≤ P) (q : ℝ) :
    seaSum m P q = q ^ 2 / π ^ 2 * ∫ r in (0 : ℝ)..P, r ^ 2 * ((1 - r ^ 2 / (3 * en m r ^ 2)) / (en m r * (q ^ 2 + 4 * en m r ^ 2))) := by
  let A : ℝ → ℝ := fun r => 1 / (en m r * (q ^ 2 + 4 * en m r ^ 2))
  let B : ℝ → ℝ := fun r => 1 / (en m r ^ 2 * (en m r * (q ^ 2 + 4 * en m r ^ 2)))
  have hA : Continuous A := by
    have := en_cont m
    refine continuous_const.div (by fun_prop) fun r => ?_
    have := en_pos hm r; positivity
  have hB : Continuous B := by
    have := en_cont m
    refine continuous_const.div (by fun_prop) fun r => ?_
    have := en_pos hm r; positivity
  have hc : ∀ x : Sp, calm m q (toMom x) = q ^ 2 * (A ‖x‖ - x 2 ^ 2 * B ‖x‖) := fun x => by
    have e1 : rest (across2 m (toMom x).1) (toMom x).2 = en m ‖x‖ := by
      rw [rest, en, sp_norm]; congr 1; simp only [across2, toMom_apply]; ring
    have e2 : pairE (across2 m (toMom x).1) q (toMom x).2 ^ 2 = q ^ 2 + 4 * en m ‖x‖ ^ 2 := by
      rw [pairE_sq (across2_pos hm _), en_sq hm, sp_norm]; simp only [across2, toMom_apply]; ring
    have h1 := (en_pos hm ‖x‖).ne'
    have h2 : q ^ 2 + 4 * en m ‖x‖ ^ 2 ≠ 0 := by have := en_pos hm ‖x‖; positivity
    rw [calm, e1, e2, toMom_apply]
    simp only [A, B]
    field_simp
  have hpre : toMom ⁻¹' ball3 P = Metric.closedBall (0 : Sp) P := by
    ext x
    rw [mem_preimage, toMom_apply, mem_closedBall_zero_iff, ball3, mem_setOf_eq, ← sp_norm]
    exact sq_le_sq₀ (norm_nonneg _) hP
  have h1 := toMom_vol.setIntegral_preimage_emb toMom.measurableEmbedding (calm m q) (ball3 P)
  rw [hpre] at h1
  have hcomp : IsCompact (Metric.closedBall (0 : Sp) P) := isCompact_closedBall 0 P
  have iA : IntegrableOn (fun x : Sp => A ‖x‖) (Metric.closedBall 0 P) := (hA.comp continuous_norm).continuousOn.integrableOn_compact hcomp
  have iB : ∀ i : Fin 3, IntegrableOn (fun x : Sp => x i ^ 2 * B ‖x‖) (Metric.closedBall 0 P) := fun i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).mul (hB.comp continuous_norm)).continuousOn.integrableOn_compact hcomp
  have h3 : ∫ x in Metric.closedBall (0 : Sp) P, ‖x‖ ^ 2 * B ‖x‖ = 3 * ∫ x in Metric.closedBall (0 : Sp) P, x 2 ^ 2 * B ‖x‖ := by
    have e : ∀ x : Sp, ‖x‖ ^ 2 * B ‖x‖ = x 0 ^ 2 * B ‖x‖ + x 1 ^ 2 * B ‖x‖ + x 2 ^ 2 * B ‖x‖ := fun x => by rw [sp_norm]; ring
    simp only [e]
    have h01 : IntegrableOn (fun x : Sp => x 0 ^ 2 * B ‖x‖ + x 1 ^ 2 * B ‖x‖) (Metric.closedBall 0 P) := (iB 0).add (iB 1)
    rw [integral_add h01 (iB 2), integral_add (iB 0) (iB 1), share_alike P 0 2, share_alike P 1 2]; ring
  have h4 : ∫ x in ball3 P, calm m q x = q ^ 2 * (4 * π * ∫ r in (0 : ℝ)..P, r ^ 2 * (A r - r ^ 2 * B r / 3)) := by
    rw [← h1]
    simp only [hc]
    rw [integral_const_mul, integral_sub iA (iB 2)]
    have h5 : ∫ x in Metric.closedBall (0 : Sp) P, x 2 ^ 2 * B ‖x‖ = ∫ x in Metric.closedBall (0 : Sp) P, ‖x‖ ^ 2 * B ‖x‖ / 3 := by
      rw [integral_div, h3]; ring
    have i3 : IntegrableOn (fun x : Sp => ‖x‖ ^ 2 * B ‖x‖ / 3) (Metric.closedBall 0 P) :=
      (((continuous_norm.pow 2).mul (hB.comp continuous_norm)).div_const 3).continuousOn.integrableOn_compact hcomp
    rw [h5, ← integral_sub iA i3, radial_ball (f := fun r => A r - r ^ 2 * B r / 3) hP]
  rw [seaSum_boost hm, h4]
  have h6 : ∀ r : ℝ, r ^ 2 * (A r - r ^ 2 * B r / 3) = r ^ 2 * ((1 - r ^ 2 / (3 * en m r ^ 2)) / (en m r * (q ^ 2 + 4 * en m r ^ 2))) := fun r => by
    have h1 := (en_pos hm r).ne'
    have h2 : q ^ 2 + 4 * en m r ^ 2 ≠ 0 := by have := en_pos hm r; positivity
    simp only [A, B]; field_simp
  simp only [h6]
  have := pi_pos.ne'
  field_simp; ring

end RH.SpinSlip

end
