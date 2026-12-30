import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Measure
import Vendor.Whole.Dec29.SpinSlip.SeaBox

/-!
# The box grows: the sum over the pairs becomes the integral over the sea

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics.

Tom, 2026-12-29: "prove the perturbation theory step so it's not put in".

The box number `n` has the sides `2πn`, `2πn` and `4πn/q`, so `2n` waves of the field fit along the third one. An electron in it has the momenta `(a/n, b/n, (q/2)(c/n))`, `a`, `b`, `c` whole numbers (`box_momenta`).
* `boxK m P q n`: the `k` of that form with a pair of rest energy up to `2√(m² + P²)`; a finite set. The electron's momenta are `k ∓ q/2`, which are again the box's.
* **`box_limit`**: the sum over the pairs, over the volume of the box, goes to `seaSum m P q` as the box grows. The region is convex, so its edge has no volume.
* **`whole_sea`**: the drop in the energy of the whole sea for each volume and each `t²`, first with the field going to nothing and then with the box growing, is `seaSum m P q`. So the sum over the pairs, second-order perturbation theory, is not put in.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Set Filter Topology MeasureTheory Real
open scoped Pointwise

variable {m P q : ℝ}

/-- From the lattice `(1/n) ℤ³` to the box's momenta. -/
def stretch3 (q : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => ![1, 1, q / 2] i * y i

theorem stretch3_inj (hq : q ≠ 0) : Function.Injective (stretch3 q) := fun x y h => by
  funext i
  have h1 := congrFun h i
  have h2 : ![1, 1, q / 2] i ≠ 0 := by fin_cases i <;> simp [hq]
  exact mul_left_cancel₀ h2 h1

/-- The whole numbers' lattice. -/
abbrev Lat : Submodule ℤ (Fin 3 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

/-- The region, before the stretch. -/
def region (m P q : ℝ) : Set (Fin 3 → ℝ) := {y | mom (stretch3 q y) ∈ pairsUpTo m P q}

theorem left_norm (m q : ℝ) (y : Fin 3 → ℝ) : left (across2 m (mom (stretch3 q y)).1) q (mom (stretch3 q y)).2 = ‖(!₂[m, y 0, y 1, q / 2 * y 2 - q / 2] : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, left]
  congr 1
  simp [across2, mom, stretch3]; ring

theorem right_norm (m q : ℝ) (y : Fin 3 → ℝ) : right (across2 m (mom (stretch3 q y)).1) q (mom (stretch3 q y)).2 = ‖(!₂[m, y 0, y 1, q / 2 * y 2 + q / 2] : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, right]
  congr 1
  simp [across2, mom, stretch3]; ring

/-- The pair's energy. -/
def tot (m q : ℝ) (y : Fin 3 → ℝ) : ℝ := left (across2 m (mom (stretch3 q y)).1) q (mom (stretch3 q y)).2 + right (across2 m (mom (stretch3 q y)).1) q (mom (stretch3 q y)).2

theorem tot_nonneg (m q : ℝ) (y : Fin 3 → ℝ) : 0 ≤ tot m q y := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem region_eq (m P q : ℝ) : region m P q = {y | tot m q y ≤ √(q ^ 2 + 4 * (m ^ 2 + P ^ 2))} := by
  ext y
  change tot m q y ^ 2 - q ^ 2 ≤ 4 * (m ^ 2 + P ^ 2) ↔ tot m q y ≤ √(q ^ 2 + 4 * (m ^ 2 + P ^ 2))
  rw [le_sqrt (tot_nonneg m q y) (by positivity)]
  constructor <;> intro h <;> linarith

theorem tot_convex (m q : ℝ) : ConvexOn ℝ univ (tot m q) := by
  have key : ∀ c : ℝ, ConvexOn ℝ univ fun y : Fin 3 → ℝ => ‖(!₂[m, y 0, y 1, q / 2 * y 2 + c] : EuclideanSpace ℝ (Fin 4))‖ := fun c => by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have e : (!₂[m, (a • x + b • y) 0, (a • x + b • y) 1, q / 2 * (a • x + b • y) 2 + c] : EuclideanSpace ℝ (Fin 4)) =
        a • !₂[m, x 0, x 1, q / 2 * x 2 + c] + b • !₂[m, y 0, y 1, q / 2 * y 2 + c] := by
      ext i
      fin_cases i <;> simp
      · linear_combination (-m) * hab
      · linear_combination (-c) * hab
    simp only [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl
  have h := (key (-(q / 2))).add (key (q / 2))
  refine h.congr fun y _ => ?_
  simp only [Pi.add_apply, tot, left_norm, right_norm, sub_eq_add_neg]

theorem region_convex (m P q : ℝ) : Convex ℝ (region m P q) := by
  rw [region_eq]
  have := (tot_convex m q).convex_le (√(q ^ 2 + 4 * (m ^ 2 + P ^ 2)))
  simpa using this

theorem mom_meas : Measurable mom := by unfold mom; fun_prop
theorem stretch3_cont (q : ℝ) : Continuous (stretch3 q) := by unfold stretch3; fun_prop

theorem region_meas (m P q : ℝ) : MeasurableSet (region m P q) := (mom_meas.comp (stretch3_cont q).measurable) (pairs_meas m P q)

theorem region_bounded (hq : 0 < q) (m P : ℝ) : Bornology.IsBounded (region m P q) := by
  set C := √(q ^ 2 + 4 * (m ^ 2 + P ^ 2)) with hC
  have hC0 : 0 ≤ C := sqrt_nonneg _
  refine Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := C + (1 + 2 / q * C)) |>.subset fun y hy => ?_
  rw [region_eq, mem_setOf_eq, ← hC] at hy
  have h1 : ‖(!₂[m, y 0, y 1, q / 2 * y 2 - q / 2] : EuclideanSpace ℝ (Fin 4))‖ ≤ C := by
    rw [← left_norm]; exact (le_add_of_nonneg_right (sqrt_nonneg _)).trans hy
  have h2 : ∀ i : Fin 4, |(!₂[m, y 0, y 1, q / 2 * y 2 - q / 2] : EuclideanSpace ℝ (Fin 4)) i| ≤ C := fun i => by
    have := PiLp.norm_apply_le (!₂[m, y 0, y 1, q / 2 * y 2 - q / 2] : EuclideanSpace ℝ (Fin 4)) i
    rw [← Real.norm_eq_abs]; exact this.trans h1
  have a0 : |y 0| ≤ C := h2 1
  have a1 : |y 1| ≤ C := h2 2
  have a2 : |q / 2 * y 2 - q / 2| ≤ C := h2 3
  have hp : 0 ≤ 2 / q * C := by positivity
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |y 0| ≤ _; linarith
  · change |y 1| ≤ _; linarith
  · change |y 2| ≤ _
    have e : y 2 = 1 + 2 / q * (q / 2 * y 2 - q / 2) := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_pos (by positivity : 0 < 2 / q)]
    have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 / q)
    linarith

theorem share_cont (hm : 0 < m) (q : ℝ) : Continuous fun y : Fin 3 → ℝ => share m q (mom (stretch3 q y)) := by
  have hl : Continuous fun y : Fin 3 → ℝ => left (across2 m (mom (stretch3 q y)).1) q (mom (stretch3 q y)).2 := by unfold left across2 mom stretch3; fun_prop
  have hr : Continuous fun y : Fin 3 → ℝ => right (across2 m (mom (stretch3 q y)).1) q (mom (stretch3 q y)).2 := by unfold right across2 mom stretch3; fun_prop
  have pl : ∀ y, 0 < left (across2 m (mom (stretch3 q y)).1) q (mom (stretch3 q y)).2 := fun y => sqrt_pos.2 (by have := across2_pos hm (mom (stretch3 q y)).1; positivity)
  have pr : ∀ y, 0 < right (across2 m (mom (stretch3 q y)).1) q (mom (stretch3 q y)).2 := fun y => sqrt_pos.2 (by have := across2_pos hm (mom (stretch3 q y)).1; positivity)
  unfold share mix
  refine Continuous.div (continuous_const.sub (Continuous.div ?_ (hl.mul hr) fun y => (mul_pos (pl y) (pr y)).ne')) (hl.add hr) fun y => (add_pos (pl y) (pr y)).ne'
  unfold across2 mom stretch3; fun_prop

/-! ## The boxes -/

theorem lattice_finite (hq : 0 < q) (m P : ℝ) (n : ℕ) : (region m P q ∩ (n : ℝ)⁻¹ • (Lat : Set (Fin 3 → ℝ))).Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (Set.finite_singleton (0 : Fin 3 → ℝ)).subset fun x hx => ?_
    obtain ⟨l, -, rfl⟩ := hx.2
    simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    have h1 : ((n : ℝ) • region m P q ∩ (Lat : Set (Fin 3 → ℝ))).Finite :=
      ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin 3)) ((region_bounded hq m P).smul₀ (n : ℝ))
    refine (h1.image fun x => (n : ℝ)⁻¹ • x).subset ?_
    rintro x ⟨hx, l, hl, rfl⟩
    refine ⟨l, ⟨⟨(n : ℝ)⁻¹ • l, hx, ?_⟩, hl⟩, rfl⟩
    simp only [smul_smul]; rw [mul_inv_cancel₀ hn', one_smul]

open Classical in
/-- **The pairs of the box `n`**, by their middle momentum. -/
def boxK (hq : 0 < q) (m P : ℝ) (n : ℕ) : Finset (Fin 3 → ℝ) := (lattice_finite hq m P n).toFinset.image (stretch3 q)

/-- The electron's momenta are the box's: a whole number of waves along each side `2πn`, `2πn`, `4πn/q`. -/
theorem box_momenta (hq : 0 < q) {n : ℕ} (hn : 0 < n) {k : Fin 3 → ℝ} (hk : k ∈ boxK hq m P n) (σ : ℤ) :
    ∃ a b c : ℤ, k 0 * (2 * π * n) = 2 * π * a ∧ k 1 * (2 * π * n) = 2 * π * b ∧ (k 2 + σ * (q / 2)) * (4 * π * n / q) = 2 * π * c := by
  classical
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hk
  obtain ⟨-, l, hl, rfl⟩ := (lattice_finite hq m P n).mem_toFinset.1 hy
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hl
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : ∀ i, (∑ j, c j • (Pi.basisFun ℝ (Fin 3)) j) i = c i := fun i => by simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨c 0, c 1, c 2 + σ * n, ?_, ?_, ?_⟩
  · simp only [stretch3, Pi.smul_apply, e, smul_eq_mul]; simp; field_simp
  · simp only [stretch3, Pi.smul_apply, e, smul_eq_mul]; simp; field_simp
  · simp only [stretch3, Pi.smul_apply, e, smul_eq_mul]; simp; field_simp; ring

/-- The volume of the box `n`. -/
def boxVol (q : ℝ) (n : ℕ) : ℝ := (2 * π * n) * (2 * π * n) * (4 * π * n / q)

/-- Points of `ℝ³` as momenta, keeping volume. -/
theorem mom_vol : MeasurePreserving mom := by
  have h1 := toMom_vol.comp (PiLp.volume_preserving_toLp (Fin 3))
  exact h1

theorem region_integral (hq : 0 < q) (m P : ℝ) : ∫ y in region m P q, share m q (mom (stretch3 q y)) = 2 / q * ∫ x in pairsUpTo m P q, share m q x := by
  let D : Fin 3 → ℝ := ![1, 1, q / 2]
  have hdet : (Matrix.diagonal D).det = q / 2 := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [D]
  have hD : ∀ y, Matrix.toLin' (Matrix.diagonal D) y = stretch3 q y := fun y => by
    funext i; rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]; rfl
  have h1 := Real.smul_map_diagonal_volume_pi (D := D) (by rw [hdet]; positivity)
  rw [hdet, abs_of_pos (by positivity : 0 < q / 2)] at h1
  have hf : Measurable fun y : Fin 3 → ℝ => share m q (mom y) := (share_meas m q).comp mom_meas
  have hS : MeasurableSet (mom ⁻¹' pairsUpTo m P q) := mom_meas (pairs_meas m P q)
  have h2 : ∫ y in mom ⁻¹' pairsUpTo m P q, share m q (mom y) = q / 2 * ∫ y in region m P q, share m q (mom (stretch3 q y)) := by
    conv_lhs => rw [← h1]
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    congr 1
    rw [setIntegral_map hS hf.aestronglyMeasurable (LinearMap.continuous_of_finiteDimensional _).aemeasurable]
    have hpre : (Matrix.toLin' (Matrix.diagonal D)) ⁻¹' (mom ⁻¹' pairsUpTo m P q) = region m P q := by
      ext y; rw [mem_preimage, hD]; rfl
    rw [hpre]
    simp only [hD]
  have h3 : ∫ y in mom ⁻¹' pairsUpTo m P q, share m q (mom y) = ∫ x in pairsUpTo m P q, share m q x := by
    rw [← mom_vol.map_eq, setIntegral_map (pairs_meas m P q) (share_meas m q).aestronglyMeasurable mom_meas.aemeasurable]
  rw [← h3, h2]; field_simp

/-- **The box grows**: the sum over its pairs, for each volume, goes to the integral. -/
theorem box_limit (hm : 0 < m) (hq : 0 < q) (P : ℝ) : Tendsto (fun n : ℕ => (∑ k ∈ boxK hq m P n, 2 * share m q (mom k)) / boxVol q n) atTop (𝓝 (seaSum m P q)) := by
  classical
  have h := tendsto_tsum_div_pow_atTop_integral (s := region m P q) (F := fun y : Fin 3 → ℝ => share m q (mom (stretch3 q y))) (share_cont hm q) (region_bounded hq m P) (region_meas m P q)
    ((region_convex m P q).addHaar_frontier volume)
  rw [region_integral hq] at h
  have hsum : ∀ n : ℕ, ∑' x : ↑(region m P q ∩ (n : ℝ)⁻¹ • (Lat : Set (Fin 3 → ℝ))), share m q (mom (stretch3 q x)) = ∑ k ∈ boxK hq m P n, share m q (mom k) := fun n => by
    rw [boxK, Finset.sum_image fun x _ y _ h => stretch3_inj hq.ne' h]
    haveI := (lattice_finite hq m P n).fintype
    rw [tsum_fintype, ← Finset.sum_coe_sort (lattice_finite hq m P n).toFinset]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => ((lattice_finite hq m P n).mem_toFinset).symm) _ _ fun x => rfl
  have h2 := h.const_mul (2 * q / (2 * (2 * π) ^ 3))
  have e : 2 * q / (2 * (2 * π) ^ 3) * (2 / q * ∫ x in pairsUpTo m P q, share m q x) = seaSum m P q := by
    have h3 : seaSum m P q = 2 / (2 * π) ^ 3 * ∫ x in pairsUpTo m P q, share m q x := integral_const_mul _ _
    rw [h3]; have := pi_pos.ne'; field_simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp := pi_pos.ne'
  rw [hsum n, Fintype.card_fin, boxVol, ← Finset.mul_sum]
  field_simp
  ring

/-- **The energy of the whole of Dirac's sea in a weak field is the integral over the pairs.** In the box `n`, with every state of negative energy full, the energy goes down by `t²` times the box's sum over the pairs as the field `t` goes to nothing; and that sum, for each volume,
goes to `seaSum m P q` as the box grows. -/
theorem whole_sea (hm : 0 < m) (hq : 0 < q) (P : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ drop : ℕ → ℝ, (∀ n, Tendsto (fun t : ℝ => (seaEnergy (seaH_herm m (boxK hq m P n) q w 0) - seaEnergy (seaH_herm m (boxK hq m P n) q w t)) / t ^ 2 / boxVol q n) (𝓝[≠] 0) (𝓝 (drop n))) ∧
      Tendsto drop atTop (𝓝 (seaSum m P q)) := by
  refine ⟨fun n => (∑ k ∈ boxK hq m P n, 2 * share m q (mom k)) / boxVol q n, fun n => ?_, box_limit hm hq P⟩
  have h := ((box_sea hm hq.ne' hw (boxK hq m P n)).neg).div_const (boxVol q n)
  rw [neg_neg] at h
  refine h.congr fun t => ?_
  rw [← neg_div, neg_sub]

end RH.SpinSlip

end
