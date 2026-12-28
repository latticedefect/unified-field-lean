import Vendor.Whole.Dec28.CurvatureBite.Arc
import Vendor.Whole.Dec25.WeakCoupling.BlockFlow
import Vendor.Whole.Dec25.WeakCoupling.SharedFrame

/-!
# Moves to the side cost less than moves along

`Peak K ω` (`BlockFlow`) says that `log ω` curves down at most like `-K θ²` along every line. A plaquette's weight depends on the angle alone, so to the side it curves down less, by what the sphere's curvature is.

* **`arc_bound`**: the statement for one function of one angle.
* **`sideways`**: for a weight with `Peak K` and `θ(h) ≤ π/2`, `log ω(gh) + log ω(gh⁻¹) - 2 log ω(g) ≥ -K θ(h)² + (K/3) |v_g × v_h|²`, `v` the vector part. The gain is zero when `g` and `h` commute (`cross_commute`), as they always do for light.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureBite

open Real Set StatementsV3 RH.HurwitzGauge RH.WeakCoupling RH.SharedLink
open YMCentre.Compactified (halfReTr cartan classAngle)
open YMCentre.Toy2D (halfReTr_cartan exists_conj_cartan)

/-! ### One function of one angle -/

section Line

variable {F : ℝ → ℝ} {K : ℝ}

lemma climbs (cF : Continuous F) (he : ∀ r, F (-r) = F r) (hm : ∀ r s, |s| ≤ π → -(K * s ^ 2) ≤ F (r + s) + F (r - s) - 2 * F r) {ρ M : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ M) (h2 : M ≤ π) :
    F ρ + K * ρ ^ 2 / 2 ≤ F M + K * M ^ 2 / 2 := by
  set φ : ℝ → ℝ := fun r => F r + K * r ^ 2 / 2 with hφ
  have cφ : Continuous φ := cF.add ((continuous_const.mul (continuous_id.pow 2)).div_const 2)
  have ev : ∀ r, φ (-r) = φ r := fun r => by simp only [hφ, he]; ring
  have md : ∀ r s, |s| ≤ π → 2 * φ r ≤ φ (r + s) + φ (r - s) := fun r s hs => by have := hm r s hs; simp only [hφ]; nlinarith
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : -M ≤ M)) cφ.continuousOn
  -- the largest value is taken at a point that is not negative
  obtain ⟨q, hq0, hqM, hq⟩ : ∃ q, 0 ≤ q ∧ q ≤ M ∧ ∀ r ∈ Icc (-M) M, φ r ≤ φ q := by
    rcases le_total 0 p with h | h
    · exact ⟨p, h, hp.2, fun r hr => hmax hr⟩
    · exact ⟨-p, by linarith, by linarith [hp.1], fun r hr => by rw [ev]; exact hmax hr⟩
  have h3 := md q (M - q) (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [show q + (M - q) = M by ring, show q - (M - q) = 2 * q - M by ring] at h3
  have h4 := hq (2 * q - M) ⟨by linarith, by linarith⟩
  have h5 := hq ρ ⟨by linarith, h1⟩
  show φ ρ ≤ φ M
  linarith

/-- **For a function of the angle**: the sideways bound. -/
theorem arc_bound (hK : 0 ≤ K) (cF : Continuous F) (he : ∀ r, F (-r) = F r) (hm : ∀ r s, |s| ≤ π → -(K * s ^ 2) ≤ F (r + s) + F (r - s) - 2 * F r)
    {ρ s t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ π / 2) (h2 : 0 ≤ s) (h3 : s ≤ π / 2) (ht : |t| ≤ sin ρ * sin s) :
    -(K * s ^ 2) + K / 3 * ((sin ρ * sin s) ^ 2 - t ^ 2) ≤ F (arccos (cos ρ * cos s - t)) + F (arccos (cos ρ * cos s + t)) - 2 * F ρ := by
  have hfp := four_point h0 h1 h2 h3 ht
  have hd := diag_between h0 h1 h2 h3 ht
  have hd' := diag_between h0 h1 h2 h3 (t := -t) (by rwa [abs_neg])
  rw [← sub_eq_add_neg] at hd'
  set a := arccos (cos ρ * cos s - t) with ha
  set b := arccos (cos ρ * cos s + t) with hb
  have ra : cos a = cos ρ * cos s - t := cos_arccos (by
      have := (abs_le.1 ht).2; have e : cos (ρ + s) = cos ρ * cos s - sin ρ * sin s := cos_add _ _
      linarith [neg_one_le_cos (ρ + s)]) (by
      have := (abs_le.1 ht).1; have e : cos (ρ - s) = cos ρ * cos s + sin ρ * sin s := cos_sub _ _
      linarith [cos_le_one (ρ - s)])
  have rb : cos b = cos ρ * cos s + t := cos_arccos (by
      have := (abs_le.1 ht).1; have e : cos (ρ + s) = cos ρ * cos s - sin ρ * sin s := cos_add _ _
      linarith [neg_one_le_cos (ρ + s)]) (by
      have := (abs_le.1 ht).2; have e : cos (ρ - s) = cos ρ * cos s + sin ρ * sin s := cos_sub _ _
      linarith [cos_le_one (ρ - s)])
  have a0 : 0 ≤ a := arccos_nonneg _
  have b0 : 0 ≤ b := arccos_nonneg _
  have aπ : a ≤ π := arccos_le_pi _
  have bπ : b ≤ π := arccos_le_pi _
  set M := (a + b) / 2 with hM
  set D := (a - b) / 2 with hD
  have hDs : |D| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
  -- the middle of the two diagonals is not nearer than `ρ`
  have hρM : ρ ≤ M := by
    by_contra hc
    push Not at hc
    have hM0 : 0 ≤ M := by linarith
    have c1 : cos ρ < cos M := cos_lt_cos_of_nonneg_of_le_pi hM0 (by linarith) hc
    have c2 : cos s ≤ cos D := by rw [← cos_abs D]; exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg D) (by linarith) hDs
    have c3 : cos M * cos D = cos ρ * cos s := by
      have e1 : cos a = cos M * cos D - sin M * sin D := by rw [← cos_add]; congr 1; ring
      have e2 : cos b = cos M * cos D + sin M * sin D := by rw [← cos_sub]; congr 1; ring
      linarith
    have p1 : 0 ≤ cos ρ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
    rcases (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h3 : 0 ≤ cos s).eq_or_lt with hz | hpos
    · -- `s = π/2`: then the two diagonals add to `π`
      have hs : s = π / 2 := by
        by_contra hne
        exact absurd hz.symm (cos_pos_of_mem_Ioo ⟨by linarith, lt_of_le_of_ne h3 hne⟩).ne'
      have e3 : cos b = cos (π - a) := by rw [cos_pi_sub, ra, rb, ← hz]; ring
      have e4 : b = π - a := injOn_cos ⟨b0, bπ⟩ ⟨by linarith, by linarith⟩ e3
      rw [hM, e4] at hc; linarith
    · have : cos ρ * cos s < cos M * cos D := by
        calc cos ρ * cos s < cos M * cos s := mul_lt_mul_of_pos_right c1 hpos
          _ ≤ _ := mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
  have g1 := climbs cF he hm h0 hρM (by linarith : M ≤ π)
  have g2 := hm M D (hDs.trans (by linarith))
  rw [show M + D = a by ring, show M - D = b by ring] at g2
  have g3 : K * (a ^ 2 + b ^ 2) ≤ K * (2 * ρ ^ 2 + 2 * s ^ 2 - 2 / 3 * ((sin ρ * sin s) ^ 2 - t ^ 2)) := mul_le_mul_of_nonneg_left hfp hK
  have g4 : M ^ 2 + D ^ 2 = (a ^ 2 + b ^ 2) / 2 := by ring
  nlinarith

end Line

/-! ### The weight of a plaquette -/

/-- The square of the cross product of the vector parts. -/
def cross (g h : SUN 2) : ℝ := (1 - c0 g ^ 2) * (1 - c0 h ^ 2) - (c1 g * c1 h + c2 g * c2 h + c3 g * c3 h) ^ 2

/-- It is a sum of squares. -/
lemma cross_eq (g h : SUN 2) : cross g h = (c2 g * c3 h - c3 g * c2 h) ^ 2 + (c3 g * c1 h - c1 g * c3 h) ^ 2 + (c1 g * c2 h - c2 g * c1 h) ^ 2 := by
  have hg := sum_sq g
  have hh := sum_sq h
  unfold cross
  rw [show 1 - c0 g ^ 2 = c1 g ^ 2 + c2 g ^ 2 + c3 g ^ 2 by linarith, show 1 - c0 h ^ 2 = c1 h ^ 2 + c2 h ^ 2 + c3 h ^ 2 by linarith]
  ring

lemma cross_nonneg (g h : SUN 2) : 0 ≤ cross g h := by rw [cross_eq]; positivity

/-- **Where the two commute nothing is gained**, as for light. -/
theorem cross_commute {g h : SUN 2} (hc : g * h = h * g) : cross g h = 0 := by
  have e1 := congrArg c1 hc
  have e2 := congrArg c2 hc
  have e3 := congrArg c3 hc
  rw [c1_mul, c1_mul] at e1
  rw [c2_mul, c2_mul] at e2
  rw [c3_mul, c3_mul] at e3
  rw [cross_eq, show c2 g * c3 h - c3 g * c2 h = 0 by linarith, show c3 g * c1 h - c1 g * c3 h = 0 by linarith, show c1 g * c2 h - c2 g * c1 h = 0 by linarith]
  ring

lemma cos_angle (g : SUN 2) : cos (classAngle g) = c0 g := by rw [RH.MigdalJoin.cos_classAngle, RH.SharedLink.halfReTr_eq]

lemma sin_angle_sq (g : SUN 2) : sin (classAngle g) ^ 2 = 1 - c0 g ^ 2 := by rw [sin_sq, cos_angle]

lemma rot_add (r s : ℝ) : rot ax1 (r + s) = rot ax1 r * rot ax1 s := by
  apply sun2_ext <;> simp [c0_mul, c1_mul, c2_mul, c3_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax1, cos_add, sin_add] <;> ring

lemma rot_neg (r : ℝ) : rot ax1 (-r) = (rot ax1 r)⁻¹ := by
  apply sun2_ext <;> simp [c0_inv, c1_inv, c2_inv, c3_inv, c0_rot, c1_rot, c2_rot, c3_rot, ax1]

lemma rot_eq {r r' : ℝ} (hc : cos r = cos r') (hs : sin r = sin r') : rot ax1 r = rot ax1 r' := by
  apply sun2_ext <;> simp [c0_rot, c1_rot, c2_rot, c3_rot, hc, hs]

lemma cartan_rot (r : ℝ) : cartan r = rot ax1 r := by
  apply sun2_ext
  · show ((cartan r).1 0 0).re = _
    rw [YMCentre.Toy2D.cartan_zero_zero, c0_rot]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · show ((cartan r).1 0 0).im = _
    rw [YMCentre.Toy2D.cartan_zero_zero, c1_rot]; simp [ax1, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · show ((cartan r).1 1 0).re = _
    rw [YMCentre.Toy2D.cartan_one_zero, c2_rot]; simp [ax1]
  · show ((cartan r).1 1 0).im = _
    rw [YMCentre.Toy2D.cartan_one_zero, c3_rot]; simp [ax1]

lemma angle_rot {s : ℝ} (hs : |s| ≤ π) : classAngle (rot ax1 s) = |s| := by
  show arccos (halfReTr (rot ax1 s)) = |s|
  rw [RH.SharedLink.halfReTr_eq, c0_rot, ← cos_abs, arccos_cos (abs_nonneg s) hs]

/-- A weight sees the angle alone. -/
lemma weight_angle (ω : PlaqWeight 2) (g : SUN 2) : ω.w (rot ax1 (classAngle g)) = ω.w g := by
  obtain ⟨P, θ, hg⟩ := exists_conj_cartan g
  have e1 : ω.w g = ω.w (rot ax1 θ) := by rw [hg, ω.conj, cartan_rot]
  have e2 : cos (classAngle g) = cos θ := by rw [hg, angle_conj, RH.MigdalJoin.cos_classAngle, halfReTr_cartan]
  rw [e1]
  obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 e2
  · congr 1
    refine rot_eq e2 ?_
    rw [hk, show 2 * (k : ℝ) * π + classAngle g = classAngle g + k * (2 * π) by ring, sin_add_int_mul_two_pi]
  · rw [← ω.inv, ← rot_neg]
    congr 1
    refine rot_eq (by rw [cos_neg, e2]) ?_
    rw [hk, show 2 * (k : ℝ) * π - classAngle g = -classAngle g + k * (2 * π) by ring, sin_add_int_mul_two_pi]

lemma continuous_rot1 : Continuous fun r : ℝ => rot ax1 r := by
  have h : (fun r : ℝ => rot ax1 r) = fun r => cartan r := funext fun r => (cartan_rot r).symm
  rw [h]
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- `Peak` along the circle of turns about one axis. -/
lemma peak_line {K : ℝ} {ω : PlaqWeight 2} (hP : Peak K ω) (r s : ℝ) (hs : |s| ≤ π) :
    -(K * s ^ 2) ≤ log (ω.w (rot ax1 (r + s))) + log (ω.w (rot ax1 (r - s))) - 2 * log (ω.w (rot ax1 r)) := by
  have h := hP (rot ax1 r) (rot ax1 s)
  rw [angle_rot hs, sq_abs, ← rot_neg, ← rot_add, ← rot_add, ← sub_eq_add_neg] at h
  have p0 := ω.w_pos (rot ax1 r)
  have p1 := ω.w_pos (rot ax1 (r + s))
  have p2 := ω.w_pos (rot ax1 (r - s))
  have h1 := log_le_log (by positivity) h
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul p1.ne' p2.ne', log_pow] at h1
  push_cast at h1; linarith

/-- **Moves to the side cost less**: by `K/3` times the square of the cross product. -/
theorem sideways {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) (g h : SUN 2) (hs : classAngle h ≤ π / 2) :
    -(K * classAngle h ^ 2) + K / 3 * cross g h ≤ log (ω.w (g * h)) + log (ω.w (g * h⁻¹)) - 2 * log (ω.w g) := by
  set t := c1 g * c1 h + c2 g * c2 h + c3 g * c3 h with ht
  have e1 : c0 (g * h) = c0 g * c0 h - t := by rw [c0_mul, ht]; ring
  have e2 : c0 (g * h⁻¹) = c0 g * c0 h + t := by rw [c0_mul, c0_inv, c1_inv, c2_inv, c3_inv, ht]; ring
  have s0 := angle_nonneg h
  have sg : 0 ≤ sin (classAngle g) := sin_nonneg_of_nonneg_of_le_pi (angle_nonneg g) (angle_le_pi g)
  have sh : 0 ≤ sin (classAngle h) := sin_nonneg_of_nonneg_of_le_pi s0 (angle_le_pi h)
  have hT : (sin (classAngle g) * sin (classAngle h)) ^ 2 = (1 - c0 g ^ 2) * (1 - c0 h ^ 2) := by rw [mul_pow, sin_angle_sq, sin_angle_sq]
  have hX : cross g h = (sin (classAngle g) * sin (classAngle h)) ^ 2 - t ^ 2 := by rw [hT]; rfl
  have habs : |t| ≤ sin (classAngle g) * sin (classAngle h) := abs_le_of_sq_le_sq (by have := cross_nonneg g h; linarith) (mul_nonneg sg sh)
  have ang : ∀ x : SUN 2, classAngle x = arccos (c0 x) := fun x => by rw [← RH.SharedLink.halfReTr_eq]; rfl
  have clog : Continuous fun r => log (ω.w (rot ax1 r)) := (ω.cont.comp continuous_rot1).log fun r => (ω.w_pos _).ne'
  rw [hX]
  rcases le_total (classAngle g) (π / 2) with hg | hg
  · have key := arc_bound (F := fun r => log (ω.w (rot ax1 r))) hK clog (fun r => by simp only [rot_neg, ω.inv]) (peak_line hP) (angle_nonneg g) hg s0 hs habs
    rw [cos_angle, cos_angle, ← e1, ← e2, ← ang, ← ang] at key
    simp only [weight_angle] at key
    exact key
  · have habs' : |t| ≤ sin (π - classAngle g) * sin (classAngle h) := by rwa [sin_pi_sub]
    have key := arc_bound (F := fun r => log (ω.w (rot ax1 (π - r)))) hK (clog.comp (continuous_const.sub continuous_id)) (fun r => by
        show log (ω.w (rot ax1 (π - -r))) = log (ω.w (rot ax1 (π - r)))
        rw [← ω.inv, ← rot_neg]
        congr 2
        refine rot_eq ?_ ?_
        · rw [cos_neg, sub_neg_eq_add, add_comm, cos_add_pi, cos_pi_sub]
        · rw [sin_neg, sub_neg_eq_add, add_comm, sin_add_pi, neg_neg, sin_pi_sub]) (fun r s hs' => by
        have h1 := peak_line hP (π - r) s hs'
        rw [show π - (r + s) = π - r - s by ring, show π - (r - s) = π - r + s by ring]
        linarith) (by linarith [angle_le_pi g] : 0 ≤ π - classAngle g) (by linarith) s0 hs habs'
    rw [cos_pi_sub, sin_pi_sub, cos_angle, cos_angle, show -c0 g * c0 h - t = -(c0 g * c0 h + t) by ring, show -c0 g * c0 h + t = -(c0 g * c0 h - t) by ring,
      ← e1, ← e2, arccos_neg, arccos_neg, ← ang, ← ang] at key
    simp only [sub_sub_cancel, weight_angle] at key
    linarith

end RH.CurvatureBite

end
