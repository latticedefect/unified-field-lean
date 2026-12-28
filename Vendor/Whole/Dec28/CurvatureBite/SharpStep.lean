import Vendor.Whole.Dec28.CurvatureBite.SharpSpread

/-!
# The bite of the curvature, sharp: a quarter of a unit at every unfolding

* `peak_of_small`: a bound on how `log ω` curves over short distances holds over all distances. So only small turns need to be looked at, and nothing is lost to the shape of the sine.
* **`peak_glue_sharp`**: a gluing sends `K` to `K/2 - K/(6(K + 4))`. Both plaquettes' savings are counted, each at its least spread (`least_cross`).
* **`peak_step_sharp`**: a Migdal–Kadanoff step (fourth power, two gluings) sends `K` to `K - K/(4(K + 2))`.
* **`fall_drop`**: along the flow `4K + 8 log K` falls by at least `1` at every step.
* **`steps_sharp`**: so from Wilson's weight at `β ≥ 1` at most `4β + 8 log β + 36` steps reach the region where the gap is proved. The laboratory's count is `4β - 1`.

By hand, not in Lean: for the heat kernel on the three-sphere the bite of a gluing is `1/6` at weak coupling and that of a step `1/4`, so the constants cannot be improved there. ym_gap's `HeatDescent` had the same quarter (its `κ = 1/8` in `c = 2/β`) as an input read off in the laboratory for the flow projected on the heat kernels; here it is proved, for every weight and with no projection.

**What it is not.** A gap of Wilson's theory on the lattice at weak coupling. The step is Migdal and Kadanoff's; its comparison with the true lattice (`OneStepAbove`) is still open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureBite

open Real Set StatementsV3 RH.HurwitzGauge RH.WeakCoupling RH.SharedLink MeasureTheory Filter Topology
open YMCentre.Compactified (halfReTr classAngle)

/-! ### Short distances decide -/

/-- **A bound for small turns is a bound for all turns.** -/
theorem peak_of_small {c δ : ℝ} (hδ : 0 < δ) {ω : PlaqWeight 2} (h : ∀ g k : SUN 2, classAngle k ≤ δ → exp (-(c * classAngle k ^ 2)) * ω.w g ^ 2 ≤ ω.w (g * k) * ω.w (g * k⁻¹)) : Peak c ω := by
  have key : ∀ n : ℕ, ∀ g k : SUN 2, classAngle k ≤ 2 ^ n * δ → exp (-(c * classAngle k ^ 2)) * ω.w g ^ 2 ≤ ω.w (g * k) * ω.w (g * k⁻¹) := by
    intro n
    induction n with
    | zero => intro g k hk; exact h g k (by simpa using hk)
    | succ n ih =>
      intro g H hH
      obtain ⟨k, rfl, ha⟩ := exists_root H
      have hk : classAngle k ≤ 2 ^ n * δ := by rw [ha]; rw [pow_succ] at hH; linarith
      have a1 := ih (g * k) k hk
      have a2 := ih (g * k⁻¹) k hk
      have a3 := ih g k hk
      rw [mul_inv_cancel_right] at a1
      rw [inv_mul_cancel_right] at a2
      rw [show g * (k * k) = g * k * k by group, show g * (k * k)⁻¹ = g * k⁻¹ * k⁻¹ by group]
      set e := exp (-(c * classAngle k ^ 2)) with he
      have e0 : 0 < e := exp_pos _
      have e4 : exp (-(c * classAngle (k * k) ^ 2)) = e ^ 4 := by
        rw [he, ← exp_nat_mul]; congr 1
        rw [show classAngle (k * k) = 2 * classAngle k by linarith]; push_cast; ring
      rw [e4]
      have p := ω.w_pos (g * k)
      have q := ω.w_pos (g * k⁻¹)
      have r := ω.w_pos g
      have P := ω.w_pos (g * k * k)
      have Q := ω.w_pos (g * k⁻¹ * k⁻¹)
      set p' := ω.w (g * k)
      set q' := ω.w (g * k⁻¹)
      set r' := ω.w g
      set P' := ω.w (g * k * k)
      set Q' := ω.w (g * k⁻¹ * k⁻¹)
      have b1 := mul_le_mul a1 a2 (by positivity) (by positivity)
      have b2 := pow_le_pow_left₀ (by positivity) a3 2
      have b3 : e ^ 4 * r' ^ 2 * r' ^ 2 ≤ P' * Q' * r' ^ 2 := by
        calc e ^ 4 * r' ^ 2 * r' ^ 2 = e ^ 2 * (e * r' ^ 2) ^ 2 := by ring
          _ ≤ e ^ 2 * (p' * q') ^ 2 := mul_le_mul_of_nonneg_left b2 (by positivity)
          _ = e * p' ^ 2 * (e * q' ^ 2) := by ring
          _ ≤ _ := b1
          _ = _ := by ring
      exact le_of_mul_le_mul_right b3 (by positivity)
  intro g k
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (π / δ) (by norm_num : (1 : ℝ) < 2)
  exact key n g k ((angle_le_pi k).trans (by rw [div_lt_iff₀ hδ] at hn; exact hn.le))

/-- The bound survives a limit from above. -/
lemma peak_closed {c : ℝ} {ω : PlaqWeight 2} (h : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), Peak (c + ε) ω) : Peak c ω := by
  intro g k
  have t : Tendsto (fun ε : ℝ => exp (-((c + ε) * classAngle k ^ 2)) * ω.w g ^ 2) (𝓝[>] 0) (𝓝 (exp (-(c * classAngle k ^ 2)) * ω.w g ^ 2)) := by
    have ct : Continuous fun ε : ℝ => exp (-((c + ε) * classAngle k ^ 2)) * ω.w g ^ 2 := by fun_prop
    have := (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact le_of_tendsto t (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num)) fun ε hε => h ε hε g k)

/-! ### One gluing -/

/-- What the sideways moves of the two plaquettes save together, per square of the sine. -/
def saved (K : ℝ) : ℝ := K / (3 * (K + 4))

lemma saved_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ saved K := by unfold saved; positivity

lemma saved_le {K : ℝ} (hK : 0 ≤ K) : saved K ≤ 1 / 3 := by
  unfold saved; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- The saving at one link, both plaquettes: half the exponent. -/
def both (K : ℝ) (x h g : SUN 2) : ℝ := K / 6 * cross g (x * h * x⁻¹) + K / 6 * cross (g⁻¹ * x) h

lemma both_nonneg {K : ℝ} (hK : 0 ≤ K) (x h g : SUN 2) : 0 ≤ both K x h g := by
  have := cross_nonneg g (x * h * x⁻¹)
  have := cross_nonneg (g⁻¹ * x) h
  unfold both; positivity

lemma continuous_both (K : ℝ) (x h : SUN 2) : Continuous (both K x h) := by
  have k2 : Continuous fun g : SUN 2 => cross (g⁻¹ * x) h := (continuous_cross h).comp (by fun_prop)
  exact (continuous_const.mul (continuous_cross _)).add (continuous_const.mul k2)

/-- The two plaquettes see the shared link in the same way. -/
lemma other_side (ω : PlaqWeight 2) (x h : SUN 2) : ∫ g, cross (g⁻¹ * x) h * glued ω x g ∂sunHaar 2 = ∫ g, cross g h * glued ω x g ∂sunHaar 2 := by
  have flip : ∀ φ : SUN 2 → ℝ, ∫ g, φ (g⁻¹ * x) ∂sunHaar 2 = ∫ g, φ g ∂sunHaar 2 := fun φ => by
    rw [integral_inv_eq_self (fun g => φ (g * x)), integral_mul_right_eq_self φ x]
  have e : ∀ g : SUN 2, ω.w (x * g⁻¹) = ω.w (g⁻¹ * x) := fun g => by rw [← ω.conj g⁻¹ (x * g⁻¹)]; congr 1; group
  rw [← flip fun g => cross g h * glued ω x g]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  show cross (g⁻¹ * x) h * (ω.w g * ω.w (g⁻¹ * x)) = cross (g⁻¹ * x) h * (ω.w (g⁻¹ * x) * ω.w ((g⁻¹ * x)⁻¹ * x))
  rw [← e (g⁻¹ * x), show x * (g⁻¹ * x)⁻¹ = g by group]; ring

/-- The mean of the saving. -/
lemma mean_both {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) (x h : SUN 2) :
    (convW ω).w x * (1 + saved K * sin (classAngle h) ^ 2) ≤ ∫ g, (1 + both K x h g) * glued ω x g ∂sunHaar 2 := by
  have K4 : 0 < K + 4 := by linarith
  have m1 := least_cross hK hP x (x * h * x⁻¹)
  have m2 := least_cross hK hP x h
  rw [angle_conj] at m1
  rw [← other_side ω x h] at m2
  rw [← convW_glued] at m1 m2
  have cp := continuous_glued ω x
  have k2 : Continuous fun g : SUN 2 => cross (g⁻¹ * x) h := (continuous_cross h).comp (by fun_prop)
  have jc : Integrable (glued ω x) (sunHaar 2) := int_c cp
  have j3 : Integrable (fun g => K / 6 * (cross g (x * h * x⁻¹) * glued ω x g)) (sunHaar 2) := (int_c ((continuous_cross _).mul cp)).const_mul _
  have j4 : Integrable (fun g => K / 6 * (cross (g⁻¹ * x) h * glued ω x g)) (sunHaar 2) := (int_c (k2.mul cp)).const_mul _
  have j5 : Integrable (fun g => K / 6 * (cross g (x * h * x⁻¹) * glued ω x g) + K / 6 * (cross (g⁻¹ * x) h * glued ω x g)) (sunHaar 2) := j3.add j4
  have h0 : ∫ g, (1 + both K x h g) * glued ω x g ∂sunHaar 2 = ∫ g, (glued ω x g + (K / 6 * (cross g (x * h * x⁻¹) * glued ω x g) + K / 6 * (cross (g⁻¹ * x) h * glued ω x g))) ∂sunHaar 2 := by
    congr 1; ext g; unfold both; ring
  rw [h0, integral_add jc j5, integral_add j3 j4, integral_const_mul, integral_const_mul, ← convW_glued]
  set W := (convW ω).w x
  set A := ∫ g, cross g (x * h * x⁻¹) * glued ω x g ∂sunHaar 2
  set B := ∫ g, cross (g⁻¹ * x) h * glued ω x g ∂sunHaar 2
  set q := sin (classAngle h) ^ 2
  have h2 : W * (saved K * q) = K / 6 * (q * W / (K + 4)) + K / 6 * (q * W / (K + 4)) := by unfold saved; field_simp; ring
  have h3 : q * W / (K + 4) ≤ A := by rw [div_le_iff₀ K4]; linarith
  have h4 : q * W / (K + 4) ≤ B := by rw [div_le_iff₀ K4]; linarith
  have h5 : 0 ≤ K / 6 := by positivity
  rw [mul_add, mul_one, h2]
  linarith [mul_le_mul_of_nonneg_left h3 h5, mul_le_mul_of_nonneg_left h4 h5]

/-- `sideways`, out of the logarithm. -/
lemma sideways_exp {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) (g k : SUN 2) (hk : classAngle k ≤ π / 2) :
    ω.w g ^ 2 * exp (2 * (K / 6 * cross g k) - K * classAngle k ^ 2) ≤ ω.w (g * k) * ω.w (g * k⁻¹) := by
  have h1 := sideways hK hP g k hk
  have p0 := ω.w_pos g
  have p1 := ω.w_pos (g * k)
  have p2 := ω.w_pos (g * k⁻¹)
  rw [← log_mul p1.ne' p2.ne'] at h1
  rw [← exp_log (mul_pos p1 p2), ← exp_log (pow_pos p0 2), ← exp_add, exp_le_exp, log_pow]
  push_cast; linarith

/-- At one link: the shifted weights against the weight, with both savings. -/
lemma both_at {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) (x h g : SUN 2) (hs1 : classAngle h ≤ π / 2) :
    (exp (-(K * classAngle h ^ 2)) * ((1 + both K x h g) * glued ω x g)) ^ 2 ≤
      (ω.w (x * h * x⁻¹ * g) * ω.w (g⁻¹ * (x * h))) * (ω.w ((x * h * x⁻¹)⁻¹ * g) * ω.w (g⁻¹ * (x * h⁻¹))) := by
  have hb := sideways_exp hK hP g (x * h * x⁻¹) (by rw [angle_conj]; exact hs1)
  have h1 := sideways_exp hK hP (g⁻¹ * x) h hs1
  rw [angle_conj] at hb
  have hy := both_nonneg hK x h g
  set b := x * h * x⁻¹
  have q1 : ω.w (g * b) = ω.w (b * g) := by rw [← ω.conj b (g * b)]; congr 1; group
  have q2 : ω.w (g * b⁻¹) = ω.w (b⁻¹ * g) := by rw [← ω.conj b⁻¹ (g * b⁻¹)]; congr 1; group
  rw [q1, q2] at hb
  rw [mul_assoc, mul_assoc] at h1
  set s := classAngle h
  set y := both K x h g with hyd
  set E := exp (-(K * s ^ 2)) with hE
  have h2 : 1 + y ≤ exp y := by linarith [add_one_le_exp y]
  have h3 : (1 + y) ^ 2 ≤ exp (2 * y) := by
    rw [two_mul, exp_add, ← sq]; exact pow_le_pow_left₀ (by linarith) h2 2
  have h4 : exp (2 * y) * E ^ 2 = exp (2 * (K / 6 * cross g b) - K * s ^ 2) * exp (2 * (K / 6 * cross (g⁻¹ * x) h) - K * s ^ 2) := by
    rw [hE, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; rw [hyd]; unfold both; push_cast; ring
  calc (E * ((1 + y) * glued ω x g)) ^ 2 = ω.w g ^ 2 * ω.w (g⁻¹ * x) ^ 2 * ((1 + y) ^ 2 * E ^ 2) := by unfold glued; ring
    _ ≤ ω.w g ^ 2 * ω.w (g⁻¹ * x) ^ 2 * (exp (2 * y) * E ^ 2) := by gcongr
    _ = (ω.w g ^ 2 * exp (2 * (K / 6 * cross g b) - K * s ^ 2)) * (ω.w (g⁻¹ * x) ^ 2 * exp (2 * (K / 6 * cross (g⁻¹ * x) h) - K * s ^ 2)) := by rw [h4]; ring
    _ ≤ (ω.w (b * g) * ω.w (b⁻¹ * g)) * (ω.w (g⁻¹ * (x * h)) * ω.w (g⁻¹ * (x * h⁻¹))) :=
        mul_le_mul hb h1 (by positivity) (mul_nonneg (ω.w_pos _).le (ω.w_pos _).le)
    _ = _ := by ring

/-- The glued weight, with its link turned by `b`. -/
lemma turned (ω : PlaqWeight 2) (x h : SUN 2) : (convW ω).w (x * (h * h)) = ∫ g, ω.w (x * h * x⁻¹ * g) * ω.w (g⁻¹ * (x * h)) ∂sunHaar 2 := by
  rw [convW_w, ← integral_mul_left_eq_self (fun g => ω.w g * ω.w (g⁻¹ * (x * (h * h)))) (x * h * x⁻¹)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  show ω.w (x * h * x⁻¹ * g) * ω.w ((x * h * x⁻¹ * g)⁻¹ * (x * (h * h))) = _
  congr 2; group

/-- **The gluing at a turn `h²`, with both savings.** -/
theorem glue_both {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) (x h : SUN 2) (hs1 : classAngle h ≤ π / 2) :
    (exp (-(K * classAngle h ^ 2)) * ((convW ω).w x * (1 + saved K * sin (classAngle h) ^ 2))) ^ 2 ≤ (convW ω).w (x * (h * h)) * (convW ω).w (x * (h * h)⁻¹) := by
  have c1' : ∀ k : SUN 2, Continuous fun g : SUN 2 => ω.w (k * g) := fun k => ω.cont.comp (by fun_prop)
  have c2' : ∀ k : SUN 2, Continuous fun g : SUN 2 => ω.w (g⁻¹ * k) := fun k => ω.cont.comp (by fun_prop)
  have cF : Continuous fun g => exp (-(K * classAngle h ^ 2)) * ((1 + both K x h g) * glued ω x g) := continuous_const.mul ((continuous_const.add (continuous_both K x h)).mul (continuous_glued ω x))
  have hCS := sq_int_le ((c1' (x * h * x⁻¹)).mul (c2' (x * h))) ((c1' (x * h * x⁻¹)⁻¹).mul (c2' (x * h⁻¹))) cF (fun g => mul_pos (ω.w_pos _) (ω.w_pos _)) (fun g => mul_pos (ω.w_pos _) (ω.w_pos _))
    (fun g => mul_nonneg (exp_pos _).le (mul_nonneg (by linarith [both_nonneg hK x h g]) (glued_pos ω x g).le)) (fun g => both_at hK hP x h g hs1)
  have e2 := turned ω x h⁻¹
  rw [show h⁻¹ * h⁻¹ = (h * h)⁻¹ by group, show x * h⁻¹ * x⁻¹ = (x * h * x⁻¹)⁻¹ by group] at e2
  rw [turned, e2]
  refine le_trans (pow_le_pow_left₀ ?_ ?_ 2) hCS
  · have := saved_nonneg hK
    have := (convW ω).w_pos x
    positivity
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mean_both hK hP x h) (exp_pos _).le

/-- The size of a small turn's saving, out of the sine. -/
lemma small_saving {G ε s : ℝ} (hG : 0 ≤ G) (hG1 : G ≤ 1 / 3) (hε : 0 < ε) (hε1 : ε < 1 / 2) (hs : 0 ≤ s) (hs1 : s ^ 2 ≤ ε) : exp ((G - 2 * ε) * s ^ 2) ≤ 1 + G * sin s ^ 2 := by
  have s1 : s ≤ 1 := by nlinarith
  have hsin : s ^ 2 - s ^ 4 / 2 ≤ sin s ^ 2 := by
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h1 := sin_gt_sub_cube h0
      have h2 : 0 ≤ s - s ^ 3 / 6 := by nlinarith [mul_pos h0 h0, sq_nonneg s]
      have h3 := pow_le_pow_left₀ h2 h1.le 2
      nlinarith [pow_nonneg hs 4, pow_nonneg hs 6]
  set v := (G - 2 * ε) * s ^ 2 with hv
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hv1 : |v| ≤ 1 := by
    rw [hv, abs_mul, abs_of_nonneg hs2]
    have : |G - 2 * ε| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have h4 := (abs_le.1 (abs_exp_sub_one_sub_id_le hv1)).2
  have h5 : v ^ 2 ≤ s ^ 4 := by
    have : (G - 2 * ε) ^ 2 ≤ 1 := by nlinarith
    calc v ^ 2 = (G - 2 * ε) ^ 2 * s ^ 4 := by rw [hv]; ring
      _ ≤ 1 * s ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  have h6 : s ^ 4 ≤ ε * s ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsin hG, mul_le_mul_of_nonneg_right hG1 (pow_nonneg hs 4)]

/-- **A gluing, sharp**: `K` goes to `K/2 - K/(6(K + 4))`. -/
theorem peak_glue_sharp {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) : Peak (K / 2 - K / (6 * (K + 4))) (convW ω) := by
  refine peak_closed fun ε hε => ?_
  have hδ : 0 < min (√ε) 1 := lt_min (sqrt_pos.2 hε.1) one_pos
  refine peak_of_small hδ fun x H hH => ?_
  obtain ⟨h, rfl, ha⟩ := exists_root H
  set s := classAngle h with hs
  have hs0 : 0 ≤ s := angle_nonneg h
  have hh : classAngle (h * h) = 2 * s := by linarith
  rw [hh] at hH ⊢
  have hsε : s ^ 2 ≤ ε := by
    have h1 : s ≤ √ε := by linarith [hH.trans (min_le_left _ _)]
    have := pow_le_pow_left₀ hs0 h1 2
    rwa [sq_sqrt hε.1.le] at this
  have hs1 : s ≤ π / 2 := by linarith [hH.trans (min_le_right _ _), pi_gt_three]
  refine le_trans ?_ (glue_both hK hP x h hs1)
  rw [← hs]
  have h1 := small_saving (saved_nonneg hK) (saved_le hK) hε.1 hε.2 hs0 hsε
  have h2 : exp (-((K / 2 - K / (6 * (K + 4)) + ε) * (2 * s) ^ 2)) = (exp (-(K * s ^ 2)) * exp ((saved K - 2 * ε) * s ^ 2)) ^ 2 := by
    rw [← exp_add, ← exp_nat_mul]; congr 1; unfold saved; push_cast; field_simp; ring
  have W0 := (convW ω).w_pos x
  rw [h2]
  calc (exp (-(K * s ^ 2)) * exp ((saved K - 2 * ε) * s ^ 2)) ^ 2 * (convW ω).w x ^ 2 = (exp (-(K * s ^ 2)) * ((convW ω).w x * exp ((saved K - 2 * ε) * s ^ 2))) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-! ### One step and the count -/

/-- Where one step takes the coupling. -/
def fall (K : ℝ) : ℝ := K - K / (4 * (K + 2))

/-- **A step, sharp**: `K` goes to `K - K/(4(K + 2))`, a quarter of a unit at weak coupling. -/
theorem peak_step_sharp {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) : Peak (fall K) (mkStep ω) := by
  have h1 := peak_glue_sharp (by linarith) (peak_pow hP)
  set d := K / (6 * (K + 1)) with hd
  have d0 : 0 ≤ d := by positivity
  have hd1 : d * (6 * (K + 1)) = K := by rw [hd]; field_simp
  have e1 : 4 * K / 2 - 4 * K / (6 * (4 * K + 4)) = 2 * K - d := by rw [hd]; field_simp; ring
  rw [e1] at h1
  have hdK : d ≤ K := by nlinarith
  have h2 := peak_glue_sharp (by linarith) h1
  refine h2.mono ?_
  have D0 : 0 < 2 * K - d + 4 := by linarith
  have e2 : (2 * K - d) / 2 - (2 * K - d) / (6 * (2 * K - d + 4)) - fall K = K / (4 * (K + 2)) - d / 2 - (2 * K - d) / (6 * (2 * K - d + 4)) := by unfold fall; ring
  have e3 : K / (4 * (K + 2)) - d / 2 - (2 * K - d) / (6 * (2 * K - d + 4)) ≤ 0 := by
    have q1 : (2 * K - d) / (6 * (2 * K - d + 4)) = 1 / 6 - 2 / 3 * (1 / (2 * K - d + 4)) := by field_simp; ring
    have q2 : K / (4 * (K + 2)) = 1 / 4 - 1 / (2 * K + 4) := by field_simp; ring
    have q3 : 1 / (2 * K - d + 4) ≤ (1 + d / 4) / (2 * K + 4) := by
      rw [div_le_div_iff₀ D0 (by linarith)]; nlinarith
    have q4 : 1 / 12 + (d / 6) / (2 * K + 4) ≤ d / 2 + (1 / 3) / (2 * K + 4) := by
      rw [← sub_nonneg]
      have : d / 2 + (1 / 3) / (2 * K + 4) - (1 / 12 + (d / 6) / (2 * K + 4)) = (d * (6 * K + 11) - K) / (6 * (2 * K + 4)) := by field_simp; ring
      rw [this]
      exact div_nonneg (by nlinarith) (by linarith)
    have q5 : 2 / 3 * ((1 + d / 4) / (2 * K + 4)) = (2 / 3) / (2 * K + 4) + (d / 6) / (2 * K + 4) := by ring
    have q6 : 1 / (2 * K + 4) = (2 / 3) / (2 * K + 4) + (1 / 3) / (2 * K + 4) := by ring
    rw [q1, q2]
    linarith [mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  linarith

lemma fall_pos {K : ℝ} (hK : 0 < K) : 0 < fall K := by
  have : K / (4 * (K + 2)) < K := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  unfold fall; linarith

/-- The clock of the flow. -/
def clock (K : ℝ) : ℝ := 4 * K + 8 * log K

/-- **The clock falls by at least one at every step.** -/
theorem fall_drop {K : ℝ} (hK : 0 < K) : clock (fall K) ≤ clock K - 1 := by
  have h1 : fall K = K * (1 - 1 / (4 * (K + 2))) := by unfold fall; field_simp
  have p : 0 < 1 - 1 / (4 * (K + 2)) := by
    have : 1 / (4 * (K + 2)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have h2 := log_le_sub_one_of_pos p
  have h3 : 4 * (K * (1 / (4 * (K + 2)))) + 8 * (1 / (4 * (K + 2))) = 1 := by field_simp; ring
  unfold clock
  rw [h1, log_mul hK.ne' p.ne']
  linarith

/-- **Along the flow.** -/
theorem falls {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < fall^[n] β ∧ clock (fall^[n] β) ≤ clock β - n ∧ Peak (fall^[n] β) (mkStep^[n] (wilson 2 hβ.le)) := by
  induction n with
  | zero => exact ⟨hβ, by simp, peak_wilson hβ.le⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨fall_pos h1, ?_, peak_step_sharp h1.le h3⟩
    have := fall_drop h1
    push_cast; linarith

lemma clock_mono {a b : ℝ} (ha : 0 < a) (hab : a < b) : clock a < clock b := by
  unfold clock; linarith [log_lt_log ha hab]

lemma clock_end : -35 ≤ clock (1 / 75) := by
  have h1 : 4 * log 75 ≤ 25 * log 2 := by
    have := log_le_log (by norm_num) (by norm_num : (75 : ℝ) ^ 4 ≤ 2 ^ 25)
    rw [log_pow, log_pow] at this; push_cast at this; exact this
  have h2 := log_two_lt_d9
  unfold clock
  rw [one_div, log_inv]; linarith

/-- **The unfoldings, counted**: from Wilson's weight at `β ≥ 1` at most `4β + 8 log β + 36` steps reach the region where the gap is proved. -/
theorem steps_sharp {β : ℝ} (hβ : 1 ≤ β) : (blockSteps (by linarith : 0 ≤ β) : ℝ) ≤ 4 * β + 8 * log β + 36 := by
  classical
  have b0 : 0 < β := by linarith
  set n := ⌈clock β + 35⌉₊ with hn
  have hc : 0 ≤ clock β + 35 := by unfold clock; linarith [log_nonneg hβ]
  obtain ⟨h1, h2, h3⟩ := falls b0 n
  have h4 : fall^[n] β ≤ 1 / 75 := by
    by_contra hx
    push Not at hx
    have := clock_mono (by norm_num) hx
    linarith [clock_end, Nat.le_ceil (clock β + 35)]
  have h5 : 1 / 75 * π ^ 2 < log (15 / 13) := by
    have a1 : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
    have a2 : 2 / 15 ≤ log (15 / 13) := by
      have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 15 / 13); norm_num at this; linarith
    linarith
  have h6 : blockSteps b0.le ≤ n := Nat.find_min' _ (entered_of_peak (by norm_num) h5 (h3.mono h4))
  have h7 : (blockSteps b0.le : ℝ) ≤ n := by exact_mod_cast h6
  have h8 := Nat.ceil_lt_add_one hc
  rw [← hn] at h8
  unfold clock at h8
  linarith

/-- **After that many unfoldings the theory has a gap, the same for every volume.** -/
theorem gap_after_sharp {β : ℝ} (hβ : 1 ≤ β) : ∃ k : ℕ, (k : ℝ) ≤ 4 * β + 8 * log β + 36 ∧ UniformGapW (renorm (mkStep^[k] (wilson 2 (by linarith : 0 ≤ β)))) :=
  ⟨_, steps_sharp hβ, uniformGapW_of_entered (entered_blockSteps _)⟩

end RH.CurvatureBite

end
