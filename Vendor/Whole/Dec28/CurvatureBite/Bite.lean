import Vendor.Whole.Dec28.CurvatureBite.Spread
import Vendor.Whole.Dec25.WeakCoupling.BlockGap

/-!
# The curvature takes a fixed bite out of the coupling at every gluing

`BlockFlow.peak_conv` has: a gluing sends `K` to `(K/2)(1 - gain K)`, with a `gain` of the size `e^{-2π² K}`, so at weak coupling almost nothing. Here the gain is taken from the curvature.

* `share K κ`: `(K/6)(4/π²) sin² κ · e/(1 + e)`, `e = e^{-Kκ²}`: what the sideways moves save, on the average over the glued link.
* **`peak_glue`**: a gluing sends `K` to `K/2 - share/(2(1 + share π²/4))`, for every `κ` in `[0, π]`.
* **`bite`**, **`peak_bite`**: with `κ² = 1/max K 1` that is at least `min K 1/240`, whatever `K` is.
* **`peak_step`**: so one Migdal–Kadanoff step sends `K` to at most `K - min K 1/160`. The coupling falls by a fixed amount at every step until it is `1`, and by a fixed share after that.
* **`coupling_falls`**, **`steps_linear`**, `gap_after`: so from Wilson's weight at `β` at most `160 β + 801` steps reach the region where the gap is proved. The tree's bound was exponential in `β` (`blockSteps_le_exp`); by hand and in the laboratory the count is `4β - 1`.

**What it is not.** A gap of Wilson's theory on the lattice at weak coupling. The step is Migdal and Kadanoff's, exact in two dimensions and an approximation in four; the comparison of one step with the true lattice (`OneStepAbove`) is still open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureBite

open Real Set StatementsV3 RH.HurwitzGauge RH.WeakCoupling RH.SharedLink MeasureTheory
open YMCentre.Compactified (halfReTr classAngle)

/-- What the sideways moves save, per square of the angle. -/
def share (K κ : ℝ) : ℝ := K / 6 * (4 / π ^ 2) * (sin κ ^ 2 * (exp (-(K * κ ^ 2)) / (1 + exp (-(K * κ ^ 2)))))

lemma share_nonneg {K : ℝ} (hK : 0 ≤ K) (κ : ℝ) : 0 ≤ share K κ := by unfold share; positivity

lemma convW_glued (ω : PlaqWeight 2) (x : SUN 2) : (convW ω).w x = ∫ g, glued ω x g ∂sunHaar 2 := rfl

/-- The gluing where the turn lies along the first axis. -/
lemma glue_aligned {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ π) (x h : SUN 2) (hs1 : classAngle h ≤ π / 2) {θ : ℝ} (hal : x * h * x⁻¹ = rot ax1 θ) :
    exp (-((2 * K - 2 * share K κ / (1 + share K κ * (π ^ 2 / 4))) * classAngle h ^ 2)) * (convW ω).w x ^ 2 ≤ (convW ω).w (x * (h * h)) * (convW ω).w (x * (h * h)⁻¹) := by
  set s := classAngle h with hs
  have hs0 : 0 ≤ s := angle_nonneg h
  set b := x * h * x⁻¹ with hb
  have hbs : classAngle b = s := by rw [hb, angle_conj]
  have c1' : ∀ k : SUN 2, Continuous fun g : SUN 2 => ω.w (k * g) := fun k => ω.cont.comp (by fun_prop)
  have c2' : ∀ k : SUN 2, Continuous fun g : SUN 2 => ω.w (g⁻¹ * k) := fun k => ω.cont.comp (by fun_prop)
  have e1 : (convW ω).w (x * (h * h)) = ∫ g, ω.w (b * g) * ω.w (g⁻¹ * (x * h)) ∂sunHaar 2 := by
    rw [convW_w, ← integral_mul_left_eq_self (fun g => ω.w g * ω.w (g⁻¹ * (x * (h * h)))) b]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show ω.w (b * g) * ω.w ((b * g)⁻¹ * (x * (h * h))) = _
    rw [hb]; congr 2; group
  have e2 : (convW ω).w (x * (h * h)⁻¹) = ∫ g, ω.w (b⁻¹ * g) * ω.w (g⁻¹ * (x * h⁻¹)) ∂sunHaar 2 := by
    rw [convW_w, ← integral_mul_left_eq_self (fun g => ω.w g * ω.w (g⁻¹ * (x * (h * h)⁻¹))) b⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show ω.w (b⁻¹ * g) * ω.w ((b⁻¹ * g)⁻¹ * (x * (h * h)⁻¹)) = _
    rw [hb]; congr 2; group
  -- the pointwise gain
  set y : SUN 2 → ℝ := fun g => K / 6 * (sin s ^ 2 * aside g) with hy
  have hy0 : ∀ g, 0 ≤ y g := fun g => by have := aside_nonneg g; simp only [hy]; positivity
  have hcr : ∀ g, cross g b = sin s ^ 2 * aside g := fun g => by
    have h1 : c2 b = 0 ∧ c3 b = 0 ∧ c0 b = cos θ ∧ c1 b = sin θ := by rw [hal]; simp [c0_rot, c1_rot, c2_rot, c3_rot, ax1]
    have h2 : sin s ^ 2 = sin θ ^ 2 := by rw [← hbs, sin_angle_sq, h1.2.2.1, sin_sq]
    rw [cross_eq, h1.1, h1.2.1, h1.2.2.2, h2]; unfold aside; ring
  have hb1 : ∀ g, ω.w g ^ 2 * exp (2 * y g - K * s ^ 2) ≤ ω.w (b * g) * ω.w (b⁻¹ * g) := fun g => by
    have h1 := sideways hK hP g b (by rw [hbs]; exact hs1)
    have q1 : ω.w (g * b) = ω.w (b * g) := by rw [← ω.conj b (g * b)]; congr 1; group
    have q2 : ω.w (g * b⁻¹) = ω.w (b⁻¹ * g) := by rw [← ω.conj b⁻¹ (g * b⁻¹)]; congr 1; group
    have p0 := ω.w_pos g
    have p1 := ω.w_pos (b * g)
    have p2 := ω.w_pos (b⁻¹ * g)
    rw [hbs, hcr, q1, q2, ← log_mul p1.ne' p2.ne'] at h1
    rw [← exp_log (mul_pos p1 p2), ← exp_log (pow_pos p0 2), ← exp_add, exp_le_exp, log_pow]
    simp only [hy]; push_cast; linarith
  -- the lower bound of the product
  set W := (convW ω).w x with hW
  have hW0 : 0 < W := (convW ω).w_pos x
  set E := exp (-(K * s ^ 2)) with hE
  have hE0 : 0 < E := exp_pos _
  have cp := continuous_glued ω x
  have cy : Continuous y := continuous_const.mul (continuous_const.mul continuous_aside)
  set F : SUN 2 → ℝ := fun g => E * ((1 + y g) * glued ω x g) with hF
  have cF : Continuous F := continuous_const.mul ((continuous_const.add cy).mul cp)
  have hF2 : ∀ g, F g ^ 2 ≤ (ω.w (b * g) * ω.w (g⁻¹ * (x * h))) * (ω.w (b⁻¹ * g) * ω.w (g⁻¹ * (x * h⁻¹))) := fun g => by
    have h1 := hP (g⁻¹ * x) h
    rw [← hs, mul_assoc, mul_assoc] at h1
    have h2 : 1 + y g ≤ exp (y g) := by linarith [add_one_le_exp (y g)]
    have h3 : (1 + y g) ^ 2 ≤ exp (2 * y g) := by
      rw [two_mul, exp_add, ← sq]; exact pow_le_pow_left₀ (by linarith [hy0 g]) h2 2
    have h4 : exp (2 * y g - K * s ^ 2) = exp (2 * y g) * E := by rw [hE, ← exp_add]; congr 1
    calc F g ^ 2 = (ω.w g ^ 2 * ((1 + y g) ^ 2 * E)) * (E * ω.w (g⁻¹ * x) ^ 2) := by simp only [hF, glued]; ring
      _ ≤ (ω.w g ^ 2 * exp (2 * y g - K * s ^ 2)) * (ω.w (g⁻¹ * (x * h)) * ω.w (g⁻¹ * (x * h⁻¹))) := by
          refine mul_le_mul ?_ h1 (by positivity) (by positivity)
          rw [h4]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hE0.le) (sq_nonneg _)
      _ ≤ (ω.w (b * g) * ω.w (b⁻¹ * g)) * (ω.w (g⁻¹ * (x * h)) * ω.w (g⁻¹ * (x * h⁻¹))) :=
          mul_le_mul_of_nonneg_right (hb1 g) (mul_nonneg (ω.w_pos _).le (ω.w_pos _).le)
      _ = _ := by ring
  have hCS : (∫ g, F g ∂sunHaar 2) ^ 2 ≤ (∫ g, ω.w (b * g) * ω.w (g⁻¹ * (x * h)) ∂sunHaar 2) * ∫ g, ω.w (b⁻¹ * g) * ω.w (g⁻¹ * (x * h⁻¹)) ∂sunHaar 2 := sq_int_le ((c1' b).mul (c2' (x * h))) ((c1' b⁻¹).mul (c2' (x * h⁻¹))) cF (fun g => mul_pos (ω.w_pos _) (ω.w_pos _)) (fun g => mul_pos (ω.w_pos _) (ω.w_pos _))
    (fun g => mul_nonneg hE0.le (mul_nonneg (by linarith [hy0 g]) (glued_pos ω x g).le)) hF2
  rw [← e1, ← e2] at hCS
  -- the mean of the gain
  set e := exp (-(K * κ ^ 2)) with he
  have he0 : 0 < e := exp_pos _
  set σ := sin κ ^ 2 * (e / (1 + e)) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hsp : σ * W ≤ ∫ g, aside g * glued ω x g ∂sunHaar 2 := by
    have h1 := spread hP x hκ0 hκ1
    rw [← convW_glued, ← hW, ← he] at h1
    rw [hσ, show sin κ ^ 2 * (e / (1 + e)) * W = sin κ ^ 2 * e * W / (1 + e) by ring, div_le_iff₀ (by positivity)]
    linarith
  set S := share K κ with hS
  have hS0 : 0 ≤ S := share_nonneg hK κ
  have hsin : 4 / π ^ 2 * s ^ 2 ≤ sin s ^ 2 := by
    have h1 := mul_le_sin hs0 hs1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    calc _ = (2 / π * s) ^ 2 := by ring
      _ ≤ _ := h2
  have hFI : E * (W * (1 + S * s ^ 2)) ≤ ∫ g, F g ∂sunHaar 2 := by
    have jc : Integrable (glued ω x) (sunHaar 2) := int_c cp
    have jy : Integrable (fun g => y g * glued ω x g) (sunHaar 2) := int_c (cy.mul cp)
    have h1 : ∫ g, F g ∂sunHaar 2 = E * (W + ∫ g, y g * glued ω x g ∂sunHaar 2) := by
      simp only [hF]
      rw [integral_const_mul]
      congr 1
      rw [hW, convW_glued, ← integral_add jc jy]
      congr 1; ext g; ring
    have h2 : ∫ g, y g * glued ω x g ∂sunHaar 2 = K / 6 * sin s ^ 2 * ∫ g, aside g * glued ω x g ∂sunHaar 2 := by
      rw [← integral_const_mul]; congr 1; ext g; simp only [hy]; ring
    have h3 : W * (S * s ^ 2) ≤ K / 6 * sin s ^ 2 * ∫ g, aside g * glued ω x g ∂sunHaar 2 := by
      calc W * (S * s ^ 2) = K / 6 * (4 / π ^ 2 * s ^ 2) * (σ * W) := by rw [hS, share, hσ, he]; ring
        _ ≤ K / 6 * sin s ^ 2 * (σ * W) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin (by positivity)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hsp (by positivity)
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (by linarith) hE0.le
  have h5 : (E * (W * (1 + S * s ^ 2))) ^ 2 ≤ (convW ω).w (x * (h * h)) * (convW ω).w (x * (h * h)⁻¹) := (pow_le_pow_left₀ (by positivity) hFI 2).trans hCS
  refine le_trans ?_ h5
  -- `1 + u ≥ e^{u/(1+U)}`
  set u := S * s ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  set V := S * (π ^ 2 / 4) with hV
  have hV0 : 0 ≤ V := by positivity
  have huV : u ≤ V := mul_le_mul_of_nonneg_left (by have := pow_le_pow_left₀ hs0 hs1 2; linarith) hS0
  have h9 : exp (u / (1 + V)) ≤ 1 + u := by
    have h10 : u / (1 + V) ≤ u / (1 + u) := div_le_div_of_nonneg_left hu0 (by linarith) (by linarith)
    have h11 : 1 - u / (1 + u) = (1 + u)⁻¹ := by field_simp; ring
    have h12 := add_one_le_exp (-(u / (1 + u)))
    have h13 : (1 + u)⁻¹ ≤ exp (-(u / (1 + u))) := by linarith
    rw [exp_neg] at h13
    exact (exp_le_exp.2 h10).trans ((inv_le_inv₀ (by linarith) (exp_pos _)).1 h13)
  have hexp : exp (-((2 * K - 2 * S / (1 + V)) * s ^ 2)) = (E * exp (u / (1 + V))) ^ 2 := by
    rw [hE, ← exp_add, ← exp_nat_mul]
    congr 1
    push_cast; rw [hu]; ring
  rw [hexp]
  calc (E * exp (u / (1 + V))) ^ 2 * W ^ 2 = (E * (W * exp (u / (1 + V)))) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 hW0.le) hE0.le) 2

/-- **A gluing takes more than half of the coupling**, by what the curvature saves. -/
theorem peak_glue {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ π) :
    Peak (K / 2 - share K κ / (2 * (1 + share K κ * (π ^ 2 / 4)))) (convW ω) := by
  intro x H
  obtain ⟨h, rfl, hang⟩ := exists_root H
  obtain ⟨P, θ, hd⟩ := YMCentre.Toy2D.exists_conj_cartan (x * h * x⁻¹)
  rw [cartan_rot] at hd
  -- turn everything so that the axis is the first one
  have cj : ∀ z : SUN 2, (convW ω).w (P⁻¹ * z * P) = (convW ω).w z := fun z => by
    have := (convW ω).conj P⁻¹ z; rwa [inv_inv] at this
  have ah : classAngle (P⁻¹ * h * P) = classAngle h := by have := angle_conj P⁻¹ h; rwa [inv_inv] at this
  have hs1 : classAngle h ≤ π / 2 := by linarith [angle_le_pi (h * h)]
  have key := glue_aligned hK hP hκ0 hκ1 (P⁻¹ * x * P) (P⁻¹ * h * P) (by rw [ah]; exact hs1) (θ := θ) (by
    rw [show P⁻¹ * x * P * (P⁻¹ * h * P) * (P⁻¹ * x * P)⁻¹ = P⁻¹ * (x * h * x⁻¹) * P by group, hd]; group)
  rw [ah, show P⁻¹ * x * P * (P⁻¹ * h * P * (P⁻¹ * h * P)) = P⁻¹ * (x * (h * h)) * P by group,
    show P⁻¹ * x * P * (P⁻¹ * h * P * (P⁻¹ * h * P))⁻¹ = P⁻¹ * (x * (h * h)⁻¹) * P by group, cj, cj, cj] at key
  refine le_trans (le_of_eq ?_) key
  congr 2
  have h1 : 1 + share K κ * (π ^ 2 / 4) ≠ 0 := by have := share_nonneg hK κ; positivity
  rw [show classAngle (h * h) = 2 * classAngle h by linarith]
  field_simp

/-! ### The size of the bite -/

lemma share_bounds {K : ℝ} (hK : 0 ≤ K) : min K 1 * (3 / 320) ≤ share K (1 / √(max K 1)) ∧ share K (1 / √(max K 1)) * (π ^ 2 / 4) ≤ 1 / 12 := by
  set m := max K 1 with hm
  have m1 : 1 ≤ m := le_max_right _ _
  have hs : 1 ≤ √m := one_le_sqrt.2 m1
  have hs0 : 0 < √m := by linarith
  have hsq : √m ^ 2 = m := sq_sqrt (by linarith)
  set κ := 1 / √m with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ ≤ 1 := by rw [hκ, div_le_one hs0]; exact hs
  have k2 : κ ^ 2 = 1 / m := by rw [hκ, div_pow, one_pow, hsq]
  have hmin : min K 1 * m = K := by
    rcases le_total K 1 with h | h
    · rw [hm, min_eq_left h, max_eq_right h, mul_one]
    · rw [hm, min_eq_right h, max_eq_left h, one_mul]
  have hKk : K * κ ^ 2 = min K 1 := by rw [k2]; field_simp; linarith
  have hmin0 : 0 ≤ min K 1 := le_min hK zero_le_one
  have hmin1 : min K 1 ≤ 1 := min_le_right _ _
  -- the sine
  have s1 : 3 / 4 * κ ≤ sin κ := by
    have h := sin_gt_sub_cube k0
    have : κ ^ 3 ≤ κ := by nlinarith [mul_pos k0 k0]
    linarith
  have s2 : sin κ ≤ κ := sin_le k0.le
  have s3 : 9 / 16 * κ ^ 2 ≤ sin κ ^ 2 := by have := pow_le_pow_left₀ (by positivity) s1 2; linarith [this, show (3 / 4 * κ) ^ 2 = 9 / 16 * κ ^ 2 by ring]
  have s4 : sin κ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (le_trans (by positivity) s1) s2 2
  -- the exponential
  set e := exp (-(K * κ ^ 2)) with he
  have e0 : 0 < e := exp_pos _
  have e1 : 1 / 3 ≤ e := by
    have h1 : exp (-1) ≤ e := exp_le_exp.2 (by rw [hKk]; linarith)
    have h2 : (1 : ℝ) / 3 ≤ exp (-1) := by
      rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos 1) (by linarith [exp_one_lt_d9])
    linarith
  have e2 : e ≤ 1 := exp_le_one_iff.2 (by rw [hKk]; linarith)
  have f1 : 1 / 4 ≤ e / (1 + e) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have f2 : e / (1 + e) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have p1 : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have p2 : 2 / 5 ≤ 4 / π ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  constructor
  · calc min K 1 * (3 / 320) = K / 6 * (2 / 5) * (9 / 16 * κ ^ 2 * (1 / 4)) := by rw [← hKk]; ring
      _ ≤ K / 6 * (4 / π ^ 2) * (sin κ ^ 2 * (e / (1 + e))) := by gcongr
      _ = _ := rfl
  · calc share K κ * (π ^ 2 / 4) = K / 6 * (sin κ ^ 2 * (e / (1 + e))) := by unfold share; rw [← he]; field_simp
      _ ≤ K / 6 * (κ ^ 2 * (1 / 2)) := by gcongr
      _ = min K 1 / 12 := by rw [← hKk]; ring
      _ ≤ 1 / 12 := by linarith

/-- **The bite of one gluing**: at least `1/240` of the coupling's unit at every `K ≥ 1`, however large. -/
theorem peak_bite {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) : Peak (K / 2 - min K 1 / 240) (convW ω) := by
  have m1 : 1 ≤ max K 1 := le_max_right _ _
  have hs : 1 ≤ √(max K 1) := one_le_sqrt.2 m1
  have k1 : 1 / √(max K 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs
  refine (peak_glue hK hP (κ := 1 / √(max K 1)) (by positivity) (k1.trans (by linarith [pi_gt_three]))).mono ?_
  obtain ⟨h1, h2⟩ := share_bounds hK
  have h0 := share_nonneg hK (1 / √(max K 1))
  set S := share K (1 / √(max K 1))
  have h3 : min K 1 / 240 ≤ S / (2 * (1 + S * (π ^ 2 / 4))) := by
    rw [le_div_iff₀ (by positivity)]
    have hm : 0 ≤ min K 1 := le_min hK zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h2 hm]
  linarith

/-- **One step takes a fixed bite**: `K` goes to at most `K - min K 1/160`. -/
theorem peak_step {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) : Peak (K - min K 1 / 160) (mkStep ω) := by
  have h1 := peak_bite (by linarith) (peak_pow hP)
  have a1 : min K 1 ≤ min (4 * K) 1 := min_le_min_right 1 (by linarith)
  have a2 : min (4 * K) 1 ≤ 4 * K := min_le_left _ _
  have a3 : K ≤ 4 * K / 2 - min (4 * K) 1 / 240 := by linarith
  have h2 := peak_bite (hK.trans a3) h1
  refine h2.mono ?_
  have a4 : min K 1 ≤ min (4 * K / 2 - min (4 * K) 1 / 240) 1 := min_le_min_right 1 a3
  linarith

/-! ### The count -/

/-- **The coupling falls by at least `1/160` at every step until it is `1`.** -/
theorem coupling_falls {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : Peak (max (β - n / 160) 1) (mkStep^[n] (wilson 2 hβ)) := by
  induction n with
  | zero => exact (peak_wilson hβ).mono (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : 1 ≤ max (β - n / 160) 1 := le_max_right _ _
    refine (peak_step (by linarith) ih).mono ?_
    rw [min_eq_right h1]
    push_cast
    rcases le_total (β - n / 160) 1 with h | h
    · rw [max_eq_right h]; exact le_trans (by norm_num) (le_max_right _ _)
    · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)

lemma falls_after {ω : PlaqWeight 2} (h : Peak 1 ω) (n : ℕ) : Peak ((159 / 160) ^ n) (mkStep^[n] ω) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h0 : (0 : ℝ) ≤ (159 / 160) ^ n := by positivity
    have h1 : ((159 : ℝ) / 160) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (peak_step h0 ih).mono (le_of_eq ?_)
    rw [min_eq_left h1, pow_succ]; ring

lemma small_enough : ((159 : ℝ) / 160) ^ 800 * π ^ 2 < log (15 / 13) := by
  have h1 : ((159 : ℝ) / 160) ^ 800 ≤ exp (-5) := by
    have h : (159 : ℝ) / 160 ≤ exp (-(1 / 160)) := by linarith [add_one_le_exp (-(1 / 160 : ℝ))]
    calc ((159 : ℝ) / 160) ^ 800 ≤ exp (-(1 / 160)) ^ 800 := pow_le_pow_left₀ (by norm_num) h _
      _ = exp (-5) := by rw [← exp_nat_mul]; norm_num
  have h2 : exp (-5) ≤ 1 / 80 := by
    have h3 : (80 : ℝ) ≤ exp 5 := by
      have h4 : (2.7 : ℝ) ^ 5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 5
      rw [← exp_nat_mul] at h4
      norm_num at h4 ⊢; linarith
    rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) h3
  have h5 : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have h6 : 2 / 15 ≤ log (15 / 13) := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 15 / 13); norm_num at this; linarith
  calc ((159 : ℝ) / 160) ^ 800 * π ^ 2 ≤ 1 / 80 * 10 := mul_le_mul (h1.trans h2) h5 (by positivity) (by norm_num)
    _ < log (15 / 13) := by linarith

/-- **The unfoldings are counted by the coupling**: from Wilson's weight at `β` at most `160 β + 801` steps reach the region where the gap is proved. The bound in the tree was exponential in `β`. -/
theorem steps_linear {β : ℝ} (hβ : 0 ≤ β) : blockSteps hβ ≤ ⌈160 * β⌉₊ + 800 := by
  classical
  have h1 := coupling_falls hβ ⌈160 * β⌉₊
  have h2 : max (β - ⌈160 * β⌉₊ / 160) 1 = 1 := max_eq_right (by have := Nat.le_ceil (160 * β); linarith)
  rw [h2] at h1
  have h3 := falls_after h1 800
  rw [← Function.iterate_add_apply, add_comm] at h3
  exact Nat.find_min' _ (entered_of_peak (by positivity) small_enough h3)

/-- **After that many unfoldings the theory has a gap, the same for every volume.** -/
theorem gap_after {β : ℝ} (hβ : 0 ≤ β) : ∃ k : ℕ, (k : ℝ) ≤ 160 * β + 801 ∧ UniformGapW (renorm (mkStep^[k] (wilson 2 hβ))) := by
  refine ⟨blockSteps hβ, ?_, uniformGapW_of_entered (entered_blockSteps hβ)⟩
  have h1 : ((blockSteps hβ : ℕ) : ℝ) ≤ ((⌈160 * β⌉₊ + 800 : ℕ) : ℝ) := by exact_mod_cast steps_linear hβ
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 160 * β)
  push_cast at h1; linarith

end RH.CurvatureBite

end
