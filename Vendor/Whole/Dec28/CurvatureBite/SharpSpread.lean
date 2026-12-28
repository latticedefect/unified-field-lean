import Vendor.Whole.Dec28.CurvatureBite.Bite

/-!
# The least spread of a shared link, exactly

`Spread.spread` bounds the spread of the shared link by moving it a finite distance. Here the distance goes to zero, and nothing is lost.

With `z = c₀ + i c₁`, `w = c₂ + i c₃` the two halves of a turn, `w z̄` changes under a small turn about the second axis by `|z|² - |w|² = 1 - 2 aside`, a real number whatever the turn is (`lean2_turn`, `lean3_turn`). A quantity that moves cannot have a small spread under a weight that curves by at most `2K` (`trade`), which gives

* **`least_spread`**: `∫ glued ≤ (K + 4) ∫ aside · glued`, for every `K ≥ 0`, every weight with `Peak K` and every `x`.
* **`least_cross`**: the same for the cross product with any fixed turn.

The bound is sharp for large `K`, where the mean is `1/K`, that of the flat Gaussian. (The proof gives `M(W - M) ≥ W²/(K + 4)`, which is an equality at `K = 0`, the even weight, `M = W/2`.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureBite

open Real Set StatementsV3 RH.HurwitzGauge RH.WeakCoupling RH.SharedLink MeasureTheory Filter Topology
open YMCentre.Compactified (halfReTr classAngle)

/-- The real part of `w z̄`. -/
def lean2 (g : SUN 2) : ℝ := c0 g * c2 g + c1 g * c3 g

/-- The imaginary part of `w z̄`. -/
def lean3 (g : SUN 2) : ℝ := c0 g * c3 g - c1 g * c2 g

lemma continuous_lean2 : Continuous lean2 := (continuous_c0.mul continuous_c2).add (continuous_c1.mul continuous_c3)
lemma continuous_lean3 : Continuous lean3 := (continuous_c0.mul continuous_c3).sub (continuous_c1.mul continuous_c2)

lemma lean_sq (g : SUN 2) : lean2 g ^ 2 + lean3 g ^ 2 = aside g - aside g ^ 2 := by
  have h := sum_sq g
  unfold lean2 lean3 aside
  linear_combination (c2 g ^ 2 + c3 g ^ 2) * h

lemma aside_le_one (g : SUN 2) : aside g ≤ 1 := by
  have h := sum_sq g
  unfold aside; nlinarith [sq_nonneg (c0 g), sq_nonneg (c1 g)]

lemma lean2_turn (r : ℝ) (g : SUN 2) : lean2 (rot ax2 r * g) = cos (2 * r) * lean2 g + sin (2 * r) / 2 * (1 - 2 * aside g) := by
  have h := sum_sq g
  have hs := sin_sq_add_cos_sq r
  simp only [lean2, aside, c0_mul, c1_mul, c2_mul, c3_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax2, cos_two_mul', sin_two_mul]
  linear_combination (sin r * cos r) * h

lemma lean3_turn (r : ℝ) (g : SUN 2) : lean3 (rot ax3 r * g) = cos (2 * r) * lean3 g + sin (2 * r) / 2 * (1 - 2 * aside g) := by
  have h := sum_sq g
  have hs := sin_sq_add_cos_sq r
  simp only [lean3, aside, c0_mul, c1_mul, c2_mul, c3_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax3, cos_two_mul', sin_two_mul]
  linear_combination (sin r * cos r) * h

lemma rot_inv (u : Axis3) (r : ℝ) : (rot u r)⁻¹ = rot u (-r) := by
  apply sun2_ext <;> simp [c0_inv, c1_inv, c2_inv, c3_inv, c0_rot, c1_rot, c2_rot, c3_rot]

/-- For two weights `a, b` whose geometric mean is at least `m`. -/
lemma pay {a b m v lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : m ^ 2 ≤ a * b) (hl : 0 < lam) : v * (a - b) ≤ (a + b - 2 * m) / (2 * lam) + lam * (v ^ 2 * (a + b)) := by
  set p := √a with hp
  set q := √b with hq
  have p0 : 0 ≤ p := sqrt_nonneg _
  have q0 : 0 ≤ q := sqrt_nonneg _
  have ep : a = p ^ 2 := (sq_sqrt ha).symm
  have eq' : b = q ^ 2 := (sq_sqrt hb).symm
  have hpq : m ≤ p * q := abs_le_of_sq_le_sq' (by rw [ep, eq'] at hab; linarith [mul_pow p q 2]) (mul_nonneg p0 q0) |>.2
  rw [ep, eq']
  have h1 : v * (p ^ 2 - q ^ 2) ≤ (p - q) ^ 2 / (2 * lam) + lam / 2 * (v * (p + q)) ^ 2 := by
    have : (p - q) ^ 2 / (2 * lam) + lam / 2 * (v * (p + q)) ^ 2 - v * (p ^ 2 - q ^ 2) = ((p - q) - lam * (v * (p + q))) ^ 2 / (2 * lam) := by field_simp; ring
    have h2 : 0 ≤ ((p - q) - lam * (v * (p + q))) ^ 2 / (2 * lam) := by positivity
    linarith
  have h3 : (p - q) ^ 2 / (2 * lam) ≤ (p ^ 2 + q ^ 2 - 2 * m) / (2 * lam) := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h4 : lam / 2 * (v * (p + q)) ^ 2 ≤ lam * (v ^ 2 * (p ^ 2 + q ^ 2)) := by
    have : 0 ≤ lam / 2 * v ^ 2 * (p - q) ^ 2 := by positivity
    nlinarith
  linarith

section Trade

variable {K : ℝ} {ω : PlaqWeight 2} {f : SUN 2 → ℝ} {u : Axis3}

/-- What a small turn of the shared link costs and moves. -/
lemma trade_at (hK : 0 ≤ K) (hP : Peak K ω) (x : SUN 2) (cf : Continuous f) (hf : ∀ r g, f (rot u r * g) = cos (2 * r) * f g + sin (2 * r) / 2 * (1 - 2 * aside g))
    {κ lam : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ π) (hl : 0 < lam) :
    sin (2 * κ) * (∫ g, glued ω x g ∂sunHaar 2 - 2 * ∫ g, aside g * glued ω x g ∂sunHaar 2) ≤
      K * κ ^ 2 * (∫ g, glued ω x g ∂sunHaar 2) / lam + lam * (2 * ∫ g, f g ^ 2 * glued ω x g ∂sunHaar 2 + sin (2 * κ) ^ 2 / 2 * ∫ g, glued ω x g ∂sunHaar 2) := by
  set k := rot u κ with hk
  set W := ∫ g, glued ω x g ∂sunHaar 2 with hW
  set M := ∫ g, aside g * glued ω x g ∂sunHaar 2 with hM
  set F := ∫ g, f g ^ 2 * glued ω x g ∂sunHaar 2 with hF
  set e := exp (-(K * κ ^ 2)) with he
  have e0 : 0 < e := exp_pos _
  have ak : classAngle k = κ := by
    show arccos (halfReTr k) = κ
    rw [RH.SharedLink.halfReTr_eq, hk, c0_rot, arccos_cos h0 h1]
  have cρ := continuous_glued ω x
  have W0 : 0 ≤ W := integral_nonneg fun g => (glued_pos ω x g).le
  have fp : ∀ g, f (k * g) = cos (2 * κ) * f g + sin (2 * κ) / 2 * (1 - 2 * aside g) := fun g => hf κ g
  have fm : ∀ g, f (k⁻¹ * g) = cos (2 * κ) * f g - sin (2 * κ) / 2 * (1 - 2 * aside g) := fun g => by
    rw [hk, rot_inv, hf, mul_neg, cos_neg, sin_neg]; ring
  have cl : ∀ c : SUN 2, Continuous fun g : SUN 2 => c * g := fun c => by fun_prop
  -- the bound at one link
  have pt : ∀ g, f g * glued ω x (k⁻¹ * g) - f g * glued ω x (k * g) ≤
      (glued ω x (k⁻¹ * g) + glued ω x (k * g) - 2 * (e * glued ω x g)) / (2 * lam) + lam * (f g ^ 2 * glued ω x (k⁻¹ * g) + f g ^ 2 * glued ω x (k * g)) := fun g => by
    have a2 := glued_shift hP x k g
    rw [ak] at a2
    have := pay (v := f g) (glued_pos ω x (k⁻¹ * g)).le (glued_pos ω x (k * g)).le (by rw [mul_comm (glued ω x (k⁻¹ * g))]; exact a2) hl
    calc _ = f g * (glued ω x (k⁻¹ * g) - glued ω x (k * g)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  -- shift each integral back
  have sh : ∀ (φ : SUN 2 → ℝ) (c : SUN 2), ∫ g, φ g * glued ω x (c * g) ∂sunHaar 2 = ∫ g, φ (c⁻¹ * g) * glued ω x g ∂sunHaar 2 := fun φ c => by
    rw [← integral_mul_left_eq_self (fun g => φ (c⁻¹ * g) * glued ω x g) c]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show φ g * glued ω x (c * g) = φ (c⁻¹ * (c * g)) * glued ω x (c * g)
    rw [inv_mul_cancel_left]
  have cc : ∀ c : SUN 2, Continuous fun g => glued ω x (c * g) := fun c => cρ.comp (cl c)
  have j1 : Integrable (fun g => f g * glued ω x (k⁻¹ * g)) (sunHaar 2) := int_c (cf.mul (cc k⁻¹))
  have j2 : Integrable (fun g => f g * glued ω x (k * g)) (sunHaar 2) := int_c (cf.mul (cc k))
  have j3 : Integrable (fun g => glued ω x (k⁻¹ * g)) (sunHaar 2) := int_c (cc k⁻¹)
  have j4 : Integrable (fun g => glued ω x (k * g)) (sunHaar 2) := int_c (cc k)
  have j5 : Integrable (fun g => 2 * (e * glued ω x g)) (sunHaar 2) := int_c (continuous_const.mul (continuous_const.mul cρ))
  have j6 : Integrable (fun g => f g ^ 2 * glued ω x (k⁻¹ * g)) (sunHaar 2) := int_c ((cf.pow 2).mul (cc k⁻¹))
  have j7 : Integrable (fun g => f g ^ 2 * glued ω x (k * g)) (sunHaar 2) := int_c ((cf.pow 2).mul (cc k))
  have j34 : Integrable (fun g => glued ω x (k⁻¹ * g) + glued ω x (k * g)) (sunHaar 2) := j3.add j4
  have j345 : Integrable (fun g => glued ω x (k⁻¹ * g) + glued ω x (k * g) - 2 * (e * glued ω x g)) (sunHaar 2) := j34.sub j5
  have j67 : Integrable (fun g => f g ^ 2 * glued ω x (k⁻¹ * g) + f g ^ 2 * glued ω x (k * g)) (sunHaar 2) := j6.add j7
  have j8 : Integrable (fun g => (glued ω x (k⁻¹ * g) + glued ω x (k * g) - 2 * (e * glued ω x g)) / (2 * lam)) (sunHaar 2) := j345.div_const _
  have j9 : Integrable (fun g => lam * (f g ^ 2 * glued ω x (k⁻¹ * g) + f g ^ 2 * glued ω x (k * g))) (sunHaar 2) := j67.const_mul lam
  have j10 : Integrable (fun g => f g * glued ω x (k⁻¹ * g) - f g * glued ω x (k * g)) (sunHaar 2) := j1.sub j2
  have hI := integral_mono (μ := sunHaar 2) j10 (j8.add j9) pt
  have hL : ∫ g, (f g * glued ω x (k⁻¹ * g) - f g * glued ω x (k * g)) ∂sunHaar 2 = sin (2 * κ) * (W - 2 * M) := by
    have i1 : Integrable (fun g => f (k * g) * glued ω x g) (sunHaar 2) := int_c ((cf.comp (cl k)).mul cρ)
    have i2 : Integrable (fun g => f (k⁻¹ * g) * glued ω x g) (sunHaar 2) := int_c ((cf.comp (cl k⁻¹)).mul cρ)
    have i3 : Integrable (glued ω x) (sunHaar 2) := int_c cρ
    have i4 : Integrable (fun g => aside g * glued ω x g) (sunHaar 2) := int_c (continuous_aside.mul cρ)
    rw [integral_sub j1 j2, sh f k⁻¹, sh f k, inv_inv, ← integral_sub i1 i2, hW, hM, ← integral_const_mul, ← integral_sub i3 (i4.const_mul 2), ← integral_const_mul]
    congr 1; ext g; rw [fp, fm]; ring
  have hR1 : ∫ g, glued ω x (k⁻¹ * g) ∂sunHaar 2 = W := integral_mul_left_eq_self (glued ω x) k⁻¹
  have hR2 : ∫ g, glued ω x (k * g) ∂sunHaar 2 = W := integral_mul_left_eq_self (glued ω x) k
  have hR3 : ∫ g, f g ^ 2 * glued ω x (k⁻¹ * g) ∂sunHaar 2 + ∫ g, f g ^ 2 * glued ω x (k * g) ∂sunHaar 2 ≤ 2 * F + sin (2 * κ) ^ 2 / 2 * W := by
    have i1 : Integrable (fun g => f (k * g) ^ 2 * glued ω x g) (sunHaar 2) := int_c (((cf.comp (cl k)).pow 2).mul cρ)
    have i2 : Integrable (fun g => f (k⁻¹ * g) ^ 2 * glued ω x g) (sunHaar 2) := int_c (((cf.comp (cl k⁻¹)).pow 2).mul cρ)
    have i3 : Integrable (glued ω x) (sunHaar 2) := int_c cρ
    have i4 : Integrable (fun g => f g ^ 2 * glued ω x g) (sunHaar 2) := int_c ((cf.pow 2).mul cρ)
    rw [sh (fun g => f g ^ 2) k⁻¹, sh (fun g => f g ^ 2) k, inv_inv, ← integral_add i1 i2, hF, hW, ← integral_const_mul, ← integral_const_mul, ← integral_add (i4.const_mul 2) (i3.const_mul _)]
    refine integral_mono (i1.add i2) ((i4.const_mul 2).add (i3.const_mul _)) fun g => ?_
    show f (k * g) ^ 2 * glued ω x g + f (k⁻¹ * g) ^ 2 * glued ω x g ≤ 2 * (f g ^ 2 * glued ω x g) + sin (2 * κ) ^ 2 / 2 * glued ω x g
    have a0 := aside_nonneg g
    have a1 := aside_le_one g
    have c1' : cos (2 * κ) ^ 2 ≤ 1 := cos_sq_le_one _
    have b1 : (1 - 2 * aside g) ^ 2 ≤ 1 := by nlinarith
    have b2 : f (k * g) ^ 2 + f (k⁻¹ * g) ^ 2 ≤ 2 * f g ^ 2 + sin (2 * κ) ^ 2 / 2 := by
      rw [fp, fm]
      nlinarith [mul_le_mul_of_nonneg_right c1' (sq_nonneg (f g)), mul_le_mul_of_nonneg_left b1 (sq_nonneg (sin (2 * κ)))]
    nlinarith [mul_le_mul_of_nonneg_right b2 (glued_pos ω x g).le]
  have hR : ∫ g, ((fun g => (glued ω x (k⁻¹ * g) + glued ω x (k * g) - 2 * (e * glued ω x g)) / (2 * lam)) + fun g => lam * (f g ^ 2 * glued ω x (k⁻¹ * g) + f g ^ 2 * glued ω x (k * g))) g ∂sunHaar 2 =
      (W + W - 2 * (e * W)) / (2 * lam) + lam * (∫ g, f g ^ 2 * glued ω x (k⁻¹ * g) ∂sunHaar 2 + ∫ g, f g ^ 2 * glued ω x (k * g) ∂sunHaar 2) := by
    simp only [Pi.add_apply]
    rw [integral_add j8 j9, integral_div, integral_const_mul]
    have q1 : ∫ g, (glued ω x (k⁻¹ * g) + glued ω x (k * g) - 2 * (e * glued ω x g)) ∂sunHaar 2 = W + W - 2 * (e * W) := by
      rw [integral_sub j34 j5, integral_const_mul, integral_const_mul]
      have q0 : ∫ g, (glued ω x (k⁻¹ * g) + glued ω x (k * g)) ∂sunHaar 2 = W + W := by rw [integral_add j3 j4, hR1, hR2]
      rw [q0]
    have q2 : ∫ g, (f g ^ 2 * glued ω x (k⁻¹ * g) + f g ^ 2 * glued ω x (k * g)) ∂sunHaar 2 = ∫ g, f g ^ 2 * glued ω x (k⁻¹ * g) ∂sunHaar 2 + ∫ g, f g ^ 2 * glued ω x (k * g) ∂sunHaar 2 := integral_add j6 j7
    rw [q1, q2]
  rw [hL] at hI
  refine hI.trans ?_
  refine (le_of_eq hR).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hR3 hl.le))
  have h5 : 1 - e ≤ K * κ ^ 2 := by have := add_one_le_exp (-(K * κ ^ 2)); linarith
  calc (W + W - 2 * (e * W)) / (2 * lam) = (1 - e) * W / lam := by field_simp; ring
    _ ≤ K * κ ^ 2 * W / lam := by gcongr

/-- **The trade**: the turn made as small as one likes. -/
lemma trade (hK : 0 ≤ K) (hP : Peak K ω) (x : SUN 2) (cf : Continuous f) (hf : ∀ r g, f (rot u r * g) = cos (2 * r) * f g + sin (2 * r) / 2 * (1 - 2 * aside g)) {m : ℝ} (hm : 0 < m) :
    2 * (∫ g, glued ω x g ∂sunHaar 2 - 2 * ∫ g, aside g * glued ω x g ∂sunHaar 2) ≤ K * (∫ g, glued ω x g ∂sunHaar 2) / m + m * (2 * ∫ g, f g ^ 2 * glued ω x g ∂sunHaar 2) := by
  set W := ∫ g, glued ω x g ∂sunHaar 2 with hW
  set M := ∫ g, aside g * glued ω x g ∂sunHaar 2 with hM
  set F := ∫ g, f g ^ 2 * glued ω x g ∂sunHaar 2 with hF
  have key : ∀ κ ∈ Ioo (0 : ℝ) 1, 2 * sinc (2 * κ) * (W - 2 * M) ≤ K * W / m + m * (2 * F + sin (2 * κ) ^ 2 / 2 * W) := fun κ hκ => by
    have h := trade_at hK hP x cf hf hκ.1.le (by linarith [hκ.2, pi_gt_three]) (mul_pos hm hκ.1)
    rw [← hW, ← hM, ← hF] at h
    have k0 := hκ.1
    have e1 : sin (2 * κ) = κ * (2 * sinc (2 * κ)) := by rw [sinc_of_ne_zero (by positivity)]; field_simp
    have e2 : K * κ ^ 2 * W / (m * κ) + m * κ * (2 * F + sin (2 * κ) ^ 2 / 2 * W) = κ * (K * W / m + m * (2 * F + sin (2 * κ) ^ 2 / 2 * W)) := by field_simp
    rw [e2] at h
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) k0
    rw [e1]; ring
  have t1 : Tendsto (fun κ : ℝ => 2 * sinc (2 * κ) * (W - 2 * M)) (𝓝[>] 0) (𝓝 (2 * (W - 2 * M))) := by
    have c : Continuous fun κ : ℝ => 2 * sinc (2 * κ) * (W - 2 * M) := by have := continuous_sinc; fun_prop
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have t2 : Tendsto (fun κ : ℝ => K * W / m + m * (2 * F + sin (2 * κ) ^ 2 / 2 * W)) (𝓝[>] 0) (𝓝 (K * W / m + m * (2 * F))) := by
    have c : Continuous fun κ : ℝ => K * W / m + m * (2 * F + sin (2 * κ) ^ 2 / 2 * W) := by fun_prop
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  exact le_of_tendsto_of_tendsto t1 t2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) key)

end Trade

lemma sq_le_of_trade {T a Q : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hQ : 0 ≤ Q) (h : ∀ m : ℝ, 0 < m → 2 * T ≤ a / m + m * Q) : T ^ 2 ≤ a * Q := by
  rcases hT.eq_or_lt with h0 | hT
  · rw [← h0]; simpa using mul_nonneg ha hQ
  rcases ha.eq_or_lt with ha | ha
  · have h1 := h (T / (Q + 1)) (by positivity)
    rw [← ha, zero_div, zero_add, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h1
    nlinarith
  · have h1 := h (a / T) (by positivity)
    rw [div_div_cancel₀ ha.ne', div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hT] at h1
    nlinarith

/-- **The least spread of the shared link.** -/
theorem least_spread {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) (x : SUN 2) :
    ∫ g, glued ω x g ∂sunHaar 2 ≤ (K + 4) * ∫ g, aside g * glued ω x g ∂sunHaar 2 := by
  have cρ := continuous_glued ω x
  have i0 : Integrable (glued ω x) (sunHaar 2) := int_c cρ
  have i1 : Integrable (fun g => aside g * glued ω x g) (sunHaar 2) := int_c (continuous_aside.mul cρ)
  have i2 : Integrable (fun g => aside g ^ 2 * glued ω x g) (sunHaar 2) := int_c ((continuous_aside.pow 2).mul cρ)
  have i3 : Integrable (fun g => lean2 g ^ 2 * glued ω x g) (sunHaar 2) := int_c ((continuous_lean2.pow 2).mul cρ)
  have i4 : Integrable (fun g => lean3 g ^ 2 * glued ω x g) (sunHaar 2) := int_c ((continuous_lean3.pow 2).mul cρ)
  have t2 := fun m (hm : (0 : ℝ) < m) => trade hK hP x continuous_lean2 lean2_turn hm
  have t3 := fun m (hm : (0 : ℝ) < m) => trade hK hP x continuous_lean3 lean3_turn hm
  set W := ∫ g, glued ω x g ∂sunHaar 2 with hW
  set M := ∫ g, aside g * glued ω x g ∂sunHaar 2 with hM
  set N := ∫ g, aside g ^ 2 * glued ω x g ∂sunHaar 2 with hN
  set F2 := ∫ g, lean2 g ^ 2 * glued ω x g ∂sunHaar 2 with hF2
  set F3 := ∫ g, lean3 g ^ 2 * glued ω x g ∂sunHaar 2 with hF3
  have W0 : 0 < W := (convW ω).w_pos x
  have M0 : 0 ≤ M := integral_nonneg fun g => mul_nonneg (aside_nonneg g) (glued_pos ω x g).le
  have hF : F2 + F3 = M - N := by
    rw [hF2, hF3, hM, hN, ← integral_add i3 i4, ← integral_sub i1 i2]
    congr 1; ext g; linear_combination glued ω x g * lean_sq g
  have hF0 : 0 ≤ F2 + F3 := add_nonneg (integral_nonneg fun g => mul_nonneg (sq_nonneg _) (glued_pos ω x g).le) (integral_nonneg fun g => mul_nonneg (sq_nonneg _) (glued_pos ω x g).le)
  -- the mean of the square is at least the square of the mean
  have hMN : M ^ 2 ≤ W * N := by
    have h0 : 0 ≤ ∫ g, (W * aside g - M) ^ 2 * glued ω x g ∂sunHaar 2 := integral_nonneg fun g => mul_nonneg (sq_nonneg _) (glued_pos ω x g).le
    have h1 : ∫ g, (W * aside g - M) ^ 2 * glued ω x g ∂sunHaar 2 = W ^ 2 * N - 2 * W * M * M + M ^ 2 * W := by
      have a1 : Integrable (fun g => W ^ 2 * (aside g ^ 2 * glued ω x g)) (sunHaar 2) := i2.const_mul _
      have a2 : Integrable (fun g => 2 * W * M * (aside g * glued ω x g)) (sunHaar 2) := i1.const_mul _
      have a3 : Integrable (fun g => M ^ 2 * glued ω x g) (sunHaar 2) := i0.const_mul _
      have a4 : Integrable (fun g => W ^ 2 * (aside g ^ 2 * glued ω x g) - 2 * W * M * (aside g * glued ω x g)) (sunHaar 2) := a1.sub a2
      have a5 : ∫ g, (W * aside g - M) ^ 2 * glued ω x g ∂sunHaar 2 = ∫ g, (W ^ 2 * (aside g ^ 2 * glued ω x g) - 2 * W * M * (aside g * glued ω x g) + M ^ 2 * glued ω x g) ∂sunHaar 2 := by
        congr 1; ext g; ring
      rw [a5, integral_add a4 a3, integral_sub a1 a2, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [h1] at h0
    nlinarith
  rcases le_total W (2 * M) with h | h
  · nlinarith
  · have hsq := sq_le_of_trade (T := W - 2 * M) (a := K * W) (Q := F2 + F3) (by linarith) (by positivity) hF0 fun m hm => by
      have a2 := t2 m hm
      have a3 := t3 m hm
      nlinarith
    rw [hF] at hsq
    have h2 : (W - 2 * M) ^ 2 ≤ K * (M * W - M ^ 2) := hsq.trans (by nlinarith [mul_le_mul_of_nonneg_left hMN hK])
    have h3 : W * W ≤ (K + 4) * M * W := by nlinarith [mul_nonneg hK (sq_nonneg M)]
    exact le_of_mul_le_mul_right h3 W0

/-! ### The cross product with a fixed turn -/

lemma cross_dot (g h : SUN 2) : cross g h = (1 - c0 g ^ 2) * (1 - c0 h ^ 2) - (c0 g * c0 h - c0 (g * h)) ^ 2 := by
  unfold cross; rw [c0_mul]; ring

lemma c0_conj (P g : SUN 2) : c0 (P * g * P⁻¹) = c0 g := by rw [← cos_angle, ← cos_angle, angle_conj]

lemma cross_conj (P g h : SUN 2) : cross (P * g * P⁻¹) (P * h * P⁻¹) = cross g h := by
  rw [cross_dot, cross_dot, show P * g * P⁻¹ * (P * h * P⁻¹) = P * (g * h) * P⁻¹ by group, c0_conj, c0_conj, c0_conj]

lemma continuous_cross (h : SUN 2) : Continuous fun g => cross g h := by
  have a0 := continuous_c0
  have a1 := continuous_c1
  have a2 := continuous_c2
  have a3 := continuous_c3
  unfold cross; fun_prop

lemma glued_conj (ω : PlaqWeight 2) (P x g : SUN 2) : glued ω (P * x * P⁻¹) (P * g * P⁻¹) = glued ω x g := by
  unfold glued
  rw [show (P * g * P⁻¹)⁻¹ * (P * x * P⁻¹) = P * (g⁻¹ * x) * P⁻¹ by group, ω.conj, ω.conj]

/-- A mean does not see a change of frame. -/
lemma frame (P : SUN 2) (φ : SUN 2 → ℝ) : ∫ g, φ (P * g * P⁻¹) ∂sunHaar 2 = ∫ g, φ g ∂sunHaar 2 := by
  rw [← integral_mul_left_eq_self φ P, ← integral_mul_right_eq_self (fun g => φ (P * g)) P⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  show φ (P * g * P⁻¹) = φ (P * (g * P⁻¹))
  rw [mul_assoc]

/-- **The least cross product with a fixed turn `b`.** -/
theorem least_cross {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) (x b : SUN 2) :
    sin (classAngle b) ^ 2 * ∫ g, glued ω x g ∂sunHaar 2 ≤ (K + 4) * ∫ g, cross g b * glued ω x g ∂sunHaar 2 := by
  obtain ⟨P, θ, hd⟩ := YMCentre.Toy2D.exists_conj_cartan b
  rw [cartan_rot] at hd
  have h := least_spread hK hP (P⁻¹ * x * P)
  have hx : P * (P⁻¹ * x * P) * P⁻¹ = x := by group
  have e1 : ∫ g, glued ω x g ∂sunHaar 2 = ∫ g, glued ω (P⁻¹ * x * P) g ∂sunHaar 2 := by
    rw [← frame P]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show glued ω x (P * g * P⁻¹) = _
    rw [← glued_conj ω P (P⁻¹ * x * P) g, hx]
  have hs : sin (classAngle b) ^ 2 = sin θ ^ 2 := by rw [hd, angle_conj, sin_angle_sq, c0_rot, sin_sq]
  have e2 : ∫ g, cross g b * glued ω x g ∂sunHaar 2 = sin θ ^ 2 * ∫ g, aside g * glued ω (P⁻¹ * x * P) g ∂sunHaar 2 := by
    rw [← frame P, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show cross (P * g * P⁻¹) b * glued ω x (P * g * P⁻¹) = _
    have hc : cross g (rot ax1 θ) = sin θ ^ 2 * aside g := by
      rw [cross_eq]; simp only [c1_rot, c2_rot, c3_rot, ax1, aside]; ring
    rw [hd, cross_conj, hc]
    conv_lhs => rw [← hx]
    rw [glued_conj]; ring
  rw [e1, e2, hs]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (sin θ))]

end RH.CurvatureBite

end
