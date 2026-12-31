import Vendor.Whole.Dec30.EinsteinLimit.Packet

/-!
# The sizes of a packet and of its error

`u` are data of a packet whose centre has the ball of radius `r` inside the table, whose width has imaginary part at least `c`, and whose data are bounded by `A`.

* `norm_expPhs_le`, `le_norm_expPhs`: `|e^{i phs}|` lies between `e^{−A} e^{−(2N)²A‖ξ‖²/2ħ}` and `e^{A} e^{−c‖ξ‖²/2ħ}`.
* **`pkS_le`**, **`le_pkS`**: `‖packet‖²` is `ħ^N` up to constants. **`err_le`**: a state of size `(K/ħ)(‖ξ‖³ + ħ‖ξ‖)|e^{i phs}|` has `‖·‖² ≤ Q ħ ħ^N`: smaller by the factor `ħ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology ContDiff InnerProductSpace

variable {N : ℕ} {ħ : ℝ} {χ : (Fin N → ℂ) → ℝ} {r B c A : ℝ} {S β : ℂ} {p : Fin N × Bool → ℝ} {M : Fin N × Bool → Fin N × Bool → ℂ}

/-- The imaginary part of the phase. -/
theorem im_phs (hS : S.im = 0) (ξ : Fin N → ℂ) : (phs ħ S β p M ξ).im = (1 / 2 * ∑ i, ∑ j, crd i ξ * (M i j).im * crd j ξ) / ħ + β.im := by
  have h1 : ∀ x : ℂ, (x / (ħ : ℂ)).im = x.im / ħ := fun x => Complex.div_ofReal_im x ħ
  have h2 : (∑ j, (p j : ℂ) * (crd j ξ : ℂ)).im = 0 := by
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun j _ => by rw [← Complex.ofReal_mul, Complex.ofReal_im]
  have h3 : (1 / 2 * ∑ i, ∑ j, (crd i ξ : ℂ) * M i j * (crd j ξ : ℂ)).im = 1 / 2 * ∑ i, ∑ j, crd i ξ * (M i j).im * crd j ξ := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.im_mul_ofReal, Complex.im_ofReal_mul]
  rw [phs, Complex.add_im, h1, Complex.add_im, Complex.add_im, hS, h2, h3]
  ring

theorem norm_expPhs (ξ : Fin N → ℂ) : ‖Complex.exp (Complex.I * phs ħ S β p M ξ)‖ = Real.exp (-(phs ħ S β p M ξ).im) := by
  rw [Complex.norm_exp]; simp

theorem norm_expPhs_le (hħ : 0 < ħ) (hS : S.im = 0) (hc : 0 ≤ c) (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (M i j).im * v j) (hβ : ‖β‖ ≤ A) (ξ : Fin N → ℂ) :
    ‖Complex.exp (Complex.I * phs ħ S β p M ξ)‖ ≤ Real.exp A * Real.exp (-(c / (2 * ħ)) * ‖ξ‖ ^ 2) := by
  rw [norm_expPhs, im_phs hS, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := (mul_le_mul_of_nonneg_left (norm_sq_le_sum ξ) hc).trans (hpos fun j => crd j ξ)
  have h2 : c / (2 * ħ) * ‖ξ‖ ^ 2 ≤ (1 / 2 * ∑ i, ∑ j, crd i ξ * (M i j).im * crd j ξ) / ħ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hħ]; nlinarith
  have h3 := (abs_le.1 ((Complex.abs_im_le_norm β).trans hβ)).1
  linarith

theorem le_norm_expPhs (hħ : 0 < ħ) (hS : S.im = 0) (hM : ∀ i j, ‖M i j‖ ≤ A) (hβ : ‖β‖ ≤ A) {ξ : Fin N → ℂ} (hξ : ‖ξ‖ ^ 2 ≤ ħ) :
    Real.exp (-(A + (Fintype.card (Fin N × Bool) : ℝ) * ((Fintype.card (Fin N × Bool) : ℝ) * A))) ≤ ‖Complex.exp (Complex.I * phs ħ S β p M ξ)‖ := by
  set n : ℝ := ((Fintype.card (Fin N × Bool) : ℕ) : ℝ) with hn
  rw [norm_expPhs, im_phs hS]
  refine Real.exp_le_exp.2 ?_
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hβ
  have h1 : ∑ i, ∑ j, crd i ξ * (M i j).im * crd j ξ ≤ n * (n * (A * ‖ξ‖ ^ 2)) := by
    have h2 : ∀ i j, crd i ξ * (M i j).im * crd j ξ ≤ A * ‖ξ‖ ^ 2 := fun i j => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ ‖ξ‖ * A * ‖ξ‖ := mul_le_mul (mul_le_mul (abs_crd_le i ξ) ((Complex.abs_im_le_norm _).trans (hM i j)) (abs_nonneg _) (norm_nonneg _)) (abs_crd_le j ξ)
            (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  have h3 : (1 / 2 * ∑ i, ∑ j, crd i ξ * (M i j).im * crd j ξ) / ħ ≤ n * (n * A) := by
    rw [div_le_iff₀ hħ]
    have h4 : n * (n * (A * ‖ξ‖ ^ 2)) ≤ n * (n * (A * ħ)) := by gcongr
    have h5 : 0 ≤ n * (n * (A * ħ)) := by positivity
    linarith
  have h4 := (abs_le.1 ((Complex.abs_im_le_norm β).trans hβ)).2
  linarith

/-! ## The norms -/

variable (N) in
/-- The constant of `state_norm_sq_le`. -/
def gC : ℝ := (((1 / 2 : ℝ) ^ 2)⁻¹) ^ N * (gaussI N).toReal

theorem gC_nonneg : 0 ≤ gC N := by unfold gC; positivity

/-- **The packet is not large.** -/
theorem pkS_le (hχ : Cut r B χ) (hħ : 0 < ħ) {u : Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hβ : ‖u.2.1‖ ≤ A) :
    ‖pkS ħ hχ u‖ ^ 2 ≤ gC N * Real.exp (2 * A) * (c⁻¹) ^ N * ħ ^ N := by
  have hb : ∀ᵐ z ∂muN N, ‖pkS ħ hχ u z‖ ^ 2 ≤ Real.exp (2 * A) * Real.exp (-(c / ħ) * ‖cz z - u.2.2.2.2‖ ^ 2) := by
    filter_upwards [(memLp_pkF ħ hχ u).coeFn_toLp] with z hz
    rw [show pkS ħ hχ u z = pkF ħ χ u (cz z) from hz, pkF, pk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ.nonneg _)]
    have h1 := norm_expPhs_le (p := u.2.2.1) hħ hS hc.le hpos hβ (cz z - u.2.2.2.2)
    have h2 : χ (cz z - u.2.2.2.2) * ‖Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 (cz z - u.2.2.2.2))‖ ≤
        Real.exp A * Real.exp (-(c / (2 * ħ)) * ‖cz z - u.2.2.2.2‖ ^ 2) := (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one _)).trans h1
    refine (pow_le_pow_left₀ (mul_nonneg (hχ.nonneg _) (norm_nonneg _)) h2 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2; push_cast; field_simp
  refine (state_norm_sq_le (div_pos hc hħ) (Real.exp_pos _).le _ _ hb).trans (le_of_eq ?_)
  rw [gC, inv_div, div_eq_inv_mul, mul_pow]; ring

/-- **The packet is not small.** -/
theorem le_pkS (hχ : Cut r B χ) (hħ : 0 < ħ) {u : Data N} (hS : u.1.im = 0) (hM : ∀ i j, ‖u.2.2.2.1 i j‖ ≤ A) (hβ : ‖u.2.1‖ ≤ A) (hq : ‖u.2.2.2.2‖ ≤ A)
    (hin : Metric.closedBall u.2.2.2.2 r ⊆ tc N) (hr : 0 < r) (hħr : √ħ ≤ r / 2) (hr1 : r ≤ 1) :
    (((A + 1) ^ 2)⁻¹ ^ N * (volume (Metric.ball (0 : Fin N → ℂ) 1)).toReal) *
      Real.exp (-(A + (Fintype.card (Fin N × Bool) : ℝ) * ((Fintype.card (Fin N × Bool) : ℝ) * A))) ^ 2 * ħ ^ N ≤ ‖pkS ħ hχ u‖ ^ 2 := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hq
  have hs := Real.sqrt_pos.2 hħ
  have h := le_norm_sq (M := A + 1) (by linarith) hs (d := Real.exp (-(A + (Fintype.card (Fin N × Bool) : ℝ) * ((Fintype.card (Fin N × Bool) : ℝ) * A))) ^ 2) (by positivity)
    u.2.2.2.2 (F := pkF ħ χ u) ((Metric.closedBall_subset_closedBall (by linarith)).trans hin) (fun ζ hζ i => ?_) (fun ζ hζ => ?_) (memLp_pkF ħ hχ u)
  · rw [Real.sq_sqrt hħ.le] at h; exact h
  · rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    have e : ζ = u.2.2.2.2 + (ζ - u.2.2.2.2) := by abel
    refine (Complex.abs_im_le_norm _ |>.trans' (le_abs_self _)).trans ((norm_le_pi_norm ζ i).trans ?_)
    rw [e]; exact (norm_add_le _ _).trans (add_le_add hq (by linarith))
  · rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2
    rw [pkF, pk, norm_mul, hχ.one _ (hζ.trans hħr), Complex.ofReal_one, norm_one, one_mul]
    refine le_norm_expPhs hħ hS hM hβ ?_
    calc _ ≤ √ħ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ 2
      _ = ħ := Real.sq_sqrt hħ.le

/-- `(1 + s)³ e^{−cs/2}` is bounded. -/
theorem poly_exp_le (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ 3 ≤ (min 1 (c / 6))⁻¹ ^ 3 * Real.exp (c * s / 2) := by
  have hm : 0 < min 1 (c / 6) := by positivity
  have h1 : min 1 (c / 6) * (1 + s) ≤ Real.exp (c * s / 6) := by
    have a := Real.add_one_le_exp (c * s / 6)
    have b := min_le_left 1 (c / 6)
    have d := mul_le_mul_of_nonneg_right (min_le_right 1 (c / 6)) hs
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  rw [mul_pow, ← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (c * s / 6) = c * s / 2 by push_cast; ring] at h2
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- **The error is small.** -/
theorem err_le (hħ : 0 < ħ) (hS : S.im = 0) (hc : 0 < c) (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (M i j).im * v j) (hβ : ‖β‖ ≤ A)
    {K : ℝ} (hK : 0 ≤ K) (q : Fin N → ℂ) (R : HN N)
    (hR : ∀ᵐ z ∂muN N, ‖R z‖ ≤ K / ħ * (‖cz z - q‖ ^ 3 + ħ * ‖cz z - q‖) * ‖Complex.exp (Complex.I * phs ħ S β p M (cz z - q))‖) :
    ‖R‖ ^ 2 ≤ gC N * (K ^ 2 * Real.exp (2 * A) * (min 1 (c / 6))⁻¹ ^ 3) * ((c / 2)⁻¹) ^ N * ħ * ħ ^ N := by
  set C := (min 1 (c / 6))⁻¹ ^ 3 with hC
  have hC0 : 0 ≤ C := by positivity
  have hb : ∀ᵐ z ∂muN N, ‖R z‖ ^ 2 ≤ (K ^ 2 * Real.exp (2 * A) * C * ħ) * Real.exp (-(c / 2 / ħ) * ‖cz z - q‖ ^ 2) := by
    filter_upwards [hR] with z hz
    set x := ‖cz z - q‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    have h1 := norm_expPhs_le (p := p) hħ hS hc.le hpos hβ (cz z - q)
    have h2 := hz.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    refine h3.trans ?_
    set s := x ^ 2 / ħ with hs
    have hs0 : 0 ≤ s := by positivity
    have hxs : x ^ 2 = ħ * s := by rw [hs]; field_simp
    have e1 : (K / ħ * (x ^ 3 + ħ * x) * (Real.exp A * Real.exp (-(c / (2 * ħ)) * x ^ 2))) ^ 2 = K ^ 2 * Real.exp (2 * A) * ħ * (s * (1 + s) ^ 2 * Real.exp (-(c * s))) := by
      have a1 : (Real.exp A * Real.exp (-(c / (2 * ħ)) * x ^ 2)) ^ 2 = Real.exp (2 * A) * Real.exp (-(c * s)) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, hxs]
        congr 2; push_cast; field_simp
      have a2 : (K / ħ * (x ^ 3 + ħ * x)) ^ 2 = K ^ 2 * ħ * (s * (1 + s) ^ 2) := by
        have : (x ^ 3 + ħ * x) ^ 2 = x ^ 2 * (x ^ 2 + ħ) ^ 2 := by ring
        rw [mul_pow, this, hxs]; field_simp; ring
      rw [mul_pow, a2, a1]; ring
    have e2 : Real.exp (-(c / 2 / ħ) * x ^ 2) = Real.exp (-(c * s / 2)) := by rw [hxs]; congr 1; field_simp
    rw [e1, e2]
    have h4 : s * (1 + s) ^ 2 * Real.exp (-(c * s)) ≤ C * Real.exp (-(c * s / 2)) := by
      have b1 : s * (1 + s) ^ 2 ≤ (1 + s) ^ 3 := by nlinarith [sq_nonneg (1 + s)]
      calc _ ≤ C * Real.exp (c * s / 2) * Real.exp (-(c * s)) := mul_le_mul_of_nonneg_right (b1.trans (poly_exp_le hc hs0)) (Real.exp_pos _).le
        _ = C * Real.exp (-(c * s / 2)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc _ ≤ K ^ 2 * Real.exp (2 * A) * ħ * (C * Real.exp (-(c * s / 2))) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  refine (state_norm_sq_le (by positivity) (by positivity) _ _ hb).trans (le_of_eq ?_)
  rw [gC, inv_div, div_eq_inv_mul, mul_pow]; ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.pkS_le
#print axioms RH.GravityLaw.EinsteinLimit.le_pkS
#print axioms RH.GravityLaw.EinsteinLimit.err_le
