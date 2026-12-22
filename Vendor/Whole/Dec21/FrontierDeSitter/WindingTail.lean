import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceJet

/-!
# The tail of the winding sum

For a five-dimensional lattice sum `∑ |b|⁻¹¹` over half-integral windings, with one component shifted by an arbitrary
amount that may depend on another, the part with `|b| > R` is at most `(17/10)/(u v z w f R⁶)` over the reduced index set
(`winding_tail`), for lengths `u, v, z, w, f ≤ R`.

The proof: a shifted Gaussian sum over `ℤ` is at most the unshifted one by Poisson summation (`gauss_le`); each shell
`R2ᵐ < |b| ≤ R2ᵐ⁺¹` is bounded by a Gaussian of its own width (`shell_le`); the Gaussian factorises.

Why it is here: it bounds everything the finite sums of `RH.ReferenceWell.moment` leave out of the Casimir energy.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real

theorem gauss_summable {a : ℝ} (ha : 0 < a) (c : ℝ) : Summable fun n : ℤ => exp (-a * ((n : ℝ) + c) ^ 2) := by
  have h := HurwitzKernelBounds.summable_f_int 0 c (t := a / π) (by positivity)
  refine h.congr fun n => ?_
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul]
  congr 1
  field_simp

/-- **A shifted Gaussian sum is at most the dual unshifted one.** -/
theorem gauss_le {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∑' n : ℤ, exp (-a * ((n : ℝ) + c) ^ 2) ≤ √(π / a) * ∑' n : ℤ, exp (-(π ^ 2 / a) * (n : ℝ) ^ 2) := by
  have hpa : 0 < π / a := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((π / a : ℝ) : ℂ)) (by rwa [Complex.ofReal_re]) (-Complex.I * c)
  have hR : ∀ n : ℤ, Complex.exp (-π / ((π / a : ℝ) : ℂ) * ((n : ℂ) + Complex.I * (-Complex.I * c)) ^ 2) =
      ((exp (-a * ((n : ℝ) + c) ^ 2) : ℝ) : ℂ) := by
    intro n
    push_cast
    congr 1
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hI : Complex.I * (-Complex.I * c) = c := by rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring
    rw [hI]
    field_simp
  simp only [hR] at h
  rw [← Complex.ofReal_tsum] at h
  have hL : ∀ n : ℤ, ‖Complex.exp (-π * ((π / a : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * (-Complex.I * c) * n)‖ =
      exp (-(π ^ 2 / a) * (n : ℝ) ^ 2) := by
    intro n
    rw [Complex.norm_exp]
    congr 1
    have e : (-π * ((π / a : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * (-Complex.I * c) * n) =
        ((-(π ^ 2 / a) * (n : ℝ) ^ 2 : ℝ) : ℂ) + ((-(2 * π * c * n) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re]
  have hs : Summable fun n : ℤ => exp (-(π ^ 2 / a) * (n : ℝ) ^ 2) := by
    simpa using gauss_summable (a := π ^ 2 / a) (by positivity) 0
  have hn : ‖∑' n : ℤ, Complex.exp (-π * ((π / a : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * (-Complex.I * c) * n)‖ ≤
      ∑' n : ℤ, exp (-(π ^ 2 / a) * (n : ℝ) ^ 2) := by
    have := norm_tsum_le_tsum_norm (f := fun n : ℤ =>
      Complex.exp (-π * ((π / a : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * (-Complex.I * c) * n)) (by simp only [hL]; exact hs)
    simpa only [hL] using this
  have hroot : ((π / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(π / a) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpa.le]
    norm_num
  rw [h, hroot, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_of_nonneg (tsum_nonneg fun n => (exp_pos _).le)] at hn
  have hsq : 0 < √(π / a) := sqrt_pos.2 hpa
  rwa [one_div, inv_mul_le_iff₀ hsq] at hn

theorem theta_le {b : ℝ} (hb : exp (-b) ≤ 1 / 50) : ∑' n : ℤ, exp (-b * (n : ℝ) ^ 2) ≤ 51 / 49 := by
  have hr0 : 0 < exp (-b) := exp_pos _
  have hr1 : exp (-b) < 1 := by linarith
  have hb0 : 0 < b := by
    have := exp_lt_one_iff.1 hr1
    linarith
  have g1 := hasSum_geometric_of_lt_one hr0.le hr1
  have g2 := g1.mul_left (exp (-b))
  have hg : HasSum (fun n : ℤ => exp (-b) ^ n.natAbs) ((1 - exp (-b))⁻¹ + exp (-b) * (1 - exp (-b))⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one (by simpa using g1) ?_
    have e : (fun n : ℕ => exp (-b) ^ (-((n : ℤ) + 1)).natAbs) = fun n => exp (-b) * exp (-b) ^ n := by
      funext n
      have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [this, pow_succ, mul_comm]
    rw [e]
    exact g2
  have hle : ∀ n : ℤ, exp (-b * (n : ℝ) ^ 2) ≤ exp (-b) ^ n.natAbs := by
    intro n
    rw [← exp_nat_mul]
    refine exp_le_exp.2 ?_
    have h1 : ((n.natAbs : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc ((n.natAbs : ℕ) : ℝ) ≤ ((n.natAbs : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
        _ = (n : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    nlinarith
  have hs : Summable fun n : ℤ => exp (-b * (n : ℝ) ^ 2) := by simpa using gauss_summable hb0 0
  refine (hs.tsum_le_tsum hle hg.summable).trans ?_
  rw [hg.tsum_eq, ← one_add_mul, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  linarith

theorem gauss_fin {a : ℝ} (ha : 0 < a) (hr : exp (-(π ^ 2 / a)) ≤ 1 / 50) (c : ℝ) (A : Finset ℤ) :
    ∑ n ∈ A, exp (-a * ((n : ℝ) + c) ^ 2) ≤ √(π / a) * (51 / 49) :=
  ((gauss_summable ha c).sum_le_tsum A fun _ _ => (exp_pos _).le).trans
    ((gauss_le ha c).trans (mul_le_mul_of_nonneg_left (theta_le hr) (sqrt_nonneg _)))

theorem gauss_half {a : ℝ} (ha : 0 < a) (hr : exp (-(π ^ 2 / a)) ≤ 1 / 50) (A : Finset ℕ) :
    ∑ n ∈ A, exp (-a * ((n : ℝ) + 1 / 2) ^ 2) ≤ √(π / a) * (51 / 49) / 2 := by
  have hs := gauss_summable ha (1 / 2)
  have s1 : Summable fun n : ℕ => exp (-a * ((n : ℝ) + 1 / 2) ^ 2) := by
    have := hs.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
    simpa only [Function.comp_def, Int.cast_natCast] using this
  have e : ∀ n : ℕ, exp (-a * (((-((n : ℤ) + 1) : ℤ) : ℝ) + 1 / 2) ^ 2) = exp (-a * ((n : ℝ) + 1 / 2) ^ 2) := by
    intro n
    congr 1
    push_cast
    ring
  have h := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => exp (-a * ((n : ℝ) + 1 / 2) ^ 2)) (by simpa using s1)
    (by simp only [e]; exact s1)
  simp only [e, Int.cast_natCast] at h
  have h2 := (gauss_le ha (1 / 2)).trans (mul_le_mul_of_nonneg_left (theta_le hr) (sqrt_nonneg _))
  have h3 := s1.sum_le_tsum A fun _ _ => (exp_pos _).le
  linarith

/-- On one shell, `1 ≤ x ≤ 4`: `x^(−11/2) ≤ e^(−(5/2)(x − 1))`. -/
theorem shell_le {x : ℝ} (h1 : 1 ≤ x) (h4 : x ≤ 4) : ((√x) ^ 11)⁻¹ ≤ exp (-(5 / 2) * (x - 1)) := by
  rw [inv_sqrt_pow_eq (by linarith)]
  refine exp_le_exp.2 ?_
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 1))
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 4)) (by linarith : 0 ≤ (4 - x) / 3) (by linarith : 0 ≤ (x - 1) / 3)
    (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hc
  rw [show (4 - x) / 3 * 1 + (x - 1) / 3 * 4 = x by ring] at hc
  have h2 : (15 / 11 : ℝ) ≤ log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    linarith [log_two_gt_d9]
  nlinarith

/-- The squared length of a reduced winding: four half-integral components and one shifted by `c`. -/
noncomputable def redSq (u v z w f : ℝ) (c : ℕ → ℝ) (j : ℕ × ℕ × ℕ × ℕ × ℤ) : ℝ :=
  (u * (j.1 + 1 / 2)) ^ 2 + (v * (j.2.1 + 1 / 2)) ^ 2 + (z * (j.2.2.1 + 1 / 2)) ^ 2 + (w * (j.2.2.2.1 + 1 / 2)) ^ 2 +
    (f * (j.2.2.2.2 + c j.2.2.2.1)) ^ 2

theorem sum_product_le {g1 g2 g3 g4 : ℕ → ℝ} {g5 : ℕ → ℤ → ℝ} (p1 : ∀ n, 0 ≤ g1 n) (p2 : ∀ n, 0 ≤ g2 n)
    (p3 : ∀ n, 0 ≤ g3 n) (p4 : ∀ n, 0 ≤ g4 n) (p5 : ∀ s n, 0 ≤ g5 s n) {B1 B2 B3 B4 B5 : ℝ}
    (h1 : ∀ A : Finset ℕ, ∑ n ∈ A, g1 n ≤ B1) (h2 : ∀ A : Finset ℕ, ∑ n ∈ A, g2 n ≤ B2)
    (h3 : ∀ A : Finset ℕ, ∑ n ∈ A, g3 n ≤ B3) (h4 : ∀ A : Finset ℕ, ∑ n ∈ A, g4 n ≤ B4)
    (h5 : ∀ s, ∀ A : Finset ℤ, ∑ n ∈ A, g5 s n ≤ B5) (A : Finset (ℕ × ℕ × ℕ × ℕ × ℤ)) :
    ∑ j ∈ A, g1 j.1 * (g2 j.2.1 * (g3 j.2.2.1 * (g4 j.2.2.2.1 * g5 j.2.2.2.1 j.2.2.2.2))) ≤
      B1 * (B2 * (B3 * (B4 * B5))) := by
  classical
  have b1 : 0 ≤ B1 := by simpa using h1 ∅
  have b2 : 0 ≤ B2 := by simpa using h2 ∅
  have b3 : 0 ≤ B3 := by simpa using h3 ∅
  have b5 : 0 ≤ B5 := by simpa using h5 0 ∅
  set A1 := A.image fun j => j.1
  set A2 := A.image fun j => j.2.1
  set A3 := A.image fun j => j.2.2.1
  set A4 := A.image fun j => j.2.2.2.1
  set A5 := A.image fun j => j.2.2.2.2
  have hsub : A ⊆ A1 ×ˢ (A2 ×ˢ (A3 ×ˢ (A4 ×ˢ A5))) := by
    intro j hj
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hj, Finset.mem_image_of_mem _ hj, Finset.mem_image_of_mem _ hj,
      Finset.mem_image_of_mem _ hj, Finset.mem_image_of_mem _ hj⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_).trans ?_
  · exact mul_nonneg (p1 _) (mul_nonneg (p2 _) (mul_nonneg (p3 _) (mul_nonneg (p4 _) (p5 _ _))))
  · simp only [Finset.sum_product, ← Finset.mul_sum]
    have k4 : ∑ s ∈ A4, g4 s * ∑ n ∈ A5, g5 s n ≤ B4 * B5 := by
      calc _ ≤ ∑ s ∈ A4, g4 s * B5 := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h5 s A5) (p4 s)
        _ = (∑ s ∈ A4, g4 s) * B5 := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (h4 A4) b5
    have n4 : 0 ≤ ∑ s ∈ A4, g4 s * ∑ n ∈ A5, g5 s n :=
      Finset.sum_nonneg fun s _ => mul_nonneg (p4 s) (Finset.sum_nonneg fun n _ => p5 s n)
    simp only [← Finset.sum_mul]
    have n2 : 0 ≤ ∑ n ∈ A2, g2 n := Finset.sum_nonneg fun n _ => p2 n
    have n3 : 0 ≤ ∑ n ∈ A3, g3 n := Finset.sum_nonneg fun n _ => p3 n
    refine mul_le_mul (h1 A1) (mul_le_mul (h2 A2) (mul_le_mul (h3 A3) k4 n4 b3) (mul_nonneg n3 n4) b2)
      (mul_nonneg n2 (mul_nonneg n3 n4)) b1

theorem exp_dual_le : exp (-(2 * π ^ 2 / 5)) ≤ 1 / 50 := by
  have h1 : (9.86 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_d4]
  have h2 : (50 : ℝ) ≤ exp (2 * π ^ 2 / 5) := by
    have e1 : exp (4 - 0.056) = exp 1 ^ 4 * exp (-0.056) := by rw [← exp_nat_mul, ← exp_add]; norm_num
    have e2 : (2.7182818283 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4
    have e3 : (0.944 : ℝ) ≤ exp (-0.056) := by linarith [add_one_le_exp (-0.056 : ℝ)]
    have e4 : exp (4 - 0.056) ≤ exp (2 * π ^ 2 / 5) := exp_le_exp.2 (by linarith)
    refine le_trans ?_ e4
    rw [e1]
    calc (50 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 * 0.944 := by norm_num
      _ ≤ _ := mul_le_mul e2 e3 (by norm_num) (by positivity)
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

/-- The Gaussian sum of one shell of width `ρ`. -/
theorem shell_sum {u v z w f ρ : ℝ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hw : 0 < w) (hf : 0 < f) (hρ : 0 < ρ)
    (hu' : u ≤ ρ) (hv' : v ≤ ρ) (hz' : z ≤ ρ) (hw' : w ≤ ρ) (hf' : f ≤ ρ) (c : ℕ → ℝ)
    (A : Finset (ℕ × ℕ × ℕ × ℕ × ℤ)) :
    ∑ j ∈ A, exp (-(5 / 2) * (redSq u v z w f c j / ρ ^ 2)) ≤
      (√(2 * π / 5)) ^ 5 * (51 / 49) ^ 5 / 16 * ρ ^ 5 / (u * v * z * w * f) := by
  have key : ∀ t : ℝ, 0 < t → t ≤ ρ → 0 < 5 / 2 * t ^ 2 / ρ ^ 2 ∧ exp (-(π ^ 2 / (5 / 2 * t ^ 2 / ρ ^ 2))) ≤ 1 / 50 ∧
      √(π / (5 / 2 * t ^ 2 / ρ ^ 2)) = √(2 * π / 5) * (ρ / t) := by
    intro t ht htρ
    refine ⟨by positivity, le_trans (exp_le_exp.2 (neg_le_neg ?_)) exp_dual_le, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : t ^ 2 / ρ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ ht.le htρ 2
      have h2 : 5 / 2 * t ^ 2 / ρ ^ 2 = 5 / 2 * (t ^ 2 / ρ ^ 2) := by ring
      rw [h2]
      nlinarith [sq_nonneg π, pi_pos, mul_nonneg (sq_nonneg π) (sub_nonneg.2 h1)]
    · rw [show π / (5 / 2 * t ^ 2 / ρ ^ 2) = 2 * π / 5 * (ρ / t) ^ 2 by field_simp, sqrt_mul (by positivity),
        sqrt_sq (by positivity)]
  obtain ⟨au, ru, su⟩ := key u hu hu'
  obtain ⟨av, rv, sv⟩ := key v hv hv'
  obtain ⟨az, rz, sz⟩ := key z hz hz'
  obtain ⟨aw, rw', sw⟩ := key w hw hw'
  obtain ⟨af, rf, sf⟩ := key f hf hf'
  have h := sum_product_le (g1 := fun n : ℕ => exp (-(5 / 2 * u ^ 2 / ρ ^ 2) * ((n : ℝ) + 1 / 2) ^ 2))
    (g2 := fun n : ℕ => exp (-(5 / 2 * v ^ 2 / ρ ^ 2) * ((n : ℝ) + 1 / 2) ^ 2))
    (g3 := fun n : ℕ => exp (-(5 / 2 * z ^ 2 / ρ ^ 2) * ((n : ℝ) + 1 / 2) ^ 2))
    (g4 := fun n : ℕ => exp (-(5 / 2 * w ^ 2 / ρ ^ 2) * ((n : ℝ) + 1 / 2) ^ 2))
    (g5 := fun s (n : ℤ) => exp (-(5 / 2 * f ^ 2 / ρ ^ 2) * ((n : ℝ) + c s) ^ 2))
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
    (fun _ _ => (exp_pos _).le) (gauss_half au ru) (gauss_half av rv) (gauss_half az rz) (gauss_half aw rw')
    (fun s => gauss_fin af rf (c s)) A
  rw [su, sv, sz, sw, sf] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h.trans (le_of_eq ?_))
  · simp only [← exp_add]
    congr 1
    unfold redSq
    ring
  · field_simp
    ring

/-- **The tail of the winding sum.** -/
theorem winding_tail {u v z w f R : ℝ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hw : 0 < w) (hf : 0 < f) (hR : 0 < R)
    (hu' : u ≤ R) (hv' : v ≤ R) (hz' : z ≤ R) (hw' : w ≤ R) (hf' : f ≤ R) (c : ℕ → ℝ)
    (A : Finset (ℕ × ℕ × ℕ × ℕ × ℤ)) (hA : ∀ j ∈ A, R ^ 2 < redSq u v z w f c j) :
    ∑ j ∈ A, ((√(redSq u v z w f c j)) ^ 11)⁻¹ ≤ 17 / 10 / (u * v * z * w * f * R ^ 6) := by
  classical
  -- the shell of each winding
  have hm : ∀ j : ℕ × ℕ × ℕ × ℕ × ℤ, ∃ m : ℕ, R ^ 2 < redSq u v z w f c j →
      ((√(redSq u v z w f c j)) ^ 11)⁻¹ ≤
        ((R * 2 ^ m) ^ 11)⁻¹ * (exp (5 / 2) * exp (-(5 / 2) * (redSq u v z w f c j / (R * 2 ^ m) ^ 2))) := by
    intro j
    by_cases hj : R ^ 2 < redSq u v z w f c j
    · have hR2 : 0 < R ^ 2 := by positivity
      obtain ⟨m, h1, h2⟩ := exists_nat_pow_near (x := redSq u v z w f c j / R ^ 2) (y := 4)
        ((one_le_div hR2).2 hj.le) (by norm_num)
      refine ⟨m, fun _ => ?_⟩
      have hρ : 0 < R * 2 ^ m := by positivity
      have hρ2 : (R * 2 ^ m) ^ 2 = R ^ 2 * 4 ^ m := by rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      have x1 : 1 ≤ redSq u v z w f c j / (R * 2 ^ m) ^ 2 := by
        rw [one_le_div (by positivity), hρ2]
        rwa [le_div_iff₀ hR2, mul_comm] at h1
      have x4 : redSq u v z w f c j / (R * 2 ^ m) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity), hρ2]
        rw [div_lt_iff₀ hR2, pow_succ] at h2
        linarith
      have h3 := shell_le x1 x4
      have e1 : √(redSq u v z w f c j) = (R * 2 ^ m) * √(redSq u v z w f c j / (R * 2 ^ m) ^ 2) := by
        rw [sqrt_div' _ (by positivity), sqrt_sq hρ.le]
        field_simp
      rw [e1, mul_pow, mul_inv, ← exp_add]
      refine mul_le_mul_of_nonneg_left (h3.trans (le_of_eq ?_)) (by positivity)
      congr 1
      ring
    · exact ⟨0, fun h => absurd h hj⟩
  choose m hm using hm
  obtain ⟨M, hM⟩ : ∃ M, ∀ j ∈ A, m j < M := ⟨A.sup m + 1, fun j hj => Nat.lt_succ_of_le (Finset.le_sup hj)⟩
  set V := u * v * z * w * f with hV
  have hV0 : 0 < V := by positivity
  set K := (√(2 * π / 5)) ^ 5 * (51 / 49) ^ 5 / 16 with hK
  have hK0 : 0 ≤ K := by positivity
  calc ∑ j ∈ A, ((√(redSq u v z w f c j)) ^ 11)⁻¹
      ≤ ∑ j ∈ A, ∑ i ∈ Finset.range M,
          ((R * 2 ^ i) ^ 11)⁻¹ * (exp (5 / 2) * exp (-(5 / 2) * (redSq u v z w f c j / (R * 2 ^ i) ^ 2))) := by
        refine Finset.sum_le_sum fun j hj => (hm j (hA j hj)).trans ?_
        exact Finset.single_le_sum (f := fun i => ((R * 2 ^ i) ^ 11)⁻¹ *
          (exp (5 / 2) * exp (-(5 / 2) * (redSq u v z w f c j / (R * 2 ^ i) ^ 2)))) (fun i _ => by positivity)
          (Finset.mem_range.2 (hM j hj))
    _ = ∑ i ∈ Finset.range M, ((R * 2 ^ i) ^ 11)⁻¹ * (exp (5 / 2) *
          ∑ j ∈ A, exp (-(5 / 2) * (redSq u v z w f c j / (R * 2 ^ i) ^ 2))) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range M, exp (5 / 2) * K / (V * R ^ 6) * (1 / 64) ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hρ : 0 < R * 2 ^ i := by positivity
        have hRρ : R ≤ R * 2 ^ i := le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))
        have h4 := shell_sum hu hv hz hw hf hρ (hu'.trans hRρ) (hv'.trans hRρ) (hz'.trans hRρ) (hw'.trans hRρ)
          (hf'.trans hRρ) c A
        calc _ ≤ ((R * 2 ^ i) ^ 11)⁻¹ * (exp (5 / 2) * (K * (R * 2 ^ i) ^ 5 / V)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (exp_pos _).le) (by positivity)
          _ = exp (5 / 2) * K / (V * R ^ 6) * ((2 ^ i) ^ 6)⁻¹ := by field_simp
          _ = _ := by
            congr 1
            rw [one_div, inv_pow, ← pow_mul, mul_comm i 6, pow_mul]
            norm_num
    _ ≤ exp (5 / 2) * K / (V * R ^ 6) * (64 / 63) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h5 := (summable_geometric_of_lt_one (r := (1 / 64 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum
          (Finset.range M) fun i _ => by positivity
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h5
        exact h5.trans (by norm_num)
    _ ≤ 17 / 10 / (V * R ^ 6) := by
        have e52 : exp (5 / 2) ≤ 12.19 := by
          have h6 : exp (5 / 2) ^ 2 ≤ 12.19 ^ 2 := by
            have : exp (5 / 2) ^ 2 = exp 1 ^ 5 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
            rw [this]
            exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5).trans (by norm_num)
          exact (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) two_ne_zero).1 h6
        have hsq : √(2 * π / 5) ≤ 1.1211 := by
          rw [sqrt_le_left (by norm_num)]
          have := pi_lt_d4
          norm_num
          linarith
        have hK1 : K ≤ 1.1211 ^ 5 * (51 / 49) ^ 5 / 16 := by
          rw [hK]
          have := pow_le_pow_left₀ (sqrt_nonneg _) hsq 5
          nlinarith
        have h7 : exp (5 / 2) * K ≤ 12.19 * (1.1211 ^ 5 * (51 / 49) ^ 5 / 16) :=
          mul_le_mul e52 hK1 hK0 (by norm_num)
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine (mul_le_mul_of_nonneg_right h7 (by norm_num)).trans (by norm_num)

end RH.ReferenceWell
