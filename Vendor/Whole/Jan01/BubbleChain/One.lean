import Vendor.Whole.Jan01.BubbleChain.Moments

/-!
# The bubble chain, steps 3 and 4 for one bubble: the regular split at `u = 1`, and `chain 1 = 119/36 − 2ζ(2)`

Tom, 2027-01-01: "Do these steps in order, then stop: … 3. The regular split of u(A + B log u)ⁿ at u = 1  4. chain 1 = 119/36 − 2ζ(2)".
Plan: `dag/plans/2027-01-01_bubble_chain_lean.md`.

**The split.** Every term of `u (A + B log u)ⁿ` with a pole of order `i` at `u = 1` is written with the regular piece
`R₁ᵢ(u) = (log u + Σ_{m=1}^{i−1} (1 − u)ᵐ/m)/(1 − u)ⁱ`: the logarithm less its Taylor polynomial of degree `i − 1` at `u = 1`, over
the pole. What is left is a Laurent polynomial in `1 − u` with only negative powers, and since the whole integrand is integrable
it is zero. For one bubble (`split_one`):
`u (A + B log u) = (4/3) R₁₃ − (10/3) R₁₂ + 2 R₁₁ + 7/9 + (5/9)(1 − u) + (1/3) u log u`; the poles `1/(1 − u)²` and `1/(1 − u)` of
`u A` and of `u B log u` cancel exactly.

* **`negR1_hasSum`**: `−R₁ᵢ(u) = Σⱼ (1 − u)ʲ/(j + i)`, from Mathlib's series of `log(1 − s)`. So `0 ≤ −R₁ᵢ ≤ −R₁₁ = (−log u)/(1 − u)`,
  which is integrable (`negR11_integrable`, through `u = e^{−η}`): every regular piece is integrable (`R1_integrable`).
* **`integral_R1`**: `∫₀¹ R₁ᵢ = −Σⱼ 1/((j + 1)(j + i))`, term by term; `R1_one_val`, `R1_two_val`, `R1_three_val`: `−ζ(2)`, `−1`, `−3/4`.
* **`chain_one`**: `chain 1 = 119/36 − 2ζ(2)`, and **`chain_one_pi`**: `= 119/36 − π²/3`, Petermann's one-bubble term of `C₂`,
  from the tree's own loop.

**What it teaches.** The `ζ(2)` of the one-bubble graph is the simple pole of `coth(η/2)` against one logarithm; the higher poles
give only rationals (`−1`, `−3/4`). In the bigger graphs the same holds with higher powers of the logarithm, which bring `ζ(3), …`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory Filter Topology
open scoped Nat

/-- The regular piece: `log u` less its Taylor polynomial of degree `i − 1` at `u = 1`, over `(1 − u)ⁱ`. -/
def R1 (i : ℕ) (u : ℝ) : ℝ := (log u + ∑ m ∈ Finset.range (i - 1), (1 - u) ^ (m + 1) / ((m : ℝ) + 1)) / (1 - u) ^ i

/-! ## Each piece is a series with positive terms -/

theorem hasSum_congr_fun' {f g : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (e : ∀ j, f j = g j) : HasSum g a := by
  rwa [show f = g from funext e] at h

theorem hasSum_congr_sum' {f : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (e : a = b) : HasSum f b := e ▸ h

theorem hasSum_unique_of_eq {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (h2 : HasSum g b) (e : ∀ j, f j = g j) : a = b :=
  (hasSum_congr_fun' h e).unique h2

theorem negR1_hasSum (i' : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasSum (fun j : ℕ => (1 - u) ^ j / ((j : ℝ) + (i' + 1))) (-R1 (i' + 1) u) := by
  obtain ⟨h0, h1⟩ := hu
  set s := 1 - u with hs
  have hs0 : 0 < s := by linarith
  have hs1 : |s| < 1 := by rw [abs_of_pos hs0]; linarith
  have H := Real.hasSum_pow_div_log_of_abs_lt_one hs1
  rw [show 1 - s = u by ring] at H
  have H2 := (hasSum_nat_add_iff' i').2 H
  have H3 := H2.mul_left ((s ^ (i' + 1))⁻¹)
  have hsi : s ^ (i' + 1) ≠ 0 := pow_ne_zero _ hs0.ne'
  refine hasSum_congr_sum' (hasSum_congr_fun' H3 ?_) ?_
  · intro j
    push_cast
    rw [show j + i' + 1 = j + (i' + 1) by ring]
    field_simp
    ring
  · unfold R1
    rw [show i' + 1 - 1 = i' by omega]
    field_simp
    ring

theorem negR1_nonneg (i' : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 ≤ -R1 (i' + 1) u := by
  refine (negR1_hasSum i' hu).nonneg fun j => ?_
  have : 0 ≤ 1 - u := by linarith [hu.2]
  positivity

theorem negR1_le (i' : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 1) : -R1 (i' + 1) u ≤ -R1 1 u := by
  refine hasSum_le (fun j => ?_) (negR1_hasSum i' hu) (negR1_hasSum 0 hu)
  have h0 : 0 ≤ (1 - u) ^ j := pow_nonneg (by linarith [hu.2]) _
  have : (0 : ℝ) ≤ i' := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_left h0 (by positivity) (by push_cast; linarith)

theorem R1_one_eq (u : ℝ) : R1 1 u = log u / (1 - u) := by simp [R1]

/-! ## Integrability -/

theorem R1_continuousOn (i : ℕ) : ContinuousOn (R1 i) (Ioo 0 1) := by
  unfold R1
  refine ContinuousOn.div (ContinuousOn.add (continuousOn_log.mono fun u hu => (ne_of_gt hu.1)) (by fun_prop)) (by fun_prop)
    fun u hu => pow_ne_zero _ (by linarith [hu.2])

theorem eta_pole_integrable : IntegrableOn (fun η : ℝ => η * exp (-η) / (1 - exp (-η))) (Ioi 0) := by
  have hg : IntegrableOn (fun η : ℝ => η ^ 1 * exp (-(1 * η)) + η ^ 0 * exp (-(1 * η))) (Ioi 0) :=
    (moment_integrable 1 one_pos).add (moment_integrable 0 one_pos)
  have hcont : ContinuousOn (fun η : ℝ => η * exp (-η) / (1 - exp (-η))) (Ioi 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun η hη => by
      have : exp (-η) < 1 := exp_lt_one_iff.2 (by simpa using hη); linarith
  refine hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun η hη => ?_))
  have hη : (0 : ℝ) < η := hη
  have he : exp (-η) < 1 := exp_lt_one_iff.2 (by linarith)
  have hd : 0 < 1 - exp (-η) := by linarith
  have hpos : 0 ≤ η * exp (-η) / (1 - exp (-η)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos, div_le_iff₀ hd]
  have hx : (η + 1) * exp (-η) ≤ 1 := by
    have := add_one_le_exp η
    rw [exp_neg]; rw [mul_inv_le_iff₀ (exp_pos η)]; linarith
  simp only [pow_one, pow_zero, one_mul]
  nlinarith [exp_pos (-η)]

theorem negR11_integrable : IntegrableOn (fun u : ℝ => -R1 1 u) (Ioo 0 1) := by
  rw [← image_exp_neg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun η _ => exp_neg_deriv η) exp_neg_injOn]
  refine eta_pole_integrable.congr_fun (fun η _ => ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_neg, abs_of_pos (exp_pos _), R1_one_eq, log_exp]
  ring

/-- **Every regular piece is integrable on `(0, 1)`.** -/
theorem R1_integrable (i' : ℕ) : IntegrableOn (R1 (i' + 1)) (Ioo 0 1) := by
  refine negR11_integrable.mono' ((R1_continuousOn _).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun u hu => ?_))
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [negR1_nonneg i' hu])]
  exact negR1_le i' hu

/-! ## The values -/

theorem integral_one_sub_pow (j : ℕ) : ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ j = 1 / ((j : ℝ) + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ j) 1]
  simp [integral_pow]

theorem pow_integrableOn (j : ℕ) : IntegrableOn (fun u : ℝ => (1 - u) ^ j) (Ioo 0 1) :=
  ((by fun_prop : Continuous fun u : ℝ => (1 - u) ^ j).integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- **`∫₀¹ R₁ᵢ = −Σⱼ 1/((j + 1)(j + i))`.** -/
theorem integral_R1 (i' : ℕ) :
    HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + (i' + 1)))) (-∫ u in Ioo (0 : ℝ) 1, R1 (i' + 1) u) := by
  set F : ℕ → ℝ → ℝ := fun j u => (1 - u) ^ j / ((j : ℝ) + (i' + 1)) with hF
  have hint : ∀ j, Integrable (F j) (volume.restrict (Ioo 0 1)) := fun j => (pow_integrableOn j).div_const _
  have hval : ∀ j : ℕ, ∫ u in Ioo (0 : ℝ) 1, F j u = 1 / (((j : ℝ) + 1) * ((j : ℝ) + (i' + 1))) := fun j => by
    simp only [hF]
    rw [integral_div, integral_one_sub_pow]
    field_simp
  have hnorm : ∀ j : ℕ, ∫ u in Ioo (0 : ℝ) 1, ‖F j u‖ = ∫ u in Ioo (0 : ℝ) 1, F j u := fun j =>
    setIntegral_congr_fun measurableSet_Ioo fun u hu => Real.norm_of_nonneg (by
      simp only [hF]; have : 0 ≤ 1 - u := by linarith [hu.2]
      positivity)
  have hsum : Summable fun j : ℕ => ∫ u in Ioo (0 : ℝ) 1, ‖F j u‖ := by
    simp_rw [hnorm, hval]
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (summable_zr (le_refl 2))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ i' := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  simp_rw [hval] at key
  have e : ∫ u in Ioo (0 : ℝ) 1, ∑' j, F j u = -∫ u in Ioo (0 : ℝ) 1, R1 (i' + 1) u := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu => (negR1_hasSum i' hu).tsum_eq
  rwa [e] at key

theorem telescope {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hmono : ∀ j, f (j + 1) ≤ f j) :
    HasSum (fun j => f j - f (j + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sub_nonneg.2 (hmono j))]
  simp_rw [Finset.sum_range_sub']
  simpa using (tendsto_const_nhds (x := f 0)).sub hf

theorem R1_one_val : ∫ u in Ioo (0 : ℝ) 1, R1 1 u = -zr 2 := by
  have h := integral_R1 0
  rw [Nat.zero_add] at h
  have h2 : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (zr 2) := (summable_zr (le_refl 2)).hasSum
  have := hasSum_unique_of_eq h h2 fun j => by push_cast; ring
  linarith

theorem R1_two_val : ∫ u in Ioo (0 : ℝ) 1, R1 2 u = -1 := by
  have h := integral_R1 1
  rw [show (1 : ℕ) + 1 = 2 from rfl] at h
  have ht := telescope (f := fun j : ℕ => 1 / ((j : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j => by push_cast; exact one_div_le_one_div_of_le (by positivity) (by linarith))
  have := hasSum_unique_of_eq h ht fun j => by push_cast; field_simp; ring
  norm_num at this
  linarith

theorem R1_three_val : ∫ u in Ioo (0 : ℝ) 1, R1 3 u = -(3 / 4) := by
  have h := integral_R1 2
  rw [show (2 : ℕ) + 1 = 3 from rfl] at h
  have a : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have b : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    refine (a.comp (tendsto_add_atTop_nat 1)).congr fun j => ?_
    simp only [Function.comp]; push_cast; ring
  have hf : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by simpa using a.add b
  have ht := telescope hf fun j => by
    push_cast
    have h1 : 1 / ((j : ℝ) + 1 + 1) ≤ 1 / ((j : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / ((j : ℝ) + 1 + 2) ≤ 1 / ((j : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have ht2 := ht.mul_left (1 / 2)
  have := hasSum_unique_of_eq h ht2 fun j => by push_cast; field_simp; ring
  norm_num at this
  linarith

/-! ## The split and the value -/

/-- **The regular split of the one-bubble integrand.** -/
theorem split_one {u : ℝ} (hu : u ∈ Ioo 0 1) :
    chainU 1 u = 4 / 3 * R1 3 u - 10 / 3 * R1 2 u + 2 * R1 1 u + (7 / 9 + 5 / 9 * (1 - u)) + 1 / 3 * (u * log u) := by
  have hs : 1 - u ≠ 0 := by linarith [hu.2]
  unfold chainU A B cU R1
  simp only [pow_one, show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl, show (1 : ℕ) - 1 = 0 from rfl,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one]
  field_simp
  ring

theorem ulog_integrable : IntegrableOn (fun u : ℝ => u * log u) (Ioo 0 1) := by
  rw [← image_exp_neg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun η _ => exp_neg_deriv η) exp_neg_injOn]
  refine ((moment_integrable 1 two_pos).neg).congr_fun (fun η _ => ?_) measurableSet_Ioi
  simp only [Pi.neg_apply]
  rw [smul_eq_mul, abs_neg, abs_of_pos (exp_pos _), log_exp, pow_one, show -(2 * η) = -η + -η by ring, exp_add]
  ring

theorem ulog_val : ∫ u in Ioo (0 : ℝ) 1, u * log u = -(1 / 4) := by
  rw [← image_exp_neg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun η _ => exp_neg_deriv η)
    exp_neg_injOn]
  have hm := moment 1 (m := 2) two_pos
  rw [show -(1 / 4 : ℝ) = -((1 ! : ℝ) / 2 ^ (1 + 1)) by norm_num, ← hm, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun η _ => ?_
  rw [smul_eq_mul, abs_neg, abs_of_pos (exp_pos _), log_exp, pow_one, show -(2 * η) = -η + -η by ring, exp_add]
  ring

theorem poly_val : ∫ u in Ioo (0 : ℝ) 1, (7 / 9 + 5 / 9 * (1 - u)) = 7 / 9 + 5 / 18 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => 7 / 9 * x + 5 / 9 * (x - x ^ 2 / 2)) (7 / 9 + 5 / 9 * (1 - x)) x :=
    fun x _ => by
      have := ((hasDerivAt_id x).const_mul (7 / 9 : ℝ)).add (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).const_mul (5 / 9 : ℝ))
      refine this.congr_deriv ?_
      simp only [id, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => 7 / 9 + 5 / 9 * (1 - x)).intervalIntegrable 0 1)]
  norm_num

theorem poly_integrable : IntegrableOn (fun u : ℝ => 7 / 9 + 5 / 9 * (1 - u)) (Ioo 0 1) :=
  ((by fun_prop : Continuous fun u : ℝ => 7 / 9 + 5 / 9 * (1 - u)).integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- **The graph with one bubble: `chain 1 = 119/36 − 2ζ(2)`.** -/
theorem chain_one : chain 1 = 119 / 36 - 2 * zr 2 := by
  rw [chain_eq_u, setIntegral_congr_fun measurableSet_Ioo fun u hu => split_one hu]
  have i3 : Integrable (fun x => 4 / 3 * R1 3 x) (volume.restrict (Ioo 0 1)) := (R1_integrable 2).const_mul (4 / 3)
  have i2 : Integrable (fun x => 10 / 3 * R1 2 x) (volume.restrict (Ioo 0 1)) := (R1_integrable 1).const_mul (10 / 3)
  have i1 : Integrable (fun x => 2 * R1 1 x) (volume.restrict (Ioo 0 1)) := (R1_integrable 0).const_mul 2
  have iu : Integrable (fun x : ℝ => 1 / 3 * (x * log x)) (volume.restrict (Ioo 0 1)) := ulog_integrable.const_mul (1 / 3)
  have i32 : Integrable (fun x => 4 / 3 * R1 3 x - 10 / 3 * R1 2 x) (volume.restrict (Ioo 0 1)) := i3.sub i2
  have i321 : Integrable (fun x => 4 / 3 * R1 3 x - 10 / 3 * R1 2 x + 2 * R1 1 x) (volume.restrict (Ioo 0 1)) := i32.add i1
  have i321p : Integrable (fun x => 4 / 3 * R1 3 x - 10 / 3 * R1 2 x + 2 * R1 1 x + (7 / 9 + 5 / 9 * (1 - x)))
      (volume.restrict (Ioo 0 1)) := i321.add poly_integrable
  rw [integral_add i321p iu, integral_add i321 poly_integrable, integral_add i32 i1, integral_sub i3 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, R1_three_val, R1_two_val, R1_one_val,
    poly_val, ulog_val]
  ring

/-- **In `π`: `chain 1 = 119/36 − π²/3`**, Petermann's one-bubble term of `C₂`. -/
theorem chain_one_pi : chain 1 = 119 / 36 - π ^ 2 / 3 := by
  rw [chain_one, zr_two]; ring

end RH.BubbleChain

end
