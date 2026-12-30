import Vendor.Whole.Dec29.TwistedTorus.Rate

/-!
# Laplace's method with an absolute remainder

Tom, 2026-12-30: "Widen the window: Push the proved boxes from β^(1/66) up towards β^(1/4), where gain can start".

`RH.TwistedTorus.laplace_rate` asks that the function be its quadratic part `q` up to a relative error `η` with `n η ≤ ε`, `n` the dimension, on a ball outside of which even the bound `e^{−βc|h|²}`, paid for with `(√(2C/c))ⁿ`, is nothing. In a box of
side `m` the dimension is `m⁴`, and both are far from what a Gaussian field does: its typical size does not grow with `n`, and its tail costs a logarithm of `n`.

* `exists_dual`, **`exp_linear`**: for `q` a sum of squares with `q ≥ c|h|²`, a linear function `φ` with `|φ h| ≤ |h|` has `∫ e^{−aq + sφ} ≤ e^{s²/4ac} ∫ e^{−aq}`, by moving the centre.
* **`gauss_tail`**: so the part of the Gaussian outside the ball `r` is at most `M e^{−acr²/4}` of it, `M` the number of linear functions that see the norm.
* **`laplace_abs`**: if `|f − q| ≤ θ q + B |h|⁴/θ` for every `θ` in `(0, 1]`, then `(√β)ⁿ ∫ e^{−βf}` is `∫ e^{−q}` up to `6ε`, under conditions that ask about `n B/c²` for `β`, up to logarithms. On the shell `ρ ≤ |h| < 2ρ` the `θ` is chosen
  for that shell, and both its costs are then a fraction of `βcρ²`, which is what the tail gains.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SwapGrowth

open MeasureTheory Filter Topology Metric Set Real RH.TwistedTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-! ## The tail of a Gaussian -/

section tail

variable {κ W : Type*} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {L : E →L[ℝ] (κ → W)} {q : E → ℝ} {c : ℝ}

/-- Every linear function is a product with one vector, in the form of a positive sum of squares. -/
theorem exists_dual (hq : ∀ h, q h = 1 / 2 * ∑ k, ‖L h k‖ ^ 2) (hc : 0 < c) (hl : ∀ h, c * ‖h‖ ^ 2 ≤ q h) (φ : E →ₗ[ℝ] ℝ) : ∃ h₀, ∀ h, ∑ k, inner ℝ (L h₀ k) (L h k) = φ h := by
  let A : E →ₗ[ℝ] Module.Dual ℝ E := LinearMap.mk₂ ℝ (fun h h' => ∑ k, inner ℝ (L h k) (L h' k))
    (fun h h' h'' => by simp only [map_add, Pi.add_apply, inner_add_left, Finset.sum_add_distrib])
    (fun s h h' => by simp only [map_smul, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum, smul_eq_mul])
    (fun h h' h'' => by simp only [map_add, Pi.add_apply, inner_add_right, Finset.sum_add_distrib])
    (fun s h h' => by simp only [map_smul, Pi.smul_apply, real_inner_smul_right, Finset.mul_sum, smul_eq_mul])
  have hA : ∀ h h', A h h' = ∑ k, inner ℝ (L h k) (L h' k) := fun h h' => rfl
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun h h0 => by
    have h1 := hA h h
    rw [h0, LinearMap.zero_apply] at h1
    simp only [real_inner_self_eq_norm_sq] at h1
    have h2 := hl h
    rw [hq, ← h1, mul_zero] at h2
    have h3 : ‖h‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖h‖]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm).1 hinj
  obtain ⟨h₀, h⟩ := hsurj φ
  exact ⟨h₀, fun h' => by rw [← hA, h]⟩

/-- **The exponential of a linear function against a Gaussian**: the centre moves, and that costs `s²/4ac`. -/
theorem exp_linear (hQ : QForm q) (hq : ∀ h, q h = 1 / 2 * ∑ k, ‖L h k‖ ^ 2) (hc : 0 < c) (hl : ∀ h, c * ‖h‖ ^ 2 ≤ q h) (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ h, φ h ≤ ‖h‖) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Integrable (fun h => exp (-(a * q h) + s * φ h)) μ ∧ ∫ h, exp (-(a * q h) + s * φ h) ∂μ ≤ exp (s ^ 2 / (4 * a * c)) * ∫ h, exp (-(a * q h)) ∂μ := by
  obtain ⟨h₀, h0⟩ := exists_dual hq hc hl φ
  have h1 : φ h₀ = 2 * q h₀ := by rw [← h0, hq]; simp only [real_inner_self_eq_norm_sq]; ring
  have h2 : ∀ h, q (h - (s / a) • h₀) = q h + (s / a) ^ 2 * q h₀ - s / a * φ h := fun h => by
    rw [hq, hq h, hq h₀, ← h0]
    have : ∀ k, ‖L (h - (s / a) • h₀) k‖ ^ 2 = ‖L h k‖ ^ 2 + (s / a) ^ 2 * ‖L h₀ k‖ ^ 2 - 2 * (s / a) * inner ℝ (L h₀ k) (L h k) := fun k => by
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have h3 : ∀ h, -(a * q h) + s * φ h = s ^ 2 / a * q h₀ + -(a * q (h - (s / a) • h₀)) := fun h => by rw [h2]; field_simp; ring
  have h4 : q h₀ ≤ 1 / (4 * c) := by
    have a1 := hφ h₀
    rw [h1] at a1
    have a2 := hl h₀
    have a3 := hQ.nonneg h₀
    have a4 : (2 * q h₀) ^ 2 ≤ ‖h₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
    rw [le_div_iff₀ (by positivity)]
    by_contra hcon
    push Not at hcon
    have a5 : c * (2 * q h₀) ^ 2 ≤ q h₀ := (mul_le_mul_of_nonneg_left a4 hc.le).trans a2
    have a6 : 0 < q h₀ := lt_of_le_of_ne a3 fun h => by rw [← h] at hcon; norm_num at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon a6]
  have hi := (hQ.integrable μ ha).comp_sub_right ((s / a) • h₀)
  simp only [h3, exp_add]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun h => exp (-(a * q h))) ((s / a) • h₀)]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (integral_nonneg fun _ => (exp_pos _).le)
  calc s ^ 2 / a * q h₀ ≤ s ^ 2 / a * (1 / (4 * c)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- **The tail of a Gaussian costs the number of linear functions that see the norm.** -/
theorem gauss_tail (hQ : QForm q) (hq : ∀ h, q h = 1 / 2 * ∑ k, ‖L h k‖ ^ 2) (hc : 0 < c) (hl : ∀ h, c * ‖h‖ ^ 2 ≤ q h) {J : Type*} [Fintype J] (φ : J → E →ₗ[ℝ] ℝ) (hφ : ∀ j h, φ j h ≤ ‖h‖)
    (hs : ∀ h, ∃ j, ‖h‖ ≤ 2 * φ j h) {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    ∫ h, {h : E | r ≤ ‖h‖}.indicator (fun h => exp (-(a * q h))) h ∂μ ≤ Fintype.card J * exp (-(a * c * r ^ 2 / 4)) * ∫ h, exp (-(a * q h)) ∂μ := by
  set s := a * c * r with hsd
  have hs0 : 0 ≤ s := by positivity
  have e := fun j => exp_linear μ hQ hq hc hl (φ j) (hφ j) ha s
  have hmeas : MeasurableSet {h : E | r ≤ ‖h‖} := measurableSet_le measurable_const measurable_norm
  have h1 : ∫ h, {h : E | r ≤ ‖h‖}.indicator (fun h => exp (-(a * q h))) h ∂μ ≤ ∫ h, ∑ j, exp (-(s * (r / 2))) * exp (-(a * q h) + s * φ j h) ∂μ := by
    refine integral_mono ((hQ.integrable μ ha).indicator hmeas) (integrable_finsetSum _ fun j _ => (e j).1.const_mul _) fun h => ?_
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ exp (-(s * (r / 2))) * exp (-(a * q h) + s * φ j h) := fun j _ => by positivity
    by_cases hh : r ≤ ‖h‖
    · obtain ⟨j, hj⟩ := hs h
      refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ j))
      show indicator _ _ h ≤ _
      rw [indicator_of_mem (show h ∈ {h : E | r ≤ ‖h‖} from hh), ← exp_add, exp_le_exp]
      nlinarith
    · show indicator _ _ h ≤ _
      rw [indicator_of_notMem (show h ∉ {h : E | r ≤ ‖h‖} from hh)]
      exact Finset.sum_nonneg hnn
  refine h1.trans ?_
  rw [integral_finsetSum _ fun j _ => (e j).1.const_mul _]
  simp only [integral_const_mul]
  refine (Finset.sum_le_card_nsmul _ _ (exp (-(a * c * r ^ 2 / 4)) * ∫ h, exp (-(a * q h)) ∂μ) fun j _ => ?_).trans (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul]; ring))
  refine (mul_le_mul_of_nonneg_left (e j).2 (exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc, ← exp_add]
  congr 2
  rw [hsd]; field_simp; ring

end tail

/-! ## Laplace's method -/

lemma inv_sqrt_pow_le {η : ℝ} (h1 : η ≤ 1 / 2) (h0 : 0 ≤ η) (n : ℕ) : (√(1 - η) ^ n)⁻¹ ≤ exp (n * η) := by
  have h : (√(1 - η))⁻¹ ≤ exp η := by
    rw [inv_le_comm₀ (sqrt_pos.2 (by linarith)) (exp_pos _), ← exp_neg]
    refine le_sqrt_of_sq_le ?_
    rw [← exp_nat_mul]
    have h2 := one_sub_inv_le_log_of_pos (show 0 < 1 - η by linarith)
    have h3 : -(2 * η) ≤ 1 - (1 - η)⁻¹ := by
      rw [neg_le_sub_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    calc exp (((2 : ℕ) : ℝ) * -η) ≤ exp (log (1 - η)) := exp_le_exp.2 (by push_cast; linarith)
      _ = 1 - η := exp_log (by linarith)
  rw [← inv_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) h n

lemma shell_sum {x : ℝ} (hx : 1 ≤ x) (J : ℕ) : ∑ j ∈ Finset.range J, exp (-(x * 4 ^ j)) ≤ 2 * exp (-x) := by
  have h : ∀ j : ℕ, exp (-(x * 4 ^ j)) ≤ exp (-x) * (1 / 2) ^ j := fun j => by
    have h1 : (1 : ℝ) + 3 * j ≤ 4 ^ j := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) j
      norm_num at this ⊢; linarith
    have h2 : (1 / 2 : ℝ) ^ j = exp (-(j * log 2)) := by rw [exp_neg, mul_comm, exp_mul, exp_log two_pos, rpow_natCast, one_div, inv_pow]
    rw [h2, ← exp_add, exp_le_exp]
    have h3 : log 2 ≤ 1 := (log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x by linarith)
    have h6 := mul_le_mul_of_nonneg_left h3 h4
    have h7 := mul_le_mul_of_nonneg_right hx h4
    linarith
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le J) (exp_pos _).le

variable {q f : E → ℝ} {z : E} {c C B M r₀ R R₁ ε β : ℝ}

/-- The two costs on the shell `ρ`, against the gain of its tail. -/
lemma shell_cost {n : ℝ} (hn : 0 < n) (hc : 0 < c) (hβ : 0 < β) {ρ : ℝ} (hρ : 0 < ρ) (h1 : 65536 * n * B ≤ β * c ^ 2) (h2 : 2048 * B * ρ ^ 2 ≤ c) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ β * (B * (2 * ρ) ^ 4 / θ) + n * θ - β * (1 - θ) * c * ρ ^ 2 / 4 ≤ -(β * c * ρ ^ 2 / 16) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set y := β * c * ρ ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have k2 : 32 * β * B * ρ ^ 4 ≤ y / 64 := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ β * ρ ^ 2 by positivity)
    rw [hy]; nlinarith
  by_cases h : y / (64 * n) ≤ 1 / 2
  · refine ⟨y / (64 * n), by positivity, h, ?_⟩
    have e1 : β * (B * (2 * ρ) ^ 4 / (y / (64 * n))) = 1024 * n * B * ρ ^ 2 / c := by rw [hy]; field_simp; ring
    have e2 : n * (y / (64 * n)) = y / 64 := by field_simp
    have k1 : 1024 * n * B * ρ ^ 2 / c ≤ y / 64 := by
      rw [div_le_iff₀ hc, hy]
      have := mul_le_mul_of_nonneg_right h1 hρ2.le
      nlinarith
    have k3 : y / 2 ≤ β * (1 - y / (64 * n)) * c * ρ ^ 2 := by
      have : β * (1 - y / (64 * n)) * c * ρ ^ 2 = (1 - y / (64 * n)) * y := by rw [hy]; ring
      rw [this]; nlinarith
    rw [e1, e2]; linarith
  · push Not at h
    refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
    have e1 : β * (B * (2 * ρ) ^ 4 / (1 / 2)) = 32 * β * B * ρ ^ 4 := by ring
    have k1 : n * (1 / 2) ≤ y / 64 := by rw [lt_div_iff₀ (by positivity)] at h; linarith
    have e2 : β * (1 - 1 / 2) * c * ρ ^ 2 / 4 = y / 8 := by rw [hy]; ring
    rw [e1, e2]; linarith

set_option maxHeartbeats 1600000 in
/-- **Laplace's method with an absolute remainder.** -/
theorem laplace_abs (hq : QForm q) (hc : 0 < c) (hC : 0 < C) (hlow : ∀ h, c * ‖h‖ ^ 2 ≤ q h) (hup : ∀ h, q h ≤ C * ‖h‖ ^ 2) (hm : Measurable f) (hf : ∀ x, c * ‖x - z‖ ^ 2 ≤ f x) (hB : 0 ≤ B)
    (hloc : ∀ x, ‖x - z‖ < R₁ → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → |f x - q (x - z)| ≤ θ * q (x - z) + B * ‖x - z‖ ^ 4 / θ) (hM : 0 ≤ M)
    (htail : ∀ a : ℝ, 0 < a → ∀ r : ℝ, 0 ≤ r → ∫ h, {h : E | r ≤ ‖h‖}.indicator (fun h => exp (-(a * q h))) h ∂μ ≤ M * exp (-(a * c * r ^ 2 / 4)) * ∫ h, exp (-(a * q h)) ∂μ)
    (hn : 0 < Module.finrank ℝ E) (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) (hβ : 0 < β) (hr₀ : 0 < r₀) (hr : r₀ ≤ R) (hR : R ≤ R₁) (hx : 1 ≤ β * c * r₀ ^ 2 / 16) (h1 : 2 * M * exp (-(β * c * r₀ ^ 2 / 16)) ≤ ε)
    (h2 : β * B * r₀ ^ 4 * Module.finrank ℝ E ≤ ε ^ 2) (h3 : 65536 * Module.finrank ℝ E * B ≤ β * c ^ 2) (h4 : 2048 * B * R ^ 2 ≤ c)
    (h5 : exp (-(β * c * R ^ 2 / 2)) * √(2 * C / c) ^ Module.finrank ℝ E ≤ ε) :
    (1 - 3 * ε) * ∫ h, exp (-q h) ∂μ ≤ (√β) ^ Module.finrank ℝ E * ∫ x, exp (-(β * f x)) ∂μ ∧ (√β) ^ Module.finrank ℝ E * ∫ x, exp (-(β * f x)) ∂μ ≤ (1 + 6 * ε) * ∫ h, exp (-q h) ∂μ := by
  set n := Module.finrank ℝ E with hnd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set I := ∫ h, exp (-q h) ∂μ with hI
  have hIpos : 0 < I := hq.integral_pos μ
  have hsn : 0 < (√β) ^ n := pow_pos (sqrt_pos.2 hβ) n
  have hmeas : ∀ r : ℝ, MeasurableSet {h : E | r ≤ ‖h‖} := fun r => measurableSet_le measurable_const measurable_norm
  -- the Gaussians with a factor `s`
  have hG : ∀ s : ℝ, 0 < s → Integrable (fun x : E => exp (-(β * s * q (x - z)))) μ := fun s hs => (hq.integrable μ (mul_pos hβ hs)).comp_sub_right z
  have scale : ∀ s : ℝ, 0 < s → (√β) ^ n * ∫ x, exp (-(β * s * q (x - z))) ∂μ = (√s ^ n)⁻¹ * I := fun s hs => by
    have h := hq.integral_univ μ (mul_pos hβ hs) z
    rw [sqrt_mul hβ.le, mul_pow, ← hnd, ← hI] at h
    rw [eq_inv_mul_iff_mul_eq₀ (pow_pos (sqrt_pos.2 hs) n).ne', ← h]; ring
  let T : ℝ → ℝ → E → ℝ := fun s r x => {h : E | r ≤ ‖h‖}.indicator (fun h => exp (-(β * s * q h))) (x - z)
  have hT0 : ∀ s r x, 0 ≤ T s r x := fun s r x => indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hTi : ∀ s : ℝ, 0 < s → ∀ r, Integrable (T s r) μ := fun s hs r => ((hq.integrable μ (mul_pos hβ hs)).indicator (hmeas r)).comp_sub_right z
  have tail : ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 ≤ r → (√β) ^ n * ∫ x, T s r x ∂μ ≤ M * exp (-(β * s * c * r ^ 2 / 4)) * ((√s ^ n)⁻¹ * I) := fun s hs r hr => by
    have e1 : ∫ x, T s r x ∂μ = ∫ h, {h : E | r ≤ ‖h‖}.indicator (fun h => exp (-(β * s * q h))) h ∂μ := integral_sub_right_eq_self (fun h => {h : E | r ≤ ‖h‖}.indicator (fun h => exp (-(β * s * q h))) h) z
    have e2 : ∫ x, exp (-(β * s * q (x - z))) ∂μ = ∫ h, exp (-(β * s * q h)) ∂μ := integral_sub_right_eq_self (fun h => exp (-(β * s * q h))) z
    rw [← scale s hs, e1, e2]
    calc _ ≤ (√β) ^ n * (M * exp (-(β * s * c * r ^ 2 / 4)) * ∫ h, exp (-(β * s * q h)) ∂μ) := mul_le_mul_of_nonneg_left (htail _ (mul_pos hβ hs) r hr) hsn.le
      _ = _ := by ring
  -- the ball
  set θ₀ := ε / n with hθ₀
  have hθ0 : 0 < θ₀ := by positivity
  have hθn : n * θ₀ = ε := by rw [hθ₀]; field_simp
  have hθε : θ₀ ≤ ε := by rw [← hθn]; exact le_mul_of_one_le_left hθ0.le hn1
  obtain ⟨p1, p2⟩ := pow_sqrt_le hθ0.le (by linarith) hθn.le (show ε ≤ 1 by linarith)
  have hball : ∀ x, ‖x - z‖ < r₀ → β * |f x - q (x - z)| ≤ β * θ₀ * q (x - z) + ε := fun x hx' => by
    have a1 := hloc x (hx'.trans_le (hr.trans hR)) θ₀ hθ0 (by linarith)
    have a2 : ‖x - z‖ ^ 4 ≤ r₀ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hx'.le 4
    have a3 : β * (B * ‖x - z‖ ^ 4 / θ₀) ≤ ε := by
      have : β * (B * ‖x - z‖ ^ 4 / θ₀) ≤ β * (B * r₀ ^ 4 / θ₀) := by gcongr
      refine this.trans ?_
      have e : β * (B * r₀ ^ 4 / θ₀) = β * B * r₀ ^ 4 * n / ε := by rw [hθ₀]; field_simp
      rw [e, div_le_iff₀ hε0]; nlinarith
    calc β * |f x - q (x - z)| ≤ β * (θ₀ * q (x - z) + B * ‖x - z‖ ^ 4 / θ₀) := mul_le_mul_of_nonneg_left a1 hβ.le
      _ = β * θ₀ * q (x - z) + β * (B * ‖x - z‖ ^ 4 / θ₀) := by ring
      _ ≤ _ := by linarith
  set g : E → ℝ := fun x => exp (-(β * f x)) with hg
  have hgi0 : Integrable (fun x : E => exp (-(β * (c * ‖x - z‖ ^ 2)))) μ := by
    simpa only [mul_assoc] using (integrable_exp_norm_sq μ (show 0 < β * c by positivity)).comp_sub_right z
  have hle : ∀ x, g x ≤ exp (-(β * (c * ‖x - z‖ ^ 2))) := fun x => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hf x) hβ.le))
  have hgi : Integrable g μ := hgi0.mono' (by fun_prop) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle x)
  have hεe : exp ε ≤ 1 + 11 / 10 * ε := by
    have := abs_le.1 (abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, by linarith⟩ : |ε| ≤ 1))
    nlinarith [this.2]
  constructor
  · -- from below
    have a1 : ∀ x, exp (-ε) * exp (-(β * (1 + θ₀) * q (x - z))) - T (1 + θ₀) r₀ x ≤ g x := fun x => by
      by_cases hx' : r₀ ≤ ‖x - z‖
      · have e : T (1 + θ₀) r₀ x = exp (-(β * (1 + θ₀) * q (x - z))) := indicator_of_mem (show x - z ∈ {h : E | r₀ ≤ ‖h‖} from hx') _
        have h6 : exp (-ε) ≤ 1 := exp_le_one_iff.2 (by linarith)
        rw [e]
        have h7 := mul_le_of_le_one_left (exp_pos (-(β * (1 + θ₀) * q (x - z)))).le h6
        have h8 : 0 < g x := exp_pos _
        linarith
      · have e : T (1 + θ₀) r₀ x = 0 := indicator_of_notMem (show x - z ∉ {h : E | r₀ ≤ ‖h‖} from hx') _
        rw [e, sub_zero, ← exp_add]
        refine exp_le_exp.2 ?_
        have h6 := hball x (not_le.1 hx')
        have h7 := mul_le_mul_of_nonneg_left (le_abs_self (f x - q (x - z))) hβ.le
        linarith
    have hs : (0 : ℝ) < 1 + θ₀ := by linarith
    have a2 := integral_mono (((hG _ hs).const_mul (exp (-ε))).sub (hTi _ hs r₀)) hgi a1
    rw [integral_sub' ((hG _ hs).const_mul (exp (-ε))) (hTi _ hs r₀), integral_const_mul] at a2
    have a3 := mul_le_mul_of_nonneg_left a2 hsn.le
    have a4 := tail _ hs r₀ hr₀.le
    have a5 : (√(1 + θ₀) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by rw [one_le_sqrt]; linarith))
    have a6 : M * exp (-(β * (1 + θ₀) * c * r₀ ^ 2 / 4)) ≤ ε := by
      refine le_trans ?_ h1
      have : exp (-(β * (1 + θ₀) * c * r₀ ^ 2 / 4)) ≤ exp (-(β * c * r₀ ^ 2 / 16)) := by
        rw [exp_le_exp, neg_le_neg_iff]
        have h6 : 0 ≤ β * θ₀ * c * r₀ ^ 2 := by positivity
        have h7 : 0 ≤ β * c * r₀ ^ 2 := by positivity
        linarith
      linarith [mul_le_mul_of_nonneg_left this hM, mul_nonneg hM (exp_pos (-(β * c * r₀ ^ 2 / 16))).le]
    have a7 : M * exp (-(β * (1 + θ₀) * c * r₀ ^ 2 / 4)) * ((√(1 + θ₀) ^ n)⁻¹ * I) ≤ ε * I := by
      refine mul_le_mul a6 (mul_le_of_le_one_left hIpos.le a5) (by positivity) hε0.le
    have a8 := scale _ hs
    have a9 : (1 - ε) * ((1 - ε) * I) ≤ exp (-ε) * ((√(1 + θ₀) ^ n)⁻¹ * I) :=
      mul_le_mul (by linarith [add_one_le_exp (-ε)]) (mul_le_mul_of_nonneg_right p2 hIpos.le) (mul_nonneg (by linarith) hIpos.le) (exp_pos _).le
    rw [← a8] at a9
    have a10 : (√β) ^ n * (exp (-ε) * ∫ x, exp (-(β * (1 + θ₀) * q (x - z))) ∂μ - ∫ x, T (1 + θ₀) r₀ x ∂μ) =
      exp (-ε) * ((√β) ^ n * ∫ x, exp (-(β * (1 + θ₀) * q (x - z))) ∂μ) - (√β) ^ n * ∫ x, T (1 + θ₀) r₀ x ∂μ := by ring
    rw [a10] at a3
    have a11 : 0 ≤ ε ^ 2 * I := by positivity
    linarith
  · -- from above
    have hRpos : 0 < R := hr₀.trans_le hr
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (R / r₀) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ hr₀] at hJ
    let ρ : ℕ → ℝ := fun j => 2 ^ j * r₀
    have hρ : ∀ j, 0 < ρ j := fun j => by positivity
    have hsh : ∀ j, ρ j ≤ R → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ β * (B * (2 * ρ j) ^ 4 / θ) + n * θ - β * (1 - θ) * c * ρ j ^ 2 / 4 ≤ -(β * c * ρ j ^ 2 / 16) := fun j hj =>
      shell_cost hn' hc hβ (hρ j) h3 (le_trans (by have := pow_le_pow_left₀ (hρ j).le hj 2; gcongr) h4)
    choose! θ hθ1 hθ2 hθ3 using hsh
    let Q : ℕ → E → ℝ := fun j x => if ρ j ≤ R then exp (β * (B * (2 * ρ j) ^ 4 / θ j)) * T (1 - θ j) (ρ j) x else 0
    have hQ0 : ∀ j x, 0 ≤ Q j x := fun j x => by
      dsimp only [Q]
      split_ifs
      · exact mul_nonneg (exp_pos _).le (hT0 _ _ _)
      · exact le_rfl
    have hQi : ∀ j, Integrable (Q j) μ := fun j => by
      by_cases hj : ρ j ≤ R
      · have : Q j = fun x => exp (β * (B * (2 * ρ j) ^ 4 / θ j)) * T (1 - θ j) (ρ j) x := by funext x; exact if_pos hj
        rw [this]; exact (hTi _ (by linarith [hθ2 j hj]) _).const_mul _
      · have : Q j = fun _ => 0 := by funext x; exact if_neg hj
        rw [this]; exact integrable_zero _ _ _
    have hQb : ∀ j, (√β) ^ n * ∫ x, Q j x ∂μ ≤ M * exp (-(β * c * r₀ ^ 2 / 16 * 4 ^ j)) * I := fun j => by
      by_cases hj : ρ j ≤ R
      · have e : Q j = fun x => exp (β * (B * (2 * ρ j) ^ 4 / θ j)) * T (1 - θ j) (ρ j) x := by funext x; exact if_pos hj
        rw [e, integral_const_mul]
        have b1 := tail (1 - θ j) (by linarith [hθ2 j hj]) (ρ j) (hρ j).le
        have b2 := inv_sqrt_pow_le (hθ2 j hj) (hθ1 j hj).le n
        have b3 := hθ3 j hj
        have b5 : exp (β * (B * (2 * ρ j) ^ 4 / θ j) + n * θ j - β * (1 - θ j) * c * ρ j ^ 2 / 4) =
            exp (β * (B * (2 * ρ j) ^ 4 / θ j)) * exp (n * θ j) * exp (-(β * (1 - θ j) * c * ρ j ^ 2 / 4)) := by
          rw [← exp_add, ← exp_add]; congr 1
        have b4 : β * c * ρ j ^ 2 / 16 = β * c * r₀ ^ 2 / 16 * 4 ^ j := by
          show β * c * (2 ^ j * r₀) ^ 2 / 16 = _
          rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num; ring
        calc (√β) ^ n * (exp (β * (B * (2 * ρ j) ^ 4 / θ j)) * ∫ x, T (1 - θ j) (ρ j) x ∂μ) = exp (β * (B * (2 * ρ j) ^ 4 / θ j)) * ((√β) ^ n * ∫ x, T (1 - θ j) (ρ j) x ∂μ) := by ring
          _ ≤ exp (β * (B * (2 * ρ j) ^ 4 / θ j)) * (M * exp (-(β * (1 - θ j) * c * ρ j ^ 2 / 4)) * (exp (n * θ j) * I)) :=
              mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2 hIpos.le) (mul_nonneg hM (exp_pos _).le))) (exp_pos _).le
          _ = M * exp (β * (B * (2 * ρ j) ^ 4 / θ j) + n * θ j - β * (1 - θ j) * c * ρ j ^ 2 / 4) * I := by rw [b5]; ring
          _ ≤ M * exp (-(β * c * ρ j ^ 2 / 16)) * I := by gcongr
          _ = _ := by rw [b4]
      · have e : Q j = fun _ => 0 := by funext x; exact if_neg hj
        rw [e, integral_zero, mul_zero]; positivity
    let O : E → ℝ := (ball z R)ᶜ.indicator fun x => exp (-(β * (c * ‖x - z‖ ^ 2)))
    have hO0 : ∀ x, 0 ≤ O x := fun x => indicator_nonneg (fun _ _ => (exp_pos _).le) _
    have hOi : Integrable O μ := hgi0.indicator measurableSet_ball.compl
    have hOb : (√β) ^ n * ∫ x, O x ∂μ ≤ ε * I := by
      have e : ∫ x, O x ∂μ = ∫ x in (ball z R)ᶜ, exp (-(β * (c * ‖x - z‖ ^ 2))) ∂μ := integral_indicator measurableSet_ball.compl
      rw [e]
      exact (tail_le μ (z := z) hc hC hq hup hRpos.le hβ).trans (mul_le_mul_of_nonneg_right h5 hIpos.le)
    have hs : (0 : ℝ) < 1 - θ₀ := by linarith
    have hmain0 : ∀ x, 0 ≤ exp ε * exp (-(β * (1 - θ₀) * q (x - z))) := fun x => by positivity
    have hS0 : ∀ x, 0 ≤ ∑ j ∈ Finset.range J, Q j x := fun x => Finset.sum_nonneg fun j _ => hQ0 j x
    have a1 : ∀ x, g x ≤ exp ε * exp (-(β * (1 - θ₀) * q (x - z))) + ∑ j ∈ Finset.range J, Q j x + O x := fun x => by
      by_cases hx1 : ‖x - z‖ < r₀
      · have h6 : g x ≤ exp ε * exp (-(β * (1 - θ₀) * q (x - z))) := by
          rw [← exp_add]
          refine exp_le_exp.2 ?_
          have h7 := hball x hx1
          have h8 := mul_le_mul_of_nonneg_left (neg_abs_le (f x - q (x - z))) hβ.le
          linarith
        linarith [hS0 x, hO0 x]
      · push Not at hx1
        by_cases hx2 : ‖x - z‖ < R
        · obtain ⟨j, j1, j2⟩ := exists_nat_pow_near (show 1 ≤ ‖x - z‖ / r₀ by rwa [le_div_iff₀ hr₀, one_mul]) (by norm_num : (1 : ℝ) < 2)
          rw [le_div_iff₀ hr₀] at j1
          rw [div_lt_iff₀ hr₀] at j2
          have jR : ρ j ≤ R := j1.trans hx2.le
          have jJ : j < J := by
            by_contra hcon
            have : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (not_lt.1 hcon)
            nlinarith
          have h6 : g x ≤ Q j x := by
            have e : Q j x = exp (β * (B * (2 * ρ j) ^ 4 / θ j)) * T (1 - θ j) (ρ j) x := if_pos jR
            have e2 : T (1 - θ j) (ρ j) x = exp (-(β * (1 - θ j) * q (x - z))) := indicator_of_mem (show x - z ∈ {h : E | ρ j ≤ ‖h‖} from j1) _
            rw [e, e2, ← exp_add]
            refine exp_le_exp.2 ?_
            have b1 := hloc x (hx2.trans_le hR) (θ j) (hθ1 j jR) (by linarith [hθ2 j jR])
            have b2 : ‖x - z‖ ^ 4 ≤ (2 * ρ j) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (by show _ ≤ 2 * (2 ^ j * r₀); rw [pow_succ] at j2; linarith) 4
            have b3 : B * ‖x - z‖ ^ 4 / θ j ≤ B * (2 * ρ j) ^ 4 / θ j := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b2 hB) (hθ1 j jR).le
            have b4 := (neg_abs_le (f x - q (x - z)))
            have b5 : (1 - θ j) * q (x - z) - B * (2 * ρ j) ^ 4 / θ j ≤ f x := by linarith
            have b6 := mul_le_mul_of_nonneg_left b5 hβ.le
            linarith
          have h7 := Finset.single_le_sum (f := fun j => Q j x) (fun j _ => hQ0 j x) (Finset.mem_range.2 jJ)
          linarith [hmain0 x, hO0 x]
        · have e : O x = exp (-(β * (c * ‖x - z‖ ^ 2))) := indicator_of_mem (show x ∈ (ball z R)ᶜ from fun h => hx2 (by rwa [mem_ball, dist_eq_norm] at h)) _
          linarith [hle x, hmain0 x, hS0 x]
    have hSi : Integrable (fun x => ∑ j ∈ Finset.range J, Q j x) μ := integrable_finsetSum _ fun j _ => hQi j
    have a2 := integral_mono hgi ((((hG _ hs).const_mul (exp ε)).add hSi).add hOi) a1
    have a3 : ∫ x, ((((fun x => exp ε * exp (-(β * (1 - θ₀) * q (x - z)))) + fun x => ∑ j ∈ Finset.range J, Q j x) + O) : E → ℝ) x ∂μ =
        exp ε * ∫ x, exp (-(β * (1 - θ₀) * q (x - z))) ∂μ + ∑ j ∈ Finset.range J, ∫ x, Q j x ∂μ + ∫ x, O x ∂μ := by
      rw [integral_add' (((hG _ hs).const_mul (exp ε)).add hSi) hOi, integral_add' ((hG _ hs).const_mul (exp ε)) hSi, integral_const_mul, integral_finsetSum _ fun j _ => hQi j]
    have a4 := mul_le_mul_of_nonneg_left (a2.trans (le_of_eq a3)) hsn.le
    have a5 : (√β) ^ n * ∑ j ∈ Finset.range J, ∫ x, Q j x ∂μ ≤ ε * I := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j _ => hQb j).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right ?_ hIpos.le
      calc M * ∑ j ∈ Finset.range J, exp (-(β * c * r₀ ^ 2 / 16 * 4 ^ j)) ≤ M * (2 * exp (-(β * c * r₀ ^ 2 / 16))) := mul_le_mul_of_nonneg_left (shell_sum hx J) hM
        _ = 2 * M * exp (-(β * c * r₀ ^ 2 / 16)) := by ring
        _ ≤ ε := h1
    have a6 : exp ε * ((√β) ^ n * ∫ x, exp (-(β * (1 - θ₀) * q (x - z))) ∂μ) ≤ (1 + 11 / 10 * ε) * ((1 + 2 * ε) * I) := by
      rw [scale _ hs]
      exact mul_le_mul hεe (mul_le_mul_of_nonneg_right p1 hIpos.le) (by positivity) (by positivity)
    have a7 : (√β) ^ n * ∫ x, g x ∂μ ≤ (1 + 11 / 10 * ε) * ((1 + 2 * ε) * I) + ε * I + ε * I := by
      refine a4.trans ?_
      have : (√β) ^ n * (exp ε * ∫ x, exp (-(β * (1 - θ₀) * q (x - z))) ∂μ + ∑ j ∈ Finset.range J, ∫ x, Q j x ∂μ + ∫ x, O x ∂μ) =
        exp ε * ((√β) ^ n * ∫ x, exp (-(β * (1 - θ₀) * q (x - z))) ∂μ) + (√β) ^ n * ∑ j ∈ Finset.range J, ∫ x, Q j x ∂μ + (√β) ^ n * ∫ x, O x ∂μ := by ring
      rw [this]; linarith
    refine a7.trans ?_
    have b1 : ε * ε * I ≤ 1 / 10 * ε * I := by gcongr
    have b2 := mul_pos hε0 hIpos
    linarith

end RH.SwapGrowth

end

#print axioms RH.SwapGrowth.gauss_tail
#print axioms RH.SwapGrowth.laplace_abs
