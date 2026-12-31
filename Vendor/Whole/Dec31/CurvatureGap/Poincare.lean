import Vendor.Whole.Dec31.CurvatureGap.OneLink
import Vendor.Whole.Dec31.CurvatureGap.SlabFlips
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Poincaré's inequality with one share for every slab

Storyboard III.10: "For the grid itself, what's missing is Poincaré's inequality with a share that holds in every box." Here it is on the coarse
grid, for `SU(N)`, `β < N²/40`; on the fine grids, large `β` at a fixed `N`, it is still missing. The boxes are slabs: `n` steps in time over the torus
`(ℤ/L)³`, the time links rotated away, both ends free, no space plaquettes on the first slice. The strain of a pattern `F` at a link `i` is the mean of `(F − F_i)²`, `F_i` the pattern averaged over that link with the others
held; the spread is `⟨F²⟩ − ⟨F⟩²`.

* `Em`, `strain`: the mean and the strain. `sm`: one link, chosen at random, refreshed.
* `sm_slopes`: a refresh lowers the sum of the slopes by the factor `1 − (1 − α)/m`, `m` the number of links.
* `share_of_decay`: a symmetric step whose powers decay like `r^n` on `F` has `⟨F, P F⟩ ≤ r ⟨F²⟩`, by doubling.
* **`poincare_of_moves`**: if the one-link laws have row sums `α < 1`, **`(1 − α)(⟨F²⟩ − ⟨F⟩²) ≤ ∑_i strain_i F`** for every continuous `F`. The number of links
  does not enter.
* **`poincare_every_box`**: for `n` steps over the torus of side `L`, every `n` and `L ≥ 2`, with the share
  `1 − α = (N/2 − 20κ)/(N/2 − 6κ)`, `κ = β/N`. At `β = 0` it is `1`, the inequality of Efron and Stein.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 RH.SpectralWeight RH.HurwitzGauge RH.TransferOperator Function

variable {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The mean of `F` with the weight `ρ`. -/
def Em (ρ F : (I → SUN N) → ℝ) : ℝ := mean (Measure.pi fun _ : I => sunHaar N) ρ F

/-- The pattern averaged over the link `i`, the others held. -/
abbrev fl (ρ : (I → SUN N) → ℝ) (i : I) (F : (I → SUN N) → ℝ) : (I → SUN N) → ℝ := SpectralWeight.flip (sunHaar N) ρ i F

/-- **The strain at the link `i`**: the mean of `(F − F_i)²`. -/
def strain (ρ : (I → SUN N) → ℝ) (i : I) (F : (I → SUN N) → ℝ) : ℝ := Em ρ fun z => (F z - fl ρ i F z) ^ 2

/-- One link, chosen at random, refreshed. -/
def sm (ρ F : (I → SUN N) → ℝ) (z : I → SUN N) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, fl ρ i F z

variable {ρ : (I → SUN N) → ℝ} (hρ : Continuous ρ) (hp : ∀ z, 0 < ρ z)

include hρ hp

/-! ## The mean -/

theorem Em_add {F G : (I → SUN N) → ℝ} (hF : Continuous F) (hG : Continuous G) : Em ρ (fun z => F z + G z) = Em ρ F + Em ρ G := by
  have c1 : Continuous fun z => F z * ρ z := hF.mul hρ
  have c2 : Continuous fun z => G z * ρ z := hG.mul hρ
  unfold Em mean
  simp only [add_mul]
  rw [integral_add (integrable_cont _ c1) (integrable_cont _ c2), add_div]

theorem Em_const_mul (c : ℝ) (F : (I → SUN N) → ℝ) : Em ρ (fun z => c * F z) = c * Em ρ F := by
  unfold Em mean
  simp only [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem Em_const (c : ℝ) : Em ρ (fun _ => c) = c := mean_const _ hρ hp c

theorem Em_sub {F G : (I → SUN N) → ℝ} (hF : Continuous F) (hG : Continuous G) : Em ρ (fun z => F z - G z) = Em ρ F - Em ρ G := by
  have c1 : Continuous fun z => (-1 : ℝ) * G z := continuous_const.mul hG
  have h := Em_add hρ hp hF c1
  rw [Em_const_mul hρ hp] at h
  have e : (fun z => F z - G z) = fun z => F z + (-1) * G z := funext fun z => by ring
  rw [e, h]; ring

theorem Em_sum {κ : Type*} (s : Finset κ) {F : κ → (I → SUN N) → ℝ} (hF : ∀ k, Continuous (F k)) :
    Em ρ (fun z => ∑ k ∈ s, F k z) = ∑ k ∈ s, Em ρ (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Em_const hρ hp]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Em_add hρ hp (hF a) (continuous_finsetSum _ fun k _ => hF k), ih]

theorem Em_nonneg {F : (I → SUN N) → ℝ} (h : ∀ z, 0 ≤ F z) : 0 ≤ Em ρ F := by
  unfold Em mean
  exact div_nonneg (integral_nonneg fun z => mul_nonneg (h z) (hp z).le) (integral_nonneg fun z => (hp z).le)

theorem Em_abs_sub_le {F G : (I → SUN N) → ℝ} (hF : Continuous F) (hG : Continuous G) {d : ℝ} (h : ∀ z, |F z - G z| ≤ d) :
    |Em ρ F - Em ρ G| ≤ d := abs_mean_sub_le _ hρ hp hF hG h

/-- Cauchy and Schwarz. -/
theorem Em_cs {F G : (I → SUN N) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Em ρ (fun z => F z * G z) ^ 2 ≤ Em ρ (fun z => F z ^ 2) * Em ρ fun z => G z ^ 2 := by
  have h : ∀ t : ℝ, 0 ≤ Em ρ (fun z => F z ^ 2) + 2 * t * Em ρ (fun z => F z * G z) + t ^ 2 * Em ρ fun z => G z ^ 2 := fun t => by
    have h1 : 0 ≤ Em ρ fun z => (F z + t * G z) ^ 2 := Em_nonneg hρ hp fun z => sq_nonneg _
    have e : (fun z => (F z + t * G z) ^ 2) = fun z => (F z ^ 2 + 2 * t * (F z * G z)) + t ^ 2 * G z ^ 2 := funext fun z => by ring
    have c1 : Continuous fun z => F z ^ 2 := hF.pow 2
    have c2 : Continuous fun z => 2 * t * (F z * G z) := continuous_const.mul (hF.mul hG)
    have c3 : Continuous fun z => t ^ 2 * G z ^ 2 := continuous_const.mul (hG.pow 2)
    have c4 : Continuous fun z => F z ^ 2 + 2 * t * (F z * G z) := c1.add c2
    rw [e, Em_add hρ hp c4 c3, Em_add hρ hp c1 c2, Em_const_mul hρ hp, Em_const_mul hρ hp] at h1
    exact h1
  set a := Em ρ fun z => F z ^ 2
  set b := Em ρ fun z => F z * G z
  set c := Em ρ fun z => G z ^ 2
  have hc : 0 ≤ c := Em_nonneg hρ hp fun z => sq_nonneg _
  rcases hc.eq_or_lt with h0 | h0
  · have hb : b = 0 := by
      by_contra hb
      have h1 := h (-(a + 1) / (2 * b))
      rw [← h0, mul_zero, add_zero] at h1
      have e : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp; ring
      rw [e] at h1; linarith
    rw [hb, ← h0]; simp
  · have h1 := h (-b / c)
    have e : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ h0] at h1
    exact h1

/-! ## Refreshing one link -/

theorem fl_cont (i : I) {F : (I → SUN N) → ℝ} (hF : Continuous F) : Continuous (fl ρ i F) := flip_cont (sunHaar N) hρ hp i hF

theorem Em_fl (i : I) {F : (I → SUN N) → ℝ} (hF : Continuous F) : Em ρ (fl ρ i F) = Em ρ F := by
  have h := mean_ov_flip (sunHaar N) hρ hp (J := Finset.univ) (fun _ => 1) (Finset.mem_univ i) hF
  have e : ∀ z : I → SUN N, ov Finset.univ (fun _ => 1) z = z := fun z => by funext j; simp [ov]
  simp only [e] at h
  exact h

/-- The average over the link `i` of a product with something that does not see it. -/
theorem fl_mul (i : I) (F G : (I → SUN N) → ℝ) : fl ρ i (fun z => fl ρ i F z * G z) = fun z => fl ρ i F z * fl ρ i G z := by
  funext z
  have h : ∀ g, fl ρ i F (update z i g) = fl ρ i F z := fun g => flip_free ρ F fun k hk => update_of_ne hk _ _
  show mean (sunHaar N) (fun g => ρ (update z i g)) (fun g => fl ρ i F (update z i g) * G (update z i g)) = _
  simp only [h]
  show _ = fl ρ i F z * mean (sunHaar N) (fun g => ρ (update z i g)) fun g => G (update z i g)
  unfold mean
  simp only [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

/-- **Refreshing a link is symmetric.** -/
theorem fl_symm (i : I) {F G : (I → SUN N) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Em ρ (fun z => fl ρ i F z * G z) = Em ρ fun z => fl ρ i F z * fl ρ i G z := by
  have c1 : Continuous fun z => fl ρ i F z * G z := (fl_cont hρ hp i hF).mul hG
  rw [← Em_fl hρ hp i c1, fl_mul hρ hp]

theorem fl_symm' (i : I) {F G : (I → SUN N) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Em ρ (fun z => fl ρ i F z * G z) = Em ρ fun z => F z * fl ρ i G z := by
  rw [fl_symm hρ hp i hF hG]
  have h := fl_symm hρ hp i hG hF
  have e1 : (fun z => fl ρ i F z * fl ρ i G z) = fun z => fl ρ i G z * fl ρ i F z := funext fun z => mul_comm _ _
  have e2 : (fun z => F z * fl ρ i G z) = fun z => fl ρ i G z * F z := funext fun z => mul_comm _ _
  rw [e1, e2, h]

/-- The strain is what the refresh takes from `⟨F²⟩`. -/
theorem strain_eq (i : I) {F : (I → SUN N) → ℝ} (hF : Continuous F) :
    strain ρ i F = Em ρ (fun z => F z ^ 2) - Em ρ fun z => fl ρ i F z * F z := by
  have cf := fl_cont hρ hp i hF
  have h1 := fl_symm hρ hp i hF hF
  have c1 : Continuous fun z => F z ^ 2 := hF.pow 2
  have c2 : Continuous fun z => fl ρ i F z * F z := cf.mul hF
  have c3 : Continuous fun z => fl ρ i F z * fl ρ i F z := cf.mul cf
  have c4 : Continuous fun z => F z ^ 2 - 2 * (fl ρ i F z * F z) := c1.sub (continuous_const.mul c2)
  have c5 : Continuous fun z => 2 * (fl ρ i F z * F z) := continuous_const.mul c2
  have e : (fun z => (F z - fl ρ i F z) ^ 2) = fun z => (F z ^ 2 - 2 * (fl ρ i F z * F z)) + fl ρ i F z * fl ρ i F z := funext fun z => by ring
  unfold strain
  rw [e, Em_add hρ hp c4 c3, Em_sub hρ hp c1 c5, Em_const_mul hρ hp, ← h1]; ring

/-! ## The random refresh -/

theorem sm_cont {F : (I → SUN N) → ℝ} (hF : Continuous F) : Continuous (sm ρ F) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => fl_cont hρ hp i hF)

theorem Em_sm [Nonempty I] {F : (I → SUN N) → ℝ} (hF : Continuous F) : Em ρ (sm ρ F) = Em ρ F := by
  unfold sm
  rw [Em_const_mul hρ hp, Em_sum hρ hp _ fun i => fl_cont hρ hp i hF]
  simp only [Em_fl hρ hp _ hF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

theorem sm_symm {F G : (I → SUN N) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Em ρ (fun z => sm ρ F z * G z) = Em ρ fun z => F z * sm ρ G z := by
  have e1 : (fun z => sm ρ F z * G z) = fun z => (Fintype.card I : ℝ)⁻¹ * ∑ i, fl ρ i F z * G z := funext fun z => by
    unfold sm; rw [mul_assoc, Finset.sum_mul]
  have e2 : (fun z => F z * sm ρ G z) = fun z => (Fintype.card I : ℝ)⁻¹ * ∑ i, F z * fl ρ i G z := funext fun z => by
    unfold sm; rw [← Finset.mul_sum]; ring
  have c1 : ∀ i, Continuous fun z => fl ρ i F z * G z := fun i => (fl_cont hρ hp i hF).mul hG
  have c2 : ∀ i, Continuous fun z => F z * fl ρ i G z := fun i => hF.mul (fl_cont hρ hp i hG)
  rw [e1, e2, Em_const_mul hρ hp, Em_const_mul hρ hp, Em_sum hρ hp _ c1, Em_sum hρ hp _ c2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => fl_symm' hρ hp i hF hG

/-- **What a random refresh takes from `⟨F²⟩` is the strain, shared among the links.** -/
theorem sm_strain [Nonempty I] {F : (I → SUN N) → ℝ} (hF : Continuous F) :
    ∑ i, strain ρ i F = Fintype.card I * (Em ρ (fun z => F z ^ 2) - Em ρ fun z => F z * sm ρ F z) := by
  have e2 : (fun z => F z * sm ρ F z) = fun z => (Fintype.card I : ℝ)⁻¹ * ∑ i, fl ρ i F z * F z := funext fun z => by
    unfold sm; rw [← Finset.sum_mul]; ring
  have c1 : ∀ i, Continuous fun z => fl ρ i F z * F z := fun i => (fl_cont hρ hp i hF).mul hF
  have hm : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [e2, Em_const_mul hρ hp, Em_sum hρ hp _ c1]
  simp only [strain_eq hρ hp _ hF]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **Doubling**: a symmetric step whose powers decay like `r^n` on `F` has `⟨F, P F⟩ ≤ r ⟨F²⟩`. -/
theorem share_of_decay {F : (I → SUN N) → ℝ} (hF : Continuous F) {r K : ℝ} (hr : 0 < r)
    (h : ∀ n z, |(sm ρ)^[n] F z| ≤ K * r ^ n) : Em ρ (fun z => F z * sm ρ F z) ≤ r * Em ρ fun z => F z ^ 2 := by
  have hc : ∀ n, Continuous ((sm ρ)^[n] F) := fun n => by
    induction n with
    | zero => exact hF
    | succ n ih => rw [iterate_succ_apply']; exact sm_cont hρ hp ih
  -- moving powers across
  have hmove : ∀ m n, Em ρ (fun z => (sm ρ)^[m] F z * (sm ρ)^[n] F z) = Em ρ fun z => F z * (sm ρ)^[m + n] F z := by
    intro m
    induction m with
    | zero => intro n; rw [zero_add]; rfl
    | succ m ih =>
      intro n
      have h1 := sm_symm hρ hp (hc m) (hc n)
      have e1 : (sm ρ)^[m + 1] F = sm ρ ((sm ρ)^[m] F) := iterate_succ_apply' _ _ _
      have e2 : sm ρ ((sm ρ)^[n] F) = (sm ρ)^[n + 1] F := (iterate_succ_apply' _ _ _).symm
      rw [e1, h1, e2, ih (n + 1), show m + (n + 1) = m + 1 + n by ring]
  set A := Em ρ fun z => F z ^ 2 with hA
  have hA0 : 0 ≤ A := Em_nonneg hρ hp fun z => sq_nonneg _
  let a : ℕ → ℝ := fun n => Em ρ fun z => F z * (sm ρ)^[n] F z
  have hsq : ∀ n, a n ^ 2 ≤ A * a (n + n) := fun n => by
    have h1 := Em_cs hρ hp hF (hc n)
    have e : (fun z => (sm ρ)^[n] F z ^ 2) = fun z => (sm ρ)^[n] F z * (sm ρ)^[n] F z := funext fun z => sq _
    rw [e, hmove n n] at h1
    exact h1
  show a 1 ≤ r * A
  by_contra hcon
  push Not at hcon
  have ha1 : 0 < a 1 := lt_of_le_of_lt (mul_nonneg hr.le hA0) hcon
  have hA1 : 0 < A := by
    rcases hA0.eq_or_lt with h0 | h0
    · have := hsq 1; rw [← h0, zero_mul] at this; nlinarith
    · exact h0
  -- the ratio at `2^k`
  have hpow : ∀ k : ℕ, A * (a 1 / A) ^ (2 ^ k) ≤ a (2 ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_one, mul_div_cancel₀ _ hA1.ne']
    | succ k ih =>
      have h1 := hsq (2 ^ k)
      have h2 : (0 : ℝ) ≤ A * (a 1 / A) ^ (2 ^ k) := by positivity
      have h3 := (pow_le_pow_left₀ h2 ih 2).trans h1
      have e : (A * (a 1 / A) ^ 2 ^ k) ^ 2 = A * (A * (a 1 / A) ^ 2 ^ (k + 1)) := by rw [pow_succ 2 k, pow_mul]; ring
      rw [e] at h3
      have h4 := le_of_mul_le_mul_left h3 hA1
      have e2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      rw [e2] at h4 ⊢
      exact h4
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |F z| ≤ B := ⟨|K * r ^ 0|, abs_nonneg _, fun z => (h 0 z).trans (le_abs_self _)⟩
  have hK0 : 0 ≤ K := by have := (abs_nonneg _).trans (h 0 fun _ => 1); simpa using this
  have hup : ∀ n, a n ≤ B * (K * r ^ n) := fun n => by
    have h1 := Em_abs_sub_le hρ hp (hF.mul (hc n)) (continuous_const (y := (0 : ℝ))) (d := B * (K * r ^ n)) fun z => by
      rw [sub_zero]; exact abs_mul_le_mul (hB z) (h n z)
    rw [Em_const hρ hp, sub_zero] at h1
    exact (le_abs_self _).trans h1
  set q := a 1 / A / r with hq
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hr, one_mul, lt_div_iff₀ hA1]; exact hcon
  have hbd : ∀ k : ℕ, A * q ^ (2 ^ k) ≤ B * K := fun k => by
    have h1 := (hpow k).trans (hup _)
    have h2 : 0 < r ^ 2 ^ k := pow_pos hr _
    rw [hq, div_pow, ← mul_div_assoc, div_le_iff₀ h2]
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B * K / A) hq1
  have h1 := hbd n
  have h2 : q ^ n ≤ q ^ 2 ^ n := pow_le_pow_right₀ hq1.le Nat.lt_two_pow_self.le
  rw [div_lt_iff₀ hA1] at hn
  nlinarith

/-! ## The slopes fall -/

omit hρ hp in
theorem LipBound.osc {F : (I → SUN N) → ℝ} {a : I → ℝ} (ha : LipBound F a) (ha0 : ∀ k, 0 ≤ a k) (z z' : I → SUN N) :
    |F z - F z'| ≤ 2 * Real.sqrt N * ∑ k, a k := by
  have h1 : OscBound (X := fun _ : I => SUN N) F fun i => 2 * Real.sqrt N * a i := fun i x x' hx => by
    refine (ha i x x' hx).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (gd_le _ _) (ha0 i)
  refine (osc_le_sum h1 z z').trans (le_of_eq ?_)
  rw [Finset.mul_sum]

/-- **One random refresh lowers the sum of the slopes** by the factor `1 − (1 − α)/m`. -/
theorem sm_slopes [Nonempty I] {C : I → I → ℝ} (hC : LipMoves ρ Finset.univ C) (hC0 : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hrow : ∀ i, ∑ j, C i j ≤ α) {F : (I → SUN N) → ℝ} (hF : Continuous F) {a : I → ℝ} (ha : LipBound F a) (ha0 : ∀ k, 0 ≤ a k) :
    ∃ b : I → ℝ, (∀ k, 0 ≤ b k) ∧ LipBound (sm ρ F) b ∧ ∑ k, b k ≤ (1 - (1 - α) / Fintype.card I) * ∑ k, a k := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hup := fun i => lip_flip hρ hp hC (Finset.mem_univ i) hF ha ha0
  refine ⟨fun k => (Fintype.card I : ℝ)⁻¹ * ∑ i, upd C i a k,
    fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => upd_nonneg hC0 ha0 k), fun k z z' hz => ?_, ?_⟩
  · unfold sm
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hm), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hup i k z z' hz
  · have h1 : ∀ i, ∑ k, upd C i a k ≤ ∑ k, a k - (1 - α) * a i := fun i => by
      have h2 := mass_upd (w := fun _ => (1 : ℝ)) (α := α) (i := i) hC0 (fun _ => zero_le_one) (by simpa using hrow i) ha0
      simpa [SpectralWeight.mass] using h2
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp

theorem fl_sub_const (i : I) {F : (I → SUN N) → ℝ} (hF : Continuous F) (c : ℝ) (z : I → SUN N) :
    fl ρ i (fun z => F z - c) z = fl ρ i F z - c := by
  have cu := cont_update (G := SUN N) i z
  have c1 : Continuous fun g => F (update z i g) * ρ (update z i g) := (hF.comp cu).mul (hρ.comp cu)
  have c2 : Continuous fun g => c * ρ (update z i g) := continuous_const.mul (hρ.comp cu)
  have hZ : 0 < ∫ g, ρ (update z i g) ∂sunHaar N := int_pos _ (hρ.comp cu) fun _ => hp _
  show (∫ g, (F (update z i g) - c) * ρ (update z i g) ∂sunHaar N) / _ = (∫ g, F (update z i g) * ρ (update z i g) ∂sunHaar N) / _ - c
  simp only [sub_mul]
  rw [integral_sub (integrable_cont _ c1) (integrable_cont _ c2), integral_const_mul, sub_div, mul_div_assoc, div_self hZ.ne', mul_one]

/-- The inequality for a pattern with slopes. -/
theorem poincare_slopes [Nonempty I] {C : I → I → ℝ} (hC : LipMoves ρ Finset.univ C) (hC0 : ∀ i j, 0 ≤ C i j) {α : ℝ} (hα0 : 0 ≤ α)
    (hrow : ∀ i, ∑ j, C i j ≤ α) {F : (I → SUN N) → ℝ} (hF : Continuous F) {a : I → ℝ} (ha : LipBound F a) (ha0 : ∀ k, 0 ≤ a k) :
    (1 - α) * (Em ρ (fun z => F z ^ 2) - Em ρ F ^ 2) ≤ ∑ i, strain ρ i F := by
  have hm : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < Fintype.card I := by linarith
  set m := (Fintype.card I : ℝ) with hmdef
  set r := 1 - (1 - α) / m with hr
  have hr0 : 0 ≤ r := by
    have : (1 - α) / m ≤ 1 := by rw [div_le_one hm0]; linarith
    rw [hr]; linarith
  -- take the mean away
  set c := Em ρ F with hc
  set G : (I → SUN N) → ℝ := fun z => F z - c with hG
  have hGc : Continuous G := hF.sub continuous_const
  have hGm : Em ρ G = 0 := by
    have := Em_sub hρ hp hF (continuous_const (y := c)); rw [Em_const hρ hp] at this; rw [hG, this, ← hc, sub_self]
  have hGl : LipBound G a := fun i z z' hz => by
    show |F z - c - (F z' - c)| ≤ _
    rw [sub_sub_sub_cancel_right]; exact ha i z z' hz
  have hstep : ∀ n, ∃ b : I → ℝ, (∀ k, 0 ≤ b k) ∧ LipBound ((sm ρ)^[n] G) b ∧ ∑ k, b k ≤ r ^ n * ∑ k, a k ∧
      Continuous ((sm ρ)^[n] G) ∧ Em ρ ((sm ρ)^[n] G) = 0 := fun n => by
    induction n with
    | zero => exact ⟨a, ha0, hGl, by simp, hGc, hGm⟩
    | succ n ih =>
      obtain ⟨b, hb0, hbl, hbs, hbc, hbm⟩ := ih
      obtain ⟨b', hb0', hbl', hbs'⟩ := sm_slopes hρ hp hC hC0 hrow hbc hbl hb0
      rw [iterate_succ_apply']
      refine ⟨b', hb0', hbl', ?_, sm_cont hρ hp hbc, by rw [Em_sm hρ hp hbc, hbm]⟩
      refine hbs'.trans ((mul_le_mul_of_nonneg_left hbs hr0).trans (le_of_eq ?_))
      rw [pow_succ]; ring
  have hdec : ∀ n z, |(sm ρ)^[n] G z| ≤ 2 * Real.sqrt N * (∑ k, a k) * r ^ n := fun n z => by
    obtain ⟨b, hb0, hbl, hbs, hbc, hbm⟩ := hstep n
    have h1 := Em_abs_sub_le hρ hp hbc (continuous_const (y := (sm ρ)^[n] G z)) fun z' => hbl.osc hb0 z' z
    rw [hbm, Em_const hρ hp, zero_sub, abs_neg] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hbs (by positivity)).trans (le_of_eq ?_))
    ring
  set A := Em ρ fun z => G z ^ 2 with hA
  have hA0 : 0 ≤ A := Em_nonneg hρ hp fun z => sq_nonneg _
  have hsum0 : 0 ≤ ∑ k, a k := Finset.sum_nonneg fun k _ => ha0 k
  have hshare : Em ρ (fun z => G z * sm ρ G z) ≤ r * A := le_of_small hA0 fun t ht _ => by
    have h1 := share_of_decay hρ hp hGc (r := r + t) (K := 2 * Real.sqrt N * ∑ k, a k) (by linarith) fun n z =>
      (hdec n z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 (by linarith) n) (by positivity))
    linarith
  have h2 := sm_strain hρ hp hGc
  have hst : ∀ i, strain ρ i G = strain ρ i F := fun i => by
    unfold strain
    congr 1; funext z
    rw [hG, fl_sub_const hρ hp i hF]; ring
  have hvar : A = Em ρ (fun z => F z ^ 2) - c ^ 2 := by
    have e : (fun z => G z ^ 2) = fun z => (F z ^ 2 - 2 * c * F z) + c ^ 2 := funext fun z => by rw [hG]; ring
    have c1 : Continuous fun z => F z ^ 2 := hF.pow 2
    have c2 : Continuous fun z => 2 * c * F z := continuous_const.mul hF
    have c3 : Continuous fun z => F z ^ 2 - 2 * c * F z := c1.sub c2
    rw [hA, e, Em_add hρ hp c3 continuous_const, Em_sub hρ hp c1 c2, Em_const_mul hρ hp, Em_const hρ hp, ← hc]; ring
  rw [← hvar]
  simp only [hst] at h2
  rw [h2]
  have h3 : m * ((1 - r) * A) ≤ m * (A - Em ρ fun z => G z * sm ρ G z) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  refine le_trans (le_of_eq ?_) h3
  rw [hr]; field_simp; ring

/-! ## Every continuous pattern -/

omit hρ hp in
/-- The patterns with slopes are an algebra. -/
def slopeAlg (N : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : Subalgebra ℝ C(I → SUN N, ℝ) where
  carrier := {F | ∃ a : I → ℝ, (∀ k, 0 ≤ a k) ∧ LipBound (fun z => F z) a}
  mul_mem' := by
    rintro F G ⟨a, ha0, ha⟩ ⟨b, hb0, hb⟩
    refine ⟨fun k => ‖F‖ * b k + ‖G‖ * a k, fun k => by have := ha0 k; have := hb0 k; positivity, fun i z z' hz => ?_⟩
    show |F z * G z - F z' * G z'| ≤ (‖F‖ * b i + ‖G‖ * a i) * gd (z i) (z' i)
    have e : F z * G z - F z' * G z' = F z * (G z - G z') + G z' * (F z - F z') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_mul_le_mul (F.norm_coe_le_norm z) (hb i z z' hz))
      (abs_mul_le_mul (G.norm_coe_le_norm z') (ha i z z' hz))).trans (le_of_eq (by ring)))
  add_mem' := by
    rintro F G ⟨a, ha0, ha⟩ ⟨b, hb0, hb⟩
    refine ⟨fun k => a k + b k, fun k => add_nonneg (ha0 k) (hb0 k), fun i z z' hz => ?_⟩
    show |F z + G z - (F z' + G z')| ≤ (a i + b i) * gd (z i) (z' i)
    have e : F z + G z - (F z' + G z') = (F z - F z') + (G z - G z') := by ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ha i z z' hz) (hb i z z' hz))
  algebraMap_mem' c := ⟨fun _ => 0, fun _ => le_rfl, fun i z z' _ => by
    have e : ∀ w : I → SUN N, algebraMap ℝ C(I → SUN N, ℝ) c w = c := fun w => by simp [Algebra.algebraMap_eq_smul_one]
    show |algebraMap ℝ C(I → SUN N, ℝ) c z - algebraMap ℝ C(I → SUN N, ℝ) c z'| ≤ 0 * gd (z i) (z' i)
    rw [e, e]; simp⟩

omit hρ hp in
theorem gd_eq_zero {u v : SUN N} (h : gd u v = 0) : u = v := by
  open scoped Matrix.Norms.Frobenius in
  exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h))

omit hρ hp in
theorem slopeAlg_separates : (slopeAlg N I).SeparatesPoints := by
  intro z z' hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨fun w => gd (w i) (z i), ⟨⟨fun w => gd (w i) (z i), (continuous_gd (z i)).comp (continuous_apply i)⟩,
    ⟨fun k => if k = i then 1 else 0, fun k => by
      show (0 : ℝ) ≤ if k = i then 1 else 0
      split_ifs <;> norm_num, fun k w w' hw => ?_⟩, rfl⟩, ?_⟩
  · show |gd (w i) (z i) - gd (w' i) (z i)| ≤ (if k = i then 1 else 0) * gd (w k) (w' k)
    split_ifs with h
    · subst h
      rw [one_mul, abs_le]
      constructor <;> linarith [gd_triangle (w k) (w' k) (z k), gd_triangle (w' k) (w k) (z k), gd_comm (w k) (w' k)]
    · rw [hw i (Ne.symm h), sub_self, abs_zero, zero_mul]
  · show gd (z i) (z i) ≠ gd (z' i) (z i)
    rw [gd_self]
    exact fun h => hi (gd_eq_zero h.symm).symm

/-- **Poincaré's inequality with a share that the number of links does not enter.** -/
theorem poincare_of_moves [Nonempty I] {C : I → I → ℝ} (hC : LipMoves ρ Finset.univ C) (hC0 : ∀ i j, 0 ≤ C i j) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hrow : ∀ i, ∑ j, C i j ≤ α) {F : (I → SUN N) → ℝ} (hF : Continuous F) :
    (1 - α) * (Em ρ (fun z => F z ^ 2) - Em ρ F ^ 2) ≤ ∑ i, strain ρ i F := by
  set f : C(I → SUN N, ℝ) := ⟨F, hF⟩ with hf
  set B := ‖f‖ + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  have hFB : ∀ z, |F z| ≤ B := fun z => (f.norm_coe_le_norm z).trans (by linarith)
  set m := (Fintype.card I : ℝ) with hmdef
  refine le_of_small (c := 4 * B + m * (8 * B)) (by positivity) fun ε hε hε1 => ?_
  obtain ⟨⟨g, a, ha0, ha⟩, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints (slopeAlg N I)
    slopeAlg_separates f ε hε
  set G : (I → SUN N) → ℝ := fun z => g z with hGdef
  have hGc : Continuous G := g.continuous
  have hd : ∀ z, |F z - G z| ≤ ε := fun z => by
    have h1 := (g - f).norm_coe_le_norm z
    rw [abs_sub_comm]; exact h1.trans hg.le
  have hGB : ∀ z, |G z| ≤ B := fun z => by
    have h1 := abs_sub_abs_le_abs_sub (G z) (F z)
    rw [abs_sub_comm] at h1
    have h2 := f.norm_coe_le_norm z
    have h3 : |F z| ≤ ‖f‖ := h2
    linarith [hd z]
  have hsq : ∀ {x y b e : ℝ}, |x| ≤ b → |y| ≤ b → |x - y| ≤ e → |x ^ 2 - y ^ 2| ≤ 2 * b * e := fun {x y b e} hx hy hxy => by
    have h1 : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
    rw [h1]
    exact (abs_mul_le_mul ((abs_add_le x y).trans (add_le_add hx hy)) hxy).trans (le_of_eq (by ring))
  -- the spread
  have m1 := Em_abs_sub_le hρ hp (F := fun z => F z ^ 2) (G := fun z => G z ^ 2) (hF.pow 2) (hGc.pow 2) fun z => hsq (hFB z) (hGB z) (hd z)
  have hEF : |Em ρ F| ≤ B := by
    have := Em_abs_sub_le hρ hp hF (continuous_const (y := (0 : ℝ))) (d := B) fun z => by rw [sub_zero]; exact hFB z
    rwa [Em_const hρ hp, sub_zero] at this
  have hEG : |Em ρ G| ≤ B := by
    have := Em_abs_sub_le hρ hp hGc (continuous_const (y := (0 : ℝ))) (d := B) fun z => by rw [sub_zero]; exact hGB z
    rwa [Em_const hρ hp, sub_zero] at this
  have m2 := hsq hEF hEG (Em_abs_sub_le hρ hp hF hGc hd)
  -- the strain
  have hflB : ∀ {H : (I → SUN N) → ℝ}, Continuous H → (∀ z, |H z| ≤ B) → ∀ i z, |fl ρ i H z| ≤ B := fun {H} hH hb i z => by
    have cu := cont_update (G := SUN N) i z
    have h1 := abs_mean_sub_le (sunHaar N) (hρ.comp cu) (fun _ => hp _) (hH.comp cu) (continuous_const (y := (0 : ℝ))) (d := B)
      fun g => by rw [sub_zero]; exact hb _
    rw [mean_const (sunHaar N) (hρ.comp cu) (fun _ => hp _), sub_zero] at h1
    exact h1
  have m3 : ∀ i, |strain ρ i F - strain ρ i G| ≤ 8 * B * ε := fun i => by
    have cF := fl_cont hρ hp i hF
    have cG := fl_cont hρ hp i hGc
    have hfl : ∀ z, |fl ρ i F z - fl ρ i G z| ≤ ε := fun z => by
      have cu := cont_update (G := SUN N) i z
      exact abs_mean_sub_le (sunHaar N) (hρ.comp cu) (fun _ => hp _) (hF.comp cu) (hGc.comp cu) fun g => hd _
    unfold strain
    refine (Em_abs_sub_le hρ hp ((hF.sub cF).pow 2) ((hGc.sub cG).pow 2) fun z =>
      hsq (b := 2 * B) (e := 2 * ε) ?_ ?_ ?_).trans (le_of_eq (by ring))
    · exact (abs_sub _ _).trans (by linarith [hFB z, hflB hF hFB i z])
    · exact (abs_sub _ _).trans (by linarith [hGB z, hflB hGc hGB i z])
    · have e : F z - fl ρ i F z - (G z - fl ρ i G z) = (F z - G z) - (fl ρ i F z - fl ρ i G z) := by ring
      show |F z - fl ρ i F z - (G z - fl ρ i G z)| ≤ _
      rw [e]
      exact (abs_sub _ _).trans (by linarith [hd z, hfl z])
  have m4 : ∑ i, strain ρ i G ≤ ∑ i, strain ρ i F + m * (8 * B) * ε := by
    have h1 : ∑ i, strain ρ i G ≤ ∑ i, (strain ρ i F + 8 * B * ε) := Finset.sum_le_sum fun i _ => by linarith [(abs_le.1 (m3 i)).1]
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have key := poincare_slopes hρ hp hC hC0 hα0 hrow hGc ha ha0
  have m5 : Em ρ (fun z => F z ^ 2) - Em ρ F ^ 2 ≤ Em ρ (fun z => G z ^ 2) - Em ρ G ^ 2 + 4 * B * ε := by
    linarith [(abs_le.1 m1).2, (abs_le.1 m2).1]
  have m6 := mul_le_mul_of_nonneg_left m5 (by linarith : 0 ≤ 1 - α)
  have m7 : (1 - α) * (4 * B * ε) ≤ 4 * B * ε := mul_le_of_le_one_left (by positivity) (by linarith)
  linarith

omit hρ hp in
/-- **Poincaré's inequality with one share for every slab**: `SU(N)`, `0 ≤ β < N²/40`, `n` steps over the torus of side `L`, every `n`, every
`L ≥ 2`. The share is `(N/2 − 20κ)/(N/2 − 6κ)`, `κ = β/N`. -/
theorem poincare_every_box (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h1 : β < (N : ℝ) ^ 2 / 40) {n L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {F : (Lk n L → SUN N) → ℝ} (hF : Continuous F) :
    ((N : ℝ) / 2 - 20 * (β / N)) / (N / 2 - 6 * (β / N)) *
        (Em (rho (wilson N hβ)) (fun z => F z ^ 2) - Em (rho (wilson N hβ)) F ^ 2) ≤
      ∑ i, strain (rho (wilson N hβ)) i F := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : β / N < N / 40 := by
    rw [div_lt_iff₀ hN0]; linarith [show (N : ℝ) / 40 * N = (N : ℝ) ^ 2 / 40 by ring]
  have h3 : 0 ≤ β / N := by positivity
  have h4 : 0 < (N : ℝ) / 2 - 6 * (β / N) := by linarith
  have hτ := lipInfl_wilson (by omega : N ≠ 0) hβ (by linarith : 6 * (β / N) < N / 2)
  set τ := β / N / (N / 2 - 6 * (β / N)) with hτdef
  have hmv : LipMoves (rho (n := n) (L := L) (wilson N hβ)) Finset.univ (infC τ) := fun i _ j hj z z' hzz φ d hd hφ => by
    have h5 := slab_one (n := n) (ω := wilson N hβ) hL (mul_nonneg hτ.1 hd) (fun l hl a b => hτ.2 l hl a b φ d hd hφ) hj hzz
    rwa [infC_mul] at h5
  have hrow : ∀ i : Lk n L, ∑ j, infC τ i j ≤ 14 * τ := fun i => by
    have h5 := slab_row (n := n) (L := L) hτ.1 one_pos i
    simp only [wt, one_pow, mul_one, inv_one] at h5
    linarith
  have e : (1 : ℝ) - 14 * τ = ((N : ℝ) / 2 - 20 * (β / N)) / (N / 2 - 6 * (β / N)) := by
    rw [hτdef, eq_div_iff h4.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ h4.ne']; ring
  have h14 : 14 * τ ≤ 1 := by
    have : 0 ≤ (1 : ℝ) - 14 * τ := by rw [e]; exact div_nonneg (by linarith) h4.le
    linarith
  rw [← e]
  exact poincare_of_moves (continuous_rho _) (rho_pos _) hmv (infC_nonneg hτ.1) (mul_nonneg (by norm_num) hτ.1) h14 hrow hF

end RH.CurvatureGap

#print axioms RH.CurvatureGap.poincare_of_moves
#print axioms RH.CurvatureGap.poincare_every_box

end
