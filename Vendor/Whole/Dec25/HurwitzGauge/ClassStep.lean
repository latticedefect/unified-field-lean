import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.Unconditional

/-!
# A finite class step on SU(2) as a plaquette weight: coefficients, density, Wilson loop, torus

`s` is a finite set of points `u x ∈ SU(2)`. The class step picks `x ∈ s` uniformly and multiplies by `g u_x g⁻¹`, `g` Haar.
Its coefficient at spin `n/2` is `coef s u n = mean χ_n(u_x)/(n + 1)`.

* `avg s u`: the step on functions; **`avg_iterate_chiK`**: `avg^[A] χ_n = coef^A χ_n` (Schur's junction, a Haar integral);
  **`loop_eq`**: the Wilson loop of spin `n/2` through `A` independent plaquettes is `coef^A`.
* `abs_coef_le_one`, and if no point is central (`(½ tr u_x)² ≤ 1 - σ²`, `σ > 0`): **`abs_coef_le_inv`** `|coef n| ≤ 1/(σ (n+1))`
  and **`abs_coef_le_gap`** `|coef n| ≤ (1 + √(1-σ²))/2 < 1` for every `n ≥ 1`.
* `dens s u k U = ∑ (n+1) coef^k χ_n(U)`: for `k ≥ 4` steps the law has this continuous density (`integral_dens_mul_chiK`,
  **`avg_iterate_eq_conv`**: `k` steps are the convolution with it, on every character), and
  **`abs_dens_sub_one_le`**: `|dens k - 1| ≤ r^{k-4}/σ⁴`, `r` the gap above. One step has no density.
* **`torus_dens`**: the torus glued from one plaquette of `k` steps has partition function
  `∫∫ dens_k(a b a⁻¹ b⁻¹) da db = ∑_n coef n ^ k`.

Used by name: Seth Schultz's `YMCentre.Toy2D` (`chiK`, `schur_junction_native`, `char_orthonormal`, `chiK_conj`,
`integral_conj_invariant`), `RH.MigdalJoin.chiK_eq_cu`, `RH.WilsonLoops.su2Char_eq_cu`, `RH.BoostRotation.su2Char_mul_sin`,
`abs_su2Char_le`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology YMCentre.Toy2D
open YMCentre.Compactified (halfReTr classAngle)
open RH.BoostRotation (su2Char su2Char_mul_sin abs_su2Char_le su2Char_zero)

/-! ## Two bounds for a character off the centre -/

theorem abs_su2Char_mul_sin_le (n : ℕ) (θ : ℝ) : |su2Char n θ| * |Real.sin θ| ≤ 1 := by
  rw [← abs_mul, su2Char_mul_sin]; exact Real.abs_sin_le_one _

theorem su2Char_succ {θ : ℝ} (h : Real.sin θ ≠ 0) (n : ℕ) :
    su2Char (n + 1) θ = Real.cos θ * su2Char n θ + Real.cos (((n : ℝ) + 1) * θ) := by
  refine mul_right_cancel₀ h ?_
  rw [add_mul, mul_assoc, su2Char_mul_sin, su2Char_mul_sin]
  have e : (((n + 1 : ℕ) : ℝ) + 1) * θ = ((n : ℝ) + 1) * θ + θ := by push_cast; ring
  rw [e, Real.sin_add]; ring

theorem abs_su2Char_le_lin {θ : ℝ} (h : Real.sin θ ≠ 0) (n : ℕ) : |su2Char n θ| ≤ |Real.cos θ| * n + 1 := by
  induction n with
  | zero => rw [su2Char_zero]; simp
  | succ n ih =>
    rw [su2Char_succ h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := Real.abs_cos_le_one (((n : ℝ) + 1) * θ)
    have h2 : |Real.cos θ| * |su2Char n θ| ≤ |Real.cos θ| * ((n : ℝ) + 1) := by
      refine mul_le_mul_of_nonneg_left (ih.trans ?_) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (Nat.cast_nonneg (α := ℝ) n)
      linarith
    push_cast; linarith

theorem chiK_eq_su2Char (n : ℕ) (U : SUN 2) : chiK n U = su2Char n (classAngle U) := by
  rw [RH.MigdalJoin.chiK_eq_cu, RH.WilsonLoops.su2Char_eq_cu, RH.MigdalJoin.cos_classAngle]

theorem abs_chiK_le_dim (n : ℕ) (U : SUN 2) : |chiK n U| ≤ n + 1 := by
  rw [chiK_eq_su2Char]; exact abs_su2Char_le n _

theorem chiK_at_one (n : ℕ) : chiK n (1 : SUN 2) = n + 1 := by
  have h : halfReTr (1 : SUN 2) = 1 := by simp [halfReTr]
  rw [RH.MigdalJoin.chiK_eq_cu, h, RH.WilsonLoops.cu_at_one]

theorem sin_classAngle_ge {σ : ℝ} (hσ : 0 < σ) {U : SUN 2} (h : halfReTr U ^ 2 ≤ 1 - σ ^ 2) :
    σ ≤ |Real.sin (classAngle U)| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [sq_abs, Real.sin_sq, RH.MigdalJoin.cos_classAngle]; linarith

/-! ## The coefficients -/

variable {ι : Type*} (s : Finset ι) (u : ι → SUN 2)

/-- **The coefficient of the class step at spin `n/2`**: `mean χ_n(u_x)/(n + 1)`. -/
def coef (n : ℕ) : ℝ := (∑ x ∈ s, chiK n (u x)) / (s.card * ((n : ℝ) + 1))

variable {s u}

theorem coef_zero (hs : s.Nonempty) : coef s u 0 = 1 := by
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [coef, chiK_zero, this]

/-- A bound on every point bounds the coefficient. -/
theorem abs_coef_le (hs : s.Nonempty) {n : ℕ} {B : ℝ} (h : ∀ x ∈ s, |chiK n (u x)| ≤ B) :
    |coef s u n| ≤ B / ((n : ℝ) + 1) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [coef, abs_div, abs_of_pos (mul_pos hc hn), div_le_div_iff₀ (mul_pos hc hn) hn]
  have h1 : |∑ x ∈ s, chiK n (u x)| ≤ s.card * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans (by rw [Finset.sum_const, nsmul_eq_mul]))
  nlinarith

theorem abs_coef_le_one (hs : s.Nonempty) (n : ℕ) : |coef s u n| ≤ 1 := by
  have h := abs_coef_le (u := u) hs (n := n) fun x _ => abs_chiK_le_dim n (u x)
  rwa [div_self (by positivity : (n : ℝ) + 1 ≠ 0)] at h

/-- **Off the centre the coefficients fall like `1/(n + 1)`.** -/
theorem abs_coef_le_inv (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) (n : ℕ) :
    |coef s u n| ≤ 1 / (σ * ((n : ℝ) + 1)) := by
  have h1 := abs_coef_le (u := u) hs (n := n) (B := 1 / σ) fun x hx => by
    rw [chiK_eq_su2Char, le_div_iff₀ hσ]
    exact (mul_le_mul_of_nonneg_left (sin_classAngle_ge hσ (h x hx)) (abs_nonneg _)).trans
      (abs_su2Char_mul_sin_le n _)
  rwa [div_div] at h1

/-- The gap of a class step whose points have `sin ≥ σ`. -/
def gapR (σ : ℝ) : ℝ := (1 + Real.sqrt (1 - σ ^ 2)) / 2

theorem gapR_pos (σ : ℝ) : 0 < gapR σ := by unfold gapR; positivity

theorem gapR_lt_one {σ : ℝ} (hσ : 0 < σ) : gapR σ < 1 := by
  have : Real.sqrt (1 - σ ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith [pow_pos hσ 2]
  unfold gapR; linarith

/-- **Off the centre every coefficient with `n ≥ 1` is at most `(1 + √(1 - σ²))/2 < 1`.** -/
theorem abs_coef_le_gap (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {n : ℕ}
    (hn : 1 ≤ n) : |coef s u n| ≤ gapR σ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := abs_coef_le (u := u) hs (n := n) (B := Real.sqrt (1 - σ ^ 2) * n + 1) fun x hx => by
    have h2 := sin_classAngle_ge hσ (h x hx)
    have h3 : Real.sin (classAngle (u x)) ≠ 0 := fun h0 => by rw [h0, abs_zero] at h2; linarith
    rw [chiK_eq_su2Char]
    refine (abs_su2Char_le_lin h3 n).trans ?_
    have h4 : |Real.cos (classAngle (u x))| ≤ Real.sqrt (1 - σ ^ 2) := by
      rw [RH.MigdalJoin.cos_classAngle]; exact Real.abs_le_sqrt (h x hx)
    have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  refine h1.trans ?_
  have hq : Real.sqrt (1 - σ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg σ]
  rw [gapR, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hn')]

/-! ## The step and the Wilson loop, as Haar integrals -/

variable (s u)

/-- **The class step on functions**: the mean over `x ∈ s` and Haar `g` of `f(g u_x g⁻¹ Q)`. -/
def avg (f : SUN 2 → ℝ) (Q : SUN 2) : ℝ := (∑ x ∈ s, ∫ g, f (g * u x * g⁻¹ * Q) ∂(sunHaar 2)) / s.card

theorem avg_smul (c : ℝ) (f : SUN 2 → ℝ) : avg s u (fun Q => c * f Q) = fun Q => c * avg s u f Q := by
  funext Q
  simp only [avg, integral_const_mul, ← Finset.mul_sum, mul_div_assoc]

theorem avg_chiK (n : ℕ) : avg s u (chiK n) = fun Q => coef s u n * chiK n Q := by
  funext Q
  simp only [avg, schur_junction_native, coef, ← Finset.sum_div, ← Finset.sum_mul]
  field_simp

/-- **`A` steps act on the character of spin `n/2` by `coef^A`.** -/
theorem avg_iterate_chiK (n A : ℕ) : (avg s u)^[A] (chiK n) = fun Q => coef s u n ^ A * chiK n Q := by
  induction A with
  | zero => funext Q; simp
  | succ A ih =>
    rw [Function.iterate_succ_apply', ih, avg_smul, avg_chiK]
    funext Q; ring

/-- **The Wilson loop of spin `n/2` through `A` plaquettes**: the mean of the normalised character of the product of `A`
independent plaquette variables `g_i u_{x_i} g_i⁻¹`. -/
def loop (n A : ℕ) : ℝ := (avg s u)^[A] (chiK n) 1 / ((n : ℝ) + 1)

/-- **The area law, exactly**: the loop is `coef^A`. -/
theorem loop_eq (n A : ℕ) : loop s u n A = coef s u n ^ A := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [loop, avg_iterate_chiK]
  simp only [chiK_at_one]
  field_simp

/-! ## The density of `k` steps -/

/-- **The density of `k` steps** in its character expansion. -/
def dens (k : ℕ) (U : SUN 2) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * coef s u n ^ k * chiK n U

/-- The bound of the terms: `r^{k-4}/(σ⁴ (n+1)²)`. -/
def tb (r σ : ℝ) (k n : ℕ) : ℝ := (r ^ (k - 4) / σ ^ 4) * (1 / ((n : ℝ) + 1) ^ 2)

variable {s u}

theorem term_le (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ}
    (hk : 4 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) {n : ℕ} (hr : |coef s u n| ≤ r) :
    ((n : ℝ) + 1) ^ 2 * |coef s u n| ^ k ≤ tb r σ k n := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hr (k - 4)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_coef_le_inv hs hσ h n) 4
  have e : |coef s u n| ^ k = |coef s u n| ^ (k - 4) * |coef s u n| ^ 4 := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  calc ((n : ℝ) + 1) ^ 2 * (|coef s u n| ^ (k - 4) * |coef s u n| ^ 4)
      ≤ ((n : ℝ) + 1) ^ 2 * (r ^ (k - 4) * (1 / (σ * ((n : ℝ) + 1))) ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (pow_nonneg hr0 _)
    _ = tb r σ k n := by unfold tb; field_simp

theorem summable_inv_sq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
  simpa using h

theorem summable_tb (r σ : ℝ) (k : ℕ) : Summable (tb r σ k) := summable_inv_sq.mul_left _

/-- `∑_{n ≥ 1} 1/(n+1)² ≤ 1`. -/
theorem tsum_inv_sq_le : ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
  have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / (((N + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      linarith
  have := h N
  have h2 : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- The bound of all the terms of the density, `n = 0` included. -/
def tb0 (σ : ℝ) (k n : ℕ) : ℝ := if n = 0 then 1 else tb (gapR σ) σ k n

theorem summable_tb0 (σ : ℝ) (k : ℕ) : Summable (tb0 σ k) := by
  refine (summable_nat_add_iff 1).1 ?_
  simpa [tb0] using (summable_nat_add_iff 1).2 (summable_tb (gapR σ) σ k)

theorem norm_term_le (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ}
    (hk : 4 ≤ k) (n : ℕ) : ((n : ℝ) + 1) ^ 2 * |coef s u n| ^ k ≤ tb0 σ k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tb0, coef_zero hs]
  · rw [tb0, if_neg hn.ne']; exact term_le hs hσ h hk (gapR_pos σ).le (abs_coef_le_gap hs hσ h hn)

theorem norm_dens_term_le (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ}
    (hk : 4 ≤ k) (n : ℕ) (U : SUN 2) : ‖((n : ℝ) + 1) * coef s u n ^ k * chiK n U‖ ≤ tb0 σ k n := by
  refine le_trans ?_ (norm_term_le hs hσ h hk n)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have := mul_le_mul_of_nonneg_left (abs_chiK_le_dim n U)
    (by positivity : 0 ≤ ((n : ℝ) + 1) * |coef s u n| ^ k)
  calc _ ≤ _ := this
    _ = _ := by ring

theorem continuous_dens (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2) {k : ℕ}
    (hk : 4 ≤ k) : Continuous (dens s u k) :=
  continuous_tsum (fun n => continuous_const.mul (continuous_chiK n)) (summable_tb0 σ k)
    fun n U => norm_dens_term_le hs hσ h hk n U

theorem dens_conj (k : ℕ) (g U : SUN 2) : dens s u k (g * U * g⁻¹) = dens s u k U := by
  unfold dens; simp only [chiK_conj]

theorem dens_inv (k : ℕ) (U : SUN 2) : dens s u k U⁻¹ = dens s u k U := by
  unfold dens chiK; simp only [halfReTr_inv]

/-- **The density is near `1`**: `|dens k U - 1| ≤ r^{k-4}/σ⁴`, for any bound `r` of the coefficients with `n ≥ 1`. -/
theorem abs_dens_sub_one_le (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2)
    {k : ℕ} (hk : 4 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ n, 1 ≤ n → |coef s u n| ≤ r) (U : SUN 2) :
    |dens s u k U - 1| ≤ r ^ (k - 4) / σ ^ 4 := by
  have hS : Summable fun n : ℕ => ((n : ℝ) + 1) * coef s u n ^ k * chiK n U :=
    Summable.of_norm_bounded (summable_tb0 σ k) fun n => norm_dens_term_le hs hσ h hk n U
  have h0 : dens s u k U - 1 = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * coef s u (n + 1) ^ k * chiK (n + 1) U := by
    rw [dens, hS.tsum_eq_zero_add]
    simp [coef_zero hs, chiK_zero]
  have hE : 0 ≤ r ^ (k - 4) / σ ^ 4 := div_nonneg (pow_nonneg hr0 _) (by positivity)
  have hT : Summable fun n : ℕ => tb r σ k (n + 1) := (summable_nat_add_iff 1).2 (summable_tb r σ k)
  rw [h0, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hT.hasSum fun n => ?_).trans ?_
  · refine le_trans ?_ (term_le hs hσ h hk hr0 (hr (n + 1) (Nat.succ_le_succ (Nat.zero_le n))))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1)]
    have := mul_le_mul_of_nonneg_left (abs_chiK_le_dim (n + 1) U)
      (by positivity : 0 ≤ (((n + 1 : ℕ) : ℝ) + 1) * |coef s u (n + 1)| ^ k)
    calc _ ≤ _ := this
      _ = _ := by ring
  · unfold tb
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right hE tsum_inv_sq_le

theorem integral_tsum_of_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {F : ℕ → X → ℝ}
    {B : ℕ → ℝ} (hB : Summable B) (hF : ∀ n, Integrable (F n) μ) (h : ∀ n x, ‖F n x‖ ≤ B n) :
    ∫ x, ∑' n, F n x ∂μ = ∑' n, ∫ x, F n x ∂μ :=
  (integral_tsum_of_summable_integral_norm hF (Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
    (fun n => integral_norm_le_of_le μ (h n)) hB)).symm

/-- **The coefficients of the density are `coef^k`**: `∫ dens_k χ_l = (l + 1) coef_l^k`. -/
theorem integral_dens_mul_chiK (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2)
    {k : ℕ} (hk : 4 ≤ k) (l : ℕ) :
    ∫ U, dens s u k U * chiK l U ∂(sunHaar 2) = ((l : ℝ) + 1) * coef s u l ^ k := by
  have e : ∀ U, dens s u k U * chiK l U = ∑' n : ℕ, ((n : ℝ) + 1) * coef s u n ^ k * chiK n U * chiK l U := fun U => by
    rw [dens, tsum_mul_right]
  simp_rw [e]
  rw [integral_tsum_of_bound (F := fun n U => ((n : ℝ) + 1) * coef s u n ^ k * chiK n U * chiK l U) (sunHaar 2)
    ((summable_tb0 σ k).mul_right ((l : ℝ) + 1))
    (fun n => integrable_sunHaar ((continuous_const.mul (continuous_chiK n)).mul (continuous_chiK l)))
    (fun n U => by
      rw [norm_mul]
      exact mul_le_mul (norm_dens_term_le hs hσ h hk n U) (abs_chiK_le_dim l U) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_dens_term_le hs hσ h hk n U)))]
  have e2 : ∀ n : ℕ, ∫ U, ((n : ℝ) + 1) * coef s u n ^ k * chiK n U * chiK l U ∂(sunHaar 2) =
      if n = l then ((l : ℝ) + 1) * coef s u l ^ k else 0 := fun n => by
    simp only [mul_assoc]
    rw [integral_const_mul, integral_const_mul, char_orthonormal openSU2CharacterStatements]
    split_ifs with hnl
    · rw [hnl]; ring
    · ring
  simp_rw [e2]
  exact tsum_ite_eq l _

/-- **The total mass of the density is `1`.** -/
theorem integral_dens (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2)
    {k : ℕ} (hk : 4 ≤ k) : ∫ U, dens s u k U ∂(sunHaar 2) = 1 := by
  have := integral_dens_mul_chiK hs hσ h hk 0
  simpa [chiK_zero, coef_zero hs] using this

/-- Convolution of a character with a continuous class function. -/
theorem conv_chiK {w : SUN 2 → ℝ} (hw : Continuous w) (hc : ∀ g U, w (g * U * g⁻¹) = w U) (n : ℕ) (Q : SUN 2) :
    ∫ Z, w Z * chiK n (Z * Q) ∂(sunHaar 2) = (∫ Z, w Z * chiK n Z ∂(sunHaar 2)) / ((n : ℝ) + 1) * chiK n Q := by
  set F : SUN 2 → SUN 2 → ℝ := fun g Z => w Z * chiK n (g * Z * g⁻¹ * Q) with hF
  have h1 : ∀ g : SUN 2, ∫ Z, F g Z ∂(sunHaar 2) = ∫ Z, w Z * chiK n (Z * Q) ∂(sunHaar 2) := fun g => by
    rw [← integral_conj_invariant (fun Z => w Z * chiK n (Z * Q)) g]
    congr 1; ext Z; simp only [hF, hc]
  have hFc : Continuous (Function.uncurry F) :=
    (hw.comp continuous_snd).mul ((continuous_chiK n).comp
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_const))
  have hFint : Integrable (Function.uncurry F) ((sunHaar 2).prod (sunHaar 2)) :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ Z, w Z * chiK n (Z * Q) ∂(sunHaar 2)
      = ∫ g, ∫ Z, F g Z ∂(sunHaar 2) ∂(sunHaar 2) := by simp [h1]
    _ = ∫ Z, ∫ g, F g Z ∂(sunHaar 2) ∂(sunHaar 2) := integral_integral_swap hFint
    _ = ∫ Z, w Z * chiK n Z * (chiK n Q / ((n : ℝ) + 1)) ∂(sunHaar 2) := by
        congr 1; ext Z
        simp only [hF]
        rw [integral_const_mul, schur_junction_native]; ring
    _ = _ := by rw [integral_mul_const]; ring

/-- **`k ≥ 4` steps are the convolution with the density**, on every character. -/
theorem avg_iterate_eq_conv (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2)
    {k : ℕ} (hk : 4 ≤ k) (n : ℕ) (Q : SUN 2) :
    (avg s u)^[k] (chiK n) Q = ∫ Z, dens s u k Z * chiK n (Z * Q) ∂(sunHaar 2) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [avg_iterate_chiK, conv_chiK (continuous_dens hs hσ h hk) (dens_conj k), integral_dens_mul_chiK hs hσ h hk]
  field_simp

/-! ## The torus -/

theorem integral_commutator (n : ℕ) :
    ∫ b, ∫ a, chiK n (a * b * a⁻¹ * b⁻¹) ∂(sunHaar 2) ∂(sunHaar 2) = 1 / ((n : ℝ) + 1) := by
  have h : ∀ b : SUN 2, chiK n b⁻¹ = chiK n b := fun b => by unfold chiK; rw [halfReTr_inv]
  simp only [schur_junction_native, h]
  rw [integral_div, char_orthonormal openSU2CharacterStatements, if_pos rfl]

/-- **The torus glued from one plaquette of `k ≥ 4` steps**: `∫∫ dens_k(a b a⁻¹ b⁻¹) da db = ∑_n coef_n^k`. -/
theorem torus_dens (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2)
    {k : ℕ} (hk : 4 ≤ k) :
    ∫ b, ∫ a, dens s u k (a * b * a⁻¹ * b⁻¹) ∂(sunHaar 2) ∂(sunHaar 2) = ∑' n : ℕ, coef s u n ^ k := by
  have hcc : ∀ n : ℕ, Continuous fun p : SUN 2 × SUN 2 => ((n : ℝ) + 1) * coef s u n ^ k * chiK n (p.2 * p.1 * p.2⁻¹ * p.1⁻¹) :=
    fun n => continuous_const.mul ((continuous_chiK n).comp (by fun_prop))
  have hin : ∀ b : SUN 2, ∫ a, dens s u k (a * b * a⁻¹ * b⁻¹) ∂(sunHaar 2) =
      ∑' n : ℕ, ∫ a, ((n : ℝ) + 1) * coef s u n ^ k * chiK n (a * b * a⁻¹ * b⁻¹) ∂(sunHaar 2) := fun b =>
    integral_tsum_of_bound (sunHaar 2) (summable_tb0 σ k)
      (fun n => integrable_sunHaar ((hcc n).comp (f := fun a : SUN 2 => (b, a)) (by fun_prop)))
      fun n a => norm_dens_term_le hs hσ h hk n _
  have hval : ∀ (n : ℕ) (b : SUN 2), ∫ a, ((n : ℝ) + 1) * coef s u n ^ k * chiK n (a * b * a⁻¹ * b⁻¹) ∂(sunHaar 2) =
      coef s u n ^ k * (chiK n b * chiK n b) := fun n b => by
    have h' : chiK n b⁻¹ = chiK n b := by unfold chiK; rw [halfReTr_inv]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [integral_const_mul, schur_junction_native, h']; field_simp
  simp_rw [hin, hval]
  rw [integral_tsum_of_bound (F := fun n b => coef s u n ^ k * (chiK n b * chiK n b)) (sunHaar 2) (summable_tb0 σ k)
    (fun n => (integrable_sunHaar ((continuous_chiK n).mul (continuous_chiK n))).const_mul _)
    (fun n b => by
      refine le_trans ?_ (norm_term_le hs hσ h hk n)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have h1 := abs_chiK_le_dim n b
      have h2 := mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
      calc _ ≤ |coef s u n| ^ k * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring)]
  refine tsum_congr fun n => ?_
  rw [integral_const_mul, char_orthonormal openSU2CharacterStatements, if_pos rfl, mul_one]

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.loop_eq
#print axioms RH.HurwitzGauge.abs_coef_le_inv
#print axioms RH.HurwitzGauge.abs_coef_le_gap
#print axioms RH.HurwitzGauge.abs_dens_sub_one_le
#print axioms RH.HurwitzGauge.integral_dens_mul_chiK
#print axioms RH.HurwitzGauge.avg_iterate_eq_conv
#print axioms RH.HurwitzGauge.torus_dens
