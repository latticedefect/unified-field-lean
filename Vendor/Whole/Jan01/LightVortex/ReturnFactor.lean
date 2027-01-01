import Vendor.Whole.Dec22.HartnollAdelic.SymSquare
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A collapse that repeats is one Euler factor, with its pole at the critical power

Tom, 2027-01-01: "euler products", "Write the Lean". A velocity that repeats itself when it is looked at closer, `u (λ x) = λ⁻¹ R u (R⁻¹ x)` with `0 < λ < 1` and `R` a turn: the last state of OpenAI's returning profiles (*Robust blowup V*, `W(s + D) = R · W(s)`, `λ = e^{−D}`).

* `Repeats lam R u`. `shell_step`: each shell holds `λ^{d − q}` times as much of `‖u‖^q` as the one outside it, `d` the dimension of space.
* **`ball_is_factor`**: in the ball, `∫ ‖u‖^q = (∫ over one shell) / (1 − λ^{d − q})`. **`factor_form`**: `λ^{d − q} = e^{−(d − q)D}`, so this is `(1 − e^{−sℓ})⁻¹` with `s = d − q` and `ℓ = D`, the factor of one closed orbit of length `D` (`RH.MeetIntegers.OrbitSystem.orbit_product`), and at `D = log p` it is the factor of `ζ` at `p` (`prime_factor`).
* **`ball_finite_iff`**: it is finite exactly for `q < d`. In three dimensions the energy, `q = 2`, is finite; the pole is at `q = 3`, the critical power of Navier–Stokes, where each repeat adds the same amount.
* **`zoom_amount`**, `return_rate`, **`return_contracts_iff`**: one return multiplies the `L^q` norm by `e^{−(1 − d/q)D}`. It contracts exactly for `q > d`, above the pole. That contraction, with a compact remainder, is why in both proofs only finitely many directions grow: OpenAI work in `L⁴` and Alpöge and Buckmaster in `Ḣ¹ ⊂ L⁶`, and their two rates `e^{−D/4}` and `e^{−S/4}` are this one (`two_papers`). At `q = d` there is none, so neither could work there.
* **`turn_det`**: the turn by `2φ` about an axis has `det (1 − X R) = (1 − α²X)(1 − X)(1 − α⁻²X)`, `α = e^{iφ}`: the symmetric square of the pair `α, α⁻¹`. **`turn_series`**: its inverse is the series of the tree's `sym2Coef`, the local factor of the wave's symmetric square (`RH.BilliardBound.wave_sym2`).

**Triviality check.** A geometric series and a change of variables. What it says: a blow-up that repeats has the form of one prime, and the critical space of the fluid is where that factor has its pole. Near in the tree: `RH.HiggsTorus.fits_iff_euler_pole` (a wave with the period `log p`), `RH.EchoRay`.

**Not here.** A product over primes. One return is one factor; the product needs a return for each prime, and they are in `PrimeReturn.lean` and `OneClock.lean`. That a solution of the equations has such a last state: that is their theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open MeasureTheory Set Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A velocity that repeats itself, smaller and turned.** -/
def Repeats (lam : ℝ) (R : E ≃ₗᵢ[ℝ] E) (u : E → E) : Prop := ∀ x, u (lam • x) = lam⁻¹ • R (u (R.symm x))

/-- The `k`-th shell. -/
def shell (lam : ℝ) (k : ℕ) : Set E := {x | lam ^ (k + 1) ≤ ‖x‖ ∧ ‖x‖ < lam ^ k}

theorem shells_cover {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : (⋃ k, shell lam k : Set E) = Metric.ball 0 1 \ {0} := by
  ext x
  simp only [mem_iUnion, mem_diff, mem_ball_zero_iff, mem_singleton_iff, shell, mem_setOf_eq]
  constructor
  · rintro ⟨k, h2, h3⟩
    exact ⟨h3.trans_le (pow_le_one₀ h0.le h1.le), norm_pos_iff.1 ((pow_pos h0 _).trans_le h2)⟩
  · rintro ⟨h2, h3⟩
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 h3) h2.le h0 h1
    rcases hn'.lt_or_eq with h | h
    · exact ⟨n, hn.le, h⟩
    · rcases n with - | n
      · rw [pow_zero] at h; exact absurd h h2.ne
      · exact ⟨n, h.ge, by rw [h, pow_succ]; exact mul_lt_of_lt_one_right (pow_pos h0 n) h1⟩

theorem shells_disjoint {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : Pairwise (Function.onFun Disjoint fun k => (shell lam k : Set E)) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (shell lam i : Set E) (shell lam j) := fun i j hij => disjoint_left.2 fun x hx hy => by
    have := pow_le_pow_of_le_one h0.le h1.le (Nat.succ_le_of_lt hij)
    exact absurd (hx.1.trans_lt hy.2) (not_lt.2 this)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  exacts [key i j h, (key j i h).symm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- How much of `‖u‖^q` the set `S` holds. -/
def amount (q : ℝ) (u : E → E) (S : Set E) : ℝ≥0∞ := ∫⁻ x in S, ENNReal.ofReal (‖u x‖ ^ q)

omit [FiniteDimensional ℝ E] in
theorem shell_meas (lam : ℝ) (k : ℕ) : MeasurableSet (shell lam k : Set E) :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

variable {lam : ℝ} {R : E ≃ₗᵢ[ℝ] E} {u : E → E}

/-- **Each shell holds `λ^{d − q}` times what the one outside it holds.** -/
theorem shell_step (hu : Repeats lam R u) (h0 : 0 < lam) (q : ℝ) (k : ℕ) :
    amount q u (shell lam (k + 1)) = ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) - q)) * amount q u (shell lam k) := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → E → ℝ≥0∞, G = fun k => (shell lam k).indicator fun x => ENNReal.ofReal (‖u x‖ ^ q) := ⟨_, rfl⟩
  have ha : ∀ k, amount q u (shell lam k) = ∫⁻ x, G k x := fun k => by rw [hG, lintegral_indicator (shell_meas lam k)]; rfl
  have hp : ∀ x, G (k + 1) (lam • x) = ENNReal.ofReal (lam ^ (-q)) * G k (R.symm x) := fun x => by
    have hn : ‖lam • x‖ = lam * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg h0.le]
    have hm : lam • x ∈ (shell lam (k + 1) : Set E) ↔ R.symm x ∈ (shell lam k : Set E) := by
      simp only [shell, mem_setOf_eq, hn, LinearIsometryEquiv.norm_map, pow_succ' lam (k + 1), pow_succ' lam k]
      rw [mul_le_mul_iff_right₀ h0, mul_lt_mul_iff_right₀ h0]
    rw [hG]
    by_cases hx : R.symm x ∈ (shell lam k : Set E)
    · simp only [indicator_of_mem hx, indicator_of_mem (hm.2 hx)]
      rw [hu, norm_smul, LinearIsometryEquiv.norm_map, norm_inv, Real.norm_of_nonneg h0.le, Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow h0.le, ← Real.rpow_neg h0.le, ENNReal.ofReal_mul (by positivity)]
    · simp only [indicator_of_notMem hx, indicator_of_notMem fun h => hx (hm.1 h), mul_zero]
  have hc : ∫⁻ x, G (k + 1) (lam • x) = ENNReal.ofReal (|(lam ^ finrank ℝ E)⁻¹|) * ∫⁻ x, G (k + 1) x := by
    have h1 := lintegral_map_equiv (μ := (volume : Measure E)) (G (k + 1)) (Homeomorph.smulOfNeZero lam h0.ne').toMeasurableEquiv
    have h2 : Measure.map (Homeomorph.smulOfNeZero lam h0.ne').toMeasurableEquiv (volume : Measure E) = ENNReal.ofReal (|(lam ^ finrank ℝ E)⁻¹|) • volume := Measure.map_addHaar_smul volume h0.ne'
    rw [h2, lintegral_smul_measure] at h1
    exact h1.symm
  have hr : ∫⁻ x, G k (R.symm x) = ∫⁻ x, G k x := by
    have h1 := lintegral_map_equiv (μ := (volume : Measure E)) (G k) R.symm.toMeasurableEquiv
    have h2 : Measure.map R.symm.toMeasurableEquiv (volume : Measure E) = volume := R.symm.measurePreserving.map_eq
    rw [h2] at h1
    exact h1.symm
  have hd : 0 < lam ^ finrank ℝ E := pow_pos h0 _
  simp only [hp] at hc
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hr, abs_of_pos (inv_pos.2 hd)] at hc
  rw [ha, ha, sub_eq_add_neg, Real.rpow_add h0, Real.rpow_natCast, ENNReal.ofReal_mul hd.le, mul_assoc, hc, ← mul_assoc, ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul]

theorem shell_amount (hu : Repeats lam R u) (h0 : 0 < lam) (q : ℝ) (k : ℕ) :
    amount q u (shell lam k) = ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) - q)) ^ k * amount q u (shell lam 0) := by
  induction k with
  | zero => simp
  | succ k ih => rw [shell_step hu h0, ih, pow_succ', mul_assoc]

/-- **In the ball the repeats add up to one Euler factor.** When `λ^{d − q} ≥ 1` the factor is infinite, and so is the amount, unless the shell is empty of it. -/
theorem ball_is_factor [Nontrivial E] (hu : Repeats lam R u) (h0 : 0 < lam) (h1 : lam < 1) (q : ℝ) :
    amount q u (Metric.ball 0 1) = (1 - ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) - q)))⁻¹ * amount q u (shell lam 0) := by
  have e : amount q u (Metric.ball 0 1) = amount q u (⋃ k, shell lam k) := by
    rw [shells_cover h0 h1]
    exact (setLIntegral_congr (diff_null_ae_eq_self (measure_singleton 0))).symm
  rw [e, amount, lintegral_iUnion (shell_meas lam) (shells_disjoint h0 h1), ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun k => shell_amount hu h0 q k

/-- **The pole is at the critical power `q = d`**: what a repeating collapse holds of `‖u‖^q` is finite exactly below it. -/
theorem ball_finite_iff [Nontrivial E] (hu : Repeats lam R u) (h0 : 0 < lam) (h1 : lam < 1) {q : ℝ} (hs : amount q u (shell lam 0) ≠ 0) (ht : amount q u (shell lam 0) ≠ ⊤) :
    amount q u (Metric.ball 0 1) ≠ ⊤ ↔ q < finrank ℝ E := by
  rw [ball_is_factor hu h0 h1]
  have h2 : ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) - q)) < 1 ↔ q < finrank ℝ E := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos, Real.rpow_lt_one_iff_of_pos h0]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (not_lt.2 h1.le)
      · linarith
    · intro h; exact Or.inr ⟨h1, by linarith⟩
  rw [← h2]
  constructor
  · intro h
    by_contra hn
    rw [tsub_eq_zero_of_le (not_lt.1 hn), ENNReal.inv_zero, ENNReal.top_mul hs] at h
    exact h rfl
  · intro h
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt h).ne') ht

/-- **The factor of a closed orbit**: with `λ = e^{−D}`, `λ^s = e^{−sD}`. -/
theorem factor_form (D s : ℝ) : Real.exp (-D) ^ s = Real.exp (-(s * D)) := by rw [← Real.exp_mul]; congr 1; ring

/-- **At the period `log p` it is the factor of `ζ` at `p`.** -/
theorem prime_factor {p : ℕ} (hp : 0 < p) (s : ℝ) : (1 - Real.exp (-Real.log p) ^ s)⁻¹ = (1 - (p : ℝ) ^ (-s))⁻¹ := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp
  rw [factor_form, Real.rpow_def_of_pos h]; congr 3; ring

/-! ## One return in `L^q` -/

/-- **One return of the zoom multiplies what a field holds of `‖u‖^q` by `l^{q − d}`**, for the scaling `u ↦ l u(l ·)` of Navier–Stokes, with any turn. -/
theorem zoom_amount (u : E → E) {l : ℝ} (h0 : 0 < l) (q : ℝ) :
    amount q (fun x => l • R (u (l • R.symm x))) Set.univ = ENNReal.ofReal (l ^ (q - finrank ℝ E)) * amount q u Set.univ := by
  simp only [amount, Measure.restrict_univ]
  have hp : ∀ x, ENNReal.ofReal (‖l • R (u (l • R.symm x))‖ ^ q) = ENNReal.ofReal (l ^ q) * ENNReal.ofReal (‖u (l • R.symm x)‖ ^ q) := fun x => by
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg h0.le, Real.mul_rpow h0.le (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
  simp only [hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  obtain ⟨G, hG⟩ : ∃ G : E → ℝ≥0∞, G = fun x => ENNReal.ofReal (‖u x‖ ^ q) := ⟨_, rfl⟩
  have hr : ∫⁻ x, G (l • R.symm x) = ∫⁻ x, G (l • x) := by
    have h1 := lintegral_map_equiv (μ := (volume : Measure E)) (fun x => G (l • x)) R.symm.toMeasurableEquiv
    have h2 : Measure.map R.symm.toMeasurableEquiv (volume : Measure E) = volume := R.symm.measurePreserving.map_eq
    rw [h2] at h1
    exact h1.symm
  have hd : 0 < l ^ finrank ℝ E := pow_pos h0 _
  have hc : ∫⁻ x, G (l • x) = ENNReal.ofReal ((l ^ finrank ℝ E)⁻¹) * ∫⁻ x, G x := by
    have h1 := lintegral_map_equiv (μ := (volume : Measure E)) G (Homeomorph.smulOfNeZero l h0.ne').toMeasurableEquiv
    have h2 : Measure.map (Homeomorph.smulOfNeZero l h0.ne').toMeasurableEquiv (volume : Measure E) = ENNReal.ofReal (|(l ^ finrank ℝ E)⁻¹|) • volume := Measure.map_addHaar_smul volume h0.ne'
    rw [h2, lintegral_smul_measure, abs_of_pos (inv_pos.2 hd)] at h1
    exact h1.symm
  have e : (∫⁻ x, ENNReal.ofReal (‖u (l • R.symm x)‖ ^ q)) = ∫⁻ x, G (l • R.symm x) := by rw [hG]
  have e2 : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ q)) = ∫⁻ x, G x := by rw [hG]
  rw [e, e2, hr, hc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub h0, Real.rpow_natCast, div_eq_mul_inv]

/-- **The rate of one return**: the norm is the `q`-th root, so a return of length `D` multiplies it by `e^{−(1 − d/q) D}`. -/
theorem return_rate {q : ℝ} (hq : 0 < q) (d D : ℝ) : (Real.exp (-D) ^ (q - d)) ^ (1 / q) = Real.exp (-((1 - d / q) * D)) := by
  rw [← Real.rpow_mul (Real.exp_pos _).le, ← Real.exp_mul]; congr 1; field_simp

/-- **The zoom contracts exactly above the critical power**, where the sum over the repeats has passed its pole: `ball_finite_iff` read from the other side. -/
theorem return_contracts_iff {q d D : ℝ} (hq : 0 < q) (hD : 0 < D) : Real.exp (-((1 - d / q) * D)) < 1 ↔ d < q := by
  rw [Real.exp_lt_one_iff, neg_lt_zero, mul_pos_iff_of_pos_right hD, sub_pos, div_lt_one hq]

/-- **The two proofs use one rate.** OpenAI's space is `L⁴`, with the length as clock: `e^{−D/4}`. Alpöge and Buckmaster's is `Ḣ¹ ⊂ L⁶`, with the time left as clock, `D = S/2`: `e^{−S/4}`. -/
theorem two_papers (D S : ℝ) : Real.exp (-((1 - 3 / 4) * D)) = Real.exp (-(D / 4)) ∧ Real.exp (-((1 - 3 / 6) * (S / 2))) = Real.exp (-(S / 4)) := by
  constructor <;> congr 1 <;> ring

/-! ## The turn -/

/-- The turn by `2φ` about the third axis. -/
def turnBy (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![(Real.cos (2 * φ) : ℂ), -(Real.sin (2 * φ) : ℂ), 0; (Real.sin (2 * φ) : ℂ), (Real.cos (2 * φ) : ℂ), 0; 0, 0, 1]

/-- **The turn's factor is the symmetric square's**: for `α = e^{iφ}`, `β = e^{−iφ}`. -/
theorem turn_det (φ : ℝ) (X : ℂ) :
    (1 - X • turnBy φ).det = (1 - Complex.exp (φ * Complex.I) ^ 2 * X) * (1 - X) * (1 - Complex.exp (-(φ * Complex.I)) ^ 2 * X) := by
  obtain ⟨a, ha⟩ : ∃ a, a = Complex.exp (φ * Complex.I) ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Complex.exp (-(φ * Complex.I)) ^ 2 := ⟨_, rfl⟩
  have hab : a * b = 1 := by rw [ha, hb, ← mul_pow, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_pow]
  have hsum : a + b = 2 * (Real.cos (2 * φ) : ℂ) := by
    rw [ha, hb, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
  have hcs : (Real.sin (2 * φ) : ℂ) ^ 2 + (Real.cos (2 * φ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (2 * φ)
  obtain ⟨c, hc⟩ : ∃ c, c = (Real.cos (2 * φ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (Real.sin (2 * φ) : ℂ) := ⟨_, rfl⟩
  rw [← ha, ← hb, turnBy, ← hc, ← hd, Matrix.det_fin_three]
  rw [← hc] at hsum
  rw [← hc, ← hd] at hcs
  simp [Matrix.one_apply]
  linear_combination (X ^ 2 * (1 - X)) * hcs - (X ^ 2 * (1 - X)) * hab + (X * (1 - X)) * hsum

open PowerSeries RH.BilliardBound in
/-- **Its inverse is the series of the symmetric square's coefficients**, for any pair `α, β`. -/
theorem turn_series (α β : ℂ) : PowerSeries.mk (sym2Coef α β) * ((1 - C (α ^ 2) * X) * (1 - X) * (1 - C (β ^ 2) * X)) = 1 := by
  have h1 : PowerSeries.mk (sym2Coef α β) * (1 - X) = PowerSeries.mk (symTrace (α ^ 2) (β ^ 2)) := by
    ext n
    rcases n with - | n
    · simp [mul_sub, sym2Coef]
    · simp [mul_sub, coeff_succ_mul_X, sym2Coef_succ]
  have h2 : PowerSeries.mk (symTrace (α ^ 2) (β ^ 2)) * (1 - C (α ^ 2) * X) = PowerSeries.mk fun n => (β ^ 2) ^ n := by
    ext n
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ (C (α ^ 2))]
    rcases n with - | n
    · simp [symTrace_zero]
    · rw [map_sub, coeff_succ_mul_X, coeff_C_mul, coeff_mk, coeff_mk, coeff_mk, symTrace_succ]; ring
  have h3 : (PowerSeries.mk fun n => (β ^ 2) ^ n) * (1 - C (β ^ 2) * X) = 1 := by
    ext n
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ (C (β ^ 2))]
    rcases n with - | n
    · simp
    · rw [map_sub, coeff_succ_mul_X, coeff_C_mul, coeff_mk, coeff_mk, pow_succ', sub_self, coeff_one, if_neg (Nat.succ_ne_zero n)]
  calc _ = PowerSeries.mk (sym2Coef α β) * (1 - X) * (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) := by ring
    _ = 1 := by rw [h1, h2, h3]

end RH.LightVortex

end
