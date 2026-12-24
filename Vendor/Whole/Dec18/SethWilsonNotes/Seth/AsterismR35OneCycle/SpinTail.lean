import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WeightedTail

set_option autoImplicit false

open MeasureTheory

namespace R35

noncomputable section

variable {p : ℝ}

/-- At twice-spin n+3 the Casimir is at least 15+9n, including n=0 and n=1. -/
private theorem casimir (n : ℕ) :
    ((n : ℝ) + 3) * ((n : ℝ) + 5) ≥ 15 + 9 * (n : ℝ) := by
  have h : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  nlinarith

theorem grossWeight_tail_lower (hp : 3 ≤ p) (n : ℕ) :
    32 * 8 ^ n ≤ grossWeight (sGross p) (n + 3) := by
  have he : (32 : ℝ) * 8 ^ n = Real.exp ((5 + 3 * (n : ℝ)) * Real.log 2) := by
    rw [show (5 + 3 * (n : ℝ)) * Real.log 2 =
      (↑(5 : ℕ) * Real.log 2) + n * (↑(3 : ℕ) * Real.log 2) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hl : Real.log 2 ≤ Real.log (p - 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [he, grossWeight, sGross, Real.exp_le_exp]
  push_cast
  calc
    _ ≤ (((n : ℝ) + 3) * (n + 5) / 3) * Real.log (p - 1) :=
      mul_le_mul (by linarith only [casimir n]) hl
        (Real.log_nonneg (by norm_num)) (by positivity)
    _ = _ := by ring

private theorem dim_sq (n : ℕ) : ((n : ℝ) + 4) ^ 2 ≤ 16 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ (2 : ℝ) n]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- For p ≥ 3 the squared evaluation constants are bounded by a geometric
series of sum 2/3, with no upper cutoff on spin. -/
def grossTailWeights (hp : 3 ≤ p) :
    SpinWeights (fun n => grossWeight (sGross p) (n + 3)) (2 / 3) where
  nonneg := fun _ => (Real.exp_pos _).le
  b := fun n => (1 / 2) * (1 / 4) ^ n
  b_nonneg := fun _ => by positivity
  cost := by
    intro n
    apply (dim_sq n).trans
    calc
      16 * (2 : ℝ) ^ n = 1 / 2 * (1 / 4) ^ n * (32 * 8 ^ n) := by
        rw [mul_mul_mul_comm, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (grossWeight_tail_lower hp n) (by positivity)
  total := by
    have hh := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).mul_left (1 / 2)
    norm_num at hh
    exact hh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m : ℕ → ℝ} {tail : Ω → ℝ} [IsProbabilityMeasure μ]

private theorem relax {x : ℝ} (hx : x ^ 2 ≤ 2 / 3 * (∑' k : ℕ,
    grossWeight (sGross p) (k + 3) * m (k + 3))) :
    x ^ 2 ≤ ∑' k : ℕ, grossWeight (sGross p) (k + 3) * m (k + 3) := by
  linarith only [sq_nonneg x, hx]

theorem spinTail_bound (hp : 3 ≤ p) (hn : ∀ k, 0 ≤ m k)
    (hs : Summable (fun k : ℕ => grossWeight (sGross p) (k + 3) * m (k + 3)))
    (ht : ∀ᵐ ω ∂μ, 0 ≤ tail ω) (hm : AEStronglyMeasurable tail μ)
    (hd : ∀ᵐ ω ∂μ, tail ω ≤ ∑' k : ℕ, ((k : ℝ) + 4) * Real.sqrt (m (k + 3))) :
    Integrable (fun ω => tail ω ^ p) μ ∧
      moment μ p tail ^ 2 ≤ ∑' k : ℕ, grossWeight (sGross p) (k + 3) * m (k + 3) := by
  obtain ⟨hi, hb⟩ := (grossTailWeights hp).bound (show 0 < p by linarith) hn hs ht hm hd
  exact ⟨hi, relax hb⟩

/-- Both analytic tail fields in PositiveModes follow from the common weighted
series and the dimension bound on the actual vector coefficients. -/
theorem spinTail_of_modes {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (hp : 3 ≤ p) (hn : ∀ k, 0 ≤ m k)
    (hs : Summable (fun k : ℕ => grossWeight (sGross p) (k + 3) * m (k + 3)))
    (ht : ∀ᵐ ω ∂μ, 0 ≤ tail ω) (hm : AEStronglyMeasurable tail μ) (f : ℕ → Ω → E)
    (hf : ∀ᵐ ω ∂μ, ∀ k : ℕ, ‖f k ω‖ ≤ ((k : ℝ) + 4) * Real.sqrt (m (k + 3)))
    (hd : ∀ᵐ ω ∂μ, tail ω ≤ ‖∑' k : ℕ, f k ω‖) :
    Integrable (fun ω => tail ω ^ p) μ ∧
      moment μ p tail ^ 2 ≤ ∑' k : ℕ, grossWeight (sGross p) (k + 3) * m (k + 3) := by
  obtain ⟨hi, hb⟩ :=
    (grossTailWeights hp).of_modes (show 0 < p by linarith) hn hs ht hm f hf hd
  exact ⟨hi, relax hb⟩

end

end R35
