import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinWeights

set_option autoImplicit false

open MeasureTheory

namespace R35.SpinWeights

variable {w m : ℕ → ℝ} {c : ℝ} (W : SpinWeights w c)

include W in
/-- Finite Cauchy–Schwarz applied to every finite index set proves the full
series converges and gives an upper bound on the sum of all evaluation costs. -/
theorem evaluation (hn : ∀ k, 0 ≤ m k)
    (hs : Summable (fun k : ℕ => w k * m (k + 3))) :
    Summable (fun k : ℕ => ((k : ℝ) + 4) * Real.sqrt (m (k + 3))) ∧
    (∑' k : ℕ, ((k : ℝ) + 4) * Real.sqrt (m (k + 3))) ≤
      Real.sqrt (c * ∑' k : ℕ, w k * m (k + 3)) := by
  let d := fun k : ℕ => ((k : ℝ) + 4) * Real.sqrt (m (k + 3))
  let g := fun k : ℕ => w k * m (k + 3)
  have hg : ∀ k, 0 ≤ g k := fun k => mul_nonneg (W.nonneg k) (hn _)
  have he (k : ℕ) : d k ≤ Real.sqrt (W.b k) * Real.sqrt (g k) := by
    rw [← Real.sqrt_mul (W.b_nonneg k)]
    apply Real.le_sqrt_of_sq_le
    unfold d g
    rw [mul_pow, Real.sq_sqrt (hn _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (W.cost k) (hn _)
  have hu (u : Finset ℕ) : ∑ k ∈ u, d k ≤ Real.sqrt (c * ∑' k, g k) := by
    calc
      _ ≤ ∑ k ∈ u, Real.sqrt (W.b k) * Real.sqrt (g k) :=
        Finset.sum_le_sum fun k _ => he k
      _ ≤ Real.sqrt (∑ k ∈ u, W.b k) * Real.sqrt (∑ k ∈ u, g k) :=
        Real.sum_sqrt_mul_sqrt_le u W.b_nonneg hg
      _ ≤ Real.sqrt c * Real.sqrt (∑' k, g k) :=
        mul_le_mul (Real.sqrt_le_sqrt (sum_le_hasSum u (fun k _ => W.b_nonneg k) W.total))
          (Real.sqrt_le_sqrt (hs.sum_le_tsum u (fun k _ => hg k)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := (Real.sqrt_mul (W.total.nonneg W.b_nonneg) _).symm
  have sd : Summable d := summable_of_sum_le (fun _ => by unfold d; positivity) hu
  exact ⟨sd, sd.tsum_le_of_sum_le hu⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : ℝ} {tail : Ω → ℝ} [IsProbabilityMeasure μ]

include W in
/-- On a probability space the pointwise constant controls every positive
p-moment. Integrability is a conclusion, including at zero energy. -/
theorem bound (hp : 0 < p) (hn : ∀ k, 0 ≤ m k)
    (hs : Summable (fun k : ℕ => w k * m (k + 3)))
    (ht : ∀ᵐ ω ∂μ, 0 ≤ tail ω) (hm : AEStronglyMeasurable tail μ)
    (hd : ∀ᵐ ω ∂μ, tail ω ≤ ∑' k : ℕ, ((k : ℝ) + 4) * Real.sqrt (m (k + 3))) :
    Integrable (fun ω => tail ω ^ p) μ ∧
      moment μ p tail ^ 2 ≤ c * ∑' k : ℕ, w k * m (k + 3) := by
  let B := c * ∑' k : ℕ, w k * m (k + 3)
  have hB : 0 ≤ B :=
    mul_nonneg (W.total.nonneg W.b_nonneg) (tsum_nonneg fun k => mul_nonneg (W.nonneg k) (hn _))
  have hbd : ∀ᵐ ω ∂μ, tail ω ≤ Real.sqrt B :=
    hd.mono fun _ h => h.trans (W.evaluation hn hs).2
  obtain ⟨hi, hl⟩ := moment_mono (b := fun _ => Real.sqrt B) hp ht hm hbd (integrable_const _)
  have hmom : 0 ≤ moment μ p tail := Real.rpow_nonneg
    (integral_nonneg_of_ae (ht.mono fun _ h => Real.rpow_nonneg h _)) _
  rw [moment, moment, integral_const, probReal_univ, one_smul, one_div,
    Real.rpow_rpow_inv (Real.sqrt_nonneg B) hp.ne'] at hl
  refine ⟨hi, (Real.le_sqrt hmom hB).mp ?_⟩
  rwa [moment, one_div]

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

include W in
/-- Actual convergence is established before interpreting the vector sum.
This avoids using the convention for a divergent infinite sum. -/
theorem modes (hn : ∀ k, 0 ≤ m k)
    (hs : Summable (fun k : ℕ => w k * m (k + 3))) {u : ℕ → E}
    (hu : ∀ k : ℕ, ‖u k‖ ≤ ((k : ℝ) + 4) * Real.sqrt (m (k + 3))) :
    Summable (fun k => ‖u k‖) ∧ Summable u ∧
      ‖∑' k, u k‖ ≤ ∑' k : ℕ, ((k : ℝ) + 4) * Real.sqrt (m (k + 3)) := by
  have sd := (W.evaluation hn hs).1
  have su := Summable.of_nonneg_of_le (fun i => norm_nonneg (u i)) hu sd
  have hv := su.of_norm
  exact ⟨su, hv, hv.hasSum.norm_le_of_bounded sd.hasSum hu⟩

include W in
theorem of_modes (hp : 0 < p) (hn : ∀ k, 0 ≤ m k)
    (hs : Summable (fun k : ℕ => w k * m (k + 3)))
    (ht : ∀ᵐ ω ∂μ, 0 ≤ tail ω) (hm : AEStronglyMeasurable tail μ) (f : ℕ → Ω → E)
    (hf : ∀ᵐ ω ∂μ, ∀ k : ℕ, ‖f k ω‖ ≤ ((k : ℝ) + 4) * Real.sqrt (m (k + 3)))
    (hd : ∀ᵐ ω ∂μ, tail ω ≤ ‖∑' k : ℕ, f k ω‖) :
    Integrable (fun ω => tail ω ^ p) μ ∧
      moment μ p tail ^ 2 ≤ c * ∑' k : ℕ, w k * m (k + 3) := by
  apply W.bound hp hn hs ht hm
  filter_upwards [hf, hd] with ω hω h
  exact h.trans (W.modes hn hs (u := fun k => f k ω) hω).2.2

end R35.SpinWeights
