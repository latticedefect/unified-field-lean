import Vendor.Whole.Dec24.AlpogePortTargets.DirichletGRH
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied

/-!
# Three of OpenAI's comparator statements, proved in the tree's words

Tom, 2027-01-01: "keep mining". OpenAI's `openai/math` at `a2bbc6fd79ca`, `lean/ComparatorChallenges/`: each statement below is
copied word for word (only the namespace changes) and proved from theorems the tree already had. No new mathematics.

* **`EllipticCurveRiemannHypothesis.lean`** (`riemann_hypothesis`): for every elliptic curve over `ℚ`, `L(E, s)` continues to an entire
  function with a completion `Λ(s) = (√N/2π)^s Γ(s) L(s)`, a functional equation `Λ(2 − s) = ±Λ(s)`, and every zero of `Λ` on
  `Re s = 1`. From the tree's `RH.DensityFunctional.curveL_completion`, `curveL_eq_lSeries` and `completion_zero_re_eq_one` (OpenAI's
  `EllipticRank.arithmetic`, compiled in the ERH port).
* **`SiegelZeros.lean`** (`exists_absolute_real_zero_gap`, `dirichletRealZeroBound_proof`): no Landau–Siegel zero. From the tree's GRH in
  the strip, `RH.AlpogePortTargets.dirichletCriticalLine`: a real zero in `(0, 1)` is `½`, so `(1 − β) log q = ½ log q ≥ ½ log 3`.
* **`DirichletSevenEighths.lean`** (`LFunction_ne_zero_of_seven_eighths_lt_re`): no zero of any `L(s, χ)` in `Re s > 7/8`. The same
  GRH, with Mathlib's `LFunction_ne_zero_of_one_le_re` on `Re s ≥ 1`. (The `ζ` case, `QuasiRiemannHypothesis`, was already in the
  tree: `Vendor/Nov05/Wire.lean`.)

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open scoped Real

namespace RH.ChallengeJoins

/-- `((√N/2π : ℝ) : ℂ)^s = N^{s/2} (2π)^{−s}`. -/
theorem completion_factor (N : ℕ) (hN : 0 < N) (s : ℂ) :
    (((√(N : ℝ) / (2 * π) : ℝ) : ℂ)) ^ s = (N : ℂ) ^ (s / 2) * (2 * (π : ℂ)) ^ (-s) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hx : (0:ℝ) < √(N:ℝ) / (2 * π) := by positivity
  have e2 : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  have eN : (N : ℂ) = ((N : ℝ) : ℂ) := by push_cast; ring
  rw [e2, eN, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.cpow_def_of_ne_zero (by exact_mod_cast hN'.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast h2π.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hN'.le, ← Complex.ofReal_log h2π.le,
    Real.log_div (by positivity) h2π.ne', Real.log_sqrt hN'.le]
  congr 1
  push_cast
  ring

/-- **OpenAI's `EllipticCurveRiemannHypothesis`**, word for word (`OAI.NumberTheory.EllipticCurve.LSeries.riemann_hypothesis`). -/
theorem riemann_hypothesis (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      Differentiable ℂ Λ ∧
      (∀ s : ℂ, 0 < s.re →
        Λ s = ((√N / (2 * π) : ℝ) : ℂ) ^ s * Complex.Gamma s * L s) ∧
      (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s) ∧
      ∀ s : ℂ, Λ s = 0 → s.re = 1 := by
  obtain ⟨Λ, hΛ⟩ := RH.DensityFunctional.curveL_completion E
  obtain ⟨hL, hΛd, ⟨N, hN, hform⟩, hfe⟩ := hΛ
  refine ⟨N, RH.DensityFunctional.curveL E, Λ, hN, hL.1, fun s hs => RH.DensityFunctional.curveL_eq_lSeries E hs, hΛd,
    fun s hs => ?_, hfe, fun s h0 => RH.DensityFunctional.completion_zero_re_eq_one E ⟨hL, hΛd, ⟨N, hN, hform⟩, hfe⟩ h0⟩
  rw [hform s hs, completion_factor N hN s]

/-- **OpenAI's `SiegelZeros`**, first statement, word for word (`OAI.SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap`):
no Landau–Siegel zero. -/
theorem exists_absolute_real_zero_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) →
        ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          c ≤ (1 - β) * Real.log (q : ℝ) := by
  refine ⟨1 / 2 * Real.log 3, by positivity, fun q _ hq χ _ _ _ β h0 h1 hz => ?_⟩
  have hβ : β = 1 / 2 := by
    have := RH.AlpogePortTargets.dirichletCriticalLine q χ (β : ℂ) (by simpa using h0) (by simpa using h1) hz
    simpa using this
  subst hβ
  have : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  linarith

/-- **OpenAI's `SiegelZeros`**, second statement, word for word. -/
theorem dirichletRealZeroBound_proof :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) →
        ∀ β : ℝ,
          (0 < β ∧ β < 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
            c ≤ (1 - β) * Real.log (q : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_absolute_real_zero_gap
  exact ⟨c, hc, fun q _ hq χ hp h1 hr β ⟨a, b, z⟩ => h q hq χ hp h1 hr β a b z⟩

/-- **OpenAI's `DirichletSevenEighths`**, word for word (`OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`). -/
theorem LFunction_ne_zero_of_seven_eighths_lt_re
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    _root_.DirichletCharacter.LFunction χ s ≠ 0 := by
  intro h
  by_cases h1 : s.re < 1
  · have := RH.AlpogePortTargets.dirichletCriticalLine q χ s (by linarith) h1 h
    linarith
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (not_and_or.1 hpole) (not_lt.1 h1) h

end RH.ChallengeJoins

#print axioms RH.ChallengeJoins.riemann_hypothesis
#print axioms RH.ChallengeJoins.exists_absolute_real_zero_gap
#print axioms RH.ChallengeJoins.dirichletRealZeroBound_proof
#print axioms RH.ChallengeJoins.LFunction_ne_zero_of_seven_eighths_lt_re
