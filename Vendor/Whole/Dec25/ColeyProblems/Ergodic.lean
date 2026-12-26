import Vendor.Whole.Dec25.ColeyProblems.Statements
import Vendor.Whole.Dec25.ColeyProblems.Gravity
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic
import Mathlib.Probability.CentralLimitTheorem

/-!
# H6(i) with its limit theorems, and BS3 on the Mixmaster billiard

* **H6(i)**, Hilbert's "axiomatic treatment of probability with limit theorems for the foundation of statistical physics"
  (`H6iFull`): the strong law of large numbers (`h6i`, Etemadi's, Mathlib), the central limit theorem
  (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`, Mathlib) and Birkhoff's pointwise ergodic theorem for every ergodic
  map of a probability space (`RH.GravityLaw.GaussErgodic.birkhoff_ae`, proved in the tree; Mathlib at the pin has only the mean
  ergodic theorem). **`h6i_full`** proves the three.
* **BS3 on the Mixmaster class**: Simon asks for "a comprehensive theory of the long time behavior of dynamical systems". For the
  dynamical system of the vacuum Bianchi IX singularity the tree has it: the past attractor lies in the Mixmaster attractor
  (`ringstrom`); the cosmological billiard, the limit of the rescaled solutions, is a flow that is ergodic for Liouville measure of
  mass `π²/3`, with its return map conjugate to the two-sided BKL map (`billiard_ergodic`); the Gauss map that runs the Kasner epochs
  is ergodic and mixes exponentially at the rate `(5/6)ⁿ` for Lipschitz observables (`gauss_ergodic`, `gauss_decay`); and the eras
  have Gauss–Kuzmin statistics almost everywhere (`era_frequency`). **`bs3_mixmaster`** puts them in one statement.

What is not here: that the epochs of one generic Bianchi IX solution follow the BKL map (the billiard is the limit of sequences of
solutions, `RH.GravityLaw.BianchiNine.realise`), turbulence, and Hilbert's part (ii) (from particles to the continuum).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open MeasureTheory ProbabilityTheory Filter Topology

/-- The central limit theorem, for real random variables. -/
def CLT : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ),
    HasLaw Y (gaussianReal 0 Var[X 0; P].toNNReal) P' → MemLp (X 0) 2 P → iIndepFun X P →
    (∀ i, IdentDistrib (X i) (X 0) P P) →
    TendstoInDistribution (fun (n : ℕ) ω => (√n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0])) atTop Y
      (fun _ => P) P'

/-- Birkhoff's pointwise ergodic theorem. -/
def Birkhoff : Prop :=
  ∀ (α : Type) (_ : MeasurableSpace α) (μ : Measure α), IsProbabilityMeasure μ → ∀ T : α → α, Ergodic T μ →
    ∀ f : α → ℝ, Measurable f → Integrable f μ →
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (1 / n : ℝ) * ∑ k ∈ Finset.range n, f (T^[k] x)) atTop (𝓝 (∫ y, f y ∂μ))

/-- **H6(i) with its limit theorems**: the strong law, the central limit theorem and Birkhoff's ergodic theorem. -/
def H6iFull : Prop := H6i ∧ CLT ∧ Birkhoff

theorem h6i_full : H6iFull := by
  refine ⟨h6i, ?_, ?_⟩
  · intro Ω Ω' _ _ P P' _ _ X Y hY hX hind hid
    exact tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hind hid
  · intro α _ μ hμ T hT f hf hi
    exact RH.GravityLaw.GaussErgodic.birkhoff_ae hT hf hi

open RH.GravityLaw.GaussErgodic RH.BilliardBound in
/-- **The long-time behaviour of the Mixmaster system** (BS3 on the vacuum Bianchi IX class): the attractor inclusion, ergodicity
of the cosmological billiard and of the BKL map, exponential mixing of the Gauss map, and the Gauss–Kuzmin law of the eras. -/
theorem bs3_mixmaster :
    pastAttractor ⊆ mixmasterAttractor ∧
    IsErgodicFlow billiardFlow liouville ∧ liouville Set.univ = ENNReal.ofReal (Real.pi ^ 2 / 3) ∧
    Ergodic bklTwo (pm.restrict epDom) ∧ Ergodic gaussMap gaussMeasure ∧
    (∀ {L : ℝ} {f g : ℝ → ℝ}, Lip L f → Integrable g gaussMeasure → ∀ n : ℕ,
      |∫ x, f x * g (gaussMap^[n] x) ∂gaussMeasure - (∫ x, f x ∂gaussMeasure) * ∫ x, g x ∂gaussMeasure| ≤
        (5 / 6) ^ n * L * ∫ x, |g x| ∂gaussMeasure) ∧
    (∀ᵐ u : ℝ, 1 < u → ∀ k : ℕ, 1 ≤ k → Tendsto
      (fun n : ℕ => (((Finset.range n).filter fun j => epochs (era^[j] u) = k).card : ℝ) / n) atTop
        (𝓝 (Real.logb 2 (1 + 1 / ((k : ℝ) * (k + 2)))))) :=
  ⟨ringstrom, billiard_ergodic.2.1, billiard_ergodic.2.2.1, billiard_ergodic.2.2.2.2.2, gauss_ergodic,
    fun h hg n => gauss_decay h hg n, era_frequency⟩

end RH.ColeyProblems
