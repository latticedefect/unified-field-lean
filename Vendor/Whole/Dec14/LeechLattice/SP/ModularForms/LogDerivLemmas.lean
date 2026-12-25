-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/LogDerivLemmas.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Nov02.SpherePackingMathinc.SpherePacking.ModularForms.TendsToLemmas  -- PORT: was `public import SpherePacking.ModularForms.TendsToLemmas`
import Mathlib.Algebra.Lie.OfAssociative  -- PORT: was `public import Mathlib.Algebra.Lie.OfAssociative`
import Mathlib.Algebra.Order.Ring.Star  -- PORT: was `public import Mathlib.Algebra.Order.Ring.Star`
import Mathlib.Analysis.Complex.LocallyUniformLimit  -- PORT: was `public import Mathlib.Analysis.Complex.LocallyUniformLimit`
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn  -- PORT: was `public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn`
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn`
import Mathlib.Topology.Separation.CompletelyRegular  -- PORT: was `public import Mathlib.Topology.Separation.CompletelyRegular`
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Lemmas about `logDeriv`

This file collects auxiliary lemmas about the logarithmic derivative `logDeriv`, including
formulas for `logDeriv` of exponential expressions and a basic summability statement.

## Main statements
* `logDeriv_one_sub_exp_comp`
* `logDeriv_q_expo_summable`
-/

open scoped Interval Real NNReal ENNReal Topology BigOperators Nat _root_.ENNReal  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open TopologicalSpace Set MeasureTheory intervalIntegral Metric Filter Function Complex _root_.Set _root_.Filter _root_.Function _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)


lemma logDeriv_one_sub_exp (r : ℂ) : logDeriv (fun z => 1 - r * cexp (z)) =
    fun z => -r * cexp z / (1 - r * cexp ( z)) := by
  ext z
  simp [logDeriv]

/-- A chain rule computation for `logDeriv` of `(fun z => 1 - r * cexp z) ∘ g`. -/
lemma logDeriv_one_sub_exp_comp (r : ℂ) (g : ℂ → ℂ) (hg : Differentiable ℂ g) :  -- PORT: dropped `public`
    logDeriv ((fun z => 1 - r * cexp (z)) ∘ g) =
    fun z => -r * ((deriv g) z) * cexp (g z) / (1 - r * cexp (g (z))) := by
  ext y
  rw [logDeriv_comp _ (hg y), logDeriv_one_sub_exp]
  · ring
  · fun_prop

/-- If `‖r‖ < 1`, then the series `∑ n, n * r^n / (1 - r^n)` is summable. -/
lemma logDeriv_q_expo_summable (r : ℂ) (hr : ‖r‖ < 1) : Summable fun n : ℕ =>  -- PORT: dropped `public`
    (n * r^n / (1 - r^n)) := by
  simpa [pow_one] using (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 1 (r := r) hr)

lemma func_div (a b c d : ℂ → ℂ) (x : ℂ) (hb : b x ≠ 0) (hd : d x ≠ 0) :
     (a / b) x = (c /d) x ↔ (a * d) x = (b * c) x := by
  simpa [Pi.div_apply, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using
    (div_eq_div_iff hb hd : a x / b x = c x / d x ↔ a x * d x = c x * b x)

lemma deriv_EqOn_congr {f g : ℂ → ℂ} (s : Set ℂ) (hfg : s.EqOn f g) (hs : IsOpen s) :
    s.EqOn (deriv f) ( deriv g) :=
  EqOn.deriv hfg hs

lemma logDeriv_eqOn_iff' (f g : ℂ → ℂ) (s : Set ℂ) (hf : DifferentiableOn ℂ f s)
    (hg : DifferentiableOn ℂ g s) (hs2 : IsOpen s) (hsc : Convex ℝ s)
    (hgn : ∀ x, x ∈ s → g x ≠ 0) (hfn : ∀ x, x ∈ s → f x ≠ 0) :
    EqOn (logDeriv f) (logDeriv g) s ↔ ∃ z : ℂ, z ≠ 0 ∧ EqOn f (z • g) s := by
  simpa using logDeriv_eqOn_iff hf hg hs2 hsc.isPreconnected hgn hfn

end SPPort  -- PORT: see the namespace line
