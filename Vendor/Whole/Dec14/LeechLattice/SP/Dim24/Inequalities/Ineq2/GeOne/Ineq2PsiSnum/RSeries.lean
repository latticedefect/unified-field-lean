-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Ineq2/GeOne/Ineq2PsiSnum/RSeries.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.RBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.RBounds`
import Mathlib.Algebra.BigOperators.Group.Finset.Basic  -- PORT: was `public import Mathlib.Algebra.BigOperators.Group.Finset.Basic`
import Mathlib.Data.Complex.Basic  -- PORT: was `public import Mathlib.Data.Complex.Basic`
import Mathlib.Data.Finset.NatAntidiagonal  -- PORT: was `public import Mathlib.Data.Finset.NatAntidiagonal`
import Mathlib.Topology.Algebra.InfiniteSum.Basic  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Basic`
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Ring

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# `r`-series infrastructure for the `ψS_num` truncation

We view (the relevant specializations of) theta expressions on the imaginary axis as absolutely
convergent power series in `r(t) = exp(-πt)`.

## Main definitions
* `rseries`
* `convZ`

## Main statements
* `rseries_mul_cast`
-/

noncomputable section

namespace SpherePacking.Dim24


namespace Ineq2PsiSnum

open scoped BigOperators

/-- The `r`-series `∑ a_n * r(t)^n` evaluated in `ℂ`. -/
def rseries (a : ℕ → ℤ) (t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∑' n : ℕ, (a n : ℂ) * ((AppendixA.r t : ℂ) ^ n)

/-- Convolution of integer coefficient functions (Cauchy product coefficients). -/
def convZ (a b : ℕ → ℤ) (n : ℕ) : ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2

/--
Cauchy product for `rseries`: multiplication corresponds to convolution of coefficients, assuming
absolute summability of both series.
-/
lemma rseries_mul_cast (t : ℝ) (a b : ℕ → ℤ)  -- PORT: dropped `public`
    (ha : Summable (fun n : ℕ => ‖((a n : ℂ) * ((AppendixA.r t : ℂ) ^ n))‖))
    (hb : Summable (fun n : ℕ => ‖((b n : ℂ) * ((AppendixA.r t : ℂ) ^ n))‖)) :
    (rseries a t) * (rseries b t) = rseries (convZ a b) t := by
  let f : ℕ → ℂ := fun n => (a n : ℂ) * ((AppendixA.r t : ℂ) ^ n)
  let g : ℕ → ℂ := fun n => (b n : ℂ) * ((AppendixA.r t : ℂ) ^ n)
  have hf : Summable (fun n : ℕ => ‖f n‖) := by simpa [f] using ha
  have hg : Summable (fun n : ℕ => ‖g n‖) := by simpa [g] using hb
  have hprod :
      (∑' n : ℕ, f n) * (∑' n : ℕ, g n) =
        ∑' m : ℕ, ∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2 := by
    simpa using (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg)
  have hanti (m : ℕ) :
      (∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2) =
        (convZ a b m : ℂ) * ((AppendixA.r t : ℂ) ^ m) := by
    have hmul (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal m) :
        f p.1 * g p.2 = ((a p.1 : ℂ) * (b p.2 : ℂ)) * ((AppendixA.r t : ℂ) ^ m) := by
      have hm : p.1 + p.2 = m := by
        simpa [Finset.mem_antidiagonal] using hp
      grind only
    calc
      (∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2)
          = ∑ p ∈ Finset.antidiagonal m, ((a p.1 : ℂ) * (b p.2 : ℂ)) *
              ((AppendixA.r t : ℂ) ^ m) := by
              exact Finset.sum_congr rfl hmul
        _ =
            (∑ p ∈ Finset.antidiagonal m, (a p.1 : ℂ) * (b p.2 : ℂ)) *
              ((AppendixA.r t : ℂ) ^ m) := by
                simp [Finset.sum_mul, mul_assoc]
        _ = (convZ a b m : ℂ) * ((AppendixA.r t : ℂ) ^ m) := by
              simp [convZ]
  have hanti' :
      (fun m : ℕ => ∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2) =
        fun m : ℕ => (convZ a b m : ℂ) * ((AppendixA.r t : ℂ) ^ m) := by
      funext m
      simp [hanti m]
  have hf_tsum : (∑' n : ℕ, f n) = rseries a t := by
    simp [rseries, f]
  have hg_tsum : (∑' n : ℕ, g n) = rseries b t := by
    simp [rseries, g]
  have hconv_tsum :
      (∑' m : ℕ, (convZ a b m : ℂ) * ((AppendixA.r t : ℂ) ^ m)) =
        rseries (convZ a b) t := by
    simp [rseries]
  simpa [hf_tsum, hg_tsum, hconv_tsum, hanti'] using hprod

end SpherePacking.Dim24.Ineq2PsiSnum
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
