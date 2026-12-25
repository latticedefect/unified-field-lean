-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/VarphiNeg/GeOne/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Negativity of `varphi(it)` for `t ≥ 1` (Appendix A, Lemma `phinonpos`, first case).
-/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Defs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeries  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.QSeries`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Polynomials.Basic  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Polynomials.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.ExpBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.ExpBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.GeometricTailBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.GeometricTailBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.PolyOfCoeffsLemmas  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.PolyOfCoeffsLemmas`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.EisensteinBase  -- PORT: was `public import SpherePacking.ModularForms.EisensteinBase`
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Coefficient model for `varphi_num`

This file defines the rational coefficient functions used to model the `q`-series of
`varphi_num(it t)` in the `t ≥ 1` part of Appendix A.

We use the standard `q`-expansions
`E₂ = 1 - 24 * ∑ σ₁(n) q^n`, `E₄ = 1 + 240 * ∑ σ₃(n) q^n`, `E₆ = 1 - 504 * ∑ σ₅(n) q^n`
and take products using Cauchy convolution (antidiagonals).

## Main definitions
* `varphi_num`
* `coeffVarphiNum`
-/

open scoped BigOperators
open scoped ArithmeticFunction.sigma
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open SlashInvariantFormClass ModularFormClass

noncomputable section

namespace SpherePacking.Dim24

open AppendixA

namespace VarphiNegGeOne

/-- The numerator `varphi · Δ²` appearing in Appendix A (called `phinum` in `appendix.txt`). -/
  -- PORT: dropped `@[expose]`
def varphi_num (z : ℍ) : ℂ :=  -- PORT: dropped `public`
  (25 * (E₄ z) ^ 4 - 49 * (E₆ z) ^ 2 * (E₄ z))
      + 48 * (E₆ z) * (E₄ z) ^ 2 * (E₂ z)
      + ((-49) * (E₄ z) ^ 3 + 25 * (E₆ z) ^ 2) * (E₂ z) ^ 2

/-- The identity `varphi_num = varphi * Δ^2`, obtained by unfolding the definition of `varphi`. -/
lemma varphi_num_eq_varphi_mul_Delta_sq (z : ℍ) :  -- PORT: dropped `public`
    varphi_num z = varphi z * (Δ z) ^ 2 := by
  -- This is just unfolding the definition of `varphi`.
  have hΔ : (Δ z) ≠ 0 := Δ_ne_zero z
  simp [Dim24.varphi, varphi_num, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hΔ]

/-!
## Eisenstein coefficients

We package the coefficients of the standard `q`-expansions of `E₂`, `E₄`, and `E₆` as rational
sequences.
-/
/-- Coefficients for the `q`-series of `E₂` (`1 - 24 * ∑ σ₁(n) q^n`). -/
def coeffE2 : ℕ → ℚ := fun n => if n = 0 then 1 else (-24 : ℚ) * (σ 1 n)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficients for the `q`-series of `E₄` (`1 + 240 * ∑ σ₃(n) q^n`). -/
def coeffE4 : ℕ → ℚ := fun n => if n = 0 then 1 else (240 : ℚ) * (σ 3 n)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficients for the `q`-series of `E₆` (`1 - 504 * ∑ σ₅(n) q^n`). -/
def coeffE6 : ℕ → ℚ := fun n => if n = 0 then 1 else (-504 : ℚ) * (σ 5 n)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Cauchy convolution of coefficient sequences, encoding multiplication of `q`-series. -/
  -- PORT: dropped `@[expose]`
def conv (a b : ℕ → ℚ) (n : ℕ) : ℚ :=  -- PORT: dropped `public`
  ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2

/-- Coefficients for the `q`-series of `E₂^2`, computed via `conv`. -/
def coeffE2Sq : ℕ → ℚ := fun n => conv coeffE2 coeffE2 n  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficients for the `q`-series of `E₄^2`, computed via `conv`. -/
def coeffE4Sq : ℕ → ℚ := fun n => conv coeffE4 coeffE4 n  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficients for the `q`-series of `E₄^3`, computed via `conv`. -/
def coeffE4Cube : ℕ → ℚ := fun n => conv coeffE4Sq coeffE4 n  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficients for the `q`-series of `E₄^4`, computed via `conv`. -/
def coeffE4Fourth : ℕ → ℚ := fun n => conv coeffE4Sq coeffE4Sq n  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficients for the `q`-series of `E₆^2`, computed via `conv`. -/
def coeffE6Sq : ℕ → ℚ := fun n => conv coeffE6 coeffE6 n  -- PORT: dropped `@[expose]`, dropped `public`

/-- Helper linear combination of `E₄^3` and `E₆^2` coefficients used in `coeffVarphiNum`. -/
  -- PORT: dropped `@[expose]`
def coeffLin : ℕ → ℚ :=  -- PORT: dropped `public`
  fun m => -(49 * coeffE4Cube m) + (25 : ℚ) * coeffE6Sq m

/-- Rewrite `coeffLin` as a linear combination with coefficients `-49` and `25`. -/
lemma coeffLin_eq_lincomb :  -- PORT: dropped `public`
    coeffLin = fun m => (-49 : ℚ) * coeffE4Cube m + (25 : ℚ) * coeffE6Sq m := by
  funext m
  simp [coeffLin]

/-- Coefficient function for the `q`-series of `varphi_num`, assembled from Eisenstein data. -/
  -- PORT: dropped `@[expose]`
def coeffVarphiNum : ℕ → ℚ :=  -- PORT: dropped `public`
  fun n =>
    (25 : ℚ) * coeffE4Fourth n
      - (49 : ℚ) * (conv coeffE6Sq coeffE4 n)
      + (48 : ℚ) * (conv (conv coeffE6 coeffE4Sq) coeffE2 n)
      + (conv coeffLin coeffE2Sq n)


end SpherePacking.Dim24.VarphiNegGeOne
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
