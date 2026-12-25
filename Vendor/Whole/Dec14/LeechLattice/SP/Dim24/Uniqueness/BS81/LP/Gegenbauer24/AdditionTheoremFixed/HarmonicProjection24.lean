-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/HarmonicProjection24.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Gegenbauer24.ZonalKernelPSD  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.ZonalKernelPSD`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Gegenbauer24.PSD.LaplacianR2PowLinPow  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.PSD.LaplacianR2PowLinPow`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Gegenbauer24.PSD.FischerDecompositionFixed  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.PSD.FischerDecompositionFixed`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Explicit harmonic projection in dimension 24

This file is the first algebraic step toward the addition-theorem bridge. We build an explicit
degree-`k` polynomial in the `x` variables that is congruent to `(⟪x,y⟫)^k / k!` modulo `r²`, and
use the Fischer decomposition
`Pk k = Harm k ⊕ range (mulR2Pk (k := k - 2))`
to identify it with the harmonic projection `Φ k y` defined in `ZonalKernelPSD.lean`.

No results from `AdditionTheorem/` are used.

## Main definitions
* `yPoint`, `t`, `r2`
* `aCoeff`, `harmApprox`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.AdditionTheoremFixed.Zonal
noncomputable section

open scoped RealInnerProductSpace

open Finset MvPolynomial _root_.Finset  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

open PSD PSD.Harmonic PSD.LinOps PSD.R2Laplacian

/-- View `y : ℝ²⁴` as a coordinate function `Fin 24 → ℝ`. -/
def yPoint (y : ℝ²⁴) : Fin 24 → ℝ := fun i => y i  -- PORT: dropped `@[expose]`, dropped `public`

/-- The linear polynomial representing `x ↦ ⟪x, y⟫` in the `x` variables. -/
def t (y : ℝ²⁴) : MvPolynomial (Fin 24) ℝ := LinOps.lin (yPoint y)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The quadratic polynomial `r² = ∑ i, X i ^ 2`. -/
def r2 : MvPolynomial (Fin 24) ℝ := (PSD.R2Laplacian.r2 : MvPolynomial (Fin 24) ℝ)  -- PORT: dropped `@[expose]`, dropped `public`

lemma t_eq (y : ℝ²⁴) :
    t y = (PSD.ZonalKernel.lin y) := rfl

/-!
### Coefficients for the harmonic correction

For fixed `k` we define coefficients `a k j` by the recursion that makes
`∑_{j≤k/2} a k j * r2^j * t^(k-2j)` harmonic (under the unit-sphere specialization `‖y‖=1`).

At this stage we only set up the recursion and the finite sum; the harmonicity proof is in the
next file.
-/

/-- The coefficient `A k j` in the Laplacian recursion for `r2^j * t^(k-2j)`. -/
def A (k j : ℕ) : ℕ :=  -- PORT: dropped `@[expose]`, dropped `public`
  2 * j * (2 * (k - 2 * j) + 2 * j + 22)

/-- The coefficient `B k j` in the Laplacian recursion for `r2^j * t^(k-2j)`. -/
def B (k j : ℕ) : ℕ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (k - 2 * j) * ((k - 2 * j) - 1)

/-- Recursive coefficients for the harmonic correction of `t^k / k!`. -/
def aCoeff (k : ℕ) : ℕ → ℝ  -- PORT: dropped `@[expose]`, dropped `public`
  | 0 => (Nat.factorial k : ℝ)⁻¹
  | j + 1 =>
      -- `a_{j+1} = - a_j * B(k,j) / A(k, j+1)` (unit-sphere specialization).
      - (aCoeff k j) * ((B k j : ℕ) : ℝ) / ((A k (j + 1) : ℕ) : ℝ)

/-- Base value of the recursion defining `aCoeff`. -/
lemma aCoeff_zero (k : ℕ) : aCoeff k 0 = (Nat.factorial k : ℝ)⁻¹ := rfl  -- PORT: dropped `public`

/-- Recursive step for `aCoeff`. -/
lemma aCoeff_succ (k j : ℕ) :  -- PORT: dropped `public`
    aCoeff k (j + 1) =
      - (aCoeff k j) * ((B k j : ℕ) : ℝ) / ((A k (j + 1) : ℕ) : ℝ) := rfl

/-- The explicit correction `∑ aCoeff k j • r2^j * t^(k-2j)` used to build a harmonic element. -/
def harmApprox (k : ℕ) (y : ℝ²⁴) : MvPolynomial (Fin 24) ℝ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (Finset.range (k / 2 + 1)).sum (fun j =>
    (aCoeff k j) • ((r2 ^ j) * (t y) ^ (k - 2 * j)))

end

end SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.AdditionTheoremFixed.Zonal

end SPPort  -- PORT: see the namespace line
