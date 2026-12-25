-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechMembershipDefs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Defs  -- PORT: was `public import SpherePacking.Dim24.LeechLattice.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Patterns  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Patterns`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.GolayConcrete  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayConcrete`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechD24  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechD24`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechParityCode  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechParityCode`
import Mathlib.Analysis.InnerProductSpace.PiL2  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.PiL2`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Leech lattice membership: shared definitions

This file contains the common definitions and lemmas used by the three shell-4 pattern-membership
proofs (Types I/II/III) in the proof of BS81 Lemma 21.

## Main definitions
* `Shell4IsometryLeechMembership.vecOfScaledStd`

## Main statements
* `Shell4IsometryLeechMembership.scaledCoord_std_vecOfScaledStd`

## References
* Bannai-Sloane (1981), Section 4 and Lemma 21.
* Design notes: `paper/Notes/CodingTheory/leech_minimal_vectors_from_golay.tex`.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

noncomputable section

open scoped RealInnerProductSpace BigOperators

open Uniqueness.BS81
open Uniqueness.BS81.CodingTheory
open Uniqueness.BS81.Thm15.Lemma21

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace Shell4IsometryLeechMembership

open Set _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-!
### Helper: the vector with prescribed scaled coordinates in the standard basis
-/

/--
The vector of `ℝ²⁴` whose scaled coordinates in the standard basis are the integers `z`.

This is a local re-export of `Shell4IsometryLeechD24.vecOfScaledStd`.
-/
def vecOfScaledStd (z : Fin 24 → ℤ) : ℝ²⁴ :=  -- PORT: dropped `@[expose]`, dropped `public`
  Shell4IsometryLeechD24.vecOfScaledStd z

/-- Unfolding lemma for `Shell4IsometryLeechMembership.vecOfScaledStd`. -/
lemma vecOfScaledStd_eq_leechD24_vecOfScaledStd (z : Fin 24 → ℤ) :  -- PORT: dropped `public`
    vecOfScaledStd z = Shell4IsometryLeechD24.vecOfScaledStd z := by
  rfl

/-- Additivity of `vecOfScaledStd`. -/
lemma vecOfScaledStd_add (z₁ z₂ : Fin 24 → ℤ) :  -- PORT: dropped `public`
    vecOfScaledStd (z₁ + z₂) = vecOfScaledStd z₁ + vecOfScaledStd z₂ := by
  ext k
  simp [vecOfScaledStd, Shell4IsometryLeechD24.vecOfScaledStd, Shell4IsometryLeechD24.vecOfInt,
    Pi.add_apply, mul_add]

/-- The scaled vector associated to generator row `i` is `leechGeneratorRows i`. -/
lemma vecOfScaledStd_leechGeneratorRows (i : Fin 24) :  -- PORT: dropped `public`
    vecOfScaledStd (fun k : Fin 24 => leechGeneratorMatrixInt i k) = leechGeneratorRows i := by
  simp [vecOfScaledStd, Shell4IsometryLeechD24.vecOfScaledStd, Shell4IsometryLeechD24.vecOfInt,
    leechGeneratorRows, leechGeneratorRowsUnscaled]

/--
The `scaledCoord` of `vecOfScaledStd z` in the standard basis recovers the integer coordinate `z`.
-/
theorem scaledCoord_std_vecOfScaledStd (z : Fin 24 → ℤ) (i : Fin 24) :  -- PORT: dropped `public`
    scaledCoord (fun j : Fin 24 => EuclideanSpace.single j 1) i (vecOfScaledStd z) =
      (z i : ℝ) := by
  have hs8 : (Real.sqrt 8 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < 8 := by norm_num
    exact Real.sqrt_ne_zero'.2 this
  have hinner :
      (⟪(EuclideanSpace.basisFun (Fin 24) ℝ) i,
          WithLp.toLp 2 (fun j : Fin 24 => (z j : ℝ))⟫ : ℝ) = (z i : ℝ) := by
    simpa using
      (EuclideanSpace.basisFun_inner (ι := Fin 24) (𝕜 := ℝ)
        (x := WithLp.toLp 2 (fun j : Fin 24 => (z j : ℝ))) i)
  have hinner' :
      (⟪EuclideanSpace.single i 1,
          WithLp.toLp 2 (fun j : Fin 24 => (z j : ℝ))⟫ : ℝ) = (z i : ℝ) := by
    simpa using hinner
  -- Unfold `vecOfScaledStd` and cancel the scale factors `√8` and `1/√8`.
  simp [scaledCoord, coord, vecOfScaledStd, Shell4IsometryLeechD24.vecOfScaledStd,
    Shell4IsometryLeechD24.vecOfInt, real_inner_smul_right, hs8, hinner']

end Shell4IsometryLeechMembership

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

end SPPort  -- PORT: see the namespace line
