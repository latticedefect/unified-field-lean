-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechMembershipTypeII.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechMembershipDefs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechMembershipDefs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechConstructionA  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechConstructionA`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechConstructionAMain  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.LeechConstructionAMain`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Shell4 Isometry Leech Membership Type II

Leech lattice membership (BS81 Lemma 21), Pattern II: `((±2)^8, 0^16)`.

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

lemma pattern1_even (z : Fin 24 → ℤ) (hz : isPattern1 z) : ∀ k, Even (z k) :=
  fun k => even_of_isPattern1 hz k

/--
Leech lattice membership for Pattern II: an integer vector `z` with pattern `((±2)^8, 0^16)`
whose residue word lies in `leechParityCode` and whose coordinate sum is divisible by `8`
defines a Leech lattice vector `vecOfScaledStd z`.
-/
theorem mem_leechLattice_of_typeII  -- PORT: dropped `public`
    (z : Fin 24 → ℤ)
    (hz : isPattern1 z)
    (hw :
      Shell4IsometryLeechConstructionA.halfWord z ∈ Shell4IsometryLeechParityCode.leechParityCode)
    (hsum : (8 : ℤ) ∣ ∑ k : Fin 24, z k) :
  vecOfScaledStd z ∈ (LeechLattice : Set ℝ²⁴) := by
  have hzEven : ∀ k, Even (z k) := pattern1_even z hz
  simpa [vecOfScaledStd_eq_leechD24_vecOfScaledStd,
    Shell4IsometryLeechConstructionA.vecOfScaledStd] using
    (Shell4IsometryLeechConstructionA.mem_LeechLattice_vecOfScaledStd_of_even_of_halfWord_mem
      (z := z) hzEven hw hsum)

end Shell4IsometryLeechMembership

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

end SPPort  -- PORT: see the namespace line
