-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/Basic.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Defs  -- PORT: was `public import SpherePacking.Dim24.LeechLattice.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LatticeL  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LatticeL`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.Package  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.Package`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma20.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma20.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.AuxLemmas  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.Aux`  -- PORT: file renamed (`Aux` is a reserved module name at Lean 4.33)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.GaugeFix  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.GaugeFix`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# A shell isometry from Golay parameters

Once the extracted code is identified with the extended binary Golay code, the coordinate patterns
in `Shell4Constraints.lean` match the standard description of the Leech lattice minimal vectors.
This yields a linear isometry sending `latticeShell4 C` onto the Leech norm-`4` shell.

## Main statement
* `exists_linearIsometry_shell4_to_leech`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

noncomputable section

open scoped RealInnerProductSpace

open Uniqueness.BS81
open Uniqueness.BS81.CodingTheory
open Uniqueness.BS81.Thm15.Lemma21

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

section Shell4Isometry

/-- In the equality case, there is a linear isometry carrying `latticeShell4 C` onto the Leech
norm-`4` shell. -/
theorem exists_linearIsometry_shell4_to_leech  -- PORT: dropped `public`
    (C : Set ℝ²⁴) (hEq : Uniqueness.BS81.Thm14.EqCase24Pkg C)
    (hDn : Uniqueness.BS81.Thm15.Lemma20.ContainsDn C 24) :
    ∃ e : ℝ²⁴ ≃ₗᵢ[ℝ] ℝ²⁴,
      e '' (latticeShell4 C) = {x : ℝ²⁴ | x ∈ (LeechLattice : Set ℝ²⁴) ∧ ‖x‖ ^ 2 = (4 : ℝ)} := by
  -- Step 1: the extracted code is an extended binary Golay code.
  have hGolay :
      Uniqueness.BS81.CodingTheory.IsExtendedBinaryGolayCode
        (CodeFromLattice.codeFromLattice (C := C) hDn) :=
    isExtendedBinaryGolayCode_codeFromLattice (C := C) hEq hDn
  -- Step 2: choose the code equivalence `σ` together with a sign-gauge of the `D₂₄` frame and a
  -- compatible odd basepoint (BS81 choice-of-basis step).
  rcases
      Shell4IsometryGaugeFix.exists_perm24_equiv_leechParityCode_and_basepoint
        (Cset := C) (hEq := hEq) (hDn := hDn) with
    ⟨σ, s, h⟩
  let hDn' :
      Uniqueness.BS81.Thm15.Lemma20.ContainsDn C 24 :=
    Uniqueness.BS81.Thm15.Lemma21.IsometrySteps.Shell4IsometryDnFrameGauge.signFlip hDn s
  rcases (by simpa [hDn'] using h) with ⟨hσ, base⟩
  -- Step 3: translate the code equivalence into an ambient linear isometry on shell-4 vectors.
  rcases Shell4IsometryAux.exists_linearIsometry_shell4_to_leech_of_code_equiv
      (Cset := C) (hEq := hEq) (hDn := hDn') (σ := σ) (hσ := hσ) (base := base) with ⟨e, he⟩
  refine ⟨e, ?_⟩
  simpa [Shell4IsometryAux.leechShell4] using he

end Shell4Isometry

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

end SPPort  -- PORT: see the namespace line
