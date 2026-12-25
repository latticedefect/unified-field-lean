-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma17/Shell4.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LatticeLShell4  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LatticeLShell4`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LatticeL  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LatticeL`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma17.Bound  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma17.Bound`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.Package  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.Package`
import Mathlib.Data.Set.Card  -- PORT: was `public import Mathlib.Data.Set.Card`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# BS81 Lemma 17: the shell `L₄` equals `2 • C`

In the equality case, `L := span_ℤ (2 • C)` is an integral lattice and `L₄` denotes its norm-`4`
shell. BS81 Lemma 17 identifies this shell with the scaled code:
`latticeShell4 C = twoCodeVectors C = {2 • u | u ∈ C}`.

The proof is a subset + cardinality argument: `twoCodeVectors C ⊆ latticeShell4 C`, and both sets
have cardinality `196560`.

## Main statement
* `shell4_eq_twoCodeVectors`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma17

noncomputable section

open scoped RealInnerProductSpace Pointwise

open Set _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- BS81 Lemma 17: in the equality case, the norm-`4` shell is exactly `twoCodeVectors C`. -/
theorem shell4_eq_twoCodeVectors  -- PORT: dropped `public`
    (C : Set ℝ²⁴) (h : Uniqueness.BS81.Thm14.EqCase24Pkg C) :
    latticeShell4 C = twoCodeVectors C := by
  have hsubset : twoCodeVectors C ⊆ latticeShell4 C :=
    Uniqueness.BS81.twoCodeVectors_subset_latticeShell4_of_code C h.code
  have hncard_shell : Set.ncard (latticeShell4 C) ≤ 196560 :=
    ncard_latticeShell4_le_196560 (C := C) h
  have hncard_two : Set.ncard (twoCodeVectors C) = 196560 := by
    calc
      Set.ncard (twoCodeVectors C) = Set.ncard C :=
        Uniqueness.BS81.ncard_twoCodeVectors_eq C
      _ = 196560 := h.card_eq
  have hncard_shell_le_two : Set.ncard (latticeShell4 C) ≤ Set.ncard (twoCodeVectors C) := by
    simpa [hncard_two] using hncard_shell
  have htfin : (latticeShell4 C).Finite := by
    refine Set.Finite.of_finite_image (s := latticeShell4 C) (f := fun x : ℝ²⁴ => (1 / 2 : ℝ) • x)
      (by
        simpa [normalizeShell4] using (normalizeShell4_isSphericalCode (C := C) h).finite)
      (by
        intro x _ y _ hxy
        have hu : IsUnit (1 / 2 : ℝ) := by
          have hne : (1 / 2 : ℝ) ≠ 0 := by simp
          exact isUnit_iff_ne_zero.2 hne
        exact (IsUnit.smul_left_cancel (a := (1 / 2 : ℝ)) hu).1 hxy)
  have : twoCodeVectors C = latticeShell4 C :=
    Set.eq_of_subset_of_ncard_le hsubset hncard_shell_le_two htfin
  exact this.symm

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma17

end SPPort  -- PORT: see the namespace line
