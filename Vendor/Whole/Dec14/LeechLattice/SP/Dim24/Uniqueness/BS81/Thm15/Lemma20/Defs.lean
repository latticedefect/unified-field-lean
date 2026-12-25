-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma20/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LatticeL  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LatticeL`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Induction data for BS81 Lemma 20

This file defines the structure `ContainsDn C n`, which packages an embedded copy of the root
lattice `Dₙ` inside `L := span_ℤ (2 • C)`:
an orthonormal frame `e : Fin n → ℝ²⁴` together with the membership of the minimal vectors
`√2 (e i ± e j)` in the shell `latticeShell4 C`.

## Main definition
* `ContainsDn`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma20

noncomputable section

open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- An embedded copy of `Dₙ` inside `latticeL C`, given by an orthonormal frame `e₁,...,eₙ`
and the associated minimal vectors `√2 (±e_i ± e_j)` living in `latticeShell4 C`. -/
structure ContainsDn (C : Set ℝ²⁴) (n : ℕ) where  -- PORT: dropped `public`
  e : Fin n → ℝ²⁴
  ortho : Orthonormal ℝ e
  minVec_mem :
    ∀ (i j : Fin n), i ≠ j →
      (Real.sqrt 2 • (e i + e j)) ∈ latticeShell4 C ∧
      (Real.sqrt 2 • (e i - e j)) ∈ latticeShell4 C

/-- Negation preserves membership in the shell `latticeShell4 C`. -/
lemma latticeShell4_neg_mem {C : Set ℝ²⁴} {v : ℝ²⁴} (hv : v ∈ latticeShell4 C) :  -- PORT: dropped `public`
    -v ∈ latticeShell4 C :=
  ⟨(latticeL C).neg_mem hv.1, by simpa [norm_neg] using hv.2⟩

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma20

end SPPort  -- PORT: see the namespace line
