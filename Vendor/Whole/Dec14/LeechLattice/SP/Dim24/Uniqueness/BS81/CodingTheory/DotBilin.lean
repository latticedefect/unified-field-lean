-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/DotBilin.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.Orthogonality  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.Orthogonality`
import Mathlib.Algebra.Module.Pi  -- PORT: was `public import Mathlib.Algebra.Module.Pi`
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal  -- PORT: was `public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Dot product as a bilinear form over `ZMod 2`

We package the dot product on binary words into a bundled `LinearMap.BilinForm`, and record
basic properties such as symmetry and nondegeneracy.

## Main definitions
* `DotBilin.dotBilinForm`

## Main statements
* `DotBilin.dotBilinForm_isSymm`
* `DotBilin.dotBilinForm_nondegenerate`
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory
noncomputable section

open scoped BigOperators

namespace DotBilin

/-- The dot product on binary words is symmetric. -/
lemma dot_comm {n : ℕ} (x y : BinWord n) : dot x y = dot y x := by  -- PORT: dropped `public`
  simp [dot, mul_comm]

/-- Scalar multiplication in the right argument factors out of the dot product. -/
lemma dot_smul_right {n : ℕ} (a : ZMod 2) (x y : BinWord n) :  -- PORT: dropped `public`
    dot x (a • y) = a * dot x y := by
  simp [dot, Pi.smul_apply, Finset.mul_sum, mul_left_comm]

/-- Scalar multiplication in the left argument factors out of the dot product. -/
lemma dot_smul_left {n : ℕ} (a : ZMod 2) (x y : BinWord n) :  -- PORT: dropped `public`
    dot (a • x) y = a * dot x y := by
  simpa [dot_comm] using (dot_smul_right (n := n) a y x)

/-- The dot product bundled as a `LinearMap.BilinForm` over `ZMod 2`. -/
def dotBilinForm (n : ℕ) : LinearMap.BilinForm (ZMod 2) (BinWord n) :=  -- PORT: dropped `@[expose]`, dropped `public`
  LinearMap.mk₂ (R := ZMod 2) (fun x y => dot (n := n) x y)
    (by
      intro x₁ x₂ y
      simpa using (dot_add_left (n := n) x₁ x₂ y))
    (by
      intro a x y
      -- `LinearMap.mk₂` expects a `•`-statement; `ZMod 2` acts on itself by multiplication.
      simpa using (dot_smul_left (n := n) a x y))
    (by
      intro x y₁ y₂
      simpa using (dot_add_right (n := n) x y₁ y₂))
    (by
      intro a x y
      simpa using (dot_smul_right (n := n) a x y))

/-- Evaluation lemma for `dotBilinForm`. -/
@[simp] lemma dotBilinForm_apply {n : ℕ} (x y : BinWord n) :  -- PORT: dropped `public`
    dotBilinForm (n := n) x y = dot x y := rfl

/-- The bundled dot product bilinear form is symmetric. -/
lemma dotBilinForm_isSymm (n : ℕ) : (dotBilinForm (n := n)).IsSymm :=  -- PORT: dropped `public`
  ⟨by intro x y; simp [dot_comm]⟩

lemma dot_single_right {n : ℕ} (x : BinWord n) (i : Fin n) :
    dot x (Pi.single i (1 : ZMod 2)) = x i := by
  dsimp [dot, Pi.single]
  -- A single nonzero term at `i`.
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The dot product bilinear form is nondegenerate. -/
lemma dotBilinForm_nondegenerate (n : ℕ) : (dotBilinForm (n := n)).Nondegenerate := by  -- PORT: dropped `public`
  dsimp
    [LinearMap.BilinForm.Nondegenerate, LinearMap.Nondegenerate,
      LinearMap.SeparatingLeft, LinearMap.SeparatingRight]
  have hL : (dotBilinForm (n := n)).SeparatingLeft := by
    intro x hx; ext i; simpa [dot_single_right] using hx (Pi.single i (1 : ZMod 2))
  refine ⟨hL, fun y hy => hL y (fun x => by simpa [dot_comm] using hy x)⟩

end DotBilin
end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
