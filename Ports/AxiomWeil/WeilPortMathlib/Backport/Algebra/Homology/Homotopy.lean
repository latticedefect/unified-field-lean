-- PORT: declarations of Mathlib 16edf57 `Mathlib.Algebra.Homology.Homotopy` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Algebra.Homology.Homotopy
public import WeilPortMathlib.Reducible.Algebra.Homology.Additive  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.HomologicalComplex  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Elements  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.GradedObject  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Preserves.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
-- PORT-NAMES: ChainComplex.nullHomotopicMap_f_zero_assoc

@[expose] public section

universe v u

noncomputable section

open CategoryTheory Category Limits HomologicalComplex

variable {ι : Type*}
variable {V : Type u} [Category.{v} V] [Preadditive V]
variable {c : ComplexShape ι} {C D E : HomologicalComplex V c}
variable {f g : C ⟶ D}

namespace Homotopy

-- PORT: 16edf57 (copied)
@[simp]
lemma nullHomotopicMap_add (h₁ h₂ : ∀ i j, C.X i ⟶ D.X j) :
    nullHomotopicMap (h₁ + h₂) = nullHomotopicMap h₁ + nullHomotopicMap h₂ := by
  ext
  simp [nullHomotopicMap]
  abel

-- PORT: 16edf57 (copied)
@[simp]
lemma nullHomotopicMap_neg (h₁ : ∀ i j, C.X i ⟶ D.X j) :
    nullHomotopicMap (-h₁) = -nullHomotopicMap h₁ := by
  ext
  simp [nullHomotopicMap]
  abel

-- PORT: 16edf57 (copied)
@[simp]
lemma nullHomotopicMap_sub (h₁ h₂ : ∀ i j, C.X i ⟶ D.X j) :
    nullHomotopicMap (h₁ - h₂) = nullHomotopicMap h₁ - nullHomotopicMap h₂ := by
  ext
  simp [nullHomotopicMap]
  abel

-- PORT: 16edf57 (copied)
lemma sub_eq_nullHomotopicMap (h : Homotopy f g) :
    f - g = nullHomotopicMap h.hom := by
  ext
  simp [nullHomotopicMap, HomologicalComplex.sub_f_apply, h.comm]

-- PORT: 16edf57 (copied)
lemma eq_add_nullHomotopicMap (h : Homotopy f g) :
    f = g + nullHomotopicMap h.hom := by
  simp [← h.sub_eq_nullHomotopicMap]

-- PORT: 16edf57 (copied)
lemma eq_sub_nullHomotopicMap (h : Homotopy f g) :
    g = f - nullHomotopicMap h.hom := by
  simp [← h.sub_eq_nullHomotopicMap]

end Homotopy

namespace ChainComplex

variable {K L : ChainComplex V ℕ} (h : ∀ i j, K.X i ⟶ L.X j)

-- PORT: 16edf57 (copied)
@[reassoc]
lemma nullHomotopicMap_f_zero :
    (Homotopy.nullHomotopicMap h).f 0 = h 0 1 ≫ L.d 1 0 :=
  Homotopy.nullHomotopicMap_f_of_not_rel_left (by simp) (by simp) _

-- PORT: 16edf57 (copied)
lemma nullHomotopicMap_f_succ (n : ℕ) :
    (Homotopy.nullHomotopicMap h).f (n + 1) =
        K.d (n + 1) n ≫ h n (n + 1) + h (n + 1) (n + 2) ≫ L.d (n + 2) (n + 1) :=
  Homotopy.nullHomotopicMap_f (by simp) (by simp) _

end ChainComplex

end
