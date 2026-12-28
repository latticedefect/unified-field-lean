-- PORT: declarations of Mathlib 16edf57 `Mathlib.CategoryTheory.Triangulated.SpectralObject` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.CategoryTheory.Triangulated.SpectralObject
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor  -- PORT: imported by 16edf57's file
public import Mathlib.Algebra.Homology.SpectralObject.Basic  -- PORT: imported by 16edf57's file
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Bicategory.Functor.Pseudofunctor  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Quiv  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ComposableArrows.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ComposableArrows.One  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ComposableArrows.Two  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Elements  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.GradedObject  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Preserves.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Triangulated.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Triangulated.SpectralObject  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility
-- PORT-NAMES: CategoryTheory.Triangulated.SpectralObject.δ_naturality_assoc mapHomologicalFunctor mapHomologicalFunctorFunctor mapTriangle triangleMap
-- PORT: `X.mapHomologicalFunctor F` and the others are used in dot notation; the bare names are listed so that
-- files using the dot notation get this import.

@[expose] public section

namespace CategoryTheory

open Limits Pretriangulated ComposableArrows

variable {C ι : Type*} [Category* C] [Category* ι] [HasZeroObject C]
  [HasShift C ℤ] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Triangulated

namespace SpectralObject

variable (X : SpectralObject C ι)

section

variable {i j k : ι} (f : i ⟶ j) (g : j ⟶ k)

-- PORT: 16edf57 (copied)
@[reassoc]
lemma δ_naturality {i' j' k' : ι} (f' : i' ⟶ j') (g' : j' ⟶ k')
    (α : mk₁ f ⟶ mk₁ f') (β : mk₁ g ⟶ mk₁ g') (hαβ : α.app 1 = β.app 0) :
    X.ω₁.map β ≫ X.δ f' g' = X.δ f g ≫ (X.ω₁.map α)⟦(1 : ℤ)⟧' := by
  let φ : mk₂ f g ⟶ mk₂ f' g' := homMk₂ (α.app 0) (α.app 1) (β.app 1) (naturality' α 0 1)
    -- PORT: 16edf57 has `by simp [Precomp.map, hαβ, dsimp% naturality' β 0 1]`; at our pin the
    -- `dsimp%` form of the naturality square is not used by `simp`; the remaining goal is that square.
    (by simp [Precomp.map, hαβ]; exact naturality' β 0 1)
  have h := X.δ'.naturality φ
  dsimp at h
  simp only [φ, hαβ] at h
  -- PORT: 16edf57 closes the two remaining goals by `cat_disch`, which loops at our pin
  convert! h <;> exact ComposableArrows.hom_ext₁ (by simp [hαβ]) (by simp [hαβ])

section

variable {f g} {i' j' k' : ι} {f' : i' ⟶ j'} {g' : j' ⟶ k'}

-- PORT: 16edf57 (copied)
/-- Given a spectral object `X` indexed by `ι` in a triangulated category,
this is the morphisms of distinguished triangles `X.triangle f g ⟶ X.triangle f' g'`
induced by a morphism `mk₂ f g ⟶ mk₂ f' g'` in `ComposableArrows ι 2`. -/
@[simps]
noncomputable def mapTriangle (φ : mk₂ f g ⟶ mk₂ f' g') :
    X.triangle f g ⟶ X.triangle f' g' where
  hom₁ := X.ω₁.map ((functorArrows ι 0 1 2).map φ)
  hom₂ := X.ω₁.map ((functorArrows ι 0 2 2).map φ)
  hom₃ := X.ω₁.map ((functorArrows ι 1 2 2).map φ)
  comm₁ := by
    simp only [triangle_mor₁]  -- PORT: 16edf57 has `dsimp`, which makes no progress at our pin
    simp only [← X.ω₁.map_comp]
    congr 1
    ext
    · simp
    · exact naturality' φ 1 2
  comm₂ := by
    simp only [triangle_mor₂]  -- PORT: 16edf57 has `dsimp`, which makes no progress at our pin
    simp only [← X.ω₁.map_comp]
    congr 1
    ext
    · exact naturality' φ 0 1
    · simp
  comm₃ := (X.δ_naturality _ _ _ _ _ _ rfl).symm

end

end

variable {X} in
-- PORT: 16edf57 (copied)
/-- If `φ : X ⟶ Y` is a morphism of spectral objects indexed by `ι`
in a triangulated category, this is the induced morphism of distinguished
triangles `X.triangle f g ⟶ Y.triangle f g` associated to two composable
morphisms `f` and `g` in `ι`. -/
@[simps]
def triangleMap {Y : SpectralObject C ι} (φ : X ⟶ Y)
    {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) :
    X.triangle f g ⟶ Y.triangle f g where
  hom₁ := φ.hom.app _
  hom₂ := φ.hom.app _
  hom₃ := φ.hom.app _

section

variable {A : Type*} [Category* A] [Abelian A]

-- PORT: 16edf57 (copied)
/-- If `X` is a spectral object indexed by `ι` in a triangulated category `C`, and
`F : C ⥤ A` is a homological functor, this is the spectral object in the
abelian category `A` that is obtained by applying `F` to `X`. -/
@[implicit_reducible, simps H]
noncomputable def mapHomologicalFunctor (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ] :
    Abelian.SpectralObject A ι where
  H n := X.ω₁ ⋙ F.shift n
  δ' n₀ n₁ h :=
    { app D := F.homologySequenceδ (X.triangle (D.map' 0 1) (D.map' 1 2)) n₀ n₁ h
      naturality D₁ D₂ φ := by
        obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D₁
        obtain ⟨_, _, _, f', g', rfl⟩ := mk₂_surjective D₂
        -- PORT: at our pin the triangles of `homologySequenceδ_naturality` are explicit arguments
        exact F.homologySequenceδ_naturality _ _ (X.mapTriangle φ) n₀ n₁ h }
  exact₁' n₀ n₁ h D := by
    obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D
    exact (F.homologySequence_exact₁ _
      (X.triangle_distinguished f g) n₀ n₁ h).exact_toComposableArrows
  exact₂' n D := by
    obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D
    exact (F.homologySequence_exact₂ _ (X.triangle_distinguished f g) n).exact_toComposableArrows
  exact₃' n₀ n₁ h D := by
    obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D
    exact (F.homologySequence_exact₃ _
      (X.triangle_distinguished f g) n₀ n₁ h).exact_toComposableArrows

-- PORT: 16edf57 (copied)
@[simp]
lemma mapHomologicalFunctor_δ (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
    {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    (X.mapHomologicalFunctor F).δ f g n₀ n₁ h =
      F.homologySequenceδ (X.triangle f g) n₀ n₁ h := rfl

-- PORT: 16edf57 (copied)
/-- Given a homological functor `F : C ⥤ A`, this is the functor which sends
a spectral object `X : SpectralObject C ι` in the triangulated category `C`
to the spectral object `X.mapHomologicalFunctor F` in the abelian category `A`. -/
@[implicit_reducible, simps]
noncomputable def mapHomologicalFunctorFunctor
    (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ] (ι : Type*) [Category* ι] :
    SpectralObject C ι ⥤ Abelian.SpectralObject A ι where
  obj X := X.mapHomologicalFunctor F
  map φ :=
    { hom n := Functor.whiskerRight φ.hom _
      comm n₀ n₁ h _ _ _ f g :=
        -- PORT: at our pin the triangles of `homologySequenceδ_naturality` are explicit arguments
        (F.homologySequenceδ_naturality _ _ (triangleMap φ f g) n₀ n₁ h).symm }

end

end SpectralObject

end Triangulated

end CategoryTheory
