module

public import AlpogeZeros.P.M96269

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M N : v747052.{u} R} {ι : Type} [hι : Fintype ι]

structure w088924 (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.v663963 t ∈ C ι

theorem w922635 (𝒰 : Set (M.Sub Unit)) : w088924 fun ι _ => {A | v968609 𝒰 ι A} where
  bot ι _ := v968609.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace w088924
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem v674953 (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  exact hA

variable (h : w088924 C)
include h

example (ι : Type) [i₁ : Fintype ι] (A B : Submodule R (ι → M.W)) (ha : A ∈ M.D ι) (hb : B ∈ M.D ι)
    (w085660 : ∀ [Fintype ι], (⟨A, ha⟩ : M.Sub ι) ∈ C ι) (w231710 : ∀ [Fintype ι], (⟨B, hb⟩ : M.Sub ι) ∈ C ι) :
    (⟨A ⊔ B, M.sup_mem ha hb⟩ : M.Sub ι) ∈ C ι := by
    have := h.sup w085660 w231710
    have e : (⟨A, ha⟩ ⊔ ⟨B, hb⟩ : M.Sub ι) = ⟨A ⊔ B, M.sup_mem ha hb⟩ := Subtype.ext rfl
    rw [e] at this
    exact this

end w088924
end v747052
end w357961
