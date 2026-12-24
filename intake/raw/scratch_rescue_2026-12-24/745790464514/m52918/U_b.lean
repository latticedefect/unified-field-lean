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

theorem w627219 :
    w520108 R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, w085660⟩ ⟨hb, w231710⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf w085660 w231710⟩
  sup_mem := by
    rintro ι i₁ A B ⟨ha, w085660⟩ ⟨hb, w231710⟩
    refine ⟨M.sup_mem ha hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    have := h.sup w085660 w231710
    have e : (⟨A, ha⟩ ⊔ ⟨B, hb⟩ : M.Sub ι) = ⟨A ⊔ B, M.sup_mem ha hb⟩ := Subtype.ext rfl
    rw [e] at this
    exact this
  map_mem t := fun ⟨ha, w085660⟩ => ⟨M.map_mem t ha, fun {_} => h.map t w085660⟩
  w570603 := by
    rintro ι κ i₁ _ t B ⟨hb, w231710⟩
    refine ⟨M.w570603 t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t w231710

end w088924
end v747052
end w357961
