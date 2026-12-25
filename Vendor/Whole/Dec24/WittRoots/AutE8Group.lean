import Mathlib
import Vendor.Whole.Dec24.WittRoots.RealInterface

/-!
# AutE8Group: the isometry group of a lattice of `ℝ¹⁶`, and one step of orbit–stabilizer

The `aut` clause of `RH.GlobalShtuka.IsGenusOfLattices` at rank 16 is `RH.WittRoots.autCard L`
(`RealInterface.lean`): the number of linear isometries `g` of `ℝ¹⁶` with `L.map g = L`. Here these isometries are a
subgroup `autGrp L` of the group of linear automorphisms of `ℝ¹⁶`, and the count is taken apart by pointwise stabilizers.

* `autGrp L`, `autCard_eq`: `autCard L` is the order of the subgroup `autGrp L`.
* `autCard_eq_of_isometric`: isometric lattices have isometry groups of the same order (conjugation by the isometry).
* `fixL S`, `stabL L S`: the isometries of `L` fixing every vector of the list `S`.
* `card_stab_cons`: `|Stab(S)| = |orbit of v under Stab(S)| · |Stab(v :: S)|` (Mathlib's `Subgroup.card_mul_index` and
  `MulAction.index_stabilizer`; the stabilizer of `v` in `Stab(S)` is `Stab(v :: S)`).

Mathlib only, with `RealInterface.lean` for `autCard` and `IsometricR`.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix

namespace AutE8

/-- `ℝ¹⁶`. -/
abbrev VR := Fin 16 → ℝ

/-! ## 1. The isometry group of a lattice -/

theorem mem_map_iff {L : AddSubgroup VR} {g : VR ≃ₗ[ℝ] VR} {x : VR} :
    x ∈ L.map (g : VR →+ VR) ↔ g.symm x ∈ L := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g.symm (g y) = y := g.symm_apply_apply y
    simpa [this] using hy
  · intro h
    exact ⟨g.symm x, h, g.apply_symm_apply x⟩

/-- `L.map g = L` from the two inclusions on points. -/
theorem map_eq_of {L : AddSubgroup VR} {g : VR ≃ₗ[ℝ] VR} (h₁ : ∀ x ∈ L, g x ∈ L) (h₂ : ∀ x ∈ L, g.symm x ∈ L) :
    L.map (g : VR →+ VR) = L := by
  ext x
  rw [mem_map_iff]
  refine ⟨fun h => ?_, h₂ x⟩
  have := h₁ _ h
  rwa [g.apply_symm_apply] at this

theorem map_mul (L : AddSubgroup VR) (f g : VR ≃ₗ[ℝ] VR) :
    L.map ((f * g : VR ≃ₗ[ℝ] VR) : VR →+ VR) = (L.map (g : VR →+ VR)).map (f : VR →+ VR) := by
  rw [AddSubgroup.map_map]
  rfl

theorem map_one (L : AddSubgroup VR) : L.map ((1 : VR ≃ₗ[ℝ] VR) : VR →+ VR) = L := by
  ext x
  rw [mem_map_iff]
  rfl

theorem map_inv_of {L : AddSubgroup VR} {g : VR ≃ₗ[ℝ] VR} (h : L.map (g : VR →+ VR) = L) :
    L.map ((g⁻¹ : VR ≃ₗ[ℝ] VR) : VR →+ VR) = L := by
  ext x
  rw [mem_map_iff]
  show g x ∈ L ↔ x ∈ L
  constructor
  · intro hx
    have h' : g x ∈ L.map (g : VR →+ VR) := by rw [h]; exact hx
    rwa [mem_map_iff, g.symm_apply_apply] at h'
  · intro hx
    rw [← h]
    exact ⟨x, hx, rfl⟩

theorem iso_inv {g : VR ≃ₗ[ℝ] VR} (hg : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) (x y : VR) :
    g.symm x ⬝ᵥ g.symm y = x ⬝ᵥ y := by
  rw [← hg, g.apply_symm_apply, g.apply_symm_apply]

/-- **The isometry group of `L`**: the linear isometries of `ℝ¹⁶` carrying `L` onto `L`. -/
def autGrp (L : AddSubgroup VR) : Subgroup (VR ≃ₗ[ℝ] VR) where
  carrier := {g | (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ L.map (g : VR →+ VR) = L}
  mul_mem' := by
    rintro f g ⟨hf, hfL⟩ ⟨hg, hgL⟩
    refine ⟨fun x y => ?_, ?_⟩
    · show f (g x) ⬝ᵥ f (g y) = x ⬝ᵥ y
      rw [hf, hg]
    · rw [map_mul, hgL, hfL]
  one_mem' := ⟨fun _ _ => rfl, map_one L⟩
  inv_mem' := by
    rintro g ⟨hg, hgL⟩
    exact ⟨iso_inv hg, map_inv_of hgL⟩

theorem mem_autGrp {L : AddSubgroup VR} {g : VR ≃ₗ[ℝ] VR} :
    g ∈ autGrp L ↔ (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ L.map (g : VR →+ VR) = L := Iff.rfl

/-- **`autCard L` is the order of `autGrp L`.** -/
theorem autCard_eq (L : AddSubgroup VR) : autCard L = Nat.card (autGrp L) := rfl

/-- **Isometric lattices have isometry groups of the same order**: conjugation by the isometry. -/
theorem autCard_eq_of_isometric {L₁ L₂ : AddSubgroup (Fin 16 → ℝ)} (h : IsometricR L₁ L₂) :
    autCard L₁ = autCard L₂ := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [autCard_eq, autCard_eq]
  have hk' : ∀ x y, (k⁻¹ : VR ≃ₗ[ℝ] VR) x ⬝ᵥ (k⁻¹ : VR ≃ₗ[ℝ] VR) y = x ⬝ᵥ y := iso_inv hk
  have hkk : (L₁.map (k : VR →+ VR)).map ((k⁻¹ : VR ≃ₗ[ℝ] VR) : VR →+ VR) = L₁ := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hto : ∀ g ∈ autGrp L₁, k * g * k⁻¹ ∈ autGrp (L₁.map (k : VR →+ VR)) := by
    rintro g ⟨hg, hgL⟩
    refine ⟨fun x y => ?_, ?_⟩
    · show k (g (k⁻¹ x)) ⬝ᵥ k (g (k⁻¹ y)) = x ⬝ᵥ y
      rw [hk, hg, hk']
    · rw [map_mul, map_mul, hkk, hgL]
  have hof : ∀ g ∈ autGrp (L₁.map (k : VR →+ VR)), k⁻¹ * g * k ∈ autGrp L₁ := by
    rintro g ⟨hg, hgL⟩
    refine ⟨fun x y => ?_, ?_⟩
    · show k⁻¹ (g (k x)) ⬝ᵥ k⁻¹ (g (k y)) = x ⬝ᵥ y
      rw [hk', hg, hk]
    · rw [map_mul, map_mul, hgL, hkk]
  exact Nat.card_congr
    { toFun := fun g => ⟨k * g * k⁻¹, hto g.1 g.2⟩
      invFun := fun g => ⟨k⁻¹ * g * k, hof g.1 g.2⟩
      left_inv := fun g => Subtype.ext (by simp [mul_assoc])
      right_inv := fun g => Subtype.ext (by simp [mul_assoc]) }

/-! ## 2. Pointwise stabilizers and one step of orbit–stabilizer -/

/-- The linear automorphisms fixing every vector of `S`. -/
def fixL (S : List VR) : Subgroup (VR ≃ₗ[ℝ] VR) where
  carrier := {g | ∀ s ∈ S, g s = s}
  mul_mem' := by
    intro f g hf hg s hs
    show f (g s) = s
    rw [hg s hs, hf s hs]
  one_mem' := fun _ _ => rfl
  inv_mem' := by
    intro g hg s hs
    show g.symm s = s
    conv_lhs => rw [← hg s hs]
    exact g.symm_apply_apply s

/-- The isometries of `L` fixing every vector of `S`. -/
def stabL (L : AddSubgroup VR) (S : List VR) : Subgroup (VR ≃ₗ[ℝ] VR) := autGrp L ⊓ fixL S

theorem mem_stabL {L : AddSubgroup VR} {S : List VR} {g : VR ≃ₗ[ℝ] VR} :
    g ∈ stabL L S ↔ g ∈ autGrp L ∧ ∀ s ∈ S, g s = s := Subgroup.mem_inf

theorem stabL_nil (L : AddSubgroup VR) : stabL L [] = autGrp L := by
  ext g
  rw [mem_stabL]
  simp

/-- **One step of orbit–stabilizer**: the stabilizer of `v` in `Stab(S)` is `Stab(v :: S)`. -/
theorem card_stab_cons (L : AddSubgroup VR) (S : List VR) (v : VR) :
    Nat.card (stabL L S) = (MulAction.orbit (stabL L S) v).ncard * Nat.card (stabL L (v :: S)) := by
  have h1 := (MulAction.stabilizer (stabL L S) v).card_mul_index
  rw [MulAction.index_stabilizer] at h1
  rw [← h1, mul_comm]
  congr 1
  refine Nat.card_congr
    { toFun := fun h => ⟨h.1.1, mem_stabL.2 ⟨(mem_stabL.1 h.1.2).1, fun s hs => ?_⟩⟩
      invFun := fun g => ⟨⟨g.1, mem_stabL.2 ⟨(mem_stabL.1 g.2).1,
        fun s hs => (mem_stabL.1 g.2).2 s (List.mem_cons_of_mem _ hs)⟩⟩,
        (mem_stabL.1 g.2).2 v (List.mem_cons_self ..)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rcases List.mem_cons.1 hs with rfl | hs
  · exact MulAction.mem_stabilizer_iff.1 h.2
  · exact (mem_stabL.1 h.1.2).2 s hs

theorem card_stab_of_eq_bot {L : AddSubgroup VR} {S : List VR} (h : ∀ g ∈ stabL L S, g = 1) :
    Nat.card (stabL L S) = 1 := by
  rw [(Subgroup.eq_bot_iff_forall _).2 h]
  exact Subgroup.card_bot

end AutE8

end RH.WittRoots

#print axioms RH.WittRoots.AutE8.autCard_eq
#print axioms RH.WittRoots.AutE8.autCard_eq_of_isometric
#print axioms RH.WittRoots.AutE8.card_stab_cons
#print axioms RH.WittRoots.AutE8.card_stab_of_eq_bot
