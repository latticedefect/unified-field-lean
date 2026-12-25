import Vendor.Whole.Dec24.WittEight.Mordell
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka

/-!
# The rank-8 genus: the class clause and the theta clause of `IsGenusOfLattices`

`RH.GlobalShtuka.e8Layer` has the genus `RH.GluedGenus.rank8` (one class) and the constant class map; that this is the
genus of the actual lattices of `ℝ⁸` was data there. Proved here, for `RH.GlobalShtuka.IsEvenUnimodular`:

* **`isometric_rank8`**: any two even unimodular lattices of `ℝ⁸` are isometric (from `mordellR8`).
* **`class_clause8`**, **`onto_clause8`**: the class map of `e8Layer` separates exactly the isometry classes and is onto.
* **`theta_clause8`**: the theta counts of `rank8` are the lattice's own, every `m` (`RH.WittSixteen.rLR_eight`, and the zero
  vector alone at `m = 0`).
* **`isGenusOfLattices_rank8_of`**: `IsGenusOfLattices rank8` from the two clauses left, each on the one lattice `e8R`:
  `Aut8` (the order of its isometry group is `696729600`) and `Nbr8` (it has `e8Neighbours p` even unimodular
  `p`-neighbours). They are hypotheses in this file and theorems in `Aut8.lean` (`aut8`) and `Nbr8.lean` (`nbr8`, and
  `isGenusOfLattices_rank8` with no hypothesis).
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.GlobalShtuka RH.GluedGenus

theorem e8R_isEvenUnimodular : IsEvenUnimodular e8R := ⟨e8R_even, e8R_dual⟩

theorem isometric_symm {n : ℕ} {L₁ L₂ : AddSubgroup (Fin n → ℝ)} (h : Isometric L₁ L₂) : Isometric L₂ L₁ := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g.symm, fun x y => by rw [← hg, g.apply_symm_apply, g.apply_symm_apply], ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨g x, ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show g.symm (g y) ∈ L₁
    rwa [g.symm_apply_apply]

theorem isometric_trans {n : ℕ} {L₁ L₂ L₃ : AddSubgroup (Fin n → ℝ)} (h : Isometric L₁ L₂) (h' : Isometric L₂ L₃) :
    Isometric L₁ L₃ := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := h'
  refine ⟨g.trans k, fun x y => by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hk, hg], ?_⟩
  rw [AddSubgroup.map_map]
  rfl

/-- Every even unimodular lattice of `ℝ⁸` is the image of `E8` under an isometry. -/
theorem isometric_e8R {L : AddSubgroup (Fin 8 → ℝ)} (hL : IsEvenUnimodular L) : Isometric e8R L :=
  mordellR8 hL.1 hL.2

/-- **One class at rank 8**: any two even unimodular lattices of `ℝ⁸` are isometric. -/
theorem isometric_rank8 {L₁ L₂ : AddSubgroup (Fin 8 → ℝ)} (h₁ : IsEvenUnimodular L₁) (h₂ : IsEvenUnimodular L₂) :
    Isometric L₁ L₂ := isometric_trans (isometric_symm (isometric_e8R h₁)) (isometric_e8R h₂)

/-- **The class clause of `IsGenusOfLattices` at rank 8**, for the layer `e8Layer`. -/
theorem class_clause8 (L₁ L₂ : AddSubgroup (Fin 8 → ℝ)) (h₁ : IsEvenUnimodular L₁) (h₂ : IsEvenUnimodular L₂) :
    e8Layer.cls L₁ = e8Layer.cls L₂ ↔ Isometric L₁ L₂ :=
  ⟨fun _ => isometric_rank8 h₁ h₂, fun _ => rfl⟩

/-- **The class map is onto.** -/
theorem onto_clause8 (i : e8Layer.genus.G.ι) : ∃ L : AddSubgroup (Fin 8 → ℝ), IsEvenUnimodular L ∧ e8Layer.cls L = i :=
  ⟨e8R, e8R_isEvenUnimodular, Subsingleton.elim (α := Fin 1) _ _⟩

/-- **The theta clause of `IsGenusOfLattices` at rank 8**, every `m`. -/
theorem theta_clause8 (L : AddSubgroup (Fin 8 → ℝ)) (hL : IsEvenUnimodular L) (m : ℕ) :
    rank8.theta (e8Layer.cls L) m = Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} := by
  show (if m = 0 then 1 else 240 * ∑ d ∈ m.divisors, d ^ 3) = _
  split_ifs with hm
  · subst hm
    have : {x : Fin 8 → ℝ | x ∈ L ∧ x ⬝ᵥ x = 4 * ((0 : ℕ) : ℝ)} = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, mul_zero]
      constructor
      · rintro ⟨-, h⟩
        exact dotProduct_self_eq_zero.1 h
      · rintro rfl
        exact ⟨L.zero_mem, by simp⟩
    rw [this, Set.ncard_singleton]
  · rw [RH.WittSixteen.rLR_eight hL.1 hL.2 m (Nat.one_le_iff_ne_zero.2 hm), ArithmeticFunction.sigma_apply]

/-! ## The two clauses left, on `e8R` -/

/-- The isometries of `ℝ⁸` carrying `L` onto itself, as in the `aut` clause. -/
def AutSet (L : AddSubgroup (Fin 8 → ℝ)) : Type :=
  {g : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) //
    (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ L.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)) = L}

/-- `|Aut E8| = 696729600`, over `ℝ`. Proved in `Aut8.lean`. -/
def Aut8 : Prop := Nat.card (AutSet e8R) = 696729600

/-- `E8` has `e8Neighbours p` even unimodular `p`-neighbours in `ℝ⁸`. Proved in `Nbr8.lean`. -/
def Nbr8 : Prop := ∀ p, p.Prime → Set.ncard {L' | IsEvenUnimodular L' ∧ IsNeighbour p e8R L'} = e8Neighbours p

theorem map_trans' (L : AddSubgroup (Fin 8 → ℝ)) (g k : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)) :
    L.map ((g.trans k : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)) : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)) =
      (L.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ))).map (k : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)) := by
  rw [AddSubgroup.map_map]
  rfl

theorem map_symm_map (L : AddSubgroup (Fin 8 → ℝ)) (g : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)) :
    (L.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ))).map (g.symm : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)) = L := by
  rw [← map_trans', LinearEquiv.self_trans_symm]
  exact AddSubgroup.map_id L

theorem symm_iso {g : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)} (hg : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) (x y : Fin 8 → ℝ) :
    g.symm x ⬝ᵥ g.symm y = x ⬝ᵥ y := by rw [← hg, g.apply_symm_apply, g.apply_symm_apply]

/-- Isometric lattices have isometry groups of the same order. -/
theorem card_autSet {L₁ L₂ : AddSubgroup (Fin 8 → ℝ)} (h : Isometric L₁ L₂) :
    Nat.card (AutSet L₁) = Nat.card (AutSet L₂) := by
  obtain ⟨k, hk, rfl⟩ := h
  refine Nat.card_congr
    { toFun := fun g => ⟨(k.symm.trans g.1).trans k, fun x y => ?_, ?_⟩
      invFun := fun g => ⟨(k.trans g.1).trans k.symm, fun x y => ?_, ?_⟩
      left_inv := fun g => Subtype.ext (LinearEquiv.ext fun x => by simp)
      right_inv := fun g => Subtype.ext (LinearEquiv.ext fun x => by simp) }
  · simp only [LinearEquiv.trans_apply, hk, g.2.1, symm_iso hk]
  · rw [map_trans', map_trans', map_symm_map, g.2.2]
  · simp only [LinearEquiv.trans_apply, symm_iso hk, g.2.1, hk]
  · rw [map_trans', map_trans', g.2.2, map_symm_map]

theorem isEvenUnimodular_map {L : AddSubgroup (Fin 8 → ℝ)} (hL : IsEvenUnimodular L)
    {g : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)} (hg : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) :
    IsEvenUnimodular (L.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ))) := by
  refine ⟨?_, fun x => ⟨fun h => ⟨g.symm x, (hL.2 _).1 fun y hy => ?_, g.apply_symm_apply x⟩, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := hL.1 x hx
    exact ⟨z, (hg x x).trans hz⟩
  · obtain ⟨z, hz⟩ := h (g y) ⟨y, hy, rfl⟩
    exact ⟨z, by rw [← hg, g.apply_symm_apply, hz]⟩
  · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨z, hz⟩ := (hL.2 a).2 ha b hb
    exact ⟨z, (hg a b).trans hz⟩

theorem isNeighbour_map {p : ℕ} {L L' : AddSubgroup (Fin 8 → ℝ)} (h : IsNeighbour p L L')
    (g : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)) :
    IsNeighbour p (L.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ))) (L'.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ))) := by
  have hinj : Function.Injective (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)) := g.injective
  unfold IsNeighbour
  rw [← AddSubgroup.map_inf _ _ _ hinj, AddSubgroup.relIndex_map_map_of_injective _ _ hinj,
    AddSubgroup.relIndex_map_map_of_injective _ _ hinj]
  exact h

/-- Isometric lattices have the same number of even unimodular `p`-neighbours. -/
theorem card_nbr {p : ℕ} {L₁ L₂ : AddSubgroup (Fin 8 → ℝ)} (h : Isometric L₁ L₂) :
    Set.ncard {L' | IsEvenUnimodular L' ∧ IsNeighbour p L₁ L'} =
      Set.ncard {L' | IsEvenUnimodular L' ∧ IsNeighbour p L₂ L'} := by
  obtain ⟨k, hk, rfl⟩ := h
  have himg : {L' | IsEvenUnimodular L' ∧ IsNeighbour p (L₁.map (k : (Fin 8 → ℝ) →+ (Fin 8 → ℝ))) L'} =
      (fun L' : AddSubgroup (Fin 8 → ℝ) => L'.map (k : (Fin 8 → ℝ) →+ (Fin 8 → ℝ))) ''
        {L' | IsEvenUnimodular L' ∧ IsNeighbour p L₁ L'} := by
    ext L'
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨L'.map (k.symm : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)), ⟨isEvenUnimodular_map h1 (symm_iso hk), ?_⟩,
        map_symm_map L' k.symm⟩
      have := isNeighbour_map h2 k.symm
      rwa [map_symm_map] at this
    · rintro ⟨M, ⟨h1, h2⟩, rfl⟩
      exact ⟨isEvenUnimodular_map h1 hk, isNeighbour_map h2 k⟩
  rw [himg, Set.ncard_image_of_injective]
  intro A A' hA
  have := congrArg (fun M : AddSubgroup (Fin 8 → ℝ) => M.map (k.symm : (Fin 8 → ℝ) →+ (Fin 8 → ℝ))) hA
  simpa only [map_symm_map] using this

/-- **The rank-8 genus is the genus of the actual lattices, on `Aut8` and `Nbr8`.** The rank, class, onto and theta clauses
are proved; the `aut` and `nbr` clauses of every lattice are reduced to those of `e8R`. -/
theorem isGenusOfLattices_rank8_of (hA : Aut8) (hN : Nbr8) :
    IsGenusOfLattices (n := 8) e8Layer.genus.G e8Layer.cls := by
  refine ⟨rfl, onto_clause8, class_clause8, fun L hL => ?_, theta_clause8, fun p hp L hL j => ?_⟩
  · exact hA.symm.trans (card_autSet (isometric_e8R hL))
  · have hset : {L' : AddSubgroup (Fin 8 → ℝ) | IsEvenUnimodular L' ∧ IsNeighbour p L L' ∧ e8Layer.cls L' = j} =
        {L' | IsEvenUnimodular L' ∧ IsNeighbour p L L'} := by
      ext L'
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Subsingleton.elim (α := Fin 1) _ _⟩⟩
    exact (hN p hp).symm.trans ((card_nbr (isometric_e8R hL)).trans (congrArg Set.ncard hset.symm))

end RH.WittEight

#print axioms RH.WittEight.e8R_isEvenUnimodular
#print axioms RH.WittEight.isometric_symm
#print axioms RH.WittEight.isometric_trans
#print axioms RH.WittEight.isometric_e8R
#print axioms RH.WittEight.isometric_rank8
#print axioms RH.WittEight.class_clause8
#print axioms RH.WittEight.onto_clause8
#print axioms RH.WittEight.theta_clause8
#print axioms RH.WittEight.map_trans'
#print axioms RH.WittEight.map_symm_map
#print axioms RH.WittEight.symm_iso
#print axioms RH.WittEight.card_autSet
#print axioms RH.WittEight.isEvenUnimodular_map
#print axioms RH.WittEight.isNeighbour_map
#print axioms RH.WittEight.card_nbr
#print axioms RH.WittEight.isGenusOfLattices_rank8_of
