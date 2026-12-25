import Vendor.Whole.Dec24.WittRoots.Genus16Defs
import Vendor.Whole.Dec24.WittRoots.AutD16
import Vendor.Whole.Dec24.WittRoots.AutE8
import Vendor.Whole.Dec24.WittSixteen.WittRealAll

/-!
# The rank-16 genus is the genus of the actual lattices

`RH.GlobalShtuka.IsGenusOfLattices (rank16 genusNbr) cls16` (Tom: "Finish rank 16 first", "Only wire autE8E8 and
IsGenusOfLattices pieces"): the class map `cls16` (`Genus16Defs.lean`) is onto the two classes, separates exactly the
isometry classes, and the genus's data are the lattices' own. Its clauses, by name:

* onto and separating: `RH.WittSixteen.wittRank16_real` (every even unimodular lattice of `ℝ¹⁶` is `E8 ⊕ E8` or `D16⁺`)
  and `notIsoR` (they are not isometric), with `e8e8R` and `d16R` even unimodular (`evenUnimodR_e8e8R`, `evenUnimodR_d16R`);
* `aut`: `autE8E8` (`2 · 696729600²`) and `autD16` (`2¹⁵ · 16!`), carried to every lattice of the class by
  `autCard_eq_of_isometricD`;
* `theta`: `RH.WittSixteen.shells_real` (`480 σ₇(m)` vectors of norm `4m`, and the zero vector alone at `m = 0`);
* `nbr`: `NbrClause16 cls16`, the other session's `RH.PlaneJoins.nbrClause16`.

Here `NbrClause16 cls16` enters as the one hypothesis (`isGenusOfLattices_rank16_of_nbr`; `isGenusOfLattices_rank16_of` takes
`autE8E8` too).
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix

/-! ## Isometry is an equivalence -/

theorem IsometricR.refl (L : AddSubgroup (Fin 16 → ℝ)) : IsometricR L L :=
  ⟨LinearEquiv.refl ℝ _, fun _ _ => rfl, by ext x; simp⟩

theorem IsometricR.symm {L₁ L₂ : AddSubgroup (Fin 16 → ℝ)} (h : IsometricR L₁ L₂) : IsometricR L₂ L₁ := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g.symm, fun x y => ?_, ?_⟩
  · rw [← hg (g.symm x) (g.symm y), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · ext x
    simp only [AddSubgroup.mem_map]
    constructor
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy

theorem IsometricR.trans {L₁ L₂ L₃ : AddSubgroup (Fin 16 → ℝ)} (h₁ : IsometricR L₁ L₂) (h₂ : IsometricR L₂ L₃) :
    IsometricR L₁ L₃ := by
  obtain ⟨g, hg, rfl⟩ := h₁
  obtain ⟨g', hg', rfl⟩ := h₂
  refine ⟨g.trans g', fun x y => by simp [hg', hg], ?_⟩
  ext x
  simp only [AddSubgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g y, ⟨y, hy, rfl⟩, rfl⟩

/-! ## The two models are even unimodular -/

/-- The real points of an even unimodular Construction-A lattice are even unimodular in `ℝ¹⁶`. -/
theorem evenUnimodR_latA {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (hA : RH.D16Rung.GoodLat (RH.D16Rung.latA gen)) :
    EvenUnimodR ((RH.D16Rung.latA gen).map realOf) := by
  refine ⟨?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := hA.even y hy
    exact ⟨t, by rw [WittReal.realOf_dot, ht]; push_cast; ring⟩
  · -- `x · 2eᵢ ∈ 2ℤ` makes `x` integral, then self-duality of the rational lattice puts it in.
    have hint : ∀ i, ∃ z : ℤ, x i = z := by
      intro i
      have h2 : (RH.D16Rung.toQ 16 ((2 : ℤ) • Pi.single i (1 : ℤ))) ∈ RH.D16Rung.latA gen :=
        RH.D16Rung.mem_latA.2 ⟨_, RH.D16Rung.two_smul_mem gen _, rfl⟩
      obtain ⟨z, hz⟩ := hx _ ⟨_, h2, rfl⟩
      refine ⟨z, ?_⟩
      have : x ⬝ᵥ realOf (RH.D16Rung.toQ 16 ((2 : ℤ) • Pi.single i (1 : ℤ))) = 2 * x i := by
        simp [dotProduct, realOf_apply, RH.D16Rung.toQ_apply, Pi.single_apply, mul_comm, apply_ite, Finset.sum_ite_eq']
      linarith
    choose z hz using hint
    have hxq : x = realOf (fun i => (z i : ℚ)) := funext fun i => by simp [realOf_apply, hz]
    refine ⟨fun i => (z i : ℚ), hA.dual _ fun y hy => ?_, hxq.symm⟩
    obtain ⟨t, ht⟩ := hx (realOf y) ⟨y, hy, rfl⟩
    refine ⟨t, ?_⟩
    rw [hxq, WittReal.realOf_dot] at ht
    exact_mod_cast ht
  · rintro ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    obtain ⟨t, ht⟩ := hA.integral y hy y' hy'
    exact ⟨t, by rw [WittReal.realOf_dot, ht]; push_cast; ring⟩

theorem evenUnimodR_e8e8R : EvenUnimodR e8e8R := evenUnimodR_latA RH.D16Rung.goodLat_E

theorem evenUnimodR_d16R : EvenUnimodR d16R := evenUnimodR_latA RH.D16Rung.goodLat_D

/-! ## The classes -/

theorem not_isometric_d16R : ¬ IsometricR d16R e8e8R := fun h => notIsoR h.symm

/-- Every even unimodular lattice is in class `0` exactly when it is isometric to `E8 ⊕ E8`, and in class `1` exactly when
it is isometric to `D16⁺`. -/
theorem cls16_eq_one_iff {L : AddSubgroup (Fin 16 → ℝ)} (hL : EvenUnimodR L) : cls16 L = 1 ↔ IsometricR L d16R := by
  constructor
  · intro h
    rcases RH.WittSixteen.wittRank16_real L hL with hE | hD
    · rw [cls16_of_isometric hE] at h
      exact absurd h (by simp)
    · exact hD
  · intro hD
    exact cls16_of_not_isometric fun hE => not_isometric_d16R (hD.symm.trans hE)

theorem cls16_iff {L₁ L₂ : AddSubgroup (Fin 16 → ℝ)} (h₁ : EvenUnimodR L₁) (h₂ : EvenUnimodR L₂) :
    cls16 L₁ = cls16 L₂ ↔ IsometricR L₁ L₂ := by
  rcases RH.WittSixteen.wittRank16_real L₁ h₁ with hE₁ | hD₁ <;>
    rcases RH.WittSixteen.wittRank16_real L₂ h₂ with hE₂ | hD₂
  · rw [cls16_of_isometric hE₁, cls16_of_isometric hE₂]
    exact ⟨fun _ => hE₁.trans hE₂.symm, fun _ => rfl⟩
  · rw [cls16_of_isometric hE₁, (cls16_eq_one_iff h₂).2 hD₂]
    exact ⟨fun h => absurd h (by simp), fun h => absurd (hE₁.symm.trans (h.trans hD₂)) notIsoR⟩
  · rw [(cls16_eq_one_iff h₁).2 hD₁, cls16_of_isometric hE₂]
    exact ⟨fun h => absurd h (by simp), fun h => absurd (hD₁.symm.trans (h.trans hE₂)) not_isometric_d16R⟩
  · rw [(cls16_eq_one_iff h₁).2 hD₁, (cls16_eq_one_iff h₂).2 hD₂]
    exact ⟨fun _ => hD₁.trans hD₂.symm, fun _ => rfl⟩

/-! ## The assembly -/

/-- **The rank-16 genus is the genus of the actual lattices**, on `autE8E8` and the neighbour clause. -/
theorem isGenusOfLattices_rank16_of (hE : AutE8E8) (hN : NbrClause16 cls16) :
    RH.GlobalShtuka.IsGenusOfLattices (RH.GluedGenus.rank16 RH.D16Rung.genusNbr) cls16 := by
  refine ⟨rfl, ?_, fun L₁ L₂ h₁ h₂ => cls16_iff h₁ h₂, fun L hL => ?_, fun L hL m => ?_, hN⟩
  · intro i
    fin_cases i
    · exact ⟨e8e8R, evenUnimodR_e8e8R, cls16_of_isometric (IsometricR.refl _)⟩
    · exact ⟨d16R, evenUnimodR_d16R, (cls16_eq_one_iff evenUnimodR_d16R).2 (IsometricR.refl _)⟩
  · rcases RH.WittSixteen.wittRank16_real L hL with hE' | hD
    · rw [cls16_of_isometric hE']
      show (2 * 696729600 ^ 2 : ℕ) = autCard L
      exact ((autCard_eq_of_isometricD hE').trans hE).symm
    · rw [(cls16_eq_one_iff hL).2 hD]
      show (2 ^ 15 * Nat.factorial 16 : ℕ) = autCard L
      exact ((autCard_eq_of_isometricD hD).trans autD16).symm
  · show (if m = 0 then 1 else 480 * ∑ d ∈ m.divisors, d ^ 7) = Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * m}
    split_ifs with hm
    · subst hm
      have : {x : Fin 16 → ℝ | x ∈ L ∧ x ⬝ᵥ x = 4 * ((0 : ℕ) : ℝ)} = {0} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, mul_zero]
        constructor
        · rintro ⟨-, h⟩
          exact dotProduct_self_eq_zero.1 h
        · rintro rfl
          exact ⟨L.zero_mem, by simp⟩
      rw [this, Set.ncard_singleton]
    · rw [RH.WittSixteen.shells_real L hL m (Nat.one_le_iff_ne_zero.2 hm), ArithmeticFunction.sigma_apply]

/-- **The rank-16 genus is the genus of the actual lattices**, on the neighbour clause alone (`autE8E8` is proved). -/
theorem isGenusOfLattices_rank16_of_nbr (hN : NbrClause16 cls16) :
    RH.GlobalShtuka.IsGenusOfLattices (RH.GluedGenus.rank16 RH.D16Rung.genusNbr) cls16 :=
  isGenusOfLattices_rank16_of autE8E8 hN

end RH.WittRoots

#print axioms RH.WittRoots.evenUnimodR_e8e8R
#print axioms RH.WittRoots.evenUnimodR_d16R
#print axioms RH.WittRoots.cls16_iff
#print axioms RH.WittRoots.isGenusOfLattices_rank16_of
#print axioms RH.WittRoots.isGenusOfLattices_rank16_of_nbr
