import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextReflection
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.FourDStapleCollapse

/-! Changing the outgoing transverse bond changes just one forward staple. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open StatementsV3 MeasureTheory YMIRBasin.ConcreteLink YMCentre.StrongCoupling

namespace R35.Next

/-- In staple coordinates the adjacent bond h occurs as A * h⁻¹. -/
def neighbor (A V h : SUN 2) : SUN 2 := (reflect V (A * h⁻¹))⁻¹ * A

theorem neighbor_coord (A V h : SUN 2) :
    A * (neighbor A V h)⁻¹ = reflect V (A * h⁻¹) := by
  rw [neighbor, mul_inv_rev, inv_inv, mul_inv_cancel_left]

theorem neighbor_involutive (A V : SUN 2) : Function.Involutive (neighbor A V) := by
  intro h
  change (reflect V (A * (neighbor A V h)⁻¹))⁻¹ * A = h
  rw [neighbor_coord, reflect_involutive V _, mul_inv_rev, inv_inv, inv_mul_cancel_right]

theorem continuous_neighbor (A V : SUN 2) : Continuous (neighbor A V) :=
  ((continuous_reflect V).comp (continuous_const.mul continuous_id.inv)).inv.mul continuous_const

theorem integral_coord (A : SUN 2) (f : SUN 2 → ℝ) :
    (∫ h, f (A * h⁻¹) ∂sunHaar 2) = ∫ S, f S ∂sunHaar 2 :=
  (integral_inv_eq_self (fun h => f (A * h)) (sunHaar 2)).trans
    (integral_mul_left_eq_self f A)

theorem integral_neighbor (A V : SUN 2) (f : SUN 2 → ℝ) :
    (∫ h, f (neighbor A V h) ∂sunHaar 2) = ∫ h, f h ∂sunHaar 2 := by
  calc
    _ = ∫ S, f ((reflect V S)⁻¹ * A) ∂sunHaar 2 :=
      integral_coord A (fun S => f ((reflect V S)⁻¹ * A))
    _ = ∫ S, f (S⁻¹ * A) ∂sunHaar 2 := integral_reflect V (fun S => f (S⁻¹ * A))
    _ = ∫ S, f (S * A) ∂sunHaar 2 := integral_inv_eq_self (fun S => f (S * A)) _
    _ = _ := integral_mul_right_eq_self f A

variable {L : ℕ}

/-- The first two factors of the forward staple in transverse direction σ. -/
def front (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ σ : Fin 4) : SUN 2 :=
  U (latticeShift x ρ) σ * (U (latticeShift x σ) ρ)⁻¹

private theorem forward (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (j : Fin 3) :
    staple U x ρ (Fin.castAdd 3 j) =
      front U x ρ (otherDir ρ j) * (U x (otherDir ρ j))⁻¹ := by fin_cases j <;> rfl

private theorem backward (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (j : Fin 3) :
    staple U x ρ (Fin.natAdd 3 j) =
      backwardStaple U x ρ (otherDir ρ j) := by fin_cases j <;> rfl

private theorem shifted_back_ne (hL : 2 ≤ L) (x : LatticeSite L) {ρ σ : Fin 4}
    (h : σ ≠ ρ) : latticeShift (shiftBack x σ) ρ ≠ x := by
  intro he
  apply one_ne_zero_zmod hL
  simpa [latticeShift, shiftBack, Pi.single_eq_of_ne h.symm] using congrFun he ρ

theorem adjacent_staples (hL : 2 ≤ L) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3) (h : SUN 2) :
    staple (updateLink U x (otherDir ρ i) h) x ρ =
      Function.update (staple U x ρ) (Fin.castAdd 3 i)
        (front U x ρ (otherDir ρ i) * h⁻¹) := by
  have hsite (y : LatticeSite L) (ν : Fin 4) (hy : y ≠ x) :
      linkUpdate U x (otherDir ρ i) h y ν = U y ν :=
    linkUpdate_of_ne U h (fun he => hy (Prod.mk.inj he).1)
  funext a
  have hc : (∃ j : Fin 3, a = Fin.castAdd 3 j) ∨ (∃ j : Fin 3, a = Fin.natAdd 3 j) := by
    revert a; decide
  rcases hc with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [forward]
    unfold front updateLink
    rw [hsite _ _ (latticeShift_ne_self hL x ρ),
      hsite _ _ (latticeShift_ne_self hL x (otherDir ρ j))]
    by_cases he : j = i
    · subst j
      rw [Function.update_self, linkUpdate_same]
    · have ha : Fin.castAdd 3 j ≠ Fin.castAdd 3 i :=
        (show ∀ a b : Fin 3, a ≠ b → Fin.castAdd 3 a ≠ Fin.castAdd 3 b by decide) j i he
      have hb : otherDir ρ j ≠ otherDir ρ i :=
        (show ∀ (μ : Fin 4) (a b : Fin 3), a ≠ b → otherDir μ a ≠ otherDir μ b by decide)
          ρ j i he
      rw [Function.update_of_ne ha, forward,
        linkUpdate_of_ne U h (fun e => hb (Prod.mk.inj e).2)]
      rfl
  · have ha : Fin.natAdd 3 j ≠ Fin.castAdd 3 i :=
      (show ∀ a b : Fin 3, Fin.natAdd 3 a ≠ Fin.castAdd 3 b by decide) j i
    rw [Function.update_of_ne ha, backward, backward]
    unfold backwardStaple updateLink
    rw [hsite _ _ (shifted_back_ne hL x (otherDir_ne ρ j)),
      hsite _ _ (shiftBack_ne_self hL x (otherDir ρ j)),
      hsite _ _ (shiftBack_ne_self hL x (otherDir ρ j))]

end R35.Next
