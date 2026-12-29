import Vendor.Whole.Dec29.DeuringCount.Lattice

/-!
# `Ω ≅ ℂ`

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

`𝔽̄_p` is countable and infinite, so `W(𝔽̄_p) ≃ (ℕ → 𝔽̄_p)` has `ℵ₀^ℵ₀ = 𝔠` elements, as do `Frac W(𝔽̄_p)` and its
algebraic closure `Ω`. Two algebraically closed fields of characteristic `0` of the same uncountable cardinality are
isomorphic (`IsAlgClosed.ringEquiv_of_equiv_of_charZero`):

* **`mk_omega`**: `#Ω = 𝔠`;
* **`nonempty_omega_ringEquiv_complex`**: `Nonempty (Ω ≃+* ℂ)`.
-/

set_option autoImplicit false

noncomputable section

open Cardinal

namespace RH.DeuringCount

variable (p : ℕ) [hp : Fact p.Prime]

theorem mk_kbar : #(kbar p) = ℵ₀ := by
  apply le_antisymm
  · have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (kbar p)
    have hf : #(ZMod p) ≤ ℵ₀ := (Cardinal.lt_aleph0_of_finite _).le
    exact h.trans (max_le hf le_rfl)
  · exact Cardinal.aleph0_le_mk _

/-- `W(𝔽̄_p) ≃ (ℕ → 𝔽̄_p)`. -/
def wittEquiv : WittVector p (kbar p) ≃ (ℕ → kbar p) where
  toFun := WittVector.coeff
  invFun := WittVector.mk p
  left_inv x := by ext n; rfl
  right_inv f := rfl

theorem mk_witt : #(WittVector p (kbar p)) = 𝔠 := by
  rw [Cardinal.mk_congr (wittEquiv p), ← Cardinal.power_def, mk_kbar, Cardinal.mk_nat, aleph0_power_aleph0]

theorem mk_K0 : #(K0 p) = 𝔠 := by
  apply le_antisymm
  · have hs : Function.Surjective (fun x : WittVector p (kbar p) × nonZeroDivisors (WittVector p (kbar p)) =>
        IsLocalization.mk' (K0 p) x.1 x.2) := fun z => by
      obtain ⟨x, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (WittVector p (kbar p))) z
      exact ⟨x, h⟩
    calc #(K0 p) ≤ #(WittVector p (kbar p) × nonZeroDivisors (WittVector p (kbar p))) := Cardinal.mk_le_of_surjective hs
      _ ≤ #(WittVector p (kbar p) × WittVector p (kbar p)) :=
          Cardinal.mk_le_of_injective (f := Prod.map id Subtype.val) (Prod.map_injective.2 ⟨Function.injective_id,
            Subtype.val_injective⟩)
      _ = 𝔠 := by rw [Cardinal.mk_prod, Cardinal.lift_id, mk_witt, Cardinal.continuum_mul_self]
  · rw [← mk_witt p]
    exact Cardinal.mk_le_of_injective (IsFractionRing.injective (WittVector p (kbar p)) (K0 p))

/-- **`#Ω = 𝔠`.** -/
theorem mk_omega : #(Omega p) = 𝔠 := by
  apply le_antisymm
  · have h := Algebra.IsAlgebraic.cardinalMk_le_max (K0 p) (Omega p)
    rw [mk_K0] at h
    exact h.trans (max_le le_rfl aleph0_lt_continuum.le)
  · rw [← mk_K0 p]
    exact Cardinal.mk_le_of_injective (algebraMap (K0 p) (Omega p)).injective

/-- **`Ω ≅ ℂ`.** -/
theorem nonempty_omega_ringEquiv_complex : Nonempty (Omega p ≃+* ℂ) := by
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [mk_omega]; exact aleph0_lt_continuum
  · exact Cardinal.eq.1 (by rw [mk_omega, Cardinal.mk_complex])

end RH.DeuringCount
