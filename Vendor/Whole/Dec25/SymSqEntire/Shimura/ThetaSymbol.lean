import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# The Jacobi symbol `(c/d)` with `4 ∣ c` as an even function of `d` modulo `c`

The arithmetic behind the theta multiplier on `Γ₀(4)` (`ThetaMultiplier.lean` in this folder). For `c > 0` with `4 ∣ c`,
`d ↦ J(c | |d|)` on odd integers depends only on `d` modulo `c` (`jacobi_natAbs_congr`), across the sign change of `d` too.

**Used by name** (Mathlib, `NumberTheory/LegendreSymbol/JacobiSymbol.lean`): `jacobiSym.quadratic_reciprocity_if`,
`jacobiSym.mod_right`, `jacobiSym.mod_left'`, `jacobiSym.neg`, `jacobiSym.at_two`, `jacobiSym.at_four`, `jacobiSym.mul_left`.
**New**: `jacobi_even`: `J(m | b₁) = J(m | b₂)` when `4m ∣ b₁ + b₂` (the conductor-`4m` character of a positive `m` is
even; Mathlib has only the periodicity `mod_right`), and `jacobi_natAbs_congr`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open scoped NumberTheorySymbols
open ZMod

/-- The quadratic symbol of a positive `m` is even modulo `4m`: `J(m | b₁) = J(m | b₂)` if `4m ∣ b₁ + b₂`. -/
theorem jacobi_even (m : ℕ) : 0 < m → ∀ b₁ b₂ : ℕ, Odd b₁ → Odd b₂ → 4 * m ∣ b₁ + b₂ →
    J((m : ℤ) | b₁) = J((m : ℤ) | b₂) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm b₁ b₂ h1 h2 hd
  have o1 := Nat.odd_iff.1 h1
  have o2 := Nat.odd_iff.1 h2
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk := ih k (by omega) (by omega) b₁ b₂ h1 h2 (dvd_trans ⟨2, by ring⟩ hd)
    have h8 : 8 ∣ b₁ + b₂ := dvd_trans ⟨k, by ring⟩ hd
    have hχ : χ₈ (b₁ : ZMod 8) = χ₈ (b₂ : ZMod 8) := by
      rw [χ₈_nat_eq_if_mod_eight, χ₈_nat_eq_if_mod_eight]
      split_ifs <;> first | rfl | omega
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.mul_left, hk, jacobiSym.at_two h1, jacobiSym.at_two h2, hχ]
  · have hmo : (2 * k + 1) % 2 = 1 := by omega
    have h4 : 4 ∣ b₁ + b₂ := dvd_trans ⟨2 * k + 1, by ring⟩ hd
    have hdm : ((2 * k + 1 : ℕ) : ℤ) ∣ (b₁ : ℤ) + b₂ := by
      exact_mod_cast dvd_trans ⟨4, by ring⟩ hd
    have e : J((b₁ : ℤ) | 2 * k + 1) = χ₄ ((2 * k + 1 : ℕ) : ZMod 4) * J((b₂ : ℤ) | 2 * k + 1) := by
      rw [← jacobiSym.neg _ (Nat.odd_iff.2 hmo)]
      refine jacobiSym.mod_left' (Int.ModEq.symm (Int.modEq_iff_dvd.2 ?_))
      simpa using hdm
    rw [χ₄_nat_eq_if_mod_four] at e
    rw [← jacobiSym.quadratic_reciprocity_if hmo o1, ← jacobiSym.quadratic_reciprocity_if hmo o2, e]
    split_ifs <;> omega

/-- For `c > 0`, `4 ∣ c`, the symbol `J(c | |d|)` on odd `d` depends only on `d` modulo `c`. -/
theorem jacobi_natAbs_congr {c d d' : ℤ} (hc : 0 < c) (h4 : 4 ∣ c) (hd : d % 2 = 1) (hd' : d' % 2 = 1)
    (h : c ∣ d' - d) : J(c | d.natAbs) = J(c | d'.natAbs) := by
  obtain ⟨m, rfl⟩ := h4
  lift m to ℕ using by omega
  have o1 : Odd d.natAbs := Nat.odd_iff.2 (by omega)
  have o2 : Odd d'.natAbs := Nat.odd_iff.2 (by omega)
  rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_four o1, jacobiSym.at_four o2, one_mul, one_mul]
  have key : 4 * m ∣ d.natAbs + d'.natAbs ∨ d.natAbs % (4 * m) = d'.natAbs % (4 * m) := by
    rcases Int.natAbs_eq d with e | e <;> rcases Int.natAbs_eq d' with e' | e' <;>
      generalize d.natAbs = n at * <;> generalize d'.natAbs = n' at * <;> subst e <;> subst e'
    · right
      exact Nat.modEq_iff_dvd.2 (by push_cast; exact h)
    · left
      obtain ⟨k, hk⟩ := h
      zify
      exact ⟨-k, by linarith⟩
    · left
      obtain ⟨k, hk⟩ := h
      zify
      exact ⟨k, by linarith⟩
    · right
      obtain ⟨k, hk⟩ := h
      refine Nat.modEq_iff_dvd.2 ⟨-k, ?_⟩
      push_cast
      linarith
  rcases key with k | k
  · exact jacobi_even m (by omega) _ _ o1 o2 k
  · rw [jacobiSym.mod_right _ o1, jacobiSym.mod_right _ o2, Int.natAbs_natCast, k]

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.jacobi_even
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.jacobi_natAbs_congr
