import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Dec24.FieldLines.GrhForms

/-!
# Formal Conjectures' Riemann hypothesis and GRH, from the tree

Formal Conjectures (google-deepmind/formal-conjectures @dafc97c4), `FormalConjectures/Millennium/RiemannHypothesis.lean`, lists
both among its 100 headline open problems (`FC100OpenSet2`).

* `riemannHypothesis`: their `RiemannHypothesis.riemannHypothesis` is Mathlib's `RiemannHypothesis`, which the tree's root
  `RH.riemann_hypothesis` proves.
* `generalized_riemann_hypothesis`: their `GRH.generalized_riemann_hypothesis`, every non-trivial zero of `L(χ, s)` for a
  primitive `χ` on `Re s = ½`, at every `s` and not only in the strip. In the strip it is
  `RH.FieldLines.Forms.primitiveDirichletLZerosOnLine` (grh-compact's `New.zeros_on_line` applied to `New.grh`). At `Re s ≥ 1` there is no
  zero (Mathlib's `LFunction_ne_zero_of_one_le_re`). At `Re s ≤ 0` a zero is a pole of the gamma factor, hence trivial
  (`gammaFactor_eq_zero_of_re_nonpos`): the functional equation for `χ⁻¹` (Mathlib's `IsPrimitive.completedLFunction_one_sub`) carries
  a zero of `Λ(χ, s)` to a zero of `Λ(χ⁻¹, 1 − s)`, where `L(χ⁻¹, 1 − s)` does not vanish.
-/

set_option autoImplicit false

namespace RH.FormalConjectures

open Complex DirichletCharacter

namespace FC

namespace GRH

/-- Formal Conjectures' trivial zeros of `L(χ, s)` (copied from `FormalConjectures/Millennium/RiemannHypothesis.lean`). -/
def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

end GRH

end FC

/-- **Formal Conjectures' Riemann hypothesis** (`RiemannHypothesis.riemannHypothesis`, Mathlib's statement): the tree's root. -/
theorem riemannHypothesis : RiemannHypothesis := RH.riemann_hypothesis

/-- A primitive trivial character has modulus one. -/
theorem modulus_one_of_primitive_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (h1 : χ = 1) : q = 1 := by
  subst h1
  have := hχ
  unfold DirichletCharacter.IsPrimitive at this
  rw [DirichletCharacter.conductor_one] at this
  exact this.symm

/-- The inverse of a primitive character is primitive. -/
theorem isPrimitive_inv {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive at hχ ⊢
  rw [DirichletCharacter.conductor_inv]
  exact hχ

/-- **At `Re s ≤ 0` a zero of a primitive `L(χ, s)` is a pole of the gamma factor.** -/
theorem gammaFactor_eq_zero_of_re_nonpos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : χ.LFunction s = 0) (hre : s.re ≤ 0) (h0 : s ≠ 0 ∨ q ≠ 1) : gammaFactor χ s = 0 := by
  by_contra hg
  have hΛ : completedLFunction χ s = 0 := by
    have h := LFunction_eq_completed_div_gammaFactor χ s h0
    rw [hs, eq_comm, div_eq_zero_iff] at h
    exact h.resolve_right hg
  have hinv := isPrimitive_inv hχ
  have hfe := IsPrimitive.completedLFunction_one_sub hinv s
  rw [inv_inv, hΛ, mul_zero] at hfe
  have hre1 : 1 ≤ (1 - s).re := by simp; linarith
  have h10 : (1 - s) ≠ 0 := fun h => by rw [h] at hre1; norm_num at hre1
  have hL : χ⁻¹.LFunction (1 - s) = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h10), hfe, zero_div]
  refine LFunction_ne_zero_of_one_le_re χ⁻¹ ?_ hre1 hL
  by_cases hc : χ⁻¹ = 1
  · right
    have hχ1 : χ = 1 := inv_eq_one.mp hc
    have hq := modulus_one_of_primitive_one hχ hχ1
    have hs0 : s ≠ 0 := h0.resolve_right (not_not.mpr hq)
    intro h
    apply hs0
    linear_combination -h
  · exact Or.inl hc

/-- **Formal Conjectures' GRH** (`GRH.generalized_riemann_hypothesis`, in their words): for a primitive Dirichlet character `χ`,
every zero of `L(χ, s)` that is not a trivial zero has real part `½`. -/
theorem generalized_riemann_hypothesis (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ Int.cast '' FC.GRH.trivialZeros χ) :
    s.re = 1 / 2 := by
  rcases lt_or_ge 0 s.re with hpos | hnp
  · rcases lt_or_ge s.re 1 with hlt | hge
    · exact RH.FieldLines.Forms.primitiveDirichletLZerosOnLine q χ hχ s hpos hlt hs
    · exfalso
      by_cases hc : χ = 1 ∧ s = 1
      · obtain ⟨rfl, rfl⟩ := hc
        have hq := modulus_one_of_primitive_one hχ rfl
        subst hq
        rw [LFunction_modOne_eq] at hs
        exact riemannZeta_one_ne_zero hs
      · rw [not_and_or] at hc
        exact LFunction_ne_zero_of_one_le_re χ hc hge hs
  · exfalso
    apply hs_nontrivial
    -- the case `q = 1`, `s = 0` does not occur: `ζ(0) = −1/2`
    have h0 : s ≠ 0 ∨ q ≠ 1 := by
      by_cases hq : q = 1
      · subst hq
        left
        rintro rfl
        rw [LFunction_modOne_eq, riemannZeta_zero] at hs
        norm_num at hs
      · exact Or.inr hq
    have hg := gammaFactor_eq_zero_of_re_nonpos hχ hs hnp h0
    unfold FC.GRH.trivialZeros
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, Gammaℝ_eq_zero_iff] at hg
      obtain ⟨n, hn⟩ := hg
      have hnot : ¬ χ.Odd := fun h => DirichletCharacter.Odd.not_even χ h he
      by_cases hq : q = 1
      · subst hq
        have hs0 : s ≠ 0 := h0.resolve_right (by simp)
        have hn0 : n ≠ 0 := by
          rintro rfl
          apply hs0
          simpa using hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        refine ⟨-2 * ((m : ℤ) + 1), ⟨m, rfl⟩, ?_⟩
        rw [hn]
        push_cast
        ring
      · rw [if_neg hq, if_neg hnot]
        refine ⟨-2 * (n : ℤ), ⟨n, rfl⟩, ?_⟩
        rw [hn]
        push_cast
        ring
    · rw [ho.gammaFactor_def, Gammaℝ_eq_zero_iff] at hg
      obtain ⟨n, hn⟩ := hg
      have hq : q ≠ 1 := by
        rintro rfl
        exact DirichletCharacter.Odd.not_even χ ho (show χ.Even by rw [DirichletCharacter.level_one χ]; exact map_one _)
      rw [if_neg hq, if_pos ho]
      refine ⟨-2 * (n : ℤ) - 1, ⟨n, rfl⟩, ?_⟩
      have : s = -(2 * (n : ℂ)) - 1 := by linear_combination hn
      rw [this]
      push_cast
      ring

end RH.FormalConjectures

#print axioms RH.FormalConjectures.riemannHypothesis
#print axioms RH.FormalConjectures.gammaFactor_eq_zero_of_re_nonpos
#print axioms RH.FormalConjectures.generalized_riemann_hypothesis
