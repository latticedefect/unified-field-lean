/-
Copyright (c) 2021 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `RingTheory/ClassGroup/Basic.lean`, the declarations our pin
-- 0df444a lacks (`ClassGroup.mk0_pow_eq_one_iff`, `ClassGroup.isPrincipal_pow_card`), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

open scoped nonZeroDivisors

open IsLocalization IsFractionRing FractionalIdeal Units

variable [IsDomain R]

/-- A power of the class of an ideal is trivial if and only if that power of the ideal is
principal. -/
theorem ClassGroup.mk0_pow_eq_one_iff [IsDedekindDomain R] {I : Ideal R}
    (hI : I ∈ (Ideal R)⁰) (n : ℕ) :
    ClassGroup.mk0 ⟨I, hI⟩ ^ n = 1 ↔ (I ^ n).IsPrincipal := by
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI n), ← SubmonoidClass.mk_pow, map_pow]

/-- Every ideal raised to the power of the class number is principal.
If the class group is infinite, its `Nat.card` is zero, so the result is trivial. -/
theorem ClassGroup.isPrincipal_pow_card [IsDedekindDomain R] (I : Ideal R) :
    (I ^ Nat.card (ClassGroup R)).IsPrincipal := by
  by_cases h : Finite (ClassGroup R)
  · by_cases hI : I = ⊥
    · simp [hI, Ideal.bot_pow Nat.card_pos.ne', bot_isPrincipal]
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.2 hI
    exact (ClassGroup.mk0_pow_eq_one_iff hI' _).mp pow_card_eq_one'
  · simp [not_finite_iff_infinite.mp h, top_isPrincipal]
