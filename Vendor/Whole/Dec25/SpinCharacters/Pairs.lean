import Vendor.Whole.Dec25.SpinCharacters.Table

/-!
# The spin characters, 3: the two eigenforms of weight 14 one at a time, and the primes 5 and 7

At `n = 12` there are two invariant forms (`invDim 12 = 2`), and Eichler's link gives only the sums of their
coefficients (`eigenform_twelve_sums`: `a₁(2) + a₂(2) = 0`, `a₁(3) + a₂(3) = −600`). Two more Hurwitz sums separate them,
through the Hecke relations each form satisfies (`IsNormalizedEigenformWt`):
* at `4 = 2²` (`2` divides the level): `a(4) = a(2)²`, so `24 (a₁(2)² + a₂(2)²) = heckeTr 12 4 = 196608`;
* at `6 = 2·3` (coprime): `a(6) = a(2) a(3)`, so `24 (a₁(2) a₁(3) + a₂(2) a₂(3)) = heckeTr 12 6 = 4718592`.
With the sums these give `a(2) = ±64` and then `a(3)`: **`eigenform_twelve`**: the two forms are, in some order,
`(a(2), a(3)) = (−64, −1836)` and `(64, 1236)`: LMFDB's `2.14.a.a` and `2.14.a.b`, each one now a theorem about an
actual cusp form on `Γ₀(2)`. (The kernel's `heckeTr 12 6` decides the pairing: the other pairing would need
`−4718592`.)

At the primes 5 and 7, for the three spins with one form (`n = 6, 8, 14`, `eigenform_five_seven`):
`2.8.a.a` has `a(5), a(7) = −210, 1016`; `2.10.a.a` has `870, −952`; `2.16.a.a` has `90510, 56`.

**Used by name.** `Table.lean`: `eichler_link_twelve`, `eigenform_twelve_sums`, `coeff_of_link`,
`heckeTr_twelve_two`, `heckeTr_twelve_three`; Part C: `heckeTr_eq_box`, `eichler_link_one`, `IsNormalizedEigenformWt`
(its fields `qCoeff_prime_pow_of_dvd`, `qCoeff_mul_of_coprime`); `ModularFormClass.qCoeff`.

**Triviality.** The pairing is not put in: it is solved from four kernel sums, and the solution is unique up to swapping
the two forms. The numbers agree with ym_gap's LMFDB rows, which were not used.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.SpinCharacters

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Finset CongruenceSubgroup UpperHalfPlane ModularFormClass

theorem heckeTr_twelve_four : heckeTr 12 4 = 196608 := by
  rw [heckeTr_eq_box 12 4 4 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_twelve_six : heckeTr 12 6 = 4718592 := by
  rw [heckeTr_eq_box 12 6 4 (by norm_num) (by norm_num)]; decide +kernel

/-- **The two eigenforms of weight 14 on `Γ₀(2)`, one at a time**: Eichler's link at `n = 12` gives two normalized Hecke
eigenforms, one with `a(2) = −64`, `a(3) = −1836` (`2.14.a.a`), the other with `a(2) = 64`, `a(3) = 1236`
(`2.14.a.b`). -/
theorem eigenform_twelve :
    ∃ g : Fin 2 → CuspForm (Gamma0 2) (((12 : ℕ) : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (((12 : ℕ) : ℤ) + 2) 2 (g i)) ∧
      (qExpansion 1 (g 0)).coeff 2 = -64 ∧ (qExpansion 1 (g 0)).coeff 3 = -1836 ∧
      (qExpansion 1 (g 1)).coeff 2 = 64 ∧ (qExpansion 1 (g 1)).coeff 3 = 1236 := by
  obtain ⟨g, h1, h3⟩ := eichler_link_twelve
  -- the Hecke relations at 4 and 6, for each form
  have r4 : ∀ i, (qExpansion 1 (g i)).coeff 4 = (qExpansion 1 (g i)).coeff 2 * (qExpansion 1 (g i)).coeff 2 := by
    intro i
    have h := (h1 i).qCoeff_prime_pow_of_dvd 2 0 Nat.prime_two (dvd_refl 2)
    simp only [qCoeff] at h
    rw [show (2 : ℕ) ^ (0 + 2) = 4 by norm_num, show (2 : ℕ) ^ (0 + 1) = 2 by norm_num] at h
    exact h
  have r6 : ∀ i, (qExpansion 1 (g i)).coeff 6 = (qExpansion 1 (g i)).coeff 2 * (qExpansion 1 (g i)).coeff 3 := by
    intro i
    have h := (h1 i).qCoeff_mul_of_coprime 2 3 (by norm_num)
    simp only [qCoeff] at h
    exact h
  set a := (qExpansion 1 (g 0)).coeff 2
  set b := (qExpansion 1 (g 1)).coeff 2
  set c := (qExpansion 1 (g 0)).coeff 3
  set d := (qExpansion 1 (g 1)).coeff 3
  have e2 : a + b = 0 := coeff_of_link (h3 2) (c := 0) (by rw [heckeTr_twelve_two]; norm_num) |>.trans (by norm_num)
  have e3 : c + d = -600 :=
    coeff_of_link (h3 3) (c := -600) (by rw [heckeTr_twelve_three]; norm_num) |>.trans (by norm_num)
  have e4 : a * a + b * b = 8192 := by
    have := coeff_of_link (h3 4) (c := 8192) (by rw [heckeTr_twelve_four]; norm_num)
    rw [r4 0, r4 1] at this
    rw [this]; norm_num
  have e6 : a * c + b * d = 196608 := by
    have := coeff_of_link (h3 6) (c := 196608) (by rw [heckeTr_twelve_six]; norm_num)
    rw [r6 0, r6 1] at this
    rw [this]; norm_num
  have hb : b = -a := by linear_combination e2
  have ha : (a - 64) * (a + 64) = 0 := by linear_combination (1 / 2 : ℂ) * e4 - (1 / 2 : ℂ) * (b - a) * e2
  rcases mul_eq_zero.mp ha with ha | ha
  · -- `g 0` has `a(2) = 64`: swap the two forms
    have ha' : a = 64 := by linear_combination ha
    have hcd : c - d = 3072 := by
      rw [hb, ha'] at e6
      linear_combination e6 / 64
    refine ⟨fun i => g (Equiv.swap 0 1 i), fun i => h1 _, ?_, ?_, ?_, ?_⟩
    · show b = -64; rw [hb, ha']
    · show d = -1836; linear_combination e3 / 2 - hcd / 2
    · show a = 64; exact ha'
    · show c = 1236; linear_combination e3 / 2 + hcd / 2
  · have ha' : a = -64 := by linear_combination ha
    have hcd : c - d = -3072 := by
      rw [hb, ha'] at e6
      linear_combination -e6 / 64
    refine ⟨g, h1, ha', ?_, ?_, ?_⟩
    · show c = -1836; linear_combination e3 / 2 + hcd / 2
    · show b = 64; rw [hb, ha']; norm_num
    · show d = 1236; linear_combination e3 / 2 - hcd / 2

theorem heckeTr_six_five : heckeTr 6 5 = -5040 := by
  rw [heckeTr_eq_box 6 5 4 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_six_seven : heckeTr 6 7 = 24384 := by
  rw [heckeTr_eq_box 6 7 5 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_eight_five : heckeTr 8 5 = 20880 := by
  rw [heckeTr_eq_box 8 5 4 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_eight_seven : heckeTr 8 7 = -22848 := by
  rw [heckeTr_eq_box 8 7 5 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_fourteen_five : heckeTr 14 5 = 2172240 := by
  rw [heckeTr_eq_box 14 5 4 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_fourteen_seven : heckeTr 14 7 = 1344 := by
  rw [heckeTr_eq_box 14 7 5 (by norm_num) (by norm_num)]; decide +kernel

/-- **The primes 5 and 7**: the single eigenforms of weights 8, 10, 16 on `Γ₀(2)` given by Eichler's link have
`a(5), a(7) = −210, 1016` (`2.8.a.a`), `870, −952` (`2.10.a.a`), `90510, 56` (`2.16.a.a`). -/
theorem eigenform_five_seven :
    (∃ g : CuspForm (Gamma0 2) (((6 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((6 : ℕ) : ℤ) + 2) 2 g ∧
      (qExpansion 1 g).coeff 2 = -8 ∧ (qExpansion 1 g).coeff 3 = 12 ∧
      (qExpansion 1 g).coeff 5 = -210 ∧ (qExpansion 1 g).coeff 7 = 1016) ∧
    (∃ g : CuspForm (Gamma0 2) (((8 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((8 : ℕ) : ℤ) + 2) 2 g ∧
      (qExpansion 1 g).coeff 2 = 16 ∧ (qExpansion 1 g).coeff 3 = -156 ∧
      (qExpansion 1 g).coeff 5 = 870 ∧ (qExpansion 1 g).coeff 7 = -952) ∧
    (∃ g : CuspForm (Gamma0 2) (((14 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((14 : ℕ) : ℤ) + 2) 2 g ∧
      (qExpansion 1 g).coeff 2 = -128 ∧ (qExpansion 1 g).coeff 3 = 6252 ∧
      (qExpansion 1 g).coeff 5 = 90510 ∧ (qExpansion 1 g).coeff 7 = 56) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 6) (by norm_num) invDim_checks.1
    refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
    · rw [coeff_of_link (hc 2) (c := -8) (by rw [heckeTr_six_two]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 3) (c := 12) (by rw [heckeTr_six_three]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 5) (c := -210) (by rw [heckeTr_six_five]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 7) (c := 1016) (by rw [heckeTr_six_seven]; norm_num)]; norm_num
  · obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 8) (by norm_num) invDim_checks.2.1
    refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
    · rw [coeff_of_link (hc 2) (c := 16) (by rw [heckeTr_eight_two]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 3) (c := -156) (by rw [heckeTr_eight_three]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 5) (c := 870) (by rw [heckeTr_eight_five]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 7) (c := -952) (by rw [heckeTr_eight_seven]; norm_num)]; norm_num
  · obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 14) (by norm_num) invDim_checks.2.2.2.2.1
    refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
    · rw [coeff_of_link (hc 2) (c := -128) (by rw [heckeTr_fourteen_two]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 3) (c := 6252) (by rw [heckeTr_fourteen_three]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 5) (c := 90510) (by rw [heckeTr_fourteen_five]; norm_num)]; norm_num
    · rw [coeff_of_link (hc 7) (c := 56) (by rw [heckeTr_fourteen_seven]; norm_num)]; norm_num

end RH.SpinCharacters

#print axioms RH.SpinCharacters.heckeTr_twelve_four
#print axioms RH.SpinCharacters.heckeTr_twelve_six
#print axioms RH.SpinCharacters.eigenform_twelve
#print axioms RH.SpinCharacters.eigenform_five_seven
