import Vendor.Whole.Dec25.EichlerLink.Check

/-!
# The spin characters, 2: ym_gap's half-step table in the build, and the eigenforms it names

ym_gap's `YangMills.HalfStepLetters` (`.lake/ym_gap/YMGap/HalfStepLetters.lean`, not in the build) computes by the
kernel the Hurwitz sums `heckeTr n p = ∑_{N x = p} h_n(tr x, p)` for `p ≤ 3`, `n ≤ 14`, and compares them with the
coefficients of the newforms of level 2 read from LMFDB. Here every entry of that table is restated with the build's
`RH.EichlerHurwitz.heckeTr` and proved: the zero rows by Part A's `heckeTr_eq_zero` (for every norm, not only `p ≤ 3`),
the norm-1 column by `heckeTr_one` and `invDim_checks`, the rest by `decide +kernel` through
`RH.EichlerLink.heckeTr_eq_box` (the Hurwitz quaternions of norm `k` as the points of `ℤ⁴` of norm `4k` in a box).

Then, by Eichler's link (`RH.EichlerLink.eichler_link_one`, `eichler_link_all`), the LMFDB numbers become theorems
about actual normalized Hecke eigenforms on `Γ₀(2)`:
* `n = 6` (`invDim 6 = 1`): `RH.EichlerLink.eichler_link_six`, already in the tree: `a(2), a(3) = −8, 12` (`2.8.a.a`).
* `n = 8` (`invDim 8 = 1`): **`eigenform_eight`**: weight 10, `a(2), a(3) = 16, −156` (`2.10.a.a`).
* `n = 14` (`invDim 14 = 1`): **`eigenform_fourteen`**: weight 16, `a(2), a(3) = −128, 6252` (`2.16.a.a`).
* `n = 12` (`invDim 12 = 2`): **`eigenform_twelve_sums`**: two eigenforms of weight 14 with
  `a₁(2) + a₂(2) = 0` and `a₁(3) + a₂(3) = −600`. (The two forms one at a time: `Pairs.lean`.)
* `n = 10` and the odd `n`: no eigenform (`invDim = 0`), every sum zero.

**Used by name.** Part A (`Vendor/Whole/Dec25/EichlerHurwitz/`): `heckeTr`, `invDim`, `invDim_checks`, `heckeTr_one`,
`heckeTr_eq_zero`; Part C (`Vendor/Whole/Dec25/EichlerLink/`): `heckeTr_eq_box`, `heckeTr_six_two`, `heckeTr_six_three`,
`eichler_link_one`, `eichler_link_all`, `eichler_link_six`, `IsNormalizedEigenformWt`.

**Triviality.** The table entries are computations; each is checked against ym_gap's numbers (the same numbers), so
nothing is fitted. The eigenform statements are not vacuous: `eichler_link_one` produces the form, and its coefficients
are pinned by the kernel's sums.

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here (so the kernel decides
equality of integers by `Int.decEq`) and the computable equality of `Fin n` put back, as Part C does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.SpinCharacters

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Finset CongruenceSubgroup UpperHalfPlane

/-! ## The table -/

/-- At `n = 0`: the numbers of Hurwitz quaternions of norm `1, 2, 3` (ym_gap's `counts`). -/
theorem counts : heckeTr 0 1 = 24 ∧ heckeTr 0 2 = 24 ∧ heckeTr 0 3 = 96 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [heckeTr_eq_box 0 1 2 (by norm_num) (by norm_num)]; decide +kernel
  · rw [heckeTr_eq_box 0 2 2 (by norm_num) (by norm_num)]; decide +kernel
  · rw [heckeTr_eq_box 0 3 3 (by norm_num) (by norm_num)]; decide +kernel

/-- **Up to spin `5/2` the sums vanish**, at every norm (ym_gap's `low_spins`, there for the norms `1, 2, 3`). -/
theorem low_spins : ∀ n ∈ [1, 2, 3, 4, 5], ∀ m, heckeTr n m = 0 := by
  intro n hn m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact heckeTr_eq_zero (Or.inl ⟨0, rfl⟩) m
  · exact heckeTr_eq_zero (Or.inr (Or.inl rfl)) m
  · exact heckeTr_eq_zero (Or.inl ⟨1, rfl⟩) m
  · exact heckeTr_eq_zero (Or.inr (Or.inr (Or.inl rfl))) m
  · exact heckeTr_eq_zero (Or.inl ⟨2, rfl⟩) m

/-- **The half-integer spins vanish**, at every norm (ym_gap's `odd_spins`, there for `n = 7, 9, 11, 13`). -/
theorem odd_spins {n : ℕ} (hn : Odd n) (m : ℕ) : heckeTr n m = 0 := heckeTr_eq_zero (Or.inl hn) m

/-- **Spin 5 (weight 12)**: zero at every norm (ym_gap's `spin_five`). -/
theorem spin_five (m : ℕ) : heckeTr 10 m = 0 := heckeTr_eq_zero (Or.inr (Or.inr (Or.inr rfl))) m

/-- **Spin 3 (weight 8)**: `24 · (1, −8, 12)` (ym_gap's `spin_three`). -/
theorem spin_three : heckeTr 6 1 = 24 * 1 ∧ heckeTr 6 2 = 24 * (-8) ∧ heckeTr 6 3 = 24 * 12 :=
  ⟨invDim_checks.2.2.2.2.2.1, heckeTr_six_two, heckeTr_six_three⟩

theorem heckeTr_eight_two : heckeTr 8 2 = 384 := by
  rw [heckeTr_eq_box 8 2 2 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_eight_three : heckeTr 8 3 = -3744 := by
  rw [heckeTr_eq_box 8 3 3 (by norm_num) (by norm_num)]; decide +kernel

/-- **Spin 4 (weight 10)**: `24 · (1, 16, −156)` (ym_gap's `spin_four`). -/
theorem spin_four : heckeTr 8 1 = 24 * 1 ∧ heckeTr 8 2 = 24 * 16 ∧ heckeTr 8 3 = 24 * (-156) :=
  ⟨invDim_checks.2.2.2.2.2.2.1, heckeTr_eight_two, heckeTr_eight_three⟩

theorem heckeTr_twelve_two : heckeTr 12 2 = 0 := by
  rw [heckeTr_eq_box 12 2 2 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_twelve_three : heckeTr 12 3 = -14400 := by
  rw [heckeTr_eq_box 12 3 3 (by norm_num) (by norm_num)]; decide +kernel

/-- **Spin 6 (weight 14)**: `24 · (1 + 1, −64 + 64, −1836 + 1236)` (ym_gap's `spin_six`). -/
theorem spin_six :
    heckeTr 12 1 = 24 * (1 + 1) ∧ heckeTr 12 2 = 24 * (-64 + 64) ∧ heckeTr 12 3 = 24 * (-1836 + 1236) :=
  ⟨invDim_checks.2.2.2.2.2.2.2.2.1, heckeTr_twelve_two, heckeTr_twelve_three⟩

theorem heckeTr_fourteen_two : heckeTr 14 2 = -3072 := by
  rw [heckeTr_eq_box 14 2 2 (by norm_num) (by norm_num)]; decide +kernel

theorem heckeTr_fourteen_three : heckeTr 14 3 = 150048 := by
  rw [heckeTr_eq_box 14 3 3 (by norm_num) (by norm_num)]; decide +kernel

/-- **Spin 7 (weight 16)**: `24 · (1, −128, 6252)` (ym_gap's `spin_seven`). -/
theorem spin_seven : heckeTr 14 1 = 24 * 1 ∧ heckeTr 14 2 = 24 * (-128) ∧ heckeTr 14 3 = 24 * 6252 :=
  ⟨invDim_checks.2.2.2.2.2.2.2.2.2, heckeTr_fourteen_two, heckeTr_fourteen_three⟩

/-! ## The eigenforms the table names -/

/-- From `24 a = h` with `h` a known integer, `a = h / 24`. -/
theorem coeff_of_link {a : ℂ} {h : ℤ} {c : ℤ} (hl : (h : ℂ) = 24 * a) (hc : h = 24 * c) : a = c := by
  rw [hc] at hl
  push_cast at hl
  linear_combination -hl / 24

/-- **Weight 10 on `Γ₀(2)`**: the single normalized Hecke eigenform `g` given by Eichler's link at `n = 8` has
`a(2) = 16`, `a(3) = −156` (LMFDB `2.10.a.a`, ym_gap's `spin_four`, now a theorem about `g`). -/
theorem eigenform_eight :
    invDim 8 = 1 ∧
      ∃ g : CuspForm (Gamma0 2) (((8 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((8 : ℕ) : ℤ) + 2) 2 g ∧
        (qExpansion 1 g).coeff 2 = 16 ∧ (qExpansion 1 g).coeff 3 = -156 := by
  have h8 : invDim 8 = 1 := invDim_checks.2.1
  obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 8) (by norm_num) h8
  refine ⟨h8, g, hg, ?_, ?_⟩
  · have := coeff_of_link (hc 2) (c := 16) (by rw [heckeTr_eight_two]; norm_num)
    rw [this]; norm_num
  · have := coeff_of_link (hc 3) (c := -156) (by rw [heckeTr_eight_three]; norm_num)
    rw [this]; norm_num

/-- **Weight 16 on `Γ₀(2)`**: the single normalized Hecke eigenform `g` given by Eichler's link at `n = 14` has
`a(2) = −128`, `a(3) = 6252` (LMFDB `2.16.a.a`, ym_gap's `spin_seven`). -/
theorem eigenform_fourteen :
    invDim 14 = 1 ∧
      ∃ g : CuspForm (Gamma0 2) (((14 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((14 : ℕ) : ℤ) + 2) 2 g ∧
        (qExpansion 1 g).coeff 2 = -128 ∧ (qExpansion 1 g).coeff 3 = 6252 := by
  have h14 : invDim 14 = 1 := invDim_checks.2.2.2.2.1
  obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 14) (by norm_num) h14
  refine ⟨h14, g, hg, ?_, ?_⟩
  · have := coeff_of_link (hc 2) (c := -128) (by rw [heckeTr_fourteen_two]; norm_num)
    rw [this]; norm_num
  · have := coeff_of_link (hc 3) (c := 6252) (by rw [heckeTr_fourteen_three]; norm_num)
    rw [this]; norm_num

/-- **Two invariant forms, as a pair indexed by `Fin 2`** (`invDim 12 = 2`): Eichler's link at `n = 12` with the index
set `Fin (invDim 12)` carried to `Fin 2`. -/
theorem eichler_link_twelve :
    ∃ g : Fin 2 → CuspForm (Gamma0 2) (((12 : ℕ) : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (((12 : ℕ) : ℤ) + 2) 2 (g i)) ∧
      ∀ m : ℕ, (heckeTr 12 m : ℂ) = 24 * ((qExpansion 1 (g 0)).coeff m + (qExpansion 1 (g 1)).coeff m) := by
  have hd : invDim 12 = 2 := invDim_checks.2.2.2.1
  obtain ⟨g, h1, -, h3⟩ := eichler_link_all 12 (by norm_num)
  refine ⟨fun i => g (finCongr hd.symm i), fun i => h1 _, fun m => ?_⟩
  rw [h3 m, ← Equiv.sum_comp (finCongr hd.symm), Fin.sum_univ_two]

/-- **Weight 14 on `Γ₀(2)`, the sums**: the two normalized Hecke eigenforms of Eichler's link at `n = 12` have
`a₁(2) + a₂(2) = 0` and `a₁(3) + a₂(3) = −600` (LMFDB `2.14.a.a`, `2.14.a.b`: `−64 + 64`, `−1836 + 1236`). -/
theorem eigenform_twelve_sums :
    invDim 12 = 2 ∧
      ∃ g : Fin 2 → CuspForm (Gamma0 2) (((12 : ℕ) : ℤ) + 2),
        (∀ i, IsNormalizedEigenformWt (((12 : ℕ) : ℤ) + 2) 2 (g i)) ∧
        (qExpansion 1 (g 0)).coeff 2 + (qExpansion 1 (g 1)).coeff 2 = 0 ∧
        (qExpansion 1 (g 0)).coeff 3 + (qExpansion 1 (g 1)).coeff 3 = -600 := by
  obtain ⟨g, h1, h3⟩ := eichler_link_twelve
  refine ⟨invDim_checks.2.2.2.1, g, h1, ?_, ?_⟩
  · have := coeff_of_link (h3 2) (c := 0) (by rw [heckeTr_twelve_two]; norm_num)
    rw [this]; norm_num
  · have := coeff_of_link (h3 3) (c := -600) (by rw [heckeTr_twelve_three]; norm_num)
    rw [this]; norm_num

end RH.SpinCharacters

#print axioms RH.SpinCharacters.counts
#print axioms RH.SpinCharacters.low_spins
#print axioms RH.SpinCharacters.spin_three
#print axioms RH.SpinCharacters.spin_four
#print axioms RH.SpinCharacters.spin_six
#print axioms RH.SpinCharacters.spin_seven
#print axioms RH.SpinCharacters.eigenform_eight
#print axioms RH.SpinCharacters.eigenform_fourteen
#print axioms RH.SpinCharacters.eichler_link_twelve
#print axioms RH.SpinCharacters.eigenform_twelve_sums
