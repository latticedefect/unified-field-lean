import Vendor.Whole.Jan01.ChowlaAll.Reduce
import Vendor.Whole.Jan01.ChowlaAll.NonSquare
import Vendor.Whole.Jan01.ChowlaAll.ResNonzero
import Vendor.Whole.Jan01.ChowlaAll.DiscrNonzero
import Vendor.Whole.Jan01.ChowlaAll.Count

/-!
# Two-point Chowla over `𝔽_q[t]`, in every degree

For `q` odd, `n ≥ 2`, `h ≠ 0` of degree `< n` and `q ≥ 256 n²`:

`|Σ_{f monic, deg f = n} μ(f) μ(f + h)| ≤ 32 n (⌊√q⌋ + 1) q^{n−1} + 24 n² q^{n−1}`

(`chowla_two_point`), so the correlation is `O_n(q^{n − 1/2})` against `qⁿ` terms and tends to `0` as `q → ∞`
(`chowla_two_point_limit`). This is Carmon–Rudnick's theorem (arXiv:1205.1599, Theorem 1.1 at `r = 2`) with other constants.
In degree 2 the tree had the exact value `−q` (`RH.TwinPrime.chowla_quadratic`).

The pieces: Pellet on both polynomials (`twin_sum_eq`); on a line `f_a + t` with `Phi(a) ≠ 0`, Stepanov's bound
(`inner_bound`); `Phi ≠ 0` (`Phi_ne_zero`: no common root, `resultant_ne_zero_generic`; squarefree of positive degree,
`Dgen_zero_separable`); at most `24 n² q^{n−2}` bad lines (`bad_card_le`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaAll

open Polynomial Finset

variable {F : Type*} [Field F]

/-- **The bad-line polynomial is not zero.** -/
theorem Phi_ne_zero (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) {h : F[X]} (hh : h ≠ 0) (hd : h.natDegree < n) :
    Phi n h ≠ 0 := by
  obtain ⟨hpos, hsep⟩ := Dgen_zero_separable (F := F) hF hn
  have hres := resultant_ne_zero_generic hF hn hh hd
  have h0 : Dgen (F := F) n 0 ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hpos; omega
  have h1 : Dgen n h ≠ 0 := by
    intro h1
    apply hres
    rw [h1, resultant_zero_right, natDegree_zero, pow_zero, mul_one]
    exact zero_pow (by omega)
  unfold Phi
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 h0) (leadingCoeff_ne_zero.2 h1)) hres) hsep

theorem abs_quadraticChar_le [Fintype F] [DecidableEq F] (x : F) : |quadraticChar F x| ≤ 1 := by
  rcases quadraticChar_isQuadratic F x with hx | hx | hx <;> simp [hx]

/-- **Two-point Chowla over `𝔽_q[t]` in every degree.** -/
theorem chowla_two_point [Fintype F] [DecidableEq F] (hq : Odd (Fintype.card F)) {n : ℕ} (hn : 2 ≤ n) {h : F[X]}
    (hh : h ≠ 0) (hd : h.natDegree < n) (hbig : 256 * n ^ 2 ≤ Fintype.card F) :
    |∑ c : Fin n → F, RH.TwinPrime.polyMoebius (monicOf n c) * RH.TwinPrime.polyMoebius (monicOf n c + h)| ≤
      32 * n * (Nat.sqrt (Fintype.card F) + 1) * Fintype.card F ^ (n - 1) +
        24 * n ^ 2 * Fintype.card F ^ (n - 1) := by
  have hF : ringChar F ≠ 2 := by
    intro h2
    exact (Nat.not_even_iff_odd.mpr hq) (Nat.even_iff.mpr (FiniteField.even_card_of_char_two h2))
  set q := Fintype.card F with hq_def
  rw [twin_sum_eq hF (by omega) hd]
  have hd0 : (0 : F[X]).natDegree < n := by rw [natDegree_zero]; omega
  have hdeg0 := Dgen_natDegree_le (F := F) (n := n) (by omega) hd0
  have hdeg1 := Dgen_natDegree_le (F := F) (n := n) (by omega) hd
  have hpos := (Dgen_zero_separable (F := F) hF hn).1
  have hΦ := Phi_ne_zero hF hn hh hd
  set inner : (Fin (n - 1) → F) → ℤ := fun a =>
    ∑ t : F, quadraticChar F (discr (fam n a + C t) * discr (fam n a + h + C t)) with hinner
  set bad := (univ : Finset (Fin (n - 1) → F)).filter (fun a => MvPolynomial.eval a (Phi n h) = 0)
  have htriv : ∀ a, |inner a| ≤ q := fun a => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t : F, |quadraticChar F (discr (fam n a + C t) * discr (fam n a + h + C t))|
        ≤ ∑ _t : F, (1 : ℤ) := sum_le_sum fun t _ => abs_quadraticChar_le _
      _ = q := by simp [hq_def]
  have hgood : ∀ a, MvPolynomial.eval a (Phi n h) ≠ 0 →
      |inner a| ≤ 32 * n * (Nat.sqrt q + 1) := fun a ha =>
    by exact_mod_cast inner_bound hq hn hd hdeg0 hdeg1 hpos hbig a ha
  have hbad := bad_card_le (F := F) hn hd hΦ
  have hcard : (univ : Finset (Fin (n - 1) → F)).card = q ^ (n - 1) := by
    simp [hq_def]
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin (n - 1) → F))
    (fun a => MvPolynomial.eval a (Phi n h) = 0) (fun a => |inner a|)
  have hb : ∑ a ∈ bad, |inner a| ≤ (24 * n ^ 2 * q ^ (n - 1) : ℕ) := by
    calc ∑ a ∈ bad, |inner a| ≤ ∑ _a ∈ bad, (q : ℤ) := sum_le_sum fun a _ => htriv a
      _ = (bad.card : ℤ) * q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((24 * n ^ 2 * q ^ (n - 2) : ℕ) : ℤ) * q := by gcongr
      _ = (24 * n ^ 2 * q ^ (n - 1) : ℕ) := by
        have : n - 1 = n - 2 + 1 := by omega
        rw [this, pow_succ]; push_cast; ring
  have hg : ∑ a ∈ univ.filter (fun a => ¬ MvPolynomial.eval a (Phi n h) = 0), |inner a| ≤
      (32 * n * (Nat.sqrt q + 1) * q ^ (n - 1) : ℕ) := by
    calc ∑ a ∈ univ.filter (fun a => ¬ MvPolynomial.eval a (Phi n h) = 0), |inner a|
        ≤ ∑ _a ∈ univ.filter (fun a => ¬ MvPolynomial.eval a (Phi n h) = 0),
            ((32 * n * (Nat.sqrt q + 1) : ℕ) : ℤ) :=
          sum_le_sum fun a ha => by
            have := hgood a (mem_filter.1 ha).2
            exact_mod_cast this
      _ = ((univ.filter (fun a => ¬ MvPolynomial.eval a (Phi n h) = 0)).card : ℤ) *
            ((32 * n * (Nat.sqrt q + 1) : ℕ) : ℤ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((q ^ (n - 1) : ℕ) : ℤ) * ((32 * n * (Nat.sqrt q + 1) : ℕ) : ℤ) := by
          gcongr
          rw [← hcard]; exact_mod_cast card_filter_le _ _
      _ = (32 * n * (Nat.sqrt q + 1) * q ^ (n - 1) : ℕ) := by push_cast; ring
  calc |∑ a : Fin (n - 1) → F, inner a| ≤ ∑ a : Fin (n - 1) → F, |inner a| := abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ bad, |inner a| + ∑ a ∈ univ.filter (fun a => ¬ MvPolynomial.eval a (Phi n h) = 0), |inner a| :=
        hsplit.symm
    _ ≤ (24 * n ^ 2 * q ^ (n - 1) : ℕ) + (32 * n * (Nat.sqrt q + 1) * q ^ (n - 1) : ℕ) := add_le_add hb hg
    _ = _ := by push_cast; ring

/-- **The correlation tends to zero as `q → ∞`**, at every degree `n ≥ 2` and every shift: for every `ε > 0` there is `Q`
such that over every finite field with `q ≥ Q` odd elements, `|Σ_f μ(f) μ(f + h)| ≤ ε qⁿ`. -/
theorem chowla_two_point_limit {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Odd (Fintype.card K) → Q ≤ Fintype.card K →
      ∀ h : K[X], h ≠ 0 → h.natDegree < n →
        |(∑ c : Fin n → K, RH.TwinPrime.polyMoebius (monicOf n c) *
          RH.TwinPrime.polyMoebius (monicOf n c + h) : ℤ)| ≤ ε * (Fintype.card K : ℝ) ^ n := by
  set M : ℕ := ⌈88 * (n : ℝ) ^ 2 / ε⌉₊ + 1 with hM
  refine ⟨256 * n ^ 2 + M ^ 2, ?_⟩
  intro K _ _ _ hK hQ h hh hd
  have hbig : 256 * n ^ 2 ≤ Fintype.card K := le_trans (Nat.le_add_right _ _) hQ
  have hb := chowla_two_point hK hn hh hd hbig
  set q := Fintype.card K with hq
  set s := Nat.sqrt q with hs
  have hsM : M ≤ s := Nat.le_sqrt.2 (by nlinarith [hQ])
  have hs1 : 1 ≤ s := le_trans (by omega) hsM
  have hsq : s * s ≤ q := Nat.sqrt_le q
  have hMε : 88 * (n : ℝ) ^ 2 / ε ≤ s := by
    have h1 := Nat.le_ceil (88 * (n : ℝ) ^ 2 / ε)
    have h2 : ((⌈88 * (n : ℝ) ^ 2 / ε⌉₊ : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : ⌈88 * (n : ℝ) ^ 2 / ε⌉₊ ≤ s)
    linarith
  have hbR := (Int.cast_le (R := ℝ)).2 hb
  push_cast at hbR
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsqR : (s : ℝ) * s ≤ q := by exact_mod_cast hsq
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have e1 : (n : ℝ) * s ≤ n ^ 2 * s := by
    nlinarith [mul_nonneg (mul_nonneg hn0 hs0) (sub_nonneg.2 hn1)]
  have e2 : (n : ℝ) ^ 2 ≤ n ^ 2 * s := by
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.2 hs1R)]
  have e3 : (n : ℝ) ≤ n ^ 2 := by nlinarith
  have hA : 32 * (n : ℝ) * (s + 1) + 24 * n ^ 2 ≤ 88 * n ^ 2 * s := by nlinarith
  have hB : 88 * (n : ℝ) ^ 2 * s ≤ ε * q := by
    have h88 : 88 * (n : ℝ) ^ 2 ≤ ε * s := by
      have := (div_le_iff₀ hε).1 hMε; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h88) hs0, mul_nonneg hε.le (sub_nonneg.2 hsqR)]
  have hqpos : (0 : ℝ) ≤ (q : ℝ) ^ (n - 1) := by positivity
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * q := by
    rw [← pow_succ]; congr 1; omega
  push_cast
  calc _ ≤ 32 * (n : ℝ) * (s + 1) * (q : ℝ) ^ (n - 1) + 24 * n ^ 2 * (q : ℝ) ^ (n - 1) := hbR
    _ = (32 * (n : ℝ) * (s + 1) + 24 * n ^ 2) * (q : ℝ) ^ (n - 1) := by ring
    _ ≤ (ε * q) * (q : ℝ) ^ (n - 1) := by gcongr; linarith
    _ = ε * (q : ℝ) ^ n := by rw [hpow]; ring

end RH.ChowlaAll

#print axioms RH.ChowlaAll.Phi_ne_zero
#print axioms RH.ChowlaAll.chowla_two_point
#print axioms RH.ChowlaAll.chowla_two_point_limit
