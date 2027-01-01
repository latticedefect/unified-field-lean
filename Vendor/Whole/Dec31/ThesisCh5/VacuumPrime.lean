import Mathlib
import Vendor.Whole.Nov20.LevelJoin.Phi4Cert
import Vendor.Whole.Dec30.MeasurementFrobenius.HeckeGalois
import Vendor.Whole.Dec31.ThesisCh4.Cascade
import Vendor.Whole.Nov07.Gross23
import Vendor.FLT.Theorems.Thm_CuspForm_finrank_gamma0_weight_two_eq_genusFormula
import Vendor.FLT.Theorems.Thm_ModularCurve_cuspCount_prime
import Vendor.FLT.Theorems.Thm_ModularCurve_dedekindPsi_of_squarefree
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.4: Theorem 1.6.L at 167 against 163, and the genus-14 shortlist

Thesis chapter 5 (September text), §5.4.2–5.4.3; work list items 48, 160–167, 179 (the conjunction, without C4).

**The genus is Riemann–Hurwitz, and it is the dimension of the cusp forms.** The tree's FLT port has the genus formula of
`X₀(N)` from the covering `X₀(N) → X(1)` (`ModularCurve.genusFormula N = 1 + ψ(N)/12 − ν₂/4 − ν₃/3 − c/2`, Dedekind's ψ, the
elliptic points of orders 2 and 3, the cusps) and its theorem `CuspForm.finrank_gamma0_weight_two_eq_genusFormula`: the
dimension of weight-2 cusp forms on `Γ₀(N)` is that number. At a prime p, `ψ = p + 1`, two cusps, and the elliptic points are
the roots of `x² + 1` and `x² + x + 1` mod p, i.e. the same congruences that make `j = 1728` and `j = 0` *not* supersingular.
So at `p ≡ 11 (mod 12)` the genus is `(p + 1)/12` exactly, and `g(X₀(167)) = 14` (`genus_167`), while at 163, where `x² + x + 1`
has two roots, `g = 13` (`genus_163`). The genus-14 shortlist 167, 173, 181 (`genus_shortlist`) is then separated by the
Hecke trace `tr T₆₄ = 144, 159, 141` (`cavity_lock`), and 163 gives 117.

**In the tree before this file**, used by name: `ModularCurve.genusFormula`, `CuspForm.finrank_gamma0_weight_two_eq_genusFormula`,
`ModularCurve.cuspCount_prime`, `ModularCurve.dedekindPsi_of_squarefree` (FLT port); the certificates `RH.FillM8.c163`, `c167`,
`c173`, `c181`; `RH.LevelJoin.Phi4Cert.goldenSector_167`, `noGolden_163`; `RH.Gross23.hurwitz12`; `RH.MeasurementFrobenius.heckePowM`.

**Not here.** C4 (`Gal(Q_b) = S₁₂` at 167, the split `1 + 5 + 7` at 163): work-list items 79, 85, 164 stay open.
-/

namespace RH.ThesisCh5.VacuumPrime

open ModularCurve RH.FillM8
open RH.ThesisCh4.Cascade (Bm)
open RH.MeasurementFrobenius (heckePowM)

theorem psi_prime {p : ℕ} (hp : p.Prime) : dedekindPsi p = p + 1 := by
  rw [dedekindPsi_of_squarefree hp.squarefree, Nat.Prime.primeFactors hp, Finset.prod_singleton]

theorem nu_card (p : ℕ) [NeZero p] (P : ZMod p → Prop) [DecidablePred P] :
    Nat.card {x : ZMod p // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **`g(X₀(167)) = 14`** (C5): `1 + 168/12 − 0 − 0 − 2/2`. -/
theorem genus_167 : genusFormula 167 = 14 := by
  have h2 : nuTwo 167 = 0 := by rw [nuTwo, nu_card]; decide
  have h3 : nuThree 167 = 0 := by rw [nuThree, nu_card]; decide
  rw [genusFormula, psi_prime (by norm_num), h2, h3, cuspCount_prime (by norm_num)]; norm_num

/-- **`g(X₀(163)) = 13`**: at 163, `x² + x + 1` has two roots (two elliptic points of order 3). -/
theorem genus_163 : genusFormula 163 = 13 := by
  have h2 : nuTwo 163 = 0 := by rw [nuTwo, nu_card]; decide
  have h3 : nuThree 163 = 2 := by rw [nuThree, nu_card]; decide
  rw [genusFormula, psi_prime (by norm_num), h2, h3, cuspCount_prime (by norm_num)]; norm_num

/-- **The genus-14 shortlist** 167, 173, 181 (C6's candidates). -/
theorem genus_shortlist : genusFormula 173 = 14 ∧ genusFormula 181 = 14 := by
  have a2 : nuTwo 173 = 2 := by rw [nuTwo, nu_card]; decide
  have a3 : nuThree 173 = 0 := by rw [nuThree, nu_card]; decide
  have b2 : nuTwo 181 = 2 := by rw [nuTwo, nu_card]; decide
  have b3 : nuThree 181 = 2 := by rw [nuThree, nu_card]; decide
  constructor
  · rw [genusFormula, psi_prime (by norm_num), a2, a3, cuspCount_prime (by norm_num)]; norm_num
  · rw [genusFormula, psi_prime (by norm_num), b2, b3, cuspCount_prime (by norm_num)]; norm_num

/-- **The cusp forms**: `dim S₂(Γ₀(167)) = 14`, `dim S₂(Γ₀(163)) = 13`, by the tree's Riemann–Hurwitz theorem. -/
theorem cusp_dims :
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2) = 14 ∧
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 163) 2) = 13 := by
  have h1 := CuspForm.finrank_gamma0_weight_two_eq_genusFormula 167
  have h2 := CuspForm.finrank_gamma0_weight_two_eq_genusFormula 163
  rw [genus_167] at h1; rw [genus_163] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **C6, the cavity lock**: `tr T₆₄` is 144 at 167 and 117, 159, 141 at 163, 173, 181. -/
theorem cavity_lock :
    (heckePowM 2 (Bm c167) 6).trace = 144 ∧ (heckePowM 2 (Bm c163) 6).trace = 117 ∧
    (heckePowM 2 (Bm c173) 6).trace = 159 ∧ (heckePowM 2 (Bm c181) 6).trace = 141 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Theorem 1.6.L, the conditions that are theorems here** (C1, C2, C3, C5, C6), each true at 167 and false at 163:
`p ≡ 11 (mod 12)` (163 ≡ 7); `h(−167) = 11`, `h(−163) = 1` (as `12H`); the golden factor at 167 and not at 163; genus 14
against 13; `tr T₆₄ = 144` against 117. The Brandt dimensions are 15 and 14. -/
theorem vacuum_prime_conditions :
    (167 % 12 = 11 ∧ 163 % 12 = 7) ∧
    (RH.Gross23.hurwitz12 167 = 12 * 11 ∧ RH.Gross23.hurwitz12 163 = 12 * 1) ∧
    (RH.LevelJoin.Phi4Cert.GoldenSectorSpan c167.B RH.LevelJoin.Phi4Cert.V167 ∧
      RH.LevelJoin.Phi4Cert.NoGolden c163.B) ∧
    (genusFormula 167 = 14 ∧ genusFormula 163 = 13) ∧
    ((heckePowM 2 (Bm c167) 6).trace = 144 ∧ (heckePowM 2 (Bm c163) 6).trace = 117) := by
  refine ⟨by decide, ⟨RH.ThesisCh4.Cascade.class_numbers.1, by decide +kernel⟩,
    ⟨RH.LevelJoin.Phi4Cert.goldenSector_167, RH.LevelJoin.Phi4Cert.noGolden_163⟩,
    ⟨genus_167, genus_163⟩, cavity_lock.1, cavity_lock.2.1⟩

end RH.ThesisCh5.VacuumPrime
