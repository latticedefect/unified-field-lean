import Vendor.Whole.Jan01.EichlerTrace.Lepton
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins
import Vendor.Whole.Dec31.ThesisCh6.FrameworkAlpha
import Vendor.Whole.Dec31.AlphaNetwork.FromNetwork

/-!
# The roots of `E₈` fix the level of α's network: `6 tr B(2)² − 4h = 240` at exactly one prime, 167

Tom, 2027-01-01: "so figure out how to wire it more strongly", of the two 240s: the 240 roots of `E₈`, which the derivation of α
runs on (`RH.CuspDressing.chance_240`, `RH.OneLagrangian.alpha_chain`), and the count `6 tr B₂² − 4 · 15 = 240` of the network at
167 (`RH.AlphaNetwork.baseNet_eq`, Ch. 6's `D4_167_eq_roots_E8`). `RH.CuspDressing.Price` says of the second: "No map from those walks
to the roots is known".

**What was there.** Eichler's trace formula at every prime level, proved (`RH.EichlerTrace`): for the definite quaternion algebra
ramified exactly at `p ≥ 5` and any maximal order, `tr B(ℓ)² = E_p(ℓ²) + ℓ E_p(1)` (`brandt_trace_sq`) and `h = E_p(1)`
(`card_classSet`), with `E_p(m) = Σ_{s² ≤ 4m} H_p(4m − s²)` and `H_p` Gross's modified Hurwitz class number (`eichlerSumP`,
`hurwitzP`, computable).

**Proved.**
* **`twoStep_eq_trace`**: at every prime level `p ≥ 5`, `6 tr B(2)² − 4h = 6 E_p(4) + 8 E_p(1)` (`twoStep p`).
* **`hurwitzP_nonneg`**, **`twoStep_ge`**: every term of Eichler's sum is `≥ 0`, and the two terms at `s² = 4m` are `(p − 1)/24`
  each; so `twoStep p ≥ 7(p − 1)/6`.
* **`twoStep_small`**: for `5 ≤ p ≤ 206` with `p ≡ ±1 (mod 6)`, `twoStep p = 240` only at `p = 167` (a kernel check of 68 values).
* **`twoStep_eq_240_iff`**: for every prime `p ≥ 5`, `twoStep p = 240 ↔ p = 167`.
* **`e8_roots_fix_the_level`**: for every prime `p ≥ 5`, every definite algebra ramified exactly at `p` and every maximal order,
  `6 tr B(2)² − 4h` equals the number of roots of `E₈` exactly when `p = 167`. At 167 it is the base of α's digits, read from the
  tree's `B₂(167)` (`alpha_level`).

**What it teaches.** The two 240s are no longer a coincidence of one level. The network's two-step count grows with the level, at
least `7(p − 1)/6`, and it takes the value `|Φ(E₈)|` at one prime only. So the roots of `E₈` select the level 167, and with it the
network from which α is read: the level is an output of the root count, not a choice.

**What it is not.** It is not a map from the 240 roots to the walks: `6 tr B(2)² − 4h` is a count, and the theorem says at which
level the count is 240, not why the two sets correspond. The coefficients 6 and −4 are those of Ch. 6's `D₄(167)`; another
combination of `tr B(2)²` and `h` would pick another level or none.

**Triviality check.** `twoStep_eq_trace` is two theorems of `RH.EichlerTrace` and arithmetic. The bound is positivity of each term.
The content is Eichler's trace formula at every prime level, which carries the count from one level to all of them.
-/

set_option autoImplicit false

namespace RH.E8Level

open scoped Quaternion
open RH.EichlerTrace QuaternionAlgebra CerednikDrinfeld

variable {a b : ℚ}

/-- **The network's two-step count at level `p`**, read through Eichler: `6 E_p(4) + 8 E_p(1)`. -/
def twoStep (p : ℕ) : ℚ := 6 * eichlerSumP p 4 + 8 * eichlerSumP p 1

/-- **It is `6 tr B(2)² − 4h`** at every prime level `p ≥ 5`, for every maximal order of the definite algebra ramified at `p`. -/
theorem twoStep_eq_trace (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    6 * (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2)).trace : ℤ) : ℚ) -
      4 * (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) = twoStep p := by
  have h2 : (2 : ℕ) ≠ p := by omega
  rw [brandt_trace_sq p hp hdef Λ hΛ 2 Nat.prime_two h2, card_classSet p hp hdef Λ hΛ, twoStep]
  push_cast
  ring

/-- Gross's symbol is at most 1. -/
theorem eichlerSym_le_one (p e : ℕ) : eichlerSym p e ≤ 1 := by
  unfold eichlerSym eulerSym; split_ifs <;> norm_num

/-- `(1 − {O/p})/2 ≥ 0`. -/
theorem half_sym_nonneg (p e : ℕ) : 0 ≤ (1 - (eichlerSym p e : ℚ)) / 2 := by
  have h : (eichlerSym p e : ℚ) ≤ 1 := by exact_mod_cast eichlerSym_le_one p e
  linarith

/-- **Every modified Hurwitz class number is `≥ 0`.** -/
theorem hurwitzP_nonneg (p N : ℕ) (hp : 1 ≤ p) : 0 ≤ hurwitzP p N := by
  unfold hurwitzP
  split_ifs with h0
  · have : (1 : ℚ) ≤ p := by exact_mod_cast hp
    linarith [show (0 : ℚ) ≤ ((p : ℚ) - 1) / 24 by apply div_nonneg <;> linarith]
  · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    · refine mul_nonneg ?_ ?_
      · unfold invUnitAt; split_ifs <;> norm_num
      · exact half_sym_nonneg _ _
    · exact le_refl 0

theorem traceRange_four : RH.CMCorners.traceRange 4 = [-4, -3, -2, -1, 0, 1, 2, 3, 4] := by decide

theorem traceRange_one' : RH.CMCorners.traceRange 1 = [-2, -1, 0, 1, 2] := by decide

/-- `E_p(4) = 2 H_p(0) + 2 H_p(7) + 2 H_p(12) + 2 H_p(15) + H_p(16)`. -/
theorem eichlerSumP_four (p : ℕ) :
    eichlerSumP p 4 = 2 * hurwitzP p 0 + 2 * hurwitzP p 7 + 2 * hurwitzP p 12 + 2 * hurwitzP p 15 + hurwitzP p 16 := by
  have e7 : Int.toNat 7 = 7 := rfl
  have e12 : Int.toNat 12 = 12 := rfl
  have e15 : Int.toNat 15 = 15 := rfl
  have e16 : Int.toNat 16 = 16 := rfl
  rw [eichlerSumP, traceRange_four]
  norm_num
  rw [e7, e12, e15, e16]
  ring

/-- `E_p(1) = 2 H_p(0) + 2 H_p(3) + H_p(4)`. -/
theorem eichlerSumP_one (p : ℕ) : eichlerSumP p 1 = 2 * hurwitzP p 0 + 2 * hurwitzP p 3 + hurwitzP p 4 := by
  have e3 : Int.toNat 3 = 3 := rfl
  have e4 : Int.toNat 4 = 4 := rfl
  rw [eichlerSumP, traceRange_one']
  norm_num
  rw [e3, e4]
  ring

/-- **The two-step count grows with the level**: `twoStep p ≥ 7(p − 1)/6`. -/
theorem twoStep_ge (p : ℕ) (hp : 1 ≤ p) : 7 * ((p : ℚ) - 1) / 6 ≤ twoStep p := by
  have h0 : hurwitzP p 0 = ((p : ℚ) - 1) / 24 := by simp [hurwitzP]
  have := hurwitzP_nonneg p 7 hp
  have := hurwitzP_nonneg p 12 hp
  have := hurwitzP_nonneg p 15 hp
  have := hurwitzP_nonneg p 16 hp
  have := hurwitzP_nonneg p 3 hp
  have := hurwitzP_nonneg p 4 hp
  rw [twoStep, eichlerSumP_four, eichlerSumP_one, h0]
  linarith

/-- **At 167 it is 240.** -/
theorem twoStep_167 : twoStep 167 = 240 := by
  unfold twoStep; decide +kernel

/-- **Below the bound, only 167**: for `5 ≤ p ≤ 206` with `p ≡ ±1 (mod 6)`, `twoStep p = 240` only at `p = 167`. -/
theorem twoStep_small :
    ∀ p ∈ (Finset.Icc 5 206).filter (fun p => p % 6 = 1 ∨ p % 6 = 5), p ≠ 167 → twoStep p ≠ 240 := by
  unfold twoStep; decide +kernel

/-- **The two-step count is 240 at exactly one prime level, 167.** -/
theorem twoStep_eq_240_iff (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : twoStep p = 240 ↔ p = 167 := by
  constructor
  · intro h
    by_contra hne
    have hle : p ≤ 206 := by
      by_contra hgt
      replace hgt := not_le.mp hgt
      have hb := twoStep_ge p (by omega)
      have : (207 : ℚ) ≤ p := by exact_mod_cast hgt
      linarith
    have h2 : p % 2 = 1 := by
      by_contra h0
      rcases Nat.Prime.eq_one_or_self_of_dvd hp 2 (by omega) with h | h <;> omega
    have h3 : p % 3 ≠ 0 := by
      intro h0
      rcases Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hmem : p ∈ (Finset.Icc 5 206).filter (fun p => p % 6 = 1 ∨ p % 6 = 5) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    exact twoStep_small p hmem hne h
  · rintro rfl; exact twoStep_167

/-- **The roots of `E₈` fix the level.** For every prime `p ≥ 5`, every definite quaternion algebra ramified exactly at `p` and
every maximal order, `6 tr B(2)² − 4h` is the number of roots of `E₈` exactly when `p = 167`. -/
theorem e8_roots_fix_the_level (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    6 * (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2)).trace : ℤ) : ℚ) -
      4 * (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) =
        (RH.Thesis.PackingE8.e8RootsDbl.card : ℚ) ↔ p = 167 := by
  rw [twoStep_eq_trace p h5 hdef Λ hΛ, RH.Thesis.Framework.Constants.roots_E8_card]
  exact twoStep_eq_240_iff p hp.out h5

/-- **The level of α's network.** The roots of `E₈` number 240; the count `6σ₂ − 4H` of the tree's `B₂(167)` is 240 and is the base
of α's digits; and among all prime levels `p ≥ 5`, Eichler's two-step count `6 tr B(2)² − 4h` is 240 only at 167. -/
theorem alpha_level :
    RH.Thesis.PackingE8.e8RootsDbl.card = 240 ∧
      6 * RH.Thesis.Framework.Constants.σ 2 - 4 * (RH.Thesis.Framework.Constants.H_167 : ℤ) = 240 ∧
      RH.AlphaNetwork.baseNet = 240 ∧ twoStep 167 = 240 ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → (twoStep p = 240 ↔ p = 167) :=
  ⟨RH.Thesis.Framework.Constants.roots_E8_card, RH.Thesis.Framework.Alpha.Ch6.D4_167_eq_roots_E8, RH.AlphaNetwork.baseNet_eq,
    twoStep_167, fun p hp h5 => twoStep_eq_240_iff p hp h5⟩

end RH.E8Level
