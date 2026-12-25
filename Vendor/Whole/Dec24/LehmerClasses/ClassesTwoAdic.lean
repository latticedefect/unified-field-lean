import Vendor.Whole.Dec24.LehmerClasses.ClassesFortyNine
import Vendor.Whole.Dec24.LehmerClasses.TauTwoAdic

/-!
# Lehmer for `τ` at every prime off three residue classes modulo `2925417600 = 2⁷·3³·5²·7²·691`

`TauTwoAdic` adds `p ≡ −1 (mod 128)` (`tau_zero_mod128`) to `p ≡ −1` modulo `27`, `25`, `691` and
`p ≡ 19, 31, 48 (mod 49)` (`ClassesFortyNine`). So `τ(p) = 0` puts `p` in one of the classes
`119404799, 2268691199, 2925417599 (mod 2925417600)` (`tau_zero_residual`). Below `5970239999`, the first prime of
those classes (`prime_5970239999`, `first_prime_of_residual`), they hold no prime, so **Lehmer holds at every prime
`p < 5970239999`** (`lehmer_lt_5970239999`), with no `τ` computed. Lehmer's statement is the statement on the three
classes (`lehmerTau_iff_residual`); `LehmerOnResidualClasses` is its open part, named.
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.Rank16Holonomy (tau)

/-- The residue classes modulo `2925417600 = 2⁷·3³·5²·7²·691` that hold every prime with `τ(p) = 0`. -/
def InResidualClasses (p : ℕ) : Prop :=
  p % 2925417600 = 119404799 ∨ p % 2925417600 = 2268691199 ∨ p % 2925417600 = 2925417599

/-- The Chinese remainder step: `59702400 = 2⁷·27·25·691 ∣ p + 1` and `p ≡ 19, 31, 48 (mod 49)` put `p` in the
classes. -/
theorem inResidualClasses_of_dvd {p k : ℕ} (hk : p + 1 = 128 * 27 * 25 * 691 * k)
    (h49 : p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) : InResidualClasses p := by
  have hkk : k = 49 * (k / 49) + k % 49 := (Nat.div_add_mod k 49).symm
  have hb : k % 49 < 49 := Nat.mod_lt _ (by norm_num)
  generalize k / 49 = a at hkk
  generalize k % 49 = b at hkk hb
  subst hkk
  unfold InResidualClasses
  interval_cases b <;> omega

/-- **`τ(p) = 0` puts `p` in one of three classes modulo `2925417600`.** -/
theorem tau_zero_residual {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InResidualClasses p := by
  have h128 : 128 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod128 hp h0) (by norm_num)
  have h27 : 27 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod27 hp h0) (by norm_num)
  have h25 : 25 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod25 hp h0) (by norm_num)
  have h691 : 691 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod691 hp h0) (by norm_num)
  have hM : 128 * 27 * 25 * 691 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h128 h27) h25)
      h691
  obtain ⟨k, hk⟩ := hM
  exact inResidualClasses_of_dvd hk (tau_zero_mod49 hp h0)

/-- **Lehmer at every prime off the three classes modulo `2925417600`.** -/
theorem tau_ne_zero_of_not_inResidualClasses {p : ℕ} (hp : p.Prime) (h : ¬ InResidualClasses p) : tau p ≠ 0 :=
  fun h0 => h (tau_zero_residual hp h0)

/-- The classes hold no prime below `5970239999`. -/
theorem not_prime_of_inResidualClasses_lt {p : ℕ} (hc : InResidualClasses p) (hlt : p < 5970239999) :
    ¬ p.Prime := by
  have : p = 119404799 ∨ p = 2268691199 ∨ p = 2925417599 ∨ p = 3044822399 ∨ p = 5194108799 ∨
      p = 5850835199 := by
    unfold InResidualClasses at hc
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 200000 in
theorem prime_5970239999 : Nat.Prime 5970239999 := by norm_num

theorem inResidualClasses_5970239999 : InResidualClasses 5970239999 := by
  unfold InResidualClasses
  norm_num

/-- **`5970239999` is the first prime of the classes.** -/
theorem first_prime_of_residual {p : ℕ} (hp : p.Prime) (hc : InResidualClasses p) : 5970239999 ≤ p := by
  by_contra hlt
  exact not_prime_of_inResidualClasses_lt hc (by omega) hp

/-- **Lehmer at every prime below `5970239999`**, from the congruences alone. -/
theorem lehmer_lt_5970239999 {p : ℕ} (hp : p.Prime) (hlt : p < 5970239999) : tau p ≠ 0 :=
  tau_ne_zero_of_not_inResidualClasses hp fun hc => not_prime_of_inResidualClasses_lt hc hlt hp

/-- The classes modulo `2925417600` lie in the classes modulo `22854825`. -/
theorem inClasses49_of_inResidualClasses {p : ℕ} (hc : InResidualClasses p) : InClasses49 p := by
  unfold InResidualClasses at hc
  unfold InClasses49
  omega

/-! ## The open part, named -/

/-- **Lehmer on the residual classes**: `τ(p) ≠ 0` at every prime
`p ≡ 119404799, 2268691199, 2925417599 (mod 2925417600)`; every such prime is at least `5970239999`. -/
def LehmerOnResidualClasses : Prop := ∀ p : ℕ, p.Prime → InResidualClasses p → tau p ≠ 0

/-- **Lehmer's statement is the statement on the three residual classes.** -/
theorem lehmerTau_iff_residual : RH.PhaseIndependence.LehmerTau ↔ LehmerOnResidualClasses := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InResidualClasses p
    · exact h p hp hc
    · exact tau_ne_zero_of_not_inResidualClasses hp hc

/-- **Lehmer from the residual classes past `5970239999`.** -/
theorem lehmerTau_of_residual_ge
    (h : ∀ p : ℕ, p.Prime → 5970239999 ≤ p → InResidualClasses p → tau p ≠ 0) :
    RH.PhaseIndependence.LehmerTau :=
  lehmerTau_iff_residual.2 fun p hp hc => h p hp (first_prime_of_residual hp hc) hc

/-- The named open parts are one statement. -/
theorem lehmerOnResidualClasses_iff_open : LehmerOnResidualClasses ↔ LehmerOpen :=
  lehmerTau_iff_residual.symm.trans lehmerTau_iff_open

end RH.LehmerClasses
