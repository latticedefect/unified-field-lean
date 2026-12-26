import Vendor.Whole.Dec24.LehmerClasses.ClassesThreeSeven
import Vendor.Whole.Dec24.LehmerClasses.TauKolberg

/-!
# Lehmer for `τ` off three classes modulo `151653648384000 = 2¹⁴·3⁷·5³·7²·691`

`kolberg705` (`TauKolberg`) closes `Kolberg705`, so **`τ(p) = 0` forces `p ≡ −1 (mod 2¹⁴)`** (`tau_zero_mod16384`,
from `tau_zero_mod16384_of_kolberg`). With `p ≡ −1` modulo `2187`, `125`, `691` and `p ≡ 19, 31, 48 (mod 49)`,
`τ(p) = 0` puts `p` in one of the classes `92849172479999, 148558675967999, 151653648383999 (mod 151653648384000)`
(`tau_zero_residual16384`); each lies over a class modulo `18956706048000` of `ClassesThreeSeven`. Their six members
below `396156469247999` are composite (`not_prime_of_inResidualClasses16384_lt`, each by a factor), and
`396156469247999` is prime (`prime_396156469247999`, a Lucas certificate with witness `11`:
`396156469247999 − 1 = 2·2044673·96875263`). So **Lehmer holds at every prime `p < 396156469247999`**
(`lehmer_lt_396156469247999`), and Lehmer's statement is the statement on the three classes
(`lehmerTau_iff_residual16384`, `LehmerOnResidualClasses16384`).
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.Rank16Holonomy (tau)

attribute [local instance 2000] ZMod.decidableEq

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 2¹⁴)`.** -/
theorem tau_zero_mod16384 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : p % 16384 = 16383 :=
  tau_zero_mod16384_of_kolberg kolberg705 hp h0

/-- The residue classes modulo `151653648384000 = 2¹⁴·3⁷·5³·7²·691` that hold every prime with `τ(p) = 0`. -/
def InResidualClasses16384 (p : ℕ) : Prop :=
  p % 151653648384000 = 92849172479999 ∨ p % 151653648384000 = 148558675967999 ∨
    p % 151653648384000 = 151653648383999

/-- The Chinese remainder step: `3094972416000 = 2¹⁴·3⁷·5³·691 ∣ p + 1` and `p ≡ 19, 31, 48 (mod 49)` put `p` in the
classes. -/
theorem inResidualClasses16384_of_dvd {p k : ℕ} (hk : p + 1 = 16384 * 2187 * 125 * 691 * k)
    (h49 : p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) : InResidualClasses16384 p := by
  have hkk : k = 49 * (k / 49) + k % 49 := (Nat.div_add_mod k 49).symm
  have hb : k % 49 < 49 := Nat.mod_lt _ (by norm_num)
  generalize k / 49 = a at hkk
  generalize k % 49 = b at hkk hb
  subst hkk
  unfold InResidualClasses16384
  interval_cases b <;> omega

/-- **`τ(p) = 0` puts `p` in one of three classes modulo `151653648384000`.** -/
theorem tau_zero_residual16384 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InResidualClasses16384 p := by
  have h16384 : 16384 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod16384 hp h0) (by norm_num)
  have h2187 : 2187 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod2187 hp h0) (by norm_num)
  have h125 : 125 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod125 hp h0) (by norm_num)
  have h691 : 691 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod691 hp h0) (by norm_num)
  have hM : 16384 * 2187 * 125 * 691 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h16384 h2187)
        h125) h691
  obtain ⟨k, hk⟩ := hM
  exact inResidualClasses16384_of_dvd hk (tau_zero_mod49 hp h0)

/-- **Lehmer at every prime off the three classes modulo `151653648384000`.** -/
theorem tau_ne_zero_of_not_inResidualClasses16384 {p : ℕ} (hp : p.Prime) (h : ¬ InResidualClasses16384 p) :
    tau p ≠ 0 :=
  fun h0 => h (tau_zero_residual16384 hp h0)

/-- The classes hold no prime below `396156469247999`. -/
theorem not_prime_of_inResidualClasses16384_lt {p : ℕ} (hc : InResidualClasses16384 p)
    (hlt : p < 396156469247999) : ¬ p.Prime := by
  have : p = 92849172479999 ∨ p = 148558675967999 ∨ p = 151653648383999 ∨ p = 244502820863999 ∨
      p = 300212324351999 ∨ p = 303307296767999 := by
    unfold InResidualClasses16384 at hc
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (92849172479999 : ℕ) = 13 * 7142244036923 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (148558675967999 : ℕ) = 11 * 13505334178909 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (151653648383999 : ℕ) = 1249 * 121420054751 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (244502820863999 : ℕ) = 29 * 8431131753931 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (300212324351999 : ℕ) = 73 * 4112497593863 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (303307296767999 : ℕ) = 79 * 3839332870481 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)

theorem prime_2044673 : Nat.Prime 2044673 := by norm_num

theorem prime_96875263 : Nat.Prime 96875263 := by norm_num

/-- **`396156469247999` is prime**: Lucas with `11`, `396156469247999 − 1 = 2 · 2044673 · 96875263`. -/
theorem prime_396156469247999 : Nat.Prime 396156469247999 := by
  refine lucas_primality 396156469247999 11 (by reduce_mod_char) ?_
  intro q hq hdvd
  have h : 396156469247999 - 1 = 2 * 2044673 * 96875263 := by norm_num
  rw [h] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h2]; reduce_mod_char; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq prime_2044673).1 h2]; reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_96875263).1 h1]; reduce_mod_char; decide

theorem inResidualClasses16384_396156469247999 : InResidualClasses16384 396156469247999 := by
  unfold InResidualClasses16384
  norm_num

/-- **`396156469247999` is the first prime of the classes.** -/
theorem first_prime_of_residual16384 {p : ℕ} (hp : p.Prime) (hc : InResidualClasses16384 p) :
    396156469247999 ≤ p := by
  by_contra hlt
  exact not_prime_of_inResidualClasses16384_lt hc (by omega) hp

/-- **Lehmer at every prime below `396156469247999`**, from the congruences alone. -/
theorem lehmer_lt_396156469247999 {p : ℕ} (hp : p.Prime) (hlt : p < 396156469247999) : tau p ≠ 0 :=
  tau_ne_zero_of_not_inResidualClasses16384 hp fun hc => not_prime_of_inResidualClasses16384_lt hc hlt hp

/-- The classes modulo `151653648384000` lie in the classes modulo `18956706048000`. -/
theorem inResidualClasses2187_of_inResidualClasses16384 {p : ℕ} (hc : InResidualClasses16384 p) :
    InResidualClasses2187 p := by
  unfold InResidualClasses16384 at hc
  unfold InResidualClasses2187
  omega

/-! ## The open part, named -/

/-- **Lehmer on the classes modulo `151653648384000`**: `τ(p) ≠ 0` at every prime
`p ≡ 92849172479999, 148558675967999, 151653648383999 (mod 151653648384000)`; every such prime is at least
`396156469247999`. -/
def LehmerOnResidualClasses16384 : Prop := ∀ p : ℕ, p.Prime → InResidualClasses16384 p → tau p ≠ 0

/-- **Lehmer's statement is the statement on the three classes modulo `151653648384000`.** -/
theorem lehmerTau_iff_residual16384 : RH.PhaseIndependence.LehmerTau ↔ LehmerOnResidualClasses16384 := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InResidualClasses16384 p
    · exact h p hp hc
    · exact tau_ne_zero_of_not_inResidualClasses16384 hp hc

/-- **Lehmer from the classes past `396156469247999`.** -/
theorem lehmerTau_of_residual16384_ge
    (h : ∀ p : ℕ, p.Prime → 396156469247999 ≤ p → InResidualClasses16384 p → tau p ≠ 0) :
    RH.PhaseIndependence.LehmerTau :=
  lehmerTau_iff_residual16384.2 fun p hp hc => h p hp (first_prime_of_residual16384 hp hc) hc

/-- The named open parts are one statement. -/
theorem lehmerOnResidualClasses16384_iff : LehmerOnResidualClasses16384 ↔ LehmerOnResidualClasses2187 :=
  lehmerTau_iff_residual16384.symm.trans lehmerTau_iff_residual2187

end RH.LehmerClasses
