import Vendor.Whole.Dec24.LehmerClasses.Classes
import Vendor.Whole.Dec24.LehmerClasses.TauFortyNine

/-!
# Lehmer for `τ` at every prime off three residue classes modulo `22854825 = 3³·5²·7²·691`

`TauFortyNine` sharpens the class `p ≡ 3, 5, 6 (mod 7)` to `p ≡ 19, 31, 48 (mod 49)` (`tau_zero_mod49`). With
`p ≡ −1` modulo `27`, `25` and `691` (`Classes`), `τ(p) = 0` puts `p` in one of the classes
`5130674, 6063524, 22854824 (mod 22854825)` (`tau_zero_classes49`). Below `74627999`, the first prime of those classes
(`prime_74627999`, `first_prime_of_classes49`), they hold no prime, so **Lehmer holds at every prime `p < 74627999`**
(`lehmer_lt_74627999`), with no `τ` computed. Lehmer's statement is the statement on the three classes
(`lehmerTau_iff_open`); `LehmerOpen` is its open part, named.
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.Rank16Holonomy (tau)

/-- **`τ(p) = 0` forces `p ≡ 19, 31, 48 (mod 49)`.** -/
theorem tau_zero_mod49 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48 :=
  tau_zero_mod49_of_mod7 hp h0 (tau_zero_mod7 hp h0)

/-- The residue classes modulo `22854825 = 3³·5²·7²·691` that hold every prime with `τ(p) = 0`. -/
def InClasses49 (p : ℕ) : Prop :=
  p % 22854825 = 5130674 ∨ p % 22854825 = 6063524 ∨ p % 22854825 = 22854824

/-- The Chinese remainder step: `466425 = 27·25·691 ∣ p + 1` and `p ≡ 19, 31, 48 (mod 49)` put `p` in the classes. -/
theorem inClasses49_of_dvd {p k : ℕ} (hk : p + 1 = 27 * 25 * 691 * k)
    (h49 : p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) : InClasses49 p := by
  have hkk : k = 49 * (k / 49) + k % 49 := (Nat.div_add_mod k 49).symm
  have hb : k % 49 < 49 := Nat.mod_lt _ (by norm_num)
  generalize k / 49 = a at hkk
  generalize k % 49 = b at hkk hb
  subst hkk
  unfold InClasses49
  interval_cases b <;> omega

/-- **`τ(p) = 0` puts `p` in one of three classes modulo `22854825`.** -/
theorem tau_zero_classes49 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InClasses49 p := by
  have h27 : 27 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod27 hp h0) (by norm_num)
  have h25 : 25 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod25 hp h0) (by norm_num)
  have h691 : 691 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod691 hp h0) (by norm_num)
  have hM : 27 * 25 * 691 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h27 h25) h691
  obtain ⟨k, hk⟩ := hM
  exact inClasses49_of_dvd hk (tau_zero_mod49 hp h0)

/-- **Lehmer at every prime off the three classes modulo `22854825`.** -/
theorem tau_ne_zero_of_not_inClasses49 {p : ℕ} (hp : p.Prime) (h : ¬ InClasses49 p) : tau p ≠ 0 :=
  fun h0 => h (tau_zero_classes49 hp h0)

/-- The classes hold no prime below `74627999`. -/
theorem not_prime_of_inClasses49_lt {p : ℕ} (hc : InClasses49 p) (hlt : p < 74627999) : ¬ p.Prime := by
  have : p = 5130674 ∨ p = 6063524 ∨ p = 22854824 ∨ p = 27985499 ∨ p = 28918349 ∨ p = 45709649 ∨
      p = 50840324 ∨ p = 51773174 ∨ p = 68564474 ∨ p = 73695149 := by
    unfold InClasses49 at hc
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem prime_74627999 : Nat.Prime 74627999 := by norm_num

theorem inClasses49_74627999 : InClasses49 74627999 := by
  unfold InClasses49
  norm_num

/-- **`74627999` is the first prime of the classes.** -/
theorem first_prime_of_classes49 {p : ℕ} (hp : p.Prime) (hc : InClasses49 p) : 74627999 ≤ p := by
  by_contra hlt
  exact not_prime_of_inClasses49_lt hc (by omega) hp

/-- **Lehmer at every prime below `74627999`**, from the congruences alone. -/
theorem lehmer_lt_74627999 {p : ℕ} (hp : p.Prime) (hlt : p < 74627999) : tau p ≠ 0 :=
  tau_ne_zero_of_not_inClasses49 hp fun hc => not_prime_of_inClasses49_lt hc hlt hp

/-- The classes modulo `22854825` lie in the classes modulo `3264975`. -/
theorem inClasses_of_inClasses49 {p : ℕ} (hc : InClasses49 p) : InClasses p := by
  unfold InClasses49 at hc
  unfold InClasses
  omega

/-! ## The open part, named -/

/-- **Lehmer on the classes left open**: `τ(p) ≠ 0` at every prime `p ≡ 5130674, 6063524, 22854824 (mod 22854825)`;
every such prime is at least `74627999`. -/
def LehmerOpen : Prop := ∀ p : ℕ, p.Prime → InClasses49 p → tau p ≠ 0

/-- **Lehmer's statement is the statement on the three classes modulo `22854825`.** -/
theorem lehmerTau_iff_open : RH.PhaseIndependence.LehmerTau ↔ LehmerOpen := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InClasses49 p
    · exact h p hp hc
    · exact tau_ne_zero_of_not_inClasses49 hp hc

/-- **Lehmer from the classes past `74627999`.** -/
theorem lehmerTau_of_open_ge
    (h : ∀ p : ℕ, p.Prime → 74627999 ≤ p → InClasses49 p → tau p ≠ 0) : RH.PhaseIndependence.LehmerTau :=
  lehmerTau_iff_open.2 fun p hp hc => h p hp (first_prime_of_classes49 hp hc) hc

/-- The two named open parts are one statement. -/
theorem lehmerOpen_iff_classes : LehmerOpen ↔ LehmerOnClasses :=
  lehmerTau_iff_open.symm.trans lehmerTau_iff_classes

end RH.LehmerClasses
