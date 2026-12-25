import Vendor.Whole.Dec24.LehmerClasses.ClassesTwoEleven
import Vendor.Whole.Dec24.LehmerClasses.TauThreeSeven

/-!
# Lehmer for `τ` off three classes modulo `18956706048000 = 2¹¹·3⁷·5³·7²·691`

`TauThreeSeven` sharpens `p ≡ −1 (mod 81)` to `p ≡ −1 (mod 2187)` (`tau_zero_mod2187`). With `p ≡ −1` modulo `2048`,
`125`, `691` and `p ≡ 19, 31, 48 (mod 49)`, `τ(p) = 0` puts `p` in one of the classes
`15861733631999, 17022348287999, 18956706047999 (mod 18956706048000)` (`tau_zero_residual2187`). Their 17 members below
`113740236287999` are composite (`not_prime_of_inResidualClasses2187_lt`, each by a factor), and `113740236287999` is prime
(`prime_113740236287999`, a Lucas certificate: `113740236287999 − 1 = 2·31·421·4357529549`, `4357529549 − 1 = 2²·83·13125089`,
`13125089 − 1 = 2⁵·17·23·1049`). So **Lehmer holds at every prime `p < 113740236287999`** (`lehmer_lt_113740236287999`), and Lehmer's
statement is the statement on the three classes (`lehmerTau_iff_residual2187`, `LehmerOnResidualClasses2187`). Under
`WiltonSplit` it is the statement on the 33 classes modulo `436004239104000` that are non-squares mod 23
(`lehmerTau_iff_wilton2187`); their first prime is again `113740236287999`, a non-square mod 23.
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.Rank16Holonomy (tau)

attribute [local instance 2000] ZMod.decidableEq

/-- The residue classes modulo `18956706048000 = 2¹¹·3⁷·5³·7²·691` that hold every prime with `τ(p) = 0`. -/
def InResidualClasses2187 (p : ℕ) : Prop :=
  p % 18956706048000 = 15861733631999 ∨ p % 18956706048000 = 17022348287999 ∨ p % 18956706048000 = 18956706047999

/-- The Chinese remainder step: `386871552000 = 2¹¹·3⁷·5³·691 ∣ p + 1` and `p ≡ 19, 31, 48 (mod 49)` put `p` in the
classes. -/
theorem inResidualClasses2187_of_dvd {p k : ℕ} (hk : p + 1 = 2048 * 2187 * 125 * 691 * k)
    (h49 : p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) : InResidualClasses2187 p := by
  have hkk : k = 49 * (k / 49) + k % 49 := (Nat.div_add_mod k 49).symm
  have hb : k % 49 < 49 := Nat.mod_lt _ (by norm_num)
  generalize k / 49 = a at hkk
  generalize k % 49 = b at hkk hb
  subst hkk
  unfold InResidualClasses2187
  interval_cases b <;> omega

/-- **`τ(p) = 0` puts `p` in one of three classes modulo `18956706048000`.** -/
theorem tau_zero_residual2187 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InResidualClasses2187 p := by
  have h2048 : 2048 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod2048 hp h0) (by norm_num)
  have h2187 : 2187 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod2187 hp h0) (by norm_num)
  have h125 : 125 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod125 hp h0) (by norm_num)
  have h691 : 691 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod691 hp h0) (by norm_num)
  have hM : 2048 * 2187 * 125 * 691 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2048 h2187)
        h125) h691
  obtain ⟨k, hk⟩ := hM
  exact inResidualClasses2187_of_dvd hk (tau_zero_mod49 hp h0)

/-- **Lehmer at every prime off the three classes modulo `18956706048000`.** -/
theorem tau_ne_zero_of_not_inResidualClasses2187 {p : ℕ} (hp : p.Prime) (h : ¬ InResidualClasses2187 p) :
    tau p ≠ 0 :=
  fun h0 => h (tau_zero_residual2187 hp h0)

/-- The classes hold no prime below `113740236287999`. -/
theorem not_prime_of_inResidualClasses2187_lt {p : ℕ} (hc : InResidualClasses2187 p) (hlt : p < 113740236287999) :
    ¬ p.Prime := by
  have : p = 15861733631999 ∨ p = 17022348287999 ∨ p = 18956706047999 ∨ p = 34818439679999 ∨ p = 35979054335999 ∨ p = 37913412095999 ∨ p = 53775145727999 ∨ p = 54935760383999 ∨ p = 56870118143999 ∨ p = 72731851775999 ∨ p = 73892466431999 ∨ p = 75826824191999 ∨ p = 91688557823999 ∨ p = 92849172479999 ∨ p = 94783530239999 ∨ p = 110645263871999 ∨ p = 111805878527999 := by
    unfold InResidualClasses2187 at hc
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (15861733631999 : ℕ) = 563 * 28173594373 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (17022348287999 : ℕ) = 653 * 26067914683 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (18956706047999 : ℕ) = 3463 * 5474070473 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (34818439679999 : ℕ) = 83 * 419499273253 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (35979054335999 : ℕ) = 71 * 506747244169 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (37913412095999 : ℕ) = 11 * 3446673826909 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (53775145727999 : ℕ) = 29 * 1854315369931 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (54935760383999 : ℕ) = 11 * 4994160034909 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (56870118143999 : ℕ) = 31 * 1834519940129 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (72731851775999 : ℕ) = 13 * 5594757828923 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (73892466431999 : ℕ) = 223 * 331356351713 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (75826824191999 : ℕ) = 43 * 1763414516093 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (91688557823999 : ℕ) = 62989 * 1455628091 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (92849172479999 : ℕ) = 13 * 7142244036923 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (94783530239999 : ℕ) = 23 * 4121023053913 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (110645263871999 : ℕ) = 17 * 6508544933647 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (111805878527999 : ℕ) = 2129 * 52515678031 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)

theorem prime_13125089 : Nat.Prime 13125089 := by norm_num

/-- `4357529549` is prime: Lucas with `2`, `4357529549 − 1 = 2² · 83 · 13125089`. -/
theorem prime_4357529549 : Nat.Prime 4357529549 := by
  refine lucas_primality 4357529549 2 (by reduce_mod_char) ?_
  intro q hq hdvd
  have h : 4357529549 - 1 = 2 ^ 2 * 83 * 13125089 := by norm_num
  rw [h] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h2)]; reduce_mod_char; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h2]; reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_13125089).1 h1]; reduce_mod_char; decide

/-- **`113740236287999` is prime**: Lucas with `17`, `113740236287999 − 1 = 2 · 31 · 421 · 4357529549`. -/
theorem prime_113740236287999 : Nat.Prime 113740236287999 := by
  refine lucas_primality 113740236287999 17 (by reduce_mod_char) ?_
  intro q hq hdvd
  have h : 113740236287999 - 1 = 2 * 31 * 421 * 4357529549 := by norm_num
  rw [h] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3]; reduce_mod_char; decide
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3]; reduce_mod_char; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h2]; reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_4357529549).1 h1]; reduce_mod_char; decide

theorem inResidualClasses2187_113740236287999 : InResidualClasses2187 113740236287999 := by
  unfold InResidualClasses2187
  norm_num

/-- **`113740236287999` is the first prime of the classes.** -/
theorem first_prime_of_residual2187 {p : ℕ} (hp : p.Prime) (hc : InResidualClasses2187 p) : 113740236287999 ≤ p := by
  by_contra hlt
  exact not_prime_of_inResidualClasses2187_lt hc (by omega) hp

/-- **Lehmer at every prime below `113740236287999`**, from the congruences alone. -/
theorem lehmer_lt_113740236287999 {p : ℕ} (hp : p.Prime) (hlt : p < 113740236287999) : tau p ≠ 0 :=
  tau_ne_zero_of_not_inResidualClasses2187 hp fun hc => not_prime_of_inResidualClasses2187_lt hc hlt hp

/-- The classes modulo `18956706048000` lie in the classes modulo `702100224000`. -/
theorem inResidualClasses2048_of_inResidualClasses2187 {p : ℕ} (hc : InResidualClasses2187 p) :
    InResidualClasses2048 p := by
  unfold InResidualClasses2187 at hc
  unfold InResidualClasses2048
  omega

/-! ## The open part, named -/

/-- **Lehmer on the classes modulo `18956706048000`**: `τ(p) ≠ 0` at every prime
`p ≡ 15861733631999, 17022348287999, 18956706047999 (mod 18956706048000)`; every such prime is at least `113740236287999`. -/
def LehmerOnResidualClasses2187 : Prop := ∀ p : ℕ, p.Prime → InResidualClasses2187 p → tau p ≠ 0

/-- **Lehmer's statement is the statement on the three classes modulo `18956706048000`.** -/
theorem lehmerTau_iff_residual2187 : RH.PhaseIndependence.LehmerTau ↔ LehmerOnResidualClasses2187 := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InResidualClasses2187 p
    · exact h p hp hc
    · exact tau_ne_zero_of_not_inResidualClasses2187 hp hc

/-- **Lehmer from the classes past `113740236287999`.** -/
theorem lehmerTau_of_residual2187_ge
    (h : ∀ p : ℕ, p.Prime → 113740236287999 ≤ p → InResidualClasses2187 p → tau p ≠ 0) :
    RH.PhaseIndependence.LehmerTau :=
  lehmerTau_iff_residual2187.2 fun p hp hc => h p hp (first_prime_of_residual2187 hp hc) hc

/-- The named open parts are one statement. -/
theorem lehmerOnResidualClasses2187_iff : LehmerOnResidualClasses2187 ↔ LehmerOnResidualClasses2048 :=
  lehmerTau_iff_residual2187.symm.trans lehmerTau_iff_residual2048

/-! ## Under Wilton -/

/-- The 33 classes modulo `436004239104000 = 2¹¹·3⁷·5³·7²·23·691`. -/
def InWiltonClasses2187 (p : ℕ) : Prop := InResidualClasses2187 p ∧ NonSquare23 p

/-- **Under `WiltonSplit`, `τ(p) = 0` puts `p` in the 33 classes modulo `436004239104000`.** -/
theorem tau_zero_wilton2187 (hW : WiltonSplit) {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InWiltonClasses2187 p :=
  ⟨tau_zero_residual2187 hp h0, (tau_zero_wilton hW hp h0).2⟩

/-- **Under `WiltonSplit`, Lehmer's statement is the statement on the 33 classes modulo `436004239104000`.** -/
theorem lehmerTau_iff_wilton2187 (hW : WiltonSplit) :
    RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime → InWiltonClasses2187 p → tau p ≠ 0 := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InWiltonClasses2187 p
    · exact h p hp hc
    · exact fun h0 => hc (tau_zero_wilton2187 hW hp h0)

theorem inWiltonClasses2187_113740236287999 : InWiltonClasses2187 113740236287999 := by
  unfold InWiltonClasses2187 InResidualClasses2187 NonSquare23
  norm_num

end RH.LehmerClasses
