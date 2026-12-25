import Vendor.Whole.Dec24.LehmerClasses.ClassesEightyOne
import Vendor.Whole.Dec24.LehmerClasses.TauTwoEleven

/-!
# Lehmer for `τ` off three classes modulo `702100224000 = 2¹¹·3⁴·5³·7²·691`

`TauTwoEleven` sharpens `p ≡ −1 (mod 128)` to `p ≡ −1 (mod 2048)` (`tau_zero_mod2048`). With `p ≡ −1` modulo `81`, `125`,
`691` and `p ≡ 19, 31, 48 (mod 49)`, `τ(p) = 0` puts `p` in one of the classes
`171942911999, 415528703999, 702100223999 (mod 702100224000)` (`tau_zero_residual2048`). Their members below
`1117628927999` are the four composites `171942911999 = 29·367·631·25603`, `415528703999 = 41·10134846439`,
`702100223999 = 239·5347·549403`, `874043135999 = 11·5087·15619907`, and `1117628927999` is prime (`prime_1117628927999`,
a Lucas certificate: `1117628927999 − 1 = 2·11·48527·1046867`). So **Lehmer holds at every prime `p < 1117628927999`**
(`lehmer_lt_1117628927999`), and Lehmer's statement is the statement on the three classes (`lehmerTau_iff_residual2048`,
`LehmerOnResidualClasses2048`).

Under `WiltonSplit` (`TauTwentyThree`), `τ(p) = 0` also forces `p` to be a non-square mod 23 (`tau_zero_wilton2048`): 33
classes modulo `16148305152000 = 2¹¹·3⁴·5³·7²·23·691` (`InWiltonClasses2048`), and Lehmer's statement is the statement on
them (`lehmerTau_iff_wilton2048`). Their first prime is again `1117628927999`, a non-square mod 23.
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.Rank16Holonomy (tau)

attribute [local instance 2000] ZMod.decidableEq

/-! ## 1. The classes modulo `702100224000` -/

/-- The residue classes modulo `702100224000 = 2¹¹·3⁴·5³·7²·691` that hold every prime with `τ(p) = 0`. -/
def InResidualClasses2048 (p : ℕ) : Prop :=
  p % 702100224000 = 171942911999 ∨ p % 702100224000 = 415528703999 ∨ p % 702100224000 = 702100223999

/-- The Chinese remainder step: `14328576000 = 2¹¹·3⁴·5³·691 ∣ p + 1` and `p ≡ 19, 31, 48 (mod 49)` put `p` in the
classes. -/
theorem inResidualClasses2048_of_dvd {p k : ℕ} (hk : p + 1 = 2048 * 81 * 125 * 691 * k)
    (h49 : p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) : InResidualClasses2048 p := by
  have hkk : k = 49 * (k / 49) + k % 49 := (Nat.div_add_mod k 49).symm
  have hb : k % 49 < 49 := Nat.mod_lt _ (by norm_num)
  generalize k / 49 = a at hkk
  generalize k % 49 = b at hkk hb
  subst hkk
  unfold InResidualClasses2048
  interval_cases b <;> omega

/-- **`τ(p) = 0` puts `p` in one of three classes modulo `702100224000`.** -/
theorem tau_zero_residual2048 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InResidualClasses2048 p := by
  have h2048 : 2048 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod2048 hp h0) (by norm_num)
  have h81 : 81 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod81 hp h0) (by norm_num)
  have h125 : 125 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod125 hp h0) (by norm_num)
  have h691 : 691 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod691 hp h0) (by norm_num)
  have hM : 2048 * 81 * 125 * 691 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2048 h81)
        h125) h691
  obtain ⟨k, hk⟩ := hM
  exact inResidualClasses2048_of_dvd hk (tau_zero_mod49 hp h0)

/-- **Lehmer at every prime off the three classes modulo `702100224000`.** -/
theorem tau_ne_zero_of_not_inResidualClasses2048 {p : ℕ} (hp : p.Prime) (h : ¬ InResidualClasses2048 p) :
    tau p ≠ 0 :=
  fun h0 => h (tau_zero_residual2048 hp h0)

/-- The classes hold no prime below `1117628927999`. -/
theorem not_prime_of_inResidualClasses2048_lt {p : ℕ} (hc : InResidualClasses2048 p) (hlt : p < 1117628927999) :
    ¬ p.Prime := by
  have : p = 171942911999 ∨ p = 415528703999 ∨ p = 702100223999 ∨ p = 874043135999 := by
    unfold InResidualClasses2048 at hc
    omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [show (171942911999 : ℕ) = 29 * 5929065931 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (415528703999 : ℕ) = 41 * 10134846439 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (702100223999 : ℕ) = 239 * 2937657841 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (874043135999 : ℕ) = 11 * 79458466909 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)

theorem prime_1046867 : Nat.Prime 1046867 := by norm_num

/-- **`1117628927999` is prime**: Lucas with `11`, `1117628927999 − 1 = 2·11·48527·1046867`. -/
theorem prime_1117628927999 : Nat.Prime 1117628927999 := by
  refine lucas_primality 1117628927999 11 (by reduce_mod_char) ?_
  intro q hq hdvd
  have h : 1117628927999 - 1 = 2 * 11 * 48527 * 1046867 := by norm_num
  rw [h] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3]; reduce_mod_char; decide
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3]; reduce_mod_char; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h2]; reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1046867).1 h1]; reduce_mod_char; decide

theorem inResidualClasses2048_1117628927999 : InResidualClasses2048 1117628927999 := by
  unfold InResidualClasses2048
  norm_num

/-- **`1117628927999` is the first prime of the classes.** -/
theorem first_prime_of_residual2048 {p : ℕ} (hp : p.Prime) (hc : InResidualClasses2048 p) : 1117628927999 ≤ p := by
  by_contra hlt
  exact not_prime_of_inResidualClasses2048_lt hc (by omega) hp

/-- **Lehmer at every prime below `1117628927999`**, from the congruences alone. -/
theorem lehmer_lt_1117628927999 {p : ℕ} (hp : p.Prime) (hlt : p < 1117628927999) : tau p ≠ 0 :=
  tau_ne_zero_of_not_inResidualClasses2048 hp fun hc => not_prime_of_inResidualClasses2048_lt hc hlt hp

/-- The classes modulo `702100224000` lie in the classes modulo `43881264000`. -/
theorem inResidualClasses81_of_inResidualClasses2048 {p : ℕ} (hc : InResidualClasses2048 p) :
    InResidualClasses81 p := by
  unfold InResidualClasses2048 at hc
  unfold InResidualClasses81
  omega

/-! ## 2. The open part, named -/

/-- **Lehmer on the classes modulo `702100224000`**: `τ(p) ≠ 0` at every prime
`p ≡ 171942911999, 415528703999, 702100223999 (mod 702100224000)`; every such prime is at least `1117628927999`. -/
def LehmerOnResidualClasses2048 : Prop := ∀ p : ℕ, p.Prime → InResidualClasses2048 p → tau p ≠ 0

/-- **Lehmer's statement is the statement on the three classes modulo `702100224000`.** -/
theorem lehmerTau_iff_residual2048 : RH.PhaseIndependence.LehmerTau ↔ LehmerOnResidualClasses2048 := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InResidualClasses2048 p
    · exact h p hp hc
    · exact tau_ne_zero_of_not_inResidualClasses2048 hp hc

/-- **Lehmer from the classes past `1117628927999`.** -/
theorem lehmerTau_of_residual2048_ge
    (h : ∀ p : ℕ, p.Prime → 1117628927999 ≤ p → InResidualClasses2048 p → tau p ≠ 0) :
    RH.PhaseIndependence.LehmerTau :=
  lehmerTau_iff_residual2048.2 fun p hp hc => h p hp (first_prime_of_residual2048 hp hc) hc

/-- The named open parts are one statement. -/
theorem lehmerOnResidualClasses2048_iff : LehmerOnResidualClasses2048 ↔ LehmerOnResidualClasses81 :=
  lehmerTau_iff_residual2048.symm.trans lehmerTau_iff_residual81

/-! ## 3. Under Wilton -/

/-- The 33 classes modulo `16148305152000 = 2¹¹·3⁴·5³·7²·23·691`. -/
def InWiltonClasses2048 (p : ℕ) : Prop := InResidualClasses2048 p ∧ NonSquare23 p

/-- **Under `WiltonSplit`, `τ(p) = 0` puts `p` in the 33 classes modulo `16148305152000`.** -/
theorem tau_zero_wilton2048 (hW : WiltonSplit) {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InWiltonClasses2048 p :=
  ⟨tau_zero_residual2048 hp h0, (tau_zero_wilton hW hp h0).2⟩

/-- **Under `WiltonSplit`, Lehmer's statement is the statement on the 33 classes modulo `16148305152000`.** -/
theorem lehmerTau_iff_wilton2048 (hW : WiltonSplit) :
    RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime → InWiltonClasses2048 p → tau p ≠ 0 := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InWiltonClasses2048 p
    · exact h p hp hc
    · exact fun h0 => hc (tau_zero_wilton2048 hW hp h0)

theorem inWiltonClasses2048_1117628927999 : InWiltonClasses2048 1117628927999 := by
  unfold InWiltonClasses2048 InResidualClasses2048 NonSquare23
  norm_num

end RH.LehmerClasses
