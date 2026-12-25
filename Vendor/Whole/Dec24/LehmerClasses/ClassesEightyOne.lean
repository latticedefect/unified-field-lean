import Vendor.Whole.Dec24.LehmerClasses.ClassesTwoAdic
import Vendor.Whole.Dec24.LehmerClasses.TauEightyOne
import Vendor.Whole.Dec24.LehmerClasses.TauTwentyThree

/-!
# Lehmer for `τ` off three classes modulo `43881264000 = 2⁷·3⁴·5³·7²·691`, and off 33 classes modulo
`1009269072000 = 2⁷·3⁴·5³·7²·23·691` under Wilton

`TauEightyOne` and `TauOneTwentyFive` add `p ≡ −1 (mod 81)` (`tau_zero_mod81`) and `p ≡ −1 (mod 125)`
(`tau_zero_mod125`) to `p ≡ −1 (mod 128)`, `p ≡ −1 (mod 691)` and `p ≡ 19, 31, 48 (mod 49)`. So `τ(p) = 0` puts `p` in
one of the classes `20597327999, 40299119999, 43881263999 (mod 43881264000)` (`tau_zero_residual81`). The only member
of those classes below `40299119999` is `20597327999 = 68239 · 301841`, and `40299119999` is prime (`prime_40299119999`,
a Lucas certificate: `40299119999 − 1 = 2 · 20149559999`, `20149559999 − 1 = 2 · 23 · 419 · 1045427`). So **Lehmer holds
at every prime `p < 40299119999`** (`lehmer_lt_40299119999`), and Lehmer's statement is the statement on the three
classes (`lehmerTau_iff_residual81`, `LehmerOnResidualClasses81`).

Under `WiltonSplit` (`a(p) ∈ {2, −1}` at the split primes of `ℚ(√−23)`, `TauTwentyThree`), `τ(p) = 0` also forces `p`
to be a non-square mod 23 (`tau_zero_wilton`), which leaves 33 classes modulo `1009269072000` (`InWiltonClasses`).
Their first prime is `175525055999` (`prime_175525055999`), so under `WiltonSplit` Lehmer holds at every prime
`p < 175525055999` (`lehmer_lt_175525055999_of_wiltonSplit`), and Lehmer's statement is the statement on the 33 classes
(`lehmerTau_iff_wilton`).
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.Rank16Holonomy (tau)

attribute [local instance 2000] ZMod.decidableEq

/-! ## 1. The classes modulo `43881264000` -/

/-- The residue classes modulo `43881264000 = 2⁷·3⁴·5³·7²·691` that hold every prime with `τ(p) = 0`. -/
def InResidualClasses81 (p : ℕ) : Prop :=
  p % 43881264000 = 20597327999 ∨ p % 43881264000 = 40299119999 ∨ p % 43881264000 = 43881263999

/-- The Chinese remainder step: `895536000 = 2⁷·3⁴·5³·691 ∣ p + 1` and `p ≡ 19, 31, 48 (mod 49)` put `p` in the
classes. -/
theorem inResidualClasses81_of_dvd {p k : ℕ} (hk : p + 1 = 128 * 81 * 125 * 691 * k)
    (h49 : p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) : InResidualClasses81 p := by
  have hkk : k = 49 * (k / 49) + k % 49 := (Nat.div_add_mod k 49).symm
  have hb : k % 49 < 49 := Nat.mod_lt _ (by norm_num)
  generalize k / 49 = a at hkk
  generalize k % 49 = b at hkk hb
  subst hkk
  unfold InResidualClasses81
  interval_cases b <;> omega

/-- **`τ(p) = 0` puts `p` in one of three classes modulo `43881264000`.** -/
theorem tau_zero_residual81 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InResidualClasses81 p := by
  have h128 : 128 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod128 hp h0) (by norm_num)
  have h81 : 81 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod81 hp h0) (by norm_num)
  have h125 : 125 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod125 hp h0) (by norm_num)
  have h691 : 691 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod691 hp h0) (by norm_num)
  have hM : 128 * 81 * 125 * 691 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h128 h81) h125)
      h691
  obtain ⟨k, hk⟩ := hM
  exact inResidualClasses81_of_dvd hk (tau_zero_mod49 hp h0)

/-- **Lehmer at every prime off the three classes modulo `43881264000`.** -/
theorem tau_ne_zero_of_not_inResidualClasses81 {p : ℕ} (hp : p.Prime) (h : ¬ InResidualClasses81 p) : tau p ≠ 0 :=
  fun h0 => h (tau_zero_residual81 hp h0)

/-- The classes hold no prime below `40299119999`: their one member there is `20597327999 = 68239 · 301841`. -/
theorem not_prime_of_inResidualClasses81_lt {p : ℕ} (hc : InResidualClasses81 p) (hlt : p < 40299119999) :
    ¬ p.Prime := by
  have : p = 20597327999 := by
    unfold InResidualClasses81 at hc
    omega
  subst this
  rw [show (20597327999 : ℕ) = 68239 * 301841 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

theorem prime_1045427 : Nat.Prime 1045427 := by norm_num

/-- `20149559999` is prime: Lucas with `7`, `20149559999 − 1 = 2 · 23 · 419 · 1045427`. -/
theorem prime_20149559999 : Nat.Prime 20149559999 := by
  refine lucas_primality 20149559999 7 (by reduce_mod_char) ?_
  intro q hq hdvd
  have h : 20149559999 - 1 = 2 * 23 * 419 * 1045427 := by norm_num
  rw [h] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3]; reduce_mod_char; decide
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3]; reduce_mod_char; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h2]; reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1045427).1 h1]; reduce_mod_char; decide

/-- **`40299119999` is prime**: Lucas with `13`, `40299119999 − 1 = 2 · 20149559999`. -/
theorem prime_40299119999 : Nat.Prime 40299119999 := by
  refine lucas_primality 40299119999 13 (by reduce_mod_char) ?_
  intro q hq hdvd
  have h : 40299119999 - 1 = 2 * 20149559999 := by norm_num
  rw [h] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h1]; reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_20149559999).1 h1]; reduce_mod_char; decide

theorem inResidualClasses81_40299119999 : InResidualClasses81 40299119999 := by
  unfold InResidualClasses81
  norm_num

/-- **`40299119999` is the first prime of the classes.** -/
theorem first_prime_of_residual81 {p : ℕ} (hp : p.Prime) (hc : InResidualClasses81 p) : 40299119999 ≤ p := by
  by_contra hlt
  exact not_prime_of_inResidualClasses81_lt hc (by omega) hp

/-- **Lehmer at every prime below `40299119999`**, from the congruences alone. -/
theorem lehmer_lt_40299119999 {p : ℕ} (hp : p.Prime) (hlt : p < 40299119999) : tau p ≠ 0 :=
  tau_ne_zero_of_not_inResidualClasses81 hp fun hc => not_prime_of_inResidualClasses81_lt hc hlt hp

/-- The classes modulo `43881264000` lie in the classes modulo `2925417600`. -/
theorem inResidualClasses_of_inResidualClasses81 {p : ℕ} (hc : InResidualClasses81 p) : InResidualClasses p := by
  unfold InResidualClasses81 at hc
  unfold InResidualClasses
  omega

/-! ## 2. The open part, named -/

/-- **Lehmer on the classes modulo `43881264000`**: `τ(p) ≠ 0` at every prime
`p ≡ 20597327999, 40299119999, 43881263999 (mod 43881264000)`; every such prime is at least `40299119999`. -/
def LehmerOnResidualClasses81 : Prop := ∀ p : ℕ, p.Prime → InResidualClasses81 p → tau p ≠ 0

/-- **Lehmer's statement is the statement on the three classes modulo `43881264000`.** -/
theorem lehmerTau_iff_residual81 : RH.PhaseIndependence.LehmerTau ↔ LehmerOnResidualClasses81 := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InResidualClasses81 p
    · exact h p hp hc
    · exact tau_ne_zero_of_not_inResidualClasses81 hp hc

/-- **Lehmer from the classes past `40299119999`.** -/
theorem lehmerTau_of_residual81_ge
    (h : ∀ p : ℕ, p.Prime → 40299119999 ≤ p → InResidualClasses81 p → tau p ≠ 0) :
    RH.PhaseIndependence.LehmerTau :=
  lehmerTau_iff_residual81.2 fun p hp hc => h p hp (first_prime_of_residual81 hp hc) hc

/-- The named open parts are one statement. -/
theorem lehmerOnResidualClasses81_iff : LehmerOnResidualClasses81 ↔ LehmerOnResidualClasses :=
  lehmerTau_iff_residual81.symm.trans lehmerTau_iff_residual

/-! ## 3. Under Wilton: the non-squares mod 23 -/

attribute [local instance 2000] ZMod.decidableEq in
theorem isSquare_zmod23_iff : ∀ x : ZMod 23, IsSquare x ↔
    (x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 6 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 12 ∨
      x.val = 13 ∨ x.val = 16 ∨ x.val = 18) := by
  unfold IsSquare
  decide

/-- The non-squares mod 23. -/
def NonSquare23 (p : ℕ) : Prop :=
  p % 23 = 5 ∨ p % 23 = 7 ∨ p % 23 = 10 ∨ p % 23 = 11 ∨ p % 23 = 14 ∨ p % 23 = 15 ∨ p % 23 = 17 ∨ p % 23 = 19 ∨
    p % 23 = 20 ∨ p % 23 = 21 ∨ p % 23 = 22

theorem nonSquare23_iff (p : ℕ) : NonSquare23 p ↔ ¬ IsSquare (p : ZMod 23) := by
  rw [isSquare_zmod23_iff, ZMod.val_natCast]
  unfold NonSquare23
  omega

/-- The 33 classes modulo `1009269072000 = 2⁷·3⁴·5³·7²·23·691`: the three classes modulo `43881264000` and a
non-square mod 23. -/
def InWiltonClasses (p : ℕ) : Prop := InResidualClasses81 p ∧ NonSquare23 p

/-- **Under `WiltonSplit`, `τ(p) = 0` puts `p` in the 33 classes modulo `1009269072000`.** -/
theorem tau_zero_wilton (hW : WiltonSplit) {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InWiltonClasses p := by
  refine ⟨tau_zero_residual81 hp h0, (nonSquare23_iff p).2 (tau_zero_nonsquare23 hW hp ?_ h0)⟩
  rintro rfl
  exact lehmer_lt_40299119999 (by norm_num) (by norm_num) h0

theorem prime_838613 : Nat.Prime 838613 := by norm_num

/-- `271710613` is prime: Lucas with `2`, `271710613 − 1 = 2² · 3⁴ · 838613`. -/
theorem prime_271710613 : Nat.Prime 271710613 := by
  refine lucas_primality 271710613 2 (by reduce_mod_char) ?_
  intro q hq hdvd
  have h : 271710613 - 1 = 2 ^ 2 * 3 ^ 4 * 838613 := by norm_num
  rw [h] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h2)]; reduce_mod_char; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h2)]; reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_838613).1 h1]; reduce_mod_char; decide

/-- **`175525055999` is prime**: Lucas with `13`, `175525055999 − 1 = 2 · 17 · 19 · 271710613`. -/
theorem prime_175525055999 : Nat.Prime 175525055999 := by
  refine lucas_primality 175525055999 13 (by reduce_mod_char) ?_
  intro q hq hdvd
  have h : 175525055999 - 1 = 2 * 17 * 19 * 271710613 := by norm_num
  rw [h] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3]; reduce_mod_char; decide
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h3]; reduce_mod_char; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h2]; reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_271710613).1 h1]; reduce_mod_char; decide

theorem inWiltonClasses_175525055999 : InWiltonClasses 175525055999 := by
  unfold InWiltonClasses InResidualClasses81 NonSquare23
  norm_num

/-- The 33 classes hold no prime below `175525055999`. -/
theorem not_prime_of_inWiltonClasses_lt {p : ℕ} (hc : InWiltonClasses p) (hlt : p < 175525055999) : ¬ p.Prime := by
  obtain ⟨hc, hs⟩ := hc
  have hlist : p = 20597327999 ∨ p = 40299119999 ∨ p = 43881263999 ∨ p = 64478591999 ∨ p = 84180383999 ∨
      p = 87762527999 ∨ p = 108359855999 ∨ p = 128061647999 ∨ p = 131643791999 ∨ p = 152241119999 ∨
      p = 171942911999 := by
    unfold InResidualClasses81 at hc
    omega
  unfold NonSquare23 at hs
  rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (20597327999 : ℕ) = 68239 * 301841 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · exfalso; norm_num at hs
  · rw [show (43881263999 : ℕ) = 1699 * 25827701 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (64478591999 : ℕ) = 4129 * 15616031 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (84180383999 : ℕ) = 79 * 1065574481 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (87762527999 : ℕ) = 17 * 5162501647 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show (108359855999 : ℕ) = 191 * 567329089 by norm_num]; exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · exfalso; norm_num at hs
  · exfalso; norm_num at hs
  · exfalso; norm_num at hs
  · exfalso; norm_num at hs

/-- **`175525055999` is the first prime of the 33 classes.** -/
theorem first_prime_of_wilton {p : ℕ} (hp : p.Prime) (hc : InWiltonClasses p) : 175525055999 ≤ p := by
  by_contra hlt
  exact not_prime_of_inWiltonClasses_lt hc (by omega) hp

/-- **Under `WiltonSplit`, Lehmer at every prime below `175525055999`.** -/
theorem lehmer_lt_175525055999_of_wiltonSplit (hW : WiltonSplit) {p : ℕ} (hp : p.Prime) (hlt : p < 175525055999) :
    tau p ≠ 0 :=
  fun h0 => not_prime_of_inWiltonClasses_lt (tau_zero_wilton hW hp h0) hlt hp

/-- **Under `WiltonSplit`, Lehmer's statement is the statement on the 33 classes modulo `1009269072000`.** -/
theorem lehmerTau_iff_wilton (hW : WiltonSplit) :
    RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime → InWiltonClasses p → tau p ≠ 0 := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InWiltonClasses p
    · exact h p hp hc
    · exact fun h0 => hc (tau_zero_wilton hW hp h0)

end RH.LehmerClasses
