import Vendor.Whole.Dec24.LehmerClasses.TauCongruences
import Vendor.Whole.Dec24.SpectralShtuka.SpectralLehmer

/-!
# Lehmer for `τ` at every prime off three residue classes modulo `3264975 = 3³·5²·7·691`

At a prime `p` the congruences of `TauCongruences` and Ramanujan's 691 (`RH.SpectralShtuka.dvd_tau_iff`) read

* `τ(p) ≡ p² (1 + p⁷) (mod 27)`: `τ(p) = 0` forces `p ≡ −1 (mod 27)` (`tau_zero_mod27`; `x⁷ = −1` has the one root `−1`
  in `(ℤ/27)ˣ`, of order 18, and `τ(3) = 252`);
* `τ(p) ≡ p (1 + p⁹) (mod 25)`: `τ(p) = 0` forces `p ≡ −1 (mod 25)` (`tau_zero_mod25`; `τ(5) = 4830`);
* `τ(p) ≡ p (1 + p³) (mod 7)`: `τ(p) = 0` forces `p ≡ 3, 5, 6 (mod 7)` (`tau_zero_mod7`; `τ(7) = −16744`);
* `τ(p) ≡ 1 + p¹¹ (mod 691)`: `τ(p) = 0` forces `p ≡ −1 (mod 691)` (`tau_zero_mod691`).

So `τ(p) = 0` puts `p` in one of the classes `1865699, 2798549, 3264974 (mod 3264975)` (`tau_zero_classes`). Below
`6529949`, the first prime of those classes (`prime_6529949`, `first_prime_of_classes`), they hold no prime, so **Lehmer
holds at every prime `p < 6529949`** (`lehmer_lt_6529949`), with no `τ` computed. Lehmer's statement is the statement on
the three classes (`lehmerTau_iff_classes`); `LehmerOnClasses` is its open part, named.
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.Rank16Holonomy (tau)

/-! ## 1. Roots in `ℤ/27`, `ℤ/25`, `ℤ/7` -/

attribute [local instance 2000] ZMod.decidableEq

theorem zmod27_root : ∀ x : ZMod 27, x ^ 2 * (1 + x ^ 7) = 0 → x.val = 26 ∨ x.val % 3 = 0 := by decide

theorem zmod25_root : ∀ x : ZMod 25, x * (1 + x ^ 9) = 0 → x.val = 24 ∨ x.val % 5 = 0 := by decide

theorem zmod7_root : ∀ x : ZMod 7, x * (1 + x ^ 3) = 0 → x.val = 0 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 6 := by
  decide

/-! ## 2. `τ(p) = 0` modulo each congruence prime -/

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 27)`.** -/
theorem tau_zero_mod27 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : p % 27 = 26 := by
  have h := tau_mod27_prime hp
  rw [h0] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).2 (by exact_mod_cast h)
  push_cast at hz
  have hx : (p : ZMod 27) ^ 2 * (1 + (p : ZMod 27) ^ 7) = 0 := by linear_combination -hz
  rcases zmod27_root _ hx with h1 | h1 <;> rw [ZMod.val_natCast] at h1
  · exact h1
  · exfalso
    have h3 : 3 ∣ p := by omega
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h3).symm
    subst hp3
    rw [RH.Rank16Holonomy.tau_three_vendored] at h0
    norm_num at h0

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 25)`.** -/
theorem tau_zero_mod25 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : p % 25 = 24 := by
  have h := tau_mod25_prime hp
  rw [h0] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).2 (by exact_mod_cast h)
  push_cast at hz
  have hx : (p : ZMod 25) * (1 + (p : ZMod 25) ^ 9) = 0 := by linear_combination -hz
  rcases zmod25_root _ hx with h1 | h1 <;> rw [ZMod.val_natCast] at h1
  · exact h1
  · exfalso
    have h5 : 5 ∣ p := by omega
    have hp5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h5).symm
    subst hp5
    rw [RH.PhaseIndependence.tau_five] at h0
    norm_num at h0

/-- **`τ(p) = 0` forces `p ≡ 3, 5, 6 (mod 7)`.** -/
theorem tau_zero_mod7 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
  have h := tau_mod7_prime hp
  rw [h0] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 (by exact_mod_cast h)
  push_cast at hz
  have hx : (p : ZMod 7) * (1 + (p : ZMod 7) ^ 3) = 0 := by linear_combination -hz
  rcases zmod7_root _ hx with h1 | h1 | h1 | h1 <;> rw [ZMod.val_natCast] at h1
  · exfalso
    have h7 : 7 ∣ p := by omega
    have hp7 : p = 7 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h7).symm
    subst hp7
    rw [RH.PhaseIndependence.tau_seven] at h0
    norm_num at h0
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 691)`** (`RH.SpectralShtuka.dvd_tau_iff`). -/
theorem tau_zero_mod691 {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : p % 691 = 690 := by
  have h := (RH.SpectralShtuka.dvd_tau_iff hp).1 (by rw [h0]; exact dvd_zero _)
  have h1 : ((p + 1 : ℕ) : ZMod 691) = 0 := by
    push_cast
    rw [h]
    ring
  have := (ZMod.natCast_eq_zero_iff _ _).1 h1
  omega

/-! ## 3. The classes, the first prime, and Lehmer below it -/

/-- The residue classes modulo `3264975 = 3³·5²·7·691` that hold every prime with `τ(p) = 0`. -/
def InClasses (p : ℕ) : Prop :=
  p % 3264975 = 1865699 ∨ p % 3264975 = 2798549 ∨ p % 3264975 = 3264974

/-- The Chinese remainder step: `466425 = 27·25·691 ∣ p + 1` and `p ≡ 3, 5, 6 (mod 7)` put `p` in the classes. -/
theorem inClasses_of_dvd {p k : ℕ} (hk : p + 1 = 27 * 25 * 691 * k) (h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    InClasses p := by
  have hkk : k = 7 * (k / 7) + k % 7 := (Nat.div_add_mod k 7).symm
  have hb : k % 7 < 7 := Nat.mod_lt _ (by norm_num)
  generalize k / 7 = a at hkk
  generalize k % 7 = b at hkk hb
  subst hkk
  unfold InClasses
  interval_cases b <;> omega

theorem dvd_succ_of_mod {p m : ℕ} (h : p % m = m - 1) (hm : 1 ≤ m) : m ∣ p + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, Nat.sub_add_cancel hm, Nat.mod_self]
  · have : m = 1 := le_antisymm h1 hm
    subst this
    simp

/-- **`τ(p) = 0` puts `p` in one of three classes modulo `3264975`.** -/
theorem tau_zero_classes {p : ℕ} (hp : p.Prime) (h0 : tau p = 0) : InClasses p := by
  have h27 : 27 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod27 hp h0) (by norm_num)
  have h25 : 25 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod25 hp h0) (by norm_num)
  have h691 : 691 ∣ p + 1 := dvd_succ_of_mod (tau_zero_mod691 hp h0) (by norm_num)
  have hM : 27 * 25 * 691 ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h27 h25) h691
  obtain ⟨k, hk⟩ := hM
  exact inClasses_of_dvd hk (tau_zero_mod7 hp h0)

/-- **Lehmer at every prime off the three classes.** -/
theorem tau_ne_zero_of_not_inClasses {p : ℕ} (hp : p.Prime) (h : ¬ InClasses p) : tau p ≠ 0 :=
  fun h0 => h (tau_zero_classes hp h0)

/-- The classes hold no prime below `6529949`. -/
theorem not_prime_of_inClasses_lt {p : ℕ} (hc : InClasses p) (hlt : p < 6529949) : ¬ p.Prime := by
  have : p = 1865699 ∨ p = 2798549 ∨ p = 3264974 ∨ p = 5130674 ∨ p = 6063524 := by
    unfold InClasses at hc
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem prime_6529949 : Nat.Prime 6529949 := by norm_num

theorem inClasses_6529949 : InClasses 6529949 := by
  unfold InClasses
  norm_num

/-- **`6529949` is the first prime of the classes.** -/
theorem first_prime_of_classes {p : ℕ} (hp : p.Prime) (hc : InClasses p) : 6529949 ≤ p := by
  by_contra hlt
  exact not_prime_of_inClasses_lt hc (by omega) hp

/-- **Lehmer at every prime below `6529949`**, from the congruences alone. -/
theorem lehmer_lt_6529949 {p : ℕ} (hp : p.Prime) (hlt : p < 6529949) : tau p ≠ 0 :=
  tau_ne_zero_of_not_inClasses hp fun hc => not_prime_of_inClasses_lt hc hlt hp

/-! ## 4. The open part, named -/

/-- **Lehmer on the classes left open**: `τ(p) ≠ 0` at every prime `p ≡ 1865699, 2798549, 3264974 (mod 3264975)`;
every such prime is at least `6529949`. -/
def LehmerOnClasses : Prop := ∀ p : ℕ, p.Prime → InClasses p → tau p ≠ 0

/-- **Lehmer's statement is the statement on the three classes.** -/
theorem lehmerTau_iff_classes : RH.PhaseIndependence.LehmerTau ↔ LehmerOnClasses := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : InClasses p
    · exact h p hp hc
    · exact tau_ne_zero_of_not_inClasses hp hc

/-- **Lehmer from the classes past `6529949`.** -/
theorem lehmerTau_of_classes_ge
    (h : ∀ p : ℕ, p.Prime → 6529949 ≤ p → InClasses p → tau p ≠ 0) : RH.PhaseIndependence.LehmerTau :=
  lehmerTau_iff_classes.2 fun p hp hc => h p hp (first_prime_of_classes hp hc) hc

end RH.LehmerClasses
