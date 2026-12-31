import Vendor.Whole.Dec31.SpinningTop.Primes
import Vendor.Whole.Dec31.SpinningTop.LocalSigns
import Vendor.Whole.Dec25.InputJoins.Modularity
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied

/-!
# The Euler factors of a moving top: which primes see the racket

Tom, 2026-12-31: "look at the tennis racket problem and apply it to the the lean please", "use the euler factors please".

A top with whole-number moments `a, b, c` and spin `(x, y, z)` that is on the level of no axis has an elliptic curve over `ℚ`, `topQ`, the Frey curve of its legs (`Top.lean`). `factor E p` is Mathlib's `localPolynomial` of `E` over `ℚ_p`, the
polynomial of the Euler factor of `L(E, s)`. `Clear` says that `p` divides none of `2`, the moments, their differences and the energy.

* **`factor_mid`**, `factor_first`, `factor_last`: at a clear prime dividing `off` of an axis the factor is `1 − ε X`, `ε = (reading · mo / p)`: the class of the growth rate of that axis times the square of the angular momentum.
* **`factor_mid_moving`** and its two companions: if the body still moves modulo `p`, one sideways spin not `0`, then `reading` is a square there and `ε = (mo/p)`. The stability of the axis has dropped out.
* **`factor_mid_steady`** and its two companions: if modulo `p` the body spins steadily, both sideways spins `0`, then `mo` is a square there and `ε = (reading/p)`: the racket's sign.
* **`factor_whole`**: if the size of the angular momentum is a whole number, every clear level prime that sees the body move has the factor `1 − X`, about any axis.
* **`factor_turn`**: at a prime of no level the factor is `(1 − αX)(1 − ᾱX)` with `|α| = √p`, a pure turn.
* **`racket_in_factors`**: for `0 < a < b < c`, above every bound there is one prime `ℓ` at which the tops `(1, ℓ, 0)`, `(ℓ, 1, 0)`, `(0, ℓ, 1)`, spinning nearly about the first, the middle and the last axis modulo `ℓ`, have the factors `1 + X`, `1 − X`, `1 + X`.
* **`top_product`**: right of `3/2` the `L`-series of the top is the product of these factors. `topQ_kept`: it depends on the moments, the energy and the angular momentum only. **`top_vanishes`**: the spin is itself a rational point of the curve, and
  where that point has infinite order `L` vanishes at `s = 1` (OpenAI's rank theorem).

**What it teaches.** A prime reads the flip only where it sees the spin as steady. Where it sees the body moving on the level of an axis, the motion has already supplied the square root of the growth rate, and what is left to read is the angular momentum.

**Triviality check.** The factor at a node is `RH.FreyCollapse.frey_localPolynomial` and at a good prime `RH.InputJoins.Modularity.localPolynomial_int`. New here: the class of the node of a moving top, `reading · mo`, and its two cases.

**Not here.** The primes that are not clear, `2` among them, and when the point of the spin has infinite order.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open RH.FreyCollapse (freyC)
open Polynomial IsLocalRing WeierstrassCurve
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-! ## 1. The node of a moving top, over any field -/

section Field

variable {K : Type*} [Field K] {a b c x y z : K}

/-- **On the level of the middle axis** the node's class is the growth rate's times `mo`. -/
theorem level_mid (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : en a b c x y z ≠ 0) (hab : b - a ≠ 0) (hcb : c - b ≠ 0) (h : off a b c x y z b = 0) :
    legA a b c x y z + legB a b c x y z = 0 ∧ legA a b c x y z ≠ 0 ∧
      freyC (legA a b c x y z) (legB a b c x y z) = en a b c x y z ^ 2 * (-((b - a) * (b - c)) * (a * c) * mo a b c x y z) := by
  have hm : mo a b c x y z = en a b c x y z * b := by unfold off at h; linear_combination -h
  have oc : off a b c x y z c = en a b c x y z * (c - b) := by unfold off; rw [hm]; ring
  have oa : off a b c x y z a = en a b c x y z * (a - b) := by unfold off; rw [hm]; ring
  have hA : legA a b c x y z ≠ 0 := by
    rw [legA, oc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (pow_ne_zero 2 he)) hab) (mul_ne_zero he hcb)
  have hs : legA a b c x y z + legB a b c x y z = 0 := by rw [legs_add, h, mul_zero]
  have hB : legB a b c x y z ≠ 0 := fun e => hA (by rwa [e, add_zero] at hs)
  refine ⟨hs, hA, ?_⟩
  rw [freyC, if_neg hA, if_neg hB, legA, oc, hm]; ring

/-- **On the level of the first axis.** -/
theorem level_first (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : en a b c x y z ≠ 0) (hab : b - a ≠ 0) (hca : c - a ≠ 0) (h : off a b c x y z a = 0) :
    legB a b c x y z = 0 ∧ legA a b c x y z ≠ 0 ∧
      freyC (legA a b c x y z) (legB a b c x y z) = en a b c x y z ^ 2 * (-((a - b) * (a - c)) * (b * c) * mo a b c x y z) := by
  have hm : mo a b c x y z = en a b c x y z * a := by unfold off at h; linear_combination -h
  have oc : off a b c x y z c = en a b c x y z * (c - a) := by unfold off; rw [hm]; ring
  have hA : legA a b c x y z ≠ 0 := by
    rw [legA, oc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (pow_ne_zero 2 he)) hab) (mul_ne_zero he hca)
  have hB : legB a b c x y z = 0 := by rw [legB, h, mul_zero]
  refine ⟨hB, hA, ?_⟩
  rw [freyC, if_neg hA, if_pos hB, legA, oc, hm]; ring

/-- **On the level of the last axis.** -/
theorem level_last (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : en a b c x y z ≠ 0) (hcb : c - b ≠ 0) (hca : c - a ≠ 0) (h : off a b c x y z c = 0) :
    legA a b c x y z = 0 ∧ legB a b c x y z ≠ 0 ∧
      freyC (legA a b c x y z) (legB a b c x y z) = en a b c x y z ^ 2 * (-((c - a) * (c - b)) * (a * b) * mo a b c x y z) := by
  have hm : mo a b c x y z = en a b c x y z * c := by unfold off at h; linear_combination -h
  have oa : off a b c x y z a = -(en a b c x y z * (c - a)) := by unfold off; rw [hm]; ring
  have hA : legA a b c x y z = 0 := by rw [legA, h, mul_zero]
  have hB : legB a b c x y z ≠ 0 := by
    rw [legB, oa]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (pow_ne_zero 2 he)) hcb) (neg_ne_zero.2 (mul_ne_zero he hca))
  refine ⟨hA, hB, ?_⟩
  rw [freyC, if_pos hA, legB, oa, hm]; ring

/-- **The motion supplies the square root of the growth rate**: on the level of the middle axis the class of the rate, times the square of either sideways spin (up to the moments), is a square. -/
theorem root_mid (h : off a b c x y z b = 0) :
    -((b - a) * (b - c)) * (a * c) * x ^ 2 = (c * (c - b) * z) ^ 2 ∧ -((b - a) * (b - c)) * (a * c) * z ^ 2 = (a * (b - a) * x) ^ 2 := by
  have h' : a * (b - a) * x ^ 2 = c * (c - b) * z ^ 2 := by unfold off en mo at h; linear_combination h
  exact ⟨by linear_combination c * (c - b) * h', by linear_combination -(a * (b - a)) * h'⟩

theorem root_first (h : off a b c x y z a = 0) :
    -((a - b) * (a - c)) * (b * c) * y ^ 2 = (c * (c - a) * z) ^ 2 ∧ -((a - b) * (a - c)) * (b * c) * z ^ 2 = (b * (b - a) * y) ^ 2 := by
  have h' : b * (b - a) * y ^ 2 = -(c * (c - a) * z ^ 2) := by unfold off en mo at h; linear_combination -h
  exact ⟨by linear_combination -(c * (c - a)) * h', by linear_combination -(b * (b - a)) * h'⟩

theorem root_last (h : off a b c x y z c = 0) :
    -((c - a) * (c - b)) * (a * b) * x ^ 2 = (b * (c - b) * y) ^ 2 ∧ -((c - a) * (c - b)) * (a * b) * y ^ 2 = (a * (c - a) * x) ^ 2 := by
  have h' : a * (c - a) * x ^ 2 = -(b * (c - b) * y ^ 2) := by unfold off en mo at h; linear_combination h
  exact ⟨by linear_combination -(b * (c - b)) * h', by linear_combination -(a * (c - a)) * h'⟩

end Field

/-! ## 2. The factor at a node -/

/-- The polynomial of the Euler factor at `p` of a curve over `ℚ`: Mathlib's `localPolynomial` over `ℚ_p`. -/
def factor (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℤ[X] := (E.baseChange ℚ_[p]).localPolynomial ℤ_[p]

/-- The curve of a top with whole-number moments and spin. -/
def topQ (a b c x y z : ℤ) : WeierstrassCurve ℚ := freyAB ((legA a b c x y z : ℤ) : ℚ) ((legB a b c x y z : ℤ) : ℚ)

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The factor of a Frey curve at a node of known class**, with no condition that the two legs are coprime. -/
theorem factor_of_class (hp2 : p ≠ 2) {A B n : ℤ} {u : ZMod p} (hu : u ≠ 0) (hn : (n : ZMod p) ≠ 0) (hab : ¬ ((A : ZMod p) = 0 ∧ (B : ZMod p) = 0))
    (h0 : (A : ZMod p) * B * (A + B) = 0) (hΔ : A * B * (A + B) ≠ 0) (hc : freyC (A : ZMod p) (B : ZMod p) = u ^ 2 * n) :
    factor (freyAB (A : ℚ) (B : ℚ)) p = 1 - C (legendreSym p n) * X := by
  set e := PadicInt.residueField (p := p)
  set ρ := algebraMap ℤ_[p] (ResidueField ℤ_[p])
  have hρ : ∀ n : ℤ, e (ρ (n : ℤ_[p])) = (n : ZMod p) := fun n => by simp only [map_intCast]
  have hcast : freyAB (A : ℚ_[p]) (B : ℚ_[p]) = freyAB (algebraMap ℤ_[p] ℚ_[p] (A : ℤ_[p])) (algebraMap ℤ_[p] ℚ_[p] (B : ℤ_[p])) := by
    simp only [map_intCast]
  have hab' : ¬(ρ (A : ℤ_[p]) = 0 ∧ ρ (B : ℤ_[p]) = 0) := fun ⟨h1, h2⟩ => hab ⟨by rw [← hρ, h1, map_zero], by rw [← hρ, h2, map_zero]⟩
  have h : ρ (A : ℤ_[p]) * ρ (B : ℤ_[p]) * (ρ (A : ℤ_[p]) + ρ (B : ℤ_[p])) = 0 := by
    apply e.injective
    rw [map_zero, map_mul, map_mul, map_add, hρ, hρ, h0]
  have hk : ringChar (ResidueField ℤ_[p]) ≠ 2 := by
    apply RH.FreyCollapse.ringChar_ne_two_of
    intro h2
    apply Ring.two_ne_zero (RH.FreyCollapse.ringChar_zmod_ne_two hp2)
    have := congrArg e h2
    rwa [map_ofNat, map_zero] at this
  have hsq : IsSquare (freyC (ρ (A : ℤ_[p])) (ρ (B : ℤ_[p]))) ↔ legendreSym p n = 1 := by
    rw [legendreSym.eq_one_iff p hn, ← RH.FreyCollapse.isSquare_map_equiv e, ← RingEquiv.coe_toRingHom, ← RH.FreyCollapse.freyC_map,
      RingEquiv.coe_toRingHom, hρ, hρ, hc, RH.FreyCollapse.isSquare_mul_sq_iff hu]
  have hΔ' : (A : ℤ_[p]) * B * (A + B) ≠ 0 := by
    have : ((A * B * (A + B) : ℤ) : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hΔ
    push_cast at this; exact this
  rw [factor, frey_baseChange, hcast, RH.FreyCollapse.frey_localPolynomial _ _ hab' h hk hΔ']
  rcases legendreSym.eq_one_or_neg_one p hn with h1 | h1
  · rw [if_pos (hsq.mpr h1), h1]; simp
  · rw [if_neg (fun hs => by have := hsq.mp hs; omega), h1]; simp

/-! ## 3. The factors of a top on the level of an axis -/

/-- `p` divides none of `2`, the moments, their differences and the energy. -/
def Clear (p : ℕ) (a b c x y z : ℤ) : Prop := p ≠ 2 ∧ ¬ (p : ℤ) ∣ a * b * c * ((b - a) * (c - b) * (c - a)) * en a b c x y z

/-- The top is on the level of no axis. -/
def Free (a b c x y z : ℤ) : Prop := legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z) ≠ 0

variable {a b c x y z : ℤ}

theorem Clear.units (h : Clear p a b c x y z) :
    (a : ZMod p) ≠ 0 ∧ (b : ZMod p) ≠ 0 ∧ (c : ZMod p) ≠ 0 ∧ (b : ZMod p) - a ≠ 0 ∧ (c : ZMod p) - b ≠ 0 ∧ (c : ZMod p) - a ≠ 0 ∧ en (a : ZMod p) b c x y z ≠ 0 := by
  have h' := h.2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  simp only [en] at h' ⊢
  push_cast at h'
  simp only [mul_eq_zero, not_or] at h'
  tauto

theorem cast_off (m : ℤ) : ((off a b c x y z m : ℤ) : ZMod p) = off (a : ZMod p) b c x y z m := by simp only [off, en, mo]; push_cast; rfl
theorem cast_mo : ((mo a b c x y z : ℤ) : ZMod p) = mo (a : ZMod p) b c x y z := by simp only [mo]; push_cast; rfl
theorem cast_legA : ((legA a b c x y z : ℤ) : ZMod p) = legA (a : ZMod p) b c x y z := by simp only [legA, off, en, mo]; push_cast; rfl
theorem cast_legB : ((legB a b c x y z : ℤ) : ZMod p) = legB (a : ZMod p) b c x y z := by simp only [legB, off, en, mo]; push_cast; rfl
theorem cast_reading (m q r : ℤ) : ((reading m q r : ℤ) : ZMod p) = -(((m : ZMod p) - q) * (m - r)) * (q * r) := by simp only [reading]; push_cast; rfl

theorem off_zero {m : ℤ} (h : (p : ℤ) ∣ off a b c x y z m) : off (a : ZMod p) b c x y z m = 0 := by
  rw [← cast_off]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h

theorem mo_unit {m : ℤ} (hm : (m : ZMod p) ≠ 0) (he : en (a : ZMod p) b c x y z ≠ 0) (h : off (a : ZMod p) b c x y z m = 0) : ((mo a b c x y z : ℤ) : ZMod p) ≠ 0 := by
  rw [cast_mo, show mo (a : ZMod p) b c x y z = en (a : ZMod p) b c x y z * m by unfold off at h; linear_combination -h]
  exact mul_ne_zero he hm

/-- **The Euler factor of a top at a prime on the level of the middle axis.** -/
theorem factor_mid (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hd : (p : ℤ) ∣ off a b c x y z b) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (reading b a c * mo a b c x y z)) * X := by
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have h0 := off_zero hd
  obtain ⟨l1, l2, l3⟩ := level_mid ha hb hc he h1 h2 h0
  refine factor_of_class hcl.1 he ?_ ?_ ?_ hF ?_
  · rw [Int.cast_mul, cast_reading]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero h1 (by rw [← neg_sub]; exact neg_ne_zero.2 h2))) (mul_ne_zero ha hc)) (mo_unit hb he h0)
  · rw [cast_legA]; exact fun h => l2 h.1
  · rw [cast_legA, cast_legB, l1, mul_zero]
  · rw [cast_legA, cast_legB, l3, Int.cast_mul, cast_reading, cast_mo]

/-- **On the level of the first axis.** -/
theorem factor_first (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hd : (p : ℤ) ∣ off a b c x y z a) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (reading a b c * mo a b c x y z)) * X := by
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have h0 := off_zero hd
  obtain ⟨l1, l2, l3⟩ := level_first ha hb hc he h1 h3 h0
  refine factor_of_class hcl.1 he ?_ ?_ ?_ hF ?_
  · rw [Int.cast_mul, cast_reading]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (by rw [← neg_sub]; exact neg_ne_zero.2 h1) (by rw [← neg_sub]; exact neg_ne_zero.2 h3))) (mul_ne_zero hb hc)) (mo_unit ha he h0)
  · rw [cast_legA]; exact fun h => l2 h.1
  · rw [cast_legB, l1]; ring
  · rw [cast_legA, cast_legB, l3, Int.cast_mul, cast_reading, cast_mo]

/-- **On the level of the last axis.** -/
theorem factor_last (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hd : (p : ℤ) ∣ off a b c x y z c) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (reading c a b * mo a b c x y z)) * X := by
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have h0 := off_zero hd
  obtain ⟨l1, l2, l3⟩ := level_last ha hb hc he h2 h3 h0
  refine factor_of_class hcl.1 he ?_ ?_ ?_ hF ?_
  · rw [Int.cast_mul, cast_reading]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero h3 h2)) (mul_ne_zero ha hb)) (mo_unit hc he h0)
  · rw [cast_legB]; exact fun h => l2 h.2
  · rw [cast_legA, l1]; ring
  · rw [cast_legA, cast_legB, l3, Int.cast_mul, cast_reading, cast_mo]

/-! ## 4. Moving or steady modulo `p` -/

theorem sym_of_sq {n : ℤ} {s t : ZMod p} (hn : (n : ZMod p) ≠ 0) (hs : s ≠ 0) (h : (n : ZMod p) * s ^ 2 = t ^ 2) : legendreSym p n = 1 :=
  (legendreSym.eq_one_iff p hn).2 ⟨t / s, by field_simp; exact h⟩

theorem reading_unit {m q r : ℤ} (h1 : (m : ZMod p) - q ≠ 0) (h2 : (m : ZMod p) - r ≠ 0) (hq : (q : ZMod p) ≠ 0) (hr : (r : ZMod p) ≠ 0) : ((reading m q r : ℤ) : ZMod p) ≠ 0 := by
  rw [cast_reading]; exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero h1 h2)) (mul_ne_zero hq hr)

theorem unit_spin {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : (n : ZMod p) ≠ 0 := fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 e)

theorem swap_ne {u v : ZMod p} (h : u - v ≠ 0) : v - u ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h

/-- **The body moves modulo `p`, on the level of the middle axis: the sign is that of the angular momentum**, not of the axis. -/
theorem factor_mid_moving (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hd : (p : ℤ) ∣ off a b c x y z b) (hm : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ z)) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (mo a b c x y z)) * X := by
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have hr := reading_unit h1 (swap_ne h2) ha hc
  have key : legendreSym p (reading b a c) = 1 := by
    obtain ⟨r1, r2⟩ := root_mid (off_zero hd)
    rcases not_and_or.1 hm with h | h
    · exact sym_of_sq hr (unit_spin h) (by rw [cast_reading]; exact r1)
    · exact sym_of_sq hr (unit_spin h) (by rw [cast_reading]; exact r2)
  rw [factor_mid hF hcl hd, legendreSym.mul, key, one_mul]

theorem factor_first_moving (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hd : (p : ℤ) ∣ off a b c x y z a) (hm : ¬ ((p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (mo a b c x y z)) * X := by
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have hr := reading_unit (swap_ne h1) (swap_ne h3) hb hc
  have key : legendreSym p (reading a b c) = 1 := by
    obtain ⟨r1, r2⟩ := root_first (off_zero hd)
    rcases not_and_or.1 hm with h | h
    · exact sym_of_sq hr (unit_spin h) (by rw [cast_reading]; exact r1)
    · exact sym_of_sq hr (unit_spin h) (by rw [cast_reading]; exact r2)
  rw [factor_first hF hcl hd, legendreSym.mul, key, one_mul]

theorem factor_last_moving (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hd : (p : ℤ) ∣ off a b c x y z c) (hm : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (mo a b c x y z)) * X := by
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have hr := reading_unit h3 h2 ha hb
  have key : legendreSym p (reading c a b) = 1 := by
    obtain ⟨r1, r2⟩ := root_last (off_zero hd)
    rcases not_and_or.1 hm with h | h
    · exact sym_of_sq hr (unit_spin h) (by rw [cast_reading]; exact r1)
    · exact sym_of_sq hr (unit_spin h) (by rw [cast_reading]; exact r2)
  rw [factor_last hF hcl hd, legendreSym.mul, key, one_mul]

/-- **A steady spin about the middle axis modulo `p`: the sign is the racket's**, the class of the growth rate. -/
theorem factor_mid_steady (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hx : (p : ℤ) ∣ x) (hz : (p : ℤ) ∣ z) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (reading b a c)) * X := by
  have hx' := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).2 hx
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have h0 : off (a : ZMod p) b c x y z b = 0 := by rw [hx', hz']; unfold off en mo; ring
  have hd : (p : ℤ) ∣ off a b c x y z b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by rw [cast_off, h0])
  have key : legendreSym p (mo a b c x y z) = 1 :=
    sym_of_sq (t := (b : ZMod p) * y) (mo_unit hb he h0) one_ne_zero (by rw [cast_mo, hx', hz']; unfold mo; ring)
  rw [factor_mid hF hcl hd, legendreSym.mul, key, mul_one]

theorem factor_first_steady (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hy : (p : ℤ) ∣ y) (hz : (p : ℤ) ∣ z) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (reading a b c)) * X := by
  have hy' := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).2 hy
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have h0 : off (a : ZMod p) b c x y z a = 0 := by rw [hy', hz']; unfold off en mo; ring
  have hd : (p : ℤ) ∣ off a b c x y z a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by rw [cast_off, h0])
  have key : legendreSym p (mo a b c x y z) = 1 :=
    sym_of_sq (t := (a : ZMod p) * x) (mo_unit ha he h0) one_ne_zero (by rw [cast_mo, hy', hz']; unfold mo; ring)
  rw [factor_first hF hcl hd, legendreSym.mul, key, mul_one]

theorem factor_last_steady (hF : Free a b c x y z) (hcl : Clear p a b c x y z) (hx : (p : ℤ) ∣ x) (hy : (p : ℤ) ∣ y) :
    factor (topQ a b c x y z) p = 1 - C (legendreSym p (reading c a b)) * X := by
  have hx' := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).2 hx
  have hy' := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).2 hy
  obtain ⟨ha, hb, hc, h1, h2, h3, he⟩ := hcl.units
  have h0 : off (a : ZMod p) b c x y z c = 0 := by rw [hx', hy']; unfold off en mo; ring
  have hd : (p : ℤ) ∣ off a b c x y z c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by rw [cast_off, h0])
  have key : legendreSym p (mo a b c x y z) = 1 :=
    sym_of_sq (t := (c : ZMod p) * z) (mo_unit hc he h0) one_ne_zero (by rw [cast_mo, hx', hy']; unfold mo; ring)
  rw [factor_last hF hcl hd, legendreSym.mul, key, mul_one]

/-- **A top whose angular momentum has a whole-number size** has the factor `1 − X` at every clear level prime that sees it move, about whichever axis. -/
theorem factor_whole {M : ℤ} (hM : mo a b c x y z = M ^ 2) (hF : Free a b c x y z) (hcl : Clear p a b c x y z)
    (h : ((p : ℤ) ∣ off a b c x y z a ∧ ¬ ((p : ℤ) ∣ y ∧ (p : ℤ) ∣ z)) ∨ ((p : ℤ) ∣ off a b c x y z b ∧ ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ z)) ∨
      ((p : ℤ) ∣ off a b c x y z c ∧ ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y))) : factor (topQ a b c x y z) p = 1 - X := by
  obtain ⟨ha, hb, hc, -, -, -, he⟩ := hcl.units
  have one : ((mo a b c x y z : ℤ) : ZMod p) ≠ 0 → legendreSym p (mo a b c x y z) = 1 := fun hu =>
    sym_of_sq (t := (M : ZMod p)) hu one_ne_zero (by rw [hM]; push_cast; ring)
  rcases h with ⟨hd, hm⟩ | ⟨hd, hm⟩ | ⟨hd, hm⟩
  · rw [factor_first_moving hF hcl hd hm, one (mo_unit ha he (off_zero hd))]; simp
  · rw [factor_mid_moving hF hcl hd hm, one (mo_unit hb he (off_zero hd))]; simp
  · rw [factor_last_moving hF hcl hd hm, one (mo_unit hc he (off_zero hd))]; simp

/-! ## 5. The factor at a prime of no level -/

/-- **On the level of no axis modulo `p` the factor is a pure turn**: `(1 − αT)(1 − ᾱT)` with `|α| = √p`. -/
theorem factor_turn (hp2 : p ≠ 2) (h : ¬ (p : ℤ) ∣ legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z)) :
    ∃ α : ℂ, ‖α‖ = √(p : ℝ) ∧ ∀ T : ℂ, (factor (topQ a b c x y z) p).eval₂ (Int.castRingHom ℂ) T = (1 - α * T) * (1 - (starRingEnd ℂ) α * T) := by
  set A := legA a b c x y z with hA
  set B := legB a b c x y z with hB
  set W : WeierstrassCurve ℤ := freyAB A B with hW
  have hΔ : ¬ (p : ℤ) ∣ W.Δ := by
    rw [hW, RH.FreyStitch.freyAB_Δ]
    intro hd
    have hpr := Nat.prime_iff_prime_int.1 hp.out
    rcases hpr.dvd_or_dvd hd with h1 | h1
    · have : (p : ℤ) ∣ 2 := hpr.dvd_of_dvd_pow (n := 4) (by norm_num; exact h1)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (by exact_mod_cast this))
    · exact h (hpr.dvd_of_dvd_pow h1)
  have hW0 : W.Δ ≠ 0 := fun e => hΔ (e ▸ dvd_zero _)
  have hmap : W.map (Int.castRingHom ℚ) = topQ a b c x y z := by
    rw [hW, topQ, RH.FreyCollapse.freyAB_map]; simp [hA, hB]
  have hred : W.reductionMod p = freyAB (legA (a : ZMod p) b c x y z) (legB (a : ZMod p) b c x y z) := by
    rw [hW, WeierstrassCurve.reductionMod, ← cast_legA, ← cast_legB, RH.FreyCollapse.freyAB_map]; simp [hA, hB]
  have hz : legA (a : ZMod p) b c x y z * legB (a : ZMod p) b c x y z * (legA (a : ZMod p) b c x y z + legB (a : ZMod p) b c x y z) ≠ 0 := by
    rw [← cast_legA, ← cast_legB]
    have := unit_spin h
    push_cast at this; exact this
  obtain ⟨hAB, hC⟩ := mul_ne_zero_iff.1 hz
  obtain ⟨hA', hB'⟩ := mul_ne_zero_iff.1 hAB
  obtain ⟨α, h1, h2, h3⟩ := moving_is_turn (p := p) hp2 (a : ZMod p) b c x y z hA' hB' hC
  rw [Nat.card_zmod] at h1 h2 h3
  refine ⟨α, h1, fun T => ?_⟩
  have ht : ((W.apOfModel p : ℤ) : ℂ) = α + (starRingEnd ℂ) α := by
    rw [h3, WeierstrassCurve.apOfModel, WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card, hred, Nat.card_zmod]; push_cast; ring
  rw [factor, ← hmap, RH.InputJoins.Modularity.localPolynomial_int W p hW0 (Or.inl hΔ), RH.InputJoins.Modularity.redPair_good W p hΔ]
  simp only [eval₂_add, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X, eval₂_X_pow]
  simp only [eq_intCast, ht, Int.cast_natCast, ← h2]
  ring

end Prime

/-! ## 6. The racket in the Euler factors -/

theorem modulus_eq (a b c : ℤ) : modulus a b c = (a * b * c * ((b - a) * (c - b) * (c - a))) ^ 2 := by unfold modulus reading; ring

/-- **The racket in the Euler factors.** For whole numbers `0 < a < b < c`, above every bound there is a prime `ℓ` at which the three tops with the spins `(1, ℓ, 0)`, `(ℓ, 1, 0)`, `(0, ℓ, 1)` are on the level of no axis, and have the Euler
factors `1 + X`, `1 − X`, `1 + X`: modulo `ℓ` they spin steadily about the first, the middle and the last axis, and only the middle one flips. -/
theorem racket_in_factors {a b c : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (n : ℕ) :
    ∃ ℓ > n, ∃ _ : Fact ℓ.Prime, (Free a b c 1 ℓ 0 ∧ Free a b c ℓ 1 0 ∧ Free a b c 0 ℓ 1) ∧
      factor (topQ a b c 1 ℓ 0) ℓ = 1 + X ∧ factor (topQ a b c ℓ 1 0) ℓ = 1 - X ∧ factor (topQ a b c 0 ℓ 1) ℓ = 1 + X := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  set D := a * b * c * ((b - a) * (c - b) * (c - a)) with hD
  have hD0 : 0 < D := by positivity
  have hN : modulus a b c ≠ 0 := by rw [modulus_eq]; positivity
  have : NeZero (4 * (modulus a b c).natAbs) := ⟨by have := Int.natAbs_pos.2 hN; omega⟩
  obtain ⟨ℓ, hgt, hp, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * (modulus a b c).natAbs) (a := -1) isUnit_one.neg (max n (max 2 D.natAbs))
  have hℓ : Fact ℓ.Prime := ⟨hp⟩
  have g1 : n < ℓ := lt_of_le_of_lt (le_max_left _ _) hgt
  have g2 : 2 < ℓ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hgt
  have g3 : D.natAbs < ℓ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hgt
  have hDℓ : ¬ (ℓ : ℤ) ∣ D := fun hd => by
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hD0.ne') (Int.natCast_dvd.1 hd); omega
  have hpr := Nat.prime_iff_prime_int.1 hp
  have hl : (0 : ℤ) < ℓ := by exact_mod_cast hp.pos
  have nd : ∀ {d : ℤ}, d ∣ D → ¬ (ℓ : ℤ) ∣ d := fun hd h => hDℓ (h.trans hd)
  have na : ¬ (ℓ : ℤ) ∣ a := nd ⟨b * c * ((b - a) * (c - b) * (c - a)), by rw [hD]; ring⟩
  have nb : ¬ (ℓ : ℤ) ∣ b := nd ⟨a * c * ((b - a) * (c - b) * (c - a)), by rw [hD]; ring⟩
  have nc : ¬ (ℓ : ℤ) ∣ c := nd ⟨a * b * ((b - a) * (c - b) * (c - a)), by rw [hD]; ring⟩
  -- the energy is a unit when the steady part is
  have clear : ∀ {x y z m k : ℤ}, en a b c x y z = m + ℓ * k → ¬ (ℓ : ℤ) ∣ m → Clear ℓ a b c x y z := fun {x y z m k} e hm =>
    ⟨by omega, fun hd => (hpr.dvd_or_dvd hd).elim hDℓ fun h => hm (by rw [e] at h; exact (dvd_add_left (dvd_mul_right _ _)).1 h)⟩
  have down : ∀ {d : ℤ}, d ∣ modulus a b c → (ℓ : ZMod (4 * d.natAbs)) = -1 := fun {d} hd => by
    have := congrArg (ZMod.castHom (Nat.mul_dvd_mul_left 4 (Int.natAbs_dvd_natAbs.2 hd)) (ZMod (4 * d.natAbs))) he
    rwa [map_natCast, map_neg, map_one] at this
  have r1 : reading a b c < 0 := by
    rw [show reading a b c = -((b - a) * (c - a) * (b * c)) by unfold reading; ring]; exact neg_neg_of_pos (by positivity)
  have r2 : 0 < reading b a c := by rw [show reading b a c = (b - a) * (c - b) * (a * c) by unfold reading; ring]; positivity
  have r3 : reading c a b < 0 := by
    rw [show reading c a b = -((c - a) * (c - b) * (a * b)) by unfold reading; ring]; exact neg_neg_of_pos (by positivity)
  have s1 : legendreSym ℓ (reading a b c) = -1 := by
    rw [legendre_reads_sign r1.ne (down ⟨reading b a c * reading c a b, by unfold modulus; ring⟩), Int.sign_eq_neg_one_of_neg r1]
  have s2 : legendreSym ℓ (reading b a c) = 1 := by
    rw [legendre_reads_sign r2.ne' (down ⟨reading a b c * reading c a b, by unfold modulus; ring⟩), Int.sign_eq_one_of_pos r2]
  have s3 : legendreSym ℓ (reading c a b) = -1 := by
    rw [legendre_reads_sign r3.ne (down ⟨reading a b c * reading b a c, by unfold modulus; ring⟩), Int.sign_eq_neg_one_of_neg r3]
  -- on the level of no axis
  have free : ∀ {x y z : ℤ}, 0 < en a b c x y z → off a b c x y z a ≠ 0 → off a b c x y z b ≠ 0 → off a b c x y z c ≠ 0 → Free a b c x y z :=
    fun {x y z} e oa ob oc => by
      rw [Free, legs_add, legA, legB]
      have e' := e.ne'
      have := h1.ne'; have := h2.ne'; have := h3.ne'; have := ha.ne'; have := hb.ne'; have := hc.ne'
      positivity
  have F1 : Free a b c 1 ℓ 0 := free (by unfold en; positivity)
    (by rw [show off a b c 1 ℓ 0 a = -(b * (b - a) * ℓ ^ 2) by unfold off en mo; ring]; exact neg_ne_zero.2 (by positivity))
    (by rw [show off a b c 1 ℓ 0 b = a * (b - a) by unfold off en mo; ring]; positivity)
    (by rw [show off a b c 1 ℓ 0 c = a * (c - a) + b * (c - b) * ℓ ^ 2 by unfold off en mo; ring]; positivity)
  have F2 : Free a b c ℓ 1 0 := free (by unfold en; positivity)
    (by rw [show off a b c ℓ 1 0 a = -(b * (b - a)) by unfold off en mo; ring]; exact neg_ne_zero.2 (by positivity))
    (by rw [show off a b c ℓ 1 0 b = a * (b - a) * ℓ ^ 2 by unfold off en mo; ring]; positivity)
    (by rw [show off a b c ℓ 1 0 c = a * (c - a) * ℓ ^ 2 + b * (c - b) by unfold off en mo; ring]; positivity)
  have F3 : Free a b c 0 ℓ 1 := free (by unfold en; positivity)
    (by rw [show off a b c 0 ℓ 1 a = -(b * (b - a) * ℓ ^ 2 + c * (c - a)) by unfold off en mo; ring]; exact neg_ne_zero.2 (by positivity))
    (by rw [show off a b c 0 ℓ 1 b = -(c * (c - b)) by unfold off en mo; ring]; exact neg_ne_zero.2 (by positivity))
    (by rw [show off a b c 0 ℓ 1 c = b * (c - b) * ℓ ^ 2 by unfold off en mo; ring]; positivity)
  refine ⟨ℓ, g1, hℓ, ⟨F1, F2, F3⟩, ?_, ?_, ?_⟩
  · rw [factor_first_steady F1 (clear (m := a) (k := b * ℓ) (by unfold en; ring) na) dvd_rfl (dvd_zero _), s1]; simp
  · rw [factor_mid_steady F2 (clear (m := b) (k := a * ℓ) (by unfold en; ring) nb) dvd_rfl (dvd_zero _), s2]; simp
  · rw [factor_last_steady F3 (clear (m := c) (k := b * ℓ) (by unfold en; ring) nc) (dvd_zero _) dvd_rfl, s3]; simp

/-! ## 7. The product of the factors -/

variable {a b c x y z : ℤ}

theorem topQ_elliptic (hF : Free a b c x y z) : (topQ a b c x y z).IsElliptic := freyQ_elliptic hF

/-- OpenAI's local factor is `factor` at `p^{−s}`, inverted. -/
theorem localFactor_factor (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) :
    localFactor E s p = (haveI : Fact (p : ℕ).Prime := ⟨p.2⟩; (factor E p).eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹ := rfl

/-- **The `L`-series of a top is the product of its Euler factors**, right of `3/2`. -/
theorem top_product (hF : Free a b c x y z) {s : ℂ} (hs : 3 / 2 < s.re) :
    haveI := topQ_elliptic hF
    HasProd (localFactor (topQ a b c x y z) s) ((topQ a b c x y z).LSeries s) :=
  haveI := topQ_elliptic hF
  RH.DensityFunctional.hasProd_localFactor_lSeries _ hs

/-- **Every factor is kept by the motion**: two spins with one energy and one angular momentum have one curve. -/
theorem topQ_kept {x' y' z' : ℤ} (h1 : en a b c x y z = en a b c x' y' z') (h2 : mo a b c x y z = mo a b c x' y' z') : topQ a b c x y z = topQ a b c x' y' z' := by
  simp only [topQ, legA, legB, off, h1, h2]

/-- The spin as a point of its own curve. -/
theorem spin_equation : (topQ a b c x y z).toAffine.Equation (ptX a b c x y z : ℚ) (ptY a b c x y z : ℚ) := by
  have e : topQ a b c x y z = freyAB (legA (a : ℚ) b c x y z) (legB (a : ℚ) b c x y z) := by
    rw [topQ]; congr 1 <;> simp only [legA, legB, off, en, mo] <;> push_cast <;> rfl
  rw [e]; exact on_curve (a : ℚ) b c x y z

/-- **The spin is a rational point of its own curve, and where it has infinite order the product of the Euler factors, continued, vanishes at `s = 1`.** -/
theorem top_vanishes (hF : Free a b c x y z) :
    haveI := topQ_elliptic hF
    ∃ h : (topQ a b c x y z).toAffine.Nonsingular (ptX a b c x y z : ℚ) (ptY a b c x y z : ℚ),
      ¬ IsOfFinAddOrder (Affine.Point.some _ _ h) → RH.DensityFunctional.curveL (topQ a b c x y z) 1 = 0 := by
  have := topQ_elliptic hF
  have h := (Affine.equation_iff_nonsingular (W := (topQ a b c x y z).toAffine)).1 spin_equation
  exact ⟨h, fun ho => (RH.DensityFunctional.curveL_one_eq_zero_iff _).2 ⟨_, ho⟩⟩

end RH.SpinningTop
