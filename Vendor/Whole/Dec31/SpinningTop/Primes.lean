import Vendor.Whole.Dec31.SpinningTop.Top
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Frobenius reads whether a spin is stable

Tom, 2026-12-31: "is froneius just pinning objects have strange instabilities known as The Dzhanibekov Effect or Tennis Racket Theorem", "this is deep chase".

A top with whole-number moments and spin has its curve at every prime `p` (`Top.lean`).

* **`moving_is_turn`**: where no leg vanishes, in particular when the top is on the level of no axis, Frobenius is a pure turn: a number `α` with `|α| = √q` and `α + ᾱ = q + 1 − #E`.
* **`count_first`**, **`count_mid`**, **`count_last`**: at a steady spin about an axis the count of the node is `q − χ(rate)`: Frobenius's sign there is the quadratic character of the square of the growth rate.
* **`legendre_reads_sign`**: at a prime `ℓ ≡ −1 (mod 4|n|)` the Legendre symbol of `n` is the sign of `n`. Such a prime is one whose Frobenius acts on the roots of unity of order `4|n|` as complex conjugation does, by `ζ ↦ ζ⁻¹`.
* **`frobenius_reads_stability`**: for whole numbers `0 < a < b < c` and every prime `ℓ ≡ −1 (mod 4N)`, `N` the product of the three readings, Frobenius's sign is `+1` at the steady spin about the middle axis and `−1` at the other two.
  **`infinitely_many`**: there is such a prime above every bound (Dirichlet).
* `racket_pair`: with the sign `+1` the local pair is `(1, ℓ)`, the photon's (`RH.FreyCollapse.split_pair_vacuum`); `racket_units`: over `ℝ` the smooth points of the racket's node are `ℝˣ`.

**What it teaches.** Frobenius is not the flip. It is what tells the axis that flips from the two that do not. At the primes where Frobenius is complex conjugation its answer is the answer of mechanics, at every one of them.
At the other primes the sign is `(rate/p)`, which need not be the sign of `rate`.

**Triviality check.** `legendre_reads_sign` is quadratic reciprocity. Given `Top.lean`, the counts are `RH.FreyCollapse.card_freyAB`. Not by definition: that the class the count sees is the class of the growth rate of Euler's equations.
The second eigenvalue `ℓ` in `racket_pair` is the one cited in `FreyCollapse` (Tate); the count proves the first.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open RH.FreyCollapse (freyC)

/-! ## 1. Over a finite field -/

section Finite

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c w : K}

theorem char_unit {u r : K} (hu : u ≠ 0) : quadraticChar K (u ^ 2 * r) = quadraticChar K r := by rw [map_mul, quadraticChar_sq_one' hu, one_mul]

/-- **A steady spin about the middle axis**: the smooth points of its node are `q − χ(rate)`. -/
theorem count_mid (hK : ringChar K ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0) (hab : b ≠ a) (hcb : c ≠ b) :
    (Nat.card (freyAB (legA a b c 0 w 0) (legB a b c 0 w 0)).toAffine.Point : ℤ) = Fintype.card K - quadraticChar K (rate b a c w) := by
  obtain ⟨h1, h2, h3⟩ := node_mid ha hb hc hw hab hcb
  rw [RH.FreyCollapse.card_freyAB (fun h => h2 h.1) (by rw [h1, mul_zero]) hK, h3, char_unit (by positivity)]

/-- **A steady spin about the first axis.** -/
theorem count_first (hK : ringChar K ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0) (hab : b ≠ a) (hca : c ≠ a) :
    (Nat.card (freyAB (legA a b c w 0 0) (legB a b c w 0 0)).toAffine.Point : ℤ) = Fintype.card K - quadraticChar K (rate a b c w) := by
  obtain ⟨h1, h2, h3⟩ := node_first ha hb hc hw hab hca
  rw [RH.FreyCollapse.card_freyAB (fun h => h2 h.1) (by rw [h1]; ring) hK, h3, char_unit (by positivity)]

/-- **A steady spin about the last axis.** -/
theorem count_last (hK : ringChar K ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0) (hcb : c ≠ b) (hca : c ≠ a) :
    (Nat.card (freyAB (legA a b c 0 0 w) (legB a b c 0 0 w)).toAffine.Point : ℤ) = Fintype.card K - quadraticChar K (rate c a b w) := by
  obtain ⟨h1, h2, h3⟩ := node_last ha hb hc hw hcb hca
  rw [RH.FreyCollapse.card_freyAB (fun h => h2 h.2) (by rw [h1]; ring) hK, h3, char_unit (by positivity)]

omit [DecidableEq K] in
/-- **A top on the level of no axis: Frobenius is a pure turn.** -/
theorem moving_is_turn {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (a b c x y z : K) (hA : legA a b c x y z ≠ 0) (hB : legB a b c x y z ≠ 0) (hC : legA a b c x y z + legB a b c x y z ≠ 0) :
    ∃ α : ℂ, ‖α‖ = √(Nat.card K : ℝ) ∧ α * (starRingEnd ℂ) α = (Nat.card K : ℂ) ∧
      α + (starRingEnd ℂ) α = (Nat.card K : ℂ) + 1 - (Nat.card (freyAB (legA a b c x y z) (legB a b c x y z)).toAffine.Point : ℂ) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq K p]; exact hp)
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  have : (freyAB (legA a b c x y z) (legB a b c x y z)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by rw [RH.FreyStitch.freyAB_Δ]; exact mul_ne_zero h16 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA hB) hC)))⟩
  obtain ⟨α, h, e, m, -⟩ := RH.FreyStitch.spin_circle (p := p) (freyAB (legA a b c x y z) (legB a b c x y z))
  refine ⟨α, h, m, ?_⟩
  rw [e, WeierstrassCurve.traceOfFrobenius]
  rw [WeierstrassCurve.card]
  push_cast
  ring

end Finite

/-! ## 2. The primes that read a sign -/

open scoped NumberTheorySymbols in
/-- **At a prime `ℓ ≡ −1 (mod 4|n|)` the Legendre symbol of `n` is the sign of `n`.** -/
theorem legendre_reads_sign {n : ℤ} (hn : n ≠ 0) {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h : (ℓ : ZMod (4 * n.natAbs)) = -1) : legendreSym ℓ n = n.sign := by
  set k := n.natAbs with hk
  have hk0 : 0 < k := Int.natAbs_pos.2 hn
  have : NeZero (4 * k) := ⟨by omega⟩
  have hmod : ℓ % (4 * k) = 4 * k - 1 := by
    have h1 : ((ℓ + 1 : ℕ) : ZMod (4 * k)) = 0 := by push_cast; rw [h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h1
    obtain ⟨q, hq⟩ := h1
    have hq0 : q ≠ 0 := fun e => by rw [e] at hq; omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    have : ℓ = (4 * k - 1) + 4 * k * r := by rw [Nat.succ_eq_add_one, mul_add, mul_one] at hq; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hodd : Odd ℓ := by
    rw [Nat.odd_iff]
    have : ℓ % (4 * k) % 2 = ℓ % 2 := Nat.mod_mod_of_dvd ℓ ⟨2 * k, by ring⟩
    rw [← this, hmod]; omega
  have hodd' : Odd (4 * k - 1) := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right n hodd, ← hk, hmod]
  have h4 : J(4 | 4 * k - 1) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    refine jacobiSym.sq_one' ?_
    have : Nat.Coprime 2 (4 * k - 1) := (Nat.coprime_two_left).2 hodd'
    simpa [Int.gcd, Int.natAbs_natCast] using this
  have step : J(n | 4 * k - 1) = J(4 * n | 4 * k - 1) := by rw [jacobiSym.mul_left, h4, one_mul]
  have hc : ((4 * k - 1 : ℕ) : ℤ) = 4 * k - 1 := by push_cast [show 1 ≤ 4 * k by omega]; ring
  rw [step]
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hkn : (k : ℤ) = -n := by rw [hk, Int.natCast_natAbs, abs_of_neg hneg]
    rw [jacobiSym.mod_left' (a₂ := -1) (by rw [hc, hkn]; exact Int.modEq_iff_dvd.2 ⟨1, by ring⟩), jacobiSym.at_neg_one hodd',
      ZMod.χ₄_nat_three_mod_four (by omega), Int.sign_eq_neg_one_of_neg hneg]
  · have hkn : (k : ℤ) = n := by rw [hk, Int.natCast_natAbs, abs_of_pos hpos]
    rw [jacobiSym.mod_left' (a₂ := 1) (by rw [hc, hkn]; exact Int.modEq_iff_dvd.2 ⟨-1, by ring⟩), jacobiSym.one_left, Int.sign_eq_one_of_pos hpos]

/-! ## 3. Frobenius reads the stability of a spin -/

/-- The whole number that is `rate` up to a square: `−(m − p)(m − q) p q`. -/
def reading (m p q : ℤ) : ℤ := -((m - p) * (m - q)) * (p * q)

theorem rate_reading {K : Type*} [Field K] {m p q w : K} (hp : p ≠ 0) (hq : q ≠ 0) : rate m p q w = (w / (p * q)) ^ 2 * (-((m - p) * (m - q)) * (p * q)) := by
  unfold rate; field_simp

theorem char_rate {ℓ : ℕ} [Fact ℓ.Prime] {m p q w : ℤ} (hp : (p : ZMod ℓ) ≠ 0) (hq : (q : ZMod ℓ) ≠ 0) (hw : (w : ZMod ℓ) ≠ 0) :
    quadraticChar (ZMod ℓ) (rate (m : ZMod ℓ) p q w) = legendreSym ℓ (reading m p q) := by
  rw [rate_reading hp hq, char_unit (div_ne_zero hw (mul_ne_zero hp hq)), legendreSym, reading]
  push_cast; rfl

/-- Frobenius's sign on the curve of a spin at the prime `ℓ`: `ℓ + 1` less the number of points, the node counted. -/
def frobSign (ℓ : ℕ) (a b c x y z : ℤ) : ℤ :=
  (ℓ : ℤ) + 1 - (Nat.card (freyAB (legA (a : ZMod ℓ) b c x y z) (legB (a : ZMod ℓ) b c x y z)).toAffine.Point + 1)

/-- The product of the three readings. -/
def modulus (a b c : ℤ) : ℤ := reading a b c * reading b a c * reading c a b

/-- **Frobenius reads whether a spin is stable.** Let `0 < a < b < c` and `w ≠ 0` be whole numbers. At every prime `ℓ ≡ −1 (mod 4 |modulus|)` that does not divide `w`, Frobenius's sign on the curve of the steady spin `w` is `−1` about the
first axis, `+1` about the middle one, and `−1` about the last: `+1` exactly for the axis that flips. -/
theorem frobenius_reads_stability {a b c w : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c) {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h : (ℓ : ZMod (4 * (modulus a b c).natAbs)) = -1) (hw : ¬ (ℓ : ℤ) ∣ w) :
    frobSign ℓ a b c w 0 0 = -1 ∧ frobSign ℓ a b c 0 w 0 = 1 ∧ frobSign ℓ a b c 0 0 w = -1 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  have r1 : reading a b c < 0 := by
    rw [show reading a b c = -((b - a) * (c - a) * (b * c)) by unfold reading; ring]; exact neg_neg_of_pos (by positivity)
  have r2 : 0 < reading b a c := by rw [show reading b a c = (b - a) * (c - b) * (a * c) by unfold reading; ring]; positivity
  have r3 : reading c a b < 0 := by
    rw [show reading c a b = -((c - a) * (c - b) * (a * b)) by unfold reading; ring]; exact neg_neg_of_pos (by positivity)
  -- `ℓ` is `−1` for every divisor of the modulus
  have down : ∀ {d : ℤ}, d ∣ modulus a b c → (ℓ : ZMod (4 * d.natAbs)) = -1 := fun {d} hd => by
    have := congrArg (ZMod.castHom (Nat.mul_dvd_mul_left 4 (Int.natAbs_dvd_natAbs.2 hd)) (ZMod (4 * d.natAbs))) h
    rwa [map_natCast, map_neg, map_one] at this
  have unit : ∀ {d : ℤ}, d ∣ modulus a b c → (d : ZMod ℓ) ≠ 0 := fun {d} hd e => by
    have h4 : ℓ ∣ 4 * d.natAbs := Dvd.dvd.mul_left (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd d ℓ).1 e)) 4
    have := congrArg (ZMod.castHom h4 (ZMod ℓ)) (down hd)
    rw [map_natCast, map_neg, map_one, ZMod.natCast_self] at this
    exact one_ne_zero (neg_eq_zero.1 this.symm)
  have hodd : ℓ ≠ 2 := fun e => by
    have h4 : (2 : ℕ) ∣ 4 * (modulus a b c).natAbs := Dvd.dvd.mul_right (by norm_num) _
    have := congrArg (ZMod.castHom h4 (ZMod 2)) h
    rw [e] at this
    revert this; simp only [map_natCast, map_neg, map_one]; decide
  have hK : ringChar (ZMod ℓ) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hodd
  have d1 : reading a b c ∣ modulus a b c := ⟨reading b a c * reading c a b, by unfold modulus; ring⟩
  have d2 : reading b a c ∣ modulus a b c := ⟨reading a b c * reading c a b, by unfold modulus; ring⟩
  have d3 : reading c a b ∣ modulus a b c := ⟨reading a b c * reading b a c, by unfold modulus; ring⟩
  have ua : (a : ZMod ℓ) ≠ 0 := unit (Dvd.dvd.trans ⟨-((b - a) * (b - c)) * c, by unfold reading; ring⟩ d2)
  have ub : (b : ZMod ℓ) ≠ 0 := unit (Dvd.dvd.trans ⟨-((a - b) * (a - c)) * c, by unfold reading; ring⟩ d1)
  have uc : (c : ZMod ℓ) ≠ 0 := unit (Dvd.dvd.trans ⟨-((a - b) * (a - c)) * b, by unfold reading; ring⟩ d1)
  have uab : (b : ZMod ℓ) ≠ a := fun e => unit (d := b - a) (Dvd.dvd.trans ⟨-(b - c) * (a * c), by unfold reading; ring⟩ d2) (by push_cast; rw [e, sub_self])
  have ucb : (c : ZMod ℓ) ≠ b := fun e => unit (d := c - b) (Dvd.dvd.trans ⟨-(c - a) * (a * b), by unfold reading; ring⟩ d3) (by push_cast; rw [e, sub_self])
  have uca : (c : ZMod ℓ) ≠ a := fun e => unit (d := c - a) (Dvd.dvd.trans ⟨-(c - b) * (a * b), by unfold reading; ring⟩ d3) (by push_cast; rw [e, sub_self])
  have uw : (w : ZMod ℓ) ≠ 0 := fun e => hw ((ZMod.intCast_zmod_eq_zero_iff_dvd w ℓ).1 e)
  refine ⟨?_, ?_, ?_⟩
  · have := count_first hK ua ub uc uw uab uca
    rw [ZMod.card, char_rate ub uc uw, legendre_reads_sign r1.ne (down d1), Int.sign_eq_neg_one_of_neg r1] at this
    simp only [frobSign, Int.cast_zero, this]; ring
  · have := count_mid hK ua ub uc uw uab ucb
    rw [ZMod.card, char_rate ua uc uw, legendre_reads_sign r2.ne' (down d2), Int.sign_eq_one_of_pos r2] at this
    simp only [frobSign, Int.cast_zero, this]; ring
  · have := count_last hK ua ub uc uw ucb uca
    rw [ZMod.card, char_rate ua ub uw, legendre_reads_sign r3.ne (down d3), Int.sign_eq_neg_one_of_neg r3] at this
    simp only [frobSign, Int.cast_zero, this]; ring

/-- **There is such a prime above every bound.** -/
theorem infinitely_many {a b c w : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : w ≠ 0) (n : ℕ) :
    ∃ ℓ > n, ∃ _ : Fact ℓ.Prime, frobSign ℓ a b c w 0 0 = -1 ∧ frobSign ℓ a b c 0 w 0 = 1 ∧ frobSign ℓ a b c 0 0 w = -1 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  have hN : modulus a b c ≠ 0 := by
    rw [show modulus a b c = (b - a) ^ 2 * (c - a) ^ 2 * (c - b) ^ 2 * (a * b * c) ^ 2 by unfold modulus reading; ring]; positivity
  have : NeZero (4 * (modulus a b c).natAbs) := ⟨by have := Int.natAbs_pos.2 hN; omega⟩
  obtain ⟨ℓ, hgt, hp, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * (modulus a b c).natAbs) (a := -1) isUnit_one.neg (max n w.natAbs)
  have : Fact ℓ.Prime := ⟨hp⟩
  refine ⟨ℓ, lt_of_le_of_lt (le_max_left _ _) hgt, this, frobenius_reads_stability ha hab hbc he fun hd => ?_⟩
  have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 hw) (Int.natCast_dvd.1 hd)
  have h5 := lt_of_le_of_lt (le_max_right n w.natAbs) hgt
  omega

/-! ## 4. The racket's pair and its group -/

/-- **The racket's local pair is the photon's**: with Frobenius's sign `+1` and the second value `ℓ`, the local factor is `1 − (ℓ + 1) T + ℓ T²`, and `ℓ + 1 = 2 √ℓ cosh η` is a boost. -/
theorem racket_pair {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ((1 - Polynomial.C (1 : ℤ) * Polynomial.X) * (1 - Polynomial.C ((1 : ℤ) * ℓ) * Polynomial.X) = 1 - Polynomial.C ((1 : ℤ) * (ℓ + 1)) * Polynomial.X + Polynomial.C (ℓ : ℤ) * Polynomial.X ^ 2) ∧
      (ℓ : ℝ) + 1 = 2 * √(ℓ : ℝ) * Real.cosh (RH.BoostRotation.rapidity ℓ) :=
  ⟨RH.FreyCollapse.axis_factor 1 (by norm_num) ℓ, (RH.FreyCollapse.split_pair_vacuum hℓ).1⟩

/-- **Over `ℝ` the smooth points of the racket's node are `ℝˣ`**, where the flip walks as `−e^{2σt}` (`flip_is_boost`). -/
theorem racket_units {a b c w : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : w ≠ 0) :
    Nonempty ((freyAB (legA a b c 0 w 0) (legB a b c 0 w 0)).toAffine.Point ≃+ Additive ℝˣ) := by
  classical
  have hb := ha.trans hab
  obtain ⟨h1, h2, -⟩ := node_mid ha.ne' hb.ne' (hb.trans hbc).ne' hw hab.ne' hbc.ne'
  convert RH.FreyCollapse.freyAB_split_units (fun h => h2 h.1) (by rw [h1, mul_zero]) (by rw [ringChar.eq_zero]; norm_num) (split_iff_unstable ha hab hbc hw).2.1

end RH.SpinningTop
