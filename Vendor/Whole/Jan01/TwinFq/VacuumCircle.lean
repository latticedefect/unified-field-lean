import Vendor.Whole.Jan01.TwinFq.TwoFields
import Vendor.Whole.Dec30.TwinPrime.TwinForced
import Vendor.Whole.Dec24.PackingJoins.KissingEight

/-!
# A twin pair is one circle seen twice: compact at `p`, split at `p + 2`; and which bisector points it shares

Tom, 2027-01-01: "what if the twin primes tell us where the particle and forces are", "what about the sqr3".

Write `K = p + 1` for the middle of a twin pair `p, p + 2` (the vacuum of `RH.TwinLink.twin_chain`, the Hecke degree at the lower
twin, the kissing number in `RH.TwinPrime.kissing_twins`).

## Used by name

* `RH.TwinPrime.six_dvd_succ_of_twin`, `RH.TwinPrime.kissing_twins` (`Dec30/TwinPrime`): `6 ∣ K`; `K₂ = 6`, `K₃ = 12` are middles.
* `RH.TwinFq.twin_step_frobenius`, `twin_frobenius_signs` (`TwoFields.lean`): the step on `ℚ(ζ₈)` and the two twisting fields.
* `RH.PackingJoins.kissingNumber_eight`: the kissing number of dimension 8 is `240`.
* Read, not imported (ym_gap is not a module of this build): `YangMills.DiagonalBisector.xN`, `xN_two`, `xN_three`, `xN_five`,
  `YangMills.BisectorWick.case_two`, `case_three`, `case_five`. On `ℤ_N` the self-dual weight is the bisector of the diagonal
  `[1, …, 1]/√N` and the axis; its half-angle is `x_N = (√N − 1)/(√N + 1)`. `x₂ = 3 − 2√2` is the cusp, `x₃ = 2 − √3` the gauge
  field's Hagedorn point on the `[111]` axis (gap `log(2 + √3)`), `x₅ = φ⁻²` the point of `su(1,1|1)` (gap `2 log φ`, with
  `tanh(m/2) m = L(1, χ₅)`). `bisector_real` below proves that the formula `(√N − 1)/(√N + 1)` is a root of
  `(N − 1)x² − 2(N + 1)x + (N − 1)`, the quadratic used here modulo `p`.

## Here

1. **`twin_neg_mod`**: `p + 2 ≡ −p` modulo every divisor of `2K`. **`twin_character`**: so a character `χ` of conductor dividing `2K`
   has `χ(p + 2) = χ(−1) χ(p)`: the even characters (real fields) take the same value on the two twins, the odd ones opposite values.
   **`twin_conj`**: for a complex root of unity `ζ` of order dividing `2K`, `ζ^{p+2}` is the complex conjugate of `ζ^p`: on
   `ℚ(ζ_{2K})` the two Frobenius elements of a twin pair are complex conjugates.
2. **The circle with `K` points.** **`split_circle`**: at the upper twin the whole group `𝔽_{p+2}ˣ` has `K` elements and every one is
   a `K`-th root of unity. **`compact_circle`**, **`card_compact_circle`**: at the lower twin the `K`-th roots of unity are the
   elements that Frobenius inverts, `x^p x = 1` (the norm-one circle of `𝔽_{p²}`), and there are `K` of them. So `p, p + 2` are twin
   primes exactly when the compact circle at `p` and the split circle at `p + 2` are the same cyclic group `ℤ/K`.
3. **`twin_seven_fields`**: the seven quadratic fields of `ℚ(ζ₂₄)` at a twin pair `p ≥ 5`. `√3`: the same symbol at both twins, always.
   `√−3`: always `−1` then `+1`. `i`: always opposite. `√2`, `√6`: the same exactly when `4 ∣ K`; `√−2`, `√−6`: the same exactly when
   `4 ∤ K`.
4. **`BisectorPoint N p`**: the point `x_N` exists modulo `p`. **`bisectorPoint_iff_jacobi`**: it does exactly when `N` is a square
   modulo `p`. **`twin_bisector_points`**: `x₃` is at both twins or at neither, for every twin pair; `x₂` is at both or at neither
   exactly when `4 ∣ K`. **`twin_golden_point`**: `x₅` is at both or at neither exactly when `5 ∣ K`.
5. **`twin_middles`**, **`e8_twin`**: `6, 12, 18, 30, 60, 138, 240` are middles of twin pairs; at the middle `240`, the kissing number
   of dimension 8, all three points `x₂, x₃, x₅` exist at both twins `239, 241`.

**What it teaches.** The twin step is complex conjugation on the roots of unity of order `2K`. That is why `√3` cannot tell the twins
apart (`12 ∣ 2K` always, and `ℚ(√3)` is the real field of `ℚ(ζ₁₂)`), why `i` and `√−3` always can, and why exactly one of the two
twisting fields `ℚ(√2)`, `ℚ(√−2)` can: it records whether `4 ∣ K`. A real field `ℚ(√N)` holds the pair together exactly when it lies
in the real part of `ℚ(ζ_{2K})`; for the three bisector points of ym_gap that is: `N = 3` always, `N = 2` when `4 ∣ K`, `N = 5` when
`5 ∣ K`.

**Not here.** That a particle or a force sits at a twin middle: the theorems say which of the points `x₂, x₃, x₅` a twin pair shares,
and the reading of `ℤ_N` as the centre of a gauge group is ym_gap's, where "why the free gauge field sits at `N = 3` and `su(1,1|1)`
at `N = 5` is not explained". `RH.TwinPrime.TwinPrimeStatement`: nothing here produces a twin pair.

**Triviality check.** `twin_neg_mod` is `p + (p + 2) = 2K`; `split_circle` is Fermat; `card_compact_circle` is the count of `n`-th
roots of unity in a cyclic group. The content is the reading of the twin pair they give together, and the criterion for each real
quadratic field, which `twin_seven_fields` and `twin_bisector_points` check against the Jacobi symbols class by class modulo `24`.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace RH.TwinFq

/-! ## 1. The twin step is complex conjugation on the roots of unity of order `2K` -/

/-- **The twin step is negation modulo every divisor of twice the middle**: `p + 2 ≡ −p (mod d)` for `d ∣ 2(p + 1)`. -/
theorem twin_neg_mod (p : ℕ) {d : ℕ} (hd : d ∣ 2 * (p + 1)) : ((p + 2 : ℕ) : ZMod d) = -(p : ZMod d) := by
  have h : ((p + 2 + p : ℕ) : ZMod d) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (by rw [show p + 2 + p = 2 * (p + 1) by ring]; exact hd)
  rw [eq_neg_iff_add_eq_zero]
  exact_mod_cast h

/-- **Even characters take the same value on the two twins, odd characters opposite values**: for `χ` modulo a divisor of `2(p + 1)`,
`χ(p + 2) = χ(−1) χ(p)`. -/
theorem twin_character {R : Type*} [CommRing R] (p : ℕ) {d : ℕ} (hd : d ∣ 2 * (p + 1)) (χ : MulChar (ZMod d) R) :
    χ ((p + 2 : ℕ) : ZMod d) = χ (-1) * χ (p : ZMod d) := by
  rw [twin_neg_mod p hd, neg_eq_neg_one_mul, map_mul]

/-- For a root of unity `ζ` of order dividing `2(p + 1)`, `ζ^{p+2}` is the inverse of `ζ^p`. -/
theorem twin_root_inv {M : Type*} [Monoid M] (p : ℕ) {ζ : M} (hζ : ζ ^ (2 * (p + 1)) = 1) : ζ ^ (p + 2) * ζ ^ p = 1 := by
  rw [← pow_add, show p + 2 + p = 2 * (p + 1) by ring, hζ]

/-- **On `ℚ(ζ_{2K})` the two Frobenius elements of a twin pair are complex conjugates**: for a complex root of unity `ζ` of order
dividing `2(p + 1)`, `ζ^{p+2} = conj(ζ^p)`. -/
theorem twin_conj (p : ℕ) {ζ : ℂ} (hζ : ζ ^ (2 * (p + 1)) = 1) : ζ ^ (p + 2) = (starRingEnd ℂ) (ζ ^ p) := by
  have hn : ‖ζ ^ p‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ (by omega), one_pow]
  rw [← Complex.inv_eq_conj hn]
  exact eq_inv_of_mul_eq_one_left (twin_root_inv p hζ)

/-! ## 2. The circle with `K = p + 1` points: split at `p + 2`, compact at `p` -/

/-- **The split circle at the upper twin**: `𝔽_{p+2}ˣ` has `p + 1` elements, each a `(p + 1)`-th root of unity. -/
theorem split_circle {p : ℕ} (hq : (p + 2).Prime) :
    Fintype.card (ZMod (p + 2))ˣ = p + 1 ∧ ∀ x : ZMod (p + 2), x ≠ 0 → x ^ (p + 1) = 1 := by
  have : Fact (p + 2).Prime := ⟨hq⟩
  refine ⟨by rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]; omega, fun x hx => ?_⟩
  have h := ZMod.pow_card_sub_one_eq_one hx
  rwa [show p + 2 - 1 = p + 1 by omega] at h

/-- **The compact circle at the lower twin**: in characteristic `p` the `(p + 1)`-th roots of unity are the elements that Frobenius
inverts. -/
theorem compact_circle (p : ℕ) [Fact p.Prime] {L : Type*} [CommRing L] [CharP L p] (x : L) :
    x ^ (p + 1) = 1 ↔ frobenius L p x * x = 1 := by
  rw [frobenius_def, pow_succ]

/-- **The compact circle has `p + 1` points**: in a field with `p²` elements exactly `p + 1` units satisfy `x^{p+1} = 1`. -/
theorem card_compact_circle (p : ℕ) (L : Type*) [Field L] [Fintype L] [DecidableEq L] (hL : Fintype.card L = p ^ 2) :
    (univ.filter fun x : Lˣ => x ^ (p + 1) = 1).card = p + 1 := by
  have hdvd : p + 1 ∣ Fintype.card Lˣ :=
    ⟨p - 1, by rw [Fintype.card_units, hL]; simpa using Nat.sq_sub_sq p 1⟩
  rw [← sum_card_orderOf_eq_card_pow_eq_one (by omega : p + 1 ≠ 0),
    Finset.sum_congr rfl fun m hm => IsCyclic.card_orderOf_eq_totient ((Nat.dvd_of_mem_divisors hm).trans hdvd)]
  exact Nat.sum_totient (p + 1)

/-! ## 3. The seven quadratic fields of `ℚ(ζ₂₄)` at a twin pair -/

/-- A Jacobi symbol whose modulus of periodicity divides `24`, at `p` and at `p + 2`, read modulo `24`. -/
theorem jacobi_mod24 (a : ℤ) (ha : 4 * a.natAbs ∣ 24) {p : ℕ} (hodd : Odd p) :
    jacobiSym a p = jacobiSym a (p % 24) ∧ jacobiSym a (p + 2) = jacobiSym a ((p + 2) % 24) := by
  have hodd2 : Odd (p + 2) := hodd.add_even even_two
  have h1 : Odd (p % 24) := by rw [Nat.odd_iff] at hodd ⊢; omega
  have h2 : Odd ((p + 2) % 24) := by rw [Nat.odd_iff] at hodd ⊢; omega
  exact ⟨by rw [jacobiSym.mod_right a hodd, jacobiSym.mod_right a h1, Nat.mod_mod_of_dvd _ ha],
    by rw [jacobiSym.mod_right a hodd2, jacobiSym.mod_right a h2, Nat.mod_mod_of_dvd _ ha]⟩

/-- A twin pair past `(3, 5)` is `(5, 7)`, `(11, 13)`, `(17, 19)` or `(23, 1)` modulo `24`. -/
theorem twin_class {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) :
    p % 24 = 5 ∨ p % 24 = 11 ∨ p % 24 = 17 ∨ p % 24 = 23 := by
  have h6 := RH.TwinPrime.six_dvd_succ_of_twin h5 hp hq
  have hodd := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  omega

/-- **The seven quadratic fields of `ℚ(ζ₂₄)` at a twin pair `p, p + 2`, `p ≥ 5`.** `√3` cannot tell the twins apart; `√−3` and `i`
always can; `√2` and `√6` cannot exactly when `4 ∣ p + 1`; `√−2` and `√−6` cannot exactly when `4 ∤ p + 1`. -/
theorem twin_seven_fields {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) :
    jacobiSym 3 (p + 2) = jacobiSym 3 p ∧
    (jacobiSym (-3) p = -1 ∧ jacobiSym (-3) (p + 2) = 1) ∧
    jacobiSym (-1) (p + 2) = -jacobiSym (-1) p ∧
    (jacobiSym 2 (p + 2) = jacobiSym 2 p ↔ 4 ∣ p + 1) ∧
    (jacobiSym (-2) (p + 2) = jacobiSym (-2) p ↔ ¬ 4 ∣ p + 1) ∧
    (jacobiSym 6 (p + 2) = jacobiSym 6 p ↔ 4 ∣ p + 1) ∧
    (jacobiSym (-6) (p + 2) = jacobiSym (-6) p ↔ ¬ 4 ∣ p + 1) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have e3 := jacobi_mod24 3 (by decide) hodd
  have e3' := jacobi_mod24 (-3) (by decide) hodd
  have e1 := jacobi_mod24 (-1) (by decide) hodd
  have e2 := jacobi_mod24 2 (by decide) hodd
  have e2' := jacobi_mod24 (-2) (by decide) hodd
  have e6 := jacobi_mod24 6 (by decide) hodd
  have e6' := jacobi_mod24 (-6) (by decide) hodd
  rw [e3.1, e3.2, e3'.1, e3'.2, e1.1, e1.2, e2.1, e2.2, e2'.1, e2'.2, e6.1, e6.2, e6'.1, e6'.2]
  rcases twin_class h5 hp hq with h | h | h | h
  · have d4 : ¬ 4 ∣ p + 1 := by omega
    rw [h, show (p + 2) % 24 = 7 by omega]
    norm_num [d4]
  · have d4 : 4 ∣ p + 1 := by omega
    rw [h, show (p + 2) % 24 = 13 by omega]
    norm_num [d4]
  · have d4 : ¬ 4 ∣ p + 1 := by omega
    rw [h, show (p + 2) % 24 = 19 by omega]
    norm_num [d4]
  · have d4 : 4 ∣ p + 1 := by omega
    rw [h, show (p + 2) % 24 = 1 by omega]
    norm_num [d4]

/-! ## 4. The bisector points `x_N = (√N − 1)/(√N + 1)` modulo the twins -/

/-- ym_gap's half-angle `x_N = (√N − 1)/(√N + 1)` is a root of `(N − 1)x² − 2(N + 1)x + (N − 1)`. -/
theorem bisector_real (N : ℕ) :
    ((N : ℝ) - 1) * ((Real.sqrt N - 1) / (Real.sqrt N + 1)) ^ 2 -
      2 * ((N : ℝ) + 1) * ((Real.sqrt N - 1) / (Real.sqrt N + 1)) + ((N : ℝ) - 1) = 0 := by
  have hs : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have h1 : Real.sqrt N + 1 ≠ 0 := by positivity
  have hx : (Real.sqrt N - 1) / (Real.sqrt N + 1) * (Real.sqrt N + 1) = Real.sqrt N - 1 := by field_simp
  set x := (Real.sqrt N - 1) / (Real.sqrt N + 1) with hxdef
  have key : (Real.sqrt N + 1) ^ 2 * (((N : ℝ) - 1) * x ^ 2 - 2 * ((N : ℝ) + 1) * x + ((N : ℝ) - 1)) = 0 := by
    linear_combination (((N : ℝ) - 1) * (x * (Real.sqrt N + 1) + (Real.sqrt N - 1)) -
      2 * ((N : ℝ) + 1) * (Real.sqrt N + 1)) * hx + (-4 : ℝ) * hs
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 h1)

/-- **The bisector point of `ℤ_N` exists modulo `p`**: `(N − 1)x² − 2(N + 1)x + (N − 1)` has a root in `𝔽_p`. -/
def BisectorPoint (N p : ℕ) : Prop :=
  ∃ x : ZMod p, ((N : ZMod p) - 1) * x ^ 2 - 2 * ((N : ZMod p) + 1) * x + ((N : ZMod p) - 1) = 0

/-- The bisector point exists modulo `p` exactly when `N` is a square modulo `p`. -/
theorem bisectorPoint_iff {N p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (hN : (N : ZMod p) - 1 ≠ 0) :
    BisectorPoint N p ↔ IsSquare (N : ZMod p) := by
  have h4 : (2 : ZMod p) * 2 ≠ 0 := mul_ne_zero h2 h2
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(((N : ZMod p) - 1) * x - ((N : ZMod p) + 1)) / 2, ?_⟩
    rw [div_mul_div_comm, eq_div_iff h4]
    linear_combination (-((N : ZMod p) - 1)) * hx
  · rintro ⟨r, hr⟩
    refine ⟨((N : ZMod p) + 1 + 2 * r) / ((N : ZMod p) - 1), ?_⟩
    have hmx : ((N : ZMod p) - 1) * (((N : ZMod p) + 1 + 2 * r) / ((N : ZMod p) - 1)) = (N : ZMod p) + 1 + 2 * r := by
      field_simp
    set x := ((N : ZMod p) + 1 + 2 * r) / ((N : ZMod p) - 1) with hxdef
    have key : ((N : ZMod p) - 1) *
        (((N : ZMod p) - 1) * x ^ 2 - 2 * ((N : ZMod p) + 1) * x + ((N : ZMod p) - 1)) = 0 := by
      linear_combination (((N : ZMod p) - 1) * x + ((N : ZMod p) + 1 + 2 * r) - 2 * ((N : ZMod p) + 1)) * hmx +
        (-4 : ZMod p) * hr
    exact (mul_eq_zero.1 key).resolve_left hN

/-- **The bisector point `x_N` exists modulo a prime `p > N` exactly when `N` is a square modulo `p`**, `N ≥ 2`. -/
theorem bisectorPoint_iff_jacobi {N p : ℕ} (hp : p.Prime) (hN : 2 ≤ N) (hlt : N < p) :
    BisectorPoint N p ↔ jacobiSym N p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ∀ m : ℕ, 0 < m → m < p → ((m : ℕ) : ZMod p) ≠ 0 := fun m hm hlt h =>
    absurd (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m p).1 h)) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by have := hz 2 (by norm_num) (by omega); exact_mod_cast this
  have hN1 : (N : ZMod p) - 1 ≠ 0 := by
    have := hz (N - 1) (by omega) (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hN0 : (((N : ℕ) : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_natCast]; exact hz N (by omega) hlt
  rw [bisectorPoint_iff h2 hN1, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p hN0, Int.cast_natCast]

/-- **Which bisector points a twin pair shares.** For twin primes `p, p + 2`, `p ≥ 5`: the point `x₃ = 2 − √3` (the gauge field's
Hagedorn point, the `[111]` axis) is at both twins or at neither; the point `x₂ = 3 − 2√2` (the cusp) is at both or at neither exactly
when `4 ∣ p + 1`. -/
theorem twin_bisector_points {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) :
    (BisectorPoint 3 p ↔ BisectorPoint 3 (p + 2)) ∧
    ((BisectorPoint 2 p ↔ BisectorPoint 2 (p + 2)) ↔ 4 ∣ p + 1) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have e3 := jacobi_mod24 3 (by decide) hodd
  have e2 := jacobi_mod24 2 (by decide) hodd
  rw [bisectorPoint_iff_jacobi hp (by norm_num) (by omega), bisectorPoint_iff_jacobi hq (by norm_num) (by omega),
    bisectorPoint_iff_jacobi hp (by norm_num) (by omega), bisectorPoint_iff_jacobi hq (by norm_num) (by omega)]
  simp only [Nat.cast_ofNat]
  rw [e3.1, e3.2, e2.1, e2.2]
  rcases twin_class h5 hp hq with h | h | h | h
  · have d4 : ¬ 4 ∣ p + 1 := by omega
    rw [h, show (p + 2) % 24 = 7 by omega]
    norm_num [d4]
  · have d4 : 4 ∣ p + 1 := by omega
    rw [h, show (p + 2) % 24 = 13 by omega]
    norm_num [d4]
  · have d4 : ¬ 4 ∣ p + 1 := by omega
    rw [h, show (p + 2) % 24 = 19 by omega]
    norm_num [d4]
  · have d4 : 4 ∣ p + 1 := by omega
    rw [h, show (p + 2) % 24 = 1 by omega]
    norm_num [d4]

/-- **The golden point at a twin pair**: for twin primes `p, p + 2`, `p ≥ 7`, the point `x₅ = φ⁻²` (the point of `su(1,1|1)`) is at
both twins or at neither exactly when `5 ∣ p + 1`. -/
theorem twin_golden_point {p : ℕ} (h7 : 7 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) :
    (BisectorPoint 5 p ↔ BisectorPoint 5 (p + 2)) ↔ 5 ∣ p + 1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd2 : Odd (p + 2) := hodd.add_even even_two
  have ho := Nat.odd_iff.1 hodd
  have hp5 : p % 5 ≠ 0 := fun h => by
    rcases (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp).1 (Nat.dvd_of_mod_eq_zero h) with h' ; omega
  have hq5 : (p + 2) % 5 ≠ 0 := fun h => by
    rcases (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hq).1 (Nat.dvd_of_mod_eq_zero h) with h' ; omega
  rw [bisectorPoint_iff_jacobi hp (by norm_num) (by omega), bisectorPoint_iff_jacobi hq (by norm_num) (by omega),
    jacobiSym.mod_right' 5 hodd, jacobiSym.mod_right' 5 hodd2]
  have h5c : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 4 := by omega
  have hr : p % 20 = 1 ∨ p % 20 = 7 ∨ p % 20 = 9 ∨ p % 20 = 11 ∨ p % 20 = 17 ∨ p % 20 = 19 := by
    rcases h5c with h | h | h <;> omega
  rcases hr with h | h | h | h | h | h
  · have d5 : ¬ 5 ∣ p + 1 := by omega
    rw [show p % (4 * 5) = 1 by omega, show (p + 2) % (4 * 5) = 3 by omega]
    norm_num [d5]
  · have d5 : ¬ 5 ∣ p + 1 := by omega
    rw [show p % (4 * 5) = 7 by omega, show (p + 2) % (4 * 5) = 9 by omega]
    norm_num [d5]
  · have d5 : 5 ∣ p + 1 := by omega
    rw [show p % (4 * 5) = 9 by omega, show (p + 2) % (4 * 5) = 11 by omega]
    norm_num [d5]
  · have d5 : ¬ 5 ∣ p + 1 := by omega
    rw [show p % (4 * 5) = 11 by omega, show (p + 2) % (4 * 5) = 13 by omega]
    norm_num [d5]
  · have d5 : ¬ 5 ∣ p + 1 := by omega
    rw [show p % (4 * 5) = 17 by omega, show (p + 2) % (4 * 5) = 19 by omega]
    norm_num [d5]
  · have d5 : 5 ∣ p + 1 := by omega
    rw [show p % (4 * 5) = 19 by omega, show (p + 2) % (4 * 5) = 1 by omega]
    norm_num [d5]

/-! ## 5. The middles the tree already names -/

/-- **Twin middles**: `6, 12, 18, 30, 60, 138, 240` are each one more than a prime and one less than a prime. `6 = K₂` and `12 = K₃`
are the kissing numbers of `RH.TwinPrime.kissing_twins`; `6, 12, 18, 30` are the Coxeter numbers of `G₂` and `D₄`, of `F₄` and `E₆`,
of `E₇`, of `E₈`; `138` is the middle of Tom's origin document; `240` is the kissing number of dimension 8. -/
theorem twin_middles :
    (Nat.Prime 5 ∧ Nat.Prime 7) ∧ (Nat.Prime 11 ∧ Nat.Prime 13) ∧ (Nat.Prime 17 ∧ Nat.Prime 19) ∧
    (Nat.Prime 29 ∧ Nat.Prime 31) ∧ (Nat.Prime 59 ∧ Nat.Prime 61) ∧ (Nat.Prime 137 ∧ Nat.Prime 139) ∧
    (Nat.Prime 239 ∧ Nat.Prime 241) := by
  norm_num

/-- **The twin pair round the kissing number of dimension 8.** `240 = 239 + 1` is the kissing number of dimension 8, `239` and `241`
are prime, and all three bisector points `x₂`, `x₃`, `x₅` exist at both twins (`2`, `3`, `5` are squares modulo `239` and modulo
`241`; `2 · 240` is divisible by `8`, `12` and `5`). -/
theorem e8_twin :
    SpherePacking.kissingNumber 8 = 240 ∧ Nat.Prime 239 ∧ Nat.Prime 241 ∧
    (BisectorPoint 2 239 ∧ BisectorPoint 2 241) ∧ (BisectorPoint 3 239 ∧ BisectorPoint 3 241) ∧
    (BisectorPoint 5 239 ∧ BisectorPoint 5 241) := by
  have h239 : Nat.Prime 239 := by norm_num
  have h241 : Nat.Prime 241 := by norm_num
  refine ⟨RH.PackingJoins.kissingNumber_eight, h239, h241, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (bisectorPoint_iff_jacobi h239 (by norm_num) (by norm_num)).2 (by norm_num)
  · exact (bisectorPoint_iff_jacobi h241 (by norm_num) (by norm_num)).2 (by norm_num)
  · exact (bisectorPoint_iff_jacobi h239 (by norm_num) (by norm_num)).2 (by norm_num)
  · exact (bisectorPoint_iff_jacobi h241 (by norm_num) (by norm_num)).2 (by norm_num)
  · exact (bisectorPoint_iff_jacobi h239 (by norm_num) (by norm_num)).2 (by norm_num)
  · exact (bisectorPoint_iff_jacobi h241 (by norm_num) (by norm_num)).2 (by norm_num)

end RH.TwinFq

#print axioms RH.TwinFq.twin_conj
#print axioms RH.TwinFq.card_compact_circle
#print axioms RH.TwinFq.twin_seven_fields
#print axioms RH.TwinFq.twin_bisector_points
#print axioms RH.TwinFq.twin_golden_point
#print axioms RH.TwinFq.e8_twin
