import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_EichlerMass

/-!
# The supersingular places across a pair of primes: one more across every cousin pair, the same or one fewer across twins

Tom, 2027-01-01: "163 and 167, 193, 197, 47-107-167", "143 147", "should be obvious off the stuhka", "Prove both steps".

At a prime level `q ≥ 5` the shtuka's supersingular places number `ssCountFormula 1 q` (the FLT tree's
`ModularCurve.card_eq_ssCountFormula_of_ssPlaces`; joined to the places in `PlaceStepsJoin.lean`). Here that number is read
off `q` (**`ssCount_prime`**):

  `(q − 1)/12 + ½·[q ≡ 3 mod 4] + ⅔·[q ≡ 2 mod 3]`,

the mass, the place `j = 1728` (the curve with complex multiplication by `ℤ[i]`, supersingular exactly when `q ≡ 3 mod 4`)
and the place `j = 0` (by `ℤ[ζ₃]`, supersingular exactly when `q ≡ 2 mod 3`). The two residue counts are
`nuTwo_prime`, `nuThree_prime`: `x² + 1 = 0` and `x² + x + 1 = 0` have two roots mod `q` or none, by `(−1/q) = χ₄(q)` and
`(−3/q) = (q/3)` (quadratic reciprocity).

* **`cousin_step`**: for primes `p`, `p + 4` with `p ≥ 5`, `ssCountFormula 1 (p + 4) = ssCountFormula 1 p + 1`. The mass adds
  `4/12 = ⅓`, the place `j = 0` comes in (`p ≡ 1`, `p + 4 ≡ 2 mod 3`) and adds `⅔`, and `j = 1728` is unchanged
  (`p ≡ p + 4 mod 4`). So `163, 167`: `14 → 15`; `193, 197`: `16 → 17`; `43, 47`: `4 → 5`; `103, 107`: `9 → 10`.
* **`twin_step`**: for primes `p`, `p + 2` with `p ≥ 5`, the count is the same when `p ≡ 5 mod 12` and one fewer when
  `p ≡ 11 mod 12`. The mass adds `1/6`, the place `j = 0` goes out (`−⅔`), and `j = 1728` is supersingular at exactly one of
  the two (`±½`). So `17, 19`: `2 → 2`; `11, 13`: `2 → 1`.
* **`sixty_step`**: along `q ≡ 11 mod 12` (as `47, 107, 167, 227`) the count is `(q + 13)/12`, and `60` more adds `5`.

**What it teaches.** The gap `4` of a cousin pair is one whole place of the shtuka: the hexagonal curve `j = 0` entering with
the mass. The twin gap `2` is where that place leaves, and the square curve `j = 1728` changes sides.

**What it is not.** A count of pairs: both steps are statements at a pair that is given.

**Triviality check.** Given the count formula, the steps are arithmetic in `q mod 12`; the content is the count formula (FLT's
Čerednik–Drinfeld count) and the two residue counts.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Frobenius163

open ModularCurve

theorem two_inv_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) * 2⁻¹ = 1 :=
  mul_inv_cancel₀ (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2))

/-- `#{y ∈ 𝔽_p : y² = d} = 1 + (d/p)`. -/
theorem card_sq_eq_legendre (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ) :
    (Nat.card {y : ZMod p // y ^ 2 = (d : ZMod p)} : ℤ) = legendreSym p d + 1 := by
  have key := quadraticChar_card_sqrts (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2) (d : ZMod p)
  unfold legendreSym
  convert key
  rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.refl _)

/-- `ν₂(p) = 1 + (−4/p)`. -/
theorem nuTwo_legendre (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (nuTwo p : ℤ) = legendreSym p (-4) + 1 := by
  rw [← card_sq_eq_legendre p hp2]
  have h := two_inv_mul p hp2
  unfold nuTwo
  congr 1
  refine Nat.card_congr
    { toFun := fun x => ⟨2 * x.1, by have hx := x.2; push_cast; linear_combination 4 * hx⟩
      invFun := fun y => ⟨y.1 * 2⁻¹, by
        have hy := y.2; push_cast at hy; linear_combination (2⁻¹ : ZMod p) ^ 2 * hy - (2 * 2⁻¹ + 1) * h⟩
      left_inv := fun x => Subtype.ext (by linear_combination x.1 * h)
      right_inv := fun y => Subtype.ext (by linear_combination y.1 * h) }

/-- `ν₃(p) = 1 + (−3/p)`. -/
theorem nuThree_legendre (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (nuThree p : ℤ) = legendreSym p (-3) + 1 := by
  rw [← card_sq_eq_legendre p hp2]
  have h := two_inv_mul p hp2
  unfold nuThree
  congr 1
  refine Nat.card_congr
    { toFun := fun x => ⟨2 * x.1 + 1, by have hx := x.2; push_cast; linear_combination 4 * hx⟩
      invFun := fun y => ⟨(y.1 - 1) * 2⁻¹, by
        have hy := y.2; push_cast at hy
        linear_combination (2⁻¹ : ZMod p) ^ 2 * hy - (y.1 * 2⁻¹ + 1 + 2⁻¹) * h⟩
      left_inv := fun x => Subtype.ext (by linear_combination x.1 * h)
      right_inv := fun y => Subtype.ext (by linear_combination (y.1 - 1) * h) }

/-- `(−4/p) = χ₄(p)`. -/
theorem legendre_neg_four (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : legendreSym p (-4) = if p % 4 = 1 then 1 else -1 := by
  have hp2 : p ≠ 2 := by omega
  have h4 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).1 h
    have := Int.le_of_dvd (by norm_num) this
    omega
  rw [show (-4 : ℤ) = -1 * 2 ^ 2 by norm_num, legendreSym.mul, legendreSym.sq_one' p h4, mul_one,
    legendreSym.at_neg_one hp2]
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, if_pos h]
  · rw [ZMod.χ₄_nat_three_mod_four h, if_neg (by omega)]

/-- `(−3/p) = (p/3)`: quadratic reciprocity. -/
theorem legendre_neg_three (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : legendreSym p (-3) = if p % 3 = 1 then 1 else -1 := by
  have hp2 : p ≠ 2 := by omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  have h3 : legendreSym p (-3) = legendreSym 3 p := by
    rw [show (-3 : ℤ) = -1 * 3 by norm_num, legendreSym.mul, legendreSym.at_neg_one hp2]
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
    · have r := legendreSym.quadratic_reciprocity_one_mod_four (q := 3) h (by norm_num)
      rw [ZMod.χ₄_nat_one_mod_four h, one_mul]
      exact_mod_cast r.symm
    · have r := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) h (by norm_num)
      rw [ZMod.χ₄_nat_three_mod_four h]
      have r' : legendreSym 3 (p : ℤ) = -legendreSym p ((3 : ℕ) : ℤ) := r
      push_cast at r'
      rw [r']; ring
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := ((Fact.out : p.Prime).eq_one_or_self_of_dvd 3 this)
    omega
  rw [h3, legendreSym.mod 3 (p : ℤ)]
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
  · have e : ((p : ℤ) % ((3 : ℕ) : ℤ)) = 1 := by push_cast; omega
    rw [e, legendreSym.at_one, if_pos h]
  · have e : ((p : ℤ) % ((3 : ℕ) : ℤ)) = 2 := by push_cast; omega
    rw [e, legendreSym.at_two (by norm_num), if_neg (by omega)]
    rfl

/-- `ν₂(q)`: two roots of `x² + 1` mod `q` when `q ≡ 1 mod 4`, none when `q ≡ 3 mod 4`. -/
theorem nuTwo_prime (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) : (nuTwo q : ℚ) = if q % 4 = 1 then 2 else 0 := by
  have h := nuTwo_legendre q (by omega)
  rw [legendre_neg_four q hq] at h
  split_ifs at h ⊢
  · have e : (nuTwo q : ℤ) = 2 := by linarith
    exact_mod_cast e
  · have e : (nuTwo q : ℤ) = 0 := by linarith
    exact_mod_cast e

/-- `ν₃(q)`: two roots of `x² + x + 1` mod `q` when `q ≡ 1 mod 3`, none when `q ≡ 2 mod 3`. -/
theorem nuThree_prime (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) : (nuThree q : ℚ) = if q % 3 = 1 then 2 else 0 := by
  have h := nuThree_legendre q (by omega)
  rw [legendre_neg_three q hq] at h
  split_ifs at h ⊢
  · have e : (nuThree q : ℤ) = 2 := by linarith
    exact_mod_cast e
  · have e : (nuThree q : ℤ) = 0 := by linarith
    exact_mod_cast e

theorem nuTwo_one' : nuTwo 1 = 1 := by
  unfold nuTwo; rw [Nat.card_eq_fintype_card]; decide

theorem nuThree_one' : nuThree 1 = 1 := by
  unfold nuThree; rw [Nat.card_eq_fintype_card]; decide

/-- **The count read off `q`**: `(q − 1)/12 + ½[q ≡ 3 mod 4] + ⅔[q ≡ 2 mod 3]` at a prime `q ≥ 5`. -/
theorem ssCount_prime (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) :
    ssCountFormula 1 q = ((q : ℚ) - 1) / 12 + (if q % 4 = 3 then 1 / 2 else 0) + (if q % 3 = 2 then 2 / 3 else 0) := by
  have hodd : q % 2 = 1 := Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two (by omega))
  have hq3 : q % 3 ≠ 0 := by
    intro h0
    have := ((Fact.out : q.Prime).eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0))
    omega
  unfold ssCountFormula eichlerMass
  rw [dedekindPsi_one, nuTwo_one', nuThree_one', nuTwo_prime q hq, nuThree_prime q hq]
  rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h4 | h4 <;>
  rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h3 | h3 <;>
  simp only [h4, h3] <;> norm_num

/-- **The cousin step.** Across every cousin pair `p, p + 4` (`p ≥ 5`), one more supersingular place. -/
theorem cousin_step {p : ℕ} (hp : p.Prime) (hq : (p + 4).Prime) (h5 : 5 ≤ p) :
    ssCountFormula 1 (p + 4) = ssCountFormula 1 p + 1 := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hp3 : p % 3 ≠ 0 := by
    intro h0; have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have hq3 : (p + 4) % 3 ≠ 0 := by
    intro h0; have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [ssCount_prime (p + 4) (by omega), ssCount_prime p h5]
  have h1 : p % 3 = 1 := by omega
  have h2 : (p + 4) % 3 = 2 := by omega
  have e4 : (p + 4) % 4 = p % 4 := by omega
  rw [if_neg (by omega : ¬ p % 3 = 2), if_pos h2, e4]
  push_cast; ring

/-- **The twin step.** Across a twin pair `p, p + 2` (`p ≥ 5`): the same number of places when `p ≡ 5 mod 12`, one fewer
when `p ≡ 11 mod 12`. -/
theorem twin_step {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 ≤ p) :
    ssCountFormula 1 (p + 2) = ssCountFormula 1 p + (if p % 12 = 5 then 0 else -1) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hp3 : p % 3 ≠ 0 := by
    intro h0; have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have hq3 : (p + 2) % 3 ≠ 0 := by
    intro h0; have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0); omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [ssCount_prime (p + 2) (by omega), ssCount_prime p h5]
  have h2 : p % 3 = 2 := by omega
  have h1 : (p + 2) % 3 = 1 := by omega
  rw [if_pos h2, if_neg (by omega : ¬ (p + 2) % 3 = 2)]
  rcases (by omega : p % 12 = 5 ∨ p % 12 = 11) with h | h
  · rw [if_neg (by omega : ¬ p % 4 = 3), if_pos (by omega : (p + 2) % 4 = 3), if_pos h]
    push_cast; ring
  · rw [if_pos (by omega : p % 4 = 3), if_neg (by omega : ¬ (p + 2) % 4 = 3), if_neg (by omega)]
    push_cast; ring

/-- **Along `q ≡ 11 mod 12`** (as `47, 107, 167, 227`) the count is `(q + 13)/12`. -/
theorem count_eleven_mod_twelve (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (h : q % 12 = 11) :
    ssCountFormula 1 q = ((q : ℚ) + 13) / 12 := by
  rw [ssCount_prime q hq, if_pos (by omega), if_pos (by omega)]; ring

/-- **Sixty more adds five places** along `q ≡ 11 mod 12`: `47, 107, 167` carry `5, 10, 15`. -/
theorem sixty_step {q : ℕ} (hp : q.Prime) (hq : (q + 60).Prime) (h5 : 5 ≤ q) (h : q % 12 = 11) :
    ssCountFormula 1 (q + 60) = ssCountFormula 1 q + 5 := by
  have := Fact.mk hp
  have := Fact.mk hq
  rw [count_eleven_mod_twelve (q + 60) (by omega) (by omega), count_eleven_mod_twelve q h5 h]
  push_cast; ring

/-- The numbers at Tom's primes: `163, 167 ↦ 14, 15`; `193, 197 ↦ 16, 17`; `47, 107, 167 ↦ 5, 10, 15`. -/
theorem tom_counts :
    ssCountFormula 1 163 = 14 ∧ ssCountFormula 1 167 = 15 ∧ ssCountFormula 1 193 = 16 ∧ ssCountFormula 1 197 = 17 ∧
      ssCountFormula 1 47 = 5 ∧ ssCountFormula 1 107 = 10 := by
  have : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 193) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 107) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ssCount_prime _ (by norm_num)] <;> norm_num

end RH.Frobenius163

#print axioms RH.Frobenius163.ssCount_prime
#print axioms RH.Frobenius163.cousin_step
#print axioms RH.Frobenius163.twin_step
#print axioms RH.Frobenius163.sixty_step
#print axioms RH.Frobenius163.tom_counts
