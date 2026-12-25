import Vendor.Whole.Dec25.CongruentNumbers.TwistAtlas
import OAI.NumberTheory.RankCircuits.XL.Classic.Stages

/-!
# `y² = x³ − 4d²x` at `2`, and its Euler data as a twist of `y² = x³ − 4x`

For odd `d` the model `y² = x³ − 4d²x` over `ℤ₂` has `Δ = 2¹² d⁶`, so the valuation argument of `economical_of_Δ` does not
reach it. It is economical all the same (`economical_cn_two`): an integral model with `u = 2w` would have
`s = w a₁`, `t = 4w³ a₃`, `3r = 4w² a₂ + s²` and `16w⁴ a₄ = −4d² + 3r² − 2st` (OpenAI's `Economical`, read off
`variableChange_a₁ … a₄`), hence `(4w²a₂ + (wa₁)²)² = 48w⁴a₄ + 12d² + 24w⁴a₁a₃` in `ℤ₂`, which is impossible mod `8`
(an even `S⁴` would equal `4d²`, `d` odd). So `y² = x³ − 4d²x` (`d` odd squarefree) has local polynomial `1` at every prime
dividing `2d` (`localPolynomial_cn2_bad`).

**`twistAtlas_poly2`**: if `A` carries the local polynomials of `y² = x³ − 4x` at every prime and `d ≡ 1 mod 4` is
squarefree, then `twistAtlas A |d|` carries those of `y² = x³ − 4d²x`, the traces `a_p(2d) = (2d/p) a_p(1) = (d/p) a_p(2)`
(`traceOf_cnModel`, `legendreSym.mul`), and the level of `y² = x³ − 4x` is a power of `2` (`level_eq_two_pow2`).
-/

set_option autoImplicit false

open WeierstrassCurve OAI.NumberTheory.Transcendence.Modularity.EC OAI.NumberTheory.RankCircuits.XL.Classic
  IsLocalRing Polynomial
open scoped OAI.NumberTheory.RankCircuits.XL

namespace RH.CongruentNumber

/-- Mod `8`, `(4z + s²)² = 12D²` forces `D` even. -/
theorem zmod_eight_key : ∀ z s D : ZMod 8, (4 * z + s ^ 2) ^ 2 = 12 * D ^ 2 → 4 * D = 0 := by decide

/-- **`y² = x³ − 4d²x` is economical at `2`**, `d` odd. -/
theorem economical_cn_two {d : ℤ} (hd : Odd d) : Economical ℚ_[2] (cnModel 2 (2 * d)) := by
  intro v N e
  set y : ℚ_[2] := ((v.u⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) with hy
  have hy0 : y ≠ 0 := Units.ne_zero _
  rcases ValuationRing.isInteger_or_isInteger ℤ_[2] y with ⟨b, hb⟩ | ⟨c, hc⟩
  · exact ⟨b, hb⟩
  by_cases hcu : IsUnit c
  · refine ⟨(hcu.unit⁻¹ : ℤ_[2]ˣ), ?_⟩
    rw [map_units_inv, IsUnit.unit_spec, hc, inv_inv]
  exfalso
  have hcm : c ∈ maximalIdeal ℤ_[2] := (mem_maximalIdeal _).2 hcu
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hcm
  obtain ⟨w, rfl⟩ := hcm
  set W : ℚ_[2] := algebraMap ℤ_[2] ℚ_[2] w with hW
  have hyW : y = (2 * W)⁻¹ := by
    rw [← inv_inv y, ← hc, map_mul, map_natCast, Nat.cast_ofNat]
  have hW0 : W ≠ 0 := by
    rintro h; rw [h, mul_zero, inv_zero] at hyW; exact hy0 hyW
  have e1 := congrArg WeierstrassCurve.a₁ e
  have e2 := congrArg WeierstrassCurve.a₂ e
  have e3 := congrArg WeierstrassCurve.a₃ e
  have e4 := congrArg WeierstrassCurve.a₄ e
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, map_a₁, map_a₂, map_a₃,
    map_a₄, cnModel, map_zero, map_neg, map_pow, map_intCast, ← hy] at e1 e2 e3 e4
  rw [hyW] at e1 e2 e3 e4
  push_cast at e4
  have key : (4 * w ^ 2 * N.a₂ + (w * N.a₁) ^ 2) ^ 2 =
      48 * w ^ 4 * N.a₄ + 12 * (d : ℤ_[2]) ^ 2 + 24 * w ^ 4 * N.a₁ * N.a₃ := by
    apply IsFractionRing.injective ℤ_[2] ℚ_[2]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast]
    rw [← hW, ← e1, ← e2, ← e3, ← e4]
    field_simp
    ring
  have key8 := congrArg (PadicInt.toZModPow (p := 2) 3) key
  simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast] at key8
  rw [show (48 : ZMod (2 ^ 3)) = 0 by decide, show (24 : ZMod (2 ^ 3)) = 0 by decide] at key8
  simp only [zero_mul, zero_add, add_zero] at key8
  have h4 := zmod_eight_key (PadicInt.toZModPow 3 w ^ 2 * PadicInt.toZModPow 3 N.a₂)
    (PadicInt.toZModPow 3 w * PadicInt.toZModPow 3 N.a₁) (d : ZMod 8) (by linear_combination key8)
  have h4' : ((4 * d : ℤ) : ZMod 8) = 0 := by push_cast; exact h4
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4'
  obtain ⟨j, hj⟩ := hd
  omega

variable (p : ℕ) [Fact p.Prime]

/-- At a prime dividing `2d`, `d` odd and squarefree, `y² = x³ − 4d²x` over `ℤ_p` is a model in OpenAI's sense. -/
theorem isModel_bad2 {d : ℤ} (hodd : Odd d) (hsq : Squarefree d) (hp : (p : ℤ) ∣ 2 * d) :
    IsModel ((cn (2 * d)).baseChange ℚ_[p]) (cnModel p (2 * d)) where
  iso := ⟨1, by rw [one_smul, cn_baseChange]⟩
  eco := by
    by_cases h2 : p = 2
    · subst h2; exact economical_cn_two hodd
    · obtain ⟨m, hm, hpm⟩ := exists_Δ_eq p hodd hsq hp
      have hp' := Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)
      refine economical_of_Δ (PadicInt.maximalIdeal_eq_span_p) ((isUnit_intCast_iff p (64 * m)).2 ?_) ?_
      · intro h
        rcases hp'.dvd_or_dvd h with h64 | hm'
        · have : (p : ℤ) ∣ 2 := hp'.dvd_of_dvd_pow (n := 6) (by norm_num at h64 ⊢; exact h64)
          have : p ∣ 2 := by exact_mod_cast this
          exact h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
        · exact hpm hm'
      · have : (64 * (2 * d) ^ 6 : ℤ) = (p : ℤ) ^ 6 * (64 * m) := by
          rw [show (64 * (2 * d) ^ 6 : ℤ) = 64 * (64 * d ^ 6) by ring, hm]; ring
        rw [cnModel_Δ, this]; push_cast; ring

/-- **The local polynomial of `y² = x³ − 4d²x` at a prime dividing `2d` is `1`** (additive reduction), `d` odd
squarefree. -/
theorem localPolynomial_cn2_bad {d : ℤ} (hd : d ≠ 0) (hodd : Odd d) (hsq : Squarefree d)
    (hp : (p : ℤ) ∣ 2 * d) : ((cn (2 * d)).baseChange ℚ_[p]).localPolynomial ℤ_[p] = 1 := by
  have := isElliptic_baseChange p (mul_ne_zero two_ne_zero hd)
  rw [localPolynomial_eq, (isModel_bad2 p hodd hsq hp).localPair_eq]
  have hΔ0 : ((cnModel p (2 * d)).map (residue ℤ_[p])).Δ = 0 := by
    rw [map_Δ, cnModel_Δ, residue_intCast_eq_zero_iff]
    exact dvd_trans hp ⟨64 * (2 * d) ^ 5, by ring⟩
  have hc0 : ((cnModel p (2 * d)).map (residue ℤ_[p])).c₄ = 0 := by
    rw [map_c₄, cnModel_c₄, residue_intCast_eq_zero_iff]
    exact dvd_trans hp ⟨48 * (2 * d), by ring⟩
  rw [redPair, if_neg (not_not.2 hΔ0), if_neg (not_not.2 hc0)]
  simp

theorem not_dvd_four {q : Nat.Primes} (hq2 : (q : ℕ) ≠ 2) : ¬ ((q : ℕ) : ℤ) ∣ 2 * 2 := fun h => by
  rcases (Nat.prime_iff_prime_int.1 q.2).dvd_or_dvd h with h | h <;>
  · have : (q : ℕ) ∣ 2 := by exact_mod_cast h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).1 this)

/-- **The twisted atlas carries the local polynomials of `y² = x³ − 4d²x`** at every prime, when `A` carries those of
`y² = x³ − 4x` and `d ≡ 1 mod 4` is squarefree. -/
theorem twistAtlas_poly2 {d : ℤ} (hd1 : d % 4 = 1) (hd0 : d ≠ 0) (hsq : Squarefree d) {A : Atlas}
    (hA : ∀ q : Nat.Primes, ((cn 2).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (q : Nat.Primes) :
    ((cn (2 * d)).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) =
      (twistAtlas A d.natAbs (Int.natAbs_ne_zero.2 hd0)).poly q := by
  have hodd : Odd d := Int.odd_iff.2 (by omega)
  have hD : d.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hd0
  have hA' := hA q
  by_cases hq : ((q : ℕ) : ℤ) ∣ 2 * d
  · rw [localPolynomial_cn2_bad q hd0 hodd hsq hq]
    have htr : (twistAtlas A d.natAbs hD).trace q = 0 ∧ ¬ (twistAtlas A d.natAbs hD).good q := by
      by_cases hqD : (q : ℕ) ∣ d.natAbs
      · exact ⟨by simp [twistAtlas, jacobiSym_prime_eq_zero hD hqD], fun h => h.2 hqD⟩
      · have hq2 : ((q : ℕ) : ℤ) ∣ 2 := by
          rcases (Nat.prime_iff_prime_int.1 q.2).dvd_or_dvd hq with h | h
          · exact h
          · exact absurd (Int.natCast_dvd.1 (Int.dvd_natAbs.2 h)) hqD
        have hb := localPolynomial_cn2_bad q one_ne_zero odd_one squarefree_one (dvd_mul_of_dvd_left hq2 1)
        rw [mul_one] at hb
        rw [hb] at hA'
        have ht : A.trace q = 0 := by
          have := congrArg (fun P : ℤ[X] => P.coeff 1) hA'
          simp only [Atlas.poly, poly_coeff_one, coeff_one] at this
          simp at this; linarith
        have hdet : A.det q = 0 := by
          have := congrArg (fun P : ℤ[X] => P.coeff 2) hA'
          simp only [Atlas.poly, poly_coeff_two, coeff_one] at this
          simpa using this.symm
        have hg : ¬ A.good q := by
          intro hg; simp [Atlas.det, hg] at hdet; exact q.2.ne_zero (by exact_mod_cast hdet)
        exact ⟨by simp [twistAtlas, ht], fun h => hg h.1⟩
    simp [Atlas.poly, Atlas.det, htr.1, htr.2]
  · have hq' : ¬ ((q : ℕ) : ℤ) ∣ 2 * (2 * d) := fun h => by
      rcases (Nat.prime_iff_prime_int.1 q.2).dvd_or_dvd h with h | h
      · exact hq (dvd_mul_of_dvd_left h d)
      · exact hq h
    have hq2 : (q : ℕ) ≠ 2 := by rintro h; exact hq (by rw [h]; exact dvd_mul_right 2 d)
    have hq1 := not_dvd_four hq2
    rw [localPolynomial_cn_good q (mul_ne_zero two_ne_zero hd0) hq']
    rw [localPolynomial_cn_good q two_ne_zero hq1] at hA'
    have ht : A.trace q = traceOf ((cnModel q 2).map (residue ℤ_[q])) := by
      have := congrArg (fun P : ℤ[X] => P.coeff 1) hA'
      simp only [Atlas.poly, poly_coeff_one] at this
      linarith
    have hdet : A.det q = q := by
      have := congrArg (fun P : ℤ[X] => P.coeff 2) hA'
      simp only [Atlas.poly, poly_coeff_two] at this
      exact this.symm
    have hg : A.good q := by
      by_contra hg; simp [Atlas.det, hg] at hdet; exact q.2.ne_zero (by exact_mod_cast hdet.symm)
    have hqD : ¬ (q : ℕ) ∣ d.natAbs :=
      fun h => hq (dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.1 (by simpa using h)) 2)
    have hqodd : Odd (q : ℕ) := q.2.odd_of_ne_two hq2
    have htw : traceOf ((cnModel q (2 * d)).map (residue ℤ_[q])) = legendreSym q d * A.trace q := by
      rw [traceOf_cnModel q (2 * d) hq', ht, traceOf_cnModel q 2 hq1, legendreSym.mul]; ring
    rw [htw, jacobiSym.legendreSym.to_jacobiSym, jacobiSym_disc hd1 hqodd]
    simp [Atlas.poly, Atlas.det, twistAtlas, hg, hqD]

/-- At every odd prime `y² = x³ − 4x` has good reduction, so the atlas carrying its local polynomials is good there. -/
theorem good_of_odd2 {A : Atlas}
    (hA : ∀ q : Nat.Primes, ((cn 2).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {q : Nat.Primes} (hq : (q : ℕ) ≠ 2) : A.good q := by
  have hA' := hA q
  rw [localPolynomial_cn_good q two_ne_zero (not_dvd_four hq)] at hA'
  have hdet : A.det q = q := by
    have := congrArg (fun P : ℤ[X] => P.coeff 2) hA'
    simp only [Atlas.poly, poly_coeff_two] at this
    exact this.symm
  by_contra hg; simp [Atlas.det, hg] at hdet; exact q.2.ne_zero (by exact_mod_cast hdet.symm)

/-- The level of the cusp form of `y² = x³ − 4x` is a power of `2`. -/
theorem level_eq_two_pow2 {A : Atlas}
    (hA : ∀ q : Nat.Primes, ((cn 2).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {N : ℕ} (hN : A.StrongAt N) : N = 2 ^ (N.factorization 2) := by
  apply Nat.eq_pow_of_factorization_eq_single hN.pos.ne'
  ext q
  by_cases hq : q.Prime
  · by_cases h2 : q = 2
    · subst h2; simp
    · have : N.factorization q = 0 := (hN.good ⟨q, hq⟩).1 (good_of_odd2 hA (q := ⟨q, hq⟩) h2)
      rw [this, Finsupp.single_apply, if_neg (Ne.symm h2)]
  · have h2 : q ≠ 2 := by rintro rfl; exact hq Nat.prime_two
    rw [Nat.factorization_eq_zero_of_not_prime N hq, Finsupp.single_apply, if_neg (Ne.symm h2)]

end RH.CongruentNumber
