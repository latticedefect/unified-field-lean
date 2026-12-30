import Vendor.Whole.Dec29.LehmerMahler.Salem

/-!
# Lehmer's bound on the whole `E_n` family

The Coxeter polynomials of the `T(2, 3, n − 3)` diagrams `E_n`: `E_n(x) = x^n + x^{n−1} − (x³ + ⋯ + x^{n−3}) + x + 1` (`En m`, `n = m + 6`), with
`(x − 1) E_n(x) = x^{n−2}(x³ − x − 1) + x³ + x² − 1` (`En_mul`). Two members are already in the tree:

* `En_two`: `E₈ = x⁸ + x⁷ − x⁵ − x⁴ − x³ + x + 1`, the relation `Φ₃₀` the tree's `E₈` Coxeter element satisfies (`coxE8_phi30`);
* `En_four`: `E₁₀` is Lehmer's polynomial, the characteristic polynomial of the `(2, 3, 7)` star's Coxeter element (`coxStar_charpoly`).

**`En_lehmer`**: for every `n ≥ 10`, `M(E_n) ≥ λ`. At `x = λ` the factor `x³ − x − 1` is negative, so `(λ − 1) E_n(λ) ≤ (λ − 1) E₁₀(λ) = 0`, while
`E_n(2) > 0`; a real root lies in `[λ, 2]`, and a root outside the unit circle bounds the Mahler measure below (`root_le_mahler`). With
`En_four_mahler` (`M(E₁₀) = λ`): on this family Lehmer's bound holds and is attained at `E₁₀`.

Used by name: `lehmerPoly`, `lehmerNumber`, `lehmerNumber_bounds`, `mahler_lehmer`, `y0_spec`, `big_inv`, `T` (`Salem.lean`); Mathlib's
`mahlerMeasure_eq_leadingCoeff_mul_prod_roots`, `Multiset.single_le_prod`, `geom_sum_mul`, `intermediate_value_Icc`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LehmerMahler

open Polynomial Complex RH.PlaneJoins

/-- The Coxeter polynomial of `E_{m+6}`. -/
def En (m : ℕ) : ℤ[X] := X ^ (m + 6) + X ^ (m + 5) - X ^ 3 * ∑ i ∈ Finset.range (m + 1), X ^ i + X + 1

theorem En_mul (m : ℕ) : (X - 1) * En m = X ^ (m + 4) * (X ^ 3 - X - 1) + X ^ 3 + X ^ 2 - 1 := by
  have h := geom_sum_mul (X : ℤ[X]) (m + 1)
  unfold En
  linear_combination (-X ^ 3 : ℤ[X]) * h

/-- **`E₈` is the relation `Φ₃₀` of the tree's `E₈` Coxeter element.** -/
theorem En_two : En 2 = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  simp only [En, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **`E₁₀` is Lehmer's polynomial.** -/
theorem En_four : En 4 = lehmerPoly := by
  simp only [En, lehmerPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem eval_En {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    ((En m).map (Int.castRingHom R)).eval x = x ^ (m + 6) + x ^ (m + 5) - x ^ 3 * ∑ i ∈ Finset.range (m + 1), x ^ i + x + 1 := by
  simp [En, Polynomial.map_sum, Polynomial.eval_finset_sum]

theorem eval_En_mul {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    (x - 1) * ((En m).map (Int.castRingHom R)).eval x = x ^ (m + 4) * (x ^ 3 - x - 1) + x ^ 3 + x ^ 2 - 1 := by
  rw [eval_En]
  have h := geom_sum_mul x (m + 1)
  linear_combination (-x ^ 3) * h

theorem one_le_prod_real (s : Multiset ℝ) (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a s)) (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

/-- **A root of an integer polynomial bounds its Mahler measure below.** -/
theorem root_le_mahler {p : ℤ[X]} (hp : p ≠ 0) {r : ℂ} (hr : (p.map (Int.castRingHom ℂ)).IsRoot r) : max 1 ‖r‖ ≤ M p := by
  have hp' : p.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hp
  rw [M, mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  have hlead : 1 ≤ ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ((mem_roots hp').mpr hr)
  rw [ht, Multiset.map_cons, Multiset.prod_cons]
  have hrest : 1 ≤ (t.map fun a => max 1 ‖a‖).prod := one_le_prod_real _ fun x hx => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
    exact le_max_left _ _
  have hm : 0 ≤ max 1 ‖r‖ := le_trans zero_le_one (le_max_left _ _)
  calc max 1 ‖r‖ ≤ 1 * (max 1 ‖r‖ * 1) := by ring_nf; exact le_rfl
    _ ≤ ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ * (max 1 ‖r‖ * (t.map fun a => max 1 ‖a‖).prod) :=
        mul_le_mul hlead (mul_le_mul_of_nonneg_left hrest hm) (by positivity) (by positivity)

/-- Lehmer's number is a root of Lehmer's polynomial, over `ℝ`. -/
theorem lehmer_real_root : lehmerNumber ^ 10 + lehmerNumber ^ 9 - lehmerNumber ^ 7 - lehmerNumber ^ 6 - lehmerNumber ^ 5 -
    lehmerNumber ^ 4 - lehmerNumber ^ 3 + lehmerNumber + 1 = 0 := by
  have h1 := one_lt_lehmerNumber
  have hne : lehmerNumber ≠ 0 := (lt_trans one_pos h1).ne'
  have hsum : lehmerNumber + lehmerNumber⁻¹ = y0 := by
    rw [lehmerNumber, big_inv y0_gt_two]
    unfold big
    ring
  have hT : T (lehmerNumber + lehmerNumber⁻¹) = 0 := by rw [hsum]; exact y0_spec.2
  have : lehmerNumber ^ 10 + lehmerNumber ^ 9 - lehmerNumber ^ 7 - lehmerNumber ^ 6 - lehmerNumber ^ 5 -
      lehmerNumber ^ 4 - lehmerNumber ^ 3 + lehmerNumber + 1 = lehmerNumber ^ 5 * T (lehmerNumber + lehmerNumber⁻¹) := by
    unfold T
    field_simp
    ring
  rw [this, hT, mul_zero]

/-- **Lehmer's bound on the `E_n` family**: for every `n ≥ 10`, `M(E_n) ≥ λ`. -/
theorem En_lehmer (m : ℕ) (hm : 4 ≤ m) : lehmerNumber ≤ M (En m) := by
  set l := lehmerNumber with hl
  have hb : (1.17628 : ℝ) < l ∧ l < 1.17629 := lehmerNumber_bounds
  have h1 : 1 < l := one_lt_lehmerNumber
  set f : ℝ → ℝ := fun x => ((En m).map (Int.castRingHom ℝ)).eval x with hf
  have hcont : Continuous f := ((En m).map (Int.castRingHom ℝ)).continuous
  -- at `λ`: `(λ − 1) f(λ) ≤ (λ − 1) E₁₀(λ) = 0`
  have hcub : l ^ 3 - l - 1 < 0 := by
    have hl0 : 0 < l := by linarith
    have h2 : l ^ 2 < 1.4 := by nlinarith [hb.2]
    have h3 : l ^ 3 < 1.4 * l := by nlinarith
    nlinarith
  have hpow : l ^ 8 ≤ l ^ (m + 4) := pow_le_pow_right₀ h1.le (by omega)
  have hL : l ^ 8 * (l ^ 3 - l - 1) + l ^ 3 + l ^ 2 - 1 = 0 := by
    have h := lehmer_real_root
    rw [← hl] at h
    linear_combination (l - 1) * h
  have hfl : f l ≤ 0 := by
    have he := eval_En_mul m l
    have : (l - 1) * f l ≤ 0 := by
      rw [hf]
      simp only
      rw [he]
      nlinarith [mul_le_mul_of_nonpos_right hpow hcub.le]
    by_contra hpos
    push_neg at hpos
    have : 0 < (l - 1) * f l := mul_pos (by linarith) hpos
    linarith
  have hf2 : 0 < f 2 := by
    have he := eval_En_mul m (2 : ℝ)
    rw [hf]
    simp only
    have hp : (0 : ℝ) < 2 ^ (m + 4) := by positivity
    nlinarith [he, hp]
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Icc (show l ≤ 2 by linarith [hb.2]) hcont.continuousOn ⟨hfl, hf2.le⟩
  have hne : En m ≠ 0 := by
    intro h0
    have : f 2 = 0 := by rw [hf]; simp [h0]
    linarith
  have hroot : ((En m).map (Int.castRingHom ℂ)).IsRoot (r : ℂ) := by
    rw [IsRoot, eval_En]
    have hr' := hr
    simp only [hf, eval_En] at hr'
    exact_mod_cast hr'
  have hle := root_le_mahler hne hroot
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
  exact le_trans hr1 (le_trans (le_max_right _ _) hle)

/-- **On `E₁₀` the bound is attained**: `M(E₁₀) = λ`. -/
theorem En_four_mahler : M (En 4) = lehmerNumber := by
  rw [En_four]
  exact mahler_lehmer

end RH.LehmerMahler
