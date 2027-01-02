import Mathlib

/-!
# Unique factorisation with exponents of either sign, for a chosen prime in every class

`PrimeSystem R P`: one prime `g p` of the ring `R` for each class of primes, indexed by `P`. In a factorial domain with field of fractions `K`, every `x ≠ 0` of `K` is a unit times `∏ g p ^ f p` with whole exponents (`exists_factor`), and the exponents are fixed (`exponents_unique`).
`Speeds.lean` uses it over `ℤ`, `Golden.lean` over `ℤ[φ]`: one lemma for both.

**Triviality check.** This is the fundamental theorem of arithmetic, written for a field of fractions. Classical.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.PrimeSpeeds

/-- One prime from every class of primes of `R`. -/
structure PrimeSystem (R : Type*) [CommRing R] (P : Type*) where
  /-- The chosen prime. -/
  g : P → R
  prime : ∀ p, Prime (g p)
  apart : ∀ p q, g p ∣ g q → p = q
  all : ∀ π, Prime π → ∃ p, Associated π (g p)

variable {R : Type*} [CommRing R] [IsDomain R] {P : Type*} (S : PrimeSystem R P)
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

namespace PrimeSystem

/-- `∏ g p ^ f p`, the exponents of either sign. -/
noncomputable def val (f : P →₀ ℤ) : K := f.prod fun p k => algebraMap R K (S.g p) ^ k

/-- The same in the ring, for exponents that are not negative. -/
noncomputable def valN (f : P →₀ ℕ) : R := f.prod fun p k => S.g p ^ k

include S in
theorem g_ne (p : P) : algebraMap R K (S.g p) ≠ 0 := by
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact (S.prime p).ne_zero

theorem val_zero : S.val K 0 = 1 := Finsupp.prod_zero_index

theorem val_add (f h : P →₀ ℤ) : S.val K (f + h) = S.val K f * S.val K h := by
  classical
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) fun p _ _ => zpow_add₀ (S.g_ne K p) _ _

theorem val_single (p : P) (k : ℤ) : S.val K (Finsupp.single p k) = algebraMap R K (S.g p) ^ k :=
  Finsupp.prod_single_index (zpow_zero _)

theorem val_ne (f : P →₀ ℤ) : S.val K f ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => zpow_ne_zero _ (S.g_ne K p)

theorem val_neg (f : P →₀ ℤ) : S.val K (-f) = (S.val K f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← val_add, neg_add_cancel, val_zero]

theorem val_sub (f h : P →₀ ℤ) : S.val K (f - h) = S.val K f / S.val K h := by
  rw [sub_eq_add_neg, val_add, val_neg, div_eq_mul_inv]

theorem map_valN (f : P →₀ ℕ) : algebraMap R K (S.valN f) = S.val K (f.mapRange (fun n : ℕ => (n : ℤ)) rfl) := by
  rw [val, Finsupp.prod_mapRange_index (fun _ => zpow_zero _), valN, Finsupp.prod, map_prod]
  exact Finset.prod_congr rfl fun p _ => by simp only [map_pow, zpow_natCast]

/-- Every `a ≠ 0` of the ring is a unit times a product of the chosen primes. -/
theorem exists_ring [UniqueFactorizationMonoid R] (a : R) (ha : a ≠ 0) : ∃ (u : Rˣ) (f : P →₀ ℤ), algebraMap R K a = algebraMap R K u * S.val K f := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl ha
  | h₂ x hx =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨u, 0, by rw [val_zero, mul_one]⟩
  | h₃ a π h0 hπ ih =>
    obtain ⟨u, f, h⟩ := ih h0
    obtain ⟨p, w, hw⟩ := S.all π hπ
    refine ⟨u * w⁻¹, f + Finsupp.single p 1, ?_⟩
    have e : π = S.g p * ((w⁻¹ : Rˣ) : R) := by rw [← hw, mul_assoc, Units.mul_inv, mul_one]
    rw [map_mul, h, val_add, val_single, zpow_one, Units.val_mul, map_mul, e, map_mul]
    ring

/-- **Every `x ≠ 0` of the field is a unit times a product of the chosen primes**, with exponents of either sign. -/
theorem exists_factor [UniqueFactorizationMonoid R] (x : K) (hx : x ≠ 0) : ∃ (u : Rˣ) (f : P →₀ ℤ), x = algebraMap R K u * S.val K f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨u, f, h⟩ := S.exists_ring K a ha0
  obtain ⟨w, k, h'⟩ := S.exists_ring K b hb0
  refine ⟨u * w⁻¹, f - k, ?_⟩
  have hw : algebraMap R K w ≠ 0 := by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact w.ne_zero
  have e : algebraMap R K ((w⁻¹ : Rˣ) : R) = (algebraMap R K w)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, Units.inv_mul, map_one]
  rw [h, h', val_sub, Units.val_mul, map_mul, e]
  have := S.val_ne K k
  field_simp

theorem dvd_valN {f : P →₀ ℕ} {p : P} (h : f p ≠ 0) : S.g p ∣ S.valN f :=
  (dvd_pow_self _ h).trans (Finset.dvd_prod_of_mem (fun p => S.g p ^ f p) (Finsupp.mem_support_iff.2 h))

theorem of_dvd_valN {f : P →₀ ℕ} {p : P} (h : S.g p ∣ S.valN f) : f p ≠ 0 := by
  obtain ⟨q, hq, hd⟩ := (S.prime p).exists_mem_finset_dvd h
  rw [S.apart p q ((S.prime p).dvd_of_dvd_pow hd)]
  exact Finsupp.mem_support_iff.1 hq

/-- A unit times a product of the chosen primes is `1` only if every exponent is `0`. -/
theorem exponents_zero (u : Rˣ) (f : P →₀ ℤ) (h : algebraMap R K u * S.val K f = 1) : f = 0 := by
  set a : P →₀ ℕ := f.mapRange Int.toNat rfl with ha
  set b : P →₀ ℕ := (-f).mapRange Int.toNat rfl with hb
  have hf : f = a.mapRange (fun n : ℕ => (n : ℤ)) rfl - b.mapRange (fun n : ℕ => (n : ℤ)) rfl := by
    ext p
    simp only [ha, hb, Finsupp.sub_apply, Finsupp.mapRange_apply, Finsupp.neg_apply]
    omega
  have e : (u : R) * S.valN a = S.valN b := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_valN, map_valN]
    rw [hf, val_sub, mul_div_assoc', div_eq_one_iff_eq (S.val_ne K _)] at h
    exact h
  ext p
  have h1 : ¬ (a p ≠ 0 ∧ b p = 0) := fun ⟨x, y⟩ => S.of_dvd_valN (e ▸ (S.dvd_valN x).mul_left _) y
  have h2 : ¬ (b p ≠ 0 ∧ a p = 0) := fun ⟨x, y⟩ => S.of_dvd_valN ((u.isUnit.dvd_mul_left).1 (e ▸ S.dvd_valN x)) y
  simp only [ha, hb, Finsupp.mapRange_apply, Finsupp.neg_apply] at h1 h2
  simp only [Finsupp.zero_apply]
  omega

/-- **The exponents are fixed by the number.** -/
theorem exponents_unique {u w : Rˣ} {f h : P →₀ ℤ} (e : algebraMap R K u * S.val K f = algebraMap R K w * S.val K h) : f = h := by
  have hw : algebraMap R K w ≠ 0 := by rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact w.ne_zero
  have e' : algebraMap R K ((w⁻¹ : Rˣ) : R) = (algebraMap R K w)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, Units.inv_mul, map_one]
  refine sub_eq_zero.1 (S.exponents_zero K (u * w⁻¹) (f - h) ?_)
  have := S.val_ne K h
  rw [Units.val_mul, map_mul, e', val_sub]
  field_simp
  exact e

end PrimeSystem

end RH.PrimeSpeeds
