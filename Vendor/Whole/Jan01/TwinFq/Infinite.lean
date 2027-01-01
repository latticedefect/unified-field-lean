import Mathlib
import Vendor.Whole.Dec30.TwinPrime.Pellet

/-!
# The twin prime theorem over `𝔽_q[t]`: infinitely many twin pairs over every field with at least 7 elements

Tom, 2027-01-01: "solve the twin primes … search the repo (throughly all folders) for math to close it".

The tree's `RH.TwinPrime.TwinPrimeStatement` is the statement over `ℤ`. Its word-for-word analogue over `𝔽_q[t]`,

  for every `n` there is a monic `f` of degree `> n` with `f` and `f + c` both irreducible,

is `TwinPrimeStatementFq F c`, and it is proved here for every finite field `F` with `|F| ≥ 7` and every constant `c ∈ F`
(Hall, J. Number Theory 2006, for `q > 3`; Pollack 2008). The tree had the counts in degrees 2, 3 and 4 and Chowla for
large `q` at a fixed degree (`RH.TwinPrime`, `RH.ChowlaAll`); it had no statement with `q` fixed and the degree unbounded
(`dag/STATE.md`: "The prime k-tuples conjecture itself … is not in the tree, over `ℤ` or over `𝔽_q[t]`").

## The argument

Over a field, `X^{ℓ^k} − β` is irreducible for every `k` as soon as `β` is not an `ℓ`-th power (`ℓ` an odd prime: Mathlib's
`X_pow_sub_C_irreducible_of_prime_pow`; `ℓ = 2`: `irreducible_X_pow_two_pow_sub_C` here, when neither `β` nor `−β` is a
square). So one `β` with `β` and `β − c` both non-powers gives the pairs `f_k = X^{ℓ^k} − β`, `f_k + c`, of degree `ℓ^k`.

* `ℓ` an odd prime dividing `q − 1`: the `ℓ`-th powers number at most `1 + (q − 1)/ℓ` (`card_pow_image_le`: the nonzero
  ones are roots of `X^{(q−1)/ℓ} − 1`), so `|S| (1 + (q − 1)/ℓ) < q` leaves a `β` with `β − c` a non-power for every
  `c ∈ S` (`exists_forall_pow_ne`). For `S = {0, c}` this holds once `q ≥ 5`. The same count gives **prime tuples with
  constant shifts** (`tuples_of_odd_prime`).
* `q − 1` a power of `2` (`q = 9, 17, 257, 65537`): then `q ≡ 1 (mod 4)`, `−1` is a square, and `β`, `β − c` both
  non-squares are written down (`exists_nonsquare_pair`): for `c` a square, `β = g (e t)²` with `c = e²`, `g` a non-square,
  `t = (1 + g⁻¹)/2`; for `c` a non-square, `β = c t²` with `t = (w + w⁻¹)/2`, `w⁴ ≠ 1`.

## What it is not

Nothing here bears on `ℤ`. The pairs found lie in one tower `X^{ℓ^k} − β`, a thin family that exists because `𝔽_q[t]` has
Frobenius and Kummer towers of constant-field type; `ℤ` has no such tower. The count of twin pairs in a given degree
(Sawin–Shusterman, `q` fixed, degree `→ ∞`) is not here; nor is a shift `h` of positive degree.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset IntermediateField

universe u

namespace RH.TwinFq

/-- **The twin prime statement over `F[t]`**, shift `c`: monic `f` of every large degree with `f` and `f + c` irreducible. It is
`RH.TwinPrime.TwinPrimeStatement` with `ℤ`, `p > n`, `2` replaced by `F[t]`, `deg f > n`, `c`. -/
def TwinPrimeStatementFq (F : Type u) [Field F] (c : F) : Prop :=
  ∀ n : ℕ, ∃ f : F[X], f.Monic ∧ n < f.natDegree ∧ Irreducible f ∧ Irreducible (f + C c)

/-- **The prime tuples statement over `F[t]`** for a finite set `S` of constant shifts. -/
def PrimeTuplesStatementFq (F : Type u) [Field F] (S : Finset F) : Prop :=
  ∀ n : ℕ, ∃ f : F[X], f.Monic ∧ n < f.natDegree ∧ ∀ c ∈ S, Irreducible (f + C c)

/-! ## 1. The towers -/

section Tower

variable {K : Type u} [Field K]

/-- `a x²` is not a square when `a` is not and `x ≠ 0`. -/
theorem not_isSquare_mul_sq {a x : K} (ha : ¬ IsSquare a) (hx : x ≠ 0) : ¬ IsSquare (a * x ^ 2) := by
  rintro ⟨r, hr⟩
  refine ha ⟨r / x, ?_⟩
  field_simp
  linear_combination hr

/-- **The `2`-power tower.** If neither `a` nor `−a` is a square in `K`, then `X^{2^k} − a` is irreducible for every `k`.
(Mathlib's `X_pow_sub_C_irreducible_of_prime_pow` leaves `p = 2` out.) A root `x` of `X^{2^k} − a` has norm `a` for `k = 0`
and `−a` for `k ≥ 1`, so it is not a square in `K(x)`. -/
theorem irreducible_X_pow_two_pow_sub_C {a : K} (h1 : ¬ IsSquare a) (h2 : ¬ IsSquare (-a)) (k : ℕ) :
    Irreducible (X ^ (2 ^ k) - C a : K[X]) := by
  induction k with
  | zero => simpa using irreducible_X_sub_C a
  | succ k ih =>
    rw [pow_succ, mul_comm]
    apply X_pow_mul_sub_C_irreducible ih
    intro E _ _ x hx
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hint : IsIntegral K x := not_not.mp fun h => by
      simpa only [degree_zero, degree_X_pow_sub_C hpos, WithBot.natCast_ne_bot] using
        congr_arg degree (hx.symm.trans (dif_neg h))
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have hnorm : Algebra.norm K b ^ 2 = (-1) ^ (2 ^ k) * (-a) := by
      rw [← map_pow, hb, ← adjoin.powerBasis_gen hint, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
      simp [minpoly_gen, hx, hpos.ne]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine h1 ⟨Algebra.norm K b, ?_⟩
      rw [← sq, hnorm]
      simp
    · have he : Even (2 ^ k) := Nat.even_pow.2 ⟨even_two, hk.ne'⟩
      refine h2 ⟨Algebra.norm K b, ?_⟩
      rw [← sq, hnorm, he.neg_one_pow, one_mul]

end Tower

/-! ## 2. A non-power that stays a non-power after every shift in a small set -/

section Count

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- **The `ℓ`-th powers of a finite field**: at most `1 + (q − 1)/ℓ` of them, when `ℓ ∣ q − 1`. The nonzero ones are roots of
`X^{(q−1)/ℓ} − 1`. -/
theorem card_pow_image_le {ℓ : ℕ} (hℓ : ℓ ∣ Fintype.card F - 1) :
    (univ.image fun b : F => b ^ ℓ).card ≤ 1 + (Fintype.card F - 1) / ℓ := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    have := Nat.eq_zero_of_zero_dvd hℓ
    omega
  have hm : 0 < (Fintype.card F - 1) / ℓ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hℓ) (Nat.pos_of_ne_zero hℓ0)
  have hsub : (univ.image fun b : F => b ^ ℓ) ⊆
      insert 0 (nthRootsFinset ((Fintype.card F - 1) / ℓ) (1 : F)) := by
    intro y hy
    obtain ⟨b, -, rfl⟩ := mem_image.1 hy
    by_cases hb : b = 0
    · subst hb
      rw [zero_pow hℓ0]
      exact mem_insert_self _ _
    · refine mem_insert_of_mem ((mem_nthRootsFinset hm 1).2 ?_)
      rw [← pow_mul, Nat.mul_div_cancel' hℓ]
      exact FiniteField.pow_card_sub_one_eq_one b hb
  have hc : (nthRootsFinset ((Fintype.card F - 1) / ℓ) (1 : F)).card ≤ (Fintype.card F - 1) / ℓ := by
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have h1 := (card_le_card hsub).trans (card_insert_le _ _)
  omega

/-- **One `β` for a small set of shifts.** If `ℓ ∣ q − 1` and `|S| (1 + (q − 1)/ℓ) < q`, some `β` has `β − c` a non-`ℓ`-th
power for every `c ∈ S`. -/
theorem exists_forall_pow_ne {ℓ : ℕ} (hℓ : ℓ ∣ Fintype.card F - 1) (S : Finset F)
    (hS : S.card * (1 + (Fintype.card F - 1) / ℓ) < Fintype.card F) :
    ∃ β : F, ∀ c ∈ S, ∀ b : F, b ^ ℓ ≠ β - c := by
  have hcard : (S.biUnion fun c => (univ.image fun b : F => b ^ ℓ).image fun y => y + c).card <
      Fintype.card F :=
    lt_of_le_of_lt (card_biUnion_le_card_mul S _ (1 + (Fintype.card F - 1) / ℓ) fun c _ =>
      card_image_le.trans (card_pow_image_le hℓ)) hS
  by_contra hne
  push Not at hne
  refine absurd hcard (not_lt.2 ?_)
  rw [← card_univ]
  refine card_le_card fun β _ => ?_
  obtain ⟨c, hc, b, hb⟩ := hne β
  refine mem_biUnion.2 ⟨c, hc, mem_image.2 ⟨b ^ ℓ, mem_image.2 ⟨b, mem_univ _, rfl⟩, ?_⟩⟩
  show b ^ ℓ + c = β
  rw [hb, sub_add_cancel]

/-- In a field with at least `7` elements some `w ≠ 0` has `w⁴ ≠ 1`. -/
theorem exists_pow_four_ne_one (hq : 7 ≤ Fintype.card F) : ∃ w : F, w ≠ 0 ∧ w ^ 4 ≠ 1 := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset F) ⊆ insert 0 (nthRootsFinset 4 (1 : F)) := fun w _ => by
    by_cases hw : w = 0
    · subst hw
      exact mem_insert_self _ _
    · exact mem_insert_of_mem ((mem_nthRootsFinset (by norm_num) 1).2 (h w hw))
  have hc : (nthRootsFinset 4 (1 : F)).card ≤ 4 := by
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have h1 := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_univ] at h1
  omega

end Count

/-! ## 3. Two non-squares a given distance apart, written down -/

section Two

variable {K : Type u} [Field K]

/-- **Two non-squares at distance `c`.** In a field where `2 ≠ 0` and `−1` is a square, with a non-square `g` and a `w ≠ 0`,
`w⁴ ≠ 1`: for every `c ≠ 0` some `β` has `β` and `β − c` both non-squares. -/
theorem exists_nonsquare_pair (h2 : (2 : K) ≠ 0) (hm1 : IsSquare (-1 : K)) {g : K} (hg : ¬ IsSquare g)
    {w : K} (hw0 : w ≠ 0) (hw : w ^ 4 ≠ 1) {c : K} (hc : c ≠ 0) :
    ∃ β : K, ¬ IsSquare β ∧ ¬ IsSquare (β - c) := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg ⟨0, by simp⟩
  by_cases hcs : IsSquare c
  · obtain ⟨e, rfl⟩ := hcs
    have he : e ≠ 0 := by
      rintro rfl
      simp at hc
    have hg1 : g ≠ 1 := by
      rintro rfl
      exact hg ⟨1, by simp⟩
    have hgm : g ≠ -1 := by
      rintro rfl
      exact hg hm1
    have e1 : 1 + g⁻¹ = g⁻¹ * (g + 1) := by rw [mul_add, inv_mul_cancel₀ hg0, mul_one]
    have e2 : g⁻¹ - 1 = g⁻¹ * (1 - g) := by rw [mul_sub, inv_mul_cancel₀ hg0, mul_one]
    have ht : (1 + g⁻¹) / 2 ≠ 0 := by
      rw [e1]
      exact div_ne_zero (mul_ne_zero (inv_ne_zero hg0) fun h => hgm (eq_neg_of_add_eq_zero_left h)) h2
    have hs : (g⁻¹ - 1) / 2 ≠ 0 := by
      rw [e2]
      exact div_ne_zero (mul_ne_zero (inv_ne_zero hg0) (sub_ne_zero.2 (Ne.symm hg1))) h2
    refine ⟨g * (e * ((1 + g⁻¹) / 2)) ^ 2, not_isSquare_mul_sq hg (mul_ne_zero he ht), ?_⟩
    have key : g * (e * ((1 + g⁻¹) / 2)) ^ 2 - e * e = g * (e * ((g⁻¹ - 1) / 2)) ^ 2 := by
      field_simp
      ring
    rw [key]
    exact not_isSquare_mul_sq hg (mul_ne_zero he hs)
  · have e1 : w + w⁻¹ = w⁻¹ * (w ^ 2 + 1) := by
      rw [mul_add, mul_one, sq, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    have e2 : w⁻¹ - w = w⁻¹ * (1 - w ^ 2) := by
      rw [mul_sub, mul_one, sq, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    have ht : (w + w⁻¹) / 2 ≠ 0 := by
      rw [e1]
      exact div_ne_zero (mul_ne_zero (inv_ne_zero hw0) fun h => hw (by linear_combination (w ^ 2 - 1) * h)) h2
    have hs : (w⁻¹ - w) / 2 ≠ 0 := by
      rw [e2]
      exact div_ne_zero (mul_ne_zero (inv_ne_zero hw0)
        fun h => hw (by linear_combination (-(w ^ 2 + 1)) * h)) h2
    refine ⟨c * ((w + w⁻¹) / 2) ^ 2, not_isSquare_mul_sq hcs ht, ?_⟩
    have key : c * ((w + w⁻¹) / 2) ^ 2 - c = c * ((w⁻¹ - w) / 2) ^ 2 := by
      field_simp
      ring
    rw [key]
    exact not_isSquare_mul_sq hcs hs

end Two

/-! ## 4. The theorem -/

section Main

variable (F : Type u) [Field F] [Fintype F]

/-- **Prime tuples over `𝔽_q[t]`, constant shifts, along one tower.** For an odd prime `ℓ ∣ q − 1` and a set `S` of constants
with `|S| (1 + (q − 1)/ℓ) < q`, some `β` makes `X^{ℓ^k} − β + c` irreducible for every `k` and every `c ∈ S`. -/
theorem tower_of_odd_prime [DecidableEq F] {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hdvd : ℓ ∣ Fintype.card F - 1)
    (S : Finset F) (hS : S.card * (1 + (Fintype.card F - 1) / ℓ) < Fintype.card F) :
    ∃ β : F, ∀ k : ℕ, ∀ c ∈ S, Irreducible (X ^ (ℓ ^ k) - C β + C c : F[X]) := by
  obtain ⟨β, hβ⟩ := exists_forall_pow_ne hdvd S hS
  refine ⟨β, fun k c hc => ?_⟩
  have e : (X ^ (ℓ ^ k) - C β + C c : F[X]) = X ^ (ℓ ^ k) - C (β - c) := by
    rw [C_sub]
    ring
  rw [e]
  exact X_pow_sub_C_irreducible_of_prime_pow hℓ h2 k fun b => hβ c hc b

/-- **Prime tuples over `𝔽_q[t]` with constant shifts** (the qualitative form of Dickson's conjecture there, for shifts in the
constants): for an odd prime `ℓ ∣ q − 1` and `|S| (1 + (q − 1)/ℓ) < q`, monic `f` of every large degree have `f + c`
irreducible for all `c ∈ S` at once. -/
theorem tuples_of_odd_prime [DecidableEq F] {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hdvd : ℓ ∣ Fintype.card F - 1)
    (S : Finset F) (hS : S.card * (1 + (Fintype.card F - 1) / ℓ) < Fintype.card F) :
    PrimeTuplesStatementFq F S := by
  obtain ⟨β, hβ⟩ := tower_of_odd_prime F hℓ h2 hdvd S hS
  intro n
  have hpos : ℓ ^ n ≠ 0 := pow_ne_zero _ hℓ.ne_zero
  refine ⟨X ^ (ℓ ^ n) - C β, monic_X_pow_sub_C β hpos, ?_, fun c hc => hβ n c hc⟩
  rw [natDegree_X_pow_sub_C]
  exact Nat.lt_pow_self hℓ.one_lt

/-- The twin tower at an odd prime `ℓ ∣ q − 1`, `q ≥ 5`. -/
theorem twin_of_odd_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (hdvd : ℓ ∣ Fintype.card F - 1)
    (hq : 5 ≤ Fintype.card F) (c : F) :
    ∃ β : F, ∀ k : ℕ, Irreducible (X ^ (ℓ ^ k) - C β : F[X]) ∧
      Irreducible (X ^ (ℓ ^ k) - C β + C c : F[X]) := by
  classical
  have h3 : 3 ≤ ℓ := by
    have := hℓ.two_le
    omega
  have hS : ({0, c} : Finset F).card * (1 + (Fintype.card F - 1) / ℓ) < Fintype.card F := by
    have h1 : ({0, c} : Finset F).card ≤ 2 := card_le_two
    have h2' : (Fintype.card F - 1) / ℓ ≤ (Fintype.card F - 1) / 3 := Nat.div_le_div_left h3 (by norm_num)
    calc ({0, c} : Finset F).card * (1 + (Fintype.card F - 1) / ℓ)
        ≤ 2 * (1 + (Fintype.card F - 1) / 3) := Nat.mul_le_mul h1 (Nat.add_le_add_left h2' 1)
      _ < Fintype.card F := by omega
  obtain ⟨β, hβ⟩ := tower_of_odd_prime F hℓ h2 hdvd {0, c} hS
  refine ⟨β, fun k => ⟨?_, hβ k c (by simp)⟩⟩
  simpa using hβ k 0 (by simp)

/-- The twin tower at `ℓ = 2`, for `q ≡ 1 (mod 4)`, `q ≥ 7`. -/
theorem twin_of_two_pow (hq : 7 ≤ Fintype.card F) (hm : Fintype.card F % 4 = 1) {c : F} (hc : c ≠ 0) :
    ∃ β : F, ∀ k : ℕ, Irreducible (X ^ (2 ^ k) - C β : F[X]) ∧
      Irreducible (X ^ (2 ^ k) - C β + C c : F[X]) := by
  classical
  have hchar : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_iff_char_two.1 h
    omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hm1 : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.2 (by omega)
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨w, hw0, hw⟩ := exists_pow_four_ne_one hq
  obtain ⟨β, hβ1, hβ2⟩ := exists_nonsquare_pair h2 hm1 hg hw0 hw hc
  have hneg : ∀ a : F, ¬ IsSquare a → ¬ IsSquare (-a) := fun a ha h => by
    obtain ⟨i, hi⟩ := hm1
    obtain ⟨r, hr⟩ := h
    exact ha ⟨i * r, by linear_combination (r * r) * hi - hr⟩
  refine ⟨β, fun k => ⟨irreducible_X_pow_two_pow_sub_C hβ1 (hneg _ hβ1) k, ?_⟩⟩
  have e : (X ^ (2 ^ k) - C β + C c : F[X]) = X ^ (2 ^ k) - C (β - c) := by
    rw [C_sub]
    ring
  rw [e]
  exact irreducible_X_pow_two_pow_sub_C hβ2 (hneg _ hβ2) k

/-- **One tower carries the twin pairs**: over every finite field with at least `7` elements and for every constant `c`, some
`ℓ ≥ 2` and `β` have `X^{ℓ^k} − β` and `X^{ℓ^k} − β + c` irreducible for every `k`. -/
theorem twin_tower (hq : 7 ≤ Fintype.card F) (c : F) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∃ β : F, ∀ k : ℕ, Irreducible (X ^ (ℓ ^ k) - C β : F[X]) ∧
      Irreducible (X ^ (ℓ ^ k) - C β + C c : F[X]) := by
  have hq1 : Fintype.card F - 1 ≠ 0 := by omega
  obtain ⟨m, r, hr, hmr⟩ := Nat.exists_eq_two_pow_mul_odd hq1
  by_cases hr1 : r = 1
  · subst hr1
    have hm2 : 2 ≤ m := by
      by_contra hlt
      push Not at hlt
      interval_cases m <;> simp at hmr <;> omega
    have hmod : Fintype.card F % 4 = 1 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm2
      rw [pow_add] at hmr
      generalize (2 : ℕ) ^ j = t at hmr
      omega
    by_cases hc : c = 0
    · obtain ⟨β, hβ⟩ := twin_of_two_pow F hq hmod (one_ne_zero : (1 : F) ≠ 0)
      refine ⟨2, le_refl 2, β, fun k => ⟨(hβ k).1, ?_⟩⟩
      rw [hc, map_zero, add_zero]
      exact (hβ k).1
    · obtain ⟨β, hβ⟩ := twin_of_two_pow F hq hmod hc
      exact ⟨2, le_refl 2, β, hβ⟩
  · have hℓ : r.minFac.Prime := Nat.minFac_prime hr1
    have hodd : r.minFac ≠ 2 := fun h => by
      have h2r : 2 ∣ r := h ▸ Nat.minFac_dvd r
      exact (Nat.not_even_iff_odd.2 hr) (even_iff_two_dvd.2 h2r)
    have hdvd : r.minFac ∣ Fintype.card F - 1 := by
      rw [hmr]
      exact Dvd.dvd.mul_left (Nat.minFac_dvd r) _
    obtain ⟨β, hβ⟩ := twin_of_odd_prime F hℓ hodd hdvd (by omega) c
    exact ⟨r.minFac, hℓ.two_le, β, hβ⟩

/-- **The twin prime theorem over `𝔽_q[t]`.** For every finite field `F` with at least `7` elements and every constant `c`,
there are monic `f` of every large degree with `f` and `f + c` both irreducible. -/
theorem twinPrimeStatementFq (hq : 7 ≤ Fintype.card F) (c : F) : TwinPrimeStatementFq F c := by
  obtain ⟨ℓ, hℓ, β, hβ⟩ := twin_tower F hq c
  intro n
  have hpos : ℓ ^ n ≠ 0 := pow_ne_zero _ (by omega)
  refine ⟨X ^ (ℓ ^ n) - C β, monic_X_pow_sub_C β hpos, ?_, (hβ n).1, (hβ n).2⟩
  rw [natDegree_X_pow_sub_C]
  exact Nat.lt_pow_self hℓ

/-- **Infinitely many twin pairs** in the tree's own words (`RH.TwinPrime.IsTwinPairFq`: `f` monic, `f` and `f + 1`
irreducible): over every finite field with at least `7` elements the set of twin pairs is infinite. -/
theorem infinite_isTwinPairFq [DecidableEq F] (hq : 7 ≤ Fintype.card F) :
    {f : F[X] | RH.TwinPrime.IsTwinPairFq f}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := (hfin.image Polynomial.natDegree).bddAbove
  obtain ⟨f, hm, hdeg, hi, hi1⟩ := twinPrimeStatementFq F hq 1 N
  have hmem : f ∈ {f : F[X] | RH.TwinPrime.IsTwinPairFq f} := ⟨hm, hi, by simpa using hi1⟩
  have := hN ⟨f, hmem, rfl⟩
  omega

end Main

/-! ## 5. Joined to Pellet: along the tower the parity is forced -/

section Joins

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- **At a twin pair both Möbius values are `−1`, and Pellet reads it off the discriminants**: for `q` odd and `f`, `f + 1`
monic irreducible of degree `n`, `μ(f) = μ(f + 1) = −1` and `χ(disc f) = χ(disc(f + 1)) = (−1)^{n−1}`. With
`infinite_isTwinPairFq` this holds at infinitely many `f`: the product `μ(f) μ(f + 1)`, whose mean over a degree
`RH.ChowlaAll.chowla_two_point` shows to be small, is `+1` on an infinite set. -/
theorem twin_pair_moebius (hF : ringChar F ≠ 2) {f : F[X]} (h : RH.TwinPrime.IsTwinPairFq f) :
    quadraticChar F f.discr = (-1) ^ (f.natDegree - 1) ∧
      quadraticChar F (f + 1).discr = (-1) ^ (f.natDegree - 1) ∧
      RH.TwinPrime.polyMoebius f = -1 ∧ RH.TwinPrime.polyMoebius (f + 1) = -1 := by
  obtain ⟨hc1, hc2⟩ := RH.TwinPrime.twinFq_characters hF h
  obtain ⟨hm, hi, hi1⟩ := h
  have hpos : 0 < f.natDegree := hi.natDegree_pos
  have hm1 := RH.TwinPrime.monic_add_one hm hpos
  have hd1 := RH.TwinPrime.natDegree_add_one' (F := F) hpos
  have hsign : ((-1 : ℤ)) ^ f.natDegree * (-1) ^ (f.natDegree - 1) = -1 := by
    rw [← pow_add, show f.natDegree + (f.natDegree - 1) = 2 * (f.natDegree - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  refine ⟨hc1, hc2, ?_, ?_⟩
  · rw [RH.TwinPrime.pellet hF hm, hc1]
    exact hsign
  · rw [RH.TwinPrime.pellet hF hm1, hc2, hd1]
    exact hsign

end Joins

#print axioms RH.TwinFq.irreducible_X_pow_two_pow_sub_C
#print axioms RH.TwinFq.tuples_of_odd_prime
#print axioms RH.TwinFq.twinPrimeStatementFq
#print axioms RH.TwinFq.infinite_isTwinPairFq
#print axioms RH.TwinFq.twin_pair_moebius

end RH.TwinFq
