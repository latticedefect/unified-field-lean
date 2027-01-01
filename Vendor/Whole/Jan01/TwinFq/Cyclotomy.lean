import Vendor.Whole.Jan01.TwinFq.Infinite
import Vendor.Whole.Dec30.TwinPrime.QuadraticCount
import Vendor.Whole.Jan01.ChowlaMany.TwinFrey

/-!
# Twin pairs on the structure the tree already has: two twists, the twin Frey family, and the three shifts

Tom, 2027-01-01: "it should be building not on bounds but the cyclootomic fields the two twisting feilds and the triality should
lik this to it", "you're missing connetions we have already built".

The search of join 848 was by estimate and passed over these. What was built, by name:

* `RH.TwinPrime.twin_quadratic_iff`, `four_card_nonsq_pair` (`Dec30/TwinPrime`): a quadratic twin pair is two non-squares
  `d`, `d − 4`; there are `(q − 2 + χ(−1))/4` of them.
* `RH.TwinPrime.TwinFrey.tf`, `tf_two`, `tf_theta_sq`, `degreeFour_twinFrey`: the twin Frey family `y² = x(x − n)(x + 2)`, its
  Gaussian fibre `n = 2`, its fibre `n = −1 − √2` with the form of `ℚ(√−2)`, and the degree-4 twin count on it.
* `RH.ChowlaMany.tripleQuad_twinFrey`, `modulus_swap01`, `modulus_swap12`, `shifts_fix_j`: the three-point sum of degree 2 at the
  shifts `0, n/4, −1/2` is `q tf(n)`, and the three shifts permute as the anharmonic group.
* `RH.FreyChain.chi8_mul_chi8'`, `twin_parity_nodes`, `RH.TwinPrime.twin_frey_reduction` (over `ℤ`): the twin parity is the
  product of the node signs `−(2/p)` at `p ∣ n` and `−(−2/p)` at `p ∣ n + 2`.
* `RH.TwinFq.irreducible_X_pow_two_pow_sub_C`, `twinPrimeStatementFq` (this folder): the tower `X^{2^k} − β`.

## Here

1. **A twin pair in the tower is two twists** (`pure_twin_iff_two_twists`, `isTwinPairFq_pure_iff`): for `q ≡ 1 (mod 4)` and
   `k ≥ 1`, `X^{2^k} − β` and `X^{2^k} − β + c` are both irreducible exactly when `β` and `β − c` are both non-squares. The
   condition does not mention `k`: a quadratic twin pair `X² − β`, `X² − β + 1` is a twin pair in every degree `2^k`.
   For `ℓ` an odd prime, over any field: `X^{ℓ^k} − β`, `X^{ℓ^k} − β + c` are both irreducible exactly when neither `β` nor
   `β − c` is an `ℓ`-th power (`pure_twin_iff_of_odd_prime`).
2. **The count in every degree of the tower** (`four_card_pure_twin`): there are exactly `(q − 1)/4` twin pairs
   `X^{2^k} − β`, `X^{2^k} − β + 1`, for every `k ≥ 1`, with no error term: it is the tree's count of non-square pairs
   (`four_card_nonsq_pair`) carried up the tower.
3. **The two nodes of the twin Frey family carry the two twists** (`tf_zero`, `tf_neg_two`): `tf(0) = −χ(2)` and
   `tf(−2) = −χ(−2)` over `𝔽_q`. Over `ℤ` the same two signs are the node signs of `twin_parity_nodes`.
4. **The twin step on the three characters mod 8** (`twin_step_characters`): for odd `n`, `χ₄(n + 2) = −χ₄(n)`,
   `χ₈(n + 2) = −χ₈′(n)`, `χ₈′(n + 2) = χ₈(n)`. The step `n ↦ n + 2` is a quarter turn on the characters of `ℚ(√2)` and
   `ℚ(√−2)` and a half turn on the character of `ℚ(i)`; the third line is `chi8_mul_chi8'`.
5. **The three shifts and their fixed fibres** (`twin_modulus`, `gauss_fibre_fixed`, `jLegendre_neg_one`, `rotation_fixed_iff`,
   `eisenstein_fibre_j`): the modulus of the shifts `0, n/4, −1/2` is `−2/n`. Exchanging the two nonzero shifts fixes it at
   `n = 2`, where `j = 1728` and the trace is the Gaussian one (`tf_two`). Turning the three shifts fixes it exactly when
   `n² + 2n + 4 = 0`, where `j = 0`; `16(n² + 2n + 4)` is `c₄` of the twin Frey curve (`RH.FreyChain.twinFrey_c₄`).
6. `twin_chain` states them together with `tripleQuad_twinFrey`, `tf_two` and `twinPrimeStatementFq`.

## What it teaches

Over `𝔽_q[t]` the twin pairs of the tower are decided by two quadratic twists, `β` and `β − c`, and by nothing else: no degree
enters and there is nothing to estimate. The same two twists are the two nodes of the twin Frey family, on which the degree-4
count and, over `ℤ`, the twin parity sit. The three shifts of the three-point sum permute, and the fibres they fix are the two
with more symmetry, `j = 1728` (`ℚ(i)`, fixed by an exchange) and `j = 0` (`ℚ(√−3)`, fixed by the turn).

## What it is not

Nothing here is a statement about primes of `ℤ` beyond the characters mod 8. The tower is a family of polynomials of one shape;
the count of all twin pairs in a degree is `card_twin_quadratic`, `nine_card_twin_cubic_*`, `sixteen_card_twin_quartic`, and for
degree 4 with `q ≡ 1 (mod 4)` the stated `DegreeFourCount`. That the trace at the fibre `n² + 2n + 4 = 0` is the cubic Jacobi
sum of the degree-3 count is not proved here (it is up to a cubic twist by `2`). `RH.TwinPrime.TwinPrimeStatement` is not proved.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinFq

/-! ## 1. A twin pair in the tower is two twists -/

/-- **The tower at an odd prime, over any field**: for `ℓ` an odd prime and `k ≥ 1`, `X^{ℓ^k} − β` and `X^{ℓ^k} − β + c` are both
irreducible exactly when neither `β` nor `β − c` is an `ℓ`-th power. The degree does not enter. (Mathlib's
`X_pow_sub_C_irreducible_iff_of_prime_pow`, twice.) -/
theorem pure_twin_iff_of_odd_prime {K : Type*} [Field K] {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (β c : K) {k : ℕ}
    (hk : k ≠ 0) :
    (Irreducible (X ^ (ℓ ^ k) - C β : K[X]) ∧ Irreducible (X ^ (ℓ ^ k) - C β + C c : K[X])) ↔
      ((∀ b : K, b ^ ℓ ≠ β) ∧ (∀ b : K, b ^ ℓ ≠ β - c)) := by
  have e : (X ^ (ℓ ^ k) - C β + C c : K[X]) = X ^ (ℓ ^ k) - C (β - c) := by
    rw [C_sub]
    ring
  rw [e, X_pow_sub_C_irreducible_iff_of_prime_pow hℓ h2 hk, X_pow_sub_C_irreducible_iff_of_prime_pow hℓ h2 hk]

section Tower

variable {F : Type} [Field F] [Fintype F]

/-- **The tower at `ℓ = 2`, both ways**: for `q ≡ 1 (mod 4)` and `k ≥ 1`, `X^{2^k} − a` is irreducible exactly when `a` is not a
square. -/
theorem irreducible_two_pow_iff (hm : Fintype.card F % 4 = 1) (a : F) {k : ℕ} (hk : k ≠ 0) :
    Irreducible (X ^ (2 ^ k) - C a : F[X]) ↔ ¬ IsSquare a := by
  constructor
  · rintro h ⟨r, hr⟩
    exact pow_ne_of_irreducible_X_pow_sub_C h (dvd_pow_self 2 hk) (by norm_num) r (by rw [hr]; ring)
  · intro ha
    have hm1 : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.2 (by omega)
    have hna : ¬ IsSquare (-a) := fun h => by
      obtain ⟨i, hi⟩ := hm1
      obtain ⟨r, hr⟩ := h
      exact ha ⟨i * r, by linear_combination (r * r) * hi - hr⟩
    exact irreducible_X_pow_two_pow_sub_C ha hna k

/-- **A twin pair in the tower is two twists**: for `q ≡ 1 (mod 4)` and `k ≥ 1`, `X^{2^k} − β` and `X^{2^k} − β + c` are both
irreducible exactly when `β` and `β − c` are both non-squares. The degree does not enter. -/
theorem pure_twin_iff_two_twists (hm : Fintype.card F % 4 = 1) (β c : F) {k : ℕ} (hk : k ≠ 0) :
    (Irreducible (X ^ (2 ^ k) - C β : F[X]) ∧ Irreducible (X ^ (2 ^ k) - C β + C c : F[X])) ↔
      (¬ IsSquare β ∧ ¬ IsSquare (β - c)) := by
  have e : (X ^ (2 ^ k) - C β + C c : F[X]) = X ^ (2 ^ k) - C (β - c) := by
    rw [C_sub]
    ring
  rw [e, irreducible_two_pow_iff hm β hk, irreducible_two_pow_iff hm (β - c) hk]

/-- The same in the tree's words: `X^{2^k} − β` is a twin pair (`IsTwinPairFq`: with `f + 1`) exactly when `β` and `β − 1` are
non-squares. At `k = 1` it is a quadratic twin pair, so a quadratic twin pair `X² − β` is a twin pair in every degree `2^k`. -/
theorem isTwinPairFq_pure_iff [DecidableEq F] (hm : Fintype.card F % 4 = 1) (β : F) {k : ℕ} (hk : k ≠ 0) :
    RH.TwinPrime.IsTwinPairFq (X ^ (2 ^ k) - C β : F[X]) ↔ (¬ IsSquare β ∧ ¬ IsSquare (β - 1)) := by
  have h := pure_twin_iff_two_twists hm β 1 hk
  rw [C_1] at h
  constructor
  · rintro ⟨-, h1, h2⟩
    exact h.1 ⟨h1, h2⟩
  · intro hb
    exact ⟨monic_X_pow_sub_C β (pow_ne_zero _ two_ne_zero), (h.2 hb).1, (h.2 hb).2⟩

open Classical in
/-- **The count in every degree of the tower**: for `q ≡ 1 (mod 4)` and every `k ≥ 1` there are exactly `(q − 1)/4` twin pairs
`X^{2^k} − β`, `X^{2^k} − β + 1`. It is `four_card_nonsq_pair`, the tree's count of pairs of non-squares `d`, `d − 4`, at
`d = 4β`. -/
theorem four_card_pure_twin (hm : Fintype.card F % 4 = 1) {k : ℕ} (hk : k ≠ 0) :
    4 * ((univ.filter fun β : F => RH.TwinPrime.IsTwinPairFq (X ^ (2 ^ k) - C β : F[X])).card : ℤ) =
      Fintype.card F - 1 := by
  have hchar : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_iff_char_two.1 h
    omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have hχ4 : quadraticChar F 4 = 1 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact quadraticChar_sq_one' h2
  have hm1 : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2 (FiniteField.isSquare_neg_one_iff.2 (by omega))
  have h4d : ∀ d : F, 4 * (d / 4) = d := fun d => by rw [mul_div_assoc', mul_div_cancel_left₀ _ h4]
  have hcard : (univ.filter fun β : F => RH.TwinPrime.IsTwinPairFq (X ^ (2 ^ k) - C β : F[X])).card =
      (univ.filter fun d : F => quadraticChar F d = -1 ∧ quadraticChar F (d - 4) = -1).card := by
    refine Finset.card_bij (fun β _ => 4 * β) ?_ ?_ ?_
    · intro β hβ
      simp only [mem_filter, mem_univ, true_and] at hβ ⊢
      obtain ⟨hb1, hb2⟩ := (isTwinPairFq_pure_iff hm β hk).1 hβ
      refine ⟨?_, ?_⟩
      · rw [map_mul, hχ4, one_mul]
        exact quadraticChar_neg_one_iff_not_isSquare.2 hb1
      · rw [show 4 * β - 4 = 4 * (β - 1) by ring, map_mul, hχ4, one_mul]
        exact quadraticChar_neg_one_iff_not_isSquare.2 hb2
    · intro a _ b _ hab
      exact mul_left_cancel₀ h4 hab
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      have e1 : quadraticChar F (d / 4) = quadraticChar F d := by
        have : quadraticChar F d = quadraticChar F 4 * quadraticChar F (d / 4) := by
          rw [← map_mul, h4d]
        rw [this, hχ4, one_mul]
      have e2 : quadraticChar F (d / 4 - 1) = quadraticChar F (d - 4) := by
        have : quadraticChar F (d - 4) = quadraticChar F 4 * quadraticChar F (d / 4 - 1) := by
          rw [← map_mul, mul_sub, mul_one, h4d]
        rw [this, hχ4, one_mul]
      refine ⟨d / 4, ?_, h4d d⟩
      simp only [mem_filter, mem_univ, true_and]
      refine (isTwinPairFq_pure_iff hm (d / 4) hk).2 ⟨?_, ?_⟩
      · rw [← quadraticChar_neg_one_iff_not_isSquare, e1]
        exact hd.1
      · rw [← quadraticChar_neg_one_iff_not_isSquare, e2]
        exact hd.2
  rw [hcard, RH.TwinPrime.four_card_nonsq_pair hchar, hm1]
  ring

end Tower

/-! ## 2. The twin step on the three characters mod 8 -/

/-- **The twin step on the characters of `ℚ(ζ₈)`**: for odd `n`, `χ₄(n + 2) = −χ₄(n)`, `χ₈(n + 2) = −χ₈′(n)` and
`χ₈′(n + 2) = χ₈(n)`. The step `n ↦ n + 2` is a quarter turn on the pair `(χ₈, χ₈′)`, the characters of `ℚ(√2)` and `ℚ(√−2)`, and
a half turn on `χ₄`, the character of `ℚ(i)`. -/
theorem twin_step_characters {n : ℕ} (hn : Odd n) :
    ZMod.χ₄ ((n + 2 : ℕ) : ZMod 4) = -ZMod.χ₄ (n : ZMod 4) ∧
    ZMod.χ₈ ((n + 2 : ℕ) : ZMod 8) = -ZMod.χ₈' (n : ZMod 8) ∧
    ZMod.χ₈' ((n + 2 : ℕ) : ZMod 8) = ZMod.χ₈ (n : ZMod 8) := by
  obtain ⟨j, rfl⟩ := hn
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    generalize (j : ZMod 4) = a
    revert a
    decide
  · push_cast
    generalize (j : ZMod 8) = a
    revert a
    decide
  · push_cast
    generalize (j : ZMod 8) = a
    revert a
    decide

/-! ## 3. The two nodes of the twin Frey family, and the three shifts -/

section Frey

open RH.TwinPrime.TwinFrey RH.TwinPrime.Octic RH.ChowlaMany

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem qc_zero : qc F (0 : F) = 0 := by
  rw [qc_apply, quadraticChar_zero]
  simp

theorem qc_mul_sq {x : F} (hx : x ≠ 0) (y : F) : qc F (y * x ^ 2) = qc F y := by
  rw [map_mul, qc_apply (x ^ 2), quadraticChar_sq_one' hx]
  simp

/-- **The node at `n = 0` carries the twist by `2`**: `tf(0) = −χ(2)`. The fibre is `y² = x²(x + 2)`, a node whose tangents
are `y² = 2x²`. -/
theorem tf_zero (hF : ringChar F ≠ 2) : tf (0 : F) = -qc F 2 := by
  unfold tf
  have hpt : ∀ x : F, qc F (x * (x - 0) * (x + 2)) = qc F (x - (-2)) - if x = 0 then qc F 2 else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have e : (0 : F) * (0 - 0) * (0 + 2) = 0 := by ring
      rw [if_pos rfl, e, qc_zero, zero_sub, neg_neg, sub_self]
    · rw [if_neg hx, sub_zero, sub_zero, sub_neg_eq_add, show x * x * (x + 2) = (x + 2) * x ^ 2 by ring,
        qc_mul_sq hx]
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_sub_distrib, sum_qc_sub_right hF (-2),
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), zero_sub]

/-- **The node at `n = −2` carries the twist by `−2`**: `tf(−2) = −χ(−2)`. The fibre is `y² = x(x + 2)²`, a node whose tangents
are `y² = −2(x + 2)²`. -/
theorem tf_neg_two (hF : ringChar F ≠ 2) : tf (-2 : F) = -qc F (-2) := by
  unfold tf
  have hpt : ∀ x : F, qc F (x * (x - (-2)) * (x + 2)) = qc F (x - 0) - if x = -2 then qc F (-2) else 0 := by
    intro x
    by_cases hx : x = -2
    · subst hx
      have e : (-2 : F) * (-2 - (-2)) * (-2 + 2) = 0 := by ring
      rw [if_pos rfl, e, qc_zero, sub_zero, sub_self]
    · have hx2 : x + 2 ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
      rw [if_neg hx, sub_zero, sub_zero, sub_neg_eq_add, show x * (x + 2) * (x + 2) = x * (x + 2) ^ 2 by ring,
        qc_mul_sq hx2]
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_sub_distrib, sum_qc_sub_right hF 0,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), zero_sub]

/-- The modulus of the twin Frey shifts `0, n/4, −1/2` is `−2/n`. -/
theorem twin_modulus (hF : ringChar F ≠ 2) {n : F} (hn : n ≠ 0) : modulus 0 (n / 4) (-(1 / 2)) = -2 / n := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have E1 : n = 4 * (n / 4) := by rw [mul_div_assoc', mul_div_cancel_left₀ _ h4]
  have E2 : (2 : F) * (1 / 2) = 1 := by rw [mul_one_div, div_self h2]
  have hden : n / 4 - 0 ≠ 0 := by
    rw [sub_zero]
    exact div_ne_zero hn h4
  unfold modulus
  rw [div_eq_div_iff hden hn]
  linear_combination (-(1 / 2 : F)) * E1 - 2 * (n / 4) * E2

/-- **Exchanging the two nonzero shifts fixes the fibre `n = 2`**: there the shifts are `0, 1/2, −1/2` and the modulus is `−1` in
either order. -/
theorem gauss_fibre_fixed (hF : ringChar F ≠ 2) :
    modulus (0 : F) (2 / 4) (-(1 / 2)) = -1 ∧ modulus (0 : F) (-(1 / 2)) (2 / 4) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h1 : modulus (0 : F) (2 / 4) (-(1 / 2)) = -1 := by
    rw [twin_modulus hF h2, neg_div, div_self h2]
  refine ⟨h1, ?_⟩
  rw [modulus_swap12, h1]
  norm_num

/-- `j = 1728` at the modulus `−1`. -/
theorem jLegendre_neg_one (hF : ringChar F ≠ 2) : RH.CMCorners.jLegendre (-1 : F) = 1728 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  unfold RH.CMCorners.jLegendre
  rw [show ((-1 : F)) ^ 2 - (-1) + 1 = 3 by ring, show ((-1 : F)) ^ 2 * (-1 - 1) ^ 2 = 4 by ring, div_eq_iff h4]
  norm_num

/-- **Turning the three shifts fixes the modulus exactly on `n² + 2n + 4 = 0`**, the fibre where `c₄ = 16(n² + 2n + 4)` of the
twin Frey curve vanishes. -/
theorem rotation_fixed_iff (hF : ringChar F ≠ 2) {n : F} (hn : n ≠ 0) (hn2 : n + 2 ≠ 0) :
    modulus (n / 4) (-(1 / 2)) 0 = modulus 0 (n / 4) (-(1 / 2)) ↔ n ^ 2 + 2 * n + 4 = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have E1 : n = 4 * (n / 4) := by rw [mul_div_assoc', mul_div_cancel_left₀ _ h4]
  have E2 : (2 : F) * (1 / 2) = 1 := by rw [mul_one_div, div_self h2]
  have hden : -(1 / 2) - n / 4 ≠ 0 := by
    intro h0
    apply hn2
    linear_combination (-4) * h0 + E1 - 2 * E2
  rw [twin_modulus hF hn]
  unfold modulus
  rw [div_eq_div_iff hden hn]
  constructor
  · intro h
    linear_combination (-4) * h + (n + 2) * E1 - 4 * E2
  · intro hT
    exact mul_left_cancel₀ h4 (by linear_combination (-1 : F) * hT + (n + 2) * E1 - 4 * E2)

/-- **`j = 0` on that fibre.** -/
theorem eisenstein_fibre_j {n : F} (hn : n ≠ 0) (h : n ^ 2 + 2 * n + 4 = 0) : RH.CMCorners.jLegendre (-2 / n) = 0 := by
  have hni : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have h0 : (-2 / n) ^ 2 - (-2 / n) + 1 = 0 := by
    linear_combination (n⁻¹) ^ 2 * h - (n * n⁻¹ + 1 + 2 * n⁻¹) * hni
  unfold RH.CMCorners.jLegendre
  rw [h0]
  simp

/-- **The chain.** For `q ≡ 1 (mod 4)`, `q ≥ 7`, with `ψ² = χ`: the three-point sum of degree 2 at the shifts `0, n/4, −1/2` is
`q tf(n)`; the two nodes of the twin Frey family carry the twists by `2` and `−2`; its fibre `n = 2` carries the Gaussian trace;
a pair `X^{2^k} − β`, `X^{2^k} − β + 1` is a twin pair exactly when `β`, `β − 1` are non-squares, in every degree `2^k`; and there
are twin pairs of every large degree. -/
theorem twin_chain (hF : ringChar F ≠ 2) (hm : Fintype.card F % 4 = 1) (hq : 7 ≤ Fintype.card F)
    (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    (∀ n : F, ((tripleQuad 0 (n / 4) (-(1 / 2)) : ℤ) : ℂ) = Fintype.card F * tf n) ∧
    (tf (0 : F) = -qc F 2 ∧ tf (-2 : F) = -qc F (-2)) ∧
    tf (2 : F) = jacobiSum ψ ψ + jacobiSum ψ⁻¹ ψ⁻¹ ∧
    (∀ k : ℕ, k ≠ 0 → ∀ β : F,
      RH.TwinPrime.IsTwinPairFq (X ^ (2 ^ k) - C β : F[X]) ↔ (¬ IsSquare β ∧ ¬ IsSquare (β - 1))) ∧
    TwinPrimeStatementFq F 1 :=
  ⟨fun n => tripleQuad_twinFrey hF n, ⟨tf_zero hF, tf_neg_two hF⟩, tf_two hF ψ hψ,
    fun _ hk β => isTwinPairFq_pure_iff hm β hk, twinPrimeStatementFq F hq 1⟩

end Frey

#print axioms RH.TwinFq.pure_twin_iff_of_odd_prime
#print axioms RH.TwinFq.pure_twin_iff_two_twists
#print axioms RH.TwinFq.four_card_pure_twin
#print axioms RH.TwinFq.twin_step_characters
#print axioms RH.TwinFq.tf_zero
#print axioms RH.TwinFq.tf_neg_two
#print axioms RH.TwinFq.rotation_fixed_iff
#print axioms RH.TwinFq.eisenstein_fibre_j
#print axioms RH.TwinFq.twin_chain

end RH.TwinFq
