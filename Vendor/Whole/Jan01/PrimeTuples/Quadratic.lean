import Vendor.Whole.Jan01.PrimeTuples.NonResidues
import Vendor.Whole.Jan01.ChowlaMany.Legendre

/-!
# The prime k-tuples conjecture for monic quadratics over `𝔽_q`

Tom, 2027-01-01: "Build it".

The Hardy–Littlewood tuple conjecture over `𝔽_q[t]` in the large-`q` limit is Bary-Soroker's theorem (IMRN 2014): for distinct
`h₁, …, h_k` of degree `< n`, the number of monic `f` of degree `n` with every `f + hᵢ` irreducible is `qⁿ/nᵏ (1 + O(q^{−1/2}))`.
Here it is in degree `n = 2`, for every `k` and every set of distinct shifts `hᵢ = αᵢX + βᵢ`, with an explicit error
(`prime_tuples_quadratic`):

`|2ᵏ N − q²| ≤ 2ᵏ q (8k(⌊√q⌋ + 1) + k² + k)`, `N = #{f = X² + bX + c : every f + αᵢX + βᵢ is irreducible}`,

for odd `q ≥ 16k²`; so `N = (1 + o(1)) q²/2ᵏ` as `q → ∞` (`prime_tuples_quadratic_limit`).

The route. A monic quadratic over `𝔽_q`, `q` odd, is irreducible exactly when its discriminant is a non-square
(`RH.TwinPrime.irreducible_quadratic_iff`). For `f = X² + bX + c` the discriminants are `(b + αᵢ)² − 4(c + βᵢ) = −4c + uᵢ(b)`,
`uᵢ(b) = (b + αᵢ)² − 4βᵢ`, so for each `b` the count over `c` is a count of tuples of non-residues (`tupleCount_eq`), Weil's bound
for products of distinct linear factors gives it when the `uᵢ(b)` are distinct (`RH.PrimeTuples.nonsqCount_bound`), and they
fail to be distinct for at most `k²` values of `b` (`bad_card_le`): `uᵢ(b) = uⱼ(b)` is linear in `b` with leading coefficient
`2(αᵢ − αⱼ)`, and when `αᵢ = αⱼ` it forces `βᵢ = βⱼ`.

Exactly, for constant shifts: `N = q · #{z : every z − βᵢ is a non-square}` (`tupleCount_const`). For three constant shifts the
count is the trace of Frobenius of Legendre's curve (`prime_triples_quadratic`):

`8N = q (q − 3 − χ(β₁ − β₀) L(m) − Σᵢ ∏ⱼ (1 − χ(βᵢ − βⱼ)))`, `m = (β₂ − β₀)/(β₁ − β₀)`,

with `L(m) = −a_q(y² = x(x − 1)(x − m))` (`RH.ChowlaMany.legendre_points`, `legendreSum_eq_neg_trace`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `N(α, β)`: the monic quadratics `f = X² + bX + c` with `f + αᵢX + βᵢ` irreducible for every `i`. -/
def tupleCount {k : ℕ} (α β : Fin k → F) : ℕ :=
  Nat.card {bc : F × F // ∀ i, Irreducible (X ^ 2 + C bc.1 * X + C bc.2 + (C (α i) * X + C (β i)) : F[X])}

theorem irreducible_shift_iff (hF : ringChar F ≠ 2) (b c a e : F) :
    Irreducible (X ^ 2 + C b * X + C c + (C a * X + C e) : F[X]) ↔
      quadraticChar F ((b + a) ^ 2 - 4 * (c + e)) = -1 := by
  have h : (X ^ 2 + C b * X + C c + (C a * X + C e) : F[X]) = X ^ 2 + C (b + a) * X + C (c + e) := by
    simp only [C_add]; ring
  rw [h, RH.TwinPrime.irreducible_quadratic_iff hF (RH.TwinPrime.quad_monic_natDegree _ _).1
    (RH.TwinPrime.quad_monic_natDegree _ _).2, RH.TwinPrime.discr_quad]

/-- **The tuple count, line by line**: for each `b`, a count of tuples of non-residues. -/
theorem tupleCount_eq (hF : ringChar F ≠ 2) {k : ℕ} (α β : Fin k → F) :
    (tupleCount α β : ℤ) = ∑ b : F, (nonsqCount (fun i => (b + α i) ^ 2 - 4 * β i) : ℤ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have e1 : tupleCount α β = (univ.filter fun bc : F × F =>
      ∀ i, quadraticChar F ((bc.1 + α i) ^ 2 - 4 * (bc.2 + β i)) = -1).card := by
    have hiff : ∀ bc : F × F,
        (∀ i, Irreducible (X ^ 2 + C bc.1 * X + C bc.2 + (C (α i) * X + C (β i)) : F[X])) ↔
          ∀ i, quadraticChar F ((bc.1 + α i) ^ 2 - 4 * (bc.2 + β i)) = -1 :=
      fun bc => forall_congr' fun i => irreducible_shift_iff hF bc.1 bc.2 (α i) (β i)
    unfold tupleCount
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e1, Finset.natCast_card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [nonsqCount, Finset.natCast_card_filter]
  refine Fintype.sum_bijective (fun c : F => -4 * c)
    (Finite.injective_iff_bijective.1 fun c c' h => mul_left_cancel₀ (neg_ne_zero.2 h4) h) _ _ fun c => ?_
  have e : ∀ i, (b + α i) ^ 2 - 4 * (c + β i) = -4 * c + ((b + α i) ^ 2 - 4 * β i) := fun i => by ring
  simp only [e]

/-- **The bad lines are few**: the `b` at which two of the `uᵢ(b)` agree number at most `k²`. -/
theorem bad_card_le (hF : ringChar F ≠ 2) {k : ℕ} {α β : Fin k → F}
    (hinj : Function.Injective fun i => (α i, β i)) :
    (univ.filter fun b : F =>
      ¬ ∀ i j : Fin k, (b + α i) ^ 2 - 4 * β i = (b + α j) ^ 2 - 4 * β j → i = j).card ≤ k ^ 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  calc _ ≤ ((univ : Finset (Fin k × Fin k)).biUnion fun ij => univ.filter fun b : F =>
          ij.1 ≠ ij.2 ∧ (b + α ij.1) ^ 2 - 4 * β ij.1 = (b + α ij.2) ^ 2 - 4 * β ij.2).card := by
        apply Finset.card_le_card
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb
        push Not at hb
        obtain ⟨i, j, hij, hne⟩ := hb
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨(i, j), hne, hij⟩
    _ ≤ ∑ ij : Fin k × Fin k, (univ.filter fun b : F =>
          ij.1 ≠ ij.2 ∧ (b + α ij.1) ^ 2 - 4 * β ij.1 = (b + α ij.2) ^ 2 - 4 * β ij.2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ij : Fin k × Fin k, 1 := Finset.sum_le_sum fun ij _ => Finset.card_le_one.2 fun b hb b' hb' => by
        simp only [mem_filter, mem_univ, true_and] at hb hb'
        obtain ⟨hij, e⟩ := hb
        obtain ⟨-, e'⟩ := hb'
        by_cases ha : α ij.1 = α ij.2
        · exfalso
          apply hij
          have hb4 : (4 : F) * (β ij.1 - β ij.2) = 0 := by rw [ha] at e; linear_combination -e
          have hβ : β ij.1 = β ij.2 := sub_eq_zero.1 ((mul_eq_zero.1 hb4).resolve_left h4)
          apply hinj
          simp only [ha, hβ]
        · apply mul_left_cancel₀ (mul_ne_zero h2 (sub_ne_zero.2 ha))
          linear_combination e - e'
    _ = k ^ 2 := by simp [sq]

/-- **The prime k-tuples conjecture for monic quadratics over `𝔽_q`**, with Weil's error: for distinct shifts
`hᵢ = αᵢX + βᵢ` and odd `q ≥ 16k²`, `|2ᵏ N − q²| ≤ 2ᵏ q (8k(⌊√q⌋ + 1) + k² + k)`. -/
theorem prime_tuples_quadratic (hq : Odd (Fintype.card F)) {k : ℕ} {α β : Fin k → F}
    (hinj : Function.Injective fun i => (α i, β i)) (hbig : 16 * k ^ 2 ≤ Fintype.card F) :
    |2 ^ k * (tupleCount α β : ℤ) - (Fintype.card F : ℤ) ^ 2| ≤
      (2 : ℤ) ^ k * Fintype.card F * (8 * k * (Nat.sqrt (Fintype.card F) + 1) + k ^ 2 + k) := by
  have hF : ringChar F ≠ 2 := by
    intro h2
    exact (Nat.not_even_iff_odd.mpr hq) (Nat.even_iff.mpr (FiniteField.even_card_of_char_two h2))
  have hq2 : (Fintype.card F : ℤ) ^ 2 = ∑ _b : F, (Fintype.card F : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  rw [tupleCount_eq hF, Finset.mul_sum, hq2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not univ
    (fun b : F => ∀ i j : Fin k, (b + α i) ^ 2 - 4 * β i = (b + α j) ^ 2 - 4 * β j → i = j)]
  have h2k : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hX : (0 : ℤ) ≤ 2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1) + k) := by positivity
  have hgood : ∑ b ∈ univ.filter (fun b : F =>
        ∀ i j : Fin k, (b + α i) ^ 2 - 4 * β i = (b + α j) ^ 2 - 4 * β j → i = j),
      |2 ^ k * (nonsqCount (fun i => (b + α i) ^ 2 - 4 * β i) : ℤ) - Fintype.card F| ≤
      Fintype.card F * (2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1) + k)) := by
    calc _ ≤ ∑ _b ∈ univ.filter (fun b : F =>
            ∀ i j : Fin k, (b + α i) ^ 2 - 4 * β i = (b + α j) ^ 2 - 4 * β j → i = j),
          2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1) + k : ℤ) :=
          Finset.sum_le_sum fun b hb => nonsqCount_bound hq (mem_filter.1 hb).2 hbig
      _ = (univ.filter (fun b : F =>
            ∀ i j : Fin k, (b + α i) ^ 2 - 4 * β i = (b + α j) ^ 2 - 4 * β j → i = j)).card *
          (2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1) + k : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card F * (2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1) + k)) := by
          gcongr
          exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])
  have hbad : ∑ b ∈ univ.filter (fun b : F =>
        ¬ ∀ i j : Fin k, (b + α i) ^ 2 - 4 * β i = (b + α j) ^ 2 - 4 * β j → i = j),
      |2 ^ k * (nonsqCount (fun i => (b + α i) ^ 2 - 4 * β i) : ℤ) - Fintype.card F| ≤
      k ^ 2 * (2 ^ k * Fintype.card F) := by
    calc _ ≤ ∑ _b ∈ univ.filter (fun b : F =>
            ¬ ∀ i j : Fin k, (b + α i) ^ 2 - 4 * β i = (b + α j) ^ 2 - 4 * β j → i = j),
          (2 ^ k * Fintype.card F : ℤ) := Finset.sum_le_sum fun b _ => by
            have hn : (nonsqCount (fun i => (b + α i) ^ 2 - 4 * β i) : ℤ) ≤ Fintype.card F := by
              exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])
            have hn0 : (0 : ℤ) ≤ nonsqCount (fun i => (b + α i) ^ 2 - 4 * β i) := by positivity
            have hq0 : (0 : ℤ) ≤ Fintype.card F := by positivity
            rw [abs_le]; constructor <;> nlinarith
      _ = (univ.filter (fun b : F =>
            ¬ ∀ i j : Fin k, (b + α i) ^ 2 - 4 * β i = (b + α j) ^ 2 - 4 * β j → i = j)).card *
          (2 ^ k * Fintype.card F : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k ^ 2 * (2 ^ k * Fintype.card F) := by
          gcongr
          exact_mod_cast bad_card_le hF hinj
  calc _ ≤ (Fintype.card F : ℤ) * (2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1) + k)) +
        (k : ℤ) ^ 2 * (2 ^ k * Fintype.card F) := add_le_add hgood hbad
    _ = _ := by ring

/-- **The count tends to `q²/2ᵏ`**: for every `ε > 0` there is `Q` with `|2ᵏ N − q²| ≤ ε q²` over every finite field with
`q ≥ Q` odd elements, for every set of `k` distinct shifts. -/
theorem prime_tuples_quadratic_limit (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Odd (Fintype.card K) → Q ≤ Fintype.card K →
      ∀ α β : Fin k → K, Function.Injective (fun i => (α i, β i)) →
        |(2 ^ k * tupleCount α β : ℝ) - (Fintype.card K : ℝ) ^ 2| ≤ ε * (Fintype.card K : ℝ) ^ 2 := by
  set D : ℝ := 2 ^ k * ((k : ℝ) ^ 2 + 17 * k + 1) with hD
  set M : ℕ := ⌈D / ε⌉₊ + 1 with hM
  refine ⟨16 * k ^ 2 + M ^ 2, ?_⟩
  intro K _ _ _ hK hQ α β hinj
  have hbig : 16 * k ^ 2 ≤ Fintype.card K := le_trans (Nat.le_add_right _ _) hQ
  have hb := prime_tuples_quadratic hK hinj hbig
  set q := Fintype.card K with hq
  set s := Nat.sqrt q with hs
  have hsM : M ≤ s := Nat.le_sqrt.2 (by nlinarith [hQ])
  have hs1 : 1 ≤ s := le_trans (by omega) hsM
  have hsq : s * s ≤ q := Nat.sqrt_le q
  have hDε : D / ε ≤ s := by
    have h1 := Nat.le_ceil (D / ε)
    have h2 : ((⌈D / ε⌉₊ : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : ⌈D / ε⌉₊ ≤ s)
    linarith
  have hbR := (Int.cast_le (R := ℝ)).2 hb
  push_cast at hbR
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsqR : (s : ℝ) * s ≤ q := by exact_mod_cast hsq
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hA : 8 * (k : ℝ) * (s + 1) + k ^ 2 + k ≤ ((k : ℝ) ^ 2 + 17 * k + 1) * s := by
    nlinarith [mul_nonneg hk0 (sub_nonneg.2 hs1R), mul_nonneg (mul_nonneg hk0 hk0) (sub_nonneg.2 hs1R)]
  have hDs : D ≤ ε * s := by have := (div_le_iff₀ hε).1 hDε; linarith
  have hB : (2 : ℝ) ^ k * q * (8 * k * (s + 1) + k ^ 2 + k) ≤ ε * q ^ 2 := by
    calc (2 : ℝ) ^ k * q * (8 * k * (s + 1) + k ^ 2 + k) ≤ (2 : ℝ) ^ k * q * (((k : ℝ) ^ 2 + 17 * k + 1) * s) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = q * s * D := by rw [hD]; ring
      _ ≤ q * s * (ε * s) := mul_le_mul_of_nonneg_left hDs (by positivity)
      _ = ε * q * (s * s) := by ring
      _ ≤ ε * q * q := mul_le_mul_of_nonneg_left hsqR (by positivity)
      _ = ε * q ^ 2 := by ring
  exact hbR.trans hB

/-! ### Constant shifts, exactly -/

/-- **Constant shifts**: `N = q · #{z : every z − βᵢ is a non-square}`. -/
theorem tupleCount_const (hF : ringChar F ≠ 2) {k : ℕ} (β : Fin k → F) :
    (tupleCount (fun _ => (0 : F)) β : ℤ) = Fintype.card F * nonsqCount (fun i => -β i) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hb : ∀ b : F, (nonsqCount (fun i => (b + 0) ^ 2 - 4 * β i) : ℤ) = nonsqCount (fun i => -β i) := by
    intro b
    rw [nonsqCount, nonsqCount, Finset.natCast_card_filter, Finset.natCast_card_filter]
    symm
    refine Fintype.sum_bijective (fun z : F => 4 * z - b ^ 2)
      (Finite.injective_iff_bijective.1 fun z z' h => mul_left_cancel₀ h4 (by linear_combination h)) _ _
      fun z => ?_
    have e : ∀ i, quadraticChar F (4 * z - b ^ 2 + ((b + 0) ^ 2 - 4 * β i)) = quadraticChar F (z + -β i) := by
      intro i
      rw [show 4 * z - b ^ 2 + ((b + 0) ^ 2 - 4 * β i) = 2 ^ 2 * (z + -β i) by ring, map_mul,
        quadraticChar_sq_one' h2, one_mul]
    simp only [e]
  rw [tupleCount_eq hF]
  calc ∑ b : F, (nonsqCount (fun i => (b + (fun _ => (0 : F)) i) ^ 2 - 4 * β i) : ℤ)
      = ∑ _b : F, (nonsqCount (fun i => -β i) : ℤ) := Finset.sum_congr rfl fun b _ => hb b
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Three constant shifts: Legendre's curve -/

theorem sum_char_shift (hF : ringChar F ≠ 2) (a : F) : ∑ x : F, quadraticChar F (x + a) = 0 := by
  rw [show (∑ x : F, quadraticChar F (x + a)) = ∑ x : F, quadraticChar F x from
    Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => rfl]
  exact quadraticChar_sum_zero hF

theorem sum_char_pair (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (x + a) * quadraticChar F (x + b) = -1 := by
  rw [show (∑ x : F, quadraticChar F (x + a) * quadraticChar F (x + b)) =
      ∑ d : F, quadraticChar F d * quadraticChar F (d - (a - b)) from
    Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => by
      show _ = quadraticChar F (x + a) * quadraticChar F (x + a - (a - b))
      rw [show x + a - (a - b) = x + b by ring]]
  exact RH.TwinPrime.jacobsthal_shift hF (sub_ne_zero.2 hab)

theorem sum_char_triple (hF : ringChar F ≠ 2) {b₀ b₁ : F} (h01 : b₀ ≠ b₁) (b₂ : F) :
    ∑ x : F, quadraticChar F ((x - b₀) * (x - b₁) * (x - b₂)) =
      quadraticChar F (b₁ - b₀) * RH.ChowlaMany.legendreSum ((b₂ - b₀) / (b₁ - b₀)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  rw [← RH.ChowlaMany.cubic_legendre hF h01 b₂]
  refine Fintype.sum_bijective (fun z : F => 4 * z)
    (Finite.injective_iff_bijective.1 fun z z' h => mul_left_cancel₀ h4 h) _ _ fun z => ?_
  show _ = quadraticChar F ((4 * z - 4 * b₀) * (4 * z - 4 * b₁) * (4 * z - 4 * b₂))
  rw [show (4 * z - 4 * b₀) * (4 * z - 4 * b₁) * (4 * z - 4 * b₂) =
      8 ^ 2 * ((z - b₀) * (z - b₁) * (z - b₂)) by ring, map_mul (quadraticChar F) (8 ^ 2),
      quadraticChar_sq_one' h8, one_mul]

/-- **Three non-residues in a row, exactly**: for distinct `β₀, β₁, β₂`,
`8 #{z : every z − βᵢ a non-square} = q − 3 − χ(β₁ − β₀) L(m) − Σᵢ ∏ⱼ (1 − χ(βᵢ − βⱼ))`. -/
theorem nonsqCount_three (hF : ringChar F ≠ 2) {β : Fin 3 → F} (hβ : Function.Injective β) :
    8 * (nonsqCount (fun i => -β i) : ℤ) = Fintype.card F - 3 -
      quadraticChar F (β 1 - β 0) * RH.ChowlaMany.legendreSum ((β 2 - β 0) / (β 1 - β 0)) -
      ∑ i, ∏ j, (1 - quadraticChar F (β i - β j)) := by
  have hu : Function.Injective (fun i => -β i) := fun i j h => hβ (neg_injective h)
  have hex := nonsq_exact hu
  have hcorr : ∑ i, ∏ j, (1 - quadraticChar F (-β j - -β i)) =
      ∑ i, ∏ j, (1 - quadraticChar F (β i - β j)) :=
    Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
      rw [show -β j - -β i = β i - β j by ring]
  have hx : ∀ x : F, ∏ i, (1 - quadraticChar F (x + -β i)) =
      1 - (quadraticChar F (x + -β 0) + quadraticChar F (x + -β 1) + quadraticChar F (x + -β 2)) +
        (quadraticChar F (x + -β 0) * quadraticChar F (x + -β 1) +
          quadraticChar F (x + -β 0) * quadraticChar F (x + -β 2) +
          quadraticChar F (x + -β 1) * quadraticChar F (x + -β 2)) -
        quadraticChar F ((x - β 0) * (x - β 1) * (x - β 2)) := by
    intro x
    rw [Fin.prod_univ_three, map_mul, map_mul, sub_eq_add_neg x (β 0), sub_eq_add_neg x (β 1),
      sub_eq_add_neg x (β 2)]
    ring
  have hS1 : ∀ i, ∑ x : F, quadraticChar F (x + -β i) = 0 := fun i => sum_char_shift hF _
  have hS2 : ∀ i j, i ≠ j → ∑ x : F, quadraticChar F (x + -β i) * quadraticChar F (x + -β j) = -1 :=
    fun i j hij => sum_char_pair hF (fun h => hij (hβ (neg_injective h)))
  have d01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
  have d02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
  have d12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
  have hS3 := sum_char_triple hF (hβ.ne d01) (β 2)
  rw [show (8 : ℤ) = 2 ^ 3 by norm_num, hex, hcorr, Finset.sum_congr rfl fun x _ => hx x]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hS1, hS2 0 1 d01, hS2 0 2 d02, hS2 1 2 d12, hS3]
  ring

/-- **Prime triples of monic quadratics, exactly**: for distinct constant shifts `β₀, β₁, β₂`, the monic quadratics `f` with
`f + β₀`, `f + β₁`, `f + β₂` all irreducible number `N` with
`8N = q (q − 3 − χ(β₁ − β₀) L(m) − Σᵢ ∏ⱼ (1 − χ(βᵢ − βⱼ)))`, `L(m) = −a_q` of `y² = x(x − 1)(x − m)`. -/
theorem prime_triples_quadratic (hF : ringChar F ≠ 2) {β : Fin 3 → F} (hβ : Function.Injective β) :
    8 * (tupleCount (fun _ => (0 : F)) β : ℤ) = Fintype.card F * (Fintype.card F - 3 -
      quadraticChar F (β 1 - β 0) * RH.ChowlaMany.legendreSum ((β 2 - β 0) / (β 1 - β 0)) -
      ∑ i, ∏ j, (1 - quadraticChar F (β i - β j))) := by
  rw [tupleCount_const hF, ← nonsqCount_three hF hβ]
  ring

end RH.PrimeTuples

#print axioms RH.PrimeTuples.tupleCount_eq
#print axioms RH.PrimeTuples.bad_card_le
#print axioms RH.PrimeTuples.prime_tuples_quadratic
#print axioms RH.PrimeTuples.prime_tuples_quadratic_limit
#print axioms RH.PrimeTuples.tupleCount_const
#print axioms RH.PrimeTuples.nonsqCount_three
#print axioms RH.PrimeTuples.prime_triples_quadratic
