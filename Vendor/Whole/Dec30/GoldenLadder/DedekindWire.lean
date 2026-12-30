import Vendor.Whole.Dec30.GoldenLadder.EveryNorm
import Vendor.Whole.Nov08.GoldenResidue

/-!
# The icosian counts and the golden Dedekind zeta function

**What the tree had**, used here by name: the golden field `K = ℚ(ω)`, `ω² = ω + 1`, its ideal count `c(n)` (the coefficients of
Mathlib's `NumberField.dedekindZeta K`), `c(pᵏ) = k + 1` at a split prime, `[k even]` at an inert one, `1` at 5 (`c_split`,
`c_inert`, `c_ram`), `c` multiplicative (`c_mul`), `c = 1 ⋆ χ₅` (`cAF_eq`) and `ζ_K = ζ · L(χ₅)` (`dedekindZeta_eq`), all in
`RH.GoldenResidue` (`Vendor/Whole/Nov08/GoldenResidue.lean`); the count at every rational norm (`count_nat`, `locFac`,
`EveryNorm.lean`).

* `unitarySq n = ∏_{p^e ∥ n} (1 + p^{2e})`, the sum of the squares of the unitary divisors of `n`.
* **`normCount_eq_conv`**: `∏ f(p, e) = Σ_{d ∣ n} d c(d) σ*₂(n/d)`, as arithmetic functions: `normAF = (n c(n)) ⋆ σ*₂`
  (`locFac_eq`, prime by prime: `(1 + ⋯ + p^e)²`, `1 + p² + ⋯ + p^{2e}`, `1 + 5 + ⋯ + 5^{2e}` against `c`).
* **`count_nat_dedekind`**: `#T(n) = 120 Σ_{d ∣ n} d c(d) σ*₂(n/d)`: the icosians of norm `n` from the golden field's ideal counts.
* **`lseries_icosians`**: for `Re s > 4`, `Σ_n #T(n) n^{−s} = 120 ζ_K(s − 1) Σ_n σ*₂(n) n^{−s}`, with `ζ_K` Mathlib's Dedekind zeta
  of the golden field; **`lseries_icosians_zeta`**: the same with `ζ_K(s − 1) = ζ(s − 1) L(s − 1, χ₅)`.

**What it teaches.** The icosians of norm `n` are counted by the golden field's ideals of norm dividing `n`, shifted by one
(`n c(n)` is the coefficient of `ζ_K(s − 1)`), and by the unitary divisors of the rest. The Dirichlet series of the counts is the
golden Dedekind zeta at `s − 1` times `Σ σ*₂(n) n^{−s}`, which is `ζ(s) ζ(s − 2)/ζ(2s − 2)` (classical, not in Lean): together
`120 ζ(s) ζ(s − 2) ζ_K(s − 1)/ζ(2s − 2)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open scoped LSeries.notation

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ### The unitary squares -/

/-- The local factor of the unitary squares. -/
def uf (p k : ℕ) : ℕ := if k = 0 then 1 else 1 + p ^ (2 * k)

/-- `σ*₂(n) = ∏_{p^e ∥ n} (1 + p^{2e})`. -/
def unitarySq (n : ℕ) : ℕ := n.factorization.prod uf

theorem fprod_mul (g : ℕ → ℕ → ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    (m * n).factorization.prod g = m.factorization.prod g * n.factorization.prod g := by
  rw [Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint (by
    rw [Nat.support_factorization, Nat.support_factorization]; exact h.disjoint_primeFactors)]

theorem fprod_prime_pow (g : ℕ → ℕ → ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) (h0 : g p 0 = 1) :
    (p ^ k).factorization.prod g = g p k := by
  rw [hp.factorization_pow, Finsupp.prod_single_index h0]

theorem locFac_zero (p : ℕ) : locFac p 0 = 1 := by
  simp only [locFac, sigq, mul_zero]; split_ifs <;> rfl

/-! ### The three local identities -/

theorem conv_split (p i : ℕ) (cs : ℕ → ℕ) :
    ∑ j ∈ Finset.range (i + 1), p ^ j * cs j * uf p (i - j) =
      ∑ j ∈ Finset.range (i + 1), p ^ j * cs j + ∑ j ∈ Finset.range i, p ^ j * cs j * p ^ (2 * (i - j)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => p ^ j * cs j)]
  have h : ∀ j ∈ Finset.range i, p ^ j * cs j * uf p (i - j) = p ^ j * cs j + p ^ j * cs j * p ^ (2 * (i - j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [uf, if_neg (by omega : i - j ≠ 0)]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp only [uf, Nat.sub_self, ↓reduceIte, mul_one]
  ring

theorem tail_shift (q : ℤ) (a : ℕ → ℤ) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), a j * q ^ (2 * (i + 1 - j)) =
      q ^ 2 * ∑ j ∈ Finset.range i, a j * q ^ (2 * (i - j)) + a i * q ^ 2 := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show 2 * (i + 1 - j) = 2 * (i - j) + 2 by omega, pow_add]
    ring
  · rw [show 2 * (i + 1 - i) = 2 by omega]

theorem geom_closed (q : ℤ) (n : ℕ) : (q - 1) * ∑ k ∈ Finset.range n, q ^ k = q ^ n - 1 := by
  rw [mul_comm, geom_sum_mul]

/-- At 5: `1 + ⋯ + 5^{2i} = Σ_{j ≤ i} 5^j + Σ_{j < i} 5^j 5^{2(i − j)}`. -/
theorem ram_local (i : ℕ) :
    sigq 5 (2 * i) = ∑ j ∈ Finset.range (i + 1), 5 ^ j * 1 + ∑ j ∈ Finset.range i, 5 ^ j * 1 * 5 ^ (2 * (i - j)) := by
  have hT : ∀ i : ℕ, (5 - 1 : ℤ) * ∑ j ∈ Finset.range i, (5 : ℤ) ^ j * 5 ^ (2 * (i - j)) = 5 ^ (2 * i + 1) - 5 ^ (i + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := tail_shift 5 (fun j => (5 : ℤ) ^ j) i
      rw [this, mul_add, ← mul_assoc, mul_comm (5 - 1 : ℤ) (5 ^ 2), mul_assoc, ih]
      ring
  apply Nat.cast_injective (R := ℤ)
  have h4 : (4 : ℤ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  push_cast
  simp only [mul_one]
  have e1 := geom_closed 5 (2 * i + 1)
  have e2 := geom_closed 5 (i + 1)
  have e3 := hT i
  rw [sigq]; push_cast
  rw [mul_add]
  norm_num at e1 e2 e3 ⊢
  linear_combination e1 - e2 - e3

/-- At a split prime: `(1 + ⋯ + p^i)² = Σ_{j ≤ i} (j + 1) p^j + Σ_{j < i} (j + 1) p^j p^{2(i − j)}`. -/
theorem split_local (p i : ℕ) (hp : 2 ≤ p) :
    sigq p i ^ 2 = ∑ j ∈ Finset.range (i + 1), p ^ j * (j + 1) +
      ∑ j ∈ Finset.range i, p ^ j * (j + 1) * p ^ (2 * (i - j)) := by
  set q : ℤ := (p : ℤ) with hq
  have hL : ∀ i : ℕ, (q - 1) ^ 2 * ∑ j ∈ Finset.range (i + 1), q ^ j * ((j : ℤ) + 1) =
      (i + 1) * q ^ (i + 2) - (i + 2) * q ^ (i + 1) + 1 := by
    intro i
    induction i with
    | zero => simp; ring
    | succ i ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hU : ∀ i : ℕ, (q - 1) ^ 2 * ∑ j ∈ Finset.range i, q ^ j * ((j : ℤ) + 1) * q ^ (2 * (i - j)) =
      q ^ (2 * i + 2) - (i + 1) * q ^ (i + 2) + i * q ^ (i + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := tail_shift q (fun j => q ^ j * ((j : ℤ) + 1)) i
      rw [this, mul_add, ← mul_assoc, mul_comm ((q - 1) ^ 2) (q ^ 2), mul_assoc, ih]
      push_cast; ring
  have hS := geom_closed q (i + 1)
  apply Nat.cast_injective (R := ℤ)
  have hq1 : (q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by rw [hq]; have h2 : (2 : ℤ) ≤ p := (by exact_mod_cast hp); omega)
  apply mul_left_cancel₀ hq1
  rw [sigq]
  push_cast
  rw [← hq, mul_add, hL i, hU i]
  have : (q - 1) ^ 2 * (∑ k ∈ Finset.range (i + 1), q ^ k) ^ 2 = (q ^ (i + 1) - 1) ^ 2 := by rw [← hS]; ring
  rw [this]; ring

/-- At an inert prime: `1 + p² + ⋯ + p^{2i} = Σ_{j ≤ i} [j even] p^j + Σ_{j < i} [j even] p^j p^{2(i − j)}`. -/
theorem inert_local (p i : ℕ) (hp : 2 ≤ p) :
    sigq (p ^ 2) i = ∑ j ∈ Finset.range (i + 1), p ^ j * (if Even j then 1 else 0) +
      ∑ j ∈ Finset.range i, p ^ j * (if Even j then 1 else 0) * p ^ (2 * (i - j)) := by
  set q : ℤ := (p : ℤ) with hq
  have key : ∀ i : ℕ,
      (q ^ 2 - 1) * ∑ j ∈ Finset.range (i + 1), q ^ j * (if Even j then (1 : ℤ) else 0) = q ^ (2 * (i / 2) + 2) - 1 ∧
      (q ^ 2 - 1) * ∑ j ∈ Finset.range i, q ^ j * (if Even j then (1 : ℤ) else 0) * q ^ (2 * (i - j)) =
        q ^ (2 * i + 2) - q ^ (2 * (i / 2) + 2) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨ihE, ihV⟩ := ih
      have hT := tail_shift q (fun j => q ^ j * (if Even j then (1 : ℤ) else 0)) i
      rcases Nat.even_or_odd i with he | ho
      · have h1 : (i + 1) / 2 = i / 2 := by obtain ⟨m, rfl⟩ := he; omega
        have hi : i = 2 * (i / 2) := by obtain ⟨m, rfl⟩ := he; omega
        have hne : ¬ Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_range_succ, mul_add, ihE, h1, if_neg hne]; simp
        · rw [hT, mul_add, ← mul_assoc, mul_comm (q ^ 2 - 1) (q ^ 2), mul_assoc, ihV, h1, if_pos he]
          push_cast
          conv_lhs => rw [show q ^ i = q ^ (2 * (i / 2)) by rw [← hi]]
          ring_nf
      · have h1 : (i + 1) / 2 = i / 2 + 1 := by obtain ⟨m, rfl⟩ := ho; omega
        have hi : i + 1 = 2 * (i / 2) + 2 := by obtain ⟨m, rfl⟩ := ho; omega
        have hev : Even (i + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.2 ho
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_range_succ, mul_add, ihE, h1, if_pos hev]
          push_cast
          rw [hi]; ring
        · rw [hT, mul_add, ← mul_assoc, mul_comm (q ^ 2 - 1) (q ^ 2), mul_assoc, ihV, h1,
            if_neg (Nat.not_even_iff_odd.2 ho)]
          push_cast; ring
  obtain ⟨hE, hV⟩ := key i
  have hS := geom_closed (q ^ 2) (i + 1)
  apply Nat.cast_injective (R := ℤ)
  have hq1 : q ^ 2 - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ q := by rw [hq]; exact_mod_cast hp
    nlinarith
  apply mul_left_cancel₀ hq1
  rw [sigq]
  push_cast
  rw [← hq, mul_add, hE, hV]
  rw [hS, ← pow_mul]
  ring_nf

/-! ### The local factor against the golden ideal count -/

theorem root_form {p : ℕ} {r : ZMod p} (hr : r ^ 2 = r + 1) : r * r = (1 : ℤ) • 1 + (1 : ℤ) • r := by
  rw [one_smul, one_smul, ← sq, hr, add_comm]

/-- **The local factor is the golden ideal count, convolved with the unitary squares.** -/
theorem locFac_eq (p i : ℕ) (hp : p.Prime) :
    locFac p i = ∑ j ∈ Finset.range (i + 1), p ^ j * RH.GoldenResidue.c (p ^ j) * uf p (i - j) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [conv_split]
  by_cases h5 : p = 5
  · subst h5
    rw [locFac, if_pos rfl]
    simp only [RH.GoldenResidue.c_ram]
    exact ram_local i
  by_cases hs : p % 5 = 1 ∨ p % 5 = 4
  · rw [locFac, if_neg h5, if_pos hs]
    obtain ⟨r, hr⟩ := exists_root p hs
    have hr' := root_form hr
    have hneq : r ≠ 1 - r := fun h => h5 (RH.GoldenResidue.five_of_double_root p r hr' h)
    simp only [RH.GoldenResidue.c_split p r hr' hneq]
    exact split_local p i hp.two_le
  · rw [locFac, if_neg h5, if_neg hs]
    have hno : ∀ r : ZMod p, r * r ≠ (1 : ℤ) • 1 + (1 : ℤ) • r := by
      by_cases h2 : p = 2
      · subst h2; exact RH.GoldenResidue.no_root_two
      · have h5' : p % 5 = 2 ∨ p % 5 = 3 := by
          have hne : p % 5 ≠ 0 := by
            intro h0
            exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
          omega
        intro r hr
        apply RH.IcosianPrimes.no_root_mod p h2 h5' r
        rw [one_smul, one_smul] at hr
        rw [sq, hr, add_comm]
    simp only [RH.GoldenResidue.c_inert p hno]
    exact inert_local p i hp.two_le

/-! ### As arithmetic functions -/

/-- The local-factor product, as an arithmetic function. -/
def normAF : ArithmeticFunction ℂ := toArithmeticFunction (fun n => (normCount n : ℂ))

/-- `n c(n)`: the coefficients of `ζ_K(s − 1)`. -/
def shiftAF : ArithmeticFunction ℂ := toArithmeticFunction (fun n => (n : ℂ) * (RH.GoldenResidue.c n : ℂ))

/-- The unitary squares, as an arithmetic function. -/
def usqAF : ArithmeticFunction ℂ := toArithmeticFunction (fun n => (unitarySq n : ℂ))

theorem toAF_ne {f : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) : toArithmeticFunction f n = f n := by
  simp [toArithmeticFunction, hn]

theorem mult_of_fprod (g : ℕ → ℕ → ℕ) :
    (toArithmeticFunction (fun n => ((n.factorization.prod g : ℕ) : ℂ))).IsMultiplicative := by
  refine ⟨by simp [toArithmeticFunction], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [toArithmeticFunction, hm]
  by_cases hn : n = 0
  · simp [toArithmeticFunction, hn]
  rw [toAF_ne (mul_ne_zero hm hn), toAF_ne hm, toAF_ne hn, fprod_mul g hm hn hmn]
  push_cast; ring

theorem normAF_mult : normAF.IsMultiplicative := mult_of_fprod locFac

theorem usqAF_mult : usqAF.IsMultiplicative := mult_of_fprod uf

theorem shiftAF_mult : shiftAF.IsMultiplicative := by
  refine ⟨by simp [shiftAF, toArithmeticFunction, RH.GoldenResidue.c_one], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [shiftAF, toArithmeticFunction, hm]
  by_cases hn : n = 0
  · simp [shiftAF, toArithmeticFunction, hn]
  simp only [shiftAF]
  rw [toAF_ne (mul_ne_zero hm hn), toAF_ne hm, toAF_ne hn,
    RH.GoldenResidue.c_mul (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hmn]
  push_cast; ring

theorem normCount_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : normCount (p ^ k) = locFac p k :=
  fprod_prime_pow locFac hp k (locFac_zero p)

theorem unitarySq_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : unitarySq (p ^ k) = uf p k :=
  fprod_prime_pow uf hp k (by simp [uf])

theorem conv_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (f * g) (p ^ i) = ∑ j ∈ Finset.range (i + 1), f (p ^ j) * g (p ^ (i - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.divisors_prime_pow hp,
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by omega) hp.pos]

/-- **`∏ f(p, e) = (n c(n)) ⋆ σ*₂`**: the count of icosians of norm `n` is a convolution of the golden ideal count. -/
theorem normCount_eq_conv : normAF = shiftAF * usqAF := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ normAF_mult _
    (shiftAF_mult.mul usqAF_mult)).mpr ?_
  intro p i hp
  rw [conv_prime_pow _ _ hp]
  simp only [normAF, shiftAF, usqAF]
  rw [toAF_ne (pow_ne_zero _ hp.ne_zero), normCount_prime_pow hp, locFac_eq p i hp]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  rw [toAF_ne (pow_ne_zero _ hp.ne_zero), toAF_ne (pow_ne_zero _ hp.ne_zero), unitarySq_prime_pow hp]
  push_cast; ring

/-- **The icosians of norm `n` from the golden ideal count**: `#T(n) = 120 Σ_{d ∣ n} d c(d) σ*₂(n/d)`. -/
theorem count_nat_dedekind (n : ℕ) (hn : n ≠ 0) :
    (Tn ((n : ℤ), 0)).card = 120 * ∑ d ∈ n.divisors, d * RH.GoldenResidue.c d * unitarySq (n / d) := by
  rw [count_nat n hn]
  congr 1
  have h := congrArg (fun F : ArithmeticFunction ℂ => F n) normCount_eq_conv
  simp only [normAF, toAF_ne hn, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => shiftAF a * usqAF b)] at h
  apply Nat.cast_injective (R := ℂ)
  rw [h]
  push_cast
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hq0 : n / d ≠ 0 := by
    have := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0)
    omega
  simp only [shiftAF, usqAF, toAF_ne hd0, toAF_ne hq0]

/-! ### The Dirichlet series -/

theorem term_shift (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (n : ℂ) * f n) s n = LSeries.term f (s - 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', Complex.cpow_sub _ _ hn', Complex.cpow_one]
  field_simp

theorem LSeries_shift (f : ℕ → ℂ) (s : ℂ) : LSeries (fun n => (n : ℂ) * f n) s = LSeries f (s - 1) := by
  simp only [LSeries, term_shift]

theorem LSeriesSummable_shift {f : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable f (s - 1)) :
    LSeriesSummable (fun n => (n : ℂ) * f n) s := by
  unfold LSeriesSummable
  have e : LSeries.term (fun n => (n : ℂ) * f n) s = LSeries.term f (s - 1) := funext (term_shift f s)
  rw [e]
  exact h

theorem c_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => (RH.GoldenResidue.c n : ℂ)) s := by
  have h := (LSeriesSummable_one_iff.mpr hs).convolution (DirichletCharacter.LSeriesSummable_of_one_lt_re RH.Golden.chi5 hs)
  apply (LSeriesSummable_congr s _).1 h
  intro n hn
  show ⇑(toArithmeticFunction (fun _ : ℕ => (1 : ℂ)) * toArithmeticFunction (fun n : ℕ => RH.Golden.chi5 n)) n = _
  rw [← RH.GoldenResidue.cAF_eq, toAF_ne hn]

theorem unitarySq_le (n : ℕ) (hn : n ≠ 0) : unitarySq n ≤ n ^ 3 := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold unitarySq Finsupp.prod
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  have he : n.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hp
  simp only [uf, if_neg he]
  set e := n.factorization p
  have h2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hpp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hpp.pos (Nat.pos_of_ne_zero he)
  have h1 : 1 ≤ p ^ (2 * e) := Nat.one_le_pow _ _ hpp.pos
  rw [← pow_mul, show e * 3 = 2 * e + e by ring, pow_add]
  nlinarith

theorem usq_summable {s : ℂ} (hs : 4 < s.re) : LSeriesSummable (fun n => (unitarySq n : ℂ)) s := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := 4) hs
  refine ⟨1, fun n hn => ?_⟩
  rw [Complex.norm_natCast, one_mul, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast unitarySq_le n hn

/-- **`Σ ∏ f(p, e) n^{−s} = ζ_K(s − 1) Σ σ*₂(n) n^{−s}`**, for `Re s > 4`, with `ζ_K` the golden Dedekind zeta. -/
theorem lseries_normCount (s : ℂ) (hs : 4 < s.re) :
    LSeries (fun n => (normCount n : ℂ)) s =
      NumberField.dedekindZeta RH.GoldenResidue.K (s - 1) * LSeries (fun n => (unitarySq n : ℂ)) s := by
  have hs1 : 1 < (s - 1).re := by simp; linarith
  have hB : LSeriesSummable (fun n => (n : ℂ) * (RH.GoldenResidue.c n : ℂ)) s := LSeriesSummable_shift (c_summable hs1)
  have e1 : LSeries (fun n => (normCount n : ℂ)) s =
      LSeries ((fun n => (n : ℂ) * (RH.GoldenResidue.c n : ℂ)) ⍟ (fun n => (unitarySq n : ℂ))) s := by
    apply LSeries_congr
    intro n hn
    show _ = ⇑(toArithmeticFunction (fun n => (n : ℂ) * (RH.GoldenResidue.c n : ℂ)) *
      toArithmeticFunction (fun n => (unitarySq n : ℂ))) n
    rw [show toArithmeticFunction (fun n => (n : ℂ) * (RH.GoldenResidue.c n : ℂ)) *
      toArithmeticFunction (fun n => (unitarySq n : ℂ)) = shiftAF * usqAF from rfl, ← normCount_eq_conv]
    simp only [normAF, toAF_ne hn]
  rw [e1, LSeries_convolution' hB (usq_summable hs), LSeries_shift]
  rfl

/-- **The Dirichlet series of the icosian counts**: `Σ_n #T(n) n^{−s} = 120 ζ_K(s − 1) Σ_n σ*₂(n) n^{−s}` for `Re s > 4`. -/
theorem lseries_icosians (s : ℂ) (hs : 4 < s.re) :
    LSeries (fun n => ((Tn ((n : ℤ), 0)).card : ℂ)) s =
      120 * (NumberField.dedekindZeta RH.GoldenResidue.K (s - 1) * LSeries (fun n => (unitarySq n : ℂ)) s) := by
  have e : LSeries (fun n => ((Tn ((n : ℤ), 0)).card : ℂ)) s = LSeries ((120 : ℂ) • fun n => (normCount n : ℂ)) s := by
    apply LSeries_congr
    intro n hn
    rw [count_nat n hn]
    simp
  rw [e, LSeries_smul, lseries_normCount s hs]

/-- **The same with `ζ_K = ζ · L(χ₅)`**: `Σ_n #T(n) n^{−s} = 120 ζ(s − 1) L(s − 1, χ₅) Σ_n σ*₂(n) n^{−s}`. -/
theorem lseries_icosians_zeta (s : ℂ) (hs : 4 < s.re) :
    LSeries (fun n => ((Tn ((n : ℤ), 0)).card : ℂ)) s =
      120 * (riemannZeta (s - 1) * DirichletCharacter.LFunction RH.Golden.chi5 (s - 1) *
        LSeries (fun n => (unitarySq n : ℂ)) s) := by
  rw [lseries_icosians s hs, RH.GoldenResidue.dedekindZeta_eq (s - 1) (by simp; linarith)]

end RH.GoldenLadder

end
