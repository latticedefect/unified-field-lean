import Vendor.Whole.Dec30.GoldenLadder.DedekindWire

/-!
# The unitary squares: `Σ σ*₂(n) n^{−s} = ζ(s) ζ(s − 2)/ζ(2s − 2)`

**What the tree had**, used here by name: `unitarySq`, `usqAF`, `conv_split`, `inert_local`, `mult_of_fprod`, `conv_prime_pow`,
`LSeries_shift`, `lseries_normCount` (`DedekindWire.lean`); Mathlib's divisor function `σ`, `zeta_mul_pow_eq_sigma`,
`sigma_apply_prime_pow`, `isMultiplicative_sigma`, `LSeries_zeta_eq_riemannZeta`, `LSeries_one_eq_riemannZeta`,
`riemannZeta_ne_zero_of_one_lt_re`.

* `sqN n`: `n` on the squares, `0` elsewhere (as `∏_{p^e ∥ n} [e even] p^e`), the coefficients of `ζ(2s − 2)`
  (`lseries_sqN`, by reindexing the series over the squares).
* **`q_usq_eq`**: `sqN ⋆ σ*₂ = σ₂` as arithmetic functions; at a prime power this is the inert identity of `inert_local`.
* `usq_le_sigma`, `usq_summable3`: `σ*₂ ≤ σ₂`, so the series converges for `Re s > 3`.
* **`lseries_unitarySq`**: `Σ σ*₂(n) n^{−s} = ζ(s) ζ(s − 2)/ζ(2s − 2)` for `Re s > 3`.
* **`lseries_icosians_euler`**: `Σ #T(n) n^{−s} = 120 ζ(s) ζ(s − 2) ζ_K(s − 1)/ζ(2s − 2)`, and **`lseries_icosians_euler_zeta`**:
  `120 ζ(s) ζ(s − 2) ζ(s − 1) L(s − 1, χ₅)/ζ(2s − 2)`, for `Re s > 3`.

**What it teaches.** Dividing by `ζ(2s − 2)` removes, from the full divisor sum `σ₂ = ζ ⋆ id²`, the divisors that share a prime
with their cofactor; what is left is the unitary part. With join 468 the icosian counts at the rational norms have a Dirichlet
series that is a ratio of `ζ` and `L(χ₅)` at shifted arguments: `120 ζ(s) ζ(s − 1) ζ(s − 2) L(s − 1, χ₅)/ζ(2s − 2)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open scoped LSeries.notation ArithmeticFunction.sigma ArithmeticFunction.zeta

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ### The squares -/

/-- `p^e` when `e` is even, `0` when odd. -/
def sqf (p e : ℕ) : ℕ := if Even e then p ^ e else 0

/-- `n` on the squares, `0` elsewhere: the coefficients of `ζ(2s − 2)`. -/
def sqN (n : ℕ) : ℕ := n.factorization.prod sqf

/-- `sqN` as an arithmetic function. -/
def qAF : ArithmeticFunction ℂ := toArithmeticFunction (fun n => (sqN n : ℂ))

theorem qAF_mult : qAF.IsMultiplicative := mult_of_fprod sqf

theorem sqN_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : sqN (p ^ k) = sqf p k :=
  fprod_prime_pow sqf hp k (by simp [sqf])

theorem sqf_two_mul (p e : ℕ) : sqf p (2 * e) = p ^ (2 * e) := by
  unfold sqf; rw [if_pos (even_two_mul e)]

theorem sqN_sq {m : ℕ} (hm : m ≠ 0) : sqN (m ^ 2) = m ^ 2 := by
  unfold sqN
  rw [Nat.factorization_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  unfold Finsupp.prod
  rw [Finsupp.support_smul_eq (by norm_num : (2 : ℕ) ≠ 0), ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  rw [Finsupp.smul_apply, smul_eq_mul, sqf_two_mul]
  ring

theorem exists_sq_of_sqN_ne {n : ℕ} (hn : n ≠ 0) (h : sqN n ≠ 0) : ∃ m, m ^ 2 = n := by
  have hev : ∀ p ∈ n.factorization.support, Even (n.factorization p) := by
    intro p hp
    by_contra hne
    apply h
    unfold sqN Finsupp.prod
    exact Finset.prod_eq_zero hp (by simp [sqf, hne])
  refine ⟨n.factorization.prod (fun p e => p ^ (e / 2)), ?_⟩
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold Finsupp.prod
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨t, ht⟩ := hev p hp
  rw [ht, ← pow_mul]
  congr 1
  omega

/-! ### The convolution identity -/

theorem sqf_eq (p j : ℕ) : sqf p j = p ^ j * (if Even j then 1 else 0) := by
  unfold sqf; split_ifs <;> simp

/-- **`sqN ⋆ σ*₂ = σ₂`.** -/
theorem q_usq_eq : qAF * usqAF = ((σ 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (qAF_mult.mul usqAF_mult) _
    (ArithmeticFunction.isMultiplicative_sigma.natCast)).mpr ?_
  intro p i hp
  rw [conv_prime_pow _ _ hp, ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_apply_prime_pow hp]
  have key := inert_local p i hp.two_le
  rw [← conv_split] at key
  unfold sigq at key
  have e : ∀ j ∈ Finset.range (i + 1), qAF (p ^ j) * usqAF (p ^ (i - j)) =
      ((p ^ j * (if Even j then 1 else 0) * uf p (i - j) : ℕ) : ℂ) := by
    intro j _
    simp only [qAF, usqAF]
    rw [toAF_ne (pow_ne_zero _ hp.ne_zero), toAF_ne (pow_ne_zero _ hp.ne_zero), sqN_prime_pow hp,
      unitarySq_prime_pow hp, sqf_eq]
    push_cast; ring
  rw [Finset.sum_congr rfl e, ← Nat.cast_sum, ← key]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, mul_comm]

/-! ### The L-series of the squares, of `σ₂`, and of the unitary squares -/

theorem sq_injective : Function.Injective (fun m : ℕ => m ^ 2) := Nat.pow_left_injective (by norm_num)

theorem term_sq (s : ℂ) (m : ℕ) :
    LSeries.term (fun n => (sqN n : ℂ)) s (m ^ 2) = LSeries.term 1 (2 * s - 2) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [LSeries.term_of_ne_zero (pow_ne_zero 2 hm.ne'), LSeries.term_of_ne_zero hm.ne', sqN_sq hm.ne', Pi.one_apply]
  push_cast
  rw [show ((m : ℂ) ^ 2) ^ s = (m : ℂ) ^ ((2 : ℕ) * s) from (Complex.natCast_cpow_natCast_mul m 2 s).symm,
    Complex.cpow_sub _ _ hm', show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  push_cast
  field_simp

theorem term_sq_support (s : ℂ) :
    Function.support (LSeries.term (fun n => (sqN n : ℂ)) s) ⊆ Set.range (fun m : ℕ => m ^ 2) := by
  intro n hn
  rw [Function.mem_support] at hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd (LSeries.term_zero _ _) hn
  rw [LSeries.term_of_ne_zero hpos.ne'] at hn
  have h : sqN n ≠ 0 := by
    intro h0; apply hn; rw [h0]; simp
  exact exists_sq_of_sqN_ne hpos.ne' h

theorem summable_sqN {s : ℂ} (hs : 3 / 2 < s.re) : LSeriesSummable (fun n => (sqN n : ℂ)) s := by
  unfold LSeriesSummable
  rw [← sq_injective.summable_iff (fun x hx => Function.notMem_support.1 (fun h => hx (term_sq_support s h)))]
  have e : (LSeries.term (fun n => (sqN n : ℂ)) s ∘ fun m : ℕ => m ^ 2) = LSeries.term 1 (2 * s - 2) :=
    funext (term_sq s)
  rw [e]
  exact LSeriesSummable_one_iff.mpr (by simp; linarith)

/-- **`Σ sqN(n) n^{−s} = ζ(2s − 2)`.** -/
theorem lseries_sqN {s : ℂ} (hs : 3 / 2 < s.re) : LSeries (fun n => (sqN n : ℂ)) s = riemannZeta (2 * s - 2) := by
  unfold LSeries
  rw [← sq_injective.tsum_eq (term_sq_support s)]
  simp only [term_sq]
  exact LSeries_one_eq_riemannZeta (by simp; linarith)

theorem pow2_eq (n : ℕ) (hn : n ≠ 0) :
    ((ArithmeticFunction.pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n =
      (n : ℂ) * ((n : ℂ) * (1 : ℕ → ℂ) n) := by
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply, if_neg (by omega), Pi.one_apply]
  push_cast; ring

theorem summable_pow2 {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable ↗((ArithmeticFunction.pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s := by
  apply (LSeriesSummable_congr s (fun {n} hn => (pow2_eq n hn).symm)).1
  apply LSeriesSummable_shift
  apply LSeriesSummable_shift (f := 1)
  exact LSeriesSummable_one_iff.mpr (by simp; linarith)

theorem zetaC_eq : ↗((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) = fun n => ((ζ n : ℕ) : ℂ) := by
  funext n; rw [ArithmeticFunction.natCoe_apply]

/-- **`Σ σ₂(n) n^{−s} = ζ(s) ζ(s − 2)`.** -/
theorem lseries_sigma2 {s : ℂ} (hs : 3 < s.re) :
    LSeries ↗((σ 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s = riemannZeta s * riemannZeta (s - 2) := by
  have hz : LSeriesSummable ↗((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s := by
    rw [zetaC_eq]; exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by linarith)
  rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.natCoe_mul,
    ArithmeticFunction.LSeries_mul' hz (summable_pow2 hs), zetaC_eq, ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by linarith)]
  congr 1
  rw [LSeries_congr (fun {n} hn => pow2_eq n hn), LSeries_shift, LSeries_shift (f := 1),
    LSeries_one_eq_riemannZeta (by simp; linarith), show s - 1 - 1 = s - 2 by ring]

theorem summable_sigma2 {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable ↗((σ 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s := by
  have hz : LSeriesSummable ↗((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s := by
    rw [zetaC_eq]; exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by linarith)
  rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.natCoe_mul]
  exact ArithmeticFunction.LSeriesSummable_mul hz (summable_pow2 hs)

theorem usq_le_sigma (n : ℕ) (hn : n ≠ 0) : unitarySq n ≤ σ 2 n := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (σ 2) ArithmeticFunction.isMultiplicative_sigma hn]
  unfold unitarySq Finsupp.prod
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  have he : n.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hp
  set k := n.factorization p
  show uf p k ≤ σ 2 (p ^ k)
  rw [ArithmeticFunction.sigma_apply_prime_pow hpp]
  simp only [uf, if_neg he]
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega
  calc 1 + p ^ (2 * k) = ∑ j ∈ ({0, k} : Finset ℕ), p ^ (j * 2) := by
        rw [Finset.sum_pair (Ne.symm he)]; ring_nf
    _ ≤ ∑ j ∈ Finset.range (k + 1), p ^ (j * 2) := Finset.sum_le_sum_of_subset hsub

theorem usq_summable3 {s : ℂ} (hs : 3 < s.re) : LSeriesSummable (fun n => (unitarySq n : ℂ)) s := by
  have h := summable_sigma2 hs
  unfold LSeriesSummable at h ⊢
  refine Summable.of_norm_bounded h.norm (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  apply LSeries.norm_term_le
  rw [ArithmeticFunction.natCoe_apply, Complex.norm_natCast, Complex.norm_natCast]
  exact_mod_cast usq_le_sigma n hpos.ne'

/-- **`Σ σ*₂(n) n^{−s} = ζ(s) ζ(s − 2)/ζ(2s − 2)`** for `Re s > 3`. -/
theorem lseries_unitarySq {s : ℂ} (hs : 3 < s.re) :
    LSeries (fun n => (unitarySq n : ℂ)) s = riemannZeta s * riemannZeta (s - 2) / riemannZeta (2 * s - 2) := by
  have hq : LSeriesSummable ↗qAF s :=
    (LSeriesSummable_congr s (fun {n} hn => (toAF_ne hn).symm)).1 (summable_sqN (by linarith))
  have hu : LSeriesSummable ↗usqAF s :=
    (LSeriesSummable_congr s (fun {n} hn => (toAF_ne hn).symm)).1 (usq_summable3 hs)
  have h := ArithmeticFunction.LSeries_mul' hq hu
  have e1 : LSeries ↗qAF s = LSeries (fun n => (sqN n : ℂ)) s :=
    LSeries_congr (fun {n} hn => by simp only [qAF]; exact toAF_ne hn) s
  have e2 : LSeries ↗usqAF s = LSeries (fun n => (unitarySq n : ℂ)) s :=
    LSeries_congr (fun {n} hn => by simp only [usqAF]; exact toAF_ne hn) s
  rw [q_usq_eq, lseries_sigma2 hs, e1, e2, lseries_sqN (by linarith)] at h
  have hz : riemannZeta (2 * s - 2) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  rw [eq_div_iff hz, h]; ring

/-! ### The icosian series as a ratio of zeta functions -/

theorem lseries_normCount3 (s : ℂ) (hs : 3 < s.re) :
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
  rw [e1, LSeries_convolution' hB (usq_summable3 hs), LSeries_shift]
  rfl

/-- **The icosian series**: `Σ #T(n) n^{−s} = 120 ζ(s) ζ(s − 2) ζ_K(s − 1)/ζ(2s − 2)` for `Re s > 3`. -/
theorem lseries_icosians_euler (s : ℂ) (hs : 3 < s.re) :
    LSeries (fun n => ((Tn ((n : ℤ), 0)).card : ℂ)) s =
      120 * (riemannZeta s * riemannZeta (s - 2) * NumberField.dedekindZeta RH.GoldenResidue.K (s - 1) /
        riemannZeta (2 * s - 2)) := by
  have e : LSeries (fun n => ((Tn ((n : ℤ), 0)).card : ℂ)) s = LSeries ((120 : ℂ) • fun n => (normCount n : ℂ)) s := by
    apply LSeries_congr
    intro n hn
    rw [count_nat n hn]
    simp
  rw [e, LSeries_smul, lseries_normCount3 s hs, lseries_unitarySq hs]
  ring

/-- **The same with `ζ_K = ζ · L(χ₅)`**: `120 ζ(s) ζ(s − 1) ζ(s − 2) L(s − 1, χ₅)/ζ(2s − 2)`. -/
theorem lseries_icosians_euler_zeta (s : ℂ) (hs : 3 < s.re) :
    LSeries (fun n => ((Tn ((n : ℤ), 0)).card : ℂ)) s =
      120 * (riemannZeta s * riemannZeta (s - 1) * riemannZeta (s - 2) *
        DirichletCharacter.LFunction RH.Golden.chi5 (s - 1) / riemannZeta (2 * s - 2)) := by
  rw [lseries_icosians_euler s hs, RH.GoldenResidue.dedekindZeta_eq (s - 1) (by simp; linarith)]
  ring

end RH.GoldenLadder

end
