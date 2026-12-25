import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussInterface
import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisFourierExpansion

/-!
# The part of the Eisenstein coefficient prime to `2n`, as a quadratic `L`-value

Proves `CoprimeSeries` (piece 6 of `GaussInterface.lean`): from the twisted multiplicativity of the normalised Gauss sums
`g(n, m)` (`GaussTwist`) and their values at odd prime powers (`OddValues`), for every integer `n ≠ 0` and `Re u > 1`,

`ζ(4u) ∑_{(m, 2n) = 1} g(n, m) m^{−1/2−2u} = ∏_{p ∣ 2n} (1 − p^{−4u})⁻¹ · L(2u, χ_n)`,

with `χ_n` of modulus exactly `4|n|`, `χ_n(m) = J(n | m)` for `m` odd and `0` for `m` even. The two hypotheses are part of
the statement of `CoprimeSeries`; nothing else is assumed.

**Used by name.** `oddG`, `GaussTwist`, `OddValues`, `CoprimeValues`, `CoprimeSeries`
(`Vendor/Whole/Dec25/SymSqEntire/Shimura/GaussInterface.lean`); `one_sub_pcpow_ne_zero`
(`Vendor/Whole/Dec25/SymSqEntire/Shimura/EisArith.lean`); `norm_e`
(`Vendor/Whole/Dec25/SymSqEntire/Shimura/EisFourierExpansion.lean`); Mathlib's `jacobiSym.mod_right`
(the symbol is periodic in its lower entry, which is quadratic reciprocity), `EulerProduct.eulerProduct_hasProd`,
`riemannZeta_eulerProduct_hasProd`, `DirichletCharacter.LSeries_eulerProduct_hasProd`.
The tree's `RH.CongruentNumber.jacobiChar D` (`Vendor/Whole/Dec25/CongruentNumbers/Character.lean`) is the symbol in its
*upper* entry, `(· / D)` mod `D` for odd `D`; the character here is the symbol in its *lower* entry, `(n / ·)` mod `4|n|`,
for every `n ≠ 0` of either sign.

**New.** The character `lowerChar n`, its values `lowerChar_natCast`, the local factors of the series, and
`coprimeSeries`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex Finset

namespace CoprimeSeriesAux

/-! ## The character `m ↦ J(n | m)` of modulus `4|n|` -/

section Char

variable {n : ℤ} {q : ℕ}

lemma odd_mod_iff (hq : q + 1 = 4 * n.natAbs) (m : ℕ) : Odd (m % (q + 1)) ↔ Odd m := by
  have h2 : 2 ∣ q + 1 := by omega
  rw [Nat.odd_iff, Nat.odd_iff, Nat.mod_mod_of_dvd _ h2]

/-- The value of the character at a natural number. -/
def symb (n : ℤ) (m : ℕ) : ℂ := if Odd m then (jacobiSym n m : ℂ) else 0

lemma symb_mod (hq : q + 1 = 4 * n.natAbs) (m : ℕ) : symb n (m % (q + 1)) = symb n m := by
  unfold symb
  by_cases hm : Odd m
  · rw [if_pos hm, if_pos ((odd_mod_iff hq m).2 hm), jacobiSym.mod_right n hm, hq]
  · rw [if_neg hm, if_neg (fun h => hm ((odd_mod_iff hq m).1 h))]

lemma symb_mul (m k : ℕ) : symb n (m * k) = symb n m * symb n k := by
  unfold symb
  by_cases hm : Odd m
  · by_cases hk : Odd k
    · rw [if_pos hm, if_pos hk, if_pos (hm.mul hk),
        jacobiSym.mul_right' n hm.pos.ne' hk.pos.ne']
      push_cast
      rfl
    · rw [if_neg hk, if_neg (fun h => hk (Nat.odd_mul.1 h).2), mul_zero]
  · rw [if_neg hm, if_neg (fun h => hm (Nat.odd_mul.1 h).1), zero_mul]

/-- `m ↦ J(n | m)` on odd `m`, `0` on even `m`, as a Dirichlet character of modulus `4|n| = q + 1`. -/
def lowerChar (n : ℤ) (q : ℕ) (hq : q + 1 = 4 * n.natAbs) : DirichletCharacter ℂ (q + 1) where
  toFun x := symb n x.val
  map_one' := by
    have h1 : (1 : ZMod (q + 1)).val = 1 % (q + 1) := by
      simpa using ZMod.val_natCast (q + 1) 1
    rw [h1, symb_mod hq]
    simp [symb]
  map_mul' x y := by
    rw [ZMod.val_mul, symb_mod hq, symb_mul]
  map_nonunit' x hx := by
    change symb n x.val = 0
    unfold symb
    split_ifs with ho
    · have hc : ¬ Nat.Coprime x.val (q + 1) := fun h => hx (by
        have := (ZMod.isUnit_iff_coprime x.val (q + 1)).2 h
        rwa [ZMod.natCast_zmod_val] at this)
      have h4 : Nat.Coprime x.val 4 := by
        have : Nat.Coprime x.val (2 ^ 2) := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 ho)
        simpa using this
      have hc' : ¬ Nat.Coprime x.val n.natAbs := fun h => hc (by
        have h5 := h4.mul_right h
        generalize x.val = v at h5 ⊢
        rwa [hq])
      have : jacobiSym n x.val = 0 := by
        rw [jacobiSym.eq_zero_iff]
        refine ⟨ho.pos.ne', fun h => hc' ?_⟩
        rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at h
        exact Nat.Coprime.symm h
      rw [this, Int.cast_zero]
    · rfl

lemma lowerChar_natCast (hq : q + 1 = 4 * n.natAbs) (m : ℕ) :
    lowerChar n q hq (m : ZMod (q + 1)) = symb n m := by
  change symb n (m : ZMod (q + 1)).val = _
  rw [ZMod.val_natCast, symb_mod hq]

end Char

/-! ## The summand -/

lemma norm_epsD_inv (d : ℤ) : ‖(epsD d)⁻¹‖ = 1 := by
  unfold epsD
  split_ifs <;> simp

lemma norm_oddG_le (n : ℤ) (m : ℕ) : ‖oddG n m‖ ≤ m := by
  unfold oddG
  rw [norm_mul, norm_epsD_inv, one_mul]
  refine (norm_sum_le_of_le _ (fun y _ => ?_ : ∀ y ∈ _, _ ≤ (1 : ℝ))).trans (by simp)
  rw [norm_mul, RH.GravityLaw.SymSqEntireProof.Shimura.EisF.norm_e, mul_one]
  rcases jacobiSym.trichotomy (y : ℤ) m with h | h | h <;> rw [h] <;> simp

lemma oddG_one (n : ℤ) : oddG n 1 = 1 := by
  simp [oddG, epsD]

/-- The summand of the coprime series. -/
def term (n : ℤ) (u : ℂ) (m : ℕ) : ℂ :=
  if Nat.Coprime m (2 * n).natAbs then oddG n m * (m : ℂ) ^ (-(1 / 2 + 2 * u)) else 0

lemma natAbs_two_mul (n : ℤ) : (2 * n).natAbs = 2 * n.natAbs := by
  rw [Int.natAbs_mul]; rfl

lemma odd_of_coprime_two_mul {n : ℤ} {m : ℕ} (h : Nat.Coprime m (2 * n).natAbs) : Odd m := by
  rw [natAbs_two_mul] at h
  exact Nat.coprime_two_right.1 (Nat.Coprime.coprime_mul_right_right h)

lemma term_zero (n : ℤ) (u : ℂ) : term n u 0 = 0 := by
  unfold term
  rw [if_neg]
  intro h
  exact absurd (odd_of_coprime_two_mul h) (by decide)

lemma term_one (n : ℤ) (u : ℂ) : term n u 1 = 1 := by
  simp [term, oddG_one]

lemma term_mul (h : GaussTwist) (n : ℤ) (u : ℂ) {m k : ℕ} (hmk : Nat.Coprime m k) :
    term n u (m * k) = term n u m * term n u k := by
  unfold term
  by_cases hm : Nat.Coprime m (2 * n).natAbs
  · by_cases hk : Nat.Coprime k (2 * n).natAbs
    · rw [if_pos hm, if_pos hk, if_pos (hm.mul_left hk),
        h.2 n m k (odd_of_coprime_two_mul hm) (odd_of_coprime_two_mul hk) hmk, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow]
      ring
    · rw [if_neg hk, if_neg (fun h' => hk (Nat.Coprime.coprime_mul_left h')), mul_zero]
  · rw [if_neg hm, if_neg (fun h' => hm (Nat.Coprime.coprime_mul_right h')), zero_mul]

lemma summable_term (n : ℤ) {u : ℂ} (hu : 1 < u.re) : Summable (fun m => ‖term n u m‖) := by
  have hs : Summable (fun m : ℕ => (m : ℝ) ^ (1 / 2 - 2 * u.re)) :=
    Real.summable_nat_rpow.2 (by linarith)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [term_zero, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  unfold term
  split_ifs
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos hm]
    have hre : (-(1 / 2 + 2 * u)).re = -(1 / 2 + 2 * u.re) := by simp
    rw [hre]
    calc ‖oddG n m‖ * (m : ℝ) ^ (-(1 / 2 + 2 * u.re))
        ≤ (m : ℝ) * (m : ℝ) ^ (-(1 / 2 + 2 * u.re)) :=
          mul_le_mul_of_nonneg_right (norm_oddG_le n m) (Real.rpow_nonneg hmR.le _)
      _ = (m : ℝ) ^ (1 / 2 - 2 * u.re) := by
          nth_rw 1 [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hmR]
          congr 1
          ring
  · rw [norm_zero]
    exact Real.rpow_nonneg hmR.le _

/-! ## The local factors -/

lemma factor_of_dvd {n : ℤ} (u : ℂ) {p : ℕ} (hp : p.Prime) (h : p ∣ (2 * n).natAbs) :
    ∑' e, term n u (p ^ e) = 1 := by
  rw [tsum_eq_single 0, pow_zero, term_one]
  intro e he
  unfold term
  rw [if_neg]
  intro hc
  exact (hp.coprime_iff_not_dvd.1 ((Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero he) _ _).1 hc)) h

lemma sqrt_mul_cpow {p : ℕ} (hp : 0 < p) (u : ℂ) :
    ((Real.sqrt p : ℝ) : ℂ) * (p : ℂ) ^ (-(1 / 2 + 2 * u)) = (p : ℂ) ^ (-(2 * u)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
    ← Complex.cpow_add _ _ hp0]
  congr 1
  push_cast
  ring

lemma factor_of_not_dvd (h : OddValues) {n : ℤ} (u : ℂ) {p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ (2 * n).natAbs) :
    ∑' e, term n u (p ^ e) = 1 + symb n p * (p : ℂ) ^ (-(2 * u)) := by
  have hcop : Nat.Coprime p (2 * n).natAbs := hp.coprime_iff_not_dvd.2 hpn
  have hodd : Odd p := odd_of_coprime_two_mul hcop
  have hp2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  have hpn' : ¬ (p : ℤ) ∣ n := fun hd => hpn (by
    rw [natAbs_two_mul]
    exact Dvd.dvd.mul_left (Int.natCast_dvd.1 hd) 2)
  have hpow : ∀ k : ℕ, ¬ (p : ℤ) ^ (k + 1) ∣ n := fun k hd =>
    hpn' ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans hd)
  have hzero : ∀ e ∉ Finset.range 2, term n u (p ^ e) = 0 := by
    intro e he
    have he2 : 2 ≤ e := by
      rw [Finset.mem_range] at he
      omega
    have hG : oddG n (p ^ e) = 0 := by
      rcases Nat.even_or_odd' e with ⟨i, hi | hi⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have := (h p hp hp2 n j).2
        rw [if_neg (hpow (2 * j + 1)), if_neg (hpow (2 * j))] at this
        rw [hi]
        exact this
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have := (h p hp hp2 n (j + 1)).1
        rw [if_neg (show ¬ (p : ℤ) ^ (2 * (j + 1)) ∣ n from hpow (2 * j + 1))] at this
        rw [hi]
        exact this
    unfold term
    rw [hG, zero_mul, ite_self]
  rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, term_one, pow_one]
  congr 1
  have h1 := (h p hp hp2 n 0).1
  simp only [mul_zero, zero_add, pow_one, pow_zero, one_dvd, if_true, Int.ediv_one, mul_one] at h1
  unfold term symb
  rw [if_pos hcop, if_pos hodd, h1, mul_assoc, sqrt_mul_cpow hp.pos]

lemma symb_eq_zero {n : ℤ} {p : ℕ} (hp : p.Prime) (h : p ∣ (2 * n).natAbs) : symb n p = 0 := by
  unfold symb
  split_ifs with ho
  · have hpn : p ∣ n.natAbs := by
      rw [natAbs_two_mul] at h
      exact (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 ho)).1 h
    have : jacobiSym n p = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hp.ne_zero, fun hg => ?_⟩
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at hg
      exact (hp.coprime_iff_not_dvd.1 (Nat.Coprime.symm hg)) hpn
    rw [this, Int.cast_zero]
  · rfl

lemma symb_sq {n : ℤ} {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ (2 * n).natAbs) : symb n p ^ 2 = 1 := by
  have hcop : Nat.Coprime p (2 * n).natAbs := hp.coprime_iff_not_dvd.2 h
  unfold symb
  rw [if_pos (odd_of_coprime_two_mul hcop)]
  rw [natAbs_two_mul] at hcop
  have hg : n.gcd p = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact (Nat.Coprime.coprime_mul_left_right hcop).symm
  exact_mod_cast jacobiSym.sq_one hg

/-- The finite Euler product at the primes dividing `N`, as a product over all primes. -/
lemma hasProd_finite (N : ℕ) (g : ℕ → ℂ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ) ∈ N.primeFactors then g p else 1) (∏ p ∈ N.primeFactors, g p) := by
  have h1 : HasProd (fun p : ℕ => if p ∈ N.primeFactors then g p else 1)
      (∏ p ∈ N.primeFactors, if p ∈ N.primeFactors then g p else 1) :=
    hasProd_prod_of_ne_finset_one fun p hp => if_neg hp
  rw [Finset.prod_congr rfl fun p hp => if_pos hp] at h1
  have hs : Function.mulSupport (fun p : ℕ => if p ∈ N.primeFactors then g p else 1) ⊆ {p | p.Prime} := by
    intro p hp
    by_contra hnp
    exact hp (if_neg fun hm => hnp (Nat.prime_of_mem_primeFactors hm))
  exact (hasProd_subtype_iff_of_mulSupport_subset hs).2 h1

end CoprimeSeriesAux

open CoprimeSeriesAux in
/-- **Piece 6.** For `n ≠ 0` and `Re u > 1`, the part prime to `2n` of the Eisenstein coefficient times `ζ(4u)` is
`∏_{p ∣ 2n} (1 − p^{−4u})⁻¹ L(2u, χ)` with `χ(m) = J(n | m)` (`m` odd) of modulus `4|n|`, from `GaussTwist` and
`OddValues`, the two hypotheses inside `CoprimeSeries`. -/
theorem coprimeSeries : CoprimeSeries := by
  intro htw hodd n hn
  have hn0 : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have hq : (4 * n.natAbs - 1) + 1 = 4 * n.natAbs := by omega
  refine ⟨4 * n.natAbs - 1, lowerChar n _ hq, hq, fun u hu => ?_⟩
  have h4 : 1 < (4 * u).re := by simp; linarith
  have h2 : 1 < (2 * u).re := by simp; linarith
  have hN : (2 * n).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (mul_ne_zero two_ne_zero hn)
  have hZ := riemannZeta_eulerProduct_hasProd h4
  have hF : HasProd (fun p : Nat.Primes => ∑' e, term n u ((p : ℕ) ^ e)) (∑' m, term n u m) :=
    EulerProduct.eulerProduct_hasProd (term_one n u) (fun hmk => term_mul htw n u hmk)
      (summable_term n hu) (term_zero n u)
  have hL := DirichletCharacter.LSeries_eulerProduct_hasProd (lowerChar n _ hq) h2
  rw [← DirichletCharacter.LFunction_eq_LSeries _ h2] at hL
  have hP := hasProd_finite (2 * n).natAbs (fun p => (1 - (p : ℂ) ^ (-(4 * u)))⁻¹)
  refine (hZ.mul hF).unique ?_
  convert hP.mul hL using 1
  funext p
  have hp : (p : ℕ).Prime := p.2
  have hne := one_sub_pcpow_ne_zero hp.two_le (show 0 < u.re by linarith)
  rw [lowerChar_natCast]
  by_cases hd : (p : ℕ) ∣ (2 * n).natAbs
  · rw [factor_of_dvd u hp hd, symb_eq_zero hp hd, if_pos (Nat.mem_primeFactors.2 ⟨hp, hd, hN⟩)]
    simp
  · rw [factor_of_not_dvd hodd u hp hd, if_neg (fun h => hd (Nat.dvd_of_mem_primeFactors h)), one_mul]
    have hx : ((p : ℕ) : ℂ) ^ (-(4 * u)) = (symb n p * ((p : ℕ) : ℂ) ^ (-(2 * u))) ^ 2 := by
      rw [mul_pow, symb_sq hp hd, one_mul, ← Complex.cpow_nat_mul]
      congr 1
      push_cast
      ring
    rw [hx] at hne ⊢
    generalize symb n p * ((p : ℕ) : ℂ) ^ (-(2 * u)) = x at hne ⊢
    have hf : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [hf] at hne ⊢
    have ha := left_ne_zero_of_mul hne
    have hb := right_ne_zero_of_mul hne
    field_simp

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.CoprimeSeriesAux.lowerChar_natCast
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.coprimeSeries
