import Vendor.Whole.Dec25.SymSqEntire.Shimura.Interface
import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisArithLBound

/-!
# Shimura's integral, piece 6: the coefficients `ζ(4u) Z(n, u)` as quadratic `L`-values

`EisArith` (`Interface.lean`) asks for functions `Zc n`, holomorphic on `{Re u > 0, u ≠ ½}`, equal to
`ζ(4u) Z(n, u)` on `Re u > 1`, bounded on each compact by `C (1 + |n|)^B`. This module proves it from the arithmetic of
the Gauss-type sums `K(n, c) = ∑_{d mod c, (d, c) = 1} κ(c, d) e(nd/c)`, stated as two named `Prop`s:

* `EisArithZero`: `ζ(4u) Z(0, u) = (1 + i)/4 · 2^{1−4u}/(1 − 2^{−4u}) · ζ(4u − 1)` on `Re u > 1`;
* `EisArithNonzero`: for `n ≠ 0`, `ζ(4u) Z(n, u) = D_n(2u) · ∏_{p ∈ P_n} (1 − p^{−4u})⁻¹ · L(2u, χ_n)` on `Re u > 1`,
  with `χ_n` a Dirichlet character of modulus `≤ C (1 + |n|)^B`, `P_n` a set of primes dividing `2n`, and `D_n` a finite
  Dirichlet polynomial `∑_k h(k) k^{−w}` (`k ≥ 1`) with `∑ |h(k)| ≤ C (1 + |n|)^B`.

Theorem `eisArith_of_factor : EisArithZero → EisArithNonzero → EisArith`, with nothing else assumed. So `EisArith` is
**conditional** here on these two arithmetic identities; the analysis (continuation of `L(2u, χ)` to `Re u > 0` and the
bound polynomial in the conductor, the Euler factors at the primes dividing `2n`, the `n = 0` term) is proved.

## What the two identities are, and the numerical check (to stdout, this session)

Twisted multiplicativity holds in the form `K(n, 2^a m) = K(n, 2^a) ∏_{p^j ∥ m} K(n, 4p^j)/K(n, 4)` (`m` odd, `a ≥ 2`):
checked for 16 values of `n` (with `n = 0`), `2 ≤ a ≤ 6` and 13 odd `m`, no failure. With `t_p(j) = K(n,4p^j)/(K(n,4)p^{j/2})`:
at an odd `p ∤ n`, `t_p = 1, (n/p), 0, 0, …`, so the local factor is `1 + (n/p) p^{−2u} = (1 − p^{−4u})/(1 − (n/p)p^{−2u})`
and `χ_n(m) = J(n | m)` (`m` odd, `0` for `m` even), a character mod `4|n|`; at an odd `p ∣ n` with `v = v_p(n)`,
`t_p(2i) = φ(p^{2i})/p^i` for `2i ≤ v`, `t_p(v + 1) = −p^{(v−1)/2}` (`v` odd) or `(n p^{−v}/p) p^{v/2}` (`v` even), else `0`;
at `2` the series in `2^{−2u}` is finite for `n ≠ 0`. For `n = 0`, `t_p(2i) = p^i(1 − 1/p)`, `t_p(odd) = 0`, and
`K(0, 2^a) = (1 + i)/2 · 2^{a/2} 2^{(a−2)/2}` (`a` even), `0` (`a` odd), which gives `EisArithZero`. Both sides of both
identities agree at `u = 1.3` for `n = 3, −1, 12, 9, −7, 10, 0` to the truncation error (`≤ 2·10⁻⁵` relative).

The odd local factor `1 + (n/p) p^{−2u}` contains Gauss's sign of the quadratic Gauss sum: `K(n, 4p) = K(n, 4) (n/p) √p`
for every odd `p ∤ n` is, after splitting `d` mod `4p` by the Chinese remainder theorem, `g_p = ε_p √p`. Gauss's sign was
absent from the tree when this module was written (proved the same night at every odd prime: `gaussSign`, `GaussSign.lean`) (`lean_tree_search` for `Gauss'?s? sign|gaussSign|quadraticGaussSum`: only `p = 3, 5`,
`Vendor/Whole/Dec24/CyclotomicStitch/CyclotomicFE.lean` `gaussSign_three`, `gaussSign_five`, and the hypothesis `hsign`
of the cyclotomic functional equation) and from Mathlib (`gaussSum_sq` gives `g² = (−1/p) p` only). That theorem, the
CRT bookkeeping and the local sums at `p ∣ 2n` are what `EisArithZero ∧ EisArithNonzero` still need.

The Prop `EisArith` as written in the interface is consistent with all of this: no pole at `u = ¼` (for `n = 0` the factor
is `ζ(4u − 1)`, finite at `u = ¼`; `1 − 2^{−4u} ≠ 0` on `Re u > 0`), the only pole at `u = ½` (`ζ(4u − 1)` at `n = 0`,
`L(2u, χ_n)` principal when `n` is a square). `EisFourier` and `Join` need no change.

**Used by name.** `eisZ`, `EisArith` (`Vendor/Whole/Dec25/SymSqEntire/Shimura/Interface.lean`);
`exists_LFunction_bound` (`Vendor/Whole/Dec25/SymSqEntire/Shimura/EisArithLBound.lean`); Mathlib's
`DirichletCharacter.differentiableAt_LFunction`, `differentiableAt_riemannZeta`, `Finset.prod_primes_dvd`.
**New**: the reduction `eisArith_of_factor`, the Euler-factor bound `‖(1 − p^{−4u})⁻¹‖ ≤ p^β` and its product over the
primes dividing `2n`, and the statement of the two identities.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex Finset

/-- The Dirichlet polynomial `∑_{k ∈ supp h} h(k) k^{−w}`. -/
def dirPoly (h : ℕ →₀ ℂ) (w : ℂ) : ℂ := ∑ k ∈ h.support, h k * (k : ℂ) ^ (-w)

/-- **The `n = 0` coefficient** (Shimura's constant term): `ζ(4u) Z(0, u) = (1+i)/4 · 2^{1−4u}/(1 − 2^{−4u}) · ζ(4u−1)`. -/
def EisArithZero : Prop :=
  ∀ u : ℂ, 1 < u.re → riemannZeta (4 * u) * eisZ 0 u =
    (1 + I) / 4 * (2 : ℂ) ^ (1 - 4 * u) / (1 - (2 : ℂ) ^ (-(4 * u))) * riemannZeta (4 * u - 1)

/-- **The `n ≠ 0` coefficients as quadratic `L`-values**: `ζ(4u) Z(n, u) = D_n(2u) ∏_{p ∈ P_n} (1 − p^{−4u})⁻¹ L(2u, χ_n)`
with the modulus of `χ_n` and the `ℓ¹` norm of `D_n` polynomial in `n`, and `P_n` primes dividing `2n`. -/
def EisArithNonzero : Prop :=
  ∃ C B : ℝ, ∀ n : ℤ, n ≠ 0 →
    ∃ (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)) (h : ℕ →₀ ℂ) (P : Finset ℕ),
      ((q + 1 : ℕ) : ℝ) ≤ C * (1 + |(n : ℝ)|) ^ B ∧
      (∀ k ∈ h.support, 1 ≤ k) ∧ ∑ k ∈ h.support, ‖h k‖ ≤ C * (1 + |(n : ℝ)|) ^ B ∧
      (∀ p ∈ P, p.Prime ∧ p ∣ (2 * n).natAbs) ∧
      ∀ u : ℂ, 1 < u.re → riemannZeta (4 * u) * eisZ n u =
        dirPoly h (2 * u) * (∏ p ∈ P, (1 - (p : ℂ) ^ (-(4 * u)))⁻¹) * DirichletCharacter.LFunction χ (2 * u)

/-! ## Elementary bounds -/

lemma norm_natCast_cpow_neg_le_one {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : 0 ≤ w.re) : ‖(k : ℂ) ^ (-w)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by simp; linarith)

lemma norm_dirPoly_le (h : ℕ →₀ ℂ) (hk : ∀ k ∈ h.support, 1 ≤ k) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖dirPoly h w‖ ≤ ∑ k ∈ h.support, ‖h k‖ := by
  unfold dirPoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk' => ?_)
  rw [norm_mul]
  calc ‖h k‖ * ‖(k : ℂ) ^ (-w)‖ ≤ ‖h k‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_natCast_cpow_neg_le_one (hk k hk') hw) (norm_nonneg _)
    _ = ‖h k‖ := mul_one _

lemma differentiable_dirPoly (h : ℕ →₀ ℂ) (hk : ∀ k ∈ h.support, 1 ≤ k) : Differentiable ℂ (dirPoly h) := by
  intro w
  unfold dirPoly
  refine DifferentiableAt.fun_sum fun k hk' => ?_
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := hk k hk'; omega)
  exact (differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow (Or.inl hk0))

lemma norm_pcpow_lt_one {p : ℕ} (hp : 2 ≤ p) {u : ℂ} (hu : 0 < u.re) : ‖(p : ℂ) ^ (-(4 * u))‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < p by omega)) (by simp; linarith)

lemma one_sub_pcpow_ne_zero {p : ℕ} (hp : 2 ≤ p) {u : ℂ} (hu : 0 < u.re) : 1 - (p : ℂ) ^ (-(4 * u)) ≠ 0 := by
  intro h0
  have h1 : (p : ℂ) ^ (-(4 * u)) = 1 := by linear_combination -h0
  have := norm_pcpow_lt_one hp hu
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

lemma norm_pcpow_le {p : ℕ} (hp : 2 ≤ p) {u : ℂ} {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ u.re) :
    ‖(p : ℂ) ^ (-(4 * u))‖ ≤ (2 : ℝ) ^ (-(4 * σ)) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  have hre : (-(4 * u)).re = -(4 * u.re) := by simp
  rw [hre]
  calc (p : ℝ) ^ (-(4 * u.re)) ≤ (p : ℝ) ^ (-(4 * σ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p by omega)) (by linarith)
    _ ≤ (2 : ℝ) ^ (-(4 * σ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) (by linarith)

/-- `‖(1 − p^{−4u})⁻¹‖ ≤ p^β` for `Re u ≥ σ > 0`, with `2^β = (1 − 2^{−4σ})⁻¹`. -/
lemma norm_euler_inv_le {p : ℕ} (hp : 2 ≤ p) {u : ℂ} {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ u.re) :
    ‖(1 - (p : ℂ) ^ (-(4 * u)))⁻¹‖ ≤ (p : ℝ) ^ Real.logb 2 (1 - (2 : ℝ) ^ (-(4 * σ)))⁻¹ := by
  have hδ : 0 < 1 - (2 : ℝ) ^ (-(4 * σ)) := by
    have : (2 : ℝ) ^ (-(4 * σ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hδ1 : 1 - (2 : ℝ) ^ (-(4 * σ)) ≤ 1 := by linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-(4 * σ))]
  have hβ : 0 ≤ Real.logb 2 (1 - (2 : ℝ) ^ (-(4 * σ)))⁻¹ :=
    Real.logb_nonneg (by norm_num) (one_le_inv₀ hδ |>.2 hδ1)
  have hlow : 1 - (2 : ℝ) ^ (-(4 * σ)) ≤ ‖1 - (p : ℂ) ^ (-(4 * u))‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(4 * u)))
    rw [norm_one] at h1
    linarith [norm_pcpow_le hp hσ hu]
  rw [norm_inv]
  calc ‖1 - (p : ℂ) ^ (-(4 * u))‖⁻¹ ≤ (1 - (2 : ℝ) ^ (-(4 * σ)))⁻¹ := inv_anti₀ hδ hlow
    _ = (2 : ℝ) ^ Real.logb 2 (1 - (2 : ℝ) ^ (-(4 * σ)))⁻¹ :=
        (Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.2 hδ)).symm
    _ ≤ (p : ℝ) ^ Real.logb 2 (1 - (2 : ℝ) ^ (-(4 * σ)))⁻¹ :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hβ

/-- The product of the Euler factors at primes dividing `2n` is at most `(2(1 + |n|))^β`. -/
lemma norm_prod_euler_inv_le {n : ℤ} (hn : n ≠ 0) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ∣ (2 * n).natAbs)
    {u : ℂ} {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ u.re) :
    ‖∏ p ∈ P, (1 - (p : ℂ) ^ (-(4 * u)))⁻¹‖ ≤
      (2 * (1 + |(n : ℝ)|)) ^ Real.logb 2 (1 - (2 : ℝ) ^ (-(4 * σ)))⁻¹ := by
  set β := Real.logb 2 (1 - (2 : ℝ) ^ (-(4 * σ)))⁻¹ with hβdef
  have hδ : 0 < 1 - (2 : ℝ) ^ (-(4 * σ)) := by
    have : (2 : ℝ) ^ (-(4 * σ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hδ1 : 1 - (2 : ℝ) ^ (-(4 * σ)) ≤ 1 := by linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-(4 * σ))]
  have hβ : 0 ≤ β := Real.logb_nonneg (by norm_num) (one_le_inv₀ hδ |>.2 hδ1)
  rw [norm_prod]
  have hdvd : ∏ p ∈ P, p ∣ (2 * n).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p hp).1.prime) (fun p hp => (hP p hp).2)
  have hpos : 0 < (2 * n).natAbs := Int.natAbs_pos.2 (mul_ne_zero two_ne_zero hn)
  have hcast : ((2 * n).natAbs : ℝ) = 2 * |(n : ℝ)| := by
    rw [Int.natAbs_mul]
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    simp
  calc ∏ p ∈ P, ‖(1 - (p : ℂ) ^ (-(4 * u)))⁻¹‖ ≤ ∏ p ∈ P, (p : ℝ) ^ β :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun p hp => norm_euler_inv_le (hP p hp).1.two_le hσ hu)
    _ = (∏ p ∈ P, (p : ℝ)) ^ β := Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _
    _ ≤ (2 * (1 + |(n : ℝ)|)) ^ β := by
        refine Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) ?_ hβ
        have h1 : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (2 * n).natAbs := by exact_mod_cast Nat.le_of_dvd hpos hdvd
        push_cast at h1
        rw [hcast] at h1
        linarith

/-! ## The `n = 0` coefficient and the `n ≠ 0` coefficients, continued -/

/-- The continued `n = 0` coefficient. -/
def zeroCoeff (u : ℂ) : ℂ :=
  (1 + I) / 4 * (2 : ℂ) ^ (1 - 4 * u) / (1 - (2 : ℂ) ^ (-(4 * u))) * riemannZeta (4 * u - 1)

lemma differentiableAt_zeroCoeff {u : ℂ} (hu : 0 < u.re) (hu2 : u ≠ 1 / 2) : DifferentiableAt ℂ zeroCoeff u := by
  have hden : 1 - (2 : ℂ) ^ (-(4 * u)) ≠ 0 := by
    have := one_sub_pcpow_ne_zero (p := 2) le_rfl hu
    simpa using this
  have hz : 4 * u - 1 ≠ 1 := fun h => hu2 (by linear_combination h / 4)
  have hζ : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (4 * u - 1)) u :=
    (differentiableAt_riemannZeta hz).comp u (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun u : ℂ => (2 : ℂ) ^ (1 - 4 * u)) u :=
    (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => 1 - 4 * u) u).const_cpow (Or.inl two_ne_zero)
  have h3 : DifferentiableAt ℂ (fun u : ℂ => (2 : ℂ) ^ (-(4 * u))) u :=
    (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => -(4 * u)) u).const_cpow (Or.inl two_ne_zero)
  exact ((((differentiableAt_const _).mul h2).div ((differentiableAt_const _).sub h3) hden)).mul hζ

/-- The continued `n ≠ 0` coefficient, from the data of `EisArithNonzero`. -/
def nzCoeff {q : ℕ} (χ : DirichletCharacter ℂ (q + 1)) (h : ℕ →₀ ℂ) (P : Finset ℕ) (u : ℂ) : ℂ :=
  dirPoly h (2 * u) * (∏ p ∈ P, (1 - (p : ℂ) ^ (-(4 * u)))⁻¹) * DirichletCharacter.LFunction χ (2 * u)

lemma differentiableAt_nzCoeff {q : ℕ} (χ : DirichletCharacter ℂ (q + 1)) (h : ℕ →₀ ℂ)
    (hk : ∀ k ∈ h.support, 1 ≤ k) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {u : ℂ} (hu : 0 < u.re)
    (hu2 : u ≠ 1 / 2) : DifferentiableAt ℂ (nzCoeff χ h P) u := by
  have hd : DifferentiableAt ℂ (fun u : ℂ => dirPoly h (2 * u)) u :=
    (differentiable_dirPoly h hk (2 * u)).comp u (by fun_prop)
  have hprod : DifferentiableAt ℂ (fun u : ℂ => ∏ p ∈ P, (1 - (p : ℂ) ^ (-(4 * u)))⁻¹) u := by
    refine DifferentiableAt.fun_finsetProd fun p hp => ?_
    have h3 : DifferentiableAt ℂ (fun u : ℂ => (p : ℂ) ^ (-(4 * u))) u :=
      (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => -(4 * u)) u).const_cpow
        (Or.inl (by exact_mod_cast (hP p hp).ne_zero))
    exact ((differentiableAt_const _).sub h3).inv (one_sub_pcpow_ne_zero (hP p hp).two_le hu)
  have hw : 2 * u ≠ 1 := fun h => hu2 (by linear_combination h / 2)
  have hL : DifferentiableAt ℂ (fun u : ℂ => DirichletCharacter.LFunction χ (2 * u)) u :=
    (DirichletCharacter.differentiableAt_LFunction χ (2 * u) (Or.inl hw)).comp u (by fun_prop)
  exact (hd.mul hprod).mul hL

/-! ## The reduction -/

/-- **`EisArith` from the two arithmetic identities.** -/
theorem eisArith_of_factor (h0 : EisArithZero) (hnz : EisArithNonzero) : EisArith := by
  obtain ⟨C, B, hfac⟩ := hnz
  choose q χ h P hq hk hh hP heq using hfac
  set S : Set ℂ := {u : ℂ | 0 < u.re ∧ u ≠ 1 / 2} with hS
  refine ⟨fun n u => if hn : n = 0 then zeroCoeff u else nzCoeff (χ n hn) (h n hn) (P n hn) u, ?_, ?_, ?_⟩
  · intro n u hu
    by_cases hn : n = 0
    · subst hn
      simp only [dif_pos rfl]
      exact (differentiableAt_zeroCoeff hu.1 hu.2).differentiableWithinAt
    · simp only [dif_neg hn]
      exact (differentiableAt_nzCoeff (χ n hn) (h n hn) (hk n hn) (P n hn) (fun p hp => (hP n hn p hp).1)
        hu.1 hu.2).differentiableWithinAt
  · intro n u hu
    by_cases hn : n = 0
    · subst hn
      simp only [dif_pos rfl]
      exact (h0 u hu).symm
    · simp only [dif_neg hn]
      exact (heq n hn u hu).symm
  · intro K hKS hK
    rcases K.eq_empty_or_nonempty with hKe | hne
    · exact ⟨0, 0, fun n u hu => by simp [hKe] at hu⟩
    obtain ⟨w0, hw0K, hw0⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    set σ := w0.re with hσdef
    have hσ : 0 < σ := (hKS hw0K).1
    -- the `L`-bound on `2K`
    have hK2 : IsCompact ((fun u : ℂ => 2 * u) '' K) := hK.image (continuous_const.mul continuous_id)
    have hK20 : ∀ w ∈ (fun u : ℂ => 2 * u) '' K, 0 < w.re ∧ w ≠ 1 := by
      rintro w ⟨u, hu, rfl⟩
      refine ⟨by simp; linarith [(hKS hu).1], fun h => (hKS hu).2 (by linear_combination h / 2)⟩
    obtain ⟨M, hM0, hM⟩ := exists_LFunction_bound _ hK2 hK20
    -- the bound for `n = 0`
    have hzc : ContinuousOn zeroCoeff K := fun u hu =>
      (differentiableAt_zeroCoeff (hKS hu).1 (hKS hu).2).continuousAt.continuousWithinAt
    obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hzc
    set β := Real.logb 2 (1 - (2 : ℝ) ^ (-(4 * σ)))⁻¹ with hβdef
    refine ⟨max C0 (C * C * M * 2 ^ β), B + β + B, fun n u hu => ?_⟩
    have hX1 : (1 : ℝ) ≤ 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
    have hX0 : (0 : ℝ) < 1 + |(n : ℝ)| := by linarith
    by_cases hn : n = 0
    · subst hn
      simp only [dif_pos rfl, Int.cast_zero, abs_zero, add_zero, Real.one_rpow, mul_one]
      exact (hC0 u hu).trans (le_max_left _ _)
    · simp only [dif_neg hn]
      set X := 1 + |(n : ℝ)| with hXdef
      have hXB : 0 < X ^ B := Real.rpow_pos_of_pos hX0 _
      have hCX : 0 ≤ C * X ^ B := le_trans (by positivity) (hq n hn)
      have hu0 : σ ≤ u.re := hw0 hu
      have hd := norm_dirPoly_le (h n hn) (hk n hn) (w := 2 * u) (by simp; linarith [(hKS hu).1])
      have hp := norm_prod_euler_inv_le hn (hP n hn) hσ hu0
      have hL : ‖DirichletCharacter.LFunction (χ n hn) (2 * u)‖ ≤ M * ((q n hn + 1 : ℕ) : ℝ) :=
        hM (q n hn + 1) (χ n hn) (2 * u) ⟨u, hu, rfl⟩
      have hL' : ‖DirichletCharacter.LFunction (χ n hn) (2 * u)‖ ≤ M * (C * X ^ B) :=
        hL.trans (mul_le_mul_of_nonneg_left (hq n hn) hM0)
      have h2X : (2 * X) ^ β = 2 ^ β * X ^ β := Real.mul_rpow (by norm_num) hX0.le
      unfold nzCoeff
      rw [norm_mul, norm_mul]
      calc ‖dirPoly (h n hn) (2 * u)‖ * ‖∏ p ∈ P n hn, (1 - (p : ℂ) ^ (-(4 * u)))⁻¹‖ *
            ‖DirichletCharacter.LFunction (χ n hn) (2 * u)‖
          ≤ (C * X ^ B) * (2 * X) ^ β * (M * (C * X ^ B)) := by
            refine mul_le_mul (mul_le_mul ((hd.trans (hh n hn))) hp (norm_nonneg _) hCX) hL'
              (norm_nonneg _) (mul_nonneg hCX (Real.rpow_nonneg (by positivity) _))
        _ = (C * C * M * 2 ^ β) * (X ^ B * X ^ β * X ^ B) := by rw [h2X]; ring
        _ = (C * C * M * 2 ^ β) * X ^ (B + β + B) := by
            rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
        _ ≤ max C0 (C * C * M * 2 ^ β) * X ^ (B + β + B) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX0.le _)

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.norm_prod_euler_inv_le
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.eisArith_of_factor
