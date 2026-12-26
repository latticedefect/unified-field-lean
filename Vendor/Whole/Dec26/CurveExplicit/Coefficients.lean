import Vendor.Whole.Dec24.DensityFunctional.EulerLSeries
import Vendor.Whole.Dec25.CurveZeta.PointCounts
import Vendor.Whole.Nov07.WeilPositivity.WeilStepEnd
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The von Mangoldt coefficients of an elliptic curve over `ℚ` (2026-12-26)

For an elliptic curve `E` over `ℚ` and a prime `p`, Mathlib's local polynomial of `E` at `p` is `1 − t_p X + d_p X²`, with
`(t_p, d_p)` OpenAI's `EC.pair E p` (`EC.localPolynomial_eq`): `d_p = p` at a good prime, `d_p = 0` at a bad one, and
`t_p = a_p` the coefficient of Mathlib's `E.LFunction` at `p`. Write `1 − t_p X + d_p X² = (1 − α_p X)(1 − β_p X)`.

* **`curveVM E`**: `Λ_E(p^k) = (α_p^k + β_p^k) log p`, `0` off the prime powers. The power sums are the tree's
  `RH.CurveZeta.powerSum t_p d_p k` (`Vendor/Whole/Dec25/CurveZeta/PointCounts.lean`), `2, t, t s_{k+1} − d s_k`.
* **`curveVM_prime`**: `Λ_E(p) = a_p log p` at **every** prime, `a_p = E.LFunction p` (OpenAI's `EC.LFunction_eq`,
  `euler_prime`).
* **`norm_curveVM_le`**: `‖Λ_E(n)‖ ≤ 2 √n log n`: Hasse's bound `|α_p|, |β_p| ≤ √p` at every prime, from the atlas of
  `XL.Reef.Pier.exists_atlas` (`t_p² ≤ 4p` where `d_p = p`, `|t_p| ≤ 1` where `d_p = 0`) and
  `WeilPos.StepEnd.norm_root_eq_sqrt` (`Vendor/Whole/Nov07/WeilPositivity/WeilStepEnd.lean`).
* `curveC E n = Λ_E(n)/√n`, `‖curveC E n‖ ≤ 2 log n`, `LSeries (curveC E) u = LSeries Λ_E (u + ½)`.
* **`logMul_eq_convolution_curve`**: `a(n) log n = Σ_{d ∣ n} Λ_E(d) a(n/d)` for `a = E.LFunction`. The tree's
  `RH.WavePrimeDoor.logMul_eq_convolution` (`Vendor/Whole/Dec24/WavePrimeDoor/Satake.lean`) is the case `α_p β_p = 1`; its helpers
  (`cmul`, `logD`, `vmD`, `vmD_cmul_mul`) are private there and are restated here for any `α_p β_p`: the curve's bad primes have
  `α_p β_p = 0`.
* **`deriv_LSeries_curve`**: `L′(E, s) = −(Σ Λ_E(n) n^{−s}) L(E, s)` for `Re s > 3/2`, `L(E, s)` Mathlib's `E.LSeries`.

Used by name: `EC.pair`, `EC.LFunction_eq`, `EC.localPolynomial_eq`, `isMultiplicative_euler`, `euler_prime_pow`, `euler_prime`,
`eulerCoeff_map`, `eulerCoeff_succ_split` (OpenAI, `Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Modularity/`);
`XL.Reef.Pier.exists_atlas`, `Atlas.hasse`, `Atlas.bad`, `Atlas.det`; `RH.DensityFunctional.lSeriesSummable`
(`Vendor/Whole/Dec24/DensityFunctional/EulerLSeries.lean`); `RH.CurveZeta.powerSum`, `powerSum_eq`, `exists_roots`;
`WeilPos.StepEnd.norm_root_eq_sqrt`; Mathlib's `LSeries_deriv`, `LSeries_convolution'`, `vonMangoldt_sum`.

**Triviality check.** `Λ_E` is defined from Mathlib's local polynomials only, not from `L′/L`: the identity
`L′ = −L(Λ_E) L` is proved, from the multiplicativity of `E.LFunction` and its values `eulerCoeff t_p d_p k` at prime powers. At
every prime `Λ_E(p) = a_p log p` with `a_p = E.LFunction p`, so the coefficients are the curve's own. The bound `2√n log n` is
Hasse's (`|α_p| = √p`), not Ramanujan-type cancellation.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveExplicit

open OAI.NumberTheory.RankCircuits.XL.Classic OAI.NumberTheory.Transcendence.Modularity

/-! ## 1. The local pair and Hasse's bound -/

/-- The trace and determinant of Mathlib's local polynomial of `E` at `p`: OpenAI's `EC.pair E p` at a prime, `(0, 0)` else. -/
def pairN (E : WeierstrassCurve ℚ) (p : ℕ) : ℤ × ℤ :=
  if hp : p.Prime then EC.pair E (⟨p, hp⟩ : Nat.Primes) else (0, 0)

theorem pairN_prime (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    pairN E p = EC.pair E (⟨p, hp⟩ : Nat.Primes) := dif_pos hp

/-- OpenAI's local pair of `E` is the trace and determinant of any atlas with its local polynomials (the step `hpair` of
`RH.DensityFunctional.lFunction_eq_coeff`). -/
theorem pair_eq_atlas (E : WeierstrassCurve ℚ) (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q) (q : Nat.Primes) :
    EC.pair E q = (A.trace q, A.det q) := by
  have h := hp q
  rw [EC.localPolynomial_eq, Atlas.poly] at h
  have ht := congrArg (fun f : Polynomial ℤ => f.coeff 1) h
  have hd := congrArg (fun f : Polynomial ℤ => f.coeff 2) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at ht hd
  exact Prod.ext (by simpa [EC.pair] using ht) (by simpa [EC.pair] using hd)

/-- **Hasse at every prime**: either `d_p = p` and `t_p² ≤ 4p`, or `d_p = 0` and `|t_p| ≤ 1`. -/
theorem pairN_cases (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) :
    ((pairN E p).2 = p ∧ (pairN E p).1 ^ 2 ≤ 4 * p) ∨ ((pairN E p).2 = 0 ∧ |(pairN E p).1| ≤ 1) := by
  obtain ⟨A, -, hA⟩ := OAI.NumberTheory.RankCircuits.XL.Reef.Pier.exists_atlas E
  rw [pairN_prime E hp, pair_eq_atlas E A hA ⟨p, hp⟩]
  by_cases hg : A.good (⟨p, hp⟩ : Nat.Primes)
  · left
    exact ⟨by simp [Atlas.det, hg], A.hasse _⟩
  · right
    exact ⟨by simp [Atlas.det, hg], A.bad _ hg⟩

/-- **The roots of the local polynomial have `|α| ≤ √p`.** -/
theorem norm_root_le (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) {α β : ℂ}
    (hs : α + β = (pairN E p).1) (hm : α * β = (pairN E p).2) : ‖α‖ ≤ √(p : ℝ) := by
  rcases pairN_cases E hp with ⟨hd, hh⟩ | ⟨hd, hb⟩
  · have hq : α ^ 2 - ((pairN E p).1 : ℂ) * α + (((p : ℤ)) : ℂ) = 0 := by
      have e : (((p : ℤ)) : ℂ) = α * β := by rw [hm, hd]
      rw [e, ← hs]; ring
    have h := WeilPos.StepEnd.norm_root_eq_sqrt hh hq
    rw [h, Int.cast_natCast]
  · have h0 : α * β = 0 := by rw [hm, hd]; simp
    rcases mul_eq_zero.1 h0 with ha | hb'
    · rw [ha, norm_zero]; exact Real.sqrt_nonneg _
    · rw [hb', add_zero] at hs
      rw [hs, Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ √(p : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hp.one_lt.le)
      have h2 : |((pairN E p).1 : ℝ)| ≤ 1 := by exact_mod_cast hb
      linarith

/-- `√(p^k) = (√p)^k`. -/
theorem sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : √(x ^ k) = √x ^ k := by
  rw [show x ^ k = (√x ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx], Real.sqrt_sq (by positivity)]

/-- **`|α_p^k + β_p^k| ≤ 2 √(p^k)`.** -/
theorem norm_powerSum_le (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖(RH.CurveZeta.powerSum (pairN E p).1 (pairN E p).2 k : ℂ)‖ ≤ 2 * √((p : ℝ) ^ k) := by
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots (pairN E p).1 (pairN E p).2
  rw [RH.CurveZeta.powerSum_eq hs hm k, sqrt_pow_eq _ (Nat.cast_nonneg p)]
  have ha := norm_root_le E hp hs hm
  have hb := norm_root_le E hp (α := β) (β := α) (by rw [add_comm]; exact hs) (by rw [mul_comm]; exact hm)
  calc ‖α ^ k + β ^ k‖ ≤ ‖α‖ ^ k + ‖β‖ ^ k := by rw [← norm_pow, ← norm_pow]; exact norm_add_le _ _
    _ ≤ √(p : ℝ) ^ k + √(p : ℝ) ^ k :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha k) (pow_le_pow_left₀ (norm_nonneg _) hb k)
    _ = 2 * √(p : ℝ) ^ k := by ring

/-! ## 2. The coefficients -/

/-- The coefficients of Mathlib's `L`-function of `E`, in `ℂ`. -/
def curveA (E : WeierstrassCurve ℚ) (n : ℕ) : ℂ := (E.LFunction n : ℂ)

open Classical in
/-- **The von Mangoldt coefficients of `E`**: `Λ_E(p^k) = (α_p^k + β_p^k) log p`, `0` off the prime powers. -/
def curveVM (E : WeierstrassCurve ℚ) (n : ℕ) : ℂ :=
  if IsPrimePow n then
    (RH.CurveZeta.powerSum (pairN E n.minFac).1 (pairN E n.minFac).2 (n.factorization n.minFac) : ℂ) *
      (Real.log n.minFac : ℂ)
  else 0

/-- **The normalised coefficients** `c(n) = Λ_E(n)/√n`. -/
def curveC (E : WeierstrassCurve ℚ) (n : ℕ) : ℂ := curveVM E n / ((√(n : ℝ) : ℝ) : ℂ)

theorem curveVM_prime_pow (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    curveVM E (p ^ k) = (RH.CurveZeta.powerSum (pairN E p).1 (pairN E p).2 k : ℂ) * (Real.log p : ℂ) := by
  have hpp : IsPrimePow (p ^ k) := hp.isPrimePow.pow hk.ne'
  have hmin : (p ^ k).minFac = p := Nat.Prime.pow_minFac hp hk.ne'
  rw [curveVM, if_pos hpp, hmin, hp.factorization_pow, Finsupp.single_eq_same]

theorem curveVM_of_not (E : WeierstrassCurve ℚ) {n : ℕ} (hn : ¬IsPrimePow n) : curveVM E n = 0 := by
  rw [curveVM, if_neg hn]

theorem curveVM_zero (E : WeierstrassCurve ℚ) : curveVM E 0 = 0 := curveVM_of_not E not_isPrimePow_zero

theorem curveVM_one (E : WeierstrassCurve ℚ) : curveVM E 1 = 0 := curveVM_of_not E not_isPrimePow_one

/-- `a(p^k) = eulerCoeff t_p d_p k`. -/
theorem curveA_prime_pow (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    curveA E (p ^ k) = eulerCoeff (((pairN E p).1 : ℤ) : ℂ) (((pairN E p).2 : ℤ) : ℂ) k := by
  have h := euler_prime_pow (fun q => (EC.pair E q).1) (fun q => (EC.pair E q).2) (⟨p, hp⟩ : Nat.Primes) k
  have h2 := eulerCoeff_map (Int.castRingHom ℂ) ((EC.pair E (⟨p, hp⟩ : Nat.Primes)).1) ((EC.pair E (⟨p, hp⟩ : Nat.Primes)).2) k
  rw [curveA, EC.LFunction_eq, pairN_prime E hp]
  simp only at h
  rw [h]
  simpa using h2

/-- **`Λ_E(p) = a_p log p` at every prime**, `a_p = E.LFunction p`. -/
theorem curveVM_prime (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) :
    curveVM E p = (E.LFunction p : ℂ) * (Real.log p : ℂ) := by
  have h := curveVM_prime_pow E hp (k := 1) one_pos
  rw [pow_one] at h
  rw [h]
  congr 1
  have ha := curveA_prime_pow E hp 1
  rw [pow_one, eulerCoeff_one] at ha
  rw [← show curveA E p = (E.LFunction p : ℂ) from rfl, ha]
  rfl

/-- **`‖Λ_E(n)‖ ≤ 2 √n log n`.** -/
theorem norm_curveVM_le (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :
    ‖curveVM E n‖ ≤ 2 * √(n : ℝ) * Real.log n := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    rw [curveVM_prime_pow E hp hk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_natCast_nonneg p)]
    have hlog : Real.log p ≤ Real.log ((p ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.log_natCast_nonneg p]
    calc ‖(RH.CurveZeta.powerSum (pairN E p).1 (pairN E p).2 k : ℂ)‖ * Real.log p
        ≤ 2 * √((p : ℝ) ^ k) * Real.log ((p ^ k : ℕ) : ℝ) :=
          mul_le_mul (norm_powerSum_le E hp k) hlog (Real.log_natCast_nonneg p) (by positivity)
      _ = 2 * √(((p ^ k : ℕ) : ℝ)) * Real.log ((p ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]
  · rw [curveVM_of_not E hpp, norm_zero]
    have := Real.log_natCast_nonneg n
    positivity

/-- **`‖c(n)‖ ≤ 2 log n`.** -/
theorem norm_curveC_le (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) : ‖curveC E n‖ ≤ 2 * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [curveC, curveVM_zero]
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [curveC, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs]
  calc ‖curveVM E n‖ ≤ 2 * √(n : ℝ) * Real.log n := norm_curveVM_le E n
    _ = 2 * Real.log n * √(n : ℝ) := by ring

/-- `Σ Λ_E(n) n^{−s}` converges absolutely on `Re s > 3/2`. -/
theorem lseriesSummable_curveVM (E : WeierstrassCurve ℚ) [E.IsElliptic] {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (curveVM E) s := by
  set δ : ℝ := (s.re - 3 / 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3 / 2 + δ) (by rw [hδ]; linarith) ⟨2 / δ, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog := Real.log_le_rpow_div hn0.le hδ0
  have hpow : √(n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ (3 / 2 + δ - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; ring_nf
  calc ‖curveVM E n‖ ≤ 2 * √(n : ℝ) * Real.log n := norm_curveVM_le E n
    _ ≤ 2 * √(n : ℝ) * ((n : ℝ) ^ δ / δ) := by gcongr
    _ = 2 / δ * (√(n : ℝ) * (n : ℝ) ^ δ) := by field_simp
    _ = 2 / δ * (n : ℝ) ^ (3 / 2 + δ - 1) := by rw [hpow]

/-- `Σ c(n) n^{−u}` converges absolutely on `Re u > 1`. -/
theorem lseriesSummable_curveC (E : WeierstrassCurve ℚ) [E.IsElliptic] {u : ℂ} (hu : 1 < u.re) :
    LSeriesSummable (curveC E) u := by
  set δ : ℝ := (u.re - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine LSeriesSummable_of_le_const_mul_rpow (x := 1 + δ) (by rw [hδ]; linarith) ⟨2 / δ, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog := Real.log_le_rpow_div hn0.le hδ0
  calc ‖curveC E n‖ ≤ 2 * Real.log n := norm_curveC_le E n
    _ ≤ 2 * ((n : ℝ) ^ δ / δ) := by gcongr
    _ = 2 / δ * (n : ℝ) ^ (1 + δ - 1) := by rw [show 1 + δ - 1 = δ by ring]; field_simp

/-- `LSeries c u = LSeries Λ_E (u + ½)`, termwise. -/
theorem LSeries_curveC (E : WeierstrassCurve ℚ) (u : ℂ) :
    LSeries (curveC E) u = LSeries (curveVM E) (u + 1 / 2) := by
  unfold LSeries
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, curveC]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hsq : (n : ℂ) ^ (1 / 2 : ℂ) = ((√(n : ℝ) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  have hs0 : ((√(n : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
  have hc : (n : ℂ) ^ u ≠ 0 := fun h => hn0 ((Complex.cpow_eq_zero_iff _ _).1 h).1
  rw [Complex.cpow_add _ _ hn0, hsq]
  field_simp

/-! ## 3. `a · log = Λ_E ⋆ a` (the case of any `α_p β_p` of `RH.WavePrimeDoor.logMul_eq_convolution`) -/

/-- `toArithmeticFunction f n = f n` for `n ≠ 0`. -/
theorem toAF_apply {f : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) : toArithmeticFunction f n = f n := if_neg hn

/-- The completely multiplicative function `n ↦ ∏_p a(p)^{v_p(n)}` on `n ≠ 0`, and `0` at `0`. -/
def cmul (a : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p k => a p ^ k, if_pos rfl⟩

theorem cmul_apply {a : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) :
    cmul a n = n.factorization.prod fun p k => a p ^ k := if_neg hn

theorem cmul_mul {a : ℕ → ℂ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    cmul a (m * n) = cmul a m * cmul a n := by
  rw [cmul_apply (mul_ne_zero hm hn), cmul_apply hm, cmul_apply hn, Nat.factorization_mul hm hn,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem cmul_prime_pow {a : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (k : ℕ) : cmul a (p ^ k) = a p ^ k := by
  rw [cmul_apply (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

theorem cmul_isMultiplicative (a : ℕ → ℂ) : (cmul a).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, fun hm hn _ => cmul_mul hm hn⟩
  rw [cmul_apply one_ne_zero, Nat.factorization_one, Finsupp.prod_zero_index]

theorem cmul_mul_cmul_prime_pow (a c : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (cmul a * cmul c) (p ^ k) = ∑ i ∈ Finset.range (k + 1), a p ^ i * c p ^ (k - i) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => cmul a x * cmul c y),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hp.pos, cmul_prime_pow hp, cmul_prime_pow hp]

/-- `n ↦ log n · f n`. -/
def logD (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := ⟨fun n => (Real.log n : ℂ) * f n, by simp⟩

theorem logD_apply (f : ArithmeticFunction ℂ) (n : ℕ) : logD f n = (Real.log n : ℂ) * f n := rfl

/-- `log · (f ⋆ g) = (log · f) ⋆ g + f ⋆ (log · g)`. -/
theorem logD_mul (f g : ArithmeticFunction ℂ) : logD (f * g) = logD f * g + f * logD g := by
  ext n
  simp only [logD_apply, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx, hn⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  have h0 : x.1 * x.2 ≠ 0 := hx ▸ hn
  have h1 : (x.1 : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h0
  have h2 : (x.2 : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h0
  rw [← hx, Nat.cast_mul, Real.log_mul h1 h2, Complex.ofReal_add]
  ring

/-- `n ↦ f n · Λ n`. -/
def vmD (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n * (ArithmeticFunction.vonMangoldt n : ℂ), by simp⟩

theorem vmD_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    vmD f n = f n * (ArithmeticFunction.vonMangoldt n : ℂ) := rfl

/-- For completely multiplicative `A = cmul a`: `(A Λ) ⋆ A = A log`. -/
theorem vmD_cmul_mul (a : ℕ → ℂ) : vmD (cmul a) * cmul a = logD (cmul a) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply, logD_apply]
  have h : ∀ x ∈ n.divisorsAntidiagonal,
      vmD (cmul a) x.1 * cmul a x.2 = (ArithmeticFunction.vonMangoldt x.1 : ℂ) * cmul a n := by
    intro x hx
    obtain ⟨hx, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    have h0 : x.1 * x.2 ≠ 0 := hx ▸ hn
    rw [vmD_apply, ← hx, cmul_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal (fun i _ => (ArithmeticFunction.vonMangoldt i : ℂ)), ← Complex.ofReal_sum,
    ArithmeticFunction.vonMangoldt_sum]

/-- `eulerCoeff (α + β) (αβ) k = Σ_{i ≤ k} α^i β^{k−i}`. -/
theorem eulerCoeff_eq_sum (α β : ℂ) : ∀ k : ℕ,
    eulerCoeff (α + β) (α * β) k = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)
  | 0 => by simp
  | k + 1 => by
    rw [add_comm α β, mul_comm α β, eulerCoeff_succ_split, ← mul_comm α β, ← add_comm α β,
      eulerCoeff_eq_sum α β k, Finset.sum_range_succ (fun i => α ^ i * β ^ (k + 1 - i)) (k + 1), Nat.sub_self,
      pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), pow_succ]
    ring

/-- **`a · log = Λ_E ⋆ a`** for `a = E.LFunction`. -/
theorem logMul_eq_convolution_curve (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    LSeries.logMul (curveA E) = LSeries.convolution (curveVM E) (curveA E) := by
  choose α β hs hm using fun p : ℕ => RH.CurveZeta.exists_roots (pairN E p).1 (pairN E p).2
  have hL : E.LFunction.IsMultiplicative := by
    rw [EC.LFunction_eq]; exact isMultiplicative_euler _ _
  have hbA : toArithmeticFunction (curveA E) = cmul α * cmul β := by
    have hmul : (toArithmeticFunction (curveA E)).IsMultiplicative := by
      refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, fun {m n} hm0 hn0 hmn => ?_⟩
      · rw [toAF_apply one_ne_zero, curveA, hL.map_one, Int.cast_one]
      · rw [toAF_apply (mul_ne_zero hm0 hn0), toAF_apply hm0, toAF_apply hn0, curveA, curveA, curveA,
          hL.map_mul_of_coprime hmn, Int.cast_mul]
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmul _
      ((cmul_isMultiplicative α).mul (cmul_isMultiplicative β))).2 fun p k hp => ?_
    rw [cmul_mul_cmul_prime_pow α β hp k, toAF_apply (pow_ne_zero _ hp.ne_zero), curveA_prime_pow E hp k,
      ← hs p, ← hm p, eulerCoeff_eq_sum]
  have hsat : toArithmeticFunction (curveVM E) = vmD (cmul α) + vmD (cmul β) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [toAF_apply hn, ArithmeticFunction.add_apply, vmD_apply, vmD_apply, ArithmeticFunction.vonMangoldt_apply]
    by_cases h : IsPrimePow n
    · have hp : n.minFac.Prime := Nat.minFac_prime h.ne_one
      have hk := h.minFac_pow_factorization_eq
      simp only [curveVM, if_pos h]
      generalize n.minFac = p at hp hk ⊢
      generalize n.factorization p = k at hk ⊢
      subst hk
      rw [cmul_prime_pow hp, cmul_prime_pow hp, RH.CurveZeta.powerSum_eq (hs p) (hm p) k]
      push_cast
      ring
    · simp [curveVM, h]
  have key : logD (toArithmeticFunction (curveA E)) =
      toArithmeticFunction (curveVM E) * toArithmeticFunction (curveA E) := by
    rw [hsat, hbA, logD_mul, ← vmD_cmul_mul α, ← vmD_cmul_mul β]
    ring
  funext n
  rw [LSeries.convolution, ← key, logD_apply, LSeries.logMul, ← Complex.natCast_log]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [curveA]
  · rw [toAF_apply hn]

/-- **`L′(E, s) = −(Σ Λ_E(n) n^{−s}) L(E, s)` on `Re s > 3/2`**, for Mathlib's `L`-series of `E`. -/
theorem deriv_LSeries_curve (E : WeierstrassCurve ℚ) [E.IsElliptic] {s : ℂ} (hs : 3 / 2 < s.re) :
    deriv (LSeries (curveA E)) s = -(LSeries (curveVM E) s * LSeries (curveA E) s) := by
  have hbs : LSeriesSummable (curveA E) s := RH.DensityFunctional.lSeriesSummable E hs
  have hss := lseriesSummable_curveVM E hs
  have habs : LSeries.abscissaOfAbsConv (curveA E) < s.re := by
    have h1 : LSeries.abscissaOfAbsConv (curveA E) ≤ ((3 / 2 : ℝ) : EReal) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
        RH.DensityFunctional.lSeriesSummable E (by simpa using hy)
    exact h1.trans_lt (by exact_mod_cast hs)
  rw [LSeries_deriv habs, logMul_eq_convolution_curve E, LSeries_convolution' hss hbs]

end RH.CurveExplicit

end

#print axioms RH.CurveExplicit.pairN_cases
#print axioms RH.CurveExplicit.norm_powerSum_le
#print axioms RH.CurveExplicit.curveVM_prime
#print axioms RH.CurveExplicit.norm_curveVM_le
#print axioms RH.CurveExplicit.norm_curveC_le
#print axioms RH.CurveExplicit.lseriesSummable_curveC
#print axioms RH.CurveExplicit.LSeries_curveC
#print axioms RH.CurveExplicit.logMul_eq_convolution_curve
#print axioms RH.CurveExplicit.deriv_LSeries_curve
