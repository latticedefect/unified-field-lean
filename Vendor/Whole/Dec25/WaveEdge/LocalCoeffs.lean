import Vendor.Whole.Dec25.WaveEdge.OffReal
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The Dirichlet series `ζ(u) L(u)² ζ(2u) ∑ b(n)² n^{−u}` has nonnegative coefficients

For `b` with Hecke's recursion (`HeckeRec`), `b(0) = 0` and `b(p)` real at every prime, the product
`D(u) = ζ(u) · L(u)² · ζ(2u) · ∑ b(n)² n^{−u}`, `L(u) = ∑ b(n) n^{−u}`, is the `L`-series of an arithmetic function `a` with
`a(n) ≥ 0` and `a(1) = 1` (`exists_landau_coeffs`).

* `a = 1 ⋆ b ⋆ b ⋆ 1_{squares} ⋆ b²`, multiplicative (`HeckeRec.mul`), so `a(n) = ∏ a(p^k)`.
* At a prime, with the Satake pair `α + β = b(p)`, `αβ = 1` (`exists_satake`): the power series `∑_k a(p^k) X^k` is
  `∏ (1 − rX)⁻¹` over `r ∈ {1, 1, 1, α, α, β, β, α², β²}` (`pps_landau`). The factor of `L` comes from
  `b(p^{k+2}) = b(p) b(p^{k+1}) − b(p^k)` (`HeckeRec.pow_two_step`), the factor of `∑ b(n)² n^{−u}` from the three-step
  recursion of the squares (`HeckeRec.sq_pow_three_step`).
* `X F′ = F · ∑_j P_j X^j` with `P_j = ∑ r^j = 3 + 2c_j + c_{2j} = (1 + c_j)²`, `c_j = α^j + β^j` real (`satake_pow_im`), so by
  Newton's identity `k f_k = ∑ P_j f_{k−j}` every coefficient is real and `≥ 0` (`coeff_nonneg_of_ld`, `coeff_G9_nonneg`).

What was in the tree, used here by name: `HeckeRec.mul`, `HeckeRec.pow_two_step`, `HeckeRec.sq_pow_three_step`,
`exists_satake`, `satake_pow_im` (`OffReal.lean`); Mathlib's Dirichlet convolution of `L`-series.

What is not here: the analytic continuation of `D` (`Continuation.lean`) and the contradiction at `u = −2` (`RealPoint.lean`).

On the proof path: the positivity input of Landau's argument for `Λ(3/2) ≠ 0`, `RH.GravityLaw.Root.WaveEdge` at its real point.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex PowerSeries
open scoped ComplexOrder LSeries.notation

/-! ## 1. Geometric series and logarithmic derivatives -/

/-- `∑ r^k X^k = (1 − rX)⁻¹`. -/
noncomputable def geo (r : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => r ^ k

theorem coeff_geo (r : ℂ) (k : ℕ) : coeff k (geo r) = r ^ k := coeff_mk _ _

theorem one_sub_mul_geo (r : ℂ) : (1 - C r * X) * geo r = 1 := by
  ext n
  rcases n with _ | n
  · simp [geo, sub_mul, mul_assoc]
  · rw [sub_mul, map_sub, one_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_geo, coeff_geo, coeff_one]
    simp [pow_succ]
    ring

/-- The inverse of a power series is unique. -/
theorem eq_of_mul_eq_one {u f g : PowerSeries ℂ} (hf : u * f = 1) (hg : u * g = 1) : f = g :=
  calc f = f * (u * g) := by rw [hg, mul_one]
    _ = (u * f) * g := by ring
    _ = g := by rw [hf, one_mul]

/-- `X (1 − rX)⁻¹′ = (1 − rX)⁻¹ · rX(1 − rX)⁻¹`. -/
theorem ld_geo (r : ℂ) : X * d⁄dX ℂ (geo r) = geo r * (C r * X * geo r) := by
  have h := congrArg (d⁄dX ℂ) (one_sub_mul_geo r)
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, derivative_one, derivative_C, derivative_X] at h
  have h1 := one_sub_mul_geo r
  linear_combination (X * geo r) * h - (X * d⁄dX ℂ (geo r)) * h1

/-- The logarithmic derivative of a product is the sum. -/
theorem ld_mul {f g S T : PowerSeries ℂ} (hf : X * d⁄dX ℂ f = f * S) (hg : X * d⁄dX ℂ g = g * T) :
    X * d⁄dX ℂ (f * g) = f * g * (S + T) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination f * hg + g * hf

/-- **Newton's identity gives nonnegative coefficients**: if `X G′ = G S`, `G(0) = 1`, `S(0) = 0` and every coefficient of
`S` is `≥ 0`, then every coefficient of `G` is `≥ 0`. -/
theorem coeff_nonneg_of_ld {G S : PowerSeries ℂ} (hG0 : coeff 0 G = 1) (hS0 : coeff 0 S = 0)
    (hS : ∀ j, 0 ≤ coeff j S) (hld : X * d⁄dX ℂ G = G * S) : ∀ k, 0 ≤ coeff k G := by
  have key : ∀ k, ∀ i ≤ k, 0 ≤ coeff i G := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Nat.le_zero.1 hi, hG0]
      exact zero_le_one
    | succ k ih =>
      intro i hi
      rcases Nat.lt_or_ge i (k + 1) with hlt | hge
      · exact ih i (by omega)
      · have hi' : i = k + 1 := le_antisymm hi hge
        subst hi'
        have hsum : 0 ≤ coeff (k + 1) (G * S) := by
          rw [coeff_mul]
          refine Finset.sum_nonneg fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
          · rw [h0, hS0, mul_zero]
          · exact mul_nonneg (ih p.1 (by omega)) (hS p.2)
        rw [← hld, coeff_succ_X_mul, coeff_derivative] at hsum
        have hk : coeff (k + 1) G = (((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) * (coeff (k + 1) G * ((k : ℂ) + 1)) := by
          have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          push_cast
          field_simp
        rw [hk]
        exact mul_nonneg (Complex.zero_le_real.2 (by positivity)) hsum
  exact fun k => key k k le_rfl

/-! ## 2. Nine roots -/

/-- `rX(1 − rX)⁻¹ = ∑_{j ≥ 1} r^j X^j`. -/
noncomputable def lterm (r : ℂ) : PowerSeries ℂ := C r * X * geo r

theorem coeff_lterm_zero (r : ℂ) : coeff 0 (lterm r) = 0 := by
  simp [lterm, mul_assoc]

theorem coeff_lterm_succ (r : ℂ) (j : ℕ) : coeff (j + 1) (lterm r) = r ^ (j + 1) := by
  rw [lterm, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_geo, pow_succ']

/-- `∏ (1 − rX)⁻¹` over `{1, 1, 1, α, α, β, β, α², β²}`. -/
noncomputable def G9 (α β : ℂ) : PowerSeries ℂ :=
  geo 1 * geo 1 * geo 1 * geo α * geo α * geo β * geo β * geo (α ^ 2) * geo (β ^ 2)

/-- Its logarithmic derivative `∑ rX(1 − rX)⁻¹`. -/
noncomputable def S9 (α β : ℂ) : PowerSeries ℂ :=
  lterm 1 + lterm 1 + lterm 1 + lterm α + lterm α + lterm β + lterm β + lterm (α ^ 2) + lterm (β ^ 2)

theorem ld_G9 (α β : ℂ) : X * d⁄dX ℂ (G9 α β) = G9 α β * S9 α β :=
  ld_mul (ld_mul (ld_mul (ld_mul (ld_mul (ld_mul (ld_mul (ld_mul (ld_geo 1) (ld_geo 1)) (ld_geo 1)) (ld_geo α))
    (ld_geo α)) (ld_geo β)) (ld_geo β)) (ld_geo (α ^ 2))) (ld_geo (β ^ 2))

/-- The power sums `3 + 2c_j + c_{2j} = (1 + c_j)²` are real and `≥ 0`. -/
theorem coeff_S9_nonneg {α β : ℂ} {μ : ℝ} (hs : α + β = (μ : ℂ)) (hm : α * β = 1) (j : ℕ) :
    0 ≤ coeff j (S9 α β) := by
  rcases j with _ | j
  · simp [S9, lterm]
  · simp only [S9, map_add, coeff_lterm_succ]
    have him := satake_pow_im hs hm (j + 1)
    set c : ℝ := (α ^ (j + 1) + β ^ (j + 1)).re with hcdef
    have hc : α ^ (j + 1) + β ^ (j + 1) = (c : ℂ) :=
      Complex.ext (by simp [hcdef]) (by rw [Complex.ofReal_im]; exact him)
    have hmm : α ^ (j + 1) * β ^ (j + 1) = 1 := by rw [← mul_pow, hm, one_pow]
    have e : (1 : ℂ) ^ (j + 1) + 1 ^ (j + 1) + 1 ^ (j + 1) + α ^ (j + 1) + α ^ (j + 1) + β ^ (j + 1) + β ^ (j + 1) +
        (α ^ 2) ^ (j + 1) + (β ^ 2) ^ (j + 1) = (((1 + c) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← hc]
      linear_combination (-2 : ℂ) * hmm
    rw [e]
    exact Complex.zero_le_real.2 (sq_nonneg _)

theorem coeff_G9_nonneg {α β : ℂ} {μ : ℝ} (hs : α + β = (μ : ℂ)) (hm : α * β = 1) (k : ℕ) :
    0 ≤ coeff k (G9 α β) := by
  refine coeff_nonneg_of_ld ?_ ?_ (coeff_S9_nonneg hs hm) (ld_G9 α β) k
  · simp [G9, geo, coeff_zero_eq_constantCoeff_apply]
  · simp [S9, lterm]

/-! ## 3. The local factors -/

/-- A sequence with `c₀ = 1`, `c₁ = B`, `c_{k+2} = B c_{k+1} − c_k` has `(1 − BX + X²) ∑ c_k X^k = 1`. -/
theorem rec2_mul {c : ℕ → ℂ} {B : ℂ} (h0 : c 0 = 1) (h1 : c 1 = B) (hr : ∀ k, c (k + 2) = B * c (k + 1) - c k) :
    (1 - C B * X + X ^ 2) * PowerSeries.mk c = 1 := by
  ext n
  rcases n with _ | _ | n
  · simp [h0, sub_mul, add_mul, pow_two, mul_assoc]
  · simp [sub_mul, add_mul, pow_two, mul_assoc, coeff_succ_X_mul, coeff_C_mul, h0, h1]
  · simp [sub_mul, add_mul, pow_two, mul_assoc, coeff_succ_X_mul, coeff_C_mul, hr]

/-- A sequence with `c₀ = 1`, `c₁ = e + 1`, `c₂ = e c₁ − e c₀`, `c_{k+3} = e(c_{k+2} − c_{k+1}) + c_k` has
`(1 − eX + eX² − X³) ∑ c_k X^k = 1 + X`. -/
theorem rec3_mul {c : ℕ → ℂ} {e : ℂ} (h0 : c 0 = 1) (h1 : c 1 = e + 1) (h2 : c 2 = e * c 1 - e * c 0)
    (hr : ∀ k, c (k + 3) = e * (c (k + 2) - c (k + 1)) + c k) :
    (1 - C e * X + C e * X ^ 2 - X ^ 3) * PowerSeries.mk c = 1 + X := by
  ext n
  rcases n with _ | _ | _ | n
  · simp [h0, sub_mul, add_mul, pow_succ, mul_assoc]
  · simp [sub_mul, add_mul, pow_succ, mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_X, h0, h1]
  · simp [sub_mul, add_mul, pow_succ, mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_X, h0, h1, h2]
  · simp only [sub_mul, add_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_sub, map_add, coeff_succ_X_mul,
      coeff_C_mul, coeff_mk, coeff_one]
    rw [hr]
    simp [coeff_X]
    ring

/-- A sequence with `q₀ = 1`, `q₁ = 0`, `q_{k+2} = q_k` has `(1 − X²) ∑ q_k X^k = 1`. -/
theorem recQ_mul {q : ℕ → ℂ} (h0 : q 0 = 1) (h1 : q 1 = 0) (hr : ∀ k, q (k + 2) = q k) :
    (1 - X ^ 2) * PowerSeries.mk q = 1 := by
  ext n
  rcases n with _ | _ | n
  · simp [h0, sub_mul, pow_two, mul_assoc]
  · simp [sub_mul, pow_two, mul_assoc, coeff_succ_X_mul, h1]
  · simp [sub_mul, pow_two, mul_assoc, coeff_succ_X_mul, hr]

theorem factor2 {α β B : ℂ} (hs : α + β = B) (hm : α * β = 1) :
    (1 - C B * X + X ^ 2 : PowerSeries ℂ) = (1 - C α * X) * (1 - C β * X) := by
  have e1 : C α + C β = (C B : PowerSeries ℂ) := by rw [← map_add, hs]
  have e2 : C α * C β = (1 : PowerSeries ℂ) := by rw [← map_mul, hm, map_one]
  linear_combination (X : PowerSeries ℂ) * e1 - (X : PowerSeries ℂ) ^ 2 * e2

theorem factor3 {α β B : ℂ} (hs : α + β = B) (hm : α * β = 1) :
    (1 - C (B ^ 2 - 1) * X + C (B ^ 2 - 1) * X ^ 2 - X ^ 3 : PowerSeries ℂ) =
      (1 - X) * (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) := by
  have e1 : C (α ^ 2) + C (β ^ 2) = (C (B ^ 2 - 1) : PowerSeries ℂ) - 1 := by
    rw [← map_add, ← map_one C, ← map_sub, ← hs]
    congr 1
    linear_combination (-2 : ℂ) * hm
  have e2 : C (α ^ 2) * C (β ^ 2) = (1 : PowerSeries ℂ) := by
    rw [← map_mul, ← mul_pow, hm, one_pow, map_one]
  linear_combination ((X : PowerSeries ℂ) - X ^ 2) * e1 + (X ^ 3 - X ^ 2) * e2

/-! ## 4. Arithmetic functions along a prime's powers -/

/-- `∑_k f(p^k) X^k`. -/
noncomputable def pps (f : ArithmeticFunction ℂ) (p : ℕ) : PowerSeries ℂ := PowerSeries.mk fun k => f (p ^ k)

/-- Dirichlet convolution along a prime's powers is the product of power series. -/
theorem pps_mul (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) : pps (f * g) p = pps f p * pps g p := by
  ext k
  rw [pps, coeff_mk, coeff_mul, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.sum_divisors_prime_pow hp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [pps, coeff_mk]
  rw [Nat.pow_div hik hp.pos]

theorem toAF_apply_pow {f : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (k : ℕ) : toArithmeticFunction f (p ^ k) = f (p ^ k) := by
  simp [toArithmeticFunction, hp.ne_zero]

theorem pps_toAF (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : pps (toArithmeticFunction f) p = PowerSeries.mk fun k => f (p ^ k) := by
  ext k
  simp only [pps, coeff_mk]
  exact toAF_apply_pow hp k

theorem isMultiplicative_toAF {f : ℕ → ℂ} (h1 : f 1 = 1) (hm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) :
    (toArithmeticFunction f).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m} {n} hm0 hn0 hmn => ?_⟩
  · simp [toArithmeticFunction, h1]
  · simp [toArithmeticFunction, hm0, hn0, hm m n hmn]

/-! ## 5. The squares -/

/-- The indicator of the squares, the coefficients of `ζ(2u)`. -/
noncomputable def sqInd : ℕ → ℂ := Set.indicator (Set.range fun m : ℕ => m ^ 2) fun _ => 1

theorem mem_sq_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : p ^ k ∈ Set.range (fun m : ℕ => m ^ 2) ↔ Even k := by
  constructor
  · rintro ⟨m, hm⟩
    have h := congrArg (fun n => n.factorization p) hm
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at h
    exact ⟨m.factorization p, by omega⟩
  · rintro ⟨j, rfl⟩
    exact ⟨p ^ j, by ring⟩

theorem sqInd_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : sqInd (p ^ k) = if Even k then 1 else 0 := by
  by_cases hk : Even k
  · rw [if_pos hk, sqInd, Set.indicator_of_mem ((mem_sq_prime_pow hp k).2 hk)]
  · rw [if_neg hk, sqInd, Set.indicator_of_notMem (mt (mem_sq_prime_pow hp k).1 hk)]

theorem sq_of_coprime_mul {m n d : ℕ} (hmn : Nat.Coprime m n) (h : m * n = d ^ 2) : ∃ a : ℕ, m = a ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hmn) h

theorem sqInd_mul (m n : ℕ) (hmn : Nat.Coprime m n) : sqInd (m * n) = sqInd m * sqInd n := by
  by_cases hm : m ∈ Set.range (fun m : ℕ => m ^ 2)
  · by_cases hn : n ∈ Set.range (fun m : ℕ => m ^ 2)
    · obtain ⟨a, rfl⟩ := hm
      obtain ⟨c, rfl⟩ := hn
      have : a ^ 2 * c ^ 2 ∈ Set.range (fun m : ℕ => m ^ 2) := ⟨a * c, by ring⟩
      simp only [sqInd]
      rw [Set.indicator_of_mem this, Set.indicator_of_mem (show a ^ 2 ∈ Set.range (fun m : ℕ => m ^ 2) from ⟨a, rfl⟩),
        Set.indicator_of_mem (show c ^ 2 ∈ Set.range (fun m : ℕ => m ^ 2) from ⟨c, rfl⟩), mul_one]
    · have : m * n ∉ Set.range (fun m : ℕ => m ^ 2) := by
        rintro ⟨d, hd⟩
        obtain ⟨a, ha⟩ := sq_of_coprime_mul hmn.symm (by rw [mul_comm]; exact hd.symm)
        exact hn ⟨a, ha.symm⟩
      simp only [sqInd]
      rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hn, mul_zero]
  · have : m * n ∉ Set.range (fun m : ℕ => m ^ 2) := by
      rintro ⟨d, hd⟩
      obtain ⟨a, ha⟩ := sq_of_coprime_mul hmn hd.symm
      exact hm ⟨a, ha.symm⟩
    simp only [sqInd]
    rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hm, zero_mul]

/-- `∑_{m ≥ 1} m^{−2u} = ζ(2u)`. -/
theorem LSeries_sqInd {u : ℂ} (hu : 1 / 2 < u.re) : LSeries sqInd u = riemannZeta (2 * u) := by
  have h2u : 1 < (2 * u).re := by simp; linarith
  have h2u0 : (2 * u) ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h2u; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow h2u, LSeries]
  have hinj : Function.Injective fun m : ℕ => m ^ 2 := Nat.pow_left_injective two_ne_zero
  have hsupp : Function.support (LSeries.term sqInd u) ⊆ Set.range fun m : ℕ => m ^ 2 := by
    intro n hn
    by_contra hns
    apply hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, sqInd, Set.indicator_of_notMem hns, zero_div]
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Complex.zero_cpow h2u0]
  · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
    rw [LSeries.term_of_ne_zero hm2, sqInd, Set.indicator_of_mem (show m ^ 2 ∈ Set.range (fun m : ℕ => m ^ 2) from ⟨m, rfl⟩),
      Nat.cast_pow]
    congr 1
    rw [← Complex.natCast_cpow_natCast_mul]
    norm_num

theorem LSeriesSummable_sqInd {u : ℂ} (hu : 1 < u.re) : LSeriesSummable sqInd u := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 1) hu ⟨1, fun n _ => ?_⟩
  simp only [sub_self, Real.rpow_zero, mul_one]
  by_cases h : n ∈ Set.range (fun m : ℕ => m ^ 2)
  · simp [sqInd, Set.indicator_of_mem h]
  · simp [sqInd, Set.indicator_of_notMem h]

/-! ## 6. The coefficients -/

theorem lseries_eq_tsum {f : ℕ → ℂ} (hf0 : f 0 = 0) (u : ℂ) : LSeries f u = ∑' n : ℕ, f n * (n : ℂ) ^ (-u) := by
  rw [LSeries]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf0]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]

theorem lsummable_of {f : ℕ → ℂ} (hf0 : f 0 = 0) {σ : ℝ} (h : Summable fun n : ℕ => ‖f n‖ * (n : ℝ) ^ (-σ)) :
    LSeriesSummable f σ := by
  refine Summable.of_norm (h.congr fun n => ?_)
  rw [LSeries.norm_term_eq, Complex.ofReal_re]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf0]
  · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- The arithmetic function `1 ⋆ b ⋆ b ⋆ 1_{squares} ⋆ b²`. -/
noncomputable def landauF (b : ℕ → ℂ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun _ => (1 : ℂ)) * toArithmeticFunction b * toArithmeticFunction b *
    toArithmeticFunction sqInd * toArithmeticFunction (fun n => b n ^ 2)

/-- **The power series of `a` at a prime is `∏ (1 − rX)⁻¹` over the nine roots.** -/
theorem pps_landau {b : ℕ → ℂ} (hHR : HeckeRec b) {p : ℕ} (hp : p.Prime) {α β : ℂ} (hs : α + β = b p)
    (hm : α * β = 1) : pps (landauF b) p = G9 α β := by
  have hpp : ∀ k, b (p ^ k) = b (p ^ k) := fun _ => rfl
  -- the five factors
  have h1 : pps (toArithmeticFunction (fun _ => (1 : ℂ))) p = geo 1 := by
    rw [pps_toAF _ hp]
    ext k
    simp [geo]
  have hB : (1 - C (b p) * X + X ^ 2) * pps (toArithmeticFunction b) p = 1 := by
    rw [pps_toAF _ hp]
    refine rec2_mul (by simp [hHR.one]) (by simp) fun k => hHR.pow_two_step hp k
  have hQ : (1 - X ^ 2) * pps (toArithmeticFunction sqInd) p = 1 := by
    rw [pps_toAF _ hp]
    refine recQ_mul ?_ ?_ fun k => ?_
    · show sqInd (p ^ 0) = 1
      rw [sqInd_prime_pow hp]; simp
    · show sqInd (p ^ 1) = 0
      rw [sqInd_prime_pow hp]; simp
    · show sqInd (p ^ (k + 2)) = sqInd (p ^ k)
      rw [sqInd_prime_pow hp, sqInd_prime_pow hp]
      simp [Nat.even_add]
  have hb2 : b (p ^ 2) = b p * b p - 1 := by
    have := hHR.pow_two_step hp 0
    simpa [hHR.one] using this
  have hS : (1 - C (b p ^ 2 - 1) * X + C (b p ^ 2 - 1) * X ^ 2 - X ^ 3) *
      pps (toArithmeticFunction fun n => b n ^ 2) p = 1 + X := by
    rw [pps_toAF _ hp]
    refine rec3_mul (by simp [hHR.one]) (by simp) ?_ fun k => ?_
    · simp only [hb2, pow_one, pow_zero, hHR.one]
      ring
    · exact hHR.sq_pow_three_step hp k
  -- the inverses
  have g1 : (1 - X) * geo 1 = 1 := by simpa using one_sub_mul_geo 1
  have eB : pps (toArithmeticFunction b) p = geo α * geo β := by
    refine eq_of_mul_eq_one hB ?_
    rw [factor2 hs hm]
    calc (1 - C α * X) * (1 - C β * X) * (geo α * geo β) = ((1 - C α * X) * geo α) * ((1 - C β * X) * geo β) := by ring
      _ = 1 := by rw [one_sub_mul_geo, one_sub_mul_geo, one_mul]
  have eQS : pps (toArithmeticFunction sqInd) p * pps (toArithmeticFunction fun n => b n ^ 2) p =
      geo 1 * geo 1 * geo (α ^ 2) * geo (β ^ 2) := by
    refine eq_of_mul_eq_one (u := (1 - X) * (1 - C (b p ^ 2 - 1) * X + C (b p ^ 2 - 1) * X ^ 2 - X ^ 3)) ?_ ?_
    · calc (1 - X) * (1 - C (b p ^ 2 - 1) * X + C (b p ^ 2 - 1) * X ^ 2 - X ^ 3) *
            (pps (toArithmeticFunction sqInd) p * pps (toArithmeticFunction fun n => b n ^ 2) p)
          = (1 - X) * pps (toArithmeticFunction sqInd) p *
            ((1 - C (b p ^ 2 - 1) * X + C (b p ^ 2 - 1) * X ^ 2 - X ^ 3) *
              pps (toArithmeticFunction fun n => b n ^ 2) p) := by ring
        _ = (1 - X ^ 2) * pps (toArithmeticFunction sqInd) p := by rw [hS]; ring
        _ = 1 := hQ
    · rw [factor3 hs hm]
      calc (1 - X) * ((1 - X) * (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X)) * (geo 1 * geo 1 * geo (α ^ 2) * geo (β ^ 2))
          = ((1 - X) * geo 1) * ((1 - X) * geo 1) * ((1 - C (α ^ 2) * X) * geo (α ^ 2)) *
            ((1 - C (β ^ 2) * X) * geo (β ^ 2)) := by ring
        _ = 1 := by rw [g1, one_sub_mul_geo, one_sub_mul_geo]; ring
  rw [landauF, pps_mul _ _ hp, pps_mul _ _ hp, pps_mul _ _ hp, pps_mul _ _ hp, h1, eB]
  calc geo 1 * (geo α * geo β) * (geo α * geo β) * pps (toArithmeticFunction sqInd) p *
        pps (toArithmeticFunction fun n => b n ^ 2) p
      = geo 1 * (geo α * geo β) * (geo α * geo β) * (pps (toArithmeticFunction sqInd) p *
        pps (toArithmeticFunction fun n => b n ^ 2) p) := by ring
    _ = G9 α β := by rw [eQS, G9]; ring

/-- **The coefficients of Landau's series.** For `b` with Hecke's recursion, `b(0) = 0`, `b(p)` real, and
`∑ |b(n)| n^{−σ}`, `∑ |b(n)|² n^{−σ}` convergent for `σ > 1`, there is `a ≥ 0` with `a(1) = 1 > 0`, abscissa of absolute
convergence `≤ 1`, and `L(a, σ) = ζ(σ) L(σ)² ζ(2σ) ∑ b(n)² n^{−σ}` for real `σ > 1`. -/
theorem exists_landau_coeffs {b : ℕ → ℂ} (hHR : HeckeRec b) (hb0 : b 0 = 0) (hre : ∀ p : ℕ, p.Prime → (b p).im = 0)
    (hs1 : ∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-σ))
    (hs2 : ∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    ∃ a : ℕ → ℂ, 0 ≤ a ∧ 0 < a 1 ∧ LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) ∧
      ∀ σ : ℝ, 1 < σ → LSeries a σ = riemannZeta σ * (∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ))) ^ 2 *
        (riemannZeta (2 * σ) * ∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ))) := by
  set F := landauF b with hFdef
  have m1 : (toArithmeticFunction (fun _ => (1 : ℂ))).IsMultiplicative :=
    isMultiplicative_toAF rfl fun _ _ _ => (mul_one 1).symm
  have mb : (toArithmeticFunction b).IsMultiplicative := isMultiplicative_toAF hHR.one hHR.mul
  have mQ : (toArithmeticFunction sqInd).IsMultiplicative := by
    refine isMultiplicative_toAF ?_ sqInd_mul
    rw [sqInd, Set.indicator_of_mem (show 1 ∈ Set.range (fun m : ℕ => m ^ 2) from ⟨1, rfl⟩)]
  have mS : (toArithmeticFunction fun n => b n ^ 2).IsMultiplicative :=
    isMultiplicative_toAF (by simp [hHR.one]) fun m n h => by rw [hHR.mul m n h, mul_pow]
  have hF : F.IsMultiplicative := (((m1.mul mb).mul mb).mul mQ).mul mS
  refine ⟨fun n => F n, fun n => ?_, ?_, ?_, fun σ hσ => ?_⟩
  · -- nonnegativity
    show 0 ≤ F n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [hF.multiplicative_factorization F hn, Finsupp.prod]
    refine Finset.prod_nonneg fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    obtain ⟨α, β, hs, hm⟩ := exists_satake (b p).re
    have hbp : b p = ((b p).re : ℂ) := Complex.ext (by simp) (by simp [hre p hpp])
    have hpk : F (p ^ n.factorization p) = coeff (n.factorization p) (pps F p) := by simp [pps]
    rw [hpk, hFdef, pps_landau hHR hpp (hs.trans hbp.symm) hm]
    exact coeff_G9_nonneg hs hm _
  · show 0 < F 1
    rw [hF.map_one]
    exact zero_lt_one
  · -- the abscissa
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    have s1 : LSeriesSummable (fun n => toArithmeticFunction (fun _ => (1 : ℂ)) n) y :=
      (LSeriesSummable_congr (g := 1) _ fun {n} hn => by simp [toArithmeticFunction, hn]).2
        (LSeriesSummable_one_iff.2 (by simpa using hy))
    have sb : LSeriesSummable (fun n => toArithmeticFunction b n) y :=
      (LSeriesSummable_congr (g := b) _ fun {n} hn => by simp [toArithmeticFunction, hn]).2 (lsummable_of hb0 (hs1 y hy))
    have sQ : LSeriesSummable (fun n => toArithmeticFunction sqInd n) y :=
      (LSeriesSummable_congr (g := sqInd) _ fun {n} hn => by simp [toArithmeticFunction, hn]).2
        (LSeriesSummable_sqInd (by simpa using hy))
    have sS : LSeriesSummable (fun n => toArithmeticFunction (fun n => b n ^ 2) n) y :=
      (LSeriesSummable_congr (g := fun n => b n ^ 2) _ fun {n} hn => by simp [toArithmeticFunction, hn]).2
        (lsummable_of (by simp [hb0]) (by simpa only [norm_pow] using hs2 y hy))
    exact ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul s1 sb) sb) sQ) sS
  · -- the value
    have hσ' : 1 < (σ : ℂ).re := by simpa using hσ
    have s1 : LSeriesSummable (fun n => toArithmeticFunction (fun _ => (1 : ℂ)) n) σ :=
      (LSeriesSummable_congr (g := 1) _ fun {n} hn => by simp [toArithmeticFunction, hn]).2 (LSeriesSummable_one_iff.2 hσ')
    have sb : LSeriesSummable (fun n => toArithmeticFunction b n) σ :=
      (LSeriesSummable_congr (g := b) _ fun {n} hn => by simp [toArithmeticFunction, hn]).2 (lsummable_of hb0 (hs1 σ hσ))
    have sQ : LSeriesSummable (fun n => toArithmeticFunction sqInd n) σ :=
      (LSeriesSummable_congr (g := sqInd) _ fun {n} hn => by simp [toArithmeticFunction, hn]).2 (LSeriesSummable_sqInd hσ')
    have sS : LSeriesSummable (fun n => toArithmeticFunction (fun n => b n ^ 2) n) σ :=
      (LSeriesSummable_congr (g := fun n => b n ^ 2) _ fun {n} hn => by simp [toArithmeticFunction, hn]).2
        (lsummable_of (by simp [hb0]) (by simpa only [norm_pow] using hs2 σ hσ))
    show LSeries (fun n => F n) σ = _
    rw [hFdef, landauF, ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul s1 sb) sb) sQ) sS,
      ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul s1 sb) sb) sQ,
      ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul s1 sb) sb,
      ArithmeticFunction.LSeries_mul' s1 sb]
    have e1 : LSeries (fun n => toArithmeticFunction (fun _ => (1 : ℂ)) n) σ = riemannZeta σ := by
      rw [LSeries_congr (g := 1) (fun {n} hn => by simp [toArithmeticFunction, hn]), LSeries_one_eq_riemannZeta hσ']
    have eb : LSeries (fun n => toArithmeticFunction b n) σ = ∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ)) := by
      rw [LSeries_congr (g := b) (fun {n} hn => by simp [toArithmeticFunction, hn]), lseries_eq_tsum hb0]
    have eQ : LSeries (fun n => toArithmeticFunction sqInd n) σ = riemannZeta (2 * σ) := by
      rw [LSeries_congr (g := sqInd) (fun {n} hn => by simp [toArithmeticFunction, hn]),
        LSeries_sqInd (by linarith)]
    have eS : LSeries (fun n => toArithmeticFunction (fun n => b n ^ 2) n) σ =
        ∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) := by
      rw [LSeries_congr (g := fun n => b n ^ 2) (fun {n} hn => by simp [toArithmeticFunction, hn]),
        lseries_eq_tsum (by simp [hb0])]
    rw [e1, eb, eQ, eS]
    ring

end RH.GravityLaw.WaveRamanujan
