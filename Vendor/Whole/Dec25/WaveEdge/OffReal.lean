import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.ZeroFree
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Zeros
import Vendor.Whole.Dec22.HartnollAdelic.WaveSymSq
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# No zero on the edge of the strip, off the real point

For an odd Hecke wave, `Λ(w) = mellin (gx ψ) w` has no zero on `Re w = 3/2` with `Im w ≠ 0`
(`lambda_ne_zero_edge_of_im_ne`). In the variable `u = w − ½` of the wave's Dirichlet series `L(u) = ∑ b(n) n^{−u}` this is
`L(1 + it) ≠ 0` for `t ≠ 0`.

What was in the tree, used here by name: the Euler product of `L` on `Re u > 1` and `Λ(w) = G(w) L(w − ½)` on `Re w > 3/2`
(`HeckeWave.euler_one`); the Euler product of `∑ b(n)² n^{−σ}` (`HeckeRec.sq_hasProd_of_summable`); its simple pole at `σ = 1`
(`HeckeWave.rankin_pole`); the Satake pair of a prime with `|α|, |β| ≤ √p` (`exists_satake`, `symTrivial_one`); `Λ` entire
(`wave_L_inputs`); Mathlib's Euler product and residue of `ζ`.

The proof is Hadamard's and de la Vallée Poussin's, with the Rankin–Selberg series in the place of `ζ`. With
`c_k = α^k + β^k` (real) and `θ = t log p`, `0 ≤ 2 (c_k + cos kθ)² = 2 c_k² + 4 c_k cos kθ + 1 + cos 2kθ`, so for `σ > 1`

  `1 ≤ |ζ(2σ)|² · (∑ b(n)² n^{−σ})² · |L(σ + it)|⁴ · ζ(σ) · |ζ(σ + 2it)|`  (`edge_euler_ineq`).

As `σ → 1⁺` the right side has a pole of order `2 + 1 = 3` from the Rankin–Selberg series and `ζ(σ)`, and `ζ(σ + 2it)` stays
bounded because `t ≠ 0`. A zero of `L` at `1 + it` gives a zero of order `4`, and the right side tends to `0`.

What is not here: the real point `w = 3/2` (`t = 0`). There `ζ(σ + 2it)` is `ζ(σ)` and the orders are `4` and `4`: the
inequality does not decide it.

On the proof path: `RH.GravityLaw.Root.WaveEdge`, one of the open inputs of Root I, off its real point.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex Filter Topology

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. One prime -/

/-- The power sums of a Satake pair with real trace are real. -/
theorem satake_pow_im {α β : ℂ} {μ : ℝ} (hs : α + β = (μ : ℂ)) (hm : α * β = 1) (k : ℕ) :
    (α ^ k + β ^ k).im = 0 := by
  have key : ∀ k : ℕ, (α ^ k + β ^ k).im = 0 ∧ (α ^ (k + 1) + β ^ (k + 1)).im = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [zero_add, pow_one, pow_one, hs, Complex.ofReal_im]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : α ^ (k + 1 + 1) + β ^ (k + 1 + 1) =
          (μ : ℂ) * (α ^ (k + 1) + β ^ (k + 1)) - (α ^ k + β ^ k) := by
        rw [← hs]
        linear_combination (-(α ^ k + β ^ k)) * hm
      rw [e, Complex.sub_im, Complex.im_ofReal_mul, ih.2, ih.1, mul_zero, sub_zero]
  exact (key k).1

/-- `|1 − v|⁻¹ = exp(Re(−log(1 − v)))` for `|v| < 1`. -/
theorem norm_inv_one_sub_eq_exp {v : ℂ} (hv : ‖v‖ < 1) :
    ‖(1 - v)⁻¹‖ = Real.exp (-Complex.log (1 - v)).re := by
  have h1 : 1 - v ≠ 0 := by
    intro h
    have hv1 : v = 1 := by linear_combination -h
    rw [hv1, norm_one] at hv
    exact lt_irrefl _ hv
  rw [← Complex.norm_exp, Complex.exp_neg, Complex.exp_log h1]

/-- **The inequality of one prime, in logarithms**: `∑_k (X^k/k) · 2 (c_k + Re u^k)² ≥ 0`. -/
theorem local_log_nonneg {α β u : ℂ} {μ X : ℝ} (hs : α + β = (μ : ℂ)) (hm : α * β = 1) (hu : ‖u‖ = 1)
    (hX0 : 0 ≤ X) (n1 : ‖(X : ℂ)‖ < 1) (n2 : ‖α ^ 2 * (X : ℂ)‖ < 1) (n3 : ‖β ^ 2 * (X : ℂ)‖ < 1)
    (n4 : ‖α * ((X : ℂ) * u)‖ < 1) (n5 : ‖β * ((X : ℂ) * u)‖ < 1) (n6 : ‖(X : ℂ) * u ^ 2‖ < 1) :
    0 ≤ 5 * (-Complex.log (1 - (X : ℂ))).re + 2 * (-Complex.log (1 - α ^ 2 * (X : ℂ))).re +
      2 * (-Complex.log (1 - β ^ 2 * (X : ℂ))).re + 4 * (-Complex.log (1 - α * ((X : ℂ) * u))).re +
      4 * (-Complex.log (1 - β * ((X : ℂ) * u))).re + (-Complex.log (1 - (X : ℂ) * u ^ 2)).re := by
  have H := ((((((Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log n1)).mul_left 5).add
    ((Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log n2)).mul_left 2)).add
    ((Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log n3)).mul_left 2)).add
    ((Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log n4)).mul_left 4)).add
    ((Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log n5)).mul_left 4)).add
    (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log n6))
  rw [← H.tsum_eq]
  refine tsum_nonneg fun n => ?_
  simp only [Complex.div_natCast_re]
  have hzim : (α ^ n + β ^ n).im = 0 := satake_pow_im hs hm n
  obtain ⟨c, hzc⟩ : ∃ c : ℝ, α ^ n + β ^ n = (c : ℂ) :=
    ⟨(α ^ n + β ^ n).re, Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hzim)⟩
  have hmn : α ^ n * β ^ n = 1 := by rw [← mul_pow, hm, one_pow]
  have hvn : (u ^ n).re * (u ^ n).re + (u ^ n).im * (u ^ n).im = 1 := by
    have h1 : ‖u ^ n‖ = 1 := by rw [norm_pow, hu, one_pow]
    have h2 := Complex.sq_norm (u ^ n)
    rw [h1, one_pow, Complex.normSq_apply] at h2
    linarith
  have e1 : (((X : ℂ)) ^ n).re = X ^ n := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have c2 : (α ^ 2 * (X : ℂ)) ^ n + (β ^ 2 * (X : ℂ)) ^ n = (((c ^ 2 - 2) * X ^ n : ℝ) : ℂ) := by
    push_cast
    rw [← hzc]
    linear_combination (-2 * (X : ℂ) ^ n) * hmn
  have e2 : ((α ^ 2 * (X : ℂ)) ^ n).re + ((β ^ 2 * (X : ℂ)) ^ n).re = (c ^ 2 - 2) * X ^ n := by
    rw [← Complex.add_re, c2, Complex.ofReal_re]
  have c4 : (α * ((X : ℂ) * u)) ^ n + (β * ((X : ℂ) * u)) ^ n = ((c * X ^ n : ℝ) : ℂ) * u ^ n := by
    push_cast
    rw [← hzc]
    ring
  have e4 : ((α * ((X : ℂ) * u)) ^ n).re + ((β * ((X : ℂ) * u)) ^ n).re = c * X ^ n * (u ^ n).re := by
    rw [← Complex.add_re, c4, Complex.re_ofReal_mul]
  have c6 : ((X : ℂ) * u ^ 2) ^ n = ((X ^ n : ℝ) : ℂ) * (u ^ n * u ^ n) := by
    push_cast
    ring
  have e6 : (((X : ℂ) * u ^ 2) ^ n).re = X ^ n * (2 * (u ^ n).re ^ 2 - 1) := by
    rw [c6, Complex.re_ofReal_mul, Complex.mul_re]
    have : (u ^ n).re * (u ^ n).re - (u ^ n).im * (u ^ n).im = 2 * (u ^ n).re ^ 2 - 1 := by nlinarith [hvn]
    rw [this]
  have hsum : 5 * (((X : ℂ)) ^ n).re + 2 * (((α ^ 2 * (X : ℂ)) ^ n).re + ((β ^ 2 * (X : ℂ)) ^ n).re) +
      4 * (((α * ((X : ℂ) * u)) ^ n).re + ((β * ((X : ℂ) * u)) ^ n).re) + (((X : ℂ) * u ^ 2) ^ n).re =
      2 * X ^ n * (c + (u ^ n).re) ^ 2 := by
    rw [e1, e2, e4, e6]
    ring
  have hnn : 0 ≤ (5 * (((X : ℂ)) ^ n).re + 2 * (((α ^ 2 * (X : ℂ)) ^ n).re + ((β ^ 2 * (X : ℂ)) ^ n).re) +
      4 * (((α * ((X : ℂ) * u)) ^ n).re + ((β * ((X : ℂ) * u)) ^ n).re) + (((X : ℂ) * u ^ 2) ^ n).re) / (n : ℝ) := by
    rw [hsum]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hX0 n)) (sq_nonneg _)) (Nat.cast_nonneg n)
  refine le_of_le_of_eq hnn ?_
  ring

/-- **The inequality of one prime, in norms.** -/
theorem local_norm_ge_one {α β u : ℂ} {μ X : ℝ} (hs : α + β = (μ : ℂ)) (hm : α * β = 1) (hu : ‖u‖ = 1)
    (hX0 : 0 ≤ X) (hX1 : X < 1) (hα1 : ‖α‖ * X < 1) (hβ1 : ‖β‖ * X < 1)
    (hα2 : ‖α‖ ^ 2 * X < 1) (hβ2 : ‖β‖ ^ 2 * X < 1) :
    1 ≤ ‖(1 - (X : ℂ))⁻¹‖ ^ 5 * ‖(1 - α ^ 2 * (X : ℂ))⁻¹‖ ^ 2 * ‖(1 - β ^ 2 * (X : ℂ))⁻¹‖ ^ 2 *
      ‖(1 - α * ((X : ℂ) * u))⁻¹‖ ^ 4 * ‖(1 - β * ((X : ℂ) * u))⁻¹‖ ^ 4 * ‖(1 - (X : ℂ) * u ^ 2)⁻¹‖ := by
  have hXn : ‖(X : ℂ)‖ = X := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
  have n1 : ‖(X : ℂ)‖ < 1 := by rw [hXn]; exact hX1
  have n2 : ‖α ^ 2 * (X : ℂ)‖ < 1 := by rw [norm_mul, norm_pow, hXn]; exact hα2
  have n3 : ‖β ^ 2 * (X : ℂ)‖ < 1 := by rw [norm_mul, norm_pow, hXn]; exact hβ2
  have n4 : ‖α * ((X : ℂ) * u)‖ < 1 := by rw [norm_mul, norm_mul, hXn, hu, mul_one]; exact hα1
  have n5 : ‖β * ((X : ℂ) * u)‖ < 1 := by rw [norm_mul, norm_mul, hXn, hu, mul_one]; exact hβ1
  have n6 : ‖(X : ℂ) * u ^ 2‖ < 1 := by rw [norm_mul, norm_pow, hXn, hu, one_pow, mul_one]; exact hX1
  have hlog := local_log_nonneg hs hm hu hX0 n1 n2 n3 n4 n5 n6
  have e5 : ∀ x : ℝ, Real.exp (5 * x) = Real.exp x ^ 5 := fun x => by
    have := Real.exp_nat_mul x 5
    rwa [Nat.cast_ofNat] at this
  have e4 : ∀ x : ℝ, Real.exp (4 * x) = Real.exp x ^ 4 := fun x => by
    have := Real.exp_nat_mul x 4
    rwa [Nat.cast_ofNat] at this
  have e2 : ∀ x : ℝ, Real.exp (2 * x) = Real.exp x ^ 2 := fun x => by
    have := Real.exp_nat_mul x 2
    rwa [Nat.cast_ofNat] at this
  have hE := Real.one_le_exp hlog
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, e5, e2, e2, e4, e4] at hE
  rw [norm_inv_one_sub_eq_exp n1, norm_inv_one_sub_eq_exp n2, norm_inv_one_sub_eq_exp n3,
    norm_inv_one_sub_eq_exp n4, norm_inv_one_sub_eq_exp n5, norm_inv_one_sub_eq_exp n6]
  exact hE

/-- The algebra of one Euler factor: `1 − X² = (1 − X)(1 + X)` cancels `1 + X`. -/
theorem local_alg {a c d e f g k : ℂ} (hc : c ≠ 0) :
    ((a * c)⁻¹) ^ 2 * (c * (a * (d * e))⁻¹) ^ 2 * ((f * g)⁻¹) ^ 4 * a⁻¹ * k⁻¹ =
      (a⁻¹) ^ 5 * (d⁻¹) ^ 2 * (e⁻¹) ^ 2 * (f⁻¹) ^ 4 * (g⁻¹) ^ 4 * k⁻¹ := by
  have h1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination
    ((a⁻¹) ^ 5 * (d⁻¹) ^ 2 * (e⁻¹) ^ 2 * (f⁻¹) ^ 4 * (g⁻¹) ^ 4 * k⁻¹ * (c * c⁻¹ + 1)) * h1

/-- **The Euler factors at one prime**: the product of the factors of `ζ(2σ)²`, `(∑ b(n)² n^{−σ})²`, `L(σ + it)⁴`, `ζ(σ)`
and `ζ(σ + 2it)` at `p` has norm at least `1`, for `σ > 1`, a real `B = b(p)` and its Satake pair with `|α|, |β| ≤ √p`. -/
theorem local_factor_ge_one {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) {B α β : ℂ}
    (hs : α + β = B) (hm : α * β = 1) (hBim : B.im = 0) (hα : ‖α‖ ≤ √(p : ℝ)) (hβ : ‖β‖ ≤ √(p : ℝ)) :
    1 ≤ ‖(1 - (p : ℂ) ^ (-(2 * (σ : ℂ))))⁻¹ ^ 2 *
        ((1 + (p : ℂ) ^ (-(σ : ℂ))) *
          ((1 - (p : ℂ) ^ (-(σ : ℂ))) *
            (1 - (B ^ 2 - 2) * (p : ℂ) ^ (-(σ : ℂ)) + ((p : ℂ) ^ (-(σ : ℂ))) ^ 2))⁻¹) ^ 2 *
        (1 - B * (p : ℂ) ^ (-((σ : ℂ) + t * I)) + ((p : ℂ) ^ (-((σ : ℂ) + t * I))) ^ 2)⁻¹ ^ 4 *
        (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ * (1 - (p : ℂ) ^ (-((σ : ℂ) + 2 * t * I)))⁻¹‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hX0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg hp0.le _
  have hXc : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hp0.le, Complex.ofReal_natCast, Complex.ofReal_neg]
  have hu : ‖(p : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp
  have hy : (p : ℂ) ^ (-((σ : ℂ) + t * I)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) * (p : ℂ) ^ (-((t : ℂ) * I)) := by
    rw [← hXc, ← Complex.cpow_add _ _ hpc]
    congr 1
    ring
  have hz : (p : ℂ) ^ (-((σ : ℂ) + 2 * t * I)) =
      (((p : ℝ) ^ (-σ) : ℝ) : ℂ) * ((p : ℂ) ^ (-((t : ℂ) * I))) ^ 2 := by
    rw [← hXc, pow_two, ← Complex.cpow_add _ _ hpc, ← Complex.cpow_add _ _ hpc]
    congr 1
    ring
  have h2 : (p : ℂ) ^ (-(2 * (σ : ℂ))) = ((((p : ℝ) ^ (-σ) : ℝ) : ℂ)) ^ 2 := by
    rw [← hXc, pow_two, ← Complex.cpow_add _ _ hpc]
    congr 1
    ring
  -- the sizes
  have hlt : (p : ℝ) < (p : ℝ) ^ σ := by
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have := Real.rpow_lt_rpow_of_exponent_lt h1 hσ
    rwa [Real.rpow_one] at this
  have hpos : 0 < (p : ℝ) ^ σ := Real.rpow_pos_of_pos hp0 σ
  have hpX : (p : ℝ) * (p : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg hp0.le, ← div_eq_mul_inv, div_lt_one hpos]
    exact hlt
  have hsX : √(p : ℝ) * (p : ℝ) ^ (-σ) < 1 := sqrt_mul_rpow_neg_lt_one hp hσ
  have hsq : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hX1 : (p : ℝ) ^ (-σ) < 1 := by
    have : (p : ℝ) ^ (-σ) ≤ (p : ℝ) * (p : ℝ) ^ (-σ) := le_mul_of_one_le_left hX0 hp1
    exact lt_of_le_of_lt this hpX
  have hα1 : ‖α‖ * (p : ℝ) ^ (-σ) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα hX0) hsX
  have hβ1 : ‖β‖ * (p : ℝ) ^ (-σ) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hβ hX0) hsX
  have hα2 : ‖α‖ ^ 2 * (p : ℝ) ^ (-σ) < 1 := by
    have h1 : ‖α‖ ^ 2 ≤ √(p : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg α) hα 2
    rw [hsq] at h1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hX0) hpX
  have hβ2 : ‖β‖ ^ 2 * (p : ℝ) ^ (-σ) < 1 := by
    have h1 : ‖β‖ ^ 2 ≤ √(p : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg β) hβ 2
    rw [hsq] at h1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hX0) hpX
  have hB : B = ((B.re : ℝ) : ℂ) := Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hBim)
  have hs' : α + β = ((B.re : ℝ) : ℂ) := hs.trans hB
  have hmain := local_norm_ge_one hs' hm hu hX0 hX1 hα1 hβ1 hα2 hβ2
  have hc : (1 : ℂ) + (((p : ℝ) ^ (-σ) : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have h1 : ((1 : ℂ) + (((p : ℝ) ^ (-σ) : ℝ) : ℂ)).re = 1 + (p : ℝ) ^ (-σ) := by
      rw [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    rw [h0, Complex.zero_re] at h1
    linarith
  -- the factors
  rw [h2, hy, hz, hXc]
  generalize (((p : ℝ) ^ (-σ) : ℝ) : ℂ) = X at hmain hc ⊢
  generalize (p : ℂ) ^ (-((t : ℂ) * I)) = u at hmain ⊢
  have f3 : 1 - B * (X * u) + (X * u) ^ 2 = (1 - α * (X * u)) * (1 - β * (X * u)) := by
    linear_combination (X * u) * hs - (X * u) ^ 2 * hm
  have f2 : 1 - (B ^ 2 - 2) * X + X ^ 2 = (1 - α ^ 2 * X) * (1 - β ^ 2 * X) := by
    linear_combination (X * (α + β + B)) * hs + (-2 * X - X ^ 2 * (α * β + 1)) * hm
  have f1 : (1 : ℂ) - X ^ 2 = (1 - X) * (1 + X) := by ring
  rw [f3, f2, f1, local_alg (a := 1 - X) (c := 1 + X) hc]
  simp only [norm_mul, norm_pow]
  exact hmain

/-! ## 2. All the primes -/

/-- **The inequality of the Euler products.** For `σ > 1` and real `t`,
`1 ≤ |ζ(2σ)² · (∑ b(n)² n^{−σ})² · L(σ + it)⁴ · ζ(σ) · ζ(σ + 2it)|`. -/
theorem edge_euler_ineq {b : ℕ → ℂ} (hHR : HeckeRec b) (hb0 : b 0 = 0)
    (hprod : ∀ w : ℂ, 1 < w.re →
      HasProd (fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹)
        (∑' n : ℕ, b n * (n : ℂ) ^ (-w)))
    (hsq : ∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ))
    (hloc : ∀ p : ℕ, p.Prime → (b p).im = 0 ∧
      ∃ α β : ℂ, α + β = b p ∧ α * β = 1 ∧ ‖α‖ ≤ √(p : ℝ) ∧ ‖β‖ ≤ √(p : ℝ))
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖riemannZeta (2 * (σ : ℂ)) ^ 2 * (∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ))) ^ 2 *
        (∑' n : ℕ, b n * (n : ℂ) ^ (-((σ : ℂ) + t * I))) ^ 4 * riemannZeta σ *
        riemannZeta ((σ : ℂ) + 2 * t * I)‖ := by
  have h1 : 1 < (2 * (σ : ℂ)).re := by
    have : (2 * (σ : ℂ)).re = 2 * σ := by simp
    rw [this]
    linarith
  have h2 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h3 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h5 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  have H1 := (riemannZeta_eulerProduct_hasProd h1).pow 2
  have H2 := (hHR.sq_hasProd_of_summable hb0 h2 (by simpa using hsq σ hσ)).pow 2
  have H3 := (hprod _ h3).pow 4
  have H4 := riemannZeta_eulerProduct_hasProd h2
  have H5 := riemannZeta_eulerProduct_hasProd h5
  have H := ((((H1.mul H2).mul H3).mul H4).mul H5).norm
  unfold HasProd at H
  refine ge_of_tendsto' H fun S => ?_
  refine le_trans (by simp : (1 : ℝ) ≤ ∏ _p ∈ S, (1 : ℝ))
    (Finset.prod_le_prod (fun _ _ => zero_le_one) fun p _ => ?_)
  obtain ⟨hBim, α, β, hs, hm, hα, hβ⟩ := hloc p p.2
  exact local_factor_ge_one p.2 hσ t hs hm hBim hα hβ

/-! ## 3. The factor between `Λ` and the Dirichlet series -/

/-- The factor between `Λ` and the wave's Dirichlet series: `Λ(z) = edgeG s C₁ z · L(z − ½)` on `Re z > 3/2`. -/
noncomputable def edgeG (s C₁ z : ℂ) : ℂ :=
  4 * (Real.pi : ℂ) * I * C₁ * ((2 * Real.pi : ℝ) : ℂ) ^ (-(z + 1 / 2)) * besselMellin (s - 1 / 2) (z + 1 / 2)

theorem edgeG_ne_zero {s C₁ z : ℂ} (hν : (s - 1 / 2).re = 0) (hC1 : C₁ ≠ 0) (hz : -1 / 2 < z.re) :
    edgeG s C₁ z ≠ 0 := by
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hc : ((2 * Real.pi : ℝ) : ℂ) ^ (-(z + 1 / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, -⟩
    exact (Complex.ofReal_ne_zero.2 (by positivity : (2 * Real.pi : ℝ) ≠ 0)) h0
  have hM : besselMellin (s - 1 / 2) (z + 1 / 2) ≠ 0 := by
    unfold besselMellin
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos ?_)) (Complex.Gamma_ne_zero_of_re_pos ?_)
    · rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h0, -⟩
      exact two_ne_zero h0
    · simp only [Complex.div_ofNat_re, Complex.add_re] at hν ⊢
      rw [hν]
      norm_num
      linarith
    · simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.add_re] at hν ⊢
      rw [hν]
      norm_num
      linarith
  unfold edgeG
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hpi) I_ne_zero)
    hC1) hc) hM

theorem continuousAt_edgeG {s C₁ z : ℂ} (hν : (s - 1 / 2).re = 0) (hz : -1 / 2 < z.re) :
    ContinuousAt (edgeG s C₁) z := by
  have hG : ∀ a : ℂ, 0 < a.re → ContinuousAt Complex.Gamma a := fun a ha =>
    (Complex.differentiableAt_Gamma a fun m hm => by
      have := congrArg Complex.re hm
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
  have h1 : ContinuousAt (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (-(z + 1 / 2))) z :=
    ContinuousAt.const_cpow (by fun_prop : Continuous fun z : ℂ => -(z + 1 / 2)).continuousAt
      (Or.inl (Complex.ofReal_ne_zero.2 (by positivity)))
  have h2 : ContinuousAt (fun z : ℂ => (2 : ℂ) ^ (z + 1 / 2 - 1)) z :=
    ContinuousAt.const_cpow (by fun_prop : Continuous fun z : ℂ => z + 1 / 2 - 1).continuousAt (Or.inl two_ne_zero)
  have p3 : 0 < ((z + 1 / 2 + (s - 1 / 2)) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re] at hν ⊢
    rw [hν]
    norm_num
    linarith
  have p4 : 0 < ((z + 1 / 2 - (s - 1 / 2)) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.add_re] at hν ⊢
    rw [hν]
    norm_num
    linarith
  have h3 : ContinuousAt (fun z : ℂ => Complex.Gamma ((z + 1 / 2 + (s - 1 / 2)) / 2)) z :=
    ContinuousAt.comp (g := Complex.Gamma) (f := fun z : ℂ => (z + 1 / 2 + (s - 1 / 2)) / 2) (hG _ p3)
      (by fun_prop : Continuous fun z : ℂ => (z + 1 / 2 + (s - 1 / 2)) / 2).continuousAt
  have h4 : ContinuousAt (fun z : ℂ => Complex.Gamma ((z + 1 / 2 - (s - 1 / 2)) / 2)) z :=
    ContinuousAt.comp (g := Complex.Gamma) (f := fun z : ℂ => (z + 1 / 2 - (s - 1 / 2)) / 2) (hG _ p4)
      (by fun_prop : Continuous fun z : ℂ => (z + 1 / 2 - (s - 1 / 2)) / 2).continuousAt
  show ContinuousAt (fun z : ℂ => 4 * (Real.pi : ℂ) * I * C₁ * ((2 * Real.pi : ℝ) : ℂ) ^ (-(z + 1 / 2)) *
    ((2 : ℂ) ^ (z + 1 / 2 - 1) * Complex.Gamma ((z + 1 / 2 + (s - 1 / 2)) / 2) *
      Complex.Gamma ((z + 1 / 2 - (s - 1 / 2)) / 2))) z
  exact (continuousAt_const.mul h1).mul ((h2.mul h3).mul h4)

/-- `g⁴ ≤ a (g ℓ)⁴ z₁ z₂` when `1 ≤ a ℓ⁴ z₁ z₂`. -/
theorem edge_aux {g ℓ a z1 z2 : ℝ} (hg : 0 ≤ g) (h : 1 ≤ a * ℓ ^ 4 * z1 * z2) :
    g ^ 4 ≤ a * (g * ℓ) ^ 4 * z1 * z2 := by
  have h1 : g ^ 4 * 1 ≤ g ^ 4 * (a * ℓ ^ 4 * z1 * z2) := mul_le_mul_of_nonneg_left h (pow_nonneg hg 4)
  calc g ^ 4 = g ^ 4 * 1 := (mul_one _).symm
    _ ≤ g ^ 4 * (a * ℓ ^ 4 * z1 * z2) := h1
    _ = a * (g * ℓ) ^ 4 * z1 * z2 := by ring

/-- The powers of `σ − 1` cancel: `3` from the poles, `4` from the zero. -/
theorem edge_scale {d g1 S L z1 g5 : ℝ} (hd : d ≠ 0) :
    d * (g1 ^ 2 * (d * S) ^ 2 * (L / d) ^ 4 * (d * z1) * g5) = g1 ^ 2 * S ^ 2 * L ^ 4 * z1 * g5 := by
  calc d * (g1 ^ 2 * (d * S) ^ 2 * (L / d) ^ 4 * (d * z1) * g5)
      = g1 ^ 2 * S ^ 2 * L ^ 4 * z1 * g5 * (d * d⁻¹) ^ 4 := by
        rw [div_eq_mul_inv]
        ring
    _ = g1 ^ 2 * S ^ 2 * L ^ 4 * z1 * g5 := by rw [mul_inv_cancel₀ hd, one_pow, mul_one]

/-! ## 4. The edge -/

/-- **No zero on the edge off the real point.** For an odd Hecke wave, `Λ(w) ≠ 0` when `Re w = 3/2` and `Im w ≠ 0`. On the
proof path: `RH.GravityLaw.Root.WaveEdge` except at `w = 3/2`. -/
theorem lambda_ne_zero_edge_of_im_ne (h : HeckeWave ψ s lam) {w : ℂ} (hw : w.re = 3 / 2) (hwi : w.im ≠ 0) :
    mellin (gx ψ) w ≠ 0 := by
  intro h0
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hsum, hprod, hmel⟩ := h.euler_one
  obtain ⟨C', b', -, hHR', hb0', hcoef', -, hrs, -, hpole⟩ := h.rankin_pole
  obtain ⟨hC, hbb⟩ := norm_coeff_unique hC1 hHR.one hHR'.one hb0 hb0' hcoef hcoef'
  subst hC hbb
  have hent : ∀ z : ℂ, DifferentiableAt ℂ (mellin (gx ψ)) z := (wave_L_inputs h).1
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hwz : -1 / 2 < w.re := by rw [hw]; norm_num
  -- the coefficients are real, with a Satake pair at every prime
  have hlamre : ∀ p : ℕ, p.Prime → (b' p).im = 0 := fun p hp => by
    rw [hbp p hp]
    simp [Complex.div_ofReal_im, h.lam_real hp]
  have hreal : ∀ n : ℕ, (b' n).im = 0 := hHR.im_eq_zero hb0 hlamre
  have hloc : ∀ p : ℕ, p.Prime → (b' p).im = 0 ∧
      ∃ α β : ℂ, α + β = b' p ∧ α * β = 1 ∧ ‖α‖ ≤ √(p : ℝ) ∧ ‖β‖ ≤ √(p : ℝ) := fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨α, β, hs, hm⟩ := exists_satake ((lam p).re / √(p : ℝ))
    have hlr : lam p = ((lam p).re : ℂ) := Complex.ext rfl (by simp [h.lam_real hp])
    have hb : b' p = ((((lam p).re / √(p : ℝ) : ℝ)) : ℂ) := by
      rw [hbp p hp, Complex.ofReal_div, ← hlr]
    have habs : |(lam p).re| ≤ p + 1 := (Complex.abs_re_le_norm _).trans (h.lam_le hp)
    have hT := symTrivial_one p hs hm habs
    have hα : ‖α‖ ≤ √(p : ℝ) := by simpa using hT 0 (Nat.zero_le _)
    have hβ : ‖β‖ ≤ √(p : ℝ) := by simpa using hT 1 le_rfl
    exact ⟨hlamre p hp, α, β, hs.trans hb.symm, hm, hα, hβ⟩
  -- the Rankin–Selberg series is a real series
  have hsqc : ∀ n : ℕ, ((‖b' n‖ ^ 2 : ℝ) : ℂ) = b' n ^ 2 := fun n => by
    have e : b' n = ((b' n).re : ℂ) := Complex.ext (by simp) (by simp [hreal n])
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  have hA : ∀ σ : ℝ, (∑' n : ℕ, b' n ^ 2 * (n : ℂ) ^ (-(σ : ℂ))) =
      ((∑' n : ℕ, ‖b' n‖ ^ 2 * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := fun σ => by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_natCast,
      hsqc n]
  have hS0 : ∀ σ : ℝ, 0 ≤ ∑' n : ℕ, ‖b' n‖ ^ 2 * (n : ℝ) ^ (-σ) := fun σ =>
    tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- the point `w + (σ − 1)` and its Dirichlet variable
  have hw0 : w = ((3 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I := by
    apply Complex.ext <;> simp [hw]
  have hu : ∀ σ : ℝ, w + ((σ - 1 : ℝ) : ℂ) - 1 / 2 = (σ : ℂ) + (w.im : ℂ) * I := fun σ => by
    conv_lhs => rw [hw0]
    push_cast
    ring
  have hre : ∀ σ : ℝ, (w + ((σ - 1 : ℝ) : ℂ)).re = σ + 1 / 2 := fun σ => by
    rw [Complex.add_re, Complex.ofReal_re, hw]
    ring
  -- the inequality at `σ > 1`
  have hkey : ∀ σ : ℝ, 1 < σ →
      ‖edgeG s C' (w + ((σ - 1 : ℝ) : ℂ))‖ ^ 4 ≤
        ‖riemannZeta (2 * (σ : ℂ))‖ ^ 2 * (∑' n : ℕ, ‖b' n‖ ^ 2 * (n : ℝ) ^ (-σ)) ^ 2 *
          ‖mellin (gx ψ) (w + ((σ - 1 : ℝ) : ℂ))‖ ^ 4 * ‖riemannZeta σ‖ *
          ‖riemannZeta ((σ : ℂ) + 2 * (w.im : ℂ) * I)‖ := by
    intro σ hσ
    have hE := edge_euler_ineq hHR hb0 hprod hrs hloc hσ w.im
    have hm : mellin (gx ψ) (w + ((σ - 1 : ℝ) : ℂ)) =
        edgeG s C' (w + ((σ - 1 : ℝ) : ℂ)) *
          ∑' n : ℕ, b' n * (n : ℂ) ^ (-(w + ((σ - 1 : ℝ) : ℂ) - 1 / 2)) :=
      hmel _ (by rw [hre]; linarith)
    rw [hu σ] at hm
    rw [hA σ] at hE
    simp only [norm_mul, norm_pow] at hE
    rw [Complex.norm_real, Real.norm_of_nonneg (hS0 σ)] at hE
    have hΛ : ‖mellin (gx ψ) (w + ((σ - 1 : ℝ) : ℂ))‖ =
        ‖edgeG s C' (w + ((σ - 1 : ℝ) : ℂ))‖ * ‖∑' n : ℕ, b' n * (n : ℂ) ^ (-((σ : ℂ) + (w.im : ℂ) * I))‖ := by
      rw [hm, norm_mul]
    rw [hΛ]
    exact edge_aux (norm_nonneg _) hE
  -- the limits as `σ → 1⁺`
  have T1 : Tendsto (fun σ : ℝ => ‖riemannZeta (2 * (σ : ℂ))‖) (𝓝[>] 1)
      (𝓝 ‖riemannZeta (2 * ((1 : ℝ) : ℂ))‖) := by
    have c1 : ContinuousAt (fun σ : ℝ => riemannZeta (2 * (σ : ℂ))) 1 :=
      ContinuousAt.comp (g := riemannZeta) (f := fun σ : ℝ => 2 * (σ : ℂ))
        (differentiableAt_riemannZeta (by norm_num)).continuousAt
        (by fun_prop : Continuous fun σ : ℝ => 2 * (σ : ℂ)).continuousAt
    exact c1.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hne : ((1 : ℝ) : ℂ) + 2 * (w.im : ℂ) * I ≠ 1 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    exact hwi (by linarith)
  have T5 : Tendsto (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + 2 * (w.im : ℂ) * I)‖) (𝓝[>] 1)
      (𝓝 ‖riemannZeta (((1 : ℝ) : ℂ) + 2 * (w.im : ℂ) * I)‖) := by
    have c5 : ContinuousAt (fun σ : ℝ => riemannZeta ((σ : ℂ) + 2 * (w.im : ℂ) * I)) 1 :=
      ContinuousAt.comp (g := riemannZeta) (f := fun σ : ℝ => (σ : ℂ) + 2 * (w.im : ℂ) * I)
        (differentiableAt_riemannZeta hne).continuousAt
        (by fun_prop : Continuous fun σ : ℝ => (σ : ℂ) + 2 * (w.im : ℂ) * I).continuousAt
    exact c5.norm.tendsto.mono_left nhdsWithin_le_nhds
  have TG : Tendsto (fun σ : ℝ => ‖edgeG s C' (w + ((σ - 1 : ℝ) : ℂ))‖ ^ 4) (𝓝[>] 1)
      (𝓝 (‖edgeG s C' (w + (((1 : ℝ) - 1 : ℝ) : ℂ))‖ ^ 4)) := by
    have cG : ContinuousAt (fun σ : ℝ => edgeG s C' (w + ((σ - 1 : ℝ) : ℂ))) 1 :=
      ContinuousAt.comp (g := edgeG s C') (f := fun σ : ℝ => w + ((σ - 1 : ℝ) : ℂ))
        (by simpa using continuousAt_edgeG (C₁ := C') hν hwz)
        (by fun_prop : Continuous fun σ : ℝ => w + ((σ - 1 : ℝ) : ℂ)).continuousAt
    exact (cG.norm.pow 4).tendsto.mono_left nhdsWithin_le_nhds
  have hof : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      show (σ : ℂ) ≠ 1
      intro h1
      exact (ne_of_gt hσ) (by exact_mod_cast h1)
  have T4 : Tendsto (fun σ : ℝ => (σ - 1) * ‖riemannZeta σ‖) (𝓝[>] 1) (𝓝 ‖(1 : ℂ)‖) := by
    refine (riemannZeta_residue_one.comp hof).norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    show ‖((σ : ℂ) - 1) * riemannZeta σ‖ = (σ - 1) * ‖riemannZeta σ‖
    have e : ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) := by simp
    rw [norm_mul, e, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (le_of_lt hσ))]
  have hτ : Tendsto (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) := by fun_prop
      have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      show ((σ - 1 : ℝ) : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (ne_of_gt hσ))
  have T3 : Tendsto (fun σ : ℝ => ‖mellin (gx ψ) (w + ((σ - 1 : ℝ) : ℂ))‖ / (σ - 1)) (𝓝[>] 1)
      (𝓝 ‖deriv (mellin (gx ψ)) w‖) := by
    have hd : HasDerivAt (mellin (gx ψ)) (deriv (mellin (gx ψ)) w) w := (hent w).hasDerivAt
    refine (hd.tendsto_slope_zero.comp hτ).norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    show ‖(((σ - 1 : ℝ) : ℂ))⁻¹ • (mellin (gx ψ) (w + ((σ - 1 : ℝ) : ℂ)) - mellin (gx ψ) w)‖ =
      ‖mellin (gx ψ) (w + ((σ - 1 : ℝ) : ℂ))‖ / (σ - 1)
    rw [h0, sub_zero, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (le_of_lt hσ)),
      div_eq_inv_mul]
  have Tσ : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous fun σ : ℝ => σ - 1 := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have TR := Tσ.mul (((((T1.pow 2).mul (hpole.pow 2)).mul (T3.pow 4)).mul T4).mul T5)
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 1, ‖edgeG s C' (w + ((σ - 1 : ℝ) : ℂ))‖ ^ 4 ≤
      (σ - 1) * (‖riemannZeta (2 * (σ : ℂ))‖ ^ 2 * ((σ - 1) * ∑' n : ℕ, ‖b' n‖ ^ 2 * (n : ℝ) ^ (-σ)) ^ 2 *
        (‖mellin (gx ψ) (w + ((σ - 1 : ℝ) : ℂ))‖ / (σ - 1)) ^ 4 * ((σ - 1) * ‖riemannZeta σ‖) *
        ‖riemannZeta ((σ : ℂ) + 2 * (w.im : ℂ) * I)‖) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [edge_scale (sub_ne_zero.2 (ne_of_gt hσ))]
    exact hkey σ hσ
  have hfin := le_of_tendsto_of_tendsto TG TR hev
  have hpos : 0 < ‖edgeG s C' (w + (((1 : ℝ) - 1 : ℝ) : ℂ))‖ ^ 4 :=
    pow_pos (norm_pos_iff.2 (by simpa using edgeG_ne_zero hν hC1 hwz)) 4
  rw [zero_mul] at hfin
  exact absurd hfin (not_le.2 hpos)

end RH.GravityLaw.WaveRamanujan
