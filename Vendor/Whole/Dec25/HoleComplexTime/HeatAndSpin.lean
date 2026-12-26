import Vendor.Whole.Dec25.HoleComplexTime.TwoHorizons
import Vendor.Whole.Dec24.PenroseProcess.PenroseProcess
import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Vendor.Nov22.ErgoTemp
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Heat and spin add to one; the mass is a distance; and zeta is the product of the heats of the prime holes

Tom, 2026-12-25: "Push and keep chasing".

`TwoHorizons.lean` put the horizons of a spinning hole at the points `i r₊/a`, `i r₋/a` of the modular axis.

* **`heat_add_spin`**: with the surface gravity `κ₊` and the rate of turning `Ω₊`, `4Mκ₊ + (2MΩ₊)² = 1` for every hole. `heat_share`, `spin_share`: the two parts are `1 − A₋/A₊` and `A₋/A₊`, read on
  the areas of the two horizons. `inner_heat_spin`: at the inner horizon the heat has the other sign, `(2MΩ₋)² − 4Mκ₋ = 1`. `mass_share`: `M²/M_irr² = 1 + A₋/A₊`, one plus the spin's part.
* **`mass_is_distance`**: the mass over the spin is `cosh` of the hyperbolic distance from the outer horizon's point to the corner `i`, the point of full spin; `2πT_R` is its `sinh`.
  **`horizons_dist`**: the two horizons are at the distance `log (A₊/A₋)`. `rung_dist`: for the hole of a prime `q` it is `log q`, twice the tree's touch.
  **`wave_distance`**: past full spin, where the points are on the circle, the same holds with the ratio turned over: `cosh` of the distance is `a/M`.
* **The heat of a complex hole**, `heatC x = 1 − 1/x` at the ratio `x = r₊/r₋` (`heatC_eq_kappa`: it is `4Mκ₊` for any two complex horizons).
  - `rung_heat`: the hole of `x` has the heat `1 − 1/x`, a factor of Euler's product. **`zeta_is_heat`**: for `Re s > 1` the product over all primes of `1/heat`, at the ratio `pˢ`, is `ζ(s)`.
    **`all_primes_cold`**: at `s = 1`, the prime holes themselves, the product of the heats is `0`.
  - **`wave_heat`**: for a wave of angle `θ` the ratio is `e^{2iθ}` and the square of the size of its heat is `4 sin²θ`: `2π` times Haar's density on SU(2), the Sato–Tate weight.
  - **`law_is_heat`**: the law of the angles at one prime, `RH.HeckeAngleLaw.plancherel q θ`, is `(M²/M_irr²)/2π` of the hole of `q`, times the squared heat at `e^{2iθ}` over the squared heat at `q e^{2iθ}`.

**Triviality check.** With `r₊ r₋ = a²`, `r₊ + r₋ = 2M` all of section 1 is algebra; the identity is close to Smarr's formula but is not it (Smarr's parts are `√(M² − a²)/M` and `r₋/M`). `zeta_is_heat` is
Euler's product with `1 − p^{−s}` read as a surface gravity: nothing about `ζ` follows from it. `law_is_heat` is Harish-Chandra's `c`-function, known, read the same way. What it adds is one formula, `4Mκ₊`,
which at a real ratio is Euler's factor, at a ratio of size one is the Sato–Tate weight, and in between is the law of one prime.

What is not here: a system in thermal equilibrium made of the prime holes; the zeros of `ζ`, which are outside `Re s > 1`; Sato–Tate for a wave; anything measured.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleComplexTime

open RH.KerrComplexTime RH.HalphenFlow
open scoped Real

variable {M a : ℝ}

/-! ## 1. Heat and spin -/

/-- **The heat's part**: `4Mκ₊ = 1 − A₋/A₊`. -/
theorem heat_share (h : a < M) (ha : 0 < a) : 4 * M * kp M a = 1 - RH.FabricEntropy.innerArea M a / RH.FabricEntropy.area M a := by
  have hM : 0 < M := ha.trans h
  have hp := rp_pos'' h ha
  have hs := rp_add_rm (M := M) (a := a)
  rw [← inv_div, area_ratio h ha, inv_div, kp, rp_sq_add h.le ha.le]
  field_simp
  ring

/-- **The spin's part**: `(2MΩ₊)² = A₋/A₊`. -/
theorem spin_share (h : a < M) (ha : 0 < a) : (2 * M * omp M a) ^ 2 = RH.FabricEntropy.innerArea M a / RH.FabricEntropy.area M a := by
  have hM : 0 < M := ha.trans h
  have hp := rp_pos'' h ha
  have hm := rp_mul_rm h.le ha.le
  rw [← inv_div (RH.FabricEntropy.area M a), area_ratio h ha, inv_div, omp, rp_sq_add h.le ha.le]
  field_simp
  linear_combination -hm

/-- **Heat and spin add to one**: `4Mκ₊ + (2MΩ₊)² = 1`. -/
theorem heat_add_spin (h : a < M) (ha : 0 < a) : 4 * M * kp M a + (2 * M * omp M a) ^ 2 = 1 := by
  rw [heat_share h ha, spin_share h ha]
  ring

/-- At the inner horizon the heat has the other sign. -/
theorem inner_heat_spin (h : a < M) (ha : 0 < a) : (2 * M * omm M a) ^ 2 - 4 * M * km M a = 1 := by
  have hM : 0 < M := ha.trans h
  have hr := rm_pos h ha
  have hm := rp_mul_rm h.le ha.le
  rw [km, omm, rm_sq_add h.le ha.le]
  field_simp
  linear_combination (-4) * hm

/-- `M²/M_irr² = 1 + A₋/A₊`: one plus the spin's part. -/
theorem mass_share (h : a < M) (ha : 0 < a) : M ^ 2 / RH.PenroseProcess.irrSq M a = 1 + (2 * M * omp M a) ^ 2 := by
  have hM : 0 < M := ha.trans h
  have hp := rp_pos'' h ha
  have hs := rp_add_rm (M := M) (a := a)
  rw [spin_share h ha, ← inv_div (RH.FabricEntropy.area M a), area_ratio h ha, inv_div, RH.PenroseProcess.irrSq_eq ha.le h.le]
  field_simp
  linear_combination -hs

/-! ## 2. The mass is a distance -/

theorem dist_axis {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') : dist (iy y hy) (iy y' hy') = |Real.log y - Real.log y'| := by
  have e : ∀ (t : ℝ) (ht : 0 < t), (iy t ht).re = 0 ∧ (iy t ht).im = t := by
    intro t ht
    constructor
    · show (Complex.I * (t : ℂ)).re = 0
      simp
    · show (Complex.I * (t : ℂ)).im = t
      simp
  rw [UpperHalfPlane.dist_of_re_eq (by rw [(e y hy).1, (e y' hy').1]), (e y hy).2, (e y' hy').2, Real.dist_eq]

theorem outer_gt_one (h : a < M) (ha : 0 < a) : 1 < rp M a / a := by
  rw [lt_div_iff₀ ha, one_mul]
  unfold rp
  have := D_pos h ha.le
  linarith

/-- **The mass over the spin is `cosh` of the distance from the outer horizon to the corner**, and `2πT_R` is its `sinh`. -/
theorem mass_is_distance (h : a < M) (ha : 0 < a) :
    Real.cosh (dist (iy (rp M a / a) (div_pos (rp_pos'' h ha) ha)) (iy 1 one_pos)) = M / a ∧
      Real.sinh (dist (iy (rp M a / a) (div_pos (rp_pos'' h ha) ha)) (iy 1 one_pos)) = 2 * π * RH.KerrCFT.tR M a := by
  have hy : 0 < rp M a / a := div_pos (rp_pos'' h ha) ha
  have hi : (rp M a / a)⁻¹ = rm M a / a := (eq_inv_of_mul_eq_one_right (points_mul h.le ha)).symm
  rw [dist_axis hy one_pos, Real.log_one, sub_zero, abs_of_pos (Real.log_pos (outer_gt_one h ha)), Real.cosh_log hy, Real.sinh_log hy, hi, (temps_from_horizons ha).2,
    ← two_pi_tL (M := M) ha, (temps_from_horizons ha).1]
  exact ⟨rfl, rfl⟩

/-- **The distance of the two horizons is the logarithm of the ratio of their areas.** -/
theorem horizons_dist (h : a < M) (ha : 0 < a) :
    dist (iy (rp M a / a) (div_pos (rp_pos'' h ha) ha)) (iy (rm M a / a) (div_pos (rm_pos h ha) ha)) =
      Real.log (RH.FabricEntropy.area M a / RH.FabricEntropy.innerArea M a) := by
  have hr := rm_pos h ha
  have hp := rp_pos'' h ha
  rw [dist_axis, ← Real.log_div (div_pos hp ha).ne' (div_pos hr ha).ne', div_div_div_cancel_right₀ ha.ne', area_ratio h ha]
  exact abs_of_pos (Real.log_pos ((one_lt_div hr).2 (rp_gt_rm h ha)))

theorem rung_sub {x : ℝ} (hx : 1 < x) : √x / 2 < (x + 1) / 4 := by
  have hs : √x ≠ 1 := fun h => by have := Real.sq_sqrt (by linarith : 0 ≤ x); rw [h] at this; linarith
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hs), Real.sq_sqrt (by linarith : 0 ≤ x)]

theorem rung_pos {x : ℝ} (hx : 1 < x) : 0 < √x / 2 := by
  have := Real.sqrt_pos.2 (by linarith : 0 < x)
  positivity

/-- **For the hole of a prime `q` the horizons are at the distance `log q`**, twice the touch of its rung. -/
theorem rung_dist {q : ℝ} (hq : 1 < q) :
    dist (iy (rp ((q + 1) / 4) (√q / 2) / (√q / 2)) (div_pos (rp_pos'' (rung_sub hq) (rung_pos hq)) (rung_pos hq)))
        (iy (rm ((q + 1) / 4) (√q / 2) / (√q / 2)) (div_pos (rm_pos (rung_sub hq) (rung_pos hq)) (rung_pos hq))) = Real.log q ∧
      2 * RH.TouchStep.touch (q + 1) = Real.log q := by
  refine ⟨?_, RH.GravityLaw.HoleLattice.touch_time hq⟩
  rw [horizons_dist (rung_sub hq) (rung_pos hq), area_ratio (rung_sub hq) (rung_pos hq), RH.KerrDoubling.rung_horizon_ratio hq]

/-- **Past full spin, on the circle, the ratio is turned over**: `cosh` of the distance to the corner is `a/M`. -/
theorem wave_distance (hM : 0 < M) (h : M ≤ a) (z : UpperHalfPlane) (hz : HorizonPt M a z) : Real.cosh (dist z (iy 1 one_pos)) = a / M := by
  have ha : 0 < a := hM.trans_le h
  have hn := (horizon_wall ha hz).2 (by nlinarith)
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    have h2 : z.re * z.re + z.im * z.im = 1 := h1
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * M / a := ⟨_, rfl⟩
  unfold HorizonPt at hz
  rw [← hs] at hz
  have h1 := congrArg Complex.re hz
  simp only [pow_two, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.zero_re,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h1
  have h2 : z.im * (s - 2 * z.im) = 0 := by linear_combination h1 - hsq
  have hy : z.im = M / a := by
    have h3 := (mul_eq_zero.1 h2).resolve_left z.im_pos.ne'
    have : z.im = s / 2 := by linarith
    rw [this, hs]
    ring
  have e1 : (iy 1 one_pos).re = 0 := by
    show (Complex.I * ((1 : ℝ) : ℂ)).re = 0
    simp
  have e2 : (iy 1 one_pos).im = 1 := by
    show (Complex.I * ((1 : ℝ) : ℂ)).im = 1
    simp
  rw [UpperHalfPlane.cosh_dist', e1, e2, sub_zero, hsq, hy]
  field_simp
  ring

/-! ## 3. The heat of a complex hole -/

/-- The heat of the hole with the ratio `x = r₊/r₋` of its horizons, `1 − 1/x`, for a complex ratio. -/
def heatC (x : ℂ) : ℂ := 1 - x⁻¹

/-- **It is `4Mκ₊`** for any two complex horizons, with `2M = r₊ + r₋`, `a² = r₊ r₋`, `κ₊ = (r₊ − r₋)/(2(r₊² + a²))`. -/
theorem heatC_eq_kappa {r₁ r₂ : ℂ} (h1 : r₁ ≠ 0) (h2 : r₂ ≠ 0) (hs : r₁ + r₂ ≠ 0) :
    4 * ((r₁ + r₂) / 2) * ((r₁ - r₂) / (2 * (r₁ ^ 2 + r₁ * r₂))) = heatC (r₁ / r₂) := by
  have e : r₁ ^ 2 + r₁ * r₂ = r₁ * (r₁ + r₂) := by ring
  rw [e, heatC, inv_div]
  field_simp
  ring

/-- **The hole of `x` has the heat `1 − 1/x`.** -/
theorem rung_heat {x : ℝ} (hx : 1 < x) : 4 * ((x + 1) / 4) * kp ((x + 1) / 4) (√x / 2) = 1 - 1 / x ∧
    (2 * ((x + 1) / 4) * omp ((x + 1) / 4) (√x / 2)) ^ 2 = 1 / x := by
  have hr := RH.KerrDoubling.rung_horizon_ratio hx
  have e : RH.FabricEntropy.innerArea ((x + 1) / 4) (√x / 2) / RH.FabricEntropy.area ((x + 1) / 4) (√x / 2) = 1 / x := by
    rw [← inv_div, area_ratio (rung_sub hx) (rung_pos hx), hr, one_div]
  rw [heat_share (rung_sub hx) (rung_pos hx), spin_share (rung_sub hx) (rung_pos hx), e]
  exact ⟨rfl, rfl⟩

/-- **Zeta is the product over the primes of `1/heat`**, at the ratio `pˢ`, for `Re s > 1`. -/
theorem zeta_is_heat {s : ℂ} (hs : 1 < s.re) : HasProd (fun p : Nat.Primes => (heatC ((p : ℂ) ^ s))⁻¹) (riemannZeta s) := by
  have h := riemannZeta_eulerProduct_hasProd hs
  refine h.congr_fun fun p => ?_
  rw [heatC, Complex.cpow_neg]

/-- **All the prime holes together are cold**: the product of their heats is `0`. -/
theorem all_primes_cold :
    Filter.Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, 4 * (((p : ℝ) + 1) / 4) * kp (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2)) Filter.atTop (nhds 0) := by
  have hsum : Filter.Tendsto (fun n : ℕ => ∑ p ∈ n.primesBelow, (1 : ℝ) / p) Filter.atTop Filter.atTop := by
    have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n))
      (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)).1 not_summable_one_div_on_primes
    refine h.congr fun n => ?_
    rw [Nat.primesBelow, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by simp [Set.indicator_apply]
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-∑ p ∈ n.primesBelow, (1 : ℝ) / p)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum
  have heq : ∀ n : ℕ, ∀ p ∈ n.primesBelow, 4 * (((p : ℝ) + 1) / 4) * kp (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2) = 1 - 1 / (p : ℝ) := by
    intro n p hp
    have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    exact (rung_heat this).1
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hexp
  · refine Finset.prod_nonneg fun p hp => ?_
    rw [heq n p hp, sub_nonneg]
    have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    exact (div_le_one (by linarith)).2 this.le
  · rw [Finset.prod_congr rfl (heq n), ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) fun p _ => ?_
    · have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
      rw [sub_nonneg]
      exact (div_le_one (by linarith)).2 this.le
    · have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith

/-- The squared size of the heat at the ratio `x e^{2iθ}`. -/
theorem norm_heatC_sq (x θ : ℝ) : ‖heatC ((x : ℂ) * Complex.exp (2 * θ * Complex.I))‖ ^ 2 = 1 - 2 * x⁻¹ * Real.cos (2 * θ) + x⁻¹ ^ 2 := by
  have e : heatC ((x : ℂ) * Complex.exp (2 * θ * Complex.I)) = ((1 - x⁻¹ * Real.cos (2 * θ) : ℝ) : ℂ) + ((x⁻¹ * Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I := by
    have h1 : (2 * (θ : ℂ) * Complex.I) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heatC, mul_inv, ← Complex.exp_neg, h1, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination (x⁻¹ ^ 2) * Real.sin_sq_add_cos_sq (2 * θ)

/-- **The squared heat of a wave is the Sato–Tate weight**: `4 sin²θ`, `2π` times Haar's density on SU(2). -/
theorem wave_heat (θ : ℝ) : ‖heatC (Complex.exp (2 * θ * Complex.I))‖ ^ 2 = 4 * Real.sin θ ^ 2 ∧
    ‖heatC (Complex.exp (2 * θ * Complex.I))‖ ^ 2 = 2 * π * RH.HeckeAngleLaw.haar θ := by
  have hpi := Real.pi_pos
  have h := norm_heatC_sq 1 θ
  rw [Complex.ofReal_one, one_mul, inv_one] at h
  have h1 : ‖heatC (Complex.exp (2 * θ * Complex.I))‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
    rw [h, Real.cos_two_mul, Real.cos_sq']
    ring
  refine ⟨h1, ?_⟩
  rw [h1, RH.HeckeAngleLaw.haar]
  field_simp
  ring

/-- **The law of the angles at one prime out of the heats**: `(M²/M_irr²)/2π` of the hole of `q`, times the squared heat at `e^{2iθ}` over the squared heat at `q e^{2iθ}`. -/
theorem law_is_heat {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    RH.HeckeAngleLaw.plancherel q θ = ((q + 1) / 4) ^ 2 / RH.PenroseProcess.irrSq ((q + 1) / 4) (√q / 2) / (2 * π) *
      (‖heatC (Complex.exp (2 * θ * Complex.I))‖ ^ 2 / ‖heatC ((q : ℂ) * Complex.exp (2 * θ * Complex.I))‖ ^ 2) := by
  have hpi := Real.pi_pos
  have e : RH.HeckeAngleLaw.plancherel q θ = 2 / π * Real.sin θ ^ 2 * (1 + q⁻¹) / (1 - 2 * q⁻¹ * Real.cos (2 * θ) + q⁻¹ ^ 2) := rfl
  rw [e, mass_share (rung_sub hq) (rung_pos hq), (rung_heat hq).2, (wave_heat θ).1, norm_heatC_sq, one_div]
  field_simp
  ring

end RH.HoleComplexTime

#print axioms RH.HoleComplexTime.heat_share
#print axioms RH.HoleComplexTime.spin_share
#print axioms RH.HoleComplexTime.heat_add_spin
#print axioms RH.HoleComplexTime.inner_heat_spin
#print axioms RH.HoleComplexTime.mass_share
#print axioms RH.HoleComplexTime.mass_is_distance
#print axioms RH.HoleComplexTime.horizons_dist
#print axioms RH.HoleComplexTime.rung_dist
#print axioms RH.HoleComplexTime.wave_distance
#print axioms RH.HoleComplexTime.heatC_eq_kappa
#print axioms RH.HoleComplexTime.rung_heat
#print axioms RH.HoleComplexTime.zeta_is_heat
#print axioms RH.HoleComplexTime.all_primes_cold
#print axioms RH.HoleComplexTime.wave_heat
#print axioms RH.HoleComplexTime.law_is_heat
