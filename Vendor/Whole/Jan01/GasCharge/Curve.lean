import Vendor.Whole.Jan01.GasCharge.Wave
import Vendor.Whole.Dec26.CurveExplicit.CurvePrimeSum

/-!
# Every elliptic curve over `ℚ` is a charged gas of the primes, right of its centre

Tom, 2027-01-01: "follow the tree what else should this latch on to", "Build the curve gas".

For an elliptic curve `E` over `ℚ` the local polynomial at a prime is `1 − t_p X + d_p X²` (`RH.CurveExplicit.pairN`), with
`d_p = p` and `t_p² ≤ 4p` at a good prime, `d_p = 0` and `|t_p| ≤ 1` at a bad one (`pairN_cases`, Hasse). In the variable
`u = s − ½`, where the centre `s = 1` is `u = ½`, the factor at `p` is `(1 − α_p p^{−u})(1 − β_p p^{−u})` with the two charges
`α_p, β_p = e^{±iθ_p}` at a good prime and `t_p/√p, 0` at a bad one, all of size at most one (`curve_charges`).

* **`charged_euler`**: any two charges of size at most one at each prime, whose sum has square-root error over the primes, with an
  entire `L` that the products follow on `Re u > 1`, make a gas that converges to `L` at every `Re u > ½`, with nothing taken
  off. `RH.GasCharge.wave_gas` is the case `e^{±iθ_p}`.
* **`curve_gas`**: for every elliptic curve over `ℚ`, the products tend to `L(E, u + ½)` at every `Re u > ½`, with no hypothesis:
  the square-root error is `RH.CurveExplicit.curve_primeSum_bound`, from the tree's Riemann hypothesis for `L(E, s)`.
* **`curve_euler_right`**: in the arithmetic variable, `∏_{p ≤ x} (1 − t_p p^{−s} + d_p p^{−2s})^{−1} → L(E, s)` at every
  `Re s > 1`. **`openai_euler_right`**: OpenAI's Euler product (`OAI.NumberTheory.RankCircuits.HW.localFactor`, stated for
  `Re s > 3/2`), read on the primes below `x`, converges to `L(E, s)` down to the centre.

**What it teaches.** The curve is a gas like a Dirichlet character's: its charges have no mean, and nothing has to be taken off.
It converges up to the centre `s = 1`, where its factor is `N_p/p` at a good prime. At the centre itself the gas is Birch and
Swinnerton-Dyer's product: `∏_{p ≤ x} N_p/p ~ C (log x)^{rank}` is Conrad's condition for the curve
(`RH.CurveSatoTate.deepRHCentre_iff_conrad`). So the centre is to the curve's gas what the critical line is to the primon gas:
the edge of the region where the gas has a limit.

**Triviality.** Classical given RH for `L(E, s)` and Hasse. New are the generic statement, and that the tree's curve, with its
own coefficients, is joined to the gas.

**Not here.** The centre itself (`RH.DeepCentre`, `RH.CurveSatoTate`). The densities of the curve right of the centre
(`RH.DensityFabric`).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology MeasureTheory Set

namespace RH.GasCharge

open RH.CurveExplicit (pairN pairN_prime pairN_cases curveVM curveC curveVM_prime_pow curveVM_of_not
  norm_powerSum_le curveF differentiable_curveF curve_primeSum_bound)

/-! ## 1. Two charges of size at most one -/

/-- **A gas with two charges of size at most one at each prime converges right of the line**, with nothing taken off, when the
sum of the charges has square-root error over the primes and the products follow an entire `L` on `Re u > 1`. -/
theorem charged_euler {α β : ℕ → ℂ} (hα : ∀ n : ℕ, n.Prime → ‖α n‖ ≤ 1) (hβ : ∀ n : ℕ, n.Prime → ‖β n‖ ≤ 1)
    {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ u : ℝ, 16 ≤ u → ‖thetaA (fun n => α n + β n) u‖ ≤ K * (Real.sqrt u * Real.log u ^ 2))
    {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hE : ∀ z : ℂ, 1 < z.re → Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      ((1 - α p * (p : ℂ) ^ (-z)) * (1 - β p * (p : ℂ) ^ (-z)))⁻¹) atTop (𝓝 (L z)))
    {u : ℂ} (hu : 1 / 2 < u.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      ((1 - α p * (p : ℂ) ^ (-u)) * (1 - β p * (p : ℂ) ^ (-u)))⁻¹) atTop (𝓝 (L u)) := by
  obtain ⟨F, hF⟩ := seriesA_tendsto (fun n => α n + β n) hK hθ
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hUdef
  have hU : IsOpen U := RH.DRHDoors.isOpen_re_gt_half
  have hPd : ∀ x : ℕ, DifferentiableOn ℂ (seriesA (fun n => α n + β n) x) U := by
    intro x
    show DifferentiableOn ℂ (fun z => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (α p + β p) * (p : ℂ) ^ (-z)) U
    refine DifferentiableOn.fun_sum (fun p hp => ?_)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    exact ((differentiable_neg.const_cpow (Or.inl hp0)).const_mul _).differentiableOn
  have hFd : DifferentiableOn ℂ F U := hF.differentiableOn (Eventually.of_forall hPd) hU
  have hCA := corrA_tendsto hα
  have hCB := corrA_tendsto hβ
  have hCAd : DifferentiableOn ℂ (fun z => ∑' n, corrA α n z) U :=
    hCA.differentiableOn (Eventually.of_forall fun x =>
      DifferentiableOn.fun_sum (fun n _ => corrA_differentiableOn hα n)) hU
  have hCBd : DifferentiableOn ℂ (fun z => ∑' n, corrA β n z) U :=
    hCB.differentiableOn (Eventually.of_forall fun x =>
      DifferentiableOn.fun_sum (fun n _ => corrA_differentiableOn hβ n)) hU
  set H : ℂ → ℂ := fun z => Complex.exp (-(F z) - ∑' n, corrA α n z - ∑' n, corrA β n z) with hH
  have hHd : DifferentiableOn ℂ H U := ((hFd.neg.sub hCAd).sub hCBd).cexp
  -- one prime
  have hfac : ∀ p : ℕ, p.Prime → ∀ z : ℂ, 1 / 2 < z.re →
      (1 - α p * (p : ℂ) ^ (-z)) * (1 - β p * (p : ℂ) ^ (-z)) =
        Complex.exp (-((α p + β p) * (p : ℂ) ^ (-z)) - corrA α p z - corrA β p z) := by
    intro p hp z hz'
    have hXa := (norm_mul_cpow_le hα hp hz'.le).trans (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le le_rfl)
    have hXb := (norm_mul_cpow_le hβ hp hz'.le).trans (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le le_rfl)
    have ea : Complex.exp (Complex.log (1 - α p * (p : ℂ) ^ (-z))) = 1 - α p * (p : ℂ) ^ (-z) :=
      Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hXa))
    have eb : Complex.exp (Complex.log (1 - β p * (p : ℂ) ^ (-z))) = 1 - β p * (p : ℂ) ^ (-z) :=
      Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hXb))
    have e : -((α p + β p) * (p : ℂ) ^ (-z)) - corrA α p z - corrA β p z =
        Complex.log (1 - α p * (p : ℂ) ^ (-z)) + Complex.log (1 - β p * (p : ℂ) ^ (-z)) := by
      simp only [corrA, if_pos hp]
      ring
    rw [e, Complex.exp_add, ea, eb]
  -- all the primes
  have hprod : ∀ z : ℂ, z ∈ U → Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      ((1 - α p * (p : ℂ) ^ (-z)) * (1 - β p * (p : ℂ) ^ (-z)))) atTop (𝓝 (H z)) := by
    intro z hz'
    have hz'' : 1 / 2 < z.re := hz'
    have hG : ∀ x : ℕ, ∏ p ∈ Nat.primesBelow (x + 1), ((1 - α p * (p : ℂ) ^ (-z)) * (1 - β p * (p : ℂ) ^ (-z))) =
        Complex.exp (-(seriesA (fun n => α n + β n) x z) - ∑ n ∈ Finset.range (x + 1), corrA α n z
          - ∑ n ∈ Finset.range (x + 1), corrA β n z) := by
      intro x
      have hsA : ∑ n ∈ Finset.range (x + 1), corrA α n z = ∑ p ∈ Nat.primesBelow (x + 1),
          (-Complex.log (1 - α p * (p : ℂ) ^ (-z)) - α p * (p : ℂ) ^ (-z)) := by
        rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]; rfl
      have hsB : ∑ n ∈ Finset.range (x + 1), corrA β n z = ∑ p ∈ Nat.primesBelow (x + 1),
          (-Complex.log (1 - β p * (p : ℂ) ^ (-z)) - β p * (p : ℂ) ^ (-z)) := by
        rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]; rfl
      have hsS : seriesA (fun n => α n + β n) x z =
          ∑ p ∈ Nat.primesBelow (x + 1), (α p + β p) * (p : ℂ) ^ (-z) := by
        rw [Nat.primesBelow_eq_filter_range]; rfl
      rw [hsA, hsB, hsS, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Complex.exp_sum]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp' := Nat.prime_of_mem_primesBelow hp
      rw [hfac p hp' z hz'']
      simp only [corrA, if_pos hp']
    simp_rw [hG]
    exact (Complex.continuous_exp.tendsto _).comp
      (((hF.tendsto_at hz').neg.sub (hCA.tendsto_at hz')).sub (hCB.tendsto_at hz'))
  -- `H · L = 1` on `Re z > 1`, hence on `U`
  have key : ∀ z : ℂ, 1 < z.re → H z * L z = 1 := by
    intro z hz1
    have hzU : z ∈ U := by show 1 / 2 < z.re; linarith
    have h3 := (hprod z hzU).mul (hE z hz1)
    have h4 : ∀ x : ℕ, (∏ p ∈ Nat.primesBelow (x + 1), ((1 - α p * (p : ℂ) ^ (-z)) * (1 - β p * (p : ℂ) ^ (-z)))) *
        (∏ p ∈ Nat.primesBelow (x + 1), ((1 - α p * (p : ℂ) ^ (-z)) * (1 - β p * (p : ℂ) ^ (-z)))⁻¹) = 1 := by
      intro x
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun p hp => mul_inv_cancel₀ ?_)
      rw [hfac p (Nat.prime_of_mem_primesBelow hp) z (by linarith)]
      exact Complex.exp_ne_zero _
    simp_rw [h4] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds
  have hA' : AnalyticOnNhd ℂ (fun z => H z * L z) U := (hHd.mul hL.differentiableOn).analyticOnNhd hU
  have hB' : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
  have h2U : (2 : ℂ) ∈ U := by show 1 / 2 < (2 : ℂ).re; norm_num
  have hev : (fun z => H z * L z) =ᶠ[𝓝 2] (fun _ => (1 : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  have heq := hA'.eqOn_of_preconnected_of_eventuallyEq hB' (convex_halfSpace_re_gt (1 / 2)).isPreconnected h2U hev
  have huU : u ∈ U := hu
  have hHL : H u * L u = 1 := heq huU
  have hH0 : H u ≠ 0 := Complex.exp_ne_zero _
  have hLu : L u = (H u)⁻¹ := eq_inv_of_mul_eq_one_right hHL
  rw [hLu]
  refine ((hprod u huU).inv₀ hH0).congr fun x => ?_
  rw [Finset.prod_inv_distrib]

/-! ## 2. The curve's two charges -/

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The angle of the curve at a good prime: `t_p = 2√p cos θ_p`. -/
def curveAngle (p : ℕ) : ℝ := Real.arccos (((pairN E p).1 : ℝ) / √(p : ℝ) / 2)

/-- The first charge: `e^{iθ_p}` at a good prime, `t_p/√p` at a bad one. -/
def curveSatA (p : ℕ) : ℂ :=
  if (pairN E p).2 = 0 then ((((pairN E p).1 : ℝ) / √(p : ℝ) : ℝ) : ℂ) else Complex.exp ((curveAngle E p : ℂ) * I)

/-- The second charge: `e^{−iθ_p}` at a good prime, `0` at a bad one. -/
def curveSatB (p : ℕ) : ℂ := if (pairN E p).2 = 0 then 0 else Complex.exp (-((curveAngle E p : ℂ) * I))

/-- **The curve's charges at a prime**: their sum is `t_p/√p`, their product `d_p/p`, and each has size at most one (Hasse). -/
theorem curve_charges {p : ℕ} (hp : p.Prime) :
    curveSatA E p + curveSatB E p = ((((pairN E p).1 : ℝ) / √(p : ℝ) : ℝ) : ℂ) ∧
      curveSatA E p * curveSatB E p = ((((pairN E p).2 : ℝ) / p : ℝ) : ℂ) ∧
      ‖curveSatA E p‖ ≤ 1 ∧ ‖curveSatB E p‖ ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hs1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hp.one_lt.le)
  rcases pairN_cases E hp with ⟨hd, ht⟩ | ⟨hd, ht⟩
  · -- a good prime: `d_p = p`, `t_p² ≤ 4p`
    have hd0 : (pairN E p).2 ≠ 0 := by rw [hd]; exact_mod_cast hp.ne_zero
    have hsq : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
    have h4 : (((pairN E p).1 : ℝ) / √(p : ℝ)) ^ 2 ≤ 2 ^ 2 := by
      have : (((pairN E p).1 : ℝ)) ^ 2 ≤ 4 * p := by exact_mod_cast ht
      rw [div_pow, hsq, div_le_iff₀ hp0]; linarith
    obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' h4 (by norm_num)
    have hc : Real.cos (curveAngle E p) = ((pairN E p).1 : ℝ) / √(p : ℝ) / 2 := by
      rw [curveAngle, Real.cos_arccos (by linarith) (by linarith)]
    have e1 : curveSatA E p = (Real.cos (curveAngle E p) : ℂ) + (Real.sin (curveAngle E p) : ℂ) * I := by
      rw [curveSatA, if_neg hd0, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have e2 : curveSatB E p = (Real.cos (curveAngle E p) : ℂ) - (Real.sin (curveAngle E p) : ℂ) * I := by
      rw [curveSatB, if_neg hd0, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have hnA : ‖curveSatA E p‖ = 1 := by rw [curveSatA, if_neg hd0]; exact Complex.norm_exp_ofReal_mul_I _
    have hnB : ‖curveSatB E p‖ = 1 := by
      rw [curveSatB, if_neg hd0, ← neg_mul, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _
    refine ⟨?_, ?_, hnA.le, hnB.le⟩
    · rw [e1, e2, hc]; push_cast; ring
    · have hdp : ((pairN E p).2 : ℝ) = p := by exact_mod_cast hd
      rw [hdp, div_self hp0.ne', Complex.ofReal_one, curveSatA, curveSatB, if_neg hd0, if_neg hd0, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero]
  · -- a bad prime: `d_p = 0`, `|t_p| ≤ 1`
    have hd' : ((pairN E p).2 : ℝ) = 0 := by exact_mod_cast hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [curveSatA, curveSatB, if_pos hd, if_pos hd, add_zero]
    · rw [curveSatA, curveSatB, if_pos hd, if_pos hd, mul_zero, hd', zero_div, Complex.ofReal_zero]
    · rw [curveSatA, if_pos hd, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_one hs]
      have : |((pairN E p).1 : ℝ)| ≤ 1 := by exact_mod_cast ht
      linarith
    · rw [curveSatB, if_pos hd, norm_zero]; exact zero_le_one

/-- `Λ_E(n)/√n` is at most twice Mangoldt's `Λ(n)`. -/
theorem norm_curveC_le_vm (n : ℕ) : ‖curveC E n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpk : 0 < √((p : ℝ) ^ k) := Real.sqrt_pos.2 (pow_pos hp0 k)
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp, curveC,
      curveVM_prime_pow E hp hk, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by push_cast; exact hpk)]
    have h := norm_powerSum_le E hp k
    push_cast
    calc ‖(RH.CurveZeta.powerSum (pairN E p).1 (pairN E p).2 k : ℂ)‖ * Real.log p
        ≤ 2 * √((p : ℝ) ^ k) * Real.log p := mul_le_mul_of_nonneg_right h hl
      _ = 2 * Real.log p * √((p : ℝ) ^ k) := by ring
  · rw [curveC, curveVM_of_not E hn, zero_div, norm_zero, ArithmeticFunction.vonMangoldt_apply, if_neg hn, mul_zero]

/-- At a prime the curve's weight is `a_p log p/√p`. -/
theorem primeWt_curve {p : ℕ} (hp : p.Prime) :
    primeWt (fun n => curveSatA E n + curveSatB E n) p = curveC E p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
  have hv : curveVM E p = (((pairN E p).1 : ℤ) : ℂ) * (Real.log p : ℂ) := by
    have h := curveVM_prime_pow E hp (k := 1) one_pos
    rw [pow_one] at h
    rw [h]
    congr 1
  rw [primeWt, if_pos hp, (curve_charges E hp).1, curveC, hv]
  push_cast
  field_simp

theorem thetaA_curve_eq (u : ℝ) : thetaA (fun n => curveSatA E n + curveSatB E n) u =
    ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, primeWt (fun n => curveSatA E n + curveSatB E n) k := thetaA_eq _ u

/-- **The curve's charges have square-root error**: `Σ_{p ≤ u} (t_p/√p) log p = O(√u log² u)`, with no hypothesis. -/
theorem thetaA_curve_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 16 ≤ u →
    ‖thetaA (fun n => curveSatA E n + curveSatB E n) u‖ ≤ K * (Real.sqrt u * Real.log u ^ 2) := by
  obtain ⟨C, hC, hP⟩ := curve_primeSum_bound E
  refine ⟨C + 4, by positivity, fun u hu => ?_⟩
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hL1 : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  set S := ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, curveC E n with hS
  have hpsi : ‖S‖ ≤ C * (Real.sqrt u * Real.log u ^ 2) := by
    have h0 : ‖S‖ ≤ C * Real.sqrt u * Real.log u ^ 2 := hP u (by linarith)
    linarith [show C * Real.sqrt u * Real.log u ^ 2 = C * (Real.sqrt u * Real.log u ^ 2) by ring]
  have hdiff : ‖thetaA (fun n => curveSatA E n + curveSatB E n) u - S‖ ≤ 2 * (2 * Real.sqrt u * Real.log u) := by
    rw [thetaA_curve_eq, hS, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hu1) zero_le_two)
    have hI : Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc 0 ⌊u⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter, ← hI, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hp : n.Prime
    · rw [primeWt_curve E hp, sub_self, norm_zero, if_neg (not_not.2 hp), mul_zero]
    · rw [primeWt, if_neg hp, zero_sub, norm_neg, if_pos hp]
      exact norm_curveC_le_vm E n
  have hlog : Real.log u ≤ Real.log u ^ 2 := by nlinarith
  have hsq : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  calc ‖thetaA (fun n => curveSatA E n + curveSatB E n) u‖
      = ‖S + (thetaA (fun n => curveSatA E n + curveSatB E n) u - S)‖ := by ring_nf
    _ ≤ ‖S‖ + ‖thetaA (fun n => curveSatA E n + curveSatB E n) u - S‖ := norm_add_le _ _
    _ ≤ C * (Real.sqrt u * Real.log u ^ 2) + 2 * (2 * Real.sqrt u * Real.log u) := add_le_add hpsi hdiff
    _ ≤ C * (Real.sqrt u * Real.log u ^ 2) + 4 * (Real.sqrt u * Real.log u ^ 2) := by
        have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 * Real.sqrt u)
        linarith
    _ = (C + 4) * (Real.sqrt u * Real.log u ^ 2) := by ring

/-! ## 3. The curve's Euler product -/

/-- `p^{−(u + ½)} = p^{−u}/√p`. -/
theorem cpow_shift {p : ℕ} (hp : p.Prime) (u : ℂ) :
    (p : ℂ) ^ (-(u + 1 / 2)) = (p : ℂ) ^ (-u) * ((√(p : ℝ) : ℝ) : ℂ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h : (p : ℂ) ^ (-(1 / 2 : ℂ)) = ((√(p : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl, show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hp0.le, Real.rpow_neg hp0.le, Real.sqrt_eq_rpow, Complex.ofReal_inv]
  rw [show -(u + 1 / 2) = -u + -(1 / 2 : ℂ) by ring, Complex.cpow_add _ _ hpc, h]

/-- **The curve's factor is the product of its two charges'**: `1 − t_p p^{−s} + d_p p^{−2s} = (1 − α_p p^{−u})(1 − β_p p^{−u})`,
`s = u + ½`. -/
theorem curve_factor {p : ℕ} (hp : p.Prime) (u : ℂ) :
    1 - (((pairN E p).1 : ℤ) : ℂ) * (p : ℂ) ^ (-(u + 1 / 2)) + (((pairN E p).2 : ℤ) : ℂ) * ((p : ℂ) ^ (-(u + 1 / 2))) ^ 2 =
      (1 - curveSatA E p * (p : ℂ) ^ (-u)) * (1 - curveSatB E p * (p : ℂ) ^ (-u)) := by
  obtain ⟨hs, hm, -, -⟩ := curve_charges E hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsc : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
  have hsq : ((√(p : ℝ) : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp0.le]; push_cast; rfl
  have e : (1 - curveSatA E p * (p : ℂ) ^ (-u)) * (1 - curveSatB E p * (p : ℂ) ^ (-u)) =
      1 - (curveSatA E p + curveSatB E p) * (p : ℂ) ^ (-u) + curveSatA E p * curveSatB E p * ((p : ℂ) ^ (-u)) ^ 2 := by ring
  rw [e, hs, hm, cpow_shift hp]
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  rw [← hsq]
  field_simp

/-- OpenAI's local factor is the inverse of the local polynomial at `p^{−s}`. -/
theorem localFactor_eq {p : ℕ} (hp : p.Prime) (s : ℂ) :
    OAI.NumberTheory.RankCircuits.HW.localFactor E s ⟨p, hp⟩ =
      (1 - (((pairN E p).1 : ℤ) : ℂ) * (p : ℂ) ^ (-s) + (((pairN E p).2 : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ 2)⁻¹ := by
  unfold OAI.NumberTheory.RankCircuits.HW.localFactor
  rw [OAI.NumberTheory.Transcendence.Modularity.EC.localPolynomial_eq, pairN_prime E hp]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_X_pow]
  simp only [eq_intCast]
  rfl

/-- **The curve's Euler product on `Re u > 1`**, from OpenAI's (`RH.DensityFunctional.hasProd_localFactor_lSeries`). -/
theorem curve_euler_far {z : ℂ} (hz : 1 < z.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      ((1 - curveSatA E p * (p : ℂ) ^ (-z)) * (1 - curveSatB E p * (p : ℂ) ^ (-z)))⁻¹) atTop (𝓝 (curveF E z)) := by
  have hs : 3 / 2 < (z + 1 / 2).re := by
    have : (z + 1 / 2).re = z.re + 1 / 2 := by norm_num
    rw [this]; linarith
  set f : ℕ → ℂ := fun n => if h : n.Prime then OAI.NumberTheory.RankCircuits.HW.localFactor E (z + 1 / 2) ⟨n, h⟩ else 1
  have hP : HasProd (fun p : Nat.Primes => f p) (curveF E z) := by
    have h := RH.DensityFunctional.hasProd_localFactor_lSeries E hs
    rw [← RH.DensityFunctional.curveL_eq_lSeries E hs] at h
    refine (h.congr_fun fun p => ?_)
    simp only [f, dif_pos p.2]
    rfl
  refine ((tendsto_primesBelow hP).comp (tendsto_add_atTop_nat 1)).congr fun x => ?_
  simp only [Function.comp_apply]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primesBelow hp
  simp only [f, dif_pos hp']
  rw [localFactor_eq E hp', curve_factor E hp']

/-! ## 4. The curve's gas -/

/-- **Every elliptic curve over `ℚ` is a charged gas of the primes, right of its centre**: at every `Re u > ½` the products of its
two charges tend to `L(E, u + ½)`, with nothing taken off and no hypothesis. -/
theorem curve_gas {u : ℂ} (hu : 1 / 2 < u.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      ((1 - curveSatA E p * (p : ℂ) ^ (-u)) * (1 - curveSatB E p * (p : ℂ) ^ (-u)))⁻¹) atTop (𝓝 (curveF E u)) := by
  obtain ⟨K, hK, hθ⟩ := thetaA_curve_bound E
  exact charged_euler (fun n hn => (curve_charges E hn).2.2.1) (fun n hn => (curve_charges E hn).2.2.2) hK hθ
    (differentiable_curveF E) (fun z hz => curve_euler_far E hz) hu

/-- **The curve's Euler product converges down to the centre**: `∏_{p ≤ x} (1 − t_p p^{−s} + d_p p^{−2s})^{−1} → L(E, s)` at every
`Re s > 1`. -/
theorem curve_euler_right {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      (1 - (((pairN E p).1 : ℤ) : ℂ) * (p : ℂ) ^ (-s) + (((pairN E p).2 : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ 2)⁻¹) atTop
      (𝓝 (RH.DensityFunctional.curveL E s)) := by
  have hu : 1 / 2 < (s - 1 / 2).re := by
    have : (s - 1 / 2).re = s.re - 1 / 2 := by norm_num
    rw [this]; linarith
  have h := curve_gas E hu
  rw [show curveF E (s - 1 / 2) = RH.DensityFunctional.curveL E s by
    rw [curveF, sub_add_cancel]] at h
  refine h.congr fun x => Finset.prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primesBelow hp
  rw [← curve_factor E hp', sub_add_cancel]

/-- **OpenAI's Euler product, stated for `Re s > 3/2`, converges to `L(E, s)` at every `Re s > 1`**, read on the primes below `x`. -/
theorem openai_euler_right {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      (if h : p.Prime then OAI.NumberTheory.RankCircuits.HW.localFactor E s ⟨p, h⟩ else 1)) atTop
      (𝓝 (RH.DensityFunctional.curveL E s)) := by
  refine (curve_euler_right E hs).congr fun x => Finset.prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primesBelow hp
  rw [dif_pos hp', localFactor_eq E hp']

end RH.GasCharge
