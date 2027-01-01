import Vendor.Whole.Jan01.DeepCentre.InputQuarter
import Vendor.Whole.Dec28.DensityFabric.MertensCentre
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDProof
import Vendor.Whole.Dec31.DeepLine.Moments
import Vendor.Whole.Jan01.DeepCentre.CentreEuler
import Vendor.Whole.Jan01.DeepCentre.CentreMoments

/-!
# DeepCentre.CentreJoin: Birch and Swinnerton-Dyer's product at the centre is Conrad's condition for the curve

`RH.DensityFabric.DeepRHCentre c r C` (Dec28) is Birch and Swinnerton-Dyer's original observation as a named statement:
`∏_{p ≤ x} N_p/p ~ C (log x)^r`, with `N_p/p = 1 − c_p/√p + 1/p` (`centreProduct`). For every elliptic curve over `ℚ`, with its own
coefficients `c_p = a_p/√p` (`cE`):

* **`deepRHCentre_iff`**: given `Centre.SymSquarePNT E` (`Σ_{√x<p≤x} (c_p² − 1)/p → 0`, the prime number theorem for
  `L(Sym² E, s)`, a named hypothesis: not in the tree), it holds with the rank as exponent, for some `C > 0`, iff
  `Σ_{n ≤ x} Λ_E(n)/√n = o(√x log x)` (`CurvePsiLittleO`, Kuo–Murty's and Conrad's deep form at the centre). The central zero, of order the rank
  (`RH.DensityFunctional.order_curveL_eq_finrank`, weakBSD), gives the `r log log x` of the logarithm exactly, as a zero on the line
  does in `RH.DeepLine.ZeroAtLine`; the prime squares past `√x` give Conrad's `√2` (`Σ_{√x<p≤x} (c_p² − 2)/(2p) → −½ log 2`).
* **`deepRHCentre_exponent`**: if the product asymptotic holds with some exponent `r`, then `r` is the rank (Goldfeld), with no
  further hypothesis: the squares' tail is bounded, and `r ≠ rank` would leave `(rank − r) log log x` in the boundary term
  `S(x)/(√x log x)`, whose averages over `[x, 2x]` tend to `0` (`Centre.avg_boundaryC_tendsto`).

The pieces: `CentreIntegral.lean` (partial summation, the central zero's `log log`, the other zeros' convergent integral, the
front average), `CentreEuler.lean` (the log of the product against the Euler log: primes, squares, cubes on, bad primes),
`CentreMoments.lean` (the moments). Input: `explicitFormula_curve` (`InputQuarter.lean`).
* **`deepRHCentre_of_subGaussian`**: it follows from sub-Gaussian moments of the curve's sum (`CurveSubGaussian`), with `SymSquarePNT`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepCentre

open Filter Topology RH.CurveExplicit

/-- The rank of `E(ℚ)`. -/
abbrev rank (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℕ := Module.finrank ℤ E.toAffine.Point

/-- The curve's coefficient at the centre, `c_p = a_p/√p` at a prime (`Λ_E(p)/√p = a_p log p/√p`). -/
def cE (E : WeierstrassCurve ℚ) (p : ℕ) : ℝ := (curveC E p).re / Real.log p

/-- The curve's sum `Σ_{n ≤ x} Λ_E(n)/√n`. -/
def SE (E : WeierstrassCurve ℚ) (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, curveC E n

/-- **Conrad's condition for the curve**: `Σ_{n ≤ x} Λ_E(n)/√n = o(√x log x)`. -/
def CurvePsiLittleO (E : WeierstrassCurve ℚ) : Prop :=
  Tendsto (fun x : ℝ => ‖SE E x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0)

/-- The `2k`-th moment of the curve's sum over `[X, X²]`, as `RH.DeepLine.Moments.moment`. -/
def curveMoment (E : WeierstrassCurve ℚ) (k : ℕ) (X : ℝ) : ENNReal :=
  ∫⁻ u in Set.Icc X (X ^ 2), ENNReal.ofReal ((‖SE E u‖ / Real.sqrt u) ^ (2 * k) / u)

/-- **Sub-Gaussian moments for the curve** (named, open), as `RH.DeepLine.Moments.SubGaussianMoments`. -/
def CurveSubGaussian (E : WeierstrassCurve ℚ) : Prop :=
  ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    curveMoment E ⌊Real.log X⌋₊ X ≤ ENNReal.ofReal (Real.log X * (C * ⌊Real.log X⌋₊) ^ ⌊Real.log X⌋₊)

theorem abs_cE_le (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : |cE E p| ≤ 2 :=
  Centre.abs_coefE_le E p

/-! ### The joins -/

section Joins

open RH.DeepCentre.Centre RH.DeepLine.ZeroDist RH.DeepLine.EulerLog RH.DensityFabric MeasureTheory

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The curve's explicit formula at `Re = ¼` (`explicitFormula_curve`) in the form `Centre.ExplicitQuarter`. -/
lemma explicitQuarter_curve : ExplicitQuarter (explicitInput_curve E) := by
  obtain ⟨C, hC⟩ := explicitFormula_curve E
  exact ⟨C, hC⟩

/-- **The order of `L(E, u + ½)` at the centre `u = ½` is the rank** (`order_curveL_eq_finrank`, weakBSD). -/
lemma order_centre : analyticOrderNatAt (curveF E) (sPt 0) = rank E := by
  have h : analyticOrderAt (curveF E) (sPt 0) = analyticOrderAt (RH.DensityFunctional.curveL E) 1 := by
    have := analyticOrderAt_comp_of_deriv_ne_zero (f := RH.DensityFunctional.curveL E) (g := fun u : ℂ => u + 1 / 2)
      (z₀ := sPt 0) (by fun_prop) (by simp)
    rw [sPt_zero] at this ⊢
    convert this using 2
    · rfl
    · norm_num
  have h2 := RH.DensityFunctional.order_curveL_eq_finrank E
  unfold analyticOrderNatAt at h2 ⊢
  rw [h]
  exact h2

/-- The boundary term `S(x) x^{−½}/log x`. -/
def Bfun (x : ℝ) : ℂ := Ssum (curveC E) x * Gw 0 x

lemma Gw_real {x : ℝ} (hx : 0 ≤ x) : Gw 0 x = ((x ^ (-(1 / 2 : ℝ)) / Real.log x : ℝ) : ℂ) := by
  unfold Gw
  rw [sPt_zero, Complex.ofReal_div, Complex.ofReal_cpow hx]
  push_cast
  ring_nf

lemma Bfun_real {x : ℝ} (hx : 0 ≤ x) : Bfun E x = ((Bfun E x).re : ℂ) := by
  have hS : Ssum (curveC E) x = ((Ssum (curveC E) x).re : ℂ) :=
    Complex.ext (by simp) (by simp [Ssum, Complex.im_sum, curveC_im])
  unfold Bfun
  rw [hS, Gw_real hx]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

lemma norm_Bfun {x : ℝ} (hx : 1 < x) : ‖Bfun E x‖ = ‖SE E x‖ / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hr : x ^ (-(1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
  unfold Bfun
  rw [norm_mul, norm_Gw 0 hx, hr]
  change ‖SE E x‖ * ((Real.sqrt x)⁻¹ / Real.log x) = ‖SE E x‖ / (Real.sqrt x * Real.log x)
  field_simp

lemma psiLittleO_iff : CurvePsiLittleO E ↔ Tendsto (Bfun E) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  unfold CurvePsiLittleO
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (norm_Bfun E hx).symm

/-- The convergent part: the primes' `e_p` and the cubes on. -/
def convE (N : ℕ) : ℝ := ∑ p ∈ primesUpTo N, eP E p + (∑ n ∈ Finset.Icc 1 N, gC E n).re

lemma convE_tendsto : ∃ L : ℝ, Tendsto (convE E) atTop (𝓝 L) := by
  have h1 := (summable_eP E).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hg0 : gC E 0 = 0 := by simp [gC, aC, curveC_zero]
  have h2 := (summable_gC E).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨_, (h1.add ((Complex.continuous_re.tendsto _).comp h2)).congr fun N => ?_⟩
  simp only [Function.comp, convE]
  rw [RH.DeepLine.CharJoin.sum_Icc_one_eq_range _ hg0, primesUpTo, Finset.sum_filter]

lemma centreProduct_pos (N : ℕ) : 0 < centreProduct (cE E) N :=
  Finset.prod_pos fun p hp => eulerInvCentre_pos (abs_cE_le E p) (Finset.mem_filter.1 hp).2.two_le

lemma log_centreProduct (N : ℕ) : Real.log (centreProduct (cE E) N) = logP E N :=
  Real.log_prod fun p hp => (eulerInvCentre_pos (abs_cE_le E p) (Finset.mem_filter.1 hp).2.two_le).ne'

/-- The Euler log's integral with the central zero's `log log`. -/
def Jfun (x : ℝ) : ℂ :=
  Jc (curveC E) x + (analyticOrderNatAt (curveF E) (sPt 0) : ℂ) * ((Real.log (Real.log x) : ℝ) : ℂ)

/-- **The identity at the centre**: `Re B(x) = conv − tail − log ∏ − Re(J + m₀ log log x) + m₀ log log x`. -/
lemma key {x : ℝ} (hx : 2 ≤ x) :
    (Bfun E x).re = convE E ⌊x⌋₊ - tailE E ⌊x⌋₊ - logP E ⌊x⌋₊ - (Jfun E x).re +
      (analyticOrderNatAt (curveF E) (sPt 0) : ℝ) * Real.log (Real.log x) := by
  have h1 := logP_add_eulerLog E ⌊x⌋₊
  have h2 := eulerLogC_eq (a := curveC E) (curveC_zero E) (curveC_one E) x hx
  have h3 : eulerLogC (curveC E) (⌊x⌋₊ : ℝ) = eulerLogC (curveC E) x := by
    unfold eulerLogC; rw [Nat.floor_natCast]
  rw [h3, h2, Complex.add_re] at h1
  have hJ : (Jfun E x).re = (Jc (curveC E) x).re +
      (analyticOrderNatAt (curveF E) (sPt 0) : ℝ) * Real.log (Real.log x) := by
    simp [Jfun]
  unfold convE
  rw [hJ]
  unfold Bfun
  linarith

lemma D_tendsto {r : ℕ} {C : ℝ} (h : DeepRHCentre (cE E) r C) :
    Tendsto (fun N : ℕ => logP E N - r * Real.log (Real.log N)) atTop (𝓝 (Real.log C)) := by
  refine (h.2.log h.1.ne').congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with N hN
  rw [Real.log_div (centreProduct_pos E N).ne' (pow_ne_zero _ hN.ne'), Real.log_pow, log_centreProduct]

lemma of_D_tendsto {r : ℕ} {L : ℝ} (h : Tendsto (fun N : ℕ => logP E N - r * Real.log (Real.log N)) atTop (𝓝 L)) :
    DeepRHCentre (cE E) r (Real.exp L) := by
  refine ⟨Real.exp_pos L, ((Real.continuous_exp.tendsto L).comp h).congr' ?_⟩
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with N hN
  simp only [Function.comp]
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hN, ← log_centreProduct, Real.exp_log (centreProduct_pos E N)]

end Joins

open RH.DeepCentre.Centre RH.DeepLine.ZeroDist RH.DeepLine.EulerLog RH.DensityFabric MeasureTheory

/-- `log log x − log log ⌊x⌋ → 0`. -/
lemma loglog_floor : Tendsto (fun x : ℝ => Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊)) atTop (𝓝 0) := by
  have hN : Tendsto (fun x : ℝ => Real.log ⌊x⌋₊) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
  refine squeeze_zero' ?_ ?_ hN.inv_tendsto_atTop
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h2 : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx : ((2 : ℕ) : ℝ) ≤ x)
    have hl : 0 < Real.log ⌊x⌋₊ := Real.log_pos (by linarith)
    have hle : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
    linarith [Real.log_le_log hl hle]
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h2 : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx : ((2 : ℕ) : ℝ) ≤ x)
    have hl : 0 < Real.log ⌊x⌋₊ := Real.log_pos (by linarith)
    have hle : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
    have hx2 : x ≤ 2 * ⌊x⌋₊ := by linarith [Nat.lt_floor_add_one x]
    have hup : Real.log x ≤ Real.log ⌊x⌋₊ + 1 := by
      have := Real.log_le_log (by linarith) hx2
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [Real.log_two_lt_d9]
    have hq := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < Real.log x) hl)
    rw [Real.log_div (by linarith) hl.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ (Real.log ⌊x⌋₊)⁻¹ := by
      rw [div_sub_one hl.ne', div_le_iff₀ hl, inv_mul_cancel₀ hl.ne']; linarith
    show Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊) ≤ (Real.log ⌊x⌋₊)⁻¹
    linarith

/-- A real function `≥ 1` far out does not have front averages tending to `0`. -/
lemma not_avg_tendsto_zero {f : ℝ → ℝ} (hf : ∀ x : ℝ, 2 ≤ x → IntervalIntegrable f MeasureTheory.volume x (2 * x))
    (hA : Tendsto (fun x : ℝ => (1 / x) * ∫ v in x..(2 * x), f v) atTop (𝓝 0)) (h1 : ∀ᶠ v in atTop, 1 ≤ f v) :
    False := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 h1
  obtain ⟨x, hx1, hx2⟩ := ((hA.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    (eventually_ge_atTop (max x₀ 2))).exists
  have hx0 : 0 < x := by linarith [le_max_right x₀ 2]
  have hxx : x ≤ 2 * x := by linarith
  have hint : ∫ v in x..(2 * x), (1 : ℝ) ≤ ∫ v in x..(2 * x), f v :=
    intervalIntegral.integral_mono_on hxx intervalIntegrable_const (hf x (le_of_max_le_right hx2))
      fun v hv => hx₀ v ((le_of_max_le_left hx2).trans hv.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint
  have : 1 ≤ (1 / x) * ∫ v in x..(2 * x), f v := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hx0]; linarith
  linarith

/-- **Birch and Swinnerton-Dyer's product at the centre is Conrad's condition for the curve.**

Corrected statement: with the named hypothesis `SymSquarePNT E` (`Σ_{√x<p≤x} (c_p² − 1)/p → 0`, the prime number theorem for
`L(Sym² E, s)`, not in the tree). The prime squares past the cutoff enter the product and not `Σ_{n ≤ x} Λ_E(n)/√n`, and the
iff needs their sum to converge; without a Rankin–Selberg input it is not known to. -/
theorem deepRHCentre_iff (E : WeierstrassCurve ℚ) [E.IsElliptic] (hS : Centre.SymSquarePNT E) :
    (∃ C : ℝ, RH.DensityFabric.DeepRHCentre (cE E) (rank E) C) ↔ CurvePsiLittleO E := by
  obtain ⟨L1, hL1⟩ := convE_tendsto E
  obtain ⟨τ, hτ⟩ := tail_tendsto E hS
  obtain ⟨J, hJ⟩ := Jc_tendsto (explicitInput_curve E) (explicitQuarter_curve E)
  have hJ' : Tendsto (fun x => (Jfun E x).re) atTop (𝓝 J.re) := (Complex.continuous_re.tendsto J).comp hJ
  have hm := order_centre E
  have hfl : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  rw [psiLittleO_iff]
  constructor
  · rintro ⟨C, hD⟩
    have hDr := D_tendsto E hD
    have hre : Tendsto (fun x => (Bfun E x).re) atTop
        (𝓝 (L1 - τ - Real.log C - J.re + (rank E : ℝ) * 0)) := by
      refine ((((hL1.comp hfl).sub (hτ.comp hfl)).sub (hDr.comp hfl)).sub hJ' |>.add
        (loglog_floor.const_mul (rank E : ℝ))).congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      rw [key E hx, hm]
      simp only [Function.comp]
      ring
    set L := L1 - τ - Real.log C - J.re + (rank E : ℝ) * 0
    have hB : Tendsto (Bfun E) atTop (𝓝 (L : ℂ)) := by
      refine ((Complex.continuous_ofReal.tendsto _).comp hre).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (Bfun_real E hx).symm
    have havg := avg_tendsto_of_tendsto hB (fun x hx => boundary_ii (curveC E) hx)
    have h0 := tendsto_nhds_unique havg (avg_boundaryC_tendsto (explicitInput_curve E) (explicitQuarter_curve E))
    rw [← h0]
    exact hB
  · intro hB
    have hre : Tendsto (fun x => (Bfun E x).re) atTop (𝓝 0) := by
      have := (Complex.continuous_re.tendsto 0).comp hB
      rw [Complex.zero_re] at this
      exact this
    have hDx : Tendsto (fun x : ℝ => logP E ⌊x⌋₊ - (rank E : ℝ) * Real.log (Real.log (⌊x⌋₊ : ℝ))) atTop
        (𝓝 (L1 - τ - 0 - J.re + (rank E : ℝ) * 0)) := by
      refine ((((hL1.comp hfl).sub (hτ.comp hfl)).sub hre).sub hJ' |>.add
        (loglog_floor.const_mul (rank E : ℝ))).congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have := key E hx
      rw [hm] at this
      simp only [Function.comp]
      linarith
    have hDN : Tendsto (fun N : ℕ => logP E N - (rank E : ℝ) * Real.log (Real.log N)) atTop
        (𝓝 (L1 - τ - 0 - J.re + (rank E : ℝ) * 0)) := (hDx.comp tendsto_natCast_atTop_atTop).congr fun N => by
      simp only [Function.comp, Nat.floor_natCast]
    exact ⟨_, of_D_tendsto E hDN⟩

/-- **The exponent is the rank** (Goldfeld). No hypothesis: the squares' tail is bounded (`Centre.tail_bounded`), and a
wrong exponent would leave `(m₀ − r) log log x` in the boundary term, whose front averages tend to `0`. -/
theorem deepRHCentre_exponent (E : WeierstrassCurve ℚ) [E.IsElliptic] {r : ℕ} {C : ℝ}
    (h : RH.DensityFabric.DeepRHCentre (cE E) r C) : r = rank E := by
  obtain ⟨L1, hL1⟩ := convE_tendsto E
  obtain ⟨M, hM⟩ := tail_bounded E
  obtain ⟨J, hJ⟩ := Jc_tendsto (explicitInput_curve E) (explicitQuarter_curve E)
  have hJ' : Tendsto (fun x => (Jfun E x).re) atTop (𝓝 J.re) := (Complex.continuous_re.tendsto J).comp hJ
  have hm := order_centre E
  have hfl : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hDr := D_tendsto E h
  set m₀ := analyticOrderNatAt (curveF E) (sPt 0) with hm₀
  -- `Re B = (m₀ − r) log log x + Q + (−tail)`, `Q` convergent
  have hQ : Tendsto (fun x : ℝ => convE E ⌊x⌋₊ - (logP E ⌊x⌋₊ - r * Real.log (Real.log (⌊x⌋₊ : ℝ))) -
      (Jfun E x).re + (r : ℝ) * (Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊))) atTop
      (𝓝 (L1 - Real.log C - J.re + (r : ℝ) * 0)) :=
    (((hL1.comp hfl).sub (hDr.comp hfl)).sub hJ').add (loglog_floor.const_mul (r : ℝ))
  set Lq := L1 - Real.log C - J.re + (r : ℝ) * 0
  have hQb := hQ.eventually (Metric.ball_mem_nhds Lq one_pos)
  have hlin : ∀ᶠ x in atTop, |(Bfun E x).re - ((m₀ : ℝ) - r) * Real.log (Real.log x) - Lq| ≤ M + 1 := by
    filter_upwards [hQb, eventually_ge_atTop (2 : ℝ)] with x hq hx
    rw [Real.dist_eq] at hq
    have hk := key E hx
    have ht := hM ⌊x⌋₊
    rw [abs_le] at ht ⊢
    have hq' := abs_lt.1 hq
    constructor <;> nlinarith [hq'.1, hq'.2]
  have hll : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  -- the real front averages of `Re B` tend to `0`
  have havgC := avg_boundaryC_tendsto (explicitInput_curve E) (explicitQuarter_curve E)
  have hii : ∀ x : ℝ, 2 ≤ x → IntervalIntegrable (fun v => (Bfun E v).re) volume x (2 * x) := by
    intro x hx
    have h := boundary_ii (curveC E) hx
    exact ⟨h.1.re, h.2.re⟩
  have havgR : Tendsto (fun x : ℝ => (1 / x) * ∫ v in x..(2 * x), (Bfun E v).re) atTop (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp havgC
    rw [Complex.zero_re] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxx : x ≤ 2 * x := by linarith
    have hint : ∫ v in x..(2 * x), Ssum (curveC E) v * Gw 0 v = ((∫ v in x..(2 * x), (Bfun E v).re : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hxx] at hv
      exact Bfun_real E (by linarith [hv.1])
    simp only [Function.comp]
    rw [hint, show (1 / (x : ℂ)) = ((1 / x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
  by_contra hne
  have hne' : m₀ ≠ r := by rw [hm]; exact fun h' => hne h'.symm
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hLq := neg_abs_le Lq
  have hLq' := le_abs_self Lq
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · -- `Re B → −∞`
    refine not_avg_tendsto_zero (f := fun v => -(Bfun E v).re) (fun x hx => (hii x hx).neg) ?_ ?_
    · have := havgR.neg
      rw [neg_zero] at this
      refine this.congr fun x => ?_
      rw [intervalIntegral.integral_neg]; ring
    · filter_upwards [hlin, hll.eventually_ge_atTop (|Lq| + M + 2)] with x hx hl
      rw [abs_le] at hx
      have : ((m₀ : ℝ) - r) * Real.log (Real.log x) ≤ -Real.log (Real.log x) := by
        have h1 : (m₀ : ℝ) - r ≤ -1 := by
          have : (m₀ : ℝ) + 1 ≤ r := by exact_mod_cast hlt
          linarith
        have h0 : 0 ≤ Real.log (Real.log x) := by linarith [abs_nonneg Lq]
        nlinarith
      linarith
  · refine not_avg_tendsto_zero (f := fun v => (Bfun E v).re) hii havgR ?_
    filter_upwards [hlin, hll.eventually_ge_atTop (|Lq| + M + 2)] with x hx hl
    rw [abs_le] at hx
    have : Real.log (Real.log x) ≤ ((m₀ : ℝ) - r) * Real.log (Real.log x) := by
      have h1 : 1 ≤ (m₀ : ℝ) - r := by
        have : (r : ℝ) + 1 ≤ m₀ := by exact_mod_cast hgt
        linarith
      have h0 : 0 ≤ Real.log (Real.log x) := by linarith [abs_nonneg Lq]
      nlinarith
    linarith

/-- **Conrad's condition for the curve from its moments.** -/
theorem curvePsiLittleO_of_subGaussian (E : WeierstrassCurve ℚ) [E.IsElliptic] (h : CurveSubGaussian E) :
    CurvePsiLittleO E := by
  obtain ⟨C, X₀, hC⟩ := h
  exact Centre.littleO_of_subGaussianC (norm_curveC_le E) ⟨C, X₀, hC⟩

/-- **Birch and Swinnerton-Dyer's product at the centre from the moments** (with `SymSquarePNT`, as `deepRHCentre_iff`). -/
theorem deepRHCentre_of_subGaussian (E : WeierstrassCurve ℚ) [E.IsElliptic] (hS : Centre.SymSquarePNT E)
    (h : CurveSubGaussian E) :
    ∃ C : ℝ, RH.DensityFabric.DeepRHCentre (cE E) (rank E) C :=
  (deepRHCentre_iff E hS).2 (curvePsiLittleO_of_subGaussian E h)

end RH.DeepCentre

