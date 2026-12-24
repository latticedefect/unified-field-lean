import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The horizon's area from the metric, the first law and Smarr's formula

The area element `√(g_θθ g_φφ)` of the metric induced on `r = r₀`, `t` constant, at a root `r₀` of `Δ`, is `(r₀² + a²) sin θ`, so its
integral over the sphere is `4π(r₀² + a²)`: the tree's `RH.FabricEntropy.area` at `r₊` and `innerArea` at `r₋`. As functions of the
two independent variables `(M, J)`, `a = J/M`, on `0 < M`, `|J| < M²`, the area has the derivative `(8π/κ₊) dM − (8π Ω₊/κ₊) dJ`
(`first_law`), and `M = κ₊ A/(4π) + 2 Ω₊ J` (`smarr`). The CFT temperatures of `RH.KerrCFT` are `T_R = κ₊/(2π Ω₊)` and
`T_L = T_R (A₊ + A₋)/(A₊ − A₋)`.

On the proof path: the entropy `A/4`, the temperature and the angular velocity of the record are tied to the metric and to each other
by the first law in both variables.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Horizon

open Real Matrix Set MeasureTheory RH.QueensKerr RH.KerrComplexTime RH.FabricEntropy

variable {M a r₀ : ℝ}

/-! ## The area -/

/-- **The area element at a root of `Δ`** is `(r₀² + a²)|sin θ|`. -/
theorem sqrt_induced_root (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) (θ : ℝ) :
    √(kerr M a r₀ θ 0 0 1 0 * kerr M a r₀ θ 0 0 0 1) = (r₀ ^ 2 + a ^ 2) * |sin θ| := by
  have hS := (Sig_pos hr a θ).ne'
  have hX : a ^ 2 * sin θ ^ 2 = r₀ ^ 2 + a ^ 2 - Sig a r₀ θ := by
    unfold Sig; linear_combination a ^ 2 * sin_sq_add_cos_sq θ
  have e : kerr M a r₀ θ 0 0 1 0 * kerr M a r₀ θ 0 0 0 1 = ((r₀ ^ 2 + a ^ 2) * sin θ) ^ 2 := by
    have e0 : r₀ ^ 2 + a ^ 2 * cos θ ^ 2 = Sig a r₀ θ := rfl
    have e1 : kerr M a r₀ θ 0 0 1 0 = Sig a r₀ θ := by simp [kerr, e0]
    have e2 : kerr M a r₀ θ 0 0 0 1 =
        sin θ ^ 2 * (r₀ ^ 2 + a ^ 2 + (r₀ ^ 2 + a ^ 2) * a ^ 2 * sin θ ^ 2 / Sig a r₀ θ) := by simp [kerr, e0, ← h0]
    rw [e1, e2]
    generalize Sig a r₀ θ = S at *
    have e3 : S * (sin θ ^ 2 * (r₀ ^ 2 + a ^ 2 + (r₀ ^ 2 + a ^ 2) * a ^ 2 * sin θ ^ 2 / S)) =
        sin θ ^ 2 * (r₀ ^ 2 + a ^ 2) * (S + a ^ 2 * sin θ ^ 2) := by field_simp
    rw [e3]
    linear_combination (sin θ ^ 2 * (r₀ ^ 2 + a ^ 2)) * hX
  rw [e, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < r₀ ^ 2 + a ^ 2)]

/-- **The area of the sphere `r = r₀` at a root of `Δ`** is `4π(r₀² + a²)`. -/
theorem area_root (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) :
    ∫ _φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π, √(kerr M a r₀ θ 0 0 1 0 * kerr M a r₀ θ 0 0 0 1) =
      4 * π * (r₀ ^ 2 + a ^ 2) := by
  have h1 : ∫ θ in (0 : ℝ)..π, √(kerr M a r₀ θ 0 0 1 0 * kerr M a r₀ θ 0 0 0 1) = (r₀ ^ 2 + a ^ 2) * 2 := by
    have h2 : ∫ θ in (0 : ℝ)..π, (r₀ ^ 2 + a ^ 2) * sin θ = (r₀ ^ 2 + a ^ 2) * 2 := by
      rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]; norm_num
    rw [← h2]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le pi_pos.le] at hθ
    show √_ = _
    rw [sqrt_induced_root hr h0, abs_of_nonneg (sin_nonneg_of_mem_Icc hθ)]
  rw [h1, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **The tree's area is the area of the outer horizon in the metric.** -/
theorem area_eq_integral (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    ∫ _φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π, √(horE M a θ * horG M a θ) = area M a :=
  area_root (rp_pos hM a) (rp_sq_add h ha)

/-- The metric that Kerr induces on the inner horizon `r = r₋` at a constant time: the `dθ²` coefficient. -/
def innerE (M a θ : ℝ) : ℝ := kerr M a (rm M a) θ 0 0 1 0

/-- Its `dφ²` coefficient. -/
def innerG (M a θ : ℝ) : ℝ := kerr M a (rm M a) θ 0 0 0 1

theorem rm_pos' (ha : 0 < a) (h : a ≤ M) : 0 < rm M a := by
  have h1 := rp_mul_rm h ha.le
  have h2 := rp_pos (ha.trans_le h) a
  by_contra h3
  nlinarith [mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 h3)), pow_pos ha 2]

/-- **The tree's inner area is the area of the inner horizon in the metric.** -/
theorem innerArea_eq_integral (ha : 0 < a) (h : a ≤ M) :
    ∫ _φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π, √(innerE M a θ * innerG M a θ) = innerArea M a :=
  area_root (rm_pos' ha h) (rm_sq_add h ha.le)

/-- **The same area from the metric field**: the root of the determinant of its `(θ, φ)` block at `r = r₊`. -/
theorem area_eq_integral_kerrBL (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) (t : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π,
      √(((kerrBL M a ![t, rp M a, θ, φ]).submatrix ![2, 3] ![2, 3]).det) = area M a := by
  rw [← area_eq_integral ha h hM]
  congr 1; funext φ; congr 1; funext θ; congr 1
  rw [Matrix.det_fin_two]
  simp [kerrBL, horE, horG, kerr, Sig]

/-! ## The first law -/

/-- The spin parameter `a = J/M`. -/
def spin (x : ℝ × ℝ) : ℝ := x.2 / x.1

/-- The sub-extremal region of `(M, J)`: `0 < M`, `|J| < M²`. -/
def subExtremal : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ |x.2| < x.1 ^ 2}

theorem subExtremal_isOpen : IsOpen subExtremal :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (continuous_snd.abs) (continuous_fst.pow 2))

/-- The region is the one of a hole of mass `M`, spin `|a| < M` and the tree's angular momentum `J = Ma`. -/
theorem mem_subExtremal_iff {M a : ℝ} (hM : 0 < M) : (M, angMom M a) ∈ subExtremal ↔ |a| < M := by
  simp only [subExtremal, Set.mem_ofPred_eq, angMom, abs_mul, abs_of_pos hM, hM, true_and, pow_two]
  exact mul_lt_mul_iff_right₀ hM

theorem spin_angMom {M : ℝ} (hM : M ≠ 0) (a : ℝ) : spin (M, angMom M a) = a := by simp [spin, angMom, hM]

theorem angMom_spin {x : ℝ × ℝ} (hx : x.1 ≠ 0) : angMom x.1 (spin x) = x.2 := by
  unfold angMom spin; field_simp

theorem disc_quartic {x : ℝ × ℝ} (hx : x ∈ subExtremal) : 0 < x.1 ^ 4 - x.2 ^ 2 := by
  have := pow_lt_pow_left₀ hx.2 (abs_nonneg _) two_ne_zero
  rw [sq_abs] at this
  nlinarith

/-- `D = √(M⁴ − J²)/M`. -/
theorem D_spin {x : ℝ × ℝ} (hx : x ∈ subExtremal) : D x.1 (spin x) = √(x.1 ^ 4 - x.2 ^ 2) / x.1 := by
  have hM : 0 < x.1 := hx.1
  unfold D spin
  rw [show x.1 ^ 2 - (x.2 / x.1) ^ 2 = (x.1 ^ 4 - x.2 ^ 2) / x.1 ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hM.le]

theorem spin_sq_lt {x : ℝ × ℝ} (hx : x ∈ subExtremal) : (spin x) ^ 2 < x.1 ^ 2 := by
  have hM : 0 < x.1 := hx.1
  have := disc_quartic hx
  unfold spin
  rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith

/-- `r₊² + a² = 2 (M² + √(M⁴ − J²))`. -/
theorem rp_sq_add_spin {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    rp x.1 (spin x) ^ 2 + spin x ^ 2 = 2 * (x.1 ^ 2 + √(x.1 ^ 4 - x.2 ^ 2)) := by
  have hM : 0 < x.1 := hx.1
  have hw := Real.sq_sqrt (disc_quartic hx).le
  unfold rp
  rw [D_spin hx, spin]
  generalize √(x.1 ^ 4 - x.2 ^ 2) = w at *
  field_simp
  linear_combination hw

/-- The area as a function of `(M, J)`: `8π(M² + √(M⁴ − J²))`. -/
theorem area_spin {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    area x.1 (spin x) = 8 * π * (x.1 ^ 2 + √(x.1 ^ 4 - x.2 ^ 2)) := by
  rw [area, rp_sq_add_spin hx]; ring

/-- `κ₊ = √(M⁴ − J²)/(2M(M² + √(M⁴ − J²)))`. -/
theorem kp_spin {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    kp x.1 (spin x) = √(x.1 ^ 4 - x.2 ^ 2) / (2 * x.1 * (x.1 ^ 2 + √(x.1 ^ 4 - x.2 ^ 2))) := by
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  rw [kp, rp_sq_add_spin hx, show rp x.1 (spin x) - rm x.1 (spin x) = 2 * D x.1 (spin x) by unfold rp rm; ring, D_spin hx]
  field_simp

/-- `Ω₊ = J/(2M(M² + √(M⁴ − J²)))`. -/
theorem omp_spin {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    omp x.1 (spin x) = x.2 / (2 * x.1 * (x.1 ^ 2 + √(x.1 ^ 4 - x.2 ^ 2))) := by
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  rw [omp, rp_sq_add_spin hx, spin]
  field_simp

/-- **The first law in two independent variables**: on the sub-extremal region the area, as a function of `(M, J)` with `a = J/M`, has
the derivative `dA = (8π/κ₊) dM − (8π Ω₊/κ₊) dJ`. -/
theorem first_law {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    HasFDerivAt (fun y : ℝ × ℝ => area y.1 (spin y))
      ((8 * π / kp x.1 (spin x)) • ContinuousLinearMap.fst ℝ ℝ ℝ
        - (8 * π * omp x.1 (spin x) / kp x.1 (spin x)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have hM : 0 < x.1 := hx.1
  have hd := disc_quartic hx
  have hw := Real.sqrt_pos.2 hd
  have hf : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have hs : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have h1 := (((hf.pow 4).sub (hs.pow 2)).sqrt hd.ne')
  have h2 := ((hf.pow 2).add h1).const_mul (8 * π)
  refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [subExtremal_isOpen.mem_nhds hx] with y hy using area_spin hy
  · rw [kp_spin hx, omp_spin hx]
    generalize √(x.1 ^ 4 - x.2 ^ 2) = w at *
    ext <;> (simp; field_simp; try ring)

/-- The first law solved for the mass: `dM = (κ₊/8π) dA + Ω₊ dJ` along any direction `v` of the `(M, J)` plane. -/
theorem first_law_mass {x : ℝ × ℝ} (hx : x ∈ subExtremal) (v : ℝ × ℝ) :
    v.1 = kp x.1 (spin x) / (8 * π) * fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x v + omp x.1 (spin x) * v.2 := by
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  have hk : kp x.1 (spin x) ≠ 0 := by rw [kp_spin hx]; positivity
  rw [(first_law hx).fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  have := pi_pos.ne'
  field_simp
  ring

/-- **Smarr's formula** `M = κ₊ A/(4π) + 2 Ω₊ J`. -/
theorem smarr {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    x.1 = kp x.1 (spin x) * area x.1 (spin x) / (4 * π) + 2 * omp x.1 (spin x) * x.2 := by
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  have hw2 := Real.sq_sqrt (disc_quartic hx).le
  rw [kp_spin hx, area_spin hx, omp_spin hx]
  generalize √(x.1 ^ 4 - x.2 ^ 2) = w at *
  have := pi_pos.ne'
  field_simp
  linear_combination -8 * hw2

/-- Smarr's formula at mass `M` and spin `a`, with the tree's `angMom`. -/
theorem smarr_angMom (ha : 0 ≤ a) (h : a < M) :
    M = kp M a * area M a / (4 * π) + 2 * omp M a * angMom M a := by
  have hM := ha.trans_lt h
  have := smarr ((mem_subExtremal_iff hM).2 (by rwa [abs_of_nonneg ha]))
  simpa only [spin_angMom hM.ne'] using this

/-! ## The temperatures of the CFT -/

/-- **The right temperature is the surface gravity over the angular velocity**: `T_R = κ₊/(2π Ω₊)`. -/
theorem tR_eq (ha : 0 < a) (h : a ≤ M) : RH.KerrCFT.tR M a = kp M a / (2 * π * omp M a) := by
  have hr := rp_pos (ha.trans_le h) a
  have := pi_pos.ne'
  unfold RH.KerrCFT.tR kp omp
  field_simp
  ring

/-- **The left temperature is the right one times the ratio of the areas**: `T_L (A₊ − A₋) = T_R (A₊ + A₋)`. -/
theorem tL_mul_area (ha : 0 < a) (h : a ≤ M) :
    RH.KerrCFT.tL M a * (area M a - innerArea M a) = RH.KerrCFT.tR M a * (area M a + innerArea M a) := by
  unfold RH.KerrCFT.tL RH.KerrCFT.tR area innerArea
  rw [rp_sq_add h ha.le, rm_sq_add h ha.le]
  ring

end RH.GravityLaw.Horizon
