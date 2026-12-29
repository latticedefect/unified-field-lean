import Vendor.Whole.Dec28.TwistedTime.ComplexTime
import Vendor.FLT.Definitions.Def_PeriodPair_Uniformization
import Vendor.FLT.Theorems.Thm_PeriodPair_exists_variableChange_smul_weierstrassCurve_eq
import Vendor.FLT.Theorems.Thm_PeriodPair_isUniformization_toPoint
import Vendor.FLT.Theorems.Thm_PeriodPair_discriminant_ne_zero

/-!
# Time is a torus: the scale factor over complex time exists, and its periods are a lattice

For `K² ≠ 4` the equation `a'² = a⁴ − K a² + 1` with the bang at `0` has a meromorphic solution on all of `ℂ` (`exists_aeon`). It is

  `a = −2 (℘ − K/6) / ℘'`

for the lattice with `g₂ = 1 + K²/12`, `g₃ = K³/216 − K/6` (`exists_lattice`, from the FLT tree's `PeriodPair.jLattice_surjective`). The number `K/6` is
the value of `℘` at the infinity `scri` of `RH.AeonCurve`, one of the three half periods.

* `shift_one_iff`: the periods of `a` are exactly that lattice, so the time torus is `ℂ/L`.
* `shift_neg_one_of_value`: where `℘ = K/6` the shift is `a ↦ −a`; there is such a point because `℘` takes every value
  (`PeriodPair.isUniformization_toPoint`).
* `IsAeon.exists_swap`, `IsAeon.exists_periodPair`: by uniqueness the same holds for every scale factor.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Complex Filter Topology
open scoped PeriodPair

/-! ## 1. The lattice of a universe -/

/-- Every pair `A, B` with `A³ ≠ 27 B²` is `g₂, g₃` of a lattice. -/
theorem exists_g₂_g₃ {A B : ℂ} (h : A ^ 3 - 27 * B ^ 2 ≠ 0) : ∃ L : PeriodPair, L.g₂ = A ∧ L.g₃ = B := by
  set E : WeierstrassCurve ℂ := ⟨0, 0, 0, -A / 4, -B / 4⟩ with hE
  have hΔ : E.Δ = A ^ 3 - 27 * B ^ 2 := by
    simp only [hE, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have : E.IsElliptic := (WeierstrassCurve.isElliptic_iff _).2 (isUnit_iff_ne_zero.2 (hΔ ▸ h))
  obtain ⟨L, C, hC⟩ := PeriodPair.exists_variableChange_smul_weierstrassCurve_eq E
  have hu : ((C.u⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h1 : C.s = 0 := by
    have := congrArg WeierstrassCurve.a₁ hC
    rw [WeierstrassCurve.variableChange_a₁, PeriodPair.weierstrassCurve_a₁] at this
    have h2 := (mul_eq_zero.1 this).resolve_left hu
    linear_combination h2 / 2
  have h2 : C.r = 0 := by
    have := congrArg WeierstrassCurve.a₂ hC
    rw [WeierstrassCurve.variableChange_a₂, PeriodPair.weierstrassCurve_a₂, PeriodPair.weierstrassCurve_a₁, h1] at this
    have h2 := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hu)
    linear_combination h2 / 3
  have h3 : C.t = 0 := by
    have := congrArg WeierstrassCurve.a₃ hC
    rw [WeierstrassCurve.variableChange_a₃, PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₁] at this
    have h2 := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hu)
    linear_combination h2 / 2
  have h4 := congrArg WeierstrassCurve.a₄ hC
  have h6 := congrArg WeierstrassCurve.a₆ hC
  rw [WeierstrassCurve.variableChange_a₄, h1, h2, h3, PeriodPair.weierstrassCurve_a₄] at h4
  rw [WeierstrassCurve.variableChange_a₆, h2, h3, PeriodPair.weierstrassCurve_a₆] at h6
  simp only [hE] at h4 h6
  refine ⟨L.scale C.u, ?_, ?_⟩
  · rw [P2MW.S_PeriodPair_discriminant_ne_zero.PeriodPair.g₂_scale, ← inv_pow, ← Units.val_inv_eq_inv_val]
    linear_combination (-4 : ℂ) * h4
  · rw [P2MW.S_PeriodPair_discriminant_ne_zero.PeriodPair.g₃_scale, ← inv_pow, ← Units.val_inv_eq_inv_val]
    linear_combination (-4 : ℂ) * h6

/-- The lattice of the universe of curvature `K`. -/
theorem exists_lattice {K : ℂ} (hK : K ^ 2 ≠ 4) :
    ∃ L : PeriodPair, L.g₂ = 1 + K ^ 2 / 12 ∧ L.g₃ = K ^ 3 / 216 - K / 6 := by
  refine exists_g₂_g₃ fun h => hK ?_
  have h1 : (4 - K ^ 2) ^ 2 = 0 := by linear_combination 16 * h
  linear_combination -(pow_eq_zero_iff two_ne_zero).1 h1

/-! ## 2. The scale factor -/

section Curve

variable {K : ℂ} {L : PeriodPair}

/-- The scale factor of the lattice: `−2 (℘ − K/6)/℘'`. -/
def scale (K : ℂ) (L : PeriodPair) (z : ℂ) : ℂ := -2 * (℘[L] z - K / 6) / ℘'[L] z

/-- `(u²)'`-side of the curve: with `A = ℘ − K/6`, `℘'² = 4 A T`, `T = A² + (K/2) A − (1/4 − K²/16)`. -/
def quad (K A : ℂ) : ℂ := A ^ 2 + K / 2 * A - (1 / 4 - K ^ 2 / 16)

theorem speed_alg {A T d K : ℂ} (hA : A ≠ 0) (hT : T ≠ 0) (h : T = A ^ 2 + K / 2 * A - d) :
    (-2 * (4 * A * T) - -2 * A * (2 * (3 * A ^ 2 + K * A - d))) / (4 * A * T) = (A ^ 2 + d) / T := by
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hA) hT) hT, h]
  ring

theorem friedmann_alg {A T K : ℂ} (hT : T ≠ 0) (h : T = A ^ 2 + K / 2 * A - (1 / 4 - K ^ 2 / 16)) :
    ((A ^ 2 + (1 / 4 - K ^ 2 / 16)) / T) ^ 2 = (A / T) ^ 2 - K * (A / T) + 1 := by
  have h1 : (A ^ 2 + (1 / 4 - K ^ 2 / 16)) ^ 2 = A ^ 2 - K * A * T + T ^ 2 := by rw [h]; ring
  rw [div_pow, h1]
  field_simp

theorem deriv_sq (h2 : L.g₂ = 1 + K ^ 2 / 12) (h3 : L.g₃ = K ^ 3 / 216 - K / 6) {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z ^ 2 = 4 * (℘[L] z - K / 6) * quad K (℘[L] z - K / 6) := by
  rw [L.derivWeierstrassP_sq z hz, h2, h3]
  unfold quad
  ring

theorem eventually_notMem (L : PeriodPair) (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, z ∉ L.lattice := by
  have h := L.compl_lattice_sdiff_singleton_mem_nhds x
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, eventually_mem_nhdsWithin] with z hz hne hmem
  exact hz ⟨hmem, hne⟩

theorem hasDerivAt_P {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z := by
  rw [← L.deriv_weierstrassP]
  exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

theorem hasDerivAt_P' (h2 : L.g₂ = 1 + K ^ 2 / 12) (h3 : L.g₃ = K ^ 3 / 216 - K / 6) {z : ℂ} (hz : z ∉ L.lattice)
    (hq : ℘'[L] z ≠ 0) :
    HasDerivAt ℘'[L] (2 * (3 * (℘[L] z - K / 6) ^ 2 + K * (℘[L] z - K / 6) - (1 / 4 - K ^ 2 / 16))) z := by
  have h4 := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have h5 : (fun w => ℘'[L] w ^ 2) =ᶠ[𝓝 z] fun w => 4 * (℘[L] w - K / 6) * quad K (℘[L] w - K / 6) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using deriv_sq h2 h3 hw
  have hA : HasDerivAt (fun w => ℘[L] w - K / 6) (℘'[L] z) z := (hasDerivAt_P hz).sub_const _
  have hF : HasDerivAt (fun w => 4 * (℘[L] w - K / 6) * quad K (℘[L] w - K / 6)) _ z :=
    (hA.const_mul 4).mul (((hA.fun_pow 2).add (hA.const_mul (K / 2))).sub_const (1 / 4 - K ^ 2 / 16))
  have h6 := (h4.fun_pow 2).unique (hF.congr_of_eventuallyEq h5)
  have h7 : deriv ℘'[L] z = 2 * (3 * (℘[L] z - K / 6) ^ 2 + K * (℘[L] z - K / 6) - (1 / 4 - K ^ 2 / 16)) := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hq) ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h6
    rw [h6]
    unfold quad
    ring
  rwa [h7] at h4

/-- `℘'` is not zero off isolated points. -/
theorem eventually_P'_ne (L : PeriodPair) (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, ℘'[L] z ≠ 0 := by
  refine (L.meromorphic_derivWeierstrassP x).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ?_
  have h1 : Same (fun z => ℘'[L] (z + x)) fun _ => 0 := by
    refine same_zero (fun y => (L.meromorphic_derivWeierstrassP (y + x)).comp_analyticAt (g := fun z => z + x) (by fun_prop)) ?_
    have := lim_add (l := 𝓝[≠] x) x (tendsto_id (x := 𝓝[≠] x))
    rw [sub_self] at this
    exact this.eventually h
  have h2 : ℘'[L] =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    have h3 := h1.add (-x) 0
    simpa using h3
  have h4 : Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z) (𝓝[≠] 0) (𝓝 (0 ^ 3 * L.derivWeierstrassPExcept 0 0)) :=
    (((continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have h5 : (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z) =ᶠ[𝓝[≠] 0] fun _ => 2 := by
    filter_upwards [h2, eventually_mem_nhdsWithin] with z hz hne
    have hne' : z ≠ 0 := hne
    have h6 := L.derivWeierstrassPExcept_sub 0 z
    rw [hz] at h6
    simp only [ZeroMemClass.coe_zero, sub_zero] at h6
    rw [sub_eq_zero.1 h6]
    field_simp
  have h7 := tendsto_nhds_unique (h4.congr' h5) tendsto_const_nhds
  norm_num at h7

/-- The scale factor and its speed in terms of `A = ℘ − K/6`. -/
theorem scale_values (h2 : L.g₂ = 1 + K ^ 2 / 12) (h3 : L.g₃ = K ^ 3 / 216 - K / 6) {z : ℂ} (hz : z ∉ L.lattice)
    (hq : ℘'[L] z ≠ 0) :
    ℘[L] z - K / 6 ≠ 0 ∧ quad K (℘[L] z - K / 6) ≠ 0 ∧ scale K L z ^ 2 = (℘[L] z - K / 6) / quad K (℘[L] z - K / 6) ∧
      deriv (scale K L) z = ((℘[L] z - K / 6) ^ 2 + (1 / 4 - K ^ 2 / 16)) / quad K (℘[L] z - K / 6) := by
  have hS := deriv_sq h2 h3 hz
  have hne := pow_ne_zero 2 hq
  rw [hS] at hne
  have hA : ℘[L] z - K / 6 ≠ 0 := fun h => hne (by rw [h]; ring)
  have hT : quad K (℘[L] z - K / 6) ≠ 0 := fun h => hne (by rw [h]; ring)
  refine ⟨hA, hT, ?_, ?_⟩
  · unfold scale
    rw [div_pow, hS]
    field_simp
    ring
  · have h4 := (((hasDerivAt_P hz).sub_const (K / 6)).const_mul (-2 : ℂ)).div (hasDerivAt_P' h2 h3 hz hq) hq
    have h5 : deriv (scale K L) z = _ := h4.deriv
    rw [h5, hS]
    have h6 : -2 * ℘'[L] z * ℘'[L] z = -2 * (4 * (℘[L] z - K / 6) * quad K (℘[L] z - K / 6)) := by rw [← hS]; ring
    rw [h6]
    exact speed_alg hA hT rfl

/-- **The scale factor over complex time**, built from `℘`. -/
theorem isAeon_scale (h2 : L.g₂ = 1 + K ^ 2 / 12) (h3 : L.g₃ = K ^ 3 / 216 - K / 6) : IsAeon K (scale K L) := by
  -- near `0`
  set G : ℂ → ℂ := fun z => (1 + z ^ 2 * (L.weierstrassPExcept 0 z - K / 6)) / (1 - z ^ 3 * L.derivWeierstrassPExcept 0 z / 2) with hG
  have hE := L.analyticAt_weierstrassPExcept 0
  have hE' := L.analyticAt_derivWeierstrassPExcept 0
  have hden : (1 : ℂ) - 0 ^ 3 * L.derivWeierstrassPExcept 0 0 / 2 ≠ 0 := by norm_num
  have hGan : AnalyticAt ℂ G 0 := by
    refine AnalyticAt.div ?_ ?_ hden
    · exact analyticAt_const.add ((analyticAt_id.pow 2).mul (hE.sub analyticAt_const))
    · exact analyticAt_const.sub (((analyticAt_id.pow 3).mul hE').div analyticAt_const two_ne_zero)
  have hG0 : G 0 = 1 := by simp [hG]
  have heq : scale K L = fun z => z * G z := by
    funext z
    by_cases hz : z = 0
    · subst hz; simp [scale]
    · have e1 : ℘[L] z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
        have := L.weierstrassPExcept_add 0 z
        simpa using this.symm
      have e2 : ℘'[L] z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
        have := L.derivWeierstrassPExcept_sub 0 z
        simpa using this.symm
      unfold scale
      simp only [hG]
      rw [e1, e2]
      have e3 : L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 = -(2 / z ^ 3) * (1 - z ^ 3 * L.derivWeierstrassPExcept 0 z / 2) := by
        field_simp; ring
      rw [e3]
      by_cases hd : 1 - z ^ 3 * L.derivWeierstrassPExcept 0 z / 2 = 0
      · rw [hd]; simp
      · field_simp
        ring
  refine ⟨fun x => ?_, ?_, ?_, ?_, fun x => ?_⟩
  · exact ((MeromorphicAt.const (-2 : ℂ) x).mul ((L.meromorphic_weierstrassP x).sub (MeromorphicAt.const (K / 6) x))).div
      (L.meromorphic_derivWeierstrassP x)
  · rw [heq]; exact analyticAt_id.mul hGan
  · rw [heq]; simp
  · rw [heq]
    have h4 := (hasDerivAt_id (0 : ℂ)).mul hGan.differentiableAt.hasDerivAt
    have h5 := h4.deriv
    simp only [id, one_mul, zero_mul, add_zero, hG0] at h5
    exact h5
  · filter_upwards [eventually_notMem L x, eventually_P'_ne L x] with z hz hq
    obtain ⟨hA, hT, hs, hd⟩ := scale_values h2 h3 hz hq
    rw [hd, show scale K L z ^ 4 = (scale K L z ^ 2) ^ 2 by ring, hs]
    exact friedmann_alg hT rfl

/-- **Where `℘ = K/6` time is shifted onto the other sheet**: `a ↦ −a`. -/
theorem shift_neg_one_of_value (hK : K ^ 2 ≠ 4) (h2 : L.g₂ = 1 + K ^ 2 / 12) (h3 : L.g₃ = K ^ 3 / 216 - K / 6) {s : ℂ}
    (hs : s ∉ L.lattice) (hv : ℘[L] s = K / 6) : Shift (scale K L) (-1) s := by
  have ha := isAeon_scale h2 h3
  have hd0 : (1 / 4 - K ^ 2 / 16 : ℂ) ≠ 0 := fun h => hK (by linear_combination -16 * h)
  have hA : Tendsto (fun z => ℘[L] z - K / 6) (𝓝[≠] s) (𝓝 0) := by
    have h4 := ((L.analyticOnNhd_weierstrassP s hs).continuousAt.tendsto.sub_const (K / 6)).mono_left
      (nhdsWithin_le_nhds (s := {s}ᶜ))
    rwa [hv, sub_self] at h4
  have hT : Tendsto (fun z => quad K (℘[L] z - K / 6)) (𝓝[≠] s) (𝓝 (-(1 / 4 - K ^ 2 / 16))) := by
    have h4 := ((hA.pow 2).add (hA.const_mul (K / 2))).sub_const (1 / 4 - K ^ 2 / 16)
    simpa [quad] using h4
  have hev := (eventually_notMem L s).and (eventually_P'_ne L s)
  have h5 : Tendsto (fun z => scale K L z ^ 2) (𝓝[≠] s) (𝓝 0) := by
    have h6 := hA.div hT (neg_ne_zero.2 hd0)
    rw [zero_div] at h6
    refine h6.congr' ?_
    filter_upwards [hev] with z hz
    exact (scale_values h2 h3 hz.1 hz.2).2.2.1.symm
  have h0 : Tendsto (scale K L) (𝓝[≠] s) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h5 ⊢
    have h6 := (Real.continuous_sqrt.tendsto 0).comp h5
    rw [Real.sqrt_zero] at h6
    exact h6.congr fun z => by simp [norm_pow]
  obtain ⟨ε, -, hd, h⟩ := ha.shift_of_zero' h0
  have h7 : Tendsto (deriv (scale K L)) (𝓝[≠] s) (𝓝 (-1)) := by
    have h8 := ((hA.pow 2).add_const (1 / 4 - K ^ 2 / 16)).div hT (neg_ne_zero.2 hd0)
    rw [show ((0 : ℂ) ^ 2 + (1 / 4 - K ^ 2 / 16)) / -(1 / 4 - K ^ 2 / 16) = -1 by
      rw [zero_pow two_ne_zero, zero_add, div_neg, div_self hd0]] at h8
    refine h8.congr' ?_
    filter_upwards [hev] with z hz
    exact (scale_values h2 h3 hz.1 hz.2).2.2.2.symm
  rwa [tendsto_nhds_unique hd h7] at h

/-- Some shift performs the sheet swap: `℘` takes the value `K/6`. -/
theorem exists_value (h2 : L.g₂ = 1 + K ^ 2 / 12) (h3 : L.g₃ = K ^ 3 / 216 - K / 6) : ∃ s, s ∉ L.lattice ∧ ℘[L] s = K / 6 := by
  have hΔ := L.discriminant_ne_zero
  have hE : L.weierstrassCurve.toAffine.Equation (K / 6) 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (0 : ℂ) ^ 2 + L.weierstrassCurve.a₁ * (K / 6) * 0 + L.weierstrassCurve.a₃ * 0 =
      (K / 6) ^ 3 + L.weierstrassCurve.a₂ * (K / 6) ^ 2 + L.weierstrassCurve.a₄ * (K / 6) + L.weierstrassCurve.a₆
    rw [L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃, L.weierstrassCurve_a₄, L.weierstrassCurve_a₆, h2, h3]
    ring
  have hN := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ.weierstrassCurve_Δ_ne_zero).1 hE
  obtain ⟨s, hs⟩ := (L.isUniformization_toPoint hΔ).2.1 (.some _ _ hN)
  have hsn : s ∉ L.lattice := fun h => by
    rw [L.toPoint_of_mem hΔ h] at hs
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hs.symm
  rw [L.toPoint_of_notMem hΔ hsn] at hs
  refine ⟨s, hsn, ?_⟩
  simpa using (WeierstrassCurve.Affine.Point.some.inj hs).1

/-- **The periods of the scale factor are the lattice**: complex time modulo the periods is the torus `ℂ/L`. -/
theorem shift_one_iff (hK : K ^ 2 ≠ 4) (h2 : L.g₂ = 1 + K ^ 2 / 12) (h3 : L.g₃ = K ^ 3 / 216 - K / 6) (ω : ℂ) :
    Shift (scale K L) 1 ω ↔ ω ∈ L.lattice := by
  have ha := isAeon_scale h2 h3
  constructor
  · intro h
    by_contra hω
    have hz := ha.zero_of_shift h
    have hc : Tendsto (fun z => ℘[L] z - K / 6) (𝓝[≠] ω) (𝓝 (℘[L] ω - K / 6)) :=
      ((L.analyticOnNhd_weierstrassP ω hω).continuousAt.tendsto.sub_const (K / 6)).mono_left nhdsWithin_le_nhds
    have hT : Tendsto (fun z => quad K (℘[L] z - K / 6)) (𝓝[≠] ω) (𝓝 (quad K (℘[L] ω - K / 6))) :=
      ((hc.pow 2).add (hc.const_mul (K / 2))).sub_const (1 / 4 - K ^ 2 / 16)
    have h4 : ℘[L] ω - K / 6 = 0 := by
      have h5 := (hz.pow 2).mul hT
      rw [zero_pow two_ne_zero, zero_mul] at h5
      refine tendsto_nhds_unique (hc.congr' ?_) h5
      filter_upwards [eventually_notMem L ω, eventually_P'_ne L ω] with z hz1 hz2
      obtain ⟨-, h6, h7, -⟩ := scale_values h2 h3 hz1 hz2
      rw [h7, div_mul_cancel₀ _ h6]
    exact ha.not_one_and_neg h (shift_neg_one_of_value hK h2 h3 hω (sub_eq_zero.1 h4))
  · intro h x
    refine Eventually.of_forall fun z => ?_
    show scale K L (z + ω) = 1 * scale K L z
    unfold scale
    rw [L.weierstrassP_add_coe z ⟨ω, h⟩, L.derivWeierstrassP_add_coe z ⟨ω, h⟩, one_mul]

end Curve

/-! ## 3. For every scale factor -/

theorem Shift.congr {a b : ℂ → ℂ} (h : Same a b) {ε ω : ℂ} (hs : Shift a ε ω) : Shift b ε ω :=
  ((Same.add h ω).symm.trans hs).trans (h.map (ε * ·))

variable {K : ℂ} {a : ℂ → ℂ}

/-- **The scale factor over complex time exists** for every curvature but the two of Einstein's static universes. -/
theorem exists_aeon (hK : K ^ 2 ≠ 4) : ∃ a, IsAeon K a := by
  obtain ⟨L, h2, h3⟩ := exists_lattice hK
  exact ⟨_, isAeon_scale h2 h3⟩

/-- **Time is a torus**: the periods of the scale factor are a lattice of rank two. -/
theorem IsAeon.exists_periodPair (ha : IsAeon K a) (hK : K ^ 2 ≠ 4) : ∃ L : PeriodPair, ∀ ω, Shift a 1 ω ↔ ω ∈ L.lattice := by
  obtain ⟨L, h2, h3⟩ := exists_lattice hK
  have h := ha.same (isAeon_scale h2 h3)
  exact ⟨L, fun ω => ⟨fun hω => (shift_one_iff hK h2 h3 ω).1 (hω.congr h), fun hω => ((shift_one_iff hK h2 h3 ω).2 hω).congr h.symm⟩⟩

/-- **The two sheets are one shift apart**: some complex time carries `a` to `−a`. -/
theorem IsAeon.exists_swap (ha : IsAeon K a) (hK : K ^ 2 ≠ 4) : ∃ s, Shift a (-1) s := by
  obtain ⟨L, h2, h3⟩ := exists_lattice hK
  obtain ⟨s, hs, hv⟩ := exists_value h2 h3
  exact ⟨s, (shift_neg_one_of_value hK h2 h3 hs hv).congr (ha.same (isAeon_scale h2 h3)).symm⟩

end RH.TwistedTime
