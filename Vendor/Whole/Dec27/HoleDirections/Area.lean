import Vendor.Whole.Dec25.WeakCoupling.GluedHole
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The area of a Myers–Perry horizon as a function of the mass and the spins

Tom, 2026-12-27: "Prove the count. All of it in Lean for even D, on horizonFn and kap; the flow link stays cited".

The hole turns in `n` planes, in `D = 2n + 2` dimensions, with mass parameter `μ` and spins `a`. Its horizon is a root of the tree's `horizonFn μ a r = ∏ (r² + aᵢ²) - μ r`, its surface gravity the tree's `kap μ a r`.

* `kap_eq`: `κ r + ½ = ∑ r²/(r² + aᵢ²)` (`RH.SharedLink.temperature_is_plaquettes`).
* **`horizon_pos`**: a root with `κ > 0` is the outer one. `outerR`: the largest root; `outerR_eq`.
* `areaOf (μ, J)`: the area of the outer horizon over that of the unit sphere, `μ r = ∏ (r² + aᵢ²)`, as a function of the mass parameter and the angular momenta `Jᵢ = μ aᵢ`.
* **`area_smooth`**: where `κ > 0` it is smooth, by the implicit function theorem, and `∏ (A² + Jᵢ²) = μ^(2n) A` near the hole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleDirections

open RH.GravityLaw.MyersPerryVacuum (horizonFn mpOm)
open RH.HoleComplexTime (kap horizonFn_hasDerivAt)
open Filter Topology Finset
open scoped ContDiff

variable {n : ℕ}

/-! ### The outer horizon -/

/-- The surface gravity as a sum over the planes. -/
theorem kap_eq {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) : kap μ a r * r + 1 / 2 = ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2) := by
  rw [RH.SharedLink.temperature_is_plaquettes μ a hr.ne' hh]
  exact sum_congr rfl fun i _ => RH.SharedLink.c0_plane_sq r hr.ne' (a i)

theorem half_lt {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) : 1 / 2 < ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2) := by
  rw [← kap_eq hr hh]; linarith [mul_pos hκ hr]

/-- `1 + ∑ xᵢ ≤ ∏ (1 + xᵢ)` for `xᵢ ≥ 0`. -/
theorem one_add_sum_le {ι : Type*} (s : Finset ι) {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) : 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h1 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => h i
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith [h i] : 0 ≤ 1 + x i), mul_nonneg (h i) h1]

/-- **A root of the horizon function with positive surface gravity is the outer horizon.** -/
theorem horizon_pos {μ : ℝ} {a : Fin n → ℝ} {r s : ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) (hw : 1 / 2 < ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2)) (hs : r < s) : 0 < horizonFn μ a s := by
  have hP : 0 < ∏ i, (r ^ 2 + a i ^ 2) := prod_pos fun i _ => by positivity
  have hμ : μ * r = ∏ i, (r ^ 2 + a i ^ 2) := by unfold horizonFn at hh; linarith
  set d := (s ^ 2 - r ^ 2) / r ^ 2 with hd
  have hd0 : 0 < d := div_pos (by nlinarith) (by positivity)
  have e : ∏ i, (s ^ 2 + a i ^ 2) = (∏ i, (r ^ 2 + a i ^ 2)) * ∏ i, (1 + d * (r ^ 2 / (r ^ 2 + a i ^ 2))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have : r ^ 2 + a i ^ 2 ≠ 0 := by positivity
    rw [hd]; field_simp; ring
  have h1 := one_add_sum_le univ (x := fun i => d * (r ^ 2 / (r ^ 2 + a i ^ 2))) fun i => by positivity
  rw [← mul_sum] at h1
  have h2 : s / r < 1 + d * ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2) := by
    have h3 : s / r ≤ 1 + d * (1 / 2) := by
      rw [hd, div_le_iff₀ hr]
      have : (1 + (s ^ 2 - r ^ 2) / r ^ 2 * (1 / 2)) * r - s = (s - r) ^ 2 / (2 * r) := by field_simp; ring
      have h4 : 0 ≤ (s - r) ^ 2 / (2 * r) := by positivity
      linarith
    linarith [mul_lt_mul_of_pos_left hw hd0]
  unfold horizonFn
  rw [e, ← hμ, sub_pos]
  have hμ0 : 0 < μ * r := by rw [hμ]; exact hP
  calc μ * s = μ * r * (s / r) := by field_simp
    _ < _ := mul_lt_mul_of_pos_left (h2.trans_le h1) hμ0

/-- The radius of the outer horizon: the largest root of the horizon function. -/
def outerR (μ : ℝ) (a : Fin n → ℝ) : ℝ := sSup {r | 0 < r ∧ horizonFn μ a r = 0}

theorem outerR_eq {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) (hw : 1 / 2 < ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2)) : outerR μ a = r :=
  IsGreatest.csSup_eq ⟨⟨hr, hh⟩, fun s hs => by
    by_contra h
    exact (horizon_pos hr hh hw (not_le.1 h)).ne' hs.2⟩

/-! ### The area -/

/-- **The area of the outer horizon** over that of the unit sphere, as a function of the mass parameter `μ` and the angular momenta `J = μ a`: `μ r`. -/
def areaOf (q : ℝ × (Fin n → ℝ)) : ℝ := q.1 * outerR q.1 fun i => q.2 i / q.1

/-- The hole with the mass parameter `μ` and the spins `a`, as a point `(μ, μ a)`. -/
def hole (μ : ℝ) (a : Fin n → ℝ) : ℝ × (Fin n → ℝ) := (μ, fun i => μ * a i)

theorem area_hole {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) : areaOf (hole μ a) = μ * r := by
  have e : (fun i => (hole μ a).2 i / (hole μ a).1) = a := by funext i; show μ * a i / μ = a i; field_simp
  unfold areaOf
  rw [e]
  show μ * outerR μ a = μ * r
  rw [outerR_eq hr hh (half_lt hr hh hκ)]

/-- It is the product over the planes. -/
theorem area_prod {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) : areaOf (hole μ a) = ∏ i, (r ^ 2 + a i ^ 2) := by
  rw [area_hole hμ hr hh hκ]; unfold horizonFn at hh; linarith

/-- The mass parameter is positive. -/
theorem mu_pos {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) : 0 < μ := by
  have hP : 0 < ∏ i, (r ^ 2 + a i ^ 2) := prod_pos fun i _ => by positivity
  unfold horizonFn at hh
  exact pos_of_mul_pos_left (by linarith : 0 < μ * r) hr.le

/-- The equation of the area: the horizon function without its radius. -/
def eqA (v : (ℝ × (Fin n → ℝ)) × ℝ) : ℝ := (∏ i, (v.2 ^ 2 + v.1.2 i ^ 2)) - v.1.1 ^ (2 * n) * v.2

theorem eqA_smooth : ContDiff ℝ ∞ (eqA (n := n)) := by
  unfold eqA
  refine ContDiff.sub (contDiff_prod fun i _ => ?_) (by fun_prop)
  exact (contDiff_snd.pow 2).add ((((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_fst))).pow 2)

theorem eqA_horizon {q : ℝ × (Fin n → ℝ)} (hq : 0 < q.1) (s : ℝ) : eqA (q, s) = q.1 ^ (2 * n) * horizonFn q.1 (fun i => q.2 i / q.1) (s / q.1) := by
  have e : q.1 ^ (2 * n) = ∏ _i : Fin n, q.1 ^ 2 := by simp [pow_mul]
  unfold eqA horizonFn
  rw [mul_sub, e, ← prod_mul_distrib, ← e]
  simp only
  congr 1
  · exact prod_congr rfl fun i _ => by field_simp
  · field_simp

/-- **Where the surface gravity is positive the area is a smooth function of the mass and the angular momenta**, and near the hole it solves `∏ (A² + Jᵢ²) = μ^(2n) A`. -/
theorem area_smooth {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) :
    ContDiffAt ℝ ∞ areaOf (hole μ a) ∧ ∀ᶠ q in 𝓝 (hole μ a), 0 < q.1 ∧ 0 < areaOf q ∧ ∏ i, (areaOf q ^ 2 + q.2 i ^ 2) = q.1 ^ (2 * n) * areaOf q := by
  have hμ := mu_pos hr hh
  have hP : 0 < ∏ i, (r ^ 2 + a i ^ 2) := prod_pos fun i _ => by positivity
  set q₀ := hole μ a with hq₀
  have e0 : (fun i => q₀.2 i / q₀.1) = a := by funext i; show μ * a i / μ = a i; field_simp
  have hF : ContDiffAt ℝ ∞ (eqA (n := n)) (q₀, μ * r) := eqA_smooth.contDiffAt
  have hF0 : eqA (q₀, μ * r) = 0 := by
    rw [eqA_horizon (show 0 < q₀.1 from hμ), e0]
    show μ ^ (2 * n) * horizonFn μ a (μ * r / μ) = 0
    rw [mul_div_cancel_left₀ _ hμ.ne', hh, mul_zero]
  -- its slope in the area
  set c := μ ^ (2 * n) * (kap μ a r * (2 * ∏ i, (r ^ 2 + a i ^ 2)) * (1 / μ)) with hc
  have hc0 : c ≠ 0 := by positivity
  have hdk : deriv (horizonFn μ a) r = kap μ a r * (2 * ∏ i, (r ^ 2 + a i ^ 2)) := by unfold kap; field_simp
  have hs : HasDerivAt (fun s => eqA (q₀, s)) c (μ * r) := by
    have h1 : HasDerivAt (fun s : ℝ => s / μ) (1 / μ) (μ * r) := (hasDerivAt_id' _).div_const μ
    have h2 := horizonFn_hasDerivAt μ a r
    rw [hdk] at h2
    have h3 : HasDerivAt (horizonFn μ a) (kap μ a r * (2 * ∏ i, (r ^ 2 + a i ^ 2))) ((fun s : ℝ => s / μ) (μ * r)) := by
      show HasDerivAt _ _ (μ * r / μ)
      rwa [mul_div_cancel_left₀ _ hμ.ne']
    refine ((h3.comp (μ * r) h1).const_mul (μ ^ (2 * n))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply]
    rw [eqA_horizon (show 0 < q₀.1 from hμ), e0]; rfl
  have hinv : (fderiv ℝ (eqA (n := n)) (q₀, μ * r) ∘L .inr ℝ (ℝ × (Fin n → ℝ)) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc0), ?_⟩
    ext
    have h1 : HasDerivAt (fun s : ℝ => ((q₀, s) : (ℝ × (Fin n → ℝ)) × ℝ)) (0, 1) (μ * r) := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have h2 := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (μ * r) h1
    have h3 := h2.unique hs
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [h3]; simp
  set ψ := hF.implicitFunction (by simp) hinv with hψ
  have hψs : ContDiffAt ℝ ∞ ψ q₀ := hF.contDiffAt_implicitFunction (by simp) hinv
  have hψ0 : ψ q₀ = μ * r := hF.implicitFunction_apply_self (by simp) hinv
  have hψe : ∀ᶠ q in 𝓝 q₀, eqA (q, ψ q) = 0 := by
    have := hF.eventually_apply_implicitFunction (by simp) hinv
    simpa only [hF0] using this
  have c1 : ∀ᶠ q : ℝ × (Fin n → ℝ) in 𝓝 q₀, 0 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds hμ)
  have c2 : ∀ᶠ q in 𝓝 q₀, 0 < ψ q := hψs.continuousAt.eventually (lt_mem_nhds (by rw [hψ0]; positivity))
  have c3 : ∀ᶠ q in 𝓝 q₀, 1 / 2 < ∑ i, ψ q ^ 2 / (ψ q ^ 2 + q.2 i ^ 2) := by
    have hcont : ContinuousAt (fun q => ∑ i, ψ q ^ 2 / (ψ q ^ 2 + q.2 i ^ 2)) q₀ := by
      refine tendsto_finset_sum _ fun i _ => ?_
      have hi : ContinuousAt (fun q : ℝ × (Fin n → ℝ) => q.2 i) q₀ := ((continuous_apply i).comp continuous_snd).continuousAt
      refine (hψs.continuousAt.pow 2).div ((hψs.continuousAt.pow 2).add (hi.pow 2)) ?_
      rw [hψ0]; positivity
    refine hcont.eventually (lt_mem_nhds ?_)
    have h := half_lt hr hh hκ
    refine h.trans_le (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [hψ0]
    show _ = (μ * r) ^ 2 / ((μ * r) ^ 2 + (μ * a i) ^ 2)
    have : r ^ 2 + a i ^ 2 ≠ 0 := by positivity
    field_simp
  have heq : ∀ᶠ q in 𝓝 q₀, areaOf q = ψ q := by
    filter_upwards [hψe, c1, c2, c3] with q h1 h2 h3 h4
    have h5 : horizonFn q.1 (fun i => q.2 i / q.1) (ψ q / q.1) = 0 := by
      rw [eqA_horizon h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_pos h2 _).ne'
    have h6 : outerR q.1 (fun i => q.2 i / q.1) = ψ q / q.1 := by
      refine outerR_eq (div_pos h3 h2) h5 (h4.trans_le (le_of_eq (sum_congr rfl fun i _ => ?_)))
      have : ψ q ^ 2 + q.2 i ^ 2 ≠ 0 := by positivity
      field_simp
    unfold areaOf
    rw [h6]; field_simp
  refine ⟨hψs.congr_of_eventuallyEq heq, ?_⟩
  filter_upwards [heq, hψe, c1, c2] with q h1 h2 h3 h4
  rw [h1]
  exact ⟨h3, h4, by unfold eqA at h2; linarith⟩

end RH.HoleDirections

end
