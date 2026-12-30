import Vendor.Whole.Dec30.WaveSystem.TrackD2.Contour

/-!
# Wave system, layer L5, Track G1, module 3: profiles on a half-line, and their transforms deep in the half-plane

**Tree hits used by name** (found-table in module 1).
* `WaveSystem/Profile.lean`: `Profile`, `hhat` (`ĥ(s) = ∫ k(u) e^{−su} du`), `Profile.lap` (`k′ − k″`).
* `TrackD2/Transform.lean`: **`hhat_lap`** (`ĥ_{P.lap}(s) = s(1 − s) ĥ(s)`), `integrable_k`.
* `TrackD2/Contour.lean`: `conjP` (the conjugate profile).
* Mathlib: `integral_neg_eq_self`, `norm_integral_le_of_norm_le`, `Filter.EventuallyEq.deriv`.

**Here.**
* `halfT P` (`k(u) e^{u/2}`) with **`hhat_halfT`**: `ĥ_{halfT P}(s) = ĥ_P(s − ½)`; `reflT P` (`k(−v) e^{v/2}`) with
  **`hhat_reflT`**: `ĥ_{reflT P}(s) = ĥ_P(½ − s)`. These carry the Fourier variable `t` of `L²(ℝ)` to the spectral variable
  `s = ½ + it` on both sides of the scattering operator (module 5).
* Support transfer: `halfT_supp`, `conjP_supp`, `reflT_supp`, **`lap_supp`** (`k = 0` on `(−∞, ε)` passes to `k′ − k″`).
* **`norm_hhat_le_of_ge`**: if `k = 0` on `(−∞, ε)` then `‖ĥ(s)‖ ≤ e^{−ε Re s} ∫‖k‖` for `Re s ≥ 0`;
  **`norm_hhat_le_decay`**: and `‖ĥ(s)‖ ≤ e^{−ε Re s} (∫‖k′ − k″‖)/(1 + (Im s)²)` for `Re s ≥ 2`, uniformly in `Re s`.

**What it teaches.** A function supported on `[ε, ∞)` has a Laplace transform that decays like `e^{−ε σ}` as `σ → ∞`:
the support is read off the growth of the transform in the half-plane. With `hhat_lap` the decay is integrable on every
vertical line, uniformly as the line moves right. This is the half of Paley–Wiener the contour argument needs.

**What is not here.** The line shift (module 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate
open RH.WaveSystem (Profile hhat)

/-! ## 1. The half tilt and the reflection -/

/-- **The half tilt** `k(u) e^{u/2}`. -/
def halfT (P : Profile) : Profile where
  k u := P.k u * cexp ((u : ℂ) / 2)
  smooth := P.smooth.mul ((Complex.ofRealCLM.contDiff.div_const 2).cexp)
  compact := P.compact.mul_right

theorem halfT_k (P : Profile) (u : ℝ) : (halfT P).k u = P.k u * cexp ((u : ℂ) / 2) := rfl

/-- **`ĥ_{halfT P}(s) = ĥ_P(s − ½)`.** -/
theorem hhat_halfT (P : Profile) (s : ℂ) : hhat (halfT P) s = hhat P (s - 1 / 2) := by
  unfold hhat
  congr 1
  ext u
  rw [halfT_k, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- **The reflection** `k(−v) e^{v/2}`. -/
def reflT (P : Profile) : Profile where
  k v := P.k (-v) * cexp ((v : ℂ) / 2)
  smooth := (P.smooth.comp contDiff_neg).mul ((Complex.ofRealCLM.contDiff.div_const 2).cexp)
  compact := HasCompactSupport.mul_right (f := fun v => P.k (-v)) (P.compact.comp_homeomorph (Homeomorph.neg ℝ))

theorem reflT_k (P : Profile) (v : ℝ) : (reflT P).k v = P.k (-v) * cexp ((v : ℂ) / 2) := rfl

/-- **`ĥ_{reflT P}(s) = ĥ_P(½ − s)`.** -/
theorem hhat_reflT (P : Profile) (s : ℂ) : hhat (reflT P) s = hhat P (1 / 2 - s) := by
  unfold hhat
  rw [← integral_neg_eq_self (fun u : ℝ => P.k u * cexp (-((1 / 2 - s) * u)))]
  congr 1
  ext v
  rw [reflT_k, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ## 2. Supports -/

theorem halfT_supp {P : Profile} {ε : ℝ} (hP : ∀ u, P.k u ≠ 0 → ε ≤ u) : ∀ u, (halfT P).k u ≠ 0 → ε ≤ u :=
  fun u hu => hP u (left_ne_zero_of_mul hu)

theorem conjP_supp {P : Profile} {ε : ℝ} (hP : ∀ u, P.k u ≠ 0 → ε ≤ u) :
    ∀ u, (TrackD2.conjP P).k u ≠ 0 → ε ≤ u :=
  fun u hu => hP u fun h0 => hu (by simp [TrackD2.conjP, h0])

theorem reflT_supp {P : Profile} (hP : ∀ u, P.k u ≠ 0 → u ≤ 0) : ∀ v, (reflT P).k v ≠ 0 → 0 ≤ v := by
  intro v hv
  have := hP (-v) (left_ne_zero_of_mul hv)
  linarith

/-- **A profile vanishing on `(−∞, ε)` has `k′ − k″` vanishing there.** -/
theorem lap_supp {P : Profile} {ε : ℝ} (hP : ∀ u, P.k u ≠ 0 → ε ≤ u) : ∀ u, P.lap.k u ≠ 0 → ε ≤ u := by
  intro u hu
  by_contra hlt
  push Not at hlt
  apply hu
  have h0 : P.k =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
    filter_upwards [Iio_mem_nhds hlt] with v hv
    by_contra hne
    exact absurd (hP v hne) (not_le.mpr hv)
  have h1 : deriv P.k =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
    have := h0.deriv
    simpa using this
  have h2 : deriv (deriv P.k) =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
    have := h1.deriv
    simpa using this
  show deriv P.k u - deriv (deriv P.k) u = 0
  rw [h1.eq_of_nhds, h2.eq_of_nhds, sub_zero]

/-! ## 3. One-sided bounds -/

/-- **One-sided exponential bound**: `k = 0` on `(−∞, ε)` gives `‖ĥ(s)‖ ≤ e^{−ε Re s} ∫ ‖k‖` for `Re s ≥ 0`. -/
theorem norm_hhat_le_of_ge {P : Profile} {ε : ℝ} (hP : ∀ u, P.k u ≠ 0 → ε ≤ u) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖hhat P s‖ ≤ Real.exp (-(ε * s.re)) * ∫ u, ‖P.k u‖ := by
  unfold hhat
  calc ‖∫ u : ℝ, P.k u * cexp (-(s * u))‖ ≤ ∫ u : ℝ, Real.exp (-(ε * s.re)) * ‖P.k u‖ := by
        refine norm_integral_le_of_norm_le ((TrackD2.integrable_k P).norm.const_mul _)
          (Eventually.of_forall fun u => ?_)
        rw [norm_mul, Complex.norm_exp]
        by_cases hk : P.k u = 0
        · rw [hk, norm_zero, zero_mul, mul_zero]
        · have hu := hP u hk
          have hre : (-(s * (u : ℂ))).re = -(s.re * u) := by simp
          rw [hre, mul_comm (Real.exp (-(ε * s.re)))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    _ = Real.exp (-(ε * s.re)) * ∫ u, ‖P.k u‖ := integral_const_mul _ _

/-- `1 + (Im s)² ≤ ‖s (1 − s)‖` for `Re s ≥ 2`. -/
theorem one_add_sq_le_norm {s : ℂ} (hs : 2 ≤ s.re) : 1 + s.im ^ 2 ≤ ‖s * (1 - s)‖ := by
  set c : ℝ := 1 + s.im ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hA : c ≤ ‖s‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  have hB : c ≤ ‖1 - s‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  have hA' : Real.sqrt c ≤ ‖s‖ := by
    rw [← Real.sqrt_sq (norm_nonneg s)]
    exact Real.sqrt_le_sqrt hA
  have hB' : Real.sqrt c ≤ ‖1 - s‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (1 - s))]
    exact Real.sqrt_le_sqrt hB
  rw [norm_mul, ← Real.mul_self_sqrt hc0]
  exact mul_le_mul hA' hB' (Real.sqrt_nonneg _) (norm_nonneg _)

/-- **Decay deep in the half-plane**: `k = 0` on `(−∞, ε)` gives
`‖ĥ(s)‖ ≤ e^{−ε Re s} (∫ ‖k′ − k″‖)/(1 + (Im s)²)` for `Re s ≥ 2`. -/
theorem norm_hhat_le_decay {P : Profile} {ε : ℝ} (hP : ∀ u, P.k u ≠ 0 → ε ≤ u) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖hhat P s‖ ≤ Real.exp (-(ε * s.re)) * (∫ u, ‖P.lap.k u‖) / (1 + s.im ^ 2) := by
  have hl := TrackD2.hhat_lap P s
  have hb := norm_hhat_le_of_ge (lap_supp hP) (by linarith : 0 ≤ s.re)
  have hn := one_add_sq_le_norm hs
  rw [le_div_iff₀ (by positivity)]
  calc ‖hhat P s‖ * (1 + s.im ^ 2) ≤ ‖hhat P s‖ * ‖s * (1 - s)‖ :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = ‖hhat P.lap s‖ := by rw [hl, norm_mul (s * (1 - s)), mul_comm]
    _ ≤ Real.exp (-(ε * s.re)) * ∫ u, ‖P.lap.k u‖ := hb

end RH.WaveSystem.TrackG1
