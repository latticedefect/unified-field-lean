import Vendor.Whole.Dec30.WaveSystem.TrackG2.System

/-!
# Wave system, layer L5, Track G2, module 3: the cusp data in `D±`, and the one constraint is the mean of the profile

**Hits used by name** (found-table in module 1).
* Track F2, `Outgoing.lean`: `velP`, **`hhat_velP`** (`ĥ_{P₁}(s) = (½ − s) ĥ_P(s)`), `velP_k_eq_zero`, **`tilt_velP`**
  (`κ_{P₁} = −κ_P′`), `kapS`, `coe_kapS`, **`outData`**, **`outRep_outData`**, **`outRep_mem_Dp`**.
* Track F2, `Incoming.lean`: `kapR`, `kapRS`, `coe_kapRS`, **`inData`**, **`inRep_inData`**, **`inRep_mem_Dm`**.
* Track F2, `Energy.lean`: `wave_zero`. Track D2: `tilt`. `Profile.lean`: `Profile`, `hhat`. Track E1: `ae_ne_zero`.
* `TrackD1/Orthogonal.lean`: **`ofRealProfile`** (a real test function as a profile, `k = g`).
* Module 1: `expFun`, `coeFn_expL`, `Dp`, `Dm`, `mem_Dp`, `mem_Dm`, `wave_mem_Dp`, `wave_mem_Dm`.
* Mathlib: `integral_neg_eq_self`, `setIntegral_eq_integral_of_forall_compl_eq_zero`, `HasDerivAt.ofReal_comp`.

## Here

* **`outData_mem_Dp`**, **`wave_outData_mem_Dp`**: outgoing cusp data with profile supported in `u ≥ 0` (`y ≥ 1`) lies in `D₊`,
  and stays there for `τ ≥ 0`.
* **`inner_expL_inData`**: for a profile supported in `u ≥ 0`, `⟪expL, inRep (inData P)⟫ = −(i/2) ĥ_P(1)`.
* **`inData_mem_Dm_iff`**: such incoming cusp data lies in `D₋` **iff `ĥ_P(1) = 0`**, i.e. iff `∫ h(y) y^{−2} dy = 0`: the
  pseudo-Eisenstein series of `P` is orthogonal to the constant function, the residual eigenfunction at `s = 1`. So the one
  constraint of `D₋`, which removes the pole of `φ` at `s = 1`, is on the profile the vanishing of its mean.
  `wave_inData_mem_Dm`: it stays in `D₋` for `τ ≤ 0`.
* **`ofKap θ`**: the profile `k(u) = θ(u) e^{u/2}` of a real test function `θ` (so `κ = θ`): Track D1's `ofRealProfile θ`
  tilted by `e^{u/2}` (**`ofKap_k_eq_ofRealProfile`**; Track G1's `halfT` is the same tilt); `ofKap_k_eq_zero`;
  **`tilt_velP_ofKap`**: `κ_{P₁} = −θ′`; **`hhat_ofKap_one`**: `ĥ(1) = ∫ θ(u) e^{−u/2} du`.
* **`inner_outData_ofKap`**: `⟪outData (ofKap θ), x⟫ = −i ∫ θ′(u) (outRep x)(u) du`;
  **`inner_inData_ofKap`**: `⟪inData (ofKap θ), x⟫ = i ∫ θ′(v) (inRep x)(−v) dv`. These are the pairings the density proofs
  (modules 4, 5) test against.

## What is not here

Density of the cusp data in `D±` (modules 4, 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG2

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

open RH.WaveSystem.TrackB (L2R transl DmL2)
open RH.WaveSystem.TrackF2 (En wave inRep outRep scat outData inData velP kapS kapRS kapR)
open RH.WaveSystem (Profile hhat)

/-! ## 1. Outgoing cusp data lies in `D₊` -/

/-- **Outgoing cusp data with profile in `u ≥ 0` lies in `D₊`.** -/
theorem outData_mem_Dp {P : Profile} (h : ∀ u < 0, P.k u = 0) : outData P ∈ Dp := by
  have h1 := TrackF2.outRep_mem_Dp h (le_refl 0)
  rwa [TrackF2.wave_zero] at h1

/-- It stays in `D₊` for `τ ≥ 0`. -/
theorem wave_outData_mem_Dp {P : Profile} (h : ∀ u < 0, P.k u = 0) {τ : ℝ} (hτ : 0 ≤ τ) : wave τ (outData P) ∈ Dp :=
  wave_mem_Dp hτ (outData_mem_Dp h)

/-! ## 2. Incoming cusp data: the constraint is `ĥ_P(1) = 0` -/

theorem velP_k_neg {P : Profile} (h : ∀ u < 0, P.k u = 0) {v : ℝ} (hv : v < 0) : (velP P).k v = 0 :=
  TrackF2.velP_k_eq_zero h hv

/-- **`⟪expL, inRep (inData P)⟫ = −(i/2) ĥ_P(1)`** for a profile supported in `u ≥ 0`. -/
theorem inner_expL_inData {P : Profile} (h : ∀ u < 0, P.k u = 0) :
    ⟪expL, inRep (inData P)⟫_ℂ = -(I / 2) * hhat P 1 := by
  rw [TrackF2.inRep_inData, inner_smul_right, L2.inner_def]
  set Q := velP P
  have e1 : ∫ u, ⟪(expL : ℝ → ℂ) u, ((kapRS Q).toLp 2 volume : ℝ → ℂ) u⟫_ℂ =
      ∫ u, (fun v => Q.k v * cexp (-((1 : ℂ) * v))) (-u) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expL, (kapRS Q).coeFn_toLp 2 volume, TrackE1.ae_ne_zero] with u h1 h2 h3
    rw [h1, h2, TrackF2.coe_kapRS, RCLike.inner_apply]
    simp only [kapR, TrackD2.tilt]
    rcases lt_or_gt_of_ne h3 with hneg | hpos
    · rw [expFun_of_neg hneg, Complex.conj_ofReal]
      have e : ((Real.exp (u / 2) : ℝ) : ℂ) = cexp ((u : ℂ) / 2) := by
        rw [Complex.ofReal_exp]
        push_cast
        ring_nf
      rw [e, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [expFun_of_nonneg hpos.le, map_zero, mul_zero, velP_k_neg h (by linarith), zero_mul]
  rw [e1, integral_neg_eq_self (fun v => Q.k v * cexp (-((1 : ℂ) * v))) volume]
  have e2 : (∫ u, Q.k u * cexp (-((1 : ℂ) * u))) = hhat Q 1 := rfl
  rw [e2, TrackF2.hhat_velP]
  ring

/-- **Incoming cusp data with profile in `u ≥ 0` lies in `D₋` iff `ĥ_P(1) = 0`**: iff its pseudo-Eisenstein series has mean
zero (is orthogonal to the constants). -/
theorem inData_mem_Dm_iff {P : Profile} (h : ∀ u < 0, P.k u = 0) : inData P ∈ Dm ↔ hhat P 1 = 0 := by
  have hD : inRep (inData P) ∈ DmL2 := by
    have h1 := TrackF2.inRep_mem_Dm h (le_refl 0)
    rwa [TrackF2.wave_zero] at h1
  rw [mem_Dm, inner_expL_inData h]
  constructor
  · rintro ⟨-, h2⟩
    have hI : -(I / 2) ≠ 0 := by
      rw [neg_ne_zero]
      exact div_ne_zero I_ne_zero two_ne_zero
    exact (mul_eq_zero.mp h2).resolve_left hI
  · intro h2
    exact ⟨hD, by rw [h2, mul_zero]⟩

/-- It stays in `D₋` for `τ ≤ 0`. -/
theorem wave_inData_mem_Dm {P : Profile} (h : ∀ u < 0, P.k u = 0) (h1 : hhat P 1 = 0) {τ : ℝ} (hτ : τ ≤ 0) :
    wave τ (inData P) ∈ Dm :=
  wave_mem_Dm hτ ((inData_mem_Dm_iff h).2 h1)

/-! ## 3. The profile of a test function -/

/-- **The profile `k(u) = θ(u) e^{u/2}`** of a real test function `θ`, so that `κ = k e^{−u/2} = θ`. -/
def ofKap (θ : ℝ → ℝ) (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) : Profile where
  k u := ((θ u : ℝ) : ℂ) * cexp (((1 / 2 : ℝ) : ℂ) * u)
  smooth := (Complex.ofRealCLM.contDiff.comp hs).mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
  compact := (hc.comp_left Complex.ofReal_zero).mul_right

variable {θ : ℝ → ℝ} (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)

theorem ofKap_k (u : ℝ) : (ofKap θ hs hc).k u = ((θ u : ℝ) : ℂ) * cexp (((1 / 2 : ℝ) : ℂ) * u) := rfl

/-- **`ofKap θ` is the tree's `ofRealProfile θ` (Track D1) tilted by `e^{u/2}`.** -/
theorem ofKap_k_eq_ofRealProfile (u : ℝ) :
    (ofKap θ hs hc).k u = (TrackD1.ofRealProfile θ hs hc).k u * cexp ((u : ℂ) / 2) := by
  rw [ofKap_k]
  congr 2
  push_cast
  ring

theorem ofKap_k_eq_zero (hU : tsupport θ ⊆ Ioi 0) : ∀ u < 0, (ofKap θ hs hc).k u = 0 := by
  intro u hu
  rw [ofKap_k, image_eq_zero_of_notMem_tsupport (fun hh => absurd (hU hh) (not_lt.mpr hu.le)), Complex.ofReal_zero,
    zero_mul]

theorem tilt_ofKap : TrackD2.tilt (ofKap θ hs hc) (1 / 2) = fun u => ((θ u : ℝ) : ℂ) := by
  funext u
  rw [TrackD2.tilt, ofKap_k, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

theorem hasDerivAt_ofReal_comp (hs : ContDiff ℝ ∞ θ) (u : ℝ) :
    HasDerivAt (fun v => ((θ v : ℝ) : ℂ)) ((deriv θ u : ℝ) : ℂ) u :=
  ((hs.differentiable (by simp)).differentiableAt.hasDerivAt).ofReal_comp

/-- **`κ_{P₁} = −θ′`** for `P = ofKap θ`. -/
theorem tilt_velP_ofKap : TrackD2.tilt (velP (ofKap θ hs hc)) (1 / 2) = fun u => -((deriv θ u : ℝ) : ℂ) := by
  rw [TrackF2.tilt_velP, tilt_ofKap]
  funext u
  rw [(hasDerivAt_ofReal_comp hs u).deriv]

/-- **`ĥ_{ofKap θ}(1) = ∫ θ(u) e^{−u/2} du`.** -/
theorem hhat_ofKap_one : hhat (ofKap θ hs hc) 1 = ∫ u, ((θ u * Real.exp (-(u / 2)) : ℝ) : ℂ) := by
  unfold hhat
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ofKap_k]
  rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-! ## 4. The pairings tested by the density proofs -/

/-- **`⟪outData (ofKap θ), x⟫ = −i ∫ θ′(u) (outRep x)(u) du`.** -/
theorem inner_outData_ofKap (x : En) :
    ⟪outData (ofKap θ hs hc), x⟫_ℂ = -I * ∫ u, ((deriv θ u : ℝ) : ℂ) * (outRep x : ℝ → ℂ) u := by
  rw [← LinearIsometryEquiv.inner_map_map outRep, TrackF2.outRep_outData, inner_smul_left, L2.inner_def]
  have e : ∫ u, ⟪((kapS (velP (ofKap θ hs hc))).toLp 2 volume : ℝ → ℂ) u, (outRep x : ℝ → ℂ) u⟫_ℂ =
      -∫ u, ((deriv θ u : ℝ) : ℂ) * (outRep x : ℝ → ℂ) u := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(kapS (velP (ofKap θ hs hc))).coeFn_toLp 2 volume] with u h1
    rw [h1, TrackF2.coe_kapS, tilt_velP_ofKap, RCLike.inner_apply, map_neg, Complex.conj_ofReal]
    ring
  rw [e, map_neg, Complex.conj_I, neg_neg]
  ring

/-- **`⟪inData (ofKap θ), x⟫ = i ∫ θ′(v) (inRep x)(−v) dv`.** -/
theorem inner_inData_ofKap (x : En) :
    ⟪inData (ofKap θ hs hc), x⟫_ℂ = I * ∫ v, ((deriv θ v : ℝ) : ℂ) * (inRep x : ℝ → ℂ) (-v) := by
  rw [← LinearIsometryEquiv.inner_map_map inRep, TrackF2.inRep_inData, inner_smul_left, L2.inner_def]
  have e : ∫ u, ⟪((kapRS (velP (ofKap θ hs hc))).toLp 2 volume : ℝ → ℂ) u, (inRep x : ℝ → ℂ) u⟫_ℂ =
      -∫ u, (fun v => ((deriv θ v : ℝ) : ℂ) * (inRep x : ℝ → ℂ) (-v)) (-u) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(kapRS (velP (ofKap θ hs hc))).coeFn_toLp 2 volume] with u h1
    rw [h1, TrackF2.coe_kapRS, kapR, tilt_velP_ofKap, RCLike.inner_apply, map_neg, Complex.conj_ofReal, neg_neg]
    ring
  rw [e, integral_neg_eq_self (fun v => ((deriv θ v : ℝ) : ℂ) * (inRep x : ℝ → ℂ) (-v)) volume, Complex.conj_I]
  ring

end RH.WaveSystem.TrackG2
