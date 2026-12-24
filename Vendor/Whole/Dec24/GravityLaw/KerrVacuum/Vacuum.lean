import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Curvature
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgRicci
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The vacuum equations on the Kerr ansatz

The Ricci tensor of the Kerr ansatz is the table `RicT` (`ricci_kerrAnsatz`), its scalar curvature is `h″/Σ`
(`scalarCurvature_kerrAnsatz`) and its `cc` component `(r h′ - h)/(Σ (1 - c²))` (`ricci_cc_kerrAnsatz`). On a connected open region
with `r > 0` the vacuum equations hold exactly when `h(r) = C r` (`kerrAnsatz_isVacuum_iff`), and with `h(r) = 2 M r` they hold on
the whole domain (`kerr_isVacuum`), where for `Δ > 0` the metric is Lorentzian (`isLorentzianAt_kerrAnsatz`); this region contains
the exterior `r > M + √(M² - a²)` (`exterior_subset`).

On the proof path: the hole of the record is a solution of Einstein's vacuum equations, and inside this family it is the only one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

open RH.GravityLaw.Calculus Filter
open scoped Topology Matrix

variable {a M : ℝ} {h : ℝ → ℝ} {p : Coord 4}

/-- **Every component of the Ricci tensor of the Kerr ansatz**, for `h` of class `C²`: the table `RicT`. -/
theorem ricci_kerrAnsatz (hp : p ∈ ansatzDomain a h) (hh : ContDiffAt ℝ 2 h (p 1)) (k j : Fin 4) :
    ricci (kerrAnsatz a h) k j p =
      RicT a (p 1) (p 2) (Sg a p) (Dl a h p) (vv p) (h (p 1)) (deriv h (p 1)) (deriv (deriv h) (p 1)) k j := by
  rw [← alg_RicT (rel hp)]
  exact Finset.sum_congr rfl fun l _ => riemann_kerrAnsatz hp hh l k l j

/-- **The scalar curvature is `h″/Σ`.** -/
theorem scalarCurvature_kerrAnsatz (hp : p ∈ ansatzDomain a h) (hh : ContDiffAt ℝ 2 h (p 1)) :
    scalarCurvature (kerrAnsatz a h) p = deriv (deriv h) (p 1) / Sg a p := by
  rw [← alg_scalar (rel hp) (deriv h (p 1))]
  simp only [scalarCurvature, ricci_kerrAnsatz hp hh, inverseMetric_kerrAnsatz hp]
  rfl

/-- **The `cc` component is `(r h′ - h)/(Σ (1 - c²))`.** -/
theorem ricci_cc_kerrAnsatz (hp : p ∈ ansatzDomain a h) (hh : ContDiffAt ℝ 2 h (p 1)) :
    ricci (kerrAnsatz a h) 2 2 p = (p 1 * deriv h (p 1) - h (p 1)) / (Sg a p * vv p) := by
  rw [ricci_kerrAnsatz hp hh, alg_RicT_cc (rel hp)]

/-- Where `h(r) = C r` near the radius of `p`, the Ricci tensor vanishes at `p`. -/
theorem ricci_eq_zero_of_linear {C : ℝ} (hp : p ∈ ansatzDomain a h) (hC : h =ᶠ[𝓝 (p 1)] fun s => C * s) (k j : Fin 4) :
    ricci (kerrAnsatz a h) k j p = 0 := by
  have hh : ContDiffAt ℝ 2 h (p 1) := (contDiffAt_const.mul contDiffAt_id).congr_of_eventuallyEq hC
  have d0 : ∀ s, deriv (fun s => C * s) s = C := fun s => by simp
  have h1 : deriv h =ᶠ[𝓝 (p 1)] fun _ => C := hC.deriv.trans (Eventually.of_forall d0)
  have e1 : deriv h (p 1) = C := h1.eq_of_nhds
  have e2 : deriv (deriv h) (p 1) = 0 := by rw [h1.deriv_eq, deriv_const]
  have e0 : h (p 1) = C * p 1 := hC.eq_of_nhds
  rw [ricci_kerrAnsatz hp hh, e1, e2, e0]
  exact alg_vacuum (e0 ▸ rel hp) k j

/-- **Vacuum determines the radial function**: on a connected open region of the domain with `r > 0`, the Kerr ansatz with `h` of
class `C²` solves the vacuum equations exactly when `h(r) = C r` there for a constant `C`. -/
theorem kerrAnsatz_isVacuum_iff {U : Set (Coord 4)} (hU : IsOpen U) (hc : IsPreconnected U) (hd : U ⊆ ansatzDomain a h)
    (hr : ∀ q ∈ U, 0 < q 1) (hh : ∀ q ∈ U, ContDiffAt ℝ 2 h (q 1)) :
    IsVacuum (kerrAnsatz a h) U ↔ ∃ C : ℝ, ∀ q ∈ U, h (q 1) = C * q 1 := by
  constructor
  · intro hv
    have key : ∀ q ∈ U, HasFDerivAt (fun q : Coord 4 => h (q 1) / q 1) (0 : Coord 4 →L[ℝ] ℝ) q := by
      intro q hq
      have h0 := hv q hq 2 2
      rw [ricci_cc_kerrAnsatz (hd hq) (hh q hq), div_eq_zero_iff] at h0
      have h1 : q 1 * deriv h (q 1) - h (q 1) = 0 :=
        h0.resolve_right (mul_ne_zero (rel (hd hq)).S0 (rel (hd hq)).v0)
      have hne := (hr q hq).ne'
      have d1 : HasDerivAt (fun s => h s / s) 0 (q 1) := by
        have := (((hh q hq).differentiableAt (by norm_num)).hasDerivAt).div (hasDerivAt_id (q 1)) hne
        refine this.congr_deriv ?_
        simp only [id, mul_one]
        rw [show deriv h (q 1) * q 1 - h (q 1) = 0 by linarith, zero_div]
      have hpr : HasFDerivAt (fun q : Coord 4 => q 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) q :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
      have := d1.comp_hasFDerivAt q hpr
      rw [zero_smul] at this
      exact this
    rcases U.eq_empty_or_nonempty with rfl | ⟨q0, hq0⟩
    · exact ⟨0, by simp⟩
    · refine ⟨h (q0 1) / q0 1, fun q hq => ?_⟩
      have e : h (q 1) / q 1 = h (q0 1) / q0 1 :=
        hU.is_const_of_fderiv_eq_zero hc (fun x hx => (key x hx).differentiableAt.differentiableWithinAt)
          (fun x hx => (key x hx).fderiv) hq hq0
      rw [← e, div_mul_cancel₀ _ (hr q hq).ne']
  · rintro ⟨C, hC⟩ q hq k j
    refine ricci_eq_zero_of_linear (C := C) (hd hq) ?_ k j
    have hu : ContinuousAt (fun s : ℝ => Function.update q 1 s) (q 1) :=
      (continuous_const.update 1 continuous_id).continuousAt
    have hm : ∀ᶠ s in 𝓝 (q 1), Function.update q 1 s ∈ U :=
      hu.eventually (by
        change ∀ᶠ y in 𝓝 (Function.update q 1 (q 1)), y ∈ U
        rw [Function.update_eq_self]; exact hU.mem_nhds hq)
    filter_upwards [hm] with s hs
    simpa using hC _ hs

/-! ## Kerr -/

/-- The radial function of Kerr, `h(r) = 2 M r`. -/
def kerrH (M : ℝ) : ℝ → ℝ := fun s => 2 * M * s

/-- Kerr's metric of mass `M` and spin `a` in the coordinates `(t, r, c, φ)`, `c = cos θ`. -/
def kerrCos (M a : ℝ) : MetricField 4 := kerrAnsatz a (kerrH M)

/-- **Kerr solves Einstein's vacuum equations** on the whole domain of the chart. -/
theorem kerr_isVacuum (M a : ℝ) : IsVacuum (kerrCos M a) (ansatzDomain a (kerrH M)) := fun _ hp k j =>
  ricci_eq_zero_of_linear (C := 2 * M) hp (Eventually.of_forall fun _ => rfl) k j

/-- **The metric is Lorentzian where `Δ > 0`**, in Carter's frame `(r² + a²)∂_t + a ∂_φ`, `∂_r`, `∂_c`, `a v ∂_t + ∂_φ`. -/
theorem isLorentzianAt_kerrAnsatz (hp : p ∈ ansatzDomain a h) (hD : 0 < Dl a h p) : IsLorentzianAt (kerrAnsatz a h) p := by
  have R := rel hp
  have hS : 0 < Sg a p := lt_of_le_of_ne (by unfold Sg; positivity) (Ne.symm hp.1)
  have hv : 0 < vv p := vv_pos hp.2.2.1 hp.2.2.2
  have qS := Real.mul_self_sqrt hS.le
  have qD := Real.mul_self_sqrt hD.le
  have qv := Real.mul_self_sqrt hv.le
  have pS := Real.sqrt_pos.2 hS
  have pD := Real.sqrt_pos.2 hD
  have pv := Real.sqrt_pos.2 hv
  set s := √(Sg a p)
  set d := √(Dl a h p)
  set w := √(vv p)
  have hh : h (p 1) = p 1 ^ 2 + a ^ 2 - d * d := by rw [qD]; unfold Dl; ring
  have hs2 : s * s = p 1 ^ 2 + a ^ 2 * p 2 ^ 2 := qS
  have hw2 : w * w = 1 - p 2 ^ 2 := qv
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(p 1 ^ 2 + a ^ 2) / (s * d), 0, 0, a * w / s; 0, d / s, 0, 0; 0, 0, w / s, 0; a / (s * d), 0, 0, 1 / (s * w)]
  have e : Pᵀ * kerrAnsatz a h p * P = Matrix.diagonal fun i => if i = 0 then (-1 : ℝ) else 1 := by
    have r2 : p 1 ^ 2 = s * s - a ^ 2 * p 2 ^ 2 := by linarith
    have c2 : p 2 ^ 2 = 1 - w * w := by linarith
    ext i j
    revert i j
    refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
      simp only [P, kerrAnsatz, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, ← qS, ← qD, ← qv, hh] <;> entries <;>
      simp only [Fin.reduceEq, if_true, if_false] <;> first
        | done
        | (field_simp; done)
        | (field_simp; ring; done)
        | (field_simp; rw [r2, c2]; ring)
  refine ⟨kerrAnsatz_isSymm a h p, P, 0, ?_, e⟩
  have h1 := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, mul_zero] at h1
  simp at h1

/-- The exterior of the outer horizon `r = M + √(M² - a²)`, off the axis. -/
def cosExterior (M a : ℝ) : Set (Coord 4) := {p | M + √(M ^ 2 - a ^ 2) < p 1 ∧ -1 < p 2 ∧ p 2 < 1}

theorem Dl_pos_of_exterior (ha : 0 ≤ a) (haM : a ≤ M) (hp : p ∈ cosExterior M a) : 0 < Dl a (kerrH M) p := by
  have h0 : 0 ≤ M ^ 2 - a ^ 2 := by nlinarith
  have h1 := Real.sq_sqrt h0
  have h2 := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  have h3 := hp.1
  unfold Dl kerrH
  nlinarith

/-- **The exterior lies in the domain.** -/
theorem exterior_subset (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) : cosExterior M a ⊆ ansatzDomain a (kerrH M) := by
  intro p hp
  have h2 := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  have hr : 0 < p 1 := by linarith [hp.1]
  exact ⟨by unfold Sg; positivity, (Dl_pos_of_exterior ha haM hp).ne', hp.2⟩

theorem cosExterior_nonempty (M a : ℝ) : (cosExterior M a).Nonempty :=
  ⟨![0, M + √(M ^ 2 - a ^ 2) + 1, 0, 0], by simp [cosExterior]⟩

/-- **In the exterior Kerr is a Lorentzian solution of the vacuum equations.** -/
theorem kerr_exterior (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) :
    IsVacuum (kerrCos M a) (cosExterior M a) ∧ ∀ p ∈ cosExterior M a, IsLorentzianAt (kerrCos M a) p :=
  ⟨fun p hp => kerr_isVacuum M a p (exterior_subset hM ha haM hp),
   fun _ hp => isLorentzianAt_kerrAnsatz (exterior_subset hM ha haM hp) (Dl_pos_of_exterior ha haM hp)⟩

end RH.GravityLaw.KerrVacuum
