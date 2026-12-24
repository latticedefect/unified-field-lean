import Vendor.Whole.Dec24.GravityLaw.DeWittWave
import Vendor.Whole.Dec24.GravityLaw.Evolution.KleinGordon

/-!
# The Wheeler–DeWitt equation in `s` is the wave equation of the DeWitt metric

* `waveOpC_eq`: on a `C²` function `F` of the three scale factors, the wave operator of `RH.GravityLaw.DeWittWave.dewittMetric`
  at `β(s, x, y)` is `−½ s⁻²` times `wdwOp`, the operator `s² ∂_s² + 2 s ∂_s + hypLap`, on `(s, x + iy) ↦ F(β(s, x, y))`.
* `field_solves`: every finite combination of the separated solutions `s^{−s_j} ψ_j`, `s^{s_j − 1} ψ_j`, read as a function of
  the scale factors, satisfies the wave equation of the DeWitt metric on the nappe.

On the proof path: it derives from a metric the equation whose solutions `RH.GravityLaw.Evolution` evolves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Evolution

open Complex Set RH.BilliardBound

open scoped Topology

open RH.GravityLaw.DeWittWave (dewittMetric nappe sOf xOf yOf)
open RH.WallLattice (betaVec)

/-- **The equation in `s` is the wave equation of the DeWitt metric**, up to the factor `−½ s⁻²`. -/
theorem waveOpC_eq {G : Coord 3 → ℂ} (hG : ContDiffOn ℝ 2 G nappe) {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    waveOpC dewittMetric G (betaVec s x y) =
      -(1 / 2) * ((s : ℂ) ^ 2)⁻¹ * wdwOp (fun t z => G (betaVec t z.re z.im)) s (x + y * I) := by
  have h := DeWittWave.polar_form_hypLap hG (s := s) (x := x) (y := y) hs hy
  rw [DeWittWave.wdwOp] at h
  rw [h, wdwOp]
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  simp only [hre, him]
  have hc : ContDiffOn ℝ 2 (fun t : ℝ => G (betaVec t x y)) (Ioi 0) := by
    refine hG.comp (ContDiff.contDiffOn ?_) fun t ht => DeWittWave.betaVec_mem ht hy
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · show ContDiff ℝ 2 fun t : ℝ => t * x / y
      fun_prop
    · show ContDiff ℝ 2 fun t : ℝ => t * (1 - x) / y
      fun_prop
    · show ContDiff ℝ 2 fun t : ℝ => t * (x * (x - 1) + y ^ 2) / y
      fun_prop
  have d2 : HasDerivAt (deriv fun t : ℝ => G (betaVec t x y)) (deriv (deriv fun t : ℝ => G (betaVec t x y)) s) s :=
    (((hc.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hs)).hasDerivAt
  have d3 := ((DeWittWave.hasDerivAt_ofReal' s).fun_pow 2).mul d2
  have e : deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv (fun w : ℝ => G (betaVec w x y)) u) s =
      (s : ℂ) ^ 2 * deriv (deriv fun t : ℝ => G (betaVec t x y)) s +
        2 * s * deriv (fun t : ℝ => G (betaVec t x y)) s := by
    refine d3.deriv.trans ?_
    push_cast
    ring
  rw [e]

/-- A function of `(s, z)` read as a function of the three scale factors. -/
def field (Ψ : ℝ → ℂ → ℂ) (v : Coord 3) : ℂ := Ψ (sOf v) (xOf v + yOf v * I)

theorem field_betaVec (Ψ : ℝ → ℂ → ℂ) {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    field Ψ (betaVec s x y) = Ψ s (x + y * I) := by
  rw [field, DeWittWave.sOf_betaVec hs hy, DeWittWave.xOf_betaVec hs hy, DeWittWave.yOf_betaVec hs hy]

namespace WaveFamily

variable (F : WaveFamily)

theorem field_contDiffOn {Ψ : ℝ → ℂ → ℂ} (h : Ψ ∈ F.solSpan) : ContDiffOn ℝ 2 (field Ψ) nappe := by
  induction h using Submodule.span_induction with
  | mem Ψ h =>
    obtain ⟨m, rfl⟩ := h
    have h1 := DeWittWave.wdwWave_contDiffOn (F.wave (idx m)).smooth (F.modeExpo m) 2
    rw [mode_eq]
    exact_mod_cast h1
  | zero => exact contDiffOn_const
  | add Ψ Ξ _ _ h h' => exact h.add h'
  | smul c Ψ _ h => exact contDiffOn_const.mul h

/-- **Finite combinations of the separated solutions solve the wave equation of the DeWitt metric** on the nappe. -/
theorem field_solves {Ψ : ℝ → ℂ → ℂ} (h : Ψ ∈ F.solSpan) : ∀ v ∈ nappe, waveOpC dewittMetric (field Ψ) v = 0 := by
  intro v hv
  obtain ⟨s, x, y, hs, hy, rfl⟩ : ∃ s x y : ℝ, 0 < s ∧ 0 < y ∧ betaVec s x y = v :=
    ⟨_, _, _, DeWittWave.sOf_pos hv, DeWittWave.yOf_pos hv, DeWittWave.betaVec_unpolar hv⟩
  rw [waveOpC_eq (F.field_contDiffOn h) hs hy]
  have hsol : IsWheelerDeWitt Ψ := F.solSpan_le h
  have hz : (x + y * I : ℂ) ∈ upper := mem_upper hy
  have hG : IsWheelerDeWitt fun t z => Ψ t z := hsol
  -- the two functions agree on `s > 0`, `Im z > 0`
  have e : wdwOp (fun t z => field Ψ (betaVec t z.re z.im)) s (x + y * I) = wdwOp Ψ s (x + y * I) := by
    have h1 : ∀ t : ℝ, 0 < t → ∀ z ∈ upper, field Ψ (betaVec t z.re z.im) = Ψ t z := fun t ht z hz => by
      rw [field_betaVec Ψ ht hz, Complex.re_add_im]
    have ev : ∀ {t : ℝ}, 0 < t → (fun u : ℝ => field Ψ (betaVec u (x + y * I : ℂ).re (x + y * I : ℂ).im)) =ᶠ[𝓝 t]
        fun u => Ψ u (x + y * I) := fun ht => by
      filter_upwards [lt_mem_nhds ht] with u hu using h1 u hu _ hz
    have ev2 : (fun t : ℝ => deriv (fun u : ℝ => field Ψ (betaVec u (x + y * I : ℂ).re (x + y * I : ℂ).im)) t) =ᶠ[𝓝 s]
        fun t => deriv (fun u : ℝ => Ψ u (x + y * I)) t := by
      filter_upwards [lt_mem_nhds hs] with t ht using (ev ht).deriv_eq
    have e3 := DeWittWave.hypLap_const_mul (G := fun z => field Ψ (betaVec s z.re z.im)) (ψ := Ψ s) (c := 1)
      (fun z hz => by rw [one_mul]; exact h1 s hs z hz) hz
    rw [one_mul] at e3
    rw [wdwOp, wdwOp, ev2.deriv_eq, (ev hs).deriv_eq, e3]
  rw [e, hsol.eq s hs _ hz, mul_zero]

end WaveFamily

end RH.GravityLaw.Evolution
