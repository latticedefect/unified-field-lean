import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Block
import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic

/-!
# The wave equation of Kerr

`kerr_wave`: `Σ □Φ` for `Φ = ψ(t, r) Y(θ, φ)` on the metric `RH.GravityLaw.Horizon.kerrBL M a`, from the Christoffel symbols of that
metric, for every `ψ` and `Y` of class `C²` and at every point of the domain of Boyer–Lindquist coordinates. At `a = 0` the metric is
Schwarzschild's.

On the proof path: the wave equation whose radial part near the horizon is `∂_t² − ∂_{r*}²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Filter Topology Function RH.GravityLaw.Calculus
open RH.GravityLaw.Horizon (kerrBL Sig Del kerrDomain kerrExterior)

/-- `kerrBL M a` is a metric of the form `blockMetric`, so `block_wave` applies to it. -/
theorem kerrBL_block (M a : ℝ) : kerrBL M a = blockMetric
    (fun p => -(1 - 2 * M * p 1 / Sig a (p 1) (p 2))) (fun p => -(2 * M * p 1 * a * Real.sin (p 2) ^ 2 / Sig a (p 1) (p 2)))
    (fun p => Real.sin (p 2) ^ 2 * (p 1 ^ 2 + a ^ 2 + 2 * M * p 1 * a ^ 2 * Real.sin (p 2) ^ 2 / Sig a (p 1) (p 2)))
    (fun p => Sig a (p 1) (p 2) / Del M a (p 1)) (fun p => Sig a (p 1) (p 2)) := rfl

/-- The determinant of the `(t, φ)` block is `−Δ sin²θ`. -/
theorem block_det {M a r θ : ℝ} (hS : Sig a r θ ≠ 0) :
    -(1 - 2 * M * r / Sig a r θ) * (Real.sin θ ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * Real.sin θ ^ 2 / Sig a r θ)) -
      (-(2 * M * r * a * Real.sin θ ^ 2 / Sig a r θ)) ^ 2 = -(Del M a r * Real.sin θ ^ 2) := by
  have h : a ^ 2 * Real.sin θ ^ 2 = r ^ 2 + a ^ 2 - Sig a r θ := by
    unfold Sig; linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ
  unfold Del
  generalize Sig a r θ = S at *
  generalize Real.sin θ = s at *
  field_simp
  linear_combination (-2 * M * r * S * s ^ 2) * h

/-- A partial derivative of a function of `(r, θ)`, in `r`. -/
theorem partial_one {x : ℝ → ℝ → ℝ} {p : Coord 4} {x' : ℝ} (hd : DifferentiableAt ℝ (fun q : Coord 4 => x (q 1) (q 2)) p)
    (h : HasDerivAt (fun s => x s (p 2)) x' (p 1)) : coordPartial 1 (fun q : Coord 4 => x (q 1) (q 2)) p = x' := by
  rw [coordPartial_eq_deriv_update hd]
  simpa [update_of_ne] using h.deriv

/-- A partial derivative of a function of `(r, θ)`, in `θ`. -/
theorem partial_two {x : ℝ → ℝ → ℝ} {p : Coord 4} {x' : ℝ} (hd : DifferentiableAt ℝ (fun q : Coord 4 => x (q 1) (q 2)) p)
    (h : HasDerivAt (fun s => x (p 1) s) x' (p 2)) : coordPartial 2 (fun q : Coord 4 => x (q 1) (q 2)) p = x' := by
  rw [coordPartial_eq_deriv_update hd]
  simpa [update_of_ne] using h.deriv

theorem diff_div {f g : Coord 4 → ℝ} {p : Coord 4} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

/-- **The wave equation of Kerr**: for `Φ = ψ(t, r) Y(θ, φ)`,
`Σ □Φ = (Δ ψ_rr + 2(r − M) ψ_r) Y + ψ (Y_θθ + cot θ Y_θ) − ((r² + a²)²/Δ − a² sin²θ) ψ_tt Y − (4Mar/Δ) ψ_t Y_φ
  + ((Δ − a² sin²θ)/(Δ sin²θ)) ψ Y_φφ`,
with `□` the wave operator of the metric field `kerrBL M a`. -/
theorem kerr_wave {M a : ℝ} {p : Coord 4} (hp : p ∈ kerrDomain M a) {ψ Y : ℝ → ℝ → ℂ}
    (hψ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ψ q.1 q.2) (p 0, p 1)) (hY : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Y q.1 q.2) (p 2, p 3)) :
    (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) (fun q => ψ (q 0) (q 1) * Y (q 2) (q 3)) p =
      ((Del M a (p 1) : ℝ) * deriv (deriv (ψ (p 0))) (p 1) + (2 * (p 1 - M) : ℝ) * deriv (ψ (p 0)) (p 1)) * Y (p 2) (p 3)
      + ψ (p 0) (p 1) * (deriv (deriv fun θ => Y θ (p 3)) (p 2)
          + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv (fun θ => Y θ (p 3)) (p 2))
      - (((p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) - a ^ 2 * Real.sin (p 2) ^ 2 : ℝ) : ℂ) *
          deriv (deriv fun t => ψ t (p 1)) (p 0) * Y (p 2) (p 3)
      - ((4 * M * a * p 1 / Del M a (p 1) : ℝ) : ℂ) * deriv (fun t => ψ t (p 1)) (p 0) * deriv (Y (p 2)) (p 3)
      + (((Del M a (p 1) - a ^ 2 * Real.sin (p 2) ^ 2) / (Del M a (p 1) * Real.sin (p 2) ^ 2) : ℝ) : ℂ) *
          ψ (p 0) (p 1) * deriv (deriv (Y (p 2))) (p 3) := by
  obtain ⟨hS, hD, hs⟩ := hp
  set Φ : Coord 4 → ℂ := fun q => ψ (q 0) (q 1) * Y (q 2) (q 3) with hΦ
  -- the partial derivatives of `Φ`
  have hΦ2 : ContDiffAt ℝ 2 Φ p := by
    have h1 : ContDiffAt ℝ 2 (fun q : Coord 4 => ψ (q 0) (q 1)) p :=
      ContDiffAt.comp (f := fun q : Coord 4 => ((q 0, q 1) : ℝ × ℝ)) p hψ (by fun_prop)
    have h2 : ContDiffAt ℝ 2 (fun q : Coord 4 => Y (q 2) (q 3)) p :=
      ContDiffAt.comp (f := fun q : Coord 4 => ((q 2, q 3) : ℝ × ℝ)) p hY (by fun_prop)
    exact h1.mul h2
  have hd := hΦ2.differentiableAt (by norm_num)
  have d1 : coordPartial 1 Φ p = deriv (ψ (p 0)) (p 1) * Y (p 2) (p 3) := by
    rw [coordPartial_eq_deriv_update hd]; simp [hΦ, update_of_ne]
  have d2 : coordPartial 2 Φ p = ψ (p 0) (p 1) * deriv (fun θ => Y θ (p 3)) (p 2) := by
    rw [coordPartial_eq_deriv_update hd]; simp [hΦ, update_of_ne]
  have d00 : coordPartial 0 (coordPartial 0 Φ) p = deriv (deriv fun t => ψ t (p 1)) (p 0) * Y (p 2) (p 3) := by
    rw [coordPartial_line_two hΦ2]; simp [hΦ, update_of_ne]
  have d11 : coordPartial 1 (coordPartial 1 Φ) p = deriv (deriv (ψ (p 0))) (p 1) * Y (p 2) (p 3) := by
    rw [coordPartial_line_two hΦ2]; simp [hΦ, update_of_ne]
  have d22 : coordPartial 2 (coordPartial 2 Φ) p = ψ (p 0) (p 1) * deriv (deriv fun θ => Y θ (p 3)) (p 2) := by
    rw [coordPartial_line_two hΦ2]; simp [hΦ, update_of_ne]
  have d33 : coordPartial 3 (coordPartial 3 Φ) p = ψ (p 0) (p 1) * deriv (deriv (Y (p 2))) (p 3) := by
    rw [coordPartial_line_two hΦ2]; simp [hΦ, update_of_ne]
  have d03 : coordPartial 0 (coordPartial 3 Φ) p = deriv (fun t => ψ t (p 1)) (p 0) * deriv (Y (p 2)) (p 3) := by
    rw [coordPartial_line_two hΦ2]; simp [hΦ, update_of_ne]
  have d30 : coordPartial 3 (coordPartial 0 Φ) p = deriv (fun t => ψ t (p 1)) (p 0) * deriv (Y (p 2)) (p 3) := by
    rw [coordPartial_line_two hΦ2]; simp [hΦ, update_of_ne]
  -- the metric
  have hdet := block_det (M := M) hS
  have cS : DifferentiableAt ℝ (fun q : Coord 4 => Sig a (q 1) (q 2)) p := by unfold Sig; fun_prop
  have cD : DifferentiableAt ℝ (fun q : Coord 4 => Del M a (q 1)) p := by unfold Del; fun_prop
  have cSD : DifferentiableAt ℝ (fun q : Coord 4 => Sig a (q 1) (q 2) / Del M a (q 1)) p :=
    diff_div cS cD hD
  have hdet' : (fun q : Coord 4 => -(1 - 2 * M * q 1 / Sig a (q 1) (q 2)) *
      (Real.sin (q 2) ^ 2 * (q 1 ^ 2 + a ^ 2 + 2 * M * q 1 * a ^ 2 * Real.sin (q 2) ^ 2 / Sig a (q 1) (q 2))) -
      (-(2 * M * q 1 * a * Real.sin (q 2) ^ 2 / Sig a (q 1) (q 2))) ^ 2) =ᶠ[𝓝 p]
      fun q => -(Del M a (q 1) * Real.sin (q 2) ^ 2) := by
    filter_upwards [cS.continuousAt.eventually_ne hS] with q hq using block_det hq
  have hsd : ∀ θ, HasDerivAt (fun s => Real.sin s ^ 2) (2 * Real.sin θ * Real.cos θ) θ := fun θ => by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 2
  have hDd : ∀ r, HasDerivAt (Del M a) (2 * (r - M)) r := fun r => by
    unfold Del
    have := (((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul (2 * M))).add_const (a ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hSr : ∀ r θ, HasDerivAt (fun s => Sig a s θ) (2 * r) r := fun r θ => by
    unfold Sig
    simpa using ((hasDerivAt_id r).pow 2).add_const (a ^ 2 * Real.cos θ ^ 2)
  have hSt : ∀ r θ, HasDerivAt (fun s => Sig a r s) (-(2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ := fun r θ => by
    unfold Sig
    have := (((Real.hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have m1 : coordPartial 1 (fun q : Coord 4 => -(Del M a (q 1) * Real.sin (q 2) ^ 2)) p =
      -(2 * (p 1 - M) * Real.sin (p 2) ^ 2) :=
    partial_one (x := fun r θ => -(Del M a r * Real.sin θ ^ 2)) (by fun_prop) ((hDd _).mul_const _).fun_neg
  have m2 : coordPartial 2 (fun q : Coord 4 => -(Del M a (q 1) * Real.sin (q 2) ^ 2)) p =
      -(Del M a (p 1) * (2 * Real.sin (p 2) * Real.cos (p 2))) :=
    partial_two (x := fun r θ => -(Del M a r * Real.sin θ ^ 2)) (by fun_prop) ((hsd _).const_mul _).fun_neg
  have e1 : coordPartial 1 (fun q : Coord 4 => Sig a (q 1) (q 2)) p = 2 * p 1 := partial_one cS (hSr _ _)
  have e2 : coordPartial 2 (fun q : Coord 4 => Sig a (q 1) (q 2)) p = -(2 * a ^ 2 * Real.cos (p 2) * Real.sin (p 2)) :=
    partial_two cS (hSt _ _)
  have c1 : coordPartial 1 (fun q : Coord 4 => Sig a (q 1) (q 2) / Del M a (q 1)) p =
      (2 * p 1 * Del M a (p 1) - Sig a (p 1) (p 2) * (2 * (p 1 - M))) / Del M a (p 1) ^ 2 :=
    partial_one (p := p) (x := fun r θ => Sig a r θ / Del M a r) cSD ((hSr _ _).fun_div (hDd _) hD)
  have c2 : coordPartial 2 (fun q : Coord 4 => Sig a (q 1) (q 2) / Del M a (q 1)) p =
      -(2 * a ^ 2 * Real.cos (p 2) * Real.sin (p 2)) / Del M a (p 1) :=
    partial_two (p := p) (x := fun r θ => Sig a r θ / Del M a r) cSD ((hSt _ _).div_const _)
  have dA : DifferentiableAt ℝ (fun q : Coord 4 => -(1 - 2 * M * q 1 / Sig a (q 1) (q 2))) p :=
    ((differentiableAt_const _).sub (diff_div (by fun_prop) cS hS)).neg
  have dB : DifferentiableAt ℝ (fun q : Coord 4 => -(2 * M * q 1 * a * Real.sin (q 2) ^ 2 / Sig a (q 1) (q 2))) p :=
    (diff_div (by fun_prop) cS hS).neg
  have dF : DifferentiableAt ℝ (fun q : Coord 4 => Real.sin (q 2) ^ 2 *
      (q 1 ^ 2 + a ^ 2 + 2 * M * q 1 * a ^ 2 * Real.sin (q 2) ^ 2 / Sig a (q 1) (q 2))) p := by
    have : DifferentiableAt ℝ (fun q : Coord 4 => 2 * M * q 1 * a ^ 2 * Real.sin (q 2) ^ 2 / Sig a (q 1) (q 2)) p :=
      diff_div (by fun_prop) cS hS
    fun_prop
  have hdne : -(Del M a (p 1) * Real.sin (p 2) ^ 2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hD (pow_ne_zero 2 hs))
  rw [kerrBL_block, block_wave (by rw [hdet]; exact hdne) (div_ne_zero hS hD) hS dA dB dF ?_ ?_ Φ, coordPartial_congr hdet' 1,
    coordPartial_congr hdet' 2, hdet, m1, m2, e1, e2, c1, c2, d1, d2, d00, d11, d22, d33, d03, d30]
  · have hh : a ^ 2 * Real.sin (p 2) ^ 2 = p 1 ^ 2 + a ^ 2 - Sig a (p 1) (p 2) := by
      unfold Sig; linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (p 2)
    have hDD : 2 * M * p 1 = p 1 ^ 2 + a ^ 2 - Del M a (p 1) := by unfold Del; ring
    -- real coefficients
    have k0 : Sig a (p 1) (p 2) * (Real.sin (p 2) ^ 2 * (p 1 ^ 2 + a ^ 2 + 2 * M * p 1 * a ^ 2 * Real.sin (p 2) ^ 2 /
        Sig a (p 1) (p 2)) / -(Del M a (p 1) * Real.sin (p 2) ^ 2)) =
        -((p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) - a ^ 2 * Real.sin (p 2) ^ 2) := by
      field_simp
      linear_combination (-(p 1 ^ 2 + a ^ 2)) * hh + (-(a ^ 2 * Real.sin (p 2) ^ 2)) * hDD
    have k3 : Sig a (p 1) (p 2) * (-(1 - 2 * M * p 1 / Sig a (p 1) (p 2)) / -(Del M a (p 1) * Real.sin (p 2) ^ 2)) =
        (Del M a (p 1) - a ^ 2 * Real.sin (p 2) ^ 2) / (Del M a (p 1) * Real.sin (p 2) ^ 2) := by
      field_simp
      linear_combination hh - hDD
    have kb : Sig a (p 1) (p 2) * (-(2 * M * p 1 * a * Real.sin (p 2) ^ 2 / Sig a (p 1) (p 2)) /
        -(Del M a (p 1) * Real.sin (p 2) ^ 2)) = 2 * M * a * p 1 / Del M a (p 1) := by
      field_simp
    have kr : -(2 * (p 1 - M) * Real.sin (p 2) ^ 2) / (2 * -(Del M a (p 1) * Real.sin (p 2) ^ 2)) +
        2 * p 1 / (2 * Sig a (p 1) (p 2)) - (2 * p 1 * Del M a (p 1) - Sig a (p 1) (p 2) * (2 * (p 1 - M))) / Del M a (p 1) ^ 2 /
        (2 * (Sig a (p 1) (p 2) / Del M a (p 1))) = 2 * (p 1 - M) / Del M a (p 1) := by
      field_simp; ring
    have kt : -(Del M a (p 1) * (2 * Real.sin (p 2) * Real.cos (p 2))) / (2 * -(Del M a (p 1) * Real.sin (p 2) ^ 2)) +
        -(2 * a ^ 2 * Real.cos (p 2) * Real.sin (p 2)) / Del M a (p 1) / (2 * (Sig a (p 1) (p 2) / Del M a (p 1))) -
        -(2 * a ^ 2 * Real.cos (p 2) * Real.sin (p 2)) / (2 * Sig a (p 1) (p 2)) = Real.cos (p 2) / Real.sin (p 2) := by
      field_simp; ring
    rw [kr, kt]
    have k0' := congrArg (fun x : ℝ => (x : ℂ)) k0
    have k3' := congrArg (fun x : ℝ => (x : ℂ)) k3
    have kb' := congrArg (fun x : ℝ => (x : ℂ)) kb
    have hSc : (Sig a (p 1) (p 2) : ℂ) ≠ 0 := by exact_mod_cast hS
    have hDc : (Del M a (p 1) : ℂ) ≠ 0 := by exact_mod_cast hD
    simp only [one_div, inv_div]
    push_cast at k0' k3' kb' ⊢
    generalize (Sig a (p 1) (p 2) : ℂ) = S at *
    generalize (Del M a (p 1) : ℂ) = D at *
    generalize deriv (deriv fun t => ψ t (p 1)) (p 0) = ψtt
    generalize deriv (fun t => ψ t (p 1)) (p 0) = ψt
    generalize deriv (deriv (ψ (p 0))) (p 1) = ψrr
    generalize deriv (ψ (p 0)) (p 1) = ψr
    generalize deriv (deriv (Y (p 2))) (p 3) = Yff
    generalize deriv (Y (p 2)) (p 3) = Yf
    generalize deriv (deriv fun θ => Y θ (p 3)) (p 2) = Yhh
    generalize deriv (fun θ => Y θ (p 3)) (p 2) = Yh
    have e : ∀ x y : ℂ, S * (D / S * x) = D * x ∧ S * (S⁻¹ * y) = y := fun x y => by
      constructor <;> field_simp
    rw [mul_add, mul_add, (e _ 0).1, (e 0 _).2]
    have e' : D * (ψrr * Y (p 2) (p 3) + 2 * ((p 1 : ℂ) - M) / D * (ψr * Y (p 2) (p 3))) =
        (D * ψrr + 2 * ((p 1 : ℂ) - M) * ψr) * Y (p 2) (p 3) := by field_simp
    rw [e']
    linear_combination (ψtt * Y (p 2) (p 3)) * k0' - (2 * ψt * Yf) * kb' + (ψ (p 0) (p 1) * Yff) * k3'
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine coordPartial_eq_zero _ (fun q s => ?_) p <;> simp [update_of_ne]

end RH.GravityLaw.Bogoliubov
