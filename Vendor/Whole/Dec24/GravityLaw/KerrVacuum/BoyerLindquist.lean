import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Vacuum
import Vendor.Whole.Dec24.GravityLaw.Covariance
import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic

/-!
# Kerr in Boyer–Lindquist coordinates, and Schwarzschild

`kerrBL M a` is the metric field of `RH.GravityLaw.Horizon`, whose quadratic form is the record's `RH.QueensKerr.kerr`. Where
`sin θ ≠ 0` it is the pullback of `kerrCos M a` under `(t, r, θ, φ) ↦ (t, r, cos θ, φ)` (`kerrBL_eq_pullback`). It solves the vacuum
equations on `{Σ ≠ 0, Δ ≠ 0, sin θ ≠ 0}` (`kerrBL_isVacuum`), and in the exterior of the outer horizon it is Lorentzian
(`kerrBL_exterior`). At `a = 0` it is Schwarzschild's metric (`schwarzschild_isVacuum`).

On the proof path: the horizons, temperatures and areas of the record are quantities of `RH.QueensKerr.kerr`; this makes them
quantities of a solution of Einstein's equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

open RH.GravityLaw.Calculus RH.GravityLaw.Covariance Filter Real
open scoped Topology Matrix

variable {M a : ℝ} {p : Coord 4}

/-- Kerr's metric in Boyer–Lindquist coordinates `(t, r, θ, φ)`. -/
abbrev kerrBL (M a : ℝ) : MetricField 4 := Horizon.kerrBL M a

/-- **The quadratic form of `kerrBL` is the record's Kerr metric.** -/
theorem quad_kerrBL (M a : ℝ) (x v : Coord 4) :
    quad (kerrBL M a) x v = RH.QueensKerr.kerr M a (x 1) (x 2) (v 0) (v 1) (v 2) (v 3) := Horizon.quad_kerrBL M a x v

/-- The change of coordinates `θ ↦ c = cos θ`. -/
def cosChart : Coord 4 → Coord 4 := fun p => ![p 0, p 1, cos (p 2), p 3]

theorem jacobian_cosChart (p : Coord 4) : jacobian cosChart p = Matrix.diagonal ![1, 1, -sin (p 2), 1] := by
  ext a i
  have h0 : ∀ (b i : Fin 4), coordPartial i (fun q : Coord 4 => q b) p = if i = b then 1 else 0 := fun b i => by
    rw [coordPartial_coord_fun (fun s => s) i b p, deriv_id'']
  have h2 : coordPartial i (fun q : Coord 4 => cos (q 2)) p = if i = 2 then -sin (p 2) else 0 := by
    rw [coordPartial_coord_fun cos i 2 p, Real.deriv_cos]
  revert a
  refine all4 ?_ ?_ ?_ ?_
  · refine (h0 0 i).trans ?_; fin_cases i <;> simp [Matrix.diagonal]
  · refine (h0 1 i).trans ?_; fin_cases i <;> simp [Matrix.diagonal]
  · refine h2.trans ?_; fin_cases i <;> simp [Matrix.diagonal]
  · refine (h0 3 i).trans ?_; fin_cases i <;> simp [Matrix.diagonal]

/-- **Boyer–Lindquist is the pullback of the `cos θ` chart**, off the axis. -/
theorem kerrBL_eq_pullback (M a : ℝ) (hs : sin (p 2) ≠ 0) : kerrBL M a p = pullback cosChart (kerrCos M a) p := by
  have e1 : (cosChart p) 1 = p 1 := rfl
  have e2 : (cosChart p) 2 = cos (p 2) := rfl
  have hv : vv (cosChart p) = sin (p 2) ^ 2 := by rw [vv, e2]; linarith [sin_sq_add_cos_sq (p 2)]
  have hS : Sg a (cosChart p) = Horizon.Sig a (p 1) (p 2) := rfl
  have hD : Dl a (kerrH M) (cosChart p) = Horizon.Del M a (p 1) := by simp only [Dl, kerrH, e1, Horizon.Del]; ring
  simp only [pullback, jacobian_cosChart, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  revert i j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [kerrBL, Horizon.kerrBL, kerrCos, kerrAnsatz, hv, hS, hD, e1, kerrH] <;> entries <;>
    first | ring1 | (field_simp; done)

theorem isOpen_ansatzDomain {h : ℝ → ℝ} (hh : Continuous h) (a : ℝ) : IsOpen (ansatzDomain a h) :=
  isOpen_iff_mem_nhds.2 fun _ hq => eventually_mem hq hh.continuousAt

theorem continuous_kerrH (M : ℝ) : Continuous (kerrH M) := continuous_const.mul continuous_id

theorem isOpen_kerrDomain (M a : ℝ) : IsOpen (Horizon.kerrDomain M a) := by
  have c1 : Continuous fun q : Coord 4 => Horizon.Sig a (q 1) (q 2) := by unfold Horizon.Sig; fun_prop
  have c2 : Continuous fun q : Coord 4 => Horizon.Del M a (q 1) := by unfold Horizon.Del; fun_prop
  have c3 : Continuous fun q : Coord 4 => sin (q 2) := by fun_prop
  exact (isOpen_ne_fun c1 continuous_const).inter ((isOpen_ne_fun c2 continuous_const).inter (isOpen_ne_fun c3 continuous_const))

theorem cosChart_mapsTo (M a : ℝ) : Set.MapsTo cosChart (Horizon.kerrDomain M a) (ansatzDomain a (kerrH M)) := by
  rintro q ⟨h1, h2, h3⟩
  have h4 : cos (q 2) ^ 2 < 1 := by
    have : 0 < sin (q 2) ^ 2 := by positivity
    linarith [sin_sq_add_cos_sq (q 2)]
  refine ⟨h1, ?_, (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h4)).1, (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h4)).2⟩
  have : Dl a (kerrH M) (cosChart q) = Horizon.Del M a (q 1) := by
    change q 1 ^ 2 + a ^ 2 - 2 * M * q 1 = _; unfold Horizon.Del; ring
  rw [this]; exact h2

/-- `θ ↦ cos θ` is a smooth change of coordinates with nonzero Jacobian off the axis. -/
theorem cosChart_isLocalChange (M a : ℝ) :
    IsLocalChange cosChart (Horizon.kerrDomain M a) (ansatzDomain a (kerrH M)) where
  isOpen_source := isOpen_kerrDomain M a
  isOpen_target := isOpen_ansatzDomain (continuous_kerrH M) a
  mapsTo := cosChart_mapsTo M a
  smooth q _ := by
    refine contDiffAt_pi.2 (all4 ?_ ?_ ?_ ?_)
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4) q
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) q
    · exact (contDiff_cos.contDiffAt).comp q (contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) q)
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 4) q
  det_ne q hq := by
    rw [jacobian_cosChart, Matrix.det_diagonal, Fin.prod_univ_four]
    simpa using hq.2.2

/-- The Kerr ansatz with a `C²` radial function is a `C²` nondegenerate metric on its domain. -/
theorem kerrAnsatz_isMetricOn {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (a : ℝ) : IsMetricOn (kerrAnsatz a h) (ansatzDomain a h) where
  smooth q hq := by
    have c1 : ContDiffAt ℝ 2 (fun x : Coord 4 => x 1) q := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) q
    have c2 : ContDiffAt ℝ 2 (fun x : Coord 4 => x 2) q := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) q
    have cS : ContDiffAt ℝ 2 (Sg a) q := (c1.pow 2).add (contDiffAt_const.mul (c2.pow 2))
    have cH : ContDiffAt ℝ 2 (fun x : Coord 4 => h (x 1)) q := hh.contDiffAt.comp q c1
    have cD : ContDiffAt ℝ 2 (Dl a h) q := ((c1.pow 2).add contDiffAt_const).sub cH
    have cv : ContDiffAt ℝ 2 vv q := contDiffAt_const.sub (c2.pow 2)
    have R := rel hq
    have c0 : ContDiffAt ℝ 2 (fun _ : Coord 4 => (0 : ℝ)) q := contDiffAt_const
    have c03 : ContDiffAt ℝ 2 (fun x : Coord 4 => -(a * h (x 1) * vv x) / Sg a x) q :=
      ((contDiffAt_const.mul cH).mul cv).neg.div cS R.S0
    refine all4 (all4 ?_ c0 c0 c03) (all4 c0 (cS.div cD R.D0) c0 c0) (all4 c0 c0 (cS.div cv R.v0) c0) (all4 c03 c0 c0 ?_)
    · exact contDiffAt_const.add (cH.div cS R.S0)
    · exact cv.mul (((c1.pow 2).add contDiffAt_const).add (((contDiffAt_const.mul cH).mul cv).div cS R.S0))
  symm q _ := kerrAnsatz_isSymm a h q
  nondeg q hq := by rw [det_kerrAnsatz hq]; exact neg_ne_zero.2 (pow_ne_zero 2 hq.1)

/-- **Kerr in Boyer–Lindquist coordinates solves Einstein's vacuum equations** on `{Σ ≠ 0, Δ ≠ 0, sin θ ≠ 0}`. -/
theorem kerrBL_isVacuum (M a : ℝ) : IsVacuum (kerrBL M a) (Horizon.kerrDomain M a) := by
  have hφ := cosChart_isLocalChange M a
  have hg : IsMetricOn (kerrCos M a) (ansatzDomain a (kerrH M)) :=
    kerrAnsatz_isMetricOn (contDiff_const.mul contDiff_id) a
  rw [isVacuum_congr (isOpen_kerrDomain M a) fun q hq => kerrBL_eq_pullback M a hq.2.2, isVacuum_pullback_iff hφ hg]
  rintro _ ⟨q, hq, rfl⟩
  exact kerr_isVacuum M a _ (hφ.mapsTo hq)

/-- The exterior `r > M + √(M² - a²)`, off the axis, in Boyer–Lindquist coordinates. -/
def blExterior (M a : ℝ) : Set (Coord 4) := {p | M + √(M ^ 2 - a ^ 2) < p 1 ∧ sin (p 2) ≠ 0}

theorem blExterior_nonempty (M a : ℝ) : (blExterior M a).Nonempty :=
  ⟨![0, M + √(M ^ 2 - a ^ 2) + 1, π / 2, 0], by simp [blExterior]⟩

theorem blExterior_subset (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) : blExterior M a ⊆ Horizon.kerrDomain M a := by
  rintro q ⟨h1, h2⟩
  have h3 := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  have hr : 0 < q 1 := by linarith
  have hD := Dl_pos_of_exterior (p := ![0, q 1, 0, 0]) ha haM ⟨h1, by simp, by simp⟩
  refine ⟨(Horizon.Sig_pos hr _ _).ne', ne_of_gt ?_, h2⟩
  change 0 < q 1 ^ 2 + a ^ 2 - 2 * M * q 1 at hD
  unfold Horizon.Del; linarith

/-- **In the exterior, Boyer–Lindquist Kerr is a Lorentzian solution of the vacuum equations.** -/
theorem kerrBL_exterior (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) :
    IsVacuum (kerrBL M a) (blExterior M a) ∧ ∀ p ∈ blExterior M a, IsLorentzianAt (kerrBL M a) p := by
  refine ⟨fun q hq => kerrBL_isVacuum M a q (blExterior_subset hM ha haM hq), fun q hq => ?_⟩
  have hq' := blExterior_subset hM ha haM hq
  have e := kerrBL_eq_pullback M a hq.2
  have h1 : IsLorentzianAt (pullback cosChart (kerrCos M a)) q := by
    rw [isLorentzianAt_pullback_iff (cosChart_isLocalChange M a) hq']
    have hm := cosChart_mapsTo M a hq'
    exact isLorentzianAt_kerrAnsatz hm (Dl_pos_of_exterior ha haM ⟨hq.1, hm.2.2⟩)
  unfold IsLorentzianAt at h1 ⊢
  rwa [e]

/-! ## Schwarzschild -/

/-- Schwarzschild's metric `-(1 - 2M/r) dt² + (1 - 2M/r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`. -/
def schwarzschild (M : ℝ) : MetricField 4 := fun p =>
  Matrix.diagonal ![-(1 - 2 * M / p 1), (1 - 2 * M / p 1)⁻¹, p 1 ^ 2, p 1 ^ 2 * sin (p 2) ^ 2]

/-- **At `a = 0` Kerr is Schwarzschild**, for `r ≠ 0`. -/
theorem kerrBL_zero (M : ℝ) (hr : p 1 ≠ 0) : kerrBL M 0 p = schwarzschild M p := by
  ext i j
  revert i j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [kerrBL, Horizon.kerrBL, schwarzschild, Horizon.Sig, Horizon.Del, Matrix.diagonal_apply] <;> entries <;>
    simp only [Fin.reduceEq, if_true, if_false] <;> first
      | done
      | (field_simp; done)
      | (field_simp; ring; done)
      | (simp; done)
      | (rw [show (1 - 2 * M / p 1)⁻¹ = p 1 ^ 2 / (p 1 ^ 2 * (1 - 2 * M / p 1)) by
            rw [div_mul_eq_div_div, div_self (pow_ne_zero 2 hr), one_div]]
         congr 1 <;> field_simp <;> ring)

/-- The chart of Schwarzschild's metric: `r ≠ 0`, `r ≠ 2M`, `sin θ ≠ 0`. -/
def schwarzschildDomain (M : ℝ) : Set (Coord 4) := {p | p 1 ≠ 0 ∧ p 1 ≠ 2 * M ∧ sin (p 2) ≠ 0}

theorem isOpen_schwarzschildDomain (M : ℝ) : IsOpen (schwarzschildDomain M) :=
  (isOpen_ne_fun (continuous_apply 1) continuous_const).inter
    ((isOpen_ne_fun (continuous_apply 1) continuous_const).inter
      (isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const))

theorem schwarzschildDomain_nonempty (M : ℝ) : (schwarzschildDomain M).Nonempty :=
  ⟨![0, 2 * |M| + 1, π / 2, 0], by
    have h1 := abs_nonneg M
    have h2 := le_abs_self M
    refine ⟨?_, ?_, by simp⟩
    · change 2 * |M| + 1 ≠ 0; positivity
    · change 2 * |M| + 1 ≠ 2 * M; exact ne_of_gt (by linarith)⟩

theorem schwarzschildDomain_subset {M : ℝ} : schwarzschildDomain M ⊆ Horizon.kerrDomain M 0 := by
  rintro q ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, h3⟩
  · unfold Horizon.Sig; simpa using h1
  · have : Horizon.Del M 0 (q 1) = q 1 * (q 1 - 2 * M) := by unfold Horizon.Del; ring
    rw [this]; exact mul_ne_zero h1 (sub_ne_zero.2 h2)

/-- **Schwarzschild's metric solves the vacuum equations**, on both sides of the horizon. -/
theorem schwarzschild_isVacuum (M : ℝ) : IsVacuum (schwarzschild M) (schwarzschildDomain M) := by
  rw [← isVacuum_congr (isOpen_schwarzschildDomain M) fun q hq => kerrBL_zero M hq.1]
  exact fun q hq => kerrBL_isVacuum M 0 q (schwarzschildDomain_subset hq)

end RH.GravityLaw.KerrVacuum
