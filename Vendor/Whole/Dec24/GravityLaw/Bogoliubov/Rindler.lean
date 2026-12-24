import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Fock
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Block
import Vendor.Whole.Dec24.GravityLaw.Calculus.Curvature

/-!
# The accelerated observer in flat space

The model case. In the coordinates `(η, ξ)` with `T = e^{κξ} sinh(κη)/κ`, `X = e^{κξ} cosh(κη)/κ` the Minkowski metric is
`e^{2κξ}(−dη² + dξ²)` (`rindler_pullback`); the observer at `ξ = 0` has proper time `η` and proper acceleration `κ`
(`rindler_observer`); the wave operator is `e^{−2κξ}(−∂_η² + ∂_ξ²)` with no potential (`rindler_wave`), so the outgoing modes
`e^{−iω(η − ξ)}` solve it exactly (`rindler_mode`); `T − X = −e^{−κ(η − ξ)}/κ` (`rindler_null`). In the Minkowski vacuum the number of
particles in such a mode tends to `1/(e^{2πω/κ} − 1)` (`unruh`).

On the proof path: the same theorem with `κ` the acceleration, where every step is exact and no horizon limit is taken.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Filter Topology Function RH.GravityLaw.Calculus

/-- The Rindler wedge: `(η, ξ) ↦ (e^{κξ} sinh(κη)/κ, e^{κξ} cosh(κη)/κ)`. -/
def rindlerMap (κ : ℝ) (p : Coord 2) : Coord 2 :=
  ![Real.exp (κ * p 1) * Real.sinh (κ * p 0) / κ, Real.exp (κ * p 1) * Real.cosh (κ * p 0) / κ]

theorem rindlerMap_zero (κ : ℝ) (p : Coord 2) : rindlerMap κ p 0 = Real.exp (κ * p 1) * Real.sinh (κ * p 0) / κ := rfl

theorem rindlerMap_one (κ : ℝ) (p : Coord 2) : rindlerMap κ p 1 = Real.exp (κ * p 1) * Real.cosh (κ * p 0) / κ := rfl

/-- The metric `e^{2κξ}(−dη² + dξ²)`. -/
def rindler (κ : ℝ) : MetricField 2 := fun p => !![-Real.exp (2 * κ * p 1), 0; 0, Real.exp (2 * κ * p 1)]

/-- **The Rindler metric is the Minkowski metric in the accelerated coordinates.** -/
theorem rindler_pullback {κ : ℝ} (hκ : κ ≠ 0) : pullback (rindlerMap κ) (minkowski 2) = rindler κ := by
  funext p
  have D0 : DifferentiableAt ℝ (fun q : Coord 2 => rindlerMap κ q 0) p := by
    simp only [rindlerMap_zero]; fun_prop
  have D1 : DifferentiableAt ℝ (fun q : Coord 2 => rindlerMap κ q 1) p := by
    simp only [rindlerMap_one]; fun_prop
  have hl : ∀ s, HasDerivAt (fun s : ℝ => κ * s) κ s := fun s => by simpa using (hasDerivAt_id s).const_mul κ
  have hJ : jacobian (rindlerMap κ) p =
      !![Real.exp (κ * p 1) * Real.cosh (κ * p 0), Real.exp (κ * p 1) * Real.sinh (κ * p 0);
        Real.exp (κ * p 1) * Real.sinh (κ * p 0), Real.exp (κ * p 1) * Real.cosh (κ * p 0)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change coordPartial 0 (fun q => rindlerMap κ q 0) p = _
      rw [coordPartial_eq_deriv_update D0]
      have h := (((hl (p 0)).sinh).const_mul (Real.exp (κ * p 1))).div_const κ
      simp only [rindlerMap_zero, update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [h.deriv]; simp; field_simp
    · change coordPartial 1 (fun q => rindlerMap κ q 0) p = _
      rw [coordPartial_eq_deriv_update D0]
      have h := (((hl (p 1)).exp).mul_const (Real.sinh (κ * p 0))).div_const κ
      simp only [rindlerMap_zero, update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      rw [h.deriv]; simp; field_simp
    · change coordPartial 0 (fun q => rindlerMap κ q 1) p = _
      rw [coordPartial_eq_deriv_update D1]
      have h := (((hl (p 0)).cosh).const_mul (Real.exp (κ * p 1))).div_const κ
      simp only [rindlerMap_one, update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [h.deriv]; simp; field_simp
    · change coordPartial 1 (fun q => rindlerMap κ q 1) p = _
      rw [coordPartial_eq_deriv_update D1]
      have h := (((hl (p 1)).exp).mul_const (Real.cosh (κ * p 0))).div_const κ
      simp only [rindlerMap_one, update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      rw [h.deriv]; simp; field_simp
  have hc := Real.cosh_sq (κ * p 0)
  have he : Real.exp (2 * κ * p 1) = Real.exp (κ * p 1) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [pullback, hJ, rindler, he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowski, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  · linear_combination (-(Real.exp (κ * p 1) ^ 2)) * hc
  · ring
  · ring
  · linear_combination (Real.exp (κ * p 1) ^ 2) * hc

/-- **The observer at `ξ = 0`** has unit timelike velocity, so `η` is its proper time, and proper acceleration `κ`: the Minkowski square of
its second derivative is `κ²`. -/
theorem rindler_observer {κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) :
    quad (minkowski 2) (rindlerMap κ ![s, 0]) (fun i => deriv (fun s => rindlerMap κ ![s, 0] i) s) = -1 ∧
      quad (minkowski 2) (rindlerMap κ ![s, 0]) (fun i => deriv (deriv fun s => rindlerMap κ ![s, 0] i) s) = κ ^ 2 := by
  have hl : ∀ s, HasDerivAt (fun s : ℝ => κ * s) κ s := fun s => by simpa using (hasDerivAt_id s).const_mul κ
  have e0 : (fun s => rindlerMap κ ![s, 0] 0) = fun s => Real.sinh (κ * s) / κ := by funext s; simp [rindlerMap]
  have e1 : (fun s => rindlerMap κ ![s, 0] 1) = fun s => Real.cosh (κ * s) / κ := by funext s; simp [rindlerMap]
  have d0 : deriv (fun s => Real.sinh (κ * s) / κ) = fun s => Real.cosh (κ * s) := by
    funext s; rw [((hl s).sinh.div_const κ).deriv]; field_simp
  have d1 : deriv (fun s => Real.cosh (κ * s) / κ) = fun s => Real.sinh (κ * s) := by
    funext s; rw [((hl s).cosh.div_const κ).deriv]; field_simp
  have hc := Real.cosh_sq (κ * s)
  constructor
  · simp only [quad, minkowski, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, e0, e1, d0, d1]
    simp; linear_combination -hc
  · simp only [quad, minkowski, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, e0, e1, d0, d1]
    rw [((hl s).cosh).deriv, ((hl s).sinh).deriv]
    simp; linear_combination κ ^ 2 * hc

/-- **The Rindler wave operator** is `e^{−2κξ}(−∂_η² + ∂_ξ²)`, for every function: there is no potential. -/
theorem rindler_wave (κ : ℝ) (Φ : Coord 2 → ℂ) (p : Coord 2) :
    waveOpC (rindler κ) Φ p = ((Real.exp (-(2 * κ * p 1)) : ℝ) : ℂ) *
      (-coordPartial 0 (coordPartial 0 Φ) p + coordPartial 1 (coordPartial 1 Φ) p) := by
  have hE := Real.exp_pos (2 * κ * p 1)
  have hinv : inverseMetric (rindler κ) p = !![-Real.exp (-(2 * κ * p 1)), 0; 0, Real.exp (-(2 * κ * p 1))] := by
    refine Matrix.inv_eq_right_inv ?_
    have : Real.exp (2 * κ * p 1) * Real.exp (-(2 * κ * p 1)) = 1 := by rw [← Real.exp_add]; simp
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rindler, Matrix.mul_apply, Fin.sum_univ_two, this]
  have hd : HasDerivAt (fun s : ℝ => Real.exp (2 * κ * s)) (Real.exp (2 * κ * p 1) * (2 * κ)) (p 1) := by
    have : HasDerivAt (fun s : ℝ => 2 * κ * s) (2 * κ) (p 1) := by simpa using (hasDerivAt_id (p 1)).const_mul (2 * κ)
    exact this.exp
  have c0 : coordPartial 0 (fun q : Coord 2 => Real.exp (2 * κ * q 1)) p = 0 := by
    rw [coordPartial_coord_fun (fun s : ℝ => Real.exp (2 * κ * s)) 0 1 p]; simp
  have c1 : coordPartial 1 (fun q : Coord 2 => Real.exp (2 * κ * q 1)) p = Real.exp (2 * κ * p 1) * (2 * κ) := by
    rw [coordPartial_coord_fun (fun s : ℝ => Real.exp (2 * κ * s)) 1 1 p, if_pos rfl, hd.deriv]
  have c0' : coordPartial 0 (fun q : Coord 2 => -Real.exp (2 * κ * q 1)) p = 0 := by rw [coordPartial_neg, c0, neg_zero]
  have c1' : coordPartial 1 (fun q : Coord 2 => -Real.exp (2 * κ * q 1)) p = -(Real.exp (2 * κ * p 1) * (2 * κ)) := by
    rw [coordPartial_neg, c1]
  simp only [waveOpC, christoffel, hinv, Fin.sum_univ_two]
  simp only [rindler, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    coordPartial_const, c0, c1, c0', c1']
  push_cast
  ring

/-- **The outgoing Rindler modes solve the wave equation of flat space exactly.** -/
theorem rindler_mode (κ om : ℝ) (p : Coord 2) :
    waveOpC (rindler κ) (fun q => outMode om (q 0 - q 1)) p = 0 := by
  have hΦ : ContDiff ℝ 2 (fun q : Coord 2 => outMode om (q 0 - q 1)) := by
    unfold outMode
    have : ContDiff ℝ 2 (fun q : Coord 2 => (((q 0 - q 1 : ℝ)) : ℂ)) := 
      Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 1))
    exact (contDiff_const.mul this).neg.cexp
  have h0 : ∀ x : ℝ, HasDerivAt (outMode om) (-(Complex.I * om) * outMode om x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -(Complex.I * om * (t : ℂ))) (-(Complex.I * om)) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * om)).fun_neg
    unfold outMode; refine h1.cexp.congr_deriv ?_; ring
  have a1 : ∀ c, deriv (fun s : ℝ => outMode om (s - c)) = fun s => -(Complex.I * om) * outMode om (s - c) := fun c => by
    funext s; rw [deriv_comp_sub_const, (h0 _).deriv]
  have a2 : ∀ c, deriv (fun s : ℝ => outMode om (c - s)) = fun s => Complex.I * om * outMode om (c - s) := fun c => by
    funext s; rw [deriv_comp_const_sub, (h0 _).deriv]; ring
  rw [rindler_wave, coordPartial_line_two hΦ.contDiffAt, coordPartial_line_two hΦ.contDiffAt]
  simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide), update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    a1, a2, deriv_const_mul_field]
  ring

/-- The Minkowski null coordinate on the wedge: `T − X = −e^{−κ(η − ξ)}/κ`. -/
theorem rindler_null (κ : ℝ) (p : Coord 2) :
    rindlerMap κ p 0 - rindlerMap κ p 1 = kruskalU κ (p 0 - p 1) / κ := by
  simp only [rindlerMap_zero, rindlerMap_one, kruskalU]
  rw [show -(κ * (p 0 - p 1)) = κ * p 1 + -(κ * p 0) by ring, Real.exp_add, ← Real.cosh_sub_sinh]; ring

/-- A Rindler packet `f(η − ξ)` as a function of `T − X` on the whole line, zero outside the wedge. -/
def toMinkowski (κ : ℝ) (f : ℝ → ℂ) (U : ℝ) : ℂ := toU κ f (κ * U)

theorem toMinkowski_eq {κ : ℝ} (hκ : κ ≠ 0) (f : ℝ → ℂ) (p : Coord 2) :
    toMinkowski κ f (rindlerMap κ p 0 - rindlerMap κ p 1) = f (p 0 - p 1) := by
  rw [toMinkowski, rindler_null, mul_div_cancel₀ _ hκ, toU_kruskal hκ]

theorem occupation_toMinkowski {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) : occupation (toMinkowski κ f) = (meanNumber κ f : ℂ) := by
  obtain ⟨h1, h2⟩ := toU_smooth hκ hf hc
  have s1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (toMinkowski κ f) := h1.comp (contDiff_const.mul contDiff_id)
  have s2 : HasCompactSupport (toMinkowski κ f) := by
    have : HasCompactSupport fun x => toU κ f (κ * x) := by simpa only [smul_eq_mul] using h2.comp_smul hκ.ne'
    exact this
  obtain ⟨p1, p2⟩ := parts_scale (toU κ f) hκ
  rw [← occupation_eq hκ hf hc, occupation, occupation, dif_pos ⟨s1, s2⟩, dif_pos ⟨h1, h2⟩, mean_number, mean_number,
    kg_split s1 s2, kg_split h1 h2]
  unfold toMinkowski
  rw [p1, p2]

/-- **The accelerated observer sees the Minkowski vacuum at the temperature `κ/2π`**: for the packets `φ(δu) e^{−i om u}`, `u = η − ξ`, of
the observer of proper acceleration `κ`, the mean number of particles in the Minkowski vacuum (the frequencies of `T − X`) tends to
`1/(e^{om/T} − 1)`, `T = κ/2π`. -/
theorem unruh {κ : ℝ} (hκ : 0 < κ) {om : ℝ} (hom : 0 < om) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => occupation (toMinkowski κ (packet φ om δ))) (𝓝[>] 0)
      (𝓝 ((1 / (Real.exp (om / (κ / (2 * Real.pi))) - 1) : ℝ) : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp (meanNumber_tendsto hκ hom hφ hc h0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨s1, s2⟩ := packet_smooth hφ hc om (show 0 < δ from hδ)
  exact (occupation_toMinkowski hκ s1 s2).symm

end RH.GravityLaw.Bogoliubov
