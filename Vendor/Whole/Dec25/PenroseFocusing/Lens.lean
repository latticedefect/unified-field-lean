import Vendor.Whole.Dec21.BilliardBound.Hecke

/-!
# Gravity as a lens: a bundle of light is a point of the half-plane, and a lens is a projective map

Tom, 2026-12-25: "quantum gravity is the lens, projection", "keep going where you were".

**Penrose**, *General-relativistic energy flux and elementary optics* (1966), compared a curved region of space-time with a lens; read here
through D. Lehmkuhl, C. Röken and J. Doboszewski, *On Penrose's analogy between curved spacetime regions and optical lenses*
(arXiv:2310.07337), who take the rays without rotation and without waves. A ray at height `x` with slope `u` becomes `(x + s u, u)`
after a length `s` of empty space and `(x, u − P x)` after a thin lens of power `P`, which is what a sheet of matter does to
Raychaudhuri's equation. A bundle of rays is seen only through the ratio `τ = x/u`, a point of the projective line; `ρ = −1/τ` is the
`ρ` of `Focusing.lean`.

* `flight`, `lens`, **`bench_projects`**: both act on `τ` as projective maps, the matrices `(1 s; 0 1)` and `(1 0; −P 1)` of `SL(2, ℝ)`.
  `flight_smul`: `τ ↦ τ + s`. `lens_smul`: `−1/τ ↦ −1/τ + P`.
* **`bench_never_focuses`**: a bundle with rotation is a point of the upper half-plane, and no sequence of lenses and lengths brings it to a
  focus. `kerr_point`: for Kerr that point is the complex distance `r − i a cos θ`.
* **`unit_bench`**: lenses of power `1` with gaps of length `1` make every element of `SL(2, ℤ)`; **`invariant_iff_bench`**: a function on the
  half-plane is modular invariant exactly when it does not change under one unit gap and one unit lens.
* **`beam_wave`**: the wave of a beam, `ψ = e^{iκ|x|²/2τ}/τ` with `τ ↦ τ + s`, solves the paraxial wave equation (Schrödinger's for a free
  particle in the plane). `beam_lens`: a thin lens multiplies it by the phase `e^{−iκP|x|²/2}` and moves `τ` as it moves the rays.
  **`beam_bounded`**: its size on the axis is `1/|τ + s| ≤ 1/Im τ`, so a wave of finite width has no focus; `ray_focuses`: at `Im τ = 0` the
  size is unbounded. A wave escapes Penrose's focus the way rotation does, by an imaginary part.
* `power_two_lenses`: two thin lenses at the distance `w` have the power `P + Q − PQw`. **`waves_focus_as_matter`**: a pulse of gravitational
  waves focuses in one direction by `p` and spreads in the other by `p`; two such pulses, the second turned by a right angle, have the power
  `p² w > 0` in both directions, as a sheet of matter has. This is Penrose's argument that gravity's own waves carry positive energy.
* `image_iff`: a bench makes an image, the height out independent of the slope, exactly when its upper right entry is `0`.

**Triviality check.** `bench_never_focuses` is the action of `SL(2, ℝ)` on the half-plane; the content is that the bundle is that point.
`unit_bench` is `S = T⁻¹ L⁻¹ T⁻¹` with Mathlib's generators. `beam_wave` is a computation.

What is not here: quantum gravity. The wave is a wave of light on a fixed background with thin lenses; nothing here quantises the lens, and
that the imaginary part of a wave would stop a singularity of space-time is a guess this file does not prove. That a sheet of matter is a lens
of one power, and a pulse of gravitational waves a pair of opposite powers, is taken from the sources, not derived from a metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseFocusing

open UpperHalfPlane Matrix
open scoped MatrixGroups

/-! ## 1. The bench -/

/-- A length `s` of empty space. -/
def flight (s : ℝ) : SL(2, ℝ) := ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- A thin lens of power `P`. -/
def lens (P : ℝ) : SL(2, ℝ) := ⟨!![1, 0; -P, 1], by simp [Matrix.det_fin_two_of]⟩

/-- What the bench does to a ray `(x, u)`: height and slope. -/
theorem flight_ray (s x u : ℝ) : (flight s).1 *ᵥ ![x, u] = ![x + s * u, u] := by
  ext i; fin_cases i <;> simp [flight, mulVec, dotProduct, Fin.sum_univ_two]

theorem lens_ray (P x u : ℝ) : (lens P).1 *ᵥ ![x, u] = ![x, u - P * x] := by
  ext i; fin_cases i <;> simp [lens, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **What is seen of a ray is its ratio, and a bench acts on the ratio as a projective map.** -/
theorem bench_projects (g : SL(2, ℝ)) {x u : ℝ} (hu : u ≠ 0) :
    (g.1 *ᵥ ![x, u]) 0 / (g.1 *ᵥ ![x, u]) 1 = (g 0 0 * (x / u) + g 0 1) / (g 1 0 * (x / u) + g 1 1) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
  have e1 : g.1 0 0 * x + g.1 0 1 * u = u * (g 0 0 * (x / u) + g 0 1) := by field_simp
  have e2 : g.1 1 0 * x + g.1 1 1 * u = u * (g 1 0 * (x / u) + g 1 1) := by field_simp
  rw [e1, e2, mul_div_mul_left _ _ hu]

theorem flight_smul (s : ℝ) (τ : ℍ) : ((flight s • τ : ℍ) : ℂ) = τ + s := by
  rw [coe_specialLinearGroup_apply]
  simp [flight]

/-- **A thin lens adds its power to the convergence** `ρ = −1/τ`. -/
theorem lens_smul (P : ℝ) (τ : ℍ) : -1 / ((lens P • τ : ℍ) : ℂ) = -1 / (τ : ℂ) + P := by
  have h0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [coe_specialLinearGroup_apply]
  simp [lens]
  field_simp
  ring

/-- **No bench focuses a bundle that turns**: after any lenses and lengths the point is still in the half-plane, so `τ ≠ 0` and
`ρ = −1/τ` is finite with an imaginary part. -/
theorem bench_never_focuses (g : SL(2, ℝ)) (τ : ℍ) : ((g • τ : ℍ) : ℂ) ≠ 0 ∧ 0 < (-1 / ((g • τ : ℍ) : ℂ)).im := by
  have h := (g • τ).ne_zero
  refine ⟨h, ?_⟩
  have h2 := (g • τ).im_pos
  have h3 := Complex.normSq_pos.2 h
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h2 h3

/-- **Kerr's bundle**: on the side `a cos θ < 0` its point of the half-plane is the complex distance `r − i a cos θ`, and moving along the ray
is a length of empty space. -/
theorem kerr_point {a r θ : ℝ} (h : a * Real.cos θ < 0) : ∃ τ : ℍ, (τ : ℂ) = r - Complex.I * (a * Real.cos θ : ℝ) ∧
    ∀ s : ℝ, ((flight s • τ : ℍ) : ℂ) = (r + s : ℝ) - Complex.I * (a * Real.cos θ : ℝ) := by
  generalize a * Real.cos θ = c at h
  refine ⟨⟨(r : ℂ) - Complex.I * (c : ℝ), by simpa using h⟩, rfl, fun s => ?_⟩
  rw [flight_smul]
  show (r : ℂ) - Complex.I * (c : ℝ) + s = _
  push_cast
  ring

/-- **A bench makes an image exactly when its upper right entry is `0`**: the height out does not depend on the slope in. -/
theorem image_iff (g : SL(2, ℝ)) : (∀ x u : ℝ, (g.1 *ᵥ ![x, u]) 0 = g 0 0 * x) ↔ g 0 1 = 0 := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
  constructor
  · intro h
    have := h 0 1
    simpa using this
  · intro h x u
    show g 0 0 * x + g 0 1 * u = _
    rw [h]; ring

/-- The power of a bench: minus its lower left entry, the slope it gives to a ray that comes in parallel to the axis. -/
def power (g : SL(2, ℝ)) : ℝ := -g 1 0

/-- **Two thin lenses at the distance `w`**: `P + Q − PQw`. -/
theorem power_two_lenses (P Q w : ℝ) : power (lens Q * flight w * lens P) = P + Q - P * Q * w := by
  show -((lens Q).1 * (flight w).1 * (lens P).1) 1 0 = _
  simp [lens, flight, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Two pulses of gravitational waves focus as matter does.** A pulse has the powers `p` and `−p` in two directions at right angles; the
second pulse is turned by a right angle. At the distance `w > 0` both directions have the same positive power `p² w`. -/
theorem waves_focus_as_matter {p w : ℝ} (hp : p ≠ 0) (hw : 0 < w) :
    power (lens (-p) * flight w * lens p) = p ^ 2 * w ∧ power (lens p * flight w * lens (-p)) = p ^ 2 * w ∧ 0 < p ^ 2 * w := by
  refine ⟨?_, ?_, mul_pos (sq_pos_of_ne_zero hp) hw⟩ <;> rw [power_two_lenses] <;> ring

/-! ## 2. The unit bench is the modular group -/

/-- The lens of power `1`, in `SL(2, ℤ)`. -/
def unitLens : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two_of]⟩

theorem S_eq_bench : ModularGroup.S = ModularGroup.T⁻¹ * unitLens⁻¹ * ModularGroup.T⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, eq_inv_iff_mul_eq_one]
  apply Subtype.ext
  show ModularGroup.S.1 * ModularGroup.T.1 * unitLens.1 * ModularGroup.T.1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitLens, ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Unit lenses with unit gaps make every element of `SL(2, ℤ)`.** -/
theorem unit_bench : Subgroup.closure {ModularGroup.T, unitLens} = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hT : ModularGroup.T ∈ Subgroup.closure {ModularGroup.T, unitLens} := Subgroup.subset_closure (Or.inl rfl)
  have hL : unitLens ∈ Subgroup.closure {ModularGroup.T, unitLens} := Subgroup.subset_closure (Or.inr rfl)
  rintro _ (rfl | rfl)
  · rw [S_eq_bench]
    exact mul_mem (mul_mem (inv_mem hT) (inv_mem hL)) (inv_mem hT)
  · exact hT

/-- **A function on the half-plane is modular invariant exactly when one unit gap and one unit lens leave it unchanged.** -/
theorem invariant_iff_bench {G : ℍ → ℂ} : (∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) = G τ) ↔
    (∀ τ : ℍ, G (ModularGroup.T • τ) = G τ) ∧ ∀ τ : ℍ, G (unitLens • τ) = G τ := by
  refine ⟨fun h => ⟨h _, h _⟩, fun ⟨hT, hL⟩ => ?_⟩
  have hTi : ∀ τ : ℍ, G (ModularGroup.T⁻¹ • τ) = G τ := fun τ => by rw [← hT, smul_inv_smul]
  have hLi : ∀ τ : ℍ, G (unitLens⁻¹ • τ) = G τ := fun τ => by rw [← hL, smul_inv_smul]
  refine RH.BilliardBound.invariant_of_ST (fun τ => ?_) hT
  rw [S_eq_bench, mul_smul, mul_smul, hTi, hLi, hTi]

/-! ## 3. The wave -/

/-- The wave of a beam at the point `τ` of the half-plane: `e^{iκ(x² + y²)/2τ}/τ`. -/
def beam (κ : ℝ) (τ : ℂ) (x y : ℝ) : ℂ := τ⁻¹ * Complex.exp (Complex.I * κ * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2 * τ⁻¹)

theorem beam_symm (κ : ℝ) (τ : ℂ) (x y : ℝ) : beam κ τ x y = beam κ τ y x := by
  unfold beam; rw [add_comm ((x : ℂ) ^ 2)]

theorem beam_deriv_s {κ s x y : ℝ} {τ : ℂ} (h : τ + s ≠ 0) :
    HasDerivAt (fun s : ℝ => beam κ (τ + s) x y)
      (beam κ (τ + s) x y * (-(τ + s)⁻¹ - Complex.I * κ * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2 * (τ + s)⁻¹ ^ 2)) s := by
  have h1 : HasDerivAt (fun s : ℝ => τ + (s : ℂ)) 1 s := (Complex.ofRealCLM.hasDerivAt (x := s)).const_add τ
  have h2 := h1.fun_inv h
  have h3 := (h2.const_mul (Complex.I * κ * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2)).cexp
  refine (h2.fun_mul h3).congr_deriv ?_
  unfold beam
  field_simp
  ring

theorem beam_deriv_x {κ x y : ℝ} {τ : ℂ} :
    HasDerivAt (fun x : ℝ => beam κ τ x y) (beam κ τ x y * (Complex.I * κ * x * τ⁻¹)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
  have h2 := ((((h1.fun_pow 2).add_const ((y : ℂ) ^ 2)).const_mul (Complex.I * κ)).div_const 2).mul_const τ⁻¹
  refine ((h2.cexp).const_mul τ⁻¹).congr_deriv ?_
  unfold beam
  push_cast
  ring

theorem beam_deriv_xx {κ x y : ℝ} {τ : ℂ} :
    HasDerivAt (fun x : ℝ => beam κ τ x y * (Complex.I * κ * x * τ⁻¹))
      (beam κ τ x y * ((Complex.I * κ * x * τ⁻¹) ^ 2 + Complex.I * κ * τ⁻¹)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
  refine (beam_deriv_x.fun_mul ((h1.const_mul (Complex.I * κ)).mul_const τ⁻¹)).congr_deriv ?_
  ring

/-- **The beam solves the wave equation of a lens bench**: `i ∂_s ψ = −(1/2κ)(∂_x² + ∂_y²) ψ`, with `τ ↦ τ + s`. -/
theorem beam_wave {κ s x y : ℝ} {τ : ℂ} (hκ : κ ≠ 0) (h : τ + s ≠ 0) :
    Complex.I * deriv (fun s : ℝ => beam κ (τ + s) x y) s =
      -(1 / (2 * κ)) * (deriv (deriv fun x : ℝ => beam κ (τ + s) x y) x + deriv (deriv fun y : ℝ => beam κ (τ + s) x y) y) := by
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have e1 : deriv (fun x : ℝ => beam κ (τ + s) x y) = fun x : ℝ => beam κ (τ + s) x y * (Complex.I * κ * x * (τ + s)⁻¹) :=
    funext fun _ => beam_deriv_x.deriv
  have e2 : (fun y : ℝ => beam κ (τ + s) x y) = fun y : ℝ => beam κ (τ + s) y x := funext fun _ => beam_symm _ _ _ _
  have e3 : deriv (fun y : ℝ => beam κ (τ + s) y x) = fun y : ℝ => beam κ (τ + s) y x * (Complex.I * κ * y * (τ + s)⁻¹) :=
    funext fun _ => beam_deriv_x.deriv
  rw [(beam_deriv_s h).deriv, e1, beam_deriv_xx.deriv, e2, e3, beam_deriv_xx.deriv, beam_symm κ (τ + s) y x]
  generalize beam κ (τ + s) x y = b
  field_simp
  ring_nf

/-- **A thin lens is a phase**: it multiplies the beam's exponential by `e^{−iκP(x² + y²)/2}` and moves `τ` as it moves the rays. -/
theorem beam_lens (κ P x y : ℝ) (τ : ℍ) :
    ((lens P • τ : ℍ) : ℂ) * beam κ (lens P • τ : ℍ) x y =
      Complex.exp (-(Complex.I * κ * P * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / 2)) * ((τ : ℂ) * beam κ τ x y) := by
  have h0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h1 : ((lens P • τ : ℍ) : ℂ) ≠ 0 := (lens P • τ).ne_zero
  have h2 := lens_smul P τ
  have h3 : ((lens P • τ : ℍ) : ℂ)⁻¹ = (τ : ℂ)⁻¹ - P := by
    rw [neg_div, neg_div, one_div, one_div] at h2; linear_combination -h2
  unfold beam
  rw [mul_inv_cancel_left₀ h1, mul_inv_cancel_left₀ h0, ← Complex.exp_add, h3]
  congr 1
  ring

/-- **A wave of finite width has no focus**: on the axis its size is `1/|τ + s|`, at most `1/Im τ` at every length `s`. -/
theorem beam_bounded (κ s : ℝ) (τ : ℍ) : ‖beam κ (τ + s) 0 0‖ ≤ 1 / τ.im := by
  have h1 : beam κ (τ + s) 0 0 = ((τ : ℂ) + s)⁻¹ := by simp [beam]
  have h2 : τ.im ≤ ‖(τ : ℂ) + s‖ := by
    have h3 := Complex.abs_im_le_norm ((τ : ℂ) + s)
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at h3
    exact (le_abs_self _).trans h3
  rw [h1, norm_inv, one_div]
  exact inv_anti₀ τ.im_pos h2

/-- **Without the width it focuses**: at a real `τ = r` the size on the axis passes every bound near `s = −r`. -/
theorem ray_focuses (κ r B : ℝ) : ∃ s : ℝ, B < ‖beam κ ((r : ℂ) + s) 0 0‖ := by
  refine ⟨-r + (|B| + 1)⁻¹, ?_⟩
  have h1 : (0 : ℝ) < |B| + 1 := by positivity
  have h2 : beam κ ((r : ℂ) + ((-r + (|B| + 1)⁻¹ : ℝ) : ℂ)) 0 0 = ((|B| + 1 : ℝ) : ℂ) := by
    have e : (r : ℂ) + ((-r + (|B| + 1)⁻¹ : ℝ) : ℂ) = (((|B| + 1)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    simp [beam]
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  linarith [le_abs_self B]

end RH.PenroseFocusing

#print axioms RH.PenroseFocusing.bench_projects
#print axioms RH.PenroseFocusing.lens_smul
#print axioms RH.PenroseFocusing.bench_never_focuses
#print axioms RH.PenroseFocusing.kerr_point
#print axioms RH.PenroseFocusing.power_two_lenses
#print axioms RH.PenroseFocusing.waves_focus_as_matter
#print axioms RH.PenroseFocusing.image_iff
#print axioms RH.PenroseFocusing.unit_bench
#print axioms RH.PenroseFocusing.invariant_iff_bench
#print axioms RH.PenroseFocusing.beam_wave
#print axioms RH.PenroseFocusing.beam_lens
#print axioms RH.PenroseFocusing.beam_bounded
#print axioms RH.PenroseFocusing.ray_focuses
