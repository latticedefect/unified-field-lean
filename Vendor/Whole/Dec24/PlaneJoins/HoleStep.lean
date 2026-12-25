import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec18.TurokCmHartnollMp.ModularHole

/-!
# A neighbour step is extremal, the photon's hole, extremal

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".

`RH.ModularHole.modular_hole` reads a `2 × 2` matrix of determinant 1 and trace `t` as the Kerr hole `M = t/4`,
`a = ½`: parabolic is extremal, hyperbolic is sub-extremal, and the eigenvalues are twice the horizons.
`RH.D16Rung.map_nbrIso` writes a Kneser step at `p` as a shear, the boost `boostU p`, a shear. Here the three factors are
read as holes.

* `boostMat`, `boostU_mat`: on the plane `U` the boost is the matrix `diag(1/p, p)`.
* `shearMat`, `shearE_plane`, `shearMat_mulVec`: on the plane of `w` and the null direction `e` the shear `shearE w`
  is `[[1, 0], [−B(w, w), 1]]`.
* **`boost_horizons`**, `boost_hyperbolic`, `boost_subExtremal`: the boost is hyperbolic for `p ≠ 1`, so it is a
  sub-extremal hole (`RH.ModularHole.hyperbolic_iff`), with horizons `p/2` and `1/(2p)`.
* **`boost_photon`**: it is the photon's hole of the rung `q = p²`, `RH.HeckeHoles.photon_hole` (`λ = q + 1`, horizons
  `q/2` and `½`), with the radius scaled by `p`.
* **`shear_extremal`**: each shear is the extremal hole of `RH.ModularHole.T_hole`, a double horizon at `½`.
* **`step_holes`**: so a neighbour step at `p` is extremal, the photon's hole at `q = p²`, extremal; and the photon sits
  above the extremal edge `2√q` of `RH.HeckeHoles.edge_extremal` by `(p − 1)²`, the gap of `RH.PlaneJoins.step_gap`.

Why it is here: the record's dictionary sends a Hecke eigenvalue to a hole, the Ramanujan edge to the extremal hole and
the trivial eigenvalue `q + 1` to the photon. In that dictionary the boost of a neighbour step is the photon at the rung
`q = p²`, and the two shears are extremal.

Not here: a hole for the whole step as one matrix (the step acts on `V ⊕ U`, of rank `n + 2`, not on a plane).
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix Real RH.D16Rung

/-- The boost of a step on the plane `U`, on the coordinates `(a, b)`. -/
noncomputable def boostMat (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![p⁻¹, 0; 0, p]

/-- The shear `shearE w` on the plane of `w` and `e`, on the coordinates `(s, a)` of `s w + a e`, with `n = B(w, w)`. -/
def shearMat (n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -n, 1]

theorem boostMat_det {p : ℝ} (hp : p ≠ 0) : (boostMat p).det = 1 := by
  rw [boostMat, Matrix.det_fin_two_of]
  field_simp
  ring

theorem boostMat_trace (p : ℝ) : (boostMat p).trace = p + p⁻¹ := by
  rw [boostMat, Matrix.trace_fin_two_of]
  ring

theorem shearMat_det (n : ℝ) : (shearMat n).det = 1 := by
  rw [shearMat, Matrix.det_fin_two_of]
  ring

theorem shearMat_trace (n : ℝ) : (shearMat n).trace = 2 := by
  rw [shearMat, Matrix.trace_fin_two_of]
  ring

/-- **`boostU` acts on the plane by `boostMat`.** -/
theorem boostU_mat {V : Type*} [AddCommGroup V] [Module ℚ V] (c : ℚ) (X : V × ℚ × ℚ) :
    ![(((boostU c X).2.1 : ℚ) : ℝ), (((boostU c X).2.2 : ℚ) : ℝ)] =
      boostMat (c : ℝ) *ᵥ ![((X.2.1 : ℚ) : ℝ), ((X.2.2 : ℚ) : ℝ)] := by
  obtain ⟨x, a, b⟩ := X
  rw [boostU_apply]
  ext i
  fin_cases i
  · simp [boostMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]
  · simp [boostMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The shear on the plane of `w` and `e`**: `s w + a e ↦ s w + (a − s B(w, w)) e`. -/
theorem shearE_plane {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) (w : V) (s a : ℚ) :
    shearE B w (s • w, a, 0) = (s • w, a - s * B w w, 0) := by
  rw [shearE_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show s • w + (0 : ℚ) • w = s • w
    rw [zero_smul, add_zero]
  · show a - B (s • w) w - 0 * (B w w / 2) = a - s * B w w
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem shearMat_mulVec (n s a : ℝ) : shearMat n *ᵥ ![s, a] = ![s, a - s * n] := by
  ext i
  fin_cases i
  · simp [shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- **The horizons of the boost are `p/2` and `1/(2p)`**: its eigenvalues `p` and `1/p`, halved. -/
theorem boost_horizons {p : ℝ} (hp : p ≠ 0) :
    RH.HeckeHoles.kerrDelta ((boostMat p).trace / 4) (√1 / 2) (p / 2) = 0 ∧
      RH.HeckeHoles.kerrDelta ((boostMat p).trace / 4) (√1 / 2) (p⁻¹ / 2) = 0 := by
  rw [boostMat_trace, Real.sqrt_one]
  unfold RH.HeckeHoles.kerrDelta
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **The boost is hyperbolic** for `p ≠ 1`. -/
theorem boost_hyperbolic {p : ℝ} (hp : 0 < p) (h1 : p ≠ 1) : 4 < (boostMat p).trace ^ 2 := by
  rw [boostMat_trace]
  have hne : p - p⁻¹ ≠ 0 := by
    intro h
    have hp1 : p = p⁻¹ := sub_eq_zero.1 h
    have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    rw [← hp1] at hpp
    have h2 : (p - 1) * (p + 1) = 0 := by linear_combination hpp
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h1 (by linarith)
    · linarith
  have hpos : 0 < (p - p⁻¹) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hid : (p + p⁻¹) ^ 2 = (p - p⁻¹) ^ 2 + 4 := by linear_combination 4 * hpp
  linarith

/-- **So it is a sub-extremal hole**, by the record's trichotomy. -/
theorem boost_subExtremal {p : ℝ} (hp : 0 < p) (h1 : p ≠ 1) :
    ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta ((boostMat p).trace / 4) (√1 / 2) r₁ = 0 ∧
      RH.HeckeHoles.kerrDelta ((boostMat p).trace / 4) (√1 / 2) r₂ = 0 :=
  (RH.ModularHole.hyperbolic_iff _).1 (boost_hyperbolic hp h1)

/-- **The boost is the photon's hole of the rung `q = p²`**, with the radius scaled by `p`: the hole `λ = q + 1` of
`RH.HeckeHoles.photon_hole` at `p r` is `p²` times the hole of the boost at `r`. -/
theorem boost_photon {p : ℝ} (hp : 0 < p) (r : ℝ) :
    RH.HeckeHoles.kerrDelta ((p ^ 2 + 1) / 4) (√(p ^ 2) / 2) (p * r) =
      p ^ 2 * RH.HeckeHoles.kerrDelta ((boostMat p).trace / 4) (√1 / 2) r := by
  rw [boostMat_trace, Real.sqrt_sq hp.le, Real.sqrt_one]
  unfold RH.HeckeHoles.kerrDelta
  have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  linear_combination (p * r / 2) * hpp

/-- **Each shear is the extremal hole**: a double horizon at `½`. -/
theorem shear_extremal (n r : ℝ) :
    RH.HeckeHoles.kerrDelta ((shearMat n).trace / 4) (√1 / 2) r = (r - 1 / 2) ^ 2 := by
  rw [shearMat_trace]
  exact RH.ModularHole.T_hole r

/-- **A neighbour step is extremal, the photon's hole, extremal.** For `p > 0`, `p ≠ 1`: the two shears are extremal
holes, the boost is sub-extremal with horizons `p/2` and `1/(2p)`, it is the photon of the rung `q = p²`, and the photon
is above the extremal edge `2√q` by `(p − 1)²`. -/
theorem step_holes {p : ℝ} (hp : 0 < p) (h1 : p ≠ 1) (n m : ℝ) :
    (∀ r, RH.HeckeHoles.kerrDelta ((shearMat n).trace / 4) (√1 / 2) r = (r - 1 / 2) ^ 2) ∧
      (4 < (boostMat p).trace ^ 2 ∧
        RH.HeckeHoles.kerrDelta ((boostMat p).trace / 4) (√1 / 2) (p / 2) = 0 ∧
        RH.HeckeHoles.kerrDelta ((boostMat p).trace / 4) (√1 / 2) (p⁻¹ / 2) = 0) ∧
      (∀ r, RH.HeckeHoles.kerrDelta ((p ^ 2 + 1) / 4) (√(p ^ 2) / 2) (p * r) =
        p ^ 2 * RH.HeckeHoles.kerrDelta ((boostMat p).trace / 4) (√1 / 2) r) ∧
      (∀ r, RH.HeckeHoles.kerrDelta ((shearMat m).trace / 4) (√1 / 2) r = (r - 1 / 2) ^ 2) ∧
      (p ^ 2 + 1) - 2 * √(p ^ 2) = (p - 1) ^ 2 := by
  refine ⟨shear_extremal n, ⟨boost_hyperbolic hp h1, (boost_horizons hp.ne').1, (boost_horizons hp.ne').2⟩,
    boost_photon hp, shear_extremal m, ?_⟩
  rw [Real.sqrt_sq hp.le]
  ring

end RH.PlaneJoins

#print axioms RH.PlaneJoins.boostU_mat
#print axioms RH.PlaneJoins.shearE_plane
#print axioms RH.PlaneJoins.shearMat_mulVec
#print axioms RH.PlaneJoins.boost_horizons
#print axioms RH.PlaneJoins.boost_hyperbolic
#print axioms RH.PlaneJoins.boost_subExtremal
#print axioms RH.PlaneJoins.boost_photon
#print axioms RH.PlaneJoins.shear_extremal
#print axioms RH.PlaneJoins.step_holes
