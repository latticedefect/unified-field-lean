import Vendor.Whole.Dec23.RotorLeeYang.RotorDecayProof
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.HaarJunction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.HopfHaarGauss

/-!
# Rotors with four components are spins in `SU(2)`

`toSU s = s₀ + i (s₁σ₁ + s₂σ₂ + s₃σ₃)` maps the unit sphere of `ℝ⁴` onto `SU(2)`.

* `halfReTr_toSU`: `½ Re tr (U V⁻¹)` is the scalar product of the unit vectors;
* `exists_leftMul`: left multiplication by an element of `SU(2)` is an isometry of the sphere;
* `map_toSU`: the uniform measure of the sphere goes to the Haar measure `sunHaar 2` of the lattice gauge theory;
* `integral_toSU`: so integrals over `SU(2)`-valued configurations are integrals over rotors with four components.

Why it is here: it carries the Lee–Yang theorem and the decay of correlations from rotors to spins in the gauge group `SU(2)`.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MeasureTheory StatementsV3
open YMCentre.Compactified (halfReTr)

/-- `x₀ + i (x₁σ₁ + x₂σ₂ + x₃σ₃)`. -/
noncomputable def suMat4 (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![⟨x 0, x 3⟩, ⟨x 2, x 1⟩; ⟨-x 2, x 1⟩, ⟨x 0, -x 3⟩]

theorem suMat4_mem {x : Fin 4 → ℝ} (h : ∑ i, x i ^ 2 = 1) : suMat4 x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Fin.sum_univ_four] at h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [suMat4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> first | ring1 | linear_combination h
  · rw [suMat4, Matrix.det_fin_two_of]
    apply Complex.ext <;> simp <;> first | ring1 | linear_combination h

theorem suMat4_mul (a x : Fin 4 → ℝ) : suMat4 a * suMat4 x = suMat4 ![a 0 * x 0 - a 1 * x 1 - a 2 * x 2 - a 3 * x 3,
    a 0 * x 1 + a 1 * x 0 - (a 2 * x 3 - a 3 * x 2), a 0 * x 2 + a 2 * x 0 - (a 3 * x 1 - a 1 * x 3),
    a 0 * x 3 + a 3 * x 0 - (a 1 * x 2 - a 2 * x 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [suMat4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The components of a rotor have square sum one. -/
theorem comp_sq {m : ℕ} (s : Rotor m) : ∑ i, comp i s ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (s : EuclideanSpace ℝ (Fin (m + 2)))
  rw [mem_sphere_zero_iff_norm.1 s.2] at h
  simpa [comp] using h.symm

/-- The element of `SU(2)` of a unit vector of `ℝ⁴`. -/
noncomputable def toSU (s : Rotor 2) : SUN 2 := ⟨suMat4 fun i => comp i s, suMat4_mem (comp_sq s)⟩

theorem continuous_toSU : Continuous toSU := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have h := fun i => continuous_comp (m := 2) i
  have hc : ∀ {a b : Rotor 2 → ℝ}, Continuous a → Continuous b → Continuous fun s => (⟨a s, b s⟩ : ℂ) := fun ha hb => by
    have : Continuous fun s => ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I := (Complex.continuous_ofReal.comp ha).add ((Complex.continuous_ofReal.comp hb).mul continuous_const)
    exact this.congr fun s => (Complex.mk_eq_add_mul_I _ _).symm
  fin_cases i <;> fin_cases j
  · exact hc (h 0) (h 3)
  · exact hc (h 2) (h 1)
  · exact hc (h 2).neg (h 1)
  · exact hc (h 0) (h 3).neg

/-- **The coupling of two spins**: `½ Re tr (U V⁻¹)` is the scalar product. -/
theorem halfReTr_toSU (s t : Rotor 2) : halfReTr (toSU s * (toSU t)⁻¹) = dotR s t := by
  have h : ((toSU s * (toSU t)⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = suMat4 (fun i => comp i s) * star (suMat4 fun i => comp i t) := rfl
  have hd : dotR s t = comp 0 s * comp 0 t + comp 1 s * comp 1 t + comp 2 s * comp 2 t + comp 3 s * comp 3 t := by
    rw [dotR]; exact Fin.sum_univ_four _
  rw [halfReTr, h, Matrix.trace_fin_two, hd]
  simp [suMat4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]; ring

theorem halfReTr_toSU_one (s : Rotor 2) : halfReTr (toSU s) = comp 0 s := by
  rw [halfReTr, Matrix.trace_fin_two]; simp [toSU, suMat4]

/-- The unit vector of an element of `SU(2)`. -/
theorem toSU_surjective : Function.Surjective toSU := by
  intro U
  have h1 := YMIRBasin.ConcreteHaar.normSq_col U
  rw [Complex.normSq_apply, Complex.normSq_apply] at h1
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(U.1 0 0).re, (U.1 1 0).im, -(U.1 1 0).re, (U.1 0 0).im]
  have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [x]; linarith
  refine ⟨⟨x, hx⟩, YMCentre.Compactified.sun2_ext_col ?_ ?_⟩
  · apply Complex.ext <;> simp [toSU, suMat4, comp, x]
  · apply Complex.ext <;> simp [toSU, suMat4, comp, x]

/-- **Left multiplication is an isometry of the sphere.** -/
theorem exists_leftMul (a : Rotor 2) : ∃ L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4), ∀ s : Rotor 2,
    toSU a * toSU s = toSU (sphereMap (m := 2) L s) := by
  have ha : ∑ i : Fin 4, comp (m := 2) i a ^ 2 = 1 := comp_sq a
  rw [Fin.sum_univ_four] at ha
  set b : Fin 4 → ℝ := fun i => comp (m := 2) i a with hb
  let f : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x => ![b 0 * x 0 - b 1 * x 1 - b 2 * x 2 - b 3 * x 3,
    b 0 * x 1 + b 1 * x 0 - (b 2 * x 3 - b 3 * x 2), b 0 * x 2 + b 2 * x 0 - (b 3 * x 1 - b 1 * x 3),
    b 0 * x 3 + b 3 * x 0 - (b 1 * x 2 - b 2 * x 1)]
  let F : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun x => WithLp.toLp 2 (f x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [f] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [f] <;> ring }
  have hn : ∀ x, ‖F x‖ = ‖x‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change f x 0 ^ 2 + f x 1 ^ 2 + f x 2 ^ 2 + f x 3 ^ 2 = _
    have hb1 : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = 1 := ha
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * hb1
  let L := (⟨F, hn⟩ : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearIsometryEquiv rfl
  refine ⟨L, fun s => Subtype.ext ?_⟩
  exact suMat4_mul b fun i => comp (m := 2) i s

/-- **The uniform measure of the sphere is the Haar measure of `SU(2)`.** -/
theorem map_toSU : (rotorMeasure 2).map toSU = sunHaar 2 := by
  have hm := continuous_toSU.measurable
  haveI : IsProbabilityMeasure ((rotorMeasure 2).map toSU) := Measure.isProbabilityMeasure_map hm.aemeasurable
  haveI : Measure.IsMulLeftInvariant ((rotorMeasure 2).map toSU) := by
    refine ⟨fun g => ?_⟩
    obtain ⟨a, rfl⟩ := toSU_surjective g
    obtain ⟨L, hL⟩ := exists_leftMul a
    rw [Measure.map_map (measurable_const_mul _) hm]
    have h : (fun x => toSU a * x) ∘ toSU = toSU ∘ sphereMap (m := 2) L := funext hL
    rw [h, ← Measure.map_map hm (continuous_sphereMap (m := 2) L).measurable, map_sphereMap (m := 2) L]
  have h := Measure.haarMeasure_unique ((rotorMeasure 2).map toSU) (⊤ : TopologicalSpace.PositiveCompacts (SUN 2))
  rw [h]
  have h1 : (rotorMeasure 2).map toSU ((⊤ : TopologicalSpace.PositiveCompacts (SUN 2)) : Set (SUN 2)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top, measure_univ]
  rw [h1, one_smul]; rfl

theorem measurePreserving_toSU : MeasurePreserving toSU (rotorMeasure 2) (sunHaar 2) := ⟨continuous_toSU.measurable, map_toSU⟩

/-- The product Haar measure of `SU(2)`-valued configurations. -/
noncomputable abbrev su2Haar (V : Type) [Fintype V] : Measure (V → SUN 2) := Measure.pi fun _ => sunHaar 2

/-- **Integrals over `SU(2)`-valued configurations are integrals over rotors.** -/
theorem integral_toSU {V : Type} [Fintype V] {f : (V → SUN 2) → ℂ} (hf : Continuous f) :
    ∫ U, f U ∂su2Haar V = ∫ s : V → Rotor 2, f (fun x => toSU (s x)) ∂spins V 2 := by
  have hmp : MeasurePreserving (fun (s : V → Rotor 2) x => toSU (s x)) (spins V 2) (su2Haar V) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_toSU
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

end RH.RotorLeeYang
