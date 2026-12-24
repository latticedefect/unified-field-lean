import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.ProjectedSpectrum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinWeights

set_option autoImplicit false

namespace R35

noncomputable section

/-- Keep the three low weights. Replace the weight on twice-spin n + 3. -/
def polyWeight (s : ℝ) (k : ℕ) : ℝ :=
  if k < 3 then grossWeight s k else polyTailWeight (k - 3)

theorem polyWeight_high (s : ℝ) (n : ℕ) : polyWeight s (n + 3) = polyTailWeight n := by
  simp [polyWeight]

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  (K J : Submodule 𝕜 H) [K.HasOrthogonalProjection] [J.HasOrthogonalProjection]

/-- Physical coefficients with only a polynomial summability requirement.
The same coefficients serve every p. -/
structure PolyProjected where
  coeff : ℕ → H
  commute : ∀ k, K.starProjection (J.starProjection (coeff k)) =
    J.starProjection (K.starProjection (coeff k))
  centered : K.starProjection (J.starProjection (coeff 0)) = 0
  finite : Summable (fun n => polyTailWeight n * ‖coeff (n + 3)‖ ^ 2)

namespace PolyProjected

variable {K J} (x : PolyProjected K J) (s : ℝ)

def mass (k : ℕ) : Quad := projectionMass K J (x.coeff k)

/-- The replacement gross reading uses the polynomial energy on each
physical projection, with the same vacuum as in the original formula. -/
def readings : GraphReadings :=
  ⟨projectionReadings K J (x.coeff 0) 1, projectionReadings K J (x.coeff 1) 0,
    projectionReadings K J (x.coeff 2) 0,
    ⟨1 + ∑' k, polyWeight s k * ‖x.coeff k‖ ^ 2,
     1 + ∑' k, polyWeight s k * ‖K.starProjection (J.starProjection (x.coeff k))‖ ^ 2,
     1 + ∑' k, polyWeight s k * ‖K.starProjection (x.coeff k)‖ ^ 2,
     1 + ∑' k, polyWeight s k * ‖J.starProjection (x.coeff k)‖ ^ 2⟩⟩

private def scale (k : ℕ) : 𝕜 := (Real.sqrt (polyWeight s k / grossWeight s k) : ℝ)

private theorem energy (k : ℕ) (v : H) :
    grossWeight s k * ‖(scale s k : 𝕜) • v‖ ^ 2 = polyWeight s k * ‖v‖ ^ 2 := by
  have hg : 0 < grossWeight s k := Real.exp_pos _
  have hw : 0 ≤ polyWeight s k := by
    unfold polyWeight
    split
    · exact hg.le
    · exact polyTailWeights.nonneg _
  rw [norm_smul, mul_pow, scale, RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (div_nonneg hw hg.le),
    ← mul_assoc, mul_div_cancel₀ _ hg.ne']

private theorem low (k : ℕ) (h : k < 3) : (scale s k : 𝕜) = 1 := by
  have hg : 0 < grossWeight s k := Real.exp_pos _
  simp [scale, polyWeight, h, hg.ne']

/-- Auxiliary budget for reusing the exponential graph algebra. Only its
rescaled vectors are charged the exponential weights. -/
def budget : ProjectedSpectrum K J s where
  coeff := fun k => (scale s k : 𝕜) • x.coeff k
  commute := by intro k; simp only [map_smul, x.commute]
  centered := by simp only [map_smul, x.centered, smul_zero]
  finite := by
    apply (summable_nat_add_iff 3).mp
    simpa only [energy, polyWeight_high] using x.finite

theorem budget_low (k : ℕ) (h : k < 3) : ((x.budget s).mass k) = x.mass k := by
  simp only [ProjectedSpectrum.mass, budget, low s k h, one_smul, mass]

theorem budget_readings : (x.budget s).readings = x.readings s := by
  have hg := (x.budget s).gross_readings
  simp only [budget, map_smul, energy] at hg
  apply (GraphReadings.mk.injEq _ _ _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, hg⟩ <;>
    simp only [budget, low s 0 (by decide), low s 1 (by decide),
      low s 2 (by decide), one_smul]

theorem corner_energy (n : ℕ) :
    grossWeight s (n + 3) * ((x.budget s).mass (n + 3)).a =
      polyTailWeight n * (x.mass (n + 3)).a := by
  simp only [ProjectedSpectrum.mass, budget, projectionMass, map_smul, energy, polyWeight_high, mass]

theorem off_energy (n : ℕ) :
    grossWeight s (n + 3) * ((x.budget s).mass (n + 3)).off =
      polyTailWeight n * (x.mass (n + 3)).off := by
  simp only [Quad.off, mul_add, ProjectedSpectrum.mass, budget, projectionMass, map_smul,
    energy, polyWeight_high, mass]

theorem corner_series :
    HasSum (fun n => polyTailWeight n * (x.mass (n + 3)).a)
      ((x.readings s).qg.a - (x.readings s).q0.a - Real.exp (3 / 2 * s) * (x.readings s).q12.a -
        Real.exp (4 * s) * (x.readings s).q2.a) := by
  rw [← x.budget_readings s]
  exact (x.budget s).spectrum.corner_series.congr_fun fun n => (x.corner_energy s n).symm

/-- The signed subtraction uses identical spin-zero mass inside both terms.
The remainder pays the full polynomial tail of the original coefficients. -/
theorem off_series :
    HasSum (fun n => polyTailWeight n * (x.mass (n + 3)).off)
      ((x.readings s).qg.off - (x.readings s).q0.off -
        Real.exp (3 / 2 * s) * (x.readings s).q12.off -
        Real.exp (4 * s) * (x.readings s).q2.off) := by
  rw [← x.budget_readings s]
  exact (x.budget s).spectrum.off_series.congr_fun fun n => (x.off_energy s n).symm

end PolyProjected

end

end R35
