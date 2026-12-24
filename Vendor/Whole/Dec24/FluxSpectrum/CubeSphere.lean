import Vendor.Whole.Dec24.FluxSpectrum.CharProduct

/-!
# The boundary of a 4D cube is Migdal's sphere

On the periodic lattice `(ℤ/L)⁴` with `SU(2)` links and product Haar measure, take the six faces of the cube at `x` in the
directions `μ, ν, ρ`, each with its Wilson weight `w_β = YMCentre.Toy2D.plaqWeight β`, the first one multiplied by
`negOne ^ tw` (one unit of 't Hooft flux when `tw = 1`).

* **`cube_sphere`**: the integral over all links of the product of the six weights is `RH.YangMillsTheta.genusZ β 0 5 tw`, the
  partition function of the closed surface of genus `0` with six plaquettes and the same twist.
* `cube_sphere_hasSum`: in characters, it is `Z_β^6 ∑_a (−1)^{a tw} (a + 1)² κ_a(β)^6`, Migdal's sum on the sphere.

Why it is here: `RH.CubeGlue.cube_flux` glues the six faces of a cube into one flux with weight `1/(a + 1)⁴`; `genusZ_hasSum`
is the sum over a surface of genus `g` with exponent `2 − 2g`. Here the two meet: the boundary of the cube is a sphere,
`χ = 2`, and the 4D gluing gives the 2D genus-0 amplitude, twist included.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxSpectrum

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.YangMillsTheta RH.CubeGlue
open YMIRBasin.ConcreteHaar (negOne)

variable {L : ℕ} [NeZero L]

/-- The six faces of the cube at `x` in the directions `μ, ν, ρ`, in the order of `RH.CubeGlue.cube_flux`, the first twisted by
`negOne ^ v`. -/
def cubeFaces (x : LatticeSite L) (μ ν ρ : Fin 4) (v : ℕ) : Fin 6 → LatticeConfig 2 L → SUN 2 := fun i U =>
  ![negOne ^ v * plaquetteHolonomy U (latticeShift x ρ) μ ν, plaquetteHolonomy U x μ ρ, plaquetteHolonomy U (latticeShift x μ) ν ρ,
    plaquetteHolonomy U (latticeShift x ν) μ ρ, plaquetteHolonomy U x ν ρ, plaquetteHolonomy U x μ ν] i

omit [NeZero L] in
theorem continuous_cubeFaces (x : LatticeSite L) (μ ν ρ : Fin 4) (v : ℕ) (i : Fin 6) : Continuous (cubeFaces x μ ν ρ v i) := by
  fin_cases i
  · exact continuous_const.mul (continuous_hol _ _ _)
  all_goals exact continuous_hol _ _ _

/-- The characters of the six faces of a cube, the first twisted by `negOne ^ v`, integrate to `(−1)^{a v}/(a + 1)⁴` when the six
fluxes are equal to `a`, and to zero otherwise. It is `RH.CubeGlue.cube_flux` with the centre twist of `chiK_negOne_pow_mul`. -/
theorem cubeFaces_chiK (hL : 2 ≤ L) {μ ν ρ : Fin 4} (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) (v : ℕ)
    (k : Fin 6 → ℕ) :
    ∫ U, ∏ i, chiK (k i) (cubeFaces x μ ν ρ v i U) ∂latticeHaar 2 L
      = (-1) ^ (k 0 * v) * if (k 0 = k 1 ∧ k 0 = k 2 ∧ k 0 = k 3 ∧ k 0 = k 4) ∧ k 0 = k 5 then 1 / ((k 0 : ℝ) + 1) ^ 4 else 0 := by
  rw [← cube_flux hL hμν hμ hν x (k 0) (k 1) (k 2) (k 3) (k 4) (k 5), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [Fin.prod_univ_six, cubeFaces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, chiK_negOne_pow_mul]
  ring

/-- **Migdal's sphere sum from one cube.** For `L ≥ 2`, `μ ν ρ` distinct and `β > 0`, the integral of the six Wilson weights of a cube, the first twisted by
`negOne ^ tw`, divided by `Z_β^6`, is `∑_a (−1)^{a tw} (a + 1)² κ_a(β)^6`. It is `RH.CubeGlue.cube_flux` summed against the
character series `RH.YangMillsTheta.plaqWeight_series` of the six weights. -/
theorem cube_sphere_hasSum (hL : 2 ≤ L) {μ ν ρ : Fin 4} (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) {β : ℝ}
    (hβ : 0 < β) (tw : ZMod 2) :
    HasSum (fun a : ℕ => (-1) ^ (a * tw.val) * ((a : ℝ) + 1) ^ 2 * kappa β a ^ 6)
      ((∫ U, ∏ i, plaqWeight β (cubeFaces x μ ν ρ tw.val i U) ∂latticeHaar 2 L) / Zβ β ^ 6) := by
  have hS := plaqWeight_prod_integral (μ := latticeHaar 2 L) hβ (continuous_cubeFaces x μ ν ρ tw.val)
  simp only [cubeFaces_chiK hL hμν hμ hν x, Fintype.card_fin] at hS
  have hg : Function.Injective fun a : ℕ => fun _ : Fin 6 => a := fun a b h => congrFun h 0
  have hf : ∀ k : Fin 6 → ℕ, k ∉ Set.range (fun a : ℕ => fun _ : Fin 6 => a) →
      (∏ i, ((k i : ℝ) + 1) * kappa β (k i)) * ((-1) ^ (k 0 * tw.val) *
        if (k 0 = k 1 ∧ k 0 = k 2 ∧ k 0 = k 3 ∧ k 0 = k 4) ∧ k 0 = k 5 then 1 / ((k 0 : ℝ) + 1) ^ 4 else 0) = 0 := by
    intro k hk
    rw [if_neg, mul_zero, mul_zero]
    rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine hk ⟨k 0, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  refine ((hg.hasSum_iff hf).2 hS).congr_fun fun a => ?_
  simp only [Function.comp_apply, and_self, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ha : ((a : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- **The boundary of a 4D cube is Migdal's sphere.** For `β > 0` and `L ≥ 2`, the integral over all links of the Wilson weights
of the six faces of the cube at `x` in the directions `μ, ν, ρ`, the first multiplied by `negOne ^ tw`, is
`genusZ β 0 5 tw`: the closed surface of genus `0` with six plaquettes and `tw` units of 't Hooft flux. It joins
`RH.CubeGlue.cube_flux` (4D) with `RH.YangMillsTheta.genusZ_hasSum` (2D surfaces of genus `g`). -/
theorem cube_sphere (hL : 2 ≤ L) {μ ν ρ : Fin 4} (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) {β : ℝ} (hβ : 0 < β)
    (tw : ZMod 2) :
    ∫ U, plaqWeight β (negOne ^ tw.val * plaquetteHolonomy U (latticeShift x ρ) μ ν) *
        (plaqWeight β (plaquetteHolonomy U x μ ρ) * (plaqWeight β (plaquetteHolonomy U (latticeShift x μ) ν ρ) *
        (plaqWeight β (plaquetteHolonomy U (latticeShift x ν) μ ρ) * (plaqWeight β (plaquetteHolonomy U x ν ρ) *
        plaqWeight β (plaquetteHolonomy U x μ ν))))) ∂latticeHaar 2 L
      = genusZ β 0 5 tw := by
  have h1 := cube_sphere_hasSum hL hμν hμ hν x hβ tw
  have h2 := genusZ_hasSum hβ 0 5 tw
  have e : (fun a : ℕ => (-1) ^ (a * tw.val) * ((a : ℝ) + 1) ^ (2 - 2 * ((0 : ℕ) : ℤ)) * kappa β a ^ (5 + 1))
      = fun a : ℕ => (-1) ^ (a * tw.val) * ((a : ℝ) + 1) ^ 2 * kappa β a ^ 6 := by
    funext a
    norm_num
  rw [e] at h2
  have h3 := (div_left_inj' (pow_ne_zero 6 (Zβ_pos β).ne')).1 (h1.unique h2)
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [Fin.prod_univ_six, cubeFaces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end RH.FluxSpectrum
