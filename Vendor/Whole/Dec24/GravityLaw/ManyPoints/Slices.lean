import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Product
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Waves

/-!
# One point at a time: slices of the state space of `N` points

* `lintegral_slice_le`, `integral_slice_eq`: an inequality, or an equality, of integrals over the point `i`, for every
  position of the other points in the open table, integrates to the one over all the points (Fubini).
* `mass_tile`, `norm_tile`: for a `C¹` function that vanishes on the walls, `4π² ∫ (y|ψ|)² dμ ≤ ∫ (y|ψ_x|)² dμ` and
  `4π² ∫ |ψ|² dμ ≤ ∫ (y|ψ_x|)² dμ` on the tile with the hyperbolic area.
* `green_tile`: Green's identity on the tile with the hyperbolic area, `∫ ψ̄ (−y²Δψ) dμ = ∫ y²(|ψ_x|² + |ψ_y|²) dμ`.
* `dist_sq_le`: `d(z, w)² ≤ 2 (Im z)² + 2 (Im w)²` for `z`, `w` in the table, `d` the hyperbolic distance.

On the proof path: the energy form of `N` points of space, and the bound of the lattice coupling by it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped ENNReal ComplexConjugate Real

variable {N : ℕ}

/-! ## 1. Fubini for one point -/

/-- An inequality of integrals over the point `i`, for all positions of the other points in the tile, integrates. -/
theorem lintegral_slice_le {f g : (Fin N → ℍ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (i : Fin N)
    (h : ∀ z : Fin N → ℍ, (∀ k, k ≠ i → z k ∈ tile) →
      ∫⁻ w, f (Function.update z i w) ∂muT ≤ ∫⁻ w, g (Function.update z i w) ∂muT) :
    ∫⁻ z, f z ∂muN N ≤ ∫⁻ z, g z ∂muN N := by
  classical
  let A : Set (Fin N → ℍ) := {z | ∀ k, z k ∈ tile}
  have hA : MeasurableSet A := by
    have : A = ⋂ k, (fun z : Fin N → ℍ => z k) ⁻¹' tile := by ext z; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun k => measurable_pi_apply k measurableSet_tile
  have hAe : ∀ f : (Fin N → ℍ) → ℝ≥0∞, ∫⁻ z, f z ∂muN N = ∫⁻ z, A.indicator f z ∂muN N := fun f => by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_tile N] with z hz
    rw [indicator_of_mem (show z ∈ A from hz)]
  rw [hAe f, hAe g]
  refine lintegral_le_of_lmarginal_le {i} (hf.indicator hA) (hg.indicator hA) fun z => ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  by_cases hz : ∀ k, k ≠ i → z k ∈ tile
  · have e : ∀ f : (Fin N → ℍ) → ℝ≥0∞, ∫⁻ w, A.indicator f (Function.update z i w) ∂muT =
        ∫⁻ w, f (Function.update z i w) ∂muT := fun f => by
      refine setLIntegral_congr_fun measurableSet_tile fun w hw => ?_
      have : Function.update z i w ∈ A := fun k => by
        by_cases hk : k = i
        · subst hk; rwa [Function.update_self]
        · rw [Function.update_of_ne hk]; exact hz k hk
      exact indicator_of_mem this _
    simp only [e]
    exact h z hz
  · push Not at hz
    obtain ⟨k, hk, hzk⟩ := hz
    have e : ∀ w, A.indicator f (Function.update z i w) = 0 := fun w =>
      indicator_of_notMem (fun h => hzk (by have := h k; rwa [Function.update_of_ne hk] at this)) _
    simp only [e, lintegral_zero]
    exact zero_le

/-- An equality of integrals over the point `i`, for all positions of the other points in the tile at which both are
integrable, integrates. -/
theorem integral_slice_eq {F G : (Fin N → ℍ) → ℂ} (hF : Integrable F (muN N)) (hG : Integrable G (muN N)) (i : Fin N)
    (h : ∀ z : Fin N → ℍ, (∀ k, k ≠ i → z k ∈ tile) → Integrable (fun w => F (Function.update z i w)) muT →
      Integrable (fun w => G (Function.update z i w)) muT →
      ∫ w, F (Function.update z i w) ∂muT = ∫ w, G (Function.update z i w) ∂muT) :
    ∫ z, F z ∂muN N = ∫ z, G z ∂muN N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℍ) i
  have hmp : MeasurePreserving e (muN (n + 1)) (muT.prod (muN n)) := measurePreserving_piFinSuccAbove (fun _ => muT) i
  have hsymm : MeasurePreserving e.symm (muT.prod (muN n)) (muN (n + 1)) := hmp.symm e
  have key : ∀ F : (Fin (n + 1) → ℍ) → ℂ, Integrable F (muN (n + 1)) →
      Integrable (fun p : ℍ × (Fin n → ℍ) => F (e.symm p)) (muT.prod (muN n)) ∧
      ∫ z, F z ∂muN (n + 1) = ∫ r, ∫ w, F (e.symm (w, r)) ∂muT ∂muN n := fun F hF => by
    have h1 : Integrable (fun p : ℍ × (Fin n → ℍ) => F (e.symm p)) (muT.prod (muN n)) :=
      (hsymm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
    refine ⟨h1, ?_⟩
    rw [← hsymm.integral_comp e.symm.measurableEmbedding F]
    exact integral_prod_symm _ h1
  obtain ⟨iF, eF⟩ := key F hF
  obtain ⟨iG, eG⟩ := key G hG
  rw [eF, eG]
  refine integral_congr_ae ?_
  filter_upwards [iF.prod_left_ae, iG.prod_left_ae, ae_mem_tile n] with r h1 h2 h3
  let z₀ : Fin (n + 1) → ℍ := Fin.insertNth i UpperHalfPlane.I r
  have hu : ∀ w, e.symm (w, r) = Function.update z₀ i w := fun w => by
    show (Fin.insertNth i w r : Fin (n + 1) → ℍ) = Function.update z₀ i w
    exact (Fin.update_insertNth (α := fun _ => ℍ) i UpperHalfPlane.I w r).symm
  simp only [hu] at h1 h2 ⊢
  refine h z₀ (fun k hk => ?_) h1 h2
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
  show (Fin.insertNth i UpperHalfPlane.I r : Fin (n + 1) → ℍ) (i.succAbove k') ∈ tile
  rw [Fin.insertNth_apply_succAbove]
  exact h3 k'

/-! ## 2. One point on the tile -/

section one

variable {ψ : ℂ → ℂ}

theorem coe_xy (z : ℍ) : ((z.re : ℂ) + (z.im : ℂ) * Complex.I : ℂ) = z := coe_eq z

/-- `4π² ∫ (y|ψ|)² dμ ≤ ∫ (y|ψ_x|)² dμ` on the tile. -/
theorem mass_tile (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) :
    ENNReal.ofReal (4 * π ^ 2) * ∫⁻ z : ℍ, (ENNReal.ofReal z.im * ‖ψ z‖ₑ) ^ 2 ∂muT ≤
      ∫⁻ z : ℍ, (ENNReal.ofReal z.im * ‖px ψ (z.re, z.im)‖ₑ) ^ 2 ∂muT := by
  have h1 := mass_bound h hw
  rw [lintegral_tile_grad (continuousOn_px h)] at h1
  refine le_trans (le_of_eq ?_) h1
  have h2 := lintegral_tile_grad (D := fun p : ℝ × ℝ => ψ (p.1 + p.2 * Complex.I)) (continuousOn_pt h.continuousOn)
  simp only [coe_xy] at h2
  rw [← h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]

/-- `4π² ∫ |ψ|² dμ ≤ ∫ (y|ψ_x|)² dμ` on the tile. -/
theorem norm_tile (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) :
    ENNReal.ofReal (4 * π ^ 2) * ∫⁻ z : ℍ, ‖ψ z‖ₑ ^ 2 ∂muT ≤
      ∫⁻ z : ℍ, (ENNReal.ofReal z.im * ‖px ψ (z.re, z.im)‖ₑ) ^ 2 ∂muT := by
  have h1 := energy_bound h hw
  rw [lintegral_tile_grad (continuousOn_px h)] at h1
  refine le_trans (le_of_eq ?_) h1
  have hc : Continuous fun z : ℍ => ψ z :=
    h.continuousOn.comp_continuous continuous_coe fun z => z.im_pos
  have h2 := lintegral_tile (G := fun z : ℂ => ‖ψ z‖ₑ ^ 2) (hc.measurable.enorm.pow_const 2)
  rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_inv_mul]

/-- The energy density for the hyperbolic area: `y²(|ψ_x|² + |ψ_y|²)`. -/
def eden (ψ : ℂ → ℂ) (z : ℍ) : ℝ := z.im ^ 2 * (‖px ψ (z.re, z.im)‖ ^ 2 + ‖py ψ (z.re, z.im)‖ ^ 2)

/-- Integrability over the tile in the coordinates of the table. -/
theorem integrable_tile_iff {G : ℝ × ℝ → ℂ} (hG : ContinuousOn G {p | 0 < p.2}) :
    Integrable (fun z : ℍ => G (z.re, z.im)) muT ↔
      IntegrableOn (fun p : ℝ × ℝ => G p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) table := by
  have hm : AEStronglyMeasurable G (volume.restrict table) :=
    (hG.mono table_subset_upper).aestronglyMeasurable measurableSet_table
  have h1 := WeylLaw.mp_xy.integrable_comp (g := G) (hm.mono_ac WeylLaw.hypA_ac)
  refine Iff.trans h1 ?_
  rw [WeylLaw.hypA, integrable_withDensity_iff_integrable_smul' WeylLaw.measurable_dens
    (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun p => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_comm]

/-- **Green's identity on the tile for the hyperbolic area**: `∫ ψ̄ (−y²Δψ) dμ = ∫ y²(|ψ_x|² + |ψ_y|²) dμ` for a `C²`
function that vanishes on the walls, when both sides are integrable. -/
theorem green_tile (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ)
    (hE : Integrable (fun z : ℍ => ((eden ψ z : ℝ) : ℂ)) muT)
    (hL : Integrable (fun z : ℍ => conj (ψ z) * RH.Paths.Scattering.hypLap ψ z) muT) :
    ∫ z : ℍ, conj (ψ z) * RH.Paths.Scattering.hypLap ψ z ∂muT = ∫ z : ℍ, ((eden ψ z : ℝ) : ℂ) ∂muT := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have cx := continuousOn_px h1
  have cy := continuousOn_py h1
  -- the two integrands in the coordinates of the table
  let gE : ℝ × ℝ → ℂ := fun p => ((p.2 ^ 2 * energy ψ p : ℝ) : ℂ)
  let gL : ℝ × ℝ → ℂ := fun p =>
    conj (ψ (p.1 + p.2 * Complex.I)) * (-((p.2 : ℂ) ^ 2) * (pxx ψ p + pyy ψ p))
  have cE : ContinuousOn gE {p | 0 < p.2} := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 ^ 2).continuousOn.mul ((cx.norm.pow 2).add (cy.norm.pow 2))
  have cL : ContinuousOn gL {p | 0 < p.2} := by
    refine (continuousOn_conj h).mul (ContinuousOn.mul ?_ ((continuousOn_pxx h).add (continuousOn_pyy h)))
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => -((p.2 : ℂ) ^ 2)).continuousOn
  have eE : (fun z : ℍ => ((eden ψ z : ℝ) : ℂ)) = fun z : ℍ => gE (z.re, z.im) := rfl
  have eL : (fun z : ℍ => conj (ψ z) * RH.Paths.Scattering.hypLap ψ z) = fun z : ℍ => gL (z.re, z.im) := by
    funext z
    have := hypLap_eq ψ (z.re, z.im)
    simp only [coe_xy] at this
    simp only [gL, coe_xy, this]
  rw [eE] at hE ⊢
  rw [eL] at hL ⊢
  rw [integrable_tile_iff cE] at hE
  rw [integrable_tile_iff cL] at hL
  have mE : AEStronglyMeasurable gE (volume.restrict table) :=
    (cE.mono table_subset_upper).aestronglyMeasurable measurableSet_table
  have mL : AEStronglyMeasurable gL (volume.restrict table) :=
    (cL.mono table_subset_upper).aestronglyMeasurable measurableSet_table
  have kE : ∀ p ∈ table, gE p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = ((energy ψ p : ℝ) : ℂ) := fun p hp => by
    have hy : p.2 ≠ 0 := (table_subset_upper hp).ne'
    simp only [gE]
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have kL : ∀ p ∈ table, gL p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) =
      -(conj (ψ (p.1 + p.2 * Complex.I)) * (pxx ψ p + pyy ψ p)) := fun p hp => by
    have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (table_subset_upper hp).ne'
    simp only [gL]
    push_cast
    field_simp
  have iE : IntegrableOn (energy ψ) table := by
    have h2 := ((integrableOn_congr_fun kE measurableSet_table).1 hE).re
    simpa [IntegrableOn] using h2
  have iL : IntegrableOn (fun p : ℝ × ℝ => conj (ψ (p.1 + p.2 * Complex.I)) * (pxx ψ p + pyy ψ p)) table := by
    have h2 := ((integrableOn_congr_fun kL measurableSet_table).1 hL).neg
    refine h2.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.neg_apply, neg_neg]
  have hg := green h hw (integrableOn_mass h1 hw iE) iE iL
  have e1 := WeylLaw.integral_tile (mE.mono_ac WeylLaw.hypA_ac)
  have e2 := WeylLaw.integral_tile (mL.mono_ac WeylLaw.hypA_ac)
  refine e2.trans (Eq.trans ?_ e1.symm)
  rw [setIntegral_congr_fun measurableSet_table kE, setIntegral_congr_fun measurableSet_table kL, integral_neg, hg,
    neg_neg, integral_complex_ofReal]
  rfl

end one

/-! ## 3. The hyperbolic distance on the table -/

theorem sq_le_two_cosh_sub_one (x : ℝ) : x ^ 2 ≤ 2 * (Real.cosh x - 1) := by
  have key : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ 2 * (Real.cosh y - 1) := fun y hy => by
    have h1 : Real.cosh y = 1 + 2 * Real.sinh (y / 2) ^ 2 := by
      have h2 := Real.cosh_two_mul (y / 2)
      rw [show 2 * (y / 2) = y by ring] at h2
      have h3 := Real.cosh_sq (y / 2)
      linarith
    have h4 : y / 2 ≤ Real.sinh (y / 2) := Real.self_le_sinh_iff.2 (by positivity)
    rw [h1]
    nlinarith
  have := key |x| (abs_nonneg x)
  rwa [sq_abs, Real.cosh_abs] at this

/-- On the tile the distance to `i` is at most the height. -/
theorem dist_I_sq_le {z : ℍ} (hz : z ∈ tile) : dist z UpperHalfPlane.I ^ 2 ≤ z.im ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hy := z.im_pos
  rw [Complex.normSq_apply] at h3
  have h3 : 1 < z.re * z.re + z.im * z.im := h3
  have hh : 17 / 20 < z.im := by nlinarith
  refine (sq_le_two_cosh_sub_one _).trans ?_
  have e : 2 * (Real.cosh (dist z UpperHalfPlane.I) - 1) = (z.re ^ 2 + (z.im - 1) ^ 2) / z.im := by
    rw [cosh_dist', I_re, I_im]
    field_simp
    ring
  rw [e, div_le_iff₀ hy]
  have h4 : z.re ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [mul_pos hy hy, sq_nonneg (z.im - 1), mul_nonneg (sub_nonneg.2 hh.le) (sq_nonneg (z.im - 1)),
    mul_nonneg (sub_nonneg.2 hh.le) (sq_nonneg z.im)]

/-- **`d(z, w)² ≤ 2 (Im z)² + 2 (Im w)²` on the table.** -/
theorem dist_sq_le {z w : ℍ} (hz : z ∈ tile) (hw : w ∈ tile) : dist z w ^ 2 ≤ 2 * z.im ^ 2 + 2 * w.im ^ 2 := by
  have h1 := dist_I_sq_le hz
  have h2 := dist_I_sq_le hw
  have h3 := dist_triangle_right z w UpperHalfPlane.I
  have h4 : dist z w ^ 2 ≤ (dist z UpperHalfPlane.I + dist w UpperHalfPlane.I) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h3 2
  nlinarith [sq_nonneg (dist z UpperHalfPlane.I - dist w UpperHalfPlane.I)]

end RH.GravityLaw.ManyPoints
