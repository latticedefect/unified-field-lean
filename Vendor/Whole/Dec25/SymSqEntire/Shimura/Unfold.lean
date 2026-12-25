import Vendor.Whole.Dec25.SymSqEntire.Shimura.UnfoldCosets
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PointPair

/-!
# Shimura's integral, unfolded over `Γ₀(4)`

`unfolding : Unfolding` (piece 2a of `Vendor/Whole/Dec25/SymSqEntire/Shimura/Interface.lean`): given the theta multiplier,
for every odd Hecke wave and `Re u > 1`

  `∫_{F4} ψ(4z) θ̄(z) E(z, u) y^{1/2} dμ = ∫_0^∞ ∫_0^1 ψ(4z) θ̄(z) y^{u + 1/2} dx dy/y²`.

The right side is the integral over `ℍ` of `h` on the strip `0 < x < 1`; it converges absolutely (`integrable_strip`), so over
the fundamental domain of `Γ₁(4) ≅ Γ₀(4)/±1` (`isFundamentalDomain_F4`) it is `∫_{F4} ∑_g 1_{strip}(gz) h(gz) dμ`, and the sum
is `ψ(4z) θ̄(z) y^{1/2} E(z, u)` at almost every `z` (`tsum_cosets`).

**Used by name.** `RH.GravityLaw.ClassicalLimit.integral_H`, `integrable_H`
(`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/PointPair.lean`); Mathlib's `IsFundamentalDomain.integral_eq_tsum''`,
`lintegral_eq_tsum''`, `integral_tsum`. The pattern is `RH.BilliardBound.lintegral_tile_eisW`
(`Vendor/Whole/Dec22/HartnollAdelic/ShimuraIntegral.lean`), there for non-negative functions. **New**: the theorem.

The Hecke relations of the wave are not used: any continuous `SL₂(ℤ)`-invariant `ψ` with `ψ = O(e^{−2 Im w})` would do.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

open MeasureTheory Set UpperHalfPlane RH.BilliardBound RH.GravityLaw.ClassicalLimit

open scoped MatrixGroups ENNReal

theorem toC_crd (w : ℍ) : toC (crd w) = (w : ℂ) := by
  simp only [toC, crd]
  exact Complex.re_add_im (w : ℂ)

/-- An integral over a set of `ℍ` in the coordinates `(x, y)`. -/
theorem setIntegral_H {t : Set (ℝ × ℝ)} (ht : MeasurableSet t) (hsub : t ⊆ upP) (G : ℝ × ℝ → ℂ) :
    ∫ w : ℍ, t.indicator G (crd w) = ∫ p in t, (p.2 ^ 2)⁻¹ • G p := by
  rw [integral_H]
  have e : (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • t.indicator G p) = t.indicator fun p => (p.2 ^ 2)⁻¹ • G p := by
    funext p
    by_cases hp : p ∈ t
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp, smul_zero]
  rw [e, setIntegral_indicator ht, inter_eq_self_of_subset_right hsub]

theorem integrable_indicator_H {t : Set (ℝ × ℝ)} (ht : MeasurableSet t) {G : ℝ × ℝ → ℂ}
    (hG : IntegrableOn (fun p => (p.2 ^ 2)⁻¹ • G p) t) : Integrable fun w : ℍ => t.indicator G (crd w) := by
  rw [integrable_H]
  have e : (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • t.indicator G p) = t.indicator fun p => (p.2 ^ 2)⁻¹ • G p := by
    funext p
    by_cases hp : p ∈ t
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp, smul_zero]
  rw [e]
  exact ((integrable_indicator_iff ht).2 hG).integrableOn

theorem strip_ind (ψ : ℂ → ℂ) (u : ℂ) (w : ℍ) :
    stripH.indicator (hH ψ u) w = (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)).indicator (stripFun ψ u) (crd w) := by
  by_cases hw : w ∈ stripH
  · rw [indicator_of_mem hw, indicator_of_mem (show crd w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) from ⟨hw, w.im_pos⟩),
      stripFun, toC_crd]
    rfl
  · rw [indicator_of_notMem hw, indicator_of_notMem fun h => hw h.1]

theorem unfolded_eq (ψ : ℂ → ℂ) (u : ℂ) : unfoldedIntegral ψ u = ∫ w : ℍ, stripH.indicator (hH ψ u) w := by
  simp only [strip_ind]
  rw [setIntegral_H (measurableSet_Ioo.prod measurableSet_Ioi) fun p hp => hp.2, unfoldedIntegral]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [stripFun, Complex.real_smul, Complex.ofReal_inv]
  rw [div_eq_mul_inv, mul_comm]

theorem folded_eq (ψ F : ℂ → ℂ) : foldedIntegral ψ F = ∫ z in F4H, pre ψ z * F z := by
  have hsub : toC ⁻¹' F4 ⊆ upP := fun p hp => by have := hp.1; rwa [toC_im] at this
  have hm : MeasurableSet (toC ⁻¹' F4) := by
    refine continuous_toC.measurable ?_
    have : F4 = UpperHalfPlane.coe '' F4H := by
      ext z
      exact ⟨fun hz => ⟨⟨z, hz.1⟩, hz, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩
    rw [this]
    exact measurableEmbedding_coe.measurableSet_image.2 isClosed_F4H.measurableSet
  have h := setIntegral_H hm hsub fun p => ψ (4 * toC p) * (starRingEnd ℂ) (theta (toC p)) * ((√p.2 : ℝ) : ℂ) * F (toC p)
  rw [← integral_indicator isClosed_F4H.measurableSet, foldedIntegral]
  refine Eq.trans ?_ (h.symm.trans (integral_congr_ae (ae_of_all _ fun w => ?_)))
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [shimuraIntegrand, Complex.real_smul]
    push_cast
    ring
  · by_cases hw : w ∈ F4H
    · have hw' : crd w ∈ toC ⁻¹' F4 := by show toC (crd w) ∈ F4; rw [toC_crd]; exact hw
      simp only [indicator_of_mem hw, indicator_of_mem hw', toC_crd]
      rfl
    · have hw' : crd w ∉ toC ⁻¹' F4 := fun h => hw (by have h' : toC (crd w) ∈ F4 := h; rwa [toC_crd] at h')
      simp only [indicator_of_notMem hw, indicator_of_notMem hw']

/-- **Piece 2a**: Shimura's integral unfolds over `Γ₀(4)`. -/
theorem _root_.RH.GravityLaw.SymSqEntireProof.Shimura.unfolding : Unfolding := by
  intro hT ψ s lam h u hu
  set f : ℍ → ℂ := stripH.indicator (hH ψ u) with hf
  have hfi : Integrable f := by
    have := integrable_indicator_H (measurableSet_Ioo.prod measurableSet_Ioi) (integrable_strip h hu)
    exact this.congr (ae_of_all _ fun w => (strip_ind ψ u w).symm)
  have hD := isFundamentalDomain_F4
  have hmeas : ∀ g : G4, AEStronglyMeasurable (fun z : ℍ => f (g • z)) (volume.restrict F4H) := fun g =>
    (hfi.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul g volume)).restrict
  have hfin : ∑' g : G4, ∫⁻ z in F4H, ‖f (g • z)‖ₑ ≠ ⊤ := by
    rw [← hD.lintegral_eq_tsum'' fun z => ‖f z‖ₑ]
    exact hfi.hasFiniteIntegral.ne
  rw [folded_eq, unfolded_eq, hD.integral_eq_tsum'' f hfi, ← integral_tsum hmeas hfin]
  have hsum : ∀ᵐ z ∂(volume.restrict F4H), Summable fun g : G4 => f (g • z) := by
    rw [← lintegral_tsum fun g => (hmeas g).enorm] at hfin
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun g => (hmeas g).enorm) hfin] with z hz
    exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 hz.ne)
  refine integral_congr_ae ?_
  filter_upwards [hsum, ae_restrict_of_ae ae_generic4] with z hz hg
  exact (tsum_cosets hT h.inv hg u hz).symm

end RH.GravityLaw.SymSqEntireProof.Shimura.Unfold

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.unfolding
