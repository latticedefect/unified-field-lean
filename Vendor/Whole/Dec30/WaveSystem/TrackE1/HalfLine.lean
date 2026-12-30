import Vendor.Whole.Dec30.WaveSystem.TrackE1.Range

/-!
# Layer 2c, Track E1, module 7: the continuous subspace is `L²(ℝ₊)`

**Tree hits used by name.**
* `RH.Paths.Scattering.norm_phi_critical_vendored` (`|φ(½ + it)| = 1`, `Vendor/Nov01/Scattering.lean`).
* Module 4: `uL`, `uL_eq`, `norm_uL`, `continuous_uL`, `ae_ne_zero`, `eisTransform`, `eisTransform_pseis_ae`, `Qv_mem_Hc`,
  `kap`. Module 6: `Sym`, `mem_Sym`, `phi_mul_line`, `uL_neg_eq`, `ae_comp_neg`, `range_le_Sym`, **`range_eisTransform`**.
* Mathlib: `LpToLpRestrictCLM`, `LpToLpRestrictCLM_coeFn`, `integral_add_compl`, `integral_comp_neg_Ioi`,
  `memLp_indicator_iff_restrict`, `MeasurePreserving.restrict_preimage`, `LinearIsometryEquiv.ofSurjective`.

**Here.**
* `L2p = L²((0, ∞), dt)`; `norm_sq_Lp`: `‖g‖² = ∫ ‖g‖²` in any `L²(μ)`.
* **`integral_norm_sq_Sym`**: for `F ∈ Sym`, `∫_ℝ ‖F‖² = 2 ∫_{t>0} ‖F‖²` (`|F(−t)| = |F(t)|`, since `|φ| = 1`).
* **`resSym : Sym →ₗᵢ[ℂ] L2p`**, `F ↦ √2 · F|_{(0,∞)}`, and `extL`, the inverse: `G ↦ (G(t) for t > 0, φ(½ − it) G(−t) for
  t < 0)/√2` (**`extL_mem_Sym`**, **`resSym_ext`**); **`symEquiv : Sym ≃ₗᵢ[ℂ] L2p`**.
* **`eisHalf : Hc ≃ₗᵢ[ℂ] L2p`**: the Eisenstein transform as a unitary of the continuous subspace onto `L²((0, ∞), dt)`, with
  **`eisHalf_pseis_ae`**: `eisHalf (Ψ_P − (3ĥ(1)/π)·1)(t) = (4π)^{−½} eisT P(t)` for a.e. `t > 0`, and **`norm_sq_Qv_half`**:
  `‖Ψ_P − (3ĥ(1)/π)·1‖² = (1/4π) ∫_{t>0} ‖eisT P(t)‖² dt`.

Normalisation: `eisT P = 2 ⟪E(·, ½ + it), Ψ_P⟫_{tile}` (`eisCoeff_eq`), so `eisHalf f(t) = π^{−½} ⟪E(·, ½ + it), f⟫` and
`‖f‖² = (1/π) ∫₀^∞ |⟪E(·, ½ + it), f⟫|² dt` on `Hc`: the Eisenstein transform `f ↦ ⟪E_t, f⟫` is unitary from the continuous
subspace onto `L²(ℝ₊, dt/π)`, the target named in the plan.

**What it teaches.** Each spectral parameter `t > 0`, eigenvalue `¼ + t²`, carries exactly one dimension of continuous
spectrum: the values at `−t` are fixed by those at `t` through the phase `φ(½ + it)`, and nothing else is constrained. So
the even continuous spectrum of the space of lattices is simple and fills `(¼, ∞)`; the scattering phase is where `ζ` sits.

**What is not here.** The Laplacian as multiplication by `¼ + t²` under `eisHalf` (Track E2, from D2's `hhat_lap`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE1

open Complex MeasureTheory Set Filter
open RH.BilliardBound (H)
open RH.WaveSystem (Profile hhat eisT)
open RH.WaveSystem.TrackD1 (pseisH oneH)
open RH.Paths.Scattering (phi)
open scoped ComplexConjugate Topology Real

/-- `L²((0, ∞), dt)`. -/
abbrev L2p : Type := Lp ℂ 2 ((volume : Measure ℝ).restrict (Ioi 0))

/-- `‖g‖² = ∫ ‖g‖²` in `L²(μ)`. -/
theorem norm_sq_Lp {μ : Measure ℝ} (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  have h : ∫ t, inner ℂ (g t) (g t) ∂μ = ((∫ t, ‖g t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards with t
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h]
  exact Complex.ofReal_re _

/-! ## 1. A symmetric function is twice its half -/

theorem norm_neg_Sym {F : L2} (hF : F ∈ Sym) : ∀ᵐ t ∂(volume : Measure ℝ), ‖F (-t)‖ = ‖F t‖ := by
  filter_upwards [mem_Sym.1 hF] with t ht
  rw [ht, norm_mul, RH.Paths.Scattering.norm_phi_critical_vendored, one_mul]

/-- **For `F ∈ Sym`, `∫_ℝ ‖F‖² = 2 ∫_{t>0} ‖F‖²`.** -/
theorem integral_norm_sq_Sym {F : L2} (hF : F ∈ Sym) :
    ∫ t, ‖F t‖ ^ 2 = 2 * ∫ t in Ioi 0, ‖F t‖ ^ 2 := by
  have hg : Integrable fun t => ‖F t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  rw [← integral_add_compl measurableSet_Ioi hg, compl_Ioi]
  have h1 : ∫ t in Iic (0 : ℝ), ‖F t‖ ^ 2 = ∫ t in Ioi 0, ‖F (-t)‖ ^ 2 := by
    have := integral_comp_neg_Ioi (0 : ℝ) (fun t => ‖F t‖ ^ 2)
    simp only [neg_zero] at this
    exact this.symm
  have h2 : ∫ t in Ioi (0 : ℝ), ‖F (-t)‖ ^ 2 = ∫ t in Ioi 0, ‖F t‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [norm_neg_Sym hF] with t ht _
    rw [ht]
  rw [h1, h2]
  ring

/-! ## 2. Restriction to `t > 0` -/

/-- Restriction to `(0, ∞)`. -/
def resL : L2 →L[ℂ] L2p := LpToLpRestrictCLM ℝ ℂ ℂ (volume : Measure ℝ) 2 (Ioi 0)

theorem resL_ae (F : L2) : (resL F : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] F :=
  LpToLpRestrictCLM_coeFn ℂ (Ioi 0) F

/-- `√2`. -/
def rt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- `1/√2`. -/
def irt2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem rt2_mul_irt2 : rt2 * irt2 = 1 := by
  rw [rt2, irt2, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]

theorem norm_rt2_sq : ‖rt2‖ ^ 2 = 2 := by
  rw [rt2, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]

theorem norm_resSym (F : Sym) : ‖rt2 • resL (F : L2)‖ = ‖F‖ := by
  have h : ‖rt2 • resL (F : L2)‖ ^ 2 = ‖(F : L2)‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_rt2_sq, norm_sq_Lp, norm_sq_Lp, integral_norm_sq_Sym F.2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [resL_ae (F : L2)] with t ht
    rw [ht]
  rw [← Real.sqrt_sq (norm_nonneg (rt2 • resL (F : L2))), h, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- **Restriction to `t > 0`, times `√2`, is an isometry of `Sym` into `L²(ℝ₊)`.** -/
def resSym : Sym →ₗᵢ[ℂ] L2p where
  toFun F := rt2 • resL (F : L2)
  map_add' F G := by rw [Submodule.coe_add, map_add, smul_add]
  map_smul' c F := by rw [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_comm]
  norm_map' := norm_resSym

/-! ## 3. The inverse: extension by the functional equation -/

/-- `G ↦ (G(t) for t > 0, φ(½ − it) G(−t) for t < 0)/√2`. -/
def extFun (G : L2p) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t => irt2 * G t) + (Iio (0 : ℝ)).indicator (fun t => irt2 * (uL t * G (-t)))

theorem preimage_neg_Ioi : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by
  ext t
  simp

theorem mp_neg_half : MeasurePreserving (Neg.neg : ℝ → ℝ) ((volume : Measure ℝ).restrict (Iio 0))
    ((volume : Measure ℝ).restrict (Ioi 0)) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
  rwa [preimage_neg_Ioi] at h

theorem memLp_extFun (G : L2p) : MemLp (extFun G) 2 volume := by
  refine MemLp.add ?_ ?_
  · exact (memLp_indicator_iff_restrict measurableSet_Ioi).2 ((Lp.memLp G).const_mul irt2)
  · refine (memLp_indicator_iff_restrict measurableSet_Iio).2 (MemLp.const_mul ?_ irt2)
    have hG := (Lp.memLp G).comp_measurePreserving mp_neg_half
    refine hG.of_le (continuous_uL.aestronglyMeasurable.mul hG.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [norm_mul, norm_uL, one_mul]
    rfl

/-- The extension as an element of `L²(ℝ)`. -/
def extL (G : L2p) : L2 := (memLp_extFun G).toLp (extFun G)

theorem extL_ae (G : L2p) : (extL G : ℝ → ℂ) =ᵐ[volume] extFun G := (memLp_extFun G).coeFn_toLp

theorem extFun_neg (G : L2p) {t : ℝ} (ht : t ≠ 0) : extFun G (-t) = phi (1 / 2 + t * I) * extFun G t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · simp only [extFun, Pi.add_apply]
    rw [indicator_of_mem (show -t ∈ Ioi (0 : ℝ) from neg_pos.2 hneg),
      indicator_of_notMem (show -t ∉ Iio (0 : ℝ) from fun h => absurd (neg_pos.2 hneg) (not_lt.2 h.le)),
      indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from fun h => absurd hneg (not_lt.2 (le_of_lt h))),
      indicator_of_mem (show t ∈ Iio (0 : ℝ) from hneg), uL_eq ht]
    linear_combination (-(irt2 * G (-t))) * phi_mul_line t
  · simp only [extFun, Pi.add_apply]
    rw [indicator_of_notMem (show -t ∉ Ioi (0 : ℝ) from fun h => absurd (neg_neg_of_pos hpos) (not_lt.2 (le_of_lt h))),
      indicator_of_mem (show -t ∈ Iio (0 : ℝ) from neg_neg_of_pos hpos),
      indicator_of_mem (show t ∈ Ioi (0 : ℝ) from hpos),
      indicator_of_notMem (show t ∉ Iio (0 : ℝ) from fun h => absurd hpos (not_lt.2 (le_of_lt h))),
      neg_neg, uL_neg_eq ht]
    ring

/-- **The extension obeys the functional equation.** -/
theorem extL_mem_Sym (G : L2p) : extL G ∈ Sym := by
  rw [mem_Sym]
  filter_upwards [extL_ae G, ae_comp_neg (extL_ae G), ae_ne_zero] with t h1 h2 h3
  rw [h2, h1, extFun_neg G h3]

/-- **Restriction undoes extension.** -/
theorem resSym_ext (G : L2p) : resSym ⟨extL G, extL_mem_Sym G⟩ = G := by
  change rt2 • resL (extL G) = G
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul rt2 (resL (extL G)), resL_ae (extL G),
    ae_restrict_of_ae (extL_ae G), ae_restrict_mem measurableSet_Ioi] with t h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, h3]
  simp only [extFun, Pi.add_apply]
  rw [indicator_of_mem h4, indicator_of_notMem (show t ∉ Iio (0 : ℝ) from fun h => lt_asymm (Set.mem_Ioi.1 h4) h),
    add_zero, smul_eq_mul, ← mul_assoc, rt2_mul_irt2, one_mul]

theorem resSym_surjective : Function.Surjective resSym := fun G => ⟨⟨extL G, extL_mem_Sym G⟩, resSym_ext G⟩

/-- **`Sym ≅ L²(ℝ₊)`**: restriction to `t > 0`, times `√2`, is a unitary of the symmetric subspace onto `L²((0, ∞), dt)`. -/
def symEquiv : Sym ≃ₗᵢ[ℂ] L2p := LinearIsometryEquiv.ofSurjective resSym resSym_surjective

/-! ## 4. The Eisenstein transform onto `L²(ℝ₊)` -/

/-- The Eisenstein transform as a map into `Sym`. -/
def eisSym : Hc →ₗᵢ[ℂ] Sym where
  toLinearMap := eisTransform.toLinearMap.codRestrict Sym fun x => range_le_Sym (LinearMap.mem_range_self _ x)
  norm_map' x := eisTransform.norm_map x

theorem eisSym_surjective : Function.Surjective eisSym := by
  rintro ⟨F, hF⟩
  rw [← range_eisTransform] at hF
  obtain ⟨x, hx⟩ := hF
  exact ⟨x, Subtype.ext hx⟩

/-- **The Eisenstein transform is a unitary of the continuous subspace onto `L²((0, ∞), dt)`.** -/
def eisHalf : Hc ≃ₗᵢ[ℂ] L2p := (LinearIsometryEquiv.ofSurjective eisSym eisSym_surjective).trans symEquiv

theorem eisHalf_apply (x : Hc) : eisHalf x = rt2 • resL (eisTransform x) := rfl

theorem rt2_mul_kap : rt2 * kap = ((Real.sqrt (4 * π))⁻¹ : ℝ) := by
  rw [rt2, kap, ← Complex.ofReal_mul]
  congr 1
  have h8 : Real.sqrt (8 * π) = Real.sqrt 2 * Real.sqrt (4 * π) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [h8, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

/-- **On the pseudo-Eisenstein series**: `eisHalf (Ψ_P − (3ĥ(1)/π)·1)(t) = (4π)^{−½} eisT P(t)` for a.e. `t > 0`. -/
theorem eisHalf_pseis_ae (P : Profile) :
    (eisHalf ⟨pseisH P - cconst P • oneH, Qv_mem_Hc P⟩ : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun t => ((Real.sqrt (4 * π))⁻¹ : ℂ) * eisT P t := by
  rw [eisHalf_apply, eisTransform_pseis]
  filter_upwards [Lp.coeFn_smul rt2 (resL (kap • eisTL2 P)), resL_ae (kap • eisTL2 P),
    ae_restrict_of_ae (Lp.coeFn_smul kap (eisTL2 P)), ae_restrict_of_ae (eisTL2_ae P)] with t h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, ← mul_assoc, rt2_mul_kap]
  push_cast
  rfl

/-- **Plancherel on the half line**: `‖Ψ_P − (3ĥ(1)/π)·1‖² = (1/4π) ∫_{t>0} ‖eisT P(t)‖² dt`. -/
theorem norm_sq_Qv_half (P : Profile) :
    ‖Qv P‖ ^ 2 = 1 / (4 * π) * ∫ t in Ioi 0, ‖eisT P t‖ ^ 2 := by
  have h1 : ‖Qv P‖ = ‖eisHalf ⟨pseisH P - cconst P • oneH, Qv_mem_Hc P⟩‖ := by
    rw [LinearIsometryEquiv.norm_map]
    rfl
  rw [h1, norm_sq_Lp]
  have h2 : ∫ t in Ioi 0, ‖(eisHalf ⟨pseisH P - cconst P • oneH, Qv_mem_Hc P⟩ : ℝ → ℂ) t‖ ^ 2 =
      ∫ t in Ioi 0, (1 / (4 * π)) * ‖eisT P t‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [eisHalf_pseis_ae P] with t ht
    rw [ht, norm_mul, mul_pow]
    congr 1
    rw [show ((Real.sqrt (4 * π))⁻¹ : ℂ) = (((Real.sqrt (4 * π))⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity), one_div]
  rw [h2, integral_const_mul]

end RH.WaveSystem.TrackE1
