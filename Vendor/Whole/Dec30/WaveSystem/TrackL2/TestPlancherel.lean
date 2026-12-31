import Vendor.Whole.Dec30.WaveSystem.TrackL2.Identify
import Vendor.Whole.Dec30.WaveSystem.TrackE1.HalfLine
import Vendor.Whole.Dec30.WaveSystem.TrackL1.TestSpace

/-!
# Track L2 (L6b), module 4: Plancherel for the test functions of L6a, and orthonormality of their transforms

The found table for Track L2 is in `TrackL2/Packet.lean`. Used here by name: module 3's **`eisTransform_ae_pairF`**,
`cTwoPi`, `conj_cTwoPi`; module 2's `pairF`, `pairF_eq`, `Bdd`, `continuous_eL_left`, `tile_box`, `continuousOn_ofComplex_pt`,
`ofComplex_re_im`; Track E1's `eisTransform`, `Hc`, **`norm_sq_Lp`** (`TrackE1/HalfLine.lean`); Track L1's `tvec`,
**`coeFn_tvec`**, `modeSet`, `modeSet_lo`; WeylLaw's `cut`, `md`, `loBoxes`, `side`, `xy`, `continuous_xy`, `continuous_md`;
Track L1's `stronglyMeasurable_cut`, **`norm_cut_md_le`**, **`tsupport_cut_height`**; Mathlib `orthonormal_iff_ite`,
`L2.inner_def`, `LinearIsometry.inner_map_map`.

## Normalisation (for the assembly)

* `F(t) = testF M A v t = ∫_tile conj E(z, ½ + it) f(z) dμ(z)`, `f = cut M (md M) A v` read at `(x, y) = (Re z, Im z)`, i.e.
  `F(t) = ⟪E(·, ½ + it), f⟫_{L²(tile)}` with the inner product conjugate-linear in the first slot. For a pseudo-Eisenstein series
  this pairing is the tree's `eisCoeff P t = ½ eisT P t`.
* `κ = 1/(2π)`: **`‖f‖² = (1/2π) ∫_ℝ |F(t)|² dt`**. (In the tree's other normalisation `eisT = 2 eisCoeff`, the same
  constant is `(1/8π) ∫ |eisT|²`, `plancherel_pseis`.)
* `eisTransform f = (2π)^{−½} F` a.e.

## Here

* `tfun M A v z = f(Re z, Im z)`, **`testF M A v`**; `bdd_tfun`.
* **`eisTransform_tvec`**: `eisTransform (tvec M A v) = (2π)^{−½} F` a.e., for `tvec M A v ∈ Hc`.
* **`plancherel_pairF`**, **`plancherel_tvec`** (1): `‖x‖² = (1/2π) ∫ |F|²`; `integrable_norm_sq_testF`.
* **`inner_pairF`**, **`inner_tvec`**: `⟪x, y⟫ = (1/2π) ∫ conj F_x F_y`.
* (3) **`testF_add`**, **`testF_smul`**: `v ↦ F` is linear; **`orthonormal_testF`**: for an orthonormal family of test vectors in
  `Hc` the functions `F_i` are orthonormal in `L²(dt/2π)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate Real ContDiff ENNReal InnerProductSpace
open RH.BilliardBound (tile H)
open RH.WaveSystem.TrackE1 (Hc L2)
open RH.GravityLaw.WeylLaw (Ix cut md loBoxes side xy continuous_xy continuous_md)

/-! ## 1. General `f` of bounded height -/

theorem norm_cTwoPi_sq : ‖cTwoPi‖ ^ 2 = 1 / (2 * π) := by
  rw [cTwoPi, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity), one_div]

theorem conj_cTwoPi_mul : conj cTwoPi * cTwoPi = (1 / (2 * π) : ℂ) := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, norm_cTwoPi_sq]
  push_cast
  ring

/-- **Plancherel for a function of bounded height in `Hc`**: `‖x‖² = (1/2π) ∫ |pairF f|²`. -/
theorem plancherel_pairF (x : Hc) {f : ℍ → ℂ} (hx : ((x : H) : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] f)
    {C Y : ℝ} (hf : Bdd f C Y) : ‖(x : H)‖ ^ 2 = 1 / (2 * π) * ∫ t, ‖pairF f t‖ ^ 2 := by
  have h1 : ‖(x : H)‖ = ‖TrackE1.eisTransform x‖ := by
    rw [LinearIsometry.norm_map]
    rfl
  rw [h1, TrackE1.norm_sq_Lp, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [eisTransform_ae_pairF x hx hf] with t ht
  rw [ht, norm_mul, mul_pow, norm_cTwoPi_sq]

/-- **Polarised Plancherel**: `⟪x, y⟫ = (1/2π) ∫ conj (pairF f) (pairF g)`. -/
theorem inner_pairF (x y : Hc) {f g : ℍ → ℂ} (hx : ((x : H) : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] f)
    (hy : ((y : H) : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] g) {C Y C' Y' : ℝ} (hf : Bdd f C Y)
    (hg : Bdd g C' Y') :
    inner ℂ (x : H) (y : H) = (1 / (2 * π) : ℂ) * ∫ t, conj (pairF f t) * pairF g t := by
  rw [← Submodule.coe_inner, ← TrackE1.eisTransform.inner_map_map, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [eisTransform_ae_pairF x hx hf, eisTransform_ae_pairF y hy hg] with t h1 h2
  rw [h1, h2, RCLike.inner_apply, map_mul, ← conj_cTwoPi_mul]
  ring

theorem integrable_norm_sq_pairF (x : Hc) {f : ℍ → ℂ}
    (hx : ((x : H) : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] f) {C Y : ℝ} (hf : Bdd f C Y) :
    Integrable fun t => ‖pairF f t‖ ^ 2 := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.memLp (TrackE1.eisTransform x)).1).1
    (Lp.memLp (TrackE1.eisTransform x))
  have h2 := h.const_mul (2 * π)
  refine h2.congr ?_
  filter_upwards [eisTransform_ae_pairF x hx hf] with t ht
  rw [ht, norm_mul, mul_pow, norm_cTwoPi_sq]
  field_simp

/-- For `f` of bounded height the pairing integrand is integrable at every `t`. -/
theorem integrable_pairF_integrand {f : ℍ → ℂ} {C Y : ℝ} (hf : Bdd f C Y) (t : ℝ) :
    Integrable (fun z => conj (eL z t) * f z) ((volume : Measure ℍ).restrict tile) := by
  have hK : IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => eL (ofComplex ((p.1 : ℂ) + p.2 * I)) t)
      (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) :=
    (continuous_eL_left t).comp_continuousOn (continuousOn_ofComplex_pt.mono fun p hp => by
      have := hp.2.1
      show 0 < p.2
      linarith)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine (integrable_const (|B| * |C|)).mono' ?_ ?_
  · exact (Complex.continuous_conj.comp (continuous_eL_left t)).aestronglyMeasurable.mul hf.meas
  · filter_upwards [ae_restrict_mem RH.BilliardBound.measurableSet_tile] with z hz
    obtain ⟨hb1, hb2⟩ := tile_box hz
    rw [norm_mul, Complex.norm_conj]
    by_cases hY : Y < z.im
    · rw [hf.high z hz hY, norm_zero, mul_zero]
      positivity
    · have h := hB (z.re, z.im) ⟨abs_le.1 hb1, hb2, le_of_not_gt hY⟩
      rw [ofComplex_re_im] at h
      exact mul_le_mul (h.trans (le_abs_self B)) ((hf.bound z hz).trans (le_abs_self C)) (norm_nonneg _)
        (abs_nonneg _)

theorem pairF_add {f g : ℍ → ℂ} {C Y C' Y' : ℝ} (hf : Bdd f C Y) (hg : Bdd g C' Y') (t : ℝ) :
    pairF (fun z => f z + g z) t = pairF f t + pairF g t := by
  simp only [pairF_eq, mul_add]
  exact integral_add (integrable_pairF_integrand hf t) (integrable_pairF_integrand hg t)

theorem pairF_smul (c : ℂ) (f : ℍ → ℂ) (t : ℝ) : pairF (fun z => c * f z) t = c * pairF f t := by
  simp only [pairF_eq, ← integral_const_mul]
  congr 1
  funext z
  ring

/-! ## 2. The test functions of L6a -/

/-- The test function `f = ∑ vₐ modeₐ` on the tile, `f(Re z, Im z)`. -/
def tfun (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) (z : ℍ) : ℂ := cut M (md M) A v (xy z)

/-- **`F(t) = ⟪E(·, ½ + it), f⟫ = ∫_tile conj E(z, ½ + it) f(z) dμ(z)`**, the pairing of the test function with the
Eisenstein series on the critical line. -/
def testF (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) (t : ℝ) : ℂ := pairF (tfun M A v) t

theorem testF_eq (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) (t : ℝ) :
    testF M A v t = ∫ z in tile, conj (RH.WaveSystem.TrackC2.Es (1 / 2 + t * I) z) * cut M (md M) A v (xy z) := rfl

/-- **The test function is bounded and of bounded height** (below `J/(2M)`). -/
theorem bdd_tfun {M J : ℕ} {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ) :
    Bdd (tfun M A v) (∑ α ∈ A, ‖v α‖) (J * side M) where
  meas := ((RH.WaveSystem.TrackL1.stronglyMeasurable_cut M (continuous_md M) A v).comp_measurable
    continuous_xy.measurable).aestronglyMeasurable
  bound z _ := RH.WaveSystem.TrackL1.norm_cut_md_le M A v (xy z)
  high z _ hz := by
    show cut M (md M) A v (xy z) = 0
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h := RH.WaveSystem.TrackL1.tsupport_cut_height (md M) hA v hmem
    exact absurd h (not_le.2 hz)

theorem tfun_add (M : ℕ) (A : Finset Ix) (v w : Ix → ℂ) (z : ℍ) :
    tfun M A (v + w) z = tfun M A v z + tfun M A w z := by
  simp only [tfun, cut, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem tfun_smul (M : ℕ) (A : Finset Ix) (c : ℂ) (v : Ix → ℂ) (z : ℍ) : tfun M A (c • v) z = c * tfun M A v z := by
  simp only [tfun, cut, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- **(3) The transform is additive in the coefficients.** -/
theorem testF_add {M J : ℕ} {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v w : Ix → ℂ) (t : ℝ) :
    testF M A (v + w) t = testF M A v t + testF M A w t := by
  rw [testF, show tfun M A (v + w) = fun z => tfun M A v z + tfun M A w z from funext (tfun_add M A v w),
    pairF_add (bdd_tfun hA v) (bdd_tfun hA w)]
  rfl

/-- **(3) The transform is homogeneous in the coefficients.** -/
theorem testF_smul (M : ℕ) (A : Finset Ix) (c : ℂ) (v : Ix → ℂ) (t : ℝ) :
    testF M A (c • v) t = c * testF M A v t := by
  rw [testF, show tfun M A (c • v) = fun z => c * tfun M A v z from funext (tfun_smul M A c v), pairF_smul]
  rfl

/-- **The Eisenstein transform of a test vector in `Hc` is `(2π)^{−½} F`.** -/
theorem eisTransform_tvec {M J : ℕ} {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M A v ∈ Hc) :
    (TrackE1.eisTransform ⟨RH.WaveSystem.TrackL1.tvec M A v, hx⟩ : ℝ → ℂ) =ᵐ[volume]
      fun t => cTwoPi * testF M A v t :=
  eisTransform_ae_pairF ⟨_, hx⟩ (RH.WaveSystem.TrackL1.coeFn_tvec M A v) (bdd_tfun hA v)

/-- **(1) Plancherel for the test functions**: for `f = tvec M A v ∈ Hc`, `‖f‖² = (1/2π) ∫_ℝ |F(t)|² dt`. -/
theorem plancherel_tvec {M J : ℕ} {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M A v ∈ Hc) :
    ‖RH.WaveSystem.TrackL1.tvec M A v‖ ^ 2 = 1 / (2 * π) * ∫ t, ‖testF M A v t‖ ^ 2 :=
  plancherel_pairF ⟨_, hx⟩ (RH.WaveSystem.TrackL1.coeFn_tvec M A v) (bdd_tfun hA v)

theorem integrable_norm_sq_testF {M J : ℕ} {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M A v ∈ Hc) : Integrable fun t => ‖testF M A v t‖ ^ 2 :=
  integrable_norm_sq_pairF ⟨_, hx⟩ (RH.WaveSystem.TrackL1.coeFn_tvec M A v) (bdd_tfun hA v)

/-- **Polarised Plancherel for test vectors**: `⟪f, g⟫ = (1/2π) ∫ conj F_f F_g`. -/
theorem inner_tvec {M J : ℕ} {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v w : Ix → ℂ)
    (hv : RH.WaveSystem.TrackL1.tvec M A v ∈ Hc) (hw : RH.WaveSystem.TrackL1.tvec M A w ∈ Hc) :
    inner ℂ (RH.WaveSystem.TrackL1.tvec M A v) (RH.WaveSystem.TrackL1.tvec M A w) =
      (1 / (2 * π) : ℂ) * ∫ t, conj (testF M A v t) * testF M A w t :=
  inner_pairF ⟨_, hv⟩ ⟨_, hw⟩ (RH.WaveSystem.TrackL1.coeFn_tvec M A v) (RH.WaveSystem.TrackL1.coeFn_tvec M A w)
    (bdd_tfun hA v) (bdd_tfun hA w)

/-- **(3) Orthonormal test vectors have orthonormal transforms** in `L²(ℝ, dt/2π)`. -/
theorem orthonormal_testF {ι : Type*} [DecidableEq ι] {M J : ℕ} {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J)
    (v : ι → Ix → ℂ) (hx : ∀ i, RH.WaveSystem.TrackL1.tvec M A (v i) ∈ Hc)
    (ho : Orthonormal ℂ fun i => RH.WaveSystem.TrackL1.tvec M A (v i)) (i j : ι) :
    (1 / (2 * π) : ℂ) * ∫ t, conj (testF M A (v i) t) * testF M A (v j) t = if i = j then 1 else 0 := by
  rw [← inner_tvec hA (v i) (v j) (hx i) (hx j)]
  exact orthonormal_iff_ite.1 ho i j

end RH.WaveSystem.TrackL2
