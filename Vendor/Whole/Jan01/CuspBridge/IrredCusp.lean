import Vendor.Whole.Jan01.CuspBridge.GPSLift
import Vendor.Whole.Jan01.CuspBridge.CuspTransfer

/-!
# The cusp bridge, B4 irreducibility (first part): a nonzero cuspidal `L²` vector smooths to a gln cusp form

Tom, 2027-01-01: "do the bridge", "keep going" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

For every number field `K` and `n ≥ 2` (so `GL₂` over `ℚ`), with `G¹ = normOneGL K n`, `Γ₁ = GL_n(K)`, `μ` a Haar measure on
`G¹`, `φ ∈ L²(Γ₁\G¹)` cuspidal (Alpöge's `cuspidalL2`), `f = β ⋆_∞ (U-average of g)` a smoothing and `χ` a continuous unitary
character of the split centre, the function `Φ = lift χ (f ⋆ φ)` on gln's `G K n` (`GPSLift.lean`) has every field of gln's
`IsCuspForm`:
* `cont`, `inv`, `bdd`: `GPSLift.gps` (Gelfand and Piatetski-Shapiro);
* **`cusp`** (`lift_cusp`): for every `i`, every Haar measure on gln's block `Blk n i → Ad K`, every fundamental domain of
  gln's lattice and every `g`, the integral vanishes. From Alpöge's `integral_rconv_unip_eq_zero` (his one domain and
  measure) by uniqueness of Haar measure (`isAddLeftInvariant_eq_smul`) and the independence of the fundamental domain
  (`IsAddFundamentalDomain.setIntegral_eq`) for the lattice-periodic integrand (`setIntegral_unip_eq_zero`, for any Borel
  measurable structure on the block, so for gln's);
* **`cen`** (`lift_cen`): for every central idele `z`, if `φ` has a central character on the centre of `G¹` in the a.e. sense
  (`hcen`: `φ(w y) = c_w φ(y)` for `μ`-a.e. `y`), then `Φ (z g) = c Φ g`: the a.e. identity passes to the convolution
  (`rconv_central`) and the split part is `χ`;
* **`ne`** (`exists_smoothing_rconv_ne_zero`): for `φ ≠ 0` some smoothing has `f ⋆ φ ≠ 0`. Alpöge's
  `exists_integrated_ne_zero` (the right regular representation moves `φ` continuously) gives `g ∈ C_c(G¹)` with
  `π(g) φ ≠ 0`; his `exists_smooth_approx` gives a smoothing `f` with `‖f - g‖₁` small, so `π(f) φ ≠ 0`; and `π(f) φ` is
  `f ⋆ φ` a.e. (`integrated_ae_eq_rconvQ`).

Assembled (`isCuspForm_lift`, `exists_isCuspForm`): **every nonzero cuspidal `φ ∈ L²(Γ₁\G¹)` with a central character has a
smoothing `f` for which `lift χ (f ⋆ φ)` is a gln cusp form**, equal to `f ⋆ φ` on `G¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.GPS

open MeasureTheory Set Filter Topology Function
open NumberField
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.RightCosetSpace
open RH.GLnGalois.RamanujanSelberg
open scoped NumberField.AdeleRing

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-! ## 1. gln's block is Alpöge's -/

/-- gln's `uni` is Alpöge's `unipGL`. -/
lemma uni_eq_unipGL {i : ℕ} (X : Blk n i → Ad K) : (uni X : G K n) = (unipGL X : G K n) := Units.ext rfl

/-- gln's lattice in the block is Alpöge's. -/
lemma blkLattice_eq (i : ℕ) :
    (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 K) K) = unipLattice K n i := by
  ext X
  constructor
  · intro hX
    have : ∀ p : Blk n i, ∃ k : K, algebraMap K (Ad K) k = X p := fun p => hX p (Set.mem_univ p)
    choose k hk using this
    exact ⟨k, funext fun p => hk p⟩
  · rintro ⟨k, rfl⟩ p _
    exact ⟨k p, rfl⟩

/-! ## 2. Cuspidality: every Haar measure, every fundamental domain -/

/-- The constant term along the block vanishes for **every** Borel measurable structure on the block, every Haar measure
and every fundamental domain of the lattice, once it vanishes for Alpöge's domain and measure. -/
theorem setIntegral_unip_eq_zero {r : ℕ} {F : normOneGL K n → ℂ}
    (hFinv : ∀ γ ∈ rationalGLOne K n, ∀ x, F (γ * x) = F x)
    (hF0 : ∀ x, ∫ X in unipFundamentalDomain K n r, F (unipOne K n r X * x) ∂unipMeasure K n r = 0)
    [mB : MeasurableSpace (UPos n r → 𝔸[K])] [hmB : BorelSpace (UPos n r → 𝔸[K])]
    (ν : Measure (UPos n r → 𝔸[K])) [ν.IsAddHaarMeasure] {D : Set (UPos n r → 𝔸[K])}
    (hD : IsAddFundamentalDomain (unipLattice K n r) D ν) (x : normOneGL K n) :
    ∫ X in D, F (unipOne K n r X * x) ∂ν = 0 := by
  have hpi : @BorelSpace (UPos n r → 𝔸[K]) _ MeasurableSpace.pi := Pi.borelSpace
  have e : mB = MeasurableSpace.pi := hmB.measurable_eq.trans hpi.measurable_eq.symm
  subst e
  letI : MeasurableSpace (UPos n r → 𝔸[K]) := MeasurableSpace.pi
  have hper : ∀ (ξ : unipLattice K n r) (X : UPos n r → 𝔸[K]),
      F (unipOne K n r (ξ +ᵥ X) * x) = F (unipOne K n r X * x) := by
    intro ξ X
    change F (unipOne K n r ((ξ : UPos n r → 𝔸[K]) + X) * x) = _
    rw [unipOne_add, mul_assoc, hFinv _ (unipOne_mem_rationalGLOne r ξ)]
  have hν := Measure.isAddLeftInvariant_eq_smul ν (unipMeasure K n r)
  have hDA : IsAddFundamentalDomain (unipLattice K n r) (unipFundamentalDomain K n r) ν := by
    rw [hν]
    exact isAddFundamentalDomain_unipFundamentalDomain.mono Measure.smul_absolutelyContinuous
  rw [hD.setIntegral_eq hDA fun ξ X => hper ξ X, hν, Measure.restrict_smul, integral_smul_nnreal_measure,
    hF0 x, smul_zero]

/-- Alpöge's constant term of a smoothed cuspidal vector vanishes on his domain. -/
lemma rconv_constantTerm (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    {φ : Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)} (hφ : φ ∈ cuspidalL2 μ) {r : ℕ} (hr : 0 < r)
    (hrn : r < n) (x : normOneGL K n) :
    ∫ X in unipFundamentalDomain K n r, rconv (rationalGLOne K n) μ f φ (unipOne K n r X * x)
      ∂unipMeasure K n r = 0 :=
  integral_rconv_unip_eq_zero μ f hφ hr hrn x

lemma lift_normOne_mul (hn : 0 < n) (χ : {r : ℝ // 0 < r} →* ℂ) (F : normOneGL K n → ℂ) (z : normOneGL K n)
    (g : AdelicGLn.AdelicGL K n) :
    lift hn χ F ((z : AdelicGLn.AdelicGL K n) * g) =
      χ (glNormOneSplitting (K := K) hn g).2 * F (z * (glNormOneSplitting (K := K) hn g).1) := by
  rw [lift, map_mul, splitting_coe, Prod.fst_mul, Prod.snd_mul, one_mul]

/-- **gln's `cusp` for the lift.** -/
theorem lift_cusp (hn : 0 < n) (χ : {r : ℝ // 0 < r} →* ℂ) {F : normOneGL K n → ℂ}
    (hFinv : ∀ γ ∈ rationalGLOne K n, ∀ x, F (γ * x) = F x)
    (hF0 : ∀ r, 0 < r → r < n → ∀ x,
      ∫ X in unipFundamentalDomain K n r, F (unipOne K n r X * x) ∂unipMeasure K n r = 0)
    (i : ℕ) (hi : 0 < i) (hin : i < n)
    [mB : MeasurableSpace (Blk n i → Ad K)] [hmB : BorelSpace (Blk n i → Ad K)]
    (ν : Measure (Blk n i → Ad K)) [ν.IsAddHaarMeasure] (D : Set (Blk n i → Ad K))
    (hD : IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 K) K) D ν)
    (g : G K n) : ∫ X in D, lift hn χ F (uni X * g) ∂ν = 0 := by
  rw [blkLattice_eq] at hD
  have e : ∀ X : Blk n i → Ad K, lift hn χ F (uni X * g) =
      χ (glNormOneSplitting (K := K) hn g).2 * F (unipOne K n i X * (glNormOneSplitting (K := K) hn g).1) := by
    intro X
    rw [uni_eq_unipGL, ← coe_unipOne, lift_normOne_mul]
  simp_rw [e]
  rw [integral_const_mul, setIntegral_unip_eq_zero hFinv (hF0 i hi hin) ν hD, mul_zero]

/-! ## 3. The central character -/

/-- An a.e. central character of `φ` passes to `f ⋆ φ`, everywhere. -/
theorem rconv_central (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (f : normOneGL K n → ℂ)
    (φ : Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)) (w : normOneGL K n) (c : ℂ)
    (hw : ∀ᵐ y ∂μ, φ (mk (rationalGLOne K n) (w * y)) = c * φ (mk (rationalGLOne K n) y)) (x : normOneGL K n) :
    rconv (rationalGLOne K n) μ f φ (w * x) = c * rconv (rationalGLOne K n) μ f φ x := by
  unfold rconv
  rw [← integral_mul_left_eq_self (fun y => f ((w * x)⁻¹ * y) * φ (mk (rationalGLOne K n) y)) w,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hw] with y hy
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, hy]
  ring

/-- gln's scalars are central. -/
lemma bsd_comm (z : (Ad K)ˣ) (y : G K n) :
    (blockScalarDiagonal n z : G K n) * y = y * blockScalarDiagonal n z := by
  refine Units.ext ?_
  change Matrix.diagonal _ * (y : Matrix (Fin n) (Fin n) (Ad K)) = (y : Matrix (Fin n) (Fin n) (Ad K)) * Matrix.diagonal _
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [a.isLt, b.isLt, if_true]
  exact mul_comm _ _

/-- **gln's `cen` for the lift**, from a central character of `F` on the centre of `G¹`. -/
theorem lift_cen (hn : 0 < n) (χ : {r : ℝ // 0 < r} →* ℂ) {F : normOneGL K n → ℂ}
    (hFcen : ∀ w : normOneGL K n, (∀ y, w * y = y * w) → ∃ c : ℂ, ∀ y, F (w * y) = c * F y)
    (z : (Ad K)ˣ) : ∃ c : ℂ, ∀ g, lift hn χ F (blockScalarDiagonal n z * g) = c * lift hn χ F g := by
  set e := glNormOneSplitting (K := K) hn
  set b : G K n := blockScalarDiagonal n z
  have hwc : ∀ y : normOneGL K n, (e b).1 * y = y * (e b).1 := by
    intro y
    have h1 : e (b * (y : G K n)) = e ((y : G K n) * b) := by rw [bsd_comm]
    rw [map_mul, map_mul, splitting_coe] at h1
    exact congrArg Prod.fst h1
  obtain ⟨c, hc⟩ := hFcen _ hwc
  refine ⟨χ (e b).2 * c, fun g => ?_⟩
  rw [lift, lift, map_mul, Prod.fst_mul, Prod.snd_mul, map_mul, hc]
  ring

/-! ## 4. Nonvanishing: an approximate identity -/

variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]

set_option maxHeartbeats 4000000 in
/-- The step of the approximate identity: if `π(g) φ ≠ 0` and `f` is `L¹`-close to `g`, then `f ⋆ φ ≠ 0` somewhere. -/
theorem exists_rconv_ne_zero_of_close {φ : Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)}
    (g f : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ}
    (hclose : ∫ x, ‖f x - g x‖ ∂μ ≤ ε)
    (hlt : ε * ‖φ‖ < ‖(rightRegularRep (rationalGLOne K n) μ).integrated μ (UnitaryRep.ccToL1 μ g) φ‖) :
    ∃ x, rconv (rationalGLOne K n) μ f φ x ≠ 0 := by
  haveI := isFiniteMeasure_quotientMeasure μ
  by_contra hall
  push_neg at hall
  have h0 : (rightRegularRep (rationalGLOne K n) μ).integrated μ (UnitaryRep.ccToL1 μ f) φ = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [integrated_ae_eq_rconvQ (rationalGLOne K n) μ f φ] with y hy
    obtain ⟨x, hx⟩ := mk_surjective (rationalGLOne K n) y
    rw [hy, ← hx, rconvQ_mk, hall x]
    rfl
  have hnorm : ‖UnitaryRep.ccToL1 μ g - UnitaryRep.ccToL1 μ f‖ = ∫ x, ‖f x - g x‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (UnitaryRep.ccToL1 μ g) (UnitaryRep.ccToL1 μ f),
      (g.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 1) g.hasCompactSupport).coeFn_toLp,
      (f.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 1) f.hasCompactSupport).coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply]
    change ‖(UnitaryRep.ccToL1 μ g) x - (UnitaryRep.ccToL1 μ f) x‖ = _
    have h2' : (UnitaryRep.ccToL1 μ g) x = g x := h2
    have h3' : (UnitaryRep.ccToL1 μ f) x = f x := h3
    rw [h2', h3', norm_sub_rev]
  have hsplit : (rightRegularRep (rationalGLOne K n) μ).integrated μ (UnitaryRep.ccToL1 μ g) φ =
      (rightRegularRep (rationalGLOne K n) μ).integrated μ
        (UnitaryRep.ccToL1 μ g - UnitaryRep.ccToL1 μ f) φ := by
    rw [map_sub, ContinuousLinearMap.sub_apply, h0, sub_zero]
  have hle := (rightRegularRep (rationalGLOne K n) μ).norm_integrated_apply_le μ
    (UnitaryRep.ccToL1 μ g - UnitaryRep.ccToL1 μ f) φ
  rw [← hsplit, hnorm] at hle
  have := hle.trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg φ))
  exact absurd this (not_le.2 hlt)

set_option maxHeartbeats 4000000 in
/-- **gln's `ne`.** For `φ ≠ 0` in `L²(Γ₁\G¹)` some smoothing `f` has `f ⋆ φ ≠ 0`. -/
theorem exists_smoothing_rconv_ne_zero {φ : Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)} (hφ : φ ≠ 0) :
    ∃ (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (U : Subgroup (AdelicGLn.integralFiniteGL K n))
      (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n))) (β : ArchMatrix K n → ℝ)
      (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
      (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n)),
      ∃ x, rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x ≠ 0 := by
  haveI := isFiniteMeasure_quotientMeasure μ
  obtain ⟨g, hg⟩ := UnitaryRep.exists_integrated_ne_zero (rightRegularRep (rationalGLOne K n) μ) μ hφ
  have ha := norm_pos_iff.2 hg
  have hε : 0 < ‖(rightRegularRep (rationalGLOne K n) μ).integrated μ (UnitaryRep.ccToL1 μ g) φ‖ /
      (2 * (‖φ‖ + 1)) := div_pos ha (by positivity)
  obtain ⟨U, hU, β, hβ, hβc, hβu, -, hL1⟩ := exists_smooth_approx μ ν g hε
  refine ⟨g, U, hU, β, hβ, hβc, hβu, exists_rconv_ne_zero_of_close μ g _ hL1 ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg φ]

/-! ## 5. The gln cusp form -/

/-- **A smoothed cuspidal vector with a central character is a gln cusp form.** -/
theorem isCuspForm_lift (hn : 2 ≤ n) {β : ArchMatrix K n → ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (χ : {r : ℝ // 0 < r} →* ℂ) (hχc : Continuous χ) (hχ : ∀ s, ‖χ s‖ = 1)
    {φ : Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)} (hφ : φ ∈ cuspidalL2 μ)
    (hcen : ∀ w : normOneGL K n, (∀ y, w * y = y * w) →
      ∃ c : ℂ, ∀ᵐ y ∂μ, φ (mk (rationalGLOne K n) (w * y)) = c * φ (mk (rationalGLOne K n) y))
    (hne : ∃ x, rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x ≠ 0) :
    IsCuspForm (lift (K := K) (by omega) χ
      (rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ)) := by
  have hn0 : 0 < n := by omega
  set F := rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ
  obtain ⟨hcont, ⟨C, hC⟩, hinv⟩ := bounded_continuous_rconv μ ν hn hβ hβc hβu U hU g hφ
  refine
    { cont := continuous_lift hn0 hχc hcont
      inv := fun γ h => by rw [← diagonal_eq_map]; exact lift_rational hn0 χ hinv γ h
      cen := fun z => lift_cen hn0 χ (fun w hw => ?_) z
      bdd := ⟨C, norm_lift_le hn0 hχ hC⟩
      cusp := fun i hi hin ν' _ D hD h => ?_
      ne := ?_ }
  · obtain ⟨c, hc⟩ := hcen w hw
    exact ⟨c, fun y => rconv_central μ _ φ w c hc y⟩
  · haveI : BorelSpace (Blk n i → Ad K) := ⟨rfl⟩
    exact lift_cusp hn0 χ hinv (fun r hr hrn x => rconv_constantTerm μ _ hφ hr hrn x) i hi hin ν' D hD h
  · obtain ⟨x, hx⟩ := hne
    intro h0
    apply hx
    have := congrFun h0 (x : AdelicGLn.AdelicGL K n)
    rwa [lift_coe] at this

/-- **Every nonzero cuspidal vector with a central character smooths to a gln cusp form**, equal to its smoothing on
`G¹` and `χ`-equivariant under the split centre. -/
theorem exists_isCuspForm (hn : 2 ≤ n) (χ : {r : ℝ // 0 < r} →* ℂ) (hχc : Continuous χ) (hχ : ∀ s, ‖χ s‖ = 1)
    {φ : Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ)} (hφ : φ ∈ cuspidalL2 μ) (hφ0 : φ ≠ 0)
    (hcen : ∀ w : normOneGL K n, (∀ y, w * y = y * w) →
      ∃ c : ℂ, ∀ᵐ y ∂μ, φ (mk (rationalGLOne K n) (w * y)) = c * φ (mk (rationalGLOne K n) y)) :
    ∃ (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (U : Subgroup (AdelicGLn.integralFiniteGL K n))
      (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n))) (β : ArchMatrix K n → ℝ)
      (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hβc : HasCompactSupport β)
      (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n)),
      IsCuspForm (lift (K := K) (by omega) χ
        (rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ)) ∧
      ∀ x : normOneGL K n, lift (K := K) (by omega) χ
        (rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ) x =
          rconv (rationalGLOne K n) μ (archConv ν hβ.continuous hβc hβu (finAvg U hU g)) φ x := by
  obtain ⟨g, U, hU, β, hβ, hβc, hβu, hne⟩ := exists_smoothing_rconv_ne_zero μ ν hφ0
  exact ⟨g, U, hU, β, hβ, hβc, hβu, isCuspForm_lift μ ν hn hβ hβc hβu U hU g χ hχc hχ hφ hcen hne,
    fun x => lift_coe _ χ _ x⟩

end RH.CuspBridge.GPS

end

#print axioms RH.CuspBridge.GPS.setIntegral_unip_eq_zero
#print axioms RH.CuspBridge.GPS.lift_cusp
#print axioms RH.CuspBridge.GPS.lift_cen
#print axioms RH.CuspBridge.GPS.exists_rconv_ne_zero_of_close
#print axioms RH.CuspBridge.GPS.exists_smoothing_rconv_ne_zero
#print axioms RH.CuspBridge.GPS.isCuspForm_lift
#print axioms RH.CuspBridge.GPS.exists_isCuspForm
