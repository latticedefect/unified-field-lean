import Vendor.Whole.Dec30.WaveSystem.Bump.Base
import Vendor.Whole.Dec30.WaveSystem.TrackC2.EvenExt
import Vendor.Whole.Dec21.BilliardBound.Laplace
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Area

/-!
# Shrinking bumps are an approximate identity on the even sector

For `f ∈ H` not zero there are a scale `0 < ε ≤ 1` and a `g ∈ H` with
`∫_tile (op (PhiB (bε ε)) (EE g)) · conj f ≠ 0`, that is `⟪f, K_ε g⟫ ≠ 0` for the smoothing `K_ε` by the shrunk bump
(`RH.BilliardBound.inner_eq`). With the symmetry of `K_ε` this says `K_ε f ≠ 0` for some `ε`: no nonzero even function is
killed by every shrunk bump.

The argument.

1. **Density** (`exists_boundedContinuous_inner_ne`): bounded continuous functions on `ℍ` are dense in `H = L²(tile)`
   (Mathlib's `Lp.boundedContinuousFunction_dense`; the measure is finite, `area_tile`), so `⟪f, g⟫ ≠ 0` for one of them.
2. **The mass** (`bumpMass`, `integral_bε_eq_mass`, `bumpMass_pos`): `∫ bε ε (uu z w) dμ(w)` is the same at every `z`
   (`SL(2, ℝ)` is transitive, keeps the area and keeps `uu`) and positive (the bump is positive near `z`, `openPos`).
3. **Locality** (`dist_sq_le_uu`, `dist_lt_of_bε_ne`): `d(z, w)² ≤ uu z w`, so the shrunk bump at `z` lives on the ball of
   radius `√(ε/100)`.
4. **Pointwise limit** (`norm_op_bε_sub_le`, `tendsto_op_bε`): the tile is open and `g` is continuous, so near a point `z`
   of the tile `EE g = g` almost everywhere and `g` is close to `g z`; the normalised smoothing tends to `g z`.
5. **Domination** (`norm_op_bε_le`): `|op (EE g) z| ≤ ‖g‖_∞ · mass`, and `f` is integrable on the tile. Dominated
   convergence along `ε_n = 1/(n+1)` gives `(1/mass) · ∫_tile op (EE g) · conj f → ⟪f, g⟫ ≠ 0`.

| tree | names | what it is |
|---|---|---|
| `Vendor/Whole/Dec30/WaveSystem/Bump/Base.lean` | `PhiB`, `good_PhiB`, `bε`, `bump_bε`, `bε_nonneg`, `bε_pos`, `bε_zero` | the shrunk bump and its kernel |
| `Vendor/Whole/Dec21/BilliardBound/Kernel.lean` | `uu`, `uu_cosh`, `uu_self`, `continuous_uu`, `Cut.zero_of_dist` | point-pair invariant `uu = 2(cosh d − 1)` |
| `Vendor/Whole/Dec21/BilliardBound/Smoothing.lean` | `op`, `LocInt`, `Good.integrable`, `op_contDiffOn`, `coe_mem_upper` | the smoothing and its continuity |
| `Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean` | `tile`, `isOpen_tile`, `measurableSet_tile` | the table, an open set |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | `H`, `inner_eq` | `L²(tile)` and its inner product as an integral |
| `Vendor/Whole/Dec21/BilliardBound/Laplace.lean` | `openPos` | open sets have positive area |
| `Vendor/Whole/Dec24/GravityLaw/WeylLaw/Area.lean` | `area_tile`, the instance `IsFiniteMeasure (volume.restrict tile)` | the tile has area `π/6` |
| `Vendor/Whole/Dec30/WaveSystem/TrackC2/EvenExt.lean` | `extE`, `extE_of_mem_tile`, `ext_even`, `EE`, `EE_ae`, `locInt_EE` | the even extension |
| Mathlib | `Lp.boundedContinuousFunction_dense`, `Dense.eq_zero_of_inner_left`, `integral_smul_eq_self` (for `GL(2, ℝ)` on `ℍ`), `dist_smul`, `tendsto_integral_of_dominated_convergence` | density, invariance, dominated convergence |
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open MeasureTheory Set UpperHalfPlane Topology Filter
open RH.BilliardBound (uu uu_cosh uu_self continuous_uu H tile isOpen_tile measurableSet_tile op LocInt coe_mem_upper
  op_contDiffOn inner_eq)
open RH.WaveSystem.TrackC2 (extE extE_of_mem_tile ext_even EE EE_ae locInt_EE)

open scoped ENNReal ComplexConjugate MatrixGroups BoundedContinuousFunction

/-! ## 1. Locality: the shrunk bump lives on a small ball -/

/-- **`d(z, w)² ≤ uu z w`**: `uu = 2(cosh d − 1) = 4 sinh²(d/2)` and `sinh t ≥ t` for `t ≥ 0`. -/
theorem dist_sq_le_uu (z w : ℍ) : dist z w ^ 2 ≤ uu z w := by
  have h0 : 0 ≤ dist z w / 2 := by positivity
  have h1 : dist z w / 2 ≤ Real.sinh (dist z w / 2) := Real.self_le_sinh_iff.2 h0
  have h2 : Real.cosh (dist z w) = 1 + 2 * Real.sinh (dist z w / 2) ^ 2 := by
    have e := Real.cosh_two_mul (dist z w / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ _ (two_ne_zero)] at e
    linarith
  rw [uu_cosh, h2]
  nlinarith [mul_le_mul h1 h1 h0 (h0.trans h1)]

/-- **Where the shrunk bump is not zero, `w` is near `z`**: `bε ε (uu z w) ≠ 0` gives `uu z w < ε/100`, so
`d(z, w)² < ε/100 ≤ δ²`. -/
theorem dist_lt_of_bε_ne {ε δ : ℝ} (h0 : 0 < ε) (hδ : 0 < δ) (hεδ : ε ≤ 100 * δ ^ 2) {z w : ℍ}
    (h : bε ε (uu z w) ≠ 0) : dist z w < δ := by
  have hu : uu z w < ε / 100 := by
    by_contra hc
    exact h (bε_zero h0 (not_lt.1 hc))
  have h1 := dist_sq_le_uu z w
  by_contra hc
  have h2 : δ ^ 2 ≤ dist z w ^ 2 := pow_le_pow_left₀ hδ.le (not_lt.1 hc) 2
  linarith

theorem continuous_uu_left (z : ℍ) : Continuous fun w : ℍ => uu z w :=
  continuous_uu.comp ((continuous_const : Continuous fun _ : ℍ => z).prodMk continuous_id)

/-! ## 2. The mass of the shrunk bump -/

/-- The kernel of the shrunk bump at `z` is continuous with compact support, so integrable. -/
theorem integrable_bε {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (z : ℍ) : Integrable (fun w : ℍ => bε ε (uu z w)) := by
  have hB := bump_bε h0 h1
  have hc : Continuous fun w : ℍ => bε ε (uu z w) := hB.cut.1.comp (continuous_uu_left z)
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall z 1) fun w hw => ?_)
  rw [Metric.mem_closedBall, not_le, dist_comm] at hw
  exact hB.cut.zero_of_dist hw

/-- **The mass of the shrunk bump**, `∫ bε ε (uu i w) dμ(w)`. -/
def bumpMass (ε : ℝ) : ℝ := ∫ w : ℍ, bε ε (uu (UpperHalfPlane.I : ℂ) (w : ℂ))

/-- **The mass is the same at every point**: an element of `SL(2, ℝ)` takes `i` to `z`, keeps the area and keeps `uu`. -/
theorem integral_bε_eq_mass (ε : ℝ) (z : ℍ) : ∫ w : ℍ, bε ε (uu z w) = bumpMass ε := by
  obtain ⟨s, hs⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  have key : ∀ w : ℍ, uu (z : ℂ) (((s : GL (Fin 2) ℝ) • w : ℍ) : ℂ) = uu (UpperHalfPlane.I : ℂ) (w : ℂ) := by
    intro w
    have hd : dist (s • UpperHalfPlane.I) ((s : GL (Fin 2) ℝ) • w) = dist UpperHalfPlane.I w := dist_smul s _ _
    rw [uu_cosh, uu_cosh, ← hs, hd]
  have h := integral_smul_eq_self (μ := volume) (fun w : ℍ => bε ε (uu z w)) (g := (s : GL (Fin 2) ℝ))
  simp only [key] at h
  rw [bumpMass]
  exact h.symm

/-- **The mass is positive**: the bump is positive near `i`, and open sets have positive area (`openPos`). -/
theorem bumpMass_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : 0 < bumpMass ε := by
  have hU : IsOpen {w : ℍ | uu (UpperHalfPlane.I : ℂ) (w : ℂ) < ε / 100} :=
    isOpen_lt (continuous_uu_left _) continuous_const
  have hI : UpperHalfPlane.I ∈ {w : ℍ | uu (UpperHalfPlane.I : ℂ) (w : ℂ) < ε / 100} := by
    show uu _ _ < _
    rw [uu_self]
    positivity
  rw [bumpMass, integral_pos_iff_support_of_nonneg (fun w => bε_nonneg ε _) (integrable_bε h0 h1 _)]
  exact (hU.measure_pos volume ⟨_, hI⟩).trans_le
    (measure_mono fun w (hw : uu (UpperHalfPlane.I : ℂ) (w : ℂ) < ε / 100) => (bε_pos h0 hw).ne')

/-! ## 3. The smoothing by the shrunk bump, near a point -/

/-- `op` of a point-pair kernel, written out. -/
theorem op_PhiB_eq (b : ℝ → ℝ) (F : ℍ → ℂ) (z : ℂ) : op (PhiB b) F z = ∫ w : ℍ, F w * (b (uu z w) : ℂ) := rfl

/-- **A bounded function stays bounded, by the bound times the mass.** -/
theorem norm_op_bε_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {F : ℍ → ℂ} {M : ℝ} (hF : ∀ᵐ w : ℍ, ‖F w‖ ≤ M)
    (z : ℍ) : ‖op (PhiB (bε ε)) F z‖ ≤ M * bumpMass ε := by
  rw [op_PhiB_eq, ← integral_bε_eq_mass ε z, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_bε h0 h1 z).const_mul M) ?_
  filter_upwards [hF] with w hw
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bε_nonneg ε _)]
  exact mul_le_mul_of_nonneg_right hw (bε_nonneg ε _)

/-- **Near `z` the smoothing is the mass times `c`, up to the oscillation**: if `‖F − c‖ ≤ η` almost everywhere on the
ball of radius `δ` about `z` and `ε ≤ 100 δ²`, then `‖op F z − mass · c‖ ≤ η · mass`. -/
theorem norm_op_bε_sub_le {ε δ η : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hδ : 0 < δ) (hεδ : ε ≤ 100 * δ ^ 2)
    {F : ℍ → ℂ} (hF : LocInt F) {z : ℍ} {c : ℂ} (hc : ∀ᵐ w : ℍ, dist z w < δ → ‖F w - c‖ ≤ η) :
    ‖op (PhiB (bε ε)) F z - (bumpMass ε : ℂ) * c‖ ≤ η * bumpMass ε := by
  have hB := bump_bε h0 h1
  have hk := integrable_bε h0 h1 z
  have hi1 : Integrable fun w : ℍ => F w * (bε ε (uu z w) : ℂ) :=
    (@good_PhiB (bε ε) hB).integrable hF (coe_mem_upper z)
  have hi2 : Integrable fun w : ℍ => c * (bε ε (uu z w) : ℂ) := hk.ofReal.const_mul c
  have e1 : (bumpMass ε : ℂ) * c = ∫ w : ℍ, c * (bε ε (uu z w) : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal, integral_bε_eq_mass, mul_comm]
  rw [e1, op_PhiB_eq, ← integral_sub hi1 hi2, ← integral_bε_eq_mass ε z, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hk.const_mul η) ?_
  filter_upwards [hc] with w hw
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (bε_nonneg ε _)]
  by_cases hb : bε ε (uu z w) = 0
  · rw [hb]; simp
  · exact mul_le_mul_of_nonneg_right (hw (dist_lt_of_bε_ne h0 hδ hεδ hb)) (bε_nonneg ε _)

/-- The scales `ε_n = 1/(n+1)`. -/
def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := Nat.one_div_pos_of_nat

theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  rw [scale, div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **The normalised smoothings converge at a point where `F` is continuous up to null sets.** -/
theorem tendsto_op_bε {F : ℍ → ℂ} (hF : LocInt F) {z : ℍ} {c : ℂ}
    (hc : ∀ η > 0, ∃ δ > 0, ∀ᵐ w : ℍ, dist z w < δ → ‖F w - c‖ ≤ η) :
    Tendsto (fun n : ℕ => op (PhiB (bε (scale n))) F z / (bumpMass (scale n) : ℂ)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hw⟩ := hc (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 100 * δ ^ 2 by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hεδ : scale n ≤ 100 * δ ^ 2 := (Nat.one_div_le_one_div hn).trans hN.le
  have hm := bumpMass_pos (scale_pos n) (scale_le_one n)
  have key := norm_op_bε_sub_le (scale_pos n) (scale_le_one n) hδ hεδ hF hw
  have hm' : (bumpMass (scale n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have e : op (PhiB (bε (scale n))) F z / (bumpMass (scale n) : ℂ) - c =
      (op (PhiB (bε (scale n))) F z - (bumpMass (scale n) : ℂ) * c) / (bumpMass (scale n) : ℂ) := by
    rw [sub_div, mul_div_cancel_left₀ c hm']
  rw [dist_eq_norm, e, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le, div_lt_iff₀ hm]
  linarith [mul_pos hη hm]

/-! ## 4. Density and the theorem -/

/-- **Density**: a nonzero `f ∈ H` pairs nontrivially with a bounded continuous function on `ℍ`. -/
theorem exists_boundedContinuous_inner_ne {f : H} (hf : f ≠ 0) : ∃ g : H, ∃ gc : ℍ →ᵇ ℂ,
    (g : ℍ → ℂ) =ᵐ[volume.restrict tile] gc ∧ ∫ z in tile, gc z * conj ((f : ℍ → ℂ) z) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hf ((Lp.boundedContinuousFunction_dense ℂ ((volume : Measure ℍ).restrict tile) (p := 2)
    (by norm_num)).eq_zero_of_inner_left ℂ fun v hv => ?_)
  obtain ⟨gc, hgc⟩ := Lp.mem_boundedContinuousFunction_iff.1 hv
  have hae : (v : ℍ → ℂ) =ᵐ[volume.restrict tile] gc := by
    have h := ContinuousMap.coeFn_toAEEqFun (μ := (volume : Measure ℍ).restrict tile) gc.toContinuousMap
    rw [hgc] at h
    exact h
  rw [inner_eq f v EventuallyEq.rfl hae]
  exact hcon v gc hae

theorem norm_extE_le (gc : ℍ →ᵇ ℂ) (w : ℍ) : ‖extE gc w‖ ≤ ‖gc‖ := by
  unfold extE
  split_ifs
  · exact gc.norm_coe_le_norm _
  · rw [norm_zero]; exact norm_nonneg _

/-- **Shrinking bumps are an approximate identity on the even sector.** For `f ∈ H` not zero there are a scale
`0 < ε ≤ 1` and a `g ∈ H` with `⟪f, K_ε g⟫ = ∫_tile (op (PhiB (bε ε)) (EE g)) · conj f ≠ 0`. -/
theorem approx_identity {f : H} (hf : f ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ g : H,
      ∫ z in tile, op (PhiB (bε ε)) (EE g) (z : ℂ) * conj ((f : ℍ → ℂ) z) ≠ 0 := by
  obtain ⟨g, gc, hg, hfg⟩ := exists_boundedContinuous_inner_ne hf
  have hE : EE g =ᵐ[volume] extE gc := EE_ae (ext_even _) (by
    filter_upwards [hg, ae_restrict_mem measurableSet_tile] with z h1 h2
    rw [h1, extE_of_mem_tile h2])
  have hbd : ∀ᵐ w : ℍ, ‖EE g w‖ ≤ ‖gc‖ := by
    filter_upwards [hE] with w hw
    rw [hw]
    exact norm_extE_le gc w
  have hfi : Integrable (fun z => ‖gc‖ * ‖(f : ℍ → ℂ) z‖) ((volume : Measure ℍ).restrict tile) :=
    ((Lp.memLp f).integrable one_le_two).norm.const_mul _
  have hlim : Tendsto (fun n : ℕ => ∫ z in tile, op (PhiB (bε (scale n))) (EE g) (z : ℂ) /
      (bumpMass (scale n) : ℂ) * conj ((f : ℍ → ℂ) z)) atTop
      (𝓝 (∫ z in tile, gc z * conj ((f : ℍ → ℂ) z))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖gc‖ * ‖(f : ℍ → ℂ) z‖) (fun n => ?_) hfi
      (fun n => ?_) ?_
    · have hB := bump_bε (scale_pos n) (scale_le_one n)
      have hc : Continuous fun z : ℍ => op (PhiB (bε (scale n))) (EE g) (z : ℂ) := by
        rw [← continuousOn_univ]
        exact (op_contDiffOn (locInt_EE g) 0 (@good_PhiB _ hB)).continuousOn.comp continuous_coe.continuousOn
          fun z _ => coe_mem_upper z
      exact (hc.div_const _).aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    · have hm := bumpMass_pos (scale_pos n) (scale_le_one n)
      refine ae_of_all _ fun z => ?_
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le, RCLike.norm_conj]
      gcongr
      rw [div_le_iff₀ hm]
      exact norm_op_bε_le (scale_pos n) (scale_le_one n) hbd z
    · filter_upwards [ae_restrict_mem measurableSet_tile] with z hz
      refine (tendsto_op_bε (z := z) (c := gc z) (locInt_EE g) fun η hη => ?_).mul_const _
      obtain ⟨δ₁, hδ₁, hb⟩ := Metric.isOpen_iff.1 isOpen_tile z hz
      obtain ⟨δ₂, hδ₂, hc⟩ := Metric.continuous_iff.1 gc.continuous z η hη
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
      filter_upwards [hE] with w hw hd
      have hwt : w ∈ tile := hb (by rw [Metric.mem_ball, dist_comm]; exact hd.trans_le (min_le_left _ _))
      rw [hw, extE_of_mem_tile hwt, ← dist_eq_norm]
      exact (hc w (by rw [dist_comm]; exact hd.trans_le (min_le_right _ _))).le
  obtain ⟨n, hn⟩ := (hlim.eventually_ne hfg).exists
  refine ⟨scale n, scale_pos n, scale_le_one n, g, fun h => hn ?_⟩
  have e : ∀ z : ℍ, op (PhiB (bε (scale n))) (EE g) (z : ℂ) / (bumpMass (scale n) : ℂ) * conj ((f : ℍ → ℂ) z) =
      op (PhiB (bε (scale n))) (EE g) (z : ℂ) * conj ((f : ℍ → ℂ) z) / (bumpMass (scale n) : ℂ) :=
    fun z => by ring
  simp only [e]
  rw [integral_div, h, zero_div]

end RH.WaveSystem.Bump
