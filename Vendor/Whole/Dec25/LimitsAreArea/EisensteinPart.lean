import Vendor.Whole.Dec22.HartnollAdelic.ShimuraIntegral
import Vendor.Whole.Dec24.GravityLaw.WaveBasis
import Vendor.Whole.Dec22.HartnollAdelic.RankinTheta

/-!
# The Eisenstein part of `LimitsAreArea`: incomplete Eisenstein series against `|ψ_j|²`, unfolded

The test functions of the even spectrum of the modular surface are the constant, the even cusp forms and the incomplete
Eisenstein series `E(z | h) = ∑_{Γ_∞ \ Γ} h(Im γz)`. Since `|ψ_j|²` is even and `SL₂(ℤ)`-invariant, `∫_tile f |ψ_j|²` only
sees the even extension of `f`, so these are the test functions for the weak limits of `LimitsAreArea` (the tree's odd
waves `ψ_k` are not: they vanish on the walls and `ψ_k |ψ_j|²` is odd).

Used by name (`Vendor/Whole/Dec22/HartnollAdelic/ShimuraIntegral.lean`, `Whittaker.lean`): `halfStrip`, `eisW`,
`lintegral_halfStrip_coord`, `lintegral_halfStripR`, `two_mul_lintegral_half` (Parseval on half a period), `norm_wave_W`,
`slice`, `slice_odd`, `slice_periodic`, `contDiff_slice`, `fc`; `RH.BilliardBound.isFundamentalDomain_tile`
(`Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean`); `IsWaveBasis` (`Vendor/Whole/Dec24/GravityLaw/WaveBasis/Basis.lean`).

New:
* `incEis H`: the incomplete Eisenstein series of a profile `H : ℝ → ℝ≥0∞`, written as `eisW` is, as a sum over the
  reflection group `W` of the indicator of the half strip; `eisW_eq_incEis`: the tree's Eisenstein series `eisW σ` is the
  case `H(y) = y^σ` (by definition).
* `lintegral_tile_incEis`: unfolding, `∫_tile G E(·|H) = ∫_{strip} G(z) H(Im z)` for every `W`-invariant `G ≥ 0`.
* `wave_incEis_unfold`: **Rankin–Selberg unfolding with a general profile**,
  `2 ∫_tile |ψ|² E(·|H) = ∫_0^∞ y^{−2} H(y) ∑_n |a_n(y)|² dy` for every smooth odd `SL₂(ℤ)`-invariant `ψ`; Shimura's integral
  `shimura_unfold` is the case `H = y^σ`.
* `lintegral_tile_incEis_one`: `2 ∫_tile E(·|H) = ∫_0^∞ y^{−2} H(y) dy`, the mean of the test function.
* `EisensteinPart`, `EisensteinCoeff`, `eisensteinPart_iff_coeff`: the Eisenstein part of quantum unique ergodicity, and
  its unfolded form as a statement on the Fourier coefficients `a_n^{(j)}(y)` of the waves alone; the two are equivalent.

* `SymSqLine` (named Prop): the Eisenstein part as a statement on the line `Re w = ½`,
  `∫_ℝ M h(−½ − it) R_j(½ + it) / Λ(1 + 2it) dt → 0`, with `M h` the Mellin transform of `h` and `R_j = HeckeWave.rsR` the
  completed Rankin–Selberg function of the wave (`Vendor/Whole/Dec22/HartnollAdelic/RankinTheta.lean`:
  `R_j(σ) = Λ(2σ) ∫_tile |ψ_j|² E(·, σ)` for `σ > 1`, holomorphic off `0, 1`, `R_j(1 − w) = R_j(w)`, residue `‖ψ_j‖²/2` at `1`),
  that is a bound on `ζ(w) L(w, Sym² ψ_j)` times its archimedean factor on `Re w = ½`.

Not proved here: `SymSqLine ↔ EisensteinCoeff`. It is Mellin inversion, `h(y) = (1/2πi) ∫_{(σ)} M h(−w) y^w dw`, the
unfolding above with `H = y^w`, and the shift of the line from `σ > 1` to `½` through the pole at `w = 1`, whose residue
`M h(−1) ‖ψ_j‖² / (2Λ(2)) = (3/π) M h(−1)` is the mean `(area)⁻¹ ∫_tile E(·|h)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.WaveBasis
open scoped ENNReal MatrixGroups Topology

/-! ## 1. The incomplete Eisenstein series and its unfolding -/

/-- **The incomplete Eisenstein series** of a profile `H`: `E(z | H) = ∑_{W_∞ \ W} H(Im gz)`, written as the sum over `W` of
`1_{strip}(gz) H(Im gz)`. -/
def incEis (H : ℝ → ℝ≥0∞) (z : ℍ) : ℝ≥0∞ :=
  ∑' g : W, halfStrip.indicator (fun w : ℍ => H w.im) (g • z)

/-- The tree's Eisenstein series is the incomplete Eisenstein series of the profile `y^σ`. -/
theorem eisW_eq_incEis (σ : ℝ) : eisW σ = incEis (fun y => ENNReal.ofReal (y ^ σ)) := rfl

/-- **Unfolding**: for `G ≥ 0` measurable and invariant under `W`, `∫_tile G E(·|H) = ∫_strip G(z) H(Im z)`. -/
theorem lintegral_tile_incEis {G : ℍ → ℝ≥0∞} (hGm : Measurable G) (hG : ∀ (g : W) (z : ℍ), G (g • z) = G z)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z in tile, G z * incEis H z = ∫⁻ w in halfStrip, G w * H w.im := by
  have hHm : Measurable fun w : ℍ => H w.im := hH.comp continuous_im.measurable
  have hF : Measurable fun w : ℍ => halfStrip.indicator (fun w : ℍ => G w * H w.im) w :=
    (hGm.mul hHm).indicator measurableSet_halfStrip
  rw [← lintegral_indicator measurableSet_halfStrip, isFundamentalDomain_tile.lintegral_eq_tsum'' _,
    ← lintegral_tsum (f := fun (g : W) (x : ℍ) => halfStrip.indicator (fun w : ℍ => G w * H w.im) (g • x))
      fun g => (hF.comp (measurable_const_smul g)).aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [incEis, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  by_cases h : g • u ∈ halfStrip
  · simp only [indicator_of_mem h, hG]
  · simp only [indicator_of_notMem h, mul_zero]

/-- **The unfolded integral in coordinates**: `∫_tile G E(·|H) = ∫_{y>0} ∫_0^{½} y^{−2} G(x + iy) H(y) dx dy`. -/
theorem lintegral_tile_incEis_coord {G : ℂ → ℝ≥0∞} (hGc : ContinuousOn G upper)
    (hG : ∀ (g : W) (z : ℍ), G ((g • z : ℍ) : ℂ) = G z) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z in tile, G z * incEis H z =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (y ^ 2)⁻¹ * (G (x + y * Complex.I) * H y) := by
  have hG' : Measurable fun z : ℍ => G z :=
    (hGc.comp_continuous continuous_coe fun z => z.im_pos).measurable
  rw [lintegral_tile_incEis hG' hG hH]
  have hHm : Measurable fun z : ℂ => H z.im := hH.comp Complex.continuous_im.measurable
  have hH' : Measurable fun z : ℍ => G z * H (z : ℂ).im := hG'.mul (hHm.comp measurable_coe)
  have e := lintegral_halfStrip_coord (G := fun z : ℂ => G z * H z.im) hH'
  simp only [coe_im] at e
  rw [e, lintegral_halfStripR]
  · refine lintegral_congr fun y => lintegral_congr fun x => ?_
    simp
  · have hline : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
    have hmid : AEMeasurable (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (volume.restrict halfStripR) :=
      (hGc.comp hline.continuousOn fun p hp => by simp [upper, hp.2.2]).aemeasurable measurableSet_halfStripR
    refine (Measurable.aemeasurable ?_).mul (hmid.mul (Measurable.aemeasurable ?_))
    · exact ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const 2).inv)
    · exact hHm.comp hline.measurable

/-- **Rankin–Selberg unfolding of an incomplete Eisenstein series against a wave**: for a smooth `SL₂(ℤ)`-invariant `ψ`
with `ψ(−z̄) = −ψ(z)` and every measurable profile `H ≥ 0`,
`2 ∫_tile |ψ|² E(·|H) dμ = ∫_0^∞ y^{−2} H(y) ∑_n |a_n(y)|² dy`, with `a_n(y) = fc (slice ψ y) n`. -/
theorem wave_incEis_unfold {ψ : ℂ → ℂ} (hcd : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * incEis H z =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * H y * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 := by
  have hcont : ContinuousOn ψ upper := (contDiffOn_infty.2 hcd).continuousOn
  have hGc : ContinuousOn (fun z => ‖ψ z‖ₑ ^ 2) upper :=
    (ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn hcont)
  have hG : ∀ (g : W) (z : ℍ), ‖ψ ((g • z : ℍ) : ℂ)‖ₑ ^ 2 = ‖ψ z‖ₑ ^ 2 := fun g z => by
    rw [← ofReal_norm, ← ofReal_norm, norm_wave_W hinv hodd g z]
  rw [lintegral_tile_incEis_coord hGc hG hH, ← lintegral_const_mul' 2 _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := hy
  have hslice : Continuous (slice ψ y) := (contDiff_slice hcd hy0).continuous
  have hev : ∀ x, ‖slice ψ y (-x)‖ = ‖slice ψ y x‖ := fun x => by rw [slice_odd hodd hy0, norm_neg]
  have hpar := two_mul_lintegral_half hslice (slice_periodic hinv hy0) hev
  have hmeas : Measurable fun x : ℝ => ‖slice ψ y x‖ₑ ^ 2 :=
    ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp hslice)).measurable
  calc 2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (y ^ 2)⁻¹ * (‖ψ (x + y * Complex.I)‖ₑ ^ 2 * H y)
      = 2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (y ^ 2)⁻¹ * H y * ‖slice ψ y x‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [slice]
        ring
    _ = ENNReal.ofReal (y ^ 2)⁻¹ * H y * (2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖slice ψ y x‖ₑ ^ 2) := by
        rw [lintegral_const_mul _ hmeas]
        ring
    _ = ENNReal.ofReal (y ^ 2)⁻¹ * H y * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 := by rw [hpar]

/-- **Shimura's integral is the case `H = y^σ`**: the unfolding above specialises to `shimura_unfold`. -/
theorem shimura_unfold_of_incEis {ψ : ℂ → ℂ} (hcd : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) (σ : ℝ) :
    2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (y ^ σ) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 :=
  wave_incEis_unfold hcd hinv hodd (ENNReal.measurable_ofReal.comp (measurable_id.pow_const σ))

/-- **The mean of an incomplete Eisenstein series**: `2 ∫_tile E(·|H) = ∫_0^∞ y^{−2} H(y) dy`. -/
theorem lintegral_tile_incEis_one {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    2 * ∫⁻ z in tile, incEis H z = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * H y := by
  have h := lintegral_tile_incEis_coord (G := fun _ => 1) continuousOn_const (fun _ _ => rfl) hH
  simp only [one_mul] at h
  rw [h, ← lintegral_const_mul' 2 _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    mul_comm _ (ENNReal.ofReal (1 / 2)), ← mul_assoc, h2, one_mul]

/-! ## 2. The Eisenstein part of quantum unique ergodicity -/

/-- A test profile: `h ≥ 0` continuous, of compact support inside `(0, ∞)`. -/
structure TestProfile (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  nonneg : ∀ y, 0 ≤ h y
  compact : HasCompactSupport h
  pos : tsupport h ⊆ Ioi 0

theorem TestProfile.measurable {h : ℝ → ℝ} (hh : TestProfile h) : Measurable fun y => ENNReal.ofReal (h y) :=
  ENNReal.measurable_ofReal.comp hh.cont.measurable

/-- **The Eisenstein part of quantum unique ergodicity** (Luo–Sarnak's half of the Weyl criterion): for every wave basis and
every test profile `h`, `∫_tile E(·|h) |ψ_j|² → (area)⁻¹ ∫_tile E(·|h)`. -/
def EisensteinPart : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ h : ℝ → ℝ, TestProfile h →
      Tendsto (fun j => ∫⁻ z in tile, ‖ψ j z‖ₑ ^ 2 * incEis (fun y => ENNReal.ofReal (h y)) z) atTop
        (𝓝 (((volume : Measure ℍ) tile)⁻¹ * ∫⁻ z in tile, incEis (fun y => ENNReal.ofReal (h y)) z))

/-- **The Eisenstein part, unfolded**: a statement on the Fourier coefficients `a_n^{(j)}(y)` of the waves alone,
`∫_0^∞ y^{−2} h(y) ∑_n |a_n^{(j)}(y)|² dy → (area)⁻¹ ∫_0^∞ y^{−2} h(y) dy`. -/
def EisensteinCoeff : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ h : ℝ → ℝ, TestProfile h →
      Tendsto (fun j => ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y) * ∑' n : ℤ, ‖fc (slice (ψ j) y) n‖ₑ ^ 2) atTop
        (𝓝 (((volume : Measure ℍ) tile)⁻¹ * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y)))

theorem tendsto_two_mul_iff {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞} :
    Tendsto (fun j => 2 * f j) atTop (𝓝 (2 * a)) ↔ Tendsto f atTop (𝓝 a) := by
  constructor
  · intro h
    have h2 := ENNReal.Tendsto.const_mul (a := 2⁻¹) h (Or.inr (ENNReal.inv_ne_top.2 two_ne_zero))
    have e : ∀ x : ℝ≥0∞, 2⁻¹ * (2 * x) = x := fun x => by
      rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    simpa only [e] using h2
  · intro h
    exact ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofNat_ne_top)

/-- **The Eisenstein part is a statement on the coefficients of the waves**, by the Rankin–Selberg unfolding. -/
theorem eisensteinPart_iff_coeff : EisensteinPart ↔ EisensteinCoeff := by
  have key : ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
      ∀ h : ℝ → ℝ, TestProfile h →
        (Tendsto (fun j => ∫⁻ z in tile, ‖ψ j z‖ₑ ^ 2 * incEis (fun y => ENNReal.ofReal (h y)) z) atTop
          (𝓝 (((volume : Measure ℍ) tile)⁻¹ * ∫⁻ z in tile, incEis (fun y => ENNReal.ofReal (h y)) z)) ↔
        Tendsto (fun j => ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y) * ∑' n : ℤ, ‖fc (slice (ψ j) y) n‖ₑ ^ 2) atTop
          (𝓝 (((volume : Measure ℍ) tile)⁻¹ * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y)))) := by
    intro b ψ s lam hb h hh
    have e1 : ∀ j, ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y) * ∑' n : ℤ, ‖fc (slice (ψ j) y) n‖ₑ ^ 2 =
        2 * ∫⁻ z in tile, ‖ψ j z‖ₑ ^ 2 * incEis (fun y => ENNReal.ofReal (h y)) z := fun j =>
      (wave_incEis_unfold (hb j).wave.smooth (hb j).wave.inv (hb j).wave.odd hh.measurable).symm
    have e2 : ((volume : Measure ℍ) tile)⁻¹ * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y) =
        2 * (((volume : Measure ℍ) tile)⁻¹ * ∫⁻ z in tile, incEis (fun y => ENNReal.ofReal (h y)) z) := by
      rw [← lintegral_tile_incEis_one hh.measurable, mul_left_comm]
    simp only [e1, e2]
    exact tendsto_two_mul_iff.symm
  exact ⟨fun hE b ψ s lam hb h hh => (key b ψ s lam hb h hh).1 (hE b ψ s lam hb h hh),
    fun hC b ψ s lam hb h hh => (key b ψ s lam hb h hh).2 (hC b ψ s lam hb h hh)⟩

/-- **The Eisenstein part on the critical line** (named Prop): for every wave basis and test profile `h`,
`∫_ℝ M h(−½ − it) R_j(½ + it) / Λ(1 + 2it) dt → 0`, `R_j = HeckeWave.rsR` the completed Rankin–Selberg function of `ψ_j`. -/
def SymSqLine : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ) (hb : IsWaveBasis b ψ s lam),
    ∀ h : ℝ → ℝ, TestProfile h →
      Tendsto (fun j => ∫ t : ℝ, mellin (fun y => (h y : ℂ)) (-(1 / 2 + t * Complex.I)) *
          (hb j).wave.rsR (1 / 2 + t * Complex.I) / completedRiemannZeta (1 + 2 * t * Complex.I)) atTop (𝓝 0)

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.lintegral_tile_incEis
#print axioms RH.GravityLaw.LimitsAreAreaProof.lintegral_tile_incEis_coord
#print axioms RH.GravityLaw.LimitsAreAreaProof.wave_incEis_unfold
#print axioms RH.GravityLaw.LimitsAreAreaProof.shimura_unfold_of_incEis
#print axioms RH.GravityLaw.LimitsAreAreaProof.lintegral_tile_incEis_one
#print axioms RH.GravityLaw.LimitsAreAreaProof.eisensteinPart_iff_coeff
#print axioms RH.GravityLaw.LimitsAreAreaProof.eisW_eq_incEis
#print axioms RH.BilliardBound.shimura_unfold
#print axioms RH.BilliardBound.two_mul_lintegral_half
#print axioms RH.BilliardBound.lintegral_halfStrip_coord
#print axioms RH.BilliardBound.isFundamentalDomain_tile
