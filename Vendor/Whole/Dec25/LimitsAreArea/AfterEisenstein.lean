import Vendor.Whole.Dec25.LimitsAreArea.Weyl
import Vendor.Whole.Dec25.NoEscape.Cusp

/-!
# The Eisenstein part: the Bochner and the lower-integral forms are one statement, and the bound the arithmetic gives

Two statements of the Eisenstein part of quantum unique ergodicity are in this folder: `EisensteinPart`
(`EisensteinPart.lean`, lower integrals in `ℝ≥0∞`) and `EisensteinPartR` (`Weyl.lean`, Bochner integrals of `toReal`, the
form `limitsAreArea_of_weyl` takes). An earlier check left their relation open, because `toReal` sends `⊤` to `0` and so a
Bochner statement could hide infinite lower integrals.

Used by name: `incEis`, `lintegral_tile_incEis`, `lintegral_tile_incEis_one`, `wave_incEis_unfold`, `TestProfile`,
`EisensteinPart`, `EisensteinCoeff`, `eisensteinPart_iff_coeff`, `inv_volume_tile_ne_top` (`EisensteinPart.lean`,
`VagueLimits.lean`); `EisensteinPartR`, `mean` (`Weyl.lean`); `norm_wave_W`, `halfStrip`, `measurableSet_halfStrip`
(`Vendor/Whole/Dec22/HartnollAdelic/ShimuraIntegral.lean`); `HeckeWave.integrableOn_sq`
(`Vendor/Whole/Dec22/HartnollAdelic/RankinTheta.lean`); `NoEscapeProof.lintegral_above`, `NoEscapeProof.tile_inter_eq`,
`NoEscapeProof.cusp_le` (`Vendor/Whole/Dec25/NoEscape/Cusp.lean`, whose arithmetic is `arith_bound`,
`Vendor/Whole/Dec25/NoEscape/Bootstrap.lean`); `integrableOn_sq`, `integral_sq`
(`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean`).

New:
* `TestProfile.bounds`: a test profile vanishes below some `a > 0` and above some `B`, and is bounded.
* `measurable_incEis`; `lintegral_incEis_lt_top`: `∫_tile E(·|h) < ∞`; `lintegral_halfStrip_prof_le`;
  `lintegral_above_lt_top`: for a Hecke wave, the mass of the half strip above any height `Y > 0` is finite (the part
  above `1` is in the tile, the part between `Y` and `1` is a compact set); `lintegral_wave_incEis_lt_top`:
  `∫_tile |ψ|² E(·|h) < ∞` for every Hecke wave and test profile.
* `integral_incEis_wave`, `mean_incEis`: the Bochner integrals are the `toReal` of the lower integrals.
* **`eisensteinPart_iff_R : EisensteinPart ↔ EisensteinPartR`**, and with `eisensteinPart_iff_coeff`,
  `eisensteinPartR_iff_coeff : EisensteinPartR ↔ EisensteinCoeff`. The two caveats of the earlier check are closed: the
  Bochner form loses nothing.
* **`eis_coeff_le`, the bound the arithmetic gives, uniform in the wave**: for a profile `0 ≤ h ≤ M` that vanishes below
  `Y ≥ 1`, `∫_0^∞ y^{−2} h(y) ∑_n |a_n^{(j)}(y)|² dy ≤ 2 M · 2³² Y^{−1/4}` for every `j` (the unfolding, then `cusp_le`).

What `arith_bound` gives and what it does not. `arith_bound` (`y · A(x/y)⁴ ≤ 2¹²⁸ A(x)⁴` for `A(X) = Σ_{n ≤ X} |b(n)|²`)
bounds the coefficient sum at a smaller scale by the sum at a larger one. Through `mass_eq` this bounds the mass high in
the cusp by the mass of the tile, which is `eis_coeff_le`: an upper bound, uniform in `j`, for profiles above height `1`.
(An independent check, 2026-12-25, corrected two statements made here before. First, the same cusp bound does give a
lower bound uniform in `j` for wide profiles: for `h ≥ 1` on `[½, Y]`, `Y ≥ 1`, the unfolded integral is at least
`2(1 − 2³² Y^{−1/4})`, since the mass missing from the window is the mass above `Y`; compiled in the checker's file, not
stated in this module. Second, for profiles reaching below height `1` there is a uniform upper bound from geometry alone:
the incomplete Eisenstein series is bounded on the tile and each wave has mass `1`.) What the arithmetic does not give is
a lower bound for a narrow window. A lower bound for the mass in
a window `[Y₁, Y₂]` needs `A(x/Y) ≥ c A(x)`, the other direction, which is the Rankin–Selberg asymptotic `A(x) ∼ c_j x`
with control of `c_j` — the residue of `rsR` at `1` with the size of `rsR` on `Re w = ½`, i.e. `SymSqLine`
(`AfterSymSq.lean`). The Hecke recursion with `b(1) = 1` alone cannot give it: a large `b(p)` at one small prime puts a
large share of `A(x)` at `n = p` and its multiples, and nothing in the recursion bounds `b(p)` (that is
`RamanujanPetersson`).

Triviality: `eisensteinPart_iff_R` relates a statement in `ℝ≥0∞` to one in `ℝ`; it is not the same expression twice, and
its content is the finiteness lemmas (without them it is false as a statement about arbitrary `ℝ≥0∞`-valued sequences).
`eis_coeff_le` uses that the profile vanishes below `Y ≥ 1` and that `ψ_j` is a Hecke wave of mass `1`; it does not hold for
an arbitrary `L²`-normalised invariant function (whose mass can sit high in the cusp).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.WaveBasis RH.GravityLaw.ClassicalLimit
open scoped ENNReal Topology MatrixGroups

/-! ## 1. Test profiles -/

/-- A test profile vanishes below some `a > 0` and above some `B`, and is bounded by some `M ≥ 0`. -/
theorem TestProfile.bounds {h : ℝ → ℝ} (hh : TestProfile h) :
    ∃ a M B : ℝ, 0 < a ∧ 0 ≤ M ∧ (∀ y, h y ≤ M) ∧ (∀ y, y < a → h y = 0) ∧ (∀ y, B < y → h y = 0) := by
  have hK : IsCompact (tsupport h) := hh.compact.isCompact
  obtain ⟨M, hM⟩ := hh.compact.exists_bound_of_continuous hh.cont
  have hM' : ∀ y, h y ≤ M := fun y => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨B, hB⟩ := hK.bddAbove
  have hBz : ∀ y, B < y → h y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => absurd (hB hmem) (not_le.2 hy)
  by_cases hne : (tsupport h).Nonempty
  · obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
    refine ⟨m, M, B, hh.pos hm, hM0, hM', fun y hy => ?_, hBz⟩
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have := isMinOn_iff.1 hmin y hmem
    simp only [id] at this
    linarith
  · refine ⟨1, M, B, one_pos, hM0, hM', fun y _ => ?_, hBz⟩
    exact image_eq_zero_of_notMem_tsupport fun hmem => hne ⟨y, hmem⟩

/-! ## 2. Finiteness -/

theorem measurable_incEis {H : ℝ → ℝ≥0∞} (hH : Measurable H) : Measurable (incEis H) := by
  unfold incEis
  refine Measurable.ennreal_tsum fun g => ?_
  have h1 : Measurable fun w : ℍ => halfStrip.indicator (fun w : ℍ => H w.im) w :=
    (hH.comp UpperHalfPlane.continuous_im.measurable).indicator measurableSet_halfStrip
  exact h1.comp (measurable_const_smul g)

/-- **The mean of an incomplete Eisenstein series is finite**: `∫_tile E(·|h) < ∞`. -/
theorem lintegral_incEis_lt_top {h : ℝ → ℝ} (hh : TestProfile h) :
    ∫⁻ z in tile, incEis (fun y => ENNReal.ofReal (h y)) z < ⊤ := by
  obtain ⟨a, M, B, ha, hM0, hM, hlo, hhi⟩ := hh.bounds
  have e := lintegral_tile_incEis_one hh.measurable
  have hR : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y) < ⊤ := by
    calc ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y)
        ≤ ∫⁻ y in Ioi (0 : ℝ), (Icc a B).indicator (fun _ => ENNReal.ofReal ((a ^ 2)⁻¹ * M)) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Icc a B
          · rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
            have hinv : (y ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hy.1 2)
            have hhy : 0 ≤ h y := hh.nonneg y
            exact mul_le_mul hinv (hM y) hhy (by positivity)
          · rw [indicator_of_notMem hy]
            have hz : h y = 0 := by
              rcases lt_or_ge y a with h1 | h1
              · exact hlo y h1
              · exact hhi y (lt_of_not_ge fun h2 => hy ⟨h1, h2⟩)
            simp [hz]
      _ ≤ ∫⁻ y, (Icc a B).indicator (fun _ => ENNReal.ofReal ((a ^ 2)⁻¹ * M)) y := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((a ^ 2)⁻¹ * M) * volume (Icc a B) := lintegral_indicator_const measurableSet_Icc _
      _ < ⊤ := by
          rw [Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [← e] at hR
  calc ∫⁻ z in tile, incEis (fun y => ENNReal.ofReal (h y)) z
      ≤ 2 * ∫⁻ z in tile, incEis (fun y => ENNReal.ofReal (h y)) z := le_mul_of_one_le_left' (by norm_num)
    _ < ⊤ := hR

/-- A profile that vanishes up to height `Y` and is at most `M` is at most `M` times the indicator of `{Im > Y}`. -/
theorem lintegral_halfStrip_prof_le (G : ℍ → ℝ≥0∞) {h : ℝ → ℝ} {M Y : ℝ} (hM : ∀ y, h y ≤ M)
    (hz : ∀ y, y ≤ Y → h y = 0) :
    ∫⁻ w in halfStrip, G w * ENNReal.ofReal (h w.im) ≤
      ENNReal.ofReal M * ∫⁻ w in halfStrip ∩ {z : ℍ | Y < z.im}, G w := by
  have hset : MeasurableSet {z : ℍ | Y < z.im} :=
    measurableSet_lt measurable_const UpperHalfPlane.continuous_im.measurable
  rw [Set.inter_comm, ← setLIntegral_indicator hset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  by_cases hw : Y < w.im
  · rw [indicator_of_mem (show w ∈ {z : ℍ | Y < z.im} from hw), mul_comm]
    gcongr
    exact hM _
  · rw [hz _ (not_lt.1 hw)]
    simp

/-- The mass of the tile of a Hecke wave is finite. -/
theorem wave_lintegral_tile_lt_top {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) :
    ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 < ⊤ := by
  have h1 := hw.integrableOn_sq.lintegral_lt_top
  refine lt_of_le_of_lt (le_of_eq ?_) h1
  refine lintegral_congr fun z => ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **The mass of the half strip above any height `Y > 0` is finite** for a Hecke wave. -/
theorem lintegral_above_lt_top {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) {Y : ℝ} (hY : 0 < Y) :
    ∫⁻ z in halfStrip ∩ {z : ℍ | Y < z.im}, ‖ψ z‖ₑ ^ 2 < ⊤ := by
  set F : ℝ → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (y ^ 2)⁻¹ * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2 with hF
  rw [NoEscapeProof.lintegral_above hw hY.le]
  -- above `1`: inside the tile
  have hup : ∫⁻ y in Ioi (1 : ℝ), F y < ⊤ := by
    have e := NoEscapeProof.lintegral_above hw zero_le_one
    rw [← e, ← NoEscapeProof.tile_inter_eq le_rfl]
    exact lt_of_le_of_lt (lintegral_mono_set inter_subset_left) (wave_lintegral_tile_lt_top hw)
  -- between `Y` and `1`: a compact set
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' (Icc 0 (1 / 2) ×ˢ Icc Y 1) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKu : K ⊆ upper := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_upper (lt_of_lt_of_le hY hp.2.1)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((hw.smooth 0).continuousOn.mono hKu)
  have hmid : ∫⁻ y in Ioc Y 1, F y < ⊤ := by
    have hb : ∀ y ∈ Ioc Y 1, F y ≤ ENNReal.ofReal (Y ^ 2)⁻¹ * (ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (1 / 2)) := by
      intro y hy
      simp only [hF]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (pow_le_pow_left₀ hY.le hy.1.le 2))) ?_
      · calc ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2
            ≤ ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (C ^ 2) := by
              refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
              have hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ K := ⟨(x, y), ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2⟩⟩, rfl⟩
              rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC _ hmem) 2)
          _ = ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (1 / 2) := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
    calc ∫⁻ y in Ioc Y 1, F y
        ≤ ∫⁻ _ in Ioc Y 1, ENNReal.ofReal (Y ^ 2)⁻¹ * (ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (1 / 2)) :=
          setLIntegral_mono' measurableSet_Ioc hb
      _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
  have hsub : Ioi Y ⊆ Ioc Y 1 ∪ Ioi 1 := fun y hy => by
    rcases le_or_gt y 1 with h1 | h1
    · exact Or.inl ⟨hy, h1⟩
    · exact Or.inr h1
  calc ∫⁻ y in Ioi Y, F y ≤ ∫⁻ y in Ioc Y 1 ∪ Ioi 1, F y := lintegral_mono_set hsub
    _ ≤ (∫⁻ y in Ioc Y 1, F y) + ∫⁻ y in Ioi 1, F y := lintegral_union_le _ _ _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hmid, hup⟩

theorem norm_wave_W_enorm {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) (g : RH.BilliardBound.W) (z : ℍ) :
    ‖ψ ((g • z : ℍ) : ℂ)‖ₑ ^ 2 = ‖ψ z‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, norm_wave_W hw.inv hw.odd g z]

theorem measurable_wave_enorm {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) :
    Measurable fun z : ℍ => ‖ψ z‖ₑ ^ 2 :=
  ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp hw.continuous_upper)).measurable

/-- **`∫_tile |ψ|² E(·|h)` is finite** for every Hecke wave and test profile. -/
theorem lintegral_wave_incEis_lt_top {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) {h : ℝ → ℝ}
    (hh : TestProfile h) : ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * incEis (fun y => ENNReal.ofReal (h y)) z < ⊤ := by
  obtain ⟨a, M, B, ha, hM0, hM, hlo, -⟩ := hh.bounds
  rw [lintegral_tile_incEis (measurable_wave_enorm hw) (norm_wave_W_enorm hw) hh.measurable]
  calc ∫⁻ w in halfStrip, ‖ψ w‖ₑ ^ 2 * ENNReal.ofReal (h w.im)
      ≤ ENNReal.ofReal M * ∫⁻ w in halfStrip ∩ {z : ℍ | a / 2 < z.im}, ‖ψ w‖ₑ ^ 2 :=
        lintegral_halfStrip_prof_le _ hM fun y hy => hlo y (by linarith)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_above_lt_top hw (by positivity))

/-! ## 3. The Bochner form is the lower-integral form -/

theorem integral_incEis_wave {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave ψ s lam) {h : ℝ → ℝ}
    (hh : TestProfile h) :
    ∫ z in tile, (incEis (fun y => ENNReal.ofReal (h y)) z).toReal * ‖ψ z‖ ^ 2 =
      (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * incEis (fun y => ENNReal.ofReal (h y)) z).toReal := by
  have hE := measurable_incEis hh.measurable
  have hmeas : Measurable fun z : ℍ => (incEis (fun y => ENNReal.ofReal (h y)) z).toReal * ‖ψ z‖ ^ 2 :=
    hE.ennreal_toReal.mul (hw.continuous_upper.norm.pow 2).measurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => by positivity) hmeas.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hE (lintegral_incEis_lt_top hh).ne] with z hz
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, mul_comm]

theorem mean_incEis {h : ℝ → ℝ} (hh : TestProfile h) :
    mean (fun z => (incEis (fun y => ENNReal.ofReal (h y)) z).toReal) =
      (((volume : Measure ℍ) tile)⁻¹ * ∫⁻ z in tile, incEis (fun y => ENNReal.ofReal (h y)) z).toReal := by
  have hE := measurable_incEis hh.measurable
  rw [mean, integral_toReal hE.aemeasurable (ae_lt_top hE (lintegral_incEis_lt_top hh).ne), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  rfl

/-- **The Eisenstein part in lower integrals is the Eisenstein part in Bochner integrals.** -/
theorem eisensteinPart_iff_R : EisensteinPart ↔ EisensteinPartR := by
  have key : ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
      ∀ h : ℝ → ℝ, TestProfile h →
        (Tendsto (fun j => ∫⁻ z in tile, ‖ψ j z‖ₑ ^ 2 * incEis (fun y => ENNReal.ofReal (h y)) z) atTop
          (𝓝 (((volume : Measure ℍ) tile)⁻¹ * ∫⁻ z in tile, incEis (fun y => ENNReal.ofReal (h y)) z)) ↔
        Tendsto (fun j => ∫ z in tile, (incEis (fun y => ENNReal.ofReal (h y)) z).toReal * ‖ψ j z‖ ^ 2) atTop
          (𝓝 (mean fun z => (incEis (fun y => ENNReal.ofReal (h y)) z).toReal))) := by
    intro b ψ s lam hb h hh
    simp only [integral_incEis_wave (hb _).wave hh, mean_incEis hh]
    exact (ENNReal.tendsto_toReal_iff (fun j => (lintegral_wave_incEis_lt_top (hb j).wave hh).ne)
      (ENNReal.mul_ne_top inv_volume_tile_ne_top (lintegral_incEis_lt_top hh).ne)).symm
  exact ⟨fun hE b ψ s lam hb h hh => (key b ψ s lam hb h hh).1 (hE b ψ s lam hb h hh),
    fun hR b ψ s lam hb h hh => (key b ψ s lam hb h hh).2 (hR b ψ s lam hb h hh)⟩

/-- **The Bochner form of the Eisenstein part is the statement on the coefficients.** -/
theorem eisensteinPartR_iff_coeff : EisensteinPartR ↔ EisensteinCoeff :=
  eisensteinPart_iff_R.symm.trans eisensteinPart_iff_coeff

/-! ## 4. What the arithmetic gives uniformly in the wave -/

/-- **The bound from `arith_bound`, uniform in `j`**: for a measurable profile `h ≤ M` vanishing up to height `Y ≥ 1`,
`∫_0^∞ y^{−2} h(y) ∑_n |a_n^{(j)}(y)|² dy ≤ 2 M · 2³² Y^{−1/4}` for every wave of a basis. -/
theorem eis_coeff_le {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}
    (hb : IsWaveBasis b ψ s lam) (j : ℕ) {h : ℝ → ℝ} (hm : Measurable h) {M Y : ℝ} (hM : ∀ y, h y ≤ M)
    (hY : 1 ≤ Y) (hz : ∀ y, y ≤ Y → h y = 0) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (h y) * ∑' n : ℤ, ‖fc (slice (ψ j) y) n‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * M * (2 ^ 32 * Y ^ (-(1 / 4 : ℝ)))) := by
  have hw := (hb j).wave
  have hM0 : 0 ≤ M := by have := hM 0; rwa [hz 0 (by linarith)] at this
  have hH : Measurable fun y => ENNReal.ofReal (h y) := ENNReal.measurable_ofReal.comp hm
  have htile : ∫⁻ z in tile, ‖ψ j z‖ₑ ^ 2 = 1 := by
    have e := ofReal_integral_eq_lintegral_ofReal (integrableOn_sq hb j) (ae_of_all _ fun z => by positivity)
    rw [integral_sq hb j, ENNReal.ofReal_one] at e
    rw [e]
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hcusp := NoEscapeProof.cusp_le hw hY
  rw [htile, mul_one] at hcusp
  rw [← wave_incEis_unfold hw.smooth hw.inv hw.odd hH,
    lintegral_tile_incEis (measurable_wave_enorm hw) (norm_wave_W_enorm hw) hH]
  calc 2 * ∫⁻ w in halfStrip, ‖ψ j w‖ₑ ^ 2 * ENNReal.ofReal (h w.im)
      ≤ 2 * (ENNReal.ofReal M * ∫⁻ w in halfStrip ∩ {z : ℍ | Y < z.im}, ‖ψ j w‖ₑ ^ 2) := by
        gcongr
        exact lintegral_halfStrip_prof_le _ hM hz
    _ = 2 * (ENNReal.ofReal M * ∫⁻ w in tile ∩ {z : ℍ | Y < z.im}, ‖ψ j w‖ₑ ^ 2) := by
        rw [NoEscapeProof.tile_inter_eq hY]
    _ ≤ 2 * (ENNReal.ofReal M * ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ)))) := by gcongr
    _ = ENNReal.ofReal (2 * M * (2 ^ 32 * Y ^ (-(1 / 4 : ℝ)))) := by
        rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.TestProfile.bounds
#print axioms RH.GravityLaw.LimitsAreAreaProof.lintegral_incEis_lt_top
#print axioms RH.GravityLaw.LimitsAreAreaProof.lintegral_above_lt_top
#print axioms RH.GravityLaw.LimitsAreAreaProof.lintegral_wave_incEis_lt_top
#print axioms RH.GravityLaw.LimitsAreAreaProof.integral_incEis_wave
#print axioms RH.GravityLaw.LimitsAreAreaProof.mean_incEis
#print axioms RH.GravityLaw.LimitsAreAreaProof.eisensteinPart_iff_R
#print axioms RH.GravityLaw.LimitsAreAreaProof.eisensteinPartR_iff_coeff
#print axioms RH.GravityLaw.LimitsAreAreaProof.eis_coeff_le
