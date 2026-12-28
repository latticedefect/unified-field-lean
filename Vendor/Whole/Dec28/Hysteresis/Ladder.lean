import Vendor.Whole.Dec28.Hysteresis.DoubleWell
import Vendor.Whole.Nov16.HorizonWindow
import Vendor.Whole.Nov22.HeckeTouch.HawkingRungs
import Vendor.Whole.Dec14.GapSurvival.GapSurvival

/-!
# The hysteresis loop on the rungs, on the gauge side, and at level 167

Tom, 2026-12-28: "chase this historsis in other wireing areas". `DoubleWell.lean` gives the shape of the free energy of the hole of
`AdS_{d+1}`: two wells exactly above Ramanujan's bound, the hole's the higher below the trivial eigenvalue `q + 1`. This file puts
that band where the tree already has something.

**The window of the Riemann hypothesis is the band.** Rung `D` of the fold ladder has the temperature `2^(D/4) + 2^(1−D/4)` at the
place `2` (`RH.HorizonWindow.rungTemp`), which is the hole `ρ = 2^(D/4 − 1)` of `AdS₅` (`rungTemp_eq_hecke`).
* `rung_band`: for `D > 2` that hole is the large hole of its temperature, a well, and metastable exactly when `D < 4`.
* **`rh_iff_band_rungs`**: RH holds exactly when every rung `D > 2` whose hole is not the stable phase is definite. This is
  `RH.KerrComplexTime.rh_iff_corner` with the corner `2 < D ≤ 4` read as the band and its upper edge.

**The gauge side closes the loop.** In gravity thermal AdS never loses its well. In `N = 4` Yang–Mills on `S³` at weak coupling
(`RH.HawkingPage`), the confined phase is the minimum `u = 0` of the Landau potential `m u² − B u⁴` (`landau`), with `m` the mass
squared of the Polyakov loop.
* `confined_well_iff`: `u = 0` is a well exactly when `m > 0`.
* **`rung_confined_iff`**: on the rungs `m = √(D − 1)(4 − D)/2` (`RH.HawkingPage.polyakovMass_rung`), so the confined well dies at
  `D = 4`, the Hagedorn point, the line of the pole `σ = D/4 = 1`.
* **`ladder_loop`**: for `D > 2` both wells are there, the confined gauge theory and the rung's hole, exactly when `D < 4`. The band
  of the ladder is the corner where `rh_iff_corner` puts RH, its lower edge `D = 2` is the critical line `σ = ½`, where the hole's
  two horizons merge, and its upper edge `D = 4` is the pole `σ = 1`, where the confined well dies.
* `photon_rung`: at `D = 4` the two wells are level (`rungTemp 4 = q + 1`, the hole has `ρ = 1`) and the Polyakov loop is massless.
  At zero coupling the upper edge of the loop and the point of coexistence are one point. `RH.HawkingPage.transition_windows` has
  how a quartic coupling `B > 0` separates them: the transition at `m = B/4`, the large holes born at `m = B/2`.

**The Kerr ladder.** `RH.HawkingRungs` reads rung `D` as the `AdS₅` hole of radius `r = (D − 2)/2` (`tAdS_eq_hecke`, after
`RH.HawkingRungs.kap_eq_ads`). `kerr_ladder`: the rung is a well exactly when `D > 2 + √2`, the hottest rung of
`RH.HawkingRungs.kap_le`, and metastable exactly when also `D < 4`; the rungs `2 < D < 2 + √2` are barriers, exchanged with the
wells by the mirror `D − 2 ↦ 2/(D − 2)` of `RH.HawkingRungs.kap_dual` and `RH.HawkingRungs.ads_pair`.

**Level 167.** `cusp_one_well_167`: every cusp eigenvalue of the Brandt matrices `B₂(167)`, `B₃(167)` leaves one well in `AdS₅`
and in `AdS₄`, the two dimensions where `q` is a whole number (`RH.HorizonHecke.degree_int`), by the kernel-checked bounds
`RH.GapSurvival.ramanujan_two`, `ramanujan_three`. Level-free, `ramanujan_one_well` says the same of any `λ` with `|λ| ≤ 2√q`.

**What it teaches.** The band where a system can remember which phase it came from is bounded by the two numbers that bound the
spectral gap, and on the ladder by the critical line and the pole. Ramanujan's bound and the Riemann hypothesis are each the
statement that no wave sits inside the band: what is spectral lives at or below the edge where the hole's well is born, and the
only eigenvalue at the top is the trivial one, where the wells are level.

**Triviality check.** `rh_iff_band_rungs` is `rh_iff_corner` with `D ≤ 4` replaced by an equivalent condition; its content is
`DoubleWell.lean`'s, that this condition is the hole's well lying above thermal AdS. `ladder_loop` is short once
`polyakovMass_rung` and `window_is_strip` are in hand; what is not put in is that the gauge theory's Hagedorn point and gravity's
point of coexistence are the same rung, and that the lower edge is the critical line.

What is not here: the coupling `B` of the theory on `S³` on the rungs; the motion through the loop.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Hysteresis

open Real Set Filter Topology RH.HorizonHecke RH.HorizonFreeEnergy

theorem offShell_hecke_pos_iff {d : ℝ} (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : 0 < offShell d (hecke d ρ) ρ ↔ ρ < 1 := by
  rw [offShell_hecke hd hρ, div_pos_iff_of_pos_right (dd_pos hd), freeEnergy_pos_iff hρ]

theorem offShell_hecke_nonneg_iff {d : ℝ} (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ offShell d (hecke d ρ) ρ ↔ ρ ≤ 1 := by
  rw [offShell_hecke hd hρ, ← freeEnergy_nonneg_iff hρ]
  constructor
  · intro h
    have := mul_nonneg h (dd_pos hd).le
    rwa [div_mul_cancel₀ _ (dd_pos hd).ne'] at this
  · intro h
    exact div_nonneg h (dd_pos hd).le

/-! ## 1. The window of the Riemann hypothesis is the band -/

/-- Rung `D`'s temperature at the place `2` is the hole `ρ = 2^(D/4 − 1)` of `AdS₅`. -/
theorem rungTemp_eq_hecke (D : ℝ) : RH.HorizonWindow.rungTemp D = hecke 4 ((2 : ℝ) ^ (D / 4 - 1)) := by
  have h := hecke_spectral (d := 4) (by norm_num) (D / 4)
  rw [degree_four] at h
  rw [h]
  rfl

/-- **For `D > 2` the rung's hole is a well, metastable exactly when `D < 4`.** -/
theorem rung_band {D : ℝ} (hD : 2 < D) :
    large 4 (RH.HorizonWindow.rungTemp D) = (2 : ℝ) ^ (D / 4 - 1) ∧
      IsLocalMin (offShell 4 (RH.HorizonWindow.rungTemp D)) ((2 : ℝ) ^ (D / 4 - 1)) ∧
      (0 < offShell 4 (RH.HorizonWindow.rungTemp D) ((2 : ℝ) ^ (D / 4 - 1)) ↔ D < 4) := by
  have h := window_is_strip (d := 4) (by norm_num) (s := D / 4) (by linarith)
  rw [degree_four] at h
  exact ⟨h.1, h.2.1, h.2.2.trans ⟨fun h1 => by linarith, fun h1 => by linarith⟩⟩

/-- **RH is: no zero in the band.** RH holds exactly when every rung `D > 2` whose `AdS₅` hole is not the stable phase is
definite. -/
theorem rh_iff_band_rungs :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → 0 ≤ offShell 4 (RH.HorizonWindow.rungTemp D) ((2 : ℝ) ^ (D / 4 - 1)) →
      RH.FoldOrbits.RungDefinite D := by
  rw [RH.KerrComplexTime.rh_iff_corner]
  refine forall_congr' fun D => imp_congr_right fun hD => imp_congr_left ?_
  have hρ : (0 : ℝ) < 2 ^ (D / 4 - 1) := by positivity
  rw [rungTemp_eq_hecke, offShell_hecke_nonneg_iff (by norm_num) hρ]
  constructor
  · intro h
    exact rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  · intro h
    by_contra h1
    push Not at h1
    linarith [one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < D / 4 - 1)]

/-! ## 2. The gauge side closes the loop -/

/-- The Landau potential of the theory on `S³` below the gap, `m u² − B u⁴` (`RH.HawkingPage.landau_barrier`). -/
def landau (m B u : ℝ) : ℝ := m * u ^ 2 - B * u ^ 4

/-- **The confined phase is a well exactly while the Polyakov loop is massive.** -/
theorem confined_well_iff {m B : ℝ} (hB : 0 < B) : IsLocalMin (landau m B) 0 ↔ 0 < m := by
  constructor
  · intro h
    by_contra hm
    push Not at hm
    have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℝ), landau m B 0 ≤ landau m B u := h.filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hu, hu0⟩ := (h1.and self_mem_nhdsWithin).exists
    have hu0' : u ≠ 0 := hu0
    have h4 : 0 < u ^ 4 := Even.pow_pos (by decide) hu0'
    have h2 : m * u ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg u)
    simp only [landau] at hu
    nlinarith [mul_pos hB h4]
  · intro hm
    have ht : Tendsto (fun u : ℝ => B * u ^ 2) (𝓝 0) (𝓝 0) := by
      have := ((continuous_pow 2).const_mul B).tendsto (0 : ℝ)
      simpa using this
    filter_upwards [ht.eventually (gt_mem_nhds hm)] with u hu
    simp only [landau]
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 hu.le)]

/-- **On the rungs the confined well dies at the photon rung `D = 4`**, the line of the pole `σ = D/4 = 1`. -/
theorem rung_confined_iff {D B : ℝ} (hD : 2 < D) (hB : 0 < B) :
    IsLocalMin (landau (1 - RH.HawkingPage.z (RH.HawkingPage.yRung D)) B) 0 ↔ D < 4 := by
  rw [confined_well_iff hB, RH.HawkingPage.polyakovMass_rung hD]
  have hs : 0 < √(D - 1) := sqrt_pos.2 (by linarith)
  constructor
  · intro h
    by_contra h1
    push Not at h1
    have := mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith : 4 - D ≤ 0)
    linarith
  · intro h
    exact div_pos (mul_pos hs (by linarith)) two_pos

/-- **The loop on the ladder**: for `D > 2` the confined gauge theory and the rung's `AdS₅` hole are both wells exactly when
`D < 4`: the corner of `RH.KerrComplexTime.rh_iff_corner`. -/
theorem ladder_loop {D B : ℝ} (hD : 2 < D) (hB : 0 < B) :
    IsLocalMin (landau (1 - RH.HawkingPage.z (RH.HawkingPage.yRung D)) B) 0 ∧
        IsLocalMin (offShell 4 (RH.HorizonWindow.rungTemp D)) ((2 : ℝ) ^ (D / 4 - 1)) ↔ D < 4 := by
  rw [rung_confined_iff hD hB]
  exact ⟨fun h => h.1, fun h => ⟨h, (rung_band hD).2.1⟩⟩

/-- **At the photon rung the wells are level and the Polyakov loop is massless.** -/
theorem photon_rung :
    RH.HorizonWindow.rungTemp 4 = degree 4 + 1 ∧ large 4 (RH.HorizonWindow.rungTemp 4) = 1 ∧
      offShell 4 (RH.HorizonWindow.rungTemp 4) 1 = 0 ∧ 1 - RH.HawkingPage.z (RH.HawkingPage.yRung 4) = 0 := by
  have h3 : RH.HorizonWindow.rungTemp 4 = degree 4 + 1 := by
    rw [RH.HorizonWindow.rungTemp_four, degree_four]; norm_num
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [h3]; exact large_photon (by norm_num)
  · rw [h3]; exact (offShell_photon_eq_zero_iff (by norm_num) one_pos).2 rfl
  · rw [RH.HawkingPage.polyakovMass_rung (by norm_num)]; ring

/-! ## 3. The Kerr ladder -/

/-- The `AdS₅` temperature of `RH.HawkingRungs` in the Hecke units: `T(r) = λ/(2π)`. -/
theorem tAdS_eq_hecke {r : ℝ} (hr : r ≠ 0) : RH.HawkingRungs.tAdS r = hecke 4 r / (2 * π) := by
  rw [RH.HawkingRungs.tAdS, hecke_ads5 hr]
  field_simp

/-- **The Kerr ladder's holes**: rung `D > 2` is the `AdS₅` hole of radius `(D − 2)/2`. It is a well exactly when `D > 2 + √2`, the
hottest rung, and metastable exactly when `D < 4`. -/
theorem kerr_ladder {D : ℝ} (hD : 2 < D) :
    (IsLocalMin (offShell 4 (hecke 4 ((D - 2) / 2))) ((D - 2) / 2) ↔ 2 + √2 < D) ∧
      (0 < offShell 4 (hecke 4 ((D - 2) / 2)) ((D - 2) / 2) ↔ D < 4) := by
  have hr : 0 < (D - 2) / 2 := by linarith
  have h2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs := sqrt_nonneg (2 : ℝ)
  rw [isLocalMin_iff (by norm_num) hr, degree_four, offShell_hecke_pos_iff (by norm_num) hr]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · by_contra h1
    push Not at h1
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - 2) (by linarith : 0 ≤ 2 + √2 - D),
      mul_nonneg hs (by linarith : 0 ≤ 2 + √2 - D)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < D - 2 - √2) (by linarith : 0 < D - 2 + √2)]

/-! ## 4. Level 167 -/

/-- **No cusp form of level 167 holds a metastable hole**: every cusp eigenvalue of `B₂(167)` leaves one well in `AdS₅`, and every
one of `B₃(167)` one well in `AdS₄`. -/
theorem cusp_one_well_167 {v : Fin 15 → ℝ} {lam : ℝ} :
    (RH.GapSurvival.IsCuspEigen RH.Thesis.Framework.Brandt.B167 v lam → ¬∃ ρ, 0 < ρ ∧ IsLocalMin (offShell 4 lam) ρ) ∧
      (RH.GapSurvival.IsCuspEigen RH.Thesis.Framework.Brandt.B3_167 v lam →
        ¬∃ ρ, 0 < ρ ∧ IsLocalMin (offShell 3 lam) ρ) := by
  refine ⟨fun h => ramanujan_one_well (d := 4) (by norm_num) ?_, fun h => ramanujan_one_well (d := 3) (by norm_num) ?_⟩
  · rw [degree_four]; exact RH.GapSurvival.ramanujan_two h
  · rw [degree_three]; exact RH.GapSurvival.ramanujan_three h

end RH.Hysteresis
