import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.MeasurePos

/-!
# Unitary-Gauge Reduction of 3D London-Limit Georgi–Glashow (`UnitaryGauge.lean`)

**Status:** `[UNREFEREED — solo-driver mode]`
(`T7-2` / `wf_t6_t7` unitary-gauge reduction, `< 240` lines, no open goals, custom axioms or native evaluation,
`clay_complete = false`, `0` Clay seams `PROVED`).

Reduces finite-volume `GGLondonModel` partition functions and gauge-invariant expectations from
`ggBaseMeasure L` on `GGConfig L` to pure link Haar integration `ggLinkMeasure L` in unitary gauge
`Φ ≡ iPauli3`:
1. `unitaryGGConfig` & `ggLinkMeasure`: unitary-gauge embedding `U ↦ (U, fun _ => iPauli3)` and
   product `SU(2)` Haar measure `Measure.pi (fun _ : Link3 L => sunHaar 2)`.
2. `ggGaugeAct_inv_tracelessOrbit`: local gauge transformation `x ↦ (V x)⁻¹` rotates
   `(U, fun x => tracelessOrbitMap (V x))` to `unitaryGGConfig` on gauge-transformed links.
3. `measurePreserving_ggLinkGauge`: for every fixed `V : Site3 L → SUN 2`, the link gauge map
   `U ↦ (fun e => (V e.1)⁻¹ * U e * V (shiftSite e.1 e.2))` preserves `ggLinkMeasure L`
   (via `Measure.pi_eq` and left/right multiplication invariance of `sunHaar 2`).
4. `ggPartition_eq_unitary`, `ggExpect_eq_unitary`, & `unitary_temporalPlaq_hopf_eav`: exact
   unitary-gauge integral reductions via Fubini `integral_prod_symm` + `integral_map` +
   `ggBoltzmann_gaugeInvariant`, and link-level Hopf `EAV` temporal plaquette identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory
open scoped Real BigOperators

/-- Unitary-gauge embedding `U ↦ (U, fun _ => iPauli3)` into `GGConfig L`. -/
def unitaryGGConfig {L : ℕ} (U : Link3 L → SUN 2) : GGConfig L :=
  (U, fun _ => iPauli3)

/-- Continuity of the unitary-gauge configuration embedding `unitaryGGConfig`. -/
lemma unitaryGGConfig_continuous {L : ℕ} : Continuous (unitaryGGConfig (L := L)) := by
  unfold unitaryGGConfig
  exact continuous_id.prodMk continuous_const

/-- Product `SU(2)` Haar probability measure on spatial links `Link3 L → SUN 2`. -/
def ggLinkMeasure (L : ℕ) [NeZero L] : Measure (Link3 L → SUN 2) :=
  Measure.pi (fun _ : Link3 L => sunHaar 2)

instance instIsProbabilityMeasureGGLinkMeasure (L : ℕ) [NeZero L] :
    IsProbabilityMeasure (ggLinkMeasure L) := by
  unfold ggLinkMeasure
  infer_instance

/-- Product `SU(2)` Haar probability measure on lattice sites `Site3 L → SUN 2`. -/
def ggSiteMeasure (L : ℕ) [NeZero L] : Measure (Site3 L → SUN 2) :=
  Measure.pi (fun _ : Site3 L => sunHaar 2)

instance instIsProbabilityMeasureGGSiteMeasure (L : ℕ) [NeZero L] :
    IsProbabilityMeasure (ggSiteMeasure L) := by
  unfold ggSiteMeasure
  infer_instance

/-- Product `S²`-orbit probability measure on lattice sites `Site3 L → SUN 2`. -/
def ggOrbitMeasure (L : ℕ) [NeZero L] : Measure (Site3 L → SUN 2) :=
  Measure.pi (fun _ : Site3 L => Measure.map tracelessOrbitMap (sunHaar 2))

instance instIsProbabilityMeasureGGOrbitMeasure (L : ℕ) [NeZero L] :
    IsProbabilityMeasure (ggOrbitMeasure L) := by
  unfold ggOrbitMeasure
  have : IsProbabilityMeasure (Measure.map tracelessOrbitMap (sunHaar 2)) :=
    Measure.isProbabilityMeasure_map tracelessOrbitMap_continuous.measurable.aemeasurable
  infer_instance

/-- Applying the inverse local gauge transformation `x ↦ (V x)⁻¹` rotates any `S²`-orbit
holonomy configuration `(U, fun x => tracelessOrbitMap (V x))` to unitary gauge `Φ ≡ iPauli3`. -/
theorem ggGaugeAct_inv_tracelessOrbit {L : ℕ} (V : Site3 L → SUN 2) (U : Link3 L → SUN 2) :
    ggGaugeAct (fun x => (V x)⁻¹) (U, fun x => tracelessOrbitMap (V x)) =
      unitaryGGConfig (fun e => (V e.1)⁻¹ * U e * V (shiftSite e.1 e.2)) := by
  refine Prod.ext (funext fun e => ?_) (funext fun x => ?_)
  · dsimp [ggGaugeAct, unitaryGGConfig]
    group
  · dsimp [ggGaugeAct, tracelessOrbitMap, unitaryGGConfig]
    group

/-- For every fixed `V : Site3 L → SUN 2`, the link gauge transformation
`U ↦ (fun e => (V e.1)⁻¹ * U e * V (shiftSite e.1 e.2))` is `MeasurePreserving` on
`ggLinkMeasure L` (via `Measure.pi_eq` and bi-invariance of `sunHaar 2`). -/
theorem measurePreserving_ggLinkGauge {L : ℕ} [NeZero L] (V : Site3 L → SUN 2) :
    MeasurePreserving
      (fun (U : Link3 L → SUN 2) (e : Link3 L) => (V e.1)⁻¹ * U e * V (shiftSite e.1 e.2))
      (ggLinkMeasure L) (ggLinkMeasure L) := by
  unfold ggLinkMeasure
  have he : ∀ e : Link3 L, MeasurePreserving
      (fun u : SUN 2 => (V e.1)⁻¹ * u * V (shiftSite e.1 e.2)) (sunHaar 2) (sunHaar 2) :=
    fun e => (measurePreserving_mul_right (sunHaar 2) (V (shiftSite e.1 e.2))).comp
      (measurePreserving_mul_left (sunHaar 2) (V e.1)⁻¹)
  have hm : Measurable
      (fun (U : Link3 L → SUN 2) (e : Link3 L) => (V e.1)⁻¹ * U e * V (shiftSite e.1 e.2)) :=
    measurable_pi_iff.mpr fun e => (he e).measurable.comp (measurable_pi_apply e)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (U : Link3 L → SUN 2) (e : Link3 L) =>
        (V e.1)⁻¹ * U e * V (shiftSite e.1 e.2)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun e => (fun u : SUN 2 => (V e.1)⁻¹ * u * V (shiftSite e.1 e.2)) ⁻¹' s e := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ => ?_
  calc
    sunHaar 2 ((fun u : SUN 2 => (V e.1)⁻¹ * u * V (shiftSite e.1 e.2)) ⁻¹' s e)
      = Measure.map (fun u : SUN 2 => (V e.1)⁻¹ * u * V (shiftSite e.1 e.2))
          (sunHaar 2) (s e) := (Measure.map_apply (he e).measurable (hs e)).symm
    _ = sunHaar 2 (s e) := by rw [(he e).map_eq]

/-- Site-wise `S²` adjoint orbit map `V ↦ (fun x => tracelessOrbitMap (V x))` pushes
`ggSiteMeasure L` forward to `ggOrbitMeasure L` (via `Measure.pi_eq`). -/
theorem measurePreserving_siteTracelessOrbit (L : ℕ) [NeZero L] :
    MeasurePreserving (fun (V : Site3 L → SUN 2) (x : Site3 L) => tracelessOrbitMap (V x))
      (ggSiteMeasure L) (ggOrbitMeasure L) := by
  unfold ggSiteMeasure ggOrbitMeasure
  have : IsProbabilityMeasure (Measure.map tracelessOrbitMap (sunHaar 2)) :=
    Measure.isProbabilityMeasure_map tracelessOrbitMap_continuous.measurable.aemeasurable
  have hm : Measurable (fun (V : Site3 L → SUN 2) (x : Site3 L) => tracelessOrbitMap (V x)) :=
    measurable_pi_iff.mpr fun x =>
      tracelessOrbitMap_continuous.measurable.comp (measurable_pi_apply x)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (V : Site3 L → SUN 2) (x : Site3 L) => tracelessOrbitMap (V x)) ⁻¹'
        Set.univ.pi s =
      Set.univ.pi fun x => tracelessOrbitMap ⁻¹' s x := by
    ext V
    simp only [Set.mem_preimage, Set.mem_univ_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Measure.map_apply tracelessOrbitMap_continuous.measurable (hs x)]

private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hm : AEStronglyMeasurable g (Measure.map f μ) := by
    rw [hf.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map hf.measurable.aemeasurable hm, hf.map_eq]

private lemma villain_eq_zero_of_nonpos {b : ℝ} (hb : b ≤ 0) (θ : ℝ) : villain b θ = 0 := by
  unfold villain
  refine tsum_eq_zero_of_not_summable fun hsum => ?_
  have h1 : Summable (fun _ : ℤ => (1 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => zero_le_one) (fun k => by
      have hnn : 0 ≤ -(b / 2) * (θ + 2 * π * (k : ℝ)) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      simpa using Real.exp_le_exp.mpr hnn) hsum
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp h1)

private lemma ggBoltzmann_continuous_all (L : ℕ) [NeZero L] (b : ℝ) :
    Continuous (ggBoltzmann L b) := by
  rcases lt_or_ge 0 b with hb | hb
  · exact ggBoltzmann_continuous L hb
  · have hzero : (∏ _e : Link3 L, (0 : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ((0 : Site3 L), (0 : Fin 3))) rfl
    have hB : ggBoltzmann L b = fun _ => 0 := funext fun cfg => by
      unfold ggBoltzmann eavWeight
      simp only [villain_eq_zero_of_nonpos hb]
      rw [hzero, mul_zero]
    rw [hB]
    exact continuous_const

/-- Unitary-gauge integral reduction on `ggBaseMeasure L` for any continuous `ggGaugeAct`-invariant
observable `H : GGConfig L → ℝ`. -/
theorem integral_ggBaseMeasure_eq_unitary (L : ℕ) [NeZero L] {H : GGConfig L → ℝ}
    (hH_cont : Continuous H)
    (hH_inv : ∀ (g : Site3 L → SUN 2) (cfg : GGConfig L), H (ggGaugeAct g cfg) = H cfg) :
    ∫ cfg, H cfg ∂(ggBaseMeasure L) = ∫ U, H (unitaryGGConfig U) ∂(ggLinkMeasure L) := by
  have hInt : Integrable H ((ggLinkMeasure L).prod (ggOrbitMeasure L)) :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntUnit : Integrable (fun U : Link3 L → SUN 2 => H (unitaryGGConfig U))
      (ggLinkMeasure L) :=
    (hH_cont.comp unitaryGGConfig_continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    ∫ cfg, H cfg ∂(ggBaseMeasure L)
      = ∫ cfg, H cfg ∂((ggLinkMeasure L).prod (ggOrbitMeasure L)) := rfl
    _ = ∫ Φ, (∫ U, H (U, Φ) ∂(ggLinkMeasure L)) ∂(ggOrbitMeasure L) :=
        integral_prod_symm H hInt
    _ = ∫ V, (∫ U, H (U, fun x => tracelessOrbitMap (V x)) ∂(ggLinkMeasure L))
          ∂(ggSiteMeasure L) :=
        (integral_comp_of_measurePreserving (measurePreserving_siteTracelessOrbit L)
          hInt.integral_prod_right).symm
    _ = ∫ U, H (unitaryGGConfig U) ∂(ggLinkMeasure L) := by
        refine integral_eq_const (Filter.Eventually.of_forall fun V => ?_)
        have hGauge : (fun U : Link3 L → SUN 2 => H (U, fun x => tracelessOrbitMap (V x))) =
            fun U => H (unitaryGGConfig (fun e => (V e.1)⁻¹ * U e * V (shiftSite e.1 e.2))) := by
          funext U
          rw [← hH_inv (fun x => (V x)⁻¹) (U, fun x => tracelessOrbitMap (V x)),
            ggGaugeAct_inv_tracelessOrbit V U]
        rw [hGauge]
        exact integral_comp_of_measurePreserving (measurePreserving_ggLinkGauge V) hIntUnit

/-- **Unitary-Gauge Partition Function Reduction:** `ggPartition L b` equals the link-Haar integral
of `ggBoltzmann L b` restricted to unitary gauge `Φ ≡ iPauli3`. -/
theorem ggPartition_eq_unitary (L : ℕ) [NeZero L] (b : ℝ) :
    ggPartition L b = ∫ U, ggBoltzmann L b (unitaryGGConfig U) ∂(ggLinkMeasure L) :=
  integral_ggBaseMeasure_eq_unitary L (ggBoltzmann_continuous_all L b)
    (ggBoltzmann_gaugeInvariant b)

/-- **Unitary-Gauge Expectation Reduction (`0 < b`):** for every continuous gauge-invariant
`F : GGConfig L → ℝ`, `ggExpect L b F` reduces to the unitary-gauge link-Haar ratio. -/
theorem ggExpect_eq_unitary (L : ℕ) [NeZero L] {b : ℝ} (hb : 0 < b) (F : GGConfig L → ℝ)
    (hF_cont : Continuous F)
    (hF_inv : ∀ (g : Site3 L → SUN 2) (cfg : GGConfig L), F (ggGaugeAct g cfg) = F cfg) :
    ggExpect L b F =
      (∫ U, F (unitaryGGConfig U) * ggBoltzmann L b (unitaryGGConfig U) ∂(ggLinkMeasure L)) /
        (∫ U, ggBoltzmann L b (unitaryGGConfig U) ∂(ggLinkMeasure L)) := by
  unfold ggExpect
  rw [ggPartition_eq_unitary L b]
  congr 1
  exact integral_ggBaseMeasure_eq_unitary L (hF_cont.mul (ggBoltzmann_continuous L hb))
    fun g cfg => by rw [hF_inv g cfg, ggBoltzmann_gaugeInvariant b g cfg]

/-- **Unitary-Gauge Hopf Temporal Plaquette Weight:** on any link `e` with `U e = hopf a η ζ`,
the unitary-gauge temporal `EAV` weight equals `villain b (arccos (cos (2 η)))`. -/
theorem unitary_temporalPlaq_hopf_eav {L : ℕ} (b : ℝ) (U : Link3 L → SUN 2) (e : Link3 L)
    {a η ζ : ℝ} (hU : U e = hopf a η ζ) :
    eavWeight b (temporalPlaq U (fun _ => iPauli3) e.1 e.2) =
      villain b (Real.arccos (Real.cos (2 * η))) := by
  rcases e with ⟨x, μ⟩
  have htemp : temporalPlaq U (fun _ => iPauli3) (x, μ).1 (x, μ).2 =
      hopf a η ζ * iPauli3 * (hopf a η ζ)⁻¹ * iPauli3⁻¹ := by
    change U (x, μ) * iPauli3 * (U (x, μ))⁻¹ * iPauli3⁻¹ = _
    rw [hU]
  unfold eavWeight classAngle
  rw [htemp, unitary_temporalPlaq_halfReTr]

end YMCentre.Compactified
