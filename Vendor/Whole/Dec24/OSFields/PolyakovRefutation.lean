import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.MeasurePos
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.HopfHaar
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.WeylClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# `LatticePolyakovGap1` is false

* `sunHaar_equator`: the equator `{U | ½ Re tr U = 0}` of `SU(2)` has Haar measure `0` (in Hopf coordinates it is
  `cos a = 0`).
* `polyakov L U`: the ordered product of the `L` links of the `0`-axis through the origin of `(ℤ/L)³`, a Polyakov loop.
  `halfReTr_polyakov_gauge`: `½ Re tr` of it is gauge invariant. `polyakov_mulSingle`: left multiplication of the first
  link by `v` multiplies it by `v`, so its law under product Haar is left invariant, hence a multiple of Haar
  (`linkHaar_polyakov_equator`: it sits on the equator with probability `0`).
* `flipCfg`: multiplication of every link of direction `0` by the centre `-1`. It keeps `ggBaseMeasure` and
  `ggBoltzmann` (each plaquette has `0` or `2` such links, and `-1` is central), and for odd `L` it negates the Polyakov
  loop (`halfReTr_polyakov_flip`).
* `polySign L`: `+1` where `½ Re tr (polyakov L) ≥ 0`, `-1` elsewhere. Gauge invariant, square `1`, and for odd `L` its
  Georgi–Glashow mean is `0` (`ggExpect_polySign`), so `ggConn L b (polySign L) (polySign L) = 1` (`ggConn_polySign`).
* `polySignObs`, `partnerObs`: `LocalGaugeInvObs` built from `polySign`; `partnerObs` at `L` is `polySign L` shifted back
  by the antipode `antipode L`, so `shiftObs (antipode L) partnerObs = polySign L` (`shiftObs_partner`), while
  `torusDist3 L 0 (antipode L) = 3 ⌊L/2⌋` (`torusDist3_antipode`).
* `not_latticePolyakovGap1`: the connected correlator of the pair is `1` at every odd `L ≥ 5`, and
  `K e^{-ε · 3 ⌊L/2⌋} → 0`, so no `K` works.

Why it is here: `LatticePolyakovGap1` is the Polyakov-gap statement of the 3D Georgi–Glashow London model, the
compactified route to the Yang–Mills gap. Its negation, on the model's own objects, shows that a decay statement for
this model has to restrict the observables: the counterexample uses only that `LocalGaugeInvObs.eval` may depend on `L`
with no locality tied to `radius`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OSFields

open StatementsV3 MeasureTheory Set Filter YMCentre.Compactified
open scoped ENNReal NNReal Real

/-! ## The equator of `SU(2)` is Haar-null -/

theorem volume_cos_eq_zero : volume {a : ℝ | Real.cos a = 0} = 0 := by
  apply Set.Countable.measure_zero
  have hsub : {a : ℝ | Real.cos a = 0} ⊆ Set.range (fun k : ℤ => (2 * (k : ℝ) + 1) * π / 2) := by
    intro a ha
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp ha
    exact ⟨k, hk.symm⟩
  exact (Set.countable_range _).mono hsub

theorem measurableSet_equator : MeasurableSet {U : SUN 2 | halfReTr U = 0} :=
  (isClosed_eq YMCentre.Toy2D.continuous_halfReTr continuous_const).measurableSet

theorem hopfMeasure_equator : hopfMeasure {U : SUN 2 | halfReTr U = 0} = 0 := by
  rw [hopfMeasure, Measure.map_apply measurable_hopfParam measurableSet_equator]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurable_hopfParam measurableSet_equator)]
  apply measure_mono_null (t := ({a : ℝ | Real.cos a = 0} ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))
  · rintro x ⟨hx, hbox⟩
    simp only [mem_preimage, Set.mem_ofPred_eq, hopfParam] at hx
    rw [YMCentre.Toy2D.halfReTr_hopf] at hx
    have hη : 0 < Real.cos x.2 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hbox.2.1, Real.pi_pos], hbox.2.2⟩
    exact ⟨⟨(mul_eq_zero.mp hx).resolve_right hη.ne', trivial⟩, trivial⟩
  · rw [show (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume from rfl, Measure.prod_prod,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, volume_cos_eq_zero]
    simp

/-- **The equator `½ Re tr U = 0` of `SU(2)` is Haar-null.** -/
theorem sunHaar_equator : sunHaar 2 {U : SUN 2 | halfReTr U = 0} = 0 := by
  have hc : Measure.haarScalarFactor hopfMeasure (sunHaar 2) ≠ 0 := by
    intro h0
    have e := hopfMeasure_eq_smul_sunHaar
    rw [h0, zero_smul] at e
    have h := integral_hopfMeasure (fun _ => (1 : ℝ)) continuous_const
    rw [hopfIntegral_const, e, integral_zero_measure] at h
    have : (0 : ℝ) < 2 * π ^ 2 * 1 := by positivity
    linarith
  have h := hopfMeasure_equator
  rw [hopfMeasure_eq_smul_sunHaar, Measure.smul_apply] at h
  exact (smul_eq_zero.mp h).resolve_left hc

/-! ## The centre `-1` -/

/-- The centre element `-1 ∈ SU(2)`. -/
def zc : SUN 2 := ⟨-1, by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨by rw [Matrix.mem_unitaryGroup_iff]; simp, by simp [Matrix.det_neg]⟩⟩

theorem coe_zc : ((zc : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl

theorem zc_comm (A : SUN 2) : zc * A = A * zc := by
  apply Subtype.ext
  rw [coe_mul_SUN, coe_mul_SUN, coe_zc, neg_one_mul, mul_neg_one]

theorem zc_mul_zc : zc * zc = 1 := by
  apply Subtype.ext
  rw [coe_mul_SUN, coe_zc, coe_one_SUN]
  simp

theorem halfReTr_zc_mul (A : SUN 2) : halfReTr (zc * A) = -halfReTr A := by
  unfold halfReTr
  rw [coe_mul_SUN, coe_zc, neg_one_mul, Matrix.trace_neg, Complex.neg_re]
  ring

theorem zc_pow_odd {n : ℕ} (hn : Odd n) : zc ^ n = zc := by
  obtain ⟨m, rfl⟩ := hn
  rw [pow_succ, pow_mul, sq, zc_mul_zc, one_pow, one_mul]

/-! ## The centre flip of the links of direction `0` -/

/-- `-1` on the direction `0`, `1` on the others. -/
def flipVal (μ : Fin 3) : SUN 2 := if μ = 0 then zc else 1

theorem flipVal_comm (μ : Fin 3) (A : SUN 2) : flipVal μ * A = A * flipVal μ := by
  unfold flipVal
  split_ifs
  · exact zc_comm A
  · simp

/-- Every link of direction `0` multiplied by `-1`. -/
def flipLinks {L : ℕ} (U : Link3 L → SUN 2) : Link3 L → SUN 2 := fun e => flipVal e.2 * U e

/-- The centre flip on `GGConfig L`; the site field is unchanged. -/
def flipCfg {L : ℕ} (cfg : GGConfig L) : GGConfig L := (flipLinks cfg.1, cfg.2)

lemma central_left {G : Type*} [Group G] (s a b c d : G) (hs : ∀ x : G, s * x = x * s) :
    (s * a) * b * (s * c)⁻¹ * d = a * b * c⁻¹ * d := by
  calc (s * a) * b * (s * c)⁻¹ * d = (s * (a * b * c⁻¹)) * s⁻¹ * d := by group
    _ = ((a * b * c⁻¹) * s) * s⁻¹ * d := by rw [hs]
    _ = a * b * c⁻¹ * d := by group

lemma central_right {G : Type*} [Group G] (t a b c d : G) (ht : ∀ x : G, t * x = x * t) :
    a * (t * b) * c * (t * d)⁻¹ = a * b * c * d⁻¹ := by
  calc a * (t * b) * c * (t * d)⁻¹ = a * (t * (b * c * d⁻¹)) * t⁻¹ := by group
    _ = a * ((b * c * d⁻¹) * t) * t⁻¹ := by rw [ht]
    _ = a * b * c * d⁻¹ := by group

theorem spatialPlaq_flip {L : ℕ} (U : Link3 L → SUN 2) (x : Site3 L) (j k : Fin 3) :
    spatialPlaq (flipLinks U) x j k = spatialPlaq U x j k := by
  simp only [spatialPlaq, flipLinks]
  rw [central_left _ _ _ _ _ (flipVal_comm j), central_right _ _ _ _ _ (flipVal_comm k)]

theorem temporalPlaq_flip {L : ℕ} (U : Link3 L → SUN 2) (Φ : Site3 L → SUN 2) (x : Site3 L) (μ : Fin 3) :
    temporalPlaq (flipLinks U) Φ x μ = temporalPlaq U Φ x μ := by
  simp only [temporalPlaq, flipLinks]
  rw [central_left _ _ _ _ _ (flipVal_comm μ)]

/-- The Georgi–Glashow Boltzmann weight does not see the centre flip. -/
theorem ggBoltzmann_flip (L : ℕ) [NeZero L] (b : ℝ) (cfg : GGConfig L) :
    ggBoltzmann L b (flipCfg cfg) = ggBoltzmann L b cfg := by
  have hplane : ∀ (x : Site3 L) (p : Fin 3),
      spatialPlaqPlane (flipLinks cfg.1) x p = spatialPlaqPlane cfg.1 x p := by
    intro x p
    rcases p with ⟨_ | _ | _ | n, hp⟩
    · exact spatialPlaq_flip _ x 0 1
    · exact spatialPlaq_flip _ x 0 2
    · exact spatialPlaq_flip _ x 1 2
    · omega
  unfold ggBoltzmann flipCfg
  simp only [hplane, temporalPlaq_flip]

/-- The centre flip as a measurable equivalence. -/
def flipEquiv (L : ℕ) : GGConfig L ≃ᵐ GGConfig L :=
  MeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrRight fun e : Link3 L => MeasurableEquiv.mulLeft (flipVal e.2))
    (MeasurableEquiv.refl _)

theorem flipEquiv_apply (L : ℕ) (cfg : GGConfig L) : flipEquiv L cfg = flipCfg cfg := rfl

instance instIsProbabilityMeasureOrbit : IsProbabilityMeasure (Measure.map tracelessOrbitMap (sunHaar 2)) :=
  Measure.isProbabilityMeasure_map tracelessOrbitMap_continuous.measurable.aemeasurable

theorem measurePreserving_flip (L : ℕ) [NeZero L] :
    MeasurePreserving (flipCfg (L := L)) (ggBaseMeasure L) (ggBaseMeasure L) := by
  have h1 : MeasurePreserving (flipLinks (L := L)) (Measure.pi fun _ : Link3 L => sunHaar 2)
      (Measure.pi fun _ : Link3 L => sunHaar 2) :=
    measurePreserving_pi _ _ fun e => measurePreserving_mul_left (sunHaar 2) (flipVal e.2)
  exact h1.prod (MeasurePreserving.id _)

/-! ## The Polyakov loop along the `0`-axis -/

/-- The site `n e_0` of `(ℤ/L)³`. -/
def axisSite (L n : ℕ) : Site3 L := Pi.single 0 (n : ZMod L)

/-- The ordered product of the first `n` links of the `0`-axis through the origin. -/
def polyW {L : ℕ} (U : Link3 L → SUN 2) : ℕ → SUN 2
  | 0 => 1
  | n + 1 => polyW U n * U (axisSite L n, 0)

theorem polyW_succ {L : ℕ} (U : Link3 L → SUN 2) (n : ℕ) :
    polyW U (n + 1) = polyW U n * U (axisSite L n, 0) := rfl

/-- The Polyakov loop: the ordered product of the `L` links of the `0`-axis through the origin. -/
def polyakov (L : ℕ) (U : Link3 L → SUN 2) : SUN 2 := polyW U L

theorem shiftSite_axisSite (L n : ℕ) : shiftSite (axisSite L n) 0 = axisSite L (n + 1) := by
  simp only [shiftSite, axisSite, Nat.cast_succ, Pi.single_add]

theorem axisSite_self (L : ℕ) : axisSite L L = axisSite L 0 := by
  simp [axisSite]

theorem axisSite_ne {L k : ℕ} (hk : 0 < k) (hkL : k < L) : axisSite L k ≠ axisSite L 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [axisSite, Pi.single_eq_same, Nat.cast_zero] at h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact absurd (Nat.le_of_dvd hk h0) (by omega)

theorem polyW_gauge {L : ℕ} (g : Site3 L → SUN 2) (cfg : GGConfig L) (n : ℕ) :
    polyW (ggGaugeAct g cfg).1 n = g (axisSite L 0) * polyW cfg.1 n * (g (axisSite L n))⁻¹ := by
  induction n with
  | zero => simp [polyW]
  | succ n ih =>
    rw [polyW_succ, polyW_succ, ih]
    simp only [ggGaugeAct, shiftSite_axisSite]
    group

theorem halfReTr_polyakov_gauge {L : ℕ} (g : Site3 L → SUN 2) (cfg : GGConfig L) :
    halfReTr (polyakov L (ggGaugeAct g cfg).1) = halfReTr (polyakov L cfg.1) := by
  rw [polyakov, polyW_gauge, axisSite_self]
  exact halfReTr_conj _ _

theorem polyW_flip {L : ℕ} (U : Link3 L → SUN 2) (n : ℕ) : polyW (flipLinks U) n = zc ^ n * polyW U n := by
  induction n with
  | zero => simp [polyW]
  | succ n ih =>
    rw [polyW_succ, polyW_succ, ih, pow_succ]
    simp only [flipLinks, flipVal, ↓reduceIte, mul_assoc]
    rw [← mul_assoc zc (polyW U n), zc_comm (polyW U n), mul_assoc]

theorem halfReTr_polyakov_flip {L : ℕ} (hL : Odd L) (U : Link3 L → SUN 2) :
    halfReTr (polyakov L (flipLinks U)) = -halfReTr (polyakov L U) := by
  rw [polyakov, polyW_flip, zc_pow_odd hL, halfReTr_zc_mul, polyakov]

theorem polyW_mulSingle {L : ℕ} (v : SUN 2) (U : Link3 L → SUN 2) :
    ∀ n : ℕ, n + 1 ≤ L →
      polyW (Pi.mulSingle (axisSite L 0, (0 : Fin 3)) v * U) (n + 1) = v * polyW U (n + 1) := by
  intro n
  induction n with
  | zero => intro _; simp [polyW, Pi.mulSingle_eq_same]
  | succ n ih =>
    intro hn
    have hne : (axisSite L (n + 1), (0 : Fin 3)) ≠ (axisSite L 0, 0) := fun h =>
      axisSite_ne (by omega) (by omega) (congrArg Prod.fst h)
    rw [polyW_succ, ih (by omega), Pi.mul_apply, Pi.mulSingle_eq_of_ne hne, one_mul, polyW_succ U (n + 1),
      mul_assoc]

theorem polyakov_mulSingle {L : ℕ} [NeZero L] (v : SUN 2) (U : Link3 L → SUN 2) :
    polyakov L (Pi.mulSingle (axisSite L 0, (0 : Fin 3)) v * U) = v * polyakov L U := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have h := polyW_mulSingle v U (L - 1) (by omega)
  rwa [Nat.sub_add_cancel hL] at h

theorem continuous_polyW {L : ℕ} (n : ℕ) : Continuous fun U : Link3 L → SUN 2 => polyW U n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

theorem measurable_polyakov (L : ℕ) [NeZero L] : Measurable (polyakov L) :=
  (continuous_polyW L).measurable

/-- The law of the Polyakov loop under product Haar is left invariant. -/
theorem map_polyakov_mul_left (L : ℕ) [NeZero L] (v : SUN 2) :
    Measure.map (v * ·) (Measure.map (polyakov L) (Measure.pi fun _ : Link3 L => sunHaar 2)) =
      Measure.map (polyakov L) (Measure.pi fun _ : Link3 L => sunHaar 2) := by
  have hm : MeasurePreserving (fun U : Link3 L → SUN 2 => Pi.mulSingle (axisSite L 0, (0 : Fin 3)) v * U)
      (Measure.pi fun _ : Link3 L => sunHaar 2) (Measure.pi fun _ : Link3 L => sunHaar 2) :=
    measurePreserving_pi _ _ fun e => measurePreserving_mul_left (sunHaar 2) _
  rw [Measure.map_map (measurable_const_mul v) (measurable_polyakov L)]
  have hcomp : (v * ·) ∘ polyakov L =
      polyakov L ∘ (fun U : Link3 L → SUN 2 => Pi.mulSingle (axisSite L 0, (0 : Fin 3)) v * U) := by
    funext U
    simp only [Function.comp_apply, polyakov_mulSingle]
  rw [hcomp, ← Measure.map_map (measurable_polyakov L) hm.measurable, hm.map_eq]

/-- **The Polyakov loop sits on the equator with probability `0`.** -/
theorem linkHaar_polyakov_equator (L : ℕ) [NeZero L] :
    (Measure.pi fun _ : Link3 L => sunHaar 2) {U | halfReTr (polyakov L U) = 0} = 0 := by
  have : Measure.IsMulLeftInvariant (Measure.map (polyakov L) (Measure.pi fun _ : Link3 L => sunHaar 2)) :=
    ⟨map_polyakov_mul_left L⟩
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace
    (Measure.map (polyakov L) (Measure.pi fun _ : Link3 L => sunHaar 2)) (sunHaar 2)
  have h0 : Measure.map (polyakov L) (Measure.pi fun _ : Link3 L => sunHaar 2)
      {A : SUN 2 | halfReTr A = 0} = 0 := by
    rw [h, Measure.smul_apply, sunHaar_equator, smul_zero]
  rwa [Measure.map_apply (measurable_polyakov L) measurableSet_equator] at h0

theorem ggBase_polyakov_equator (L : ℕ) [NeZero L] :
    ggBaseMeasure L {cfg | halfReTr (polyakov L cfg.1) = 0} = 0 := by
  have hset : {cfg : GGConfig L | halfReTr (polyakov L cfg.1) = 0} =
      {U | halfReTr (polyakov L U) = 0} ×ˢ (univ : Set (Site3 L → SUN 2)) := by
    ext cfg
    simp
  rw [hset, ggBaseMeasure, Measure.prod_prod, linkHaar_polyakov_equator, zero_mul]

/-! ## The sign of the Polyakov loop -/

/-- `+1` where `½ Re tr` of the Polyakov loop is `≥ 0`, `-1` elsewhere. -/
def polySign (L : ℕ) (cfg : GGConfig L) : ℝ := if 0 ≤ halfReTr (polyakov L cfg.1) then 1 else -1

theorem polySign_mul_self (L : ℕ) (cfg : GGConfig L) : polySign L cfg * polySign L cfg = 1 := by
  unfold polySign
  split_ifs <;> norm_num

theorem abs_polySign (L : ℕ) (cfg : GGConfig L) : |polySign L cfg| ≤ 1 := by
  unfold polySign
  split_ifs <;> norm_num

theorem polySign_gauge (L : ℕ) (g : Site3 L → SUN 2) (cfg : GGConfig L) :
    polySign L (ggGaugeAct g cfg) = polySign L cfg := by
  unfold polySign
  rw [halfReTr_polyakov_gauge]

theorem polySign_flip {L : ℕ} (hL : Odd L) (cfg : GGConfig L) (h : halfReTr (polyakov L cfg.1) ≠ 0) :
    polySign L (flipCfg cfg) = -polySign L cfg := by
  unfold polySign flipCfg
  rw [halfReTr_polyakov_flip hL]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [if_pos (by linarith), if_neg (by linarith)]
    norm_num
  · rw [if_neg (by linarith), if_pos h'.le]

/-- For odd `L` the Georgi–Glashow mean of the sign of the Polyakov loop is `0`. -/
theorem ggExpect_polySign (L : ℕ) [NeZero L] (hL : Odd L) (b : ℝ) : ggExpect L b (polySign L) = 0 := by
  unfold ggExpect
  have key := (measurePreserving_flip L).integral_comp' (f := flipEquiv L)
    (fun cfg => polySign L cfg * ggBoltzmann L b cfg)
  have hae : (fun cfg => polySign L (flipEquiv L cfg) * ggBoltzmann L b (flipEquiv L cfg)) =ᵐ[ggBaseMeasure L]
      fun cfg => -(polySign L cfg * ggBoltzmann L b cfg) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (ggBase_polyakov_equator L)] with cfg hcfg
    rw [flipEquiv_apply, ggBoltzmann_flip, polySign_flip hL cfg hcfg, neg_mul]
  rw [integral_congr_ae hae, integral_neg] at key
  have h0 : ∫ cfg, polySign L cfg * ggBoltzmann L b cfg ∂ggBaseMeasure L = 0 := by linarith
  rw [h0, zero_div]

/-- **For odd `L` the connected correlator of the sign of the Polyakov loop with itself is `1`.** -/
theorem ggConn_polySign (L : ℕ) [NeZero L] (hL : Odd L) {b : ℝ} (hb : 0 < b) :
    ggConn L b (polySign L) (polySign L) = 1 := by
  unfold ggConn
  rw [show (fun cfg => polySign L cfg * polySign L cfg) = fun _ => (1 : ℝ) from
      funext fun cfg => polySign_mul_self L cfg,
    ggExpect_const L hb, ggExpect_polySign L hL]
  ring

/-! ## The two observables and the refutation -/

/-- The sign of the Polyakov loop as a `LocalGaugeInvObs`. -/
def polySignObs : LocalGaugeInvObs where
  radius := 0
  bound := 1
  bound_nonneg := zero_le_one
  eval := polySign
  abs_le := abs_polySign
  gauge_inv := polySign_gauge

/-- The antipode `(-⌊L/2⌋, -⌊L/2⌋, -⌊L/2⌋)` of the origin of `(ℤ/L)³`. -/
def antipode (L : ℕ) : Site3 L := fun _ => -((L / 2 : ℕ) : ZMod L)

/-- `polySign L` shifted back by `antipode L`, at each `L`. -/
def partnerObs : LocalGaugeInvObs where
  radius := 0
  bound := 1
  bound_nonneg := zero_le_one
  eval := fun L cfg => shiftObs (-(antipode L)) polySignObs cfg
  abs_le := fun L _ => abs_polySign L _
  gauge_inv := fun _ g cfg => shiftObs_gauge_inv _ polySignObs g cfg

theorem shiftObs_partner (L : ℕ) (cfg : GGConfig L) :
    shiftObs (antipode L) partnerObs cfg = polySign L cfg := by
  show polySign L (shiftGGConfig (-(antipode L)) (shiftGGConfig (antipode L) cfg)) = polySign L cfg
  have hcancel : ∀ x : Site3 L, YMCentre.Compactified.addSite
      (YMCentre.Compactified.addSite x (-(antipode L))) (antipode L) = x := fun x => by
    funext i
    simp [YMCentre.Compactified.addSite]
  congr 1
  refine Prod.ext (funext fun e => ?_) (funext fun x => ?_)
  · simp only [shiftGGConfig, hcancel]
  · simp only [shiftGGConfig, hcancel]

theorem torusDist3_antipode (L : ℕ) [NeZero L] :
    torusDist3 L 0 (antipode L) = 3 * ((L / 2 : ℕ) : ℝ) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h : ∀ i : Fin 3, torusCoordDist L ((0 : Site3 L) i) (antipode L i) = L / 2 := by
    intro i
    simp only [torusCoordDist, antipode, Pi.zero_apply, zero_sub, neg_neg]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_self hL one_lt_two)]
    exact Nat.min_eq_left (by omega)
  unfold torusDist3
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **`LatticePolyakovGap1` is false.** -/
theorem not_latticePolyakovGap1 : ¬ LatticePolyakovGap1 := by
  rintro ⟨b₀, c, hb₀, -, h⟩
  obtain ⟨K, -, hK⟩ := h b₀ le_rfl polySignObs partnerObs
  have hεpos : 0 < Real.exp (-c * b₀) := Real.exp_pos _
  set ε := Real.exp (-c * b₀) with hε
  set M : ℕ := ⌈K / (3 * ε)⌉₊ + 2 with hM
  have : NeZero (2 * M + 1) := ⟨by omega⟩
  have hodd : Odd (2 * M + 1) := ⟨M, rfl⟩
  have hbound : |ggConn (2 * M + 1) b₀ (polySignObs.eval (2 * M + 1))
      (shiftObs (antipode (2 * M + 1)) partnerObs)| ≤
        K * Real.exp (-ε * torusDist3 (2 * M + 1) 0 (antipode (2 * M + 1))) :=
    hK (2 * M + 1) (by omega) (antipode (2 * M + 1))
  have hconn : ggConn (2 * M + 1) b₀ (polySignObs.eval (2 * M + 1))
      (shiftObs (antipode (2 * M + 1)) partnerObs) = 1 := by
    rw [show shiftObs (antipode (2 * M + 1)) partnerObs = polySign (2 * M + 1) from
      funext (shiftObs_partner _)]
    exact ggConn_polySign _ hodd hb₀
  have hdiv : (2 * M + 1) / 2 = M := by omega
  rw [hconn, torusDist3_antipode, hdiv, abs_one] at hbound
  have hMK : K < 3 * ε * M := by
    have h1 : K / (3 * ε) < M := by
      have := Nat.le_ceil (K / (3 * ε))
      rw [hM]
      push_cast
      linarith
    rwa [div_lt_iff₀ (by positivity), mul_comm] at h1
  have hexp : K < Real.exp (ε * (3 * M)) := by
    have := Real.add_one_le_exp (ε * (3 * M))
    nlinarith
  have hlt : K * Real.exp (-ε * (3 * (M : ℝ))) < 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hexp
  linarith

end RH.OSFields
