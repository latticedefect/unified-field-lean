import Vendor.Whole.Dec24.OpenaiLawBridge.Group
import Vendor.Whole.Dec23.TransferOperator.SlabWeight
import OpenaiYm.YM.Wilson.Law
import OpenaiYm.YM.Slice.Hamilton
import OpenaiYm.YM.Gauge.Lie
import OpenaiYm.PublicWilson

/-!
# The tree's 4D Wilson lattice is OpenAI's Wilson law at `SU(n + 1)`

The 4D lattice of `StatementsV3` (`latticeHaar`, `wilsonAction`, `wilsonPartitionFunction`, `wilsonExpectation`,
under `RH.TransferOperator`, `RH.OneBox` and `RH.CubeGlue`) against two Lean versions of the same law in OpenAI's
Yang–Mills submission: its internal `YM.Wilson` (`prior`, `energy`, `partition`, `law`, `moment`) and
its public specification `YangMills.wilsonLaw`, the measure in `WilsonFamily.finiteMoment`.

* `configEquiv n m`: the link configurations of the side-`m` torus are the submission's `Config (suGauge n) m`
  (uncurry the links, then `suEquiv` on each).
* `measurePreserving_configEquiv`: `latticeHaar` goes to `YM.Wilson.prior`.
* `energy_configEquiv`, `wilsonAction_eq`: `wilsonAction β = β · YM.Wilson.energy`, with no factor of `N`.
* `wilsonPartitionFunction_eq`, `wilsonExpectation_eq`: the partition function and the expectations are the
  submission's.
* `configEquiv_gauge`: a gauge transformation of the tree is the submission's `gauge`.
* `suGroup n`: `SU(n + 1)` as the public `YangMills.GaugeGroup`, with Lie algebra `(suGauge n).lie`.
* `gibbs`, `gibbs_preserving_law`, `gibbs_preserving`, `wilsonExpectation_eq_public`: the tree's Gibbs law at `β` is
  the submission's `YM.Wilson.law` at `β`, and the public `wilsonLaw` at `β` with Haar measure `(suGauge n).probHaar`.

Why it is here: it is the bridge between the tree's 4D lattice and OpenAI's lattice law, so a theorem on either side
is a theorem on the other.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenaiLawBridge

open MeasureTheory StatementsV3 YangMills.SpecialUnitary

/-! ## Two sums over pairs -/

/-- A sum over the pairs `i < j` of a finite linear order is the double sum over `i` and `j > i`. -/
theorem sum_pairs_lt {α M : Type*} [Fintype α] [LinearOrder α] [AddCommMonoid M] (f : α → α → M)
    [Fintype {p : α × α // p.1 < p.2}] :
    ∑ p : {p : α × α // p.1 < p.2}, f p.1.1 p.1.2 = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : α × α => p.1 < p.2) (by simp) (fun p => f p.1 p.2),
    Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

/-! ## The configurations -/

/-- **The tree's link configurations are the submission's**: uncurry, then `suEquiv` on every link. -/
def configEquiv (n : ℕ) (m : ℕ+) : LatticeConfig (n + 1) m ≃ᵐ YM.Wilson.Config (suGauge n) m :=
  (MeasurableEquiv.curry (LatticeSite m) (Fin 4) (SUN (n + 1))).symm.trans
    (MeasurableEquiv.arrowCongr' (Equiv.refl _) (suMeas n))

theorem configEquiv_apply (n : ℕ) (m : ℕ+) (U : LatticeConfig (n + 1) m) (x : LatticeSite m) (μ : Fin 4) :
    configEquiv n m U (x, μ) = suEquiv n (U x μ) := rfl

theorem configEquiv_symm_apply (n : ℕ) (m : ℕ+) (V : YM.Wilson.Config (suGauge n) m)
    (x : LatticeSite m) (μ : Fin 4) : (configEquiv n m).symm V x μ = (suEquiv n).symm (V (x, μ)) := rfl

/-- **`latticeHaar` is the submission's `prior`** under `configEquiv`. -/
theorem measurePreserving_configEquiv (n : ℕ) (m : ℕ+) :
    MeasurePreserving (configEquiv n m) (latticeHaar (n + 1) m) (YM.Wilson.prior (suGauge n) m) :=
  (measurePreserving_arrowCongr' (fun _ => sunHaar (n + 1)) (fun _ => (suGauge n).probHaar) (Equiv.refl _)
      (suMeas n) fun _ => measurePreserving_suMeas n).comp
    (MeasurePreserving.symm _ (RH.TransferOperator.measurePreserving_curry (sunHaar (n + 1))))

/-! ## The action -/

/-- **A plaquette of the submission's configuration is the tree's plaquette holonomy.** -/
theorem travel_square_configEquiv (n : ℕ) (m : ℕ+) (U : LatticeConfig (n + 1) m) (x : LatticeSite m)
    (i j : Fin 4) :
    YM.Lattice.travel (configEquiv n m U) x (YM.Lattice.square i j) = suEquiv n (plaquetteHolonomy U x i j) := by
  rw [YM.Slice.square_val]
  simp only [configEquiv_apply, plaquetteHolonomy, latticeShift, map_mul, map_inv, YM.Lattice.step]

/-- **The submission's energy is the sum of the tree's local Wilson densities.** -/
theorem energy_configEquiv (n : ℕ) (m : ℕ+) (U : LatticeConfig (n + 1) m) :
    YM.Wilson.energy (configEquiv n m U) = ∑ x, localWilsonDensity (n + 1) m U x := by
  unfold YM.Wilson.energy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold localWilsonDensity
  rw [← sum_pairs_lt (fun i j => 1 - (Matrix.trace (plaquetteHolonomy U x i j :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).re / ((n + 1 : ℕ) : ℝ))]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (suGauge n).price (YM.Lattice.travel (configEquiv n m U) x (YM.Lattice.square p.1.1 p.1.2)) = _
  rw [travel_square_configEquiv, price_suEquiv]

/-- **The tree's Wilson action is `β` times the submission's energy**, with no factor of `N`. -/
theorem wilsonAction_eq (n : ℕ) (m : ℕ+) (β : ℝ) (U : LatticeConfig (n + 1) m) :
    wilsonAction (n + 1) m β U = β * YM.Wilson.energy (configEquiv n m U) := by
  rw [energy_configEquiv]; rfl

/-- **The tree's Boltzmann weight is the submission's `bare` weight.** -/
theorem exp_wilsonAction_eq (n : ℕ) (m : ℕ+) (β : ℝ) (U : LatticeConfig (n + 1) m) :
    Real.exp (-wilsonAction (n + 1) m β U) = YM.Wilson.bare β (configEquiv n m U) := by
  rw [wilsonAction_eq, YM.Wilson.bare, neg_mul]

/-- **The tree's partition function is the submission's.** -/
theorem wilsonPartitionFunction_eq (n : ℕ) (m : ℕ+) (β : ℝ) :
    wilsonPartitionFunction (n + 1) m β = YM.Wilson.partition (suGauge n) m β := by
  unfold wilsonPartitionFunction YM.Wilson.partition
  rw [← (measurePreserving_configEquiv n m).integral_comp' (YM.Wilson.bare β)]
  simp only [exp_wilsonAction_eq]

/-- **The tree's Wilson expectation of a bounded measurable observable is the submission's moment** of the same
observable. -/
theorem wilsonExpectation_eq_of_bounded (n : ℕ) (m : ℕ+) (β : ℝ) {F : LatticeConfig (n + 1) m → ℝ}
    (hm : Measurable F) {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    (wilsonExpectation (n + 1) m β F : ℂ) =
      YM.Wilson.moment β (fun V => ((F ((configEquiv n m).symm V) : ℝ) : ℂ)) := by
  have hint : Integrable (fun V => ((F ((configEquiv n m).symm V) : ℝ) : ℂ))
      (YM.Wilson.law (suGauge n) m β) :=
    YM.Wilson.bounded_integrable β
      (Complex.measurable_ofReal.comp (hm.comp (configEquiv n m).symm.measurable))
      (fun V => by rw [Complex.norm_real]; exact hC _)
  rw [YM.Wilson.moment_formula β _ hint,
    ← (measurePreserving_configEquiv n m).integral_comp'
      (fun V => ((YM.Wilson.bare β V : ℝ) : ℂ) * ((F ((configEquiv n m).symm V) : ℝ) : ℂ))]
  simp only [MeasurableEquiv.symm_apply_apply, ← exp_wilsonAction_eq, ← wilsonPartitionFunction_eq]
  have h : (fun U : LatticeConfig (n + 1) m => ((Real.exp (-wilsonAction (n + 1) m β U) : ℝ) : ℂ) * ((F U : ℝ) : ℂ)) =
      fun U => (((F U * Real.exp (-wilsonAction (n + 1) m β U)) : ℝ) : ℂ) := by
    funext U; push_cast; ring
  rw [h, integral_complex_ofReal, wilsonExpectation, Complex.ofReal_div, div_eq_inv_mul]

/-- **The tree's Wilson expectation of a continuous observable is the submission's moment** of the same observable. -/
theorem wilsonExpectation_eq (n : ℕ) (m : ℕ+) (β : ℝ) {F : LatticeConfig (n + 1) m → ℝ} (hF : Continuous F) :
    (wilsonExpectation (n + 1) m β F : ℂ) =
      YM.Wilson.moment β (fun V => ((F ((configEquiv n m).symm V) : ℝ) : ℂ)) := by
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  exact wilsonExpectation_eq_of_bounded n m β hF.measurable hC

/-! ## Gauge transformations -/

/-- **A gauge transformation of the tree is the submission's gauge transformation** by the same group elements. -/
theorem configEquiv_gauge (n : ℕ) (m : ℕ+) (g : LatticeSite m → SUN (n + 1)) (U : LatticeConfig (n + 1) m) :
    configEquiv n m (gaugeTransform g U) = YM.Lattice.gauge (fun x => suEquiv n (g x)) (configEquiv n m U) := by
  funext e
  obtain ⟨x, μ⟩ := e
  simp only [configEquiv_apply, gaugeTransform, YM.Lattice.gauge, map_mul, map_inv, latticeShift, YM.Lattice.step]

/-- The tree's gauge invariance of the action, read off the submission's `energy_gauge`. -/
theorem wilsonAction_gaugeTransform_of_energy_gauge (n : ℕ) (m : ℕ+) (β : ℝ) (g : LatticeSite m → SUN (n + 1))
    (U : LatticeConfig (n + 1) m) : wilsonAction (n + 1) m β (gaugeTransform g U) = wilsonAction (n + 1) m β U := by
  rw [wilsonAction_eq, wilsonAction_eq, configEquiv_gauge, YM.Wilson.energy_gauge]

/-- **A gauge-invariant observable of the tree is gauge invariant for the submission.** -/
theorem gaugeInvariant_of_gaugeTransform (n : ℕ) (m : ℕ+) {B : Type*} {F : LatticeConfig (n + 1) m → B}
    (hF : ∀ g U, F (gaugeTransform g U) = F U) :
    YM.Lattice.GaugeInvariant (fun V : YM.Wilson.Config (suGauge n) m => F ((configEquiv n m).symm V)) := by
  intro t V
  have h := configEquiv_gauge n m (fun x => (suEquiv n).symm (t x)) ((configEquiv n m).symm V)
  simp only [MeasurableEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply] at h
  show F ((configEquiv n m).symm (YM.Lattice.gauge t V)) = F ((configEquiv n m).symm V)
  rw [← h, MeasurableEquiv.symm_apply_apply, hF]

/-! ## The public specification's law -/

/-- **`SU(n + 1)` as the public specification's gauge group**, with the Lie algebra of `suGauge n`. -/
def suGroup (n : ℕ) : YangMills.GaugeGroup :=
  ⟨n, suSubgroup n, isClosed_suSubgroup n, (suGauge n).lie, fun _ => Iff.rfl⟩

/-- The tree's link configurations as the public specification's `Configuration (suGroup n) m`. -/
def pubEquiv (n : ℕ) (m : ℕ+) : LatticeConfig (n + 1) m ≃ᵐ YangMills.Configuration (suGroup n) m :=
  configEquiv n m

theorem measurePreserving_pubEquiv (n : ℕ) (m : ℕ+) :
    MeasurePreserving (pubEquiv n m) (latticeHaar (n + 1) m)
      (Measure.pi fun _ => ((suGauge n).probHaar : Measure (suGroup n).image)) :=
  measurePreserving_configEquiv n m

/-- **The public Wilson energy is the submission's `YM.Wilson.energy`** at `SU(n + 1)`. -/
theorem wilsonEnergy_eq_energy (n : ℕ) (l : ℕ+) (U : YM.Wilson.Config (suGauge n) l) :
    YangMills.wilsonEnergy (g := suGroup n) (l := l) U = YM.Wilson.energy U := by
  unfold YangMills.wilsonEnergy YM.Wilson.energy
  refine Finset.sum_congr rfl fun p _ => ?_
  show _ = (suGauge n).price (YM.Lattice.travel U p.1 (YM.Lattice.square p.2.1.1 p.2.1.2))
  rw [YM.Slice.square_val]
  simp only [YangMills.plaquette, YM.Gauge.price, YM.Lattice.step, mul_assoc]
  rfl

/-- **The public Wilson energy of the tree's configuration is the sum of its local Wilson densities.** -/
theorem wilsonEnergy_pubEquiv (n : ℕ) (m : ℕ+) (U : LatticeConfig (n + 1) m) :
    YangMills.wilsonEnergy (g := suGroup n) (l := m) (pubEquiv n m U) = ∑ x, localWilsonDensity (n + 1) m U x :=
  (wilsonEnergy_eq_energy n m (configEquiv n m U)).trans (energy_configEquiv n m U)

/-- The Gibbs law of the tree's Wilson action, `e^{-S} dHaar / Z`. -/
def gibbs (N L : ℕ) [NeZero L] (β : ℝ) : Measure (LatticeConfig N L) :=
  (latticeHaar N L).withDensity fun U =>
    ENNReal.ofReal (Real.exp (-wilsonAction N L β U) / wilsonPartitionFunction N L β)

/-- **The tree's Gibbs law is the submission's internal `YM.Wilson.law`** at the same `β`. -/
theorem gibbs_preserving_law (n : ℕ) (m : ℕ+) (β : ℝ) :
    MeasurePreserving (configEquiv n m) (gibbs (n + 1) m β) (YM.Wilson.law (suGauge n) m β) := by
  have hmp := measurePreserving_configEquiv n m
  refine ⟨(configEquiv n m).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (configEquiv n m).measurable hs, gibbs, withDensity_apply _ ((configEquiv n m).measurable hs),
    YM.Wilson.law, withDensity_apply _ hs,
    ← hmp.setLIntegral_comp_preimage_emb (configEquiv n m).measurableEmbedding]
  simp only [YM.Wilson.weight, exp_wilsonAction_eq, wilsonPartitionFunction_eq]

/-- **The tree's Gibbs law is the public specification's `wilsonLaw`** at the same `β`, with Haar measure
`(suGauge n).probHaar`. -/
theorem gibbs_preserving (n : ℕ) (m : ℕ+) (β : ℝ) :
    MeasurePreserving (pubEquiv n m) (gibbs (n + 1) m β)
      (YangMills.wilsonLaw (suGroup n) m β (suGauge n).probHaar) := by
  have hmp := measurePreserving_pubEquiv n m
  have hden : ∀ U : LatticeConfig (n + 1) m,
      Real.exp (-wilsonAction (n + 1) m β U) / wilsonPartitionFunction (n + 1) m β =
        Real.exp (-β * YangMills.wilsonEnergy (g := suGroup n) (l := m) (pubEquiv n m U)) /
          ∫ V, Real.exp (-β * YangMills.wilsonEnergy (g := suGroup n) (l := m) V)
            ∂(Measure.pi fun _ => ((suGauge n).probHaar : Measure (suGroup n).image)) := by
    intro U
    have hZ : (∫ V, Real.exp (-β * YangMills.wilsonEnergy (g := suGroup n) (l := m) V)
        ∂(Measure.pi fun _ => ((suGauge n).probHaar : Measure (suGroup n).image))) =
          wilsonPartitionFunction (n + 1) m β := by
      rw [wilsonPartitionFunction_eq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun V => by
        show Real.exp (-β * YangMills.wilsonEnergy (g := suGroup n) (l := m) V) = YM.Wilson.bare β V
        rw [wilsonEnergy_eq_energy]; rfl)
    rw [hZ, wilsonEnergy_pubEquiv, wilsonAction, neg_mul]
  refine ⟨(pubEquiv n m).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (pubEquiv n m).measurable hs, gibbs, withDensity_apply _ ((pubEquiv n m).measurable hs)]
  dsimp only [YangMills.wilsonLaw]
  rw [withDensity_apply _ hs, ← hmp.setLIntegral_comp_preimage_emb (pubEquiv n m).measurableEmbedding]
  simp only [hden]
  rfl

/-- **The tree's Wilson expectation is the integral against the public specification's `wilsonLaw`.** -/
theorem wilsonExpectation_eq_public (n : ℕ) (m : ℕ+) (β : ℝ) (F : LatticeConfig (n + 1) m → ℝ) :
    wilsonExpectation (n + 1) m β F =
      ∫ V, F ((pubEquiv n m).symm V) ∂YangMills.wilsonLaw (suGroup n) m β (suGauge n).probHaar := by
  rw [← (gibbs_preserving n m β).integral_comp' (fun V => F ((pubEquiv n m).symm V))]
  simp only [MeasurableEquiv.symm_apply_apply]
  have hm : Measurable fun U : LatticeConfig (n + 1) m =>
      ENNReal.ofReal (Real.exp (-wilsonAction (n + 1) m β U) / wilsonPartitionFunction (n + 1) m β) :=
    ((Real.continuous_exp.comp (wilsonAction_continuous (n + 1) m β).neg).measurable.div_const _).ennreal_ofReal
  rw [gibbs, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hZ := wilsonPartitionFunction_pos (n + 1) m β
  simp only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]
  rw [wilsonExpectation, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only
  ring

end RH.OpenaiLawBridge
