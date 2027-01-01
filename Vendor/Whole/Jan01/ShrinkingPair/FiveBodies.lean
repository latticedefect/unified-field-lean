import Vendor.Whole.Jan01.ShrinkingPair.EveryStart
import Vendor.Whole.Jan01.ShrinkingPair.Thresholds
import OAI.MathematicalPhysics.NewtonianGravity.One.Exclusions
import OAI.MathematicalPhysics.NewtonianGravity.One.Units
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic

/-!
# Two to five bodies: the theorem is proved here

Tom, 2027-01-01: "wire it all up and prove it". OpenAI's proof that up to five bodies almost every motion lasts for ever is Part II of "Sharp phase-volume thresholds for Newtonian explosion and superhyperbolic escape". It uses neither their escape construction nor their computer checks.
Its 140 modules are in `Ports/OpenaiErh/OAI/MathematicalPhysics/NewtonianGravity/`, compiled on our pin (`OAI.MathematicalPhysics.NewtonianGravity.One.exclusions`). So two of the four statements that were hypotheses are theorems.

* **`almost_every_motion_lasts`**: `RH.SixBodies.AlmostEverywhereComplete`. **`almost_every_motion_has_velocities`**: `RH.ShrinkingPair.AlmostEverywhereAsymptoticVelocity`, up to four bodies.
* **`bs1A_through_five`**: Coley's BS1 (A) is true for every number of bodies up to five, with no hypothesis. `nobody_meets_or_leaves`: almost every start of at most five bodies leads to no collision and to no flight to infinity.
* **`escape_needs_six`**, **`outrun_needs_five`**: if a set of positive volume flies off to infinity, there are at least six bodies; if one outruns every speed, at least five.
* `count_decides_escape'`, `count_decides_outrun'`, `three_kinds'`: what was proved on four theorems of OpenAI rests on two: `PositiveVolumeEscape` and `PositiveVolumeSuperhyperbolic`.

**Whose proof.** OpenAI's (openai/math at `a2bbc6fd79ca`, Apache-2.0), repaired for our pin where marked `-- PORT:`. New here: the joins.

**Six bodies do fly off**: `SixFly.lean`, on their construction, 1,188 more modules.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies

/-! ## 1. OpenAI's two theorems -/

theorem motion_of_times {n d : ℕ} (m : Mass (Fin n)) {z : Phase (Fin n) d} {I : Set ℝ} (h : I ⊆ (OAI.MathematicalPhysics.NewtonianGravity.Mass.vf m d).times z) :
    IsNewtonianMotion m z I (fun t => (OAI.MathematicalPhysics.NewtonianGravity.Mass.vf m d).flow t z) :=
  ⟨(OAI.MathematicalPhysics.NewtonianGravity.Mass.vf m d).flow_zero z, fun _ ht =>
    ⟨(OAI.MathematicalPhysics.NewtonianGravity.Mass.vf m d).flow_mem (h ht), (OAI.MathematicalPhysics.NewtonianGravity.Mass.vf m d).hasDerivAt_flow (h ht)⟩⟩

theorem all_times_of_complete {n d : ℕ} (m : Mass (Fin n)) {z : Phase (Fin n) d} (h : ∀ s, (OAI.MathematicalPhysics.NewtonianGravity.Mass.vf m d).life s z = ⊤) :
    univ ⊆ (OAI.MathematicalPhysics.NewtonianGravity.Mass.vf m d).times z := by
  intro t _
  rw [(OAI.MathematicalPhysics.NewtonianGravity.Mass.vf m d).mem_times_iff]
  exact ⟨by rw [OAI.MathematicalPhysics.NewtonianGravity.VF.Tplus, h]; exact ENNReal.ofReal_lt_top, by rw [OAI.MathematicalPhysics.NewtonianGravity.VF.Tminus, h]; exact ENNReal.ofReal_lt_top⟩

/-- **Up to five bodies almost every motion lasts for ever** (OpenAI's `almostEverywhereComplete`, compiled here). -/
theorem almost_every_motion_lasts : AlmostEverywhereComplete := fun {n d} hn hn' hd m hm => by
  have h := (OAI.MathematicalPhysics.NewtonianGravity.One.exclusions.anyMass (m := m) (l := .lab) hn hd hm trivial).ae_complete hn'
  rw [OAI.MathematicalPhysics.NewtonianGravity.Mass.vol_lab m (by omega), Measure.ae_ennreal_smul_measure_eq (OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos.scaling_pos hm d).ne'] at h
  exact h.mono fun _ hz => ⟨_, motion_of_times m (all_times_of_complete m hz)⟩

/-- **Up to four bodies almost every motion has mean velocities** at both ends (OpenAI's `almostEverywhereAsymptoticVelocity`, compiled here). -/
theorem almost_every_motion_has_velocities : AlmostEverywhereAsymptoticVelocity := fun {n d} hn hn' hd m hm => by
  have h := (OAI.MathematicalPhysics.NewtonianGravity.One.exclusions.anyMass (m := m) (l := .lab) hn hd hm trivial).ae_normal hn'
  rw [OAI.MathematicalPhysics.NewtonianGravity.Mass.vol_lab m (by omega), Measure.ae_ennreal_smul_measure_eq (OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos.scaling_pos hm d).ne'] at h
  exact h.mono fun _ hz => ⟨_, motion_of_times m (all_times_of_complete m fun s => (hz s).2.1), (hz .future).2.2, (hz .past).2.2⟩

/-! ## 2. What now has no hypothesis -/

variable {N : ℕ} {m : Fin N → ℝ}

/-- **Coley's BS1 (A) is true up to five bodies.** -/
theorem bs1A_through_five (h5 : N ≤ 5) (hm : ∀ i, 0 < m i) : volume {z : (Fin N → E3) × (Fin N → E3) | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z} = 0 := by
  rcases le_or_gt 2 N with h2 | h2
  · exact bs1A_to_five almost_every_motion_lasts h2 h5 hm
  · have hs : ∀ i j : Fin N, i = j := fun i j => Fin.ext (by omega)
    have e : {z : (Fin N → E3) × (Fin N → E3) | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z} = ∅ := by
      refine eq_empty_of_forall_notMem fun z ⟨hz, hn⟩ => ?_
      obtain ⟨T, hT, q, v, hf | ⟨_, L, _, i, j, hij, _⟩⟩ := (no_global_iff hm hz).1 hn
      · obtain ⟨t, ht⟩ := (hf.2.eventually_gt_atTop 0).exists
        have : (range (q t)).Subsingleton := by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rw [hs i j]
        rw [Metric.diam_subsingleton this] at ht
        exact lt_irrefl _ ht
      · exact hij (hs i j)
    rw [e, measure_empty]

/-- **Almost every start of at most five bodies leads to no collision and to no flight to infinity.** -/
theorem nobody_meets_or_leaves (h5 : N ≤ 5) (hm : ∀ i, 0 < m i) :
    volume {z : (Fin N → E3) × (Fin N → E3) | Apart z ∧ ∃ T > 0, ∃ q v, FliesOff m T z.1 z.2 q v ∨ (IsNBodySolution m T z.1 z.2 q v ∧ ∃ L, Tendsto q (𝓝[<] T) (𝓝 L) ∧ ∃ i j, i ≠ j ∧ L i = L j)} = 0 := by
  refine measure_mono_null ?_ (bs1A_through_five h5 hm)
  rintro z ⟨hz, h⟩
  exact ⟨hz, (no_global_iff hm hz).2 h⟩

/-- **It takes six to fly off to infinity**, except on a set of volume zero. -/
theorem escape_needs_six (hm : ∀ i, 0 < m i) (h : 0 < volume {z : (Fin N → E3) × (Fin N → E3) | Apart z ∧ ∃ T > 0, ∃ q v, FliesOff m T z.1 z.2 q v}) : 6 ≤ N := by
  by_contra hc
  refine h.ne' (measure_mono_null ?_ (nobody_meets_or_leaves (by omega) hm))
  rintro z ⟨hz, T, hT, q, v, hf⟩
  exact ⟨hz, T, hT, q, v, Or.inl hf⟩

/-- **It takes five to outrun every speed**, except on a set of volume zero. -/
theorem outrun_needs_five (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i)
    (h : 0 < volume {z : Phase (Fin N) 3 | ∃ f, IsNewtonianMotion m z univ f ∧ Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop}) : 5 ≤ N := by
  by_contra hc
  refine h.ne' (measure_mono_null ?_ (ae_iff.1 (almost_every_motion_has_velocities (d := 3) h2 (by omega) (Or.inr rfl) m hm)))
  rintro z ⟨g, hg, hd⟩ ⟨f, hf, ⟨v, hv⟩, _⟩
  refine no_velocity hd ⟨v, hv.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [global_unique hf hg ht]

/-! ## 3. What rests on two theorems and not on four -/

theorem count_decides_escape' (H₆ : PositiveVolumeEscape) (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    (∃ p : ℝ, 2 < p ∧ p < 3 ∧ toll 3 N < p * room 3 N) ↔
      0 < volume {z : Phase (Fin N) 3 | ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, IsNewtonianMotion m z (Ico 0 T) f ∧ Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop} :=
  count_decides_escape almost_every_motion_lasts H₆ h2 hm

theorem count_decides_outrun' (H₅ : PositiveVolumeSuperhyperbolic) (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    (∃ p : ℝ, 3 < p ∧ toll 3 N < p * room 3 N) ↔
      0 < volume {z : Phase (Fin N) 3 | ∃ f, IsNewtonianMotion m z univ f ∧ Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop} :=
  count_decides_outrun almost_every_motion_has_velocities H₅ h2 hm

theorem three_kinds' (H₅ : PositiveVolumeSuperhyperbolic) (H₆ : PositiveVolumeEscape) (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    (N ≤ 4 → ∀ᵐ z : Phase (Fin N) 3, ∃ f, IsNewtonianMotion m z univ f ∧ ∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)) ∧
    (N = 5 → (∀ᵐ z : Phase (Fin N) 3, ∃ f, IsNewtonianMotion m z univ f) ∧
      0 < volume {z : Phase (Fin N) 3 | ∃ f, IsNewtonianMotion m z univ f ∧ ¬ ∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)}) ∧
    (6 ≤ N → 0 < volume {z : Phase (Fin N) 3 | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z}) :=
  three_kinds almost_every_motion_has_velocities almost_every_motion_lasts H₅ H₆ h2 hm

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.almost_every_motion_lasts
#print axioms RH.ShrinkingPair.almost_every_motion_has_velocities
#print axioms RH.ShrinkingPair.bs1A_through_five
#print axioms RH.ShrinkingPair.nobody_meets_or_leaves
#print axioms RH.ShrinkingPair.escape_needs_six
#print axioms RH.ShrinkingPair.outrun_needs_five
#print axioms RH.ShrinkingPair.three_kinds'
