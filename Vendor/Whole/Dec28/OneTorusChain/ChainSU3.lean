import Vendor.Whole.Dec28.OneTorusChain.Family
import Vendor.Whole.Dec25.YmChainJoins.ChainOpen
import Vendor.Whole.Nov17.YmGapNewer.SU3Group
import Vendor.Whole.Nov17.YmGapNewer.EuclideanGap

/-!
# The open part of the Yang–Mills chain for SU(3): one torus

Tom, 2026-12-28: "restate ChainOpen for SU(3) on the single input".

`RH.YmChainJoins.ChainOpen` asked three things of a family: a small box at the reference coupling, and one block of a schedule for the ratio and for the
half-period defect. **`ChainOpen₃`** asks one, of each torus alone at its own coupling: `FarSlices 3`, that time slices half a period apart are independent up
to `K e^{−Δ · period}`.

* **`chain_su3`**: it gives a gap in physical units on every large torus. On the tree's lattice; no hypothesis but the input.
* **`target_su3`**: with Tom's door it gives existence with a mass gap at SU(3). The door is ym_gap's `PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt`,
  a theorem in ym_gap's build and a hypothesis here (`Door₃`): `Fam` stands for the families it quantifies over. SU(3) is simple by ym_gap's `isSimple₃`, now in
  the build, so that is not assumed.
* `chainOpen₃_of_physicalBox`: a box of bounded physical size in each family is enough.
* **`massGap_iff_energy`**: for the target a mass gap `Δ` is an energy gap `Δ` (ym_gap's `LorentzGap`, by boosts), so nothing below the light cone has to be looked at.
* **`own_flux`**, **`exists_not_far`**: the input is not automatic. For SU(2) tori whose coupling grows too fast for their side the flux keeps a fixed
  weight and the input is false. (For SU(3) there is no central element of order two and this argument says nothing.)

**What is open**: `ChainOpen₃` at weak coupling. Nothing here proves it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTorusChain

open Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.OwnTorus RH.YmChainJoins YangMills YangMills.SU3Group

/-! ## The chain -/

/-- **The open part of the chain at SU(3).** -/
def ChainOpen₃ (Fam : Set Tori) : Prop := ∀ T ∈ Fam, FarSlices 3 T

/-- **A gap in physical units on every large torus of every family.** -/
theorem chain_su3 {Fam : Set Tori} (h : ChainOpen₃ Fam) : ∀ T ∈ Fam, ∃ Δ : ℝ, 0 < Δ ∧
    ∀ᶠ x in T.l, HasRatio (transfer 3 (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) := fun T hT => gap_of_far (h T hT)

theorem chainOpen₃_of_physicalBox {Fam : Set Tori} (h : ∀ T ∈ Fam, PhysicalBox 3 T.l T.β T.a) : ChainOpen₃ Fam :=
  fun T hT => far_of_physicalBox (h T hT)

/-- **Tom's door at SU(3)** (ym_gap, `YMGap/PeriodRateConnected.lean`, `jointExistenceWithGapAt_of_periodRateAt`), read on the tree's boxes. -/
def Door₃ (Fam : Set Tori) : Prop := gauge₃.IsSimple → (∀ T ∈ Fam, PeriodRate 3 T) → JointExistenceWithGapAt gauge₃

/-- **Existence with a mass gap at SU(3) from the one input.** -/
theorem target_su3 {Fam : Set Tori} (door : Door₃ Fam) (h : ChainOpen₃ Fam) : JointExistenceWithGapAt gauge₃ :=
  door isSimple₃ fun T hT => periodRate_of_far (h T hT)

/-! ## The target's gap is an energy gap -/

/-- The tree's `HasMassGap` is ym_gap's. -/
theorem hasMassGap_iff {H : HilbertSpace} {Labels : FieldLabels} (theory : WightmanTheory H Labels) (Δ : ℝ) :
    RH.YmChainJoins.HasMassGap theory Δ ↔ theory.HasMassGap Δ := Iff.rfl

/-- **A mass gap is an energy gap**, by Lorentz boosts. -/
theorem massGap_iff_energy {H : HilbertSpace} {Labels : FieldLabels} (theory : WightmanTheory H Labels) (w0 : theory.W0) {Δ : ℝ} (hΔ : 0 < Δ) :
    RH.YmChainJoins.HasMassGap theory Δ ↔ theory.energyMomentum.projection (energyBelow Δ) = 0 :=
  (hasMassGap_iff theory Δ).trans (theory.hasMassGap_iff_energy_gap w0 hΔ)

/-! ## The input is not automatic -/

/-- **On a torus of fixed side the SU(2) flux keeps a fixed weight at weak coupling.** -/
theorem own_flux (j : ℕ) : ∀ᶠ β : ℝ in atTop,
    1 / 16 ≤ 1 - boxZ 2 β (2 * (j + j + 2)) (j + j + 2) (j + j + 2) (j + j + 2) / boxZ 2 β (j + j + 2) (j + j + 2) (j + j + 2) (j + j + 2) ^ 2 := by
  filter_upwards [twisted_le unit_quat negOne_central negOne_sq negOne_odd (j + j) j (j + j + 2) (j + j + 2) (by omega) (by omega)
    (ε := 1 / 8) (by norm_num), eventually_ge_atTop 0] with β h hβ
  set L := j + j + 2 with hL
  have : NeZero L := ⟨by omega⟩
  have hZ : 0 < boxZ 2 β L L L L := siteZ_pos _ β
  have h1 := (boxTwist 2 negOne_central negOne_sq β L L L).sec_eq (s := -1) (by norm_num) L
  rw [← boxZ_eq_trZ] at h1
  have h2 := boxZ_eq_sec 2 negOne_central negOne_sq β L L L L
  have h3 := boxZ_double_le (hz := negOne_central) (hz2 := negOne_sq) hβ (n := L) (by omega) L L L
  have h4 : (1 : ℝ) - 1 / Fintype.card (Fin 4) + 1 / 8 = 7 / 8 := by norm_num
  rw [h4] at h
  have h5 : fluxZ 2 negOne_central negOne_sq β L L L L = (boxTwist 2 negOne_central negOne_sq β L L L).sec (-1) L := rfl
  have h6 : boxZ 2 β L L L L / 16 ≤ fluxZ 2 negOne_central negOne_sq β L L L L := by rw [h5, h1]; linarith
  have h7 : noFluxZ 2 negOne_central negOne_sq β L L L L ≤ 15 / 16 * boxZ 2 β L L L L := by linarith
  have h8 : boxZ 2 β (2 * L) L L L ≤ 15 / 16 * boxZ 2 β L L L L ^ 2 := by
    refine h3.trans ((mul_le_mul_of_nonneg_right h7 hZ.le).trans (le_of_eq ?_)); ring
  have h9 : boxZ 2 β (2 * L) L L L / boxZ 2 β L L L L ^ 2 ≤ 15 / 16 := (div_le_iff₀ (by positivity)).2 h8
  linarith

/-- **SU(2) tori whose coupling outruns their side do not satisfy the input.** -/
theorem exists_not_far : ∃ T : Tori, ¬ FarSlices 2 T := by
  have hex : ∀ j : ℕ, ∃ β : ℝ, 0 ≤ β ∧ 1 / 16 ≤ 1 - boxZ 2 β (2 * (j + j + 2)) (j + j + 2) (j + j + 2) (j + j + 2) /
      boxZ 2 β (j + j + 2) (j + j + 2) (j + j + 2) (j + j + 2) ^ 2 := fun j =>
    ((own_flux j).and (eventually_ge_atTop 0)).exists.imp fun β h => ⟨h.2, h.1⟩
  choose β hβ0 hβ using hex
  let T : Tori :=
    { X := ℕ, l := atTop, β := β, a := fun _ => 1, side := fun j => ⟨j + j + 2, by omega⟩, β_nonneg := hβ0, a_pos := fun _ => one_pos
      even := fun j => ⟨j + 1, by show j + j + 2 = 2 * (j + 1); ring⟩
      grows := by
        simp only [one_mul]
        refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => ?_) tendsto_id)
        show j ≤ j + j + 2; omega }
  refine ⟨T, fun h => ?_⟩
  obtain ⟨Δ, hΔ, hr⟩ := periodRate_of_far h
  obtain ⟨j, h1, h2⟩ := (hr.and (small_eventually T hΔ (by norm_num : (0 : ℝ) < 1 / 16))).exists
  have h3 : ownDefect 2 T j < 1 / 16 := lt_of_le_of_lt h1 h2
  have h4 := hβ j
  have p1 : 0 < boxZ 2 (β j) (j + j + 2) (j + j + 2) (j + j + 2) (j + j + 2) := siteZ_pos _ _
  have p2 : 0 < boxZ 2 (β j) (2 * (j + j + 2)) (j + j + 2) (j + j + 2) (j + j + 2) := siteZ_pos _ _
  have h5 := Real.one_sub_inv_le_log_of_pos (show 0 < boxZ 2 (β j) (j + j + 2) (j + j + 2) (j + j + 2) (j + j + 2) ^ 2 /
    boxZ 2 (β j) (2 * (j + j + 2)) (j + j + 2) (j + j + 2) (j + j + 2) by positivity)
  rw [inv_div, Real.log_div (by positivity) p2.ne', Real.log_pow] at h5
  have h6 : ownDefect 2 T j = ((2 : ℕ) : ℝ) * Real.log (boxZ 2 (β j) (j + j + 2) (j + j + 2) (j + j + 2) (j + j + 2)) -
      Real.log (boxZ 2 (β j) (2 * (j + j + 2)) (j + j + 2) (j + j + 2) (j + j + 2)) := by push_cast; rfl
  rw [← h6] at h5
  linarith

end RH.OneTorusChain

end

#print axioms RH.OneTorusChain.chain_su3
#print axioms RH.OneTorusChain.target_su3
#print axioms RH.OneTorusChain.massGap_iff_energy
#print axioms RH.OneTorusChain.exists_not_far
