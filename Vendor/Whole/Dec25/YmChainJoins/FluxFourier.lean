import Vendor.Whole.Dec25.YmChainJoins.FixedBox
import Vendor.Whole.Dec24.CentreFlux.FluxDuality
import Vendor.Whole.Dec25.TwinObjects.ExchangeFails

/-!
# The electric flux weight as the Fourier transform over 't Hooft twists

Two families of twisted partition functions of `SU(2)` on `L⁴` are in the tree: `RH.CentreFlux.seamZ` (the seam that computes the
electric flux sectors of `RH.OneBox`) and `YMCentre.Twist.twistedZ L β n`, on which `RH.TwinObjects` proves that a twist `n` is
soft exactly when the 't Hooft form `q n` vanishes.

* **`seamZ_eq_twistedZ`**: the seam is the twist `n` with one unit on the plane `(0, 1)`.
* **`fluxZ_eq_fourier`**: `fluxZ = (Z(0) - Z(n₀₁))/2`, `noFluxZ = (Z(0) + Z(n₀₁))/2`: the character sum over the group
  `{0, n₀₁}` of twists. (`RH.OneBox.Twist3.leaf_eq` is the eight-term sum over the three twists of the time planes.)
* `flux_twist_soft`: that twist is soft (`q = 0`), so `-log Z(n₀₁)/β → 0`: the free energy per `β` does not see the flux.
* **`soft_twist_ratio`**: still the ratio does not go to one: `Z(n₀₁) ≤ (3/4 + ε) Z(0)` for all large `β`, on every even `L`.

So among the soft twists `n₀₁` is told from `0` by a factor that the exponential rate of `RH.TwinObjects` leaves open.

Used by name: `tw_box_eq`, `seamAction`, `negOne_eq` (`Vendor/Whole/Dec24/CentreFlux/FluxDuality.lean`), `twistedZ`, `rtr_cs_mul`
(`Vendor/Whole/Dec18/SethWilsonNotes/Seth/YMCentre/Twist/`), `q_single`, `soft_iff_free_energy`
(`Vendor/Whole/Dec25/TwinObjects/`). New: the translation that identifies the two seams, and the ratio.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox RH.CentreFlux YMCentre.Twist
open YMCentre.Twist.ElectricRP
open RH.TwinObjects.Fano (single)

variable {L : ℕ} [NeZero L]

/-- One step of translation in the direction `0`. -/
def slide (L : ℕ) : LatticeSite L ≃ LatticeSite L := Equiv.addRight (Pi.single 0 1)

theorem slide_shift (x : LatticeSite L) (μ : Fin 4) : slide L (latticeShift x μ) = latticeShift (slide L x) μ := by
  simp only [slide, Equiv.coe_addRight, latticeShift]
  abel

theorem hol_slide (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) :
    plaquetteHolonomy (fun x => U (slide L x)) x μ ν = plaquetteHolonomy U (slide L x) μ ν := by
  unfold plaquetteHolonomy
  simp only [slide_shift]

/-- One face of the seam against the twist `n₀₁`. -/
theorem seam_face (x : LatticeSite L) {μ ν : Fin 4} (h : μ < ν) (P : SUN 2) :
    plaq 2 (seamSig RH.OneBox.negOne x μ ν * P) =
      1 - (-1 : ℝ) ^ (twBit (single 0) (slide L x) μ ν).val * (rtr P / 2) := by
  have e : seamSig RH.OneBox.negOne x μ ν = cs (twBit (single 0) (slide L x) μ ν) := by
    have h0 : (slide L x) 0 = x 0 + 1 := by simp [slide]
    have h1 : ∀ i : Fin 4, i ≠ 0 → (slide L x) i = x i := fun i hi => by simp [slide, hi]
    unfold seamSig twBit
    by_cases hp : μ = 0 ∧ ν = 1
    · obtain ⟨rfl, rfl⟩ := hp
      rw [h0, h1 1 (by decide)]
      by_cases hq : x 0 + 1 = 0 ∧ x 1 = 0
      · rw [if_pos ⟨rfl, rfl, hq.1, hq.2⟩, if_pos hq]
        show _ = cs (single 0 0)
        rw [show single 0 0 = 1 from by simp [single], cs_one]
        exact negOne_eq
      · rw [if_neg (fun h => hq h.2.2), if_neg hq, cs_zero]
    · rw [if_neg (fun h => hp ⟨h.1, h.2.1⟩)]
      have hz : single 0 (plane μ ν) = 0 := by
        have hne : plane μ ν ≠ 0 := by
          revert hp h; revert μ ν; decide
        simp [single, hne]
      rw [hz]
      simp [cs_zero]
  rw [e]
  unfold plaq
  have h2 : (Matrix.trace ((cs (twBit (single 0) (slide L x) μ ν) * P : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re =
      (-1 : ℝ) ^ (twBit (single 0) (slide L x) μ ν).val * rtr P := rtr_cs_mul _ P
  rw [h2]
  push_cast
  ring

/-- The action with the seam is the twisted action of the translated field. -/
theorem seamAction_slide (β : ℝ) (U : LatticeConfig 2 L) :
    seamAction 2 L RH.OneBox.negOne β (fun x => U (slide L x)) = β * twistedAction (single 0) U := by
  unfold seamAction twistedAction sgnAction
  refine congrArg (fun t : ℝ => β * t) ?_
  refine Eq.trans ?_ (Equiv.sum_comp (slide L) _)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν hν => ?_
  rw [hol_slide, seam_face x (Finset.mem_filter.1 hν).2]

/-- A relabelling of the sites preserves the Haar measure of the configurations. -/
theorem integral_relabel (e : LatticeSite L ≃ LatticeSite L) (F : LatticeConfig 2 L → ℝ) :
    ∫ U, F (fun x => U (e x)) ∂latticeHaar 2 L = ∫ U, F U ∂latticeHaar 2 L :=
  ((measurePreserving_piCongrLeft (fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2) e).symm _).integral_comp'
    (f := (MeasurableEquiv.piCongrLeft (fun _ : LatticeSite L => Fin 4 → SUN 2) e).symm) F

/-- **The seam of the electric flux is the 't Hooft twist `n₀₁`.** -/
theorem seamZ_eq_twistedZ (β : ℝ) : seamZ 2 L RH.OneBox.negOne β = twistedZ L β (single 0) := by
  unfold seamZ twistedZ
  rw [← integral_relabel (slide L) fun U => Real.exp (-seamAction 2 L RH.OneBox.negOne β U)]
  exact integral_congr_ae (Eventually.of_forall fun U => congrArg (fun t => Real.exp (-t)) (seamAction_slide β U))

/-- With no twist the twisted partition function is the box. -/
theorem boxZ_eq_twistedZ (β : ℝ) : boxZ 2 β L L L L = twistedZ L β 0 := by
  rw [boxZ_wilson]
  unfold wilsonPartitionFunction twistedZ
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show Real.exp (-wilsonAction 2 L β U) = Real.exp (-(β * twistedAction 0 U))
  congr 2
  unfold wilsonAction twistedAction sgnAction
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  have h : twBit (0 : Tw) x μ ν = 0 := by unfold twBit; split_ifs <;> rfl
  rw [h, ZMod.val_zero, pow_zero, one_mul]
  rfl

/-- **The electric flux sectors of `L⁴` are the Fourier transform over the twists `{0, n₀₁}`.** -/
theorem fluxZ_eq_fourier (β : ℝ) :
    fluxZ 2 negOne_central negOne_sq β L L L L = (twistedZ L β 0 - twistedZ L β (single 0)) / 2 ∧
      noFluxZ 2 negOne_central negOne_sq β L L L L = (twistedZ L β 0 + twistedZ L β (single 0)) / 2 := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  unfold fluxZ noFluxZ
  rw [Twist.sec_eq _ (by norm_num), Twist.sec_eq _ (by norm_num), ← boxZ_eq_trZ, tw_box_eq, seamZ_eq_twistedZ,
    boxZ_eq_twistedZ]
  constructor <;> ring

/-- **The twist of the electric flux is soft**: its free energy is `o(β)`. -/
theorem flux_twist_soft (L : ℕ) [NeZero L] :
    q (single 0) = 0 ∧ Tendsto (fun β => -Real.log (twistedZ L β (single 0)) / β) atTop (𝓝 0) :=
  ⟨RH.TwinObjects.q_single 0, (RH.TwinObjects.soft_iff_free_energy L _).2 (RH.TwinObjects.q_single 0)⟩

/-- **But it costs a fixed factor at weak coupling**: on `L⁴`, `L = 2m + 2`, `Z(n₀₁) ≤ (3/4 + ε) Z(0)` for all large `β`. -/
theorem soft_twist_ratio (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, twistedZ (m + m + 2) β (single 0) ≤ (3 / 4 + ε) * twistedZ (m + m + 2) β 0 := by
  filter_upwards [twisted_le unit_quat negOne_central negOne_sq negOne_odd (m + m) m (m + m + 2) (m + m + 2) (by omega)
    (by omega) hε] with β h
  have h1 : (boxTwist 2 negOne_central negOne_sq β (m + m + 2) (m + m + 2) (m + m + 2)).tw (m + m + 2) =
      seamZ 2 (m + m + 2) RH.OneBox.negOne β := tw_box_eq (m + m + 1) β
  rw [h1, seamZ_eq_twistedZ, boxZ_eq_twistedZ] at h
  have e : (1 : ℝ) - 1 / (Fintype.card (Fin 4) : ℝ) + ε = 3 / 4 + ε := by norm_num
  rwa [e] at h

end RH.YmChainJoins

#print axioms RH.YmChainJoins.seamZ_eq_twistedZ
#print axioms RH.YmChainJoins.fluxZ_eq_fourier
#print axioms RH.YmChainJoins.flux_twist_soft
#print axioms RH.YmChainJoins.soft_twist_ratio
