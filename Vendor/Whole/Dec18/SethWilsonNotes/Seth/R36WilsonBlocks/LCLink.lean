import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def faceMap (z : LatticeSite L) : C(Ω, SUN 2) :=
  ⟨fun u => plaquetteHolonomy u z 1 2, plaquetteHolonomy_continuous _ _ _⟩

def faceRest (z : LatticeSite L) (u : Ω) : SUN 2 :=
  u (latticeShift z 1) 2 * (u (latticeShift z 2) 1)⁻¹ * (u z 2)⁻¹

def fill (z : LatticeSite L) (u : Ω) : C(SUN 2, Ω) :=
  ⟨fun p v d => if (v,d) = (z,(1:Fin 4)) then p * (faceRest z u)⁻¹ else u v d, by
    apply continuous_pi
    intro v
    apply continuous_pi
    intro d
    by_cases h : (v,d) = (z,(1:Fin 4))
    · simp only [if_pos h]
      exact continuous_id.mul continuous_const
    · simp only [if_neg h]
      exact continuous_const⟩

theorem fill_edge (z : LatticeSite L) (u : Ω) (p : SUN 2) :
    fill z u p z 1 = p * (faceRest z u)⁻¹ := if_pos rfl

theorem fill_off (z : LatticeSite L) (u : Ω) (p : SUN 2) (e : Link L)
    (he : e ≠ (z,(1:Fin 4))) : fill z u p e.1 e.2 = u e.1 e.2 := if_neg he

theorem face_fill (hL : 2 ≤ L) (z : LatticeSite L) (u : Ω) (p : SUN 2) :
    faceMap z (fill z u p) = p := by
  have h₁ : (latticeShift z 1,(2:Fin 4)) ≠ (z,1) :=
    fun h => (by decide : (2:Fin 4) ≠ 1) (congrArg Prod.snd h)
  have h₂ : (latticeShift z 2,(1:Fin 4)) ≠ (z,1) :=
    fun h => latticeShift_ne_self hL z 2 (congrArg Prod.fst h)
  have h₃ : (z,(2:Fin 4)) ≠ (z,1) :=
    fun h => (by decide : (2:Fin 4) ≠ 1) (congrArg Prod.snd h)
  simp only [faceMap, ContinuousMap.coe_mk, plaquetteHolonomy, fill, if_true,
    if_neg h₁, if_neg h₂, if_neg h₃, faceRest]
  group

theorem fill_ratio (z : LatticeSite L) (u : Ω) (p q : SUN 2) :
    (fill z u p z 1) * (fill z u q z 1)⁻¹ = p*q⁻¹ := by
  rw [fill_edge, fill_edge]
  group

theorem refresh_fill [NeZero L] (z : LatticeSite L) (u : Ω) (F : C(Ω, ℝ)) :
    refresh {(z,1)} F u = ∫ p, F (fill z u p) ∂(sunHaar 2) := by
  have hsite : MeasurePreserving (fun w : Ω => w z) H
      (Measure.pi fun _ : Fin 4 => sunHaar 2) :=
    measurePreserving_eval
      (μ := fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2) z
  have hlink : MeasurePreserving (fun w : Ω => w z 1) H (sunHaar 2) :=
    (measurePreserving_eval (μ := fun _ : Fin 4 => sunHaar 2) 1).comp hsite
  let T := fun w : Ω => w z 1 * faceRest z u
  have hp : MeasurePreserving T H (sunHaar 2) :=
    (measurePreserving_mul_right (sunHaar 2) (faceRest z u)).comp hlink
  have he (w : Ω) : splice {(z,1)} u w = fill z u (T w) := by
    funext v d
    by_cases h : (v,d) = (z,(1:Fin 4))
    · have hv : v = z := congrArg Prod.fst h
      have hd : d = 1 := congrArg Prod.snd h
      subst v
      subst d
      simp [splice, fill_edge, T]
    · simp only [splice, Finset.mem_singleton, if_neg h, fill, ContinuousMap.coe_mk]
  let G := F.comp (fill z u)
  have hg : AEStronglyMeasurable G (Measure.map T H) := G.continuous.aestronglyMeasurable
  change (∫ w, F (splice {(z,1)} u w) ∂H) = ∫ p, G p ∂(sunHaar 2)
  simp_rw [he]
  refine (integral_map hp.measurable.aemeasurable hg).symm.trans ?_
  rw [hp.map_eq]

end R35.Twist
