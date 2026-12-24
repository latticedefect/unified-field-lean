import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SLPrice

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
namespace Short
open YMCentre.Compactified (halfReTr)

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem bare (S : Finset (Link L)) (x : Ω) (F : C(Ω,ℝ)) :
    total 0 S x F = refresh S F x := by
  have hz : (mass 0 : C(Ω,ℝ)) = 1 := by
    ext u
    change Real.exp (-wilsonAction 2 L 0 u) = 1
    simp [wilsonAction]
  change refresh S (F * mass 0) x = _
  rw [hz,mul_one]

theorem rotate_bare (S : Finset (Link L)) (x : Ω) (e : Link L) (he : e ∈ S)
    (g : SUN 2) (F : C(Ω,ℝ)) :
    total 0 S x (F.comp (turn e g)) = total 0 S x F := by
  rw [bare,bare]
  exact shear_refresh S x e he (ContinuousMap.const Ω g) (fun _ _ => rfl) F _ (fun _ => rfl)

def cost (β : ℝ) := 30 * (D β)^2

theorem cost_pos (β : ℝ) : 0 < cost β := mul_pos (by norm_num) (pow_pos (D_pos β) _)

/-- Actual Wilson expectation, all plaquettes and arbitrary pins.
The error can be measured against any continuous predictor off the link. -/
theorem single (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (e : Link L) (he : e ∈ S) (X Y : C(Ω,ℝ)) (hx : LinearAt e X)
    (hy : Supports ({e} : Finset (Link L))ᶜ Y) :
    total β S x (X*X) ≤ cost β * total β S x ((X-Y)*(X-Y)) := by
  obtain ⟨g,hg⟩ := rotation β
  let F := (X-Y)*(X-Y)*mass β
  let A := X*X*mass β
  let a := (1-coeff β)^2
  let G := F + F.comp (turn e g) + (F.comp (turn e g)).comp (turn e g) +
    F.comp (turn e g⁻¹) + (F.comp (turn e g⁻¹)).comp (turn e g⁻¹)
  have hp (u : Ω) : (a • A) u ≤ ((6:ℝ) • G) u := by
    simpa only [G, A, a, F, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.add_apply,
      ContinuousMap.comp_apply, ContinuousMap.mul_apply, point, sq] using
        stencil β hL e g hg X Y hx hy u
  have hm := total_mono 0 S x hp
  unfold G at hm
  simp only [map_smul, smul_eq_mul, map_add, rotate_bare S x e he] at hm
  have ht : total 0 S x A = total β S x (X*X) := bare S x A
  have hu : total 0 S x F = total β S x ((X-Y)*(X-Y)) := bare S x F
  rw [ht,hu] at hm
  have ha : a * (D β)^2 = 1 := by
    unfold a coeff
    rw [sub_sub_cancel, ← mul_pow, div_mul_cancel₀ _ (D_pos β).ne',one_pow]
  have h := mul_le_mul_of_nonneg_left hm (sq_nonneg (D β))
  rw [← mul_assoc, mul_comm _ a, ha, one_mul] at h
  unfold cost
  linarith only [h]

def face (z : LatticeSite L) (i j : Fin 4) : C(Ω,ℝ) :=
  ⟨fun u => halfReTr (plaquetteHolonomy u z i j),
    YMCentre.Toy2D.continuous_halfReTr.comp (plaquetteHolonomy_continuous _ _ _)⟩

omit [NeZero L] in
theorem face_linear (hL : 2 ≤ L) (z : LatticeSite L) (i j : Fin 4) (hij : i ≠ j) :
    LinearAt (z,i) (face z i j) := by
  intro g a hg u
  have h₁ : (latticeShift z i,j) ≠ (z,i) :=
    fun h => hij.symm (congrArg Prod.snd h)
  have h₂ : (latticeShift z j,i) ≠ (z,i) :=
    fun h => latticeShift_ne_self hL z j (congrArg Prod.fst h)
  have h₃ : (z,j) ≠ (z,i) := fun h => hij.symm (congrArg Prod.snd h)
  have h (r : SUN 2) : face z i j (turn (z,i) r u) =
      halfReTr (r * plaquetteHolonomy u z i j) := by
    simp only [face,ContinuousMap.coe_mk,plaquetteHolonomy,turn,shear,if_true,
      if_neg h₁,if_neg h₂,if_neg h₃,ContinuousMap.const_apply,mul_assoc]
  rw [h,h]
  have ha := (hg.right (plaquetteHolonomy u z i j)).trace
  rw [one_mul] at ha
  change _ = 2*a*halfReTr (plaquetteHolonomy u z i j)
  linarith only [ha]

theorem plaquette (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (i j : Fin 4) (hij : i ≠ j) (he : (z,i) ∈ S)
    (Y : C(Ω,ℝ)) (hy : Supports ({(z,i)} : Finset (Link L))ᶜ Y) :
    let X := face z i j
    total β S x (X*X) ≤ 491520 * (1+|β|)^2 * total β S x ((X-Y)*(X-Y)) := by
  rw [show (491520:ℝ) * (1+|β|)^2 = cost β by unfold cost D; ring]
  exact single β hL S x _ he _ Y (face_linear hL z i j hij) hy

end Short
end R35.Twist
