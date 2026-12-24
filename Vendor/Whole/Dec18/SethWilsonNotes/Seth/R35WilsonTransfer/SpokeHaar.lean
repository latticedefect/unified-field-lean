import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeBase

set_option autoImplicit false
set_option maxHeartbeats 220000

open MeasureTheory StatementsV3 R35.Cross YMCentre.StrongCoupling

noncomputable section
namespace R35.Spokes

local notation "G" => SUN 2

variable {L : ℕ}

private def pos (x : LatticeSite L) (g : V → G) : LatticeConfig 2 L :=
  fun y ρ => if h : ρ.val < 3 then
    if y = x then g (⟨ρ.val,h⟩,false) else 1
    else 1

private def neg (x : LatticeSite L) (g : V → G) : LatticeConfig 2 L :=
  fun y ρ => if h : ρ.val < 3 then
    if y = shiftBack x ρ then (g (⟨ρ.val,h⟩,true))⁻¹ else 1
    else 1

theorem continuous_spoke (x : LatticeSite L) :
    Continuous (fun U : LatticeConfig 2 L => spoke U x) := by
  apply continuous_pi
  intro v
  have hc (y : LatticeSite L) : Continuous (fun U : LatticeConfig 2 L => U y v.1.castSucc) :=
    (continuous_apply v.1.castSucc).comp (continuous_apply y)
  unfold spoke
  split
  · exact (hc _).inv
  · exact hc _

private theorem refill_mul (hL : 2 ≤ L) (x : LatticeSite L)
    (U : LatticeConfig 2 L) (g : V → G) :
    refill U x (g * spoke U x) = pos x g * U * neg x g := by
  funext y ρ
  by_cases h : ρ.val < 3
  · let i : Axis := ⟨ρ.val,h⟩
    have hr : ρ = i.castSucc := rfl
    rw [hr]
    by_cases hy : y = x
    · subst y
      simp only [refill_pos, Pi.mul_apply, spoke, Bool.false_eq_true, if_false]
      simp [pos, neg, i.isLt, Ne.symm (shiftBack_ne_self hL x i.castSucc)]
    by_cases he : y = shiftBack x i.castSucc
    · subst y
      simp only [refill_neg hL, Pi.mul_apply, spoke, if_true, mul_inv_rev, inv_inv]
      simp [pos, neg, i.isLt, shiftBack_ne_self hL]
    simp [refill, pos, neg, hy, he]
  simp [refill, pos, neg, h]

variable [NeZero L]

/-- Exact simultaneous Haar replacement of the six spatial links.
Right translation in the oriented spoke coordinates becomes left and
right multiplication on disjoint sets of lattice links. -/
theorem integral_refill (hL : 2 ≤ L) (x : LatticeSite L)
    {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) :
    (∫ U, F U ∂(latticeHaar 2 L)) =
      ∫ U, ∫ g, F (refill U x g) ∂vertexHaar ∂(latticeHaar 2 L) := by
  let hLeft : (Measure.pi fun _ : Fin 4 => sunHaar 2).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant _
  let hLeftU : (latticeHaar 2 L).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant (fun _ : LatticeSite L => Measure.pi (fun _ : Fin 4 => sunHaar 2))
  let hRight : (Measure.pi fun _ : Fin 4 => sunHaar 2).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant _
  let hRightU : (latticeHaar 2 L).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant (fun _ : LatticeSite L => Measure.pi (fun _ : Fin 4 => sunHaar 2))
  let f := fun (U : LatticeConfig 2 L) (g : V → G) => F (refill U x (g * spoke U x))
  have hc : Continuous (Function.uncurry f) :=
    hF.comp ((continuous_refill x).comp
      (continuous_fst.prodMk (continuous_snd.mul ((continuous_spoke x).comp continuous_fst))))
  have hg (g : V → G) :
      (∫ U, f U g ∂(latticeHaar 2 L)) = ∫ U, F U ∂(latticeHaar 2 L) := by
    unfold f
    simp_rw [refill_mul hL]
    exact (integral_mul_left_eq_self (μ := latticeHaar 2 L)
      (fun U => F (U * neg x g)) (pos x g)).trans
        (integral_mul_right_eq_self (μ := latticeHaar 2 L) F (neg x g))
  have hu (U : LatticeConfig 2 L) :
      (∫ g, f U g ∂vertexHaar) = ∫ g, F (refill U x g) ∂vertexHaar :=
    integral_mul_right_eq_self (μ := vertexHaar) (fun g => F (refill U x g)) (spoke U x)
  simp_rw [← hu]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [hg]
  rw [integral_const, probReal_univ, one_smul]

end R35.Spokes
