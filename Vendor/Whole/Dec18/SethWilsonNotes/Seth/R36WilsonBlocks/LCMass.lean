import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)
noncomputable section
namespace R35.Twist

private theorem edge_right (a b r : SUN 2) :
    phase (a*r * (b*r)⁻¹) = phase (a*b⁻¹) := by
  congr 1
  group

private theorem edge_left (a b r : SUN 2) :
    phase (r*a * (r*b)⁻¹) = phase (a*b⁻¹) := by
  rw [← phase_conj r (a*b⁻¹)]
  congr 1
  group

private theorem edge_inv (a b : SUN 2) :
    phase (a⁻¹ * (b⁻¹)⁻¹) = phase (a*b⁻¹) := by
  rw [← phase_inv (a⁻¹ * (b⁻¹)⁻¹), ← phase_conj a⁻¹ (a*b⁻¹)]
  congr 1
  group

private theorem edge_trace (a b : SUN 2) :
    |halfReTr a - halfReTr b| ≤ phase (a*b⁻¹) := by
  have hc (g : SUN 2) : halfReTr g = Real.cos (phase g) := (cos_phase g).symm
  rw [hc, hc]
  refine (Real.abs_cos_sub_cos_le _ _).trans (abs_le.mpr ?_)
  have ha := phase_mul (a*b⁻¹) b
  have hb := phase_mul (b*a⁻¹) a
  rw [inv_mul_cancel_right] at ha
  rw [inv_mul_cancel_right, show b*a⁻¹ = (a*b⁻¹)⁻¹ by group, phase_inv] at hb
  exact ⟨by linarith only [hb], by linarith only [ha]⟩

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- On an incident face the other three factors only translate or
conjugate the relative group element, possibly after inversion. -/
private theorem edge_face (hL : 2 ≤ L) (e : Link L) (u v : Ω)
    (hoff : ∀ j : Link L, j ≠ e → u j.1 j.2 = v j.1 j.2)
    (q : FaceId L) (hq : q ∈ nearFaces {e}) :
    phase (hol u q * (hol v q)⁻¹) = phase (u e.1 e.2 * (v e.1 e.2)⁻¹) := by
  obtain ⟨x,i,j⟩ := q
  have hq' : (x,i,j) ∈ faces L := (Finset.mem_filter.mp hq).1
  have hij : i < j := (faces_mem _).mp hq'
  have hp : e ∈ plaqLinks x i j := by
    by_contra hn
    apply (Finset.mem_filter.mp hq).2
    intro k hk
    apply Finset.mem_compl.mpr
    intro he
    rw [Finset.mem_singleton.mp he] at hk
    exact hn hk
  have fixed (y : LatticeSite L) (d : Fin 4) (h : (y,d) ≠ e) : u y d = v y d :=
    hoff (y,d) h
  have n₁₂ : (x,i) ≠ (latticeShift x i,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  have n₁₃ : (x,i) ≠ (latticeShift x j,i) :=
    fun h => latticeShift_ne_self hL x j (Prod.ext_iff.mp h).1.symm
  have n₁₄ : (x,i) ≠ (x,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  have n₂₃ : (latticeShift x i,j) ≠ (latticeShift x j,i) :=
    fun h => hij.ne (Prod.ext_iff.mp h).2.symm
  have n₂₄ : (latticeShift x i,j) ≠ (x,j) :=
    fun h => latticeShift_ne_self hL x i (Prod.ext_iff.mp h).1
  have n₃₄ : (latticeShift x j,i) ≠ (x,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  change phase (plaquetteHolonomy u x i j * (plaquetteHolonomy v x i j)⁻¹) = _
  unfold plaquetteHolonomy
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [fixed _ _ n₁₂.symm, fixed _ _ n₁₃.symm, fixed _ _ n₁₄.symm,
      edge_right, edge_right, edge_right]
  · rw [fixed _ _ n₁₂, fixed _ _ n₂₃.symm, fixed _ _ n₂₄.symm,
      edge_right, edge_right, edge_left]
  · rw [fixed _ _ n₁₃, fixed _ _ n₂₃, fixed _ _ n₃₄.symm,
      edge_right, edge_left, edge_inv]
  · rw [fixed _ _ n₁₄, fixed _ _ n₂₄, fixed _ _ n₃₄, edge_left, edge_inv]

theorem edge_log (β : ℝ) (hL : 2 ≤ L) (e : Link L) (u v : Ω)
    (hoff : ∀ j : Link L, j ≠ e → u j.1 j.2 = v j.1 j.2) :
    Real.exp (-(16 * |β| * phase (u e.1 e.2 * (v e.1 e.2)⁻¹))) * mass β u ≤ mass β v := by
  let d := phase (u e.1 e.2 * (v e.1 e.2)⁻¹)
  have hd : 0 ≤ d := Real.arccos_nonneg _
  let s := nearFaces {e}
  have hfar : piece β (faces L \ s) v = piece β (faces L \ s) u := by
    refine far_support β {e} v u ?_
    intro j hj
    exact (hoff j (fun he => Finset.mem_compl.mp hj (Finset.mem_singleton.mpr he))).symm
  have ht (q : FaceId L) (hq : q ∈ s) : |contribution v q - contribution u q| ≤ d := by
    have hh := edge_trace (hol u q) (hol v q)
    rw [edge_face hL e u v hoff q hq] at hh
    unfold contribution
    rw [show 1 - halfReTr (hol v q) - (1 - halfReTr (hol u q)) =
      halfReTr (hol u q) - halfReTr (hol v q) by ring]
    exact hh
  let A := fun x : Ω => ∑ q ∈ s, contribution x q
  have hs : |A v - A u| ≤ 16*d := by
    unfold A
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast single_count e) hd
  have hb : β * (A v - A u) ≤ 16 * |β| * d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg β)).trans_eq (by ring)
  rw [mass_split β {e}, ContinuousMap.mul_apply, ContinuousMap.mul_apply, hfar,
    mul_left_comm (Real.exp _)]
  have hp : 0 ≤ piece β (faces L \ s) u := by
    change 0 ≤ Real.exp (-β * ∑ q ∈ faces L \ s, contribution u q)
    exact (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hp
  change Real.exp (-(16 * |β| * d)) * Real.exp (-β * A u) ≤ Real.exp (-β * A v)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hb]

end R35.Twist
