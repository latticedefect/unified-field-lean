import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXField

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)
noncomputable section
namespace R35.Twist
variable {L : ℕ} [NeZero L]

theorem diagU_inv (x : ℝ) : (diagU x)⁻¹ = diagU (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← diagU_add, add_neg_cancel, diagU_zero]

def curl (N : ℕ) (v : LatticeSite L) (d e : Fin 4) : ℝ :=
  slabAngle N v d + slabAngle N (latticeShift v d) e -
    slabAngle N (latticeShift v e) d - slabAngle N v e

omit [NeZero L] in
theorem slab_plaquette (N : ℕ) (v : LatticeSite L) (d e : Fin 4) :
    plaquetteHolonomy (slab N) v d e = diagU (curl N v d e) := by
  unfold plaquetteHolonomy slab curl
  rw [diagU_inv, diagU_inv, ← diagU_add, ← diagU_add, ← diagU_add, sub_eq_add_neg, sub_eq_add_neg]

theorem row_curl {N L t s : ℕ} (ht : t < N) (hs : s < L) :
    timeRow N L t s + spaceRow N L (t+1) s -
      timeRow N L t (if s+1 = L then 0 else s+1) - spaceRow N L t s = pitch N L := by
  by_cases hu : t+1 = N
  · subst N
    by_cases hv : s+1 = L
    · subst L
      have hpi : Real.pi = (↑s+1) * (↑t+1) * pitch (t+1) (s+1) := by
        unfold pitch
        push_cast
        field_simp
      simp only [timeRow, spaceRow, if_pos ht, lt_self_iff_false, if_false, topRow, and_self,
        if_true, Nat.cast_zero, Nat.cast_succ]
      linear_combination hpi
    · simp only [timeRow, spaceRow, if_pos ht, lt_self_iff_false, if_false, topRow, hv, and_false,
        if_true, Nat.cast_succ]
      ring
  · simp only [timeRow, spaceRow, if_pos ht, if_pos (by omega : t+1 < N), if_neg hu,
      Nat.cast_succ]
    ring

theorem space_next {v : LatticeSite L} (hv : v 1 = 0) (t : ℕ) {s : ℕ} (hs : s < L) :
    (pt v t (s+1) 1).val = if s+1 = L then 0 else s+1 := by
  split
  · next he => rw [he, pt_wrap, space_pt hv t (NeZero.pos _)]
  · exact space_pt hv t (by omega)

theorem tile_curl {N : ℕ} (hn : N < L) (v : LatticeSite L) (hv : v 0 = -1)
    (hx : v 1 = 0) (t s : ℕ) (ht : t < N) (hs : s < L) :
    curl N (pt v t s) 0 1 = pitch N L := by
  unfold curl
  rw [pt_time, pt_space]
  have ht' : t < L := by omega
  have hu : t+1 < L := by omega
  simp only [slabAngle, if_true, if_neg (by decide : (1:Fin 4) ≠ 0),
    clock_pt hv ht', clock_pt hv hu, space_pt hx t hs, space_pt hx (t+1) hs, space_next hx t hs]
  exact row_curl ht hs

theorem slab_budget {N : ℕ} (hn : N < L) (v : LatticeSite L) (hv : v 0 = -1)
    (hx : v 1 = 0) : cylinder (slab N) v N = budget L N := by
  have he (t s : ℕ) (ht : t < N) (hs : s < L) :
      halfReTr (plaquetteHolonomy (slab N) (pt v t s) 0 1) = Real.cos (pitch N L) := by
    rw [slab_plaquette, tile_curl hn v hv hx t s ht hs, diagU_cos]
  calc
    _ = ∑ _t ∈ Finset.range N, ∑ _s ∈ Finset.range L, (1-Real.cos (pitch N L)) := by
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
      exact congrArg (fun x : ℝ => 1-x) (he t s (Finset.mem_range.mp ht) (Finset.mem_range.mp hs))
    _ = _ := by simp [budget, pitch, mul_assoc]; ring

theorem rollover (v : LatticeSite L) :
    clock (latticeShift v 0) = 0 ∨ clock (latticeShift v 0) = clock v + 1 := by
  have he : clock (latticeShift v 0) = (((clock v + 1 : ℕ) : ZMod L)).val := by
    simp only [clock, latticeShift, Pi.add_apply, Pi.single_eq_same, Nat.cast_succ,
      ZMod.natCast_zmod_val]
  have hv : clock v < L := ZMod.val_lt _
  rw [he]
  by_cases ht : clock v + 1 = L
  · left
    rw [ht, ZMod.natCast_self, ZMod.val_zero]
  · exact Or.inr (ZMod.val_natCast_of_lt (by omega))

omit [NeZero L] in
theorem other_curl (N : ℕ) (v : LatticeSite L) (d e : Fin 4) (hd : d < e) (he : 2 ≤ e) :
    curl N v d e = 0 := by
  have h₀ : slabAngle N (latticeShift v d) e = slabAngle N v e := by
    have h0 : e ≠ 0 := by omega
    have h1 : e ≠ 1 := by omega
    by_cases h2 : e = 2
    · have hn : (2:Fin 4) ≠ d := by omega
      simp [slabAngle, h2, transverse, latticeShift, Pi.single_eq_of_ne hn]
    · simp only [slabAngle, if_neg h0, if_neg h1, if_neg h2]
  have h₁ : slabAngle N (latticeShift v e) d = slabAngle N v d := by
    have h0 : (0:Fin 4) ≠ e := by omega
    have h1 : (1:Fin 4) ≠ e := by omega
    by_cases h2 : d = 2
    · have hn : (2:Fin 4) ≠ e := by omega
      simp [slabAngle, h2, transverse, latticeShift, Pi.single_eq_of_ne hn]
    · simp only [slabAngle, if_neg h2, clock, latticeShift, Pi.add_apply,
        Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, add_zero]
  rw [curl, h₀, h₁]
  ring

end R35.Twist
