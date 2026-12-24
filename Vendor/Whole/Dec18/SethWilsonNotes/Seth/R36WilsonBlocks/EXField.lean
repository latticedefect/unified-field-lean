import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXCircle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXMask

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

def origin (L : ℕ) : LatticeSite L := Pi.single (0 : Fin 4) (-1)

def clock (v : LatticeSite L) := (v 0 + 1).val

def pitch (N L : ℕ) : ℝ := Real.pi / ((N*L:ℕ):ℝ)

def topRow (N L t s : ℕ) : ℝ :=
  if t = N ∧ s+1 = L then Real.pi else 0

def timeRow (N L t s : ℕ) : ℝ :=
  if t+1 = N then -(s:ℝ) * (N:ℝ) * pitch N L else 0

def spaceRow (N L t s : ℕ) : ℝ :=
  if t < N then (t:ℝ) * pitch N L else topRow N L t s

def transverse (v : LatticeSite L) : ℝ := if v 2 = 0 then Real.pi/2 else 0

def boundaryAngle (N : ℕ) (v : LatticeSite L) (d : Fin 4) : ℝ :=
  if d = 1 then topRow N L (clock v) (v 1).val
  else if d = 2 then transverse v else 0

def slabAngle (N : ℕ) (v : LatticeSite L) (d : Fin 4) : ℝ :=
  if d = 0 then timeRow N L (clock v) (v 1).val
  else if d = 1 then spaceRow N L (clock v) (v 1).val
  else if d = 2 then transverse v else 0

def boundary (N : ℕ) : LatticeConfig 2 L := fun v d => diagU (boundaryAngle N v d)

def slab (N : ℕ) : LatticeConfig 2 L := fun v d => diagU (slabAngle N v d)

omit [NeZero L] in
theorem clock_pt {v : LatticeSite L} (hv : v 0 = -1) {t : ℕ} (ht : t < L) (s : ℕ) :
    clock (pt v t s) = t := by
  simp only [clock, pt, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne
    (by decide : (0:Fin 4) ≠ 1), add_zero, hv]
  rw [add_comm (-1 : ZMod L), add_assoc, neg_add_cancel, add_zero, ZMod.val_natCast_of_lt ht]

omit [NeZero L] in
theorem space_pt {v : LatticeSite L} (hv : v 1 = 0) (t : ℕ) {s : ℕ} (hs : s < L) :
    (pt v t s 1).val = s := by
  simp only [pt, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne
    (by decide : (1:Fin 4) ≠ 0), hv, add_zero, zero_add, ZMod.val_natCast_of_lt hs]

theorem turned (N : ℕ) :
    turn 0 rot (boundary (L:=L) N) = boundary N := by
  funext v d
  change rot * flip 0 (boundary N) v d * rot⁻¹ = boundary N v d
  by_cases hm : d = 2 ∧ v 2 = 0
  · obtain ⟨rfl, hv⟩ := hm
    simpa [flip, boundary, boundaryAngle, transverse, hv] using rot_marker
  rw [flip, if_neg hm]
  have hc : boundary N v d = 1 ∨ boundary N v d = negI := by
    by_cases hd : d = 1
    · by_cases he : clock v = N ∧ (v 1).val + 1 = L
      · exact Or.inr (by simp [boundary, boundaryAngle, hd, topRow, he, diagU_pi])
      · exact Or.inl (by simp [boundary, boundaryAngle, hd, topRow, he, diagU_zero])
    left
    by_cases hd' : d = 2
    · have hy : v 2 ≠ 0 := fun h => hm ⟨hd',h⟩
      simp [boundary, boundaryAngle, hd', transverse, hy, diagU_zero]
    · simp [boundary, boundaryAngle, hd, hd', diagU_zero]
  rcases hc with hc | hc
  · simp [hc]
  · rw [hc, ← negI_comm rot, mul_assoc, mul_inv_cancel, mul_one]

theorem splice_slab {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1) :
    splice (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) (boundary (3*h)) (slab (3*h)) =
      slab (3*h) := by
  funext v d
  by_cases hm : 0 < clock v ∧ clock v < 3*h
  · exact if_pos ((free_time hn hh i j hi hj v d).mpr hm)
  have hs := mt (free_time hn hh i j hi hj v d).mp hm
  rw [splice, if_neg hs]
  have he : timeRow (3*h) (n*h) (clock v) (v 1).val = 0 := if_neg (by omega)
  have hf : spaceRow (3*h) (n*h) (clock v) (v 1).val = topRow (3*h) (n*h) (clock v) (v 1).val := by
    unfold spaceRow
    split
    · have hz : clock v = 0 := by omega
      simp [hz, topRow, show 0 ≠ 3*h by omega]
    · rfl
  by_cases hd : d = 0
  · simp [boundary, slab, boundaryAngle, slabAngle, hd, he]
  · simp only [boundary, slab, boundaryAngle, slabAngle, if_neg hd, hf]

omit [NeZero L] in
theorem boundary_loops {N : ℕ} (hN : 0 < N) (hn : N < L) (v : LatticeSite L)
    (ht : v 0 = -1) (hx : v 1 = 0) :
    phase (loop (boundary N) v 0) = 0 ∧ phase (loop (boundary N) v N) = Real.pi := by
  have he (t) (htt : t < L) (s) (hs : s < L) :
      boundary N (pt v t s) 1 = diagU (topRow N L t s) := by
    simp [boundary, boundaryAngle, clock_pt ht htt, space_pt hx _ hs]
  have pre (t) (htt : t < L) (k : ℕ) (hk : k < L) :
      horizontal (boundary N) v t k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [horizontal, ih (by omega), he _ htt k (by omega)]
      simp [topRow, show k+1 ≠ L by omega, diagU_zero]
  have atEnd (t) (htt : t < L) :
      loop (boundary N) v t = diagU (if t = N then Real.pi else 0) := by
    have hr : L-1 < L := by omega
    change horizontal (boundary N) v t L = _
    conv_lhs => arg 4; rw [← Nat.sub_add_cancel (show 1 ≤ L by omega)]
    rw [horizontal, pre t htt _ hr, he t htt _ hr, one_mul]
    simp [topRow, Nat.sub_add_cancel (show 1 ≤ L by omega)]
  rw [atEnd 0 (by omega), atEnd N hn, if_neg (by omega : 0 ≠ N), if_pos rfl,
    diagU_zero, phase_one]
  change _ ∧ Real.arccos (halfReTr (diagU Real.pi)) = Real.pi
  rw [diagU_cos, Real.cos_pi, Real.arccos_neg_one]
  exact ⟨rfl, rfl⟩

theorem boundary_marker (N : ℕ) (v : LatticeSite L) (hy : v 2 = 0) :
    halfReTr (marker (boundary N) v) = 0 := by
  have he (s) (hs : s < L) : boundary N (tp v s) 2 =
      diagU (if s = 0 then Real.pi/2 else 0) := by
    have ha : (s : ZMod L) = 0 ↔ s = 0 := by
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt hs, ZMod.val_zero] using congrArg ZMod.val h
      · rintro rfl
        simp
    simp [boundary, boundaryAngle, transverse, tp, hy, ha]
  have ht (s : ℕ) (hs : s ≤ L) (hp : 0 < s) :
      tran (boundary N) v s = diagU (Real.pi/2) := by
    induction s with
    | zero => omega
    | succ k ih =>
      rw [tran, he _ (by omega)]
      by_cases hk : k = 0
      · simp [hk, tran]
      · rw [ih (by omega) (by omega), if_neg hk, diagU_zero, mul_one]
  rw [marker, ht L le_rfl (NeZero.pos _), diagU_cos, Real.cos_pi_div_two]

end R35.Twist
