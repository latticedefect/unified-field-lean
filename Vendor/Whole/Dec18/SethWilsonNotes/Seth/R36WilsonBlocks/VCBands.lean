import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFScale
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSDecay

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
/- Reuse the placement and tower proofs of VTScale / VTLayer in an isolated namespace.
RSLayer and LCScale independently defined R35.Twist.response.  The current
argument uses the original RSDecay and does not require any angular bins. -/
namespace R35.Twist.FrontBase

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- Test the inner Wilson average against any observable fixed by the
inner refresh, retaining the entire mass on the outer fiber. -/
theorem sub_cross (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (X Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) :
    total β S x (X * Y) = total β S x (conditionalMean β R X * Y) := by
  have he (F : C(Ω,ℝ)) : total β S x (F * Y) =
      refresh S (Y * refresh R (F * mass β)) x := by
    rw [← pull R Y _ hy, haar_union, Finset.union_eq_left.mpr hr, mul_comm F, ← mul_assoc]
    rfl
  rw [he, he, mean_fiber β R X]

theorem sub_total (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (X : C(Ω,ℝ)) : total β S x X = total β S x (conditionalMean β R X) := by
  simpa only [mul_one] using sub_cross β S R x hr X 1 (fun _ _ _ => rfl)

/-- Leave only the opposite spatial rim and the pinned exterior fixed. -/
def interiorOf (A B : Finset (Link L)) := (A ∪ B) \ spatialRim 0 B A

theorem exclusive_distance {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (ha : ¬ Apart i j) (t u : ZMod (n*h))
    (ht : Hits h j t) (hti : ¬ Hits h i t) (hu : Hits h i u) (huj : ¬ Hits h j u)
    (k : ℕ) (hk : k < h) :
    t + (k : ZMod (n*h)) ≠ u ∧ u + (k : ZMod (n*h)) ≠ t := by
  have size := Nat.mul_le_mul_right h hn
  have forward (a b : Fin n) (p q : ZMod (n*h))
      (hab : a.val.succ = b.val ∨ a.val.succ = n + b.val)
      (hp : Hits h b p) (hpa : ¬ Hits h a p) (hq : Hits h a q) (hqb : ¬ Hits h b q) :
      p + (k : ZMod (n*h)) ≠ q ∧ q + (k : ZMod (n*h)) ≠ p := by
    have shift (r : ℕ) : ((b.val*h+r : ℕ) : ZMod (n*h)) =
        ((a.val*h+(h+r) : ℕ) : ZMod (n*h)) := by
      rw [← Nat.add_assoc, ← Nat.succ_mul]
      rcases hab with he | he
      · rw [he]
      · rw [he, Nat.add_mul, Nat.add_assoc]
        simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
    obtain ⟨s, hs, hsp⟩ := hp
    obtain ⟨r, hr, hrq⟩ := hq
    rw [shift] at hsp
    have hlow : 2*h-1 ≤ h+s := le_of_not_gt fun hlt => hpa ⟨h+s, hlt, hsp⟩
    have hhigh : r < h := by
      by_contra! hge
      apply hqb
      refine ⟨r-h, by omega, ?_⟩
      rw [shift, Nat.add_sub_of_le hge, hrq]
    have inj (v w : ℕ) (hv : v < n*h) (hw : w < n*h)
        (he : ((a.val*h+v : ℕ) : ZMod (n*h)) = ((a.val*h+w : ℕ) : ZMod (n*h))) :
        v = w := by
      rw [Nat.cast_add, Nat.cast_add] at he
      have hvw := congrArg ZMod.val (add_left_cancel he)
      rw [ZMod.val_natCast_of_lt hv, ZMod.val_natCast_of_lt hw] at hvw
      exact hvw
    constructor
    · intro he
      rw [← hsp, ← hrq, ← Nat.cast_add, Nat.add_assoc] at he
      have hbad := inj (h+s+k) r (by omega) (by omega) he
      omega
    · intro he
      rw [← hsp, ← hrq, ← Nat.cast_add, Nat.add_assoc] at he
      have hbad := inj (r+k) (h+s) (by omega) (by omega) he
      omega
  have hne : i ≠ j := fun he => hti (he.symm ▸ ht)
  unfold Apart at ha
  by_cases h : i.val.succ = j.val ∨ i.val.succ = n + j.val
  · exact forward i j t u h ht hti hu huj
  · exact (forward j i u t (by omega) hu huj ht hti).symm



/-- The time band of radius k, clipped to the original fiber. -/
def timeBand (S : Finset (Link L)) (t : ZMod L) (k : ℕ) : Finset (Link L) := by
  classical
  exact S.filter fun e => ∃ a : ℕ, a ≤ k ∧
    (t + (a : ZMod L) = e.1 0 ∨ e.1 0 + (a : ZMod L) = t)

omit [NeZero L] in
theorem band_mono (S : Finset (Link L)) (t : ZMod L) : Monotone (timeBand S t) := by
  intro j k hj e he
  unfold timeBand at *
  obtain ⟨hs,a,ha,h⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hs,a,ha.trans hj,h⟩

theorem band_inside {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (ha : ¬ Apart i j) (t : ZMod (n*h))
    (ht : Hits h j t) (hti : ¬ Hits h i t) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    timeBand (A ∪ B) t (h-1) ⊆ interiorOf A B := by
  intro A B e he
  unfold timeBand at he
  obtain ⟨hs,k,hk,heq⟩ := Finset.mem_filter.mp he
  refine Finset.mem_sdiff.mpr ⟨hs, fun hbad => ?_⟩
  have ho : e ∉ B := Finset.mem_compl.mp (rim_out B A
    (Finset.mem_inter.mp (Finset.mem_filter.mp hbad).1).1)
  have hu : Hits h i (e.1 0) := (mem_mask 0 i e).mp ((Finset.mem_union.mp hs).resolve_right ho)
  have hv : ¬ Hits h j (e.1 0) := fun h' => ho ((mem_mask 0 j e).mpr h')
  have hd := exclusive_distance hn hh i j ha t (e.1 0) ht hti hu hv k (by omega)
  exact heq.elim hd.1 hd.2


end R35.Twist.FrontBase

namespace R35.Twist
open R35.Twist.FrontBase

variable {L : ℕ}

def frontBand (S F : Finset (Link L)) (k : ℕ) : Finset (Link L) :=
  F.biUnion (fun e => timeBand S (e.1 0) k)

theorem front_mono (S F : Finset (Link L)) : Monotone (frontBand S F) := by
  intro j k hj e he
  obtain ⟨f,hf,h⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨f,hf,band_mono S (f.1 0) hj h⟩

theorem front_sub (S F : Finset (Link L)) (k : ℕ) : frontBand S F k ⊆ S := by
  intro e he
  obtain ⟨f,_,h⟩ := Finset.mem_biUnion.mp he
  unfold timeBand at h
  exact (Finset.mem_filter.mp h).1

theorem front_start (S F : Finset (Link L)) (hf : F ⊆ S) (k : ℕ) :
    F ⊆ frontBand S F k := by
  intro e he
  refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
  unfold timeBand
  exact Finset.mem_filter.mpr ⟨hf he, 0, Nat.zero_le k, Or.inl (by simp)⟩

theorem front_inside {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (ha : ¬ Apart i j) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    frontBand (A ∪ B) (spatialRim 0 A B) (h-1) ⊆ interiorOf A B := by
  intro A B e he
  obtain ⟨f,hf,hband⟩ := Finset.mem_biUnion.mp he
  obtain ⟨hr,hs⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hf).1
  have ho : f ∉ A := Finset.mem_compl.mp (rim_out A B hr)
  have ht : Hits h j (f.1 0) := (mem_mask 0 j f).mp ((Finset.mem_union.mp hs).resolve_left ho)
  have hti : ¬ Hits h i (f.1 0) := fun h' => ho ((mem_mask 0 i f).mpr h')
  exact band_inside hn hh i j ha _ ht hti hband

end R35.Twist
