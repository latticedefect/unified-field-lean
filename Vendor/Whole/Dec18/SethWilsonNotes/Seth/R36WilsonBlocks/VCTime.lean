import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCBands

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist
open R35.Twist.FrontBase

theorem front_row {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (ha : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (k : ℕ) (hk : k < h-1) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let D := frontBand (A ∪ B) (B \ A)
    ∀ e ∈ D (k+1) \ D k, e.1 0 = ((j.val*h+(h+k) : ℕ) : ZMod (n*h)) := by
  intro A B D e he
  have size := Nat.mul_le_mul_right h hn
  have shift (r : ℕ) : ((i.val*h+r : ℕ) : ZMod (n*h)) =
      ((j.val*h+(h+r) : ℕ) : ZMod (n*h)) := by
    rw [← Nat.add_assoc, ← Nat.succ_mul]
    rcases ha with h₁ | h₁
    · rw [h₁]
    · rw [h₁, Nat.add_mul, Nat.add_assoc]
      simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
  have inj (v w : ℕ) (hv : v < n*h) (hw : w < n*h)
      (heq : ((j.val*h+v : ℕ) : ZMod (n*h)) = ((j.val*h+w : ℕ) : ZMod (n*h))) :
      v = w := by
    rw [Nat.cast_add, Nat.cast_add] at heq
    have hvw := congrArg ZMod.val (add_left_cancel heq)
    rw [ZMod.val_natCast_of_lt hv, ZMod.val_natCast_of_lt hw] at hvw
    exact hvw
  obtain ⟨hnew,hold⟩ := Finset.mem_sdiff.mp he
  obtain ⟨f,hf,hband⟩ := Finset.mem_biUnion.mp hnew
  unfold timeBand at hband
  obtain ⟨hs,a,ha',heq⟩ := Finset.mem_filter.mp hband
  have hei : e ∈ A := by
    by_contra hnot
    apply hold
    refine front_start (A ∪ B) (B \ A) (fun _ h' =>
      Finset.mem_union_right _ (Finset.mem_sdiff.mp h').1) k ?_
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hs).resolve_left hnot, hnot⟩
  obtain ⟨s,hse,hse'⟩ := (mem_mask 0 i e).mp hei
  rw [shift] at hse'
  obtain ⟨hfj,hfi⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨r,hr,hrf⟩ := (mem_mask 0 j f).mp hfj
  have hsmall : r < h := by
    by_contra! hge
    apply hfi
    refine (mem_mask 0 i f).mpr ⟨r-h, by omega, ?_⟩
    rw [shift, Nat.add_sub_of_le hge, hrf]
  have hle : s ≤ k := by
    rcases heq with h₁ | h₁
    · rw [← hrf, ← hse', ← Nat.cast_add, Nat.add_assoc] at h₁
      have ht := inj (r+a) (h+s) (by omega) (by omega) h₁
      omega
    · rw [← hrf, ← hse', ← Nat.cast_add, Nat.add_assoc] at h₁
      have ht := inj (h+s+a) r (by omega) (by omega) h₁
      omega
  have heq' : s = k := by
    by_contra hsne
    let g : Link (n*h) := (fun _ => ((j.val*h+(h-1) : ℕ) : ZMod (n*h)), 0)
    have hg : g ∈ B \ A := by
      refine Finset.mem_sdiff.mpr ⟨(mem_mask 0 j g).mpr ⟨h-1, by omega, rfl⟩, ?_⟩
      intro hgi
      obtain ⟨v,hv,hvg⟩ := (mem_mask 0 i g).mp hgi
      rw [shift] at hvg
      have ht := inj (h+v) (h-1) (by omega) (by omega) hvg
      omega
    apply hold
    refine Finset.mem_biUnion.mpr ⟨g,hg,?_⟩
    unfold timeBand
    refine Finset.mem_filter.mpr ⟨hs,s+1,by omega,Or.inl ?_⟩
    change ((j.val*h+(h-1) : ℕ) : ZMod (n*h)) + ((s+1 : ℕ) : ZMod (n*h)) = e.1 0
    rw [← Nat.cast_add, Nat.add_assoc, show h-1+(s+1) = h+s by omega, hse']
  rw [← heq']
  exact hse'.symm

end R35.Twist
