import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSlice

set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3 R35.Spokes YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Ward

variable {L : ℕ} {A B : Finset (Link L)} {g h : LatticeConfig 2 L} {s t : ZMod L}

/-- Left multiplication on specified links by arbitrary SU(2) elements. -/
def On (A : Finset (Link L)) (g : LatticeConfig 2 L) : Prop :=
  ∀ e : Link L, e ∉ A → g e.1 e.2 = 1

theorem On.inv (hg : On A g) : On A g⁻¹ := by
  intro e he
  simp only [Pi.inv_apply, hg e he, inv_one]

def Spatial (s : ZMod L) (A : Finset (Link L)) : Prop :=
  ∀ e ∈ A, e.1 0 = s ∧ e.2 ≠ 0

def Silent (t : ZMod L) (g : LatticeConfig 2 L) : Prop :=
  ∀ (x : LatticeSite L) (i : Fin 4), x 0 = t → i ≠ 0 → g x i = 1

theorem On.silent (hg : On A g) (ha : Spatial s A) (hst : s ≠ t) : Silent t g := by
  intro x i hx _
  exact hg (x,i) fun he => hst ((ha (x,i) he).1.symm.trans hx)

theorem silent_probe (hg : Silent t g) (J : C(Slice 0 t, ℝ)) (U : LatticeConfig 2 L) :
    probe J (g * U) = probe J U := by
  apply congrArg J
  funext x i
  change g x.val i.val * U x.val i.val = U x.val i.val
  rw [hg _ _ x.property i.property, one_mul]

theorem probe_invariant (hg : On A g) (ha : Spatial s A) (hst : s ≠ t)
    (J : C(Slice 0 t, ℝ)) (U : LatticeConfig 2 L) : probe J (g * U) = probe J U :=
  silent_probe (hg.silent ha hst) J U

def singleTurn (e : Link L) (a : SUN 2) : LatticeConfig 2 L :=
  fun x i => if (x,i) = e then a else 1

theorem single_on (e : Link L) (a : SUN 2) : On {e} (singleTurn e a) := by
  rintro ⟨x,i⟩ he
  exact if_neg (fun h => he (Finset.mem_singleton.mpr h))

theorem single_spatial (e : Link L) (hi : e.2 ≠ 0) : Spatial (e.1 0) {e} := by
  intro k hk
  rw [Finset.mem_singleton.mp hk]
  exact ⟨rfl, hi⟩

variable [NeZero L]

/-- This condition uses the actual periodic plaquettes, so parallel
neighbours that occur together twice at L = 2 are also excluded. -/
def Separated (A B : Finset (Link L)) : Prop :=
  Disjoint A B ∧ ∀ p ∈ faces L, Disjoint (plaqLinks p.1 p.2.1 p.2.2) A ∨
    Disjoint (plaqLinks p.1 p.2.1 p.2.2) B

theorem Separated.symm (hd : Separated A B) : Separated B A :=
  ⟨hd.1.symm, fun p hp => (hd.2 p hp).symm⟩

theorem single_separated (e f : Link L) (hne : e ≠ f)
    (hoff : ∀ p ∈ faces L, e ∈ plaqLinks p.1 p.2.1 p.2.2 →
      f ∉ plaqLinks p.1 p.2.1 p.2.2) : Separated {e} {f} := by
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro k he hf
    exact hne ((Finset.mem_singleton.mp he).symm.trans (Finset.mem_singleton.mp hf))
  intro p hp
  by_cases he : e ∈ plaqLinks p.1 p.2.1 p.2.2
  · exact Or.inr (Finset.disjoint_right.mpr fun k hk =>
      (Finset.mem_singleton.mp hk).symm ▸ hoff p hp he)
  · exact Or.inl (Finset.disjoint_right.mpr fun k hk =>
      (Finset.mem_singleton.mp hk).symm ▸ he)

theorem local_commute (hg : On A g) (hh : On B h) (hd : Separated A B) : Commute g h := by
  show g * h = h * g
  funext x i
  change g x i * h x i = h x i * g x i
  by_cases ha : (x,i) ∈ A
  · have he : h x i = 1 := hh (x,i) (Finset.disjoint_left.mp hd.1 ha)
    rw [he, mul_one, one_mul]
  · have he : g x i = 1 := hg (x,i) ha
    rw [he, mul_one, one_mul]

omit [NeZero L] in
private theorem off_face (hg : On A g) (p : FaceId L)
    (hd : Disjoint (plaqLinks p.1 p.2.1 p.2.2) A) (U : LatticeConfig 2 L) :
    contribution (g * U) p = contribution U p := by
  apply R35.Cut.contribution_congr
  intro k hk
  simp only [Pi.mul_apply, hg k (Finset.disjoint_left.mp hd hk), one_mul]

/-- The finite action increment for the first turn is unchanged after
the second. This holds at every real coupling. -/
theorem action_change (β : ℝ) (hg : On A g) (hh : On B h) (hd : Separated A B)
    (U : LatticeConfig 2 L) :
    wilsonAction 2 L β (g * (h * U)) - wilsonAction 2 L β (h * U) =
      wilsonAction 2 L β (g * U) - wilsonAction 2 L β U := by
  simp only [action_faces, ← mul_sub, ← Finset.sum_sub_distrib]
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases hd.2 p hp with ha|hb
  · rw [off_face hg p ha, off_face hg p ha, sub_self, sub_self]
  · rw [← mul_assoc, (local_commute hg hh hd).eq, mul_assoc, off_face hh p hb, off_face hh p hb]

theorem rate_invariant (β : ℝ) (hg : On A g) (hh : On B h) (hd : Separated A B)
    (U : LatticeConfig 2 L) : rate β g (h * U) = rate β g U := by
  rw [rate_ratio, rate_ratio, action_change β hg hh hd]

end R35.Ward
