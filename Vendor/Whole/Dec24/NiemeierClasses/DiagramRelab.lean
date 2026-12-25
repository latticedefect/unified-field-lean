import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.FrameCert

/-!
# A decomposed diagram is a relabelling of `diagOf` of its list of components

Tom, 2026-12-24 (the Niemeier job, item 4, step 3). Orthogonal sums of diagrams are commutative and associative up to
relabelling, with the empty diagram as unit (`relab_comm`, `relab_assoc`, `relab_empty_right`, `relab_empty_left`). Hence:

* **`relab_diagOf`**: `Decomp D cs` gives a relabelling of `D` onto `diagOf cs`.
* **`relab_perm`**: a permutation of the components gives a relabelling `diagOf cs ≅ diagOf cs'`.
* **`relab_class`**: for an even unimodular lattice of class `i` (`rootClass`), a simple system whose diagram is a
  relabelling of `diagOf` of the table's list of components of class `i`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp
open RH.PlaneJoins (rL)

variable {a b c : ℕ}

theorem Relab.refl' {n : ℕ} (D : Diagram n) : Relab D D (Equiv.refl _) := fun _ _ => rfl

theorem Relab.symm' {n m : ℕ} {D : Diagram n} {D' : Diagram m} {e : Fin m ≃ Fin n} (h : Relab D D' e) :
    Relab D' D e.symm := fun i j => by rw [← h, e.apply_symm_apply, e.apply_symm_apply]

theorem relab_comm (D1 : Diagram a) (D2 : Diagram b) : Relab (sumD D1 D2) (sumD D2 D1) (finAddFlip (m := b) (n := a)) := by
  intro i j
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;> refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
    simp [finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]

/-- The values of the associativity relabelling. -/
def assocE (a b c : ℕ) : Fin (a + (b + c)) ≃ Fin (a + b + c) := finCongr (Nat.add_assoc a b c).symm

theorem cases3 (i : Fin (a + (b + c))) : (∃ x : Fin a, i = Fin.castAdd (b + c) x) ∨
    (∃ y : Fin b, i = Fin.natAdd a (Fin.castAdd c y)) ∨ (∃ z : Fin c, i = Fin.natAdd a (Fin.natAdd b z)) := by
  refine Fin.addCases (fun x => Or.inl ⟨x, rfl⟩) (fun w => ?_) i
  exact Fin.addCases (fun y => Or.inr (Or.inl ⟨y, rfl⟩)) (fun z => Or.inr (Or.inr ⟨z, rfl⟩)) w

theorem assocE_1 (x : Fin a) : assocE a b c (Fin.castAdd (b + c) x) = Fin.castAdd c (Fin.castAdd b x) :=
  Fin.ext (by simp [assocE])

theorem assocE_2 (y : Fin b) : assocE a b c (Fin.natAdd a (Fin.castAdd c y)) = Fin.castAdd c (Fin.natAdd a y) :=
  Fin.ext (by simp [assocE])

theorem assocE_3 (z : Fin c) : assocE a b c (Fin.natAdd a (Fin.natAdd b z)) = Fin.natAdd (a + b) z :=
  Fin.ext (by simp [assocE]; omega)

theorem relab_assoc (D1 : Diagram a) (D2 : Diagram b) (D3 : Diagram c) :
    Relab (sumD (sumD D1 D2) D3) (sumD D1 (sumD D2 D3)) (assocE a b c) := by
  intro i j
  rcases cases3 i with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases cases3 j with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    simp [assocE_1, assocE_2, assocE_3]

theorem relab_empty_right {n : ℕ} (D : Diagram n) :
    Relab D (sumD D emptyDiag) (finCongr (Nat.add_zero n)) := by
  intro i j
  refine Fin.addCases (fun x => ?_) (fun x => x.elim0) i
  refine Fin.addCases (fun y => ?_) (fun y => y.elim0) j
  simp only [sumD_ll]
  rfl

theorem relab_empty_left {n : ℕ} (D : Diagram n) :
    Relab D (sumD emptyDiag D) (finCongr (Nat.zero_add n)) := by
  intro i j
  refine Fin.addCases (fun x => x.elim0) (fun x => ?_) i
  refine Fin.addCases (fun y => y.elim0) (fun y => ?_) j
  simp only [sumD_rr]
  congr 1 <;> exact Fin.ext (by simp)

theorem relab_append : ∀ cs1 cs2 : List RootComp, ∃ e : Fin (rkL (cs1 ++ cs2)) ≃ Fin (rkL cs1 + rkL cs2),
    Relab (sumD (diagOf cs1) (diagOf cs2)) (diagOf (cs1 ++ cs2)) e
  | [], cs2 => ⟨_, Relab.symm' (relab_empty_left (diagOf cs2))⟩
  | c :: cs1, cs2 => by
    obtain ⟨e, he⟩ := relab_append cs1 cs2
    exact ⟨_, (relab_assoc (compDiag c) (diagOf cs1) (diagOf cs2)).trans (Relab.sum (Relab.refl' _) he)⟩

/-- **A decomposed diagram is a relabelling of `diagOf` of its components.** -/
theorem relab_diagOf {m : ℕ} {D : Diagram m} {cs : List RootComp} (h : Decomp D cs) :
    ∃ e : Fin (rkL cs) ≃ Fin m, Relab D (diagOf cs) e := by
  induction h with
  | nil D' => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | single D' c e h => exact ⟨_, h.trans (relab_empty_right (compDiag c))⟩
  | split D' D1 D2 e h cs1 cs2 _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    obtain ⟨e3, h3⟩ := relab_append cs1 cs2
    exact ⟨_, (h.trans (Relab.sum h1 h2)).trans h3⟩

/-- **Permuting the components relabels the diagram.** -/
theorem relab_perm {cs cs' : List RootComp} (h : cs.Perm cs') :
    ∃ e : Fin (rkL cs') ≃ Fin (rkL cs), Relab (diagOf cs) (diagOf cs') e := by
  induction h with
  | nil => exact ⟨Equiv.refl _, Relab.refl' _⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨_, Relab.sum (Relab.refl' (compDiag x)) he⟩
  | swap x y l =>
    have h1 := Relab.symm' (relab_assoc (compDiag y) (compDiag x) (diagOf l))
    have h2 := Relab.sum (relab_comm (compDiag y) (compDiag x)) (Relab.refl' (diagOf l))
    have h3 := relab_assoc (compDiag x) (compDiag y) (diagOf l)
    exact ⟨_, (h1.trans h2).trans h3⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    exact ⟨_, h1.trans h2⟩

theorem coxeter_pos' : ∀ i : Fin 24, i ≠ 23 → 0 < (niemeier.get i).coxeter := by decide

variable {A : AddSubgroup V24}

/-- **A lattice of class `i` has a simple system on `diagOf` of the table's components of class `i`.** -/
theorem relab_class (hA : GoodLatN A) {i : Fin 24} (hi : rootClass A i) :
    ∃ (S : SimpleSystem24 A) (e : Fin (rkL (niemeier.get i).comps) ≃ Fin S.n),
      Relab S.D (diagOf (niemeier.get i).comps) e := by
  have hN : rL A 1 ≠ 0 := by
    rw [hi.2.1]
    have := coxeter_pos' i hi.1
    omega
  obtain ⟨j, hj, S, cs, hdec, hperm⟩ := exists_rootClass hA hN
  obtain rfl := rootClass_unique hj hi
  obtain ⟨e1, h1⟩ := relab_diagOf hdec
  obtain ⟨e2, h2⟩ := relab_perm hperm
  exact ⟨S, _, h1.trans h2⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.relab_comm
#print axioms RH.NiemeierClasses.relab_assoc
#print axioms RH.NiemeierClasses.relab_append
#print axioms RH.NiemeierClasses.relab_diagOf
#print axioms RH.NiemeierClasses.relab_perm
#print axioms RH.NiemeierClasses.relab_class
