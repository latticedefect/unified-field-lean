import Vendor.Whole.Dec24.WittRoots.RootBoundCore
import Vendor.Whole.Dec24.WittRoots.RootBoundE

/-!
# WittRoots: the root bound `30 n` and its equality case in rank 16

The targets `RootBound` and `RootBound480` of `Interface.lean`, from `ClassifyConnected` (the ADE list, `Classify.lean`):

* **`rootBound`**: a positive-definite diagram on `n ≤ 16` nodes has finitely many roots, at most `30 n`;
* **`rootBound480`**: one on 16 nodes with at least 480 roots is `E₈ + E₈` or `D₁₆`.

The counts of the connected pieces are in `RootBoundCore.lean` (`A_k`: `k(k + 1)`, `D_k`: `2k(k − 1)`, through `ℤᵏ⁺¹` and
`ℤᵏ`) and `RootBoundE.lean` (`E₆, E₇, E₈`: 72, 126, 240, from the tree's `RH.E8Hodge.e8_roots_card_vendored`). Each is at
most `30 k` for `k ≤ 16`, with equality only for `E₈` and `D₁₆`. This file joins the pieces:

* `sumD D₁ D₂`: the diagram on `Fin (a + b)` with no edge between the two blocks; `quad_sumD`: its form is the sum of the
  two; **`roots_sumD`**: a root of it is a root of one block, zero on the other (the form is even and at least 2 off `0`,
  so 2 splits only as `2 + 0`); `card_sumD`: so the roots add up; `posDef_of_sumD`: both blocks are positive definite.
* **`exists_split`**: a diagram that is not connected is, relabelled, `sumD D₁ D₂` with both blocks nonempty (the nodes
  reachable from one node, and the rest).
* `Tight D`: `D` is empty, `E₈`, `E₈ + E₈` or `D₁₆` (relabelled). **`main`**: by strong induction on `n`, a positive-definite
  diagram on `n ≤ 16` nodes has finitely many roots, at most `30 n`, and with exactly `30 n` it is `Tight`.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix Finset

namespace Diagram

variable {k n m a b : ℕ}

/-! ## Orthogonal sums -/

/-- `D₁` on the nodes `0, …, a − 1` and `D₂` on `a, …, a + b − 1`, with no edge between them. -/
def sumD (D1 : Diagram a) (D2 : Diagram b) : Diagram (a + b) where
  adj i j := Fin.addCases (motive := fun _ => Bool)
    (fun x => Fin.addCases (motive := fun _ => Bool) (fun y => D1.adj x y) (fun _ => false) j)
    (fun x => Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun y => D2.adj x y) j) i
  symm i j := by
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;> refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;> first | rfl | exact D1.symm _ _ | exact D2.symm _ _
  irrefl i := by
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;> simp only [Fin.addCases_left, Fin.addCases_right] <;>
      first | exact D1.irrefl _ | exact D2.irrefl _

section Sum

variable {D1 : Diagram a} {D2 : Diagram b}

@[simp] theorem sumD_ll (x y : Fin a) : (sumD D1 D2).adj (Fin.castAdd b x) (Fin.castAdd b y) = D1.adj x y := by
  simp [sumD]

@[simp] theorem sumD_lr (x : Fin a) (y : Fin b) : (sumD D1 D2).adj (Fin.castAdd b x) (Fin.natAdd a y) = false := by
  simp [sumD]

@[simp] theorem sumD_rl (x : Fin b) (y : Fin a) : (sumD D1 D2).adj (Fin.natAdd a x) (Fin.castAdd b y) = false := by
  simp [sumD]

@[simp] theorem sumD_rr (x y : Fin b) : (sumD D1 D2).adj (Fin.natAdd a x) (Fin.natAdd a y) = D2.adj x y := by
  simp [sumD]

theorem castAdd_ne_natAdd (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  omega

theorem cartan_sumD_ll (x y : Fin a) : (sumD D1 D2).cartan (Fin.castAdd b x) (Fin.castAdd b y) = D1.cartan x y := by
  simp [cartan]

theorem cartan_sumD_lr (x : Fin a) (y : Fin b) : (sumD D1 D2).cartan (Fin.castAdd b x) (Fin.natAdd a y) = 0 := by
  simp [cartan, castAdd_ne_natAdd]

theorem cartan_sumD_rl (x : Fin b) (y : Fin a) : (sumD D1 D2).cartan (Fin.natAdd a x) (Fin.castAdd b y) = 0 := by
  simp [cartan, Ne.symm (castAdd_ne_natAdd y x)]

theorem cartan_sumD_rr (x y : Fin b) : (sumD D1 D2).cartan (Fin.natAdd a x) (Fin.natAdd a y) = D2.cartan x y := by
  simp [cartan]

/-- The form of an orthogonal sum is the sum of the forms. -/
theorem quad_sumD (c : Fin (a + b) → ℤ) :
    (sumD D1 D2).quad c = D1.quad (fun x => c (Fin.castAdd b x)) + D2.quad (fun y => c (Fin.natAdd a y)) := by
  simp only [quad_eq, Fin.sum_univ_add, cartan_sumD_ll, cartan_sumD_lr, cartan_sumD_rl, cartan_sumD_rr, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]

theorem quad_append (c1 : Fin a → ℤ) (c2 : Fin b → ℤ) :
    (sumD D1 D2).quad (Fin.append c1 c2) = D1.quad c1 + D2.quad c2 := by
  rw [quad_sumD]
  simp only [Fin.append_left, Fin.append_right]

/-- **A root of an orthogonal sum lies in one block.** -/
theorem roots_sumD (h1 : D1.PosDef) (h2 : D2.PosDef) :
    (sumD D1 D2).roots = (fun c => Fin.append c 0) '' D1.roots ∪ (fun c => Fin.append 0 c) '' D2.roots := by
  ext c
  constructor
  · intro hc
    rw [mem_roots, quad_sumD] at hc
    set c1 : Fin a → ℤ := fun x => c (Fin.castAdd b x)
    set c2 : Fin b → ℤ := fun y => c (Fin.natAdd a y)
    have hc12 : Fin.append c1 c2 = c := Fin.append_castAdd_natAdd
    obtain ⟨r1, hr1⟩ := D1.quad_even c1
    obtain ⟨r2, hr2⟩ := D2.quad_even c2
    have n1 := quad_nonneg h1 c1
    have n2 := quad_nonneg h2 c2
    rcases (by omega : D1.quad c1 = 0 ∨ D2.quad c2 = 0) with h0 | h0
    · right
      refine ⟨c2, by rw [mem_roots]; omega, ?_⟩
      rw [← hc12, eq_zero_of_quad h1 h0]
    · left
      refine ⟨c1, by rw [mem_roots]; omega, ?_⟩
      rw [← hc12, eq_zero_of_quad h2 h0]
  · rintro (⟨c1, hc1, rfl⟩ | ⟨c2, hc2, rfl⟩)
    · rw [mem_roots, quad_append, quad_zero, add_zero]
      exact hc1
    · rw [mem_roots, quad_append, quad_zero, zero_add]
      exact hc2

/-- **The roots of an orthogonal sum add up.** -/
theorem card_sumD (h1 : D1.PosDef) (h2 : D2.PosDef) (f1 : D1.roots.Finite) (f2 : D2.roots.Finite) :
    (sumD D1 D2).roots.Finite ∧ (sumD D1 D2).roots.ncard = D1.roots.ncard + D2.roots.ncard := by
  rw [roots_sumD h1 h2]
  have i1 : Function.Injective fun c : Fin a → ℤ => (Fin.append c 0 : Fin (a + b) → ℤ) := fun c c' h =>
    funext fun x => by simpa using congrFun h (Fin.castAdd b x)
  have i2 : Function.Injective fun c : Fin b → ℤ => (Fin.append 0 c : Fin (a + b) → ℤ) := fun c c' h =>
    funext fun y => by simpa using congrFun h (Fin.natAdd a y)
  have hdisj : Disjoint ((fun c => Fin.append c 0) '' D1.roots) ((fun c => Fin.append 0 c) '' D2.roots) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c1, hc1, rfl⟩ ⟨c2, -, h⟩
    have h0 : c1 = 0 := funext fun x => by simpa using (congrFun h (Fin.castAdd b x)).symm
    rw [h0, mem_roots, quad_zero] at hc1
    exact absurd hc1 (by norm_num)
  refine ⟨(f1.image _).union (f2.image _), ?_⟩
  rw [Set.ncard_union_eq hdisj (f1.image _) (f2.image _), Set.ncard_image_of_injective _ i1,
    Set.ncard_image_of_injective _ i2]

/-- Both blocks of a positive-definite orthogonal sum are positive definite. -/
theorem posDef_of_sumD (h : (sumD D1 D2).PosDef) : D1.PosDef ∧ D2.PosDef := by
  constructor
  · intro c hc
    have hne : (Fin.append c 0 : Fin (a + b) → ℤ) ≠ 0 := fun h0 =>
      hc (funext fun x => by simpa using congrFun h0 (Fin.castAdd b x))
    have := h _ hne
    change 0 < (sumD D1 D2).quad _ at this
    rw [quad_append, quad_zero, add_zero] at this
    exact this
  · intro c hc
    have hne : (Fin.append 0 c : Fin (a + b) → ℤ) ≠ 0 := fun h0 =>
      hc (funext fun y => by simpa using congrFun h0 (Fin.natAdd a y))
    have := h _ hne
    change 0 < (sumD D1 D2).quad _ at this
    rw [quad_append, quad_zero, zero_add] at this
    exact this

end Sum

/-- Two relabellings side by side. -/
def sumEquiv {a' b' : ℕ} (e1 : Fin a' ≃ Fin a) (e2 : Fin b' ≃ Fin b) : Fin (a' + b') ≃ Fin (a + b) :=
  finSumFinEquiv.symm.trans ((e1.sumCongr e2).trans finSumFinEquiv)

@[simp] theorem sumEquiv_castAdd {a' b' : ℕ} (e1 : Fin a' ≃ Fin a) (e2 : Fin b' ≃ Fin b) (x : Fin a') :
    sumEquiv e1 e2 (Fin.castAdd b' x) = Fin.castAdd b (e1 x) := by
  simp [sumEquiv]

@[simp] theorem sumEquiv_natAdd {a' b' : ℕ} (e1 : Fin a' ≃ Fin a) (e2 : Fin b' ≃ Fin b) (x : Fin b') :
    sumEquiv e1 e2 (Fin.natAdd a' x) = Fin.natAdd a (e2 x) := by
  simp [sumEquiv]

theorem Relab.sum {a' b' : ℕ} {D1 : Diagram a} {D2 : Diagram b} {D1' : Diagram a'} {D2' : Diagram b'}
    {e1 : Fin a' ≃ Fin a} {e2 : Fin b' ≃ Fin b} (h1 : Relab D1 D1' e1) (h2 : Relab D2 D2' e2) :
    Relab (sumD D1 D2) (sumD D1' D2') (sumEquiv e1 e2) := by
  intro i j
  refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;> refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
    simp [h1 _ _, h2 _ _]

/-- **`E₈ + E₈` is the orthogonal sum of two `E₈`.** -/
theorem relab_e8e8 : Relab (sumD (eDiag 8) (eDiag 8)) e8e8 (Equiv.refl (Fin 16)) := by
  intro i j
  revert i j
  decide

/-! ## Splitting a diagram that is not connected -/

/-- The diagram `D` read on the nodes `f x`. -/
def comapB (D : Diagram n) (f : Fin m → Fin n) : Diagram m where
  adj x y := D.adj (f x) (f y)
  symm x y := D.symm (f x) (f y)
  irrefl x := D.irrefl (f x)

/-- **A diagram that is not connected is an orthogonal sum of two nonempty diagrams.** -/
theorem exists_split (D : Diagram n) (hD : ¬ D.Connected) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      ∃ (D1 : Diagram a) (D2 : Diagram b) (e : Fin (a + b) ≃ Fin n), Relab D (sumD D1 D2) e := by
  classical
  simp only [Connected, not_forall] at hD
  obtain ⟨i, j, hij⟩ := hD
  let p : Fin n → Prop := fun x => Relation.ReflTransGen (fun a b => D.adj a b = true) i x
  let eS := Fintype.equivFin {x // p x}
  let eT := Fintype.equivFin {x // ¬ p x}
  let e : Fin (Fintype.card {x // p x} + Fintype.card {x // ¬ p x}) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((eS.symm.sumCongr eT.symm).trans (Equiv.sumCompl p))
  have hcl : ∀ x y, p x → ¬ p y → D.adj x y = false := by
    intro x y hx hy
    by_contra h
    exact hy (hx.tail (by simpa using h))
  refine ⟨_, _, Fintype.card_pos_iff.2 ⟨⟨i, Relation.ReflTransGen.refl⟩⟩, Fintype.card_pos_iff.2 ⟨⟨j, hij⟩⟩,
    by simpa using Fintype.card_congr e, D.comapB fun x => (eS.symm x).1, D.comapB fun y => (eT.symm y).1, e, ?_⟩
  intro x y
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x <;> refine Fin.addCases (fun y => ?_) (fun y => ?_) y
  · simp [e, comapB]
  · simp only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, sumD_lr]
    exact hcl _ _ (eS.symm x).2 (eT.symm y).2
  · simp only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, sumD_rl]
    rw [D.symm]
    exact hcl _ _ (eS.symm y).2 (eT.symm x).2
  · simp [e, comapB]

/-! ## The induction -/

/-- `D` is empty, `E₈`, `E₈ + E₈` or `D₁₆`, up to relabelling: the diagrams with exactly `30 n` roots. -/
def Tight (D : Diagram n) : Prop :=
  n = 0 ∨ (∃ e : Fin 8 ≃ Fin n, Relab D (eDiag 8) e) ∨ (∃ e : Fin 16 ≃ Fin n, Relab D e8e8 e) ∨
    (∃ e : Fin 16 ≃ Fin n, Relab D (dDiag 16) e)

theorem arith_A (n : ℕ) (h1 : 0 < n) (h2 : n ≤ 16) : n * (n + 1) < 30 * n := by
  interval_cases n <;> norm_num

theorem arith_D (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 16) : 2 * n * (n - 1) ≤ 30 * n ∧ (30 * n ≤ 2 * n * (n - 1) → n = 16) := by
  interval_cases n <;> norm_num

theorem roots_empty (D : Diagram 0) : D.roots = ∅ := by
  ext c
  simp [mem_roots, quad_eq]

theorem card_eq_of_equiv {p q : ℕ} (e : Fin p ≃ Fin q) : p = q := by simpa using Fintype.card_congr e

/-- **The root bound with its equality case**, by strong induction on the number of nodes. -/
theorem main (hC : ClassifyConnected) : ∀ n : ℕ, n ≤ 16 → ∀ D : Diagram n, D.PosDef →
    D.roots.Finite ∧ D.roots.ncard ≤ 30 * n ∧ (D.roots.ncard = 30 * n → Tight D) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn D hD
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [roots_empty]
    exact ⟨Set.finite_empty, by simp, fun _ => Or.inl rfl⟩
  by_cases hconn : D.Connected
  · rcases hC n hpos hn D hconn hD with h | ⟨h4, h⟩ | ⟨hk, h⟩
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      obtain ⟨hf, hc⟩ := roots_aDiag n (hσ.posDef hD)
      rw [hσ.ncard] at hc
      have := arith_A n hpos hn
      exact ⟨hσ.finite_iff.1 hf, by omega, fun h' => by omega⟩
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      obtain ⟨hf, hc⟩ := roots_dDiag n (by omega) (hσ.posDef hD)
      rw [hσ.ncard] at hc
      have := arith_D n h4 hn
      refine ⟨hσ.finite_iff.1 hf, by omega, fun h' => ?_⟩
      have h16 : n = 16 := this.2 (by omega)
      subst h16
      exact Or.inr (Or.inr (Or.inr ⟨σ, hσ⟩))
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      rcases hk with rfl | rfl | rfl
      · obtain ⟨hf, hc⟩ := roots_eDiag6 (hσ.posDef hD)
        rw [hσ.ncard] at hc
        exact ⟨hσ.finite_iff.1 hf, by omega, fun h' => by omega⟩
      · obtain ⟨hf, hc⟩ := roots_eDiag7 (hσ.posDef hD)
        rw [hσ.ncard] at hc
        exact ⟨hσ.finite_iff.1 hf, by omega, fun h' => by omega⟩
      · obtain ⟨hf, hc⟩ := roots_eDiag8 (hσ.posDef hD)
        rw [hσ.ncard] at hc
        exact ⟨hσ.finite_iff.1 hf, by omega, fun _ => Or.inr (Or.inl ⟨σ, hσ⟩)⟩
  · obtain ⟨a, b, ha, hb, hab, D1, D2, e, he⟩ := exists_split D hconn
    obtain ⟨hP1, hP2⟩ := posDef_of_sumD (he.posDef hD)
    obtain ⟨f1, c1, t1⟩ := ih a (by omega) (by omega) D1 hP1
    obtain ⟨f2, c2, t2⟩ := ih b (by omega) (by omega) D2 hP2
    obtain ⟨fS, cS⟩ := card_sumD hP1 hP2 f1 f2
    have cD : D.roots.ncard = D1.roots.ncard + D2.roots.ncard := by rw [← he.ncard, cS]
    refine ⟨he.finite_iff.1 fS, by omega, fun h => ?_⟩
    have ha8 : ∃ g1 : Fin 8 ≃ Fin a, Relab D1 (eDiag 8) g1 := by
      rcases t1 (by omega) with h0 | ⟨g1, hg1⟩ | ⟨g1, -⟩ | ⟨g1, -⟩
      · omega
      · exact ⟨g1, hg1⟩
      · have := card_eq_of_equiv g1; omega
      · have := card_eq_of_equiv g1; omega
    have hb8 : ∃ g2 : Fin 8 ≃ Fin b, Relab D2 (eDiag 8) g2 := by
      rcases t2 (by omega) with h0 | ⟨g2, hg2⟩ | ⟨g2, -⟩ | ⟨g2, -⟩
      · omega
      · exact ⟨g2, hg2⟩
      · have := card_eq_of_equiv g2; omega
      · have := card_eq_of_equiv g2; omega
    obtain ⟨g1, hg1⟩ := ha8
    obtain ⟨g2, hg2⟩ := hb8
    have h16 : n = 16 := by
      have := card_eq_of_equiv g1
      have := card_eq_of_equiv g2
      omega
    subst h16
    exact Or.inr (Or.inr (Or.inl ⟨_, (he.trans (Relab.sum hg1 hg2)).trans relab_e8e8⟩))

end Diagram

open Diagram

/-- **The root bound**: a positive-definite diagram on `n ≤ 16` nodes has finitely many roots, at most `30 n`. -/
theorem rootBound (hC : ClassifyConnected) : RootBound := fun n hn D hD =>
  let h := main hC n hn D hD
  ⟨h.1, h.2.1⟩

/-- **The equality case**: a positive-definite diagram on 16 nodes with at least 480 roots is `E₈ + E₈` or `D₁₆`. -/
theorem rootBound480 (hC : ClassifyConnected) : RootBound480 := by
  intro D hD h480
  obtain ⟨-, hle, ht⟩ := main hC 16 le_rfl D hD
  rcases ht (by omega) with h0 | ⟨e, -⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · omega
  · have := card_eq_of_equiv e; omega
  · exact Or.inl ⟨e, he⟩
  · exact Or.inr ⟨e, he⟩

end RH.WittRoots

#print axioms RH.WittRoots.rootBound
#print axioms RH.WittRoots.rootBound480
