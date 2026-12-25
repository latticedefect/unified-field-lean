import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.Components24

/-!
# The classes of roots: an isometry invariant that fixes the root system

Tom, 2026-12-24 (the Niemeier job, item 4, step 2). Two roots of a set `R ⊂ ℚ²⁴` are in one class when a chain of
vectors of `R` with nonzero successive products joins them (`Conn`); `numClasses R` counts the classes. It depends only on
`R` and the dot product, so it is kept by isometries (`numClasses_image`).

* `numClasses_eq_of_label`, `numClasses_union`, `numClasses_one`, `numClasses_empty`: how to count classes.
* `Frame24.conn_of_connected`: in a frame on a connected diagram all roots are in one class: every root has a nonzero
  product with some simple root (else `C c = 0`), and simple roots joined by an edge have product `−2`.
* `compDiag_connected`: `A_k`, `D_k`, `E₆`, `E₇`, `E₈` are connected.
* **`numClasses_decomp`**: for a frame with a decomposition `Decomp D cs` into components, `numClasses = cs.length`.
* **`rootClass`**, **`rootClass_unique`**, **`exists_rootClass`**: for an even unimodular lattice with roots, the class `i`
  of the table is fixed by `N = 24 hᵢ` and `numClasses = #components of class i` (the pairs `(hᵢ, #comps)` are distinct,
  `table_pairs`), and the root system of `rootSystem_of_goodLat` is the one of that class.
* **`rootClass_isIsom`**: isometric lattices have the same class. Classes 1/2, 5/6, 10/11, 12/13, 17/18 (same `N`) differ in
  the number of components, so their lattices are told apart by `numClasses`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp
open RH.PlaneJoins (rL)

/-! ## Classes of roots -/

/-- `x` and `y` are joined by a chain of vectors of `R` with nonzero successive products. -/
def Conn (R : Set V24) : V24 → V24 → Prop := Relation.ReflTransGen fun u v => u ∈ R ∧ v ∈ R ∧ u ⬝ᵥ v ≠ 0

variable {R R₁ R₂ : Set V24}

/-- The reflexive-transitive closure of a symmetric relation is symmetric. -/
theorem rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {x y : α}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (hr _ _ hst) ih

theorem Conn.symm {x y : V24} (h : Conn R x y) : Conn R y x :=
  rtg_symm (fun _ _ h => ⟨h.2.1, h.1, by rw [dotProduct_comm]; exact h.2.2⟩) h

theorem Conn.step {x y : V24} (hx : x ∈ R) (hy : y ∈ R) (h : x ⬝ᵥ y ≠ 0) : Conn R x y :=
  Relation.ReflTransGen.single ⟨hx, hy, h⟩

theorem Conn.mono (hR : R₁ ⊆ R) {x y : V24} (h : Conn R₁ x y) : Conn R x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail ⟨hR hst.1, hR hst.2.1, hst.2.2⟩

/-- The classes, as a setoid on `R`. -/
def classSetoid (R : Set V24) : Setoid R where
  r a b := Conn R a.1 b.1
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- **The number of classes of roots.** -/
noncomputable def numClasses (R : Set V24) : ℕ := Nat.card (Quotient (classSetoid R))

/-- **Counting classes by a labelling**: constant along nonzero products, one label per class. -/
theorem numClasses_eq_of_label {ι : Type*} (f : R → ι) (hs : Function.Surjective f)
    (hadj : ∀ a b : R, a.1 ⬝ᵥ b.1 ≠ 0 → f a = f b) (hconn : ∀ a b : R, f a = f b → Conn R a.1 b.1) :
    numClasses R = Nat.card ι := by
  have key : ∀ a : R, ∀ y, Conn R a.1 y → ∀ hy : y ∈ R, f a = f ⟨y, hy⟩ := by
    intro a y h
    induction h with
    | refl => intro _; rfl
    | tail _ hst ih => intro hy; exact (ih hst.1).trans (hadj _ _ hst.2.2)
  let g : Quotient (classSetoid R) → ι := Quotient.lift f fun a b h => key a b.1 h b.2
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun i => ?_⟩
    · induction x using Quotient.ind
      induction y using Quotient.ind
      exact Quotient.sound (hconn _ _ hxy)
    · obtain ⟨a, rfl⟩ := hs i
      exact ⟨⟦a⟧, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective g hg)

theorem numClasses_empty (h : R = ∅) : numClasses R = 0 := by
  subst h
  have : IsEmpty (Quotient (classSetoid (∅ : Set V24))) := ⟨fun q => by
    induction q using Quotient.ind with | _ a => exact a.2⟩
  simp [numClasses]

theorem numClasses_one (hne : R.Nonempty) (hc : ∀ x ∈ R, ∀ y ∈ R, Conn R x y) : numClasses R = 1 := by
  obtain ⟨x, hx⟩ := hne
  rw [numClasses_eq_of_label (fun _ : R => ()) (fun _ => ⟨⟨x, hx⟩, rfl⟩) (fun _ _ _ => rfl)
    (fun a b _ => hc _ a.2 _ b.2)]
  simp

/-- **Classes of an orthogonal union add up.** -/
theorem numClasses_union (h1 : R₁.Finite) (h2 : R₂.Finite) (hd : Disjoint R₁ R₂)
    (horth : ∀ x ∈ R₁, ∀ y ∈ R₂, x ⬝ᵥ y = 0) : numClasses (R₁ ∪ R₂) = numClasses R₁ + numClasses R₂ := by
  classical
  have : Finite R₁ := h1.to_subtype
  have : Finite R₂ := h2.to_subtype
  -- a chain in `R₁ ∪ R₂` from a vector of `R₁` stays in `R₁`
  have stay1 : ∀ x y, Conn (R₁ ∪ R₂) x y → x ∈ R₁ → Conn R₁ x y ∧ y ∈ R₁ := by
    intro x y h hx
    induction h with
    | refl => exact ⟨Relation.ReflTransGen.refl, hx⟩
    | @tail b c _ hbc ih =>
      obtain ⟨ih1, hb⟩ := ih
      have hc : c ∈ R₁ := by
        rcases hbc.2.1 with hc | hc
        · exact hc
        · exact absurd (horth b hb c hc) hbc.2.2
      exact ⟨ih1.tail ⟨hb, hc, hbc.2.2⟩, hc⟩
  have stay2 : ∀ x y, Conn (R₁ ∪ R₂) x y → x ∈ R₂ → Conn R₂ x y ∧ y ∈ R₂ := by
    intro x y h hx
    induction h with
    | refl => exact ⟨Relation.ReflTransGen.refl, hx⟩
    | @tail b c _ hbc ih =>
      obtain ⟨ih1, hb⟩ := ih
      have hc : c ∈ R₂ := by
        rcases hbc.2.1 with hc | hc
        · exact absurd (by rw [dotProduct_comm]; exact horth c hc b hb) hbc.2.2
        · exact hc
      exact ⟨ih1.tail ⟨hb, hc, hbc.2.2⟩, hc⟩
  let f : (R₁ ∪ R₂ : Set V24) → Quotient (classSetoid R₁) ⊕ Quotient (classSetoid R₂) := fun a =>
    if h : a.1 ∈ R₁ then Sum.inl ⟦⟨a.1, h⟩⟧ else Sum.inr ⟦⟨a.1, a.2.resolve_left h⟩⟧
  rw [numClasses_eq_of_label f ?_ ?_ ?_, Nat.card_sum]
  · rfl
  · rintro (q | q)
    · induction q using Quotient.ind with
      | _ a => exact ⟨⟨a.1, Or.inl a.2⟩, by simp [f, a.2]⟩
    · induction q using Quotient.ind with
      | _ a => exact ⟨⟨a.1, Or.inr a.2⟩, by simp [f, Set.disjoint_right.1 hd a.2]⟩
  · intro a b hab
    have hc : Conn (R₁ ∪ R₂) a.1 b.1 := Conn.step a.2 b.2 hab
    by_cases ha : a.1 ∈ R₁
    · obtain ⟨h, hb⟩ := stay1 _ _ hc ha
      simp only [f, dif_pos ha, dif_pos hb]
      exact congrArg Sum.inl (Quotient.sound h)
    · have ha2 := a.2.resolve_left ha
      obtain ⟨h, hb⟩ := stay2 _ _ hc ha2
      have hb1 : b.1 ∉ R₁ := Set.disjoint_right.1 hd hb
      simp only [f, dif_neg ha, dif_neg hb1]
      exact congrArg Sum.inr (Quotient.sound h)
  · intro a b hab
    by_cases ha : a.1 ∈ R₁ <;> by_cases hb : b.1 ∈ R₁ <;> simp only [f, ha, hb, dif_pos, dif_neg, not_false_eq_true,
      reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hab
    · exact (Quotient.exact hab).mono Set.subset_union_left
    · exact (Quotient.exact hab).mono Set.subset_union_right

/-! ## Isometries -/

/-- **`numClasses` is kept by a linear isometry.** -/
theorem numClasses_image (f : V24 →ₗ[ℚ] V24) (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) (R : Set V24) :
    numClasses (f '' R) = numClasses R := by
  classical
  have hinj : Function.Injective f := fun x y h => by
    have : (x - y) ⬝ᵥ (x - y) = 0 := by rw [← hf, map_sub, h, sub_self, zero_dotProduct]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
  have hpre : ∀ b : (f '' R : Set V24), ∃ a : R, f a.1 = b.1 := fun b => by
    obtain ⟨a, ha, hab⟩ := b.2
    exact ⟨⟨a, ha⟩, hab⟩
  let pre : (f '' R : Set V24) → R := fun b => Classical.choose (hpre b)
  have hpre' : ∀ b, f (pre b).1 = b.1 := fun b => Classical.choose_spec (hpre b)
  have hmap : ∀ x y, Conn R x y → Conn (f '' R) (f x) (f y) := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact ih.tail ⟨⟨_, hst.1, rfl⟩, ⟨_, hst.2.1, rfl⟩, by rw [hf]; exact hst.2.2⟩
  refine numClasses_eq_of_label (fun b => (⟦pre b⟧ : Quotient (classSetoid R))) (fun q => ?_) (fun a b hab => ?_)
    (fun a b hab => ?_)
  · induction q using Quotient.ind with
    | _ a =>
      refine ⟨⟨f a.1, a.1, a.2, rfl⟩, ?_⟩
      have : pre ⟨f a.1, a.1, a.2, rfl⟩ = a := Subtype.ext (hinj (hpre' _))
      simp only [this]
  · refine Quotient.sound (Conn.step (pre a).2 (pre b).2 ?_)
    rw [← hf, hpre', hpre']; exact hab
  · have := hmap _ _ (Quotient.exact hab)
    rwa [hpre', hpre'] at this

theorem rootsOf24_map {A A' : AddSubgroup V24} {f : V24 →ₗ[ℚ] V24} (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y)
    (h : A.map f.toAddMonoidHom = A') : rootsOf24 A' = f '' rootsOf24 A := by
  subst h
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, by rw [← hf]; exact hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxx⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rw [hf]; exact hxx⟩

/-- **Isometric lattices have as many roots and as many classes of roots.** -/
theorem invariants_isIsom {A A' : AddSubgroup V24} (h : RH.D16Rung.IsIsom A A') :
    rL A' 1 = rL A 1 ∧ numClasses (rootsOf24 A') = numClasses (rootsOf24 A) := by
  obtain ⟨f, hf, hA⟩ := h
  have hinj : Function.Injective f := fun x y h => by
    have : (x - y) ⬝ᵥ (x - y) = 0 := by rw [← hf, map_sub, h, sub_self, zero_dotProduct]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
  rw [rootsOf24_map hf hA]
  refine ⟨?_, numClasses_image f hf _⟩
  rw [← ncard_rootsOf24, ← ncard_rootsOf24, rootsOf24_map hf hA, Set.ncard_image_of_injective _ hinj]

/-! ## Frames -/

namespace Frame24

variable {m : ℕ} (F : Frame24 m)

theorem vec_dot_alpha (c : Fin m → ℤ) (i : Fin m) : F.vec c ⬝ᵥ F.α i = 2 * ((F.D.cartan *ᵥ c) i : ℚ) := by
  simp only [vec, sum_dotProduct, smul_dotProduct, F.gram, smul_eq_mul]
  simp only [mulVec, dotProduct]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.D.cartan_symm j i]
  ring

theorem alpha_mem_R (i : Fin m) : F.α i ∈ F.R := by
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · show Pi.single i 1 ⬝ᵥ (F.D.cartan *ᵥ Pi.single i 1) = 2
    simp [mulVec_single, F.D.cartan_diag]
  · simp [vec, Pi.single_apply]

/-- **All roots of a frame on a connected diagram are in one class.** -/
theorem conn_of_connected (hc : F.D.Connected) : ∀ x ∈ F.R, ∀ y ∈ F.R, Conn F.R x y := by
  have hsimple : ∀ i j, Conn F.R (F.α i) (F.α j) := by
    intro i j
    induction hc i j with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      refine ih.tail ⟨F.alpha_mem_R _, F.alpha_mem_R _, ?_⟩
      rw [F.gram]
      simp only [Diagram.cartan, Matrix.of_apply]
      split_ifs with h1 h2 <;> simp_all [F.D.irrefl]
  have hroot : ∀ x ∈ F.R, ∃ i, Conn F.R x (F.α i) := by
    rintro _ ⟨c, hc, rfl⟩
    have : ∃ i, (F.D.cartan *ᵥ c) i ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : F.D.cartan *ᵥ c = 0 := funext h
      have : c ⬝ᵥ (F.D.cartan *ᵥ c) = 2 := hc
      rw [h0, dotProduct_zero] at this
      exact absurd this (by norm_num)
    obtain ⟨i, hi⟩ := this
    refine ⟨i, Conn.step ⟨c, hc, rfl⟩ (F.alpha_mem_R i) ?_⟩
    rw [F.vec_dot_alpha]
    exact mul_ne_zero two_ne_zero (by exact_mod_cast hi)
  intro x hx y hy
  obtain ⟨i, hi⟩ := hroot x hx
  obtain ⟨j, hj⟩ := hroot y hy
  exact (hi.trans (hsimple i j)).trans hj.symm

end Frame24

/-! ## Connected component diagrams -/

theorem connected_of_reach {n : ℕ} (D : Diagram n) (z : Fin n)
    (h : ∀ i, Relation.ReflTransGen (fun a b => D.adj a b = true) i z) : D.Connected := by
  intro i j
  exact (h i).trans (rtg_symm (fun a b h => by rw [D.symm]; exact h) (h j))

/-- A path `i + 1 — i` for `i + 1 < b`: every node below `b` reaches `0`. -/
theorem reach_path {n : ℕ} (D : Diagram n) (b : ℕ)
    (hp : ∀ i : ℕ, (h : i + 1 < b) → (hn : i + 1 < n) → D.adj ⟨i + 1, hn⟩ ⟨i, by omega⟩ = true) (hn0 : 0 < n) :
    ∀ i : ℕ, (hi : i < b) → (hin : i < n) → Relation.ReflTransGen (fun a b => D.adj a b = true) ⟨i, hin⟩ ⟨0, hn0⟩ := by
  intro i
  induction i with
  | zero => intro _ _; exact Relation.ReflTransGen.refl
  | succ i ih =>
    intro hi hin
    exact Relation.ReflTransGen.head (hp i hi hin) (ih (by omega) (by omega))

theorem aDiag_connected {n : ℕ} (hn : 1 ≤ n) : (aDiag n).Connected :=
  connected_of_reach _ ⟨0, by omega⟩ fun i =>
    reach_path _ n (fun j _ hj => by rw [aDiag_adj]; simp [RA]) (by omega) i.val i.2 i.2

/-- A path `0 — ⋯ — (n − 2)` and the node `n − 1` on `a`. -/
theorem connected_path_leaf {n : ℕ} (D : Diagram n) (hn : 2 ≤ n) (a : ℕ) (ha : a < n - 1)
    (hp : ∀ i : ℕ, (h : i + 1 < n - 1) → D.adj ⟨i + 1, by omega⟩ ⟨i, by omega⟩ = true)
    (hl : D.adj ⟨n - 1, by omega⟩ ⟨a, by omega⟩ = true) : D.Connected := by
  have hpath := reach_path D (n - 1) (fun j hj _ => hp j hj) (by omega)
  refine connected_of_reach _ ⟨0, by omega⟩ fun i => ?_
  by_cases hi : i.val < n - 1
  · exact hpath i.val hi i.2
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by have := i.2; simp; omega)]
    exact Relation.ReflTransGen.head hl (hpath a ha (by omega))

theorem dDiag_connected {n : ℕ} (hn : 4 ≤ n) : (dDiag n).Connected :=
  connected_path_leaf _ (by omega) (n - 3) (by omega) (fun j hj => by rw [dDiag_adj]; simp [RD]; omega)
    (by rw [dDiag_adj]; simp [RD]; omega)

theorem eDiag_connected {n : ℕ} (hn : 4 ≤ n) : (eDiag n).Connected :=
  connected_path_leaf _ (by omega) 2 (by omega) (fun j hj => by rw [eDiag_adj]; simp [RE]; omega)
    (by rw [eDiag_adj]; simp [RE]; omega)

/-- **The component diagrams are connected.** -/
theorem compDiag_connected (c : RootComp) (hv : compValid c) : (compDiag c).Connected := by
  cases c with
  | A n => exact aDiag_connected hv
  | D n => exact dDiag_connected hv
  | E6 => exact eDiag_connected (by decide)
  | E7 => exact eDiag_connected (by decide)
  | E8 => exact eDiag_connected (by decide)

/-! ## Classes of a decomposed frame -/

theorem compDiag_roots_pos (c : RootComp) (hv : compValid c) (hD : (compDiag c).PosDef) :
    0 < (compDiag c).roots.ncard := by
  have hne : c ≠ D 0 ∧ c ≠ D 1 := by constructor <;> rintro rfl <;> simp [compValid] at hv
  rw [(roots_compDiag c hne hD).2]
  cases c <;> simp only [compValid, RootComp.roots] at hv ⊢ <;>
    first | (norm_num; try omega) | exact Nat.mul_pos (by omega) (by omega)

/-- **The classes of roots of a decomposed frame are its components.** -/
theorem numClasses_decomp {m : ℕ} {D : Diagram m} {cs : List RootComp} (hdec : Decomp D cs) :
    (∀ c ∈ cs, compValid c) → ∀ F : Frame24 m, F.D = D → F.D.roots.Finite → numClasses F.R = cs.length := by
  induction hdec with
  | nil D =>
    intro _ F _ _
    rw [numClasses_empty (by simp [Frame24.R, roots_empty])]
    rfl
  | single D c e h =>
    intro hv F hFD _
    subst hFD
    have hcv := hv c (List.mem_singleton_self c)
    let F' := F.relab (compDiag c) e h
    have hR : F'.R = F.R := Frame24.relab_R h
    have hpos := compDiag_roots_pos c hcv (h.posDef F.posDef)
    rw [List.length_singleton]
    refine numClasses_one ?_ ?_
    · refine Set.nonempty_of_ncard_ne_zero ?_
      rw [F.ncard_R, ← h.ncard]; omega
    · intro x hx y hy
      have := F'.conn_of_connected (compDiag_connected c hcv) x (hR ▸ hx) y (hR ▸ hy)
      rwa [hR] at this
  | split D D1 D2 e h cs1 cs2 h1 h2 ih1 ih2 =>
    intro hv F hFD hfin
    subst hFD
    let F' := F.relab (sumD D1 D2) e h
    have hfin' : F'.D.roots.Finite := h.finite_iff.2 hfin
    have hD : F'.D = sumD D1 D2 := rfl
    have hR : F.R = (F'.left D1 D2 hD).R ∪ (F'.right D1 D2 hD).R := by
      rw [← Frame24.relab_R h]; exact Frame24.R_split F' D1 D2 hD
    have n1 := ih1 (fun c hc => hv c (List.mem_append_left _ hc)) (F'.left D1 D2 hD) rfl
      (Frame24.left_fin F' D1 D2 hD hfin')
    have n2 := ih2 (fun c hc => hv c (List.mem_append_right _ hc)) (F'.right D1 D2 hD) rfl
      (Frame24.right_fin F' D1 D2 hD hfin')
    rw [hR, numClasses_union (show (F'.left D1 D2 hD).R.Finite from (Frame24.left_fin F' D1 D2 hD hfin').image _)
      (show (F'.right D1 D2 hD).R.Finite from (Frame24.right_fin F' D1 D2 hD hfin').image _) (Frame24.R_disjoint F' D1 D2 hD) ?_, n1, n2,
      List.length_append]
    intro x hx y hy
    rw [dotProduct_comm]
    obtain ⟨c, -, rfl⟩ := hx
    exact Frame24.R_right_orth F' D1 D2 hD hy ((F'.left D1 D2 hD).vec_mem_W c)

/-! ## The class of a lattice -/

instance : DecidablePred compValid := fun c => by cases c <;> unfold compValid <;> infer_instance

theorem table_valid : ∀ i : Fin 24, ∀ c ∈ (niemeier.get i).comps, compValid c := by decide

/-- The pairs `(hᵢ, number of components)` of the 23 classes with roots are distinct. -/
theorem table_pairs : ∀ i j : Fin 24, i ≠ 23 → j ≠ 23 → (niemeier.get i).coxeter = (niemeier.get j).coxeter →
    (niemeier.get i).comps.length = (niemeier.get j).comps.length → i = j := by decide

variable {A : AddSubgroup V24}

/-- **The class of the table that `A` has, read from its invariants**: `N = 24 hᵢ` and `numClasses = #comps`. -/
def rootClass (A : AddSubgroup V24) (i : Fin 24) : Prop :=
  i ≠ 23 ∧ rL A 1 = 24 * (niemeier.get i).coxeter ∧ numClasses (rootsOf24 A) = (niemeier.get i).comps.length

theorem rootClass_unique {i j : Fin 24} (hi : rootClass A i) (hj : rootClass A j) : i = j := by
  refine table_pairs i j hi.1 hj.1 ?_ ?_
  · have := hi.2.1.symm.trans hj.2.1; omega
  · exact hi.2.2.symm.trans hj.2.2

/-- **An even unimodular lattice with roots has a class**, and the root system of `rootSystem_of_goodLat` is that
class's. -/
theorem exists_rootClass (hA : GoodLatN A) (hN : rL A 1 ≠ 0) :
    ∃ i : Fin 24, rootClass A i ∧ ∃ (S : SimpleSystem24 A) (cs : List RootComp), Decomp S.D cs ∧
      cs.Perm (niemeier.get i).comps := by
  rcases rootSystem_of_goodLat hA with h | ⟨S, cs, i, hi, hdec, hperm, hN', -⟩
  · exact absurd h hN
  have hv : ∀ c ∈ cs, compValid c := fun c hc => table_valid i c (hperm.subset hc)
  have hcl := numClasses_decomp hdec hv S.frame rfl (S.roots_finite hA)
  rw [S.frame_R, hperm.length_eq] at hcl
  exact ⟨i, ⟨hi, hN', hcl⟩, S, cs, hdec, hperm⟩

/-- **Every root system of `A` from a simple system is that of its class**: for any decomposition of the diagram of
`rootSystem_of_goodLat` the components are those of the one class `i` with `rootClass A i`. -/
theorem rootSystem_eq_class (hA : GoodLatN A) {i : Fin 24} (hi : rootClass A i) {S : SimpleSystem24 A}
    {cs : List RootComp} {j : Fin 24} (hj : j ≠ 23) (hdec : Decomp S.D cs) (hperm : cs.Perm (niemeier.get j).comps)
    (hN : rL A 1 = 24 * (niemeier.get j).coxeter) : j = i := by
  have hv : ∀ c ∈ cs, compValid c := fun c hc => table_valid j c (hperm.subset hc)
  have hcl := numClasses_decomp hdec hv S.frame rfl (S.roots_finite hA)
  rw [S.frame_R, hperm.length_eq] at hcl
  exact rootClass_unique ⟨hj, hN, hcl⟩ hi

/-- **Isometric lattices have the same class.** -/
theorem rootClass_isIsom {A' : AddSubgroup V24} (h : RH.D16Rung.IsIsom A A') (i : Fin 24) :
    rootClass A i ↔ rootClass A' i := by
  obtain ⟨h1, h2⟩ := invariants_isIsom h
  simp only [rootClass, h1, h2]

/-- **Lattices of different classes are not isometric.** -/
theorem not_isIsom_of_rootClass {A' : AddSubgroup V24} {i j : Fin 24} (hi : rootClass A i) (hj : rootClass A' j)
    (hij : i ≠ j) : ¬ RH.D16Rung.IsIsom A A' := fun h =>
  hij (rootClass_unique hi ((rootClass_isIsom h j).2 hj))

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.numClasses_eq_of_label
#print axioms RH.NiemeierClasses.numClasses_union
#print axioms RH.NiemeierClasses.numClasses_image
#print axioms RH.NiemeierClasses.invariants_isIsom
#print axioms RH.NiemeierClasses.Frame24.conn_of_connected
#print axioms RH.NiemeierClasses.compDiag_connected
#print axioms RH.NiemeierClasses.numClasses_decomp
#print axioms RH.NiemeierClasses.table_pairs
#print axioms RH.NiemeierClasses.exists_rootClass
#print axioms RH.NiemeierClasses.rootSystem_eq_class
#print axioms RH.NiemeierClasses.rootClass_isIsom
#print axioms RH.NiemeierClasses.not_isIsom_of_rootClass
