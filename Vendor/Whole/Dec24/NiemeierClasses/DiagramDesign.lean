import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.DiagramCounts
import Vendor.Whole.Dec24.NiemeierClasses.CoxeterList
import Vendor.Whole.Dec24.WittRoots.Classify

/-!
# A root frame with Venkov's design property splits into components of one Coxeter number

Tom, 2026-12-24 (the Niemeier job, item 4). A frame: linearly independent `α i ∈ ℚ²⁴` with Gram matrix `2 (2I − A)` for a
diagram `D`; its roots are the vectors `Σ cᵢ αᵢ`, `c` a root of `D`. If `Σ_r (r · x)² = t (x · x)` on the span (the design
property, `Design`), then:

* `Frame24.trace`: `4 #roots = t · (number of nodes)` (polarise, take the dual basis of the span, sum).
* `Frame24.relab`, `Frame24.left`, `Frame24.right`: the design property passes to a relabelled frame and to both blocks of
  an orthogonal sum (the roots of the other block are orthogonal to the span).
* `Decomp D cs`: `D` is built from the diagrams `compDiag c`, `c ∈ cs`, by orthogonal sums and relabellings.
* **`decomp_of_design`**: `D` has a decomposition `cs` with `4 · c.roots = t · c.rank` for every component, the ranks
  adding up to the number of nodes and the roots to the number of roots of `D` (strong induction as in
  `RH.WittRoots.Diagram.main`, the components named by `RH.WittRoots.Diagram.good_of_connected_posDef`, their roots counted
  by `roots_compDiag`).
* **`coxeter_of_design`**: so every component has Coxeter number `t / 4`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp

/-- `D` is built from the component diagrams of `cs` by orthogonal sums and relabellings. -/
inductive Decomp : {m : ℕ} → Diagram m → List RootComp → Prop
  | nil (D : Diagram 0) : Decomp D []
  | single {m : ℕ} (D : Diagram m) (c : RootComp) (e : Fin c.rank ≃ Fin m) (h : Relab D (compDiag c) e) :
      Decomp D [c]
  | split {m a b : ℕ} (D : Diagram m) (D1 : Diagram a) (D2 : Diagram b) (e : Fin (a + b) ≃ Fin m)
      (h : Relab D (sumD D1 D2) e) (cs1 cs2 : List RootComp) (h1 : Decomp D1 cs1) (h2 : Decomp D2 cs2) :
      Decomp D (cs1 ++ cs2)

/-- Vectors of `ℚ²⁴` with the Gram matrix `2 (2I − A)` of a diagram. -/
structure Frame24 (m : ℕ) where
  α : Fin m → Fin 24 → ℚ
  D : Diagram m
  gram : ∀ i j, α i ⬝ᵥ α j = 2 * (D.cartan i j : ℚ)
  indep : LinearIndependent ℚ α

namespace Frame24

variable {m : ℕ} (F : Frame24 m)

def vec (c : Fin m → ℤ) : Fin 24 → ℚ := ∑ i, (c i : ℚ) • F.α i

/-- The roots of the frame. -/
def R : Set (Fin 24 → ℚ) := F.vec '' F.D.roots

/-- The span of the frame. -/
def W : Submodule ℚ (Fin 24 → ℚ) := Submodule.span ℚ (Set.range F.α)

/-- **The design property** with constant `t`. -/
def Design (t : ℚ) : Prop := ∀ x ∈ F.W, ∑ᶠ r ∈ F.R, (r ⬝ᵥ x) ^ 2 = t * (x ⬝ᵥ x)

theorem dot_vec (c : Fin m → ℤ) : F.vec c ⬝ᵥ F.vec c = 2 * ((c ⬝ᵥ (F.D.cartan *ᵥ c) : ℤ) : ℚ) := by
  simp only [vec, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, F.gram, smul_eq_mul]
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [F.D.cartan_symm j i]
  ring

theorem vec_injective : Function.Injective F.vec := by
  intro c d h
  have h0 : ∑ i, (((c i - d i : ℤ)) : ℚ) • F.α i = 0 := by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  funext i
  have := (Fintype.linearIndependent_iff.1 F.indep) (fun i => ((c i - d i : ℤ) : ℚ)) h0 i
  have : ((c i - d i : ℤ) : ℚ) = 0 := this
  have : c i - d i = 0 := by exact_mod_cast this
  omega

theorem vec_mem_W (c : Fin m → ℤ) : F.vec c ∈ F.W :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem posDef : F.D.PosDef := by
  intro c hc
  have hv : F.vec c ≠ 0 := fun h0 => hc (F.vec_injective (by rw [h0]; simp [vec]))
  have hpos : 0 < F.vec c ⬝ᵥ F.vec c :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.1 hv))
  rw [F.dot_vec] at hpos
  have : (0 : ℚ) < ((c ⬝ᵥ (F.D.cartan *ᵥ c) : ℤ) : ℚ) := by linarith
  exact_mod_cast this

theorem norm_of_mem_R {r : Fin 24 → ℚ} (hr : r ∈ F.R) : r ⬝ᵥ r = 4 := by
  obtain ⟨c, hc, rfl⟩ := hr
  rw [F.dot_vec]
  have : c ⬝ᵥ (F.D.cartan *ᵥ c) = 2 := hc
  rw [this]
  norm_num

theorem ncard_R : F.R.ncard = F.D.roots.ncard := Set.ncard_image_of_injective _ F.vec_injective

/-- **The trace of the design property**: `4 #roots = t m`. -/
theorem trace (t : ℚ) (hfin : F.D.roots.Finite) (hd : F.Design t) : 4 * (F.D.roots.ncard : ℚ) = t * m := by
  classical
  have hRfin : F.R.Finite := hfin.image _
  set Rf := hRfin.toFinset with hRf
  have hmemR : ∀ r, r ∈ Rf ↔ r ∈ F.R := fun r => Set.Finite.mem_toFinset hRfin
  have hd' : ∀ x ∈ F.W, ∑ r ∈ Rf, (r ⬝ᵥ x) ^ 2 = t * (x ⬝ᵥ x) := fun x hx => by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hRfin]; exact hd x hx
  have hpol : ∀ x ∈ F.W, ∀ y ∈ F.W, ∑ r ∈ Rf, (r ⬝ᵥ x) * (r ⬝ᵥ y) = t * (x ⬝ᵥ y) := by
    intro x hx y hy
    have h1 := hd' (x + y) (F.W.add_mem hx hy)
    have h2 := hd' x hx
    have h3 := hd' y hy
    have e1 : ∑ r ∈ Rf, (r ⬝ᵥ (x + y)) ^ 2 =
        ∑ r ∈ Rf, (r ⬝ᵥ x) ^ 2 + 2 * ∑ r ∈ Rf, (r ⬝ᵥ x) * (r ⬝ᵥ y) + ∑ r ∈ Rf, (r ⬝ᵥ y) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dotProduct_add]; ring
    have e2 : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring
    rw [e1, e2, h2, h3] at h1
    linarith
  -- the dual basis of the span
  let φ : F.W →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun w k => (w : Fin 24 → ℚ) ⬝ᵥ F.α k
      map_add' := fun a b => by funext k; simp [add_dotProduct]
      map_smul' := fun c a => by funext k; simp [smul_dotProduct] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 w.2
    have hz : ∀ k, (w : Fin 24 → ℚ) ⬝ᵥ F.α k = 0 := fun k => congrFun hw k
    have : (w : Fin 24 → ℚ) ⬝ᵥ (w : Fin 24 → ℚ) = 0 := by
      conv_lhs => arg 2; rw [← hc]
      simp [dotProduct_sum, dotProduct_smul, hz]
    exact Subtype.ext (dotProduct_self_eq_zero.1 this)
  have hdim : Module.finrank ℚ F.W = Module.finrank ℚ (Fin m → ℚ) := by
    rw [W, finrank_span_eq_card F.indep]; simp
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  choose β hβ using fun j => hsurj (Pi.single j 1)
  have hβα : ∀ j k, (β j : Fin 24 → ℚ) ⬝ᵥ F.α k = if k = j then 1 else 0 := fun j k => by
    have := congrFun (hβ j) k
    simpa [φ, Pi.single_apply] using this
  have hexp : ∀ r ∈ F.W, r ⬝ᵥ r = ∑ j, (r ⬝ᵥ (β j : Fin 24 → ℚ)) * (r ⬝ᵥ F.α j) := by
    intro r hr
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hr
    have hc : ∀ l, (∑ i, c i • F.α i) ⬝ᵥ (β l : Fin 24 → ℚ) = c l := by
      intro l
      rw [sum_dotProduct]
      simp only [smul_dotProduct, dotProduct_comm (F.α _) (β l : Fin 24 → ℚ), hβα, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hc]
    conv_lhs => arg 2; skip
    rw [dotProduct_comm, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hRW : ∀ r ∈ Rf, r ∈ F.W := fun r hr => by
    obtain ⟨c, -, rfl⟩ := (hmemR r).1 hr
    exact F.vec_mem_W c
  have hsum : ∑ r ∈ Rf, r ⬝ᵥ r = t * m := by
    calc ∑ r ∈ Rf, r ⬝ᵥ r = ∑ r ∈ Rf, ∑ j, (r ⬝ᵥ (β j : Fin 24 → ℚ)) * (r ⬝ᵥ F.α j) :=
          Finset.sum_congr rfl fun r hr => hexp r (hRW r hr)
      _ = ∑ j, ∑ r ∈ Rf, (r ⬝ᵥ (β j : Fin 24 → ℚ)) * (r ⬝ᵥ F.α j) := Finset.sum_comm
      _ = ∑ j : Fin m, t * ((β j : Fin 24 → ℚ) ⬝ᵥ F.α j) :=
          Finset.sum_congr rfl fun j _ => hpol _ (β j).2 _ (Submodule.subset_span ⟨j, rfl⟩)
      _ = t * m := by simp [hβα, mul_comm]
  have h4 : ∑ r ∈ Rf, r ⬝ᵥ r = 4 * (Rf.card : ℚ) := by
    rw [Finset.sum_congr rfl fun r hr => F.norm_of_mem_R ((hmemR r).1 hr)]
    simp [mul_comm]
  have hcard : (Rf.card : ℚ) = F.D.roots.ncard := by
    rw [← F.ncard_R, Set.ncard_eq_toFinset_card _ hRfin]
  rw [← hcard, ← h4, hsum]

/-! ## Relabelling and blocks -/

/-- The frame relabelled along `e`. -/
def relab {m' : ℕ} (D' : Diagram m') (e : Fin m' ≃ Fin m) (h : Relab F.D D' e) : Frame24 m' where
  α := F.α ∘ e
  D := D'
  gram i j := by simp only [Function.comp, F.gram, h.cartan]
  indep := F.indep.comp e e.injective

variable {F}

theorem relab_R {m' : ℕ} {D' : Diagram m'} {e : Fin m' ≃ Fin m} (h : Relab F.D D' e) : (F.relab D' e h).R = F.R := by
  ext r
  simp only [R, relab, h.roots_eq, Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  change (∑ i, ((c (e i) : ℤ) : ℚ) • F.α (e i)) = r ↔ (∑ i, (c i : ℚ) • F.α i) = r
  rw [Equiv.sum_comp e (fun j => (c j : ℚ) • F.α j)]

theorem relab_W {m' : ℕ} {D' : Diagram m'} {e : Fin m' ≃ Fin m} (h : Relab F.D D' e) : (F.relab D' e h).W = F.W := by
  simp only [W, relab, e.surjective.range_comp]

theorem relab_design {m' : ℕ} {D' : Diagram m'} {e : Fin m' ≃ Fin m} (h : Relab F.D D' e) {t : ℚ} (hd : F.Design t) :
    (F.relab D' e h).Design t := by
  intro x hx
  rw [relab_R h]
  exact hd x (by rwa [relab_W h] at hx)

variable {a b : ℕ}

/-- The left block of a frame on an orthogonal sum. -/
def left (F : Frame24 (a + b)) (D1 : Diagram a) (D2 : Diagram b) (hD : F.D = sumD D1 D2) : Frame24 a where
  α := F.α ∘ Fin.castAdd b
  D := D1
  gram i j := by
    have := F.gram (Fin.castAdd b i) (Fin.castAdd b j)
    rw [hD, cartan_sumD_ll] at this
    exact this
  indep := F.indep.comp _ (Fin.castAdd_injective a b)

/-- The right block. -/
def right (F : Frame24 (a + b)) (D1 : Diagram a) (D2 : Diagram b) (hD : F.D = sumD D1 D2) : Frame24 b where
  α := F.α ∘ Fin.natAdd a
  D := D2
  gram i j := by
    have := F.gram (Fin.natAdd a i) (Fin.natAdd a j)
    rw [hD, cartan_sumD_rr] at this
    exact this
  indep := F.indep.comp _ (Fin.natAdd_injective b a)

section Blocks

variable (F : Frame24 (a + b)) (D1 : Diagram a) (D2 : Diagram b) (hD : F.D = sumD D1 D2)

theorem vec_left (c : Fin a → ℤ) : F.vec (Fin.append c 0) = (F.left D1 D2 hD).vec c := by
  simp [vec, left, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem vec_right (c : Fin b → ℤ) : F.vec (Fin.append 0 c) = (F.right D1 D2 hD).vec c := by
  simp [vec, right, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem R_split : F.R = (F.left D1 D2 hD).R ∪ (F.right D1 D2 hD).R := by
  have h : (sumD D1 D2).roots = (fun c => Fin.append c 0) '' D1.roots ∪ (fun c => Fin.append 0 c) '' D2.roots :=
    roots_sumD (D1 := D1) (D2 := D2) (F.left D1 D2 hD).posDef (F.right D1 D2 hD).posDef
  simp only [R]
  rw [hD, h, Set.image_union, Set.image_image, Set.image_image]
  simp only [vec_left F D1 D2 hD, vec_right F D1 D2 hD]
  rfl

theorem orth_right (j : Fin b) : ∀ x ∈ (F.left D1 D2 hD).W, F.α (Fin.natAdd a j) ⬝ᵥ x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    show F.α (Fin.natAdd a j) ⬝ᵥ F.α (Fin.castAdd b i) = 0
    rw [F.gram, hD, cartan_sumD_rl]; simp
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem orth_left (i : Fin a) : ∀ x ∈ (F.right D1 D2 hD).W, F.α (Fin.castAdd b i) ⬝ᵥ x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    show F.α (Fin.castAdd b i) ⬝ᵥ F.α (Fin.natAdd a j) = 0
    rw [F.gram, hD, cartan_sumD_lr]; simp
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem R_right_orth {r : Fin 24 → ℚ} (hr : r ∈ (F.right D1 D2 hD).R) {x : Fin 24 → ℚ}
    (hx : x ∈ (F.left D1 D2 hD).W) : r ⬝ᵥ x = 0 := by
  obtain ⟨c, -, rfl⟩ := hr
  simp only [vec, right, Function.comp, sum_dotProduct, smul_dotProduct, orth_right F D1 D2 hD _ x hx, smul_zero,
    Finset.sum_const_zero]

theorem R_left_orth {r : Fin 24 → ℚ} (hr : r ∈ (F.left D1 D2 hD).R) {x : Fin 24 → ℚ}
    (hx : x ∈ (F.right D1 D2 hD).W) : r ⬝ᵥ x = 0 := by
  obtain ⟨c, -, rfl⟩ := hr
  simp only [vec, left, Function.comp, sum_dotProduct, smul_dotProduct, orth_left F D1 D2 hD _ x hx, smul_zero,
    Finset.sum_const_zero]

theorem R_disjoint : Disjoint (F.left D1 D2 hD).R (F.right D1 D2 hD).R := by
  rw [Set.disjoint_left]
  intro r hl hr
  obtain ⟨c, -, rfl⟩ := hl
  have h1 := R_right_orth F D1 D2 hD hr ((F.left D1 D2 hD).vec_mem_W c)
  have h2 := (F.right D1 D2 hD).norm_of_mem_R hr
  rw [h1] at h2
  norm_num at h2

theorem left_W_le : (F.left D1 D2 hD).W ≤ F.W :=
  Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)

theorem right_W_le : (F.right D1 D2 hD).W ≤ F.W :=
  Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)

theorem left_fin (hfin : F.D.roots.Finite) : (F.left D1 D2 hD).D.roots.Finite := by
  have hR : F.R.Finite := hfin.image _
  rw [R_split F D1 D2 hD] at hR
  exact (hR.subset Set.subset_union_left).of_finite_image (F.left D1 D2 hD).vec_injective.injOn

theorem right_fin (hfin : F.D.roots.Finite) : (F.right D1 D2 hD).D.roots.Finite := by
  have hR : F.R.Finite := hfin.image _
  rw [R_split F D1 D2 hD] at hR
  exact (hR.subset Set.subset_union_right).of_finite_image (F.right D1 D2 hD).vec_injective.injOn

theorem left_design (hfin : F.D.roots.Finite) {t : ℚ} (hd : F.Design t) : (F.left D1 D2 hD).Design t := by
  intro x hx
  have h := hd x (left_W_le F D1 D2 hD hx)
  rw [R_split F D1 D2 hD, finsum_mem_union (R_disjoint F D1 D2 hD) ((left_fin F D1 D2 hD hfin).image _)
    ((right_fin F D1 D2 hD hfin).image _)] at h
  have hz : ∑ᶠ r ∈ (F.right D1 D2 hD).R, (r ⬝ᵥ x) ^ 2 = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun r hr => by rw [R_right_orth F D1 D2 hD hr hx]; ring
  rw [hz, add_zero] at h
  exact h

theorem right_design (hfin : F.D.roots.Finite) {t : ℚ} (hd : F.Design t) : (F.right D1 D2 hD).Design t := by
  intro x hx
  have h := hd x (right_W_le F D1 D2 hD hx)
  rw [R_split F D1 D2 hD, finsum_mem_union (R_disjoint F D1 D2 hD) ((left_fin F D1 D2 hD hfin).image _)
    ((right_fin F D1 D2 hD hfin).image _)] at h
  have hz : ∑ᶠ r ∈ (F.left D1 D2 hD).R, (r ⬝ᵥ x) ^ 2 = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun r hr => by rw [R_left_orth F D1 D2 hD hr hx]; ring
  rw [hz, zero_add] at h
  exact h

end Blocks

end Frame24

/-! ## The decomposition -/

theorem single_conclusion {m : ℕ} (F : Frame24 m) (t : ℚ) (hfin : F.D.roots.Finite) (hd : F.Design t)
    (c : RootComp) (hcv : compValid c) (σ : Fin c.rank ≃ Fin m) (hσ : Relab F.D (compDiag c) σ) :
    ∃ cs : List RootComp, Decomp F.D cs ∧ (∀ c ∈ cs, compValid c ∧ 4 * (c.roots : ℚ) = t * c.rank) ∧
      (cs.map RootComp.rank).sum = m ∧ F.D.roots.ncard = (cs.map RootComp.roots).sum := by
  have hm : c.rank = m := by simpa using Fintype.card_congr σ
  have hne : c ≠ D 0 ∧ c ≠ D 1 := by
    constructor <;> rintro rfl <;> simp [compValid] at hcv
  have hc := roots_compDiag c hne (hσ.posDef F.posDef)
  have htr := F.trace t hfin hd
  refine ⟨[c], Decomp.single F.D c σ hσ, ?_, by simp [hm], ?_⟩
  · intro c' hc'
    rw [List.mem_singleton] at hc'
    subst hc'
    refine ⟨hcv, ?_⟩
    rw [← hc.2, hσ.ncard, htr, hm]
  · rw [← hσ.ncard, hc.2]
    simp

/-- **A frame with the design property decomposes into components with `4 · roots = t · rank`.** -/
theorem decomp_of_design : ∀ (m : ℕ) (F : Frame24 m) (t : ℚ), F.D.roots.Finite → F.Design t →
    ∃ cs : List RootComp, Decomp F.D cs ∧ (∀ c ∈ cs, compValid c ∧ 4 * (c.roots : ℚ) = t * c.rank) ∧
      (cs.map RootComp.rank).sum = m ∧ F.D.roots.ncard = (cs.map RootComp.roots).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro F t hfin hd
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact ⟨[], Decomp.nil _, by simp, rfl, by rw [roots_empty]; simp⟩
  by_cases hconn : F.D.Connected
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rcases good_of_connected_posDef k F.D hconn F.posDef with h | ⟨h4, h⟩ | ⟨hk, h⟩
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      exact single_conclusion F t hfin hd (A (k + 1)) (by simp [compValid]) σ hσ
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      exact single_conclusion F t hfin hd (D (k + 1)) (by simp [compValid]; omega) σ hσ
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      rcases hk with hk | hk | hk
      · obtain rfl : k = 5 := by omega
        exact single_conclusion F t hfin hd E6 trivial σ hσ
      · obtain rfl : k = 6 := by omega
        exact single_conclusion F t hfin hd E7 trivial σ hσ
      · obtain rfl : k = 7 := by omega
        exact single_conclusion F t hfin hd E8 trivial σ hσ
  · obtain ⟨a, b, ha, hb, hab, D1, D2, e, he⟩ := exists_split F.D hconn
    subst hab
    let F' := F.relab (sumD D1 D2) e he
    have hfin' : F'.D.roots.Finite := he.finite_iff.2 hfin
    have hd' : F'.Design t := Frame24.relab_design he hd
    have hD : F'.D = sumD D1 D2 := rfl
    obtain ⟨cs1, h1, v1, r1, n1⟩ := ih a (by omega) (F'.left D1 D2 hD) t (Frame24.left_fin F' D1 D2 hD hfin')
      (Frame24.left_design F' D1 D2 hD hfin' hd')
    obtain ⟨cs2, h2, v2, r2, n2⟩ := ih b (by omega) (F'.right D1 D2 hD) t (Frame24.right_fin F' D1 D2 hD hfin')
      (Frame24.right_design F' D1 D2 hD hfin' hd')
    refine ⟨cs1 ++ cs2, Decomp.split F.D D1 D2 e he cs1 cs2 h1 h2, fun c hc => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact v1 c hc
      · exact v2 c hc
    · simp only [List.map_append, List.sum_append]
      rw [r1, r2]
    · have hP := (Frame24.left F' D1 D2 hD).posDef
      have hQ := (Frame24.right F' D1 D2 hD).posDef
      have hS := card_sumD (D1 := D1) (D2 := D2) hP hQ (Frame24.left_fin F' D1 D2 hD hfin') (Frame24.right_fin F' D1 D2 hD hfin')
      rw [← he.ncard, hS.2]
      simp only [List.map_append, List.sum_append]
      rw [← n1, ← n2]
      rfl

theorem roots_eq_rank_mul (c : RootComp) (hv : compValid c) : c.roots = c.rank * c.coxeter := by
  cases c with
  | D n =>
    simp only [compValid] at hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
    simp only [RootComp.roots, RootComp.rank, coxeter]
    rw [show 4 + k - 1 = k + 3 by omega, show 2 * (4 + k) - 2 = 2 * k + 6 by omega]
    ring
  | _ => simp [RootComp.roots, RootComp.rank, coxeter]

/-- **Every component of a frame with the design property has Coxeter number `t / 4`.** -/
theorem coxeter_of_design {m : ℕ} (F : Frame24 m) (t : ℚ) (hfin : F.D.roots.Finite) (hd : F.Design t) :
    ∃ cs : List RootComp, Decomp F.D cs ∧ (∀ c ∈ cs, compValid c ∧ 4 * (c.coxeter : ℚ) = t) ∧
      (cs.map RootComp.rank).sum = m ∧ F.D.roots.ncard = (cs.map RootComp.roots).sum := by
  obtain ⟨cs, h1, h2, h3, h4⟩ := decomp_of_design m F t hfin hd
  refine ⟨cs, h1, fun c hc => ⟨(h2 c hc).1, ?_⟩, h3, h4⟩
  have h := (h2 c hc).2
  rw [roots_eq_rank_mul c (h2 c hc).1] at h
  have hr : (0 : ℚ) < c.rank := by exact_mod_cast rank_pos (h2 c hc).1
  push_cast at h
  nlinarith [h]

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.Frame24.trace
#print axioms RH.NiemeierClasses.Frame24.relab_design
#print axioms RH.NiemeierClasses.Frame24.R_split
#print axioms RH.NiemeierClasses.Frame24.left_design
#print axioms RH.NiemeierClasses.Frame24.right_design
#print axioms RH.NiemeierClasses.decomp_of_design
#print axioms RH.NiemeierClasses.roots_eq_rank_mul
#print axioms RH.NiemeierClasses.coxeter_of_design
