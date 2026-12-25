import Vendor.Whole.Dec24.WittRoots.Interface

/-!
# WittRoots: the connected positive-definite simply-laced diagrams are `A_k`, `D_k`, `E₆`, `E₇`, `E₈`

The target `ClassifyConnected` of `Interface.lean`, proved for every number of nodes (the bound `16` is not used).

The proof is the induction on the number of nodes, by certificates:

* **The local criterion** (`not_posDef_of_lc`): a nonzero `c ≥ 0` with `2 c_i ≤ Σ_{j ∼ i} c_j` on its support has
  `cᵀ (2I − A) c ≤ 0`. Every non-positive-definite case below is such a `c`: the indicator of a cycle, or the null vector
  of an affine diagram `D̃₄`, `D̃_m`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈` inside.
* **Trees** (`isAcyclic_of_posDef`, `exists_leaf`): a cycle meets the criterion (each of its nodes has two neighbours on
  it, Mathlib's `Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two`), so a connected positive-definite diagram is a tree;
  Mathlib's `IsTree.exists_vert_degree_one_of_nontrivial` and `Connected.induce_compl_singleton_of_degree_eq_one` give a
  leaf whose removal leaves it connected. Positive definiteness passes to the rest (`posDef_comap`).
* **Putting the leaf back** (`iso_attach_remove`, `Iso.attach`): the diagram is the rest, classified as `A_k`, `D_k` or
  `E_k`, with one leaf attached at a node `a` (`attach`).
* **One step** (`stepA`, `stepD`, `stepE`): a leaf attached to `A_k`, `D_k`, `E_k` is `A_{k+1}`, `D_{k+1}`, `E_{k+1}` by an
  explicit relabelling, or contains `Ẽ₇`, `Ẽ₈`, `D̃₄`, `D̃` (`notA_e7`, `notA_e8`, `notA_e8r`, `notD_d4`, `notD_e8a`,
  `notD_e8b`, `notD_tilde`), uniformly in `k`. The finitely many cases on `D₄, …, D₇` and `E₆, E₇, E₈` are checked by
  `decide` on small tables (`goodD_*`, `goodE_*`, `notE_*`).

Searched before writing (`rg --no-ignore --hidden` over `Vendor`, `Theorems`, `Definitions`, `Ports`, `intake`, `.lake`):
no classification of Dynkin diagrams is in the tree or in Mathlib. Used by name: Mathlib's cycle, tree and leaf lemmas
above. Not used: `ADEInequality.classification` (the step-by-step certificates need no `1/p + 1/q + 1/r > 1`),
`YangMills.TriangleLattice.star_posDef` / `star_affine_null` of `PlaneJoins/TriangleStar.lean` (the null vector of the
`(2, 3, 6)` star, that is of `Ẽ₈`, as in `e8Aff_lc` here, but over `ℝ`, on its own star form and behind heavy imports),
`RH.Connect.E8Arithmetic.cartanOfEdges` / `d4Aff` (definitions only).
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix

namespace Diagram

variable {n m k : ℕ}

/-! ## The form node by node, and the local criterion -/

/-- The form `cᵀ (2I − A) c`, node by node: `Σ_i c_i (2 c_i − Σ_{j ∼ i} c_j)`. -/
theorem qform_eq (D : Diagram n) (c : Fin n → ℤ) :
    c ⬝ᵥ (D.cartan *ᵥ c) = ∑ i, c i * (2 * c i - ∑ j, if D.adj i j then c j else 0) := by
  simp only [dotProduct, mulVec, cartan, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h : ∀ j, (if i = j then (2 : ℤ) else if D.adj i j then -1 else 0) * c j
      = (if i = j then 2 * c j else 0) - (if D.adj i j then c j else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij; simp [D.irrefl]
    · simp only [hij, if_false]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

/-- **The local criterion.** A nonzero vector `c ≥ 0` with `2 c_i ≤ Σ_{j ∼ i} c_j` at every node of its support has
`cᵀ (2I − A) c ≤ 0`, so the diagram is not positive definite. The null vectors of the affine diagrams and the indicator
of a cycle are such vectors. -/
theorem not_posDef_of_lc (D : Diagram n) (c : Fin n → ℕ) (hc : ∃ i, c i ≠ 0)
    (hlc : ∀ i, c i ≠ 0 → 2 * c i ≤ ∑ j, if D.adj i j then c j else 0) : ¬ D.PosDef := by
  intro hD
  have hpos := hD (fun i => (c i : ℤ)) (by
    obtain ⟨i, hi⟩ := hc
    intro h
    exact hi (by simpa using congrFun h i))
  rw [qform_eq] at hpos
  refine absurd hpos (not_lt.mpr (Finset.sum_nonpos fun i _ => ?_))
  by_cases hi : c i = 0
  · simp [hi]
  · have h1 := hlc i hi
    have h2 : 2 * (c i : ℤ) ≤ ∑ j, if D.adj i j then (c j : ℤ) else 0 := by
      have := (Nat.cast_le (α := ℤ)).mpr h1
      push_cast [Nat.cast_sum, Nat.cast_ite] at this
      simpa using this
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- The local criterion as a finite check. -/
def lcCheck (D : Diagram n) (c : Fin n → ℕ) : Bool :=
  (List.finRange n).any (fun i => c i != 0) &&
    (List.finRange n).all fun i =>
      c i == 0 || decide (2 * c i ≤ ((List.finRange n).map fun j => if D.adj i j then c j else 0).sum)

theorem lcCheck_spec (D : Diagram n) (c : Fin n → ℕ) (h : D.lcCheck c = true) :
    (∃ i, c i ≠ 0) ∧ ∀ i, c i ≠ 0 → 2 * c i ≤ ∑ j, if D.adj i j then c j else 0 := by
  simp only [lcCheck, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
    bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨i, hi⟩, h2⟩ := h
  refine ⟨⟨i, hi⟩, fun j hj => ?_⟩
  rcases h2 j trivial with h | h
  · exact absurd h hj
  · rwa [← Fin.sum_univ_def] at h

theorem not_posDef_of_lcCheck (D : Diagram n) (c : Fin n → ℕ) (h : D.lcCheck c = true) : ¬ D.PosDef :=
  not_posDef_of_lc D c (lcCheck_spec D c h).1 (lcCheck_spec D c h).2

/-! ## Pulling a diagram back along a map -/

/-- The diagram pulled back along `f`: `i ∼ j` when `f i ∼ f j`. -/
def comap (D : Diagram n) (f : Fin m → Fin n) : Diagram m where
  adj i j := D.adj (f i) (f j)
  symm _ _ := D.symm _ _
  irrefl _ := D.irrefl _

theorem ext' {D D' : Diagram n} (h : ∀ i j, D.adj i j = D'.adj i j) : D = D' := by
  cases D; cases D'
  simp only [Diagram.mk.injEq]
  funext i j
  exact h i j

theorem sum_eq_sum_comp {f : Fin m → Fin n} (hf : Function.Injective f) (g : Fin n → ℤ)
    (hg : ∀ x, x ∉ Set.range f → g x = 0) : ∑ x, g x = ∑ i, g (f i) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := f) (fun i _ j _ h => hf h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hg
  rintro ⟨i, rfl⟩
  exact hx (Finset.mem_image_of_mem f (Finset.mem_univ i))

/-- Positive definiteness passes to the diagram pulled back along an injective map (an induced subdiagram, or a
relabelling). -/
theorem posDef_comap (D : Diagram n) {f : Fin m → Fin n} (hf : Function.Injective f) (hD : D.PosDef) :
    (D.comap f).PosDef := by
  intro c hc
  classical
  set c' : Fin n → ℤ := Function.extend f c 0 with hc'
  have hc'f : ∀ i, c' (f i) = c i := fun i => hf.extend_apply c 0 i
  have hc'0 : ∀ x, x ∉ Set.range f → c' x = 0 := fun x hx => by
    rw [hc', Function.extend_apply' _ _ _ (by simpa using hx)]
    rfl
  have hne : c' ≠ 0 := by
    intro h
    apply hc
    funext i
    rw [← hc'f i, h]
    rfl
  have key := hD c' hne
  rw [qform_eq] at key ⊢
  rw [sum_eq_sum_comp hf _ (fun x hx => by rw [hc'0 x hx, zero_mul])] at key
  convert key using 2 with i
  rw [hc'f]
  congr 2
  rw [sum_eq_sum_comp hf _ (fun x hx => by rw [hc'0 x hx]; simp)]
  exact Finset.sum_congr rfl fun j _ => by rw [hc'f]; try rfl

/-! ## Isomorphism -/

theorem iso_iff {D D' : Diagram n} : D.Iso D' ↔ ∃ σ : Equiv.Perm (Fin n), D' = D.comap σ := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, ext' fun i j => (hσ i j).symm⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, fun i j => rfl⟩

theorem Iso.refl (D : Diagram n) : D.Iso D := ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem Iso.symm {D D' : Diagram n} (h : D.Iso D') : D'.Iso D := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun i j => ?_⟩
  rw [← hσ]
  simp

theorem Iso.trans {D D' D'' : Diagram n} (h : D.Iso D') (h' : D'.Iso D'') : D.Iso D'' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  refine ⟨τ.trans σ, fun i j => ?_⟩
  simp only [Equiv.trans_apply, hσ, hτ]

theorem Iso.posDef {D D' : Diagram n} (h : D.Iso D') (hD : D.PosDef) : D'.PosDef := by
  obtain ⟨σ, rfl⟩ := iso_iff.mp h
  exact posDef_comap D σ.injective hD

/-- A relabelling of `Fin n` given by its values. -/
noncomputable def natPerm (n : ℕ) (f : ℕ → ℕ) (hf : ∀ x < n, f x < n) (hinj : ∀ x < n, ∀ y < n, f x = f y → x = y) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨f i.val, hf _ i.2⟩)
    (Finite.injective_iff_bijective.mp fun i j h => Fin.ext (hinj _ i.2 _ j.2 (congrArg Fin.val h)))

@[simp] theorem natPerm_val (n : ℕ) (f : ℕ → ℕ) (hf : ∀ x < n, f x < n)
    (hinj : ∀ x < n, ∀ y < n, f x = f y → x = y) (i : Fin n) : (natPerm n f hf hinj i).val = f i.val := rfl

/-- An embedding of `Fin m` in `Fin n` given by its values. -/
def natEmb (m n : ℕ) (g : ℕ → ℕ) (hg : ∀ x < m, g x < n) : Fin m → Fin n := fun i => ⟨g i.val, hg _ i.2⟩

@[simp] theorem natEmb_val (m n : ℕ) (g : ℕ → ℕ) (hg : ∀ x < m, g x < n) (i : Fin m) :
    (natEmb m n g hg i).val = g i.val := rfl

theorem natEmb_injective (m n : ℕ) (g : ℕ → ℕ) (hg : ∀ x < m, g x < n)
    (hinj : ∀ x < m, ∀ y < m, g x = g y → x = y) : Function.Injective (natEmb m n g hg) :=
  fun i j h => Fin.ext (hinj _ i.2 _ j.2 (congrArg Fin.val h))

/-- **Containing an affine diagram.** If `Y` meets the local criterion with `c` and `f` carries the edges of `Y` to edges
of `D`, then `D` is not positive definite. -/
theorem not_posDef_of_embed (D : Diagram n) (Y : Diagram m) (c : Fin m → ℕ) (hY : Y.lcCheck c = true)
    (f : Fin m → Fin n) (hf : Function.Injective f) (hedge : ∀ i j, Y.adj i j = true → D.adj (f i) (f j) = true) :
    ¬ D.PosDef := by
  intro hD
  obtain ⟨hc, hlc⟩ := lcCheck_spec Y c hY
  refine not_posDef_of_lc (D.comap f) c hc (fun i hi => (hlc i hi).trans (Finset.sum_le_sum fun j _ => ?_))
    (posDef_comap D hf hD)
  by_cases h : Y.adj i j = true
  · have h' : (D.comap f).adj i j = true := hedge i j h
    simp [h, h']
  · simp [h]

/-! ## Trees: a positive-definite diagram has no cycle, so a connected one has a leaf -/

/-- The simple graph of a diagram. -/
def toGraph (D : Diagram n) : SimpleGraph (Fin n) where
  Adj i j := D.adj i j = true
  symm := ⟨fun i j h => by rw [D.symm]; exact h⟩
  loopless := ⟨fun i h => by rw [D.irrefl] at h; exact Bool.false_ne_true h⟩

@[simp] theorem toGraph_adj (D : Diagram n) (i j : Fin n) : D.toGraph.Adj i j ↔ D.adj i j = true := Iff.rfl

instance (D : Diagram n) : DecidableRel D.toGraph.Adj := fun i j => inferInstanceAs (Decidable (D.adj i j = true))

/-- A positive-definite diagram has no cycle: the indicator of a cycle meets the local criterion (every node of a cycle
has two neighbours on it, `Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two`). -/
theorem isAcyclic_of_posDef (D : Diagram n) (hD : D.PosDef) : D.toGraph.IsAcyclic := by
  classical
  intro u p hp
  set S : Finset (Fin n) := p.support.toFinset with hS
  refine not_posDef_of_lc D (fun i => if i ∈ S then 1 else 0) ⟨u, by simp [S]⟩ (fun i hi => ?_) hD
  have hiS : i ∈ S := by
    by_contra h
    simp [h] at hi
  simp only [hiS, if_true, mul_one]
  have h2 := hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hiS)
  have hsub : p.toSubgraph.neighborSet i ⊆ ↑(Finset.univ.filter fun j => D.adj i j = true ∧ j ∈ S) := by
    intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    exact ⟨hj.adj_sub, List.mem_toFinset.mpr ((p.mem_verts_toSubgraph).mp hj.snd_mem)⟩
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [h2, Set.ncard_coe_finset, Finset.card_filter] at hle
  refine hle.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  by_cases h1 : D.adj i j = true <;> by_cases h3 : j ∈ S <;> simp [h1, h3]

theorem toGraph_connected (D : Diagram (k + 1)) (h : D.Connected) : D.toGraph.Connected :=
  (SimpleGraph.connected_iff _).mpr
    ⟨fun i j => (SimpleGraph.reachable_iff_reflTransGen i j).mpr (h i j), inferInstance⟩

/-- The diagram with the node `v` removed, relabelled by `Fin.succAbove`. -/
def remove (D : Diagram (k + 1)) (v : Fin (k + 1)) : Diagram k := D.comap v.succAbove

theorem connected_remove (D : Diagram (k + 1)) (v : Fin (k + 1)) (h : (D.toGraph.induce {v}ᶜ).Connected) :
    (D.remove v).Connected := by
  intro i j
  have hmem : ∀ i : Fin k, v.succAbove i ∈ ({v}ᶜ : Set (Fin (k + 1))) := fun i => by
    simp [Fin.succAbove_ne]
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (h.preconnected ⟨_, hmem i⟩ ⟨_, hmem j⟩)
  have hex : ∀ x : ({v}ᶜ : Set (Fin (k + 1))), ∃ z, v.succAbove z = x.1 := fun x =>
    Fin.exists_succAbove_eq (Set.mem_compl_singleton_iff.mp x.2)
  choose g hg using hex
  have hgi : ∀ i : Fin k, g ⟨_, hmem i⟩ = i := fun i => Fin.succAbove_right_injective (hg _)
  have := Relation.ReflTransGen.lift (p := fun a b : Fin k => (D.remove v).adj a b = true) g
    (fun a b hab => by
      show D.adj (v.succAbove (g a)) (v.succAbove (g b)) = true
      rw [hg, hg]
      exact hab) _ _ hr
  change Relation.ReflTransGen _ (g _) (g _) at this
  rwa [hgi, hgi] at this

/-- A connected positive-definite diagram on at least two nodes has a leaf whose removal leaves it connected
(`IsTree.exists_vert_degree_one_of_nontrivial`, `Connected.induce_compl_singleton_of_degree_eq_one`). -/
theorem exists_leaf (D : Diagram (k + 2)) (hc : D.Connected) (hD : D.PosDef) :
    ∃ v : Fin (k + 2), ∃ a : Fin (k + 1), (D.remove v).Connected ∧ ∀ b, D.adj v (v.succAbove b) = decide (b = a) := by
  have hT : D.toGraph.IsTree := ⟨toGraph_connected D hc, isAcyclic_of_posDef D hD⟩
  obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have huv : u ≠ v := fun h => by
    subst h
    exact D.toGraph.irrefl hu
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq huv
  refine ⟨v, a, connected_remove D v (hT.connected.induce_compl_singleton_of_degree_eq_one hv), fun b => ?_⟩
  by_cases hb : b = a
  · subst hb
    rw [ha]
    simpa using hu
  · rw [decide_eq_false hb]
    by_contra h
    simp only [Bool.not_eq_false] at h
    exact hb (Fin.succAbove_right_injective ((huniq _ h).trans ha.symm))

/-! ## Attaching a leaf -/

/-- `X` with a new node `k` joined to `a` only. -/
def attach (X : Diagram k) (a : Fin k) : Diagram (k + 1) where
  adj i j := if h : i.val < k ∧ j.val < k then X.adj ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else decide (i.val = k ∧ j.val = a.val) || decide (j.val = k ∧ i.val = a.val)
  symm i j := by
    by_cases h : i.val < k ∧ j.val < k
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
      exact X.symm _ _
    · rw [dif_neg h, dif_neg fun h' => h ⟨h'.2, h'.1⟩]
      exact Bool.or_comm _ _
  irrefl i := by
    by_cases h : i.val < k
    · rw [dif_pos ⟨h, h⟩]
      exact X.irrefl _
    · rw [dif_neg fun h' => h h'.1]
      have := a.2
      simp only [Bool.or_self, decide_eq_false_iff_not, not_and]
      omega

@[simp] theorem attach_castSucc (X : Diagram k) (a i j : Fin k) :
    (attach X a).adj i.castSucc j.castSucc = X.adj i j := by
  simp [attach]

@[simp] theorem attach_last_castSucc (X : Diagram k) (a j : Fin k) :
    (attach X a).adj (Fin.last k) j.castSucc = decide (j = a) := by
  have := j.2
  simp [attach, Fin.ext_iff]
  omega

@[simp] theorem attach_castSucc_last (X : Diagram k) (a i : Fin k) :
    (attach X a).adj i.castSucc (Fin.last k) = decide (i = a) := by
  rw [(attach X a).symm]
  exact attach_last_castSucc X a i

@[simp] theorem attach_last_last (X : Diagram k) (a : Fin k) : (attach X a).adj (Fin.last k) (Fin.last k) = false :=
  (attach X a).irrefl _

/-- A diagram is its leaf `v` attached to the rest. -/
theorem iso_attach_remove (D : Diagram (k + 1)) (v : Fin (k + 1)) (a : Fin k)
    (ha : ∀ b, D.adj v (v.succAbove b) = decide (b = a)) : D.Iso (attach (D.remove v) a) := by
  let τ : Fin (k + 1) → Fin (k + 1) := fun i => Fin.lastCases v (fun i => v.succAbove i) i
  have hτ : Function.Injective τ := by
    intro i j h
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [τ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · rfl
    · exact absurd h.symm (Fin.succAbove_ne _ _)
    · exact absurd h (Fin.succAbove_ne _ _)
    · rw [Fin.succAbove_right_injective h]
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ), fun i j => ?_⟩
  simp only [Equiv.ofBijective_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [τ, Fin.lastCases_last, Fin.lastCases_castSucc, attach_last_last, attach_last_castSucc,
      attach_castSucc_last, attach_castSucc, D.irrefl, ha]
  · rw [D.symm, ha]
  · rfl

/-- Attaching a leaf respects isomorphism. -/
theorem Iso.attach {Y X : Diagram k} (h : Y.Iso X) (a : Fin k) : ∃ b, (attach Y a).Iso (attach X b) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm a, ?_⟩
  let τ : Fin (k + 1) → Fin (k + 1) := fun i => Fin.lastCases (Fin.last k) (fun i => (σ i).castSucc) i
  have hτ : Function.Injective τ := by
    intro i j h
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [τ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · rfl
    · exact absurd h.symm (Fin.castSucc_ne_last _)
    · exact absurd h (Fin.castSucc_ne_last _)
    · rw [σ.injective (Fin.castSucc_injective _ h)]
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ), fun i j => ?_⟩
  simp only [Equiv.ofBijective_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [τ, Fin.lastCases_last, Fin.lastCases_castSucc, attach_last_last, attach_last_castSucc,
      attach_castSucc_last, attach_castSucc, hσ, Equiv.eq_symm_apply]


/-! ## The diagrams by node numbers -/

/-- The edges of `A_n` on node numbers. -/
def RA (x y : ℕ) : Prop := x + 1 = y ∨ y + 1 = x

/-- The edges of `D_n` on node numbers. -/
def RD (n x y : ℕ) : Prop :=
  ((x + 1 = y ∧ y + 2 ≤ n) ∨ (x + 3 = n ∧ y + 1 = n)) ∨ ((y + 1 = x ∧ x + 2 ≤ n) ∨ (y + 3 = n ∧ x + 1 = n))

/-- The edges of `E_n` on node numbers. -/
def RE (n x y : ℕ) : Prop :=
  ((x + 1 = y ∧ y + 2 ≤ n) ∨ (x = 2 ∧ y + 1 = n ∧ 3 < n)) ∨ ((y + 1 = x ∧ x + 2 ≤ n) ∨ (y = 2 ∧ x + 1 = n ∧ 3 < n))

/-- The edges of a diagram on `k` nodes with the leaf `k` attached at `a`. -/
def RL (R : ℕ → ℕ → Prop) (k a x y : ℕ) : Prop := (x < k ∧ y < k ∧ R x y) ∨ (x = k ∧ y = a) ∨ (y = k ∧ x = a)

theorem aDiag_adj (i j : Fin n) : (aDiag n).adj i j = true ↔ RA i.val j.val := by
  simp [aDiag, ofRel, RA]

theorem dDiag_adj (i j : Fin n) : (dDiag n).adj i j = true ↔ RD n i.val j.val := by
  simp [dDiag, ofRel, RD]

theorem eDiag_adj (i j : Fin n) : (eDiag n).adj i j = true ↔ RE n i.val j.val := by
  simp [eDiag, ofRel, RE]

theorem attach_adj_iff (X : Diagram k) (R : ℕ → ℕ → Prop) (hR : ∀ i j : Fin k, X.adj i j = true ↔ R i.val j.val)
    (a : Fin k) (i j : Fin (k + 1)) : (attach X a).adj i j = true ↔ RL R k a.val i.val j.val := by
  have ha := a.2
  unfold RL
  by_cases h : i.val < k ∧ j.val < k
  · simp only [attach, dif_pos h, hR]
    constructor
    · intro hr
      exact Or.inl ⟨h.1, h.2, hr⟩
    · rintro (⟨_, _, hr⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hr
      · omega
      · omega
  · simp only [attach, dif_neg h, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · rintro (⟨h1, h2, _⟩ | h1 | h1)
      · exact absurd ⟨h1, h2⟩ h
      · exact Or.inl h1
      · exact Or.inr h1

theorem attachA_adj (a : Fin k) (i j : Fin (k + 1)) :
    (attach (aDiag k) a).adj i j = true ↔ RL RA k a.val i.val j.val :=
  attach_adj_iff _ RA aDiag_adj a i j

theorem attachD_adj (a : Fin k) (i j : Fin (k + 1)) :
    (attach (dDiag k) a).adj i j = true ↔ RL (RD k) k a.val i.val j.val :=
  attach_adj_iff _ (RD k) dDiag_adj a i j

/-! ## Attaching a leaf to `A_k` and `D_k`: the isomorphisms -/

theorem isoA_end (a : Fin k) (ha : a.val + 1 = k) : (attach (aDiag k) a).Iso (aDiag (k + 1)) := by
  refine ⟨Equiv.refl _, fun i j => ?_⟩
  rw [Equiv.refl_apply, Equiv.refl_apply, Bool.eq_iff_iff, attachA_adj, aDiag_adj]
  have := i.2
  have := j.2
  simp only [RL, RA]
  omega

theorem isoA_rot (a : Fin k) (ha : a.val = 0) : (attach (aDiag k) a).Iso (aDiag (k + 1)) := by
  refine ⟨natPerm (k + 1) (fun x => if x = 0 then k else x - 1) (fun x hx => by split_ifs <;> omega)
    (fun x hx y hy h => by split_ifs at h <;> omega), fun i j => ?_⟩
  rw [Bool.eq_iff_iff, attachA_adj, aDiag_adj, natPerm_val, natPerm_val]
  have := i.2
  have := j.2
  simp only [RL, RA]
  split_ifs <;> omega

theorem isoD_endA (a : Fin k) (ha : a.val + 2 = k) : (attach (aDiag k) a).Iso (dDiag (k + 1)) := by
  refine ⟨Equiv.refl _, fun i j => ?_⟩
  rw [Equiv.refl_apply, Equiv.refl_apply, Bool.eq_iff_iff, attachA_adj, dDiag_adj]
  have := i.2
  have := j.2
  simp only [RL, RA, RD]
  omega

theorem isoD_revA (a : Fin k) (ha : a.val = 1) : (attach (aDiag k) a).Iso (dDiag (k + 1)) := by
  refine ⟨natPerm (k + 1) (fun x => if x < k then k - 1 - x else x) (fun x hx => by split_ifs <;> omega)
    (fun x hx y hy h => by split_ifs at h <;> omega), fun i j => ?_⟩
  rw [Bool.eq_iff_iff, attachA_adj, dDiag_adj, natPerm_val, natPerm_val]
  have := i.2
  have := j.2
  simp only [RL, RA, RD]
  split_ifs <;> omega

theorem isoE_idA (a : Fin k) (ha : a.val = 2) : (attach (aDiag k) a).Iso (eDiag (k + 1)) := by
  refine ⟨Equiv.refl _, fun i j => ?_⟩
  rw [Equiv.refl_apply, Equiv.refl_apply, Bool.eq_iff_iff, attachA_adj, eDiag_adj]
  have := i.2
  have := j.2
  simp only [RL, RA, RE]
  omega

theorem isoE_revA (a : Fin k) (ha : a.val + 3 = k) : (attach (aDiag k) a).Iso (eDiag (k + 1)) := by
  refine ⟨natPerm (k + 1) (fun x => if x < k then k - 1 - x else x) (fun x hx => by split_ifs <;> omega)
    (fun x hx y hy h => by split_ifs at h <;> omega), fun i j => ?_⟩
  rw [Bool.eq_iff_iff, attachA_adj, eDiag_adj, natPerm_val, natPerm_val]
  have := i.2
  have := j.2
  simp only [RL, RA, RE]
  split_ifs <;> omega

theorem isoD_rotD (a : Fin k) (ha : a.val = 0) (hk : 4 ≤ k) : (attach (dDiag k) a).Iso (dDiag (k + 1)) := by
  refine ⟨natPerm (k + 1) (fun x => if x = 0 then k else x - 1) (fun x hx => by split_ifs <;> omega)
    (fun x hx y hy h => by split_ifs at h <;> omega), fun i j => ?_⟩
  rw [Bool.eq_iff_iff, attachD_adj, dDiag_adj, natPerm_val, natPerm_val]
  have := i.2
  have := j.2
  simp only [RL, RD]
  split_ifs <;> omega


/-! ## The affine diagrams `D̃₄`, `Ẽ₇`, `Ẽ₈` and their null vectors -/

/-- The diagram on `Fin m` with the edges of a list. -/
def ofEdges (m : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 ≠ e.2) : Diagram m where
  adj i j := decide ((i.val, j.val) ∈ l ∨ (j.val, i.val) ∈ l)
  symm i j := by simp only [decide_eq_decide]; exact Or.comm
  irrefl i := by simp only [or_self, decide_eq_false_iff_not]; exact fun h => hl _ h rfl

theorem ofEdges_adj (m : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 ≠ e.2) (i j : Fin m) :
    (ofEdges m l hl).adj i j = true ↔ (i.val, j.val) ∈ l ∨ (j.val, i.val) ∈ l := by
  simp [ofEdges]

/-- The edges of `D̃₄`: the star with four arms. -/
def d4AffEdges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4)]
/-- The edges of `Ẽ₇`: arms `(4, 4, 2)`, the path `0 − ⋯ − 6` and `7` joined to `3`. -/
def e7AffEdges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (3, 7)]
/-- The edges of `Ẽ₈`: arms `(3, 6, 2)`, the path `0 − ⋯ − 7` and `8` joined to `2`. -/
def e8AffEdges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (2, 8)]

theorem d4AffEdges_ne : ∀ e ∈ d4AffEdges, e.1 ≠ e.2 := by decide
theorem e7AffEdges_ne : ∀ e ∈ e7AffEdges, e.1 ≠ e.2 := by decide
theorem e8AffEdges_ne : ∀ e ∈ e8AffEdges, e.1 ≠ e.2 := by decide

/-- The null vector `(2; 1, 1, 1, 1)` of `D̃₄`. -/
theorem d4Aff_lc : (ofEdges 5 d4AffEdges d4AffEdges_ne).lcCheck ![2, 1, 1, 1, 1] = true := by decide
/-- The null vector of `Ẽ₇`. -/
theorem e7Aff_lc : (ofEdges 8 e7AffEdges e7AffEdges_ne).lcCheck ![1, 2, 3, 4, 3, 2, 1, 2] = true := by decide
/-- The null vector of `Ẽ₈`: the marks of the highest root of `E₈`, with `6` at the branch node. -/
theorem e8Aff_lc : (ofEdges 9 e8AffEdges e8AffEdges_ne).lcCheck ![2, 4, 6, 5, 4, 3, 2, 1, 3] = true := by decide

/-- **An affine diagram by node numbers.** `g` carries the nodes of the affine diagram `Y` injectively into `D`, and its
edges to edges of `D`: `D` is not positive definite. -/
theorem not_posDef_of_valEmb (D : Diagram n) (R : ℕ → ℕ → Prop) (hR : ∀ i j : Fin n, D.adj i j = true ↔ R i.val j.val)
    (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 ≠ e.2) (c : Fin m → ℕ) (hY : (ofEdges m l hl).lcCheck c = true)
    (g : ℕ → ℕ) (hg : ∀ x < m, g x < n) (hinj : ∀ x < m, ∀ y < m, g x = g y → x = y)
    (he : ∀ e ∈ l, R (g e.1) (g e.2)) : ¬ D.PosDef := by
  refine not_posDef_of_embed D _ c hY (natEmb m n g hg) (natEmb_injective m n g hg hinj) fun i j hij => ?_
  rw [ofEdges_adj] at hij
  rcases hij with h | h
  · rw [hR, natEmb_val, natEmb_val]
    exact he _ h
  · rw [D.symm, hR, natEmb_val, natEmb_val]
    exact he _ h

/-! ## Attaching a leaf to `A_k` and `D_k`: the affine subdiagrams -/

/-- Arms `(4, 4, 2)` in `A_k` with a leaf at `a`, `3 ≤ a ≤ k − 4`: `Ẽ₇`. -/
theorem notA_e7 (a : Fin k) (h3 : 3 ≤ a.val) (h4 : a.val + 4 ≤ k) : ¬ (attach (aDiag k) a).PosDef :=
  not_posDef_of_valEmb _ _ (attachA_adj a) _ _ _ e7Aff_lc (fun x => if x < 7 then a.val - 3 + x else k)
    (fun x hx => by split_ifs <;> omega) (fun x hx y hy h => by split_ifs at h <;> omega)
    (by simp only [e7AffEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      RL, RA]; norm_num; omega)

/-- Arms `(3, k − 2, 2)`, `k ≥ 8`, in `A_k` with a leaf at `2`: `Ẽ₈`. -/
theorem notA_e8 (a : Fin k) (h2 : a.val = 2) (hk : 8 ≤ k) : ¬ (attach (aDiag k) a).PosDef :=
  not_posDef_of_valEmb _ _ (attachA_adj a) _ _ _ e8Aff_lc (fun x => if x < 8 then x else k)
    (fun x hx => by split_ifs <;> omega) (fun x hx y hy h => by split_ifs at h <;> omega)
    (by simp only [e8AffEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      RL, RA]; norm_num; omega)

/-- The same at the other end, the leaf at `k − 3`. -/
theorem notA_e8r (a : Fin k) (h2 : a.val + 3 = k) (hk : 8 ≤ k) : ¬ (attach (aDiag k) a).PosDef :=
  not_posDef_of_valEmb _ _ (attachA_adj a) _ _ _ e8Aff_lc (fun x => if x < 8 then k - 1 - x else k)
    (fun x hx => by split_ifs <;> omega) (fun x hx y hy h => by split_ifs at h <;> omega)
    (by simp only [e8AffEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      RL, RA]; norm_num; omega)

/-- A leaf at the branch node of `D_k`: four arms, `D̃₄`. -/
theorem notD_d4 (a : Fin k) (h : a.val + 3 = k) (hk : 4 ≤ k) : ¬ (attach (dDiag k) a).PosDef :=
  not_posDef_of_valEmb _ _ (attachD_adj a) _ _ _ d4Aff_lc
    (fun x => if x = 0 then k - 3 else if x = 1 then k - 4 else if x = 2 then k - 2 else if x = 3 then k - 1 else k)
    (fun x hx => by split_ifs <;> omega) (fun x hx y hy h => by split_ifs at h <;> omega)
    (by simp only [d4AffEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      RL, RD]; norm_num; omega)

/-- A leaf at the short arm `k − 2` of `D_k`, `k ≥ 8`: arms `(3, 2, k − 2)`, `Ẽ₈`. -/
theorem notD_e8a (a : Fin k) (h : a.val + 2 = k) (hk : 8 ≤ k) : ¬ (attach (dDiag k) a).PosDef :=
  not_posDef_of_valEmb _ _ (attachD_adj a) _ _ _ e8Aff_lc
    (fun x => if x = 0 then k else if x < 8 then k - 1 - x else k - 1)
    (fun x hx => by split_ifs <;> omega) (fun x hx y hy h => by split_ifs at h <;> omega)
    (by simp only [e8AffEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      RL, RD]; norm_num; omega)

/-- A leaf at the short arm `k − 1` of `D_k`, `k ≥ 8`: `Ẽ₈`. -/
theorem notD_e8b (a : Fin k) (h : a.val + 1 = k) (hk : 8 ≤ k) : ¬ (attach (dDiag k) a).PosDef :=
  not_posDef_of_valEmb _ _ (attachD_adj a) _ _ _ e8Aff_lc
    (fun x => if x = 0 then k else if x = 1 then k - 1 else if x < 8 then k - 1 - x else k - 2)
    (fun x hx => by split_ifs <;> omega) (fun x hx y hy h => by split_ifs at h <;> omega)
    (by simp only [e8AffEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      RL, RD]; norm_num; omega)


/-! ## A second branch node in `D_k`: `D̃` -/

/-- The weights of `D̃` in `D_k` with a leaf at `a`, `1 ≤ a ≤ k − 4`: `1` at `a − 1` and at the new node `k`, `2` from
`a` to the branch node `k − 3`, `1` at the two short arms `k − 2`, `k − 1`. -/
def cDt (k a x : ℕ) : ℕ :=
  if x = k then 1 else if x + 1 = a then 1 else if a ≤ x ∧ x + 3 ≤ k then 2
  else if x + 2 = k ∨ x + 1 = k then 1 else 0

/-- The neighbours of `i` listed by node numbers bound the sum over all of them. -/
theorem le_sum_adj_vals (D : Diagram n) (R : ℕ → ℕ → Prop) (hR : ∀ i j : Fin n, D.adj i j = true ↔ R i.val j.val)
    (c : ℕ → ℕ) (i : Fin n) (l : List ℕ) (hl : l.Nodup) (hlt : ∀ y ∈ l, y < n) (hadj : ∀ y ∈ l, R i.val y) :
    (l.map c).sum ≤ ∑ j, if D.adj i j then c j.val else 0 := by
  classical
  have hmap : (Finset.univ.filter fun j : Fin n => j.val ∈ l).map Fin.valEmbedding = l.toFinset := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hy
      exact ⟨⟨y, hlt y hy⟩, hy, rfl⟩
  rw [← List.sum_toFinset _ hl, ← hmap, Finset.sum_map]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ∈ l), c (Fin.valEmbedding j)
      = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ∈ l), if D.adj i j then c j.val else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_filter] at hj
        rw [if_pos ((hR i j).mpr (hadj _ hj.2))]
        rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- A leaf at `a`, `1 ≤ a ≤ k − 4`, of `D_k` makes a second branch node: `D̃_{k − a + 1}`. -/
theorem notD_tilde (a : Fin k) (h1 : 1 ≤ a.val) (h4 : a.val + 4 ≤ k) : ¬ (attach (dDiag k) a).PosDef := by
  obtain ⟨a, ha⟩ := a
  simp only at h1 h4
  have v1 : ∀ x, x = k → cDt k a x = 1 := fun x hx => by unfold cDt; rw [if_pos hx]
  have v2 : ∀ x, x + 1 = a → cDt k a x = 1 := fun x hx => by unfold cDt; split_ifs <;> omega
  have v3 : ∀ x, a ≤ x → x + 3 ≤ k → cDt k a x = 2 := fun x hx hx' => by unfold cDt; split_ifs <;> omega
  have v4 : ∀ x, x + 2 = k ∨ x + 1 = k → cDt k a x = 1 := fun x hx => by unfold cDt; split_ifs <;> omega
  refine not_posDef_of_lc _ (fun i => cDt k a i.val) ⟨Fin.last k, by simp [v1]⟩ (fun i hi => ?_)
  obtain ⟨x, hx⟩ := i
  have hc : x = k ∨ x + 1 = a ∨ (a ≤ x ∧ x + 3 ≤ k) ∨ x + 2 = k ∨ x + 1 = k := by
    simp only at hi
    unfold cDt at hi
    split_ifs at hi <;> omega
  have key := le_sum_adj_vals _ _ (attachD_adj ⟨a, ha⟩) (cDt k a) ⟨x, hx⟩
  simp only at key ⊢
  rcases hc with h | h | ⟨h, h'⟩ | h | h
  · refine le_trans ?_ (key [a] (by simp) (by simp; omega) (by simp [RL]; omega))
    simp [v1 x h, v3 a le_rfl (by omega)]
  · refine le_trans ?_ (key [a] (by simp) (by simp; omega) (by simp [RL, RD]; omega))
    simp [v2 x h, v3 a le_rfl (by omega)]
  · by_cases hxa : x = a
    · refine le_trans ?_ (key [a - 1, k, a + 1] (by simp; omega) (by simp; omega) (by simp [RL, RD]; omega))
      simp [v3 x h h', v2 (a - 1) (by omega), v1 k rfl, v3 (a + 1) (by omega) (by omega)]
    · by_cases hxk : x + 3 = k
      · refine le_trans ?_
          (key [x - 1, k - 2, k - 1] (by simp; omega) (by simp; omega) (by simp [RL, RD]; omega))
        simp [v3 x h h', v3 (x - 1) (by omega) (by omega), v4 (k - 2) (by omega), v4 (k - 1) (by omega)]
      · refine le_trans ?_ (key [x - 1, x + 1] (by simp) (by simp; omega) (by simp [RL, RD]; omega))
        simp [v3 x h h', v3 (x - 1) (by omega) (by omega), v3 (x + 1) (by omega) (by omega)]
  · refine le_trans ?_ (key [k - 3] (by simp) (by simp) (by simp [RL, RD]; omega))
    simp [v4 x (Or.inl h), v3 (k - 3) (by omega) (by omega)]
  · refine le_trans ?_ (key [k - 3] (by simp) (by simp) (by simp [RL, RD]; omega))
    simp [v4 x (Or.inr h), v3 (k - 3) (by omega) (by omega)]


/-! ## The finitely many cases: `D₄, …, D₇` with a leaf on a short arm, and `E₆`, `E₇`, `E₈` with a leaf

Each is checked by `decide`: an explicit relabelling for the positive-definite ones, an explicit vector meeting the
local criterion (the null vector of an affine subdiagram, `Ẽ₆`, `Ẽ₇`, `Ẽ₈`, `D̃₄`, `D̃₅`, `D̃₆` or `D̃₇`) for the others. -/

/-- The good diagrams on `k` nodes: `A_k`, `D_k` (`k ≥ 4`), `E_k` (`k = 6, 7, 8`). -/
def Good (k : ℕ) (D : Diagram k) : Prop :=
  D.Iso (aDiag k) ∨ (4 ≤ k ∧ D.Iso (dDiag k)) ∨ ((k = 6 ∨ k = 7 ∨ k = 8) ∧ D.Iso (eDiag k))

theorem Good.of_iso {D D' : Diagram k} (h : D.Iso D') (hg : Good k D') : Good k D := by
  rcases hg with h1 | ⟨h4, h1⟩ | ⟨h6, h1⟩
  · exact Or.inl (h.trans h1)
  · exact Or.inr (Or.inl ⟨h4, h.trans h1⟩)
  · exact Or.inr (Or.inr ⟨h6, h.trans h1⟩)

theorem goodD_4_2 : Good 5 (attach (dDiag 4) ⟨2, by decide⟩) :=
  Or.inr (Or.inl ⟨by decide, natPerm 5 (fun x => [4, 2, 1, 0, 3].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodD_4_3 : Good 5 (attach (dDiag 4) ⟨3, by decide⟩) :=
  Or.inr (Or.inl ⟨by decide, natPerm 5 (fun x => [4, 3, 1, 0, 2].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodD_5_3 : Good 6 (attach (dDiag 5) ⟨3, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 6 (fun x => [0, 1, 2, 3, 5, 4].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodD_5_4 : Good 6 (attach (dDiag 5) ⟨4, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 6 (fun x => [0, 1, 2, 4, 5, 3].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodD_6_4 : Good 7 (attach (dDiag 6) ⟨4, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 7 (fun x => [6, 4, 3, 2, 1, 0, 5].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodD_6_5 : Good 7 (attach (dDiag 6) ⟨5, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 7 (fun x => [6, 5, 3, 2, 1, 0, 4].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodD_7_5 : Good 8 (attach (dDiag 7) ⟨5, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 8 (fun x => [7, 5, 4, 3, 2, 1, 0, 6].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodD_7_6 : Good 8 (attach (dDiag 7) ⟨6, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 8 (fun x => [7, 6, 4, 3, 2, 1, 0, 5].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodE_6_0 : Good 7 (attach (eDiag 6) ⟨0, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 7 (fun x => [4, 3, 2, 1, 0, 6, 5].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodE_6_4 : Good 7 (attach (eDiag 6) ⟨4, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 7 (fun x => [0, 1, 2, 3, 4, 6, 5].getD x 0) (by decide) (by decide), by decide⟩)

theorem goodE_7_5 : Good 8 (attach (eDiag 7) ⟨5, by decide⟩) :=
  Or.inr (Or.inr ⟨by decide, natPerm 8 (fun x => [0, 1, 2, 3, 4, 5, 7, 6].getD x 0) (by decide) (by decide), by decide⟩)

theorem notE_6_1 : ¬ (attach (eDiag 6) ⟨1, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![1, 2, 2, 1, 0, 1, 1] (by decide)

theorem notE_6_2 : ¬ (attach (eDiag 6) ⟨2, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 1, 0, 1, 1] (by decide)

theorem notE_6_3 : ¬ (attach (eDiag 6) ⟨3, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 2, 1, 1, 1] (by decide)

theorem notE_6_5 : ¬ (attach (eDiag 6) ⟨5, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![1, 2, 3, 2, 1, 2, 1] (by decide)

theorem notE_7_0 : ¬ (attach (eDiag 7) ⟨0, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![2, 3, 4, 3, 2, 1, 2, 1] (by decide)

theorem notE_7_1 : ¬ (attach (eDiag 7) ⟨1, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![1, 2, 2, 1, 0, 0, 1, 1] (by decide)

theorem notE_7_2 : ¬ (attach (eDiag 7) ⟨2, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 1, 0, 0, 1, 1] (by decide)

theorem notE_7_3 : ¬ (attach (eDiag 7) ⟨3, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 2, 1, 0, 1, 1] (by decide)

theorem notE_7_4 : ¬ (attach (eDiag 7) ⟨4, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 2, 2, 1, 1, 1] (by decide)

theorem notE_7_6 : ¬ (attach (eDiag 7) ⟨6, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![1, 2, 3, 2, 1, 0, 2, 1] (by decide)

theorem notE_8_0 : ¬ (attach (eDiag 8) ⟨0, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![2, 3, 4, 3, 2, 1, 0, 2, 1] (by decide)

theorem notE_8_1 : ¬ (attach (eDiag 8) ⟨1, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![1, 2, 2, 1, 0, 0, 0, 1, 1] (by decide)

theorem notE_8_2 : ¬ (attach (eDiag 8) ⟨2, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 1, 0, 0, 0, 1, 1] (by decide)

theorem notE_8_3 : ¬ (attach (eDiag 8) ⟨3, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 2, 1, 0, 0, 1, 1] (by decide)

theorem notE_8_4 : ¬ (attach (eDiag 8) ⟨4, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 2, 2, 1, 0, 1, 1] (by decide)

theorem notE_8_5 : ¬ (attach (eDiag 8) ⟨5, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![0, 1, 2, 2, 2, 2, 1, 1, 1] (by decide)

theorem notE_8_6 : ¬ (attach (eDiag 8) ⟨6, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![2, 4, 6, 5, 4, 3, 2, 3, 1] (by decide)

theorem notE_8_7 : ¬ (attach (eDiag 8) ⟨7, by decide⟩).PosDef :=
  not_posDef_of_lcCheck _ ![1, 2, 3, 2, 1, 0, 0, 2, 1] (by decide)


/-! ## One step: a leaf attached to `A_k`, `D_k` or `E_k` -/

/-- A leaf attached to `A_k`: `A_{k+1}` at an end, `D_{k+1}` next to an end, `E₆, E₇, E₈` two from an end of `A₅, A₆, A₇`;
otherwise `Ẽ₈` or `Ẽ₇` is inside and it is not positive definite. -/
theorem stepA (a : Fin k) (h : (attach (aDiag k) a).PosDef) : Good (k + 1) (attach (aDiag k) a) := by
  have ha := a.2
  by_cases h1 : a.val + 1 = k
  · exact Or.inl (isoA_end a h1)
  by_cases h2 : a.val = 0
  · exact Or.inl (isoA_rot a h2)
  by_cases h3 : a.val + 2 = k
  · exact Or.inr (Or.inl ⟨by omega, isoD_endA a h3⟩)
  by_cases h4 : a.val = 1
  · exact Or.inr (Or.inl ⟨by omega, isoD_revA a h4⟩)
  by_cases h5 : a.val = 2
  · by_cases h8 : k ≤ 7
    · exact Or.inr (Or.inr ⟨by omega, isoE_idA a h5⟩)
    · exact absurd h (notA_e8 a h5 (by omega))
  by_cases h6 : a.val + 3 = k
  · by_cases h8 : k ≤ 7
    · exact Or.inr (Or.inr ⟨by omega, isoE_revA a h6⟩)
    · exact absurd h (notA_e8r a h6 (by omega))
  exact absurd h (notA_e7 a (by omega) (by omega))

/-- A leaf attached to `D_k`, `k ≥ 4`: `D_{k+1}` at the end of the long arm; `D₅, E₆, E₇, E₈` on a short arm of
`D₄, …, D₇`; otherwise `D̃₄`, `D̃` or `Ẽ₈` is inside. -/
theorem stepD (hk : 4 ≤ k) (a : Fin k) (h : (attach (dDiag k) a).PosDef) : Good (k + 1) (attach (dDiag k) a) := by
  obtain ⟨a, ha⟩ := a
  by_cases h0 : a = 0
  · exact Or.inr (Or.inl ⟨by omega, isoD_rotD ⟨a, ha⟩ h0 hk⟩)
  by_cases h3 : a + 3 = k
  · exact absurd h (notD_d4 ⟨a, ha⟩ h3 hk)
  by_cases h12 : a + 2 = k ∨ a + 1 = k
  · by_cases h8 : k ≤ 7
    · interval_cases k
      · obtain rfl | rfl : a = 2 ∨ a = 3 := by omega
        · exact goodD_4_2
        · exact goodD_4_3
      · obtain rfl | rfl : a = 3 ∨ a = 4 := by omega
        · exact goodD_5_3
        · exact goodD_5_4
      · obtain rfl | rfl : a = 4 ∨ a = 5 := by omega
        · exact goodD_6_4
        · exact goodD_6_5
      · obtain rfl | rfl : a = 5 ∨ a = 6 := by omega
        · exact goodD_7_5
        · exact goodD_7_6
    · rcases h12 with h12 | h12
      · exact absurd h (notD_e8a ⟨a, ha⟩ h12 (by omega))
      · exact absurd h (notD_e8b ⟨a, ha⟩ h12 (by omega))
  exact absurd h (notD_tilde ⟨a, ha⟩ (by simp only; omega) (by simp only; omega))

/-- A leaf attached to `E₆`, `E₇`, `E₈`: `E₇` at the ends of the long arms of `E₆`, `E₈` at the end of the long arm of
`E₇`; otherwise an affine diagram is inside. -/
theorem stepE (hk : k = 6 ∨ k = 7 ∨ k = 8) (a : Fin k) (h : (attach (eDiag k) a).PosDef) :
    Good (k + 1) (attach (eDiag k) a) := by
  obtain ⟨a, ha⟩ := a
  rcases hk with rfl | rfl | rfl
  · interval_cases a
    · exact goodE_6_0
    · exact absurd h notE_6_1
    · exact absurd h notE_6_2
    · exact absurd h notE_6_3
    · exact goodE_6_4
    · exact absurd h notE_6_5
  · interval_cases a
    · exact absurd h notE_7_0
    · exact absurd h notE_7_1
    · exact absurd h notE_7_2
    · exact absurd h notE_7_3
    · exact absurd h notE_7_4
    · exact goodE_7_5
    · exact absurd h notE_7_6
  · interval_cases a
    · exact absurd h notE_8_0
    · exact absurd h notE_8_1
    · exact absurd h notE_8_2
    · exact absurd h notE_8_3
    · exact absurd h notE_8_4
    · exact absurd h notE_8_5
    · exact absurd h notE_8_6
    · exact absurd h notE_8_7

/-! ## The classification -/

/-- **ADE for connected positive-definite diagrams**, on any number of nodes, by induction: remove a leaf, classify the
rest, put the leaf back. -/
theorem good_of_connected_posDef (k : ℕ) : ∀ D : Diagram (k + 1), D.Connected → D.PosDef → Good (k + 1) D := by
  induction k with
  | zero =>
    intro D _ _
    refine Or.inl ⟨Equiv.refl _, fun i j => ?_⟩
    have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
    subst hij
    rw [Equiv.refl_apply, D.irrefl, (aDiag _).irrefl]
  | succ k ih =>
    intro D hc hD
    obtain ⟨v, a, hrc, ha⟩ := exists_leaf D hc hD
    have hI := iso_attach_remove D v a ha
    have hP : (attach (D.remove v) a).PosDef := hI.posDef hD
    refine Good.of_iso hI ?_
    rcases ih (D.remove v) hrc (posDef_comap D Fin.succAbove_right_injective hD) with h1 | ⟨h4, h1⟩ | ⟨h6, h1⟩
    · obtain ⟨b, hb⟩ := h1.attach a
      exact Good.of_iso hb (stepA b (hb.posDef hP))
    · obtain ⟨b, hb⟩ := h1.attach a
      exact Good.of_iso hb (stepD h4 b (hb.posDef hP))
    · obtain ⟨b, hb⟩ := h1.attach a
      exact Good.of_iso hb (stepE h6 b (hb.posDef hP))

end Diagram

open Diagram

/-- **ADE** (`ClassifyConnected`): a connected positive-definite diagram on `0 < k ≤ 16` nodes is `A_k`, `D_k` (`k ≥ 4`)
or `E_k` (`k = 6, 7, 8`). The bound `16` is not used. -/
theorem classifyConnected : ClassifyConnected := by
  intro k hk _ D hc hD
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact good_of_connected_posDef k D hc hD

end RH.WittRoots

#print axioms RH.WittRoots.classifyConnected
