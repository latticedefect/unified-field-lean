import Mathlib

/-!
# Kirchhoff's matrix-tree theorem for a network with constant row sums

For a square matrix `B` whose rows all sum to `N` (a gluing: `B i k` edges from `i` to `k`), each diagonal entry of the
adjugate of the Laplacian `N·I − B` counts the spanning trees directed toward that vertex, each tree weighed by the product of
the multiplicities of its edges (**`matrix_tree`**). A tree toward `j` is written as a map `f`: each vertex `i ≠ j` points to its
next vertex `f i`, `f j = j`, and every path `i, f i, f (f i), …` reaches `j` (`IsTreeTo`).

**The proof.** Row `i ≠ j` of `N·I − B` is `Σ_k B i k (e_i − e_k)`, and in the adjugate row `j` is replaced by `e_j`. The
determinant is multilinear in the rows, so it is `Σ_f (Π_{i ≠ j} B i (f i)) · det(rows e_i − e_{f i}, e_j)`
(`adjugate_expand`). That determinant is `1` when `f` is a tree: ordered by the distance to `j` the matrix is triangular with
ones on the diagonal (`det_stepMat_of_tree`). It is `0` otherwise: a path that never reaches `j` ends in a cycle avoiding `j`,
and the rows of the cycle sum to zero (`det_stepMat_of_not_tree`).

Used for the supersingular network at 167 in `NetworkTrees/Trees167`, where the trees toward each class number
`1089` times its mass, `90387 = 83 · 1089` in all.
-/

set_option autoImplicit false

namespace RH.NetworkTrees

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A spanning tree toward `j`**, as a map: every vertex points to a next one, `j` to itself, and every path reaches `j`. -/
def IsTreeTo (j : ι) (f : ι → ι) : Prop := f j = j ∧ ∀ i, ∃ n, f^[n] i = j

open Classical in
/-- **The spanning trees toward `j`**, each weighed by the multiplicities `B i (f i)` of its edges. -/
noncomputable def treeCount {R : Type*} [CommRing R] (B : Matrix ι ι R) (j : ι) : R :=
  ∑ f ∈ (univ : Finset (ι → ι)).filter (IsTreeTo j), ∏ i ∈ univ.erase j, B i (f i)

/-- The integer matrix of a map: rows `e_i − e_{f i}` for `i ≠ j`, and `e_j`. -/
def stepMat (j : ι) (f : ι → ι) : Matrix ι ι ℤ :=
  Matrix.of fun i k => if i = j then (if k = j then 1 else 0) else (if k = i then 1 else 0) - (if k = f i then 1 else 0)

/-! ## A tree: triangular by distance -/

theorem det_stepMat_of_tree {j : ι} {f : ι → ι} (hf : IsTreeTo j f) : (stepMat j f).det = 1 := by
  classical
  obtain ⟨-, hr⟩ := hf
  let d : ι → ℕ := fun i => Nat.find (hr i)
  have hd : ∀ i, f^[d i] i = j := fun i => Nat.find_spec (hr i)
  have hdmin : ∀ i n, f^[n] i = j → d i ≤ n := fun i n h => Nat.find_min' (hr i) h
  have hlt : ∀ i, i ≠ j → d (f i) < d i := by
    intro i hi
    have h0 : d i ≠ 0 := by
      intro h
      have := hd i
      rw [h, Function.iterate_zero_apply] at this
      exact hi this
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h1 : f^[n] (f i) = j := by
      have := hd i
      rwa [hn, Function.iterate_succ_apply] at this
    have := hdmin (f i) n h1
    omega
  have hfi : ∀ i, i ≠ j → f i ≠ i := fun i hi h => by
    have := hlt i hi
    rw [h] at this
    omega
  have hdj : ∀ k, k ≠ j → 0 < d k := fun k hk => by
    have := hlt k hk
    omega
  have hb : (stepMat j f).BlockTriangular (fun i => OrderDual.toDual (d i)) := by
    intro i k hik
    have hik' : d i < d k := hik
    have hki : k ≠ i := fun h => by rw [h] at hik'; omega
    simp only [stepMat, of_apply]
    by_cases hi : i = j
    · have hkj : k ≠ j := fun h => hki (h.trans hi.symm)
      simp [hi, hkj]
    · have h2 : k ≠ f i := fun h => by
        rw [h] at hik'
        have := hlt i hi
        omega
      simp [hi, hki, h2]
  rw [hb.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have h1 : (stepMat j f).toSquareBlock (fun i => OrderDual.toDual (d i)) a = 1 := by
    ext ⟨i, hi⟩ ⟨k, hk⟩
    have hdk : d i = d k := by
      have := hi.trans hk.symm
      exact OrderDual.toDual_inj.mp this
    simp only [toSquareBlock_def, of_apply, one_apply, Subtype.mk.injEq, stepMat]
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j
      · simp [hkj]
      · simp [hkj, Ne.symm (hfi k hkj)]
    · have hik : i ≠ k := Ne.symm hki
      by_cases hij : i = j
      · have hkj : k ≠ j := fun h => hki (h.trans hij.symm)
        simp [hij, hkj, Ne.symm hkj]
      · have h2 : k ≠ f i := fun h => by
          rw [h] at hdk
          have := hlt i hij
          omega
        simp [hij, hki, h2, hik]
  rw [h1, det_one]

/-! ## Not a tree: a cycle whose rows cancel -/

theorem det_stepMat_of_not_tree {j : ι} {f : ι → ι} (hnot : ¬ ∀ i, ∃ n, f^[n] i = j) : (stepMat j f).det = 0 := by
  classical
  simp only [not_forall, not_exists] at hnot
  obtain ⟨i, hi⟩ := hnot
  obtain ⟨a₀, b₀, hab₀, he₀⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] i)
  obtain ⟨a, b, hlt, he⟩ : ∃ a b, a < b ∧ f^[a] i = f^[b] i := by
    rcases Nat.lt_or_gt_of_ne hab₀ with h | h
    · exact ⟨a₀, b₀, h, he₀⟩
    · exact ⟨b₀, a₀, h, he₀.symm⟩
  set x := f^[a] i with hx
  set p := b - a with hp
  have hp0 : 0 < p := by omega
  have hpx : f^[p] x = x := by
    rw [hx, ← Function.iterate_add_apply, show p + a = b by omega]
    exact he.symm
  have hxj : ∀ k, f^[k] x ≠ j := fun k => by
    rw [hx, ← Function.iterate_add_apply]
    exact hi _
  set C : Finset ι := (range p).image fun k => f^[k] x with hC
  have hxC : x ∈ C := mem_image.2 ⟨0, mem_range.2 hp0, rfl⟩
  have hCj : ∀ c ∈ C, c ≠ j := by
    intro c hc
    obtain ⟨k, -, rfl⟩ := mem_image.1 hc
    exact hxj k
  have hmaps : ∀ c ∈ C, f c ∈ C := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
    rw [mem_range] at hk
    rcases Nat.lt_or_ge (k + 1) p with h | h
    · exact mem_image.2 ⟨k + 1, mem_range.2 h, by rw [Function.iterate_succ_apply']⟩
    · refine mem_image.2 ⟨0, mem_range.2 hp0, ?_⟩
      rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' f k x, show k.succ = p by omega, hpx]
  have hsub : C ⊆ C.image f := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
    rw [mem_range] at hk
    rcases k with _ | k
    · refine mem_image.2 ⟨f^[p - 1] x, mem_image.2 ⟨p - 1, mem_range.2 (by omega), rfl⟩, ?_⟩
      rw [← Function.iterate_succ_apply' f (p - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hp0, hpx]
      rfl
    · exact mem_image.2 ⟨f^[k] x, mem_image.2 ⟨k, mem_range.2 (by omega), rfl⟩, by rw [Function.iterate_succ_apply']⟩
  have himg : C.image f = C := by
    refine Finset.Subset.antisymm ?_ hsub
    intro c hc
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
    exact hmaps c' hc'
  have hinj : Set.InjOn f C := Finset.card_image_iff.mp (by rw [himg])
  let w : ι → ℤ := fun c => if c ∈ C then 1 else 0
  have hw : w ≠ 0 := fun h => by
    have := congrFun h x
    simp [w, hxC] at this
  have hvec : w ᵥ* stepMat j f = 0 := by
    funext k
    simp only [vecMul, dotProduct, Pi.zero_apply]
    have hterm : ∀ c, w c * stepMat j f c k =
        if c ∈ C then ((if k = c then (1 : ℤ) else 0) - (if k = f c then 1 else 0)) else 0 := by
      intro c
      by_cases hc : c ∈ C
      · simp [w, hc, stepMat, hCj c hc]
      · simp [w, hc]
    rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_sub_distrib]
    have h2 : ∑ c ∈ C, (if k = f c then (1 : ℤ) else 0) = ∑ c ∈ C.image f, (if k = c then (1 : ℤ) else 0) :=
      (Finset.sum_image (f := fun c => if k = c then (1 : ℤ) else 0) (g := f) hinj).symm
    rw [h2, himg, sub_self]
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨w, hw, hvec⟩

/-! ## The expansion -/

theorem adjugate_expand {R : Type*} [CommRing R] (B : Matrix ι ι R) (N : R) (hrow : ∀ i, ∑ k, B i k = N) (j : ι) :
    (N • (1 : Matrix ι ι R) - B).adjugate j j =
      ∑ f : ι → ι, (∏ i, (if i = j then (if f i = j then (1 : R) else 0) else B i (f i))) * (((stepMat j f).det : ℤ) : R) := by
  classical
  let c : ι → ι → R := fun i k => if i = j then (if k = j then 1 else 0) else B i k
  let v : ι → ι → ι → R := fun i k l =>
    (((if i = j then (if l = j then 1 else 0) else (if l = i then 1 else 0) - (if l = k then 1 else 0) : ℤ)) : R)
  have hrows : (N • (1 : Matrix ι ι R) - B).updateRow j (Pi.single j 1) = fun i => ∑ k, c i k • v i k := by
    funext i l
    rw [Finset.sum_apply]
    by_cases hi : i = j
    · subst hi
      rw [updateRow_self]
      by_cases hl : l = i
      · subst hl; simp [c, v]
      · simp [c, v, hl]
    · rw [updateRow_ne hi]
      have e : ∀ k, (c i k • v i k) l = B i k * (if l = i then 1 else 0) - (if l = k then B i k else 0) := by
        intro k
        simp only [c, v, hi, if_false, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, Finset.sum_ite_eq]
      by_cases hl : l = i
      · subst hl; simp
      · simp [hl, Ne.symm hl]
  have hdet : ∀ f : ι → ι, Matrix.det (fun i => v i (f i)) = (((stepMat j f).det : ℤ) : R) := by
    intro f
    have hm : (fun i => v i (f i)) = (Int.castRingHom R).mapMatrix (stepMat j f) := by
      funext i l
      simp [v, stepMat]
    rw [hm, ← RingHom.map_det]
    rfl
  rw [adjugate_apply, hrows]
  have h1 : Matrix.det (fun i => ∑ k, c i k • v i k) = ∑ f : ι → ι, Matrix.det (fun i => c i (f i) • v i (f i)) :=
    (Matrix.detRowAlternating (R := R) (n := ι)).toMultilinearMap.map_sum (fun i k => c i k • v i k)
  rw [h1]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h2 : Matrix.det (fun i => c i (f i) • v i (f i)) = (∏ i, c i (f i)) • Matrix.det (fun i => v i (f i)) :=
    (Matrix.detRowAlternating (R := R) (n := ι)).toMultilinearMap.map_smul_univ (fun i => c i (f i)) (fun i => v i (f i))
  rw [h2, hdet, smul_eq_mul]

/-- **Kirchhoff's matrix-tree theorem**: for `B` with every row summing to `N`, the diagonal entry of the adjugate of
`N·I − B` at `j` is the weighted number of spanning trees toward `j`. -/
theorem matrix_tree {R : Type*} [CommRing R] (B : Matrix ι ι R) (N : R) (hrow : ∀ i, ∑ k, B i k = N) (j : ι) :
    (N • (1 : Matrix ι ι R) - B).adjugate j j = treeCount B j := by
  classical
  rw [adjugate_expand B N hrow j, treeCount, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), if_pos rfl]
  have hE : ∏ i ∈ univ.erase j, (if i = j then (if f i = j then (1 : R) else 0) else B i (f i)) =
      ∏ i ∈ univ.erase j, B i (f i) :=
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
  rw [hE]
  by_cases hfj : f j = j
  · by_cases hr : ∀ i, ∃ n, f^[n] i = j
    · rw [if_pos hfj, if_pos ⟨hfj, hr⟩, det_stepMat_of_tree ⟨hfj, hr⟩]
      simp
    · rw [if_pos hfj, if_neg (fun h => hr h.2), det_stepMat_of_not_tree hr]
      simp
  · rw [if_neg hfj, if_neg (fun h => hfj h.1)]
    simp

end RH.NetworkTrees
