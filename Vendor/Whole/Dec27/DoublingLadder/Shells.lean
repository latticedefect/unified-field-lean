import Vendor.Whole.Dec27.DoublingLadder.Step

/-!
# What doubling does to the shortest vectors, at every length

For a lattice `L` of vectors of length `n = 2^m` and its double `dbl k L` (`Step.lean`):

* **`dbl_min`**: if every nonzero vector of `L` has `x · x ≥ μ`, every nonzero vector of the double has `v · v ≥ 2μ`. The flip doubles
  the form (`flipJ_dot`), and a vector with one half zero is a flipped vector;
* **`dbl_shell`**: the vectors of the double with `v · v = 2μ` are exactly `(Jx, 0)` and `(0, Jx)` with `x` shortest in `L`, and `(u, w)` with
  `u`, `w` shortest in `L` and `u − w` in the flipped lattice: what stays, what swings, and what opens out between;
* **`mates_orth`**: the partners `w` of one `u` are a frame: any two are equal, opposite, or at right angles, because their difference and
  their sum are both flipped vectors. So there are at most `2n` (`mates_le`);
* **`shell_count`**: the count of the double is `2|S| + Σ_u #partners(u)`. So where the count is `(2n + 2)|S|`, every `u` has exactly `2n`
  partners (`mates_eq`).

`tower` is the doubling repeated from `ℤ²` without end: `tower_stable` (the flip maps every floor into itself) and `tower_min` (the shortest
length of the floor `m`, in `2^{m+1}` dimensions, is at least `2^m`), for every `m`.
-/

set_option autoImplicit false

namespace RH.DoublingLadder

open Matrix Finset RH.CodeDescent
open RH.BW32Clifford (sgnZ sgnZ_add_one sgnZ_mul_self)

variable {m : ℕ}

/-! ## 1. Halves of sums and of dot products -/

theorem sum_halves {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ (m + 1)) → M) :
    ∑ x, f x = ∑ x, f (loIx m x) + ∑ x, f (hiIx m x) := by
  rw [← Equiv.sum_comp (finCongr (two_pow_halves m)) f, Fin.sum_univ_add]
  rfl

theorem dot_halves (v v' : Fin (2 ^ (m + 1)) → ℤ) : v ⬝ᵥ v' = lo v ⬝ᵥ lo v' + hi v ⬝ᵥ hi v' :=
  sum_halves fun x => v x * v' x

theorem ext_halves {α : Type*} {v v' : Fin (2 ^ (m + 1)) → α} (h0 : lo v = lo v') (h1 : hi v = hi v') : v = v' := by
  funext x
  obtain ⟨y, rfl⟩ := (finCongr (two_pow_halves m)).surjective x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) y
  · exact congrFun h0 i
  · exact congrFun h1 i

/-- The vector with lower half `u` and upper half `w`. -/
def join {α : Type*} (u w : Fin (2 ^ m) → α) : Fin (2 ^ (m + 1)) → α :=
  fun x => Fin.append u w (Fin.cast (two_pow_halves m).symm x)

theorem lo_join {α : Type*} (u w : Fin (2 ^ m) → α) : lo (join u w) = u := by
  funext x
  exact Fin.append_left u w x

theorem hi_join {α : Type*} (u w : Fin (2 ^ m) → α) : hi (join u w) = w := by
  funext x
  exact Fin.append_right u w x

theorem lo_zero : lo (0 : Fin (2 ^ (m + 1)) → ℤ) = 0 := rfl

theorem hi_zero : hi (0 : Fin (2 ^ (m + 1)) → ℤ) = 0 := rfl

theorem dot_nonneg {n : ℕ} (x : Fin n → ℤ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-! ## 2. The flip doubles the form -/

theorem sum_nb (k : Fin m) (f : Fin (2 ^ m) → ℤ) : ∑ x, f (nb k x) = ∑ x, f x :=
  Fintype.sum_bijective (nb k) (Function.Involutive.bijective (nb_nb k)) _ _ fun _ => rfl

/-- **The flip doubles dot products**: `J_k / √2` is orthogonal. -/
theorem flipJ_dot (k : Fin m) (u v : Fin (2 ^ m) → ℤ) : flipJ k u ⬝ᵥ flipJ k v = 2 * (u ⬝ᵥ v) := by
  have hcross : ∑ x, u (nb k x) * (sgnZ (ptEquiv m x k) * v x) + ∑ x, sgnZ (ptEquiv m x k) * u x * v (nb k x) = 0 := by
    rw [← sum_nb k fun x => sgnZ (ptEquiv m x k) * u x * v (nb k x), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [nb_nb, pt_nb_k, sgnZ_add_one]
    ring
  have hτ := sum_nb k fun x => u x * v x
  simp only [dotProduct, flipJ_apply]
  have : ∀ x, (u (nb k x) + sgnZ (ptEquiv m x k) * u x) * (v (nb k x) + sgnZ (ptEquiv m x k) * v x) =
      u (nb k x) * v (nb k x) + u (nb k x) * (sgnZ (ptEquiv m x k) * v x) +
        sgnZ (ptEquiv m x k) * u x * v (nb k x) + (sgnZ (ptEquiv m x k) * sgnZ (ptEquiv m x k)) * (u x * v x) :=
    fun x => by ring
  simp_rw [this, sgnZ_mul_self, one_mul, Finset.sum_add_distrib]
  linear_combination hcross + hτ

theorem flipJ_injective (k : Fin m) : Function.Injective (flipJ k) := by
  intro x y h
  have h2 := congrArg (flipJ k) h
  rw [flipJ_flipJ, flipJ_flipJ] at h2
  funext i
  have := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

/-! ## 3. The shortest length doubles -/

/-- The three ways a vector of the double can look, with its length. -/
theorem dbl_cases {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {v : Fin (2 ^ (m + 1)) → ℤ} (hv : v ∈ dbl k L) :
    (hi v = 0 ∧ ∃ x ∈ L, lo v = flipJ k x ∧ v ⬝ᵥ v = 2 * (x ⬝ᵥ x)) ∨
      (lo v = 0 ∧ ∃ x ∈ L, hi v = flipJ k x ∧ v ⬝ᵥ v = 2 * (x ⬝ᵥ x)) ∨ (lo v ≠ 0 ∧ hi v ≠ 0) := by
  obtain ⟨-, -, x, hx, hd⟩ := mem_dbl.1 hv
  by_cases hh : hi v = 0
  · have e : lo v = flipJ k x := by rw [hd, hh, sub_zero]
    exact Or.inl ⟨hh, x, hx, e, by rw [dot_halves, hh, e, flipJ_dot, dotProduct_zero, add_zero]⟩
  · by_cases hl : lo v = 0
    · have e : hi v = flipJ k (-x) := by rw [map_neg, hd, hl, zero_sub, neg_neg]
      exact Or.inr (Or.inl ⟨hl, -x, L.neg_mem hx, e, by
        rw [dot_halves, hl, e, flipJ_dot, dotProduct_zero, zero_add]⟩)
    · exact Or.inr (Or.inr ⟨hl, hh⟩)

/-- **Doubling a lattice doubles its shortest length.** -/
theorem dbl_min {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {μ : ℤ} (hμ : ∀ x ∈ L, x ≠ 0 → μ ≤ x ⬝ᵥ x) :
    ∀ v ∈ dbl k L, v ≠ 0 → 2 * μ ≤ v ⬝ᵥ v := by
  intro v hv h0
  obtain ⟨hl, hh, -⟩ := mem_dbl.1 hv
  rcases dbl_cases hv with ⟨h, x, hx, e, hd⟩ | ⟨h, x, hx, e, hd⟩ | ⟨h1, h2⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact h0 (ext_halves (by rw [e, map_zero, lo_zero]) (by rw [h, hi_zero]))
    have := hμ x hx hx0
    linarith
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact h0 (ext_halves (by rw [h, lo_zero]) (by rw [e, map_zero, hi_zero]))
    have := hμ x hx hx0
    linarith
  · have := hμ _ hl h1
    have := hμ _ hh h2
    rw [dot_halves]
    linarith

/-- **The shortest vectors of the double, all of them**: `(Jx, 0)`, `(0, Jx)`, and `(u, w)` with `u − w` flipped. For a lattice that the
flip maps into itself. -/
theorem dbl_shell {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {μ : ℤ} (hst : ∀ x ∈ L, flipJ k x ∈ L)
    (hμ : ∀ x ∈ L, x ≠ 0 → μ ≤ x ⬝ᵥ x) (v : Fin (2 ^ (m + 1)) → ℤ) :
    (v ∈ dbl k L ∧ v ⬝ᵥ v = 2 * μ) ↔
      (∃ x, (x ∈ L ∧ x ⬝ᵥ x = μ) ∧ v = join (flipJ k x) 0) ∨ (∃ x, (x ∈ L ∧ x ⬝ᵥ x = μ) ∧ v = join 0 (flipJ k x)) ∨
        ∃ u w, (u ∈ L ∧ u ⬝ᵥ u = μ) ∧ (w ∈ L ∧ w ⬝ᵥ w = μ ∧ ∃ x ∈ L, flipJ k x = u - w) ∧ v = join u w := by
  constructor
  · rintro ⟨hv, hn⟩
    obtain ⟨hl, hh, hd⟩ := mem_dbl.1 hv
    rcases dbl_cases hv with ⟨h, x, hx, e, hd'⟩ | ⟨h, x, hx, e, hd'⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨x, ⟨hx, by linarith⟩, ext_halves (by rw [lo_join, e]) (by rw [hi_join, h])⟩
    · exact Or.inr (Or.inl ⟨x, ⟨hx, by linarith⟩, ext_halves (by rw [lo_join, h]) (by rw [hi_join, e])⟩)
    · have a := hμ _ hl h1
      have b := hμ _ hh h2
      rw [dot_halves] at hn
      exact Or.inr (Or.inr ⟨lo v, hi v, ⟨hl, by linarith⟩, ⟨hh, by linarith, hd⟩,
        ext_halves (lo_join _ _).symm (hi_join _ _).symm⟩)
  · rintro (⟨x, ⟨hx, hn⟩, rfl⟩ | ⟨x, ⟨hx, hn⟩, rfl⟩ | ⟨u, w, ⟨hu, hnu⟩, ⟨hw, hnw, hd⟩, rfl⟩)
    · refine ⟨mem_dbl.2 ?_, ?_⟩
      · rw [lo_join, hi_join, sub_zero]
        exact ⟨hst x hx, L.zero_mem, x, hx, rfl⟩
      · rw [dot_halves, lo_join, hi_join, flipJ_dot, hn, dotProduct_zero, add_zero]
    · refine ⟨mem_dbl.2 ?_, ?_⟩
      · rw [lo_join, hi_join, zero_sub]
        exact ⟨L.zero_mem, hst x hx, -x, L.neg_mem hx, map_neg _ _⟩
      · rw [dot_halves, lo_join, hi_join, flipJ_dot, hn, dotProduct_zero, zero_add]
    · refine ⟨mem_dbl.2 ?_, ?_⟩
      · rw [lo_join, hi_join]
        exact ⟨hu, hw, hd⟩
      · rw [dot_halves, lo_join, hi_join, hnu, hnw]
        ring

/-! ## 4. The partners of one vector are a frame -/

/-- **The partners of `u`**: the shortest vectors `w` of `L` that differ from `u` by a flipped vector. -/
def mates (k : Fin m) (L : AddSubgroup (Fin (2 ^ m) → ℤ)) (μ : ℤ) (u : Fin (2 ^ m) → ℤ) : Set (Fin (2 ^ m) → ℤ) :=
  {w | w ∈ L ∧ w ⬝ᵥ w = μ ∧ ∃ x ∈ L, flipJ k x = u - w}

/-- **Two partners of `u` are equal, opposite, or at right angles.** Their difference is a flipped vector, so it is `0` or has length at
least `2μ`; and so is their sum, because twice a vector is a flip. -/
theorem mates_orth {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {μ : ℤ} (hst : ∀ x ∈ L, flipJ k x ∈ L)
    (hμ : ∀ x ∈ L, x ≠ 0 → μ ≤ x ⬝ᵥ x) {u w w' : Fin (2 ^ m) → ℤ} (hw : w ∈ mates k L μ u) (hw' : w' ∈ mates k L μ u) :
    w = w' ∨ w = -w' ∨ w ⬝ᵥ w' = 0 := by
  obtain ⟨-, hn, x, hx, hd⟩ := hw
  obtain ⟨hwL', hn', x', hx', hd'⟩ := hw'
  have hdiff : flipJ k (x' - x) = w - w' := by rw [map_sub, hd, hd']; abel
  have hsum : flipJ k (x' - x + flipJ k w') = w + w' := by
    rw [map_add, hdiff, flipJ_flipJ, two_smul]
    abel
  have hc : w' ⬝ᵥ w = w ⬝ᵥ w' := dotProduct_comm _ _
  by_cases h1 : x' - x = 0
  · left
    rw [h1, map_zero] at hdiff
    exact (sub_eq_zero.1 hdiff.symm)
  · by_cases h2 : x' - x + flipJ k w' = 0
    · right; left
      rw [h2, map_zero] at hsum
      exact eq_neg_of_add_eq_zero_left hsum.symm
    · right; right
      have a := hμ _ (L.sub_mem hx' hx) h1
      have b := hμ _ (L.add_mem (L.sub_mem hx' hx) (hst _ hwL')) h2
      have a' := flipJ_dot k (x' - x) (x' - x)
      have b' := flipJ_dot k (x' - x + flipJ k w') (x' - x + flipJ k w')
      rw [hdiff, sub_dotProduct, dotProduct_sub, dotProduct_sub, hn, hn', hc] at a'
      rw [hsum, add_dotProduct, dotProduct_add, dotProduct_add, hn, hn', hc] at b'
      linarith

/-- At most `n` nonzero vectors of `ℤⁿ` are pairwise at right angles. -/
theorem orth_card {n : ℕ} (H : Finset (Fin n → ℤ)) (h0 : ∀ a ∈ H, a ⬝ᵥ a ≠ 0)
    (horth : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → a ⬝ᵥ b = 0) : H.card ≤ n := by
  have hli : LinearIndependent ℤ (fun h : H => (h : Fin n → ℤ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := congrArg (fun y : Fin n → ℤ => y ⬝ᵥ (j : Fin n → ℤ)) hg
    simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
    rw [Finset.sum_eq_single j (fun b _ hb => by
      rw [horth b b.2 j j.2 (fun e => hb (Subtype.ext e)), mul_zero]) (fun h => absurd (Finset.mem_univ j) h)] at h
    exact (mul_eq_zero.1 h).resolve_right (h0 j j.2)
  have := hli.fintype_card_le_finrank
  rwa [Module.finrank_fin_fun, Fintype.card_coe] at this

/-- Vectors that are pairwise equal, opposite or at right angles are at most `2n`. -/
theorem frame_card {n : ℕ} (F : Finset (Fin n → ℤ)) (h0 : ∀ a ∈ F, a ⬝ᵥ a ≠ 0)
    (hF : ∀ a ∈ F, ∀ b ∈ F, a = b ∨ a = -b ∨ a ⬝ᵥ b = 0) : F.card ≤ 2 * n := by
  classical
  -- half of the frame: pairwise at right angles, and every vector or its opposite is in it
  have key : ∀ F : Finset (Fin n → ℤ), (∀ a ∈ F, ∀ b ∈ F, a = b ∨ a = -b ∨ a ⬝ᵥ b = 0) →
      ∃ H ⊆ F, (∀ a ∈ H, ∀ b ∈ H, a ≠ b → a ⬝ᵥ b = 0) ∧ F ⊆ H ∪ H.image Neg.neg := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, le_rfl, by simp, by simp⟩
    | insert w F hw ih =>
      intro h
      obtain ⟨H, hHF, hH, hcov⟩ := ih fun a ha b hb => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      by_cases hin : w ∈ H ∪ H.image Neg.neg
      · exact ⟨H, hHF.trans (Finset.subset_insert _ _), hH, Finset.insert_subset hin hcov⟩
      · have hwo : ∀ b ∈ H, w ⬝ᵥ b = 0 := by
          intro b hb
          rcases h w (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem (hHF hb)) with e | e | e
          · exact absurd (Finset.mem_union_left _ (e ▸ hb)) hin
          · exact absurd (Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, hb, e.symm⟩)) hin
          · exact e
        refine ⟨insert w H, Finset.insert_subset_insert _ hHF, ?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact absurd rfl hab
          · exact hwo b hb'
          · rw [dotProduct_comm]
            exact hwo a ha'
          · exact hH a ha' b hb' hab
        · refine Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) (hcov.trans ?_)
          exact Finset.union_subset_union (Finset.subset_insert _ _) (Finset.image_subset_image (Finset.subset_insert _ _))
  obtain ⟨H, hHF, hH, hcov⟩ := key F hF
  have h1 := orth_card H (fun a ha => h0 a (hHF ha)) hH
  have h2 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h3 := Finset.card_image_le (s := H) (f := Neg.neg)
  omega

/-- The vectors of one length are finitely many. -/
theorem finite_len {n : ℕ} (P : (Fin n → ℤ) → Prop) (μ : ℤ) : {y : Fin n → ℤ | P y ∧ y ⬝ᵥ y = μ}.Finite := by
  refine (Finset.finite_toSet (ball n μ)).subset fun y hy => ?_
  rw [Finset.mem_coe, mem_ball, ← dot_self_eq]
  exact hy.2

theorem mates_finite (k : Fin m) (L : AddSubgroup (Fin (2 ^ m) → ℤ)) (μ : ℤ) (u : Fin (2 ^ m) → ℤ) :
    (mates k L μ u).Finite :=
  (finite_len (fun y => y ∈ L) μ).subset fun _ hw => ⟨hw.1, hw.2.1⟩

/-- **At most `2n` partners**, in dimension `n = 2^m`. -/
theorem mates_le {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {μ : ℤ} (h0 : 0 < μ) (hst : ∀ x ∈ L, flipJ k x ∈ L)
    (hμ : ∀ x ∈ L, x ≠ 0 → μ ≤ x ⬝ᵥ x) (u : Fin (2 ^ m) → ℤ) : (mates k L μ u).ncard ≤ 2 * 2 ^ m := by
  rw [Set.ncard_eq_toFinset_card _ (mates_finite k L μ u)]
  refine frame_card _ (fun a ha => ?_) (fun a ha b hb => ?_)
  · have := ((mates_finite k L μ u).mem_toFinset.1 ha).2.1
    omega
  · exact mates_orth hst hμ ((mates_finite k L μ u).mem_toFinset.1 ha) ((mates_finite k L μ u).mem_toFinset.1 hb)

/-! ## 5. The count -/

/-- **The count of the double**: `2|S| + Σ_{u ∈ S} #partners(u)`, `S` the shortest vectors of `L`. -/
theorem shell_count {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {μ : ℤ} (h0 : 0 < μ) (hst : ∀ x ∈ L, flipJ k x ∈ L)
    (hμ : ∀ x ∈ L, x ≠ 0 → μ ≤ x ⬝ᵥ x) :
    {v | v ∈ dbl k L ∧ v ⬝ᵥ v = 2 * μ}.ncard = 2 * (finite_len (fun y => y ∈ L) μ).toFinset.card +
      ∑ u ∈ (finite_len (fun y => y ∈ L) μ).toFinset, (mates k L μ u).ncard := by
  classical
  set S := (finite_len (fun y => y ∈ L) μ).toFinset with hS
  have hmem : ∀ y, y ∈ S ↔ y ∈ L ∧ y ⬝ᵥ y = μ := fun y => (finite_len (fun y => y ∈ L) μ).mem_toFinset
  let A : Finset (Fin (2 ^ (m + 1)) → ℤ) := S.image fun x => join (flipJ k x) 0
  let B : Finset (Fin (2 ^ (m + 1)) → ℤ) := S.image fun x => join 0 (flipJ k x)
  let C : Finset (Fin (2 ^ (m + 1)) → ℤ) :=
    (S.sigma fun u => (mates_finite k L μ u).toFinset).image fun p => join p.1 p.2
  have hne : ∀ x ∈ S, x ≠ 0 := by
    rintro x hx rfl
    have := ((hmem 0).1 hx).2
    rw [dotProduct_zero] at this
    omega
  have hJne : ∀ x ∈ S, flipJ k x ≠ 0 := fun x hx h => hne x hx (flipJ_injective k (by rw [h, map_zero]))
  have hset : {v | v ∈ dbl k L ∧ v ⬝ᵥ v = 2 * μ} = ↑(A ∪ (B ∪ C)) := by
    ext v
    rw [Set.mem_ofPred_eq, dbl_shell hst hμ]
    simp only [A, B, C, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_sigma, hmem,
      Set.Finite.mem_toFinset, Sigma.exists]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨u, w, hu, hw, rfl⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨u, w, ⟨hu, hw⟩, rfl⟩)
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨u, w, ⟨hu, hw⟩, rfl⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨u, w, hu, hw, rfl⟩)
  have hAB : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rcases Finset.mem_union.1 hv' with h | h
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      have := congrArg hi e
      rw [hi_join, hi_join] at this
      exact hJne y hy this
    · obtain ⟨⟨u, w⟩, hp, e⟩ := Finset.mem_image.1 h
      have := congrArg hi e
      rw [hi_join, hi_join] at this
      have hw := (mates_finite k L μ u).mem_toFinset.1 (Finset.mem_sigma.1 hp).2
      exact hne w ((hmem w).2 ⟨hw.1, hw.2.1⟩) this
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨⟨u, w⟩, hp, e⟩ := Finset.mem_image.1 hv'
    have := congrArg lo e
    rw [lo_join, lo_join] at this
    exact hne u (Finset.mem_sigma.1 hp).1 this
  have hA : A.card = S.card := Finset.card_image_of_injective _ fun x y h => flipJ_injective k (by
    have := congrArg lo h
    rwa [lo_join, lo_join] at this)
  have hB : B.card = S.card := Finset.card_image_of_injective _ fun x y h => flipJ_injective k (by
    have := congrArg hi h
    rwa [hi_join, hi_join] at this)
  have hC : C.card = ∑ u ∈ S, (mates k L μ u).ncard := by
    rw [Finset.card_image_of_injective, Finset.card_sigma]
    · exact Finset.sum_congr rfl fun u _ => (Set.ncard_eq_toFinset_card _ (mates_finite k L μ u)).symm
    · rintro ⟨u, w⟩ ⟨u', w'⟩ h
      have h1 := congrArg lo h
      have h2 := congrArg hi h
      rw [lo_join, lo_join] at h1
      rw [hi_join, hi_join] at h2
      simp only at h1 h2
      rw [h1, h2]
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hBC, hA, hB, hC]
  ring

/-- **Every frame is full where the count is `(2n + 2)|S|`**: then each shortest vector has exactly `2n` partners. -/
theorem mates_eq {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {μ : ℤ} (h0 : 0 < μ) (hst : ∀ x ∈ L, flipJ k x ∈ L)
    (hμ : ∀ x ∈ L, x ≠ 0 → μ ≤ x ⬝ᵥ x)
    (hN : {v | v ∈ dbl k L ∧ v ⬝ᵥ v = 2 * μ}.ncard = (2 * 2 ^ m + 2) * {y | y ∈ L ∧ y ⬝ᵥ y = μ}.ncard) :
    ∀ u ∈ L, u ⬝ᵥ u = μ → (mates k L μ u).ncard = 2 * 2 ^ m := by
  rw [shell_count h0 hst hμ, Set.ncard_eq_toFinset_card _ (finite_len (fun y => y ∈ L) μ)] at hN
  set S := (finite_len (fun y => y ∈ L) μ).toFinset with hS
  have hsum : ∑ u ∈ S, (mates k L μ u).ncard = ∑ _u ∈ S, 2 * 2 ^ m := by
    rw [Finset.sum_const, smul_eq_mul]
    have : (2 * 2 ^ m + 2) * S.card = 2 * S.card + S.card * (2 * 2 ^ m) := by ring
    omega
  have h := (Finset.sum_eq_sum_iff_of_le fun u _ => mates_le h0 hst hμ u).1 hsum
  exact fun u hu hn => h u ((finite_len (fun y => y ∈ L) μ).mem_toFinset.2 ⟨hu, hn⟩)

/-! ## 6. The tower, without end -/

theorem nb_loIx (k : Fin m) (x : Fin (2 ^ m)) : nb k.castSucc (loIx m x) = loIx m (nb k x) := by
  apply (ptEquiv (m + 1)).injective
  rw [pt_nb, ptEquiv_apply, ptEquiv_apply, pt_loIx, pt_loIx, ← ptEquiv_apply, ← ptEquiv_apply, pt_nb]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [sn_last, Pi.single_apply, (Fin.castSucc_lt_last k).ne']
  · simp [sn_castSucc, Pi.single_apply]

theorem nb_hiIx (k : Fin m) (x : Fin (2 ^ m)) : nb k.castSucc (hiIx m x) = hiIx m (nb k x) := by
  apply (ptEquiv (m + 1)).injective
  rw [pt_nb, ptEquiv_apply, ptEquiv_apply, pt_hiIx, pt_hiIx, ← ptEquiv_apply, ← ptEquiv_apply, pt_nb]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [sn_last, Pi.single_apply, (Fin.castSucc_lt_last k).ne']
  · simp [sn_castSucc, Pi.single_apply]

/-- **The flip on an old digit acts on each half by itself.** -/
theorem lo_flipJ (k : Fin m) (v : Fin (2 ^ (m + 1)) → ℤ) : lo (flipJ k.castSucc v) = flipJ k (lo v) := by
  funext x
  simp only [lo, flipJ_apply, nb_loIx]
  rw [ptEquiv_apply, pt_loIx, sn_castSucc, ← ptEquiv_apply]

theorem hi_flipJ (k : Fin m) (v : Fin (2 ^ (m + 1)) → ℤ) : hi (flipJ k.castSucc v) = flipJ k (hi v) := by
  funext x
  simp only [hi, flipJ_apply, nb_hiIx]
  rw [ptEquiv_apply, pt_hiIx, sn_castSucc, ← ptEquiv_apply]

/-- **The flip maps the double into itself** when it maps the lattice into itself. -/
theorem dbl_stable {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} (hst : ∀ x ∈ L, flipJ k x ∈ L) :
    ∀ v ∈ dbl k L, flipJ k.castSucc v ∈ dbl k L := by
  intro v hv
  obtain ⟨hl, hh, x, hx, hd⟩ := mem_dbl.1 hv
  refine mem_dbl.2 ⟨?_, ?_, flipJ k x, hst x hx, ?_⟩
  · rw [lo_flipJ]
    exact hst _ hl
  · rw [hi_flipJ]
    exact hst _ hh
  · rw [lo_flipJ, hi_flipJ, hd, map_sub]

/-- **The doubling repeated from `ℤ²`, without end**: the floor `m` has dimension `2^{m+1}`. -/
noncomputable def tower : (m : ℕ) → AddSubgroup (Fin (2 ^ (m + 1)) → ℤ)
  | 0 => ⊤
  | m + 1 => dbl (0 : Fin (m + 1)) (tower m)

/-- The flip maps every floor into itself. -/
theorem tower_stable : ∀ m, ∀ x ∈ tower m, flipJ (0 : Fin (m + 1)) x ∈ tower m
  | 0 => fun _ _ => AddSubgroup.mem_top _
  | m + 1 => dbl_stable (k := (0 : Fin (m + 1))) (tower_stable m)

/-- **Every floor is twice as roomy as the one before**: in dimension `2^{m+1}` the shortest vectors have `v · v ≥ 2^m`. -/
theorem tower_min : ∀ m, ∀ v ∈ tower m, v ≠ 0 → (2 : ℤ) ^ m ≤ v ⬝ᵥ v
  | 0 => fun v _ h0 => by
    have h := dot_nonneg v
    have h' : v ⬝ᵥ v ≠ 0 := fun h => h0 (dotProduct_self_eq_zero.1 h)
    rw [pow_zero]
    omega
  | m + 1 => fun v hv h0 => by
    rw [pow_succ, mul_comm]
    exact dbl_min (k := (0 : Fin (m + 1))) (tower_min m) v hv h0

end RH.DoublingLadder
