import Vendor.Whole.Dec25.PositiveGeometry.Amplituhedron

/-!
# Every point of the amplituhedron has exactly `k` sign flips

Tom, 2026-12-28: "Prove the projection", "Prove in Lean that our amplituhedron's points have exactly k flips; no new papers".

Arkani-Hamed, Thomas and Trnka, "Unwinding the Amplituhedron in Binary", arXiv:1704.05069: for `Y = C · Z` in the amplituhedron the sequence `⟨Y 1 2⟩, …, ⟨Y 1 n⟩` (`m = 2`, (5.6)), and
`⟨Y 1 2 3 4⟩, …, ⟨Y 1 2 3 n⟩` (`m = 4`, (5.13)), changes sign exactly `k` times. Here for the tree's `RH.PositiveGeometry.amplituhedron`: `Z` with positive ordered maximal minors, `C` totally
nonnegative of rank `k`, wherever none of the brackets of the sequence is zero.

* `nflips a K`: the number of `i < K` with `a i · a (i + 1) < 0`.
* **`flips_le`**, at most `k`: positive data allow no more. With `k + 1` flips there are `k + 2` places with alternating signs; with the vectors projected through they are `k + m + 1` vectors in
  `k + m` dimensions, whose one linear relation has alternating signs (`alternating_relation`), so every term of the relation has the same sign.
* **`le_flips`**, at least `k`, for `C` with every ordered maximal minor positive: the sequence is orthogonal to the rows of `C`. With fewer flips it is constant in sign on `k` consecutive blocks, and the
  sums of the columns of `C` over the blocks are independent (`block_tnn`, the tree's `det_mul_pos`).
* **`mem_closure_posMinors`**: every totally nonnegative `C` of rank `k` is a limit of matrices with every ordered maximal minor positive: adding a small multiple of a column to its neighbour lowers no
  minor and makes a new one positive.
* **`flips_two`**, **`flips_four`**: so exactly `k`, for `m = 2` and for the physical `m = 4`; `amplituhedron_flips_two`, `amplituhedron_flips_four`: for every point of the set.
* `hypotheses_met`: the hypotheses hold together at an explicit point.
* **`plane_bracket`**: the projection through `Y` to the plane, `u ↦ (⟨Y u f⟩/⟨Y e f⟩, ⟨Y e u⟩)`, takes `⟨Y u v⟩` to the bracket of plane vectors.

**What is classical.** `flips_le` and `le_flips` are Gantmacher and Krein's theorem on the sign changes of vectors in and orthogonal to a totally positive subspace; neither Mathlib nor the tree had it. The paper's
own argument for `Y = C Z` (its §5.4) moves columns step by step. The proof here does not use it.

**Not here.** The converse, that `⟨Y i i+1⟩ > 0` and `k` flips put `Y` in the amplituhedron. Points where a bracket of the sequence is zero.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ArkaniHamedJoin

open Matrix RH.PositiveGeometry RH.GrassmannJoin Filter Topology

variable {k n : ℕ}

/-! ## 1. Counting sign flips -/

/-- The number of `i < K` with `a i` and `a (i + 1)` of opposite signs. -/
def nflips (a : ℕ → ℝ) (K : ℕ) : ℕ := ((Finset.range K).filter fun i => a i * a (i + 1) < 0).card

theorem nflips_zero (a : ℕ → ℝ) : nflips a 0 = 0 := by simp [nflips]

theorem nflips_succ (a : ℕ → ℝ) (j : ℕ) : nflips a (j + 1) = nflips a j + if a j * a (j + 1) < 0 then 1 else 0 := by
  unfold nflips
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem nflips_succ_le (a : ℕ → ℝ) (j : ℕ) : nflips a (j + 1) ≤ nflips a j + 1 := by
  rw [nflips_succ]
  split_ifs <;> omega

theorem nflips_mono (a : ℕ → ℝ) : Monotone (nflips a) := monotone_nat_of_le_succ fun j => by
  rw [nflips_succ]
  omega

theorem nflips_le_self (a : ℕ → ℝ) : ∀ j, nflips a j ≤ j
  | 0 => (nflips_zero a).le
  | j + 1 => (nflips_succ_le a j).trans (Nat.succ_le_succ (nflips_le_self a j))

theorem rest_mono (a : ℕ → ℝ) : Monotone fun j => j - nflips a j := monotone_nat_of_le_succ fun j => by
  have h := nflips_succ_le a j
  show j - nflips a j ≤ j + 1 - nflips a (j + 1)
  omega

/-- The sign of `a j` is the sign of `a 0` turned over once for each flip before `j`. -/
theorem nflips_sign (a : ℕ → ℝ) (K : ℕ) (h : ∀ j ≤ K, a j ≠ 0) : ∀ j ≤ K, 0 < (-1 : ℝ) ^ nflips a j * (a 0 * a j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [nflips_zero, pow_zero, one_mul]
    exact mul_self_pos.2 (h 0 (Nat.zero_le K))
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hsq : 0 < a j * a j := mul_self_pos.2 (h j (by omega))
    rw [nflips_succ]
    refine (mul_pos_iff_of_pos_right hsq).1 ?_
    split_ifs with hf
    · have h2 := mul_pos h1 (neg_pos.2 hf)
      rw [pow_succ]
      calc (0 : ℝ) < _ := h2
        _ = _ := by ring
    · have hp : 0 < a j * a (j + 1) := lt_of_le_of_ne (not_lt.1 hf) (Ne.symm (mul_ne_zero (h j (by omega)) (h (j + 1) hj)))
      have h2 := mul_pos h1 hp
      rw [add_zero]
      calc (0 : ℝ) < _ := h2
        _ = _ := by ring

/-- A sequence of whole numbers from `0` with steps at most `1` takes every value on the way. -/
theorem exists_level {f : ℕ → ℕ} (h0 : f 0 = 0) (h1 : ∀ j, f (j + 1) ≤ f j + 1) : ∀ K i, i ≤ f K → ∃ j ≤ K, f j = i
  | 0, i, h => ⟨0, le_rfl, by omega⟩
  | K + 1, i, h => by
    by_cases hi : i ≤ f K
    · obtain ⟨j, hj, e⟩ := exists_level h0 h1 K i hi
      exact ⟨j, by omega, e⟩
    · exact ⟨K + 1, le_rfl, by have := h1 K; omega⟩

/-! ## 2. At most `k` flips -/

/-- **The one linear relation among `d + 1` vectors in dimension `d`**, through a linear function: the coefficients are the maximal minors with alternating signs. -/
theorem alternating_relation {d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (g : Fin (d + 1) → Fin n) :
    ∑ i : Fin (d + 1), (-1 : ℝ) ^ (i : ℕ) * l (Z (g i)) * (Z.submatrix (g ∘ i.succAbove) id).det = 0 := by
  have hv : ∑ i : Fin (d + 1), ((-1 : ℝ) ^ (i : ℕ) * (Z.submatrix (g ∘ i.succAbove) id).det) • Z (g i) = 0 := by
    funext r
    have h := sum_mul_det_succAbove (Matrix.of fun (a : Fin d) (i : Fin (d + 1)) => Z (g i) a) r
    rw [Finset.sum_apply, Pi.zero_apply, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Z.submatrix (g ∘ i.succAbove) id).det =
        ((Matrix.of fun (a : Fin d) (i : Fin (d + 1)) => Z (g i) a).submatrix id i.succAbove).det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [e, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    ring
  have h2 := congrArg l hv
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- **At most `k` flips.** `l` is a linear function on `ℝ^{k+q+1}` that vanishes on the first `q` of the positive data; on the others it has at most `k` sign flips. -/
theorem flips_le {q K : ℕ} (hn : q + K + 1 = n) {Z : Matrix (Fin n) (Fin (k + q + 1)) ℝ} (hZ : PosData Z) (l : (Fin (k + q + 1) → ℝ) →ₗ[ℝ] ℝ)
    (h0 : ∀ x : Fin n, (x : ℕ) < q → l (Z x) = 0) (a : ℕ → ℝ) (ha : ∀ x : Fin n, q ≤ (x : ℕ) → l (Z x) = a (x - q))
    (hnz : ∀ j ≤ K, a j ≠ 0) : nflips a K ≤ k := by
  by_contra hlt
  have hlt' : k + 1 ≤ nflips a K := by omega
  have hlev : ∀ i, ∃ j, i ≤ k + 1 → j ≤ K ∧ nflips a j = i := fun i => by
    by_cases hi : i ≤ k + 1
    · obtain ⟨j, hj, e⟩ := exists_level (nflips_zero a) (nflips_succ_le a) K i (by omega)
      exact ⟨j, fun _ => ⟨hj, e⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose J hJ using hlev
  have hJm : ∀ i i', i < i' → i' ≤ k + 1 → J i < J i' := fun i i' h h' => by
    by_contra hc
    have h1 := nflips_mono a (not_lt.1 hc)
    rw [(hJ i (by omega)).2, (hJ i' h').2] at h1
    omega
  let gN : ℕ → ℕ := fun i => if i < q then i else q + J (i - q)
  have hgN : ∀ i, i < k + q + 2 → gN i < n := fun i hi => by
    dsimp only [gN]
    split_ifs with h
    · omega
    · have := (hJ (i - q) (by omega)).1
      omega
  let g : Fin (k + q + 1 + 1) → Fin n := fun i => ⟨gN i, hgN i (by have := i.2; omega)⟩
  have hg : StrictMono g := by
    intro x y hxy
    have hy := y.2
    rw [Fin.lt_def] at hxy ⊢
    show gN x < gN y
    dsimp only [gN]
    split_ifs with h1 h2 h2
    · exact hxy
    · omega
    · omega
    · have := hJm ((x : ℕ) - q) ((y : ℕ) - q) (by omega) (by omega)
      omega
  have hrel := alternating_relation Z l g
  have hdet : ∀ i : Fin (k + q + 1 + 1), 0 < (Z.submatrix (g ∘ i.succAbove) id).det := fun i =>
    hZ _ (hg.comp (Fin.strictMono_succAbove i))
  have hlow : ∀ i : Fin (k + q + 1 + 1), (i : ℕ) < q → l (Z (g i)) = 0 := fun i hi => by
    refine h0 _ ?_
    show gN i < q
    dsimp only [gN]
    rw [if_pos hi]
    exact hi
  have hhigh : ∀ i : Fin (k + q + 1 + 1), q ≤ (i : ℕ) →
      0 < (-1 : ℝ) ^ q * a 0 * ((-1 : ℝ) ^ (i : ℕ) * l (Z (g i)) * (Z.submatrix (g ∘ i.succAbove) id).det) := fun i hi => by
    have hi2 := i.2
    have hv : ((g i : Fin n) : ℕ) = q + J ((i : ℕ) - q) := by
      show gN i = _
      dsimp only [gN]
      rw [if_neg (by omega)]
    have hJi := hJ ((i : ℕ) - q) (by omega)
    have hs := nflips_sign a K hnz _ hJi.1
    rw [hJi.2] at hs
    have he : l (Z (g i)) = a (J ((i : ℕ) - q)) := by
      rw [ha (g i) (by omega), hv]
      congr 1
      omega
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hi
    have hpq : (i : ℕ) - q = p := by omega
    rw [he, hp, show q + p - q = p by omega]
    rw [hpq] at hs
    have hone : (-1 : ℝ) ^ q * (-1) ^ q = 1 := by
      rw [← mul_pow]
      norm_num
    have h3 := mul_pos hs (hdet i)
    calc (0 : ℝ) < _ := h3
      _ = ((-1 : ℝ) ^ q * (-1) ^ q) * ((-1 : ℝ) ^ p * (a 0 * a (J p)) * (Z.submatrix (g ∘ i.succAbove) id).det) := by rw [hone, one_mul]
      _ = _ := by rw [pow_add]; ring
  have hsum : 0 < ∑ i : Fin (k + q + 1 + 1),
      (-1 : ℝ) ^ q * a 0 * ((-1 : ℝ) ^ (i : ℕ) * l (Z (g i)) * (Z.submatrix (g ∘ i.succAbove) id).det) := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨q, by omega⟩, Finset.mem_univ _, hhigh _ le_rfl⟩
    rcases lt_or_ge (i : ℕ) q with h | h
    · rw [hlow i h]
      simp
    · exact (hhigh i h).le
  rw [← Finset.mul_sum, hrel, mul_zero] at hsum
  exact lt_irrefl _ hsum

/-! ## 3. At least `k` flips -/

/-- Every ordered maximal minor is positive: the interior of the positive Grassmannian. -/
def PosMinors (C : Matrix (Fin k) (Fin n) ℝ) : Prop := ∀ g : Fin k → Fin n, StrictMono g → 0 < minor C g

/-- The weights `t` put in rows by the blocks of `c`. -/
def blockMat (c : Fin n → Fin k) (t : Fin n → ℝ) : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i j => if c j = i then t j else 0

theorem strictMono_fin_eq_id {f : Fin k → Fin k} (hf : StrictMono f) : f = id :=
  (StrictMono.range_inj hf strictMono_id).1 (by rw [(Finite.surjective_of_injective hf.injective).range_eq, Set.range_id])

theorem minor_blockMat {c : Fin n → Fin k} {t : Fin n → ℝ} {g : Fin k → Fin n} (h : ∀ i, c (g i) = i) : minor (blockMat c t) g = ∏ i, t (g i) := by
  unfold minor
  have e : (blockMat c t).submatrix id g = Matrix.diagonal fun i => t (g i) := by
    ext i j
    simp only [blockMat, submatrix_apply, id_eq, Matrix.of_apply, h, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · rw [if_neg hij, if_neg (Ne.symm hij)]
  rw [e, Matrix.det_diagonal]

/-- **Consecutive blocks with nonnegative weights are totally nonnegative.** -/
theorem block_tnn {c : Fin n → Fin k} (hc : Monotone c) {t : Fin n → ℝ} (ht : ∀ j, 0 ≤ t j) : TNN (blockMat c t) := by
  intro g hg
  by_cases hinj : Function.Injective (c ∘ g)
  · have hid := strictMono_fin_eq_id ((hc.comp hg.monotone).strictMono_of_injective hinj)
    rw [minor_blockMat (c := c) (g := g) fun i => congrFun hid i]
    exact Finset.prod_nonneg fun i _ => ht _
  · have hs : ¬ Function.Surjective (c ∘ g) := fun h => hinj (Finite.injective_iff_surjective.2 h)
    simp only [Function.Surjective, not_forall, not_exists] at hs
    obtain ⟨i, hi⟩ := hs
    unfold minor
    rw [Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_]
    simp only [blockMat, submatrix_apply, id_eq, Matrix.of_apply]
    exact if_neg (hi j)

/-- **A vector orthogonal to the rows of `C` is not constant in sign on `k` consecutive blocks.** -/
theorem no_sign_vector {C : Matrix (Fin k) (Fin n) ℝ} (hC : PosMinors C) {c : Fin n → Fin k} (hc : Monotone c) {t : Fin n → ℝ} (ht : ∀ j, 0 ≤ t j)
    {I : Fin k → Fin n} (hI : StrictMono I) (hcI : ∀ i, c (I i) = i) (htI : ∀ i, 0 < t (I i)) {e : Fin k → ℝ} (he : e ≠ 0)
    (hs : ∀ i, ∑ j, C i j * (e (c j) * t j) = 0) : False := by
  have hfull : FullRank (blockMat c t) := ⟨I, hI, by
    rw [minor_blockMat hcI]
    exact Finset.prod_pos fun i _ => htI i⟩
  have hpos : PosData Cᵀ := fun g hg => by
    have h := hC g hg
    unfold minor at h
    rwa [← Matrix.det_transpose] at h
  have hdet := det_mul_pos (block_tnn hc ht) hfull hpos
  refine he (Matrix.eq_zero_of_vecMul_eq_zero hdet.ne' ?_)
  rw [← Matrix.vecMul_vecMul]
  have h1 : e ᵥ* blockMat c t = fun j => e (c j) * t j := by
    funext j
    simp [Matrix.vecMul, dotProduct, blockMat]
  rw [h1]
  funext i
  rw [Pi.zero_apply, ← hs i]
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **At least `k` flips.** `s` is orthogonal to the rows of `C`, zero at the first `q` places and nonzero after. -/
theorem le_flips {q K : ℕ} (hn : q + K + 1 = n) (hk : k ≤ K) {C : Matrix (Fin k) (Fin n) ℝ} (hC : PosMinors C) (s : Fin n → ℝ)
    (hs : ∀ i, ∑ x, C i x * s x = 0) (h0 : ∀ x : Fin n, (x : ℕ) < q → s x = 0) (a : ℕ → ℝ)
    (ha : ∀ x : Fin n, q ≤ (x : ℕ) → s x = a (x - q)) (hnz : ∀ j ≤ K, a j ≠ 0) : k ≤ nflips a K := by
  by_contra hlt
  have hlt' : nflips a K < k := by omega
  have hsign := nflips_sign a K hnz
  let r := k - 1 - nflips a K
  let lev : ℕ → ℕ := fun j => nflips a j + min r (j - nflips a j)
  have hmono : Monotone lev := fun x y h => by
    have h1 := nflips_mono a h
    have h2 := rest_mono a h
    dsimp only [lev] at h2 ⊢
    omega
  have hlev0 : lev 0 = 0 := by
    dsimp only [lev]
    rw [nflips_zero]
    omega
  have hstep : ∀ j, lev (j + 1) ≤ lev j + 1 := fun j => by
    have h1 := nflips_le_self a j
    dsimp only [lev]
    rw [nflips_succ]
    split_ifs <;> omega
  have hlevK : lev K = k - 1 := by
    dsimp only [lev, r]
    omega
  have hsame : ∀ x y, lev x = lev y → nflips a x = nflips a y := by
    have key : ∀ x y, x ≤ y → lev x = lev y → nflips a x = nflips a y := fun x y h e => by
      have h1 := nflips_mono a h
      have h2 := rest_mono a h
      dsimp only [lev] at h2 e
      omega
    intro x y e
    rcases le_total x y with h | h
    · exact key x y h e
    · exact (key y x h e.symm).symm
  have hex : ∀ i, ∃ j, i < k → j ≤ K ∧ lev j = i := fun i => by
    by_cases hi : i < k
    · obtain ⟨j, hj, e⟩ := exists_level hlev0 hstep K i (by omega)
      exact ⟨j, fun _ => ⟨hj, e⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose J hJ using hex
  have hlt2 : ∀ x : Fin n, lev ((x : ℕ) - q) < k := fun x => by
    have hx := x.2
    have := hmono (show (x : ℕ) - q ≤ K by omega)
    omega
  let c : Fin n → Fin k := fun x => ⟨lev ((x : ℕ) - q), hlt2 x⟩
  have hc : Monotone c := fun x y h => by
    rw [Fin.le_def] at h ⊢
    exact hmono (by omega)
  let t : Fin n → ℝ := fun x => (-1 : ℝ) ^ nflips a ((x : ℕ) - q) * (a 0 * s x)
  have htp : ∀ x : Fin n, q ≤ (x : ℕ) → 0 < t x := fun x hx => by
    have hx2 := x.2
    dsimp only [t]
    rw [ha x hx]
    exact hsign _ (by omega)
  have ht : ∀ x, 0 ≤ t x := fun x => by
    rcases lt_or_ge (x : ℕ) q with h | h
    · dsimp only [t]
      rw [h0 x h]
      simp
    · exact (htp x h).le
  let I : Fin k → Fin n := fun i => ⟨q + J i, by have := (hJ i i.2).1; omega⟩
  have hI : StrictMono I := fun x y h => by
    rw [Fin.lt_def] at h ⊢
    show q + J x < q + J y
    by_contra hcon
    have h1 := hmono (show J y ≤ J x by omega)
    rw [(hJ x x.2).2, (hJ y y.2).2] at h1
    omega
  have hcI : ∀ i, c (I i) = i := fun i => by
    apply Fin.ext
    show lev (q + J i - q) = i
    rw [Nat.add_sub_cancel_left]
    exact (hJ i i.2).2
  refine no_sign_vector hC hc ht hI hcI (fun i => htp _ (Nat.le_add_right q _)) (e := fun i : Fin k => (-1 : ℝ) ^ nflips a (J i)) ?_ fun i => ?_
  · intro h
    have h1 := congrFun h ⟨0, by omega⟩
    exact absurd h1 (pow_ne_zero _ (by norm_num))
  · have hx : ∀ x, C i x * ((-1 : ℝ) ^ nflips a (J (c x)) * t x) = a 0 * (C i x * s x) := fun x => by
      have e1 : nflips a (J (c x)) = nflips a ((x : ℕ) - q) := hsame _ _ (hJ _ (hlt2 x)).2
      have hone : (-1 : ℝ) ^ nflips a ((x : ℕ) - q) * (-1) ^ nflips a ((x : ℕ) - q) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [e1]
      dsimp only [t]
      linear_combination (C i x * a 0 * s x) * hone
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, hs i, mul_zero]

/-- **Exactly `k` flips**, for `C` in the interior and any linear function that vanishes on `C · Z` and on the first `q` of the data. -/
theorem flips_eq_of_pos {q K : ℕ} (hn : q + K + 1 = n) (hk : k ≤ K) {C : Matrix (Fin k) (Fin n) ℝ} (hC : PosMinors C)
    {Z : Matrix (Fin n) (Fin (k + q + 1)) ℝ} (hZ : PosData Z) (l : (Fin (k + q + 1) → ℝ) →ₗ[ℝ] ℝ) (h0 : ∀ x : Fin n, (x : ℕ) < q → l (Z x) = 0)
    (hY : ∀ i, l ((C * Z) i) = 0) (a : ℕ → ℝ) (ha : ∀ x : Fin n, q ≤ (x : ℕ) → l (Z x) = a (x - q)) (hnz : ∀ j ≤ K, a j ≠ 0) :
    nflips a K = k := by
  refine le_antisymm (flips_le hn hZ l h0 a ha hnz) (le_flips hn hk hC (fun x => l (Z x)) (fun i => ?_) h0 a ha hnz)
  have e : (C * Z) i = ∑ x, C i x • Z x := by
    funext r
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [← hY i, e, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]

/-! ## 4. The interior is dense -/

theorem strictMono_update {g : Fin k → Fin n} (hg : StrictMono g) (i : Fin k) {b : Fin n} (hb : (b : ℕ) + 1 = g i ∨ (g i : ℕ) + 1 = b)
    (hne : ∀ x, g x ≠ b) : StrictMono (Function.update g i b) := by
  intro x y hxy
  have hne' : ∀ x, (g x : ℕ) ≠ b := fun x h => hne x (Fin.ext h)
  by_cases hx : x = i
  · subst hx
    rw [Function.update_self, Function.update_of_ne hxy.ne']
    have h1 := hg hxy
    have h2 := hne' y
    rw [Fin.lt_def] at h1 ⊢
    omega
  · by_cases hy : y = i
    · subst hy
      rw [Function.update_self, Function.update_of_ne hx]
      have h1 := hg hxy
      have h2 := hne' x
      rw [Fin.lt_def] at h1 ⊢
      omega
    · rw [Function.update_of_ne hx, Function.update_of_ne hy]
      exact hg hxy

theorem le_of_strictMono {g : Fin k → Fin n} (hg : StrictMono g) : ∀ m (h : m < k), m ≤ g ⟨m, h⟩
  | 0, _ => Nat.zero_le _
  | m + 1, h => by
    have h1 := le_of_strictMono hg m (by omega)
    have h2 := hg (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, h⟩ by rw [Fin.lt_def]; exact Nat.lt_succ_self m)
    rw [Fin.lt_def] at h2
    omega

/-- A property of increasing choices of columns that passes to a neighbour, one column moved by one place, is the same for all. -/
theorem all_of_step {P : (Fin k → Fin n) → Prop}
    (hstep : ∀ (g : Fin k → Fin n) (i : Fin k) (b : Fin n), StrictMono g → ((b : ℕ) + 1 = g i ∨ (g i : ℕ) + 1 = b) → (∀ x, g x ≠ b) →
      P g → P (Function.update g i b)) {g₀ : Fin k → Fin n} (h₀ : StrictMono g₀) (hP : P g₀) : ∀ g, StrictMono g → P g := by
  let m₀ : Fin k → Fin n := fun i => ⟨i, lt_of_le_of_lt (le_of_strictMono h₀ i i.2) (g₀ i).2⟩
  have key : ∀ N (g : Fin k → Fin n), StrictMono g → ∑ i, (g i : ℕ) = N → (P g ↔ P m₀) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro g hg hN
      by_cases hmin : ∀ i, (g i : ℕ) = i
      · rw [show g = m₀ from funext fun i => Fin.ext (hmin i)]
      · have hex : ∃ m, ∃ h : m < k, (g ⟨m, h⟩ : ℕ) ≠ m := by
          simp only [not_forall] at hmin
          obtain ⟨i, hi⟩ := hmin
          exact ⟨i, i.2, hi⟩
        classical
        obtain ⟨hmk, hm⟩ := Nat.find_spec hex
        have hlow : ∀ x : Fin k, (x : ℕ) < Nat.find hex → (g x : ℕ) = x := fun x hx => by
          by_contra h
          exact Nat.find_min hex hx ⟨x.2, h⟩
        set i : Fin k := ⟨Nat.find hex, hmk⟩ with hi
        have hgi : (i : ℕ) < g i := lt_of_le_of_ne (le_of_strictMono hg i i.2) (Ne.symm hm)
        have hgn := (g i).2
        let b : Fin n := ⟨(g i : ℕ) - 1, by omega⟩
        have hb : (b : ℕ) + 1 = g i := by
          show (g i : ℕ) - 1 + 1 = g i
          omega
        have hne : ∀ x, g x ≠ b := fun x h => by
          have h' : (g x : ℕ) = b := congrArg Fin.val h
          rcases lt_trichotomy x i with hx | hx | hx
          · have := hlow x hx
            rw [Fin.lt_def] at hx
            omega
          · rw [hx] at h'
            omega
          · have := hg hx
            rw [Fin.lt_def] at this
            omega
        have hu := strictMono_update hg i (Or.inl hb) hne
        have hsum : ∑ x, (Function.update g i b x : ℕ) < N := by
          rw [← hN]
          refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
          · by_cases hx : x = i
            · rw [hx, Function.update_self]
              omega
            · rw [Function.update_of_ne hx]
          · rw [Function.update_self]
            omega
        rw [← ih _ hsum _ hu rfl]
        refine ⟨hstep g i b hg (Or.inl hb) hne, fun h => ?_⟩
        have hback := hstep (Function.update g i b) i (g i) hu (Or.inr (by rw [Function.update_self]; exact hb)) (fun x hx => ?_) h
        · rwa [Function.update_idem, Function.update_eq_self] at hback
        · by_cases hxi : x = i
          · rw [hxi, Function.update_self] at hx
            exact hne i hx.symm
          · rw [Function.update_of_ne hxi] at hx
            exact hxi (hg.injective hx)
  intro g hg
  exact (key _ g hg rfl).2 ((key _ g₀ h₀ rfl).1 hP)

/-- Add `t` times the column `b` to the column `b'`. -/
def mv (C : Matrix (Fin k) (Fin n) ℝ) (b b' : Fin n) (t : ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i j => if j = b' then C i j + t * C i b else C i j

theorem minor_mv_of_notMem (C : Matrix (Fin k) (Fin n) ℝ) (b b' : Fin n) (t : ℝ) {h : Fin k → Fin n} (hh : ∀ x, h x ≠ b') :
    minor (mv C b b' t) h = minor C h := by
  unfold minor
  congr 1
  ext i j
  simp [mv, hh j]

theorem minor_mv_of_mem (C : Matrix (Fin k) (Fin n) ℝ) (b b' : Fin n) (t : ℝ) {h : Fin k → Fin n} (hh : Function.Injective h) {r : Fin k} (hr : h r = b') :
    minor (mv C b b' t) h = minor C h + t * minor C (Function.update h r b) := by
  unfold minor
  have e1 : (mv C b b' t).submatrix id h = (C.submatrix id h).updateCol r ((fun i => C i b') + t • fun i => C i b) := by
    ext i j
    by_cases hj : j = r
    · subst hj
      simp [mv, hr]
    · have : h j ≠ b' := fun h' => hj (hh (h'.trans hr.symm))
      simp [mv, this, hj]
  have e2 : (C.submatrix id h).updateCol r (fun i => C i b') = C.submatrix id h := by
    ext i j
    by_cases hj : j = r
    · subst hj
      simp [hr]
    · simp [hj]
  have e3 : (C.submatrix id h).updateCol r (fun i => C i b) = C.submatrix id (Function.update h r b) := by
    ext i j
    by_cases hj : j = r
    · subst hj
      simp
    · simp [hj]
  rw [e1, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, e2, e3]

/-- **The move lowers no ordered minor** when the two columns are neighbours. -/
theorem minor_le_mv {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) {b b' : Fin n} (hb : (b : ℕ) + 1 = b' ∨ (b' : ℕ) + 1 = b) {t : ℝ} (ht : 0 ≤ t)
    {h : Fin k → Fin n} (hh : StrictMono h) : minor C h ≤ minor (mv C b b' t) h := by
  by_cases hmem : ∃ r, h r = b'
  · obtain ⟨r, hr⟩ := hmem
    rw [minor_mv_of_mem C b b' t hh.injective hr]
    refine le_add_of_nonneg_right (mul_nonneg ht ?_)
    by_cases hbm : ∃ r', h r' = b
    · obtain ⟨r', hr'⟩ := hbm
      have hne : r' ≠ r := fun e => by
        rw [e, hr] at hr'
        rw [hr'] at hb
        omega
      refine le_of_eq (Eq.symm ?_)
      unfold minor
      refine Matrix.det_zero_of_column_eq hne fun i => ?_
      simp [Function.update_of_ne hne, hr']
    · exact hC _ (strictMono_update hh r (by rw [hr]; exact hb) fun x hx => hbm ⟨x, hx⟩)
  · rw [minor_mv_of_notMem C b b' t fun x hx => hmem ⟨x, hx⟩]

/-- **The interior is dense**: a totally nonnegative matrix of rank `k` is a limit of matrices with every ordered maximal minor positive. -/
theorem mem_closure_posMinors : ∀ (N : ℕ) (C : Matrix (Fin k) (Fin n) ℝ), TNN C → FullRank C →
    Nat.card {g : Fin k → Fin n // StrictMono g ∧ ¬ 0 < minor C g} = N → C ∈ closure {D : Matrix (Fin k) (Fin n) ℝ | PosMinors D} := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro C hC hr hN
    by_cases hpos : PosMinors C
    · exact subset_closure hpos
    · have hadj : ∃ (g : Fin k → Fin n) (i : Fin k) (b : Fin n), StrictMono g ∧ ((b : ℕ) + 1 = g i ∨ (g i : ℕ) + 1 = b) ∧ (∀ x, g x ≠ b) ∧
          0 < minor C g ∧ ¬ 0 < minor C (Function.update g i b) := by
        by_contra hcon
        obtain ⟨g₀, h₀, hP⟩ := hr
        refine hpos (all_of_step (P := fun g => 0 < minor C g) (fun g i b hg hb hne hPg => ?_) h₀ hP)
        by_contra hc
        exact hcon ⟨g, i, b, hg, hb, hne, hPg, hc⟩
      obtain ⟨g, i, b, hg, hb, hne, hPg, hbad⟩ := hadj
      have hu := strictMono_update hg i hb hne
      have hb' : ((g i : Fin n) : ℕ) + 1 = b ∨ (b : ℕ) + 1 = g i := hb.symm
      have hmem : ∀ t : ℝ, 0 < t → mv C (g i) b t ∈ closure {D : Matrix (Fin k) (Fin n) ℝ | PosMinors D} := fun t ht => by
        have hle := fun {h : Fin k → Fin n} (hh : StrictMono h) => minor_le_mv hC hb' ht.le hh
        have hnew : 0 < minor (mv C (g i) b t) (Function.update g i b) := by
          rw [minor_mv_of_mem C (g i) b t hu.injective (r := i) (Function.update_self i b g), Function.update_idem, Function.update_eq_self]
          exact add_pos_of_nonneg_of_pos (hC _ hu) (mul_pos ht hPg)
        refine ih _ ?_ (mv C (g i) b t) (fun h hh => (hC h hh).trans (hle hh)) ⟨g, hg, hPg.trans_le (hle hg)⟩ rfl
        rw [← hN]
        have hsub : {h : Fin k → Fin n | StrictMono h ∧ ¬ 0 < minor (mv C (g i) b t) h} ⊂ {h | StrictMono h ∧ ¬ 0 < minor C h} := by
          refine ⟨fun h hh => ⟨hh.1, fun hp => hh.2 (hp.trans_le (hle hh.1))⟩, fun hcon => ?_⟩
          exact (hcon (show Function.update g i b ∈ _ from ⟨hu, hbad⟩)).2 hnew
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      have hcont : Continuous fun t : ℝ => mv C (g i) b t := by
        refine continuous_matrix fun x y => ?_
        simp only [mv, Matrix.of_apply]
        split_ifs
        · fun_prop
        · fun_prop
      have hzero : mv C (g i) b 0 = C := by
        ext x y
        simp [mv]
      have htend : Tendsto (fun t : ℝ => mv C (g i) b t) (𝓝[>] 0) (𝓝 C) := by
        have h1 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [hzero] at h1
      rw [← closure_closure]
      exact mem_closure_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => hmem t ht)

/-- **From the interior to every totally nonnegative `C`**, wherever the sequence has no zero. -/
theorem flips_of_closure {K : ℕ} {A : Matrix (Fin k) (Fin n) ℝ → ℕ → ℝ} (hA : ∀ j, Continuous fun C => A C j)
    (hpos : ∀ C, PosMinors C → (∀ j ≤ K, A C j ≠ 0) → nflips (A C) K = k) {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ K, A C j ≠ 0) : nflips (A C) K = k := by
  let U : Set (Matrix (Fin k) (Fin n) ℝ) := ⋂ j ∈ Finset.range (K + 1), {D | 0 < A C j * A D j}
  have hU : IsOpen U := isOpen_biInter_finset fun j _ => isOpen_lt continuous_const (continuous_const.mul (hA j))
  have hCU : C ∈ U := Set.mem_iInter₂.2 fun j hj => mul_self_pos.2 (hnz j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  obtain ⟨D, hDU, hD⟩ := mem_closure_iff.1 (mem_closure_posMinors _ C hC hr rfl) U hU hCU
  have hs : ∀ j ≤ K, 0 < A C j * A D j := fun j hj => Set.mem_iInter₂.1 hDU j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  rw [← hpos D hD fun j hj h => by
    have := hs j hj
    rw [h, mul_zero] at this
    exact lt_irrefl _ this]
  unfold nflips
  refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have hp : 0 < (A C i * A C (i + 1)) * (A D i * A D (i + 1)) := by
    have := mul_pos (hs i (by omega)) (hs (i + 1) (by omega))
    calc (0 : ℝ) < _ := this
      _ = _ := by ring
  constructor
  · intro h
    by_contra hc
    exact absurd hp (not_lt.2 (mul_nonpos_iff.2 (Or.inr ⟨h.le, not_lt.1 hc⟩)))
  · intro h
    by_contra hc
    exact absurd hp (not_lt.2 (mul_nonpos_iff.2 (Or.inl ⟨not_lt.1 hc, h.le⟩)))

/-! ## 5. The brackets as linear functions -/

theorem addRow_eq_update {d : ℕ} {q : Type*} (W : Matrix (Fin d) q ℝ) (v : q → ℝ) : addRow W v = (addRow W 0).updateRow (Fin.last d) v := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [addRow_last, Matrix.updateRow_self]
  · rw [addRow_castSucc, Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne, addRow_castSucc]

/-- The determinant with the last row free, as a linear function of it. -/
def lastLin {d : ℕ} (W : Matrix (Fin d) (Fin (d + 1)) ℝ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (addRow W v).det
  map_add' u v := by rw [addRow_eq_update, Matrix.det_updateRow_add, ← addRow_eq_update, ← addRow_eq_update]
  map_smul' c v := by rw [addRow_eq_update, Matrix.det_updateRow_smul, ← addRow_eq_update, RingHom.id_apply, smul_eq_mul]

theorem lastLin_row {d : ℕ} (W : Matrix (Fin d) (Fin (d + 1)) ℝ) (i : Fin d) : lastLin W (W i) = 0 := by
  show (addRow W (W i)).det = 0
  refine Matrix.det_zero_of_row_eq (Fin.castSucc_lt_last i).ne ?_
  funext j
  rw [addRow_castSucc, addRow_last]

theorem continuous_addRow {X : Type*} [TopologicalSpace X] {d e : ℕ} {f : X → Matrix (Fin d) (Fin e) ℝ} (hf : Continuous f) (v : Fin e → ℝ) :
    Continuous fun x => addRow (f x) v := by
  refine continuous_matrix fun i j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [addRow_last]
    exact continuous_const
  · simp only [addRow_castSucc]
    exact hf.matrix_elem i j

/-- The `j`-th external vector, for `j` any whole number: `0` past the last. -/
def rowN {d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) : Fin d → ℝ := if h : j < n then Z ⟨j, h⟩ else 0

theorem rowN_val {d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (x : Fin n) {j : ℕ} (h : j = x) : rowN Z j = Z x := by
  subst h
  exact dif_pos x.2

/-! ## 6. The amplituhedron, `m = 2` and `m = 4` -/

/-- **`m = 2`**: the sequence `⟨Y 0 1⟩, ⟨Y 0 2⟩, …, ⟨Y 0 n−1⟩` changes sign exactly `k` times on the amplituhedron, wherever none of its terms is zero (arXiv:1704.05069, (5.6)). -/
theorem flips_two {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z) {C : Matrix (Fin k) (Fin (K + 2)) ℝ} (hC : TNN C)
    (hr : FullRank C) (hnz : ∀ j ≤ K, bracketTwo (C * Z) (Z 0) (rowN Z (j + 1)) ≠ 0) :
    nflips (fun j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) K = k := by
  refine flips_of_closure (A := fun C j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) (fun j => ?_) (fun D hD hD0 => ?_) hC hr hnz
  · exact (continuous_addRow (continuous_addRow (continuous_id.matrix_mul continuous_const) _) _).matrix_det
  · refine flips_eq_of_pos (q := 1) (by omega) hk hD hZ (lastLin (addRow (D * Z) (Z 0))) (fun x hx => ?_) (fun i => ?_) _ (fun x hx => ?_) hD0
    · have h1 := lastLin_row (addRow (D * Z) (Z 0)) (Fin.last k)
      rw [show addRow (D * Z) (Z 0) (Fin.last k) = Z 0 from funext fun j => addRow_last _ _ j] at h1
      rwa [show x = 0 from Fin.ext (by simpa using hx)]
    · have h1 := lastLin_row (addRow (D * Z) (Z 0)) i.castSucc
      rwa [show addRow (D * Z) (Z 0) i.castSucc = (D * Z) i from funext fun j => addRow_castSucc _ _ i j] at h1
    · show _ = bracketTwo (D * Z) (Z 0) (rowN Z ((x : ℕ) - 1 + 1))
      rw [rowN_val Z x (by omega)]
      rfl

/-- **`m = 4`, the physical case**: the sequence `⟨Y 0 1 2 3⟩, …, ⟨Y 0 1 2 n−1⟩` changes sign exactly `k` times on the amplituhedron, wherever none of its terms is zero
(arXiv:1704.05069, (5.13)). -/
theorem flips_four {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z) {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C)
    (hr : FullRank C) (hnz : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0) :
    nflips (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) K = k := by
  refine flips_of_closure (A := fun C j => bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) (fun j => ?_) (fun D hD hD0 => ?_) hC hr hnz
  · exact (continuous_addRow (continuous_addRow (continuous_addRow (continuous_addRow (continuous_id.matrix_mul continuous_const) _) _) _) _).matrix_det
  · set W := addRow (addRow (addRow (D * Z) (rowN Z 0)) (rowN Z 1)) (rowN Z 2) with hW
    have r2 : lastLin W (rowN Z 2) = 0 := by
      have h1 := lastLin_row W (Fin.last (k + 2))
      rwa [show W (Fin.last (k + 2)) = rowN Z 2 from funext fun j => addRow_last _ _ j] at h1
    have r1 : lastLin W (rowN Z 1) = 0 := by
      have h1 := lastLin_row W (Fin.last (k + 1)).castSucc
      rwa [show W (Fin.last (k + 1)).castSucc = rowN Z 1 from funext fun j => (addRow_castSucc _ _ _ j).trans (addRow_last _ _ j)] at h1
    have r0 : lastLin W (rowN Z 0) = 0 := by
      have h1 := lastLin_row W (Fin.last k).castSucc.castSucc
      rwa [show W (Fin.last k).castSucc.castSucc = rowN Z 0 from
        funext fun j => (addRow_castSucc _ _ _ j).trans ((addRow_castSucc _ _ _ j).trans (addRow_last _ _ j))] at h1
    refine flips_eq_of_pos (q := 3) (by omega) hk hD hZ (lastLin W) (fun x hx => ?_) (fun i => ?_) _ (fun x hx => ?_) hD0
    · obtain h | h | h : (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (x : ℕ) = 2 := by omega
      · rwa [← rowN_val Z x h.symm]
      · rwa [← rowN_val Z x h.symm]
      · rwa [← rowN_val Z x h.symm]
    · have h1 := lastLin_row W i.castSucc.castSucc.castSucc
      rwa [show W i.castSucc.castSucc.castSucc = (D * Z) i from
        funext fun j => (addRow_castSucc _ _ _ j).trans ((addRow_castSucc _ _ _ j).trans (addRow_castSucc _ _ i j))] at h1
    · show _ = bracketFour (D * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z ((x : ℕ) - 3 + 3))
      rw [rowN_val Z x (show (x : ℕ) - 3 + 3 = x by omega)]
      rfl

/-- One row `Y` and two vectors: the bracket is a `3 × 3` determinant. -/
theorem bracketTwo_one (Y : Matrix (Fin 1) (Fin (1 + 2)) ℝ) (u v : Fin 3 → ℝ) : bracketTwo Y u v = (Matrix.of ![Y 0, u, v]).det := by
  unfold bracketTwo
  congr 1
  ext i j
  fin_cases i
  · exact (addRow_castSucc _ v 0 j).trans (addRow_castSucc Y u 0 j)
  · exact (addRow_castSucc _ v 1 j).trans (addRow_last Y u j)
  · exact addRow_last _ v j

/-- The three corners of a triangle. -/
def exZ : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ := 1

/-- The middle of the triangle. -/
def exC : Matrix (Fin 1) (Fin (1 + 2)) ℝ := Matrix.of fun _ _ => 1

/-- **Not vacuous**: the triangle and the point `Y = Z₀ + Z₁ + Z₂` inside it meet every hypothesis, on the walls and on the sequence, at `k = 1`, `n = 3`. -/
theorem hypotheses_met : ∃ (Z : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) (C : Matrix (Fin 1) (Fin (1 + 2)) ℝ), PosData Z ∧ TNN C ∧ FullRank C ∧
    (∀ j ≤ 1, bracketTwo (C * Z) (rowN Z j) (rowN Z (j + 1)) ≠ 0) ∧ ∀ j ≤ 1, bracketTwo (C * Z) (rowN Z 0) (rowN Z (j + 1)) ≠ 0 := by
  have r0 : rowN exZ 0 = (![1, 0, 0] : Fin 3 → ℝ) := (rowN_val exZ 0 rfl).trans (by
    funext j
    fin_cases j <;> simp [exZ, Matrix.one_apply])
  have r1 : rowN exZ 1 = (![0, 1, 0] : Fin 3 → ℝ) := (rowN_val exZ 1 rfl).trans (by
    funext j
    fin_cases j <;> simp [exZ, Matrix.one_apply])
  have r2 : rowN exZ 2 = (![0, 0, 1] : Fin 3 → ℝ) := (rowN_val exZ 2 rfl).trans (by
    funext j
    fin_cases j <;> simp [exZ, Matrix.one_apply])
  have rC : exC 0 = (![1, 1, 1] : Fin 3 → ℝ) := by
    funext j
    fin_cases j <;> rfl
  have h01 : bracketTwo (exC * exZ) (rowN exZ 0) (rowN exZ 1) = 1 := by
    rw [bracketTwo_one, show exC * exZ = exC from Matrix.mul_one _, rC, r0, r1, Matrix.det_fin_three]
    simp
  have h12 : bracketTwo (exC * exZ) (rowN exZ 1) (rowN exZ 2) = 1 := by
    rw [bracketTwo_one, show exC * exZ = exC from Matrix.mul_one _, rC, r1, r2, Matrix.det_fin_three]
    simp
  have h02 : bracketTwo (exC * exZ) (rowN exZ 0) (rowN exZ 2) = -1 := by
    rw [bracketTwo_one, show exC * exZ = exC from Matrix.mul_one _, rC, r0, r2, Matrix.det_fin_three]
    simp
  have hm : ∀ g : Fin 1 → Fin (1 + 2), minor exC g = 1 := fun g => by
    unfold minor
    rw [Matrix.det_fin_one]
    rfl
  refine ⟨exZ, exC, fun g hg => ?_, fun g _ => ?_, ⟨fun _ => 0, Subsingleton.strictMono _, ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
  · rw [strictMono_fin_eq_id hg]
    simp [exZ]
  · rw [hm]
    exact zero_le_one
  · rw [hm]
    exact one_pos
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [h01]
      exact one_ne_zero
    · rw [h12]
      exact one_ne_zero
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [h01]
      exact one_ne_zero
    · rw [h02]
      norm_num

/-- **Every point of the `m = 2` amplituhedron** is spanned by the rows of a `Y` whose sequence `⟨Y 0 j⟩` has exactly `k` sign flips, unless one of its terms is zero. -/
theorem amplituhedron_flips_two {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z)
    {L : Submodule ℝ (Fin (k + 2) → ℝ)} (hL : L ∈ amplituhedron k 2 Z) :
    ∃ Y : Matrix (Fin k) (Fin (k + 2)) ℝ, L = Submodule.span ℝ (Set.range fun i => Y i) ∧
      ((∀ j ≤ K, bracketTwo Y (Z 0) (rowN Z (j + 1)) ≠ 0) → nflips (fun j => bracketTwo Y (Z 0) (rowN Z (j + 1))) K = k) := by
  obtain ⟨C, hC, hr, rfl⟩ := hL
  exact ⟨C * Z, rfl, flips_two hk hZ hC hr⟩

/-- **Every point of the `m = 4` amplituhedron**, the same with `⟨Y 0 1 2 j⟩`. -/
theorem amplituhedron_flips_four {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {L : Submodule ℝ (Fin (k + 4) → ℝ)} (hL : L ∈ amplituhedron k 4 Z) :
    ∃ Y : Matrix (Fin k) (Fin (k + 4)) ℝ, L = Submodule.span ℝ (Set.range fun i => Y i) ∧
      ((∀ j ≤ K, bracketFour Y (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0) →
        nflips (fun j => bracketFour Y (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) K = k) := by
  obtain ⟨C, hC, hr, rfl⟩ := hL
  exact ⟨C * Z, rfl, flips_four hk hZ hC hr⟩

/-! ## 7. The projection through `Y` to the plane -/

section Plane

variable (Y : Matrix (Fin k) (Fin (k + 2)) ℝ)

theorem bracketTwo_eq_lastLin (u v : Fin (k + 2) → ℝ) : bracketTwo Y u v = lastLin (addRow Y u) v := rfl

theorem addRow_addRow_eq_update (u v : Fin (k + 2) → ℝ) :
    addRow (addRow Y u) v = (addRow (addRow Y 0) v).updateRow (Fin.last k).castSucc u := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [addRow_last, Matrix.updateRow_ne (Fin.castSucc_lt_last _).ne', addRow_last]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [addRow_castSucc, addRow_last, Matrix.updateRow_self]
    · rw [addRow_castSucc, addRow_castSucc, Matrix.updateRow_ne (fun h => (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h)), addRow_castSucc,
        addRow_castSucc]

/-- `⟨Y u v⟩` as a linear function of `u`. -/
def firstLin (v : Fin (k + 2) → ℝ) : (Fin (k + 2) → ℝ) →ₗ[ℝ] ℝ where
  toFun u := bracketTwo Y u v
  map_add' u u' := by
    unfold bracketTwo
    rw [addRow_addRow_eq_update, Matrix.det_updateRow_add, ← addRow_addRow_eq_update, ← addRow_addRow_eq_update]
  map_smul' c u := by
    unfold bracketTwo
    rw [addRow_addRow_eq_update, Matrix.det_updateRow_smul, ← addRow_addRow_eq_update, RingHom.id_apply, smul_eq_mul]

theorem bracketTwo_self (u : Fin (k + 2) → ℝ) : bracketTwo Y u u = 0 := by
  have h := lastLin_row (addRow Y u) (Fin.last k)
  rwa [show addRow Y u (Fin.last k) = u from funext fun j => addRow_last _ _ j] at h

theorem bracketTwo_swap (u v : Fin (k + 2) → ℝ) : bracketTwo Y u v = -bracketTwo Y v u := by
  have h := bracketTwo_self Y (u + v)
  have h1 : bracketTwo Y (u + v) (u + v) = bracketTwo Y u (u + v) + bracketTwo Y v (u + v) := (firstLin Y (u + v)).map_add u v
  have h2 : bracketTwo Y u (u + v) = bracketTwo Y u u + bracketTwo Y u v := (lastLin (addRow Y u)).map_add u v
  have h3 : bracketTwo Y v (u + v) = bracketTwo Y v u + bracketTwo Y v v := (lastLin (addRow Y v)).map_add u v
  rw [h1, h2, h3, bracketTwo_self, bracketTwo_self] at h
  linarith

theorem bracketTwo_row (i : Fin k) (v : Fin (k + 2) → ℝ) : bracketTwo Y (Y i) v = 0 := by
  rw [bracketTwo_swap]
  have h := lastLin_row (addRow Y v) i.castSucc
  rw [show addRow Y v i.castSucc = Y i from funext fun j => addRow_castSucc _ _ i j] at h
  rw [bracketTwo_eq_lastLin, h, neg_zero]

/-- A linear function that vanishes on the rows of an invertible matrix is zero. -/
theorem linear_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (h : ∀ i, l (M i) = 0) : l = 0 := by
  have e : ∀ v : Fin d → ℝ, l v = ∑ j, v j * l (Pi.single j 1) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (v j) : Fin d → ℝ) = v j • Pi.single j 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have hz : (fun j => l (Pi.single j 1)) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun i => by
    rw [Pi.zero_apply, ← h i, e (M i)]
    rfl)
  ext v
  simpa using congrFun hz v

/-- **The three-term relation of the brackets through `Y`.** -/
theorem bracketTwo_plucker {e f : Fin (k + 2) → ℝ} (hef : bracketTwo Y e f ≠ 0) (u v : Fin (k + 2) → ℝ) :
    bracketTwo Y e f * bracketTwo Y u v = bracketTwo Y u f * bracketTwo Y e v - bracketTwo Y e u * bracketTwo Y v f := by
  let l : (Fin (k + 2) → ℝ) →ₗ[ℝ] ℝ :=
    bracketTwo Y e f • firstLin Y v - bracketTwo Y e v • firstLin Y f + bracketTwo Y v f • lastLin (addRow Y e)
  have hl : ∀ w, l w = bracketTwo Y e f * bracketTwo Y w v - bracketTwo Y e v * bracketTwo Y w f + bracketTwo Y v f * bracketTwo Y e w := fun _ => rfl
  have hzero : l = 0 := by
    refine linear_eq_zero (M := addRow (addRow Y e) f) hef l fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [show addRow (addRow Y e) f (Fin.last (k + 1)) = f from funext fun j => addRow_last _ _ j, hl, bracketTwo_self, bracketTwo_swap Y f v]
      ring
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [show addRow (addRow Y e) f (Fin.last k).castSucc = e from funext fun j => (addRow_castSucc _ _ _ j).trans (addRow_last _ _ j), hl, bracketTwo_self]
        ring
      · rw [show addRow (addRow Y e) f i.castSucc.castSucc = Y i from funext fun j => (addRow_castSucc _ _ _ j).trans (addRow_castSucc _ _ _ j), hl,
          bracketTwo_row, bracketTwo_row, bracketTwo_swap Y e (Y i), bracketTwo_row]
        ring
  have h := hl u
  rw [hzero, LinearMap.zero_apply] at h
  linarith

/-- **The projection through `Y` to the plane**, in the basis of the images of `e` and `f`. -/
def plane (e f u : Fin (k + 2) → ℝ) : ℝ × ℝ := (bracketTwo Y u f / bracketTwo Y e f, bracketTwo Y e u)

/-- **The projection takes the bracket through `Y` to the bracket of the plane.** -/
theorem plane_bracket {e f : Fin (k + 2) → ℝ} (hef : bracketTwo Y e f ≠ 0) (u v : Fin (k + 2) → ℝ) :
    (plane Y e f u).1 * (plane Y e f v).2 - (plane Y e f u).2 * (plane Y e f v).1 = bracketTwo Y u v := by
  have h := bracketTwo_plucker Y hef u v
  simp only [plane]
  field_simp
  linarith

end Plane

end RH.ArkaniHamedJoin

#print axioms RH.ArkaniHamedJoin.flips_le
#print axioms RH.ArkaniHamedJoin.le_flips
#print axioms RH.ArkaniHamedJoin.mem_closure_posMinors
#print axioms RH.ArkaniHamedJoin.flips_two
#print axioms RH.ArkaniHamedJoin.flips_four
#print axioms RH.ArkaniHamedJoin.amplituhedron_flips_two
#print axioms RH.ArkaniHamedJoin.amplituhedron_flips_four
#print axioms RH.ArkaniHamedJoin.plane_bracket
#print axioms RH.ArkaniHamedJoin.hypotheses_met
