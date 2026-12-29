import Vendor.Whole.Dec28.ArkaniHamed.BlockFlips

/-!
# The binary word of a block of zeros at `m = 4`: its `k` flips are the `k` free roots of the bracket

Tom, 2026-12-28: "Do it for m = 4", "Prove that the four-dimensional flips also mark roots between zeros". `BlockFlips.lean` reads the word of `m = 2`; this is the physical case. Section 5 of
arXiv:1704.05069 projects through three external points, `⟨Y 1 2 3 i⟩` ((5.13)), and `FlipCount.flips_four` proves that this sequence has exactly `k` flips on the tree's amplituhedron.

On the moment curve through ordinates of zeros `t_0 < t_1 < …`, with the window's weights `w`, `Y_(aI) = ∑ w_j t_j^(a + I)` (`BlockAmplituhedron`).

* `fourPoly`, `eval_fourPoly`: `x ↦ ⟨Y Z(a) Z(b) Z(c) Z(x)⟩` is a polynomial of degree at most `k + 3` (`natDegree_fourPoly`). It vanishes at `a`, `b`, `c` (`fourPoly_a`, `fourPoly_b`, `fourPoly_c`), and it
  is orthogonal to the powers below `k` for the weights on the zeros (`fourPoly_orth`), because the bracket of `Y` with one of its own rows is zero.
* **`radau4_roots`**: at `a, b, c = t_0, t_1, t_2` its roots are those three and `k` more (`radau4`). The `k` free roots are real and different, lie strictly between `t_3` and the last zero, and there is a zero of the
  piece strictly between any two of them. The polynomial is `(x − t_0)(x − t_1)(x − t_2) Q(x)` and `Q` is orthogonal on the zeros after the third for the weights `w_j (t_j − t_0)(t_j − t_1)(t_j − t_2) > 0`, so
  `RadauNodes` applies to `Q`.
* **`word_reads4`**: when no zero after the third is a root, the word of `⟨Y Z_0 Z_1 Z_2 Z_(j+3)⟩` has `k` ones, and the letter `j` is a one exactly when a free root lies between the zeros `j + 3` and `j + 4`;
  then only one does.
* `word_met4`: at five zeros and `k = 1` the hypotheses always hold, since the one free root lies strictly between the last two zeros.
* **`block_roots4`**, **`block_word4`**: the same for zeros of the Artin `L`-functions of a Galois field, weighed by a window that sees each of them.

**Triviality check.** The count is `flips_four` at the block's `Y`; what is new is that each flip has a root behind it, and that no gap without a flip has one. That uses the count: `k` flips give `k` roots by
continuity, and `Q` has only `k`. The zeros enter as real numbers with positive weights, which is the critical line (`BlockAmplituhedron`), so nothing is said about where zeros are.

**Not here.** Whether a zero after the third is ever a root, past five zeros. The same point from the `k + 3` roots, which is not of the kind of `same_point`: computed in exact arithmetic on 43,760 random
cases, the weights at the free roots, at `t_0` and at `t_2` were always positive and the one at `t_1` was negative 11,712 times. A chain of lenses for `m = 4`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ArkaniHamedJoin

open Matrix RH.PositiveGeometry RH.GrassmannJoin RH.SyntheticRR RH.SyntheticRR.BlockAmplituhedron Polynomial
open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.Formula RH.FieldWeilLevels.LChi
open RH.FieldWeilLevels.ExplicitFormulaWindows
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

attribute [-instance] Classical.decEq Classical.propDecidable

variable {k K n : ℕ}

/-! ## 1. The bracket with three points fixed, as a polynomial -/

/-- The rows `Y`, `Z(a)`, `Z(b)`, `Z(c)`: one row short of a square matrix. -/
def three (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c : ℝ) := addRow (addRow (addRow Y (pt (k + 4) a)) (pt (k + 4) b)) (pt (k + 4) c)

/-- `x ↦ ⟨Y Z(a) Z(b) Z(c) Z(x)⟩` on the moment curve, as a polynomial. -/
def fourPoly (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c : ℝ) : ℝ[X] :=
  ∑ I : Fin (k + 4), C (lastLin (three Y a b c) (Pi.single I 1)) * X ^ (I : ℕ)

theorem eval_fourPoly (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c x : ℝ) :
    (fourPoly Y a b c).eval x = bracketFour Y (pt (k + 4) a) (pt (k + 4) b) (pt (k + 4) c) (pt (k + 4) x) := by
  show _ = lastLin (three Y a b c) (pt (k + 4) x)
  rw [fourPoly, eval_finsetSum, LinearMap.pi_apply_eq_sum_univ (lastLin (three Y a b c)) (pt (k + 4) x)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, mul_comm]
  congr 2
  funext j
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

theorem natDegree_fourPoly (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c : ℝ) : (fourPoly Y a b c).natDegree ≤ k + 3 := by
  refine natDegree_sum_le_of_forall_le _ _ fun I _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := I.2
  omega

theorem fourPoly_a (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c : ℝ) : (fourPoly Y a b c).eval a = 0 := by
  rw [eval_fourPoly]
  have h1 := lastLin_row (three Y a b c) (Fin.last k).castSucc.castSucc
  rwa [show three Y a b c (Fin.last k).castSucc.castSucc = pt (k + 4) a from
    funext fun j => (addRow_castSucc _ _ _ j).trans ((addRow_castSucc _ _ _ j).trans (addRow_last _ _ j))] at h1

theorem fourPoly_b (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c : ℝ) : (fourPoly Y a b c).eval b = 0 := by
  rw [eval_fourPoly]
  have h1 := lastLin_row (three Y a b c) (Fin.last (k + 1)).castSucc
  rwa [show three Y a b c (Fin.last (k + 1)).castSucc = pt (k + 4) b from
    funext fun j => (addRow_castSucc _ _ _ j).trans (addRow_last _ _ j)] at h1

theorem fourPoly_c (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c : ℝ) : (fourPoly Y a b c).eval c = 0 := by
  rw [eval_fourPoly]
  have h1 := lastLin_row (three Y a b c) (Fin.last (k + 2))
  rwa [show three Y a b c (Fin.last (k + 2)) = pt (k + 4) c from funext fun j => addRow_last _ _ j] at h1

/-- **The bracket is orthogonal to the lower powers**: a row of `Y` is a weighted sum of the external vectors, and the bracket of `Y` with one of its own rows is zero. -/
theorem fourPoly_orth (t w : Fin n → ℝ) (a b c : ℝ) : Orth Finset.univ t w k (fourPoly (point t w k 4) a b c) := by
  intro q hq
  by_cases hq0 : q = 0
  · simp [hq0]
  have hqn : q.natDegree < k := (natDegree_lt_iff_degree_lt hq0).2 hq
  have hrow : ∀ a' : Fin k, ∑ j, w j * t j ^ (a' : ℕ) * (fourPoly (point t w k 4) a b c).eval (t j) = 0 := fun a' => by
    have h1 := lastLin_row (three (point t w k 4) a b c) a'.castSucc.castSucc.castSucc
    have h2 : three (point t w k 4) a b c a'.castSucc.castSucc.castSucc = ∑ j, (w j * t j ^ (a' : ℕ)) • pt (k + 4) (t j) := by
      funext I
      rw [three, addRow_castSucc, addRow_castSucc, addRow_castSucc, Finset.sum_apply, point, Matrix.mul_apply]
      rfl
    rw [h2, map_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [map_smul, smul_eq_mul, eval_fourPoly]
    rfl
  calc ∑ j, w j * ((fourPoly (point t w k 4) a b c).eval (t j) * q.eval (t j))
      = ∑ j, ∑ a' : Fin k, q.coeff a' * (w j * t j ^ (a' : ℕ) * (fourPoly (point t w k 4) a b c).eval (t j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_eq_sum_range' hqn, ← Fin.sum_univ_eq_sum_range (fun i => q.coeff i * t j ^ i) k, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        ring
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [← Finset.mul_sum, hrow a', mul_zero]

/-! ## 2. The `k` free roots -/

/-- `x ↦ ⟨Y Z_0 Z_1 Z_2 Z(x)⟩` for the nodes `t` and weights `w`. -/
def quartPoly (t w : Fin (K + 4) → ℝ) (k : ℕ) : ℝ[X] :=
  fourPoly (point t w k 4) (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) (t ⟨2, by omega⟩)

/-- Its roots past the third node: the free roots. -/
def radau4 (t w : Fin (K + 4) → ℝ) (k : ℕ) : Finset ℝ :=
  (quartPoly t w k).roots.toFinset.filter fun x => t ⟨2, by omega⟩ < x

variable {t w : Fin (K + 4) → ℝ}

theorem lt_node (ht : StrictMono t) {i j : ℕ} (hi : i < K + 4) (hj : j < K + 4) (h : i < j) : t ⟨i, hi⟩ < t ⟨j, hj⟩ :=
  ht (show (⟨i, hi⟩ : Fin (K + 4)) < ⟨j, hj⟩ from h)

theorem quartPoly_ne_zero (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) : quartPoly t w k ≠ 0 := by
  intro h
  have h1 := bracket_four_pos (posMinors_momentRows (k := k) ht hw) (posData_nodeCurve ht (k + 4)) (by omega)
    (i := ⟨0, by omega⟩) (i' := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (j' := ⟨3, by omega⟩) rfl rfl (by norm_num)
  have h2 := eval_fourPoly (point t w k 4) (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) (t ⟨2, by omega⟩) (t ⟨3, by omega⟩)
  change (quartPoly t w k).eval _ = _ at h2
  rw [h, eval_zero] at h2
  exact h1.ne h2

theorem mem_radau4 (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) {x : ℝ} :
    x ∈ radau4 t w k ↔ t ⟨2, by omega⟩ < x ∧ (quartPoly t w k).eval x = 0 := by
  rw [radau4, Finset.mem_filter, Multiset.mem_toFinset, mem_roots (quartPoly_ne_zero hk ht hw), IsRoot, and_comm]

/-- **The free roots.** There are `k`; they lie strictly between `t_3` and the last zero; between any two of them there is a zero; and with `t_0, t_1, t_2` they are all the roots. -/
theorem radau4_roots (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) :
    (radau4 t w k).card = k ∧ (∀ x ∈ radau4 t w k, t ⟨3, by omega⟩ < x ∧ x < t (Fin.last (K + 3))) ∧
      (∀ x ∈ radau4 t w k, ∀ y ∈ radau4 t w k, x < y → ∃ j, x < t j ∧ t j < y) ∧
      ∀ x, (quartPoly t w k).eval x = 0 ↔ x = t ⟨0, by omega⟩ ∨ x = t ⟨1, by omega⟩ ∨ x = t ⟨2, by omega⟩ ∨ x ∈ radau4 t w k := by
  classical
  have h01 := lt_node ht (i := 0) (j := 1) (by omega) (by omega) (by omega)
  have h12 := lt_node ht (i := 1) (j := 2) (by omega) (by omega) (by omega)
  have hgt : ∀ j : Fin (K + 4), 2 < (j : ℕ) → t ⟨2, by omega⟩ < t j := fun j hj => ht (show (⟨2, _⟩ : Fin (K + 4)) < j from hj)
  have hP0 := quartPoly_ne_zero (k := k) hk ht hw
  have hPa : (quartPoly t w k).eval (t ⟨0, by omega⟩) = 0 := fourPoly_a _ _ _ _
  have hPb : (quartPoly t w k).eval (t ⟨1, by omega⟩) = 0 := fourPoly_b _ _ _ _
  have hPc : (quartPoly t w k).eval (t ⟨2, by omega⟩) = 0 := fourPoly_c _ _ _ _
  obtain ⟨P1, hP1⟩ := dvd_iff_isRoot.2 hPa
  have hP1b : P1.eval (t ⟨1, by omega⟩) = 0 := by
    rw [hP1, eval_mul, eval_sub, eval_X, eval_C] at hPb
    exact (mul_eq_zero.1 hPb).resolve_left (sub_pos.2 h01).ne'
  obtain ⟨P2, hP2⟩ := dvd_iff_isRoot.2 hP1b
  have hP2c : P2.eval (t ⟨2, by omega⟩) = 0 := by
    rw [hP1, hP2, eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C] at hPc
    rcases mul_eq_zero.1 hPc with h | h
    · exact absurd h (sub_pos.2 (h01.trans h12)).ne'
    · exact (mul_eq_zero.1 h).resolve_left (sub_pos.2 h12).ne'
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 hP2c
  have hfac : ∀ x, (quartPoly t w k).eval x = (x - t ⟨0, by omega⟩) * (x - t ⟨1, by omega⟩) * (x - t ⟨2, by omega⟩) * Q.eval x := fun x => by
    rw [hP1, hP2, hQ]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    apply hP0
    rw [hP1, hP2, hQ]
    simp
  have hdeg : (quartPoly t w k).natDegree = Q.natDegree + 3 := by
    rw [hP1, hP2, hQ, natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) hQ0)),
      natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) hQ0), natDegree_mul (X_sub_C_ne_zero _) hQ0,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
    ring
  have hQd : Q.natDegree ≤ k := by
    have h1 := natDegree_fourPoly (point t w k 4) (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) (t ⟨2, by omega⟩)
    change (quartPoly t w k).natDegree ≤ k + 3 at h1
    omega
  have hT : k < (Finset.univ.filter fun j : Fin (K + 4) => 2 < (j : ℕ)).card := by
    have hinj : Function.Injective fun i : Fin (K + 1) => (⟨i + 3, by omega⟩ : Fin (K + 4)) := fun i j h => by
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (by omega)
    have hsub : (Finset.univ.image fun i : Fin (K + 1) => (⟨i + 3, by omega⟩ : Fin (K + 4))) ⊆
        Finset.univ.filter fun j : Fin (K + 4) => 2 < (j : ℕ) := fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show 2 < (i : ℕ) + 3
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hμ : ∀ j ∈ Finset.univ.filter (fun j : Fin (K + 4) => 2 < (j : ℕ)),
      0 < w j * ((t j - t ⟨0, by omega⟩) * (t j - t ⟨1, by omega⟩) * (t j - t ⟨2, by omega⟩)) := fun j hj => by
    have h2 := hgt j (Finset.mem_filter.1 hj).2
    exact mul_pos (hw j) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have ho : Orth (Finset.univ.filter fun j : Fin (K + 4) => 2 < (j : ℕ)) t
      (fun j => w j * ((t j - t ⟨0, by omega⟩) * (t j - t ⟨1, by omega⟩) * (t j - t ⟨2, by omega⟩))) k Q := fun q hq => by
    have h1 := fourPoly_orth (k := k) t w (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) (t ⟨2, by omega⟩) q hq
    change ∑ j, w j * ((quartPoly t w k).eval (t j) * q.eval (t j)) = 0 at h1
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin (K + 4) => 2 < (j : ℕ)) fun j _ hne => ?_] at h1
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      beta_reduce
      rw [hfac]
      ring
    · by_contra hle
      apply hne
      have hj3 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
        simp only [Fin.ext_iff]
        omega
      rcases hj3 with h | h | h <;> rw [h]
      · rw [hPa, zero_mul, mul_zero]
      · rw [hPb, zero_mul, mul_zero]
      · rw [hPc, zero_mul, mul_zero]
  have hi := ht.injective
  have hcard := orth_card_roots hi hμ hT hQ0 hQd ho
  have hnd := orth_nodup hi hμ hT hQ0 hQd ho
  have hmemQ : ∀ x, x ∈ radau4 t w k ↔ Q.eval x = 0 := fun x => by
    rw [mem_radau4 hk ht hw, hfac]
    constructor
    · rintro ⟨hx, h⟩
      have h0 : (x - t ⟨0, by omega⟩) * (x - t ⟨1, by omega⟩) * (x - t ⟨2, by omega⟩) ≠ 0 :=
        (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne'
      exact (mul_eq_zero.1 h).resolve_left h0
    · intro h
      obtain ⟨j, hj, hjx⟩ := orth_below hi hμ hT hQ0 hQd ho h
      exact ⟨(hgt j (Finset.mem_filter.1 hj).2).trans hjx, by rw [h, mul_zero]⟩
  have hS : radau4 t w k = Q.roots.toFinset := by
    ext x
    rw [hmemQ, Multiset.mem_toFinset, mem_roots hQ0, IsRoot]
  have h3 : ∀ j ∈ Finset.univ.filter (fun j : Fin (K + 4) => 2 < (j : ℕ)), t ⟨3, by omega⟩ ≤ t j := fun j hj =>
    ht.monotone (show (⟨3, _⟩ : Fin (K + 4)) ≤ j from (Finset.mem_filter.1 hj).2)
  refine ⟨by rw [hS, Multiset.toFinset_card_of_nodup hnd, hcard], fun x hx => ?_, fun x hx y hy hxy => ?_, fun x => ?_⟩
  · have hQx := (hmemQ x).1 hx
    obtain ⟨j, hj, hjx⟩ := orth_below hi hμ hT hQ0 hQd ho hQx
    obtain ⟨i, -, hxi⟩ := orth_above hi hμ hT hQ0 hQd ho hQx
    exact ⟨(h3 j hj).trans_lt hjx, hxi.trans_le (ht.monotone (Fin.le_last i))⟩
  · obtain ⟨j, -, h⟩ := orth_between hi hμ hT hQ0 hQd ho ((hmemQ x).1 hx) ((hmemQ y).1 hy) hxy
    exact ⟨j, h⟩
  · rw [hfac, hmemQ]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact Or.inl (sub_eq_zero.1 h)
          · exact Or.inr (Or.inl (sub_eq_zero.1 h))
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h)))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (rfl | rfl | rfl | h)
      · simp
      · simp
      · simp
      · rw [h, mul_zero]

/-! ## 3. The binary word says where the free roots are -/

/-- The brackets `⟨Y Z_0 Z_1 Z_2 Z_(j+3)⟩` of the nodes: the sequence of `flips_four`. -/
def seq4 (t w : Fin (K + 4) → ℝ) (k : ℕ) (j : ℕ) : ℝ :=
  bracketFour (point t w k 4) (rowN (nodeCurve t (k + 4)) 0) (rowN (nodeCurve t (k + 4)) 1) (rowN (nodeCurve t (k + 4)) 2)
    (rowN (nodeCurve t (k + 4)) (j + 3))

theorem seq4_eq (j : ℕ) (hj : j + 3 < K + 4) : seq4 t w k j = (quartPoly t w k).eval (t ⟨j + 3, hj⟩) := by
  rw [quartPoly, eval_fourPoly, seq4, rowN_val (j := 0) _ ⟨0, by omega⟩ rfl, rowN_val (j := 1) _ ⟨1, by omega⟩ rfl,
    rowN_val (j := 2) _ ⟨2, by omega⟩ rfl, rowN_val (j := j + 3) _ ⟨j + 3, hj⟩ rfl]
  rfl

/-- **Reading the word at `m = 4`**: when no zero after the third is a root, the word has `k` ones, and the letter `j` is a one exactly when a free root lies between the zeros `j + 3` and `j + 4`; then only
one does. -/
theorem word_reads4 (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) (hnz : ∀ j : Fin (K + 4), 2 < (j : ℕ) → t j ∉ radau4 t w k) :
    (word (seq4 t w k) K).card = k ∧ ∀ (j : ℕ) (hj : j < K),
      (j ∈ word (seq4 t w k) K ↔ ∃ x ∈ radau4 t w k, t ⟨j + 3, by omega⟩ < x ∧ x < t ⟨j + 4, by omega⟩) ∧
      (j ∈ word (seq4 t w k) K → ∃! x, x ∈ radau4 t w k ∧ t ⟨j + 3, by omega⟩ < x ∧ x < t ⟨j + 4, by omega⟩) := by
  classical
  obtain ⟨hcard, -, hbet, -⟩ := radau4_roots (k := k) hk ht hw
  have hflip : (word (seq4 t w k) K).card = k := by
    rw [word_card]
    refine nodes_flips_four hk ht (fun j => (hw j).le) ⟨Fin.castLE (by omega), Fin.strictMono_castLE (by omega), fun i => hw _⟩ fun j hj h => ?_
    have h1 : seq4 t w k j = 0 := h
    rw [seq4_eq j (by omega)] at h1
    exact hnz ⟨j + 3, by omega⟩ (show 2 < j + 3 by omega)
      ((mem_radau4 hk ht hw).2 ⟨lt_node ht (by omega) (by omega) (show 2 < j + 3 by omega), h1⟩)
  have hone : ∀ {j : ℕ} (hj : j < K) {x y : ℝ}, x ∈ radau4 t w k → y ∈ radau4 t w k → t ⟨j + 3, by omega⟩ < x → x < t ⟨j + 4, by omega⟩ →
      t ⟨j + 3, by omega⟩ < y → y < t ⟨j + 4, by omega⟩ → x = y := by
    intro j hj x y hx hy h1 h2 h3 h4
    have key : ∀ {a b : ℝ}, a ∈ radau4 t w k → b ∈ radau4 t w k → t ⟨j + 3, by omega⟩ < a → b < t ⟨j + 4, by omega⟩ → ¬ a < b := by
      intro a b ha hb h5 h6 h7
      obtain ⟨i, h8, h9⟩ := hbet a ha b hb h7
      have h10 := ht.lt_iff_lt.1 (h5.trans h8)
      have h11 := ht.lt_iff_lt.1 (h9.trans h6)
      rw [Fin.lt_def] at h10 h11
      simp only at h10 h11
      omega
    exact le_antisymm (not_lt.1 (key hy hx h3 h2)) (not_lt.1 (key hx hy h1 h4))
  have hex : ∀ j ∈ word (seq4 t w k) K, ∃ x, x ∈ radau4 t w k ∧ ∃ hj : j < K, t ⟨j + 3, by omega⟩ < x ∧ x < t ⟨j + 4, by omega⟩ := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    have hjK := Finset.mem_range.1 h1
    rw [seq4_eq j (by omega), seq4_eq (j + 1) (by omega)] at h2
    obtain ⟨r, h3, h4, h5⟩ := root_of_flip _ (lt_node ht (by omega) (by omega) (show j + 3 < j + 1 + 3 by omega)) h2
    exact ⟨r, (mem_radau4 hk ht hw).2 ⟨(lt_node ht (by omega) (by omega) (show 2 < j + 3 by omega)).trans h3, h5⟩, hjK, h3, h4⟩
  choose! r hr using hex
  have hrinj : Set.InjOn r (word (seq4 t w k) K) := by
    intro i hi j hj hij
    obtain ⟨_, hiK, h1, h2⟩ := hr i hi
    obtain ⟨_, hjK, h3, h4⟩ := hr j hj
    rw [hij] at h1 h2
    have h5 := ht.lt_iff_lt.1 (h1.trans h4)
    have h6 := ht.lt_iff_lt.1 (h3.trans h2)
    rw [Fin.lt_def] at h5 h6
    simp only at h5 h6
    omega
  have himg : (word (seq4 t w k) K).image r = radau4 t w k := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact (hr j hj).1
    · rw [Finset.card_image_of_injOn hrinj, hcard, hflip]
  refine ⟨hflip, fun j hj => ⟨⟨fun h => ?_, ?_⟩, fun h => ?_⟩⟩
  · obtain ⟨h1, _, h2⟩ := hr j h
    exact ⟨r j, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    rw [← himg] at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨_, hiK, h4, h5⟩ := hr i hi
    have h6 := ht.lt_iff_lt.1 (h1.trans h5)
    have h7 := ht.lt_iff_lt.1 (h4.trans h2)
    rw [Fin.lt_def] at h6 h7
    simp only at h6 h7
    rwa [show j = i by omega]
  · obtain ⟨h1, _, h2, h3⟩ := hr j h
    exact ⟨r j, ⟨h1, h2, h3⟩, fun y hy => hone hj hy.1 h1 hy.2.1 hy.2.2 h2 h3⟩

/-- **The hypotheses hold together**: at five zeros and `k = 1` no zero after the third is a root, for any increasing nodes and positive weights, because the one free root lies strictly between the last two
zeros. Here at the nodes `0, …, 4` with weights `1`. -/
theorem word_met4 : ∃ t w : Fin (1 + 4) → ℝ, StrictMono t ∧ (∀ j, 0 < w j) ∧ (∀ j : Fin (1 + 4), 2 < (j : ℕ) → t j ∉ radau4 t w 1) ∧
    (radau4 t w 1).card = 1 := by
  have ht : StrictMono fun j : Fin (1 + 4) => ((j : ℕ) : ℝ) := fun i j h => by
    show ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ)
    exact_mod_cast h
  have hw : ∀ j : Fin (1 + 4), (0 : ℝ) < (fun _ => 1) j := fun _ => one_pos
  obtain ⟨hc, hb, -, -⟩ := radau4_roots (k := 1) (K := 1) le_rfl ht hw
  refine ⟨_, _, ht, hw, fun j hj hx => ?_, hc⟩
  obtain ⟨h1, h2⟩ := hb _ hx
  have hj5 := j.2
  rcases (show (j : ℕ) = 3 ∨ (j : ℕ) = 4 by omega) with h | h
  · have hj : j = ⟨3, by omega⟩ := Fin.ext h
    rw [hj] at h1
    exact lt_irrefl _ h1
  · have hj : j = Fin.last (1 + 3) := Fin.ext (by rw [h]; rfl)
    rw [hj] at h2
    exact lt_irrefl _ h2

/-! ## 4. The blocks -/

section Blocks

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (M : ∀ ψ : Spectral.Character F, Spectral.Model ψ) {g : ℝ → ℝ}

/-- **The `k` free roots of a block at `m = 4`**: real, different, between the fourth zero and the last, with a zero of the piece strictly between any two. -/
theorem block_roots4 (hk : k ≤ K) (y : Fin (K + 4) → artinIdx M) (hy : StrictMono (ords M y)) (hw : ∀ j, 0 < wts M g y j) :
    (radau4 (ords M y) (wts M g y) k).card = k ∧
      (∀ x ∈ radau4 (ords M y) (wts M g y) k, artinOrd M (y ⟨3, by omega⟩) < x ∧ x < artinOrd M (y (Fin.last (K + 3)))) ∧
      ∀ r ∈ radau4 (ords M y) (wts M g y) k, ∀ r' ∈ radau4 (ords M y) (wts M g y) k, r < r' →
        ∃ j, r < artinOrd M (y j) ∧ artinOrd M (y j) < r' := by
  obtain ⟨h1, h2, h3, -⟩ := radau4_roots hk hy hw
  exact ⟨h1, h2, h3⟩

/-- **The word of a block at `m = 4`**: `k` ones, and a one at `j` exactly when a free root lies between the zeros `j + 3` and `j + 4`. -/
theorem block_word4 (hk : k ≤ K) (y : Fin (K + 4) → artinIdx M) (hy : StrictMono (ords M y)) (hw : ∀ j, 0 < wts M g y j)
    (hnz : ∀ j : Fin (K + 4), 2 < (j : ℕ) → artinOrd M (y j) ∉ radau4 (ords M y) (wts M g y) k) :
    (word (seq4 (ords M y) (wts M g y) k) K).card = k ∧ ∀ (j : ℕ) (hj : j < K), j ∈ word (seq4 (ords M y) (wts M g y) k) K ↔
      ∃ x ∈ radau4 (ords M y) (wts M g y) k, artinOrd M (y ⟨j + 3, by omega⟩) < x ∧ x < artinOrd M (y ⟨j + 4, by omega⟩) := by
  obtain ⟨h1, h2⟩ := word_reads4 hk hy hw hnz
  exact ⟨h1, fun j hj => (h2 j hj).1⟩

end Blocks

end RH.ArkaniHamedJoin

#print axioms RH.ArkaniHamedJoin.fourPoly_orth
#print axioms RH.ArkaniHamedJoin.radau4_roots
#print axioms RH.ArkaniHamedJoin.word_reads4
#print axioms RH.ArkaniHamedJoin.word_met4
#print axioms RH.ArkaniHamedJoin.block_roots4
#print axioms RH.ArkaniHamedJoin.block_word4
