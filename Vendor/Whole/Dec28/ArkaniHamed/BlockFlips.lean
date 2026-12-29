import Vendor.Whole.Dec28.ArkaniHamed.FlipCount
import Vendor.Whole.Dec28.ArkaniHamed.RadauNodes
import Vendor.Whole.Dec27.SyntheticRR.BlockAmplituhedron

/-!
# The binary word of a block: its `k` flips are the `k` free roots of the window's moment point

Tom, 2026-12-28: "Wire it", "haven't we done this", "didn't he have codes in it", "the literal title of the paper". Section 5 of Arkani-Hamed, Thomas and Trnka, "Unwinding the Amplituhedron in Binary"
(arXiv:1704.05069), is called "The Amplituhedron As Binary Code": project through one external point and a point of the amplituhedron is a row of signs with exactly `k` flips.

Three things of the tree are joined. `BlockAmplituhedron` (2026-12-27): ordinates of zeros `t_j` on the moment curve, weighed by a window, give a point of the amplituhedron, `Y_(aI) = ∑ w_j t_j^(a + I)`.
`FlipCount` (2026-12-28): a point of the amplituhedron has exactly `k` flips. `HelicityIndex`, joined in `BlockIndex.lean`: `k` is the Morse index of a chain of lenses.

* **`block_flips_two`**, **`block_flips_four`**: for zeros of the L-functions of a Galois field in increasing order, weighed by any window that sees at least `k` of them, the sequences `⟨Y Z_0 Z_j⟩` (`m = 2`) and
  `⟨Y Z_0 Z_1 Z_2 Z_j⟩` (`m = 4`) have exactly `k` flips, wherever no bracket of the sequence is zero.
* **What the flips are.** On the moment curve `x ↦ ⟨Y Z_0 Z(x)⟩` is a polynomial of degree at most `k + 1` (`linePoly`), and it is orthogonal to the powers below `k` for the weights on the zeros
  (`linePoly_orth`: the bracket of `Y` with one of its own rows is zero). `radau t w k` is the set of its roots.
* **`block_roots`**, with no condition on the brackets: it has `k + 1` real roots, all different, the first zero `t_0` among them; and **between any two of them there is a zero of the L-functions of the piece**.
* **`block_word`**: when none of the zeros after the first is a root, the word has `k` ones, and the letter `j` is a one exactly when a root lies between the zeros `j + 1` and `j + 2`.
* **`block_same_point`**: `k + 1` nodes, the roots, with positive weights, make the same point `Y` as all the zeros of the piece. `Y` holds the moments up to `2k`, which is as far as a rule with `k + 1` nodes and one of
  them given is exact.
* `word_met`: the hypotheses of `word_reads` hold together at three explicit nodes, and there the free root is `5/3`.

**Triviality check.** The two counts are `flips_two` and `flips_four` at this `Y` and `Z`; the join is that the hypotheses are the trace formula's. `word_reads` uses the count: `k` flips give `k` of the roots by continuity, and
there are only `k`, so no gap without a flip has one. What the numbers are is classical: `k + 1` such roots are Radau's nodes of 1880, and nodes between roots are Chebyshev, Markov and Stieltjes (`RadauNodes`).
Nothing here uses that the `t_j` are zeros of L-functions except that they are real and the weights are nonnegative, which is the critical line (`BlockAmplituhedron`).

**Not here.** Whether a bracket is ever zero, that is whether a later zero is ever a root. The word for `m = 4`: the count is here, the roots are not. That a window exists that sees every zero of a given piece: it is a
hypothesis, as in `block_mem_amplituhedron`.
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

/-! ## 1. The count at increasing real nodes -/

/-- `k` nodes of positive weight are enough for rank `k`. -/
theorem fullRank_of_seen {t w : Fin n → ℝ} (ht : StrictMono t) (hw : ∃ g : Fin k → Fin n, StrictMono g ∧ ∀ i, 0 < w (g i)) : FullRank (momentRows t w k) := by
  obtain ⟨g, hg, hpos⟩ := hw
  refine ⟨g, hg, ?_⟩
  rw [minor_momentRows]
  exact mul_pos (det_vandermonde_pos ht hg) (Finset.prod_pos fun i _ => hpos i)

/-- The point of the amplituhedron of the nodes: the moments `∑ w_j t_j^(a + I)`. -/
def point (t w : Fin n → ℝ) (k m : ℕ) : Matrix (Fin k) (Fin (k + m)) ℝ := momentRows t w k * nodeCurve t (k + m)

/-- **`m = 2`**: weights that are nowhere negative and somewhere positive at least `k` times give exactly `k` flips. -/
theorem nodes_flips_two (hk : k ≤ K) {t w : Fin (K + 2) → ℝ} (ht : StrictMono t) (h0 : ∀ j, 0 ≤ w j)
    (hw : ∃ g : Fin k → Fin (K + 2), StrictMono g ∧ ∀ i, 0 < w (g i))
    (hnz : ∀ j ≤ K, bracketTwo (point t w k 2) (nodeCurve t (k + 2) 0) (rowN (nodeCurve t (k + 2)) (j + 1)) ≠ 0) :
    nflips (fun j => bracketTwo (point t w k 2) (nodeCurve t (k + 2) 0) (rowN (nodeCurve t (k + 2)) (j + 1))) K = k :=
  flips_two hk (posData_nodeCurve ht _) (tnn_momentRows ht h0 k) (fullRank_of_seen ht hw) hnz

/-- **`m = 4`**, the same. -/
theorem nodes_flips_four (hk : k ≤ K) {t w : Fin (K + 4) → ℝ} (ht : StrictMono t) (h0 : ∀ j, 0 ≤ w j)
    (hw : ∃ g : Fin k → Fin (K + 4), StrictMono g ∧ ∀ i, 0 < w (g i))
    (hnz : ∀ j ≤ K, bracketFour (point t w k 4) (rowN (nodeCurve t (k + 4)) 0) (rowN (nodeCurve t (k + 4)) 1) (rowN (nodeCurve t (k + 4)) 2)
      (rowN (nodeCurve t (k + 4)) (j + 3)) ≠ 0) :
    nflips (fun j => bracketFour (point t w k 4) (rowN (nodeCurve t (k + 4)) 0) (rowN (nodeCurve t (k + 4)) 1) (rowN (nodeCurve t (k + 4)) 2)
      (rowN (nodeCurve t (k + 4)) (j + 3))) K = k :=
  flips_four hk (posData_nodeCurve ht _) (tnn_momentRows ht h0 k) (fullRank_of_seen ht hw) hnz

/-! ## 2. The bracket as a polynomial in the ordinate -/

/-- The point of the moment curve at `x`. -/
def pt (d : ℕ) (x : ℝ) : Fin d → ℝ := fun I => x ^ (I : ℕ)

theorem nodeCurve_row (t : Fin n → ℝ) (d : ℕ) (j : Fin n) : nodeCurve t d j = pt d (t j) := rfl

/-- `x ↦ ⟨Y Z(s) Z(x)⟩` on the moment curve, as a polynomial. -/
def linePoly (Y : Matrix (Fin k) (Fin (k + 2)) ℝ) (s : ℝ) : ℝ[X] :=
  ∑ I : Fin (k + 2), C (lastLin (addRow Y (pt (k + 2) s)) (Pi.single I 1)) * X ^ (I : ℕ)

theorem eval_linePoly (Y : Matrix (Fin k) (Fin (k + 2)) ℝ) (s x : ℝ) : (linePoly Y s).eval x = bracketTwo Y (pt (k + 2) s) (pt (k + 2) x) := by
  show _ = lastLin (addRow Y (pt (k + 2) s)) (pt (k + 2) x)
  rw [linePoly, eval_finsetSum, LinearMap.pi_apply_eq_sum_univ (lastLin (addRow Y (pt (k + 2) s))) (pt (k + 2) x)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, mul_comm]
  congr 2
  funext j
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

theorem natDegree_linePoly (Y : Matrix (Fin k) (Fin (k + 2)) ℝ) (s : ℝ) : (linePoly Y s).natDegree ≤ k + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun I _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := I.2
  omega

theorem linePoly_self (Y : Matrix (Fin k) (Fin (k + 2)) ℝ) (s : ℝ) : (linePoly Y s).eval s = 0 := by
  rw [eval_linePoly]
  have h1 := lastLin_row (addRow Y (pt (k + 2) s)) (Fin.last k)
  rwa [show addRow Y (pt (k + 2) s) (Fin.last k) = pt (k + 2) s from funext fun j => addRow_last _ _ j] at h1

/-- **The bracket is orthogonal to the lower powers**: a row of `Y` is a weighted sum of the external vectors, and the bracket of `Y` with one of its own rows is zero. -/
theorem linePoly_orth (t w : Fin n → ℝ) (s : ℝ) : Orth Finset.univ t w k (linePoly (point t w k 2) s) := by
  intro q hq
  by_cases hq0 : q = 0
  · simp [hq0]
  have hqn : q.natDegree < k := (natDegree_lt_iff_degree_lt hq0).2 hq
  have hrow : ∀ a : Fin k, ∑ j, w j * t j ^ (a : ℕ) * (linePoly (point t w k 2) s).eval (t j) = 0 := fun a => by
    have h1 := lastLin_row (addRow (point t w k 2) (pt (k + 2) s)) a.castSucc
    have h2 : addRow (point t w k 2) (pt (k + 2) s) a.castSucc = ∑ j, (w j * t j ^ (a : ℕ)) • pt (k + 2) (t j) := by
      funext I
      rw [addRow_castSucc, Finset.sum_apply, point, Matrix.mul_apply]
      rfl
    rw [h2, map_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [map_smul, smul_eq_mul, eval_linePoly]
    rfl
  calc ∑ j, w j * ((linePoly (point t w k 2) s).eval (t j) * q.eval (t j))
      = ∑ j, ∑ a : Fin k, q.coeff a * (w j * t j ^ (a : ℕ) * (linePoly (point t w k 2) s).eval (t j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_eq_sum_range' hqn, ← Fin.sum_univ_eq_sum_range (fun i => q.coeff i * t j ^ i) k, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.mul_sum, hrow a, mul_zero]

/-- Inside, the walls `⟨Y Z_i Z_(i+1)⟩` are positive. -/
theorem bracket_two_pos {C : Matrix (Fin k) (Fin n) ℝ} (hC : PosMinors C) {Z : Matrix (Fin n) (Fin (k + 2)) ℝ} (hZ : PosData Z) (hn : k + 2 ≤ n)
    {i i' : Fin n} (hi : (i' : ℕ) = i + 1) : 0 < bracketTwo (C * Z) (Z i) (Z i') := by
  classical
  unfold bracketTwo
  rw [← addPair_mul]
  have hT : TNN C := fun g hg => (hC g hg).le
  refine det_mul_pos (hT.addPair hi) ?_ hZ
  have hcard : k ≤ (Finset.univ \ ({i, i'} : Finset (Fin n))).card := by
    have h2 : ({i, i'} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have := Finset.le_card_sdiff ({i, i'} : Finset (Fin n)) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hcard
  have hgs : ∀ a, s.orderEmbOfFin hsc a ∉ ({i, i'} : Finset (Fin n)) := fun a =>
    (Finset.mem_sdiff.1 (hs (Finset.orderEmbOfFin_mem s hsc a))).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hgs
  have hg := (s.orderEmbOfFin hsc).strictMono
  obtain ⟨L, hL, hLm, _⟩ := exists_minor_addPair (C := C) hi hg (fun a => (hgs a).1) fun a => (hgs a).2
  exact ⟨L, hL, by rw [hLm]; exact hC _ hg⟩

theorem posMinors_momentRows {t w : Fin n → ℝ} (ht : StrictMono t) (hw : ∀ j, 0 < w j) : PosMinors (momentRows t w k) := fun g hg => by
  rw [minor_momentRows]
  exact mul_pos (det_vandermonde_pos ht hg) (Finset.prod_pos fun i _ => hw _)

/-! ## 3. The `k + 1` roots -/

/-- The roots of `x ↦ ⟨Y Z_0 Z(x)⟩`. -/
def radau (t w : Fin (K + 2) → ℝ) (k : ℕ) : Finset ℝ := (linePoly (point t w k 2) (t 0)).roots.toFinset

variable {t w : Fin (K + 2) → ℝ}

theorem linePoly_ne_zero (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) : linePoly (point t w k 2) (t 0) ≠ 0 := by
  intro h
  have h1 := bracket_two_pos (posMinors_momentRows (k := k) ht hw) (posData_nodeCurve ht (k + 2)) (by omega) (i := 0) (i' := 1) (by simp)
  have h2 := eval_linePoly (point t w k 2) (t 0) (t 1)
  rw [h, eval_zero] at h2
  exact h1.ne h2

theorem mem_radau (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) {x : ℝ} :
    x ∈ radau t w k ↔ bracketTwo (point t w k 2) (nodeCurve t (k + 2) 0) (pt (k + 2) x) = 0 := by
  rw [radau, Multiset.mem_toFinset, mem_roots (linePoly_ne_zero hk ht hw), IsRoot, eval_linePoly]
  rfl

/-- **The `k + 1` roots**: `t 0` and `k` more, all real and different, the last below the last node, and with a node strictly between any two; and their monic polynomial is orthogonal to the lower powers. -/
theorem radau_roots (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) :
    (radau t w k).card = k + 1 ∧ t 0 ∈ radau t w k ∧ (∀ x ∈ radau t w k, t 0 ≤ x ∧ x < t (Fin.last (K + 1))) ∧
      (∀ x ∈ radau t w k, ∀ y ∈ radau t w k, x < y → ∃ j, x < t j ∧ t j < y) ∧ Orth Finset.univ t w k (Lagrange.nodal (radau t w k) id) := by
  classical
  set Q := linePoly (point t w k 2) (t 0) with hQ
  have hQ0 : Q ≠ 0 := linePoly_ne_zero hk ht hw
  obtain ⟨P, hP⟩ := dvd_iff_isRoot.2 (linePoly_self (point t w k 2) (t 0))
  rw [← hQ] at hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hQ0 (by rw [hP, mul_zero])
  have hPd : P.natDegree ≤ k := by
    have h1 := natDegree_linePoly (point t w k 2) (t 0)
    rw [← hQ, hP, natDegree_mul (X_sub_C_ne_zero _) hP0, natDegree_X_sub_C] at h1
    omega
  let T : Finset (Fin (K + 2)) := Finset.univ.erase 0
  have hT0 : ∀ j ∈ T, t 0 < t j := fun j hj => ht (Fin.pos_of_ne_zero (Finset.ne_of_mem_erase hj))
  have hT : k < T.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hμ : ∀ j ∈ T, 0 < w j * (t j - t 0) := fun j hj => mul_pos (hw j) (sub_pos.2 (hT0 j hj))
  have hQo : Orth Finset.univ t w k Q := linePoly_orth t w (t 0)
  have ho : Orth T t (fun j => w j * (t j - t 0)) k P := fun q hq => by
    have h1 := hQo q hq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 2))), hQ, linePoly_self, zero_mul, mul_zero, zero_add, ← hQ] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [hP, eval_mul, eval_sub, eval_X, eval_C]
    ring
  have hi := ht.injective
  have hcard := orth_card_roots hi hμ hT hP0 hPd ho
  have hnd := orth_nodup hi hμ hT hP0 hPd ho
  have hPr : ∀ {x}, x ∈ P.roots.toFinset ↔ P.eval x = 0 := fun {x} => by rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot]
  have hlow : ∀ {x}, P.eval x = 0 → ∃ j, t 0 < t j ∧ t j < x := fun {x} hx => by
    obtain ⟨j, hj, h⟩ := orth_below hi hμ hT hP0 hPd ho hx
    exact ⟨j, hT0 j hj, h⟩
  have h0 : t 0 ∉ P.roots.toFinset := fun h => by
    obtain ⟨j, h1, h2⟩ := hlow (hPr.1 h)
    exact lt_asymm h1 h2
  have hS : radau t w k = insert (t 0) P.roots.toFinset := by
    ext x
    rw [radau, ← hQ, Multiset.mem_toFinset, mem_roots hQ0, IsRoot, Finset.mem_insert, hPr, hP, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
  have hPc : P.roots.toFinset.card = k := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hS, Finset.card_insert_of_notMem h0, hPc]
  · rw [hS]
    exact Finset.mem_insert_self _ _
  · intro x hx
    rw [hS, Finset.mem_insert, hPr] at hx
    rcases hx with rfl | hx
    · exact ⟨le_rfl, ht (Fin.last_pos)⟩
    · obtain ⟨j, h1, h2⟩ := hlow hx
      obtain ⟨i, _, h3⟩ := orth_above hi hμ hT hP0 hPd ho hx
      exact ⟨(h1.trans h2).le, h3.trans_le (ht.monotone (Fin.le_last i))⟩
  · intro x hx y hy hxy
    rw [hS, Finset.mem_insert, hPr] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd hxy (lt_irrefl _)
    · exact hlow hy
    · obtain ⟨j, h1, h2⟩ := hlow hx
      exact absurd hxy (not_lt.2 (h1.trans h2).le)
    · obtain ⟨j, _, h⟩ := orth_between hi hμ hT hP0 hPd ho hx hy hxy
      exact ⟨j, h⟩
  · have hN : P = C P.leadingCoeff * ∏ x ∈ P.roots.toFinset, (X - C x) := by
      have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) (by rw [hcard, orth_natDegree hi hμ hT hP0 hPd ho])
      rw [Finset.prod, Multiset.toFinset_val, hnd.dedup]
      exact h1.symm
    have hQN : Q = C P.leadingCoeff * Lagrange.nodal (radau t w k) id := by
      rw [hS, Lagrange.nodal_eq, Finset.prod_insert h0, hP]
      conv_lhs => rw [hN]
      simp only [id]
      ring
    have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
    intro q hq
    have h1 := hQo q hq
    refine (mul_eq_zero.1 ?_).resolve_left hc
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [hQN, eval_mul, eval_C]
    ring

/-! ## 4. The binary word says where the roots are -/

/-- The places of the flips: a word in two letters with `nflips a K` ones. -/
def word (a : ℕ → ℝ) (K : ℕ) : Finset ℕ := (Finset.range K).filter fun i => a i * a (i + 1) < 0

theorem word_card (a : ℕ → ℝ) (K : ℕ) : (word a K).card = nflips a K := rfl

/-- The brackets `⟨Y Z_0 Z_(j+1)⟩` of the nodes. -/
def seq (t w : Fin (K + 2) → ℝ) (k : ℕ) (j : ℕ) : ℝ := bracketTwo (point t w k 2) (nodeCurve t (k + 2) 0) (rowN (nodeCurve t (k + 2)) (j + 1))

theorem seq_eq (j : ℕ) (hj : j + 1 < K + 2) : seq t w k j = (linePoly (point t w k 2) (t 0)).eval (t ⟨j + 1, hj⟩) := by
  rw [eval_linePoly, seq, rowN_val _ ⟨j + 1, hj⟩ rfl]
  rfl

theorem root_of_flip (Q : ℝ[X]) {x y : ℝ} (hxy : x < y) (h : Q.eval x * Q.eval y < 0) : ∃ r, x < r ∧ r < y ∧ Q.eval r = 0 := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, hr, h3⟩ := intermediate_value_Ioo' hxy.le Q.continuous.continuousOn ⟨h2, h1⟩
    exact ⟨r, hr.1, hr.2, h3⟩
  · obtain ⟨r, hr, h3⟩ := intermediate_value_Ioo hxy.le Q.continuous.continuousOn ⟨h1, h2⟩
    exact ⟨r, hr.1, hr.2, h3⟩

/-- **Reading the word**: when no node but the first is a root, the word has `k` ones, and the letter `j` is a one exactly when a root lies between the nodes `j + 1` and `j + 2`; then only one does. -/
theorem word_reads (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) (hnz : ∀ j, j ≠ 0 → t j ∉ radau t w k) :
    (word (seq t w k) K).card = k ∧ ∀ (j : ℕ) (hj : j < K),
      (j ∈ word (seq t w k) K ↔ ∃ x ∈ radau t w k, t ⟨j + 1, by omega⟩ < x ∧ x < t ⟨j + 2, by omega⟩) ∧
      (j ∈ word (seq t w k) K → ∃! x, x ∈ radau t w k ∧ t ⟨j + 1, by omega⟩ < x ∧ x < t ⟨j + 2, by omega⟩) := by
  classical
  obtain ⟨hcard, h0, -, hbet, -⟩ := radau_roots (k := k) hk ht hw
  have hmem : ∀ {x}, x ∈ radau t w k ↔ (linePoly (point t w k 2) (t 0)).eval x = 0 := fun {x} => by
    rw [radau, Multiset.mem_toFinset, mem_roots (linePoly_ne_zero hk ht hw), IsRoot]
  have hflip : (word (seq t w k) K).card = k := by
    rw [word_card]
    refine nodes_flips_two hk ht (fun j => (hw j).le) ⟨Fin.castLE (by omega), Fin.strictMono_castLE (by omega), fun i => hw _⟩ fun j hj h => ?_
    have h1 : seq t w k j = 0 := h
    rw [seq_eq j (by omega), ← hmem] at h1
    exact hnz _ (fun h => by simp [Fin.ext_iff] at h) h1
  have hone : ∀ {j : ℕ} (hj : j < K) {x y : ℝ}, x ∈ radau t w k → y ∈ radau t w k → t ⟨j + 1, by omega⟩ < x → x < t ⟨j + 2, by omega⟩ →
      t ⟨j + 1, by omega⟩ < y → y < t ⟨j + 2, by omega⟩ → x = y := by
    intro j hj x y hx hy h1 h2 h3 h4
    have key : ∀ {a b : ℝ}, a ∈ radau t w k → b ∈ radau t w k → t ⟨j + 1, by omega⟩ < a → b < t ⟨j + 2, by omega⟩ → ¬ a < b := by
      intro a b ha hb h5 h6 h7
      obtain ⟨i, h8, h9⟩ := hbet a ha b hb h7
      have h10 := ht.lt_iff_lt.1 (h5.trans h8)
      have h11 := ht.lt_iff_lt.1 (h9.trans h6)
      rw [Fin.lt_def] at h10 h11
      simp only at h10 h11
      omega
    exact le_antisymm (not_lt.1 (key hy hx h3 h2)) (not_lt.1 (key hx hy h1 h4))
  have hex : ∀ j ∈ word (seq t w k) K, ∃ x, x ∈ radau t w k ∧ ∃ hj : j < K, t ⟨j + 1, by omega⟩ < x ∧ x < t ⟨j + 2, by omega⟩ := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    have hjK := Finset.mem_range.1 h1
    rw [seq_eq j (by omega), seq_eq (j + 1) (by omega)] at h2
    obtain ⟨r, h3, h4, h5⟩ := root_of_flip _ (ht (by rw [Fin.lt_def]; simp)) h2
    exact ⟨r, hmem.2 h5, hjK, h3, h4⟩
  choose! r hr using hex
  have hrinj : Set.InjOn r (word (seq t w k) K) := by
    intro i hi j hj hij
    obtain ⟨_, hiK, h1, h2⟩ := hr i hi
    obtain ⟨_, hjK, h3, h4⟩ := hr j hj
    rw [hij] at h1 h2
    have h5 := ht.lt_iff_lt.1 (h1.trans h4)
    have h6 := ht.lt_iff_lt.1 (h3.trans h2)
    rw [Fin.lt_def] at h5 h6
    simp only at h5 h6
    omega
  have himg : (word (seq t w k) K).image r = (radau t w k).erase (t 0) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, hjK, h2, _⟩ := hr j hj
      exact Finset.mem_erase.2 ⟨((ht.monotone (Fin.zero_le _)).trans_lt h2).ne', h1⟩
    · rw [Finset.card_image_of_injOn hrinj, Finset.card_erase_of_mem h0, hcard, hflip]
      rfl
  refine ⟨hflip, fun j hj => ⟨⟨fun h => ?_, ?_⟩, fun h => ?_⟩⟩
  · obtain ⟨h1, _, h2⟩ := hr j h
    exact ⟨r j, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    have h3 : x ∈ (word (seq t w k) K).image r := by
      rw [himg]
      exact Finset.mem_erase.2 ⟨((ht.monotone (Fin.zero_le _)).trans_lt h1).ne', hx⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h3
    obtain ⟨_, hiK, h4, h5⟩ := hr i hi
    have h6 := ht.lt_iff_lt.1 (h1.trans h5)
    have h7 := ht.lt_iff_lt.1 (h4.trans h2)
    rw [Fin.lt_def] at h6 h7
    simp only at h6 h7
    rwa [show j = i by omega]
  · obtain ⟨h1, _, h2, h3⟩ := hr j h
    exact ⟨r j, ⟨h1, h2, h3⟩, fun y hy => hone hj hy.1 h1 hy.2.1 hy.2.2 h2 h3⟩

/-! ## 5. The point needs only `k + 1` of them -/

/-- **`k + 1` nodes make the same point.** The roots `r`, with positive weights `v`, have the moment point of all the nodes: `Y` holds the moments up to degree `2k`, and that is how far the rule of the
`k + 1` roots is exact. -/
theorem same_point (hk : k ≤ K) (ht : StrictMono t) (hw : ∀ j, 0 < w j) :
    ∃ r v : Fin (k + 1) → ℝ, StrictMono r ∧ r 0 = t 0 ∧ (∀ i, 0 < v i) ∧ (∀ x, x ∈ radau t w k ↔ ∃ i, r i = x) ∧ point r v k 2 = point t w k 2 := by
  classical
  obtain ⟨hcard, h0, hran, -, ho⟩ := radau_roots (k := k) hk ht hw
  set S := radau t w k with hS
  have hr := (S.orderEmbOfFin hcard).strictMono
  have himg : Finset.univ.image (S.orderEmbOfFin hcard) = S := Finset.image_orderEmbOfFin_univ S hcard
  refine ⟨S.orderEmbOfFin hcard, fun i => lam Finset.univ t w S (S.orderEmbOfFin hcard i), hr, ?_, fun i => ?_, fun x => ?_, ?_⟩
  · refine le_antisymm ?_ (hran _ (Finset.orderEmbOfFin_mem S hcard 0)).1
    rw [← himg] at h0
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h0
    rw [← hi]
    exact hr.monotone (Fin.zero_le i)
  · refine lam_pos ht.injective (fun j _ => hw j) ?_ hcard ho (Finset.orderEmbOfFin_mem S hcard i)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · exact (Finset.ext_iff.1 himg x).symm.trans (Finset.mem_image.trans ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, Finset.mem_univ i, h⟩⟩)
  · unfold point
    rw [momentRows_mul, momentRows_mul]
    ext a I
    simp only [Matrix.of_apply]
    have ha := a.2
    have hI := I.2
    have h1 := quadrature hcard ho (p := X ^ ((a : ℕ) + (I : ℕ))) (by rw [natDegree_X_pow]; omega)
    simp only [eval_pow, eval_X] at h1
    rw [h1]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image fun i _ j _ h => hr.injective h, himg]

/-- **The hypotheses hold together**: the nodes `0, 1, 2` with weights `1`, at `k = 1`. The roots are `0` and `5/3`, so no later node is a root, and `5/3` is between `1` and `2`. -/
theorem word_met : ∃ t w : Fin (1 + 2) → ℝ, StrictMono t ∧ (∀ j, 0 < w j) ∧ (∀ j, j ≠ 0 → t j ∉ radau t w 1) ∧ (5 / 3 : ℝ) ∈ radau t w 1 := by
  have ht : StrictMono (![0, 1, 2] : Fin (1 + 2) → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hw : ∀ j, 0 < (![1, 1, 1] : Fin (1 + 2) → ℝ) j := fun j => by fin_cases j <;> simp
  have hb : ∀ x : ℝ, bracketTwo (point ![0, 1, 2] ![1, 1, 1] 1 2) (nodeCurve ![0, 1, 2] (1 + 2) 0) (pt (1 + 2) x) = x * (5 - 3 * x) := fun x => by
    have r1 : point ![0, 1, 2] ![1, 1, 1] 1 2 0 = (![3, 3, 5] : Fin 3 → ℝ) := by
      unfold point
      rw [momentRows_mul]
      funext I
      fin_cases I <;> simp [Fin.sum_univ_three] <;> norm_num
    have r2 : nodeCurve ![0, 1, 2] (1 + 2) 0 = (![1, 0, 0] : Fin 3 → ℝ) := by
      funext I
      fin_cases I <;> simp [nodeCurve]
    have r3 : pt (1 + 2) x = (![1, x, x ^ 2] : Fin 3 → ℝ) := by
      funext I
      fin_cases I <;> simp [pt]
    rw [bracketTwo_one, r1, r2, r3, Matrix.det_fin_three]
    simp
    ring
  refine ⟨![0, 1, 2], ![1, 1, 1], ht, hw, fun j hj h => ?_, ?_⟩
  · rw [mem_radau le_rfl ht hw, hb] at h
    fin_cases j
    · exact hj rfl
    · norm_num at h
    · norm_num at h
  · rw [mem_radau le_rfl ht hw, hb]
    norm_num

/-! ## 6. The blocks -/

section Blocks

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (M : ∀ ψ : Spectral.Character F, Spectral.Model ψ) {x₀ : ℝ} {g : ℝ → ℝ}

/-- The ordinates of the zeros `y`. -/
abbrev ords {n : ℕ} (y : Fin n → artinIdx M) (j : Fin n) : ℝ := artinOrd M (y j)

/-- Their weights for the window `g`. -/
abbrev wts (g : ℝ → ℝ) {n : ℕ} (y : Fin n → artinIdx M) (j : Fin n) : ℝ := blockWeight M g (y j)

/-- **`m = 2`: zeros of L-functions in increasing order have exactly `k` flips**, for every window that sees at least `k` of them, wherever no bracket of the sequence is zero. -/
theorem block_flips_two (hg : IsWindow x₀ g) (hk : k ≤ K) (y : Fin (K + 2) → artinIdx M) (hy : StrictMono (ords M y))
    (hw : ∃ e : Fin k → Fin (K + 2), StrictMono e ∧ ∀ i, 0 < wts M g y (e i))
    (hnz : ∀ j ≤ K, bracketTwo (point (ords M y) (wts M g y) k 2) (nodeCurve (ords M y) (k + 2) 0) (rowN (nodeCurve (ords M y) (k + 2)) (j + 1)) ≠ 0) :
    nflips (fun j => bracketTwo (point (ords M y) (wts M g y) k 2) (nodeCurve (ords M y) (k + 2) 0) (rowN (nodeCurve (ords M y) (k + 2)) (j + 1))) K = k :=
  nodes_flips_two hk hy (fun j => blockWeight_nonneg M hg (y j)) hw hnz

/-- **`m = 4`, the physical case**, the same. -/
theorem block_flips_four (hg : IsWindow x₀ g) (hk : k ≤ K) (y : Fin (K + 4) → artinIdx M) (hy : StrictMono (ords M y))
    (hw : ∃ e : Fin k → Fin (K + 4), StrictMono e ∧ ∀ i, 0 < wts M g y (e i))
    (hnz : ∀ j ≤ K, bracketFour (point (ords M y) (wts M g y) k 4) (rowN (nodeCurve (ords M y) (k + 4)) 0) (rowN (nodeCurve (ords M y) (k + 4)) 1)
      (rowN (nodeCurve (ords M y) (k + 4)) 2) (rowN (nodeCurve (ords M y) (k + 4)) (j + 3)) ≠ 0) :
    nflips (fun j => bracketFour (point (ords M y) (wts M g y) k 4) (rowN (nodeCurve (ords M y) (k + 4)) 0) (rowN (nodeCurve (ords M y) (k + 4)) 1)
      (rowN (nodeCurve (ords M y) (k + 4)) 2) (rowN (nodeCurve (ords M y) (k + 4)) (j + 3))) K = k :=
  nodes_flips_four hk hy (fun j => blockWeight_nonneg M hg (y j)) hw hnz

/-- **The `k + 1` roots of a block**, with no condition on the brackets: real, different, the first zero among them, all below the last zero, and with a zero of the piece strictly between any two. -/
theorem block_roots (hk : k ≤ K) (y : Fin (K + 2) → artinIdx M) (hy : StrictMono (ords M y)) (hw : ∀ j, 0 < wts M g y j) :
    (radau (ords M y) (wts M g y) k).card = k + 1 ∧ artinOrd M (y 0) ∈ radau (ords M y) (wts M g y) k ∧
      (∀ x ∈ radau (ords M y) (wts M g y) k, artinOrd M (y 0) ≤ x ∧ x < artinOrd M (y (Fin.last (K + 1)))) ∧
      ∀ r ∈ radau (ords M y) (wts M g y) k, ∀ r' ∈ radau (ords M y) (wts M g y) k, r < r' → ∃ j, r < artinOrd M (y j) ∧ artinOrd M (y j) < r' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := radau_roots hk hy hw
  exact ⟨h1, h2, h3, h4⟩

/-- **The word of a block**: `k` ones, and a one at `j` exactly when a root lies between the zeros `j + 1` and `j + 2`. -/
theorem block_word (hk : k ≤ K) (y : Fin (K + 2) → artinIdx M) (hy : StrictMono (ords M y)) (hw : ∀ j, 0 < wts M g y j)
    (hnz : ∀ j, j ≠ 0 → artinOrd M (y j) ∉ radau (ords M y) (wts M g y) k) :
    (word (seq (ords M y) (wts M g y) k) K).card = k ∧ ∀ (j : ℕ) (hj : j < K), j ∈ word (seq (ords M y) (wts M g y) k) K ↔
      ∃ x ∈ radau (ords M y) (wts M g y) k, artinOrd M (y ⟨j + 1, by omega⟩) < x ∧ x < artinOrd M (y ⟨j + 2, by omega⟩) := by
  obtain ⟨h1, h2⟩ := word_reads hk hy hw hnz
  exact ⟨h1, fun j hj => (h2 j hj).1⟩

/-- **`k + 1` nodes make the same point of the amplituhedron as all the zeros of the piece.** -/
theorem block_same_point (hk : k ≤ K) (y : Fin (K + 2) → artinIdx M) (hy : StrictMono (ords M y)) (hw : ∀ j, 0 < wts M g y j) :
    ∃ r v : Fin (k + 1) → ℝ, StrictMono r ∧ r 0 = artinOrd M (y 0) ∧ (∀ i, 0 < v i) ∧ (∀ x, x ∈ radau (ords M y) (wts M g y) k ↔ ∃ i, r i = x) ∧
      point r v k 2 = point (ords M y) (wts M g y) k 2 :=
  same_point hk hy hw

end Blocks

end RH.ArkaniHamedJoin

#print axioms RH.ArkaniHamedJoin.nodes_flips_two
#print axioms RH.ArkaniHamedJoin.nodes_flips_four
#print axioms RH.ArkaniHamedJoin.linePoly_orth
#print axioms RH.ArkaniHamedJoin.radau_roots
#print axioms RH.ArkaniHamedJoin.word_reads
#print axioms RH.ArkaniHamedJoin.same_point
#print axioms RH.ArkaniHamedJoin.word_met
#print axioms RH.ArkaniHamedJoin.block_flips_two
#print axioms RH.ArkaniHamedJoin.block_flips_four
#print axioms RH.ArkaniHamedJoin.block_roots
#print axioms RH.ArkaniHamedJoin.block_word
#print axioms RH.ArkaniHamedJoin.block_same_point
