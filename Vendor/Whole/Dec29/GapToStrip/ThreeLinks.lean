import Vendor.Whole.Dec29.PatchWide.Energy

/-!
# The loss of three links of a plaquette, the fourth held

A region cut out of the lattice leaves plaquettes with some links held. With one held, three are live. Two of them have the correlation `c = 0.145` with the third held and `ε = 0.063` with it averaged (`RH.PatchWide.cor_held`, `cor_one`).

* **`three_links`**: `0.824 ‖x − Q_∅ x‖² ≤ Σ ‖x − Q_{i^c} x‖²`: the loss is at most `0.176`, the same as for four live links (`RH.PatchWide.four_links`).

The proof is that of the four links: a sum of functions of one link, and a rest `h` orthogonal to them. For the rest the three two-link means overlap only through one common link, so their squares add up to at most `(1 + 2c) ‖h‖²`. The last quadratic form is close: `0.1607` against `0.1672`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GapToStrip

open Finset RH.PatchGap RH.PatchGap.Reads
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {R : Reads (Fin 3) E}

/-- The correlations of two of three links: `0.145` with the third held, `0.063` with it averaged. -/
abbrev Cor3 (R : Reads (Fin 3) E) : Prop := R.PairCor (145 / 1000) (145 / 1000) (63 / 1000)

theorem others3 : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ univ.erase i = insert j {k} ∧ univ.erase j = insert i {k} := by decide +kernel

theorem three_sq (a : Fin 3 → E) (r : Fin 3 → ℝ) {p q : ℝ} (hq : 0 ≤ q) (hd : ∀ i, ‖a i‖ ^ 2 ≤ p * r i ^ 2) (ho : ∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ ≤ q * (r i * r j)) : ‖∑ i, a i‖ ^ 2 ≤ (p + 2 * q) * ∑ i, r i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [Fin.sum_univ_three, inner_add_right, real_inner_self_eq_norm_sq]
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2
  have o01 := ho 0 1 (by decide); have o02 := ho 0 2 (by decide)
  have o10 := ho 1 0 (by decide); have o12 := ho 1 2 (by decide)
  have o20 := ho 2 0 (by decide); have o21 := ho 2 1 (by decide)
  have t : ∀ x y : ℝ, q * (x * y) ≤ q * ((x ^ 2 + y ^ 2) / 2) := fun x y => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - y)]) hq
  have t01 := t (r 0) (r 1); have t02 := t (r 0) (r 2); have t12 := t (r 1) (r 2)
  linarith

/-- A function of one link, its mean given one and given both others. -/
theorem chain_two (H : Cor3 R) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {g : E} (hg : g ∈ R.V {i}) (h0 : R.Q ∅ g = 0) :
    ‖R.Q {k} g‖ ^ 2 ≤ (63 / 1000) ^ 2 * ‖g‖ ^ 2 ∧ ‖R.Q {j, k} g‖ ^ 2 ≤ ((63 / 1000) ^ 2 + (145 / 1000) ^ 2) * ‖g‖ ^ 2 := by
  have m : ∀ A : Finset (Fin 3), g ∈ R.V (insert i A) := fun A => R.mono (by intro a ha; rw [mem_singleton] at ha; rw [ha]; exact mem_insert_self _ _) hg
  have c1 : ({k} : Finset (Fin 3)).card = 1 := card_singleton k
  have s1 := chain_step H (A := ∅) hik (notMem_empty i) (notMem_empty k) (by norm_num [kap]) (m ∅)
  have s2 := chain_step H (A := {k}) hij (by simpa using hik) (by simpa using hjk) (by rw [c1]; norm_num [kap]) (m {k})
  rw [c1] at s2
  rw [h0, card_empty, LawfulSingleton.insert_empty_eq] at s1
  simp only [kap, norm_zero] at s1 s2
  norm_num at s1 s2
  constructor <;> norm_num <;> linarith

/-- **The rest**: a function orthogonal to the functions of one link. -/
theorem rest_three (H : Cor3 R) {h : E} (hh : ∀ i, R.Q {i} h = 0) : 171 / 100 * ‖h‖ ^ 2 ≤ ∑ i, ‖h - R.Q (univ.erase i) h‖ ^ 2 := by
  set a : Fin 3 → E := fun i => R.Q (univ.erase i) h with ha
  have h2 := three_sq a (fun i => ‖a i‖) (p := 1) (q := 145 / 1000) (by norm_num) (fun i => by simp) fun i j hij => by
    obtain ⟨k, hik, hjk, e1, e2⟩ := others3 i j hij
    have := H {k} j i hij.symm (by simpa using hjk) (by simpa using hik) _ (R.Q_mem (insert j {k}) h) _ (R.Q_mem (insert i {k}) h) (by rw [R.Q_Q (subset_insert _ _), hh])
    simp only [kap, card_singleton] at this
    norm_num at this
    simp only [ha]
    rw [e1, e2]
    exact (le_abs_self _).trans (this.trans_eq (by norm_num))
  set T := ∑ i, ‖a i‖ ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : T = ⟪∑ i, a i, h⟫_ℝ := by rw [sum_inner]; exact sum_congr rfl fun i _ => (R.inner_Q _ _).symm
  have h3 : T ^ 2 ≤ ‖∑ i, a i‖ ^ 2 * ‖h‖ ^ 2 := by
    conv_lhs => rw [h1]
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h4 : T ≤ 129 / 100 * ‖h‖ ^ 2 := by
    rcases hT0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : T * T ≤ T * (129 / 100 * ‖h‖ ^ 2) := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖h‖)]
      exact le_of_mul_le_mul_left this h0
  have e : ∑ i, ‖h - R.Q (univ.erase i) h‖ ^ 2 = 3 * ‖h‖ ^ 2 - T := by
    rw [sum_congr rfl fun i _ => R.norm_sub_Q (univ.erase i) h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num [hT, ha]
  rw [e]; linarith

theorem three_core (H : Cor3 R) (g : Fin 3 → E) (hg : ∀ i, g i ∈ R.V {i}) (h0 : ∀ i, R.Q ∅ (g i) = 0) {h : E} (hh : ∀ i, R.Q {i} h = 0) :
    824 / 1000 * ‖∑ i, g i + h‖ ^ 2 ≤ ∑ i, ‖(∑ i, g i + h) - R.Q (univ.erase i) (∑ i, g i + h)‖ ^ 2 := by
  set r : Fin 3 → ℝ := fun i => ‖g i‖ with hr
  set w : Fin 3 → E := fun i => R.Q (univ.erase i) (g i) with hw
  have hgh : ∀ i, ⟪g i, h⟫_ℝ = 0 := fun i => by rw [← R.Q_of_mem (hg i), R.Q_symm, hh, inner_zero_right]
  have sub : ∀ i j : Fin 3, i ≠ j → ({j} : Finset (Fin 3)) ⊆ univ.erase i := fun i j hij => by
    intro a ha
    rw [mem_singleton] at ha
    rw [ha]; exact mem_erase.2 ⟨hij.symm, mem_univ _⟩
  have hexp : ∀ i, (∑ j, g j + h) - R.Q (univ.erase i) (∑ j, g j + h) = (g i - w i) + (h - R.Q (univ.erase i) h) := fun i => by
    have e1 : ∀ j ∈ univ.erase i, R.Q (univ.erase i) (g j) = g j := fun j hj => R.Q_of_mem (R.mono (sub i j (mem_erase.1 hj).1.symm) (hg j))
    have e2 : ∑ j, g j = g i + ∑ j ∈ univ.erase i, g j := (add_sum_erase _ _ (mem_univ i)).symm
    rw [e2, map_add, map_add, map_sum, sum_congr rfl e1]
    simp only [hw]; abel
  have hterm : ∀ i, ‖(∑ j, g j + h) - R.Q (univ.erase i) (∑ j, g j + h)‖ ^ 2 = r i ^ 2 - ‖w i‖ ^ 2 - 2 * ⟪w i, h⟫_ℝ + ‖h - R.Q (univ.erase i) h‖ ^ 2 := fun i => by
    rw [hexp, norm_add_sq_real, R.norm_sub_Q (univ.erase i) (g i)]
    have e3 : ⟪g i - w i, h - R.Q (univ.erase i) h⟫_ℝ = -⟪w i, h⟫_ℝ := by
      have e4 : ⟪g i - w i, R.Q (univ.erase i) h⟫_ℝ = 0 := by
        rw [← R.Q_symm, map_sub, hw]
        simp only
        rw [R.Q_of_mem (R.Q_mem _ (g i)), sub_self, inner_zero_left]
      rw [inner_sub_right, e4, inner_sub_left, hgh]; ring
    rw [e3]; ring
  have hwb : ∀ i, ‖w i‖ ^ 2 ≤ ((63 / 1000) ^ 2 + (145 / 1000) ^ 2) * r i ^ 2 := fun i => by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
    obtain ⟨k, hik, hjk, e, -⟩ := others3 i j hj
    have := (chain_two H hj hik hjk (hg i) (h0 i)).2
    simp only [hw]; rw [e]; exact this
  have hwo : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ ≤ ((63 / 1000) ^ 2 + 145 / 1000 * ((63 / 1000) ^ 2 + (145 / 1000) ^ 2)) * (r i * r j) := fun i j hij => by
    obtain ⟨k, hik, hjk, e1, e2⟩ := others3 i j hij
    have qi : R.Q {k} (w i) = R.Q {k} (g i) := by simp only [hw]; rw [e1, R.Q_Q (subset_insert _ _)]
    have qj : R.Q {k} (w j) = R.Q {k} (g j) := by simp only [hw]; rw [e2, R.Q_Q (subset_insert _ _)]
    have mi : w i ∈ R.V (insert j {k}) := by rw [← e1]; exact R.Q_mem _ _
    have mj : w j ∈ R.V (insert i {k}) := by rw [← e2]; exact R.Q_mem _ _
    have ci := (chain_two H hij hik hjk (hg i) (h0 i)).1
    have cj := (chain_two H hij.symm hjk hik (hg j) (h0 j)).1
    have p1 : ‖R.Q {k} (g i)‖ * ‖R.Q {k} (g j)‖ ≤ (63 / 1000) ^ 2 * (r i * r j) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [mul_pow]
      exact (mul_le_mul ci cj (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).trans (le_of_eq (by ring))
    have p2 : ‖w i‖ * ‖w j‖ ≤ ((63 / 1000) ^ 2 + (145 / 1000) ^ 2) * (r i * r j) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [mul_pow]
      exact (mul_le_mul (hwb i) (hwb j) (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).trans (le_of_eq (by ring))
    have s1 : ⟪R.Q {k} (w i), w j⟫_ℝ ≤ ‖R.Q {k} (g i)‖ * ‖R.Q {k} (g j)‖ := by
      rw [← R.Q_of_mem (R.Q_mem {k} (w i)), R.Q_symm, qi, qj]; exact real_inner_le_norm _ _
    have s2 : ⟪w i - R.Q {k} (w i), w j⟫_ℝ ≤ 145 / 1000 * (‖w i‖ * ‖w j‖) := by
      have := H {k} j i hij.symm (by simpa using hjk) (by simpa using hik) (w i - R.Q {k} (w i)) (sub_mem mi (R.mono (subset_insert _ _) (R.Q_mem {k} _))) (w j) mj
        (by rw [map_sub, R.Q_of_mem (R.Q_mem {k} _), sub_self])
      simp only [kap, card_singleton] at this
      norm_num at this
      refine (le_abs_self _).trans (this.trans ?_)
      have := mul_le_mul_of_nonneg_right (R.norm_sub_Q_le {k} (w i)) (norm_nonneg (w j))
      linarith
    have e3 : ⟪w i, w j⟫_ℝ = ⟪R.Q {k} (w i), w j⟫_ℝ + ⟪w i - R.Q {k} (w i), w j⟫_ℝ := by rw [← inner_add_left]; congr 1; abel
    rw [e3]
    linarith
  have hW := three_sq w r (by norm_num) hwb hwo
  have hG := three_sq g r (p := 1) (q := 63 / 1000) (by norm_num) (fun i => by simp [hr]) fun i j hij => by
    have := H ∅ i j hij (notMem_empty _) (notMem_empty _) (g i) (by simpa using hg i) (g j) (by simpa using hg j) (h0 i)
    simp only [kap, card_empty] at this
    norm_num at this
    exact (le_abs_self _).trans (by linarith)
  have hP := rest_three H hh
  have hN : ‖∑ i, g i + h‖ ^ 2 = ‖∑ i, g i‖ ^ 2 + ‖h‖ ^ 2 := by rw [norm_add_sq_real, sum_inner, sum_eq_zero fun i _ => hgh i]; ring
  rw [sum_congr rfl fun i _ => hterm i, hN, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner]
  have hS : ∑ i, ‖w i‖ ^ 2 ≤ ((63 / 1000) ^ 2 + (145 / 1000) ^ 2) * ∑ i, r i ^ 2 := by rw [mul_sum]; exact sum_le_sum fun i _ => hwb i
  have hcr := real_inner_le_norm (∑ i, w i) h
  have hS0 : 0 ≤ ∑ i, r i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set S := ∑ i, r i ^ 2
  set a := ‖∑ i, w i‖
  set b := ‖h‖
  have hy : 2 * (a * b) ≤ a ^ 2 * (1000 / 880) + 880 / 1000 * b ^ 2 := by nlinarith [sq_nonneg (a * 1000 - 880 * b)]
  nlinarith

theorem continuous_defect3 (R : Reads (Fin 3) E) (h : E) : Continuous fun g : E => ∑ i : Fin 3, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 - 824 / 1000 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2 := by
  have hc : ∀ A : Finset (Fin 3), Continuous fun g : E => ‖(g + h) - R.Q A (g + h)‖ ^ 2 := fun A => by
    have h1 : Continuous fun g : E => g + h := continuous_id.add continuous_const
    exact ((h1.sub ((R.Q A).continuous.comp h1)).norm).pow 2
  exact (continuous_finsetSum _ fun i _ => hc _).sub (continuous_const.mul (hc ∅))

theorem three_dense (H : Cor3 R) {g : E} (hg : g ∈ ⨆ i : Fin 3, R.V {i}) {h : E} (hh : ∀ i, R.Q {i} h = 0) :
    824 / 1000 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2 ≤ ∑ i, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 := by
  obtain ⟨v, hv, hvg⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hg
  have hsum : ∑ i, v i = g := by rw [← hvg]; exact (Finsupp.sum_fintype v (fun _ x => x) fun _ => rfl).symm
  have hh0 : R.Q ∅ h = 0 := by rw [← R.Q_Q (empty_subset {0}), hh, map_zero]
  set y : E := ∑ i, (v i - R.Q ∅ (v i)) + h with hy
  have e : (g + h) - R.Q ∅ (g + h) = y := by rw [hy, map_add, hh0, ← hsum, map_sum, sum_sub_distrib]; abel
  have e' : ∀ i, (g + h) - R.Q (univ.erase i) (g + h) = y - R.Q (univ.erase i) y := fun i => by
    rw [← e, map_sub, R.Q_of_mem (R.mono (empty_subset _) (R.Q_mem ∅ (g + h)))]; abel
  have hs : ∑ i, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 = ∑ i, ‖y - R.Q (univ.erase i) y‖ ^ 2 := sum_congr rfl fun i _ => by rw [e' i]
  rw [e, hs]
  exact three_core H (fun i => v i - R.Q ∅ (v i)) (fun i => sub_mem (hv i) (R.mono (empty_subset _) (R.Q_mem ∅ _))) (fun i => by rw [map_sub, R.Q_of_mem (R.Q_mem ∅ _), sub_self]) hh

/-- **The loss of three links from the correlations of two.** -/
theorem three_links (H : Cor3 R) (x : E) : 824 / 1000 * ‖x - R.Q ∅ x‖ ^ 2 ≤ ∑ i, ‖x - R.Q (univ.erase i) x‖ ^ 2 := by
  set W : Submodule ℝ E := ⨆ i : Fin 3, R.V {i} with hW
  set P := W.topologicalClosure with hP
  have : CompleteSpace P := (W.isClosed_topologicalClosure).completeSpace_coe
  set h := x - P.starProjection x with hh
  have hh0 : ∀ i, R.Q {i} h = 0 := fun i => by
    refine ((R.V {i}).starProjection_apply_eq_zero_iff).2 ?_
    have h1 : h ∈ Pᗮ := P.sub_starProjection_mem_orthogonal x
    exact Submodule.orthogonal_le ((le_iSup (fun i : Fin 3 => R.V {i}) i).trans W.le_topologicalClosure) h1
  have hcl := isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_defect3 R h)
  have hmem : P.starProjection x ∈ closure (W : Set E) := P.starProjection_apply_mem x
  have hsub : (W : Set E) ⊆ {g : E | (0 : ℝ) ≤ ∑ i : Fin 3, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 - 824 / 1000 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2} := fun g hg => sub_nonneg.2 (three_dense H hg hh0)
  have h2 := closure_minimal hsub hcl hmem
  have e : P.starProjection x + h = x := by rw [hh]; abel
  rw [Set.mem_ofPred_eq, e] at h2
  linarith

end RH.GapToStrip

end

#print axioms RH.GapToStrip.three_links
