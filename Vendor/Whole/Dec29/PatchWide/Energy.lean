import Vendor.Whole.Dec25.PatchGap.FourLinks

/-!
# The energy of a plaquette function with no one-link part, and the loss of four links again

Tom, 2026-12-29: "Raise 2/5".

`RH.PatchGap.Reads` has the closed spaces `V A` of the functions that read only the links `A` of a plaquette and the projections `Q A` on them. `PairCor c ε c₂` bounds the correlation of two links with the other two held, one held, none held.

* **`energy`**: a function `h` orthogonal to every function of one link has `∑ ‖h − Q_{i^c} h‖² ≥ (4 − U) ‖h‖²`, `U² = (1 + 3c) U + 2 (1 − c)(1 + 4ε + c₁)`. With no coupling `U = 2` and the energy is `2`, which is its value. `RH.PatchGap.Reads.pair_sum` gave
  `(1 − c)(5 − 4ε − c₁)/3`, at most `5/3`. The proof squares the sum of the four projections: two of them overlap only on the functions of the two links they share, up to `c`.
* **`four_links`**: with `c = 0.145`, `ε = 0.063`, `c₂ = 0.0314` the loss of a plaquette is `0.176`. The argument is that of `RH.PatchGap.Reads.four_links` with `energy` in place of `pair_sum`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchWide

open Finset RH.PatchGap RH.PatchGap.Reads
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {R : Reads (Fin 4) E} {c ε c₂ : ℝ}

/-- The two-link means of a function orthogonal to the functions of one link. The proof is in `RH.PatchGap.Reads.pair_sum`. -/
theorem pairs_le (H : R.PairCor c ε c₂) (hc : 0 ≤ c) (hε : 0 ≤ ε) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁' : ε ^ 2 + c ^ 2 ≤ c₁ ^ 2) {h : E} (hh : ∀ i, R.Q {i} h = 0) :
    ∑ e, ‖R.Q (prs e) h‖ ^ 2 ≤ (1 + 4 * ε + c₁) * ‖h‖ ^ 2 := by
  refine six_sum (fun e => R.Q (prs e) h) h (by positivity) (fun e => R.inner_Q _ _) (s := gram ε c₁)
    (fun e f => by unfold gram; split_ifs <;> positivity)
    (fun e f => by unfold gram; simp only [eq_comm (a := e), disjoint_comm (a := prs e)]) (fun e f => ?_) fun e => (gram_row e).le
  unfold gram
  split_ifs with h1 h2
  · subst h1; rw [real_inner_self_eq_norm_sq]; linarith [sq (‖R.Q (prs e) h‖)]
  · obtain ⟨k, l, i, j, hlk, hik, hil, hjk, hjl, hij, e1, e2⟩ := apart e f h1 h2
    rw [e1, e2]
    set g := R.Q (insert l {k}) h with hgdef
    have hg0 : R.Q {k} g = 0 := by rw [hgdef, R.Q_Q (subset_insert _ _), hh]
    have s1 := chain_step H (A := {k}) (i := l) (j := i) (Ne.symm hil) (by simpa using hlk) (by simpa using hik)
      (by simpa [kap] using hε) (u := g) (R.Q_mem _ _)
    have s2 := chain_step H (A := insert i {k}) (i := l) (j := j) (Ne.symm hjl) (by simp [hlk, Ne.symm hil])
      (by simp [hjk, Ne.symm hij]) (by rw [card_insert_of_notMem (by simpa using hik)]; simpa [kap] using hc) (u := g)
      (R.mono (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; tauto) (R.Q_mem _ _))
    rw [hg0] at s1
    rw [card_insert_of_notMem (by simpa using hik)] at s2
    simp only [kap, card_singleton, norm_zero] at s1 s2
    norm_num at s1 s2
    have s3 : ‖R.Q (insert j (insert i {k})) g‖ ≤ c₁ * ‖g‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hc₁' (sq_nonneg ‖g‖)]
    have hm : R.Q {i, j} h ∈ R.V (insert j (insert i {k})) :=
      R.mono (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; tauto) (R.Q_mem _ _)
    rw [← R.inner_Q_mem g hm, ← mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right s3 (norm_nonneg _))
  · obtain ⟨k, i, j, hij, hik, hjk, e1, e2⟩ := share e f h1 h2
    rw [e1, e2]
    have := H {k} i j hij (by simpa using hik) (by simpa using hjk) _ (R.Q_mem (insert i {k}) h) _ (R.Q_mem (insert j {k}) h)
      (by rw [R.Q_Q (subset_insert _ _), hh])
    simp only [kap, card_singleton] at this
    norm_num at this
    exact (le_abs_self _).trans this

/-- **Two of the four projections overlap on what they share.** -/
theorem overlap (H : R.PairCor c ε c₂) (hc : 0 ≤ c) (h : E) {i j : Fin 4} {A : Finset (Fin 4)} (hij : i ≠ j) (hi : i ∉ A) (hj : j ∉ A) (hA : A.card = 2) (e1 : univ.erase i = insert j A) (e2 : univ.erase j = insert i A) :
    ⟪R.Q (univ.erase i) h, R.Q (univ.erase j) h⟫_ℝ ≤ (1 - c) * ‖R.Q A h‖ ^ 2 + c / 2 * (‖R.Q (univ.erase i) h‖ ^ 2 + ‖R.Q (univ.erase j) h‖ ^ 2) := by
  rw [e1, e2]
  set x := R.Q (insert j A) h with hx
  set y := R.Q (insert i A) h with hy
  set q := R.Q A h with hq
  have qx : R.Q A x = q := R.Q_Q (subset_insert _ _) h
  have qy : R.Q A y = q := R.Q_Q (subset_insert _ _) h
  have qq : R.Q A q = q := R.Q_of_mem (R.Q_mem A h)
  have ux : R.Q A (x - q) = 0 := by rw [map_sub, qx, qq, sub_self]
  have uy : R.Q A (y - q) = 0 := by rw [map_sub, qy, qq, sub_self]
  have mx : x - q ∈ R.V (insert j A) := sub_mem (R.Q_mem _ h) (R.mono (subset_insert _ _) (R.Q_mem A h))
  have my : y - q ∈ R.V (insert i A) := sub_mem (R.Q_mem _ h) (R.mono (subset_insert _ _) (R.Q_mem A h))
  have h1 := H A j i hij.symm hj hi _ mx _ my ux
  rw [hA] at h1
  simp only [kap] at h1
  norm_num at h1
  have nx : ‖x - q‖ ^ 2 = ‖x‖ ^ 2 - ‖q‖ ^ 2 := by have := R.norm_sub_Q A x; rwa [qx] at this
  have ny : ‖y - q‖ ^ 2 = ‖y‖ ^ 2 - ‖q‖ ^ 2 := by have := R.norm_sub_Q A y; rwa [qy] at this
  have o1 : ⟪x - q, q⟫_ℝ = 0 := by rw [hq, ← R.Q_symm, ux, inner_zero_left]
  have o2 : ⟪q, y - q⟫_ℝ = 0 := by rw [real_inner_comm, hq, ← R.Q_symm, uy, inner_zero_left]
  have e3 : ⟪x, y⟫_ℝ = ‖q‖ ^ 2 + ⟪x - q, y - q⟫_ℝ := by
    have e4 : ⟪x, y⟫_ℝ = ⟪(x - q) + q, (y - q) + q⟫_ℝ := by rw [sub_add_cancel, sub_add_cancel]
    rw [e4, inner_add_left, inner_add_right, inner_add_right, o1, o2, real_inner_self_eq_norm_sq]; ring
  have h2 : c * (‖x - q‖ * ‖y - q‖) ≤ c * ((‖x - q‖ ^ 2 + ‖y - q‖ ^ 2) / 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x - q‖ - ‖y - q‖)]) hc
  rw [nx, ny] at h2
  have h3 := le_abs_self ⟪x - q, y - q⟫_ℝ
  rw [e3]
  linarith

theorem root_bound {X n U B C : ℝ} (hn : 0 ≤ n) (hU : B * U + C ≤ U ^ 2) (hB : B ≤ U) (h : X ^ 2 ≤ (B * X + C * n) * n) (hU0 : 0 ≤ U := by positivity) : X ≤ U * n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ X = U * n + t := ⟨X - U * n, sub_pos.2 hcon, by ring⟩
  have a1 : 0 ≤ (U ^ 2 - (B * U + C)) * n ^ 2 := mul_nonneg (by linarith) (sq_nonneg n)
  have a2 : 0 ≤ (2 * U - B) * (n * t) := mul_nonneg (by linarith) (mul_nonneg hn ht.le)
  have a3 : 0 < t * t := mul_pos ht ht
  linarith [show (U * n + t) ^ 2 - (B * (U * n + t) + C * n) * n = (U ^ 2 - (B * U + C)) * n ^ 2 + (2 * U - B) * (n * t) + t * t by ring]

/-- **The energy of a function orthogonal to the functions of one link.** -/
theorem energy (H : R.PairCor c ε c₂) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hε : 0 ≤ ε) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁' : ε ^ 2 + c ^ 2 ≤ c₁ ^ 2) {h : E} (hh : ∀ i, R.Q {i} h = 0)
    {U : ℝ} (hU : (1 + 3 * c) * U + 2 * (1 - c) * (1 + 4 * ε + c₁) ≤ U ^ 2) (hU1 : 1 + 3 * c ≤ U) : (4 - U) * ‖h‖ ^ 2 ≤ ∑ i, ‖h - R.Q (univ.erase i) h‖ ^ 2 := by
  have hg := pairs_le H hc hε hc₁ hc₁' hh
  have p01 := overlap H hc h (i := 0) (j := 1) (A := {2, 3}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p23 := overlap H hc h (i := 2) (j := 3) (A := {0, 1}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p02 := overlap H hc h (i := 0) (j := 2) (A := {1, 3}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p13 := overlap H hc h (i := 1) (j := 3) (A := {0, 2}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p03 := overlap H hc h (i := 0) (j := 3) (A := {1, 2}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p12 := overlap H hc h (i := 1) (j := 2) (A := {0, 3}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [Fin.sum_univ_six, prs] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  simp only [R.norm_sub_Q, Fin.sum_univ_four]
  have i0 := R.inner_Q (univ.erase 0) h; have i1 := R.inner_Q (univ.erase 1) h; have i2 := R.inner_Q (univ.erase 2) h; have i3 := R.inner_Q (univ.erase 3) h
  set x0 := R.Q (univ.erase 0) h
  set x1 := R.Q (univ.erase 1) h
  set x2 := R.Q (univ.erase 2) h
  set x3 := R.Q (univ.erase 3) h
  set X := ‖x0‖ ^ 2 + ‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖x3‖ ^ 2 with hX
  set n := ‖h‖ ^ 2 with hn
  have hn0 : 0 ≤ n := sq_nonneg _
  have hX0 : 0 ≤ X := by positivity
  set g := 1 + 4 * ε + c₁ with hgd
  have s1 : ⟪x0 + x1 + x2 + x3, h⟫_ℝ = X := by rw [inner_add_left, inner_add_left, inner_add_left, i0, i1, i2, i3]
  have s2 : ‖x0 + x1 + x2 + x3‖ ^ 2 ≤ (1 + 3 * c) * X + 2 * (1 - c) * (g * n) := by
    have e : ‖x0 + x1 + x2 + x3‖ ^ 2 = X + 2 * (⟪x0, x1⟫_ℝ + ⟪x0, x2⟫_ℝ + ⟪x0, x3⟫_ℝ + ⟪x1, x2⟫_ℝ + ⟪x1, x3⟫_ℝ + ⟪x2, x3⟫_ℝ) := by
      rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_add_left, inner_add_left, hX]; ring
    have hg' := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1 - c)
    rw [e]
    linarith
  have s3 : X ^ 2 ≤ ((1 + 3 * c) * X + 2 * (1 - c) * (g * n)) * n := by
    have h1 := abs_real_inner_le_norm (x0 + x1 + x2 + x3) h
    rw [s1] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right s2 hn0)
  have s4 : X ≤ U * n := root_bound hn0 (B := 1 + 3 * c) (C := 2 * (1 - c) * g) (by linarith) hU1 (s3.trans (le_of_eq (by ring))) (by linarith)
  linarith

/-- The inequality for `∑ g_i + h`, `g_i` a centred function of the link `i` and `h` orthogonal to the functions of one link. -/
theorem four_core (H : R.PairCor (145 / 1000) (63 / 1000) (314 / 10000)) (g : Fin 4 → E) (hg : ∀ i, g i ∈ R.V {i})
    (h0 : ∀ i, R.Q ∅ (g i) = 0) {h : E} (hh : ∀ i, R.Q {i} h = 0) :
    824 / 1000 * ‖∑ i, g i + h‖ ^ 2 ≤ ∑ i, ‖(∑ i, g i + h) - R.Q (univ.erase i) (∑ i, g i + h)‖ ^ 2 := by
  set r : Fin 4 → ℝ := fun i => ‖g i‖ with hr
  set w : Fin 4 → E := fun i => R.Q (univ.erase i) (g i) with hw
  have hgh : ∀ i, ⟪g i, h⟫_ℝ = 0 := fun i => by
    rw [← R.Q_of_mem (hg i), R.Q_symm, hh, inner_zero_right]
  have sub : ∀ i j : Fin 4, i ≠ j → ({j} : Finset (Fin 4)) ⊆ univ.erase i := fun i j hij => by
    intro a ha
    rw [mem_singleton] at ha
    rw [ha]; exact mem_erase.2 ⟨hij.symm, mem_univ _⟩
  have hexp : ∀ i, (∑ j, g j + h) - R.Q (univ.erase i) (∑ j, g j + h) = (g i - w i) + (h - R.Q (univ.erase i) h) := fun i => by
    have e1 : ∀ j ∈ univ.erase i, R.Q (univ.erase i) (g j) = g j := fun j hj =>
      R.Q_of_mem (R.mono (sub i j (mem_erase.1 hj).1.symm) (hg j))
    have e2 : ∑ j, g j = g i + ∑ j ∈ univ.erase i, g j := (add_sum_erase _ _ (mem_univ i)).symm
    rw [e2, map_add, map_add, map_sum, sum_congr rfl e1]
    simp only [hw]; abel
  have hterm : ∀ i, ‖(∑ j, g j + h) - R.Q (univ.erase i) (∑ j, g j + h)‖ ^ 2 =
      r i ^ 2 - ‖w i‖ ^ 2 - 2 * ⟪w i, h⟫_ℝ + ‖h - R.Q (univ.erase i) h‖ ^ 2 := fun i => by
    rw [hexp, norm_add_sq_real, R.norm_sub_Q (univ.erase i) (g i)]
    have e3 : ⟪g i - w i, h - R.Q (univ.erase i) h⟫_ℝ = -⟪w i, h⟫_ℝ := by
      have e4 : ⟪g i - w i, R.Q (univ.erase i) h⟫_ℝ = 0 := by
        rw [← R.Q_symm, map_sub, hw]
        simp only
        rw [R.Q_of_mem (R.Q_mem _ (g i)), sub_self, inner_zero_left]
      rw [inner_sub_right, e4, inner_sub_left, hgh]; ring
    rw [e3]; ring
  -- the means
  have hwb : ∀ i, ‖w i‖ ^ 2 ≤ ((314 / 10000) ^ 2 + (63 / 1000) ^ 2 + (145 / 1000) ^ 2) * r i ^ 2 := fun i => by
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl, e, -⟩ := others i j hj
    have := (chain_three H (by norm_num) (by norm_num) (by norm_num) hj hik hil hjk hjl hkl (hg i) (h0 i)).2
    rw [← e] at this
    exact this
  have hwo : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ ≤ ((314 / 10000) ^ 2 + (63 / 1000) ^ 2 +
      145 / 1000 * ((314 / 10000) ^ 2 + (63 / 1000) ^ 2 + (145 / 1000) ^ 2)) * (r i * r j) := fun i j hij => by
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl, -, -, e1, e2⟩ := others i j hij
    set A : Finset (Fin 4) := {l, k} with hA
    have hA' : A = {k, l} := by rw [hA, pair_comm]
    have cA : A.card = 2 := card_pair hkl.symm
    have hiA : i ∉ A := by simp [hA, hik, hil]
    have hjA : j ∉ A := by simp [hA, hjk, hjl]
    have qi : R.Q A (w i) = R.Q A (g i) := by rw [hw]; simp only; rw [e1, R.Q_Q (subset_insert _ _)]
    have qj : R.Q A (w j) = R.Q A (g j) := by rw [hw]; simp only; rw [e2, R.Q_Q (subset_insert _ _)]
    have b1 := (chain_three H (by norm_num) (by norm_num) (by norm_num) hij.symm.symm hik hil hjk hjl hkl (hg i) (h0 i)).1
    have mi : w i ∈ R.V (insert j A) := by rw [← e1]; exact R.Q_mem _ _
    have mj : w j ∈ R.V (insert i A) := by rw [← e2]; exact R.Q_mem _ _
    -- the part read from the two common links
    have ci : ‖R.Q A (g i)‖ ^ 2 ≤ ((314 / 10000) ^ 2 + (63 / 1000) ^ 2) * r i ^ 2 := by
      rw [hA']
      obtain ⟨-, -⟩ := (⟨trivial, trivial⟩ : True ∧ True)
      exact (chain_three H (by norm_num) (by norm_num) (by norm_num) hil hik hij hkl.symm hjl.symm hjk.symm (hg i) (h0 i)).1
    have cj : ‖R.Q A (g j)‖ ^ 2 ≤ ((314 / 10000) ^ 2 + (63 / 1000) ^ 2) * r j ^ 2 := by
      rw [hA']
      exact (chain_three H (by norm_num) (by norm_num) (by norm_num) hjl hjk hij.symm hkl.symm hil.symm hik.symm (hg j) (h0 j)).1
    have p1 : ‖R.Q A (g i)‖ * ‖R.Q A (g j)‖ ≤ ((314 / 10000) ^ 2 + (63 / 1000) ^ 2) * (r i * r j) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [mul_pow]
      exact (mul_le_mul ci cj (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).trans (le_of_eq (by ring))
    have p2 : ‖w i‖ * ‖w j‖ ≤ ((314 / 10000) ^ 2 + (63 / 1000) ^ 2 + (145 / 1000) ^ 2) * (r i * r j) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [mul_pow]
      exact (mul_le_mul (hwb i) (hwb j) (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).trans (le_of_eq (by ring))
    have s1 : ⟪R.Q A (w i), w j⟫_ℝ ≤ ‖R.Q A (g i)‖ * ‖R.Q A (g j)‖ := by
      rw [← R.Q_of_mem (R.Q_mem A (w i)), R.Q_symm, qi, qj]; exact real_inner_le_norm _ _
    have s2 : ⟪w i - R.Q A (w i), w j⟫_ℝ ≤ 145 / 1000 * (‖w i‖ * ‖w j‖) := by
      have := H A j i hij.symm hjA hiA (w i - R.Q A (w i)) (sub_mem mi (R.mono (subset_insert _ _) (R.Q_mem A _))) (w j) mj
        (by rw [map_sub, R.Q_of_mem (R.Q_mem A _), sub_self])
      rw [cA] at this
      simp only [kap] at this
      norm_num at this
      refine (le_abs_self _).trans (this.trans ?_)
      have := mul_le_mul_of_nonneg_right (R.norm_sub_Q_le A (w i)) (norm_nonneg (w j))
      linarith
    have e3 : ⟪w i, w j⟫_ℝ = ⟪R.Q A (w i), w j⟫_ℝ + ⟪w i - R.Q A (w i), w j⟫_ℝ := by rw [← inner_add_left]; congr 1; abel
    rw [e3]
    linarith
  have hW := four_sq w r (by norm_num) hwb hwo
  have hG := four_sq g r (p := 1) (q := 314 / 10000) (by norm_num) (fun i => by simp [hr]) fun i j hij => by
    have := H ∅ i j hij (notMem_empty _) (notMem_empty _) (g i) (by simpa using hg i) (g j) (by simpa using hg j) (h0 i)
    simp only [kap, card_empty] at this
    norm_num at this
    exact (le_abs_self _).trans (by linarith)
  have hP := energy H (by norm_num) (by norm_num) (by norm_num) (c₁ := 1582 / 10000) (by norm_num) (by norm_num) hh (U := 24282 / 10000) (by norm_num) (by norm_num)
  have hN : ‖∑ i, g i + h‖ ^ 2 = ‖∑ i, g i‖ ^ 2 + ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, sum_inner, sum_eq_zero fun i _ => hgh i]; ring
  rw [sum_congr rfl fun i _ => hterm i, hN, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner]
  have hS : ∑ i, ‖w i‖ ^ 2 ≤ ((314 / 10000) ^ 2 + (63 / 1000) ^ 2 + (145 / 1000) ^ 2) * ∑ i, r i ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun i _ => hwb i
  have hcr := real_inner_le_norm (∑ i, w i) h
  have hS0 : 0 ≤ ∑ i, r i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set S := ∑ i, r i ^ 2
  set a := ‖∑ i, w i‖
  set b := ‖h‖
  have ha : 0 ≤ a := norm_nonneg _
  have hy : 2 * (a * b) ≤ a ^ 2 * (10000 / 7478) + 7478 / 10000 * b ^ 2 := by nlinarith [sq_nonneg (a * 10000 - 7478 * b)]
  nlinarith

/-- The defect of the inequality is continuous. -/
theorem continuous_defect (R : Reads (Fin 4) E) (h : E) : Continuous fun g : E =>
    ∑ i : Fin 4, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 - 824 / 1000 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2 := by
  have hc : ∀ A : Finset (Fin 4), Continuous fun g : E => ‖(g + h) - R.Q A (g + h)‖ ^ 2 := fun A => by
    have h1 : Continuous fun g : E => g + h := continuous_id.add continuous_const
    exact ((h1.sub ((R.Q A).continuous.comp h1)).norm).pow 2
  exact (continuous_finsetSum _ fun i _ => hc _).sub (continuous_const.mul (hc ∅))

theorem four_dense (H : R.PairCor (145 / 1000) (63 / 1000) (314 / 10000)) {g : E} (hg : g ∈ ⨆ i : Fin 4, R.V {i}) {h : E}
    (hh : ∀ i, R.Q {i} h = 0) :
    824 / 1000 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2 ≤ ∑ i, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 := by
  obtain ⟨v, hv, hvg⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hg
  have hsum : ∑ i, v i = g := by
    rw [← hvg]
    exact (Finsupp.sum_fintype v (fun _ x => x) fun _ => rfl).symm
  have hh0 : R.Q ∅ h = 0 := by rw [← R.Q_Q (empty_subset {0}), hh, map_zero]
  set y : E := ∑ i, (v i - R.Q ∅ (v i)) + h with hy
  have e : (g + h) - R.Q ∅ (g + h) = y := by
    rw [hy, map_add, hh0, ← hsum, map_sum, sum_sub_distrib]; abel
  have e' : ∀ i, (g + h) - R.Q (univ.erase i) (g + h) = y - R.Q (univ.erase i) y := fun i => by
    rw [← e, map_sub, R.Q_of_mem (R.mono (empty_subset _) (R.Q_mem ∅ (g + h)))]; abel
  have hs : ∑ i, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 = ∑ i, ‖y - R.Q (univ.erase i) y‖ ^ 2 :=
    sum_congr rfl fun i _ => by rw [e' i]
  rw [e, hs]
  exact four_core H (fun i => v i - R.Q ∅ (v i)) (fun i => sub_mem (hv i) (R.mono (empty_subset _) (R.Q_mem ∅ _)))
    (fun i => by rw [map_sub, R.Q_of_mem (R.Q_mem ∅ _), sub_self]) hh

/-- **The loss of four links from the correlations of two.** -/
theorem four_links (H : R.PairCor (145 / 1000) (63 / 1000) (314 / 10000)) (x : E) :
    824 / 1000 * ‖x - R.Q ∅ x‖ ^ 2 ≤ ∑ i, ‖x - R.Q (univ.erase i) x‖ ^ 2 := by
  set W : Submodule ℝ E := ⨆ i : Fin 4, R.V {i} with hW
  set P := W.topologicalClosure with hP
  have : CompleteSpace P := (W.isClosed_topologicalClosure).completeSpace_coe
  set h := x - P.starProjection x with hh
  have hh0 : ∀ i, R.Q {i} h = 0 := fun i => by
    refine ((R.V {i}).starProjection_apply_eq_zero_iff).2 ?_
    have h1 : h ∈ Pᗮ := P.sub_starProjection_mem_orthogonal x
    exact Submodule.orthogonal_le ((le_iSup (fun i : Fin 4 => R.V {i}) i).trans W.le_topologicalClosure) h1
  have hcl := isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_defect R h)
  have hmem : P.starProjection x ∈ closure (W : Set E) := P.starProjection_apply_mem x
  have hsub : (W : Set E) ⊆ {g : E | (0 : ℝ) ≤ ∑ i : Fin 4, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 -
      824 / 1000 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2} := fun g hg => sub_nonneg.2 (four_dense H hg hh0)
  have h2 := closure_minimal hsub hcl hmem
  have e : P.starProjection x + h = x := by rw [hh]; abel
  rw [Set.mem_ofPred_eq, e] at h2
  linarith

end RH.PatchWide

end

#print axioms RH.PatchWide.energy
#print axioms RH.PatchWide.four_links
