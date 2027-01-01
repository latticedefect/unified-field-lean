import Vendor.Whole.Dec31.CascadeBoxes.TwentyNumbers

/-!
# Only in four dimensions: gravity that can wave in empty space, and one empty space

Tom, 2026-12-31: "do all of it". The box is from Emad Mostaque's CASCADE (`Derivations/FourDimensions.lean`, `uniform_only_four`), his best step. His class of equations is given by axioms on forms; here it is the two first tensors of Lovelock, by their formulas.

**In plain words.** Einstein's tensor is the first of a family that could stand on the left of an equation of gravity; the second is quadratic in the curvature. In four dimensions or fewer the second is zero for every curvature, so Einstein's equation is the only one. From five on it is not zero, and the equation with both has a second empty space, curved by itself. In three dimensions empty space has no curvature at all, so nothing can wave. Four is the only dimension from three on with waves in empty space and a single empty space.

* `gd`: the antisymmetric delta. `lov1`, `lov2`: Lovelock's first and second tensors. `lov1_eq`: the first is `−4` times Einstein's.
* **`lov2_zero`**: for `n ≤ 4` the second is zero, for every tensor. Five directions are needed and there are four.
* **`lov2_const`**: on constant curvature `K` it is `4K²` times the number of ways to choose four further directions in order: not zero from five on.
* **`second_vacuum`**: from five on `lov1 + α lov2 = 0`, `α ≠ 0`, has exactly one more constant curvature than `0`. 
* **`only_four`**: for `n ≥ 3`: waves in empty space and one empty space, iff `n = 4`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CascadeBoxes

open Finset

/-- A curvature tensor `R^{ab}_{cd}` in dimension `n`. -/
abbrev Cu (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

variable {n k : ℕ}

/-- The delta. -/
def dl (x y : Fin n) : ℝ := if x = y then 1 else 0

/-- **The antisymmetric delta**: the sign of the order in which `b` lists the directions of `a`. -/
def gd (a b : Fin k → Fin n) : ℝ := Matrix.det (Matrix.of fun i j => dl (a i) (b j))

/-- It needs as many different directions as it has places. -/
theorem gd_of_not_inj {a : Fin k → Fin n} (b : Fin k → Fin n) (h : ¬Function.Injective a) : gd a b = 0 := by
  rw [Function.not_injective_iff] at h
  obtain ⟨i, j, h1, h2⟩ := h
  exact Matrix.det_zero_of_row_eq h2 (funext fun l => by
    show dl (a i) (b l) = dl (a j) (b l)
    rw [h1])

theorem gd_self {a : Fin k → Fin n} (h : Function.Injective a) : gd a a = 1 := by
  have : (Matrix.of fun i j => dl (a i) (a j)) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j; simp [Matrix.one_apply, h.eq_iff, dl]
  rw [gd]; exact (congrArg Matrix.det this).trans Matrix.det_one

/-- A change of the order changes the sign. -/
theorem gd_perm (a b : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) : gd a (b ∘ σ) = Equiv.Perm.sign σ * gd a b := by
  have := Matrix.det_permute' σ (Matrix.of fun i j => dl (a i) (b j))
  exact this

/-- **Lovelock's first tensor.** -/
def lov1 (R : Cu n) (a b : Fin n) : ℝ := ∑ c : Fin 2 → Fin n, ∑ d : Fin 2 → Fin n, gd (Matrix.vecCons a c) (Matrix.vecCons b d) * R (c 0) (c 1) (d 0) (d 1)

/-- **Lovelock's second tensor.** -/
def lov2 (R : Cu n) (a b : Fin n) : ℝ := ∑ c : Fin 4 → Fin n, ∑ d : Fin 4 → Fin n, gd (Matrix.vecCons a c) (Matrix.vecCons b d) * (R (c 0) (c 1) (d 0) (d 1) * R (c 2) (c 3) (d 2) (d 3))

/-- **In four dimensions or fewer the second tensor is zero**, whatever the curvature. -/
theorem lov2_zero (hn : n ≤ 4) (R : Cu n) : lov2 R = 0 := by
  funext a b
  refine sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_
  rw [gd_of_not_inj _ fun h => ?_, zero_mul]
  have := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_fin] at this
  omega

/-- The curvature that is the same in all directions. -/
def con (K : ℝ) : Cu n := fun a b c d => K * (dl a c * dl b d - dl a d * dl b c)

/-- The number of ways to list `k` further directions, all different and different from `a`. -/
def ways (k : ℕ) (a : Fin n) : ℕ := (univ.filter fun c : Fin k → Fin n => Function.Injective (Matrix.vecCons a c)).card

theorem ways_pos (h : k + 1 ≤ n) (a : Fin n) : 0 < ways k a := by
  -- an injective list that begins with `a`
  obtain ⟨f⟩ : Nonempty (Fin (k + 1) ↪ Fin n) := ⟨Fin.castLEEmb h⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin (k + 1) → Fin n, g = Equiv.swap (f 0) a ∘ f := ⟨_, rfl⟩
  have gi : Function.Injective g := by rw [hg]; exact (Equiv.injective _).comp f.injective
  have g0 : g 0 = a := by rw [hg]; simp
  refine card_pos.2 ⟨Matrix.vecTail g, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  have : Matrix.vecCons a (Matrix.vecTail g) = g := by rw [← g0]; exact Matrix.cons_head_tail g
  rwa [this]

theorem gd_cons (a b : Fin n) (c : Fin k → Fin n) : gd (Matrix.vecCons a c) (Matrix.vecCons b c) = if a = b then (if Function.Injective (Matrix.vecCons a c) then 1 else 0) else 0 := by
  by_cases h : Function.Injective (Matrix.vecCons a c)
  swap
  · rw [gd_of_not_inj _ h, if_neg h, ite_self]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, if_pos h, gd_self h]
  · rw [if_neg hab]
    refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · exact if_neg hab
    · refine if_neg fun e => ?_
      have := h (a₁ := 0) (a₂ := j.succ) e
      exact absurd this (Fin.succ_ne_zero j).symm

theorem sum_gd_cons (a b : Fin n) : ∑ c : Fin k → Fin n, gd (Matrix.vecCons a c) (Matrix.vecCons b c) = if a = b then (ways k a : ℝ) else 0 := by
  simp only [gd_cons]
  by_cases h : a = b
  · simp only [if_pos h, ways, sum_boole]
  · simp only [if_neg h, sum_const_zero]

/-- The order of the further directions. -/
theorem gd_cons_perm (a b : Fin n) (c d : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) : gd (Matrix.vecCons a c) (Matrix.vecCons b (d ∘ σ)) = Equiv.Perm.sign σ * gd (Matrix.vecCons a c) (Matrix.vecCons b d) := by
  have e : (Matrix.vecCons b (d ∘ σ) : Fin (k + 1) → Fin n) = Matrix.vecCons b d ∘ (Equiv.Perm.decomposeFin.symm (0, σ)) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp
  rw [e, gd_perm]
  congr 2
  simp [Equiv.Perm.decomposeFin.symm_sign]

/-- A sum against deltas in the order `σ`. -/
theorem sum_delta (f : (Fin k → Fin n) → ℝ) (c : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) : ∑ d : Fin k → Fin n, f d * ∏ i, dl (c (σ i)) (d i) = f (c ∘ σ) := by
  rw [sum_eq_single (c ∘ σ)]
  · simp [dl]
  · intro d _ hd
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
    rw [prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi)), mul_zero]
  · simp

/-- **On constant curvature the first tensor.** -/
theorem lov1_const (K : ℝ) (a b : Fin n) : lov1 (con K) a b = 2 * K * if a = b then (ways 2 a : ℝ) else 0 := by
  rw [← sum_gd_cons, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h1 := sum_delta (fun d => gd (Matrix.vecCons a c) (Matrix.vecCons b d)) c 1
  have h2 := sum_delta (fun d => gd (Matrix.vecCons a c) (Matrix.vecCons b d)) c (Equiv.swap 0 1)
  rw [gd_cons_perm] at h1 h2
  have e : ∀ d : Fin 2 → Fin n, gd (Matrix.vecCons a c) (Matrix.vecCons b d) * con K (c 0) (c 1) (d 0) (d 1) =
      K * (gd (Matrix.vecCons a c) (Matrix.vecCons b d) * ∏ i, (dl (c ((1 : Equiv.Perm (Fin 2)) i)) (d i))) -
        K * (gd (Matrix.vecCons a c) (Matrix.vecCons b d) * ∏ i, (dl (c ((Equiv.swap (0 : Fin 2) 1) i)) (d i))) := fun d => by
    simp only [con, Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  simp only [e]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h2]
  simp [Equiv.Perm.sign_swap]; ring

/-- **On constant curvature the second tensor.** -/
theorem lov2_const (K : ℝ) (a b : Fin n) : lov2 (con K) a b = 4 * K ^ 2 * if a = b then (ways 4 a : ℝ) else 0 := by
  rw [← sum_gd_cons, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h : ∀ σ : Equiv.Perm (Fin 4), _ := fun σ => sum_delta (fun d => gd (Matrix.vecCons a c) (Matrix.vecCons b d)) c σ
  simp only [gd_cons_perm] at h
  have h1 := h 1; have h2 := h (Equiv.swap 0 1); have h3 := h (Equiv.swap 2 3); have h4 := h (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3)
  have v1 : ∀ f : Fin 4 → ℝ, ∏ i, f i = f 0 * f 1 * f 2 * f 3 := fun f => Fin.prod_univ_four f
  have e : ∀ d : Fin 4 → Fin n, gd (Matrix.vecCons a c) (Matrix.vecCons b d) * (con K (c 0) (c 1) (d 0) (d 1) * con K (c 2) (c 3) (d 2) (d 3)) =
      K ^ 2 * (gd (Matrix.vecCons a c) (Matrix.vecCons b d) * ∏ i, (dl (c ((1 : Equiv.Perm (Fin 4)) i)) (d i))) -
        K ^ 2 * (gd (Matrix.vecCons a c) (Matrix.vecCons b d) * ∏ i, (dl (c ((Equiv.swap (0 : Fin 4) 1) i)) (d i))) -
        K ^ 2 * (gd (Matrix.vecCons a c) (Matrix.vecCons b d) * ∏ i, (dl (c ((Equiv.swap (2 : Fin 4) 3) i)) (d i))) +
        K ^ 2 * (gd (Matrix.vecCons a c) (Matrix.vecCons b d) * ∏ i, (dl (c ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) i)) (d i))) := fun d => by
    have p1 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 4) 1) 1 = 0 ∧ (Equiv.swap (0 : Fin 4) 1) 2 = 2 ∧ (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    have p2 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 ∧ (Equiv.swap (2 : Fin 4) 3) 1 = 1 ∧ (Equiv.swap (2 : Fin 4) 3) 2 = 3 ∧ (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
    simp only [v1, con, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, p1, p2]; ring
  simp only [e]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, h1, h2, h3, h4]
  have s1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 := by decide
  have s2 : Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 := by decide
  rw [Equiv.Perm.sign_mul, s1, s2, Equiv.Perm.sign_one]
  push_cast; ring

/-- An equation of gravity with the strength `α` of the second tensor, in empty space. -/
def Empty (α : ℝ) (R : Cu n) : Prop := ∀ a b, lov1 R a b + α * lov2 R a b = 0

/-- **From five dimensions on there is a second empty space**, curved by itself. -/
theorem second_vacuum (hn : 5 ≤ n) {α : ℝ} (hα : α ≠ 0) : ∃ K : ℝ, K ≠ 0 ∧ Empty α (con K : Cu n) := by
  have a0 : Fin n := ⟨0, by omega⟩
  -- the numbers of ways do not depend on the direction
  have wi : ∀ (k : ℕ) (a b : Fin n), ways k a = ways k b := fun k a b => by
    refine card_bij (fun c _ => Equiv.swap a b ∘ c) (fun c hc => ?_) (fun c _ d _ h => ?_) fun c hc => ?_
    · rw [mem_filter] at hc ⊢
      have : Matrix.vecCons b (Equiv.swap a b ∘ c) = Equiv.swap a b ∘ Matrix.vecCons a c := by
        funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
      exact ⟨mem_univ _, by rw [this]; exact (Equiv.injective _).comp hc.2⟩
    · exact (Equiv.injective (Equiv.swap a b)).comp_left h
    · rw [mem_filter] at hc
      have : Matrix.vecCons a (Equiv.swap a b ∘ c) = Equiv.swap a b ∘ Matrix.vecCons b c := by
        funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
      exact ⟨Equiv.swap a b ∘ c, mem_filter.2 ⟨mem_univ _, by rw [this]; exact (Equiv.injective _).comp hc.2⟩, by funext j; simp⟩
  have p2 : (0 : ℝ) < ways 2 a0 := Nat.cast_pos.2 (ways_pos (by omega) a0)
  have p4 : (0 : ℝ) < ways 4 a0 := Nat.cast_pos.2 (ways_pos (by omega) a0)
  refine ⟨-(ways 2 a0 / (2 * α * ways 4 a0)), neg_ne_zero.2 (div_ne_zero p2.ne' (by positivity)), fun a b => ?_⟩
  rw [lov1_const, lov2_const, wi 2 a a0, wi 4 a a0]
  split_ifs
  · field_simp; ring
  · ring

/-- In four dimensions or fewer constant curvature is never empty, from three on, but for `0`. -/
theorem one_vacuum (h3 : 3 ≤ n) (h4 : n ≤ 4) {α K : ℝ} (h : Empty α (con K : Cu n)) : K = 0 := by
  have a0 : Fin n := ⟨0, by omega⟩
  have h1 := h a0 a0
  rw [lov2_zero h4, lov1_const, if_pos rfl] at h1
  have p2 : (0 : ℝ) < ways 2 a0 := Nat.cast_pos.2 (ways_pos (by omega) a0)
  have : K * (2 * ways 2 a0) = 0 := by have : α * (0 : Fin n → Fin n → ℝ) a0 a0 = 0 := by simp
                                       linarith
  exact (mul_eq_zero.1 this).resolve_right (by positivity)

/-- **Empty space can carry a wave**: a curvature with the symmetries of Riemann's tensor and Ricci's contraction zero, that is not zero; `ε` are the signs of the metric. -/
def Waves (ε : Fin n → ℝ) : Prop := ∃ R : Cu n, R ≠ 0 ∧ (∀ a b c d, R b a c d = -R a b c d) ∧ (∀ a b c d, R a b d c = -R a b c d) ∧ (∀ a b c d, R a b c d + R a c d b + R a d b c = 0) ∧ ∀ b d, ∑ a, ε a * R a b a d = 0

theorem waves_four {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) : Waves ε := by
  have h := vacuum_ten hε
  have : Nontrivial (LinearMap.ker (ricL ε)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h]; norm_num)
  obtain ⟨R, hR⟩ := exists_ne (0 : LinearMap.ker (ricL ε))
  refine ⟨R.1.1, fun h0 => hR (Subtype.ext (Subtype.ext h0)), R.1.2.1, R.1.2.2.1, R.1.2.2.2, fun b d => ?_⟩
  exact congrFun (congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 R.2)) b) d

/-- In three dimensions it cannot. -/
theorem no_waves_three {ε : Fin 3 → ℝ} (hε : ∀ a, ε a * ε a = 1) : ¬Waves ε := by
  rintro ⟨R, h0, h1, h2, -, h4⟩
  refine h0 ?_
  have ne : ∀ a, ε a ≠ 0 := fun a e => by have := hε a; rw [e] at this; norm_num at this
  have d1 : ∀ a c d, R a a c d = 0 := fun a c d => by linarith [h1 a a c d]
  have d2 : ∀ a c d, R c d a a = 0 := fun a c d => by linarith [h2 c d a a]
  have r := fun b d => h4 b d
  simp only [Fin.sum_univ_three] at r
  have r01 := r 0 1; have r10 := r 1 0; have r02 := r 0 2; have r20 := r 2 0; have r12 := r 1 2; have r21 := r 2 1; have r00 := r 0 0; have r11 := r 1 1; have r22 := r 2 2
  simp only [d1, d2, mul_zero, zero_add, add_zero] at r01 r10 r02 r20 r12 r21 r00 r11 r22
  have q : ∀ {a : Fin 3} {x : ℝ}, ε a * x = 0 → x = 0 := fun {a x} h => (mul_eq_zero.1 h).resolve_left (ne a)
  have f : ∀ a b c d, R b a d c = R a b c d := fun a b c d => by rw [h1, h2, neg_neg]
  rw [f 0 1 0 1, f 0 2 0 2] at r00; rw [f 1 2 1 2] at r11
  have e0 := hε 0; have e1 := hε 1; have e2 := hε 2
  have x0 : R 0 1 0 1 = 0 := by
    have : 2 * (ε 0 * ε 1 * R 0 1 0 1) = 0 := by linear_combination ε 0 * r00 + ε 1 * r11 - ε 2 * r22
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_ne_zero)).resolve_left (mul_ne_zero (ne _) (ne _))
  have y0 : R 0 2 0 2 = 0 := by rw [x0] at r00; simpa [ne] using r00
  have z0 : R 1 2 1 2 = 0 := by rw [x0] at r11; simpa [ne] using r11
  have g1 := q r01; have g2 := q r10; have g3 := q r02; have g4 := q r20; have g5 := q r12; have g6 := q r21
  -- entries on ordered pairs
  have o : ∀ a b c d : Fin 3, a < b → c < d → R a b c d = 0 := fun a b c d hab hcd => by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | (fin_cases c <;> fin_cases d <;> first
          | exact absurd hcd (by decide)
          | assumption
          | (have := f 0 2 1 2; have := f 1 2 0 2; have := h1 0 1 1 2; have := h1 1 2 0 1; have := h2 0 1 1 2; have := h2 1 2 0 1; have := h2 0 1 0 2; have := h1 0 2 0 1; simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *; linarith))
  have o' : ∀ a b c d : Fin 3, c < d → R a b c d = 0 := fun a b c d hcd => by
    rcases lt_trichotomy a b with h | rfl | h
    · exact o a b c d h hcd
    · exact d1 _ _ _
    · rw [h1 b a, o b a c d h hcd, neg_zero]
  funext a b c d
  show R a b c d = 0
  rcases lt_trichotomy c d with h | rfl | h
  · exact o' a b c d h
  · exact d2 _ _ _
  · rw [h2 a b d c, o' a b d c h, neg_zero]

/-- **Only four.** From three dimensions on, with any signs of the metric: empty space can carry a wave, and every equation made of Lovelock's first two tensors has one empty space among those of constant curvature, exactly in four. -/
theorem only_four (h3 : 3 ≤ n) {ε : Fin n → ℝ} (hε : ∀ a, ε a * ε a = 1) : (Waves ε ∧ ∀ α K : ℝ, Empty α (con K : Cu n) → K = 0) ↔ n = 4 := by
  constructor
  · rintro ⟨hw, h⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h4 | h4
    · obtain rfl : n = 3 := by omega
      exact no_waves_three hε hw
    · obtain ⟨K, hK, hE⟩ := second_vacuum (n := n) (by omega) one_ne_zero
      exact hK (h 1 K hE)
  · rintro rfl
    exact ⟨waves_four hε, fun α K h => one_vacuum (by norm_num) le_rfl h⟩

/-- **The first tensor is Einstein's**, up to the factor `−4`: for a curvature antisymmetric in each pair, `lov1 = −4 (Ric − R/2)`. -/
theorem lov1_eq (R : Cu n) (h1 : ∀ a b c d, R b a c d = -R a b c d) (h2 : ∀ a b c d, R a b d c = -R a b c d) (a b : Fin n) :
    lov1 R a b = -4 * ((∑ c, R c b c a) - (if a = b then 1 else 0) / 2 * ∑ c, ∑ d, R c d c d) := by
  have two : ∀ f : (Fin 2 → Fin n) → ℝ, ∑ c, f c = ∑ x, ∑ y, f ![x, y] := fun f => by
    rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]; rfl
  have g : ∀ x y z w : Fin n, gd (Matrix.vecCons a ![x, y]) (Matrix.vecCons b ![z, w]) =
      dl a b * (dl x z * dl y w) - dl a b * (dl x w * dl y z) -
      dl a z * (dl x b * dl y w) + dl a z * (dl x w * dl y b) +
      dl a w * (dl x b * dl y z) - dl a w * (dl x z * dl y b) := fun x y z w => by
    rw [gd, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val]
    ring
  have hab : (if a = b then (1 : ℝ) else 0) = dl a b := rfl
  rw [hab]
  rw [lov1, two]
  simp only [two, g]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  simp only [dl, mul_assoc, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_ite_irrel, sum_const_zero]
  have e1 : ∀ c, R b c a c = R c b c a := fun c => by rw [h1, h2, neg_neg]
  have e2 : ∀ c, R c b a c = -R c b c a := fun c => h2 _ _ _ _
  have e3 : ∀ c, R b c c a = -R c b c a := fun c => h1 _ _ _ _
  have e4 : ∀ c d, R c d d c = -R c d c d := fun c d => h2 _ _ _ _
  simp only [e1, e2, e3, e4, sum_neg_distrib]
  split_ifs <;> ring

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.lov2_zero
#print axioms RH.CascadeBoxes.second_vacuum
#print axioms RH.CascadeBoxes.only_four
#print axioms RH.CascadeBoxes.lov1_eq
