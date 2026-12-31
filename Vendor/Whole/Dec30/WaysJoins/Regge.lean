import Vendor.Whole.Dec30.WaysJoins.ReggeTableB
import Vendor.Whole.Dec30.ThesisDirac.FreeWays

/-!
# The curvature of the ways is Regge's

Tom, 2026-12-30: "okay how do we join and strenthen and update the viewer please with all this".

**`regge_is_wayCurv`**: cut the three 16-cells of every site along a diagonal into simplices, and change the squares of all lengths by `t ψ`. Regge's equation of a link, `Σ ∂A/∂s · deficit` over the triangles that have it, then changes to first order by `−¼` of `wayCurv ψ x v`, for each of the 24 ways. What `ψ` does to the diagonals has no part in it.

**Where it was.** `FreeWays.lean` found the rule by asking what no move of the sites changes: twice the way, less half of the 16 that make a triangle with it, plus half of the 12 opposite to it. Its header said for some hours that this is not Regge's. It is.

**What it teaches.** Regge's calculus (1961) has the curvature of a space in the angles round its triangles. On this lattice, for small changes, his equation of a link, those angles weighted by how the areas change with the link, is one sum over 29 lengths with the numbers 2, −½ and ½. To first order about the flat lattice everything shown for that sum is shown for it: that it is Ricci's (`wayCurv_is_linRicci`), Einstein's weak equation with the load (`ways_weak_einstein`), no range (`long_waves_free`), and the two heavy numbers (`left_over_twelve`).

**Triviality check.** `term_rate` is one derivative, `simplex_rate` a sum over a simplex, and the rest a table over 24 ways, decided by the kernel. That Regge's action on lattices tends to Einstein's is known (Roček and Williams 1981), and by numbers for this one (R. Kulkarni, preprints of 2026, not reviewed). New is the closed form and the proof.
**By hand:** that `Σ ∂A/∂s · deficit` is the change of `Σ area · deficit` (Schläfli's identity), and that what the angles have lost is the deficit (from `angles_close`).
**What it is not.** One choice of the diagonals, the same at every site; that any choice gives the same is computed. First order only, and the equations of the links: those of the diagonals are empty at this order (computed).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix Filter Topology RH.ThesisDirac
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Regge's equation of a link -/

/-- The change of the squares of the edges of a simplex, from a change `ψ` of the links. -/
def pulled (ψ : V4 → V4 → ℝ) (y : V4) (T : Fin 5 → V4) (i j : Fin 5) : ℝ := if i = j then 0 else ψ (y + T i) (T j - T i)

/-- **Regge's equation of the link from `x` to `x + v`**, for the squares of lengths `flat + t ψ`, links and diagonals: for every simplex that has the link, and every triangle of it with the link, how the area of the triangle changes with the link, times what the angle of the simplex at the triangle has lost against the flat one. Since the flat angles round each triangle close (`angles_close`), the sum is `Σ ∂A/∂s · deficit` over the triangles with the link. -/
def regge (ψ : V4 → V4 → ℝ) (x v : V4) (t : ℝ) : ℝ := ∑ c, ∑ s₁, ∑ s₂, ∑ s₃, ∑ i, ∑ j, if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then
  let s := fun p q => flatS p q + t * pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) p q
  ∑ l, ∑ m, ∑ n, if five i j l m n then pull (s i j) (s i l) (s j l) * (dihedral flatS m n - dihedral s m n) else 0 else 0

theorem flat_angle : ∀ i j l m n, five i j l m n → dihedral flatS m n = angle30 m n * (Real.pi / 6) := by
  intro i j l m n h
  have k := angle_table i j l m n h
  obtain ⟨k, m2, n2⟩ := k
  rw [dihedral, flat_normals, flat_normals, flat_normals, m2, n2, angle30]
  have one : √(((2 : ℤ) : ℝ) / 2 * (((2 : ℤ) : ℝ) / 2)) = 1 := by norm_num
  rw [one, div_one]
  rcases k with k | k | k <;> rw [k]
  · rw [if_pos rfl]; push_cast
    rw [Real.arccos_neg, show (1 : ℝ) / 2 = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three], Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]; ring
  · rw [if_neg (by decide), if_pos rfl]; push_cast
    rw [show -(-1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]; norm_num, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]; ring
  · rw [if_neg (by decide), if_neg (by decide)]; simp [Real.arccos_zero]; ring

/-! ## 2. The first change of it -/

theorem mul_rate {P Q : ℝ → ℝ} {Q' : ℝ} (hP : ContinuousAt P 0) (hQ : HasDerivAt Q Q' 0) (Q0 : Q 0 = 0) : HasDerivAt (fun t => P t * Q t) (P 0 * Q') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hQ ⊢
  refine ((hP.tendsto.mono_left nhdsWithin_le_nhds).mul hQ).congr fun t => ?_
  simp only [zero_add, Q0, mul_zero, sub_zero, smul_eq_mul]; ring

theorem weight_eq : ∀ i j l m n, five i j l m n → 0 < 4 * flatS i j * flatS i l - (flatS i j + flatS i l - flatS j l) ^ 2 ∧ (normZ m m = 2 ∧ normZ n n = 2) ∧ ((normZ m n : ℝ) / 2) ^ 2 < 1 ∧
    pull (flatS i j) (flatS i l) (flatS j l) * (1 / √(1 - ((normZ m n : ℝ) / 2) ^ 2)) = (weightZ i j m n : ℝ) / 12 := by
  intro i j l m n h
  have k := weight_table i j l m n h
  obtain ⟨d, k⟩ := k
  have r12 : √(12 : ℝ) * √(3 / 4 : ℝ) = 3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num [show (9 : ℝ) = 3 ^ 2 by norm_num]
  have r16 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have p12 : 0 < √(12 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have p34 : 0 < √(3 / 4 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, d, ?_, ?_⟩
  · rcases k with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ <;> simp only [flatS, a, b, c] <;> norm_num
  · rcases k with ⟨-, -, -, e | e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> rw [e] <;> norm_num
  · rcases k with ⟨a, b, c, e | e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ <;> simp only [flatS, pull, weightZ, a, b, c, e]
    · rw [show (4 * ((2 : ℤ) : ℝ) * ((2 : ℤ) : ℝ) - (((2 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) - ((2 : ℤ) : ℝ)) ^ 2) = 12 by norm_num, show (1 - (((1 : ℤ) : ℝ) / 2) ^ 2) = 3 / 4 by norm_num]
      rw [show (((2 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) - ((2 : ℤ) : ℝ)) / (4 * √12) * (1 / √(3 / 4)) = 1 / (2 * (√12 * √(3 / 4))) by field_simp; norm_num, r12]; norm_num
    · rw [show (4 * ((2 : ℤ) : ℝ) * ((2 : ℤ) : ℝ) - (((2 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) - ((2 : ℤ) : ℝ)) ^ 2) = 12 by norm_num, show (1 - (((-1 : ℤ) : ℝ) / 2) ^ 2) = 3 / 4 by norm_num]
      rw [show (((2 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) - ((2 : ℤ) : ℝ)) / (4 * √12) * (1 / √(3 / 4)) = 1 / (2 * (√12 * √(3 / 4))) by field_simp; norm_num, r12]; norm_num
    · rw [show (4 * ((2 : ℤ) : ℝ) * ((2 : ℤ) : ℝ) - (((2 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) - ((4 : ℤ) : ℝ)) ^ 2) = 16 by norm_num, r16]; norm_num
    · rw [show (4 * ((2 : ℤ) : ℝ) * ((4 : ℤ) : ℝ) - (((2 : ℤ) : ℝ) + ((4 : ℤ) : ℝ) - ((2 : ℤ) : ℝ)) ^ 2) = 16 by norm_num, r16]; norm_num
    · rw [show (4 * ((4 : ℤ) : ℝ) * ((2 : ℤ) : ℝ) - (((4 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) - ((2 : ℤ) : ℝ)) ^ 2) = 16 by norm_num, r16]; norm_num

/-- The first change of one term. -/
theorem term_rate {ψ : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i, ψ i i = 0) (hs : ∀ i j, ψ i j = ψ j i) {i j l m n : Fin 5} (h : five i j l m n) :
    HasDerivAt (fun t : ℝ => pull (flatS i j + t * ψ i j) (flatS i l + t * ψ i l) (flatS j l + t * ψ j l) * (dihedral flatS m n - dihedral (fun p q => flatS p q + t * ψ p q) m n))
      (-(weightZ i j m n : ℝ) / 12 * (normRate ψ m n - (normZ m n : ℝ) / 4 * (normRate ψ m m + normRate ψ n n))) 0 := by
  obtain ⟨pos, ⟨m2, n2⟩, c1, w⟩ := weight_eq i j l m n h
  have at0 : (fun p q => flatS p q + 0 * ψ p q) = flatS := by funext p q; ring
  have cP : ContinuousAt (fun t : ℝ => pull (flatS i j + t * ψ i j) (flatS i l + t * ψ i l) (flatS j l + t * ψ j l)) 0 := by
    unfold pull
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [zero_mul, add_zero]; have := (Real.sqrt_pos.2 pos).ne'; positivity
  have dθ := arccos_rate (normals_rate h0 hs m n) (normals_rate h0 hs m m) (normals_rate h0 hs n n) (c := (normZ m n : ℝ) / 2) (by rw [at0, flat_normals]) (by rw [at0, flat_normals, m2]; norm_num) (by rw [at0, flat_normals, n2]; norm_num) c1
  have dQ : HasDerivAt (fun t : ℝ => dihedral flatS m n - dihedral (fun p q => flatS p q + t * ψ p q) m n) (-((normRate ψ m n - (normZ m n : ℝ) / 2 * (normRate ψ m m + normRate ψ n n) / 2) / √(1 - ((normZ m n : ℝ) / 2) ^ 2))) 0 := dθ.const_sub _
  refine (mul_rate cP dQ (by simp only [at0, sub_self])).congr_deriv ?_
  simp only [zero_mul, add_zero]
  linear_combination (-(normRate ψ m n - (normZ m n : ℝ) / 4 * (normRate ψ m m + normRate ψ n n))) * w

/-! ## 3. The sum over the simplices -/

/-- One simplex and one of its edges. -/
theorem simplex_rate {ψ : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i, ψ i i = 0) (hs : ∀ i j, ψ i j = ψ j i) (i j : Fin 5) :
    HasDerivAt (fun t : ℝ => ∑ l, ∑ m, ∑ n, if five i j l m n then pull (flatS i j + t * ψ i j) (flatS i l + t * ψ i l) (flatS j l + t * ψ j l) * (dihedral flatS m n - dihedral (fun p q => flatS p q + t * ψ p q) m n) else 0)
      (-(1 / 384) * ∑ p, ∑ q, (rowZ i j p q : ℝ) * ψ p q) 0 := by
  have d : HasDerivAt (fun t : ℝ => ∑ l, ∑ m, ∑ n, if five i j l m n then pull (flatS i j + t * ψ i j) (flatS i l + t * ψ i l) (flatS j l + t * ψ j l) * (dihedral flatS m n - dihedral (fun p q => flatS p q + t * ψ p q) m n) else 0)
      (∑ l, ∑ m, ∑ n, if five i j l m n then -(weightZ i j m n : ℝ) / 12 * (normRate ψ m n - (normZ m n : ℝ) / 4 * (normRate ψ m m + normRate ψ n n)) else 0) 0 := by
    refine HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
    by_cases h : five i j l m n
    · simp only [h, if_true]; exact term_rate h0 hs h
    · simp only [h, Bool.false_eq_true, if_false]; exact hasDerivAt_const _ _
  refine d.congr_deriv ?_
  have e : ∀ l m n, (if five i j l m n then -(weightZ i j m n : ℝ) / 12 * (normRate ψ m n - (normZ m n : ℝ) / 4 * (normRate ψ m m + normRate ψ n n)) else 0)
      = ∑ p, ∑ q, -(1 / 384) * (((if five i j l m n then weightZ i j m n * (4 * (normZ m p * normZ n q) - normZ m n * (normZ m p * normZ m q + normZ n p * normZ n q)) else 0 : ℤ) : ℝ) * ψ p q) := fun l m n => by
    split_ifs
    · simp only [normRate, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by push_cast; ring
    · simp
  simp only [e, rowZ, list_sum_fin, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]

theorem ways_list : ways = wayL.toFinset ∧ wayL.Nodup := by constructor <;> decide +kernel

theorem sum_ways {M : Type*} [AddCommMonoid M] (f : V4 → M) : ∑ w ∈ ways, f w = (wayL.map f).sum := by rw [ways_list.1, List.sum_toFinset _ ways_list.2]

theorem eval_curv (ψ : V4 → V4 → ℝ) (x v : V4) : eval ψ x (curvForm v) = -96 * wayCurv ψ x v := by
  have g : ∀ v w, gramL v w = ThesisDirac.gram v w := fun v w => by rw [gramL, ThesisDirac.gram, Fin.sum_univ_four]
  have a : eval ψ x (wayL.flatMap fun w => [((0, w), -24 * spokeL v w)]) = -24 * ∑ w ∈ ways, (spoke v w : ℝ) * ψ x w := by
    rw [eval_flatMap, sum_ways, ← List.sum_map_mul_left]; congr 1
    exact List.map_congr_left fun w _ => by simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, spokeL, spoke, g, add_zero]; push_cast; ring
  have b : eval ψ x (wayL.flatMap fun a => wayL.flatMap fun b => if rimL v a b = 0 then [] else if b - a ∈ wayL then [((a, b - a), -24 * rimL v a b)] else []) = -24 * ∑ p ∈ corners, (rim v p : ℝ) * ψ (x + p.1) (p.2 - p.1) := by
    rw [corners, Finset.sum_filter, Finset.sum_product, sum_ways, eval_flatMap, ← List.sum_map_mul_left]; congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [eval_flatMap, sum_ways, ← List.sum_map_mul_left]; congr 1
    refine List.map_congr_left fun b _ => ?_
    have m : b - a ∈ ways ↔ b - a ∈ wayL := by rw [ways_list.1, List.mem_toFinset]
    have e : rim v (a, b) = rimL v a b := by simp only [rim, rimL, g]
    simp only [m, e]
    by_cases z : rimL v a b = 0
    · rw [if_pos z, z]; simp [eval]
    · rw [if_neg z]; split_ifs <;> simp [eval]
      ring
  rw [curvForm, eval_append, a, b, wayCurv]; ring

theorem eval_if {c : Prop} [Decidable c] (ψ : V4 → V4 → ℝ) (x : V4) (L : Form) : eval ψ x (if c then L else []) = if c then eval ψ x L else 0 := by split_ifs <;> simp [eval]

theorem eval_regge (ψ : V4 → V4 → ℝ) (x v : V4) : eval ψ x (reggeForm v) = ∑ c, ∑ s₁, ∑ s₂, ∑ s₃, ∑ i, ∑ j, if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then
    ∑ p, ∑ q, (rowZ i j p q : ℝ) * pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) p q else 0 := by
  simp only [reggeForm, eval_flatMap, list_sum_fin, eval_if]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [pulled, row_table]; split_ifs
    · simp [eval]
    · simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [show x + (vert c s₁ s₂ s₃ p - vert c s₁ s₂ s₃ i) = x - vert c s₁ s₂ s₃ i + vert c s₁ s₂ s₃ p by abel]
  · rfl

/-- **The curvature of the ways is Regge's.** Cut the three 16-cells of every site along a diagonal into simplices, and change the squares of all lengths, links and diagonals, by `t ψ`. Regge's equation of the link from `x` to `x + v` then changes, to first order, by `−¼` of `wayCurv ψ x v`. What `ψ` does to the diagonals has no part in it. -/
theorem regge_is_wayCurv {ψ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (x : V4) {v : V4} (hv : v ∈ ways) : HasDerivAt (regge ψ x v) (-(1 / 4) * wayCurv ψ x v) 0 := by
  have d : HasDerivAt (regge ψ x v) (∑ c, ∑ s₁, ∑ s₂, ∑ s₃, ∑ i, ∑ j, if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then
      -(1 / 384) * ∑ p, ∑ q, (rowZ i j p q : ℝ) * pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) p q else 0) 0 := by
    refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun s₁ _ => HasDerivAt.fun_sum fun s₂ _ => HasDerivAt.fun_sum fun s₃ _ => HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    split_ifs
    · refine simplex_rate (fun p => by simp [pulled]) (fun p q => ?_) i j
      rw [pulled, pulled]; by_cases h : p = q
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
        have := hψ (x - vert c s₁ s₂ s₃ i + vert c s₁ s₂ s₃ p) (vert c s₁ s₂ s₃ q - vert c s₁ s₂ s₃ p)
        rw [← this]; congr 1 <;> abel
    · exact hasDerivAt_const _ _
  refine d.congr_deriv ?_
  have t := List.all_eq_true.1 table v (by rw [← List.mem_toFinset, ← ways_list.1]; exact hv)
  rw [tableOf, Bool.and_eq_true] at t
  have z := eval_zero ψ x t.2
  rw [eval_collect, eval_coded hψ x t.1, eval_append, eval_curv, eval_regge] at z
  have e : ∀ (c : Prop) [Decidable c] (r : ℝ), (if c then -(1 / 384) * r else 0) = -(1 / 384) * if c then r else 0 := fun c _ r => by split_ifs <;> simp
  simp only [e, ← Finset.mul_sum]; linarith

end RH.WaysJoins
