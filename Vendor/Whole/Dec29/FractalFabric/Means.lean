import Vendor.Whole.Dec29.FractalFabric.OffSheet

/-!
# The mean of a product of walls is largest where nothing is turned

The second half of `OffSheet.lean`: the recursion, the bound on means, and the bound on partition functions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OffSheet

open MeasureTheory StatementsV3 Finset RH.SharedLink
open scoped Matrix

section mean

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [DecidableEq ι]

/-- Haar measure at every site. -/
abbrev HV (V : Type*) [Fintype V] : Measure (V → SUN 2) := Measure.pi fun _ : V => sunHaar 2

/-- The mean of a product of walls. -/
def mean (S : Finset ι) (f : ι → Wall V) : ℝ := ∫ φ, ∏ i ∈ S, val (f i) φ ∂HV V

lemma int_cont {F : (V → SUN 2) → ℝ} (hF : Continuous F) : Integrable F (HV V) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_prod_val (S : Finset ι) (f : ι → Wall V) : Continuous fun φ => ∏ i ∈ S, val (f i) φ := continuous_finsetProd _ fun i _ => continuous_val (f i)

/-- Two walls that share the site `v`: glued along it. -/
lemma pair (φ : V → SUN 2) (w g : Wall V) :
    ∑ k, bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * dval w.x k g φ =
      (if g.x = w.x then val ⟨w.y, g.y, w.Mᵀ * g.M⟩ φ - val w φ * val g φ else 0) + (if g.y = w.x then val ⟨w.y, g.x, w.Mᵀ * g.Mᵀ⟩ φ - val w φ * val g φ else 0) := by
  have e : ∀ k, bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * dval w.x k g φ =
      (if g.x = w.x then bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * bil (tn k (vec (φ w.x))) g.M (vec (φ g.y)) else 0) +
        (if g.y = w.x then bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * bil (tn k (vec (φ w.x))) g.Mᵀ (vec (φ g.x)) else 0) := fun k => by
    unfold dval dv
    rw [mul_add]
    congr 1
    · split_ifs
      · rfl
      · rw [bil_zero_left, mul_zero]
    · split_ifs
      · rw [bil_transpose]
      · rw [bil_zero_right, mul_zero]
  simp only [e, sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [glue (vec_sq _)]; unfold val; rw [h]
    · simp
  · split_ifs with h
    · rw [glue (vec_sq _)]; unfold val; rw [bil_transpose (vec (φ w.x)) (vec (φ g.x)) g.M, h]
    · simp

/-- A wall that starts and ends at `v`. -/
lemma single (φ : V → SUN 2) (w : Wall V) : ∑ k, bil (tn k (vec (φ w.x))) w.M (dv w.x k φ w.y) = if w.y = w.x then w.M.trace - val w φ else 0 := by
  unfold dv
  split_ifs with h
  · rw [close (vec_sq _)]; unfold val; rw [h]
  · simp [bil_zero_right]

lemma prod_put {S : Finset ι} {j : ι} (hj : j ∈ S) (f : ι → Wall V) (g : Wall V) (φ : V → SUN 2) :
    ∏ i ∈ S, val (Function.update f j g i) φ = (∏ i ∈ S.erase j, val (f i) φ) * val g φ := by
  rw [← prod_erase_mul S _ hj, Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

/-- How many ends the walls of `S` have at `v`, and three. -/
def ends (w : Wall V) (S : Finset ι) (f : ι → Wall V) : ℝ :=
  3 + (if w.y = w.x then 1 else 0) + ∑ j ∈ S, ((if (f j).x = w.x then 1 else 0) + if (f j).y = w.x then 1 else 0)

lemma ends_pos (w : Wall V) (S : Finset ι) (f : ι → Wall V) : 0 < ends w S f := by
  have h : 0 ≤ ∑ j ∈ S, ((if (f j).x = w.x then (1 : ℝ) else 0) + if (f j).y = w.x then 1 else 0) := sum_nonneg fun j _ => by split_ifs <;> norm_num
  unfold ends
  split_ifs <;> linarith

/-- The derivative of one wall turned at its first site, times the others. -/
def move (w : Wall V) (S : Finset ι) (f : ι → Wall V) (k : Fin 3) (φ : V → SUN 2) : ℝ :=
  (-val w φ + bil (tn k (vec (φ w.x))) w.M (dv w.x k φ w.y)) * (∏ i ∈ S, val (f i) φ) +
    bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * ∑ j ∈ S, (∏ i ∈ S.erase j, val (f i) φ) * dval w.x k (f j) φ

lemma move_sum (w : Wall V) (S : Finset ι) (f : ι → Wall V) (φ : V → SUN 2) :
    ∑ k, move w S f k φ = (if w.y = w.x then w.M.trace * ∏ i ∈ S, val (f i) φ else 0) +
      (∑ j ∈ S, ((if (f j).x = w.x then ∏ i ∈ S, val (Function.update f j ⟨w.y, (f j).y, w.Mᵀ * (f j).M⟩ i) φ else 0) +
        if (f j).y = w.x then ∏ i ∈ S, val (Function.update f j ⟨w.y, (f j).x, w.Mᵀ * (f j).Mᵀ⟩ i) φ else 0)) -
          ends w S f * (val w φ * ∏ i ∈ S, val (f i) φ) := by
  set P := ∏ i ∈ S, val (f i) φ with hP
  have e1 : ∑ k, (-val w φ + bil (tn k (vec (φ w.x))) w.M (dv w.x k φ w.y)) * P = (-3 * val w φ + if w.y = w.x then w.M.trace - val w φ else 0) * P := by
    rw [← sum_mul, sum_add_distrib, single]; simp
  have e2 : ∑ k, bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * ∑ j ∈ S, (∏ i ∈ S.erase j, val (f i) φ) * dval w.x k (f j) φ =
      ∑ j ∈ S, (∏ i ∈ S.erase j, val (f i) φ) * ∑ k, bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * dval w.x k (f j) φ := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  unfold move
  rw [sum_add_distrib, e1, e2]
  have e3 : ∀ j ∈ S, (∏ i ∈ S.erase j, val (f i) φ) * ∑ k, bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * dval w.x k (f j) φ =
      ((if (f j).x = w.x then ∏ i ∈ S, val (Function.update f j ⟨w.y, (f j).y, w.Mᵀ * (f j).M⟩ i) φ else 0) +
        if (f j).y = w.x then ∏ i ∈ S, val (Function.update f j ⟨w.y, (f j).x, w.Mᵀ * (f j).Mᵀ⟩ i) φ else 0) -
          ((if (f j).x = w.x then 1 else 0) + if (f j).y = w.x then 1 else 0) * (val w φ * P) := fun j hj => by
    have h1 : (∏ i ∈ S.erase j, val (f i) φ) * val (f j) φ = P := prod_erase_mul S _ hj
    rw [pair, prod_put hj, prod_put hj]
    split_ifs
    · linear_combination (-2 * val w φ) * h1
    · linear_combination (-val w φ) * h1
    · linear_combination (-val w φ) * h1
    · ring
  rw [sum_congr rfl e3, sum_sub_distrib, ← sum_mul]
  unfold ends
  split_ifs <;> ring

lemma continuous_tn {Y : Type*} [TopologicalSpace Y] {u : Y → Fin 4 → ℝ} (hu : ∀ a, Continuous fun y => u y a) (k : Fin 3) (a : Fin 4) : Continuous fun y => tn k (u y) a := by
  fin_cases k <;> fin_cases a <;> simp only [tn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first | exact hu _ | exact (hu _).neg

lemma cvec (z : V) (a : Fin 4) : Continuous fun φ : V → SUN 2 => vec (φ z) a := (continuous_vec a).comp (continuous_apply _)

lemma continuous_dv (v : V) (k : Fin 3) (z : V) (a : Fin 4) : Continuous fun φ : V → SUN 2 => dv v k φ z a := by
  unfold dv
  split_ifs
  · exact continuous_tn (cvec v) k a
  · exact continuous_const

lemma continuous_dval (v : V) (k : Fin 3) (w : Wall V) : Continuous (dval v k w) :=
  (continuous_bil _ (continuous_dv v k w.x) (cvec w.y)).add (continuous_bil _ (cvec w.x) (continuous_dv v k w.y))

lemma continuous_move (w : Wall V) (S : Finset ι) (f : ι → Wall V) (k : Fin 3) : Continuous (move w S f k) := by
  unfold move
  refine (((continuous_val w).neg.add (continuous_bil _ (continuous_tn (cvec w.x) k) (continuous_dv _ k _))).mul (continuous_prod_val S f)).add ?_
  exact (continuous_bil _ (continuous_tn (cvec w.x) k) (cvec w.y)).mul (continuous_finsetSum _ fun j _ => (continuous_prod_val _ f).mul (continuous_dval _ k _))

/-- **Turning one site moves nothing in the mean.** -/
lemma move_zero (w : Wall V) (S : Finset ι) (f : ι → Wall V) (k : Fin 3) : ∫ φ, move w S f k φ ∂HV V = 0 := by
  have h := RH.ScaleSplit.flow_stein (lam := HV V) (T := T w.x k) (T_cont w.x k) (T_zero w.x k) (T_add w.x k) (T_pres w.x k)
    (F := fun φ => bil (tn k (vec (φ w.x))) w.M (vec (φ w.y)) * ∏ i ∈ S, val (f i) φ) (F' := move w S f k)
    ((continuous_bil _ (continuous_tn (cvec w.x) k) (cvec w.y)).mul (continuous_prod_val S f)) (continuous_move w S f k) (fun φ => by
      have h1 := bil_move (u := fun s => tn k (vec (T w.x k s φ w.x))) (v := fun s => vec (T w.x k s φ w.y)) w.M (tn_move w.x k φ) (vec_move w.x k φ w.y)
      have h2 := HasDerivAt.fun_finset_prod (u := S) (f := fun i s => val (f i) (T w.x k s φ)) (f' := fun i => dval w.x k (f i) φ) (x := 0) fun i _ => val_move w.x k (f i) φ
      refine (h1.mul h2).congr_deriv ?_
      simp only [T_zero, smul_eq_mul]
      have h3 : bil (fun a => -vec (φ w.x) a) w.M (vec (φ w.y)) = -val w φ := by unfold val bil; simp
      unfold move
      rw [h3]) (χ := fun _ => 1) measurable_const (c := 1) (fun _ => by simp) (fun _ _ => rfl)
  simpa using h

lemma int_three (S : Finset ι) {A C : (V → SUN 2) → ℝ} {B : ι → (V → SUN 2) → ℝ} (hA : Continuous A) (hB : ∀ j, Continuous (B j)) (hC : Continuous C) :
    ∫ φ, (A φ + ∑ j ∈ S, B j φ - C φ) ∂HV V = ∫ φ, A φ ∂HV V + ∑ j ∈ S, ∫ φ, B j φ ∂HV V - ∫ φ, C φ ∂HV V := by
  have b : Integrable (fun φ => ∑ j ∈ S, B j φ) (HV V) := integrable_finsetSum _ fun j _ => int_cont (hB j)
  have ab : Integrable (fun φ => A φ + ∑ j ∈ S, B j φ) (HV V) := (int_cont hA).add b
  rw [integral_sub ab (int_cont hC), integral_add (int_cont hA) b, integral_finsetSum _ fun j _ => int_cont (hB j)]

/-- **The recursion**: a wall is taken away; its rotation is passed on to a wall that shares a site with it. -/
theorem recur (w : Wall V) (S : Finset ι) (f : ι → Wall V) :
    ends w S f * ∫ φ, val w φ * ∏ i ∈ S, val (f i) φ ∂HV V = (if w.y = w.x then w.M.trace * mean S f else 0) +
      ∑ j ∈ S, ((if (f j).x = w.x then mean S (Function.update f j ⟨w.y, (f j).y, w.Mᵀ * (f j).M⟩) else 0) +
        if (f j).y = w.x then mean S (Function.update f j ⟨w.y, (f j).x, w.Mᵀ * (f j).Mᵀ⟩) else 0) := by
  have h0 : ∫ φ, ∑ k, move w S f k φ ∂HV V = 0 := by
    rw [integral_finsetSum _ fun k _ => int_cont (continuous_move w S f k)]
    exact sum_eq_zero fun k _ => move_zero w S f k
  simp only [move_sum] at h0
  have ite_int : ∀ (p : Prop) [Decidable p] (F : (V → SUN 2) → ℝ), ∫ φ, (if p then F φ else 0) ∂HV V = if p then ∫ φ, F φ ∂HV V else 0 := fun p _ F => by split_ifs <;> simp
  have ite_c : ∀ (p : Prop) [Decidable p] {F : (V → SUN 2) → ℝ}, Continuous F → Continuous fun φ => if p then F φ else 0 := fun p _ F hF => by split_ifs; exacts [hF, continuous_const]
  have c1 : Continuous fun φ : V → SUN 2 => if w.y = w.x then w.M.trace * ∏ i ∈ S, val (f i) φ else 0 := ite_c _ (continuous_const.mul (continuous_prod_val S f))
  have c2 : ∀ j, Continuous fun φ : V → SUN 2 => ((if (f j).x = w.x then ∏ i ∈ S, val (Function.update f j ⟨w.y, (f j).y, w.Mᵀ * (f j).M⟩ i) φ else 0) +
        if (f j).y = w.x then ∏ i ∈ S, val (Function.update f j ⟨w.y, (f j).x, w.Mᵀ * (f j).Mᵀ⟩ i) φ else 0) := fun j => (ite_c _ (continuous_prod_val S _)).add (ite_c _ (continuous_prod_val S _))
  have c3 : Continuous fun φ : V → SUN 2 => ends w S f * (val w φ * ∏ i ∈ S, val (f i) φ) := continuous_const.mul ((continuous_val w).mul (continuous_prod_val S f))
  have h0 := (int_three S c1 c2 c3).symm.trans h0
  rw [integral_const_mul, ite_int, integral_const_mul] at h0
  have e : ∀ j, ∫ φ, ((if (f j).x = w.x then ∏ i ∈ S, val (Function.update f j ⟨w.y, (f j).y, w.Mᵀ * (f j).M⟩ i) φ else 0) +
        if (f j).y = w.x then ∏ i ∈ S, val (Function.update f j ⟨w.y, (f j).x, w.Mᵀ * (f j).Mᵀ⟩ i) φ else 0) ∂HV V =
      (if (f j).x = w.x then mean S (Function.update f j ⟨w.y, (f j).y, w.Mᵀ * (f j).M⟩) else 0) +
        if (f j).y = w.x then mean S (Function.update f j ⟨w.y, (f j).x, w.Mᵀ * (f j).Mᵀ⟩) else 0 := fun j => by
    rw [integral_add (int_cont (ite_c _ (continuous_prod_val S _))) (int_cont (ite_c _ (continuous_prod_val S _))), ite_int, ite_int]; rfl
  simp only [e] at h0
  unfold mean at h0 ⊢
  linarith

/-- **The mean of a product of walls is largest in size where no wall is turned.** -/
theorem means_le (n : ℕ) : ∀ (S : Finset ι) (f : ι → Wall V), S.card = n → (∀ i, Rot (f i).M) → |mean S f| ≤ mean S (flat ∘ f) := by
  induction n with
  | zero =>
    intro S f hS _
    rw [card_eq_zero.1 hS]; simp [mean]
  | succ n ih =>
    intro S f hS hf
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < S.card)
    have hc : (S.erase i).card = n := by rw [card_erase_of_mem hi]; omega
    have e : ∀ g : ι → Wall V, mean S g = ∫ φ, val (g i) φ * ∏ j ∈ S.erase i, val (g j) φ ∂HV V := fun g => by
      unfold mean; congr 1; funext φ; exact (mul_prod_erase S (fun j => val (g j) φ) hi).symm
    have r1 := recur (f i) (S.erase i) f
    have r2 := recur (flat (f i)) (S.erase i) (flat ∘ f)
    have hE : ends (flat (f i)) (S.erase i) (flat ∘ f) = ends (f i) (S.erase i) f := rfl
    rw [hE] at r2
    have hp := ends_pos (f i) (S.erase i) f
    have up : ∀ (j : ι) (x y : V) (M N : M4), Rot M → Rot N → |mean (S.erase i) (Function.update f j ⟨x, y, M * N⟩)| ≤ mean (S.erase i) (Function.update (flat ∘ f) j ⟨x, y, 1⟩) := fun j x y M N hM hN => by
      have h1 := ih (S.erase i) (Function.update f j ⟨x, y, M * N⟩) hc fun l => by
        by_cases hl : l = j
        · subst hl; rw [Function.update_self]; exact hM.mul hN
        · rw [Function.update_of_ne hl]; exact hf l
      rwa [Function.comp_update] at h1
    rw [e f, e (flat ∘ f)]
    have key : |ends (f i) (S.erase i) f * ∫ φ, val (f i) φ * ∏ j ∈ S.erase i, val (f j) φ ∂HV V| ≤
        ends (f i) (S.erase i) f * ∫ φ, val (flat (f i)) φ * ∏ j ∈ S.erase i, val ((flat ∘ f) j) φ ∂HV V := by
      rw [r1, r2]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (abs_add_le _ _).trans (add_le_add ?_ ?_))))
      · show |if (f i).y = (f i).x then _ else _| ≤ if (f i).y = (f i).x then _ else _
        split_ifs
        · rw [abs_mul]
          have t : (flat (f i)).M.trace = 4 := by show (1 : M4).trace = 4; simp
          rw [t]
          exact mul_le_mul (hf i).trace_le (ih _ f hc hf) (abs_nonneg _) (by norm_num)
        · simp
      · show |if (f j).x = (f i).x then _ else _| ≤ if (f j).x = (f i).x then _ else _
        split_ifs
        · refine (up j _ _ _ _ (hf i).transpose (hf j)).trans (le_of_eq ?_)
          simp [flat]
        · simp
      · show |if (f j).y = (f i).x then _ else _| ≤ if (f j).y = (f i).x then _ else _
        split_ifs
        · refine (up j _ _ _ _ (hf i).transpose (hf j).transpose).trans (le_of_eq ?_)
          simp [flat]
        · simp
    rw [abs_mul, abs_of_pos hp] at key
    exact le_of_mul_le_mul_left key hp

end mean

end RH.OffSheet

end
