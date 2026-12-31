import Vendor.Whole.Dec31.BetterGauge.Smooth
import Vendor.Whole.Dec29.TwistedTorus.Spec

/-!
# The three kernels of the twisted box

The wave operator `Lap = ∑_μ (2 − T_μ − T_μ⁻¹)` of the flat twisted field on the box `t × a × l × l`, on fields of imaginary quaternions. A colour is a real function; its four steps are commuting isometries (`steps`), and round one of the two short directions it comes back with the opposite sign (`twist`).
So `Smooth.lean` applies, whatever the long sides:

* **`kernel_sup`**: `‖f‖ ≤ 4 l² ‖Lap f‖`.
* **`kernel_div`**: `‖f‖ ≤ 8 l ‖g‖` where `Lap f = g − T_μ g`.
* **`kernel_two`**: `‖f‖ ≤ 8 (1 + log 16 l²) ‖g‖` where `Lap f = (1 − T_μ)(1 − T_κ) g`.

All norms are the largest value over the box. These are the kernels of section 6 of `BETTER_GAUGE.md`, with `l` in place of `m` in the second.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.BetterGauge

open Real StatementsV3 RH.TwistedTorus
open scoped Quaternion

variable {t a l : ℕ}

/-! ## The steps of one colour -/

theorem sgn_or (c : Fin 4) : (sI c = 1 ∨ sI c = -1) ∧ (sJ c = 1 ∨ sJ c = -1) := by
  fin_cases c <;> simp [sI, sJ]

theorem eps_or (c μ : Fin 4) (x : BX t a l) : eps c μ x = 1 ∨ eps c μ x = -1 := by
  unfold eps
  split_ifs
  · fin_cases μ
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact (sgn_or c).1
    · exact (sgn_or c).2
  · exact Or.inl rfl

theorem eps_sq (c μ : Fin 4) (x : BX t a l) : eps c μ x * eps c μ x = 1 := by rcases eps_or c μ x with h | h <;> rw [h] <;> norm_num
theorem eps_abs (c μ : Fin 4) (x : BX t a l) : |eps c μ x| = 1 := by rcases eps_or c μ x with h | h <;> rw [h] <;> norm_num
theorem eps_shf (c : Fin 4) {μ ν : Fin 4} (h : μ ≠ ν) (x : BX t a l) : eps c μ (shf t a l ν x) = eps c μ x := by
  unfold eps; exact if_congr (wall_ne h x) rfl rfl

/-- One step of the colour `c` along `μ`. -/
def stp (c μ : Fin 4) : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun g x => eps c μ x * g (shf t a l μ x)
    map_add' := fun g g' => by funext x; simp only [Pi.add_apply]; ring
    map_smul' := fun s g => by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- One step back. -/
def bck (c μ : Fin 4) : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun g x => eps c μ ((shf t a l μ).symm x) * g ((shf t a l μ).symm x)
    map_add' := fun g g' => by funext x; simp only [Pi.add_apply]; ring
    map_smul' := fun s g => by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

theorem stp_apply (c μ : Fin 4) (g : BX t a l → ℝ) (x : BX t a l) : stp c μ g x = eps c μ x * g (shf t a l μ x) := rfl
theorem bck_apply (c μ : Fin 4) (g : BX t a l → ℝ) (x : BX t a l) : bck c μ g x = eps c μ ((shf t a l μ).symm x) * g ((shf t a l μ).symm x) := rfl

/-- **The steps of a colour are commuting isometries.** -/
theorem steps (c : Fin 4) : Steps (stp (t := t) (a := a) (l := l) c) (bck c) where
  vu μ := by
    refine ContinuousLinearMap.ext fun g => funext fun x => ?_
    show bck c μ (stp c μ g) x = g x
    rw [bck_apply, stp_apply, Equiv.apply_symm_apply, ← mul_assoc, eps_sq, one_mul]
  uv μ := by
    refine ContinuousLinearMap.ext fun g => funext fun x => ?_
    show stp c μ (bck c μ g) x = g x
    rw [stp_apply, bck_apply, Equiv.symm_apply_apply, ← mul_assoc, eps_sq, one_mul]
  comm μ ν := by
    refine ContinuousLinearMap.ext fun g => funext fun x => ?_
    show stp c μ (stp c ν g) x = stp c ν (stp c μ g) x
    simp only [stp_apply]
    by_cases h : μ = ν
    · rw [h]
    · rw [eps_shf c (Ne.symm h), eps_shf c h, shf_comm]; ring
  nu μ := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
    rw [stp_apply, norm_mul, Real.norm_eq_abs, eps_abs, one_mul]; exact norm_le_pi_norm g _
  nv μ := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
    rw [bck_apply, norm_mul, Real.norm_eq_abs, eps_abs, one_mul]; exact norm_le_pi_norm g _

/-! ## Once round a short direction -/

theorem rot_all {n : ℕ} [NeZero n] (i : Fin n) : (finRotate n)^[n] i = i := by
  conv_lhs => rw [← rot_iter i]
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, rot_round, rot_iter]

variable [NeZero t] [NeZero a] [NeZero l]

/-- **Once round a direction** the colour has met the sign of its wall once. -/
theorem round_stp (c : Fin 4) {μ : Fin 4} {s : ℝ} (hs : ∀ x : BX t a l, eps c μ x = if wall μ x then s else 1) : stp (t := t) (a := a) (l := l) c μ ^ side t a l μ = s • 1 := by
  have key : ∀ j ≤ side t a l μ, ∀ (g : BX t a l → ℝ) (x : BX t a l), (stp c μ ^ j) g x = (if side t a l μ ≤ crd x μ + j then s else 1) * g ((shf t a l μ)^[j] x) := fun j => by
    induction j with
    | zero =>
      intro _ g x
      have h : crd x μ < side t a l μ := by fin_cases μ <;> exact Fin.is_lt _
      rw [pow_zero, if_neg (by omega), one_mul]; rfl
    | succ j ih =>
      intro hj g x
      have h : crd x μ < side t a l μ := by fin_cases μ <;> exact Fin.is_lt _
      rw [pow_succ']
      show stp c μ ((stp c μ ^ j) g) x = _
      rw [stp_apply, ih (by omega), hs, Function.iterate_succ_apply]
      by_cases hw : wall μ x
      · have h2 : crd x μ + 1 = side t a l μ := hw
        rw [if_pos hw, crd_on hw, Function.update_self, if_neg (by omega), if_pos (by omega), one_mul]
      · have h2 : ¬ crd x μ + 1 = side t a l μ := hw
        rw [if_neg hw, crd_off hw, Function.update_self, one_mul]
        congr 1
        exact if_congr (by omega) rfl rfl
  refine ContinuousLinearMap.ext fun g => funext fun x => ?_
  rw [key _ le_rfl, if_pos (by omega)]
  have hr : (shf t a l μ)^[side t a l μ] x = x := by
    fin_cases μ
    · exact ((iter_shf t x).1).trans (Prod.ext (rot_all x.1) rfl)
    · exact ((iter_shf a x).2.1).trans (Prod.ext rfl (Prod.ext (rot_all x.2.1) rfl))
    · exact ((iter_shf l x).2.2.1).trans (Prod.ext rfl (Prod.ext rfl (Prod.ext (rot_all x.2.2.1) rfl)))
    · exact ((iter_shf l x).2.2.2).trans (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (rot_all x.2.2.2))))
  rw [hr]; rfl

/-- **Every colour comes back with the opposite sign round one of the two short directions.** -/
theorem twist (c : Fin 3) : ∃ ν, stp (t := t) (a := a) (l := l) c.succ ν ^ l = -1 := by
  have h2 : stp (t := t) (a := a) (l := l) c.succ 2 ^ l = sI c.succ • 1 := round_stp c.succ (μ := 2) fun _ => rfl
  have h3 : stp (t := t) (a := a) (l := l) c.succ 3 ^ l = sJ c.succ • 1 := round_stp c.succ (μ := 3) fun _ => rfl
  fin_cases c
  · exact ⟨3, h3.trans (neg_one_smul ℝ (1 : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)))⟩
  · exact ⟨2, h2.trans (neg_one_smul ℝ (1 : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)))⟩
  · exact ⟨2, h2.trans (neg_one_smul ℝ (1 : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)))⟩

/-! ## From the colours to the quaternions -/

/-- One colour of a field. -/
def col (c : Fin 4) (f : QS (BX t a l)) : BX t a l → ℝ := fun x => comp (f x) c

omit [NeZero t] [NeZero a] [NeZero l] in
theorem abs_comp_le (v : ℍ[ℝ]) (c : Fin 4) : |comp v c| ≤ ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_comp]
  exact Finset.single_le_sum (f := fun c => comp v c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)

omit [NeZero t] [NeZero a] [NeZero l] in
theorem col_le (c : Fin 4) (f : QS (BX t a l)) : ‖col c f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => (abs_comp_le _ _).trans (norm_le_pi_norm f x)

omit [NeZero t] [NeZero a] [NeZero l] in
/-- An imaginary field is at most twice its largest colour. -/
theorem le_col {f : QS (BX t a l)} (hf : ∀ x, (f x).re = 0) {M : ℝ} (hM : 0 ≤ M) (h : ∀ c : Fin 3, ‖col c.succ f‖ ≤ M) : ‖f‖ ≤ 2 * M := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_comp, sum_four]
  have h0 : comp (f x) 0 = 0 := hf x
  have h1 : ∀ c : Fin 3, comp (f x) c.succ ^ 2 ≤ M ^ 2 := fun c => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (col c.succ f) x).trans (h c)) 2
  have h2 := Finset.sum_le_card_nsmul Finset.univ _ _ fun c _ => h1 c
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [h0]; push_cast at h2; nlinarith [sq_nonneg M]

omit [NeZero t] [NeZero a] [NeZero l] in
theorem col_sub (c : Fin 4) (f g : QS (BX t a l)) : col c (f - g) = col c f - col c g := by
  funext x; exact map_sub (cl c) (f x) (g x)

omit [NeZero t] [NeZero a] [NeZero l] in
theorem col_TL (c μ : Fin 4) (f : QS (BX t a l)) : col c ((bg t a l).TL μ f) = stp c μ (col c f) := by
  funext x; exact (comp_bW μ x (f (shf t a l μ x)) c).1

omit [NeZero t] [NeZero a] [NeZero l] in
theorem col_TL' (c μ : Fin 4) (f : QS (BX t a l)) : col c ((bg t a l).TL' μ f) = bck c μ (col c f) := by
  funext x; exact (comp_bW μ ((shf t a l μ).symm x) (f ((shf t a l μ).symm x)) c).2

omit [NeZero t] [NeZero a] [NeZero l] in
/-- A difference of a field, colour by colour. -/
theorem col_dif (c μ : Fin 4) (f : QS (BX t a l)) : col c (f - (bg t a l).TL μ f) = (1 - stp c μ) (col c f) := by
  rw [col_sub, col_TL]; rfl

omit [NeZero t] [NeZero a] [NeZero l] in
/-- **The wave operator, colour by colour.** -/
theorem col_Lap (c : Fin 4) (f : QS (BX t a l)) : col c ((bg t a l).Lap f) = wv (stp c) (bck c) (col c f) := by
  have h1 : ∀ μ, col c ((2 : ℝ) • f - (bg t a l).TL μ f - (bg t a l).TL' μ f) = (2 - stp c μ - bck c μ : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) (col c f) := fun μ => by
    rw [col_sub, col_sub, col_TL, col_TL']
    have h2 : col c ((2 : ℝ) • f) = (2 : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) (col c f) := by
      rw [← one_add_one_eq_two, ← one_add_one_eq_two]
      funext x
      show cl c ((1 + 1 : ℝ) • f x) = comp (f x) c + comp (f x) c
      rw [map_smul, cl_apply, smul_eq_mul]; ring
    rw [h2]; rfl
  have h3 : ∀ s : Finset (Fin 4), col c (∑ μ ∈ s, ((2 : ℝ) • f - (bg t a l).TL μ f - (bg t a l).TL' μ f)) = (∑ μ ∈ s, (2 - stp c μ - bck c μ) : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) (col c f) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; funext x; exact map_zero (cl c)
    | insert μ s hμ ih =>
      rw [Finset.sum_insert hμ, Finset.sum_insert hμ]
      have e : ∀ f g : QS (BX t a l), col c (f + g) = col c f + col c g := fun f g => by funext x; exact map_add (cl c) (f x) (g x)
      rw [e, h1, ih]; rfl
  rw [Bg.Lap_apply]; exact h3 _

/-! ## The three kernels -/

/-- **`‖f‖ ≤ 4 l² ‖Lap f‖`** for an imaginary field. -/
theorem kernel_sup {f : QS (BX t a l)} (hf : ∀ x, (f x).re = 0) : ‖f‖ ≤ 4 * l ^ 2 * ‖(bg t a l).Lap f‖ := by
  have h := le_col hf (M := 2 * l ^ 2 * ‖(bg t a l).Lap f‖) (by positivity) fun c => by
    obtain ⟨ν, hν⟩ := twist (t := t) (a := a) (l := l) c
    refine ((steps c.succ).green_sup hν _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← col_Lap]; exact col_le _ _
  linarith

/-- **`‖f‖ ≤ 8 l ‖g‖`** where the wave operator of `f` is a difference of `g`. -/
theorem kernel_div {f g : QS (BX t a l)} (hf : ∀ x, (f x).re = 0) {μ : Fin 4} (h : (bg t a l).Lap f = g - (bg t a l).TL μ g) : ‖f‖ ≤ 8 * l * ‖g‖ := by
  have h := le_col hf (M := 4 * l * ‖g‖) (by positivity) fun c => by
    obtain ⟨ν, hν⟩ := twist (t := t) (a := a) (l := l) c
    refine ((steps c.succ).green_div hν (g := col c.succ g) (μ := μ) (by rw [← col_Lap, h, col_dif])).trans (mul_le_mul_of_nonneg_left (col_le _ _) (by positivity))
  linarith

/-- **`‖f‖ ≤ 8 (1 + log 16 l²) ‖g‖`** where the wave operator of `f` is a second difference of `g`. -/
theorem kernel_two {f g : QS (BX t a l)} (hf : ∀ x, (f x).re = 0) {μ κ : Fin 4} (h : (bg t a l).Lap f = (g - (bg t a l).TL κ g) - (bg t a l).TL μ (g - (bg t a l).TL κ g)) :
    ‖f‖ ≤ 8 * (1 + log (16 * l ^ 2)) * ‖g‖ := by
  have hl : 1 ≤ l := NeZero.pos l
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog : 0 ≤ log (16 * (l : ℝ) ^ 2) := log_nonneg (by nlinarith)
  have h := le_col hf (M := 4 * (1 + log (16 * l ^ 2)) * ‖g‖) (by positivity) fun c => by
    obtain ⟨ν, hν⟩ := twist (t := t) (a := a) (l := l) c
    refine ((steps c.succ).green_two hl hν (g := col c.succ g) (μ := μ) (κ := κ) (by rw [← col_Lap, h, col_dif, col_dif])).trans (mul_le_mul_of_nonneg_left (col_le _ _) (by positivity))
  linarith

end RH.BetterGauge

end

#print axioms RH.BetterGauge.twist
#print axioms RH.BetterGauge.kernel_sup
#print axioms RH.BetterGauge.kernel_div
#print axioms RH.BetterGauge.kernel_two
