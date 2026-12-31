import Vendor.Whole.Dec31.BetterGauge.Sums

/-!
# The kernels for a field of quaternions whose real part has mean zero

The lowest wave has a real part, which the twist does not see. Without a twist the constant wave survives every step of the walk; with it taken out, the walk kills the rest, after a number of steps of the size of the square of the longest side.

* `sum_shift`: the shifts of a function over the whole box add to its sum. **`mean_Q`**: so on a function with mean zero `‖Qⁿ g‖ ≤ 16 m ‖g‖/√(n+1)`, `m` a bound of the sides.
* **`cen_mix`**, **`cen_grad`**: for a field `f` with `∑ Re f = 0` and `Lap f = α + ∑_μ (β_μ − T_μ β_μ)`: `‖f‖ ≤ 256 m² ‖α‖ + 64 m ∑ ‖β_μ‖` and `‖f − T_ν f‖ ≤ 64 m ‖α‖ + 8 (1 + log 1024 m²) ∑ ‖β_μ‖`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.BetterGauge

open Real StatementsV3 RH.TwistedTorus Finset
open scoped Quaternion

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-! ## The shifts of an untwisted function -/

theorem eps_zero (μ : Fin 4) (x : BX t a l) : eps 0 μ x = 1 := by
  unfold eps
  split_ifs
  · fin_cases μ <;> rfl
  · rfl

theorem stp_zero_pow (μ : Fin 4) (j : ℕ) (g : BX t a l → ℝ) (x : BX t a l) : (stp 0 μ ^ j) g x = g ((shf t a l μ)^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ']
    show stp 0 μ ((stp 0 μ ^ j) g) x = _
    rw [stp_apply, ih, eps_zero, one_mul, Function.iterate_succ_apply]

theorem sum_rot {s : ℕ} [NeZero s] (f : Fin s → ℝ) (i : Fin s) : ∑ j : Fin s, f ((finRotate s)^[(j : ℕ)] i) = ∑ k, f k := by
  have h : ∀ j : Fin s, (finRotate s)^[(j : ℕ)] i = (finRotate s ^ (i : ℕ)) j := fun j => by
    conv_lhs => rw [← rot_iter i]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, rot_iter, Equiv.Perm.iterate_eq_pow]
  simp only [h]
  exact Equiv.sum_comp (finRotate s ^ (i : ℕ)) f

/-- The shift by `k` steps in the four directions. -/
def Tk (k : BX t a l) : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) := stp 0 0 ^ (k.1 : ℕ) * stp 0 1 ^ (k.2.1 : ℕ) * stp 0 2 ^ (k.2.2.1 : ℕ) * stp 0 3 ^ (k.2.2.2 : ℕ)

theorem Tk_apply (k : BX t a l) (g : BX t a l → ℝ) (x : BX t a l) :
    Tk k g x = g ((finRotate t)^[(k.1 : ℕ)] x.1, (finRotate a)^[(k.2.1 : ℕ)] x.2.1, (finRotate l)^[(k.2.2.1 : ℕ)] x.2.2.1, (finRotate l)^[(k.2.2.2 : ℕ)] x.2.2.2) := by
  show (stp 0 0 ^ (k.1 : ℕ)) ((stp 0 1 ^ (k.2.1 : ℕ)) ((stp 0 2 ^ (k.2.2.1 : ℕ)) ((stp 0 3 ^ (k.2.2.2 : ℕ)) g))) x = _
  rw [stp_zero_pow, stp_zero_pow, stp_zero_pow, stp_zero_pow, (iter_shf _ _).1, (iter_shf _ _).2.1, (iter_shf _ _).2.2.1, (iter_shf _ _).2.2.2]

/-- **The shifts add to the sum.** -/
theorem sum_shift (g : BX t a l → ℝ) (x : BX t a l) : ∑ k, Tk k g x = ∑ y, g y := by
  simp only [Tk_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_rot (fun y0 => ∑ k : Fin a × Fin l × Fin l, g (y0, (finRotate a)^[(k.1 : ℕ)] x.2.1, (finRotate l)^[(k.2.1 : ℕ)] x.2.2.1, (finRotate l)^[(k.2.2 : ℕ)] x.2.2.2)) x.1]
  refine sum_congr rfl fun y0 _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_rot (fun y1 => ∑ k : Fin l × Fin l, g (y0, y1, (finRotate l)^[(k.1 : ℕ)] x.2.2.1, (finRotate l)^[(k.2 : ℕ)] x.2.2.2)) x.2.1]
  refine sum_congr rfl fun y1 _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_rot (fun y2 => ∑ k : Fin l, g (y0, y1, y2, (finRotate l)^[(k : ℕ)] x.2.2.2)) x.2.2.1]
  refine sum_congr rfl fun y2 _ => ?_
  exact sum_rot (fun y3 => g (y0, y1, y2, y3)) x.2.2.2

section four

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

theorem four_dif {p q r s P : A} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) : ‖(1 - p * q * r * s) * P‖ ≤ ‖(1 - p) * P‖ + ‖(1 - q) * P‖ + ‖(1 - r) * P‖ + ‖(1 - s) * P‖ := by
  have e : (1 - p * q * r * s) * P = (1 - p) * P + p * ((1 - q) * P) + p * (q * ((1 - r) * P)) + p * (q * (r * ((1 - s) * P))) := by noncomm_ring
  have k : ∀ {x y : A}, ‖x‖ ≤ 1 → ‖x * y‖ ≤ ‖y‖ := fun h => (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (k hp))) ((k hp).trans (k hq)))) ((k hp).trans ((k hq).trans (k hr))))

end four

/-- The walk of the untwisted colour. -/
abbrev Q0 : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) := Q (stp 0) (bck 0)

theorem dif_Tk {m : ℕ} (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) (k : BX t a l) (n : ℕ) : ‖(1 - Tk k) * Q0 ^ n‖ ≤ 16 * m / √(n + 1) := by
  have h := steps (t := t) (a := a) (l := l) 0
  have hq : 0 < √((n : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have one : ∀ (μ : Fin 4) (j : ℕ), j ≤ m → ‖(1 - stp (t := t) (a := a) (l := l) 0 μ ^ j) * Q0 ^ n‖ ≤ 4 * m / √(n + 1) := fun μ j hj => by
    refine (h.pow_dif μ n j).trans ?_
    have : (j : ℝ) ≤ m := by exact_mod_cast hj
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]; linarith
  unfold Tk
  refine (four_dif (pow_le_one' (h.nu 0) _) (pow_le_one' (h.nu 1) _) (pow_le_one' (h.nu 2) _)).trans ?_
  have h0 := one 0 k.1 (k.1.2.le.trans ht)
  have h1 := one 1 k.2.1 (k.2.1.2.le.trans ha)
  have h2 := one 2 k.2.2.1 (k.2.2.1.2.le.trans hl)
  have h3 := one 3 k.2.2.2 (k.2.2.2.2.le.trans hl)
  have e : 16 * (m : ℝ) / √(n + 1) = 4 * m / √(n + 1) + 4 * m / √(n + 1) + 4 * m / √(n + 1) + 4 * m / √(n + 1) := by ring
  rw [e]
  exact add_le_add (add_le_add (add_le_add h0 h1) h2) h3

theorem Tk_comm (k : BX t a l) (n : ℕ) : Commute (Tk k) (Q0 ^ n) := by
  have h := steps (t := t) (a := a) (l := l) 0
  have one : ∀ (μ : Fin 4) (j : ℕ), Commute (stp (t := t) (a := a) (l := l) 0 μ ^ j) (Q0 ^ n) := fun μ j => (h.comm_Q (h.comm μ) (h.commv μ)).pow_pow j n
  exact (((one 0 _).mul_left (one 1 _)).mul_left (one 2 _)).mul_left (one 3 _)

/-- **On a function with mean zero the walk goes to zero.** -/
theorem mean_Q {m : ℕ} (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) {g : BX t a l → ℝ} (hg : ∑ y, g y = 0) (n : ℕ) : ‖(Q0 ^ n) g‖ ≤ 16 * m / √(n + 1) * ‖g‖ := by
  have hX : (0 : ℝ) < Fintype.card (BX t a l) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card (BX t a l) : ℝ) • (Q0 ^ n) g = ∑ k, ((1 - Tk k) * Q0 ^ n : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g := by
    have e : ∀ k : BX t a l, ((1 - Tk k) * Q0 ^ n : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g = (Q0 ^ n) g - (Q0 ^ n) (Tk k g) := fun k => by
      have := congrArg (fun T : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) => T g) (Tk_comm k n).eq
      show (Q0 ^ n) g - Tk k ((Q0 ^ n) g) = _
      exact congrArg (fun z => (Q0 ^ n) g - z) this
    have e2 : ∑ k : BX t a l, Tk k g = 0 := by
      funext x; rw [Finset.sum_apply, sum_shift, hg]; rfl
    simp only [e]
    have e3 : ∑ k : BX t a l, (Q0 ^ n) (Tk k g) = 0 := by rw [← map_sum, e2, map_zero]
    rw [sum_sub_distrib, e3, sub_zero, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  have h2 : ‖(Fintype.card (BX t a l) : ℝ) • (Q0 ^ n) g‖ ≤ Fintype.card (BX t a l) * (16 * m / √(n + 1) * ‖g‖) := by
    rw [h1]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (dif_Tk ht ha hl k n) (norm_nonneg _))).trans ?_)
    rw [card_univ, nsmul_eq_mul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hX] at h2
  exact le_of_mul_le_mul_left h2 hX

/-! ## Fields of quaternions -/

/-- The real part has mean zero. -/
def Cen (f : QS (BX t a l)) : Prop := ∑ x, (f x).re = 0

/-- `1024 m²` steps halve every colour of such a field. -/
theorem half_col {m : ℕ} (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) {f : QS (BX t a l)} (hf : Cen f) (c : Fin 4) :
    ‖(Q (stp c) (bck c) ^ (1024 * m ^ 2)) (col c f)‖ ≤ 1 / 2 * ‖col c f‖ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (NeZero.pos l) hl
  have hs : 32 * (m : ℝ) ≤ √(((1024 * m ^ 2 : ℕ) : ℝ) + 1) := by refine le_sqrt_of_sq_le ?_; push_cast; nlinarith
  have hs0 : 0 < √(((1024 * m ^ 2 : ℕ) : ℝ) + 1) := sqrt_pos.2 (by positivity)
  refine Fin.cases ?_ (fun c => ?_) c
  · refine (mean_Q ht ha hl (g := col 0 f) hf _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [div_le_iff₀ hs0]; linarith
  · obtain ⟨ν, hν⟩ := twist (t := t) (a := a) (l := l) c
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (((steps c.succ).Q_small hν _).trans ?_) (norm_nonneg _))
    have : (l : ℝ) ≤ m := by exact_mod_cast hl
    rw [div_le_iff₀ hs0]; linarith

/-- A field is at most twice its largest colour. -/
theorem le_col4 {f : QS (BX t a l)} {M : ℝ} (hM : 0 ≤ M) (h : ∀ c, ‖col c f‖ ≤ M) : ‖f‖ ≤ 2 * M := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_comp]
  have h1 : ∀ c : Fin 4, comp (f x) c ^ 2 ≤ M ^ 2 := fun c => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (col c f) x).trans (h c)) 2
  have h2 := Finset.sum_le_card_nsmul Finset.univ _ _ fun c _ => h1 c
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2; nlinarith

theorem col_add (c : Fin 4) (f g : QS (BX t a l)) : col c (f + g) = col c f + col c g := by
  funext x; exact map_add (cl c) (f x) (g x)

theorem col_sum {ι : Type*} (s : Finset ι) (c : Fin 4) (F : ι → QS (BX t a l)) : col c (∑ i ∈ s, F i) = ∑ i ∈ s, col c (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; funext x; exact map_zero (cl c)
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, col_add, ih]

/-- The source, colour by colour. -/
theorem col_source {f α : QS (BX t a l)} {β : Fin 4 → QS (BX t a l)} (h : (bg t a l).Lap f = α + ∑ μ, (β μ - (bg t a l).TL μ (β μ))) (c : Fin 4) :
    wv (stp c) (bck c) (col c f) = col c α + ∑ μ, (1 - stp c μ : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) (col c (β μ)) := by
  rw [← col_Lap, h, col_add, col_sum]
  simp only [col_dif]

theorem sqrt_steps (m : ℕ) : √((1024 * m ^ 2 : ℕ) : ℝ) = 32 * m := by
  push_cast; rw [show (1024 : ℝ) * m ^ 2 = (32 * m) ^ 2 by ring, sqrt_sq (by positivity)]

/-- **A field with `∑ Re f = 0` from its source.** -/
theorem cen_mix {m : ℕ} (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) {f α : QS (BX t a l)} {β : Fin 4 → QS (BX t a l)} (hf : Cen f) (h : (bg t a l).Lap f = α + ∑ μ, (β μ - (bg t a l).TL μ (β μ))) :
    ‖f‖ ≤ 256 * m ^ 2 * ‖α‖ + 64 * m * ∑ μ, ‖β μ‖ := by
  have h1 := le_col4 (f := f) (M := 128 * m ^ 2 * ‖α‖ + 32 * m * ∑ μ, ‖β μ‖) (by positivity) fun c => by
    have h2 := (steps (t := t) (a := a) (l := l) c).green_mix (half_col ht ha hl hf c) (col_source h c)
    rw [sqrt_steps] at h2
    refine h2.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun μ _ => col_le _ _) (by positivity)))
    push_cast
    calc _ = 128 * (m : ℝ) ^ 2 * ‖col c α‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (col_le _ _) (by positivity)
  linarith

theorem cen_dif {f : QS (BX t a l)} (ν : Fin 4) : Cen (f - (bg t a l).TL ν f) := by
  unfold Cen
  have h : ∀ x, ((f - (bg t a l).TL ν f) x).re = (f x).re - (f (shf t a l ν x)).re := fun x => by
    have h1 := congrFun (col_TL 0 ν f) x
    rw [stp_apply, eps_zero, one_mul] at h1
    show (f x - (bg t a l).TL ν f x).re = _
    rw [Quaternion.re_sub]; exact congrArg (fun z => (f x).re - z) h1
  simp only [h]
  rw [sum_sub_distrib, Equiv.sum_comp (shf t a l ν) fun x => (f x).re, sub_self]

/-- **Its differences from the same source.** -/
theorem cen_grad {m : ℕ} (ht : t ≤ m) (ha : a ≤ m) (hl : l ≤ m) {f α : QS (BX t a l)} {β : Fin 4 → QS (BX t a l)} (ν : Fin 4) (h : (bg t a l).Lap f = α + ∑ μ, (β μ - (bg t a l).TL μ (β μ))) :
    ‖f - (bg t a l).TL ν f‖ ≤ 64 * m * ‖α‖ + 8 * (1 + log (1024 * m ^ 2)) * ∑ μ, ‖β μ‖ := by
  have hm : 1 ≤ m := le_trans (NeZero.pos l) hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ log (1024 * (m : ℝ) ^ 2) := log_nonneg (by nlinarith)
  have h1 := le_col4 (f := f - (bg t a l).TL ν f) (M := 32 * m * ‖α‖ + 4 * (1 + log (1024 * m ^ 2)) * ∑ μ, ‖β μ‖) (by positivity) fun c => by
    have h0 := half_col ht ha hl (cen_dif (f := f) ν) c
    rw [col_dif] at h0 ⊢
    have h2 := (steps (t := t) (a := a) (l := l) c).green_grad (show 1 ≤ 1024 * m ^ 2 by nlinarith) ν h0 (col_source h c)
    rw [sqrt_steps] at h2
    push_cast at h2
    exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left (col_le _ _) (by positivity)) (mul_le_mul_of_nonneg_left (sum_le_sum fun μ _ => col_le _ _) (by positivity)))
  linarith

end RH.BetterGauge

end

#print axioms RH.BetterGauge.mean_Q
#print axioms RH.BetterGauge.cen_mix
#print axioms RH.BetterGauge.cen_grad
