import Vendor.Whole.Jan01.PairWaves.Reaction
import Vendor.Whole.Jan01.PairWaves.Spiral

/-!
# The tide of Kepler's pair is the one that it falls by

`Reaction.lean` has the tide of every kept stress in the odd half of its own field. Here the stress is that of Kepler's two bodies, and the tide is the one in the law of `Spiral.lean`.

* **`kepler_fifth`**: along every motion under Newton's pull the fifth change of `x_i x_j` is `fifth`, a number of the place and the velocity. Ellipses as well.
* `stress_scaled`, `unit_bound`: the stress of the pair at the size `r` is that of the unit pair at other scales.
* **`own_tide`**, **`own_pull`**: for every size of the orbit, at every place up to the distance `r` from the centre, the tide of the odd half of their own field pulls as `ownPull`, with the error `C r⁴Ω⁷`. The pull itself goes with `r²Ω⁵`, so what is left over is the part `(Ω r)²` of it, the square of the speed.
* **`tide_metric`**: the weak field with one entry, twice the potential of this tide, has the same tide, and half the slope of that entry is the pull.
* **`pull_pays`**: on the circle the work of this pull on the two bodies is minus `(32/5)(m₀m₁)²(m₀ + m₁)/r⁵`: what crosses the sky (`pair_loss`) is what the tide takes from the orbit.

**By hand.** That slow bodies move, seen from the centre, by the tide of the field they are in: for the field with one entry it is Newton's limit, and by `tide_gauge` a field with the same tide differs from it by a change of coordinates.
**What it is not.** The tide of bodies that already spiral: on a circle that shrinks slowly the tide is taken to be that of the circle they are on. The even half of the field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised RH.ShrinkingPair RH.ColeyProblems
open scoped ContDiff InnerProductSpace

/-! ## 1. Five changes along Newton's motion -/

section kepler
variable {M : ℝ} {x v : ℝ → E3}

/-- **The fifth change of `x_i x_j` along every motion under Newton's pull.** -/
theorem kepler_fifth (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-(M * ‖x t‖⁻¹ ^ 3) • x t) t) (h0 : ∀ t, x t ≠ 0) (i j : Fin 3) (t : ℝ) : deriv^[5] (fun t => x t i * x t j) t = fifth M (x t) (v t) i j := by
  have dx : ∀ (l : Fin 3) t, HasDerivAt (fun t => x t l) (v t l) t := fun l t => (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)
  have dv : ∀ (l : Fin 3) t, HasDerivAt (fun t => v t l) (-(M * ‖x t‖⁻¹ ^ 3) * x t l) t := fun l t => (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hv t)
  have dk : ∀ t, HasDerivAt (fun t => ‖x t‖⁻¹) (-(‖x t‖⁻¹ ^ 3 * ⟪x t, v t⟫_ℝ)) t := fun t => hasDerivWithinAt_univ.1 (hasDeriv_inv_norm (hx t).hasDerivWithinAt (h0 t))
  have dq : ∀ t, HasDerivAt (fun t => ⟪x t, v t⟫_ℝ) (‖v t‖ ^ 2 - M * ‖x t‖⁻¹) t := fun t => by
    have n0 : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 (h0 t)
    refine ((hx t).inner ℝ (hv t)).congr_deriv ?_
    rw [inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; field_simp; ring
  have du : ∀ t, HasDerivAt (fun t => ‖v t‖ ^ 2) (-2 * (M * ‖x t‖⁻¹ ^ 3) * ⟪x t, v t⟫_ℝ) t := fun t => by
    refine (hv t).norm_sq.congr_deriv ?_
    rw [inner_smul_right, real_inner_comm]; ring
  have dn : ∀ t, HasDerivAt (fun t => M * ‖x t‖⁻¹ ^ 3) (-3 * (M * ‖x t‖⁻¹ ^ 3) * ⟪x t, v t⟫_ℝ * ‖x t‖⁻¹ ^ 2) t := fun t => (((dk t).fun_pow 3).const_mul M).congr_deriv (by push_cast; ring)
  have d1 : deriv (fun t => x t i * x t j) = fun t => x t i * v t j + v t i * x t j := funext fun t => ((dx i t).fun_mul (dx j t)).deriv.trans (by ring)
  have dXV : ∀ t, HasDerivAt (fun t => x t i * v t j + v t i * x t j) (2 * (v t i * v t j) - 2 * (M * ‖x t‖⁻¹ ^ 3) * (x t i * x t j)) t := fun t => (((dx i t).fun_mul (dv j t)).fun_add ((dv i t).fun_mul (dx j t))).congr_deriv (by ring)
  have dXX : ∀ t, HasDerivAt (fun t => x t i * x t j) (x t i * v t j + v t i * x t j) t := fun t => ((dx i t).fun_mul (dx j t)).congr_deriv (by ring)
  have dVV : ∀ t, HasDerivAt (fun t => v t i * v t j) (-(M * ‖x t‖⁻¹ ^ 3) * (x t i * v t j + v t i * x t j)) t := fun t => ((dv i t).fun_mul (dv j t)).congr_deriv (by ring)
  have d2 : deriv (fun t => x t i * v t j + v t i * x t j) = fun t => 2 * (v t i * v t j) - 2 * (M * ‖x t‖⁻¹ ^ 3) * (x t i * x t j) := funext fun t => (dXV t).deriv
  have d3 : deriv (fun t => 2 * (v t i * v t j) - 2 * (M * ‖x t‖⁻¹ ^ 3) * (x t i * x t j)) = fun t => -4 * (M * ‖x t‖⁻¹ ^ 3) * (x t i * v t j + v t i * x t j) + 6 * (M * ‖x t‖⁻¹ ^ 3) * (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹ ^ 2) * (x t i * x t j) := funext fun t =>
    (((dVV t).const_mul 2).fun_sub (((dn t).const_mul 2).fun_mul (dXX t))).deriv.trans (by ring)
  have dqk : ∀ t, HasDerivAt (fun t => ⟪x t, v t⟫_ℝ * ‖x t‖⁻¹ ^ 2) (‖v t‖ ^ 2 * ‖x t‖⁻¹ ^ 2 - M * ‖x t‖⁻¹ ^ 3 - 2 * ⟪x t, v t⟫_ℝ ^ 2 * ‖x t‖⁻¹ ^ 4) t := fun t => ((dq t).fun_mul ((dk t).fun_pow 2)).congr_deriv (by push_cast; ring)
  have duk : ∀ t, HasDerivAt (fun t => ‖v t‖ ^ 2 * ‖x t‖⁻¹ ^ 2) (-2 * (M * ‖x t‖⁻¹ ^ 3) * ⟪x t, v t⟫_ℝ * ‖x t‖⁻¹ ^ 2 - 2 * ‖v t‖ ^ 2 * ⟪x t, v t⟫_ℝ * ‖x t‖⁻¹ ^ 4) t := fun t => ((du t).fun_mul ((dk t).fun_pow 2)).congr_deriv (by push_cast; ring)
  have d4 : deriv (fun t => -4 * (M * ‖x t‖⁻¹ ^ 3) * (x t i * v t j + v t i * x t j) + 6 * (M * ‖x t‖⁻¹ ^ 3) * (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹ ^ 2) * (x t i * x t j)) = fun t => -8 * (M * ‖x t‖⁻¹ ^ 3) * (v t i * v t j) + 18 * (M * ‖x t‖⁻¹ ^ 3) * (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹ ^ 2) * (x t i * v t j + v t i * x t j)
      + (2 * (M * ‖x t‖⁻¹ ^ 3) ^ 2 + 6 * (M * ‖x t‖⁻¹ ^ 3) * (‖v t‖ ^ 2 * ‖x t‖⁻¹ ^ 2) - 30 * (M * ‖x t‖⁻¹ ^ 3) * (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹ ^ 2) ^ 2) * (x t i * x t j) := funext fun t =>
    ((((dn t).const_mul (-4)).fun_mul (dXV t)).fun_add ((((dn t).const_mul 6).fun_mul (dqk t)).fun_mul (dXX t))).deriv.trans (by ring)
  have d5 := ((((dn t).const_mul (-8)).fun_mul (dVV t)).fun_add ((((dn t).const_mul 18).fun_mul (dqk t)).fun_mul (dXV t))).fun_add (((((dn t).fun_pow 2).const_mul 2).fun_add (((dn t).const_mul 6).fun_mul (duk t))).fun_sub (((dn t).const_mul 30).fun_mul ((dqk t).fun_pow 2)) |>.fun_mul (dXX t))
  show deriv (deriv (deriv (deriv (deriv fun t => x t i * x t j)))) t = _
  rw [d1, d2, d3, d4]
  refine d5.deriv.trans ?_
  rw [fifth]; push_cast; ring
end kepler

/-! ## 2. The pair at every size -/

/-- Reading at another scale: times `c`, lengths `1/r`. -/
def readL (c r : ℝ) : Coord 4 →L[ℝ] Coord 4 := ContinuousLinearMap.pi fun a => (if a = 0 then c else r⁻¹) • ContinuousLinearMap.proj a

theorem readL_eq (c r : ℝ) (q : Coord 4) : readL c r q = ev (c * q 0) (r⁻¹ • space q) := by
  funext a; refine Fin.cases ?_ (fun i => ?_) a
  · simp [readL, ev_zero]
  · simp [readL, ev_succ, Fin.succ_ne_zero]

theorem readL_d {c r κ : ℝ} {F G : Coord 4 → ℝ} (hG : Differentiable ℝ G) (e : ∀ q, F q = κ * G (readL c r q)) (a : Fin 4) (q : Coord 4) : coordPartial a F q = κ * (if a = 0 then c else r⁻¹) * coordPartial a G (readL c r q) := by
  have h : fderiv ℝ (fun q => G (readL c r q)) q = (fderiv ℝ G (readL c r q)).comp (readL c r) := ((hG _).hasFDerivAt.comp q (readL c r).hasFDerivAt).fderiv
  rw [show F = fun q => κ * G (readL c r q) from funext e, coordPartial_const_mul, coordPartial, h, ContinuousLinearMap.comp_apply, mul_assoc]
  congr 1
  rw [coordPartial, ← smul_eq_mul, ← map_smul]
  congr 1; funext b
  by_cases hb : b = a
  · subst hb; simp only [readL, ContinuousLinearMap.coe_pi']; split_ifs <;> simp
  · simp only [readL, ContinuousLinearMap.coe_pi']; split_ifs <;> simp [hb]

theorem readL_late {c r κ : ℝ} {F G : Coord 4 → ℝ} (hG : Src G) (e : ∀ q, F q = κ * G (readL c r q)) (n : ℕ) (q : Coord 4) : late n F q = κ * c ^ n * late n G (readL c r q) := by
  induction n generalizing q with
  | zero => rw [late_zero, late_zero, e, pow_zero, mul_one]
  | succ n ih => rw [late_succ, late_succ, readL_d ((hG.late n).diff) ih 0 q, if_pos rfl]; ring

section pair
variable {m : Fin 2 → ℝ} {χ : Coord 3 → ℝ}

/-- The sizes of the parts of the stress. -/
def partSize (c r : ℝ) (a b : Fin 4) : ℝ := (r ^ 3)⁻¹ * ((if a = 0 then 1 else r * c) * (if b = 0 then 1 else r * c))

theorem stress_scaled {r Ω W c : ℝ} (hr : 0 < r) (hc : W * c = Ω) (h1 : c ^ 2 * r ^ 3 = 1) (a b : Fin 4) (q : Coord 4) : pairStress m χ r Ω q a b = partSize c r a b * bodies m χ (body m 1 W) (readL c r q) a b := by
  have pl : ∀ a, place (body m r Ω (q 0) a) = r • place (body m 1 W (c * q 0) a) := fun a => by rw [body_scaled hc]; rfl
  have cancel : ∀ v w : Coord 3, r⁻¹ • (v - r • w) = r⁻¹ • v - w := fun v w => by rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have lm : ∀ a, lumpOf (scaled3 χ r) (body m r Ω) a q = (r ^ 3)⁻¹ * lumpOf χ (body m 1 W) a (ev (c * q 0) (r⁻¹ • space q)) := fun a => by
    simp only [lumpOf, lump, scaled3, space_ev, ev_zero, pl, cancel]
  rw [readL_eq]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · rw [pairStress, bodies_00, bodies_00, partSize]; simp only [lm, if_true, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  · rw [pairStress, bodies_0s, bodies_0s, partSize]; simp only [lm, vel_scaled hc, ev_zero, if_true, Fin.succ_ne_zero, if_false, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  · rw [pairStress, bodies_s0, bodies_s0, partSize]; simp only [lm, vel_scaled hc, ev_zero, if_true, Fin.succ_ne_zero, if_false, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  · have s : partSize c r i.succ j.succ = (r ^ 4)⁻¹ := by
      have c2 : c ^ 2 = (r ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left h1
      rw [partSize]; simp only [Fin.succ_ne_zero, if_false]
      calc _ = (r ^ 3)⁻¹ * r ^ 2 * c ^ 2 := by ring
        _ = _ := by rw [c2]; field_simp
    rw [s]; exact pull_scaled hr hc h1 i j q

theorem iter_slice {f w : Coord 4 → ℝ} (hf : Src f) (hw : ContDiff ℝ ∞ w) (h0 : ∀ q, coordPartial 0 w q = 0) (n : ℕ) : deriv^[n] (slice fun q => w q * f q) = slice fun q => w q * late n f q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; funext t
    rw [(hasDerivAt_slice ((hf.late n).mul hw) t).deriv]
    congr 1; funext q
    rw [coordPartial_mul (hw.differentiable (by simp) q) ((hf.late n).diff q), h0, zero_mul, zero_add, late_succ]

theorem iter_add_const (f : ℝ → ℝ) (c : ℝ) (n : ℕ) : deriv^[n + 1] (fun t => f t + c) = deriv^[n + 1] f := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; congr 1; funext t; exact deriv_add_const _

theorem iter_const_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) : deriv^[n] (fun t => c * f t) = fun t => c * deriv^[n] f t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; funext t; exact deriv_const_mul_field _

/-- The velocities of the pair on its circle. -/
def bodyRate (m : Fin 2 → ℝ) (r Ω t : ℝ) (a : Fin 2) : E3 := arm m r a • dir' Ω t

theorem line_circle (hm : ∀ i, 0 < m i) (r Ω t : ℝ) : body m r Ω t 0 - body m r Ω t 1 = r • dir Ω t ∧ bodyRate m r Ω t 0 - bodyRate m r Ω t 1 = r • dir' Ω t := by
  have s := arm_sub hm r
  constructor
  · rw [body, body, ← sub_smul]; congr 1; linarith
  · rw [bodyRate, bodyRate, ← sub_smul]; congr 1; linarith

/-- **The fifth change of the pair's second moment**, on Kepler's circle. -/
theorem pair_quint (hm : ∀ i, 0 < m i) (hχ : Shape χ) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (i j : Fin 3) (t : ℝ) :
    quint (pairStress m χ r Ω) i j t = m 0 * m 1 / (m 0 + m 1) * fifth (m 0 + m 1) (body m r Ω t 0 - body m r Ω t 1) (bodyRate m r Ω t 0 - bodyRate m r Ω t 1) i j := by
  have hT := pair_stress (χ := χ) hm hχ hr hk
  have h0 : ∀ t k, ∑ a, m a * place (body m r Ω t a) k = 0 := fun t k => by
    have h := first_cancels hm hr Ω t
    have := congrArg (fun v : E3 => v k) h
    simpa [place, Fin.sum_univ_two] using this
  have e := bodies_moment (scaled_shape hχ hr) (pair_moves hm hr hk) (pair_bounded r Ω) h0 i j
  have f : secondMoment (pairStress m χ r Ω) i j = fun t => pairMoment m r Ω i j t + (∑ a, m a) * ∫ y, y i * y j * scaled3 χ r y := e
  have w0 : ∀ q, coordPartial 0 (fun q : Coord 4 => q i.succ * q j.succ) q = 0 := fun q => by
    rw [coordPartial_mul (by fun_prop) (by fun_prop), coordPartial_coord, coordPartial_coord]; simp [(Fin.succ_ne_zero _).symm]
  have g := iter_slice (hT.src 0 0) (w := fun q => q i.succ * q j.succ) (by fun_prop) w0 5
  have q5 : quint (pairStress m χ r Ω) i j t = deriv^[5] (secondMoment (pairStress m χ r Ω) i j) t := (congrFun g t).symm
  obtain ⟨l1, l2⟩ := line_circle hm r Ω t
  rw [q5, f, iter_add_const _ _ 4, l1, l2]
  have p : pairMoment m r Ω i j = fun t => m 0 * m 1 / (m 0 + m 1) * ((r • dir Ω t) i * (r • dir Ω t) j) := funext fun t => by
    rw [second_adds hm]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have nx : ∀ t, ‖r • dir Ω t‖ = r := fun t => by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg hr.le]
  rw [p, iter_const_mul]
  show m 0 * m 1 / (m 0 + m 1) * deriv^[5] (fun t => (r • dir Ω t) i * (r • dir Ω t) j) t = _
  congr 1
  refine kepler_fifth (M := m 0 + m 1) (x := fun t => r • dir Ω t) (v := fun t => r • dir' Ω t) (fun t => (hasDerivAt_dir Ω t).fun_const_smul r) (fun t => ?_) (fun t => smul_ne_zero hr.ne' (dir_ne Ω t)) i j t
  refine ((hasDerivAt_dir' Ω t).fun_const_smul r).congr_deriv ?_
  rw [nx, smul_smul, smul_smul, ← hk]; congr 1; field_simp

/-- One bound for every change of every part of the stress of the unit pair that is used. -/
theorem unit_bound (hm : ∀ i, 0 < m i) (hχ : Shape χ) {W : ℝ} (hW : 0 < W) (hW2 : W ^ 2 = m 0 + m 1) : ∃ A K : ℝ, 1 ≤ A ∧ 0 ≤ K ∧ (∀ a b q, bodies m χ (body m 1 W) q a b ≠ 0 → ‖space q‖ ≤ A) ∧
    ∀ n ∈ Finset.range 8, ∀ k l a b q, |late n (coordPartial k (coordPartial l fun q => bodies m χ (body m 1 W) q a b)) q| ≤ K := by
  have hT := bodies_stress (x := body m 1 W) hχ (pair_moves hm one_pos (by rw [hW2]; ring)) (pair_bounded 1 W)
  have tT : ∀ a b, Turns (2 * Real.pi / W) fun q => bodies m χ (body m 1 W) q a b := fun a b => bodies_turn hW a b
  have hP : 0 < 2 * Real.pi / W := by positivity
  have tl : ∀ {f : Coord 4 → ℝ} (n : ℕ), Turns (2 * Real.pi / W) f → Turns (2 * Real.pi / W) (late n f) := fun {f} n h => by
    induction n with
    | zero => exact h
    | succ n ih => rw [late_succ]; exact ih.d 0
  choose B _ B0 _ hB _ using fun a b => (tT a b).bound (hT.src a b) hP
  choose _ K _ K0 _ hK using fun (n : ℕ) (k l a b : Fin 4) => (tl n (((tT a b).d l).d k)).bound ((((hT.src a b).d l).d k).late n) hP
  have top : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ), (∀ i, 0 ≤ f i) → ∀ i, f i ≤ ∑ i, f i := fun f h i => Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ i)
  refine ⟨1 + ∑ x : Fin 4 × Fin 4, B x.1 x.2, ∑ n ∈ Finset.range 8, ∑ x : (Fin 4 × Fin 4) × Fin 4 × Fin 4, K n x.1.1 x.1.2 x.2.1 x.2.2, by linarith [Finset.sum_nonneg fun (x : Fin 4 × Fin 4) (_ : x ∈ Finset.univ) => B0 x.1 x.2], Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun x _ => K0 _ _ _ _ _, fun a b q hq => ?_, fun n hn k l a b q => ?_⟩
  · have h := hB a b (q 0) (space q) (by rw [ev_eta]; exact hq)
    linarith [top (fun x : Fin 4 × Fin 4 => B x.1 x.2) (fun x => B0 _ _) (a, b)]
  · have h := hK n k l a b (q 0) (space q)
    rw [ev_eta] at h
    exact h.trans ((top (fun x : (Fin 4 × Fin 4) × Fin 4 × Fin 4 => K n x.1.1 x.1.2 x.2.1 x.2.2) (fun x => K0 _ _ _ _ _) ((k, l), (a, b))).trans (Finset.single_le_sum (f := fun n => ∑ x : (Fin 4 × Fin 4) × Fin 4 × Fin 4, K n x.1.1 x.1.2 x.2.1 x.2.2) (fun n _ => Finset.sum_nonneg fun x _ => K0 _ _ _ _ _) hn))

/-- **The tide of their own field on Kepler's pair, at every size**: two fifths of the fifth change of their second moment without its trace, at every place up to the distance `r` from the centre, with the error `C r⁴Ω⁷`. The tide itself is of the size `r²Ω⁵`, so the error is the part `(Ω r)²` of it, the square of the speed. -/
theorem own_tide (hm : ∀ i, 0 < m i) (hχ : Shape χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r Ω : ℝ, 0 < r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ x : Coord 3, ‖x‖ ≤ r → ∀ (i j : Fin 3) (t : ℝ),
    |tideOf (unbar (ownOdd (pairStress m χ r Ω))) i j (ev t x) - 2 / 5 * (m 0 * m 1 / (m 0 + m 1) * fifth (m 0 + m 1) (body m r Ω t 0 - body m r Ω t 1) (bodyRate m r Ω t 0 - bodyRate m r Ω t 1) i j
      - one3 i j / 3 * ∑ k, m 0 * m 1 / (m 0 + m 1) * fifth (m 0 + m 1) (body m r Ω t 0 - body m r Ω t 1) (bodyRate m r Ω t 0 - bodyRate m r Ω t 1) k k)| ≤ C * (r ^ 4 * Ω ^ 7) := by
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  obtain ⟨W, hWd⟩ : ∃ W, W = √(m 0 + m 1) := ⟨_, rfl⟩
  have hW : 0 < W := by rw [hWd]; exact Real.sqrt_pos.2 hM
  have hW2 : W ^ 2 = m 0 + m 1 := by rw [hWd]; exact Real.sq_sqrt hM.le
  obtain ⟨A, K, A1, K0, hA, hK⟩ := unit_bound hm hχ hW hW2
  refine ⟨17 * (K * (2 * A) ^ 3 * (6 * A) ^ 6 / W ^ 7), by positivity, fun r Ω hr hΩ hk x hx i j t => ?_⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = Ω / W := ⟨_, rfl⟩
  have hc : W * c = Ω := by rw [hcd]; field_simp
  have c0 : 0 < c := by rw [hcd]; exact div_pos hΩ hW
  have h1 : c ^ 2 * r ^ 3 = 1 := by rw [hcd, div_pow, hW2, div_mul_eq_mul_div, hk, div_self hM.ne']
  have hT := pair_stress (χ := χ) hm hχ hr hk
  have hU := bodies_stress (x := body m 1 W) hχ (pair_moves hm one_pos (by rw [hW2]; ring)) (pair_bounded 1 W)
  have sc := fun a b => stress_scaled (m := m) (χ := χ) hr hc h1 a b
  have supp : ∀ a b q, pairStress m χ r Ω q a b ≠ 0 → ‖space q‖ ≤ r * A := fun a b q hq => by
    rw [sc] at hq
    have h := hA a b _ (right_ne_zero_of_mul hq)
    rw [readL_eq, space_ev, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr] at h; exact h
  -- every change at the size `r`, from the unit pair
  have all : ∀ n ∈ Finset.range 8, ∀ k l a b q, |late n (coordPartial k (coordPartial l fun q => pairStress m χ r Ω q a b)) q| ≤ |partSize c r a b * (if l = 0 then c else r⁻¹) * (if k = 0 then c else r⁻¹) * c ^ n| * K := fun n hn k l a b q => by
    have d1 := readL_d (hU.src a b).diff (sc a b) l
    have d2 := readL_d ((hU.src a b).d l).diff d1 k
    rw [readL_late (((hU.src a b).d l).d k) d2 n q, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK n hn k l a b _) (abs_nonneg _)
  have n0 : ∀ k : Fin 3, k.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero
  have six : (6 * A) ^ 4 ≤ (6 * A) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have two : (6 * A) ^ 2 ≤ (6 * A) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E, E = K * (2 * A) ^ 3 * (6 * A) ^ 6 * (r ^ 4 * c ^ 7) := ⟨_, rfl⟩
  have fin : ∀ {s : ℝ} {N : ℕ}, (6 * A) ^ N ≤ (6 * A) ^ 6 → 0 ≤ s → s * r ^ 3 * r ^ N = r ^ 4 * c ^ 7 → (2 * (r * A)) ^ 3 * (|s| * K * (6 * (r * A)) ^ N) ≤ E := fun {s N} h6 s0 e => by
    rw [abs_of_nonneg s0, hE]
    calc (2 * (r * A)) ^ 3 * (s * K * (6 * (r * A)) ^ N) = K * (2 * A) ^ 3 * (6 * A) ^ N * (s * r ^ 3 * r ^ N) := by rw [show 6 * (r * A) = r * (6 * A) by ring, mul_pow r]; ring
      _ = K * (2 * A) ^ 3 * (6 * A) ^ N * (r ^ 4 * c ^ 7) := by rw [e]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity)
  have z := own_tide_near hT (A := r * A) (E := E) (by positivity) supp
    (Ca := |(r ^ 3)⁻¹ * r⁻¹ * r⁻¹ * c ^ 7| * K) (fun i j q => (all 7 (by decide) i.succ j.succ 0 0 q).trans (le_of_eq (by simp only [partSize, n0, if_true, if_false, mul_one])))
    (Cb := |(r ^ 3)⁻¹ * c * c * c ^ 5| * K) (fun q => (all 5 (by decide) 0 0 0 0 q).trans (le_of_eq (by simp only [partSize, if_true, mul_one])))
    (Cc := |(r ^ 3)⁻¹ * (r * c) * r⁻¹ * c * c ^ 5| * K) (fun i j q => (all 5 (by decide) 0 i.succ 0 j.succ q).trans (le_of_eq (by simp only [partSize, n0, if_true, if_false, one_mul])))
    (Cd := |(r ^ 3)⁻¹ * (r * c * (r * c)) * c * c * c ^ 3| * K) (fun i j q => (all 3 (by decide) 0 0 i.succ j.succ q).trans (le_of_eq (by simp only [partSize, n0, if_true, if_false])))
    (Ce := |(r ^ 3)⁻¹ * (r * c * (r * c)) * r⁻¹ * r⁻¹ * c ^ 5| * K) (fun i j k q => (all 5 (by decide) i.succ j.succ k.succ k.succ q).trans (le_of_eq (by simp only [partSize, n0, if_false])))
    ?_ ?_ ?_ ?_ ?_ (hx.trans (le_mul_of_one_le_right hr.le A1)) i j t
  · simp only [pair_quint hm hχ hr hk] at z
    refine z.trans (le_of_eq ?_)
    rw [hE, hcd]; field_simp
  · exact fin le_rfl (by positivity) (by field_simp)
  · exact fin six (by positivity) (by field_simp)
  · exact fin six (by positivity) (by field_simp)
  · exact fin two (by positivity) (by field_simp)
  · exact fin six (by positivity) (by field_simp)

/-! ## 3. The pull of the tide -/

/-- **The tide of their own field pulls as the law of the fall says**: on whatever is at the place `y` from the centre it is `ownPull`, up to the same part `(Ω r)²`. -/
theorem own_pull (hm : ∀ i, 0 < m i) (hχ : Shape χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r Ω : ℝ, 0 < r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ x : Coord 3, ‖x‖ ≤ r → ∀ (y : E3) (i : Fin 3) (t : ℝ),
    |(-∑ j, tideOf (unbar (ownOdd (pairStress m χ r Ω))) i j (ev t x) * y j) - ownPull m (body m r Ω t) (bodyRate m r Ω t) y i| ≤ C * (r ^ 4 * Ω ^ 7) * ‖y‖ := by
  obtain ⟨C, C0, h⟩ := own_tide hm hχ
  refine ⟨3 * C, by positivity, fun r Ω hr hΩ hk x hx y i t => ?_⟩
  have b := fun j => h r Ω hr hΩ hk x hx i j t
  set F := fun i j => m 0 * m 1 / (m 0 + m 1) * fifth (m 0 + m 1) (body m r Ω t 0 - body m r Ω t 1) (bodyRate m r Ω t 0 - bodyRate m r Ω t 1) i j with hF
  have o : ∑ j, one3 i j * y j = y i := by rw [Finset.sum_eq_single i (fun j _ hj => by rw [one3, if_neg (Ne.symm hj), zero_mul]) (fun h => absurd (Finset.mem_univ i) h), one3, if_pos rfl, one_mul]
  have e : ownPull m (body m r Ω t) (bodyRate m r Ω t) y i = -∑ j, 2 / 5 * (F i j - one3 i j / 3 * ∑ k, F k k) * y j := by
    show -(2 / 5) * ((∑ j, F i j * y j) - (∑ k, F k k) / 3 * y i) = _
    have s : ∑ j, 2 / 5 * (F i j - one3 i j / 3 * ∑ k, F k k) * y j = 2 / 5 * ((∑ j, F i j * y j) - (∑ k, F k k) / 3 * ∑ j, one3 i j * y j) := by
      rw [Finset.mul_sum _ _ ((∑ k, F k k) / 3), ← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [s, o]; ring
  rw [e, ← neg_add', ← sub_eq_add_neg, abs_neg, ← Finset.sum_sub_distrib]
  have yb : ∀ j, |y j| ≤ ‖y‖ := fun j => by have := PiLp.norm_apply_le y j; rwa [Real.norm_eq_abs] at this
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => C * (r ^ 4 * Ω ^ 7) * ‖y‖) fun j _ => ?_).trans (le_of_eq (by simp; ring)))
  rw [← sub_mul, abs_mul]
  exact mul_le_mul (b j) (yb j) (abs_nonneg _) (by positivity)

/-- The weak field whose only entry is twice the potential of a tide. -/
def tideMetric (F : Fin 3 → Fin 3 → ℝ) : MetricField 4 := fun q => Matrix.of fun a b => if a = 0 ∧ b = 0 then -(2 / 5) * ∑ k : Fin 3, ∑ l : Fin 3, (F k l - one3 k l / 3 * ∑ n, F n n) * (q k.succ * q l.succ) else 0

/-- **What such a tide does to slow bodies**: the field with only this potential has the tide `(2/5)(F − ⅓ tr)`, and the pull in it, half the slope of `h₀₀`, is `tidePull F`. By `tide_gauge` no change of coordinates takes the tide away. -/
theorem tide_metric {F : Fin 3 → Fin 3 → ℝ} (hF : ∀ i j, F i j = F j i) (q : Coord 4) :
    (∀ i j, tideOf (tideMetric F) i j q = 2 / 5 * (F i j - one3 i j / 3 * ∑ n, F n n)) ∧ ∀ i : Fin 3, 1 / 2 * coordPartial i.succ (fun q => tideMetric F q 0 0) q = tidePull F (WithLp.toLp 2 (space q)) i := by
  have F10 := hF 1 0; have F20 := hF 2 0; have F21 := hF 2 1
  have z : ∀ a b : Fin 4, ¬(a = 0 ∧ b = 0) → (fun q => tideMetric F q a b) = fun _ => 0 := fun a b h => funext fun q => by simp only [tideMetric, Matrix.of_apply, if_neg h]
  have n0 : ∀ k : Fin 3, k.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero
  have h00 : (fun q => tideMetric F q 0 0) = fun q => ∑ x : Fin 3 × Fin 3, (-(2 / 5) * (F x.1 x.2 - one3 x.1 x.2 / 3 * ∑ n, F n n)) * (q x.1.succ * q x.2.succ) := funext fun q => by
    simp only [tideMetric, Matrix.of_apply, and_self, if_true, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  have d1 : ∀ i : Fin 3, coordPartial i.succ (fun q => tideMetric F q 0 0) = fun q => ∑ x : Fin 3 × Fin 3, (-(2 / 5) * (F x.1 x.2 - one3 x.1 x.2 / 3 * ∑ n, F n n)) * (one3 i x.1 * q x.2.succ + one3 i x.2 * q x.1.succ) := fun i => funext fun q => by
    rw [h00, coordPartial_sum Finset.univ fun x _ => by fun_prop]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coordPartial_const_mul, coordPartial_mul (by fun_prop) (by fun_prop), coord_d, coord_d]; simp only [one3]; ring
  have d2 : ∀ i j : Fin 3, coordPartial i.succ (coordPartial j.succ fun q => tideMetric F q 0 0) q = ∑ x : Fin 3 × Fin 3, (-(2 / 5) * (F x.1 x.2 - one3 x.1 x.2 / 3 * ∑ n, F n n)) * (one3 j x.1 * one3 i x.2 + one3 j x.2 * one3 i x.1) := fun i j => by
    rw [d1, coordPartial_sum Finset.univ fun x _ => by fun_prop]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coordPartial_const_mul, coordPartial_add (by fun_prop) (by fun_prop), coordPartial_const_mul, coordPartial_const_mul, coord_d, coord_d]; simp only [one3]
  have c0 : ∀ a b : Fin 4, coordPartial a (coordPartial b fun _ : Coord 4 => (0 : ℝ)) q = 0 := fun a b => by
    rw [show coordPartial b (fun _ : Coord 4 => (0 : ℝ)) = fun _ => 0 from funext fun q => by simp [coordPartial]]; simp [coordPartial]
  constructor
  · intro i j
    rw [tideOf, z i.succ j.succ (fun h => n0 _ h.1), z 0 j.succ (fun h => n0 _ h.2), z 0 i.succ (fun h => n0 _ h.2), c0, c0, c0, d2]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fintype.sum_prod_type, Fin.sum_univ_three, one3_table, F10, F20, F21] <;> ring
  · intro i
    rw [congrFun (d1 i) q]
    show _ = -(2 / 5) * ((∑ j, F i j * q j.succ) - (∑ k, F k k) / 3 * q i.succ)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fintype.sum_prod_type, Fin.sum_univ_three, one3_table, F10, F20, F21] <;> ring

/-- **What the tide takes from the two bodies is what crosses the sky.** -/
theorem pull_pays (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (t : ℝ) :
    ∑ a, m a * ⟪bodyRate m r Ω t a, ownPull m (body m r Ω t) (bodyRate m r Ω t) (body m r Ω t a)⟫_ℝ = -(32 / 5 * (m 0 * m 1) ^ 2 * (m 0 + m 1) / r ^ 5) := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  obtain ⟨l1, l2⟩ := line_circle hm r Ω t
  have x0 : r • dir Ω t ≠ 0 := smul_ne_zero hr.ne' (dir_ne Ω t)
  have nx : ‖r • dir Ω t‖ = r := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg hr.le]
  have nv : ‖r • dir' Ω t‖ ^ 2 = r ^ 2 * Ω ^ 2 := by rw [norm_smul, mul_pow, norm_dir_rate, Real.norm_eq_abs, sq_abs]
  have xv : ⟪r • dir Ω t, r • dir' Ω t⟫_ℝ = 0 := by
    obtain ⟨a, b, c⟩ := dir_coord Ω t
    obtain ⟨a', b', c'⟩ := dir'_coord Ω t
    rw [inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three, a, b, c, a', b', c']; simp; right; ring
  have P : ∀ a, ownPull m (body m r Ω t) (bodyRate m r Ω t) (body m r Ω t a) = arm m 1 a • (m 0 * m 1 / (m 0 + m 1)) • (tideA (m 0 + m 1) (r • dir Ω t) (r • dir' Ω t) • (r • dir Ω t) + tideB (m 0 + m 1) (r • dir Ω t) (r • dir' Ω t) • (r • dir' Ω t)) := fun a => by
    have b : body m r Ω t a = arm m 1 a • (r • dir Ω t) := by rw [body, arm_scaled m r a, smul_smul, mul_comm]
    rw [b, ownPull, l1, l2, tidePull_smul, tide_drag x0]
  have V : ∀ a, bodyRate m r Ω t a = arm m 1 a • (r • dir' Ω t) := fun a => by rw [bodyRate, arm_scaled m r a, smul_smul, mul_comm]
  have B : tideB (m 0 + m 1) (r • dir Ω t) (r • dir' Ω t) = -(32 / 5) * (Ω ^ 4 * r ^ 2) := by rw [tideB, nx, nv, xv, ← hk]; field_simp; ring
  have G : ∀ (α A B ν : ℝ) (X V : E3), ⟪α • V, α • ν • (A • X + B • V)⟫_ℝ = α ^ 2 * ν * (A * ⟪X, V⟫_ℝ + B * ‖V‖ ^ 2) := fun α A B ν X V => by
    rw [inner_smul_left, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm X V, conj_trivial]; ring
  have a0 : arm m 1 0 = m 1 / (m 0 + m 1) := by simp [arm]
  have a1 : arm m 1 1 = -(m 0 / (m 0 + m 1)) := by simp [arm]
  have O9 : Ω ^ 6 * r ^ 9 = (m 0 + m 1) ^ 3 := by rw [← hk]; ring
  have mass : m 0 * (m 1 / (m 0 + m 1)) ^ 2 + m 1 * (m 0 / (m 0 + m 1)) ^ 2 = m 0 * m 1 / (m 0 + m 1) := by field_simp; ring
  rw [Fin.sum_univ_two, P, P, V, V, G, G, a0, a1, xv, nv, B]
  have s : m 0 * ((m 1 / (m 0 + m 1)) ^ 2 * (m 0 * m 1 / (m 0 + m 1)) * (tideA (m 0 + m 1) (r • dir Ω t) (r • dir' Ω t) * 0 + -(32 / 5) * (Ω ^ 4 * r ^ 2) * (r ^ 2 * Ω ^ 2))) +
      m 1 * ((-(m 0 / (m 0 + m 1))) ^ 2 * (m 0 * m 1 / (m 0 + m 1)) * (tideA (m 0 + m 1) (r • dir Ω t) (r • dir' Ω t) * 0 + -(32 / 5) * (Ω ^ 4 * r ^ 2) * (r ^ 2 * Ω ^ 2))) =
      (m 0 * (m 1 / (m 0 + m 1)) ^ 2 + m 1 * (m 0 / (m 0 + m 1)) ^ 2) * (m 0 * m 1 / (m 0 + m 1)) * (-(32 / 5) * (Ω ^ 6 * r ^ 9) / r ^ 5) := by field_simp; ring
  rw [s, mass, O9]; field_simp

end pair
end RH.PairWaves

end

#print axioms RH.PairWaves.kepler_fifth
#print axioms RH.PairWaves.stress_scaled
#print axioms RH.PairWaves.pair_quint
#print axioms RH.PairWaves.own_tide
#print axioms RH.PairWaves.own_pull
#print axioms RH.PairWaves.tide_metric
#print axioms RH.PairWaves.pull_pays
