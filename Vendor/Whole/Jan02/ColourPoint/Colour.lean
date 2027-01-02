import Vendor.Whole.Jan02.ColourPoint.Compact

/-!
# `SU(2)` fields at one point of space: the commutator holds them in

Fields constant in space are three vectors `A₀, A₁, A₂ ∈ ℝ³`, `x (i, a)` the component `a` of `A_i`. Their energy at the coupling `g` is
`(g²/2) ∫ |∇f|² + (1/2g²) ∫ Σ |A_i × A_j|² |f|²`.

* `flat`: fields of every size that line up have no potential energy: classically nothing holds them.
* `hold`: `∫ (∂_k w − w²) |f|² ≤ ∫ |∂_k f|²` for every smooth real `w`, from a square.
* **`commutator_holds`**: `2 Σ_j ∫ ρ_j |f|² ≤ ∫ |∇f|² + ∫ Σ |A_i × A_j|² |f|²`, with `ρ_j = |A_j|²/√(1 + |A_j|²) ≥ |A_j| − 1`. At right angles to `A_j`
  the field is an oscillator of rate `|A_j|`, and its least energy is the wall.
* **`colour_compact`**: so the states of bounded energy are compact at every coupling.
* **`energy_floor`**: and the energy is at least a fixed positive part of `‖f‖²`.

B. Simon, *Some quantum operators with discrete spectrum but classically continuous spectrum* (1983).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourPoint

open MeasureTheory Filter Topology Complex Set RH.GravityLaw.ManyPoints
open scoped InnerProductSpace ContDiff ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-! ## 1. A lower bound from a square -/

theorem pd_mulP (k : ι) {w m : (ι → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) (hm : ContDiff ℝ ∞ m)
    (h : ∀ x, HasDerivAt (fun t : ℝ => w (x + t • Pi.single k 1)) (m x) 0) (f : Test ι) :
    pd k (mulP w hw f) = mulP m hm f + mulP w hw (pd k f) := by
  refine Subtype.ext (funext fun x => ?_)
  have dw : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
  have e : fderiv ℝ w x (Pi.single k 1) = m x := by
    rw [← dw.lineDeriv_eq_fderiv]; exact (h x).deriv
  have h1 : HasFDerivAt (fun y => (w y : ℂ)) (ofRealCLM.comp (fderiv ℝ w x)) x := ofRealCLM.hasFDerivAt.comp x dw.hasFDerivAt
  have h2 := (h1.mul (diff f x).hasFDerivAt).fderiv
  show fderiv ℝ (fun y => (w y : ℂ) * f.1 y) x (Pi.single k 1) = (m x : ℂ) * f.1 x + (w x : ℂ) * (pd k f).1 x
  rw [show (fun y => (w y : ℂ) * f.1 y) = (fun y => (w y : ℂ)) * f.1 from rfl, h2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, e, ofRealCLM_apply, smul_eq_mul, pd_apply]
  ring

/-- The product of a smooth function with a density is integrable. -/
theorem integrable_dens {w : (ι → ℝ) → ℝ} (hw : Continuous w) (f : Test ι) : Integrable fun x => w x * ‖f.1 x‖ ^ 2 :=
  (hw.mul ((cont f).norm.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (cpt f) fun x hx => by
      show w x * ‖f.1 x‖ ^ 2 = 0
      rw [image_eq_zero_of_notMem_tsupport hx]; simp)

theorem inner_mulP {w : (ι → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) (f : Test ι) : (⟪toSt f, toSt (mulP w hw f)⟫_ℂ).re = ∫ x, w x * ‖f.1 x‖ ^ 2 := by
  rw [inner_toSt]
  have e : ∀ x, conj (f.1 x) * (mulP w hw f).1 x = ((w x * ‖f.1 x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    show conj (f.1 x) * ((w x : ℂ) * f.1 x) = _
    rw [mul_left_comm, conj_mul']; push_cast; rfl
  simp only [e]
  rw [integral_complex_ofReal, ofReal_re]

theorem norm_mulP {w : (ι → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) (f : Test ι) : ‖toSt (mulP w hw f)‖ ^ 2 = ∫ x, w x ^ 2 * ‖f.1 x‖ ^ 2 := by
  rw [norm_toSt]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show ‖(w x : ℂ) * f.1 x‖ ^ 2 = _
  rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **A lower bound for the motion from a square**: `0 ≤ ∫ |∂_k f + w f|²`. -/
theorem hold (k : ι) {w m : (ι → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) (hm : ContDiff ℝ ∞ m)
    (h : ∀ x, HasDerivAt (fun t : ℝ => w (x + t • Pi.single k 1)) (m x) 0) (f : Test ι) :
    ∫ x, (m x - w x ^ 2) * ‖f.1 x‖ ^ 2 ≤ ∫ x, ‖(pd k f).1 x‖ ^ 2 := by
  have h1 := @norm_add_sq ℂ _ _ _ _ (toSt (pd k f)) (toSt (mulP w hw f))
  have h2 : ⟪toSt f, toSt (pd k (mulP w hw f))⟫_ℂ = -⟪toSt (pd k f), toSt (mulP w hw f)⟫_ℂ := pd_adj k f _
  rw [pd_mulP k hw hm h, map_add, inner_add_right, mulP_adj w hw f (pd k f), ← inner_conj_symm (toSt (mulP w hw f))] at h2
  have h3 := congrArg Complex.re h2
  rw [add_re, neg_re, conj_re, inner_mulP hm f] at h3
  have h4 : 0 ≤ ‖toSt (pd k f) + toSt (mulP w hw f)‖ ^ 2 := sq_nonneg _
  rw [h1, norm_mulP, norm_toSt] at h4
  have h5 : RCLike.re ⟪toSt (pd k f), toSt (mulP w hw f)⟫_ℂ = (⟪toSt (pd k f), toSt (mulP w hw f)⟫_ℂ).re := rfl
  rw [h5] at h4
  have h6 : ∫ x, (m x - w x ^ 2) * ‖f.1 x‖ ^ 2 = (∫ x, m x * ‖f.1 x‖ ^ 2) - ∫ x, w x ^ 2 * ‖f.1 x‖ ^ 2 := by
    rw [← integral_sub (integrable_dens hm.continuous f) (integrable_dens (w := fun x => w x ^ 2) (hw.continuous.pow 2) f)]
    exact integral_congr_ae (.of_forall fun x => sub_mul _ _ _)
  rw [h6]
  linarith

/-! ## 2. Three vectors -/

/-- The fields at one point: the component `a` of `A_i` at `(i, a)`. -/
abbrev Nine := Fin 3 × Fin 3

/-- The component `c` of `A_{j+1} × A_j`. -/
def cr (p : Nine) (x : Nine → ℝ) : ℝ := x (p.1 + 1, p.2 + 1) * x (p.1, p.2 + 2) - x (p.1 + 1, p.2 + 2) * x (p.1, p.2 + 1)

theorem smooth_cr (p : Nine) : ContDiff ℝ ∞ (cr p) := by unfold cr; fun_prop

/-- **Classically nothing holds the field**: three fields along one colour have no potential energy, at any size. -/
theorem flat (v n : Fin 3 → ℝ) (t : ℝ) (p : Nine) : cr p (fun q => t * v q.1 * n q.2) = 0 := by unfold cr; ring

/-- `|A_j|²`. -/
def nn (j : Fin 3) (x : Nine → ℝ) : ℝ := ∑ c, x (j, c) ^ 2

/-- `A_j · A_{j+1}`. -/
def dt (j : Fin 3) (x : Nine → ℝ) : ℝ := ∑ c, x (j, c) * x (j + 1, c)

/-- `√(1 + |A_j|²)`. -/
def rt (j : Fin 3) (x : Nine → ℝ) : ℝ := √(1 + nn j x)

/-- The wall: `|A_j|²/√(1 + |A_j|²)`. -/
def wall (j : Fin 3) (x : Nine → ℝ) : ℝ := nn j x / rt j x

theorem nn_nonneg (j : Fin 3) (x : Nine → ℝ) : 0 ≤ nn j x := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem rt_pos (j : Fin 3) (x : Nine → ℝ) : 0 < rt j x := Real.sqrt_pos.2 (by linarith [nn_nonneg j x])
theorem rt_sq (j : Fin 3) (x : Nine → ℝ) : rt j x ^ 2 = 1 + nn j x := Real.sq_sqrt (by linarith [nn_nonneg j x])
theorem wall_nonneg (j : Fin 3) (x : Nine → ℝ) : 0 ≤ wall j x := div_nonneg (nn_nonneg j x) (rt_pos j x).le

theorem smooth_nn (j : Fin 3) : ContDiff ℝ ∞ (nn j) := by unfold nn; fun_prop
theorem smooth_dt (j : Fin 3) : ContDiff ℝ ∞ (dt j) := by unfold dt; fun_prop
theorem smooth_rt (j : Fin 3) : ContDiff ℝ ∞ (rt j) :=
  (contDiff_const.add (smooth_nn j)).sqrt fun x => by linarith [nn_nonneg j x]
theorem smooth_wall (j : Fin 3) : ContDiff ℝ ∞ (wall j) := (smooth_nn j).div (smooth_rt j) fun x => (rt_pos j x).ne'

/-- The wall grows like the field. -/
theorem le_wall (p : Nine) (x : Nine → ℝ) : |x p| - 1 ≤ wall p.1 x := by
  have h1 : x p ^ 2 ≤ nn p.1 x := Finset.single_le_sum (f := fun c => x (p.1, c) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p.2)
  have h2 := rt_sq p.1 x
  have h3 := rt_pos p.1 x
  have h4 : |x p| ≤ rt p.1 x := abs_le_of_sq_le_sq (by linarith) h3.le
  have h5 : 1 ≤ rt p.1 x := by nlinarith [nn_nonneg p.1 x]
  rw [wall, le_div_iff₀ h3]
  nlinarith

/-- The slope of the oscillator at right angles to `A_j`. -/
def ww (p : Nine) (x : Nine → ℝ) : ℝ := (nn p.1 x * x (p.1 + 1, p.2) - dt p.1 x * x p) / rt p.1 x

/-- Its derivative. -/
def mm (p : Nine) (x : Nine → ℝ) : ℝ := (nn p.1 x - x p ^ 2) / rt p.1 x

theorem smooth_ww (p : Nine) : ContDiff ℝ ∞ (ww p) :=
  (((smooth_nn p.1).mul (by fun_prop)).sub ((smooth_dt p.1).mul (by fun_prop))).div (smooth_rt p.1) fun x => (rt_pos p.1 x).ne'

theorem smooth_mm (p : Nine) : ContDiff ℝ ∞ (mm p) :=
  ((smooth_nn p.1).sub (by fun_prop)).div (smooth_rt p.1) fun x => (rt_pos p.1 x).ne'

theorem ww_line (p : Nine) (x : Nine → ℝ) (t : ℝ) : ww p (x + t • Pi.single (p.1 + 1, p.2) 1) = ww p x + t * mm p x := by
  have hn : nn p.1 (x + t • Pi.single (p.1 + 1, p.2) 1) = nn p.1 x := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (fun h => by simpa using congrArg Prod.fst h), smul_zero, add_zero]
  have hp : (x + t • Pi.single (p.1 + 1, p.2) 1 : Nine → ℝ) p = x p := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (fun h => by simpa using congrArg Prod.fst h), smul_zero, add_zero]
  have hq : (x + t • Pi.single (p.1 + 1, p.2) 1 : Nine → ℝ) (p.1 + 1, p.2) = x (p.1 + 1, p.2) + t := by simp
  have hd : dt p.1 (x + t • Pi.single (p.1 + 1, p.2) 1) = dt p.1 x + t * x p := by
    unfold dt
    have e : ∀ c, (x + t • Pi.single (p.1 + 1, p.2) 1 : Nine → ℝ) (p.1, c) * (x + t • Pi.single (p.1 + 1, p.2) 1 : Nine → ℝ) (p.1 + 1, c) =
        x (p.1, c) * x (p.1 + 1, c) + if c = p.2 then t * x p else 0 := fun c => by
      have h1 : (x + t • Pi.single (p.1 + 1, p.2) 1 : Nine → ℝ) (p.1, c) = x (p.1, c) := by
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (fun h => by simpa using congrArg Prod.fst h), smul_zero, add_zero]
      rw [h1]
      split_ifs with h
      · subst h; rw [hq]; ring
      · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (fun h' => h (congrArg Prod.snd h')), smul_zero, add_zero, add_zero]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : rt p.1 (x + t • Pi.single (p.1 + 1, p.2) 1) = rt p.1 x := by rw [rt, hn, rt]
  have h0 := (rt_pos p.1 x).ne'
  rw [ww, hr, hn, hd, hp, hq, ww, mm]
  field_simp
  ring

/-- **The rate at right angles is the wall, less the square of the commutator.** -/
theorem wall_pointwise (j : Fin 3) (x : Nine → ℝ) : 2 * wall j x - ∑ c, cr (j, c) x ^ 2 ≤ ∑ c, (mm (j, c) x - ww (j, c) x ^ 2) := by
  have h0 := rt_pos j x
  have h1 := rt_sq j x
  have h2 := nn_nonneg j x
  have a : ∑ c, mm (j, c) x = 2 * wall j x := by
    simp only [mm, wall, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    show ((3 : ℕ) * nn j x - nn j x) / rt j x = _
    push_cast; ring
  have b : ∑ c, ww (j, c) x ^ 2 = nn j x / (1 + nn j x) * ∑ c, cr (j, c) x ^ 2 := by
    simp only [ww, div_pow, h1, ← Finset.sum_div]
    rw [div_mul_eq_mul_div]
    congr 1
    simp only [nn, dt, cr, Fin.sum_univ_three, Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    ring
  have c : 0 ≤ ∑ c, cr (j, c) x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d : nn j x / (1 + nn j x) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rw [Finset.sum_sub_distrib, a, b]
  nlinarith

/-- The square of the commutators, summed over the states. -/
def comm (f : Test Nine) : ℝ := ∑ p, ∫ x, cr p x ^ 2 * ‖f.1 x‖ ^ 2

/-- **The commutator holds the field**: the field at right angles to `A_j` is an oscillator of rate `|A_j|`. -/
theorem commutator_holds (f : Test Nine) : 2 * ∑ j, ∫ x, wall j x * ‖f.1 x‖ ^ 2 ≤ grad f + comm f := by
  have h : ∀ j, 2 * (∫ x, wall j x * ‖f.1 x‖ ^ 2) - ∑ c, ∫ x, cr (j, c) x ^ 2 * ‖f.1 x‖ ^ 2 ≤ ∑ c, ∫ x, ‖(pd (j + 1, c) f).1 x‖ ^ 2 := by
    intro j
    have i1 := integrable_dens (smooth_wall j).continuous f
    have i2 : ∀ c, Integrable fun x => cr (j, c) x ^ 2 * ‖f.1 x‖ ^ 2 := fun c => integrable_dens ((smooth_cr (j, c)).continuous.pow 2) f
    have i3 : ∀ c, Integrable fun x => (mm (j, c) x - ww (j, c) x ^ 2) * ‖f.1 x‖ ^ 2 := fun c =>
      integrable_dens ((smooth_mm (j, c)).continuous.sub ((smooth_ww (j, c)).continuous.pow 2)) f
    calc 2 * (∫ x, wall j x * ‖f.1 x‖ ^ 2) - ∑ c, ∫ x, cr (j, c) x ^ 2 * ‖f.1 x‖ ^ 2
        = ∫ x, (2 * wall j x - ∑ c, cr (j, c) x ^ 2) * ‖f.1 x‖ ^ 2 := by
          rw [← integral_const_mul, ← integral_finset_sum _ fun c _ => i2 c, ← integral_sub (i1.const_mul 2) (integrable_finset_sum _ fun c _ => i2 c)]
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only [sub_mul, Finset.sum_mul, mul_assoc]
      _ ≤ ∫ x, ∑ c, (mm (j, c) x - ww (j, c) x ^ 2) * ‖f.1 x‖ ^ 2 := by
          refine integral_mono (integrable_dens (w := fun x => 2 * wall j x - ∑ c, cr (j, c) x ^ 2) ?_ f) (integrable_finset_sum _ fun c _ => i3 c) fun x => ?_
          · exact (continuous_const.mul (smooth_wall j).continuous).sub (continuous_finset_sum _ fun c _ => (smooth_cr (j, c)).continuous.pow 2)
          simp only [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (wall_pointwise j x) (sq_nonneg _)
      _ = ∑ c, ∫ x, (mm (j, c) x - ww (j, c) x ^ 2) * ‖f.1 x‖ ^ 2 := integral_finset_sum _ fun c _ => i3 c
      _ ≤ _ := Finset.sum_le_sum fun c _ => hold (j + 1, c) (smooth_ww (j, c)) (smooth_mm (j, c)) (fun x => by
          simp only [ww_line (j, c) x]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (mm (j, c) x)).const_add (ww (j, c) x)) f
  have h0 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
  have e1 : ∑ j : Fin 3, ∑ c, ∫ x, ‖(pd (j + 1, c) f).1 x‖ ^ 2 = grad f := by
    rw [grad, Fintype.sum_prod_type]; exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun j => ∑ c, ∫ x, ‖(pd (j, c) f).1 x‖ ^ 2
  have e2 : ∑ j, ∑ c, ∫ x, cr (j, c) x ^ 2 * ‖f.1 x‖ ^ 2 = comm f := by rw [comm, Fintype.sum_prod_type]
  rw [e1, e2] at h0
  linarith

/-! ## 3. Every coupling -/

/-- **`SU(2)` at one point of space, at the coupling `g`**: `−(g²/2) Δ + (1/2g²) Σ |A_i × A_j|²`. -/
def colour (g : ℝ) : Pot Nine Nine where
  s := g / √2
  P p x := 1 / (√2 * g) * cr p x
  smooth p := contDiff_const.mul (smooth_cr p)

/-- The energy of a test function. -/
theorem colour_energy (g : ℝ) (f : Test Nine) : energy (colour g) (ofTest (colour g) f) = g ^ 2 / 2 * grad f + 1 / (2 * g ^ 2) * comm f := by
  rw [energy_ofTest]
  congr 1
  · show (g / √2) ^ 2 * _ = _
    rw [div_pow, Real.sq_sqrt zero_le_two]; rfl
  · rw [comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show (1 / (√2 * g) * cr p x) ^ 2 * _ = _
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring

theorem comm_nonneg (f : Test Nine) : 0 ≤ comm f := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

/-- The wall at every coupling. -/
theorem colour_wall {g : ℝ} (hg : 0 < g) : ∃ c : ℝ, 0 < c ∧ ∀ f : Test Nine, c * (grad f + comm f) ≤ energy (colour g) (ofTest (colour g) f) := by
  refine ⟨min (g ^ 2 / 2) (1 / (2 * g ^ 2)), lt_min (by positivity) (by positivity), fun f => ?_⟩
  rw [colour_energy, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (grad_nonneg f)) (mul_le_mul_of_nonneg_right (min_le_right _ _) (comm_nonneg f))

theorem integral_wall_nonneg (j : Fin 3) (f : Test Nine) : 0 ≤ ∫ x, wall j x * ‖f.1 x‖ ^ 2 :=
  integral_nonneg fun x => mul_nonneg (wall_nonneg j x) (sq_nonneg _)

/-- **The energy confines**, at every coupling. -/
theorem colour_confines {g : ℝ} (hg : 0 < g) : Confines (colour g) := by
  intro ε hε
  obtain ⟨c, hc, h⟩ := colour_wall hg
  refine ⟨1 + 1 / (2 * c * ε), fun f => ?_⟩
  have h1 := commutator_holds f
  have h2 := h f
  have h3 : energy (colour g) (ofTest (colour g) f) ≤ ‖ofTest (colour g) f‖ ^ 2 := by
    rw [norm_eq_energy]; linarith [sq_nonneg ‖(form (colour g)).emb (ofTest (colour g) f)‖]
  set R : ℝ := 1 / (2 * c * ε) with hR
  have hR0 : 0 < R := by positivity
  have i : ∀ j, Integrable fun x => wall j x * ‖f.1 x‖ ^ 2 := fun j => integrable_dens (smooth_wall j).continuous f
  have h4 : R * ∫ x in outside Nine (1 + R), ‖f.1 x‖ ^ 2 ≤ ∑ j, ∫ x, wall j x * ‖f.1 x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_finset_sum _ fun j _ => i j]
    refine le_trans (setIntegral_mono_on ((integrable_sq f).const_mul R).integrableOn (integrable_finset_sum _ fun j _ => i j).integrableOn
      (measurableSet_outside _) fun x hx => ?_) (setIntegral_le_integral (integrable_finset_sum _ fun j _ => i j)
        (.of_forall fun x => Finset.sum_nonneg fun j _ => mul_nonneg (wall_nonneg j x) (sq_nonneg _)))
    obtain ⟨p, hp⟩ := hx
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => wall j x * ‖f.1 x‖ ^ 2) (fun j _ => mul_nonneg (wall_nonneg j x) (sq_nonneg _)) (Finset.mem_univ p.1))
    exact mul_le_mul_of_nonneg_right (by linarith [le_wall p x]) (sq_nonneg _)
  have h5 : 2 * c * (R * ∫ x in outside Nine (1 + R), ‖f.1 x‖ ^ 2) ≤ ‖ofTest (colour g) f‖ ^ 2 := by nlinarith
  calc ∫ x in outside Nine (1 + R), ‖f.1 x‖ ^ 2 = ε * (2 * c * (R * ∫ x in outside Nine (1 + R), ‖f.1 x‖ ^ 2)) := by rw [hR]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hε.le

/-- **States of bounded energy are compact**, at every coupling. -/
theorem colour_compact {g : ℝ} (hg : 0 < g) : IsCompactOperator (form (colour g)).emb :=
  compact_form _ (div_pos hg (Real.sqrt_pos.2 zero_lt_two)).ne' (colour_confines hg)

/-! ## 4. The energy is never small -/

/-- A slope for one coordinate. -/
def w1 (x : Nine → ℝ) : ℝ := 1 / 24 * (x (0, 0) / √(1 + x (0, 0) ^ 2))

/-- Its derivative. -/
def m1 (x : Nine → ℝ) : ℝ := 1 / 24 * (1 / (√(1 + x (0, 0) ^ 2) * (1 + x (0, 0) ^ 2)))

theorem one_add_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

theorem smooth_root : ContDiff ℝ ∞ fun x : Nine → ℝ => √(1 + x (0, 0) ^ 2) :=
  (by fun_prop : ContDiff ℝ ∞ fun x : Nine → ℝ => 1 + x (0, 0) ^ 2).sqrt fun x => (one_add_pos _).ne'

theorem smooth_w1 : ContDiff ℝ ∞ w1 :=
  contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞ fun x : Nine → ℝ => x (0, 0)).div smooth_root fun x => (Real.sqrt_pos.2 (one_add_pos _)).ne')

theorem smooth_m1 : ContDiff ℝ ∞ m1 :=
  contDiff_const.mul (contDiff_const.div (smooth_root.mul (by fun_prop)) fun x => (mul_pos (Real.sqrt_pos.2 (one_add_pos _)) (one_add_pos _)).ne')

theorem slope_line (r : ℝ) : HasDerivAt (fun t : ℝ => (r + t) / √(1 + (r + t) ^ 2)) (1 / (√(1 + r ^ 2) * (1 + r ^ 2))) 0 := by
  have h0 := one_add_pos r
  have h1 : HasDerivAt (fun t : ℝ => r + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add r
  have h2 : HasDerivAt (fun t : ℝ => 1 + (r + t) ^ 2) (2 * r) 0 := by
    simpa using (h1.pow 2).const_add 1
  have h3 := h2.sqrt (by simpa using h0.ne')
  have h4 := h1.div h3 (by simpa using (Real.sqrt_pos.2 h0).ne')
  refine h4.congr_deriv ?_
  simp only [add_zero]
  have h5 := Real.sq_sqrt h0.le
  have h6 := (Real.sqrt_pos.2 h0)
  set q := √(1 + r ^ 2)
  rw [← h5]
  field_simp
  nlinarith

/-- Near the middle the motion costs, far out the wall does. -/
theorem floor_pointwise (x : Nine → ℝ) : 1 / 600 ≤ m1 x - w1 x ^ 2 + wall 0 x := by
  have hw := le_wall (0, 0) x
  have hw0 := wall_nonneg 0 x
  simp only at hw
  unfold m1 w1
  set r := x (0, 0)
  have h0 := one_add_pos r
  have h5 := Real.sq_sqrt h0.le
  have h6 := Real.sqrt_pos.2 h0
  have e : (1 / 24 * (r / √(1 + r ^ 2))) ^ 2 = 1 / 576 * (r ^ 2 / (1 + r ^ 2)) := by rw [mul_pow, div_pow r, h5]; norm_num
  have h7 : r ^ 2 / (1 + r ^ 2) ≤ 1 := (div_le_one h0).2 (by linarith)
  have h8 : 0 ≤ 1 / 24 * (1 / (√(1 + r ^ 2) * (1 + r ^ 2))) := by positivity
  rw [e]
  by_cases hr : |r| ≤ 1 + 1 / 100
  · have h9 : r ^ 2 ≤ 1.0201 := by
      rw [← sq_abs]; nlinarith [abs_nonneg r]
    have h10 : √(1 + r ^ 2) ≤ 1.43 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    have h11 : √(1 + r ^ 2) * (1 + r ^ 2) ≤ 3 := by nlinarith
    have h12 : 1 / 3 ≤ 1 / (√(1 + r ^ 2) * (1 + r ^ 2)) := one_div_le_one_div_of_le (by positivity) h11
    linarith
  · push Not at hr
    linarith

/-- **The energy is at least a fixed part of the state**: lined up or not, the vacuum costs energy, at every coupling. -/
theorem energy_floor {g : ℝ} (hg : 0 < g) : ∃ c : ℝ, 0 < c ∧ ∀ u : Dom (colour g), c * ‖(form (colour g)).emb u‖ ^ 2 ≤ energy (colour g) u := by
  obtain ⟨c, hc, h⟩ := colour_wall hg
  refine ⟨c / 1200, by positivity, fun u => ?_⟩
  refine (dense_ofTest (colour g)).induction_on (p := fun u => c / 1200 * ‖(form (colour g)).emb u‖ ^ 2 ≤ energy (colour g) u) u
    (isClosed_le (by fun_prop) (by unfold energy; fun_prop)) fun f => ?_
  have h1 := commutator_holds f
  have h2 := h f
  have h3 := hold (0, 0) smooth_w1 smooth_m1 (fun x => by
    have := (slope_line (x (0, 0))).const_mul (1 / 24)
    refine (this.congr_of_eventuallyEq (.of_forall fun t => ?_))
    simp [w1]) f
  have h4 : ∫ x, ‖(pd (0, 0) f).1 x‖ ^ 2 ≤ grad f :=
    Finset.single_le_sum (f := fun k => ∫ x, ‖(pd k f).1 x‖ ^ 2) (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ (0, 0))
  have h5 : ∫ x, wall 0 x * ‖f.1 x‖ ^ 2 ≤ ∑ j, ∫ x, wall j x * ‖f.1 x‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ∫ x, wall j x * ‖f.1 x‖ ^ 2) (fun j _ => integral_wall_nonneg j f) (Finset.mem_univ 0)
  have i1 : Integrable fun x => (m1 x - w1 x ^ 2) * ‖f.1 x‖ ^ 2 := integrable_dens (smooth_m1.continuous.sub (smooth_w1.continuous.pow 2)) f
  have i2 := integrable_dens (smooth_wall 0).continuous f
  have h6 : 1 / 600 * ‖toSt f‖ ^ 2 ≤ (∫ x, (m1 x - w1 x ^ 2) * ‖f.1 x‖ ^ 2) + ∫ x, wall 0 x * ‖f.1 x‖ ^ 2 := by
    rw [norm_toSt, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono ((integrable_sq f).const_mul _) (i1.add i2) fun x => ?_
    have := mul_le_mul_of_nonneg_right (floor_pointwise x) (sq_nonneg ‖f.1 x‖)
    simpa [add_mul] using this
  have h7 : 0 ≤ comm f := comm_nonneg f
  have h8 : 0 ≤ grad f := grad_nonneg f
  show c / 1200 * ‖toSt f‖ ^ 2 ≤ _
  have h9 : 1 / 600 * ‖toSt f‖ ^ 2 ≤ 2 * (grad f + comm f) := by linarith
  nlinarith

end RH.ColourPoint

end
