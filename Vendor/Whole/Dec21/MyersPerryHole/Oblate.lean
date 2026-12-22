import Vendor.Whole.Dec21.MyersPerryHole.Spacetime
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The oblate radius of the equal-spin metric

Coordinates `(t, z, w)`, `w ∈ ℝ^n`. The radius `rr a x` is the positive root `r` of `|w|²/(r² + a²) + z²/r² = 1`, and
`cc a x = z/r`. The spacetime `dom a` is where `r > 0`: everything except the ball `z = 0`, `|w| ≤ |a|`.

* `wsq_eq`: `|w|² = (r² + a²)(1 − c²)`; `rr_unique`: `r` is the only positive root.
* `hasPD_rr`, `hasPD_cc`: the gradients of `r` and `c`, with `P = r² + a²`, `S = r² + a² c²`.
* `sum_rr_rr`, `sum_rr_cc`, `sum_cc_cc`, `sum_ddr`, `sum_ddc`: `|∇r|² = P/S`, `∇r·∇c = 0`, `|∇c|² = (1 − c²)/S`,
  `Δr = N r/S`, `Δc = −N c/S` with `N = dim w`.

On the proof path: the horizon of the equal-spin black hole is a level set of `rr` (`RH.MPHole.region_eq`).
-/

set_option autoImplicit false

namespace RH.MPHole

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `|w|² + z² − a²`. -/
def bb (a : ℝ) (x : Ix n → ℝ) : ℝ := (∑ i, x (Sum.inr i) ^ 2) + x (Sum.inl 1) ^ 2 - a ^ 2

/-- The root `√(b² + 4a²z²)` in the formula for `r²`. -/
noncomputable def root (a : ℝ) (x : Ix n → ℝ) : ℝ := √(bb a x ^ 2 + 4 * a ^ 2 * x (Sum.inl 1) ^ 2)

/-- The oblate radius `r = √((b + √(b² + 4a²z²))/2)`. -/
noncomputable def rr (a : ℝ) (x : Ix n → ℝ) : ℝ := √((bb a x + root a x) / 2)

/-- `c = z/r`, the cosine of the polar angle. -/
noncomputable def cc (a : ℝ) (x : Ix n → ℝ) : ℝ := x (Sum.inl 1) / rr a x

/-- The spacetime: the points of positive radius. -/
def dom (a : ℝ) : Set (Ix n → ℝ) := {x | 0 < rr a x}

/-- `P = r² + a²`. -/
noncomputable def PP (a : ℝ) (x : Ix n → ℝ) : ℝ := rr a x ^ 2 + a ^ 2

/-- `S = r² + a² c²`. -/
noncomputable def SS (a : ℝ) (x : Ix n → ℝ) : ℝ := rr a x ^ 2 + a ^ 2 * cc a x ^ 2

variable {a : ℝ} {x : Ix n → ℝ}

theorem continuous_bb : Continuous (bb (n := n) a) := by unfold bb; fun_prop

theorem continuous_root : Continuous (root (n := n) a) := by
  have := continuous_bb (n := n) (a := a)
  unfold root; fun_prop

theorem continuous_rr : Continuous (rr (n := n) a) := by
  have := continuous_bb (n := n) (a := a)
  have := continuous_root (n := n) (a := a)
  unfold rr; fun_prop

theorem isOpen_dom : IsOpen (dom (n := n) a) := isOpen_lt continuous_const continuous_rr

theorem rr_nonneg : 0 ≤ rr a x := Real.sqrt_nonneg _

theorem root_sq : root a x ^ 2 = bb a x ^ 2 + 4 * a ^ 2 * x (Sum.inl 1) ^ 2 := Real.sq_sqrt (by positivity)

theorem rr_sq : rr a x ^ 2 = (bb a x + root a x) / 2 := by
  refine Real.sq_sqrt ?_
  have h : |bb a x| ≤ root a x := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * x (Sum.inl 1))])
  have := neg_abs_le (bb a x)
  linarith

theorem z_eq (hx : x ∈ dom a) : x (Sum.inl 1) = rr a x * cc a x := by
  have : rr a x ≠ 0 := ne_of_gt hx
  unfold cc; field_simp

theorem root_eq (hx : x ∈ dom a) : root a x = SS a x := by
  have h0 : 0 < rr a x := hx
  have h1 := rr_sq (a := a) (x := x)
  have h2 := root_sq (a := a) (x := x)
  rw [z_eq hx] at h2
  have h3 : root a x = 2 * rr a x ^ 2 - bb a x := by linarith
  have h4 : rr a x ^ 2 * (rr a x ^ 2 - bb a x - a ^ 2 * cc a x ^ 2) = 0 := by rw [h3] at h2; linarith
  have h5 : rr a x ^ 2 - bb a x - a ^ 2 * cc a x ^ 2 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h (by positivity)
    · exact h
  unfold SS; linarith

theorem PP_pos (hx : x ∈ dom a) : 0 < PP a x := by
  have h0 : 0 < rr a x := hx
  unfold PP; positivity

theorem SS_pos (hx : x ∈ dom a) : 0 < SS a x := by
  have h0 : 0 < rr a x := hx
  unfold SS; positivity

/-- `|w|² = (r² + a²)(1 − c²)`. -/
theorem wsq_eq (hx : x ∈ dom a) : ∑ i, x (Sum.inr i) ^ 2 = PP a x * (1 - cc a x ^ 2) := by
  have h1 := rr_sq (a := a) (x := x)
  have h2 := root_eq hx
  have h3 := z_eq hx
  have h4 : bb a x = (∑ i, x (Sum.inr i) ^ 2) + (rr a x * cc a x) ^ 2 - a ^ 2 := by rw [← h3]; rfl
  unfold SS at h2; unfold PP
  linear_combination -h4 - 2 * h1 - h2

theorem cc_sq_le (hx : x ∈ dom a) : cc a x ^ 2 ≤ 1 := by
  have h := wsq_eq hx
  have h1 : 0 ≤ ∑ i, x (Sum.inr i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [h] at h1
  have := (mul_nonneg_iff_of_pos_left (PP_pos hx)).1 h1
  linarith

/-- `r² ≤ |w|² + z² ≤ r² + a²`. -/
theorem spaceSq_eq (hx : x ∈ dom a) : spaceSq x = rr a x ^ 2 + a ^ 2 * (1 - cc a x ^ 2) := by
  unfold spaceSq
  rw [wsq_eq hx, z_eq hx]; unfold PP; ring

/-- **`r` is the only positive root** of `|w|² r² + z² (r² + a²) = r² (r² + a²)`. -/
theorem rr_unique {R : ℝ} (hR : 0 < R)
    (h : (∑ i, x (Sum.inr i) ^ 2) * R ^ 2 + x (Sum.inl 1) ^ 2 * (R ^ 2 + a ^ 2) = R ^ 2 * (R ^ 2 + a ^ 2)) : rr a x = R := by
  have h1 : root a x = 2 * R ^ 2 - bb a x := by
    have hnn : 0 ≤ 2 * R ^ 2 - bb a x := by
      have : R ^ 2 * (R ^ 2 - bb a x) = a ^ 2 * x (Sum.inl 1) ^ 2 := by unfold bb; linear_combination -h
      have h2 : 0 ≤ R ^ 2 - bb a x := by
        by_contra hc
        push Not at hc
        have : R ^ 2 * (R ^ 2 - bb a x) < 0 := mul_neg_of_pos_of_neg (by positivity) hc
        nlinarith [sq_nonneg (a * x (Sum.inl 1))]
      nlinarith
    unfold root
    rw [show bb a x ^ 2 + 4 * a ^ 2 * x (Sum.inl 1) ^ 2 = (2 * R ^ 2 - bb a x) ^ 2 by unfold bb; linear_combination 4 * h]
    exact Real.sqrt_sq hnn
  unfold rr
  rw [h1, show (bb a x + (2 * R ^ 2 - bb a x)) / 2 = R ^ 2 by ring]
  exact Real.sqrt_sq hR.le

/-! ## Gradients -/

/-- The gradient of `r`: `∂_t r = 0`, `∂_z r = c P/S`, `∂_{w_l} r = r w_l/S`. -/
noncomputable def Dr (a : ℝ) (x : Ix n → ℝ) : Ix n → ℝ
  | Sum.inl 0 => 0
  | Sum.inl 1 => cc a x * PP a x / SS a x
  | Sum.inr l => rr a x * x (Sum.inr l) / SS a x

/-- The gradient of `c`: `∂_t c = 0`, `∂_z c = r (1 − c²)/S`, `∂_{w_l} c = −c w_l/S`. -/
noncomputable def Dc (a : ℝ) (x : Ix n → ℝ) : Ix n → ℝ
  | Sum.inl 0 => 0
  | Sum.inl 1 => rr a x * (1 - cc a x ^ 2) / SS a x
  | Sum.inr l => -(cc a x * x (Sum.inr l)) / SS a x

theorem hasPD_bb : HasPD (bb a) (fun α => 2 * (if α = Sum.inl 0 then 0 else x α)) x := by
  have h1 : HasPD (fun y : Ix n → ℝ => ∑ i, y (Sum.inr i) ^ 2)
      (fun α => ∑ i, (2 : ℕ) * x (Sum.inr i) ^ (2 - 1) * (if α = Sum.inr i then 1 else 0)) x :=
    HasPD.sum fun i _ => (hasPD_coord (Sum.inr i)).pow 2
  refine ((h1.add ((hasPD_coord (Sum.inl 1)).pow 2)).sub (hasPD_const (a ^ 2))).congr_d ?_
  rintro (i | i)
  · fin_cases i <;> simp
  · simp

theorem hasPD_rr (hx : x ∈ dom a) : HasPD (rr a) (Dr a x) x := by
  have h0 : 0 < rr a x := hx
  have hS := SS_pos hx
  have hz := z_eq hx
  have hroot := root_eq hx
  have hsq := rr_sq (a := a) (x := x)
  have hP : 0 < bb a x ^ 2 + 4 * a ^ 2 * x (Sum.inl 1) ^ 2 := by
    rw [← root_sq, hroot]; positivity
  have h1 := ((hasPD_bb (a := a) (x := x)).pow 2).add (((hasPD_coord (x := x) (Sum.inl 1 : Ix n)).pow 2).const_mul (4 * a ^ 2))
  have h2 : HasPD (root a) _ x := HasPD.comp_deriv (Real.hasDerivAt_sqrt hP.ne') h1
  have h3 := ((hasPD_bb (a := a) (x := x)).add h2).const_mul (1 / 2)
  have h4 : 0 < 1 / 2 * (bb a x + root a x) := by
    have : 1 / 2 * (bb a x + root a x) = rr a x ^ 2 := by rw [hsq]; ring
    rw [this]; positivity
  have h5 := HasPD.comp_deriv (Real.hasDerivAt_sqrt h4.ne') h3
  have h6 : rr a = fun y : Ix n → ℝ => √(1 / 2 * (bb a y + root a y)) := by
    funext y; unfold rr; congr 1; ring
  rw [h6]
  refine h5.congr_d ?_
  have e1 : √(1 / 2 * (bb a x + root a x)) = rr a x := by rw [h6]
  have e2 : √(bb a x ^ 2 + 4 * a ^ 2 * x (Sum.inl 1) ^ 2) = SS a x := hroot
  have e3 : bb a x = 2 * rr a x ^ 2 - SS a x := by rw [← hroot]; linarith
  simp only [e1, e2]
  rintro (i | l)
  · fin_cases i
    · simp [Dr]
    · simp only [Dr, Fin.mk_one, Fin.zero_eta, Sum.inl.injEq, one_ne_zero, if_true, if_false, Nat.cast_ofNat]
      rw [hz, e3]
      field_simp
      unfold SS PP
      ring
  · simp only [Dr, reduceCtorEq, if_false, Nat.cast_ofNat, mul_zero, add_zero]
    rw [e3]
    field_simp
    ring

theorem hasPD_cc (hx : x ∈ dom a) : HasPD (cc a) (Dc a x) x := by
  have h0 : 0 < rr a x := hx
  have hS := SS_pos hx
  have hz := z_eq hx
  refine ((hasPD_coord (Sum.inl 1)).div (hasPD_rr hx) h0.ne').congr_d ?_
  rintro (i | l)
  · fin_cases i
    · simp [Dr, Dc]
    · simp only [Dr, Dc, Fin.mk_one, if_true]
      rw [hz]
      field_simp
      unfold SS PP
      ring
  · simp only [Dr, Dc, reduceCtorEq, if_false]
    rw [hz]
    field_simp
    ring

theorem hasPD_PP (hx : x ∈ dom a) : HasPD (PP a) (fun α => 2 * rr a x * Dr a x α) x :=
  (((hasPD_rr hx).pow 2).add (hasPD_const (a ^ 2))).congr_d fun i => by simp

theorem hasPD_SS (hx : x ∈ dom a) :
    HasPD (SS a) (fun α => 2 * rr a x * Dr a x α + 2 * a ^ 2 * cc a x * Dc a x α) x :=
  (((hasPD_rr hx).pow 2).add (((hasPD_cc hx).pow 2).const_mul (a ^ 2))).congr_d fun i => by simp; ring

/-! ## Sums over the coordinates -/

/-- A sum with Minkowski's signs. -/
theorem sum_ix (f : Ix n → ℝ) :
    ∑ α, sgn α * f α = -f (Sum.inl 0) + f (Sum.inl 1) + ∑ l, f (Sum.inr l) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, sgn]

theorem sum_rr_rr (hx : x ∈ dom a) : ∑ α, sgn α * (Dr a x α * Dr a x α) = PP a x / SS a x := by
  have hS := SS_pos hx
  rw [sum_ix]
  have : ∑ l, Dr a x (Sum.inr l) * Dr a x (Sum.inr l) = rr a x ^ 2 / SS a x ^ 2 * ∑ l, x (Sum.inr l) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by simp only [Dr]; field_simp
  rw [this, wsq_eq hx]; simp only [Dr]; field_simp; unfold SS PP; ring

theorem sum_rr_cc (hx : x ∈ dom a) : ∑ α, sgn α * (Dr a x α * Dc a x α) = 0 := by
  have hS := SS_pos hx
  rw [sum_ix]
  have : ∑ l, Dr a x (Sum.inr l) * Dc a x (Sum.inr l) = -(rr a x * cc a x) / SS a x ^ 2 * ∑ l, x (Sum.inr l) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by simp only [Dr, Dc]; field_simp
  rw [this, wsq_eq hx]; simp only [Dr, Dc]; field_simp; ring

theorem sum_cc_cc (hx : x ∈ dom a) : ∑ α, sgn α * (Dc a x α * Dc a x α) = (1 - cc a x ^ 2) / SS a x := by
  have hS := SS_pos hx
  rw [sum_ix]
  have : ∑ l, Dc a x (Sum.inr l) * Dc a x (Sum.inr l) = cc a x ^ 2 / SS a x ^ 2 * ∑ l, x (Sum.inr l) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by simp only [Dc]; field_simp
  rw [this, wsq_eq hx]; simp only [Dc]; field_simp; unfold SS PP; ring

/-- The second derivatives `∂_α ∂_α r`. -/
noncomputable def DDr (a : ℝ) (x : Ix n → ℝ) : Ix n → ℝ
  | Sum.inl 0 => 0
  | Sum.inl 1 => ((Dc a x (Sum.inl 1) * PP a x + cc a x * (2 * rr a x * Dr a x (Sum.inl 1))) * SS a x
      - cc a x * PP a x * (2 * rr a x * Dr a x (Sum.inl 1) + 2 * a ^ 2 * cc a x * Dc a x (Sum.inl 1))) / SS a x ^ 2
  | Sum.inr l => ((Dr a x (Sum.inr l) * x (Sum.inr l) + rr a x) * SS a x
      - rr a x * x (Sum.inr l) * (2 * rr a x * Dr a x (Sum.inr l) + 2 * a ^ 2 * cc a x * Dc a x (Sum.inr l))) / SS a x ^ 2

/-- The second derivatives `∂_α ∂_α c`. -/
noncomputable def DDc (a : ℝ) (x : Ix n → ℝ) : Ix n → ℝ
  | Sum.inl 0 => 0
  | Sum.inl 1 => ((Dr a x (Sum.inl 1) * (1 - cc a x ^ 2) - rr a x * (2 * cc a x * Dc a x (Sum.inl 1))) * SS a x
      - rr a x * (1 - cc a x ^ 2) * (2 * rr a x * Dr a x (Sum.inl 1) + 2 * a ^ 2 * cc a x * Dc a x (Sum.inl 1)))
        / SS a x ^ 2
  | Sum.inr l => (-(Dc a x (Sum.inr l) * x (Sum.inr l) + cc a x) * SS a x
      + cc a x * x (Sum.inr l) * (2 * rr a x * Dr a x (Sum.inr l) + 2 * a ^ 2 * cc a x * Dc a x (Sum.inr l))) / SS a x ^ 2

theorem hasPD_Dr (hx : x ∈ dom a) (α : Ix n) : ∃ d, HasPD (fun y => Dr a y α) d x ∧ d α = DDr a x α := by
  have hS := (SS_pos hx).ne'
  rcases α with i | l
  · fin_cases i
    · exact ⟨_, hasPD_const 0, rfl⟩
    · refine ⟨_, (((hasPD_cc hx).mul (hasPD_PP hx)).div (hasPD_SS hx) hS), ?_⟩
      simp only [DDr, Fin.mk_one]
  · refine ⟨_, (((hasPD_rr hx).mul (hasPD_coord (Sum.inr l))).div (hasPD_SS hx) hS), ?_⟩
    simp only [DDr, if_true, mul_one]

theorem hasPD_Dc (hx : x ∈ dom a) (α : Ix n) : ∃ d, HasPD (fun y => Dc a y α) d x ∧ d α = DDc a x α := by
  have hS := (SS_pos hx).ne'
  rcases α with i | l
  · fin_cases i
    · exact ⟨_, hasPD_const 0, rfl⟩
    · refine ⟨_, (((hasPD_rr hx).mul ((hasPD_const 1).sub ((hasPD_cc hx).pow 2))).div (hasPD_SS hx) hS), ?_⟩
      simp only [DDc, Fin.mk_one, Nat.cast_ofNat]; ring
  · refine ⟨_, (((hasPD_cc hx).mul (hasPD_coord (Sum.inr l))).neg.div (hasPD_SS hx) hS), ?_⟩
    simp only [DDc, if_true, mul_one]; ring

/-- `Δr = N r/S`. -/
theorem sum_ddr (hx : x ∈ dom a) : ∑ α, sgn α * DDr a x α = Fintype.card n * rr a x / SS a x := by
  have hS := SS_pos hx
  rw [sum_ix]
  have : ∑ l, DDr a x (Sum.inr l) = Fintype.card n * (rr a x / SS a x)
      + (rr a x / SS a x ^ 2 - rr a x * (2 * rr a x ^ 2 - 2 * a ^ 2 * cc a x ^ 2) / SS a x ^ 3)
        * ∑ l, x (Sum.inr l) ^ 2 := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [DDr, Dr, Dc]; field_simp; ring
  rw [this, wsq_eq hx]; simp only [DDr, Dr, Dc]; field_simp; unfold SS PP; ring

/-- `Δc = −N c/S`. -/
theorem sum_ddc (hx : x ∈ dom a) : ∑ α, sgn α * DDc a x α = -(Fintype.card n * cc a x / SS a x) := by
  have hS := SS_pos hx
  rw [sum_ix]
  have : ∑ l, DDc a x (Sum.inr l) = Fintype.card n * (-(cc a x / SS a x))
      + (cc a x / SS a x ^ 2 + cc a x * (2 * rr a x ^ 2 - 2 * a ^ 2 * cc a x ^ 2) / SS a x ^ 3)
        * ∑ l, x (Sum.inr l) ^ 2 := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [DDc, Dr, Dc]; field_simp; ring
  rw [this, wsq_eq hx]; simp only [DDc, Dr, Dc]; field_simp; unfold SS PP; ring

/-! ## Smoothness -/

theorem contDiffAt_rr {N : WithTop ℕ∞} (hx : x ∈ dom a) : ContDiffAt ℝ N (rr a) x := by
  have hb : ContDiff ℝ N (bb (n := n) a) := by unfold bb; fun_prop
  have hP : bb a x ^ 2 + 4 * a ^ 2 * x (Sum.inl 1) ^ 2 ≠ 0 := by
    rw [← root_sq, root_eq hx]; exact pow_ne_zero 2 (SS_pos hx).ne'
  have hr : ContDiffAt ℝ N (root a) x := by
    unfold root
    exact ((hb.pow 2).contDiffAt.add (by fun_prop)).sqrt hP
  have h4 : (bb a x + root a x) / 2 ≠ 0 := by
    rw [← rr_sq]; exact pow_ne_zero 2 (ne_of_gt hx)
  unfold rr
  exact ((hb.contDiffAt.add hr).div_const 2).sqrt h4

theorem contDiffAt_cc {N : WithTop ℕ∞} (hx : x ∈ dom a) : ContDiffAt ℝ N (cc a) x :=
  ContDiffAt.div (by fun_prop) (contDiffAt_rr hx) (ne_of_gt hx)

theorem contDiffAt_PP {N : WithTop ℕ∞} (hx : x ∈ dom a) : ContDiffAt ℝ N (PP a) x :=
  ((contDiffAt_rr hx).pow 2).add contDiffAt_const

theorem contDiffAt_SS {N : WithTop ℕ∞} (hx : x ∈ dom a) : ContDiffAt ℝ N (SS a) x :=
  ((contDiffAt_rr hx).pow 2).add (contDiffAt_const.mul ((contDiffAt_cc hx).pow 2))

end RH.MPHole
