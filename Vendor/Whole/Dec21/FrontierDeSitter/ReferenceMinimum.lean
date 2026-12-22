import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceGain

/-!
# A positive minimum of the reference potential

`exists_deSitter_minimum`: the potential `V_ref/M₄⁴` of De Luca–Silverstein–Torroba (arXiv:2612.30255, eqs. 4.6, 4.7,
4.15, 4.16), with the full infinite winding sum, has a local minimum in all eleven fields, within one per cent of the
paper's lengths (eq. 4.25), with wall amplitude `b = 0` and value between `6.96·10⁻³⁵` and `7.04·10⁻³⁵`.

The proof: the potential is continuous on a compact neighbourhood of the centre in the chart (`continuousOn_height`), so it
has a minimum there; by `RH.ReferenceWell.gain` it is larger on the boundary than at the centre, so the minimum is interior
(`interior`), and the chart is open onto the paper's fields (`chart_lg`).

Why it is here: it is an explicit vacuum of positive energy for the reference potential, the function whose radial
dependence is on the Hecke quadratic of `RH.DeSitterWell`. The statement is about this function; that the full theory
realises it rests on the paper's matching and power-counting assumptions.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real Set Filter Topology

/-! ## Continuity -/

theorem continuous_ev (g : Fin 8 → ℚ) : Continuous (ev g) := by
  unfold ev
  fun_prop

theorem continuous_old : Continuous old := by
  unfold old
  fun_prop

theorem continuous_cl : Continuous fun q : (Fin 8 → ℝ) × ℝ × ℝ × ℝ => cl q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have p0 := x0_pos
  have p1 := y0_pos
  have p2 := u0_pos
  have p3 := v0_pos
  have p4 := f0_pos
  have p5 := w0_pos
  have p6 := z0_pos
  have hb := continuous_ev baseV
  unfold cl classic
  fun_prop (disch := intros; positivity)

theorem continuous_ratio (j : ℕ × ℕ × ℕ × ℕ × ℤ) : Continuous fun z : Fin 8 → ℝ => ratio (aa z) (z 7) j := by
  have ha : ∀ i, Continuous fun z : Fin 8 → ℝ => aa z i := fun i => continuous_ev _
  unfold ratio
  refine Continuous.inv₀ (Continuous.pow (Continuous.sqrt ?_) 11) fun z => ?_
  · refine Continuous.add (continuous_finset_sum _ fun i _ => ?_) ?_
    · exact continuous_const.mul (continuous_exp.comp (continuous_const.mul (ha i)))
    · refine (continuous_exp.comp (continuous_const.mul (ha 2))).mul ?_
      fun_prop
  · exact pow_ne_zero _ (sqrt_pos.2 (inner_pos (aa z) (z 7) j)).ne'

/-- The neighbourhood of the centre, in the new variables. -/
def box : Set ((Fin 8 → ℝ) × ℝ × ℝ × ℝ) :=
  {y | nsq y ≤ (1 / 500) ^ 2} ×ˢ (Icc (-(1 / 1000)) (1 / 1000) ×ˢ (Icc (-(1 / 1000)) (1 / 1000) ×ˢ Icc (-(1 / 10)) (1 / 10)))

theorem continuous_nsq : Continuous nsq := by
  unfold nsq
  fun_prop

theorem isCompact_box : IsCompact box := by
  refine IsCompact.prod ?_ (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine (isCompact_univ_pi fun _ : Fin 8 => isCompact_Icc (a := (-(1 / 500) : ℝ)) (b := 1 / 500)).of_isClosed_subset
    (isClosed_le continuous_nsq continuous_const) fun y hy i _ => ?_
  have h1 : y i ^ 2 ≤ nsq y := Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.1 (abs_le_of_sq_le_sq (h1.trans hy) (by norm_num))

/-- The potential in the new variables, up to a positive constant. -/
noncomputable def height (q : (Fin 8 → ℝ) × ℝ × ℝ × ℝ) : ℝ :=
  exp (ev ellV (old q.1)) * val (old q.1) q.2.1 q.2.2.1 q.2.2.2

theorem continuousOn_height : ContinuousOn height box := by
  have ho : Continuous fun q : (Fin 8 → ℝ) × ℝ × ℝ × ℝ => old q.1 := continuous_old.comp continuous_fst
  refine ((continuous_exp.comp ((continuous_ev ellV).comp ho)).continuousOn).mul ?_
  unfold val
  refine ContinuousOn.sub ?_ ?_
  · exact (continuous_cl.comp (ho.prodMk continuous_snd)).continuousOn
  · refine continuousOn_tsum (u := fun j => energy j * 2) (fun j => ?_) (energy_summable.mul_right 2) fun j q hq => ?_
    · exact (continuous_const.mul ((continuous_ratio j).comp ho)).continuousOn
    · have hy : nsq q.1 ≤ (1 / 500) ^ 2 := hq.1
      rw [norm_mul, Real.norm_of_nonneg (energy_pos j).le, Real.norm_of_nonneg (ratio_nonneg _ _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (energy_pos j).le
      have := ratio_le (A := 1 / 40) (near_a hy) le_rfl (near_h hy) j
      linarith [near_h hy]

/-! ## The minimum is interior -/

theorem old_zero : old 0 = 0 := by
  funext k
  simp [old]

theorem height_zero : height (0, 0, 0, 0) = V0 := by
  simp only [height, old_zero, ev_zero, exp_zero, one_mul, V0]

/-- A point of the neighbourhood no higher than the centre is interior, and not much lower than the centre. -/
theorem interior {y : Fin 8 → ℝ} {dx dy b : ℝ} (hq : (y, dx, dy, b) ∈ box) (hle : height (y, dx, dy, b) ≤ V0) :
    nsq y < (1 / 500) ^ 2 ∧ |dx| < 1 / 1000 ∧ |dy| < 1 / 1000 ∧ |b| < 1 / 10 ∧ V0 - 6 / 10 ^ 7 ≤ height (y, dx, dy, b) := by
  obtain ⟨hy, hx, hy', hb⟩ := hq
  have hy1 : nsq y ≤ (1 / 500) ^ 2 := hy
  have hdx : |dx| ≤ 1 / 1000 := abs_le.2 hx
  have hdy : |dy| ≤ 1 / 1000 := abs_le.2 hy'
  have hbb : |b| ≤ 1 / 10 := abs_le.2 hb
  have g := gain hy1 hdx hdy b
  have hexp : height (y, dx, dy, b) - V0 =
      exp (ev ellV (old y)) * (val (old y) dx dy b - exp (-ev ellV (old y)) * V0) := by
    rw [mul_sub, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    rfl
  have he := exp_pos (ev ellV (old y))
  have hneg : val (old y) dx dy b - exp (-ev ellV (old y)) * V0 ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos he hc
    linarith
  have hr := root_le hy1
  have hr0 := sqrt_nonneg (nsq y)
  have hrr : √(nsq y) ^ 2 = nsq y := sq_sqrt (nsq_nonneg y)
  have hell : exp (ev ellV (old y)) ≤ 11 / 10 := by
    have := norm_le (by norm_num) norm_ell y
    push_cast at this
    have h1 : ev ellV (old y) ≤ 4 / 125 := by linarith [le_abs_self (ev ellV (old y))]
    exact (exp_le_exp.2 h1).trans ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  generalize val (old y) dx dy b - exp (-ev ellV (old y)) * V0 = Δ at *
  generalize exp (ev ellV (old y)) = c at *
  generalize √(nsq y) = ρ at *
  rw [← hrr] at g ⊢
  have sx := sq_nonneg dx
  have sy := sq_nonneg dy
  have sb := sq_nonneg b
  -- the quadratic in `ρ` is at least `−46/10⁸`
  have hq : -(46 / 10 ^ 8) ≤ 509 / 1000 * ρ ^ 2 - 25 / 10 ^ 5 * ρ - 42 / 10 ^ 8 := by nlinarith [sq_nonneg (ρ - 1 / 4000)]
  have strict : ∀ t : ℝ, |t| ≤ 1 / 1000 → t ^ 2 < (1 / 1000) ^ 2 → |t| < 1 / 1000 := fun t _ h =>
    abs_lt_of_sq_lt_sq h (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine pow_lt_pow_left₀ (lt_of_le_of_ne hr fun h => ?_) hr0 two_ne_zero
    rw [h] at g
    norm_num at g
    linarith
  · refine strict dx hdx ?_
    norm_num at g hq ⊢
    linarith
  · refine strict dy hdy ?_
    norm_num at g hq ⊢
    linarith
  · refine abs_lt_of_sq_lt_sq (?_ : b ^ 2 < (1 / 10) ^ 2) (by norm_num)
    norm_num at g hq ⊢
    linarith
  · have h1 : -(46 / 10 ^ 8) ≤ Δ := by linarith
    have h2 : c * -(46 / 10 ^ 8) ≤ c * Δ := mul_le_mul_of_nonneg_left h1 he.le
    norm_num at h2 ⊢
    linarith

/-- The amplitude `b` raises the potential. -/
theorem height_amplitude {y : Fin 8 → ℝ} {dx dy b : ℝ} (hq : (y, dx, dy, b) ∈ box) (hb : b ≠ 0) :
    height (y, dx, dy, 0) < height (y, dx, dy, b) := by
  obtain ⟨hy, hx, hy', -⟩ := hq
  have hy1 : nsq y ≤ (1 / 500) ^ 2 := hy
  have hxy : dx * dy ≤ 1 / 10 ^ 6 := by
    have h1 : |dx * dy| ≤ 1 / 1000 * (1 / 1000) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.2 hx) (abs_le.2 hy') (abs_nonneg _) (by norm_num)
    exact (le_abs_self _).trans (h1.trans (by norm_num))
  unfold height
  refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ _) (exp_pos _)
  show cl (old y) dx dy 0 < cl (old y) dx dy b
  unfold cl
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hz := near_z hy1
  have p0 := x0_pos
  have p1 := y0_pos
  have p2 := u0_pos
  have p3 := v0_pos
  have p4 := f0_pos
  have p5 := w0_pos
  have p6 := z0_pos
  have hb2 : 0 < b ^ 2 := by positivity
  -- the last flux dominates the product of the shears
  have hR : 8 / (u0 * exp (old y 2) * (v0 * exp (old y 3)) * (f0 * exp (old y 4)) * (z0 * exp (old y 6))) * dx * dy ≤
      79966 / (x0 * exp (old y 0) * (y0 * exp (old y 1)) * (f0 * exp (old y 4)) * (z0 * exp (old y 6))) := by
    have q1 : exp (old y 0) * exp (old y 1) ≤ 2 := by
      rw [← exp_add]
      have : old y 0 + old y 1 ≤ 1 / 2 := by linarith [(abs_le.1 (hz 0)).2, (abs_le.1 (hz 1)).2]
      exact (exp_le_exp.2 this).trans ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
    have q2 : 1 / 2 ≤ exp (old y 2) * exp (old y 3) := by
      rw [← exp_add]
      linarith [add_one_le_exp (old y 2 + old y 3), (abs_le.1 (hz 2)).1, (abs_le.1 (hz 3)).1]
    have r3 : 0 < 1 / (f0 * exp (old y 4) * (z0 * exp (old y 6))) := by positivity
    have r1 : 79966 / (x0 * exp (old y 0) * (y0 * exp (old y 1)) * (f0 * exp (old y 4)) * (z0 * exp (old y 6))) =
        79966 / (x0 * y0) / (exp (old y 0) * exp (old y 1)) * (1 / (f0 * exp (old y 4) * (z0 * exp (old y 6)))) := by
      field_simp
    have r2 : 8 / (u0 * exp (old y 2) * (v0 * exp (old y 3)) * (f0 * exp (old y 4)) * (z0 * exp (old y 6))) * dx * dy =
        8 / (u0 * v0) / (exp (old y 2) * exp (old y 3)) * (dx * dy) *
          (1 / (f0 * exp (old y 4) * (z0 * exp (old y 6)))) := by field_simp
    rw [r1, r2]
    refine mul_le_mul_of_nonneg_right ?_ r3.le
    have s1 : 79966 / (x0 * y0) / 2 ≤ 79966 / (x0 * y0) / (exp (old y 0) * exp (old y 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) q1
    have s2 : 8 / (u0 * v0) / (exp (old y 2) * exp (old y 3)) ≤ 8 / (u0 * v0) / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) q2
    have s3 : 0 < 8 / (u0 * v0) / (exp (old y 2) * exp (old y 3)) := by positivity
    calc _ ≤ 8 / (u0 * v0) / (exp (old y 2) * exp (old y 3)) * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left hxy s3.le
      _ ≤ 8 / (u0 * v0) / (1 / 2) * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_right s2 (by norm_num)
      _ ≤ 79966 / (x0 * y0) / 2 := by norm_num [u0, v0, x0, y0]
      _ ≤ _ := s1
  unfold classic
  have hN : 0 < x0 * exp (old y 0) * (y0 * exp (old y 1)) * (f0 * exp (old y 4)) * (z0 * exp (old y 6)) := by positivity
  have hle : (79966 + 16 * (0 : ℝ) ^ 2) / (x0 * exp (old y 0) * (y0 * exp (old y 1)) * (f0 * exp (old y 4)) *
      (z0 * exp (old y 6))) ≤ (79966 + 16 * b ^ 2) / (x0 * exp (old y 0) * (y0 * exp (old y 1)) * (f0 * exp (old y 4)) *
      (z0 * exp (old y 6))) := div_le_div_of_nonneg_right (by nlinarith) hN.le
  have h0 : (79966 + 16 * (0 : ℝ) ^ 2) = 79966 := by norm_num
  rw [h0] at hle ⊢
  have hsq := pow_le_pow_left₀ (sub_nonneg.2 hR) (sub_le_sub_right hle _) 2
  have hw : 2 / (z0 * exp (old y 6)) * (1 / (3 * (x0 * exp (old y 0) * (u0 * exp (old y 2))) ^ 2) +
      16 * (0 : ℝ) ^ 2 / (x0 * exp (old y 0) * (y0 * exp (old y 1))) ^ 2) <
      2 / (z0 * exp (old y 6)) * (1 / (3 * (x0 * exp (old y 0) * (u0 * exp (old y 2))) ^ 2) +
      16 * b ^ 2 / (x0 * exp (old y 0) * (y0 * exp (old y 1))) ^ 2) := by
    refine mul_lt_mul_of_pos_left (add_lt_add_right ?_ _) (by positivity)
    have : 0 < 16 * b ^ 2 / (x0 * exp (old y 0) * (y0 * exp (old y 1))) ^ 2 := by positivity
    simpa using this
  linarith

/-! ## Back to the paper's fields -/

/-- The logarithmic coordinates of a point. -/
noncomputable def lg (p : Fin 11 → ℝ) : Fin 8 → ℝ :=
  ![log (p 0 / (2 * π * x0)), log (p 1 / (2 * π * y0)), log (p 2 / (2 * π * u0)), log (p 3 / (2 * π * v0)),
    log (p 4 / (2 * π * f0)), log (p 5 / (2 * π * w0)), log (p 6 / (2 * π * z0)),
    p 9 * exp (log (p 5 / (2 * π * w0)) - log (p 4 / (2 * π * f0))) + d0]

theorem scale_log {c t : ℝ} (hc : 0 < c) (ht : 0 < t) : 2 * π * (c * exp (log (t / (2 * π * c)))) = t := by
  have := pi_pos
  rw [exp_log (by positivity)]
  field_simp

theorem log_scale {c : ℝ} (hc : 0 < c) (s : ℝ) : log (2 * π * (c * exp s) / (2 * π * c)) = s := by
  have := pi_pos
  rw [show 2 * π * (c * exp s) / (2 * π * c) = exp s by field_simp, log_exp]

theorem chart_lg {p : Fin 11 → ℝ} (h0 : 0 < p 0) (h1 : 0 < p 1) (h2 : 0 < p 2) (h3 : 0 < p 3) (h4 : 0 < p 4)
    (h5 : 0 < p 5) (h6 : 0 < p 6) : chart (lg p) (p 7) (p 8) (p 10) = p := by
  have e9 : (lg p 7 - d0) * exp (lg p 4 - lg p 5) = p 9 := by
    show (p 9 * exp (log (p 5 / (2 * π * w0)) - log (p 4 / (2 * π * f0))) + d0 - d0) *
      exp (log (p 4 / (2 * π * f0)) - log (p 5 / (2 * π * w0))) = p 9
    rw [add_sub_cancel_right, mul_assoc, ← exp_add, show ∀ a b : ℝ, a - b + (b - a) = 0 by intros; ring, exp_zero, mul_one]
  funext i
  fin_cases i
  · exact scale_log x0_pos h0
  · exact scale_log y0_pos h1
  · exact scale_log u0_pos h2
  · exact scale_log v0_pos h3
  · exact scale_log f0_pos h4
  · exact scale_log w0_pos h5
  · exact scale_log z0_pos h6
  · rfl
  · rfl
  · exact e9
  · rfl

theorem lg_chart (z : Fin 8 → ℝ) (dx dy b : ℝ) : lg (chart z dx dy b) = z := by
  have e4 : log (chart z dx dy b 4 / (2 * π * f0)) = z 4 := log_scale f0_pos _
  have e5 : log (chart z dx dy b 5 / (2 * π * w0)) = z 5 := log_scale w0_pos _
  have e7 : chart z dx dy b 9 * exp (log (chart z dx dy b 5 / (2 * π * w0)) - log (chart z dx dy b 4 / (2 * π * f0))) + d0
      = z 7 := by
    rw [e4, e5]
    show (z 7 - d0) * exp (z 4 - z 5) * exp (z 5 - z 4) + d0 = z 7
    rw [mul_assoc, ← exp_add, show ∀ a b : ℝ, a - b + (b - a) = 0 by intros; ring, exp_zero, mul_one, sub_add_cancel]
  funext i
  fin_cases i
  · exact log_scale x0_pos _
  · exact log_scale y0_pos _
  · exact log_scale u0_pos _
  · exact log_scale v0_pos _
  · exact e4
  · exact e5
  · exact log_scale z0_pos _
  · exact e7

/-- The change of variables as a real matrix. -/
noncomputable def basisR : Matrix (Fin 8) (Fin 8) ℝ := fun i j => (basis i j : ℝ)

theorem basisR_unit : IsUnit basisR.det := by
  have h : basisR.BlockTriangular id := by
    intro i j hij
    have := basis_upper i j hij
    simp only [basisR, this, Rat.cast_zero]
  rw [Matrix.det_of_upperTriangular h, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  simp only [basisR]
  exact_mod_cast basis_diag i

theorem old_mulVec (y : Fin 8 → ℝ) : old y = basisR.mulVec y := by
  funext k
  rfl

theorem old_inv (z : Fin 8 → ℝ) : old (basisR⁻¹.mulVec z) = z := by
  rw [old_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ basisR_unit, Matrix.one_mulVec]

theorem inv_old (y : Fin 8 → ℝ) : basisR⁻¹.mulVec (old y) = y := by
  rw [old_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ basisR_unit, Matrix.one_mulVec]

theorem potential_height {y : Fin 8 → ℝ} (hy : nsq y ≤ (1 / 500) ^ 2) (dx dy b : ℝ) :
    potential (chart (old y) dx dy b) =
      4 / π / (10 ^ 15 * (x0 * y0 * u0 * v0 * f0 * w0 * z0)) * height (y, dx, dy, b) :=
  potential_chart (near_a hy) (near_h hy) dx dy b

/-- The paper's lengths at the minimum (eq. 4.25), in the order `X, Y, U, V, F, W, Z`. -/
noncomputable def printed : Fin 7 → ℝ := ![1682360, 8276.37, 185.307, 122.617, 1243.52, 93.2368, 196.492]

theorem near_printed {c P s : ℝ} (hP : 0 < P) (h1 : (1 - 1 / 10 ^ 5) * P ≤ 2 * π * c) (h2 : 2 * π * c ≤ (1 + 1 / 10 ^ 5) * P)
    (hs : |s| ≤ 13 / 2500) : |2 * π * (c * exp s) / P - 1| ≤ 1 / 100 := by
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have e1 : 1 - 13 / 2500 ≤ exp s := by linarith [add_one_le_exp s]
  have e2 : exp s ≤ 1 / (1 - 13 / 2500) :=
    (exp_le_exp.2 s2).trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have e3 : 2 * π * (c * exp s) / P = 2 * π * c / P * exp s := by ring
  have k1 : 1 - 1 / 10 ^ 5 ≤ 2 * π * c / P := by rwa [le_div_iff₀ hP]
  have k2 : 2 * π * c / P ≤ 1 + 1 / 10 ^ 5 := by rwa [div_le_iff₀ hP]
  rw [e3, abs_le]
  generalize 2 * π * c / P = r at *
  have m1 : (1 - 1 / 10 ^ 5) * (1 - 13 / 2500) ≤ r * exp s := mul_le_mul k1 e1 (by norm_num) (by linarith)
  have m2 : r * exp s ≤ (1 + 1 / 10 ^ 5) * (1 / (1 - 13 / 2500)) := mul_le_mul k2 e2 (exp_pos _).le (by norm_num)
  norm_num at m1 m2 ⊢
  constructor <;> linarith

/-- **The reference potential has a local minimum of positive energy in all eleven fields.** Its lengths are within one per
cent of the paper's, its shears `d_x, d_y` are below `1/1000`, its shear `d_w` is within `10⁻⁴` of `−6.04·10⁻⁴`, its wall
amplitude is zero, and `V_ref/M₄⁴` lies between `6.96·10⁻³⁵` and `7.04·10⁻³⁵`. -/
theorem exists_deSitter_minimum : ∃ p : Fin 11 → ℝ, IsLocalMin potential p ∧
    (6.96 : ℝ) / 10 ^ 35 < potential p ∧ potential p < 7.04 / 10 ^ 35 ∧
    (∀ i : Fin 7, |p (i.castLE (by norm_num)) / printed i - 1| ≤ 1 / 100) ∧
    |p 7| < 1 / 1000 ∧ |p 8| < 1 / 1000 ∧ |p 9 + 6.04 / 10 ^ 4| ≤ 1 / 10 ^ 4 ∧ p 10 = 0 := by
  have h0 : ((0 : Fin 8 → ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ box := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show nsq 0 ≤ _
      simp [nsq]
    all_goals constructor <;> norm_num
  obtain ⟨⟨y, dx, dy, b⟩, hq, hmin⟩ := isCompact_box.exists_isMinOn ⟨_, h0⟩ continuousOn_height
  have hle : height (y, dx, dy, b) ≤ V0 := by rw [← height_zero]; exact hmin h0
  obtain ⟨iy, ix, iy', ib, hlow⟩ := interior hq hle
  have hb : b = 0 := by
    by_contra hb
    have hq0 : (y, dx, dy, (0 : ℝ)) ∈ box := ⟨hq.1, hq.2.1, hq.2.2.1, by constructor <;> norm_num⟩
    exact absurd (hmin hq0) (not_le.2 (height_amplitude hq hb))
  subst hb
  set p := chart (old y) dx dy 0 with hp
  set C := 4 / π / (10 ^ 15 * (x0 * y0 * u0 * v0 * f0 * w0 * z0)) with hC
  have q0 := x0_pos
  have q1 := y0_pos
  have q2 := u0_pos
  have q3 := v0_pos
  have q4 := f0_pos
  have q5 := w0_pos
  have q6 := z0_pos
  have hpi := pi_pos
  have hC0 : 0 < C := by rw [hC]; positivity
  have hval : potential p = C * height (y, dx, dy, 0) := potential_height iy.le dx dy 0
  have hz := near_z iy.le
  have r0 : 0 < p 0 := by show 0 < 2 * π * (x0 * exp (old y 0)); positivity
  have r1 : 0 < p 1 := by show 0 < 2 * π * (y0 * exp (old y 1)); positivity
  have r2 : 0 < p 2 := by show 0 < 2 * π * (u0 * exp (old y 2)); positivity
  have r3 : 0 < p 3 := by show 0 < 2 * π * (v0 * exp (old y 3)); positivity
  have r4 : 0 < p 4 := by show 0 < 2 * π * (f0 * exp (old y 4)); positivity
  have r5 : 0 < p 5 := by show 0 < 2 * π * (w0 * exp (old y 5)); positivity
  have r6 : 0 < p 6 := by show 0 < 2 * π * (z0 * exp (old y 6)); positivity
  refine ⟨p, ?_, ?_, ?_, ?_, ix, iy', ?_, rfl⟩
  · -- a local minimum
    have cp : ∀ i, ContinuousAt (fun p' : Fin 11 → ℝ => p' i) p := fun i => (continuous_apply i).continuousAt
    have cl' : ∀ (i : Fin 11) (c : ℝ), 0 < c → 0 < p i → ContinuousAt (fun p' : Fin 11 → ℝ => log (p' i / (2 * π * c))) p :=
      fun i c hc hi => ((cp i).div_const _).log (by positivity)
    have clg : ContinuousAt lg p := by
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      · exact cl' 0 x0 q0 r0
      · exact cl' 1 y0 q1 r1
      · exact cl' 2 u0 q2 r2
      · exact cl' 3 v0 q3 r3
      · exact cl' 4 f0 q4 r4
      · exact cl' 5 w0 q5 r5
      · exact cl' 6 z0 q6 r6
      · exact ((cp 9).mul (((cl' 5 w0 q5 r5).sub (cl' 4 f0 q4 r4)).rexp)).add continuousAt_const
    have cy : ContinuousAt (fun p' => nsq (basisR⁻¹.mulVec (lg p'))) p := by
      have : Continuous fun z : Fin 8 → ℝ => nsq (basisR⁻¹.mulVec z) :=
        continuous_nsq.comp (Continuous.matrix_mulVec continuous_const continuous_id)
      exact ContinuousAt.comp (f := lg) (g := fun z : Fin 8 → ℝ => nsq (basisR⁻¹.mulVec z)) this.continuousAt clg
    have hy0 : nsq (basisR⁻¹.mulVec (lg p)) < (1 / 500) ^ 2 := by rw [hp, lg_chart, inv_old]; exact iy
    have n1 := cy.eventually (gt_mem_nhds hy0)
    have n2 := ((cp 7).abs).eventually (gt_mem_nhds (show |p 7| < 1 / 1000 from ix))
    have n3 := ((cp 8).abs).eventually (gt_mem_nhds (show |p 8| < 1 / 1000 from iy'))
    have n4 := ((cp 10).abs).eventually (gt_mem_nhds (show |p 10| < 1 / 10 from ib))
    have m0 := (cp 0).eventually (lt_mem_nhds r0)
    have m1 := (cp 1).eventually (lt_mem_nhds r1)
    have m2 := (cp 2).eventually (lt_mem_nhds r2)
    have m3 := (cp 3).eventually (lt_mem_nhds r3)
    have m4 := (cp 4).eventually (lt_mem_nhds r4)
    have m5 := (cp 5).eventually (lt_mem_nhds r5)
    have m6 := (cp 6).eventually (lt_mem_nhds r6)
    show ∀ᶠ p' in 𝓝 p, potential p ≤ potential p'
    filter_upwards [n1, n2, n3, n4, m0, m1, m2, m3, m4, m5, m6] with p' a1 a2 a3 a4 b0 b1 b2 b3 b4 b5 b6
    have hq' : (basisR⁻¹.mulVec (lg p'), p' 7, p' 8, p' 10) ∈ box :=
      ⟨a1.le, abs_le.1 a2.le, abs_le.1 a3.le, abs_le.1 a4.le⟩
    have e : potential p' = C * height (basisR⁻¹.mulVec (lg p'), p' 7, p' 8, p' 10) := by
      rw [← potential_height a1.le, old_inv, chart_lg b0 b1 b2 b3 b4 b5 b6]
    rw [hval, e]
    exact mul_le_mul_of_nonneg_left (hmin hq') hC0.le
  · -- the value from below
    have hE := const_real.2.2.2.2.2.2.2.2.1
    have h1 : (1.02 / 1000 : ℝ) ≤ height (y, dx, dy, 0) := by
      have := V0_bounds.1
      norm_num at hE this hlow ⊢
      linarith
    rw [hval]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1 hC0.le)
    rw [hC, div_div, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have := pi_lt_d4
    calc (6.96 : ℝ) / 10 ^ 35 * (π * (10 ^ 15 * (x0 * y0 * u0 * v0 * f0 * w0 * z0)))
        = π * (6.96 / 10 ^ 35 * (10 ^ 15 * (x0 * y0 * u0 * v0 * f0 * w0 * z0))) := by ring
      _ < 3.1416 * (6.96 / 10 ^ 35 * (10 ^ 15 * (x0 * y0 * u0 * v0 * f0 * w0 * z0))) :=
          mul_lt_mul_of_pos_right this (by positivity)
      _ ≤ 4 * (1.02 / 1000) := by norm_num [x0, y0, u0, v0, f0, w0, z0]
  · -- and from above
    have hE := const_real.2.2.2.2.2.2.2.2.2.1
    have h1 : height (y, dx, dy, 0) ≤ 1.0295 / 1000 := by
      have := V0_bounds.2
      norm_num at hE this hle ⊢
      linarith
    rw [hval]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hC0.le) ?_
    rw [hC, div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have := pi_gt_d4
    calc (4 : ℝ) * (1.0295 / 1000) ≤ 3.1415 * (7.04 / 10 ^ 35 * (10 ^ 15 * (x0 * y0 * u0 * v0 * f0 * w0 * z0))) := by
          norm_num [x0, y0, u0, v0, f0, w0, z0]
      _ < π * (7.04 / 10 ^ 35 * (10 ^ 15 * (x0 * y0 * u0 * v0 * f0 * w0 * z0))) :=
          mul_lt_mul_of_pos_right this (by positivity)
      _ = _ := by ring
  · -- the lengths
    have g1 := pi_gt_d6
    have g2 := pi_lt_d6
    intro i
    fin_cases i
    · exact near_printed (c := x0) (P := 1682360) (by norm_num) (by norm_num [x0]; linarith) (by norm_num [x0]; linarith) (hz 0)
    · exact near_printed (c := y0) (P := 8276.37) (by norm_num) (by norm_num [y0]; linarith) (by norm_num [y0]; linarith) (hz 1)
    · exact near_printed (c := u0) (P := 185.307) (by norm_num) (by norm_num [u0]; linarith) (by norm_num [u0]; linarith) (hz 2)
    · exact near_printed (c := v0) (P := 122.617) (by norm_num) (by norm_num [v0]; linarith) (by norm_num [v0]; linarith) (hz 3)
    · exact near_printed (c := f0) (P := 1243.52) (by norm_num) (by norm_num [f0]; linarith) (by norm_num [f0]; linarith) (hz 4)
    · exact near_printed (c := w0) (P := 93.2368) (by norm_num) (by norm_num [w0]; linarith) (by norm_num [w0]; linarith) (hz 5)
    · exact near_printed (c := z0) (P := 196.492) (by norm_num) (by norm_num [z0]; linarith) (by norm_num [z0]; linarith) (hz 6)
  · -- the shear
    show |(old y 7 - d0) * exp (old y 4 - old y 5) + 6.04 / 10 ^ 4| ≤ 1 / 10 ^ 4
    obtain ⟨s1, s2⟩ := abs_le.1 (near_h iy.le)
    obtain ⟨t1, t2⟩ := abs_le.1 (hz 4)
    obtain ⟨t3, t4⟩ := abs_le.1 (hz 5)
    have e1 : 98 / 100 ≤ exp (old y 4 - old y 5) := by linarith [add_one_le_exp (old y 4 - old y 5)]
    have e2 : exp (old y 4 - old y 5) ≤ 102 / 100 :=
      (exp_le_exp.2 (by linarith : old y 4 - old y 5 ≤ 13 / 1250)).trans
        ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
    have d1 : 603 / 10 ^ 6 ≤ d0 := by norm_num [d0]
    have d2 : d0 ≤ 604 / 10 ^ 6 := by norm_num [d0]
    generalize exp (old y 4 - old y 5) = e at *
    generalize old y 7 = h at *
    generalize d0 = d at *
    rw [abs_le]
    norm_num at *
    constructor <;> nlinarith

end RH.ReferenceWell
