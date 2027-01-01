import Vendor.Whole.Jan01.OnTheWall.LawW

/-!
# A bond pulled along a wall

Seventh file on universes that lie on a wall. `pl c p q` is the derivative of `d(p, q)²` when `p` moves along the wall.

* **`pl_anti`**: `pl c p q + pl c q p = 0`, because the motion is an isometry. `pl_le`: it is at most `2 C d(p, q)`.
* `log_le`: `|log|q − c| − log|p − c|| ≤ d(p, q)`.
* **`pl_near`**: near the wall `pl c q p` is `2 (log|q − c| − log|p − c|)`, up to `2 d² + 6 ω d`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.RootIILimit (sqd sqd_coe upp isOpen_upp)
open RH.GravityLaw.EinsteinLimit (contDiffOn_sqd_all)

open scoped Topology ComplexConjugate Real

variable {c : ℝ} {σ : W} {D : Set ℍ}

/-- **The pull along the wall**: the derivative of the square of the distance when the first point moves. -/
def pl (c : ℝ) (p q : ℍ) : ℝ := deriv (fun s => dist (sl c s p) q ^ 2) 0

theorem hasDerivAt_pl (p q : ℍ) : HasDerivAt (fun s => dist (sl c s p) q ^ 2) (pl c p q) 0 := by
  refine DifferentiableAt.hasDerivAt ?_
  have e : (fun s => dist (sl c s p) q ^ 2) = fun s : ℝ => sqd (((Real.exp s : ℝ) : ℂ) * ((p : ℂ) - c) + c, (q : ℂ)) := funext fun s => by
    rw [← sqd_coe, sl_coe]
  rw [e]
  have h0 : (((Real.exp 0 : ℝ) : ℂ) * ((p : ℂ) - c) + c, (q : ℂ)) ∈ upp := by
    simp only [Real.exp_zero, Complex.ofReal_one, one_mul, sub_add_cancel]; exact ⟨p.im_pos, q.im_pos⟩
  have h1 : DifferentiableAt ℝ sqd (((Real.exp 0 : ℝ) : ℂ) * ((p : ℂ) - c) + c, (q : ℂ)) := ((contDiffOn_sqd_all (n := 1) one_ne_zero).contDiffAt (isOpen_upp.mem_nhds h0)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (((Real.exp s : ℝ) : ℂ) * ((p : ℂ) - c) + c, (q : ℂ))) 0 :=
    ((((Real.hasDerivAt_exp 0).ofReal_comp.mul_const ((p : ℂ) - c)).add_const (c : ℂ)).differentiableAt).prodMk (differentiableAt_const _)
  exact DifferentiableAt.comp (0 : ℝ) h1 h2

theorem dist_back (s : ℝ) (p q : ℍ) : dist (sl c s p) q = dist (sl c (-s) q) p := by
  rw [← dist_sl (c := c) (-s) (sl c s p) q, sl_add, neg_add_cancel, sl_zero, dist_comm]

/-- **The two ends of a bond pull against each other.** -/
theorem pl_anti (p q : ℍ) : pl c p q = -pl c q p := by
  have h1 := hasDerivAt_pl (c := c) q p
  have h2 : HasDerivAt (fun s : ℝ => dist (sl c (-s) q) p ^ 2) (-pl c q p) 0 := by
    have h3 : HasDerivAt (fun s => dist (sl c s q) p ^ 2) (pl c q p) (-(0 : ℝ)) := by rw [neg_zero]; exact h1
    exact (HasDerivAt.comp (0 : ℝ) h3 (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
  exact (hasDerivAt_pl p q).unique (h2.congr_of_eventuallyEq (.of_forall fun s => by show dist _ _ ^ 2 = dist _ _ ^ 2; rw [dist_back]))

theorem pl_smul (w : Wl c σ D) (p q : ℍ) : pl c (σ • p) (σ • q) = pl c p q := by
  refine (hasDerivAt_pl _ _).unique ((hasDerivAt_pl p q).congr_of_eventuallyEq (.of_forall fun s => ?_))
  show dist _ _ ^ 2 = dist _ _ ^ 2
  rw [sl_comm w, dist_smul]

theorem pl_le {s₀ C : ℝ} (hs₀ : 0 < s₀) (hC : 0 ≤ C) {p : ℍ} (hp : ∀ s, |s| ≤ s₀ → dist (sl c s p) p ≤ C * |s|) (q : ℍ) : |pl c p q| ≤ 2 * C * dist p q := by
  have d0 : 0 ≤ dist p q := dist_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ s₀ ∧ C ^ 2 * δ ≤ ε := ⟨min s₀ (ε / (C ^ 2 + 1)), by positivity, min_le_left _ _, by
    have h3 : min s₀ (ε / (C ^ 2 + 1)) ≤ ε / (C ^ 2 + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 < min s₀ (ε / (C ^ 2 + 1)) := by positivity
    nlinarith⟩
  refine (hasDerivAt_pl p q).le_of_lip' (by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sl_zero]
  have a1 := hp s (hs.le.trans h1)
  have a2 : |dist (sl c s p) q - dist p q| ≤ C * |s| := (abs_dist_sub_le _ _ _).trans a1
  obtain ⟨x, hx⟩ : ∃ x, x = dist (sl c s p) q - dist p q := ⟨_, rfl⟩
  have e : dist (sl c s p) q ^ 2 - dist p q ^ 2 = (2 * dist p q + x) * x := by rw [hx]; ring
  rw [← hx] at a2
  rw [e, abs_mul]
  have a3 : |2 * dist p q + x| ≤ 2 * dist p q + C * |s| := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * dist p q)]; linarith)
  have hs' := abs_nonneg s
  calc _ ≤ (2 * dist p q + C * |s|) * (C * |s|) := mul_le_mul a3 a2 (abs_nonneg _) (by positivity)
    _ = (2 * C * dist p q + C ^ 2 * |s|) * |s| := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hs'
      have := mul_le_mul_of_nonneg_left hs.le (sq_nonneg C)
      linarith

/-! ## The distance in the coordinates along the wall -/

/-- The hyperbolic cosine of the distance. -/
theorem cosh_nc (p q : ℍ) : Real.cosh (dist p q) = (nc c p + nc c q - 2 * ((p.re - c) * (q.re - c))) / (2 * (p.im * q.im)) := by
  have hp := p.im_pos
  have hq := q.im_pos
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, nc, nc]
  have e1 : ((p : ℂ) - q).re = p.re - q.re := rfl
  have e2 : ((p : ℂ) - q).im = p.im - q.im := rfl
  have e3 : (p : ℂ).re = p.re := rfl
  have e4 : (p : ℂ).im = p.im := rfl
  have e5 : (q : ℂ).re = q.re := rfl
  have e6 : (q : ℂ).im = q.im := rfl
  rw [e1, e2, e3, e4, e5, e6]
  field_simp; ring

theorem exp_lg (p : ℍ) : Real.exp (2 * lgp c p) = nc c p := by rw [lgp, show 2 * (1 / 2 * Real.log (nc c p)) = Real.log (nc c p) by ring, Real.exp_log (nc_pos c p)]

theorem im_sq_le (p : ℍ) : p.im ^ 2 ≤ nc c p := by rw [nc]; have : (p : ℂ).im = p.im := rfl; rw [this]; nlinarith [sq_nonneg ((p : ℂ).re - c)]

/-- **The position along the wall changes by at most the distance.** -/
theorem log_le (p q : ℍ) : |lgp c q - lgp c p| ≤ dist p q := by
  obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (lgp c p) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.exp (lgp c q) := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ Real.exp_pos _
  have b0 : 0 < b := hb ▸ Real.exp_pos _
  have a2 : a ^ 2 = nc c p := by rw [ha, ← Real.exp_nat_mul, ← exp_lg p]; norm_num
  have b2 : b ^ 2 = nc c q := by rw [hb, ← Real.exp_nat_mul, ← exp_lg q]; norm_num
  have hp := p.im_pos
  have hq := q.im_pos
  have ch : Real.cosh (lgp c q - lgp c p) = (a ^ 2 + b ^ 2) / (2 * (a * b)) := by
    rw [Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, ← ha, ← hb]; field_simp; ring
  refine Real.cosh_le_cosh.1 ?_ |>.trans (le_of_eq (abs_of_nonneg dist_nonneg))
  rw [ch, cosh_nc (c := c), ← a2, ← b2]
  -- with `x² + y² = a²`, `x'² + y'² = b²`
  have ex : (p.re - c) ^ 2 + p.im ^ 2 = a ^ 2 := a2.symm
  have ex' : (q.re - c) ^ 2 + q.im ^ 2 = b ^ 2 := b2.symm
  obtain ⟨x, hx⟩ : ∃ x, x = p.re - c := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = q.re - c := ⟨_, rfl⟩
  rw [← hx] at ex ⊢
  rw [← hx'] at ex' ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = p.im := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = q.im := ⟨_, rfl⟩
  rw [← hy] at ex hp ⊢
  rw [← hy'] at ex' hq ⊢
  have key : x * x' + y * y' ≤ a * b := by
    have h1 : (x * x' + y * y') ^ 2 ≤ (a * b) ^ 2 := by rw [mul_pow, ← ex, ← ex']; nlinarith [sq_nonneg (x * y' - y * x')]
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have yab : y * y' ≤ a * b := by
    have h1 : (y * y') ^ 2 ≤ (a * b) ^ 2 := by rw [mul_pow, mul_pow]; exact mul_le_mul (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg x']) (by positivity) (by positivity)
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 ≤ (a * b - y * y') * (a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : 0 ≤ (a * b) * (a * b - x * x' - y * y') := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- **The pull in the coordinates along the wall.** -/
theorem pl_eq (p q : ℍ) : pl c q p * Real.sinh (dist p q) = dist p q * ((nc c q - nc c p) / (p.im * q.im)) := by
  have hp := p.im_pos
  have hq := q.im_pos
  rcases eq_or_ne p q with e | hne
  · subst e; simp
  have d0 : 0 < dist p q := dist_pos.2 hne
  have h1 := hasDerivAt_pl (c := c) q p
  have e0 : dist (sl c 0 q) p = dist p q := by rw [sl_zero, dist_comm]
  have h2 := h1.sqrt (by rw [e0]; positivity)
  have h3 : HasDerivAt (fun s => dist (sl c s q) p) (pl c q p / (2 * dist p q)) 0 := by
    have : (fun s => √(dist (sl c s q) p ^ 2)) = fun s => dist (sl c s q) p := funext fun s => Real.sqrt_sq dist_nonneg
    rw [this, e0, Real.sqrt_sq d0.le] at h2; exact h2
  have h4 := h3.cosh
  rw [e0] at h4
  have h5 : HasDerivAt (fun s => Real.cosh (dist (sl c s q) p)) ((nc c q - nc c p) / (2 * (p.im * q.im))) 0 := by
    have e : (fun s => Real.cosh (dist (sl c s q) p)) = fun s => (Real.exp s * nc c q + Real.exp (-s) * nc c p - 2 * ((q.re - c) * (p.re - c))) / (2 * (p.im * q.im)) := funext fun s => by
      have r1 : (sl c s q).re - c = Real.exp s * (q.re - c) := by
        have := congrArg Complex.re (sl_coe (c := c) s q)
        simp at this
        have h : (sl c s q : ℂ).re = (sl c s q).re := rfl
        rw [← h]; rw [show ((sl c s q : ℍ) : ℂ).re = _ from congrArg Complex.re (sl_coe (c := c) s q)]
        rw [Complex.add_re, Complex.re_ofReal_mul]; simp
      have r2 : nc c (sl c s q) = Real.exp s ^ 2 * nc c q := by
        have h1 : ((sl c s q : ℍ) : ℂ).re - c = Real.exp s * (q.re - c) := r1
        have h2 : ((sl c s q : ℍ) : ℂ).im = Real.exp s * q.im := sl_im s q
        have h3 : (q : ℂ).re = q.re := rfl
        have h4 : (q : ℂ).im = q.im := rfl
        rw [nc, h1, h2, nc, h3, h4]; ring
      rw [cosh_nc (c := c), r1, r2, sl_im, Real.exp_neg]
      have := Real.exp_pos s
      field_simp
    rw [e]
    have a := (((Real.hasDerivAt_exp 0).mul_const (nc c q)).add (((hasDerivAt_neg (0 : ℝ)).exp).mul_const (nc c p))).sub_const (2 * ((q.re - c) * (p.re - c)))
    refine (a.div_const (2 * (p.im * q.im))).congr_deriv ?_
    simp; ring
  have h6 := h4.unique h5
  field_simp at h6 ⊢
  linarith

theorem sinh_sub_le {x : ℝ} (h : |x| ≤ 1) : |Real.sinh x - x| ≤ x ^ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le h
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg])
  rw [Real.sinh_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **Near the wall the pull is twice the difference of the positions along it.** -/
theorem pl_near {ω : ℝ} (hω : 0 ≤ ω) {p q : ℍ} (hp : nc c p ≤ (1 + ω) * p.im ^ 2) (hq : nc c q ≤ (1 + ω) * q.im ^ 2) (hd : dist p q ≤ 1) :
    |pl c q p - 2 * (lgp c q - lgp c p)| ≤ 4 * dist p q ^ 2 + 2 * ω * dist p q := by
  obtain ⟨d, hdd⟩ : ∃ d, d = dist p q := ⟨_, rfl⟩
  have d0' : 0 ≤ d := hdd ▸ dist_nonneg
  have hlog := log_le (c := c) p q
  have hpl := pl_eq (c := c) p q
  have yp := p.im_pos
  have yq := q.im_pos
  rw [← hdd] at hd hlog hpl ⊢
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = lgp c q - lgp c p := ⟨_, rfl⟩
  rw [← hδ] at hlog ⊢
  rcases d0'.eq_or_lt with e | d0
  · have h1 : p = q := dist_eq_zero.1 (by rw [← hdd, ← e])
    have h2 : pl c q p = 0 := by subst h1; have := pl_anti (c := c) p p; linarith
    have h3 : δ = 0 := by rw [hδ, h1, sub_self]
    rw [h2, h3, ← e]; simp
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sinh d := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; exact Real.sinh_pos_iff.2 d0
  rw [← hS] at hpl
  -- the two lengths
  obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (lgp c p) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.exp (lgp c q) := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ Real.exp_pos _
  have b0 : 0 < b := hb ▸ Real.exp_pos _
  have a2 : a ^ 2 = nc c p := by rw [ha, ← Real.exp_nat_mul, ← exp_lg p]; norm_num
  have b2 : b ^ 2 = nc c q := by rw [hb, ← Real.exp_nat_mul, ← exp_lg q]; norm_num
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = a * b / (p.im * q.im) := ⟨_, rfl⟩
  have κ1 : 1 ≤ κ ∧ κ ≤ 1 + ω := by
    have i1 : p.im ≤ a := abs_le_of_sq_le_sq' (by rw [a2]; exact im_sq_le p) a0.le |>.2
    have i2 : q.im ≤ b := abs_le_of_sq_le_sq' (by rw [b2]; exact im_sq_le q) b0.le |>.2
    rw [hκ]
    refine ⟨(one_le_div (by positivity)).2 (mul_le_mul i1 i2 yq.le a0.le), (div_le_iff₀ (by positivity)).2 ?_⟩
    have i3 : (a * b) ^ 2 ≤ ((1 + ω) * (p.im * q.im)) ^ 2 := by
      calc (a * b) ^ 2 = nc c p * nc c q := by rw [mul_pow, a2, b2]
        _ ≤ ((1 + ω) * p.im ^ 2) * ((1 + ω) * q.im ^ 2) := mul_le_mul hp hq (nc_pos c q).le (by positivity)
        _ = _ := by ring
    exact (abs_le_of_sq_le_sq' i3 (by positivity)).2
  have sh : (nc c q - nc c p) / (p.im * q.im) = κ * (2 * Real.sinh δ) := by
    rw [hδ, Real.sinh_eq, neg_sub, Real.exp_sub, Real.exp_sub, ← ha, ← hb, hκ, ← a2, ← b2]; field_simp
  rw [sh] at hpl
  have e1 : pl c q p = 2 * κ * (d * Real.sinh δ / S) := by field_simp; linarith
  have hδ1 : |δ| ≤ 1 := hlog.trans hd
  have k1 : |Real.sinh δ| ≤ S := by rw [hS, Real.abs_sinh]; exact Real.sinh_le_sinh.2 hlog
  have k2 := sinh_sub_le hδ1
  have k3 := sinh_sub_le (x := d) (by rw [abs_of_pos d0]; exact hd)
  rw [← hS] at k3
  have k4 : δ ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hlog).1]) (abs_le.1 hlog).2
  have k5 : |d * Real.sinh δ / S| ≤ d := by
    rw [abs_div, abs_mul, abs_of_pos d0, abs_of_pos S0, div_le_iff₀ S0]; exact mul_le_mul_of_nonneg_left k1 d0.le
  have k6 : |d * Real.sinh δ / S - δ| ≤ 2 * d ^ 2 := by
    have e2 : d * Real.sinh δ / S - δ = (Real.sinh δ - δ) - (S - d) * (Real.sinh δ / S) := by field_simp; ring
    have e3 : |Real.sinh δ / S| ≤ 1 := by rw [abs_div, abs_of_pos S0]; exact (div_le_one S0).2 k1
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul k3 e3 (abs_nonneg _) (sq_nonneg d)
    linarith
  have e4 : pl c q p - 2 * δ = 2 * (κ - 1) * (d * Real.sinh δ / S) + 2 * (d * Real.sinh δ / S - δ) := by rw [e1]; ring
  rw [e4]
  refine (abs_add_le _ _).trans ?_
  have f1 : |2 * (κ - 1) * (d * Real.sinh δ / S)| ≤ 2 * ω * d := by
    rw [abs_mul, abs_of_nonneg (by linarith [κ1.1] : 0 ≤ 2 * (κ - 1))]
    exact mul_le_mul (by linarith [κ1.2]) k5 (abs_nonneg _) (by positivity)
  have f2 : |2 * (d * Real.sinh δ / S - δ)| ≤ 4 * d ^ 2 := by rw [abs_mul, abs_two]; linarith
  linarith

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.pl_anti
#print axioms RH.GravityLaw.OnTheWall.log_le
#print axioms RH.GravityLaw.OnTheWall.pl_near
