import Vendor.Whole.Jan01.SphereField.Turn

/-!
# A test that the observer makes at one moment

**In plain words.** The observer's moments are the meridians of the sphere, the half-planes round the axis that the turns leave alone. A test at one moment is a mean of the field over one meridian. A meridian has no area, so that it is a test at all needs a reason:
with `θ` the angle and `∂` the rate along the turn, `∫ (u + θ ∂u)` over the circle from `−π` to `π` is `2π u(π)`. The left side is bounded by the energy.

* `mer`: this mean, with a weight that is zero near the axis. `mer_bound`.
* `integral_rate`: the mean of a rate along the turn is zero.
* **`mer_zero`**: `mer` is zero on every wave that is zero near the meridian: it is a test at one moment.
* `now`: `mer` and its image in the plane of the meridian. `now_flip`: the mirror moves it by half a turn. `now_moves`: a half turn changes it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SphereField

open Set Filter MeasureTheory RH.CascadeBoxes

open scoped Topology InnerProductSpace ContDiff

variable {d : ℕ} (hd : 1 ≤ d)

/-- The place in the plane of the turns. -/
def spot (x : Amb d) : ℂ := ⟨x 0, x (ione hd)⟩

/-- The angle. -/
def ang (x : Amb d) : ℝ := (Complex.log (spot hd x)).im

/-- The weight, zero near the axis. -/
def bump (x : Amb d) : ℝ := Real.smoothTransition (4 * (x 0 ^ 2 + x (ione hd) ^ 2) - 1)

theorem coord_c1 (i : Fin (d + 1)) : ContDiff ℝ 1 fun x : Amb d => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem bump_c1 : ContDiff ℝ 1 (bump hd) :=
  (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_const.mul (((coord_c1 0).pow 2).add ((coord_c1 _).pow 2))).sub contDiff_const)

theorem bump_nonneg (x : Amb d) : 0 ≤ bump hd x := Real.smoothTransition.nonneg _
theorem bump_le (x : Amb d) : |bump hd x| ≤ 1 := by rw [abs_of_nonneg (bump_nonneg hd x)]; exact Real.smoothTransition.le_one _

theorem bump_rot (t : ℝ) (x : Amb d) : bump hd (rot hd t x) = bump hd x := by
  rw [bump, bump, rot_apply, rot_zero, rot_one]; congr 1
  linear_combination 4 * (x 0 ^ 2 + x (ione hd) ^ 2) * Real.sin_sq_add_cos_sq t

theorem flip_one (x : Amb d) : flip d x (ione hd) = x (ione hd) := by rw [flip_apply, sg, if_neg (ione_ne hd), one_mul]

theorem bump_flip (x : Amb d) : bump hd (flip d x) = bump hd x := by rw [bump, bump, flip_zero, flip_one hd]; congr 1; ring

theorem ang_eq (x : Amb d) : ang hd x = Complex.arg (spot hd x) := Complex.log_im _

theorem ang_le (x : Amb d) : |ang hd x| ≤ Real.pi := by rw [ang_eq]; exact Complex.abs_arg_le_pi _

theorem spot_cont : Continuous (spot hd) := by
  have : spot hd = fun x => ((x 0 : ℝ) : ℂ) + ((x (ione hd) : ℝ) : ℂ) * Complex.I := funext fun x => by apply Complex.ext <;> simp [spot]
  rw [this]; fun_prop

theorem ang_meas : Measurable (ang hd) := Complex.measurable_im.comp (Complex.measurable_log.comp (spot_cont hd).measurable)

/-- The rate along the turn. -/
abbrev spin : (Amb d → ℝ) → Amb d → ℝ := rate (0, ione hd)

/-- The rate is the derivative along the turn. -/
theorem spin_deriv {u : Amb d → ℝ} {x : Amb d} (hu : DifferentiableAt ℝ u x) : HasDerivAt (fun t => u (rot hd t x)) (spin hd u x) 0 := by
  have h := rot_deriv hd 0 x
  rw [rot_nil] at h
  have h2 : HasFDerivAt u (fderiv ℝ u x) (rot hd 0 x) := by rw [rot_nil]; exact hu.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h

/-- **The mean of a rate along the turn is zero.** -/
theorem integral_rate {v : Amb d → ℝ} (hv : ContDiff ℝ 1 v) : ∫ x, spin hd v x ∂(sph d) = 0 := by
  have hμ : Round (sph d) := sph_round
  have := hμ.fin
  have cr := continuous_rate (0, ione hd) hv
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Amb d) 1).exists_bound_of_continuousOn cr.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sph d) (x₀ := (0 : ℝ)) (F := fun t x => v (rot hd t x)) (F' := fun t x => spin hd v (rot hd t x)) (s := univ) (bound := fun _ => C) Filter.univ_mem
    (Eventually.of_forall fun t => (hμ.integrable (hv.continuous.comp (rot hd t).continuous)).aestronglyMeasurable) (hμ.integrable (hv.continuous.comp (rot hd 0).continuous)) (hμ.integrable (cr.comp (rot hd 0).continuous)).aestronglyMeasurable
    (hμ.unit.mono fun x hx t _ => hC (rot hd t x) (by rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, hx])) (integrable_const C)
    (ae_of_all _ fun x t _ => (hv.differentiable one_ne_zero (rot hd t x)).hasFDerivAt.comp_hasDerivAt t (rot_deriv hd t x))).2
  have e : (fun t => ∫ x, v (rot hd t x) ∂(sph d)) = fun _ => ∫ x, v x ∂(sph d) := funext fun t => (sph_iso (rot hd t)).integral_comp (rot hd t).toHomeomorph.measurableEmbedding v
  rw [e] at h
  have := h.unique (hasDerivAt_const _ _)
  simpa only [rot_nil] using this

section mer
variable {s : ℝ} [hs : Fact (0 < s)]

/-- The energy bounds the mean squares. -/
theorem energy_ge (v : Wave d (sph d) s) : (∫ x, spin hd v.fn x ^ 2 ∂(sph d)) + s * ∫ x, v.fn x ^ 2 ∂(sph d) ≤ ‖v‖ ^ 2 := by
  have hμ : Round (sph d) := sph_round
  have iv2 : Integrable (fun x => v.fn x ^ 2) (sph d) := hμ.integrable (v.c1.continuous.pow 2)
  have ir2 : Integrable (fun x => spin hd v.fn x ^ 2) (sph d) := hμ.integrable ((continuous_rate _ v.c1).pow 2)
  rw [norm_sq_eq, engy, ← integral_const_mul, ← integral_add ir2 (iv2.const_mul s)]
  refine integral_mono (ir2.add (iv2.const_mul s)) (hμ.integrable (continuous_dens s v.c1 v.c1)) fun x => ?_
  have hne : ((0 : Fin (d + 1)), ione hd) ≠ (ione hd, 0) := fun h => ione_ne hd (congrArg Prod.fst h).symm
  have h4 : rate (0, ione hd) v.fn x ^ 2 + rate (ione hd, 0) v.fn x ^ 2 ≤ ∑ a, rate a v.fn x * rate a v.fn x := by
    refine (le_of_eq (Finset.sum_pair (f := fun a => rate a v.fn x ^ 2) hne).symm).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => sq_nonneg _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => sq _))
  have h5 : rate (ione hd, 0) v.fn x = -rate (0, ione hd) v.fn x := by
    rw [rate, rate, ← map_neg]; congr 1; simp only [turn]; abel
  rw [h5, neg_sq] at h4
  show rate (0, ione hd) v.fn x ^ 2 + s * v.fn x ^ 2 ≤ 1 / 2 * _ + s * (v.fn x * v.fn x)
  rw [← sq (v.fn x)]; linarith

/-- What is averaged. -/
def part (u : Amb d → ℝ) (x : Amb d) : ℝ := bump hd x * u x + (bump hd x * ang hd x) * spin hd u x

theorem part_int {u : Amb d → ℝ} (hu : ContDiff ℝ 1 u) : Integrable (part hd u) (sph d) := by
  have hμ : Round (sph d) := sph_round
  refine (hμ.integrable ((bump_c1 hd).continuous.mul hu.continuous)).add ?_
  refine (hμ.integrable (continuous_rate _ hu)).bdd_mul (c := Real.pi) ((bump_c1 hd).continuous.measurable.mul (ang_meas hd)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (bump_le hd x) (ang_le hd x) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem part_le (v : Wave d (sph d) s) : |∫ x, part hd v.fn x ∂(sph d)| ≤ (√((sph d).real univ / s) + Real.pi * √((sph d).real univ)) * ‖v‖ := by
  have hμ : Round (sph d) := sph_round
  have := hμ.fin
  have hs0 := hs.out
  have cr := continuous_rate (0, ione hd) v.c1
  have iv : Integrable (fun x => |v.fn x|) (sph d) := hμ.integrable v.c1.continuous.abs
  have iv2 : Integrable (fun x => v.fn x ^ 2) (sph d) := hμ.integrable (v.c1.continuous.pow 2)
  have ir : Integrable (fun x => |spin hd v.fn x|) (sph d) := hμ.integrable cr.abs
  have ir2 : Integrable (fun x => spin hd v.fn x ^ 2) (sph d) := hμ.integrable (cr.pow 2)
  have en := energy_ge hd v
  have c1 := mean_sq ir ir2
  have c2 := mean_sq iv iv2
  obtain ⟨A, hA⟩ : ∃ A, A = (sph d).real univ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ measureReal_nonneg
  rw [← hA] at c1 c2 ⊢
  have n1 : 0 ≤ ∫ x, spin hd v.fn x ^ 2 ∂(sph d) := integral_nonneg fun x => sq_nonneg _
  have n2 : 0 ≤ ∫ x, v.fn x ^ 2 ∂(sph d) := integral_nonneg fun x => sq_nonneg _
  have b1 : ∫ x, |spin hd v.fn x| ∂(sph d) ≤ √A * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hA0]
    exact c1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hA0)
  have b2 : ∫ x, |v.fn x| ∂(sph d) ≤ √(A / s) * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left (show s * ∫ x, v.fn x ^ 2 ∂(sph d) ≤ ‖v‖ ^ 2 by linarith) hA0
    nlinarith
  have b3 : |∫ x, part hd v.fn x ∂(sph d)| ≤ ∫ x, (|v.fn x| + Real.pi * |spin hd v.fn x|) ∂(sph d) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (iv.add (ir.const_mul _)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (bump_le hd x)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_mul]; exact (mul_le_mul (bump_le hd x) (ang_le hd x) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  rw [integral_add iv (ir.const_mul _), integral_const_mul] at b3
  have := mul_le_mul_of_nonneg_left b1 Real.pi_pos.le
  linarith

/-- **The mean over a meridian.** -/
def mer : Wave d (sph d) s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ x, part hd u.fn x ∂(sph d)
      map_add' := fun u v => by
        rw [← integral_add (part_int hd u.c1) (part_int hd v.c1)]
        exact integral_congr_ae (ae_of_all _ fun x => by
          show bump hd x * (u.fn x + v.fn x) + _ * rate _ (u + v).fn x = _
          rw [rate_add]; simp only [part]; ring)
      map_smul' := fun c u => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by
          show bump hd x * (c * u.fn x) + _ * rate _ (c • u).fn x = _
          rw [rate_smul]; simp only [part]; ring) }
    (√((sph d).real univ / s) + Real.pi * √((sph d).real univ)) fun u => by rw [Real.norm_eq_abs]; exact part_le hd u

theorem mer_apply (u : Wave d (sph d) s) : mer hd u = ∫ x, part hd u.fn x ∂(sph d) := rfl

/-- **It is a test at one moment**: zero on every wave that is zero near the meridian `θ = π`. -/
theorem mer_zero (w : Wave d (sph d) s) {c b : ℝ} (hc : 0 < c) (h0 : ∀ x, 0 < -c * x 0 + b * x (ione hd) → w.fn x = 0) : mer hd w = 0 := by
  have o1 : IsOpen {x : Amb d | 0 < -c * x 0 + b * x (ione hd)} := isOpen_lt continuous_const (by fun_prop)
  have o2 : IsOpen {x : Amb d | 4 * (x 0 ^ 2 + x (ione hd) ^ 2) - 1 < 0} := isOpen_lt (by fun_prop) continuous_const
  have slit : ∀ x : Amb d, ¬ 0 < -c * x 0 + b * x (ione hd) → ¬ 4 * (x 0 ^ 2 + x (ione hd) ^ 2) - 1 < 0 → spot hd x ∈ Complex.slitPlane := fun x h1 h2 => by
    rw [Complex.mem_slitPlane_iff]
    by_cases h : x (ione hd) = 0
    · left
      show 0 < x 0
      rw [h] at h1 h2
      have : 0 ≤ x 0 := by by_contra hn; exact h1 (by nlinarith)
      rcases this.eq_or_lt with h3 | h3
      · rw [← h3] at h2; norm_num at h2
      · exact h3
    · right; exact h
  have sp : ContDiff ℝ 1 (spot hd) := by
    have : spot hd = fun x => ((x 0 : ℝ) : ℂ) + ((x (ione hd) : ℝ) : ℂ) * Complex.I := funext fun x => by apply Complex.ext <;> simp [spot]
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp (coord_c1 0)).add ((Complex.ofRealCLM.contDiff.comp (coord_c1 _)).mul contDiff_const)
  have smooth : ∀ x, spot hd x ∈ Complex.slitPlane → ContDiffAt ℝ 1 (ang hd) x := fun x hx =>
    Complex.imCLM.contDiff.contDiffAt.comp x (((Complex.contDiffAt_log (n := 1) hx).restrict_scalars ℝ).comp x sp.contDiffAt)
  obtain ⟨v, hv⟩ : ∃ v : Amb d → ℝ, v = fun x => bump hd x * ang hd x * w.fn x := ⟨_, rfl⟩
  have near : ∀ x, (0 < -c * x 0 + b * x (ione hd) → w.fn =ᶠ[𝓝 x] fun _ => 0) ∧ (4 * (x 0 ^ 2 + x (ione hd) ^ 2) - 1 < 0 → bump hd =ᶠ[𝓝 x] fun _ => 0) := fun x =>
    ⟨fun h => by filter_upwards [o1.mem_nhds h] with y hy using h0 y hy, fun h => by filter_upwards [o2.mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)⟩
  have vz : ∀ x, (0 < -c * x 0 + b * x (ione hd) ∨ 4 * (x 0 ^ 2 + x (ione hd) ^ 2) - 1 < 0) → v =ᶠ[𝓝 x] fun _ => 0 := fun x h => by
    rcases h with h | h
    · filter_upwards [(near x).1 h] with y hy; rw [hv]; show _ * w.fn y = 0; rw [hy, mul_zero]
    · filter_upwards [(near x).2 h] with y hy; rw [hv]; show bump hd y * _ * _ = 0; rw [hy, zero_mul, zero_mul]
  have v1 : ContDiff ℝ 1 v := contDiff_iff_contDiffAt.2 fun x => by
    by_cases h : 0 < -c * x 0 + b * x (ione hd) ∨ 4 * (x 0 ^ 2 + x (ione hd) ^ 2) - 1 < 0
    · exact contDiffAt_const.congr_of_eventuallyEq (vz x h)
    · rw [not_or] at h
      rw [hv]
      exact ((bump_c1 hd).contDiffAt.mul (smooth x (slit x h.1 h.2))).mul w.c1.contDiffAt
  have e : ∀ x, part hd w.fn x = spin hd v x := fun x => by
    by_cases h : 0 < -c * x 0 + b * x (ione hd) ∨ 4 * (x 0 ^ 2 + x (ione hd) ^ 2) - 1 < 0
    · have r : spin hd v x = 0 := by show fderiv ℝ v x _ = 0; rw [(vz x h).fderiv_eq]; simp
      rw [r, part]
      rcases h with h | h
      · have r2 : spin hd w.fn x = 0 := by show fderiv ℝ w.fn x _ = 0; rw [((near x).1 h).fderiv_eq]; simp
        rw [r2, ((near x).1 h).self_of_nhds]; ring
      · rw [((near x).2 h).self_of_nhds]; ring
    · rw [not_or] at h
      have hx := slit x h.1 h.2
      have a1 : HasDerivAt (fun t => ang hd (rot hd t x)) 1 0 := by
        have z1 : ∀ t, spot hd (rot hd t x) = Complex.exp (t * Complex.I) * spot hd x := fun t => by
          rw [Complex.exp_mul_I]
          apply Complex.ext
          · simp [spot, rot_apply, rot_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
          · simp [spot, rot_apply, rot_one, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]; ring
        have z2 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * spot hd x) (Complex.I * spot hd x) 0 := by
          have := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp).mul_const (spot hd x)
          simpa using this
        have z3 := z2.clog_real (by simpa using hx)
        have z4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) z3
        have hne : spot hd x ≠ 0 := Complex.slitPlane_ne_zero hx
        refine (z4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · show (Complex.log (spot hd (rot hd t x))).im = (Complex.log _).im; rw [z1]
        · simp [hne]
      have d1 := (a1.const_mul (bump hd x)).mul (spin_deriv hd (w.c1.differentiable one_ne_zero x))
      have d2 := spin_deriv hd (v1.differentiable one_ne_zero x)
      have e1 : (fun t => v (rot hd t x)) = (fun t => bump hd x * ang hd (rot hd t x)) * fun t => w.fn (rot hd t x) := funext fun t => by
        rw [hv]; show bump hd (rot hd t x) * _ * _ = bump hd x * _ * _; rw [bump_rot]
      rw [e1] at d2
      rw [d2.unique d1, part]
      simp only [rot_nil]; ring
  rw [mer_apply]
  simp only [e]
  exact integral_rate hd v1

/-- The reflection in the plane of the meridian. -/
def side : Amb d ≃ₗᵢ[ℝ] Amb d := (flip d).trans (rot hd Real.pi)

theorem side_apply (x : Amb d) : side hd x = rot hd Real.pi (flip d x) := rfl
theorem side_zero (x : Amb d) : side hd x 0 = x 0 := by rw [side_apply, rot_apply, rot_zero, flip_zero]; simp
theorem side_one (x : Amb d) : side hd x (ione hd) = -x (ione hd) := by rw [side_apply, rot_apply, rot_one, flip_zero, flip_one]; simp

theorem side_side (x : Amb d) : side hd (side hd x) = x := by
  rw [side_apply, side_apply, flip_rot, RH.CascadeBoxes.flip_flip, ← rot_add, add_neg_cancel, rot_nil]

/-- **A test at the moment `θ = π`**, the same seen from both sides. -/
def now : Wave d (sph d) s →L[ℝ] ℝ := mer hd + RH.SphereField.pull (side hd) (mer hd)

theorem now_apply (u : Wave d (sph d) s) : now hd u = mer hd u + mer hd (move (side hd) u) := rfl

theorem now_side (u : Wave d (sph d) s) : now hd (move (side hd) u) = now hd u := by
  have e : move (side hd) (move (side hd) u) = u := wave_ext fun x => by rw [move_fn, move_fn, side_side]
  rw [now_apply, now_apply, e, add_comm]

/-- **The mirror moves it by half a turn.** -/
theorem now_flip : RH.SphereField.pull (flip d) (now hd : Wave d (sph d) s →L[ℝ] ℝ) = RH.SphereField.pull (rot hd (-Real.pi)) (now hd) := by
  ext u
  rw [pull_apply, pull_apply, ← now_side hd (move (rot hd (-Real.pi)) u)]
  congr 1
  exact wave_ext fun x => by rw [move_fn, move_fn, move_fn, side_apply, ← rot_add, neg_add_cancel, rot_nil]

theorem now_zero (w : Wave d (sph d) s) {c b : ℝ} (hc : 0 < c) (h0 : ∀ x, 0 < -c * x 0 + b * x (ione hd) → w.fn x = 0) : now hd w = 0 := by
  rw [now_apply, mer_zero hd w hc h0, mer_zero hd _ hc (b := -b) fun x hx => ?_, add_zero]
  rw [move_fn]
  exact h0 _ (by rw [side_zero, side_one]; linarith)

/-- **A half turn changes it.** -/
theorem now_moves : RH.SphereField.pull (rot hd Real.pi) (now hd : Wave d (sph d) s →L[ℝ] ℝ) ≠ now hd := by
  have hμ : Round (sph d) := sph_round
  intro h
  obtain ⟨u, hu⟩ : ∃ u : Wave d (sph d) s, u = Wave.mk (fun x => x 0) c1_zero := ⟨_, rfl⟩
  have uf : ∀ x, u.fn x = x 0 := fun x => by rw [hu]; rfl
  have e1 : move (rot hd Real.pi) u = -u := wave_ext fun x => by
    rw [move_fn, uf, rot_apply, rot_zero, show (-u).fn x = -u.fn x from rfl, uf]; simp
  have e2 : move (side hd) u = u := wave_ext fun x => by rw [move_fn, uf, uf, side_zero]
  have h1 := congrArg (fun f : Wave d (sph d) s →L[ℝ] ℝ => f u) h
  simp only [pull_apply, e1, map_neg] at h1
  have h2 : mer hd u = 0 := by rw [now_apply, e2] at h1; linarith
  have r : ∀ x, spin hd u.fn x = -x (ione hd) := fun x => by
    have : u.fn = fun x : Amb d => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1)) x := funext uf
    show fderiv ℝ u.fn x (turn (0, ione hd) x) = _
    rw [this, ContinuousLinearMap.fderiv]
    simp [turn, axis, (ione_ne hd).symm]
  have i1 : Integrable (fun x => bump hd x * x 0) (sph d) := hμ.integrable ((bump_c1 hd).continuous.mul (by fun_prop))
  have z1 : ∫ x, bump hd x * x 0 ∂(sph d) = 0 := by
    have := (sph_iso (flip d)).integral_comp (flip d).toHomeomorph.measurableEmbedding fun x => bump hd x * x 0
    simp only [bump_flip, flip_zero, mul_neg, integral_neg] at this
    linarith
  have i3 := part_int hd u.c1
  obtain ⟨g, hg⟩ : ∃ g : Amb d → ℝ, g = fun x => bump hd x * (ang hd x * x (ione hd)) := ⟨_, rfl⟩
  have pe : ∀ x, part hd u.fn x = bump hd x * x 0 - g x := fun x => by rw [part, r, uf, hg]; ring
  have i2 : Integrable g (sph d) := (i1.sub i3).congr (ae_of_all _ fun x => by show bump hd x * x 0 - part hd u.fn x = _; rw [pe]; ring)
  have g0 : ∀ x, 0 ≤ g x := fun x => by
    rw [hg]
    refine mul_nonneg (bump_nonneg hd x) ?_
    rw [ang_eq]
    rcases le_or_gt 0 (x (ione hd)) with h | h
    · exact mul_nonneg (Complex.arg_nonneg_iff.2 h) h
    · exact (mul_pos_of_neg_of_neg (Complex.arg_neg_iff.2 h) h).le
  rw [mer_apply] at h2
  simp only [pe] at h2
  rw [integral_sub i1 i2, z1, zero_sub, neg_eq_zero, integral_eq_zero_iff_of_nonneg g0 i2] at h2
  -- but it is positive on an open piece of the sphere
  obtain ⟨O, hO⟩ : ∃ O : Set (Amb d), O = {x | 1 / 2 < x (ione hd) ^ 2} ∩ {x | 0 < x (ione hd)} := ⟨_, rfl⟩
  have oO : IsOpen O := by rw [hO]; exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))
  have gO : ∀ x ∈ O, g x ≠ 0 := fun x hx => by
    rw [hO] at hx
    have h1 : 1 / 2 < x (ione hd) ^ 2 := hx.1
    have h2 : 0 < x (ione hd) := hx.2
    have b1 : bump hd x = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [sq_nonneg (x 0)])
    have a1 : ang hd x ≠ 0 := by rw [ang_eq]; intro h; exact h2.ne' (Complex.arg_eq_zero_iff.1 h).2
    rw [hg]; show bump hd x * _ ≠ 0
    rw [b1, one_mul]; exact mul_ne_zero a1 h2.ne'
  have n0 : sph d O = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h2)
    exact gO x hx
  rw [sph, Measure.map_apply measurable_subtype_coe oO.measurableSet] at n0
  have pos := (oO.preimage continuous_subtype_val).measure_pos ((volume : Measure (Amb d)).toSphere) ⟨⟨axis (ione hd), by simp [axis]⟩, by rw [hO]; simp [axis]; norm_num⟩
  exact pos.ne' n0

end mer

end RH.SphereField
