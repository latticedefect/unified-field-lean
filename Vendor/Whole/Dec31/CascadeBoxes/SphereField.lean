import Vendor.Whole.Dec31.CascadeBoxes.Mirror

/-!
# The free field on the sphere is reflection positive, for every mass and every dimension

Tom, 2026-12-31: "do all of it". The box is from Emad Mostaque's CASCADE (`Physics/Scalar/Selection.lean`), who proves it for spheres of dimension two and more with their harmonics. Here it is `mirror_positive`, and the work is to see that the equator of a sphere is a mirror.

* `turn`, `rate`: the turns of the sphere, and the rate of a function along a turn. `engy`: the energy `∫ ½ ∑ (L_{ij} u)² + s u²` over the sphere, `s > 0` the square of the mass: the first part is `∫ |∇u|²`.
* `sph`: the area of the sphere, as a measure on the space around it. `sph_flip`: the reflection keeps it. `sph_equator`: the equator has area zero.
* `cut_small`: an odd function is small at the equator, so cutting it off there costs little.
* **`sphere_mirror`**: the reflection of the sphere in its equator is a mirror for the energy. **`sphere_positive`**: so the free field on the sphere is reflection positive: for a test `ρ` bounded and zero on one half, the correlation of its image with it is never negative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CascadeBoxes

open Set Filter MeasureTheory

open scoped Topology InnerProductSpace ContDiff Pointwise

/-- The space around the sphere of dimension `d`. -/
abbrev Amb (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

variable {d : ℕ}

/-! ## 1. The reflection and the turns -/

/-- **The reflection in the equator** `x₀ = 0`. -/
def flip (d : ℕ) : Amb d ≃ₗᵢ[ℝ] Amb d := LinearIsometryEquiv.piLpCongrRight 2 fun i => if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- Its signs. -/
def sg (i : Fin (d + 1)) : ℝ := if i = 0 then -1 else 1

theorem sg_sq (i : Fin (d + 1)) : sg i * sg i = 1 := by rw [sg]; split_ifs <;> norm_num

theorem flip_apply (x : Amb d) (i : Fin (d + 1)) : flip d x i = sg i * x i := by
  show (if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) (x i) = _
  rw [sg]; split_ifs <;> simp

theorem flip_flip (x : Amb d) : flip d (flip d x) = x := by
  ext i; rw [flip_apply, flip_apply, ← mul_assoc, sg_sq, one_mul]

theorem flip_zero (x : Amb d) : flip d x 0 = -x 0 := by rw [flip_apply, sg, if_pos rfl]; ring

/-- The axis `i`. -/
def axis (i : Fin (d + 1)) : Amb d := EuclideanSpace.single i 1

/-- **The turn** in the plane of two axes, as a direction at each point. -/
def turn (a : Fin (d + 1) × Fin (d + 1)) (x : Amb d) : Amb d := x a.1 • axis a.2 - x a.2 • axis a.1

theorem turn_flip (a : Fin (d + 1) × Fin (d + 1)) (x : Amb d) : flip d (turn a x) = (sg a.1 * sg a.2) • turn a (flip d x) := by
  ext i
  rw [flip_apply]
  simp only [turn, axis, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, flip_apply, EuclideanSpace.single_apply]
  have h1 := sg_sq a.1
  have h2 := sg_sq a.2
  by_cases e1 : i = a.1 <;> by_cases e2 : i = a.2
  · subst e1; rw [if_pos rfl, if_pos e2, ← e2]; ring
  · subst e1; rw [if_pos rfl, if_neg e2]; linear_combination (sg a.1 * x a.2) * h2
  · subst e2; rw [if_neg e1, if_pos rfl]; linear_combination (-(sg a.2 * x a.1)) * h1
  · rw [if_neg e1, if_neg e2]; ring

theorem continuous_turn (a : Fin (d + 1) × Fin (d + 1)) : Continuous (turn a : Amb d → Amb d) := by unfold turn; fun_prop

/-- The rate of `u` along the turn. -/
def rate (a : Fin (d + 1) × Fin (d + 1)) (u : Amb d → ℝ) (x : Amb d) : ℝ := fderiv ℝ u x (turn a x)

theorem continuous_rate (a : Fin (d + 1) × Fin (d + 1)) {u : Amb d → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (rate a u) := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_turn a)

theorem rate_flip (a : Fin (d + 1) × Fin (d + 1)) {u : Amb d → ℝ} (hu : ContDiff ℝ 1 u) (x : Amb d) : rate a (fun x => u (flip d x)) x = sg a.1 * sg a.2 * rate a u (flip d x) := by
  have h := ((hu.differentiable one_ne_zero) (flip d x)).hasFDerivAt.comp x (flip d).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have e : fderiv ℝ (fun x => u (flip d x)) x (turn a x) = fderiv ℝ u (flip d x) (flip d (turn a x)) := congrArg (fun L : Amb d →L[ℝ] ℝ => L (turn a x)) h.fderiv
  rw [rate, e, turn_flip, map_smul, smul_eq_mul, rate]

/-! ## 2. The energy -/

/-- The density of the energy. -/
def dens (s : ℝ) (u v : Amb d → ℝ) (x : Amb d) : ℝ := 1 / 2 * ∑ a, rate a u x * rate a v x + s * (u x * v x)

theorem continuous_dens (s : ℝ) {u v : Amb d → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) : Continuous (dens s u v) :=
  (continuous_const.mul (continuous_finsetSum _ fun a _ => (continuous_rate a hu).mul (continuous_rate a hv))).add (continuous_const.mul (hu.continuous.mul hv.continuous))

theorem dens_flip (s : ℝ) {u v : Amb d → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : Amb d) : dens s (fun x => u (flip d x)) (fun x => v (flip d x)) x = dens s u v (flip d x) := by
  simp only [dens, rate_flip _ hu, rate_flip _ hv]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := sg_sq a.1
  have h2 := sg_sq a.2
  linear_combination (rate a u (flip d x) * rate a v (flip d x)) * (sg a.2 * sg a.2 * h1 + h2)

/-- A measure that lives on the unit sphere, that the reflection keeps, and that gives nothing to the equator. -/
structure Round (μ : Measure (Amb d)) : Prop where
  fin : IsFiniteMeasure μ
  unit : ∀ᵐ x ∂μ, ‖x‖ = 1
  flips : MeasurePreserving (flip d) μ μ
  equator : μ {x | x 0 = 0} = 0

theorem Round.integrable {μ : Measure (Amb d)} (h : Round μ) {f : Amb d → ℝ} (hf : Continuous f) : Integrable f μ := by
  have := h.fin
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Amb d) 1).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (h.unit.mono fun x hx => hC x (by rw [mem_closedBall_zero_iff, hx]))

/-- **The waves**: functions of class `C¹`. -/
def Wave (d : ℕ) (_μ : Measure (Amb d)) (_s : ℝ) : Type :=
  ({ carrier := {u | ContDiff ℝ 1 u}, zero_mem' := show ContDiff ℝ 1 fun _ : Amb d => (0 : ℝ) from contDiff_const,
      add_mem' := fun {f g} h k => show ContDiff ℝ 1 (f + g) from ContDiff.add (show ContDiff ℝ 1 f from h) (show ContDiff ℝ 1 g from k),
      smul_mem' := fun c f h => show ContDiff ℝ 1 (c • f) from ContDiff.const_smul c (show ContDiff ℝ 1 f from h) } : Submodule ℝ (Amb d → ℝ))

section energy
variable {μ : Measure (Amb d)} {s : ℝ}

instance : AddCommGroup (Wave d μ s) := by unfold Wave; infer_instance
instance : Module ℝ (Wave d μ s) := by unfold Wave; infer_instance

/-- A function of class `C¹` as a wave. -/
def Wave.mk (u : Amb d → ℝ) (h : ContDiff ℝ 1 u) : Wave d μ s := ⟨u, h⟩

/-- The function. -/
def Wave.fn (u : Wave d μ s) : Amb d → ℝ := u.1

theorem Wave.c1 (u : Wave d μ s) : ContDiff ℝ 1 u.fn := u.2
theorem Wave.fn_add (u v : Wave d μ s) : (u + v).fn = fun x => u.fn x + v.fn x := rfl
theorem Wave.fn_smul (c : ℝ) (u : Wave d μ s) : (c • u).fn = fun x => c * u.fn x := rfl
theorem Wave.fn_sub (u v : Wave d μ s) : (u - v).fn = fun x => u.fn x - v.fn x := rfl

/-- **The energy**, as a form. -/
def engy (u v : Wave d μ s) : ℝ := ∫ x, dens s u.fn v.fn x ∂μ

theorem rate_add (a : Fin (d + 1) × Fin (d + 1)) (u v : Wave d μ s) (x : Amb d) : rate a (u + v).fn x = rate a u.fn x + rate a v.fn x := by
  rw [rate, Wave.fn_add, fderiv_fun_add (u.c1.differentiable one_ne_zero _) (v.c1.differentiable one_ne_zero _)]; rfl

theorem rate_smul (a : Fin (d + 1) × Fin (d + 1)) (c : ℝ) (u : Wave d μ s) (x : Amb d) : rate a (c • u).fn x = c * rate a u.fn x := by
  rw [rate, Wave.fn_smul, fderiv_const_mul (u.c1.differentiable one_ne_zero _)]; rfl

/-- The energy is a form of a space of waves. -/
def waveCore (h : Round μ) (hs : 0 < s) : PreInnerProductSpace.Core ℝ (Wave d μ s) where
  inner := engy
  conj_inner_symm u v := by
    show engy v u = engy u v
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [dens, mul_comm])
  re_inner_nonneg u := by
    show 0 ≤ engy u u
    exact integral_nonneg fun x => add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => mul_self_nonneg _)) (mul_nonneg hs.le (mul_self_nonneg _))
  add_left u v w := by
    show engy (u + v) w = engy u w + engy v w
    rw [engy, engy, engy, ← integral_add (h.integrable (continuous_dens s u.c1 w.c1)) (h.integrable (continuous_dens s v.c1 w.c1))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [dens, rate_add]
    simp only [Wave.fn_add, add_mul, Finset.sum_add_distrib]; ring
  smul_left u v c := by
    show engy (c • u) v = c * engy u v
    rw [engy, engy, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [dens, rate_smul]
    simp only [Wave.fn_smul, mul_assoc, ← Finset.mul_sum]; ring

end energy

/-! ## 3. The space of waves and its reflection -/

section mirror
variable {μ : Measure (Amb d)} {s : ℝ} [hμ : Fact (Round μ)] [hs : Fact (0 < s)]

instance : SeminormedAddCommGroup (Wave d μ s) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ (waveCore hμ.out hs.out)
instance : InnerProductSpace ℝ (Wave d μ s) := InnerProductSpace.ofCore (waveCore hμ.out hs.out)

theorem inner_eq (u v : Wave d μ s) : ⟪u, v⟫_ℝ = engy u v := rfl

theorem norm_sq_eq (u : Wave d μ s) : ‖u‖ ^ 2 = engy u u := by rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- **The image of a wave** in the equator. -/
def image : Wave d μ s →ₗᵢ[ℝ] Wave d μ s where
  toFun u := Wave.mk (fun x => u.fn (flip d x)) (u.c1.comp (flip d).contDiff)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq, norm_sq_eq, engy, engy]
    have h1 := hμ.out.flips.integral_comp (flip d).toHomeomorph.measurableEmbedding (dens s u.fn u.fn)
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun x => dens_flip s u.c1 u.c1 x)

theorem image_fn (u : Wave d μ s) (x : Amb d) : (image u).fn x = u.fn (flip d x) := rfl

/-- The waves that are zero on the lower half. -/
def upper : Set (Wave d μ s) := {n | ∀ x : Amb d, x 0 ≤ 0 → n.fn x = 0}

/-- A function that is zero near a point has no rate there. -/
theorem dens_zero {u v : Amb d → ℝ} {x : Amb d} (h : u =ᶠ[𝓝 x] fun _ => 0) : dens s u v x = 0 ∧ dens s v u x = 0 := by
  have h1 : ∀ a, rate a u x = 0 := fun a => by rw [rate, h.fderiv_eq]; simp
  have h2 : u x = 0 := h.self_of_nhds
  constructor <;> simp [dens, h1, h2]

theorem open_low : IsOpen {x : Amb d | x 0 < 0} := isOpen_lt (by fun_prop) continuous_const
theorem open_up : IsOpen {x : Amb d | 0 < x 0} := isOpen_lt continuous_const (by fun_prop)

theorem upper_apart {n : Wave d μ s} (hn : n ∈ upper) : ⟪n, image n⟫_ℝ = 0 := by
  rw [inner_eq, engy]
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ᵐ x ∂μ, x 0 ≠ 0 := by rw [ae_iff]; simpa using hμ.out.equator
  filter_upwards [h0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · refine (dens_zero ?_).1
    filter_upwards [open_low.mem_nhds h] with y hy using hn y (le_of_lt hy)
  · refine (dens_zero ?_).2
    filter_upwards [open_up.mem_nhds h] with y hy
    exact hn _ (by rw [flip_zero]; have : 0 < y 0 := hy; linarith)

/-! ## 4. Cutting an odd function off at the equator -/

/-- The cut: `0` up to the height `δ`, `1` from the height `2δ` on. -/
def cutη (δ : ℝ) (x : Amb d) : ℝ := Real.smoothTransition (x 0 / δ - 1)

theorem c1_zero : ContDiff ℝ 1 fun x : Amb d => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).contDiff

theorem cut_c1 (δ : ℝ) : ContDiff ℝ 1 (cutη δ : Amb d → ℝ) := (Real.smoothTransition.contDiff (n := 1)).comp ((c1_zero.div_const δ).sub contDiff_const)

/-- What is left of an odd function after the cut on both sides. -/
def rest (δ t : ℝ) : ℝ := 1 - Real.smoothTransition (t / δ - 1) - Real.smoothTransition (-t / δ - 1)

theorem rest_abs (δ t : ℝ) : |rest δ t| ≤ 1 := by
  have a := Real.smoothTransition.nonneg (t / δ - 1); have b := Real.smoothTransition.le_one (t / δ - 1)
  have c := Real.smoothTransition.nonneg (-t / δ - 1); have e := Real.smoothTransition.le_one (-t / δ - 1)
  rw [rest]; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem rest_zero {δ t : ℝ} (hδ : 0 < δ) (h : 2 * δ < |t|) : rest δ t = 0 := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    have h1 : 1 ≤ t / δ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith
    have h2 : -t / δ - 1 ≤ 0 := by have : -t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
                                   linarith
    rw [rest, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]; ring
  · rw [abs_of_nonpos h0] at h
    have h1 : 1 ≤ -t / δ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith
    have h2 : t / δ - 1 ≤ 0 := by have : t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hδ.le
                                  linarith
    rw [rest, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]; ring

/-- The steepness of the cut. -/
theorem exists_steep : ∃ P : ℝ, 0 ≤ P ∧ ∀ δ : ℝ, 0 < δ → ∀ t, ∃ r, HasDerivAt (rest δ) r t ∧ |r| ≤ P / δ := by
  have cs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (cs.continuous_deriv le_rfl).continuousOn
  have all : ∀ t, |deriv Real.smoothTransition t| ≤ max C 0 := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hC t ht).trans (le_max_left _ _)
    · have : deriv Real.smoothTransition t = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by filter_upwards [gt_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
          rw [e.deriv_eq]; simp
        · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by filter_upwards [lt_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
          rw [e.deriv_eq]; simp
      rw [this, abs_zero]; exact le_max_right _ _
  refine ⟨2 * max C 0, by positivity, fun δ hδ t => ?_⟩
  have dd : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y => (cs.differentiable one_ne_zero y).hasDerivAt
  have h1 : HasDerivAt (fun t => Real.smoothTransition (t / δ - 1)) (deriv Real.smoothTransition (t / δ - 1) * (1 / δ)) t := (dd _).comp t (((hasDerivAt_id t).div_const δ).sub_const 1)
  have h2 : HasDerivAt (fun t => Real.smoothTransition (-t / δ - 1)) (deriv Real.smoothTransition (-t / δ - 1) * (-1 / δ)) t := (dd _).comp t (((hasDerivAt_neg t).div_const δ).sub_const 1)
  refine ⟨_, ((hasDerivAt_const t (1 : ℝ)).sub h1).sub h2, ?_⟩
  have a := all (t / δ - 1)
  have b := all (-t / δ - 1)
  have e : (0 - deriv Real.smoothTransition (t / δ - 1) * (1 / δ) - deriv Real.smoothTransition (-t / δ - 1) * (-1 / δ)) = (deriv Real.smoothTransition (-t / δ - 1) - deriv Real.smoothTransition (t / δ - 1)) / δ := by ring
  rw [e, abs_div, abs_of_pos hδ]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hδ.le
  linarith

/-- **Cutting an odd function off costs little.** -/
theorem cut_small (w : Wave d μ s) (hw : ∀ x, w.fn (flip d x) = -w.fn x) : ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∀ g : Wave d μ s, (∀ x, g.fn x = rest δ (x 0) * w.fn x) → ‖g‖ ^ 2 ≤ K * μ.real {x | |x 0| ≤ 2 * δ} := by
  have := hμ.out.fin
  obtain ⟨P, hP0, hP⟩ := exists_steep
  have cb := isCompact_closedBall (0 : Amb d) 1
  obtain ⟨C₀, hC₀⟩ := cb.exists_bound_of_continuousOn (w.c1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨C, hC, hC0⟩ : ∃ C, C₀ ≤ C ∧ 0 ≤ C := ⟨max C₀ 0, le_max_left _ _, le_max_right _ _⟩
  have tb : ∀ a (x : Amb d), ‖x‖ = 1 → ‖turn a x‖ ≤ 2 := fun a x hx => by
    have n1 : ∀ i, |x i| ≤ 1 := fun i => hx ▸ PiLp.norm_apply_le x i
    have n2 : ∀ i, ‖(axis i : Amb d)‖ = 1 := fun i => by rw [axis, EuclideanSpace.norm_single]; simp
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, n2, n2, mul_one, mul_one]
    have := n1 a.1; have := n1 a.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith
  -- an odd function is small at the equator
  have small : ∀ x : Amb d, ‖x‖ = 1 → |w.fn x| ≤ C * |x 0| := fun x hx => by
    obtain ⟨p, hp⟩ : ∃ p : Amb d, p = x - x 0 • axis 0 := ⟨_, rfl⟩
    have p0 : p 0 = 0 := by rw [hp]; simp [axis]
    have pn : ‖p‖ ≤ 1 := by
      have h1 : ‖p‖ ^ 2 ≤ 1 := by
        refine (?_ : ‖p‖ ^ 2 ≤ ‖x‖ ^ 2).trans (by rw [hx]; norm_num)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i = 0
        · subst hi; rw [p0]; simp; positivity
        · rw [hp]; simp [axis, hi]
      nlinarith [norm_nonneg p]
    have w0 : w.fn p = 0 := by
      have h1 := hw p
      have h2 : flip d p = p := by
        ext i
        rw [flip_apply, sg]
        by_cases h : i = 0
        · rw [if_pos h, h, p0, mul_zero]
        · rw [if_neg h, one_mul]
      rw [h2] at h1; linarith
    have h3 := (convex_closedBall (0 : Amb d) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := w.fn) (C := C) (fun y _ => w.c1.differentiable one_ne_zero y) (fun y hy => (hC₀ y hy).trans hC)
      (mem_closedBall_zero_iff.2 pn) (mem_closedBall_zero_iff.2 hx.le)
    rw [w0, sub_zero, Real.norm_eq_abs] at h3
    have h4 : ‖x - p‖ = |x 0| := by rw [hp, sub_sub_cancel, norm_smul, axis, EuclideanSpace.norm_single]; simp
    rwa [h4] at h3
  have wb : ∀ x : Amb d, ‖x‖ = 1 → |w.fn x| ≤ C := fun x hx => (small x hx).trans (mul_le_of_le_one_right hC0 (hx ▸ PiLp.norm_apply_le x 0))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * C + 4 * C * P := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hs0 := hs.out
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / 2 * ∑ _a : Fin (d + 1) × Fin (d + 1), M * M + s * (C * C) := ⟨_, rfl⟩
  refine ⟨K, fun δ hδ g hg => ?_⟩
  have hgf : g.fn = fun x => rest δ (x 0) * w.fn x := funext hg
  have ms : MeasurableSet {x : Amb d | |x 0| ≤ 2 * δ} := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have bd : ∀ᵐ x ∂μ, dens s g.fn g.fn x ≤ {x : Amb d | |x 0| ≤ 2 * δ}.indicator (fun _ => K) x := by
    filter_upwards [hμ.out.unit] with x hx
    by_cases h : |x 0| ≤ 2 * δ
    · rw [indicator_of_mem (show x ∈ {x : Amb d | |x 0| ≤ 2 * δ} from h)]
      have r1 : ∀ a, |rate a g.fn x| ≤ M := fun a => by
        obtain ⟨r, hr, hrP⟩ := hP δ hδ (x 0)
        have hz : HasFDerivAt (fun x : Amb d => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))) x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).hasFDerivAt
        have h1 := (hr.comp_hasFDerivAt x hz).mul (w.c1.differentiable one_ne_zero x).hasFDerivAt
        have h2 : rate a g.fn x = rest δ (x 0) * rate a w.fn x + w.fn x * (r * turn a x 0) := by
          rw [rate, hgf, show (fun x : Amb d => rest δ (x 0) * w.fn x) = (rest δ ∘ fun x : Amb d => x 0) * w.fn from rfl, h1.fderiv]; rfl
        have h3 : |rate a w.fn x| ≤ 2 * C := by
          have := (fderiv ℝ w.fn x).le_opNorm (turn a x)
          have h4 := (hC₀ x (mem_closedBall_zero_iff.2 hx.le)).trans hC
          calc |rate a w.fn x| ≤ ‖fderiv ℝ w.fn x‖ * ‖turn a x‖ := this
            _ ≤ C * 2 := mul_le_mul h4 (tb a x hx) (norm_nonneg _) hC0
            _ = _ := mul_comm _ _
        have h5 : |w.fn x * (r * turn a x 0)| ≤ 4 * C * P := by
          have h6 : |turn a x 0| ≤ 2 := (PiLp.norm_apply_le (turn a x) 0).trans (tb a x hx)
          rw [abs_mul, abs_mul]
          calc |w.fn x| * (|r| * |turn a x 0|) ≤ C * (2 * δ) * (P / δ * 2) :=
                mul_le_mul ((small x hx).trans (mul_le_mul_of_nonneg_left h hC0)) (mul_le_mul hrP h6 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
            _ = _ := by field_simp; ring
        rw [h2, hM]
        refine (abs_add_le _ _).trans (add_le_add ?_ h5)
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (rest_abs _ _)).trans h3
      have r2 : |g.fn x| ≤ C := by rw [hg, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (rest_abs _ _)).trans (wb x hx)
      have sq : ∀ {y A : ℝ}, |y| ≤ A → y * y ≤ A * A := fun {y A} h => by rw [← abs_mul_abs_self]; exact mul_self_le_mul_self (abs_nonneg _) h
      rw [dens, hK]
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => sq (r1 a)) (by norm_num)) (mul_le_mul_of_nonneg_left (sq r2) hs0.le)
    · rw [indicator_of_notMem (show x ∉ {x : Amb d | |x 0| ≤ 2 * δ} from h)]
      refine le_of_eq (dens_zero ?_).1
      have ho : IsOpen {x : Amb d | 2 * δ < |x 0|} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds (not_le.1 h)] with y hy
      rw [hg, rest_zero hδ hy, zero_mul]
  rw [norm_sq_eq, engy]
  refine (integral_mono_ae (hμ.out.integrable (continuous_dens s g.c1 g.c1)) ((integrable_const K).indicator ms) bd).trans (le_of_eq ?_)
  rw [integral_indicator_const _ ms, smul_eq_mul, mul_comm]

/-- The belt round the equator gets thin. -/
theorem belt_small {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ μ.real {x : Amb d | |x 0| ≤ 2 * δ} < ε := by
  have := hμ.out.fin
  have hm : ∀ k : ℕ, MeasurableSet {x : Amb d | |x 0| ≤ 2 * (1 / ((k : ℝ) + 1))} := fun k => (isClosed_le (by fun_prop) continuous_const).measurableSet
  have ha : Antitone fun k : ℕ => {x : Amb d | |x 0| ≤ 2 * (1 / ((k : ℝ) + 1))} := by
    intro k l hkl x hx
    have h0 : (k : ℝ) ≤ l := by exact_mod_cast hkl
    have h1 : (1 : ℝ) / (l + 1) ≤ 1 / (k + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have hx : |x 0| ≤ 2 * (1 / ((l : ℝ) + 1)) := hx
    show |x 0| ≤ 2 * (1 / ((k : ℝ) + 1))
    linarith
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hm k).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  have e : ⋂ k : ℕ, {x : Amb d | |x 0| ≤ 2 * (1 / ((k : ℝ) + 1))} = {x | x 0 = 0} := by
    ext x
    simp only [mem_iInter, mem_setOf_eq]
    refine ⟨fun h => ?_, fun h k => by rw [h, abs_zero]; positivity⟩
    have h2 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' h2 h) (abs_nonneg _))
  rw [e, hμ.out.equator] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds (show (0 : ENNReal).toReal < ε by simpa using hε))).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

/-- **The equator is a mirror** for the energy of the free field. -/
theorem sphere_mirror : Mirror (image : Wave d μ s →ₗᵢ[ℝ] Wave d μ s) upper where
  twice v := Subtype.ext (funext fun x => by show v.fn (flip d (flip d x)) = v.fn x; rw [flip_flip])
  apart n hn := upper_apart hn
  odd v ε hε := by
    obtain ⟨w, hw⟩ : ∃ w, w = v - image v := ⟨_, rfl⟩
    have ho : ∀ x, w.fn (flip d x) = -w.fn x := fun x => by rw [hw, Wave.fn_sub]; simp only [image_fn, flip_flip]; ring
    obtain ⟨K, hK⟩ := cut_small w ho
    obtain ⟨δ, hδ, hb⟩ := belt_small (μ := μ) (show 0 < ε ^ 2 / (|K| + 1) by positivity)
    refine ⟨Wave.mk (fun x => cutη δ x * w.fn x) ((cut_c1 δ).mul w.c1), fun x hx => ?_, ?_⟩
    · show cutη δ x * w.fn x = 0
      have : x 0 / δ - 1 ≤ 0 := by have : x 0 / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hδ.le
                                   linarith
      rw [cutη, Real.smoothTransition.zero_of_nonpos this, zero_mul]
    · rw [← hw]
      obtain ⟨g, hg⟩ : ∃ g, g = w - (Wave.mk (fun x => cutη δ x * w.fn x) ((cut_c1 δ).mul w.c1) - image (Wave.mk (fun x => cutη δ x * w.fn x) ((cut_c1 δ).mul w.c1))) := ⟨_, rfl⟩
      have h1 := hK δ hδ g fun x => by
        rw [hg]
        show w.fn x - (cutη δ x * w.fn x - cutη δ (flip d x) * w.fn (flip d x)) = _
        rw [ho, rest, cutη, cutη, flip_zero]; ring
      rw [← hg]
      have h2 : ‖g‖ ^ 2 < ε ^ 2 := by
        have h3 : K * μ.real {x : Amb d | |x 0| ≤ 2 * δ} ≤ (|K| + 1) * μ.real {x : Amb d | |x 0| ≤ 2 * δ} := mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) measureReal_nonneg
        rw [lt_div_iff₀ (by positivity)] at hb
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

/-- **A test**: a bounded function on the sphere, as a functional of the waves. -/
def test (ρ : Amb d → ℝ) (hm : Measurable ρ) {B : ℝ} (hB : ∀ x, |ρ x| ≤ B) : Wave d μ s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ x, ρ x * u.fn x ∂μ
      map_add' := fun u v => by
        have i := fun u : Wave d μ s => (hμ.out.integrable u.c1.continuous).bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
        rw [← integral_add (i u) (i v)]
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [Wave.fn_add]; ring)
      map_smul' := fun c u => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [Wave.fn_smul]; ring) }
    (B * √(μ.real univ / s)) fun u => by
      have := hμ.out.fin
      have hs0 := hs.out
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
      have iu : Integrable (fun x => |u.fn x|) μ := hμ.out.integrable u.c1.continuous.abs
      have iu2 : Integrable (fun x => u.fn x ^ 2) μ := hμ.out.integrable (u.c1.continuous.pow 2)
      have h1 : ‖∫ x, ρ x * u.fn x ∂μ‖ ≤ B * ∫ x, |u.fn x| ∂μ := by
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le (iu.const_mul B) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
      have h2 : s * ∫ x, u.fn x ^ 2 ∂μ ≤ ‖u‖ ^ 2 := by
        rw [norm_sq_eq, engy, ← integral_const_mul]
        refine integral_mono (iu2.const_mul s) (hμ.out.integrable (continuous_dens s u.c1 u.c1)) fun x => ?_
        have : 0 ≤ ∑ a, rate a u.fn x * rate a u.fn x := Finset.sum_nonneg fun a _ => mul_self_nonneg _
        show s * u.fn x ^ 2 ≤ 1 / 2 * _ + s * (u.fn x * u.fn x)
        rw [sq]; linarith
      have h3 : (∫ x, |u.fn x| ∂μ) ^ 2 ≤ μ.real univ * ∫ x, u.fn x ^ 2 ∂μ := by
        obtain ⟨m, hm'⟩ : ∃ m, m = ∫ x, |u.fn x| ∂μ := ⟨_, rfl⟩
        obtain ⟨A, hA⟩ : ∃ A, A = μ.real univ := ⟨_, rfl⟩
        have hA0 : 0 ≤ A := hA ▸ measureReal_nonneg
        have q : 0 ≤ ∫ x, (A * |u.fn x| - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
        have e : ∫ x, (A * |u.fn x| - m) ^ 2 ∂μ = A * (A * (∫ x, u.fn x ^ 2 ∂μ) - m ^ 2) := by
          have e1 : ∀ x, (A * |u.fn x| - m) ^ 2 = A ^ 2 * u.fn x ^ 2 - 2 * A * m * |u.fn x| + m ^ 2 := fun x => by rw [← sq_abs (u.fn x)]; ring
          simp only [e1]
          have i1 : Integrable (fun x => A ^ 2 * u.fn x ^ 2 - 2 * A * m * |u.fn x|) μ := (iu2.const_mul _).sub (iu.const_mul _)
          rw [integral_add i1 (integrable_const _), integral_sub (iu2.const_mul _) (iu.const_mul _), integral_const_mul, integral_const_mul, ← hm', integral_const, ← hA, smul_eq_mul]; ring
        rw [← hm', ← hA]
        rcases hA0.eq_or_lt with h0 | h0
        · have : μ = 0 := by
            rw [hA] at h0
            exact Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm)
          rw [hm', this]; simp
        · rw [e] at q
          have := nonneg_of_mul_nonneg_right q h0
          linarith
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB0
      have hr : 0 ≤ ∫ x, |u.fn x| ∂μ := integral_nonneg fun x => abs_nonneg _
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine h3.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
      have := mul_le_mul_of_nonneg_left h2 (measureReal_nonneg (μ := μ) (s := univ))
      linarith

/-- **Reflection positivity of the free field on a round space**: for a test that is zero on the lower half, the correlation of its image with it is not negative. -/
theorem round_positive {ρ : Amb d → ℝ} (hm : Measurable ρ) {B : ℝ} (hB : ∀ x, |ρ x| ≤ B) (h0 : ∀ x, x 0 ≤ 0 → ρ x = 0) :
    0 ≤ cov ((test (μ := μ) (s := s) ρ hm hB).comp image.toContinuousLinearMap) (test ρ hm hB) := by
  refine mirror_positive sphere_mirror fun n hn => ?_
  show ∫ x, ρ x * n.fn (flip d x) ∂μ = 0
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  rcases le_total (x 0) 0 with h | h
  · show ρ x * _ = 0; rw [h0 x h, zero_mul]
  · show _ * n.fn (flip d x) = 0; rw [hn _ (by rw [flip_zero]; linarith), mul_zero]

end mirror

/-! ## 5. The sphere -/

/-- **The area of the sphere**, as a measure on the space around it. -/
def sph (d : ℕ) : Measure (Amb d) := ((volume : Measure (Amb d)).toSphere).map Subtype.val

theorem sph_apply {A : Set (Amb d)} (hA : MeasurableSet A) : sph d A = (Module.finrank ℝ (Amb d) : ENNReal) * volume (Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere 0 1)) := by
  rw [sph, Measure.map_apply measurable_subtype_coe hA, Measure.toSphere_apply' _ (measurable_subtype_coe hA), Subtype.image_preimage_coe, inter_comm]

theorem sph_round : Round (sph d) where
  fin := by unfold sph; infer_instance
  unit := by
    rw [sph, ae_map_iff measurable_subtype_coe.aemeasurable (isClosed_eq continuous_norm continuous_const).measurableSet]
    exact ae_of_all _ fun x => by simpa using x.2
  flips := by
    refine ⟨(flip d).continuous.measurable, Measure.ext fun A hA => ?_⟩
    have hA' := (flip d).continuous.measurable hA
    rw [Measure.map_apply (flip d).continuous.measurable hA, sph_apply hA', sph_apply hA]
    congr 1
    have e : Ioo (0 : ℝ) 1 • (flip d ⁻¹' A ∩ Metric.sphere 0 1) = flip d ⁻¹' (Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere 0 1)) := by
      ext x
      simp only [Set.mem_smul, mem_preimage, mem_inter_iff, mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨r, hr, y, ⟨hy, hy1⟩, rfl⟩
        exact ⟨r, hr, flip d y, ⟨hy, by rw [LinearIsometryEquiv.norm_map, hy1]⟩, by rw [map_smul]⟩
      · rintro ⟨r, hr, y, ⟨hy, hy1⟩, h⟩
        refine ⟨r, hr, flip d y, ⟨by rwa [flip_flip], by rw [LinearIsometryEquiv.norm_map, hy1]⟩, ?_⟩
        rw [← map_smul, h, flip_flip]
    rw [e]
    exact (flip d).measurePreserving.measure_preimage_equiv (f := (flip d).toHomeomorph.toMeasurableEquiv) _
  equator := by
    have hm : MeasurableSet {x : Amb d | x 0 = 0} := (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [sph_apply hm]
    have h1 : volume ((LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1)) : Amb d →L[ℝ] ℝ).toLinearMap : Submodule ℝ (Amb d)) : Set (Amb d)) = 0 := by
      refine Measure.addHaar_submodule _ _ fun h => ?_
      have : (axis 0 : Amb d) ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1)) : Amb d →L[ℝ] ℝ).toLinearMap := h ▸ Submodule.mem_top
      have h2 : (axis 0 : Amb d) 0 = 0 := this
      simp [axis] at h2
    rw [measure_mono_null ?_ h1, mul_zero]
    rintro _ ⟨r, -, y, ⟨hy, -⟩, rfl⟩
    have hy : y 0 = 0 := hy
    show (r • y) 0 = 0
    simp [hy]

instance : Fact (Round (sph d)) := ⟨sph_round⟩

/-- **The free field on the sphere is reflection positive**, in every dimension `d` and for every mass `√s`. -/
theorem sphere_positive (d : ℕ) (s : ℝ) [Fact (0 < s)] {ρ : Amb d → ℝ} (hm : Measurable ρ) {B : ℝ} (hB : ∀ x, |ρ x| ≤ B) (h0 : ∀ x, x 0 ≤ 0 → ρ x = 0) :
    0 ≤ cov ((test (μ := sph d) (s := s) ρ hm hB).comp image.toContinuousLinearMap) (test ρ hm hB) := round_positive hm hB h0

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.sphere_mirror
#print axioms RH.CascadeBoxes.sphere_positive
