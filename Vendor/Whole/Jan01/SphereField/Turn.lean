import Vendor.Whole.Dec31.CascadeBoxes.OnePole

/-!
# The turns of the sphere keep the free field

* `move g`: a turn or a reflection `g` of the space moves the waves on the sphere, and keeps their energy (`sum_rate`: the energy is `∫ |∇u|²`, which has no axes in it).
* `cov_move`: so it keeps the correlation of any two tests.
* `rot_add`, `rot_full`, `flip_rot`: the turns in the plane of the observer make a circle, and the mirror reverses them.
* **`cov_continuous`**: the correlation of a test with itself turned by `t` is continuous in `t`.

Used by name: `rot`, `sph_iso`, `cov_pot`, `approx` (`OnePole.lean`), `dens`, `Wave` (`SphereField.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SphereField

open Set Filter MeasureTheory RH.CascadeBoxes

open scoped Topology InnerProductSpace ContDiff

variable {d : ℕ}

instance sphFact : Fact (Round (sph d)) := ⟨sph_round⟩

theorem apply_sum (D : Amb d →L[ℝ] ℝ) (v : Amb d) : D v = ∑ i, v i * D (axis i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; simp [axis]

/-- **The turns measure the gradient**: no axis is left in the sum. -/
theorem sum_rate (p q x : Amb d) : ∑ a, ⟪p, turn a x⟫_ℝ * ⟪q, turn a x⟫_ℝ = 2 * (‖x‖ ^ 2 * ⟪p, q⟫_ℝ - ⟪p, x⟫_ℝ * ⟪q, x⟫_ℝ) := by
  have e : ∀ (p : Amb d) (a : Fin (d + 1) × Fin (d + 1)), ⟪p, turn a x⟫_ℝ = x a.1 * p a.2 - x a.2 * p a.1 := fun p a => by
    rw [turn, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; simp [axis, EuclideanSpace.inner_single_right]
  have n : ‖x‖ ^ 2 = ∑ i, x i * x i := by rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => sq _
  have i : ∀ p q : Amb d, ⟪p, q⟫_ℝ = ∑ i, p i * q i := fun p q => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [e]
  rw [Fintype.sum_prod_type, n, i, i, i, mul_sub, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h : ∀ f : Fin (d + 1) → Fin (d + 1) → ℝ, ∑ i, ∑ j, f i j = ∑ i, ∑ j, (f i j + f j i) / 2 := fun f => by
    have h1 : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
    simp only [← Finset.sum_div, Finset.sum_add_distrib, h1]; ring
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [h fun i j => 2 * (x i * x i * (p j * q j)) - 2 * (p i * x i * (q j * x j))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem dens_move (s : ℝ) (g : Amb d ≃ₗᵢ[ℝ] Amb d) {u v : Amb d → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : Amb d) :
    dens s (fun x => u (g x)) (fun x => v (g x)) x = dens s u v (g x) := by
  have key : ∀ {u : Amb d → ℝ}, ContDiff ℝ 1 u → ∃ p : Amb d, (∀ a, rate a (fun x => u (g x)) x = ⟪p, turn a x⟫_ℝ) ∧ ∀ a, rate a u (g x) = ⟪g p, turn a (g x)⟫_ℝ := fun {u} hu => by
    obtain ⟨q, hq⟩ : ∃ q, q = (InnerProductSpace.toDual ℝ (Amb d)).symm (fderiv ℝ u (g x)) := ⟨_, rfl⟩
    have hq' : ∀ v, fderiv ℝ u (g x) v = ⟪q, v⟫_ℝ := fun v => by rw [hq, InnerProductSpace.toDual_symm_apply]
    refine ⟨g.symm q, fun a => ?_, fun a => by rw [g.apply_symm_apply]; exact hq' _⟩
    have h := ((hu.differentiable one_ne_zero) (g x)).hasFDerivAt.comp x g.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have e : fderiv ℝ (fun x => u (g x)) x (turn a x) = fderiv ℝ u (g x) (g (turn a x)) := congrArg (fun L : Amb d →L[ℝ] ℝ => L (turn a x)) h.fderiv
    rw [rate, e, hq', ← g.inner_map_map (g.symm q), g.apply_symm_apply]
  obtain ⟨p, p1, p2⟩ := key hu
  obtain ⟨q, q1, q2⟩ := key hv
  simp only [dens, p1, p2, q1, q2, sum_rate, g.inner_map_map, g.norm_map]

section move
variable {s : ℝ} [hs : Fact (0 < s)]

/-- **A wave moved.** -/
def move (g : Amb d ≃ₗᵢ[ℝ] Amb d) : Wave d (sph d) s →ₗᵢ[ℝ] Wave d (sph d) s where
  toFun u := Wave.mk (fun x => u.fn (g x)) (u.c1.comp g.contDiff)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq, norm_sq_eq, engy, engy]
    rw [← (sph_iso g).integral_comp g.toHomeomorph.measurableEmbedding (dens s u.fn u.fn)]
    exact integral_congr_ae (ae_of_all _ fun x => dens_move s g u.c1 u.c1 x)

theorem move_fn (g : Amb d ≃ₗᵢ[ℝ] Amb d) (u : Wave d (sph d) s) (x : Amb d) : (move g u).fn x = u.fn (g x) := rfl

theorem wave_ext {u v : Wave d (sph d) s} (h : ∀ x, u.fn x = v.fn x) : u = v := Subtype.ext (funext h)

theorem image_eq : (image : Wave d (sph d) s →ₗᵢ[ℝ] Wave d (sph d) s) = move (flip d) := rfl

/-- A test moved. -/
def pull (g : Amb d ≃ₗᵢ[ℝ] Amb d) (f : Wave d (sph d) s →L[ℝ] ℝ) : Wave d (sph d) s →L[ℝ] ℝ := f.comp (move g).toContinuousLinearMap

theorem pull_apply (g : Amb d ≃ₗᵢ[ℝ] Amb d) (f : Wave d (sph d) s →L[ℝ] ℝ) (u : Wave d (sph d) s) : pull g f u = f (move g u) := rfl

theorem pull_norm (g : Amb d ≃ₗᵢ[ℝ] Amb d) (f : Wave d (sph d) s →L[ℝ] ℝ) : ‖pull g f‖ = ‖f‖ := by
  have h : ∀ (g : Amb d ≃ₗᵢ[ℝ] Amb d) (f : Wave d (sph d) s →L[ℝ] ℝ), ‖pull g f‖ ≤ ‖f‖ := fun g f =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u => by rw [pull_apply, ← (move g).norm_map u]; exact f.le_opNorm _
  refine le_antisymm (h g f) ?_
  have e : f = pull g.symm (pull g f) := by
    ext u; rw [pull_apply, pull_apply]; congr 1; exact wave_ext fun x => by rw [move_fn, move_fn, g.symm_apply_apply]
  conv_lhs => rw [e]
  exact h _ _

/-- **The correlation does not see a turn.** -/
theorem cov_move (g : Amb d ≃ₗᵢ[ℝ] Amb d) (f h : Wave d (sph d) s →L[ℝ] ℝ) : cov (pull g f) (pull g h) = cov f h := by
  have e1 : pull g f + pull g h = pull g (f + h) := rfl
  have e2 : pull g f - pull g h = pull g (f - h) := rfl
  rw [cov, cov, e1, e2, pull_norm, pull_norm]

end move

/-! ## The circle of turns -/

section circle
variable (hd : 1 ≤ d)

theorem rot_ext {x y : Amb d} (h0 : x 0 = y 0) (h1 : x (ione hd) = y (ione hd)) (h : ∀ i, i ≠ 0 → i ≠ ione hd → x i = y i) : x = y := by
  ext i
  by_cases e0 : i = 0
  · rw [e0, h0]
  by_cases e1 : i = ione hd
  · rw [e1, h1]
  exact h i e0 e1

theorem rot_add (t r : ℝ) (x : Amb d) : rot hd (t + r) x = rot hd t (rot hd r x) := by
  refine rot_ext hd ?_ ?_ fun i h0 h1 => ?_
  · simp only [rot_apply, rot_zero, rot_one, Real.cos_add, Real.sin_add]; ring
  · simp only [rot_apply, rot_zero, rot_one, Real.cos_add, Real.sin_add]; ring
  · simp only [rot_apply, rot_other hd _ _ h0 h1]

theorem rot_full (t : ℝ) (x : Amb d) : rot hd (t + 2 * Real.pi) x = rot hd t x := by
  refine rot_ext hd ?_ ?_ fun i h0 h1 => ?_
  · simp only [rot_apply, rot_zero, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [rot_apply, rot_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [rot_apply, rot_other hd _ _ h0 h1]

theorem rot_nil (x : Amb d) : rot hd 0 x = x := by
  refine rot_ext hd ?_ ?_ fun i h0 h1 => ?_
  · simp [rot_apply, rot_zero]
  · simp [rot_apply, rot_one]
  · simp only [rot_apply, rot_other hd _ _ h0 h1]

/-- **The mirror reverses the turns.** -/
theorem flip_rot (t : ℝ) (x : Amb d) : flip d (rot hd t x) = rot hd (-t) (flip d x) := by
  have f1 : ∀ y : Amb d, ∀ i, i ≠ 0 → flip d y i = y i := fun y i h => by rw [flip_apply, sg, if_neg h, one_mul]
  refine rot_ext hd ?_ ?_ fun i h0 h1 => ?_
  · simp only [flip_zero, rot_apply, rot_zero, f1 _ _ (ione_ne hd), Real.cos_neg, Real.sin_neg]; ring
  · simp only [f1 _ _ (ione_ne hd), flip_zero, rot_apply, rot_one, Real.cos_neg, Real.sin_neg]; ring
  · simp only [f1 _ _ h0, rot_apply, rot_other hd _ _ h0 h1]

variable {s : ℝ} [hs : Fact (0 < s)]

theorem pull_rot (t r : ℝ) (f : Wave d (sph d) s →L[ℝ] ℝ) : pull (rot hd t) (pull (rot hd r) f) = pull (rot hd (r + t)) f := by
  ext u; rw [pull_apply, pull_apply, pull_apply]; congr 1
  exact wave_ext fun x => by rw [move_fn, move_fn, move_fn, ← rot_add, show t + r = r + t from add_comm t r]

theorem cov_le (f h : Wave d (sph d) s →L[ℝ] ℝ) : |cov f h| ≤ ‖h‖ * (‖f‖ + ‖h‖) := by
  have h1 := abs_norm_sub_norm_le (f + h) (f - h)
  have h2 : ‖f + h - (f - h)‖ ≤ 2 * ‖h‖ := by rw [show f + h - (f - h) = h + h by abel]; linarith [norm_add_le h h]
  have h3 := norm_add_le f h
  have h4 := norm_sub_le f h
  rw [cov, show (‖f + h‖ ^ 2 - ‖f - h‖ ^ 2) / 4 = (‖f + h‖ - ‖f - h‖) * (‖f + h‖ + ‖f - h‖) / 4 by ring, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ ‖f + h‖ + ‖f - h‖ by positivity), abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have := mul_le_mul (h1.trans h2) (show ‖f + h‖ + ‖f - h‖ ≤ 2 * (‖f‖ + ‖h‖) by linarith) (by positivity) (by positivity)
  linarith

/-- The correlation of a wave with itself turned is continuous. -/
theorem wave_turn_continuous (u : Wave d (sph d) s) : Continuous fun t => ⟪u, move (rot hd t) u⟫_ℝ := by
  have hμ : Round (sph d) := sph_round
  have := hμ.fin
  have jr : Continuous fun p : ℝ × Amb d => rot hd p.1 p.2 := by
    have : (fun p : ℝ × Amb d => rot hd p.1 p.2) = fun p => p.2 + (Real.cos p.1 - 1) • (p.2 0 • axis 0 + p.2 (ione hd) • axis (ione hd)) + Real.sin p.1 • (p.2 0 • axis (ione hd) - p.2 (ione hd) • axis 0) := rfl
    rw [this]; fun_prop
  have jd : Continuous (Function.uncurry fun (t : ℝ) (x : Amb d) => dens s u.fn (move (rot hd t) u).fn x) := by
    have e : (Function.uncurry fun (t : ℝ) (x : Amb d) => dens s u.fn (move (rot hd t) u).fn x) = fun p : ℝ × Amb d => 1 / 2 * ∑ a, rate a u.fn p.2 * fderiv ℝ u.fn (rot hd p.1 p.2) (rot hd p.1 (turn a p.2)) + s * (u.fn p.2 * u.fn (rot hd p.1 p.2)) := by
      funext p
      show 1 / 2 * ∑ a, rate a u.fn p.2 * rate a (fun x => u.fn (rot hd p.1 x)) p.2 + _ = _
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have h := ((u.c1.differentiable one_ne_zero) (rot hd p.1 p.2)).hasFDerivAt.comp p.2 (rot hd p.1).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      exact congrArg (fun L : Amb d →L[ℝ] ℝ => L (turn a p.2)) h.fderiv
    rw [e]
    refine (continuous_const.mul (continuous_finsetSum _ fun a _ => ((continuous_rate a u.c1).comp continuous_snd).mul ?_)).add (continuous_const.mul ((u.c1.continuous.comp continuous_snd).mul (u.c1.continuous.comp jr)))
    exact ((u.c1.continuous_fderiv one_ne_zero).comp jr).clm_apply (jr.comp (continuous_fst.prodMk ((continuous_turn a).comp continuous_snd)))
  have e : (sph d).restrict (Metric.sphere 0 1) = sph d := Measure.restrict_eq_self_of_ae_mem (hμ.unit.mono fun x hx => mem_sphere_zero_iff_norm.2 hx)
  have h := continuous_parametric_integral_of_continuous (μ := sph d) jd (isCompact_sphere (0 : Amb d) 1)
  rw [e] at h
  exact h

/-- **The correlation of a test with itself turned is continuous in the angle.** -/
theorem cov_continuous (f : Wave d (sph d) s →L[ℝ] ℝ) : Continuous fun t => cov f (pull (rot hd t) f) := by
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ δ * (4 * ‖f‖ + 4) ≤ ε := ⟨min 1 (ε / (4 * ‖f‖ + 4)), by positivity, min_le_left _ _, by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _⟩
  obtain ⟨u, hu⟩ := approx f hδ
  refine ⟨fun t => cov (pot u) (pull (rot hd t) (pot u)), ?_, fun t => hU ?_⟩
  · have e : (fun t => cov (pot u) (pull (rot hd t) (pot u))) = fun t => ⟪u, move (rot hd t) u⟫_ℝ := funext fun t => by rw [cov_comm, cov_pot]; rfl
    rw [e]; exact wave_turn_continuous hd u
  · obtain ⟨p, hp⟩ : ∃ p : Wave d (sph d) s →L[ℝ] ℝ, p = pot u := ⟨_, rfl⟩
    rw [← hp] at hu ⊢
    have e : cov f (pull (rot hd t) f) - cov p (pull (rot hd t) p) = cov (f - p) (pull (rot hd t) f) + cov p (pull (rot hd t) (f - p)) := by
      have h1 : f = (f - p) + p := by abel
      have h2 : pull (rot hd t) f = pull (rot hd t) (f - p) + pull (rot hd t) p := by conv_lhs => rw [h1]
                                                                                      rfl
      have h3 : cov f (pull (rot hd t) f) = cov (f - p) (pull (rot hd t) f) + cov p (pull (rot hd t) f) := by
        conv_lhs => rw [show cov f (pull (rot hd t) f) = cov ((f - p) + p) (pull (rot hd t) f) by rw [← h1]]
        exact cov_add _ _ _
      have h4 : cov p (pull (rot hd t) f) = cov p (pull (rot hd t) (f - p)) + cov p (pull (rot hd t) p) := by
        rw [h2, cov_comm, cov_add, cov_comm _ p, cov_comm _ p]
      rw [h3, h4]; ring
    have b1 := cov_le (pull (rot hd t) f) (f - p)
    rw [cov_comm, pull_norm] at b1
    have b2 := cov_le p (pull (rot hd t) (f - p))
    rw [pull_norm] at b2
    have b3 : ‖p‖ ≤ ‖f‖ + ‖f - p‖ := by have := norm_sub_le f (f - p); rwa [sub_sub_cancel] at this
    have n0 := norm_nonneg (f - p)
    have f0 := norm_nonneg f
    rw [Real.dist_eq, e]
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add b1 b2) ?_)
    nlinarith

end circle

end RH.SphereField
