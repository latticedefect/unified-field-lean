import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Metric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# From the hole's coordinates to Cartesian ones

`mpMap f h` sends `(t, r, y, φ)` to `(t + f(r), r α, x_j, y_j)` with `x_j + i y_j = (r − i a_j) m_j e^{i(φ_j + h_j(r))}`. With
`f′ = μ r/(Π − μ r)` and `h_j′ = −a_j (1 + f′)/(r² + a_j²)` its derivative is invertible (`mpMap_inj`) and it pulls the
Kerr–Schild quadratic form back to the Myers–Perry one (`form_identity`).

On the proof path: with the covariance of the Ricci tensor this carries the vacuum equations from Cartesian coordinates to the
hole's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Matrix Topology
open Matrix RH.QueensKerr Real

variable {n : ℕ}

/-- A `C²` function on an open interval has a `C³` primitive there. -/
theorem exists_primitive {g : ℝ → ℝ} {r₀ δ : ℝ} (hg : ∀ s ∈ Metric.ball r₀ δ, ContDiffAt ℝ 2 g s) :
    ∃ F : ℝ → ℝ, ∀ s ∈ Metric.ball r₀ δ, HasDerivAt F (g s) s ∧ ContDiffAt ℝ 3 F s := by
  have hc : ContinuousOn g (Metric.ball r₀ δ) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  refine ⟨fun s => ∫ t in r₀..s, g t, ?_⟩
  have hd : ∀ s ∈ Metric.ball r₀ δ, HasDerivAt (fun s => ∫ t in r₀..s, g t) (g s) s := by
    intro s hs
    have h0 : r₀ ∈ Metric.ball r₀ δ := Metric.mem_ball_self (Metric.pos_of_mem_ball hs)
    have hsub : Set.uIcc r₀ s ⊆ Metric.ball r₀ δ := by
      rw [← segment_eq_uIcc]; exact (convex_ball r₀ δ).segment_subset h0 hs
    exact intervalIntegral.integral_hasDerivAt_right ((hc.mono hsub).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter Metric.isOpen_ball s hs) (hg s hs).continuousAt
  have hC : ContDiffOn ℝ (2 + 1) (fun s => ∫ t in r₀..s, g t) (Metric.ball r₀ δ) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ContDiffOn.congr (fun s hs => (hg s hs).contDiffWithinAt) fun s hs => (hd s hs).deriv
  intro s hs
  refine ⟨hd s hs, ?_⟩
  have := hC.contDiffAt (Metric.isOpen_ball.mem_nhds hs)
  norm_num at this
  exact this

/-- The map to Cartesian coordinates. -/
def mpMap (a : Fin n → ℝ) (c : SphereChart n) (f : ℝ → ℝ) (h : Fin n → ℝ → ℝ) (p : Coord (2 + (n + n))) :
    Coord (2 + (n + n)) :=
  vec (p (iT n) + f (p (iR n))) (p (iR n) * c.α (lat p))
    (fun j => c.m j (lat p) * (p (iR n) * cos (p (iF j) + h j (p (iR n))) + a j * sin (p (iF j) + h j (p (iR n)))))
    (fun j => c.m j (lat p) * (p (iR n) * sin (p (iF j) + h j (p (iR n))) - a j * cos (p (iF j) + h j (p (iR n)))))

/-- The direction of the null ray at `p`: `α` on the axis and `m_j e^{iΦ_j}` in the `j`-th plane. -/
def mpDir (c : SphereChart n) (h : Fin n → ℝ → ℝ) (p : Coord (2 + (n + n))) : Coord (2 + (n + n)) :=
  vec 0 (c.α (lat p)) (fun j => c.m j (lat p) * cos (p (iF j) + h j (p (iR n))))
    (fun j => c.m j (lat p) * sin (p (iF j) + h j (p (iR n))))

/-- The implicit relation `x = (r − J) K`. -/
theorem mp_rel (a : Fin n → ℝ) (c : SphereChart n) (f : ℝ → ℝ) (h : Fin n → ℝ → ℝ) (p : Coord (2 + (n + n)))
    (i : Fin (2 + (n + n))) : (if i = iT n then 0 else mpMap a c f h p i) =
      p (iR n) * mpDir c h p i - ∑ b, spinJ a i b * mpDir c h p b := by
  rw [show ∑ b, spinJ a i b * mpDir c h p b = (spinJ a *ᵥ mpDir c h p) i from rfl, spinJ, blk_mulVec]
  induction i using casesD <;> simp [mpMap, mpDir] <;> ring

theorem mpDir_unit (c : SphereChart n) (h : Fin n → ℝ → ℝ) {p : Coord (2 + (n + n))} (hp : lat p ∈ c.W) :
    ∑ i, mpDir c h p i * mpDir c h p i = 1 := by
  rw [sumD]
  simp only [mpDir, vec_T, vec_R, vec_Y, vec_F]
  rw [← Finset.sum_add_distrib, ← c.unit _ hp]
  have : ∀ j, c.m j (lat p) * cos (p (iF j) + h j (p (iR n))) * (c.m j (lat p) * cos (p (iF j) + h j (p (iR n)))) +
      c.m j (lat p) * sin (p (iF j) + h j (p (iR n))) * (c.m j (lat p) * sin (p (iF j) + h j (p (iR n)))) = c.m j (lat p) ^ 2 :=
    fun j => by linear_combination (c.m j (lat p) ^ 2) * sin_sq_add_cos_sq (p (iF j) + h j (p (iR n)))
  simp only [this]; ring

section Smooth

variable (a : Fin n → ℝ) (c : SphereChart n) {f : ℝ → ℝ} {h : Fin n → ℝ → ℝ} {p : Coord (2 + (n + n))}

theorem smooth_lat (p : Coord (2 + (n + n))) : ContDiffAt ℝ 3 (lat : Coord (2 + (n + n)) → Coord n) p :=
  contDiffAt_pi.2 fun j => (contDiff_apply ℝ ℝ (iY j)).contDiffAt

theorem smooth_coord (i : Fin (2 + (n + n))) (p : Coord (2 + (n + n))) : ContDiffAt ℝ 3 (fun q : Coord (2 + (n + n)) => q i) p :=
  (contDiff_apply ℝ ℝ i).contDiffAt

theorem smooth_phase (hh : ∀ j, ContDiffAt ℝ 3 (h j) (p (iR n))) (j : Fin n) :
    ContDiffAt ℝ 3 (fun q : Coord (2 + (n + n)) => q (iF j) + h j (q (iR n))) p :=
  (smooth_coord _ p).add ((hh j).comp p (smooth_coord (iR n) p))

theorem mpMap_smooth (hp : lat p ∈ c.W) (hf : ContDiffAt ℝ 3 f (p (iR n))) (hh : ∀ j, ContDiffAt ℝ 3 (h j) (p (iR n))) :
    ContDiffAt ℝ 3 (mpMap a c f h) p := by
  have hm : ∀ j, ContDiffAt ℝ 3 (fun q : Coord (2 + (n + n)) => c.m j (lat q)) p := fun j => (c.smooth_m j _ hp).comp p (smooth_lat p)
  have hα : ContDiffAt ℝ 3 (fun q : Coord (2 + (n + n)) => c.α (lat q)) p := (c.smooth_α _ hp).comp p (smooth_lat p)
  have hr := smooth_coord (iR n) p
  refine contDiffAt_pi.2 fun i => ?_
  induction i using casesD with
  | hT => simp only [mpMap, vec_T]; exact (smooth_coord _ p).add (hf.comp p hr)
  | hR => simp only [mpMap, vec_R]; exact hr.mul hα
  | hY j =>
    simp only [mpMap, vec_Y]
    exact (hm j).mul ((hr.mul (smooth_phase hh j).cos).add (contDiffAt_const.mul (smooth_phase hh j).sin))
  | hF j =>
    simp only [mpMap, vec_F]
    exact (hm j).mul ((hr.mul (smooth_phase hh j).sin).sub (contDiffAt_const.mul (smooth_phase hh j).cos))

theorem mpDir_smooth (hp : lat p ∈ c.W) (hh : ∀ j, ContDiffAt ℝ 3 (h j) (p (iR n))) (i : Fin (2 + (n + n))) :
    ContDiffAt ℝ 3 (fun q => mpDir c h q i) p := by
  have hm : ∀ j, ContDiffAt ℝ 3 (fun q : Coord (2 + (n + n)) => c.m j (lat q)) p := fun j => (c.smooth_m j _ hp).comp p (smooth_lat p)
  induction i using casesD with
  | hT => simp only [mpDir, vec_T]; exact contDiffAt_const
  | hR => simp only [mpDir, vec_R]; exact (c.smooth_α _ hp).comp p (smooth_lat p)
  | hY j => simp only [mpDir, vec_Y]; exact (hm j).mul (smooth_phase hh j).cos
  | hF j => simp only [mpDir, vec_F]; exact (hm j).mul (smooth_phase hh j).sin

/-- The derivative of the map on a coordinate vector `v`: with `A = m dr + r dm + a m dΦ`, `B = r m dΦ − a dm`, the `j`-th plane
receives `e^{iΦ}(A + iB)`. -/
theorem mpMap_jac (hp : lat p ∈ c.W) (hf3 : ContDiffAt ℝ 3 f (p (iR n))) (hh3 : ∀ j, ContDiffAt ℝ 3 (h j) (p (iR n)))
    {f' : ℝ} {h' : Fin n → ℝ} (hf : HasDerivAt f f' (p (iR n))) (hh : ∀ j, HasDerivAt (h j) (h' j) (p (iR n)))
    (v : Coord (2 + (n + n))) : jacobian (mpMap a c f h) p *ᵥ v =
      vec (v (iT n) + f' * v (iR n)) (c.α (lat p) * v (iR n) + p (iR n) * fderiv ℝ c.α (lat p) (lat v))
        (fun j => cos (p (iF j) + h j (p (iR n))) * (c.m j (lat p) * v (iR n) + p (iR n) * fderiv ℝ (c.m j) (lat p) (lat v)
            + a j * c.m j (lat p) * (v (iF j) + h' j * v (iR n)))
          - sin (p (iF j) + h j (p (iR n))) * (p (iR n) * c.m j (lat p) * (v (iF j) + h' j * v (iR n))
            - a j * fderiv ℝ (c.m j) (lat p) (lat v)))
        (fun j => sin (p (iF j) + h j (p (iR n))) * (c.m j (lat p) * v (iR n) + p (iR n) * fderiv ℝ (c.m j) (lat p) (lat v)
            + a j * c.m j (lat p) * (v (iF j) + h' j * v (iR n)))
          + cos (p (iF j) + h j (p (iR n))) * (p (iR n) * c.m j (lat p) * (v (iF j) + h' j * v (iR n))
            - a j * fderiv ℝ (c.m j) (lat p) (lat v))) := by
  set ℓ : ℝ → Coord (2 + (n + n)) := fun s => p + s • v with hℓ
  have h0 : ℓ 0 = p := by simp [hℓ]
  have hd : HasDerivAt ℓ v 0 := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (by simp)
  have hc : ∀ i, HasDerivAt (fun s => ℓ s i) (v i) 0 := fun i => (hasDerivAt_pi.1 hd) i
  have hl : HasDerivAt (fun s => lat (ℓ s)) (lat v) 0 := hasDerivAt_pi.2 fun j => hc (iY j)
  have hm : ∀ j, HasDerivAt (fun s => c.m j (lat (ℓ s))) (fderiv ℝ (c.m j) (lat p) (lat v)) 0 := fun j => by
    have h1 : HasFDerivAt (c.m j) (fderiv ℝ (c.m j) (lat p)) (lat (ℓ 0)) := by
      rw [h0]; exact ((c.smooth_m j _ hp).differentiableAt (by norm_num)).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hl
  have hα : HasDerivAt (fun s => c.α (lat (ℓ s))) (fderiv ℝ c.α (lat p) (lat v)) 0 := by
    have h1 : HasFDerivAt c.α (fderiv ℝ c.α (lat p)) (lat (ℓ 0)) := by
      rw [h0]; exact ((c.smooth_α _ hp).differentiableAt (by norm_num)).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hl
  have hf1 : HasDerivAt (fun s => f (ℓ s (iR n))) (f' * v (iR n)) 0 :=
    HasDerivAt.comp (0 : ℝ) (h₂ := f) (by rw [h0]; exact hf) (hc (iR n))
  have hΦ : ∀ j, HasDerivAt (fun s => ℓ s (iF j) + h j (ℓ s (iR n))) (v (iF j) + h' j * v (iR n)) 0 := fun j =>
    (hc (iF j)).add (HasDerivAt.comp (0 : ℝ) (h₂ := h j) (by rw [h0]; exact hh j) (hc (iR n)))
  have hD : DifferentiableAt ℝ (mpMap a c f h) p := (mpMap_smooth a c hp hf3 hh3).differentiableAt (by norm_num)
  funext i
  have e : (jacobian (mpMap a c f h) p *ᵥ v) i = fderiv ℝ (fun q => mpMap a c f h q i) p v := by
    rw [RH.GravityLaw.Covariance.fderiv_vec]
    simp only [jacobian, mulVec, dotProduct, of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hDi : HasFDerivAt (fun q => mpMap a c f h q i) (fderiv ℝ (fun q => mpMap a c f h q i) p) (ℓ 0) := by
    rw [h0]; exact (differentiableAt_pi.1 hD i).hasFDerivAt
  have h1 : HasDerivAt (fun s => mpMap a c f h (ℓ s) i) (fderiv ℝ (fun q => mpMap a c f h q i) p v) 0 :=
    hDi.comp_hasDerivAt (0 : ℝ) hd
  rw [e]
  refine h1.unique ?_
  induction i using casesD with
  | hT => simp only [mpMap, vec_T]; exact (hc _).add hf1
  | hR =>
    simp only [mpMap, vec_R]
    refine ((hc (iR n)).mul hα).congr_deriv ?_
    simp only [h0]; ring
  | hY j =>
    simp only [mpMap, vec_Y]
    refine ((hm j).fun_mul (((hc (iR n)).fun_mul (hΦ j).cos).fun_add ((hΦ j).sin.const_mul (a j)))).congr_deriv ?_
    simp only [h0]; ring
  | hF j =>
    simp only [mpMap, vec_F]
    refine ((hm j).fun_mul (((hc (iR n)).fun_mul (hΦ j).sin).fun_sub ((hΦ j).cos.const_mul (a j)))).congr_deriv ?_
    simp only [h0]; ring

/-- **The derivative of the map is injective** where `r ≠ 0` and no `m_j` vanishes. -/
theorem mpMap_inj (hp : lat p ∈ c.W) (hr : p (iR n) ≠ 0) (hm : ∀ j, c.m j (lat p) ≠ 0)
    (hf3 : ContDiffAt ℝ 3 f (p (iR n))) (hh3 : ∀ j, ContDiffAt ℝ 3 (h j) (p (iR n))) {f' : ℝ} {h' : Fin n → ℝ}
    (hf : HasDerivAt f f' (p (iR n))) (hh : ∀ j, HasDerivAt (h j) (h' j) (p (iR n))) {v : Coord (2 + (n + n))}
    (hv : jacobian (mpMap a c f h) p *ᵥ v = 0) : v = 0 := by
  rw [mpMap_jac a c hp hf3 hh3 hf hh] at hv
  have eT := congrFun hv (iT n); have eR := congrFun hv (iR n)
  simp only [vec_T, vec_R, Pi.zero_apply] at eT eR
  have eY : ∀ j, _ := fun j => congrFun hv (iY j)
  have eF : ∀ j, _ := fun j => congrFun hv (iF j)
  simp only [vec_Y, vec_F, Pi.zero_apply] at eY eF
  have eA : ∀ j, c.m j (lat p) * v (iR n) + p (iR n) * fderiv ℝ (c.m j) (lat p) (lat v)
      + a j * c.m j (lat p) * (v (iF j) + h' j * v (iR n)) = 0 := fun j => by
    linear_combination cos (p (iF j) + h j (p (iR n))) * eY j + sin (p (iF j) + h j (p (iR n))) * eF j
      - (c.m j (lat p) * v (iR n) + p (iR n) * fderiv ℝ (c.m j) (lat p) (lat v)
        + a j * c.m j (lat p) * (v (iF j) + h' j * v (iR n))) * sin_sq_add_cos_sq (p (iF j) + h j (p (iR n)))
  have eB : ∀ j, p (iR n) * c.m j (lat p) * (v (iF j) + h' j * v (iR n)) - a j * fderiv ℝ (c.m j) (lat p) (lat v) = 0 := fun j => by
    linear_combination cos (p (iF j) + h j (p (iR n))) * eF j - sin (p (iF j) + h j (p (iR n))) * eY j
      - (p (iR n) * c.m j (lat p) * (v (iF j) + h' j * v (iR n)) - a j * fderiv ℝ (c.m j) (lat p) (lat v))
        * sin_sq_add_cos_sq (p (iF j) + h j (p (iR n)))
  have hP := fun j => (quadPos hr (a j)).ne'
  have edm : ∀ j, fderiv ℝ (c.m j) (lat p) (lat v) = -(p (iR n) * c.m j (lat p) * v (iR n)) / (p (iR n) ^ 2 + a j ^ 2) := fun j => by
    rw [eq_div_iff (hP j)]; linear_combination p (iR n) * eA j - a j * eB j
  have edα : fderiv ℝ c.α (lat p) (lat v) = -(c.α (lat p) * v (iR n)) / p (iR n) := by
    rw [eq_div_iff hr]; linear_combination eR
  have ht := chart_tangent c hp (lat v)
  have hF := mpF_pos (a := a) hr (c.unit _ hp)
  have hdr : v (iR n) = 0 := by
    have e1 : ∑ i, c.m i (lat p) * fderiv ℝ (c.m i) (lat p) (lat v) =
        -(v (iR n) / p (iR n)) * (∑ i, c.m i (lat p) ^ 2 - ∑ i, a i ^ 2 * c.m i (lat p) ^ 2 / (p (iR n) ^ 2 + a i ^ 2)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hP i
      rw [edm]; field_simp; ring
    have e2 : v (iR n) / p (iR n) * mpF a (p (iR n)) (fun i => c.m i (lat p)) = 0 := by
      rw [e1, edα] at ht
      rw [mpF]
      linear_combination -ht - v (iR n) / p (iR n) * c.unit _ hp
    rcases mul_eq_zero.1 e2 with h | h
    · exact (div_eq_zero_iff.1 h).resolve_right hr
    · exact absurd h hF.ne'
  have hlat : lat v = 0 := c.immersive _ hp _ (fun i => by rw [edm, hdr]; simp) (by rw [edα, hdr]; simp)
  funext i
  induction i using casesD with
  | hT => rw [hdr] at eT; simpa using eT
  | hR => exact hdr
  | hY j => exact congrFun hlat j
  | hF j =>
    have := eB j
    rw [hdr, hlat, map_zero] at this
    simpa [hr, hm j] using this

end Smooth

/-- **The two quadratic forms agree.** With `s = μ r/(Π − μ r)`, `dT = dt + s dr`, `dΦ_j = dφ_j − a_j(1+s)/(r² + a_j²) dr`: flat space
plus `μ r/(ΠF)` times the square of `k = dT + K · dx` is the Myers–Perry form. -/
theorem form_identity {μ r : ℝ} {a : Fin n → ℝ} (hr : r ≠ 0) (hΔ : horizonFn μ a r ≠ 0) {m dm dφ : Fin n → ℝ} {α dα dt dr : ℝ}
    (hu : ∑ i, m i ^ 2 + α ^ 2 = 1) (ht : ∑ i, m i * dm i + α * dα = 0) {s : ℝ} (hs : s = μ * r / horizonFn μ a r)
    {h' : Fin n → ℝ} (hh : ∀ i, h' i = -(a i * (1 + s)) / (r ^ 2 + a i ^ 2)) :
    -(dt + s * dr) ^ 2 + (α * dr + r * dα) ^ 2
      + ∑ i, ((m i * dr + r * dm i + a i * m i * (dφ i + h' i * dr)) ^ 2 + (r * m i * (dφ i + h' i * dr) - a i * dm i) ^ 2)
      + μ * r / ((∏ i, (r ^ 2 + a i ^ 2)) * mpF a r m) *
        (dt + s * dr + α * (α * dr + r * dα) + ∑ i, m i * (m i * dr + r * dm i + a i * m i * (dφ i + h' i * dr))) ^ 2
      = myersPerry n μ a r m dt dr dm dα dφ := by
  have hP := fun j => (quadPos hr (a j)).ne'
  have hF := (mpF_pos (a := a) hr hu).ne'
  have hQ0 := prod_ne a hr
  set S := ∑ i, a i * m i ^ 2 * dφ i with hS
  have e4 : ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2) = 1 - mpF a r m := by rw [mpF]; ring
  have e1 : ∑ i, ((m i * dr + r * dm i + a i * m i * (dφ i + h' i * dr)) ^ 2 + (r * m i * (dφ i + h' i * dr) - a i * dm i) ^ 2)
      = dr ^ 2 * (1 - α ^ 2) + ∑ i, (r ^ 2 + a i ^ 2) * (dm i ^ 2 + m i ^ 2 * dφ i ^ 2) - 2 * r * dr * (α * dα) - 2 * s * dr * S
        + (s ^ 2 - 1) * dr ^ 2 * (1 - mpF a r m) := by
    rw [← e4, show 1 - α ^ 2 = ∑ i, m i ^ 2 by linarith, show α * dα = -∑ i, m i * dm i by linarith, hS]
    have : ∀ i, (m i * dr + r * dm i + a i * m i * (dφ i + h' i * dr)) ^ 2 + (r * m i * (dφ i + h' i * dr) - a i * dm i) ^ 2
        = dr ^ 2 * m i ^ 2 + (r ^ 2 + a i ^ 2) * (dm i ^ 2 + m i ^ 2 * dφ i ^ 2) + 2 * r * dr * (m i * dm i)
          - 2 * s * dr * (a i * m i ^ 2 * dφ i) + (s ^ 2 - 1) * dr ^ 2 * (a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2)) := fun i => by
      have := hP i
      rw [hh]; field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have e2 : ∑ i, m i * (m i * dr + r * dm i + a i * m i * (dφ i + h' i * dr)) = dr * (1 - α ^ 2) - r * (α * dα) + S
      - (1 + s) * dr * (1 - mpF a r m) := by
    rw [← e4, show 1 - α ^ 2 = ∑ i, m i ^ 2 by linarith, show α * dα = -∑ i, m i * dm i by linarith, hS]
    have : ∀ i, m i * (m i * dr + r * dm i + a i * m i * (dφ i + h' i * dr)) = dr * m i ^ 2 + r * (m i * dm i) + a i * m i ^ 2 * dφ i
        - (1 + s) * dr * (a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2)) := fun i => by
      have := hP i
      rw [hh]; field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [e1, e2, myersPerry, ← hS, show 1 - ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2) = mpF a r m from rfl,
    show ∏ i, (r ^ 2 + a i ^ 2) - μ * r = horizonFn μ a r from rfl]
  have hd : μ * r = (∏ i, (r ^ 2 + a i ^ 2)) - horizonFn μ a r := by rw [horizonFn]; ring
  rw [hs, hd]
  generalize (∏ i, (r ^ 2 + a i ^ 2)) = Q at *
  generalize horizonFn μ a r = E at *
  generalize mpF a r m = F at *
  field_simp
  ring

end RH.GravityLaw.MyersPerryVacuum
