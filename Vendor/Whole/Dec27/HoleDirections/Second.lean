import Vendor.Whole.Dec27.HoleDirections.Area
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The free energy of a Myers–Perry hole at fixed temperature and turning rates, to second order

Tom, 2026-12-27: "Prove the count. All of it in Lean for even D, on horizonFn and kap; the flow link stays cited".

Mass, entropy and angular momenta of the hole in `D = 2n + 2` dimensions are `M = 2nc μ`, `S = 4πc A`, `Jᵢ = 2c μ aᵢ`, with one constant `c` for the dimension and `A = areaOf`. At fixed temperature `T = κ/2π` and rates `Ω` the free energy with the mass and the momenta left free is `M - T S - ∑ Ωᵢ Jᵢ = 2c (n μ - κ A - ∑ Ωᵢ μ aᵢ)`: `pot κ Ω`.

* `hess f q`: the second derivative of `f` at `q`, as a quadratic form. `line_second`: it is the second derivative along lines.
* **`first_law`**: `κ dA = n dμ - ∑ Ωᵢ d(μ aᵢ)`, for any spins, with the tree's `kap` and `mpOm`. **`stationary`**: so the hole is a stationary point of the free energy at its own temperature and rates.
* **`hess_area`**, `hess_pot`, **`hess_hole`**: the second derivative of the free energy there, in closed form.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleDirections

open RH.GravityLaw.MyersPerryVacuum (horizonFn mpOm)
open RH.HoleComplexTime (kap)
open Filter Topology Finset
open scoped ContDiff

/-! ### The second derivative -/

section line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {q : E}

/-- **The second derivative of `f` at `q`**, as a quadratic form. -/
def hess (f : E → ℝ) (q : E) : QuadraticForm ℝ E :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ (fun v w => fderiv ℝ (fderiv ℝ f) q v w) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp))

theorem hess_apply (v : E) : hess f q v = fderiv ℝ (fderiv ℝ f) q v v := rfl

theorem line_at (v : E) (t : ℝ) : HasDerivAt (fun t : ℝ => q + t • v) v t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add q
  rwa [one_smul] at h

theorem line_tendsto (v : E) : Tendsto (fun t : ℝ => q + t • v) (𝓝 0) (𝓝 q) := by
  have h : ContinuousAt (fun t : ℝ => q + t • v) 0 := (line_at v 0).continuousAt
  simpa [ContinuousAt] using h

theorem line_first (hf : ContDiffAt ℝ 2 f q) (v : E) : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => f (q + t • v)) (fderiv ℝ f (q + t • v) v) t := by
  filter_upwards [(line_tendsto v).eventually (hf.eventually (by simp))] with t ht
  exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (line_at v t)

theorem line_second (hf : ContDiffAt ℝ 2 f q) (v : E) : HasDerivAt (fun t : ℝ => fderiv ℝ f (q + t • v) v) (hess f q v) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) q := hf.fderiv_right (by norm_num)
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) (q + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact (h1.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (q + t • v)) (fderiv ℝ (fderiv ℝ f) q v) 0 := h2.comp_hasDerivAt (0 : ℝ) (line_at v 0)
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [map_zero, add_zero] at h4
  exact h4

/-- It is the second derivative along the line through `q` in the direction `v`. -/
theorem hess_line (hf : ContDiffAt ℝ 2 f q) (v : E) : deriv (deriv fun t : ℝ => f (q + t • v)) 0 = hess f q v := by
  have h : (deriv fun t : ℝ => f (q + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (q + t • v) v := (line_first hf v).mono fun t ht => ht.deriv
  rw [h.deriv_eq]; exact (line_second hf v).deriv

end line

variable {n : ℕ} {μ : ℝ} {a : Fin n → ℝ} {r : ℝ}

/-! ### The area to second order -/

theorem area_two (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) : ContDiffAt ℝ 2 areaOf (hole μ a) := (area_smooth hr hh hκ).1.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.2 le_top)

/-- **The first and the second derivative of the area** in the direction `(m, j)` of mass and angular momenta. -/
theorem area_jet (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) (m : ℝ) (j : Fin n → ℝ) :
    kap μ a r * fderiv ℝ areaOf (hole μ a) (m, j) = n * m - ∑ i, a i / (r ^ 2 + a i ^ 2) * j i ∧
    -(kap μ a r) * hess areaOf (hole μ a) (m, j) = 1 / μ * (n * m ^ 2 + ∑ i, ((fderiv ℝ areaOf (hole μ a) (m, j) ^ 2 + j i ^ 2) / (r ^ 2 + a i ^ 2)
      - 2 * (r * fderiv ℝ areaOf (hole μ a) (m, j) + a i * j i) ^ 2 / (r ^ 2 + a i ^ 2) ^ 2) + fderiv ℝ areaOf (hole μ a) (m, j) ^ 2 / (2 * r ^ 2)) := by
  have hμ := mu_pos hr hh
  have hf := area_two hr hh hκ
  set v : ℝ × (Fin n → ℝ) := (m, j) with hv
  set y := fderiv ℝ areaOf (hole μ a) v with hy
  set s : ℝ → ℝ := fun t => areaOf (hole μ a + t • v) with hs
  set s1 : ℝ → ℝ := fun t => fderiv ℝ areaOf (hole μ a + t • v) v with hs1
  have s0 : s 0 = μ * r := by simp only [hs, zero_smul, add_zero]; exact area_hole hμ hr hh hκ
  have s10 : s1 0 = y := by simp only [hs1, zero_smul, add_zero]; rfl
  have d1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt s (s1 t) t := line_first hf v
  have d2 : HasDerivAt s1 (hess areaOf (hole μ a) v) 0 := line_second hf v
  set z := hess areaOf (hole μ a) v
  -- the equation of the area along the line
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < μ + t * m ∧ 0 < s t ∧ ∏ i, (s t ^ 2 + (μ * a i + t * j i) ^ 2) = (μ + t * m) ^ (2 * n) * s t :=
    (line_tendsto v).eventually (area_smooth hr hh hκ).2
  have lg : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ i, Real.log (s t ^ 2 + (μ * a i + t * j i) ^ 2) - Real.log (s t) = 2 * n * Real.log (μ + t * m) := by
    filter_upwards [ev] with t ⟨h1, h2, h3⟩
    have h4 := congrArg Real.log h3
    rw [Real.log_prod fun i _ => by positivity, Real.log_mul (pow_pos h1 _).ne' h2.ne', Real.log_pow] at h4
    push_cast at h4; linarith
  have dj : ∀ i (t : ℝ), HasDerivAt (fun t : ℝ => μ * a i + t * j i) (j i) t := fun i t => by
    simpa using ((hasDerivAt_id' t).mul_const (j i)).const_add (μ * a i)
  have dm : ∀ t : ℝ, HasDerivAt (fun t : ℝ => μ + t * m) m t := fun t => by simpa using ((hasDerivAt_id' t).mul_const m).const_add μ
  -- once
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ i, (2 * s t * s1 t + 2 * (μ * a i + t * j i) * j i) / (s t ^ 2 + (μ * a i + t * j i) ^ 2) - s1 t / s t = 2 * n * (m / (μ + t * m)) := by
    filter_upwards [lg.eventually_nhds, ev, d1] with t h1 ⟨h2, h3, _⟩ h4
    have g1 : HasDerivAt (fun t => ∑ i, Real.log (s t ^ 2 + (μ * a i + t * j i) ^ 2) - Real.log (s t))
        (∑ i, (2 * s t * s1 t + 2 * (μ * a i + t * j i) * j i) / (s t ^ 2 + (μ * a i + t * j i) ^ 2) - s1 t / s t) t := by
      refine (HasDerivAt.fun_sum fun i _ => ?_).fun_sub (h4.log h3.ne')
      exact (((h4.fun_pow 2).fun_add ((dj i t).fun_pow 2)).log (by positivity)).congr_deriv (by push_cast; ring)
    have g2 : HasDerivAt (fun t => 2 * n * Real.log (μ + t * m)) (2 * n * (m / (μ + t * m))) t := ((dm t).log h2.ne').const_mul _
    exact g1.unique (g2.congr_of_eventuallyEq h1)
  -- twice
  have hD : ∀ i, 0 < r ^ 2 + a i ^ 2 := fun i => by positivity
  have hD0 : ∀ i, s 0 ^ 2 + (μ * a i + 0 * j i) ^ 2 ≠ 0 := fun i => by rw [s0]; positivity
  have hs00 : s 0 ≠ 0 := by rw [s0]; positivity
  have d0 := d1.self_of_nhds
  have e2 : ∑ i, ((2 * y ^ 2 + 2 * (μ * r) * z + 2 * j i ^ 2) / (μ ^ 2 * (r ^ 2 + a i ^ 2)) - (2 * (μ * r) * y + 2 * (μ * a i) * j i) ^ 2 / (μ ^ 2 * (r ^ 2 + a i ^ 2)) ^ 2)
      - (z / (μ * r) - y ^ 2 / (μ * r) ^ 2) = 2 * n * (-(m ^ 2) / μ ^ 2) := by
    have g1 : HasDerivAt (fun t => ∑ i, (2 * s t * s1 t + 2 * (μ * a i + t * j i) * j i) / (s t ^ 2 + (μ * a i + t * j i) ^ 2) - s1 t / s t)
        (∑ i, ((2 * y ^ 2 + 2 * (μ * r) * z + 2 * j i ^ 2) / (μ ^ 2 * (r ^ 2 + a i ^ 2)) - (2 * (μ * r) * y + 2 * (μ * a i) * j i) ^ 2 / (μ ^ 2 * (r ^ 2 + a i ^ 2)) ^ 2)
          - (z / (μ * r) - y ^ 2 / (μ * r) ^ 2)) 0 := by
      refine (HasDerivAt.fun_sum fun i _ => ?_).fun_sub ?_
      · refine ((((d0.const_mul 2).fun_mul d2).fun_add (((dj i 0).const_mul 2).mul_const (j i))).fun_div ((d0.fun_pow 2).fun_add ((dj i 0).fun_pow 2)) (hD0 i)).congr_deriv ?_
        rw [s0, s10]
        have h1 := (hD i).ne'
        have h2 : (μ * r) ^ 2 + (μ * a i + 0 * j i) ^ 2 = μ ^ 2 * (r ^ 2 + a i ^ 2) := by ring
        rw [h2]
        push_cast
        field_simp
        ring
      · refine (d2.fun_div d0 hs00).congr_deriv ?_
        rw [s0, s10]
        field_simp
    have g2 : HasDerivAt (fun t => 2 * n * (m / (μ + t * m))) (2 * n * (-(m ^ 2) / μ ^ 2)) 0 := by
      refine (((hasDerivAt_const (0 : ℝ) m).fun_div (dm 0) (by simpa using hμ.ne')).const_mul (2 * (n : ℝ))).congr_deriv ?_
      rw [show μ + 0 * m = μ by ring]; ring
    exact g1.unique (g2.congr_of_eventuallyEq e1)
  have e10 := e1.self_of_nhds
  rw [s0, s10] at e10
  -- the surface gravity
  have hk : kap μ a r = r * ∑ i, 1 / (r ^ 2 + a i ^ 2) - 1 / (2 * r) := by
    have h := kap_eq hr hh
    have h1 : ∑ i, r ^ 2 / (r ^ 2 + a i ^ 2) = r ^ 2 * ∑ i, 1 / (r ^ 2 + a i ^ 2) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h1] at h
    have h2 : kap μ a r = (r ^ 2 * ∑ i, 1 / (r ^ 2 + a i ^ 2) - 1 / 2) / r := by rw [eq_div_iff hr.ne']; linarith
    rw [h2]; field_simp
  constructor
  · have t1 : ∑ i, (2 * (μ * r) * y + 2 * (μ * a i + 0 * j i) * j i) / ((μ * r) ^ 2 + (μ * a i + 0 * j i) ^ 2) =
        2 * r * y / μ * ∑ i, 1 / (r ^ 2 + a i ^ 2) + 2 / μ * ∑ i, a i / (r ^ 2 + a i ^ 2) * j i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h1 := (hD i).ne'
      have h2 : (μ * r) ^ 2 + (μ * a i + 0 * j i) ^ 2 = μ ^ 2 * (r ^ 2 + a i ^ 2) := by ring
      rw [h2]; field_simp; ring
    rw [t1] at e10
    generalize ∑ i, 1 / (r ^ 2 + a i ^ 2) = W at *
    generalize ∑ i, a i / (r ^ 2 + a i ^ 2) * j i = X at *
    rw [hk]
    simp only [zero_mul, add_zero] at e10
    field_simp at e10 ⊢
    linarith
  · have t2 : ∑ i, ((2 * y ^ 2 + 2 * (μ * r) * z + 2 * j i ^ 2) / (μ ^ 2 * (r ^ 2 + a i ^ 2)) - (2 * (μ * r) * y + 2 * (μ * a i) * j i) ^ 2 / (μ ^ 2 * (r ^ 2 + a i ^ 2)) ^ 2) =
        2 * r * z / μ * ∑ i, 1 / (r ^ 2 + a i ^ 2) + 2 / μ ^ 2 * ∑ i, ((y ^ 2 + j i ^ 2) / (r ^ 2 + a i ^ 2) - 2 * (r * y + a i * j i) ^ 2 / (r ^ 2 + a i ^ 2) ^ 2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h1 := (hD i).ne'
      field_simp; ring
    rw [t2] at e2
    generalize ∑ i, 1 / (r ^ 2 + a i ^ 2) = W at *
    generalize ∑ i, ((y ^ 2 + j i ^ 2) / (r ^ 2 + a i ^ 2) - 2 * (r * y + a i * j i) ^ 2 / (r ^ 2 + a i ^ 2) ^ 2) = X at *
    rw [hk]
    field_simp at e2 ⊢
    linarith

/-! ### The free energy -/

/-- **The free energy with mass and momenta left free**, `M - T S - ∑ Ωᵢ Jᵢ` at the temperature `κ/2π` and the rates `Ω`, over `2c`. -/
def pot (κ : ℝ) (Ω : Fin n → ℝ) (q : ℝ × (Fin n → ℝ)) : ℝ := n * q.1 - κ * areaOf q - ∑ i, Ω i * q.2 i

/-- **The first law** for any spins, with the tree's surface gravity and rates: `κ dA = n dμ - ∑ Ωᵢ d(μ aᵢ)`. -/
theorem first_law (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) (m : ℝ) (j : Fin n → ℝ) :
    kap μ a r * fderiv ℝ areaOf (hole μ a) (m, j) = n * m - ∑ i, -mpOm a r i * j i := by
  rw [(area_jet hr hh hκ m j).1]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mpOm]; ring

theorem pot_line (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) (κ : ℝ) (Ω : Fin n → ℝ) (v : ℝ × (Fin n → ℝ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => pot κ Ω (hole μ a + t • v)) (n * v.1 - κ * fderiv ℝ areaOf (hole μ a + t • v) v - ∑ i, Ω i * v.2 i) t := by
  filter_upwards [line_first (area_two hr hh hκ) v] with t ht
  have h1 : HasDerivAt (fun t : ℝ => (hole μ a + t • v).1) v.1 t := by
    show HasDerivAt (fun t : ℝ => (hole μ a).1 + t * v.1) v.1 t
    simpa using ((hasDerivAt_id' t).mul_const v.1).const_add (hole μ a).1
  have h2 : ∀ i, HasDerivAt (fun t : ℝ => (hole μ a + t • v).2 i) (v.2 i) t := fun i => by
    show HasDerivAt (fun t : ℝ => (hole μ a).2 i + t * v.2 i) (v.2 i) t
    simpa using ((hasDerivAt_id' t).mul_const (v.2 i)).const_add ((hole μ a).2 i)
  exact ((h1.const_mul _).fun_sub (ht.const_mul κ)).fun_sub (HasDerivAt.fun_sum fun i _ => (h2 i).const_mul (Ω i))

theorem pot_two (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) (κ : ℝ) (Ω : Fin n → ℝ) : ContDiffAt ℝ 2 (pot κ Ω) (hole μ a) := by
  unfold pot
  refine ((contDiffAt_const.mul contDiffAt_fst).sub (contDiffAt_const.mul (area_two hr hh hκ))).sub ?_
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (((contDiff_apply ℝ ℝ i).comp contDiff_snd).contDiffAt)

/-- **The hole is a stationary point of the free energy** at its own temperature and rates. -/
theorem stationary (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) : fderiv ℝ (pot (kap μ a r) fun i => -mpOm a r i) (hole μ a) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := (line_first (pot_two hr hh hκ (kap μ a r) fun i => -mpOm a r i) v).self_of_nhds
  have h2 := (pot_line hr hh hκ (kap μ a r) (fun i => -mpOm a r i) v).self_of_nhds
  have h3 := h1.unique h2
  rw [zero_smul, add_zero] at h3
  rw [h3, show v = (v.1, v.2) from rfl, first_law hr hh hκ]
  simp

/-- The second derivative of the free energy is `-κ` times that of the area, whatever the rates. -/
theorem hess_pot (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) (κ : ℝ) (Ω : Fin n → ℝ) (v : ℝ × (Fin n → ℝ)) : hess (pot κ Ω) (hole μ a) v = -κ * hess areaOf (hole μ a) v := by
  have h1 := line_second (pot_two hr hh hκ κ Ω) v
  have h2 := (((line_second (area_two hr hh hκ) v).const_mul κ).const_sub (n * v.1)).sub_const (∑ i, Ω i * v.2 i)
  have h3 : (fun t : ℝ => fderiv ℝ (pot κ Ω) (hole μ a + t • v) v) =ᶠ[𝓝 0] fun t => n * v.1 - κ * fderiv ℝ areaOf (hole μ a + t • v) v - ∑ i, Ω i * v.2 i := by
    filter_upwards [line_first (pot_two hr hh hκ κ Ω) v, pot_line hr hh hκ κ Ω v] with t g1 g2 using g1.unique g2
  rw [h1.unique (h2.congr_of_eventuallyEq h3)]; ring

end RH.HoleDirections

end
