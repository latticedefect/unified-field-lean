import Vendor.Whole.Dec24.GravityLaw.KerrWave.Hidden

/-!
# The two temperatures are forced by the near-region operator

Among the triples `fam` of `Fields` with Casimir `nearOp`, one whose exponential does not contain `t` has `β² = (2πT_R)²`
(`temperature_right`), and one with `V₀ = u₀ ∂_t`, `v₀ = 0` has `β² = (2πT_L)²` (`temperature_left`), `e^{∓βφ}` being the dependence of
`V_{±1}` on `φ`. The equality of the two operators is used at one point and on one function, `φ²`.

On the proof path: `RH.KerrCFT.tL` and `tR` are definitions there; here they come out of the operator, which comes out of the metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrWave

open Matrix RH.GravityLaw.Calculus RH.GravityLaw.Horizon Filter RH.KerrComplexTime RH.KerrCFT
open scoped Topology

variable {M a : ℝ} {p : Coord 3}

/-- The function `φ²`. -/
def phiSq (q : Coord 3) : ℂ := ((q 2 ^ 2 : ℝ) : ℂ)

theorem contDiffAt_phiSq (p : Coord 3) : ContDiffAt ℝ 2 phiSq p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p (by fun_prop : ContDiffAt ℝ 2 (fun q : Coord 3 => q 2 ^ 2) p)

theorem partial_phiSq (i : Fin 3) : coordPartial i phiSq = fun q => if i = 2 then ((2 * q 2 : ℝ) : ℂ) else 0 := by
  funext q
  have hd : HasDerivAt (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) ((2 * q 2 : ℝ) : ℂ) (q 2) := by
    simpa using (hasDerivAt_pow 2 (q 2)).ofReal_comp
  have := coordPartial_coord_fun (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) i 2 q
  rw [hd.deriv] at this
  exact this

theorem partial_partial_phiSq (i j : Fin 3) (p : Coord 3) :
    coordPartial i (coordPartial j phiSq) p = if i = 2 ∧ j = 2 then 2 else 0 := by
  rw [partial_phiSq]
  by_cases hj : j = 2
  · simp only [hj, if_true, and_true]
    have hd : HasDerivAt (fun x : ℝ => ((2 * x : ℝ) : ℂ)) 2 (p 2) := by
      simpa using ((hasDerivAt_id (p 2)).const_mul 2).ofReal_comp
    rw [coordPartial_coord_fun (fun x : ℝ => ((2 * x : ℝ) : ℂ)) i 2 p, hd.deriv]
  · simp [hj]

/-- The `∂_φ²` coefficients agree when the Casimir of a triple is the near-region operator on `φ²`. -/
theorem coeff_of_cas_eq (h : SubExtremal M a) (hp : p ∈ outside M a) {α β u0 u2 v0 v2 : ℝ} (h1 : α * u0 + β * u2 = 1)
    (h2 : α * v0 + β * v2 = -M)
    (hc : cas (fam M a α β u0 u2 v0 v2 1) (famZero u0 u2) (fam M a α β u0 u2 v0 v2 (-1)) phiSq p = nearOp M a phiSq p) :
    (u2 * p 1 + v2) ^ 2 - u2 ^ 2 * Del M a (p 1) = a ^ 2 := by
  have hD := h.Del_pos hp
  obtain ⟨-, n1, n2, n3⟩ := h.near_vars hp
  have hΦ := contDiffAt_phiSq p
  rw [cas_fam hD h1 h2 hΦ, nearOp, partial_Del_mul hΦ, act_horizonV _ hΦ, act_horizonV _ hΦ] at hc
  simp only [partial_partial_phiSq] at hc
  simp only [partial_phiSq] at hc
  simp at hc
  have hc' : u2 ^ 2 - (u2 * p 1 + v2) ^ 2 / Del M a (p 1) = -(a ^ 2 / ((p 1 - rp M a) * (rp M a - rm M a))) +
      a ^ 2 / ((p 1 - rm M a) * (rp M a - rm M a)) := by
    have : ((u2 ^ 2 - (u2 * p 1 + v2) ^ 2 / Del M a (p 1) : ℝ) : ℂ) =
        ((-(a ^ 2 / ((p 1 - rp M a) * (rp M a - rm M a))) + a ^ 2 / ((p 1 - rm M a) * (rp M a - rm M a)) : ℝ) : ℂ) := by
      push_cast
      linear_combination (1 / 2 : ℂ) * hc
    exact_mod_cast this
  have e : -(a ^ 2 / ((p 1 - rp M a) * (rp M a - rm M a))) + a ^ 2 / ((p 1 - rm M a) * (rp M a - rm M a)) =
      -(a ^ 2 / Del M a (p 1)) := by
    rw [h.Del_factor]; field_simp; ring
  rw [e] at hc'
  have hne := hD.ne'
  field_simp at hc'
  linarith

/-- **The right temperature is forced**: a triple whose exponential is `e^{∓βφ}` and whose Casimir is the near-region operator of the
Kerr metric has `β² = (2πT_R)²`. -/
theorem temperature_right (h : SubExtremal M a) (hp : p ∈ outside M a) {β u0 u2 v0 v2 : ℝ} (h1 : β * u2 = 1) (h2 : β * v2 = -M)
    (hc : cas (fam M a 0 β u0 u2 v0 v2 1) (famZero u0 u2) (fam M a 0 β u0 u2 v0 v2 (-1)) phiSq p = nearOp M a phiSq p) :
    β ^ 2 = (2 * Real.pi * tR M a) ^ 2 := by
  have k := coeff_of_cas_eq h hp (by linarith) (by linarith) hc
  have ha := h.spin
  have k2 : β ^ 2 * a ^ 2 = D M a ^ 2 := by
    rw [← k, h.D_sq, show Del M a (p 1) = p 1 ^ 2 - 2 * M * p 1 + a ^ 2 from rfl]
    have e : β ^ 2 * ((u2 * p 1 + v2) ^ 2 - u2 ^ 2 * (p 1 ^ 2 - 2 * M * p 1 + a ^ 2)) =
        (β * u2 * p 1 + β * v2) ^ 2 - (β * u2) ^ 2 * (p 1 ^ 2 - 2 * M * p 1 + a ^ 2) := by ring
    rw [e, h1, h2]; ring
  rw [h.two_pi_tR, div_pow, eq_div_iff (pow_ne_zero 2 ha), k2]

/-- **The left temperature is forced**: a triple with `V₀ = u₀ ∂_t` and with `u₀ r/√Δ`, `v₂/√Δ` for the `∂_t` and `∂_φ` components of
`V_{±1}`, whose Casimir is the near-region operator of the Kerr metric, has `β² = (2πT_L)²`. -/
theorem temperature_left (h : SubExtremal M a) (hp : p ∈ outside M a) {α β u0 v2 : ℝ} (h1 : α * u0 = 1) (h2 : β * v2 = -M)
    (hc : cas (fam M a α β u0 0 0 v2 1) (famZero u0 0) (fam M a α β u0 0 0 v2 (-1)) phiSq p = nearOp M a phiSq p) :
    β ^ 2 = (2 * Real.pi * tL M a) ^ 2 := by
  have k := coeff_of_cas_eq h hp (by linarith) (by linarith) hc
  have ha := h.spin
  have k2 : β ^ 2 * a ^ 2 = M ^ 2 := by rw [← k]; linear_combination (β * v2 - M) * h2
  rw [h.two_pi_tL, div_pow, eq_div_iff (pow_ne_zero 2 ha), k2]

end RH.GravityLaw.KerrWave
