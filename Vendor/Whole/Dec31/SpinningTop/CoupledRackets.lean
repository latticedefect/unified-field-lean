import Vendor.Whole.Dec31.SpinningTop.UnequalTops

/-!
# Two coupled rackets, all moments different: each can stop the other's flip

Tom, 2026-12-31: "do the two coupled rackets with all moments different".

`UnequalTops.lean` has the equations `CoupledU` of two tops with any moments coupled by `λ L₃ M₃`, their conserved energy and
spins, and the racket's flip reversing the coupling. With all moments different no closed form is claimed; here is what the
coupling does to the racket's flip.

* **`steady_rotations`**: both rackets spinning steadily about the coupled axis, `L = (0, 0, s)`, `M = (0, 0, s')`, is a motion.
* **`partner_on_axis`**: with the second racket held in its steady spin, the first is a gyrostat: any solution `L` of
  `L̇ = L × ∇(½ Σ p L² + λ s' L₃)` together with `M = (0, 0, s')` is a motion (`Gyrostat`), and the gyrostat keeps its energy
  with the rotor term and the size of its spin (`gyrostat_energy`, `gyrostat_casimir`): two integrals in three variables, so
  the first racket is exactly solvable in the field of the second.
* **`linearize`**: at the steady rotations the equations are, exactly, `u̇₁ = α u₂ + …`, `u̇₂ = β u₁ + …` with
  `α = (r − q) s + λ s'`, `β = (p − r) s − λ s'`, the dots quadratic in the deviations, and the same for the second racket with
  `α' = (r' − q') s' + λ s`, `β' = (p' − r') s' − λ s`.
* **The linear motion** `u̇ = α v`, `v̇ = β u`: `lin_conserved`: `β u² − α v²` is constant; **`lin_bounded`**: when `αβ < 0` it
  stays on an ellipse, bounded by its start; **`lin_grows`**: when `αβ > 0` the solution `(cosh κt, (κ/α) sinh κt)`,
  `κ = √(αβ)`, grows without bound.
* **`free_flip_unstable`**: a racket spinning about its middle axis (`q < r < p`, `s ≠ 0`) with no partner has `αβ > 0`: the
  linear instability behind the flip.
* **`partner_stops_flip`**: with the partner's spin past the threshold, `λ s' > (p − r) s` (for `s > 0`), `αβ < 0`: the partner
  stops the flip. **`mutual_stop`**: if also `λ s > (p' − r') s'` the two rackets, each spinning about its middle axis, stop each
  other's flip at once.

**What it teaches.** The second racket acts on the first as a rotor along the coupled axis, the gyrostat's term `λ s' L₃`, and
shifts its stability: past the threshold `λ s' > (p − r) s` the middle axis, the axis the racket flips off, becomes linearly stable.
Two rackets coupled strongly enough each spin steadily about the axis neither could keep alone.

**Not here.** Nonlinear stability (the energy–Casimir argument: `F = H − (μ/2)|L|²`, `μ = r + λ s'/s`, definite exactly when
`αβ < 0`); it is stated only for the linear motion. The general motion of two coupled rackets, which is not claimed to be
integrable. The timing of the flip against the coupling.

**Triviality check.** `steady_rotations`, `partner_on_axis`, `linearize` are checks of the equations; `lin_conserved` is a
derivative. The content is the dichotomy `lin_bounded` / `lin_grows` and the thresholds of `partner_stops_flip`, `mutual_stop`,
which are not vacuous: `free_flip_unstable` shows the flip is there without the partner.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinningTop.Qubit

open Real

variable {p q r p' q' r' l : ℝ}

/-! ## 1. Steady rotations and the gyrostat -/

/-- **Both rackets spinning steadily about the coupled axis is a motion.** -/
theorem steady_rotations (s s' : ℝ) :
    CoupledU p q r p' q' r' l (fun _ => 0) (fun _ => 0) (fun _ => s) (fun _ => 0) (fun _ => 0) (fun _ => s') :=
  ⟨fun t => (hasDerivAt_const t _).congr_deriv (by ring), fun t => (hasDerivAt_const t _).congr_deriv (by ring),
    fun t => (hasDerivAt_const t _).congr_deriv (by ring), fun t => (hasDerivAt_const t _).congr_deriv (by ring),
    fun t => (hasDerivAt_const t _).congr_deriv (by ring), fun t => (hasDerivAt_const t _).congr_deriv (by ring)⟩

/-- A gyrostat: a top with inverse moments `p, q, r` and a rotor `h` along its third axis. -/
structure Gyrostat (p q r h : ℝ) (L₁ L₂ L₃ : ℝ → ℝ) : Prop where
  g1 : ∀ t, HasDerivAt L₁ ((r - q) * L₂ t * L₃ t + h * L₂ t) t
  g2 : ∀ t, HasDerivAt L₂ ((p - r) * L₃ t * L₁ t - h * L₁ t) t
  g3 : ∀ t, HasDerivAt L₃ ((q - p) * L₁ t * L₂ t) t

/-- **The first racket in the field of the second is a gyrostat.** -/
theorem partner_on_axis {s' : ℝ} {L₁ L₂ L₃ : ℝ → ℝ} (h : Gyrostat p q r (l * s') L₁ L₂ L₃) :
    CoupledU p q r p' q' r' l L₁ L₂ L₃ (fun _ => 0) (fun _ => 0) (fun _ => s') :=
  ⟨fun t => (h.g1 t).congr_deriv (by ring), fun t => (h.g2 t).congr_deriv (by ring), h.g3,
    fun t => (hasDerivAt_const t _).congr_deriv (by ring), fun t => (hasDerivAt_const t _).congr_deriv (by ring),
    fun t => (hasDerivAt_const t _).congr_deriv (by ring)⟩

/-- **The gyrostat keeps its energy**, with the rotor term. -/
theorem gyrostat_energy {h : ℝ} {L₁ L₂ L₃ : ℝ → ℝ} (hg : Gyrostat p q r h L₁ L₂ L₃) (t : ℝ) :
    (p * L₁ t ^ 2 + q * L₂ t ^ 2 + r * L₃ t ^ 2) / 2 + h * L₃ t = (p * L₁ 0 ^ 2 + q * L₂ 0 ^ 2 + r * L₃ 0 ^ 2) / 2 + h * L₃ 0 := by
  refine const_of_deriv_zero (f := fun t => (p * L₁ t ^ 2 + q * L₂ t ^ 2 + r * L₃ t ^ 2) / 2 + h * L₃ t) (fun s => ?_) t
  have e1 := ((hg.g1 s).pow 2).const_mul p
  have e2 := ((hg.g2 s).pow 2).const_mul q
  have e3 := ((hg.g3 s).pow 2).const_mul r
  have e4 := (hg.g3 s).const_mul h
  exact ((((e1.add e2).add e3).div_const 2).add e4).congr_deriv (by norm_num <;> ring)

/-- **The gyrostat keeps the size of its spin.** -/
theorem gyrostat_casimir {h : ℝ} {L₁ L₂ L₃ : ℝ → ℝ} (hg : Gyrostat p q r h L₁ L₂ L₃) (t : ℝ) :
    L₁ t ^ 2 + L₂ t ^ 2 + L₃ t ^ 2 = L₁ 0 ^ 2 + L₂ 0 ^ 2 + L₃ 0 ^ 2 := by
  refine const_of_deriv_zero (f := fun t => L₁ t ^ 2 + L₂ t ^ 2 + L₃ t ^ 2) (fun s => ?_) t
  exact ((((hg.g1 s).pow 2).add ((hg.g2 s).pow 2)).add ((hg.g3 s).pow 2)).congr_deriv (by norm_num <;> ring)

/-! ## 2. The linearization at the steady rotations -/

/-- **The equations at the steady rotations, exactly**: linear part plus a part quadratic in the deviations. -/
theorem linearize (s s' u₁ u₂ u₃ v₁ v₂ v₃ : ℝ) :
    (r - q) * u₂ * (s + u₃) + l * (s' + v₃) * u₂ = ((r - q) * s + l * s') * u₂ + ((r - q) * u₃ + l * v₃) * u₂ ∧
    (p - r) * (s + u₃) * u₁ - l * (s' + v₃) * u₁ = ((p - r) * s - l * s') * u₁ + ((p - r) * u₃ - l * v₃) * u₁ ∧
    (q - p) * u₁ * u₂ = 0 * u₃ + (q - p) * u₁ * u₂ ∧
    (r' - q') * v₂ * (s' + v₃) + l * (s + u₃) * v₂ = ((r' - q') * s' + l * s) * v₂ + ((r' - q') * v₃ + l * u₃) * v₂ ∧
    (p' - r') * (s' + v₃) * v₁ - l * (s + u₃) * v₁ = ((p' - r') * s' - l * s) * v₁ + ((p' - r') * v₃ - l * u₃) * v₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ## 3. The linear motion: an ellipse or a growth -/

/-- **`β u² − α v²` is conserved** by `u̇ = α v`, `v̇ = β u`. -/
theorem lin_conserved {α β : ℝ} {u v : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (α * v t) t) (hv : ∀ t, HasDerivAt v (β * u t) t)
    (t : ℝ) : β * u t ^ 2 - α * v t ^ 2 = β * u 0 ^ 2 - α * v 0 ^ 2 := by
  refine const_of_deriv_zero (f := fun t => β * u t ^ 2 - α * v t ^ 2) (fun s => ?_) t
  exact ((((hu s).pow 2).const_mul β).sub (((hv s).pow 2).const_mul α)).congr_deriv (by norm_num <;> ring)

/-- **When `αβ < 0` the linear motion is bounded by its start** (it stays on an ellipse). -/
theorem lin_bounded {α β : ℝ} (hαβ : α * β < 0) {u v : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (α * v t) t)
    (hv : ∀ t, HasDerivAt v (β * u t) t) (t : ℝ) :
    |β| * u t ^ 2 + |α| * v t ^ 2 = |β| * u 0 ^ 2 + |α| * v 0 ^ 2 := by
  have h := lin_conserved hu hv t
  rcases lt_or_gt_of_ne (show α ≠ 0 by rintro rfl; simp at hαβ) with ha | ha
  · have hb : 0 < β := by nlinarith
    rw [abs_of_pos hb, abs_of_neg ha]; linarith
  · have hb : β < 0 := by nlinarith
    rw [abs_of_neg hb, abs_of_pos ha]; linarith

/-- **When `αβ > 0` the linear motion grows without bound**: `(cosh κt, (κ/α) sinh κt)`, `κ = √(αβ)`, is a solution and its first
coordinate is unbounded. -/
theorem lin_grows {α β : ℝ} (hα : α ≠ 0) (hαβ : 0 < α * β) :
    let κ := Real.sqrt (α * β)
    (∀ t, HasDerivAt (fun t => Real.cosh (κ * t)) (α * (κ / α * Real.sinh (κ * t))) t) ∧
      (∀ t, HasDerivAt (fun t => κ / α * Real.sinh (κ * t)) (β * Real.cosh (κ * t)) t) ∧
      ∀ C : ℝ, ∃ t, C < Real.cosh (κ * t) := by
  intro κ
  have hκ : κ * κ = α * β := Real.mul_self_sqrt hαβ.le
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hαβ
  refine ⟨fun t => ?_, fun t => ?_, fun C => ?_⟩
  · have h := ((hasDerivAt_id t).const_mul κ).cosh
    simp only [id_eq, mul_one] at h
    refine h.congr_deriv ?_
    field_simp
  · have h := (((hasDerivAt_id t).const_mul κ).sinh).const_mul (κ / α)
    simp only [id_eq, mul_one] at h
    refine h.congr_deriv ?_
    field_simp; rw [sq, hκ]
  · refine ⟨(2 * |C| + 1) / κ, ?_⟩
    rw [mul_div_cancel₀ _ hκ0.ne', Real.cosh_eq]
    have e1 := Real.add_one_le_exp (2 * |C| + 1)
    have e2 := Real.exp_pos (-(2 * |C| + 1))
    have e3 := le_abs_self C
    linarith

/-! ## 4. The partner stops the flip -/

/-- **Alone, a racket spinning about its middle axis is unstable**: `αβ > 0`, the flip. -/
theorem free_flip_unstable (hqr : q < r) (hrp : r < p) {s : ℝ} (hs : s ≠ 0) :
    0 < ((r - q) * s + 0 * 0) * ((p - r) * s - 0 * 0) := by
  have h1 : 0 < r - q := by linarith
  have h2 : 0 < p - r := by linarith
  have h3 : 0 < s ^ 2 := by positivity
  nlinarith [mul_pos h1 h2]

/-- **The partner stops the flip**: past the threshold `λ s' > (p − r) s` the racket's middle axis is linearly stable. -/
theorem partner_stops_flip (hqr : q < r) {s s' : ℝ} (hs : 0 < s) (hl : 0 ≤ l * s') (hth : (p - r) * s < l * s') :
    ((r - q) * s + l * s') * ((p - r) * s - l * s') < 0 := by
  have h1 : 0 < (r - q) * s + l * s' := by nlinarith
  have h2 : (p - r) * s - l * s' < 0 := by linarith
  nlinarith

/-- **Two rackets stop each other's flip**: each spinning about its middle axis, with both thresholds passed, both
linearizations are bounded. -/
theorem mutual_stop (hqr : q < r) (hqr' : q' < r') {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hl : 0 < l)
    (h1 : (p - r) * s < l * s') (h2 : (p' - r') * s' < l * s) :
    ((r - q) * s + l * s') * ((p - r) * s - l * s') < 0 ∧
      ((r' - q') * s' + l * s) * ((p' - r') * s' - l * s) < 0 :=
  ⟨partner_stops_flip hqr hs (by positivity) h1, partner_stops_flip hqr' hs' (by positivity) h2⟩

end RH.SpinningTop.Qubit
