import Vendor.Whole.Dec24.RapidityFreeze.RapidityFreeze
import Vendor.Whole.Dec28.FreeBoundary.EpochsNotFree

/-!
# The torsion bounce is the rotation row: one half turn of the cell

Tom, 2026-12-29, on `thesis_final` chapter 12 (§12.1.6, §12.1.6a, §12.1.6b): "Bounce and Ricci. Add those two as modules".

The chapter's flat universe has dust `M/a³` and a spin–torsion term `−S/a⁶` (Popławski's Einstein–Cartan model), so with `V = a³`

  `H² = (8πG/3) (M/V − S/V²)`,

and the solution that turns is `V = S/M + 6πG M t²` (`vol`; the constant volume `S/M` is another, `static_solves` in `Metric.lean`). `RH.RapidityFreeze` has the table of cells of size `√Δ`: the boost `tanh`, which freezes
(`frozen_friedmann`), and the rotation `sin`, `H²Δ = y(1 − y)` (`row_rotation`), which was there as an identity with no universe on it. Here:

* `cell`, **`rhoStar_cell`**: the torsion term is a cell size, `Δ = 3S/(8πG M²)`: its critical density `3/(8πGΔ)` is `M²/S`, the density at the turn.
* **`friedmann_torsion`**, **`friedmann_rotation`**: `vol` solves the torsion equation, which is `H² = (8πG/3) ρ (1 − ρ/ρ*)`, one power of
  `1 − ρ/ρ*` where the boost has two.
* `rate_eq`: `H = (3t/2)/(Δ + 9t²/4)`. Only `Δ` is left in it: neither `G` nor the amount of matter.
* `angle`, **`density_eq_sin_sq`**, **`rate_eq_hubble`**: with `cot x = 3t/(2√Δ)` the density is `ρ* sin² x` and the rate is
  `RH.RapidityFreeze.hubble Δ (sin x) (cos x)`. `angle_zero`, `angle_strictAnti`, `angle_atBot`, `angle_atTop`: the angle falls from `π` to `0`
  and is `π/2` at the turn. The whole history is one half turn of the cell, the bounce its quarter turn.
* `scalar`, **`scalar_zero`**, **`scalar_le`**: the scalar curvature `6(H' + 2H²)` is `9/Δ` at the turn and never more. It is a formula here; that it is the
  Ricci scalar of the metric is `metric_scalar` in `Metric.lean`.
* **`cell_spinFluid`**: with the coefficient of Popławski's spin term, `S = 8πG n²/32`, and cold dust `M = m n`, the cell is `Δ = 3/(32 m²)`: Newton's
  constant and the number of particles both drop out.
* `friedmann_shear`: a shear `σ² = Σ²/V²` takes `Σ²/(8πG)` from `S`, so the turn survives while something is left. `Metric.lean`
  joins `Σ²` to the shear rates of the metric, `Σ² = ½ ∑ sᵢ²` (`shear_takes`), and proves Einstein's equations for it (`sheared_einstein`).
* `sheared`, `sheared_freeQuantity`, **`sheared_free_iff`**: for the metric with that volume and shear rates `sᵢ/V`, Turok's free boundary condition
  (`RH.FreeBoundary.SatisfiesFreeBoundary`) at the turn holds exactly when every `sᵢ = 0`. `bounce_free`: the round bounce satisfies it.

**What it teaches.** The tree's two ways out of a singularity are the boost and the rotation of one plane. A boost has no turn in it, and its universe
freezes; a rotation has one, and its universe bounces. The torsion term is the cell. `S` is free in general; with Popławski's coefficient and spin-½ dust of
mass `m` the cell is `√Δ = √(3/32)/m`, about `0.31` of the particle's reduced Compton length, so it is the Planck length at about `0.31` Planck masses.

**Not here.** The torsion term is put in, as in the chapter; nothing derives it from the seven negative modes of `B₂(167)`. Dust only: with radiation
the torsion term is not `ρ²`, and the row is not this one. Popławski's own universe is closed, with an ultrarelativistic fluid; flat dust is the chapter's.
The torsion term is a fluid in Einstein's equations here. Since 2027-01-01 it is derived from the spin of the dust, by the two equations of Einstein and Cartan: `RH.TorsionForms.spin_bounce`, `spin_turns` (`Jan01/TorsionForms`).

**Where it was.** `intake/raw/plans_2026-11-16/turok_letter/claims_3.md`, rows 3.34 (the solution), 3.35 (the free boundary), 3.37 (`R(0) = 24πG M²/S`, which
is `9/Δ`), 3.40 (the spin fluid) and 3.41 (`S_eff = S − Σ²/(3C)`), checked symbolically there; no Lean before this folder.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorsionBounce

open Real Filter Topology RH.RapidityFreeze

variable {G M S Δ : ℝ}

/-! ## 1. The solution -/

/-- The volume `V = a³` of the bounce: `S/M + 6πG M t²`. -/
def vol (G M S t : ℝ) : ℝ := S / M + 6 * π * G * M * t ^ 2

/-- The cell the torsion term stands for: `Δ = 3S/(8πG M²)`. -/
def cell (G M S : ℝ) : ℝ := 3 * S / (8 * π * G * M ^ 2)

/-- The Hubble rate `a'/a = V'/(3V)`. -/
def rate (G M S t : ℝ) : ℝ := deriv (vol G M S) t / (3 * vol G M S t)

theorem vol_pos (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) : 0 < vol G M S t := by
  have := pi_pos
  unfold vol; positivity

theorem cell_pos (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) : 0 < cell G M S := by
  have := pi_pos
  unfold cell; positivity

/-- **The critical density of the cell is the density at the turn**, `M/V(0) = M²/S`. -/
theorem rhoStar_cell (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) : rhoStar G (cell G M S) = M ^ 2 / S ∧ M / vol G M S 0 = M ^ 2 / S := by
  have := pi_pos
  constructor
  · unfold rhoStar cell; field_simp
  · unfold vol; field_simp; ring

theorem hasDerivAt_vol (G M S t : ℝ) : HasDerivAt (vol G M S) (12 * π * G * M * t) t := by
  have h := ((hasDerivAt_pow 2 t).const_mul (6 * π * G * M)).const_add (S / M)
  exact h.congr_deriv (by push_cast; ring)

theorem vol_eq (hG : 0 < G) (hM : 0 < M) (t : ℝ) : vol G M S t = 8 * π * G / 3 * M * (cell G M S + 9 / 4 * t ^ 2) := by
  have := pi_pos
  unfold vol cell; field_simp; ring

/-- **The rate knows only the cell**: `H = (3t/2)/(Δ + 9t²/4)`. -/
theorem rate_eq (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    rate G M S t = 3 / 2 * t / (cell G M S + 9 / 4 * t ^ 2) := by
  have h1 := pi_pos
  have h2 := cell_pos hG hM hS
  have h3 : 0 < cell G M S + 9 / 4 * t ^ 2 := by positivity
  rw [rate, (hasDerivAt_vol G M S t).deriv, vol_eq hG hM]
  field_simp; ring

/-- **`vol` solves the torsion equation** `H² = (8πG/3) (M/V − S/V²)`, dust and a torsion term `−S/a⁶`. -/
theorem friedmann_torsion (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    rate G M S t ^ 2 = 8 * π * G / 3 * (M / vol G M S t - S / vol G M S t ^ 2) := by
  have h1 := pi_pos
  have h2 := vol_pos hG hM hS t
  rw [rate, (hasDerivAt_vol G M S t).deriv]
  have e : 12 * π * G * M * t ^ 2 = 2 * (vol G M S t - S / M) := by unfold vol; ring
  field_simp
  have e' : 12 * π * G * M ^ 2 * t ^ 2 = 2 * (M * vol G M S t - S) := by
    have := congrArg (· * M) e
    field_simp at this
    linear_combination this
  linear_combination 12 * e'

/-- **The rotation row**: the torsion equation is `H² = (8πG/3) ρ (1 − ρ/ρ*)` at the cell's critical density. The boost's,
`RH.RapidityFreeze.frozen_friedmann`, has the factor squared. -/
theorem friedmann_rotation (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    rate G M S t ^ 2 = 8 * π * G / 3 * (M / vol G M S t) * (1 - M / vol G M S t / rhoStar G (cell G M S)) := by
  have h2 := vol_pos hG hM hS t
  rw [friedmann_torsion hG hM hS, (rhoStar_cell hG hM hS).1]
  field_simp

/-! ## 2. The angle -/

/-- The angle of the cell: `cot x = 3t/(2√Δ)`. -/
def angle (Δ t : ℝ) : ℝ := π / 2 - arctan (3 * t / (2 * √Δ))

theorem angle_zero (Δ : ℝ) : angle Δ 0 = π / 2 := by simp [angle]

theorem sin_angle_sq (hΔ : 0 < Δ) (t : ℝ) : sin (angle Δ t) ^ 2 = Δ / (Δ + 9 / 4 * t ^ 2) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ Δ = s ^ 2 := ⟨√Δ, sqrt_pos.2 hΔ, (sq_sqrt hΔ.le).symm⟩
  rw [angle, sin_pi_div_two_sub, cos_sq_arctan, sqrt_sq hs.le]
  field_simp; ring

/-- **The density is `ρ* sin² x`.** -/
theorem density_eq_sin_sq (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    M / vol G M S t = rhoStar G (cell G M S) * sin (angle (cell G M S) t) ^ 2 := by
  have h1 := pi_pos
  have h2 := cell_pos hG hM hS
  have h3 : 0 < cell G M S + 9 / 4 * t ^ 2 := by positivity
  rw [sin_angle_sq h2, vol_eq hG hM, rhoStar]
  field_simp

/-- **The rate is the table's rotation**, `sin x cos x/√Δ`. -/
theorem rate_eq_hubble (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    rate G M S t = hubble (cell G M S) (sin (angle (cell G M S) t)) (cos (angle (cell G M S) t)) := by
  rw [rate_eq hG hM hS]
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, 0 < s ∧ cell G M S = s ^ 2 :=
    ⟨√(cell G M S), sqrt_pos.2 (cell_pos hG hM hS), (sq_sqrt (cell_pos hG hM hS).le).symm⟩
  rw [h, hubble, angle, sin_pi_div_two_sub, cos_pi_div_two_sub, sqrt_sq hs.le, cos_arctan, sin_arctan, div_mul_div_comm, one_mul,
    mul_self_sqrt (by positivity)]
  field_simp; ring

/-- The angle only falls. -/
theorem angle_strictAnti (hΔ : 0 < Δ) : StrictAnti (angle Δ) := by
  have hs : 0 < √Δ := sqrt_pos.2 hΔ
  intro a b hab
  have : 3 * a / (2 * √Δ) < 3 * b / (2 * √Δ) := by gcongr
  have := arctan_strictMono this
  unfold angle; linarith

/-- It starts from a half turn, … -/
theorem angle_atBot (hΔ : 0 < Δ) : Tendsto (angle Δ) atBot (𝓝 π) := by
  have hs : 0 < √Δ := sqrt_pos.2 hΔ
  have h1 : Tendsto (fun t : ℝ => 3 * t / (2 * √Δ)) atBot atBot :=
    ((tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 3)).atBot_div_const (by positivity))
  have h2 := ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).const_sub (π / 2)
  have e : π / 2 - -(π / 2) = π := by ring
  rw [e] at h2
  exact h2

/-- … and ends at none: the whole history is one half turn. -/
theorem angle_atTop (hΔ : 0 < Δ) : Tendsto (angle Δ) atTop (𝓝 0) := by
  have hs : 0 < √Δ := sqrt_pos.2 hΔ
  have h1 : Tendsto (fun t : ℝ => 3 * t / (2 * √Δ)) atTop atTop :=
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_div_const (by positivity))
  have h2 := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).const_sub (π / 2)
  rw [sub_self] at h2
  exact h2

/-! ## 3. The curvature -/

/-- The scalar curvature `6(H' + 2H²)` of the flat universe (the metric's own: `metric_scalar` in `Metric.lean`). -/
def scalar (G M S t : ℝ) : ℝ := 6 * (deriv (rate G M S) t + 2 * rate G M S t ^ 2)

theorem scalar_eq (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    scalar G M S t = (9 * cell G M S + 27 / 4 * t ^ 2) / (cell G M S + 9 / 4 * t ^ 2) ^ 2 := by
  have h2 := cell_pos hG hM hS
  have h3 : 0 < cell G M S + 9 / 4 * t ^ 2 := by positivity
  have e : rate G M S = fun t => 3 / 2 * t / (cell G M S + 9 / 4 * t ^ 2) := funext (rate_eq hG hM hS)
  have h4 : HasDerivAt (fun t => 3 / 2 * t / (cell G M S + 9 / 4 * t ^ 2))
      ((3 / 2 * (cell G M S + 9 / 4 * t ^ 2) - 3 / 2 * t * (9 / 4 * (2 * t))) / (cell G M S + 9 / 4 * t ^ 2) ^ 2) t := by
    have a := (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
    have b := ((hasDerivAt_pow 2 t).const_mul (9 / 4 : ℝ)).const_add (cell G M S)
    exact (a.div b h3.ne').congr_deriv (by simp)
  rw [scalar, e, h4.deriv]
  field_simp; ring

/-- **At the turn the curvature is `9/Δ`.** -/
theorem scalar_zero (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) : scalar G M S 0 = 9 / cell G M S := by
  have h2 := cell_pos hG hM hS
  rw [scalar_eq hG hM hS]; field_simp; ring

/-- **It is never more.** -/
theorem scalar_le (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) : scalar G M S t ≤ 9 / cell G M S := by
  have h2 := cell_pos hG hM hS
  have h3 : 0 < cell G M S + 9 / 4 * t ^ 2 := by positivity
  rw [scalar_eq hG hM hS, div_le_div_iff₀ (by positivity) h2]
  nlinarith [mul_nonneg h2.le (sq_nonneg t), sq_nonneg (t ^ 2)]

/-! ## 4. The spin fluid, and shear -/

/-- **The coefficient of Popławski's spin term**, `S = 8πG n²/32`, with cold dust of `n` particles of mass `m`: the cell is `3/(32 m²)`. -/
theorem cell_spinFluid {m n : ℝ} (hG : 0 < G) (hm : 0 < m) (hn : 0 < n) : cell G (m * n) (8 * π * G * n ^ 2 / 32) = 3 / (32 * m ^ 2) := by
  have := pi_pos
  unfold cell; field_simp

/-- **Shear takes from the torsion term**: the bounce of `S − Σ²/(8πG)` solves the equation with the term `S` and the shear `Σ²/(3V²)`. -/
theorem friedmann_shear {s2 : ℝ} (hG : 0 < G) (hM : 0 < M) (hS : 0 < S - s2 / (8 * π * G)) (t : ℝ) :
    rate G M (S - s2 / (8 * π * G)) t ^ 2 =
      8 * π * G / 3 * (M / vol G M (S - s2 / (8 * π * G)) t - S / vol G M (S - s2 / (8 * π * G)) t ^ 2) +
        s2 / (3 * vol G M (S - s2 / (8 * π * G)) t ^ 2) := by
  have h1 := pi_pos
  have h2 := vol_pos hG hM hS t
  rw [friedmann_torsion hG hM hS]
  field_simp; ring

/-! ## 5. Turok's free boundary at the turn -/

open RH.GravityLaw RH.FreeBoundary

/-- The metric `diag(−1, V^{2/3} e^{2βᵢ})`. -/
def sheared (G M S : ℝ) (β : Fin 3 → ℝ → ℝ) : MetricField 4 := fun x =>
  Matrix.diagonal (Fin.cons (-1) fun i => exp (2 * (log (vol G M S (x 0)) / 3 + β i (x 0))) : Fin 4 → ℝ)

theorem sheared_entry (β : Fin 3 → ℝ → ℝ) (i : Fin 3) (t : ℝ) :
    sheared G M S β (onAxis t) i.succ i.succ = exp (2 * (log (vol G M S t) / 3 + β i t)) := by
  simp [sheared, onAxis]

/-- `K^i_i μ = V'/3 + sᵢ`: the volume's part and the shear's. -/
theorem sheared_freeQuantity (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) {β : Fin 3 → ℝ → ℝ} {s : Fin 3 → ℝ} (h0 : ∀ t, ∑ i, β i t = 0)
    (hβ : ∀ i t, HasDerivAt (β i) (s i / vol G M S t) t) (i : Fin 3) (t : ℝ) :
    freeQuantity (sheared G M S β) i t = 4 * π * G * M * t + s i := by
  have hV := vol_pos hG hM hS t
  have hd : HasDerivAt (fun t => exp (2 * (log (vol G M S t) / 3 + β i t)))
      (exp (2 * (log (vol G M S t) / 3 + β i t)) * (2 * (12 * π * G * M * t / vol G M S t / 3 + s i / vol G M S t))) t :=
    ((((hasDerivAt_vol G M S t).log hV.ne').div_const 3).add (hβ i t)).const_mul 2 |>.exp
  have hvol : volDensity (sheared G M S β) t = vol G M S t := by
    unfold volDensity
    simp only [sheared_entry]
    rw [← exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, h0]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (2 * (((3 : ℕ) : ℝ) * (log (vol G M S t) / 3) + 0)) = log (vol G M S t) + log (vol G M S t) by push_cast; ring, exp_add,
      exp_log hV, sqrt_mul_self hV.le]
  rw [freeQuantity, hvol, mixedK]
  simp only [sheared_entry]
  rw [hd.deriv]
  field_simp; ring

/-- **The turn is a free boundary exactly when there is no shear.** -/
theorem sheared_free_iff (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) {β : Fin 3 → ℝ → ℝ} {s : Fin 3 → ℝ} (h0 : ∀ t, ∑ i, β i t = 0)
    (hβ : ∀ i t, HasDerivAt (β i) (s i / vol G M S t) t) : SatisfiesFreeBoundary (sheared G M S β) ↔ s = 0 := by
  have key : ∀ i, Tendsto (freeQuantity (sheared G M S β) i) (𝓝[>] 0) (𝓝 (s i)) := fun i => by
    have h : Tendsto (fun t : ℝ => 4 * π * G * M * t + s i) (𝓝 0) (𝓝 (4 * π * G * M * 0 + s i)) :=
      (continuous_const.mul continuous_id |>.add continuous_const).tendsto 0
    rw [mul_zero, zero_add] at h
    exact (h.mono_left nhdsWithin_le_nhds).congr fun t => (sheared_freeQuantity hG hM hS h0 hβ i t).symm
  constructor
  · exact fun hF => funext fun i => tendsto_nhds_unique (key i) (hF i)
  · rintro rfl i
    exact key i

/-- **The round bounce satisfies Turok's condition at its turn.** -/
theorem bounce_free (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) : SatisfiesFreeBoundary (sheared G M S fun _ _ => 0) :=
  (sheared_free_iff (s := 0) hG hM hS (by simp) fun i t => by simpa using hasDerivAt_const t (0 : ℝ)).2 rfl

end RH.TorsionBounce

#print axioms RH.TorsionBounce.rhoStar_cell
#print axioms RH.TorsionBounce.friedmann_rotation
#print axioms RH.TorsionBounce.density_eq_sin_sq
#print axioms RH.TorsionBounce.rate_eq_hubble
#print axioms RH.TorsionBounce.angle_atBot
#print axioms RH.TorsionBounce.angle_atTop
#print axioms RH.TorsionBounce.scalar_zero
#print axioms RH.TorsionBounce.scalar_le
#print axioms RH.TorsionBounce.cell_spinFluid
#print axioms RH.TorsionBounce.friedmann_shear
#print axioms RH.TorsionBounce.sheared_free_iff
#print axioms RH.TorsionBounce.bounce_free
