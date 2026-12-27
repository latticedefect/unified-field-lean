import Vendor.Whole.Dec27.DefectClimb.CodeWords
import Vendor.Whole.Dec25.TorusJoins.HoleOrbit
import Vendor.Whole.Dec24.GravityLaw.Evolution.Family

/-!
# A closed path of the billiard is a hole, running it twice is a gluing, and the billiard's angle passes 1

Tom, 2026-12-27: "look at our billards work"; "I want the math lean to fix and are we gettin gthe mas gap".

**What the tree had**, used by name: the hole of a prime runs to a closed path of the billiard (`hole_orbit`, `rung_closes_up`), with its term in the trace formula of the waves (`hole_trace_term`); the weight of a closed path in that formula
(`orbW`, `wtT`); the cycle of 3 is a square (`not_primitive_three`); the least energy of a wave (`heckeWave_im`) and the convergence of sums over the waves (`summable_waves`). From this folder: `off`, `defect`, `climb`, `stays_iff`, `fluxOff`.

**A closed path is a hole.**
* **`path_hole`**: a closed path of length `ℓ` is the hole of spin 1 and mass `cosh (ℓ/2)`: its angle is `ℓ/2` and its defect `2 sinh (ℓ/2)`.
* **`path_weight`**: in the trace formula of the waves a closed path weighs its length over that hole's **defect** when it has the sign `+1`, and over **twice its mass** when it has the sign `−1`.
* **`prime_path`**: for the hole of a prime `p` the mass is the `x` of Pell's equation `x² − 4p(p + 1)² y² = 1`, and the defect is `4(p + 1) y √p`.

**Running it twice is a gluing.**
* `trace_sq`: `tr A² = (tr A)² − 2` for determinant 1. **`path_glued`**: running the path of `p` `2^n` times is `n` steps of the doubling map, and `n` gluings of its hole. `path_leaves`: it never stays bounded.
* **`three_is_glued`**: the path of the hole of 3 is one gluing of a shorter one: `14 ↦ 14² − 2 = 194`.

**The billiard's angle passes 1.** Set the flat wave, of eigenvalue 0 and weight 1, against all the odd waves: `oddHeat t = Σ e^{−t(¼ + r_j²)}`, and take the angle `fluxOff (1 + oddHeat t) (oddHeat t)`, the same function as for the flux of the
gauge theory.
* `odd_gap`: every odd wave has `¼ + r² ≥ 4π²`. **`oddHeat_decay`**: `oddHeat t ≤ e^{−4π²(t − t₀)} oddHeat t₀`.
* **`table_angle`**: the angle is `−½ log (oddHeat t)`, and doubling the time at least doubles it, with no loss. **`table_passes`**: it passes every number.

So for quantum gravity at one point of space the statement that is open for the gauge theory at weak coupling (`TwistHeat.lean`, link 5) is a theorem. The reason is that this table does not grow: its narrowness fixes the least energy once. The gauge
theory's box has to grow as the coupling weakens, and its least energy has to be compared with its side.

**What is not here.** The even waves and the continuous spectrum of the table: the angle is of the odd waves against the flat one only. That the hole's own path, and not only its class, comes back after half the period at 3 (`HoleOrbit.lean`).
Any map between the billiard and the gauge theory: the two share a function and no theorem is carried from one to the other.

**Triviality check.** `path_weight` is `wtT` written with `sinh` and `cosh`; what it says is that the trace formula's weight and the hole's defect are one expression. `table_angle` with weight 1 for the vacuum is `F/(Z − F) = F`. The content of
`table_passes` is `odd_gap`, which the tree had.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open RH.GravityLaw RH.GravityLaw.HoleBilliard RH.GravityLaw.HoleTable RH.GravityLaw.ClassicalLimit RH.GravityLaw.WaveBasis RH.TorusJoins
open RH.DoublingJulia (dbl BoundedOrbit)
open Real

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### 1. A closed path is a hole -/

/-- **A closed path of length `ℓ` as a hole** of spin 1 and mass `cosh (ℓ/2)`. -/
theorem path_hole {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 1 ≤ cosh (ℓ / 2) ∧ off (cosh (ℓ / 2)) 1 = ℓ / 2 ∧ defect (cosh (ℓ / 2)) 1 = 2 * sinh (ℓ / 2) := by
  obtain ⟨h1, h2⟩ := off_of_angle one_pos (by linarith : 0 ≤ ℓ / 2)
  rw [one_mul] at h1 h2
  exact ⟨h1, h2, by rw [defect_eq h1 one_pos, h2]; ring⟩

/-- **The weight of a closed path in the trace formula**: its length over the defect of its hole, or over twice the mass, by its sign. -/
theorem path_weight (q : OrbT × ℕ) :
    (sgnT q.1 (q.2 + 1) = 1 → orbW q = lenT q.1 / defect (cosh (ellO q / 2)) 1) ∧
      (sgnT q.1 (q.2 + 1) = -1 → orbW q = lenT q.1 / (2 * cosh (ellO q / 2))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(path_hole (ellO_pos q).le).2.2, orbW, h, wtT, sinh_eq]; congr 1; ring
  · rw [orbW, h, wtT, cosh_eq]; congr 1; ring

variable {p : ℕ}

theorem cosh_period (hp : p.Prime) : cosh (period hp / 2) = (pellSol hp).x := by
  have h1 : (1 : ℝ) < (pellSol hp).x := by exact_mod_cast (pellSol_prop hp).1
  rw [period_eq_arcosh, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), cosh_arcosh h1.le]

/-- **The path of a prime's hole**: Pell's `x` is the mass, half the period is the angle, and the defect is `4(p + 1) y √p`. -/
theorem prime_path (hp : p.Prime) : off (pellSol hp).x 1 = period hp / 2 ∧ defect (pellSol hp).x 1 = 2 * sinh (period hp / 2) ∧
    2 * sinh (period hp / 2) = 4 * (p + 1) * (pellSol hp).y * √p := by
  obtain ⟨-, h2, h3⟩ := path_hole (period_pos hp).le
  rw [cosh_period hp] at h2 h3
  refine ⟨h2, h3, ?_⟩
  have h4 := exp_half_period hp
  have h5 := cosh_period hp
  rw [cosh_eq] at h5
  rw [sinh_eq]; linarith

/-! ### 2. Running it twice is a gluing -/

theorem trace_sq (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) : (A ^ 2).trace = A.trace ^ 2 - 2 := by
  rw [Matrix.det_fin_two] at h
  simp only [pow_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-2 : ℤ) * h

/-- **Running the path of `p` `2^n` times is `n` gluings of its hole.** -/
theorem path_glued (hp : p.Prime) (n : ℕ) :
    ((((cycleMat hp).val ^ 2 ^ n).trace : ℤ) : ℂ) = dbl^[n] ((2 * ((pellSol hp).x / 1) : ℝ) : ℂ) ∧
      dbl^[n] ((2 * ((pellSol hp).x / 1) : ℝ) : ℂ) = ((2 * cosh (2 ^ n * (period hp / 2)) : ℝ) : ℂ) := by
  have h1 : (1 : ℝ) ≤ (pellSol hp).x := by exact_mod_cast (pellSol_prop hp).1.le
  refine ⟨?_, by rw [climb h1 one_pos, (prime_path hp).1]⟩
  induction n with
  | zero => rw [pow_zero, pow_one, cycleMat_trace]; push_cast; simp
  | succ n ih =>
    rw [RH.DoublingJulia.dbl_iterate_succ, ← ih, pow_succ, pow_mul, trace_sq _ (by rw [Matrix.det_pow, cycleMat_det, one_pow])]
    push_cast; ring

/-- The path of a prime's hole never stays bounded under gluing. -/
theorem path_leaves (hp : p.Prime) : ¬ BoundedOrbit ((2 * ((pellSol hp).x / 1) : ℝ) : ℂ) := by
  have h1 : (1 : ℝ) < (pellSol hp).x := by exact_mod_cast (pellSol_prop hp).1
  rw [stays_iff h1.le one_pos]
  exact h1.ne

/-- **The path of the hole of 3 is one gluing**: it is `δ²`, and the traces are `14` and `14² − 2 = 194`. -/
theorem three_is_glued : cycle Nat.prime_three = delta ^ 2 ∧ deltaMat.val.trace = 14 ∧ (cycleMat Nat.prime_three).val.trace = 194 ∧
    dbl (deltaMat.val.trace : ℂ) = ((cycleMat Nat.prime_three).val.trace : ℂ) := by
  obtain ⟨h1, -, -, h2, -⟩ := not_primitive_three
  have h3 : (cycleMat Nat.prime_three).val.trace = 194 := by rw [cycleMat_trace, pell_three.1]; norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rw [h2, h3, dbl]; norm_num

/-! ### 3. The billiard's angle passes 1 -/

section Table

variable {b : HilbertBasis ℕ ℂ RH.BilliardBound.H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}

/-- **The odd waves lie at least `4π²` above the flat one.** -/
theorem odd_gap (hb : IsWaveBasis b ψ s lam) (j : ℕ) : 4 * π ^ 2 ≤ 1 / 4 + (s j).im ^ 2 := by
  have := (RH.GravityLaw.Evolution.heckeWave_im (hb j).wave).2; linarith

/-- The heat of the odd waves at the time `t`. -/
def oddHeat (s : ℕ → ℂ) (t : ℝ) : ℝ := ∑' j, exp (-(t * (1 / 4 + (s j).im ^ 2)))

theorem oddHeat_summable (hb : IsWaveBasis b ψ s lam) {t : ℝ} (ht : 0 < t) : Summable fun j => exp (-(t * (1 / 4 + (s j).im ^ 2))) := by
  have h := summable_waves hb (p := 3) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun j => ?_) (h.mul_left (exp (3 + 9 / (4 * t))))
  have hx := abs_nonneg (s j).im
  have hy : 0 < 1 + |(s j).im| := by linarith
  rw [Real.rpow_neg hy.le, ← Real.exp_log (Real.rpow_pos_of_pos hy 3), Real.log_rpow hy, ← exp_neg, ← exp_add, exp_le_exp, ← sq_abs (s j).im]
  have h1 := Real.log_le_sub_one_of_pos hy
  have h2 : 9 / (4 * t) * (4 * t) = 9 := by field_simp
  have h3 : 0 ≤ 9 / (4 * t) - 3 * |(s j).im| + t * |(s j).im| ^ 2 := by
    have : 9 / (4 * t) - 3 * |(s j).im| + t * |(s j).im| ^ 2 = t * (|(s j).im| - 3 / (2 * t)) ^ 2 := by field_simp; ring
    rw [this]; positivity
  nlinarith

theorem oddHeat_pos (hb : IsWaveBasis b ψ s lam) {t : ℝ} (ht : 0 < t) : 0 < oddHeat s t :=
  (oddHeat_summable hb ht).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

/-- **The odd waves die at the rate `4π²` at least.** -/
theorem oddHeat_decay (hb : IsWaveBasis b ψ s lam) {t₀ t : ℝ} (h0 : 0 < t₀) (h : t₀ ≤ t) : oddHeat s t ≤ exp (-(4 * π ^ 2 * (t - t₀))) * oddHeat s t₀ := by
  unfold oddHeat
  rw [← tsum_mul_left]
  refine (oddHeat_summable hb (h0.trans_le h)).tsum_le_tsum (fun j => ?_) ((oddHeat_summable hb h0).mul_left _)
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (odd_gap hb j) (sub_nonneg.2 h)]

theorem oddHeat_double (hb : IsWaveBasis b ψ s lam) {t : ℝ} (ht : 0 < t) : oddHeat s (2 * t) ≤ oddHeat s t ^ 2 :=
  RH.OneBox.hasSum_sq_le (fun _ => (exp_pos _).le) (oddHeat_summable hb ht).hasSum
    ((oddHeat_summable hb (by linarith : 0 < 2 * t)).hasSum.congr_fun fun j => by
      show exp _ ^ 2 = exp _; rw [← exp_nat_mul]; congr 1; push_cast; ring)

/-- **The billiard's angle**: the flat wave against the odd ones. It is `−½ log (oddHeat t)`, and doubling the time at least doubles it. -/
theorem table_angle (hb : IsWaveBasis b ψ s lam) {t : ℝ} (ht : 0 < t) (h1 : oddHeat s t ≤ 1) :
    fluxOff (1 + oddHeat s t) (oddHeat s t) = -Real.log (oddHeat s t) / 2 ∧
      2 * fluxOff (1 + oddHeat s t) (oddHeat s t) ≤ fluxOff (1 + oddHeat s (2 * t)) (oddHeat s (2 * t)) := by
  have key : ∀ {F : ℝ}, 0 < F → F ≤ 1 → fluxOff (1 + F) F = -Real.log F / 2 := fun {F} h0 hF => by
    have h2 := (fluxOff_eq h0 (by linarith : 2 * F ≤ 1 + F)).1
    rw [add_sub_cancel_right, div_one] at h2
    have h3 := congrArg Real.log h2
    rw [Real.log_exp] at h3
    linarith
  have p1 := oddHeat_pos hb ht
  have p2 := oddHeat_pos hb (by linarith : 0 < 2 * t)
  have h3 := oddHeat_double hb ht
  refine ⟨key p1 h1, ?_⟩
  rw [key p1 h1, key p2 (h3.trans (pow_le_one₀ p1.le h1))]
  have h4 := Real.log_le_log p2 h3
  rw [Real.log_pow] at h4
  push_cast at h4; linarith

/-- **It passes every number**: for quantum gravity at one point of space the angle is as large as one likes from some time on, with no hypothesis. -/
theorem table_passes (hb : IsWaveBasis b ψ s lam) (X : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → X ≤ fluxOff (1 + oddHeat s t) (oddHeat s t) := by
  have c0 := oddHeat_pos hb one_pos
  set A := oddHeat s 1 with hA
  have hpi : 0 < 4 * π ^ 2 := by positivity
  refine ⟨1 + (2 * |X| + |Real.log A|) / (4 * π ^ 2), by positivity, fun t ht => ?_⟩
  have h2 : 2 * |X| + |Real.log A| ≤ 4 * π ^ 2 * (t - 1) := by
    have := mul_le_mul_of_nonneg_left (by linarith : (2 * |X| + |Real.log A|) / (4 * π ^ 2) ≤ t - 1) hpi.le
    rwa [mul_div_cancel₀ _ hpi.ne'] at this
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (2 * |X| + |Real.log A|) / (4 * π ^ 2) := by positivity
    linarith
  have p1 := oddHeat_pos hb (by linarith : 0 < t)
  have h3 := Real.log_le_log p1 (oddHeat_decay hb one_pos ht1)
  rw [Real.log_mul (exp_pos _).ne' c0.ne', Real.log_exp] at h3
  have h4 := le_abs_self (Real.log A)
  have h5 := le_abs_self X
  have h6 := abs_nonneg X
  have h7 : Real.log (oddHeat s t) ≤ 0 := by linarith
  have h8 : oddHeat s t ≤ 1 := by
    rw [← Real.exp_log p1]; exact Real.exp_le_one_iff.2 h7
  rw [(table_angle hb (by linarith) h8).1]
  linarith

end Table

end RH.DefectClimb

end
