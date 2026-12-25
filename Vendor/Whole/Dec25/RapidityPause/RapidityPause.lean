import Vendor.Whole.Dec24.RapidityFreeze.RapidityFreeze
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Vacuum

/-!
# A pause of the note's closed universe that lasts forever: `³R = 2/Δ`, `β = +1, +1` and `−1` on the longest axis

Tom, 2026-12-25, passing on a message of the author of the note of `RH.RapidityFreeze`: "check that". The message: in the 3+1 theory
of the note a closed vacuum universe (Bianchi IX) moves in longer and longer pauses; "A pause can last forever only if 3R = 2/Δ, with
β = +1 on the two shorter axes and -1 on the longest"; 8000 random universes ended there, numerically; and "the algebra behind it",
two inequalities for `0 < a₁ ≤ a₂ ≤ a₃`, which the author asks to have checked in Lean.

**1. The two inequalities**: `shortest_push`, `middle_push`, as written in the message. They are one inequality, `push_poly_pos`: with
`x, y, z` the squares and `x ≤ y`, the expression is `(z − (y − x))² + 4x(y − x)`. `longest_push_neg_iff`: the third expression, the one
of the longest axis, has both signs, and is negative exactly for `a₃² > (a₁² + a₂² + 2√(a₁⁴ − a₁²a₂² + a₂⁴))/3`.

**2. What they are.** The record has the potential `wallPot` and the force `wallForce` of Einstein's equations for vacuum Bianchi IX
(`GravityLaw/BianchiNine/Vacuum.lean`, `bianchiNine_gauge_isVacuum_iff`). The curvature of the slice is `sliceR = −wallPot/V²`
(`sliceR_gauss`: Einstein's constraint), and the author's expression over `4a₁²a₂²a₃²` is `push b i = (2 wallForce b i − wallPot b)/(2V²)`
(`push_eq`), that is `½(³R + ∂³R/∂ log aᵢ)` (`sliceR_deriv`). **`push_pos`**: an axis that is not longer than both others is pushed
towards `β = +1`. `push_sum`: the three pushes add to `³R/2`.

**3. The ends.** `frozen_end`: three velocities `±1`, none against its push, and the note's constraint `tr β² − (tr β)² = Δ ³R` give the
author's end, with the longest axis strictly the longest. `frozen_end_exists`: there is one for every `Δ`, at `a₁² = a₂² = Δ/2`, `a₃² = Δ`.

**4. The motion.** `Motion`: the lengths move at the rates (9) of the note (`RH.RapidityFreeze.rates`), the momenta `V kᵢ` are pushed by
`push` and the kinetic term, and the constraint holds. `Motion.hamilton`: the second equation is Hamilton's for `ham`, the note's
kinetic Hamiltonian (8) less the curvature, `V (kinetic − ³R/16πG)`. `push_einstein`: with the rapidities in place of the velocities
the force is `wallForce/V²`, Einstein's.

**5. `pause_forever`, the author's statement.** On every solution of `Motion` whose three lengths settle to positive limits: `³R = 2/Δ` at
the limit, one axis is strictly the longest and its velocity tends to `−1`, the velocities of the other two tend to `+1`. That the
velocities freeze is not assumed: `Motion.pairRate_tendsto` proves that the rates tend to zero when the lengths settle, and
`Motion.vel_up`, `Motion.vel_down` that each velocity then runs to the sign of its push.

Not here. That every closed universe settles: the author's 8000 runs, numerical. That a solution of `Motion` that settles exists for all
times. `Motion` is derived here from (8) and the curvature; the equation for the momenta was not compared with the author's text.

Searched 2026-12-25, whole folder with `--no-ignore --hidden`: `bianchi`, `mixmaster`, `hartnoll`, `kasner`, `bkl`, `belinski`, `freez`,
`rapidity`, `pause`, `2/Δ`, `barbalat`, the polynomial `3 * _ ^ 4`, and scalar curvature names in `Vendor/Whole`. Used by name:
`wallPot`, `wallForce`, `IsMixmaster`, `dewitt`, `kinetic`, `pairRate`, `rates`, `trace_abs_le`, `tanh_hasDerivAt`, `tendsto_tanh_atTop'`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RapidityPause

open Real Filter Set
open RH.GravityLaw.BianchiNine (wallPot wallForce wallPot_eq IsMixmaster exp_four)
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open RH.GravityLaw.BianchiTwo (tendsto_tanh_atTop')
open RH.RapidityFreeze (kinetic pairRate rates rates_pair tanh_hasDerivAt one_sub_tanh_sq)
open scoped BigOperators Topology

/-! ## 1. The two inequalities -/

/-- An axis that is not longer than one of the other two: `(y − z)² + 2x(y + z) − 3x² = (z − (y − x))² + 4x(y − x) > 0`. -/
theorem push_poly_pos {x y z : ℝ} (hx : 0 < x) (hz : 0 < z) (hxy : x ≤ y) :
    0 < (y - z) ^ 2 + 2 * x * (y + z) - 3 * x ^ 2 := by
  have e : (y - z) ^ 2 + 2 * x * (y + z) - 3 * x ^ 2 = (z - (y - x)) ^ 2 + 4 * x * (y - x) := by ring
  rw [e]
  rcases hxy.eq_or_lt with h | h
  · subst h
    have : 0 < z ^ 2 := by positivity
    simpa using this
  · have : 0 < 4 * x * (y - x) := mul_pos (by linarith) (sub_pos.2 h)
    positivity

/-- **The author's first inequality** (the shortest axis). -/
theorem shortest_push {a₁ a₂ a₃ : ℝ} (h1 : 0 < a₁) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) :
    0 < (a₂ ^ 2 - a₃ ^ 2) ^ 2 + 2 * a₁ ^ 2 * (a₂ ^ 2 + a₃ ^ 2) - 3 * a₁ ^ 4 := by
  have h3 : 0 < a₃ := by linarith
  have h := push_poly_pos (x := a₁ ^ 2) (y := a₂ ^ 2) (z := a₃ ^ 2) (by positivity) (by positivity) (by gcongr)
  linarith [h, (by ring : (a₁ ^ 2) ^ 2 = a₁ ^ 4)]

/-- **The author's second inequality** (the middle axis). -/
theorem middle_push {a₁ a₂ a₃ : ℝ} (h1 : 0 < a₁) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) :
    0 < (a₁ ^ 2 - a₃ ^ 2) ^ 2 + 2 * a₂ ^ 2 * (a₁ ^ 2 + a₃ ^ 2) - 3 * a₂ ^ 4 := by
  have h2 : 0 < a₂ := by linarith
  have h := push_poly_pos (x := a₂ ^ 2) (y := a₃ ^ 2) (z := a₁ ^ 2) (by positivity) (by positivity) (by gcongr)
  linarith [h, (by ring : (a₂ ^ 2) ^ 2 = a₂ ^ 4), (by ring : (a₃ ^ 2 - a₁ ^ 2) ^ 2 = (a₁ ^ 2 - a₃ ^ 2) ^ 2)]

/-- **The third expression has no fixed sign**; it is negative exactly when the longest axis is long enough:
`a₃² > (a₁² + a₂² + 2√(a₁⁴ − a₁²a₂² + a₂⁴))/3`. Here `x, y, z` are the squares. -/
theorem longest_push_neg_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x - y) ^ 2 + 2 * z * (x + y) - 3 * z ^ 2 < 0 ↔ (x + y + 2 * √(x ^ 2 - x * y + y ^ 2)) / 3 < z := by
  have hD : 0 ≤ x ^ 2 - x * y + y ^ 2 := by nlinarith [sq_nonneg (x - y), mul_pos hx hy]
  set s := √(x ^ 2 - x * y + y ^ 2) with hs
  have hs2 : s ^ 2 = x ^ 2 - x * y + y ^ 2 := sq_sqrt hD
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have e : (x - y) ^ 2 + 2 * z * (x + y) - 3 * z ^ 2 = -(1 / 3) * ((3 * z - (x + y)) ^ 2 - (2 * s) ^ 2) := by
    rw [mul_pow, hs2]; ring
  -- the other root is not positive
  have hroot : x + y ≤ 2 * s := le_of_sq_le_sq (by rw [mul_pow, hs2]; nlinarith [sq_nonneg (x - y)]) (by linarith)
  rw [e]
  constructor
  · intro h
    have h1 : (2 * s) ^ 2 < (3 * z - (x + y)) ^ 2 := by linarith
    by_contra hn
    have h2 : 3 * z - (x + y) ≤ 2 * s := by linarith [not_lt.1 hn]
    have h3 : -(2 * s) ≤ 3 * z - (x + y) := by linarith
    have := sq_le_sq' h3 h2
    linarith
  · intro h
    have h1 : 2 * s < 3 * z - (x + y) := by linarith
    have := pow_lt_pow_left₀ h1 (by linarith) (two_ne_zero)
    linarith

/-! ## 2. The curvature of the slice and its push -/

/-- The scalar curvature `³R` of the Bianchi IX slice with scale factors `e^(bᵢ)`: `−wallPot b / V²`. -/
def sliceR (b : Fin 3 → ℝ) : ℝ := -(wallPot b * exp (-(2 * (b 0 + b 1 + b 2))))

/-- The push on the rapidity of the `i`-th axis: `(2 wallForce b i − wallPot b)/(2V²)`, that is `½(³R + ∂³R/∂bᵢ)`. -/
def push (b : Fin 3 → ℝ) (i : Fin 3) : ℝ := (2 * wallForce b i - wallPot b) / 2 * exp (-(2 * (b 0 + b 1 + b 2)))

theorem wallPot_rot (b : Fin 3 → ℝ) (i : Fin 3) : wallPot b =
    1 / 2 * (exp (2 * b i) ^ 2 + exp (2 * b (i + 1)) ^ 2 + exp (2 * b (i + 2)) ^ 2) -
      (exp (2 * b i) * exp (2 * b (i + 1)) + exp (2 * b (i + 1)) * exp (2 * b (i + 2)) +
        exp (2 * b (i + 2)) * exp (2 * b i)) := by
  rw [wallPot_eq]
  fin_cases i <;> simp <;> ring

theorem dewitt_rot (v : Fin 3 → ℝ) (i : Fin 3) :
    dewitt v = -2 * (v i * v (i + 1) + v (i + 1) * v (i + 2) + v (i + 2) * v i) := by
  rw [dewitt_eq]
  fin_cases i <;> simp <;> ring

theorem pairRate_rot (v : Fin 3 → ℝ) (i : Fin 3) : pairRate v i = (1 - v i ^ 2) * (v (i + 1) + v (i + 2)) := by
  fin_cases i
  · rfl
  · exact congrArg _ (add_comm (v 0) (v 2))
  · rfl

/-- **The author's expression is the push**, up to the positive factor `4 a₁²a₂²a₃²`. -/
theorem push_eq (b : Fin 3 → ℝ) (i : Fin 3) :
    push b i = ((exp (2 * b (i + 1)) - exp (2 * b (i + 2))) ^ 2 +
      2 * exp (2 * b i) * (exp (2 * b (i + 1)) + exp (2 * b (i + 2))) - 3 * exp (2 * b i) ^ 2) / 4 *
        exp (-(2 * (b 0 + b 1 + b 2))) := by
  rw [push, wallPot_rot b i, wallForce, exp_four]
  ring

/-- **An axis that is not longer than both others is pushed towards `β = +1`.** -/
theorem push_pos {b : Fin 3 → ℝ} {i j : Fin 3} (hij : j ≠ i) (h : b i ≤ b j) : 0 < push b i := by
  rw [push_eq]
  have he : exp (2 * b i) ≤ exp (2 * b j) := exp_le_exp.2 (by linarith)
  have key : 0 < (exp (2 * b (i + 1)) - exp (2 * b (i + 2))) ^ 2 +
      2 * exp (2 * b i) * (exp (2 * b (i + 1)) + exp (2 * b (i + 2))) - 3 * exp (2 * b i) ^ 2 := by
    have hj : j = i + 1 ∨ j = i + 2 := by clear h he; revert i j; decide
    rcases hj with rfl | rfl
    · exact push_poly_pos (exp_pos _) (exp_pos _) he
    · have := push_poly_pos (z := exp (2 * b (i + 1))) (exp_pos (2 * b i)) (exp_pos _) he
      linarith [this, (by ring : (exp (2 * b (i + 2)) - exp (2 * b (i + 1))) ^ 2 =
        (exp (2 * b (i + 1)) - exp (2 * b (i + 2))) ^ 2)]
  positivity

/-- The three pushes add to half the curvature. -/
theorem push_sum (b : Fin 3 → ℝ) (i : Fin 3) : push b i + push b (i + 1) + push b (i + 2) = sliceR b / 2 := by
  have h3 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have h4 : i + 1 + 2 = i := by fin_cases i <;> rfl
  have h5 : i + 2 + 1 = i := by fin_cases i <;> rfl
  have h6 : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
  rw [push_eq, push_eq, push_eq, sliceR, wallPot_rot b i, h3, h4, h5, h6]
  ring

theorem continuous_wallPot : Continuous wallPot := by
  unfold wallPot
  fun_prop

theorem continuous_sliceR : Continuous sliceR := by
  have := continuous_wallPot
  unfold sliceR
  fun_prop

theorem continuous_push (i : Fin 3) : Continuous fun b => push b i := by
  have := continuous_wallPot
  unfold push wallForce
  fun_prop

/-- `sliceR` is what Einstein's constraint says it is: on a vacuum Bianchi IX solution of the record, with `kᵢ = bᵢ'/V` in proper
time, `³R = tr k² − (tr k)²`. -/
theorem sliceR_gauss {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (h : IsMixmaster b I) {t : ℝ} (ht : t ∈ I) :
    sliceR (fun i => b i t) = dewitt fun i => deriv (b i) t * exp (-(b 0 t + b 1 t + b 2 t)) := by
  have h1 := (h t ht).1
  have e : exp (-(2 * (b 0 t + b 1 t + b 2 t))) = exp (-(b 0 t + b 1 t + b 2 t)) ^ 2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [dewitt_eq] at h1 ⊢
  rw [sliceR, e]
  linear_combination (-(exp (-(b 0 t + b 1 t + b 2 t)) ^ 2)) * h1

/-- With the rapidities themselves in place of the velocities the motion below is Einstein's: on the constraint the push and the
kinetic term add to `wallForce/V²`, the force of the record's mixmaster system. -/
theorem push_einstein {b k : Fin 3 → ℝ} (h : dewitt k = sliceR b) (i : Fin 3) :
    push b i + (∑ m, k m * (k (m + 1) + k (m + 2))) / 2 = wallForce b i * exp (-(2 * (b 0 + b 1 + b 2))) := by
  have e : ∑ m, k m * (k (m + 1) + k (m + 2)) = -dewitt k := by
    rw [dewitt_eq, Fin.sum_univ_three]
    simp
    ring
  rw [e, h, push, sliceR]
  ring

/-! ## 3. The pauses: the algebra -/

/-- **The frozen end.** All three velocities are `±1`, each has the sign of its push (or the push is zero), and the note's
constraint `tr β² − (tr β)² = Δ ³R` holds. Then `³R = 2/Δ`, one axis is strictly the longest, it has `β = −1`, and the two shorter
ones have `β = +1`. -/
theorem frozen_end {Δ : ℝ} (hΔ : 0 < Δ) {b β : Fin 3 → ℝ} (h1 : ∀ i, β i = 1 ∨ β i = -1) (hs : ∀ i, 0 ≤ β i * push b i)
    (hC : dewitt β = Δ * sliceR b) :
    sliceR b = 2 / Δ ∧ ∃ l, β l = -1 ∧ ∀ j, j ≠ l → β j = 1 ∧ b j < b l := by
  obtain ⟨l, hl⟩ := Finite.exists_max b
  have hp : ∀ j, j ≠ l → β j = 1 := fun j hj => by
    have h2 := push_pos (b := b) hj.symm (hl j)
    rcases h1 j with h | h
    · exact h
    · have := hs j; rw [h] at this; linarith
  have n1 : l + 1 ≠ l := by fin_cases l <;> decide
  have n2 : l + 2 ≠ l := by fin_cases l <;> decide
  have hsum := push_sum b l
  have p1 := push_pos (b := b) n1.symm (hl (l + 1))
  have p2 := push_pos (b := b) n2.symm (hl (l + 2))
  rw [dewitt_rot β l, hp _ n1, hp _ n2] at hC
  have hm : β l = -1 := by
    rcases h1 l with h | h
    · exfalso
      rw [h] at hC
      have h2 := hs l
      rw [h] at h2
      have hR : 0 < sliceR b := by linarith
      have := mul_pos hΔ hR
      linarith
    · exact h
  rw [hm] at hC
  refine ⟨by rw [eq_div_iff hΔ.ne']; linarith, l, hm, fun j hj => ⟨hp j hj, lt_of_le_of_ne (hl j) fun he => ?_⟩⟩
  have h2 := push_pos (b := b) (i := l) hj he.ge
  have h3 := hs l
  rw [hm] at h3
  linarith

/-- **Such ends exist for every cell**: `a₁² = a₂² = Δ/2`, `a₃² = Δ`. -/
theorem frozen_end_exists {Δ : ℝ} (hΔ : 0 < Δ) : ∃ b : Fin 3 → ℝ,
    sliceR b = 2 / Δ ∧ 0 < push b 0 ∧ 0 < push b 1 ∧ push b 2 < 0 ∧ dewitt ![1, 1, -1] = Δ * sliceR b := by
  set s := log (Δ / 2) / 2 with hs
  set u := log Δ / 2 with hu
  have e0 : exp (2 * s) = Δ / 2 := by rw [hs, mul_div_cancel₀ _ (two_ne_zero), exp_log (by positivity)]
  have e2 : exp (2 * u) = Δ := by rw [hu, mul_div_cancel₀ _ (two_ne_zero), exp_log hΔ]
  have hsu : s ≤ u := by
    have : exp (2 * s) ≤ exp (2 * u) := by rw [e0, e2]; linarith
    linarith [exp_le_exp.1 this]
  have eV : exp (-(2 * (s + s + u))) = 4 / Δ ^ 3 := by
    rw [exp_neg, show 2 * (s + s + u) = 2 * s + 2 * s + 2 * u by ring, exp_add, exp_add, e0, e2]
    field_simp; norm_num
  have hR : sliceR ![s, s, u] = 2 / Δ := by
    rw [sliceR, wallPot_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [e0, e2, eV]
    field_simp; ring
  refine ⟨![s, s, u], hR, push_pos (j := 2) (by decide) (by simpa using hsu), push_pos (j := 2) (by decide) (by simpa using hsu), ?_, ?_⟩
  · rw [push_eq]
    have h3 : (2 : Fin 3) + 1 = 0 := rfl
    have h4 : (2 : Fin 3) + 2 = 1 := rfl
    rw [h3, h4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [e0, e2, eV]
    have : 0 < Δ ^ 2 * (4 / Δ ^ 3) := by positivity
    nlinarith [this]
  · rw [hR, dewitt_eq]
    simp
    field_simp

/-! ## 4. The motion -/

/-- The volume `a₁a₂a₃`. -/
def vol (b : Fin 3 → ℝ) : ℝ := exp (b 0 + b 1 + b 2)

/-- The velocities `β = tanh(√Δ k)` of the note. -/
def vel (Δ : ℝ) (k : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => tanh (√Δ * k i)

/-- The Hamiltonian: the note's kinetic part (8) and the curvature of the slice, on the volume. -/
def ham (G Δ : ℝ) (b k : Fin 3 → ℝ) : ℝ := vol b * (kinetic G Δ k - sliceR b / (16 * π * G))

/-- **The note's motion on vacuum Bianchi IX.** `len`: the lengths move at the rates (9) of the note. `mom`: the momenta
`V kᵢ` are pushed by the curvature and by the kinetic term (`Motion.hamilton`: Hamilton's equations of `ham`). `con`: the constraint. -/
structure Motion (Δ : ℝ) (b k : Fin 3 → ℝ → ℝ) : Prop where
  len : ∀ t, 0 < t → ∀ i, HasDerivAt (b i) (rates (vel Δ fun m => k m t) i / √Δ) t
  mom : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => vol (fun m => b m s) * k i s)
    (vol (fun m => b m t) *
      (push (fun m => b m t) i + (∑ m, k m t * pairRate (vel Δ fun m => k m t) m) / (2 * √Δ))) t
  con : ∀ t, 0 < t → dewitt (vel Δ fun m => k m t) = Δ * sliceR fun m => b m t

theorem sum_rot (b : Fin 3 → ℝ) (i : Fin 3) : b 0 + b 1 + b 2 = b i + b (i + 1) + b (i + 2) := by
  fin_cases i <;> simp <;> ring

theorem rates_rot (β : Fin 3 → ℝ) (i : Fin 3) : rates β (i + 1) + rates β (i + 2) = pairRate β i := by
  obtain ⟨h0, h1, h2⟩ := rates_pair β
  fin_cases i
  · exact h0
  · exact (add_comm _ _).trans h1
  · exact h2

/-- **The curvature's own derivative**: `∂³R/∂bᵢ = 2 wallForce b i / V²`, so `push b i = ½(³R + ∂³R/∂bᵢ)`. -/
theorem sliceR_deriv (b : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s => sliceR (Function.update b i s)) (2 * wallForce b i * exp (-(2 * (b 0 + b 1 + b 2)))) (b i) := by
  have n1 : i + 1 ≠ i := by fin_cases i <;> decide
  have n2 : i + 2 ≠ i := by fin_cases i <;> decide
  have e : (fun s => sliceR (Function.update b i s)) = fun s =>
      -((1 / 2 * (exp (2 * s) ^ 2 + exp (2 * b (i + 1)) ^ 2 + exp (2 * b (i + 2)) ^ 2) -
        (exp (2 * s) * exp (2 * b (i + 1)) + exp (2 * b (i + 1)) * exp (2 * b (i + 2)) +
          exp (2 * b (i + 2)) * exp (2 * s))) * exp (-(2 * (s + b (i + 1) + b (i + 2))))) := by
    funext s
    rw [sliceR, wallPot_rot _ i, sum_rot _ i]
    simp only [Function.update_self, Function.update_of_ne n1, Function.update_of_ne n2]
  rw [e]
  have l1 : HasDerivAt (fun s : ℝ => 2 * s) 2 (b i) := by simpa using (hasDerivAt_id (b i)).const_mul 2
  have hx := l1.exp
  have l2 : HasDerivAt (fun s : ℝ => -(2 * (s + b (i + 1) + b (i + 2)))) (-2) (b i) := by
    exact ((((hasDerivAt_id (b i)).add_const (b (i + 1))).add_const (b (i + 2))).const_mul 2).neg.congr_deriv (by norm_num)
  have hE := l2.exp
  have hP := ((((hx.pow 2).add_const (exp (2 * b (i + 1)) ^ 2)).add_const (exp (2 * b (i + 2)) ^ 2)).const_mul (1 / 2)).sub
    (((hx.mul_const (exp (2 * b (i + 1)))).add_const (exp (2 * b (i + 1)) * exp (2 * b (i + 2)))).add
      (hx.const_mul (exp (2 * b (i + 2)))))
  refine (hP.mul hE).neg.congr_deriv ?_
  rw [sum_rot b i, wallForce, exp_four]
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
  push_cast
  ring

/-- The kinetic part along a change of the volume at fixed momenta. -/
theorem kinetic_scale_deriv {G Δ : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) (k : Fin 3 → ℝ) (x : ℝ) :
    HasDerivAt (fun s => kinetic G Δ fun m => k m * exp (x - s)) ((∑ m, k m * pairRate (vel Δ k) m) / (8 * π * G * √Δ)) x := by
  have hπ := pi_pos
  have hu : HasDerivAt (fun s : ℝ => exp (x - s)) (-1) x := by
    have := ((hasDerivAt_id x).const_sub x).exp
    simpa using this
  have hT : ∀ m, HasDerivAt (fun s => tanh (√Δ * (k m * exp (x - s)))) (-((1 - tanh (√Δ * k m) ^ 2) * (√Δ * k m))) x := fun m => by
    have h1 : HasDerivAt (fun s => √Δ * (k m * exp (x - s))) (√Δ * (k m * -1)) x := (hu.const_mul (k m)).const_mul √Δ
    have h2 := (tanh_hasDerivAt (√Δ * (k m * exp (x - x)))).comp x h1
    simp only [sub_self, exp_zero, mul_one] at h2
    exact h2.congr_deriv (by ring)
  have e : (fun s => kinetic G Δ fun m => k m * exp (x - s)) = fun s =>
      -2 * (tanh (√Δ * (k 0 * exp (x - s))) * tanh (√Δ * (k 1 * exp (x - s))) +
        tanh (√Δ * (k 1 * exp (x - s))) * tanh (√Δ * (k 2 * exp (x - s))) +
          tanh (√Δ * (k 2 * exp (x - s))) * tanh (√Δ * (k 0 * exp (x - s)))) / (16 * π * G * Δ) := by
    funext s
    rw [RH.RapidityFreeze.kinetic_eq_dewitt, dewitt_eq]
  rw [e]
  refine ((((((hT 0).mul (hT 1)).add ((hT 1).mul (hT 2))).add ((hT 2).mul (hT 0))).const_mul (-2)).div_const
    (16 * π * G * Δ)).congr_deriv ?_
  simp only [sub_self, exp_zero, mul_one]
  rw [Fin.sum_univ_three]
  simp only [pairRate, vel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  obtain ⟨s, hs, hsΔ⟩ : ∃ s : ℝ, 0 < s ∧ √Δ = s := ⟨_, sqrt_pos.2 hΔ, rfl⟩
  have hΔ' : Δ = s ^ 2 := by rw [← hsΔ, sq_sqrt hΔ.le]
  rw [hsΔ, hΔ']
  field_simp
  ring

/-- **`mom` is Hamilton's equation of `ham`.** The momentum of `bᵢ` is `pᵢ = −V(kⱼ + kₗ)/(8πG)`. At fixed momenta the rapidities
scale as `1/V`. The derivative of `ham` in `bᵢ` at fixed momenta is `D`, and `pᵢ' = −D`. -/
theorem Motion.hamilton {G Δ : ℝ} (hG : 0 < G) (hΔ : 0 < Δ) {b k : Fin 3 → ℝ → ℝ} (h : Motion Δ b k) {t : ℝ} (ht : 0 < t)
    (i : Fin 3) : ∃ D,
    HasDerivAt (fun s => ham G Δ (Function.update (fun m => b m t) i s) fun m => k m t * exp (b i t - s)) D (b i t) ∧
      HasDerivAt (fun s => -(vol (fun m => b m s) * (k (i + 1) s + k (i + 2) s)) / (8 * π * G)) (-D) t := by
  have hπ := pi_pos
  set b' : Fin 3 → ℝ := fun m => b m t with hb'
  set k' : Fin 3 → ℝ := fun m => k m t with hk'
  have n1 : i + 1 ≠ i := by fin_cases i <;> decide
  have n2 : i + 2 ≠ i := by fin_cases i <;> decide
  have hV : HasDerivAt (fun s => vol (Function.update b' i s)) (vol b') (b' i) := by
    have e : (fun s => vol (Function.update b' i s)) = fun s => exp (s + b' (i + 1) + b' (i + 2)) := by
      funext s
      rw [vol, sum_rot _ i]
      simp only [Function.update_self, Function.update_of_ne n1, Function.update_of_ne n2]
    rw [e, vol, sum_rot b' i]
    have := (((hasDerivAt_id (b' i)).add_const (b' (i + 1))).add_const (b' (i + 2))).exp
    simpa using this
  have hH := hV.mul ((kinetic_scale_deriv hG hΔ k' (b' i)).sub ((sliceR_deriv b' i).div_const (16 * π * G)))
  refine ⟨_, hH, ?_⟩
  have hm := (((h.mom t ht (i + 1)).add (h.mom t ht (i + 2))).neg).div_const (8 * π * G)
  have ef : (fun s => -(vol (fun m => b m s) * (k (i + 1) s + k (i + 2) s)) / (8 * π * G)) = fun s =>
      (-((fun s => vol (fun m => b m s) * k (i + 1) s) + fun s => vol (fun m => b m s) * k (i + 2) s)) s / (8 * π * G) := by
    funext s
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  rw [ef]
  refine hm.congr_deriv ?_
  have hc : kinetic G Δ k' = sliceR b' / (16 * π * G) := by
    rw [RH.RapidityFreeze.kinetic_eq_dewitt]
    have hcon : dewitt (vel Δ k') = Δ * sliceR b' := h.con t ht
    change dewitt (vel Δ k') / (16 * π * G * Δ) = _
    rw [hcon]
    field_simp
  have hs := push_sum b' i
  have hp : push b' i = (sliceR b' + 2 * wallForce b' i * exp (-(2 * (b' 0 + b' 1 + b' 2)))) / 2 := by
    rw [push, sliceR]; ring
  have hq : 2 * wallForce b' i * exp (-(2 * (b' 0 + b' 1 + b' 2))) = -2 * (push b' (i + 1) + push b' (i + 2)) := by linarith
  rw [hq]
  change -(vol b' * (push b' (i + 1) + (∑ m, k' m * pairRate (vel Δ k') m) / (2 * √Δ)) +
      vol b' * (push b' (i + 2) + (∑ m, k' m * pairRate (vel Δ k') m) / (2 * √Δ))) / (8 * π * G) =
    -(vol b' * (kinetic G Δ (fun m => k' m * exp (b' i - b' i)) - sliceR (Function.update b' i (b' i)) / (16 * π * G)) +
      vol (Function.update b' i (b' i)) * ((∑ m, k' m * pairRate (vel Δ k') m) / (8 * π * G * √Δ) -
        -2 * (push b' (i + 1) + push b' (i + 2)) / (16 * π * G)))
  simp only [Function.update_eq_self, sub_self, exp_zero, mul_one]
  rw [hc]
  have hsq : 0 < √Δ := sqrt_pos.2 hΔ
  field_simp
  ring

/-! ## 5. The analysis -/

theorem one_add_sq_le_cosh_sq (x : ℝ) : 1 + x ^ 2 ≤ cosh x ^ 2 := by
  have h : |x| ≤ |sinh x| := by
    rw [abs_sinh]
    exact self_le_sinh_iff.2 (abs_nonneg x)
  have := sq_le_sq.2 h
  rw [cosh_sq]
  linarith

theorem resp_nonneg (x : ℝ) : 0 ≤ 1 - tanh x ^ 2 := by
  rw [one_sub_tanh_sq]; positivity

/-- A rapidity times its response is bounded. -/
theorem abs_mul_resp_le (x : ℝ) : |x| * (1 - tanh x ^ 2) ≤ 1 / 2 := by
  have h := one_add_sq_le_cosh_sq x
  have hc : 0 < cosh x ^ 2 := by have := cosh_pos x; positivity
  rw [one_sub_tanh_sq, mul_one_div, div_le_iff₀ hc]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- It is small when the rapidity is large. -/
theorem abs_mul_resp_le_inv {x K : ℝ} (hK : 0 < K) (h : K ≤ |x|) : |x| * (1 - tanh x ^ 2) ≤ 1 / K := by
  have h1 := one_add_sq_le_cosh_sq x
  have hc : 0 < cosh x ^ 2 := by have := cosh_pos x; positivity
  rw [one_sub_tanh_sq, mul_one_div, div_le_div_iff₀ hc hK]
  nlinarith [sq_abs x, abs_nonneg x]

/-- If `(1 − β²) u → 0` with `u` bounded, then `x (1 − β²) u → 0` for the rapidity `x`, however fast `x` grows. -/
theorem tendsto_rapidity_mul {x u : ℝ → ℝ} (hu : ∀ t, |u t| ≤ 2)
    (h : Tendsto (fun t => (1 - tanh (x t) ^ 2) * u t) atTop (𝓝 0)) :
    Tendsto (fun t => x t * ((1 - tanh (x t) ^ 2) * u t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  set K := 4 / ε with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨N, hN⟩ := h (ε / K) (by positivity)
  refine ⟨N, fun t ht => ?_⟩
  have h1 := hN t ht
  rw [dist_zero_right, Real.norm_eq_abs] at h1 ⊢
  have hr := resp_nonneg (x t)
  rcases lt_or_ge (|x t|) K with hx | hx
  · rw [abs_mul]
    rcases (abs_nonneg (x t)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hε
    · calc |x t| * |(1 - tanh (x t) ^ 2) * u t| < |x t| * (ε / K) := mul_lt_mul_of_pos_left h1 h0
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hx.le (by positivity)
        _ = ε := by field_simp
  · have h2 := abs_mul_resp_le_inv hK0 hx
    rw [← mul_assoc, abs_mul, abs_mul, abs_of_nonneg hr]
    calc |x t| * (1 - tanh (x t) ^ 2) * |u t| ≤ 1 / K * 2 :=
          mul_le_mul h2 (hu t) (abs_nonneg _) (by positivity)
      _ = ε / 2 := by rw [hK]; field_simp; norm_num
      _ < ε := by linarith

/-- **A function that settles and whose slope is Lipschitz has slope tending to zero** (Barbalat). -/
theorem slope_tendsto_zero {f g : ℝ → ℝ} {T M L : ℝ} (hf : ∀ t, T < t → HasDerivAt f (g t) t)
    (hg : ∀ s t, T < s → T < t → |g s - g t| ≤ M * |s - t|) (hL : Tendsto f atTop (𝓝 L)) : Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set h := ε / (2 * (|M| + 1)) with hh
  have hM : 0 < |M| + 1 := by positivity
  have h0 : 0 < h := by positivity
  have hd : Tendsto (fun t => f (t + h) - f t) atTop (𝓝 0) := by
    simpa using (hL.comp (tendsto_atTop_add_const_right atTop h tendsto_id)).sub hL
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hd) (ε / 2 * h) (by positivity)
  refine ⟨max N (T + 1), fun t ht => ?_⟩
  have htN : N ≤ t := (le_max_left _ _).trans ht
  have htT : T < t := by linarith [(le_max_right N (T + 1)).trans ht]
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f g (by linarith : t < t + h)
    (fun s hs => (hf s (htT.trans_le hs.1)).continuousAt.continuousWithinAt) fun s hs => hf s (htT.trans hs.1)
  have h1 := hN t htN
  rw [dist_zero_right, Real.norm_eq_abs] at h1 ⊢
  have h2 : |g c| < ε / 2 := by
    rw [hce, add_sub_cancel_left, abs_div, abs_of_pos h0, div_lt_iff₀ h0]
    exact h1
  have h3 := hg t c htT (htT.trans hc.1)
  have h4 : |t - c| ≤ h := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hc.1)]; linarith [hc.2]
  have h5 : M * |t - c| ≤ |M| * h := mul_le_mul (le_abs_self M) h4 (abs_nonneg _) (abs_nonneg _)
  have h6 : |M| * h < ε / 2 := by
    rw [hh, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg M]
  have h7 : |g t| ≤ |g t - g c| + |g c| := by simpa using abs_add_le (g t - g c) (g c)
  linarith

/-- A function whose slope tends to a positive number grows without bound. -/
theorem atTop_of_slope {f f' : ℝ → ℝ} {T c : ℝ} (hc : 0 < c) (hf : ∀ t, T < t → HasDerivAt f (f' t) t)
    (h : Tendsto f' atTop (𝓝 c)) : Tendsto f atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self hc)))
  set A := max N (T + 1) with hA
  have hAN : N ≤ A := le_max_left _ _
  have hAT : T < A := by linarith [le_max_right N (T + 1)]
  have hlin : Tendsto (fun t => f A + c / 2 * (t - A)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_right _ (-A) tendsto_id).const_mul_atTop (half_pos hc))
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_gt_atTop A] with t ht
  obtain ⟨x, hx, hxe⟩ := exists_hasDerivAt_eq_slope f f' ht
    (fun s hs => (hf s (hAT.trans_le hs.1)).continuousAt.continuousWithinAt) fun s hs => hf s (hAT.trans hs.1)
  have h1 := hN x (hAN.trans hx.1.le)
  rw [hxe, lt_div_iff₀ (sub_pos.2 ht)] at h1
  linarith

theorem abs_vel_le (Δ : ℝ) (k : Fin 3 → ℝ) (i : Fin 3) : |vel Δ k i| ≤ 1 := (abs_tanh_lt_one _).le

/-- `(1 − a²)(b + c)` is Lipschitz on the cube of velocities. -/
theorem pair_lip {a b c a' b' c' : ℝ} (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb' : |b'| ≤ 1) (hc' : |c'| ≤ 1) :
    |(1 - a ^ 2) * (b + c) - (1 - a' ^ 2) * (b' + c')| ≤ 4 * |a - a'| + |b - b'| + |c - c'| := by
  have e : (1 - a ^ 2) * (b + c) - (1 - a' ^ 2) * (b' + c') =
      (1 - a ^ 2) * ((b - b') + (c - c')) + -((a - a') * ((a + a') * (b' + c'))) := by ring
  have h1 : |1 - a ^ 2| ≤ 1 := by
    have h := sq_le_one_iff_abs_le_one a |>.2 ha
    rw [abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg a]
  have h2 : |(a + a') * (b' + c')| ≤ 4 := by
    rw [abs_mul]
    have h3 : |a + a'| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have h4 : |b' + c'| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    nlinarith [abs_nonneg (a + a'), abs_nonneg (b' + c')]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul (a - a')]
  have h5 := abs_add_le (b - b') (c - c')
  have h6 := mul_le_mul h1 h5 (abs_nonneg _) zero_le_one
  have h7 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (a - a'))
  linarith

/-! ## 6. A pause that lasts forever -/

section Forever

variable {Δ : ℝ} {b k : Fin 3 → ℝ → ℝ}

theorem vol_pos (b : Fin 3 → ℝ) : 0 < vol b := exp_pos _

/-- The rapidities have the slope `push + S/(2√Δ) − k θ`, `θ` the rate of the volume. -/
theorem Motion.k_deriv (h : Motion Δ b k) {t : ℝ} (ht : 0 < t) (i : Fin 3) :
    HasDerivAt (k i) (push (fun m => b m t) i + (∑ m, k m t * pairRate (vel Δ fun m => k m t) m) / (2 * √Δ) -
      k i t * ((∑ m, rates (vel Δ fun m => k m t) m) / √Δ)) t := by
  have hV : HasDerivAt (fun s => vol fun m => b m s)
      (vol (fun m => b m t) * ((∑ m, rates (vel Δ fun m => k m t) m) / √Δ)) t := by
    have h1 := (((h.len t ht 0).add (h.len t ht 1)).add (h.len t ht 2)).exp
    refine h1.congr_deriv ?_
    rw [Fin.sum_univ_three, add_div, add_div]
    rfl
  have hne : ∀ s, vol (fun m => b m s) ≠ 0 := fun s => (vol_pos _).ne'
  have h2 := (h.mom t ht i).div hV (hne t)
  have e : ((fun s => vol (fun m => b m s) * k i s) / fun s => vol fun m => b m s) = k i := by
    funext s
    rw [Pi.div_apply, mul_div_cancel_left₀ _ (hne s)]
  rw [e] at h2
  refine h2.congr_deriv ?_
  have := hne t
  field_simp

/-- **When the lengths settle, all rates tend to zero.** -/
theorem Motion.pairRate_tendsto (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i)))
    (m : Fin 3) : Tendsto (fun t => pairRate (vel Δ fun m => k m t) m) atTop (𝓝 0) := by
  have hsq : 0 < √Δ := sqrt_pos.2 hΔ
  have hbv : Tendsto (fun t => fun m => b m t) atTop (𝓝 B) := tendsto_pi_nhds.2 hb
  -- the pushes are bounded from some time on
  have hP : ∀ i, ∀ᶠ t in atTop, |push (fun m => b m t) i| ≤ |push B i| + 1 := fun i => by
    have h1 := (((continuous_push i).tendsto B).comp hbv).abs
    exact (h1.eventually (gt_mem_nhds (lt_add_one _))).mono fun t ht => ht.le
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((hP 0).and ((hP 1).and (hP 2)))
  set T := max T₀ 0 with hT
  set P := max (|push B 0|) (max (|push B 1|) (|push B 2|)) + 1 with hPd
  have hPb : ∀ t, T < t → ∀ i, |push (fun m => b m t) i| ≤ P := fun t ht i => by
    obtain ⟨p0, p1, p2⟩ := hT₀ t ((le_max_left _ _).trans ht.le)
    have q0 := le_max_left (|push B 0|) (max (|push B 1|) (|push B 2|))
    have q1 := (le_max_left (|push B 1|) (|push B 2|)).trans (le_max_right (|push B 0|) _)
    have q2 := (le_max_right (|push B 1|) (|push B 2|)).trans (le_max_right (|push B 0|) _)
    fin_cases i
    · exact p0.trans (by linarith)
    · exact p1.trans (by linarith)
    · exact p2.trans (by linarith)
  -- so the velocities are Lipschitz
  set M := √Δ * P + 3 / 2 / √Δ + 1 / √Δ with hM
  have hlip : ∀ i s t, T < s → T < t → |vel Δ (fun m => k m s) i - vel Δ (fun m => k m t) i| ≤ M * |s - t| := by
    intro i s t hs ht
    have key := (convex_Ioi T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => tanh (√Δ * k i r)) (C := M)
      (f' := fun r => (1 - tanh (√Δ * k i r) ^ 2) * (√Δ * (push (fun m => b m r) i +
        (∑ m, k m r * pairRate (vel Δ fun m => k m r) m) / (2 * √Δ) -
          k i r * ((∑ m, rates (vel Δ fun m => k m r) m) / √Δ)))) (fun r hr => ?_) (fun r hr => ?_) ht hs
    · simpa only [Real.norm_eq_abs, vel] using key
    · have hr0 : 0 < r := (le_max_right T₀ 0).trans_lt hr
      exact ((tanh_hasDerivAt _).comp r ((h.k_deriv hr0 i).const_mul √Δ)).hasDerivWithinAt
    · set w := 1 - tanh (√Δ * k i r) ^ 2 with hw
      have hw0 : 0 ≤ w := resp_nonneg _
      have hw1 : w ≤ 1 := by rw [hw]; nlinarith [sq_nonneg (tanh (√Δ * k i r))]
      set S := ∑ m, k m r * pairRate (vel Δ fun m => k m r) m with hS
      set θ := ∑ m, rates (vel Δ fun m => k m r) m with hθ
      have hSm : ∀ m, |k m r * pairRate (vel Δ fun m => k m r) m| ≤ 1 / √Δ := fun m => by
        have e1 : k m r * pairRate (vel Δ fun m => k m r) m = (√Δ * k m r * (1 - tanh (√Δ * k m r) ^ 2)) *
            (vel Δ (fun m => k m r) (m + 1) + vel Δ (fun m => k m r) (m + 2)) / √Δ := by
          rw [pairRate_rot]
          simp only [vel]
          field_simp
        rw [e1, abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq, abs_mul, abs_mul, abs_of_nonneg (resp_nonneg _)]
        have h1 := abs_mul_resp_le (√Δ * k m r)
        have h2 : |vel Δ (fun m => k m r) (m + 1) + vel Δ (fun m => k m r) (m + 2)| ≤ 2 :=
          (abs_add_le _ _).trans (by linarith [abs_vel_le Δ (fun m => k m r) (m + 1), abs_vel_le Δ (fun m => k m r) (m + 2)])
        calc _ ≤ 1 / 2 * 2 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have hSb : |S| ≤ 3 / √Δ := by
        rw [hS, Fin.sum_univ_three]
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        have e3 : 3 / √Δ = 1 / √Δ + 1 / √Δ + 1 / √Δ := by ring
        rw [e3]
        exact add_le_add (add_le_add (hSm 0) (hSm 1)) (hSm 2)
      have hθb : |θ| ≤ 2 := (RH.RapidityFreeze.trace_abs_le fun i => abs_vel_le Δ _ i).trans (by norm_num)
      have e2 : w * (√Δ * (push (fun m => b m r) i + S / (2 * √Δ) - k i r * (θ / √Δ))) =
          w * (√Δ * push (fun m => b m r) i) + w * (S / 2) + -((√Δ * k i r * w) * (θ / √Δ)) := by
        field_simp
        ring
      rw [Real.norm_eq_abs, e2]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      have b1 : |w * (√Δ * push (fun m => b m r) i)| ≤ √Δ * P := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_pos hsq]
        have := mul_le_mul_of_nonneg_left (hPb r hr i) hsq.le
        exact (mul_le_of_le_one_left (by positivity) hw1).trans this
      have b2 : |w * (S / 2)| ≤ 3 / 2 / √Δ := by
        rw [abs_mul, abs_of_nonneg hw0, abs_div, abs_two]
        refine (mul_le_of_le_one_left (by positivity) hw1).trans ?_
        calc |S| / 2 ≤ 3 / √Δ / 2 := by linarith
          _ = 3 / 2 / √Δ := by ring
      have b3 : |-((√Δ * k i r * w) * (θ / √Δ))| ≤ 1 / √Δ := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hw0, abs_div, abs_of_pos hsq]
        have h1 := abs_mul_resp_le (√Δ * k i r)
        calc |√Δ * k i r| * w * (|θ| / √Δ) ≤ 1 / 2 * (2 / √Δ) :=
              mul_le_mul h1 (div_le_div_of_nonneg_right hθb hsq.le) (by positivity) (by norm_num)
          _ = 1 / √Δ := by ring
      linarith
  have hT0 : ∀ t, T < t → 0 < t := fun t ht => (le_max_right T₀ 0).trans_lt ht
  have hfin := slope_tendsto_zero (f := fun t => b (m + 1) t + b (m + 2) t) (T := T) (M := 6 * M / √Δ) (L := B (m + 1) + B (m + 2))
    (g := fun t => pairRate (vel Δ fun m => k m t) m / √Δ) (fun t ht => ?_) (fun s t hs ht => ?_) ((hb _).add (hb _))
  · have := hfin.mul_const √Δ
    simpa only [zero_mul, div_mul_cancel₀ _ hsq.ne'] using this
  · refine ((h.len t (hT0 t ht) (m + 1)).add (h.len t (hT0 t ht) (m + 2))).congr_deriv ?_
    rw [← add_div, rates_rot]
  · rw [← sub_div, abs_div, abs_of_pos hsq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsq, pairRate_rot, pairRate_rot]
    refine (pair_lip (abs_vel_le _ _ _) (abs_vel_le _ _ _) (abs_vel_le _ _ _) (abs_vel_le _ _ _)).trans ?_
    linarith [hlip m s t hs ht, hlip (m + 1) s t hs ht, hlip (m + 2) s t hs ht]

/-- When the lengths settle, the momentum `V kᵢ` has the slope `V · push` of the limit. -/
theorem Motion.mom_slope (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i))) (i : Fin 3) :
    Tendsto (fun t => vol (fun m => b m t) *
      (push (fun m => b m t) i + (∑ m, k m t * pairRate (vel Δ fun m => k m t) m) / (2 * √Δ))) atTop (𝓝 (vol B * push B i)) := by
  have hsq : 0 < √Δ := sqrt_pos.2 hΔ
  have hbv : Tendsto (fun t => fun m => b m t) atTop (𝓝 B) := tendsto_pi_nhds.2 hb
  have hcV : Continuous vol := by unfold vol; fun_prop
  have hS : ∀ m, Tendsto (fun t => k m t * pairRate (vel Δ fun m => k m t) m) atTop (𝓝 0) := fun m => by
    have h1 := h.pairRate_tendsto hΔ hb m
    simp only [pairRate_rot] at h1
    have h2 := tendsto_rapidity_mul (x := fun t => √Δ * k m t)
      (u := fun t => vel Δ (fun m => k m t) (m + 1) + vel Δ (fun m => k m t) (m + 2))
      (fun t => (abs_add_le _ _).trans
        (by linarith [abs_vel_le Δ (fun m => k m t) (m + 1), abs_vel_le Δ (fun m => k m t) (m + 2)])) h1
    have h3 := h2.div_const √Δ
    rw [zero_div] at h3
    refine h3.congr fun t => ?_
    rw [pairRate_rot]
    simp only [vel]
    field_simp
  have hSS : Tendsto (fun t => ∑ m, k m t * pairRate (vel Δ fun m => k m t) m) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun m _ => hS m
  have h4 := ((hcV.tendsto B).comp hbv).mul ((((continuous_push i).tendsto B).comp hbv).add (hSS.div_const (2 * √Δ)))
  simpa using h4

/-- An axis pushed up in the limit ends at `β = +1`. -/
theorem Motion.vel_up (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i))) {i : Fin 3}
    (hp : 0 < push B i) : Tendsto (fun t => tanh (√Δ * k i t)) atTop (𝓝 1) := by
  have hsq : 0 < √Δ := sqrt_pos.2 hΔ
  have hcV : Continuous vol := by unfold vol; fun_prop
  have hV := (hcV.tendsto B).comp (tendsto_pi_nhds.2 hb)
  have h1 := atTop_of_slope (mul_pos (vol_pos B) hp) (fun t ht => h.mom t ht i) (h.mom_slope hΔ hb i)
  have h2 := h1.atTop_mul_pos (inv_pos.2 (vol_pos B)) (hV.inv₀ (vol_pos B).ne')
  have h3 : Tendsto (k i) atTop atTop := h2.congr fun t => by
    have := (vol_pos fun m => b m t).ne'
    simp only [Function.comp_apply]
    field_simp
  exact tendsto_tanh_atTop'.comp (h3.const_mul_atTop hsq)

/-- An axis pushed down in the limit ends at `β = −1`. -/
theorem Motion.vel_down (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i))) {i : Fin 3}
    (hp : push B i < 0) : Tendsto (fun t => tanh (√Δ * k i t)) atTop (𝓝 (-1)) := by
  have hsq : 0 < √Δ := sqrt_pos.2 hΔ
  have hcV : Continuous vol := by unfold vol; fun_prop
  have hV := (hcV.tendsto B).comp (tendsto_pi_nhds.2 hb)
  have h1 := atTop_of_slope (c := -(vol B * push B i)) (by have := mul_neg_of_pos_of_neg (vol_pos B) hp; linarith)
    (fun t ht => (h.mom t ht i).neg) (h.mom_slope hΔ hb i).neg
  have h2 := h1.atTop_mul_pos (inv_pos.2 (vol_pos B)) (hV.inv₀ (vol_pos B).ne')
  have h3 : Tendsto (fun t => -k i t) atTop atTop := h2.congr fun t => by
    have := (vol_pos fun m => b m t).ne'
    simp only [Function.comp_apply, Pi.neg_apply]
    field_simp
  have h4 := (tendsto_tanh_atTop'.comp (h3.const_mul_atTop hsq)).neg
  refine h4.congr fun t => ?_
  simp only [Function.comp_apply]
  rw [mul_neg, tanh_neg, neg_neg]

/-- **The author's statement, proved: a pause can last forever only at `³R = 2/Δ`, with `β = +1` on the two shorter axes and
`β = −1` on the longest.** On any solution of the note's motion on vacuum Bianchi IX whose three lengths settle to positive limits,
the curvature of the limit is `2/Δ`, one axis is strictly the longest, its velocity tends to `−1` and its push is not positive, and
the velocities of the other two tend to `+1`. -/
theorem pause_forever (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ} (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i))) :
    sliceR B = 2 / Δ ∧ ∃ l, Tendsto (fun t => tanh (√Δ * k l t)) atTop (𝓝 (-1)) ∧ push B l ≤ 0 ∧
      ∀ j, j ≠ l → B j < B l ∧ Tendsto (fun t => tanh (√Δ * k j t)) atTop (𝓝 1) := by
  have hbv : Tendsto (fun t => fun m => b m t) atTop (𝓝 B) := tendsto_pi_nhds.2 hb
  obtain ⟨l, hl⟩ := Finite.exists_max B
  have n1 : l + 1 ≠ l := by fin_cases l <;> decide
  have n2 : l + 2 ≠ l := by fin_cases l <;> decide
  have up : ∀ j, j ≠ l → Tendsto (fun t => tanh (√Δ * k j t)) atTop (𝓝 1) := fun j hj =>
    h.vel_up hΔ hb (push_pos hj.symm (hl j))
  -- the third velocity converges, by the constraint
  have hC : Tendsto (fun t => dewitt (vel Δ fun m => k m t)) atTop (𝓝 (Δ * sliceR B)) := by
    refine (((continuous_sliceR.tendsto B).comp hbv).const_mul Δ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (h.con t ht).symm
  have hsum := (up _ n1).add (up _ n2)
  set c := (-(Δ * sliceR B) / 2 - 1) / 2 with hc
  have hβ : Tendsto (fun t => tanh (√Δ * k l t)) atTop (𝓝 c) := by
    have h1 := (((hC.neg).div_const 2).sub ((up _ n1).mul (up _ n2))).div hsum (by norm_num)
    rw [show (-(Δ * sliceR B) / 2 - 1 * 1) / (1 + 1) = c by rw [hc]; norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [hsum.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 1))] with t ht
    simp only [Pi.div_apply]
    rw [div_eq_iff ht.ne', dewitt_rot _ l]
    simp only [vel]
    ring
  -- its limit is `±1`, because the rate of the two others tends to zero
  have hc1 : (1 - c ^ 2) * (1 + 1) = 0 := by
    have h1 := h.pairRate_tendsto hΔ hb l
    simp only [pairRate_rot, vel] at h1
    exact tendsto_nhds_unique (((hβ.pow 2).const_sub 1).mul hsum) h1
  have p1 := push_pos (b := B) n1.symm (hl (l + 1))
  have p2 := push_pos (b := B) n2.symm (hl (l + 2))
  have hs := push_sum B l
  have hcm : c = -1 := by
    have h2 : (c - 1) * (c + 1) = 0 := by linear_combination (-1 / 2 : ℝ) * hc1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exfalso
      have h4 : Δ * sliceR B = -6 := by rw [hc] at h3; linarith
      have h5 : sliceR B < 0 := by
        by_contra hn
        have := mul_nonneg hΔ.le (not_lt.1 hn)
        linarith
      have h6 := tendsto_nhds_unique hβ (h.vel_down hΔ hb (i := l) (by linarith))
      linarith
    · linarith
  rw [hcm] at hβ
  have hnp : push B l ≤ 0 := by
    by_contra hn
    have := tendsto_nhds_unique hβ (h.vel_up hΔ hb (not_le.1 hn))
    norm_num at this
  refine ⟨?_, l, hβ, hnp, fun j hj => ⟨lt_of_le_of_ne (hl j) fun he => ?_, up j hj⟩⟩
  · rw [eq_div_iff hΔ.ne']
    rw [hc] at hcm
    linarith
  · exact absurd (push_pos (b := B) (i := l) hj he.ge) (not_lt.2 hnp)

end Forever

end RH.RapidityPause
