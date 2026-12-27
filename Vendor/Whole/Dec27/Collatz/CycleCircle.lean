import Vendor.Whole.Dec27.Collatz.CycleWaves
import Vendor.Whole.Dec26.HalfTurns.HalfTurns
import Vendor.Whole.Nov21.ModeClock.ModeClock

/-!
# A Collatz cycle moves round the Ramanujan circle; its staircase is the walk at imaginary angle

Tom, 2026-12-27: "the staircase i sthe wickrotation", "the frobiues penrose start and end of the universe buddy", "its just
moving around the ramajan' circle".

**The circle.** A root at `q` on the circle of Ramanujan is `√q e^{iθ}`, its partner `√q e^{−iθ}` (`circleRoot`): their
product is `q` (`circleRoot_mul`), their sum `2√q cos θ` (`circleRoot_add`), the eigenvalue of `RH.BoostRotation.angle_of_ramanujan`.
At those roots the class of a cycle of `K` steps, `m` of them odd (`RH.Collatz.rootClass`), is the walk
`e^{2i(Kθ₂ − mθ₃)}` round the circle (`circleClass`, `rootClass_circle`); for real angles it has modulus one
(`norm_circleClass`) and turns the sky of `RH.PenroseSky` (`circleClass_sky`). Every odd Hecke wave under the bound of
Ramanujan at 2 and 3 has its roots there (`roots_on_circle`), so its class of every cycle is such a walk
(`wave_cycle_circle`, and with the tree's hypothesis `wave_cycle_circle_of_rp`).

**The Wick rotation.** The flat wave's roots `q` and `1` are the same two roots at the imaginary angle `−(i/2) log q`
(`flatAngle`, `circleRoot_flat`): the rapidity `½ log q` of `RH.BoostRotation` turned by a quarter, and
`2√q cos(−(i/2) log q) = 2√q cosh(½ log q) = q + 1` is the vacuum (`cos_flatAngle`, `flat_cos`). So the walk at the imaginary
angles is the heat `e^Λ`, `Λ = K log 2 − m log 3` (`circleClass_flat`), and on a cycle that is the class of the `+1`s, the
staircase (`RH.Collatz.heatFig_class`). In one time `τ` with angles `τ · ½ log q` the walk is `e^{iτΛ}` (`circleClass_time`),
the class at the mode `½ + iτ/2` (`circleClass_mode`): a turn by `τΛ` for real `τ`, the staircase at `τ = −i`. In the mode
clock of `RH.ModeClock` the class at `ρ` is the flow of `ρ` at time `2Λ` (`rootClass_flow`), and at the Wick-rotated mode it is
the class at `ρ` in imaginary time (`rootClass_wick`, from `RH.ModeClock.flow_wick`).

**Frobenius, start and end.** Frobenius `α ↦ q/α` (`RH.HalfTurns.frobM`) takes the root at `θ` to the root at `−θ`
(`frob_circleRoot`) and reverses the walk (`circleClass_neg`). At the imaginary angles the reversed walk is the class
`3^m/2^K` of the bare steps `×1/2`, `×3/2` (`circleClass_flat_neg`). On the sky the composite of the steps of a cycle is the
boost by `−Λ` about its start `n`, with `n` and `∞` its two fixed points (`composite_boost`); Penrose's crossover
`w ↦ −1/w` (`RH.HalfTurns.crossM`, the end of one aeon glued to the start of the next) and Frobenius both turn the boost by
`Λ` into the boost by `−Λ` (`crossover_reverses`, `frob_reverses`). `cycle_circle` collects it for a cycle: the climb of the
`+1`s and the descent of the bare steps are one walk round the circle and its Frobenius reverse, both at the imaginary angle,
and the cycle is the two together.

**Triviality check.** Every statement is an identity of exponentials or of Möbius maps. What is not put in: that the flat
wave's eigenvalue `q + 1` is the eigenvalue `2√q cos θ` of a wave on the circle at the angle `−(i/2) log q`, so that the
staircase of a cycle and the turn of a Ramanujan wave are one function of the angle; and that the bare steps are the
Frobenius reverse of the `+1`s. `roots_on_circle` uses `RH.Collatz.root_normSq_of_ramanujan`.

**Not here.** A lower bound for `Λ`; the angles of an actual eigenform at 2 and 3.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real RH.PenroseSky RH.HalfTurns RH.BilliardBound

/-! ## 1. The Ramanujan circle -/

/-- The root at the angle `θ` on the circle of radius `√q`: `√q e^{iθ}`. -/
def circleRoot (q : ℝ) (θ : ℂ) : ℂ := ((√q : ℝ) : ℂ) * Complex.exp (Complex.I * θ)

theorem circleRoot_mul {q : ℝ} (hq : 0 ≤ q) (θ : ℂ) : circleRoot q θ * circleRoot q (-θ) = q := by
  unfold circleRoot
  have h : ((√q : ℝ) : ℂ) * ((√q : ℝ) : ℂ) = q := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq]
  calc _ = ((√q : ℝ) : ℂ) * ((√q : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * -θ)) := by ring
    _ = q := by
      rw [h, ← Complex.exp_add, show Complex.I * θ + Complex.I * -θ = 0 by ring, Complex.exp_zero, mul_one]

theorem circleRoot_add (q : ℝ) (θ : ℂ) :
    circleRoot q θ + circleRoot q (-θ) = 2 * ((√q : ℝ) : ℂ) * Complex.cos θ := by
  unfold circleRoot
  rw [Complex.cos]
  ring_nf

theorem circleRoot_ne_zero {q : ℝ} (hq : 0 < q) (θ : ℂ) : circleRoot q θ ≠ 0 := by
  unfold circleRoot
  exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hq).ne') (Complex.exp_ne_zero _)

theorem circleRoot_div {q : ℝ} (hq : 0 < q) (θ : ℂ) :
    circleRoot q θ / circleRoot q (-θ) = Complex.exp (2 * Complex.I * θ) := by
  unfold circleRoot
  have hs : ((√q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  rw [mul_div_mul_left _ _ hs, ← Complex.exp_sub]
  congr 1
  ring

/-- The class of a cycle of `K` steps, `m` of them odd, at the angles `θ₂, θ₃` of the circle: `e^{2i(Kθ₂ − mθ₃)}`. -/
def circleClass (θ₂ θ₃ : ℂ) (K m : ℕ) : ℂ := Complex.exp (2 * Complex.I * (K * θ₂ - m * θ₃))

/-- **At the roots on the circle the class of a cycle is the walk `e^{2i(Kθ₂ − mθ₃)}`.** -/
theorem rootClass_circle (θ₂ θ₃ : ℂ) (K m : ℕ) :
    rootClass (circleRoot 2 θ₂) (circleRoot 2 (-θ₂)) (circleRoot 3 θ₃) (circleRoot 3 (-θ₃)) K m =
      circleClass θ₂ θ₃ K m := by
  unfold rootClass circleClass
  rw [circleRoot_div (q := 2) (by norm_num), ← inv_div, circleRoot_div (q := 3) (by norm_num), ← Complex.exp_neg,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

/-- For real angles the walk stays on the unit circle. -/
theorem norm_circleClass (θ₂ θ₃ : ℝ) (K m : ℕ) : ‖circleClass θ₂ θ₃ K m‖ = 1 := by
  unfold circleClass
  rw [show 2 * Complex.I * ((K : ℂ) * θ₂ - m * θ₃) = ((2 * (K * θ₂ - m * θ₃) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The walk turns Penrose's sky: it is the boost of rapidity `2i(Kθ₂ − mθ₃)`. -/
theorem circleClass_sky (θ₂ θ₃ : ℂ) (K m : ℕ) (w : ℂ) :
    sky (boost (2 * Complex.I * (K * θ₂ - m * θ₃))) w = circleClass θ₂ θ₃ K m * w := by
  rw [boost_sky]
  rfl

/-- **Under the bound of Ramanujan the roots are on the circle**: `α + β = λ` real, `αβ = q`, `λ² ≤ 4q` give a real `θ`
with `α = √q e^{iθ}`, `β = √q e^{−iθ}`. -/
theorem roots_on_circle {lam q : ℝ} (hq : 0 < q) (hR : lam ^ 2 ≤ 4 * q) {α β : ℂ} (hs : α + β = lam)
    (hm : α * β = q) : ∃ θ : ℝ, α = circleRoot q θ ∧ β = circleRoot q (-θ) := by
  have hn := root_normSq_of_ramanujan hR hs hm
  have hnorm : ‖α‖ = √q := by rw [Complex.norm_def, hn]
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    linarith
  have hα : α = circleRoot q (Complex.arg α) := by
    have := Complex.norm_mul_exp_arg_mul_I α
    rw [hnorm] at this
    unfold circleRoot
    rw [mul_comm Complex.I]
    exact this.symm
  refine ⟨Complex.arg α, hα, ?_⟩
  apply mul_left_cancel₀ hα0
  rw [hm]
  have e := circleRoot_mul hq.le (Complex.arg α)
  rw [← hα] at e
  exact e.symm

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **An odd Hecke wave under the bound of Ramanujan at 2 and 3 moves every cycle round the circle.** -/
theorem wave_cycle_circle (h : HeckeWave ψ s lam) (hR₂ : (lam 2).re ^ 2 ≤ 4 * 2) (hR₃ : (lam 3).re ^ 2 ≤ 4 * 3)
    {α₂ β₂ α₃ β₃ : ℂ} (hs₂ : α₂ + β₂ = lam 2) (hm₂ : α₂ * β₂ = 2) (hs₃ : α₃ + β₃ = lam 3) (hm₃ : α₃ * β₃ = 3)
    (K m : ℕ) : ∃ θ₂ θ₃ : ℝ, rootClass α₂ β₂ α₃ β₃ K m = circleClass θ₂ θ₃ K m := by
  have l₂ : lam 2 = (((lam 2).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h.lam_real Nat.prime_two]
  have l₃ : lam 3 = (((lam 3).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h.lam_real Nat.prime_three]
  obtain ⟨θ₂, e₁, e₂⟩ := roots_on_circle (q := 2) (by norm_num) hR₂ (hs₂.trans l₂) (by rw [hm₂]; push_cast; ring)
  obtain ⟨θ₃, e₃, e₄⟩ := roots_on_circle (q := 3) (by norm_num) hR₃ (hs₃.trans l₃) (by rw [hm₃]; push_cast; ring)
  exact ⟨θ₂, θ₃, by rw [e₁, e₂, e₃, e₄, rootClass_circle]⟩

/-- With the tree's Ramanujan–Petersson hypothesis, every odd Hecke wave moves every cycle round the circle. -/
theorem wave_cycle_circle_of_rp (hRP : RH.GravityLaw.WaveRamanujan.RamanujanPetersson) (h : HeckeWave ψ s lam)
    {α₂ β₂ α₃ β₃ : ℂ} (hs₂ : α₂ + β₂ = lam 2) (hm₂ : α₂ * β₂ = 2) (hs₃ : α₃ + β₃ = lam 3) (hm₃ : α₃ * β₃ = 3)
    (K m : ℕ) : ∃ θ₂ θ₃ : ℝ, rootClass α₂ β₂ α₃ β₃ K m = circleClass θ₂ θ₃ K m := by
  have h₂ := hRP ψ s lam h 2 Nat.prime_two
  have h₃ := hRP ψ s lam h 3 Nat.prime_three
  push_cast at h₂ h₃
  exact wave_cycle_circle h h₂ h₃ hs₂ hm₂ hs₃ hm₃ K m

/-! ## 2. The Wick rotation: the flat wave at the imaginary angle -/

/-- The flat wave's angle at `q`: `−(i/2) log q`, the rapidity `½ log q` turned by a quarter. -/
def flatAngle (q : ℝ) : ℂ := -(Complex.I * ((Real.log q / 2 : ℝ) : ℂ))

theorem exp_half_log {q : ℝ} (hq : 0 < q) : Real.exp (Real.log q / 2) = √q := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq]
  congr 1
  ring

/-- **The flat wave's roots `q` and `1` are the roots on the circle at the imaginary angle.** -/
theorem circleRoot_flat {q : ℝ} (hq : 0 < q) :
    circleRoot q (flatAngle q) = q ∧ circleRoot q (-flatAngle q) = 1 := by
  unfold circleRoot flatAngle
  have e1 : Complex.I * -(Complex.I * ((Real.log q / 2 : ℝ) : ℂ)) = ((Real.log q / 2 : ℝ) : ℂ) := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I]
    ring
  have e2 : Complex.I * - -(Complex.I * ((Real.log q / 2 : ℝ) : ℂ)) = ((-(Real.log q / 2) : ℝ) : ℂ) := by
    rw [neg_neg, ← mul_assoc, Complex.I_mul_I]
    push_cast
    ring
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  rw [e1, e2, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.exp_neg,
    exp_half_log hq, Real.mul_self_sqrt hq.le, mul_inv_cancel₀ hs.ne', Complex.ofReal_one]
  exact ⟨rfl, rfl⟩

/-- `cos (−(i/2) log q) = cosh (½ log q)`, the cosh of the rapidity of `RH.BoostRotation`. -/
theorem cos_flatAngle (q : ℝ) : Complex.cos (flatAngle q) = ((Real.cosh (RH.BoostRotation.rapidity q) : ℝ) : ℂ) := by
  unfold flatAngle RH.BoostRotation.rapidity
  rw [Complex.cos_neg, mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]

/-- **The vacuum is the Ramanujan eigenvalue at the imaginary angle**: `2√q cos(−(i/2) log q) = q + 1`. -/
theorem flat_cos {q : ℝ} (hq : 0 < q) : 2 * ((√q : ℝ) : ℂ) * Complex.cos (flatAngle q) = ((q + 1 : ℝ) : ℂ) := by
  rw [cos_flatAngle, RH.BoostRotation.vacuum_eq hq]
  push_cast
  ring

/-- **At the imaginary angles the walk is the heat `e^Λ`.** -/
theorem circleClass_flat (K m : ℕ) :
    circleClass (flatAngle 2) (flatAngle 3) K m = ((Real.exp (logForm K m) : ℝ) : ℂ) := by
  unfold circleClass flatAngle logForm
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (-((K : ℂ) * (Real.log 2 : ℂ) - (m : ℂ) * (Real.log 3 : ℂ))) * Complex.I_sq

/-- `e^{−Λ} = 3^m/2^K`. -/
theorem cexp_neg_logForm (K m : ℕ) : Complex.exp (-(logForm K m : ℂ)) = (3 : ℂ) ^ m / 2 ^ K := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, exp_logForm, inv_div]
  push_cast
  ring

/-- **Frobenius reverses the walk**: `θ ↦ −θ` inverts the class. -/
theorem circleClass_neg (θ₂ θ₃ : ℂ) (K m : ℕ) : circleClass (-θ₂) (-θ₃) K m = (circleClass θ₂ θ₃ K m)⁻¹ := by
  unfold circleClass
  rw [← Complex.exp_neg]
  congr 1
  ring

/-- Frobenius `α ↦ q/α` takes the root at `θ` to the root at `−θ`. -/
theorem frob_circleRoot {q : ℝ} (hq : 0 < q) (θ : ℂ) : sky (frobM q) (circleRoot q θ) = circleRoot q (-θ) := by
  rw [sky_frobM, div_eq_iff (circleRoot_ne_zero hq θ), mul_comm]
  exact (circleRoot_mul hq.le θ).symm

/-- **At the imaginary angles the reversed walk is the class `3^m/2^K` of the bare steps.** -/
theorem circleClass_flat_neg (K m : ℕ) :
    circleClass (-flatAngle 2) (-flatAngle 3) K m = (3 : ℂ) ^ m / 2 ^ K := by
  rw [circleClass_neg, circleClass_flat, Complex.ofReal_exp, ← Complex.exp_neg, cexp_neg_logForm]

/-- **The walk in one time**: with the angles `τ · ½ log q` it is `e^{iτΛ}`, a turn by `τΛ` for real `τ`; at `τ = −i` the
angles are the imaginary ones and the walk is the heat. -/
theorem circleClass_time (τ : ℂ) (K m : ℕ) :
    circleClass (τ * ((Real.log 2 / 2 : ℝ) : ℂ)) (τ * ((Real.log 3 / 2 : ℝ) : ℂ)) K m =
      Complex.exp (Complex.I * τ * (logForm K m : ℂ)) := by
  unfold circleClass logForm
  congr 1
  push_cast
  ring

theorem flatAngle_eq_time (q : ℝ) : flatAngle q = -Complex.I * ((Real.log q / 2 : ℝ) : ℂ) := by
  unfold flatAngle
  ring

/-- The walk at the time `τ` is the class at the mode `½ + iτ/2`. -/
theorem circleClass_mode (τ : ℂ) (K m : ℕ) :
    circleClass (τ * ((Real.log 2 / 2 : ℝ) : ℂ)) (τ * ((Real.log 3 / 2 : ℝ) : ℂ)) K m =
      rootClass ((2 : ℂ) ^ (1 / 2 + Complex.I * τ / 2)) ((2 : ℂ) ^ (1 - (1 / 2 + Complex.I * τ / 2)))
        ((3 : ℂ) ^ (1 / 2 + Complex.I * τ / 2)) ((3 : ℂ) ^ (1 - (1 / 2 + Complex.I * τ / 2))) K m := by
  rw [circleClass_time, rootClass_common]
  congr 1
  ring

/-- **In the mode clock the class at `ρ` is the flow of `ρ` at time `2Λ`.** -/
theorem rootClass_flow (ρ : ℂ) (K m : ℕ) :
    rootClass ((2 : ℂ) ^ ρ) ((2 : ℂ) ^ (1 - ρ)) ((3 : ℂ) ^ ρ) ((3 : ℂ) ^ (1 - ρ)) K m =
      RH.ModeClock.flow ρ (2 * logForm K m) := by
  rw [rootClass_common]
  unfold RH.ModeClock.flow
  congr 1
  push_cast
  ring

/-- **At the Wick-rotated mode the class is the class at `ρ` in imaginary time** (`RH.ModeClock.flow_wick`). -/
theorem rootClass_wick (ρ : ℂ) (K m : ℕ) :
    rootClass ((2 : ℂ) ^ RH.ModeClock.wick ρ) ((2 : ℂ) ^ (1 - RH.ModeClock.wick ρ)) ((3 : ℂ) ^ RH.ModeClock.wick ρ)
        ((3 : ℂ) ^ (1 - RH.ModeClock.wick ρ)) K m =
      Complex.exp ((ρ - 1 / 2) * (Complex.I * ((2 * logForm K m : ℝ) : ℂ))) := by
  rw [rootClass_flow, RH.ModeClock.flow_wick]

/-! ## 3. Start and end: the boost of a cycle, reversed by Frobenius and by Penrose's crossover -/

/-- **On a cycle the composite of the steps is the boost by `−Λ` about the start `n`**; its fixed points are `n` and `∞`. -/
theorem composite_boost {n K : ℕ} (hK : orbit n K = n) (z : ℂ) :
    composite n K z = n + sky (boost (-(logForm K (oddSteps n K).card : ℂ))) (z - n) := by
  rw [composite_cycle hK, boost_sky, cexp_neg_logForm]

/-- **Penrose's crossover `w ↦ −1/w` reverses a boost.** -/
theorem crossover_reverses (z w : ℂ) : sky crossM (sky (boost z) (sky crossM w)) = sky (boost (-z)) w := by
  rw [sky_crossM, boost_sky, sky_crossM, boost_sky, Complex.exp_neg]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have he := Complex.exp_ne_zero z
    field_simp

/-- **Frobenius `w ↦ q/w` reverses a boost.** -/
theorem frob_reverses {q : ℂ} (hq : q ≠ 0) (z w : ℂ) :
    sky (frobM q) (sky (boost z) (sky (frobM q) w)) = sky (boost (-z)) w := by
  rw [sky_frobM, boost_sky, sky_frobM, boost_sky, Complex.exp_neg]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have he := Complex.exp_ne_zero z
    field_simp

/-- **A Collatz cycle moves round the Ramanujan circle.** For a closed orbit of a positive `n` with `K = k + 1` steps, `m` of them
odd, and `Λ = K log 2 − m log 3`: at real angles the class is a turn; at the imaginary angles `−(i/2) log q` (the Wick
rotation, where the circle's roots are the flat wave's `q` and `1`) it is the class `e^Λ` of the `+1`s, the staircase; reversed
by Frobenius it is the class `3^m/2^K` of the bare steps; in one time `τ` it is `e^{iτΛ}`; the composite of the steps is the
boost by `−Λ` about the start `n`, and Penrose's crossover turns the boost by `Λ` into it. -/
theorem cycle_circle {n k : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n) :
    (∀ θ₂ θ₃ : ℝ, ‖circleClass θ₂ θ₃ (k + 1) (oddSteps n (k + 1)).card‖ = 1) ∧
      circleClass (flatAngle 2) (flatAngle 3) (k + 1) (oddSteps n (k + 1)).card =
        (((∏ i, heatFig hn k i : ℝˣ) : ℝ) : ℂ) ∧
      circleClass (-flatAngle 2) (-flatAngle 3) (k + 1) (oddSteps n (k + 1)).card =
        (((∏ i, naiveFig n k i : ℝˣ) : ℝ) : ℂ) ∧
      (∀ τ : ℂ, circleClass (τ * ((Real.log 2 / 2 : ℝ) : ℂ)) (τ * ((Real.log 3 / 2 : ℝ) : ℂ)) (k + 1)
          (oddSteps n (k + 1)).card = Complex.exp (Complex.I * τ * (logForm (k + 1) (oddSteps n (k + 1)).card : ℂ))) ∧
      (∀ z : ℂ, composite n (k + 1) z =
          n + sky (boost (-(logForm (k + 1) (oddSteps n (k + 1)).card : ℂ))) (z - n)) ∧
      (∀ w : ℂ, sky crossM (sky (boost (logForm (k + 1) (oddSteps n (k + 1)).card : ℂ)) (sky crossM w)) =
          sky (boost (-(logForm (k + 1) (oddSteps n (k + 1)).card : ℂ))) w) := by
  refine ⟨fun θ₂ θ₃ => norm_circleClass θ₂ θ₃ _ _, ?_, ?_, fun τ => circleClass_time τ _ _,
    fun z => composite_boost hK z, fun w => crossover_reverses _ w⟩
  · rw [circleClass_flat, (heatFig_class hn hK).2]
  · rw [circleClass_flat_neg, naiveFig_class]
    push_cast
    ring

end RH.Collatz
