import Vendor.Whole.Dec29.PentagonFour.Motions
import Vendor.Whole.Dec30.TwinLink.TwinSquare

/-!
# The 144° turn in the twin link: `|2 + e^{iπ·4/5}|² = 5 − 2φ`, `|2 + e^{iπ·2/5}|² = 3 + 2φ`, product 11

Tom, 2026-12-30: "the 144 is twelve pentagram turns times twelve pentagon turns, and 120 units on top give 17,280 points",
"don't we have 144 with penrose", "Wire the 144°: prove |2+e^{i·144°}|² = 5−2φ and |2+e^{i·72°}|² = 3+2φ, product 11, from cos_144
and normA/normB".

**What was there**, used by name: the cut's turn by 144° and its cosine, `RH.PentagonFour.cos_144` (`cos 144° = −φ/2`, from the digamma
values at fifths, `RH.GoldenDigamma.cos_four_pi_div_five_phi_vendored`), and `cos 72° = φ⁻¹/2`
(`RH.GoldenDigamma.cos_two_pi_div_five_phi_vendored`); the twelve fifth units `RH.SeedShell.fifths` and the two kinds of step built on them,
`stepA` (`2 + ζ`) and `stepB` (`2 + ζ²`), with their squared lengths `normA` (`3 + 2φ`), `normB` (`5 − 2φ`) and `eleven_splits` (product 11);
the icosian coordinates (`R_re_vendored`, `R_mulRaw_vendored`, `R_twice_vendored`, `cv_add_vendored`, `units_normSq_one_vendored`); and the
twin square of shell 55, `RH.TwinLink.shell_is_twin_square` (`120 · (11 · 13 + 1)` icosians of squared length 11).

* `turn_normSq`: a step of length 2 then a turn by `θ` lands at squared distance `|2 + e^{iθ}|² = 5 + 4 cos θ`.
  `quat_turn_normSq`: the same for any unit quaternion `u`, `|2 + u|² = 5 + 4 Re u`: only the angle of `u` counts.
* `pentagon_step`, `pentagram_step`: `|2 + e^{2πi/5}|² = 3 + 2φ` and `|2 + e^{4πi/5}|² = 5 − 2φ`, from the two golden cosines.
  `turns_eleven`: their product is 11 (`eleven_splits`).
* `icosian_steps_are_turns`: every pentagon step of shell 55 has the squared length of the complex step by 72°, every pentagram step that
  of the step by 144° (`normA`, `normB`).
* `fifth_is_turn`, `square_doubles`, `steps_are_turns`: why. A fifth unit `ζ` has real part `cos 72°`, so in its own plane it is
  `e^{2πi/5}`; its square has real part `cos 144°`, the pentagram turn; `2 + ζ` and `2 + ζ²` are those two steps as quaternions.
* `turn_traces_golden`, `eleven_from_vieta`: the traces `2 cos 72° = φ − 1` and `2 cos 144° = −φ` are the two roots of `X² + X − 1`, and for
  any two numbers with sum `−1` and product `−1`, `(5 + 2a)(5 + 2b) = 11`.
* `norm_two_add_fifth`, `turns_are_norm`: `(2 + ζ)(2 + ζ²)(2 + ζ³)(2 + ζ⁴) = 11` for every fifth root of unity `ζ ≠ 1`, and at `e^{2πi/5}`
  the four factors pair into the two squared lengths: 11 is the norm of `2 + ζ₅` from `ℚ(ζ₅)`, `Φ₅(−2)`.
* `pentagram_twin`: the product of the two turns is 11, the lower twin of `(11, 13)`, and shell 55 holds `120 · (11 · 13 + 1)` icosians.

**What it teaches.** The 144 of shell 55 is twelve pentagon turns times twelve pentagram turns, and the pentagram turn is the square of the
pentagon turn: doubling 72° gives 144°. A step of two followed by either turn has squared length `5 + 4 cos θ`, and the two cosines are the
golden pair `(φ − 1)/2`, `−φ/2`, roots of one quadratic; Vieta makes the product of the two lengths 11 with no further input. That 11 is
`Φ₅(−2)`: the prime 11 splits completely in the field of fifth roots of unity because `11 ≡ 1 (mod 5)`, and `2 + ζ₅` is a prime above it.
So the pentagon's angle picks the twin 11, and the twin square `11 · 13 + 1 = 12²` counts the pairs of turns.

**Triviality check.** `turn_normSq` and `quat_turn_normSq` are the law of cosines; `eleven_from_vieta` is a line of algebra. What is
particular is that the icosian steps of shell 55 are exactly these turns (`steps_are_turns`, through the fifth units' coordinates and the
evenness of their squares, checked by the kernel on the twelve), and that the product of the two lengths is the cyclotomic norm 11.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open scoped goldenRatio

/-! ### The law of cosines for a step of two and a turn -/

/-- A step of length 2 and a turn by `θ`: `|2 + e^{iθ}|² = 5 + 4 cos θ`. -/
theorem turn_normSq (θ : ℝ) :
    Complex.normSq (2 + Complex.exp (θ * Complex.I)) = 5 + 4 * Real.cos θ := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  linear_combination Real.sin_sq_add_cos_sq θ

theorem two_add_re (u : Quaternion ℝ) : (2 + u).re = 2 + u.re := by rw [Quaternion.re_add]; rfl
theorem two_add_imI (u : Quaternion ℝ) : (2 + u).imI = u.imI := by rw [Quaternion.imI_add]; exact zero_add _
theorem two_add_imJ (u : Quaternion ℝ) : (2 + u).imJ = u.imJ := by rw [Quaternion.imJ_add]; exact zero_add _
theorem two_add_imK (u : Quaternion ℝ) : (2 + u).imK = u.imK := by rw [Quaternion.imK_add]; exact zero_add _

/-- The same for a unit quaternion: `|2 + u|² = 5 + 4 Re u`. Only the angle of `u` counts. -/
theorem quat_turn_normSq {u : Quaternion ℝ} (hu : Quaternion.normSq u = 1) :
    Quaternion.normSq (2 + u) = 5 + 4 * u.re := by
  rw [Quaternion.normSq_def'] at hu ⊢
  rw [two_add_re, two_add_imI, two_add_imJ, two_add_imK]
  linear_combination hu

/-! ### The two golden turns -/

theorem inv_phi : φ⁻¹ = φ - 1 := by
  rw [inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]

/-- `cos 72° = (φ − 1)/2`. -/
theorem cos_72 : Real.cos (2 * π / 5) = (φ - 1) / 2 := by
  rw [RH.GoldenDigamma.cos_two_pi_div_five_phi_vendored, inv_phi]

/-- **The pentagon step**: `|2 + e^{2πi/5}|² = 3 + 2φ`. -/
theorem pentagon_step : Complex.normSq (2 + Complex.exp (↑(2 * π / 5) * Complex.I)) = 3 + 2 * φ := by
  rw [turn_normSq, cos_72]; ring

/-- **The pentagram step**: `|2 + e^{4πi/5}|² = 5 − 2φ`. -/
theorem pentagram_step : Complex.normSq (2 + Complex.exp (↑(4 * π / 5) * Complex.I)) = 5 - 2 * φ := by
  rw [turn_normSq, RH.PentagonFour.cos_144]; ring

/-- **The product is 11.** -/
theorem turns_eleven :
    Complex.normSq (2 + Complex.exp (↑(2 * π / 5) * Complex.I)) *
      Complex.normSq (2 + Complex.exp (↑(4 * π / 5) * Complex.I)) = 11 := by
  rw [pentagon_step, pentagram_step, RH.SeedShell.eleven_splits]

/-! ### The icosian steps of shell 55 are these turns -/

open GoldenIcosian RH.SeedShell

/-- Every pentagon step `2 + ζ` of shell 55 has the squared length of the step by 72°, every pentagram step `2 + ζ²` that of the step
by 144°. -/
theorem icosian_steps_are_turns :
    (∀ s ∈ stepA, Quaternion.normSq (R φ s) = Complex.normSq (2 + Complex.exp (↑(2 * π / 5) * Complex.I))) ∧
    (∀ s ∈ stepB, Quaternion.normSq (R φ s) = Complex.normSq (2 + Complex.exp (↑(4 * π / 5) * Complex.I))) :=
  ⟨fun _ hs => by rw [normA hs, pentagon_step], fun _ hs => by rw [normB hs, pentagram_step]⟩

/-- A fifth unit is a unit quaternion of real part `cos 72°`: in its own plane, `e^{2πi/5}`. -/
theorem fifth_is_turn {z : Q8} (hz : z ∈ fifths) :
    Quaternion.normSq (R φ z) = 1 ∧ (R φ z).re = Real.cos (2 * π / 5) := by
  have hm := List.mem_filter.1 hz
  refine ⟨units_normSq_one_vendored φ goldenRatio_sq z hm.1, ?_⟩
  have hx : z.x0 = phiInvH := by simpa using hm.2
  rw [R_re_vendored, hx, cos_72]
  simp only [cv, phiInvH]
  push_cast; ring

/-- Squaring a unit quaternion doubles its angle. -/
theorem square_doubles {u : Quaternion ℝ} (hu : Quaternion.normSq u = 1) {θ : ℝ} (h : u.re = Real.cos θ) :
    Quaternion.normSq (u * u) = 1 ∧ (u * u).re = Real.cos (2 * θ) := by
  refine ⟨by rw [map_mul, hu, one_mul], ?_⟩
  rw [Quaternion.normSq_def'] at hu
  rw [Quaternion.re_mul, Real.cos_two_mul, ← h]
  linear_combination (-1 : ℝ) * hu

/-- The squares of the twelve fifth units have even coordinates, so halving them is exact. -/
theorem fifths_square_even : ∀ z ∈ fifths, (z.mulRaw z).half.twice = z.mulRaw z := by decide +kernel

theorem R_square {z : Q8} (hz : z ∈ fifths) : R φ (z.mulRaw z).half = R φ z * R φ z := by
  have h := R_twice_vendored φ (z.mulRaw z).half
  rw [fifths_square_even z hz, R_mulRaw_vendored φ goldenRatio_sq] at h
  have h2 := congrArg (fun q : Quaternion ℝ => (1 / 2 : ℝ) • q) h
  simp only [smul_smul] at h2
  norm_num at h2
  exact h2.symm

theorem R_addInt_two (p : Q8) : R φ (addInt 2 p) = 2 + R φ p := by
  ext
  · rw [two_add_re, R_re_vendored, R_re_vendored]
    simp only [addInt, cv_add_vendored]
    simp only [cv]; push_cast; ring
  · rw [two_add_imI]; rfl
  · rw [two_add_imJ]; rfl
  · rw [two_add_imK]; rfl

/-- **The steps are the turns.** For each fifth unit `ζ`: `2 + ζ` is the step and a turn by 72°, `2 + ζ²` the step and a turn by 144°,
and their squared lengths are `|2 + e^{2πi/5}|²` and `|2 + e^{4πi/5}|²`. -/
theorem steps_are_turns {z : Q8} (hz : z ∈ fifths) :
    R φ (addInt 2 z) = 2 + R φ z ∧ (R φ z).re = Real.cos (2 * π / 5) ∧
    R φ (addInt 2 (z.mulRaw z).half) = 2 + R φ z * R φ z ∧ (R φ z * R φ z).re = Real.cos (4 * π / 5) ∧
    Quaternion.normSq (R φ (addInt 2 z)) = Complex.normSq (2 + Complex.exp (↑(2 * π / 5) * Complex.I)) ∧
    Quaternion.normSq (R φ (addInt 2 (z.mulRaw z).half)) =
      Complex.normSq (2 + Complex.exp (↑(4 * π / 5) * Complex.I)) := by
  obtain ⟨h1, hre⟩ := fifth_is_turn hz
  obtain ⟨h1', hre'⟩ := square_doubles h1 hre
  have h45 : 2 * (2 * π / 5) = 4 * π / 5 := by ring
  rw [h45] at hre'
  refine ⟨R_addInt_two z, hre, by rw [R_addInt_two, R_square hz], hre', ?_, ?_⟩
  · rw [R_addInt_two, quat_turn_normSq h1, turn_normSq, hre]
  · rw [R_addInt_two, R_square hz, quat_turn_normSq h1', turn_normSq, hre']

/-! ### The golden pair of traces and Vieta -/

/-- `2 cos 72° = φ − 1` and `2 cos 144° = −φ` are the two roots of `X² + X − 1`. -/
theorem turn_traces_golden :
    (2 * Real.cos (2 * π / 5)) ^ 2 + 2 * Real.cos (2 * π / 5) - 1 = 0 ∧
    (2 * Real.cos (4 * π / 5)) ^ 2 + 2 * Real.cos (4 * π / 5) - 1 = 0 ∧
    2 * Real.cos (2 * π / 5) + 2 * Real.cos (4 * π / 5) = -1 ∧
    2 * Real.cos (2 * π / 5) * (2 * Real.cos (4 * π / 5)) = -1 := by
  rw [cos_72, RH.PentagonFour.cos_144]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 : ℝ) * goldenRatio_sq
  · linear_combination (1 : ℝ) * goldenRatio_sq
  · ring
  · linear_combination (-1 : ℝ) * goldenRatio_sq

/-- Two numbers with sum `−1` and product `−1`: `(5 + 2a)(5 + 2b) = 11`. -/
theorem eleven_from_vieta {a b : ℝ} (hs : a + b = -1) (hp : a * b = -1) : (5 + 2 * a) * (5 + 2 * b) = 11 := by
  linear_combination 10 * hs + 4 * hp

/-! ### 11 is the norm of `2 + ζ₅` -/

/-- `Φ₅(−2) = 11`: for every fifth root of unity `ζ ≠ 1`, `(2 + ζ)(2 + ζ²)(2 + ζ³)(2 + ζ⁴) = 11`. -/
theorem norm_two_add_fifth {ζ : ℂ} (h : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    (2 + ζ) * (2 + ζ ^ 2) * (2 + ζ ^ 3) * (2 + ζ ^ 4) = 11 := by
  linear_combination (5 + 3 * ζ + 4 * ζ ^ 3 + ζ ^ 5 + ζ ^ 6) * h

/-- At `ζ = e^{2πi/5}` the four factors pair, `ζ` with `ζ⁴ = ζ̄` and `ζ²` with `ζ³ = ζ̄²`, into the squared lengths of the two turns. -/
theorem turns_are_norm :
    ((Complex.normSq (2 + Complex.exp (↑(2 * π / 5) * Complex.I)) *
      Complex.normSq (2 + Complex.exp (↑(4 * π / 5) * Complex.I)) : ℝ) : ℂ) =
    (2 + Complex.exp (↑(2 * π / 5) * Complex.I)) * (2 + Complex.exp (↑(2 * π / 5) * Complex.I) ^ 2) *
      (2 + Complex.exp (↑(2 * π / 5) * Complex.I) ^ 3) * (2 + Complex.exp (↑(2 * π / 5) * Complex.I) ^ 4) := by
  set ζ := Complex.exp (↑(2 * π / 5) * Complex.I) with hζ
  have hpow : ∀ k : ℕ, ζ ^ k = Complex.exp (↑(k * (2 * π / 5)) * Complex.I) := by
    intro k; rw [hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hconj : ∀ θ : ℝ, (starRingEnd ℂ) (Complex.exp (↑θ * Complex.I)) = Complex.exp (↑(-θ) * Complex.I) := by
    intro θ; rw [← Complex.exp_conj]; congr 1; simp
  have hshift : ∀ θ : ℝ, Complex.exp (↑(-θ) * Complex.I) = Complex.exp (↑(2 * π - θ) * Complex.I) := by
    intro θ
    rw [show (↑(2 * π - θ) : ℂ) * Complex.I = ↑(-θ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have h4 : ζ ^ 4 = (starRingEnd ℂ) ζ := by
    rw [hpow, hζ, hconj, hshift]; congr 2; push_cast; ring
  have h3 : ζ ^ 3 = (starRingEnd ℂ) (ζ ^ 2) := by
    rw [hpow, hpow, hconj, hshift]; congr 2; push_cast; ring
  have h2 : ζ ^ 2 = Complex.exp (↑(4 * π / 5) * Complex.I) := by
    rw [hpow]; congr 2; push_cast; ring
  rw [Complex.ofReal_mul, ← Complex.mul_conj, ← Complex.mul_conj, ← h2, map_add, map_add, map_ofNat, ← h4, ← h3]
  ring

/-! ### The twin -/

/-- **The 144° turn in the twin link.** The product of the pentagon and pentagram steps is 11, the lower twin of `(11, 13)`; it is the norm
`Φ₅(−2)` of `2 + ζ₅`; and shell 55 holds `120 · (11 · 13 + 1)` icosians of squared length 11, one for each pentagon turn, pentagram
turn and unit. -/
theorem pentagram_twin :
    Complex.normSq (2 + Complex.exp (↑(2 * π / 5) * Complex.I)) *
      Complex.normSq (2 + Complex.exp (↑(4 * π / 5) * Complex.I)) = 11 ∧
    Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 * 13 + 1 = (11 + 1) ^ 2 ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (11 * 13 + 1) :=
  ⟨turns_eleven, by norm_num, by norm_num, by norm_num, shell_is_twin_square.1⟩

end RH.TwinLink
