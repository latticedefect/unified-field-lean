import Vendor.Whole.Dec25.BareCoupling.BareCoupling

/-!
# The geometric shift of a bare coupling

Tom, 2026-12-25: "take it as a hint there is a gemoetric push for this".

`BareCoupling.lean` takes the bare coupling of a force from a prime, at the Planck length. It treated the photon as a flat `U(1)`,
with no change between the lattice coupling and the `MS-bar` one. But `1/α = 1/α_Y + 1/α_2`, and `α_2` belongs to `SU(2)`, a curved
group, whose lattice coupling does change.

* **The steps are the document's numbers.** `exp_neg_two_tension`: `e^{−2 · tension}` of the step at `q` is `4q/(q + 1)²`, the share
  of a wave that crosses between two media of impedances `1` and `q`. At the prime `2` it is `8/9`: `em_nine_eighths`,
  `1/α = 4π / log(9/8)`, the `9/8` impedance mismatch of `docs/DERIVATION_CHAIN_CLEAN.md` (§2.1.3, §3.1.12). At the prime `3` it is
  `3/4`: `strong_four_thirds`, `1/α_s = 4π · (4/3) / log(4/3)`, where both `4/3` are equal numbers from two sources, the Casimir of a
  quark and the step. `casimir_eq_iff`: `(N + 1)²/(4N) = (N² − 1)/(2N)` exactly at `N = 3`.
* **The shift is geometry.** `wilsonShift κ N = 4π (κ N − 1/(8N))` is the known one-loop change for Wilson's weight (`κ = 0.16995599…`,
  cited). Going from Wilson's weight to the heat kernel takes off the quartic term of the plaquette and puts back the curvature
  `N/24` of the group. **`heatShift_eq`**: what is left is `4π (κ − 1/24) N`. The terms in `1/N` cancel, so the shift is `N` times
  one number, and it is zero for a flat group.
* `em_at_Z_shifted`: with the shift of `SU(2)`, `125.7 < 1/α(M_Z) < 126.9` at one loop. Measured: `127.95`.

**What is not proved.** The formula for the change of weight (`heatShift` as defined) is the standard one-loop argument done by hand:
the quartic term at half the two-dimensional fluctuation, and the Jacobian `∏ (α/2)/sin(α/2)` of the heat kernel. `κ` is cited. There
is no matter in it. The reading of the forces is that of `BareCoupling.lean`. Computed with two loops, not in Lean: at the Planck
length EM is `103.5` against `104.2` and the strong force `53.4` against `52.9`; so `1/α(0) = 136.3` against `137.04`, and
`α_s(M_Z) = 0.111` against `0.118`. The weak force still has no prime.

**Is it trivial?** `heatShift_eq` is algebra in `N`; that the `1/N` terms of two separate sources cancel is the content.
`casimir_eq_iff` is a quadratic equation.
-/

set_option autoImplicit false

namespace RH.BareCoupling

open Real

/-- **The step is a transmission**: `e^{−2 · tension} = 4q/(q + 1)²`. -/
theorem exp_neg_two_tension {q : ℝ} (hq : 0 < q) : exp (-(2 * stepTension q)) = 4 * q / (q + 1) ^ 2 := by
  rw [stepTension_half hq, mul_div_cancel₀ _ (two_ne_zero), ← log_inv, exp_log (by positivity), inv_div]

theorem bareInv_eq_log (C : ℝ) {q : ℝ} (hq : 0 < q) : bareInv C q = 4 * π * C / log ((q + 1) ^ 2 / (4 * q)) := by
  rw [bareInv, stepTension_half hq, div_div_eq_mul_div]
  ring

/-- **Electromagnetism from the `9/8`.** -/
theorem em_nine_eighths : bareInv 1 2 = 4 * π / log (9 / 8) := by
  rw [bareInv_eq_log 1 (by norm_num)]; norm_num

/-- **The strong force from the `4/3`.** -/
theorem strong_four_thirds : bareInv (4 / 3) 3 = 4 * π * (4 / 3) / log (4 / 3) := by
  rw [bareInv_eq_log (4 / 3) (by norm_num)]; norm_num

/-- **Only three colours make the step at `N` and the Casimir of the quark of `SU(N)` one number.** -/
theorem casimir_eq_iff {N : ℝ} (hN : 1 < N) : (N + 1) ^ 2 / (4 * N) = (N ^ 2 - 1) / (2 * N) ↔ N = 3 := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N + 1 ≠ 0 := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have h2 : (2 * N * (N + 1)) * (N - 3) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · linarith
  · rintro rfl; norm_num

/-- The one-loop change from the coupling of Wilson's weight to the `MS-bar` one, for `SU(N)` without matter. -/
noncomputable def wilsonShift (κ N : ℝ) : ℝ := 4 * π * (κ * N - 1 / (8 * N))

/-- The same for the heat kernel: without the quartic term of Wilson's weight, `(4 C − 1/N)/24` with `C = (N² − 1)/(2N)`, and with
the curvature `N/24` of the group. -/
noncomputable def heatShift (κ N : ℝ) : ℝ :=
  wilsonShift κ N - 4 * π * ((4 * ((N ^ 2 - 1) / (2 * N)) - 1 / N) / 24 - N / 24)

/-- **For the heat kernel the shift is `N` times one number.** -/
theorem heatShift_eq (κ : ℝ) {N : ℝ} (hN : N ≠ 0) : heatShift κ N = 4 * π * (κ - 1 / 24) * N := by
  unfold heatShift wilsonShift
  field_simp
  ring

/-- **The shifts of the weak and the strong group are as `2` to `3`.** -/
theorem shift_two_three (κ : ℝ) : 3 * heatShift κ 2 = 2 * heatShift κ 3 := by
  rw [heatShift_eq κ two_ne_zero, heatShift_eq κ three_ne_zero]; ring

theorem shift_two_bounds {κ : ℝ} (h1 : 0.16995 < κ) (h2 : κ < 0.16996) : 3.22 < heatShift κ 2 ∧ heatShift κ 2 < 3.23 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  rw [heatShift_eq κ two_ne_zero]
  constructor <;> nlinarith

theorem shift_three_bounds {κ : ℝ} (h1 : 0.16995 < κ) (h2 : κ < 0.16996) : 4.83 < heatShift κ 3 ∧ heatShift κ 3 < 4.85 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  rw [heatShift_eq κ three_ne_zero]
  constructor <;> nlinarith

/-- **Electromagnetism at the `Z`, with the shift of the weak group**: `125.7 < 1/α < 126.9`. Measured: `127.95`. -/
theorem em_at_Z_shifted {L κ : ℝ} (h1 : 39.43 < L) (h2 : L < 39.44) (k1 : 0.16995 < κ) (k2 : κ < 0.16996) :
    125.7 < runDown (-(11 / 3)) L (bareInv 1 2 - heatShift κ 2) ∧
      runDown (-(11 / 3)) L (bareInv 1 2 - heatShift κ 2) < 126.9 := by
  obtain ⟨e1, e2⟩ := em_at_Z h1 h2
  obtain ⟨s1, s2⟩ := shift_two_bounds k1 k2
  have e : runDown (-(11 / 3)) L (bareInv 1 2 - heatShift κ 2) =
      runDown (-(11 / 3)) L (bareInv 1 2) - heatShift κ 2 := by unfold runDown; ring
  rw [e]
  constructor <;> linarith

/-- The strong force at the `Z` with its own shift, `strong_at_Z` with the number `m` supplied. -/
theorem strong_at_Z_shifted {L κ : ℝ} (h1 : 39.43 < L) (h2 : L < 39.44) (k1 : 0.16995 < κ) (k2 : κ < 0.16996) :
    9.1 < runDown 7 L (bareInv (4 / 3) 3 - heatShift κ 3) ∧ runDown 7 L (bareInv (4 / 3) 3 - heatShift κ 3) < 10 :=
  strong_at_Z h1 h2 (shift_three_bounds k1 k2).1 (shift_three_bounds k1 k2).2

end RH.BareCoupling

#print axioms RH.BareCoupling.exp_neg_two_tension
#print axioms RH.BareCoupling.casimir_eq_iff
#print axioms RH.BareCoupling.heatShift_eq
#print axioms RH.BareCoupling.em_at_Z_shifted
#print axioms RH.BareCoupling.strong_at_Z_shifted
