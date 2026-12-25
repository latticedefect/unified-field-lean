import Mathlib
import Vendor.Whole.Dec18.SethWilsonNotes.WilsonLoops

/-!
# The coupling of a prime is a bare coupling

Tom, 2026-12-25: "why don't you try something"; "coreeciton are vaccum renormalization or something"; "its abou a year old.. but I
think it hints at the slutiong THINK".

`docs/DERIVATION_CHAIN_CLEAN.md` (January 2026) puts a lattice at the Planck length and gives each force one number, with corrections
it reads as vacuum loops. The thesis names the electromagnetic force at the Hecke prime `2` and the strong force at `3`
(`Framework/YangMills/FourCondensates.lean`). The question tried here: is there one rule, the same formula at both primes, that gives
`1/137` and `0.118`?

**1. No fixed rule on the two matrices does it** (`WalkCounts.lean`). `walk_le`: `Tr B₂(167)^k ≤ Tr B₃(167)^k` at every length `k`. So
(`no_walk_rule`) no increasing function of the number of closed walks, at any one length, is at least `137` at the prime `2` and
at most `9` at the prime `3`. The measured inverse couplings fall from `2` to `3`; the walk counts rise.

**2. The coupling the tree gives a prime falls.** Match one plaquette of the heat-kernel weight, `e^{−g² C/2}` in the fundamental
representation of Casimir `C`, to the Ramanujan step `2√q/(q + 1)`. `bareInv C q = 2πC / log((q + 1)/(2√q))` is then `4π/g²`
(`bareInv_spec`). The denominator is the string tension of the tree's bridge coupling (`stepTension_eq_tension`) and
`log cosh` of the rapidity of the step (`stepTension_eq_log_cosh`). `bareInv_strictAnti`: it falls with the prime.
* `em_bare`: `106 < bareInv 1 2 < 107` (`U(1)`, charge one, the prime `2`).
* `strong_bare`: `58.0 < bareInv (4/3) 3 < 58.6` (`SU(3)`, Casimir `4/3`, the prime `3`).

**3. Read at the Planck length and renormalised down.** `runDown b L x = x − b L/(2π)` is one-loop running over `L = log(M_P/M_Z)`,
with the Standard Model's coefficients: `b = −11/3` for `1/α` and `b = 7` for `1/α_s`; `m` is the change from the lattice coupling to
the `MS-bar` one. The hypotheses of the two theorems are those measured or cited numbers.
* `em_at_Z`: `129 < 1/α(M_Z) < 130.1`. Measured: `127.95`.
* `strong_at_Z`: `9.1 < 1/α_s(M_Z) < 10`, so `0.100 < α_s < 0.110`. Measured: `0.1180 ± 0.0009`, `1/α_s = 8.47`.

**What is not proved, and what does not fit.** That the coupling of a force is `bareInv` at a prime is a reading, not a theorem; so
are the Planck length as the spacing and the choice of the heat-kernel weight. Neither value is within the measured error. Computed
with two loops, not in Lean: `1/α(0) = 139.5` against `137.036`, `α_s(M_Z) = 0.111` against `0.118`. With Wilson's weight in place of
the heat kernel: `143.0` and `0.086`. `α_s` moves between `0.093` and `0.130` as the spacing goes from the reduced Planck length to
`1/π` of the Planck length. A random pair of bare values, with those
choices of spacing and weight allowed, lands this close about once in a thousand; of the primes up to `13` only the pair `(2, 3)` is
within 5% on both. The weak force fails: `SU(2)` at the prime `5` gives `12.8` at the Planck length, where the measured
coupling runs to `49.1`, and no prime gives it. The number `m` for the heat kernel is a one-loop estimate made for this file from the
known value for Wilson's weight, with no quarks in it.

**Is it trivial?** `bareInv` is a definition, and its value at a prime is arithmetic of logarithms. `walk_le` is a statement about two
given integer matrices.
-/

set_option autoImplicit false

namespace RH.BareCoupling

open Real RH.BoostRotation RH.ClassGaugeBridge RH.WilsonLoops

/-! ## 2. The bare coupling of a prime -/

/-- The tension of one step at `q`: minus the logarithm of the Ramanujan ratio `2√q/(q + 1)`. -/
noncomputable def stepTension (q : ℝ) : ℝ := log ((q + 1) / (2 * √q))

theorem stepTension_eq_tension {q : ℝ} (hq : 1 < q) : stepTension q = tension 1 (couplingStar q) :=
  (tension_one_couplingStar hq).symm

theorem stepTension_eq_log_cosh {q : ℝ} (hq : 0 < q) : stepTension q = log (cosh (rapidity q)) := by
  rw [stepTension, cosh_rapidity hq]

theorem stepTension_pos {q : ℝ} (hq : 1 < q) : 0 < stepTension q := by
  rw [stepTension_eq_log_cosh (by linarith)]
  refine log_pos (one_lt_cosh.2 ?_)
  have := log_pos hq
  unfold rapidity
  positivity

theorem stepTension_strictMono : StrictMonoOn stepTension (Set.Ioi 1) := by
  intro a ha b hb hab
  have ha' : (1 : ℝ) < a := ha
  have hb' : (1 : ℝ) < b := hb
  rw [stepTension_eq_log_cosh (by linarith), stepTension_eq_log_cosh (by linarith)]
  refine log_lt_log (cosh_pos _) (cosh_lt_cosh.2 ?_)
  have h1 := log_pos ha'
  have h2 := log_lt_log (by linarith) hab
  unfold rapidity
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
  linarith

/-- `4π/g²` for the heat-kernel weight whose fundamental plaquette, of Casimir `C`, is the Ramanujan step at `q`. -/
noncomputable def bareInv (C q : ℝ) : ℝ := 2 * π * C / stepTension q

/-- **What `bareInv` is**: at `g² = 4π / bareInv C q` the plaquette `e^{−g² C/2}` is `2√q/(q + 1)`. -/
theorem bareInv_spec {C q : ℝ} (hC : 0 < C) (hq : 1 < q) :
    exp (-(4 * π / bareInv C q * C / 2)) = 2 * √q / (q + 1) := by
  have ht := stepTension_pos hq
  have h : 4 * π / bareInv C q * C / 2 = stepTension q := by
    unfold bareInv
    have := pi_pos
    field_simp
    ring
  have hs : 0 < √q := sqrt_pos.2 (by linarith)
  rw [h, stepTension, ← log_inv, exp_log (by positivity), inv_div]

/-- **The larger the prime, the stronger the bare coupling.** -/
theorem bareInv_strictAnti {C : ℝ} (hC : 0 < C) : StrictAntiOn (bareInv C) (Set.Ioi 1) := by
  intro a ha b hb hab
  have := pi_pos
  exact div_lt_div_of_pos_left (by positivity) (stepTension_pos ha) (stepTension_strictMono ha hb hab)

theorem stepTension_half {q : ℝ} (hq : 0 < q) : stepTension q = log ((q + 1) ^ 2 / (4 * q)) / 2 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have h : (q + 1) ^ 2 / (4 * q) = ((q + 1) / (2 * √q)) ^ 2 := by
    rw [div_pow, mul_pow, sq_sqrt hq.le]; norm_num
  rw [stepTension, h, log_pow]
  push_cast; ring

/-- A power of two below a power of `x` bounds `log x` below. -/
theorem lt_log_of_pow {x : ℝ} {a b : ℕ} (hb : 0 < b) (h : (2 : ℝ) ^ a < x ^ b) : a / b * log 2 < log x := by
  have h1 := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at h1
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_mul_eq_mul_div, div_lt_iff₀ hb']
  linarith

theorem log_lt_of_pow {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b) (h : x ^ b < (2 : ℝ) ^ a) : log x < a / b * log 2 := by
  have h1 := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at h1
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_mul_eq_mul_div, lt_div_iff₀ hb']
  linarith

/-- **Electromagnetism at the prime `2`**: the bare inverse coupling is between `106` and `107`. -/
theorem em_bare : 106 < bareInv 1 2 ∧ bareInv 1 2 < 107 := by
  have h1 : (10 : ℕ) / (59 : ℕ) * log 2 < log (9 / 8) := lt_log_of_pow (by norm_num) (by norm_num)
  have h2 : log (9 / 8) < (17 : ℕ) / (100 : ℕ) * log 2 := log_lt_of_pow (by norm_num) (by norm_num) (by norm_num)
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  push_cast at h1 h2
  have hs : stepTension 2 = log (9 / 8) / 2 := by rw [stepTension_half (by norm_num)]; norm_num
  have hpos : 0 < log (9 / 8 : ℝ) / 2 := by linarith
  rw [bareInv, hs]
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- **The strong force at the prime `3`**: the bare inverse coupling is between `58` and `58.6`. -/
theorem strong_bare : 58 < bareInv (4 / 3) 3 ∧ bareInv (4 / 3) 3 < 58.6 := by
  have h1 : (12 : ℕ) / (29 : ℕ) * log 2 < log (4 / 3) := lt_log_of_pow (by norm_num) (by norm_num)
  have h2 : log (4 / 3) < (5 : ℕ) / (12 : ℕ) * log 2 := log_lt_of_pow (by norm_num) (by norm_num) (by norm_num)
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  push_cast at h1 h2
  have hs : stepTension 3 = log (4 / 3) / 2 := by rw [stepTension_half (by norm_num)]; norm_num
  have hpos : 0 < log (4 / 3 : ℝ) / 2 := by linarith
  rw [bareInv, hs]
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-! ## 3. Renormalised from the Planck length to the mass of the `Z` -/

/-- One-loop running of an inverse coupling down over the logarithm `L` of the ratio of scales. -/
noncomputable def runDown (b L x : ℝ) : ℝ := x - b * L / (2 * π)

/-- **Electromagnetism at the `Z`**, from the prime `2` at the Planck length: `129 < 1/α < 130.1`. Measured: `127.95`. -/
theorem em_at_Z {L : ℝ} (h1 : 39.43 < L) (h2 : L < 39.44) :
    129 < runDown (-(11 / 3)) L (bareInv 1 2) ∧ runDown (-(11 / 3)) L (bareInv 1 2) < 130.1 := by
  obtain ⟨e1, e2⟩ := em_bare
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hp : 0 < 2 * π := by linarith
  have r1 : 23 < 11 / 3 * L / (2 * π) := by rw [lt_div_iff₀ hp]; linarith
  have r2 : 11 / 3 * L / (2 * π) < 23.1 := by rw [div_lt_iff₀ hp]; linarith
  have e : runDown (-(11 / 3)) L (bareInv 1 2) = bareInv 1 2 + 11 / 3 * L / (2 * π) := by unfold runDown; ring
  rw [e]
  constructor <;> linarith

/-- **The strong force at the `Z`**, from the prime `3` at the Planck length: `9.1 < 1/α_s < 10`. Measured: `8.47`. -/
theorem strong_at_Z {L m : ℝ} (h1 : 39.43 < L) (h2 : L < 39.44) (m1 : 4.83 < m) (m2 : m < 4.85) :
    9.1 < runDown 7 L (bareInv (4 / 3) 3 - m) ∧ runDown 7 L (bareInv (4 / 3) 3 - m) < 10 := by
  obtain ⟨e1, e2⟩ := strong_bare
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hp : 0 < 2 * π := by linarith
  have r1 : 43.92 < 7 * L / (2 * π) := by rw [lt_div_iff₀ hp]; linarith
  have r2 : 7 * L / (2 * π) < 43.95 := by rw [div_lt_iff₀ hp]; linarith
  unfold runDown
  constructor <;> linarith

end RH.BareCoupling

#print axioms RH.BareCoupling.bareInv_spec
#print axioms RH.BareCoupling.bareInv_strictAnti
#print axioms RH.BareCoupling.em_at_Z
#print axioms RH.BareCoupling.strong_at_Z
