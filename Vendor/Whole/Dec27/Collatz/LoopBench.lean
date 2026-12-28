import Vendor.Whole.Dec27.Collatz.Holonomy
import Vendor.Whole.Dec27.Collatz.FiveLevels
import Vendor.Whole.Dec25.RootIILimit.TouchHeat

/-!
# The loop's bench, and the same-count cycle test

Tom, 2026-12-28: "okay see if it wires elsewhere in the proof", then "Both in Lean. Lean the loop's bench boost and the same-count
cycle test, build, push".

**What was there.** In the proof path (`LIVE_PROOF.md` §3): a mode of the lattice is one of Penrose's benches, an element of
`SL(2, ℝ)` whose flips lie between the boost of its trace and the vacuum's boost, `boost l q = l²/(4q) − 1`
(`RH.GravityLaw.RootIILimit.Heat.boost`, `bench_chain`, `boost_cosh`, `boost_heckePair_real`: the value `q^ρ + q^{1−ρ}` has boost
`sinh²((ρ − ½) log q)`); the band `λ² ≤ 4q` (`RH.WaveDoors.Band`) is Ramanujan's. In §2, the tests every attack on the gap must pass:
`U(1)`, "any proof must be nonabelian", and the glued hole that "keeps the traces only" (`hole_is_blind`). For Collatz: the holonomy
`H = (3^m S; 0 2^K)` (`holo_eq`), every trace of which sees only the counts (`holo_trace_eq_of_count`); `slope_line`; `logForm`
(`Λ = K log 2 − m log 3`) with `exp_logForm`; `pattern_cycle_iff`.

**The bench** (§1). `tr H = 3^m + 2^K`, `det H = 3^m 2^K` (`holo_trace`, `holo_det`).
* **`loop_boost`**: `boost (tr H) (det H) = sinh²(Λ/2)`.
* **`loop_boost_vacuum`**: it is the vacuum's boost at `e^Λ`, `boost (e^Λ + 1) e^Λ`, the upper end of `bench_chain` at the time `Λ`:
  `H/3^m` has the eigenvalues `1` and `e^Λ = 2^K/3^m` and the trace of the vacuum's value.
* **`loop_outside_band`**: for `K ≥ 1` the loop is outside the band, `(tr H)² > 4 det H`, its boost positive: every loop is a
  hyperbolic bench, never a rotation (`slope_line`).
* **`loop_trace_heckePair`**, **`loop_boost_rho`**: the trace is the real Hecke pair `q^ρ + q^{1−ρ}` at `q = 2^K 3^m`,
  `ρ = K log 2/log q`, and the boost is `sinh²((ρ − ½) log q)`, as `boost_heckePair_real` has it; **`loop_rho_ne_half`**: `ρ` is
  never on the critical line.

**The same-count test** (§2). `pat1010` (odd, even, odd, even) and `pat0110` (even, odd, odd, even), four steps, two odd each.
**`same_count_test`**: they have the same counts, the same trace of every power of the holonomy, and the same `det(1 − X H)`; the
first carries a whole-number cycle (`1 → 2 → 1`, twice; `7 ∣ 7`), the second does not (`7 ∤ 10`). **`no_count_criterion`**: no
predicate of `(K, m)` decides which contracting patterns carry cycles. **`no_trace_criterion`**: none of the traces of the powers of the
holonomy with its one-loop factor either.

**What it teaches.** On the proof path's own terms a Collatz loop is a bench at the time `Λ`, with the vacuum's boost there,
`sinh²(Λ/2)`, outside the band at every length: the hyperbolic case of `bench_chain`, with `ρ` off the critical line by `Λ/(2 log q)`.
And the test the record sets an attack on the gap, that it must see what does not commute, has its Collatz form as a theorem: two
patterns with equal counts and equal traces, one a cycle and one not; whatever decides a cycle sees the order of the steps.

**Triviality check.** `loop_boost` is `(a + d)²/(4ad) − 1 = (d − a)²/(4ad)` with `d/a = e^Λ`; `loop_outside_band` is
`2^K ≠ 3^m`; the test is two four-step computations and `pattern_cycle_iff`. **Not here:** a bound on `Λ` for a cycle beyond the
tree's; any invariant that sees the corner.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Real
open RH.GravityLaw.RootIILimit.Heat (boost)

/-! ## 1. The loop's bench -/

theorem holo_trace (ε : ℕ → Bool) (K : ℕ) : (holo ε K).trace = 3 ^ patOdd ε K + 2 ^ K := by
  rw [holo_eq, Matrix.trace_fin_two]
  simp

theorem holo_det (ε : ℕ → Bool) (K : ℕ) : (holo ε K).det = 3 ^ patOdd ε K * 2 ^ K := by
  rw [holo_eq]
  convert Matrix.det_fin_two_of ((3 : ℤ) ^ patOdd ε K) (patGap ε K : ℤ) 0 (2 ^ K) using 2
  ring

/-- **The loop's boost is `sinh²(Λ/2)`.** -/
theorem loop_boost (ε : ℕ → Bool) (K : ℕ) :
    boost (((holo ε K).trace : ℤ) : ℝ) (((holo ε K).det : ℤ) : ℝ) = sinh (logForm K (patOdd ε K) / 2) ^ 2 := by
  rw [holo_trace, holo_det]
  push_cast
  set m := patOdd ε K
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  have hL : exp (logForm K m) = 2 ^ K / 3 ^ m := exp_logForm K m
  set y := exp (logForm K m / 2) with hydef
  have hy0 : 0 < y := Real.exp_pos _
  have hy2 : y ^ 2 = 2 ^ K / 3 ^ m := by
    rw [hydef, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (logForm K m / 2) = logForm K m by push_cast; ring, hL]
  have hR : ((y - y⁻¹) / 2) ^ 2 = (y ^ 2 + (y ^ 2)⁻¹ - 2) / 4 := by
    field_simp
    ring
  rw [boost, Real.sinh_eq, Real.exp_neg, ← hydef, hR, hy2]
  field_simp
  ring

/-- **It is the vacuum's boost at `e^Λ`**, the upper end of `bench_chain` at the time `Λ`. -/
theorem loop_boost_vacuum (ε : ℕ → Bool) (K : ℕ) :
    boost (((holo ε K).trace : ℤ) : ℝ) (((holo ε K).det : ℤ) : ℝ) =
      boost (exp (logForm K (patOdd ε K)) + 1) (exp (logForm K (patOdd ε K))) := by
  rw [holo_trace, holo_det, exp_logForm]
  push_cast
  set m := patOdd ε K
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  rw [boost, boost]
  field_simp
  ring

/-- **Every loop is outside the band**: for `K ≥ 1`, `(tr H)² > 4 det H` and the boost is positive. -/
theorem loop_outside_band (ε : ℕ → Bool) {K : ℕ} (hK : 0 < K) :
    ¬ RH.WaveDoors.Band (((holo ε K).trace : ℤ) : ℝ) (((holo ε K).det : ℤ) : ℝ) ∧
      0 < boost (((holo ε K).trace : ℤ) : ℝ) (((holo ε K).det : ℤ) : ℝ) := by
  rw [holo_trace, holo_det]
  push_cast
  set m := patOdd ε K
  have hne : (2 : ℝ) ^ K ≠ 3 ^ m := by exact_mod_cast RH.TwoLogs.two_pow_ne_three_pow' (b₂ := m) hK
  have hsq : 0 < ((2 : ℝ) ^ K - 3 ^ m) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  have e : boost (3 ^ m + 2 ^ K) (3 ^ m * 2 ^ K) = ((2 : ℝ) ^ K - 3 ^ m) ^ 2 / (4 * (3 ^ m * 2 ^ K)) := by
    rw [boost]; field_simp; ring
  refine ⟨fun hb => ?_, ?_⟩
  · unfold RH.WaveDoors.Band at hb
    nlinarith
  · rw [e]
    exact div_pos hsq (by positivity)

/-- The loop's Hecke parameter: `ρ = K log 2 / log (2^K 3^m)`. -/
def loopRho (K m : ℕ) : ℝ := (K * log 2) / (K * log 2 + m * log 3)

theorem loop_logq {K m : ℕ} : log ((2 : ℝ) ^ K * 3 ^ m) = K * log 2 + m * log 3 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

theorem loop_logq_pos {K m : ℕ} (hK : 0 < K) : 0 < (K : ℝ) * log 2 + m * log 3 := by
  have h2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have h3 : 0 ≤ log (3 : ℝ) := (Real.log_pos (by norm_num)).le
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have : (0 : ℝ) ≤ m * log 3 := mul_nonneg (Nat.cast_nonneg m) h3
  nlinarith

/-- **The loop's trace is the real Hecke pair** `q^ρ + q^{1−ρ}` at `q = 2^K 3^m`. -/
theorem loop_trace_heckePair (ε : ℕ → Bool) {K : ℕ} (hK : 0 < K) :
    (((holo ε K).trace : ℤ) : ℝ) = ((2 : ℝ) ^ K * 3 ^ patOdd ε K) ^ loopRho K (patOdd ε K) +
      ((2 : ℝ) ^ K * 3 ^ patOdd ε K) ^ (1 - loopRho K (patOdd ε K)) := by
  rw [holo_trace]
  push_cast
  set m := patOdd ε K
  have hD := loop_logq_pos (m := m) hK
  have hq : (0 : ℝ) < 2 ^ K * 3 ^ m := by positivity
  rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hq, loop_logq, loopRho]
  have e1 : ((K : ℝ) * log 2 + m * log 3) * ((K * log 2) / (K * log 2 + m * log 3)) = K * log 2 := by
    field_simp
  have e2 : ((K : ℝ) * log 2 + m * log 3) * (1 - (K * log 2) / (K * log 2 + m * log 3)) = m * log 3 := by
    field_simp; ring
  rw [e1, e2, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_log (by positivity), add_comm]

/-- **The boost in the Hecke parameter**: `sinh²((ρ − ½) log q)`, as `boost_heckePair_real` has it. -/
theorem loop_boost_rho (ε : ℕ → Bool) {K : ℕ} (hK : 0 < K) :
    boost (((holo ε K).trace : ℤ) : ℝ) (((holo ε K).det : ℤ) : ℝ) =
      sinh ((loopRho K (patOdd ε K) - 1 / 2) * log ((2 : ℝ) ^ K * 3 ^ patOdd ε K)) ^ 2 := by
  rw [loop_boost, loop_logq, loopRho]
  have hD := loop_logq_pos (m := patOdd ε K) hK
  congr 2
  rw [logForm]
  field_simp
  ring

/-- **The loop's Hecke parameter is never on the critical line.** -/
theorem loop_rho_ne_half {K : ℕ} (m : ℕ) (hK : 0 < K) : loopRho K m ≠ 1 / 2 := by
  intro h
  have hD := loop_logq_pos (m := m) hK
  rw [loopRho, div_eq_iff hD.ne'] at h
  have h' : ((K : ℤ) : ℝ) * log 2 = ((m : ℤ) : ℝ) * log 3 := by push_cast; linarith
  have := (slope_line K m h').1
  omega

/-! ## 2. The same-count cycle test -/

/-- Odd, even, odd, even. -/
def pat1010 (i : ℕ) : Bool := decide (i % 2 = 0)

/-- Even, odd, odd, even. -/
def pat0110 (i : ℕ) : Bool := decide (i = 1 ∨ i = 2)

theorem test_counts : patOdd pat1010 4 = 2 ∧ patOdd pat0110 4 = 2 := by
  constructor <;> decide

theorem test_gaps : patGap pat1010 4 = 7 ∧ patGap pat0110 4 = 10 := by
  constructor <;> decide

theorem test_lt : 3 ^ patOdd pat1010 4 < 2 ^ 4 ∧ 3 ^ patOdd pat0110 4 < 2 ^ 4 := by
  rw [test_counts.1, test_counts.2]; norm_num

/-- **The same-count test**: two patterns with the same counts, the same traces of every power of the holonomy and the same
one-loop factor; the first carries a whole-number cycle, the second does not. -/
theorem same_count_test :
    patOdd pat1010 4 = patOdd pat0110 4 ∧
      (∀ j, ((holo pat1010 4) ^ j).trace = ((holo pat0110 4) ^ j).trace) ∧
      (holo pat1010 4).charpolyRev = (holo pat0110 4).charpolyRev ∧
      (∃ N : ℕ, orbit N 4 = N ∧ ∀ i < 4, (orbit N i % 2 = 1 ↔ pat1010 i = true)) ∧
      ¬ (∃ N : ℕ, orbit N 4 = N ∧ ∀ i < 4, (orbit N i % 2 = 1 ↔ pat0110 i = true)) := by
  have hc : patOdd pat1010 4 = patOdd pat0110 4 := by rw [test_counts.1, test_counts.2]
  obtain ⟨ht, hp⟩ := holo_trace_eq_of_count hc
  refine ⟨hc, ht, hp, ?_, ?_⟩
  · rw [pattern_cycle_iff pat1010 test_lt.1, test_counts.1, test_gaps.1]
    norm_num
  · rw [pattern_cycle_iff pat0110 test_lt.2, test_counts.2, test_gaps.2]
    norm_num

/-- **No predicate of the counts decides which contracting patterns carry cycles.** -/
theorem no_count_criterion : ¬ ∃ P : ℕ → ℕ → Prop, ∀ (ε : ℕ → Bool) (K : ℕ), 3 ^ patOdd ε K < 2 ^ K →
    ((∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔ P K (patOdd ε K)) := by
  rintro ⟨P, hP⟩
  obtain ⟨hc, -, -, h1, h2⟩ := same_count_test
  have a := (hP pat1010 4 test_lt.1).1 h1
  rw [hc] at a
  exact h2 ((hP pat0110 4 test_lt.2).2 a)

/-- **Nor does any function of the traces of the powers of the holonomy and its one-loop factor.** -/
theorem no_trace_criterion : ¬ ∃ F : (ℕ → ℤ) → Polynomial ℤ → Prop, ∀ (ε : ℕ → Bool) (K : ℕ), 3 ^ patOdd ε K < 2 ^ K →
    ((∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      F (fun j => ((holo ε K) ^ j).trace) (holo ε K).charpolyRev) := by
  rintro ⟨F, hF⟩
  obtain ⟨-, ht, hp, h1, h2⟩ := same_count_test
  have a := (hF pat1010 4 test_lt.1).1 h1
  have e : (fun j => ((holo pat1010 4) ^ j).trace) = (fun j => ((holo pat0110 4) ^ j).trace) := funext ht
  rw [e, hp] at a
  exact h2 ((hF pat0110 4 test_lt.2).2 a)

end RH.Collatz
