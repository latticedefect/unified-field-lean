import Vendor.Whole.Dec30.TwinLink.TwinLadder
import Vendor.Whole.Dec30.TwinLink.CoxeterThirty
import Vendor.Whole.Dec30.GoldenLadder.EveryNorm

/-!
# The twin rungs in Kuznetsov's phase: `−2π/K` with `K = L_m + 1`, a product of two Lucas or five times two Fibonacci numbers

Tom, 2026-12-30: "wire the twin rungs into the Kuznetsov phase".

Kuznetsov's first term meets a twin pair with middle `K` at `4π√(K² − 1)`, within `π/K³` below `4πK − 2π/K`, so at the phase `−2π/K`
modulo whole turns (`twin_phase`). On a twin rung of the golden ladder (`TwinLadder.lean`) the middle is `K = L_m + 1`, and the rung holds
`120 K²` points. The Lucas identities make `K` a product: `L_k L_{k+1}` when `m = 2k + 1 ≡ 5 (mod 8)`, `5 F_k F_{k+1}` when `m ≡ 7 (mod 8)`.

**What was there**, used by name: `twin_phase`, `twin_phase_eleven`, `twin_first_term_tilt` (joins 420, 429); `lucas_twin_rung`,
`twin_rung_mod_eight`, `rungSet` (join 461); `RH.GoldenLadder.lucas_add_two`, `prime_rung`; Mathlib's `Real.coe_fib_eq` (Binet); E8's Coxeter
element, `coxeter_thirty` (`CoxeterThirty.lean`, from `RH.Connect.E8Fold.coxE8_pow_thirty_vendored`, `c15_neg_vendored`,
`c10_sum_vendored`, `c6_cyclotomic_vendored`, `goldE8_eq_vendored`, `goldE8_golden_vendored`).

* `lucas_binet`, **`lucas_odd_add`**, **`lucas_odd_sub`**: `L_{2k+1} + (−1)^k = L_k L_{k+1}` and `L_{2k+1} − (−1)^k = 5 F_k F_{k+1}`.
* **`twin_rung_middle`**: on a twin rung `m = 2k + 1`, the middle `K = L_m + 1` is `L_k L_{k+1}` (`m ≡ 5 mod 8`) or `5 F_k F_{k+1}`
  (`m ≡ 7 mod 8`).
* **`ladder_phase`**: there Kuznetsov's first term `4π√(L_m (L_m + 2))` lies within `π/K³` below `2π · 2K − 2π/K`: the phase `−2π/K`;
  the rung holds `120 K²` points; and the window's tilt moves the term by at most `v/(π √(K² − 1))`.
* **`ladder_phases`**: at rung 5, `K = 12 = L₂ L₃`, phase `−2π/12` within `π/1728`; at rung 7, `K = 30 = 5 F₃ F₄`, phase `−2π/30` within
  `π/27000`; at rung 13, `K = 522 = L₆ L₇`, phase `−2π/522` within `π/522³`.
* **`sixth_shell_points`**: the sixth shell has `61,200 = 120 · (6 · 85)` points (GoldenLadder's `rung_six`), so `61,200` icosians of
  squared length `2³ (2 + φ)`: the count `SixthShell.lean` left open.
* **`rung_seven_coxeter`**: so the twin phase at rung 7 is minus one Coxeter
  turn of `E₈`, `−2π/30`; and the Coxeter element's sixth power is the fifth turn, `G = C⁶ + C⁻⁶` with `G² + G − 1 = 0`, the quadratic of
  the pentagon and pentagram traces.

**What it teaches.** On the golden ladder the twin phase is a Lucas product. Kuznetsov's first term turns by `−2π/K` at a twin pair with
middle `K`; on a twin rung `K = L_m + 1`, which the doubling identities of the Lucas numbers split into two factors from the rung below
the middle, `L_k L_{k+1}` or `5 F_k F_{k+1}`. The two kinds alternate with `m` modulo 8, the same residues that allow twin rungs at all.
At rung 7 the middle is `30`, the Coxeter number of `E₈`: the twin link at `(29, 31)` is read at minus one turn of `E₈`'s Coxeter element,
whose sixth power is the pentagon's fifth turn. That 30 is the Coxeter number is read here as a fact beside the phase, not derived from it.

**Triviality check.** `lucas_odd_add`, `lucas_odd_sub` are Binet; `ladder_phase` is `twin_phase` at `K = L_m + 1`; `coxeter_thirty` reads
the kernel's identities for `C¹⁵`, `C¹⁰`, `C⁶`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-! ### The Lucas doubling identities -/

theorem lucas_binet (n : ℕ) : (lucas n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas, goldenRatio_add_goldenConj]
  | more n h1 h2 =>
    rw [RH.GoldenLadder.lucas_add_two]; push_cast; rw [h1, h2]
    have e1 : φ ^ (n + 2) = φ ^ (n + 1) + φ ^ n := by rw [pow_add, pow_add, goldenRatio_sq]; ring
    have e2 : ψ ^ (n + 2) = ψ ^ (n + 1) + ψ ^ n := by rw [pow_add, pow_add, goldenConj_sq]; ring
    rw [e1, e2]; ring

/-- **`L_{2k+1} + (−1)^k = L_k L_{k+1}`.** -/
theorem lucas_odd_add (k : ℕ) : lucas (2 * k + 1) + (-1) ^ k = lucas k * lucas (k + 1) := by
  have h : ((lucas (2 * k + 1) + (-1) ^ k : ℤ) : ℝ) = ((lucas k * lucas (k + 1) : ℤ) : ℝ) := by
    push_cast
    rw [lucas_binet, lucas_binet, lucas_binet]
    have hs : φ + ψ = 1 := goldenRatio_add_goldenConj
    have hk : φ ^ k * ψ ^ k = (-1) ^ k := by rw [← mul_pow, goldenRatio_mul_goldenConj]
    linear_combination (-(φ ^ k * ψ ^ k)) * hs + (-1 : ℝ) * hk
  exact_mod_cast h

/-- **`L_{2k+1} − (−1)^k = 5 F_k F_{k+1}`.** -/
theorem lucas_odd_sub (k : ℕ) : lucas (2 * k + 1) - (-1) ^ k = 5 * Nat.fib k * Nat.fib (k + 1) := by
  have h : ((lucas (2 * k + 1) - (-1) ^ k : ℤ) : ℝ) = ((5 * Nat.fib k * Nat.fib (k + 1) : ℤ) : ℝ) := by
    push_cast
    rw [lucas_binet, Real.coe_fib_eq, Real.coe_fib_eq]
    have hs : φ + ψ = 1 := goldenRatio_add_goldenConj
    have hk : φ ^ k * ψ ^ k = (-1) ^ k := by rw [← mul_pow, goldenRatio_mul_goldenConj]
    have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5' : (√5 : ℝ) ≠ 0 := by positivity
    have e : (5 : ℝ) * ((φ ^ k - ψ ^ k) / √5) * ((φ ^ (k + 1) - ψ ^ (k + 1)) / √5) =
        (φ ^ k - ψ ^ k) * (φ ^ (k + 1) - ψ ^ (k + 1)) := by
      field_simp; rw [h5]; ring
    rw [e]
    linear_combination (φ ^ k * ψ ^ k) * hs + (1 : ℝ) * hk
  exact_mod_cast h

/-! ### The middle of a twin rung -/

/-- **The middle of a twin rung is a product**: for `m = 2k + 1` with `L_m = p`, `p`, `p + 2` prime, `K = p + 1` is `L_k L_{k+1}` when
`m ≡ 5 (mod 8)` and `5 F_k F_{k+1}` when `m ≡ 7 (mod 8)`. -/
theorem twin_rung_middle {k p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (hL : lucas (2 * k + 1) = p) :
    ((2 * k + 1) % 8 = 5 ∧ ((p + 1 : ℕ) : ℤ) = lucas k * lucas (k + 1)) ∨
    ((2 * k + 1) % 8 = 7 ∧ ((p + 1 : ℕ) : ℤ) = 5 * Nat.fib k * Nat.fib (k + 1)) := by
  rcases twin_rung_mod_eight ⟨k, rfl⟩ hp hq hL with h | h
  · left
    refine ⟨h, ?_⟩
    have hk : Even k := ⟨k / 2, by omega⟩
    have e := lucas_odd_add k
    rw [hk.neg_one_pow, hL] at e
    push_cast; linarith
  · right
    refine ⟨h, ?_⟩
    have hk : Odd k := ⟨k / 2, by omega⟩
    have e := lucas_odd_sub k
    rw [hk.neg_one_pow, hL] at e
    push_cast; linarith

/-- **Kuznetsov's phase on a twin rung**: with `K = L_m + 1`, the first term `4π√(L_m (L_m + 2))` lies within `π/K³` below `2π · 2K − 2π/K`,
the phase `−2π/K`; the rung holds `120 K²` points; the window's tilt moves the term by at most `v/(π √(K² − 1))`. -/
theorem ladder_phase {m p : ℕ} (hm : Odd m) [hp : Fact p.Prime] (hL : lucas m = p) {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    (2 * π * (2 * ((p : ℝ) + 1)) - 2 * π / ((p : ℝ) + 1) - π / ((p : ℝ) + 1) ^ 3 ≤ 4 * π * √((p : ℝ) * (p + 2)) ∧
      4 * π * √((p : ℝ) * (p + 2)) ≤ 2 * π * (2 * ((p : ℝ) + 1)) - 2 * π / ((p : ℝ) + 1)) ∧
    (rungSet m).ncard = 120 * (p + 1) ^ 2 ∧
    |(-Real.arsinh (2 * t / (4 * π * √(((p : ℝ) + 1) ^ 2 - 1)))) * (2 * v / t)| ≤ v / (π * √(((p : ℝ) + 1) ^ 2 - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hK : (2 : ℝ) ≤ (p : ℝ) + 1 := by linarith
  have hsq : ((p : ℝ) + 1) ^ 2 - 1 = (p : ℝ) * (p + 2) := by ring
  obtain ⟨h1, h2⟩ := twin_phase hK
  rw [hsq] at h1 h2
  refine ⟨⟨by linarith, by linarith⟩, RH.GoldenLadder.prime_rung hm p hL, twin_first_term_tilt (by linarith) ht hv⟩

/-! ### The three twin rungs below 20, and E8's Coxeter element -/

/-- **The phases at rungs 5, 7 and 13**: `K = 12 = L₂ L₃`, `30 = 5 F₃ F₄`, `522 = L₆ L₇`. -/
theorem ladder_phases :
    (12 = lucas 2 * lucas 3 ∧ 48 * π - π / 6 - π / 1728 ≤ 4 * π * √(11 * 13) ∧ 4 * π * √(11 * 13) ≤ 48 * π - π / 6) ∧
    (30 = 5 * Nat.fib 3 * Nat.fib 4 ∧
      120 * π - π / 15 - π / 27000 ≤ 4 * π * √(29 * 31) ∧ 4 * π * √(29 * 31) ≤ 120 * π - π / 15) ∧
    (522 = lucas 6 * lucas 7 ∧
      2088 * π - π / 261 - π / 522 ^ 3 ≤ 4 * π * √(521 * 523) ∧ 4 * π * √(521 * 523) ≤ 2088 * π - π / 261) := by
  have p7 := twin_phase (K := 30) (by norm_num)
  have p13 := twin_phase (K := 522) (by norm_num)
  have e7 : ((30 : ℝ) ^ 2 - 1) = 29 * 31 := by norm_num
  have e13 : ((522 : ℝ) ^ 2 - 1) = 521 * 523 := by norm_num
  rw [e7] at p7; rw [e13] at p13
  refine ⟨⟨by decide, twin_phase_eleven⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩⟩
  · have := p7.1; have h : 2 * π / 30 = π / 15 := by ring
    have h' : π / (30 : ℝ) ^ 3 = π / 27000 := by norm_num
    linarith
  · have := p7.2; have h : 2 * π / 30 = π / 15 := by ring
    linarith
  · have := p13.1; have h : 2 * π / 522 = π / 261 := by ring
    linarith
  · have := p13.2; have h : 2 * π / 522 = π / 261 := by ring
    linarith

/-- **At rung 7 the twin phase is minus one Coxeter turn of `E₈`**: the middle of `(29, 31)` is `30 = L₇ + 1`, the order of `E₈`'s Coxeter
element, and the phase is `−2π/30`; the Coxeter element's sixth power is the fifth turn, `G = C⁶ + C²⁴` with `G² + G − 1 = 0`. -/
theorem rung_seven_coxeter :
    lucas 7 + 1 = 30 ∧ CoxeterThirty ∧
    (120 * π - 2 * π / 30 - π / 27000 ≤ 4 * π * √(29 * 31) ∧ 4 * π * √(29 * 31) ≤ 120 * π - 2 * π / 30) := by
  obtain ⟨-, ⟨-, h1, h2⟩, -⟩ := ladder_phases
  have h : 2 * π / 30 = π / 15 := by ring
  exact ⟨by decide, coxeter_thirty, ⟨by linarith, by linarith⟩⟩

/-! ### The sixth shell's count, closed -/

/-- **The sixth shell has `61,200` points**, `120 · (1 + 4 + 16 + 64)(1 + 5)` (`RH.GoldenLadder.rung_six`, GoldenLadder's count at every norm),
so there are `61,200` icosians of squared length `2³ (2 + φ)`: the count `SixthShell.lean` left open. -/
theorem sixth_shell_points :
    (rungSet 6).ncard = 120 * (6 * 85) ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 2 ^ 3 * (2 + φ)}.ncard = 61200 := by
  have h6 : (rungSet 6).ncard = 120 * (6 * 85) := by rw [rungSet]; exact RH.GoldenLadder.rung_six
  refine ⟨h6, ?_⟩
  have e : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * (11 * 13 + 1) ∧ RH.SeedShell.across v < φ⁻¹} = rungSet 6 := by
    ext v
    simp only [rungSet, Set.mem_setOf_eq]
    rw [show Nat.fib (2 * 6) = 144 by decide]
    norm_num
  rw [← sixth_shell_count, e, h6]

end RH.TwinLink
