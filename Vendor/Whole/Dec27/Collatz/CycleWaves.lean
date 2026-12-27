import Vendor.Whole.Dec27.Collatz.CycleHecke
import Vendor.Whole.Nov19.HeatRamanujan
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Door

/-!
# The class of a Collatz cycle at every Hecke wave: heat for the flat wave, a turn on the line

Tom, 2026-12-27: "tie it to the odd Hecke waves too, a lot of stuff here si the same thing from another lens".

**One formula.** A Hecke wave has at each prime `p` two local roots `α_p, β_p`, `α_p + β_p = λ_p`, `α_p β_p = p`
(`RH.GravityLaw.HoleLattice.wave_coverSum_horizons`; twice the horizons of its hole). A cycle of `K` steps, `m` of them odd, has at
the wave the class `(α₂/β₂)^K (β₃/α₃)^m` (`rootClass`): the ratio of the horizons of the hole at 2, `K` times, against that at 3,
`m` times.

* **The flat wave** has the roots `p` and `1` (`λ_p = p + 1 = pairSum p 1`, `flat_pair`; `RH.Collatz.flat_hole_horizons`), and
  the class is `2^K/3^m = e^Λ` (`rootClass_flat`): the class of the `+1`s, the heat of the staircase (`flat_class_eq_heat`).
* **In exponents**, roots `p^ρ` and `p^{1−ρ}` (the pair of `RH.HeatRamanujan.pairSum`): the class is
  `exp((2ρ₂ − 1) K log 2 − (2ρ₃ − 1) m log 3)` (`rootClass_cpow`), and with one exponent at both primes `e^{(2ρ − 1) Λ}`
  (`rootClass_common`). At `ρ = 1` it is the heat `e^Λ`; on the line `ρ = ½ + it` it is the turn `e^{2itΛ}`, of modulus one
  (`rootClass_line`). The bound of Ramanujan holds for the pair exactly on the line (`RH.HeatRamanujan.pairSum_sq_le_iff`), so the
  same `Λ` is a heat off the line and a turn on it.
* **The odd Hecke waves.** Under Ramanujan–Petersson at 2 and 3 (`(Re λ_p)² ≤ 4p`; the tree's hypothesis
  `RH.GravityLaw.WaveRamanujan.RamanujanPetersson`), both roots have modulus `√p` (`root_normSq_of_ramanujan`) and the class of
  every cycle is a turn, `‖class‖ = 1` (`wave_cycle_turn`, `wave_cycle_turn_of_rp`).
* **The covers.** For every odd Hecke wave the sum over the covers of degree `3^m` of the sums over the covers of degree `2^K` is
  `U_{K+1}(λ₂, 2) U_{m+1}(λ₃, 3)` times the wave (`wave_cycle_cover`), and the cycle's composite is one of its terms: the top cover at 3,
  a bottom cover at 2 (`RH.Collatz.composite_cover`).

**Not here.** Ramanujan–Petersson itself, which stays the tree's hypothesis. A lower bound for `Λ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real RH.GravityLaw.HoleLattice RH.LucasDiophantine RH.BilliardBound

/-! ## 1. The class of a cycle at a pair of roots -/

/-- The class of a cycle of `K` steps, `m` of them odd, at the local roots `α₂, β₂` at 2 and `α₃, β₃` at 3. -/
def rootClass (α₂ β₂ α₃ β₃ : ℂ) (K m : ℕ) : ℂ := (α₂ / β₂) ^ K * (β₃ / α₃) ^ m

/-- The flat wave's eigenvalue is the pair at the exponent 1: `pairSum p 1 = p + 1`. -/
theorem flat_pair (p : ℝ) : RH.HeatRamanujan.pairSum p 1 = p + 1 := by
  unfold RH.HeatRamanujan.pairSum
  rw [sub_self, Real.rpow_one, Real.rpow_zero]

/-- **The flat wave's class is `2^K/3^m = e^Λ`.** -/
theorem rootClass_flat (K m : ℕ) : rootClass 2 1 3 1 K m = ((exp (logForm K m) : ℝ) : ℂ) := by
  rw [exp_logForm]
  unfold rootClass
  push_cast
  simp only [div_one, one_div, inv_pow]
  ring

/-- **On a cycle the flat wave's class is the class of the `+1`s**, the heat `e^Λ` of the staircase. -/
theorem flat_class_eq_heat {n k : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n) :
    rootClass 2 1 3 1 (k + 1) (oddSteps n (k + 1)).card = (((∏ i, heatFig hn k i : ℝˣ) : ℝ) : ℂ) := by
  rw [rootClass_flat, (heatFig_class hn hK).2]

/-- `log 2` and `log 3` in `ℂ`. -/
theorem clog_two : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
  have e : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [← e, ← Complex.ofReal_log (by norm_num)]

theorem clog_three : Complex.log 3 = ((Real.log 3 : ℝ) : ℂ) := by
  have e : ((3 : ℝ) : ℂ) = 3 := by norm_num
  rw [← e, ← Complex.ofReal_log (by norm_num)]

/-- **The class in exponents**: with the roots `p^ρ` and `p^{1−ρ}` at 2 and 3, the class is
`exp((2ρ₂ − 1) K log 2 − (2ρ₃ − 1) m log 3)`. -/
theorem rootClass_cpow (ρ₂ ρ₃ : ℂ) (K m : ℕ) :
    rootClass ((2 : ℂ) ^ ρ₂) ((2 : ℂ) ^ (1 - ρ₂)) ((3 : ℂ) ^ ρ₃) ((3 : ℂ) ^ (1 - ρ₃)) K m =
      Complex.exp ((2 * ρ₂ - 1) * K * (Real.log 2 : ℂ) - (2 * ρ₃ - 1) * m * (Real.log 3 : ℂ)) := by
  unfold rootClass
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, Complex.cpow_def_of_ne_zero two_ne_zero,
    Complex.cpow_def_of_ne_zero three_ne_zero, Complex.cpow_def_of_ne_zero three_ne_zero, clog_two, clog_three,
    ← Complex.exp_sub, ← Complex.exp_sub, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

/-- **One exponent at both primes**: the class is `e^{(2ρ − 1) Λ}`. -/
theorem rootClass_common (ρ : ℂ) (K m : ℕ) :
    rootClass ((2 : ℂ) ^ ρ) ((2 : ℂ) ^ (1 - ρ)) ((3 : ℂ) ^ ρ) ((3 : ℂ) ^ (1 - ρ)) K m =
      Complex.exp ((2 * ρ - 1) * (logForm K m : ℂ)) := by
  rw [rootClass_cpow, logForm]
  congr 1
  push_cast
  ring

/-- **At `ρ = 1` it is the heat `e^Λ`; on the line `ρ = ½ + it` it is the turn `e^{2itΛ}`, of modulus one.** -/
theorem rootClass_line (t : ℝ) (K m : ℕ) :
    rootClass ((2 : ℂ) ^ (1 : ℂ)) ((2 : ℂ) ^ (1 - (1 : ℂ))) ((3 : ℂ) ^ (1 : ℂ)) ((3 : ℂ) ^ (1 - (1 : ℂ))) K m =
        Complex.exp (logForm K m : ℂ) ∧
      rootClass ((2 : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I)) ((2 : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I)))
          ((3 : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I)) ((3 : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I))) K m =
        Complex.exp (2 * t * logForm K m * Complex.I) ∧
      ‖Complex.exp (2 * t * logForm K m * Complex.I)‖ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rootClass_common]
    congr 1
    ring
  · rw [rootClass_common]
    congr 1
    ring
  · rw [Complex.norm_exp]
    simp

/-! ## 2. The odd Hecke waves -/

/-- **Under the bound of Ramanujan at `p` the two roots have modulus `√p`**: if `α + β = λ` is real, `α β = p`, and
`λ² ≤ 4p`, then `|α|² = p`. -/
theorem root_normSq_of_ramanujan {lam p : ℝ} (hR : lam ^ 2 ≤ 4 * p) {α β : ℂ} (hs : α + β = lam)
    (hm : α * β = p) : Complex.normSq α = p := by
  have hq : α ^ 2 - lam * α + p = 0 := by
    have hβ : β = lam - α := by linear_combination hs
    rw [hβ] at hm
    linear_combination -hm
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
  rw [Complex.normSq_apply]
  by_cases hy : α.im = 0
  · rw [hy] at hre
    have h1 : (2 * α.re - lam) ^ 2 = lam ^ 2 - 4 * p := by nlinarith
    have h2 : (2 * α.re - lam) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * α.re - lam)]
    have h3 : 2 * α.re = lam := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h2]
    rw [hy]
    nlinarith
  · have hx : 2 * α.re = lam := by
      have : α.im * (2 * α.re - lam) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hy
      · linarith
    subst hx
    linear_combination -hre

/-- Under the bound of Ramanujan at 2 and 3, the class of every cycle at the roots is a turn: `‖class‖ = 1`. -/
theorem rootClass_norm_of_ramanujan {lam₂ lam₃ : ℝ} (hR₂ : lam₂ ^ 2 ≤ 4 * 2) (hR₃ : lam₃ ^ 2 ≤ 4 * 3)
    {α₂ β₂ α₃ β₃ : ℂ} (hs₂ : α₂ + β₂ = lam₂) (hm₂ : α₂ * β₂ = 2) (hs₃ : α₃ + β₃ = lam₃) (hm₃ : α₃ * β₃ = 3)
    (K m : ℕ) : ‖rootClass α₂ β₂ α₃ β₃ K m‖ = 1 := by
  have nα₂ := root_normSq_of_ramanujan hR₂ hs₂ (by rw [hm₂]; push_cast; ring)
  have nβ₂ := root_normSq_of_ramanujan hR₂ (by rw [add_comm]; exact hs₂) (by rw [mul_comm, hm₂]; push_cast; ring)
  have nα₃ := root_normSq_of_ramanujan hR₃ hs₃ (by rw [hm₃]; push_cast; ring)
  have nβ₃ := root_normSq_of_ramanujan hR₃ (by rw [add_comm]; exact hs₃) (by rw [mul_comm, hm₃]; push_cast; ring)
  have r₂ : ‖α₂ / β₂‖ = 1 := by
    rw [norm_div, Complex.norm_def, Complex.norm_def, nα₂, nβ₂, div_self (by positivity)]
  have r₃ : ‖β₃ / α₃‖ = 1 := by
    rw [norm_div, Complex.norm_def, Complex.norm_def, nα₃, nβ₃, div_self (by positivity)]
  unfold rootClass
  rw [norm_mul, norm_pow, norm_pow, r₂, r₃, one_pow, one_pow, one_mul]

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **For an odd Hecke wave under the bound of Ramanujan at 2 and 3, the class of every cycle is a turn.** -/
theorem wave_cycle_turn (h : HeckeWave ψ s lam) (hR₂ : (lam 2).re ^ 2 ≤ 4 * 2) (hR₃ : (lam 3).re ^ 2 ≤ 4 * 3)
    {α₂ β₂ α₃ β₃ : ℂ} (hs₂ : α₂ + β₂ = lam 2) (hm₂ : α₂ * β₂ = 2) (hs₃ : α₃ + β₃ = lam 3) (hm₃ : α₃ * β₃ = 3)
    (K m : ℕ) : ‖rootClass α₂ β₂ α₃ β₃ K m‖ = 1 := by
  have l₂ : lam 2 = (((lam 2).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h.lam_real Nat.prime_two]
  have l₃ : lam 3 = (((lam 3).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h.lam_real Nat.prime_three]
  exact rootClass_norm_of_ramanujan hR₂ hR₃ (by rw [hs₂]; exact l₂) hm₂ (by rw [hs₃]; exact l₃) hm₃ K m

/-- **With the tree's Ramanujan–Petersson hypothesis**, for every odd Hecke wave the class of every cycle is a turn. -/
theorem wave_cycle_turn_of_rp (hRP : RH.GravityLaw.WaveRamanujan.RamanujanPetersson) (h : HeckeWave ψ s lam)
    {α₂ β₂ α₃ β₃ : ℂ} (hs₂ : α₂ + β₂ = lam 2) (hm₂ : α₂ * β₂ = 2) (hs₃ : α₃ + β₃ = lam 3) (hm₃ : α₃ * β₃ = 3)
    (K m : ℕ) : ‖rootClass α₂ β₂ α₃ β₃ K m‖ = 1 := by
  have h₂ := hRP ψ s lam h 2 Nat.prime_two
  have h₃ := hRP ψ s lam h 3 Nat.prime_three
  push_cast at h₂ h₃
  exact wave_cycle_turn h h₂ h₃ hs₂ hm₂ hs₃ hm₃ K m

/-! ## 3. The covers of degree `2^K 3^m` of an odd Hecke wave -/

/-- Two functions that agree on the upper half-plane have the same sums over covers there. -/
theorem coverSum_congr {F G : ℂ → ℂ} (hFG : ∀ w : ℂ, 0 < w.im → F w = G w) {p : ℕ} (hp : 0 < p) (k : ℕ) {z : ℂ}
    (hz : 0 < z.im) : coverSum p k F z = coverSum p k G z := by
  unfold coverSum coverBlock
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => hFG _ ?_
  have := im_div_nat (im_add_nat (im_pow_mul hz hp (k - i)) b) (pow_pos hp i)
  simpa using this

/-- The sum over covers is linear. -/
theorem coverSum_smul (c : ℂ) (G : ℂ → ℂ) (p k : ℕ) (z : ℂ) :
    coverSum p k (fun w => c * G w) z = c * coverSum p k G z := by
  unfold coverSum coverBlock
  simp [Finset.mul_sum]

/-- **The covers of degree `2^K 3^m` of an odd Hecke wave**: the sum over the covers of degree `3^m` of the sums over the covers
of degree `2^K` is `U_{K+1}(λ₂, 2) U_{m+1}(λ₃, 3)` times the wave. A cycle's composite is one of its terms (`composite_cover`). -/
theorem wave_cycle_cover (h : HeckeWave ψ s lam) (K m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    coverSum 3 m (coverSum 2 K ψ) z =
      lucasU (lam 2) ((2 : ℕ) : ℂ) (K + 1) * lucasU (lam 3) ((3 : ℕ) : ℂ) (m + 1) * ψ z := by
  rw [coverSum_congr (G := fun w => lucasU (lam 2) ((2 : ℕ) : ℂ) (K + 1) * ψ w)
      (fun w hw => wave_coverSum h Nat.prime_two K w hw) (by norm_num) m hz,
    coverSum_smul, wave_coverSum h Nat.prime_three m z hz]
  ring

end RH.Collatz
