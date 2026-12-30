import Vendor.Whole.Dec29.TrappedLight.TrappedWave
import Vendor.Whole.Dec22.HartnollAdelic.WaveLambda
import Vendor.Whole.Dec27.SeedShell.ShellFiftyFive

/-!
# The twin link and the 144

Tom, 2026-12-30: "its a wave weaving between primes, twin primes", "the 144 is twelve pentagram turns times twelve pentagon turns,
and 120 units on top give 17,280 points", "wire the 144 into the twin link".

A table wave's latitudes at the twin primes `p, p + 2` are linked (computed, `compute/pair_primes_2026-12-29/`): over the 2,202 LMFDB
level-one waves the mean of `a(p) a(p + 2)` is negative, and Kuznetsov's formula predicts it with no free parameter. This file proves
the arithmetic that link stands on, and joins it to the 144 of shell 55.

**What was there**, used by name: Hecke's recursion `RH.BilliardBound.HeckeRec` and its `coprime_prime`; every table wave's Hecke system
`RH.BilliardBound.HeckeWave.lambda` (`b p = λ_p/√p`); free light's value `p + 1`, `RH.TrappedLight.free_is_vacuum`; the count of the
icosians of squared length 11, `RH.SeedShell.norm_eleven_ncard` (`120 · (12 · 12)`: a fifth turn `2 + ζ` and a two-fifths turn `2 + ξ²`
for each of the twelve vertices of the icosahedron, and a unit).

* `twin_square`: the twin product is one below the square of the middle, `p (p + 2) + 1 = (p + 1)²`.
* `twin_link`, `wave_twin_link`: for any Hecke system, and so for every table wave, `b(p) b(p + 2) = b((p + 1)² − 1)`: the twin link is
  the wave at one below a square.
* `middle_is_vacuum`: the middle `K = p + 1` is free light's value at the lower twin; `twin_is_vacuum_square`: `p (p + 2) + 1` is its square.
* `shell_is_twin_square`, `twelve_is_vacuum`: at the twins `(11, 13)` the 144 of shell 55 is `11 · 13 + 1`, and its 12 is free light's
  value at 11: the icosians of squared length 11 number `120 · (11 · 13 + 1)`.
* `twin_phase`, `twin_phase_eleven`: the phase `4π√(pq)` of Kuznetsov's first term stands within `π/K³` below `4πK − 2π/K`, so modulo a
  whole turn at `−2π/K`, the same for every twin pair with the same middle; at `(11, 13)` it is minus a twelfth of a turn, to within
  `π/1728`. This is why the twin link does not average out: `pq` one below a square keeps that phase fixed.

**Triviality.** `twin_square` is an identity and `twin_link` one use of Hecke's recursion; `middle_is_vacuum` reads `free_is_vacuum` at
`σ = 0`; `shell_is_twin_square` is the tree's count rewritten. The content is the join: the twin link, the vacuum and the 144 are one
number, `K² = pq + 1`. `twin_phase` is the one estimate.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.BilliardBound (HeckeRec HeckeWave)

/-- **The twin product is one below the square of the middle.** -/
theorem twin_square (p : ℕ) : p * (p + 2) + 1 = (p + 1) ^ 2 := by ring

theorem twin_product (p : ℕ) : p * (p + 2) = (p + 1) ^ 2 - 1 := Nat.eq_sub_of_add_eq (twin_square p)

/-- Twin primes are coprime: `p ∤ p + 2` (if `p ∣ 2` then `p = 2` and `p + 2 = 4` is not prime). -/
theorem not_dvd_twin {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) : ¬ p ∣ p + 2 := by
  intro h
  have h2 : p ∣ 2 := (Nat.dvd_add_right (dvd_refl p)).mp h
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
  subst hp2
  exact absurd hq (by norm_num)

/-- **The twin link is the wave at one below a square**: for any Hecke system, `b(p) b(p + 2) = b((p + 1)² − 1)`. -/
theorem twin_link {b : ℕ → ℂ} (hb : HeckeRec b) {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) :
    b p * b (p + 2) = b ((p + 1) ^ 2 - 1) := by
  rw [← twin_product, hb.coprime_prime hp (by omega) (not_dvd_twin hp hq)]

/-- **Every table wave**: its Hecke-normalised coefficients `b` (`b p = λ_p/√p`, `HeckeWave.lambda`) satisfy
`b(p) b(p + 2) = b((p + 1)² − 1)` at every twin pair. -/
theorem wave_twin_link {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1) := by
  obtain ⟨_, b, _, hb, _, _, hbp, _⟩ := h.lambda
  exact ⟨b, hb, hbp, fun p hp hq => twin_link hb hp hq⟩

/-- **The middle is the vacuum at the lower twin**: free light at `p` (exponent `σ = 0`) has the value `p + 1`
(`RH.TrappedLight.free_is_vacuum`). -/
theorem middle_is_vacuum {p : ℕ} (hp : 1 < p) :
    (p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ) = ((p + 1 : ℕ) : ℝ) := by
  have h := ((RH.TrappedLight.free_is_vacuum (p := (p : ℝ)) (by exact_mod_cast hp) 0).1).2 (Or.inl rfl)
  rw [h]; push_cast; ring

/-- **The twin product plus one is the vacuum squared.** -/
theorem twin_is_vacuum_square {p : ℕ} (hp : 1 < p) :
    ((p * (p + 2) + 1 : ℕ) : ℝ) = ((p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ)) ^ 2 := by
  rw [middle_is_vacuum hp, twin_square]; push_cast; ring

open GoldenIcosian RH.Connect.H4Fold in
/-- **The 144 is the twin product of `(11, 13)` plus one**: the icosians of squared length 11 number `120 · (11 · 13 + 1)`, and 11, 13
are twin primes. -/
theorem shell_is_twin_square :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (11 * 13 + 1) ∧ Nat.Prime 11 ∧ Nat.Prime (11 + 2) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [RH.SeedShell.norm_eleven_ncard]

/-- **Its 12 is free light's value at 11**, the vacuum at the lower twin: `12 · 12 = (11 + 1)² = 11 · 13 + 1`. -/
theorem twelve_is_vacuum : ((11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ)) = 12 ∧ 12 * 12 = 11 * (11 + 2) + 1 := by
  refine ⟨?_, by norm_num⟩
  have h := middle_is_vacuum (p := 11) (by norm_num)
  push_cast at h; linarith

/-- **The phase of a twin pair**: for a middle `K ≥ 2`, `4π√(K² − 1)` lies within `π/K³` below `4πK − 2π/K`. With `K` whole, `4πK` is
whole turns, so Kuznetsov's first term `J_{2it}(4π√(pq))` meets every twin pair at the phase `−2π/K`. -/
theorem twin_phase {K : ℝ} (hK : 2 ≤ K) :
    4 * π * K - 2 * π / K - π / K ^ 3 ≤ 4 * π * √(K ^ 2 - 1) ∧ 4 * π * √(K ^ 2 - 1) ≤ 4 * π * K - 2 * π / K := by
  have hK0 : 0 < K := by linarith
  have hu : √(K ^ 2 - 1) ≤ K - 1 / (2 * K) := by
    rw [Real.sqrt_le_left (by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith)]
    · have : (K - 1 / (2 * K)) ^ 2 = K ^ 2 - 1 + 1 / (4 * K ^ 2) := by field_simp; ring
      rw [this]; have : 0 < 1 / (4 * K ^ 2) := by positivity
      linarith
  have hl : K - 1 / (2 * K) - 1 / (4 * K ^ 3) ≤ √(K ^ 2 - 1) := by
    apply Real.le_sqrt_of_sq_le
    have e : (K - 1 / (2 * K) - 1 / (4 * K ^ 3)) ^ 2
        = K ^ 2 - 1 - (4 * K ^ 4 - 4 * K ^ 2 - 1) / (16 * K ^ 6) := by field_simp; ring
    rw [e]
    have : 0 ≤ (4 * K ^ 4 - 4 * K ^ 2 - 1) / (16 * K ^ 6) := by
      apply div_nonneg _ (by positivity)
      have hK2 : (4 : ℝ) ≤ K ^ 2 := by nlinarith
      nlinarith [mul_le_mul hK2 (show (3 : ℝ) ≤ K ^ 2 - 1 by linarith) (by norm_num) (by positivity)]
    linarith
  have hπ : 0 < π := Real.pi_pos
  constructor
  · have : 4 * π * (K - 1 / (2 * K) - 1 / (4 * K ^ 3)) = 4 * π * K - 2 * π / K - π / K ^ 3 := by field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hl (by positivity)
  · have : 4 * π * (K - 1 / (2 * K)) = 4 * π * K - 2 * π / K := by field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- **At the twins `(11, 13)`**: `4π√143` is `48π` (24 whole turns) less a twelfth of a turn, `π/6`, to within `π/1728`. -/
theorem twin_phase_eleven :
    48 * π - π / 6 - π / 1728 ≤ 4 * π * √(11 * 13) ∧ 4 * π * √(11 * 13) ≤ 48 * π - π / 6 := by
  have h := twin_phase (K := 12) (by norm_num)
  have e : (12 : ℝ) ^ 2 - 1 = 11 * 13 := by norm_num
  rw [e] at h
  constructor
  · have : 4 * π * 12 - 2 * π / 12 - π / 12 ^ 3 = 48 * π - π / 6 - π / 1728 := by ring
    linarith [h.1]
  · have : 4 * π * 12 - 2 * π / 12 = 48 * π - π / 6 := by ring
    linarith [h.2]

end RH.TwinLink
