import Vendor.Whole.Dec30.ShannonGravity.LightWords
import Vendor.Whole.Dec25.AbcStacking.ColourClock
import Vendor.Whole.Nov22.HeckeTouch.RungsTouch

/-!
# Light is the balanced Eisenstein mode: colour only in threes, and at every prime one piece two boosts further out than the other

Tom, 2026-12-28: "colour is perfectly balanced in light"; 2026-12-30: "yeah its got to boost twice on the first one light is perectly coloured balance esisnetien mode".

`LightWords.lean`: light on a closed universe is two copies of the words of `E₈`'s code, `E₄`, less one closed string, whose rate is `E₂`. Both are Eisenstein series. Here are its colours and its primes.

**The colours.** The tree writes `E₈` as four crystals of coloured layers glued by the tetracode (`RH.ColourStack.crystals_are_E8`); in one crystal `a` is the share of no colour, `b` that of one colour.
* **`words_in_colours`**, **`string_in_colours`**: the sixteen words are `a⁴ + 8ab³`, the string is `φ₂₄ = (16/27)(b(a³ − b³))³` (`colours_make_disc`). **`rate_of_tick`**, **`light_in_colours`**: so light with its vacuum's energy is
  `(√κ/120)(a⁴ + 8ab³) − (√κ/8π) (d/dy) log (b(a³ − b³))`, the last the tree's `tick`, the clock of the colours (`RH.ColourStack`, `ColourClock.lean`).
* **`colour_in_threes`**: a word of the tetracode has no coloured crystal or three, one of the ternary Golay code a number that is divisible by three. **`light_is_balanced`**: turn all colours by a third, `b ↦ ωb` with `ω³ = 1`: neither piece of light changes.

**The primes.** Light's energy is `√κ ∑ N(n) e^{−n√κ/T}` with `N(n) = 2σ₃(n) − 2σ₁(n)` (**`light_series`**).
* **`light_first`**: at the first place the two pieces are balanced and nothing is left.
* **`light_at_prime`**: at a prime `N(p) = 2((1 + p³) − (1 + p)) = 2(p³ − p)`: the two ones, the inner horizons, balance.
* **`two_boosts`**: `1 + p³` and `1 + p` are the traces of Eisenstein's photon at three touches of `p` and at one (`eisenstein_photon_at_touch`): the first piece of light is the second boosted twice more, each time by the touch `½ log p`, in the horizons'
  rapidity. **`pieces_on_ring`**: on a ring of `N` springs the flip at their holes holds `(3 log p)²/N` and `(log p)²/N`.

**What it teaches.** Light has no colour because its colours come in threes, and it is one kind of mode, Eisenstein's, at every prime. Its two pieces differ by two boosts, and they are balanced where nothing is boosted, at `n = 1`.

**Used by name.** `fourSum_cells`, `fourSum_eq`, `disc_at`, `colours_make_disc`, `never_balanced`, `tick`, `golay_values`, `eisenstein_photon_at_touch`, `eisenstein_touches`, `prime_energy`, `gasEnergy_eq`, Mathlib's `tsum_pow_div_one_sub_eq_tsum_sigma`.

**Triviality check.** `a⁴ + 8ab³` and `b(a³ − b³) = 3η⁸` are the Borweins' and in the tree. `light_is_balanced` is that both pieces are functions of `a` and `b³`. `light_at_prime` is `σ_k(p) = 1 + pᵏ`. New is that they are said of light's energy.

What is not here: that the colours of the layers are the colours of quarks (in the tree this is a reading); matter, which is the cusp forms and is not balanced in this sense; a reason for the two boosts beyond the weights `4` and `2`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.LightColours

open Real RH.FrobeniusAxes RH.FlipWords RH.LightWords
open RH.ThroatLattice (cellE cellO codeSum fourSum_cells)
open RH.CodeLadder (hamGen phi24)
open RH.RadiationEntropy (cub gasEnergy gasEnergy_eq)
open RH.GravityLaw.RootIILimit.Planck (kos bose bose_pos one_add_bose bose_ratio)
open RH.ColourStack (share fourSum_eq colours_make_disc never_balanced tick tick_pos golay golay_values weight)
open RH.HalphenFlow (iy)
open RH.TouchStep (touch)
open scoped ArithmeticFunction.sigma

variable {κ T y : ℝ}

/-! ## 1. The colours -/

/-- **The sixteen words in colours.** -/
theorem words_in_colours (hy : 0 < y) : codeSum hamGen (cellE y) (cellO y) = share 0 y ^ 4 + 8 * (share 0 y * share 1 y ^ 3) := by
  rw [eight_cells, ← fourSum_cells hy, fourSum_eq]

/-- **The string in colours.** -/
theorem string_in_colours (hy : 0 < y) : phi24 (cellE y) (cellO y) = 16 / 27 * tick y ^ 3 := by
  have h1 := (disc_words hy).symm.trans (RH.ColourStack.disc_at hy)
  have h2 : phi24 (cellE y) (cellO y) / 16 = (RH.HoleComplexTime.mY y * RH.HoleComplexTime.aY y * RH.HoleComplexTime.dY y) ^ 4 / 256 := by exact_mod_cast h1
  have h3 := colours_make_disc hy
  rw [tick, h3]
  linear_combination 16 * h2

/-- The rate of the clock of the colours. -/
theorem rate_of_tick (hy : 0 < y) : HasDerivAt (fun t => Real.log (tick t)) (-(2 * π) * (1 - 24 * kos y) / 3) y := by
  have h := ((rate_of_phi24 hy).sub_const (Real.log (16 / 27))).div_const 3
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with t ht
  have hp := tick_pos ht
  rw [string_in_colours ht, Real.log_mul (by norm_num) (pow_pos hp 3).ne', Real.log_pow]
  push_cast; ring

/-- **Light in colours.** -/
theorem light_in_colours (hκ : 0 < κ) (hT : 0 < T) (hy : 0 < √κ / (planckH * T)) :
    gasEnergy 2 2 0 κ T + 11 / 120 * √κ =
      √κ / 120 * (share 0 (√κ / (planckH * T)) ^ 4 + 8 * (share 0 (√κ / (planckH * T)) * share 1 (√κ / (planckH * T)) ^ 3)) -
        √κ / (8 * π) * deriv (fun t => Real.log (tick t)) (√κ / (planckH * T)) := by
  rw [light_on_words hκ hT hy, (rate_of_phi24 hy).deriv, (rate_of_tick hy).deriv, words_in_colours hy]
  have := Real.pi_pos
  field_simp; ring

/-- **Colour comes in threes**, in four crystals and in twelve. -/
theorem colour_in_threes : (∀ p q : ZMod 3, 3 ∣ weight (RH.ColourGlue.word p q)) ∧ ∀ c : Fin 6 → ZMod 3, 3 ∣ weight (golay c) := by
  refine ⟨by decide, fun c => ?_⟩
  rcases golay_values c with h | h | h | h <;> rw [h] <;> decide

/-- **Light is balanced in colour**: a third of a turn of all the colours changes neither of its pieces. -/
theorem light_is_balanced {ω : ℂ} (hω : ω ^ 3 = 1) (a b : ℂ) :
    a ^ 4 + 8 * (a * (ω * b) ^ 3) = a ^ 4 + 8 * (a * b ^ 3) ∧ ((ω * b) * (a ^ 3 - (ω * b) ^ 3)) ^ 3 = (b * (a ^ 3 - b ^ 3)) ^ 3 := by
  have h : (ω * b) ^ 3 = b ^ 3 := by rw [mul_pow, hω, one_mul]
  refine ⟨by rw [h], ?_⟩
  rw [mul_pow, h, mul_pow]

/-! ## 2. The primes -/

/-- What light has at the place `n`: two of `σ₃` less two of `σ₁`. -/
def lightNum (n : ℕ) : ℝ := 2 * (σ 3 n : ℝ) - 2 * (σ 1 n : ℝ)

theorem sigma_summable (m : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun k : ℕ => (σ m (k + 1) : ℝ) * r ^ (k + 1) := by
  have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (m + 1) (r := r) (by rwa [Real.norm_of_nonneg h0]))
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ArithmeticFunction.sigma_le_pow_succ m (k + 1)) (by positivity)

/-- Bose's sum over the frequencies is the sum of `σ`. -/
theorem bose_series (m : ℕ) (hy : 0 < y) : ∑' k : ℕ, ((k : ℝ) + 1) ^ m * bose (2 * π * y * ((k : ℝ) + 1)) = ∑' k : ℕ, (σ m (k + 1) : ℝ) * rexp (-(2 * π * y)) ^ (k + 1) := by
  set r : ℝ := rexp (-(2 * π * y)) with hr
  have h1 : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by have := Real.pi_pos; positivity))
  have h0 : 0 < r := Real.exp_pos _
  have h2 := tsum_pow_div_one_sub_eq_tsum_sigma (𝕜 := ℝ) (r := r) (by rwa [Real.norm_of_nonneg h0.le]) m
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℝ) ^ m * r ^ n / (1 - r ^ n)), tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (σ m n : ℝ) * r ^ n)] at h2
  rw [← h2]
  refine tsum_congr fun k => ?_
  have hk : 0 < 2 * π * y * ((k : ℝ) + 1) := by have := Real.pi_pos; positivity
  have e3 : r ^ (k + 1) = rexp (-(2 * π * y * ((k : ℝ) + 1))) := by rw [hr, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : 1 + bose (2 * π * y * ((k : ℝ) + 1)) ≠ 0 := by have := bose_pos hk; positivity
  have e2 : bose (2 * π * y * ((k : ℝ) + 1)) = r ^ (k + 1) / (1 - r ^ (k + 1)) := by
    rw [e3, div_eq_mul_inv, ← one_add_bose hk, ← bose_ratio hk, div_mul_cancel₀ _ h3]
  rw [e2]; push_cast; ring

/-- **Light's energy, place by place.** -/
theorem light_series (hκ : 0 < κ) (hT : 0 < T) : gasEnergy 2 2 0 κ T = √κ * ∑' k : ℕ, lightNum (k + 1) * rexp (-(√κ / T)) ^ (k + 1) := by
  have hs := Real.sqrt_pos.2 hκ
  have hp := Real.pi_pos
  have hy : 0 < √κ / (2 * π * T) := by positivity
  have e : 2 * π * (√κ / (2 * π * T)) = √κ / T := by field_simp
  have h3 : cub (√κ / (2 * π * T)) = ∑' k : ℕ, (σ 3 (k + 1) : ℝ) * rexp (-(√κ / T)) ^ (k + 1) := by rw [cub, bose_series 3 hy, e]
  have h1 : kos (√κ / (2 * π * T)) = ∑' k : ℕ, (σ 1 (k + 1) : ℝ) * rexp (-(√κ / T)) ^ (k + 1) := by
    rw [kos, ← e, ← bose_series 1 hy]; simp only [pow_one]
  have r1 : rexp (-(√κ / T)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hs hT))
  have s3 := (sigma_summable 3 (Real.exp_pos (-(√κ / T))).le r1).mul_left 2
  have s1 := (sigma_summable 1 (Real.exp_pos (-(√κ / T))).le r1).mul_left 2
  rw [gasEnergy_eq 2 2 hκ hT, h3, h1, ← tsum_mul_left, ← tsum_mul_left, ← s3.tsum_sub s1]
  congr 1
  exact tsum_congr fun k => by rw [lightNum]; ring

/-- **At the first place light's two pieces balance**, and nothing is left. -/
theorem light_first : lightNum 1 = 0 := by simp [lightNum]

variable {p : ℕ}

/-- **At a prime**: two traces `1 + p³` less two traces `1 + p`; the ones balance. -/
theorem light_at_prime (hp : p.Prime) : lightNum p = 2 * ((1 + (p : ℝ) ^ 3) - (1 + p)) ∧ lightNum p = 2 * ((p : ℝ) ^ 3 - p) := by
  have h3 := RH.RungsTouch.sigma_prime 3 hp
  have h1 := RH.RungsTouch.sigma_prime 1 hp
  rw [lightNum, h3, h1]
  constructor <;> ring

/-- **Two boosts**: the first piece of light is Eisenstein's photon at three touches of `p`, the second at one. -/
theorem two_boosts (hp : p.Prime) :
    (σ 3 p : ℝ) = 2 * √((p ^ 3 : ℕ) : ℝ) * cosh (3 * touch ((p : ℝ) + 1)) ∧ (σ 1 p : ℝ) = 2 * √(p : ℝ) * cosh (touch ((p : ℝ) + 1)) ∧
      touch (((p ^ 3 : ℕ) : ℝ) + 1) = touch ((p : ℝ) + 1) + 2 * touch ((p : ℝ) + 1) := by
  have h3 := RH.RungsTouch.eisenstein_photon_at_touch 3 (by norm_num) hp
  have t3 := RH.RungsTouch.eisenstein_touches 3 (by norm_num) hp
  have h1 := RH.RungsTouch.eisenstein_photon_at_touch 1 le_rfl hp
  rw [pow_one] at h1
  refine ⟨?_, h1, ?_⟩
  · rw [h3, t3]; norm_num
  · rw [t3]; push_cast; ring

/-- **On the ring** the flip at the holes of the two pieces holds `(3 log p)²/N` and `(log p)²/N`. -/
theorem pieces_on_ring (hp : p.Prime) {n : ℕ} {ℓ : Fin (n + 1) → RH.BilliardBound.W} (hℓ : ∀ z : UpperHalfPlane, RH.RingFlux.flux ℓ • z = ModularGroup.S • z) :
    (∃ z : UpperHalfPlane, IsLeast (RH.RingFlux.energies ℓ z) ((3 * Real.log p) ^ 2 / (n + 1))) ∧ ∃ z : UpperHalfPlane, IsLeast (RH.RingFlux.energies ℓ z) (Real.log p ^ 2 / (n + 1)) := by
  have hp3 : 1 < p ^ 3 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have h3 := prime_energy hp3 hℓ (prime_open hp3).1 (prime_open hp3).2
  have h1 := prime_energy hp.one_lt hℓ (prime_open hp.one_lt).1 (prime_open hp.one_lt).2
  have e : Real.log ((p ^ 3 : ℕ) : ℝ) = 3 * Real.log p := by push_cast; rw [Real.log_pow]; norm_num
  rw [e] at h3
  exact ⟨⟨_, h3⟩, ⟨_, h1⟩⟩

end RH.LightColours

end
