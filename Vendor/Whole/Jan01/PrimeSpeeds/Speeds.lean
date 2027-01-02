import Vendor.Whole.Jan01.PrimeSpeeds.Factor
import Vendor.Whole.Nov17.YmGapNewer.SurfaceGravity
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec29.DimensionVelocity.Rungs
import Vendor.Whole.Dec28.DensityFabric.BoxDefect

/-!
# Every rational speed is a combination of prime boosts, and the speeds of all the primes multiply to `2/5`

Tom, 2027-01-01: "there is something deep here worht exploring", "that ratio is all over the map here in the calculations its how I derived this", "its the oridigntla phi exponent formauls", "Write it up".

**The ratio.** For two positive numbers `x`, `y` the ratio is `velocity x y = (x − y)/(x + y)` (`YangMills.SurfaceGravity`), the boost whose Doppler factor is `x/y`. It is the surface gravity of a hole with the horizons `x`, `y` (`velocity_eq_kappaOut`), the gap of two levels (`gap_eq_log_dilation`),
the vacuum at a prime (`RH.BoostRotation.tanh_rapidity`) and the projection of a lattice (`RH.DimensionVelocity.mean_velocity`). Here `y = 1`: the speed `spd n = (n − 1)/(n + 1)` of a number.

* **`rational_speed`**: every rational speed below that of light is the speed of `∏ p^{f p}` for exactly one choice of whole exponents `f`. **`boosts_add`**: two lists of primes compose by Einstein's rule to the two lists together. So the rational speeds are the free abelian group on the primes.
* **`rational_dilation_iff`**: the time dilation of a rational speed is rational too exactly for `v = (k² − 1)/(k² + 1)`. `textbook`: at `k = 2, 3, 5, 7` these are `3/5, 4/5, 12/13, 24/25`, and `3/5` with `4/5` is `35/37`, the speed at `6`.
* **`prime_speeds`**: the speeds `(p² − 1)/(p² + 1)` of all the primes multiply to `2/5`. This is the tree's box purity of the primon gas at `σ = 1` (`RH.DensityFabric.hasProd_tanh`), with its value.
* **`recoil`**: a body of mass `M` that becomes a body of mass `m` and light throws it off with exactly the tree's velocity of the pair `M²`, `m²`, the boost of rapidity `log (M/m)`. **`ladder_recoil`**: for `M = m φⁿ` the rapidity is `n log φ`. So the exponent in the derivation chain's `m = m_e φⁿ` is a rapidity.

`Golden.lean`: `φ` and the primes as one system.

**What it teaches.** A ratio of two positive numbers is a boost and nothing else, which is why the same number turns up wherever a pair does. Multiplication is the addition of boosts along one line, and there the primes do not meet each other. They meet where a second direction is added: `p + 1` boosts at each prime (Hecke), and
the squared speed `1 − 4q/λ²`, which Ramanujan's bound makes negative (`velocitySq_nonpos_iff_ramanujan`).

**Triviality check.** `spd_mul` is `log mn = log m + log n` through `tanh`. `rational_speed` is the fundamental theorem of arithmetic through the bijection `n ↦ (n − 1)/(n + 1)`. The product is Euler's, `ζ(4)/ζ(2)² = (π⁴/90)/(π⁴/36)`, known. `recoil` is the kinematics of a decay into two bodies, known. New in the tree are the statements and that they are about one function.

**What it is not.** A reason that the masses of the particles are powers of `φ`: `ladder_recoil` holds for any real exponent, so for any two masses, and the exponents of the derivation chain are fits (`dag/plans/2027-01-01_derivation_chain_work_list.md`). Nothing on the zeros of `ζ`. That a ratio turns up in two places does not by itself join them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds

open Real YangMills.SurfaceGravity RH.BoostRotation RH.DimensionVelocity

/-! ## 1. The speed of a number -/

/-- The speed of a number, in units of the speed of light: `(n − 1)/(n + 1)`. -/
def spd {F : Type*} [Field F] (n : F) : F := (n - 1) / (n + 1)

/-- It is the tree's velocity of the pair `n`, `1`. -/
theorem spd_eq_velocity (n : ℝ) : spd n = velocity n 1 := rfl

/-- It is the boost of rapidity `½ log n`. -/
theorem spd_eq_tanh {n : ℝ} (hn : 0 < n) : spd n = tanh (rapidity n) := (tanh_rapidity hn).symm

section Ordered

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem abs_spd_lt {n : F} (h : 0 < n) : |spd n| < 1 := by
  have h1 : 0 < n + 1 := by linarith
  rw [spd, abs_lt, lt_div_iff₀ h1, div_lt_one h1]
  constructor <;> linarith

/-- The number with a given speed: the Doppler factor `(1 + v)/(1 − v)`. -/
theorem spd_surj {v : F} (h : |v| < 1) : 0 < (1 + v) / (1 - v) ∧ spd ((1 + v) / (1 - v)) = v := by
  obtain ⟨a, b⟩ := abs_lt.1 h
  have h1 : 0 < 1 - v := by linarith
  refine ⟨div_pos (by linarith) h1, ?_⟩
  have := h1.ne'
  rw [spd, div_sub_one this, div_add_one this, div_div_div_cancel_right₀ this]
  ring

theorem spd_inj {m n : F} (hm : 0 < m) (hn : 0 < n) (h : spd m = spd n) : m = n := by
  rw [spd, spd, div_eq_div_iff (by linarith) (by linarith)] at h
  linarith

/-- **To multiply is to add speeds by Einstein's rule.** (`velocity_mul` of the tree, over any ordered field.) -/
theorem spd_mul {m n : F} (hm : 0 < m) (hn : 0 < n) : spd (m * n) = (spd m + spd n) / (1 + spd m * spd n) := by
  have h1 : m + 1 ≠ 0 := by linarith
  have h2 : n + 1 ≠ 0 := by linarith
  have h3 : m * n + 1 ≠ 0 := by have := mul_pos hm hn; linarith
  have e : 1 + (m - 1) / (m + 1) * ((n - 1) / (n + 1)) = 2 * (m * n + 1) / ((m + 1) * (n + 1)) := by field_simp; ring
  rw [spd, spd, spd, e]
  field_simp
  ring

end Ordered

/-! ## 2. Every rational speed is one combination of prime boosts -/

/-- The primes of `ℤ`, one from each class. -/
def intPrimes : PrimeSystem ℤ Nat.Primes where
  g p := (p : ℕ)
  prime p := Nat.prime_iff_prime_int.1 p.2
  apart p q h := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (Int.natCast_dvd_natCast.1 h))
  all a h := ⟨⟨a.natAbs, Int.prime_iff_natAbs_prime.1 h⟩, Int.associated_natAbs a⟩

/-- The positive rational with the exponents `f`. -/
def num (f : Nat.Primes →₀ ℤ) : ℚ := intPrimes.val ℚ f

theorem num_eq (f : Nat.Primes →₀ ℤ) : num f = f.prod fun p k => ((p : ℕ) : ℚ) ^ k := by
  simp [num, PrimeSystem.val, intPrimes]

theorem num_pos (f : Nat.Primes →₀ ℤ) : 0 < num f := by
  rw [num_eq]; exact Finset.prod_pos fun p _ => zpow_pos (by exact_mod_cast p.2.pos) _

theorem num_inj {f h : Nat.Primes →₀ ℤ} (e : num f = num h) : f = h :=
  intPrimes.exponents_unique ℚ (u := 1) (w := 1) (by simpa [num] using e)

theorem num_surj {x : ℚ} (hx : 0 < x) : ∃ f, num f = x := by
  obtain ⟨u, f, h⟩ := intPrimes.exists_factor ℚ x hx.ne'
  have hf := num_pos f
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨f, by rw [h]; simp [num]⟩
  · exfalso
    have : x = -num f := by rw [h]; simp [num]
    linarith

/-- **Every rational speed below that of light is one combination of prime boosts, and only one**: `v` is the speed of `∏ p^{f p}` for exactly one choice of whole exponents `f`. -/
theorem rational_speed {v : ℚ} (h : |v| < 1) : ∃! f : Nat.Primes →₀ ℤ, v = spd (f.prod fun p k => ((p : ℕ) : ℚ) ^ k) := by
  obtain ⟨h0, h1⟩ := spd_surj h
  obtain ⟨f, hf⟩ := num_surj h0
  refine ⟨f, by simp only [← num_eq]; rw [hf, h1], fun k hk => ?_⟩
  simp only [← num_eq] at hk
  exact num_inj (spd_inj (num_pos k) (num_pos f) (by rw [← hk, hf, h1]))

/-- The boosts add: the speeds of two lists of primes compose by Einstein's rule to the speed of the two lists together. -/
theorem boosts_add (f h : Nat.Primes →₀ ℤ) : spd (num (f + h)) = (spd (num f) + spd (num h)) / (1 + spd (num f) * spd (num h)) := by
  rw [← spd_mul (num_pos f) (num_pos h), num, num, num, PrimeSystem.val_add]

/-- **The speeds with a rational time dilation** are those of the squares: `1 − v²` is the square of a rational exactly for `v = (k² − 1)/(k² + 1)`. At `k = 2, 3, 5` they are `3/5`, `4/5`, `12/13`. -/
theorem rational_dilation_iff {v : ℚ} (h : |v| < 1) : IsSquare (1 - v ^ 2) ↔ ∃ k : ℚ, 0 < k ∧ v = (k ^ 2 - 1) / (k ^ 2 + 1) := by
  obtain ⟨h0, h1⟩ := spd_surj h
  have hv : (1 - v) ≠ 0 := by have := (abs_lt.1 h).2; linarith
  constructor
  · rintro ⟨r, hr⟩
    have e : (1 + v) / (1 - v) = (r / (1 - v)) ^ 2 := by rw [div_pow, div_eq_div_iff hv (pow_ne_zero 2 hv)]; linear_combination (1 - v) * hr
    have hr0 : r / (1 - v) ≠ 0 := by intro h2; rw [e, h2] at h0; norm_num at h0
    refine ⟨|r / (1 - v)|, abs_pos.2 hr0, ?_⟩
    rw [sq_abs, ← e]; exact h1.symm
  · rintro ⟨k, hk, rfl⟩
    have : k ^ 2 + 1 ≠ 0 := by positivity
    exact ⟨2 * k / (k ^ 2 + 1), by field_simp; ring⟩

theorem textbook : spd ((2 : ℚ) ^ 2) = 3 / 5 ∧ spd ((3 : ℚ) ^ 2) = 4 / 5 ∧ spd ((5 : ℚ) ^ 2) = 12 / 13 ∧ spd ((7 : ℚ) ^ 2) = 24 / 25 ∧ spd ((6 : ℚ) ^ 2) = 35 / 37 := by
  norm_num [spd]

/-! ## 3. The speeds of all the primes multiply to `2/5` -/

theorem rapidity_sq (p : ℝ) : rapidity (p ^ 2) = log p := by rw [rapidity, log_pow]; push_cast; ring

theorem primonZ_two : RH.DensityFabric.primonZ 2 = π ^ 2 / 6 := by
  simpa [RH.DensityFabric.primonZ] using hasSum_zeta_two.tsum_eq

theorem primonZ_four : RH.DensityFabric.primonZ 4 = π ^ 4 / 90 := by
  have h := hasSum_zeta_four.tsum_eq
  rw [← h, RH.DensityFabric.primonZ]
  exact tsum_congr fun n => by norm_cast

/-- **The speeds of all the primes multiply to `2/5`**: `∏_p (p² − 1)/(p² + 1) = ζ(4)/ζ(2)² = 2/5`. From the tree's product for the primon gas (`hasProd_tanh`) at `σ = 1`. -/
theorem prime_speeds : HasProd (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ 2 - 1) / (((p : ℕ) : ℝ) ^ 2 + 1)) (2 / 5) := by
  have h := RH.DensityFabric.hasProd_tanh 0 (σ := 1) (by norm_num)
  have e : Real.exp (-RH.DensityFabric.totalDefect 0 1) = 2 / 5 := by
    rw [RH.DensityFabric.totalDefect_eq_doubling 0 (by norm_num), show (2 : ℝ) * (2 * 1) = 4 by norm_num, mul_one, neg_sub, exp_sub, primonZ_two, primonZ_four,
      exp_log (by positivity), RH.DensityFabric.exp_two_log (by positivity)]
    have := pi_ne_zero
    field_simp
    norm_num
  rw [e] at h
  refine h.congr_fun fun p => ?_
  have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
  rw [one_mul, ← rapidity_sq (p : ℕ), tanh_rapidity (pow_pos hp 2)]

/-! ## 4. The exponent of a mass is the rapidity of a recoil -/

/-- **The recoil of light.** A body of mass `M` at rest becomes a body of mass `m` and light of energy `w` (`c = 1`, so `w` is its momentum and that of the body). The body moves with the tree's velocity of the pair `M²`, `m²`, the boost of rapidity `log (M/m)`. -/
theorem recoil {M m E w : ℝ} (hm : 0 < m) (hM : 0 < M) (h1 : E + w = M) (h2 : E ^ 2 - w ^ 2 = m ^ 2) :
    w / E = velocity (M ^ 2) (m ^ 2) ∧ w / E = tanh (log (M / m)) := by
  have hE : E = (M ^ 2 + m ^ 2) / (2 * M) := by
    rw [eq_div_iff (by positivity)]
    have : w = M - E := by linarith
    subst this; linarith
  have hw : w = (M ^ 2 - m ^ 2) / (2 * M) := by
    have : w = M - E := by linarith
    rw [this, hE]; field_simp; ring
  have h : w / E = velocity (M ^ 2) (m ^ 2) := by rw [hE, hw, velocity]; field_simp
  refine ⟨h, h.trans ?_⟩
  rw [← rapidity_sq (M / m), tanh_rapidity (by positivity), velocity]
  field_simp

/-- **A step of `n` on the ladder of `φ` is a boost of `n log φ`**: if `M = m φⁿ`, the recoil has the rapidity `n log φ`. -/
theorem ladder_recoil {M m E w : ℝ} {n : ℝ} (hm : 0 < m) (hM : M = m * goldenRatio ^ n) (h1 : E + w = M) (h2 : E ^ 2 - w ^ 2 = m ^ 2) :
    w / E = tanh (n * log goldenRatio) := by
  have h0 : 0 < goldenRatio ^ n := rpow_pos_of_pos goldenRatio_pos n
  rw [(recoil hm (hM ▸ mul_pos hm h0) h1 h2).2, hM, mul_div_cancel_left₀ _ hm.ne', log_rpow goldenRatio_pos]

end RH.PrimeSpeeds
