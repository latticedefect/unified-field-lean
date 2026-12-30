import Vendor.Whole.Dec30.TwinLink.PairJoins
import Vendor.Whole.Dec18.TurokCmHartnollMp.GlobalHoles
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Vendor.Whole.Dec26.HalfTurns.HalfTurns
import Vendor.Whole.Nov22.HeckeTouch.RungsTouch

/-!
# The holes of a level: every divisor pair of `N` is a hole of spin `√N/2`, and their traces add up to the vacuum of `N`

Tom, 2026-12-30, on the vacuum's mass `(23 · 29 + 1)/4 = 167`: "wire in to 167 hoels but can't we do all of them?".

A pair of primes `p, q` is a Hecke hole at the level `pq` (`pair_hole_chain`), and the vacuum's hole of the step at `N` is the pair hole of
`(1, N)` (`vacuum_is_pair_hole`). Both are cases of one object: each divisor `d` of a level `N` gives the hole with horizons `d/2` and `N/(2d)`.

**What was there**, used by name: `pair_hole_horizons`, `spin_le_mass` (`PairHole.lean`); `ErgoHecke.mass`; the rung hole and its touch, `RH.TouchStep.touch`, `touch_eq`, `ergospheres_touch` (Nov16) and `RH.RungsTouch.rung_horizon_gap`,
`eisenstein_photon_at_touch` (Nov22); Fricke and Frobenius, `RH.HalfTurns.frickeM`, `frobM`, `sky_frickeM`, `sky_frobM` (Dec26); the holes of the rank-8 genus,
`RH.GlobalHoles.pairTrace`, `pair_horizons`, `e8Neighbours_eq_pairs` (four holes at `q = p⁶`, horizons `p^k/2`, `p^{6−k}/2`, whose traces add up
to the global trace `e8Neighbours p`); Mathlib's `ArithmeticFunction.sigma`, `sigma_one_apply`, `sigma_one_apply_prime_pow`,
`isMultiplicative_sigma`, `Nat.sum_div_divisors`.

* **`level_hole`**: for `d ∣ N` the hole of mass `(d + N/d)/4` and spin `√N/2` has its horizons at `d/2` and `(N/d)/2`.
* **`level_hole_between`**: for `N > 0` every such hole lies between the extremal hole (mass `√N/2`) and the vacuum's (mass `(N + 1)/4`, the
  divisor `1`).
* **`level_holes_trace`**: summed over the divisors, the traces `d + N/d` are `2σ(N)`: the holes of a level, each counted from both of its
  horizons, add up to twice the vacuum eigenvalue `σ(N) = Σ_{d ∣ N} d` of the level.
* **`semiprime_holes`**: at `N = pq` there are two holes, the vacuum `(1, pq)` and the pair `(p, q)`, and `σ(pq) = (1 + pq) + (p + q)`: the
  level's vacuum eigenvalue is the vacuum hole's trace plus the prime pair's.
* **`prime_level_one_hole`**: at a prime level `ℓ` there is one hole, the vacuum, `σ(ℓ) = ℓ + 1`.
* **`vacuum_mass_level`**: every whole number `M ≥ 1` is the vacuum's mass at the level `4M − 1`.
* **`e8_holes_are_level_holes`**: the four holes of the rank-8 genus are the holes of the level `p⁶` at the divisors `p^k`, and its global
  trace is `σ(p⁶) + p³`, the extremal centre counted as a full pair.
* **`at_167`**: `4 · 167 − 1 = 23 · 29`; at the level 667 the vacuum has mass 167 and the pair `(23, 29)` mass 13, and `σ(667) = 720 =
  4 (167 + 13)`. The prime level 167 itself has the one hole of mass `42`. At `163 · 167` the pair's mass is `165/2`.
* **`level_swap`**: the swap of a level hole's two horizons is Frobenius on the pair and Fricke's involution of the level. `RH.HalfTurns.frobM N`
  takes the Frobenius root `d` to `N/d` and back (`sky_frobM`), and `RH.HalfTurns.frickeM N`, `τ ↦ −1/(Nτ)`, takes `i d/N` to `i (N/d)/N`
  (`sky_frickeM`): the divisor pair `d ↔ N/d` that Fricke swaps on eta quotients `∏ η(dτ)^{r_d}`
  (`intake/raw/thesis_rh/notes/hjo_solomon_brandt_map_2026-08-31.md`, §4.3(a)), read at `τ = 2ir/N` on the horizon `r`.
* **The touch** (Tom: "isn't the math in there", "it should be you might not be searching"). The tree's rung hole `M = D/4`, `a = √(D − 1)/2`
  (`RH.TouchStep.touch`, Nov16; `RH.RungsTouch`, Nov22) is the vacuum's hole of the level `D − 1`. **`vacuum_is_rung_hole`**: at the level `N`
  the vacuum is the rung hole of `D = N + 1`, its touch `½ log N` (`RH.TouchStep.touch_eq`), its horizon gap `(N − 1)/2`, the rung of the pair
  `(1, N)` (`RH.RungsTouch.rung_horizon_gap`). **`hole_touch`**: every hole's trace is `d + e = 2√(de) cosh(½ log(e/d))`, its touch
  `½ log(e/d)` (`RH.TouchStep.ergospheres_touch` at every split). **`level_sigma_touch`**: so `2σ(N) = Σ_{d ∣ N} 2√N cosh(½ log((N/d)/d))`:
  the level's eigenvalue is `√N` times the sum of its holes' `cosh` of touch. At `N = p^k` the vacuum term alone is Eisenstein's photon at the
  touch, `RH.RungsTouch.eisenstein_photon_at_touch`.
* **`level_holes_chain`** states them together.

**What it teaches.** A level is a family of black holes, one for each way of splitting it into two divisors, all with the spin `√N/2`. The
vacuum is the outermost of them (the split `1 · N`). The level's own eigenvalue `σ(N)` is the sum of their traces. A prime pair `p, q` is the
innermost hole of the level `pq`, and the only other hole there is the vacuum. So the pair and the vacuum split `σ(pq)` between them. The
rank-8 genus is the same picture at `N = p⁶`. The 167 of `23 · 29` is the vacuum's mass at one level among all of them: every whole number is
the vacuum's mass at `4M − 1`.

**Triviality check.** `level_hole` is `pair_hole_horizons` at `(d, N/d)`; `level_hole_between` is the mean inequality and `(d − 1)(N/d − 1) ≥ 0`;
`level_holes_trace` is `Σ d + Σ N/d` over the divisors; `semiprime_holes` is multiplicativity of `σ`; `e8_holes_are_level_holes` reads the tree's
four holes and `e8Neighbours` against `σ(p⁶)`. The content is the reading: the pair, the vacuum and the genus holes are the holes of a level.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.HeckeHoles (kerrDelta)

/-! ## The holes of a level -/

/-- **Each divisor of a level is a hole**: for `d ∣ N` the hole of mass `(d + N/d)/4` and spin `√N/2` has its horizons at `d/2` and
`(N/d)/2`. -/
theorem level_hole {N d : ℕ} (hd : d ∣ N) (r : ℝ) :
    kerrDelta (((d : ℝ) + ((N / d : ℕ) : ℝ)) / 4) (√(N : ℝ) / 2) r = 0 ↔ r = (d : ℝ) / 2 ∨ r = ((N / d : ℕ) : ℝ) / 2 := by
  have h : (d : ℝ) * ((N / d : ℕ) : ℝ) = N := by exact_mod_cast Nat.mul_div_cancel' hd
  have := (pair_hole_horizons (Nat.cast_nonneg d) (Nat.cast_nonneg (N / d)) r).1
  rwa [h] at this

/-- **Every hole of a level lies between the extremal hole and the vacuum's**: mass between `√N/2` and `(N + 1)/4`. -/
theorem level_hole_between {N d : ℕ} (hN : 0 < N) (hd : d ∣ N) :
    √(N : ℝ) / 2 ≤ ((d : ℝ) + ((N / d : ℕ) : ℝ)) / 4 ∧ ((d : ℝ) + ((N / d : ℕ) : ℝ)) / 4 ≤ ((N : ℝ) + 1) / 4 := by
  have h : (d : ℝ) * ((N / d : ℕ) : ℝ) = N := by exact_mod_cast Nat.mul_div_cancel' hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have he1 : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hN hd) hd0
  constructor
  · have := spin_le_mass (Nat.cast_nonneg d) (Nat.cast_nonneg (N / d))
    rwa [h] at this
  · nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 he1)]

/-- **The traces of a level add up to its vacuum**: `Σ_{d ∣ N} (d + N/d) = 2σ(N)`. -/
theorem level_holes_trace (N : ℕ) :
    ∑ d ∈ N.divisors, ((d : ℝ) + ((N / d : ℕ) : ℝ)) = 2 * (ArithmeticFunction.sigma 1 N : ℝ) := by
  rw [Finset.sum_add_distrib, ArithmeticFunction.sigma_one_apply]
  have h := Nat.sum_div_divisors N (fun d => (d : ℝ))
  rw [h]
  push_cast
  ring

/-- `σ(p) = 1 + p` at a prime. -/
theorem sigma_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = 1 + p := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simpa [Finset.sum_range_succ] using h

/-- **A semiprime level has two holes, the vacuum and the prime pair**: their horizons are `1/2, pq/2` and `p/2, q/2`, and
`σ(pq) = (1 + pq) + (p + q)`. -/
theorem semiprime_holes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∀ r : ℝ, kerrDelta (((1 : ℕ) + ((p * q / 1 : ℕ) : ℝ)) / 4) (√((p * q : ℕ) : ℝ) / 2) r = 0 ↔
        r = ((1 : ℕ) : ℝ) / 2 ∨ r = ((p * q / 1 : ℕ) : ℝ) / 2) ∧
      (∀ r : ℝ, kerrDelta (((p : ℝ) + ((p * q / p : ℕ) : ℝ)) / 4) (√((p * q : ℕ) : ℝ) / 2) r = 0 ↔
        r = (p : ℝ) / 2 ∨ r = ((p * q / p : ℕ) : ℝ) / 2) ∧
      p * q / p = q ∧ ArithmeticFunction.sigma 1 (p * q) = (1 + p * q) + (p + q) := by
  refine ⟨fun r => level_hole (one_dvd _) r, fun r => level_hole (dvd_mul_right p q) r,
    Nat.mul_div_cancel_left q hp.pos, ?_⟩
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).2 hpq), sigma_prime hp, sigma_prime hq]
  ring

/-- **A prime level has one hole, the vacuum**: the divisors of `ℓ` are `1` and `ℓ`, and `σ(ℓ) = ℓ + 1`. -/
theorem prime_level_one_hole {ℓ : ℕ} (hℓ : ℓ.Prime) : ℓ.divisors = {1, ℓ} ∧ ArithmeticFunction.sigma 1 ℓ = ℓ + 1 := by
  refine ⟨Nat.Prime.divisors hℓ, ?_⟩
  rw [sigma_prime hℓ]; ring

/-- **Every whole number is a vacuum's mass**: `M` is the mass of the vacuum's hole at the level `4M − 1`. -/
theorem vacuum_mass_level (M : ℕ) (hM : 1 ≤ M) : ErgoHecke.mass ((4 * M - 1 : ℕ) : ℝ) = M := by
  unfold ErgoHecke.mass
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-! ## The genus holes and 167 -/

/-- **The four holes of the rank-8 genus are the holes of the level `p⁶`**: `p^k` divides `p⁶` with cofactor `p^{6−k}`, the tree's hole of
`pairTrace p k` has its horizons there (`RH.GlobalHoles.pair_horizons`), and the global trace is `σ(p⁶) + p³`, the extremal centre counted as a
full pair. -/
theorem e8_holes_are_level_holes {p : ℕ} (hp : p.Prime) :
    (∀ k : ℕ, k ≤ 6 → p ^ k ∣ p ^ 6 ∧ p ^ 6 / p ^ k = p ^ (6 - k) ∧
      kerrDelta (RH.GlobalHoles.pairTrace p k / 4) (√((p : ℝ) ^ 6) / 2) ((p : ℝ) ^ k / 2) = 0 ∧
      kerrDelta (RH.GlobalHoles.pairTrace p k / 4) (√((p : ℝ) ^ 6) / 2) ((p : ℝ) ^ (6 - k) / 2) = 0) ∧
    RH.GluedGenus.e8Neighbours p = ArithmeticFunction.sigma 1 (p ^ 6) + p ^ 3 ∧
    (RH.GluedGenus.e8Neighbours p : ℝ) = RH.GlobalHoles.pairTrace p 0 + RH.GlobalHoles.pairTrace p 1 +
      RH.GlobalHoles.pairTrace p 2 + RH.GlobalHoles.pairTrace p 3 := by
  refine ⟨fun k hk => ⟨pow_dvd_pow p hk, ?_, RH.GlobalHoles.pair_horizons p k hk⟩, ?_, RH.GlobalHoles.e8Neighbours_eq_pairs p⟩
  · rw [Nat.pow_div hk hp.pos]
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    rfl

/-- **At 167.** `4 · 167 − 1 = 23 · 29`. At the level 667 the vacuum's hole has mass 167 and the pair `(23, 29)` mass 13, and
`σ(667) = 720 = 4 (167 + 13)`. The prime level 167 has one hole, the vacuum, of mass 42. At `163 · 167` the pair's mass is `165/2`. -/
theorem at_167 :
    4 * 167 - 1 = 23 * 29 ∧ ErgoHecke.mass (23 * 29 : ℝ) = 167 ∧ ((23 : ℝ) + 29) / 4 = 13 ∧
      ArithmeticFunction.sigma 1 (23 * 29) = (1 + 23 * 29) + (23 + 29) ∧ ArithmeticFunction.sigma 1 (23 * 29) = 720 ∧
      (720 : ℝ) = 4 * (167 + 13) ∧
      ArithmeticFunction.sigma 1 167 = 167 + 1 ∧ ErgoHecke.mass (167 : ℝ) = 42 ∧ ((163 : ℝ) + 167) / 4 = 165 / 2 := by
  have h := (semiprime_holes (p := 23) (q := 29) (by norm_num) (by norm_num) (by norm_num)).2.2.2
  refine ⟨by norm_num, by unfold ErgoHecke.mass; norm_num, by norm_num, h, by rw [h], by norm_num,
    (prime_level_one_hole (by norm_num)).2, by unfold ErgoHecke.mass; norm_num, by norm_num⟩

/-! ## The swap of the horizons is Frobenius and Fricke -/

/-- **The swap of a level hole's horizons is Frobenius and Fricke.** For `d ∣ N`, `N > 0`: the inversion `r ↦ a²/r`, `a = √N/2`, takes the horizon
`d/2` to `(N/d)/2`; Frobenius on the pair, `RH.HalfTurns.frobM N` (`w ↦ N/w`), takes the root `d` to `N/d` and back; and Fricke's involution
`RH.HalfTurns.frickeM N` (`τ ↦ −1/(Nτ)`) takes `i d/N` to `i (N/d)/N`, the point of the horizon `r` read at `τ = 2ir/N`. -/
theorem level_swap {N d : ℕ} (hN : 0 < N) (hd : d ∣ N) :
    (√(N : ℝ) / 2) ^ 2 / ((d : ℝ) / 2) = ((N / d : ℕ) : ℝ) / 2 ∧
      RH.PenroseSky.sky (RH.HalfTurns.frobM (N : ℂ)) (d : ℂ) = ((N / d : ℕ) : ℂ) ∧
      RH.PenroseSky.sky (RH.HalfTurns.frobM (N : ℂ)) ((N / d : ℕ) : ℂ) = (d : ℂ) ∧
      RH.PenroseSky.sky (RH.HalfTurns.frickeM (N : ℂ)) (Complex.I * (d : ℂ) / (N : ℂ)) = Complex.I * ((N / d : ℕ) : ℂ) / (N : ℂ) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have he0 : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN hd) hd0
  have hR : (d : ℝ) * ((N / d : ℕ) : ℝ) = N := by exact_mod_cast Nat.mul_div_cancel' hd
  have hC : (d : ℂ) * ((N / d : ℕ) : ℂ) = N := by exact_mod_cast Nat.mul_div_cancel' hd
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have heC : ((N / d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← hR]; field_simp
  · rw [RH.HalfTurns.sky_frobM, ← hC]; field_simp
  · rw [RH.HalfTurns.sky_frobM, ← hC]; field_simp
  · rw [RH.HalfTurns.sky_frickeM, ← hC]
    field_simp
    ring_nf
    rw [Complex.I_sq]

/-! ## The touch: the tree's rung holes -/

/-- **The vacuum of a level is the tree's rung hole**: at the level `N > 1` the vacuum's hole (`ErgoHecke.mass`, `ErgoHecke.spin`) is the rung hole of
`D = N + 1`, `M = D/4`, `a = √(D − 1)/2`; its touch is `½ log N` (`RH.TouchStep.touch_eq`) and its horizon gap `(N − 1)/2`, the rung of the pair
`(1, N)` (`RH.RungsTouch.rung_horizon_gap`). -/
theorem vacuum_is_rung_hole {N : ℝ} (hN : 1 < N) :
    ErgoHecke.mass N = (N + 1) / 4 ∧ ErgoHecke.spin N = √((N + 1) - 1) / 2 ∧ RH.TouchStep.touch (N + 1) = Real.log N / 2 ∧
      RH.KerrComplexTime.rp ((N + 1) / 4) (√((N + 1) - 1) / 2) - RH.KerrComplexTime.rm ((N + 1) / 4) (√((N + 1) - 1) / 2) = (N - 1) / 2 := by
  refine ⟨rfl, by unfold ErgoHecke.spin; ring_nf, ?_, ?_⟩
  · rw [RH.TouchStep.touch_eq (by linarith)]; ring_nf
  · rw [RH.RungsTouch.rung_horizon_gap (by linarith)]; ring

/-- **Every hole's trace is its touch**: for `d, e > 0`, `d + e = 2√(de) cosh(½ log(e/d))`: mass `= spin · cosh(touch)`, the touch
`½ log(r₊/r₋)` of `RH.TouchStep.touch` read at every split. -/
theorem hole_touch {d e : ℝ} (hd : 0 < d) (he : 0 < e) : d + e = 2 * √(d * e) * Real.cosh (Real.log (e / d) / 2) := by
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  have hse : 0 < √e := Real.sqrt_pos.2 he
  have hd2 : √d ^ 2 = d := Real.sq_sqrt hd.le
  have he2 : √e ^ 2 = e := Real.sq_sqrt he.le
  rw [Real.cosh_eq, Real.exp_neg, exp_half_log (div_pos he hd), Real.sqrt_div he.le, Real.sqrt_mul hd.le]
  field_simp
  linarith [hd2, he2]

/-- **The level's eigenvalue is the sum of its holes' touches**: `2σ(N) = Σ_{d ∣ N} 2√N cosh(½ log((N/d)/d))`. At `N = p^k` the vacuum
term is Eisenstein's photon at the touch (`RH.RungsTouch.eisenstein_photon_at_touch`). -/
theorem level_sigma_touch {N : ℕ} (hN : 0 < N) :
    2 * (ArithmeticFunction.sigma 1 N : ℝ) =
      ∑ d ∈ N.divisors, 2 * √(N : ℝ) * Real.cosh (Real.log (((N / d : ℕ) : ℝ) / (d : ℝ)) / 2) := by
  rw [← level_holes_trace]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdv : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdv hN
  have he0 : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN hdv) hd0
  have hR : (d : ℝ) * ((N / d : ℕ) : ℝ) = N := by exact_mod_cast Nat.mul_div_cancel' hdv
  rw [hole_touch (by exact_mod_cast hd0) (by exact_mod_cast he0), hR]

/-! ## The holes of a level, start to finish -/

/-- **The holes of a level.** For every level `N > 0`: each divisor `d` gives the hole of spin `√N/2` with horizons `d/2`, `(N/d)/2`, between
the extremal hole and the vacuum's; the traces add up to `2σ(N)`. At a semiprime `pq` the two holes are the vacuum and the prime pair, and
`σ(pq) = (1 + pq) + (p + q)`; at a prime level the vacuum is the only hole. Every whole number `M` is the vacuum's mass at `4M − 1`. The rank-8
genus's four holes are the level `p⁶`'s, its global trace `σ(p⁶) + p³`. At `667 = 23 · 29 = 4 · 167 − 1` the vacuum has mass 167. -/
theorem level_holes_chain :
    (∀ N d : ℕ, d ∣ N → ∀ r : ℝ,
      kerrDelta (((d : ℝ) + ((N / d : ℕ) : ℝ)) / 4) (√(N : ℝ) / 2) r = 0 ↔ r = (d : ℝ) / 2 ∨ r = ((N / d : ℕ) : ℝ) / 2) ∧
    (∀ N d : ℕ, 0 < N → d ∣ N → √(N : ℝ) / 2 ≤ ((d : ℝ) + ((N / d : ℕ) : ℝ)) / 4 ∧
      ((d : ℝ) + ((N / d : ℕ) : ℝ)) / 4 ≤ ((N : ℝ) + 1) / 4) ∧
    (∀ N : ℕ, ∑ d ∈ N.divisors, ((d : ℝ) + ((N / d : ℕ) : ℝ)) = 2 * (ArithmeticFunction.sigma 1 N : ℝ)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ArithmeticFunction.sigma 1 (p * q) = (1 + p * q) + (p + q)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ.divisors = {1, ℓ} ∧ ArithmeticFunction.sigma 1 ℓ = ℓ + 1) ∧
    (∀ M : ℕ, 1 ≤ M → ErgoHecke.mass ((4 * M - 1 : ℕ) : ℝ) = M) ∧
    (∀ p : ℕ, p.Prime → RH.GluedGenus.e8Neighbours p = ArithmeticFunction.sigma 1 (p ^ 6) + p ^ 3) ∧
    (4 * 167 - 1 = 23 * 29 ∧ ErgoHecke.mass (23 * 29 : ℝ) = 167 ∧ ((23 : ℝ) + 29) / 4 = 13 ∧
      ArithmeticFunction.sigma 1 (23 * 29) = 720) :=
  ⟨fun _ _ hd r => level_hole hd r, fun _ _ hN hd => level_hole_between hN hd, level_holes_trace,
    fun _ _ hp hq hpq => (semiprime_holes hp hq hpq).2.2.2, fun _ hℓ => prime_level_one_hole hℓ, vacuum_mass_level,
    fun _ hp => (e8_holes_are_level_holes hp).2.1,
    ⟨at_167.1, at_167.2.1, at_167.2.2.1, at_167.2.2.2.2.1⟩⟩

end RH.TwinLink
