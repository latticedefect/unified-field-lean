import Vendor.Whole.Dec30.TwinLink.PairHole
import Vendor.Whole.Dec30.TwinLink.TwinTilt
import Vendor.Whole.Nov19.HeatRamanujan
import Vendor.Whole.Dec29.TrappedLight.PairPrimes
import Vendor.Whole.Dec30.HeatPull.HeatPull

/-!
# The tree's other pairs, joined to the pair of primes

Tom, 2026-12-30, after `PairHole.lean`: "don't we have a bunch of pair stuff to do".

A pair of primes `p < q` read at its level `pq` is the exponent pair at `σ = log p / log(pq)` (`pair_as_exponent`) and a Hecke hole with its
horizons on the primes (`pair_hole_chain`). The tree has pairs in five other places, written for other purposes; each is the same object.

**What was there**, used by name.
* The pair sum of a zero, `RH.HeatRamanujan.pairSum q β = q^β + q^{1−β}`, and `pairSum_sq_le_iff`: within Ramanujan's bound exactly on
  `β = ½` (Nov19, the heat route).
* The heat of a zero at the step `log q`, `sinh²((Re ρ − ½) log q)` (`RH.HeatStep`, `RH.BoundGivesHeat.pairWithin_iff`).
* The launched pair of de Bruijn's flow, `RH.HeatPull.pair x y t z = (z − x)² + (y² − 2t)`, its zeros `x ± i√(y² − 2t)` (`pair_zeros_off`)
  and its landing at `t = y²/2` (`pair_landed`).
* The beam's lock between neighbouring primes, `RH.TrappedLight.beam_neighbours` (`PairPrimes.lean`).
* The window's tilt of Kuznetsov's first term at twin pairs, `twin_first_term_tilt` (`TwinTilt.lean`, rung 1 only).
* The vacuum's hole, `ErgoHecke.mass q = (q + 1)/4`, `spin q = √q/2`, outer horizon `rPlus q = q/2` (Nov17, the hole of the step at `q`).

**What is here.**
* **`pair_is_pairSum`**, **`pair_off_line`**: the pair of primes is the pair sum `pairSum (pq) σ = p + q`, and it is outside Ramanujan's bound
  (`pairSum_sq_le_iff`, `σ ≠ ½`).
* **`pair_heat_at_level`**: its heat at the step `log(pq)` is `sinh²((σ − ½) log(pq)) = (q − p)²/(4pq)`, at the rung `r` `r²/pq`
  (`rung_heat_at_level`).
* **`pair_launch`**: its two exponents `σ`, `1 − σ` are `½ ∓ y`, `y = ½ − σ > 0`; in `HeatPull`'s coordinate `z = (ρ − ½)/i` they are the
  launched pair `±iy`, which the flow's quadratic brings onto the line at `t = y²/2`.
* **`beam_at_rung`**: a beam's latitudes at `p ≤ q` differ in cosine by at most `|γ| · 2 arsinh((q − p)/(2√(pq)))`, the clock turn of
  `clock_turn`, and by at most `|γ|(q − p)/p` (`beam_neighbours`).
* **`rung_first_term_tilt`**: the window moves Kuznetsov's first term at any pair, of level `N = pq`, by at most `v/(π√N)`: `twin_first_term_tilt`
  at every rung (read at `K = √(N + 1)`).
* **`vacuum_is_pair_hole`**, **`three_holes_one_spin`**: the vacuum's hole of the step at `N` is the pair hole of `(1, N)`, horizons `1/2` and
  `N/2`. At the level `N = pq` the extremal hole, the pair's hole and the vacuum's have one spin `√N/2`, and the pair's mass `(p + q)/4` lies
  strictly between the other two.
* **`pair_joins_chain`** states them together.

**What it teaches.** The pair of primes was already in the tree five times under other names. As the pair sum of a zero, it is a zero off
the line, with heat r²/pq at its own level. As de Bruijn's launched pair, it would land on the line in time y²/2. As two latitudes of a beam,
they are locked by the clock turn. Kuznetsov's tilt of it is bounded by its level alone. As a hole, it sits between the extremal hole and the
vacuum, which share its spin. The rung is the one number that moves all five.

**Triviality check.** `pair_is_pairSum` is `pair_as_exponent`; `pair_off_line` is `pairSum_sq_le_iff`; `pair_heat_at_level` is `pair_sinh`
after `(σ − ½) log(pq) = −½ log(q/p)`; `pair_launch` is `pair_zeros_off` and `pair_landed` at the pair's height; `beam_at_rung` is the
Lipschitz bound with `clock_turn`; `rung_first_term_tilt` is `twin_first_term_tilt` at `K = √(N + 1)`; `three_holes_one_spin` is
`pair_in_band` divided by 4. The content is that these are one object.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.HeckeHoles (kerrDelta)

/-! ## The pair sum and the heat -/

/-- **The pair of primes is a pair sum**: `pairSum (pq) σ = p + q` at `σ = log p / log(pq)`. -/
theorem pair_is_pairSum {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : RH.HeatRamanujan.pairSum (p * q) (pairExp p q) = p + q := by
  unfold RH.HeatRamanujan.pairSum
  rw [(pair_as_exponent hp hq).1, (pair_as_exponent hp hq).2]

/-- **It is outside Ramanujan's bound**: `(p + q)² ≤ 4pq` fails, because `σ ≠ ½` (`RH.HeatRamanujan.pairSum_sq_le_iff`). -/
theorem pair_off_line {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    pairExp p q ≠ 1 / 2 ∧ ¬ RH.HeatRamanujan.pairSum (p * q) (pairExp p q) ^ 2 ≤ 4 * (p * q) := by
  have hne : pairExp p q ≠ 1 / 2 := (pair_in_band hp hpq).2.1.ne
  refine ⟨hne, ?_⟩
  rw [RH.HeatRamanujan.pairSum_sq_le_iff (by nlinarith) (by nlinarith)]
  exact hne

/-- **Its heat at its own level**: `sinh²((σ − ½) log(pq)) = (q − p)²/(4pq)`, the heat of `RH.HeatStep` at the step `log(pq)`. -/
theorem pair_heat_at_level {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    Real.sinh ((pairExp p q - 1 / 2) * Real.log (p * q)) ^ 2 = (q - p) ^ 2 / (4 * (p * q)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hl : Real.log (p * q) = Real.log p + Real.log q := Real.log_mul hp0.ne' hq0.ne'
  have hσ : (pairExp p q - 1 / 2) * Real.log (p * q) = -(Real.log (q / p) / 2) := by
    unfold pairExp
    rw [Real.log_div hq0.ne' hp0.ne', hl]
    field_simp
    ring
  rw [hσ, Real.sinh_neg, neg_sq, pair_sinh hp0 hq0, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- **At the rung `r`** the heat is `r²/pq`. -/
theorem rung_heat_at_level {m r : ℝ} (hp : 1 < m - r) (hr : 0 < r) :
    Real.sinh ((pairExp (m - r) (m + r) - 1 / 2) * Real.log ((m - r) * (m + r))) ^ 2 = r ^ 2 / ((m - r) * (m + r)) := by
  rw [pair_heat_at_level hp (by linarith)]
  have : 0 < (m - r) * (m + r) := by nlinarith
  field_simp
  ring

/-! ## De Bruijn's launched pair -/

/-- **The pair as a launched pair**: its exponents are `½ ∓ y` with `y = ½ − σ > 0`; in the coordinate `z = (ρ − ½)/i` of `RH.HeatPull` they
are the zeros `±iy` of `pair 0 y 0`, and from `t = y²/2` on every zero of `pair 0 y t` is on the line. -/
theorem pair_launch {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    0 < 1 / 2 - pairExp p q ∧ 1 / 2 - (1 / 2 - pairExp p q) = pairExp p q ∧ 1 / 2 + (1 / 2 - pairExp p q) = 1 - pairExp p q ∧
      (∀ z : ℂ, RH.HeatPull.pair 0 (1 / 2 - pairExp p q) 0 z = 0 ↔ z.re = 0 ∧ z.im ^ 2 = (1 / 2 - pairExp p q) ^ 2) ∧
      ∀ t : ℝ, (1 / 2 - pairExp p q) ^ 2 ≤ 2 * t → ∀ z : ℂ, RH.HeatPull.pair 0 (1 / 2 - pairExp p q) t z = 0 → z.im = 0 := by
  have hy : 0 < 1 / 2 - pairExp p q := by linarith [(pair_in_band hp hpq).2.1]
  refine ⟨hy, by ring, by ring, fun z => ?_, fun t ht z hz => RH.HeatPull.pair_landed ht z hz⟩
  have h := RH.HeatPull.pair_zeros_off (x := 0) (t := 0) (y := 1 / 2 - pairExp p q) (by have := pow_pos hy 2; linarith) z
  simpa using h

/-! ## The beam and the window -/

/-- **A beam at a pair**: its latitudes at `p ≤ q` differ in cosine by at most `|γ|` times the clock turn `log(q/p) = 2 arsinh((q − p)/(2√(pq)))`,
and by at most `|γ|(q − p)/p` (`RH.TrappedLight.beam_neighbours`). -/
theorem beam_at_rung (γ : ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    |cos (γ * Real.log q) - cos (γ * Real.log p)| ≤ |γ| * (2 * Real.arsinh ((q - p) / (2 * √(p * q)))) ∧
      |cos (γ * Real.log q) - cos (γ * Real.log p)| ≤ |γ| * ((q - p) / p) := by
  have hq : 0 < q := hp.trans_le hpq
  refine ⟨(abs_cos_sub_cos_le _ _).trans (le_of_eq ?_), RH.TrappedLight.beam_neighbours γ hp hpq⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hp hpq)), ← Real.log_div hq.ne' hp.ne', clock_turn hp hq]

/-- **The window's tilt at every rung**: Kuznetsov's first term at a pair of level `N > 0` is moved by at most `v/(π√N)`. This is
`twin_first_term_tilt` read at `K = √(N + 1)`, where `K² − 1 = N`. -/
theorem rung_first_term_tilt {N t v : ℝ} (hN : 0 < N) (ht : 0 < t) (hv : 0 ≤ v) :
    |(-Real.arsinh (2 * t / (4 * π * √N))) * (2 * v / t)| ≤ v / (π * √N) := by
  have hK : 1 < √(N + 1) := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have h := twin_first_term_tilt hK ht hv
  have e : √(N + 1) ^ 2 - 1 = N := by rw [Real.sq_sqrt (by linarith)]; ring
  rwa [e] at h

/-! ## The vacuum's hole -/

/-- **The vacuum's hole is the pair hole of `(1, N)`**: the hole of the step at `N` (`ErgoHecke.mass`, `ErgoHecke.spin`) has its horizons at
`1/2` and `N/2`, free light's two roots `1` and `N`, halved. -/
theorem vacuum_is_pair_hole {N : ℝ} (hN : 0 ≤ N) (r : ℝ) :
    kerrDelta (ErgoHecke.mass N) (ErgoHecke.spin N) r = 0 ↔ r = 1 / 2 ∨ r = N / 2 := by
  have h := (pair_hole_horizons zero_le_one hN r).1
  rw [one_mul, add_comm (1 : ℝ) N] at h
  exact h

/-- **Three holes, one spin**: at the level `N = pq` the extremal hole (mass = spin), the pair's hole (mass `(p + q)/4`) and the vacuum's hole
(mass `(N + 1)/4`) have the spin `√N/2`, and the pair's mass lies strictly between the other two (`pair_in_band`). -/
theorem three_holes_one_spin {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    ErgoHecke.spin (p * q) < (p + q) / 4 ∧ (p + q) / 4 < ErgoHecke.mass (p * q) ∧ ErgoHecke.spin (p * q) = √(p * q) / 2 := by
  obtain ⟨-, -, h1, h2⟩ := pair_in_band hp hpq
  unfold ErgoHecke.spin ErgoHecke.mass
  exact ⟨by linarith, by linarith, rfl⟩

/-! ## The pairs, start to finish -/

/-- **The tree's pairs are the pair of primes.** For `1 < p < q`: the pair sum at `σ = log p / log(pq)` is `p + q` and lies outside Ramanujan's
bound; its heat at the step `log(pq)` is `(q − p)²/(4pq)`; it is de Bruijn's launched pair at the height `y = ½ − σ`, landed from `t = y²/2`; a beam's
latitudes at `p, q` are locked by the clock turn; the window's tilt at the pair is at most `v/(π√(pq))`; and its hole lies strictly between the
extremal hole and the vacuum's, which share its spin and whose horizons are `1/2` and `pq/2`. -/
theorem pair_joins_chain {p q : ℝ} (hp : 1 < p) (hpq : p < q) (γ : ℝ) {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    -- the pair sum, off the line
    RH.HeatRamanujan.pairSum (p * q) (pairExp p q) = p + q ∧ ¬ RH.HeatRamanujan.pairSum (p * q) (pairExp p q) ^ 2 ≤ 4 * (p * q) ∧
    -- its heat at its own level
    Real.sinh ((pairExp p q - 1 / 2) * Real.log (p * q)) ^ 2 = (q - p) ^ 2 / (4 * (p * q)) ∧
    -- de Bruijn's launched pair, and its landing
    0 < 1 / 2 - pairExp p q ∧
    (∀ s : ℝ, (1 / 2 - pairExp p q) ^ 2 ≤ 2 * s → ∀ z : ℂ, RH.HeatPull.pair 0 (1 / 2 - pairExp p q) s z = 0 → z.im = 0) ∧
    -- the beam locked by the clock turn
    |cos (γ * Real.log q) - cos (γ * Real.log p)| ≤ |γ| * (2 * Real.arsinh ((q - p) / (2 * √(p * q)))) ∧
    -- the window's tilt
    |(-Real.arsinh (2 * t / (4 * π * √(p * q)))) * (2 * v / t)| ≤ v / (π * √(p * q)) ∧
    -- three holes, one spin
    ErgoHecke.spin (p * q) < (p + q) / 4 ∧ (p + q) / 4 < ErgoHecke.mass (p * q) ∧
    (∀ r : ℝ, kerrDelta (ErgoHecke.mass (p * q)) (ErgoHecke.spin (p * q)) r = 0 ↔ r = 1 / 2 ∨ r = p * q / 2) := by
  have hp0 : 0 < p := by linarith
  have hq1 : 1 < q := by linarith
  have hN : 0 < p * q := by positivity
  obtain ⟨hy, -, -, -, hland⟩ := pair_launch hp hpq
  exact ⟨pair_is_pairSum hp hq1, (pair_off_line hp hpq).2, pair_heat_at_level hp hpq, hy, hland,
    (beam_at_rung γ hp0 hpq.le).1, rung_first_term_tilt hN ht hv, (three_holes_one_spin hp hpq).1,
    (three_holes_one_spin hp hpq).2.1, fun r => vacuum_is_pair_hole hN.le r⟩

end RH.TwinLink
