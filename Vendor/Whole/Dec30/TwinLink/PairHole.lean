import Vendor.Whole.Dec30.TwinLink.Rungs
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles
import Vendor.Whole.Dec18.TurokCmHartnollMp.CodeZeta
import Vendor.Whole.Dec24.InversionPath.TwistJoin

/-!
# A pair of primes is a Hecke hole with its horizons on the primes; the codes are the holes on the other side of extremal

Tom, 2026-12-30, on the rungs (`Rungs.lean`): "you're not thinking about how this connect so thte other stuff", "reall comne on we are
centering the wave between two primes have you seen the codes", "Write the Lean".

**What was there**, used by name. The Hecke black holes `RH.HeckeHoles`: the Frobenius pair of `λ` at `q` is the hole `M = λ/4`,
`a = √q/2`, with horizon function `kerrDelta M a r = r² − 2Mr + a²` (`kerrDelta_hole_eq_zero_iff`: `r` is a horizon iff `2r` is a root of
`z² − λz + q`), and it has no real horizon exactly below Ramanujan's edge (`hole_no_horizon_iff`). The inversion `r ↦ a²/r` that exchanges a
hole's two horizons is the bit of the code tensor (`RH.InversionPath.inversion_shift`, `hole_is_inversion_character`); in `𝔽₈` it is the
twist that makes the Golay code from three Hamming codes, and its transform is a Kloosterman sum (`RH.InversionPath.walshZ_inv8_eq_kloosterman`)
within Hasse's bound (`golay_twist_hasse`). The codes' zeta functions are over-extremal holes at `q = 2` (`RH.CodeZeta.hamming_hole`,
`golay_holes`). The rungs: `rung_phase`, `pair_as_exponent`, `pair_in_band` (`Rungs.lean`).

**1. The pair is a hole whose horizons are the primes.** `pair_hole_factor`, `pair_hole_horizons`: the Hecke hole of `λ = p + q` at the
level `pq` has horizon function `(r − p/2)(r − q/2)`: its two horizons are `p/2` and `q/2`, and its Frobenius roots are `p` and `q`.
`pair_hole_strip`: for `p, q = m ∓ r` the horizons are `r` apart and `M² − a² = r²/4`. `three_pair_holes`: at Tom's pairs `11, 13`,
`163, 167`, `23, 29` the horizons are 1, 2 and 3 apart.

**2. It is past the edge; extremal is one prime.** `pair_past_edge`: for `p ≠ q` the hole has a real horizon and `λ² − 4pq = (q − p)² > 0`.
`pair_extremal_iff`: the mass equals the spin, `(p + q)/4 = √(pq)/2`, exactly when `p = q`; `spin_le_mass`: otherwise the spin is below the mass.

**3. Centring the wave is the hole's inversion.** `pair_inversion`: `r ↦ a²/r` with `a = √(pq)/2` takes `p/2` to `q/2` and back and fixes
`a`: the inversion that swaps the two primes is the one whose character is the code's bit, and its fixed circle `|r| = a` is where a tempered
hole's horizons lie.

**4. The phase is the distance from extremal.** `phase_is_extremality`: `4π m − 4π √(pq) = 8π (M − a) = 2π (√q − √p)²`: Kuznetsov's first term
`4π√(pq)` falls short of whole turns by eight π times the hole's mass less its spin. `phase_rung_extremality`: at the rung `r`, with
`2r ≤ m`, that is between `2π r²/m` and `2π r²/m + π r⁴/m³` (`rung_phase`).

**5. The codes are on the other side.** `golay_twist_hole`: every Walsh coefficient `W` of the Golay twist gives a hole `λ = 1 − W` at `q = 8`
with no real horizon (Hasse, `(W − 1)² ≤ 32`, and 32 is not a square). With `hamming_hole` and `golay_holes`: the codes' holes are over-extremal,
a prime pair's is under-extremal, and the twins are the real holes nearest the edge.

**`pair_hole_chain`** states 1 to 5 at once.

**What it teaches.** A pair of primes, read at its level, is a black hole of the tree's kind with one horizon on each prime. The strip
between the primes is the distance between the horizons, and the swap of the two primes is the inversion that, in the field with eight
elements, turns three Hamming codes into Golay's. Kuznetsov's formula reads the pair through Kloosterman sums of that same inversion,
`x ↦ pq x̄` modulo `c` (classical, not Lean); their phase `x + pq/x` is stationary at the inversion's fixed point `√(pq)`, and a wave centred
at the middle `m` misses it by the hole's distance from extremal, `8π(M − a)`. The codes and the tempered waves live on the over-extremal side,
with no real horizon; the prime pairs on the under-extremal side, the rung measuring how far.

**Triviality check.** `pair_hole_factor`, `pair_hole_strip`, `pair_inversion`, `phase_is_extremality` are identities; `pair_extremal_iff` and
`spin_le_mass` are the mean inequality; `golay_twist_hole` is `golay_twist_hasse` with `hole_no_horizon_iff`; `phase_rung_extremality` is
`rung_phase`. The content is the reading: the objects of `HeckeHoles`, `InversionPath` and `CodeZeta` are the pair's own. Not here:
Kuznetsov's formula and its Kloosterman sums modulo `c`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.HeckeHoles (kerrDelta)

/-! ## 1. The pair is a hole whose horizons are the primes -/

/-- **The horizon function of a pair**: on the Hecke hole of `λ = p + q` at the level `pq` it is `(r − p/2)(r − q/2)`. -/
theorem pair_hole_factor {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (r : ℝ) :
    kerrDelta ((p + q) / 4) (√(p * q) / 2) r = (r - p / 2) * (r - q / 2) := by
  unfold kerrDelta
  rw [div_pow, Real.sq_sqrt (mul_nonneg hp hq)]
  ring

/-- **The horizons are the primes**: `r` is a horizon of the pair's hole exactly when `r = p/2` or `r = q/2`; equivalently `2r` is a
Frobenius root of `z² − (p + q) z + pq` (`RH.HeckeHoles.kerrDelta_hole_eq_zero_iff`). -/
theorem pair_hole_horizons {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (r : ℝ) :
    (kerrDelta ((p + q) / 4) (√(p * q) / 2) r = 0 ↔ r = p / 2 ∨ r = q / 2) ∧
      (kerrDelta ((p + q) / 4) (√(p * q) / 2) r = 0 ↔ (2 * r) ^ 2 - (p + q) * (2 * r) + p * q = 0) := by
  refine ⟨?_, RH.HeckeHoles.kerrDelta_hole_eq_zero_iff (mul_nonneg hp hq) (p + q) r⟩
  rw [pair_hole_factor hp hq, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The strip is the distance between the horizons**: for `p, q = m ∓ r` the horizons are `r` apart, and `M² − a² = r²/4`. -/
theorem pair_hole_strip {m r : ℝ} (hle : r ≤ m) (hr : 0 ≤ r) :
    (m + r) / 2 - (m - r) / 2 = r ∧
      (((m - r) + (m + r)) / 4) ^ 2 - (√((m - r) * (m + r)) / 2) ^ 2 = r ^ 2 / 4 := by
  refine ⟨by ring, ?_⟩
  rw [div_pow, div_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
  ring

/-- **Tom's three pairs as holes**: the horizons of `11, 13`, of `163, 167` and of `23, 29` are 1, 2 and 3 apart. -/
theorem three_pair_holes :
    (kerrDelta ((11 + 13) / 4) (√(11 * 13) / 2) (11 / 2) = 0 ∧ kerrDelta ((11 + 13) / 4) (√(11 * 13) / 2) (13 / 2) = 0 ∧
        (13 : ℝ) / 2 - 11 / 2 = 1) ∧
      (kerrDelta ((163 + 167) / 4) (√(163 * 167) / 2) (163 / 2) = 0 ∧ kerrDelta ((163 + 167) / 4) (√(163 * 167) / 2) (167 / 2) = 0 ∧
        (167 : ℝ) / 2 - 163 / 2 = 2) ∧
      (kerrDelta ((23 + 29) / 4) (√(23 * 29) / 2) (23 / 2) = 0 ∧ kerrDelta ((23 + 29) / 4) (√(23 * 29) / 2) (29 / 2) = 0 ∧
        (29 : ℝ) / 2 - 23 / 2 = 3) := by
  have h := fun (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) => (pair_hole_horizons hp hq (p / 2)).1.2 (Or.inl rfl)
  have h' := fun (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) => (pair_hole_horizons hp hq (q / 2)).1.2 (Or.inr rfl)
  exact ⟨⟨h 11 13 (by norm_num) (by norm_num), h' 11 13 (by norm_num) (by norm_num), by norm_num⟩,
    ⟨h 163 167 (by norm_num) (by norm_num), h' 163 167 (by norm_num) (by norm_num), by norm_num⟩,
    ⟨h 23 29 (by norm_num) (by norm_num), h' 23 29 (by norm_num) (by norm_num), by norm_num⟩⟩

/-! ## 2. Past the edge; extremal is one prime -/

/-- **A pair of distinct primes is past the edge**: its hole has a real horizon, and `λ² − 4pq = (q − p)² > 0`
(`RH.HeckeHoles.hole_no_horizon_iff` fails). -/
theorem pair_past_edge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≠ q) :
    ¬ (∀ r : ℝ, kerrDelta ((p + q) / 4) (√(p * q) / 2) r ≠ 0) ∧ (p + q) ^ 2 - 4 * (p * q) = (q - p) ^ 2 ∧
      4 * (p * q) < (p + q) ^ 2 := by
  have hsq : 0 < (q - p) ^ 2 := by
    have : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
    positivity
  refine ⟨fun h => h (p / 2) ((pair_hole_horizons hp hq _).1.2 (Or.inl rfl)), by ring, by nlinarith⟩

/-- **The spin is at most the mass**: `√(pq)/2 ≤ (p + q)/4`. -/
theorem spin_le_mass {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : √(p * q) / 2 ≤ (p + q) / 4 := by
  have : √(p * q) ≤ (p + q) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (p - q)]
  linarith

/-- **Extremal is one prime**: the pair's hole is extremal, mass equal to spin, exactly when `p = q`. -/
theorem pair_extremal_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : (p + q) / 4 = √(p * q) / 2 ↔ p = q := by
  constructor
  · intro h
    have hs : √(p * q) = (p + q) / 2 := by linarith
    have h2 : p * q = ((p + q) / 2) ^ 2 := by rw [← hs, Real.sq_sqrt (mul_nonneg hp hq)]
    nlinarith [sq_nonneg (p - q)]
  · rintro rfl
    rw [Real.sqrt_mul_self hp]; ring

/-! ## 3. Centring the wave is the hole's inversion -/

/-- **The inversion swaps the primes**: `r ↦ a²/r` with `a = √(pq)/2` takes `p/2` to `q/2`, `q/2` to `p/2`, and fixes `a`. On a hole of the
code tensor this is the shift of the bit (`RH.InversionPath.inversion_shift`). -/
theorem pair_inversion {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (√(p * q) / 2) ^ 2 / (p / 2) = q / 2 ∧ (√(p * q) / 2) ^ 2 / (q / 2) = p / 2 ∧
      (√(p * q) / 2) ^ 2 / (√(p * q) / 2) = √(p * q) / 2 := by
  have ha : 0 < √(p * q) / 2 := by have := Real.sqrt_pos.2 (mul_pos hp hq); linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, Real.sq_sqrt (mul_pos hp hq).le]; field_simp
  · rw [div_pow, Real.sq_sqrt (mul_pos hp hq).le]; field_simp
  · rw [sq, mul_div_assoc, div_self ha.ne', mul_one]

/-! ## 4. The phase is the distance from extremal -/

/-- **Kuznetsov's phase is the hole's distance from extremal**: `4π m − 4π √(pq) = 8π (M − a) = 2π (√q − √p)²`, with `m = (p + q)/2`,
`M = (p + q)/4`, `a = √(pq)/2`. -/
theorem phase_is_extremality {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    4 * π * ((p + q) / 2) - 4 * π * √(p * q) = 8 * π * ((p + q) / 4 - √(p * q) / 2) ∧
      8 * π * ((p + q) / 4 - √(p * q) / 2) = 2 * π * (√q - √p) ^ 2 := by
  refine ⟨by ring, ?_⟩
  have hp2 : √p ^ 2 = p := Real.sq_sqrt hp
  have hq2 : √q ^ 2 = q := Real.sq_sqrt hq
  rw [Real.sqrt_mul hp]
  linear_combination (-2 * π) * hp2 + (-2 * π) * hq2

/-- **At the rung `r`**: for `p, q = m ∓ r` with `0 < r`, `2r ≤ m`, the distance from extremal, `8π (M − a)`, lies between `2π r²/m` and
`2π r²/m + π r⁴/m³` (`rung_phase`). -/
theorem phase_rung_extremality {m r : ℝ} (hr : 0 < r) (hK : 2 * r ≤ m) :
    2 * π * r ^ 2 / m ≤ 8 * π * (((m - r) + (m + r)) / 4 - √((m - r) * (m + r)) / 2) ∧
      8 * π * (((m - r) + (m + r)) / 4 - √((m - r) * (m + r)) / 2) ≤ 2 * π * r ^ 2 / m + π * r ^ 4 / m ^ 3 := by
  have e : (m - r) * (m + r) = m ^ 2 - r ^ 2 := by ring
  rw [e]
  obtain ⟨h1, h2⟩ := rung_phase hr hK
  have : 8 * π * (((m - r) + (m + r)) / 4 - √(m ^ 2 - r ^ 2) / 2) = 4 * π * m - 4 * π * √(m ^ 2 - r ^ 2) := by ring
  rw [this]
  constructor <;> linarith

/-! ## 5. The codes are on the other side -/

/-- **The Golay twist's holes are over-extremal**: for `u ≠ 0`, the Walsh coefficient `W` of the twist gives the hole `λ = 1 − W` at `q = 8`,
and it has no real horizon: Hasse's bound `(W − 1)² ≤ 32` (`RH.InversionPath.golay_twist_hasse`) is strict because 32 is not a square. -/
theorem golay_twist_hole (u v : Fin 8) (hu : u ≠ 0) :
    ∀ r : ℝ, kerrDelta (((1 - RH.Turyn.walshZ RH.Turyn.inv8 u v : ℤ) : ℝ) / 4) (√8 / 2) r ≠ 0 := by
  have h := RH.InversionPath.golay_twist_hasse u v hu
  have hs : (1 - RH.Turyn.walshZ RH.Turyn.inv8 u v) ^ 2 < 32 := by
    generalize RH.Turyn.walshZ RH.Turyn.inv8 u v = w at h ⊢
    have h' : (w - 1) ^ 2 ≤ 32 := by norm_num at h; linarith
    have hb : w - 1 ≤ 5 := by nlinarith
    have hb' : -5 ≤ w - 1 := by nlinarith
    have hw : -4 ≤ w ∧ w ≤ 6 := ⟨by linarith, by linarith⟩
    obtain ⟨hw1, hw2⟩ := hw
    interval_cases w <;> norm_num
  refine (RH.HeckeHoles.hole_no_horizon_iff (by norm_num) _).2 ?_
  have : (((1 - RH.Turyn.walshZ RH.Turyn.inv8 u v) ^ 2 : ℤ) : ℝ) < ((32 : ℤ) : ℝ) := by exact_mod_cast hs
  push_cast at this ⊢
  linarith

/-! ## The pair as a hole, start to finish -/

/-- **A pair of primes is a Hecke hole with its horizons on the primes.** (1) The hole of `λ = p + q` at the level `pq` has horizons exactly at
`p/2` and `q/2`, the halves of its Frobenius roots; for `p, q = m ∓ r` they are `r` apart and `M² − a² = r²/4`. (2) For `p ≠ q` it is past the
edge, and it is extremal exactly when `p = q`. (3) The inversion `r ↦ a²/r` swaps the two primes and fixes `a`. (4) Kuznetsov's first term falls
short of whole turns by `8π(M − a) = 2π(√q − √p)²`, at the rung `r` between `2πr²/m` and `2πr²/m + πr⁴/m³`. (5) The codes are on the other
side: the Hamming hole and every Golay hole have no real horizon, and the Golay twist, whose transform is a Kloosterman sum, gives holes with
none. -/
theorem pair_hole_chain :
    -- (1) the horizons are the primes; the strip is the distance between them
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → ∀ r : ℝ,
      (kerrDelta ((p + q) / 4) (√(p * q) / 2) r = 0 ↔ r = p / 2 ∨ r = q / 2) ∧
        (kerrDelta ((p + q) / 4) (√(p * q) / 2) r = 0 ↔ (2 * r) ^ 2 - (p + q) * (2 * r) + p * q = 0)) ∧
    (∀ m r : ℝ, r ≤ m → 0 ≤ r → (m + r) / 2 - (m - r) / 2 = r ∧
      (((m - r) + (m + r)) / 4) ^ 2 - (√((m - r) * (m + r)) / 2) ^ 2 = r ^ 2 / 4) ∧
    -- (2) past the edge; extremal is one prime
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p ≠ q → ¬ (∀ r : ℝ, kerrDelta ((p + q) / 4) (√(p * q) / 2) r ≠ 0)) ∧
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → ((p + q) / 4 = √(p * q) / 2 ↔ p = q)) ∧
    -- (3) the inversion swaps the primes
    (∀ p q : ℝ, 0 < p → 0 < q → (√(p * q) / 2) ^ 2 / (p / 2) = q / 2 ∧ (√(p * q) / 2) ^ 2 / (q / 2) = p / 2) ∧
    -- (4) the phase is the distance from extremal
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 4 * π * ((p + q) / 2) - 4 * π * √(p * q) = 8 * π * ((p + q) / 4 - √(p * q) / 2) ∧
      8 * π * ((p + q) / 4 - √(p * q) / 2) = 2 * π * (√q - √p) ^ 2) ∧
    (∀ m r : ℝ, 0 < r → 2 * r ≤ m →
      2 * π * r ^ 2 / m ≤ 8 * π * (((m - r) + (m + r)) / 4 - √((m - r) * (m + r)) / 2) ∧
        8 * π * (((m - r) + (m + r)) / 4 - √((m - r) * (m + r)) / 2) ≤ 2 * π * r ^ 2 / m + π * r ^ 4 / m ^ 3) ∧
    -- (5) the codes are on the other side
    (∀ r : ℝ, kerrDelta (-2 / 4) (√2 / 2) r ≠ 0) ∧
    (∃ a₁ a₂ a₃ a₄ a₅ : ℝ, (∀ a ∈ [a₁, a₂, a₃, a₄, a₅], ∀ r : ℝ, kerrDelta (a / 4) (√2 / 2) r ≠ 0) ∧
      ∀ T : ℂ, RH.CodeZeta.pz T = 13 * ((1 - a₁ * T + 2 * T ^ 2) * (1 - a₂ * T + 2 * T ^ 2) * (1 - a₃ * T + 2 * T ^ 2) *
        (1 - a₄ * T + 2 * T ^ 2) * (1 - a₅ * T + 2 * T ^ 2))) ∧
    (∀ u v : Fin 8, u ≠ 0 → RH.Turyn.walshZ RH.Turyn.inv8 u v =
        RH.TwistLadder.kloosterman 3 (RH.InversionPath.toF8 (RH.InversionPath.traceDual u) * RH.InversionPath.toF8 (RH.InversionPath.traceDual v)) ∧
      ∀ r : ℝ, kerrDelta (((1 - RH.Turyn.walshZ RH.Turyn.inv8 u v : ℤ) : ℝ) / 4) (√8 / 2) r ≠ 0) :=
  ⟨fun _ _ hp hq r => pair_hole_horizons hp hq r, fun _ _ hle hr => pair_hole_strip hle hr,
    fun _ _ hp hq hpq => (pair_past_edge hp hq hpq).1, fun _ _ hp hq => pair_extremal_iff hp hq,
    fun _ _ hp hq => ⟨(pair_inversion hp hq).1, (pair_inversion hp hq).2.1⟩, fun _ _ hp hq => phase_is_extremality hp hq,
    fun _ _ hr hK => phase_rung_extremality hr hK, RH.CodeZeta.hamming_hole.2.1, RH.CodeZeta.golay_holes,
    fun u v hu => ⟨RH.InversionPath.walshZ_inv8_eq_kloosterman u v hu, golay_twist_hole u v hu⟩⟩

end RH.TwinLink
