import Vendor.Whole.Jan01.PairWaves.Interference
import Vendor.Whole.Jan01.SchrodingerJoin.Interference
import Vendor.Whole.Dec30.WaysJoins.RungWaves

/-!
# The pair's tone on the lattice, and Frobenius in its splitting

Tom, 2027-01-01: "chase it expand it and conectit". The wave of two circling bodies has one tone, `2Ω`. On the lattice of the Hurwitz quaternions a gravitational wave of the wave number `q` runs at `q (1 ± c q²)`, and on the rung of an odd prime `p` the number `c` is a trace of Frobenius (`RH.WaysJoins.waves_part`, `rung_waves`, `split_is_frobenius`). A wide pair has a small tone, by Kepler's law, so its tone is one of those waves.

* **`tone_on_the_lattice`**: for every wide enough Kepler pair, and every direction with `split3 n ≠ 0`, the lattice has gravitational waves with the wave number `2Ω` and the frequencies `2Ω (1 ± 4 split3 n · Ω²)`, up to `ε (2Ω)³`.
* **`axis_parts`**: along the axis of the orbit, where the wave is circular, the two differ by the share `⅔ (m₀ + m₁)/r³` of the frequency (`split_share`).
* **`tone_on_the_rung`**: the law of the rung of an odd prime `p` with `N(p) ≠ 0` has waves at the pair's tone, with `|N(p)/4| / (p (p + 1))` in place of 1. `tone_on_three`: at 3, where `N = −48`.
* **`tone_is_frobenius`**: that number is `|α + ᾱ| / (p (p + 1))`, with `α` the turn of Frobenius on its circle `|α|² = p⁵`. On constantterm/gln's theorems, named in `GLnGalois/Statement.lean`.
* **`split_is_two_ways`**: the splitting is itself a case of `two_ways`, the law of the slit: `α` and `ᾱ` add, and the third term is `2 Re α²`.

**What it teaches.** The same law of two ways is at work twice. The two bodies' waves cancel at the orbit's rate and leave the tone `2Ω`; on the rung of `p` the two turns of Frobenius add, and their sum says how far the two shapes of that tone part. They are one law and not one object.

**Triviality check.** `rung_waves` and `waves_part` at `q = 2Ω`, with `Ω² r³ = m₀ + m₁` to make `q` small. The content is theirs.

**What it is not.** The bodies are not on the lattice in this file: the theorems say which waves the lattice has at the pair's tone and not how strong each is. Straight above the orbit that is solved in `OnLattice.lean`. Units are those of the links. `ω` is a frequency after the sign of time is turned (`WaveCosines.lean`). Not a statement on the world.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.WaysJoins RH.GLnGalois
attribute [-instance] Classical.decEq Classical.propDecidable

variable {m : Fin 2 → ℝ}

/-- **A wide pair has a low tone.** -/
theorem tone_small (hm : ∀ i, 0 < m i) {P : ℝ → Prop} (hP : ∀ᶠ q in 𝓝[>] (0 : ℝ), P q) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r Ω : ℝ, r₀ ≤ r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → P (2 * Ω) := by
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  obtain ⟨d, d0, hd⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 hP
  have d0 : 0 < d := d0
  refine ⟨max 1 (4 * (m 0 + m 1) / d ^ 2 + 1), lt_of_lt_of_le one_pos (le_max_left _ _), fun r Ω hr hΩ hk => hd ⟨by positivity, ?_⟩⟩
  have r1 : 1 ≤ r := (le_max_left _ _).trans hr
  have r2 : 4 * (m 0 + m 1) / d ^ 2 < r := by linarith [(le_max_right (1 : ℝ) (4 * (m 0 + m 1) / d ^ 2 + 1)).trans hr]
  rw [div_lt_iff₀ (by positivity)] at r2
  have r3 : r ≤ r ^ 3 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by nlinarith : 0 ≤ r ^ 2 - 1)]
  refine lt_of_pow_lt_pow_left₀ 2 d0.le ?_
  have a : (2 * Ω) ^ 2 * r ≤ 4 * (m 0 + m 1) := by rw [← hk]; nlinarith [mul_le_mul_of_nonneg_left r3 (sq_nonneg Ω)]
  have b : (2 * Ω) ^ 2 * r < d ^ 2 * r := by linarith
  exact lt_of_mul_lt_mul_right b (by linarith)

/-- **The pair's tone is a gravitational wave of the lattice, in two shapes at two speeds.** -/
theorem tone_on_the_lattice (hm : ∀ i, 0 < m i) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hc : 0 < split3 n) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r Ω : ℝ, r₀ ≤ r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ ω, |ω - 2 * Ω * (1 + σ * split3 n * (2 * Ω) ^ 2)| ≤ ε * (2 * Ω) ^ 3 ∧ FreeWave ω (ray (2 * Ω) n) :=
  tone_small hm (waves_part hn hc hε)

/-- The third axis, which is the axis of the orbit. -/
def orbitAxis : Fin 3 → ℝ := ![0, 0, 1]

theorem axis_unit : orbitAxis 0 ^ 2 + orbitAxis 1 ^ 2 + orbitAxis 2 ^ 2 = 1 := by simp [orbitAxis]

theorem axis_split : split3 orbitAxis = 1 / 12 := by
  have e : (1 + orbitAxis 0 ^ 4 + orbitAxis 1 ^ 4 + orbitAxis 2 ^ 4) ^ 2 - 48 * (orbitAxis 0 * orbitAxis 1 * orbitAxis 2) ^ 2 = 2 ^ 2 := by simp [orbitAxis]; norm_num
  rw [split3, e, Real.sqrt_sq two_pos.le]; norm_num

/-- **Along the axis of the orbit** the two frequencies are `2Ω (1 ± Ω²/3)`. -/
theorem axis_parts (hm : ∀ i, 0 < m i) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r Ω : ℝ, r₀ ≤ r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ ω, |ω - 2 * Ω * (1 + σ * (Ω ^ 2 / 3))| ≤ ε * (2 * Ω) ^ 3 ∧ FreeWave ω (ray (2 * Ω) orbitAxis) := by
  obtain ⟨r₀, h0, h⟩ := tone_on_the_lattice hm axis_unit (by rw [axis_split]; norm_num) hε
  refine ⟨r₀, h0, fun r Ω hr hΩ hk σ hσ => ?_⟩
  obtain ⟨ω, b, w⟩ := h r Ω hr hΩ hk σ hσ
  refine ⟨ω, ?_, w⟩
  rw [axis_split] at b
  rwa [show σ * (Ω ^ 2 / 3) = σ * (1 / 12) * (2 * Ω) ^ 2 by ring]

/-- By Kepler's law the share by which the two differ is `⅔ (m₀ + m₁)/r³`. -/
theorem split_share {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) : (1 + Ω ^ 2 / 3) - (1 - Ω ^ 2 / 3) = 2 / 3 * ((m 0 + m 1) / r ^ 3) := by
  rw [← hk]; field_simp; ring

/-- **The pair's tone on the rung of a prime**: the law of the rung of `p` has waves there in two shapes, parted by `|N(p)/4| / (p (p + 1))` times what the lattice itself has. -/
theorem tone_on_the_rung (hm : ∀ i, 0 < m i) {p : ℕ} (hp : p.Prime) (ho : Odd p) (hN : rungNum p ≠ 0) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hc : 0 < split3 n) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r Ω : ℝ, r₀ ≤ r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∃ ω, |ω - 2 * Ω * (1 + σ * (|(rungNum p : ℝ) / 4| / (p * (p + 1)) * split3 n) * (2 * Ω) ^ 2)| ≤ ε * (2 * Ω) ^ 3 ∧ (rungLaw p ho).Wave (inTime ω (ray (2 * Ω) n)) := by
  have h := rung_waves ho hN hn hc hε
  rw [rungSplit_prime hp] at h
  exact tone_small hm h

/-- At 3, with nothing assumed: `N(3) = −48`, and the splitting is that of the lattice itself. -/
theorem tone_on_three (hm : ∀ i, 0 < m i) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hc : 0 < split3 n) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r Ω : ℝ, r₀ ≤ r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∃ ω, |ω - 2 * Ω * (1 + σ * split3 n * (2 * Ω) ^ 2)| ≤ ε * (2 * Ω) ^ 3 ∧ (rungLaw 3 (by decide)).Wave (inTime ω (ray (2 * Ω) n)) := by
  have h := tone_on_the_rung hm Nat.prime_three (by decide) (by rw [rung_first.2.2.1]; norm_num) hn hc hε
  rw [rung_first.2.2.1] at h
  have e : |((-48 : ℤ) : ℝ) / 4| / ((3 : ℕ) * ((3 : ℕ) + 1)) * split3 n = split3 n := by norm_num [abs_of_neg]
  rwa [e] at h

/-- **The splitting of the pair's tone on the rung of `p` is the shadow of Frobenius**: `|α + ᾱ| / (p (p + 1))`, with `α` on the circle `|α|² = p⁵`. On constantterm/gln's theorems. -/
theorem tone_is_frobenius (hm : ∀ i, 0 < m i) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) (ho : Odd p) (hN : rungNum p ≠ 0) :
    ∃ α : ℂ, α.im ≠ 0 ∧ Complex.normSq α = (p : ℝ) ^ 5 ∧ α ^ 2 - (rungNum p / 4 : ℂ) * α + (p : ℂ) ^ 5 = 0 ∧
      ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → 0 < split3 n → ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r Ω : ℝ, r₀ ≤ r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∃ ω, |ω - 2 * Ω * (1 + σ * (‖α + (starRingEnd ℂ) α‖ / (p * (p + 1)) * split3 n) * (2 * Ω) ^ 2)| ≤ ε * (2 * Ω) ^ 3 ∧ (rungLaw p ho).Wave (inTime ω (ray (2 * Ω) n)) := by
  obtain ⟨α, i, c, t, e⟩ := rung_circle hR hT hp ho
  refine ⟨α, i, c, e, fun n hn hc ε hε => ?_⟩
  have a : ‖α + (starRingEnd ℂ) α‖ = |(rungNum p : ℝ) / 4| := by rw [t, norm_div, Complex.norm_intCast, abs_div]; norm_num
  rw [a]; exact tone_on_the_rung hm hp ho hN hn hc hε

/-- **The splitting is a case of the law of the slit**: the two turns of Frobenius add as two ways do, and the third term is `2 Re α²`. -/
theorem split_is_two_ways {p : ℕ} {α : ℂ} (h : Complex.normSq α = (p : ℝ) ^ 5) : ‖α + (starRingEnd ℂ) α‖ ^ 2 = (p : ℝ) ^ 5 + (p : ℝ) ^ 5 + 2 * (α ^ 2).re := by
  rw [RH.SchrodingerJoin.two_ways, Complex.norm_conj, ← Complex.normSq_eq_norm_sq, h, Complex.star_def, Complex.conj_conj, sq]

end RH.PairWaves

end

#print axioms RH.PairWaves.tone_on_the_lattice
#print axioms RH.PairWaves.axis_parts
#print axioms RH.PairWaves.tone_on_the_rung
#print axioms RH.PairWaves.tone_on_three
#print axioms RH.PairWaves.tone_is_frobenius
#print axioms RH.PairWaves.split_is_two_ways
