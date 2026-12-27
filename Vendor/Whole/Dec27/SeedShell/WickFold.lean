import Vendor.Dec12.Chirality
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Dec25.PositiveGeometry.LensFrobenius

/-!
# The fold is the Wick turn done twice, and Frobenius at 11 folds the Wick line while it keeps the golden sides apart

Tom, 2026-12-27: "Spin = N-1/2", "that 1/2 is everywehre in reiman and the connecting theory", "that should be the wick rotation but folding and split the frobiues part
to communicate".

**What the tree had**, used by name: the rung's fold `rungRefl D w = D/2 − w` and the hole on every rung with horizons `½` and `spinAxis D` that it exchanges
(`foldKerr_horizons`, `foldKerr_reflect`); Frobenius at `p` on a golden root (`RH.GluedGenus.frob_golden_vendored`) and on any quadratic root
(`RH.LensFrobenius.frob_root`, `isSquare_neg_four_iff`).

* `wick D`: a quarter turn about the fixed point `D/4` of the rung's fold. **`wick_twice`**: two of them are the fold. `wick_horizons`: one of them takes the two
  horizons to the two points `D/4 ± i (D − 2)/4`, which the fold still exchanges.
* **`spin_casimir`**: a spin `S = N − ½` has `S(S + 1) = −s(1 − s)` at `s = ½ + N`, the point `N` to the right of the fold's fixed point `½`.
  **`wick_casimir`**: the quarter turn takes it to `½ + iN`, where `s(1 − s) = ¼ + N²`. **`rh_iff_wick`**: the Riemann hypothesis says that every nontrivial zero is the
  Wick turn of a real point.
* **`frobenius_folds_wick`**: in characteristic `p ≡ 3 (mod 4)`, Frobenius sends `½ + iN` to `1 − (½ + iN)`: on the Wick line Frobenius is the fold, as complex
  conjugation is over the reals. **`frobenius_golden`**: on a golden root it is the fold `x ↦ 1 − x` at the primes that stay whole and nothing at the primes that split.
* **`eleven`**: at 11 it does the one and not the other. The two golden sides, `x = 4` and `x = 8`, stay apart, which is why the count at 11 is a product `12 · 12`, one
  twelve to a side (`RH.SeedShell.norm_eleven`); the golden fold exchanges them; and the Wick line is folded. `eleven_first`: 11 is the first prime that does this.

**Triviality check.** `wick_twice` is `i² = −1`. `frobenius_folds_wick` is Euler's criterion for `−1`. The joins are the content: one fold, `s ↦ 1 − s`, is the square
of the Wick turn, the exchange of the horizons, and Frobenius on the Wick line. `rh_iff_wick` is the hypothesis in other words, not a proof of it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SeedShell

open Complex RH.FoldOrbits RH.KerrComplexTime

/- The grh-compact port makes the classical instances global; keep the computable ones for the kernel. -/
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### The quarter turn -/

/-- **The Wick turn of the rung `D`**: a quarter turn about `D/4`, the fixed point of the fold `w ↦ D/2 − w`. -/
def wick (D : ℝ) (w : ℂ) : ℂ := (D : ℂ) / 4 + I * (w - (D : ℂ) / 4)

/-- **The fold is the Wick turn done twice.** -/
theorem wick_twice (D : ℝ) (w : ℂ) : wick D (wick D w) = rungRefl D w := by
  unfold wick rungRefl; linear_combination (w - (D : ℂ) / 4) * I_mul_I

/-- The two commute. -/
theorem wick_fold (D : ℝ) (w : ℂ) : wick D (rungRefl D w) = rungRefl D (wick D w) := by
  rw [← wick_twice, ← wick_twice]

/-- On the first rung the fold is Riemann's. -/
theorem fold_two (w : ℂ) : rungRefl 2 w = 1 - w := by unfold rungRefl; push_cast; ring

/-- **The horizons after a quarter turn**: `½` and `spinAxis D` go to `D/4 ∓ i (D − 2)/4`, and the fold exchanges them there too. -/
theorem wick_horizons (D : ℝ) :
    wick D (1 / 2) = (D : ℂ) / 4 - I * ((D : ℂ) - 2) / 4 ∧ wick D (spinAxis D) = (D : ℂ) / 4 + I * ((D : ℂ) - 2) / 4 ∧
      rungRefl D (wick D (1 / 2)) = wick D (spinAxis D) := by
  refine ⟨by unfold wick; ring, by unfold wick spinAxis; push_cast; ring, ?_⟩
  rw [← wick_fold, (foldKerr_reflect D).1]

/-! ### The spin and the zero -/

/-- **A spin `N − ½`**: `S(S + 1) = N² − ¼ = −s(1 − s)` at `s = ½ + N`. -/
theorem spin_casimir (N : ℂ) : (N - 1 / 2) * ((N - 1 / 2) + 1) = N ^ 2 - 1 / 4 ∧ (N - 1 / 2) * ((N - 1 / 2) + 1) = -((1 / 2 + N) * (1 - (1 / 2 + N))) := by
  constructor <;> ring

/-- **The same after the Wick turn**: `½ + N` goes to `½ + iN`, where `s(1 − s) = ¼ + N²`. -/
theorem wick_casimir (N : ℂ) : wick 2 (1 / 2 + N) = 1 / 2 + I * N ∧ wick 2 (1 / 2 + N) * (1 - wick 2 (1 / 2 + N)) = 1 / 4 + N ^ 2 := by
  have h : wick 2 (1 / 2 + N) = 1 / 2 + I * N := by unfold wick; push_cast; ring
  refine ⟨h, ?_⟩
  rw [h]; linear_combination (-N ^ 2) * I_mul_I

/-- The Wick turns of the real points are the points with real part `½`. -/
theorem wick_real_iff (s : ℂ) : (∃ γ : ℝ, s = wick 2 (1 / 2 + (γ : ℂ))) ↔ s.re = 1 / 2 := by
  constructor
  · rintro ⟨γ, rfl⟩; rw [(wick_casimir _).1]; simp
  · intro h
    refine ⟨s.im, ?_⟩
    rw [(wick_casimir _).1]
    apply Complex.ext <;> simp [h]

/-- **The Riemann hypothesis, said with the Wick turn**: every nontrivial zero is the quarter turn of a real point. -/
theorem rh_iff_wick : RiemannHypothesis ↔
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → ∃ γ : ℝ, s = wick 2 (1 / 2 + (γ : ℂ)) := by
  unfold RiemannHypothesis
  simp only [wick_real_iff]

/-! ### Frobenius -/

section Frobenius

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **On the Wick line Frobenius is the fold.** In characteristic `p ≡ 3 (mod 4)`, with `i² = −1` and `N` a whole number, `½ + iN` goes to `1 − (½ + iN)`. -/
theorem frobenius_folds_wick (hp4 : p % 4 = 3) {i : K} (hi : i ^ 2 = -1) (N : ℤ) : (2⁻¹ + i * (N : K)) ^ p = 1 - (2⁻¹ + i * (N : K)) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  have h2 : (2 : K) ≠ 0 := (RH.LensFrobenius.isUnit_two_of_char (R := K) hp2).ne_zero
  have hD : (((0 : ℤ) ^ 2 - 4 * 1 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p) = 0 := by push_cast at h ⊢; linear_combination -h
    rcases mul_eq_zero.1 this with h' | h' <;> exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 h'))
  have hns : ¬IsSquare (((0 : ℤ) ^ 2 - 4 * 1 : ℤ) : ZMod p) := fun h => (RH.LensFrobenius.isSquare_neg_four_iff hp2).1 (by simpa using h) hp4
  have hI : i ^ p = -i := by
    have := (RH.LensFrobenius.frob_root (R := K) hp2 0 1 (x := i) (by push_cast; linear_combination hi) hD).2 hns
    simpa using this
  have hN : (N : K) ^ p = N := RH.LensFrobenius.intCast_pow_char N
  have hhalf : (2⁻¹ : K) ^ p = 2⁻¹ := by
    rw [inv_pow]; congr 1
    have := RH.LensFrobenius.intCast_pow_char (R := K) (p := p) 2
    exact_mod_cast this
  rw [add_pow_char, mul_pow, hI, hN, hhalf]
  field_simp
  ring

/-- **On a golden root Frobenius is the fold or nothing**: `x ↦ 1 − x` at the primes `±2 (mod 5)`, which stay whole, and the identity at the primes `±1`, which split. -/
theorem frobenius_golden (hp2 : p ≠ 2) (hp5 : p ≠ 5) {x : K} (hx : x ^ 2 = x + 1) :
    ((p % 5 = 1 ∨ p % 5 = 4) → x ^ p = x) ∧ ((p % 5 = 2 ∨ p % 5 = 3) → x ^ p = 1 - x) :=
  RH.GluedGenus.frob_golden_vendored p hp2 hp5 hx

/-- **At 11**: the golden sides stay apart and the Wick line is folded. -/
theorem eleven [CharP K 11] {x i : K} (hx : x ^ 2 = x + 1) (hi : i ^ 2 = -1) (N : ℤ) :
    x ^ 11 = x ∧ (2⁻¹ + i * (N : K)) ^ 11 = 1 - (2⁻¹ + i * (N : K)) := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact ⟨(frobenius_golden (p := 11) (by norm_num) (by norm_num) hx).1 (by norm_num), frobenius_folds_wick (p := 11) (by norm_num) hi N⟩

end Frobenius

/-- The two golden sides at 11 are 4 and 8, and the golden fold exchanges them. -/
theorem eleven_sides : (∀ x : ZMod 11, x ^ 2 = x + 1 ↔ x = 4 ∨ x = 8) ∧ (1 - 4 : ZMod 11) = 8 ∧ (1 - 8 : ZMod 11) = 4 := by decide

/-- **11 is the first prime** whose Frobenius keeps the golden sides apart and folds the Wick line. -/
theorem eleven_first : ∀ p < 11, p.Prime → ¬((p % 5 = 1 ∨ p % 5 = 4) ∧ p % 4 = 3) := by decide

end RH.SeedShell

end
