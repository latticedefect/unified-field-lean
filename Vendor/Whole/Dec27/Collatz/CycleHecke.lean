import Vendor.Whole.Dec27.Collatz.CycleStaircase
import Vendor.Whole.Dec24.GravityLaw.CoverSum

/-!
# The hole of a Collatz cycle is a Hecke hole of the flat wave

Tom, 2026-12-27: "tie the hole to the Hecke holes of CoverSum".

**The covers.** On the table the sum over the covers with `a = pᵐ`, `d = pⁱ` is
`coverBlock p m i F z = Σ_{b < pⁱ} F((pᵐ z + b)/pⁱ)` (`RH.GravityLaw.HoleLattice.coverBlock`). The composite of `k` Collatz
steps, `z ↦ (3^m z + S)/2^k` (`composite`, from `RH.Collatz.orbit_affine`), is one cover of degree `2^k 3^m`: the cover
`3^m z` of `coverBlock 3 m 0`, and over it the term `b = S mod 2^k` of `coverBlock 2 0 k`, for every `F` of period one
(`composite_cover`). On a cycle it fixes `n` and is the dilation by `3^m/2^K` about it (`composite_cycle`): above the cycle it
moves the point `n + iy` down the geodesic by `Λ = K log 2 − m log 3` (`composite_vertical`).

**The holes.** The flat wave `F = 1` has `λ_p = p + 1`, the number of covers of degree `p` (`flat_lambda`, from
`cover_count`). Its Hecke hole at `p`, `M = λ_p/4`, `a = √p/2` (`RH.HeckeHoles.kerrDelta_hole`; `wave_coverSum_kerr`), has the
horizons `p/2` and `1/2` (`flat_hole_horizons`), and the boost between them is `p` (`flatBoost_eq`). These are the horizons
whose powers count the covers of degree `pᵏ` in `cover_count`.

**The hole of a cycle.** The class of the `+1`s of a cycle, `S = 2^K/3^m` (`RH.Collatz.heatFig_class`), is the boost of the
same hole at `S`: `M = (S + 1)/4`, `a = √S/2` has the horizons `S/2` and `1/2`, it is a Kerr hole below full spin
(`0 < a < M`, since `S ≠ 1`), and the log of its boost is `Λ`, which is `K` times the log boost of the flat wave's hole at 2
minus `m` times that at 3 (`cycle_hecke_hole`). One hole per cycle, in the family of `CoverSum`.

**Not here.** The holes of the odd Hecke waves: under Ramanujan–Petersson (`(Re λ_p)² ≤ 4p`, the tree's hypothesis
`RH.GravityLaw.WaveRamanujan.RamanujanPetersson`) their horizons are not real when the bound is strict
(`RH.HeckeHoles.hole_no_horizon_iff`), and their boosts are turns, not stretches; that is `RH.Collatz.wave_cycle_turn`. The Penrose turn factor of this
hole, `e^{2πκ/Ω}`, is not `S`; the hole of `RH.Collatz.cycle_hole` is the one with turn factor `S`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real RH.HeckeHoles RH.GravityLaw.HoleLattice

/-! ## 1. The composite of the steps, on the table -/

/-- The composite of `k` steps as a map of the plane: `z ↦ (3^{m_k} z + S_k)/2^k`. -/
def composite (n k : ℕ) (z : ℂ) : ℂ := ((3 : ℂ) ^ (oddSteps n k).card * z + (gapSum n k : ℂ)) / 2 ^ k

/-- At the start it is the orbit: `composite n k n = T^k n`. -/
theorem composite_start (n k : ℕ) : composite n k n = orbit n k := by
  have h := orbit_affine n k
  have h' : (2 : ℂ) ^ k * orbit n k = 3 ^ (oddSteps n k).card * n + gapSum n k := by exact_mod_cast h
  unfold composite
  rw [eq_comm, eq_div_iff (pow_ne_zero _ two_ne_zero), mul_comm]
  exact h'

/-- **On a cycle the composite is the dilation by `3^m/2^K` about `n`.** -/
theorem composite_cycle {n K : ℕ} (hK : orbit n K = n) (z : ℂ) :
    composite n K z = n + ((3 : ℂ) ^ (oddSteps n K).card / 2 ^ K) * (z - n) := by
  have h := orbit_affine n K
  rw [hK] at h
  have h' : (gapSum n K : ℂ) = 2 ^ K * n - 3 ^ (oddSteps n K).card * n := by
    have : ((2 ^ K * n : ℕ) : ℂ) = ((3 ^ (oddSteps n K).card * n + gapSum n K : ℕ) : ℂ) := by rw [h]
    push_cast at this
    linear_combination -this
  unfold composite
  rw [h']
  field_simp
  ring

/-- **Above the cycle it moves down the geodesic by `Λ`**: `n + iy ↦ n + i y 3^m/2^K`, and `log (y / (y 3^m/2^K)) = Λ`. -/
theorem composite_vertical {n K : ℕ} (hK : orbit n K = n) {y : ℝ} (hy : 0 < y) :
    composite n K (n + y * Complex.I) = n + ((y * 3 ^ (oddSteps n K).card / 2 ^ K : ℝ) : ℂ) * Complex.I ∧
      log (y / (y * 3 ^ (oddSteps n K).card / 2 ^ K)) = logForm K (oddSteps n K).card := by
  refine ⟨?_, ?_⟩
  · rw [composite_cycle hK]
    push_cast
    ring
  · have e : y / (y * 3 ^ (oddSteps n K).card / 2 ^ K) = (2 : ℝ) ^ K / 3 ^ (oddSteps n K).card := by
      field_simp
    rw [e, ← exp_logForm, log_exp]

/-! ## 2. The composite is a cover of degree `2^k 3^m` -/

theorem per_nat {F : ℂ → ℂ} (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {w : ℂ} (hw : 0 < w.im) :
    ∀ q : ℕ, F (w + q) = F w
  | 0 => by simp
  | q + 1 => by
    have him : 0 < (w + q).im := by simpa using hw
    rw [Nat.cast_succ, ← add_assoc, hper _ him, per_nat hper hw q]

/-- The cover `3^m z` is the one cover with `a = 3^m`, `d = 1`. -/
theorem coverBlock_three_top (m : ℕ) (F : ℂ → ℂ) (z : ℂ) : coverBlock 3 m 0 F z = F ((3 : ℂ) ^ m * z) := by
  simp [coverBlock]

/-- The covers with `a = 1`, `d = 2^k` over a point `w`. -/
theorem coverBlock_two_bottom (k : ℕ) (F : ℂ → ℂ) (w : ℂ) :
    coverBlock 2 0 k F w = ∑ b ∈ range (2 ^ k), F ((((2 : ℕ) : ℂ) ^ 0 * w + b) / ((2 : ℕ) : ℂ) ^ k) := rfl

/-- **The composite of `k` steps is a cover of degree `2^k 3^m`.** For `F` of period one on the upper half-plane, `F` at the
composite is the term `b = S mod 2^k` of the covers with `a = 1`, `d = 2^k` (`coverBlock 2 0 k`) over the cover `3^m z`
(`coverBlock 3 m 0`). -/
theorem composite_cover {F : ℂ → ℂ} (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) (n k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ∃ b ∈ range (2 ^ k), F (composite n k z) =
      F ((((2 : ℕ) : ℂ) ^ 0 * ((3 : ℂ) ^ (oddSteps n k).card * z) + b) / ((2 : ℕ) : ℂ) ^ k) := by
  refine ⟨gapSum n k % 2 ^ k, mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
  set w := (3 : ℂ) ^ (oddSteps n k).card * z
  set b := gapSum n k % 2 ^ k
  set q := gapSum n k / 2 ^ k
  have hS : (gapSum n k : ℂ) = 2 ^ k * q + b := by
    have := Nat.div_add_mod (gapSum n k) (2 ^ k)
    exact_mod_cast this.symm
  have hw : 0 < w.im := by
    have : w.im = 3 ^ (oddSteps n k).card * z.im := by
      simp only [w, Complex.mul_im]
      norm_cast
      simp
    rw [this]
    positivity
  have him : 0 < ((w + b) / (2 : ℂ) ^ k).im := by
    have e : ((w + b) / (2 : ℂ) ^ k).im = (w.im) / 2 ^ k := by
      rw [show (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
      simp
    rw [e]
    positivity
  have e : composite n k z = (w + b) / (2 : ℂ) ^ k + q := by
    unfold composite
    rw [hS]
    field_simp
    ring
  rw [e, per_nat hper him q]
  push_cast
  ring_nf

/-! ## 3. The flat wave's Hecke holes -/

/-- **The flat wave has `λ_p = p + 1`**, the number of covers of degree `p`. -/
theorem flat_lambda (p : ℕ) (z : ℂ) : coverOp p (fun _ => 1) z = p + 1 := by
  rw [← coverSum_one, cover_count]
  simp [Finset.sum_range_succ, add_comm]

/-- **The flat wave's Hecke hole at `p`**, `M = (p + 1)/4`, `a = √p/2`, has the horizons `p/2` and `1/2`. -/
theorem flat_hole_horizons {p : ℝ} (hp : 0 ≤ p) :
    kerrDelta ((p + 1) / 4) (√p / 2) (p / 2) = 0 ∧ kerrDelta ((p + 1) / 4) (√p / 2) (1 / 2) = 0 := by
  constructor <;> rw [kerrDelta_hole_eq_zero_iff hp] <;> ring

/-- The boost between the two horizons of the flat wave's hole at `p`. -/
def flatBoost (p : ℝ) : ℝ := (p / 2) / (1 / 2)

theorem flatBoost_eq (p : ℝ) : flatBoost p = p := by
  unfold flatBoost
  ring

/-! ## 4. The hole of a cycle -/

/-- The class of the `+1`s of a cycle of `k + 1` steps: `2^{k+1}/3^m`. -/
def cycleClass (n k : ℕ) : ℝ := (2 : ℝ) ^ (k + 1) / 3 ^ (oddSteps n (k + 1)).card

/-- **The hole of a cycle is the flat wave's Hecke hole at its class.** For a closed orbit of a positive `n` with `K = k + 1`
steps, `m` of them odd, and `S = 2^K/3^m`: `S` is the class of the `+1`s; the hole `M = (S + 1)/4`, `a = √S/2` has the
horizons `S/2` and `1/2` and is below full spin; the log of its boost is `Λ = K log 2 − m log 3`, which is `K` times the log
boost of the flat wave's hole at 2 minus `m` times that at 3. -/
theorem cycle_hecke_hole {n k : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n) :
    cycleClass n k = ((∏ i, heatFig hn k i : ℝˣ) : ℝ) ∧
      kerrDelta ((cycleClass n k + 1) / 4) (√(cycleClass n k) / 2) (cycleClass n k / 2) = 0 ∧
      kerrDelta ((cycleClass n k + 1) / 4) (√(cycleClass n k) / 2) (1 / 2) = 0 ∧
      0 < √(cycleClass n k) / 2 ∧ √(cycleClass n k) / 2 < (cycleClass n k + 1) / 4 ∧
      log (flatBoost (cycleClass n k)) = logForm (k + 1) (oddSteps n (k + 1)).card ∧
      log (flatBoost (cycleClass n k)) =
        (k + 1 : ℕ) * log (flatBoost 2) - (oddSteps n (k + 1)).card * log (flatBoost 3) := by
  have hlt := (three_pow_lt_two_pow hn (Nat.succ_pos k) hK).2
  have hS1 : 1 < cycleClass n k := by
    unfold cycleClass
    rw [one_lt_div (by positivity)]
    exact_mod_cast hlt
  have hS0 : 0 ≤ cycleClass n k := by linarith
  have hlog : log (cycleClass n k) = logForm (k + 1) (oddSteps n (k + 1)).card := by
    unfold cycleClass
    rw [← exp_logForm, log_exp]
  obtain ⟨h1, h2⟩ := flat_hole_horizons hS0
  have hsq := sq_sqrt hS0
  have hs1 : 1 < √(cycleClass n k) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_lt_sqrt (by norm_num) hS1
  refine ⟨(heatFig_class hn hK).1.symm, h1, h2, by positivity, by nlinarith, ?_, ?_⟩
  · rw [flatBoost_eq, hlog]
  · rw [flatBoost_eq, flatBoost_eq, flatBoost_eq, hlog, logForm]

end RH.Collatz
