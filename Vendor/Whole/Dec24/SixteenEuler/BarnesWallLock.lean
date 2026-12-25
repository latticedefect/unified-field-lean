import Vendor.Whole.Dec24.SixteenEuler.SixWeights
import Vendor.Whole.Dec24.TieOutFill.FromTieOut

/-!
# The Barnes–Wall lock `3617` with no hypothesis

`RH.LeechLock` (weight 16, `f₁₆ = E₄Δ`, `BW₃₂`) takes one named input, `F16EulerNonvanishing`: `L(w, E₄Δ) ≠ 0` for `Re w > 15`.
It is proved here from `dim S₁₆ = 1` (`RH.SixteenEuler.isHecke_six`, `IsHecke.Lf_ne_zero`), and every statement of the tree that
takes it is stated without it.

What is used, by name:
* `RH.LeechLock.eulerNonvanishing_sixteen`, `lemmaA_bw`, `riemannHypothesis_iff_bwLock`, `zeta_eq_zero_iff_lock`,
  `lockConst_sixteen`.
* `RH.TieOut.LeechLock.riemannHypothesis_iff_bwLock` (`Vendor/Dec13/TieOut.lean`) and
  `RH.TieOutFill.LeechLock.riemannHypothesis_iff_bwLock`, `riemannHypothesis_iff_bwLockSum`,
  `riemannHypothesis_iff_leechLock` (`TieOutFill/FromTieOut.lean`, the root `RH.riemann_hypothesis` supplied; the first and the
  third still take the nonvanishing).
* `RH.HeckeTau.deltaEulerNonvanishing` (weight 12), `RH.Rank24Ladder.f16_coeff_two`.

What is proved:
* **`f16EulerNonvanishing`**: `RH.LeechLock.F16EulerNonvanishing`. `LF16_ne_zero`: the same for `Re w > 9`. `hasProd_LF16`:
  `L(E₄Δ, w) = ∏_p (1 − a₁₆(p) p^{−w} + p¹⁵ p^{−2w})⁻¹` there. `f16_coeff_four`: `a₁₆(4) = 216² − 2¹⁵ = 13888`.
* `eulerNonvanishing_sixteen`, `lemmaA_bw`, `zeta_eq_zero_iff_bwLock`, **`riemannHypothesis_iff_bwLock`**, `tieOut_bwLock`.
* **`bwLockOnLine`**: `BWLockOnLine`, the level set `Z_BW/L(E₄Δ) = −16320/3617` of the strip on `Re s = ½`; `bwLockSumOnLine`,
  `bwLock_ratio_iff_sum`; `leechLockOnLine`, the same at weight 12.
-/

set_option autoImplicit false

namespace RH.SixteenEuler

open UpperHalfPlane hiding I
open Complex ModularForm
open scoped MatrixGroups

open RH.LeechLock (Lf Zθ lockConst EulerNonvanishing LockOnLine f16 LF16 ZBW F16EulerNonvanishing BWLockOnLine
  BWLockSumOnLine LeechLockOnLine)

/-! ## 1. `L(E₄Δ, w) ≠ 0` -/

/-- **`L(E₄Δ, w) = ∏_p (1 − a₁₆(p) p^{−w} + p¹⁵ p^{−2w})⁻¹` for `Re w > 9`.** -/
theorem hasProd_LF16 {w : ℂ} (hw : 9 < w.re) :
    HasProd (fun p : Nat.Primes ↦
        (1 - (qExpansion 1 f16).coeff p * ((p : ℂ) ^ w)⁻¹ + ((p : ℕ) : ℂ) ^ 15 * (((p : ℂ) ^ w)⁻¹) ^ 2)⁻¹) (LF16 w) :=
  isHecke_six.2.1.hasProd_Lf (by norm_num) (by norm_num; linarith)

/-- **`L(E₄Δ, w) ≠ 0` for `Re w > 9`.** -/
theorem LF16_ne_zero {w : ℂ} (hw : 9 < w.re) : LF16 w ≠ 0 :=
  isHecke_six.2.1.Lf_ne_zero (by norm_num) (by norm_num; linarith)

/-- **`RH.LeechLock.F16EulerNonvanishing`**: `L(w, E₄Δ) ≠ 0` for `Re w > 15`, the named input of the Barnes–Wall lock. -/
theorem f16EulerNonvanishing : F16EulerNonvanishing := fun _ hw ↦ LF16_ne_zero (by linarith)

/-- Mordell's multiplicativity for `E₄Δ`. -/
theorem f16_coeff_mul {m n : ℕ} (h : m.Coprime n) :
    (qExpansion 1 f16).coeff (m * n) = (qExpansion 1 f16).coeff m * (qExpansion 1 f16).coeff n :=
  isHecke_six.2.1.coef_mul_of_coprime h

/-- `a₁₆(p²) = a₁₆(p)² − p¹⁵`. -/
theorem f16_coeff_sq {p : ℕ} (hp : p.Prime) :
    (qExpansion 1 f16).coeff (p ^ 2) = (qExpansion 1 f16).coeff p ^ 2 - (p : ℂ) ^ 15 :=
  isHecke_six.2.1.coef_prime_sq hp

/-- `a₁₆(4) = 216² − 2¹⁵ = 13888`. -/
theorem f16_coeff_four : (qExpansion 1 f16).coeff 4 = 13888 := by
  have h := f16_coeff_sq Nat.prime_two
  rw [RH.Rank24Ladder.f16_coeff_two] at h
  norm_num at h
  exact h

/-! ## 2. The lock of `RH.LeechLock` with the input supplied -/

/-- `RH.LeechLock.eulerNonvanishing_sixteen` with no hypothesis. -/
theorem eulerNonvanishing_sixteen : EulerNonvanishing (k := 16) (by norm_num) f16 :=
  RH.LeechLock.eulerNonvanishing_sixteen f16EulerNonvanishing

/-- **`RH.LeechLock.lemmaA_bw` with no hypothesis**: `L(s, E₄Δ) ≠ 0` on `0 < Re s < 1`. -/
theorem lemmaA_bw {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : LF16 s ≠ 0 :=
  RH.LeechLock.lemmaA_bw f16EulerNonvanishing h0 h1

/-- **In the strip, `ζ(s) = 0 ⟺ Z_BW(s)/L(s, E₄Δ) = −16320/3617`**, with no hypothesis. -/
theorem zeta_eq_zero_iff_bwLock {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = 0 ↔ ZBW s / LF16 s = -(16320 / 3617) := by
  have h := RH.LeechLock.zeta_eq_zero_iff_lock (k := 16) (by norm_num) (by decide) (by norm_num) f16
    (by rw [RH.LeechLock.lockConst_sixteen]; norm_num) eulerNonvanishing_sixteen h0 h1
  rwa [RH.LeechLock.lockConst_sixteen] at h

/-- The ratio form and the sum form of the lock (`RH.LeechLock.BWLockOnLine`, `BWLockSumOnLine`) have the same points in the
strip: `Z_BW(s)/L(s, E₄Δ) = −16320/3617 ⟺ Z_BW(s) + (16320/3617) L(s, E₄Δ) = 0`. -/
theorem bwLock_ratio_iff_sum {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ZBW s / LF16 s = -(16320 / 3617) ↔ ZBW s + 16320 / 3617 * LF16 s = 0 :=
  (RH.LeechLock.lockSum_iff_ratio (lemmaA_bw h0 h1)).symm

/-- **`RH.LeechLock.riemannHypothesis_iff_bwLock` with no hypothesis**: `RH ⟺ BWLockOnLine`. -/
theorem riemannHypothesis_iff_bwLock : RiemannHypothesis ↔ BWLockOnLine :=
  RH.LeechLock.riemannHypothesis_iff_bwLock f16EulerNonvanishing

/-- `RH.TieOut.LeechLock.riemannHypothesis_iff_bwLock` with `RiemannHypothesis` as its only hypothesis. -/
theorem tieOut_bwLock (h : RiemannHypothesis) : BWLockOnLine :=
  RH.TieOut.LeechLock.riemannHypothesis_iff_bwLock h f16EulerNonvanishing

/-! ## 3. The locks on the line -/

/-- **The Barnes–Wall lock lies on the line**: every `s` with `0 < Re s < 1` and `Z_BW(s)/L(s, E₄Δ) = −16320/3617` has
`Re s = ½`. From `RH.TieOutFill.LeechLock.riemannHypothesis_iff_bwLock` (the root supplied) and `f16EulerNonvanishing`.This
direction holds without the nonvanishing too (`RH.LeechLock.lock_of_riemannHypothesis`; in Lean `Z/0 = 0`); `lemmaA_bw` makes
the quotient a quotient by a nonzero number at every such `s`, and `zeta_eq_zero_iff_bwLock` makes the level set the zeros of
`ζ`. -/
theorem bwLockOnLine : BWLockOnLine :=
  RH.TieOutFill.LeechLock.riemannHypothesis_iff_bwLock f16EulerNonvanishing

/-- The sum form: every zero of `Z_BW + (16320/3617) L(E₄Δ)` in the strip has `Re s = ½`. -/
theorem bwLockSumOnLine : BWLockSumOnLine :=
  RH.TieOutFill.LeechLock.riemannHypothesis_iff_bwLockSum

/-- **The Leech lock lies on the line**: every `s` with `0 < Re s < 1` and `Z_Λ(s)/L(s, Δ) = −65520/691` has `Re s = ½`. From
`RH.TieOutFill.LeechLock.riemannHypothesis_iff_leechLock` and `RH.HeckeTau.deltaEulerNonvanishing`. -/
theorem leechLockOnLine : LeechLockOnLine :=
  RH.TieOutFill.LeechLock.riemannHypothesis_iff_leechLock RH.HeckeTau.deltaEulerNonvanishing

end RH.SixteenEuler

#print axioms RH.SixteenEuler.hasProd_LF16
#print axioms RH.SixteenEuler.LF16_ne_zero
#print axioms RH.SixteenEuler.f16EulerNonvanishing
#print axioms RH.SixteenEuler.f16_coeff_mul
#print axioms RH.SixteenEuler.f16_coeff_four
#print axioms RH.SixteenEuler.eulerNonvanishing_sixteen
#print axioms RH.SixteenEuler.lemmaA_bw
#print axioms RH.SixteenEuler.zeta_eq_zero_iff_bwLock
#print axioms RH.SixteenEuler.bwLock_ratio_iff_sum
#print axioms RH.SixteenEuler.riemannHypothesis_iff_bwLock
#print axioms RH.SixteenEuler.tieOut_bwLock
#print axioms RH.SixteenEuler.bwLockOnLine
#print axioms RH.SixteenEuler.bwLockSumOnLine
#print axioms RH.SixteenEuler.leechLockOnLine
