import Vendor.Whole.Dec29.DimensionVelocity.Classes12
import Vendor.Whole.Dec29.DimensionVelocity.HarmonicTheta
import Vendor.Whole.Dec29.DimensionVelocity.Ramanujan

/-!
# The sixth moment of every view of every shell of `E₈`: round, plus Ramanujan's `τ`, plus `ΔE₄`

Tom, 2026-12-29: "prove the sixth moment with ΔE₄". The fourth moment of a view's velocity carries `Δ` (`Ramanujan.lean`). The sixth is of degree 12
in the vectors, and degree 12 has three parts: the round part, the degree-8 harmonic part times `|y|⁴`, which `Δ` carries, and the degree-12
harmonic part, which the cusp form of weight 16, `ΔE₄`, carries.

**Used by name.** The thirteen classes and thirteen relations of `Classes12.lean`; the harmonic theta series of every degree of `HarmonicTheta.lean`
(`shell_harm_twelve`: `∑_{S_n} (y₀ + iy₁)¹² = −860160 a(n)`, `a(n)` the `q`-coefficients of Mathlib's `Δ · E₄`; `shell_harm_four`: the degree-4 series
vanishes; `aDE_eq`, `aDE_one`, `aDE_two`, `aDE_three`); `relH` of `RH.LisiTriality` (`∑ Re(y₀ + iy₁)⁸ = 30720 τ(n)`); `tauQ`, `qf`, `vel`, `vel_shell`,
`card_shell`, `norm_shell`, `ratio` of `Ramanujan.lean`.

* **`classVal12_closedC`**: every degree-12 class value on the shell of norm `2n` is `A_c |S_n| n⁶ + B_c n² τ(n) + C_c a(n)`. `rnd6` are `262144`
  times the sphere's monomial moments; `ram6` the constants of `Δ`, `dE6` those of `ΔE₄`. On the four shells `1 … 4` all thirteen values agree with a
  direct count (outside Lean, as a check).
* **`aQ_eq`**, **`aQ_conv`**: `a(n)` read off the lattice, `−∑_{S_n} Re(y₀ + iy₁)¹²/860160`, is the coefficient of `Δ · E₄`, and
  `a(n) = ∑_{i ≤ n} τ(i) |S_{n − i}|`: `ΔE₄ = Δ · θ_{E₈}`. `aQ_values`: `1, 216, −3348`.
* **`sextic_shell`**: for every real `8 × 8` matrix `M`, `∑_{S_n} (yᵀMy)⁶ = |S_n| n⁶ R₆(M) + n² τ(n) B₆(M) + a(n) C₆(M)`, three numbers per view.
* **`velocity_six`**, **`mean_six`**: for every orthogonal projection the mean sixth power of the velocity on `S_n` differs from the round value by
  `τ(n)/(n⁴ σ₃(n)) · X + a(n)/(n⁶ σ₃(n)) · Y`, `X` and `Y` fixed by the view, `X + Y` its departure on the roots.

**Test for triviality.** The class values are determined by the thirteen relations; the number theory enters through two modular forms, the harmonic
theta series of degree 8 (`relH`) and 12 (`shell_harm_twelve`), whose spaces are spanned by `Δ` and `ΔE₄`. That the degree-12 shell sums form a
three-dimensional space is Venkov's theorem for `E₈` in degree 12. `X` is not proved to be tied to the fourth moment, though on random views it is a
multiple of it depending only on the number of dimensions kept.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality

theorem sum_fourteen {M : Type*} [AddCommMonoid M] (f : Fin 14 → M) :
    ∑ c, f c = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

theorem classVal12_thirteen (n : ℕ) : classVal12 n 13 = 0 := by simp [classVal12]

/-! ## 1. The two harmonic polynomials -/

/-- `Im (y₀ + iy₁)¹²`. -/
def IM12 : Poly8 := [(12, ![11, 1, 0, 0, 0, 0, 0, 0]), (-220, ![9, 3, 0, 0, 0, 0, 0, 0]), (792, ![7, 5, 0, 0, 0, 0, 0, 0]),
  (-792, ![5, 7, 0, 0, 0, 0, 0, 0]), (220, ![3, 9, 0, 0, 0, 0, 0, 0]), (-12, ![1, 11, 0, 0, 0, 0, 0, 0])]

theorem IM12_eval (y : Fin 8 → ℤ) : peval IM12 y = 12 * y 0 ^ 11 * y 1 - 220 * y 0 ^ 9 * y 1 ^ 3 + 792 * y 0 ^ 7 * y 1 ^ 5 -
    792 * y 0 ^ 5 * y 1 ^ 7 + 220 * y 0 ^ 3 * y 1 ^ 9 - 12 * y 0 * y 1 ^ 11 := by
  simp [peval, IM12, mono, Fin.prod_univ_eight] <;> ring

theorem IM12_deg : ∀ t ∈ IM12, ∑ k, t.2 k = 12 := by decide +kernel
theorem IM12_coefs : coefs12 IM12 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem cube_re_im (A B : ℂ) : (A + Complex.I * B) ^ 3 = (A ^ 3 - 3 * A * B ^ 2) + Complex.I * (3 * A ^ 2 * B - B ^ 3) := by
  linear_combination (3 * A * B ^ 2 + Complex.I * B ^ 3) * Complex.I_sq

theorem dotU_pow_twelve (x : Fin 8 → ℤ) :
    RH.E8Harmonic.dotU x ^ 12 = ((peval RE12 x : ℤ) : ℂ) + Complex.I * ((peval IM12 x : ℤ) : ℂ) := by
  rw [RE12_eval, IM12_eval, RH.E8Harmonic.dotU]
  have h1 := sq_re_im (x 0 : ℂ) (x 1 : ℂ)
  have h2 := sq_re_im ((x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2) (2 * (x 0 : ℂ) * (x 1 : ℂ))
  rw [show ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 12 = ((((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 2) ^ 2) ^ 3 by ring, h1, h2, cube_re_im]
  push_cast
  ring

theorem dotU_pow_four (x : Fin 8 → ℤ) : RH.E8Harmonic.dotU x ^ 4 =
    ((peval RE4 x : ℤ) : ℂ) + Complex.I * (((4 * x 0 ^ 3 * x 1 - 4 * x 0 * x 1 ^ 3 : ℤ)) : ℂ) := by
  rw [RE4_eval, RH.E8Harmonic.dotU]
  have h1 := sq_re_im (x 0 : ℂ) (x 1 : ℂ)
  have h2 := sq_re_im ((x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2) (2 * (x 0 : ℂ) * (x 1 : ℂ))
  rw [show ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 4 = (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 2) ^ 2 by ring, h1, h2]
  push_cast
  ring

/-- **The degree-4 harmonic sum vanishes on every shell** (`shell_harm_four`). -/
theorem sum_RE4 (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval RE4 y = 0 := by
  have hm : ∑ y ∈ e8ShellDbl n, (4 * y 0 ^ 3 * y 1 - 4 * y 0 * y 1 ^ 3) = 0 := by
    have m1 := msum_mixed n (α := ![3, 1, 0, 0, 0, 0, 0, 0]) (i := 0) (j := 2) (by decide) (by decide)
    have m2 := msum_mixed n (α := ![1, 3, 0, 0, 0, 0, 0, 0]) (i := 0) (j := 2) (by decide) (by decide)
    simp only [msum, mono, Fin.prod_univ_eight] at m1 m2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one] at m1 m2
    rw [show ∑ y ∈ e8ShellDbl n, (4 * y 0 ^ 3 * y 1 - 4 * y 0 * y 1 ^ 3) =
        4 * ∑ y ∈ e8ShellDbl n, y 0 ^ 3 * y 1 - 4 * ∑ y ∈ e8ShellDbl n, y 0 * y 1 ^ 3 by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring, m1, m2]
    ring
  have h := RH.DimensionVelocity.HarmTheta.shell_harm_four n
  rw [Finset.sum_congr rfl (fun x _ => dotU_pow_four x), Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hm' : ∑ y ∈ e8ShellDbl n, ((4 * y 0 ^ 3 * y 1 - 4 * y 0 * y 1 ^ 3 : ℤ) : ℂ) = 0 := by exact_mod_cast hm
  rw [hm', mul_zero, add_zero] at h
  exact_mod_cast h

/-- **The degree-12 harmonic sum is `−860160 a(n)`**, `a(n)` the coefficients of `Δ · E₄`. -/
theorem sum_RE12 (n : ℕ) : ((∑ y ∈ e8ShellDbl n, peval RE12 y : ℤ) : ℂ) = -860160 * RH.DimensionVelocity.HarmTheta.aDE n := by
  have h := RH.DimensionVelocity.HarmTheta.shell_harm_twelve n
  rw [Finset.sum_congr rfl (fun x _ => dotU_pow_twelve x), Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have him : ∑ y ∈ e8ShellDbl n, peval IM12 y = 0 := by
    rw [sum_peval12 n IM12 IM12_deg, IM12_coefs, sum_fourteen]
    simp
  have him' : ∑ y ∈ e8ShellDbl n, ((peval IM12 y : ℤ) : ℂ) = 0 := by exact_mod_cast him
  rw [him', mul_zero, add_zero] at h
  push_cast
  exact h

/-! ## 2. All thirteen class values -/

/-- The round constants: `262144` times the sphere's moments. -/
def rnd6 : Fin 14 → ℚ := ![704, 64, 64 / 3, 64 / 9, 320 / 21, 64 / 21, 64 / 63, 64 / 35, 64 / 105, 64 / 315, 64 / 945, 0, 0, 0]

/-- The constants of `Δ`. -/
def ram6 : Fin 14 → ℚ := ![-760320 / 13, 23040 / 13, 148992 / 13, -22016 / 13, 1082880 / 91, -41472 / 91, -13824 / 91, -50688 / 91, -2560 / 91, 8704 / 91, 7680 / 91, 2560 / 13, 1536 / 13, 0]

/-- The constants of `ΔE₄`. -/
def dE6 : Fin 14 → ℚ := ![56448 / 13, -8064 / 13, -896 / 13, 4480 / 39, 12416 / 13, -1920 / 13, 1408 / 39, 3200 / 13, 128 / 13, -640 / 39, 3200 / 117, -896 / 13, 128 / 13, 0]

/-- **Every degree-12 class value on every shell is round plus `n² τ(n)` plus `a(n)`.** -/
theorem classVal12_closedC (n : ℕ) (c : Fin 14) :
    (classVal12 n c : ℂ) = (rnd6 c : ℂ) * (e8ShellDbl n).card * n ^ 6 + (ram6 c : ℂ) * n ^ 2 * RH.LeechLock.tau n +
      (dE6 c : ℂ) * RH.DimensionVelocity.HarmTheta.aDE n := by
  have e1 : (4) * classVal12 n 0 + (-72) * classVal12 n 1 + (180) * classVal12 n 2 + (216) * classVal12 n 3 + (-120) * classVal12 n 4 + (-288) * classVal12 n 5 + (864) * classVal12 n 6 + (-24) * classVal12 n 7 + (-2808) * classVal12 n 8 + (0) * classVal12 n 9 + (0) * classVal12 n 10 + (0) * classVal12 n 11 + (0) * classVal12 n 12 + (-2048) * classVal12 n 13 = 4096 * classVal12 n 13 := by
    have h := relR1 n
    rw [sum_peval12 n _ R1_deg, R1_coefs, sum_fourteen] at h
    exact h
  have e2 : (4) * classVal12 n 0 + (216) * classVal12 n 1 + (2100) * classVal12 n 2 + (-1800) * classVal12 n 3 + (1768) * classVal12 n 4 + (-9120) * classVal12 n 5 + (10080) * classVal12 n 6 + (4200) * classVal12 n 7 + (-5400) * classVal12 n 8 + (0) * classVal12 n 9 + (0) * classVal12 n 10 + (0) * classVal12 n 11 + (0) * classVal12 n 12 + (2048) * classVal12 n 13 = 4096 * classVal12 n 4 := by
    have h := relR2 n
    rw [sum_peval12 n _ R2_deg, R2_coefs, sum_fourteen] at h
    exact h
  have e3 : (4) * classVal12 n 0 + (56) * classVal12 n 1 + (180) * classVal12 n 2 + (-680) * classVal12 n 3 + (-248) * classVal12 n 4 + (-800) * classVal12 n 5 + (-160) * classVal12 n 6 + (1000) * classVal12 n 7 + (-1400) * classVal12 n 8 + (0) * classVal12 n 9 + (0) * classVal12 n 10 + (0) * classVal12 n 11 + (0) * classVal12 n 12 + (-2048) * classVal12 n 13 = 4096 * classVal12 n 13 := by
    have h := relR3 n
    rw [sum_peval12 n _ R3_deg, R3_coefs, sum_fourteen] at h
    exact h
  have e4 : (4) * classVal12 n 0 + (88) * classVal12 n 1 + (52) * classVal12 n 2 + (120) * classVal12 n 3 + (-152) * classVal12 n 4 + (1632) * classVal12 n 5 + (864) * classVal12 n 6 + (-920) * classVal12 n 7 + (360) * classVal12 n 8 + (0) * classVal12 n 9 + (0) * classVal12 n 10 + (0) * classVal12 n 11 + (0) * classVal12 n 12 + (2048) * classVal12 n 13 = 4096 * classVal12 n 5 := by
    have h := relR4 n
    rw [sum_peval12 n _ R4_deg, R4_coefs, sum_fourteen] at h
    exact h
  have e5 : (0) * classVal12 n 0 + (0) * classVal12 n 1 + (16) * classVal12 n 2 + (-48) * classVal12 n 3 + (0) * classVal12 n 4 + (-192) * classVal12 n 5 + (576) * classVal12 n 6 + (144) * classVal12 n 7 + (-240) * classVal12 n 8 + (-224) * classVal12 n 9 + (-1056) * classVal12 n 10 + (512) * classVal12 n 11 + (-1536) * classVal12 n 12 + (-2048) * classVal12 n 13 = 4096 * classVal12 n 13 := by
    have h := relR5 n
    rw [sum_peval12 n _ R5_deg, R5_coefs, sum_fourteen] at h
    exact h
  have e6 : (0) * classVal12 n 0 + (0) * classVal12 n 1 + (16) * classVal12 n 2 + (-48) * classVal12 n 3 + (0) * classVal12 n 4 + (-64) * classVal12 n 5 + (192) * classVal12 n 6 + (16) * classVal12 n 7 + (-240) * classVal12 n 8 + (288) * classVal12 n 9 + (864) * classVal12 n 10 + (0) * classVal12 n 11 + (1024) * classVal12 n 12 + (2048) * classVal12 n 13 = 4096 * classVal12 n 12 := by
    have h := relR6 n
    rw [sum_peval12 n _ R6_deg, R6_coefs, sum_fourteen] at h
    exact h
  have e7 : (0) * classVal12 n 0 + (0) * classVal12 n 1 + (16) * classVal12 n 2 + (16) * classVal12 n 3 + (0) * classVal12 n 4 + (-192) * classVal12 n 5 + (-192) * classVal12 n 6 + (144) * classVal12 n 7 + (336) * classVal12 n 8 + (544) * classVal12 n 9 + (352) * classVal12 n 10 + (-512) * classVal12 n 11 + (1536) * classVal12 n 12 + (2048) * classVal12 n 13 = 4096 * classVal12 n 10 := by
    have h := relR7 n
    rw [sum_peval12 n _ R7_deg, R7_coefs, sum_fourteen] at h
    exact h
  have e8 : (0) * classVal12 n 0 + (0) * classVal12 n 1 + (16) * classVal12 n 2 + (-48) * classVal12 n 3 + (0) * classVal12 n 4 + (320) * classVal12 n 5 + (-960) * classVal12 n 6 + (656) * classVal12 n 7 + (-3312) * classVal12 n 8 + (4896) * classVal12 n 9 + (-2592) * classVal12 n 10 + (-1536) * classVal12 n 11 + (512) * classVal12 n 12 + (-2048) * classVal12 n 13 = 4096 * classVal12 n 13 := by
    have h := relR8 n
    rw [sum_peval12 n _ R8_deg, R8_coefs, sum_fourteen] at h
    exact h
  have e9 : (0) * classVal12 n 0 + (0) * classVal12 n 1 + (16) * classVal12 n 2 + (16) * classVal12 n 3 + (0) * classVal12 n 4 + (-64) * classVal12 n 5 + (-64) * classVal12 n 6 + (16) * classVal12 n 7 + (-176) * classVal12 n 8 + (-480) * classVal12 n 9 + (-288) * classVal12 n 10 + (0) * classVal12 n 11 + (-1024) * classVal12 n 12 + (-2048) * classVal12 n 13 = 4096 * classVal12 n 13 := by
    have h := relR9 n
    rw [sum_peval12 n _ R9_deg, R9_coefs, sum_fourteen] at h
    exact h
  have eN : (8) * classVal12 n 0 + (336) * classVal12 n 1 + (840) * classVal12 n 2 + (5040) * classVal12 n 3 + (560) * classVal12 n 4 + (20160) * classVal12 n 5 + (33600) * classVal12 n 6 + (5040) * classVal12 n 7 + (75600) * classVal12 n 8 + (100800) * classVal12 n 9 + (20160) * classVal12 n 10 + (0) * classVal12 n 11 + (0) * classVal12 n 12 + (0) * classVal12 n 13 = (e8ShellDbl n).card * (8 * n) ^ 6 := by
    have h := relN n
    rw [sum_peval12 n _ NL_deg, NL_coefs, sum_fourteen] at h
    exact h
  have eT : (2) * classVal12 n 0 + (-28) * classVal12 n 1 + (42) * classVal12 n 2 + (-588) * classVal12 n 3 + (84) * classVal12 n 4 + (672) * classVal12 n 5 + (-1680) * classVal12 n 6 + (420) * classVal12 n 7 + (2100) * classVal12 n 8 + (0) * classVal12 n 9 + (0) * classVal12 n 10 + (0) * classVal12 n 11 + (0) * classVal12 n 12 + (0) * classVal12 n 13 = (8 * n) ^ 2 * ∑ y ∈ e8ShellDbl n, peval PRe y := by
    have h := relT n
    rw [sum_peval12 n _ TL_deg, TL_coefs, sum_fourteen] at h
    exact h
  have eH : (2) * classVal12 n 0 + (-132) * classVal12 n 1 + (990) * classVal12 n 2 + (0) * classVal12 n 3 + (-924) * classVal12 n 4 + (0) * classVal12 n 5 + (0) * classVal12 n 6 + (0) * classVal12 n 7 + (0) * classVal12 n 8 + (0) * classVal12 n 9 + (0) * classVal12 n 10 + (0) * classVal12 n 11 + (0) * classVal12 n 12 + (0) * classVal12 n 13 = ∑ y ∈ e8ShellDbl n, peval RE12 y := by
    have h := sum_peval12 n RE12 RE12_deg
    rw [RE12_coefs, sum_fourteen] at h
    exact h.symm
  have eZ : (2) * classVal12 n 0 + (44) * classVal12 n 1 + (50) * classVal12 n 2 + (180) * classVal12 n 3 + (20) * classVal12 n 4 + (-240) * classVal12 n 5 + (-1200) * classVal12 n 6 + (-180) * classVal12 n 7 + (-4500) * classVal12 n 8 + (-8400) * classVal12 n 9 + (-2160) * classVal12 n 10 + (0) * classVal12 n 11 + (0) * classVal12 n 12 + (0) * classVal12 n 13 = (8 * n) ^ 4 * ∑ y ∈ e8ShellDbl n, peval RE4 y := by
    have h := relZ4 n
    rw [sum_peval12 n _ Z4L_deg, Z4L_coefs, sum_fourteen] at h
    exact h
  rw [sum_RE4, mul_zero] at eZ
  rw [classVal12_thirteen] at e1
  have e1c := congrArg (Int.cast : ℤ → ℂ) e1
  push_cast at e1c
  rw [classVal12_thirteen] at e2
  have e2c := congrArg (Int.cast : ℤ → ℂ) e2
  push_cast at e2c
  rw [classVal12_thirteen] at e3
  have e3c := congrArg (Int.cast : ℤ → ℂ) e3
  push_cast at e3c
  rw [classVal12_thirteen] at e4
  have e4c := congrArg (Int.cast : ℤ → ℂ) e4
  push_cast at e4c
  rw [classVal12_thirteen] at e5
  have e5c := congrArg (Int.cast : ℤ → ℂ) e5
  push_cast at e5c
  rw [classVal12_thirteen] at e6
  have e6c := congrArg (Int.cast : ℤ → ℂ) e6
  push_cast at e6c
  rw [classVal12_thirteen] at e7
  have e7c := congrArg (Int.cast : ℤ → ℂ) e7
  push_cast at e7c
  rw [classVal12_thirteen] at e8
  have e8c := congrArg (Int.cast : ℤ → ℂ) e8
  push_cast at e8c
  rw [classVal12_thirteen] at e9
  have e9c := congrArg (Int.cast : ℤ → ℂ) e9
  push_cast at e9c
  rw [classVal12_thirteen] at eN
  have eNc := congrArg (Int.cast : ℤ → ℂ) eN
  push_cast at eNc
  rw [classVal12_thirteen] at eT
  have eTc := congrArg (Int.cast : ℤ → ℂ) eT
  push_cast at eTc
  rw [classVal12_thirteen] at eH
  have eHc := congrArg (Int.cast : ℤ → ℂ) eH
  push_cast at eHc
  rw [classVal12_thirteen] at eZ
  have eZc := congrArg (Int.cast : ℤ → ℂ) eZ
  push_cast at eZc
  have hTau : ∑ y ∈ e8ShellDbl n, ((peval PRe y : ℤ) : ℂ) = 30720 * RH.LeechLock.tau n := by
    have := relH n
    push_cast at this
    exact this
  have hA : ∑ y ∈ e8ShellDbl n, ((peval RE12 y : ℤ) : ℂ) = -860160 * RH.DimensionVelocity.HarmTheta.aDE n := by
    have := sum_RE12 n
    push_cast at this
    exact this
  fin_cases c
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (4081 / 36864 : ℂ) * e1c + (-41965 / 1916928 : ℂ) * e2c + (123431 / 798720 : ℂ) * e3c + (12551 / 638976 : ℂ) * e4c + (-22561 / 212992 : ℂ) * e5c + (385 / 6656 : ℂ) * e6c + (1309 / 13312 : ℂ) * e7c + (-43505 / 638976 : ℂ) * e8c + (15785 / 159744 : ℂ) * e9c + (11 / 4096 : ℂ) * eNc + (-99 / 3328 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (-21 / 4160 : ℂ) * (eHc + hA) + (-77 / 39936 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (-515 / 73728 : ℂ) * e1c + (803 / 9584640 : ℂ) * e2c + (-1219 / 1597440 : ℂ) * e3c + (2107 / 638976 : ℂ) * e4c + (1585 / 212992 : ℂ) * e5c + (5 / 3328 : ℂ) * e6c + (-35 / 6656 : ℂ) * e7c + (2705 / 638976 : ℂ) * e8c + (-3425 / 159744 : ℂ) * e9c + (1 / 4096 : ℂ) * eNc + (3 / 3328 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (3 / 4160 : ℂ) * (eHc + hA) + (245 / 39936 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (-49 / 69120 : ℂ) * e1c + (117073 / 143769600 : ℂ) * e2c + (-38027 / 5990400 : ℂ) * e3c + (3493 / 1916928 : ℂ) * e4c + (16517 / 3194880 : ℂ) * e5c + (-79 / 19968 : ℂ) * e6c + (-287 / 49920 : ℂ) * e7c + (6977 / 1916928 : ℂ) * e8c + (-1289 / 479232 : ℂ) * e9c + (1 / 12288 : ℂ) * eNc + (97 / 16640 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (1 / 12480 : ℂ) * (eHc + hA) + (1561 / 599040 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (1361 / 3317760 : ℂ) * e1c + (-26417 / 431308800 : ℂ) * e2c + (36817 / 71884800 : ℂ) * e3c + (475 / 5750784 : ℂ) * e4c + (-13243 / 9584640 : ℂ) * e5c + (-53 / 7488 : ℂ) * e6c + (-679 / 299520 : ℂ) * e7c + (1697 / 5750784 : ℂ) * e8c + (28831 / 1437696 : ℂ) * e9c + (1 / 36864 : ℂ) * eNc + (-43 / 49920 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (-1 / 7488 : ℂ) * (eHc + hA) + (-1799 / 1797120 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (185 / 387072 : ℂ) * e1c + (163663 / 201277440 : ℂ) * e2c + (-53321 / 8386560 : ℂ) * e3c + (2921 / 1916928 : ℂ) * e4c + (18995 / 4472832 : ℂ) * e5c + (-605 / 139776 : ℂ) * e6c + (-415 / 79872 : ℂ) * e7c + (42235 / 13418496 : ℂ) * e8c + (1325 / 3354624 : ℂ) * e9c + (5 / 86016 : ℂ) * eNc + (141 / 23296 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (-97 / 87360 : ℂ) * (eHc + hA) + (229 / 119808 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (-349 / 1935360 : ℂ) * e1c + (-72953 / 1006387200 : ℂ) * e2c + (10357 / 41932800 : ℂ) * e3c + (-419 / 1916928 : ℂ) * e4c + (5123 / 22364160 : ℂ) * e5c + (71 / 34944 : ℂ) * e6c + (293 / 399360 : ℂ) * e7c + (-2257 / 13418496 : ℂ) * e8c + (-18191 / 3354624 : ℂ) * e9c + (1 / 86016 : ℂ) * eNc + (-27 / 116480 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (1 / 5824 : ℂ) * (eHc + hA) + (277 / 599040 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (5953 / 46448640 : ℂ) * e1c + (90457 / 3019161600 : ℂ) * e2c + (-97519 / 1006387200 : ℂ) * e3c + (-809 / 5750784 : ℂ) * e4c + (709 / 33546240 : ℂ) * e5c + (1543 / 838656 : ℂ) * e6c + (1951 / 2396160 : ℂ) * e7c + (-5321 / 20127744 : ℂ) * e8c + (-22453 / 5031936 : ℂ) * e9c + (1 / 258048 : ℂ) * eNc + (-9 / 116480 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (-11 / 262080 : ℂ) * (eHc + hA) + (59 / 224640 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (907 / 2580480 : ℂ) * e1c + (12461 / 335462400 : ℂ) * e2c + (35639 / 55910400 : ℂ) * e3c + (-241 / 638976 : ℂ) * e4c + (-7841 / 7454720 : ℂ) * e5c + (-89 / 23296 : ℂ) * e6c + (-131 / 133120 : ℂ) * e7c + (-101 / 4472832 : ℂ) * e8c + (12917 / 1118208 : ℂ) * e9c + (1 / 143360 : ℂ) * eNc + (-33 / 116480 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (-5 / 17472 : ℂ) * (eHc + hA) + (-151 / 199680 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (1 / 774144 : ℂ) * e1c + (-857 / 201277440 : ℂ) * e2c + (1397 / 16773120 : ℂ) * e3c + (-31 / 1916928 : ℂ) * e4c + (-1369 / 4472832 : ℂ) * e5c + (-25 / 139776 : ℂ) * e6c + (11 / 79872 : ℂ) * e7c + (-1985 / 13418496 : ℂ) * e8c + (3785 / 3354624 : ℂ) * e9c + (1 / 430080 : ℂ) * eNc + (-1 / 69888 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (-1 / 87360 : ℂ) * (eHc + hA) + (-67 / 599040 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (-1633 / 46448640 : ℂ) * e1c + (-12427 / 3019161600 : ℂ) * e2c + (-51521 / 1006387200 : ℂ) * e3c + (467 / 5750784 : ℂ) * e4c + (4393 / 16773120 : ℂ) * e5c + (-205 / 838656 : ℂ) * e6c + (-511 / 2396160 : ℂ) * e7c + (797 / 5031936 : ℂ) * e8c + (251 / 2515968 : ℂ) * e9c + (1 / 1290240 : ℂ) * eNc + (17 / 349440 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (1 / 52416 : ℂ) * (eHc + hA) + (-47 / 898560 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (1003 / 27869184 : ℂ) * e1c + (28807 / 1811496960 : ℂ) * e2c + (-22189 / 603832320 : ℂ) * e3c + (5 / 17252352 : ℂ) * e4c + (-4691 / 20127744 : ℂ) * e5c + (-613 / 2515968 : ℂ) * e6c + (-425 / 1437696 : ℂ) * e7c + (1259 / 60383232 : ℂ) * e8c + (9775 / 15095808 : ℂ) * e9c + (1 / 3870720 : ℂ) * eNc + (1 / 23296 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (-5 / 157248 : ℂ) * (eHc + hA) + (-29 / 673920 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (-283 / 1769472 : ℂ) * e1c + (-61 / 1797120 : ℂ) * e2c + (-83 / 38338560 : ℂ) * e3c + (373 / 1916928 : ℂ) * e4c + (4033 / 2555904 : ℂ) * e5c + (-359 / 159744 : ℂ) * e6c + (-811 / 638976 : ℂ) * e7c + (2285 / 7667712 : ℂ) * e8c + (5023 / 1916928 : ℂ) * e9c + (1 / 9984 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (1 / 12480 : ℂ) * (eHc + hA) + (-85 / 479232 : ℂ) * eZc
  · simp only [rnd6, ram6, dE6]
    push_cast
    linear_combination (211 / 20643840 : ℂ) * e1c + (2213 / 167731200 : ℂ) * e2c + (-31573 / 447283200 : ℂ) * e3c + (7 / 638976 : ℂ) * e4c + (671 / 29818880 : ℂ) * e5c + (-97 / 372736 : ℂ) * e6c + (-83 / 1064960 : ℂ) * e7c + (599 / 17891328 : ℂ) * e8c + (-1475 / 4472832 : ℂ) * e9c + (1 / 16640 : ℂ) * (eTc + (8 * (n : ℂ)) ^ 2 * hTau) + (-1 / 87360 : ℂ) * (eHc + hA) + (19 / 798720 : ℂ) * eZc
  · simp [rnd6, ram6, dE6, classVal12_thirteen]

/-! ## 3. `a(n)` read off the lattice -/

/-- `a(n)` as a rational number: `−∑_{S_n} Re(y₀ + iy₁)¹² / 860160` (`aQ_eq`). -/
def aQ (n : ℕ) : ℚ := -((∑ y ∈ e8ShellDbl n, peval RE12 y : ℤ) : ℚ) / 860160

/-- **It is the `n`-th coefficient of `Δ · E₄`.** -/
theorem aQ_eq (n : ℕ) : ((aQ n : ℚ) : ℂ) = RH.DimensionVelocity.HarmTheta.aDE n := by
  have h := sum_RE12 n
  unfold aQ
  push_cast at h ⊢
  linear_combination (-1 / 860160 : ℂ) * h

theorem aQ_values : aQ 1 = 1 ∧ aQ 2 = 216 ∧ aQ 3 = -3348 := by
  have h1 : ((aQ 1 : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by rw [aQ_eq, RH.DimensionVelocity.HarmTheta.aDE_one]; norm_num
  have h2 : ((aQ 2 : ℚ) : ℂ) = ((216 : ℚ) : ℂ) := by rw [aQ_eq, RH.DimensionVelocity.HarmTheta.aDE_two]; norm_num
  have h3 : ((aQ 3 : ℚ) : ℂ) = ((-3348 : ℚ) : ℂ) := by rw [aQ_eq, RH.DimensionVelocity.HarmTheta.aDE_three]; norm_num
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem card_shell_count (n : ℕ) : (e8ShellDbl n).card = RH.Thesis.PackingE8.e8Count n := by
  have hset : {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} = ↑(e8ShellDbl n) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_e8ShellDbl]
    exact Iff.rfl
  rw [RH.Thesis.PackingE8.e8Count, hset, Set.ncard_coe_finset]

/-- **`ΔE₄ = Δ · θ_{E₈}`**: `a(n) = ∑_{i ≤ n} τ(i) |S_{n−i}|`, Ramanujan's `τ` against the shell counts of `E₈` itself. -/
theorem aQ_conv (n : ℕ) :
    ((aQ n : ℚ) : ℂ) = ∑ i ∈ Finset.range (n + 1), RH.HeckeTau.tau i * ((e8ShellDbl (n - i)).card : ℂ) := by
  rw [aQ_eq, RH.DimensionVelocity.HarmTheta.aDE_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [card_shell_count]
  by_cases h : n - i = 0
  · rw [h, RH.Thesis.PackingE8.e8Count_zero, RH.DimensionVelocity.HarmTheta.e4c_zero]
    norm_num
  · rw [RH.E8Modular.e8Count_eq _ h, RH.DimensionVelocity.HarmTheta.e4c]
    simp [h]

/-- **Every degree-12 monomial summed over every shell, over `ℚ`.** -/
theorem msum12_closed (n : ℕ) (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 12) :
    (msum n α : ℚ) = rnd6 (cls12 α) * (e8ShellDbl n).card * n ^ 6 + ram6 (cls12 α) * n ^ 2 * tauQ n + dE6 (cls12 α) * aQ n := by
  rw [msum_eq_classVal12 n α hdeg]
  have h := classVal12_closedC n (cls12 α)
  rw [← tauQ_eq, ← aQ_eq] at h
  exact_mod_cast h

/-! ## 4. Every power of every view -/

/-- The weight of `m` pairs of coordinates. -/
def wtm (m : ℕ) (M : Matrix (Fin 8) (Fin 8) ℝ) (q : Fin m → Fin 8 × Fin 8) : ℝ := ∏ j, M (q j).1 (q j).2

/-- The exponents of `m` pairs of coordinates. -/
def expom (m : ℕ) (q : Fin m → Fin 8 × Fin 8) (k : Fin 8) : ℕ := #{j | (q j).1 = k} + #{j | (q j).2 = k}

theorem prod_coordm (m : ℕ) (f : Fin m → Fin 8) (y : Fin 8 → ℤ) : ∏ j, (y (f j) : ℝ) = ∏ k, (y k : ℝ) ^ #{j | f j = k} := by
  have h := Finset.prod_fiberwise' (univ : Finset (Fin m)) f (fun k => (y k : ℝ))
  simp only [Finset.prod_const] at h
  exact h.symm

theorem mono_expom (m : ℕ) (q : Fin m → Fin 8 × Fin 8) (y : Fin 8 → ℤ) :
    ((mono (expom m q) y : ℤ) : ℝ) = ∏ j, ((y (q j).1 : ℝ) * y (q j).2) := by
  rw [Finset.prod_mul_distrib, prod_coordm m (fun j => (q j).1), prod_coordm m (fun j => (q j).2), ← Finset.prod_mul_distrib]
  simp [mono, expom, pow_add]

theorem expom_deg (m : ℕ) (q : Fin m → Fin 8 × Fin 8) : ∑ k, expom m q k = 2 * m := by
  simp only [expom, Finset.sum_add_distrib]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun j => (q j).1) (s := univ) (t := univ) (fun _ _ => mem_univ _),
    ← Finset.card_eq_sum_card_fiberwise (f := fun j => (q j).2) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  simp
  ring

theorem qf_powm (m : ℕ) (M : Matrix (Fin 8) (Fin 8) ℝ) (y : Fin 8 → ℤ) :
    qf M y ^ m = ∑ q : Fin m → Fin 8 × Fin 8, wtm m M q * (mono (expom m q) y : ℝ) := by
  have h1 : qf M y = ∑ p : Fin 8 × Fin 8, M p.1 p.2 * ((y p.1 : ℝ) * y p.2) := by
    rw [qf, ← Finset.univ_product_univ, Finset.sum_product]
  rw [h1, show (∑ p : Fin 8 × Fin 8, M p.1 p.2 * ((y p.1 : ℝ) * y p.2)) ^ m =
      ∏ _i : Fin m, ∑ p : Fin 8 × Fin 8, M p.1 p.2 * ((y p.1 : ℝ) * y p.2) from (Fin.prod_const m _).symm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mono_expom, wtm, ← Finset.prod_mul_distrib]

theorem shell_qf_powm (m : ℕ) (M : Matrix (Fin 8) (Fin 8) ℝ) (n : ℕ) :
    ∑ y ∈ e8ShellDbl n, qf M y ^ m = ∑ q : Fin m → Fin 8 × Fin 8, wtm m M q * (msum n (expom m q) : ℝ) := by
  simp_rw [qf_powm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, msum]
  push_cast
  rfl

/-! ## 5. The sixth power of every view -/

/-- The round part of the sixth power of a view. -/
def R6 (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 6 → Fin 8 × Fin 8, wtm 6 M q * (rnd6 (cls12 (expom 6 q)) : ℝ)

/-- The part that `Δ` carries. -/
def B6 (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 6 → Fin 8 × Fin 8, wtm 6 M q * (ram6 (cls12 (expom 6 q)) : ℝ)

/-- The part that `ΔE₄` carries. -/
def C6 (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 6 → Fin 8 × Fin 8, wtm 6 M q * (dE6 (cls12 (expom 6 q)) : ℝ)

/-- **The sixth power of every view on every shell**: `∑_{S_n} (yᵀMy)⁶ = |S_n| n⁶ R₆(M) + n² τ(n) B₆(M) + a(n) C₆(M)`. -/
theorem sextic_shell (M : Matrix (Fin 8) (Fin 8) ℝ) (n : ℕ) :
    ∑ y ∈ e8ShellDbl n, qf M y ^ 6 = (e8ShellDbl n).card * n ^ 6 * R6 M + n ^ 2 * (tauQ n : ℝ) * B6 M + (aQ n : ℝ) * C6 M := by
  rw [shell_qf_powm, R6, B6, C6, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := congrArg (Rat.cast : ℚ → ℝ) (msum12_closed n (expom 6 q) (by rw [expom_deg]))
  push_cast at h
  rw [h]
  ring

/-- The round sixth power of the velocity of a view, and the parts `Δ` and `ΔE₄` carry. -/
def R6V (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := R6 ((2 : ℝ) • P - 1) / 262144
def X6 (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := B6 ((2 : ℝ) • P - 1) / 262144
def Y6 (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := C6 ((2 : ℝ) • P - 1) / 262144

/-- **The sixth power of the velocity of every view on every shell**: against the round value it is `τ(n)/n⁴ · X + a(n)/n⁶ · Y`, and `X + Y` is the
departure on the roots. -/
theorem velocity_six {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    ∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 6 - (e8ShellDbl n).card * R6V P = (tauQ n : ℝ) / n ^ 4 * X6 P + (aQ n : ℝ) / n ^ 6 * Y6 P ∧
      X6 P + Y6 P = ∑ y ∈ e8ShellDbl 1, vel P (yR y) ^ 6 - 240 * R6V P := by
  have hs : ∀ m : ℕ, m ≠ 0 → ∑ y ∈ e8ShellDbl m, vel P (yR y) ^ 6 = (∑ y ∈ e8ShellDbl m, qf ((2 : ℝ) • P - 1) y ^ 6) / (262144 * m ^ 6) := by
    intro m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [vel_shell hP hy]
    field_simp
    ring
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h1 := sextic_shell ((2 : ℝ) • P - 1) 1
  rw [e8ShellDbl_card_one, tauQ_one, aQ_values.1] at h1
  refine ⟨?_, ?_⟩
  · rw [hs n hn, sextic_shell, R6V, X6, Y6]
    field_simp
    ring
  · rw [hs 1 one_ne_zero, h1, R6V, X6, Y6]
    push_cast
    ring

/-- **The mean sixth power of the velocity on `S_n`, against the round value, is `τ(n)/(n⁴ σ₃(n)) · X/240 + a(n)/(n⁶ σ₃(n)) · Y/240`.** -/
theorem mean_six {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    (∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 6) / (e8ShellDbl n).card - R6V P =
      (tauQ n : ℝ) / (n ^ 4 * ArithmeticFunction.sigma 3 n) * (X6 P / 240) +
        (aQ n : ℝ) / (n ^ 6 * ArithmeticFunction.sigma 3 n) * (Y6 P / 240) := by
  have h := (velocity_six hP hn).1
  have hc := card_shell hn
  have hs : (0 : ℝ) < ArithmeticFunction.sigma 3 n := by exact_mod_cast ArithmeticFunction.sigma_pos 3 n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hc] at h
  have hS : ∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 6 = 240 * ArithmeticFunction.sigma 3 n * R6V P +
      ((tauQ n : ℝ) / n ^ 4 * X6 P + (aQ n : ℝ) / n ^ 6 * Y6 P) := by linarith
  rw [hc, hS]
  field_simp
  ring

end RH.DimensionVelocity
