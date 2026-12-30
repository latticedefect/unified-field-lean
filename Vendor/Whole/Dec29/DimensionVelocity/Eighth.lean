import Vendor.Whole.Dec29.DimensionVelocity.Rel16Coefs
import Vendor.Whole.Dec29.DimensionVelocity.Rel16TriA
import Vendor.Whole.Dec29.DimensionVelocity.Rel16TriB
import Vendor.Whole.Dec29.DimensionVelocity.Rel16TriC
import Vendor.Whole.Dec29.DimensionVelocity.FourteenK
import Vendor.Whole.Dec29.DimensionVelocity.Sixth

/-!
# The eighth moment of every view of every shell of `E₈`: round, `τ`, `ΔE₄`, `ΔE₆` and `ΔE₈`

Tom, 2026-12-29: "prove the eighth moment with weight 20". The eighth power of a view's velocity is of degree 16 in the vectors, and degree 16
has one part per harmonic degree whose theta series is a cusp form: degree 8 (weight 12, `Δ`), degree 12 (weight 16, `ΔE₄`), degree 14 (weight 18,
`ΔE₆`) and degree 16 (weight 20, `ΔE₈ = ΔE₄²`). Each enters times the power of `|y|² = 8n` that brings it to degree 16, so the class values are
`round + n⁴ τ(n) + n² a(n) + n b(n) + c(n)`. All four cusp spaces are one-dimensional (`S₂₄` is the first of dimension two).

**Used by name.** The twenty-seven classes of `Classes16.lean`, the twenty-six relations of `Rel16Base.lean`, `Rel16Coefs.lean` and `Rel16TriA/B/C.lean`, and the twenty-seventh, from the
direction `u₁₄`, of `Fourteen.lean` and `FourteenK.lean` (`relK14`, `sum_Q14`, `K14_coefs`); `shell_harm_sixteen`, `cDE`, `cDE_eq`, `cDE_one … three`, `bDE`, `bDE_eq`, `bDE_one … three`
(`HarmonicTheta16.lean`); `shell_harm_iso14` through `sum_Q14` (`HarmonicIso.lean`); `relH`, `sum_RE4`, `sum_RE12`, `aQ`, `tauQ`, `qf_powm`,
`shell_qf_powm`, `wtm`, `expom`, `expom_deg` (`Sixth.lean`, `Ramanujan.lean`, `RH.LisiTriality`).

* **`classVal16_closedC`**: every degree-16 class value on the shell of norm `2n` is `A_c |S_n| n⁸ + B_c n⁴ τ(n) + C_c n² a(n) + D_c n b(n) + E_c c(n)`.
* **`bQ_eq`**, **`cQ_eq`**: `b(n)` and `c(n)` read off the lattice (`−∑_{S_n} Re(x·u₁₄)¹⁴ / 147603456000`, `∑_{S_n} Re(y₀ + iy₁)¹⁶ / 70287360`) are the
  coefficients of `ΔE₆` and `ΔE₈`; `b = 1, −528, −4284` and `c = 1, 456, 50652` on the first three shells.
* **`octic_shell`**: for every real `8 × 8` matrix `M`, `∑_{S_n} (yᵀMy)⁸ = |S_n| n⁸ R₈(M) + n⁴ τ(n) T₈(M) + n² a(n) A₈(M) + n b(n) B₈(M) + c(n) C₈(M)`.
* **`velocity_eight`**, **`mean_eight`**: for every orthogonal projection the mean eighth power of the velocity on `S_n` differs from the round value
  by `τ(n)/(n⁴σ₃(n)) X + a(n)/(n⁶σ₃(n)) Y + b(n)/(n⁷σ₃(n)) Z + c(n)/(n⁸σ₃(n)) W`, the four numbers fixed by the view, their sum its departure on the roots.

**Test for triviality.** The closed forms come from twenty-seven independent relations, four of which carry the number theory through the four
harmonic theta series. The class `(14, 2)` has no `τ` part and `(7, 3, 1⁶)` no `ΔE₆` part; on the shells `1 … 7` all twenty-seven closed forms agree
with a direct count (outside Lean, as a check).
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality

/-! ## 1. Shell sums of polynomials of degree 16 -/

theorem sum_peval16L (n : ℕ) (P : Poly8) (hdeg : ∀ t ∈ P, ∑ k, t.2 k = 16) (l : List ℤ) (hl : coefsL P = l) :
    ∑ y ∈ e8ShellDbl n, peval P y = ∑ c : Fin 28, l.getD c.val 0 * classVal16 n c := by
  rw [sum_peval16 n P hdeg]
  exact Finset.sum_congr rfl fun c _ => by rw [← hl, coefsL_getD]

theorem dotU_pow_sixteen (x : Fin 8 → ℤ) :
    RH.E8Harmonic.dotU x ^ 16 = ((peval RE16 x : ℤ) : ℂ) + Complex.I * ((peval IM16 x : ℤ) : ℂ) := by
  have h := pow_reim (x 0) (x 1) 16
  rw [reim_16] at h
  rw [RH.E8Harmonic.dotU, h, RE16_eval, IM16_eval]

/-- **The degree-16 harmonic sum is `70287360 c(n)`**, `c(n)` the coefficients of `ΔE₈`. -/
theorem sum_RE16 (n : ℕ) : ((∑ y ∈ e8ShellDbl n, peval RE16 y : ℤ) : ℂ) = 70287360 * HarmTheta.cDE n := by
  have h := HarmTheta.shell_harm_sixteen n
  rw [Finset.sum_congr rfl (fun x _ => dotU_pow_sixteen x), Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have him : ∑ y ∈ e8ShellDbl n, peval IM16 y = 0 := by
    rw [sum_peval16L n IM16 IM16_deg _ IM16_coefs, sum_twentyeight]
    simp
  have him' : ∑ y ∈ e8ShellDbl n, ((peval IM16 y : ℤ) : ℂ) = 0 := by exact_mod_cast him
  rw [him', mul_zero, add_zero] at h
  push_cast
  exact h

/-! ## 2. All twenty-seven class values -/

/-- The round constants. -/
def rnd8 : Fin 28 → ℚ := ![19968, 6656 / 5, 1536 / 5, 512 / 5, 1536 / 11, 1536 / 55, 512 / 55, 3584 / 33, 512 / 33, 512 / 55, 512 / 165, 512 / 495, 512 / 77, 512 / 231, 512 / 385, 512 / 1155, 512 / 3465, 1536 / 1925, 512 / 1925, 512 / 5775, 512 / 17325, 512 / 51975, 0, 0, 0, 0, 0, 0]

/-- The constants of `Δ`. -/
def ram8 : Fin 28 → ℚ := ![-4055040, 0, 20275200 / 91, -2703360 / 91, 17694720 / 91, -245760 / 91, -368640 / 91, 2334720 / 13, 163840 / 91, -303104 / 91, -81920 / 91, -8192 / 91, -245760 / 91, -40960 / 91, -32768 / 91, 8192 / 91, 32768 / 273, -73728 / 455, 49152 / 455, 139264 / 1365, 16384 / 273, 8192 / 273, 12288 / 13, 4096 / 13, 20480 / 91, 12288 / 91, 36864 / 455, 0]

/-- The constants of `ΔE₄`. -/
def dA8 : Fin 28 → ℚ := ![23708160 / 17, -1467648 / 17, -4354560 / 221, 1209600 / 221, 403200 / 13, -919296 / 221, 473088 / 221, 9357824 / 221, -808192 / 221, 75264 / 221, 19712 / 221, 50176 / 663, 238848 / 221, -31744 / 221, 59136 / 221, -18944 / 221, 14080 / 663, 66048 / 221, -14080 / 221, 2048 / 221, 32000 / 663, 89600 / 1989, -338688 / 221, -43008 / 221, -14080 / 221, 1536 / 221, 6912 / 221, 0]

/-- The constants of `ΔE₆`. -/
def dB8 : Fin 28 → ℚ := ![-309760, 30976, -107008 / 7, -2816 / 7, 34560 / 7, 2816 / 21, -2048 / 21, 33280 / 3, -93440 / 63, 42496 / 63, 13568 / 63, -1024 / 7, 1280 / 7, 5120 / 63, -4352 / 63, 512 / 21, -2816 / 63, -9728 / 35, 256 / 15, -2048 / 315, 4864 / 315, 9728 / 315, 768, 0, -1280 / 21, -512 / 63, 256 / 21, 0]

/-- The constants of `ΔE₈`. -/
def dC8 : Fin 28 → ℚ := ![221312 / 17, -31616 / 17, 12416 / 17, 3200 / 17, -18048 / 11, 85120 / 561, -55168 / 561, 1781888 / 561, -430720 / 1683, 352640 / 1683, -35456 / 1683, 7552 / 187, -5760 / 187, 182656 / 1683, -49792 / 1683, -3968 / 561, -6784 / 1683, 72576 / 935, 7808 / 2805, 16256 / 8415, -4736 / 1683, 33152 / 1683, -896 / 17, 128 / 17, 1408 / 51, -896 / 153, 896 / 255, 0]

/-- **Every degree-16 class value on every shell is round, plus `n⁴ τ(n)`, `n² a(n)`, `n b(n)` and `c(n)`**: `a`, `b`, `c` the coefficients of
`ΔE₄`, `ΔE₆`, `ΔE₈`. -/
theorem classVal16_closedC (n : ℕ) (c : Fin 28) :
    (classVal16 n c : ℂ) = (rnd8 c : ℂ) * (e8ShellDbl n).card * n ^ 8 + (ram8 c : ℂ) * n ^ 4 * RH.LeechLock.tau n +
      (dA8 c : ℂ) * n ^ 2 * HarmTheta.aDE n + (dB8 c : ℂ) * n * HarmTheta.bDE n + (dC8 c : ℂ) * HarmTheta.cDE n := by
  have eN : (8) * classVal16 n 0 + (448) * classVal16 n 1 + (1568) * classVal16 n 2 + (9408) * classVal16 n 3 + (3136) * classVal16 n 4 + (56448) * classVal16 n 5 + (94080) * classVal16 n 6 + (1960) * classVal16 n 7 + (94080) * classVal16 n 8 + (70560) * classVal16 n 9 + (705600) * classVal16 n 10 + (470400) * classVal16 n 11 + (94080) * classVal16 n 12 + (470400) * classVal16 n 13 + (1411200) * classVal16 n 14 + (3763200) * classVal16 n 15 + (1128960) * classVal16 n 16 + (176400) * classVal16 n 17 + (2822400) * classVal16 n 18 + (4233600) * classVal16 n 19 + (1128960) * classVal16 n 20 + (40320) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (0) * classVal16 n 27 = (e8ShellDbl n).card * (8 * n) ^ 8 := by
    have h := sum_peval16L n _ N16L_deg _ N16_coefs
    rw [relN16, sum_twentyeight] at h
    exact h.symm
  have eH4 : (2) * classVal16 n 0 + (72) * classVal16 n 1 + (152) * classVal16 n 2 + (792) * classVal16 n 3 + (184) * classVal16 n 4 + (1872) * classVal16 n 5 + (1920) * classVal16 n 6 + (90) * classVal16 n 7 + (720) * classVal16 n 8 + (-360) * classVal16 n 9 + (-12600) * classVal16 n 10 + (-14400) * classVal16 n 11 + (-1680) * classVal16 n 12 + (-14400) * classVal16 n 13 + (-61200) * classVal16 n 14 + (-211200) * classVal16 n 15 + (-77760) * classVal16 n 16 + (-9900) * classVal16 n 17 + (-194400) * classVal16 n 18 + (-345600) * classVal16 n 19 + (-106560) * classVal16 n 20 + (-4320) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (0) * classVal16 n 27 = (8 * n) ^ 6 * ∑ y ∈ e8ShellDbl n, peval RE4 y := by
    have h := sum_peval16L n _ H4_deg _ H4_coefs
    rw [relH4, sum_twentyeight] at h
    exact h.symm
  have eH8 : (2) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (-840) * classVal16 n 3 + (224) * classVal16 n 4 + (-1680) * classVal16 n 5 + (-8400) * classVal16 n 6 + (210) * classVal16 n 7 + (3360) * classVal16 n 8 + (1680) * classVal16 n 9 + (-12600) * classVal16 n 10 + (-25200) * classVal16 n 11 + (5040) * classVal16 n 12 + (8400) * classVal16 n 13 + (33600) * classVal16 n 14 + (0) * classVal16 n 15 + (-20160) * classVal16 n 16 + (6300) * classVal16 n 17 + (50400) * classVal16 n 18 + (25200) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (0) * classVal16 n 27 = (8 * n) ^ 4 * ∑ y ∈ e8ShellDbl n, peval PRe y := by
    have h := sum_peval16L n _ H8_deg _ H8_coefs
    rw [relH8, sum_twentyeight] at h
    exact h.symm
  have eH12 : (2) * classVal16 n 0 + (-104) * classVal16 n 1 + (740) * classVal16 n 2 + (-1500) * classVal16 n 3 + (0) * classVal16 n 4 + (9504) * classVal16 n 5 + (-3960) * classVal16 n 6 + (-858) * classVal16 n 7 + (-10296) * classVal16 n 8 + (5940) * classVal16 n 9 + (29700) * classVal16 n 10 + (0) * classVal16 n 11 + (-5544) * classVal16 n 12 + (-27720) * classVal16 n 13 + (0) * classVal16 n 14 + (0) * classVal16 n 15 + (0) * classVal16 n 16 + (0) * classVal16 n 17 + (0) * classVal16 n 18 + (0) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (0) * classVal16 n 27 = (8 * n) ^ 2 * ∑ y ∈ e8ShellDbl n, peval RE12 y := by
    have h := sum_peval16L n _ H12_deg _ H12_coefs
    rw [relH12, sum_twentyeight] at h
    exact h.symm
  have eH16 : (2) * classVal16 n 0 + (-240) * classVal16 n 1 + (3640) * classVal16 n 2 + (0) * classVal16 n 3 + (-16016) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (12870) * classVal16 n 7 + (0) * classVal16 n 8 + (0) * classVal16 n 9 + (0) * classVal16 n 10 + (0) * classVal16 n 11 + (0) * classVal16 n 12 + (0) * classVal16 n 13 + (0) * classVal16 n 14 + (0) * classVal16 n 15 + (0) * classVal16 n 16 + (0) * classVal16 n 17 + (0) * classVal16 n 18 + (0) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (0) * classVal16 n 27 = ∑ y ∈ e8ShellDbl n, peval RE16 y := by
    have h := sum_peval16L n _ RE16_deg _ RE16_coefs
    rw [sum_twentyeight] at h
    exact h.symm
  have eK : (-16380) * classVal16 n 0 + (1375920) * classVal16 n 1 + (-4575480) * classVal16 n 2 + (-22047480) * classVal16 n 3 + (-4084080) * classVal16 n 4 + (144864720) * classVal16 n 5 + (-176576400) * classVal16 n 6 + (1981980) * classVal16 n 7 + (144144000) * classVal16 n 8 + (117117000) * classVal16 n 9 + (-664864200) * classVal16 n 10 + (2789186400) * classVal16 n 11 + (-307747440) * classVal16 n 12 + (-2093691600) * classVal16 n 13 + (1412611200) * classVal16 n 14 + (-302702400) * classVal16 n 15 + (5448643200) * classVal16 n 16 + (1891890000) * classVal16 n 17 + (756756000) * classVal16 n 18 + (-22702680000) * classVal16 n 19 + (12713500800) * classVal16 n 20 + (2724321600) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (0) * classVal16 n 27 = 8 * n * ∑ y ∈ e8ShellDbl n, peval Q14 y := by
    have h := sum_peval16L n _ K14_deg _ K14_coefs
    rw [relK14, sum_twentyeight] at h
    exact h.symm
  have eV1 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (-48) * classVal16 n 3 + (0) * classVal16 n 4 + (-288) * classVal16 n 5 + (864) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (720) * classVal16 n 9 + (-1296) * classVal16 n 10 + (-2592) * classVal16 n 11 + (-480) * classVal16 n 12 + (1440) * classVal16 n 13 + (-1152) * classVal16 n 14 + (6912) * classVal16 n 15 + (-10368) * classVal16 n 16 + (-96) * classVal16 n 17 + (-10944) * classVal16 n 18 + (33696) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (768) * classVal16 n 22 + (-9216) * classVal16 n 23 + (6912) * classVal16 n 24 + (9216) * classVal16 n 25 + (8704) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 26 := by
    have h := sum_peval16L n _ V1_deg _ V1_coefs
    rw [relV1, sum_twentyeight] at h
    exact h.symm
  have eV2 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (-384) * classVal16 n 8 + (288) * classVal16 n 9 + (384) * classVal16 n 10 + (704) * classVal16 n 11 + (0) * classVal16 n 12 + (2304) * classVal16 n 13 + (-3456) * classVal16 n 14 + (-4608) * classVal16 n 15 + (-8448) * classVal16 n 16 + (1296) * classVal16 n 17 + (3456) * classVal16 n 18 + (8640) * classVal16 n 19 + (8448) * classVal16 n 20 + (7744) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (4096) * classVal16 n 24 + (-24576) * classVal16 n 25 + (36864) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 21 := by
    have h := sum_peval16L n _ V2_deg _ V2_coefs
    rw [relV2, sum_twentyeight] at h
    exact h.symm
  have eV3 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (16) * classVal16 n 3 + (0) * classVal16 n 4 + (-288) * classVal16 n 5 + (-288) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (720) * classVal16 n 9 + (1584) * classVal16 n 10 + (864) * classVal16 n 11 + (-480) * classVal16 n 12 + (-480) * classVal16 n 13 + (-1152) * classVal16 n 14 + (2304) * classVal16 n 15 + (3456) * classVal16 n 16 + (-96) * classVal16 n 17 + (-11328) * classVal16 n 18 + (-11232) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (-768) * classVal16 n 22 + (9216) * classVal16 n 23 + (-6912) * classVal16 n 24 + (-9216) * classVal16 n 25 + (-8704) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V3_deg _ V3_coefs
    rw [relV3, sum_twentyeight] at h
    exact h.symm
  have eV4 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (-48) * classVal16 n 3 + (0) * classVal16 n 4 + (864) * classVal16 n 5 + (-2592) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (8400) * classVal16 n 9 + (-32400) * classVal16 n 10 + (21600) * classVal16 n 11 + (7072) * classVal16 n 12 + (-21216) * classVal16 n 13 + (-36480) * classVal16 n 14 + (149760) * classVal16 n 15 + (-120960) * classVal16 n 16 + (16800) * classVal16 n 17 + (-72000) * classVal16 n 18 + (64800) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (-3840) * classVal16 n 22 + (-15360) * classVal16 n 23 + (-71424) * classVal16 n 24 + (138240) * classVal16 n 25 + (-64000) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V4_deg _ V4_coefs
    rw [relV4, sum_twentyeight] at h
    exact h.symm
  have eV5 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (-48) * classVal16 n 3 + (0) * classVal16 n 4 + (224) * classVal16 n 5 + (-672) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (720) * classVal16 n 9 + (-4880) * classVal16 n 10 + (8160) * classVal16 n 11 + (-992) * classVal16 n 12 + (2976) * classVal16 n 13 + (-3200) * classVal16 n 14 + (8960) * classVal16 n 15 + (1920) * classVal16 n 16 + (4000) * classVal16 n 17 + (-17600) * classVal16 n 18 + (16800) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (-1280) * classVal16 n 22 + (15360) * classVal16 n 23 + (4864) * classVal16 n 24 + (-15360) * classVal16 n 25 + (12800) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 24 := by
    have h := sum_peval16L n _ V5_deg _ V5_coefs
    rw [relV5, sum_twentyeight] at h
    exact h.symm
  have eV6 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (-48) * classVal16 n 3 + (0) * classVal16 n 4 + (-160) * classVal16 n 5 + (480) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (208) * classVal16 n 9 + (-656) * classVal16 n 10 + (96) * classVal16 n 11 + (-96) * classVal16 n 12 + (288) * classVal16 n 13 + (384) * classVal16 n 14 + (-1792) * classVal16 n 15 + (1920) * classVal16 n 16 + (416) * classVal16 n 17 + (6848) * classVal16 n 18 + (-24288) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (256) * classVal16 n 22 + (1024) * classVal16 n 23 + (-1792) * classVal16 n 24 + (-9216) * classVal16 n 25 + (-6656) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V6_deg _ V6_coefs
    rw [relV6, sum_twentyeight] at h
    exact h.symm
  have eV7 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (-256) * classVal16 n 8 + (160) * classVal16 n 9 + (0) * classVal16 n 10 + (64) * classVal16 n 11 + (0) * classVal16 n 12 + (768) * classVal16 n 13 + (-768) * classVal16 n 14 + (1536) * classVal16 n 15 + (2048) * classVal16 n 16 + (144) * classVal16 n 17 + (-1536) * classVal16 n 18 + (-4544) * classVal16 n 19 + (-7680) * classVal16 n 20 + (-6336) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (8192) * classVal16 n 25 + (-24576) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V7_deg _ V7_coefs
    rw [relV7, sum_twentyeight] at h
    exact h.symm
  have eV8 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (128) * classVal16 n 8 + (800) * classVal16 n 9 + (-1152) * classVal16 n 10 + (1216) * classVal16 n 11 + (0) * classVal16 n 12 + (-3840) * classVal16 n 13 + (-4992) * classVal16 n 14 + (19968) * classVal16 n 15 + (-3328) * classVal16 n 16 + (5904) * classVal16 n 17 + (-4224) * classVal16 n 18 + (6080) * classVal16 n 19 + (-19200) * classVal16 n 20 + (19008) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (-12288) * classVal16 n 24 + (40960) * classVal16 n 25 + (-12288) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 19 := by
    have h := sum_peval16L n _ V8_deg _ V8_coefs
    rw [relV8, sum_twentyeight] at h
    exact h.symm
  have eV9 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (144) * classVal16 n 3 + (0) * classVal16 n 4 + (-288) * classVal16 n 5 + (-2592) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (720) * classVal16 n 9 + (7344) * classVal16 n 10 + (7776) * classVal16 n 11 + (-480) * classVal16 n 12 + (-4320) * classVal16 n 13 + (-1152) * classVal16 n 14 + (-6912) * classVal16 n 15 + (31104) * classVal16 n 16 + (-96) * classVal16 n 17 + (-12096) * classVal16 n 18 + (-101088) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (2304) * classVal16 n 22 + (-27648) * classVal16 n 23 + (20736) * classVal16 n 24 + (27648) * classVal16 n 25 + (26112) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V9_deg _ V9_coefs
    rw [relV9, sum_twentyeight] at h
    exact h.symm
  have eV10 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (16) * classVal16 n 3 + (0) * classVal16 n 4 + (864) * classVal16 n 5 + (864) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (8400) * classVal16 n 9 + (1200) * classVal16 n 10 + (-7200) * classVal16 n 11 + (7072) * classVal16 n 12 + (7072) * classVal16 n 13 + (-36480) * classVal16 n 14 + (3840) * classVal16 n 15 + (40320) * classVal16 n 16 + (16800) * classVal16 n 17 + (-4800) * classVal16 n 18 + (-21600) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (3840) * classVal16 n 22 + (15360) * classVal16 n 23 + (71424) * classVal16 n 24 + (-138240) * classVal16 n 25 + (64000) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 13 := by
    have h := sum_peval16L n _ V10_deg _ V10_coefs
    rw [relV10, sum_twentyeight] at h
    exact h.symm
  have eV11 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (16) * classVal16 n 3 + (0) * classVal16 n 4 + (224) * classVal16 n 5 + (224) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (720) * classVal16 n 9 + (-2000) * classVal16 n 10 + (-2720) * classVal16 n 11 + (-992) * classVal16 n 12 + (-992) * classVal16 n 13 + (-3200) * classVal16 n 14 + (-3840) * classVal16 n 15 + (-640) * classVal16 n 16 + (4000) * classVal16 n 17 + (-1600) * classVal16 n 18 + (-5600) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (1280) * classVal16 n 22 + (-15360) * classVal16 n 23 + (-4864) * classVal16 n 24 + (15360) * classVal16 n 25 + (-12800) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V11_deg _ V11_coefs
    rw [relV11, sum_twentyeight] at h
    exact h.symm
  have eV12 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (-128) * classVal16 n 8 + (32) * classVal16 n 9 + (-384) * classVal16 n 10 + (-576) * classVal16 n 11 + (0) * classVal16 n 12 + (256) * classVal16 n 13 + (-128) * classVal16 n 14 + (1536) * classVal16 n 15 + (2304) * classVal16 n 16 + (16) * classVal16 n 17 + (-384) * classVal16 n 18 + (1728) * classVal16 n 19 + (6912) * classVal16 n 20 + (5184) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (16384) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 26 := by
    have h := sum_peval16L n _ V12_deg _ V12_coefs
    rw [relV12, sum_twentyeight] at h
    exact h.symm
  have eV13 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (-128) * classVal16 n 8 + (32) * classVal16 n 9 + (640) * classVal16 n 10 + (448) * classVal16 n 11 + (0) * classVal16 n 12 + (-768) * classVal16 n 13 + (1920) * classVal16 n 14 + (-4608) * classVal16 n 15 + (256) * classVal16 n 16 + (-1008) * classVal16 n 17 + (2688) * classVal16 n 18 + (3776) * classVal16 n 19 + (11008) * classVal16 n 20 + (2112) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (-4096) * classVal16 n 24 + (8192) * classVal16 n 25 + (12288) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 20 := by
    have h := sum_peval16L n _ V13_deg _ V13_coefs
    rw [relV13, sum_twentyeight] at h
    exact h.symm
  have eV14 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (256) * classVal16 n 8 + (672) * classVal16 n 9 + (-1536) * classVal16 n 10 + (576) * classVal16 n 11 + (0) * classVal16 n 12 + (-1280) * classVal16 n 13 + (-2304) * classVal16 n 14 + (1536) * classVal16 n 15 + (-9216) * classVal16 n 16 + (656) * classVal16 n 17 + (-9216) * classVal16 n 18 + (5184) * classVal16 n 19 + (13824) * classVal16 n 20 + (-15552) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (-24576) * classVal16 n 25 + (8192) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V14_deg _ V14_coefs
    rw [relV14, sum_twentyeight] at h
    exact h.symm
  have eV15 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (0) * classVal16 n 8 + (-96) * classVal16 n 9 + (-768) * classVal16 n 10 + (832) * classVal16 n 11 + (0) * classVal16 n 12 + (-2304) * classVal16 n 13 + (4608) * classVal16 n 14 + (13824) * classVal16 n 15 + (-1536) * classVal16 n 16 + (-2160) * classVal16 n 17 + (-11520) * classVal16 n 18 + (-12480) * classVal16 n 19 + (-15360) * classVal16 n 20 + (10560) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (8192) * classVal16 n 24 + (-24576) * classVal16 n 25 + (0) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V15_deg _ V15_coefs
    rw [relV15, sum_twentyeight] at h
    exact h.symm
  have eV16 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (1152) * classVal16 n 8 + (1824) * classVal16 n 9 + (20352) * classVal16 n 10 + (10432) * classVal16 n 11 + (0) * classVal16 n 12 + (-16128) * classVal16 n 13 + (-8064) * classVal16 n 14 + (-225792) * classVal16 n 15 + (-91392) * classVal16 n 16 + (15120) * classVal16 n 17 + (201600) * classVal16 n 18 + (369600) * classVal16 n 19 + (564480) * classVal16 n 20 + (221760) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (86016) * classVal16 n 24 + (172032) * classVal16 n 25 + (-1290240) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 11 := by
    have h := sum_peval16L n _ V16_deg _ V16_coefs
    rw [relV16, sum_twentyeight] at h
    exact h.symm
  have eV17 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (16) * classVal16 n 2 + (144) * classVal16 n 3 + (0) * classVal16 n 4 + (864) * classVal16 n 5 + (7776) * classVal16 n 6 + (0) * classVal16 n 7 + (0) * classVal16 n 8 + (8400) * classVal16 n 9 + (68400) * classVal16 n 10 + (-64800) * classVal16 n 11 + (7072) * classVal16 n 12 + (63648) * classVal16 n 13 + (-36480) * classVal16 n 14 + (-288000) * classVal16 n 15 + (362880) * classVal16 n 16 + (16800) * classVal16 n 17 + (129600) * classVal16 n 18 + (-194400) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (-11520) * classVal16 n 22 + (-46080) * classVal16 n 23 + (-214272) * classVal16 n 24 + (414720) * classVal16 n 25 + (-192000) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 12 := by
    have h := sum_peval16L n _ V17_deg _ V17_coefs
    rw [relV17, sum_twentyeight] at h
    exact h.symm
  have eV18 : (0) * classVal16 n 0 + (0) * classVal16 n 1 + (0) * classVal16 n 2 + (0) * classVal16 n 3 + (0) * classVal16 n 4 + (0) * classVal16 n 5 + (0) * classVal16 n 6 + (16) * classVal16 n 7 + (0) * classVal16 n 8 + (-96) * classVal16 n 9 + (256) * classVal16 n 10 + (-192) * classVal16 n 11 + (0) * classVal16 n 12 + (-256) * classVal16 n 13 + (512) * classVal16 n 14 + (-2560) * classVal16 n 15 + (-1536) * classVal16 n 16 + (-112) * classVal16 n 17 + (1792) * classVal16 n 18 + (-3264) * classVal16 n 19 + (-9216) * classVal16 n 20 + (-1728) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (-8192) * classVal16 n 25 + (-8192) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V18_deg _ V18_coefs
    rw [relV18, sum_twentyeight] at h
    exact h.symm
  have eV19 : (4) * classVal16 n 0 + (-96) * classVal16 n 1 + (336) * classVal16 n 2 + (480) * classVal16 n 3 + (-672) * classVal16 n 4 + (-1728) * classVal16 n 5 + (1344) * classVal16 n 6 + (420) * classVal16 n 7 + (960) * classVal16 n 8 + (432) * classVal16 n 9 + (-20448) * classVal16 n 10 + (0) * classVal16 n 11 + (192) * classVal16 n 12 + (15936) * classVal16 n 13 + (21312) * classVal16 n 14 + (0) * classVal16 n 15 + (0) * classVal16 n 16 + (14296) * classVal16 n 17 + (0) * classVal16 n 18 + (0) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 17 := by
    have h := sum_peval16L n _ V19_deg _ V19_coefs
    rw [relV19, sum_twentyeight] at h
    exact h.symm
  have eV20 : (4) * classVal16 n 0 + (-64) * classVal16 n 1 + (144) * classVal16 n 2 + (128) * classVal16 n 3 + (-192) * classVal16 n 4 + (0) * classVal16 n 5 + (192) * classVal16 n 6 + (100) * classVal16 n 7 + (-128) * classVal16 n 8 + (240) * classVal16 n 9 + (5760) * classVal16 n 10 + (0) * classVal16 n 11 + (-768) * classVal16 n 12 + (-6464) * classVal16 n 13 + (-21120) * classVal16 n 14 + (0) * classVal16 n 15 + (0) * classVal16 n 16 + (-10600) * classVal16 n 17 + (0) * classVal16 n 18 + (0) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (-32768) * classVal16 n 27 = 65536 * classVal16 n 27 := by
    have h := sum_peval16L n _ V20_deg _ V20_coefs
    rw [relV20, sum_twentyeight] at h
    exact h.symm
  have eV21 : (4) * classVal16 n 0 + (32) * classVal16 n 1 + (80) * classVal16 n 2 + (-928) * classVal16 n 3 + (-800) * classVal16 n 4 + (1088) * classVal16 n 5 + (-192) * classVal16 n 6 + (676) * classVal16 n 7 + (704) * classVal16 n 8 + (6320) * classVal16 n 9 + (16800) * classVal16 n 10 + (0) * classVal16 n 11 + (-5696) * classVal16 n 12 + (9280) * classVal16 n 13 + (-11200) * classVal16 n 14 + (0) * classVal16 n 15 + (0) * classVal16 n 16 + (16600) * classVal16 n 17 + (0) * classVal16 n 18 + (0) * classVal16 n 19 + (0) * classVal16 n 20 + (0) * classVal16 n 21 + (0) * classVal16 n 22 + (0) * classVal16 n 23 + (0) * classVal16 n 24 + (0) * classVal16 n 25 + (0) * classVal16 n 26 + (32768) * classVal16 n 27 = 65536 * classVal16 n 13 := by
    have h := sum_peval16L n _ V21_deg _ V21_coefs
    rw [relV21, sum_twentyeight] at h
    exact h.symm
  rw [sum_RE4, mul_zero] at eH4
  rw [classVal16_mixed] at eN
  have eNc := congrArg (Int.cast : ℤ → ℂ) eN
  push_cast at eNc
  rw [classVal16_mixed] at eH4
  have eH4c := congrArg (Int.cast : ℤ → ℂ) eH4
  push_cast at eH4c
  rw [classVal16_mixed] at eH8
  have eH8c := congrArg (Int.cast : ℤ → ℂ) eH8
  push_cast at eH8c
  rw [classVal16_mixed] at eH12
  have eH12c := congrArg (Int.cast : ℤ → ℂ) eH12
  push_cast at eH12c
  rw [classVal16_mixed] at eH16
  have eH16c := congrArg (Int.cast : ℤ → ℂ) eH16
  push_cast at eH16c
  rw [classVal16_mixed] at eK
  have eKc := congrArg (Int.cast : ℤ → ℂ) eK
  push_cast at eKc
  rw [classVal16_mixed] at eV1
  have eV1c := congrArg (Int.cast : ℤ → ℂ) eV1
  push_cast at eV1c
  rw [classVal16_mixed] at eV2
  have eV2c := congrArg (Int.cast : ℤ → ℂ) eV2
  push_cast at eV2c
  rw [classVal16_mixed] at eV3
  have eV3c := congrArg (Int.cast : ℤ → ℂ) eV3
  push_cast at eV3c
  rw [classVal16_mixed] at eV4
  have eV4c := congrArg (Int.cast : ℤ → ℂ) eV4
  push_cast at eV4c
  rw [classVal16_mixed] at eV5
  have eV5c := congrArg (Int.cast : ℤ → ℂ) eV5
  push_cast at eV5c
  rw [classVal16_mixed] at eV6
  have eV6c := congrArg (Int.cast : ℤ → ℂ) eV6
  push_cast at eV6c
  rw [classVal16_mixed] at eV7
  have eV7c := congrArg (Int.cast : ℤ → ℂ) eV7
  push_cast at eV7c
  rw [classVal16_mixed] at eV8
  have eV8c := congrArg (Int.cast : ℤ → ℂ) eV8
  push_cast at eV8c
  rw [classVal16_mixed] at eV9
  have eV9c := congrArg (Int.cast : ℤ → ℂ) eV9
  push_cast at eV9c
  rw [classVal16_mixed] at eV10
  have eV10c := congrArg (Int.cast : ℤ → ℂ) eV10
  push_cast at eV10c
  rw [classVal16_mixed] at eV11
  have eV11c := congrArg (Int.cast : ℤ → ℂ) eV11
  push_cast at eV11c
  rw [classVal16_mixed] at eV12
  have eV12c := congrArg (Int.cast : ℤ → ℂ) eV12
  push_cast at eV12c
  rw [classVal16_mixed] at eV13
  have eV13c := congrArg (Int.cast : ℤ → ℂ) eV13
  push_cast at eV13c
  rw [classVal16_mixed] at eV14
  have eV14c := congrArg (Int.cast : ℤ → ℂ) eV14
  push_cast at eV14c
  rw [classVal16_mixed] at eV15
  have eV15c := congrArg (Int.cast : ℤ → ℂ) eV15
  push_cast at eV15c
  rw [classVal16_mixed] at eV16
  have eV16c := congrArg (Int.cast : ℤ → ℂ) eV16
  push_cast at eV16c
  rw [classVal16_mixed] at eV17
  have eV17c := congrArg (Int.cast : ℤ → ℂ) eV17
  push_cast at eV17c
  rw [classVal16_mixed] at eV18
  have eV18c := congrArg (Int.cast : ℤ → ℂ) eV18
  push_cast at eV18c
  rw [classVal16_mixed] at eV19
  have eV19c := congrArg (Int.cast : ℤ → ℂ) eV19
  push_cast at eV19c
  rw [classVal16_mixed] at eV20
  have eV20c := congrArg (Int.cast : ℤ → ℂ) eV20
  push_cast at eV20c
  rw [classVal16_mixed] at eV21
  have eV21c := congrArg (Int.cast : ℤ → ℂ) eV21
  push_cast at eV21c
  have hTau : ∑ y ∈ e8ShellDbl n, ((peval PRe y : ℤ) : ℂ) = 30720 * RH.LeechLock.tau n := by
    have := relH n
    push_cast at this
    exact this
  have hA : ∑ y ∈ e8ShellDbl n, ((peval RE12 y : ℤ) : ℂ) = -860160 * HarmTheta.aDE n := by
    have := sum_RE12 n
    push_cast at this
    exact this
  have hC : ∑ y ∈ e8ShellDbl n, ((peval RE16 y : ℤ) : ℂ) = 70287360 * HarmTheta.cDE n := by
    have := sum_RE16 n
    push_cast at this
    exact this
  have hB : ∑ y ∈ e8ShellDbl n, ((peval Q14 y : ℤ) : ℂ) = -147603456000 * HarmTheta.bDE n := by
    have := sum_Q14 n
    push_cast at this
    exact this
  fin_cases c
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (39 / 32768 : ℂ) * eNc + (-120860387 / 4235714560 : ℂ) * eH4c + (-33 / 1024 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-441 / 17408 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (133 / 718080 : ℂ) * (eH16c + hC) + (-161041392977 / 50828574720 : ℂ) * eV1c + (-253893603391 / 542171463680 : ℂ) * eV2c + (379706434057 / 135542865920 : ℂ) * eV3c + (-6723918939 / 677714329600 : ℂ) * eV4c + (-601774858121 / 338857164800 : ℂ) * eV5c + (363830074221 / 135542865920 : ℂ) * eV6c + (-6251406059 / 2464415744 : ℂ) * eV7c + (-1279867659563 / 1084342927360 : ℂ) * eV8c + (-209938094063 / 406628597760 : ℂ) * eV9c + (-1687393171 / 3872653312 : ℂ) * eV10c + (926857505967 / 338857164800 : ℂ) * eV11c + (30401510617 / 3388571648 : ℂ) * eV12c + (668098303869 / 135542865920 : ℂ) * eV13c + (15413741845 / 3388571648 : ℂ) * eV14c + (-160779243019 / 135542865920 : ℂ) * eV15c + (-95329284671 / 1084342927360 : ℂ) * eV16c + (-7966342599 / 96816332800 : ℂ) * eV17c + (-237847097333 / 16942858240 : ℂ) * eV18c + (-105983051093 / 406628597760 : ℂ) * eV19c + (15574854279 / 33885716480 : ℂ) * eV20c + (12559063499 / 135542865920 : ℂ) * eV21c + (11 / 41932800 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (13 / 163840 : ℂ) * eNc + (222404157 / 42357145600 : ℂ) * eH4c + (273 / 174080 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-19 / 718080 : ℂ) * (eH16c + hC) + (-96726979 / 1985491200 : ℂ) * eV1c + (840025913229 / 5421714636800 : ℂ) * eV2c + (35112418249 / 1355428659200 : ℂ) * eV3c + (-33087917453 / 6777143296000 : ℂ) * eV4c + (-184633667557 / 3388571648000 : ℂ) * eV5c + (64610159367 / 1355428659200 : ℂ) * eV6c + (-93025582511 / 123220787200 : ℂ) * eV7c + (150672221173 / 2168685854720 : ℂ) * eV8c + (18219607289 / 4066285977600 : ℂ) * eV9c + (-2211813783 / 193632665600 : ℂ) * eV10c + (-60246024621 / 3388571648000 : ℂ) * eV11c + (30709791779 / 33885716480 : ℂ) * eV12c + (435259912209 / 1355428659200 : ℂ) * eV13c + (36039181529 / 338857164800 : ℂ) * eV14c + (-95697252423 / 1355428659200 : ℂ) * eV15c + (-68609765803 / 10843429273600 : ℂ) * eV16c + (-1085183103 / 968163328000 : ℂ) * eV17c + (-26816732387 / 33885716480 : ℂ) * eV18c + (-5966640571 / 4066285977600 : ℂ) * eV19c + (-2501258811 / 338857164800 : ℂ) * eV20c + (7029861541 / 1355428659200 : ℂ) * eV21c + (-11 / 419328000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (3 / 163840 : ℂ) * eNc + (3996367261 / 1927250124800 : ℂ) * eH4c + (165 / 93184 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (81 / 226304 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (97 / 9335040 : ℂ) * (eH16c + hC) + (1404451164293 / 23127001497600 : ℂ) * eV1c + (8868328567017 / 246688015974400 : ℂ) * eV2c + (-2027765075543 / 61672003993600 : ℂ) * eV3c + (238932300721 / 308360019968000 : ℂ) * eV4c + (4381874138399 / 154180009984000 : ℂ) * eV5c + (-2512955327919 / 61672003993600 : ℂ) * eV6c + (-231652045223 / 5606545817600 : ℂ) * eV7c + (1902757943113 / 98675206389760 : ℂ) * eV8c + (1364664999377 / 185016011980800 : ℂ) * eV9c + (61681576161 / 8810286284800 : ℂ) * eV10c + (-486505817781 / 11860000768000 : ℂ) * eV11c + (-25444995503 / 308360019968 : ℂ) * eV12c + (-3876448131243 / 61672003993600 : ℂ) * eV13c + (-447963163927 / 3854500249600 : ℂ) * eV14c + (1521950631021 / 61672003993600 : ℂ) * eV15c + (504070833561 / 493376031948800 : ℂ) * eV16c + (51536718521 / 44051431424000 : ℂ) * eV17c + (55649087159 / 308360019968 : ℂ) * eV18c + (738113227847 / 185016011980800 : ℂ) * eV19c + (-70975830213 / 15418000998400 : ℂ) * eV20c + (-91023770777 / 61672003993600 : ℂ) * eV21c + (19 / 1467648000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 163840 : ℂ) * eNc + (594320807 / 11563500748800 : ℂ) * eH4c + (-11 / 46592 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-45 / 452608 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (5 / 1867008 : ℂ) * (eH16c + hC) + (-1591890703 / 296500019200 : ℂ) * eV1c + (6785228450839 / 1480128095846400 : ℂ) * eV2c + (56091092461 / 9488000614400 : ℂ) * eV3c + (-71880598021 / 616720039936000 : ℂ) * eV4c + (-757648586549 / 308360019968000 : ℂ) * eV5c + (-5387854881 / 123344007987200 : ℂ) * eV6c + (-190633377807 / 11213091635200 : ℂ) * eV7c + (13703028601 / 15180800983040 : ℂ) * eV8c + (-219477879527 / 370032023961600 : ℂ) * eV9c + (-8228759351 / 17620572569600 : ℂ) * eV10c + (1658684334403 / 308360019968000 : ℂ) * eV11c + (13729988911 / 616720039936 : ℂ) * eV12c + (1333925236673 / 123344007987200 : ℂ) * eV13c + (97612218653 / 30836001996800 : ℂ) * eV14c + (180463737787 / 370032023961600 : ℂ) * eV15c + (-10568173873 / 2960256191692800 : ℂ) * eV16c + (-31131704413 / 264308588544000 : ℂ) * eV17c + (-81593025219 / 3083600199680 : ℂ) * eV18c + (-22239781747 / 370032023961600 : ℂ) * eV19c + (9138752893 / 30836001996800 : ℂ) * eV20c + (-13118280083 / 123344007987200 : ℂ) * eV21c + (1 / 2935296000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (3 / 360448 : ℂ) * eNc + (559560601 / 498817679360 : ℂ) * eH4c + (9 / 5824 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-15 / 26624 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-47 / 2013440 : ℂ) * (eH16c + hC) + (176974731 / 3897013120 : ℂ) * eV1c + (207782510953 / 63848662958080 : ℂ) * eV2c + (-750093865931 / 15962165739520 : ℂ) * eV3c + (121007249687 / 79810828697600 : ℂ) * eV4c + (1433383027743 / 39905414348800 : ℂ) * eV5c + (-369073057893 / 15962165739520 : ℂ) * eV6c + (35817355065 / 290221195264 : ℂ) * eV7c + (75525194229 / 127697325916160 : ℂ) * eV8c + (114868330743 / 15962165739520 : ℂ) * eV9c + (3220972369 / 456061878272 : ℂ) * eV10c + (-1295998006761 / 39905414348800 : ℂ) * eV11c + (-6956436285 / 30696472576 : ℂ) * eV12c + (-1521509737827 / 15962165739520 : ℂ) * eV13c + (-77998941519 / 798108286976 : ℂ) * eV14c + (66228622969 / 1227858903040 : ℂ) * eV15c + (361541796113 / 127697325916160 : ℂ) * eV16c + (15220883917 / 11401546956800 : ℂ) * eV17c + (423234820509 / 1995270717440 : ℂ) * eV18c + (35456338123 / 15962165739520 : ℂ) * eV19c + (-7305586527 / 3990541434880 : ℂ) * eV20c + (-23376511167 / 15962165739520 : ℂ) * eV21c + (-3 / 717516800 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (3 / 1802240 : ℂ) * eNc + (94043319 / 3261500211200 : ℂ) * eH4c + (-1 / 46592 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (171 / 2263040 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (133 / 61611264 : ℂ) * (eH16c + hC) + (-609544350463 / 381595524710400 : ℂ) * eV1c + (3219591302139 / 5427136351436800 : ℂ) * eV2c + (-1520475575123 / 4070352263577600 : ℂ) * eV3c + (-3005994791369 / 20351761317888000 : ℂ) * eV4c + (-10527015797161 / 10175880658944000 : ℂ) * eV5c + (295318783897 / 1356784087859200 : ℂ) * eV6c + (-2495076529163 / 370032023961600 : ℂ) * eV7c + (6521868315289 / 6512563621724160 : ℂ) * eV8c + (-1714327144003 / 12211056790732800 : ℂ) * eV9c + (-40468135793 / 193826298265600 : ℂ) * eV10c + (-161176278811 / 3391960219648000 : ℂ) * eV11c + (1165631008103 / 101758806589440 : ℂ) * eV12c + (6388494372919 / 1356784087859200 : ℂ) * eV13c + (5106431637497 / 1017588065894400 : ℂ) * eV14c + (-2134663106353 / 1356784087859200 : ℂ) * eV15c + (-1028383546733 / 10854272702873600 : ℂ) * eV16c + (-45135270619 / 2907394473984000 : ℂ) * eV17c + (-1132683319247 / 101758806589440 : ℂ) * eV18c + (-659697446383 / 12211056790732800 : ℂ) * eV19c + (-984804341 / 339196021964800 : ℂ) * eV20c + (43095303793 / 4070352263577600 : ℂ) * eV21c + (-1 / 8805888000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 1802240 : ℂ) * eNc + (-657756937 / 31799627059200 : ℂ) * eH4c + (-3 / 93184 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-11 / 282880 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-431 / 308056320 : ℂ) * (eH16c + hC) + (474930680423 / 763191049420800 : ℂ) * eV1c + (-572778693323 / 313104020275200 : ℂ) * eV2c + (-134416482749 / 1017588065894400 : ℂ) * eV3c + (182589899 / 1656230576000 : ℂ) * eV4c + (1581580533307 / 2543970164736000 : ℂ) * eV5c + (20781647543 / 169598010982400 : ℂ) * eV6c + (848481083951 / 92508005990400 : ℂ) * eV7c + (-2015647835347 / 1628140905431040 : ℂ) * eV8c + (-400858553789 / 3052764197683200 : ℂ) * eV9c + (19389778483 / 145369723699200 : ℂ) * eV10c + (343794093007 / 847990054912000 : ℂ) * eV11c + (-17597229311 / 1589981352960 : ℂ) * eV12c + (-1444670730493 / 339196021964800 : ℂ) * eV13c + (-1142969038513 / 508794032947200 : ℂ) * eV14c + (922632361033 / 1017588065894400 : ℂ) * eV15c + (512082350933 / 8140704527155200 : ℂ) * eV16c + (7585208203 / 726848618496000 : ℂ) * eV17c + (6074441141 / 635992541184 : ℂ) * eV18c + (13483615823 / 1526382098841600 : ℂ) * eV19c + (792352263 / 21199751372800 : ℂ) * eV20c + (-202990913 / 508794032947200 : ℂ) * eV21c + (1 / 12108096000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (7 / 1081344 : ℂ) * eNc + (1656957473 / 1817121546240 : ℂ) * eH4c + (19 / 13312 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-2611 / 3394560 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (13921 / 308056320 : ℂ) * (eH16c + hC) + (65285887999 / 1677342965760 : ℂ) * eV1c + (-146798652815 / 46518311583744 : ℂ) * eV2c + (-219762461519 / 4472914575360 : ℂ) * eV3c + (152942948563 / 96913149132800 : ℂ) * eV4c + (5221914678691 / 145369723699200 : ℂ) * eV5c + (-325192328597 / 19382629826560 : ℂ) * eV6c + (801297262877 / 5286171770880 : ℂ) * eV7c + (-115893562691 / 35783316602880 : ℂ) * eV8c + (1226870190373 / 174443668439040 : ℂ) * eV9c + (11070660017 / 1661368270848 : ℂ) * eV10c + (-1432874927479 / 48456574566400 : ℂ) * eV11c + (-1767491258383 / 7268486184960 : ℂ) * eV12c + (-370674884465 / 3876525965312 : ℂ) * eV13c + (-635796557791 / 7268486184960 : ℂ) * eV14c + (3431380826297 / 58147889479680 : ℂ) * eV15c + (291207611953 / 93036623167488 : ℂ) * eV16c + (54921158509 / 41534206771200 : ℂ) * eV17c + (291252029771 / 1453697236992 : ℂ) * eV18c + (287668228663 / 174443668439040 : ℂ) * eV19c + (-5743700511 / 4845657456640 : ℂ) * eV20c + (-76913893417 / 58147889479680 : ℂ) * eV21c + (-1 / 106444800 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 1081344 : ℂ) * eNc + (2326009997 / 76319104942080 : ℂ) * eH4c + (1 / 69888 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (451 / 6789120 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-673 / 184833792 : ℂ) * (eH16c + hC) + (64526286157 / 114478657413120 : ℂ) * eV1c + (13777203567581 / 9768845432586240 : ℂ) * eV2c + (984889469689 / 2442211358146560 : ℂ) * eV3c + (-2134840822733 / 12211056790732800 : ℂ) * eV4c + (-6316135885237 / 6105528395366400 : ℂ) * eV5c + (-1409773441331 / 814070452715520 : ℂ) * eV6c + (-251078261149 / 20183564943360 : ℂ) * eV7c + (38494558477337 / 19537690865172480 : ℂ) * eV8c + (-195353015191 / 7326634074439680 : ℂ) * eV9c + (-11165545357 / 116295778959360 : ℂ) * eV10c + (-734512590549 / 678392043929600 : ℂ) * eV11c + (4101241958383 / 305276419768320 : ℂ) * eV12c + (3045305744587 / 814070452715520 : ℂ) * eV13c + (334991927917 / 122110567907328 : ℂ) * eV14c + (-8982277344631 / 2442211358146560 : ℂ) * eV15c + (-3645605947163 / 19537690865172480 : ℂ) * eV16c + (-21300708623 / 1744436684390400 : ℂ) * eV17c + (-1280094405631 / 305276419768320 : ℂ) * eV18c + (904814786789 / 7326634074439680 : ℂ) * eV19c + (-40536684457 / 203517613178880 : ℂ) * eV20c + (61519702597 / 2442211358146560 : ℂ) * eV21c + (73 / 58118860800 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 1802240 : ℂ) * eNc + (-7545396277 / 190797762355200 : ℂ) * eH4c + (-37 / 1397760 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-7 / 1131520 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (551 / 184833792 : ℂ) * (eH16c + hC) + (-4324247021641 / 2289573148262400 : ℂ) * eV1c + (-20457065117809 / 24422113581465600 : ℂ) * eV2c + (6125964840991 / 6105528395366400 : ℂ) * eV3c + (465245877823 / 30527641976832000 : ℂ) * eV4c + (-12079142918263 / 15263820988416000 : ℂ) * eV5c + (4184455227301 / 2035176131788800 : ℂ) * eV6c + (57342148301 / 50458912358400 : ℂ) * eV7c + (-7151469598577 / 9768845432586240 : ℂ) * eV8c + (-2540174031049 / 18316585186099200 : ℂ) * eV9c + (-18594909393 / 96913149132800 : ℂ) * eV10c + (2024117052929 / 1695980109824000 : ℂ) * eV11c + (373410961787 / 152638209884160 : ℂ) * eV12c + (5239976211937 / 2035176131788800 : ℂ) * eV13c + (698840046217 / 190797762355200 : ℂ) * eV14c + (-849509096437 / 6105528395366400 : ℂ) * eV15c + (143616097663 / 48844227162931200 : ℂ) * eV16c + (-101818433777 / 4361091710976000 : ℂ) * eV17c + (-1212758499203 / 152638209884160 : ℂ) * eV18c + (-2612936257639 / 18316585186099200 : ℂ) * eV19c + (83739522887 / 508794032947200 : ℂ) * eV20c + (56367583609 / 6105528395366400 : ℂ) * eV21c + (-83 / 145297152000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 5406720 : ℂ) * eNc + (-2891955217 / 381595524710400 : ℂ) * eH4c + (-1 / 139776 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-11 / 6789120 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-277 / 924168960 : ℂ) * (eH16c + hC) + (-8674802779 / 1144786574131200 : ℂ) * eV1c + (-15740114193889 / 48844227162931200 : ℂ) * eV2c + (679566407491 / 12211056790732800 : ℂ) * eV3c + (401056485673 / 61055283953664000 : ℂ) * eV4c + (1461133203737 / 30527641976832000 : ℂ) * eV5c + (14210355751 / 4070352263577600 : ℂ) * eV6c + (106345442407 / 85392005529600 : ℂ) * eV7c + (-2801026579913 / 19537690865172480 : ℂ) * eV8c + (449207158451 / 36633170372198400 : ℂ) * eV9c + (1862914241 / 581478894796800 : ℂ) * eV10c + (216163213529 / 3391960219648000 : ℂ) * eV11c + (-419352796903 / 305276419768320 : ℂ) * eV12c + (-2146063263623 / 4070352263577600 : ℂ) * eV13c + (-186432579409 / 3052764197683200 : ℂ) * eV14c + (260850851363 / 12211056790732800 : ℂ) * eV15c + (730518696343 / 97688454325862400 : ℂ) * eV16c + (-9106673077 / 8722183421952000 : ℂ) * eV17c + (379833400831 / 305276419768320 : ℂ) * eV18c + (-224083631089 / 36633170372198400 : ℂ) * eV19c + (1909299559 / 339196021964800 : ℂ) * eV20c + (93997254319 / 12211056790732800 : ℂ) * eV21c + (-53 / 290594304000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 16220160 : ℂ) * eNc + (28068881 / 5962430073600 : ℂ) * eH4c + (-1 / 1397760 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-7 / 5091840 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (59 / 102685440 : ℂ) * (eH16c + hC) + (75027463967 / 763191049420800 : ℂ) * eV1c + (740868320551 / 6105528395366400 : ℂ) * eV2c + (-30599188793 / 190797762355200 : ℂ) * eV3c + (32451006761 / 15263820988416000 : ℂ) * eV4c + (28588120963 / 423995027456000 : ℂ) * eV5c + (83322390457 / 1017588065894400 : ℂ) * eV6c + (-4594119119 / 23127001497600 : ℂ) * eV7c + (19023290999 / 814070452715520 : ℂ) * eV8c + (7715812609 / 190797762355200 : ℂ) * eV9c + (101389931 / 27256823193600 : ℂ) * eV10c + (-102124803779 / 635992541184000 : ℂ) * eV11c + (601950457 / 8479900549120 : ℂ) * eV12c + (28203673369 / 169598010982400 : ℂ) * eV13c + (-19122812987 / 508794032947200 : ℂ) * eV14c + (197315028973 / 1526382098841600 : ℂ) * eV15c + (29914207051 / 4070352263577600 : ℂ) * eV16c + (53397691 / 22714019328000 : ℂ) * eV17c + (-3394178213 / 8479900549120 : ℂ) * eV18c + (-20801618141 / 3052764197683200 : ℂ) * eV19c + (3645063329 / 254397016473600 : ℂ) * eV20c + (-8879703389 / 1017588065894400 : ℂ) * eV21c + (1 / 8072064000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 2523136 : ℂ) * eNc + (-148492801 / 3634243092480 : ℂ) * eH4c + (-1 / 46592 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-311 / 15841280 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-3 / 6845696 : ℂ) * (eH16c + hC) + (-2026005799 / 3634243092480 : ℂ) * eV1c + (-25576387675 / 13290946166784 : ℂ) * eV2c + (35389575761 / 38765259653120 : ℂ) * eV3c + (18238246083 / 193826298265600 : ℂ) * eV4c + (-2039688699 / 13844735590400 : ℂ) * eV5c + (17984172903 / 38765259653120 : ℂ) * eV6c + (4448882213 / 704822902784 : ℂ) * eV7c + (-401520409151 / 310122077224960 : ℂ) * eV8c + (-6681322773 / 38765259653120 : ℂ) * eV9c + (-448763241 / 38765259653120 : ℂ) * eV10c + (7791429847 / 7454857625600 : ℂ) * eV11c + (-27247343569 / 4845657456640 : ℂ) * eV12c + (-2411506973 / 1107578847232 : ℂ) * eV13c + (-1025002107 / 9691314913280 : ℂ) * eV14c + (-53355169709 / 116295778959360 : ℂ) * eV15c + (-2859554041 / 930366231674880 : ℂ) * eV16c + (-14487337987 / 581478894796800 : ℂ) * eV17c + (24535249913 / 4845657456640 : ℂ) * eV18c + (-5527512779 / 116295778959360 : ℂ) * eV19c + (94115123 / 1384473559040 : ℂ) * eV20c + (748958741 / 38765259653120 : ℂ) * eV21c + (-1 / 6457651200 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 7569408 : ℂ) * eNc + (-41107327 / 9539888117760 : ℂ) * eH4c + (-1 / 279552 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (31 / 11880960 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (1427 / 924168960 : ℂ) * (eH16c + hC) + (-222604629547 / 457914629652480 : ℂ) * eV1c + (-145654507 / 30527641976832 : ℂ) * eV2c + (79702412233 / 305276419768320 : ℂ) * eV3c + (-43419021817 / 3052764197683200 : ℂ) * eV4c + (-111425906087 / 381595524710400 : ℂ) * eV5c + (101884609691 / 203517613178880 : ℂ) * eV6c + (-25302456953 / 27752401797120 : ℂ) * eV7c + (-52254031409 / 1221105679073280 : ℂ) * eV8c + (-40599473347 / 915829259304960 : ℂ) * eV9c + (-212274493 / 2907394473984 : ℂ) * eV10c + (20022849527 / 84799005491200 : ℂ) * eV11c + (157360363079 / 76319104942080 : ℂ) * eV12c + (11223628849 / 10175880658944 : ℂ) * eV13c + (26440057019 / 23482801520640 : ℂ) * eV14c + (-35543890199 / 152638209884160 : ℂ) * eV15c + (-3645186827 / 244221135814656 : ℂ) * eV16c + (-1847252051 / 218054585548800 : ℂ) * eV17c + (-45807555091 / 15263820988416 : ℂ) * eV18c + (-87664773689 / 1831658518609920 : ℂ) * eV19c + (2745762163 / 50879403294720 : ℂ) * eV20c + (-2921403769 / 610552839536640 : ℂ) * eV21c + (-1 / 14529715200 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 12615680 : ℂ) * eNc + (-3263057627 / 381595524710400 : ℂ) * eH4c + (-1 / 349440 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-11 / 2263040 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-389 / 924168960 : ℂ) * (eH16c + hC) + (-31409576467 / 572393287065600 : ℂ) * eV1c + (-14473525768619 / 48844227162931200 : ℂ) * eV2c + (2141611746161 / 12211056790732800 : ℂ) * eV3c + (727826476283 / 61055283953664000 : ℂ) * eV4c + (751191835027 / 30527641976832000 : ℂ) * eV5c + (15394012421 / 4070352263577600 : ℂ) * eV6c + (115186044317 / 85392005529600 : ℂ) * eV7c + (-4347638074243 / 19537690865172480 : ℂ) * eV8c + (-1361793262079 / 36633170372198400 : ℂ) * eV9c + (102723497 / 193826298265600 : ℂ) * eV10c + (779045088259 / 3391960219648000 : ℂ) * eV11c + (-436578459749 / 305276419768320 : ℂ) * eV12c + (-1940572156333 / 4070352263577600 : ℂ) * eV13c + (-558538879919 / 3052764197683200 : ℂ) * eV14c + (1204580029153 / 12211056790732800 : ℂ) * eV15c + (812778995933 / 97688454325862400 : ℂ) * eV16c + (-32384502967 / 8722183421952000 : ℂ) * eV17c + (328523363717 / 305276419768320 : ℂ) * eV18c + (9604006381 / 36633170372198400 : ℂ) * eV19c + (3635833807 / 1017588065894400 : ℂ) * eV20c + (56086524749 / 12211056790732800 : ℂ) * eV21c + (17 / 290594304000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 37847040 : ℂ) * eNc + (76700881 / 63599254118400 : ℂ) * eH4c + (1 / 1397760 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (37 / 23761920 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-31 / 308056320 : ℂ) * (eH16c + hC) + (18521453323 / 763191049420800 : ℂ) * eV1c + (248448660839 / 2713568175718400 : ℂ) * eV2c + (-64845457723 / 2035176131788800 : ℂ) * eV3c + (-13842403173 / 3391960219648000 : ℂ) * eV4c + (-20999154461 / 5087940329472000 : ℂ) * eV5c + (-27593503453 / 678392043929600 : ℂ) * eV6c + (-67701052843 / 185016011980800 : ℂ) * eV7c + (251078050229 / 3256281810862080 : ℂ) * eV8c + (14254450999 / 2035176131788800 : ℂ) * eV9c + (44068007 / 96913149132800 : ℂ) * eV10c + (-85499394611 / 1695980109824000 : ℂ) * eV11c + (18526753001 / 50879403294720 : ℂ) * eV12c + (57011820219 / 678392043929600 : ℂ) * eV13c + (963901 / 1630750105600 : ℂ) * eV14c + (-10483012733 / 678392043929600 : ℂ) * eV15c + (-47723225339 / 16281409054310400 : ℂ) * eV16c + (2651549543 / 4361091710976000 : ℂ) * eV17c + (-1913009489 / 10175880658944 : ℂ) * eV18c + (25259670067 / 6105528395366400 : ℂ) * eV19c + (-1158090211 / 169598010982400 : ℂ) * eV20c + (1760242643 / 2035176131788800 : ℂ) * eV21c + (-1 / 48432384000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 113541120 : ℂ) * eNc + (-1425247 / 6057071820800 : ℂ) * eH4c + (1 / 1048320 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-11 / 28514304 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-53 / 924168960 : ℂ) * (eH16c + hC) + (2355665717 / 81770469580800 : ℂ) * eV1c + (-55033073917 / 2325915579187200 : ℂ) * eV2c + (21154197989 / 1744436684390400 : ℂ) * eV3c + (15616352567 / 8722183421952000 : ℂ) * eV4c + (26847773023 / 4361091710976000 : ℂ) * eV5c + (-22470986071 / 581478894796800 : ℂ) * eV6c + (10892301389 / 158585153126400 : ℂ) * eV7c + (-67473706831 / 2791098695024640 : ℂ) * eV8c + (-12203622971 / 5233310053171200 : ℂ) * eV9c + (3570364753 / 581478894796800 : ℂ) * eV10c + (167022391 / 484565745664000 : ℂ) * eV11c + (-665648029 / 8722183421952 : ℂ) * eV12c + (-1229390263 / 14909715251200 : ℂ) * eV13c + (-5187153233 / 62301310156800 : ℂ) * eV14c + (-18349473161 / 581478894796800 : ℂ) * eV15c + (-2800484011 / 1073499498086400 : ℂ) * eV16c + (5156044219 / 8722183421952000 : ℂ) * eV17c + (9856133753 / 43610917109760 : ℂ) * eV18c + (1698481567 / 747615721881600 : ℂ) * eV19c + (-299580637 / 145369723699200 : ℂ) * eV20c + (-28366243 / 134187437260800 : ℂ) * eV21c + (1 / 26417664000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (3 / 63078400 : ℂ) * eNc + (-208563689 / 24461251584000 : ℂ) * eH4c + (-3 / 2329600 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-43 / 7920640 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (189 / 171142400 : ℂ) * (eH16c + hC) + (-81802496579 / 423995027456000 : ℂ) * eV1c + (-6865714880329 / 40703522635776000 : ℂ) * eV2c + (1302511822837 / 3391960219648000 : ℂ) * eV3c + (142543690761 / 16959801098240000 : ℂ) * eV4c + (-1059390830341 / 8479900549120000 : ℂ) * eV5c + (531604123521 / 3391960219648000 : ℂ) * eV6c + (141475423797 / 308360019968000 : ℂ) * eV7c + (-228713745527 / 1085427270287360 : ℂ) * eV8c + (-263839749281 / 3391960219648000 : ℂ) * eV9c + (-12486813459 / 484565745664000 : ℂ) * eV10c + (3063285734627 / 8479900549120000 : ℂ) * eV11c + (-617240747 / 3391960219648 : ℂ) * eV12c + (362510997097 / 3391960219648000 : ℂ) * eV13c + (59479296131 / 423995027456000 : ℂ) * eV14c + (-534173907517 / 10175880658944000 : ℂ) * eV15c + (-213341411177 / 81407045271552000 : ℂ) * eV16c + (-57482969617 / 7268486184960000 : ℂ) * eV17c + (-25462145733 / 84799005491200 : ℂ) * eV18c + (-371205859273 / 10175880658944000 : ℂ) * eV19c + (43761272627 / 847990054912000 : ℂ) * eV20c + (-24384263977 / 3391960219648000 : ℂ) * eV21c + (19 / 80720640000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 63078400 : ℂ) * eNc + (1031805557 / 635992541184000 : ℂ) * eH4c + (1 / 1164800 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (11 / 9504768 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (61 / 1540281600 : ℂ) * (eH16c + hC) + (-19270818761 / 1907977623552000 : ℂ) * eV1c + (9378337877669 / 81407045271552000 : ℂ) * eV2c + (-905060256431 / 20351761317888000 : ℂ) * eV3c + (-298526277293 / 101758806589440000 : ℂ) * eV4c + (-631619678717 / 50879403294720000 : ℂ) * eV5c + (176749478109 / 6783920439296000 : ℂ) * eV6c + (-836655828871 / 1850160119808000 : ℂ) * eV7c + (2212603975277 / 32562818108620800 : ℂ) * eV8c + (555501057409 / 61055283953664000 : ℂ) * eV9c + (-5723762383 / 2907394473984000 : ℂ) * eV10c + (-838042849767 / 16959801098240000 : ℂ) * eV11c + (47434224983 / 101758806589440 : ℂ) * eV12c + (1232097726883 / 6783920439296000 : ℂ) * eV13c + (5536709931 / 130460008448000 : ℂ) * eV14c + (-161796480943 / 20351761317888000 : ℂ) * eV15c + (-145542291443 / 162814090543104000 : ℂ) * eV16c + (4364191619 / 4845657456640000 : ℂ) * eV17c + (-202853156059 / 508794032947200 : ℂ) * eV18c + (85353978949 / 61055283953664000 : ℂ) * eV19c + (-14126155691 / 5087940329472000 : ℂ) * eV20c + (-11221254619 / 20351761317888000 : ℂ) * eV21c + (-1 / 69189120000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 189235200 : ℂ) * eNc + (302658373 / 476994405888000 : ℂ) * eH4c + (17 / 20966400 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-1 / 5940480 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (127 / 4620844800 : ℂ) * (eH16c + hC) + (330482523533 / 11447865741312000 : ℂ) * eV1c + (91647237487 / 4696560304128000 : ℂ) * eV2c + (-35766989031 / 1695980109824000 : ℂ) * eV3c + (1011221411 / 9539888117760000 : ℂ) * eV4c + (599060679697 / 38159552471040000 : ℂ) * eV5c + (-19710704549 / 847990054912000 : ℂ) * eV6c + (-32276393899 / 1387620089856000 : ℂ) * eV7c + (23088009883 / 4884422716293120 : ℂ) * eV8c + (140443988281 / 45791462965248000 : ℂ) * eV9c + (7414017353 / 2180545855488000 : ℂ) * eV10c + (-251808233903 / 12719850823680000 : ℂ) * eV11c + (-545398429 / 19079776235520 : ℂ) * eV12c + (-63979349783 / 5087940329472000 : ℂ) * eV13c + (-358359113383 / 7631910494208000 : ℂ) * eV14c + (271263408763 / 15263820988416000 : ℂ) * eV15c + (107914343903 / 122110567907328000 : ℂ) * eV16c + (6339838513 / 10902729277440000 : ℂ) * eV17c + (26359903 / 745303759200 : ℂ) * eV18c + (22005905483 / 22895731482624000 : ℂ) * eV19c + (-63744133 / 79499067648000 : ℂ) * eV20c + (-6102287333 / 7631910494208000 : ℂ) * eV21c + (1 / 181621440000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 567705600 : ℂ) * eNc + (63682123 / 635992541184000 : ℂ) * eH4c + (1 / 2096640 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-25 / 28514304 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-37 / 924168960 : ℂ) * (eH16c + hC) + (158366052223 / 5723932870656000 : ℂ) * eV1c + (-5967110745247 / 244221135814656000 : ℂ) * eV2c + (-1946349226067 / 61055283953664000 : ℂ) * eV3c + (716932759799 / 305276419768320000 : ℂ) * eV4c + (5061194277031 / 152638209884160000 : ℂ) * eV5c + (-243671145287 / 20351761317888000 : ℂ) * eV6c + (92617908041 / 426960027648000 : ℂ) * eV7c + (-1747987426327 / 97688454325862400 : ℂ) * eV8c + (890464196813 / 183165851860992000 : ℂ) * eV9c + (50060995069 / 8722183421952000 : ℂ) * eV10c + (-191986965873 / 16959801098240000 : ℂ) * eV11c + (-31171582223 / 101758806589440 : ℂ) * eV12c + (-2701578023129 / 20351761317888000 : ℂ) * eV13c + (-1337754860707 / 15263820988416000 : ℂ) * eV14c + (3138875106749 / 61055283953664000 : ℂ) * eV15c + (177410188481 / 54271363514368000 : ℂ) * eV16c + (113075846047 / 130832751329280000 : ℂ) * eV17c + (374506196081 / 1526382098841600 : ℂ) * eV18c + (357679975993 / 183165851860992000 : ℂ) * eV19c + (-2747982063 / 1695980109824000 : ℂ) * eV20c + (-13413448423 / 61055283953664000 : ℂ) * eV21c + (-19 / 1452971520000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1 / 1703116800 : ℂ) * eNc + (114046057 / 2861966435328000 : ℂ) * eH4c + (1 / 4193280 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-5 / 6110208 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (259 / 924168960 : ℂ) * (eH16c + hC) + (-140391293311 / 3815955247104000 : ℂ) * eV1c + (-5916906481691 / 366331703721984000 : ℂ) * eV2c + (-912700637851 / 91582925930496000 : ℂ) * eV3c + (593196233197 / 457914629652480000 : ℂ) * eV4c + (-89777956319 / 76319104942080000 : ℂ) * eV5c + (2182596192239 / 30527641976832000 : ℂ) * eV6c + (108815376583 / 2775240179712000 : ℂ) * eV7c + (-1022133435497 / 48844227162931200 : ℂ) * eV8c + (123503525263 / 91582925930496000 : ℂ) * eV9c + (-39439658243 / 13083275132928000 : ℂ) * eV10c + (953311956593 / 76319104942080000 : ℂ) * eV11c + (-4093357 / 1304600084480 : ℂ) * eV12c + (562479263321 / 10175880658944000 : ℂ) * eV13c + (101160514867 / 1907977623552000 : ℂ) * eV14c + (380610239869 / 7044840456192000 : ℂ) * eV15c + (591203774279 / 244221135814656000 : ℂ) * eV16c + (9952948597 / 65416375664640000 : ℂ) * eV17c + (-177056533939 / 763191049420800 : ℂ) * eV18c + (-197970528269 / 30527641976832000 : ℂ) * eV19c + (21617283511 / 2543970164736000 : ℂ) * eV20c + (-60777764423 / 30527641976832000 : ℂ) * eV21c + (-19 / 726485760000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (49314449 / 1651928678400 : ℂ) * eH4c + (1 / 133120 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (63 / 2263040 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-7 / 9335040 : ℂ) * (eH16c + hC) + (11834507 / 127071436800 : ℂ) * eV1c + (348033487393 / 211446870835200 : ℂ) * eV2c + (-1464147453 / 1355428659200 : ℂ) * eV3c + (-18029022217 / 88102862848000 : ℂ) * eV4c + (4054109777 / 44051431424000 : ℂ) * eV5c + (-1646705937 / 17620572569600 : ℂ) * eV6c + (-106819665299 / 17620572569600 : ℂ) * eV7c + (3421552479 / 2168685854720 : ℂ) * eV8c + (4005483457 / 17620572569600 : ℂ) * eV9c + (-68799517 / 2517224652800 : ℂ) * eV10c + (-36379223369 / 44051431424000 : ℂ) * eV11c + (3084063369 / 440514314240 : ℂ) * eV12c + (52524365351 / 17620572569600 : ℂ) * eV13c + (669781261 / 400467558400 : ℂ) * eV14c + (-4639438211 / 52861717708800 : ℂ) * eV15c + (-1208715271 / 422893741670400 : ℂ) * eV16c + (-305064751 / 37758369792000 : ℂ) * eV17c + (-3468879691 / 440514314240 : ℂ) * eV18c + (862906477 / 17620572569600 : ℂ) * eV19c + (-36899699 / 400467558400 : ℂ) * eV20c + (145896999 / 17620572569600 : ℂ) * eV21c + (-1 / 1537536000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (82541 / 16519286784 : ℂ) * eH4c + (1 / 399360 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (1 / 282880 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (1 / 9335040 : ℂ) * (eH16c + hC) + (933697 / 132154294272 : ℂ) * eV1c + (2368245227 / 10572343541760 : ℂ) * eV2c + (-12843693 / 176205725696 : ℂ) * eV3c + (-7442373 / 352411451392 : ℂ) * eV4c + (-269769 / 27532144640 : ℂ) * eV5c + (-10620947 / 352411451392 : ℂ) * eV6c + (-65362881 / 80093511680 : ℂ) * eV7c + (1326884109 / 7048229027840 : ℂ) * eV8c + (1107121 / 132154294272 : ℂ) * eV9c + (-813 / 245822720 : ℂ) * eV10c + (-107202903 / 881028628480 : ℂ) * eV11c + (101606941 / 110128578560 : ℂ) * eV12c + (348782289 / 881028628480 : ℂ) * eV13c + (75568079 / 440514314240 : ℂ) * eV14c + (-47914453 / 2643085885440 : ℂ) * eV15c + (-5254993 / 4228937416704 : ℂ) * eV16c + (-14917 / 94395924480 : ℂ) * eV17c + (-221023769 / 220257157120 : ℂ) * eV18c + (2229949 / 528617177088 : ℂ) * eV19c + (-344999 / 44051431424 : ℂ) * eV20c + (-1725183 / 881028628480 : ℂ) * eV21c
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1747533 / 770900049920 : ℂ) * eH4c + (1 / 559104 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (11 / 9504768 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (1 / 2545920 : ℂ) * (eH16c + hC) + (-146561999 / 6938100449280 : ℂ) * eV1c + (9878100989 / 98675206389760 : ℂ) * eV2c + (-3457399 / 6727854981120 : ℂ) * eV3c + (-1602203797 / 370032023961600 : ℂ) * eV4c + (-8184177083 / 185016011980800 : ℂ) * eV5c + (905792561 / 24668801597440 : ℂ) * eV6c + (-6454498483 / 14801280958464 : ℂ) * eV7c + (26968034011 / 592051238338560 : ℂ) * eV8c + (-172625249 / 222019214376960 : ℂ) * eV9c + (-672601 / 100688986112 : ℂ) * eV10c + (-1879098103 / 61672003993600 : ℂ) * eV11c + (7015811 / 12938182656 : ℂ) * eV12c + (6403117249 / 24668801597440 : ℂ) * eV13c + (463946215 / 3700320239616 : ℂ) * eV14c + (-926393 / 172509102080 : ℂ) * eV15c + (-403722251 / 197350412779520 : ℂ) * eV16c + (1723223 / 52861717708800 : ℂ) * eV17c + (-6032208059 / 9250800599040 : ℂ) * eV18c + (-1304732189 / 222019214376960 : ℂ) * eV19c + (132767627 / 18501601198080 : ℂ) * eV20c + (-26176343 / 6727854981120 : ℂ) * eV21c + (1 / 19372953600 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (1354153 / 1334250086400 : ℂ) * eH4c + (1 / 931840 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-1 / 7920640 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (-7 / 84015360 : ℂ) * (eH16c + hC) + (10471292947 / 208143013478400 : ℂ) * eV1c + (13048691713 / 2220192143769600 : ℂ) * eV2c + (-22241695447 / 555048035942400 : ℂ) * eV3c + (310648567 / 1387620089856000 : ℂ) * eV4c + (40796032021 / 1387620089856000 : ℂ) * eV5c + (-2160995173 / 46254002995200 : ℂ) * eV6c + (53422054963 / 555048035942400 : ℂ) * eV7c + (1197840571 / 80734259773440 : ℂ) * eV8c + (9447721183 / 1665144107827200 : ℂ) * eV9c + (166032733 / 26430858854400 : ℂ) * eV10c + (-61393011 / 1752045568000 : ℂ) * eV11c + (-2657702777 / 13876200898560 : ℂ) * eV12c + (-15814773409 / 185016011980800 : ℂ) * eV13c + (-6519907531 / 69381004492800 : ℂ) * eV14c + (13430526469 / 555048035942400 : ℂ) * eV15c + (9017348009 / 4440384287539200 : ℂ) * eV16c + (388959959 / 396462882816000 : ℂ) * eV17c + (684180239 / 3469050224640 : ℂ) * eV18c + (7342480813 / 1665144107827200 : ℂ) * eV19c + (-230259089 / 46254002995200 : ℂ) * eV20c + (-190067923 / 555048035942400 : ℂ) * eV21c + (1 / 145297152000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp only [rnd8, ram8, dA8, dB8, dC8]
    push_cast
    linear_combination (260051 / 1051227340800 : ℂ) * eH4c + (3 / 4659200 : ℂ) * (eH8c + (8 * (n : ℂ)) ^ 4 * hTau) + (-9 / 15841280 : ℂ) * (eH12c + (8 * (n : ℂ)) ^ 2 * hA) + (7 / 140025600 : ℂ) * (eH16c + hC) + (1045153 / 108407819520 : ℂ) * eV1c + (-3482813413 / 493376031948800 : ℂ) * eV2c + (-1500329359 / 74006404792320 : ℂ) * eV3c + (35586521 / 28464001843200 : ℂ) * eV4c + (3039749071 / 185016011980800 : ℂ) * eV5c + (93797111 / 24668801597440 : ℂ) * eV6c + (35561943239 / 370032023961600 : ℂ) * eV7c + (-27646539379 / 2960256191692800 : ℂ) * eV8c + (557631901 / 222019214376960 : ℂ) * eV9c + (1946515 / 704822902784 : ℂ) * eV10c + (-372476497 / 61672003993600 : ℂ) * eV11c + (-1376934421 / 9250800599040 : ℂ) * eV12c + (-5666159913 / 123344007987200 : ℂ) * eV13c + (-3564270991 / 92508005990400 : ℂ) * eV14c + (917202723 / 24668801597440 : ℂ) * eV15c + (1777240483 / 986752063897600 : ℂ) * eV16c + (797427 / 1355428659200 : ℂ) * eV17c + (3076700591 / 46254002995200 : ℂ) * eV18c + (-555295 / 3415680221184 : ℂ) * eV19c + (1585819 / 2372000153600 : ℂ) * eV20c + (-271907387 / 370032023961600 : ℂ) * eV21c + (-1 / 96864768000 : ℂ) * (eKc + 8 * (n : ℂ) * hB)
  · simp [rnd8, ram8, dA8, dB8, dC8, classVal16_mixed]

/-! ## 3. `b(n)` and `c(n)` read off the lattice -/

/-- `b(n)` as a rational number: `−∑_{S_n} Re(x·u₁₄)¹⁴ / 147603456000`. -/
def bQ (n : ℕ) : ℚ := -((∑ y ∈ e8ShellDbl n, peval Q14 y : ℤ) : ℚ) / 147603456000

/-- `c(n)` as a rational number: `∑_{S_n} Re(y₀ + iy₁)¹⁶ / 70287360`. -/
def cQ (n : ℕ) : ℚ := ((∑ y ∈ e8ShellDbl n, peval RE16 y : ℤ) : ℚ) / 70287360

/-- **It is the `n`-th coefficient of `ΔE₆`.** -/
theorem bQ_eq (n : ℕ) : ((bQ n : ℚ) : ℂ) = HarmTheta.bDE n := by
  have h := sum_Q14 n
  unfold bQ
  push_cast at h ⊢
  linear_combination (-1 / 147603456000 : ℂ) * h

/-- **It is the `n`-th coefficient of `ΔE₈`.** -/
theorem cQ_eq (n : ℕ) : ((cQ n : ℚ) : ℂ) = HarmTheta.cDE n := by
  have h := sum_RE16 n
  unfold cQ
  push_cast at h ⊢
  linear_combination (1 / 70287360 : ℂ) * h

theorem bQ_values : bQ 1 = 1 ∧ bQ 2 = -528 ∧ bQ 3 = -4284 := by
  have h1 : ((bQ 1 : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by rw [bQ_eq, HarmTheta.bDE_one]; norm_num
  have h2 : ((bQ 2 : ℚ) : ℂ) = ((-528 : ℚ) : ℂ) := by rw [bQ_eq, HarmTheta.bDE_two]; norm_num
  have h3 : ((bQ 3 : ℚ) : ℂ) = ((-4284 : ℚ) : ℂ) := by rw [bQ_eq, HarmTheta.bDE_three]; norm_num
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem cQ_values : cQ 1 = 1 ∧ cQ 2 = 456 ∧ cQ 3 = 50652 := by
  have h1 : ((cQ 1 : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by rw [cQ_eq, HarmTheta.cDE_one]; norm_num
  have h2 : ((cQ 2 : ℚ) : ℂ) = ((456 : ℚ) : ℂ) := by rw [cQ_eq, HarmTheta.cDE_two]; norm_num
  have h3 : ((cQ 3 : ℚ) : ℂ) = ((50652 : ℚ) : ℂ) := by rw [cQ_eq, HarmTheta.cDE_three]; norm_num
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- **`ΔE₆ = Δ · E₆`, read on the lattice**: `b(n) = ∑_{i ≤ n} τ(i) e₆(n − i)`. -/
theorem bQ_conv (n : ℕ) :
    ((bQ n : ℚ) : ℂ) = ∑ i ∈ Finset.range (n + 1), RH.HeckeTau.tau i * HarmTheta.e6c (n - i) := by
  rw [bQ_eq, HarmTheta.bDE_eq]

/-- **`ΔE₈ = Δ · E₈`, read on the lattice**: `c(n) = ∑_{i ≤ n} τ(i) e₈(n − i)`. -/
theorem cQ_conv (n : ℕ) :
    ((cQ n : ℚ) : ℂ) = ∑ i ∈ Finset.range (n + 1), RH.HeckeTau.tau i * HarmTheta.e8c (n - i) := by
  rw [cQ_eq, HarmTheta.cDE_eq]

/-- **Every degree-16 monomial summed over every shell, over `ℚ`.** -/
theorem msum16_closed (n : ℕ) (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 16) :
    (msum n α : ℚ) = rnd8 (cls16 α) * (e8ShellDbl n).card * n ^ 8 + ram8 (cls16 α) * n ^ 4 * tauQ n +
      dA8 (cls16 α) * n ^ 2 * aQ n + dB8 (cls16 α) * n * bQ n + dC8 (cls16 α) * cQ n := by
  rw [msum_eq_classVal16 n α hdeg]
  have h := classVal16_closedC n (cls16 α)
  rw [← tauQ_eq, ← aQ_eq, ← bQ_eq, ← cQ_eq] at h
  exact_mod_cast h

/-! ## 4. The eighth power of every view -/

/-- The round part of the eighth power of a view. -/
def R8 (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 8 → Fin 8 × Fin 8, wtm 8 M q * (rnd8 (cls16 (expom 8 q)) : ℝ)

/-- The part that `Δ` carries. -/
def T8 (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 8 → Fin 8 × Fin 8, wtm 8 M q * (ram8 (cls16 (expom 8 q)) : ℝ)

/-- The part that `ΔE₄` carries. -/
def A8 (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 8 → Fin 8 × Fin 8, wtm 8 M q * (dA8 (cls16 (expom 8 q)) : ℝ)

/-- The part that `ΔE₆` carries. -/
def B8 (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 8 → Fin 8 × Fin 8, wtm 8 M q * (dB8 (cls16 (expom 8 q)) : ℝ)

/-- The part that `ΔE₈` carries. -/
def C8 (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := ∑ q : Fin 8 → Fin 8 × Fin 8, wtm 8 M q * (dC8 (cls16 (expom 8 q)) : ℝ)

/-- **The eighth power of every view on every shell**:
`∑_{S_n} (yᵀMy)⁸ = |S_n| n⁸ R₈(M) + n⁴ τ(n) T₈(M) + n² a(n) A₈(M) + n b(n) B₈(M) + c(n) C₈(M)`. -/
theorem octic_shell (M : Matrix (Fin 8) (Fin 8) ℝ) (n : ℕ) :
    ∑ y ∈ e8ShellDbl n, qf M y ^ 8 = (e8ShellDbl n).card * n ^ 8 * R8 M + n ^ 4 * (tauQ n : ℝ) * T8 M +
      n ^ 2 * (aQ n : ℝ) * A8 M + n * (bQ n : ℝ) * B8 M + (cQ n : ℝ) * C8 M := by
  rw [shell_qf_powm, R8, T8, A8, B8, C8, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := congrArg (Rat.cast : ℚ → ℝ) (msum16_closed n (expom 8 q) (by rw [expom_deg]))
  push_cast at h
  rw [h]
  ring

/-- The round eighth power of the velocity of a view, and the parts `Δ`, `ΔE₄`, `ΔE₆`, `ΔE₈` carry. -/
def R8V (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := R8 ((2 : ℝ) • P - 1) / 16777216
def X8 (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := T8 ((2 : ℝ) • P - 1) / 16777216
def Y8 (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := A8 ((2 : ℝ) • P - 1) / 16777216
def Z8 (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := B8 ((2 : ℝ) • P - 1) / 16777216
def U8 (P : Matrix (Fin 8) (Fin 8) ℝ) : ℝ := C8 ((2 : ℝ) • P - 1) / 16777216

/-- **The eighth power of the velocity of every view on every shell**: against the round value it is
`τ(n)/n⁴ · X + a(n)/n⁶ · Y + b(n)/n⁷ · Z + c(n)/n⁸ · W`, and `X + Y + Z + W` is the departure on the roots. -/
theorem velocity_eight {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    ∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 8 - (e8ShellDbl n).card * R8V P =
        (tauQ n : ℝ) / n ^ 4 * X8 P + (aQ n : ℝ) / n ^ 6 * Y8 P + (bQ n : ℝ) / n ^ 7 * Z8 P + (cQ n : ℝ) / n ^ 8 * U8 P ∧
      X8 P + Y8 P + Z8 P + U8 P = ∑ y ∈ e8ShellDbl 1, vel P (yR y) ^ 8 - 240 * R8V P := by
  have hs : ∀ m : ℕ, m ≠ 0 → ∑ y ∈ e8ShellDbl m, vel P (yR y) ^ 8 =
      (∑ y ∈ e8ShellDbl m, qf ((2 : ℝ) • P - 1) y ^ 8) / (16777216 * m ^ 8) := by
    intro m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [vel_shell hP hy]
    field_simp
    ring
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h1 := octic_shell ((2 : ℝ) • P - 1) 1
  rw [e8ShellDbl_card_one, tauQ_one, aQ_values.1, bQ_values.1, cQ_values.1] at h1
  refine ⟨?_, ?_⟩
  · rw [hs n hn, octic_shell, R8V, X8, Y8, Z8, U8]
    field_simp
    ring
  · rw [hs 1 one_ne_zero, h1, R8V, X8, Y8, Z8, U8]
    push_cast
    ring

/-- **The mean eighth power of the velocity on `S_n`, against the round value.** -/
theorem mean_eight {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    (∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 8) / (e8ShellDbl n).card - R8V P =
      (tauQ n : ℝ) / (n ^ 4 * ArithmeticFunction.sigma 3 n) * (X8 P / 240) +
        (aQ n : ℝ) / (n ^ 6 * ArithmeticFunction.sigma 3 n) * (Y8 P / 240) +
        (bQ n : ℝ) / (n ^ 7 * ArithmeticFunction.sigma 3 n) * (Z8 P / 240) +
        (cQ n : ℝ) / (n ^ 8 * ArithmeticFunction.sigma 3 n) * (U8 P / 240) := by
  have h := (velocity_eight hP hn).1
  have hc := card_shell hn
  have hs : (0 : ℝ) < ArithmeticFunction.sigma 3 n := by exact_mod_cast ArithmeticFunction.sigma_pos 3 n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hc] at h
  have hS : ∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 8 = 240 * ArithmeticFunction.sigma 3 n * R8V P +
      ((tauQ n : ℝ) / n ^ 4 * X8 P + (aQ n : ℝ) / n ^ 6 * Y8 P + (bQ n : ℝ) / n ^ 7 * Z8 P + (cQ n : ℝ) / n ^ 8 * U8 P) := by
    linarith
  rw [hc, hS]
  field_simp
  ring

end RH.DimensionVelocity
