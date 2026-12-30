import Vendor.Whole.Dec29.DimensionVelocity.Rel16Base
import Vendor.Whole.Dec29.DimensionVelocity.Rel16Pmul

/-!
# The class vectors of the degree-16 norm and harmonic polynomials

Computed by the kernel in one pass (`coefsL`): `|y|¹⁶` (6435 terms as written, `N16_coefs`), `|y|¹² Re(y₀ + iy₁)⁴` (`H4_coefs`), `|y|⁸ Re(y₀ + iy₁)⁸`
(`H8_coefs`), `|y|⁴ Re(y₀ + iy₁)¹²` (`H12_coefs`), `Re(y₀ + iy₁)¹⁶` and `Im(y₀ + iy₁)¹⁶` (`RE16_coefs`, `IM16_coefs`).
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality

theorem N16_c0 : coefsL (pscale 1 (pmulL SA0 SB8)) = [4, 96, 336, 672, 672, 4032, 1344, 420, 6720, 5040, 10080, 0, 6720, 6720, 20160, 0, 0, 2520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_c1 : coefsL (pscale 8 (pmulL SA1 SB7)) = [0, 128, 0, 2688, 0, 8064, 16128, 0, 13440, 0, 80640, 26880, 0, 53760, 80640, 161280, 0, 0, 80640, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_c2 : coefsL (pscale 28 (pmulL SA2 SB6)) = [0, 0, 448, 1344, 0, 8064, 24192, 0, 0, 20160, 100800, 120960, 13440, 40320, 161280, 537600, 161280, 40320, 241920, 362880, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_c3 : coefsL (pscale 56 (pmulL SA3 SB5)) = [0, 0, 0, 0, 896, 8064, 5376, 0, 13440, 0, 120960, 80640, 26880, 53760, 322560, 698880, 322560, 0, 725760, 967680, 322560, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_c4 : coefsL (pscale 70 (pmulL SA4 SB4)) = [0, 0, 0, 0, 0, 0, 0, 1120, 26880, 20160, 80640, 13440, 0, 161280, 241920, 967680, 161280, 90720, 725760, 1572480, 483840, 40320, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_c5 : coefsL (pscale 56 (pmulL SA5 SB3)) = [0, 0, 0, 0, 896, 8064, 5376, 0, 13440, 0, 120960, 80640, 26880, 53760, 322560, 698880, 322560, 0, 725760, 967680, 322560, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_c6 : coefsL (pscale 28 (pmulL SA6 SB2)) = [0, 0, 448, 1344, 0, 8064, 24192, 0, 0, 20160, 100800, 120960, 13440, 40320, 161280, 537600, 161280, 40320, 241920, 362880, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_c7 : coefsL (pscale 8 (pmulL SA7 SB1)) = [0, 128, 0, 2688, 0, 8064, 16128, 0, 13440, 0, 80640, 26880, 0, 53760, 80640, 161280, 0, 0, 80640, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_c8 : coefsL (pscale 1 (pmulL SA8 SB0)) = [4, 96, 336, 672, 672, 4032, 1344, 420, 6720, 5040, 10080, 0, 6720, 6720, 20160, 0, 0, 2520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem N16_coefs : coefsL N16L = [8, 448, 1568, 9408, 3136, 56448, 94080, 1960, 94080, 70560, 705600, 470400, 94080, 470400, 1411200, 3763200, 1128960, 176400, 2822400, 4233600, 1128960, 40320, 0, 0, 0, 0, 0, 0] := by
  rw [show N16L = pscale 1 (pmulL SA0 SB8) ++ pscale 8 (pmulL SA1 SB7) ++ pscale 28 (pmulL SA2 SB6) ++ pscale 56 (pmulL SA3 SB5) ++ pscale 70 (pmulL SA4 SB4) ++ pscale 56 (pmulL SA5 SB3) ++ pscale 28 (pmulL SA6 SB2) ++ pscale 8 (pmulL SA7 SB1) ++ pscale 1 (pmulL SA8 SB0) by simp only [N16L]]
  exact coefsL_append_eq (coefsL_append_eq (l := [4, 352, 1232, 8736, 2464, 52416, 92736, 1540, 87360, 65520, 695520, 470400, 87360, 463680, 1391040, 3763200, 1128960, 173880, 2822400, 4233600, 1128960, 40320, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [4, 224, 1232, 6048, 2464, 44352, 76608, 1540, 73920, 65520, 614880, 443520, 87360, 409920, 1310400, 3601920, 1128960, 173880, 2741760, 4233600, 1128960, 40320, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [4, 224, 784, 4704, 2464, 36288, 52416, 1540, 73920, 45360, 514080, 322560, 73920, 369600, 1149120, 3064320, 967680, 133560, 2499840, 3870720, 1128960, 40320, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [4, 224, 784, 4704, 1568, 28224, 47040, 1540, 60480, 45360, 393120, 241920, 47040, 315840, 826560, 2365440, 645120, 133560, 1774080, 2903040, 806400, 40320, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [4, 224, 784, 4704, 1568, 28224, 47040, 420, 33600, 25200, 312480, 228480, 47040, 154560, 584640, 1397760, 483840, 42840, 1048320, 1330560, 322560, 0, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [4, 224, 784, 4704, 672, 20160, 41664, 420, 20160, 25200, 191520, 147840, 20160, 100800, 262080, 698880, 161280, 42840, 322560, 362880, 0, 0, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [4, 224, 336, 3360, 672, 12096, 17472, 420, 20160, 5040, 90720, 26880, 6720, 60480, 100800, 161280, 0, 2520, 80640, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (N16_c0) N16_c1 (by decide)) N16_c2 (by decide)) N16_c3 (by decide)) N16_c4 (by decide)) N16_c5 (by decide)) N16_c6 (by decide)) N16_c7 (by decide)) N16_c8 (by decide)
theorem H4_c0 : coefsL (pmulL (pscale 1 (pmulL SA0 SB6)) RE4) = [0, 0, 8, -24, 0, 144, -432, 0, 0, 360, -360, -2160, 240, -720, 2880, -7680, -2880, 720, 0, -6480, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem H4_c1 : coefsL (pmulL (pscale 6 (pmulL SA1 SB5)) RE4) = [0, 0, 0, 0, 48, -144, -288, 0, 720, 0, -2160, -4320, 1440, 2880, 0, -14400, -17280, 0, -12960, -34560, -17280, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem H4_c2 : coefsL (pmulL (pscale 15 (pmulL SA2 SB4)) RE4) = [0, 0, 0, 0, 0, 0, 0, 120, 1440, 720, 1440, 0, 0, 0, -4320, -34560, -8640, -3240, -38880, -112320, -43200, -4320, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem H4_c3 : coefsL (pmulL (pscale 20 (pmulL SA3 SB3)) RE4) = [0, 0, 0, 0, 160, 1440, 960, 0, 480, 0, 4320, 2880, -960, -3840, -17280, -48000, -23040, 0, -77760, -120960, -46080, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem H4_c4 : coefsL (pmulL (pscale 15 (pmulL SA4 SB2)) RE4) = [0, 0, 120, 360, 0, 720, 2160, 0, 0, -360, -3240, -6480, -720, -2160, -20160, -69120, -25920, -6480, -43200, -71280, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem H4_c5 : coefsL (pmulL (pscale 6 (pmulL SA5 SB1)) RE4) = [0, 48, 0, 432, 0, 144, -288, 0, -720, 0, -10080, -4320, 0, -8640, -15840, -37440, 0, 0, -21600, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem H4_c6 : coefsL (pmulL (pscale 1 (pmulL SA6 SB0)) RE4) = [2, 24, 24, 24, -24, -432, -192, -30, -1200, -1080, -2520, 0, -1680, -1920, -6480, 0, 0, -900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem H4_coefs : coefsL (pmulL S6L RE4) = [2, 72, 152, 792, 184, 1872, 1920, 90, 720, -360, -12600, -14400, -1680, -14400, -61200, -211200, -77760, -9900, -194400, -345600, -106560, -4320, 0, 0, 0, 0, 0, 0] := by
  rw [show (pmulL S6L RE4) = pmulL (pscale 1 (pmulL SA0 SB6)) RE4 ++ pmulL (pscale 6 (pmulL SA1 SB5)) RE4 ++ pmulL (pscale 15 (pmulL SA2 SB4)) RE4 ++ pmulL (pscale 20 (pmulL SA3 SB3)) RE4 ++ pmulL (pscale 15 (pmulL SA4 SB2)) RE4 ++ pmulL (pscale 6 (pmulL SA5 SB1)) RE4 ++ pmulL (pscale 1 (pmulL SA6 SB0)) RE4 by simp only [S6L, pmulL_append_left]]
  exact coefsL_append_eq (coefsL_append_eq (l := [0, 48, 128, 768, 208, 2304, 2112, 120, 1920, 720, -10080, -14400, 0, -12480, -54720, -211200, -77760, -9000, -194400, -345600, -106560, -4320, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [0, 0, 128, 336, 208, 2160, 2400, 120, 2640, 720, 0, -10080, 0, -3840, -38880, -173760, -77760, -9000, -172800, -345600, -106560, -4320, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [0, 0, 8, -24, 208, 1440, 240, 120, 2640, 1080, 3240, -3600, 720, -1680, -18720, -104640, -51840, -2520, -129600, -274320, -106560, -4320, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [0, 0, 8, -24, 48, 0, -720, 120, 2160, 1080, -1080, -6480, 1680, 2160, -1440, -56640, -28800, -2520, -51840, -153360, -60480, -4320, 0, 0, 0, 0, 0, 0]) (coefsL_append_eq (l := [0, 0, 8, -24, 48, 0, -720, 0, 720, 360, -2520, -6480, 1680, 2160, 2880, -22080, -20160, 720, -12960, -41040, -17280, 0, 0, 0, 0, 0, 0, 0]) (H4_c0) H4_c1 (by decide)) H4_c2 (by decide)) H4_c3 (by decide)) H4_c4 (by decide)) H4_c5 (by decide)) H4_c6 (by decide)
theorem H8_coefs : coefsL (pmulL S4L PRe) = [2, 0, 0, -840, 224, -1680, -8400, 210, 3360, 1680, -12600, -25200, 5040, 8400, 33600, 0, -20160, 6300, 50400, 25200, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem H12_coefs : coefsL (pmulL S2L RE12) = [2, -104, 740, -1500, 0, 9504, -3960, -858, -10296, 5940, 29700, 0, -5544, -27720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem RE16_coefs : coefsL RE16 = [2, -240, 3640, 0, -16016, 0, 0, 12870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem IM16_coefs : coefsL IM16 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

end RH.DimensionVelocity
