import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_zeta_ne_zero_of_half_lt_re
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_collapseRung_eight_of_OAI
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_realRooted_of_zero_free
import Definitions.Def_RH_LineCount_Wire
import Vendor.Whole.Nov16.BlowupReader.VinogradovKorobov
import Vendor.Whole.Nov05.Hammer.XiReflect
import Vendor.Nov08.FoldStep
import Vendor.Whole.Nov03.Fill.FillM13
import Vendor.P2M.Definitions.Def_DeBruijnNewman_core
import Vendor.Whole.Nov16.HawkingPage

/-!
# The zero-free strips the record named as inputs, supplied by the half-plane `Re s > ½`

The leaf `RH.zeta_ne_zero_of_half_lt_re` (no zero of `ζ` with `Re s > ½`) contains every narrower zero-free region the
record took as an input: Ford's Vinogradov–Korobov region (`vkRegion`, since its width at height 3 is below `½`), OpenAI's
`41999/48000` strip in both of its copies (`oaiZeroFree_xiReflect`, `oaiZeroFree_wire`), and the `7/8` strip of the first
fold step (`foldStepAt_four`). The collapse ladder's bottom rung `CollapseRung 2` and its `CollapseRung 8` follow, in both
copies. With RH, de Bruijn's `H_t` is real-rooted for every `t ≥ 0` (`realRooted`), the Prove2me platform's de Bruijn–Newman
constant is `0` (`lambda_eq_zero`, `hasOnlyRealZeros_zero`), and the Hawking–Page duality of rungs does not preserve
definiteness (`duality_breaks_definiteness`).
-/

set_option autoImplicit false

namespace RH.FieldLines.Strips

/-! ## Ford's Vinogradov–Korobov region -/

/-- The Vinogradov–Korobov width at height 3 is below `½`: `η(3) = 1/(57.54 (log 3)^{2/3} (log log 3)^{1/3}) < ½`. On the
path it puts Ford's region inside the half-plane `Re s > ½`. -/
theorem vkWidth_three_lt : RH.BlowupReader.VK.vkWidth 3 < 1 / 2 := by
  have hl : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h2 : (41 : ℝ) / 40 < Real.log 3 := by
    have hlog2 := Real.log_two_gt_d9
    have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have hsplit : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hsplit]
    norm_num at h32
    linarith
  have h3 : (1 : ℝ) / 41 < Real.log (Real.log 3) := by
    have hle := Real.one_sub_inv_le_log_of_pos (show 0 < Real.log 3 by linarith)
    have hinv : (Real.log 3)⁻¹ < (41 / 40 : ℝ)⁻¹ := (inv_lt_inv₀ (by linarith) (by norm_num)).2 h2
    norm_num at hinv
    linarith
  have hy : 0 < Real.log (Real.log 3) := by linarith
  have hB : (1 : ℝ) / 10 < Real.log (Real.log 3) ^ ((1 : ℝ) / 3) := by
    by_contra hle
    rw [not_lt] at hle
    have hr0 : 0 ≤ Real.log (Real.log 3) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hy.le _
    have hcube : (Real.log (Real.log 3) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = Real.log (Real.log 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
    have hpow := pow_le_pow_left₀ hr0 hle 3
    rw [hcube] at hpow
    norm_num at hpow
    linarith
  have hA : 1 ≤ Real.log 3 ^ ((2 : ℝ) / 3) := Real.one_le_rpow hl.le (by norm_num)
  have hD : 2 < 57.54 * Real.log 3 ^ ((2 : ℝ) / 3) * Real.log (Real.log 3) ^ ((1 : ℝ) / 3) := by
    nlinarith
  unfold RH.BlowupReader.VK.vkWidth
  exact one_div_lt_one_div_of_lt (by norm_num) hD

/-- Ford's explicit Vinogradov–Korobov region `RH.BlowupReader.VK.VKRegion`: `ζ(σ + it) ≠ 0` for `|t| ≥ 3` and
`σ ≥ 1 − η(|t|)`. On the path it is the cited input of the Ward-route reader, from the leaf, since
`1 − η(|t|) ≥ 1 − η(3) > ½`. -/
theorem vkRegion : RH.BlowupReader.VK.VKRegion := fun s h3 hσ =>
  RH.zeta_ne_zero_of_half_lt_re s
    (by linarith [RH.BlowupReader.VK.vkWidth_anti (le_refl 3) h3, vkWidth_three_lt])

/-- For every `T`, `ζ` has no zero with `Re s > 1 − η(T)` and `3 ≤ |Im s| ≤ T`. On the path it is
`RH.BlowupReader.VK.zeroFreeBand_of_VK` with its input `vkRegion` supplied. -/
theorem zeroFreeBand (T : ℝ) : RH.BlowupReader.VK.ZeroFreeBand (1 - RH.BlowupReader.VK.vkWidth T) 3 T :=
  RH.BlowupReader.VK.zeroFreeBand_of_VK vkRegion T

/-! ## OpenAI's `41999/48000` strip and the collapse ladder -/

/-- `ζ(s) ≠ 0` for `Re s > 41999/48000`, the proposition `RH.Plans.Hammer.XiReflect.OAIZeroFree` that stands for
OpenAI's unported seven-eighths theorem. On the path it is the input of `collapseRung_eight_of_OAI`,
`rungs_definite_of_OAI` and `re_logDeriv_xi_nonneg_of_OAI`, from the leaf. -/
theorem oaiZeroFree_xiReflect : RH.Plans.Hammer.XiReflect.OAIZeroFree := fun s hs =>
  RH.zeta_ne_zero_of_half_lt_re s (by linarith)

/-- The same proposition in its root copy `OAIZeroFree` (the line-count wire), from the leaf. On the path it is the input
of the root `collapseRung_eight_of_OAI`, `rungs_definite_of_OAI`, `zeroFree_of_OAI` and `re_logDeriv_xi_nonneg_of_OAI`. -/
theorem oaiZeroFree_wire : _root_.OAIZeroFree := fun s hs =>
  RH.zeta_ne_zero_of_half_lt_re s (by linarith)

/-- The bottom rung of the collapse ladder, `RH.Plans.Hammer.XiReflect.CollapseRung 2`: every zero of `ξ` has
`Re ≤ ½`. On the path it is the input of `riemannHypothesis_of_collapseRung_two` and of `collapseRung_consequences` at
`D = 2`, from the leaf and `xi_zero_iff`. -/
theorem collapseRung_two_xiReflect : RH.Plans.Hammer.XiReflect.CollapseRung 2 := fun u => by
  by_contra hlt
  rw [not_le] at hlt
  exact RH.zeta_ne_zero_of_half_lt_re u.val (by norm_num at hlt; linarith)
    ((RH.Thesis.Xi.xi_zero_iff u.val).mp u.2).1

/-- The bottom rung in its root copy, `CollapseRung 2`: every zero of `ξ` has `Re ≤ ½`. On the path it is the input of
the root `riemannHypothesis_of_collapseRung_two` and `collapseRung_consequences`, from the leaf. -/
theorem collapseRung_two_wire : _root_.CollapseRung 2 := fun u => by
  by_contra hlt
  rw [not_le] at hlt
  exact RH.zeta_ne_zero_of_half_lt_re u.val (by norm_num at hlt; linarith)
    ((RH.Thesis.Xi.xi_zero_iff u.val).mp u.2).1

/-- `RH.Plans.Hammer.XiReflect.CollapseRung 8`: every zero of `ξ` has `Re ≤ 7/8`. On the path it is
`collapseRung_eight_of_OAI` with its input `oaiZeroFree_xiReflect` supplied. -/
theorem collapseRung_eight_xiReflect : RH.Plans.Hammer.XiReflect.CollapseRung 8 :=
  RH.Plans.Hammer.XiReflect.collapseRung_eight_of_OAI oaiZeroFree_xiReflect

/-- The root copy `CollapseRung 8`: every zero of `ξ` has `Re ≤ 7/8`. On the path it is the root
`collapseRung_eight_of_OAI` with its input `oaiZeroFree_wire` supplied. -/
theorem collapseRung_eight_wire : _root_.CollapseRung 8 :=
  _root_.collapseRung_eight_of_OAI oaiZeroFree_wire

/-- The first fold step `RH.FoldStepChase.FoldStepAt 4`: if every rung in `(4, 5]` is definite, so is every rung in some
`(4 − ε, 4]` above `2`. On the path it is `foldStepAt_four_of_sevenEighths_vendored` with its `7/8` strip supplied by the
leaf. -/
theorem foldStepAt_four : RH.FoldStepChase.FoldStepAt 4 :=
  RH.FoldStepChase.foldStepAt_four_of_sevenEighths_vendored fun s hs =>
    RH.zeta_ne_zero_of_half_lt_re s (by linarith)

/-! ## de Bruijn–Newman -/

/-- de Bruijn's `H_t` has only real zeros for every `t ≥ 0` (`RH.Thesis.Polya.RealRooted t`). On the path it is the de
Bruijn chain's `realRooted_of_zero_free` at `θ = ½`, with the leaf as its zero-free half-plane. -/
theorem realRooted (t : ℝ) (ht : 0 ≤ t) : RH.Thesis.Polya.RealRooted t :=
  RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.realRooted_of_zero_free (le_refl _)
    RH.zeta_ne_zero_of_half_lt_re t (by simpa using ht)

/-- The Prove2me platform's de Bruijn–Newman constant `DeBruijnNewman.Lambda` is `0`. On the path it joins the thesis
normalisation (`RH.Plans.FillM13.lambdaT_eq : LambdaT = Λ / 4`) and `lambdaT_eq_zero_of_rh` with RH to the platform's
constant, whose lower bound is the platform's Rodgers–Tao theorem. -/
theorem lambda_eq_zero : _root_.DeBruijnNewman.Lambda = 0 := by
  have h := RH.Plans.FillM13.lambdaT_eq_zero_of_rh RH.riemann_hypothesis
  rw [RH.Plans.FillM13.lambdaT_eq] at h
  linarith

/-- The Prove2me platform's `H 0` has only real zeros (`DeBruijnNewman.HasOnlyRealZeros 0`). On the path it is
`RH.Plans.FillM13.realRooted_zero_iff_rh` with RH, carried to the platform's normalisation by
`realRooted_iff_hasOnlyRealZeros`. -/
theorem hasOnlyRealZeros_zero : _root_.DeBruijnNewman.HasOnlyRealZeros 0 := by
  simpa using (RH.Plans.FillM13.realRooted_iff_hasOnlyRealZeros 0).1
    (RH.Plans.FillM13.realRooted_zero_iff_rh.2 RH.riemann_hypothesis)

/-! ## The Hawking–Page duality of rungs -/

/-- Not every rung `2 < D < 4` is definite exactly when its Hawking–Page dual `dualRung D` is. On the path it is
`RH.HawkingPage.duality_preserving_refutes_rh` with RH supplied: the hypothesis of that theorem is false. -/
theorem duality_breaks_definiteness :
    ¬ ∀ D : ℝ, 2 < D → D < 4 →
      (RH.FoldOrbits.RungDefinite D ↔ RH.FoldOrbits.RungDefinite (RH.HawkingPage.dualRung D)) :=
  fun h => RH.HawkingPage.duality_preserving_refutes_rh h RH.riemann_hypothesis

end RH.FieldLines.Strips
