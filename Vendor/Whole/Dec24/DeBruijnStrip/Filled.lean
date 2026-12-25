import Vendor.Whole.Dec24.DeBruijnStrip.StripTheorem
import Vendor.Whole.Nov01.Connect
import Vendor.Whole.Nov03.FillDeBruijn
import Vendor.Whole.Nov03.Fill.FillM13
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_realRooted_of_eighth
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_realRooted_mono
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_deBruijnTransfer_of_strip
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_realRooted_ray
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_realRooted_of_zero_free
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_realRooted_of_zero_free_of_contraction
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_stripAt_of_zero_free
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_le_of_zero_free
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambda_cnv_le_of_zero_free
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_le_eighth
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_le_of_sevenEighths
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_chain_ends_at_rh
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_realRooted_iff_hasOnlyRealZeros

/-!
# The theorems that assumed de Bruijn's strip theorem, without that hypothesis

`deBruijnStrip` and `deBruijnContraction` (`StripTheorem`, this folder) are supplied to every theorem of the tree that took
`DeBruijnStrip`, `DeBruijnContraction`, `HadamardStripApprox` or `DeBruijnTransfer` as an input. The statements are those of
the sealed theorems with that one hypothesis removed.

* `RH.DeBruijnStrip.*`: the sealed `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.*` of `Theorems/`.
* `RH.DeBruijnStrip.Nov03.*`: the same names of `RH.Plans.FillM13` and `RH.Plans.FillDeBruijn` (`Vendor/Whole/Nov03`), whose
  definitions are separate constants that unfold to the same statements.
* `RH.DeBruijnStrip.Bridge.*`: `RH.Bridge.DeBruijn.DeBruijnTransfer` (`Vendor/Whole/Nov01/Connect`) and its two users.

Two statements go further than the originals. `realRooted_ray'` also drops the hypothesis that some `H s` has only real
zeros, which `realRooted_of_eighth` supplies. `hasOnlyRealZeros_mono` is Newman's monotonicity for the platform's own
`DeBruijnNewman.H`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeBruijnStrip

open Complex
open RH.Thesis.Polya (H RealRooted)

section Hammer

open RH.Hammer.DeBruijnWired.RH.Plans

/-- `FillM13`'s copy of de Bruijn's strip theorem, proved. -/
theorem deBruijnStrip_fillM13 : FillM13.DeBruijnStrip := deBruijnStrip

/-- `FillM13`'s copy of de Bruijn's contraction, proved. -/
theorem deBruijnContraction_fillM13 : FillM13.DeBruijnContraction := deBruijnContraction

/-- **Newman's monotonicity.** If `H t₀` has only real zeros, so has `H t` for every `t ≥ t₀`. -/
theorem realRooted_mono {t₀ t : ℝ} (h : RealRooted t₀) (ht : t₀ ≤ t) : RealRooted t :=
  FillM13.realRooted_mono deBruijnStrip_fillM13 h ht

/-- If every zero of `H 0` lies in `|Im z| ≤ δ`, then `H t` has only real zeros for `t ≥ δ²/2`. -/
theorem deBruijnTransfer_of_strip {δ : ℝ} (hδ : 0 ≤ δ) :
    FillM13.StripAt 0 δ → ∀ t : ℝ, δ ^ 2 / 2 ≤ t → RealRooted t :=
  FillM13.deBruijnTransfer_of_strip deBruijnStrip_fillM13 hδ

/-- If some `H s` has only real zeros, then `H t` has only real zeros for every `t > Λ`. -/
theorem realRooted_ray {t : ℝ} (hne : ∃ s, RealRooted s) (h : FillM13.LambdaT < t) : RealRooted t :=
  FillM13.realRooted_ray deBruijnStrip_fillM13 hne h

/-- `H t` has only real zeros for every `t > Λ`. The start time `realRooted_ray` asks for is `1/8`. -/
theorem realRooted_ray' {t : ℝ} (h : FillM13.LambdaT < t) : RealRooted t :=
  realRooted_ray ⟨1 / 8, FillDeBruijn.realRooted_of_eighth _ le_rfl⟩ h

/-- If `ζ` has no zero with `Re s > θ` (`θ ≥ ½`), then `H t` has only real zeros for `t ≥ (θ - ½)²/2`. -/
theorem realRooted_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, FillM13.lambdaBound θ ≤ t → RealRooted t :=
  FillM13.realRooted_of_zero_free deBruijnStrip_fillM13 hθ hzf

/-- `realRooted_of_zero_free` by way of the contraction. -/
theorem realRooted_of_zero_free_of_contraction {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) : ∀ t : ℝ, FillM13.lambdaBound θ ≤ t → RealRooted t :=
  FillM13.realRooted_of_zero_free_of_contraction deBruijnContraction_fillM13 hθ hzf

/-- If `ζ` has no zero with `Re s > θ` (`θ ≥ ½`), then for `t ≥ 0` every zero of `H t` lies in
`|Im z| ≤ √((θ - ½)² - 2t)`. -/
theorem stripAt_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : FillM13.StripAt t (FillM13.stripRadius (θ - 1 / 2) t) :=
  FillM13.stripAt_of_zero_free deBruijnContraction_fillM13 hθ hzf ht

/-- If `ζ` has no zero with `Re s > θ` (`θ ≥ ½`), then `0 ≤ Λ ≤ (θ - ½)²/2` (thesis normalisation). -/
theorem lambdaT_le_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    0 ≤ FillM13.LambdaT ∧ FillM13.LambdaT ≤ FillM13.lambdaBound θ :=
  FillM13.lambdaT_le_of_zero_free deBruijnStrip_fillM13 hθ hzf

/-- If `ζ` has no zero with `Re s > θ` (`θ ≥ ½`), then the platform's de Bruijn–Newman constant is at most
`2 (θ - ½)²`. -/
theorem lambda_cnv_le_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    DeBruijnNewman.Lambda ≤ 2 * (θ - 1 / 2) ^ 2 :=
  FillM13.lambda_cnv_le_of_zero_free deBruijnStrip_fillM13 hθ hzf

/-- De Bruijn's bound: `Λ ≤ 1/8` in the thesis normalisation (`1/2` in the classical one). -/
theorem lambdaT_le_eighth : FillM13.LambdaT ≤ 1 / 8 :=
  FillM13.lambdaT_le_eighth deBruijnStrip_fillM13

/-- If `ζ` has no zero with `Re s > 7/8`, then `Λ ≤ 9/128`. -/
theorem lambdaT_le_of_sevenEighths (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    FillM13.LambdaT ≤ 9 / 128 :=
  FillM13.lambdaT_le_of_sevenEighths deBruijnStrip_fillM13 hzf

/-- If `ζ` has no zero with `Re s > θ` (`θ ≥ ½`): `0 ≤ Λ ≤ (θ - ½)²/2`; the bound is `0` exactly at `θ = ½`; and `Λ ≤ 0`
implies the Riemann hypothesis. -/
theorem chain_ends_at_rh {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    (0 ≤ FillM13.LambdaT ∧ FillM13.LambdaT ≤ FillM13.lambdaBound θ) ∧ (FillM13.lambdaBound θ = 0 ↔ θ = 1 / 2) ∧
      (FillM13.LambdaT ≤ 0 → _root_.RiemannHypothesis) :=
  FillM13.chain_ends_at_rh deBruijnStrip_fillM13 hθ hzf

/-- **Newman's monotonicity in the platform's normalisation.** If `DeBruijnNewman.H t₀` has only real zeros, so has
`DeBruijnNewman.H t` for every `t ≥ t₀`. -/
theorem hasOnlyRealZeros_mono {t₀ t : ℝ} (h : DeBruijnNewman.HasOnlyRealZeros t₀) (ht : t₀ ≤ t) :
    DeBruijnNewman.HasOnlyRealZeros t := by
  have e (s : ℝ) : 4 * (s / 4) = s := by ring
  have h0 : RealRooted (t₀ / 4) := (FillM13.realRooted_iff_hasOnlyRealZeros _).2 (by rwa [e])
  have h1 := (FillM13.realRooted_iff_hasOnlyRealZeros _).1 (realRooted_mono h0 (by linarith : t₀ / 4 ≤ t / 4))
  rwa [e] at h1

end Hammer

/-! ## The November 3 copies -/

namespace Nov03

open RH.Plans

/-- `RH.Plans.FillDeBruijn.HadamardStripApprox`, proved. -/
theorem hadamardStripApprox : FillDeBruijn.HadamardStripApprox := RH.DeBruijnStrip.hadamardStripApprox

/-- `RH.Plans.FillDeBruijn.DeBruijnContraction`, proved. -/
theorem deBruijnContraction : FillDeBruijn.DeBruijnContraction :=
  FillDeBruijn.deBruijnContraction_of_hadamard hadamardStripApprox

/-- `RH.Plans.FillDeBruijn.DeBruijnStrip`, proved. -/
theorem deBruijnStrip : FillDeBruijn.DeBruijnStrip := FillDeBruijn.deBruijnStrip_of_hadamard hadamardStripApprox

/-- `RH.Plans.FillM13.DeBruijnContraction`, proved. -/
theorem deBruijnContraction_fillM13 : FillM13.DeBruijnContraction := deBruijnContraction

/-- `RH.Plans.FillM13.DeBruijnStrip`, proved. -/
theorem deBruijnStrip_fillM13 : FillM13.DeBruijnStrip :=
  FillM13.deBruijnStrip_of_contraction deBruijnContraction_fillM13

/-- `RH.Plans.FillM13.realRooted_mono` without its hypothesis. -/
theorem realRooted_mono {t₀ t : ℝ} (h : RealRooted t₀) (ht : t₀ ≤ t) : RealRooted t :=
  FillM13.realRooted_mono deBruijnStrip_fillM13 h ht

/-- `RH.Plans.FillM13.deBruijnTransfer_of_strip` without its hypothesis. -/
theorem deBruijnTransfer_of_strip {δ : ℝ} (hδ : 0 ≤ δ) :
    FillM13.StripAt 0 δ → ∀ t : ℝ, δ ^ 2 / 2 ≤ t → RealRooted t :=
  FillM13.deBruijnTransfer_of_strip deBruijnStrip_fillM13 hδ

/-- `RH.Plans.FillM13.realRooted_ray` without its hypothesis. -/
theorem realRooted_ray {t : ℝ} (hne : ∃ s, RealRooted s) (h : FillM13.LambdaT < t) : RealRooted t :=
  FillM13.realRooted_ray deBruijnStrip_fillM13 hne h

/-- `RH.Plans.FillM13.realRooted_of_zero_free` without its hypothesis. -/
theorem realRooted_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, FillM13.lambdaBound θ ≤ t → RealRooted t :=
  FillM13.realRooted_of_zero_free deBruijnStrip_fillM13 hθ hzf

/-- `RH.Plans.FillM13.realRooted_of_zero_free_of_contraction` without its hypothesis. -/
theorem realRooted_of_zero_free_of_contraction {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) : ∀ t : ℝ, FillM13.lambdaBound θ ≤ t → RealRooted t :=
  FillM13.realRooted_of_zero_free_of_contraction deBruijnContraction_fillM13 hθ hzf

/-- `RH.Plans.FillM13.stripAt_of_zero_free` without its hypothesis. -/
theorem stripAt_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : FillM13.StripAt t (FillM13.stripRadius (θ - 1 / 2) t) :=
  FillM13.stripAt_of_zero_free deBruijnContraction_fillM13 hθ hzf ht

/-- `RH.Plans.FillM13.lambdaT_le_of_zero_free` without its hypothesis. -/
theorem lambdaT_le_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    0 ≤ FillM13.LambdaT ∧ FillM13.LambdaT ≤ FillM13.lambdaBound θ :=
  FillM13.lambdaT_le_of_zero_free deBruijnStrip_fillM13 hθ hzf

/-- `RH.Plans.FillM13.lambda_cnv_le_of_zero_free` without its hypothesis. -/
theorem lambda_cnv_le_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    DeBruijnNewman.Lambda ≤ 2 * (θ - 1 / 2) ^ 2 :=
  FillM13.lambda_cnv_le_of_zero_free deBruijnStrip_fillM13 hθ hzf

/-- `RH.Plans.FillM13.lambdaT_le_eighth` without its hypothesis. -/
theorem lambdaT_le_eighth : FillM13.LambdaT ≤ 1 / 8 := FillM13.lambdaT_le_eighth deBruijnStrip_fillM13

/-- `RH.Plans.FillM13.lambdaT_le_of_sevenEighths` without its de Bruijn hypothesis. -/
theorem lambdaT_le_of_sevenEighths (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    FillM13.LambdaT ≤ 9 / 128 :=
  FillM13.lambdaT_le_of_sevenEighths deBruijnStrip_fillM13 hzf

/-- `RH.Plans.FillM13.chain_ends_at_rh` without its de Bruijn hypothesis. -/
theorem chain_ends_at_rh {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    (0 ≤ FillM13.LambdaT ∧ FillM13.LambdaT ≤ FillM13.lambdaBound θ) ∧ (FillM13.lambdaBound θ = 0 ↔ θ = 1 / 2) ∧
      (FillM13.LambdaT ≤ 0 → _root_.RiemannHypothesis) :=
  FillM13.chain_ends_at_rh deBruijnStrip_fillM13 hθ hzf

end Nov03

/-! ## The November 1 bridge -/

namespace Bridge

/-- `RH.Bridge.DeBruijn.DeBruijnTransfer δ`, proved for every `δ ≥ 0`. -/
theorem deBruijnTransfer {δ : ℝ} (hδ : 0 ≤ δ) : RH.Bridge.DeBruijn.DeBruijnTransfer δ :=
  RH.DeBruijnStrip.deBruijnTransfer_of_strip hδ

/-- `RH.Bridge.DeBruijn.realRooted_of_zero_free_of_transfer` without its transfer hypothesis. -/
theorem realRooted_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, (θ - 1 / 2) ^ 2 / 2 ≤ t → RealRooted t :=
  RH.Bridge.DeBruijn.realRooted_of_zero_free_of_transfer hzf (deBruijnTransfer (by linarith))

/-- `RH.Bridge.DeBruijn.realRooted_of_sevenEighths_of_transfer` without its transfer hypothesis. -/
theorem realRooted_of_sevenEighths (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, 9 / 128 ≤ t → RealRooted t :=
  RH.Bridge.DeBruijn.realRooted_of_sevenEighths_of_transfer hzf (deBruijnTransfer (by norm_num))

end Bridge

end RH.DeBruijnStrip

#print axioms RH.DeBruijnStrip.stripApprox_of_even
#print axioms RH.DeBruijnStrip.hadamardStripApprox
#print axioms RH.DeBruijnStrip.deBruijnContraction
#print axioms RH.DeBruijnStrip.deBruijnStrip
#print axioms RH.DeBruijnStrip.deBruijnStrip_fillM13
#print axioms RH.DeBruijnStrip.deBruijnContraction_fillM13
#print axioms RH.DeBruijnStrip.realRooted_mono
#print axioms RH.DeBruijnStrip.deBruijnTransfer_of_strip
#print axioms RH.DeBruijnStrip.realRooted_ray
#print axioms RH.DeBruijnStrip.realRooted_ray'
#print axioms RH.DeBruijnStrip.realRooted_of_zero_free
#print axioms RH.DeBruijnStrip.realRooted_of_zero_free_of_contraction
#print axioms RH.DeBruijnStrip.stripAt_of_zero_free
#print axioms RH.DeBruijnStrip.lambdaT_le_of_zero_free
#print axioms RH.DeBruijnStrip.lambda_cnv_le_of_zero_free
#print axioms RH.DeBruijnStrip.lambdaT_le_eighth
#print axioms RH.DeBruijnStrip.lambdaT_le_of_sevenEighths
#print axioms RH.DeBruijnStrip.chain_ends_at_rh
#print axioms RH.DeBruijnStrip.hasOnlyRealZeros_mono
#print axioms RH.DeBruijnStrip.Nov03.hadamardStripApprox
#print axioms RH.DeBruijnStrip.Nov03.deBruijnContraction
#print axioms RH.DeBruijnStrip.Nov03.deBruijnStrip
#print axioms RH.DeBruijnStrip.Nov03.deBruijnContraction_fillM13
#print axioms RH.DeBruijnStrip.Nov03.deBruijnStrip_fillM13
#print axioms RH.DeBruijnStrip.Nov03.realRooted_mono
#print axioms RH.DeBruijnStrip.Nov03.deBruijnTransfer_of_strip
#print axioms RH.DeBruijnStrip.Nov03.realRooted_ray
#print axioms RH.DeBruijnStrip.Nov03.realRooted_of_zero_free
#print axioms RH.DeBruijnStrip.Nov03.realRooted_of_zero_free_of_contraction
#print axioms RH.DeBruijnStrip.Nov03.stripAt_of_zero_free
#print axioms RH.DeBruijnStrip.Nov03.lambdaT_le_of_zero_free
#print axioms RH.DeBruijnStrip.Nov03.lambda_cnv_le_of_zero_free
#print axioms RH.DeBruijnStrip.Nov03.lambdaT_le_eighth
#print axioms RH.DeBruijnStrip.Nov03.lambdaT_le_of_sevenEighths
#print axioms RH.DeBruijnStrip.Nov03.chain_ends_at_rh
#print axioms RH.DeBruijnStrip.Bridge.deBruijnTransfer
#print axioms RH.DeBruijnStrip.Bridge.realRooted_of_zero_free
#print axioms RH.DeBruijnStrip.Bridge.realRooted_of_sevenEighths
