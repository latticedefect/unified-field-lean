import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

open MeasureTheory StatementsV3 WithLp
open scoped RealInnerProductSpace

noncomputable section
namespace R35.HaarKernel

abbrev G := SUN 2
abbrev H := sunHaar 2
abbrev L := Lp ℝ 2 H
abbrev K := C(G × G, ℝ)
abbrev embed : C(G, ℝ) →L[ℝ] L := ContinuousMap.toLp 2 H ℝ

theorem embed_inner (u : C(G, ℝ)) (f : L) : ⟪embed u, f⟫ = ∫ t, u t * f t ∂H := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.coeFn_toLp (p := 2) (𝕜 := ℝ) H] with t ht
  change embed u t = u t at ht
  rw [ht, Real.inner_apply]

theorem embed_sq (u : C(G, ℝ)) : ‖embed u‖ ^ 2 = ∫ t, u t ^ 2 ∂H := by
  rw [← real_inner_self_eq_norm_sq, embed_inner]
  apply integral_congr_ae
  filter_upwards [u.coeFn_toLp (p := 2) (𝕜 := ℝ) H] with t ht
  change embed u t = u t at ht
  rw [ht, sq]

def unit : L := embed 1
def mean : L →L[ℝ] ℝ := innerSL ℝ unit
def lift : ℝ →L[ℝ] L := (ContinuousLinearMap.id ℝ ℝ).smulRight unit

theorem mean_eq (f : L) : mean f = ∫ t, f t ∂H := by
  change ⟪embed 1, f⟫ = _
  simp [embed_inner]

theorem mean_embed (u : C(G, ℝ)) : mean (embed u) = ∫ t, u t ∂H := by
  rw [mean_eq]
  exact integral_congr_ae (u.coeFn_toLp (p := 2) (𝕜 := ℝ) H)

theorem mean_unit : mean unit = 1 := by
  rw [unit, mean_embed]
  simp

theorem norm_unit : ‖unit‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, one_pow]
  exact mean_unit

theorem norm_lift (r : ℝ) : ‖lift r‖ = ‖r‖ := by
  change ‖r • unit‖ = _
  rw [norm_smul, norm_unit, mul_one]

theorem mean_lift (r : ℝ) : mean (lift r) = r := by
  change mean (r • unit) = _
  rw [map_smul, mean_unit, smul_eq_mul, mul_one]

/-- The second summand consists of all square-integrable functions of Haar mean zero. -/
abbrev Z := mean.ker
abbrev SumL := WithLp 2 (ℝ × Z)
def inc : Z →L[ℝ] L := Z.subtypeL
def center : L →L[ℝ] Z :=
  ((ContinuousLinearMap.id ℝ L) - lift.comp mean).codRestrict Z (by
    intro f
    change mean (f - lift (mean f)) = 0
    rw [map_sub, mean_lift, sub_self])

theorem inc_center (f : L) : inc (center f) = f - lift (mean f) := rfl
theorem mean_inc (z : Z) : mean (inc z) = 0 := z.property

theorem pythagoras (f : L) : ‖mean f‖ ^ 2 + ‖center f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hi : ⟪f, lift (mean f)⟫ = mean f * mean f := by
    rw [real_inner_comm]
    change ⟪mean f • unit, f⟫ = _
    rw [real_inner_smul_left]
    rfl
  change ‖mean f‖ ^ 2 + ‖f - lift (mean f)‖ ^ 2 = _
  rw [norm_sub_sq_real, hi, norm_lift, Real.norm_eq_abs, sq_abs]
  ring

theorem mean_le (f : L) : ‖mean f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← pythagoras]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem center_le (f : L) : ‖center f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← pythagoras]
  exact le_add_of_nonneg_left (sq_nonneg _)

def pack : L →L[ℝ] SumL :=
  (prodContinuousLinearEquiv 2 ℝ ℝ Z).symm.toContinuousLinearMap.comp (mean.prod center)

def unpack : SumL →L[ℝ] L :=
  lift.comp (fstL 2 ℝ ℝ Z) + inc.comp (sndL 2 ℝ ℝ Z)

theorem unpack_pack (f : L) : unpack (pack f) = f := by
  change lift (mean f) + inc (center f) = f
  rw [inc_center, add_sub_cancel]

theorem pack_unpack (z : SumL) : pack (unpack z) = z := by
  have he : mean (unpack z) = z.fst := by
    change mean (lift z.fst + inc z.snd) = _
    rw [map_add, mean_lift, mean_inc, add_zero]
  apply WithLp.ofLp_injective 2
  exact Prod.ext he (Subtype.ext (show inc (center (unpack z)) = inc z.snd by
    rw [inc_center, he]
    change (lift z.fst + inc z.snd) - lift z.fst = _
    abel))

theorem norm_pack (f : L) : ‖pack f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [prod_norm_sq_eq_of_L2]
  exact pythagoras f

end R35.HaarKernel
