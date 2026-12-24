import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.SchurJunction

/-!
# First and second Haar moments of a conjugation junction

PORT: rebuilt here. Seth Wilson's `YMCentre/Toy2D/NeutralMultiplicity.lean` is not on disk; the names are
the ones his `LossFrame.lean` applies and his `LossAudit.lean` lists, and the proofs were written for this
tree from the tree's `schur_junction_native` at spins 1 and 2.

The average over `g` of the trace of `g U g⁻¹ V` and of its square. `R35.Loss.framed_square` uses both to
reduce a squared trace in any direction to radial moments.
-/

set_option autoImplicit false

noncomputable section

namespace YMCentre.Toy2D.NeutralMultiplicity

open StatementsV3 MeasureTheory YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

/-- The normalized trace of `g U g⁻¹ V`. -/
def junctionTrace (U V g : SUN 2) : ℝ := halfReTr (g * U * g⁻¹ * V)

/-- The junction trace minus its Haar mean. -/
def centeredJunction (U V g : SUN 2) : ℝ := junctionTrace U V g - halfReTr U * halfReTr V

private theorem continuous_junctionTrace (U V : SUN 2) : Continuous (junctionTrace U V) :=
  continuous_halfReTr.comp
    (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)

private theorem chiK_one (U : SUN 2) : chiK 1 U = 2 * halfReTr U := by
  simp [chiK, Polynomial.Chebyshev.U_one]

theorem haar_junctionTrace_mean (U V : SUN 2) :
    (∫ g, junctionTrace U V g ∂sunHaar 2) = halfReTr U * halfReTr V := by
  have h := schur_junction_native 1 U V
  simp only [chiK_one, integral_const_mul] at h
  change 2 * (∫ g, junctionTrace U V g ∂sunHaar 2) = _ at h
  push_cast at h
  linarith

theorem haar_junctionTrace_sq (U V : SUN 2) :
    (∫ g, junctionTrace U V g ^ 2 ∂sunHaar 2) =
      halfReTr U ^ 2 * halfReTr V ^ 2 + (1 - halfReTr U ^ 2) * (1 - halfReTr V ^ 2) / 3 := by
  have h := schur_junction_native 2 U V
  have hi : Integrable (fun g => 4 * junctionTrace U V g ^ 2) (sunHaar 2) :=
    integrable_sunHaar (continuous_const.mul ((continuous_junctionTrace U V).pow 2))
  simp only [chiK_two] at h
  change (∫ g, (4 * junctionTrace U V g ^ 2 - 1) ∂sunHaar 2) = _ at h
  rw [integral_sub hi (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h
  push_cast at h
  linarith

theorem haar_centeredJunction_mean (U V : SUN 2) :
    (∫ g, centeredJunction U V g ∂sunHaar 2) = 0 := by
  unfold centeredJunction
  rw [integral_sub (integrable_sunHaar (continuous_junctionTrace U V)) (integrable_const _),
    haar_junctionTrace_mean, integral_const, probReal_univ, one_smul, sub_self]

theorem haar_centeredJunction_sq (U V : SUN 2) :
    (∫ g, centeredJunction U V g ^ 2 ∂sunHaar 2) =
      (1 - halfReTr U ^ 2) * (1 - halfReTr V ^ 2) / 3 := by
  have hj := integrable_sunHaar (continuous_junctionTrace U V)
  have hs : Integrable (fun g => junctionTrace U V g ^ 2) (sunHaar 2) :=
    integrable_sunHaar ((continuous_junctionTrace U V).pow 2)
  have he (g : SUN 2) : centeredJunction U V g ^ 2 = (junctionTrace U V g ^ 2 -
      (2 * (halfReTr U * halfReTr V)) * junctionTrace U V g) + (halfReTr U * halfReTr V) ^ 2 := by
    unfold centeredJunction; ring
  simp_rw [he]
  rw [integral_add (f := fun g => junctionTrace U V g ^ 2 -
      (2 * (halfReTr U * halfReTr V)) * junctionTrace U V g)
      (hs.sub (hj.const_mul _)) (integrable_const _),
    integral_sub hs (hj.const_mul _), integral_const_mul, haar_junctionTrace_sq,
    haar_junctionTrace_mean, integral_const, probReal_univ, one_smul]
  ring

end YMCentre.Toy2D.NeutralMultiplicity
