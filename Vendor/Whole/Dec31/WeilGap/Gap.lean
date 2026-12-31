import Vendor.Whole.Dec31.WeilGap.ZeroSide
import Vendor.Whole.Dec31.WeilGap.Massless
import Vendor.Whole.Dec31.WeilGap.Injective
import Vendor.Whole.Dec31.WeilGap.Jensen
import Vendor.Whole.Dec31.WeilGap.Distinct

/-!
# Gap: the Weil form has a gap in every finite box, and the gap closes in infinite volume

`PROOF.md` §3 and the assembly. Tom, 2026-12-31: "Build the gap".

* `cosTransform_eq_zero_of_bottom_eq_zero`: if the bottom at level `x` were `0`, the `L¹` limit `θ` of a minimizing
  sequence (`RH.GroundExists.minimizingCompact`), a unit even `L²` function of the box, would have `θ̂(γ) = 0` at every
  ordinate: `ĝ_j(γ)² ≤ W_x(g_j) → 0` (`term_le_weilForm`).
* `bottom_pos`: with the distinct ordinates more than linear in number (`OrdinatesSuperlinear`, proved in
  `Distinct` from Zeta23's Theorem A, `Zeta23.thmA0`, and Riemann–von Mangoldt), the bottom is `> 0` at every level: such a `θ̂` is too small a function for so many zeros (`Jensen`) and an even function
  of the box with vanishing cosine transform is `0` (`Injective`), against `∫ θ² = 1`.
* `weil_gap`: the three facts together, with no hypothesis.

**What it teaches.** The Weil form at level `x` is a quantum system in a box of size `L = log x / 2` whose energy is read
at the zeros of `ζ`. In every finite box it has a gap: the zeros are too dense for a wave packet in the box to vanish at
all of them. As the box grows the gap closes, carried to zero by the kernel of `ξ`, the one state null on the whole line.
That is light's pattern in the tree (`RH.GravityLaw.FreeString.light_on_tables`): gapped in a box, massless in infinite
volume. What gaps the box is the density of the distinct zeros, `≫ T log T` by Theorem A; the count with multiplicity
would not do, since the form sees values at the zeros and never their orders.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology RH.Thesis

namespace RH.WeilGap

/-- **A null bottom would be a wave packet of the box vanishing at every ordinate.** If `bottom x = 0` at a level
`x > 1`, there is an even `θ ∈ L²` vanishing outside `[−log x/2, log x/2]`, with `∫ θ² = 1` and `θ̂(γ) = 0` at every
ordinate `γ`. -/
theorem packet_of_bottom_eq_zero {x : ℝ} (hx : 1 < x) (h : RH.GroundExists.bottom x = 0) :
    ∃ θ : ℝ → ℝ, MemLp θ 2 volume ∧ (∀ w, θ (-w) = θ w) ∧ (∀ w, Real.log x / 2 < |w| → θ w = 0) ∧
      ∫ w, θ w ^ 2 = 1 ∧ ∀ γ ∈ Ordinates, cosTransform θ γ = 0 := by
  obtain ⟨g, hg, hg1, hW⟩ := RH.GroundExists.exists_minimizing hx
  obtain ⟨φ, θ, hφ, h2, he, hs, hθ1, hL1⟩ := RH.GroundExists.minimizingCompact hx g hg hg1 hW
  have hθi : Integrable θ := RH.GroundExists.integrable_of_memLp_support h2 hs
  refine ⟨θ, h2, he, hs, hθ1, fun γ hγ => ?_⟩
  have hconv : Tendsto (fun j => cosTransform (g (φ j)) γ) atTop (𝓝 (cosTransform θ γ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hL1
    rw [Real.norm_eq_abs]
    exact RH.GroundExists.abs_cosTransform_sub_le (RH.GroundExists.window_integrable (hg _)) hθi γ
  have hWφ : Tendsto (fun j => weilForm x (g (φ j))) atTop (𝓝 0) := by
    rw [← h]; exact hW.comp hφ.tendsto_atTop
  have hle : cosTransform θ γ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' (hconv.pow 2) hWφ fun j => term_le_weilForm hx (hg _) hγ.2
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hle (sq_nonneg _))

/-- **A gap in every box, given the count.** With the distinct ordinates more than linear in number, the bottom of the
Weil form over unit windows is `> 0` at every level `x > 1`. -/
theorem bottom_pos_of_count (hS : OrdinatesSuperlinear) {x : ℝ} (hx : 1 < x) : 0 < RH.GroundExists.bottom x := by
  rcases (bottom_nonneg hx).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨θ, h2, he, hs, hθ1, hz⟩ := packet_of_bottom_eq_zero hx h.symm
  have h0 := cosTransform_eq_zero_of_ordinates hS (RH.GroundExists.integrable_of_memLp_support h2 hs) hs hz
  have := integral_sq_eq_zero_of_cosTransform h2 he hs h0
  linarith

/-- **A gap in every box**: the bottom of the Weil form over unit windows is `> 0` at every level `x > 1`. -/
theorem bottom_pos {x : ℝ} (hx : 1 < x) : 0 < RH.GroundExists.bottom x :=
  bottom_pos_of_count ordinatesSuperlinear hx

/-- **The Weil gap**, with no hypothesis: in every box the bottom of the Weil form is `> 0`; it does not rise as the box
grows; and it tends to `0` in infinite volume. -/
theorem weil_gap :
    (∀ x : ℝ, 1 < x → 0 < RH.GroundExists.bottom x) ∧
      (∀ x y : ℝ, 1 < y → y ≤ x → RH.GroundExists.bottom x ≤ RH.GroundExists.bottom y) ∧
      Tendsto RH.GroundExists.bottom atTop (𝓝 0) :=
  ⟨fun _ hx => bottom_pos hx, fun _ _ hy hyx => bottom_antitone hy hyx, bottom_tendsto_zero⟩

end RH.WeilGap
