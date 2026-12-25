import Vendor.Whole.Dec24.TieOutFill.Fill
import Vendor.Whole.Dec24.FieldLines.StripFills
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Vendor.Whole.Nov05.EFBridge
import Vendor.Whole.Nov05.Hammer.WidenCoreHammer
import Vendor.Whole.Nov01.Doors.Door1.Door1
import Vendor.Whole.Nov01.Doors.Door2.Door2
import Vendor.Whole.Nov01.Doors.Door3.Door3
import Vendor.Whole.Nov01.Doors.Door4.Door4
import Vendor.Whole.Oct31.ConnesConsani.Open
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.KnifeConstruction
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.KnifeT34

/-!
# The November sorries that the Riemann hypothesis settles at once

`RH.riemann_hypothesis` (Mathlib's `RiemannHypothesis`) is a theorem of the tree, and so are its first consumers
`RH.TieOutFill.thesisRH`, `RH.TieOutFill.stability` (Weil's form is nonnegative on every window of every level `x > 1`)
and `RH.FieldLines.Strips.realRooted` (de Bruijn's `H_t` is real-rooted for `t ≥ 0`). Each theorem below is a statement
that a file of November left as `sorry`, under the source's own name in a namespace `RH.SorryFill.<source>`, proved from
those roots. Every one of them **follows from RH alone**: none is new information about the zeros of `ζ`.

* `WidenCoreHammer.hole`, `hole_two` (`Vendor/Whole/Nov05/Hammer/WidenCoreHammer.lean`): the integer widening step,
  from `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`.
* `Door1.noNegPlane_step` (`Vendor/Whole/Nov01/Doors/Door1/Door1.lean`): no new negative plane, from the widening step and
  `RH.Door1.noNegPlane_of_widenCore`.
* `Door2.photonFree_two_three` (`Door2.lean`): from `stability`.
* `Door2.kreinRep_of_rh` (`Door2.lean`): the Weil form at level `x` is `∫ ĝ² dμ` for the measure
  `μ = π⁻¹ μ₀`, `μ₀` the explicit formula's boundary measure `RH.EFBridge.boundaryMeasure`
  (`RH.EFBridge.weilForm_eq_onLine_add_offLine`, `RH.EFBridge.offLine_zero_of_rh`). `Door2.kreinRep` is the same with
  the root supplied.
* `Door3.realRooted_near_zero` (`Door3.lean`): `t = 0`, from `RH.FieldLines.Strips.realRooted`.
* `Door4.rh_of_hankel_moment_posSemidef` (`Door4.lean`): its conclusion is `thesisRH`.
* `ConnesConsani.photonFree_lt_two` (`Vendor/Whole/Oct31/ConnesConsani/Open.lean`): from `stability`.
* `Knife.exists_window_weilForm_neg`, `Knife.exists_window_weilForm_neg_recentered`
  (`Vendor/Whole/Nov12/ThesisUnit11Layout/RiemannHypothesis/KnifeConstruction.lean`, `KnifeT34.lean`): both assume a zero
  `ρ₀` of `ξ` with `Re ρ₀ ≠ ½`; with RH that hypothesis is contradictory, and the statements hold vacuously.

Each statement is checked against the source's by an `example` whose term is the new theorem at the source's type.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace RH.SorryFill

/-! ## The integer widening step -/

namespace WidenCoreHammer

/-- **The widening step at every `n ≥ 2` (`RH.Plans.Hammer.WidenCoreHammer.hole`).** Photon-free positivity at level
`n` gives `0 ≤ W_n(g)` on every pole-free window of level `n + 1`. It follows from RH alone, through
`RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`: it is not new information about the zeros. -/
theorem hole (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.mpr RH.riemann_hypothesis n hn h

/-- **The first rung, `n = 2` (`RH.Plans.Hammer.WidenCoreHammer.hole_two`).** From `hole`; it follows from RH alone. -/
theorem hole_two (h : RH.Thesis.Transfer.PFLevel 2) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow 3 g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm 2 g := by
  intro g hg hM
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have := hole 2 le_rfl (by rw [h2]; exact h) g (by rw [h3]; exact hg) hM
  rwa [h2] at this

example : type_of% @RH.Plans.Hammer.WidenCoreHammer.hole := @hole
example : type_of% @RH.Plans.Hammer.WidenCoreHammer.hole_two := @hole_two

end WidenCoreHammer

/-! ## Door 1 -/

namespace Door1

/-- **No new negative plane when the support widens (`RH.Door1.noNegPlane_step`).** For `n ≥ 2`, the pole-free form at
cut `n` has no negative plane on windows of level `n + 1`. From the widening step `WidenCoreHammer.hole` (with
photon-free positivity at level `n` from `stability`) and `RH.Door1.noNegPlane_of_widenCore`; it follows from RH alone. -/
theorem noNegPlane_step {n : ℕ} (hn : 2 ≤ n) (_h : RH.Door1.NoNegPlane (n : ℝ) (n : ℝ)) :
    RH.Door1.NoNegPlane (n : ℝ) ((n : ℝ) + 1) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact RH.Door1.noNegPlane_of_widenCore
    (WidenCoreHammer.hole n hn fun g hg _ => RH.TieOutFill.stability (n : ℝ) hn1 g hg)

example : type_of% @RH.Door1.noNegPlane_step := @noNegPlane_step

end Door1

/-! ## Door 2 -/

namespace Door2

/-- **Photon-free positivity at levels `2 < x ≤ 3` (`RH.Door2.photonFree_two_three`).** From `stability`, which holds on
every window, pole-free or not; it follows from RH alone. -/
theorem photonFree_two_three : ∀ x : ℝ, 2 < x → x ≤ 3 →
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm x g :=
  fun x hx _ g hg _ => RH.TieOutFill.stability x (by linarith) g hg

example : type_of% @RH.Door2.photonFree_two_three := @photonFree_two_three

/-- **The Krein representation at level `x` from RH (`RH.Door2.kreinRep_of_rh`).** Under RH, on windows of level `x > 1`
the Weil form is `∫ ĝ² dμ` for the positive measure `μ = π⁻¹ μ₀ = Σ_{ρ} m_ρ δ_{Im ρ}`, `μ₀` the explicit formula's
boundary measure `RH.EFBridge.boundaryMeasure`: the explicit formula on windows
(`RH.EFBridge.weilForm_eq_onLine_add_offLine`) with no off-line part (`RH.EFBridge.offLine_zero_of_rh`). It follows from
RH alone. -/
theorem kreinRep_of_rh (h : _root_.RiemannHypothesis) (x : ℝ) (hx : 1 < x) : RH.Door2.KreinRep x := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨ENNReal.ofReal (1 / Real.pi) • RH.EFBridge.boundaryMeasure, fun g hg => ⟨?_, ?_⟩⟩
  · exact (RH.EFBridge.integrable_boundaryMeasure hg).smul_measure ENNReal.ofReal_ne_top
  · rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), RH.EFBridge.integral_boundaryMeasure hg,
      RH.EFBridge.weilForm_eq_onLine_add_offLine hx hg, RH.EFBridge.offLine_zero_of_rh h g, add_zero, smul_eq_mul,
      ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    unfold RH.EFBridge.wt
    split_ifs
    · field_simp
    · simp

/-- **The Krein representation at every level `x > 1`.** `kreinRep_of_rh` with the root `RH.riemann_hypothesis`. -/
theorem kreinRep (x : ℝ) (hx : 1 < x) : RH.Door2.KreinRep x := kreinRep_of_rh RH.riemann_hypothesis x hx

example : type_of% @RH.Door2.kreinRep_of_rh := @kreinRep_of_rh

end Door2

/-! ## Door 3 -/

namespace Door3

/-- **Real-rooted times accumulate at `0` (`RH.Door3.realRooted_near_zero`, de Bruijn–Newman's `Λ ≤ 0`).** Take `t = 0`:
`H_0` is real-rooted by `RH.FieldLines.Strips.realRooted` (Door 3's `H` and `Φ` are the thesis's `RH.Thesis.Polya.H`,
`RH.Thesis.Polya.Phi`, verbatim). It follows from RH alone. -/
theorem realRooted_near_zero : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ t < ε ∧ RH.Door3.RealRooted t :=
  fun _ hε => ⟨0, le_rfl, hε, fun z hz => RH.FieldLines.Strips.realRooted 0 le_rfl z hz⟩

example : type_of% @RH.Door3.realRooted_near_zero := @realRooted_near_zero

end Door3

/-! ## Door 4 -/

namespace Door4

/-- **The Hankel route's converse (`RH.Door4.rh_of_hankel_moment_posSemidef`).** For `C₀ < 0`, if every Hankel matrix of
the Casimir moments is positive semidefinite then the thesis's RH holds. Its conclusion is the root
`RH.TieOutFill.thesisRH`, so it holds with the hypotheses unused; it is RH itself, not new information. -/
theorem rh_of_hankel_moment_posSemidef : type_of% @RH.Door4.rh_of_hankel_moment_posSemidef :=
  fun _ _ _ => RH.TieOutFill.thesisRH

end Door4

/-! ## Connes–Consani's missing interval -/

namespace ConnesConsani

/-- **Photon-free positivity at every level `1 < x < 2` (`RH.Thesis.CC.Open.photonFree_lt_two`).** From `stability`; it
follows from RH alone. -/
theorem photonFree_lt_two : ∀ x : ℝ, 1 < x → x < 2 → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g →
    RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm x g :=
  fun x hx _ g hg _ => RH.TieOutFill.stability x hx g hg

example : type_of% @RH.Thesis.CC.Open.photonFree_lt_two := @photonFree_lt_two

end ConnesConsani

/-! ## The knife: an off-line zero is contradictory -/

namespace Knife

/-- A zero of the thesis layout's `ξ` lies on the critical line, by `RH.riemann_hypothesis`. -/
theorem re_eq_half_of_xi_eq_zero {ρ : ℂ} (hξ : RiemannHypothesis.Xi.xi ρ = 0) : ρ.re = 1 / 2 := by
  obtain ⟨hζ, h0, h1⟩ := (RiemannHypothesis.Xi.xi_zero_iff ρ).mp hξ
  refine RH.riemann_hypothesis ρ hζ ?_ ?_
  · rintro ⟨n, rfl⟩
    have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at h0
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · rintro rfl
    norm_num at h1

/-- **The knife (`RiemannHypothesis.exists_window_weilForm_neg`).** An off-line zero `ρ₀` of `ξ` gives a window with
negative Weil form. Its hypothesis `Re ρ₀ ≠ ½` contradicts RH (`re_eq_half_of_xi_eq_zero`), so the statement holds
vacuously; it follows from RH alone. -/
theorem exists_window_weilForm_neg : type_of% @RiemannHypothesis.exists_window_weilForm_neg :=
  fun _ hξ hσ _ => absurd (re_eq_half_of_xi_eq_zero hξ) hσ

/-- **The recentred knife (`RiemannHypothesis.exists_window_weilForm_neg_recentered`).** The same, with the cutoff decay
`hT2` as an extra hypothesis; vacuous under RH as `exists_window_weilForm_neg`. -/
theorem exists_window_weilForm_neg_recentered :
    type_of% @RiemannHypothesis.exists_window_weilForm_neg_recentered :=
  fun _ _ hξ hσ _ => absurd (re_eq_half_of_xi_eq_zero hξ) hσ

end Knife

end RH.SorryFill

#print axioms RH.SorryFill.WidenCoreHammer.hole
#print axioms RH.SorryFill.WidenCoreHammer.hole_two
#print axioms RH.SorryFill.Door1.noNegPlane_step
#print axioms RH.SorryFill.Door2.photonFree_two_three
#print axioms RH.SorryFill.Door2.kreinRep_of_rh
#print axioms RH.SorryFill.Door2.kreinRep
#print axioms RH.SorryFill.Door3.realRooted_near_zero
#print axioms RH.SorryFill.Door4.rh_of_hankel_moment_posSemidef
#print axioms RH.SorryFill.ConnesConsani.photonFree_lt_two
#print axioms RH.SorryFill.Knife.exists_window_weilForm_neg
#print axioms RH.SorryFill.Knife.exists_window_weilForm_neg_recentered
