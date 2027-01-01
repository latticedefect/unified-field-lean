import Vendor.Whole.Jan01.FromSymmetry.Bend
import Vendor.Whole.Jan01.LeadJoins.Across

/-!
# The join with `across_iff`, and the axioms of the folder

* **`flux_across`**: where a law that is a form, turns with the frame and reads the curvature is zero, every plane bends as much as the plane across from it (`RH.LeadJoins.across_iff`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.FromSymmetry

open Finset Matrix RH.CascadeBoxes
attribute [-instance] Classical.decEq Classical.propDecidable

/-- **Zero flux, and the plane across.** -/
theorem flux_across (i₀ : Fin 4) {Φ : Flux} (hF : IsForm Φ) (hQ : ∀ M ∈ Lorentz i₀, TurnsForm Φ M)
    (reads : ∃ a r, ∃ R : Alg 4, Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) ≠ Φ a (fun i => ax (r i)) 0)
    (R : Curv) (h : ∀ a (r : Fin 3 → Fin 4), Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) = 0) :
    RH.LeadJoins.acrossL (lz i₀) R.1 = RH.LeadJoins.acrossR (lz i₀) R.1 := by
  have hε := lz_sq i₀
  obtain ⟨α, l, k⟩ := natural_einstein i₀ hF hQ
  have hα : α ≠ 0 := fun h0 => by
    obtain ⟨a, r, T, hT⟩ := reads
    refine hT (blind hε hF T ?_ a r)
    have z : star (lz i₀) Φ 0 = _ := k 0
    rw [k T, z, h0]; simp
  have s := (star_zero_iff hε hF (show R.1 ∈ Alg 4 from R.2)).2 h
  have k' : star (lz i₀) Φ R.1 = _ := k R
  rw [k'] at s
  refine (RH.LeadJoins.across_iff hε R).2 ⟨-(-(α / 2) * scal (lz i₀) R.1 + l) / α, fun b d => ?_⟩
  have e := congrFun (congrFun s b) d
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, diagonal_apply] at e
  rw [← ric_four]
  by_cases hbd : b = d
  · rw [if_pos hbd] at e ⊢; field_simp; linarith
  · rw [if_neg hbd, mul_zero, add_zero] at e; rw [if_neg hbd]; exact (mul_eq_zero.1 e).resolve_left hα

end RH.FromSymmetry

#print axioms RH.FromSymmetry.planes_make_all
#print axioms RH.FromSymmetry.two_numbers
#print axioms RH.FromSymmetry.enough_special
#print axioms RH.FromSymmetry.enough_lorentz
#print axioms RH.FromSymmetry.law_kept
#print axioms RH.FromSymmetry.covariant_three_numbers
#print axioms RH.FromSymmetry.three_numbers_covariant
#print axioms RH.FromSymmetry.empty_is_einstein
#print axioms RH.FromSymmetry.what_keeping_adds
#print axioms RH.FromSymmetry.form_affine
#print axioms RH.FromSymmetry.flux_einstein
#print axioms RH.FromSymmetry.natural_einstein
#print axioms RH.FromSymmetry.natural_empty
#print axioms RH.FromSymmetry.bend_empty
#print axioms RH.FromSymmetry.flux_across
