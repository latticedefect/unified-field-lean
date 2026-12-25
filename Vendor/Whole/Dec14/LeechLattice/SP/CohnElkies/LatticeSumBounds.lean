-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/CohnElkies/LatticeSumBounds.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.Prereqs  -- PORT: was `public import SpherePacking.CohnElkies.Prereqs`
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.LPBoundSummability  -- PORT: was `public import SpherePacking.CohnElkies.LPBoundSummability`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Lattice sum bounds for the Cohn-Elkies argument

This file isolates the pointwise estimate that bounds the real lattice sum
`∑' ℓ, (f (x - y + ℓ)).re` by the diagonal contribution when `x = y`, and by `0` otherwise.

It is used both in the LP bound (`SpherePacking.CohnElkies.LPBound`) and in the equality-case
analysis.
-/

open scoped BigOperators SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

namespace SpherePacking.CohnElkies

variable {d : ℕ}
variable {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}

section FundamentalDomain

variable {P : PeriodicSpherePacking d}
variable {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Pointwise bound on the lattice sum appearing in the Cohn-Elkies argument. -/
lemma lattice_sum_re_le_ite (hP : P.separation = 1)  -- PORT: dropped `public`
    (hD_unique_covers : ∀ x, ∃! g : P.lattice, g +ᵥ x ∈ D)
    (hCohnElkies₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≥ 1 → (f x).re ≤ 0)
    (x y : ↑(P.centers ∩ D)) :
    (∑' ℓ : P.lattice,
          (f ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) +
            (ℓ : EuclideanSpace ℝ (Fin d)))).re)
      ≤ ite (x = y) (f 0).re 0 := by
  -- If `x,y ∈ D` and `x + ℓ = y`, then `ℓ = 0` by uniqueness of the cover of `y`.
  have hℓ_eq_zero_of_vadd_eq {x y : ↑(P.centers ∩ D)} {ℓ : P.lattice}
      (hxy :
        (x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)) =
          (y : EuclideanSpace ℝ (Fin d))) :
      ℓ = 0 := by
    obtain ⟨g0, -, hg0_unique⟩ := hD_unique_covers (y : EuclideanSpace ℝ (Fin d))
    have hy0 : (0 : P.lattice) +ᵥ (y : EuclideanSpace ℝ (Fin d)) ∈ D := by
      simpa [Submodule.vadd_def] using y.property.2
    have hyℓ : (-ℓ : P.lattice) +ᵥ (y : EuclideanSpace ℝ (Fin d)) ∈ D := by
      have hEq : ((-ℓ : P.lattice) : EuclideanSpace ℝ (Fin d)) + (y : EuclideanSpace ℝ (Fin d)) =
          (x : EuclideanSpace ℝ (Fin d)) := by
        have hx : (x : EuclideanSpace ℝ (Fin d)) =
            (y : EuclideanSpace ℝ (Fin d)) - (ℓ : EuclideanSpace ℝ (Fin d)) :=
          eq_sub_of_add_eq hxy
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx.symm
      have :
          ((-ℓ : P.lattice) : EuclideanSpace ℝ (Fin d)) +
              (y : EuclideanSpace ℝ (Fin d)) ∈ D := by
        rw [hEq]
        exact x.property.2
      simpa [Submodule.vadd_def] using this
    have : (-ℓ : P.lattice) = 0 :=
      (hg0_unique (-ℓ) hyℓ).trans (hg0_unique 0 hy0).symm
    simpa using neg_eq_zero.mp this
  by_cases hxy : x = y
  · subst hxy
    have hs :
        Summable fun ℓ : P.lattice => (f (ℓ : EuclideanSpace ℝ (Fin d))).re := by
      simpa [zero_add] using
        (SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate_re
          (Λ := P.lattice) (f := f) (a := (0 : EuclideanSpace ℝ (Fin d))))
    have hsplit := hs.tsum_eq_add_tsum_ite (0 : P.lattice)
    have htail :
        (∑' ℓ : P.lattice,
            ite (ℓ = (0 : P.lattice)) 0
              (f (ℓ : EuclideanSpace ℝ (Fin d))).re) ≤ 0 := by
      refine tsum_nonpos ?_
      intro ℓ
      by_cases hℓ : ℓ = 0
      · simp [hℓ]
      · have hxℓ : (x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)) ∈ P.centers := by
          simpa [add_comm] using P.lattice_action ℓ.property x.property.1
        have hneq :
            (x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)) ≠
              (x : EuclideanSpace ℝ (Fin d)) := by
          intro h
          exact (iff_false_intro hℓ).mp (hℓ_eq_zero_of_vadd_eq h)
        have hdist : P.separation ≤ dist
            ((x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)))
            (x : EuclideanSpace ℝ (Fin d)) :=
          P.centers_dist' _ _ hxℓ x.property.1 hneq
        have hnorm : (1 : ℝ) ≤ ‖(ℓ : EuclideanSpace ℝ (Fin d))‖ := by
          have : (1 : ℝ) ≤ dist
              ((x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)))
              (x : EuclideanSpace ℝ (Fin d)) := by
            simpa [hP] using hdist
          simpa [dist_eq_norm, add_sub_cancel_left] using this
        have hle : (f (ℓ : EuclideanSpace ℝ (Fin d))).re ≤ 0 :=
          hCohnElkies₁ (ℓ : EuclideanSpace ℝ (Fin d)) (by simpa [ge_iff_le] using hnorm)
        simp [hℓ, hle]
    have hsum_le :
        (∑' ℓ : P.lattice, (f (ℓ : EuclideanSpace ℝ (Fin d))).re) ≤ (f 0).re := by
      rw [hsplit]
      simpa using add_le_add_left htail (f 0).re
    simpa using hsum_le
  · have hnonpos :
        ∀ ℓ : P.lattice,
          (f ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) +
            (ℓ : EuclideanSpace ℝ (Fin d)))).re ≤ 0 := by
      intro ℓ
      have hy0 : (y : EuclideanSpace ℝ (Fin d)) ∈ P.centers := y.property.1
      have hxℓ : (x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)) ∈ P.centers := by
        simpa [add_comm] using P.lattice_action ℓ.property x.property.1
      have hneq :
          (x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)) ≠
            (y : EuclideanSpace ℝ (Fin d)) := by
        intro h
        have : ℓ = 0 := hℓ_eq_zero_of_vadd_eq (x := x) (y := y) (ℓ := ℓ) h
        subst this
        exact hxy (Subtype.ext (by simpa using h))
      have hdist : P.separation ≤ dist
          ((x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)))
          (y : EuclideanSpace ℝ (Fin d)) :=
        P.centers_dist' _ _ hxℓ hy0 hneq
      have hnorm : (1 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin d)) +
          (ℓ : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ := by
        have : (1 : ℝ) ≤ dist
            ((x : EuclideanSpace ℝ (Fin d)) + (ℓ : EuclideanSpace ℝ (Fin d)))
            (y : EuclideanSpace ℝ (Fin d)) := by
          simpa [hP] using hdist
        simpa [dist_eq_norm] using this
      have hle :
          (f ((x : EuclideanSpace ℝ (Fin d)) +
              (ℓ : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))).re ≤ 0 :=
        hCohnElkies₁ _ (by simpa [ge_iff_le] using hnorm)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hle
    have : (∑' ℓ : P.lattice,
        (f ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) +
          (ℓ : EuclideanSpace ℝ (Fin d)))).re) ≤ 0 :=
      tsum_nonpos hnonpos
    simpa [hxy] using this

end FundamentalDomain

end SpherePacking.CohnElkies

end SPPort  -- PORT: see the namespace line
