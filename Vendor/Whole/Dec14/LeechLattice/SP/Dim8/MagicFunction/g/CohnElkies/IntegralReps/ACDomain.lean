-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/IntegralReps/ACDomain.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Vendor.Whole.Dec14.LeechLattice.SP.Basic.Domains.RightHalfPlane  -- PORT: was `public import SpherePacking.Basic.Domains.RightHalfPlane`
import Mathlib.Analysis.SpecialFunctions.Exp  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Exp`
import Mathlib.Analysis.Normed.Module.Connected  -- PORT: was `public import Mathlib.Analysis.Normed.Module.Connected`
import Mathlib.LinearAlgebra.Complex.FiniteDimensional  -- PORT: was `public import Mathlib.LinearAlgebra.Complex.FiniteDimensional`

import Mathlib.Tactic.FunProp

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Analytic continuation domain

This file defines the right-half-plane domain
`U = {u : ℂ | 0 < re u} \ {2}` used for analytic continuation in the integral representations for
Viazovska's magic function.

## Main definitions
* `MagicFunction.g.CohnElkies.IntegralReps.ACDomain`

## Main statements
* `MagicFunction.g.CohnElkies.IntegralReps.ACDomain_isPreconnected`
-/

namespace MagicFunction.g.CohnElkies.IntegralReps

open scoped Topology
open Real Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open SpherePacking

/-- The analytic continuation domain `U = {u : ℂ | 0 < re u} \ {2}`. -/
def ACDomain : Set ℂ := rightHalfPlane \ {2}  -- PORT: dropped `@[expose]`, dropped `public`

/-- The analytic continuation domain `ACDomain` is preconnected. -/
lemma ACDomain_isPreconnected : IsPreconnected ACDomain := by  -- PORT: dropped `public`
  -- We use a homeomorphism `ℂ ≃ₜ {u : ℂ // 0 < u.re}` to reduce to connectedness of the
  -- complement of a singleton in `ℂ`.
  let z2 : {u : ℂ // 0 < u.re} := ⟨(2 : ℂ), by simp⟩
  let h₃ : (Set.Ioi (0 : ℝ) × ℝ) ≃ₜ {u : ℂ // 0 < u.re} :=
    { toEquiv :=
        { toFun := fun p =>
            ⟨(p.1 : ℝ) + p.2 * Complex.I, by
              have hp : (0 : ℝ) < (p.1 : ℝ) := p.1.2
              simpa using hp⟩
          invFun := fun z => (⟨z.1.re, z.2⟩, z.1.im)
          left_inv := by
            rintro ⟨x, y⟩
            ext <;> simp
          right_inv := by
            rintro ⟨z, hz⟩
            apply Subtype.ext
            simp [Complex.re_add_im] }
      continuous_toFun := by
        refine
            (show Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => (p.1 : ℝ) + p.2 * Complex.I) by
              fun_prop).subtype_mk fun p => by
            have hp : (0 : ℝ) < (p.1 : ℝ) := p.1.2
            simpa using hp
      continuous_invFun := by
        fun_prop }
  let h : ℂ ≃ₜ {u : ℂ // 0 < u.re} :=
    (Complex.equivRealProdCLM.toHomeomorph.trans
          ((Real.expOrderIso.toHomeomorph).prodCongr (Homeomorph.refl ℝ))).trans h₃
  have hpre : IsPreconnected ({z2}ᶜ : Set {u : ℂ // 0 < u.re}) := by
    have hconn : IsConnected ({h.symm z2}ᶜ : Set ℂ) :=
      isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) (h.symm z2)
    have himage :
        h '' ({h.symm z2}ᶜ : Set ℂ) = ({z2}ᶜ : Set {u : ℂ // 0 < u.re}) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ≠ h.symm z2 := by simpa using hx
        have : h x ≠ z2 := by
          intro hz
          exact hx' (by simpa using congrArg h.symm hz)
        simpa using this
      · intro hz
        refine ⟨h.symm z, ?_, by simp⟩
        simpa
    simpa [himage] using (hconn.isPreconnected.image h h.continuous.continuousOn)
  have hval :
      ((Subtype.val : {u : ℂ // 0 < u.re} → ℂ) '' ({z2}ᶜ :
          Set {u : ℂ // 0 < u.re})) = ACDomain := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ≠ z2 := by
        simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hz
      refine ⟨z.2, ?_⟩
      simpa using fun hEq => hz' (Subtype.ext hEq)
    · rintro hu
      have hu_re : 0 < u.re := by
        simpa [rightHalfPlane] using hu.1
      have hu_ne2 : u ≠ (2 : ℂ) := by
        simpa using hu.2
      refine ⟨⟨u, hu_re⟩, ?_, rfl⟩
      have : (⟨u, hu_re⟩ : {u : ℂ // 0 < u.re}) ≠ z2 := fun hEq =>
        hu_ne2 (congrArg Subtype.val hEq)
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using this
  simpa [hval] using
    (hpre.image (Subtype.val : {u : ℂ // 0 < u.re} → ℂ) continuous_subtype_val.continuousOn)

end MagicFunction.g.CohnElkies.IntegralReps

end SPPort  -- PORT: see the namespace line
