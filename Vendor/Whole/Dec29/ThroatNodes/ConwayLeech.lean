import Vendor.Whole.Dec29.ThroatNodes.LatticeThroat24
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.KissingUniqueness
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.CE.GlobalRigidity
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierLeech
import Vendor.Whole.Dec24.PackingJoins.NiemeierOptimal

/-!
# ConwayLeech: the throat is minimal exactly at the Leech lattice

Tom 2026-12-29: "Conway uniqueness. Assemble the port's pieces into rootless even unimodular ⇒ isometric to Leech"; then "you sure we don't have
this".

**The tree has it.** Niemeier's theorem, the rootless class included, is proved in `Vendor/Whole/Dec24/NiemeierClasses/` (Tom's Niemeier job,
2026-12-24/25): `RH.NiemeierClasses.niemeier_class23` (an even unimodular lattice of `ℚ²⁴` without roots is isometric to `leechQ`),
`RH.NiemeierClasses.isometricR_leech` (the same for real lattices with the form `½ x · y`), and `niemeierR_existsUnique` (every even unimodular
lattice of `ℝ²⁴` is isometric to exactly one of the 24 classes). They use the port's three theorems by name:
`NiemeierRootless.minShell_ncard_eq_196560_of_even_unimodular_rootless`, `Uniqueness.BS81.kissing_configuration_unique_24_bs81` and
`CE.lattice_isometric_leech_of_contactSet_is_leech`.

`LatticeThroat24` works with the port's own lattices, `L : Submodule ℤ ℝ²⁴` with `EvenNormSq` and `Unimodular`, so here the same statement is
put in that form, by the same three port theorems and the tree's `RH.NiemeierClasses.shell2`, `shell2_eq`, and joined to the throat:

* **`shell_isKissing`**: the norm-2 shell of an even rootless lattice is a kissing configuration (`two_le_norm_of_evenNormSq_rootless`).
* **`conway_leech`**: every rootless even unimodular lattice of `ℝ²⁴` (port form) is isometric to the Leech lattice; the tree's `isometricR_leech`
  in the port's coordinates.
* **`rootless_of_isometric_leech`**, **`rootless_iff_isometric_leech`**: the converse, so for these lattices rootless means Leech.
* **`lat_throat_minimal_iff_leech`**: the throat over an even unimodular lattice of `ℝ²⁴` equals the Leech throat, its minimum, exactly when the
  lattice is isometric to the Leech lattice.
* **`throat_minimal_iff_optimal`**: for an even unimodular lattice `A` of `ℚ²⁴`, the throat over `latR A` is minimal exactly when `latR A` carries a
  sphere packing of the optimal density, by `RH.PackingJoins.optimal_iff_rootless` and `RH.NiemeierClasses.rR_latR`;
  **`niemeier_throat_class23`**: among the 24 Niemeier classes `classLat i`, exactly when `i = 23` (`RH.PackingJoins.niemeier_optimal_iff`). The
  throat's minimiser and the densest packing are one lattice.

**What it teaches.** The throat over an even unimodular lattice of `ℝ²⁴` is the Leech throat plus the root count times one positive amount, and
the rootless lattices are the Leech lattice alone. So among the 24 Niemeier classes of `niemeierR_existsUnique` the throat has a unique minimiser,
the class of `leechQ`, at every pair of dilations.

**What it does not say.** Nothing about the Leech lattice that the tree did not have; the new statement is the last one, the throat's minimum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24 (EvenNormSq Unimodular Rootless LeechLattice leech_rootless)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- **The norm-2 shell of an even rootless lattice is a kissing configuration.** -/
theorem shell_isKissing {L : Submodule ℤ ℝ²⁴} [DiscreteTopology L] (hE : EvenNormSq L) (hR : Rootless L) :
    CE.IsKissingConfiguration (RH.NiemeierClasses.shell2 L) := by
  refine ⟨?_, fun x hx => hx.2, fun x y hx hy hxy => ?_⟩
  · rw [RH.NiemeierClasses.shell2_eq]
    exact (NiemeierRootless.finite_minShell L).to_subtype
  · have hmem : x - y ∈ L := L.sub_mem hx.1 hy.1
    have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    exact two_le_norm_of_evenNormSq_rootless L hE hR (x - y) hmem hne

/-- **Conway: every rootless even unimodular lattice of `ℝ²⁴` is isometric to the Leech lattice.** -/
theorem conway_leech {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (hR : Rootless L) :
    ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' (L : Set ℝ²⁴) = (LeechLattice : Set ℝ²⁴) := by
  haveI := RH.PlaneJoins.discrete_of_even hE
  have hZ : IsZLattice ℝ L := IsZLatticeOfUnimodular.isZLattice_of_unimodular_work (L := L) hU
  haveI := hZ
  have hcard : (RH.NiemeierClasses.shell2 L).ncard = 196560 := by
    rw [RH.NiemeierClasses.shell2_eq]
    exact NiemeierRootless.minShell_ncard_eq_196560_of_even_unimodular_rootless L hE hU hR
  obtain ⟨e₁, he₁⟩ := SPPort.SpherePacking.Dim24.Uniqueness.BS81.kissing_configuration_unique_24_bs81 (RH.NiemeierClasses.shell2 L)
    (shell_isKissing hE hR) hcard
  exact CE.lattice_isometric_leech_of_contactSet_is_leech hZ hU ⟨e₁, he₁⟩

/-- **And conversely**: a lattice isometric to the Leech lattice has no roots. -/
theorem rootless_of_isometric_leech {L : Submodule ℤ ℝ²⁴} (h : ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' (L : Set ℝ²⁴) = (LeechLattice : Set ℝ²⁴)) :
    Rootless L := by
  obtain ⟨e, he⟩ := h
  intro v hv hv0 hv2
  have h1 : e v ∈ (LeechLattice : Set ℝ²⁴) := he ▸ Set.mem_image_of_mem e hv
  have h2 : e 0 ∈ (LeechLattice : Set ℝ²⁴) := he ▸ Set.mem_image_of_mem e (L.zero_mem)
  have hmem : e v - e 0 ∈ LeechLattice := LeechLattice.sub_mem h1 h2
  have hne : e v - e 0 ≠ 0 := sub_ne_zero.2 fun h => hv0 (e.injective h)
  have hnorm : ‖e v - e 0‖ = ‖v‖ := by
    rw [← dist_eq_norm, e.dist_eq, dist_eq_norm, sub_zero]
  exact leech_rootless (e v - e 0) hmem hne (by rw [hnorm, hv2])

/-- **For even unimodular lattices of `ℝ²⁴`, rootless means Leech.** -/
theorem rootless_iff_isometric_leech {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) :
    Rootless L ↔ ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' (L : Set ℝ²⁴) = (LeechLattice : Set ℝ²⁴) :=
  ⟨conway_leech hE hU, rootless_of_isometric_leech⟩

/-- **The throat is minimal exactly at the Leech lattice**: over an even unimodular lattice of `ℝ²⁴` it equals the Leech throat, its minimum, exactly
when the lattice is isometric to the Leech lattice; and then at every pair of dilations. -/
theorem lat_throat_minimal_iff_leech {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (a b : ℝ) :
    (latThroat L a b = leechThroat a b ↔ ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' (L : Set ℝ²⁴) = (LeechLattice : Set ℝ²⁴)) ∧
      leechThroat a b ≤ latThroat L a b :=
  ⟨(lat_throat_minimal_iff_rootless hE hU a b).1.trans (rootless_iff_isometric_leech hE hU), leech_throat_le hE hU a b⟩

/-- **The throat is minimal exactly where the packing is optimal**: for an even unimodular lattice `A` of `ℚ²⁴`. -/
theorem throat_minimal_iff_optimal {A : AddSubgroup RH.NiemeierClasses.V24} (hA : RH.NiemeierClasses.GoodLatN A) (a b : ℝ) :
    latThroat (RH.NiemeierClasses.latR A) a b = leechThroat a b ↔
      ∃ S : SPPort.PeriodicSpherePacking 24, S.centers = (RH.NiemeierClasses.latR A : Set ℝ²⁴) ∧
        S.density = SPPort.SpherePackingConstant 24 := by
  rw [RH.PackingJoins.optimal_iff_rootless hA, ← RH.NiemeierClasses.rR_latR (A := A) 1]
  exact lat_throat_eq_leech_iff (RH.NiemeierClasses.evenNormSq_latR hA) (RH.NiemeierClasses.unimodular_latR hA) a b

/-- **Among the 24 Niemeier lattices the throat is minimal exactly at class 23**, the rootless class, the one whose packing is optimal. -/
theorem niemeier_throat_class23 (i : Fin 24) (a b : ℝ) :
    latThroat (RH.NiemeierClasses.latR (RH.NiemeierClasses.classLat i)) a b = leechThroat a b ↔ i = 23 :=
  (throat_minimal_iff_optimal (RH.NiemeierClasses.classLat_goodLatN i) a b).trans (RH.PackingJoins.niemeier_optimal_iff i)

end RH.ThroatNodes
