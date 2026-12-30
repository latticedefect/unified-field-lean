import Vendor.Whole.Dec29.PentagonFour.Motions
import Vendor.Whole.Dec29.PentagonFour.OwnCheck

/-!
# The regular pentagon in four congruent connected parts

Tom, 2026-12-29: "a regular pentagon can be partitioned into 4 congruent connected polygonal pieces"; "prove it in lean and wire it".

**What the tree had**, used here by name: dtq1997's exact checker and its soundness (`Pentagon.checkFullDissection_sound`, Apache-2.0, in this
folder), the contact check (`isPathConnected_of_links`), the two motions and their drift (`Motions.lean`), and the obstruction
(`Obstruction.lean`).

* `ownPart`: our part, 493 convex polygons with corners in `ℤ[φ]/8` (`OwnPieces.lean`). The cut was searched for here, from the two motions
  alone: the pentagon's five sides and its mirror, moved about by them, make the lines; which cells belong to one part is a covering
  problem, and a cut was kept when the part hung together.
* **`own_cut`**: its four places, as it stands, turned by 144° about `turnCenter`, reflected, and both, cover the regular pentagon point for
  point, and their interiors are disjoint.
* **`own_connected`**: the part is path-connected; so is each of the four.
* **`pentagon_four_connected`**: there are a compact, path-connected finite union of convex polygons and four motions of the plane whose
  images of it cut the regular pentagon.
* **`pentagon_four`**: that, and the reason the motions are what they are: in every cut into four some part is placed by no symmetry of the
  pentagon; the turn here has its pivot off the mirror, `1/(4φ)` from the centre; turn, reflect, turn, reflect drifts by `√5/4`.

**What it does not say.** The 493 polygons of a part make 171 regions that meet each other at points only. A part whose interior is connected,
one polygon in the usual sense, is not known; the notes of github.com/cat-state/pent rule it out for convex polygons and for polygons of
at most twenty sides, which is not checked here.

**Credit.** That the pentagon has a cut into four with these motions is dtq1997's (github.com/dtq1997/polygon-dissection, 2026-12-21). That the
part can be connected was found first at github.com/cat-state/pent (2026-12-29). Their data are not used: the cut here is another one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PentagonFour

open Set Pentagon
open scoped goldenRatio

/-- Our part of the pentagon. -/
def ownPart : Set Plane := prototypePartOf ownRaw

theorem ownPart_eq : ownPart = unionOf ownRaw := by
  ext x; simp [ownPart, prototypePartOf, prototypePolygonsOf, unionOf, evalPoly]

theorem ownPart_compact : IsCompact ownPart := by
  have hfin : ({p | p ∈ prototypePolygonsOf ownRaw} : Set (List Plane)).Finite := List.finite_toSet _
  exact hfin.isCompact_biUnion fun p _ => isCompact_closedPolygon p

/-- **The part is in one piece.** -/
theorem own_connected : IsPathConnected ownPart := by
  rw [ownPart_eq]; exact isPathConnected_of_links own_links

/-- **Four places of the part cut the pentagon.** -/
theorem own_cut : (⋃ i, partIsometry i '' ownPart) = regularPentagon ∧
    Pairwise fun i j => Disjoint (interior (partIsometry i '' ownPart)) (interior (partIsometry j '' ownPart)) := by
  have h := checkFullDissection_sound own_certificate
  have e : ∀ i, partOf ownRaw i = partIsometry i '' ownPart := partOf_eq_image_prototypePartOf ownRaw
  simp only [e] at h
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- The four motions: as it stands, turned, reflected, turned and then reflected. -/
theorem motions (p : Plane) : partIsometry 0 p = p ∧ partIsometry 1 p = turnIsometry p ∧ partIsometry 2 p = reflectIsometry p ∧
    partIsometry 3 p = reflectIsometry (turnIsometry p) := ⟨rfl, rfl, rfl, rfl⟩

/-- **A regular pentagon can be cut into four congruent connected parts**, each a finite union of convex polygons. -/
theorem pentagon_four_connected :
    ∃ (polys : List (List Plane)) (S : Set Plane) (f : Fin 4 → Plane ≃ᵢ Plane),
      S = (⋃ p ∈ polys, convexHull ℝ {x | x ∈ p}) ∧ (∀ p ∈ polys, (interior (convexHull ℝ {x | x ∈ p})).Nonempty) ∧
      IsCompact S ∧ IsPathConnected S ∧ (∀ i, IsPathConnected (f i '' S)) ∧
      (⋃ i, f i '' S) = convexHull ℝ (range pentagonVertex) ∧
      Pairwise fun i j => Disjoint (interior (f i '' S)) (interior (f j '' S)) :=
  ⟨prototypePolygonsOf ownRaw, ownPart, partIsometry, rfl,
    fun p hp => ((checkFullDissection_sound own_certificate).2.1 p hp).2.2, ownPart_compact, own_connected,
    fun i => own_connected.image (partIsometry i).continuous, own_cut.1, own_cut.2⟩

/-- **The cut and its reason.** Four connected parts by turning 144° and reflecting; no four symmetries of the pentagon would do; the pivot is off the
mirror, `1/(4φ)` from the centre; and the same two moves done twice drift by `√5/4`. -/
theorem pentagon_four :
    (IsPathConnected ownPart ∧ (⋃ i, partIsometry i '' ownPart) = regularPentagon ∧
      Pairwise fun i j => Disjoint (interior (partIsometry i '' ownPart)) (interior (partIsometry j '' ownPart))) ∧
    (∀ (f : Fin 4 → Plane ≃ᵢ Plane) (S : Set Plane), IsClosed S → (⋃ i, f i '' S) = regularPentagon →
      (Pairwise fun i j => Disjoint (interior (f i '' S)) (interior (f j '' S))) → ∃ i, f i '' regularPentagon ≠ regularPentagon) ∧
    (turnCenter 1 ≠ 0 ∧ ‖turnCenter‖ = 1 / (4 * φ)) ∧
    (∀ p, reflectIsometry (turnIsometry (reflectIsometry (turnIsometry p))) = p + drift) ∧ ‖drift‖ = √5 / 4 :=
  ⟨⟨own_connected, own_cut⟩, fun f _ hS hc hd => four_needs_another_motion f hS hc hd, ⟨pivot_off_mirror, pivot_place⟩, cut_drifts,
    shift_length⟩

end RH.PentagonFour

end
