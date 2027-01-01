import Vendor.Whole.Dec29.SymplecticCodes.CSS
import Vendor.Whole.Dec25.ToricCode.FaceDistance

/-!
# The flux code of the 4D lattice is a stabilizer code

Tom, 2027-01-01: "what ever happeend to my density functional theorm clock and codes".

`Vendor/Whole/Dec29/SymplecticCodes/Toric.lean` joined the toric code of the plane to the stabilizer codes, and listed under "What is not here" the four-dimensional `RH.CubeGlue.faceCode`, "its checks would be the cubes and the links; not joined here". Here it is.

* `linkChecks`: the span of the rules at the links. **`orth_linkChecks`**: its dual is `faceCode`.
* `faceStab = css linkChecks cubes`. **`faceStab_isotropic`**: the checks commute, because a cube obeys the rule at every link (`cubes_le`). **`orthogonal_faceStab`**: its symplectic complement.
* **`face_distance`**: an operator that commutes with every check and whose `Z`-part is not made of cubes acts on at least `L²` faces (`RH.ToricCode.sq_le_weight`). **`face_distance_attained`**: a wrapping plane acts on exactly `L²`.

The words of `faceCode` over `ℤ/2` contain the flux patterns of the 4D Wilson action of `SU(2)` (`RH.CubeGlue.flux_codeword`), and over `ℤ/N` those of `SU(N)` (`colour_codeword`).

**Not here.** The distance of the `X`-side: that a word orthogonal to every cube and not made of link rules has at least `L²` faces.

**Triviality check.** The content is in `cubes_le` and `sq_le_weight`; new is that they are the two statements a stabilizer code asks for on this side.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityStitch

open StatementsV3 RH.CubeGlue RH.ColourGlue RH.SymplecticCodes Matrix

variable {R : Type} [CommRing R] {L : ℕ} [NeZero L]

/-- The rule at a link, as a word. -/
def linkWord (R : Type) [CommRing R] (l : Link L) : Face L → R := fun p => (turn p l : R)

/-- The span of the rules at the links. -/
def linkChecks (R : Type) [CommRing R] (L : ℕ) [NeZero L] : Submodule R (Face L → R) := Submodule.span R (Set.range (linkWord R))

/-- **The dual of the link rules is the flux code.** -/
theorem orth_linkChecks : orth (linkChecks R L) = faceCode R L := by
  ext c
  rw [mem_orth, mem_faceCode]
  constructor
  · exact fun h l => h _ (Submodule.subset_span ⟨l, rfl⟩)
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h l
    | zero => exact zero_dotProduct c
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- **The stabilizer of the flux code**: the link rules as `X`-checks, the cubes as `Z`-checks. -/
def faceStab (R : Type) [CommRing R] (L : ℕ) [NeZero L] : Submodule R ((Face L → R) × (Face L → R)) := css (linkChecks R L) (cubes R L)

/-- **The checks commute.** -/
theorem faceStab_isotropic : Isotropic (faceStab R L) := by
  rw [faceStab, css_isotropic_iff, orth_linkChecks]
  exact cubes_le

/-- What commutes with every check. -/
theorem orthogonal_faceStab : sympForm.orthogonal (faceStab R L) = css (orth (cubes R L)) (faceCode R L) := by
  rw [faceStab, orthogonal_css, orth_linkChecks]

/-- **Distance `L²` on the flux side.** -/
theorem face_distance [DecidableEq R] : ∀ u ∈ sympForm.orthogonal (faceStab R L), u.2 ∉ cubes R L → L ^ 2 ≤ swt u := by
  rw [orthogonal_faceStab]
  exact fun u hu h => (RH.ToricCode.sq_le_weight hu.2 h).trans (card_snd_le_swt u)

/-- **It is attained**, by a plane of faces that wraps round the lattice. -/
theorem face_distance_attained [Nontrivial R] [DecidableEq R] (q : Pair) :
    ∃ u ∈ sympForm.orthogonal (faceStab R L), u.2 ∉ cubes R L ∧ swt u = L ^ 2 := by
  refine ⟨(0, planeWord R q 0), ?_, RH.ToricCode.planeWord_not_mem_cubes q 0, ?_⟩
  · rw [orthogonal_faceStab]
    exact ⟨Submodule.zero_mem _, planeWord_mem q 0⟩
  · rw [swt]
    simp only [Pi.zero_apply, ne_eq, not_true_eq_false, false_or]
    exact RH.ToricCode.planeWord_weight q 0

end RH.DensityStitch
