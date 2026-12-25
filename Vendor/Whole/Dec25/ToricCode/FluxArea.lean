import Vendor.Whole.Dec25.ToricCode.FaceDistance

/-!
# Wrapped flux costs area: the patterns in the electric flux have at least `L²` faces of odd flux

For `SU(2)` on the periodic lattice `(ℤ/L)⁴`, `RH.CentreFlux.fluxZ_eq_oddWrap` writes the electric flux weight
`fluxZ / boxZ` of the box as the weight of the flux patterns `k : Face L → ℕ` with odd 't Hooft flux through the directions
`0, 1`, over the weight of all patterns. `RH.CubeGlue.flux_codeword` says a pattern that contributes, read modulo 2, is a
codeword of the lattice code, and `RH.ToricCode.sq_le_weight` says a codeword that is not made of cubes has at least `L²`
nonzero faces. Put together:

* `exists_odd_face`: a contributing pattern with wrapped flux through a pair of directions has a face of odd flux of that
  pair at every one of the `L²` places of the two directions.
* **`sq_le_card_odd`**: so it has at least `L²` faces of odd flux. This is for any of the six pairs of directions.
* **`fluxZ_eq_oddWrap_area`**: in `fluxZ_eq_oddWrap` the sum in the numerator runs only over patterns with at least `L²`
  faces of odd flux.

What it is and is not. It is the counting half of an area law for the electric flux: every term of the numerator comes
from a pattern that covers an area of at least `L²` faces with odd flux. It gives no bound on the weights `kappa` or
`fluxAmp` of those patterns and no count of the patterns, so it is not a bound on `fluxZ / boxZ`.

One thing not proved here or elsewhere in the tree: that some pattern with odd wrapped flux has nonzero amplitude. The
identity holds either way (with no such pattern both sums in it would be zero); the expected pattern is the wrapped plane
with flux `1` on each of its faces, whose amplitude is Migdal's 2D torus.

In ym_gap the same count for the closed pieces of a `ℤ/2` gauge field is `Z2Torus.piece_card_ge`, used there in a Peierls
bound (`.lake/ym_gap/YMGap/Z2Peierls.lean`, not in this build).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue YMCentre.Toy2D

variable {L : ℕ} [NeZero L]

/-- A contributing pattern with wrapped flux through the pair `q` has a face of odd flux of that pair at every place of
the two directions of `q`. -/
theorem exists_odd_face {k : Face L → ℕ} (h : fluxAmp k ≠ 0) {q : Pair}
    (hq : wrap q (fun p => (k p : ZMod 2)) ≠ 0) (a b : ZMod L) :
    ∃ x : LatticeSite L, x q.1.1 = a ∧ x q.1.2 = b ∧ Odd (k (x, q)) := by
  obtain ⟨x, h1, h2, h3⟩ := exists_face_of_wrap_ne (flux_codeword h) hq a b
  have h3' : ((k (x, q) : ℕ) : ZMod 2) ≠ 0 := h3
  rw [Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd] at h3'
  exact ⟨x, h1, h2, h3'⟩

/-- **A contributing pattern with wrapped flux has at least `L²` faces of odd flux.** -/
theorem sq_le_card_odd {k : Face L → ℕ} (h : fluxAmp k ≠ 0) {q : Pair}
    (hq : wrap q (fun p => (k p : ZMod 2)) ≠ 0) :
    L ^ 2 ≤ (Finset.univ.filter fun p => Odd (k p)).card := by
  have hc := flux_codeword h
  have hn : (fun p => (k p : ZMod 2)) ∉ cubes (ZMod 2) L := fun hm => hq (wrap_cubes q hm)
  have h1 : L ^ 2 ≤ (Finset.univ.filter fun p : Face L => ((k p : ℕ) : ZMod 2) ≠ 0).card := sq_le_weight hc hn
  have e : (Finset.univ.filter fun p : Face L => ((k p : ℕ) : ZMod 2) ≠ 0) = Finset.univ.filter fun p => Odd (k p) := by
    refine Finset.filter_congr fun p _ => ?_
    rw [Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]
  rwa [e] at h1

/-- **The electric flux of a box is carried by patterns of area at least `L²`**: in `RH.CentreFlux.fluxZ_eq_oddWrap`, for
`SU(2)` on `L⁴` and `β > 0`, the numerator's sum over the patterns with odd wrapped flux through the directions `0, 1`
runs only over patterns with at least `L²` faces of odd flux. -/
theorem fluxZ_eq_oddWrap_area (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β) :
    RH.OneBox.fluxZ 2 RH.OneBox.negOne_central RH.OneBox.negOne_sq β L L L L / RH.OneBox.boxZ 2 β L L L L =
      (∑' k : Face L → ℕ,
          if L ^ 2 ≤ (Finset.univ.filter fun p => Odd (k p)).card
              ∧ RH.CubeGlue.wrap ⟨(0, 1), by decide⟩ (fun p => (k p : ZMod 2)) = 1 then
            (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k else 0) /
      (∑' k : Face L → ℕ, (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k) := by
  rw [RH.CentreFlux.fluxZ_eq_oddWrap L hβ]
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hw : RH.CubeGlue.wrap ⟨(0, 1), by decide⟩ (fun p => (k p : ZMod 2)) = 1
  · by_cases hk : fluxAmp k = 0
    · simp [hk]
    · have hsq := sq_le_card_odd hk (q := ⟨(0, 1), by decide⟩) (by rw [hw]; exact one_ne_zero)
      rw [if_pos hw, if_pos ⟨hsq, hw⟩]
  · rw [if_neg hw, if_neg fun h => hw h.2]

end RH.ToricCode
