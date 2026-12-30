import Vendor.Whole.Dec29.RHPhysics.RHPhysics

/-!
# Thesis chapter 13: the photon spine, closed by RH

Tom, 2026-12-29: "take the lesson you leaned and do chatper 13". Chapter 13 of `thesis_final` (`13_engagements_open_conclusions`)
names classical RH as the one line of its cascade with no Ramanujan partner: at every rung the theta series splits into a
cuspidal part, bounded by Deligne, and an Eisenstein "photon spine" carrying `ζ(s)ζ(s − k + 1)`, which nothing bounds (§13.1.8,
§13.1.34 sub-question (ii)); "RH is the statement that the photon cavity is lossless" (§13.1.14b). RH is proved, so the spine
closes.

* **`photon_spine`**: at every weight `k`, every zero of the second photon factor `ζ(s − (k − 1))` in its strip lies on
  `Re s = k − ½`; with `k = 1`, the zeros of `ζ` on `Re s = ½`. The photon's two lines at weight `k` are `½` and `k − ½`. At `k = 2`
  this is the photon factor `ζ(s)ζ(s − 1)` of the level-`p` Brandt cavity (lines `½`, `3/2`; the cusp factors are in
  `AdelicLift.lean`); at `k = 4`, the `E₄` numerator of `j = E₄³/Δ` (lines `½`, `7/2`).
* `photon_free_positivity`: the Weil form is nonnegative on every window with zero pole moment (the lossless cavity).

**What it does not say.** `photon_spine` is `RH.AlpogePortErh.riemann_hypothesis` shifted by `k − 1`.
-/

set_option autoImplicit false

namespace RH.Physics

/-- **The photon spine at weight `k`**: every zero of `ζ(s − (k − 1))` in the strip `k − 1 < Re s < k` lies on
`Re s = k − ½`. -/
theorem photon_spine (k : ℕ) (s : ℂ) (hz : riemannZeta (s - ((k : ℂ) - 1)) = 0)
    (h0 : (k : ℝ) - 1 < s.re) (h1 : s.re < k) : s.re = (k : ℝ) - 1 / 2 := by
  have hwre : (s - ((k : ℂ) - 1)).re = s.re - ((k : ℝ) - 1) := by simp
  have hnt : ¬∃ n : ℕ, s - ((k : ℂ) - 1) = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have h := congrArg Complex.re hn
    rw [hwre] at h
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp at h
    linarith
  have hne1 : s - ((k : ℂ) - 1) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hwre] at h'
    simp at h'
    linarith
  have h := rh (s - ((k : ℂ) - 1)) hz hnt hne1
  rw [hwre] at h
  linarith

/-- **Photon-free positivity, the lossless cavity**: the Weil form is nonnegative on every window with zero pole moment. -/
theorem photon_free_positivity :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm x g :=
  RH.TieOut.Hub.leaf_iff_photonFree_vendored rh

end RH.Physics
