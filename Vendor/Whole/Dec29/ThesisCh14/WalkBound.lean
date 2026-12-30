import Vendor.Whole.Dec29.ThesisCh14.Moments
import Vendor.Whole.Dec29.ThesisCh14.EveryLevel

/-!
# The Hecke step's cusp norm, pinned from both sides at every prime level

Tom, 2026-12-29: "that is the whole fucking reason I asked you to read the chapter to get ideas for us to close gaps". Thesis
chapter 14, §14.4 (addendum of 2026-11-16): "Deligne gives `d(q)` from below, positivity in the other channel gives `d(q) + o(1)`
from above". `EveryLevel` has the first side at every prime level. This file adds the second, in the one-moment form the
chapter computed, at every level and at every moment.

* `countMat F`: the counts of a half-step family as a real matrix. `ramanujan_cuspBound`: its Ramanujan form is `CuspBound` at
  `c = 4q`.
* **`family_walk_bound`**: every cusp bound `c` of a family on `n` classes has `(q + 1)(n − q − 1) ≤ c (n − 1)`.
  **`family_moment`**: for `c ≥ 0`, `tr(B^{2k}) − (q + 1)^{2k} ≤ c^k (n − 1)` at every `k`.
* **`hecke_norm_pinned`**: with the Ramanujan form, the best cusp constant lies in `[(q + 1)(n − q − 1)/(n − 1), 4q]`.
* **`hecke_norm_pinned_every_level`**: the same at every prime `p` and every prime `ℓ ≠ p`, on `ssHeckeMatrixC p κ 1 ℓ`.

**What it does not say.** The lower end tends to `q + 1` as `n` grows, not to `4q`: one moment cannot see the tree. To reach
`4q` (Alon–Boppana proper) needs `tr(B^{2k}) ≥ n · (closed walks of length 2k on the (q+1)-regular tree)`, which `family_moment`
would take at once; that count is not proved here. The best cusp constant is the square of the cusp spectral radius, so the gap
`q + 1 − √c` is bounded above by `q + 1 − √((q + 1)(n − q − 1)/(n − 1))`.
-/

set_option autoImplicit false

open ModularCurve

namespace RH.ThesisCh14

open Finset

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)

/-- The counts of a half-step family as a real matrix. -/
noncomputable def countMat : Matrix ι ι ℝ := natMat F.count

theorem count_row (i : ι) : ∑ j, (F.count i j : ℝ) = (F.q : ℝ) + 1 := by
  exact_mod_cast F.ward i

/-- The Ramanujan form is the cusp bound `4q`. -/
theorem ramanujan_cuspBound (hR : F.Ramanujan) : CuspBound F.mass (countMat F) (4 * F.q) := by
  intro u hu
  have h := hR u hu
  simpa [countMat, natMat, Matrix.mulVec, dotProduct] using h

/-- **The walk side, one moment**: every cusp bound `c` has `(q + 1)(n − q − 1) ≤ c (n − 1)`. -/
theorem family_walk_bound [Nonempty ι] {c : ℝ} (hc : CuspBound F.mass (countMat F) c) :
    ((F.q : ℝ) + 1) * ((Fintype.card ι : ℝ) - ((F.q : ℝ) + 1)) ≤ c * ((Fintype.card ι : ℝ) - 1) :=
  walk_bound F.mass_pos F.count F.balance (count_row F) hc

/-- **Every moment**: `tr(B^{2k}) − (q + 1)^{2k} ≤ c^k (n − 1)`. -/
theorem family_moment [Nonempty ι] {c : ℝ} (hc0 : 0 ≤ c) (hc : CuspBound F.mass (countMat F) c) (k : ℕ) :
    ((countMat F) ^ (2 * k)).trace - ((F.q : ℝ) + 1) ^ (2 * k) ≤ c ^ k * ((Fintype.card ι : ℝ) - 1) :=
  moment_le_pow F.mass_pos F.balance (count_row F) hc0 hc k

/-- **Pinned from both sides**: with the Ramanujan form, `4q` is a cusp bound and every cusp bound is at least
`(q + 1)(n − q − 1)/(n − 1)`. -/
theorem hecke_norm_pinned [Nonempty ι] (hR : F.Ramanujan) :
    CuspBound F.mass (countMat F) (4 * F.q) ∧
      ∀ c, CuspBound F.mass (countMat F) c →
        ((F.q : ℝ) + 1) * ((Fintype.card ι : ℝ) - ((F.q : ℝ) + 1)) ≤ c * ((Fintype.card ι : ℝ) - 1) :=
  ⟨ramanujan_cuspBound F hR, fun _ hc => family_walk_bound F hc⟩

end Family

/-- **The cusp norm of the supersingular Hecke step, pinned at every prime level.** For a prime `p`, a valuation ring `A` of
`ℚ̄` over `p` and a prime `ℓ ≠ p`, the step at `ℓ` on the `n` supersingular places has `4ℓ` as a cusp bound (Deligne's side,
from FLT's inputs), and every cusp bound `c` has `(ℓ + 1)(n − ℓ − 1) ≤ c (n − 1)` (the walk side). -/
theorem hecke_norm_pinned_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      CuspBound F.mass (countMat F) (4 * ((ℓ : ℕ) : ℝ)) ∧
      ∀ c, CuspBound F.mass (countMat F) c →
        (((ℓ : ℕ) : ℝ) + 1) * ((Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) : ℝ) - (((ℓ : ℕ) : ℝ) + 1))
          ≤ c * ((Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) : ℝ) - 1) := by
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  obtain ⟨h1, h2⟩ := hecke_norm_pinned F hR
  refine ⟨F, hq, hc, hm, ?_, fun c hc' => ?_⟩
  · rw [hq] at h1; exact h1
  · have h := h2 c hc'
    rw [hq] at h
    exact h

end RH.ThesisCh14
