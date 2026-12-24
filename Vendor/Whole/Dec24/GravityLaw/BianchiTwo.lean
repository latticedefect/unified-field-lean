import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Bounce

/-!
# The bounce of the billiard is a solution of Einstein's equations

The Bianchi II metric `−N² dt² + e^(2 b₀)(dx − z dy)² + e^(2 b₁) dy² + e^(2 b₂) dz²` (`bianchiTwo`), its Ricci tensor
(`ricci_bianchiTwo`), its vacuum equations (`bianchiTwo_isVacuum_iff`, `bianchiTwo_gauge_isVacuum_iff`), all their solutions
(`isVacuum_iff_taub`), the reflection of the velocity in the wall (`bounce_law`) and the map of the Kasner exponents
(`bounce_bkl`).

* `bkl_is_taub_transition`: for every `u > 1` the epoch `kasner u` is the incoming end of a vacuum solution, and the outgoing
  end of every such solution is `kasner (bkl u)`, permuted.

On the proof path: the record's walls, reflections and epoch map on the Kasner parameter follow from the field equations; the
billiard, its Gauss map and its waves are built on that map.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiTwo

open RH.GravityLaw
open RH.BilliardBound (kasner bkl)
open scoped Topology
open Filter

/-- **The record's epoch map is the Taub transition.** For `u > 1`: there is a Lorentzian vacuum solution of Einstein's
equations on `ℝ⁴`, of Bianchi type II and contracting at all times, whose Kasner exponents come in as `kasner u`; and every
vacuum solution of this form that comes in as `kasner u` goes out as a permutation of `kasner (bkl u)`. -/
theorem bkl_is_taub_transition {u : ℝ} (hu : 1 < u) :
    (∃ b : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (b i)) ∧ IsVacuum (gauged b) Set.univ ∧
      (∀ q, IsLorentzianAt (gauged b) q) ∧ (∀ t, ∑ i, deriv (b i) t < 0) ∧
      Tendsto (exponents b) atBot (𝓝 (kasner u))) ∧
    ∀ b : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (b i)) → IsVacuum (gauged b) Set.univ →
      Tendsto (exponents b) atBot (𝓝 (kasner u)) →
        ∃ σ : Equiv.Perm (Fin 3), Tendsto (exponents b) atTop (𝓝 fun i => kasner (bkl u) (σ i)) := by
  refine ⟨?_, fun b hb hV h => bounce_bkl hb hV hu h⟩
  obtain ⟨b, hb, hV, hc, h⟩ := exists_bounce (by linarith : 0 < u)
  exact ⟨b, hb, hV, fun _ => bianchiTwo_isLorentzianAt (Real.exp_ne_zero _), hc, h⟩

end RH.GravityLaw.BianchiTwo
