import Vendor.Whole.Dec24.GravityLaw.Identities.Riemann
import Vendor.Whole.Dec24.GravityLaw.Identities.Bianchi
import Vendor.Whole.Dec24.GravityLaw.Identities.Wave
import Vendor.Whole.Dec24.GravityLaw.Identities.LowDim

/-!
# The identities of the curvature

Metric compatibility and the uniqueness of the Christoffel symbols; the symmetries of the Riemann and Ricci tensors; the
two Bianchi identities, the conservation of the Einstein tensor and of the source of Einstein's equations; the divergence
form of the wave operator; the curvature in dimensions 2 and 3; Schur's lemma and the source-free equations.

The theorems are stated for a metric on an open set (`Covariance.IsMetricOn`: `C²`, symmetric, nonzero determinant), and
`exists_isMetricOn` gives such a set around any point near which a matrix field is one. `symmetries_near` is the first
group in that pointwise form.

On the proof path: these identities hold for every metric of this folder, the holes, the Kasner epochs and the billiard's
table among them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Identities

open scoped Topology
open RH.GravityLaw.Covariance

/-- The symmetries of the curvature at a point `p` near which `g` is `C²` and symmetric, with `det g(p) ≠ 0`: the Riemann
tensor is antisymmetric in its last pair and lowered in its first pair, the pairs can be exchanged, the first Bianchi
identity holds, and the Ricci tensor is symmetric. -/
theorem symmetries_near {n : ℕ} {g : MetricField n} {p : Coord n} (hs : SmoothM 2 g p)
    (hsymm : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hd : (g p).det ≠ 0) :
    (∀ l k i j, riemann g l k i j p = -riemann g l k j i p) ∧
    (∀ l k i j, riemannLow g l k i j p = -riemannLow g k l i j p) ∧
    (∀ l k i j, riemannLow g l k i j p = riemannLow g i j l k p) ∧
    (∀ l k i j, riemann g l k i j p + riemann g l i j k p + riemann g l j k i p = 0) ∧
    ∀ k j, ricci g k j p = ricci g j k p := by
  obtain ⟨V, hV, hp, hg⟩ := exists_isMetricOn hs hsymm hd
  exact ⟨fun l k i j => riemann_antisymm g l k i j p, fun l k i j => riemannLow_antisymm_left hV hg hp l k i j,
    fun l k i j => riemannLow_pair hV hg hp l k i j, fun l k i j => riemann_bianchi_first hV hg hp l k i j,
    fun k j => ricci_symm hV hg hp k j⟩

end RH.GravityLaw.Identities
