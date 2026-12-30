import Vendor.Whole.Dec30.HermiteJoin.Cold
import Vendor.Whole.Dec29.ThroatNodes.LatticeThroat24

/-!
# The throat over every lattice of `ℝ²⁴`: at large dilation the Leech throat is the unique minimum

Tom 2026-12-30: "Build the Hermite join". Join 322 (`Vendor/Whole/Dec29/ThroatNodes/ConwayLeech.lean`) showed the throat over an
even unimodular lattice of `ℝ²⁴` is minimal exactly at Leech, and recorded as not in the tree the comparison with every lattice of
the same covolume. Here is its zero-temperature half, for lattices: each lattice of covolume 1 against Leech at large `s`, with
`s₀` depending on the lattice.

The throat over a lattice `L` (`RH.ThroatNodes.latThroat`, the integrand `(U_a ξ₂₄)(U_b ξ₂₄)` summed over `L`) is the twin
partition function at `β = s`, `s = e^{2a} + e^{2b}`:

* **`latThroat_eq_twinZ`**: `latThroat L a b = K²⁴ · Ẑ_L(s)`, for every lattice `L ⊂ ℝ²⁴`, even or not, unimodular or not.
* **`leech_throat_cold`**: for every lattice of `ℝ²⁴` of covolume 1 not isometric to Leech there is an `s₀` with the Leech throat
  strictly below the throat over `L` whenever `s ≥ s₀`.
* **`leech_throat_eq_of_isometric`**: a lattice isometric to Leech has the Leech throat at every `(a, b)`.
* **`leech_throat_cold_iff`**: so a lattice of covolume 1 is isometric to Leech exactly when no `s₀` puts its throat strictly
  above Leech's for all `s ≥ s₀`.

**What it teaches.** The throat is the twin partition function under another name, and its large-dilation limit is the packing
problem: two Gaussian states squeezed by `e^{a}` and `e^{b}` overlap on the lattice through its shortest vectors, so the lattice
with the longest shortest vector carries the smallest throat, and in dimension 24 that lattice is the Leech lattice and no other.
Join 322 reached Leech through its root count among the 24 Niemeier lattices; here the packing theorem reaches it among all
lattices of covolume 1, at large `s`.

**What it does not say.** The comparison at every `(a, b)` among all lattices of covolume 1 is universal optimality (Cohn, Kumar,
Miller, Radchenko, Viazovska), not in the port. `s₀` depends on `L`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HermiteJoin

open Real Filter

/-- **The throat over a lattice is the twin partition function**: `latThroat L a b = K²⁴ Ẑ_L(e^{2a} + e^{2b})`. -/
theorem latThroat_eq_twinZ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) (a b : ℝ) :
    RH.ThroatNodes.latThroat L a b = RH.ThroatNodes.latK a b ^ 24 * twinZ L (RH.ThroatNodes.latS a b) := by
  unfold RH.ThroatNodes.latThroat
  rw [twinZ_eq, ← tsum_mul_left]
  exact tsum_congr fun z => RH.ThroatNodes.leech_integrand_eq a b z

theorem latK_pow_pos (a b : ℝ) : 0 < RH.ThroatNodes.latK a b ^ 24 := by
  unfold RH.ThroatNodes.latK
  positivity

/-- **At large dilation the Leech throat is strictly below the throat over every other lattice of covolume 1.** -/
theorem leech_throat_cold (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1)
    (hL : ¬ ∃ e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24),
        e '' (L : Set (EuclideanSpace ℝ (Fin 24))) = (SPPort.SpherePacking.Dim24.LeechLattice : Set _)) :
    ∃ s₀ : ℝ, ∀ a b : ℝ, s₀ ≤ RH.ThroatNodes.latS a b →
      RH.ThroatNodes.leechThroat a b < RH.ThroatNodes.latThroat L a b := by
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (leech_coldest L hU hL)
  refine ⟨s₀, fun a b hab => ?_⟩
  rw [RH.ThroatNodes.leechThroat_eq, latThroat_eq_twinZ, latThroat_eq_twinZ]
  exact mul_lt_mul_of_pos_left (hs₀ _ hab) (latK_pow_pos a b)

/-- **A lattice isometric to Leech has the Leech throat.** -/
theorem leech_throat_eq_of_isometric (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24)))
    (e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24))
    (he : e '' (L : Set (EuclideanSpace ℝ (Fin 24))) = (SPPort.SpherePacking.Dim24.LeechLattice : Set _)) (a b : ℝ) :
    RH.ThroatNodes.latThroat L a b = RH.ThroatNodes.leechThroat a b := by
  rw [RH.ThroatNodes.leechThroat_eq, latThroat_eq_twinZ, latThroat_eq_twinZ, twinZ_eq_of_isometric L _ e he]

/-- `latS a a ≥ s` for `a = |s|`: the dilations reach every size. -/
theorem le_latS_abs (s : ℝ) : s ≤ RH.ThroatNodes.latS |s| |s| := by
  unfold RH.ThroatNodes.latS
  have h := Real.add_one_le_exp |s|
  have hs := le_abs_self s
  have ha := abs_nonneg s
  nlinarith

/-- **The cold minimum of the throat is exactly Leech**: a lattice of `ℝ²⁴` of covolume 1 is isometric to Leech exactly when no
`s₀` puts its throat strictly above the Leech throat for all `s ≥ s₀`. -/
theorem leech_throat_cold_iff (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1) :
    (∃ e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24),
        e '' (L : Set (EuclideanSpace ℝ (Fin 24))) = (SPPort.SpherePacking.Dim24.LeechLattice : Set _)) ↔
      ¬ ∃ s₀ : ℝ, ∀ a b : ℝ, s₀ ≤ RH.ThroatNodes.latS a b →
        RH.ThroatNodes.leechThroat a b < RH.ThroatNodes.latThroat L a b := by
  constructor
  · rintro ⟨e, he⟩ ⟨s₀, hs₀⟩
    have h := hs₀ |s₀| |s₀| (le_latS_abs s₀)
    rw [leech_throat_eq_of_isometric L e he] at h
    exact lt_irrefl _ h
  · intro h
    by_contra hL
    exact h (leech_throat_cold L hU hL)

end RH.HermiteJoin
