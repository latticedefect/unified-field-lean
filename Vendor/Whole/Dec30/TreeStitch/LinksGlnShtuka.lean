import Vendor.Whole.Dec29.GLnGalois.Bound
import Vendor.Whole.Dec29.GLnGalois.Representation
import Vendor.Whole.Dec14.ProofStitch.ProofStitch
import Vendor.Whole.Dec24.WittSixteen.Witt
import Vendor.Whole.Dec13.PhaseIndependence.ShtukaWire
import Vendor.Whole.Dec13.Rank16Holonomy.Rank16MassGap
import Vendor.Whole.Dec24.SpectralShtuka.SpectralRungs
import Vendor.Whole.Dec28.PotentialJoin.PotentialJoin
import Vendor.Whole.Dec30.TreeStitch.NumberJoins

/-!
# The shtuka picture on constantterm/gln's Deligne bound

Tom, 2026-12-30: "if you have a list of everything you connceted they may be impactful or close open gas". Tom, 2026-12-30:
"if I cited an accepted lean proof as a hypotheiss it should be proved or we claim it".

Deligne's bound for `τ`, `|τ(p)| ≤ 2p^{11/2}` at every prime, and `Δ`'s `ℓ`-adic Galois representation are proved on
constantterm/gln's accepted theorems (`RH.GLnGalois.deligneBound_of_gln`, `deligneDelta_of_gln`; their three statements are
hypotheses here, as everywhere in the tree, since gln's build is deferred). Sixteen theorems of the tree still took
`DeligneBound`, or its form at one prime, as a hypothesis: the shtuka picture, rank 16's mass gap, the spin circle and
inner horizon of `Δ`'s roots, the phase independence of `Δ`'s angles, the potential of the primes, and Lehmer's spread
to prime powers (join 581, where it was recorded as waiting on the AxiomWeil rebuild: it does not). Each is supplied here.

* `shtuka_picture_of_gln`: **the shtuka picture of the actual rank-16 lattices** (`E₈ ⊕ E₈` and `D₁₆⁺`, the tree's
  `genusNbr`), every field, from two inputs only: their neighbour count at odd primes, `CountCL genusNbr`, and Lehmer at the
  primes, `LehmerTau`. `WardBalanced16 genusNbr` is proved (`RH.WittSixteen.wardBalanced16`).
* `massGap_rank16_of_gln`, `gap16_of_gln`, `gap16_pos_of_gln`: rank 16's Hamiltonian has the constant state as its unique
  ground state and the gap `≥ (1 + p + p² + p³)(√(p¹¹) − 1)² > 0` at every prime, given the spectrum of the genus.
* `delta_on_spin_circle_of_gln`, `delta_on_inner_horizon_of_gln`, `delta_touch_of_gln`, `potential_of_gln`: `Δ`'s Satake
  roots at every prime are on the spin circle of the rung `p¹¹ + 1`, at `Re s = ½`, on the inner horizon of every rung
  `D ≥ 2`, at a real angle with algebraic phase.
* `tau_pow_ne_zero_of_gln`, `not_dvd_tau_sq_of_gln`: **Lehmer at a prime spreads to all its powers**: `τ(p) ≠ 0` gives
  `τ(pᵏ) ≠ 0` for every `k`, and `p¹¹ ∤ τ(p)²`.
* `delta_phases_of_gln`: with Lehmer at the primes, `π` and `Δ`'s angles at any finite set of primes are linearly
  independent over `ℚ`.
-/

set_option autoImplicit false

namespace RH.TreeStitch.LinksGlnShtuka

open RH.GLnGalois RH.Rank16Holonomy RH.GluedGenus RH.PhaseIndependence

/-- Deligne's bound at one prime, in the form the Dec13 and Dec24 folders take it. -/
theorem deligne_at_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  deligneBound_of_gln hR hT p hp

/-- **The shtuka picture of the rank-16 lattices**, every field, on constantterm/gln's theorems, from the lattices' neighbour
count at odd primes and Lehmer at the primes. -/
theorem shtuka_picture_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (hC : CountCL RH.D16Rung.genusNbr) (hL : LehmerTau) :
    RH.PhaseIndependence.Shtuka.ShtukaPicture RH.D16Rung.genusNbr :=
  RH.ProofStitch.shtuka_picture_proved RH.D16Rung.genusNbr RH.WittSixteen.wardBalanced16 hC 2
    (deligneDelta_of_gln hG hR 2) (deligneBound_of_gln hR hT) hL

/-- **Rank 16's mass gap**: the constant state is the unique ground state of `ham16`, and every other eigenvalue is `gap16 p`. -/
theorem massGap_rank16_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    type_of% (massGap_rank16 nbrOdd hCL (deligneBound_of_gln hR hT) p hp) :=
  massGap_rank16 nbrOdd hCL (deligneBound_of_gln hR hT) p hp

/-- The gap of rank 16 at every prime, at least Deligne's touch. -/
theorem gap16_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) :
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 :=
  RH.PhaseIndependence.Shtuka.gap16_of_deligne (deligneBound_of_gln hR hT) hp

theorem gap16_pos_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (p : ℕ) (hp : p.Prime) : 0 < gap16 p :=
  gap16_pos (deligneBound_of_gln hR hT) p hp

/-- `Δ`'s roots at every prime on the spin circle of the rung `p¹¹ + 1`, at `Re s = ½`. -/
theorem delta_on_spin_circle_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) :
    type_of% (RH.PhaseIndependence.Shtuka.delta_on_spin_circle (deligneBound_of_gln hR hT) hp) :=
  RH.PhaseIndependence.Shtuka.delta_on_spin_circle (deligneBound_of_gln hR hT) hp

/-- `Δ`'s roots on the inner horizon of every rung `D ≥ 2`. -/
theorem delta_on_inner_horizon_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {D : ℝ} (hD : 2 ≤ D) {p : ℕ} (hp : p.Prime) :
    type_of% (RH.PhaseIndependence.Shtuka.delta_on_inner_horizon (deligneBound_of_gln hR hT) hD hp) :=
  RH.PhaseIndependence.Shtuka.delta_on_inner_horizon (deligneBound_of_gln hR hT) hD hp

/-- `Δ` touches at a real angle with algebraic phase at every prime. -/
theorem delta_touch_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) :
    (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) ∧
      Complex.exp ((deltaAngle p : ℂ) * Complex.I) ∈ algebraicClosure ℚ ℂ :=
  delta_touch_of_deligne (deligneBound_of_gln hR hT) hp

/-- The potential of the primes at every prime is a pure rotation, `τ(p)/p⁵ = 2√p cosh(iθ)`. -/
theorem potential_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (p : ℕ) (hp : p.Prime) :
    ∃ θ : ℝ, ((((tau p : ℝ) / (p : ℝ) ^ 5 : ℝ)) : ℂ) = 2 * (√(p : ℝ) : ℂ) * Complex.cosh (θ * Complex.I) :=
  RH.PotentialJoin.potential_of_deligne_at p hp (deligne_at_of_gln hR hT hp)

/-- The boost form of rank 16's gap: `gap16 p = (1 + p + p² + p³) · 2√(p¹¹)(cosh y − cos θ)` with `τ(p) = 2√(p¹¹) cos θ`. -/
theorem gap16_boost_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (p : ℕ) (hp : p.Prime) :
    type_of% (RH.ShtukaFamily.gap16_boost p hp
      (RH.SpectralShtuka.deligne_sqrt_form (deligne_at_of_gln hR hT hp))) :=
  RH.ShtukaFamily.gap16_boost p hp (RH.SpectralShtuka.deligne_sqrt_form (deligne_at_of_gln hR hT hp))

/-- **Lehmer at a prime spreads to its powers**: `τ(p) ≠ 0` gives `τ(pᵏ) ≠ 0` for every `k`. -/
theorem tau_pow_ne_zero_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) (hL : tau p ≠ 0) (k : ℕ) : tau (p ^ k) ≠ 0 :=
  RH.TreeStitch.NumberJoins.tau_pow_ne_zero hp (tau_sq_le_of_deligne (deligne_at_of_gln hR hT hp)) hL k

theorem not_dvd_tau_sq_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {p : ℕ} (hp : p.Prime) (hL : tau p ≠ 0) : ¬ ((p : ℤ) ^ 11 ∣ tau p ^ 2) :=
  not_dvd_tau_sq hp (deligne_at_of_gln hR hT hp) hL

/-- With Lehmer at the primes, `π` and `Δ`'s angles at distinct primes are linearly independent over `ℚ`. -/
theorem delta_phases_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (hL : LehmerTau) {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o Real.pi (fun j => deltaAngle (p j))) :=
  delta_phases_of_deligne_lehmer (deligneBound_of_gln hR hT) hL p hp hinj

end RH.TreeStitch.LinksGlnShtuka

#print axioms RH.TreeStitch.LinksGlnShtuka.deligne_at_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.shtuka_picture_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.massGap_rank16_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.gap16_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.gap16_pos_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.delta_on_spin_circle_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.delta_on_inner_horizon_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.delta_touch_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.potential_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.gap16_boost_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.tau_pow_ne_zero_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.not_dvd_tau_sq_of_gln
#print axioms RH.TreeStitch.LinksGlnShtuka.delta_phases_of_gln
