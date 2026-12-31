import Vendor.Whole.Dec30.ShannonGravity.LatticeStiffness
import Vendor.Whole.Dec24.GravityLaw.Root.Wave
import Vendor.Whole.Dec25.RootIILimit.ThermoHorizon
import Vendor.Whole.Dec24.PenroseProcess.SheetBound

/-!
# The stiffness and the flux

Tom, 2026-12-30: "just keep it simple lattice stiffness", then "shuld be related to the flux as well".

`LatticeStiffness.lean` gives the lattice the stiffness `K` to a twist. Here the flux is that stiffness times the rate of the twist, and its total through the horizon is the spin.

The shape of the fabric at a point is `Q + i e^{−P}` (`Root.gowdyPt`): `Q` is the twist.

* **`shear_at_field`**: at that shape the stiffness to a twist is `K = 2 e^{2P}`.
* **`twist_flux`**: half of it times the rate `Q_τ` is the tree's `spinDensity`, the conserved density of the twist `Q ↦ Q + β`.
* **`flux_conserved`**: the field equation of the twist is the conservation of this flux, `∂_τ (K/2 · Q_τ) = e^{−2τ} ∂_θ (K/2 · Q_θ)`.
* **`horizon_flux`**: for the rotating hole the flux through the horizon is `8J`.
* **`stiffness_from_flux`**: at the outer horizon's point, shear over squeeze is `(π Φ/A₊)²`, with `Φ` the flux through the horizon and `A₊` its area: the flux per area, squared.
* **`share_is_electric_flux`**: on the gauge side, take the hole whose horizons are the two levels of a cell under a twist of order two. The share of shear in the lattice's stiffness at its outer horizon is the
  mean of one unit of 't Hooft's electric flux through the cell.

**What it teaches.** A twist is held by the stiffness and carried by the flux, as a current is carried through a superfluid. A hole's spin is the total of this flux, and it sets the ratio of the two
stiffnesses with nothing but the area: no flux, no shear stiffness.

**Used by name.** `HoleEnd.spin_charge`, `HoleEnd.outer`, `spinDensity` (the spin as a charge at the horizon), `waveQ` (the field equation), `stiffness_eq_flux` (the gauge cell), `rp_pair` (the two
levels as horizons).

**Triviality check.** `twist_flux` is the lattice's stiffness, taken from the distances, set beside `e^{2P}` in the tree's density. `flux_conserved` is the field equation multiplied by `e^{2P}`. `stiffness_from_flux` is
`(8πJ)² = A₊A₋` with `8J` read as a flux. `share_is_electric_flux` puts two theorems of the tree together: both sides are the inner level's share of the pair.

What is not here: that gravity's flux and 't Hooft's flux are one flux. Both are read by the same share, one of a hole and one of a gauge cell. The point `i r₊/a` of the plane of shapes, where the ratio is taken,
is not the shape of the fabric at the horizon in space, which changes with the latitude.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.LatticeStiffness

open Filter Topology UpperHalfPlane RH.FabricEntropy RH.KerrComplexTime RH.HalphenFlow RH.GravityLaw.ManyPoints
open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open RH.GravityLaw.Root (gowdyPt)
open RH.GravityLaw.RootIILimit (spinDensity IsHorizonCharge HoleEnd)

/-! ## 1. The flux is the stiffness times the rate of the twist -/

/-- **At the shape `Q + i e^{−P}` the stiffness to a twist is `2 e^{2P}`.** -/
theorem shear_at_field {n : ℕ} (i : Fin (n + 2)) (P Q : Coord 2 → ℝ) (r : Coord 2) :
    Stiff (fun t => coupling (ring i (gowdyPt P Q r) (t +ᵥ gowdyPt P Q r))) (2 * Real.exp (2 * P r)) := by
  have h := shear_stiffness i (gowdyPt P Q r)
  have e : (gowdyPt P Q r).im = Real.exp (-P r) := rfl
  have e2 : 2 / Real.exp (-P r) ^ 2 = 2 * Real.exp (2 * P r) := by
    rw [Gowdy.exp_two, Real.exp_neg, inv_pow, div_inv_eq_mul]
  rwa [e, e2] at h

/-- `K r` is the lattice's stiffness to a twist at the shape of the fabric at `r`. -/
def TwistStiff {n : ℕ} (i : Fin (n + 2)) (P Q : Coord 2 → ℝ) (K : Coord 2 → ℝ) : Prop :=
  ∀ r, Stiff (fun t => coupling (ring i (gowdyPt P Q r) (t +ᵥ gowdyPt P Q r))) (K r)

variable {n : ℕ} {i : Fin (n + 2)} {P Q K : Coord 2 → ℝ}

theorem TwistStiff.eq (h : TwistStiff i P Q K) (r : Coord 2) : K r / 2 = Real.exp (2 * P r) := by
  rw [(h r).unique (shear_at_field i P Q r)]
  ring_nf

/-- **The flux of the twist is half the stiffness times the rate of the twist.** -/
theorem twist_flux (h : TwistStiff i P Q K) : (fun r => K r / 2 * coordPartial 0 Q r) = spinDensity P Q := by
  funext r
  rw [h.eq r, spinDensity]

/-- **The field equation of the twist is the conservation of its flux.** -/
theorem flux_conserved (h : TwistStiff i P Q K) {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (hQ : ContDiffAt ℝ 2 Q r) :
    coordPartial 0 (fun r => K r / 2 * coordPartial 0 Q r) r = Real.exp (-2 * r 0) * coordPartial 1 (fun r => K r / 2 * coordPartial 1 Q r) r ↔ waveQ P Q r = 0 := by
  have dP : DifferentiableAt ℝ P r := hP.differentiableAt (by norm_num)
  have dE : DifferentiableAt ℝ (fun q => Real.exp (2 * P q)) r := (dP.const_mul 2).exp
  have q0 := differentiableAt_coordPartial hQ 0
  have q1 := differentiableAt_coordPartial hQ 1
  have e : ∀ j : Fin 2, (fun r => K r / 2 * coordPartial j Q r) = fun r => Real.exp (2 * P r) * coordPartial j Q r := fun j => by
    funext s
    rw [h.eq s]
  have key : coordPartial 0 (fun r => K r / 2 * coordPartial 0 Q r) r - Real.exp (-2 * r 0) * coordPartial 1 (fun r => K r / 2 * coordPartial 1 Q r) r =
      Real.exp (2 * P r) * waveQ P Q r := by
    rw [e 0, e 1, Calculus.coordPartial_mul dE q0, Calculus.coordPartial_mul dE q1, coordPartial_exp (dP.const_mul 2), coordPartial_exp (dP.const_mul 2), coordPartial_const_mul,
      coordPartial_const_mul, waveQ]
    ring
  rw [← sub_eq_zero, key, mul_eq_zero]
  exact or_iff_right (Real.exp_pos _).ne'

/-! ## 2. The flux through the horizon -/

variable {M a : ℝ}

/-- **The flux through the horizon of the rotating hole is `8J`.** -/
theorem horizon_flux (h : a < M) (ha : 0 < a) (hK : TwistStiff i (kerrP M a (D M a)) (kerrQ M a (D M a)) K) :
    IsHorizonCharge (D M a) (fun r => K r / 2 * coordPartial 0 (kerrQ M a (D M a)) r) (8 * angMom M a) := by
  have hM : 0 < M := ha.trans h
  have hs : 0 < M ^ 2 - a ^ 2 := by nlinarith
  have hD : 0 < D M a := Real.sqrt_pos.2 hs
  rw [twist_flux hK]
  exact (HoleEnd.outer hM hD (Real.sq_sqrt hs.le)).spin_charge.2

/-- **At the outer horizon shear over squeeze is the flux per area, squared**: `(π Φ/A₊)²`. -/
theorem stiffness_from_flux (h : a < M) (ha : 0 < a) (hK : TwistStiff i (kerrP M a (D M a)) (kerrQ M a (D M a)) K) {Φ : ℝ}
    (hΦ : IsHorizonCharge (D M a) (fun r => K r / 2 * coordPartial 0 (kerrQ M a (D M a)) r) Φ) {k l : ℝ}
    (hk : Stiff (fun t => coupling (ring i (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)) (t +ᵥ iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)))) k)
    (hl : Stiff (fun t => coupling (ring i (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)) (squeeze t (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha))))) l) :
    k / l = (Real.pi * Φ / area M a) ^ 2 := by
  have hM : 0 < M := ha.trans h
  have hD : 0 < D M a := Real.sqrt_pos.2 (by nlinarith)
  have hp := RH.HoleComplexTime.rp_pos'' h ha
  have hpi := Real.pi_pos
  rw [hΦ.unique hD (horizon_flux h ha hK), hk.unique (shear_stiffness i _), hl.unique (squeeze_stiffness i _), iy_im, area, rp_sq_add h.le ha.le, angMom]
  field_simp
  try norm_num

/-! ## 3. The gauge cell -/

section gauge

open MeasureTheory YangMills YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame
  YangMills.PinnedStiffness YangMills.StiffnessPair YangMills.TwistRatio YangMills.SurfaceGravity

variable {g : GaugeGroup} {L : ℕ+}

/-- **The share of shear is the mean of one unit of electric flux through the cell**, at the outer horizon of the hole whose two horizons are the cell's two levels `x ≥ y > 0`. -/
theorem share_is_electric_flux {m : ℕ} (j : Fin (m + 2)) (β : ℝ) {c : g.image} {ω : ℂ} (hc : IsScalar c ω) (hcc : c * c = 1) (N : Site L × Directions → ℤ) {x y : ℝ}
    (hx : x = cellX β (Measure.pi fun _ : Site L × Axis => coreHaar g) (fun p => c ^ N p)) (hy : y = cellY β (Measure.pi fun _ : Site L × Axis => coreHaar g) (fun p => c ^ N p))
    (hy0 : 0 < y) {z : ℍ} (hz : z.im = rp ((x + y) / 2) √(x * y) / √(x * y)) {k l : ℝ}
    (hk : Stiff (fun t => coupling (RH.LatticeStiffness.ring j z (t +ᵥ z))) k) (hl : Stiff (fun t => coupling (RH.LatticeStiffness.ring j z (squeeze t z))) l) :
    k / (k + l) = (∫ U, electricObs β ω 2 N 1 U ∂wilsonLaw g L β (coreHaar g)).re := by
  have hyx : y ≤ x := by
    rw [hx, hy]
    unfold cellX cellY
    exact pairY_le_pairX _ _ _
  have hx0 : 0 < x := hy0.trans_le hyx
  have hf : YangMills.ErgoStiffness.pairStiff x y = (∫ U, electricObs β ω 2 N 1 U ∂wilsonLaw g L β (coreHaar g)).re := by
    rw [hx, hy]
    exact RH.PenroseProcess.stiffness_eq_flux β hc hcc N
  rw [← hf, YangMills.ErgoStiffness.pairStiff, hk.unique (shear_stiffness j z), hl.unique (squeeze_stiffness j z), hz,
    (RH.PenroseProcess.rp_pair hy0.le hyx).1, div_pow, Real.sq_sqrt (mul_pos hx0 hy0).le]
  field_simp
  try ring

end gauge

end RH.LatticeStiffness
