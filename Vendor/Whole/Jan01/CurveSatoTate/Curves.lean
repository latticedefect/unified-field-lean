import Vendor.Whole.Jan01.CurveSatoTate.Law
import Vendor.Whole.Jan01.CurveSatoTate.Wilson
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Conclusion

/-!
# CurveSatoTate.Curves: the angle group of every elliptic curve, and the one-link law its primes sample

`RH.WaveDoors.second_moment_join` (D6 of the big picture) set the tree's Sato–Tate moment of a wave beside OpenAI's `full_of_moment` and
found that neither supplied the other: for a wave the tree has no closed group that contains the angles and no windowed mean, so
`WaveAngleGroup` asks only for the moment. For an elliptic curve over ℚ both are in OpenAI's rank proof.

* `AngleGroup a G`: phases in `G` with real parts `a_p/(2√p)` (the Frobenius angles, lifted into `G`), equidistributed in log windows.
* **`angleGroup_full`**: every angle group of a short integral curve is full: OpenAI's `ST.shape`, with the Rankin bound of every curve
  (`Join.ST.RankinService`, from modularity).
* **`curve_angleGroup`**: every elliptic curve over ℚ has one (`curve_law`).
* **`curve_second_moment_join`**: the curve's form of `second_moment_join`, with the angles in the group: the window mean of `cos²θ_p` tends to
  the group's Haar moment, which is the Sato–Tate value `1/4`.
* **`curve_wilson`**: at every coupling `β` the primes of every elliptic curve, weighted by `e^{2β cos θ_p}`, sample the one-link lattice law
  of its angle group. For the billiard's waves this is `RH.GLnGalois.wilson_of_wave`, on constantterm/gln; for curves it needs nothing.

**Not here.** That the angle group of a curve without complex multiplication is all of `SU(2)`, where this law would be `SU(2)`'s
(`RH.WilsonLoops.wilsonLaw`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveSatoTate

open MeasureTheory Filter Topology Set Real WeierstrassCurve
open scoped Quaternion
open OAI.NumberTheory.BSD.RADCOM

/-- **An angle group of the traces `a`**: a closed subgroup of the unit quaternions with phases at the good primes whose real parts are
`a_p/(2√p)`, equidistributed in log windows for its Haar measure. -/
def AngleGroup (a : Nat.Primes → ℤ) (G : QGroup) : Prop :=
  ∃ (B : EvalBase.{1}) (R : Rotation B G), R.Haar ∧ R.Trace a

/-- **Every angle group of a curve is full**: OpenAI's `shape` with the Rankin bound of every curve. -/
theorem angleGroup_full {E : Curve} {G : QGroup} (h : AngleGroup E.tr G) : G.Full := by
  obtain ⟨B, R, haar, tr⟩ := h
  exact ST.shape R E.tr haar tr (Join.ST.RankinService.bound E)

/-- **Every elliptic curve over ℚ has an angle group.** -/
theorem curve_angleGroup (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : Curve) (c : VariableChange ℚ) (G : QGroup), c • E = W.weier ℚ ∧ AngleGroup W.tr G := by
  obtain ⟨W, c, hc⟩ := exists_short_model E
  obtain ⟨B, G, R, -, haar, tr⟩ := curve_law W
  exact ⟨W, c, G, hc, B, R, haar, tr⟩

/-- **The second moments side by side, for a curve, with the angles in the group**: the window mean of `cos²θ_p` tends to the Haar
moment of the angle group, the group is full, and its moment is the Sato–Tate value `∫₀^π cos²θ (2/π) sin²θ dθ = 1/4`. -/
theorem curve_second_moment_join (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : Curve) (c : VariableChange ℚ) (G : QGroup), c • E = W.weier ℚ ∧ AngleGroup W.tr G ∧ G.Full ∧
      Tendsto (fun n : ℝ => ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * cosAngle W.tr p ^ 2) atTop (𝓝 (QGroup.moment G)) ∧
      QGroup.moment G = ∫ θ in (0 : ℝ)..π, cos θ ^ 2 * RH.HeckeAngleLaw.haar θ ∧ QGroup.moment G = 1 / 4 := by
  obtain ⟨W, c, G, hc, hA⟩ := curve_angleGroup E
  have hG := angleGroup_full hA
  obtain ⟨B, R, haar, tr⟩ := hA
  exact ⟨W, c, G, hc, ⟨B, R, haar, tr⟩, hG, window_moment haar tr, moment_eq_satoTate hG, moment_full hG⟩

/-- **The primes of every elliptic curve over ℚ sample the one-link lattice law of its angle group, at every coupling.** -/
theorem curve_wilson (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : Curve) (c : VariableChange ℚ) (G : QGroup), c • E = W.weier ℚ ∧ AngleGroup W.tr G ∧ G.Full ∧
      ∀ (β : ℝ) (f : ℝ → ℝ), Continuous f → Tendsto (wilsonMean W.tr β f) atTop (𝓝 (wilsonG G β f)) := by
  obtain ⟨W, c, G, hc, hA⟩ := curve_angleGroup E
  have hG := angleGroup_full hA
  obtain ⟨B, R, haar, tr⟩ := hA
  exact ⟨W, c, G, hc, ⟨B, R, haar, tr⟩, hG, fun β f hf => wilson_window haar tr β hf⟩

end RH.CurveSatoTate
