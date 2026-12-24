import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossCombine
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossWeyl
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossAxial
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossFrame
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossDirection
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossLink
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossNormalized
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossGeometry
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 MeasureTheory R35.Loss YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

-- Direction and centering are unrestricted. The signed tilt may vanish.
example (r m : ℝ) :
    radial r (fun z => (z - m) * score r z - (1 - z ^ 2)) = 0 :=
  radial_ibp r m

example (r : ℝ) : radial r (fun z => z - R35.Loss.mean r) = 0 :=
  center_zero r

example (r : ℝ) :
    3 * Zβ r ≤ (4 + |r|) * radial r (fun z => 1 - z ^ 2) :=
  transverse_floor r |r| le_rfl

example (r : ℝ) :
    radial r (fun z => 1 - z ^ 2) ≤
      (3 + 2 * |r|) * radial r (fun z => (z - R35.Loss.mean r) ^ 2) :=
  axial_floor r |r| le_rfl

example (r a c : ℝ) (V : SUN 2) :
    (∫ U, (a * halfReTr (U * V) - c)^2 * plaqWeight r U ∂sunHaar 2) =
      radial r (fun z => (a * halfReTr V * z - c)^2) +
        (a^2 * (1 - halfReTr V^2) / 3) * radial r (fun z => 1-z^2) :=
  framed_square r a c V

example : momentComparison := combine_moment_bounds

example (r a c : ℝ) (V : SUN 2) :
    3 * a ^ 2 * Zβ r ≤ (4 + |r|) * (3 + 2 * |r|) *
      (∫ U, (a * halfReTr (U * V) - c)^2 * plaqWeight r U ∂sunHaar 2) :=
  (R35.Loss.direction r a c |r| le_rfl V).1

-- Canonical periodic geometry, including the lower size boundary.
example (x : LatticeSite 2) (ρ : Fin 4) : Function.Injective (incidentPlaq x ρ) :=
  incidentPlaq_injective le_rfl x ρ

variable {L : ℕ} [NeZero L]

example (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) :
    ∃ (r : ℝ) (W : SUN 2), 0 ≤ r ∧ r ≤ 6 ∧
      (∑ j : Fin 6, (staple U x ρ j : Matrix (Fin 2) (Fin 2) ℂ)) =
        (r : ℂ) • (W : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ g : SUN 2, wilsonAction 2 L β (updateLink U x ρ g) =
        linkRestAction L β U x ρ + 6 * β -
          (β * r / 2) * (Matrix.trace ((g * W : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re) ∧
      (∀ g : SUN 2, Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) =
        Real.exp (-linkRestAction L β U x ρ - 6 * β) * plaqWeight (β * r) (g * W)) :=
  fourD_link_boltzmann_collapse hL β U x ρ

example (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) :
    0 < ∫ g, Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) ∂sunHaar 2 :=
  normalizer_pos hL β U x ρ

example (hL : 2 ≤ L) (β a c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    let κ := 6 * |β|
    3 * a^2 * (∫ g, w g ∂sunHaar 2) ≤
      (4+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) ∧
    3 * (∫ g, (a * halfReTr (g * V))^2 * w g ∂sunHaar 2) ≤
      (1+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) :=
  one_link_linear hL β a c U x ρ V

example (hL : 2 ≤ L) (β a c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    let κ := 6 * |β|
    let Z := ∫ g, w g ∂sunHaar 2
    let err := (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) / Z
    3 * a^2 / ((4 + κ) * (3 + 2 * κ)) ≤ err ∧
    3 / ((1 + κ) * (3 + 2 * κ)) *
      ((∫ g, (a * halfReTr (g * V))^2 * w g ∂sunHaar 2) / Z) ≤ err :=
  normalized hL β a c U x ρ V

example (hL : 2 ≤ L) (c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L 0 (updateLink U x ρ g))
    (1:ℝ)/4 ≤ (∫ g, (halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) / (∫ g, w g ∂sunHaar 2) := by
  simpa only [abs_zero, mul_zero, add_zero, show (3:ℝ) / (4*3) = 1/4 by norm_num]
    using unit_trace hL 0 c U x ρ V

-- Specialize the locally certified radius at equality, without dividing by r.
example (hL : 2 ≤ L) (β a c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    ∃ (r : ℝ) (W : SUN 2), 0 ≤ r ∧ r ≤ 6 ∧
      (∑ j : Fin 6, (staple U x ρ j : Matrix (Fin 2) (Fin 2) ℂ)) =
        (r : ℂ) • (W : Matrix (Fin 2) (Fin 2) ℂ) ∧
      let κ := |β| * r
      3 * a^2 * (∫ g, w g ∂sunHaar 2) ≤
        (4+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) ∧
      3 * (∫ g, (a * halfReTr (g * V))^2 * w g ∂sunHaar 2) ≤
        (1+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) := by
  obtain ⟨r, W, hr, h6, sum, bound⟩ := one_link_local hL β a c U x ρ V
  exact ⟨r, W, hr, h6, sum, bound (|β| * r) le_rfl⟩

-- Expand the deficit itself, including both orders of each pair.
example (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4)
    {r : ℝ} {W : SUN 2}
    (hs : (∑ i : Fin 6, (staple U x ρ i : Matrix (Fin 2) (Fin 2) ℂ)) =
      (r : ℂ) • (W : Matrix (Fin 2) (Fin 2) ℂ)) :
    r^2 + (∑ i : Fin 6, ∑ j : Fin 6,
       (1 - halfReTr (staple U x ρ i * (staple U x ρ j)⁻¹))) = 36 :=
  staple_deficit U x ρ hs

example (hL : 2 ≤ L) (β a c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    let D := stapleDeficit U x ρ
    let κ := |β| * Real.sqrt (36-D)
    0 ≤ D ∧ D ≤ 36 ∧
    3 * a^2 * (∫ g, w g ∂sunHaar 2) ≤
      (4+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) ∧
    3 * (∫ g, (a * halfReTr (g * V))^2 * w g ∂sunHaar 2) ≤
      (1+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) :=
  one_link_geometry hL β a c U x ρ V

-- No choice of measurable or continuous exterior frames is an input.
local notation "Ω" => LatticeConfig 2 L

example (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4)
    {F P : Ω → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hF : ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ g : SUN 2,
      F (updateLink U x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U) :
    let κ := 6 * |β|
    3 * wilsonExpectation 2 L β (fun U => F U ^ 2) ≤
      (1 + κ) * (3 + 2 * κ) * wilsonExpectation 2 L β (fun U => (F U - P U) ^ 2) :=
  wilson_linear_loss hL β x ρ hf hp hF hP

example (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4)
    {F P : Ω → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hF : ∀ U : Ω, ∃ V : SUN 2, ∀ g : SUN 2, F (updateLink U x ρ g) = halfReTr (g * V))
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U) :
    let κ := 6 * |β|
    3 / ((4 + κ) * (3 + 2 * κ)) ≤
      wilsonExpectation 2 L β (fun U => (F U - P U) ^ 2) :=
  wilson_unit_loss hL β x ρ hf hp hF hP

-- Signed sums retain their cross terms inside both squares.
example {ι : Type*} (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4)
    (s : Finset ι) (w : ι → ℝ) (F : ι → Ω → ℝ) {P : Ω → ℝ}
    (hf : ∀ i ∈ s, Continuous (F i)) (hp : Continuous P)
    (hF : ∀ i ∈ s, ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ g : SUN 2,
      F i (updateLink U x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U) :
    let κ := 6 * |β|
    3 * wilsonExpectation 2 L β (fun U => (∑ i ∈ s, w i * F i U)^2) ≤
      (1+κ) * (3+2*κ) *
        wilsonExpectation 2 L β (fun U => ((∑ i ∈ s, w i * F i U) - P U)^2) :=
  wilson_signed_loss hL β x ρ s w F hf hp hF hP

example {ι : Type*} (s : Finset ι) (c : ι → ℝ) (W : ι → SUN 2) :
    ∃ (r : ℝ) (V : SUN 2), 0 ≤ r ∧ ∀ g : SUN 2,
      (∑ i ∈ s, c i * halfReTr (g * W i)) = r * halfReTr (g * V) :=
  signed_trace s c W

#print axioms YMCentre.Toy2D.NeutralMultiplicity.junctionTrace
#print axioms YMCentre.Toy2D.NeutralMultiplicity.centeredJunction
#print axioms YMCentre.Toy2D.NeutralMultiplicity.haar_junctionTrace_mean
#print axioms YMCentre.Toy2D.NeutralMultiplicity.haar_junctionTrace_sq
#print axioms YMCentre.Toy2D.NeutralMultiplicity.haar_centeredJunction_mean
#print axioms YMCentre.Toy2D.NeutralMultiplicity.haar_centeredJunction_sq
#print axioms R35.Loss.radial
#print axioms R35.Loss.radial_integrable
#print axioms R35.Loss.radial_mono
#print axioms R35.Loss.radial_add
#print axioms R35.Loss.radial_sub
#print axioms R35.Loss.radial_scale
#print axioms R35.Loss.radial_const
#print axioms R35.Loss.momentComparison
#print axioms R35.Loss.combine_moment_bounds
#print axioms R35.Loss.score
#print axioms R35.Loss.radial_ibp
#print axioms R35.Loss.mean
#print axioms R35.Loss.center_zero
#print axioms R35.Loss.mean_bound
#print axioms R35.Loss.transverse_floor
#print axioms R35.Loss.axial_floor
#print axioms R35.Loss.radial_square
#print axioms R35.Loss.uncentered_square
#print axioms R35.Loss.framed_square
#print axioms R35.Loss.direction
#print axioms R35.Loss.one_link_local
#print axioms R35.Loss.one_link_linear
#print axioms R35.Loss.normalizer_pos
#print axioms R35.Loss.normalized
#print axioms R35.Loss.unit_trace
#print axioms R35.Loss.stapleDeficit
#print axioms R35.Loss.staple_deficit
#print axioms R35.Loss.one_link_geometry
#print axioms R35.Loss.wilson_linear_loss
#print axioms R35.Loss.wilson_unit_loss
#print axioms R35.Loss.signed_trace
#print axioms R35.Loss.wilson_signed_loss
#print axioms YMCentre.StrongCoupling.incidentPlaq_injective
#print axioms YMCentre.StrongCoupling.fourD_link_boltzmann_collapse
