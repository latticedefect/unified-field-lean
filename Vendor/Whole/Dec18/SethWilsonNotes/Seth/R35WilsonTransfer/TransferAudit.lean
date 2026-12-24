import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.Symmetry
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.Positivity
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Basic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.SignFlip
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.TemporalSheet
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Action
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.AxisPerm
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchCoshSharp
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchCosh
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSquare
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchFiber
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeEven
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.Patch
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeHaar
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeIncident
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeAction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchExpand
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchMoment
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeWalk
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeAvoid
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeOrientation
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeShell
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchAnchor
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchPoint
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeTrace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSource
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchProfile
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeMixed
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeLaw
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchPlacement
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchMargin
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeMoment
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeHilbert
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeTilt
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeResponse
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeExterior
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchMixed
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeRatio
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeAdjust
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeResidual
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchRecover
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchDraw
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeAxis
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeMasks
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSlice
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeSharp
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeBoundary
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeEndpoint

set_option autoImplicit false

open MeasureTheory StatementsV3
open scoped RealInnerProductSpace

namespace R35.Spokes
open R35.Cross

local notation "G" => SUN 2
variable {L : ℕ} (x : LatticeSite L) (U : LatticeConfig 2 L)
  (g : V → G) {β : ℝ}

-- The same six variables enter the actual stored links and both sorts of plaquette.
example (hL : 2 ≤ L) (i : Axis) : refill U x g (YMCentre.StrongCoupling.shiftBack x i.castSucc)
    i.castSucc = (g (i,true))⁻¹ := refill_neg hL U x g i

example (y : LatticeSite L) : refill U x g y 3 = U y 3 := refill_time U x g y
example (hL : 2 ≤ L) : spoke (refill U x g) x = g := spoke_refill hL U x g
example (hL : 2 ≤ L) : (oct.image (incident x)).card = 12 := incident_card hL x
example (hL : 2 ≤ L) : (mixed x).card = 12 := mixed_card hL x
example (hL : 2 ≤ L) : z (refill U x g) x = z U x := z_refill_eq hL U x g

example (hL : 2 ≤ L) {e : E} (he : e ∈ oct) :
    Triangle.D β (hol (refill U x g) (incident x e)) =
    Triangle.D β (g (left e) * z U x e * (g (right e))⁻¹) := incident_D hL β U x g he

example (hL : 2 ≤ L) : mixedTrace x U g = ∑ v : V, ∑ t : Bool,
    YMCentre.Compactified.halfReTr (g v * mixedTail x U v t) := mixedTrace_sum hL x U g

example (hL : 2 ≤ L) : mixedTrace x U ((fun _ => YMIRBasin.ConcreteHaar.negOne) * g) = -mixedTrace x U g :=
  mixedTrace_neg hL x U g

example (hL : 2 ≤ L) : (∫ a, mixedTrace x U a ^ 2 ∂vertexHaar) ≤ 6 := mixedTrace_sq hL x U
example : 0 < temporal β x U := temporal_pos β x U
example (hL : 2 ≤ L) : temporal β x U = Real.exp (-(12 * β)) *
    ∫ a, Real.cosh (β * mixedTrace x U a) ∂vertexHaar := temporal_even hL β x U

example (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50) : |inner β x (fun _ => 1) U / temporal β x U - 1| ≤ 1/40 := ratio hL hβ h x U
example (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50) {d : ℕ} (hd : 6 ≤ d) :
    |inner β x (fun _ => 1) U / temporal β x U - 1| / dst d ≤ 2/5 :=
  ratio_contraction hL hβ h x U hd

variable [NeZero L] {F : LatticeConfig 2 L → ℝ}

example (hL : 2 ≤ L) (hF : Continuous F) : (∫ X, F X ∂(latticeHaar 2 L)) =
    ∫ X, ∫ a, F (refill X x a) ∂vertexHaar ∂(latticeHaar 2 L) := integral_refill hL x hF

example (hL : 2 ≤ L) : Real.exp (-wilsonAction 2 L β (refill U x g)) =
    prefactor β * weight β (outside x) U * weight β (mixed x) (refill U x g) *
    Patch.full.product β ∅ (z U x) g := weight_refill hL β x U g

example (hL : 2 ≤ L) (hF : Continuous F) : Integrable (fun X => weight β (outside x) X * inner β x F X)
    (latticeHaar 2 L) := integrable_reduced hL β x hF

example (hL : 2 ≤ L) : wilsonPartitionFunction 2 L β = prefactor β * reduced β x (fun _ => 1) :=
  partition hL β x
example (hL : 2 ≤ L) : 0 < reduced β x (fun _ => 1) := reduced_pos hL β x
example (hL : 2 ≤ L) (hF : Continuous F) : wilsonExpectation 2 L β F = reduced β x F / reduced β x (fun _ => 1) :=
  expectation hL β x hF

example (hL : 2 ≤ L) (hF : Continuous F) (c d : LatticeConfig 2 L → ℝ) : wilsonExpectation 2 L β F =
    (∫ X, weight β (outside x) X * anchored β x F X (c X) ∂(latticeHaar 2 L)) /
    (∫ X, weight β (outside x) X * anchored β x (fun _ => 1) X (d X) ∂(latticeHaar 2 L)) :=
  expectation_anchor hL β x hF c d

example (A J : C(LatticeConfig 2 L, ℝ)) :
    ⟪state β A, state β J⟫ = wilsonExpectation 2 L β (fun X => A X * J X) := state_inner β A J

example (A : C(LatticeConfig 2 L, ℝ)) (f : Lp ℝ 2 (latticeHaar 2 L)) :
    ∀ᵐ X ∂(latticeHaar 2 L), multiplier A f X = A X * f X := multiplier_ae A f
end R35.Spokes

namespace R35.Cross.Patch

local notation "G" => SUN 2
variable (P : Patch) (Z : E → G) {β : ℝ}

example : (∫ u, YMCentre.Compactified.halfReTr u ^ 2 ∂(sunHaar 2)) = 1/4 := trace_sq
example {u : ℝ} (hu : |u| ≤ 18/25) : Real.cosh u - 1 ≤ 53/100 * u^2 := cosh_error_sharp hu
example (Q : Pattern) (S : Finset E) :
    (ofPattern Q).kernel β S Z = Cross.kernel β (41/50) Q S Z := ofPattern_kernel Q β S Z

example : (∑ S ∈ P.masks, P.kernel β S Z) =
    (∫ a, ∏ e ∈ P.edges, (1 + P.edge β Z a e) ∂vertexHaar) - 1 := P.recover β Z

example (hβ : 0 ≤ β) (h : β ≤ 3/50) : (∑ S ∈ P.masks, |P.kernel β S Z|) ≤ 1/160 := P.joint_kernel hβ h Z
example : (∑ S ∈ P.masks, P.mixedCost S) ≤ 1/40 := P.mixed_total_le
example {A : Finset V} {d : ℕ} (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d) :
    (∑ S ∈ P.masks, P.mixedCost S) ≤ 2/5 * dst d := P.mixed_threshold hA ha hd

variable {L : ℕ} (x : LatticeSite L) (U : LatticeConfig 2 L)
example (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50) (w : Finset E → ℝ) (hw : ∀ S ∈ P.masks, |w S| ≤ 1) :
    |∑ S ∈ P.masks, w S * P.correction β x U S Z| ≤ 1/40 :=
  P.correction_signed hL hβ h x U Z hw

example : (∑ S ∈ every.masks, every.correction β x U S (Spokes.z U x)) =
    Spokes.inner β x (fun _ => 1) U / Spokes.temporal β x U - 1 := recover_ratio β x U
end R35.Cross.Patch

namespace R35.Spokes
open R35.Cross

variable {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
  (x : LatticeSite L)
local notation "Ω" => LatticeConfig 2 L

include hL hβ h

example : ‖siteOp hL hβ h x‖ ≤ 1/39 := siteOp_norm hL hβ h x

example (F J : C(Ω, ℝ)) (hF : Exterior x F) (hJ : Exterior x J) :
    ⟪state β F, siteOp hL hβ h x (state β J)⟫ =
      wilsonExpectation 2 L β (fun U => F U * J U) -
        reference β x (fun U => F U * J U) := site_entry hL hβ h x F J hF hJ

example (F J : C(Ω, ℝ)) (hF : Exterior x F) (hJ : Exterior x J) :
    |wilsonExpectation 2 L β (fun U => F U * J U) -
      reference β x (fun U => F U * J U)| ≤
      1/39 * Real.sqrt (wilsonExpectation 2 L β (fun U => F U ^ 2)) *
        Real.sqrt (wilsonExpectation 2 L β (fun U => J U ^ 2)) :=
  site_bound hL hβ h x F J hF hJ

example (P : Patch) (w : Finset E → C(Ω, ℝ)) (hw : ∀ S ∈ P.masks, ∀ U, |w S U| ≤ 1) :
    ‖signedOp hL hβ h x P w‖ ≤ 1/39 := signed_bound hL hβ h x P w hw

example (P : Patch) (w : Finset E → C(Ω, ℝ)) (hw : ∀ S ∈ P.masks, Exterior x (w S))
    (F J : C(Ω, ℝ)) (hF : Exterior x F) (hJ : Exterior x J) :
    ⟪state β F, signedOp hL hβ h x P w (state β J)⟫ =
      reference β x (fun U => F U * J U * P.signed β x w U) :=
  signed_entry hL hβ h x P w hw F J hF hJ

example (P : Patch) : (∑ S ∈ P.masks, ‖maskOp hL hβ h x P S‖) ≤ 1/39 :=
  mask_total hL hβ h x P

example : siteOp hL hβ h x = ∑ S ∈ Patch.every.masks, maskOp hL hβ h x Patch.every S :=
  site_sum hL hβ h x
end R35.Spokes

namespace R35.Cross.Patch
variable (P : Patch) {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℕ} [NeZero L] {β p : ℝ} (x : LatticeSite L)
  (Z : C(LatticeConfig 2 L × X × Y, E → SUN 2))

example (S : Finset E) (U : LatticeConfig 2 L) (f : Lp ℝ 2 ν) :
    ∀ᵐ i ∂μ, P.T μ ν β x S Z U f i = ∫ o, P.correction β x U S (Z (U,i,o)) * f o ∂ν :=
  P.T_ae μ ν β x S Z U f

variable (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50)
  {A : Finset V} {d : ℕ} (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d)
include hL hβ h hA ha hd

example (U : LatticeConfig 2 L) :
    (∑ S ∈ P.masks, ‖(fac S.card / dst d) • P.T μ ν β x S Z U‖) ≤ 2/5 :=
  P.normalized_sum μ ν hL hβ h x Z hA ha hd U

example (U : LatticeConfig 2 L) {w : Finset E → ℝ} (hw : ∀ S ∈ P.masks, |w S| ≤ 1) :
    ‖∑ S ∈ P.masks, w S • ((fac S.card / dst d) • P.T μ ν β x S Z U)‖ ≤ 2/5 :=
  P.signed_norm μ ν hL hβ h x Z hA ha hd U hw

example (hp : 1 ≤ p) :
    let f := P.mass μ ν β p x Z
    Integrable (fun U => f U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (∀ U, f U ^ (1/p) ≤ 2/5 * dst d) ∧
      (wilsonExpectation 2 L β f) ^ (1/p) ≤ 2/5 * dst d :=
  P.wilson_moment μ ν hL hβ h x Z hA ha hd hp
end R35.Cross.Patch

namespace R35.Cross

example : Placement.codes.card = 74 := Placement.count_codes

example (a b c j : ℕ) : (⟨a,b,c⟩ : Placement.Code) ∈ Placement.codes ∧ j = 6-a-b-c ↔
    ∃ Q : Placement, Q.k1 = a ∧ Q.k2 = b ∧ Q.k3 = c ∧ Q.k4 = j :=
  Placement.realizable a b c j

example : Placement.pathCore.k1 = 0 ∧ Placement.pathCore.k2 = 3 ∧
    Placement.pathCore.k3 = 3 ∧ Placement.pathCore.k4 = 0 ∧ Placement.pathCore.d = 9 ∧
    Placement.pathCore.A34 = {v0,v1,v2} ∧
    Placement.pathCore.io (fun _ => 0) (1, fun _ => false) = {(v3,v4)} ∧
    ¬IsTriangle Placement.pathCore.A34 := Placement.pathCore_data

example (R : Placement) (τ : Placement.Times) (ω : Draw) :
    (∑ S ∈ (R.patch τ ω).masks, (R.patch τ ω).mixedCost S) ≤ 39/100 * dst R.d :=
  (R.patch τ ω).mixed_margin (R.supported τ ω) R.counts.2.2.2.1 R.counts.2.2.2.2
end R35.Cross

namespace R35.Cross.Placement

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℕ} [NeZero L] {β p : ℝ} (x : LatticeSite L)

example (R : Placement) (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 1 ≤ p)
    (Z : Times → Draw → C(LatticeConfig 2 L × X × Y, E → SUN 2)) :
    let f := fun τ ω => (R.patch τ ω).mass μ ν β p x (Z τ ω)
    (∀ U, R.value (fun τ ω => f τ ω U ^ (1/p)) / dst R.d ≤ 2/5) ∧
      R.value (fun τ ω => (wilsonExpectation 2 L β (f τ ω)) ^ (1/p)) / dst R.d ≤ 2/5 :=
  R.contraction μ ν hL hβ h x hp Z

example (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (Z : C(LatticeConfig 2 L × X × Y, E → SUN 2)) (U : LatticeConfig 2 L)
    (τ : Times) (ω : Draw) {w : Finset E → ℝ}
    (hw : ∀ S ∈ (pathCore.patch τ ω).masks, |w S| ≤ 1) :
    ‖∑ S ∈ (pathCore.patch τ ω).masks, w S •
      ((fac S.card / dst 9) • (pathCore.patch τ ω).T μ ν β x S Z U)‖ ≤ 2/5 :=
  pathCore_signed μ ν hL hβ h x Z U τ ω hw
end R35.Cross.Placement

namespace R35.Spokes
open R35.Cross YMCentre.Twist.ElectricRP

variable {L : ℕ} [NeZero L] (x : LatticeSite L) {β : ℝ}
local notation "Ω" => LatticeConfig 2 L

example (F : C(Ω, ℝ)) :
    wilsonExpectation 2 L β (fun U => F (axisConfig (swapTime 0) U)) =
    wilsonExpectation 2 L β F := expectation_axis (swapTime 0) β F.continuous

example {t : ZMod L} (ht : t ≠ x 0) (F : C(Slice 0 t, ℝ)) :
    Exterior (axisSite (swapTime 0) x) (orient 0 (probe F)) := probe_ext 0 x ht F

variable (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50)
include hL hβ h

example {s t : ZMod L} (hs : s ≠ x 0) (ht : t ≠ x 0)
    (F : C(Slice 0 s, ℝ)) (J : C(Slice 0 t, ℝ)) :
    ⟪physical 0 β (probe F),
      siteOp hL hβ h (axisSite (swapTime 0) x) (physical 0 β (probe J))⟫ =
    wilsonExpectation 2 L β (fun U => probe F U * probe J U) -
      referenceAt 0 β x (fun U => probe F U * probe J U) :=
  slice_entry hL hβ h 0 x hs ht F J

example (d : Fin 4) {s t : ZMod L} (hs : s ≠ x d) (ht : t ≠ x d)
    (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ)) :
    |wilsonExpectation 2 L β (fun U => probe F U * probe J U) -
      referenceAt d β x (fun U => probe F U * probe J U)| ≤
      1/39 * Real.sqrt (wilsonExpectation 2 L β (fun U => probe F U ^ 2)) *
        Real.sqrt (wilsonExpectation 2 L β (fun U => probe J U ^ 2)) :=
  slice_bound hL hβ h d x hs ht F J

example (R : Placement) (τ : Placement.Times) (ω : Draw) :
    (∑ S ∈ (R.patch τ ω).masks, ‖maskOp hL hβ h x (R.patch τ ω) S‖) ≤ 2/5 * dst R.d :=
  placement_sharp hL hβ h x R τ ω

example (R : Placement) (τ : Placement.Times) (ω : Draw)
    (w : Finset E → C(Ω, ℝ)) (hw : ∀ S ∈ (R.patch τ ω).masks, ∀ U, |w S U| ≤ 1) :
    ‖signedOp hL hβ h x (R.patch τ ω) w‖ ≤ 2/5 * dst R.d :=
  placement_signed hL hβ h x R τ ω w hw

example {d : ℕ} (hd : 6 ≤ d) :
    (∑ S ∈ Patch.every.masks, ‖maskOp hL hβ h x Patch.every S‖) ≤ 2/5 * dst d :=
  all_supports hL hβ h x hd

example {d : ℕ} (hd : 6 ≤ d) :
    ‖siteOp hL hβ h x‖ ≤ 2/5 * dst d := site_sharp hL hβ h x hd

end R35.Spokes

namespace R35.Spokes
open YMCentre.Twist.ElectricRP
variable {L : ℕ} [NeZero L] (d : Fin 4) {β : ℝ} (x : LatticeSite L) (s t : ZMod L)

-- Input time t and output time s are allowed to coincide.
example (F : C(Slice d s, ℝ)) :
    ‖vector β F‖ = Real.sqrt (wilsonExpectation 2 L β (fun U => probe F U ^ 2)) :=
  vector_norm β F

example (T : Space L →L[ℝ] Space L) :
    ‖compress d β s t T‖ ≤ ‖T‖ := compress_le d β s t T

example (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ)) :
    ⟪vector β F, transfer d β s t (vector β J)⟫ =
      wilsonExpectation 2 L β (fun U => probe F U * probe J U) :=
  transfer_entry d β F J

variable (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50)
include hL hβ h

example : transfer d β s t - comparison hL hβ h d x s t =
    compress d β s t (siteOp hL hβ h (axisSite (swapTime d) x)) :=
  transfer_difference hL hβ h d x s t

example (hs : s ≠ x 0) (ht : t ≠ x 0)
    (F : C(Slice 0 s, ℝ)) (J : C(Slice 0 t, ℝ)) :
    ⟪vector β F, comparison hL hβ h 0 x s t (vector β J)⟫ =
      referenceAt 0 β x (fun U => probe F U * probe J U) :=
  comparison_entry hL hβ h 0 x s t hs ht F J

example : ‖transfer d β s t - comparison hL hβ h d x s t‖ ≤ 1/39 :=
  difference_le hL hβ h d x s t
end R35.Spokes

namespace R35.Spokes
open YMCentre.Twist.ElectricRP R35.Cross

variable {L : ℕ} [NeZero L] (d : Fin 4) {β : ℝ} (x : LatticeSite L) (s t : ZMod L)

example : ‖transfer d β s t‖ = 1 := transfer_norm d β s t

variable (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50)
include hL hβ h

example : transfer d β s t - comparison hL hβ h d x s t =
    ∑ S ∈ Patch.every.masks, boundaryMask hL hβ h d x s t Patch.every S :=
  boundary_sum hL hβ h d x s t

example {n : ℕ} (hn : 6 ≤ n) :
    (∑ S ∈ Patch.every.masks, ‖boundaryMask hL hβ h d x s t Patch.every S‖) ≤ 2/5 * dst n :=
  boundary_total hL hβ h d x s t hn

example (R : Placement) (τ : Placement.Times) (ω : Draw) :
    (∑ S ∈ (R.patch τ ω).masks, ‖boundaryMask hL hβ h d x s t (R.patch τ ω) S‖) ≤
      2/5 * dst R.d := boundary_placement hL hβ h d x s t R τ ω

example (R : Placement) (τ : Placement.Times) (ω : Draw)
    (w : Finset E → C(LatticeConfig 2 L, ℝ))
    (hw : ∀ S ∈ (R.patch τ ω).masks, ∀ U, |w S U| ≤ 1) :
    ‖compress d β s t (signedOp hL hβ h (axisSite (swapTime d) x) (R.patch τ ω) w)‖ ≤
      2/5 * dst R.d := boundary_signed hL hβ h d x s t R τ ω w hw

example {n : ℕ} (hn : 6 ≤ n) :
    ‖transfer d β s t - comparison hL hβ h d x s t‖ / dst n ≤ 2/5 :=
  difference_ratio hL hβ h d x s t hn

example (F : C(Slice 0 (x 0 - 1), ℝ)) (J : C(Slice 0 (x 0 + 1), ℝ)) :
    let T := transfer 0 β (x 0 - 1) (x 0 + 1)
    let B := comparison hL hβ h 0 x (x 0 - 1) (x 0 + 1)
    ⟪vector β F, T (vector β J)⟫ = wilsonExpectation 2 L β (fun U => probe F U * probe J U) ∧
    ⟪vector β F, B (vector β J)⟫ = referenceAt 0 β x (fun U => probe F U * probe J U) ∧
    T - B = ∑ S ∈ Patch.every.masks,
      boundaryMask hL hβ h 0 x (x 0 - 1) (x 0 + 1) Patch.every S ∧
    ‖T - B‖ / dst 6 ≤ 2/5 :=
  past_future hL hβ h x F J (n := 6) (by decide)
end R35.Spokes

-- Axis dependency declarations
#print axioms YMCentre.Reflection.wilsonPartitionFunction_pos
#print axioms YMCentre.Reflection.wilsonExpectation_const
#print axioms YMCentre.Reflection.siteReflectSite
#print axioms YMCentre.Reflection.siteReflectSite_zero
#print axioms YMCentre.Reflection.siteReflectSite_of_ne
#print axioms YMCentre.Reflection.siteReflectSite_involutive
#print axioms YMCentre.Reflection.latticeShift_siteReflectSite_zero
#print axioms YMCentre.Reflection.siteReflectSite_latticeShift_zero_idem
#print axioms YMCentre.Reflection.siteReflectSite_latticeShift_zero_involutive
#print axioms YMCentre.Reflection.siteReflectSite_latticeShift_of_ne
#print axioms YMCentre.Reflection.siteReflectConfig
#print axioms YMCentre.Reflection.siteReflectConfig_zero
#print axioms YMCentre.Reflection.siteReflectConfig_of_ne
#print axioms YMCentre.Reflection.siteReflectConfig_involutive
#print axioms YMCentre.Reflection.siteReflectLink
#print axioms YMCentre.Reflection.siteReflectLink_snd
#print axioms YMCentre.Reflection.siteReflectLink_involutive
#print axioms YMCentre.Reflection.flatReflect
#print axioms YMCentre.Reflection.measurePreserving_flatReflect
#print axioms YMCentre.Reflection.siteReflectConfig_eq_uncurry
#print axioms YMCentre.Reflection.measurePreserving_siteReflectConfig
#print axioms YMCentre.Reflection.re_trace_inv_SUN
#print axioms YMCentre.Reflection.plaquetteHolonomy_siteReflect_spatial
#print axioms YMCentre.Reflection.plaquetteHolonomy_siteReflect_zero
#print axioms YMCentre.Reflection.wilsonAction_siteReflect
#print axioms YMCentre.Reflection.siteReflectEquiv
#print axioms YMCentre.Reflection.siteReflectEquiv_apply
#print axioms YMCentre.Reflection.wilsonPartitionFunction_siteReflect
#print axioms YMCentre.Reflection.wilsonExpectation_siteReflect
#print axioms YMCentre.Reflection.instNeZeroTwoMul
#print axioms YMCentre.Reflection.isBdryLink
#print axioms YMCentre.Reflection.isPosLink
#print axioms YMCentre.Reflection.isNegLink
#print axioms YMCentre.Reflection.SupportedOnPosHalf
#print axioms YMCentre.Reflection.BdryLinks
#print axioms YMCentre.Reflection.PosLinks
#print axioms YMCentre.Reflection.linkReflect
#print axioms YMCentre.Reflection.assembleConfig
#print axioms YMCentre.Reflection.actionBdry
#print axioms YMCentre.Reflection.actionHalf
#print axioms YMCentre.Reflection.wilsonAction_assembleConfig
#print axioms YMCentre.Reflection.halfSpaceIntegral
#print axioms YMCentre.Reflection.wilsonIntegral_siteReflect_mul_eq
#print axioms YMCentre.Reflection.wilsonIntegral_siteReflection_nonneg
#print axioms YMCentre.Reflection.wilsonExpectation_siteReflection_nonneg
#print axioms YMCentre.Reflection.wilsonExpectation_siteReflection_gram_nonneg
#print axioms YMCentre.Twist.Tw
#print axioms YMCentre.Twist.q
#print axioms YMCentre.Twist.pair
#print axioms YMCentre.Twist.pair_eq
#print axioms YMCentre.Twist.tw
#print axioms YMCentre.Twist.dot
#print axioms YMCentre.Twist.Ze
#print axioms YMCentre.Twist.Duality
#print axioms YMCentre.Twist.DZ
#print axioms YMCentre.Twist.ends
#print axioms YMCentre.Twist.plane
#print axioms YMCentre.Twist.act
#print axioms YMCentre.Twist.S4Symm
#print axioms YMCentre.Twist.DualityAt
#print axioms YMCentre.Twist.DualityAll
#print axioms YMCentre.Twist.zSoft
#print axioms YMCentre.Twist.zHard
#print axioms YMCentre.Twist.e3
#print axioms YMCentre.Twist.twEquiv
#print axioms YMCentre.Twist.sum3
#print axioms YMCentre.Twist.sum_split
#print axioms YMCentre.Twist.sum_tw
#print axioms YMCentre.Twist.forall3
#print axioms YMCentre.Twist.forall_tw
#print axioms YMCentre.Twist.zmod2_cases
#print axioms YMCentre.Twist.ElectricRP.rtr
#print axioms YMCentre.Twist.ElectricRP.cs
#print axioms YMCentre.Twist.ElectricRP.val_one_two
#print axioms YMCentre.Twist.ElectricRP.one_add_one_two
#print axioms YMCentre.Twist.ElectricRP.negOne_mul_self
#print axioms YMCentre.Twist.ElectricRP.negOne_comm
#print axioms YMCentre.Twist.ElectricRP.cs_zero
#print axioms YMCentre.Twist.ElectricRP.cs_one
#print axioms YMCentre.Twist.ElectricRP.cs_add
#print axioms YMCentre.Twist.ElectricRP.cs_comm
#print axioms YMCentre.Twist.ElectricRP.cs_inv
#print axioms YMCentre.Twist.ElectricRP.cs_mul_inv
#print axioms YMCentre.Twist.ElectricRP.cs_mul_cs_mul
#print axioms YMCentre.Twist.ElectricRP.rtr_cs_mul
#print axioms YMCentre.Twist.ElectricRP.neg_one_pow_val_add
#print axioms YMCentre.Twist.ElectricRP.flipConfig
#print axioms YMCentre.Twist.ElectricRP.cobd
#print axioms YMCentre.Twist.ElectricRP.plaquetteHolonomy_flipConfig
#print axioms YMCentre.Twist.ElectricRP.rtr_plaq_flip
#print axioms YMCentre.Twist.ElectricRP.measurePreserving_flipConfig
#print axioms YMCentre.Twist.ElectricRP.integral_flipConfig
#print axioms YMCentre.Twist.ElectricRP.continuous_rtr_plaq
#print axioms YMCentre.Twist.ElectricRP.wsum
#print axioms YMCentre.Twist.ElectricRP.corr
#print axioms YMCentre.Twist.ElectricRP.sgnAction
#print axioms YMCentre.Twist.ElectricRP.sign_term
#print axioms YMCentre.Twist.ElectricRP.sgnAction_eq
#print axioms YMCentre.Twist.ElectricRP.wilsonAction_two_eq
#print axioms YMCentre.Twist.ElectricRP.corr_congr
#print axioms YMCentre.Twist.ElectricRP.continuous_corr
#print axioms YMCentre.Twist.ElectricRP.twBit
#print axioms YMCentre.Twist.ElectricRP.twistedAction
#print axioms YMCentre.Twist.ElectricRP.twistedZ
#print axioms YMCentre.Twist.ElectricRP.sp
#print axioms YMCentre.Twist.ElectricRP.tBit
#print axioms YMCentre.Twist.ElectricRP.tw_zero_plane
#print axioms YMCentre.Twist.ElectricRP.twBit_tw_zero
#print axioms YMCentre.Twist.ElectricRP.tBit_add
#print axioms YMCentre.Twist.ElectricRP.sp_add
#print axioms YMCentre.Twist.ElectricRP.sp_zero_apply
#print axioms YMCentre.Twist.ElectricRP.twistedAction_tw_zero
#print axioms YMCentre.Twist.ElectricRP.sheetObs
#print axioms YMCentre.Twist.ElectricRP.continuous_sheetObs
#print axioms YMCentre.Twist.ElectricRP.twistedZ_tw_zero
#print axioms YMCentre.Twist.ElectricRP.corr_tBit
#print axioms YMCentre.Twist.ElectricRP.corr_tBit_zero_congr
#print axioms YMCentre.Twist.ElectricRP.sheetObs_supported
#print axioms YMCentre.Twist.ElectricRP.rtr_plaq_reflect_zero
#print axioms YMCentre.Twist.ElectricRP.corr_tBit_reflect
#print axioms YMCentre.Twist.plane_ends
#print axioms YMCentre.Twist.ends_ne
#print axioms YMCentre.Twist.plane_comm
#print axioms YMCentre.Twist.ends_plane
#print axioms YMCentre.Twist.act_one
#print axioms YMCentre.Twist.act_mul
#print axioms YMCentre.Twist.q_act_swap_aux
#print axioms YMCentre.Twist.q_act_swap
#print axioms YMCentre.Twist.q_act
#print axioms YMCentre.Twist.act_swap_self
#print axioms YMCentre.Twist.duality_of_all
#print axioms YMCentre.Twist.dualityAll_of_symm
#print axioms YMCentre.Twist.ElectricRP.axisSite
#print axioms YMCentre.Twist.ElectricRP.axisSite_apply
#print axioms YMCentre.Twist.ElectricRP.axisSite_apply_perm
#print axioms YMCentre.Twist.ElectricRP.axisSite_shift
#print axioms YMCentre.Twist.ElectricRP.axisLink
#print axioms YMCentre.Twist.ElectricRP.axisConfig
#print axioms YMCentre.Twist.ElectricRP.plaquetteHolonomy_axisConfig
#print axioms YMCentre.Twist.ElectricRP.measurePreserving_flatRelabel
#print axioms YMCentre.Twist.ElectricRP.axisConfig_eq_uncurry
#print axioms YMCentre.Twist.ElectricRP.measurePreserving_axisConfig
#print axioms YMCentre.Twist.ElectricRP.integral_axisConfig
#print axioms YMCentre.Twist.ElectricRP.act_plane
#print axioms YMCentre.Twist.ElectricRP.twBit_act
#print axioms YMCentre.Twist.ElectricRP.twBit_comm
#print axioms YMCentre.Twist.ElectricRP.plaquetteHolonomy_swap
#print axioms YMCentre.Twist.ElectricRP.rtr_plaq_comm
#print axioms YMCentre.Twist.ElectricRP.sum_lt_two_mul
#print axioms YMCentre.Twist.ElectricRP.sum_lt_perm
#print axioms YMCentre.Twist.ElectricRP.twPlaq
#print axioms YMCentre.Twist.ElectricRP.twPlaq_comm
#print axioms YMCentre.Twist.ElectricRP.twPlaq_axis
#print axioms YMCentre.Twist.ElectricRP.twistedAction_eq_sum
#print axioms YMCentre.Twist.ElectricRP.twistedAction_axisConfig
#print axioms YMCentre.Twist.ElectricRP.continuous_twistedAction

-- New public declarations, constructor and fields
#print axioms R35.Spokes.FaceId
#print axioms R35.Spokes.faces
#print axioms R35.Spokes.hol
#print axioms R35.Spokes.spoke
#print axioms R35.Spokes.refill
#print axioms R35.Spokes.refill_pos
#print axioms R35.Spokes.refill_neg
#print axioms R35.Spokes.refill_out
#print axioms R35.Spokes.refill_time
#print axioms R35.Spokes.spoke_refill
#print axioms R35.Spokes.refill_refill
#print axioms R35.Spokes.continuous_refill
#print axioms R35.Cross.Patch.coshErrorSharp
#print axioms R35.Cross.Patch.cosh_error_sharp
#print axioms R35.Cross.Patch.coshError
#print axioms R35.Cross.Patch.cosh_error
#print axioms R35.Spokes.squareReadings
#print axioms R35.Spokes.square_orientations
#print axioms R35.Cross.Patch.crossingFiber
#print axioms R35.Cross.Patch.crossing_fiber
#print axioms R35.Spokes.evenResponse
#print axioms R35.Spokes.even_response
#print axioms R35.Cross.Patch
#print axioms R35.Cross.Patch.mk
#print axioms R35.Cross.Patch.edges
#print axioms R35.Cross.Patch.crossings
#print axioms R35.Cross.Patch.coeff
#print axioms R35.Cross.Patch.valid
#print axioms R35.Cross.Patch.sub
#print axioms R35.Cross.Patch.bound
#print axioms R35.Cross.Patch.full
#print axioms R35.Cross.Patch.ofPattern
#print axioms R35.Cross.Patch.ordinary
#print axioms R35.Cross.Patch.masks
#print axioms R35.Cross.Patch.edge
#print axioms R35.Cross.Patch.product
#print axioms R35.Cross.Patch.kernel
#print axioms R35.Cross.Patch.ofPattern_kernel
#print axioms R35.Cross.Patch.full_product
#print axioms R35.Cross.Patch.continuous_edge
#print axioms R35.Cross.Patch.continuous_product
#print axioms R35.Cross.Patch.continuous_kernel
#print axioms R35.Cross.Patch.continuous_term
#print axioms R35.Spokes.continuous_spoke
#print axioms R35.Spokes.integral_refill
#print axioms R35.Spokes.base
#print axioms R35.Spokes.back_coord_ne
#print axioms R35.Spokes.base_inj
#print axioms R35.Spokes.incident
#print axioms R35.Spokes.incident_mem
#print axioms R35.Spokes.incident_inj
#print axioms R35.Spokes.incident_card
#print axioms R35.Spokes.contribution
#print axioms R35.Spokes.weight
#print axioms R35.Spokes.prefactor
#print axioms R35.Spokes.prefactor_pos
#print axioms R35.Spokes.weight_pos
#print axioms R35.Spokes.continuous_contribution
#print axioms R35.Spokes.continuous_weight
#print axioms R35.Spokes.split_weight
#print axioms R35.Spokes.weight_product
#print axioms R35.Spokes.faces_mem
#print axioms R35.Spokes.action_faces
#print axioms R35.Spokes.boltzmann_faces
#print axioms R35.Cross.Patch.fiber
#print axioms R35.Cross.Patch.partition
#print axioms R35.Cross.Patch.expand
#print axioms R35.Cross.Patch.kernel_expansion
#print axioms R35.Cross.Patch.leaf
#print axioms R35.Cross.Patch.recover
#print axioms R35.Cross.Patch.trace_sq
#print axioms R35.Cross.Patch.centered_sq
#print axioms R35.Cross.Patch.edge_bound
#print axioms R35.Cross.Patch.edge_sq
#print axioms R35.Spokes.tip
#print axioms R35.Spokes.walk
#print axioms R35.Spokes.opposite
#print axioms R35.Spokes.walk_trace
#print axioms R35.Spokes.walk_across
#print axioms R35.Spokes.opposite_refill
#print axioms R35.Spokes.walk_spoke
#print axioms R35.Spokes.hol_off
#print axioms R35.Spokes.weight_bounds
#print axioms R35.Cross.Patch.pair_bound
#print axioms R35.Cross.Patch.price
#print axioms R35.Cross.Patch.cost
#print axioms R35.Cross.Patch.kernel_le
#print axioms R35.Cross.Patch.total_cost
#print axioms R35.Cross.Patch.joint_kernel
#print axioms R35.Cross.Patch.full_kernel
#print axioms R35.Spokes.z
#print axioms R35.Spokes.continuous_walk
#print axioms R35.Spokes.continuous_z
#print axioms R35.Spokes.z_refill
#print axioms R35.Spokes.z_refill_eq
#print axioms R35.Spokes.incident_trace
#print axioms R35.Spokes.incident_D
#print axioms R35.Spokes.mixedId
#print axioms R35.Spokes.mixed
#print axioms R35.Spokes.mixed_injective
#print axioms R35.Spokes.mixed_card
#print axioms R35.Spokes.mixed_bounds
#print axioms R35.Spokes.bulk
#print axioms R35.Spokes.outside
#print axioms R35.Spokes.spatial_subset
#print axioms R35.Spokes.mixed_subset
#print axioms R35.Spokes.outside_base
#print axioms R35.Spokes.outside_hol
#print axioms R35.Spokes.outside_weight
#print axioms R35.Cross.Patch.full_pos
#print axioms R35.Cross.Patch.full_delta
#print axioms R35.Cross.Patch.anchor_eq
#print axioms R35.Cross.Patch.anchor_le
#print axioms R35.Cross.Patch.osc
#print axioms R35.Cross.Patch.variation
#print axioms R35.Cross.Patch.osc_nonneg
#print axioms R35.Cross.Patch.osc_total
#print axioms R35.Cross.Patch.product_le
#print axioms R35.Cross.Patch.pointwise
#print axioms R35.Cross.Patch.signed_pointwise
#print axioms R35.Cross.Patch.variation_mono
#print axioms R35.Cross.Patch.variation_le
#print axioms R35.Cross.Patch.pointwise_le
#print axioms R35.Spokes.mixedTrace
#print axioms R35.Spokes.continuous_mixedTrace
#print axioms R35.Spokes.mixedTrace_le
#print axioms R35.Spokes.mixed_exp
#print axioms R35.Spokes.chi_zero
#print axioms R35.Spokes.chi_sq
#print axioms R35.Spokes.chi_pair
#print axioms R35.Spokes.source
#print axioms R35.Spokes.continuous_source
#print axioms R35.Spokes.source_continuous
#print axioms R35.Spokes.source_one_bounds
#print axioms R35.Spokes.three_weights
#print axioms R35.Spokes.continuous_average
#print axioms R35.Cross.Patch.On
#print axioms R35.Cross.Patch.three_edges
#print axioms R35.Cross.Patch.missing_vertex
#print axioms R35.Cross.Patch.dst_three
#print axioms R35.Cross.Patch.dst_four
#print axioms R35.Cross.Patch.mixedCost
#print axioms R35.Cross.Patch.mixed_total
#print axioms R35.Cross.Patch.mixed_total_le
#print axioms R35.Cross.Patch.mixed_threshold
#print axioms R35.Spokes.mixedTail
#print axioms R35.Spokes.mixed_face
#print axioms R35.Spokes.mixedTrace_sum
#print axioms R35.Spokes.mixedTrace_neg
#print axioms R35.Spokes.inner
#print axioms R35.Spokes.spatial_weight
#print axioms R35.Spokes.weight_refill
#print axioms R35.Spokes.reduced
#print axioms R35.Spokes.average_refill
#print axioms R35.Spokes.continuous_reduced
#print axioms R35.Spokes.integrable_reduced
#print axioms R35.Spokes.numerator
#print axioms R35.Spokes.partition
#print axioms R35.Spokes.reduced_pos
#print axioms R35.Spokes.expectation
#print axioms R35.Cross.Placement
#print axioms R35.Cross.Placement.mk
#print axioms R35.Cross.Placement.A
#print axioms R35.Cross.Placement.A2
#print axioms R35.Cross.Placement.k4
#print axioms R35.Cross.Placement.sub
#print axioms R35.Cross.Placement.live
#print axioms R35.Cross.Placement.size
#print axioms R35.Cross.Placement.A34
#print axioms R35.Cross.Placement.k1
#print axioms R35.Cross.Placement.k2
#print axioms R35.Cross.Placement.k3
#print axioms R35.Cross.Placement.d
#print axioms R35.Cross.Placement.counts
#print axioms R35.Cross.Placement.Code
#print axioms R35.Cross.Placement.codes
#print axioms R35.Cross.Placement.count_codes
#print axioms R35.Cross.Placement.mem_codes
#print axioms R35.Cross.Placement.realizable
#print axioms R35.Cross.Placement.edges
#print axioms R35.Cross.Placement.Times
#print axioms R35.Cross.Placement.wt
#print axioms R35.Cross.Placement.incoming
#print axioms R35.Cross.Placement.io
#print axioms R35.Cross.Placement.tilted
#print axioms R35.Cross.Placement.instDecidableTilted
#print axioms R35.Cross.Placement.sign
#print axioms R35.Cross.Placement.label
#print axioms R35.Cross.Placement.label_range
#print axioms R35.Cross.Placement.patch
#print axioms R35.Cross.Placement.supported
#print axioms R35.Cross.Placement.pathCore
#print axioms R35.Cross.Placement.pathCore_data
#print axioms R35.Cross.Patch.dst_four_margin
#print axioms R35.Cross.Patch.mixed_margin
#print axioms R35.Spokes.temporalCharacter
#print axioms R35.Spokes.temporal_sq
#print axioms R35.Spokes.timeField
#print axioms R35.Spokes.temporal_sum
#print axioms R35.Spokes.mixedTrace_sq
#print axioms R35.Spokes.Space
#print axioms R35.Spokes.amplitude
#print axioms R35.Spokes.state
#print axioms R35.Spokes.state_ae
#print axioms R35.Spokes.state_inner
#print axioms R35.Spokes.state_norm
#print axioms R35.Spokes.multiplier
#print axioms R35.Spokes.multiplier_le
#print axioms R35.Spokes.multiplier_ae
#print axioms R35.Spokes.multiplier_entry
#print axioms R35.Spokes.D_shift
#print axioms R35.Spokes.temporal
#print axioms R35.Spokes.tilted
#print axioms R35.Spokes.evenTilt
#print axioms R35.Spokes.continuous_evenTilt
#print axioms R35.Spokes.continuous_mixed_weight
#print axioms R35.Spokes.continuous_temporal
#print axioms R35.Spokes.temporal_pos
#print axioms R35.Spokes.evenTilt_lower
#print axioms R35.Spokes.even_integral
#print axioms R35.Spokes.temporal_even
#print axioms R35.Spokes.tilted_even
#print axioms R35.Spokes.tilted_le
#print axioms R35.Spokes.Exterior
#print axioms R35.Spokes.Exterior.mul
#print axioms R35.Spokes.central
#print axioms R35.Spokes.central_ext
#print axioms R35.Spokes.temporal_ext
#print axioms R35.Spokes.inner_pull
#print axioms R35.Spokes.continuous_central
#print axioms R35.Spokes.numerator_ext
#print axioms R35.Spokes.reference
#print axioms R35.Spokes.reference_ext
#print axioms R35.Cross.Patch.centered
#print axioms R35.Cross.Patch.correction
#print axioms R35.Cross.Patch.continuous_centered
#print axioms R35.Cross.Patch.centered_shift
#print axioms R35.Cross.Patch.centered_integral
#print axioms R35.Cross.Patch.correction_le
#print axioms R35.Cross.Patch.continuous_correction
#print axioms R35.Cross.Patch.incident_product
#print axioms R35.Spokes.full_invariant
#print axioms R35.Spokes.full_continuous
#print axioms R35.Spokes.centered_identity
#print axioms R35.Spokes.ratio
#print axioms R35.Spokes.relative
#print axioms R35.Spokes.ratio_contraction
#print axioms R35.Cross.Patch.slice
#print axioms R35.Cross.Patch.T
#print axioms R35.Cross.Patch.T_ae
#print axioms R35.Cross.Patch.T_continuous
#print axioms R35.Cross.Patch.mass
#print axioms R35.Cross.Patch.joint_norm
#print axioms R35.Cross.Patch.normalized_sum
#print axioms R35.Cross.Patch.signed_norm
#print axioms R35.Cross.Patch.wilson_moment
#print axioms R35.Spokes.response
#print axioms R35.Spokes.response_ext
#print axioms R35.Spokes.central_lower
#print axioms R35.Spokes.central_pos
#print axioms R35.Spokes.adjusted
#print axioms R35.Spokes.adjusted_ext
#print axioms R35.Spokes.adjusted_le
#print axioms R35.Spokes.adjusted_small
#print axioms R35.Spokes.siteOp
#print axioms R35.Spokes.siteOp_norm
#print axioms R35.Spokes.adjusted_entry
#print axioms R35.Spokes.residual
#print axioms R35.Spokes.anchored
#print axioms R35.Spokes.anchor
#print axioms R35.Spokes.anchor_bound
#print axioms R35.Spokes.anchored_integral
#print axioms R35.Spokes.expectation_anchor
#print axioms R35.Cross.Patch.every
#print axioms R35.Cross.Patch.every_term
#print axioms R35.Cross.Patch.every_empty
#print axioms R35.Cross.Patch.centered_sum
#print axioms R35.Cross.Patch.recover_full
#print axioms R35.Cross.Patch.recover_every
#print axioms R35.Cross.Patch.recover_ratio
#print axioms R35.Cross.Patch.correction_abs
#print axioms R35.Cross.Patch.correction_signed
#print axioms R35.Cross.Patch.signed
#print axioms R35.Cross.Placement.value
#print axioms R35.Cross.Placement.value_le
#print axioms R35.Cross.Placement.contraction
#print axioms R35.Cross.Placement.pathCore_signed
#print axioms R35.Spokes.response_sub
#print axioms R35.Spokes.entry_bound
#print axioms R35.Spokes.site_entry
#print axioms R35.Spokes.site_bound
#print axioms R35.Spokes.site_ratio
#print axioms R35.Spokes.continuous_axis
#print axioms R35.Spokes.density_axis
#print axioms R35.Spokes.swapTime
#print axioms R35.Spokes.time_site
#print axioms R35.Spokes.twice
#print axioms R35.Spokes.orient
#print axioms R35.Spokes.action_axis
#print axioms R35.Spokes.expectation_axis
#print axioms R35.Spokes.physical
#print axioms R35.Spokes.physical_entry
#print axioms R35.Spokes.physical_norm
#print axioms R35.Spokes.referenceAt
#print axioms R35.Spokes.reference_axis
#print axioms R35.Spokes.channel
#print axioms R35.Spokes.channel_ext
#print axioms R35.Spokes.liftOp
#print axioms R35.Spokes.maskOp
#print axioms R35.Spokes.signedOp
#print axioms R35.Spokes.signed_bound
#print axioms R35.Spokes.signed_entry
#print axioms R35.Spokes.norm_total
#print axioms R35.Spokes.mask_total
#print axioms R35.Spokes.mask_threshold
#print axioms R35.Spokes.site_sum
#print axioms R35.Spokes.Slice
#print axioms R35.Spokes.restrictTime
#print axioms R35.Spokes.continuous_restrict
#print axioms R35.Spokes.probe
#print axioms R35.Spokes.probe_ext
#print axioms R35.Spokes.physical_bound
#print axioms R35.Spokes.slice_entry
#print axioms R35.Spokes.slice_bound
#print axioms R35.Spokes.mask_sharp
#print axioms R35.Spokes.signed_sharp
#print axioms R35.Spokes.placement_sharp
#print axioms R35.Spokes.placement_signed
#print axioms R35.Spokes.all_supports
#print axioms R35.Spokes.site_sharp
#print axioms R35.Spokes.boundary
#print axioms R35.Spokes.boundary_complete
#print axioms R35.Spokes.vector
#print axioms R35.Spokes.vector_norm
#print axioms R35.Spokes.compress
#print axioms R35.Spokes.compress_le
#print axioms R35.Spokes.compress_entry
#print axioms R35.Spokes.transfer
#print axioms R35.Spokes.transfer_entry
#print axioms R35.Spokes.comparison
#print axioms R35.Spokes.transfer_difference
#print axioms R35.Spokes.comparison_entry
#print axioms R35.Spokes.difference_le
#print axioms R35.Spokes.transfer_norm
#print axioms R35.Spokes.boundaryMask
#print axioms R35.Spokes.boundary_sum
#print axioms R35.Spokes.boundary_total
#print axioms R35.Spokes.boundary_placement
#print axioms R35.Spokes.boundary_signed
#print axioms R35.Spokes.difference_ratio
#print axioms R35.Spokes.past_future
