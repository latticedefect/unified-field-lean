import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSupport
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastDeficit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastKernel
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastBalance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastSite
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastFresh
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastHarmonic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastBridge
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastPaid
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastWitness

set_option autoImplicit false

open StatementsV3 R35.Cut YMIRBasin.ConcreteLink MeasureTheory

noncomputable section
namespace R35.ContrastAudit

-- No sign restriction on the test mark or the two log densities.
example {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a b d : X → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) :
    0 ≤ ∫ x, ∫ y, (2 * a x * a y / (a x / b x + a y / b y)) * (d x * d y) ∂μ ∂μ :=
  harmonic_cross μ a b d ha hb hd pa pb

example (x y : ℝ) :
    Real.exp x * (1 - Real.tanh ((x-y)/2)) =
      2 * Real.exp x * Real.exp y / (Real.exp x + Real.exp y) :=
  exp_tanh_balance x y

section
variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))
local notation "Ω" => LatticeConfig 2 L

example {F : Ω → ℝ} (hf : Continuous F) :
    Cut.average β (fun p => (1 - contrast β A p ^ 2) * (jump A F p * returnJump A F p)) =
      Cut.average β (fun p => (1 - contrast β A p) * (jump A F p * returnJump A F p)) :=
  jumpCross_symm β A hf

example {F : Ω → ℝ} (hf : Continuous F) :
    patchLoss β A (diff F) =
      (Cut.average β (fun p => (1 - contrast β A p ^ 2) *
        (F p.1 - F (exchange A p).1) ^ 2) +
       Cut.average β (fun p => (1 - contrast β A p) *
        ((F p.1 - F (exchange A p).1) * (F (exchange A p).2 - F p.2)))) / 2 :=
  patchLoss_split β A hf
end

end R35.ContrastAudit

namespace R35.ContrastAudit
section
variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

-- The stronger kernel bound specializes to the actual configuration Haar space.
example (a b d : Ω → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) :
    (∫ x, 2 * a x / (a x / b x + 1) * d x ∂H) ^ 2 ≤
      ∫ x, ∫ y, (2 * a x * a y / (a x / b x + a y / b y)) * (d x * d y) ∂H ∂H :=
  harmonic_floor H a b d ha hb hd pa pb

example {g : Ω → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂H) = ∫ u, ∫ x, g (splice A x u) ∂H ∂H :=
  integral_splice A hg

example {f : Pair L → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂pairHaar L) =
      ∫ u, ∫ v, ∫ x, ∫ y, f (splice A x u, splice A y v) ∂H ∂H ∂H ∂H :=
  integral_fresh A hf

example {F : Ω → ℝ} (hf : Continuous F) :
    Integrable (fun p => Real.exp (exponent β p) * jumpCross β A F p) (pairHaar L) :=
  average_integrable β (jumpCross_cont β A hf)

example {F : Ω → ℝ} (hf : Continuous F) :
    Integrable (fun p => Real.exp (exponent β p) * jumpDiag β A F p) (pairHaar L) :=
  average_integrable β (jumpDiag_cont β A hf)

example (x : LatticeSite L) (i : Fin 4) {F : Ω → ℝ} (hf : Continuous F) :
    patchLoss β {(x,i)} (diff F) =
      (Cut.average β (jumpDiag β {(x,i)} F) + Cut.average β (jumpCross β {(x,i)} F)) / 2 :=
  patchLoss_split β {(x,i)} hf

end
end R35.ContrastAudit

namespace R35.ContrastAudit
section
variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

example (x y u v : Ω) :
    exchange A (splice A x u, splice A y v) = (splice A x v, splice A y u) :=
  exchange_splice A x y u v

example (u x : Ω) : 0 < Real.exp (-wilsonAction 2 L β (splice A x u)) :=
  fiberWeight_pos β A u x

example (F : Ω → ℝ) (x y u v : Ω) :
    mixedDensity β A F (splice A x u, splice A y v) =
      harmonic (fiberWeight β A u x) (fiberWeight β A v x)
        (fiberWeight β A u y) (fiberWeight β A v y) *
        ((F (splice A x u) - F (splice A x v)) * (F (splice A y u) - F (splice A y v))) :=
  mixedDensity_eq β A F x y u v

-- Quantitative square with arbitrary signs at the exterior integration stage.
example {F : Ω → ℝ} (hf : Continuous F) (u v : Ω) :
    (∫ x, 2 * fiberWeight β A u x / (fiberWeight β A u x / fiberWeight β A v x + 1) *
      (F (splice A x u) - F (splice A x v)) ∂H) ^ 2 ≤
      ∫ x, ∫ y, mixedDensity β A F (splice A x u, splice A y v) ∂H ∂H :=
  signedFiber_sq β A hf u v

example {F : Ω → ℝ} (hf : Continuous F) :
    Cut.average β (jumpCross β A F) =
      (∫ u, ∫ v, ∫ x, ∫ y, mixedDensity β A F (splice A x u, splice A y v) ∂H ∂H ∂H ∂H) /
        (2 * wilsonPartitionFunction 2 L β ^ 2) :=
  jumpCross_fresh β A hf

example {F : Ω → ℝ} (hf : Continuous F) :
    0 ≤ Cut.average β (fun p => (1 - contrast β A p) *
      ((F p.1 - F (exchange A p).1) * (F (exchange A p).2 - F p.2))) :=
  jumpCross_nonneg β A hf

example (x : LatticeSite 2) {F : LatticeConfig 2 2 → ℝ} (hf : Continuous F) :
    0 ≤ Cut.average (-1) (jumpCross (-1) {(x,0)} F) :=
  jumpCross_nonneg (-1) {(x,0)} hf

example {F : Ω → ℝ} (hf : Continuous F) :
    0 ≤ Cut.average β (jumpCross β ∅ F) :=
  jumpCross_nonneg β ∅ hf
end
end R35.ContrastAudit

namespace R35.ContrastAudit
section
variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L β

-- The bound includes probes of zero variance, with no division by that variance.
example (l : List (Finset (Link L))) {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : ∀ B ∈ l, Supports Bᶜ J) (hzF : E F = 0) (hzJ : E J = 0) :
    E (fun U => F U * J U) ^ 2 + paid β l (diff F) * E (fun U => J U ^ 2) ≤
      E (fun U => F U ^ 2) * E (fun U => J U ^ 2) :=
  paid_witness β l hf hj hJ hzF hzJ

end
end R35.ContrastAudit

namespace R35.ContrastAudit
section
variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L β

-- One unrestricted continuous observable. Neither support nor centering is needed.
example {F : Ω → ℝ} (hf : Continuous F) :
    Cut.average β (fun p => (1 - contrast β A p ^ 2) *
      (F p.1 - F (exchange A p).1) ^ 2) / 2 ≤ patchLoss β A (diff F) :=
  patchLoss_diag β A hf

example {F : Ω → ℝ} (hf : Continuous F) {M : ℕ} (hm : (Cut.boundary A).card ≤ M) :
    (1 - Real.tanh (2 * |β| * (M : ℝ)) ^ 2) *
      Cut.average β (fun p => jump A F p ^ 2) ≤ Cut.average β (jumpDiag β A F) :=
  jumpDiag_cap β A hf hm

example {F : Ω → ℝ} (hf : Continuous F) {M : ℕ} (hm : (Cut.boundary A).card ≤ M) :
    (1 - Real.tanh (2 * |β| * (M : ℝ)) ^ 2) / 2 *
      Cut.average β (fun p => jump A F p ^ 2) ≤ patchLoss β A (diff F) :=
  patchLoss_jump β A hf hm

example (x : LatticeSite L) (i : Fin 4) {F : Ω → ℝ} (hf : Continuous F) :
    (1 - Real.tanh (2 * |β| * ((6 * ({(x,i)} : Finset (Link L)).card : ℕ) : ℝ)) ^ 2) / 2 *
      Cut.average β (fun p => jump {(x,i)} F p ^ 2) ≤ patchLoss β {(x,i)} (diff F) :=
  patchLoss_jump β {(x,i)} hf (boundary_card _)

example {F : Ω → ℝ} (hf : Continuous F) (hF : Supports A F) :
    patchLoss β A (diff F) = Cut.average β (jumpDiag β A F) :=
  patchLoss_supported β A hf hF

-- One opposite observable fixed outside the patch. No division by its energy.
example {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : Supports Aᶜ J) (hzF : E F = 0) (hzJ : E J = 0) :
    E (fun U => F U * J U) ^ 2 + Cut.average β (jumpDiag β A F) / 2 * E (fun U => J U ^ 2) ≤
      E (fun U => F U ^ 2) * E (fun U => J U ^ 2) :=
  patch_witness β A hf hj hJ hzF hzJ

example {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : Supports Aᶜ J) (hzF : E F = 0) (hzJ : E J = 0)
    {M : ℕ} (hm : (Cut.boundary A).card ≤ M) :
    E (fun U => F U * J U) ^ 2 +
      (1 - Real.tanh (2 * |β| * (M : ℝ)) ^ 2) / 2 *
        Cut.average β (fun p => jump A F p ^ 2) * E (fun U => J U ^ 2) ≤
      E (fun U => F U ^ 2) * E (fun U => J U ^ 2) :=
  patch_witness_card β A hf hj hJ hzF hzJ hm

open R35.Spokes

-- The patch can depend on F. Its complement must support every target on t.
example (s t : ZMod L) {c : ℝ}
    (h : ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
      ∃ B : Finset (Link L), avoidsRow t [B] ∧
        4 * (1 - c ^ 2) * E (fun U => probe F U ^ 2) ≤
          2 * Cut.average β (jumpDiag β B (probe F))) :
    VisibleTest β s t c :=
  jump_visible β s t h

example (s t : ZMod L) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
      ∃ B : Finset (Link L), avoidsRow t [B] ∧
        4 * (1 - c ^ 2) * E (fun U => probe F U ^ 2) ≤
          2 * Cut.average β (jumpDiag β B (probe F))) :
    ‖rowTransfer 0 β s t‖ ≤ c :=
  visible_row β s t hc (jump_visible β s t h)

end
end R35.ContrastAudit

-- Public declarations
#print axioms R35.Cut.source_square_nonneg
#print axioms R35.Cut.paid_witness
#print axioms R35.Cut.harmonicFloor
#print axioms R35.Cut.harmonic_floor
#print axioms R35.Cut.expTanhBalance
#print axioms R35.Cut.exp_tanh_balance
#print axioms R35.Cut.jump
#print axioms R35.Cut.returnJump
#print axioms R35.Cut.jumpDiag
#print axioms R35.Cut.jumpCross
#print axioms R35.Cut.jump_cont
#print axioms R35.Cut.returnJump_cont
#print axioms R35.Cut.jumpDiag_cont
#print axioms R35.Cut.jumpCross_cont
#print axioms R35.Cut.jumpDiag_swap
#print axioms R35.Cut.jumpCross_symm
#print axioms R35.Cut.patchLoss_split
#print axioms R35.Cut.splice_cont
#print axioms R35.Cut.integral_splice
#print axioms R35.Cut.integral_fresh
#print axioms R35.Cut.harmonic
#print axioms R35.Cut.harmonic_cross
#print axioms R35.Cut.exchange_splice
#print axioms R35.Cut.fiberWeight
#print axioms R35.Cut.splice_diff_cont
#print axioms R35.Cut.fiberWeight_cont
#print axioms R35.Cut.fiberWeight_pos
#print axioms R35.Cut.mixedDensity
#print axioms R35.Cut.mixedDensity_cont
#print axioms R35.Cut.mixedDensity_eq
#print axioms R35.Cut.signedFiber
#print axioms R35.Cut.signedFiber_sq
#print axioms R35.Cut.jumpCross_fresh
#print axioms R35.Cut.jumpCross_nonneg
#print axioms R35.Cut.patchLoss_diag
#print axioms R35.Cut.jumpDiag_cap
#print axioms R35.Cut.patchLoss_jump
#print axioms R35.Cut.patchLoss_supported
#print axioms R35.Cut.patch_witness
#print axioms R35.Cut.patch_witness_card
#print axioms R35.Spokes.jump_visible
