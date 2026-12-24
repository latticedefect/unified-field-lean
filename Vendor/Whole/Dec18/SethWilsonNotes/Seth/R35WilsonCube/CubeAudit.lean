import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonCube.CubeAlgebra
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonCube.CubeCharacter
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonCube.CubeOrbit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonCube.CubeSweep
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonCube.CubeTest

set_option autoImplicit false
open StatementsV3 R35.Ward R35.Spokes
noncomputable section
namespace R35.Cube.Audit

example {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x y z : ℝ) :
    step a b c (trial a b c x y z) (trial b c a y z x) (trial c a b z x y) =
      x - (a*x + b*y + c*z) / (a+b+c) :=
  recover ha hb hc x y z

section
variable {L n : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L β

example (U : Ω) : 0 < Real.exp (-wilsonAction 2 L β U) := weight_pos β U
example (g U : Ω) : 0 < D (weight β U) (weight β (g * U)) (weight β (g⁻¹ * U)) :=
  denom_pos β g U

example (g : Ω) (F : Ω → ℝ) (hg : g ^ 3 = 1) (U : Ω) :
    K β g (fun V => (3 * F V - K β g F V) / denom β g V) U =
      F U - R35.Cube.mean (weight β U) (weight β (g * U)) (weight β (g⁻¹ * U))
        (F U) (F (g * U)) (F (g⁻¹ * U)) :=
  orbit_K β g F hg U

example (F : Ω → ℝ) (U : Ω) :
    K β 1 (phi β 1 F) U = F U - P β 1 F U :=
  orbit_K β 1 F (one_pow 3) U

example (g : Ω) (F : C(Ω, ℝ)) (hg : g ^ 3 = 1) :
    E (fun U => P β g F U * K β g (phi β g F) U) = 0 :=
  ward_zero β g (P_cont β g F.continuous) (phi_cont β g F.continuous)
    (P_invariant β g F hg)

example (g : Ω) (F : C(Ω, ℝ)) (hg : g ^ 3 = 1) :
    E (fun U => F U ^ 2) =
    E (fun U => K β g (phi β g F) U ^ 2) + E (fun U => P β g F U ^ 2) :=
  R35.Cube.split β g F hg

example (g : Fin n → Ω) (F : C(Ω, ℝ)) (hg : ∀ i, g i ^ 3 = 1) (U : Ω) :
    F U - current β g (trials β g F) U = residual β g F U :=
  current_residual β g F hg U

example (g : Fin n → Ω) (F : C(Ω, ℝ)) (hg : ∀ i, g i ^ 3 = 1) :
    E (fun U => F U ^ 2) = (∑ i, E (fun U => K β (g i) (trials β g F i) U ^ 2)) +
      E (fun U => residual β g F U ^ 2) :=
  telescope β g F hg

example (g : Fin n → Ω) (F : C(Ω, ℝ)) (hg : ∀ i, g i ^ 3 = 1) :
    2 * response β g (trials β g F) F - gram β g (trials β g F) =
    ∑ i, E (fun U => K β (g i) (trials β g F i) U ^ 2) :=
  gain_paid β g F hg

example (s t : ZMod L) (c : ℝ) :
    SweepTest β s t c ↔
    ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
      ∃ (m : ℕ) (g : Fin m → Ω), (∀ i, g i ^ 3 = 1) ∧ (∀ i, Silent t (g i)) ∧
        E (fun U => residual β g (probe F) U ^ 2) ≤ c ^ 2 * E (fun U => probe F U ^ 2) :=
  sweep_iff_residual β s t c

example (s t : ZMod L) {c : ℝ} (hc : 0 ≤ c) (h : SweepTest β s t c) :
    ‖rowTransfer 0 β s t‖ ≤ c :=
  current_row β s t hc (sweep_current β s t c h)

end
end R35.Cube.Audit

namespace R35.Cube.Audit
open YMCentre.Toy2D
open YMCentre.Compactified (halfReTr cartan)

example (g : SUN 2) (h : halfReTr g = -1 / 2) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (1 + 2 * chiK k g / ((k : ℝ) + 1)) / 3 ∧
    (1 + 2 * chiK k g / ((k : ℝ) + 1)) / 3 ≤ 1 / 2 :=
  (character_three g h).2.1 k hk

example (j : ℕ) (hj : 1 ≤ j) :
    traceFactor (fun k => chiK k (cartan (2 * Real.pi / 3))) (2 * j) ≤ 3 / 7 :=
  character_cartan_three.2.2.1 j hj

example :
    traceFactor (fun k => chiK k (cartan (2 * Real.pi / 3))) 3 = 1 / 2 ∧
    traceFactor (fun k => chiK k (cartan (2 * Real.pi / 3))) 6 = 3 / 7 :=
  character_cartan_three.2.2.2

example (n : ℕ) :
    chiK (2 * n) (cartan (Real.pi / 2)) = (-1) ^ n ∧
    chiK (2 * n + 1) (cartan (Real.pi / 2)) = 0 :=
  character_quarter_turn n

example (g U : SUN 2) (c : ℝ) :
    ((halfReTr U - c) + (halfReTr (g * U * g⁻¹) - c) +
       (halfReTr (g⁻¹ * U * g) - c)) / 3 = halfReTr U - c :=
  radial_fixed (fun x => x - c) g U

example (c : ℝ) :
    chiK 2 (cartan 0) - c ≠ chiK 2 (cartan (Real.pi / 2)) - c :=
  radial_nonconstant c

end R35.Cube.Audit

-- Public declarations
#print axioms R35.Cube.D
#print axioms R35.Cube.step
#print axioms R35.Cube.trial
#print axioms R35.Cube.mean
#print axioms R35.Cube.D_pos
#print axioms R35.Cube.mean_cycle
#print axioms R35.Cube.recover
#print axioms R35.Cube.traceFactor
#print axioms R35.Cube.OrderThreeBounds
#print axioms R35.Cube.OrderThreeLaw
#print axioms R35.Cube.order_three_multiplier
#print axioms R35.Cube.character_three
#print axioms R35.Cube.character_cartan_three
#print axioms R35.Cube.character_quarter_turn
#print axioms R35.Cube.radial_fixed
#print axioms R35.Cube.radial_nonconstant
#print axioms R35.Cube.weight
#print axioms R35.Cube.weight_pos
#print axioms R35.Cube.weight_cont
#print axioms R35.Cube.P
#print axioms R35.Cube.denom
#print axioms R35.Cube.phi
#print axioms R35.Cube.denom_pos
#print axioms R35.Cube.denom_cont
#print axioms R35.Cube.phi_cont
#print axioms R35.Cube.P_cont
#print axioms R35.Cube.P_invariant
#print axioms R35.Cube.orbit_K
#print axioms R35.Cube.project
#print axioms R35.Cube.solve
#print axioms R35.Cube.split
#print axioms R35.Cube.residual
#print axioms R35.Cube.trials
#print axioms R35.Cube.current_residual
#print axioms R35.Cube.paid
#print axioms R35.Cube.telescope
#print axioms R35.Cube.gain_paid
#print axioms R35.Cube.SweepTest
#print axioms R35.Cube.sweep_current
#print axioms R35.Cube.sweep_iff_residual
