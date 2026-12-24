import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardFit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardBalance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardLocal
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardIdentity
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardCross
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardGram
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardCorrection
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardSeparated
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardWitness
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardResidual
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardRow
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardScale

set_option autoImplicit false

open StatementsV3 R35.Spokes YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Ward.Audit

section
variable {L : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L β

example (g U : Ω) : rate β g U = 1 /
    (1 + Real.exp (wilsonAction 2 L β (g * U) - wilsonAction 2 L β U)) :=
  rate_ratio β g U

-- The inverse term and the shifted density both enter the signed identity.
example (g : Ω) {F u : Ω → ℝ} (hf : Continuous F) (hu : Continuous u) :
    E (fun U => F U * (rate β g U * (u U - u (g * U)) +
      rate β g⁻¹ U * (u U - u (g⁻¹ * U)))) =
    E (fun U => rate β g U * (F U - F (g * U)) * (u U - u (g * U))) :=
  ward β g hf hu

example (g : Ω) {F u : Ω → ℝ} (hf : Continuous F) (hu : Continuous u)
    (hi : ∀ U, F (g * U) = F U) :
    E (fun U => F U * K β g u U) = 0 :=
  ward_zero β g hf hu hi

example (x : LatticeSite 2) (a : SUN 2) {F u : LatticeConfig 2 2 → ℝ}
    (hf : Continuous F) (hu : Continuous u) :
    let g := singleTurn (L := 2) (x,1) a
    wilsonExpectation 2 2 (-1) (fun U => F U * K (-1) g u U) =
      wilsonExpectation 2 2 (-1) (fun U => rate (-1) g U * delta g F U * delta g u U) :=
  ward (-1) (singleTurn (x,1) a) hf hu

example (e : Link L) (a : SUN 2) (hi : e.2 ≠ 0) {t : ZMod L} (ht : e.1 0 ≠ t)
    (J : C(Slice 0 t, ℝ)) (U : Ω) :
    probe J (singleTurn e a * U) = probe J U :=
  probe_invariant (single_on e a) (single_spatial e hi) ht J U

example (e : Link L) (a : SUN 2) (hi : e.2 ≠ 0) {t : ZMod L} (ht : e.1 0 ≠ t)
    (J : C(Slice 0 t, ℝ)) {u : Ω → ℝ} (hu : Continuous u) :
    E (fun U => probe J U * K β (singleTurn e a) u U) = 0 :=
  ward_zero β (singleTurn e a) (probe J).continuous hu
    (probe_invariant (single_on e a) (single_spatial e hi) ht J)

example {g h : LatticeConfig 2 L} {A B : Finset (Link L)}
    (hg : On A g) (hh : On B h) (hd : Separated A B) (U : Ω) :
    wilsonAction 2 L β (g * (h * U)) - wilsonAction 2 L β (h * U) =
    wilsonAction 2 L β (g * U) - wilsonAction 2 L β U :=
  R35.Ward.action_change (g := g) (h := h) β hg hh hd U

example {g h : LatticeConfig 2 L} {A B : Finset (Link L)}
    (hg : On A g) (hh : On B h) (hd : Separated A B) (U : Ω) :
    rate β h⁻¹ (g * U) = rate β h⁻¹ U :=
  rate_invariant β (On.inv hh) hg (Separated.symm hd) U

example {g h : LatticeConfig 2 L} {A B : Finset (Link L)}
    (hg : On A g) (hh : On B h) (hd : Separated A B) (v : Ω → ℝ) :
    delta g (K β h v) = K β h (delta g v) :=
  delta_K β g h v (local_commute hg hh hd)
    (rate_invariant β hh hg (Separated.symm hd)) (rate_invariant β (On.inv hh) hg (Separated.symm hd))

-- Test the cross formula using the actual separated plaquette geometry.
example {g h : LatticeConfig 2 L} {A B : Finset (Link L)}
    (hg : On A g) (hh : On B h) (hd : Separated A B)
    {u v : Ω → ℝ} (hu : Continuous u) (hv : Continuous v) :
    E (fun U => K β g u U * K β h v U) =
    E (fun U => rate β g U * rate β h U * delta h (delta g u) U * delta h (delta g v) U) :=
  separated_cross β hu hv hg hh hd

example (e f : Link L) (a b : SUN 2) (hne : e ≠ f)
    (hoff : ∀ p ∈ faces L, e ∈ plaqLinks p.1 p.2.1 p.2.2 →
      f ∉ plaqLinks p.1 p.2.1 p.2.2) (U : Ω) :
    rate β (singleTurn e a) (singleTurn f b * U) = rate β (singleTurn e a) U :=
  rate_invariant β (single_on e a) (single_on f b) (single_separated e f hne hoff) U
end

end R35.Ward.Audit

open Filter
open scoped Topology
namespace R35.Ward.Audit

section
variable {L n : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L β
variable (g : Fin n → LatticeConfig 2 L) (u : Fin n → C(LatticeConfig 2 L, ℝ))

example {F : Ω → ℝ} (hf : Continuous F) :
    E (fun U => F U * current β g u U) =
      ∑ i, E (fun U => rate β (g i) U * delta (g i) F U * delta (g i) (u i) U) :=
  current_entry β g u hf

example :
    E (fun U => current β g u U * current β g u U) =
      ∑ i, ∑ j, E (fun U => K β (g i) (u i) U * K β (g j) (u j) U) :=
  current_square β g u

example : 0 ≤ gram β g u := gram_nonneg β g u

example (t : ZMod L) (hg : ∀ i, Silent t (g i)) (J : C(Slice 0 t, ℝ)) :
    E (fun U => probe J U * current β g u U) = 0 :=
  current_zero β g u (probe J).continuous (fun i => silent_probe (hg i) J)

-- No centering, disjointness or strictly positive variance in the witness.
example {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : ∀ i U, J (g i * U) = J U) :
    E (fun U => F U * J U) ^ 2 +
      (2 * response β g u F - gram β g u) * E (fun U => J U ^ 2) ≤
      E (fun U => F U ^ 2) * E (fun U => J U ^ 2) :=
  current_witness β g u hf hj hJ

example {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : ∀ i U, J (g i * U) = J U) {c : ℝ} (hc : 0 ≤ c)
    (h : (1 - c ^ 2) * E (fun U => F U ^ 2) ≤ gain β g u F) :
    |E (fun U => F U * J U)| ≤ c * Real.sqrt (E (fun U => F U ^ 2)) *
      Real.sqrt (E (fun U => J U ^ 2)) :=
  current_bound β g u hf hj hJ hc h

example (s t : ZMod L) {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
      ∃ (m : ℕ) (k : Fin m → Ω) (v : Fin m → C(Ω, ℝ)),
        (∀ i, Silent t (k i)) ∧
        (1 - c ^ 2) * E (fun U => probe F U ^ 2) ≤
          2 * response β k v (probe F) - gram β k v) :
    ‖rowTransfer 0 β s t‖ ≤ c :=
  current_row β s t hc ht

end

section
variable {N : ℕ → ℕ → ℕ} [∀ k v, NeZero (N k v)] (b : ℕ → ℝ) (p : ℕ → ℕ)

example {c : ℝ} (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop, rowNorm (N k v) (b k) (p k) ≤ c) :
    limsup (fun k => limsup (fun v => rowNorm (N k v) (b k) (p k)) atTop) atTop ≤ c :=
  volume_of_eventual_norm b p h

example {a : ℕ → ℝ} {τ c : ℝ}
    (hτ : 0 < τ) (ha : Tendsto (fun k => a k * (p k : ℝ)) atTop (𝓝 τ))
    (hn : ∀ k, Tendsto (N k) atTop atTop) (hc : 0 ≤ c) (h₁ : c < 1)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      CurrentTest (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) c) :
    volumeFirst N b p ≤ c ∧ c < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ v in atTop,
        let l := R35.Cut.lag (0 : ZMod (N k v)) (p k : ZMod (N k v))
        0 < l ∧ |a k * (l : ℝ) - τ| < ε ∧ rowNorm (N k v) (b k) (p k) ≤ c :=
  current_stride b p hτ ha hn hc h₁ h
end

end R35.Ward.Audit

namespace R35.Ward.Audit
section
variable {L : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L β

example {g h : Ω} {A B : Finset (Link L)} (hg : On A g) (hh : On B h) (hd : Separated A B)
    {u : Ω → ℝ} (hu : Continuous u) :
    E (fun U => K β g u U * K β h u U) =
    E (fun U => rate β g U * rate β h U * delta h (delta g u) U ^ 2) :=
  separated_sq β hu hg hh hd

example {g h : Ω} {A B : Finset (Link L)} (hg : On A g) (hh : On B h) (hd : Separated A B)
    {u : Ω → ℝ} (hu : Continuous u) :
    0 ≤ E (fun U => K β g u U * K β h u U) :=
  separated_nonneg β hu hg hh hd

example {u v : Ω → ℝ} (hu : Continuous u) (hv : Continuous v)
    (e f : Link L) (a b : SUN 2) (hne : e ≠ f)
    (hoff : ∀ p ∈ faces L, e ∈ plaqLinks p.1 p.2.1 p.2.2 → f ∉ plaqLinks p.1 p.2.1 p.2.2) :
    let g := singleTurn e a
    let h := singleTurn f b
    E (fun U => K β g u U * K β h v U) =
    E (fun U => rate β g U * rate β h U * delta h (delta g u) U * delta h (delta g v) U) :=
  single_cross β hu hv e f a b hne hoff

example (F : Ω → ℝ) (hf : Continuous F) :
    E (fun U => F U * K β 1 F U) = 0 :=
  ward_zero β 1 hf hf (fun U => congrArg F (one_mul U))

end
end R35.Ward.Audit

namespace R35.Ward.Audit
section
variable {L n : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L β

example (g : Fin n → Ω) (u : Fin n → C(Ω, ℝ)) {F : Ω → ℝ} (hf : Continuous F) :
    gain β g u F = E (fun U => F U ^ 2) -
      E (fun U => (F U - current β g u U) ^ 2) :=
  gain_residual β g u hf

example (g h : Ω) {u v : Ω → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hgh : Commute g h) :
    E (fun U => K β g u U * K β h v U) =
      E (fun U =>
        rate β g U * rate β h U * delta h (delta g u) U * delta h (delta g v) U +
        rate β h U * delta h (rate β g) U * delta g u (h * U) * delta h (delta g v) U +
        rate β g U * delta g u U * defect β g h v U) :=
  correction β g h hu hv hgh

end
end R35.Ward.Audit

-- Public declarations
#print axioms R35.Ward.orthogonalFit
#print axioms R35.Ward.orthogonal_witness
#print axioms R35.Ward.wardBalance
#print axioms R35.Ward.ward_balance
#print axioms R35.Ward.delta
#print axioms R35.Ward.delta_cont
#print axioms R35.Ward.rate
#print axioms R35.Ward.K
#print axioms R35.Ward.rate_ratio
#print axioms R35.Ward.rate_cont
#print axioms R35.Ward.K_cont
#print axioms R35.Ward.On
#print axioms R35.Ward.On.inv
#print axioms R35.Ward.Spatial
#print axioms R35.Ward.Silent
#print axioms R35.Ward.On.silent
#print axioms R35.Ward.silent_probe
#print axioms R35.Ward.probe_invariant
#print axioms R35.Ward.singleTurn
#print axioms R35.Ward.single_on
#print axioms R35.Ward.single_spatial
#print axioms R35.Ward.Separated
#print axioms R35.Ward.Separated.symm
#print axioms R35.Ward.single_separated
#print axioms R35.Ward.local_commute
#print axioms R35.Ward.action_change
#print axioms R35.Ward.rate_invariant
#print axioms R35.Ward.ward
#print axioms R35.Ward.ward_zero
#print axioms R35.Ward.delta_K
#print axioms R35.Ward.cross
#print axioms R35.Ward.expect_sum
#print axioms R35.Ward.current
#print axioms R35.Ward.response
#print axioms R35.Ward.gram
#print axioms R35.Ward.gain
#print axioms R35.Ward.current_cont
#print axioms R35.Ward.current_entry
#print axioms R35.Ward.current_square
#print axioms R35.Ward.gram_nonneg
#print axioms R35.Ward.current_zero
#print axioms R35.Ward.defect
#print axioms R35.Ward.defect_eq
#print axioms R35.Ward.correction
#print axioms R35.Ward.separated_cross
#print axioms R35.Ward.separated_sq
#print axioms R35.Ward.separated_nonneg
#print axioms R35.Ward.single_cross
#print axioms R35.Ward.current_witness
#print axioms R35.Ward.current_bound
#print axioms R35.Ward.gain_residual
#print axioms R35.Ward.CurrentTest
#print axioms R35.Ward.current_row
#print axioms R35.Ward.volume_of_eventual_norm
#print axioms R35.Ward.current_stride
