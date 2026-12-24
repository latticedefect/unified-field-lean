import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutAffinity
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleBalance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleCut
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleRepeat
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleList
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleRow
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleScale

set_option autoImplicit false

open StatementsV3 R35.Cut R35.Spokes YMIRBasin.ConcreteLink Filter
open scoped Topology

noncomputable section
namespace R35.VisibleAudit

section
variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L)) (l : List (Finset (Link L)))
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L β

example (r x y : ℝ) :
    (((1+r)*x + (1-r)*y) / 2)^2 + (1-r^2)*(x-y)^2 / 4 =
      ((1+r)*x^2 + (1-r)*y^2) / 2 :=
  orbit_second_moment r x y

example (X : Pair L → ℝ) (p : Pair L) :
    visible β A X (exchange A p) = visible β A X p :=
  visible_invariant β A X p

example {X Y : Pair L → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (hi : ∀ p, Y (exchange A p) = Y p) :
    average β (fun p => visible β A X p * Y p) = average β (fun p => X p * Y p) :=
  visible_pairing β A hx hy hi

-- The pair measure in average includes the factor one half.
example {X : Pair L → ℝ} (hx : Continuous X) :
    average β (fun p => visible β A X p ^ 2) +
      average β (fun p => (1 - contrast β A p ^ 2) *
        (X p - X (exchange A p)) ^ 2) / 4 =
    average β (fun p => X p ^ 2) :=
  visible_square β A hx

example {X : Pair L → ℝ} (hx : Continuous X) :
    average β (fun p => (1 - contrast β A p ^ 2) *
      (X p - X (exchange A p)) ^ 2) / 4 =
      average β (fun p => (X p - visible β A X p) ^ 2) :=
  patchLoss_square β A hx

example {X : Pair L → ℝ} (hx : Continuous X) : 0 ≤ patchLoss β A X :=
  patchLoss_nonneg β A hx

-- The loss for a second list is evaluated on the output of the first.
example (r : List (Finset (Link L))) (X : Pair L → ℝ) :
    paid β (l ++ r) X = paid β l X + paid β r (pass β l X) :=
  paid_append β l r X

example {X : Pair L → ℝ} (hx : Continuous X) :
    average β (fun p => pass β l X p ^ 2) + paid β l X =
      average β (fun p => X p ^ 2) :=
  pass_energy β l hx

example {X : Pair L → ℝ} (hx : Continuous X) : 0 ≤ paid β l X :=
  paid_nonneg β l hx

example {X Y : Pair L → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (hY : ∀ B ∈ l, ∀ p, Y (exchange B p) = Y p) :
    average β (fun p => pass β l X p * Y p) = average β (fun p => X p * Y p) :=
  pass_invariant β l hx hy hY

example {X : Pair L → ℝ} {J : Ω → ℝ} (hx : Continuous X) (hj : Continuous J)
    (hJ : ∀ B ∈ l, Supports Bᶜ J) :
    average β (fun p => pass β l X p * diff J p) = average β (fun p => X p * diff J p) :=
  pass_pair β l hx hj hJ

example {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : ∀ B ∈ l, Supports Bᶜ J) (hzF : E F = 0) (hzJ : E J = 0) :
    |E (fun U => F U * J U)| ≤
      Real.sqrt (E (fun U => F U ^ 2) - paid β l (diff F)) *
      Real.sqrt (E (fun U => J U ^ 2)) :=
  pass_bound β l hf hj hJ hzF hzJ

variable (s t : ZMod L)

example (F : C(Slice 0 s, ℝ)) (J : C(Slice 0 t, ℝ))
    (hJ : ∀ B ∈ l, Supports Bᶜ (probe J)) (hzJ : rowMean β J = 0) :
    |E (fun U => probe F U * probe J U)| ≤
      Real.sqrt (score β (slab s t) (probe F) -
        paid β l (diff (predictor β (slab s t) (probe F)))) *
      Real.sqrt (E (fun U => probe J U ^ 2)) :=
  predictor_bound β l F J hJ hzJ

example {c : ℝ} (h : SourceTest β s t c) : VisibleTest β s t c :=
  source_visible β s t h

example : VisibleTest β s t (arcCap β s t) :=
  source_visible β s t (source_finite β s t)

-- The list and branch may depend on F, but must protect every target.
example {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 → ∃ q : List (Finset (Link L)),
      (∀ B ∈ q, ∀ J : C(Slice 0 t, ℝ), Supports Bᶜ (probe J)) ∧
      (score β (slab s t) (probe F) - paid β q (diff (predictor β (slab s t) (probe F))) ≤
          c ^ 2 * E (fun U => probe F U ^ 2) ∨
       E (fun U => probe F U ^ 2) - paid β q (diff (probe F)) ≤
          c ^ 2 * E (fun U => probe F U ^ 2))) :
    ‖rowTransfer 0 β s t‖ ≤ c :=
  visible_row β s t hc h
end

section
variable {N : ℕ → ℕ → ℕ} [∀ k v, NeZero (N k v)] (b : ℕ → ℝ) (p : ℕ → ℕ)

example {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      VisibleTest (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) c) :
    limsup (fun k => limsup (fun v => rowNorm (N k v) (b k) (p k)) atTop) atTop ≤ c :=
  visible_volume b p hc h

example {a : ℕ → ℝ} {τ c : ℝ} (hτ : 0 < τ)
    (ha : Tendsto (fun k => a k * (p k : ℝ)) atTop (𝓝 τ))
    (hn : ∀ k, Tendsto (N k) atTop atTop) (hc : 0 ≤ c) (h₁ : c < 1)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      VisibleTest (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) c) :
    volumeFirst N b p ≤ c ∧ c < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ v in atTop,
        let n := lag (0 : ZMod (N k v)) (p k : ZMod (N k v))
        0 < n ∧ |a k * (n : ℝ) - τ| < ε ∧ rowNorm (N k v) (b k) (p k) ≤ c :=
  visible_stride b p hτ ha hn hc h₁ h
end

end R35.VisibleAudit

namespace R35.VisibleAudit
section
variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))

-- The projection removes no further energy on an immediate repeat.
example (X : Pair L → ℝ) : visible β A (visible β A X) = visible β A X :=
  visible_repeat β A X

example (X : Pair L → ℝ) : patchLoss β A (visible β A X) = 0 :=
  patchLoss_repeat β A X

example (X : Pair L → ℝ) : paid β [A, A] X = patchLoss β A X :=
  paid_repeat β A X

example (l : List (Finset (Link L))) {X : Pair L → ℝ} (hx : Continuous X)
    (hz : average β (fun p => X p ^ 2) = 0) : paid β l X = 0 :=
  paid_zero β l hx hz

example {F : LatticeConfig 2 L → ℝ} (hF : Supports A F) (p : Pair L) :
    visible β A (diff F) p = contrast β A p * diff F p :=
  visible_diff β A hF p

example {F : LatticeConfig 2 L → ℝ} (hf : Continuous F)
    (hF : Supports A F) (hz : wilsonExpectation 2 L β F = 0) :
    retained β (fun _ : Fin 1 => A) F + patchLoss β A (diff F) =
      wilsonExpectation 2 L β (fun U => F U ^ 2) :=
  patchLoss_diff β A hf hF hz

-- Pin the precise meaning of the quarter in patchLoss.
example (X : Pair L → ℝ) :
    2 * average β (fun p => (1 - contrast β A p ^ 2) * (X p - X (exchange A p)) ^ 2) =
      ∫ p, density β p * ((1 - contrast β A p ^ 2) * (X p - X (exchange A p)) ^ 2)
        ∂pairHaar L :=
  twice_average β _
end

end R35.VisibleAudit

-- Public declarations
#print axioms R35.Cut.orbitSquareLaw
#print axioms R35.Cut.orbit_second_moment
#print axioms R35.Cut.visible
#print axioms R35.Cut.patchLoss
#print axioms R35.Cut.visible_invariant
#print axioms R35.Cut.visible_cont
#print axioms R35.Cut.visible_average
#print axioms R35.Cut.visible_pairing
#print axioms R35.Cut.visible_pair
#print axioms R35.Cut.visible_square
#print axioms R35.Cut.patchLoss_square
#print axioms R35.Cut.patchLoss_nonneg
#print axioms R35.Cut.visible_repeat
#print axioms R35.Cut.patchLoss_repeat
#print axioms R35.Cut.visible_diff
#print axioms R35.Cut.patchLoss_diff
#print axioms R35.Cut.pass
#print axioms R35.Cut.paid
#print axioms R35.Cut.pass_cont
#print axioms R35.Cut.paid_nonneg
#print axioms R35.Cut.paid_append
#print axioms R35.Cut.pass_energy
#print axioms R35.Cut.paid_repeat
#print axioms R35.Cut.paid_zero
#print axioms R35.Cut.pass_invariant
#print axioms R35.Cut.pass_pair
#print axioms R35.Cut.pass_bound
#print axioms R35.Spokes.avoidsRow
#print axioms R35.Spokes.VisibleTest
#print axioms R35.Spokes.source_visible
#print axioms R35.Spokes.predictor_bound
#print axioms R35.Spokes.visible_row
#print axioms R35.Spokes.visible_volume
#print axioms R35.Spokes.visible_stride
