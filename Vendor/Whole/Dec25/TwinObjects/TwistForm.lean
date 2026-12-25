import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Action

/-!
# One quadratic form on the six planes: ym_gap's `κ` and the cup-square `q` of the twisted torus

`n₀n₅ + n₁n₄ + n₂n₃` over `ℤ/2` is defined twice, and no file named both:

* `YangMills.TwistFano.kappa` (`.lake/ym_gap/YMGap/TwistFano.lean:428`), the 't Hooft intersection of two twists, read there
  on the Fano plane of the coarse plaquette. ym_gap is not in the build, so its definitions are restated here, verbatim, with
  their lines, in `RH.TwinObjects.Fano`.
* `YMCentre.Twist.q` (`Vendor/Whole/Dec18/SethWilsonNotes/Seth/YMCentre/Twist/Basic.lean`), the cup-square of a twist class of
  the `SU(2)` torus.

**The same object.** `kappa_eq_q` (by `rfl`) and `plane_eq_ends` (plane by plane).

**Used by name** (the torus side): `q`, `pair`, `pair_eq`, `act`, `q_act`, `ends`, `plane`, `tw`, `forall_tw`. ym_gap's
`kappa_pair` is proved again here in one `decide`, because its file is not in the build.

**Carried to the Fano side**: `kappa_act` (`κ` does not change under the 24 relabellings of the axes), `kappa_add` (its
polarisation is the intersection pairing). **Carried to the torus side**: `q_single_pair` (two planes make a hard twist exactly
when their vectors add to `ℓ`), `q_complement`.

**New, from both.** `label n = Σ_p n_p · planeVec p` is the Fano label of a twist class (`Z2FluxFano.fluxVec` of ym_gap): a twist
is a graph on the four axes, its label the parity of the degrees.
* `q_of_label_zero`: a twist whose planes close (label `0`) is soft; `card_label_zero`, `pair_of_label_zero`: these eight twists
  are a Lagrangian of the intersection pairing.
* `label_ne_zero_of_hard`, **`hard_per_point`**: each of the seven Fano points (nonzero even labels) carries eight twists, four
  hard and four soft. So `28 = 7 · 4` (`hard_eq_seven_times_four`): the 28 hard classes of the torus are four over each
  plaquette of ym_gap's coarse surface.
* `label_act`: relabelling the axes moves the label as it moves the axes.

Not trivial: `kappa_eq_q` is a renaming; the count over the points uses the label of one side and the form of the other.
-/

set_option autoImplicit false

namespace RH.TwinObjects

open YMCentre.Twist Finset

/-! ## ym_gap's definitions, verbatim -/

namespace Fano

/-- `YangMills.SpatialClosedSet.plane` (`.lake/ym_gap/YMGap/SpatialClosedSet.lean:447`). -/
def plane : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

/-- `YangMills.TwistFano.V4` (`.lake/ym_gap/YMGap/TwistFano.lean:165`). -/
abbrev V4 := Fin 4 → ZMod 2

/-- `YangMills.TwistFano.axesVec` (`TwistFano.lean:168`). -/
def axesVec (μ ν : Fin 4) : V4 := fun t => (if t = μ then 1 else 0) + (if t = ν then 1 else 0)

/-- `YangMills.TwistFano.ell` (`TwistFano.lean:171`). -/
def ell : V4 := fun _ => 1

/-- `YangMills.TwistFano.IsEven` (`TwistFano.lean:174`). -/
def IsEven (v : V4) : Prop := v 0 + v 1 + v 2 + v 3 = 0

instance : DecidablePred IsEven := fun v => inferInstanceAs (Decidable (v 0 + v 1 + v 2 + v 3 = 0))

/-- `YangMills.TwistFano.planeVec` (`TwistFano.lean:179`). -/
def planeVec (c : Fin 6) : V4 := axesVec (plane c).1 (plane c).2

/-- `YangMills.TwistFano.Sector` (`TwistFano.lean:424`). -/
abbrev Sector := Fin 6 → ZMod 2

/-- `YangMills.TwistFano.kappa` (`TwistFano.lean:428`). -/
def kappa (n : Sector) : ZMod 2 := n 0 * n 5 + n 1 * n 4 + n 2 * n 3

/-- `YangMills.TwistFano.single` (`TwistFano.lean:431`). -/
def single (p : Fin 6) : Sector := Pi.single p 1

end Fano

open Fano (V4 axesVec ell IsEven planeVec kappa single)

/-! ## The same object -/

/-- **`κ` is the cup-square `q`.** -/
theorem kappa_eq_q : kappa = q := rfl

/-- The six planes are numbered the same way on both sides. -/
theorem plane_eq_ends : Fano.plane = ends := by
  funext p; fin_cases p <;> rfl

/-! ## Carried across -/

/-- **`κ` is invariant under every relabelling of the four axes** (`YMCentre.Twist.q_act`, read on ym_gap's side). -/
theorem kappa_act (σ : Equiv.Perm (Fin 4)) (n : Fano.Sector) : kappa (act σ n) = kappa n := q_act σ n

/-- **The polarisation of `κ` is the intersection pairing** (`YMCentre.Twist.pair_eq`; ym_gap has it on its lattice as
`Z2FluxFano.kappa_add`). -/
theorem kappa_add (n m : Fano.Sector) : kappa (n + m) = kappa n + kappa m + pair n m := by
  rw [pair_eq]; simp only [kappa_eq_q]; ring

/-- One plane is a soft twist (`TwistFano.kappa_single`). -/
theorem q_single : ∀ p : Fin 6, q (single p) = 0 := by decide +kernel

set_option synthInstance.maxSize 1024 in
/-- **Two planes make a hard twist exactly when their vectors add to `ℓ`** (`TwistFano.kappa_pair`, on the torus side). -/
theorem q_single_pair : ∀ p p' : Fin 6, p ≠ p' → (q (single p + single p') = 1 ↔ planeVec p + planeVec p' = ell) := by
  decide +kernel

/-- A plane and its complement `5 − p` make a hard twist. -/
theorem q_complement : ∀ p : Fin 6, q (single p + single p.rev) = 1 := by decide +kernel

/-! ## The Fano label of a twist class -/

/-- **The Fano label of a twist class**: the sum of the vectors of its twisted planes (ym_gap's `Z2FluxFano.fluxVec`,
`.lake/ym_gap/YMGap/Z2FluxFano.lean`, with the planes numbered by `Fin 6`). -/
def label (n : Tw) : V4 := ∑ p, n p • planeVec p

theorem label_add (n m : Tw) : label (n + m) = label n + label m := by
  simp [label, add_smul, sum_add_distrib]

theorem label_even : ∀ n : Tw, IsEven (label n) := by decide +kernel

/-- **A twist whose planes close is soft.** -/
theorem q_of_label_zero : ∀ n : Tw, label n = 0 → q n = 0 := by decide +kernel

theorem card_label_zero : (univ.filter fun n : Tw => label n = 0).card = 8 := by decide +kernel

/-- **The closed twists are isotropic for the intersection pairing**; with `card_label_zero`, `8 = √64`, a Lagrangian. -/
theorem pair_of_label_zero {n m : Tw} (hn : label n = 0) (hm : label m = 0) : pair n m = 0 := by
  have h : label (n + m) = 0 := by rw [label_add, hn, hm, add_zero]
  rw [pair_eq, q_of_label_zero _ h, q_of_label_zero _ hn, q_of_label_zero _ hm]; ring

theorem label_ne_zero_of_hard {n : Tw} (h : q n = 1) : label n ≠ 0 := fun h0 => by
  rw [q_of_label_zero n h0] at h; exact absurd h (by decide)

/-- **Each Fano point carries four hard and four soft twists.** -/
theorem hard_per_point : ∀ v : V4, v ≠ 0 → IsEven v →
    (univ.filter fun n : Tw => label n = v ∧ q n = 1).card = 4 ∧
      (univ.filter fun n : Tw => label n = v ∧ q n = 0).card = 4 := by
  decide +kernel

theorem card_hard : (univ.filter fun n : Tw => q n = 1).card = 28 := by decide +kernel

theorem card_soft : (univ.filter fun n : Tw => q n = 0).card = 36 := by decide +kernel

/-- **`28 = 7 · 4`**: the hard twists, counted over the seven points of the coarse plaquette's Fano plane. -/
theorem hard_eq_seven_times_four :
    (univ.filter fun n : Tw => q n = 1).card =
      ∑ v ∈ univ.filter (fun v : V4 => v ≠ 0 ∧ IsEven v), (univ.filter fun n : Tw => label n = v ∧ q n = 1).card ∧
      (univ.filter fun v : V4 => v ≠ 0 ∧ IsEven v).card = 7 := by
  refine ⟨?_, by decide +kernel⟩
  rw [sum_congr rfl fun v hv => (hard_per_point v (mem_filter.1 hv).2.1 (mem_filter.1 hv).2.2).1, card_hard]
  decide +kernel

/-- **Relabelling the axes moves the label with them.** -/
theorem label_act : ∀ (σ : Equiv.Perm (Fin 4)) (n : Tw), label (act σ n) = label n ∘ σ := by decide +kernel

end RH.TwinObjects

#print axioms RH.TwinObjects.kappa_eq_q
#print axioms RH.TwinObjects.kappa_act
#print axioms RH.TwinObjects.kappa_add
#print axioms RH.TwinObjects.q_single_pair
#print axioms RH.TwinObjects.pair_of_label_zero
#print axioms RH.TwinObjects.hard_per_point
#print axioms RH.TwinObjects.hard_eq_seven_times_four
#print axioms RH.TwinObjects.label_act
