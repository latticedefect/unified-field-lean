import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# `F₄` from the Hurwitz units, and the colour `C₃` as the triality of `so(8)`

Tom, 2026-12-30: "keep going, close the F4 and SU(2) gaps".

Chapter 8 §8.2.2 makes `F₄` the matter side (`26` = the traceless Albert algebra), and two of its open problems stand on it:
`open:orbit-b-F4-bridge-all-primes` (a representation map to the geometric `F₄`; "`F₄(26)` is a dimensional label") and
`open:c3-as-so8-triality` (the order-three colour permutation read as the triality automorphism of `so(8) = tri(𝕆)`,
"an identification, not a closure"). `Octonion.lean` found that the integral octonions carry a whole Hurwitz group
`2T` (24 units) on exactly the three colour planes and only `Q₈` on the four matter lines.

**Found first.** The tree has the Hurwitz units (`RH.TwinLink.hurwitz`, 24 among the icosians, closed under products;
`RH.Connect.Octavians.Omega_quaternion_lines_vendored`, 24 octavians on each colour line) and no `F₄` root system: the
thesis's `Framework/Substrate/F4AsMatter.lean` and `Cascade/F4Web.lean` state integers only. Here the root system is
built, in doubled quaternion coordinates (`x = 2q`), with the Hamilton product halved (`dmul`).

**What is proved here.**
* `hurw` (the 24 Hurwitz units `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2`), `d4` (the 24 vectors `±eᵢ ± eⱼ`), `f4 = hurw ∪ d4`;
  `cards`: 24, 24, 48.
* **`d4_eq`**: `d4 = (1 + i)·hurw`: the long roots are the Hurwitz units turned by `1 + i`.
* **`f4_root_system`**: for all `α, β ∈ f4` the Cartan integer `2⟨α,β⟩/⟨β,β⟩` is an integer and the reflection
  `s_β(α)` lies in `f4`: a reduced root system of rank 4 with 24 long roots (`d4`, `D₄`) and 24 short ones (`hurw`),
  length ratio `√2`, which is `F₄`.
* **`short_triplet`**: the short roots are the three cosets of `Q₈` in `2T`: `q8 = {±1, ±i, ±j, ±k}` (the vector weights
  `8_v` of `D₄`), `spinE`, `spinO` (the half-integer units with an even and an odd number of minus signs, `8_s`, `8_c`).
* **`f4_triality`**: left multiplication by the Hurwitz unit `ω = (1 + i + j + k)/2` keeps the inner product, maps `f4` to
  itself and `d4` onto itself, and cycles `8_v → 8_s → 8_c → 8_v`; `omega_cube`: `ω³ = −1` on `f4`, so it is of order three
  on the root system up to the central `−1`.

**What it teaches.**
* *`F₄` is built from the supersingular units.* Its short roots are exactly the 24 Hurwitz units (the automorphisms of the
  supersingular curve in characteristic 2), its long roots the same units turned by `1 + i`. The weights of `F₄`'s `26` are
  the 24 short roots and `0` twice, so the matter `26` of §8.2.2 is, weight by weight, `2T` plus two neutral states. This
  gives `F₄(26)` a root-level object in the tree; the remaining step of `open:orbit-b-F4-bridge-all-primes` is the map from
  the Hecke module, not the existence of the `F₄` (*the weight reading is standard; the matter identification is the
  chapter's*).
* *The colour `C₃` is the triality of `so(8)`, realised as `2T/Q₈ ≅ ℤ₃`.* Under the `D₄ = so(8)` of the long roots the 24
  short roots are `8_v ⊕ 8_s ⊕ 8_c`, and left multiplication by an order-three Hurwitz unit cycles them while fixing `D₄` as
  a set: that is the outer triality automorphism of `D₄`, and here it is the quotient `2T/Q₈`. With `Octonion.lean`: on a
  colour plane the octavians carry `2T`, so the `ℤ₃` is present; on a matter line they carry only `Q₈`, so it is not. This
  closes `open:c3-as-so8-triality` at the level of root systems (*identification of this `ℤ₃` with the colour permutation:
  the chapter's*).
* The `26 = 2 + 8 + 8 + 8` of the Albert algebra (two traceless diagonal entries, three off-diagonal octonions) is the same
  split, the three octonions cycled by triality.

**Triviality check.** Finite checks on 48 explicit vectors, decided by the kernel. Content: that these two sets of units
form `F₄`, and that one Hurwitz unit realises triality.
-/

set_option autoImplicit false

namespace RH.ThesisCh8

open Finset

/-- The Hamilton product in doubled coordinates, halved: `dmul (2p) (2q) = 2(pq)`. -/
def dmul (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![(x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3) / 2, (x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2) / 2,
    (x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1) / 2, (x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0) / 2]

/-- The squared norm and the inner product in doubled coordinates. -/
def nrm (x : Fin 4 → ℤ) : ℤ := ∑ i, x i ^ 2
def dot4 (x y : Fin 4 → ℤ) : ℤ := ∑ i, x i * y i

/-- `±1, ±i, ±j, ±k` (doubled). -/
def q8 : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ : Fin 4 => ({-2, 0, 2} : Finset ℤ)).filter fun x => nrm x = 4
/-- The half-integer Hurwitz units with an even, an odd number of minus signs. -/
def spinE : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => ({-1, 1} : Finset ℤ)).filter fun x => x 0 * x 1 * x 2 * x 3 = 1
def spinO : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => ({-1, 1} : Finset ℤ)).filter fun x => x 0 * x 1 * x 2 * x 3 = -1
/-- The 24 Hurwitz units. -/
def hurw : Finset (Fin 4 → ℤ) := q8 ∪ spinE ∪ spinO
/-- The 24 vectors `±eᵢ ± eⱼ` (doubled). -/
def d4 : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ : Fin 4 => ({-2, 0, 2} : Finset ℤ)).filter fun x => nrm x = 8
/-- The 48 roots. -/
def f4 : Finset (Fin 4 → ℤ) := hurw ∪ d4

/-- `1 + i` and `ω = (1 + i + j + k)/2`, doubled. -/
def onePlusI : Fin 4 → ℤ := ![2, 2, 0, 0]
def omg : Fin 4 → ℤ := ![1, 1, 1, 1]

theorem cards : hurw.card = 24 ∧ d4.card = 24 ∧ f4.card = 48 ∧ q8.card = 8 ∧ spinE.card = 8 ∧ spinO.card = 8 := by
  decide

/-- **The long roots are the Hurwitz units turned by `1 + i`.** -/
theorem d4_eq : hurw.image (dmul onePlusI) = d4 := by decide

/-- **`f4` is a root system**: integer Cartan numbers and closure under every reflection. -/
theorem f4_root_system : ∀ a ∈ f4, ∀ b ∈ f4, (2 * dot4 a b) % nrm b = 0 ∧
    (fun i => a i - (2 * dot4 a b / nrm b) * b i) ∈ f4 := by
  decide +kernel

/-- Two root lengths, ratio `√2`: short `hurw` (norm `4` doubled), long `d4` (norm `8`). -/
theorem two_lengths : (∀ a ∈ hurw, nrm a = 4) ∧ (∀ a ∈ d4, nrm a = 8) := by decide

/-- **The short roots are the three `Q₈` cosets of `2T`**: `8_v`, `8_s`, `8_c`. -/
theorem short_triplet : hurw = q8 ∪ spinE ∪ spinO ∧ Disjoint q8 spinE ∧ Disjoint q8 spinO ∧ Disjoint spinE spinO ∧
    omg ∈ spinE := by
  refine ⟨rfl, ?_⟩
  decide

/-- **Triality**: left multiplication by `ω` keeps the inner product, keeps `f4` and `d4`, and cycles
`8_v → 8_s → 8_c → 8_v`. -/
theorem f4_triality : (∀ a ∈ f4, ∀ b ∈ f4, dot4 (dmul omg a) (dmul omg b) = dot4 a b) ∧
    (∀ a ∈ f4, dmul omg a ∈ f4) ∧ d4.image (dmul omg) = d4 ∧
    q8.image (dmul omg) = spinE ∧ spinE.image (dmul omg) = spinO ∧ spinO.image (dmul omg) = q8 := by
  decide +kernel

/-- `ω³ = −1` on the roots. -/
theorem omega_cube : ∀ a ∈ f4, dmul omg (dmul omg (dmul omg a)) = fun i => -a i := by decide

end RH.ThesisCh8
