import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh7.Golden
import Vendor.Whole.Dec30.ThesisCh8.F4

/-!
# Thesis chapter 8 (September text, `df9e46f0c`): the FCC cell under the `[111]` rotation

Tom, 2026-12-31 (through the session that started this one): mine chapter 8 as it stood in September and join it to the tree.
Work list: `dag/plans/2026-12-31_thesis_ch8_lean_todo.md` (items cited as #n).

**What is proved here.**
* **The twelve neighbours under `C₃` (#22, #23, a correction).** The twelve FCC neighbours `(±1, ±1, 0)` and permutations
  (`nbr`) are moved by the `C₃` about `[111]` (`cyc`) with no fixed vector and fall into four orbits of three
  (`nbr_orbits`); six of them are perpendicular to `[111]`. So as a representation of `C₃` the neighbour space `ℂ¹²` is
  four copies of the regular representation, `4·(1 ⊕ ω ⊕ ω̄)`: a trivial part of dimension **4** and a non-trivial part of
  dimension **8** (`invariant_dim`, the Burnside count `(12 + 0 + 0)/3 = 4`). The chapter's `12 = 8 + 3 + 1` has the `8`
  right; its `3 + 1` is the four-dimensional trivial part, and `C₃` (abelian) has no three-dimensional irreducible, so the
  split `3 ↦ SU(2)_L`, `1 ↦ U(1)_Y` is a labelling of four invariant directions, not a decomposition into irreducibles.
* **The colour trace ray (#13, #44).** `[110] + [101] + [011] = [222]` and no two of them sum to a multiple of `[111]`
  (`trace_ray`); the ray is orthogonal to every imbalance direction `(1, −1, 0)` and its cycles.
* **The `2/3` projection (#30)**: `cos²([111], [110]) = 4/(2·3) = 2/3` (`two_thirds`); **`√(2/3)`** is the length of a
  cubic axis projected on the plane `⊥ [111]` (`axis_shadow`, #99: the circle through the projected axes, not the
  projection of the horizon sphere, which keeps radius `M`).
* **The point group `O_h` (#49).** The signed permutation matrices (`Oh`, integer orthogonal `3 × 3`) number **48**,
  contain the inversion `−I`, keep the twelve neighbours, and their rotations (det `1`) number **24**; `48` and `24` are
  the tree's `F₄` root count and Hurwitz unit count (`Oh_card_eq_f4`, `RH.ThesisCh8.cards`), the binary octahedral and
  tetrahedral orders of §8.2.3's McKay list.
* **The contact shell (#105).** The twelve vertices lie three-by-four on the coordinate planes and four-by-six on the
  planes `⊥ (±1, ±1, 1)`, each vertex on one square and two hexagons (`shell_sections`).
* **The BPT radii (#100).** The Bardeen–Press–Teukolsky ISCO formula at `a = M` gives `r = M` (prograde) and `r = 9M`
  (retrograde) (`isco_extremal`).
* **The string's dimension from `ζ(−1)` (#106).** With the tree's `ζ(−1) = −1/12` (`RH.ThesisCh7.Golden.zeta_neg_one`),
  `1 + (D − 2)ζ(−1)/2 = 0 ⇔ D = 26` (`string_dimension`).
* **The spin ladder (#102, #104).** `(d − 2)/2` at `d = 8, 16, 24, 26, 32` is `3, 7, 11, 12, 15`; the partial sums of the
  `(3, 4, 5)` triangle are `3, 7, 12` (`spin_ladder`).

**What it teaches.** The `[111]` rotation has no fixed neighbour: all twelve contact directions are coloured, and what the
chapter calls the singlet and the weak triplet are the four orbit-sums, the four `C₃`-invariant combinations of contact
directions. So the lattice route gives `SU(3)`'s `8` as the non-trivial isotypic part, and gives no `SU(2) × U(1)` by
itself; the tree's `Dec30/ThesisCh8/Generations` finds `SU(2)_L` as the root `e₃ + e₄` of the neutral `E₆` instead.

**Triviality check.** Finite checks on 12 vectors and on the `3⁹` integer `3 × 3` matrices; the ISCO and string lines are
real arithmetic on the stated formulas. Nothing dynamical is claimed.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Finset Matrix

/-- The twelve FCC nearest neighbours `(±1, ±1, 0)` and permutations. -/
def nbr : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 3 => ({-1, 0, 1} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 2

/-- The `C₃` about `[111]`: the cyclic permutation of coordinates. -/
def cyc (v : Fin 3 → ℤ) : Fin 3 → ℤ := ![v 2, v 0, v 1]

def dot3 (u v : Fin 3 → ℤ) : ℤ := ∑ i, u i * v i

/-- The body diagonal `[111]`. -/
def diag : Fin 3 → ℤ := ![1, 1, 1]

/-- **The twelve neighbours under `C₃`**: twelve of them, no fixed vector, `C₃³ = 1`, four orbits, six perpendicular to
`[111]`. -/
theorem nbr_orbits : nbr.card = 12 ∧ (∀ v ∈ nbr, cyc v ∈ nbr ∧ cyc v ≠ v ∧ cyc (cyc (cyc v)) = v) ∧
    (nbr.filter fun v => dot3 v diag = 0).card = 6 ∧
    (nbr.image fun v => ({v, cyc v, cyc (cyc v)} : Finset (Fin 3 → ℤ))).card = 4 := by
  decide

/-- **The invariant part has dimension 4, the rest 8** (Burnside: the number of orbits is the average number of fixed
points, `(12 + 0 + 0)/3`). -/
theorem invariant_dim : (nbr.filter fun v => v = v).card + (nbr.filter fun v => cyc v = v).card +
    (nbr.filter fun v => cyc (cyc v) = v).card = 3 * 4 ∧ 12 - 4 = 8 := by
  decide

/-- **The colour trace ray**: `[110] + [101] + [011] = [222]`; no pair sums to a multiple of `[111]`; the ray is
orthogonal to the imbalance directions. -/
theorem trace_ray :
    (![1, 1, 0] + ![1, 0, 1] + ![0, 1, 1] : Fin 3 → ℤ) = 2 • diag ∧
    (∀ c : ℤ, (![1, 1, 0] + ![1, 0, 1] : Fin 3 → ℤ) ≠ c • diag) ∧
    dot3 ![1, -1, 0] diag = 0 ∧ dot3 (cyc ![1, -1, 0]) diag = 0 ∧ dot3 (cyc (cyc ![1, -1, 0])) diag = 0 := by
  refine ⟨by decide, fun c h => ?_, by decide, by decide, by decide⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [diag] at h0 h1
  omega

/-- **`cos²([111], [110]) = 2/3`**, as `(u·v)² · 3 = 2 · |u|² |v|²`. -/
theorem two_thirds : dot3 ![1, 1, 0] diag ^ 2 * 3 = 2 * (dot3 ![1, 1, 0] ![1, 1, 0] * dot3 diag diag) ∧
    ((dot3 ![1, 1, 0] diag : ℚ) ^ 2 / (dot3 ![1, 1, 0] ![1, 1, 0] * dot3 diag diag) = 2 / 3) := by
  refine ⟨by decide, ?_⟩
  simp [dot3, diag, Fin.sum_univ_three]
  norm_num

/-- **A cubic axis projected on the plane `⊥ [111]` has squared length `2/3`.** -/
theorem axis_shadow : ∀ i : Fin 3,
    ∑ j : Fin 3, ((Pi.single i (1 : ℚ) : Fin 3 → ℚ) j - 1 / 3) ^ 2 = 2 / 3 := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> norm_num

/-- The point group `O_h`: the integer orthogonal `3 × 3` matrices (the signed permutations). -/
def Oh : Finset (Matrix (Fin 3) (Fin 3) ℤ) :=
  (Fintype.piFinset fun _ : Fin 3 => Fintype.piFinset fun _ : Fin 3 => ({-1, 0, 1} : Finset ℤ)).filter
    fun M => M * M.transpose = 1

/-- **`|O_h| = 48`**, it contains the inversion, keeps the neighbours, and has 24 rotations. -/
theorem Oh_facts : Oh.card = 48 ∧ (-1 : Matrix (Fin 3) (Fin 3) ℤ) ∈ Oh ∧ (Oh.filter fun M => M.det = 1).card = 24 ∧
    ∀ M ∈ Oh, ∀ v ∈ nbr, M *ᵥ v ∈ nbr := by
  decide +kernel

/-- **`|O_h| = |Φ(F₄)|` and `|O| = |2T|`**, with the tree's `F₄` roots and Hurwitz units (`RH.ThesisCh8.cards`). -/
theorem Oh_card_eq_f4 : Oh.card = RH.ThesisCh8.f4.card ∧
    (Oh.filter fun M => M.det = 1).card = RH.ThesisCh8.hurw.card := by
  rw [Oh_facts.1, (Oh_facts.2.2.1), RH.ThesisCh8.cards.2.2.1, RH.ThesisCh8.cards.1]
  exact ⟨rfl, rfl⟩

/-- **The contact shell's central sections**: 4 vertices on each coordinate plane, 6 on each plane `⊥ (±1, ±1, 1)`; each
vertex on one square and two hexagons. -/
theorem shell_sections :
    (∀ i : Fin 3, (nbr.filter fun v => v i = 0).card = 4) ∧
    (∀ n ∈ ({![1, 1, 1], ![1, -1, 1], ![-1, 1, 1], ![-1, -1, 1]} : Finset (Fin 3 → ℤ)),
      (nbr.filter fun v => dot3 v n = 0).card = 6) ∧
    (∀ v ∈ nbr, ((Finset.univ : Finset (Fin 3)).filter fun i => v i = 0).card = 1 ∧
      (({![1, 1, 1], ![1, -1, 1], ![-1, 1, 1], ![-1, -1, 1]} : Finset (Fin 3 → ℤ)).filter
        fun n => dot3 v n = 0).card = 2) := by
  decide +kernel

/-- **The BPT radii at `a = M`**: prograde `r = M`, retrograde `r = 9M`, from
`r = M(3 + Z₂ ∓ √((3 − Z₁)(3 + Z₁ + 2Z₂)))`, `Z₁ = 1 + (1 − a²)^{1/3}((1 + a)^{1/3} + (1 − a)^{1/3})`, `Z₂ = √(3a² + Z₁²)`. -/
theorem isco_extremal (Z1 Z2 : ℝ)
    (h1 : Z1 = 1 + (1 - 1 ^ 2 : ℝ) ^ ((1 : ℝ) / 3) * ((1 + 1 : ℝ) ^ ((1 : ℝ) / 3) + (1 - 1 : ℝ) ^ ((1 : ℝ) / 3)))
    (h2 : Z2 = Real.sqrt (3 * 1 ^ 2 + Z1 ^ 2)) :
    3 + Z2 - Real.sqrt ((3 - Z1) * (3 + Z1 + 2 * Z2)) = 1 ∧ 3 + Z2 + Real.sqrt ((3 - Z1) * (3 + Z1 + 2 * Z2)) = 9 := by
  have hz1 : Z1 = 1 := by rw [h1]; norm_num [Real.zero_rpow]
  have hz2 : Z2 = 2 := by
    rw [h2, hz1, show (3 * 1 ^ 2 + 1 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hz1, hz2, show ((3 - 1) * (3 + 1 + 2 * 2) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **The critical dimension from `ζ(−1) = −1/12`** (the tree's `zeta_neg_one`): `1 + (D − 2)ζ(−1)/2 = 0 ⇔ D = 26`. -/
theorem string_dimension (D : ℝ) : (1 + ((D : ℂ) - 2) * riemannZeta (-1) / 2 = 0) ↔ D = 26 := by
  rw [RH.ThesisCh7.Golden.zeta_neg_one.1]
  constructor
  · intro h
    have h' : ((1 + (D - 2) * (-1 / 12) / 2 : ℝ) : ℂ) = 0 := by push_cast; linear_combination h
    have := Complex.ofReal_eq_zero.1 h'
    linarith
  · intro h; subst h; norm_num

/-- **The spin ladder** `(d − 2)/2` and the partial sums of `(3, 4, 5)`. -/
theorem spin_ladder : ((8 - 2) / 2, (16 - 2) / 2, (24 - 2) / 2, (26 - 2) / 2, (32 - 2) / 2) = (3, 7, 11, 12, 15) ∧
    (3, 3 + 4, 3 + 4 + 5) = (3, 7, 12) ∧ (26 : ℕ) % 8 ≠ 0 ∧ 26 - 2 = 2 * 12 := by
  decide

end RH.ThesisCh8.Sept
