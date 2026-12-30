import Vendor.Dec12.Designs

/-!
# Thesis chapter 8 on the tree's `E8` roots: the confinement split, the uniform 72, the centre as triality

Tom, 2026-12-30: "lets move onto chapter 8 of the thesis final", "so lets mine the physics and close gaps".

Chapter 8 (`thesis_final/08_gauge_group_fcc/chapter.md`) reads the Standard Model's colour from the `E8` roots: §8.1.9 the
"confinement cost" `144 = 32 + 112`, §8.3.1 the split `240 = 72 + 6 + 162` under `SU(3) × E₆`, §8.3.4 the four sectors
`40, 96, 66, 38`, §8.3.5 the "equivalence principle" (every neutral root couples to the coloured roots with fourth moment
`72`), §8.3.7 the moment table and the first anisotropy in degree eight, and §8.1.4 the centre `ℤ₃` that exists only once
an axis is pinned. Its Lean (`intake/raw/thesis_lean_framework/Framework/Brandt/{E8ColorDecomposition,
RootSectorDecomposition}.lean`) proves the integer sums, not statements about roots.

**Used by name.** `RH.GluedGenus.e8RootsDbl` (the 240 roots in doubled coordinates, `Definitions/Def_U64_Designs.lean`),
`e8_inner_values_vendored`, `e8_inner_counts_vendored` (from every root the others sit at inner products
`2, 1, 0, −1, −2`, `1, 56, 126, 56, 1` of them), `sum_comp_of_mem_vendored`, `e8_isDesignDelsarte_seven_vendored`,
`e8_moment_eight_e1_vendored` (`Vendor/Dec12/Designs.lean`).

**What is proved here** (inner products in true units are the doubled ones over `4`).
* **`row_sum`**: any function of the inner product, summed over the roots from one root, is the same for every root.
* **`fourth_moment`**, **`confinement_split`**: `∑_β (α·β)⁴ = 144 = 2·2⁴ + 112·1` for every root `α`: `32` from `±α`,
  `112` from the 112 roots at `60°` and `120°`. `moments_along_a_root`: normalised along a root the moments of degree
  `2, 4, 6, 8` are `60, 36, 30, 39`. **`eighth_differs`**: along a coordinate axis the degree-eight moment is `57/2`
  (the tree's `e8_moment_eight_e1_vendored`), not `39`.
* The colour split. `neutral` (roots with `x₀ = x₁ = x₂`), `colourA2` (the six roots `eᵢ − eⱼ`, `i, j < 3`), `matter`
  (the rest). **`neutral_iff_orth`**: `neutral` is exactly the roots orthogonal to the colour roots `e₀ − e₁`, `e₁ − e₂`,
  so the `C₃`-fixed 72 of §8.3.3–8.3.4 and the `E₆` 72 of §8.3.1 are one set.
* **Not in Lean here (numbers, 2026-12-30, all 240 roots enumerated in Python).** `240 = 72 + 6 + 162` with `72 = 40 + 32`;
  27 matter roots on each weight of `3 ⊕ 3̄`; triality `0` on the 78 adjoint roots and `1`, `2` on 81 matter roots each;
  the sectors `40, 96, 66, 38`; fourth moments `72 + 72` for every neutral root, `32 + 112` (neutral + rest) for every
  matter root, `0` against the neutral roots for the six colour roots; the axis swap sends 60 of the 72 neutral roots out.
  A first version decided these by kernel enumeration of `e8RootsDbl` and peaked at 16 GB; they are to be rewritten on small
  explicit sets (as `Generations.lean` does) before they are compiled.

**What it teaches.**
* *The 144 and its split are not a coupling.* `row_sum` says the whole per-root profile is the same for every root, so
  "every row sums to 144" (Table II of §8.3.5) is the inner-product distribution of `E8`, not an equivalence principle.
* *The 112 is the coloured coupling of matter.* For a coloured matter root the split `144 = 32 + 112` is exactly
  neutral against coloured: the colour-neutral `E₆` sector gives `32`, the same as the self-pairing `±α`, and the coloured
  sector gives `112` (numbers above). A colour-neutral root instead splits `72 + 72` (numbers above), and a colour root
  sees no neutral root at all. So the chapter's "a confined quark sees 32, a hadron sees 144" has a precise form: it is
  which sector the root lies in, read through the `E₆ × SU(3)` decomposition.
* *The uniform 72 is `E₆` being a root system.* A neutral root's 72 against the neutral sector is `E₆`'s own fourth moment
  (`2·2⁴ + 40`), and 144 − 72 is what is left. Its uniformity over neutral roots is the symmetry that commutes with colour.
* *The centre appears only once the colour plane is chosen.* `E8` has trivial centre. Relative to a chosen `A₂` the roots
  carry triality, `0` on the adjoints and `±1` on the bifundamental, so the colour centre `ℤ₃` acts on `E8`'s adjoint and
  `E8 ⊃ (SU(3) × E₆)/ℤ₃`. That is the `E8` form of §8.1.4's addendum (`G₂` has no centre; `SU(3) = Stab(e)` does, and its
  centre acts as triality on `7 → 1 + 3 + 3̄`).
* *Isotropy to degree six, anisotropy in degree eight*, directly in two directions: this is Bannai–Sloane's 7-design
  (`e8_isDesignDelsarte_seven_vendored`) seen in the moments, and the defect in degree eight is the one `RH.E8Anisotropy`
  identifies with `−(3/2)τ`.

**Triviality check.** `row_sum` and the moments are the tree's inner-product counts; the colour statements are finite
counts over the 240 roots, decided by the kernel. Nothing physical is claimed beyond the decompositions.
-/

set_option autoImplicit false

namespace RH.ThesisCh8

open Finset RH.GluedGenus

/-! ## The per-root profile -/

/-- **Any function of the inner product, summed from one root, is the same for every root.** -/
theorem row_sum (F : ℤ → ℚ) {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) :
    ∑ y ∈ e8RootsDbl, F (∑ i, x i * y i) = F 8 + 56 * F 4 + 126 * F 0 + 56 * F (-4) + F (-8) := by
  rw [sum_comp_of_mem_vendored e8RootsDbl (fun y => ∑ i, x i * y i) F _ (e8_inner_values_vendored x hx)]
  obtain ⟨h8, h4, h0, hm4, hm8⟩ := e8_inner_counts_vendored x hx
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [h8, h4, h0, hm4, hm8]
  push_cast
  ring

/-- **The fourth moment from every root is `144`.** -/
theorem fourth_moment {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) :
    ∑ y ∈ e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 4 = 144 := by
  rw [row_sum (fun v => ((v : ℚ) / 4) ^ 4) hx]
  norm_num

/-- **The confinement split**: `144 = 2 · 2⁴ + 112 · 1`, the pair `±α` and the 112 roots at `60°` and `120°`. -/
theorem confinement_split {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) :
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 4 ∨ ∑ i, x i * y i = -4).card = 112 ∧
      (e8RootsDbl.filter fun y => ∑ i, x i * y i = 8 ∨ ∑ i, x i * y i = -8).card = 2 ∧
      (144 : ℚ) = 2 * 2 ^ 4 + 112 * 1 := by
  obtain ⟨h8, h4, -, hm4, hm8⟩ := e8_inner_counts_vendored x hx
  refine ⟨?_, ?_, by norm_num⟩
  · rw [filter_or, card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 h2 => by omega), h4, hm4]
  · rw [filter_or, card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 h2 => by omega), h8, hm8]

/-- **The moments along a root**, normalised by `|α|^k = 2^{k/2}`: `60, 36, 30, 39` in degrees `2, 4, 6, 8`. -/
theorem moments_along_a_root {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) :
    ∑ y ∈ e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 2 / 2 = 60 ∧
      ∑ y ∈ e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 4 / 4 = 36 ∧
      ∑ y ∈ e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 6 / 8 = 30 ∧
      ∑ y ∈ e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 8 / 16 = 39 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [row_sum (fun v => ((v : ℚ) / 4) ^ 2 / 2) hx]; norm_num
  · rw [row_sum (fun v => ((v : ℚ) / 4) ^ 4 / 4) hx]; norm_num
  · rw [row_sum (fun v => ((v : ℚ) / 4) ^ 6 / 8) hx]; norm_num
  · rw [row_sum (fun v => ((v : ℚ) / 4) ^ 8 / 16) hx]; norm_num

/-- **The degree-eight moment differs between directions**: along a root it is `39` (`moments_along_a_root`), along the
first axis `57/2` (`RH.GluedGenus.e8_moment_eight_e1_vendored`). Through degree six the root-direction moments `60, 36, 30`
are the sphere's, the 7-design. -/
theorem eighth_differs {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) :
    ∑ y ∈ e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 8 / 16 ≠ ∑ y ∈ e8Roots, (y ⬝ᵥ Pi.single 0 1) ^ 8 := by
  rw [(moments_along_a_root hx).2.2.2, e8_moment_eight_e1_vendored]
  norm_num

/-! ## The colour split -/

/-- The colour-neutral roots: `x₀ = x₁ = x₂`. -/
def neutral : Finset (Fin 8 → ℤ) := e8RootsDbl.filter fun x => x 0 = x 1 ∧ x 1 = x 2

/-- The six colour roots `eᵢ − eⱼ`, `i ≠ j < 3`. -/
def colourA2 : Finset (Fin 8 → ℤ) :=
  e8RootsDbl.filter fun x => x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 0 + x 1 + x 2 = 0

/-- The coloured matter roots: neither neutral nor colour roots. -/
def matter : Finset (Fin 8 → ℤ) :=
  e8RootsDbl.filter fun x => ¬ (x 0 = x 1 ∧ x 1 = x 2) ∧ ¬ (x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 0 + x 1 + x 2 = 0)

/-- The colour simple roots `e₀ − e₁`, `e₁ − e₂` in doubled coordinates. -/
def a2a : Fin 8 → ℤ := ![2, -2, 0, 0, 0, 0, 0, 0]
def a2b : Fin 8 → ℤ := ![0, 2, -2, 0, 0, 0, 0, 0]

/-- **The neutral roots are exactly the roots orthogonal to the colour `A₂`**: the `C₃`-fixed roots and the `E₆` roots are
one set. -/
theorem neutral_iff_orth (x : Fin 8 → ℤ) :
    x ∈ neutral ↔ x ∈ e8RootsDbl ∧ ∑ i, x i * a2a i = 0 ∧ ∑ i, x i * a2b i = 0 := by
  simp only [neutral, mem_filter, Fin.sum_univ_eight, a2a, a2b]
  simp
  intro _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩

end RH.ThesisCh8
