import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins2
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 9 (September text) §9.5.10b: the four forces as four step sizes on one graph, and the composite Hecke steps

Work list `dag/plans/2026-12-31_thesis_ch9_lean_todo.md`, §9.5.10b. Every matrix is the tree's level-167 Hecke matrix in Sage's
ordering: `B₂ = RH.Thesis.Framework.Brandt.B167`, `B₃ = B3_167`, `B₄ = B4_167`, `B₅ = B5_167`, `B₇ = B7_167`,
`B₁₄ = B14_167 = B₂B₇`, `B₁₅ = B15_167 = B₃B₅` (`ThesisCh4/FrameworkJoins2`, Tom's `HeckeMultiplicativity167`, with
`t14_eq_t2_mul_t7`, `t15_eq_t3_mul_t5`, `t2_sq_eq_t4_plus_two`). The composite steps of the chapter are built from them by
Hecke multiplicativity, `T₁₂ = T₄T₃`, `T₂₈ = T₄T₇`, `T₆₀ = T₁₂T₅`, `T₂₁₀ = T₁₄T₁₅` (coprime indices), and each literal below is
proved equal to its product (`t12_eq`, `t28_eq`, `t60_eq`, `t210_eq`).

**What is proved.**
* `composite_traces`, `composite_degrees`: traces `30, 72, 172, 560` and row sums `28, 56, 168, 576` of `T₁₂, T₂₈, T₆₀, T₂₁₀`.
  The row sum of `T_n` is the photon's value `σ₁(n)` (the constant vector is the Eisenstein mode at every `n`), which is why the
  degrees are divisor sums: `σ₁(28) = 7·8`, `σ₁(60) = 7·4·6`, `σ₁(210) = 3·4·6·8 = 24²`.
* `shells_from_zero`: the coordination shells from class 0 of `T₂, T₃, T₅, T₇` are `[1, 2, 4, 5, 2]`, `[2, 5, 6, 1]`,
  `[2, 4, 7, 1]`, `[3, 9, 2]`, and of `T₁₂, T₁₄, T₁₅, T₂₈, T₆₀` are `[12, 2]`, `[7, 7]`, `[6, 8]`, `[11, 3]`, `[14]`.
* `diameters`: the graph diameters of `T₂, T₃, T₅, T₇` are `5, 5, 4, 3`; of `T₁₂, T₁₄, T₁₅, T₂₈` are `2`; `T₆₀`, `T₂₁₀` have
  every entry positive (`t60_pos`, `t210_pos`), diameter 1.
* **Corrections to the chapter.** The chapter gives diameter 4 for `T₃` and "3–4" for `T₅`: 4 is the eccentricity of class 0
  for `T₃`; the diameter is 5 (`diameters`). "EM + gravity reaches all 15 nodes in 2 steps; pairs without gravity need 3" is not
  so: every pair of `T₂, T₃, T₅, T₇` used together needs 3 steps and none 2 (`pairs_need_three`).
* `t28_golden`: on the golden plane `T₂₈ = 1 + 2T₂`, and `t28_sq_golden`: `T₂₈² = 5` there. So the golden (orbit-a)
  eigenvalues of `T₂₈` are exactly `±√5` — `1 + 2λ` at `λ = (−1 ± √5)/2`. The chapter's further values `5.854`, `0.854` are
  the cross products `(−φ)(−2 − φ)` and `φ⁻¹(−2 + φ⁻¹)`, which pair the `T₄` eigenvalue of one golden vector with the `T₇`
  eigenvalue of the other; they are not eigenvalues. (The chapter's table lists `±5.85` among them; its "≤ 0.105 survival" is
  really `√5/56 < 0.04`.)
* `t4_golden_swap`: `T₄ = −1 − T₂` on the golden plane, i.e. `T₄(−φ) = φ⁻¹` and `T₄(φ⁻¹) = −φ`: `T₄` is the Galois swap there
  (the tree's `golden_composites`).
* `shed_counts`: on the classes `{0, 11, 12}` ("the shed") the entries of `T₂, T₃, T₅, T₇` inside the shed, self-loops
  included, sum to `3, 1, 2, 13`, and from the shed to the other twelve classes to `6, 11, 16, 11`. The chapter's
  "6 intra-shed edges under `T₇`, 2 under `T₂`, 1 under `T₃/T₅`; 7–8 outward for strong and weak" does not reproduce on the
  tree's matrices; the reading "gravity binds the shed" survives only as `T₇` having by far the largest weight inside it.

**Why things are.** The graphs are one set of 15 supersingular classes with different step lengths: `T_q` is the
`(q + 1)`-regular graph of `q`-isogenies. A larger step reaches further (diameters 5, 5, 4, 3), and the composite steps, whose
degrees `σ₁(n)` outgrow Deligne's bound on the cusp values, become complete graphs (`T₆₀`, `T₂₁₀`). On the golden plane every
step is `a + bT₂` with `T₂² + T₂ − 1 = 0`, so `T₂₈ = T₄T₇ = (−1 − T₂)(−2 + T₂) = 1 + 2T₂`, whose square is `5`: the
discriminant of the golden field.

**Triviality check.** Every statement is a computation on the tree's matrices (products proved equal to the literals by
the kernel); the shells and diameters are computed by breadth-first search on the nonzero pattern.
-/

set_option autoImplicit false

attribute [local instance 2000] Int.decLt Int.decLe Int.decEq

namespace RH.ThesisCh9Sept.Graphs

open Matrix RH.Thesis.Framework.Brandt

/-! ## The composite steps -/

/-- `T₁₂(167) = T₄T₃`. -/
def T12 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,2,4,2,2,2,2,2,2,2,0,2,2,4;
     0,3,0,0,3,2,3,2,2,2,3,1,2,3,2;
     1,0,3,3,1,3,1,3,3,1,2,0,1,3,3;
     2,0,3,2,1,4,1,3,3,2,2,0,3,1,1;
     1,3,1,1,4,1,2,1,2,3,2,1,3,2,1;
     1,2,3,4,1,2,1,2,2,2,1,0,3,2,2;
     1,3,1,1,2,1,4,2,1,3,2,1,3,2,1;
     1,2,3,3,1,2,2,2,1,2,2,1,3,1,2;
     1,2,3,3,2,2,1,1,2,2,2,1,3,1,2;
     1,2,1,2,3,2,3,2,2,1,1,1,1,3,3;
     1,3,2,2,2,1,2,2,2,1,2,1,2,2,3;
     0,3,0,0,3,0,3,3,3,3,3,1,0,3,3;
     1,2,1,3,3,3,3,3,3,1,2,0,0,2,1;
     1,3,3,1,2,2,2,1,1,3,2,1,2,2,2;
     2,2,3,1,1,2,1,2,2,3,3,1,1,2,2]

/-- `T₂₈(167) = T₄T₇`, the step at the FCC's empty shell `d² = 28`. -/
def T28 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,4,0,2,2,2,4,4,10,8,0,12,4,4;
     0,2,3,2,2,5,2,3,3,7,4,2,11,4,6;
     2,3,9,2,4,1,4,1,1,5,7,1,11,3,2;
     0,2,2,4,4,5,4,4,4,3,3,2,6,5,8;
     1,2,4,4,6,3,5,4,6,2,6,0,2,6,5;
     1,5,1,5,3,6,3,6,6,7,4,1,0,4,4;
     1,2,4,4,5,3,6,6,4,2,6,0,2,6,5;
     2,3,1,4,4,6,6,6,7,2,3,1,0,6,5;
     2,3,1,4,6,6,4,7,6,2,3,1,0,6,5;
     5,7,5,3,2,7,2,2,2,5,1,5,7,0,3;
     4,4,7,3,6,4,6,3,3,1,5,1,3,4,2;
     0,6,3,6,0,3,0,3,3,15,3,2,9,0,3;
     6,11,11,6,2,0,2,0,0,7,3,3,5,0,0;
     2,4,3,5,6,4,6,6,6,0,4,0,0,6,4;
     2,6,2,8,5,4,5,5,5,3,2,1,0,4,4]

/-- `T₆₀(167) = T₁₂T₅`, the step at the empty shell `d² = 60`. -/
def T60 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![4,8,16,20,10,12,10,10,10,12,12,4,16,8,16;
     4,18,8,4,16,10,16,9,9,16,14,6,14,14,10;
     8,8,18,18,7,16,7,13,13,12,10,2,18,8,10;
     10,4,18,12,6,18,6,16,16,12,14,2,10,12,12;
     5,16,7,6,14,8,16,13,12,13,14,6,9,15,14;
     6,10,16,18,8,12,8,14,14,8,10,2,12,14,16;
     5,16,7,6,16,8,14,12,13,13,14,6,9,15,14;
     5,9,13,16,13,14,12,12,13,10,11,3,9,13,15;
     5,9,13,16,12,14,13,13,12,10,11,3,9,13,15;
     6,16,12,12,13,8,13,10,10,12,12,6,16,10,12;
     6,14,10,14,14,10,14,11,11,12,8,4,14,14,12;
     6,18,6,6,18,6,18,9,9,18,12,6,18,12,6;
     8,14,18,10,9,12,9,9,9,16,14,6,12,10,12;
     4,14,8,12,15,14,15,13,13,10,14,4,10,12,10;
     8,10,10,12,14,16,14,15,15,12,12,2,12,10,6]

/-- `T₂₁₀(167) = T₁₄T₁₅ = T₂T₃T₅T₇`, all four forces composed. -/
def T210 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![12,44,52,52,46,56,46,26,26,44,56,20,32,24,40;
     22,42,48,42,44,46,44,35,35,48,42,16,38,34,40;
     26,48,50,36,35,32,35,41,41,44,40,16,48,40,44;
     26,42,36,42,42,42,42,46,46,40,38,12,44,46,32;
     23,44,35,42,42,38,44,49,50,35,36,10,45,45,38;
     28,46,32,42,38,26,38,54,54,34,28,10,52,52,42;
     23,44,35,42,44,38,42,50,49,35,36,10,45,45,38;
     13,35,41,46,49,54,50,36,39,42,45,13,29,39,45;
     13,35,41,46,50,54,49,39,36,42,45,13,29,39,45;
     22,48,44,40,35,34,35,42,42,42,42,16,54,38,42;
     28,42,40,38,36,28,36,45,45,42,30,12,48,60,46;
     30,48,48,36,30,30,30,39,39,48,36,18,48,54,42;
     16,38,48,44,45,52,45,29,29,54,48,16,54,26,32;
     12,34,40,46,45,52,45,39,39,38,60,18,26,36,46;
     20,40,44,32,38,42,38,45,45,42,46,14,32,46,52]

theorem t12_eq : T12 = B4_167 * B3_167 := by decide +kernel
theorem t28_eq : T28 = B4_167 * B7_167 := by decide +kernel
theorem t60_eq : T60 = T12 * B5_167 := by decide +kernel
theorem t210_eq : T210 = B14_167 * B15_167 := by decide +kernel

/-- `T₂₁₀ = T₂T₃T₅T₇`, from the tree's `T₁₄ = T₂T₇`, `T₁₅ = T₃T₅`. -/
theorem t210_four_forces : T210 = B167 * B7_167 * (B3_167 * B5_167) := by
  rw [t210_eq, t14_eq_t2_mul_t7, t15_eq_t3_mul_t5]

/-- **The composite traces** `tr T₁₂ = 30`, `tr T₁₄ = tr T₁₅ = 22`, `tr T₂₈ = 72`, `tr T₆₀ = 172`, `tr T₂₁₀ = 560`. -/
theorem composite_traces :
    T12.trace = 30 ∧ B14_167.trace = 22 ∧ B15_167.trace = 22 ∧ T28.trace = 72 ∧ T60.trace = 172 ∧ T210.trace = 560 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The composite degrees are the photon's values `σ₁(n)`**: row sums `28, 24, 24, 56, 168, 576`. -/
theorem composite_degrees :
    T12 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 28) ∧ B14_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 24) ∧
      B15_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 24) ∧ T28 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 56) ∧
      T60 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 168) ∧ T210 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 576) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The degrees are the divisor sums, and `σ₁` is multiplicative: `σ₁(210) = 3·4·6·8 = 24²`. -/
theorem degrees_are_sigma :
    ArithmeticFunction.sigma 1 12 = 28 ∧ ArithmeticFunction.sigma 1 28 = 56 ∧ ArithmeticFunction.sigma 1 60 = 168 ∧
      ArithmeticFunction.sigma 1 210 = 576 ∧ (3 * 4 * 6 * 8 : ℕ) = 24 ^ 2 ∧ (3 * 8) * (4 * 6) = (24 * 24 : ℕ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **`T₆₀` and `T₂₁₀` connect every pair of classes in one step.** -/
theorem t60_pos_count : (Finset.univ.filter fun ij : Fin 15 × Fin 15 => T60 ij.1 ij.2 ≤ 0).card = 0 := by
  decide +kernel

theorem t60_pos (i j : Fin 15) : 0 < T60 i j := by
  have h := t60_pos_count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact lt_of_not_ge (h (Finset.mem_univ (i, j)))
theorem t210_pos_count : (Finset.univ.filter fun ij : Fin 15 × Fin 15 => T210 ij.1 ij.2 ≤ 0).card = 0 := by
  decide +kernel

theorem t210_pos (i j : Fin 15) : 0 < T210 i j := by
  have h := t210_pos_count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact lt_of_not_ge (h (Finset.mem_univ (i, j)))

/-- `576 − 560 = 16` and `168/56 = 3`: degree minus trace of `T₂₁₀`, degree ratio of `T₆₀` to `T₂₈`. -/
theorem degree_arith : (576 : ℕ) - 560 = 16 ∧ (168 : ℕ) = 3 * 56 := by decide

/-! ## Breadth-first search -/

/-- One step out from a set of classes along the nonzero entries of `A`. -/
def grow (A : Matrix (Fin 15) (Fin 15) ℤ) (X : Finset (Fin 15)) : Finset (Fin 15) :=
  X ∪ Finset.univ.filter (fun j => ∃ i ∈ X, 0 < A i j)

/-- The classes within `k` steps of `s`. -/
def ball (A : Matrix (Fin 15) (Fin 15) ℤ) (s : Fin 15) : ℕ → Finset (Fin 15)
  | 0 => {s}
  | k + 1 => grow A (ball A s k)

/-- The sizes of the shells at distance `1, …, n` from `s`. -/
def shells (A : Matrix (Fin 15) (Fin 15) ℤ) (s : Fin 15) (n : ℕ) : List ℕ :=
  (List.range n).map fun k => (ball A s (k + 1)).card - (ball A s k).card

/-- Every class is within `k` steps of every class. -/
def Within (A : Matrix (Fin 15) (Fin 15) ℤ) (k : ℕ) : Prop := ∀ s, ball A s k = Finset.univ

instance (A : Matrix (Fin 15) (Fin 15) ℤ) (k : ℕ) : Decidable (Within A k) := by unfold Within; infer_instance

/-- **The coordination shells from class 0.** -/
theorem shells_from_zero :
    shells B167 0 5 = [1, 2, 4, 5, 2] ∧ shells B3_167 0 4 = [2, 5, 6, 1] ∧ shells B5_167 0 4 = [2, 4, 7, 1] ∧
      shells B7_167 0 3 = [3, 9, 2] ∧ shells T12 0 2 = [12, 2] ∧ shells B14_167 0 2 = [7, 7] ∧
      shells B15_167 0 2 = [6, 8] ∧ shells T28 0 2 = [11, 3] ∧ shells T60 0 1 = [14] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The diameters** of `T₂, T₃, T₅, T₇`: `5, 5, 4, 3` (the chapter: 5, 4, "3–4", "2–3"). -/
theorem diameters :
    (Within B167 5 ∧ ¬ Within B167 4) ∧ (Within B3_167 5 ∧ ¬ Within B3_167 4) ∧
      (Within B5_167 4 ∧ ¬ Within B5_167 3) ∧ (Within B7_167 3 ∧ ¬ Within B7_167 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

/-- **The composite steps have diameter 2**: `T₁₂, T₁₄, T₁₅, T₂₈`. -/
theorem composite_diameters :
    (Within T12 2 ∧ ¬ Within T12 1) ∧ (Within B14_167 2 ∧ ¬ Within B14_167 1) ∧
      (Within B15_167 2 ∧ ¬ Within B15_167 1) ∧ (Within T28 2 ∧ ¬ Within T28 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

/-- **Every pair of forces used together needs three steps** (correction: the chapter says two for any pair with `T₇`). -/
theorem pairs_need_three :
    (Within (B167 + B7_167) 3 ∧ ¬ Within (B167 + B7_167) 2) ∧ ¬ Within (B167 + B3_167) 2 ∧
      ¬ Within (B167 + B5_167) 2 ∧ ¬ Within (B3_167 + B5_167) 2 ∧ ¬ Within (B3_167 + B7_167) 2 ∧
      ¬ Within (B5_167 + B7_167) 2 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **One `T₃` hop from class 0 lands at `T₂`-distance 4**; one `T₇` hop lands at `T₂`-distance 4 or 5. -/
theorem hops :
    (∀ j, 0 < B3_167 0 j ↔ j = 5 ∨ j = 10) ∧ (5 : Fin 15) ∉ ball B167 0 3 ∧ (5 : Fin 15) ∈ ball B167 0 4 ∧
      (10 : Fin 15) ∉ ball B167 0 3 ∧ (10 : Fin 15) ∈ ball B167 0 4 ∧
      (∀ j, 0 < B7_167 0 j ↔ j = 12 ∨ j = 13 ∨ j = 14) ∧ (12 : Fin 15) ∈ ball B167 0 4 ∧
      (13 : Fin 15) ∉ ball B167 0 4 ∧ (14 : Fin 15) ∉ ball B167 0 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The golden plane -/

open RH.ThesisCh4.HeckeLadder in
/-- **`T₂₈ = 1 + 2T₂` on the golden plane.** -/
theorem t28_golden : OnGolden T28 1 2 := by decide +kernel

open RH.ThesisCh4.HeckeLadder in
/-- **`T₂₈² = 5` on the golden plane**: its golden eigenvalues are `±√5`. -/
theorem t28_sq_golden : OnGolden (T28 * T28) 5 0 := by decide +kernel

open RH.ThesisCh4.HeckeLadder in
/-- **`T₄ = −1 − T₂` on the golden plane**: the Galois swap `−φ ↔ φ⁻¹` (the tree's `golden_composites`). -/
theorem t4_golden_swap : OnGolden B4_167 (-1) (-1) := golden_composites.2.1

/-- The golden eigenvalues of `T₂₈` are `1 + 2λ` with `λ² + λ − 1 = 0`, hence `(1 + 2λ)² = 5`. -/
theorem golden_sq_five {l : ℝ} (hl : l ^ 2 + l - 1 = 0) : (1 + 2 * l) ^ 2 = 5 := by linear_combination 4 * hl

/-! ## The shed -/

/-- The classes `{0, 11, 12}`. -/
def shed : Finset (Fin 15) := {0, 11, 12}

/-- Total weight of `A` from `X` into `Y`. -/
def weight (A : Matrix (Fin 15) (Fin 15) ℤ) (X Y : Finset (Fin 15)) : ℤ := ∑ i ∈ X, ∑ j ∈ Y, A i j

/-- **The shed's weights** inside (self-loops included) `3, 1, 2, 13` and outward `6, 11, 16, 11` for `T₂, T₃, T₅, T₇`. -/
theorem shed_counts :
    weight B167 shed shed = 3 ∧ weight B3_167 shed shed = 1 ∧ weight B5_167 shed shed = 2 ∧ weight B7_167 shed shed = 13 ∧
      weight B167 shed shedᶜ = 6 ∧ weight B3_167 shed shedᶜ = 11 ∧ weight B5_167 shed shedᶜ = 16 ∧
      weight B7_167 shed shedᶜ = 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end RH.ThesisCh9Sept.Graphs
