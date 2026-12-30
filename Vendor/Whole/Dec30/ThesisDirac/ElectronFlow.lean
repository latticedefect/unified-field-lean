import Vendor.Whole.Dec30.ThesisDirac.ElectronLine

/-!
# The electron's line at 197 under one step of the network's own Ricci flow, exactly

Tom, 2026-12-30: "Flow at 197 / I follow the electron's line under the Ricci flow, from your 2 October audit". Sixteenth file of the folder.

**Where it was.** Tom's `review_checks_2026-10-02/e197_ricci_charge_transport_audit.md` has the first order: the flow does not commute with the electron's projector, so the line must move; its value `−2` starts with the slope `−2/45` for the walk and `−1/9` for the counts at a fixed total; it mixes only with its companion of five. The curvatures are in chapter 4 (`04_substrate/sage/61_flow_tangent_vs_banach_tangent`).
`e197_second_order_ricci_qed_return_audit.md` has two insertions, and says that the accelerations of the real flow are not in them. `05_brandt_hamiltonian/review_checks_2026-10-04/E197_TRANSPORT_AND_CHARGED_PHASE.md`, §6, reads the slope as a phase velocity, `1/45`. New here: the whole of one step, for every size `h` between 0 and 1, and all of it in Lean.
In Lean before: `RH.RicciMirror.flow`, `family_perm`, `RH.ChemicalPotential.ollivier`; the table at 197, `RH.FillM8.c197`; `curvature_of` at 167 and `curvature3_of` for the step at 3, of which `curvature_family` is the general form; for the angle, `RH.BornFloor.satakeAngle` (`eTurn h` is `satakeAngle 2 (eVal h)`) and `Vendor/Whole/Nov17/YmGapNewer/HorizonFlip.lean`.

* **`curvature_family`**: Ollivier's curvature of a road from whole numbers, a plan, a potential and a table of distances, for every network of half steps. `k_5_8` … `k_10_3`: twelve roads at 197, `−2/3`, `−1/3`, `0`, `1/3`. Frobenius gives ten more; the roads 0 – 1 and 2 – 4 are not needed, because an odd wave is zero there.
* `oddPol`: a wave that is odd under Frobenius has six numbers; this polynomial belongs to them after a step `h`. `oddPol_flat`: before it, `(l + 2)(l⁵ − 5l³ + l² + 3l − 1)`.
* **`bent_line`**, **`electron_bends`**: the wave after the step, in closed form in `h` and its value `eVal h`. **`eVal_spec`**: `−2 − 2h/45 < eVal h < −2 − 2h/45 + h²/50`. `electron_starts`: it is the electron's line that goes there.
* **`only_electron`**, `eVal_only`: it is the only odd wave with a value between `−2.06` and `−1.9`, so `eVal` and the line do not hang on a choice. **`lines_differ`**: two different steps have two different lines.
* **`electron_slope`** `= −2/45`: the audit's number, as a derivative. **`bare_mass_grows`**: the bare mass `3 − eVal h` is more than 5. **`line_moves`**: the old line is no wave of the curved network.
* **`clock_angle`**: the zeros of `1 − lt + 2t²` for `|l| ≤ 2√2` are `1/√2` with a turn whose cosine is `l/(2√2)`. `no_clock`: above `2√2`, where light is, nothing turns. **`electron_clock_slope`** `= 1/45`, `electron_turns_more`. **`bent_electron_at_rest`**: the electron's own field on the curved network solves the one operator at rest, shrinking by `1/√2` as before. (With the spinor of the other sign the inverses, which grow by `√2`, solve it too; `rest_pencil`.)

**What it teaches.** One step of curvature raises the electron's bare mass, for every size of the step and not only at first order. What that changes at rest is how fast the electron turns and not how fast it shrinks: `1/√2` belongs to the step at 2, the turn belongs to the wave. Light has no turn to change.

**Triviality check.** That an eigenvector moves and an eigenvalue has a slope is what a perturbation does. The content is the twelve curvatures, the closed form, and that one bracket holds for all `h`.
**Put in:** Ollivier's curvature without idleness and with the distances of the starting graph; the walk, each row divided by its sum; the size `h` of the step. That `3 − l` is the electron's bare mass, with the factor 1 (`OneWilson.lean`), and that the electron is this line.
**Tested outside Lean**, twice, the second time by an independent reader with a transport solver of their own: the curvatures against chapter 4, the slopes, the bracket and the closed form against the 17 by 17 matrix. **Computed, not proved:** that `oddPol` is, up to a factor, the characteristic polynomial. And the flow followed on, the curvature taken anew at every step: for all sizes tried the value stays below `−2`
and ends at `−2.076`, with a turn of `137.2°`; on the way it goes to between `−2.082` and `−2.083`, according to the size, and the wave keeps at least `0.967` of its overlap with the first one.

What is not here: the flow after the first step in Lean; the counts at a fixed total, with the slope `−1/9`; the levels 263 and 349.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.FillM8 RH.RicciMirror RH.ChemicalPotential
open YangMills (Walk HalfStepFamily)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Ollivier's curvature of any network of half steps, from whole numbers -/

section Curvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- Two different places with a road between them. -/
def nearF (i j : ι) : Prop := i ≠ j ∧ (0 < F.count i j ∨ 0 < F.count j i)

instance : ∀ i j, Decidable (nearF F i j) := fun i j => by unfold nearF; infer_instance

theorem adj_nearF (i j : ι) : (graph F.walk.P).Adj i j ↔ nearF F i j := by
  have h : ∀ i j, 0 < F.walk.P i j ↔ 0 < F.count i j := fun i j => by
    show 0 < (F.count i j : ℝ) / ((F.q : ℝ) + 1) ↔ _
    constructor
    · intro h; by_contra h0
      rw [Nat.le_zero.1 (not_lt.1 h0), Nat.cast_zero, zero_div] at h; exact lt_irrefl _ h
    · intro h; have : (0 : ℝ) < F.count i j := by exact_mod_cast h
      positivity
  rw [graph, SimpleGraph.fromRel_adj, h, h, nearF]

/-- A table that falls along some road from every place is not less than the number of steps. -/
theorem way_within {D : ι → ι → ℕ} (hD : ∀ i j, i ≠ j → ∃ k, nearF F i k ∧ D k j < D i j) (i j : ι) : ∃ p : (graph F.walk.P).Walk i j, p.length ≤ D i j := by
  generalize hm : D i j = m
  induction m using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    by_cases hij : i = j
    · subst hij; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · obtain ⟨k, hk, hlt⟩ := hD i j hij
      obtain ⟨p, hp⟩ := ih (D k j) (hm ▸ hlt) k rfl
      refine ⟨SimpleGraph.Walk.cons ((adj_nearF F i k).2 hk) p, ?_⟩
      rw [SimpleGraph.Walk.length_cons]; omega

/-- **Ollivier's curvature of a road, from a plan and a potential in whole numbers**, for every network of half steps. -/
theorem curvature_family {D : ι → ι → ℕ} (hD : ∀ i j, i ≠ j → ∃ k, nearF F i k ∧ D k j < D i j) {a b : ι} (hab : nearF F a b) (t : ι → ι → ℕ) (Φ : ι → ℤ) (k : ℤ)
    (h1 : ∀ i, ∑ j, t i j = F.count a i) (h2 : ∀ j, ∑ i, t i j = F.count b j) (hk : ((∑ i, ∑ j, t i j * D i j : ℕ) : ℤ) = k) (hΦ : ∀ i j, nearF F i j → Φ i - Φ j ≤ 1)
    (hv : ∑ i, (F.count a i : ℤ) * Φ i - ∑ j, (F.count b j : ℤ) * Φ j = k) : ollivier (hop F.walk.P) F.walk.P a b = 1 - k / ((F.q : ℝ) + 1) := by
  have q0 : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have hP : ∀ i j, F.walk.P i j = (F.count i j : ℝ) / ((F.q : ℝ) + 1) := fun i j => rfl
  have up : ∀ i j, hop F.walk.P i j ≤ D i j := fun i j => by
    obtain ⟨p, hp⟩ := way_within F hD i j
    unfold hop; exact_mod_cast (SimpleGraph.dist_le p).trans hp
  have low : ∀ i j, ((Φ i - Φ j : ℤ) : ℝ) ≤ hop F.walk.P i j := fun i j => by
    have w : ∀ {i j : ι} (p : (graph F.walk.P).Walk i j), Φ i - Φ j ≤ p.length := fun p => by
      induction p with
      | nil => simp
      | cons h p ih => rw [SimpleGraph.Walk.length_cons]; push_cast; have := hΦ _ _ ((adj_nearF F _ _).1 h); linarith
    obtain ⟨p, -⟩ := way_within F hD i j
    obtain ⟨p, hp⟩ := p.reachable.exists_walk_length_eq_dist
    have := w p
    rw [hp] at this
    unfold hop; exact_mod_cast this
  have one : hop F.walk.P a b = 1 := by
    unfold hop; rw [SimpleGraph.dist_eq_one_iff_adj.2 ((adj_nearF F a b).2 hab), Nat.cast_one]
  have hW : RH.ChemicalPotential.W1 (hop F.walk.P) (F.walk.P a) (F.walk.P b) = (k : ℝ) / ((F.q : ℝ) + 1) := by
    refine W1_of_dual (T := fun i j => (t i j : ℝ) / ((F.q : ℝ) + 1)) (f := fun i => (Φ i : ℝ)) ⟨fun i j => by positivity, fun i => ?_, fun j => ?_⟩ ?_ ?_ ?_
    · rw [← Finset.sum_div, hP, ← h1 i]; push_cast; rfl
    · rw [← Finset.sum_div, hP, ← h2 j]; push_cast; rfl
    · have e : (k : ℝ) / ((F.q : ℝ) + 1) = ∑ i, ∑ j, (t i j : ℝ) / ((F.q : ℝ) + 1) * D i j := by
        rw [← hk]; push_cast; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (up i j) (by positivity)
    · intro i j _ _
      have := low i j
      push_cast at this; exact this
    · have hv' : (k : ℝ) = ∑ i, (F.count a i : ℝ) * Φ i - ∑ j, (F.count b j : ℝ) * Φ j := by rw [← hv]; push_cast; rfl
      simp only [hP]
      rw [hv', sub_div, Finset.sum_div, Finset.sum_div]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [ollivier, if_neg hab.1, hW, one, div_one]

/-- **One step of the flow on a place with three roads.** -/
theorem flow_row {h : ℝ} (h0 : 0 < h) (h1 : h < 1) {i j₁ j₂ j₃ : ι} (hc : ∀ j, F.count i j = (if j = j₁ then 1 else 0) + (if j = j₂ then 1 else 0) + (if j = j₃ then 1 else 0)) {k₁ k₂ k₃ : ℝ}
    (e₁ : ollivier (hop F.walk.P) F.walk.P i j₁ = k₁) (e₂ : ollivier (hop F.walk.P) F.walk.P i j₂ = k₂) (e₃ : ollivier (hop F.walk.P) F.walk.P i j₃ = k₃) (f : ι → ℝ) :
    ∑ j, (flow F h h0 h1 1).P i j * f j = ((1 - h * k₁) * f j₁ + (1 - h * k₂) * f j₂ + (1 - h * k₃) * f j₃) / ((1 - h * k₁) + (1 - h * k₂) + (1 - h * k₃)) := by
  have hw : ∀ j, weight F h h0 h1 1 i j = (F.count i j : ℝ) * (1 - h * ollivier (hop F.walk.P) F.walk.P i j) := fun j => by
    rw [weight, Finset.prod_range_one]; rfl
  have three : ∀ g : ι → ℝ, ∑ j, (F.count i j : ℝ) * g j = g j₁ + g j₂ + g j₃ := fun g => by
    simp only [hc]; push_cast; simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have s : ∑ j, weight F h h0 h1 1 i j = (1 - h * k₁) + (1 - h * k₂) + (1 - h * k₃) := by
    simp only [hw]; rw [three fun j => 1 - h * ollivier (hop F.walk.P) F.walk.P i j, e₁, e₂, e₃]
  have hP := (flow_eq_weight F h0 h1 1 i).2
  simp only [hP, div_mul_eq_mul_div]
  rw [← Finset.sum_div, s]; congr 1
  simp only [hw, mul_assoc]
  rw [three fun j => (1 - h * ollivier (hop F.walk.P) F.walk.P i j) * f j, e₁, e₂, e₃]

end Curvature

/-! ## The network at 197 -/

/-- The network at 197 as a family of half steps: the tree's certified table. -/
def fam197 : HalfStepFamily (Fin 17) where
  q := 2
  count i j := (c197.B i j).toNat
  mass i := (c197.mass i : ℝ)
  mass_pos i := by exact_mod_cast good197_vendored.2.2.1 i
  ward := by decide +kernel
  balance i j := by
    have h : ∀ i j, c197.mass i * ((c197.B i j).toNat : ℤ) = c197.mass j * ((c197.B j i).toNat : ℤ) := by decide +kernel
    exact_mod_cast h i j

/-- The number of steps between two places at 197. -/
def far197 : Fin 17 → Fin 17 → ℕ := ![![0, 1, 5, 5, 4, 3, 3, 4, 2, 4, 4, 4, 4, 2, 4, 3, 3], ![1, 0, 4, 4, 3, 2, 2, 3, 1, 3, 3, 3, 3, 1, 3, 2, 2], ![5, 4, 0, 4, 1, 2, 2, 3, 3, 1, 3, 3, 1, 3, 3, 2, 2], ![5, 4, 4, 0, 4, 2, 3, 2, 3, 3, 1, 1, 3, 3, 2, 3, 2], ![4, 3, 1, 4, 0, 3, 1, 2, 2, 2, 3, 3, 2, 2, 2, 1, 3], ![3, 2, 2, 2, 3, 0, 2, 2, 1, 1, 1, 3, 2, 3, 3, 4, 3], ![3, 2, 2, 3, 1, 2, 0, 1, 1, 3, 2, 3, 3, 3, 2, 2, 4], ![4, 3, 3, 2, 2, 2, 1, 0, 2, 3, 1, 2, 4, 3, 1, 2, 3], ![2, 1, 3, 3, 2, 1, 1, 2, 0, 2, 2, 4, 3, 2, 3, 3, 3], ![4, 3, 1, 3, 2, 1, 3, 3, 2, 0, 2, 3, 1, 3, 4, 3, 2], ![4, 3, 3, 1, 3, 1, 2, 1, 2, 2, 0, 2, 3, 4, 2, 3, 3], ![4, 3, 3, 1, 3, 3, 3, 2, 4, 3, 2, 0, 2, 2, 1, 2, 1], ![4, 3, 1, 3, 2, 2, 3, 4, 3, 1, 3, 2, 0, 2, 3, 3, 1], ![2, 1, 3, 3, 2, 3, 3, 3, 2, 3, 4, 2, 2, 0, 2, 1, 1], ![4, 3, 3, 2, 2, 3, 2, 1, 3, 4, 2, 1, 3, 2, 0, 1, 2], ![3, 2, 2, 3, 1, 4, 2, 2, 3, 3, 3, 2, 3, 1, 1, 0, 2], ![3, 2, 2, 2, 3, 3, 4, 3, 3, 2, 3, 1, 1, 1, 2, 2, 0]]

theorem far197_falls : ∀ i j, i ≠ j → ∃ k, nearF fam197 i k ∧ far197 k j < far197 i j := by decide +kernel

theorem k_5_8 : ollivier (hop fam197.walk.P) fam197.walk.P 5 8 = -(1 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 8 ∧ j = 1) ∨ (i = 9 ∧ j = 5) ∨ (i = 10 ∧ j = 6) then 1 else 0) ![1, 0, 2, 3, 1, 1, 0, 1, 1, 2, 2, 3, 3, 1, 2, 2, 2] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_5_9 : ollivier (hop fam197.walk.P) fam197.walk.P 5 9 = -(2 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 8 ∧ j = 2) ∨ (i = 9 ∧ j = 12) ∨ (i = 10 ∧ j = 5) then 1 else 0) ![4, 3, 0, 3, 1, 2, 2, 3, 3, 1, 3, 2, 0, 2, 3, 2, 1] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_5_10 : ollivier (hop fam197.walk.P) fam197.walk.P 5 10 = -(1 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 8 ∧ j = 7) ∨ (i = 9 ∧ j = 5) ∨ (i = 10 ∧ j = 3) then 1 else 0) ![4, 3, 3, 0, 2, 1, 1, 0, 2, 2, 1, 1, 3, 3, 1, 2, 2] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_6_4 : ollivier (hop fam197.walk.P) fam197.walk.P 6 4 = -(1 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 4 ∧ j = 2) ∨ (i = 7 ∧ j = 15) ∨ (i = 8 ∧ j = 6) then 1 else 0) ![3, 2, 0, 3, 1, 2, 1, 2, 2, 1, 3, 2, 1, 1, 1, 0, 2] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_6_7 : ollivier (hop fam197.walk.P) fam197.walk.P 6 7 = -(1 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 4 ∧ j = 6) ∨ (i = 7 ∧ j = 14) ∨ (i = 8 ∧ j = 10) then 1 else 0) ![4, 3, 3, 1, 2, 1, 1, 1, 2, 2, 0, 1, 3, 2, 0, 1, 2] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_6_8 : ollivier (hop fam197.walk.P) fam197.walk.P 6 8 = -(1 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 4 ∧ j = 6) ∨ (i = 7 ∧ j = 5) ∨ (i = 8 ∧ j = 1) then 1 else 0) ![1, 0, 2, 2, 2, 0, 1, 2, 1, 1, 1, 3, 2, 1, 3, 2, 2] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_7_10 : ollivier (hop fam197.walk.P) fam197.walk.P 7 10 = -(1 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 6 ∧ j = 5) ∨ (i = 10 ∧ j = 3) ∨ (i = 14 ∧ j = 7) then 1 else 0) ![3, 2, 2, 0, 3, 0, 2, 1, 1, 1, 1, 1, 2, 3, 2, 3, 2] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_7_14 : ollivier (hop fam197.walk.P) fam197.walk.P 7 14 = -(1 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 6 ∧ j = 7) ∨ (i = 10 ∧ j = 11) ∨ (i = 14 ∧ j = 15) then 1 else 0) ![3, 2, 2, 1, 1, 3, 2, 1, 3, 3, 2, 0, 2, 1, 1, 0, 1] 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_8_1 : ollivier (hop fam197.walk.P) fam197.walk.P 8 1 = -(2 / 3) := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 1 ∧ j = 0) ∨ (i = 5 ∧ j = 8) ∨ (i = 6 ∧ j = 13) then 1 else 0) ![0, 1, 3, 3, 2, 3, 3, 3, 2, 3, 4, 2, 2, 0, 2, 1, 1] 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_9_2 : ollivier (hop fam197.walk.P) fam197.walk.P 9 2 = 1 / 3 := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 2 ∧ j = 4) ∨ (i = 5 ∧ j = 9) ∨ (i = 12 ∧ j = 12) then 1 else 0) ![4, 3, 1, 3, 0, 1, 1, 2, 2, 0, 2, 2, 0, 2, 2, 1, 1] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_9_12 : ollivier (hop fam197.walk.P) fam197.walk.P 9 12 = 1 / 3 := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 2 ∧ j = 2) ∨ (i = 5 ∧ j = 9) ∨ (i = 12 ∧ j = 16) then 1 else 0) ![3, 2, 0, 2, 1, 1, 2, 3, 2, 0, 2, 1, 1, 1, 2, 2, 0] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

theorem k_10_3 : ollivier (hop fam197.walk.P) fam197.walk.P 10 3 = 0 := by
  rw [curvature_family fam197 far197_falls (by decide) (fun i j => if (i = 3 ∧ j = 3) ∨ (i = 5 ∧ j = 10) ∨ (i = 7 ∧ j = 11) then 1 else 0) ![4, 3, 3, 0, 3, 2, 3, 2, 3, 3, 1, 0, 2, 2, 1, 2, 1] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; norm_num [fam197]

/-- Frobenius at 197: it leaves five places and exchanges six pairs. -/
def frob197 : Equiv.Perm (Fin 17) := Function.Involutive.toPerm c197.fr good197_vendored.2.2.2.2.2.2.1

theorem frob197_count (i j : Fin 17) : fam197.count (frob197 i) (frob197 j) = fam197.count i j := by
  have : ∀ i j, (c197.B (c197.fr i) (c197.fr j)).toNat = (c197.B i j).toNat := by decide +kernel
  exact this i j

/-! ## The electron's line after one step of the flow -/

/-- The polynomial of the six numbers that a wave odd under Frobenius has after a step `h` (computed, not proved here: `2187(1 + 4h/9)²(1 + 2h/9)` times the characteristic one). At `h = 0` it is `(l + 2)(l⁵ − 5l³ + l² + 3l − 1)`: the electron's line and its companion of five. -/
def oddPol (h l : ℝ) : ℝ := ((-4374) + (-5832) * h ^ 1 + (-3159) * h ^ 2 + (-810) * h ^ 3 + (-81) * h ^ 4) + ((10935) + (9477) * h ^ 1 + (2106) * h ^ 2 + (-162) * h ^ 3 + (-72) * h ^ 4) * l ^ 1 + ((10935) + (19926) * h ^ 1 + (13284) * h ^ 2 + (3798) * h ^ 3 + (390) * h ^ 4) * l ^ 2 + ((-19683) + (-18954) * h ^ 1 + (-5508) * h ^ 2 + (-276) * h ^ 3 + (62) * h ^ 4) * l ^ 3 + ((-10935) + (-14337) * h ^ 1 + (-7182) * h ^ 2 + (-1602) * h ^ 3 + (-128) * h ^ 4) * l ^ 4 + ((4374) + (4131) * h ^ 1 + (918) * h ^ 2 + (-96) * h ^ 3 + (-32) * h ^ 4) * l ^ 5 + ((2187) + (2430) * h ^ 1 + (864) * h ^ 2 + (96) * h ^ 3) * l ^ 6

theorem oddPol_flat (l : ℝ) : oddPol 0 l = 2187 * ((l + 2) * (l ^ 5 - 5 * l ^ 3 + l ^ 2 + 3 * l - 1)) := by unfold oddPol; ring

/-- The wave on the place 5 after a step `h`, if its value is `l`; and on the places 6 to 10. -/
def b5 (h l : ℝ) : ℝ := ((1 + 4 * h / 9) * l ^ 2 - (1 + h / 3)) * ((1 + 2 * h / 9) * l * (l + 1) - (1 + h / 3)) - (1 + 4 * h / 9) * l * ((1 + 2 * h / 9) * l)
def b6 (h l : ℝ) : ℝ := (1 + h / 3) * ((1 + 2 * h / 9) * l * (l + 1) - (1 + h / 3) + (1 + 4 * h / 9) * l)
def b7 (h l : ℝ) : ℝ := (1 + h / 3) * ((1 + 4 * h / 9) * l ^ 2 - (1 + h / 3) + (1 + 2 * h / 9) * l)
def b8 (h l : ℝ) : ℝ := l * b6 h l - b7 h l
def b9 (h l : ℝ) : ℝ := (1 + 2 * h / 3) * b5 h l / (l + (1 - h / 3))
def b10 (h l : ℝ) : ℝ := (l + 1) * b7 h l - b6 h l

/-- The wave on the seventeen places: odd under Frobenius, zero on the five that it leaves. -/
def eBent (h l : ℝ) : Fin 17 → ℝ := ![0, 0, 0, 0, 0, b5 h l, b6 h l, b7 h l, b8 h l, b9 h l, b10 h l, -b10 h l, -b9 h l, -b8 h l, -b7 h l, -b6 h l, -b5 h l]

theorem eBent_odd (h l : ℝ) (i : Fin 17) : eBent h l (frob197 i) = -eBent h l i := by
  show eBent h l (c197.fr i) = _
  fin_cases i <;> simp [eBent, c197]

/-- Before the flow it is the electron's wave. -/
theorem eBent_flat (i : Fin 17) : eBent 0 (-2) i = eWave i := by
  fin_cases i <;> norm_num [eBent, b5, b6, b7, b8, b9, b10, eWave]

/-- What a walk that Frobenius keeps does to an odd wave is odd. -/
theorem odd_row {w : Walk (Fin 17)} (hP : ∀ i j, w.P (frob197 i) (frob197 j) = w.P i j) {f : Fin 17 → ℝ} (hf : ∀ i, f (frob197 i) = -f i) (i : Fin 17) :
    ∑ j, w.P (frob197 i) j * f j = -∑ j, w.P i j * f j := by
  rw [← Equiv.sum_comp frob197, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hP, hf]; ring

variable {h : ℝ} (h0 : 0 < h) (h1 : h < 1)

/-- **The electron's line after one step of the flow, exactly.** If `l` is a zero of the polynomial of six, the network at 197 after a step `h` multiplies `eBent h l` by `l`. -/
theorem bent_line {l : ℝ} (hl : l < 0) (hc : l + (1 - h / 3) ≠ 0) (hp : oddPol h l = 0) (i : Fin 17) : 3 * ∑ j, (flow fam197 h h0 h1 1).P i j * eBent h l j = l * eBent h l i := by
  have hP : ∀ i j, (flow fam197 h h0 h1 1).P (frob197 i) (frob197 j) = (flow fam197 h h0 h1 1).P i j := fun i j => (family_perm fam197 frob197 frob197_count h0 h1 1 i j).1
  have od := odd_row hP (eBent_odd h l)
  have d5 : (1 + 4 * h / 9) ≠ 0 := by positivity
  have d10 : (1 + 2 * h / 9) ≠ 0 := by positivity
  have l0 : l ≠ 0 := hl.ne
  have v1 : eBent h l 1 = 0 := rfl
  have v2 : eBent h l 2 = 0 := rfl
  have v3 : eBent h l 3 = 0 := rfl
  have v4 : eBent h l 4 = 0 := rfl
  have v5 : eBent h l 5 = b5 h l := rfl
  have v6 : eBent h l 6 = b6 h l := rfl
  have v7 : eBent h l 7 = b7 h l := rfl
  have v8 : eBent h l 8 = b8 h l := rfl
  have v9 : eBent h l 9 = b9 h l := rfl
  have v10 : eBent h l 10 = b10 h l := rfl
  have v12 : eBent h l 12 = -b9 h l := rfl
  have v14 : eBent h l 14 = -b7 h l := rfl
  have n5 : b8 h l * ((1 + 4 * h / 9) * l) = (1 + h / 3) * (b5 h l + b6 h l) := by unfold b8 b5 b6 b7; ring
  have n10 : b10 h l * ((1 + 2 * h / 9) * l) = (1 + h / 3) * (b5 h l + b7 h l) := by unfold b10 b5 b6 b7; ring
  have n9 : b9 h l * (l + (1 - h / 3)) = (1 + 2 * h / 3) * b5 h l := div_mul_cancel₀ _ hc
  have n0 : (1 + 4 * h / 9) * l * b5 h l = (1 + h / 3) * b8 h l + (1 + 2 * h / 3) * b9 h l + (1 + h / 3) * b10 h l := by
    refine mul_right_cancel₀ hc ?_
    have : ((1 + h / 3) * b8 h l + (1 + 2 * h / 3) * b9 h l + (1 + h / 3) * b10 h l) * (l + (1 - h / 3)) = ((1 + h / 3) * b8 h l + (1 + h / 3) * b10 h l) * (l + (1 - h / 3)) + (1 + 2 * h / 3) * ((1 + 2 * h / 3) * b5 h l) := by rw [← n9]; ring
    rw [this]; unfold oddPol at hp; unfold b8 b10 b5 b6 b7; linear_combination (1 / 2187 : ℝ) * hp
  have a0 : (1 + h / 3) ≠ 0 := by positivity
  have r5 : 3 * ∑ j, (flow fam197 h h0 h1 1).P 5 j * eBent h l j = l * eBent h l 5 := by
    rw [flow_row fam197 h0 h1 (j₁ := 8) (j₂ := 9) (j₃ := 10) (by decide +kernel) k_5_8 k_5_9 k_5_10, v5, v8, v9, v10, show (1 - h * -(1 / 3)) + (1 - h * -(2 / 3)) + (1 - h * -(1 / 3)) = 3 * (1 + 4 * h / 9) by ring, ← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination -3 * n0
  have r6 : 3 * ∑ j, (flow fam197 h h0 h1 1).P 6 j * eBent h l j = l * eBent h l 6 := by
    rw [flow_row fam197 h0 h1 (j₁ := 4) (j₂ := 7) (j₃ := 8) (by decide +kernel) k_6_4 k_6_7 k_6_8, v4, v6, v7, v8, show (1 - h * -(1 / 3)) + (1 - h * -(1 / 3)) + (1 - h * -(1 / 3)) = 3 * (1 + h / 3) by ring, ← mul_div_assoc, div_eq_iff (by positivity), b8]
    ring
  have r7 : 3 * ∑ j, (flow fam197 h h0 h1 1).P 7 j * eBent h l j = l * eBent h l 7 := by
    rw [flow_row fam197 h0 h1 (j₁ := 6) (j₂ := 10) (j₃ := 14) (by decide +kernel) ((ollivier_symm (hop_symm _) _ _ _).trans k_6_7) k_7_10 k_7_14, v6, v7, v10, v14,
      show (1 - h * -(1 / 3)) + (1 - h * -(1 / 3)) + (1 - h * -(1 / 3)) = 3 * (1 + h / 3) by ring, ← mul_div_assoc, div_eq_iff (by positivity), b10]
    ring
  have r8 : 3 * ∑ j, (flow fam197 h h0 h1 1).P 8 j * eBent h l j = l * eBent h l 8 := by
    rw [flow_row fam197 h0 h1 (j₁ := 1) (j₂ := 5) (j₃ := 6) (by decide +kernel) k_8_1 ((ollivier_symm (hop_symm _) _ _ _).trans k_5_8) ((ollivier_symm (hop_symm _) _ _ _).trans k_6_8), v1, v5, v6, v8,
      show (1 - h * -(2 / 3)) + (1 - h * -(1 / 3)) + (1 - h * -(1 / 3)) = 3 * (1 + 4 * h / 9) by ring, ← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination -3 * n5
  have r9 : 3 * ∑ j, (flow fam197 h h0 h1 1).P 9 j * eBent h l j = l * eBent h l 9 := by
    rw [flow_row fam197 h0 h1 (j₁ := 2) (j₂ := 5) (j₃ := 12) (by decide +kernel) k_9_2 ((ollivier_symm (hop_symm _) _ _ _).trans k_5_9) k_9_12, v2, v5, v9, v12,
      show (1 - h * (1 / 3)) + (1 - h * -(2 / 3)) + (1 - h * (1 / 3)) = 3 by ring, mul_div_cancel₀ _ (by norm_num)]
    linear_combination -1 * n9
  have r10 : 3 * ∑ j, (flow fam197 h h0 h1 1).P 10 j * eBent h l j = l * eBent h l 10 := by
    rw [flow_row fam197 h0 h1 (j₁ := 3) (j₂ := 5) (j₃ := 7) (by decide +kernel) k_10_3 ((ollivier_symm (hop_symm _) _ _ _).trans k_5_10) ((ollivier_symm (hop_symm _) _ _ _).trans k_7_10), v3, v5, v7, v10,
      show (1 - h * 0) + (1 - h * -(1 / 3)) + (1 - h * -(1 / 3)) = 3 * (1 + 2 * h / 9) by ring, ← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination -3 * n10
  -- the other places by Frobenius
  have turn : ∀ i, 3 * ∑ j, (flow fam197 h h0 h1 1).P i j * eBent h l j = l * eBent h l i → 3 * ∑ j, (flow fam197 h h0 h1 1).P (frob197 i) j * eBent h l j = l * eBent h l (frob197 i) := fun i hi => by
    rw [od, eBent_odd]; linarith
  have still : ∀ i, frob197 i = i → 3 * ∑ j, (flow fam197 h h0 h1 1).P i j * eBent h l j = l * eBent h l i := fun i hi => by
    have a := od i; have b := eBent_odd h l i
    rw [hi] at a b
    have a' : ∑ j, (flow fam197 h h0 h1 1).P i j * eBent h l j = 0 := by linarith
    have b' : eBent h l i = 0 := by linarith
    rw [a', b']; ring
  fin_cases i
  · exact still 0 (by decide +kernel)
  · exact still 1 (by decide +kernel)
  · exact still 2 (by decide +kernel)
  · exact still 3 (by decide +kernel)
  · exact still 4 (by decide +kernel)
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact turn 10 r10
  · exact turn 9 r9
  · exact turn 8 r8
  · exact turn 7 r7
  · exact turn 6 r6
  · exact turn 5 r5

include h0 h1 in
/-- **Where the electron's value goes**: for every step `h` between 0 and 1 the polynomial of six has a zero between `−2 − 2h/45` and `−2 − 2h/45 + h²/50`. -/
theorem bent_value : ∃ l, -2 - 2 * h / 45 < l ∧ l < -2 - 2 * h / 45 + h ^ 2 / 50 ∧ oddPol h l = 0 := by
  have c : ContinuousOn (oddPol h) (Set.Icc (-2 - 2 * h / 45) (-2 - 2 * h / 45 + h ^ 2 / 50)) := by unfold oddPol; fun_prop
  have pw : ∀ m n : ℕ, m ≤ n → h ^ n ≤ h ^ m := fun m n hmn => pow_le_pow_of_le_one h0.le h1.le hmn
  have lo : oddPol h (-2 - 2 * h / 45) < 0 := by
    have e : oddPol h (-2 - 2 * h / 45) = -(4833 / 25) * h ^ 2 - 38634 / 125 * h ^ 3 - 11863 / 75 * h ^ 4 - 96472 / 3375 * h ^ 5 - 942856 / 3796875 * h ^ 6 + 264208 / 6834375 * h ^ 7 + 299008 / 307546875 * h ^ 8 + 17408 / 2767921875 * h ^ 9 := by
      unfold oddPol; ring
    rw [e]
    have := pow_pos h0 2; have := pow_pos h0 3; have := pow_pos h0 4; have := pow_pos h0 5; have := pow_pos h0 6
    linarith [pw 2 7 (by norm_num), pw 2 8 (by norm_num), pw 2 9 (by norm_num)]
  have hi : 0 < oddPol h (-2 - 2 * h / 45 + h ^ 2 / 50) := by
    have e : oddPol h (-2 - 2 * h / 45 + h ^ 2 / 50) = 1269 / 50 * h ^ 2 + 29409 / 250 * h ^ 3 + 1316843 / 7500 * h ^ 4 + 7936436 / 84375 * h ^ 5 + 598799743 / 30375000 * h ^ 6 + 619513411 / 683437500 * h ^ 7 - 5980516777 / 24603750000 * h ^ 8
        - 62425908433 / 1107168750000 * h ^ 9 - 512044043 / 205031250000 * h ^ 10 + 233700677 / 379687500000 * h ^ 11 + 154192741 / 3796875000000 * h ^ 12 - 41941 / 14062500000 * h ^ 13 - 63 / 488281250 * h ^ 14 + 3 / 488281250 * h ^ 15 := by
      unfold oddPol; ring
    rw [e]
    have := pow_pos h0 2; have := pow_pos h0 3; have := pow_pos h0 4; have := pow_pos h0 5; have := pow_pos h0 6; have := pow_pos h0 7; have := pow_pos h0 11; have := pow_pos h0 12; have := pow_pos h0 15
    linarith [pw 2 8 (by norm_num), pw 2 9 (by norm_num), pw 2 10 (by norm_num), pw 2 13 (by norm_num), pw 2 14 (by norm_num)]
  obtain ⟨l, hl, e⟩ := intermediate_value_Ioo (by nlinarith) c ⟨lo, hi⟩
  exact ⟨l, hl.1, hl.2, e⟩

/-- The electron's value after one step `h` of the flow; before the flow, `−2`. -/
def eVal (h : ℝ) : ℝ := if H : 0 < h ∧ h < 1 then (bent_value H.1 H.2).choose else -2

theorem eVal_zero : eVal 0 = -2 := by rw [eVal, dif_neg (by simp)]

include h0 h1 in
theorem eVal_spec : -2 - 2 * h / 45 < eVal h ∧ eVal h < -2 - 2 * h / 45 + h ^ 2 / 50 ∧ oddPol h (eVal h) = 0 := by
  rw [eVal, dif_pos ⟨h0, h1⟩]; exact (bent_value h0 h1).choose_spec

/-- The electron's wave after one step `h` of the flow. -/
def eLine (h : ℝ) : Fin 17 → ℝ := eBent h (eVal h)

/-- Before the flow it is the electron's wave of `ElectronLine.lean`. -/
theorem eLine_zero (i : Fin 17) : eLine 0 i = eWave i := by rw [eLine, eVal_zero]; exact eBent_flat i

include h0 h1 in
theorem eLine_ne : eLine h ≠ 0 := fun hz => by
  obtain ⟨a, b, -⟩ := eVal_spec h0 h1
  have h6 : b6 h (eVal h) = 0 := congrFun hz 6
  have p : (0 : ℝ) < 1 + h / 3 := by positivity
  have h7 := (mul_eq_zero.1 h6).resolve_left p.ne'
  set l := eVal h
  have l2 : l < -2 := by nlinarith
  have l3 : -(205 / 100) < l := by linarith
  have q : l * (l + 1) < 2153 / 1000 := by nlinarith
  have m1 := mul_lt_mul_of_pos_left q (show (0 : ℝ) < 1 + 2 * h / 9 by positivity)
  have m2 := mul_lt_mul_of_pos_left l2 (show (0 : ℝ) < 1 + 4 * h / 9 by positivity)
  linarith

/-- **The electron's line after a step of the flow.** For every step `h` between 0 and 1 the network at 197 multiplies `eLine h` by `eVal h`. -/
theorem electron_bends (i : Fin 17) : 3 * ∑ j, (flow fam197 h h0 h1 1).P i j * eLine h j = eVal h * eLine h i := by
  obtain ⟨a, b, c⟩ := eVal_spec h0 h1
  have l2 : eVal h < -2 := by nlinarith
  exact bent_line h0 h1 (by linarith) (by linarith) c i

include h0 h1 in
/-- **Curvature raises the electron's bare mass**, for one step of any size `h` between 0 and 1: `3 − eVal h` is more than 5, by less than `2h/45` and more than `2h/45 − h²/50`. -/
theorem bare_mass_grows : 5 < 3 - eVal h ∧ 5 + 2 * h / 45 - h ^ 2 / 50 < 3 - eVal h ∧ 3 - eVal h < 5 + 2 * h / 45 := by
  obtain ⟨a, b, -⟩ := eVal_spec h0 h1
  refine ⟨by nlinarith, by linarith, by linarith⟩

open Filter Topology in
/-- **The slope is `−2/45`**, the number of the note of 2 October for the flow of the walk. -/
theorem electron_slope : HasDerivWithinAt eVal (-(2 / 45)) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have near : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < 1 := Ioo_mem_nhdsGT (by norm_num)
  have up : Tendsto (fun h : ℝ => -(2 / 45) + h / 50) (𝓝[>] 0) (𝓝 (-(2 / 45))) := by
    have : ContinuousAt (fun h : ℝ => -(2 / 45) + h / 50) 0 := by fun_prop
    have := this.tendsto
    simp only [zero_div, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [near] with h hh
    rw [slope_def_field, eVal_zero, sub_zero, le_div_iff₀ hh.1]
    linarith [(eVal_spec hh.1 hh.2).1]
  · filter_upwards [near] with h hh
    rw [slope_def_field, eVal_zero, sub_zero, div_le_iff₀ hh.1]
    nlinarith [(eVal_spec hh.1 hh.2).2.1]

open Filter Topology in
/-- **And it is the electron's line that goes there**: as the step gets small `eLine h` tends to the electron's wave. -/
theorem electron_starts : Tendsto eLine (𝓝[>] 0) (𝓝 fun i => (eWave i : ℝ)) := by
  have c : ContinuousAt (fun q : ℝ × ℝ => eBent q.1 q.2) (0, -2) := by
    refine continuousAt_pi.2 fun i => ?_
    have c5 : ContinuousAt (fun q : ℝ × ℝ => b5 q.1 q.2) (0, -2) := by unfold b5; fun_prop
    have c6 : ContinuousAt (fun q : ℝ × ℝ => b6 q.1 q.2) (0, -2) := by unfold b6; fun_prop
    have c7 : ContinuousAt (fun q : ℝ × ℝ => b7 q.1 q.2) (0, -2) := by unfold b7; fun_prop
    have c8 : ContinuousAt (fun q : ℝ × ℝ => b8 q.1 q.2) (0, -2) := by unfold b8; fun_prop
    have c9 : ContinuousAt (fun q : ℝ × ℝ => b9 q.1 q.2) (0, -2) := by
      unfold b9; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have c10 : ContinuousAt (fun q : ℝ × ℝ => b10 q.1 q.2) (0, -2) := by unfold b10; fun_prop
    fin_cases i
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c10.neg
    · exact c9.neg
    · exact c8.neg
    · exact c7.neg
    · exact c6.neg
    · exact c5.neg
  have v : Tendsto eVal (𝓝[>] 0) (𝓝 (-2)) := by have := electron_slope.continuousWithinAt.tendsto; rwa [eVal_zero] at this
  have q : Tendsto (fun h => (h, eVal h)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), (-2 : ℝ))) := (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds v
  have := c.tendsto.comp q
  rwa [show eBent 0 (-2) = fun i => (eWave i : ℝ) from funext eBent_flat] at this

/-- **The old line is no wave of the curved network**, after one step of any size: the electron's wave has to move. -/
theorem line_moves (l : ℝ) : ¬ ∀ i, 3 * ∑ j, (flow fam197 h h0 h1 1).P i j * (eWave j : ℝ) = l * eWave i := fun hw => by
  have r5 := hw 5; have r6 := hw 6
  rw [flow_row fam197 h0 h1 (j₁ := 8) (j₂ := 9) (j₃ := 10) (by decide +kernel) k_5_8 k_5_9 k_5_10, ← mul_div_assoc, div_eq_iff (by nlinarith)] at r5
  rw [flow_row fam197 h0 h1 (j₁ := 4) (j₂ := 7) (j₃ := 8) (by decide +kernel) k_6_4 k_6_7 k_6_8, ← mul_div_assoc, div_eq_iff (by nlinarith)] at r6
  have w4 : eWave 4 = 0 := rfl; have w5 : eWave 5 = -1 := rfl; have w6 : eWave 6 = -1 := rfl; have w7 : eWave 7 = 1 := rfl; have w8 : eWave 8 = 1 := rfl; have w9 : eWave 9 = 1 := rfl; have w10 : eWave 10 = 0 := rfl
  rw [w5, w8, w9, w10] at r5
  rw [w4, w6, w7, w8] at r6
  push_cast at r5 r6
  have l2 : (l + 2) * (3 + h) = 0 := by linear_combination r6
  have l2' : l = -2 := by
    rcases mul_eq_zero.1 l2 with h | h
    · linarith
    · linarith
  rw [l2'] at r5
  linarith

/-! ## The line stays single -/

theorem poly_slope (c0 c1 c2 c3 c4 c5 c6 l : ℝ) : HasDerivAt (fun l : ℝ => c0 + c1 * l ^ 1 + c2 * l ^ 2 + c3 * l ^ 3 + c4 * l ^ 4 + c5 * l ^ 5 + c6 * l ^ 6)
    (c1 + c2 * (2 * l) + c3 * (3 * l ^ 2) + c4 * (4 * l ^ 3) + c5 * (5 * l ^ 4) + c6 * (6 * l ^ 5)) l := by
  have p : ∀ n : ℕ, HasDerivAt (fun l : ℝ => l ^ n) (n * l ^ (n - 1)) l := fun n => hasDerivAt_pow n l
  refine ((((((((hasDerivAt_const l c0).add ((p 1).const_mul c1)).add ((p 2).const_mul c2)).add ((p 3).const_mul c3)).add ((p 4).const_mul c4)).add ((p 5).const_mul c5)).add ((p 6).const_mul c6))).congr_deriv ?_
  norm_num

/-- The small numbers that both estimates below need, for `u` between `−0.06` and `0.1`. -/
theorem small_u {u : ℝ} (a : -(6 / 100) ≤ u) (b : u ≤ 1 / 10) : u ^ 2 ≤ 1 / 100 ∧ 0 ≤ u ^ 2 ∧ -(216 / 1000000) ≤ u ^ 3 ∧ u ^ 3 ≤ 1 / 1000 ∧ u ^ 4 ≤ 1 / 10000 ∧ 0 ≤ u ^ 4 ∧ -(1 / 1000000) ≤ u ^ 5 ∧ u ^ 5 ≤ 1 / 100000 := by
  have s : u ^ 2 ≤ 1 / 100 := by nlinarith
  have s0 : 0 ≤ u ^ 2 := sq_nonneg u
  have q : u ^ 4 ≤ 1 / 10000 := by nlinarith
  have q0 : 0 ≤ u ^ 4 := by positivity
  have c : -(216 / 1000000) ≤ u ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 a) (add_nonneg s0 (sq_nonneg (u - 6 / 100)))]
  have c' : u ^ 3 ≤ 1 / 1000 := by nlinarith [mul_nonneg s0 (sub_nonneg.2 b)]
  refine ⟨s, s0, c, c', q, q0, ?_, ?_⟩
  · nlinarith [mul_nonneg q0 (sub_nonneg.2 a), mul_nonneg s0 (sub_nonneg.2 a)]
  · nlinarith [mul_nonneg q0 (sub_nonneg.2 b)]

include h0 h1 in
/-- The polynomial of six grows from `−2.06` to `−1.9`, for one step of any size. -/
theorem oddPol_grows : StrictMonoOn (oddPol h) (Set.Icc (-(206 / 100)) (-(19 / 10))) := by
  have d : ∀ l, HasDerivAt (oddPol h) _ l := fun l => poly_slope ((-4374) + (-5832) * h ^ 1 + (-3159) * h ^ 2 + (-810) * h ^ 3 + (-81) * h ^ 4) ((10935) + (9477) * h ^ 1 + (2106) * h ^ 2 + (-162) * h ^ 3 + (-72) * h ^ 4) ((10935) + (19926) * h ^ 1 + (13284) * h ^ 2 + (3798) * h ^ 3 + (390) * h ^ 4) ((-19683) + (-18954) * h ^ 1 + (-5508) * h ^ 2 + (-276) * h ^ 3 + (62) * h ^ 4) ((-10935) + (-14337) * h ^ 1 + (-7182) * h ^ 2 + (-1602) * h ^ 3 + (-128) * h ^ 4) ((4374) + (4131) * h ^ 1 + (918) * h ^ 2 + (-96) * h ^ 3 + (-32) * h ^ 4) ((2187) + (2430) * h ^ 1 + (864) * h ^ 2 + (96) * h ^ 3) l
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun l _ => (d l).continuousAt.continuousWithinAt) fun l hl => ?_
  rw [interior_Icc] at hl
  rw [(d l).deriv]
  obtain ⟨s, s0, c, c', q, q0, f, f'⟩ := small_u (u := l + 2) (by linarith [hl.1]) (by linarith [hl.2])
  have a := hl.1; have b := hl.2
  have m0 : 0 < 10935 + 83106 * (l + 2) - 321489 * (l + 2) ^ 2 + 306180 * (l + 2) ^ 3 - 109350 * (l + 2) ^ 4 + 13122 * (l + 2) ^ 5 := by linarith
  have m1 : 0 < 25029 + 84564 * (l + 2) - 383454 * (l + 2) ^ 2 + 360612 * (l + 2) ^ 3 - 125145 * (l + 2) ^ 4 + 14580 * (l + 2) ^ 5 := by linarith
  have m2 : 0 < 20250 + 15768 * (l + 2) - 148716 * (l + 2) ^ 2 + 141912 * (l + 2) ^ 3 - 47250 * (l + 2) ^ 4 + 5184 * (l + 2) ^ 5 := by linarith
  have m3 : 0 < 6486 - 4548 * (l + 2) - 19980 * (l + 2) ^ 2 + 20472 * (l + 2) ^ 3 - 6240 * (l + 2) ^ 4 + 576 * (l + 2) ^ 5 := by linarith
  have m4 : 0 < 648 - 988 * (l + 2) - 582 * (l + 2) ^ 2 + 768 * (l + 2) ^ 3 - 160 * (l + 2) ^ 4 := by linarith
  have := mul_pos h0 m1; have := mul_pos (pow_pos h0 2) m2; have := mul_pos (pow_pos h0 3) m3; have := mul_pos (pow_pos h0 4) m4
  nlinarith

include h0 h1 in
/-- `eVal h` is the only zero of the polynomial of six between `−2.06` and `−1.9`. -/
theorem eVal_only {l : ℝ} (a : -(206 / 100) ≤ l) (b : l ≤ -(19 / 10)) (hp : oddPol h l = 0) : l = eVal h := by
  obtain ⟨x, y, z⟩ := eVal_spec h0 h1
  exact (oddPol_grows h0 h1).injOn ⟨a, b⟩ ⟨by nlinarith, by nlinarith⟩ (hp.trans z.symm)

include h0 h1 in
theorem b5_neg {l : ℝ} (a : -(206 / 100) ≤ l) (b : l ≤ -(19 / 10)) : b5 h l < 0 := by
  obtain ⟨s, s0, c, c', q, q0, -, -⟩ := small_u (u := l + 2) (by linarith) (by linarith)
  have e : b5 h l = (-1 - 9 * (l + 2) + 15 * (l + 2) ^ 2 - 7 * (l + 2) ^ 3 + (l + 2) ^ 4) + h * (-(8 / 9) - 53 / 9 * (l + 2) + 10 * (l + 2) ^ 2 - 14 / 3 * (l + 2) ^ 3 + 2 / 3 * (l + 2) ^ 4) +
      h ^ 2 * (-(19 / 81) - 62 / 81 * (l + 2) + 118 / 81 * (l + 2) ^ 2 - 56 / 81 * (l + 2) ^ 3 + 8 / 81 * (l + 2) ^ 4) := by unfold b5; ring
  have m0 : -1 - 9 * (l + 2) + 15 * (l + 2) ^ 2 - 7 * (l + 2) ^ 3 + (l + 2) ^ 4 < 0 := by linarith
  have m1 : -(8 / 9) - 53 / 9 * (l + 2) + 10 * (l + 2) ^ 2 - 14 / 3 * (l + 2) ^ 3 + 2 / 3 * (l + 2) ^ 4 < 0 := by linarith
  have m2 : -(19 / 81) - 62 / 81 * (l + 2) + 118 / 81 * (l + 2) ^ 2 - 56 / 81 * (l + 2) ^ 3 + 8 / 81 * (l + 2) ^ 4 < 0 := by linarith
  rw [e]
  linarith [mul_neg_of_pos_of_neg h0 m1, mul_neg_of_pos_of_neg (pow_pos h0 2) m2]

/-- **The electron's line stays single.** After one step of any size `h` a wave of the network at 197 that is odd under Frobenius, with a value between `−2.06` and `−1.9`, is a multiple of `eLine h`, and its value is `eVal h`. -/
theorem only_electron {f : Fin 17 → ℝ} (hf : ∀ i, f (frob197 i) = -f i) (f0 : f ≠ 0) {l : ℝ} (a : -(206 / 100) ≤ l) (b : l ≤ -(19 / 10)) (hw : ∀ i, 3 * ∑ j, (flow fam197 h h0 h1 1).P i j * f j = l * f i) :
    l = eVal h ∧ ∃ c : ℝ, f = c • eLine h := by
  have z : ∀ i, frob197 i = i → f i = 0 := fun i hi => by have := hf i; rw [hi] at this; linarith
  have z1 := z 1 (by decide +kernel); have z2 := z 2 (by decide +kernel); have z3 := z 3 (by decide +kernel); have z4 := z 4 (by decide +kernel); have z0 := z 0 (by decide +kernel)
  have w : ∀ i k, frob197 i = k → f k = -f i := fun i k hk => hk ▸ hf i
  have w11 := w 10 11 (by decide +kernel); have w12 := w 9 12 (by decide +kernel); have w13 := w 8 13 (by decide +kernel); have w14 := w 7 14 (by decide +kernel); have w15 := w 6 15 (by decide +kernel); have w16 := w 5 16 (by decide +kernel)
  have r5 := hw 5; have r6 := hw 6; have r7 := hw 7; have r8 := hw 8; have r9 := hw 9; have r10 := hw 10
  rw [flow_row fam197 h0 h1 (j₁ := 8) (j₂ := 9) (j₃ := 10) (by decide +kernel) k_5_8 k_5_9 k_5_10, ← mul_div_assoc, div_eq_iff (by nlinarith)] at r5
  rw [flow_row fam197 h0 h1 (j₁ := 4) (j₂ := 7) (j₃ := 8) (by decide +kernel) k_6_4 k_6_7 k_6_8, ← mul_div_assoc, div_eq_iff (by nlinarith), z4] at r6
  rw [flow_row fam197 h0 h1 (j₁ := 6) (j₂ := 10) (j₃ := 14) (by decide +kernel) ((ollivier_symm (hop_symm _) _ _ _).trans k_6_7) k_7_10 k_7_14, ← mul_div_assoc, div_eq_iff (by nlinarith), w14] at r7
  rw [flow_row fam197 h0 h1 (j₁ := 1) (j₂ := 5) (j₃ := 6) (by decide +kernel) k_8_1 ((ollivier_symm (hop_symm _) _ _ _).trans k_5_8) ((ollivier_symm (hop_symm _) _ _ _).trans k_6_8), ← mul_div_assoc, div_eq_iff (by nlinarith), z1] at r8
  rw [flow_row fam197 h0 h1 (j₁ := 2) (j₂ := 5) (j₃ := 12) (by decide +kernel) k_9_2 ((ollivier_symm (hop_symm _) _ _ _).trans k_5_9) k_9_12, ← mul_div_assoc, div_eq_iff (by nlinarith), z2, w12] at r9
  rw [flow_row fam197 h0 h1 (j₁ := 3) (j₂ := 5) (j₃ := 7) (by decide +kernel) k_10_3 ((ollivier_symm (hop_symm _) _ _ _).trans k_5_10) ((ollivier_symm (hop_symm _) _ _ _).trans k_7_10), ← mul_div_assoc, div_eq_iff (by nlinarith), z3] at r10
  have a0 : (3 + h) ≠ 0 := by positivity
  have e8 : f 8 = l * f 6 - f 7 := by refine mul_right_cancel₀ a0 ?_; linear_combination r6
  have e10 : f 10 = (l + 1) * f 7 - f 6 := by refine mul_right_cancel₀ a0 ?_; linear_combination r7
  have t8 : (1 + 4 * h / 9) * l * f 8 = (1 + h / 3) * (f 5 + f 6) := by linear_combination (-1 / 3 : ℝ) * r8
  have t10 : (1 + 2 * h / 9) * l * f 10 = (1 + h / 3) * (f 5 + f 7) := by linear_combination (-1 / 3 : ℝ) * r10
  have t9 : (l + (1 - h / 3)) * f 9 = (1 + 2 * h / 3) * f 5 := by linear_combination (-1 / 3 : ℝ) * r9
  have t5 : (1 + 4 * h / 9) * l * f 5 = (1 + h / 3) * f 8 + (1 + 2 * h / 3) * f 9 + (1 + h / 3) * f 10 := by linear_combination (-1 / 3 : ℝ) * r5
  have q := (b5_neg h0 h1 a b).ne
  have hc : l + (1 - h / 3) ≠ 0 := by linarith
  rw [e8] at t8; rw [e10] at t10
  have g6 : b5 h l * f 6 = b6 h l * f 5 := by unfold b5 b6; linear_combination ((1 + 2 * h / 9) * l * (l + 1) - (1 + h / 3)) * t8 + (1 + 4 * h / 9) * l * t10
  have g7 : b5 h l * f 7 = b7 h l * f 5 := by unfold b5 b7; linear_combination ((1 + 4 * h / 9) * l ^ 2 - (1 + h / 3)) * t10 + (1 + 2 * h / 9) * l * t8
  have g8 : b5 h l * f 8 = b8 h l * f 5 := by rw [e8, b8]; linear_combination l * g6 - g7
  have g10 : b5 h l * f 10 = b10 h l * f 5 := by rw [e10, b10]; linear_combination (l + 1) * g7 - g6
  have g9 : b5 h l * f 9 = b9 h l * f 5 := by
    refine mul_left_cancel₀ hc ?_
    rw [show (l + (1 - h / 3)) * (b9 h l * f 5) = (b9 h l * (l + (1 - h / 3))) * f 5 by ring, show b9 h l * (l + (1 - h / 3)) = (1 + 2 * h / 3) * b5 h l from div_mul_cancel₀ _ hc]
    linear_combination b5 h l * t9
  have all : ∀ i, f i = f 5 / b5 h l * eBent h l i := fun i => by
    have k : ∀ i, b5 h l * f i = eBent h l i * f 5 → f i = f 5 / b5 h l * eBent h l i := fun i hi => by field_simp; linear_combination hi
    refine k i ?_
    fin_cases i
    · show b5 h l * f 0 = 0 * f 5; rw [z0]; ring
    · show b5 h l * f 1 = 0 * f 5; rw [z1]; ring
    · show b5 h l * f 2 = 0 * f 5; rw [z2]; ring
    · show b5 h l * f 3 = 0 * f 5; rw [z3]; ring
    · show b5 h l * f 4 = 0 * f 5; rw [z4]; ring
    · rfl
    · exact g6
    · exact g7
    · exact g8
    · exact g9
    · exact g10
    · show b5 h l * f 11 = -b10 h l * f 5; rw [w11]; linear_combination -1 * g10
    · show b5 h l * f 12 = -b9 h l * f 5; rw [w12]; linear_combination -1 * g9
    · show b5 h l * f 13 = -b8 h l * f 5; rw [w13]; linear_combination -1 * g8
    · show b5 h l * f 14 = -b7 h l * f 5; rw [w14]; linear_combination -1 * g7
    · show b5 h l * f 15 = -b6 h l * f 5; rw [w15]; linear_combination -1 * g6
    · show b5 h l * f 16 = -b5 h l * f 5; rw [w16]; ring
  have f5 : f 5 ≠ 0 := fun hz => f0 (funext fun i => by rw [all, hz, zero_div, zero_mul]; rfl)
  have p : oddPol h l = 0 := by
    refine (mul_eq_zero.1 (?_ : oddPol h l * f 5 = 0)).resolve_right f5
    have m : (l + (1 - h / 3)) * ((1 + 4 * h / 9) * l * (b5 h l * f 5)) = (l + (1 - h / 3)) * ((1 + h / 3) * (b8 h l * f 5) + (1 + h / 3) * (b10 h l * f 5)) + (1 + 2 * h / 3) * ((1 + 2 * h / 3) * (b5 h l * f 5)) := by
      rw [← g8, ← g10]; linear_combination (l + (1 - h / 3)) * b5 h l * t5 + (1 + 2 * h / 3) * b5 h l * t9
    unfold b8 b10 b5 b6 b7 at m; unfold oddPol; linear_combination (2187 : ℝ) * m
  have hl := eVal_only h0 h1 a b p
  exact ⟨hl, f 5 / b5 h l, funext fun i => by rw [all i, eLine, ← hl]; rfl⟩

/-! ## Its clock -/

/-- **A wave's clock.** The zeros of `1 − lt + 2t²`, `|l| ≤ 2√2`, which are the changes in a step of time of a wave at rest with the value `l` that shrinks, are `1/√2` with a turn through the angle whose cosine is `l/(2√2)`, one way or the other. (Tom's note of 4 October, `E197_TRANSPORT_AND_CHARGED_PHASE.md`, §6.) -/
theorem clock_angle {l : ℝ} (hl : |l| ≤ 2 * Real.sqrt 2) (t : ℂ) : 1 - (l : ℂ) * t + 2 * t ^ 2 = 0 ↔
    t = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((Real.arccos (l / (2 * Real.sqrt 2)) : ℝ) * Complex.I) ∨ t = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((Real.arccos (l / (2 * Real.sqrt 2)) : ℝ) * Complex.I)) := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 < Real.sqrt 2 := by positivity
  set θ := Real.arccos (l / (2 * Real.sqrt 2)) with hθ
  have hc : Real.cos θ = l / (2 * Real.sqrt 2) := by
    obtain ⟨a, b⟩ := abs_le.1 hl
    refine Real.cos_arccos ?_ ?_
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  set A : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((θ : ℝ) * Complex.I) with hA
  set B : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((θ : ℝ) * Complex.I)) with hB
  have q : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 by rw [div_mul_div_comm, s2]; norm_num]; push_cast; rfl
  have prod : A * B = 1 / 2 := by
    rw [hA, hB, mul_mul_mul_comm, q, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have sum : A + B = (l : ℂ) / 2 := by
    have e : Complex.exp ((θ : ℝ) * Complex.I) + Complex.exp (-((θ : ℝ) * Complex.I)) = 2 * (Real.cos θ : ℂ) := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]; ring
    rw [hA, hB, ← mul_add, e, hc]
    have : (1 / Real.sqrt 2) * (2 * (l / (2 * Real.sqrt 2))) = l / 2 := by
      rw [show (1 / Real.sqrt 2) * (2 * (l / (2 * Real.sqrt 2))) = l / (Real.sqrt 2 * Real.sqrt 2) by field_simp, s2]
    exact_mod_cast this
  have f : 1 - (l : ℂ) * t + 2 * t ^ 2 = 2 * ((t - A) * (t - B)) := by linear_combination (-2 : ℂ) * prod + 2 * t * sum
  rw [f, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp

/-- **Light has no clock**: above `2√2` nothing turns; a wave at rest stays, grows or shrinks. -/
theorem no_clock {l : ℝ} (hl : 2 * Real.sqrt 2 < l) {t : ℂ} (ht : 1 - (l : ℂ) * t + 2 * t ^ 2 = 0) : t.im = 0 ∧ 0 < t.re := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 < Real.sqrt 2 := by positivity
  have re := congrArg Complex.re ht
  have im := congrArg Complex.im ht
  simp [pow_two] at re im
  have l8 : 8 < l ^ 2 := by nlinarith
  have i0 : t.im = 0 := by
    by_contra h0
    have e : l = 4 * t.re := by
      have : t.im * (4 * t.re - l) = 0 := by linear_combination im
      linarith [(mul_eq_zero.1 this).resolve_left h0]
    rw [e] at re l8
    nlinarith [mul_self_pos.2 h0]
  refine ⟨i0, ?_⟩
  rw [i0] at re
  by_contra h0
  nlinarith [mul_self_nonneg t.re]

/-- The electron's turn in one step of time, after a step `h` of the flow. -/
def eTurn (h : ℝ) : ℝ := Real.arccos (eVal h / (2 * Real.sqrt 2))

theorem eTurn_zero : eTurn 0 = 3 * Real.pi / 4 := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 < Real.sqrt 2 := by positivity
  have c1 : Real.cos (3 * Real.pi / 4) = -2 / (2 * Real.sqrt 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four, eq_div_iff (by positivity)]; linear_combination -1 * s2
  rw [eTurn, eVal_zero, ← c1, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- **The curvature speeds up its turn at the rate `1/45`** of a radian for a unit of the flow: the phase velocity of the note. -/
theorem electron_clock_slope : HasDerivWithinAt eTurn (1 / 45) (Set.Ioi 0) 0 := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 < Real.sqrt 2 := by positivity
  have x0 : eVal 0 / (2 * Real.sqrt 2) = -(Real.sqrt 2 / 2) := by rw [eVal_zero, div_eq_iff (by positivity)]; linear_combination s2
  have lt2 : Real.sqrt 2 < 2 := by nlinarith
  have d := (Real.hasDerivAt_arccos (x := eVal 0 / (2 * Real.sqrt 2)) (by rw [x0]; linarith) (by rw [x0]; linarith)).comp_hasDerivWithinAt 0 (electron_slope.div_const (2 * Real.sqrt 2))
  refine d.congr_deriv ?_
  have r : Real.sqrt (1 - (eVal 0 / (2 * Real.sqrt 2)) ^ 2) = Real.sqrt 2 / 2 := by
    rw [x0, show 1 - (-(Real.sqrt 2 / 2)) ^ 2 = (Real.sqrt 2 / 2) ^ 2 by linear_combination (-1 / 2 : ℝ) * s2, Real.sqrt_sq (by positivity)]
  rw [r]; field_simp; linear_combination -1 * s2

include h0 h1 in
/-- After one step of any size it turns through more than 135°. -/
theorem electron_turns_more : 3 * Real.pi / 4 < eTurn h := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 < Real.sqrt 2 := by positivity
  have a := (eVal_spec h0 h1).1
  have b := (bare_mass_grows h0 h1).1
  rw [← eTurn_zero, eTurn, eTurn, eVal_zero]
  refine Real.strictAntiOn_arccos ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- **The curvature does not touch how fast the electron shrinks, only how fast it turns.** After one step of any size `h` the electron's own field, the spinor `(1, 0, −1, 0)` times `eLine h`, still solves the one operator at rest, shrinking by `1/√2` in a step of time, now with the turn `eTurn h`. -/
theorem bent_electron_at_rest (x : Fin 4 → ℤ) : oneWilson (flow fam197 h h0 h1 1)
    (fun y => wave (rest (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((eTurn h : ℝ) * Complex.I))) y • Matrix.vecMulVec ![1, 0, -1, 0] fun i => (eLine h i : ℂ)) x = 0 := by
  have p2 : 0 < Real.sqrt 2 := by positivity
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have b : |eVal h| ≤ 2 * Real.sqrt 2 := by
    have a := (eVal_spec h0 h1).1; have b := (bare_mass_grows h0 h1).1
    rw [abs_le]; constructor <;> nlinarith
  set t : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((eTurn h : ℝ) * Complex.I) with ht
  have t0 : t ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have z : 1 - (eVal h : ℂ) * t + 2 * t ^ 2 = 0 := (clock_angle b t).2 (Or.inl rfl)
  set u : Matrix (Fin 4) (Fin 17) ℂ := Matrix.vecMulVec ![1, 0, -1, 0] fun i => (eLine h i : ℂ) with hu
  have o : own (flow fam197 h h0 h1 1) u = (3 - (eVal h : ℂ)) • u := by
    ext s i
    have w : (3 : ℂ) * ∑ j, ((flow fam197 h h0 h1 1).P i j : ℂ) * (eLine h j : ℂ) = (eVal h : ℂ) * (eLine h i : ℂ) := by exact_mod_cast electron_bends h0 h1 i
    have e : ∑ j, ((flow fam197 h h0 h1 1).P i j : ℂ) * u s j = (![1, 0, -1, 0] : Fin 4 → ℂ) s * ∑ j, ((flow fam197 h h0 h1 1).P i j : ℂ) * (eLine h j : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hu, Matrix.vecMulVec_apply]; ring
    rw [own_apply, e, Matrix.smul_apply, smul_eq_mul, hu, Matrix.vecMulVec_apply]
    linear_combination -((![1, 0, -1, 0] : Fin 4 → ℂ) s) * w
  have hp : RH.QuarkPair.eg 0 * u = -u := by
    rw [hu, Matrix.mul_vecMulVec, ← Matrix.neg_vecMulVec]; congr 1
    ext i; fin_cases i <;> simp [RH.QuarkPair.eg, RH.DiracTwistor.gam, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have k := (rest_pencil (eVal h : ℂ) t0).1
  rw [show RH.WilsonPencil.pencil (eVal h : ℂ) t = 0 from z, mul_zero] at k
  rw [oneWilson_wave _ (rest_ne t0), symbol_rest, o, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hp,
    show (3 - 3 * half t) • u + skew t • -u - (3 - (eVal h : ℂ)) • u = ((3 - 3 * half t) - skew t - (3 - (eVal h : ℂ))) • u by module, k, zero_smul, smul_zero]

/-! ## Two curvatures have two lines -/

/-- On the places 5 and 6 the electron's wave is never zero. -/
theorem eLine_signs {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) : eLine h 5 < 0 ∧ eLine h 6 < 0 := by
  rcases h0.eq_or_lt with rfl | hp
  · rw [eLine_zero, eLine_zero, show eWave 5 = -1 from rfl, show eWave 6 = -1 from rfl]; norm_num
  · obtain ⟨a, b, -⟩ := eVal_spec hp h1
    have l2 : eVal h < -2 := by nlinarith
    have l3 : -(205 / 100) < eVal h := by linarith
    refine ⟨b5_neg hp h1 (by linarith) (by linarith), ?_⟩
    show b6 h (eVal h) < 0
    have q : eVal h * (eVal h + 1) < 2153 / 1000 := by nlinarith
    have m1 := mul_lt_mul_of_pos_left q (show (0 : ℝ) < 1 + 2 * h / 9 by positivity)
    have m2 := mul_lt_mul_of_pos_left l2 (show (0 : ℝ) < 1 + 4 * h / 9 by positivity)
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **Two different steps give two different lines**: the line knows its value, and its value and the line know the step. -/
theorem lines_differ {h k : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) (k0 : 0 ≤ k) (k1 : k < 1) {c : ℝ} (hc : ∀ i, eLine h i = c * eLine k i) : h = k := by
  obtain ⟨a5, a6⟩ := eLine_signs h0 h1
  obtain ⟨b5', b6'⟩ := eLine_signs k0 k1
  have c0 : c ≠ 0 := fun hz => by have := hc 5; rw [hz, zero_mul] at this; linarith
  -- the value from the places 6, 7 and 8
  have v : ∀ h, eLine h 8 = eVal h * eLine h 6 - eLine h 7 := fun h => rfl
  have e : ∀ h, eLine h 8 * ((1 + 4 * h / 9) * eVal h) = (1 + h / 3) * (eLine h 5 + eLine h 6) := fun h => by
    show b8 h (eVal h) * _ = _ * (b5 h (eVal h) + b6 h (eVal h))
    unfold b8 b5 b6 b7; ring
  have hv : eVal h = eVal k := by
    have x := v h
    rw [hc 8, hc 6, hc 7, v k] at x
    have : c * eLine k 6 * (eVal h - eVal k) = 0 := by linear_combination -1 * x
    rcases mul_eq_zero.1 this with y | y
    · exact absurd y (mul_ne_zero c0 b6'.ne)
    · linarith
  have x := e h
  rw [hc 8, hc 5, hc 6, hv] at x
  have y := e k
  have x' : eLine k 8 * ((1 + 4 * h / 9) * eVal k) = (1 + h / 3) * (eLine k 5 + eLine k 6) := mul_left_cancel₀ c0 (by linear_combination x)
  by_contra hne
  have d : (h - k) * (4 * (eLine k 8 * eVal k) - 3 * (eLine k 5 + eLine k 6)) = 0 := by linear_combination 9 * x' - 9 * y
  have d' := (mul_eq_zero.1 d).resolve_left (sub_ne_zero.2 hne)
  have : eLine k 5 + eLine k 6 = 0 := by linear_combination (-4 : ℝ) * y + (1 + 4 * k / 9) * d'
  linarith

end RH.ThesisDirac
