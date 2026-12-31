import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Dec26.JitterbugPhase.RungEdge
import Vendor.Whole.Dec30.ThesisCh5.Network

/-!
# Thesis chapter 7, the quarks: each pair of colour planes of `B₂(167)` is a Dynkin diagram, and the golden form lives on its `A₄`

Tom, 2026-12-30: "start with quarks they should be clean"; on the singular values `2cos(π/h)` of the colour blocks:
"this is huge and should make sense now".

## Where this comes from

Chapter 7 (Astra edition) §7.7.1b–e colours the twelve core classes of `B₂(167)` into three Miller planes,
`R = {1, 4, 7, 10}`, `G = {2, 3, 5, 13}`, `B = {6, 8, 9, 14}` (the shed classes are `0, 11, 12`), and computes the
singular values of the blocks between planes: `{1.802, 1.247, 1, 0.445}`, `{φ, √2, 1/φ, 0}`, `{√2, √2, 1, 0}`. It reads
`φ` there as a golden coupling and assigns the quark masses by hand.

What those numbers are: `2cos(π/7), 2cos(2π/7), 2cos(π/3), 2cos(3π/7)`; `2cos(π/5), 2cos(π/4), 2cos(2π/5), 2cos(π/2)`;
`2cos(π/4)` twice, `2cos(π/3)`, `2cos(π/2)`. They are the spectra of Dynkin diagrams of type `A`, and the graph between
two planes is exactly such a diagram. The tree already has the edge `2cos(π/h)` of a Dynkin diagram of Coxeter number
`h` (`RH.JitterbugPhase.Edge`, `edge_of_pos`, `rung_edges`: `A₂, D₄, E₆, E₈` at `h = 3, 6, 12, 30`, and `2` the
vacuum), the golden vectors `gold1 = e₄ − e₆`, `gold2 = e₇ − e₈` and the Frobenius `(4 6)(7 8)`
(`RH.ThesisCh5.golden_is_frobenius_odd`, join 543).

## What is here

1. **`colour_proper`, `bekenstein_loop`, `core_undirected`**: no class of the core meets another of its own plane, save the
   loop at `14`; on the core `B₂(167)` is symmetric.
2. **The three pairs of planes are Dynkin diagrams** (`colourGraph`, the core edges between different planes):
   `red_green_dynkin`: `A₆ ⊔ A₂` (paths `2–1–3–4–5–10`, `7–13`); `red_blue_dynkin`: `A₄ ⊔ A₃ ⊔ A₁` (`4–8–7–6`,
   `9–10–14`, `1`); `green_blue_dynkin`: `A₃ ⊔ A₃ ⊔ A₂` (`3–6–5`, `8–13–14`, `2–9`). Each is stated as
   `colourGraph.submatrix p p = 2 − CartanMatrix.A n` on each path `p`, no edge between the paths, and the paths
   covering the two planes.
3. **Their edges** (`RH.JitterbugPhase.Edge`): `edge_A1` (`0`), `edge_A3` (`√2 = 2cos(π/4)`), `edge_A4`
   (`φ = 2cos(π/5)`), `edge_A6` (`2cos(π/7)`, from `seven_cubic`: `c³ − c² − 2c + 1 = 0`); `A₂` is the tree's
   `edge_A2`. `pair_edges`: the largest singular values of the three blocks are `2cos(π/7)`, `2cos(π/5)`, `2cos(π/4)`,
   all below the vacuum's `2`.
4. **The golden form is the flip-odd part of the `A₄`.** `golden_support`: `gold1`, `gold2` live on the path
   `4–8–7–6`, and the Frobenius is the reversal of that path. `golden_path_eigen`: for `μ² = μ + 1` the golden vector
   `gold1 + μ gold2`, read along the path, is `(1, −μ, μ, −1)`, an eigenvector of the `A₄` with eigenvalue `−μ`.
   `golden_eigen`: it is an eigenvector of all of `B₂(167)` with eigenvalue `−μ` and of `B₃(167)` with `μ − 1`.
   `golden_hecke_sum`: `(B₃ + B₂ + 1)` kills both golden vectors. `golden_coxeter`: `−φ = 2cos(4π/5)`,
   `−ψ = 2cos(2π/5)`, the eigenvalues of the `A₄` at the exponents `4` and `2`, the two odd under its reversal.
   `golden_gauss`: on the golden form `B₃ − B₂ = ±(2cos(2π/5) − 2cos(4π/5)) = ±√5`.
5. **Mesons and baryons.** `meson_red_blue`, `meson_red_green`, `meson_green_blue`: the round trips `M Mᵀ` of the three
   blocks are killed by `X(X − 2)(X² − 3X + 1)`, `(X − 1)(X³ − 5X² + 6X − 1)`, `X(X − 1)(X − 2)`: their eigenvalues are
   `4cos²(π/h)`. `baryon_circuit`: the circuit `R → G → B → R` is killed by `X²(X² − X − 3)` and has trace `1`.
6. **What `T₃` opens in the planes.** `strong_opens_A3`: inside `R` and inside `B`, `B₃(167)` is the path `A₃`
   (`1–4–7`, `6–8–9`); the in-plane eigenvalues `±√2` of chapter 7 §7.7.1e are its edge.

## What it teaches

A quark, in chapter 7, is an edge between two colour planes. The graph of such edges between any two planes is a
union of Dynkin diagrams, so its spectrum is `2cos(πm/h)` and stays below `2`: in RungEdge's words, below the vacuum.
A forest has no closed path, so every closed walk of the core that is not a back-and-forth passes through all three
colours (56 of 56 simple cycles, Sage): a closed loop is colour-neutral. The golden ratio of the quark blocks is not a
fitted coupling. It is the Perron root `2cos(π/5)` of the one `A₄` in the colour graph, and on that `A₄` sits the
golden newform `167.2.a.a`: its two Hecke eigenvalues at `2` are the two reversal-odd modes of the path, its
eigenvalue at `3` is the other one, and their difference is the Gauss sum `√5` of `χ₅` (in the tree as
`YangMills.WilsonVillain.gauss_chi5`, ym_gap). The round trips have eigenvalues `4cos²(π/h)`, the values below `4`
that Jones's index takes.

## What it does not

No quark mass comes out of this. The Dynkin diagrams fix couplings of order one (`2cos(π/h) < 2`), not a hierarchy of
five orders. Chapter 7's flavour assignments (up and down at `q = 2`, strange at `3`, charm `12 m_μ`, bottom
`12 m_μ · 56/17`, top `m_H φ^{2/3}`) and its light-quark depths `15/5, 23/5, 54/5` stay identifications: open as
`open:quark-masses`. Chapter 7 §7.7.1b says the coarse eigenvalues `11, −4, −6` lie inside the band `[−2√2, 2√2]`;
`11` does not. The colouring is one of several; which data are invariant under the others is not proved here.

Standard axioms (`ThesisCh7/Axioms.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh7

open Matrix Real RH.Thesis.Framework.Brandt RH.JitterbugPhase
open scoped goldenRatio

/-! ## 1. The three colour planes -/

/-- The colour of a class: `0` red, `1` green, `2` blue, `3` shed. -/
def colour : Fin 15 → Fin 4 := ![3, 0, 1, 1, 0, 1, 2, 0, 2, 2, 0, 3, 3, 1, 2]

theorem colour_planes :
    (∀ i, colour i = 0 ↔ i ∈ ({1, 4, 7, 10} : Finset (Fin 15))) ∧
      (∀ i, colour i = 1 ↔ i ∈ ({2, 3, 5, 13} : Finset (Fin 15))) ∧
      (∀ i, colour i = 2 ↔ i ∈ ({6, 8, 9, 14} : Finset (Fin 15))) ∧
      (∀ i, colour i = 3 ↔ i ∈ ({0, 11, 12} : Finset (Fin 15))) := by
  decide +kernel

/-- **The colouring is proper**: no core class meets another class of its own plane. -/
theorem colour_proper : ∀ i j, colour i ≠ 3 → colour i = colour j → i ≠ j → B167 i j = 0 := by
  have h : Matrix.of (fun i j => if colour i ≠ 3 ∧ colour i = colour j ∧ i ≠ j then B167 i j else 0) =
      (0 : Matrix (Fin 15) (Fin 15) ℤ) := by decide +kernel
  intro i j h1 h2 h3
  have := congrFun (congrFun h i) j
  have h4 : colour j ≠ 3 := h2 ▸ h1
  simpa [h1, h2, h3, h4] using this

/-- The one loop of the core is at `14`, the Bekenstein vertex of chapter 4. -/
theorem bekenstein_loop : ∀ i, colour i ≠ 3 → (B167 i i ≠ 0 ↔ i = 14) := by
  decide +kernel

/-- On the core `B₂(167)` is symmetric: the arrow of the network lives on the shed classes. -/
theorem core_undirected : ∀ i j, colour i ≠ 3 → colour j ≠ 3 → B167 i j = B167 j i := by
  have h : Matrix.of (fun i j => if colour i ≠ 3 ∧ colour j ≠ 3 then B167 i j - B167 j i else 0) =
      (0 : Matrix (Fin 15) (Fin 15) ℤ) := by decide +kernel
  intro i j h1 h2
  have := congrFun (congrFun h i) j
  simp only [of_apply, h1, h2, ne_eq, not_false_eq_true, and_self, if_true, Matrix.zero_apply] at this
  linarith

/-! ## 2. Each pair of planes is a Dynkin diagram -/

/-- The colour graph: the edges of the core between two different planes. -/
def colourGraph : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j => if colour i = 3 ∨ colour j = 3 ∨ colour i = colour j then 0 else B167 i j

/-- **Red and green: `A₆ ⊔ A₂`**, the paths `2–1–3–4–5–10` and `7–13`. -/
theorem red_green_dynkin :
    colourGraph.submatrix ![2, 1, 3, 4, 5, 10] ![2, 1, 3, 4, 5, 10] = 2 - CartanMatrix.A 6 ∧
      colourGraph.submatrix ![7, 13] ![7, 13] = 2 - CartanMatrix.A 2 ∧
      (∀ i : Fin 6, ∀ j : Fin 2, colourGraph (![2, 1, 3, 4, 5, 10] i) (![7, 13] j) = 0) ∧
      ∀ v, (colour v = 0 ∨ colour v = 1) → v ∈ ({2, 1, 3, 4, 5, 10, 7, 13} : Finset (Fin 15)) := by
  decide +kernel

/-- **Red and blue: `A₄ ⊔ A₃ ⊔ A₁`**, the paths `4–8–7–6`, `9–10–14` and the lone `1`. -/
theorem red_blue_dynkin :
    colourGraph.submatrix ![4, 8, 7, 6] ![4, 8, 7, 6] = 2 - CartanMatrix.A 4 ∧
      colourGraph.submatrix ![9, 10, 14] ![9, 10, 14] = 2 - CartanMatrix.A 3 ∧
      colourGraph.submatrix ![1] ![1] = 2 - CartanMatrix.A 1 ∧
      (∀ i : Fin 4, ∀ j : Fin 3, colourGraph (![4, 8, 7, 6] i) (![9, 10, 14] j) = 0) ∧
      (∀ i : Fin 4, colourGraph (![4, 8, 7, 6] i) 1 = 0) ∧ (∀ j : Fin 3, colourGraph (![9, 10, 14] j) 1 = 0) ∧
      ∀ v, (colour v = 0 ∨ colour v = 2) → v ∈ ({4, 8, 7, 6, 9, 10, 14, 1} : Finset (Fin 15)) := by
  decide +kernel

/-- **Green and blue: `A₃ ⊔ A₃ ⊔ A₂`**, the paths `3–6–5`, `8–13–14` and `2–9`. -/
theorem green_blue_dynkin :
    colourGraph.submatrix ![3, 6, 5] ![3, 6, 5] = 2 - CartanMatrix.A 3 ∧
      colourGraph.submatrix ![8, 13, 14] ![8, 13, 14] = 2 - CartanMatrix.A 3 ∧
      colourGraph.submatrix ![2, 9] ![2, 9] = 2 - CartanMatrix.A 2 ∧
      (∀ i j : Fin 3, colourGraph (![3, 6, 5] i) (![8, 13, 14] j) = 0) ∧
      (∀ i : Fin 3, ∀ j : Fin 2, colourGraph (![3, 6, 5] i) (![2, 9] j) = 0) ∧
      (∀ i : Fin 3, ∀ j : Fin 2, colourGraph (![8, 13, 14] i) (![2, 9] j) = 0) ∧
      ∀ v, (colour v = 1 ∨ colour v = 2) → v ∈ ({3, 6, 5, 8, 13, 14, 2, 9} : Finset (Fin 15)) := by
  decide +kernel

/-! ## 3. The edges `2cos(π/h)` -/

theorem edge_A1 : Edge (CartanMatrix.A 1) (2 * cos (π / 2)) := by
  refine edge_of_pos (v := ![1]) (by decide) (by decide) (fun i => by fin_cases i; exact one_pos) ?_
  rw [cos_pi_div_two]
  funext i; fin_cases i; simp [hand, mulVec, dotProduct, CartanMatrix.A, ofNat_apply]

theorem edge_A2' : Edge (CartanMatrix.A 2) (2 * cos (π / 3)) := by
  rw [CartanMatrix.A_two]; exact edge_A2

theorem edge_A3 : Edge (CartanMatrix.A 3) (2 * cos (π / 4)) := by
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h0 : 0 < √2 := sqrt_pos.2 (by norm_num)
  have e : hand (CartanMatrix.A 3) = !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by
    have : 2 - CartanMatrix.A 3 = !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by decide
    rw [hand, this]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine edge_of_pos (v := ![1, √2, 1]) (by decide) (by decide) (fun i => by fin_cases i; exacts [one_pos, h0, one_pos]) ?_
  rw [cos_pi_div_four, e]
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith

/-- **The golden edge**: the path `A₄` has edge `φ = 2cos(π/5)`, with the wave `(1, φ, φ, 1)`. -/
theorem edge_A4 : Edge (CartanMatrix.A 4) (2 * cos (π / 5)) := by
  have hφ : 2 * cos (π / 5) = φ := by rw [cos_pi_div_five, goldenRatio]; ring
  have h2 := goldenRatio_sq
  have h0 := goldenRatio_pos
  have e : hand (CartanMatrix.A 4) = !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] := by
    have : 2 - CartanMatrix.A 4 = !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] := by decide
    rw [hand, this]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine edge_of_pos (v := ![1, φ, φ, 1]) (by decide) (by decide)
    (fun i => by fin_cases i; exacts [one_pos, h0, h0, one_pos]) ?_
  rw [hφ, e]
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> nlinarith

/-- `c = 2cos(π/7)` solves `c³ − c² − 2c + 1 = 0`, and `c > 1`. From `cos(4π/7) = −cos(3π/7)`. -/
theorem seven_cubic : (2 * cos (π / 7)) ^ 3 - (2 * cos (π / 7)) ^ 2 - 2 * (2 * cos (π / 7)) + 1 = 0 ∧
    1 < 2 * cos (π / 7) := by
  have hp := pi_pos
  have hc : 0 < cos (π / 7) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : 1 < 2 * cos (π / 7) := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π / 7 by positivity) (by linarith)
      (show π / 7 < π / 3 by linarith)
    rw [cos_pi_div_three] at h; linarith
  have h43 : cos (4 * (π / 7)) = -cos (3 * (π / 7)) := by
    rw [show 4 * (π / 7) = π - 3 * (π / 7) by ring, cos_pi_sub]
  have h4 : cos (4 * (π / 7)) = 2 * (2 * cos (π / 7) ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * (π / 7) = 2 * (2 * (π / 7)) by ring, cos_two_mul, cos_two_mul]
  rw [h4, cos_three_mul] at h43
  have h5 : (cos (π / 7) + 1) * (8 * cos (π / 7) ^ 3 - 4 * cos (π / 7) ^ 2 - 4 * cos (π / 7) + 1) = 0 := by
    linear_combination h43
  have h6 := (mul_eq_zero.1 h5).resolve_left (by linarith)
  exact ⟨by linear_combination h6, h1⟩

/-- **The heptagonal edge**: the path `A₆` has edge `2cos(π/7)`, with the wave `(1, c, c² − 1, c² − 1, c, 1)`. -/
theorem edge_A6 : Edge (CartanMatrix.A 6) (2 * cos (π / 7)) := by
  obtain ⟨key, h1⟩ := seven_cubic
  set c := 2 * cos (π / 7) with hc
  have h0 : 0 < c := by linarith
  have a1 : 0 < c ^ 2 - 1 := by nlinarith
  have e : hand (CartanMatrix.A 6) = !![0, 1, 0, 0, 0, 0; 1, 0, 1, 0, 0, 0; 0, 1, 0, 1, 0, 0; 0, 0, 1, 0, 1, 0;
      0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 1, 0] := by
    have : 2 - CartanMatrix.A 6 = !![0, 1, 0, 0, 0, 0; 1, 0, 1, 0, 0, 0; 0, 1, 0, 1, 0, 0; 0, 0, 1, 0, 1, 0;
        0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 1, 0] := by decide
    rw [hand, this]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine edge_of_pos (v := ![1, c, c ^ 2 - 1, c ^ 2 - 1, c, 1]) (by decide) (by decide)
    (fun i => by fin_cases i; exacts [one_pos, h0, a1, a1, h0, one_pos]) ?_
  rw [e]
  funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> first | ring1 | linear_combination -key

/-- **The three largest singular values**: the blocks red–green, red–blue, green–blue have edges `2cos(π/7)`,
`2cos(π/5) = φ`, `2cos(π/4) = √2`, each below the vacuum's `2`. -/
theorem pair_edges :
    Edge (CartanMatrix.A 6) (2 * cos (π / 7)) ∧ Edge (CartanMatrix.A 4) (2 * cos (π / 5)) ∧
      Edge (CartanMatrix.A 3) (2 * cos (π / 4)) ∧
      2 * cos (π / 4) < 2 * cos (π / 5) ∧ 2 * cos (π / 5) < 2 * cos (π / 7) ∧ 2 * cos (π / 7) < 2 := by
  have hp := pi_pos
  refine ⟨edge_A6, edge_A4, edge_A3, ?_, ?_, ?_⟩
  · have := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π / 5 by positivity) (by linarith)
      (show π / 5 < π / 4 by linarith)
    linarith
  · have := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π / 7 by positivity) (by linarith)
      (show π / 7 < π / 5 by linarith)
    linarith
  · have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) (show 0 < π / 7 by positivity)
    rw [cos_zero] at this; linarith

/-! ## 4. The golden form is the reversal-odd part of the `A₄` -/

open RH.Thesis.GoldenFive in
/-- **The golden vectors live on the path `4–8–7–6`, and Frobenius reverses it.** -/
theorem golden_support :
    (∀ i, (gold1 i ≠ 0 ∨ gold2 i ≠ 0) → i ∈ ({4, 8, 7, 6} : Finset (Fin 15))) ∧
      ∀ k : Fin 4, RH.Thesis.Ramanujan167.frob167 (![4, 8, 7, 6] k) = ![4, 8, 7, 6] (Fin.rev k) := by
  decide +kernel

/-- The golden vector `gold1 + μ gold2`, as real numbers. -/
def goldVec (μ : ℝ) : Fin 15 → ℝ :=
  fun i => (RH.Thesis.GoldenFive.gold1 i : ℝ) + μ * (RH.Thesis.GoldenFive.gold2 i : ℝ)

/-- **Read along the path it is an eigenvector of the `A₄`**: `(1, −μ, μ, −1)`, eigenvalue `−μ`, when `μ² = μ + 1`. -/
theorem golden_path_eigen {μ : ℝ} (hμ : μ ^ 2 = μ + 1) :
    (fun k : Fin 4 => goldVec μ (![4, 8, 7, 6] k)) = ![1, -μ, μ, -1] ∧
      hand (CartanMatrix.A 4) *ᵥ ![1, -μ, μ, -1] = (-μ) • ![1, -μ, μ, -1] := by
  have e : hand (CartanMatrix.A 4) = !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] := by
    have : 2 - CartanMatrix.A 4 = !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] := by decide
    rw [hand, this]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k <;> simp [goldVec, RH.Thesis.GoldenFive.gold1, RH.Thesis.GoldenFive.gold2]
  · rw [e]; funext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;>
      first | ring1 | linear_combination hμ | linear_combination -hμ

/-- `B₃ + B₂ + 1` kills both golden vectors: on the golden form `T₃` is the conjugate of `T₂`. -/
theorem golden_hecke_sum :
    (B3_167 + B167 + 1) *ᵥ RH.Thesis.GoldenFive.gold1 = 0 ∧
      (B3_167 + B167 + 1) *ᵥ RH.Thesis.GoldenFive.gold2 = 0 := by
  decide +kernel

lemma real_mulVec (M : Matrix (Fin 15) (Fin 15) ℤ) (u : Fin 15 → ℤ) :
    M.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (u i : ℝ)) = fun i => ((M *ᵥ u) i : ℝ) := by
  funext i; simp [mulVec, dotProduct]

/-- **The golden form**: `gold1 + μ gold2`, `μ² = μ + 1`, has eigenvalue `−μ` under `B₂(167)` and `μ − 1` under `B₃(167)`.
The `B₂` action is chapter 5's `golden_is_frobenius_odd`. -/
theorem golden_eigen {μ : ℝ} (hμ : μ ^ 2 = μ + 1) :
    B167.map (Int.cast : ℤ → ℝ) *ᵥ goldVec μ = (-μ) • goldVec μ ∧
      B3_167.map (Int.cast : ℤ → ℝ) *ᵥ goldVec μ = (μ - 1) • goldVec μ := by
  obtain ⟨-, -, h1, h2, -, -⟩ := RH.ThesisCh5.golden_is_frobenius_odd
  obtain ⟨k1, k2⟩ := golden_hecke_sum
  have g3a : B3_167 *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold1 + RH.Thesis.GoldenFive.gold2 := by
    have := k1; rw [add_mulVec, add_mulVec, h1, one_mulVec] at this
    rw [← sub_eq_zero, ← this]; abel
  have g3b : B3_167 *ᵥ RH.Thesis.GoldenFive.gold2 = RH.Thesis.GoldenFive.gold1 := by
    have := k2; rw [add_mulVec, add_mulVec, h2, one_mulVec] at this
    rw [← sub_eq_zero, ← this]; abel
  have split : goldVec μ = (fun i => (RH.Thesis.GoldenFive.gold1 i : ℝ)) + μ • fun i => (RH.Thesis.GoldenFive.gold2 i : ℝ) := by
    funext i; simp [goldVec]
  refine ⟨?_, ?_⟩
  · rw [split, mulVec_add, mulVec_smul, real_mulVec, real_mulVec, h1, h2]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul, Int.cast_neg,
      Int.cast_sub]
    linear_combination (RH.Thesis.GoldenFive.gold2 i : ℝ) * hμ
  · rw [split, mulVec_add, mulVec_smul, real_mulVec, real_mulVec, g3a, g3b]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Int.cast_neg, Int.cast_add]
    linear_combination (-(RH.Thesis.GoldenFive.gold2 i : ℝ)) * hμ

/-- **The two golden eigenvalues of `B₂(167)` are the `A₄` modes at the exponents `4` and `2`**: `−φ = 2cos(4π/5)`,
`−ψ = 2cos(2π/5)`. -/
theorem golden_coxeter : -φ = 2 * cos (4 * π / 5) ∧ -ψ = 2 * cos (2 * π / 5) := by
  have h5 : 2 * cos (π / 5) = φ := by rw [cos_pi_div_five, goldenRatio]; ring
  have hc2 : cos (2 * π / 5) = 2 * cos (π / 5) ^ 2 - 1 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul]
  refine ⟨?_, ?_⟩
  · rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub]; linarith
  · rw [hc2, cos_pi_div_five, goldenConj]
    have : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
    linear_combination (-1 / 4 : ℝ) * this

/-- **The Hecke transition on the golden form is the Gauss sum of `χ₅`**: `B₃ − B₂` has eigenvalue `2μ − 1`, that is
`√5 = 2cos(2π/5) − 2cos(4π/5)` at `μ = φ` and `−√5` at `μ = ψ`. -/
theorem golden_gauss :
    (φ - 1) - (-φ) = √5 ∧ (ψ - 1) - (-ψ) = -√5 ∧ 2 * cos (2 * π / 5) - 2 * cos (4 * π / 5) = √5 := by
  obtain ⟨h4, h2⟩ := golden_coxeter
  have hs := goldenRatio_sub_goldenConj
  have ha := goldenRatio_add_goldenConj
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## 5. Mesons and baryons -/

/-- The block from the plane `P` to the plane `Q`. -/
def block (P Q : Fin 4 → Fin 15) : Matrix (Fin 4) (Fin 4) ℤ := B167.submatrix P Q

/-- The red, green and blue planes, in the order of chapter 7. -/
def red : Fin 4 → Fin 15 := ![1, 4, 7, 10]
def green : Fin 4 → Fin 15 := ![2, 3, 5, 13]
def blue : Fin 4 → Fin 15 := ![6, 8, 9, 14]

/-- **The golden meson**: `M Mᵀ` of red–blue is killed by `X(X − 2)(X² − 3X + 1)`; eigenvalues `0, 2 = 4cos²(π/4)`,
`φ² = 4cos²(π/5)`, `φ⁻² = 4cos²(2π/5)`. -/
theorem meson_red_blue :
    let G := block red blue * (block red blue)ᵀ
    G * (G - 2) * (G * G - 3 * G + 1) = 0 := by
  decide +kernel

/-- `M Mᵀ` of red–green is killed by `(X − 1)(X³ − 5X² + 6X − 1)`: `1 = 4cos²(π/3)` and `4cos²(kπ/7)`, `k = 1, 2, 3`. -/
theorem meson_red_green :
    let G := block red green * (block red green)ᵀ
    (G - 1) * (G * G * G - 5 * (G * G) + 6 * G - 1) = 0 := by
  decide +kernel

/-- `M Mᵀ` of green–blue is killed by `X(X − 1)(X − 2)`. -/
theorem meson_green_blue :
    let G := block green blue * (block green blue)ᵀ
    G * (G - 1) * (G - 2) = 0 := by
  decide +kernel

/-- **The baryon circuit** `R → G → B → R` is killed by `X²(X² − X − 3)` and has trace `1`. -/
theorem baryon_circuit :
    let P := block red green * block green blue * block blue red
    P * P * (P * P - P - 3) = 0 ∧ P.trace = 1 := by
  decide +kernel

/-! ## 6. What `T₃` opens inside the planes -/

/-- **Inside red and inside blue, `B₃(167)` is the path `A₃`** (`1–4–7`, `6–8–9`), with the other class of the plane
apart: its in-plane eigenvalues are `±√2, 0` and the edge `2cos(π/4)`. -/
theorem strong_opens_A3 :
    B3_167.submatrix ![1, 4, 7] ![1, 4, 7] = 2 - CartanMatrix.A 3 ∧
      B3_167.submatrix ![6, 8, 9] ![6, 8, 9] = 2 - CartanMatrix.A 3 ∧
      (∀ i : Fin 4, B3_167 10 (red i) = 0 ∧ B3_167 (red i) 10 = 0) ∧
      (∀ i : Fin 3, B3_167 14 (![6, 8, 9] i) = 0 ∧ B3_167 (![6, 8, 9] i) 14 = 0) := by
  decide +kernel

/-- **The quarks of chapter 7, in one statement.** -/
theorem quark_dynkin :
    (∀ i j, colour i ≠ 3 → colour i = colour j → i ≠ j → B167 i j = 0) ∧
      colourGraph.submatrix ![2, 1, 3, 4, 5, 10] ![2, 1, 3, 4, 5, 10] = 2 - CartanMatrix.A 6 ∧
      colourGraph.submatrix ![4, 8, 7, 6] ![4, 8, 7, 6] = 2 - CartanMatrix.A 4 ∧
      Edge (CartanMatrix.A 6) (2 * cos (π / 7)) ∧ Edge (CartanMatrix.A 4) (2 * cos (π / 5)) ∧
      Edge (CartanMatrix.A 3) (2 * cos (π / 4)) ∧
      B167.map (Int.cast : ℤ → ℝ) *ᵥ goldVec φ = (2 * cos (4 * π / 5)) • goldVec φ ∧
      B167.map (Int.cast : ℤ → ℝ) *ᵥ goldVec ψ = (2 * cos (2 * π / 5)) • goldVec ψ ∧
      2 * cos (2 * π / 5) - 2 * cos (4 * π / 5) = √5 := by
  obtain ⟨c4, c2⟩ := golden_coxeter
  refine ⟨colour_proper, red_green_dynkin.1, red_blue_dynkin.1, edge_A6, edge_A4, edge_A3, ?_, ?_, golden_gauss.2.2⟩
  · rw [← c4]; exact (golden_eigen goldenRatio_sq).1
  · rw [← c2]; exact (golden_eigen goldenConj_sq).1

end RH.ThesisCh7
