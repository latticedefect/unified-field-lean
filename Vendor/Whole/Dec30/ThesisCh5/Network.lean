import Definitions.Def_RH_Thesis_Framework_Brandt
import Vendor.Nov01.Connect167
import Vendor.Nov01.GoldenFive
import Vendor.Nov01.Ramanujan167
import Vendor.Nov01.RicciBrandt.Ricci167
import Vendor.Whole.Dec30.ThesisCh5.Family

/-!
# Thesis chapter 5 on the actual network: the Φ₂-correspondence, the Frobenius flip, the band and the Hagedorn margin

Tom, 2026-12-30: "anything else with chapter 5 connections with new or existing lean here".

Joins 533 and 537 state the chapter's energy physics for any mode in Deligne's band `|a| ≤ 2√q`. The tree already had the
chapter's operator itself in Lean (Nov 1), under several frozen copies, and none of it was joined to the chapter:
* the 15 supersingular `j`-invariants of 167 over `𝔽₁₆₇[i]`;
* `B₂(167)` as their `Φ₂`-correspondence;
* Frobenius as a symmetry;
* the golden vectors;
* graph RH;
* the gap of the symmetrised Laplacian.

This file makes the copies one matrix and puts the chapter's statements on it.

**Used by name.**
* `RH.Thesis.FLT167`: `brandt167_eq_card_isoNbr_vendored`, `fibrePoly_phiTwo_ssJ_vendored` (FLT's `Φ₂(jᵢ, Y)` factors over
  the `j`'s with multiplicities `B_ij`), `brandt167_frob_invariant_vendored`.
* `RH.Thesis.GoldenFive`: `brandt167_gold1_vendored`, `brandt167_gold2_vendored`.
* `RH.Thesis.Ramanujan167`: `brandt167_ramanujan_vendored` (`λ² ≤ 8`), `brandt167_ihara_rh_vendored` (every photon-free
  Ihara root has `|u|² = ½`).
* `YangMills.level167_two` (the half-step family at `(167, 2)`); join 533's `photon_first`, through `Family.lean`.
* `RH.Thesis.RicciBrandt167.L167_gap_quad` (`3I − A` is at least `3 − 2√2` on the photon-orthogonal complement).
* `RH.Thesis.RicciClip.H167_ker_eq_span_photon`.

**What is proved here.**
* **`same_matrix`**: the frozen `brandt167` of the Ramanujan, Golden and FLT files and the `B167` of the thesis's Brandt
  file (the one the chapter 5 page reads) are one matrix.
* **`is_isogeny_graph`**, **`phi_two_correspondence`**: row `i` of `B167` counts the `Φ₂`-neighbours of the `i`-th
  supersingular `j`-invariant, and `Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{B_ij}` over `𝔽₁₆₇[i]`. Chapter 5 §5.1, Deuring's construction,
  on the actual curves.
* **`frobenius_symmetry`**: Frobenius on the `j`'s, the permutation `(4 6)(7 8)`, is a symmetry of `B167`.
* **`golden_is_frobenius_odd`**: the two golden vectors `e₄ − e₆` and `e₇ − e₈` are odd under Frobenius;
  `B167` maps them as `(x, y) ↦ (y, x − y)` up to sign (`B(e₄ − e₆) = −(e₇ − e₈)`, `B(e₇ − e₈) = −(e₄ − e₆) − (e₇ − e₈)`);
  and `B² + B − 1` kills both. Chapter 5 §5.3.3 and the Frobenius-flip addendum, on the actual matrix.
* **`cusp_in_band`**: every photon-free eigenvalue of `B₂(167)` has `|λ| ≤ 2√2`, from the kernel-checked certificate
  `brandt167_ramanujan_vendored` (`λ² ≤ 8`, an exact LDL factorisation over `ℚ`). Graph RH is a consequence of that
  certificate, not its source. (The first version of this file derived the bound back from graph RH, a fourth copy of one
  fact; corrected 2026-12-30.)
* **`family_is_network`**: the framework's half-step family `level167_two` counts with this matrix, so `Family.lean`'s
  `photon_first_167` and the statements here are about one object.
* **`photon_first_network`**: join 533's `photon_first` on the actual network: `1 − λ/3 ≥ (√2 − 1)²/3` for every
  photon-free mode.
* **`hagedorn_margin_network`**: at the photon's Hagedorn point the holonomy Hessian `(3I − A)/3` is at least
  `1 − 2√2/3 = 0.0572` on the photon-orthogonal complement. This is chapter 5 item (x) as an operator inequality on `ℝ¹⁵`.
* **`network`**: all of it in one statement, with the photon as the only zero mode of `H`.

**What it teaches.**
* The chapter's three sectors are made of the curves' own arithmetic. The photon is the constant vector on the fifteen
  `j`-invariants. The golden pair is the two Frobenius-odd vectors on the four `j`'s outside `𝔽₁₆₇` (`88 ± 22i`, `79 ± 27i`).
  It is golden because `B` hops between the two odd vectors with one edge (`7 — 8`) joining a curve to its own conjugate.
* Joins 533 and 537 hold for the network itself, not only for an abstract mode in the band: no cusp mode of the 167
  network condenses before the photon, and none has a real horizon.

**What it is not.** The identification of `isoNbr` with isogenies is through FLT's `Φ₂` (the modular polynomial), not
through an elliptic-curve isogeny API. `cusp_in_band` gives `≤`, not the strict `2.639 < 2√2` that the computed spectrum shows. The 167-only facts (`Φ₂`,
Frobenius, the golden vectors) stay here; the statements that hold for every Ramanujan family are in `Family.lean`.

**Triviality check.**
* `same_matrix` and the golden actions are finite checks on 15 × 15 integer data.
* `cusp_in_band` is the certificate with a square root; `photon_first_network` is join 533's `photon_first` applied to it.
* The margin is `L167_gap_quad` divided by 3.
* The content is the joining: the tree's Lean of the actual curves now carries the chapter's statements.
-/

set_option autoImplicit false

namespace RH.ThesisCh5

open Matrix
open RH.Thesis.Framework.Brandt (B167)

/-- **The frozen copies of `B₂(167)` are one matrix.** -/
theorem same_matrix : RH.Thesis.Ramanujan167.brandt167 = B167 ∧ RH.Thesis.GoldenFive.brandt167 = B167 := by
  constructor <;> decide +kernel

/-- **The chapter's operator is the 2-isogeny graph of the supersingular curves at 167**: row `i` counts the
`Φ₂`-neighbours of the `i`-th supersingular `j`-invariant. -/
theorem is_isogeny_graph (i j : Fin 15) :
    B167 i j = ((Finset.univ.filter fun l => RH.Thesis.FLT167.isoNbr i l = j).card : ℤ) := by
  rw [← same_matrix.1]
  exact RH.Thesis.FLT167.brandt167_eq_card_isoNbr_vendored i j

/-- **`Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{B_ij}`** over `𝔽₁₆₇[i]`, on the 15 supersingular `j`-invariants. -/
theorem phi_two_correspondence (i : Fin 15) :
    ModularCurve.fibrePoly ModularCurve.phiTwo (RH.Thesis.FLT167.ssJ i) =
      ∏ j, (Polynomial.X - Polynomial.C (RH.Thesis.FLT167.ssJ j)) ^ (B167 i j).toNat := by
  rw [← same_matrix.1]
  exact RH.Thesis.FLT167.fibrePoly_phiTwo_ssJ_vendored i

/-- **Frobenius is a symmetry of the operator.** -/
theorem frobenius_symmetry (i j : Fin 15) :
    B167 (RH.Thesis.Ramanujan167.frob167 i) (RH.Thesis.Ramanujan167.frob167 j) = B167 i j := by
  rw [← same_matrix.1]
  exact RH.Thesis.FLT167.brandt167_frob_invariant_vendored i j

/-- **The golden sector is the Frobenius-odd sector**: the two golden vectors change sign under Frobenius, `B167` acts on
them as `(x, y) ↦ (y, x − y)` up to sign, and `B² + B − 1` kills both. -/
theorem golden_is_frobenius_odd :
    (∀ i, RH.Thesis.GoldenFive.gold1 (RH.Thesis.Ramanujan167.frob167 i) = -RH.Thesis.GoldenFive.gold1 i) ∧
      (∀ i, RH.Thesis.GoldenFive.gold2 (RH.Thesis.Ramanujan167.frob167 i) = -RH.Thesis.GoldenFive.gold2 i) ∧
      B167 *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold2 ∧
      B167 *ᵥ RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold1 - RH.Thesis.GoldenFive.gold2 ∧
      (B167 * B167 + B167 - 1) *ᵥ RH.Thesis.GoldenFive.gold1 = 0 ∧
      (B167 * B167 + B167 - 1) *ᵥ RH.Thesis.GoldenFive.gold2 = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [← same_matrix.2]; exact RH.Thesis.GoldenFive.brandt167_gold1_vendored
  · rw [← same_matrix.2]; exact RH.Thesis.GoldenFive.brandt167_gold2_vendored

/-- **Every photon-free eigenvalue of `B₂(167)` lies in Deligne's band**, `|λ| ≤ 2√2`, from graph RH. -/
theorem cusp_in_band (v : Fin 15 → ℝ) (lam : ℝ) (hv : B167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) : |lam| ≤ 2 * √2 := by
  rw [← same_matrix.1] at hv
  have h := RH.Thesis.Ramanujan167.brandt167_ramanujan_vendored v lam hv hperp hne
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [← h8]
  exact Real.abs_le_sqrt h

/-- **The level-167 half-step family is this matrix**: `level167_two`, the framework's family at `(167, 2)`, counts with
`B₂(167)`. -/
theorem family_is_network (i j : Fin 15) : ((YangMills.level167_two.count i j : ℕ) : ℤ) = B167 i j := by
  have h : (Matrix.of fun i j => ((YangMills.brandt167 i j : ℕ) : ℤ) : Matrix (Fin 15) (Fin 15) ℤ) = B167 := by
    decide +kernel
  show ((YangMills.brandt167 i j : ℕ) : ℤ) = B167 i j
  exact congrFun (congrFun h i) j

/-- **The photon condenses first on the actual network**: join 533's `photon_first` at `q = 2`, its hypothesis discharged by
`cusp_in_band`. -/
theorem photon_first_network (v : Fin 15 → ℝ) (lam : ℝ) (hv : B167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) :
    (√2 - 1) ^ 2 / 3 ≤ 1 - lam / 3 ∧ 0 < (√2 - 1) ^ 2 / 3 := by
  have h := photon_first (q := 2) (by norm_num) (cusp_in_band v lam hv hperp hne)
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
  exact h

/-- **The Hagedorn margin on the actual network**: the holonomy Hessian `(3I − A)/3` at the photon's point is at least
`1 − 2√2/3` on the photon-orthogonal complement. -/
theorem hagedorn_margin_network (w : Fin 15 → ℝ) (hp : RH.Thesis.RicciBrandt167.m167 ⬝ᵥ w = 0) :
    (1 - 2 * √2 / 3) * (w ⬝ᵥ w) ≤ 1 / 3 * (w ⬝ᵥ (RH.Thesis.RicciBrandt167.L167 *ᵥ w)) := by
  have h := RH.Thesis.RicciBrandt167.L167_gap_quad w hp
  have e : (1 - 2 * √2 / 3) * (w ⬝ᵥ w) = 1 / 3 * ((3 - 2 * √2) * (w ⬝ᵥ w)) := by ring
  rw [e]
  linarith

/-- **Chapter 5 on the actual network**, in one statement:
* the `Φ₂`-correspondence;
* the Frobenius symmetry;
* the golden pair as the odd sector;
* every cusp eigenvalue in the band;
* the Hagedorn margin;
* the photon as the only zero mode of `H`. -/
theorem network :
    (∀ i, ModularCurve.fibrePoly ModularCurve.phiTwo (RH.Thesis.FLT167.ssJ i) =
        ∏ j, (Polynomial.X - Polynomial.C (RH.Thesis.FLT167.ssJ j)) ^ (B167 i j).toNat) ∧
      (∀ i j, B167 (RH.Thesis.Ramanujan167.frob167 i) (RH.Thesis.Ramanujan167.frob167 j) = B167 i j) ∧
      (B167 *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold2 ∧
        B167 *ᵥ RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold1 - RH.Thesis.GoldenFive.gold2) ∧
      (∀ (v : Fin 15 → ℝ) (lam : ℝ), B167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v →
        (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0 → v ≠ 0 → |lam| ≤ 2 * √2) ∧
      (∀ w : Fin 15 → ℝ, RH.Thesis.RicciBrandt167.m167 ⬝ᵥ w = 0 →
        (1 - 2 * √2 / 3) * (w ⬝ᵥ w) ≤ 1 / 3 * (w ⬝ᵥ (RH.Thesis.RicciBrandt167.L167 *ᵥ w))) ∧
      (∀ v, RH.Thesis.RicciClip.H167 v = 0 → ∃ c : ℝ, v = c • RH.Thesis.RicciClip.photonEuclid) :=
  ⟨phi_two_correspondence, frobenius_symmetry, ⟨golden_is_frobenius_odd.2.2.1, golden_is_frobenius_odd.2.2.2.1⟩,
    cusp_in_band, hagedorn_margin_network, RH.Thesis.RicciClip.H167_ker_eq_span_photon⟩

end RH.ThesisCh5
