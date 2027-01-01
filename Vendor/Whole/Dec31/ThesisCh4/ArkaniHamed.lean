import Vendor.Whole.Dec25.PositiveGeometry.AssociahedronHecke
import Vendor.FLT.P2M.Sol.S_ModularCurve_two_mul_card_orbitRelQuotient_zpowers_S_gamma0_eq
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Chapter 4 (September) and Arkani-Hamed's amplitudes: two joins

Tom, 2026-12-31: "what about nima's stuff", then "Wire them here".

**1. The cosmohedron correspondence (ch. 4, receipt 137).** The chapter records `C₃ = 5`, `C₄ = 14`, `C₇ = 429 = 3·143` and calls
the link between the associahedron and the Brandt modules "a proposed correspondence: a face-lattice map preserving incidence
has not been supplied by these counts". The tree's `RH.PositiveGeometry.faces_weight_eq_moment` is such a statement on the whole face
lattice: `Σ_F (q − 1)^{dim F}` over the faces of the associahedron is the `n`-th Sato–Tate moment of the Hecke weight
`q + 1 − 2√q cos θ`. Here it is taken to `q = 1`, where only the vertices survive:
* `vertices_eq_catalan`: the associahedron of the `(n + 2)`-gon has `catalan n` vertices (`gen 0 n = catalan n`, from the tree's
  recursions `gen_succ`, `genR_succ` and Mathlib's `catalan_succ'`).
* `catalan_eq_moment`: `catalan (n + 1) = ∫₀^π (2 − 2 cos θ)^n (2/π) sin²θ dθ`, the moment of the Hecke weight at `q = 1`
  against the tree's Haar density `RH.HeckeAngleLaw.haar`.
* `chapter_catalans`: `5`, `14`, `429` are the vertex counts for the pentagon, the hexagon and the 9-gon.
So the chapter's three numbers are the `q = 1` end of the same Sato–Tate law that carries the Brandt spectra; the map the chapter
asked for is the weighting of the face lattice, not a count.

**2. Finite spin (ch. 4 §4.1.9, seam item (xix); Arkani-Hamed–Huang–Huang, Arkani-Hamed–Huang–O'Connell).**
* `finite_spin_log`: for `S > 0`, `|x| ≤ S`, `|2S·log(1 + x/(2S)) − (x − x²/(4S))| ≤ |x|³/(2S²)`, from Mathlib's
  `Real.abs_log_sub_add_sum_range_le`.
* `finite_spin_three`: at `S = 3` the denominators are `6` and `12`.
* `corner_rotation_order`, `corner_rotation_sq_order`: `ST` has order `6` in `SL₂(ℤ)` (joined to FLT's `orderOf_ST`), and
  `(ST)²` order `3`: the `2S` and `S` of the chapter as orders at the isotropic corner.
The third order, `|SL₂(ℤ)^ab| = 12` (the `4S`), is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh4.ArkaniHamed

open Finset Real RH.PositiveGeometry

/-- At weight `0` the remainders and the dissections agree. -/
theorem genR_zero_eq (n : ℕ) : genR 0 n = gen 0 n := by
  cases n with
  | zero => rw [genR_zero, gen_zero]
  | succ n => rw [genR_succ]; ring

/-- **The associahedron of the `(n + 2)`-gon has `catalan n` vertices**, in the weighted form `Σ_F 0^{dim F}`. -/
theorem gen_zero_eq_catalan (n : ℕ) : gen 0 n = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [gen_zero, catalan_zero]; norm_num
    | succ n =>
      rw [gen_succ, catalan_succ', Nat.cast_sum]
      refine sum_congr rfl fun ij hij => ?_
      have h := mem_antidiagonal.mp hij
      rw [genR_zero_eq, ih ij.1 (by omega), ih ij.2 (by omega), Nat.cast_mul]

/-- `Σ_F 0^{dim F}` counts the faces of dimension zero, the vertices. -/
theorem gen_zero_eq_card (n : ℕ) : gen 0 n = ((faces n).filter (fun F => F.dim = 0)).card := by
  rw [gen, Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun F _ => ?_
  rcases Nat.eq_zero_or_pos F.dim with h | h
  · simp [h]
  · simp [h.ne', zero_pow h.ne']

/-- **Vertices of the associahedron = Catalan.** -/
theorem vertices_eq_catalan (n : ℕ) : ((faces n).filter (fun F => F.dim = 0)).card = catalan n := by
  exact_mod_cast (gen_zero_eq_card n).symm.trans (gen_zero_eq_catalan n)

/-- **Catalan numbers are the Sato–Tate moments of the Hecke weight at `q = 1`.** -/
theorem catalan_eq_moment (n : ℕ) :
    (catalan (n + 1) : ℝ) = ∫ θ in (0 : ℝ)..π, (2 - 2 * Real.cos θ) ^ n * RH.HeckeAngleLaw.haar θ := by
  have h := faces_weight_eq_moment (q := 1) (by norm_num) n
  have hl : ∑ F ∈ faces (n + 1), ((1 : ℝ) - 1) ^ F.dim = gen 0 (n + 1) := by simp [gen]
  rw [hl, gen_zero_eq_catalan] at h
  rw [h]
  congr 1
  funext θ
  simp only [LadderGap.rotEnergy, Real.sqrt_one]
  ring

/-- The chapter's three Catalan numbers, as vertex counts of the associahedra of the 5-, 6- and 9-gon. -/
theorem chapter_catalans :
    ((faces 3).filter (fun F => F.dim = 0)).card = 5 ∧ ((faces 4).filter (fun F => F.dim = 0)).card = 14 ∧
      ((faces 7).filter (fun F => F.dim = 0)).card = 429 ∧ 429 = 3 * 143 := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> rw [vertices_eq_catalan, catalan_eq_centralBinom_div] <;> rfl

/-- **Finite-spin exponentiation.** `2S·log(1 + x/(2S)) = x − x²/(4S) + O(x³)`, with the constant. -/
theorem finite_spin_log {S x : ℝ} (hS : 0 < S) (hx : |x| ≤ S) :
    |2 * S * Real.log (1 + x / (2 * S)) - (x - x ^ 2 / (4 * S))| ≤ |x| ^ 3 / (2 * S ^ 2) := by
  set y : ℝ := -x / (2 * S) with hy
  have hay : |y| = |x| / (2 * S) := by
    rw [hy, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * S)]
  have hy2 : |y| ≤ 1 / 2 := by
    rw [hay, div_le_iff₀ (by positivity)]; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := y) (by linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h1 : 1 - y = 1 + x / (2 * S) := by rw [hy]; ring
  rw [h1] at h
  have hb : |y| ^ (2 + 1) / (1 - |y|) ≤ 2 * |y| ^ 3 := by
    rw [div_le_iff₀ (by linarith), show (2 : ℕ) + 1 = 3 from rfl]
    have : 0 ≤ |y| ^ 3 := by positivity
    nlinarith
  have key : 2 * S * Real.log (1 + x / (2 * S)) - (x - x ^ 2 / (4 * S)) =
      2 * S * ((0 + y ^ ((0 : ℕ) + 1) / (((0 : ℕ) : ℝ) + 1) + y ^ ((1 : ℕ) + 1) / (((1 : ℕ) : ℝ) + 1)) +
        Real.log (1 + x / (2 * S))) := by
    have hS0 : S ≠ 0 := hS.ne'
    generalize Real.log (1 + x / (2 * S)) = L
    rw [hy]; push_cast; field_simp; ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * S)]
  calc 2 * S * |_| ≤ 2 * S * (2 * |y| ^ 3) := by gcongr; exact h.trans hb
    _ = |x| ^ 3 / (2 * S ^ 2) := by rw [hay]; field_simp

/-- At the framework's spin `S = 3`: base `2S = 6`, Gaussian scale `4S = 12`. -/
theorem finite_spin_three {x : ℝ} (hx : |x| ≤ 3) :
    |6 * Real.log (1 + x / 6) - (x - x ^ 2 / 12)| ≤ |x| ^ 3 / 18 := by
  have h := finite_spin_log (S := 3) (by norm_num) hx
  norm_num at h ⊢
  exact h

/-- `2S = 6`: the order of `ST`, the stabiliser of the corner `ρ` in `SL₂(ℤ)` (FLT's `orderOf_ST`). -/
theorem corner_rotation_order : orderOf (ModularGroup.S * ModularGroup.T) = 6 :=
  P2MW.S_ModularCurve_two_mul_card_orbitRelQuotient_zpowers_S_gamma0_eq.EllipticCount.orderOf_ST

/-- `S = 3`: the order of `(ST)²`, the three-fold rotation at the corner. -/
theorem corner_rotation_sq_order : orderOf ((ModularGroup.S * ModularGroup.T) ^ 2) = 3 := by
  rw [orderOf_pow_of_dvd (by norm_num) (by rw [corner_rotation_order]; norm_num), corner_rotation_order]

end RH.ThesisCh4.ArkaniHamed
