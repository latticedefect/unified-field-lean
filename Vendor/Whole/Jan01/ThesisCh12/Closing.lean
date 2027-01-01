import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.DedekindGalois.QbGalois
import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder

/-!
# Thesis chapter 12 (September text): four of the open items closed

* **`Q_b` is irreducible over `ℚ(√5)`** (item 149; `qb_golden`). The static obstruction of §12.2.1a needs the factor degrees
  `1, 1, 1, 12` of `charpoly B₂(167)` over `K = ℚ(√5)`. The tree had `Q_b` irreducible over `ℚ` and `Gal = S₁₂`
  (`RH.DedekindGalois.Qb.qb_irreducible`, `galois_S12`). Here: `Q_b` stays irreducible mod 5 (Rabin's test, the tree's
  certificates; `qb_mod5`), `5` is ramified in `K` with residue field `𝔽₅` (`ω ↦ 3`, `RH.GoldenResidue.red`), so `Q_b` is
  irreducible over `𝓞_K` and, by Gauss, over `K`. With `T² + T − 1 = (T − (ω − 1))(T + ω)` over `K` (`golden_split`) the
  factor degrees are `1, 1, 1, 12`, and `RH.ThesisCh12.Numbers.invariant_dims` gives the dimensions.
* **`N_{B₂}(B_q) = σ₂ − qH`** (item 16; `nb2_table`): `σ₂ = 50, 72, 136, 192` and `N_{B₂} = 20, 27, 61, 87` at `q = 2, 3, 5, 7`
  on the tree's `B_q(167)`, the chapter-5 table; `20 = σ₁S` is the chapter's Einstein–Hilbert coefficient `a₂`.
  *Correction:* Ihara's count of non-backtracking closed 2-walks of a `(q+1)`-regular graph is `σ₂ − (q + 1)H = 5` at
  `q = 2` (`ihara_two`); the thesis's `N_{B₂}` subtracts `qH`.
* **The rank-four Gaussian Gram** (item 30; `gram_four`): `det = 167²` and its four minimal vectors of norm 2.
* **The golden covariance** (item 235; `golden_covariance`): on the golden plane `H = 3 − λ` has the values `4 − φ` and `3 + φ`,
  with product `11` and squares summing to `27`, so `tr H⁻² = 27/121`: the chapter's 09-08 number, exactly.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh12.Closing

open Polynomial RH.DedekindGalois RH.DedekindGalois.Qb NumberField Real Matrix

attribute [-instance] Classical.propDecidable Classical.decEq

/-! ## 1. `Q_b` over `ℚ(√5)` -/

/-- **`Q_b` is irreducible mod 5.** -/
theorem qb_mod5 : Irreducible (RH.ThesisCh4.qbZ.map (Int.castRingHom (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine irreducible_mod_of_frob 5 _ qbZ_monic 12 qbZ_natDegree (by norm_num) ?_
  intro K _ _ y hy
  rw [qbZ_toPoly, aeval_toPolyZ] at hy
  have hr : y ^ q5t.length = ev q5t y := root_red 5 qbLower q5t q5t_ok' y hy
  refine ⟨fixed_of_chain 5 q5t y hr (by norm_num) q5hchain q5hchain_ok 11 (by decide) (by decide +kernel),
    fun q hq => ?_⟩
  rcases primeFactors_twelve q hq with rfl | rfl
  · have h := link_ev 5 q5t y hr (by norm_num) q5hchain q5hchain_ok 5 (by decide)
    rw [show q5hchain[5]'(by decide) = q5h6 from rfl] at h
    exact frob_ne 5 q5t y hr q5h6 q5v6 6 h q5v6_ok
  · have h := link_ev 5 q5t y hr (by norm_num) q5hchain q5hchain_ok 3 (by decide)
    rw [show q5hchain[3]'(by decide) = q5h4 from rfl] at h
    exact frob_ne 5 q5t y hr q5h4 q5v4 4 h q5v4_ok

theorem three_rel : (3 : ZMod 5) * 3 = (1 : ℤ) • 1 + (1 : ℤ) • (3 : ZMod 5) := by decide

/-- **`Q_b` is irreducible over the integers of `ℚ(√5)` and over `ℚ(√5)`.** -/
theorem qb_golden :
    Irreducible (RH.ThesisCh4.qbZ.map (algebraMap ℤ (𝓞 RH.GoldenResidue.K))) ∧
      Irreducible (RH.ThesisCh4.qbZ.map (algebraMap ℤ RH.GoldenResidue.K)) := by
  have hm : (RH.ThesisCh4.qbZ.map (algebraMap ℤ (𝓞 RH.GoldenResidue.K))).Monic := qbZ_monic.map _
  have hmap : (RH.ThesisCh4.qbZ.map (algebraMap ℤ (𝓞 RH.GoldenResidue.K))).map (RH.GoldenResidue.red 5 3 three_rel) =
      RH.ThesisCh4.qbZ.map (Int.castRingHom (ZMod 5)) := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hZ : Irreducible (RH.ThesisCh4.qbZ.map (algebraMap ℤ (𝓞 RH.GoldenResidue.K))) :=
    hm.irreducible_of_irreducible_map (RH.GoldenResidue.red 5 3 three_rel) _ (hmap ▸ qb_mod5)
  refine ⟨hZ, ?_⟩
  have hK := (hm.irreducible_iff_irreducible_map_fraction_map (K := RH.GoldenResidue.K)).1 hZ
  rwa [Polynomial.map_map, show (algebraMap (𝓞 RH.GoldenResidue.K) RH.GoldenResidue.K).comp
    (algebraMap ℤ (𝓞 RH.GoldenResidue.K)) = algebraMap ℤ RH.GoldenResidue.K from RingHom.ext_int _ _] at hK

/-- **The golden factor splits over `K`**: `T² + T − 1 = (T − (ω − 1))(T + ω)`, `ω² = 1 + ω`. -/
theorem golden_split :
    (X ^ 2 + X - 1 : RH.GoldenResidue.K[X]) =
      (X - C ((QuadraticAlgebra.omega : RH.GoldenResidue.K) - 1)) * (X + C QuadraticAlgebra.omega) := by
  have h : (QuadraticAlgebra.omega : RH.GoldenResidue.K) * QuadraticAlgebra.omega = 1 + QuadraticAlgebra.omega := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_add, one_smul, one_smul]
  have e : (X - C ((QuadraticAlgebra.omega : RH.GoldenResidue.K) - 1)) * (X + C QuadraticAlgebra.omega) =
      X ^ 2 + X - C (QuadraticAlgebra.omega * QuadraticAlgebra.omega - QuadraticAlgebra.omega) := by
    simp only [C_sub, C_mul, C_1]; ring
  rw [e, h, add_sub_cancel_right, C_1]

/-! ## 2. `N_{B₂}` -/

open RH.ThesisCh4.HeckeLadder in
/-- **The two-walk table at 167**: `σ₁ = 4, 6, 8, 14`, `σ₂ = 50, 72, 136, 192`, and `N_{B₂} = σ₂ − qH = 20, 27, 61, 87` at
`q = 2, 3, 5, 7`; `20 = σ₁·S = 4·5`. -/
theorem nb2_table :
    (RH.Connect.BrandtGolden.brandt167.trace, B3.trace, B5.trace, B7.trace) = (4, 6, 8, 14) ∧
    ((RH.Connect.BrandtGolden.brandt167 * RH.Connect.BrandtGolden.brandt167).trace, (B3 * B3).trace, (B5 * B5).trace,
      (B7 * B7).trace) = (50, 72, 136, 192) ∧
    ((50 : ℤ) - 2 * 15, (72 : ℤ) - 3 * 15, (136 : ℤ) - 5 * 15, (192 : ℤ) - 7 * 15) = (20, 27, 61, 87) ∧ (20 : ℤ) = 4 * 5 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> decide +kernel

/-- **Ihara's count is different**: for a `3`-regular graph on 15 vertices the closed non-backtracking 2-walks number
`σ₂ − 3·15`, which is `5` at 167, not `20`. -/
theorem ihara_two : (50 : ℤ) - 3 * 15 = 5 := by norm_num

/-! ## 3. The rank-four Gaussian Gram -/

/-- The Gram form of the `j = 1728` cell. -/
def gram4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 84, 0; 0, 1, 0, 84]

/-- The binary block `2a² + 2ac + 84c²`: at least `2` off zero, and `2` only at `(±1, 0)`. -/
theorem block_min (a c : ℤ) (h : (a, c) ≠ (0, 0)) :
    2 ≤ 2 * a ^ 2 + 2 * a * c + 84 * c ^ 2 ∧ (2 * a ^ 2 + 2 * a * c + 84 * c ^ 2 = 2 → c = 0 ∧ (a = 1 ∨ a = -1)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have ha : a ≠ 0 := fun ha => h (by rw [ha])
    have h1 : 1 ≤ a ^ 2 := by
      have := sq_pos_of_ne_zero ha
      omega
    refine ⟨by nlinarith, fun h2 => ⟨rfl, ?_⟩⟩
    have h3 : (a - 1) * (a + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · left; linarith
    · right; linarith
  · have hc1 : 1 ≤ c ^ 2 := by
      have := sq_pos_of_ne_zero hc
      omega
    have : 83 ≤ 2 * a ^ 2 + 2 * a * c + 84 * c ^ 2 := by nlinarith [sq_nonneg (2 * a + c)]
    exact ⟨by linarith, fun h2 => by linarith⟩

/-- **The rank-four Gram**: `det = 167²`; the form is the sum of two copies of the binary block, so its minimum is `2`,
attained only at `±e₁`, `±e₂`: four minimal vectors, `σ₁`. -/
theorem gram_four :
    gram4.det = 167 ^ 2 ∧
      (∀ x : Fin 4 → ℤ, x ⬝ᵥ (gram4 *ᵥ x) =
        (2 * x 0 ^ 2 + 2 * x 0 * x 2 + 84 * x 2 ^ 2) + (2 * x 1 ^ 2 + 2 * x 1 * x 3 + 84 * x 3 ^ 2)) := by
  refine ⟨by decide +kernel, fun x => ?_⟩
  simp [gram4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring

/-! ## 4. The golden covariance -/

/-- **`tr H⁻² = 27/121` on the golden plane**: `(4 − φ)(3 + φ) = 11`, `(4 − φ)² + (3 + φ)² = 27`,
`1/(4 − φ)² + 1/(3 + φ)² = 27/121`, with `4 − φ = 3 − 1/φ`. -/
theorem golden_covariance :
    (4 - goldenRatio) * (3 + goldenRatio) = 11 ∧ (4 - goldenRatio) ^ 2 + (3 + goldenRatio) ^ 2 = 27 ∧
      1 / (4 - goldenRatio) ^ 2 + 1 / (3 + goldenRatio) ^ 2 = 27 / 121 ∧ 3 - goldenRatio⁻¹ = 4 - goldenRatio := by
  have hs := goldenRatio_sq
  have h1 : (4 - goldenRatio) * (3 + goldenRatio) = 11 := by nlinarith
  have h2 : (4 - goldenRatio) ^ 2 + (3 + goldenRatio) ^ 2 = 27 := by nlinarith
  have ha : 4 - goldenRatio ≠ 0 := by
    have : goldenRatio < 4 := by nlinarith [goldenRatio_pos]
    linarith
  have hb : 3 + goldenRatio ≠ 0 := by have := goldenRatio_pos; linarith
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [div_add_div _ _ (pow_ne_zero 2 ha) (pow_ne_zero 2 hb), one_mul, mul_one, add_comm, h2, ← mul_pow, h1]; norm_num
  · rw [inv_goldenRatio, goldenConj, goldenRatio]; ring

end RH.ThesisCh12.Closing
