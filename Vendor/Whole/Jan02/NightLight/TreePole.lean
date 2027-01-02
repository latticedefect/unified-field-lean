import Vendor.Whole.Jan02.NightLight.PrimeSteps
import Vendor.Whole.Jan02.NightQuantum.LeadingTrees
import Vendor.Whole.Jan01.NetworkTrees.Trees167

/-!
# The class number formula of a network: where the product over its prime walks has its pole, the coefficient counts its trees

Tom's §5.5.5: the network has a zeta function, the product over its prime walks, with its pole at light.

**What the tree had**, used by name. The product over the prime walks is `1/det(1 − zB)` (`RH.NightLight.PrimeWalkCount.prime_product`). The first coefficient of `det(X + N − B)` at `X = 0`, where light is, is the number of rooted spanning trees (`RH.NightQuantum.LeadingTrees.leading_is_trees`, with Kirchhoff's theorem `RH.NetworkTrees.matrix_tree`).
At 167 the trees are 90387 (`RH.NetworkTrees.Level167.all_trees`).

Let a network have `k` places and `N` ways out of each.

* **`det_factor`**: `det(1 − zB) = (1 − Nz) · z^{k−1} · R(1/z − N)`, where `R` is a polynomial with `R(0)` the number of rooted spanning trees.
* **`tree_pole`**: if there is a spanning tree, `(1 − Nz)/det(1 − zB) → N^{k−1}/#trees` as `z → 1/N`. **`primes_count_trees`**: so, as `z` comes up to `1/N`, `(1 − Nz) ∏_d (1 − z^d)^{−π_d} → N^{k−1}/#trees`, the product over the prime walks.
* **`pole_167`**: at 167 that is `3¹⁴/90387`. **`bosons_at_light`**: and the bosons' sum over all fields grows there as `Z² (1 − 3z) → (2π)¹⁵ · 3¹⁴/(90387 ∏ mᵢ)`.

**What it teaches.** The prime walks know how many trees the network has: where their product breaks down, the strength of the pole is one over the number of trees. At that point light costs nothing, and the bosons' sum diverges by light alone.

**Beside the number fields.** In `RH.NightQuantum.WarmIdeals.freezes` the sum over the ideals of a number field has its pole at 1, with the class number, the regulator and the discriminant in the coefficient; `RH.NightQuantum.CyclotomicResidue` has it as a product over characters. This is the finite case beside them: primes, a product, a pole, and a count in the coefficient. Nothing joins them in Lean.

**Triviality check.** A factor of a determinant and its value at one point. The two theorems it puts together are the tree's.

**What it is not.** For a network with no spanning tree nothing is said.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.TreePole

open Finset Matrix Polynomial Filter Topology RH.NetworkTrees RH.NightQuantum.LeadingTrees RH.NightLight.PrimeWalks RH.NightLight.PrimeWalkCount
open RH.Thesis.Framework.Brandt (B167)
open RH.Thesis.Ramanujan167 (mass167)

variable {k N : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)

/-- The determinant about light without its factor there. -/
def R (N : ℕ) : ℝ[X] := ((D B (N : ℤ)).map (Int.castRingHom ℝ)).divX

theorem D_eval (N : ℕ) (w : ℝ) : ((D B (N : ℤ)).map (Int.castRingHom ℝ)).eval w = ((w + N) • (1 : Matrix (Fin k) (Fin k) ℝ) - B.map (Int.cast : ℤ → ℝ)).det := by
  have c : ∀ m : ℤ, eval₂ (Int.castRingHom ℝ) w ((m : ℤ) : ℤ[X]) = (m : ℝ) := fun m => by
    rw [← map_intCast (C : ℤ →+* ℤ[X]) m, eval₂_C]; simp
  rw [eval_map, ← coe_eval₂RingHom, D, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, c]

variable {B}

/-- **The determinant and its factor at light.** -/
theorem det_factor [NeZero k] (hrow : ∀ i, ∑ j, B i j = N) :
    (R B N).eval 0 = ((∑ j, treeCount B j : ℤ) : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → (1 - z • B.map (Int.cast : ℤ → ℝ)).det = (1 - N * z) * (z ^ (k - 1) * (R B N).eval (z⁻¹ - N)) := by
  constructor
  · rw [← coeff_zero_eq_eval_zero, R, coeff_divX, coeff_map, zero_add, leading_is_trees B (N : ℤ) hrow]; rfl
  · intro z hz
    have h0 : ((D B (N : ℤ)).map (Int.castRingHom ℝ)).coeff 0 = 0 := by rw [coeff_map, centre_zero B (N : ℤ) hrow, map_zero]
    have h1 := congrArg (eval (z⁻¹ - N)) (divX_mul_X_add ((D B (N : ℤ)).map (Int.castRingHom ℝ)))
    rw [h0, map_zero, add_zero, eval_mul, eval_X, D_eval, sub_add_cancel] at h1
    have h2 : 1 - z • B.map (Int.cast : ℤ → ℝ) = z • (z⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) - B.map (Int.cast : ℤ → ℝ)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
    have h3 : z ^ k = z ^ (k - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel (NeZero.one_le)]
    rw [h2, det_smul, Fintype.card_fin, ← h1, h3, R]
    field_simp

/-- **Near light the inverse determinant has a pole, and its strength is one over the number of trees.** -/
theorem tree_pole [NeZero k] (hN : 0 < N) (hrow : ∀ i, ∑ j, B i j = N) (ht : ∑ j, treeCount B j ≠ 0) :
    Tendsto (fun z : ℝ => (1 - N * z) * ((1 - z • B.map (Int.cast : ℤ → ℝ)).det)⁻¹) (𝓝[≠] (1 / (N : ℝ))) (𝓝 ((N : ℝ) ^ (k - 1) / ((∑ j, treeCount B j : ℤ) : ℝ))) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (1 / (N : ℝ)) ≠ 0 := by positivity
  obtain ⟨h0, h1⟩ := det_factor hrow
  have hT : ((∑ j, treeCount B j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ht
  have c : ContinuousAt (fun z : ℝ => z ^ (k - 1) * (R B N).eval (z⁻¹ - N)) (1 / (N : ℝ)) :=
    (continuousAt_id.pow _).mul ((R B N).continuous.continuousAt.comp ((continuousAt_inv₀ hn1).sub continuousAt_const))
  have v : (1 / (N : ℝ)) ^ (k - 1) * (R B N).eval ((1 / (N : ℝ))⁻¹ - N) = ((∑ j, treeCount B j : ℤ) : ℝ) / (N : ℝ) ^ (k - 1) := by
    rw [one_div, inv_inv, sub_self, h0, inv_pow]; field_simp
  have l : Tendsto (fun z : ℝ => z ^ (k - 1) * (R B N).eval (z⁻¹ - N)) (𝓝 (1 / (N : ℝ))) (𝓝 (((∑ j, treeCount B j : ℤ) : ℝ) / (N : ℝ) ^ (k - 1))) := by rw [← v]; exact c.tendsto
  have l2 := (l.inv₀ (by positivity)).mono_left (nhdsWithin_le_nhds (s := {1 / (N : ℝ)}ᶜ))
  rw [inv_div] at l2
  refine l2.congr' ?_
  have e0 : ∀ᶠ z in 𝓝[≠] (1 / (N : ℝ)), z ≠ 0 := (eventually_ne_nhds hn1).filter_mono nhdsWithin_le_nhds
  filter_upwards [e0, self_mem_nhdsWithin] with z hz hz2
  have h3 : 1 - (N : ℝ) * z ≠ 0 := fun h => hz2 (by rw [Set.mem_singleton_iff, eq_div_iff hn.ne']; linarith)
  rw [h1 z hz, mul_inv (1 - (N : ℝ) * z), mul_inv_cancel_left₀ h3]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- **The prime walks count the trees.** -/
theorem primes_count_trees [NeZero k] (hN : 0 < N) (hB : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = N) (ht : ∑ j, treeCount B j ≠ 0) :
    Tendsto (fun z : ℝ => (1 - N * z) * (∏' d : ℕ+, (1 - z ^ (d : ℕ)) ^ (primes (ways B) d).ncard)⁻¹) (𝓝[<] (1 / (N : ℝ))) (𝓝 ((N : ℝ) ^ (k - 1) / ((∑ j, treeCount B j : ℤ) : ℝ))) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine ((tree_pole hN hrow ht).mono_left (nhdsWithin_mono _ fun z hz => ne_of_lt hz)).congr' ?_
  have e0 : ∀ᶠ z in 𝓝[<] (1 / (N : ℝ)), 0 < z := (lt_mem_nhds (show (0 : ℝ) < 1 / N by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [e0, self_mem_nhdsWithin] with z hz hz2
  have hc : ‖cx B‖ ≤ N := norm_le_rows B fun i => by rw [sum_congr rfl fun j _ => abs_of_nonneg (hB i j), hrow]
  have h1 : z * N < 1 := (lt_div_iff₀ hn).1 hz2
  rw [(RH.NightLight.PrimeSteps.real_product hB (z := z) (by rw [abs_of_pos hz]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc hz.le) h1)).tprod_eq]

/-! ## The network at 167 -/

/-- **At 167**: the prime walks count the 90387 trees. -/
theorem pole_167 : Tendsto (fun z : ℝ => (1 - 3 * z) * (∏' d : ℕ+, (1 - z ^ (d : ℕ)) ^ (primes (ways B167) d).ncard)⁻¹) (𝓝[<] (1 / 3)) (𝓝 (3 ^ 14 / 90387)) := by
  have ht := RH.NetworkTrees.Level167.all_trees.1
  have h := primes_count_trees (B := B167) (N := 3) (by norm_num) RH.NightLight.PrimeSteps.nonneg167 (fun i => by exact_mod_cast RH.Exchange167.rowsum_two i) (by rw [ht]; norm_num)
  rw [ht] at h
  push_cast at h
  exact h

/-- **The bosons' sum diverges at light, with the trees in its strength.** -/
theorem bosons_at_light : Tendsto (fun z : ℝ => (1 - 3 * z) * RH.NightLight.BosonWalks.bosons B167 (fun i => (mass167 i : ℝ)) z ^ 2) (𝓝[<] (1 / 3)) (𝓝 ((2 * Real.pi) ^ 15 * 3 ^ 14 / (90387 * ∏ i, (mass167 i : ℝ)))) := by
  have ht := RH.NetworkTrees.Level167.all_trees.1
  have h := (tree_pole (B := B167) (N := 3) (by norm_num) (fun i => by exact_mod_cast RH.Exchange167.rowsum_two i) (by rw [ht]; norm_num)).mono_left
    (nhdsWithin_mono _ fun z (hz : z < 1 / ((3 : ℕ) : ℝ)) => ne_of_lt hz)
  rw [ht] at h
  push_cast at h
  have hm : ∀ i : Fin 15, 0 < mass167 i := by
    letI : ∀ i : Fin 15, Decidable (0 < mass167 i) := fun _ => Int.decLt _ _
    decide
  have hP : (0 : ℝ) < ∏ i, (mass167 i : ℝ) := prod_pos fun i _ => by exact_mod_cast hm i
  have h2 := h.mul_const ((2 * Real.pi) ^ 15 / ∏ i, (mass167 i : ℝ))
  rw [show (3 : ℝ) ^ (15 - 1) / 90387 * ((2 * Real.pi) ^ 15 / ∏ i, (mass167 i : ℝ)) = (2 * Real.pi) ^ 15 * 3 ^ 14 / (90387 * ∏ i, (mass167 i : ℝ)) by field_simp] at h2
  refine h2.congr' ?_
  have e0 : ∀ᶠ z in 𝓝[<] (1 / 3 : ℝ), 0 < z := (lt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [e0, self_mem_nhdsWithin] with z hz hz2
  have b := (RH.NightLight.BosonWalks.network_bosons (z := z) (by rw [abs_of_pos hz]; exact hz2)).1
  rw [RH.NightLight.FullPlaces.full_places] at b
  have hd : (1 - z • B167.map (Int.cast : ℤ → ℝ)).det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at b
    exact (by positivity : (2 * Real.pi) ^ 15 ≠ 0) b.symm
  rw [← b]
  field_simp

end RH.NightLight.TreePole

#print axioms RH.NightLight.TreePole.det_factor
#print axioms RH.NightLight.TreePole.tree_pole
#print axioms RH.NightLight.TreePole.primes_count_trees
#print axioms RH.NightLight.TreePole.pole_167
#print axioms RH.NightLight.TreePole.bosons_at_light
