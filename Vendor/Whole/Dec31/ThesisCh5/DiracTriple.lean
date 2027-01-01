import Mathlib
import Vendor.Whole.Dec31.ThesisCh5.DiracKernel
import Definitions.Def_RH_Lattice_BrandtGolden
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.5.10: the rest of the Brandt-graph spectral triple — `det Q = 9`, the Lipschitz seminorm, the Connes
distance `√(2/3)`

Thesis chapter 5 (September text); work list items 259, 260 (with 257, 265 in `GraphTriple`, `DiracKernel`).

* **Item 259, the intersection form.** `Q_ij = δ_ij − 1{i ≠ j, B_ij > 0}` on the 15 classes: `det Q = 9`, so `Q` has rank 15
  (`det_Q`, `rank_Q`). Proof: relabel the classes by `σ` (a product of swaps; determinant unchanged), factor
  `Q_σ = L·U'` with `L` unit lower triangular and `U'` upper triangular (integer matrices, the last two columns swapped),
  checked entry by entry in the kernel; `det U' = (−1)³·3·3 = −9` and the column swap gives the sign.
* **Item 261, the edge lift of `W₁₆₇`.** A vertex permutation that preserves `B` and the weights lifts to vertices ⊕
  oriented pairs (`liftPerm`); the lift commutes with `𝒟_B` (`dirac_lift`), the grading and the real structure
  (`grading_lift`, `realStr_lift`), preserves the two inner products (`weight_lift`: unitary) and carries the action of
  `a ∈ C(V)` to that of `a ∘ π` (`repSource_lift`: it normalises `A_B`); at 167 the Frobenius `(4 6)(7 8)` is such a
  permutation and an involution (`frobenius_lift`).
* **Item 260, the Lipschitz seminorm and the Connes distance.** On `A_B = C(V)` the chapter's seminorm is
  `L(a) = max_j ½ Σ_{i ≠ j} B_ji |a_j − a_i|²` (`lip`, the square of `‖[𝒟, a]‖` in the chapter). Its zeros are exactly
  the constants, because the support graph is connected (`lip_eq_zero_iff`, on the tree's spanning tree
  `Triple.tree_facts`). **The Connes distance across the triple edge `(2, 11)` is `√(2/3)`** (`connes_two_eleven`):
  class 11 (the curve `j = 0`, `|Aut| = 6`) is a leaf whose only neighbour is class 2, by the triple edge `B₁₁,₂ = 3`
  (`leaf_eleven`); this gives `L(a) ≥ (3/2)(a₁₁ − a₂)²`, so `|a₂ − a₁₁| ≤ √(2/3)`; the function `√(2/3)·e₁₁` has `L = 1` and attains it.

**Not here.** That `L(a)` is the operator norm `‖[𝒟_B, a]‖²` of the chapter's Dirac operator (here it is the chapter's
formula, taken as the definition); the orienting Hochschild cycle `c_B`; the diameter `4.8628` (numerical).
-/

namespace RH.ThesisCh5.DiracTriple

open Matrix
open RH.Thesis.Framework.Brandt (B167)

/-- The computable decision procedures on `ℤ` (an imported port lowers them below the classical ones). -/
local instance : DecidableEq ℤ := Int.decEq
local instance (a b : ℤ) : Decidable (a ≤ b) := Int.decLe a b
local instance (a b : ℤ) : Decidable (a < b) := Int.decLt a b

/-! ## 1. The intersection form -/

/-- `Q_ij = δ_ij − 1{i ≠ j, B_ij > 0}`. -/
def Qmat : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j => if i = j then 1 else if B167 i j ≠ 0 then -1 else 0

/-- The relabelling `0, 2, 1, 4, 3, 5, 7, 9, 8, 6, 12, 11, 10, 13, 14`. -/
def σ : Equiv.Perm (Fin 15) := Equiv.swap 1 2 * Equiv.swap 3 4 * (Equiv.swap 6 7 * Equiv.swap 7 9) * Equiv.swap 10 12

/-- Swap of the last two columns. -/
def τ : Equiv.Perm (Fin 15) := Equiv.swap 13 14

def Lm : Matrix (Fin 15) (Fin 15) ℤ := !![
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, -1, 1, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, -1, -1, 2, -1, -1, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, -1, 2, -1, -1, 1, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 0;
  0, -1, 1, 0, 1, -1, 0, 0, -1, 0, 1, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, -2, 0, 0, 2, 1, 1, 0, 0;
  0, 0, 0, 0, 0, 0, -1, 0, -2, 1, 2, 0, 4, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1]

/-- The upper factor, with its last two columns swapped (so it is triangular). -/
def Um : Matrix (Fin 15) (Fin 15) ℤ := !![
  1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, -1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0;
  0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0;
  0, 0, 0, 1, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, -1, 0, 1, -1, -1, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, -1, 0, 1, -2, -2, 0, 1, -1, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 0, 0, 0, -1;
  0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, -2, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, -2;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -2, 0, -2;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 4;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -17;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]

theorem factor : Lm * Um = (Qmat.submatrix σ σ).submatrix id τ := by decide +kernel

theorem Lm_lower : Lm.BlockTriangular OrderDual.toDual := by
  intro i j h; revert i j
  letI : ∀ i j : Fin 15, Decidable (Lm i j = 0) := fun i j => Int.decEq _ _
  decide

theorem Um_upper : Um.BlockTriangular id := by
  intro i j h; revert i j
  letI : ∀ i j : Fin 15, Decidable (Um i j = 0) := fun i j => Int.decEq _ _
  decide

theorem det_Lm : Lm.det = 1 := by rw [det_of_lowerTriangular _ Lm_lower]; decide +kernel

theorem det_Um : Um.det = -9 := by rw [det_of_upperTriangular Um_upper]; decide +kernel

/-- **`det Q = 9`** (item 259). -/
theorem det_Q : Qmat.det = 9 := by
  have h := congrArg Matrix.det factor
  rw [det_mul, det_Lm, det_Um, one_mul, det_permute', det_submatrix_equiv_self] at h
  have hs : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by decide)
  rw [hs] at h
  push_cast at h
  linarith

/-- **`Q` has rank 15** over `ℚ`. -/
theorem rank_Q : (Qmat.map (Int.castRingHom ℚ)).rank = 15 := by
  have hdet : (Qmat.map (Int.castRingHom ℚ)).det = 9 := by
    show ((Int.castRingHom ℚ).mapMatrix Qmat).det = 9
    rw [← RingHom.map_det, det_Q]; norm_num
  have hu : IsUnit (Qmat.map (Int.castRingHom ℚ)) := by
    rw [isUnit_iff_isUnit_det, hdet]; exact isUnit_iff_ne_zero.2 (by norm_num)
  rw [rank_of_isUnit _ hu, Fintype.card_fin]

/-! ## 2. The Lipschitz seminorm and the Connes distance -/

/-- The energy at class `j`: `½ Σ_{i ≠ j} B_ji (a_j − a_i)²`. -/
noncomputable def energy (a : Fin 15 → ℝ) (j : Fin 15) : ℝ :=
  (1 / 2) * ∑ i, (if i = j then 0 else (B167 j i : ℝ)) * (a j - a i) ^ 2

/-- **The Lipschitz seminorm** `L(a) = max_j ½ Σ_{i ≠ j} B_ji |a_j − a_i|²` (the chapter's `‖[𝒟, a]‖²`). -/
noncomputable def lip (a : Fin 15 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (energy a)

theorem B167_nonneg : ∀ i j : Fin 15, 0 ≤ B167 i j := by
  letI : ∀ i j : Fin 15, Decidable (0 ≤ B167 i j) := fun i j => Int.decLe _ _
  decide

theorem energy_nonneg (a : Fin 15 → ℝ) (j : Fin 15) : 0 ≤ energy a j := by
  unfold energy
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _))
  split_ifs
  · exact le_refl 0
  · exact_mod_cast B167_nonneg j i

theorem energy_le_lip (a : Fin 15 → ℝ) (j : Fin 15) : energy a j ≤ lip a :=
  Finset.le_sup' (energy a) (Finset.mem_univ j)

/-- The support is symmetric: `B_ij ≠ 0 ↔ B_ji ≠ 0`. -/
theorem support_symm : ∀ i j : Fin 15, B167 i j ≠ 0 → B167 j i ≠ 0 := by
  letI : ∀ i j : Fin 15, Decidable (B167 i j = 0) := fun i j => Int.decEq _ _
  decide

/-- **The zeros of the seminorm are the constants** (the support graph is connected). -/
theorem lip_eq_zero_iff (a : Fin 15 → ℝ) : lip a = 0 ↔ ∀ i, a i = a 0 := by
  constructor
  · intro h
    have hedge : ∀ i j : Fin 15, i ≠ j → B167 j i ≠ 0 → a j = a i := by
      intro i j hij hB
      have h0 : energy a j = 0 := le_antisymm (by rw [← h]; exact energy_le_lip a j) (energy_nonneg a j)
      unfold energy at h0
      have hsum : ∑ k, (if k = j then 0 else (B167 j k : ℝ)) * (a j - a k) ^ 2 = 0 := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (by
        split_ifs
        · exact le_refl 0
        · exact_mod_cast B167_nonneg j k) (sq_nonneg _))).1 hsum i (Finset.mem_univ i)
      rw [if_neg hij] at hterm
      have hB' : (B167 j i : ℝ) ≠ 0 := by exact_mod_cast hB
      have h2 := (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hterm).resolve_left hB')
      linarith
    intro i
    induction h : RH.ThesisCh5.Triple.treeDepth i using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      by_cases hi : i = 0
      · rw [hi]
      · obtain ⟨⟨hne, hB⟩, hlt⟩ := RH.ThesisCh5.Triple.tree_facts i hi
        rw [hedge (RH.ThesisCh5.Triple.treeParent i) i (Ne.symm hne) hB]
        exact ih _ (h ▸ hlt) _ rfl
  · intro h
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ => ?_
      unfold energy
      simp [h j, h]
    · exact le_trans (energy_nonneg a 0) (energy_le_lip a 0)

/-- **The Connes distance** `d(p, q) = sup {|a_p − a_q| : L(a) ≤ 1}`. -/
noncomputable def connes (p q : Fin 15) : ℝ := sSup {x | ∃ a : Fin 15 → ℝ, lip a ≤ 1 ∧ x = |a p - a q|}

/-- Class 11 is a leaf on the triple edge: its only neighbour is class 2, with `B₁₁,₂ = 3`, `B₂,₁₁ = 1`. -/
theorem leaf_eleven : (∀ i : Fin 15, i ≠ 2 → B167 11 i = 0) ∧ B167 11 2 = 3 ∧ B167 2 11 = 1 ∧
    (∀ j : Fin 15, j ≠ 2 → j ≠ 11 → B167 j 11 = 0) := by
  letI : ∀ i j : Fin 15, ∀ c : ℤ, Decidable (B167 i j = c) := fun i j c => Int.decEq _ _
  decide

/-- The upper bound: `L(a) ≥ (3/2)(a₁₁ − a₂)²`. -/
theorem energy_eleven (a : Fin 15 → ℝ) : (3 / 2) * (a 11 - a 2) ^ 2 ≤ energy a 11 := by
  unfold energy
  have hle := Finset.single_le_sum (f := fun i => (if i = (11 : Fin 15) then 0 else (B167 11 i : ℝ)) * (a 11 - a i) ^ 2)
    (fun k _ => mul_nonneg (by
      split_ifs
      · exact le_refl 0
      · exact_mod_cast B167_nonneg 11 k) (sq_nonneg _)) (Finset.mem_univ (2 : Fin 15))
  beta_reduce at hle
  rw [if_neg (show (2 : Fin 15) ≠ 11 by decide), leaf_eleven.2.1] at hle
  push_cast at hle
  linarith

/-- The witness `c·e₁₁`: its energies are `c²/2 · k_j` with `k_j ≤ 3`. -/
noncomputable def witness (c : ℝ) : Fin 15 → ℝ := fun i => if i = 11 then c else 0

/-- The integer energies of `e₁₁`. -/
def kE (j : Fin 15) : ℤ :=
  ∑ i, (if i = j then 0 else B167 j i) * ((if j = 11 then 1 else 0) - (if i = 11 then 1 else 0)) ^ 2

theorem kE_le : ∀ j, kE j ≤ 3 := by
  letI : ∀ j, Decidable (kE j ≤ 3) := fun j => Int.decLe _ _
  decide

theorem energy_witness (c : ℝ) (j : Fin 15) : energy (witness c) j = c ^ 2 / 2 * (kE j : ℝ) := by
  unfold energy witness kE
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- **Item 260: the Connes distance across the triple edge `(2, 11)` is `√(2/3)`.** -/
theorem connes_two_eleven : connes 2 11 = Real.sqrt (2 / 3) := by
  have hc : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  apply IsGreatest.csSup_eq
  refine ⟨⟨witness (Real.sqrt (2 / 3)), ?_, ?_⟩, ?_⟩
  · refine Finset.sup'_le _ _ fun j _ => ?_
    rw [energy_witness, hc]
    have := kE_le j
    have : (kE j : ℝ) ≤ 3 := by exact_mod_cast this
    nlinarith
  · simp only [witness, show ((2 : Fin 15) = 11) ↔ False from ⟨by decide, False.elim⟩, eq_self_iff_true, if_true,
      if_false, zero_sub, abs_neg, abs_of_nonneg hc0]
  · rintro x ⟨a, ha, rfl⟩
    have h1 := le_trans (energy_eleven a) (le_trans (energy_le_lip a 11) ha)
    have h2 : (a 2 - a 11) ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg (a 2 - a 11)]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h2

/-! ## 3. Item 261: the edge lift of the Fricke/Frobenius involution -/

section Lift

open RH.ThesisCh5.Triple

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

/-- A vertex permutation lifted to vertices ⊕ oriented pairs: the chapter's `U_W`. -/
def liftPerm (π : Equiv.Perm V) : Equiv.Perm (V ⊕ (V × V)) := Equiv.sumCongr π (Equiv.prodCongr π π)

theorem liftPerm_sq (π : Equiv.Perm V) (h : π * π = 1) : liftPerm π * liftPerm π = 1 := by
  have h' : ∀ x, π (π x) = x := fun x => by rw [← Equiv.Perm.mul_apply, h]; rfl
  ext (i | e) <;> simp [liftPerm, h', Prod.ext_iff]

theorem dstar_apply (m : V → K) (B : Matrix V V K) (i : V) (e : V × V) :
    dstar m B i e = (m i)⁻¹ * (incid V K e i * (conductance m B e / 2)) := by
  rw [dstar, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]

variable (π : Equiv.Perm V) (m : V → K) (B : Matrix V V K)

theorem incid_perm (e : V × V) (i : V) : incid V K (Prod.map π π e) (π i) = incid V K e i := by
  simp [incid, π.apply_eq_iff_eq]

variable {π m B}

theorem dstar_perm (hB : ∀ i j, B (π i) (π j) = B i j) (hm : ∀ i, m (π i) = m i) (i : V) (e : V × V) :
    dstar m B (π i) (Prod.map π π e) = dstar m B i e := by
  rw [dstar_apply, dstar_apply, incid_perm]
  simp [conductance, hB, hm]

/-- **`U_W` commutes with `𝒟_B`**: relabelling by a symmetry of `(B, m)` leaves the Dirac operator unchanged. -/
theorem dirac_lift (hB : ∀ i j, B (π i) (π j) = B i j) (hm : ∀ i, m (π i) = m i) :
    (dirac m B).submatrix (liftPerm π) (liftPerm π) = dirac m B := by
  ext (i | e) (j | f)
  · simp [dirac, liftPerm]
  · simpa [dirac, liftPerm] using dstar_perm hB hm i f
  · simpa [dirac, liftPerm] using incid_perm π e j
  · simp [dirac, liftPerm]

/-- **`U_W` commutes with the grading and the real structure.** -/
theorem grading_lift : (grading : Matrix (V ⊕ (V × V)) _ K).submatrix (liftPerm π) (liftPerm π) = grading := by
  ext (i | e) (j | f) <;> simp [grading, liftPerm, Matrix.one_apply, π.apply_eq_iff_eq, Prod.ext_iff]

theorem realStr_lift : (realStr : Matrix (V ⊕ (V × V)) _ K).submatrix (liftPerm π) (liftPerm π) = realStr := by
  ext (i | e) (j | f) <;>
    simp [realStr, swapMat, liftPerm, Matrix.one_apply, π.apply_eq_iff_eq, Prod.ext_iff, Prod.swap]

/-- **`U_W` normalises `A_B = C(V)`**: it carries the source action of `a` to that of `a ∘ π`. -/
theorem repSource_lift (a : V → K) :
    (repSource a).submatrix (liftPerm π) (liftPerm π) = repSource (a ∘ π) := by
  ext (i | e) (j | f) <;>
    simp [repSource, liftPerm, Matrix.diagonal_apply, π.apply_eq_iff_eq, Prod.ext_iff]

/-- **`U_W` is unitary**: it preserves the weights of the two inner products. -/
theorem weight_lift (hB : ∀ i j, B (π i) (π j) = B i j) (hm : ∀ i, m (π i) = m i) :
    (weight m B).submatrix (liftPerm π) (liftPerm π) = weight m B := by
  ext (i | e) (j | f) <;>
    simp [weight, liftPerm, Matrix.diagonal_apply, π.apply_eq_iff_eq, Prod.ext_iff, conductance, hB, hm]

end Lift

/-- **Item 261 at 167**: `W₁₆₇ = (4 6)(7 8)` is a symmetry of `B₂(167)` and of the photon weights, an involution, and its
edge lift commutes with `𝒟_B`, `γ`, `J_B`, preserves the weights and normalises `C(V)`. -/
theorem frobenius_lift :
    liftPerm RH.Connect.BrandtGolden.frob167 * liftPerm RH.Connect.BrandtGolden.frob167 = 1 ∧
    (RH.ThesisCh5.Triple.dirac RH.ThesisCh5.Triple.massQ RH.Exchange167.B2Q).submatrix (liftPerm RH.Connect.BrandtGolden.frob167)
      (liftPerm RH.Connect.BrandtGolden.frob167) = RH.ThesisCh5.Triple.dirac RH.ThesisCh5.Triple.massQ RH.Exchange167.B2Q ∧
    (RH.ThesisCh5.Triple.weight RH.ThesisCh5.Triple.massQ RH.Exchange167.B2Q).submatrix (liftPerm RH.Connect.BrandtGolden.frob167)
      (liftPerm RH.Connect.BrandtGolden.frob167) = RH.ThesisCh5.Triple.weight RH.ThesisCh5.Triple.massQ RH.Exchange167.B2Q := by
  have hB0 : ∀ i j, B167 (RH.Connect.BrandtGolden.frob167 i) (RH.Connect.BrandtGolden.frob167 j) = B167 i j := by
    letI : ∀ i j : Fin 15, Decidable (B167 (RH.Connect.BrandtGolden.frob167 i) (RH.Connect.BrandtGolden.frob167 j) =
      B167 i j) := fun i j => Int.decEq _ _
    decide
  have hB : ∀ i j, RH.Exchange167.B2Q (RH.Connect.BrandtGolden.frob167 i) (RH.Connect.BrandtGolden.frob167 j) =
      RH.Exchange167.B2Q i j := by
    intro i j; simp only [RH.Exchange167.B2Q, Matrix.map_apply, hB0]
  have hm0 : ∀ i, RH.Thesis.Ramanujan167.mass167 (RH.Connect.BrandtGolden.frob167 i) =
      RH.Thesis.Ramanujan167.mass167 i := by
    letI : ∀ i : Fin 15, Decidable (RH.Thesis.Ramanujan167.mass167 (RH.Connect.BrandtGolden.frob167 i) =
      RH.Thesis.Ramanujan167.mass167 i) := fun i => Int.decEq _ _
    decide
  have hm : ∀ i, RH.ThesisCh5.Triple.massQ (RH.Connect.BrandtGolden.frob167 i) = RH.ThesisCh5.Triple.massQ i := by
    intro i; simp only [RH.ThesisCh5.Triple.massQ, hm0]
  refine ⟨liftPerm_sq _ (by decide), dirac_lift hB hm, weight_lift hB hm⟩

end RH.ThesisCh5.DiracTriple

#print axioms RH.ThesisCh5.DiracTriple.det_Q
#print axioms RH.ThesisCh5.DiracTriple.rank_Q
#print axioms RH.ThesisCh5.DiracTriple.lip_eq_zero_iff
#print axioms RH.ThesisCh5.DiracTriple.connes_two_eleven
#print axioms RH.ThesisCh5.DiracTriple.dirac_lift
#print axioms RH.ThesisCh5.DiracTriple.grading_lift
#print axioms RH.ThesisCh5.DiracTriple.realStr_lift
#print axioms RH.ThesisCh5.DiracTriple.repSource_lift
#print axioms RH.ThesisCh5.DiracTriple.frobenius_lift
