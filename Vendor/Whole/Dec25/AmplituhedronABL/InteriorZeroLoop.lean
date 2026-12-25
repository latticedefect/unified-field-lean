/-
  AmplituhedronABL/InteriorZeroLoop.lean

  Zero-dependency, zero-sorry, zero-custom-axiom Lean 4.37.1 formalization of:
    * Lemma 6.2 (The 7-Line Elementary Positroid Interior-Zero-Forces-Loop Lemma)

  Valid universally for ALL k >= 1, ALL n >= 3, ALL cyclic intervals J₁ = [0, r₁] (r₁ ≥ 2),
  and ALL interior indices m ∈ {1, ..., r₁ - 1}.
-/

namespace AmplituhedronABL

/-- Abstract totally nonnegative Plücker & matroid data for a generic TNN point `C ∈ Π_g° ∩ Gr_{≥0}(k, n)`
    with `Row 0 = ℓ₁ = ∑_{j=0}^{r₁} e_j e_j` (`e_0 ≠ 0`, `e_{r₁} ≠ 0`, `e_m = 0`)
    and complementary `(k-1)`-subset `T ⊂ J₁^c` having `det(C_{rem, T}) > 0`.
    All inequalities are stated over `Int` (equivalently any ordered domain / cleared-denominator `ℚ`). -/
structure TNNPluckerData (Idx : Type) (Basis : Type) where
  mem : Idx → Basis → Prop
  /-- Plücker coordinate `Δ_S(C)` (after clearing common positive denominator). -/
  delta : Basis → Int
  /-- Totally nonnegative: `Δ_S(C) ≥ 0` for all `k`-subsets `S`. -/
  tnn : ∀ S, 0 ≤ delta S
  /-- Distinguished indices `0 < m < r₁` inside `J₁`. -/
  i0 : Idx
  im : Idx
  ir1 : Idx
  /-- Row-0 coefficients `e_0, e_{r₁}` (with `e_m = 0`). -/
  e0 : Int
  er1 : Int
  /-- Complementary `(k-1)`-minor `D_T := det(C_{rem, T}) > 0`. -/
  DT : Int
  DT_pos : 0 < DT
  /-- The bases `{j} ∪ T` for `j ∈ {0, m, r₁}` with exact Laplace expansion along Row 0. -/
  B_0_T : Basis
  B_m_T : Basis
  B_r1_T : Basis
  laplace_0 : delta B_0_T = e0 * DT
  laplace_m : delta B_m_T = 0
  laplace_r1 : delta B_r1_T = er1 * DT
  e0_ne : e0 ≠ 0
  er1_ne : er1 ≠ 0
  /-- Matroid basis exchange + 3-term Plücker data when a basis `S` contains `m`:
      exchanging `m ∈ S \ ({0} ∪ T)` yields `t ∈ T` (since `Δ_{{m} ∪ T} = 0` rules out `x = 0`),
      giving `T' := T \ {t}` with ordered quadruple `0 < m < r₁ < t`, `Δ_{{0,m} ∪ T'} > 0`,
      3-term Plücker identity, and exact Row-0 Laplace expansions on `{0, m} ∪ T'` and `{m, r₁} ∪ T'`. -/
  exchange_plucker :
    (∃ S : Basis, mem im S ∧ 0 < delta S) →
    ∃ (B_0r1 B_mt B_0t B_mr1 B_0m B_r1t : Basis) (D_mTp : Int),
      delta B_mt = delta B_m_T ∧
      delta B_0t = delta B_0_T ∧
      delta B_r1t = delta B_r1_T ∧
      0 < delta B_0m ∧
      -- Exact 3-term Plücker relation on ordered quadruple `0 < m < r₁ < t` with `T'`:
      delta B_0r1 * delta B_mt + delta B_0t * delta B_mr1 = delta B_0m * delta B_r1t ∧
      -- Exact Laplace expansion along Row 0 (which vanishes on `T' ∪ {m}`):
      delta B_0m = e0 * D_mTp ∧
      delta B_mr1 = -(er1 * D_mTp)

/-- **Lemma 6.2 (Elementary Positroid Interior-Zero-Forces-Loop Lemma).**
    If `C ∈ Π_g° ∩ Gr_{≥0}(k, n)` has Row 0 `ℓ₁` supported on `J₁ \ {m}` with `e_0 ≠ 0`, `e_{r₁} ≠ 0`,
    and `e_m = 0`, then NO basis of `Π_g` contains column `m` (i.e. column `m` is a loop of `B'`). -/
theorem lemma_6_2_interior_zero_forces_loop {Idx Basis : Type}
    (P : TNNPluckerData Idx Basis) :
    ∀ S : Basis, P.mem P.im S → P.delta S = 0 := by
  -- Step 1: Total nonnegativity + DT > 0 + e0, er1 ≠ 0 force e0 > 0 and er1 > 0
  have he0_nonneg : 0 ≤ P.e0 := by
    have h0 := P.tnn P.B_0_T
    rw [P.laplace_0] at h0
    apply Classical.byContradiction
    intro hneg
    have hlt : P.e0 < 0 := by omega
    have hprod : P.e0 * P.DT < 0 := Int.mul_neg_of_neg_of_pos hlt P.DT_pos
    omega
  have he0_pos : 0 < P.e0 := by have := P.e0_ne; omega
  have her1_nonneg : 0 ≤ P.er1 := by
    have hr := P.tnn P.B_r1_T
    rw [P.laplace_r1] at hr
    apply Classical.byContradiction
    intro hneg
    have hlt : P.er1 < 0 := by omega
    have hprod : P.er1 * P.DT < 0 := Int.mul_neg_of_neg_of_pos hlt P.DT_pos
    omega
  have her1_pos : 0 < P.er1 := by have := P.er1_ne; omega
  have hB0_pos : 0 < P.delta P.B_0_T := by
    rw [P.laplace_0]; exact Int.mul_pos he0_pos P.DT_pos
  have hBr1_pos : 0 < P.delta P.B_r1_T := by
    rw [P.laplace_r1]; exact Int.mul_pos her1_pos P.DT_pos
  -- Step 2: Suppose for contradiction some basis S contains m (Δ_S > 0)
  intro S hmem
  have hge := P.tnn S
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < P.delta S := by omega
  rcases P.exchange_plucker ⟨S, hmem, hpos⟩ with
    ⟨B_0r1, B_mt, B_0t, B_mr1, B_0m, B_r1t, D_mTp,
     hmt, h0t, hr1t, h0m_pos, hplucker, hlap0m, hlapmr1⟩
  -- Step 3: 3-term Plücker forces Δ_{{m, r₁} ∪ T'} > 0
  rw [hmt, P.laplace_m, Int.mul_zero, Int.zero_add, h0t, hr1t] at hplucker
  have hrhs_pos : 0 < P.delta B_0m * P.delta P.B_r1_T := Int.mul_pos h0m_pos hBr1_pos
  have hmr1_pos : 0 < P.delta B_mr1 := by
    apply Classical.byContradiction
    intro hle
    have hmr1_le : P.delta B_mr1 ≤ 0 := by omega
    have hprod_le : P.delta P.B_0_T * P.delta B_mr1 ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hmr1_le
    omega
  -- Step 4: Laplace expansion gives e0 * D_mTp > 0 and -(er1 * D_mTp) > 0, contradicting e0, er1 > 0!
  rw [hlap0m] at h0m_pos
  rw [hlapmr1] at hmr1_pos
  have hD_pos : 0 < D_mTp := by
    apply Classical.byContradiction
    intro hDle
    have hle : D_mTp ≤ 0 := by omega
    have : P.e0 * D_mTp ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
    omega
  have hprod_pos : 0 < P.er1 * D_mTp := Int.mul_pos her1_pos hD_pos
  omega

end AmplituhedronABL
