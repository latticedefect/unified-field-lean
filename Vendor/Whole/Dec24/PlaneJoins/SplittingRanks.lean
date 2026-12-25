import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.SplittingPair
import Vendor.Whole.Dec24.PlaneJoins.WallPlane
import Vendor.Whole.Dec24.PlaneJoins.LeechTheta
import Vendor.Whole.Dec24.WittEight.Neighbour

/-!
# Two splittings of one space at every rank: the neighbour's basis, rank 26 and rank 10

The coordinator, 2026-12-25: "(A) rank 26, (B) rank 10, (C) an `SpBasis` of the neighbour for every `KneserData`, then the
two-splittings statement at ranks 26 and 10 as `SplittingPair.spRank18` does at 18."

**1. Construction A bases.** `spBasisOfA`: a basis of `latA gen` from `B`, `G`, `Gi`, `W` with `B ≡ W gen (mod 2)`,
`B Bᵀ = 2G`, `Gi G = 1` (the reconstruction `Bᵀ Gi B = 2` is derived, `spA_recon`). `basisGolay`: the basis of
`N(A₁²⁴) = latA golayLeech` (12 Golay rows in reduced echelon form and 12 vectors `2eⱼ`), checked one product at a time.

**2. The basis of a neighbour (C).** For any `K : KneserData (halfDot n)` and any `S : SpBasis n K.L`,
**`spBasisNbr K S : SpBasis n K.L'`**. The coordinates of `p L'` form a submodule `spNbrSub` of `ℤⁿ` containing `p² ℤⁿ`;
Mathlib's `Submodule.basisOfPid` gives a basis, of rank `n` (`spFinrank_sub`); the Gram matrix is integral
(`KneserData.integral_L'`) and its inverse is integral because `L'` is self-dual (`RH.WittEight.kneser_dual` with
`SpBasis.selfDual`). Then **`spKneserPair`**, **`spKneserPair_frame_int`**: for every Kneser step at every rank,
`hypSum Unit (S.space E)` has the second splitting over the neighbour's space, by the step's map
(`RH.D16Rung.kneser_plane`), integral, adapted at every finite place, isometric to the first complement over `E`.

**3. Rank 26 (A).** `basisLeech_space` (the tree's `spaceLeech` is the space of `basisLeech`), `spaceGolay`; **`spRank26`**: `W = hypSum Unit (spaceLeech E)` splits over `spaceLeech E`
and over `spaceGolay E` by the inverse step of `leech_rank26`; the step's matrix is an integral isometry; the complements are
not congruent over `ℤ` (`leech_not_isIsom`), are isometric over `E`, and their theta functions differ by `48 Δ`
(`leech_theta_contrast`). `spRank26_frame_int`, `spRank26_adapted`, `spRank26_equalRank` (`k = 12`, `spNegCount24`).
`golayKneser` is the step as a `KneserData` (`golayKneser_L'`: its neighbour is `leechQ`), so (A) is also an instance of (C):
`spRank26_nbr`.

**4. Rank 10 (B).** `basisE8` (`rootB`, `CartanMatrix.E₈`, `e8Inv`), `basisE8_space` (the tree's `spaceE8` is its space); **`spRank10`**: at every prime `p`, the
second splitting of `hypSum Unit (spaceE8 E)` over the neighbour's space, and the neighbour's Gram matrix is `E₈`'s up to
`GL(8, ℤ)` (`spGram_congr_of_isIsom` with `RH.WittEight.e8Kneser_isIsom`). **`spRank10_aut`**: with the isometry of the
neighbour with `E8` (`RH.WittEight.e8_plane_aut`), the second splitting is over `spaceE8 E` itself, by an automorphism of
`E8 ⊕ U` that sends `e` to a vector with `e`-coordinate `p`; adapted at every finite place.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.OpenAIERH.Tensor RH.LeechLattice

/-! ## 1. Construction A bases -/

theorem spToQ_vecMul {n : ℕ} (c : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) ℤ) :
    toQ n (c ᵥ* M) = toQ n c ᵥ* M.map (Int.castRingHom ℚ) := by
  funext j; simp [toQ_apply, vecMul, dotProduct]

theorem spToQ_single {n : ℕ} (i : Fin n) : toQ n (Pi.single i 1) = Pi.single i 1 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [toQ_apply]
  · simp [toQ_apply, h]

theorem spSingle_vecMul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) : Pi.single i (1 : ℚ) ᵥ* M = M i := by
  rw [single_vecMul, one_smul]; rfl

section ConstrA

variable {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (B G Gi : Matrix (Fin n) (Fin n) ℤ)
  (W : Matrix (Fin n) (Fin k) (ZMod 2))

theorem spA_row_mem (hW : B.map (Int.cast : ℤ → ZMod 2) = W * gen) (i : Fin n) : B i ∈ constrA gen := by
  show redN n (B i) ∈ rowCode gen
  refine LinearMap.mem_range.2 ⟨W i, ?_⟩
  funext x
  have h := congrFun (congrFun hW i) x
  show (W * gen) i x = redN n (B i) x
  rw [← h]
  simp [redN]

theorem spA_mem (hW : B.map (Int.cast : ℤ → ZMod 2) = W * gen) (c : Fin n → ℤ) : c ᵥ* B ∈ constrA gen := by
  rw [vecMul_eq_sum]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (spA_row_mem gen B W hW i) _

/-- `Bᵀ Gi B = 2` from `B Bᵀ = 2G` and `Gi G = 1`. -/
theorem spA_recon (hgram : B * Bᵀ = (2 : ℤ) • G) (hinv : Gi * G = 1) :
    Bᵀ * Gi * B = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have h1 : B * (Bᵀ * Gi) = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [← Matrix.mul_assoc, hgram, Matrix.smul_mul, mul_eq_one_comm.1 hinv]
  have h2 : B.map (Int.castRingHom ℚ) * ((1 / 2 : ℚ) • (Bᵀ * Gi).map (Int.castRingHom ℚ)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, h1, spScal1, smul_smul]
    norm_num
  have h3 := mul_eq_one_comm.1 h2
  rw [Matrix.smul_mul, ← Matrix.map_mul] at h3
  ext i j
  have key : (((Bᵀ * Gi * B) i j : ℤ) : ℚ) = 2 * (1 : Matrix (Fin n) (Fin n) ℚ) i j := by
    have := congrFun (congrFun h3 i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast] at this
    linarith
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq] at key ⊢
    exact_mod_cast key
  · simp only [Matrix.one_apply_ne hij] at key ⊢
    exact_mod_cast key

theorem spA_surj (horth : gen * genᵀ = 0) (hW : B.map (Int.cast : ℤ → ZMod 2) = W * gen)
    (hrecon : Bᵀ * Gi * B = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) {y : Fin n → ℤ} (hy : y ∈ constrA gen) :
    ∃ c : Fin n → ℤ, c ᵥ* B = y := by
  have hev : ∀ i, (2 : ℤ) ∣ (B *ᵥ y) i := fun i => constrA_even_dot gen horth (spA_row_mem gen B W hW i) hy
  choose d hd using hev
  refine ⟨Gi *ᵥ d, ?_⟩
  have h2d : (2 : ℤ) • d = B *ᵥ y := by
    funext i
    simp [hd i]
  have key : (2 : ℤ) • (Bᵀ *ᵥ (Gi *ᵥ d)) = (2 : ℤ) • y := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, h2d, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hrecon, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.mulVec_transpose]
  exact smul_right_injective (Fin n → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) key

/-- **A basis of Construction A** from `B ≡ W gen (mod 2)`, `B Bᵀ = 2G`, `Gi G = 1`. -/
def spBasisOfA (horth : gen * genᵀ = 0) (hW : B.map (Int.cast : ℤ → ZMod 2) = W * gen)
    (hgram : B * Bᵀ = (2 : ℤ) • G) (hinv : Gi * G = 1) : SpBasis n (latA gen) where
  B := B.map (Int.castRingHom ℚ)
  Bi := (1 / 2 : ℚ) • (Bᵀ * Gi).map (Int.castRingHom ℚ)
  G := G
  Gi := Gi
  hBi := by
    rw [Matrix.smul_mul, ← Matrix.map_mul]
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M i j : ℤ) : ℚ)) (spA_recon B G Gi hgram hinv)
    beta_reduce at h
    rw [Matrix.smul_apply, Matrix.map_apply, eq_intCast, h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  hgram := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hgram]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast]
    push_cast; ring
  hGi := hinv
  mem c := by
    refine mem_latA.2 ⟨c ᵥ* B, spA_mem gen B W hW c, ?_⟩
    funext j; simp [toQ_apply, vecMul, dotProduct]
  surj x hx := by
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    obtain ⟨c, rfl⟩ := spA_surj gen B Gi W horth hW (spA_recon B G Gi hgram hinv) hy
    exact ⟨c, by funext j; simp [toQ_apply, vecMul, dotProduct]⟩

end ConstrA

/-! ### The basis of `N(A₁²⁴)` -/

/-- Rows: the Golay code `golayLeech` in reduced echelon form (pivots `0–6, 8, 9, 10, 12, 16`), then `2eⱼ` for the other
twelve coordinates. -/
def golayB : Matrix (Fin 24) (Fin 24) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0;
    0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1;
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

/-- Its Gram matrix for `½ x · y`. -/
def golayG : Matrix (Fin 24) (Fin 24) ℤ :=
  !![4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0;
    2, 4, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0;
    2, 2, 4, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1;
    2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0;
    2, 2, 2, 2, 4, 2, 2, 2, 1, 2, 2, 2, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0;
    2, 2, 1, 2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1;
    2, 2, 2, 2, 2, 2, 4, 1, 2, 2, 2, 2, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0;
    2, 2, 2, 2, 2, 2, 1, 4, 2, 2, 2, 2, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1;
    2, 2, 2, 2, 1, 2, 2, 2, 4, 2, 2, 2, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1;
    2, 1, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1;
    2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 4, 2, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1;
    1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1;
    1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
    0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The inverse of `golayG`. -/
def golayGi : Matrix (Fin 24) (Fin 24) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, -1, 0, 0, -1, 0, 0;
    0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, -1, 0, 0, -1, -1, -1, 0;
    0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0, -1, -1, -1, 0, -1;
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0;
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, -1, -1, -1, 0, -1, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, -1, -1, 0, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, -1, 0, -1, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, -1, -1, 0, -1, -1, 0, -1, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, -1, 0, -1, -1, 0, -1, 0, -1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, -1, -1, 0, -1, -1, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1;
    -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1;
    -1, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2;
    -1, -1, 0, 0, -1, -1, 0, -1, -1, 0, -1, 0, 2, 2, 4, 2, 2, 2, 2, 1, 2, 2, 2, 2;
    -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, -1, 0, 2, 2, 2, 4, 2, 1, 2, 2, 2, 2, 2, 2;
    -1, 0, 0, -1, 0, -1, -1, 0, -1, -1, -1, 0, 2, 2, 2, 2, 4, 2, 2, 2, 1, 2, 2, 2;
    0, -1, 0, -1, 0, -1, -1, -1, -1, 0, 0, -1, 2, 2, 2, 1, 2, 4, 2, 2, 2, 2, 2, 2;
    -1, 0, 0, -1, -1, -1, 0, -1, 0, -1, 0, -1, 2, 2, 2, 2, 2, 2, 4, 2, 2, 1, 2, 2;
    0, 0, -1, -1, -1, 0, -1, 0, -1, -1, 0, -1, 2, 2, 1, 2, 2, 2, 2, 4, 2, 2, 2, 2;
    0, -1, -1, -1, -1, 0, 0, -1, 0, 0, -1, -1, 2, 2, 2, 2, 1, 2, 2, 2, 4, 2, 2, 2;
    -1, -1, -1, 0, 0, 0, -1, 0, -1, 0, -1, -1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 4, 2, 2;
    0, -1, 0, 0, -1, -1, -1, 0, 0, -1, -1, -1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2;
    0, 0, -1, 0, 0, -1, 0, -1, -1, -1, -1, -1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4]

/-- The row operations: `golayB ≡ golayW · golayLeech (mod 2)`. -/
def golayW : Matrix (Fin 24) (Fin 12) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0;
    0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

section Certificates
-- grh-compact's `Classical.decEq` (priority 101) would block `decide`; it is switched off for these three products only.
attribute [-instance] Classical.decEq Classical.propDecidable

theorem golay_hW_c : golayB.map (Int.cast : ℤ → ZMod 2) = golayW * golayLeech := by decide +kernel
theorem golay_hgram_c : golayB * golayBᵀ = (2 : ℤ) • golayG := by decide +kernel
theorem golay_hinv_c : golayGi * golayG = 1 := by decide +kernel

end Certificates

theorem golay_hW : golayB.map (Int.cast : ℤ → ZMod 2) = golayW * golayLeech := by convert golay_hW_c
theorem golay_hgram : golayB * golayBᵀ = (2 : ℤ) • golayG := by convert golay_hgram_c
theorem golay_hinv : golayGi * golayG = 1 := by convert golay_hinv_c

/-- **The basis of `N(A₁²⁴)`**, Construction A of the Golay code. -/
def basisGolay : SpBasis 24 (latA golayLeech) :=
  spBasisOfA golayLeech golayB golayG golayGi golayW golayLeech_orth golay_hW golay_hgram golay_hinv

/-! ## 2. The basis of a Kneser neighbour, for every step -/

/-- **A lattice with a basis is self-dual** (its Gram matrix has an integral inverse). -/
theorem SpBasis.selfDual {n : ℕ} {L : AddSubgroup (Fin n → ℚ)} (S : SpBasis n L) :
    ∀ x, (∀ y ∈ L, ∃ z : ℤ, halfDot n x y = z) → x ∈ L := by
  intro x hx
  set c := x ᵥ* S.Bi
  have hxc : c ᵥ* S.B = x := by rw [vecMul_vecMul, S.hBi, vecMul_one]
  choose d hd using fun j => hx _ (S.mem (Pi.single j 1))
  have hcG : c ᵥ* S.G.map (Int.castRingHom ℚ) = toQ n d := by
    funext j
    have h2 := S.half c (toQ n (Pi.single j 1))
    rw [hxc, hd j, spToQ_single] at h2
    rw [toQ_apply, h2]
    show _ = c ⬝ᵥ (S.G.map (Int.castRingHom ℚ) *ᵥ Pi.single j 1)
    rw [dotProduct_mulVec, dotProduct_single, mul_one]
  have hGG : S.G.map (Int.castRingHom ℚ) * S.Gi.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul, mul_eq_one_comm.1 S.hGi]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hc : c = toQ n (d ᵥ* S.Gi) := by
    rw [spToQ_vecMul, ← hcG, vecMul_vecMul, hGG, vecMul_one]
  rw [← hxc, hc]
  exact S.mem _

theorem spFinrank_sub {n : ℕ} (N : Submodule ℤ (Fin n → ℤ)) {a : ℤ} (ha : a ≠ 0) (h : ∀ c, a • c ∈ N) :
    Module.finrank ℤ N = n := by
  apply le_antisymm
  · simpa using Submodule.finrank_le N
  · let f : (Fin n → ℤ) →ₗ[ℤ] N := LinearMap.codRestrict N (a • LinearMap.id) (fun c => h c)
    have hf : Function.Injective f := by
      intro x y hxy
      have := congrArg Subtype.val hxy
      simp [f] at this
      exact smul_right_injective _ ha this
    simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- A basis indexed by `Fin n` of a submodule of `ℤⁿ` containing `a ℤⁿ` (Mathlib's `Submodule.basisOfPid`). -/
def spBasisSub {n : ℕ} (N : Submodule ℤ (Fin n → ℤ)) {a : ℤ} (ha : a ≠ 0) (h : ∀ c, a • c ∈ N) :
    Module.Basis (Fin n) ℤ N :=
  (Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) N).2.reindex (finCongr (by
    have := Module.finrank_eq_card_basis (Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) N).2
    rw [spFinrank_sub N ha h, Fintype.card_fin] at this
    exact this.symm))

/-- `½ (a B)·(b B) = a · G b` when `B Bᵀ = 2G`. -/
theorem spGram_dot {n : ℕ} (Bm Gq : Matrix (Fin n) (Fin n) ℚ) (h : Bm * Bmᵀ = (2 : ℚ) • Gq) (a b : Fin n → ℚ) :
    halfDot n (a ᵥ* Bm) (b ᵥ* Bm) = a ⬝ᵥ (Gq *ᵥ b) := by
  rw [halfDot_apply, ← mulVec_transpose Bm b, dotProduct_mulVec, vecMul_vecMul, h, vecMul_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_mulVec]
  ring

section Nbr

variable {n : ℕ} (K : KneserData (halfDot n)) (S : SpBasis n K.L)

theorem spNbr_p_smul {x : Fin n → ℚ} (hx : x ∈ K.L') : (K.p : ℚ) • x ∈ K.L := by
  obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.1 hx
  have hw : (K.p : ℚ) • K.w = K.v := by
    rw [KneserData.w, smul_smul, mul_inv_cancel₀ K.p_ne_zero, one_smul]
  rw [smul_add, smul_comm (K.p : ℚ) k K.w, hw, Nat.cast_smul_eq_nsmul]
  exact K.L.add_mem (K.L.nsmul_mem (K.M_le_L hm) _) (K.L.zsmul_mem K.hv _)

theorem spNbr_p_smul_L {x : Fin n → ℚ} (hx : x ∈ K.L) : (K.p : ℚ) • x ∈ K.L' := by
  obtain ⟨t, ht⟩ := K.integral x hx K.v K.hv
  refine K.M_le_L' ⟨by rw [Nat.cast_smul_eq_nsmul]; exact K.L.nsmul_mem hx _, t, ?_⟩
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ht]

/-- `c ↦ (1/p) c B`. -/
def spNbrMap : (Fin n → ℤ) →+ (Fin n → ℚ) :=
  (DistribSMul.toAddMonoidHom (Fin n → ℚ) ((K.p : ℚ)⁻¹)).comp
    ((Matrix.vecMulLinear S.B).toAddMonoidHom.comp (toQ n))

/-- **The coordinates of `p L'`** in the basis of `L`. -/
def spNbrSub : Submodule ℤ (Fin n → ℤ) := (K.L'.comap (spNbrMap K S)).toIntSubmodule

theorem mem_spNbrSub {c : Fin n → ℤ} : c ∈ spNbrSub K S ↔ (K.p : ℚ)⁻¹ • (toQ n c ᵥ* S.B) ∈ K.L' := Iff.rfl

theorem spNbrSub_sq (c : Fin n → ℤ) : ((K.p : ℤ) ^ 2) • c ∈ spNbrSub K S := by
  rw [mem_spNbrSub]
  have e : (K.p : ℚ)⁻¹ • (toQ n (((K.p : ℤ) ^ 2) • c) ᵥ* S.B) = (K.p : ℚ) • (toQ n c ᵥ* S.B) := by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, smul_vecMul, smul_smul]
    congr 1
    push_cast
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ K.p_ne_zero, one_mul]
  rw [e]
  exact spNbr_p_smul_L K (S.mem c)

theorem spNbr_ne : ((K.p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast K.hp.ne_zero)

/-- Its basis. -/
def spNbrBasis : Module.Basis (Fin n) ℤ (spNbrSub K S) := spBasisSub _ (spNbr_ne K) (spNbrSub_sq K S)

/-- The basis vectors as rows. -/
def spNbrR : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i => (spNbrBasis K S i : Fin n → ℤ)

theorem spNbrR_vecMul (c : Fin n → ℤ) :
    c ᵥ* spNbrR K S = ((∑ i, c i • spNbrBasis K S i : spNbrSub K S) : Fin n → ℤ) := by
  rw [Submodule.coe_sum, vecMul_eq_sum]
  rfl

theorem spNbrR_mem (c : Fin n → ℤ) : c ᵥ* spNbrR K S ∈ spNbrSub K S := by
  rw [spNbrR_vecMul]; exact Submodule.coe_mem _

/-- **The rows of the basis of `L'`**: `(1/p) R B`. -/
def spNbrBm : Matrix (Fin n) (Fin n) ℚ := (K.p : ℚ)⁻¹ • ((spNbrR K S).map (Int.castRingHom ℚ) * S.B)

theorem spNbr_row (c : Fin n → ℤ) :
    toQ n c ᵥ* spNbrBm K S = (K.p : ℚ)⁻¹ • (toQ n (c ᵥ* spNbrR K S) ᵥ* S.B) := by
  rw [spNbrBm, vecMul_smul, ← vecMul_vecMul, ← spToQ_vecMul]

theorem spNbr_mem (c : Fin n → ℤ) : toQ n c ᵥ* spNbrBm K S ∈ K.L' := by
  rw [spNbr_row]; exact spNbrR_mem K S c

theorem spNbr_surj (x : Fin n → ℚ) (hx : x ∈ K.L') : ∃ c : Fin n → ℤ, toQ n c ᵥ* spNbrBm K S = x := by
  obtain ⟨c', hc'⟩ := S.surj _ (spNbr_p_smul K hx)
  have hp0 := K.p_ne_zero
  have hN : c' ∈ spNbrSub K S := by
    rw [mem_spNbrSub, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]; exact hx
  refine ⟨(spNbrBasis K S).repr ⟨c', hN⟩, ?_⟩
  have h : (⇑((spNbrBasis K S).repr ⟨c', hN⟩)) ᵥ* spNbrR K S = c' := by
    rw [spNbrR_vecMul]; exact congrArg Subtype.val ((spNbrBasis K S).sum_repr ⟨c', hN⟩)
  rw [spNbr_row, h, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]

/-- The coordinates of `p² eⱼ` in the basis. -/
def spNbrX : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j => ⇑((spNbrBasis K S).repr ⟨((K.p : ℤ) ^ 2) • Pi.single j 1, spNbrSub_sq K S _⟩)

theorem spNbrX_mul : spNbrX K S * spNbrR K S = ((K.p : ℤ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext j k
  rw [mul_apply_eq_vecMul]
  have h : spNbrX K S j ᵥ* spNbrR K S = ((K.p : ℤ) ^ 2) • Pi.single j 1 := by
    rw [spNbrR_vecMul]; exact congrArg Subtype.val ((spNbrBasis K S).sum_repr _)
  rw [h]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- The inverse of the rows: `Bi (1/p) X`. -/
def spNbrBi : Matrix (Fin n) (Fin n) ℚ := S.Bi * ((K.p : ℚ)⁻¹ • (spNbrX K S).map (Int.castRingHom ℚ))

theorem spNbr_hBi : spNbrBi K S * spNbrBm K S = 1 := by
  have hXR : (spNbrX K S).map (Int.castRingHom ℚ) * (spNbrR K S).map (Int.castRingHom ℚ) =
      ((K.p : ℚ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [← Matrix.map_mul, spNbrX_mul, spScal1]; push_cast; rfl
  have hp0 := K.p_ne_zero
  have e : spNbrBi K S * spNbrBm K S = ((K.p : ℚ)⁻¹ * (K.p : ℚ)⁻¹) •
      (S.Bi * ((spNbrX K S).map (Int.castRingHom ℚ) * (spNbrR K S).map (Int.castRingHom ℚ)) * S.B) := by
    simp only [spNbrBi, spNbrBm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [e, hXR, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, S.hBi, smul_smul]
  rw [show (K.p : ℚ)⁻¹ * (K.p : ℚ)⁻¹ * (K.p : ℚ) ^ 2 = 1 by field_simp, one_smul]

theorem spNbr_hBi' : spNbrBm K S * spNbrBi K S = 1 := mul_eq_one_comm.1 (spNbr_hBi K S)

theorem spNbr_rowmem (i : Fin n) : spNbrBm K S i ∈ K.L' := by
  have := spNbr_mem K S (Pi.single i 1)
  rwa [spToQ_single, spSingle_vecMul] at this

/-- **The Gram matrix of `L'`**, integral by `KneserData.integral_L'`. -/
def spNbrG : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (K.integral_L' _ (spNbr_rowmem K S i) _ (spNbr_rowmem K S j)).choose

theorem spNbrG_spec (i j : Fin n) : halfDot n (spNbrBm K S i) (spNbrBm K S j) = spNbrG K S i j :=
  (K.integral_L' _ (spNbr_rowmem K S i) _ (spNbr_rowmem K S j)).choose_spec

theorem spNbr_hgram : spNbrBm K S * (spNbrBm K S)ᵀ = (2 : ℚ) • (spNbrG K S).map (Int.castRingHom ℚ) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.map_apply, eq_intCast, ← spNbrG_spec, halfDot_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  ring

/-- The inverse of the Gram matrix over `ℚ`: `2 Biᵀ Bi`. -/
def spNbrH : Matrix (Fin n) (Fin n) ℚ := (2 : ℚ) • ((spNbrBi K S)ᵀ * spNbrBi K S)

theorem spNbr_HG : spNbrH K S * (spNbrG K S).map (Int.castRingHom ℚ) = 1 := by
  have hG : (spNbrG K S).map (Int.castRingHom ℚ) = (1 / 2 : ℚ) • (spNbrBm K S * (spNbrBm K S)ᵀ) := by
    rw [spNbr_hgram, smul_smul]; norm_num
  rw [hG, spNbrH, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (spNbrBi K S),
    spNbr_hBi, Matrix.one_mul, ← transpose_mul, spNbr_hBi', transpose_one]

/-- **The dual vectors lie in `L'`**: `L'` is self-dual (`RH.WittEight.kneser_dual`). -/
theorem spNbr_dual_mem (i : Fin n) : spNbrH K S i ᵥ* spNbrBm K S ∈ K.L' := by
  refine RH.WittEight.kneser_dual K S.selfDual _ fun l hl => ?_
  obtain ⟨c, rfl⟩ := spNbr_surj K S l hl
  refine ⟨c i, ?_⟩
  rw [spGram_dot _ _ (spNbr_hgram K S), dotProduct_mulVec, ← mul_apply_eq_vecMul, spNbr_HG]
  simp [dotProduct, Matrix.one_apply, toQ_apply]

theorem spNbr_dual_coord (i : Fin n) : ∃ d : Fin n → ℤ, toQ n d = spNbrH K S i := by
  obtain ⟨d, hd⟩ := spNbr_surj K S _ (spNbr_dual_mem K S i)
  refine ⟨d, ?_⟩
  have h := congrArg (· ᵥ* spNbrBi K S) hd
  simp only [vecMul_vecMul, spNbr_hBi', vecMul_one] at h
  exact h

/-- The integral inverse of the Gram matrix. -/
def spNbrGi : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i => (spNbr_dual_coord K S i).choose

theorem spNbr_hGi : spNbrGi K S * spNbrG K S = 1 := by
  have hH : (spNbrGi K S).map (Int.castRingHom ℚ) = spNbrH K S := by
    ext i j
    have := congrFun (spNbr_dual_coord K S i).choose_spec j
    rw [toQ_apply] at this
    simpa [spNbrGi] using this
  have h : (spNbrGi K S * spNbrG K S).map (Int.castRingHom ℚ) = (1 : Matrix (Fin n) (Fin n) ℤ).map
      (Int.castRingHom ℚ) := by
    rw [Matrix.map_mul, hH, spNbr_HG, Matrix.map_one _ (map_zero _) (map_one _)]
  ext i j
  have := congrFun (congrFun h i) j
  rw [Matrix.map_apply, Matrix.map_apply] at this
  exact (Int.castRingHom ℚ).injective_int this

/-- **(C) The basis of the neighbour**, for every Kneser step of every lattice with a basis. -/
def spBasisNbr : SpBasis n K.L' where
  B := spNbrBm K S
  Bi := spNbrBi K S
  G := spNbrG K S
  Gi := spNbrGi K S
  hBi := spNbr_hBi K S
  hgram := spNbr_hgram K S
  hGi := spNbr_hGi K S
  mem := spNbr_mem K S
  surj := spNbr_surj K S

end Nbr

/-! ### The pair for every Kneser step -/

section KneserPair

variable (E : Type) [Field E] [CMType E] [WeilData E] {n : ℕ} (K : KneserData (halfDot n)) (S : SpBasis n K.L)

/-- **Every Kneser step, at every rank, is two splittings of one space.** `W = hypSum Unit (S.space E)` splits over
`S.space E` and over the neighbour's space `(spBasisNbr K S).space E`, the second by the step's map
(`RH.D16Rung.kneser_plane`), which is an isometry of the two `hypSum`s carrying `ℤⁿ ⊕ ℤ²` onto itself; the two complements
are isometric over `E`. -/
theorem spKneserPair :
    Nonempty ((hypSum Unit (S.space E)).Splitting (S.space E) Unit) ∧
      Nonempty ((hypSum Unit (S.space E)).Splitting ((spBasisNbr K S).space E) Unit) ∧
      (spPairMat (E := E) S (spBasisNbr K S) (nbrIso (halfDot n) K.p K.v K.y))ᴴ * (hypSum Unit (S.space E)).J *
          spPairMat S (spBasisNbr K S) (nbrIso (halfDot n) K.p K.v K.y) =
        (hypSum Unit ((spBasisNbr K S).space E)).J ∧
      (plusU (spZ n)).map (spPsi S (spBasisNbr K S) (nbrIso (halfDot n) K.p K.v K.y)).toAddMonoidHom =
        plusU (spZ n) ∧
      (∃ a : GL (Fin n) E, a.1ᴴ * ((spBasisNbr K S).space E).J * a = (S.space E).J) := by
  obtain ⟨h1, h2, -, -, -, h6, h7⟩ :=
    spPair (E := E) S (spBasisNbr K S) _ (kneser_plane K).2.2.1 (kneser_plane K).1
  exact ⟨h1, h2, h6, h7, spLandherr S (spBasisNbr K S)⟩

/-- **The neighbour's splitting is adapted at every finite place**, for every Kneser step. -/
theorem spKneserPair_frame_int (i j : _) :
    (((((spPairSplitting (E := E) S (spBasisNbr K S) (nbrIso (halfDot n) K.p K.v K.y)
        (kneser_plane K).2.2.1).lAdelic.fromCols
      (spPairSplitting (E := E) S (spBasisNbr K S) (nbrIso (halfDot n) K.p K.v K.y)
        (kneser_plane K).2.2.1).kAdelic).fromCols
      (spPairSplitting (E := E) S (spBasisNbr K S) (nbrIso (halfDot n) K.p K.v K.y)
        (kneser_plane K).2.2.1).iAdelic) i j).2) ∈ Ô E :=
  spPair_frame_int S (spBasisNbr K S) _ (kneser_plane K).2.2.1 (kneser_plane K).1 i j

end KneserPair

/-- **A rational isometry between two lattices with bases is a unimodular congruence of their Gram matrices** (the
converse of `spGram_not_congr`). -/
theorem spGram_congr_of_isIsom {n : ℕ} {L L' : AddSubgroup (Fin n → ℚ)} (SB : SpBasis n L) (SD : SpBasis n L')
    (h : IsIsom L' L) : ∃ U U' : Matrix (Fin n) (Fin n) ℤ, U' * U = 1 ∧ U * SB.G * Uᵀ = SD.G := by
  obtain ⟨f, hf, hmap⟩ := h
  have hrowD : ∀ i, SD.B i ∈ L' := fun i => by
    have := SD.mem (Pi.single i 1); rwa [spToQ_single, spSingle_vecMul] at this
  have hrowB : ∀ i, SB.B i ∈ L := fun i => by
    have := SB.mem (Pi.single i 1); rwa [spToQ_single, spSingle_vecMul] at this
  have hfL : ∀ i, f (SD.B i) ∈ L := fun i => hmap ▸ AddSubgroup.mem_map_of_mem _ (hrowD i)
  choose U hU using fun i => SB.surj _ (hfL i)
  have hpre : ∀ j, ∃ x ∈ L', f x = SB.B j := fun j => by
    have h : SB.B j ∈ L'.map f.toAddMonoidHom := by rw [hmap]; exact hrowB j
    obtain ⟨x, hx, hfx⟩ := h
    exact ⟨x, hx, hfx⟩
  choose x hxL hx using hpre
  choose U' hU' using fun j => SD.surj _ (hxL j)
  set Uq := (Matrix.of U).map (Int.castRingHom ℚ)
  have hlin : ∀ a : Fin n → ℚ, f (a ᵥ* SD.B) = (a ᵥ* Uq) ᵥ* SB.B := by
    intro a
    rw [vecMul_eq_sum, map_sum, vecMul_vecMul, vecMul_eq_sum a (Uq * SB.B)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_apply_eq_vecMul, ← hU i]
    rfl
  have hBinj : ∀ a b : Fin n → ℚ, a ᵥ* SB.B = b ᵥ* SB.B → a = b := fun a b hab => by
    have := congrArg (· ᵥ* SB.Bi) hab
    simpa only [vecMul_vecMul, SB.hBBi, vecMul_one] using this
  refine ⟨Matrix.of U, Matrix.of U', ?_, ?_⟩
  · ext j k
    have h1 : (toQ n (U' j) ᵥ* Uq) ᵥ* SB.B = Pi.single j 1 ᵥ* SB.B := by
      rw [← hlin, hU' j, hx j, spSingle_vecMul]
    have h2 := congrFun (hBinj _ _ h1) k
    rw [← spToQ_vecMul] at h2
    rw [mul_apply_eq_vecMul]
    have h3 : (((U' j ᵥ* Matrix.of U) k : ℤ) : ℚ) = (Pi.single j (1 : ℚ) : Fin n → ℚ) k := h2
    by_cases hjk : j = k
    · subst hjk; simp only [Pi.single_eq_same] at h3; simp only [Matrix.one_apply_eq]; exact_mod_cast h3
    · rw [Pi.single_eq_of_ne (Ne.symm hjk)] at h3; rw [Matrix.one_apply_ne hjk]; exact_mod_cast h3
  · ext i j
    have h1 : halfDot n (SD.B i) (SD.B j) = halfDot n (f (SD.B i)) (f (SD.B j)) := by
      rw [halfDot_apply, halfDot_apply, hf]
    have hDi : SD.B i = Pi.single i (1 : ℚ) ᵥ* SD.B := (spSingle_vecMul _ _).symm
    have hDj : SD.B j = Pi.single j (1 : ℚ) ᵥ* SD.B := (spSingle_vecMul _ _).symm
    have h2 := SD.half (Pi.single i 1) (Pi.single j 1)
    rw [← hDi, ← hDj, h1, ← hU i, ← hU j, SB.half] at h2
    have h3 : (((Matrix.of U * SB.G * (Matrix.of U)ᵀ) i j : ℤ) : ℚ) = (SD.G i j : ℚ) := by
      have e1 : (((Matrix.of U * SB.G * (Matrix.of U)ᵀ) i j : ℤ) : ℚ) =
          frm (SB.G.map (Int.castRingHom ℚ)) (toQ n (U i)) (toQ n (U j)) := by
        show _ = toQ n (U i) ⬝ᵥ (SB.G.map (Int.castRingHom ℚ) *ᵥ toQ n (U j))
        simp [Matrix.mul_apply, dotProduct, mulVec, toQ_apply, Finset.mul_sum, mul_comm, mul_left_comm]
        rw [Finset.sum_comm]
      have e2 : frm (SD.G.map (Int.castRingHom ℚ)) (Pi.single i 1) (Pi.single j 1) = (SD.G i j : ℚ) := by
        show Pi.single i 1 ⬝ᵥ (SD.G.map (Int.castRingHom ℚ) *ᵥ Pi.single j 1) = _
        rw [mulVec_single_one, single_dotProduct, one_mul]; simp
      rw [e1, h2, e2]
    exact_mod_cast h3

/-! ## 3. Rank 26 -/

section Rank26

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- The tree's `spaceLeech` (`SplittingSpace`) is the space of `basisLeech`. -/
theorem basisLeech_space : basisLeech.space E = spaceLeech E := rfl
/-- **`N(A₁²⁴)` as a grh-compact space.** -/
def spaceGolay : Space E (Fin 24) 1 := basisGolay.space E

/-- The step of rank 26: the inverse of the map of `leech_rank26`, carrying `N(A₁²⁴) ⊕ U` onto `Λ ⊕ U`. -/
def spStep26 : ((Fin 24 → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((Fin 24 → ℚ) × ℚ × ℚ) :=
  nbrIsoInv (halfDot 24) 2 (toQ 24 (leechM 23)) (toQ 24 leechY)

/-- **Rootless and rootful at rank 24, one space at rank 26, in grh-compact's terms.** `W = hypSum Unit (spaceLeech E)`
splits over `spaceLeech E` and over `spaceGolay E`; the step's matrix is an isometry
`hypSum Unit (spaceGolay E) ≅ hypSum Unit (spaceLeech E)`, integral with integral inverse; the complements are not
congruent over `ℤ` (`leech_not_isIsom`), are isometric over `E`, and their theta functions differ by `48 Δ`. -/
theorem spRank26 :
    Nonempty ((hypSum Unit (spaceLeech E)).Splitting (spaceLeech E) Unit) ∧
      Nonempty ((hypSum Unit (spaceLeech E)).Splitting (spaceGolay E) Unit) ∧
      (spPairMat (E := E) basisLeech basisGolay spStep26)ᴴ * (hypSum Unit (spaceLeech E)).J *
          spPairMat basisLeech basisGolay spStep26 = (hypSum Unit (spaceGolay E)).J ∧
      (plusU (spZ 24)).map (spPsi basisLeech basisGolay spStep26).toAddMonoidHom = plusU (spZ 24) ∧
      (¬ ∃ U U' : Matrix (Fin 24) (Fin 24) ℤ, U' * U = 1 ∧ U * basisLeech.G * Uᵀ = basisGolay.G) ∧
      (∃ a : GL (Fin 24) E, a.1ᴴ * (spaceGolay E).J * a = (spaceLeech E).J) ∧
      (∀ τ : UpperHalfPlane, thetaL (latA golayLeech) τ - thetaL leechQ τ = 48 * ModularForm.discriminant τ) := by
  obtain ⟨h1, h2, -, -, -, h6, h7⟩ := spPair (E := E) basisLeech basisGolay spStep26 leech_rank26.2.2.2
    leech_rank26.2.1
  exact ⟨h1, h2, h6, h7, spGram_not_congr basisLeech basisGolay leech_not_isIsom, spLandherr basisLeech basisGolay,
    fun τ => (leech_theta_contrast.2.2 τ).1⟩

/-- **Rank 26: the `N(A₁²⁴)` splitting of `hypSum Unit (spaceLeech E)` is adapted at every finite place.** -/
theorem spRank26_frame_int (i j : _) :
    (((((spPairSplitting (E := E) basisLeech basisGolay spStep26 leech_rank26.2.2.2).lAdelic.fromCols
      (spPairSplitting (E := E) basisLeech basisGolay spStep26 leech_rank26.2.2.2).kAdelic).fromCols
      (spPairSplitting (E := E) basisLeech basisGolay spStep26 leech_rank26.2.2.2).iAdelic) i j).2) ∈ Ô E :=
  spPair_frame_int basisLeech basisGolay spStep26 leech_rank26.2.2.2 leech_rank26.2.1 i j

/-- Both splittings that remove the plane from the two `hypSum`s of rank 26 are adapted (grh-compact's instance). -/
theorem spRank26_adapted :
    Nonempty (IsBaseAdapted (removePlanes Unit (spaceLeech E))) ∧
      Nonempty (IsBaseAdapted (removePlanes Unit (spaceGolay E))) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

theorem spNegCount24 : negCount (1 : Fin 24 → ℤˣ) = 0 := by
  simp only [negCount, Pi.one_apply, Fintype.card_eq_zero_iff]
  exact ⟨fun x => absurd x.2 (by decide)⟩

/-- **The equal-rank theta ratio on both `hypSum`s of rank 26** (grh-compact's `exists_equalRankThetaRatio_value`, with
`k = 12`: `card (Fin 24) = 2·12 + 2·negCount 1`). -/
theorem spRank26_equalRank (μ : NumberField.InfinitePlace E → ℤ) (hμ : ∀ v, 12 ≤ μ v) :
    (∃ v, IsRapidDatum v ∧ ∃ C ≠ 0, ∀ 𝔠 : SplitTameChar E μ,
        equalRankThetaRatio (hypSum Unit (spaceLeech E)) 𝔠 v = C) ∧
      ∃ v, IsRapidDatum v ∧ ∃ C ≠ 0, ∀ 𝔠 : SplitTameChar E μ,
        equalRankThetaRatio (hypSum Unit (spaceGolay E)) 𝔠 v = C := by
  have hk : Fintype.card (Fin 24) = 2 * 12 + 2 * negCount (1 : Fin 24 → ℤˣ) := by rw [spNegCount24]; rfl
  exact ⟨exists_equalRankThetaRatio_value (spaceLeech E) μ 12 hk hμ,
    exists_equalRankThetaRatio_value (spaceGolay E) μ 12 hk hμ⟩

end Rank26

/-- **The step of `leech_rank26` as a `KneserData`**: `N(A₁²⁴)` at `p = 2` along `(−3, 1, …, 1)`, dual `2e₁`. -/
def golayKneser : KneserData (halfDot 24) where
  L := latA golayLeech
  p := 2
  hp := Nat.prime_two
  v := toQ 24 (leechM 23)
  y := toQ 24 leechY
  hv := ⟨leechM 23, leechV_mem_constrA, rfl⟩
  hy := ⟨leechY, leechY_mem, rfl⟩
  hyv := by rw [halfDot_toQ, leechY_dot]; norm_num
  hvv := ⟨2, by rw [halfDot_toQ, leechV_dot]; norm_num⟩
  symm := halfDot_symm 24
  integral := latA_integral golayLeech_orth
  even := latA_even fun y hy => constrA_even_of_doublyEven golayLeech golayLeech_doublyEven hy

/-- Its neighbour is the Leech lattice (`leechQ_eq_neighbour`). -/
theorem golayKneser_L' : golayKneser.L' = leechQ := leechQ_eq_neighbour.symm

/-- **(A) as an instance of (C)**: from the basis of `N(A₁²⁴)` alone, `spBasisNbr` gives a basis of the Leech lattice, and
`hypSum Unit (spaceGolay E)` has the second splitting over its space. -/
theorem spRank26_nbr (E : Type) [Field E] [CMType E] [WeilData E] :
    Nonempty ((hypSum Unit (spaceGolay E)).Splitting (spaceGolay E) Unit) ∧
      Nonempty ((hypSum Unit (spaceGolay E)).Splitting ((spBasisNbr golayKneser basisGolay).space E) Unit) ∧
      golayKneser.L' = leechQ :=
  ⟨(spKneserPair E golayKneser basisGolay).1, (spKneserPair E golayKneser basisGolay).2.1, golayKneser_L'⟩

/-! ## 4. Rank 10 -/

/-- **The basis of `E8`**: `rootB`, Gram `CartanMatrix.E₈`, inverse `e8Inv` (`RH.OpenAIERH.Tensor`). -/
def basisE8 : SpBasis 8 e8 where
  B := rootBQ
  Bi := rootBinvQ
  G := CartanMatrix.E₈
  Gi := e8Inv
  hBi := by convert rootBinvQ_mul
  hgram := by
    have h : rootBQ = rootB.map (Int.castRingHom ℚ) := rfl
    rw [h, ← Matrix.transpose_map, ← Matrix.map_mul, gram_rootB]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast]
    push_cast; ring
  hGi := by convert e8Inv_mul
  mem c := by
    rw [← cast_phi]
    exact AddSubgroup.mem_map.2 ⟨phi c, phi_mem c, rfl⟩
  surj x hx := by
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hx
    obtain ⟨c, rfl⟩ := phi_surjective hy
    exact ⟨c, (cast_phi c).symm⟩

section Rank10

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- The tree's `spaceE8` (`SplittingSpace`) is the space of `basisE8`. -/
theorem basisE8_space : basisE8.space E = spaceE8 E := rfl

/-- **The basis of the neighbour of `E8` at `p`** (`spBasisNbr`). -/
def basisE8Nbr (p : ℕ) (hp : p.Prime) : SpBasis 8 (e8Kneser p hp).L' := spBasisNbr (e8Kneser p hp) basisE8

/-- **Rank 10 at every prime.** `hypSum Unit (spaceE8 E)` splits over `spaceE8 E` and, by the step of `e8Kneser p`, over the
neighbour's space; the step's matrix is an integral isometry; the complements are isometric over `E`; and since `E8` has one
class (`RH.WittEight.e8Kneser_isIsom`), the neighbour's Gram matrix is `E₈`'s up to `GL(8, ℤ)`. -/
theorem spRank10 (p : ℕ) (hp : p.Prime) :
    Nonempty ((hypSum Unit (spaceE8 E)).Splitting (spaceE8 E) Unit) ∧
      Nonempty ((hypSum Unit (spaceE8 E)).Splitting ((basisE8Nbr p hp).space E) Unit) ∧
      (spPairMat (E := E) basisE8 (basisE8Nbr p hp) (nbrIso (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y))ᴴ *
          (hypSum Unit (spaceE8 E)).J *
          spPairMat basisE8 (basisE8Nbr p hp) (nbrIso (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y) =
        (hypSum Unit ((basisE8Nbr p hp).space E)).J ∧
      (plusU (spZ 8)).map
          (spPsi basisE8 (basisE8Nbr p hp) (nbrIso (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y)).toAddMonoidHom =
        plusU (spZ 8) ∧
      (∃ a : GL (Fin 8) E, a.1ᴴ * ((basisE8Nbr p hp).space E).J * a = (spaceE8 E).J) ∧
      ∃ U U' : Matrix (Fin 8) (Fin 8) ℤ, U' * U = 1 ∧ U * CartanMatrix.E₈ * Uᵀ = (basisE8Nbr p hp).G :=
  ⟨(spKneserPair E (e8Kneser p hp) basisE8).1, (spKneserPair E (e8Kneser p hp) basisE8).2.1,
    (spKneserPair E (e8Kneser p hp) basisE8).2.2.1, (spKneserPair E (e8Kneser p hp) basisE8).2.2.2.1,
    (spKneserPair E (e8Kneser p hp) basisE8).2.2.2.2,
    spGram_congr_of_isIsom basisE8 (basisE8Nbr p hp) (RH.WittEight.e8Kneser_isIsom p hp)⟩

/-- **Rank 10, the second splitting over `E8` itself.** At every prime `p` the step of `E8` followed by the isometry of its
neighbour with `E8` (`RH.WittEight.e8_plane_aut`) is an automorphism `f` of `E8 ⊕ U` with `e ↦` a vector of `e`-coordinate
`p`; through it `hypSum Unit (spaceE8 E)` has a second splitting over `spaceE8 E`, with integral matrix, adapted at every
finite place. -/
theorem spRank10_aut (p : ℕ) (hp : p.Prime) :
    ∃ (f : ((Fin 8 → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((Fin 8 → ℚ) × ℚ × ℚ))
      (hf : ∀ X Y, formU (halfDot 8) (f X) (f Y) = formU (halfDot 8) X Y),
      (plusU e8).map f.toAddMonoidHom = plusU e8 ∧ (f (0, 1, 0)).2.1 = p ∧
      (spPairSplitting (E := E) basisE8 basisE8 f hf).k =
        spPairMat basisE8 basisE8 f * (removePlanes Unit (spaceE8 E)).k ∧
      (spPairMat (E := E) basisE8 basisE8 f)ᴴ * (hypSum Unit (spaceE8 E)).J * spPairMat basisE8 basisE8 f =
        (hypSum Unit (spaceE8 E)).J ∧
      (plusU (spZ 8)).map (spPsi basisE8 basisE8 f).toAddMonoidHom = plusU (spZ 8) ∧
      ∀ i j, (((((spPairSplitting (E := E) basisE8 basisE8 f hf).lAdelic.fromCols
        (spPairSplitting (E := E) basisE8 basisE8 f hf).kAdelic).fromCols
        (spPairSplitting (E := E) basisE8 basisE8 f hf).iAdelic) i j).2) ∈ Ô E := by
  obtain ⟨g, -, -, h3, h4, h5⟩ := RH.WittEight.e8_plane_aut p hp
  obtain ⟨-, -, hk, -, -, h6, h7⟩ := spPair (E := E) basisE8 basisE8 _ h4 h3
  exact ⟨_, h4, h3, h5, hk, h6, h7, fun i j => spPair_frame_int basisE8 basisE8 _ h4 h3 i j⟩

end Rank10

end RH.PlaneJoins

end

#print axioms RH.PlaneJoins.spToQ_vecMul
#print axioms RH.PlaneJoins.spToQ_single
#print axioms RH.PlaneJoins.spSingle_vecMul
#print axioms RH.PlaneJoins.spA_row_mem
#print axioms RH.PlaneJoins.spA_mem
#print axioms RH.PlaneJoins.spA_recon
#print axioms RH.PlaneJoins.spA_surj
#print axioms RH.PlaneJoins.spBasisOfA
#print axioms RH.PlaneJoins.golay_hW_c
#print axioms RH.PlaneJoins.golay_hgram_c
#print axioms RH.PlaneJoins.golay_hinv_c
#print axioms RH.PlaneJoins.golay_hW
#print axioms RH.PlaneJoins.golay_hgram
#print axioms RH.PlaneJoins.golay_hinv
#print axioms RH.PlaneJoins.basisGolay
#print axioms RH.PlaneJoins.SpBasis.selfDual
#print axioms RH.PlaneJoins.spFinrank_sub
#print axioms RH.PlaneJoins.spBasisSub
#print axioms RH.PlaneJoins.spGram_dot
#print axioms RH.PlaneJoins.spNbr_p_smul
#print axioms RH.PlaneJoins.spNbr_p_smul_L
#print axioms RH.PlaneJoins.spNbrSub_sq
#print axioms RH.PlaneJoins.spNbr_surj
#print axioms RH.PlaneJoins.spNbrX_mul
#print axioms RH.PlaneJoins.spNbr_hBi
#print axioms RH.PlaneJoins.spNbr_hgram
#print axioms RH.PlaneJoins.spNbr_HG
#print axioms RH.PlaneJoins.spNbr_dual_mem
#print axioms RH.PlaneJoins.spNbr_hGi
#print axioms RH.PlaneJoins.spBasisNbr
#print axioms RH.PlaneJoins.spKneserPair
#print axioms RH.PlaneJoins.spKneserPair_frame_int
#print axioms RH.PlaneJoins.spGram_congr_of_isIsom
#print axioms RH.PlaneJoins.basisLeech_space
#print axioms RH.PlaneJoins.spaceGolay
#print axioms RH.PlaneJoins.spStep26
#print axioms RH.PlaneJoins.spRank26
#print axioms RH.PlaneJoins.spRank26_frame_int
#print axioms RH.PlaneJoins.spRank26_adapted
#print axioms RH.PlaneJoins.spNegCount24
#print axioms RH.PlaneJoins.spRank26_equalRank
#print axioms RH.PlaneJoins.golayKneser
#print axioms RH.PlaneJoins.golayKneser_L'
#print axioms RH.PlaneJoins.spRank26_nbr
#print axioms RH.PlaneJoins.basisE8
#print axioms RH.PlaneJoins.basisE8_space
#print axioms RH.PlaneJoins.basisE8Nbr
#print axioms RH.PlaneJoins.spRank10
#print axioms RH.PlaneJoins.spRank10_aut
