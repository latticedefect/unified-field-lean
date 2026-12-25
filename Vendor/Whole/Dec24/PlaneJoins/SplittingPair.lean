import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.SplittingSpace
import Vendor.Whole.Dec24.PlaneJoins.LeechPlane
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair

/-!
# Two splittings of one space: `D16⁺` and `E8 ⊕ E8` at rank 18 in grh-compact's terms

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"; the coordinator: "prove
the two things you listed as still open, and with them the statement the whole item was for".

**1. Bases and spaces.**
* `SpBasis`: a `ℤ`-basis of a lattice in `ℚⁿ` for `½ x·y`, with Gram matrix and an integral inverse of it.
  `SpBasis.posDef`, `G_symm`, `det_isUnit`, and `SpBasis.space` (`spSpace` on the Gram matrix).
* `spBasisOfCert`: the tree's certified bases (`RH.D16Rung.Cert`: `Cert.mem`, `Cert.surj`, `hgram`, `hinv`, `hrecon`).
  `basisD16` is `certD` (`BD`, `GD`) and `basisE8E8` is `certH`.
* `basisLeech`: `½ leechM`, from `leech_gram`, `leechM_mul_N`, `leech_gram_inv` and `mem_leechQ`.
* **`spaceD16`**, **`spaceH2`**: `D16⁺` and `E8 ⊕ E8` as grh-compact spaces `Space E (Fin 16) 1`.

**2. The pair.**
* `spPsi`: a map of `ℚⁿ ⊕ U` in the coordinates of two bases.
  * `spPsi_form`: it is an isometry of the two Gram forms plus the plane.
  * `spPsi_lattice`: it carries `ℤⁿ ⊕ ℤ²` onto itself when the map carries `L' ⊕ U` onto `L ⊕ U`.
* `spMat_isom2`, `spTransport`, `spPairMat`, `spPairMat_isom`, **`spPairSplitting`**, **`spPair`**: the one space
  `hypSum Unit (space L)` has `removePlanes` over `space L` and a second splitting over `space L'`. The frames differ by
  the step's matrix, which is an isometry `hypSum Unit (space L') ≅ hypSum Unit (space L)`, integral with integral
  inverse.
* `spGram_not_congr`: a unimodular congruence of the Gram matrices would be an isometry of the lattices.
* `spLandherr`: the two complements are isometric over `E` (grh-compact's `Space.landherr`).
* **`spRank18`**: all of this for `E8 ⊕ E8` and `D16⁺`, through `e8e8_d16_rank18` and `d16_not_e8e8`, together with
  equal theta coefficients (`theta_pair`).

**3. Adaptedness.**
* `spTransport_frame`, `spMat_int`, **`spPair_frame_int`**, **`spRank18_frame_int`**: the `D16⁺` splitting is adapted
  at every finite place.
* `spRank18_adapted`: both `removePlanes` are adapted.
* `spRank18_equalRank`: grh-compact's `exists_equalRankThetaRatio_value` on both `hypSum`s, with `k = 8`
  (`spNegCount16`).

**4. The archimedean half.** **`spStep_not_adapted_inf`**: for `p² > 1` the moved frame of `spStepSplitting` is not
orthonormal at any infinite place. If it were, the step would be unitary for the majorant there, which is `1` on the
plane (`isOrthoIntegral_hypSpace`). But the step's `(f, f)` entry is `p` (`spStep_ff`).

Not here:
* Rank 26 and rank 10. `spPair` needs a `ℤ`-basis of both lattices. The tree has one for `leechQ` (`basisLeech`), but
  none for `latA golayLeech` and none for the neighbours `(e8Kneser p hp).L'`.
* An identification of grh-compact's theta integrals with `thetaA`. `theta_pair` and `spRank18_equalRank` sit side by
  side, unjoined.
* A proof that the step's splitting of the rank-18 pair is adapted at infinity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.OpenAIERH.Tensor

/-- `(k • 1).map` over `ℚ`, for any decidability instance on the index. -/
theorem spScal1 {m : Type*} [Fintype m] [DecidableEq m] (k : ℤ) :
    ((k • (1 : Matrix m m ℤ)).map (Int.castRingHom ℚ)) = (k : ℚ) • (1 : Matrix m m ℚ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, eq_intCast]
  · simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero, map_zero]

/-! ## 1. Bases of the lattices, and their spaces -/

/-- A `ℤ`-basis of a lattice `L ⊆ ℚⁿ` for `½ x · y`: rows `B`, a left inverse `Bi`, the Gram matrix `G`
(`B Bᵀ = 2 G`) with an integral inverse `Gi`, and the proof that the rows span `L`. -/
structure SpBasis (n : ℕ) (L : AddSubgroup (Fin n → ℚ)) where
  B : Matrix (Fin n) (Fin n) ℚ
  Bi : Matrix (Fin n) (Fin n) ℚ
  G : Matrix (Fin n) (Fin n) ℤ
  Gi : Matrix (Fin n) (Fin n) ℤ
  hBi : Bi * B = 1
  hgram : B * Bᵀ = (2 : ℚ) • G.map (Int.castRingHom ℚ)
  hGi : Gi * G = 1
  mem : ∀ c : Fin n → ℤ, toQ n c ᵥ* B ∈ L
  surj : ∀ x ∈ L, ∃ c : Fin n → ℤ, toQ n c ᵥ* B = x

namespace SpBasis

variable {n : ℕ} {L : AddSubgroup (Fin n → ℚ)} (S : SpBasis n L)

theorem hBBi : S.B * S.Bi = 1 := mul_eq_one_comm.1 S.hBi

theorem dot (c c' : Fin n → ℚ) : (c ᵥ* S.B) ⬝ᵥ (c' ᵥ* S.B) = 2 * (c ⬝ᵥ (S.G.map (Int.castRingHom ℚ) *ᵥ c')) := by
  rw [← mulVec_transpose S.B c', dotProduct_mulVec, vecMul_vecMul, S.hgram, vecMul_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_mulVec]

theorem half (c c' : Fin n → ℚ) :
    halfDot n (c ᵥ* S.B) (c' ᵥ* S.B) = frm (S.G.map (Int.castRingHom ℚ)) c c' := by
  rw [halfDot_apply, S.dot]
  show _ = c ⬝ᵥ _
  ring

theorem G_symm : S.Gᵀ = S.G := by
  have h : (S.B * S.Bᵀ)ᵀ = S.B * S.Bᵀ := by rw [transpose_mul, transpose_transpose]
  rw [S.hgram, transpose_smul] at h
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, transpose_apply, map_apply, smul_eq_mul, eq_intCast] at this
  have h2 : ((S.G j i : ℤ) : ℚ) = S.G i j := by linarith
  exact_mod_cast h2

theorem det_isUnit : IsUnit S.G.det := Matrix.isUnit_det_of_left_inverse S.hGi

/-- **The Gram matrix is positive definite over `ℝ`**: it is `½ Bᵀᴴ Bᵀ` with `Bᵀ` invertible. -/
theorem posDef : (S.G.map (Int.cast : ℤ → ℝ)).PosDef := by
  set A := S.Bᵀ.map (Rat.castHom ℝ)
  have hA : Aᴴ * A = (2 : ℝ) • S.G.map (Int.cast : ℤ → ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [A, ← Matrix.transpose_map, transpose_transpose, ← Matrix.map_mul, S.hgram]
    ext i j
    simp
  have hinj : Function.Injective A.mulVec := by
    have hL : (S.Biᵀ.map (Rat.castHom ℝ)) * A = 1 := by
      simp only [A, ← Matrix.map_mul, ← transpose_mul, S.hBBi, transpose_one]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    intro x y hxy
    have := congrArg ((S.Biᵀ.map (Rat.castHom ℝ)) *ᵥ ·) hxy
    rw [mulVec_mulVec, mulVec_mulVec, hL, one_mulVec, one_mulVec] at this
    exact this
  have hP := (Matrix.PosDef.conjTranspose_mul_self A hinj).smul (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [hA, smul_smul] at hP
  convert hP using 1
  ext i j; simp

/-- **The grh-compact space of the lattice** (`spSpace` on its Gram matrix). -/
def space (E : Type) [Field E] [CMType E] [WeilData E] : Space E (Fin n) 1 :=
  spSpace E S.G S.G_symm S.det_isUnit S.posDef

end SpBasis

/-- **The basis of a certified Construction A lattice** (`RH.D16Rung.Cert`: `B Bᵀ = 2G`, `Gi G = 1`,
`Bᵀ Gi B = 2`, and the rows span: `Cert.mem`, `Cert.surj`). -/
def spBasisOfCert {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) : SpBasis 16 (latA gen) where
  B := C.B.map (Int.castRingHom ℚ)
  Bi := (1 / 2 : ℚ) • (C.Bᵀ * C.Gi).map (Int.castRingHom ℚ)
  G := C.G
  Gi := C.Gi
  hBi := by
    rw [Matrix.smul_mul, ← Matrix.map_mul]
    ext i j
    have h := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℤ => ((M i j : ℤ) : ℚ)) C.hrecon
    beta_reduce at h
    rw [Matrix.smul_apply, Matrix.map_apply, eq_intCast, h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  hgram := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, C.hgram]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast]
    push_cast; ring
  hGi := by
    ext i j
    have h := congrFun (congrFun C.hinv i) j
    by_cases hij : i = j
    · subst hij; simpa using h
    · simpa [hij] using h
  mem c := by
    refine mem_latA.2 ⟨c ᵥ* C.B, C.mem c, ?_⟩
    funext j; simp [toQ_apply, vecMul, dotProduct]
  surj x hx := by
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    obtain ⟨c, rfl⟩ := C.surj hy
    exact ⟨c, by funext j; simp [toQ_apply, vecMul, dotProduct]⟩

/-- **The basis of `D16⁺`**: the tree's certified basis `certD` (`RH.D16Rung.BD`, Gram `GD`). -/
def basisD16 : SpBasis 16 (latA d16Gen) := spBasisOfCert certD

/-- **The basis of `E8 ⊕ E8`** as Construction A of `H₈ ⊕ H₈`: `certH` (`BH`, `GH`). -/
def basisE8E8 : SpBasis 16 (latA H2) := spBasisOfCert certH

/-- **The basis of the Leech lattice** `leechQ = ½ (rows of leechM)` (`leech_gram`, `leechM_mul_N`, `leech_gram_inv`). -/
def basisLeech : SpBasis 24 leechQ where
  B := (1 / 2 : ℚ) • RH.LeechLattice.leechM.map (Int.castRingHom ℚ)
  Bi := (1 / 4 : ℚ) • RH.LeechLattice.leechN.map (Int.castRingHom ℚ)
  G := RH.LeechLattice.leechGram
  Gi := RH.LeechLattice.leechGramInv
  hBi := by
    have hMN : RH.LeechLattice.leechM * RH.LeechLattice.leechN = (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by
      ext i j
      have h := congrFun (congrFun RH.LeechLattice.leechM_mul_N i) j
      by_cases hij : i = j
      · subst hij; simpa using h
      · simpa [hij] using h
    have hq : RH.LeechLattice.leechM.map (Int.castRingHom ℚ) * RH.LeechLattice.leechN.map (Int.castRingHom ℚ) =
        (8 : ℚ) • 1 := by
      rw [← Matrix.map_mul, hMN, spScal1]; norm_num
    have h1 : RH.LeechLattice.leechM.map (Int.castRingHom ℚ) *
        ((1 / 8 : ℚ) • RH.LeechLattice.leechN.map (Int.castRingHom ℚ)) = 1 := by
      rw [Matrix.mul_smul, hq, smul_smul]; norm_num
    have h2 := mul_eq_one_comm.1 h1
    rw [Matrix.smul_mul] at h2
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    convert h2 using 2
    norm_num
  hgram := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_map, ← Matrix.map_mul,
      RH.LeechLattice.leech_gram]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast]
    push_cast; ring
  hGi := by
    ext i j
    have h := congrFun (congrFun RH.LeechLattice.leech_gram_inv i) j
    by_cases hij : i = j
    · subst hij; simpa using h
    · simpa [hij] using h
  mem c := by
    refine mem_leechQ.2 ⟨c ᵥ* RH.LeechLattice.leechM, RH.LeechLattice.mem_leechInt.2 ⟨c, rfl⟩, ?_⟩
    funext j; simp [toQ_apply, vecMul, dotProduct, Finset.mul_sum]; ring_nf
  surj x hx := by
    obtain ⟨y, hy, rfl⟩ := mem_leechQ.1 hx
    obtain ⟨c, rfl⟩ := RH.LeechLattice.mem_leechInt.1 hy
    exact ⟨c, by funext j; simp [toQ_apply, vecMul, dotProduct, Finset.mul_sum]; ring_nf⟩

section Spaces
variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- **`D16⁺` as a grh-compact space.** -/
def spaceD16 : Space E (Fin 16) 1 := basisD16.space E
/-- **`E8 ⊕ E8` as a grh-compact space**, in the coordinates of `certH`. -/
def spaceH2 : Space E (Fin 16) 1 := basisE8E8.space E

end Spaces

/-! ## 2. The pair of splittings of one space -/

section PairQ

variable {n : ℕ}

/-- The coordinate change `(c, a, b) ↦ (c B, a, b)` of `ℚⁿ ⊕ U`. -/
def spCoord (B : Matrix (Fin n) (Fin n) ℚ) : ((Fin n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((Fin n → ℚ) × ℚ × ℚ) :=
  (Matrix.vecMulLinear B).prodMap LinearMap.id

theorem spCoord_apply (B : Matrix (Fin n) (Fin n) ℚ) (X : (Fin n → ℚ) × ℚ × ℚ) :
    spCoord B X = (X.1 ᵥ* B, X.2) := rfl

variable {L L' : AddSubgroup (Fin n → ℚ)} (SB : SpBasis n L) (SD : SpBasis n L')
  (f : ((Fin n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((Fin n → ℚ) × ℚ × ℚ))

/-- **A map of `ℚⁿ ⊕ U` in the coordinates of the two bases**: `L'`-coordinates in, `L`-coordinates out. -/
def spPsi : ((Fin n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((Fin n → ℚ) × ℚ × ℚ) := spCoord SB.Bi ∘ₗ f ∘ₗ spCoord SD.B

/-- An isometry of `½ x·y ⊕ U` is, in the two bases, an isometry from the Gram form of `L'` plus the plane to that of
`L` plus the plane. -/
theorem spPsi_form (hf : ∀ X Y, formU (halfDot n) (f X) (f Y) = formU (halfDot n) X Y)
    (X Y : (Fin n → ℚ) × ℚ × ℚ) :
    formU (frm (SB.G.map (Int.castRingHom ℚ))) (spPsi SB SD f X) (spPsi SB SD f Y) =
      formU (frm (SD.G.map (Int.castRingHom ℚ))) X Y := by
  have h := hf (spCoord SD.B X) (spCoord SD.B Y)
  simp only [spPsi, LinearMap.comp_apply]
  simp only [formU, spCoord_apply] at h ⊢
  rw [← SB.half, ← SD.half, vecMul_vecMul, vecMul_vecMul, SB.hBi, vecMul_one, vecMul_one]
  exact h

/-- The integer points `ℤⁿ ⊂ ℚⁿ`. -/
def spZ (n : ℕ) : AddSubgroup (Fin n → ℚ) := (toQ n).range

/-- **The map carries the integer points onto the integer points**: if `f` carries `L' ⊕ U` onto `L ⊕ U`, then in the
two bases it is an automorphism of `ℤⁿ ⊕ ℤ²`. -/
theorem spPsi_lattice (hmap : (plusU L').map f.toAddMonoidHom = plusU L) :
    (plusU (spZ n)).map (spPsi SB SD f).toAddMonoidHom = plusU (spZ n) := by
  ext Z
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨⟨c, hc⟩, ha, hb⟩ := mem_plusU.1 hX
    have hmem : spCoord SD.B X ∈ plusU L' := by
      refine mem_plusU.2 ⟨?_, ha, hb⟩
      rw [spCoord_apply, ← hc]; exact SD.mem c
    have hL : f (spCoord SD.B X) ∈ plusU L := hmap ▸ AddSubgroup.mem_map_of_mem _ hmem
    obtain ⟨hx, ha', hb'⟩ := mem_plusU.1 hL
    obtain ⟨c', hc'⟩ := SB.surj _ hx
    refine mem_plusU.2 ⟨⟨c', ?_⟩, ha', hb'⟩
    show toQ n c' = (f (spCoord SD.B X)).1 ᵥ* SB.Bi
    rw [← hc', vecMul_vecMul, SB.hBBi, vecMul_one]
  · intro hZ
    obtain ⟨⟨c, hc⟩, ha, hb⟩ := mem_plusU.1 hZ
    have hmem : spCoord SB.B Z ∈ plusU L := by
      refine mem_plusU.2 ⟨?_, ha, hb⟩
      rw [spCoord_apply, ← hc]; exact SB.mem c
    rw [← hmap] at hmem
    obtain ⟨X', hX', hfX⟩ := hmem
    obtain ⟨hx', ha', hb'⟩ := mem_plusU.1 hX'
    obtain ⟨c', hc'⟩ := SD.surj _ hx'
    refine ⟨(toQ n c', X'.2), mem_plusU.2 ⟨⟨c', rfl⟩, ha', hb'⟩, ?_⟩
    have hX'' : spCoord SD.B (toQ n c', X'.2) = X' := by
      rw [spCoord_apply]; exact Prod.ext hc' rfl
    show spCoord SB.Bi (f (spCoord SD.B (toQ n c', X'.2))) = Z
    rw [hX'']
    have : f X' = spCoord SB.B Z := hfX
    rw [this, spCoord_apply, spCoord_apply, vecMul_vecMul, SB.hBBi, vecMul_one]

end PairQ

/-- `spMat_isom` for two forms. -/
theorem spMat_isom2 {n : Type*} [Fintype n] [DecidableEq n] (J J' : Matrix n n ℚ)
    (g : ((n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((n → ℚ) × ℚ × ℚ))
    (hg : ∀ X Y, formU (frm J) (g X) (g Y) = formU (frm J') X Y) : (spMat g)ᵀ * Jp J * spMat g = Jp J' := by
  apply spBil_ext
  intro X Y
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, spMat_mulVec, spMat_mulVec,
    Jp_form, Jp_form, hg]

section PairSpace

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- A splitting carried along an isometry `T` of two spaces is a splitting of the other, over the same complement. -/
def spTransport {n n₀ p : Type} [Fintype n] [Fintype n₀] [Fintype p] {s s' : n → ℤˣ} {s₀ : n₀ → ℤˣ}
    {W : Space E n s} {W' : Space E n s'} {V₀ : Space E n₀ s₀} (D : W'.Splitting V₀ p) (T : Matrix n n E)
    (hT : Tᴴ * W.J * T = W'.J) : W.Splitting V₀ p :=
  have key : ∀ {a b : Type} (A : Matrix n a E) (B : Matrix n b E), (T * A)ᴴ * W.J * (T * B) = Aᴴ * W'.J * B := by
    intro a b A B
    rw [conjTranspose_mul, show Aᴴ * Tᴴ * W.J * (T * B) = Aᴴ * (Tᴴ * W.J * T) * B by
      simp only [Matrix.mul_assoc], hT]
  { k := T * D.k, l := T * D.l, i := T * D.i
    gram_kk := by rw [key]; exact D.gram_kk
    gram_ll := by rw [key]; exact D.gram_ll
    gram_lk := by rw [key]; exact D.gram_lk
    gram_ii := by rw [key]; exact D.gram_ii
    gram_ik := by rw [key]; exact D.gram_ik
    gram_il := by rw [key]; exact D.gram_il
    card_eq := D.card_eq }

variable {n : ℕ} {L L' : AddSubgroup (Fin n → ℚ)} (SB : SpBasis n L) (SD : SpBasis n L')
  (f : ((Fin n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((Fin n → ℚ) × ℚ × ℚ))
  (hf : ∀ X Y, formU (halfDot n) (f X) (f Y) = formU (halfDot n) X Y)

theorem SpBasis.space_J {M : AddSubgroup (Fin n → ℚ)} (S : SpBasis n M) :
    (S.space E).J = (S.G.map (Int.castRingHom ℚ)).map (Rat.castHom E) :=
  spSpace_J S.G S.G_symm S.det_isUnit S.posDef

/-- The step in the coordinates of `hypSum Unit`: the matrix of `spPsi`, base-changed and reindexed. -/
def spPairMat : Matrix ((Unit ⊕ Unit) ⊕ Fin n) ((Unit ⊕ Unit) ⊕ Fin n) E :=
  ((spMat (spPsi SB SD f)).map (Rat.castHom E)).submatrix (spIdx2 (Fin n)) (spIdx2 (Fin n))

include hf in
/-- **`hypSum Unit (space L')` and `hypSum Unit (space L)` are isometric** by the step's matrix. -/
theorem spPairMat_isom :
    (spPairMat (E := E) SB SD f)ᴴ * (hypSum Unit (SB.space E)).J * spPairMat SB SD f =
      (hypSum Unit (SD.space E)).J := by
  rw [spHypSum_J _ _ SB.space_J, spHypSum_J _ _ SD.space_J, spPairMat, conjTranspose_submatrix, spStar_map,
    submatrix_mul_equiv, submatrix_mul_equiv, ← Matrix.map_mul, ← Matrix.map_mul,
    spMat_isom2 _ _ _ (spPsi_form SB SD f hf)]

/-- **The second splitting**: `removePlanes Unit (space L')` carried by the step to a splitting of
`hypSum Unit (space L)` over `space L'`. -/
def spPairSplitting : (hypSum Unit (SB.space E)).Splitting (SD.space E) Unit :=
  spTransport (removePlanes Unit (SD.space E)) (spPairMat SB SD f) (spPairMat_isom SB SD f hf)

/-- **One space, two splittings with the two complements.** `W = hypSum Unit (space L)` splits as
`removePlanes Unit (space L)` over `space L` and as `spPairSplitting` over `space L'`; the second's frames are the step
applied to those of `removePlanes Unit (space L')`; and the step's matrix is an isometry `hypSum Unit (space L') →
hypSum Unit (space L)` that is integral with integral inverse (it carries `ℤⁿ ⊕ ℤ²` onto itself). -/
theorem spPair (hmap : (plusU L').map f.toAddMonoidHom = plusU L) :
    Nonempty ((hypSum Unit (SB.space E)).Splitting (SB.space E) Unit) ∧
      Nonempty ((hypSum Unit (SB.space E)).Splitting (SD.space E) Unit) ∧
      (spPairSplitting SB SD f hf).k = spPairMat SB SD f * (removePlanes Unit (SD.space E)).k ∧
      (spPairSplitting SB SD f hf).l = spPairMat SB SD f * (removePlanes Unit (SD.space E)).l ∧
      (spPairSplitting SB SD f hf).i = spPairMat SB SD f * (removePlanes Unit (SD.space E)).i ∧
      (spPairMat (E := E) SB SD f)ᴴ * (hypSum Unit (SB.space E)).J * spPairMat SB SD f =
        (hypSum Unit (SD.space E)).J ∧
      (plusU (spZ n)).map (spPsi SB SD f).toAddMonoidHom = plusU (spZ n) :=
  ⟨⟨removePlanes Unit _⟩, ⟨spPairSplitting SB SD f hf⟩, rfl, rfl, rfl, spPairMat_isom SB SD f hf,
    spPsi_lattice SB SD f hmap⟩

end PairSpace

/-! ### Not isometric over `ℤ`, isometric over the field -/

/-- **A unimodular congruence of the Gram matrices would be an isometry of the lattices.** -/
theorem spGram_not_congr {n : ℕ} {L L' : AddSubgroup (Fin n → ℚ)} (SB : SpBasis n L) (SD : SpBasis n L')
    (h : ¬ IsIsom L' L) :
    ¬ ∃ U U' : Matrix (Fin n) (Fin n) ℤ, U' * U = 1 ∧ U * SB.G * Uᵀ = SD.G := by
  rintro ⟨U, U', hUU, hG⟩
  apply h
  set Uq := U.map (Int.castRingHom ℚ)
  set Uq' := U'.map (Int.castRingHom ℚ)
  have hUUq : Uq' * Uq = 1 := by
    simp only [Uq, Uq', ← Matrix.map_mul, hUU]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hGq : Uq * SB.G.map (Int.castRingHom ℚ) * Uqᵀ = SD.G.map (Int.castRingHom ℚ) := by
    simp only [Uq, ← Matrix.transpose_map, ← Matrix.map_mul, hG]
  refine ⟨Matrix.vecMulLinear (SD.Bi * Uq * SB.B), fun x y => ?_, ?_⟩
  · simp only [Matrix.vecMulLinear_apply]
    have hx : x = (x ᵥ* SD.Bi) ᵥ* SD.B := by rw [vecMul_vecMul, SD.hBi, vecMul_one]
    have hy : y = (y ᵥ* SD.Bi) ᵥ* SD.B := by rw [vecMul_vecMul, SD.hBi, vecMul_one]
    have ex : x ᵥ* (SD.Bi * Uq * SB.B) = ((x ᵥ* SD.Bi) ᵥ* Uq) ᵥ* SB.B := by
      simp only [vecMul_vecMul, Matrix.mul_assoc]
    have ey : y ᵥ* (SD.Bi * Uq * SB.B) = ((y ᵥ* SD.Bi) ᵥ* Uq) ᵥ* SB.B := by
      simp only [vecMul_vecMul, Matrix.mul_assoc]
    rw [ex, ey, SB.dot]
    conv_rhs => rw [hx, hy, SD.dot]
    rw [← hGq, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← mulVec_transpose Uq (y ᵥ* SD.Bi),
      mulVec_mulVec]
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := SD.surj x hx
      show (toQ n c ᵥ* SD.B) ᵥ* (SD.Bi * Uq * SB.B) ∈ L
      have : (toQ n c ᵥ* SD.B) ᵥ* (SD.Bi * Uq * SB.B) = toQ n (c ᵥ* U) ᵥ* SB.B := by
        rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, SD.hBBi, Matrix.one_mul, ← vecMul_vecMul]
        congr 1
        funext j; simp [Uq, toQ_apply, vecMul, dotProduct]
      rw [this]; exact SB.mem _
    · intro hz
      obtain ⟨c, rfl⟩ := SB.surj z hz
      refine ⟨toQ n (c ᵥ* U') ᵥ* SD.B, SD.mem _, ?_⟩
      show (toQ n (c ᵥ* U') ᵥ* SD.B) ᵥ* (SD.Bi * Uq * SB.B) = toQ n c ᵥ* SB.B
      rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, SD.hBBi, Matrix.one_mul, ← vecMul_vecMul]
      congr 1
      have : toQ n (c ᵥ* U') = toQ n c ᵥ* Uq' := by funext j; simp [Uq', toQ_apply, vecMul, dotProduct]
      rw [this, vecMul_vecMul, hUUq, vecMul_one]

/-- **Isometric over the field** (grh-compact's `Space.landherr`): two spaces of one rank and one signature. -/
theorem spLandherr {E : Type} [Field E] [CMType E] [WeilData E] {n : ℕ} {L L' : AddSubgroup (Fin n → ℚ)}
    (SB : SpBasis n L) (SD : SpBasis n L') :
    ∃ a : GL (Fin n) E, a.1ᴴ * (SD.space E).J * a = (SB.space E).J :=
  (SD.space E).landherr (SB.space E)

/-! ## 3. Rank 18: `D16⁺` and `E8 ⊕ E8` -/

/-- The step of rank 18 (`RH.D16Rung.e8e8_d16_rank18`). -/
def spStep18 : ((Fin 16 → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((Fin 16 → ℚ) × ℚ × ℚ) :=
  nbrIso (halfDot 16) 2 (toQ 16 v2) (toQ 16 (BH 0))

/-- **Two classes at rank 16, one space at rank 18, in grh-compact's terms.** The one space
`W = hypSum Unit (spaceH2 E)` (`E8 ⊕ E8` plus the plane) has the splitting `removePlanes` over `spaceH2 E` and a second
splitting over `spaceD16 E`, built from the step; the step's matrix is an isometry
`hypSum Unit (spaceD16 E) ≅ hypSum Unit (spaceH2 E)`, integral with integral inverse; the complements are not congruent
over `ℤ` (`d16_not_e8e8`), are isometric over `E` (`Space.landherr`), and have the same theta series
(`theta_pair`, `theta_d16_eq_e8e8`). -/
theorem spRank18 (E : Type) [Field E] [CMType E] [WeilData E] :
    Nonempty ((hypSum Unit (spaceH2 E)).Splitting (spaceH2 E) Unit) ∧
      Nonempty ((hypSum Unit (spaceH2 E)).Splitting (spaceD16 E) Unit) ∧
      (spPairMat (E := E) basisE8E8 basisD16 spStep18)ᴴ * (hypSum Unit (spaceH2 E)).J *
          spPairMat basisE8E8 basisD16 spStep18 = (hypSum Unit (spaceD16 E)).J ∧
      (plusU (spZ 16)).map (spPsi basisE8E8 basisD16 spStep18).toAddMonoidHom = plusU (spZ 16) ∧
      (¬ ∃ U U' : Matrix (Fin 16) (Fin 16) ℤ, U' * U = 1 ∧ U * basisE8E8.G * Uᵀ = basisD16.G) ∧
      (∃ a : GL (Fin 16) E, a.1ᴴ * (spaceD16 E).J * a = (spaceH2 E).J) ∧
      (∀ m, rL (latA d16Gen) m = rL (latA H2) m) := by
  have hf : ∀ X Y, formU (halfDot 16) (spStep18 X) (spStep18 Y) = formU (halfDot 16) X Y :=
    e8e8_d16_rank18.2.2.1
  obtain ⟨h1, h2, -, -, -, h6, h7⟩ := spPair (E := E) basisE8E8 basisD16 spStep18 hf e8e8_d16_rank18.1
  exact ⟨h1, h2, h6, h7, spGram_not_congr basisE8E8 basisD16 d16_not_e8e8, spLandherr basisE8E8 basisD16,
    theta_pair.2.1⟩

/-! ### The second splitting is adapted at every finite place -/

section FiniteAdapted

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The frame of a transported splitting is the transported frame (`ratMap_mul_toAdele`, `ratMap_mul_ratMap`). -/
theorem spTransport_frame {n n₀ p : Type} [Fintype n] [Fintype n₀] [Fintype p] {s s' : n → ℤˣ} {s₀ : n₀ → ℤˣ}
    {W : Space E n s} {W' : Space E n s'} {V₀ : Space E n₀ s₀} (D : W'.Splitting V₀ p) (T : Matrix n n E)
    (hT : Tᴴ * W.J * T = W'.J) :
    ((spTransport D T hT).lAdelic.fromCols (spTransport D T hT).kAdelic).fromCols (spTransport D T hT).iAdelic =
      W.ratMap W' T * ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic) := by
  simp only [Matrix.mul_fromCols, Space.Splitting.lAdelic, Space.Splitting.kAdelic, Space.Splitting.iAdelic]
  rw [Space.ratMap_mul_toAdele, Space.ratMap_mul_toAdele, Space.ratMap_mul_ratMap]
  rfl

variable {n : ℕ} {L L' : AddSubgroup (Fin n → ℚ)} (SB : SpBasis n L) (SD : SpBasis n L')
  (f : ((Fin n → ℚ) × ℚ × ℚ) →ₗ[ℚ] ((Fin n → ℚ) × ℚ × ℚ))
  (hf : ∀ X Y, formU (halfDot n) (f X) (f Y) = formU (halfDot n) X Y)

include SB SD in
/-- **The step's matrix is integral** when it carries `L' ⊕ U` onto `L ⊕ U`. -/
theorem spMat_int (hmap : (plusU L').map f.toAddMonoidHom = plusU L) (r c : Fin n ⊕ Fin 2) :
    ∃ m : ℤ, spMat (spPsi SB SD f) r c = m := by
  have h := congrFun (spMat_mulVec (spPsi SB SD f) (spFromv (Pi.single c 1))) r
  rw [spTov_fromv, mulVec_single_one] at h
  let sc : Fin n ⊕ Fin 2 → ℤ := Pi.single c 1
  have hsc : ∀ r', ((sc r' : ℤ) : ℚ) = (Pi.single c (1 : ℚ) : Fin n ⊕ Fin 2 → ℚ) r' := by
    intro r'; simp only [sc, Pi.single_apply]; split_ifs <;> simp
  have hX : spFromv (Pi.single c (1 : ℚ)) ∈ plusU (spZ n) := by
    refine mem_plusU.2 ⟨⟨fun i => sc (Sum.inl i), ?_⟩, ⟨sc (Sum.inr 0), hsc _⟩, ⟨sc (Sum.inr 1), hsc _⟩⟩
    funext i; exact hsc _
  have hY : spPsi SB SD f (spFromv (Pi.single c 1)) ∈ plusU (spZ n) := by
    rw [← spPsi_lattice SB SD f hmap]; exact AddSubgroup.mem_map_of_mem _ hX
  obtain ⟨⟨z, hz⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_plusU.1 hY
  have hc : spMat (spPsi SB SD f) r c = tov (spPsi SB SD f (spFromv (Pi.single c 1))) r := h
  rcases r with i | i
  · exact ⟨z i, by rw [hc]; show (spPsi SB SD f (spFromv (Pi.single c 1))).1 i = _; rw [← hz]; rfl⟩
  · fin_cases i
    · exact ⟨a, by rw [hc, ha]; rfl⟩
    · exact ⟨b, by rw [hc, hb]; rfl⟩

/-- **The second splitting is adapted at every finite place**: the finite part of its adelic frame is integral (the
points of both spaces are integral, `spSpace_x_fin`, and the step's matrix is integral, `spMat_int`). -/
theorem spPair_frame_int (hmap : (plusU L').map f.toAddMonoidHom = plusU L) (i j : _) :
    (((((spPairSplitting (E := E) SB SD f hf).lAdelic.fromCols (spPairSplitting (E := E) SB SD f hf).kAdelic).fromCols
      (spPairSplitting (E := E) SB SD f hf).iAdelic) i j).2) ∈ Ô E := by
  rw [show spPairSplitting (E := E) SB SD f hf = spTransport _ _ _ from rfl, spTransport_frame]
  set T := spPairMat (E := E) SB SD f
  set F := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)
  set ν := (((removePlanes Unit (SD.space E)).lAdelic.fromCols (removePlanes Unit (SD.space E)).kAdelic).fromCols
    (removePlanes Unit (SD.space E)).iAdelic)
  have hxB := spHypSum_x_int (SB.space E) (spSpace_x_fin SB.G SB.G_symm SB.det_isUnit SB.posDef)
  have hxD := spHypSum_x_int (SD.space E) (spSpace_x_fin SD.G SD.G_symm SD.det_isUnit SD.posDef)
  have hν : ∀ a b, (ν a b).2 ∈ Ô E := (IsBaseAdapted.isOrthoIntegral (D := removePlanes Unit (SD.space E))).2
  have hT : ∀ a b, algebraMap E (𝔸f E) (T a b) ∈ Ô E := by
    intro a b
    obtain ⟨m, hm⟩ := spMat_int SB SD f hmap (spIdx2 (Fin n) a) (spIdx2 (Fin n) b)
    have : algebraMap E (𝔸f E) (T a b) = ((m : ℤ) : 𝔸f E) := by
      simp only [T, spPairMat, submatrix_apply, map_apply, eq_ratCast, hm]; push_cast; simp
    rw [this]; exact intCast_mem _ _
  set A := (hypSum Unit (SB.space E)).x⁻¹.1
  set C := (hypSum Unit (SD.space E)).x.1
  have h1 : (A * T.map toAdele * C * ν).map F = A.map F * T.map (algebraMap E (𝔸f E)) * C.map F * ν.map F := by
    simp only [Matrix.map_mul]
    congr 3
  have key : ((A * T.map toAdele * C * ν) i j).2 = (A.map F * T.map (algebraMap E (𝔸f E)) * C.map F * ν.map F) i j := by
    rw [← h1]; rfl
  show ((A * T.map toAdele * C * ν) i j).2 ∈ Ô E
  rw [key]
  refine IsIntMatrix.mul (IsIntMatrix.mul (IsIntMatrix.mul ?_ ?_) ?_) ?_ i j
  · intro a b; simpa [A, F, RingHom.coe_snd] using hxB.2 a b
  · intro a b; simpa using hT a b
  · intro a b; simpa [C, F, RingHom.coe_snd] using hxD.1 a b
  · intro a b; simpa [F, RingHom.coe_snd] using hν a b

/-- **Rank 18: the `D16⁺` splitting of `hypSum Unit (spaceH2 E)` is adapted at every finite place.** -/
theorem spRank18_frame_int (i j : _) :
    (((((spPairSplitting (E := E) basisE8E8 basisD16 spStep18 e8e8_d16_rank18.2.2.1).lAdelic.fromCols
      (spPairSplitting (E := E) basisE8E8 basisD16 spStep18 e8e8_d16_rank18.2.2.1).kAdelic).fromCols
      (spPairSplitting (E := E) basisE8E8 basisD16 spStep18 e8e8_d16_rank18.2.2.1).iAdelic) i j).2) ∈ Ô E :=
  spPair_frame_int basisE8E8 basisD16 spStep18 e8e8_d16_rank18.2.2.1 e8e8_d16_rank18.1 i j

end FiniteAdapted

/-! ## 4. What grh-compact's theorems see of the pair -/

section Theorems

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- Both splittings that remove the plane from the two `hypSum`s are adapted (grh-compact's instance), the hypothesis
`[IsBaseAdapted A]` of `exchange_of_partners`, `exists_stdExchange_removing_planes` and `descentsVanish_add_planes`. -/
theorem spRank18_adapted :
    Nonempty (IsBaseAdapted (removePlanes Unit (spaceH2 E))) ∧ Nonempty (IsBaseAdapted (removePlanes Unit (spaceD16 E))) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

theorem spNegCount16 : negCount (1 : Fin 16 → ℤˣ) = 0 := by
  simp only [negCount, Pi.one_apply, Fintype.card_eq_zero_iff]
  exact ⟨fun x => absurd x.2 (by decide)⟩

/-- **The equal-rank theta ratio on both `hypSum`s** (grh-compact's `exists_equalRankThetaRatio_value`, with
`k = 8`: `card (Fin 16) = 2·8 + 2·negCount 1`): for weights `μ ≥ 8`, on `hypSum Unit (spaceD16 E)` and on
`hypSum Unit (spaceH2 E)` the ratio is a nonzero constant independent of the tame character. -/
theorem spRank18_equalRank (μ : NumberField.InfinitePlace E → ℤ) (hμ : ∀ v, 8 ≤ μ v) :
    (∃ v, IsRapidDatum v ∧ ∃ C ≠ 0, ∀ 𝔠 : SplitTameChar E μ,
        equalRankThetaRatio (hypSum Unit (spaceD16 E)) 𝔠 v = C) ∧
      ∃ v, IsRapidDatum v ∧ ∃ C ≠ 0, ∀ 𝔠 : SplitTameChar E μ,
        equalRankThetaRatio (hypSum Unit (spaceH2 E)) 𝔠 v = C := by
  have hk : Fintype.card (Fin 16) = 2 * 8 + 2 * negCount (1 : Fin 16 → ℤˣ) := by rw [spNegCount16]; rfl
  exact ⟨exists_equalRankThetaRatio_value (spaceD16 E) μ 8 hk hμ,
    exists_equalRankThetaRatio_value (spaceH2 E) μ 8 hk hμ⟩

end Theorems

/-! ## 5. The archimedean half of `IsBaseAdapted` fails for the moved frame -/

section Archimedean

variable {E : Type} [Field E] [CMType E] [WeilData E]

theorem spRe_star_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) : (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem spStar_mulVec_dot {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem spStep_ff {n : Type*} [Fintype n] (J : Matrix n n ℚ) {p : ℚ} (hp : p ≠ 0) (v y : n → ℚ) :
    spStep J p v y (Sum.inr 1) (Sum.inr 1) = p := by
  have h := congrFun (spStep_mulVec J p v y (spFromv (Pi.single (Sum.inr 1) 1))) (Sum.inr 1)
  rw [spTov_fromv, mulVec_single_one] at h
  have hX : spFromv (Pi.single (Sum.inr (1 : Fin 2)) (1 : ℚ) : n ⊕ Fin 2 → ℚ) = (0, 0, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; simp [spFromv]
    · simp [spFromv]
    · simp [spFromv]
  rw [hX, nbrIso_apply _ hp] at h
  simpa [tov] using h

/-- **The moved frame is not orthonormal at any infinite place** (the negation of the archimedean half of
`IsBaseAdapted`), whenever `p² > 1`: an orthonormal moved frame would make the step unitary for the majorant at `w`,
which is `1` on the plane (`isOrthoIntegral_hypSpace`), but the step sends `f` to a vector with `f`-coordinate `p`. -/
theorem spStep_not_adapted_inf {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) (J : Matrix n n ℚ)
    (hV : V.J = J.map (Rat.castHom E)) (hJ : ∀ x y, frm J x y = frm J y x) {p : ℚ} (hp : p ≠ 0) (hp1 : 1 < p ^ 2)
    (v y : n → ℚ) (w : NumberField.InfinitePlace E) :
    ((((spStepSplitting V J hV hJ hp v y).lAdelic.fromCols (spStepSplitting V J hV hJ hp v y).kAdelic).fromCols
        (spStepSplitting V J hV hJ hp v y).iAdelic).map (evalInf w))ᴴ *
      (((spStepSplitting V J hV hJ hp v y).lAdelic.fromCols (spStepSplitting V J hV hJ hp v y).kAdelic).fromCols
        (spStepSplitting V J hV hJ hp v y).iAdelic).map (evalInf w) ≠ 1 := by
  intro hM
  set g := ((spStep J p v y).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n) with hgdef
  have hF := spMove_frame (removePlanes Unit V) g (spStep_hypSum V J hV hJ hp v y)
  have hfr : spStepSplitting V J hV hJ hp v y = spMove (removePlanes Unit V) g (spStep_hypSum V J hV hJ hp v y) := rfl
  rw [hfr, hF, Matrix.map_mul] at hM
  set ν := ((removePlanes Unit V).lAdelic.fromCols (removePlanes Unit V).kAdelic).fromCols (removePlanes Unit V).iAdelic
  set N := ν.map (evalInf w)
  set Mg := ((hypSum Unit V).ratMap (hypSum Unit V) g).map (evalInf w)
  have hN : Nᴴ * N = 1 := (IsBaseAdapted.isOrthoIntegral (D := removePlanes Unit V)).1 w
  have hN' : N * Nᴴ = 1 := mul_eq_one_comm.1 hN
  have hMg : Mgᴴ * Mg = 1 := by
    have h1 : Nᴴ * (Mgᴴ * Mg) * N = 1 := by
      rw [← hM, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    calc Mgᴴ * Mg = (N * Nᴴ) * (Mgᴴ * Mg) * (N * Nᴴ) := by rw [hN', Matrix.one_mul, Matrix.mul_one]
      _ = N * (Nᴴ * (Mgᴴ * Mg) * N) * Nᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hN']
  -- the blocks of the point at `w`
  set Xi := (hypSum Unit V).x⁻¹.1.map (evalInf w)
  set X := (hypSum Unit V).x.1.map (evalInf w)
  set Gc := (g.map toAdele).map (evalInf w)
  have hXiX : Xi * X = 1 := by
    simp only [Xi, X, ← Matrix.map_mul, Units.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hXXi : X * Xi = 1 := mul_eq_one_comm.1 hXiX
  have hMgdef : Mg = Xi * Gc * X := by
    simp only [Mg, Xi, X, Gc, Space.ratMap, Matrix.map_mul]
  have hinv : (hypSum Unit V).x⁻¹ = blockGL ((hypSpace E Unit).x⁻¹, V.x⁻¹) := by
    rw [← Prod.inv_mk, map_inv]; rfl
  set Ah := (hypSpace E Unit).x⁻¹.1.map (evalInf w)
  set AV := V.x⁻¹.1.map (evalInf w)
  have hAh : Ahᴴ * Ah = 1 := by
    have := isOrthoIntegral_hypSpace (E := E) (p := Unit)
    simp only [IsOrthoIntegral] at this
    exact this.2.1 w
  have hXi : Xi = fromBlocks Ah 0 0 AV := by
    simp only [Xi]
    rw [hinv]
    ext (a | a) (b | b) <;> simp [blockGL, Ah, AV, -Matrix.coe_units_inv]
  set fi : (Unit ⊕ Unit) ⊕ n := Sum.inl (Sum.inr ())
  set u : (Unit ⊕ Unit) ⊕ n → ℂ := Pi.single fi 1
  have key : star (Xi *ᵥ (Gc *ᵥ u)) ⬝ᵥ (Xi *ᵥ (Gc *ᵥ u)) = star (Xi *ᵥ u) ⬝ᵥ (Xi *ᵥ u) := by
    have e : Mg *ᵥ (Xi *ᵥ u) = Xi *ᵥ (Gc *ᵥ u) := by
      rw [hMgdef, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hXXi, Matrix.mul_one, ← mulVec_mulVec]
    rw [← e, spStar_mulVec_dot, hMg, one_mulVec]
  have hsplit : ∀ z : (Unit ⊕ Unit) ⊕ n → ℂ, (star (Xi *ᵥ z) ⬝ᵥ (Xi *ᵥ z)).re =
      ∑ a, Complex.normSq ((Ah *ᵥ (z ∘ Sum.inl)) a) + ∑ a, Complex.normSq ((AV *ᵥ (z ∘ Sum.inr)) a) := by
    intro z
    rw [spRe_star_dot, hXi, fromBlocks_mulVec, Fintype.sum_sum_type]
    simp
  have hunit : ∀ z : Unit ⊕ Unit → ℂ, ∑ a, Complex.normSq ((Ah *ᵥ z) a) = ∑ a, Complex.normSq (z a) := by
    intro z
    rw [← spRe_star_dot, ← spRe_star_dot, spStar_mulVec_dot, hAh, one_mulVec]
  have h1 := congrArg Complex.re key
  rw [hsplit, hsplit, hunit, hunit] at h1
  have hu1 : (u ∘ Sum.inr) = 0 := by funext i; simp [u, fi]
  have hu2 : ∑ a, Complex.normSq ((u ∘ Sum.inl) a) = 1 := by
    rw [Fintype.sum_sum_type]; simp [u, fi]
  rw [hu1, mulVec_zero, hu2] at h1
  simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at h1
  have hGc : (Gc *ᵥ u) fi = (p : ℂ) := by
    rw [mulVec_single_one]
    show Gc fi fi = (p : ℂ)
    simp only [Gc, map_apply, g, submatrix_apply, evalInf_apply, toAdele_apply_fst, fi]
    rw [show spIdx2 n (Sum.inl (Sum.inr ())) = Sum.inr 1 from rfl, spStep_ff J hp v y]
    simp
  have hge : Complex.normSq ((Gc *ᵥ u) fi) ≤ ∑ a, Complex.normSq (((Gc *ᵥ u) ∘ Sum.inl) a) := by
    rw [Fintype.sum_sum_type]
    have h0 := Complex.normSq_nonneg ((Gc *ᵥ u) (Sum.inl (Sum.inl ())))
    simp only [Fintype.univ_unit, Finset.sum_singleton, Function.comp_apply, fi]
    linarith
  have hnn : 0 ≤ ∑ a, Complex.normSq ((AV *ᵥ ((Gc *ᵥ u) ∘ Sum.inr)) a) :=
    Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _
  have hsq : Complex.normSq (p : ℂ) = (p : ℝ) ^ 2 := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]; ring
  have hp1' : (1 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hp1
  rw [hGc, hsq] at hge
  linarith

end Archimedean

end RH.PlaneJoins

end

#print axioms RH.PlaneJoins.spScal1
#print axioms RH.PlaneJoins.SpBasis.hBBi
#print axioms RH.PlaneJoins.SpBasis.dot
#print axioms RH.PlaneJoins.SpBasis.half
#print axioms RH.PlaneJoins.SpBasis.G_symm
#print axioms RH.PlaneJoins.SpBasis.det_isUnit
#print axioms RH.PlaneJoins.SpBasis.posDef
#print axioms RH.PlaneJoins.SpBasis.space
#print axioms RH.PlaneJoins.spBasisOfCert
#print axioms RH.PlaneJoins.basisD16
#print axioms RH.PlaneJoins.basisE8E8
#print axioms RH.PlaneJoins.basisLeech
#print axioms RH.PlaneJoins.spaceD16
#print axioms RH.PlaneJoins.spaceH2
#print axioms RH.PlaneJoins.spCoord
#print axioms RH.PlaneJoins.spCoord_apply
#print axioms RH.PlaneJoins.spPsi
#print axioms RH.PlaneJoins.spPsi_form
#print axioms RH.PlaneJoins.spZ
#print axioms RH.PlaneJoins.spPsi_lattice
#print axioms RH.PlaneJoins.spMat_isom2
#print axioms RH.PlaneJoins.spTransport
#print axioms RH.PlaneJoins.SpBasis.space_J
#print axioms RH.PlaneJoins.spPairMat
#print axioms RH.PlaneJoins.spPairMat_isom
#print axioms RH.PlaneJoins.spPairSplitting
#print axioms RH.PlaneJoins.spPair
#print axioms RH.PlaneJoins.spGram_not_congr
#print axioms RH.PlaneJoins.spLandherr
#print axioms RH.PlaneJoins.spStep18
#print axioms RH.PlaneJoins.spRank18
#print axioms RH.PlaneJoins.spTransport_frame
#print axioms RH.PlaneJoins.spMat_int
#print axioms RH.PlaneJoins.spPair_frame_int
#print axioms RH.PlaneJoins.spRank18_frame_int
#print axioms RH.PlaneJoins.spRank18_adapted
#print axioms RH.PlaneJoins.spNegCount16
#print axioms RH.PlaneJoins.spRank18_equalRank
#print axioms RH.PlaneJoins.spRe_star_dot
#print axioms RH.PlaneJoins.spStar_mulVec_dot
#print axioms RH.PlaneJoins.spStep_ff
#print axioms RH.PlaneJoins.spStep_not_adapted_inf
