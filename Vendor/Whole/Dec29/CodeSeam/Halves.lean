import Vendor.Whole.Dec29.AmplituhedronCodes.Defects

/-!
# The two moves of the `E₈` code are two repetition codes, and Construction A of each is `D₄`

**Used by name.** The `E₈` code `hamGen` (`RH.CodeLadder.hamGen`, the tree's `RM(1, 3)`, `rowCode_hamGen`) and its two
moves `e8Moves` (`RH.AmplituhedronCodes.e8Moves`: `00001111`, `11110000`, words of the code by `e8Moves_mem`, the two
disjoint moves of the defect bound `e8_cells_lose`); Construction A (`RH.OpenAIERH.Tensor.constrA`, `rowCode`, `redN`);
direct sums of codes (`RH.CodeLadder.blockGen`, `blk`, `constrA_blockGen_iff`, `blockGen_mul`, `blockGen_transpose`,
`blockGen_map`, `blockGen_smul`, `blockGen_one`); Mathlib's `CartanMatrix.D 4`.

**New here.**
* **`rowCode_moves_eq`**, **`moves_le_e8`**: the span of the two moves is the direct sum `rep₄ ⊕ rep₄` of two repetition
  codes of length 4 (`rep4Pair`, blocks `0–3` and `4–7`), inside the `E₈` code.
* **`codeClass`**, **`codeClass_eq_zero_iff`**, **`codeClass_surj`**, **`glueQuot`**, **`card_glueQuot`**: the class map
  `w ↦ (w₀ + w₁, w₀ + w₂)` on the `E₈` code has kernel exactly `rep₄ ⊕ rep₄` and image all of `(ℤ/2)²`, so the quotient of the
  `E₈` code by the span of the two moves is `(ℤ/2)²`, four classes: the code's glue.
* **`constrA_iso_half`**: Construction A with a certified basis when the form is not unimodular (the tree's `constrA_iso`
  needs an integral inverse of the form; here the inverse is `K / 2` with `B K = K B = 2` and `gen K ≡ 0 mod 2`).
* **`rep4_lattice`**: Construction A of `rep₄ = {0000, 1111}` with `½ x · y` is `ℤ⁴` with the form `CartanMatrix.D 4`
  (`d4B`: `2e₁`, `−(1, 1, 1, 1)`, `2e₂`, `2e₃`), determinant `4` (`d4_det`); **`rep4_roots`**: it has 24 vectors of norm 2.
* **`moves_lattice`**: Construction A of the span of the two moves is `D₄ ⊕ D₄`: a vector lies in it exactly when each block
  of four lies in Construction A of `rep₄` (`mem_moves_iff_blk`), and it is `ℤ⁸` with the form `D₄ ⊕ D₄` (`d4Pair`).

**What it says.** The two moves of the defect bound are the two `D₄` of `E₈`: as codes, the moves span `rep₄ ⊕ rep₄` with
quotient `(ℤ/2)²` in the `E₈` code; as lattices, Construction A of `rep₄ ⊕ rep₄` is `D₄ ⊕ D₄` inside Construction A of the
`E₈` code. The index (4) and the match with the glue of `RH.GrassmannCluster` are in `Seam.lean`.

**Triviality check.** `rowCode_moves_eq` and the class statements are finite checks over 16 words (kernel `decide`), and
not the same expression twice: `codeClass` is defined from three coordinates and its kernel on the code is proved to be the
span of the two moves. `rep4_lattice` is not true by construction: the basis must reduce to words, have Gram `2 D₄`, and
rebuild every vector of Construction A (`d4K`, checked: `d4B d4K = d4K d4B = 2`, `rep₄ d4K ≡ 0`). `rep4_roots` counts the
`5⁴` integer vectors of the box `[−2, 2]⁴` by the kernel after proving that every norm-2 vector lies in the box.
-/

set_option autoImplicit false

namespace RH.CodeSeam

open Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.AmplituhedronCodes

/-! ## 1. The moves span `rep₄ ⊕ rep₄`, and the quotient of the `E₈` code by them is `(ℤ/2)²` -/

/-- A word lies in the code of `gen` exactly when it is a combination of the rows. -/
theorem mem_rowCode_iff {k n : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (w : Fin n → ZMod 2) :
    w ∈ rowCode gen ↔ ∃ b, b ᵥ* gen = w := by
  simp [rowCode, LinearMap.mem_range]

/-- The repetition code of length 4: the words `0000` and `1111`. -/
def rep4 : Matrix (Fin 1) (Fin 4) (ZMod 2) := !![1, 1, 1, 1]

/-- `rep₄ ⊕ rep₄`, the block code on the coordinates `0–3` and `4–7` (`RH.CodeLadder.blockGen`). -/
def rep4Pair : Matrix (Fin (2 * 1)) (Fin (2 * 4)) (ZMod 2) := blockGen fun _ : Fin 2 => rep4

theorem rep4Pair_eq : rep4Pair = (!![1, 1, 1, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 1, 1] : Matrix (Fin 2) (Fin 8) (ZMod 2)) := by
  decide +kernel

/-- The two moves of `RH.AmplituhedronCodes.e8Moves` as the rows of a generator matrix. -/
def movesGen : Matrix (Fin 2) (Fin 8) (ZMod 2) := Matrix.of e8Moves

theorem movesGen_apply (j : Fin 2) : movesGen j = e8Moves j := rfl

/-- The code of `movesGen` is the span of the two moves. -/
theorem rowCode_moves_eq_span : rowCode movesGen = Submodule.span (ZMod 2) (Set.range e8Moves) := by
  rw [rowCode, range_vecMulLinear]
  rfl

/-- **The two moves span `rep₄ ⊕ rep₄`.** -/
theorem rowCode_moves_eq : rowCode movesGen = rowCode rep4Pair := by
  rw [rep4Pair_eq]
  have h1 : ∀ a : Fin 2 → ZMod 2, a ᵥ* movesGen =
      ![a 1, a 0] ᵥ* (!![1, 1, 1, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 1, 1] : Matrix (Fin 2) (Fin 8) (ZMod 2)) := by
    decide +kernel
  have h2 : ∀ a : Fin 2 → ZMod 2,
      a ᵥ* (!![1, 1, 1, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 1, 1] : Matrix (Fin 2) (Fin 8) (ZMod 2)) =
        ![a 1, a 0] ᵥ* movesGen := by
    decide +kernel
  apply le_antisymm
  · rintro w ⟨a, rfl⟩
    exact ⟨_, (h1 a).symm⟩
  · rintro w ⟨a, rfl⟩
    exact ⟨_, (h2 a).symm⟩

/-- **The span of the two moves lies in the `E₈` code.** -/
theorem moves_le_e8 : rowCode movesGen ≤ rowCode hamGen := by
  rw [rowCode_moves_eq_span, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact e8Moves_mem j

/-- The glue class of a word: `(w₀ + w₁, w₀ + w₂)`. On the `E₈` code `a ᵥ* hamGen` it reads the coefficients of the
rows `01010101` and `00110011` (`codeClass_ham`). -/
def codeClass : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 × ZMod 2 where
  toFun w := (w 0 + w 1, w 0 + w 2)
  map_add' a b := by
    simp only [Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq]
    constructor <;> ring

theorem codeClass_apply (w : Fin 8 → ZMod 2) : codeClass w = (w 0 + w 1, w 0 + w 2) := rfl

theorem codeClass_ham (a : Fin 4 → ZMod 2) : codeClass (a ᵥ* hamGen) = (a 1, a 2) := by
  revert a
  decide +kernel

/-- **The kernel of the class map on the `E₈` code is the span of the two moves.** -/
theorem codeClass_eq_zero_iff {w : Fin 8 → ZMod 2} (hw : w ∈ rowCode hamGen) :
    codeClass w = 0 ↔ w ∈ rowCode movesGen := by
  obtain ⟨a, rfl⟩ := hw
  rw [Matrix.vecMulLinear_apply, mem_rowCode_iff, codeClass_apply]
  revert a
  decide +kernel

/-- **Every class is reached** by a word of the `E₈` code. -/
theorem codeClass_surj (c : ZMod 2 × ZMod 2) : ∃ w ∈ rowCode hamGen, codeClass w = c := by
  refine ⟨![0, c.1, c.2, 0] ᵥ* hamGen, ⟨_, rfl⟩, ?_⟩
  rw [codeClass_ham]
  rfl

/-- The class map on the `E₈` code. -/
def codeClassE8 : rowCode hamGen →ₗ[ZMod 2] ZMod 2 × ZMod 2 := codeClass ∘ₗ (rowCode hamGen).subtype

theorem ker_codeClassE8 : LinearMap.ker codeClassE8 = (rowCode movesGen).comap (rowCode hamGen).subtype := by
  ext w
  simp only [LinearMap.mem_ker, codeClassE8, LinearMap.comp_apply, Submodule.mem_comap, Submodule.coe_subtype]
  exact codeClass_eq_zero_iff w.2

theorem codeClassE8_surjective : Function.Surjective codeClassE8 := by
  intro c
  obtain ⟨w, hw, hc⟩ := codeClass_surj c
  exact ⟨⟨w, hw⟩, hc⟩

/-- **The glue of the code**: the `E₈` code modulo the span of the two moves is `(ℤ/2)²`. -/
noncomputable def glueQuot :
    (rowCode hamGen ⧸ (rowCode movesGen).comap (rowCode hamGen).subtype) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (Submodule.quotEquivOfEq _ _ ker_codeClassE8.symm).trans
    (LinearMap.quotKerEquivOfSurjective codeClassE8 codeClassE8_surjective)

/-- **Four classes.** -/
theorem card_glueQuot :
    Nat.card (rowCode hamGen ⧸ (rowCode movesGen).comap (rowCode hamGen).subtype) = 4 := by
  rw [Nat.card_congr glueQuot.toEquiv, Nat.card_prod, Nat.card_zmod]

/-! ## 2. Construction A with a basis, when the form is not unimodular -/

/-- **Construction A with a certified basis, non-unimodular form.** If the rows of `B` reduce to words, `B Bᵀ = 2G`,
and `K` is twice the inverse of `B` (`B K = K B = 2`) with `gen K ≡ 0 (mod 2)`, then `c ↦ c ᵥ* B` is an isomorphism
`ℤⁿ ≃ constrA gen` carrying `c ⬝ G c'` to half the dot product. -/
theorem constrA_iso_half {n k : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (B G K : Matrix (Fin n) (Fin n) ℤ)
    (W : Matrix (Fin n) (Fin k) (ZMod 2)) (hW : B.map (Int.cast : ℤ → ZMod 2) = W * gen)
    (hgram : B * Bᵀ = (2 : ℤ) • G) (hBK : B * K = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hKB : K * B = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) (hK : gen * K.map (Int.cast : ℤ → ZMod 2) = 0) :
    ∃ e : (Fin n → ℤ) ≃+ constrA gen, (∀ c, (e c : Fin n → ℤ) = c ᵥ* B) ∧
      ∀ c c', (e c : Fin n → ℤ) ⬝ᵥ (e c' : Fin n → ℤ) = 2 * (c ⬝ᵥ (G *ᵥ c')) := by
  have hrow : ∀ i, B i ∈ constrA gen := by
    intro i
    show redN n (B i) ∈ rowCode gen
    refine LinearMap.mem_range.2 ⟨W i, ?_⟩
    funext x
    have h := congrFun (congrFun hW i) x
    rw [Matrix.vecMulLinear_apply]
    show (W * gen) i x = redN n (B i) x
    rw [← h]
    simp [redN]
  have hmem : ∀ c : Fin n → ℤ, c ᵥ* B ∈ constrA gen := by
    intro c
    have h : c ᵥ* B = ∑ i, c i • B i := by
      funext x
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h]
    exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hrow i) _
  have hgr : ∀ c c' : Fin n → ℤ, (c ᵥ* B) ⬝ᵥ (c' ᵥ* B) = 2 * (c ⬝ᵥ (G *ᵥ c')) := by
    intro c c'
    rw [← Matrix.mulVec_transpose B c', ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hgram,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hinj : ∀ c c' : Fin n → ℤ, c ᵥ* B = c' ᵥ* B → c = c' := by
    intro c c' h
    have h2 := congrArg (· ᵥ* K) h
    simp only [Matrix.vecMul_vecMul, hBK, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
    exact smul_right_injective (Fin n → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) h2
  have hsurj : ∀ y ∈ constrA gen, ∃ c : Fin n → ℤ, c ᵥ* B = y := by
    intro y hy
    obtain ⟨v, hv⟩ := LinearMap.mem_range.1 (show redN n y ∈ rowCode gen from hy)
    have hev : ∀ j, (2 : ℤ) ∣ (y ᵥ* K) j := by
      intro j
      have h1 : (((y ᵥ* K) j : ℤ) : ZMod 2) = (redN n y ᵥ* K.map (Int.cast : ℤ → ZMod 2)) j := by
        simp [Matrix.vecMul, dotProduct, redN]
      rw [← hv, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hK, Matrix.vecMul_zero] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1
    choose d hd using hev
    refine ⟨d, ?_⟩
    have h2d : (2 : ℤ) • d = y ᵥ* K := by
      funext j
      simp [hd j]
    have key : (2 : ℤ) • (d ᵥ* B) = (2 : ℤ) • y := by
      rw [← Matrix.smul_vecMul, h2d, Matrix.vecMul_vecMul, hKB, Matrix.vecMul_smul, Matrix.vecMul_one]
    exact smul_right_injective (Fin n → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) key
  let f : (Fin n → ℤ) →+ constrA gen :=
    { toFun := fun c => ⟨c ᵥ* B, hmem c⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp [Matrix.add_vecMul] }
  have hbij : Function.Bijective f :=
    ⟨fun a b h => hinj a b (congrArg Subtype.val h), fun y => by
      obtain ⟨c, hc⟩ := hsurj y.1 y.2
      exact ⟨c, Subtype.ext hc⟩⟩
  exact ⟨AddEquiv.ofBijective f hbij, fun c => rfl, fun c c' => hgr c c'⟩

/-! ## 3. Construction A of `rep₄` is `D₄` -/

/-- The basis of Construction A of `rep₄`: `2e₁`, `−(1, 1, 1, 1)`, `2e₂`, `2e₃`, with half dot products `D₄`. -/
def d4B : Matrix (Fin 4) (Fin 4) ℤ := !![0, 2, 0, 0; -1, -1, -1, -1; 0, 0, 2, 0; 0, 0, 0, 2]

/-- Twice the inverse of `d4B`. -/
def d4K : Matrix (Fin 4) (Fin 4) ℤ := !![-1, -2, -1, -1; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The reductions of the rows of `d4B` as multiples of `1111`. -/
def d4W : Matrix (Fin 4) (Fin 1) (ZMod 2) := !![0; 1; 0; 0]

theorem d4_W : d4B.map (Int.cast : ℤ → ZMod 2) = d4W * rep4 := by decide +kernel
theorem d4_gram : d4B * d4Bᵀ = (2 : ℤ) • CartanMatrix.D 4 := by decide +kernel
theorem d4_BK : d4B * d4K = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide +kernel
theorem d4_KB : d4K * d4B = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide +kernel
theorem d4_K : rep4 * d4K.map (Int.cast : ℤ → ZMod 2) = 0 := by decide +kernel

/-- The form `D₄` has determinant 4: the index of `D₄ ⊕ D₄` in a unimodular lattice is `√(4 · 4) = 4`. -/
theorem d4_det : (CartanMatrix.D 4).det = 4 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, CartanMatrix.D, Fin.succAbove]

/-- **Construction A of `rep₄` is `D₄`**: `c ↦ c ᵥ* d4B` is an isomorphism `ℤ⁴ ≃ constrA rep4` carrying the form
`CartanMatrix.D 4` to half the dot product. -/
theorem rep4_lattice : ∃ e : (Fin 4 → ℤ) ≃+ constrA rep4, (∀ c, (e c : Fin 4 → ℤ) = c ᵥ* d4B) ∧
    ∀ c c', (e c : Fin 4 → ℤ) ⬝ᵥ (e c' : Fin 4 → ℤ) = 2 * (c ⬝ᵥ (CartanMatrix.D 4 *ᵥ c')) :=
  constrA_iso_half rep4 d4B _ d4K d4W d4_W d4_gram d4_BK d4_KB d4_K

/-- A vector lies in Construction A of `rep₄` exactly when its four coordinates have one parity. -/
theorem mem_rep4_iff (y : Fin 4 → ℤ) :
    y ∈ constrA rep4 ↔ y 1 % 2 = y 0 % 2 ∧ y 2 % 2 = y 0 % 2 ∧ y 3 % 2 = y 0 % 2 := by
  show redN 4 y ∈ rowCode rep4 ↔ _
  rw [mem_rowCode_iff]
  constructor
  · rintro ⟨b, hb⟩
    have h : ∀ i, (y i : ZMod 2) = b 0 := by
      intro i
      have := congrFun hb i
      rw [redN_apply] at this
      rw [← this]
      fin_cases i <;> simp [rep4, Matrix.vecMul, dotProduct]
    have e : ∀ i, y i % 2 = y 0 % 2 := fun i => by
      have := (ZMod.intCast_eq_intCast_iff' (y i) (y 0) 2).1 ((h i).trans (h 0).symm)
      exact_mod_cast this
    exact ⟨e 1, e 2, e 3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨![(y 0 : ZMod 2)], ?_⟩
    funext i
    rw [redN_apply]
    have e : ∀ j : Fin 4, (y j : ZMod 2) = (y 0 : ZMod 2) := by
      intro j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first | rfl | exact (ZMod.intCast_eq_intCast_iff' _ _ 2).2 (by push_cast; omega)
    rw [e i]
    fin_cases i <;> simp [rep4, Matrix.vecMul, dotProduct]

/-- The integers from `−2` to `2`. -/
def box : Finset ℤ := {-2, -1, 0, 1, 2}

/-- A vector of dot square 4 has every coordinate in `[−2, 2]`. -/
theorem coord_mem_box {n : ℕ} {y : Fin n → ℤ} (h : y ⬝ᵥ y = 4) (i : Fin n) : y i ∈ box := by
  have hle : y i * y i ≤ y ⬝ᵥ y :=
    Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  rw [h] at hle
  have h1 : -2 ≤ y i := by nlinarith
  have h2 : y i ≤ 2 := by nlinarith
  simp only [box, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The norm-2 vectors of Construction A of `rep₄`, as a finite set: the box `[−2, 2]⁴` filtered. -/
def rootsRep4 : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => box).filter fun y =>
    (y 1 % 2 = y 0 % 2 ∧ y 2 % 2 = y 0 % 2 ∧ y 3 % 2 = y 0 % 2) ∧ y ⬝ᵥ y = 4

theorem rootsRep4_card : rootsRep4.card = 24 := by decide +kernel

/-- **`D₄` has 24 roots**: Construction A of `rep₄` has exactly 24 vectors of dot square 4 (norm 2 in `½ x · y`). -/
theorem rep4_roots : {y : Fin 4 → ℤ | y ∈ constrA rep4 ∧ y ⬝ᵥ y = 4}.ncard = 24 := by
  have h : {y : Fin 4 → ℤ | y ∈ constrA rep4 ∧ y ⬝ᵥ y = 4} = ↑rootsRep4 := by
    ext y
    simp only [Set.mem_ofPred_eq, rootsRep4, Finset.coe_filter, Fintype.mem_piFinset, mem_rep4_iff]
    exact ⟨fun h => ⟨fun i => coord_mem_box h.2 i, h⟩, fun h => h.2⟩
  rw [h, Set.ncard_coe_finset, rootsRep4_card]

/-! ## 4. Construction A of the two moves is `D₄ ⊕ D₄` -/

theorem constrA_moves_eq : constrA movesGen = constrA rep4Pair := by
  unfold constrA
  rw [rowCode_moves_eq]

/-- **Construction A of the two moves is the orthogonal sum of two Construction A's of `rep₄`**, one per block of four
(the tree's `constrA_blockGen_iff`). -/
theorem mem_moves_iff_blk (y : Fin (2 * 4) → ℤ) : y ∈ constrA movesGen ↔ ∀ j : Fin 2, blk j y ∈ constrA rep4 := by
  rw [constrA_moves_eq, rep4Pair, constrA_blockGen_iff]

/-- The form `D₄ ⊕ D₄`. -/
def d4Pair : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ := blockGen fun _ : Fin 2 => CartanMatrix.D 4

/-- **Construction A of the two moves is `D₄ ⊕ D₄`**: with half the dot product it is `ℤ⁸` with the form `d4Pair`. -/
theorem moves_lattice : ∃ e : (Fin (2 * 4) → ℤ) ≃+ constrA rep4Pair,
    ∀ c c', (e c : Fin (2 * 4) → ℤ) ⬝ᵥ (e c' : Fin (2 * 4) → ℤ) = 2 * (c ⬝ᵥ (d4Pair *ᵥ c')) := by
  have hW : (blockGen fun _ : Fin 2 => d4B).map (Int.cast : ℤ → ZMod 2) =
      blockGen (fun _ : Fin 2 => d4W) * rep4Pair := by
    rw [blockGen_map _ _ (Int.cast_zero), rep4Pair, blockGen_mul]
    simp only [d4_W]
  have hgram : (blockGen fun _ : Fin 2 => d4B) * (blockGen fun _ : Fin 2 => d4B)ᵀ = (2 : ℤ) • d4Pair := by
    rw [blockGen_transpose, blockGen_mul, d4Pair, ← blockGen_smul]
    simp only [d4_gram]
  have hBK : (blockGen fun _ : Fin 2 => d4B) * (blockGen fun _ : Fin 2 => d4K) =
      (2 : ℤ) • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ) := by
    rw [blockGen_mul]
    simp only [d4_BK]
    rw [blockGen_smul, blockGen_one]
  have hKB : (blockGen fun _ : Fin 2 => d4K) * (blockGen fun _ : Fin 2 => d4B) =
      (2 : ℤ) • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℤ) := by
    rw [blockGen_mul]
    simp only [d4_KB]
    rw [blockGen_smul, blockGen_one]
  have hK : rep4Pair * (blockGen fun _ : Fin 2 => d4K).map (Int.cast : ℤ → ZMod 2) = 0 := by
    rw [blockGen_map _ _ (Int.cast_zero), rep4Pair, blockGen_mul]
    simp only [d4_K]
    exact blockGen_zero
  obtain ⟨e, -, he⟩ := constrA_iso_half rep4Pair _ d4Pair _ _ hW hgram hBK hKB hK
  exact ⟨e, he⟩

end RH.CodeSeam
