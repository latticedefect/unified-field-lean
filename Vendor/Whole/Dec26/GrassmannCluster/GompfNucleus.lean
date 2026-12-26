import Vendor.Whole.Dec26.GrassmannCluster.Milnor

/-!
# Gompf's nucleus decomposition, on second homology: `E(n) = N(n) ∪ M(2, 3, 6n − 1)`

Tom 2026-12-26: "prove Gompf's nucleus decomposition too and then show it to me".

Gompf (1991): the elliptic surface `E(n)` (Euler characteristic `12n`, `E(1) = Bl₉ ℙ²`, `E(2) = K3`) is the union of the nucleus
`N(n)`, a neighbourhood of a cusp fibre `F` and a section `S` (`F² = 0`, `F · S = 1`, `S² = −n`), and the Milnor fibre of the
Brieskorn sphere `Σ(2, 3, 6n − 1)`, glued along that sphere. The theorem is about smooth 4-manifolds, which Mathlib does not have, so
the diffeomorphism cannot be stated here. What is proved is what it says on `H₂`, for every `n`: since `Σ(2, 3, 6n − 1)` is a homology
sphere, `H₂(E(n)) = H₂(N(n)) ⊕ H₂(M)` orthogonally, and here both pieces are built from their own definitions, the nucleus from `F`
and `S`, the Milnor fibre from Sebastiani and Thom's formula (`milnorBP`, `Milnor.lean`).

* `nucleus n = [[0, 1], [1, −n]]`, unimodular (**`nucleus_det`**): `∂N(n)` is a homology sphere. It is `U` for `n` even and
  `⟨1⟩ ⊕ ⟨−1⟩` for `n` odd (**`nucleus_even`**, **`nucleus_odd`**): `E(n)` is spin exactly when `n` is even.
* **`milnor_rung_det`**: the Milnor lattice of `Σ(2, 3, 6n − 1)` (`b = 6n − 2`) is unimodular, `det = 1`, for every `n`.
* **`milnor_frame_all`**: for every `n` that Milnor lattice is `E₈ ⊕ (E₈ ⊕ U ⊕ U)^(n−1)` (`frameLat`), by induction on `milnor_frame`.
* **`gompfForm`**, **`gompf_split`**, **`gompf_det`**, **`gompf_rank`**: nucleus ⊕ (Milnor fibre, vanishing cycles of square −2)
  has rank `12n − 2 = b₂(E(n))`, determinant `−1`, and is `[[0, 1], [1, −n]] ⊕ −E₈ ⊕ (−E₈ ⊕ −U ⊕ −U)^(n−1)`: signature `(2n − 1, 10n − 1)`,
  that of `E(n)`. **`gompf_two`**: for `n = 2` it is `U ⊕ −(E₈ ⊕ E₈ ⊕ U ⊕ U)`, the K3 lattice `3U ⊕ 2(−E₈)` up to the order of blocks and `−U ≅ U`.
* **`gompf_one`**, the check against an independent model: for `n = 1` the lattice of `Bl₉ ℙ²`, `I_{1,9}` (`SurfaceMap.I19`, the line and
  nine exceptional curves), is congruent over ℤ to the nucleus of `F = 3H − ΣEᵢ`, `S = E₉` plus the Milnor lattice of `x² + y³ + z⁵`.
* The monodromy (**`cusp_monodromy`**, **`chain_relation`**, **`nucleus_milnor_monodromy`**): on `H₁` of the fibre torus the Dehn twists
  `T_a, T_b` give `(T_a T_b)³ = −1`, `(T_a T_b)⁶ = 1`; a cusp fibre (Kodaira II, the ladder's first rung `x² + y³`) has monodromy `T_a T_b`, a sixth of a
  turn; the `12n` nodal fibres of `E(n)` are `6n` such pairs, `(T_a T_b)^(6n) = 1`; the nucleus holds one, the Milnor fibre the other `6n − 1`,
  and their monodromies are inverse.

Not here: the 4-manifolds, the gluing and the diffeomorphism; the relation `(t_a t_b)⁶ = t_∂` in the mapping class group of the torus
with a boundary circle (which makes `S² = −n`); the theorem that `H₂(E(n))` is the lattice of signature `(2n − 1, 10n − 1)` and `gompf_one`'s
model for `n ≥ 2`. Standard axioms.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

theorem IsoZ.neg {ι κ : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (h : IsoZ A B) :
    IsoZ (-A) (-B) := by
  obtain ⟨e, P, Q, hPQ, hB⟩ := h
  exact ⟨e, P, Q, hPQ, by rw [Matrix.mul_neg, Matrix.neg_mul, ← hB]; ext i j; simp⟩

theorem milnor_cast {m n : ℕ} (h : m = n) : IsoZ (milnorBP 2 m) (milnorBP 2 n) := by
  subst h
  exact IsoZ.refl _

/-! ## The Milnor lattice of `Σ(2, 3, 6n − 1)` is `E₈ ⊕ (E₈ ⊕ U ⊕ U)^(n−1)`, for every `n` -/

/-- Indices of `E₈ ⊕ (E₈ ⊕ U ⊕ U)^k`. -/
def FrameIdx : ℕ → Type
  | 0 => Fin 8
  | k + 1 => FrameIdx k ⊕ Fin 12

instance FrameIdx.instFintype : (k : ℕ) → Fintype (FrameIdx k)
  | 0 => inferInstanceAs (Fintype (Fin 8))
  | k + 1 => by
    have := FrameIdx.instFintype k
    exact inferInstanceAs (Fintype (FrameIdx k ⊕ Fin 12))

instance FrameIdx.instDecEq : (k : ℕ) → DecidableEq (FrameIdx k)
  | 0 => inferInstanceAs (DecidableEq (Fin 8))
  | k + 1 => by
    have := FrameIdx.instDecEq k
    exact inferInstanceAs (DecidableEq (FrameIdx k ⊕ Fin 12))

/-- `E₈ ⊕ (E₈ ⊕ U ⊕ U)^k`: the frame lattice of `E(k + 1)` (up to sign). -/
def frameLat : (k : ℕ) → Matrix (FrameIdx k) (FrameIdx k) ℤ
  | 0 => CartanMatrix.E₈
  | k + 1 => fromBlocks (frameLat k) 0 0 W12

/-- **For every `n = k + 1`, the Milnor lattice of `x² + y³ + z^(6n−1)` is `E₈ ⊕ (E₈ ⊕ U ⊕ U)^(n−1)`.** -/
theorem milnor_frame_all : ∀ k : ℕ, IsoZ (milnorBP 2 (4 + 6 * k)) (frameLat k)
  | 0 => milnor_E8
  | k + 1 => (milnor_cast (by ring)).trans ((milnor_frame k).trans (IsoZ.blocks (milnor_frame_all k) (IsoZ.refl W12)))

/-- **The Milnor lattice of `Σ(2, 3, 6n − 1)` is unimodular**, for every `n`: the link is a homology sphere. -/
theorem milnor_rung_det (k : ℕ) : (milnorBP 2 (4 + 6 * k)).det = 1 := by
  rw [milnor_det _ (by omega), show (4 + 6 * k) % 6 = 4 by omega]
  rfl

/-! ## The nucleus -/

/-- The intersection form of the nucleus `N(n)` on the cusp fibre `F` and the section `S`: `F² = 0`, `F · S = 1`, `S² = −n`. -/
def nucleus (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -(n : ℤ)]

/-- **The nucleus is unimodular**: its boundary `Σ(2, 3, 6n − 1)` is a homology sphere. -/
theorem nucleus_det (n : ℕ) : (nucleus n).det = -1 := by
  simp [nucleus, Matrix.det_fin_two]

/-- For `n = 2m` the nucleus is `U` (the basis `F, S + mF`). -/
theorem nucleus_even (m : ℕ) : IsoZ (nucleus (2 * m)) Uh := by
  refine ⟨Equiv.refl _, !![1, (m : ℤ); 0, 1], !![1, -(m : ℤ); 0, 1], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nucleus, Uh, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- For `n = 2m + 1` the nucleus is `⟨1⟩ ⊕ ⟨−1⟩` (the basis `F + S′, S′`, `S′ = S + mF`): an odd form. -/
theorem nucleus_odd (m : ℕ) : IsoZ (nucleus (2 * m + 1)) !![1, 0; 0, -1] := by
  refine ⟨Equiv.refl _, !![(m : ℤ) + 1, m; 1, 1], !![1, -(m : ℤ); -1, (m : ℤ) + 1], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nucleus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ## Gompf's decomposition on `H₂` -/

/-- **`H₂(N(n)) ⊕ H₂(M(2, 3, 6n − 1))`, `n = k + 1`**: the nucleus and the Milnor fibre (vanishing cycles of square `−2`), orthogonal. -/
def gompfForm (k : ℕ) : Matrix (Fin 2 ⊕ (Fin 2 × Fin (4 + 6 * k))) (Fin 2 ⊕ (Fin 2 × Fin (4 + 6 * k))) ℤ :=
  fromBlocks (nucleus (k + 1)) 0 0 (-milnorBP 2 (4 + 6 * k))

/-- **The decomposition, for every `n`**: `[[0, 1], [1, −n]] ⊕ −E₈ ⊕ (−E₈ ⊕ −U ⊕ −U)^(n−1)`. -/
theorem gompf_split (k : ℕ) : IsoZ (gompfForm k) (fromBlocks (nucleus (k + 1)) 0 0 (-frameLat k)) :=
  IsoZ.blocks (IsoZ.refl _) (milnor_frame_all k).neg

/-- Rank `12n − 2 = b₂(E(n))`. -/
theorem gompf_rank (k : ℕ) : Fintype.card (Fin 2 ⊕ (Fin 2 × Fin (4 + 6 * k))) = 12 * (k + 1) - 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- **Unimodular, `det = −1`**, for every `n`: a closed 4-manifold's form glued from two pieces along a homology sphere. -/
theorem gompf_det (k : ℕ) : (gompfForm k).det = -1 := by
  rw [gompfForm, Matrix.det_fromBlocks_zero₂₁, nucleus_det, Matrix.det_neg, milnor_rung_det]
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
  rw [pow_mul, neg_one_sq, one_pow, mul_one]

/-- **`n = 2`, the K3 surface**: `U ⊕ −(E₈ ⊕ E₈ ⊕ U ⊕ U)`, the K3 lattice `3U ⊕ 2(−E₈)` up to the order of the blocks and `−U ≅ U`. -/
theorem gompf_two : IsoZ (gompfForm 1) (fromBlocks Uh 0 0 (-(fromBlocks CartanMatrix.E₈ 0 0 W12))) :=
  (gompf_split 1).trans (IsoZ.blocks (nucleus_even 1) (IsoZ.refl _))

/-! ## `n = 1` against an independent model: `Bl₉ ℙ²` -/

/-- The basis `F, S = E₉`, then the frame `frameB (σE i)` of `SurfaceMap`, as columns in the coordinates `H, E₁, …, E₉`. -/
def Pg1 : Matrix (Fin 10) (Fin 10) ℤ := !![3, 0, 0, 1, 0, 0, 0, 0, 0, 0; -1, 0, 1, -1, 0, 0, 0, 0, 0, 0; -1, 0, -1, -1, 1, 0, 0, 0, 0, 0; -1, 0, 0, -1, -1, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, -1, 1, 0, 0, 0; -1, 0, 0, 0, 0, 0, -1, 1, 0, 0; -1, 0, 0, 0, 0, 0, 0, -1, 1, 0; -1, 0, 0, 0, 0, 0, 0, 0, -1, 1; -1, 0, 0, 0, 0, 0, 0, 0, 0, -1; -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Its inverse. -/
def Qg1 : Matrix (Fin 10) (Fin 10) ℤ := !![3, 1, 1, 1, 1, 1, 1, 1, 1, 0; 3, 1, 1, 1, 1, 1, 1, 1, 1, 1; -5, -1, -2, -2, -2, -2, -2, -2, -2, 0; -8, -3, -3, -3, -3, -3, -3, -3, -3, 0; -10, -3, -3, -4, -4, -4, -4, -4, -4, 0; -15, -5, -5, -5, -6, -6, -6, -6, -6, 0; -12, -4, -4, -4, -4, -5, -5, -5, -5, 0; -9, -3, -3, -3, -3, -3, -4, -4, -4, 0; -6, -2, -2, -2, -2, -2, -2, -3, -3, 0; -3, -1, -1, -1, -1, -1, -1, -1, -2, 0]

theorem Pg1_mul_Qg1 : Pg1 * Qg1 = 1 := by decide

theorem Pg1_gram : (Pg1ᵀ * I19 * Pg1).submatrix finSumFinEquiv finSumFinEquiv =
    fromBlocks (nucleus 1) 0 0 (-CartanMatrix.E₈) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide

/-- **Gompf's decomposition for `E(1) = Bl₉ ℙ²`, checked on an independent model**: `I_{1,9}`, the lattice of the line and the nine
exceptional curves, is the nucleus of `F = 3H − ΣEᵢ` and `S = E₉` plus the Milnor lattice of `x² + y³ + z⁵`, by an integral congruence. -/
theorem gompf_one : IsoZ I19 (gompfForm 0) :=
  (show IsoZ I19 (fromBlocks (nucleus 1) 0 0 (-CartanMatrix.E₈)) from ⟨finSumFinEquiv, Pg1, Qg1, Pg1_mul_Qg1, Pg1_gram⟩).trans
    (IsoZ.blocks (IsoZ.refl _) milnor_E8.symm.neg)

/-! ## The monodromy: six cusp pairs make a full turn -/

/-- The Dehn twist along `a`, on `H₁` of the fibre torus. -/
def Ta : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- The Dehn twist along `b`. -/
def Tb : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]

/-- **A cusp fibre turns `H₁` by a sixth**: `(T_a T_b)³ = −1`, `(T_a T_b)⁶ = 1`. -/
theorem cusp_monodromy : (Ta * Tb) ^ 3 = -1 ∧ (Ta * Tb) ^ 6 = 1 := by decide

/-- **The chain relation on `H₁`**: the `6n` cusp pairs of `E(n)` give `(T_a T_b)^(6n) = 1`. -/
theorem chain_relation (n : ℕ) : (Ta * Tb) ^ (6 * n) = 1 := by
  rw [pow_mul, cusp_monodromy.2, one_pow]

/-- **The nucleus and the Milnor fibre have inverse monodromies**: one cusp pair, `T_a T_b`, against the other `6n − 1`. -/
theorem nucleus_milnor_monodromy (k : ℕ) : (Ta * Tb) * (Ta * Tb) ^ (6 * (k + 1) - 1) = 1 := by
  rw [← pow_succ', show 6 * (k + 1) - 1 + 1 = 6 * (k + 1) by omega, chain_relation]

end RH.GrassmannCluster
