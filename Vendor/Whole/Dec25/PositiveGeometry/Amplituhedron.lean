import Vendor.Whole.Dec25.AmplituhedronABL.GrassmannJoin
import Mathlib

/-!
# The tree amplituhedron: a definition, its rank, and locality from positivity

Tom, 2026-12-25: "can we pull nima's work the amplituedron and cosmohedron and look at the math and see how it goes on lean",
"so prove it".

Arkani-Hamed and Trnka, "The Amplituhedron", arXiv:1312.2007. External data `Z`: `n` vectors in dimension `k + m` whose ordered maximal
minors are positive (`PosData`). The tree amplituhedron is the set of the `k`-planes `Y = C · Z`, `C` a `k × n` matrix of rank `k` whose ordered
maximal minors are nonnegative (`TNN`, `FullRank`: a point of the totally nonnegative Grassmannian). `m = 4` is the physical case.

**What the tree had**, used here by name: the minors `RH.GrassmannJoin.minor`, Cauchy–Binet in increasing order `cauchyBinet_ord`, `ordSub`.
`GrassmannJoin` proves that `C · Z` has rank `k` when every `k × k` minor of `Z` is positive, and says that under the amplituhedron's own
hypothesis, only the maximal minors of `Z` positive, it says nothing. That case is proved here.

* `amplituhedron k m Z`: the definition, a set of subspaces of `ℝ^{k+m}`. `amplituhedron_nonempty`, `posData_moment`: not vacuous; points on the
  moment curve are positive data.
* **`finrank_of_mem`**: every `Y` in it has dimension exactly `k`, so it is a subset of the Grassmannian `Gr(k, k + m)`, for every `k`, `m`,
  `n ≥ k + m`. The paper shows this for even `m` and positive `C`, from its boundaries.
* **`bracket_four_nonneg`**, `bracket_four_pos`: the paper's §4 at `m = 4`. `⟨Y Z_i Z_{i+1} Z_j Z_{j+1}⟩ ≥ 0` on the amplituhedron, and
  positive when the minors of `C` are, `i, i+1, j, j+1` distinct and `n ≥ k + 4`. `bracket_four_cyclic_nonneg`: the same with the pair `(n, 1)`
  and the sign `(−1)^k`. `bracket_two_nonneg`, `bracket_two_cyclic_nonneg`: `m = 2`. These brackets are the poles of the planar amplitude:
  locality from positivity.
* **`Tri.form_eq`**: the canonical form of a polygon, `k = 1`, `m = 2`: the sum over the triangles of a triangulation of
  `⟨abc⟩² / (⟨Yab⟩⟨Ybc⟩⟨Yca⟩)` is the same for every triangulation, at every `Y` off the diagonals: the poles on the diagonals cancel.
  `form_flip` is the four-term identity behind it.

**How the rank goes** (`exists_row`). Take the last column `j` that some basis of `C` avoids. Every later column is in every basis. So the unit row
at `j`, with one sign, extends `C` to a totally nonnegative matrix of rank `k + 1`: each new minor is an old one times a sign that is the
same for all. After `m` steps `C` is the top of a totally nonnegative `(k + m) × n` matrix `D` of full rank, and `det (D Z)` is a sum of
nonnegative terms, one positive. No sign variation is used.

**Not here.** The canonical form for `k ≥ 2` or `m = 4`, triangulations by cells, the loop amplituhedron, and that these forms are the amplitudes
of `N = 4` Yang–Mills.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PositiveGeometry

open Matrix RH.GrassmannJoin
open Set (powersetCard)

variable {k n : ℕ}

/-! ## 1. Definitions -/

/-- Totally nonnegative: every maximal minor with increasing columns is nonnegative. -/
def TNN (C : Matrix (Fin k) (Fin n) ℝ) : Prop := ∀ g : Fin k → Fin n, StrictMono g → 0 ≤ minor C g

/-- Some maximal minor with increasing columns is positive. For a totally nonnegative matrix: rank `k` (`linearIndependent_iff`). -/
def FullRank (C : Matrix (Fin k) (Fin n) ℝ) : Prop := ∃ g : Fin k → Fin n, StrictMono g ∧ 0 < minor C g

/-- Positive external data: the ordered maximal minors of the `n` vectors `Z a` are positive. -/
def PosData {d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∀ g : Fin d → Fin n, StrictMono g → 0 < (Z.submatrix g id).det

/-- **The tree amplituhedron** `A_{n,k,m}(Z)`: the `k`-planes `C · Z` in `ℝ^{k+m}`, `C` in the totally nonnegative Grassmannian. -/
def amplituhedron (k m : ℕ) (Z : Matrix (Fin n) (Fin (k + m)) ℝ) : Set (Submodule ℝ (Fin (k + m) → ℝ)) :=
  {Y | ∃ C : Matrix (Fin k) (Fin n) ℝ, TNN C ∧ FullRank C ∧ Y = Submodule.span ℝ (Set.range fun i => (C * Z) i)}

/-! ## 2. One more row -/

/-- A matrix with one more row at the bottom. -/
def addRow {q : Type*} (C : Matrix (Fin k) q ℝ) (e : q → ℝ) : Matrix (Fin (k + 1)) q ℝ :=
  Matrix.of (Fin.snoc (α := fun _ => q → ℝ) C e)

@[simp] theorem addRow_castSucc {q : Type*} (C : Matrix (Fin k) q ℝ) (e : q → ℝ) (i : Fin k) (a : q) :
    addRow C e i.castSucc a = C i a :=
  congrFun (Fin.snoc_castSucc (α := fun _ => q → ℝ) e C i) a

@[simp] theorem addRow_last {q : Type*} (C : Matrix (Fin k) q ℝ) (e : q → ℝ) (a : q) :
    addRow C e (Fin.last k) a = e a :=
  congrFun (Fin.snoc_last (α := fun _ => q → ℝ) e C) a

theorem addRow_mul {q : Type*} (C : Matrix (Fin k) (Fin n) ℝ) (e : Fin n → ℝ) (Z : Matrix (Fin n) q ℝ) :
    addRow C e * Z = addRow (C * Z) (e ᵥ* Z) := by
  ext i a
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Matrix.mul_apply, addRow_last]
    simp [Matrix.vecMul, dotProduct]
  · rw [Matrix.mul_apply, addRow_castSucc, Matrix.mul_apply]
    simp

theorem single_vecMul_row {q : Type*} (i : Fin n) (c : ℝ) (Z : Matrix (Fin n) q ℝ) :
    (Pi.single i c : Fin n → ℝ) ᵥ* Z = c • Z i := by
  ext a
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Laplace expansion along the new row. -/
theorem minor_addRow (C : Matrix (Fin k) (Fin n) ℝ) (e : Fin n → ℝ) (K : Fin (k + 1) → Fin n) :
    minor (addRow C e) K = ∑ p : Fin (k + 1), (-1) ^ (k + (p : ℕ)) * e (K p) * minor C (K ∘ p.succAbove) := by
  unfold minor
  rw [Matrix.det_succ_row _ (Fin.last k)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : ((addRow C e).submatrix id K).submatrix (Fin.last k).succAbove p.succAbove
      = C.submatrix id (K ∘ p.succAbove) := by
    ext i j
    simp [Fin.succAbove_last]
  rw [h]
  simp

/-- The new row a multiple of a unit vector at a column that is there. -/
theorem minor_single_mem (C : Matrix (Fin k) (Fin n) ℝ) (c : ℝ) {K : Fin (k + 1) → Fin n} (hK : StrictMono K)
    {p : Fin (k + 1)} {j : Fin n} (hp : K p = j) :
    minor (addRow C (Pi.single j c)) K = (-1) ^ (k + (p : ℕ)) * c * minor C (K ∘ p.succAbove) := by
  rw [minor_addRow, Finset.sum_eq_single p]
  · rw [hp, Pi.single_eq_same]
  · intro q _ hq
    have : K q ≠ j := fun h => hq (hK.injective (h.trans hp.symm))
    rw [Pi.single_eq_of_ne this]
    ring
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The new row a multiple of a unit vector at a column that is not there. -/
theorem minor_single_notMem (C : Matrix (Fin k) (Fin n) ℝ) (c : ℝ) {K : Fin (k + 1) → Fin n} {j : Fin n}
    (h : ∀ p, K p ≠ j) : minor (addRow C (Pi.single j c)) K = 0 := by
  rw [minor_addRow]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Pi.single_eq_of_ne (h q)]
  ring

/-- Put one more column among increasing ones. -/
theorem exists_insert {g : Fin k → Fin n} (hg : StrictMono g) {j : Fin n} (hj : ∀ i, g i ≠ j) :
    ∃ (K : Fin (k + 1) → Fin n) (p : Fin (k + 1)), StrictMono K ∧ K p = j ∧ K ∘ p.succAbove = g := by
  classical
  have ht : (Finset.univ.image g).card = k := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
  have hj' : j ∉ Finset.univ.image g := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hj
  have hs : (insert j (Finset.univ.image g)).card = k + 1 := by rw [Finset.card_insert_of_notMem hj', ht]
  let K := (insert j (Finset.univ.image g)).orderEmbOfFin hs
  have hr : Set.range K = ↑(insert j (Finset.univ.image g)) := Finset.range_orderEmbOfFin _ hs
  obtain ⟨p, hp⟩ : j ∈ Set.range K := by rw [hr]; exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
  refine ⟨K, p, K.strictMono, hp, ?_⟩
  have h1 : StrictMono (K ∘ p.succAbove) := K.strictMono.comp (Fin.strictMono_succAbove p)
  have h2 : ∀ i, (K ∘ p.succAbove) i ∈ Finset.univ.image g := by
    intro i
    have h3 : K (p.succAbove i) ∈ insert j (Finset.univ.image g) := Finset.orderEmbOfFin_mem _ hs _
    rcases Finset.mem_insert.1 h3 with h4 | h4
    · exact absurd (K.injective (h4.trans hp.symm)) (Fin.succAbove_ne p i)
    · exact h4
  rw [Finset.orderEmbOfFin_unique ht h2 h1, ← Finset.orderEmbOfFin_unique ht
    (fun i => Finset.mem_image_of_mem g (Finset.mem_univ i)) hg]

/-! ## 3. The rank -/

/-- **One more row.** A totally nonnegative matrix of full rank with more columns than rows is the top of a totally nonnegative matrix of
full rank with one more row. -/
theorem exists_row {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) (hr : FullRank C) (hk : k < n) :
    ∃ e : Fin n → ℝ, TNN (addRow C e) ∧ FullRank (addRow C e) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun j => ∃ g : Fin k → Fin n, StrictMono g ∧ 0 < minor C g ∧ ∀ i, g i ≠ j
  have hA : A.Nonempty := by
    obtain ⟨g, hg, hpos⟩ := hr
    have : ¬ Function.Surjective g := fun h => by
      have := Fintype.card_le_of_surjective g h
      simp only [Fintype.card_fin] at this
      omega
    simp only [Function.Surjective, not_forall, not_exists] at this
    obtain ⟨j, hj⟩ := this
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hg, hpos, hj⟩⟩
  obtain ⟨g, hg, hpos, hgj⟩ := (Finset.mem_filter.1 (A.max'_mem hA)).2
  generalize hjdef : A.max' hA = j at hgj
  have hmax : ∀ j', j < j' → ∀ g : Fin k → Fin n, StrictMono g → 0 < minor C g → ∃ i, g i = j' := by
    intro j' hj' g' hg' hpos'
    by_contra hne
    push Not at hne
    have : j' ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, g', hg', hpos', hne⟩
    have := A.le_max' j' this
    rw [hjdef] at this
    exact absurd hj' (not_lt.2 this)
  have hsign : ∀ (K : Fin (k + 1) → Fin n) (p : Fin (k + 1)), StrictMono K → K p = j → 0 < minor C (K ∘ p.succAbove) →
      (-1 : ℝ) ^ (k + (p : ℕ)) * (-1) ^ (n - 1 - (j : ℕ)) = 1 := by
    intro K p hK hp hpos'
    have himg : (Finset.Ioi p).image K = Finset.Ioi j := by
      ext j'
      simp only [Finset.mem_image, Finset.mem_Ioi]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [← hp]
        exact hK hi
      · intro hj'
        obtain ⟨i, hi⟩ := hmax j' hj' _ (hK.comp (Fin.strictMono_succAbove p)) hpos'
        refine ⟨p.succAbove i, ?_, hi⟩
        rw [← hK.lt_iff_lt, hp]
        exact hj'.trans_eq hi.symm
    have hc := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ hK.injective, Fin.card_Ioi, Fin.card_Ioi] at hc
    have hpk := p.2
    rw [← pow_add, show k + (p : ℕ) + (n - 1 - (j : ℕ)) = 2 * k by omega, pow_mul]
    norm_num
  refine ⟨Pi.single j ((-1) ^ (n - 1 - (j : ℕ))), ?_, ?_⟩
  · intro K hK
    by_cases h : ∃ p, K p = j
    · obtain ⟨p, hp⟩ := h
      rw [minor_single_mem C _ hK hp]
      rcases (hC _ (hK.comp (Fin.strictMono_succAbove p))).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
      · rw [hsign K p hK hp h0, one_mul]
        exact h0.le
    · push Not at h
      rw [minor_single_notMem C _ h]
  · obtain ⟨K, p, hK, hp, hKg⟩ := exists_insert hg hgj
    refine ⟨K, hK, ?_⟩
    rw [minor_single_mem C _ hK hp, hsign K p hK hp (by rw [hKg]; exact hpos), one_mul, hKg]
    exact hpos

/-- `m` more rows. -/
theorem exists_extension {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) (hr : FullRank C) :
    ∀ m : ℕ, k + m ≤ n → ∃ D : Matrix (Fin (k + m)) (Fin n) ℝ, TNN D ∧ FullRank D ∧
      ∀ (i : Fin k) (a : Fin n), D (Fin.castAdd m i) a = C i a
  | 0, _ => ⟨C, hC, hr, fun _ _ => rfl⟩
  | m + 1, h => by
    obtain ⟨D, h1, h2, h3⟩ := exists_extension hC hr m (by omega)
    obtain ⟨e, h4, h5⟩ := exists_row h1 h2 (by omega)
    exact ⟨addRow D e, h4, h5, fun i a => (addRow_castSucc D e (Fin.castAdd m i) a).trans (h3 i a)⟩

theorem strictMono_ordSub {d : ℕ} (I : powersetCard (Fin n) d) : StrictMono (ordSub I) :=
  (I.val.orderEmbOfFin (card_val I)).strictMono

/-- A totally nonnegative square product with positive data has nonnegative determinant. -/
theorem det_mul_nonneg {d : ℕ} {D : Matrix (Fin d) (Fin n) ℝ} (hD : TNN D) {Z : Matrix (Fin n) (Fin d) ℝ} (hZ : PosData Z) :
    0 ≤ (D * Z).det := by
  rw [cauchyBinet_ord]
  exact Finset.sum_nonneg fun I _ => mul_nonneg (hD _ (strictMono_ordSub I)) (hZ _ (strictMono_ordSub I)).le

/-- And positive determinant at full rank. -/
theorem det_mul_pos {d : ℕ} {D : Matrix (Fin d) (Fin n) ℝ} (hD : TNN D) (hr : FullRank D) {Z : Matrix (Fin n) (Fin d) ℝ}
    (hZ : PosData Z) : 0 < (D * Z).det := by
  classical
  rw [cauchyBinet_ord]
  obtain ⟨g, hg, hpos⟩ := hr
  have hc : (Finset.univ.image g).card = d := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
  let I : powersetCard (Fin n) d := ⟨Finset.univ.image g, hc⟩
  have hI : (ordSub I : Fin d → Fin n) = g :=
    (Finset.orderEmbOfFin_unique hc (fun i => Finset.mem_image_of_mem g (Finset.mem_univ i)) hg).symm
  refine Finset.sum_pos' (fun J _ => mul_nonneg (hD _ (strictMono_ordSub J)) (hZ _ (strictMono_ordSub J)).le)
    ⟨I, Finset.mem_univ _, ?_⟩
  refine mul_pos ?_ (hZ _ (strictMono_ordSub I))
  have : (D.submatrix id (ordSub I)).det = minor D g := by unfold minor; rw [← hI]
  rw [this]
  exact hpos

/-- **`C · Z` has rank `k`**, for `C` totally nonnegative of rank `k` and `Z` with positive maximal minors only. -/
theorem linearIndependent_mul {m : ℕ} (hn : k + m ≤ n) {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) (hr : FullRank C)
    {Z : Matrix (Fin n) (Fin (k + m)) ℝ} (hZ : PosData Z) : LinearIndependent ℝ fun i => (C * Z) i := by
  obtain ⟨D, h1, h2, h3⟩ := exists_extension hC hr m hn
  have hdet := det_mul_pos h1 h2 hZ
  have hli : LinearIndependent ℝ fun i => (D * Z) i := Matrix.linearIndependent_rows_of_det_ne_zero hdet.ne'
  have h := hli.comp (Fin.castAdd m) (Fin.castAdd_injective k m)
  have he : ((fun i => (D * Z) i) ∘ Fin.castAdd m) = fun i => (C * Z) i := by
    funext i a
    simp only [Function.comp_apply, Matrix.mul_apply, h3]
  rwa [he] at h

/-- **The amplituhedron is a set of `k`-planes**: every `Y` in it has dimension exactly `k`. -/
theorem finrank_of_mem {m : ℕ} (hn : k + m ≤ n) {Z : Matrix (Fin n) (Fin (k + m)) ℝ} (hZ : PosData Z)
    {Y : Submodule ℝ (Fin (k + m) → ℝ)} (hY : Y ∈ amplituhedron k m Z) : Module.finrank ℝ Y = k := by
  obtain ⟨C, hC, hr, rfl⟩ := hY
  rw [finrank_span_eq_card (linearIndependent_mul hn hC hr hZ), Fintype.card_fin]

/-- For a real matrix some increasing maximal minor is nonzero exactly when the rows are independent; so for a totally nonnegative one
`FullRank` is rank `k`. -/
theorem linearIndependent_iff {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) : LinearIndependent ℝ (fun i => C i) ↔ FullRank C := by
  constructor
  · intro h
    by_contra hne
    have hz : ∀ g : Fin k → Fin n, StrictMono g → minor C g = 0 := fun g hg =>
      le_antisymm (not_lt.1 fun hp => hne ⟨g, hg, hp⟩) (hC g hg)
    have hdet : (C * Cᵀ).det = 0 := by
      rw [cauchyBinet_ord]
      refine Finset.sum_eq_zero fun I _ => ?_
      have : (C.submatrix id (ordSub I)).det = 0 := hz _ (strictMono_ordSub I)
      rw [this, zero_mul]
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    have hw : v ᵥ* C = 0 := by
      have h1 : (v ᵥ* C) ⬝ᵥ (v ᵥ* C) = 0 := by
        have h2 : (v ᵥ* (C * Cᵀ)) ⬝ᵥ v = 0 := by rw [hv0, zero_dotProduct]
        rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose] at h2
        exact h2
      exact dotProduct_self_eq_zero.1 h1
    refine hv (funext fun i => ?_)
    refine Fintype.linearIndependent_iff.1 h v ?_ i
    rw [← hw]
    ext a
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  · rintro ⟨g, _, hpos⟩
    have hli : LinearIndependent ℝ fun i => (C.submatrix id g) i := Matrix.linearIndependent_rows_of_det_ne_zero hpos.ne'
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro v hv i
    refine hli v ?_ i
    ext a
    have := congrFun hv (g a)
    simpa [Finset.sum_apply] using this

/-! ## 4. Locality from positivity -/

/-- Two neighbouring unit rows: the positions they take in an increasing set of columns are neighbours. -/
theorem pair_position {K : Fin (k + 2) → Fin n} (hK : StrictMono K) {p : Fin (k + 2)} {q : Fin (k + 1)} {i i' : Fin n}
    (hi : (i' : ℕ) = i + 1) (hp : K p = i') (hq : K (p.succAbove q) = i) : (p : ℕ) = q + 1 := by
  have h1 : p.succAbove q < p := by
    rw [← hK.lt_iff_lt, hp, hq, Fin.lt_def]
    omega
  have h2 : (p.succAbove q : ℕ) = q := by
    rcases lt_or_ge q.castSucc p with h | h
    · rw [Fin.succAbove_of_castSucc_lt p q h, Fin.val_castSucc]
    · rw [Fin.succAbove_of_le_castSucc p q h] at h1
      rw [Fin.lt_def, Fin.val_succ] at h1
      rw [Fin.le_def, Fin.val_castSucc] at h
      omega
  rw [Fin.lt_def, h2] at h1
  by_contra hne
  have h3 : (q : ℕ) + 1 < p := by omega
  have h4 : (q : ℕ) + 1 < k + 2 := by omega
  have h5 := hK (show p.succAbove q < ⟨q + 1, h4⟩ by rw [Fin.lt_def, h2]; exact Nat.lt_succ_self _)
  have h6 := hK (show (⟨q + 1, h4⟩ : Fin (k + 2)) < p by rw [Fin.lt_def]; exact h3)
  rw [hq, Fin.lt_def] at h5
  rw [hp, Fin.lt_def] at h6
  omega

/-- `C` with the unit rows at `i` and `i'`. -/
def addPair (C : Matrix (Fin k) (Fin n) ℝ) (i i' : Fin n) : Matrix (Fin (k + 2)) (Fin n) ℝ :=
  addRow (addRow C (Pi.single i 1)) (Pi.single i' 1)

/-- The two signs cancel. -/
theorem minor_addPair (C : Matrix (Fin k) (Fin n) ℝ) {i i' : Fin n} (hi : (i' : ℕ) = i + 1) {K : Fin (k + 2) → Fin n}
    (hK : StrictMono K) {p : Fin (k + 2)} {q : Fin (k + 1)} (hp : K p = i') (hq : (K ∘ p.succAbove) q = i) :
    minor (addPair C i i') K = minor C ((K ∘ p.succAbove) ∘ q.succAbove) := by
  have hpq := pair_position hK hi hp hq
  unfold addPair
  rw [minor_single_mem _ _ hK hp, minor_single_mem _ _ (hK.comp (Fin.strictMono_succAbove p)) hq, hpq]
  have : (-1 : ℝ) ^ (k + 1 + ((q : ℕ) + 1)) * (-1) ^ (k + (q : ℕ)) = 1 := by
    rw [← pow_add, show k + 1 + ((q : ℕ) + 1) + (k + q) = 2 * (k + q + 1) by ring, pow_mul]
    norm_num
  linear_combination minor C ((K ∘ p.succAbove) ∘ q.succAbove) * this

/-- **Two neighbouring unit rows keep total nonnegativity.** -/
theorem TNN.addPair {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) {i i' : Fin n} (hi : (i' : ℕ) = i + 1) :
    TNN (addPair C i i') := by
  intro K hK
  by_cases h : ∃ p, K p = i'
  · obtain ⟨p, hp⟩ := h
    by_cases h' : ∃ q, (K ∘ p.succAbove) q = i
    · obtain ⟨q, hq⟩ := h'
      rw [minor_addPair C hi hK hp hq]
      exact hC _ ((hK.comp (Fin.strictMono_succAbove p)).comp (Fin.strictMono_succAbove q))
    · push Not at h'
      unfold PositiveGeometry.addPair
      rw [minor_single_mem _ _ hK hp, minor_single_notMem _ _ h', mul_zero]
  · push Not at h
    unfold PositiveGeometry.addPair
    rw [minor_single_notMem _ _ h]

/-- A positive minor that avoids `i, i'` gives a positive minor on the same columns with `i, i'`. -/
theorem exists_minor_addPair {C : Matrix (Fin k) (Fin n) ℝ} {i i' : Fin n} (hi : (i' : ℕ) = i + 1) {g : Fin k → Fin n}
    (hg : StrictMono g) (h1 : ∀ a, g a ≠ i) (h2 : ∀ a, g a ≠ i') :
    ∃ K : Fin (k + 2) → Fin n, StrictMono K ∧ minor (addPair C i i') K = minor C g ∧
      ∀ j, j ≠ i → j ≠ i' → (∀ a, g a ≠ j) → ∀ b, K b ≠ j := by
  obtain ⟨K', q, hK', hq, hKg'⟩ := exists_insert hg h1
  have hne : i ≠ i' := fun h => by rw [h] at hi; omega
  have h3 : ∀ a, K' a ≠ i' := by
    intro a ha
    by_cases haq : a = q
    · rw [haq, hq] at ha
      exact hne ha
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq haq
      exact h2 b (by rw [← hKg']; exact ha)
  obtain ⟨K, p, hK, hp, hKg⟩ := exists_insert hK' h3
  refine ⟨K, hK, ?_, ?_⟩
  · rw [minor_addPair C hi hK hp (q := q) (by rw [hKg]; exact hq), hKg, hKg']
  · intro j hj hj' hgj b hb
    by_cases hbp : b = p
    · rw [hbp, hp] at hb
      exact hj' hb.symm
    · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hbp
      have hc : K' c = j := by rw [← hKg]; exact hb
      by_cases hcq : c = q
      · rw [hcq, hq] at hc
        exact hj hc.symm
      · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hcq
        exact hgj d (by rw [← hKg']; exact hc)

theorem addPair_mul {q : Type*} (C : Matrix (Fin k) (Fin n) ℝ) (i i' : Fin n) (Z : Matrix (Fin n) q ℝ) :
    addPair C i i' * Z = addRow (addRow (C * Z) (Z i)) (Z i') := by
  unfold addPair
  rw [addRow_mul, addRow_mul, single_vecMul_row, single_vecMul_row, one_smul, one_smul]

/-- `⟨Y Z_i Z_{i'}⟩`, the bracket of the `k` rows of `Y` with two of the external vectors. -/
def bracketTwo (Y : Matrix (Fin k) (Fin (k + 2)) ℝ) (z z' : Fin (k + 2) → ℝ) : ℝ := (addRow (addRow Y z) z').det

/-- `⟨Y Z_i Z_{i'} Z_j Z_{j'}⟩`, the bracket of the `k` rows of `Y` with four of the external vectors. -/
def bracketFour (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (z z' w w' : Fin (k + 4) → ℝ) : ℝ :=
  (addRow (addRow (addRow (addRow Y z) z') w) w').det

/-- **The boundaries at `m = 2`**: `⟨Y Z_i Z_{i+1}⟩ ≥ 0`. -/
theorem bracket_two_nonneg {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) {Z : Matrix (Fin n) (Fin (k + 2)) ℝ} (hZ : PosData Z)
    {i i' : Fin n} (hi : (i' : ℕ) = i + 1) : 0 ≤ bracketTwo (C * Z) (Z i) (Z i') := by
  unfold bracketTwo
  rw [← addPair_mul]
  exact det_mul_nonneg (hC.addPair hi) hZ

/-- **Locality from positivity** (`m = 4`): `⟨Y Z_i Z_{i+1} Z_j Z_{j+1}⟩ ≥ 0` on the amplituhedron. -/
theorem bracket_four_nonneg {C : Matrix (Fin k) (Fin n) ℝ} (hC : TNN C) {Z : Matrix (Fin n) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {i i' j j' : Fin n} (hi : (i' : ℕ) = i + 1) (hj : (j' : ℕ) = j + 1) :
    0 ≤ bracketFour (C * Z) (Z i) (Z i') (Z j) (Z j') := by
  unfold bracketFour
  rw [← addPair_mul, ← addPair_mul]
  exact det_mul_nonneg ((hC.addPair hi).addPair hj) hZ

/-- **Positive in the interior**: if every ordered maximal minor of `C` is positive, the four columns are distinct and `n ≥ k + 4`, then
`⟨Y Z_i Z_{i+1} Z_j Z_{j+1}⟩ > 0`. -/
theorem bracket_four_pos {C : Matrix (Fin k) (Fin n) ℝ} (hC : ∀ g : Fin k → Fin n, StrictMono g → 0 < minor C g)
    {Z : Matrix (Fin n) (Fin (k + 4)) ℝ} (hZ : PosData Z) (hn : k + 4 ≤ n) {i i' j j' : Fin n} (hi : (i' : ℕ) = i + 1)
    (hj : (j' : ℕ) = j + 1) (hij : (i' : ℕ) < j) : 0 < bracketFour (C * Z) (Z i) (Z i') (Z j) (Z j') := by
  classical
  unfold bracketFour
  rw [← addPair_mul, ← addPair_mul]
  have hT : TNN C := fun g hg => (hC g hg).le
  refine det_mul_pos ((hT.addPair hi).addPair hj) ?_ hZ
  have hcard : k ≤ (Finset.univ \ ({i, i', j, j'} : Finset (Fin n))).card := by
    have h4 : ({i, i', j, j'} : Finset (Fin n)).card ≤ 4 := Finset.card_le_four
    have := Finset.le_card_sdiff ({i, i', j, j'} : Finset (Fin n)) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hcard
  have hgs : ∀ a, s.orderEmbOfFin hsc a ∉ ({i, i', j, j'} : Finset (Fin n)) := fun a =>
    (Finset.mem_sdiff.1 (hs (Finset.orderEmbOfFin_mem s hsc a))).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hgs
  have hg := (s.orderEmbOfFin hsc).strictMono
  obtain ⟨K, hK, hKm, hKa⟩ := exists_minor_addPair (C := C) hi hg (fun a => (hgs a).1) (fun a => (hgs a).2.1)
  have e1 : j ≠ i := fun h => by rw [h] at hij; omega
  have e2 : j ≠ i' := fun h => by rw [h] at hij; omega
  have e3 : j' ≠ i := fun h => by rw [h] at hj; omega
  have e4 : j' ≠ i' := fun h => by rw [h] at hj; omega
  obtain ⟨L, hL, hLm, _⟩ := exists_minor_addPair (C := addPair C i i') hj hK
    (hKa j e1 e2 fun a => (hgs a).2.2.1) (hKa j' e3 e4 fun a => (hgs a).2.2.2)
  exact ⟨L, hL, by rw [hLm, hKm]; exact hC _ hg⟩

/-- `C` with the unit rows at the first column, with the sign `(−1)^k`, and at the last. -/
def addEnds (C : Matrix (Fin k) (Fin (n + 1)) ℝ) : Matrix (Fin (k + 2)) (Fin (n + 1)) ℝ :=
  addRow (addRow C (Pi.single 0 ((-1) ^ k))) (Pi.single (Fin.last n) 1)

/-- The first and last columns are neighbours up to the sign `(−1)^k`. -/
theorem TNN.addEnds {C : Matrix (Fin k) (Fin (n + 1)) ℝ} (hC : TNN C) : TNN (addEnds C) := by
  have h1 : TNN (addRow C (Pi.single 0 ((-1) ^ k))) := by
    intro K hK
    by_cases h : ∃ p, K p = 0
    · obtain ⟨p, hp⟩ := h
      have hp0 : p = 0 := by
        by_contra hne
        have := hK (Fin.pos_of_ne_zero hne)
        rw [hp] at this
        exact absurd this (Fin.not_lt_zero _)
      rw [minor_single_mem C _ hK hp, hp0, Fin.val_zero, add_zero, ← pow_add, ← two_mul, pow_mul]
      simpa using hC _ (hK.comp (Fin.strictMono_succAbove 0))
    · push Not at h
      rw [minor_single_notMem C _ h]
  intro K hK
  unfold PositiveGeometry.addEnds
  by_cases h : ∃ p, K p = Fin.last n
  · obtain ⟨p, hp⟩ := h
    have hpl : p = Fin.last (k + 1) := by
      by_contra hne
      have := hK (Fin.lt_last_iff_ne_last.2 hne)
      rw [hp] at this
      exact absurd this (not_lt.2 (Fin.le_last _))
    rw [minor_single_mem _ _ hK hp, hpl, Fin.val_last, ← two_mul, pow_mul]
    simpa using h1 _ (hK.comp (Fin.strictMono_succAbove (Fin.last (k + 1))))
  · push Not at h
    rw [minor_single_notMem _ _ h]

theorem addEnds_mul {q : Type*} (C : Matrix (Fin k) (Fin (n + 1)) ℝ) (Z : Matrix (Fin (n + 1)) q ℝ) :
    addEnds C * Z = addRow (addRow (C * Z) ((-1 : ℝ) ^ k • Z 0)) (Z (Fin.last n)) := by
  unfold addEnds
  rw [addRow_mul, addRow_mul, single_vecMul_row, single_vecMul_row, one_smul]

/-- The boundary through the last and the first vector, `m = 2`, with the twisted cyclic sign. -/
theorem bracket_two_cyclic_nonneg {C : Matrix (Fin k) (Fin (n + 1)) ℝ} (hC : TNN C) {Z : Matrix (Fin (n + 1)) (Fin (k + 2)) ℝ}
    (hZ : PosData Z) : 0 ≤ bracketTwo (C * Z) ((-1 : ℝ) ^ k • Z 0) (Z (Fin.last n)) := by
  unfold bracketTwo
  rw [← addEnds_mul]
  exact det_mul_nonneg hC.addEnds hZ

/-- The boundary through the last and the first vector, `m = 4`, with the twisted cyclic sign. -/
theorem bracket_four_cyclic_nonneg {C : Matrix (Fin k) (Fin (n + 1)) ℝ} (hC : TNN C) {Z : Matrix (Fin (n + 1)) (Fin (k + 4)) ℝ}
    (hZ : PosData Z) {j j' : Fin (n + 1)} (hj : (j' : ℕ) = j + 1) :
    0 ≤ bracketFour (C * Z) ((-1 : ℝ) ^ k • Z 0) (Z (Fin.last n)) (Z j) (Z j') := by
  unfold bracketFour
  rw [← addEnds_mul, ← addPair_mul]
  exact det_mul_nonneg (hC.addEnds.addPair hj) hZ

/-! ## 5. Not vacuous: the moment curve -/

/-- The `n` points `(1, a, a², …)` of the moment curve at `a = 0, 1, …, n − 1`. -/
def momentCurve (n d : ℕ) : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun a I => ((a : ℕ) : ℝ) ^ (I : ℕ)

theorem det_momentCurve_pos {d : ℕ} {g : Fin d → Fin n} (hg : StrictMono g) : 0 < ((momentCurve n d).submatrix g id).det := by
  have h : (momentCurve n d).submatrix g id = Matrix.vandermonde fun i => (((g i : Fin n) : ℕ) : ℝ) := by
    ext i j
    simp [momentCurve, Matrix.vandermonde_apply]
  rw [h, Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have := hg (Finset.mem_Ioi.1 hj)
  rw [sub_pos, Nat.cast_lt]
  exact this

/-- Points on the moment curve are positive external data (the cyclic polytope). -/
theorem posData_moment (n d : ℕ) : PosData (momentCurve n d) := fun _ hg => det_momentCurve_pos hg

/-- The amplituhedron is not empty. -/
theorem amplituhedron_nonempty {m : ℕ} (hn : k + m ≤ n) (Z : Matrix (Fin n) (Fin (k + m)) ℝ) : (amplituhedron k m Z).Nonempty := by
  have hC : ∀ g : Fin k → Fin n, StrictMono g → 0 < minor (momentCurve n k)ᵀ g := by
    intro g hg
    unfold minor
    have : (momentCurve n k)ᵀ.submatrix id g = ((momentCurve n k).submatrix g id)ᵀ := rfl
    rw [this, Matrix.det_transpose]
    exact det_momentCurve_pos hg
  exact ⟨_, (momentCurve n k)ᵀ, fun g hg => (hC g hg).le,
    ⟨Fin.castLE (by omega), Fin.strictMono_castLE _, hC _ (Fin.strictMono_castLE _)⟩, rfl⟩

/-! ## 6. The canonical form of a polygon does not depend on the triangulation -/

section Polygon

variable {F : Type*} [Field F]

/-- The determinant `⟨u v w⟩` of three vectors of the plane, projectively. -/
def br (u v w : Fin 3 → F) : F :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

theorem br_eq_det (u v w : Fin 3 → F) : br u v w = (Matrix.of ![u, v, w]).det := by
  rw [Matrix.det_fin_three]
  simp [br]
  ring

/-- The canonical function of the triangle `a b c` at `Y`: `⟨abc⟩² / (⟨Yab⟩⟨Ybc⟩⟨Yca⟩)`. -/
def triForm (Y a b c : Fin 3 → F) : F := br a b c ^ 2 / (br Y a b * br Y b c * br Y c a)

/-- **The four-term identity**: the two triangulations of a quadrilateral have the same form; the pole on the diagonal cancels. -/
theorem form_flip {Y a b c d : Fin 3 → F} (hab : br Y a b ≠ 0) (hac : br Y a c ≠ 0) (had : br Y a d ≠ 0) (hbc : br Y b c ≠ 0)
    (hbd : br Y b d ≠ 0) (hcd : br Y c d ≠ 0) :
    triForm Y a b c + triForm Y a c d = triForm Y a b d + triForm Y b c d := by
  have r2 : br Y a b * br a c d - br Y a c * br a b d + br Y a d * br a b c = 0 := by simp only [br]; ring
  have r3 : br Y a c * br b c d - br Y b c * br a c d + br Y c d * br a b c = 0 := by simp only [br]; ring
  have r4 : br Y a d * br b c d - br Y b d * br a c d + br Y c d * br a b d = 0 := by simp only [br]; ring
  have r5 : br Y a d * br Y b c - br Y a c * br Y b d + br Y a b * br Y c d = 0 := by simp only [br]; ring
  have eca : br Y c a = -br Y a c := by simp only [br]; ring
  have eda : br Y d a = -br Y a d := by simp only [br]; ring
  have edb : br Y d b = -br Y b d := by simp only [br]; ring
  unfold triForm
  rw [eca, eda, edb]
  generalize br Y a b = ab at *
  generalize br Y a c = ac at *
  generalize br Y a d = ad at *
  generalize br Y b c = bc at *
  generalize br Y b d = bd at *
  generalize br Y c d = cd at *
  generalize br b c d = sa at *
  generalize br a c d = sb at *
  generalize br a b d = sc at *
  generalize br a b c = sd at *
  have key : ab * ac * ad * sa ^ 2 - ab * bc * bd * sb ^ 2 + ac * bc * cd * sc ^ 2 - ad * bd * cd * sd ^ 2 = 0 := by
    linear_combination (ac * bd * sa - bc * bd * sb - bc * cd * sc - bd * cd * sd) * r2 + (ac * bd * sc - ab * cd * sc) * r3 +
      (ab * ac * sa - ac * bd * sd) * r4 + (bd * sb * sd + cd * sc * sd) * r5
  have e : sd ^ 2 / (ab * bc * -ac) + sb ^ 2 / (ac * cd * -ad) - (sc ^ 2 / (ab * bd * -ad) + sa ^ 2 / (bc * cd * -bd))
      = (ab * ac * ad * sa ^ 2 - ab * bc * bd * sb ^ 2 + ac * bc * cd * sc ^ 2 - ad * bd * cd * sd ^ 2)
        / (ab * ac * ad * bc * bd * cd) := by
    field_simp
    ring
  rw [key, zero_div] at e
  exact sub_eq_zero.1 e

/-- A triangulation of a polygon on a base side: a side, or a triangle on the base with a triangulated polygon on each of its other two
sides. -/
inductive Tri : Type
  | side : Tri
  | tri : Tri → Tri → Tri

/-- The number of sides other than the base. -/
def Tri.sides : Tri → ℕ
  | .side => 1
  | .tri l r => l.sides + r.sides

/-- The sum of the canonical functions of the triangles, the vertices `Z i, Z (i+1), …` read along the sides. -/
def Tri.form (Y : Fin 3 → F) (Z : ℕ → Fin 3 → F) : Tri → ℕ → F
  | .side, _ => 0
  | .tri l r, i => triForm Y (Z i) (Z (i + l.sides)) (Z (i + l.sides + r.sides)) + l.form Y Z i + r.form Y Z (i + l.sides)

theorem Tri.sides_pos : ∀ T : Tri, 1 ≤ T.sides
  | .side => le_rfl
  | .tri l _ => Nat.le_add_right_of_le l.sides_pos

theorem triForm_self (Y a b : Fin 3 → F) : triForm Y a a b = 0 := by
  have : br a a b = 0 := by simp only [br]; ring
  rw [triForm, this]
  simp

/-- Every triangulation has the form of the fan from the first vertex `Z o`. -/
theorem Tri.form_eq_fan (Y : Fin 3 → F) (Z : ℕ → Fin 3 → F) {o N : ℕ}
    (h : ∀ a b, o ≤ a → a < b → b ≤ N → br Y (Z a) (Z b) ≠ 0) :
    ∀ (T : Tri) (i : ℕ), o ≤ i → i + T.sides ≤ N → T.form Y Z i =
      (∑ j ∈ Finset.range T.sides, triForm Y (Z o) (Z (i + j)) (Z (i + j + 1))) - triForm Y (Z o) (Z i) (Z (i + T.sides))
  | .side, i, _, _ => by simp [Tri.form, Tri.sides]
  | .tri l r, i, hi, hN => by
    have hl := l.sides_pos
    have hr := r.sides_pos
    simp only [Tri.sides] at hN ⊢
    have ihl := Tri.form_eq_fan Y Z h l i hi (by omega)
    have ihr := Tri.form_eq_fan Y Z h r (i + l.sides) (by omega) (by omega)
    have hstep : triForm Y (Z i) (Z (i + l.sides)) (Z (i + l.sides + r.sides)) =
        triForm Y (Z o) (Z i) (Z (i + l.sides)) + triForm Y (Z o) (Z (i + l.sides)) (Z (i + l.sides + r.sides))
          - triForm Y (Z o) (Z i) (Z (i + l.sides + r.sides)) := by
      rcases hi.eq_or_lt with rfl | hlt
      · rw [triForm_self, triForm_self]
        ring
      · have hf := form_flip (Y := Y) (a := Z o) (b := Z i) (c := Z (i + l.sides)) (d := Z (i + l.sides + r.sides))
          (h _ _ le_rfl hlt (by omega)) (h _ _ le_rfl (by omega) (by omega)) (h _ _ le_rfl (by omega) (by omega))
          (h _ _ (by omega) (by omega) (by omega)) (h _ _ (by omega) (by omega) (by omega))
          (h _ _ (by omega) (by omega) (by omega))
        linear_combination -hf
    have hsum : ∑ j ∈ Finset.range r.sides, triForm Y (Z o) (Z (i + l.sides + j)) (Z (i + l.sides + j + 1))
        = ∑ j ∈ Finset.range r.sides, triForm Y (Z o) (Z (i + (l.sides + j))) (Z (i + (l.sides + j) + 1)) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc i]
    rw [Tri.form, ihl, ihr, hstep, Finset.sum_range_add, hsum, Nat.add_assoc i]
    ring

/-- **The canonical form of a polygon does not depend on the triangulation.** Two triangulations of the polygon `Z 0, …, Z N` have the same
form at every `Y` on none of the lines `Z a Z b`. -/
theorem Tri.form_eq (Y : Fin 3 → F) (Z : ℕ → Fin 3 → F) {N : ℕ} (h : ∀ a b, a < b → b ≤ N → br Y (Z a) (Z b) ≠ 0) {T T' : Tri}
    (hT : T.sides = N) (hT' : T'.sides = N) : T.form Y Z 0 = T'.form Y Z 0 := by
  have h' : ∀ a b, 0 ≤ a → a < b → b ≤ N → br Y (Z a) (Z b) ≠ 0 := fun a b _ => h a b
  rw [Tri.form_eq_fan Y Z h' T 0 le_rfl (by omega), Tri.form_eq_fan Y Z h' T' 0 le_rfl (by omega), hT, hT']

end Polygon

end RH.PositiveGeometry

#print axioms RH.PositiveGeometry.finrank_of_mem
#print axioms RH.PositiveGeometry.linearIndependent_iff
#print axioms RH.PositiveGeometry.bracket_four_nonneg
#print axioms RH.PositiveGeometry.bracket_four_pos
#print axioms RH.PositiveGeometry.bracket_four_cyclic_nonneg
#print axioms RH.PositiveGeometry.amplituhedron_nonempty
#print axioms RH.PositiveGeometry.Tri.form_eq
