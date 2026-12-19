import Vendor.Whole.Dec18.TurokCmHartnollMp.Rank24Params

/-!
# The block lemma: a block `π[d]` of a form with a Galois representation has one

The Frobenius equation of the glued genus (`RH.GluedGenus.GlobalHolonomy`) asks, for every eigen-system `a`, for a
continuous `ℓ`-adic representation with Frobenius traces `a p` (`HasGaloisRep`). The record's `HasGaloisRep` chooses `ℓ`
itself, so to add representations this module works at a fixed `ℓ`, on any finite index type (`RepAt`). It returns to
`HasGaloisRep` at the end (`hasGaloisRep_of_repAt`).

**The operations**, each a continuous representation with the expected traces:
* reindexing along a bijection (`repAt_reindex`);
* the Kronecker product, with traces multiplied (`repAt_kron`, through `kronHom`);
* the direct sum, with traces added (`repAt_sum`, through `sumHom`);
* the record's cyclotomic powers `diagCyc ℓ k`, with traces `∑ p^{kᵢ}` at `p ≠ ℓ` (`repAt_diagCyc`);
* changing finitely many traces (`repAt_congr`).

**The block lemma** (`repAt_block`, `hasGaloisRep_block`): if `π` has a representation of dimension `m` with traces
`a(p)`, then `π[d]`, its Kronecker product with `diagCyc(e, e + 1, …, e + d − 1)`, has one of dimension `md` with traces
`a(p)·pᵉ·[d]_p`. That is the trace of the block in `RH.Rank24Params.blk`.

**Sums of blocks** (`repAt_blocks`, `hasGaloisRep_blocks`): a list of blocks of forms with representations at the same `ℓ`
has a representation of dimension `∑ mᵢdᵢ` with traces `∑ aᵢ(p)p^{eᵢ}[dᵢ]_p`: an Arthur parameter's Galois side.

**Rank 24 from named nodes** (`globalHolonomy_rank24`). The 24 parameters of Chenevier–Lannes (`params`) are lists of blocks
of eleven constituents: the trivial form, `Δ₁₁ … Δ₂₁`, `Sym² Δ₁₁` and the four Siegel forms (`conDim`, `conTr`). Each has
dimension 24 (`params_dim`), and at `p = 2`, with the eigenvalues of `RH.Rank24Params.eigTwo`, they are Nebe–Venkov's 24
eigenvalues (`params_two`). `GlobalHolonomy` of the rank-24 genus follows from three inputs:
* a representation for each constituent at one `ℓ`; for `Δ₁₁` this is the record's `DeligneDelta ℓ` (`repAt_of_deligneDelta`);
* Chenevier–Lannes' identification at the primes off a finite set, each eigen-system equal to its parameter;
* the record's `RH.ShtukaThree.globalHolonomy_iff`.

The normalisation is the record's: the eigenvalue of the gluing at `p` is the trace, as in `RH.Rank24Params.blk`
(`λ = p¹¹·trace` of the unitary parameter).
-/

set_option autoImplicit false

namespace RH.GaloisBlocks

open Matrix RH.GluedGenus RH.Rank24Ladder

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-! ## 1. Representations at a fixed `ℓ` -/

/-- A continuous `ℓ`-adic representation on `ι` with Frobenius traces `a p` outside a finite set. -/
def RepAt (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℕ → ℚ) : Prop :=
  ∃ (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ)) (S : Finset ℕ),
    Continuous (fun σ => (ρ σ : Matrix ι ι (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix ι ι (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)

/-- **Back to the record**: a representation at `ℓ` on `Fin n` gives `HasGaloisRep n`. -/
theorem hasGaloisRep_of_repAt {n : ℕ} {a : ℕ → ℚ} (h : RepAt ℓ (Fin n) a) : HasGaloisRep n a := by
  obtain ⟨ρ, S, hc, ht⟩ := h
  exact ⟨ℓ, inferInstance, ρ, S, hc, ht⟩

/-- Changing the traces at finitely many primes. -/
theorem repAt_congr {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ → ℚ} (h : RepAt ℓ ι a) (T : Finset ℕ)
    (hab : ∀ p, p.Prime → p ∉ T → a p = b p) : RepAt ℓ ι b := by
  obtain ⟨ρ, S, hc, ht⟩ := h
  refine ⟨ρ, S ∪ T, hc, fun p hp hS σ hσ => ?_⟩
  rw [Finset.mem_union, not_or] at hS
  rw [ht p hp hS.1 σ hσ, hab p hp hS.2]

/-! ## 2. Reindexing -/

theorem trace_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M : Matrix ι ι (PadicAlgCl ℓ)) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

/-- **Reindexing along a bijection.** -/
theorem repAt_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {a : ℕ → ℚ} (h : RepAt ℓ ι a) : RepAt ℓ κ a := by
  obtain ⟨ρ, S, hc, ht⟩ := h
  let φ : Matrix ι ι (PadicAlgCl ℓ) →* Matrix κ κ (PadicAlgCl ℓ) :=
    (Matrix.reindexAlgEquiv (PadicAlgCl ℓ) (PadicAlgCl ℓ) e).toMonoidHom
  refine ⟨(Units.map φ).comp ρ, S, ?_, fun p hp hS σ hσ => ?_⟩
  · have : (fun σ => (((Units.map φ).comp ρ) σ : Matrix κ κ (PadicAlgCl ℓ))) =
        fun σ => Matrix.reindex e e (ρ σ : Matrix ι ι (PadicAlgCl ℓ)) := by
      funext σ
      rfl
    rw [this]
    exact hc.matrix_reindex e e
  · show Matrix.trace (Matrix.reindex e e (ρ σ : Matrix ι ι (PadicAlgCl ℓ))) = _
    rw [trace_reindex, ht p hp hS σ hσ]

/-! ## 3. Kronecker products -/

/-- `(A, B) ↦ A ⊗ B` is multiplicative. -/
noncomputable def kronHom (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Matrix ι ι (PadicAlgCl ℓ) × Matrix κ κ (PadicAlgCl ℓ) →* Matrix (ι × κ) (ι × κ) (PadicAlgCl ℓ) where
  toFun x := Matrix.kroneckerMap (· * ·) x.1 x.2
  map_one' := Matrix.one_kronecker_one
  map_mul' x y := Matrix.mul_kronecker_mul x.1 y.1 x.2 y.2

/-- **The Kronecker product of two representations**: traces multiply. -/
theorem repAt_kron {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b : ℕ → ℚ}
    (h₁ : RepAt ℓ ι a) (h₂ : RepAt ℓ κ b) : RepAt ℓ (ι × κ) (fun p => a p * b p) := by
  obtain ⟨ρ, S, hc, ht⟩ := h₁
  obtain ⟨ρ', S', hc', ht'⟩ := h₂
  refine ⟨(Units.map (kronHom ℓ ι κ)).comp (MulEquiv.prodUnits.symm.toMonoidHom.comp (ρ.prod ρ')), S ∪ S', ?_,
    fun p hp hS σ hσ => ?_⟩
  · have : (fun σ => (((Units.map (kronHom ℓ ι κ)).comp (MulEquiv.prodUnits.symm.toMonoidHom.comp (ρ.prod ρ'))) σ :
        Matrix (ι × κ) (ι × κ) (PadicAlgCl ℓ))) = fun σ =>
          Matrix.kroneckerMap (· * ·) (ρ σ : Matrix ι ι (PadicAlgCl ℓ)) (ρ' σ : Matrix κ κ (PadicAlgCl ℓ)) := by
      funext σ
      rfl
    rw [this]
    refine continuous_pi fun ik => continuous_pi fun jl => ?_
    simp only [Matrix.kroneckerMap_apply]
    exact (hc.matrix_elem ik.1 jl.1).mul (hc'.matrix_elem ik.2 jl.2)
  · rw [Finset.mem_union, not_or] at hS
    show Matrix.trace (Matrix.kroneckerMap (· * ·) (ρ σ : Matrix ι ι (PadicAlgCl ℓ))
      (ρ' σ : Matrix κ κ (PadicAlgCl ℓ))) = _
    rw [Matrix.trace_kronecker, ht p hp hS.1 σ hσ, ht' p hp hS.2 σ hσ, map_mul]

/-! ## 4. Direct sums -/

/-- `(A, D) ↦ diag(A, D)` is multiplicative. -/
noncomputable def sumHom (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Matrix ι ι (PadicAlgCl ℓ) × Matrix κ κ (PadicAlgCl ℓ) →* Matrix (ι ⊕ κ) (ι ⊕ κ) (PadicAlgCl ℓ) where
  toFun x := Matrix.fromBlocks x.1 0 0 x.2
  map_one' := Matrix.fromBlocks_one
  map_mul' x y := by
    rw [Matrix.fromBlocks_multiply]
    simp

theorem trace_fromBlocks_diag {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι (PadicAlgCl ℓ))
    (D : Matrix κ κ (PadicAlgCl ℓ)) : Matrix.trace (Matrix.fromBlocks A 0 0 D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- **The direct sum of two representations**: traces add. -/
theorem repAt_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b : ℕ → ℚ}
    (h₁ : RepAt ℓ ι a) (h₂ : RepAt ℓ κ b) : RepAt ℓ (ι ⊕ κ) (fun p => a p + b p) := by
  obtain ⟨ρ, S, hc, ht⟩ := h₁
  obtain ⟨ρ', S', hc', ht'⟩ := h₂
  refine ⟨(Units.map (sumHom ℓ ι κ)).comp (MulEquiv.prodUnits.symm.toMonoidHom.comp (ρ.prod ρ')), S ∪ S', ?_,
    fun p hp hS σ hσ => ?_⟩
  · have : (fun σ => (((Units.map (sumHom ℓ ι κ)).comp (MulEquiv.prodUnits.symm.toMonoidHom.comp (ρ.prod ρ'))) σ :
        Matrix (ι ⊕ κ) (ι ⊕ κ) (PadicAlgCl ℓ))) = fun σ =>
          Matrix.fromBlocks (ρ σ : Matrix ι ι (PadicAlgCl ℓ)) 0 0 (ρ' σ : Matrix κ κ (PadicAlgCl ℓ)) := by
      funext σ
      rfl
    rw [this]
    exact hc.matrix_fromBlocks continuous_const continuous_const hc'
  · rw [Finset.mem_union, not_or] at hS
    show Matrix.trace (Matrix.fromBlocks (ρ σ : Matrix ι ι (PadicAlgCl ℓ)) 0 0
      (ρ' σ : Matrix κ κ (PadicAlgCl ℓ))) = _
    rw [trace_fromBlocks_diag, ht p hp hS.1 σ hσ, ht' p hp hS.2 σ hσ, map_add]

/-- The zero-dimensional representation, traces `0`. -/
theorem repAt_empty : RepAt ℓ (Fin 0) (fun _ => 0) := by
  refine ⟨1, ∅, ?_, fun p _ _ σ _ => by simp⟩
  have : (fun σ => ((1 : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 0) (PadicAlgCl ℓ)) σ :
      Matrix (Fin 0) (Fin 0) (PadicAlgCl ℓ))) = fun _ => 1 := by
    funext σ
    simp
  rw [this]
  exact continuous_const

/-! ## 5. The cyclotomic blocks and the block lemma -/

/-- **The record's cyclotomic powers**: `diagCyc ℓ k` has traces `∑ p^{kᵢ}` at every `p ≠ ℓ`. -/
theorem repAt_diagCyc {d : ℕ} (k : Fin d → ℕ) : RepAt ℓ (Fin d) (fun p => ∑ i, (p : ℚ) ^ k i) := by
  refine ⟨diagCyc ℓ k, {ℓ}, continuous_diagCyc ℓ k, fun p hp hS σ hσ => ?_⟩
  rw [Finset.mem_singleton] at hS
  rw [trace_diagCyc_frob ℓ k hp hS hσ]
  simp [map_sum, map_pow]

theorem sum_fin_pow (x : ℚ) (e d : ℕ) : ∑ i : Fin d, x ^ (e + (i : ℕ)) = x ^ e * bracket d x := by
  rw [bracket, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => x ^ (e + i))]
  exact Finset.sum_congr rfl fun i _ => pow_add x e i

/-- **The block lemma**: a representation with traces `a(p)` gives one on `ι × Fin d` with traces `a(p)·pᵉ·[d]_p`, the
trace of the block `π[d]`. -/
theorem repAt_block {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ → ℚ} (h : RepAt ℓ ι a) (e d : ℕ) :
    RepAt ℓ (ι × Fin d) (fun p => a p * ((p : ℚ) ^ e * bracket d (p : ℚ))) := by
  have hb := repAt_kron ℓ h (repAt_diagCyc ℓ (fun i : Fin d => e + (i : ℕ)))
  refine repAt_congr ℓ hb ∅ fun p _ _ => ?_
  rw [sum_fin_pow]

/-- **The block lemma, in the record's form**: `HasGaloisRep (m·d)` with traces `a(p)·pᵉ·[d]_p`. -/
theorem hasGaloisRep_block {m : ℕ} {a : ℕ → ℚ} (h : RepAt ℓ (Fin m) a) (e d : ℕ) :
    HasGaloisRep (m * d) (fun p => a p * ((p : ℚ) ^ e * bracket d (p : ℚ))) :=
  hasGaloisRep_of_repAt ℓ (repAt_reindex ℓ finProdFinEquiv (repAt_block ℓ h e d))

/-! ## 6. Sums of blocks: an Arthur parameter's Galois side -/

/-- A block: a form with a representation of dimension `dim` and traces `tr`, the shift `e` and the length `d`. -/
structure Block where
  dim : ℕ
  tr : ℕ → ℚ
  e : ℕ
  d : ℕ

/-- The trace of a block at `p`: `tr(p)·pᵉ·[d]_p`. -/
def Block.trace (b : Block) (p : ℕ) : ℚ := b.tr p * ((p : ℚ) ^ b.e * bracket b.d (p : ℚ))

/-- The dimension of a list of blocks, `∑ dimᵢ·dᵢ`. -/
def blocksDim : List Block → ℕ
  | [] => 0
  | b :: L => b.dim * b.d + blocksDim L

/-- The trace of a list of blocks, `∑ trᵢ(p)p^{eᵢ}[dᵢ]_p`. -/
def blocksTrace : List Block → ℕ → ℚ
  | [] => fun _ => 0
  | b :: L => fun p => b.trace p + blocksTrace L p

/-- **Sums of blocks**: if every block's form has a representation at `ℓ`, the parameter has one of dimension
`∑ dimᵢ dᵢ` with traces `∑ trᵢ(p)p^{eᵢ}[dᵢ]_p`. -/
theorem repAt_blocks : ∀ L : List Block, (∀ b ∈ L, RepAt ℓ (Fin b.dim) b.tr) →
    RepAt ℓ (Fin (blocksDim L)) (blocksTrace L)
  | [], _ => repAt_empty ℓ
  | b :: L, h => by
    have hb := repAt_reindex ℓ finProdFinEquiv (repAt_block ℓ (h b (List.mem_cons_self ..)) b.e b.d)
    have hL := repAt_blocks L (fun c hc => h c (List.mem_cons_of_mem _ hc))
    exact repAt_reindex ℓ finSumFinEquiv (repAt_sum ℓ hb hL)

/-- **Sums of blocks, in the record's form.** -/
theorem hasGaloisRep_blocks (L : List Block) (h : ∀ b ∈ L, RepAt ℓ (Fin b.dim) b.tr) :
    HasGaloisRep (blocksDim L) (blocksTrace L) :=
  hasGaloisRep_of_repAt ℓ (repAt_blocks ℓ L h)

/-- The trivial representation, traces `1`, as a block constituent. -/
theorem repAt_trivial : RepAt ℓ (Fin 1) (fun _ => 1) := by
  have h := repAt_diagCyc ℓ (fun _ : Fin 1 => 0)
  refine repAt_congr ℓ h ∅ fun p _ _ => ?_
  simp

/-- **The rank-24 photon from blocks**: `[23] ⊕ [1]` gives `HasGaloisRep 24` with the photon's traces. -/
theorem photon24_of_blocks :
    HasGaloisRep 24 (blocksTrace [⟨1, fun _ => 1, 0, 23⟩, ⟨1, fun _ => 1, 11, 1⟩]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := hasGaloisRep_blocks 2 [⟨1, fun _ => 1, 0, 23⟩, ⟨1, fun _ => 1, 11, 1⟩]
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact repAt_trivial 2)
  simpa [blocksDim] using h

/-! ## 7. Rank 24: the Frobenius equation from named nodes -/

/-- **The record's Deligne node is a representation at `ℓ`** with traces `τ(p)`. -/
theorem repAt_of_deligneDelta (h : RH.Rank16Holonomy.DeligneDelta ℓ) :
    RepAt ℓ (Fin 2) (fun p => (RH.Rank16Holonomy.tau p : ℚ)) := h

/-- The eigenvalues at every prime of the forms the rank-24 parameters are built from. -/
structure Forms where
  d11 : ℕ → ℚ
  d15 : ℕ → ℚ
  d17 : ℕ → ℚ
  d19 : ℕ → ℚ
  d21 : ℕ → ℚ
  s19_7 : ℕ → ℚ
  s21_5 : ℕ → ℚ
  s21_9 : ℕ → ℚ
  s21_13 : ℕ → ℚ

/-- The eleven constituents' dimensions: trivial, `Δ₁₁, Δ₁₅, Δ₁₇, Δ₁₉, Δ₂₁`, `Sym² Δ₁₁`, `Δ₁₉,₇, Δ₂₁,₅, Δ₂₁,₉, Δ₂₁,₁₃`. -/
def conDim : Fin 11 → ℕ := ![1, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4]

/-- Their motivic weights. -/
def conW : Fin 11 → ℕ := ![0, 11, 15, 17, 19, 21, 22, 19, 21, 21, 21]

/-- Their traces at `p`; `Sym² Δ₁₁` has `τ(p)² − p¹¹`. -/
def conTr (F : Forms) : Fin 11 → ℕ → ℚ :=
  ![fun _ => 1, F.d11, F.d15, F.d17, F.d19, F.d21, fun p => F.d11 p ^ 2 - (p : ℚ) ^ 11, F.s19_7, F.s21_5, F.s21_9,
    F.s21_13]

/-- The block `π[d]` of constituent `c`, shifted by `e = 11 − (w + d − 1)/2`. -/
def mkBlock (F : Forms) (c : Fin 11) (d : ℕ) : Block := ⟨conDim c, conTr F c, 11 - (conW c + d - 1) / 2, d⟩

/-- **The 24 parameters** (Chenevier–Lannes, Table C.5, in Nebe–Venkov's order) as (constituent, length) lists. -/
def spec : Fin 24 → List (Fin 11 × ℕ) :=
  ![[(0, 23), (0, 1)],                                -- [23] ⊕ [1]
    [(6, 1), (0, 21)],                                -- Sym²Δ₁₁ ⊕ [21]
    [(5, 2), (0, 1), (0, 19)],                        -- Δ₂₁[2] ⊕ [1] ⊕ [19]
    [(6, 1), (4, 2), (0, 17)],                        -- Sym²Δ₁₁ ⊕ Δ₁₉[2] ⊕ [17]
    [(4, 4), (0, 1), (0, 15)],                        -- Δ₁₉[4] ⊕ [1] ⊕ [15]
    [(5, 2), (3, 2), (0, 1), (0, 15)],                -- Δ₂₁[2] ⊕ Δ₁₇[2] ⊕ [1] ⊕ [15]
    [(6, 1), (4, 2), (2, 2), (0, 13)],                -- Sym²Δ₁₁ ⊕ Δ₁₉[2] ⊕ Δ₁₅[2] ⊕ [13]
    [(6, 1), (3, 4), (0, 13)],                        -- Sym²Δ₁₁ ⊕ Δ₁₇[4] ⊕ [13]
    [(5, 2), (2, 4), (0, 1), (0, 11)],                -- Δ₂₁[2] ⊕ Δ₁₅[4] ⊕ [1] ⊕ [11]
    [(10, 2), (3, 2), (0, 1), (0, 11)],               -- Δ₂₁,₁₃[2] ⊕ Δ₁₇[2] ⊕ [1] ⊕ [11]
    [(3, 6), (0, 1), (0, 11)],                        -- Δ₁₇[6] ⊕ [1] ⊕ [11]
    [(6, 1), (2, 6), (0, 9)],                         -- Sym²Δ₁₁ ⊕ Δ₁₅[6] ⊕ [9]
    [(2, 8), (0, 1), (0, 7)],                         -- Δ₁₅[8] ⊕ [1] ⊕ [7]
    [(6, 1), (4, 2), (2, 2), (1, 2), (0, 9)],         -- Sym²Δ₁₁ ⊕ Δ₁₉[2] ⊕ Δ₁₅[2] ⊕ Δ₁₁[2] ⊕ [9]
    [(9, 2), (2, 4), (0, 1), (0, 7)],                 -- Δ₂₁,₉[2] ⊕ Δ₁₅[4] ⊕ [1] ⊕ [7]
    [(6, 1), (3, 4), (1, 2), (0, 9)],                 -- Sym²Δ₁₁ ⊕ Δ₁₇[4] ⊕ Δ₁₁[2] ⊕ [9]
    [(4, 4), (1, 4), (0, 1), (0, 7)],                 -- Δ₁₉[4] ⊕ Δ₁₁[4] ⊕ [1] ⊕ [7]
    [(5, 2), (3, 2), (1, 4), (0, 1), (0, 7)],         -- Δ₂₁[2] ⊕ Δ₁₇[2] ⊕ Δ₁₁[4] ⊕ [1] ⊕ [7]
    [(6, 1), (7, 2), (2, 2), (1, 2), (0, 5)],         -- Sym²Δ₁₁ ⊕ Δ₁₉,₇[2] ⊕ Δ₁₅[2] ⊕ Δ₁₁[2] ⊕ [5]
    [(6, 1), (4, 2), (1, 6), (0, 5)],                 -- Sym²Δ₁₁ ⊕ Δ₁₉[2] ⊕ Δ₁₁[6] ⊕ [5]
    [(8, 2), (3, 2), (1, 4), (0, 1), (0, 3)],         -- Δ₂₁,₅[2] ⊕ Δ₁₇[2] ⊕ Δ₁₁[4] ⊕ [1] ⊕ [3]
    [(5, 2), (1, 8), (0, 1), (0, 3)],                 -- Δ₂₁[2] ⊕ Δ₁₁[8] ⊕ [1] ⊕ [3]
    [(6, 1), (1, 10), (0, 1)],                        -- Sym²Δ₁₁ ⊕ Δ₁₁[10] ⊕ [1]
    [(1, 12)]]                                        -- Δ₁₁[12]

/-- The parameter as blocks. -/
def params (F : Forms) (k : Fin 24) : List Block := (spec k).map fun cd => mkBlock F cd.1 cd.2

/-- **Every parameter has dimension 24.** -/
theorem params_dim (F : Forms) : ∀ k, blocksDim (params F k) = 24 := by
  intro k
  fin_cases k <;> rfl

/-- The eigenvalues at 2 (`RH.Rank24Params.eigTwo`) as constant forms. -/
def formsTwo : Forms :=
  ⟨fun _ => -24, fun _ => 216, fun _ => -528, fun _ => 456, fun _ => -288, fun _ => 0, fun _ => -1680, fun _ => 1344,
    fun _ => -240⟩

/-- **At `p = 2` the block parameters are Nebe–Venkov's 24 eigenvalues.** -/
theorem params_two : ∀ k, blocksTrace (params formsTwo k) 2 = (RH.ShtukaThree.nvVal k : ℚ) := by
  decide +kernel

/-- **The Frobenius equation at rank 24 from named nodes.** If the eleven constituents have representations at one `ℓ`
(Deligne's for `Δ_w`, Gelbart–Jacquet's `Sym²`, Weissauer's for the Siegel forms), and every eigen-system `a k` of the
genus equals the block trace of its Chenevier–Lannes parameter at the primes off a finite set, then `GlobalHolonomy`
holds for the rank-24 genus. -/
theorem globalHolonomy_rank24 (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (F : Forms)
    (h11 : RepAt ℓ (Fin 2) F.d11) (h15 : RepAt ℓ (Fin 2) F.d15) (h17 : RepAt ℓ (Fin 2) F.d17)
    (h19 : RepAt ℓ (Fin 2) F.d19) (h21 : RepAt ℓ (Fin 2) F.d21)
    (hsym : RepAt ℓ (Fin 3) (fun p => F.d11 p ^ 2 - (p : ℚ) ^ 11))
    (hs197 : RepAt ℓ (Fin 4) F.s19_7) (hs215 : RepAt ℓ (Fin 4) F.s21_5) (hs219 : RepAt ℓ (Fin 4) F.s21_9)
    (hs2113 : RepAt ℓ (Fin 4) F.s21_13)
    (a : Fin 24 → ℕ → ℚ) (ha : ∀ k, IsHeckeEigen (RH.ShtukaThree.rank24 nbrOdd) (RH.ShtukaThree.eQ k) (a k))
    (T : Finset ℕ) (hCL : ∀ k p, p.Prime → p ∉ T → a k p = blocksTrace (params F k) p) :
    GlobalHolonomy (RH.ShtukaThree.rank24 nbrOdd) := by
  rw [RH.ShtukaThree.globalHolonomy_iff nbrOdd a ha]
  intro k
  have hcon : ∀ c : Fin 11, RepAt ℓ (Fin (conDim c)) (conTr F c) := by
    intro c
    fin_cases c
    exacts [repAt_trivial ℓ, h11, h15, h17, h19, h21, hsym, hs197, hs215, hs219, hs2113]
  have hb : ∀ b ∈ params F k, RepAt ℓ (Fin b.dim) b.tr := by
    intro b hb
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hb
    exact hcon cd.1
  have hr := repAt_reindex ℓ (finCongr (params_dim F k)) (repAt_blocks ℓ (params F k) hb)
  exact hasGaloisRep_of_repAt ℓ (repAt_congr ℓ hr T fun p hp hT => (hCL k p hp hT).symm)

end RH.GaloisBlocks
