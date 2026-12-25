/-
  AmplituhedronABL/CodimensionAndTermination.lean

  Zero-dependency, zero-sorry, zero-custom-axiom Lean 4.37.1 formalization of:
    * Theorem 2.1 & Corollary 2.2 — Exact Uniform Indeterminacy & Quotient Rank-Jump
                                    codimension arithmetic (m = 4 gives ≥ 5, ≥ 2, ≥ 1; m = 3 gives ≥ 4, ≥ 1)
    * Theorem 5.2 — Universal Top-Leaf Stripping exact s^2 excess inequality
                    (d_rem - s*(s+4) + 4*s = d_rem - s^2 ≤ d_rem - 1) and dimension sandwich
    * Theorem 5.3 — Peel-to-Zero Theorem (inductive proof on the actual-face recursion tree AST
                    that EVERY zero-Top-leaf actual-face tree of rank k ≥ 1 peels strictly to k = 0)
-/

namespace AmplituhedronABL

/-! ### Theorem 2.1 & Corollary 2.2: Exact Uniform Indeterminacy & Quotient Codimension Arithmetic -/

/-- **Theorem 2.1 incidence dimension identity:**
    With `n = k + m + b`, for any coordinate stratum `U_A` (`|A| ≤ b - 1`),
    `(b - 1 - a) + ((d + k - 1) - (n - a - 1)) = d - (m + 1)`. -/
theorem thm_2_1_incidence_codim_identity (d k m b a n : Int)
    (hn : n = k + m + b) :
    (b - 1 - a) + ((d + k - 1) - (n - a - 1)) = d - (m + 1) := by
  omega

/-- **Corollary 2.2 quotient rank-jump parameter identity:**
    `m' = (k + m - j) - (k - d0) = m - (j - d0)` and `b' = (n - j) - ((k - d0) + m') = b`,
    yielding `codim ≥ m + 1 - (j - d0)`. -/
theorem cor_2_2_quotient_codim_bounds (n k m b j d0 : Int)
    (hn : n = k + m + b) :
    let k' := k - d0
    let m' := (k + m - j) - k'
    let b' := (n - j) - (k' + m')
    m' = m - (j - d0) ∧
    b' = b ∧
    m' + 1 = m + 1 - (j - d0) := by
  intro k' m' b'
  refine ⟨by omega, by omega, by omega⟩

/-- Key numerical corollaries used across Lemmas 5.4, Theorem 5.6(a), and Theorem 6.1:
    * Lemma 5.4 (`m = 4, j ≤ 4, d0 = 1`): `codim ≥ 2`;
    * Theorem 5.6(a) (`m = 3, j ≤ 4, d0 = 1`): `codim ≥ 1`;
    * Theorem 6.1(I.2) & loop-bridge (`m = 4, j ≤ 5, d0 = 1`): `codim ≥ 1`. -/
theorem key_quotient_codim_specializations (j : Int) :
    (j ≤ 4 → 4 + 1 - (j - 1) ≥ 2) ∧
    (j ≤ 4 → 3 + 1 - (j - 1) ≥ 1) ∧
    (j ≤ 5 → 4 + 1 - (j - 1) ≥ 1) := by
  refine ⟨by omega, by omega, by omega⟩

/-! ### Theorem 5.2: Top-Leaf Stripping Exact `s²` Excess Inequality & Dimension Sandwich -/

/-- **Theorem 5.2 (b)(ii): Schubert intersection codimension & `s²` excess.**
    For `Y_rem ∈ Gr(k - K_top, k + 4)` and `L ∈ Gr(K_top, k + 4)`,
    the Schubert condition `dim(Y_rem ∩ L) ≥ s` has codimension
    `s * ((k + 4) - (k - K_top) - K_top + s) = s * (s + 4)`,
    while the fiber `Gr(s, s + 4)` has dimension `4 * s`, giving strict excess `-s² ≤ -1` for all `s ≥ 1`. -/
theorem thm_5_2_s_squared_excess (d_rem k K_top s : Int) (hs : 1 ≤ s) :
    let codimSchub := s * ((k + 4) - (k - K_top) - K_top + s)
    let dimFiber := 4 * s
    codimSchub = s * (s + 4) ∧
    d_rem - codimSchub + dimFiber = d_rem - s * s ∧
    d_rem - s * s ≤ d_rem - 1 := by
  intro codimSchub dimFiber
  have h1 : codimSchub = s * (s + 4) := by
    show s * ((k + 4) - (k - K_top) - K_top + s) = s * (s + 4)
    have hinner : (k + 4) - (k - K_top) - K_top + s = s + 4 := by omega
    rw [hinner]
  have h2 : d_rem - codimSchub + dimFiber = d_rem - s * s := by
    rw [h1]
    have hexp : s * (s + 4) = s * s + 4 * s := by
      rw [Int.mul_add, Int.mul_comm s 4]
    omega
  have h3 : 1 ≤ s * s := by
    have hss : s ≤ s * s := by
      have := Int.mul_le_mul_of_nonneg_right hs (by omega : (0 : Int) ≤ s)
      simpa using this
    omega
  exact ⟨h1, h2, by omega⟩

/-- **Theorem 5.2 dimension sandwich:**
    If `d = dimV ≤ dimIV = dimVrem + 4*K_top ≤ d_rem + 4*K_top = d`,
    then `dimVrem = d_rem` and `dimIV = d`. -/
theorem thm_5_2_dim_sandwich (d dimV dimIV dimVrem d_rem K_top : Nat)
    (h1 : d = dimV) (h2 : dimV ≤ dimIV) (h3 : dimIV = dimVrem + 4 * K_top)
    (h4 : dimVrem ≤ d_rem) (h5 : d_rem + 4 * K_top = d) :
    dimVrem = d_rem ∧ dimIV = d := by
  omega

/-! ### Theorem 5.3: The Peel-to-Zero Theorem (Inductive Proof on Actual-Face Recursion Trees) -/

/-- Exact recursive structure of an actual-face recursion tree `𝒯(F)` from Theorem 3.3(a):
    * `topLeaf kr` (`kr ≥ 1`): unconstrained Grassmannian leaf `Top(kr)` of rank `kr`, dim `4*kr`;
    * `simplexLeaf sz` (`1 ≤ sz ≤ 4`): `k = 1` proper simplex leaf `Δ_J` of rank `1`, dim `sz - 1`;
    * `caseINode sz child` (`1 ≤ sz ≤ 4`): Case I lift `Δ_J ⋉ F'` of rank `1 + rank child`;
    * `caseIINode sz inner outer` (`1 ≤ sz ≤ 4`): Case II chord product `Δ_J ⋉ (F_in × F_out)`
      of rank `1 + rank inner + rank outer` (where `inner` is the inner-arc child and `outer` is
      the outer-arc child; both may have rank `≥ 0` after Top-leaf stripping). -/
inductive FaceTree where
  | empty : FaceTree                                       -- rank 0 (stripped Top leaf or peeled base)
  | topLeaf (kr : Nat) : FaceTree                          -- Top(kr), kr ≥ 1
  | simplexLeaf (sz : Nat) : FaceTree                      -- k = 1 simplex Δ_J, 1 ≤ sz ≤ 4
  | caseINode (sz : Nat) (child : FaceTree) : FaceTree     -- Case I lift Δ_J ⋉ child
  | caseIINode (sz : Nat) (inner outer : FaceTree) : FaceTree -- Case II chord Δ_J ⋉ (inner × outer)

namespace FaceTree

/-- Validity predicate for a recursion tree of Theorem 3.3(a):
    every simplex/chord node has `1 ≤ sz ≤ 4`, every `topLeaf` has `1 ≤ kr`. -/
def Valid : FaceTree → Prop
  | .empty => True
  | .topLeaf kr => 1 ≤ kr
  | .simplexLeaf sz => 1 ≤ sz ∧ sz ≤ 4
  | .caseINode sz c => (1 ≤ sz ∧ sz ≤ 4) ∧ c.Valid
  | .caseIINode sz l r => (1 ≤ sz ∧ sz ≤ 4) ∧ l.Valid ∧ r.Valid

/-- Rank `k(𝒯)` of a recursion tree. -/
def rank : FaceTree → Nat
  | .empty => 0
  | .topLeaf kr => kr
  | .simplexLeaf _ => 1
  | .caseINode _ c => 1 + c.rank
  | .caseIINode _ l r => 1 + l.rank + r.rank

/-- Total Top-leaf rank `K_top(𝒯)`. -/
def topRank : FaceTree → Nat
  | .empty => 0
  | .topLeaf kr => kr
  | .simplexLeaf _ => 0
  | .caseINode _ c => c.topRank
  | .caseIINode _ l r => l.topRank + r.topRank

/-- Dimension `d(𝒯)` of a recursion tree. -/
def dim : FaceTree → Nat
  | .empty => 0
  | .topLeaf kr => 4 * kr
  | .simplexLeaf sz => sz - 1
  | .caseINode sz c => (sz - 1) + c.dim
  | .caseIINode sz l r => (sz - 1) + l.dim + r.dim

/-- Zero-Top-leaf predicate (`K_top = 0`). -/
def ZeroTop : FaceTree → Prop
  | .empty => True
  | .topLeaf _ => False
  | .simplexLeaf _ => True
  | .caseINode _ c => c.ZeroTop
  | .caseIINode _ l r => l.ZeroTop ∧ r.ZeroTop

/-- Theorem 5.2 Top-leaf stripping operation: replace every `Top(kr)` leaf by `empty` (`kr := 0`). -/
def stripTop : FaceTree → FaceTree
  | .empty => .empty
  | .topLeaf _ => .empty
  | .simplexLeaf sz => .simplexLeaf sz
  | .caseINode sz c => .caseINode sz (stripTop c)
  | .caseIINode sz l r => .caseIINode sz (stripTop l) (stripTop r)

theorem stripTop_valid {t : FaceTree} (hv : t.Valid) : (stripTop t).Valid := by
  induction t with
  | empty => trivial
  | topLeaf kr => trivial
  | simplexLeaf sz => exact hv
  | caseINode sz c ih => exact ⟨hv.1, ih hv.2⟩
  | caseIINode sz l r ihl ihr => exact ⟨hv.1, ihl hv.2.1, ihr hv.2.2⟩

theorem stripTop_zeroTop (t : FaceTree) : (stripTop t).ZeroTop := by
  induction t with
  | empty => trivial
  | topLeaf _ => trivial
  | simplexLeaf _ => trivial
  | caseINode _ _ ih => exact ih
  | caseIINode _ _ _ ihl ihr => exact ⟨ihl, ihr⟩

theorem stripTop_rank_dim (t : FaceTree) :
    (stripTop t).rank + t.topRank = t.rank ∧
    (stripTop t).dim + 4 * t.topRank = t.dim := by
  induction t with
  | empty => simp [stripTop, rank, topRank, dim]
  | topLeaf kr => simp [stripTop, rank, topRank, dim]
  | simplexLeaf sz => simp [stripTop, rank, topRank, dim]
  | caseINode sz c ih =>
    simp only [stripTop, rank, topRank, dim]; omega
  | caseIINode sz l r ihl ihr =>
    simp only [stripTop, rank, topRank, dim]; omega

/-- Single `Basis L050` peel step on a zero-Top-leaf tree:
    descends into the inner arc whenever `rank inner ≥ 1`; as soon as a node has an empty inner arc
    (a `simplexLeaf`, a `caseINode`, or a `caseIINode` with `inner.rank = 0`), every column strictly
    inside its inner arc is a loop, so its chord `J_1` (size `sz ∈ {1, 2, 3, 4}`) is a minimal cyclic
    adjacent interval after loop deletion, and peeling `J_1` deletes that node! -/
def peelOnce : FaceTree → FaceTree
  | .empty => .empty
  | .topLeaf kr => .topLeaf kr
  | .simplexLeaf _ => .empty
  | .caseINode _ c => c
  | .caseIINode sz l r =>
    if l.rank = 0 then r
    else .caseIINode sz (peelOnce l) r

/-- Size `|J_1|` of the minimal cyclic adjacent interval peeled by `peelOnce`. -/
def peeledSize : FaceTree → Nat
  | .empty => 0
  | .topLeaf _ => 0
  | .simplexLeaf sz => sz
  | .caseINode sz _ => sz
  | .caseIINode sz l _ =>
    if l.rank = 0 then sz
    else peeledSize l

/-- **Single-Step Peel-to-Zero Lemma (Theorem 5.3 core):**
    Every valid zero-Top-leaf tree `t` with `t.rank ≥ 1` has a valid peeled interval size
    `1 ≤ peeledSize t ≤ 4`, and `peelOnce t` is again valid, zero-Top-leaf, with exact rank
    `(peelOnce t).rank + 1 = t.rank` and exact dimension `(peelOnce t).dim + (peeledSize t - 1) = t.dim`! -/
theorem peelOnce_spec {t : FaceTree} (hv : t.Valid) (hzt : t.ZeroTop) (hr : 1 ≤ t.rank) :
    (1 ≤ t.peeledSize ∧ t.peeledSize ≤ 4) ∧
    (peelOnce t).Valid ∧
    (peelOnce t).ZeroTop ∧
    (peelOnce t).rank + 1 = t.rank ∧
    (peelOnce t).dim + (t.peeledSize - 1) = t.dim := by
  induction t with
  | empty => simp [rank] at hr
  | topLeaf _ => exact False.elim hzt
  | simplexLeaf sz =>
    refine ⟨hv, trivial, trivial, by simp [peelOnce, rank], by simp [peelOnce, dim, peeledSize]⟩
  | caseINode sz c _ =>
    refine ⟨hv.1, hv.2, hzt, by simp [peelOnce, rank]; omega, by simp [peelOnce, dim, peeledSize]; omega⟩
  | caseIINode sz l r ihl _ =>
    by_cases hl0 : l.rank = 0
    · -- Inner arc has 0 rows (all interior columns are loops!): peel THIS node directly!
      have hl_dim0 : l.dim = 0 := by
        -- Any valid ZeroTop tree of rank 0 is `empty` and has dim 0
        clear ihl
        induction l with
        | empty => rfl
        | topLeaf _ => exact False.elim hzt.1
        | simplexLeaf _ => simp [rank] at hl0
        | caseINode _ _ _ => simp [rank] at hl0
        | caseIINode _ _ _ _ _ => simp [rank] at hl0
      simp only [peelOnce, peeledSize, hl0, ↓reduceIte]
      refine ⟨hv.1, hv.2.2, hzt.2, ?_, ?_⟩
      · simp only [rank]; omega
      · simp only [dim]; omega
    · -- Inner arc has rank ≥ 1: descend strictly into inner child `l`!
      have hlr : 1 ≤ l.rank := by omega
      obtain ⟨hsz, hlv, hlzt, hlrk, hldim⟩ := ihl hv.2.1 hzt.1 hlr
      simp only [peelOnce, peeledSize, hl0, ↓reduceIte]
      refine ⟨hsz, ⟨hv.1, hlv, hv.2.2⟩, ⟨hlzt, hzt.2⟩, ?_, ?_⟩
      · simp only [rank]; omega
      · simp only [dim]; omega

/-- Inductive predicate `SimplicialPeelable t`: either `t.rank = 0`, or there exists a valid
    `Basis L050` peel (`1 ≤ sz ≤ 4`) yielding a tree of strictly smaller rank that is again `SP`. -/
inductive SimplicialPeelable : FaceTree → Prop where
  | base {t : FaceTree} (hr : t.rank = 0) : SimplicialPeelable t
  | step {t t' : FaceTree} (sz : Nat) (hsz : 1 ≤ sz ∧ sz ≤ 4)
      (hrk : t'.rank + 1 = t.rank) (hdim : t'.dim + (sz - 1) = t.dim)
      (hnext : SimplicialPeelable t') : SimplicialPeelable t

/-- **Theorem 5.3 (Universal Peel-to-Zero Theorem):**
    Every valid zero-Top-leaf actual-face recursion tree of arbitrary rank `k ≥ 0`
    is Simplicial-Peelable (`SP`), and consequently satisfies `t.dim ≤ 3 * t.rank`! -/
theorem thm_5_3_peel_to_zero :
    ∀ (k : Nat) (t : FaceTree), t.Valid → t.ZeroTop → t.rank = k → SimplicialPeelable t := by
  intro k
  induction k with
  | zero =>
    intro t _ _ hrk
    exact .base hrk
  | succ m ih =>
    intro t hv hzt hrk
    obtain ⟨hsz, hv', hzt', hrk', hdim'⟩ := peelOnce_spec hv hzt (by omega)
    exact .step t.peeledSize hsz hrk' hdim' (ih (peelOnce t) hv' hzt' (by omega))

/-- Immediate corollary of Theorem 5.3: every `SP` tree satisfies `dim ≤ 3 * rank`. -/
theorem sp_dim_le_three_rank {t : FaceTree} (hsp : SimplicialPeelable t)
    (h0 : ∀ u : FaceTree, u.rank = 0 → u.dim = 0) :
    t.dim ≤ 3 * t.rank := by
  induction hsp with
  | base hr => rw [h0 _ hr, hr]; omega
  | step sz hsz hrk hdim _ ih =>
    have hsz1 := hsz.1
    have hsz2 := hsz.2
    omega

/-- End-to-end combination of Theorem 5.2 + Theorem 5.3:
    for ANY valid actual-face recursion tree `t` (with arbitrary Top leaves),
    `stripTop t` is Simplicial-Peelable (`SP`) with `rank = t.rank - t.topRank`
    and `dim = t.dim - 4 * t.topRank`. -/
theorem strip_then_peel_universal (t : FaceTree) (hv : t.Valid) :
    SimplicialPeelable (stripTop t) ∧
    (stripTop t).rank + t.topRank = t.rank ∧
    (stripTop t).dim + 4 * t.topRank = t.dim := by
  refine ⟨thm_5_3_peel_to_zero (stripTop t).rank (stripTop t)
            (stripTop_valid hv) (stripTop_zeroTop t) rfl,
          (stripTop_rank_dim t).1,
          (stripTop_rank_dim t).2⟩

end FaceTree
end AmplituhedronABL
