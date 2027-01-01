import Mathlib
import Vendor.Whole.Dec31.ThesisCh5.GraphTriple
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.5.10: the zero modes of the Brandt-graph Dirac operator

Work list items 257, 265. On the chapter's Hilbert space `𝒦 = ℓ²(V) ⊕ ℓ²(E⃗)` with the 38 oriented support edges
`E⃗ = {(i, j) : i ≠ j, B_ij ≠ 0}` (`GraphTriple.oriented_edges`), `𝒟 = [[0, d*], [d, 0]]` has kernel `ker d ⊕ ker d*`.

**Why 25.** `ker d` is the functions constant along every edge, i.e. constant on each connected component; the support graph
of `B₂(167)` is connected (an explicit spanning tree rooted at the class `j = 1728`, `connected`), so `ker d` is the photon line
(`ker_dE`), `rank d = 14` (`rank_dE`). The weighted adjoint `d*` differs from `dᵀ` by the invertible diagonals `diag(1/m)` and
`diag(c/2)`, so it has the same rank (`rank_dstarE`), and its kernel on the 38 oriented edges has dimension `38 − 14 = 24`
(`finrank_ker_dstarE`). Hence `dim ker 𝒟 = 1 + 24 = 25`, the chapter's count: the constant (the photon, the vacuum of
`H = d*d`) and 24 edge modes. (24 counts the oriented edge space: each undirected edge appears twice; the undirected cycle rank
is 5, work-list item 16.)

**In the tree before this file.** Nothing on the connectivity or the cycle space of the 2-isogeny graph at 167 (searched the
declaration index for connected, spanning tree, cycle space, incidence rank). The ranks use Mathlib's rank–nullity
(`LinearMap.finrank_range_add_finrank_ker`), `Matrix.rank_transpose` and `Matrix.rank_mul_eq_left_of_isUnit_det`.
-/

namespace RH.ThesisCh5.Triple

open Matrix
open RH.Thesis.Framework.Brandt (B167)

/-- The 38 oriented non-loop support edges of `B₂(167)`. -/
abbrev Edge := {e : Fin 15 × Fin 15 // e.1 ≠ e.2 ∧ B167 e.1 e.2 ≠ 0}

theorem card_edge : Fintype.card Edge = 38 := by
  rw [Fintype.card_subtype]; exact oriented_edges

/-- The incidence restricted to the support edges. -/
def dE : Matrix Edge (Fin 15) ℚ := fun e i => incid (Fin 15) ℚ e.1 i

theorem dE_mulVec (f : Fin 15 → ℚ) (e : Edge) : (dE *ᵥ f) e = f e.1.2 - f e.1.1 := by
  simp only [Matrix.mulVec, dotProduct, dE, incid, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A spanning tree of the support graph, rooted at class 0 (`j = 1728`): parent and depth (breadth-first). -/
def treeParent : Fin 15 → Fin 15 := ![0, 0, 1, 1, 3, 4, 3, 6, 4, 2, 9, 2, 9, 8, 10]
def treeDepth : Fin 15 → ℕ := ![0, 1, 2, 2, 3, 4, 3, 4, 4, 3, 4, 3, 4, 5, 5]

theorem tree_facts : ∀ i : Fin 15, i ≠ 0 →
    (i ≠ treeParent i ∧ B167 i (treeParent i) ≠ 0) ∧ treeDepth (treeParent i) < treeDepth i := by
  decide

/-- **The 2-isogeny graph at 167 is connected**: a function constant along every support edge is constant. -/
theorem connected (f : Fin 15 → ℚ) (hf : ∀ e : Edge, f e.1.2 = f e.1.1) : ∀ i, f i = f 0 := by
  intro i
  induction h : treeDepth i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : i = 0
    · rw [hi]
    · obtain ⟨⟨hne, hB⟩, hlt⟩ := tree_facts i hi
      have := hf ⟨(i, treeParent i), hne, hB⟩
      simp only at this
      rw [← this]
      exact ih _ (h ▸ hlt) _ rfl

/-- **`ker d` is the photon line.** -/
theorem ker_dE : LinearMap.ker (Matrix.toLin' dE) = Submodule.span ℚ {fun _ => (1 : ℚ)} := by
  ext f
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨f 0, ?_⟩
    have hf : ∀ e : Edge, f e.1.2 = f e.1.1 := by
      intro e
      have := congrFun h e
      rw [dE_mulVec] at this
      simpa [sub_eq_zero] using this
    funext i; simp [connected f hf i]
  · rintro ⟨a, rfl⟩
    funext e
    rw [dE_mulVec]; simp

theorem finrank_ker_dE : Module.finrank ℚ (LinearMap.ker (Matrix.toLin' dE)) = 1 := by
  rw [ker_dE, finrank_span_singleton]; intro h; have := congrFun h 0; simp at this

/-- **`rank d = 14`.** -/
theorem rank_dE : dE.rank = 14 := by
  have h : Module.finrank ℚ (LinearMap.range (Matrix.toLin' dE)) +
      Module.finrank ℚ (LinearMap.ker (Matrix.toLin' dE)) = 15 := by
    have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' dE)
    rwa [Module.finrank_fin_fun] at this
  have hk : Module.finrank ℚ (LinearMap.ker (Matrix.toLin' dE)) = 1 := finrank_ker_dE
  show Module.finrank ℚ (LinearMap.range (Matrix.toLin' dE)) = 14
  omega

/-- The weighted adjoint on the support edges, `d* = diag(1/m) dᵀ diag(c/2)`. -/
def dstarE : Matrix (Fin 15) Edge ℚ :=
  Matrix.diagonal (fun i => (massQ i)⁻¹) * dEᵀ *
    Matrix.diagonal (fun e : Edge => conductance massQ RH.Exchange167.B2Q e.1 / 2)

theorem conductance_ne_zero (e : Edge) : conductance massQ RH.Exchange167.B2Q e.1 / 2 ≠ 0 := by
  have hB : (B167 e.1.1 e.1.2 : ℚ) ≠ 0 := by exact_mod_cast e.2.2
  simp only [conductance, RH.Exchange167.B2Q, Matrix.map_apply]
  exact div_ne_zero (mul_ne_zero (massQ_ne_zero _) hB) two_ne_zero

/-- **`rank d* = 14`**: the diagonals are invertible. -/
theorem rank_dstarE : dstarE.rank = 14 := by
  rw [dstarE, Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_mul_eq_right_of_isUnit_det,
    Matrix.rank_transpose, rank_dE]
  · simp [Matrix.det_diagonal, Finset.prod_ne_zero_iff, massQ_ne_zero]
  · simp only [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun e _ => conductance_ne_zero e

/-- **`dim ker d* = 24`**, so `dim ker 𝒟 = 1 + 24 = 25` on the 53-dimensional `𝒦`. -/
theorem finrank_ker_dstarE : Module.finrank ℚ (LinearMap.ker (Matrix.toLin' dstarE)) = 24 := by
  have h : Module.finrank ℚ (LinearMap.range (Matrix.toLin' dstarE)) +
      Module.finrank ℚ (LinearMap.ker (Matrix.toLin' dstarE)) = 38 := by
    have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' dstarE)
    rwa [Module.finrank_fintype_fun_eq_card, card_edge] at this
  have hr : Module.finrank ℚ (LinearMap.range (Matrix.toLin' dstarE)) = 14 := rank_dstarE
  omega

/-- The chapter's count, as the sum of the two kernels: `1 + 24 = 25`, on `15 + 38 = 53` dimensions. -/
theorem dirac_zero_modes :
    Module.finrank ℚ (LinearMap.ker (Matrix.toLin' dE)) + Module.finrank ℚ (LinearMap.ker (Matrix.toLin' dstarE)) = 25 ∧
    Fintype.card (Fin 15) + Fintype.card Edge = 53 := by
  rw [finrank_ker_dE, finrank_ker_dstarE, card_edge]; simp

end RH.ThesisCh5.Triple
