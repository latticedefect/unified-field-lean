import Vendor.Whole.Dec29.DeuringCount.PZTriangles

/-!
# The tree `T⁺` and the telescoping sum

`T⁺` is the set of `γ = (a b; c d) ∈ SL₂(ℤ)` with `c, d ≥ 1` and `−d ≤ b ≤ −1` (the words in `S, U` starting with `U`
and ending in `U` or `U²`). Its root is `U = (0 −1; 1 1)`, and every other element has exactly one parent: `δT⁻¹` if
`c < d`, `δT'⁻¹` if `d < c` (the Stern–Brocot tree on the bottom rows `(c, d)`).

* `inTP_mulT`, `inTP_mulT'`: the children of a node are nodes;
* `eq_U_of_inTP`, `inTP_parentT`, `inTP_parentT'`: the parents;
* `det_fg`: `cg − df = y`, so a cone that contains `P` has `c² − cd + d² ≤ y` (`le_of_kPlus_ne_zero`);
* **`sum_TP_wt`**: `Σ_{γ ∈ T⁺} (wt(γ) + wt(γS)) = κ⁺(U)` at every point `(x, y)`, `y ≥ 1`: the triangles below `U`
  tile the cone `C(U) = {0 ≤ x ≤ y − 1}` with the weights of Popa–Zagier's Theorem 4. Summing `cone_step` over the tree
  telescopes.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace RH.DeuringCount

/-- `γ ∈ T⁺`: `ad − bc = 1`, `c, d ≥ 1`, `−d ≤ b ≤ −1`. -/
def inTP (γ : Quad) : Prop :=
  γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1 = 1 ∧ 1 ≤ γ.2.2.1 ∧ 1 ≤ γ.2.2.2 ∧ -γ.2.2.2 ≤ γ.2.1 ∧ γ.2.1 ≤ -1

instance (γ : Quad) : Decidable (inTP γ) := by unfold inTP; infer_instance

/-- The nodes of `T⁺` with `c, d ≤ N`. -/
def TP (N : ℕ) : Finset Quad :=
  ((Icc (-(N : ℤ)) 0) ×ˢ (Icc (-(N : ℤ)) (-1)) ×ˢ (Icc (1 : ℤ) N) ×ˢ (Icc (1 : ℤ) N)).filter inTP

/-- The root `U = (0 −1; 1 1)`. -/
def rootU : Quad := (0, -1, 1, 1)

theorem a_bounds {γ : Quad} (h : inTP γ) : γ.1 ≤ 0 ∧ -γ.2.2.1 < γ.1 := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hdet, hc, hd, hb1, hb2⟩ := h
  simp only at hdet hc hd hb1 hb2 ⊢
  constructor <;> nlinarith

theorem mem_TP {N : ℕ} {γ : Quad} : γ ∈ TP N ↔ inTP γ ∧ γ.2.2.1 ≤ N ∧ γ.2.2.2 ≤ N := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [TP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, -, ⟨-, hc⟩, -, hd⟩, h⟩
    exact ⟨h, hc, hd⟩
  · rintro ⟨h, hc, hd⟩
    have ha := a_bounds h
    refine ⟨?_, h⟩
    obtain ⟨hdet, hc1, hd1, hb1, hb2⟩ := h
    dsimp only at ha hc1 hd1 hb1 hb2 hc hd hdet ⊢
    exact ⟨⟨by omega, ha.1⟩, ⟨by omega, hb2⟩, ⟨hc1, hc⟩, hd1, hd⟩

theorem inTP_rootU : inTP rootU := by
  unfold inTP rootU; decide

theorem inTP_mulT {γ : Quad} (h : inTP γ) : inTP (mulT γ) := by
  have ha := a_bounds h
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hdet, hc, hd, hb1, hb2⟩ := h
  dsimp only [inTP, mulT] at ha hdet hc hd hb1 hb2 ⊢
  refine ⟨by linear_combination hdet, hc, by omega, by omega, by omega⟩

theorem inTP_mulT' {γ : Quad} (h : inTP γ) : inTP (mulT' γ) := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hdet, hc, hd, hb1, hb2⟩ := h
  dsimp only [inTP, mulT'] at hdet hc hd hb1 hb2 ⊢
  refine ⟨by linear_combination hdet, by omega, hd, hb1, hb2⟩

/-- A node with `c = d` is the root. -/
theorem eq_U_of_inTP {γ : Quad} (h : inTP γ) (hcd : γ.2.2.1 = γ.2.2.2) : γ = rootU := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hdet, hc, hd, hb1, hb2⟩ := h
  simp only at hdet hc hd hb1 hb2 hcd
  subst hcd
  have h1 : c * (a - b) = 1 := by linear_combination hdet
  have hc1 : c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> omega
  subst hc1
  simp only [one_mul] at h1
  simp only [rootU, Prod.mk.injEq, and_true]
  omega

/-- The parent `δT⁻¹ = (a b−a; c d−c)` of a node with `c < d`. -/
def parentT (δ : Quad) : Quad := (δ.1, δ.2.1 - δ.1, δ.2.2.1, δ.2.2.2 - δ.2.2.1)
/-- The parent `δT'⁻¹ = (a−b b; c−d d)` of a node with `d < c`. -/
def parentT' (δ : Quad) : Quad := (δ.1 - δ.2.1, δ.2.1, δ.2.2.1 - δ.2.2.2, δ.2.2.2)

theorem mulT_parentT (δ : Quad) : mulT (parentT δ) = δ := by
  obtain ⟨a, b, c, d⟩ := δ; simp [mulT, parentT]
theorem mulT'_parentT' (δ : Quad) : mulT' (parentT' δ) = δ := by
  obtain ⟨a, b, c, d⟩ := δ; simp [mulT', parentT']

theorem inTP_parentT {δ : Quad} (h : inTP δ) (hcd : δ.2.2.1 < δ.2.2.2) : inTP (parentT δ) := by
  have ha := a_bounds h
  obtain ⟨a, b, c, d⟩ := δ
  obtain ⟨hdet, hc, hd, hb1, hb2⟩ := h
  dsimp only [inTP, parentT] at ha hdet hc hd hb1 hb2 hcd ⊢
  have hbd : b ≠ -d := by
    intro hb; subst hb
    have : d * (a + c) = 1 := by linear_combination hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> omega
  refine ⟨by linear_combination hdet, hc, by omega, ?_, ?_⟩
  · -- `a − b ≤ d − c`, i.e. `1 ≤ (d − c)(d + b)`
    have hpos : 1 ≤ (d - c) * (d + b) := by
      have h1 : 1 ≤ d - c := by omega
      have h2 : 1 ≤ d + b := by omega
      nlinarith
    nlinarith
  · -- `a − b ≥ 1`
    nlinarith

theorem inTP_parentT' {δ : Quad} (h : inTP δ) (hcd : δ.2.2.2 < δ.2.2.1) : inTP (parentT' δ) := by
  obtain ⟨a, b, c, d⟩ := δ
  obtain ⟨hdet, hc, hd, hb1, hb2⟩ := h
  dsimp only [inTP, parentT'] at hdet hc hd hb1 hb2 hcd ⊢
  exact ⟨by linear_combination hdet, by omega, hd, hb1, hb2⟩

/-- **`cg − df = y`.** -/
theorem det_fg (x y : ℤ) {γ : Quad} (hdet : γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1 = 1) :
    γ.2.2.1 * gCoord x y γ - γ.2.2.2 * fCoord x y γ = y := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [fCoord, gCoord] at hdet ⊢
  linear_combination y * hdet

/-- A cone `C(γ)`, `γ ∈ T⁺`, that contains `(x, y)` has `c, d ≤ y`. -/
theorem le_of_kPlus_ne_zero (x y : ℤ) {γ : Quad} (h : inTP γ) (hk : kPlus x y γ ≠ 0) :
    γ.2.2.1 ≤ y ∧ γ.2.2.2 ≤ y := by
  have hdy := det_fg x y h.1
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨-, hc, hd, -, -⟩ := h
  dsimp only at hc hd hdy ⊢
  unfold kPlus plusW at hk
  dsimp only at hk
  generalize fCoord x y (a, b, c, d) = f at hk hdy
  generalize gCoord x y (a, b, c, d) = g at hk hdy
  by_cases h1 : d + f ≤ c ∧ c ≤ g
  · obtain ⟨hBA, hAC⟩ := h1
    have e1 : c * c ≤ c * g := mul_le_mul_of_nonneg_left hAC (by omega)
    have e2 : d * f ≤ d * (c - d) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have key : c ^ 2 - c * d + d ^ 2 ≤ y := by nlinarith
    have k1 : 0 ≤ c * (d - 1) := mul_nonneg (by omega) (by omega)
    have k2 : 0 ≤ d * (c - 1) := mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith [sq_nonneg (c - d)]
  · rw [if_neg h1] at hk; exact absurd rfl hk

/-- The terms of `cone_step` at a node are each at most its cone weight. -/
theorem wt_le_kPlus (x y : ℤ) {γ : Quad} (h : inTP γ) :
    wt x y γ + wt x y (mulS γ) ≤ kPlus x y γ ∧ kPlus x y (mulT γ) ≤ kPlus x y γ ∧
      kPlus x y (mulT' γ) ≤ kPlus x y γ := by
  have := cone_step x y γ h.2.1 h.2.2.1
  omega

/-- **The triangles below the root tile `C(U)`**: `Σ_{γ ∈ T⁺} (wt(γ) + wt(γS)) = κ⁺(U)`, for every box `N ≥ y`. -/
theorem sum_TP_wt (x y : ℤ) (hy : 1 ≤ y) (N : ℕ) (hN : y ≤ N) :
    ∑ γ ∈ TP N, (wt x y γ + wt x y (mulS γ)) = kPlus x y rootU := by
  have hNpos : (1 : ℤ) ≤ N := le_trans hy hN
  -- summing one step down the tree
  have hstep : ∑ γ ∈ TP N, kPlus x y γ = ∑ γ ∈ TP N, (wt x y γ + wt x y (mulS γ)) +
      ∑ γ ∈ TP N, kPlus x y (mulT γ) + ∑ γ ∈ TP N, kPlus x y (mulT' γ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have h := (mem_TP.1 hγ).1
    rw [cone_step x y γ h.2.1 h.2.2.1]
  -- the nodes are the root and the children
  have hsplit : ∑ γ ∈ TP N, kPlus x y γ = kPlus x y rootU +
      ∑ γ ∈ (TP N).filter (fun γ => γ.2.2.1 < γ.2.2.2), kPlus x y γ +
      ∑ γ ∈ (TP N).filter (fun γ => γ.2.2.2 < γ.2.2.1), kPlus x y γ := by
    have hU : rootU ∈ TP N := mem_TP.2 ⟨inTP_rootU, by simp [rootU]; omega, by simp [rootU]; omega⟩
    rw [← Finset.sum_filter_add_sum_filter_not (TP N) (fun γ => γ.2.2.1 < γ.2.2.2)]
    rw [← Finset.sum_filter_add_sum_filter_not ((TP N).filter fun γ => ¬ γ.2.2.1 < γ.2.2.2)
      (fun γ => γ.2.2.2 < γ.2.2.1)]
    have hroot : ((TP N).filter fun γ => ¬ γ.2.2.1 < γ.2.2.2).filter (fun γ => ¬ γ.2.2.2 < γ.2.2.1) = {rootU} := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hγ, h1⟩, h2⟩
        exact eq_U_of_inTP (mem_TP.1 hγ).1 (by omega)
      · rintro rfl
        exact ⟨⟨hU, by simp [rootU]⟩, by simp [rootU]⟩
    have hfilt : ((TP N).filter fun γ => ¬ γ.2.2.1 < γ.2.2.2).filter (fun γ => γ.2.2.2 < γ.2.2.1) =
        (TP N).filter (fun γ => γ.2.2.2 < γ.2.2.1) := by
      rw [Finset.filter_filter]
      congr 1
      ext γ
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
    rw [hroot, hfilt, Finset.sum_singleton]
    ring
  -- the children by `T`
  have hT : ∑ γ ∈ TP N, kPlus x y (mulT γ) =
      ∑ γ ∈ (TP N).filter (fun γ => γ.2.2.1 < γ.2.2.2), kPlus x y γ := by
    refine Finset.sum_bij_ne_zero (fun γ _ _ => mulT γ) (fun γ hγ hne => ?_) (fun γ₁ _ _ γ₂ _ _ h => ?_)
      (fun δ hδ hne => ?_) (fun γ _ _ => rfl)
    · have h := (mem_TP.1 hγ).1
      have hc := inTP_mulT h
      have hb := le_of_kPlus_ne_zero x y hc hne
      refine Finset.mem_filter.2 ⟨mem_TP.2 ⟨hc, by omega, by omega⟩, ?_⟩
      show γ.2.2.1 < γ.2.2.1 + γ.2.2.2
      have := h.2.2.1; omega
    · obtain ⟨a₁, b₁, c₁, d₁⟩ := γ₁; obtain ⟨a₂, b₂, c₂, d₂⟩ := γ₂
      simp only [mulT, Prod.mk.injEq] at h ⊢; omega
    · obtain ⟨hδ, hlt⟩ := Finset.mem_filter.1 hδ
      obtain ⟨hδT, hc, hd⟩ := mem_TP.1 hδ
      refine ⟨parentT δ, mem_TP.2 ⟨inTP_parentT hδT hlt, ?_, ?_⟩, by rw [mulT_parentT]; exact hne, mulT_parentT δ⟩
      · exact hc
      · show δ.2.2.2 - δ.2.2.1 ≤ N
        have := hδT.2.1; omega
  -- the children by `T'`
  have hT' : ∑ γ ∈ TP N, kPlus x y (mulT' γ) =
      ∑ γ ∈ (TP N).filter (fun γ => γ.2.2.2 < γ.2.2.1), kPlus x y γ := by
    refine Finset.sum_bij_ne_zero (fun γ _ _ => mulT' γ) (fun γ hγ hne => ?_) (fun γ₁ _ _ γ₂ _ _ h => ?_)
      (fun δ hδ hne => ?_) (fun γ _ _ => rfl)
    · have h := (mem_TP.1 hγ).1
      have hc := inTP_mulT' h
      have hb := le_of_kPlus_ne_zero x y hc hne
      refine Finset.mem_filter.2 ⟨mem_TP.2 ⟨hc, by omega, by omega⟩, ?_⟩
      show γ.2.2.2 < γ.2.2.1 + γ.2.2.2
      have := h.2.1; omega
    · obtain ⟨a₁, b₁, c₁, d₁⟩ := γ₁; obtain ⟨a₂, b₂, c₂, d₂⟩ := γ₂
      simp only [mulT', Prod.mk.injEq] at h ⊢; omega
    · obtain ⟨hδ, hlt⟩ := Finset.mem_filter.1 hδ
      obtain ⟨hδT, hc, hd⟩ := mem_TP.1 hδ
      refine ⟨parentT' δ, mem_TP.2 ⟨inTP_parentT' hδT hlt, ?_, ?_⟩, by rw [mulT'_parentT']; exact hne,
        mulT'_parentT' δ⟩
      · show δ.2.2.1 - δ.2.2.2 ≤ N
        have := hδT.2.2.1; omega
      · exact hd
  rw [hsplit, hT, hT'] at hstep
  omega

end RH.DeuringCount
