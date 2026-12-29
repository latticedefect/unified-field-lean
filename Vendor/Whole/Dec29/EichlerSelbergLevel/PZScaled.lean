import Vendor.Whole.Dec29.DeuringCount.PZCore

/-!
# Popa–Zagier's triangles at the rational points `(x/D, y/D)`

`RH.DeuringCount` (PZTriangles, PZTree) tiles the cone `C(U)` by the triangles of the tree `T⁺` at the integer points
`(x, y)`. A right coset `(y x; 0 D)Γ` of determinant `n = yD` sits at the rational point `(x/D, y/D)`; multiplying the
triangle inequalities by `D`, the matrix `(y x; 0 D)γ` has the form `(Dc, Dd + f, g)` (`f = −cx − ay`, `g = −dx − by`),
so its weight is `wtD D x y γ = triW(Dc, Dd + f, g)`. The cone identities `plus_split`, `minus_split` are stated for all
integers and apply with `(Dc, Dd)` in place of `(c, d)`:

* `cone_plusD`, `cone_minusD`, `cone_stepD`: `κ⁺_D(γ) = wt_D(γ) + wt_D(γS) + κ⁺_D(γT) + κ⁺_D(γT')`;
* `le_of_kPlusD_ne_zero`: a cone of `T⁺` containing the point has `D(c² − cd + d²) ≤ y`, so `c, d ≤ y`;
* **`sum_TP_wtD`**: `Σ_{γ ∈ T⁺} (wt_D(γ) + wt_D(γS)) = κ⁺_D(U)`, the telescoping of `RH.DeuringCount.sum_TP_wt` at scale
  `D`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.DeuringCount

namespace RH.EichlerSelbergLevel

/-- `12 χ⁻` of `(y x; 0 D)γ`: the form `(Dc, Dd + f, g)`. -/
def wtD (D x y : ℤ) (γ : Quad) : ℕ := triW (D * γ.2.2.1) (D * γ.2.2.2 + fCoord x y γ) (gCoord x y γ)

/-- The weight of the cone `C(γ)` at `(x/D, y/D)`. -/
def kPlusD (D x y : ℤ) (γ : Quad) : ℕ := plusW (D * γ.2.2.1) (D * γ.2.2.2 + fCoord x y γ) (gCoord x y γ)

/-- The weight of the cone `C(γ')`, `γ' ∈ T⁻`, at `(x/D, y/D)`. -/
def kMinusD (D x y : ℤ) (γ : Quad) : ℕ := minusW (D * γ.2.2.1) (D * γ.2.2.2 + fCoord x y γ) (gCoord x y γ)

theorem cone_plusD (D x y : ℤ) (γ : Quad) (hc : 1 ≤ D * γ.2.2.1) :
    kPlusD D x y γ = wtD D x y γ + kMinusD D x y (mulS γ) := by
  have h := plus_split (D * γ.2.2.1) (D * γ.2.2.2) (fCoord x y γ) (gCoord x y γ) hc
  simp only [kPlusD, wtD, kMinusD, fCoord_mulS, gCoord_mulS]
  simp only [mulS, mul_neg]
  exact h

theorem cone_minusD (D x y : ℤ) (γ : Quad) (hd : 1 ≤ D * γ.2.2.2) :
    kMinusD D x y (mulS γ) = wtD D x y (mulS γ) + kPlusD D x y (mulT γ) + kPlusD D x y (mulT' γ) := by
  have h := minus_split (D * γ.2.2.1) (D * γ.2.2.2) (fCoord x y γ) (gCoord x y γ) hd
  simp only [kPlusD, wtD, kMinusD, fCoord_mulS, gCoord_mulS, fCoord_mulT, gCoord_mulT, fCoord_mulT', gCoord_mulT']
  simp only [mulS, mulT, mulT', mul_neg]
  rw [show D * (γ.2.2.1 + γ.2.2.2) + fCoord x y γ = D * γ.2.2.1 + D * γ.2.2.2 + fCoord x y γ by ring,
    show D * (γ.2.2.1 + γ.2.2.2) = D * γ.2.2.1 + D * γ.2.2.2 by ring]
  exact h

/-- **One step down the tree at `(x/D, y/D)`.** -/
theorem cone_stepD (D x y : ℤ) (hD : 1 ≤ D) (γ : Quad) (hc : 1 ≤ γ.2.2.1) (hd : 1 ≤ γ.2.2.2) :
    kPlusD D x y γ = wtD D x y γ + wtD D x y (mulS γ) + kPlusD D x y (mulT γ) + kPlusD D x y (mulT' γ) := by
  rw [cone_plusD D x y γ (by nlinarith), cone_minusD D x y γ (by nlinarith)]
  ring

/-- A cone `C(γ)`, `γ ∈ T⁺`, that contains `(x/D, y/D)` has `c, d ≤ y`. -/
theorem le_of_kPlusD_ne_zero (D x y : ℤ) (hD : 1 ≤ D) {γ : Quad} (h : inTP γ) (hk : kPlusD D x y γ ≠ 0) :
    γ.2.2.1 ≤ y ∧ γ.2.2.2 ≤ y := by
  have hdy := det_fg x y h.1
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨-, hc, hd, -, -⟩ := h
  dsimp only at hc hd hdy ⊢
  unfold kPlusD plusW at hk
  dsimp only at hk
  generalize fCoord x y (a, b, c, d) = f at hk hdy
  generalize gCoord x y (a, b, c, d) = g at hk hdy
  by_cases h1 : D * d + f ≤ D * c ∧ D * c ≤ g
  · obtain ⟨hBA, hAC⟩ := h1
    have e1 : c * (D * c) ≤ c * g := mul_le_mul_of_nonneg_left hAC (by omega)
    have e2 : d * f ≤ d * (D * c - D * d) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have key : D * (c ^ 2 - c * d + d ^ 2) ≤ y := by nlinarith
    have q1 : c ≤ c ^ 2 - c * d + d ^ 2 := by nlinarith [sq_nonneg (c - d)]
    have q2 : d ≤ c ^ 2 - c * d + d ^ 2 := by nlinarith [sq_nonneg (c - d)]
    have q3 : c ^ 2 - c * d + d ^ 2 ≤ D * (c ^ 2 - c * d + d ^ 2) := by nlinarith
    constructor <;> linarith
  · rw [if_neg h1] at hk; exact absurd rfl hk

theorem wt_le_kPlusD (D x y : ℤ) (hD : 1 ≤ D) {γ : Quad} (h : inTP γ) :
    wtD D x y γ + wtD D x y (mulS γ) ≤ kPlusD D x y γ ∧ kPlusD D x y (mulT γ) ≤ kPlusD D x y γ ∧
      kPlusD D x y (mulT' γ) ≤ kPlusD D x y γ := by
  have := cone_stepD D x y hD γ h.2.1 h.2.2.1
  omega

/-- **The triangles below the root tile `C(U)` at `(x/D, y/D)`**: `Σ_{γ ∈ T⁺} (wt_D(γ) + wt_D(γS)) = κ⁺_D(U)`, for every
box `N ≥ y`. -/
theorem sum_TP_wtD (D x y : ℤ) (hD : 1 ≤ D) (hy : 1 ≤ y) (N : ℕ) (hN : y ≤ N) :
    ∑ γ ∈ TP N, (wtD D x y γ + wtD D x y (mulS γ)) = kPlusD D x y rootU := by
  have hstep : ∑ γ ∈ TP N, kPlusD D x y γ = ∑ γ ∈ TP N, (wtD D x y γ + wtD D x y (mulS γ)) +
      ∑ γ ∈ TP N, kPlusD D x y (mulT γ) + ∑ γ ∈ TP N, kPlusD D x y (mulT' γ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have h := (mem_TP.1 hγ).1
    rw [cone_stepD D x y hD γ h.2.1 h.2.2.1]
  have hsplit : ∑ γ ∈ TP N, kPlusD D x y γ = kPlusD D x y rootU +
      ∑ γ ∈ (TP N).filter (fun γ => γ.2.2.1 < γ.2.2.2), kPlusD D x y γ +
      ∑ γ ∈ (TP N).filter (fun γ => γ.2.2.2 < γ.2.2.1), kPlusD D x y γ := by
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
  have hT : ∑ γ ∈ TP N, kPlusD D x y (mulT γ) =
      ∑ γ ∈ (TP N).filter (fun γ => γ.2.2.1 < γ.2.2.2), kPlusD D x y γ := by
    refine Finset.sum_bij_ne_zero (fun γ _ _ => mulT γ) (fun γ hγ hne => ?_) (fun γ₁ _ _ γ₂ _ _ h => ?_)
      (fun δ hδ hne => ?_) (fun γ _ _ => rfl)
    · have h := (mem_TP.1 hγ).1
      have hc := inTP_mulT h
      have hb := le_of_kPlusD_ne_zero D x y hD hc hne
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
  have hT' : ∑ γ ∈ TP N, kPlusD D x y (mulT' γ) =
      ∑ γ ∈ (TP N).filter (fun γ => γ.2.2.2 < γ.2.2.1), kPlusD D x y γ := by
    refine Finset.sum_bij_ne_zero (fun γ _ _ => mulT' γ) (fun γ hγ hne => ?_) (fun γ₁ _ _ γ₂ _ _ h => ?_)
      (fun δ hδ hne => ?_) (fun γ _ _ => rfl)
    · have h := (mem_TP.1 hγ).1
      have hc := inTP_mulT' h
      have hb := le_of_kPlusD_ne_zero D x y hD hc hne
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

end RH.EichlerSelbergLevel
