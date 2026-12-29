import Vendor.Whole.Dec29.EichlerSelbergLevel.PZScaled

/-!
# The weight of every right coset `(y x; 0 D)Γ`, `0 ≤ x < y`

`cosetW D x y = Σ_{γ ∈ SL₂(ℤ)} 12 χ⁻(z_{(y x; 0 D)γ})` (`wtD`). At the rational point `(x/D, y/D)`:

* `cls_pos`: a triangle with `d ≥ 1` containing the point belongs to a node of `T⁺`, and then `D ≤ y − x` (the point is
  in the strip `C(U)`). In the coordinates `s = a + c`, `t = b + d` (`sd − tc = 1`), `y − x = sg − tf`; for `t < 0` this
  is negative, for `t ≥ 0` it is at least `D(sc − tc + td)` with `d(sc − tc + td) = c + t(c² − cd + d²) ≥ 1`;
* `cls_neg`: one with `d ≤ −1` is `γ₀S` for a node `γ₀` of `T⁺`, again with `D ≤ y − x`;
* `cls_zero`: one with `d = 0` is `(0 −1; 1 0)` at `x = 0` or `(−1 −1; 1 0)` in the band `y − x ≤ D`;
* **`cosetW_eq`**: `cosetW D x y = 12` for `y > D`, `0` for `y < D`, and for `y = D`: `7` at `x = 0`, `6` otherwise
  (Popa–Zagier, arXiv 1604.02822: each coset holds weight one, half on the line `y = D`, plus `1/12` at the scalar
  coset). In the strip the tree gives `κ⁺_D(U)` (`sum_TP_wtD`) and the two `d = 0` triangles fill its edges.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

noncomputable section

open Finset RH.DeuringCount

namespace RH.EichlerSelbergLevel

theorem wtD_ne_zero_iff (D x y : ℤ) (γ : Quad) : wtD D x y γ ≠ 0 ↔
    (1 ≤ D * γ.2.2.1 ∧ 0 ≤ D * γ.2.2.2 + fCoord x y γ ∧ D * γ.2.2.2 + fCoord x y γ ≤ D * γ.2.2.1 ∧
      D * γ.2.2.1 ≤ gCoord x y γ) := by
  simp only [wtD, triW]
  constructor
  · intro h
    by_contra hc
    exact h (if_neg hc)
  · intro h
    rw [if_pos h]
    unfold chiMinus12
    split_ifs <;> omega

section Classify

variable {D x y : ℤ} (hD : 1 ≤ D) (hx : 0 ≤ x) (hxy : x < y)
include hD hx hxy

/-- **A triangle with `d ≥ 1` containing `(x/D, y/D)`, `0 ≤ x < y`, is a node of `T⁺`, and the point is in the strip.** -/
theorem cls_pos {γ : Quad} (hdet : detQ γ = 1) (hd : 1 ≤ γ.2.2.2) (hw : wtD D x y γ ≠ 0) :
    inTP γ ∧ D ≤ y - x := by
  rw [wtD_ne_zero_iff] at hw
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hA, hB0, hB1, hC⟩ := hw
  simp only [detQ, fCoord, gCoord] at hdet hd hA hB0 hB1 hC
  have hc : 1 ≤ c := by
    by_contra h; push Not at h; nlinarith
  have hxid : b * (-c * x - a * y) - a * (-d * x - b * y) = x := by linear_combination x * hdet
  have hyid : c * (-d * x - b * y) - d * (-c * x - a * y) = y := by linear_combination y * hdet
  generalize hf : -c * x - a * y = f at hB0 hB1 hxid hyid
  generalize hg : -d * x - b * y = g at hC hxid hyid
  have hb : b ≤ -1 := by
    by_contra h; push Not at h
    have h1 : 0 ≤ b * y := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ d * x := mul_nonneg (by omega) hx
    have : g ≤ 0 := by rw [← hg]; linarith
    nlinarith
  have hst : (a + c) * d - (b + d) * c = 1 := by linear_combination hdet
  have hyx : y - x = (a + c) * g - (b + d) * (D * d + f) + (b + d) * (D * d) := by
    rw [← hxid, ← hyid]; ring
  have hQ : c ≤ c ^ 2 - c * d + d ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have hdX : d * ((a + c) * c - (b + d) * c + (b + d) * d) = c + (b + d) * (c ^ 2 - c * d + d ^ 2) := by
    linear_combination c * hst
  by_cases htt : 0 ≤ b + d
  · have hs1 : 1 ≤ a + c := by
      by_contra h; push Not at h
      have : (a + c) * d ≤ 0 := by nlinarith
      have : 0 ≤ (b + d) * c := mul_nonneg htt (by omega)
      linarith
    have e1 : (a + c) * (D * c) ≤ (a + c) * g := mul_le_mul_of_nonneg_left hC (by omega)
    have e2 : (b + d) * (D * d + f) ≤ (b + d) * (D * c) := mul_le_mul_of_nonneg_left hB1 htt
    have hge : D * ((a + c) * c - (b + d) * c + (b + d) * d) ≤ y - x := by rw [hyx]; nlinarith
    have hX1 : 1 ≤ (a + c) * c - (b + d) * c + (b + d) * d := by
      by_contra h; push Not at h
      have : d * ((a + c) * c - (b + d) * c + (b + d) * d) ≤ 0 := by nlinarith
      have : 0 ≤ (b + d) * (c ^ 2 - c * d + d ^ 2) := mul_nonneg htt (by nlinarith)
      linarith
    refine ⟨⟨by simpa using hdet, hc, hd, by show -d ≤ b; omega, hb⟩, by nlinarith⟩
  · exfalso
    push Not at htt
    have hs0 : a + c ≤ 0 := by
      by_contra h; push Not at h
      have : 1 ≤ (a + c) * d := by nlinarith
      have : (b + d) * c ≤ -1 * c := by nlinarith
      linarith
    have e1 : (a + c) * g ≤ (a + c) * (D * c) := mul_le_mul_of_nonpos_left hC hs0
    have e2 : (b + d) * (D * c) ≤ (b + d) * (D * d + f) := mul_le_mul_of_nonpos_left hB1 htt.le
    have hle : y - x ≤ D * ((a + c) * c - (b + d) * c + (b + d) * d) := by rw [hyx]; nlinarith
    have hX0 : d * ((a + c) * c - (b + d) * c + (b + d) * d) ≤ 0 := by
      have : (b + d) * (c ^ 2 - c * d + d ^ 2) ≤ -1 * (c ^ 2 - c * d + d ^ 2) := by nlinarith
      linarith
    have : (a + c) * c - (b + d) * c + (b + d) * d ≤ 0 := by
      by_contra h; push Not at h; nlinarith
    nlinarith

/-- **A triangle with `d ≤ −1` containing `(x/D, y/D)`, `0 ≤ x < y`, is `γ₀S` for a node `γ₀ = (−b a; −d c)` of `T⁺`, and
the point is in the strip.** -/
theorem cls_neg {γ : Quad} (hdet : detQ γ = 1) (hd : γ.2.2.2 ≤ -1) (hw : wtD D x y γ ≠ 0) :
    inTP (-γ.2.1, γ.1, -γ.2.2.2, γ.2.2.1) ∧ mulS (-γ.2.1, γ.1, -γ.2.2.2, γ.2.2.1) = γ ∧ D ≤ y - x := by
  rw [wtD_ne_zero_iff] at hw
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hA, hB0, hB1, hC⟩ := hw
  simp only [detQ, fCoord, gCoord] at hdet hd hA hB0 hB1 hC
  have hc : 1 ≤ c := by by_contra h; push Not at h; nlinarith
  have hxid : b * (-c * x - a * y) - a * (-d * x - b * y) = x := by linear_combination x * hdet
  have hyid : c * (-d * x - b * y) - d * (-c * x - a * y) = y := by linear_combination y * hdet
  generalize hf : -c * x - a * y = f at hB0 hB1 hxid hyid
  generalize hg : -d * x - b * y = g at hC hxid hyid
  have hst : (-b - d) * c - (a + c) * (-d) = 1 := by linear_combination hdet
  have hyx : y - x = (-b - d) * f + (a + c) * g := by rw [← hxid, ← hyid]; ring
  have hG : D * (-d) ≤ f := by linarith
  have hDd : D ≤ D * (-d) := by nlinarith
  have hGpos : 1 ≤ f := by linarith
  have hDc : D ≤ D * c := by nlinarith
  have hFpos : 1 ≤ g := by linarith
  have hcX : c * ((-b - d) * (-d) + (a + c) * c) = -d + (a + c) * (d ^ 2 + c ^ 2) := by
    linear_combination (-d) * hst
  by_cases htt : 0 ≤ a + c
  · have hs1 : 1 ≤ -b - d := by
      by_contra h; push Not at h
      have : (-b - d) * c ≤ 0 := by nlinarith
      have : 0 ≤ (a + c) * (-d) := mul_nonneg htt (by omega)
      linarith
    have hge : f ≤ y - x := by
      rw [hyx]
      have : f ≤ (-b - d) * f := by nlinarith
      have : 0 ≤ (a + c) * g := mul_nonneg htt (by omega)
      linarith
    have ha : a ≤ -1 := by
      by_contra h; push Not at h
      have h1 : 0 ≤ a * g := mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ b * f := by linarith
      have hb : 0 ≤ b := by
        by_contra hb; push Not at hb
        have : b * f < 0 := by nlinarith
        linarith
      have : a * d ≤ 0 := by nlinarith
      have : 0 ≤ b * c := mul_nonneg hb (by omega)
      linarith
    refine ⟨⟨?_, by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩,
      by simp [mulS], by linarith⟩
    simp only; linear_combination hdet
  · exfalso
    push Not at htt
    have hs0 : -b - d ≤ 0 := by
      by_contra h; push Not at h
      have : 1 ≤ (-b - d) * c := by nlinarith
      have : (a + c) * (-d) ≤ -1 := by nlinarith
      linarith
    have e1 : (-b - d) * f ≤ (-b - d) * (D * (-d)) := mul_le_mul_of_nonpos_left hG hs0
    have e2 : (a + c) * g ≤ (a + c) * (D * c) := mul_le_mul_of_nonpos_left hC htt.le
    have hle : y - x ≤ D * ((-b - d) * (-d) + (a + c) * c) := by rw [hyx]; nlinarith
    have hX0 : c * ((-b - d) * (-d) + (a + c) * c) < 0 := by
      have : (a + c) * (d ^ 2 + c ^ 2) ≤ -1 * (d ^ 2 + c ^ 2) := by nlinarith
      nlinarith
    have : (-b - d) * (-d) + (a + c) * c < 0 := by
      by_contra h; push Not at h; nlinarith
    nlinarith

/-- **A triangle with `d = 0` containing `(x/D, y/D)`, `0 ≤ x < y`.** -/
theorem cls_zero {γ : Quad} (hdet : detQ γ = 1) (hd : γ.2.2.2 = 0) (hw : wtD D x y γ ≠ 0) :
    (γ = (0, -1, 1, 0) ∧ x = 0) ∨ (γ = (-1, -1, 1, 0) ∧ y - x ≤ D) := by
  rw [wtD_ne_zero_iff] at hw
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨hA, hB0, hB1, hC⟩ := hw
  simp only [detQ, fCoord, gCoord] at hdet hd hA hB0 hB1 hC
  subst hd
  have hc : 1 ≤ c := by by_contra h; push Not at h; nlinarith
  have hbc : b * c = -1 := by linarith
  have hc1 : c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hbc with h | h <;> omega
  subst hc1
  have hb : b = -1 := by linarith
  subst hb
  have h0 : 0 ≤ -x - a * y := by linarith
  have h1 : -x - a * y ≤ D := by linarith
  have h2 : D ≤ y := by linarith
  have ha : a = 0 ∨ a = -1 := by
    rcases lt_trichotomy a 0 with h | h | h
    · by_cases h3 : a = -1
      · exact Or.inr h3
      · exfalso
        have h4 : a ≤ -2 := by omega
        have : 0 ≤ (-a - 2) * y := mul_nonneg (by omega) (by omega)
        nlinarith
    · exact Or.inl h
    · exfalso
      have : y ≤ a * y := by nlinarith
      linarith
  rcases ha with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    simp only [zero_mul, sub_zero] at h0; omega
  · right; refine ⟨rfl, ?_⟩
    simp only [neg_mul, one_mul, sub_neg_eq_add] at h1; omega

end Classify

/-- `(0 −1; 1 0)`. -/
def q0 : Quad := (0, -1, 1, 0)
/-- `(−1 −1; 1 0)`. -/
def q1 : Quad := (-1, -1, 1, 0)

/-- **The weight of the right coset `(y x; 0 D)Γ`**: `Σ_{γ ∈ SL₂(ℤ)} 12 χ⁻(z_{(y x; 0 D)γ})`. -/
def cosetW (D x y : ℤ) : ℤ := ∑ᶠ γ : Quad, if detQ γ = 1 then (wtD D x y γ : ℤ) else 0

theorem mem_TP_of (D x y : ℤ) (hD : 1 ≤ D) (hy : 1 ≤ y) {γ : Quad} (h : inTP γ)
    (hw : wtD D x y γ ≠ 0 ∨ wtD D x y (mulS γ) ≠ 0) : γ ∈ TP y.toNat := by
  have hk : kPlusD D x y γ ≠ 0 := by have := (wt_le_kPlusD D x y hD h).1; omega
  have hb := le_of_kPlusD_ne_zero D x y hD h hk
  exact mem_TP.2 ⟨h, by omega, by omega⟩

/-- The support of a coset's weight: the tree, its `S`-translate, and the two `d = 0` matrices. -/
theorem support_cosetW {D x y : ℤ} (hD : 1 ≤ D) (hx : 0 ≤ x) (hxy : x < y) :
    (Function.support fun γ : Quad => if detQ γ = 1 then (wtD D x y γ : ℤ) else 0) ⊆
      ((TP y.toNat ∪ (TP y.toNat).image mulS) ∪ {q0, q1} : Finset Quad) := by
  intro γ hγ
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp, Nat.cast_eq_zero] at hγ
  obtain ⟨hdet, hw⟩ := hγ
  simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
    Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases lt_trichotomy γ.2.2.2 0 with hd | hd | hd
  · obtain ⟨hT, hS, -⟩ := cls_neg hD hx hxy hdet (by omega) hw
    refine Or.inl (Or.inr ⟨_, mem_TP_of D x y hD (by omega) hT (Or.inr (by rw [hS]; exact hw)), hS⟩)
  · rcases cls_zero hD hx hxy hdet hd hw with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (Or.inl (mem_TP_of D x y hD (by omega) (cls_pos hD hx hxy hdet hd hw).1 (Or.inl hw)))

set_option maxHeartbeats 800000 in
/-- The value, in `ℕ`: `κ⁺_D(U)` and the two `d = 0` triangles. -/
theorem coset_valueN (D x y : ℤ) (hD : 1 ≤ D) (hx : 0 ≤ x) (hxy : x < y) :
    kPlusD D x y rootU + wtD D x y q0 + wtD D x y q1 =
      if D < y then 12 else if D = y then (if x = 0 then 7 else 6) else 0 := by
  have e1 : kPlusD D x y rootU = plusW D (D - x) (y - x) := by
    show plusW (D * 1) (D * 1 + (-1 * x - 0 * y)) (-1 * x - -1 * y) = _
    congr 1 <;> ring
  have e2 : wtD D x y q0 = triW D (-x) y := by
    show triW (D * 1) (D * 0 + (-1 * x - 0 * y)) (-0 * x - -1 * y) = _
    congr 1 <;> ring
  have e3 : wtD D x y q1 = triW D (y - x) y := by
    show triW (D * 1) (D * 0 + (-1 * x - -1 * y)) (-0 * x - -1 * y) = _
    congr 1 <;> ring
  rw [e1, e2, e3]
  unfold plusW triW chiMinus12
  split_ifs <;> omega

/-- The value: `κ⁺_D(U)` and the two `d = 0` triangles. -/
theorem coset_value (D x y : ℤ) (hD : 1 ≤ D) (hx : 0 ≤ x) (hxy : x < y) :
    (kPlusD D x y rootU : ℤ) + (wtD D x y q0 : ℤ) + (wtD D x y q1 : ℤ) =
      if D < y then 12 else if D = y then (if x = 0 then 7 else 6) else 0 := by
  have h := coset_valueN D x y hD hx hxy
  have h' : ((kPlusD D x y rootU + wtD D x y q0 + wtD D x y q1 : ℕ) : ℤ) =
      (((if D < y then 12 else if D = y then (if x = 0 then 7 else 6) else 0 : ℕ)) : ℤ) := by rw [h]
  push_cast at h'
  exact h'

/-- **The weight of every coset `(y x; 0 D)Γ`, `0 ≤ x < y`**: `12` if `y > D`, `0` if `y < D`, and on the line `y = D`
`7` at `x = 0`, `6` otherwise. -/
theorem cosetW_eq {D x y : ℤ} (hD : 1 ≤ D) (hx : 0 ≤ x) (hxy : x < y) :
    cosetW D x y = if D < y then 12 else if D = y then (if x = 0 then 7 else 6) else 0 := by
  have hy : 1 ≤ y := by omega
  set N := y.toNat with hN
  unfold cosetW
  rw [finsum_eq_sum_of_support_subset _ (support_cosetW hD hx hxy)]
  have hd1 : Disjoint (TP N) ((TP N).image mulS) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    obtain ⟨γ₀, h0, rfl⟩ := Finset.mem_image.1 h2
    have a1 := (mem_TP.1 h1).1.2.2.1
    have a0 := (mem_TP.1 h0).1.2.1
    simp only [mulS] at a1
    omega
  have hd2 : Disjoint (TP N ∪ (TP N).image mulS) ({q0, q1} : Finset Quad) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have hγ : γ.2.2.2 = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl <;> rfl
    rcases Finset.mem_union.1 h1 with h | h
    · have := (mem_TP.1 h).1.2.2.1; omega
    · obtain ⟨γ₀, h0, rfl⟩ := Finset.mem_image.1 h
      have := (mem_TP.1 h0).1.2.1
      simp only [mulS] at hγ
      omega
  have hq : q0 ≠ q1 := by decide
  rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_image (mulS_injective.injOn), Finset.sum_pair hq]
  have hT : ∀ γ ∈ TP N, ((if detQ γ = 1 then (wtD D x y γ : ℤ) else 0) +
      (if detQ (mulS γ) = 1 then (wtD D x y (mulS γ) : ℤ) else 0)) = ((wtD D x y γ + wtD D x y (mulS γ) : ℕ) : ℤ) := by
    intro γ hγ
    have h : detQ γ = 1 := (mem_TP.1 hγ).1.1
    rw [if_pos h, if_pos (by rw [detQ_mulS]; exact h)]
    push_cast; ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hT, ← Nat.cast_sum, sum_TP_wtD D x y hD hy N (by omega),
    if_pos (by decide), if_pos (by decide), ← coset_value D x y hD hx hxy]
  ring

end RH.EichlerSelbergLevel
