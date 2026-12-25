import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerLocal

/-!
# The lattices between `2 M₂(O)` and `M₂(O)`

Let `F` be a field and `O` a valuation subring with `2` in the maximal ideal `𝔪`, residue field `𝔽₂` (every `x ∈ O` has
`x ∈ 𝔪` or `x − 1 ∈ 𝔪`) and `𝔪 = 2O` (in use, `ℚ₂` and `ℤ₂`). For `G ∈ GL₂(F)` with `2 M₂(O) ⊆ G M₂(O) ⊆ M₂(O)` and both
inclusions strict:

* `classify_two`: there are `(c₀, c₁) ∈ {(0, 1), (1, 0), (1, −1)}` such that `A ∈ G M₂(O)` (i.e. `G⁻¹ A` integral) exactly
  when `A` is integral and `c₀ A₀ⱼ + c₁ A₁ⱼ ∈ 𝔪` for `j = 0, 1`. The lattice `G M₂(O)` is the set of integral matrices
  whose reduction has its columns on the line `c⊥` of `𝔽₂²`, and there are three lines.

On the proof path: the right ideals strictly between `2J` and a right ideal `J` of a maximal order, `2` unramified, are at
most three (`DeuringEichlerType1.lean`), which bounds the classes of type `ℤ[√−p]` by `3 h(ℚ(√−p))`.
-/

set_option autoImplicit false

open Matrix

namespace RH.OggTheorem

section TwoLattice

variable {F : Type*} [Field F] (O : ValuationSubring F)

/-- The row condition `c₀ A₀ⱼ + c₁ A₁ⱼ ∈ 𝔪` for `j = 0, 1`. On the proof path: it cuts out the three lattices between
`2 M₂(O)` and `M₂(O)`. -/
def RowCond (c₀ c₁ : F) (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∀ j : Fin 2, O.valuation (c₀ * A 0 j + c₁ * A 1 j) < 1

theorem val_le_one_of_mem {x : F} (hx : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).2 hx

theorem m_add {x y : F} (hx : O.valuation x < 1) (hy : O.valuation y < 1) : O.valuation (x + y) < 1 :=
  lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem m_sub {x y : F} (hx : O.valuation x < 1) (hy : O.valuation y < 1) : O.valuation (x - y) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem m_mul_left {x y : F} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le_one_of_mem O hx)) hy

theorem m_mul_right {x y : F} (hx : O.valuation x < 1) (hy : y ∈ O) : O.valuation (x * y) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (val_le_one_of_mem O hy)) hx

theorem m_mem {x : F} (hx : O.valuation x < 1) : x ∈ O := (O.valuation_le_one_iff x).1 hx.le

/-- An inverse is the inverse: `G Gi = 1` and `G X = 1` give `Gi = X`. -/
theorem eq_of_mul_eq_one {G Gi X : Matrix (Fin 2) (Fin 2) F} (hGi : Gi * G = 1) (hX : G * X = 1) : Gi = X := by
  calc Gi = Gi * (G * X) := by rw [hX, Matrix.mul_one]
    _ = X := by rw [← Matrix.mul_assoc, hGi, Matrix.one_mul]

/-- **The lattices between `2 M₂(O)` and `M₂(O)`.** -/
theorem classify_two (h2 : O.valuation (2 : F) < 1)
    (hres : ∀ x ∈ O, O.valuation x < 1 ∨ O.valuation (x - 1) < 1)
    (hdiv : ∀ x ∈ O, O.valuation x < 1 → x / 2 ∈ O)
    (G Gi : Matrix (Fin 2) (Fin 2) F) (hGG : G * Gi = 1) (hGG' : Gi * G = 1)
    (hG : IsIntMat O G) (h2G : IsIntMat O ((2 : F) • Gi)) (hGi : ¬ IsIntMat O Gi)
    (hG2 : ¬ IsIntMat O ((2 : F)⁻¹ • G)) :
    ∃ c₀ c₁ : F, ((c₀ = 0 ∧ c₁ = 1) ∨ (c₀ = 1 ∧ c₁ = 0) ∨ (c₀ = 1 ∧ c₁ = -1)) ∧
      ∀ A : Matrix (Fin 2) (Fin 2) F, IsIntMat O (Gi * A) ↔ IsIntMat O A ∧ RowCond O c₀ c₁ A := by
  have h20 : (2 : F) ≠ 0 := by
    intro h
    apply hG2
    rw [h, _root_.inv_zero, zero_smul]
    exact fun _ _ => zero_mem _
  set d := G.det with hd
  have hdGi : d * Gi.det = 1 := by rw [hd, ← Matrix.det_mul, hGG, Matrix.det_one]
  have hd0 : d ≠ 0 := left_ne_zero_of_mul_eq_one hdGi
  have hdO : d ∈ O := det_mem_of_isIntMat O hG
  -- `Gi = d⁻¹ adj G`
  have hGi_eq : Gi = d⁻¹ • G.adjugate := by
    refine eq_of_mul_eq_one hGG' ?_
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  -- `d ∈ 𝔪`
  have hdm : O.valuation d < 1 := by
    refine valuation_lt_one_of_mem O hdO fun h1 => hGi ?_
    rw [hGi_eq]
    exact (isIntMat_inv_of_det O hG h1).1
  -- `2 / d ∈ O`
  have h2d : 2 / d ∈ O := by
    by_contra hnot
    have hinv : (2 / d)⁻¹ ∈ O := (O.mem_or_inv_mem (2 / d)).resolve_left hnot
    rw [inv_div] at hinv
    have hlt : O.valuation (d / 2) < 1 := by
      refine valuation_lt_one_of_mem O hinv fun h1 => hnot ?_
      have := inv_mem_of_valuation_eq_one O h1
      rwa [inv_div] at this
    have hd4 : d / 2 / 2 ∈ O := hdiv _ hinv hlt
    have hdet : ((2 : F) • Gi).det ∈ O := det_mem_of_isIntMat O h2G
    have hdet' : ((2 : F) • Gi).det * (d / 2 / 2) = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, div_div, ← hdGi]
      have h4 : (2 : F) * 2 ≠ 0 := mul_ne_zero h20 h20
      calc (2 : F) ^ 2 * Gi.det * (d / (2 * 2)) = ((2 * 2) / (2 * 2)) * (d * Gi.det) := by ring
        _ = d * Gi.det := by rw [div_self h4, one_mul]
    have hunit : O.valuation ((2 : F) • Gi).det = 1 := by
      have hv := congrArg O.valuation hdet'
      rw [map_mul, map_one] at hv
      exact le_antisymm (val_le_one_of_mem O hdet)
        (by
          by_contra hlt'
          push_neg at hlt'
          have := mul_lt_one_of_lt_of_le hlt' (val_le_one_of_mem O hd4)
          rw [hv] at this
          exact lt_irrefl _ this)
    obtain ⟨hX, hX1, -⟩ := isIntMat_inv_of_det O h2G hunit
    apply hG2
    have : (2 : F)⁻¹ • G = (((2 : F) • Gi).det)⁻¹ • ((2 : F) • Gi).adjugate := by
      refine eq_of_mul_eq_one (G := (2 : F) • Gi) ?_ hX1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h20, one_smul, hGG]
    rw [this]; exact hX
  -- `x ∈ 𝔪` gives `x / d ∈ O`
  have hdivd : ∀ x ∈ O, O.valuation x < 1 → d⁻¹ * x ∈ O := by
    intro x hx hxm
    have : d⁻¹ * x = (x / 2) * (2 / d) := by
      rw [div_mul_div_comm, mul_comm x 2, mul_div_mul_left x d h20, div_eq_inv_mul]
    rw [this]
    exact mul_mem (hdiv x hx hxm) h2d
  -- the entries of `G`
  set α := G 0 0 with hα
  set β := G 0 1 with hβ
  set γ := G 1 0 with hγ
  set δ := G 1 1 with hδ
  have hαO : α ∈ O := hG 0 0
  have hβO : β ∈ O := hG 0 1
  have hγO : γ ∈ O := hG 1 0
  have hδO : δ ∈ O := hG 1 1
  have hdet2 : d = α * δ - β * γ := by rw [hd, Matrix.det_fin_two]
  have hnz : ¬ (O.valuation α < 1 ∧ O.valuation β < 1 ∧ O.valuation γ < 1 ∧ O.valuation δ < 1) := by
    rintro ⟨h0, h1, h3, h4⟩
    apply hG2
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    fin_cases i <;> fin_cases j
    · exact hdiv _ hαO h0
    · exact hdiv _ hβO h1
    · exact hdiv _ hγO h3
    · exact hdiv _ hδO h4
  -- the adjugate times `A`
  have hadj : ∀ A : Matrix (Fin 2) (Fin 2) F, ∀ j : Fin 2,
      (G.adjugate * A) 0 j = δ * A 0 j - β * A 1 j ∧ (G.adjugate * A) 1 j = -γ * A 0 j + α * A 1 j := by
    intro A j
    refine ⟨?_, ?_⟩ <;> simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hα, hβ, hγ, hδ] <;> ring
  -- the `⟸` direction from integral entries of `adj G · A` in `𝔪`
  have hback : ∀ A : Matrix (Fin 2) (Fin 2) F,
      (∀ j : Fin 2, O.valuation (δ * A 0 j - β * A 1 j) < 1 ∧ O.valuation (-γ * A 0 j + α * A 1 j) < 1) →
      IsIntMat O (Gi * A) := by
    intro A hA i j
    rw [hGi_eq, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    obtain ⟨e0, e1⟩ := hadj A j
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [e0]; exact hdivd _ (m_mem O (hA j).1) (hA j).1
    · rw [e1]; exact hdivd _ (m_mem O (hA j).2) (hA j).2
  -- the `⟹` direction
  have hfwd : ∀ c₀ c₁ : F, (O.valuation (c₀ * α + c₁ * γ) < 1 ∧ O.valuation (c₀ * β + c₁ * δ) < 1) →
      ∀ A : Matrix (Fin 2) (Fin 2) F, IsIntMat O (Gi * A) → IsIntMat O A ∧ RowCond O c₀ c₁ A := by
    intro c₀ c₁ hc A hB
    have hA : A = G * (Gi * A) := by rw [← Matrix.mul_assoc, hGG, Matrix.one_mul]
    refine ⟨by rw [hA]; exact isIntMat_mul O hG hB, fun j => ?_⟩
    have : c₀ * A 0 j + c₁ * A 1 j = (c₀ * α + c₁ * γ) * (Gi * A) 0 j + (c₀ * β + c₁ * δ) * (Gi * A) 1 j := by
      conv_lhs => rw [hA]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hα, hβ, hγ, hδ]
      ring
    rw [this]
    exact m_add O (m_mul_right O hc.1 (hB 0 j)) (m_mul_right O hc.2 (hB 1 j))
  -- the three cases
  by_cases hrow2 : O.valuation γ < 1 ∧ O.valuation δ < 1
  · refine ⟨0, 1, Or.inl ⟨rfl, rfl⟩, fun A => ⟨hfwd 0 1 (by simpa using hrow2) A, fun ⟨hAi, hAc⟩ => hback A ?_⟩⟩
    intro j
    have h1 : O.valuation (A 1 j) < 1 := by simpa using hAc j
    exact ⟨m_sub O (m_mul_right O hrow2.2 (hAi 0 j)) (m_mul_left O hβO h1),
      m_add O (by rw [neg_mul, Valuation.map_neg]; exact m_mul_right O hrow2.1 (hAi 0 j))
        (m_mul_left O hαO h1)⟩
  by_cases hrow1 : O.valuation α < 1 ∧ O.valuation β < 1
  · refine ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), fun A => ⟨hfwd 1 0 (by simpa using hrow1) A,
      fun ⟨hAi, hAc⟩ => hback A ?_⟩⟩
    intro j
    have h0 : O.valuation (A 0 j) < 1 := by simpa using hAc j
    exact ⟨m_sub O (m_mul_left O hδO h0) (m_mul_right O hrow1.2 (hAi 1 j)),
      m_add O (by rw [neg_mul, Valuation.map_neg]; exact m_mul_left O hγO h0)
        (m_mul_right O hrow1.1 (hAi 1 j))⟩
  -- both rows nonzero mod `𝔪`: they are equal mod `𝔪`
  have hone : ∀ x ∈ O, ¬ (O.valuation x < 1 ∧ O.valuation (x - 1) < 1) := by
    rintro x - ⟨h0, h1⟩
    have := m_sub O h0 h1
    rw [sub_sub_cancel, map_one] at this
    exact lt_irrefl _ this
  have heq : ∀ x ∈ O, ∀ y ∈ O, ¬ O.valuation (x - y) < 1 →
      (O.valuation x < 1 ∧ O.valuation (y - 1) < 1) ∨ (O.valuation (x - 1) < 1 ∧ O.valuation y < 1) := by
    intro x hx y hy hxy
    rcases hres x hx with h0 | h1 <;> rcases hres y hy with h0' | h1'
    · exact absurd (m_sub O h0 h0') hxy
    · exact Or.inl ⟨h0, h1'⟩
    · exact Or.inr ⟨h1, h0'⟩
    · exact absurd (by have := m_sub O h1 h1'; rwa [sub_sub_sub_cancel_right] at this) hxy
  have hαγ : O.valuation (α - γ) < 1 := by
    by_contra hne
    rcases heq α hαO γ hγO hne with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · -- `α ≡ 0`, `γ ≡ 1`: `d ≡ −β`
      have hb : O.valuation β < 1 := by
        have h1 : O.valuation (d - α * δ + β * (γ - 1)) < 1 :=
          m_add O (m_sub O hdm (m_mul_right O ha hδO)) (m_mul_left O hβO hc)
        have : d - α * δ + β * (γ - 1) = -β := by rw [hdet2]; ring
        rw [this, Valuation.map_neg] at h1; exact h1
      exact hrow1 ⟨ha, hb⟩
    · -- `α ≡ 1`, `γ ≡ 0`: `d ≡ δ`
      have hdd : O.valuation δ < 1 := by
        have h1 : O.valuation (d - (α - 1) * δ + β * γ) < 1 :=
          m_add O (m_sub O hdm (m_mul_right O ha hδO)) (m_mul_left O hβO hc)
        have : d - (α - 1) * δ + β * γ = δ := by rw [hdet2]; ring
        rw [this] at h1; exact h1
      exact hrow2 ⟨hc, hdd⟩
  have hβδ : O.valuation (β - δ) < 1 := by
    by_contra hne
    rcases heq β hβO δ hδO hne with ⟨hb, hdd⟩ | ⟨hb, hdd⟩
    · -- `β ≡ 0`, `δ ≡ 1`: `d ≡ α`
      have ha : O.valuation α < 1 := by
        have h1 : O.valuation (d - α * (δ - 1) + β * γ) < 1 :=
          m_add O (m_sub O hdm (m_mul_left O hαO hdd)) (m_mul_right O hb hγO)
        have : d - α * (δ - 1) + β * γ = α := by rw [hdet2]; ring
        rw [this] at h1; exact h1
      exact hrow1 ⟨ha, hb⟩
    · -- `β ≡ 1`, `δ ≡ 0`: `d ≡ −γ`
      have hc : O.valuation γ < 1 := by
        have h1 : O.valuation (d - α * δ + (β - 1) * γ) < 1 :=
          m_add O (m_sub O hdm (m_mul_left O hαO hdd)) (m_mul_right O hb hγO)
        have : d - α * δ + (β - 1) * γ = -γ := by rw [hdet2]; ring
        rw [this, Valuation.map_neg] at h1; exact h1
      exact hrow2 ⟨hc, hdd⟩
  refine ⟨1, -1, Or.inr (Or.inr ⟨rfl, rfl⟩), fun A => ⟨hfwd 1 (-1) ?_ A, fun ⟨hAi, hAc⟩ => hback A ?_⟩⟩
  · constructor
    · have : 1 * α + -1 * γ = α - γ := by ring
      rw [this]; exact hαγ
    · have : 1 * β + -1 * δ = β - δ := by ring
      rw [this]; exact hβδ
  · intro j
    have hAj : O.valuation (A 0 j - A 1 j) < 1 := by
      have : 1 * A 0 j + -1 * A 1 j = A 0 j - A 1 j := by ring
      rw [← this]; exact hAc j
    have e1 : δ * A 0 j - β * A 1 j = δ * (A 0 j - A 1 j) - (β - δ) * A 1 j := by ring
    have e2 : -γ * A 0 j + α * A 1 j = -(γ * (A 0 j - A 1 j)) + (α - γ) * A 1 j := by ring
    rw [e1, e2]
    exact ⟨m_sub O (m_mul_left O hδO hAj) (m_mul_right O hβδ (hAi 1 j)),
      m_add O (by rw [Valuation.map_neg]; exact m_mul_left O hγO hAj) (m_mul_right O hαγ (hAi 1 j))⟩

end TwoLattice

end RH.OggTheorem
