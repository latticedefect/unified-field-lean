import Vendor.Whole.Dec30.EinsteinLimit.EnergyFollow

/-!
# The energy of the packet along a lattice wave map is bounded, whatever the number of points

* `momW_height`: the momenta of the lattice times the height are at most `C L/m`.
* **`energy_start`**: with `m = n + 1` points, neighbours at most `C/m` apart, data at most `A₁ m³` and `ħ m⁴⁸` small, the energy of the packet in the units of the classical lattice is at most `4e C² L + 2 e^{−2t₀} (C + 2)²/L + 1`.
  No `n` and no `ħ` in it, and nothing of the accuracy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace

theorem momW_height {n : ℕ} {L C m : ℝ} (hL : 0 < L) (hm : m = (n : ℝ) + 1) {z : Fin (n + 1) → ℍ} {a b : Fin (n + 1) → ℝ} (h : ∀ j, |a j| ≤ C ∧ |b j| ≤ C) (j : Fin (n + 1) × Bool) :
    (cz z j.1).im * |momW (((n : ℝ) + 1) / (2 * L)) z a b j| ≤ C * L / m := by
  have hy := (z j.1).im_pos
  have hm0 : 0 < m := by rw [hm]; positivity
  rw [← hm, momW, abs_div, abs_of_pos (show 0 < 2 * (m / (2 * L)) * (z j.1).im by positivity)]
  have e : (cz z j.1).im * (|if j.2 = true then a j.1 else b j.1| / (2 * (m / (2 * L)) * (z j.1).im)) = |if j.2 = true then a j.1 else b j.1| * L / m := by
    rw [show (cz z j.1).im = (z j.1).im from rfl]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL.le) hm0.le
  split_ifs
  · exact (h j.1).1
  · exact (h j.1).2

theorem energy_start {n : ℕ} {L ħ t₀ C A₁ b₁ C₃ m r : ℝ} (hL : 0 < L) (hC : 1 ≤ C) (hA₁ : 1 ≤ A₁) (hb₁ : 0 ≤ b₁) (hm : m = (n : ℝ) + 1) (hm1 : 1 ≤ m) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1)
    {χ : (Fin (n + 1) → ℂ) → ℝ} (hχ : Cut r (b₁ * m ^ 6) χ) (hr : 0 < r) (hrm : r ≤ 1 / m) (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ (4 * C * m ^ 3)⁻¹ * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ 1)
    {u u' : Data (n + 1)} (hb : DataBound (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ r C₃ u u') (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j)
    (hmom : ∀ j : Fin (n + 1) × Bool, (u.2.2.2.2 j.1).im * |u.2.2.1 j| ≤ C * L / m) (hd : ∀ i, ‖u.2.2.2.2 (finRotate (n + 1) i) - u.2.2.2.2 i‖ ≤ C / m)
    (hsmall : 32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2 * (ħ * m ^ 48) ≤ 1) :
    ((n : ℝ) + 1) / (2 * L) * (ħ ^ 2 * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) (toQ ⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩)) ≤
      (4 * Real.exp 1 * C ^ 2 * L + 2 * Real.exp (-2 * t₀) * (C + 2) ^ 2 / L + 1) * ‖cv none (⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩ : Core (n + 1))‖ ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hcard : ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) = 2 * m := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; rw [hm]; ring
  have h := energy_packet hχ hr (Nat.le_add_left 1 n) hħ hħ1 (show 0 ≤ A₁ * m ^ 3 by positivity) hb.real (by positivity) hb.pos hb.inside hħr hrN hb.q hb.p hb.M hs hd (ε := Real.exp (-2 * t₀) / ħ ^ 2) (by positivity)
  rw [show cv none (⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩ : Core (n + 1)) = pkS ħ hχ u from rfl, ← hm]
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Real.exp (-2 * t₀) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hw : ħ ^ 2 * (Real.exp (-2 * t₀) / ħ ^ 2) = W := by rw [hW]; field_simp
  rw [hcard, e0, hw] at h
  rw [← hW] at h ⊢
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ‖pkS ħ hχ u‖ ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY] at h ⊢
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ m / (2 * L) by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hY0
  -- the constant of the gradient
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁ := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  rw [← hK₂] at hsmall
  have m3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A₁ * m ^ 3 + (A₁ * m ^ 3 + 1) * (2 * m * (A₁ * m ^ 3) + b₁ * m ^ 6) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKle : K ≤ K₂ * m ^ 9 := by
    have a1 : 1 ≤ A₁ * m ^ 3 := one_le_mul_of_one_le_of_one_le hA₁ m3
    have p1 : m ^ 3 ≤ m ^ 9 := pow_le_pow_right₀ hm1 (by norm_num)
    have p2 : m ^ 7 ≤ m ^ 9 := pow_le_pow_right₀ hm1 (by norm_num)
    calc K ≤ A₁ * m ^ 3 + (A₁ * m ^ 3 + A₁ * m ^ 3) * (2 * m * (A₁ * m ^ 3) + b₁ * m ^ 6) := by rw [hK]; gcongr
      _ = A₁ * m ^ 3 + 4 * A₁ ^ 2 * m ^ 7 + 2 * A₁ * b₁ * m ^ 9 := by ring
      _ ≤ A₁ * m ^ 9 + 4 * A₁ ^ 2 * m ^ 9 + 2 * A₁ * b₁ * m ^ 9 := by gcongr
      _ = _ := by rw [hK₂]; ring
  rw [← hK]
  -- the three parts
  have s1 : ∑ j : Fin (n + 1) × Bool, (4 * Real.exp 1 * ((u.2.2.2.2 j.1).im * |u.2.2.1 j|) ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1) / (4 * C * m ^ 3)⁻¹) ≤
      2 * m * (4 * Real.exp 1 * (C * L / m) ^ 2 + 4 * Real.exp 1 ^ 2 * (K₂ * m ^ 9) ^ 2 * ħ * (2 * m) * (4 * C * m ^ 3)) := by
    refine (Finset.sum_le_card_nsmul _ _ (4 * Real.exp 1 * (C * L / m) ^ 2 + 4 * Real.exp 1 ^ 2 * (K₂ * m ^ 9) ^ 2 * ħ * (2 * m) * (4 * C * m ^ 3)) fun j _ => ?_).trans
      (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ, hcard]))
    have hy : 0 ≤ (u.2.2.2.2 j.1).im := by linarith [height_ge (hb.inside (Metric.mem_closedBall_self hr.le)) j.1]
    rw [div_inv_eq_mul]
    have k1 : ((u.2.2.2.2 j.1).im * |u.2.2.1 j|) ^ 2 ≤ (C * L / m) ^ 2 := pow_le_pow_left₀ (mul_nonneg hy (abs_nonneg _)) (hmom j) 2
    have k2 : K ^ 2 ≤ (K₂ * m ^ 9) ^ 2 := pow_le_pow_left₀ hK0 hKle 2
    have k3 : m + 1 ≤ 2 * m := by linarith
    gcongr
  have s2 : (C / m + 2 * r) ^ 2 ≤ ((C + 2) / m) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [add_div]
    have : 2 * r ≤ 2 / m := by rw [show 2 / m = 2 * (1 / m) by ring]; linarith
    linarith
  calc m / (2 * L) * (_ + W * (4 * m * (C / m + 2 * r) ^ 2))
      ≤ m / (2 * L) * (2 * m * (4 * Real.exp 1 * (C * L / m) ^ 2 + 4 * Real.exp 1 ^ 2 * (K₂ * m ^ 9) ^ 2 * ħ * (2 * m) * (4 * C * m ^ 3)) + W * (4 * m * ((C + 2) / m) ^ 2)) := by gcongr
    _ = 4 * Real.exp 1 * C ^ 2 * L + 2 * W * (C + 2) ^ 2 / L + 32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2 * (ħ * m ^ 24) := by field_simp; ring
    _ ≤ 4 * Real.exp 1 * C ^ 2 * L + 2 * W * (C + 2) ^ 2 / L + 32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2 * (ħ * m ^ 48) := by
        have : m ^ 24 ≤ m ^ 48 := pow_le_pow_right₀ hm1 (by norm_num)
        gcongr
    _ ≤ _ := by linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.energy_start
