import Vendor.Whole.Dec24.GravityLaw.Kasner
/-! Restatements of Kasner's targets with the module's definitions written out, and nonempty instances. -/
open RH.GravityLaw RH.GravityLaw.Kasner RH.BilliardBound
open scoped BigOperators

-- target 2, metric and domain spelled out
example (p : Fin 3 → ℝ) :
    (∀ x : Fin 4 → ℝ, 0 < x 0 → ∀ k j, ricci (fun x : Coord 4 => Matrix.diagonal
      (Fin.cons (-1) fun i => x 0 ^ (2 * p i) : Fin 4 → ℝ)) k j x = 0) ↔
      p = 0 ∨ (∑ i, p i = 1 ∧ ∑ i, p i ^ 2 = 1) := kasner_isVacuum_iff p

-- target 4: the DeWitt form of the target, no opaque constant
example (v : Fin 3 → ℝ) : RH.GravityLaw.DeWittWave.dewitt v = ∑ i, v i ^ 2 - (∑ i, v i) ^ 2 := rfl

-- target 4: a non-static solution exists and a non-null line is not one
example : IsVacuum (bianchiOne (fun t => Real.exp (∑ i, (t * (![2, 2, -1] : Fin 3 → ℝ) i)))
    fun i t => t * (![2, 2, -1] : Fin 3 → ℝ) i) (slab Set.univ) :=
  (bianchiOne_gauge_free_iff (b := fun i t => t * (![2, 2, -1] : Fin 3 → ℝ) i) isOpen_univ isPreconnected_univ
    (fun i => by fun_prop)).2 ⟨0, ![2, 2, -1], by
      simp [RH.GravityLaw.DeWittWave.dewitt, Fin.sum_univ_three]; norm_num, by simp⟩

example : ¬ IsVacuum (kasnerMetric ![1, 1, 1]) future := by
  rw [kasner_isVacuum_iff]
  rintro (h | h)
  · exact one_ne_zero (congrFun h 0)
  · have := h.1; simp [Fin.sum_univ_three] at this

-- target 6: the tree's own names
example {s x y : ℝ} (hy : y ≠ 0) :
    (∑ i, (![RH.Vesica.β₁ s x y, RH.Vesica.β₂ s x y, RH.Vesica.β₃ s x y] : Fin 3 → ℝ) i ^ 2) -
      (∑ i, (![RH.Vesica.β₁ s x y, RH.Vesica.β₂ s x y, RH.Vesica.β₃ s x y] : Fin 3 → ℝ) i) ^ 2 = -2 * s ^ 2 :=
  dewitt_beta hy

-- the epoch map does not preserve the closed range: 2 ↦ 1 ↦ 0
example : bkl 2 = 1 ∧ bkl (bkl 2) = 0 := by
  have h : bkl 2 = 1 := by rw [bkl_of_two_le le_rfl]; norm_num
  exact ⟨h, by rw [h]; exact bkl_one.1⟩

#print axioms sqrt_det_bianchiOne
#print axioms kasner_ne_end
#print axioms future_nonempty
