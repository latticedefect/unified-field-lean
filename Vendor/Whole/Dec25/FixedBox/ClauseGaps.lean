import Vendor.Whole.Dec25.FixedBox.MassLaw

/-!
# At one coupling the one-step statement is the gaps of the blocked weights; the content is one `κ` for all couplings

`K = blockSteps β`, `ω_i = mkIter i (wilson 2 β)`, `β > 0`.
* **`clauses_iff_gaps`**: one doubling with **some** factor `f > 0` at every step before the entry holds exactly when every `ω_i`, `i ≤ K`, has a
  volume-uniform gap.
* **`one_coupling_iff_gaps`**: and then the whole statement of `OneStepAbove` at that one `β`, with its factors and its `κ > 0`, holds. So for a
  single coupling the hypothesis says that Wilson's theory and the `K - 1` weights in between have a gap, and no more; what `OneStepAbove` and
  `MoveRateAbove` add is that `κ` and the factors do not depend on `β`.

Neither side is proved here beyond `β ≤ 2/5`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FixedBox

open RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling

theorem doubles_anti {ω ω' : PlaqWeight 2} {f f' : ℝ} {N : ℕ} (h : Doubles ω ω' f N) (hf : f' ≤ f) : Doubles ω ω' f' N :=
  fun L _ _ hL δ hδ hr => (h L hL δ hδ hr).mono (Real.exp_le_exp.2 (by nlinarith))

/-- **Some factor at every step is the gap of every weight on the way.** -/
theorem clauses_iff_gaps {β : ℝ} (hβ : 0 < β) :
    (∀ i, i < blockSteps hβ.le → ∃ f : ℝ, 0 < f ∧ ∃ N : ℕ, Doubles (mkIter i (wilson 2 hβ.le)) (mkIter (i + 1) (wilson 2 hβ.le)) f N) ↔
      ∀ i, i ≤ blockSteps hβ.le → UniformGapW (mkIter i (wilson 2 hβ.le)) := by
  have step : ∀ i, UniformGapW (mkIter (i + 1) (wilson 2 hβ.le)) →
      ((∃ f : ℝ, 0 < f ∧ ∃ N : ℕ, Doubles (mkIter i (wilson 2 hβ.le)) (mkIter (i + 1) (wilson 2 hβ.le)) f N) ↔
        UniformGapW (mkIter i (wilson 2 hβ.le))) := fun i hg => by
    obtain ⟨n, hn, hcf⟩ := spin_iter hβ (i + 1)
    exact doubles_iff_gap _ _ hn hcf hg
  constructor
  · intro h
    have main : ∀ d, d ≤ blockSteps hβ.le → UniformGapW (mkIter (blockSteps hβ.le - d) (wilson 2 hβ.le)) := by
      intro d
      induction d with
      | zero => exact fun _ => entry_gap hβ.le
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        rw [show blockSteps hβ.le - d = blockSteps hβ.le - (d + 1) + 1 by omega] at h1
        exact (step _ h1).1 (h _ (by omega))
    intro i hi
    have := main (blockSteps hβ.le - i) (by omega)
    rwa [show blockSteps hβ.le - (blockSteps hβ.le - i) = i by omega] at this
  · exact fun h i hi => (step i (h (i + 1) (by omega))).2 (h i hi.le)

/-- **At one coupling the whole statement, factors and `κ` included, is those gaps.** -/
theorem one_coupling_iff_gaps {β : ℝ} (hβ : 0 < β) :
    (∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧ ∀ i, i < blockSteps hβ.le →
      ∃ N : ℕ, Doubles (mkIter i (wilson 2 hβ.le)) (mkIter (i + 1) (wilson 2 hβ.le)) (1 - η (blockSteps hβ.le - 1 - i)) N) ↔
      ∀ i, i ≤ blockSteps hβ.le → UniformGapW (mkIter i (wilson 2 hβ.le)) := by
  rw [← clauses_iff_gaps hβ]
  set K := blockSteps hβ.le
  constructor
  · rintro ⟨η, κ, -, hη, -, h⟩ i hi
    exact ⟨_, by linarith [hη (K - 1 - i)], h i hi⟩
  · intro h
    have h' : ∀ i, ∃ f : ℝ, 0 < f ∧ (i < K → ∃ N : ℕ, Doubles (mkIter i (wilson 2 hβ.le)) (mkIter (i + 1) (wilson 2 hβ.le)) f N) := fun i => by
      by_cases hi : i < K
      · obtain ⟨f, hf, hN⟩ := h i hi
        exact ⟨f, hf, fun _ => hN⟩
      · exact ⟨1, one_pos, fun h => absurd h hi⟩
    choose F hF0 hF using h'
    set g : ℕ → ℝ := fun j => if j < K then min (F (K - 1 - j)) 1 else 1 with hg
    have g0 : ∀ j, 0 < g j := fun j => by
      simp only [hg]; split_ifs
      · exact lt_min (hF0 _) one_pos
      · exact one_pos
    have g1 : ∀ j, g j ≤ 1 := fun j => by
      simp only [hg]; split_ifs
      · exact min_le_right _ _
      · exact le_rfl
    refine ⟨fun j => 1 - g j, ∏ j ∈ Finset.range K, g j, Finset.prod_pos fun j _ => g0 j, fun j => by linarith [g0 j], fun k => ?_, fun i hi => ?_⟩
    · simp only [sub_sub_cancel]
      rcases le_total k K with hk | hk
      · rw [← Finset.prod_range_mul_prod_Ico g hk]
        exact mul_le_of_le_one_right (Finset.prod_pos fun j _ => g0 j).le (Finset.prod_le_one (fun j _ => (g0 j).le) fun j _ => g1 j)
      · rw [← Finset.prod_range_mul_prod_Ico g hk, Finset.prod_eq_one (s := Finset.Ico K k) fun j hj => ?_, mul_one]
        simp only [hg]
        rw [if_neg (not_lt.2 (Finset.mem_Ico.1 hj).1)]
    · obtain ⟨N, hN⟩ := hF i hi
      refine ⟨N, doubles_anti hN ?_⟩
      simp only [sub_sub_cancel, hg]
      rw [if_pos (by omega), show K - 1 - (K - 1 - i) = i by omega]
      exact min_le_left _ _

end RH.FixedBox

#print axioms RH.FixedBox.clauses_iff_gaps
#print axioms RH.FixedBox.one_coupling_iff_gaps
