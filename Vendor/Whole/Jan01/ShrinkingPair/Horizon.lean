import Vendor.Whole.Jan01.ShrinkingPair.Energy
import Vendor.Whole.Dec24.PenroseProcess.PenroseProcess
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Modes

/-!
# A flight to infinity leaves Newton's law before it arrives, and a horizon would stop it

Tom, 2027-01-01: "mine this". `RH.ShrinkingPair.pair_closes` says that a flight to infinity in a finite time is paid for by a pair that closes to zero. The tree has the size at which a pair stops being Newton's: the horizon `rp M 0 = 2M` of its Kerr hole (units `G = c = 1`).

* **`leaves_newton`**: in every such flight, before the end, some pair is closer than the horizon of its own mass, and some body is faster than light. No hypothesis; any number of bodies, any masses.
* **`six_leave_newton`**: so on OpenAI's theorem a set of states of positive volume does this in less than one unit of time.
* **`horizon_stops_it`**: if no pair comes closer than its own horizon, nobody gets to infinity in a finite time.
* **`pull_at_horizon_le`**: in that case the well is never deeper than `(N − 1)M/8`. For two bodies this is `M/8`, and it is below what Penrose's process can take out of a hole of the same mass, `(1 − 1/√2)M` (`two_bodies_below_penrose`).

**What it teaches.** The theorem is about point masses. Its energy is the energy of a pair of points at distance zero, which is infinite. A hole has a finite amount to give (`RH.PenroseProcess.extractable_le`).

**Not here.** General relativity for several bodies. `leaves_newton` says where Newton's law is no longer the law of gravity, and not what happens then.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies RH.KerrComplexTime RH.PenroseProcess

variable {N : ℕ} {m : Fin N → ℝ}

theorem mass_ge (hm : ∀ i, 0 < m i) (k : Fin N) : (invMass m + 1)⁻¹ ≤ m k :=
  inv_le_of_inv_le₀ (hm k) ((inv_le_invMass hm k).trans (by linarith))

/-- The horizon of the two bodies' mass. -/
theorem pair_horizon (hm : ∀ i, 0 < m i) (i j : Fin N) : rp (m i + m j) 0 = 2 * (m i + m j) := (RH.GravityLaw.Bogoliubov.rp_zero (add_pos (hm i) (hm j))).1

/-- **Before the end some pair is inside its own horizon, and some body is faster than light.** -/
theorem leaves_newton (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : FliesOff m T x₀ v₀ q v) :
    ∀ᶠ t in 𝓝[<] T, (∃ i j, i ≠ j ∧ ‖q t i - q t j‖ < rp (m i + m j) 0) ∧ ∃ k, 1 < ‖v t k‖ := by
  have hW : 0 < (invMass m + 1)⁻¹ := inv_pos.2 (by linarith [invMass_nonneg hm])
  filter_upwards [pair_closes hm hT h hW, speeds_diverge hm hT h 1] with t ⟨i, j, hij, hl⟩ h2
  refine ⟨⟨i, j, hij, ?_⟩, h2⟩
  rw [pair_horizon hm]
  linarith [mass_ge hm i, hm i, hm j]

/-- **On OpenAI's theorem**: from six bodies on, a set of states of positive volume does this in less than one unit of time. -/
theorem six_leave_newton (H : PositiveVolumeEscape) (hN : 6 ≤ N) (hm : ∀ i, 0 < m i) :
    0 < volume {z : Phase (Fin N) 3 | ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, IsNewtonianMotion m z (Ico 0 T) f ∧ Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop ∧
      ∀ᶠ t in 𝓝[<] T, (∃ i j, i ≠ j ∧ ‖(f t).1 i - (f t).1 j‖ < rp (m i + m j) 0) ∧ ∃ k, 1 < ‖(f t).2 k‖} := by
  refine (H (d := 3) hN (Or.inr rfl) m hm 0 1 le_rfl one_pos).trans_le (measure_mono ?_)
  rintro z ⟨T, hT, f, hf, hd⟩
  exact ⟨T, hT, f, hf, hd, leaves_newton hm hT.1 ⟨solution_of_motion hf, hd⟩⟩

/-- **A horizon stops the flight.** -/
theorem horizon_stops_it (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3}
    (hs : ∀ᶠ t in 𝓝[<] T, ∀ i j, i ≠ j → rp (m i + m j) 0 ≤ ‖q t i - q t j‖) : ¬ FliesOff m T x₀ v₀ q v := fun h => by
  obtain ⟨t, h1, h2⟩ := (hs.and (leaves_newton hm hT h)).exists
  obtain ⟨⟨i, j, hij, hl⟩, _⟩ := h2
  exact absurd (h1 i j hij) (not_le.2 hl)

/-- **With every pair outside its own horizon the well is at most `(N − 1)M/8` deep.** -/
theorem pull_at_horizon_le (hm : ∀ i, 0 < m i) {x : Fin N → E3} (hs : ∀ i j, i ≠ j → rp (m i + m j) 0 ≤ ‖x i - x j‖) : pull m x ≤ (N - 1) * (∑ i, m i) / 8 := by
  have h1 : ∀ i j, (if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹) ≤ (m i + m j) / 8 - if j = i then m i / 4 else 0 := fun i j => by
    split_ifs with h
    · subst h; linarith
    · have h2 := hs j i h
      rw [pair_horizon hm] at h2
      have hp := add_pos (hm j) (hm i)
      have h3 : ‖x j - x i‖⁻¹ ≤ (2 * (m j + m i))⁻¹ := inv_anti₀ (by linarith) h2
      calc m i * m j * ‖x j - x i‖⁻¹ ≤ m i * m j * (2 * (m j + m i))⁻¹ := mul_le_mul_of_nonneg_left h3 (mul_pos (hm i) (hm j)).le
        _ ≤ (m i + m j) / 8 - 0 := by
          rw [sub_zero, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith [sq_nonneg (m i - m j)]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 i j
  have e : ∑ i, ∑ j, ((m i + m j) / 8 - if j = i then m i / 4 else 0) = (N - 1) * (∑ i, m i) / 4 := by
    simp only [Finset.sum_sub_distrib, add_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  unfold pull
  rw [e] at h2
  linarith

/-- For two bodies that stay outside their horizon, the well is less deep than what Penrose's process takes out of the fastest hole of the same mass. -/
theorem two_bodies_below_penrose {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {x : Fin 2 → E3} (hs : ∀ i j, i ≠ j → rp (m i + m j) 0 ≤ ‖x i - x j‖) :
    pull m x ≤ (∑ i, m i) / 8 ∧ (∑ i, m i) / 8 < (∑ i, m i) - √(irrSq (∑ i, m i) (∑ i, m i)) := by
  have hM : 0 < ∑ i, m i := by rw [Fin.sum_univ_two]; exact add_pos (hm 0) (hm 1)
  refine ⟨(pull_at_horizon_le hm hs).trans (by push_cast; linarith), ?_⟩
  rw [extractable_extremal hM]
  have h2 : 1 / √2 < 7 / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  nlinarith

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.leaves_newton
#print axioms RH.ShrinkingPair.six_leave_newton
#print axioms RH.ShrinkingPair.horizon_stops_it
#print axioms RH.ShrinkingPair.pull_at_horizon_le
#print axioms RH.ShrinkingPair.two_bodies_below_penrose
