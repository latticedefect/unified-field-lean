import Vendor.Whole.Dec28.CircleTime.WordEnergy

/-!
# Where the coupling times the slope tends to zero the limit stands still

`time_modulus` (`WordEnergy.lean`) bounds the change of every correlation in the time `t` by `t (g_n S_n)² E_w/(2L)`, `S_n` the size of the slopes. So the same bound that proves
`UniformTime` says what happens when `g_n S_n → 0`.

* `Still K`: the correlations do not depend on the time. **`still_of_tendsto_zero`**: if `g_n S_n → 0` along a sequence of lattices, every limit along it is still.
* `Still.not_speedOne`, `Still.not_interacting`: a still limit has neither clause.
* **`floor_of_coreAt`**: so whatever satisfies the clauses of `ContinuumCore` with slopes at most `C_v S_n` has `c ≤ |g_n S_n|` for all large `n`, for one `c > 0`.
* **`pinned_of_slope`**: for insertions of slope bounded in `n` the couplings lie between two positive numbers: `0 < c ≤ g_n ≤ G` for every `n`.
* **`critical_of_slope`**: and `(n + 1) · gapN ≤ B`: the gap of the lattice Hamiltonian closes like `1/n` while its coupling `g_n⁻⁴` stays in a compact set of positive numbers. So a proof of
  `ContinuumCore` with insertions of bounded slope would need a critical point of the lattice at a finite, nonzero coupling.

These are necessary conditions. **On paper, not in Lean**, bounded slope is refused altogether: with `g_n ≥ c` the energy per point is bounded in `n` (`lamN_bounds`), the energy at a point
controls the height there (the step behind `coupling_bound`, `ManyPoints/Coupling.lean`), and a centred insertion of slope `C` is at most `C'(1 + log y)`; so `‖A(z_i) vac‖` is bounded in `n`,
and that is all the argument of `notes/ManyPoints.verify.md` §5b uses against `SpeedOne`. The same applies along every subsequence on which `g_n` stays above a positive number to insertions of
slope `C/g_n`. So what is left for `ContinuumCore` is slopes that grow with `n`, `C/g_n` with `g_n → 0`: the class of `uniformTime_of_normalised`, where `UniformTime` is a theorem.

Used by name: `exists_subseq_converges`, `contraction_sub_sq` (`Compactness.lean`), `KernelAxioms.of_tendsto`, `latK_axioms`, `RealTime.unique`, `Interacting.moves` (`Clauses.lean`), `CoreAt`,
`CoreAt.gap_bounded`, `scaleL_eq` (`CircleBox/Physical.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} {g : ℕ → ℝ} {A : ℕ → ℕ → Obs} {S : ℕ → ℝ}

/-- **The correlations do not depend on the time.** -/
def Still (K : List (Letter L) → List (Letter L) → ℂ) : Prop := ∀ (t : ℝ≥0) (w w' : List (Letter L)), K w (Letter.evolve t :: w') = K w w'

variable {K : List (Letter L) → List (Letter L) → ℂ}

/-- **Where the coupling times the slope tends to `0` every limit stands still.** -/
theorem still_of_tendsto_zero (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A n v)) {p : ℕ → ℕ}
    (h0 : Tendsto (fun n => g (p n) * S (p n)) atTop (𝓝 0)) (hK : Converges L T g A p K) : Still K := fun t w w' => by
  obtain ⟨E, -, hE⟩ := time_modulus T hL hA w'
  have h1 : Tendsto (fun n => √(2 * (t * ((g (p n) * S (p n)) ^ 2 * (E / (2 * L)))))) atTop (𝓝 0) := by
    have k := (((h0.pow 2).mul_const (E / (2 * L))).const_mul (t : ℝ)).const_mul 2
    simpa using k.sqrt
  refine sub_eq_zero.1 (tendsto_nhds_unique ((hK w (Letter.evolve t :: w')).sub (hK w w')) (squeeze_zero_norm (fun n => ?_) h1))
  have e : latK T L g A (p n) w (Letter.evolve t :: w') - latK T L g A (p n) w w' =
      ⟪word T L g A (p n) w, heat T (p n + 1) (epsL_nonneg g (p n)) (scaleL L g (p n)) t (word T L g A (p n) w') - word T L g A (p n) w'⟫_ℂ := by
    rw [inner_sub_right]; rfl
  rw [e]
  refine ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_word_le T L g A (p n) w))).trans (Real.le_sqrt_of_sq_le ?_)
  refine (contraction_sub_sq (norm_heat_le _ _ _ _ _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (hE g (p n) t) two_pos.le

/-- **A still limit carries no signals.** -/
theorem Still.not_speedOne (hS : Still K) (hA : KernelAxioms L K) : ¬ SpeedOne K := fun H => by
  obtain ⟨v, u, h, k, τ, -, Φ, Ψ, a, b, c⟩ := H.2 (1 / 2) (by norm_num) (by norm_num)
  have hc : ∀ w w', RealTime K w w' fun _ => K w w' := fun w w' => ⟨diffContOnCl_const, fun t => (hS t w w').symm⟩
  refine c ?_
  rw [a.unique (hc _ _), b.unique (hc _ _), hA.weyl_adjoint, hA.weyl_adjoint, neg_neg, neg_neg, hA.weyl_commute]

/-- A still limit has the spectrum of no field at all. -/
theorem Still.not_interacting (hS : Still K) : ¬ Interacting K := fun H => by
  obtain ⟨w, w', r, t, -, -, h⟩ := H.moves
  exact h (by rw [hS, hS])

/-- **The clauses of `ContinuumCore` keep the coupling times the slope away from `0`.** -/
theorem floor_of_coreAt (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A n v)) (H : CoreAt T L g A) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ |g n * S n| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hp1⟩ := extraction_forall_of_frequently fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨q, hq, K, hK⟩ := exists_subseq_converges hL H.2.1 H.2.2.1 p
  have h0 : Tendsto (fun n => g (p n) * S (p n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hp1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : Still K := still_of_tendsto_zero T hL hA (p := p ∘ q) (h0.comp hq.tendsto_atTop) hK
  exact hS.not_speedOne (KernelAxioms.of_tendsto (fun n => latK_axioms T L g A ((p ∘ q) n)) hK) (H.2.2.2 (p ∘ q) K (hp.comp hq) hK).1

/-- **For insertions of bounded slope the couplings of `ContinuumCore` lie between two positive numbers.** -/
theorem pinned_of_slope (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) (H : CoreAt T L g A) : ∃ c G : ℝ, 0 < c ∧ ∀ n, c ≤ g n ∧ g n ≤ G := by
  obtain ⟨G, hG⟩ := coupling_bounded_of_coreAt T H hL
  obtain ⟨c, hc, h⟩ := floor_of_coreAt T (S := fun _ => 1) hL (fun v => (hA v).imp fun _ hC n => by rw [mul_one]; exact hC n) H
  have hb : IsBoundedUnder (· ≤ ·) atTop fun n => (g n)⁻¹ := ⟨c⁻¹, by
    rw [eventually_map]
    filter_upwards [h] with n hn
    rw [mul_one, abs_of_pos (H.1 n)] at hn
    exact inv_anti₀ hc hn⟩
  obtain ⟨M, hM⟩ := hb.bddAbove_range
  have hM' : ∀ n, (g n)⁻¹ ≤ M := fun n => hM ⟨n, rfl⟩
  have hM0 : 0 < M := (inv_pos.2 (H.1 0)).trans_le (hM' 0)
  exact ⟨M⁻¹, G, inv_pos.2 hM0, fun n => ⟨inv_le_of_inv_le₀ (H.1 n) (hM' n), hG n⟩⟩

/-- **Insertions of bounded slope need a critical point at a finite, nonzero coupling**: `g_n⁻⁴` stays between two positive numbers and the lattice gap closes like `1/n`. -/
theorem critical_of_slope (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) (H : CoreAt T L g A) : ∃ a b B : ℝ, 0 < a ∧ ∀ n, a ≤ epsL g n ∧ epsL g n ≤ b ∧
    ((n : ℝ) + 1) * gapN T n (epsL g n) ≤ B := by
  obtain ⟨c, G, hc, h⟩ := pinned_of_slope T hL hA H
  obtain ⟨B, hB⟩ := H.gap_bounded T hL
  have hG : 0 < G := hc.trans_le ((h 0).1.trans (h 0).2)
  refine ⟨(G ^ 4)⁻¹, (c ^ 4)⁻¹, 2 * L * B / c ^ 2, by positivity, fun n => ⟨?_, ?_, ?_⟩⟩
  · exact inv_anti₀ (pow_pos (H.1 n) 4) (pow_le_pow_left₀ (H.1 n).le (h n).2 4)
  · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le (h n).1 4)
  · have k : g n ^ 2 * ((n : ℝ) + 1) / (2 * L) * gapN T n (epsL g n) ≤ B := by
      have := hB n
      rwa [physGap, scaleL_eq hL] at this
    have hgp := gapN_pos T n (epsL_nonneg g n)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at k
    rw [le_div_iff₀ (by positivity)]
    have k2 : c ^ 2 * (((n : ℝ) + 1) * gapN T n (epsL g n)) ≤ g n ^ 2 * (((n : ℝ) + 1) * gapN T n (epsL g n)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (h n).1 2) (by positivity)
    linarith

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.still_of_tendsto_zero
#print axioms RH.GravityLaw.CircleTime.Still.not_speedOne
#print axioms RH.GravityLaw.CircleTime.Still.not_interacting
#print axioms RH.GravityLaw.CircleTime.floor_of_coreAt
#print axioms RH.GravityLaw.CircleTime.pinned_of_slope
#print axioms RH.GravityLaw.CircleTime.critical_of_slope
