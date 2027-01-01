import Vendor.Whole.Jan01.CascadeScout.Returns
import Vendor.Whole.Jan01.CompressionJoin.Fold
import Vendor.Whole.Jan01.FrictionJoin.Networks
import Vendor.Whole.Dec31.ThermalFlow.Levels

/-!
# Forgetting once gives no arrow of time; forgetting at every hop does

**In plain words.** The quantum lattice of gravity at a fixed coupling turns without loss, and what is measured in it comes back (`RH.CascadeScout.mean_returns`). Does it help to forget? Ask it finitely many questions, then throw away part of
the answers by giving several of them one name. Shannon's entropy of the names that are left still comes back, so if it never falls it never moves. Forgetting when one looks is not enough, however much is forgotten. The quanta on a network
forget at each hop through which door they came, and they do settle: every function of the room goes to its mean. That is where the friction of `Streams.lean` comes from.

* `state_returns`: in a world with a `Clock` every state vector comes back, as near and as late as you like.
* **`reading_one_way`**: a continuous function of the state that never falls after the time `0` is constant. `reading_still`: one that has a limit is constant. The function need not be linear in the state.
* **`fold_no_arrow`**: so for the entropy `kept f` of the names of the answers, for any finite list of questions and any map `f`. **`gravity_no_arrow`**: for the lattice of gravity, at every coupling and every number of points.
* **`hops_settle`**: on a network with Ramanujan's bound every function of the room tends to its mean.

**Triviality check.** `reading_one_way` is Poincaré's recurrence for a vector, and short once `vectors_return` is there. `mean_returns` does not give it: the entropy is not a mean value, and each mean there has a return time of its own.

**What it does not say.** The coupling is constant in time. In an expanding universe the coupling of the lattice changes (`IsLatticeFlow`), there is no clock in this sense, and no return is claimed: expansion is a way out that is not closed here.
The return time is not bounded. The statement is for state vectors; `mean_returns` has the mixed states, for mean values.

Used by name: `Clock`, `gravity_clock`, `eigB`, `levN` (`Dec31/ThermalFlow`); `vectors_return`, `Clock.add` (`Jan01/CascadeScout/Returns.lean`); `push`, `kept` (`Jan01/CompressionJoin/Fold.lean`). The question is that of
`monotone_constant` and `settles` in github.com/emad-ii/physics, for a flow with a period; gravity's lattice has none that we know.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Friction

open Filter Set RH.ThermalFlow RH.CascadeScout RH.CompressionJoin
open scoped Topology

/-! ## 1. Forgetting once -/

section world

variable {ι : Type*} [Nonempty ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : HilbertBasis ι ℂ H} {E : ι → ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-- **Every state vector comes back.** -/
theorem state_returns (hU : Clock e E U) (x : H) {δ : ℝ} (hδ : 0 < δ) (T : ℝ) : ∃ t, T ≤ t ∧ ‖U t x - x‖ < δ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨t, h1, h2⟩ := vectors_return hU {i} (fun _ => x) hδ T
  exact ⟨t, h1, (h2 i (Finset.mem_singleton_self i)).2⟩

omit [Nonempty ι] in
theorem clock_zero (hU : Clock e E U) (x : H) : U 0 x = x := by
  have h := hU.add 0 0 x
  rw [add_zero] at h
  exact ((U 0).injective h).symm

/-- A continuous reading comes back. -/
theorem reading_returns (hU : Clock e E U) {V : Type*} [PseudoMetricSpace V] {F : H → V} (hF : Continuous F) (x : H) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∃ t, T ≤ t ∧ dist (F (U t x)) (F (U s x)) < δ := by
  obtain ⟨η, h0, h1⟩ := Metric.continuous_iff.1 hF (U s x) δ hδ
  obtain ⟨t, h2, h3⟩ := state_returns hU (U s x) h0 (T - s)
  refine ⟨t + s, by linarith, h1 _ ?_⟩
  rw [hU.add, dist_eq_norm]; exact h3

/-- **A reading that never falls never moves.** -/
theorem reading_one_way (hU : Clock e E U) {F : H → ℝ} (hF : Continuous F) {x : H} (hm : MonotoneOn (fun t => F (U t x)) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) : F (U t x) = F x := by
  have h0 : F (U 0 x) = F x := by rw [clock_zero hU]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (h0 ▸ hm self_mem_Ici ht ht)
  obtain ⟨s, h1, h2⟩ := reading_returns hU hF x 0 hδ t
  rw [h0, Real.dist_eq] at h2
  have h3 : F (U t x) ≤ F (U s x) := hm ht (ht.trans h1) h1
  linarith [(abs_lt.1 h2).2]

/-- **A reading that has a limit never moves.** -/
theorem reading_still (hU : Clock e E U) {V : Type*} [MetricSpace V] {F : H → V} (hF : Continuous F) {x : H} {L : V} (hL : Tendsto (fun t => F (U t x)) atTop (𝓝 L)) (s : ℝ) : F (U s x) = L := by
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hL (δ / 2) (half_pos hδ)
  obtain ⟨t, h1, h2⟩ := reading_returns hU hF x s (half_pos hδ) T
  have h3 := hT t h1
  rw [dist_comm] at h2
  linarith [dist_triangle (F (U s x)) (F (U t x)) L]

/-- The weights of the answers to finitely many questions. -/
def answers {κ : Type*} (M : κ → H →L[ℂ] H) (x : H) (k : κ) : ℝ := ‖M k x‖ ^ 2

omit [CompleteSpace H] in
theorem continuous_kept {κ α : Type*} [Fintype κ] (M : κ → H →L[ℂ] H) (f : κ → α) : Continuous fun x => kept f (answers M x) := by
  classical
  unfold kept push answers
  refine continuous_finsetSum _ fun j _ => Real.continuous_negMulLog.comp (continuous_finsetSum _ fun k _ => ?_)
  split_ifs
  · exact ((M k).continuous.norm).pow 2
  · exact continuous_const

/-- **Forgetting part of the answers gives no arrow of time**: if the entropy of the names that are kept never falls, it is constant. -/
theorem fold_no_arrow (hU : Clock e E U) {κ α : Type*} [Fintype κ] (M : κ → H →L[ℂ] H) (f : κ → α) {x : H}
    (hm : MonotoneOn (fun t => kept f (answers M (U t x))) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) : kept f (answers M (U t x)) = kept f (answers M x) :=
  reading_one_way hU (continuous_kept M f) hm ht

end world

section gravity

open RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.BilliardBound

/-- **The quantum lattice of gravity has no arrow of time at a fixed coupling**, whatever finite list of questions is asked and whatever part of the answers is forgotten. -/
theorem gravity_no_arrow {κ' : Type*} (T : WaveSystem κ') (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : ∃ U, Clock (eigB T (n + 1) hε) (levN T n ε) U ∧
    ∀ {κ α : Type} [Fintype κ] (M : κ → HN (n + 1) →L[ℂ] HN (n + 1)) (f : κ → α) (x : HN (n + 1)),
      MonotoneOn (fun t => kept f (answers M (U t x))) (Ici 0) → ∀ t, 0 ≤ t → kept f (answers M (U t x)) = kept f (answers M x) := by
  obtain ⟨U, hU⟩ := gravity_clock T n hε
  exact ⟨U, hU, fun M f x hm t ht => fold_no_arrow hU M f hm ht⟩

end gravity

/-! ## 2. Forgetting at every hop -/

open YangMills

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **On a network with Ramanujan's bound everything settles**: after many hops every function of the room is its mean. -/
theorem hops_settle {F : HalfStepFamily ι} (h : F.Ramanujan) (hq : 2 ≤ F.q) (u : ι → ℝ) (i : ι) :
    Tendsto (fun n : ℕ => (F.walk.step^[n] u) i) atTop (𝓝 (F.walk.wsum u / F.walk.total)) := by
  have hT := F.walk.total_pos_vendored
  obtain ⟨m, hm⟩ : ∃ m, m = F.walk.wsum u / F.walk.total := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun i => u i + -m := ⟨_, rfl⟩
  have hv0 : F.walk.wsum v = 0 := by rw [hv, F.walk.wsum_add_const_vendored, hm]; field_simp; ring
  have r0 := F.r_nonneg_vendored
  have r1 : F.r ^ 2 < 1 := by have := r_lt_one hq; nlinarith
  have hn : ∀ n : ℕ, F.walk.step^[n] u = (fun i => (F.walk.step^[n] v) i + m) ∧ F.walk.wsum (F.walk.step^[n] v) = 0 ∧
      F.walk.ip (F.walk.step^[n] v) (F.walk.step^[n] v) ≤ (F.r ^ 2) ^ n * F.walk.ip v v := fun n => by
    induction n with
    | zero => exact ⟨by funext i; simp [hv], hv0, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, c⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨by rw [a]; exact funext (F.walk.step_add_const_vendored _ m), by rw [F.walk.wsum_step_vendored, b], ?_⟩
      refine (contracts_r h _ b).trans ?_
      rw [pow_succ (F.r ^ 2) n, mul_comm ((F.r ^ 2) ^ n), mul_assoc]
      exact mul_le_mul_of_nonneg_left c (sq_nonneg _)
  have hp := F.walk.π_pos i
  have hsq : Tendsto (fun n : ℕ => (F.walk.step^[n] v) i ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (F.r ^ 2) ^ n * F.walk.ip v v / F.walk.π i) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) r1).mul_const (F.walk.ip v v)).div_const (F.walk.π i)
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) h1
    rw [le_div_iff₀ hp]
    have h2 := Finset.single_le_sum (f := fun j => F.walk.π j * ((F.walk.step^[n] v) j * (F.walk.step^[n] v) j)) (fun j _ => mul_nonneg (F.walk.π_pos j).le (mul_self_nonneg _)) (Finset.mem_univ i)
    have h3 : F.walk.π i * ((F.walk.step^[n] v) i * (F.walk.step^[n] v) i) ≤ _ := h2.trans (hn n).2.2
    nlinarith
  have h0 : Tendsto (fun n : ℕ => (F.walk.step^[n] v) i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at this
    exact this.congr fun n => Real.sqrt_sq_eq_abs _
  have h4 := h0.add_const m
  rw [zero_add] at h4
  rw [← hm]
  exact h4.congr fun n => by rw [(hn n).1]

end RH.Friction

#print axioms RH.Friction.reading_one_way
#print axioms RH.Friction.reading_still
#print axioms RH.Friction.fold_no_arrow
#print axioms RH.Friction.gravity_no_arrow
#print axioms RH.Friction.hops_settle
