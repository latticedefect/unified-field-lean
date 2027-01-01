import Vendor.Whole.Jan01.LeadJoins.Counts

/-!
# A closed quantum world never settles

**In plain words.** If a world has its energies one by one, as the quantum lattice of gravity and the gas of primes have, then whatever can be measured in it comes back, as near as you like and as late as you like, and by the same amount of time from
every moment. So nothing in it can settle: a mean value that tends to a limit was at that limit all along, one that only ever grows was constant, and a state that is not warm at the start never becomes warm.

* `Returns f`: for every `ε` and `T` there is a shift `t ≥ T` that moves `f` by less than `ε` at every moment at once.
* `Returns.still`: if `f` has a limit at late times it is constant. `Returns.one_way`: if its real part only ever grows, that is constant.
* **`phases_return`**: finitely many phases `e^{itEᵢ}` come back to `1` together (compactness; the energies may be any real numbers, with no common period). **`sum_returns`**: so does every sum `∑ cᵢ e^{itEᵢ}` with `∑ |cᵢ|` finite.
* **`mean_returns`**: in a world with a `Clock` (`RH.ThermalFlow`: a basis of levels), for every state `φ` on the levels and all bounded observables `a`, `b`, the correlation `t ↦ φ(a · b(t))` returns. No finiteness of the partition function is asked.
* **`settles_iff`**: every observable has a limit in the state `φ` iff `φ` is constant in time. **`never_warms`**: if the means of `φ` tend to those of any `ψ`, then `φ = ψ` already.

**Where it comes from.** `Derivations/Settling.lean` in https://github.com/emad-ii/physics proves the first step for a flow with the exact period `4π`. Here there is no period: the levels of gravity's lattice and the numbers `log n` need have none in common,
and the return is Poincaré's.

**Triviality check.** Poincaré's recurrence for a discrete spectrum is classical (Bocchieri and Loinger 1957). What has content is that the return is uniform in the moment and holds for two-time correlations in every normal state, which is what makes the limits
impossible; for one moment alone a limit would not be excluded.

Used by name: `Clock`, `flow`, `jump`, `NState`, `NState.cs`, `Clock.symm_apply` (`Kms.lean`), `slab`, `NState.tail`, `Steady` (`LeadJoins/Counts.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CascadeScout

open Complex Set Filter RH.ThermalFlow RH.LeadJoins

open scoped Topology InnerProductSpace ComplexOrder

/-! ## 1. What returns cannot settle -/

/-- **It comes back**: as near as you like, as late as you like, and by one shift for every moment. -/
def Returns (f : ℝ → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t, T ≤ t ∧ ∀ s, ‖f (s + t) - f s‖ < ε

/-- **What returns and has a limit is at its limit all along.** -/
theorem Returns.still {f : ℝ → ℂ} (h : Returns f) {L : ℂ} (hL : Tendsto f atTop (𝓝 L)) (s : ℝ) : f s = L := by
  by_contra hne
  have hp : 0 < ‖f s - L‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hL _ hp
  obtain ⟨t, h1, h2⟩ := h _ hp (T - s)
  have h3 := hT (s + t) (by linarith)
  have h4 := h2 s
  rw [dist_eq_norm] at h3
  rw [norm_sub_rev] at h4
  have h5 : ‖f s - L‖ ≤ ‖f s - f (s + t)‖ + ‖f (s + t) - L‖ := by
    have := norm_add_le (f s - f (s + t)) (f (s + t) - L); rwa [sub_add_sub_cancel] at this
  linarith

/-- **What returns and only ever grows is constant.** -/
theorem Returns.one_way {f : ℝ → ℂ} (h : Returns f) (hm : Monotone fun t => (f t).re) (s u : ℝ) : (f s).re = (f u).re := by
  have key : ∀ s u : ℝ, s ≤ u → (f u).re ≤ (f s).re := fun s u _ => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨t, h1, h2⟩ := h ε hε (u - s)
    have h3 : (f u).re ≤ (f (s + t)).re := hm (by linarith)
    have h4 := (le_abs_self _).trans ((abs_re_le_norm (f (s + t) - f s)).trans (h2 s).le)
    rw [sub_re] at h4
    linarith
  rcases le_total s u with h1 | h1
  · exact le_antisymm (hm h1) (key s u h1)
  · exact le_antisymm (key u s h1) (hm h1)

/-! ## 2. Phases return together -/

variable {ι : Type*}

theorem norm_phase (x : ℝ) : ‖exp (I * x)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I x

/-- **Finitely many phases come back to `1` together**, however late, whatever the energies are. -/
theorem phases_return (E : ι → ℝ) (S : Finset ι) {ε : ℝ} (hε : 0 < ε) (T : ℝ) : ∃ t, T ≤ t ∧ ∀ i ∈ S, ‖exp (I * (t * E i : ℝ)) - 1‖ < ε := by
  let T' : ℝ := max T 1
  let u : ℕ → S → ℂ := fun n i => exp (I * ((n * T') * E i : ℝ))
  have hb : ∀ n, u n ∈ Metric.closedBall (0 : S → ℂ) 1 := fun n => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (norm_phase _).le
  obtain ⟨a, -, g, hg, ha⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hb
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq ε hε
  have h1 := hN (N + 1) (Nat.le_succ N)
  have h2 : g N + 1 ≤ g (N + 1) := hg (Nat.lt_succ_self N)
  have h3 : (1 : ℝ) ≤ (g (N + 1) : ℝ) - g N := by
    have : ((g N + 1 : ℕ) : ℝ) ≤ g (N + 1) := by exact_mod_cast h2
    push_cast at this; linarith
  have hT : 0 ≤ T' := zero_le_one.trans (le_max_right _ _)
  refine ⟨((g (N + 1) : ℝ) - g N) * T', (le_max_left T 1).trans (by nlinarith), fun i hi => ?_⟩
  have h4 := (dist_le_pi_dist _ _ (⟨i, hi⟩ : S)).trans_lt h1
  rw [dist_eq_norm] at h4
  have e1 : exp (I * (((g (N + 1) : ℝ) - g N) * T' * E i : ℝ)) - 1 =
      (u (g (N + 1)) ⟨i, hi⟩ - u (g N) ⟨i, hi⟩) * exp (I * (-((g N * T') * E i) : ℝ)) := by
    have h5 : ∀ x y : ℝ, exp (I * x) * exp (I * y) = exp (I * (x + y : ℝ)) := fun x y => by rw [← exp_add]; congr 1; push_cast; ring
    simp only [u]
    rw [sub_mul _ _ (exp _), h5, h5, add_neg_cancel, ofReal_zero, mul_zero, exp_zero]
    congr 4; ring
  rw [e1, norm_mul, norm_phase, mul_one]
  exact h4

/-- **Every absolutely convergent sum of phases returns.** -/
theorem sum_returns (E : ι → ℝ) {c : ι → ℂ} (hc : Summable fun i => ‖c i‖) : Returns fun t => ∑' i, c i * exp (I * (t * E i : ℝ)) := by
  intro ε hε T
  have hM : 0 ≤ ∑' i, ‖c i‖ := tsum_nonneg fun _ => norm_nonneg _
  obtain ⟨S, hS⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero fun i => ‖c i‖)).2 (ε / 4) (by linarith)).exists
  set δ : ℝ := ε / (2 * (∑' i, ‖c i‖ + 1)) with hδe
  have hδ : 0 < δ := by positivity
  obtain ⟨t, h1, h2⟩ := phases_return E S hδ T
  refine ⟨t, h1, fun s => ?_⟩
  have hs : ∀ r : ℝ, Summable fun i => c i * exp (I * (r * E i : ℝ)) := fun r =>
    Summable.of_norm (hc.congr fun i => by rw [norm_mul, norm_phase, mul_one])
  show ‖(∑' i, c i * exp (I * ((s + t) * E i : ℝ))) - ∑' i, c i * exp (I * (s * E i : ℝ))‖ < ε
  rw [← (hs (s + t)).tsum_sub (hs s)]
  have e1 : ∀ i, ‖c i * exp (I * ((s + t) * E i : ℝ)) - c i * exp (I * (s * E i : ℝ))‖ = ‖c i‖ * ‖exp (I * (t * E i : ℝ)) - 1‖ := fun i => by
    have : c i * exp (I * ((s + t) * E i : ℝ)) - c i * exp (I * (s * E i : ℝ)) = c i * exp (I * (s * E i : ℝ)) * (exp (I * (t * E i : ℝ)) - 1) := by
      rw [mul_sub, mul_one, mul_assoc, ← exp_add]; congr 3; push_cast; ring
    rw [this, norm_mul, norm_mul, norm_phase, mul_one]
  have h2' : ∀ i, ‖exp (I * (t * E i : ℝ)) - 1‖ ≤ 2 := fun i => (norm_sub_le _ _).trans (by rw [norm_phase, norm_one]; norm_num)
  have hq : Summable fun i => ‖c i‖ * ‖exp (I * (t * E i : ℝ)) - 1‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => mul_le_mul_of_nonneg_left (h2' i) (norm_nonneg _)) (hc.mul_right 2)
  refine (norm_tsum_le_tsum_norm (by simpa only [e1] using hq)).trans_lt ?_
  simp only [e1]
  rw [← hq.sum_add_tsum_subtype_compl S]
  have b1 : ∑ i ∈ S, ‖c i‖ * ‖exp (I * (t * E i : ℝ)) - 1‖ ≤ (∑' i, ‖c i‖) * δ := by
    rw [← tsum_mul_right]
    refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h2 i hi).le (norm_nonneg _)).trans ?_
    exact (hc.mul_right δ).sum_le_tsum S fun _ _ => by positivity
  have b2 : ∑' i : {i // i ∉ S}, ‖c i‖ * ‖exp (I * (t * E i : ℝ)) - 1‖ ≤ (∑' i : {i // i ∉ S}, ‖c i‖) * 2 := by
    rw [← tsum_mul_right]
    exact (hq.subtype _).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (h2' i) (norm_nonneg _)) ((hc.subtype _).mul_right 2)
  have b3 : (∑' i, ‖c i‖) * δ < ε / 2 := by
    have : (∑' i, ‖c i‖ + 1) * δ = ε / 2 := by rw [hδe]; field_simp
    nlinarith
  linarith

/-! ## 3. The clock -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : HilbertBasis ι ℂ H} {E : ι → ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H}
  {φ ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

theorem _root_.RH.ThermalFlow.Clock.add (hU : Clock e E U) (s t : ℝ) (x : H) : U (s + t) x = U s (U t x) := by
  have h : ((U (s + t)).toContinuousLinearEquiv : H →L[ℂ] H) =
      ((U s).toContinuousLinearEquiv : H →L[ℂ] H).comp ((U t).toContinuousLinearEquiv : H →L[ℂ] H) := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span) ?_
    rintro _ ⟨i, rfl⟩
    show U (s + t) (e i) = U s (U t (e i))
    rw [hU, hU, map_smul, hU, smul_smul, ← exp_add]
    congr 2; push_cast; ring
  exact DFunLike.congr_fun h x

/-- **Finitely many vectors and phases come back together.** -/
theorem vectors_return (hU : Clock e E U) (S : Finset ι) (w : ι → H) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t, T ≤ t ∧ ∀ j ∈ S, ‖exp (I * (t * E j : ℝ)) - 1‖ < ε ∧ ‖U t (w j) - w j‖ < ε := by
  classical
  have h1 : ∀ᶠ R : Finset ι in atTop, ∀ j ∈ S, ‖∑ i ∈ R, e.repr (w j) i • e i - w j‖ < ε / 4 := by
    rw [Filter.eventually_all_finset]
    exact fun j _ => by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 (e.hasSum_repr (w j)))
      exact (tendsto_order.1 this).2 _ (by linarith)
  obtain ⟨R, hR⟩ := h1.exists
  set M : ℝ := ∑ j ∈ S, ∑ i ∈ R, ‖e.repr (w j) i‖ with hMe
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set δ : ℝ := min ε (ε / (4 * (M + 1))) with hδe
  have hδ : 0 < δ := lt_min hε (by positivity)
  obtain ⟨t, h2, h3⟩ := phases_return E (S ∪ R) hδ T
  refine ⟨t, h2, fun j hj => ⟨(h3 j (Finset.mem_union_left _ hj)).trans_le (min_le_left _ _), ?_⟩⟩
  set v : H := ∑ i ∈ R, e.repr (w j) i • e i with hv
  have e1 : U t v - v = ∑ i ∈ R, (e.repr (w j) i * (exp (I * (t * E i : ℝ)) - 1)) • e i := by
    rw [hv, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hU, smul_smul, ← sub_smul, mul_sub, mul_one]
    congr 4; push_cast; ring
  have b1 : ‖U t v - v‖ ≤ M * δ := by
    rw [e1]
    refine (norm_sum_le _ _).trans ?_
    have : ∑ i ∈ R, ‖e.repr (w j) i‖ ≤ M := Finset.single_le_sum (f := fun j => ∑ i ∈ R, ‖e.repr (w j) i‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this hδ.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_smul, norm_mul, e.orthonormal.1 i, mul_one]
    exact mul_le_mul_of_nonneg_left (h3 i (Finset.mem_union_right _ hi)).le (norm_nonneg _)
  have b2 : M * δ ≤ ε / 4 := by
    have h4 : δ ≤ ε / (4 * (M + 1)) := min_le_right _ _
    have h5 : (M + 1) * (ε / (4 * (M + 1))) = ε / 4 := by field_simp
    nlinarith
  have b3 := hR j hj
  have e2 : U t (w j) - w j = (U t v - v) + ((v - w j) - U t (v - w j)) := by rw [map_sub]; abel
  rw [e2]
  refine (norm_add_le _ _).trans_lt ?_
  have b4 := norm_sub_le (v - w j) (U t (v - w j))
  rw [(U t).norm_map] at b4
  linarith

/-! ## 4. States -/

/-- A state is no larger than the observable. -/
theorem _root_.RH.ThermalFlow.NState.sq_le (hφ : NState e φ) (x : H →L[ℂ] H) : (φ (x * star x)).re ≤ ‖x‖ ^ 2 := by
  have h1 : x * star x ≤ algebraMap ℝ (H →L[ℂ] H) ‖x * star x‖ := (IsSelfAdjoint.mul_star_self x).le_algebraMap_norm_self
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (sub_nonneg.2 h1)
  have h2 := (Complex.nonneg_iff.1 (hφ.pos y)).1
  have h3 : algebraMap ℝ (H →L[ℂ] H) ‖x * star x‖ = ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [CStarRing.norm_self_mul_star, Algebra.algebraMap_eq_smul_one, sq, Complex.coe_smul]
  rw [← hy, h3, map_sub, map_smul, hφ.one, smul_eq_mul, mul_one, sub_re, ofReal_re] at h2
  linarith

theorem _root_.RH.ThermalFlow.NState.norm_le (hφ : NState e φ) (x : H →L[ℂ] H) : ‖φ x‖ ≤ ‖x‖ := by
  have h1 := hφ.cs (star x) 1
  rw [star_star, star_one, one_mul, mul_one, hφ.one, one_re, mul_one] at h1
  exact le_of_sq_le_sq (h1.trans (hφ.sq_le x)) (norm_nonneg _)

/-- The part of a state above finitely many levels is small, for all observables of bounded size at once. -/
theorem tail_le (hφ : NState e φ) (S : Finset ι) (x : H →L[ℂ] H) {C : ℝ} (hx : ‖x‖ ≤ C) : ‖φ (x * (1 - slab e S))‖ ≤ √(C ^ 2 * (φ (1 - slab e S)).re) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := hφ.cs (star x) (1 - slab e S)
  rw [slab_star, slab_sq, star_star] at h
  have h0 : 0 ≤ (φ (1 - slab e S)).re := by
    have := (Complex.nonneg_iff.1 (hφ.pos (1 - slab e S))).1; rwa [slab_star, slab_sq] at this
  exact h.trans (mul_le_mul_of_nonneg_right ((hφ.sq_le x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)) h0)

theorem norm_flow_le (t : ℝ) (b : H →L[ℂ] H) : ‖flow U t b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  show ‖U t (b ((U t).symm x))‖ ≤ _
  rw [(U t).norm_map]
  exact (b.le_opNorm _).trans (by rw [(U t).symm.norm_map])

/-- One column of the observable, carried by the clock. -/
theorem flow_jump_col (hU : Clock e E U) (a b : H →L[ℂ] H) (s : ℝ) (j : ι) :
    a * flow U s b * jump e j j = exp (-(I * s * E j)) • InnerProductSpace.rankOne ℂ (a (U s (b (e j)))) (e j) := by
  ext x
  show a (U s (b ((U s).symm (jump e j j x)))) = exp (-(I * s * E j)) • (InnerProductSpace.rankOne ℂ (a (U s (b (e j)))) (e j) x)
  rw [jump_apply, map_smul, hU.symm_apply, InnerProductSpace.rankOne_apply]
  simp only [map_smul]
  rw [smul_comm]

/-- **Every two-time correlation returns**, in every state on the levels. -/
theorem mean_returns (hU : Clock e E U) (hφ : NState e φ) (a b : H →L[ℂ] H) : Returns fun t => φ (a * flow U t b) := by
  intro ε hε T
  set C : ℝ := ‖a‖ * ‖b‖
  have hC : ∀ s, ‖a * flow U s b‖ ≤ C := fun s => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_flow_le s b) (norm_nonneg _))
  obtain ⟨S, hS⟩ := ((tendsto_order.1 (hφ.tail (C ^ 2))).2 (ε / 4) (by linarith)).exists
  set K : ℝ := ∑ j ∈ S, ‖a‖ * (‖b (e j)‖ + 1) with hKe
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  set δ : ℝ := ε / (4 * (K + 1)) with hδe
  have hδ : 0 < δ := by positivity
  obtain ⟨t, h1, h2⟩ := vectors_return hU S (fun j => b (e j)) hδ T
  refine ⟨t, h1, fun s => ?_⟩
  have split : ∀ x : H →L[ℂ] H, φ x = φ (x * (1 - slab e S)) + ∑ j ∈ S, φ (x * jump e j j) := fun x => by
    rw [← map_sum, ← Finset.mul_sum, ← map_add, mul_sub, mul_one]
    congr 1; rw [slab]; abel
  have hj : ∀ j ∈ S, ‖φ (a * flow U (s + t) b * jump e j j) - φ (a * flow U s b * jump e j j)‖ ≤ ‖a‖ * (‖b (e j)‖ + 1) * δ := fun j hj => by
    obtain ⟨p1, p2⟩ := h2 j hj
    set w := b (e j)
    set θ : ℂ := exp (-(I * t * E j)) with hθe
    have hθ : ‖θ - 1‖ < δ := by
      have e0 : θ * exp (I * (t * E j : ℝ)) = 1 := by rw [hθe, ← exp_add, ← exp_zero]; congr 1; push_cast; ring
      have e2 : θ - 1 = -(θ * (exp (I * (t * E j : ℝ)) - 1)) := by rw [mul_sub, e0]; ring
      have h0 : ‖θ‖ = 1 := by
        have := norm_phase (-(t * E j)); rw [← this, hθe]; congr 2; push_cast; ring
      rw [e2, norm_neg, norm_mul, h0, one_mul]; exact p1
    have e1 : a * flow U (s + t) b * jump e j j - a * flow U s b * jump e j j =
        exp (-(I * s * E j)) • InnerProductSpace.rankOne ℂ (a (U s (θ • U t w - w))) (e j) := by
      rw [flow_jump_col hU, flow_jump_col hU, hU.add]
      have e3 : exp (-(I * ((s + t : ℝ) : ℂ) * E j)) = exp (-(I * s * E j)) * θ := by rw [hθe, ← exp_add]; congr 1; push_cast; ring
      ext x
      simp only [e3, sub_apply, smul_apply, InnerProductSpace.rankOne_apply, map_sub, map_smul, smul_sub, mul_smul]
      rw [smul_comm θ]
    have h0 : ‖exp (-(I * s * E j))‖ = 1 := by
      have := norm_phase (-(s * E j)); rw [← this]; congr 2; push_cast; ring
    rw [← map_sub, e1, map_smul, smul_eq_mul, norm_mul, h0, one_mul]
    refine (hφ.norm_le _).trans ?_
    rw [InnerProductSpace.norm_rankOne, e.orthonormal.1 j, mul_one]
    refine (a.le_opNorm _).trans ?_
    rw [(U s).norm_map, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have e2 : θ • U t w - w = (θ - 1) • U t w + (U t w - w) := by rw [sub_smul, one_smul]; abel
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, (U t).norm_map]
    have : ‖θ - 1‖ * ‖w‖ ≤ δ * ‖w‖ := mul_le_mul_of_nonneg_right hθ.le (norm_nonneg _)
    linarith
  have hsum : ‖∑ j ∈ S, φ (a * flow U (s + t) b * jump e j j) - ∑ j ∈ S, φ (a * flow U s b * jump e j j)‖ ≤ ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hj)).trans ?_
    rw [← Finset.sum_mul, ← hKe]
    have : (K + 1) * δ = ε / 4 := by rw [hδe]; field_simp
    nlinarith
  have t1 := (tail_le hφ S _ (hC (s + t))).trans_lt hS
  have t2 := (tail_le hφ S _ (hC s)).trans_lt hS
  show ‖φ (a * flow U (s + t) b) - φ (a * flow U s b)‖ < ε
  rw [split (a * flow U (s + t) b), split (a * flow U s b), add_sub_add_comm]
  refine (norm_add_le _ _).trans_lt ?_
  have t3 := norm_sub_le (φ (a * flow U (s + t) b * (1 - slab e S))) (φ (a * flow U s b * (1 - slab e S)))
  linarith

theorem mean_returns_one (hU : Clock e E U) (hφ : NState e φ) (b : H →L[ℂ] H) : Returns fun t => φ (flow U t b) := by
  simpa only [one_mul] using mean_returns hU hφ 1 b

theorem flow_zero (hU : Clock e E U) (b : H →L[ℂ] H) : flow U 0 b = b := by
  have h : ∀ x, U 0 x = x := fun x => by
    have := hU.add 0 0 x; rw [add_zero] at this; exact ((U 0).injective this).symm
  ext x
  show U 0 (b ((U 0).symm x)) = b x
  rw [h]; congr 1; exact (U 0).symm_apply_eq.2 (h x).symm

/-- **Every observable settles exactly when nothing moves.** -/
theorem settles_iff (hU : Clock e E U) (hφ : NState e φ) : (∀ b, ∃ L, Tendsto (fun t => φ (flow U t b)) atTop (𝓝 L)) ↔ Steady U φ := by
  refine ⟨fun h t b => ?_, fun h b => ⟨φ b, by simp only [h _ b]; exact tendsto_const_nhds⟩⟩
  obtain ⟨L, hL⟩ := h b
  have h1 := (mean_returns_one hU hφ b).still hL
  have h2 := h1 0
  simp only [flow_zero hU] at h2
  exact (h1 t).trans h2.symm

/-- **A mean that only ever grows is constant**: no observable is a clock that runs one way. -/
theorem no_second_law (hU : Clock e E U) (hφ : NState e φ) (b : H →L[ℂ] H) (hm : Monotone fun t => (φ (flow U t b)).re) (t : ℝ) : (φ (flow U t b)).re = (φ b).re := by
  have := (mean_returns_one hU hφ b).one_way hm t 0
  simpa only [flow_zero hU] using this

/-- **A state that tends to another is that other already.** -/
theorem never_warms (hU : Clock e E U) (hφ : NState e φ) (h : ∀ b, Tendsto (fun t => φ (flow U t b)) atTop (𝓝 (ψ b))) : φ = ψ :=
  LinearMap.ext fun b => by
    have := (mean_returns_one hU hφ b).still (h b) 0
    simpa only [flow_zero hU] using this

end RH.CascadeScout
