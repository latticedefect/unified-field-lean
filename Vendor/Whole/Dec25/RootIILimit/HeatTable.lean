import Vendor.Whole.Dec25.RootIILimit.FlipOpen

/-!
# The entropy of the flips on the lattice of the table

`levelP T n hε x k` is the probability that the state `x` of `n + 1` points is in the level number `k` of the Hamiltonian at the coupling `ε`; `flipEntropy` its entropy `∑ −P log P`.

* **`UniformFlipEntropy`** (a named proposition, **not proved**): the entropy of the levels of the states made by insertions is bounded uniformly in the number of points on every bounded interval of
  times. It is what `HeatLattice.lean` proves for the free lattice in place of `UniformEnergy` (there for the numbers of quanta of the modes).
* What it gives: **`exists_level_of_entropy`**: some level carries at least `e^{−S}` of the state, for every `n`. **`uniformFlips_of_entropy`**: if in addition the lowest level is the likeliest
  (`LowestLikeliest`, a named proposition, not proved), `UniformFlips` (`FlipOpen.lean`) holds, and so the evolved reference state of the limit is not orthogonal to the reference state of the later time
  (`reference_overlap_pos`).
* What it does not give: **`entropy_not_heat`**: at every number of points and every coupling there are states with half their weight in the lowest level, the entropy `log 2` and a heat as large as
  one likes. So neither proposition bounds the heat, and with `comm_le_root` (`SpeedForm.lean`), which bounds the speed of an insertion by the heat, they do not bound the speed: `UniformSpeed` and `UniformTimes` do
  not follow from a bound on the entropy alone by that route. For the same reason a bound on the entropy does not contradict `heat_unbounded_of_field` (`FlipGap.lean`), which asks for heat that is not
  bounded in the number of points.

Used by name: `eigB`, `eigSpec`, `hasSum_norm_sq`, `flipProb`, `heat_hasSum` (`FlipHeat.lean`), `UniformFlips` (`FlipOpen.lean`), `act`, `norm_act` (`Words.lean`), `vac0` (`Existence.lean`).
New: the statements above. `exists_level_of_entropy` holds for every probability on the levels, and `entropy_not_heat` for every Hamiltonian with levels that tend to infinity: nothing here is special to
the table.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-- The probability of the level number `k`. -/
def levelP (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x : HN (n + 1)) (k : ℕ) : ℝ := ‖⟪eigB T (n + 1) hε k, x⟫_ℂ‖ ^ 2

/-- The entropy of the levels of a state. -/
def flipEntropy (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x : HN (n + 1)) : ℝ := ∑' k, Real.negMulLog (levelP T n hε x k)

/-- A probability on the levels with entropy at most `S` has a level with probability at least `e^{−S}`. -/
theorem exists_level {P : ℕ → ℝ} (h0 : ∀ k, 0 ≤ P k) (h1 : HasSum P 1) (hs : Summable fun k => Real.negMulLog (P k)) {S : ℝ} (hS : ∑' k, Real.negMulLog (P k) ≤ S) :
    ∃ k, Real.exp (-S) ≤ P k := by
  by_contra hc
  push Not at hc
  have h2 : ∀ k, S * P k ≤ Real.negMulLog (P k) := fun k => by
    rcases (h0 k).eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.log_lt_log h (hc k)
      rw [Real.log_exp] at this
      rw [Real.negMulLog]; nlinarith
  obtain ⟨k, hk⟩ : ∃ k, 0 < P k := by
    by_contra hn
    push Not at hn
    have : P = fun _ => 0 := funext fun k => le_antisymm (hn k) (h0 k)
    rw [this] at h1
    exact zero_ne_one (hasSum_zero.unique h1)
  have h3 : S * P k < Real.negMulLog (P k) := by
    have := Real.log_lt_log hk (hc k)
    rw [Real.log_exp] at this
    rw [Real.negMulLog]; nlinarith
  have := hasSum_lt h2 h3 (h1.mul_left S) hs.hasSum
  linarith

/-- **Some level carries at least `e^{−S}` of a state whose entropy is at most `S`.** -/
theorem exists_level_of_entropy (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {x : HN (n + 1)} (hx : ‖x‖ = 1) (hs : Summable fun k => Real.negMulLog (levelP T n hε x k)) {S : ℝ}
    (hS : flipEntropy T n hε x ≤ S) : ∃ k, Real.exp (-S) ≤ levelP T n hε x k :=
  exists_level (fun _ => sq_nonneg _) (by have := hasSum_norm_sq T n hε x; rwa [hx, one_pow] at this) hs hS

section props

variable {ι : Type*} (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ω : ∀ n, ι → HN (n + 1))

variable (L) in
/-- **The entropy of the flips of the states made by insertions is bounded uniformly in the number of points**, on every bounded interval of times. A named proposition: not proved for the Gowdy
couplings. The heat of the states may grow with `n`. -/
def UniformFlipEntropy : Prop := ∀ (i : ι) (w : List (Insertion L)) (R : ℝ), ∃ S : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R) R,
  Summable (fun k => Real.negMulLog (levelP T n (eps_nonneg g n r) (V n r 0 (act n A (V n) (ω n i) w)) k)) ∧
    flipEntropy T n (eps_nonneg g n r) (V n r 0 (act n A (V n) (ω n i) w)) ≤ S

/-- The lowest level of each time is the likeliest one in the evolved lowest state of the time `0`, for all large numbers of points. Not proved. -/
def LowestLikeliest : Prop := ∀ r : ℝ, ∀ᶠ n in atTop, ∀ k, levelP T n (eps_nonneg g n r) (V n r 0 (vac0 T g n ())) k ≤ levelP T n (eps_nonneg g n r) (V n r 0 (vac0 T g n ())) 0

/-- **`UniformFlips` from the entropy**, where the lowest level is the likeliest. -/
theorem uniformFlips_of_entropy (H : UniformFlipEntropy T L g A V (vac0 T g)) (H' : LowestLikeliest T g V) : UniformFlips T g V := by
  intro τ
  obtain ⟨S, hS⟩ := H () [] |τ|
  refine ⟨Real.exp (-S), Real.exp_pos _, ?_⟩
  filter_upwards [hS, H' τ] with n h1 h2
  obtain ⟨hs, h3⟩ := h1 τ ⟨neg_abs_le τ, le_abs_self τ⟩
  have nx : ‖V n τ 0 (vac0 T g n ())‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact norm_vac _ _ _
  obtain ⟨k, hk⟩ := exists_level_of_entropy T n (eps_nonneg g n τ) nx hs h3
  have h4 := hk.trans (h2 k)
  have e : flipProb T n (eps_nonneg g n τ) (V n τ 0 (vac T (n + 1) (eps_nonneg g n 0))) = 1 - levelP T n (eps_nonneg g n τ) (V n τ 0 (vac0 T g n ())) 0 := rfl
  rw [e]; linarith

end props

/-- **A bound on the entropy is no bound on the heat**: at every number of points and every coupling, for every `E`, there is a state with probability `½` in the lowest level, which is a likeliest level, with
entropy `log 2`, and with heat larger than `E`. -/
theorem entropy_not_heat (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (E : ℝ) : ∃ q : QN (n + 1), ‖embN (n + 1) q‖ = 1 ∧ flipProb T n hε (embN (n + 1) q) = 1 / 2 ∧
    (∀ k, levelP T n hε (embN (n + 1) q) k ≤ levelP T n hε (embN (n + 1) q) 0) ∧ HasSum (fun k => Real.negMulLog (levelP T n hε (embN (n + 1) q) k)) (Real.log 2) ∧
    flipEntropy T n hε (embN (n + 1) q) = Real.log 2 ∧ E < enN T n ε q := by
  let S := eigSpec T n hε
  have ht : Tendsto (fun k => lamN T (n + 1) k ε) atTop atTop := S.tend
  obtain ⟨k, hk1, hk⟩ := ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop (2 * E + lamN T (n + 1) 0 ε))).exists
  have hk0 : k ≠ 0 := by omega
  set b := eigB T (n + 1) hε with hb
  have on := orthonormal_iff_ite.1 b.orthonormal
  set s : ℂ := ((√(1 / 2) : ℝ) : ℂ) with hs
  have ns : ‖s‖ ^ 2 = 1 / 2 := by rw [hs, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  set q : QN (n + 1) := s • S.φ 0 + s • S.φ k with hq
  have e : embN (n + 1) q = s • b 0 + s • b k := by
    have h1 : embN (n + 1) (S.φ 0) = b 0 := S.emb_φ 0
    have h2 : embN (n + 1) (S.φ k) = b k := S.emb_φ k
    rw [hq, map_add, map_smul, map_smul, h1, h2]
  have c : ∀ m, levelP T n hε (embN (n + 1) q) m = if m = 0 ∨ m = k then 1 / 2 else 0 := fun m => by
    have : ⟪b m, embN (n + 1) q⟫_ℂ = s * (if m = 0 then 1 else 0) + s * (if m = k then 1 else 0) := by
      rw [e, inner_add_right, inner_smul_right, inner_smul_right, on, on]
    rw [levelP, ← hb, this]
    by_cases h0 : m = 0
    · have : m ≠ k := by omega
      simp [h0, hk0.symm, ns]
    · by_cases h1 : m = k
      · simp [h1, hk0, ns]
      · simp [h0, h1]
  have co : ∀ f : ℝ → ℝ, f 0 = 0 → ∀ m, m ∉ ({0, k} : Finset ℕ) → f (levelP T n hε (embN (n + 1) q) m) = 0 := fun f hf m hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [c, if_neg hm, hf]
  have c0 : levelP T n hε (embN (n + 1) q) 0 = 1 / 2 := by rw [c, if_pos (Or.inl rfl)]
  have ck : levelP T n hε (embN (n + 1) q) k = 1 / 2 := by rw [c, if_pos (Or.inr rfl)]
  have z : ∀ m, m ∉ ({0, k} : Finset ℕ) → levelP T n hε (embN (n + 1) q) m = 0 := co (fun y => y) rfl
  have hn : ‖embN (n + 1) q‖ = 1 := by
    have h1 : ‖embN (n + 1) q‖ ^ 2 = ∑ m ∈ ({0, k} : Finset ℕ), levelP T n hε (embN (n + 1) q) m := (hasSum_norm_sq T n hε (embN (n + 1) q)).unique (hasSum_sum_of_ne_finset_zero z)
    rw [Finset.sum_pair hk0.symm, c0, ck] at h1
    have : ‖embN (n + 1) q‖ ^ 2 = 1 := by rw [h1]; norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hE : HasSum (fun k => Real.negMulLog (levelP T n hε (embN (n + 1) q) k)) (Real.log 2) := by
    have h1 : HasSum (fun k => Real.negMulLog (levelP T n hε (embN (n + 1) q) k)) (∑ m ∈ ({0, k} : Finset ℕ), Real.negMulLog (levelP T n hε (embN (n + 1) q) m)) :=
      hasSum_sum_of_ne_finset_zero (co Real.negMulLog Real.negMulLog_zero)
    rw [Finset.sum_pair hk0.symm, c0, ck] at h1
    have : Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2) = Real.log 2 := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    rwa [this] at h1
  refine ⟨q, hn, ?_, fun m => ?_, hE, hE.tsum_eq, ?_⟩
  · have : flipProb T n hε (embN (n + 1) q) = 1 - levelP T n hε (embN (n + 1) q) 0 := rfl
    rw [this, c0]; norm_num
  · rw [c0, c]; split_ifs <;> norm_num
  · have h1 := (heat_hasSum T n hε q).unique (hasSum_sum_of_ne_finset_zero (s := {0, k}) fun m hm => by
      have := z m hm
      rw [levelP] at this
      rw [this, mul_zero])
    have ck' : ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2 = 1 / 2 := ck
    rw [Finset.sum_pair hk0.symm, sub_self, zero_mul, zero_add, ck'] at h1
    rw [h1]; linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.exists_level_of_entropy
#print axioms RH.GravityLaw.RootIILimit.uniformFlips_of_entropy
#print axioms RH.GravityLaw.RootIILimit.entropy_not_heat
