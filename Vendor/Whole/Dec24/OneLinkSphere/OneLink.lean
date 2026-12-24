import Vendor.Whole.Dec22.YangMillsTheta.GenusGlue
import Vendor.Whole.Dec23.TransferOperator.LatticeGap
import Vendor.Whole.Dec23.TransferOperator.KernelChain
import Vendor.Whole.Dec24.TwoDTransfer.WilsonSlice

/-!
# The SU(2) one-link transfer operator and the sphere

The one-link kernel `K(x, y) = w_β(x y⁻¹)`, with `w_β = YMCentre.Toy2D.plaqWeight β`, is a continuous kernel on
`SU(2) × SU(2)`, and its operator on the real `L²(SU(2), Haar)` is `RH.TransferOperator.kerOp`.

* `iter_linkKer`: the `(n + 1)`-fold kernel is `RH.YangMillsTheta.disc β n (x y⁻¹)`, the glued disc of `n + 1`
  plaquettes; `cyclic_linkKer`: the cyclic integral of `n + 1` kernels is the sphere `genusZ β 0 n 0` (every `β`).
* `act_linkKer_chiC`, `kerOp_linkKer_chiC`: the characters are eigenvectors, `T χₖ = κₖ Z_β χₖ`.
* `linkKer_nonneg` (`β ≥ 0`): `0 ≤ ⟪f, T f⟫`, the kernel being the exponential of a Gram kernel of matrix entries;
  `linkKer_hasRatio`: a ratio below `1`.
* `sphere_spectrum`: one Hilbert basis of eigenvectors has `∑ᵢ λᵢⁿ⁺² = genusZ β 0 (n + 1) 0`;
  `genusZ_sphere_hasSum`: `genusZ β 0 n 0 = ∑ₖ (k + 1)² (κₖ Z_β)ⁿ⁺¹`.
* `card_eq_of_powerSum`: two nonnegative families with the same power sums for every exponent `T ≥ 2` have the same
  number of terms equal to each `c > 0`.
* `linkKer_hasRatio_exact` (`β > 0`): the operator has the ratio `ĉ₁ = YMCentre.Toy2D.cHat β 1` on all of `L²`, the top
  eigenvector being the constant function, with the multiplicities read off the sphere.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OneLinkSphere

open MeasureTheory Filter Topology StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)
open RH.TransferOperator (L2 kerOp cls HasRatio)
open RH.YangMillsTheta (disc surface genusZ)

/-! ## Sums of powers -/

section powerSum

variable {ι : Type*}

/-- **Finitely many terms above a positive level**: if `∑ λᵢ²` converges, `{i | c ≤ λᵢ}` is finite for `c > 0`. -/
theorem finite_le_of_summable {lam : ι → ℝ} (hs : Summable fun i => lam i ^ 2) {c : ℝ} (hc : 0 < c) :
    {i | c ≤ lam i}.Finite := by
  have h2 : ∀ᶠ i in cofinite, lam i ^ 2 < c ^ 2 :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
  refine (Filter.eventually_cofinite.1 h2).subset fun i (hi : c ≤ lam i) => ?_
  show ¬ lam i ^ 2 < c ^ 2
  exact not_lt.2 (pow_le_pow_left₀ hc.le hi 2)

/-- A constant on a finite level set sums to the size of the level set times the constant. -/
theorem hasSum_ite_const {lam : ι → ℝ} {M : ℝ} (hfin : {i | lam i = M}.Finite) (a : ℝ) :
    HasSum (fun i => if lam i = M then a else 0) ({i | lam i = M}.ncard * a) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
    (f := fun i => if lam i = M then a else 0) (s := hfin.toFinset)
    fun i hi => if_neg fun h => hi ((Set.Finite.mem_toFinset hfin).2 h)
  have e : ∑ b ∈ hfin.toFinset, (if lam b = M then a else 0) = ∑ _b ∈ hfin.toFinset, a :=
    Finset.sum_congr rfl fun b hb => if_pos ((Set.Finite.mem_toFinset hfin).1 hb)
  rw [e, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin] at h
  exact h

/-- **The top level of the power sums**: for `0 ≤ λᵢ ≤ M`, `∑ᵢ (λᵢ / M)^(T + 2)` tends to the number of `i` with
`λᵢ = M`. -/
theorem tendsto_powerSum {lam : ι → ℝ} (hl : ∀ i, 0 ≤ lam i) (hs : Summable fun i => lam i ^ 2) {M : ℝ}
    (hM : 0 < M) (hle : ∀ i, lam i ≤ M) :
    Tendsto (fun T : ℕ => ∑' i, (lam i / M) ^ (T + 2)) atTop (𝓝 ({i | lam i = M}.ncard : ℝ)) := by
  have hfin : {i | lam i = M}.Finite :=
    (finite_le_of_summable hs hM).subset fun i (hi : lam i = M) => hi.symm.le
  have hg := hasSum_ite_const hfin (1 : ℝ)
  rw [mul_one] at hg
  rw [← hg.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (f := fun T i => (lam i / M) ^ (T + 2))
    (bound := fun i => (lam i / M) ^ 2) ?_ (fun i => ?_) (Eventually.of_forall fun T i => ?_)
  · simp only [div_pow]
    exact hs.div_const _
  · have h0 : 0 ≤ lam i / M := div_nonneg (hl i) hM.le
    by_cases h : lam i = M
    · rw [if_pos h]
      simp only [h, div_self hM.ne', one_pow]
      exact tendsto_const_nhds
    · rw [if_neg h]
      have h1 : lam i / M < 1 := (div_lt_one hM).2 (lt_of_le_of_ne (hle i) h)
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_add_atTop_nat 2)
  · have h0 : 0 ≤ lam i / M := div_nonneg (hl i) hM.le
    have h1 : lam i / M ≤ 1 := (div_le_one hM).2 (hle i)
    show ‖(lam i / M) ^ (T + 2)‖ ≤ (lam i / M) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_pow_of_le_one h0 h1 (by omega)

theorem tsum_div_pow {lam : ι → ℝ} {S : ℕ → ℝ} (hsl : ∀ T, HasSum (fun i => lam i ^ (T + 2)) (S T)) (M : ℝ)
    (T : ℕ) : ∑' i, (lam i / M) ^ (T + 2) = S T / M ^ (T + 2) := by
  simp only [div_pow]
  exact ((hsl T).div_const _).tsum_eq

/-- **The top value has the same multiplicity** in two families with the same power sums, both bounded by it. -/
theorem ncard_eq_of_top {κ : Type*} {lam : ι → ℝ} {mu : κ → ℝ} (hl : ∀ i, 0 ≤ lam i) (hm : ∀ k, 0 ≤ mu k)
    {S : ℕ → ℝ} (hsl : ∀ T, HasSum (fun i => lam i ^ (T + 2)) (S T))
    (hsm : ∀ T, HasSum (fun k => mu k ^ (T + 2)) (S T)) {M : ℝ} (hM : 0 < M) (hle : ∀ i, lam i ≤ M)
    (hle' : ∀ k, mu k ≤ M) : {i | lam i = M}.ncard = {k | mu k = M}.ncard := by
  have t1 := tendsto_powerSum hl (by simpa using (hsl 0).summable) hM hle
  have t2 := tendsto_powerSum hm (by simpa using (hsm 0).summable) hM hle'
  simp only [tsum_div_pow hsl M, tsum_div_pow hsm M] at t1 t2
  exact_mod_cast tendsto_nhds_unique t1 t2

/-- Setting the terms equal to `M` to zero subtracts their contribution from every power sum. -/
theorem hasSum_zeroOut {lam : ι → ℝ} {S : ℕ → ℝ} (hsl : ∀ T, HasSum (fun i => lam i ^ (T + 2)) (S T)) {M : ℝ}
    (hfin : {i | lam i = M}.Finite) (T : ℕ) :
    HasSum (fun i => (if lam i = M then 0 else lam i) ^ (T + 2)) (S T - {i | lam i = M}.ncard * M ^ (T + 2)) := by
  refine ((hsl T).sub (hasSum_ite_const hfin (M ^ (T + 2)))).congr_fun fun i => ?_
  by_cases h : lam i = M
  · rw [if_pos h, if_pos h, h]
    simp
  · rw [if_neg h, if_neg h, sub_zero]

theorem ncard_eq_of_powerSum_aux {κ : Type*} (n : ℕ) : ∀ (lam : ι → ℝ) (mu : κ → ℝ) (S : ℕ → ℝ),
    (∀ i, 0 ≤ lam i) → (∀ k, 0 ≤ mu k) → (∀ T, HasSum (fun i => lam i ^ (T + 2)) (S T)) →
    (∀ T, HasSum (fun k => mu k ^ (T + 2)) (S T)) → ∀ c, 0 < c →
    {i | c ≤ lam i}.ncard + {k | c ≤ mu k}.ncard ≤ n → ∀ d, c ≤ d →
    {i | lam i = d}.ncard = {k | mu k = d}.ncard := by
  induction n with
  | zero =>
    intro lam mu S hl hm hsl hsm c hc hn d hd
    have hfl := finite_le_of_summable (by simpa using (hsl 0).summable) hc
    have hfm := finite_le_of_summable (by simpa using (hsm 0).summable) hc
    have h1 : {i | c ≤ lam i} = ∅ := (Set.ncard_eq_zero hfl).1 (by omega)
    have h2 : {k | c ≤ mu k} = ∅ := (Set.ncard_eq_zero hfm).1 (by omega)
    have e1 : {i | lam i = d} = ∅ := Set.eq_empty_of_forall_notMem fun i (hi : lam i = d) => by
      have : i ∈ {i | c ≤ lam i} := show c ≤ lam i by rw [hi]; exact hd
      rw [h1] at this
      exact this
    have e2 : {k | mu k = d} = ∅ := Set.eq_empty_of_forall_notMem fun k (hk : mu k = d) => by
      have : k ∈ {k | c ≤ mu k} := show c ≤ mu k by rw [hk]; exact hd
      rw [h2] at this
      exact this
    rw [e1, e2, Set.ncard_empty, Set.ncard_empty]
  | succ n ih =>
    intro lam mu S hl hm hsl hsm c hc hn d hd
    have hfl := finite_le_of_summable (by simpa using (hsl 0).summable) hc
    have hfm := finite_le_of_summable (by simpa using (hsm 0).summable) hc
    by_cases hne : ({i | c ≤ lam i}.Nonempty ∨ {k | c ≤ mu k}.Nonempty)
    swap
    · rw [not_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hne
      have e1 : {i | lam i = d} = ∅ := Set.eq_empty_of_forall_notMem fun i (hi : lam i = d) => by
        have : i ∈ {i | c ≤ lam i} := show c ≤ lam i by rw [hi]; exact hd
        rw [hne.1] at this
        exact this
      have e2 : {k | mu k = d} = ∅ := Set.eq_empty_of_forall_notMem fun k (hk : mu k = d) => by
        have : k ∈ {k | c ≤ mu k} := show c ≤ mu k by rw [hk]; exact hd
        rw [hne.2] at this
        exact this
      rw [e1, e2, Set.ncard_empty, Set.ncard_empty]
    -- the largest value at or above `c`
    have hVfin : (lam '' {i | c ≤ lam i} ∪ mu '' {k | c ≤ mu k}).Finite := (hfl.image lam).union (hfm.image mu)
    have hVne : (lam '' {i | c ≤ lam i} ∪ mu '' {k | c ≤ mu k}).Nonempty := by
      rcases hne with ⟨i, hi⟩ | ⟨k, hk⟩
      · exact ⟨lam i, Or.inl ⟨i, hi, rfl⟩⟩
      · exact ⟨mu k, Or.inr ⟨k, hk, rfl⟩⟩
    obtain ⟨M, hMV, hMmax⟩ := Set.exists_max_image _ id hVfin hVne
    have hcM : c ≤ M := by
      rcases hMV with ⟨i, hi, hiM⟩ | ⟨k, hk, hkM⟩
      · rw [← hiM]; exact hi
      · rw [← hkM]; exact hk
    have hM : 0 < M := hc.trans_le hcM
    have hle : ∀ i, lam i ≤ M := fun i => by
      by_cases h : c ≤ lam i
      · exact hMmax _ (Or.inl ⟨i, h, rfl⟩)
      · exact (not_le.1 h).le.trans hcM
    have hle' : ∀ k, mu k ≤ M := fun k => by
      by_cases h : c ≤ mu k
      · exact hMmax _ (Or.inr ⟨k, h, rfl⟩)
      · exact (not_le.1 h).le.trans hcM
    have htop := ncard_eq_of_top hl hm hsl hsm hM hle hle'
    -- set the top terms to zero
    have hfinl : {i | lam i = M}.Finite := hfl.subset fun i (h : lam i = M) => show c ≤ lam i by rw [h]; exact hcM
    have hfinm : {k | mu k = M}.Finite := hfm.subset fun k (h : mu k = M) => show c ≤ mu k by rw [h]; exact hcM
    have hsl' := hasSum_zeroOut hsl hfinl
    have hsm' := hasSum_zeroOut hsm hfinm
    rw [htop] at hsl'
    have hl' : ∀ i, 0 ≤ (if lam i = M then 0 else lam i) := fun i => by
      split_ifs
      · exact le_rfl
      · exact hl i
    have hm' : ∀ k, 0 ≤ (if mu k = M then 0 else mu k) := fun k => by
      split_ifs
      · exact le_rfl
      · exact hm k
    have hsubl : {i | c ≤ (if lam i = M then 0 else lam i)} ⊆ {i | c ≤ lam i} := fun i hi => by
      simp only [Set.mem_ofPred_eq] at hi ⊢
      split_ifs at hi with h
      · linarith
      · exact hi
    have hsubm : {k | c ≤ (if mu k = M then 0 else mu k)} ⊆ {k | c ≤ mu k} := fun k hk => by
      simp only [Set.mem_ofPred_eq] at hk ⊢
      split_ifs at hk with h
      · linarith
      · exact hk
    have hlt : {i | c ≤ (if lam i = M then 0 else lam i)}.ncard + {k | c ≤ (if mu k = M then 0 else mu k)}.ncard <
        {i | c ≤ lam i}.ncard + {k | c ≤ mu k}.ncard := by
      have h1 := Set.ncard_le_ncard hsubl hfl
      have h2 := Set.ncard_le_ncard hsubm hfm
      rcases hMV with ⟨i, hi, hiM⟩ | ⟨k, hk, hkM⟩
      · have h3 : {i | c ≤ (if lam i = M then 0 else lam i)} ⊂ {i | c ≤ lam i} := by
          refine (Set.ssubset_iff_of_subset hsubl).2 ⟨i, hi, fun h => ?_⟩
          simp only [Set.mem_ofPred_eq, if_pos hiM] at h
          linarith
        have := Set.ncard_lt_ncard h3 hfl
        omega
      · have h3 : {k | c ≤ (if mu k = M then 0 else mu k)} ⊂ {k | c ≤ mu k} := by
          refine (Set.ssubset_iff_of_subset hsubm).2 ⟨k, hk, fun h => ?_⟩
          simp only [Set.mem_ofPred_eq, if_pos hkM] at h
          linarith
        have := Set.ncard_lt_ncard h3 hfm
        omega
    have key := ih (fun i => if lam i = M then 0 else lam i) (fun k => if mu k = M then 0 else mu k)
      (fun T => S T - ({k | mu k = M}.ncard : ℝ) * M ^ (T + 2)) hl' hm' hsl' hsm' c hc (by omega)
    by_cases hdM : d = M
    · rw [hdM]
      exact htop
    · have hd0 : d ≠ 0 := (hc.trans_le hd).ne'
      have e1 : {i | (if lam i = M then 0 else lam i) = d} = {i | lam i = d} := Set.ext fun i => by
        simp only [Set.mem_ofPred_eq]
        split_ifs with h
        · exact ⟨fun h0 => absurd h0.symm hd0, fun h1 => absurd (h1.symm.trans h) hdM⟩
        · exact Iff.rfl
      have e2 : {k | (if mu k = M then 0 else mu k) = d} = {k | mu k = d} := Set.ext fun k => by
        simp only [Set.mem_ofPred_eq]
        split_ifs with h
        · exact ⟨fun h0 => absurd h0.symm hd0, fun h1 => absurd (h1.symm.trans h) hdM⟩
        · exact Iff.rfl
      rw [← e1, ← e2]
      exact key d hd

/-- **Power sums determine the multiplicities.** Two nonnegative families with the same sum of `T`-th powers for every
`T ≥ 2` have, for every `c > 0`, the same number of terms equal to `c`. -/
theorem card_eq_of_powerSum {κ : Type*} {lam : ι → ℝ} {mu : κ → ℝ} (hl : ∀ i, 0 ≤ lam i) (hm : ∀ k, 0 ≤ mu k)
    (h : ∀ T : ℕ, 2 ≤ T → ∃ S, HasSum (fun i => lam i ^ T) S ∧ HasSum (fun k => mu k ^ T) S) {c : ℝ}
    (hc : 0 < c) : Nat.card {i // lam i = c} = Nat.card {k // mu k = c} := by
  choose S hS using fun T : ℕ => h (T + 2) (by omega)
  have key := ncard_eq_of_powerSum_aux _ lam mu S hl hm (fun T => (hS T).1) (fun T => (hS T).2) c hc le_rfl c le_rfl
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at key
  exact key

/-- A family with multiplicities as a family on a sigma type. -/
theorem hasSum_sigma_fin {m : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {A : ℝ}
    (h : HasSum (fun k => (m k : ℝ) * g k) A) : HasSum (fun p : Σ k, Fin (m k) => g p.1) A := by
  have e : ∀ k, ∑ _ : Fin (m k), g k = (m k : ℝ) * g k := fun k => by simp
  have hs : Summable (fun p : Σ k, Fin (m k) => g p.1) := by
    refine (summable_sigma_of_nonneg (fun p => hg p.1)).2 ⟨fun k => (hasSum_fintype _).summable, ?_⟩
    refine h.summable.congr fun k => ?_
    rw [tsum_fintype, e]
  have h2 := hs.hasSum.sigma fun k => hasSum_fintype (fun _ : Fin (m k) => g k)
  simp only [e] at h2
  rw [h.unique h2]
  exact hs.hasSum

end powerSum

/-! ## The ratio from a Hilbert basis of eigenvectors -/

/-- **The ratio from an eigenbasis**: if the eigenvalue `λ` of the unit vector `Ω` belongs to one basis vector only and
every other eigenvalue has `|λᵢ| ≤ r λ`, then `HasRatio T r` with this `Ω`. -/
theorem hasRatio_of_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
    (e : HilbertBasis ι ℝ H) {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {ev : ι → ℝ}
    (he : ∀ i, T (e i) = ev i • e i) {lam r : ℝ} {Ω : H} (hl : 0 < lam) (hr : 0 ≤ r) (hΩ : ‖Ω‖ = 1)
    (hT : T Ω = lam • Ω) {i₀ : ι} (huniq : ∀ i, ev i = lam → i = i₀) (hb : ∀ i, i ≠ i₀ → |ev i| ≤ r * lam) :
    HasRatio T r := by
  refine ⟨lam, Ω, hl, hΩ, hT, fun f hfo => ?_⟩
  have hei : ∀ i (g : H), inner ℝ (e i) (T g) = ev i * inner ℝ (e i) g := fun i g => by
    have h1 : inner ℝ (T (e i)) g = inner ℝ (e i) (T g) := hs (e i) g
    rw [← h1, he, real_inner_smul_left]
  have hoff : ∀ i, i ≠ i₀ → inner ℝ (e i) Ω = 0 := fun i hi => by
    have h1 := hei i Ω
    rw [hT, inner_smul_right] at h1
    have h2 : (lam - ev i) * inner ℝ (e i) Ω = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun h => hi (huniq i h.symm))
  have hrep : Ω = inner ℝ (e i₀) Ω • e i₀ := by
    have h1 := e.hasSum_repr Ω
    have h2 : HasSum (fun i => e.repr Ω i • e i) (e.repr Ω i₀ • e i₀) :=
      hasSum_single i₀ fun i hi => by rw [e.repr_apply_apply, hoff i hi, zero_smul]
    have h3 := h1.unique h2
    rw [e.repr_apply_apply] at h3
    exact h3
  have ha : inner ℝ (e i₀) Ω ≠ 0 := fun h0 => by
    have h1 : Ω = 0 := by rw [hrep, h0, zero_smul]
    rw [h1, norm_zero] at hΩ
    exact zero_ne_one hΩ
  have hf0 : inner ℝ (e i₀) f = 0 := by
    rw [hrep, real_inner_smul_left] at hfo
    exact (mul_eq_zero.1 hfo).resolve_left ha
  have hnorm : ∀ g : H, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  have hTn : HasSum (fun i => ev i ^ 2 * inner ℝ (e i) f ^ 2) (‖T f‖ ^ 2) := by
    refine (hnorm (T f)).congr_fun fun i => ?_
    rw [hei]; ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hr hl.le) (norm_nonneg f))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) hTn ((hnorm f).mul_left _)
  by_cases hi : i = i₀
  · rw [hi, hf0]; simp
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb i hi) 2

/-! ## The one-link kernel -/

/-- **The one-link transfer kernel** of 2D SU(2) lattice Yang–Mills: `K(x, y) = w_β(x y⁻¹)`, the Wilson weight of the
plaquette between two links. -/
def linkKer (β : ℝ) : C(SUN 2 × SUN 2, ℝ) :=
  ⟨fun p => plaqWeight β (p.1 * p.2⁻¹), (continuous_plaqWeight β).comp (continuous_fst.mul continuous_snd.inv)⟩

theorem linkKer_apply (β : ℝ) (x y : SUN 2) : linkKer β (x, y) = plaqWeight β (x * y⁻¹) := rfl

theorem plaqWeight_mul_comm (β : ℝ) (A B : SUN 2) : plaqWeight β (A * B) = plaqWeight β (B * A) := by
  have h := plaqWeight_conj β A (B * A)
  rwa [show A * (B * A) * A⁻¹ = A * B by group] at h

/-- The one-link kernel is symmetric. -/
theorem linkKer_symm (β : ℝ) (x y : SUN 2) : linkKer β (x, y) = linkKer β (y, x) := by
  rw [linkKer_apply, linkKer_apply, ← plaqWeight_inv β (x * y⁻¹), mul_inv_rev, inv_inv]

/-- The one-link kernel is invariant under left translation of both arguments. -/
theorem linkKer_mul_left (β : ℝ) (g x y : SUN 2) : linkKer β (g * x, g * y) = linkKer β (x, y) := by
  rw [linkKer_apply, linkKer_apply, show g * x * (g * y)⁻¹ = g * (x * y⁻¹) * g⁻¹ by group, plaqWeight_conj]

/-- **The iterated one-link kernel is the glued disc**: `Kⁿ⁺¹(x, y) = disc β n (x y⁻¹)`, for every `β`. It joins
`RH.TransferOperator.iter` with `RH.YangMillsTheta.disc`. -/
theorem iter_linkKer (β : ℝ) (n : ℕ) (x y : SUN 2) :
    RH.TransferOperator.iter (sunHaar 2) (linkKer β) n (x, y) = disc β n (x * y⁻¹) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    show ∫ z, linkKer β (x, z) * RH.TransferOperator.iter (sunHaar 2) (linkKer β) n (z, y) ∂sunHaar 2 =
      ∫ U, disc β n U * plaqWeight β (U⁻¹ * (x * y⁻¹)) ∂sunHaar 2
    rw [← integral_mul_right_eq_self (μ := sunHaar 2) (fun U => disc β n U * plaqWeight β (U⁻¹ * (x * y⁻¹))) y⁻¹]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hw : plaqWeight β ((z * y⁻¹)⁻¹ * (x * y⁻¹)) = plaqWeight β (x * z⁻¹) := by
      rw [show (z * y⁻¹)⁻¹ * (x * y⁻¹) = y * (z⁻¹ * x) * y⁻¹ by group, plaqWeight_conj, plaqWeight_mul_comm]
    simp only [ih, linkKer_apply, hw]
    ring

/-- **The SU(2) sphere is the trace of the one-link transfer operator**: the cyclic integral of `n + 1` one-link kernels
is `genusZ β 0 n 0`, the closed surface of genus `0` with `n + 1` plaquettes, for every `β`. It joins
`RH.TransferOperator.cyclic` with `RH.YangMillsTheta.genusZ`. -/
theorem cyclic_linkKer (β : ℝ) (n : ℕ) :
    RH.TransferOperator.cyclic (sunHaar 2) (linkKer β) (n + 1) = genusZ β 0 n 0 := by
  rw [RH.TransferOperator.cyclic_eq_iter]
  simp only [iter_linkKer, mul_inv_cancel, integral_const, probReal_univ, one_smul]
  show disc β n 1 = surface β 0 n (YMIRBasin.ConcreteHaar.negOne ^ (0 : ZMod 2).val)
  rw [ZMod.val_zero, pow_zero]
  rfl

/-- The character `χₖ` as a continuous function. -/
def chiC (k : ℕ) : C(SUN 2, ℝ) := ⟨chiK k, continuous_chiK k⟩

/-- **The characters are eigenfunctions of the one-link kernel**: `∫ K(x, y) χₖ(y) dy = κₖ Z_β χₖ(x)`, for every `β`. -/
theorem act_linkKer_chiC (β : ℝ) (k : ℕ) :
    RH.TransferOperator.act (sunHaar 2) (linkKer β) (chiC k) = (kappa β k * Zβ β) • chiC k := by
  ext x
  rw [RH.TransferOperator.act_apply, ContinuousMap.smul_apply, smul_eq_mul]
  show ∫ y, plaqWeight β (x * y⁻¹) * chiK k y ∂sunHaar 2 = kappa β k * Zβ β * chiK k x
  calc ∫ y, plaqWeight β (x * y⁻¹) * chiK k y ∂sunHaar 2
      = ∫ y, plaqWeight β (x * y⁻¹⁻¹) * chiK k y⁻¹ ∂sunHaar 2 :=
        (integral_inv_eq_self (fun y => plaqWeight β (x * y⁻¹) * chiK k y) (sunHaar 2)).symm
    _ = ∫ y, plaqWeight β (x * (x⁻¹ * y)⁻¹⁻¹) * chiK k (x⁻¹ * y)⁻¹ ∂sunHaar 2 :=
        (integral_mul_left_eq_self (μ := sunHaar 2) (fun y => plaqWeight β (x * y⁻¹⁻¹) * chiK k y⁻¹) x⁻¹).symm
    _ = ∫ y, plaqWeight β y * chiK k (y * x⁻¹) ∂sunHaar 2 := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [inv_inv, mul_inv_cancel_left, chiK_inv, chiK_mul_comm]
    _ = kappa β k * Zβ β * chiK k x⁻¹ := step_eigen openSU2CharacterStatements β k x⁻¹
    _ = kappa β k * Zβ β * chiK k x := by rw [chiK_inv]

/-- **The characters are eigenvectors of the one-link transfer operator**: `T χₖ = κₖ Z_β χₖ` in `L²`. It joins
`YMCentre.Toy2D.step_eigen` with `RH.TransferOperator.kerOp`. -/
theorem kerOp_linkKer_chiC (β : ℝ) (k : ℕ) :
    kerOp (sunHaar 2) (linkKer β) (cls (sunHaar 2) (chiC k)) = (kappa β k * Zβ β) • cls (sunHaar 2) (chiC k) := by
  rw [← RH.TransferOperator.cls_act, act_linkKer_chiC]
  exact map_smul (ContinuousMap.toLp 2 (sunHaar 2) ℝ) _ _

/-! ## Positivity and the gap -/

/-- The real and imaginary parts of the entries of a matrix of `SU(2)`, scaled by `√(β/2)`. -/
def gram (β : ℝ) (j : Fin 2 × Fin 2 × Bool) (x : SUN 2) : ℝ :=
  Real.sqrt (β / 2) * (if j.2.2 then ((x : Matrix (Fin 2) (Fin 2) ℂ) j.1 j.2.1).re
    else ((x : Matrix (Fin 2) (Fin 2) ℂ) j.1 j.2.1).im)

theorem continuous_gram (β : ℝ) (j : Fin 2 × Fin 2 × Bool) : Continuous (gram β j) := by
  have h : Continuous fun x : SUN 2 => (x : Matrix (Fin 2) (Fin 2) ℂ) j.1 j.2.1 :=
    continuous_subtype_val.matrix_elem _ _
  unfold gram
  refine continuous_const.mul ?_
  split_ifs
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

theorem abs_gram_le (β : ℝ) (j : Fin 2 × Fin 2 × Bool) (x : SUN 2) : |gram β j x| ≤ Real.sqrt (β / 2) := by
  have hn := entry_norm_bound_of_unitary x.2.1 j.1 j.2.1
  unfold gram
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans hn
  · exact (Complex.abs_im_le_norm _).trans hn

/-- **The one-link kernel is the exponential of a Gram kernel** (`β ≥ 0`): `w_β(x y⁻¹) = exp(∑ⱼ φⱼ(x) φⱼ(y))`, the
`φⱼ` being the entries of the matrix scaled by `√(β/2)`. -/
theorem linkKer_eq_exp_gram {β : ℝ} (hβ : 0 ≤ β) (x y : SUN 2) :
    linkKer β (x, y) = Real.exp (∑ j, gram β j x * gram β j y) := by
  rw [linkKer_apply, plaqWeight]
  congr 1
  have hsq : Real.sqrt (β / 2) * Real.sqrt (β / 2) = β / 2 := Real.mul_self_sqrt (by linarith)
  have hJ : ∑ j, gram β j x * gram β j y = β / 2 * ∑ a, ∑ b,
      (((y : Matrix (Fin 2) (Fin 2) ℂ) a b).re * ((x : Matrix (Fin 2) (Fin 2) ℂ) a b).re +
        ((y : Matrix (Fin 2) (Fin 2) ℂ) a b).im * ((x : Matrix (Fin 2) (Fin 2) ℂ) a b).im) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_bool]
    simp only [gram, if_true, Bool.false_eq_true, if_false]
    linear_combination (((x : Matrix (Fin 2) (Fin 2) ℂ) a b).re * ((y : Matrix (Fin 2) (Fin 2) ℂ) a b).re +
      ((x : Matrix (Fin 2) (Fin 2) ℂ) a b).im * ((y : Matrix (Fin 2) (Fin 2) ℂ) a b).im) * hsq
  rw [hJ, halfReTr, RH.TransferOperator.re_trace_mul_inv y x]
  ring

/-- **The one-link transfer operator is positive** (`β ≥ 0`): `0 ≤ ⟪f, T f⟫` for every `f ∈ L²(SU(2))`. It applies
`RH.TransferOperator.exp_form_nonneg` to the one-link kernel. -/
theorem linkKer_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : L2 (sunHaar 2)) :
    0 ≤ inner ℝ f (kerOp (sunHaar 2) (linkKer β) f) := by
  rw [RH.TransferOperator.inner_kerOp]
  have h := RH.TransferOperator.exp_form_nonneg (sunHaar 2) (gram β) (fun j => (continuous_gram β j).measurable)
    (abs_gram_le β) (RH.TransferOperator.integrable_L2 (sunHaar 2) f)
  have e : ∀ p : SUN 2 × SUN 2, linkKer β p * (f p.1 * f p.2) =
      Real.exp (∑ j, gram β j p.1 * gram β j p.2) * (f p.1 * f p.2) := fun ⟨x, y⟩ => by
    rw [linkKer_eq_exp_gram hβ x y]
  simp only [e]
  exact h

/-- An eigenvalue of a unit eigenvector of the one-link operator is `≥ 0` (`β ≥ 0`). -/
theorem eigen_nonneg {β : ℝ} (hβ : 0 ≤ β) {f : L2 (sunHaar 2)} {c : ℝ}
    (hf : kerOp (sunHaar 2) (linkKer β) f = c • f) (h1 : ‖f‖ = 1) : 0 ≤ c := by
  have h := linkKer_nonneg hβ f
  rw [hf, inner_smul_right, real_inner_self_eq_norm_sq, h1] at h
  simpa using h

/-- **A gap for the one-link transfer operator** (`β ≥ 0`): a ratio `r < 1`, by `RH.TransferOperator.exists_hasRatio`,
the 2D one-link analogue of `RH.TransferOperator.transfer_hasRatio`. -/
theorem linkKer_hasRatio {β : ℝ} (hβ : 0 ≤ β) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ HasRatio (kerOp (sunHaar 2) (linkKer β)) r := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SUN 2 × SUN 2))
    (linkKer β).continuous.continuousOn
  exact RH.TransferOperator.exists_hasRatio (sunHaar 2) (linkKer_symm β) (plaqWeight_pos β (p.1 * p.2⁻¹))
    (fun q => hp (Set.mem_univ q)) (linkKer_nonneg hβ)

/-! ## The spectrum from the sphere -/

/-- **The sphere is the spectral sum of the one-link operator**: one Hilbert basis of eigenvectors has
`∑ᵢ λᵢⁿ⁺² = genusZ β 0 (n + 1) 0` for every `n`, for every `β`. It joins `RH.TransferOperator.hasSum_eigenvalues` with
`RH.YangMillsTheta.genusZ` at genus `0`. -/
theorem sphere_spectrum (β : ℝ) : ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 (sunHaar 2)))
    (lam : ι → ℝ), (∀ i, kerOp (sunHaar 2) (linkKer β) (e i) = lam i • e i) ∧
      ∀ n : ℕ, HasSum (fun i => lam i ^ (n + 2)) (genusZ β 0 (n + 1) 0) := by
  obtain ⟨ι, hι, e, lam, he, hs⟩ := RH.TransferOperator.hasSum_eigenvalues (sunHaar 2) (linkKer_symm β)
  exact ⟨ι, hι, e, lam, he, fun n => by rw [← cyclic_linkKer β (n + 1)]; exact hs n⟩

/-- **Migdal's sum on the sphere** (`β > 0`): `genusZ β 0 n 0 = ∑ₖ (k + 1)² (κₖ Z_β)ⁿ⁺¹`, the eigenvalue `κₖ Z_β` of
`χₖ` counted `(k + 1)²` times. -/
theorem genusZ_sphere_hasSum {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (kappa β k * Zβ β) ^ (n + 1)) (genusZ β 0 n 0) := by
  have h := (RH.YangMillsTheta.genusZ_hasSum hβ 0 n 0).mul_left (Zβ β ^ (n + 1))
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (Zβ_pos β).ne')] at h
  refine h.congr_fun fun k => ?_
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul, Nat.cast_zero, sub_zero]
  rw [mul_pow]
  norm_cast
  ring

/-- The eigenvalue `κₖ Z_β` repeated `(k + 1)²` times. -/
def pwEigen (β : ℝ) (p : Σ k : ℕ, Fin ((k + 1) ^ 2)) : ℝ := kappa β p.1 * Zβ β

theorem kappa_lt_one {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 1 ≤ k) : kappa β k < 1 := by
  rw [kappa_eq_cHat openSU2CharacterStatements]
  exact (RH.TwoDTransfer.cHat_antitone hβ hk).trans_lt (RH.TwoDTransfer.cHat_one_lt_one hβ)

theorem pwEigen_nonneg {β : ℝ} (hβ : 0 < β) (p : Σ k : ℕ, Fin ((k + 1) ^ 2)) : 0 ≤ pwEigen β p := by
  unfold pwEigen
  rw [kappa_eq_cHat openSU2CharacterStatements]
  exact mul_nonneg (cHat_pos hβ _).le (Zβ_pos β).le

theorem pwEigen_hasSum {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    HasSum (fun p => pwEigen β p ^ (n + 2)) (genusZ β 0 (n + 1) 0) := by
  have hg : ∀ k : ℕ, 0 ≤ (kappa β k * Zβ β) ^ (n + 2) := fun k => by
    rw [kappa_eq_cHat openSU2CharacterStatements]
    exact pow_nonneg (mul_nonneg (cHat_pos hβ _).le (Zβ_pos β).le) _
  refine hasSum_sigma_fin (m := fun k => (k + 1) ^ 2) (g := fun k => (kappa β k * Zβ β) ^ (n + 2)) hg ?_
  refine (genusZ_sphere_hasSum hβ (n + 1)).congr_fun fun k => ?_
  push_cast
  ring

/-- `Z_β` is taken by `κ₀ Z_β` alone, once. -/
theorem card_pwEigen_top {β : ℝ} (hβ : 0 < β) : Nat.card {p // pwEigen β p = Zβ β} = 1 := by
  have hZ := Zβ_pos β
  have h0 : ∀ p : Σ k : ℕ, Fin ((k + 1) ^ 2), pwEigen β p = Zβ β → p.1 = 0 := fun p hp => by
    by_contra hk
    have h1 := kappa_lt_one hβ (Nat.one_le_iff_ne_zero.2 hk)
    unfold pwEigen at hp
    nlinarith
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun ⟨⟨k, x⟩, hx⟩ ⟨⟨k', x'⟩, hx'⟩ => ?_⟩,
    ⟨⟨⟨0, ⟨0, by norm_num⟩⟩, by unfold pwEigen; rw [kappa_zero, one_mul]⟩⟩⟩
  have hk : k = 0 := h0 _ hx
  have hk' : k' = 0 := h0 _ hx'
  subst hk hk'
  have e1 : x.val = 0 := by have := x.isLt; norm_num at this; omega
  have e2 : x'.val = 0 := by have := x'.isLt; norm_num at this; omega
  have e : x = x' := Fin.ext (e1.trans e2.symm)
  subst e
  rfl

/-- No eigenvalue lies strictly between `ĉ₁ Z_β` and `Z_β` or above `Z_β`. -/
theorem pwEigen_ne {β : ℝ} (hβ : 0 < β) {c : ℝ} (hne : c ≠ Zβ β) (hlt : cHat β 1 * Zβ β < c)
    (p : Σ k : ℕ, Fin ((k + 1) ^ 2)) : pwEigen β p ≠ c := by
  intro hp
  unfold pwEigen at hp
  by_cases hk : p.1 = 0
  · rw [hk, kappa_zero, one_mul] at hp
    exact hne hp.symm
  · have h1 : kappa β p.1 ≤ cHat β 1 := by
      rw [kappa_eq_cHat openSU2CharacterStatements]
      exact RH.TwoDTransfer.cHat_antitone hβ (Nat.one_le_iff_ne_zero.2 hk)
    have := mul_le_mul_of_nonneg_right h1 (Zβ_pos β).le
    linarith

/-- **The exact gap of the one-link transfer operator** (`β > 0`): on all of `L²(SU(2))`, the constant function is the
top eigenvector, with eigenvalue `Z_β`, and `‖T f‖ ≤ ĉ₁ Z_β ‖f‖` off it, `ĉ₁ = YMCentre.Toy2D.cHat β 1`. The
multiplicities `(k + 1)²` are read off the sphere `genusZ β 0` by `card_eq_of_powerSum`, so no completeness of the
characters is used. It joins `sphere_spectrum` and `RH.YangMillsTheta.genusZ_hasSum` with
`RH.TransferOperator.HasRatio`. -/
theorem linkKer_hasRatio_exact {β : ℝ} (hβ : 0 < β) :
    HasRatio (kerOp (sunHaar 2) (linkKer β)) (cHat β 1) := by
  obtain ⟨ι, hι, e, lam, he, hs⟩ := sphere_spectrum β
  have hl : ∀ i, 0 ≤ lam i := fun i => eigen_nonneg hβ.le (he i) (e.orthonormal.1 i)
  have hpow : ∀ T : ℕ, 2 ≤ T → ∃ S, HasSum (fun i => lam i ^ T) S ∧ HasSum (fun p => pwEigen β p ^ T) S :=
    fun T hT => by
      obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
      exact ⟨_, hs n, pwEigen_hasSum hβ n⟩
  have hcard := fun c (hc : 0 < c) => card_eq_of_powerSum hl (pwEigen_nonneg hβ) hpow hc
  have hZ := Zβ_pos β
  -- the top eigenvalue is taken once
  have h1 : Nat.card {i // lam i = Zβ β} = 1 := (hcard _ hZ).trans (card_pwEigen_top hβ)
  obtain ⟨hsub, ⟨⟨i₀, hi₀⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 h1
  have huniq : ∀ i, lam i = Zβ β → i = i₀ := fun i hi =>
    congrArg Subtype.val (Subsingleton.elim (⟨i, hi⟩ : {i // lam i = Zβ β}) ⟨i₀, hi₀⟩)
  -- the others are at most `ĉ₁ Z_β`
  have hsum2 : Summable fun i => lam i ^ 2 := by simpa using (hs 0).summable
  have hb : ∀ i, i ≠ i₀ → |lam i| ≤ cHat β 1 * Zβ β := fun i hi => by
    rw [abs_of_nonneg (hl i)]
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have hne : lam i ≠ Zβ β := fun h => hi (huniq i h)
    have hc : 0 < lam i := lt_of_le_of_lt (mul_nonneg (cHat_pos hβ 1).le hZ.le) hlt
    have hfin : Finite {j // lam j = lam i} :=
      ((finite_le_of_summable hsum2 hc).subset fun j (hj : lam j = lam i) => hj.symm.le).to_subtype
    have hpos : 0 < Nat.card {j // lam j = lam i} := Nat.card_pos_iff.2 ⟨⟨⟨i, rfl⟩⟩, hfin⟩
    rw [hcard _ hc] at hpos
    obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    exact pwEigen_ne hβ hne hlt p hp
  -- the constant function
  have hΩ : ‖cls (sunHaar 2) (chiC 0)‖ = 1 := by
    have h := RH.TransferOperator.inner_cls (sunHaar 2) (chiC 0) (chiC 0)
    rw [real_inner_self_eq_norm_sq] at h
    have h2 : ∫ x, chiC 0 x * chiC 0 x ∂sunHaar 2 = 1 := by
      simp [chiC, chiK_zero]
    rw [h2] at h
    have h0 := norm_nonneg (cls (sunHaar 2) (chiC 0))
    nlinarith
  have hTΩ : kerOp (sunHaar 2) (linkKer β) (cls (sunHaar 2) (chiC 0)) = Zβ β • cls (sunHaar 2) (chiC 0) := by
    rw [kerOp_linkKer_chiC, kappa_zero, one_mul]
  exact hasRatio_of_basis e (RH.TransferOperator.kerOp_symm (sunHaar 2) (linkKer_symm β)) he hZ
    (cHat_pos hβ 1).le hΩ hTΩ huniq hb

end RH.OneLinkSphere
