import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FormOperator

/-!
# The eigenvalues of a closed form with compact embedding, and how they move with the form

* `exists_monotone_enum`: a real function with finite sublevel sets on an infinite type can be listed in increasing order.
* `exists_eigenbasis`: a compact symmetric operator on a complex Hilbert space has a Hilbert basis of eigenvectors.
* `Spectral j M`: a Hilbert basis of `H` of eigenvectors of the operator of the form `M`, with the eigenvalues listed in
  increasing order, tending to infinity. `Spectral.op_eigen`: they are eigenvectors of `op j M`.
* `exists_spectral`: it exists when the embedding `j` is compact.
* `Spectral.le_of_form_le`: if `⟨u, M' u⟩ ≤ a ⟨u, M u⟩ + b ‖j u‖²` for every `u` then `1 + λ'_n ≤ a (1 + λ_n) + b` for
  every `n` (the comparison step of the minimum–maximum principle). `Spectral.unique`: the list of eigenvalues does not
  depend on the basis.

On the proof path: the eigenvalues of `N` coupled points of space, their continuity in the coupling and their limit at the
singularity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Filter Topology Complex Set

open scoped InnerProductSpace

/-! ## 1. Listing in increasing order -/

/-- A real function with finite sublevel sets on a countable infinite type can be listed in increasing order. -/
theorem exists_monotone_enum {κ : Type*} [Infinite κ] [Countable κ] (f : κ → ℝ) (hf : ∀ R, {i | f i ≤ R}.Finite) :
    ∃ e : ℕ ≃ κ, Monotone (f ∘ e) ∧ Tendsto (f ∘ e) atTop atTop := by
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat κ
  let key : κ → ℝ ×ₗ ℕ := fun i => toLex (f i, c i)
  have hkey : Function.Injective key := fun a b h => hc (congrArg (fun p => (ofLex p).2) h)
  let _ : LinearOrder κ := LinearOrder.lift' key hkey
  have hle : ∀ a b : κ, a ≤ b → f a ≤ f b := fun a b h => by
    have h' : key a ≤ key b := h
    rcases Prod.Lex.le_iff.1 h' with h1 | h1
    · exact le_of_lt h1
    · exact le_of_eq h1.1
  have hfin : ∀ b : κ, (Set.Iio b).Finite := fun b => (hf (f b)).subset fun a ha => hle a b (le_of_lt ha)
  let r : κ → ℕ := fun b => (hfin b).toFinset.card
  have hr : StrictMono r := fun a b hab => by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simpa using hab, by simp⟩
    · intro x hx
      simp only [Finite.mem_toFinset, mem_Iio] at hx ⊢
      exact hx.trans hab
  have : Infinite (Set.range r) := (Set.infinite_range_of_injective hr.injective).to_subtype
  have : DecidablePred (· ∈ Set.range r) := Classical.decPred _
  let e : ℕ ≃o κ := (Nat.Subtype.orderIsoOfNat (Set.range r)).trans (hr.orderIso r).symm
  have hm : Monotone (f ∘ e) := fun a b hab => hle _ _ (e.monotone hab)
  refine ⟨e.toEquiv, hm, ?_⟩
  refine tendsto_atTop_atTop_of_monotone hm fun R => ?_
  by_contra hcon
  push Not at hcon
  have : (Set.univ : Set ℕ).Finite := by
    refine Set.Finite.of_finite_image (f := e) ((hf R).subset ?_) e.injective.injOn
    rintro _ ⟨n, -, rfl⟩
    exact (hcon n).le
  exact Set.infinite_univ this

/-! ## 2. An eigenbasis -/

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An orthonormal family in a separable space is countable. -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace H] {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℂ v) : Countable ι := by
  have hd : Pairwise (Function.onFun Disjoint fun i => Metric.ball (v i) (1 / 2)) := fun i j hij => by
    refine Metric.ball_disjoint_ball ?_
    have h : ‖v i - v j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, hv.1 i, hv.1 j, hv.2 hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i - v j)]
  exact Pairwise.countable_of_isOpen_disjoint hd (fun i => Metric.isOpen_ball)
    fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩

/-- **A compact symmetric operator on a complex Hilbert space has a Hilbert basis of eigenvectors.** -/
theorem exists_eigenbasis {T : H →L[ℂ] H} (hT : IsCompactOperator T) (hs : (T : H →ₗ[ℂ] H).IsSymmetric) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℂ H) (lam : ι → ℂ), ∀ i, T (e i) = lam i • e i := by
  classical
  set E : ℂ → Submodule ℂ H := fun c => Module.End.eigenspace (T : Module.End ℂ H) c with hE
  have hmem : ∀ (c : ℂ) (x : H), x ∈ E c ↔ T x = c • x := fun c x => Module.End.mem_eigenspace_iff
  have hcl : ∀ c, IsClosed (E c : Set H) := fun c => by
    have : (E c : Set H) = {x | T x = c • x} := Set.ext fun x => hmem c x
    rw [this]
    exact isClosed_eq T.continuous (continuous_const_smul c)
  have hcs : ∀ c, CompleteSpace (E c) := fun c => (hcl c).completeSpace_coe
  choose w b hb using fun c => exists_hilbertBasis ℂ (E c)
  have hfam : OrthogonalFamily ℂ (fun c => E c) fun c => (E c).subtypeₗᵢ := hs.orthogonalFamily_eigenspaces
  have hon : Orthonormal ℂ fun a : Σ c, w c => ((b a.1 a.2 : E a.1) : H) :=
    hfam.orthonormal_sigma_orthonormal fun c => (b c).orthonormal
  have hperp : (Submodule.span ℂ (Set.range fun a : Σ c, w c => ((b a.1 a.2 : E a.1) : H)))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : ∀ a : Σ c, w c, ⟪x, ((b a.1 a.2 : E a.1) : H)⟫_ℂ = 0 := fun a =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self a)) hx
    have h : x ∈ (⨆ c, E c)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.iSup_induction (fun c => E c) (motive := fun u => ⟪x, u⟫_ℂ = 0) hu ?_ (by simp) ?_
      · intro c u hu
        have hd := (b c).hasSum_repr ⟨u, hu⟩
        have hd' := (((innerSL ℂ x).comp (E c).subtypeL).hasSum hd)
        have hz : ∀ i, ((innerSL ℂ x).comp (E c).subtypeL) ((b c).repr ⟨u, hu⟩ i • b c i) = 0 := fun i => by
          have := hx' ⟨c, i⟩
          simp only at this
          rw [map_smul]
          show _ • ⟪x, ((b c i : E c) : H)⟫_ℂ = 0
          rw [this, smul_zero]
        simp only [hz] at hd'
        exact hd'.unique hasSum_zero
      · intro u v hu hv
        rw [inner_add_right, hu, hv, add_zero]
    have h0 : (⨆ c, E c)ᗮ = ⊥ := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs
    rwa [h0] at h
  let e := HilbertBasis.mkOfOrthogonalEqBot hon hperp
  have he : ∀ a, e a = ((b a.1 a.2 : E a.1) : H) := fun a => by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  refine ⟨Σ c, w c, e, fun a => a.1, fun a => ?_⟩
  rw [he a]
  exact (hmem a.1 _).1 (b a.1 a.2 : E a.1).2

/-- A compact operator has finitely many eigenvalues of modulus at least `δ`, counted along an orthonormal family. -/
theorem finite_large_eigenvalues {T : H →L[ℂ] H} (hT : IsCompactOperator T) {κ : Type*} {v : κ → H}
    (hv : Orthonormal ℂ v) {μ : κ → ℂ} (h : ∀ i, T (v i) = μ i • v i) {δ : ℝ} (hδ : 0 < δ) :
    {i | δ ≤ ‖μ i‖}.Finite := by
  by_contra hinf
  have hinf : {i | δ ≤ ‖μ i‖}.Infinite := hinf
  let g := hinf.natEmbedding
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) := hT.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, T (v (g n)) ∈ closure (T '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨v (g n), by simp [hv.1], rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq δ hδ
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : ((g (φ N) : κ)) ≠ g (φ (N + 1)) := fun e =>
    (hφ (Nat.lt_succ_self N)).ne (g.injective (Subtype.ext e))
  have h2 : ‖T (v (g (φ N))) - T (v (g (φ (N + 1))))‖ ^ 2 = ‖μ (g (φ N))‖ ^ 2 + ‖μ (g (φ (N + 1)))‖ ^ 2 := by
    rw [h, h, @norm_sub_sq ℂ, inner_smul_left, inner_smul_right, hv.2 hne]
    simp [norm_smul, hv.1]
  have h3 : δ ≤ ‖μ (g (φ N))‖ := (g (φ N)).2
  simp only [Function.comp_apply, dist_eq_norm] at h1
  have h4 : ‖T (v (g (φ N))) - T (v (g (φ (N + 1))))‖ ^ 2 < δ ^ 2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
  rw [h2] at h4
  nlinarith [sq_nonneg ‖μ (g (φ (N + 1)))‖]

/-! ## 3. The list of eigenvalues -/

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- A Hilbert basis of eigenvectors `e n = j (φ n)` of the form `⟨u, M u⟩ − ‖j u‖²`, with the eigenvalues `lam n` in
increasing order and tending to infinity. -/
structure Spectral (j : FormEmb Q H) (M : Q →L[ℂ] Q) where
  /-- the eigenvectors -/
  e : HilbertBasis ℕ ℂ H
  /-- the eigenvectors in the form domain -/
  φ : ℕ → Q
  /-- the eigenvalues -/
  lam : ℕ → ℝ
  emb_φ : ∀ n, j.emb (φ n) = e n
  eig : ∀ n v, ⟪v, M (φ n)⟫_ℂ = (1 + lam n : ℂ) * ⟪j.emb v, e n⟫_ℂ
  mono : Monotone lam
  tend : Tendsto lam atTop atTop

namespace Spectral

variable {j : FormEmb Q H} {M : Q →L[ℂ] Q}

/-- **The basis vectors are eigenvectors of the self-adjoint operator of the form.** -/
theorem op_eigen (S : Spectral j M) (hM : 1 ≤ M) (n : ℕ) :
    ∃ h : S.e n ∈ (op j hM).domain, op j hM ⟨S.e n, h⟩ = (S.lam n : ℂ) • S.e n :=
  (mem_op_iff j hM _ _).2 ⟨S.φ n, S.emb_φ n, fun v => by
    rw [S.eig, S.emb_φ, inner_smul_right]; ring⟩

theorem inner_φ (S : Spectral j M) (m n : ℕ) : ⟪S.φ m, M (S.φ n)⟫_ℂ = if m = n then (1 + S.lam n : ℂ) else 0 := by
  rw [S.eig, S.emb_φ, orthonormal_iff_ite.1 S.e.orthonormal]
  split_ifs <;> simp

/-- A vector whose first `n` coefficients vanish has `⟨u, M u⟩ ≥ (1 + λ_n) ‖j u‖²`. -/
theorem rayleigh_ge (S : Spectral j M) (hM : 1 ≤ M) (n : ℕ) (u : Q) (h : ∀ k < n, ⟪S.e k, j.emb u⟫_ℂ = 0) :
    (1 + S.lam n) * ‖j.emb u‖ ^ 2 ≤ (⟪u, M u⟫_ℂ).re := by
  set c : ℕ → ℂ := fun k => ⟪S.e k, j.emb u⟫_ℂ with hc
  have hsum : HasSum (fun k => ‖c k‖ ^ 2) (‖j.emb u‖ ^ 2) := by
    have h1 := S.e.hasSum_inner_mul_inner (j.emb u) (j.emb u)
    have h2 := Complex.hasSum_re h1
    have e1 : (⟪j.emb u, j.emb u⟫_ℂ).re = ‖j.emb u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [e1] at h2
    refine h2.congr_fun fun k => ?_
    rw [← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hbes : ∀ s : Finset ℕ, ∑ k ∈ s, (1 + S.lam k) * ‖c k‖ ^ 2 ≤ (⟪u, M u⟫_ℂ).re := by
    intro s
    set w : Q := ∑ k ∈ s, c k • S.φ k with hw
    have h1 : ∀ k, ⟪u, M (S.φ k)⟫_ℂ = (1 + S.lam k : ℂ) * (starRingEnd ℂ) (c k) := fun k => by
      rw [S.eig, hc, inner_conj_symm]
    have h2 : ⟪u, M w⟫_ℂ = ((∑ k ∈ s, (1 + S.lam k) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [hw, map_sum, inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, inner_smul_right, h1, ← Complex.mul_conj']
      ring
    have h3 : ⟪w, M w⟫_ℂ = ((∑ k ∈ s, (1 + S.lam k) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      have : ∀ k ∈ s, ⟪w, M (S.φ k)⟫_ℂ = (1 + S.lam k : ℂ) * (starRingEnd ℂ) (c k) := fun k hk => by
        rw [hw, sum_inner, Finset.sum_eq_single k]
        · rw [inner_smul_left, S.inner_φ, if_pos rfl]; ring
        · intro m _ hm
          rw [inner_smul_left, S.inner_φ, if_neg hm, mul_zero]
        · exact fun h => absurd hk h
      conv_lhs => rw [show M w = ∑ k ∈ s, c k • M (S.φ k) by rw [hw, map_sum]; simp only [map_smul]]
      rw [inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [inner_smul_right, this k hk, ← Complex.mul_conj']
      ring
    have h4 : ⟪w, M u⟫_ℂ = ((∑ k ∈ s, (1 + S.lam k) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← symm_of_one_le hM, ← inner_conj_symm, h2, Complex.conj_ofReal]
    have h5 := (sq_nonneg _).trans (norm_sq_le_inner hM (u - w))
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h2, h3, h4] at h5
    simp only [sub_re, ofReal_re] at h5
    linarith
  have hS : HasSum (fun k => (1 + S.lam n) * ‖c k‖ ^ 2) ((1 + S.lam n) * ‖j.emb u‖ ^ 2) := hsum.mul_left _
  refine le_of_tendsto hS (Eventually.of_forall fun s => le_trans (Finset.sum_le_sum fun k _ => ?_) (hbes s))
  rcases lt_or_ge k n with hk | hk
  · rw [show c k = 0 from h k hk]; simp
  · have := S.mono hk
    gcongr

/-- **Comparison of eigenvalues.** If `⟨u, M' u⟩ ≤ a ⟨u, M u⟩ + b ‖j u‖²` on the form domain, `a ≥ 0`, then
`1 + λ'_n ≤ a (1 + λ_n) + b` for every `n`. -/
theorem le_of_form_le {M' : Q →L[ℂ] Q} (S : Spectral j M) (S' : Spectral j M') (hM' : 1 ≤ M') {a b : ℝ}
    (ha : 0 ≤ a) (h : ∀ u, (⟪u, M' u⟫_ℂ).re ≤ a * (⟪u, M u⟫_ℂ).re + b * ‖j.emb u‖ ^ 2) (n : ℕ) :
    1 + S'.lam n ≤ a * (1 + S.lam n) + b := by
  -- a combination of the first `n + 1` eigenvectors of `M` with no component on the first `n` of `M'`
  let L : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi fun k => ∑ i : Fin (n + 1), (⟪S'.e k, S.e i⟫_ℂ) • LinearMap.proj i
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ LinearMap.ker L, x ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hbot)
    simp at this
  set u : Q := ∑ i : Fin (n + 1), x i • S.φ i with hu
  have hju : j.emb u = ∑ i : Fin (n + 1), x i • S.e i := by rw [hu, map_sum]; simp only [map_smul, S.emb_φ]
  have hon : Orthonormal ℂ fun i : Fin (n + 1) => S.e i := S.e.orthonormal.comp _ Fin.val_injective
  have hnorm : ‖j.emb u‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    have h1 : ⟪j.emb u, j.emb u⟫_ℂ = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [hju, hon.inner_sum]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [← Complex.conj_mul']
    have h2 : (⟪j.emb u, j.emb u⟫_ℂ).re = ‖j.emb u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← h2, h1, ofReal_re]
  have hpos : 0 < ‖j.emb u‖ ^ 2 := by
    rw [hnorm]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, by
      have : 0 < ‖x i‖ := norm_pos_iff.2 hi
      positivity⟩
  have hform : (⟪u, M u⟫_ℂ).re ≤ (1 + S.lam n) * ‖j.emb u‖ ^ 2 := by
    have h1 : ⟪u, M u⟫_ℂ = ((∑ i : Fin (n + 1), (1 + S.lam i) * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [show M u = ∑ i : Fin (n + 1), x i • M (S.φ i) by rw [hu, map_sum]; simp only [map_smul]]
      rw [inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, S.eig, hju, sum_inner, Finset.sum_eq_single i]
      · rw [inner_smul_left, orthonormal_iff_ite.1 S.e.orthonormal, if_pos rfl, ← Complex.conj_mul']; ring
      · intro m _ hm
        rw [inner_smul_left, orthonormal_iff_ite.1 S.e.orthonormal, if_neg (fun h => hm (Fin.ext h)), mul_zero]
      · simp
    rw [h1, ofReal_re, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := S.mono (Nat.lt_succ_iff.1 i.2)
    gcongr
  have horth : ∀ k < n, ⟪S'.e k, j.emb u⟫_ℂ = 0 := fun k hk => by
    have h1 := congrFun (LinearMap.mem_ker.1 hx) ⟨k, hk⟩
    simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      Pi.zero_apply] at h1
    rw [hju, inner_sum, ← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, mul_comm]
  have h1 := S'.rayleigh_ge hM' n u horth
  have h2 := h u
  have h3 : a * (⟪u, M u⟫_ℂ).re ≤ a * ((1 + S.lam n) * ‖j.emb u‖ ^ 2) := by gcongr
  have h4 : (1 + S'.lam n) * ‖j.emb u‖ ^ 2 ≤ (a * (1 + S.lam n) + b) * ‖j.emb u‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h4 hpos

/-- **The list of eigenvalues is determined by the form.** -/
theorem unique (S S' : Spectral j M) (hM : 1 ≤ M) : S.lam = S'.lam := by
  funext n
  have h1 := le_of_form_le S S' hM zero_le_one (b := 0) (fun u => by linarith) n
  have h2 := le_of_form_le S' S hM zero_le_one (b := 0) (fun u => by linarith) n
  linarith

end Spectral

/-- **A closed form with compact embedding has a Hilbert basis of eigenvectors with eigenvalues tending to infinity**, on
an infinite-dimensional separable space. -/
theorem exists_spectral [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) (j : FormEmb Q H)
    (hj : IsCompactOperator j.emb) {M : Q →L[ℂ] Q} (hM : 1 ≤ M) : Nonempty (Spectral j M) := by
  classical
  have hT : IsCompactOperator (res j M) := hj.comp_clm (Ring.inverse M ∘L ContinuousLinearMap.adjoint j.emb)
  obtain ⟨ι, e, μ, he⟩ := exists_eigenbasis hT (res_isSymmetric j hM)
  have hc : Countable ι := countable_of_orthonormal e.orthonormal
  have hinf : Infinite ι := by
    by_contra hfin
    have : Finite ι := not_infinite_iff_finite.1 hfin
    have := Fintype.ofFinite ι
    exact hH (Module.Basis.finiteDimensional_of_finite e.toOrthonormalBasis.toBasis)
  -- the eigenvalues of the resolvent are positive real numbers at most `1`
  have hμ : ∀ i, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ μ i = t := fun i => by
    have h0 : ⟪e i, res j M (e i)⟫_ℂ = μ i := by
      rw [he, inner_smul_right, orthonormal_iff_ite.1 e.orthonormal, if_pos rfl, mul_one]
    have h1 := res_pos j hM (e i)
    rw [h0, he, norm_smul, e.orthonormal.1 i, mul_one] at h1
    have h2 : (starRingEnd ℂ) (μ i) = μ i := by
      rw [← h0, inner_conj_symm, res_symm j hM]
    have h3 : μ i ≠ 0 := fun h => by
      have := he i
      rw [h, zero_smul] at this
      have h4 := (injective_iff_map_eq_zero (res j M)).1 (res_injective j hM) _ this
      have := e.orthonormal.1 i
      rw [h4, norm_zero] at this
      exact zero_ne_one this
    have h4 : (((μ i).re : ℝ) : ℂ) = μ i := Complex.conj_eq_iff_re.1 h2
    have h5 : 0 < ‖μ i‖ := norm_pos_iff.2 h3
    refine ⟨(μ i).re, by nlinarith, ?_, h4.symm⟩
    have h6 := norm_res_le j hM (e i)
    rw [he, norm_smul, e.orthonormal.1 i, mul_one] at h6
    exact (Complex.re_le_norm _).trans h6
  choose t ht0 ht1 ht using hμ
  let f : ι → ℝ := fun i => (t i)⁻¹ - 1
  have hf : ∀ R, {i | f i ≤ R}.Finite := fun R => by
    have hR : 0 < (max R 0 + 1)⁻¹ := by positivity
    refine (finite_large_eigenvalues hT e.orthonormal he hR).subset fun i hi => ?_
    have h1 : (t i)⁻¹ ≤ max R 0 + 1 := by
      have : (t i)⁻¹ - 1 ≤ R := hi
      linarith [le_max_left R 0]
    show _ ≤ ‖μ i‖
    rw [ht, Complex.norm_real, Real.norm_of_nonneg (ht0 i).le]
    exact inv_le_of_inv_le₀ (ht0 i) h1
  obtain ⟨g, hg1, hg2⟩ := exists_monotone_enum f hf
  have hone : ∀ i, (1 + (f i : ℝ) : ℂ) = (t i : ℂ)⁻¹ := fun i => by simp [f]
  let φ : ι → Q := fun i => (t i : ℂ)⁻¹ • Ring.inverse M (ContinuousLinearMap.adjoint j.emb (e i))
  have hφ : ∀ i, j.emb (φ i) = e i := fun i => by
    have h0 : (t i : ℂ) ≠ 0 := by exact_mod_cast (ht0 i).ne'
    show j.emb ((t i : ℂ)⁻¹ • _) = _
    rw [map_smul, ← res_apply, he, ht, smul_smul, inv_mul_cancel₀ h0, one_smul]
  refine ⟨{ e := HilbertBasis.mk (v := fun n => e (g n)) (e.orthonormal.comp _ g.injective) (by
              have : Set.range (fun n => e (g n)) = Set.range e := g.surjective.range_comp e
              rw [this, e.dense_span])
            φ := fun n => φ (g n)
            lam := f ∘ g
            emb_φ := fun n => by rw [hφ, HilbertBasis.coe_mk]
            eig := fun n v => ?_
            mono := hg1
            tend := hg2 }⟩
  rw [HilbertBasis.coe_mk]
  show ⟪v, M ((t (g n) : ℂ)⁻¹ • _)⟫_ℂ = (1 + (f (g n) : ℝ) : ℂ) * _
  rw [map_smul, mul_inverse_apply hM, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, hone]

end RH.GravityLaw.ManyPoints
