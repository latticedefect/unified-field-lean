import Vendor.Whole.Dec24.GravityLaw.ManyPoints.GroundOne

/-!
# The diagonal Hecke operators at zero coupling

`heckeAll p` applies the same map of `T_p` to all the points and restricts the sum to the table.

* `heckeAll_waveBasis_ae`: on a product of waves it is `∑_k ∏_j ψ_{J j}(α_k z_j)`, `α_k` the maps of `T_p`.
* `heckeAll_not_commutes_zero`: for two or more points and every prime it does not commute with the uncoupled Hamiltonian
  either. If it did, it would take a product of waves to a finite combination of products, which vanishes when the first point is
  on a wall; then `∑_k ψ(α_k w) ∏_{j ≥ 2} ψ_{J j}(α_k z_j) = 0` for `w` on a wall and all products, hence for all states of the other
  points, and a state supported high in the cusp isolates the term of `α w = p w`, where the lowest wave has no zero.
* `heckeAll_commutes_one`: for one point it is `T_p` and commutes at every coupling.

On the proof path: with `heckeAll_not_commutes` this decides the diagonal Hecke operators at every coupling: the Hecke symmetry of
many points of space is that of each point separately, at the singularity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.HeckeTau

open scoped Topology ENNReal NNReal ComplexConjugate InnerProductSpace

variable {N : ℕ}

theorem ext_of_odd {f : ℍ → ℂ} (hf : RH.BilliardBound.Odd f) {w : ℍ} (h : Good w) : ext f w = f w := by
  obtain ⟨g, hg⟩ := h
  rw [ext_of_mem hg, hf g w, ← mul_assoc]
  have h1 := norm_chi g
  have h2 := ext_odd (fun _ : ℍ => (1 : ℂ)) g⁻¹ (g • w)
  have h3 := ext_odd (fun _ : ℍ => (1 : ℂ)) g w
  rw [inv_smul_smul] at h2
  have h4 : ext (fun _ : ℍ => (1 : ℂ)) (g • w) = 1 := ext_of_mem_tile hg
  rw [h4] at h2 h3
  have h5 : (chi g : ℂ) * chi g = 1 := by
    have h6 : (chi g⁻¹ : ℂ) = chi g := by
      have : ext (fun _ : ℍ => (1 : ℂ)) w = (chi g : ℂ) * 1 := ext_of_mem hg
      rw [this, mul_one, mul_one] at h2
      exact h2.symm
    rw [h2, mul_one, h6] at h3
    exact h3.symm
  rw [h5, one_mul]

section wave

variable {κ : Type*} (T : WaveSystem κ) (p : ℕ) [hp : Fact p.Prime]

/-- One map at every point, on a product of waves. -/
theorem pull_waveBasis_ae (k : ℕ) (J : Fin N → κ) : (pull (fun _ => hmap p k) (T.waveBasis N J) : (Fin N → ℍ) → ℂ) =ᵐ[muN N]
    fun z => T.waveF J (cz fun j => rgen p k (z j)) := by
  have h1 : ∀ᵐ z ∂muN N, ∀ j, Good (rgen p k (z j)) := ae_all_iff.2 fun j =>
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => muT) j).ae (by
      have := ae_act (hmap p k) ae_good
      simpa only [act_hmap] using this)
  filter_upwards [pull_ae_of (fun _ => hmap p k) (T.waveBasis_ae J), h1] with z a b
  rw [a]
  have e : actN (fun _ : Fin N => hmap p k) z = fun j => rgen p k (z j) := funext fun j => act_hmap p k (z j)
  rw [e]
  refine (extN_prod (fun j (w : ℍ) => T.ψ (J j) w) _).trans (Finset.prod_congr rfl fun j _ => ?_)
  exact ext_of_odd (T.wave (J j)).oddW (b j)

/-- **The diagonal Hecke operator on a product of waves.** -/
theorem heckeAll_waveBasis_ae (J : Fin N → κ) : (heckeAll p (T.waveBasis N J) : (Fin N → ℍ) → ℂ) =ᵐ[muN N]
    fun z => ∑ k ∈ Finset.range (p + 1), T.waveF J (cz fun j => rgen p k (z j)) :=
  sum_ae _ _ _ fun k => pull_waveBasis_ae T p k J

theorem continuous_waveF (J : Fin N → κ) : Continuous fun z : Fin N → ℍ => T.waveF J (cz z) :=
  continuous_finsetProd _ fun j _ => (T.wave (J j)).continuous_upper.comp (continuous_apply j)

/-- Continuous functions of `N` points that agree almost everywhere agree on the open table. -/
theorem eq_on_tiles {f g : (Fin N → ℍ) → ℂ} (hf : Continuous f) (hg : Continuous g) (h : f =ᵐ[muN N] g) {z : Fin N → ℍ}
    (hz : ∀ k, z k ∈ tile) : f z = g z := by
  by_contra hne
  exact (muN_pos (isOpen_ne_fun hf hg) hne hz).ne' (ae_iff.1 h)

/-- An operator that commutes with the uncoupled Hamiltonian takes a product of waves to a finite combination of products. -/
theorem commutes_zero_sum {S : HN N →L[ℂ] HN N} (hS : Commutes T N le_rfl S) (J : Fin N → κ) :
    S (T.waveBasis N J) = ∑ K ∈ (T.finite_evN (N := N) (T.evN J)).toFinset,
      ⟪T.waveBasis N K, S (T.waveBasis N J)⟫_ℂ • T.waveBasis N K := by
  have h1 := (T.waveBasis N).hasSum_repr (S (T.waveBasis N J))
  simp only [HilbertBasis.repr_apply_apply] at h1
  refine h1.unique (hasSum_sum_of_ne_finset_zero fun K hK => ?_)
  have hne : T.evN K ≠ T.evN J := fun e => hK (by rw [Set.Finite.mem_toFinset]; exact e.le)
  obtain ⟨hJ, eJ⟩ := ham_zero_waveBasis T N J
  obtain ⟨hK', eK⟩ := ham_zero_waveBasis T N K
  obtain ⟨hSJ, eS⟩ := hS ⟨_, hJ⟩
  rw [← T.evN_eq] at eJ eK
  have h2 := op_formalAdjoint (formE T N) (one_le_formM N le_rfl) ⟨_, hK'⟩ ⟨_, hSJ⟩
  have h3 : ⟪((T.evN K : ℝ) : ℂ) • T.waveBasis N K, S (T.waveBasis N J)⟫_ℂ =
      ⟪T.waveBasis N K, ((T.evN J : ℝ) : ℂ) • S (T.waveBasis N J)⟫_ℂ := by
    rw [← eK, ← map_smul, ← eJ, ← eS]; exact h2
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h3
  have h4 : ((T.evN K - T.evN J : ℝ) : ℂ) * ⟪T.waveBasis N K, S (T.waveBasis N J)⟫_ℂ = 0 := by
    push_cast; linear_combination h3
  rw [(mul_eq_zero.1 h4).resolve_left (by exact_mod_cast sub_ne_zero.2 hne), zero_smul]

/-- If the diagonal Hecke operator commutes with the uncoupled Hamiltonian, its values on products vanish when one point is on a
wall. -/
theorem heckeAll_wall (hS : Commutes T N le_rfl (heckeAll (N := N) p)) (J : Fin N → κ) (i : Fin N) {z : Fin N → ℍ}
    (hz : ∀ k, k ≠ i → z k ∈ tile) (hw : z i ∈ closure tile) (hw0 : ∀ k : κ, T.ψ k (z i) = 0) :
    ∑ k ∈ Finset.range (p + 1), T.waveF J (cz fun j => rgen p k (z j)) = 0 := by
  let s := (T.finite_evN (N := N) (T.evN J)).toFinset
  let c : (Fin N → κ) → ℂ := fun K => ⟪T.waveBasis N K, heckeAll p (T.waveBasis N J)⟫_ℂ
  let D : (Fin N → ℍ) → ℂ := fun z => ∑ k ∈ Finset.range (p + 1), T.waveF J (cz fun j => rgen p k (z j))
  let P : (Fin N → ℍ) → ℂ := fun z => ∑ K ∈ s, c K * T.waveF K (cz z)
  have hD : Continuous D := continuous_finsetSum _ fun k hk => (continuous_waveF T J).comp
    (continuous_pi fun j => (continuous_rgen p hk).comp (continuous_apply j))
  have hP : Continuous P := continuous_finsetSum _ fun K _ => continuous_const.mul (continuous_waveF T K)
  have hae : D =ᵐ[muN N] P := by
    have h1 : ∀ᵐ z ∂muN N, ∀ K ∈ s, (c K • T.waveBasis N K : HN N) z = c K * T.waveF K (cz z) := by
      refine (ae_ball_iff s.countable_toSet).2 fun K _ => ?_
      filter_upwards [Lp.coeFn_smul (c K) (T.waveBasis N K), T.waveBasis_ae K] with z a b
      rw [a, Pi.smul_apply, b, smul_eq_mul]
    have h2 := commutes_zero_sum T hS J
    filter_upwards [heckeAll_waveBasis_ae T p J, h1, Lp.coeFn_finsetSum s fun K => c K • T.waveBasis N K] with z a b d
    refine a.symm.trans ?_
    rw [h2]
    refine d.trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun K hK => b K hK
  have hcl : closure tile ⊆ {v : ℍ | D (Function.update z i v) = P (Function.update z i v)} := by
    refine closure_minimal (fun v hv => ?_) (isClosed_eq (hD.comp (continuous_const.update i continuous_id))
      (hP.comp (continuous_const.update i continuous_id)))
    refine eq_on_tiles hD hP hae fun k => ?_
    by_cases hk : k = i
    · subst hk; rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne hk]; exact hz k hk
  have h3 : D (Function.update z i (z i)) = P (Function.update z i (z i)) := hcl hw
  rw [Function.update_eq_self] at h3
  refine h3.trans (Finset.sum_eq_zero fun K _ => ?_)
  rw [T.waveF_eq K (cz z) i]
  show c K * (_ * T.ψ (K i) (z i)) = 0
  rw [hw0, mul_zero, mul_zero]

/-- **The diagonal Hecke operator does not commute with the uncoupled Hamiltonian**, for two or more points of space and every
prime. -/
theorem heckeAll_not_commutes_zero (hN : 2 ≤ N) : ¬ Commutes T N le_rfl (heckeAll (N := N) p) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = (m + 1) + 1 := ⟨N - 2, by omega⟩
  intro hS
  have hp2 := two_le_p p
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨k₀, -, -, -, hk₀⟩ := lowest_wave T
  -- the point of the wall
  set x : ℝ := 1 / (4 * p) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 8 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hy1 : 0 < 1 - x ^ 2 := by nlinarith
  set y : ℝ := √(1 - x ^ 2) with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hy1
  have hys : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hy1.le
  have hyl : 3 / 4 < y := by nlinarith
  let w : ℍ := ptH x hy0
  have hwcl : w ∈ closure tile := by
    have hc : Continuous fun t : ℝ≥0 => ptH x (show 0 < y + t by positivity) := by
      refine isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
      show Continuous fun t : ℝ≥0 => (x : ℂ) + ((y + t : ℝ) : ℂ) * Complex.I
      fun_prop
    have h0 : Tendsto (fun t : ℝ≥0 => ptH x (show 0 < y + t by positivity)) (𝓝[>] 0) (𝓝 w) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have e : ptH x (show 0 < y + ((0 : ℝ≥0) : ℝ) by positivity) = w :=
        UpperHalfPlane.ext (by simp [w, ptH])
      rwa [e] at this
    refine mem_closure_of_tendsto h0 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    refine ⟨by rw [ptH_re]; exact hx0, by rw [ptH_re]; linarith, ?_⟩
    rw [Complex.normSq_apply]
    show 1 < (ptH x _).re * (ptH x _).re + (ptH x _).im * (ptH x _).im
    rw [ptH_re, ptH_im]
    nlinarith [mul_pos hy0 ht']
  have hw0 : ∀ k : κ, T.ψ k w = 0 := fun k =>
    (T.wave k).walls x y hx0.le (by linarith) hy0 (by linarith) (Or.inr (Or.inr (by linarith)))
  have hpw : rgen p p w ∈ tile := by
    have e1 : (rgen p p w).re = 1 / 4 := by rw [rgen_re_up, ptH_re, hx]; field_simp
    have e2 : (rgen p p w).im = p * y := by rw [rgen_im_up, ptH_im]
    exact mem_tile_of (by rw [e1]; norm_num) (by rw [e1]; norm_num) (by rw [e2]; nlinarith)
  let c : ℕ → ℂ := fun k => T.ψ k₀ (rgen p k w)
  have hc : c p ≠ 0 := hk₀ _ hpw
  -- the combination of the maps at the other points is zero on the products, hence zero
  let B : HN (m + 1) →L[ℂ] HN (m + 1) := ∑ k ∈ Finset.range (p + 1), c k • pull fun _ => hmap p k
  have hBK : ∀ K : Fin (m + 1) → κ, B (T.waveBasis (m + 1) K) = 0 := fun K => by
    refine Lp.ext ?_
    have h1 : (B (T.waveBasis (m + 1) K) : (Fin (m + 1) → ℍ) → ℂ) =ᵐ[muN (m + 1)] fun z =>
        ∑ k ∈ Finset.range (p + 1), c k * T.waveF K (cz fun j => rgen p k (z j)) := by
      refine sum_ae _ _ _ fun k => ?_
      filter_upwards [Lp.coeFn_smul (c k) (pull (fun _ => hmap p k) (T.waveBasis (m + 1) K)), pull_waveBasis_ae T p k K]
        with z a b
      exact a.trans (by rw [Pi.smul_apply, b, smul_eq_mul])
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 (muN (m + 1)), ae_mem_tile (m + 1)] with z a b d
    rw [a, b]
    have h2 := heckeAll_wall T p hS (Fin.cons k₀ K : Fin (m + 1 + 1) → κ) 0 (z := Fin.cons w z)
      (fun k hk => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk
        rw [Fin.cons_succ]; exact d j) (by rw [Fin.cons_zero]; exact hwcl) (fun k => by rw [Fin.cons_zero]; exact hw0 k)
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h2
    exact (Fin.prod_univ_succ fun i : Fin (m + 1 + 1) => T.ψ ((Fin.cons k₀ K : Fin (m + 1 + 1) → κ) i)
      (rgen p k ((Fin.cons w z : Fin (m + 1 + 1) → ℍ) i))).symm
  have hB : B = 0 := by
    have hd : Dense (Submodule.span ℂ (range (T.waveBasis (m + 1))) : Set (HN (m + 1))) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact (T.waveBasis (m + 1)).dense_span
    exact ContinuousLinearMap.ext_on hd (by rintro _ ⟨K, rfl⟩; exact hBK K)
  -- a state high in the cusp
  have c0 : Continuous fun v : Fin (m + 1) → ℍ => (v 0).im := continuous_im.comp (continuous_apply 0)
  let f : (Fin (m + 1) → ℍ) → ℂ := {v | 4 < (v 0).im}.indicator fun _ => 1
  have hf : MemLp f 2 (muN (m + 1)) := (memLp_const 1).indicator (isOpen_lt continuous_const c0).measurableSet
  have hBf : (B (hf.toLp f) : (Fin (m + 1) → ℍ) → ℂ) =ᵐ[muN (m + 1)] fun z =>
      ∑ k ∈ Finset.range (p + 1), c k * extN f fun j => rgen p k (z j) := by
    refine sum_ae _ _ _ fun k => ?_
    filter_upwards [Lp.coeFn_smul (c k) (pull (fun _ => hmap p k) (hf.toLp f)), pull_ae_of (fun _ => hmap p k) hf.coeFn_toLp]
      with z a b
    refine a.trans ?_
    have e : actN (fun _ : Fin (m + 1) => hmap p k) z = fun j => rgen p k (z j) := funext fun j => act_hmap p k (z j)
    rw [Pi.smul_apply, b, smul_eq_mul, e]
  have hcr := continuous_rgen p (Finset.self_mem_range_succ p)
  let U : Set (Fin (m + 1) → ℍ) := {z | (∀ k, rgen p p (z k) ∈ tile) ∧ (p : ℝ) < (z 0).im ∧ (z 0).im < 4 * p}
  have hU : IsOpen U := by
    have o1 : IsOpen {z : Fin (m + 1) → ℍ | ∀ k, rgen p p (z k) ∈ tile} := by
      have : {z : Fin (m + 1) → ℍ | ∀ k, rgen p p (z k) ∈ tile} = ⋂ k, (fun z => rgen p p (z k)) ⁻¹' tile := by ext z; simp
      rw [this]
      exact isOpen_iInter_of_finite fun k => isOpen_tile.preimage (hcr.comp (continuous_apply k))
    exact o1.inter ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const))
  let zP : ℍ := ptH x (show (0 : ℝ) < 2 * p by positivity)
  have hzP : zP ∈ tile := mem_tile_of (by rw [ptH_re]; exact hx0) (by rw [ptH_re]; linarith) (by rw [ptH_im]; linarith)
  have hzU : (fun _ => zP) ∈ U := by
    have e1 : (rgen p p zP).re = 1 / 4 := by rw [rgen_re_up, ptH_re, hx]; field_simp
    have e2 : (rgen p p zP).im = p * (2 * p) := by rw [rgen_im_up, ptH_im]
    refine ⟨fun _ => mem_tile_of (by rw [e1]; norm_num) (by rw [e1]; norm_num) (by rw [e2]; nlinarith), ?_, ?_⟩
    · show (p : ℝ) < zP.im
      rw [ptH_im]; linarith
    · show zP.im < 4 * p
      rw [ptH_im]; linarith
  refine (muN_pos hU hzU fun _ => hzP).ne' (measure_mono_null (fun z hz => ?_) (ae_iff.1 ((hBf.and (Lp.coeFn_zero ℂ 2 _)))))
  rintro ⟨h1, h2⟩
  obtain ⟨u1, u2, u3⟩ := hz
  rw [hB] at h1
  have h3 : ∑ k ∈ Finset.range (p + 1), c k * extN f (fun j => rgen p k (z j)) = c p := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, extN_tile f u1]
    · have : (4 : ℝ) < (rgen p p (z 0)).im := by rw [rgen_im_up]; nlinarith
      show c p * ({v : Fin (m + 1) → ℍ | 4 < (v 0).im}.indicator (fun _ => (1 : ℂ)) fun j => rgen p p (z j)) = _
      rw [indicator_of_mem (by exact this), mul_one]
    · intro k hk
      have hk' := rgen_im_down p (Finset.mem_range.1 hk) (z 0)
      rw [extN_high 0 (by rw [hk', lt_div_iff₀ hp0]; linarith) fun v hv => indicator_of_notMem (fun hv4 => ?_) _, mul_zero]
      rw [hk'] at hv
      have hv5 : (4 : ℝ) < (v 0).im := hv4
      rw [hv, lt_div_iff₀ hp0] at hv5
      linarith
  exact hc (h3.symm.trans (h1.symm.trans h2))

/-- **The diagonal Hecke operator is not a symmetry at any coupling**, for two or more points of space and every prime. -/
theorem heckeAll_never_commutes (hN : 2 ≤ N) {ε : ℝ} (hε : 0 ≤ ε) : ¬ Commutes T N hε (heckeAll (N := N) p) := by
  rcases hε.eq_or_lt with h | h
  · subst h; exact heckeAll_not_commutes_zero T p hN
  · exact heckeAll_not_commutes p T hN h

/-- For one point of space the diagonal Hecke operator is `T_p`, and it commutes at every coupling. -/
theorem heckeAll_commutes_one {ε : ℝ} (hε : 0 ≤ ε) : Commutes T 1 hε (heckeAll (N := 1) p) := by
  have e : heckeAll (N := 1) p = heckeOne p 0 := by
    rw [heckeAll, heckeOne]
    refine Finset.sum_congr rfl fun k _ => congrArg pull (funext fun j => ?_)
    rw [Subsingleton.elim j 0, Function.update_self]
  rw [e]
  exact heckeOne_commutes_one T hε p 0

end wave

end RH.GravityLaw.ManyPoints
