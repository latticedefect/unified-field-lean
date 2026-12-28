import Vendor.Whole.Dec27.ColourClimb.WordCut

/-!
# A closed word that the centre turns bounds the lightest charged state from above

Tom, 2026-12-27: "Bound it from above. Prove the string's tension is at most one quark link; thickness stays fixed".

* `charged_eigen_of_trial`: a charged trial state with `⟨f, T f⟩ ≥ r ‖f‖²` gives a charged eigenvector at some `l ≥ r`.
* **`orbit_above`**: a closed word on any slice whose turns by the centre add to zero gives a charged state with an eigenvalue of at least `k^n e^{-β D}` times the norm of the step, `n` the length of the word, `D` a bound of the action of the plaquettes that touch it.

The vacuum of the cut lattice is used and never known: `act_word` moves the trial state exactly, `RH.FixedBox.top_le` puts the norm of the step under the top of the cut kernel.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

-- An import makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open Real MeasureTheory StatementsV3 Filter Function RH.OneBox RH.CentreFlux RH.ColourOrbits RH.DefectClimb
open RH.TransferOperator hiding hol
open RH.HurwitzGauge (PlaqWeight wilson exists_hasRatio_symm)
open RH.PrimeOrbits (sgn hol hol_update hol_congr continuous_hol hol_append)
open RH.ColourGlue (centre centre_comm centre_pow)

/-! ### Two facts on operators -/

section ops

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)} {n : ℕ} (τ : TwistN μ K n)

/-- A continuous function whose turns add to zero is charged. -/
theorem proj_of_turns {g : C(X, ℝ)} (turns : ∀ x, ∑ j ∈ Finset.range n, g ((⇑τ.κ)^[j] x) = 0) : τ.proj (cls μ g) = 0 := by
  have hJ : ∀ᵐ y ∂μ, ∀ j : ℕ, ((τ.J ^ j) (cls μ g)) y = g ((⇑τ.κ)^[j] y) := ae_all_iff.2 fun j => by
    have hq : Measure.QuasiMeasurePreserving (⇑τ.κ)^[j] μ μ := (τ.mp.iterate j).quasiMeasurePreserving
    filter_upwards [τ.J_pow_ae j (cls μ g), hq.ae_eq_comp (cls_ae μ g)] with y h2 h3
    rw [h2]; exact h3
  rw [τ.proj_apply]
  have h0 : ∑ j ∈ Finset.range n, (τ.J ^ j) (cls μ g) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) fun j => (τ.J ^ j) (cls μ g), hJ, Lp.coeFn_zero ℝ 2 μ] with y h1 h2 h3
    rw [h1, h3]; simp only [h2]; exact turns y
  rw [h0, smul_zero]

/-- **A trial state gives an eigenvalue**: if a charged `f` has `⟨f, T f⟩ ≥ r ‖f‖²`, `r > 0`, there is a charged eigenvector at some `l ≥ r`. -/
theorem charged_eigen_of_trial (hn : 0 < n) (hK : ∀ x y, K (x, y) = K (y, x)) {f : L2 μ} (hf0 : f ≠ 0) (hp : τ.proj f = 0) {r : ℝ} (hr : 0 < r) (h : r * ‖f‖ ^ 2 ≤ inner ℝ f (kerOp μ K f)) :
    ∃ e : L2 μ, e ≠ 0 ∧ τ.proj e = 0 ∧ ∃ l, r ≤ l ∧ kerOp μ K e = l • e := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have h1 : kerOp μ (cker τ) f = kerOp μ K f := by rw [kerOp_cker, hp, map_zero, sub_zero]
  rw [← h1] at h
  obtain ⟨ι, -, e, lam, he, -⟩ := hasSum_eigenvalues μ (K := cker τ) (cker_symm τ hK)
  have hc : ∀ i, inner ℝ (e i) (kerOp μ (cker τ) f) = lam i * inner ℝ (e i) f := fun i => by
    have h2 : inner ℝ (kerOp μ (cker τ) (e i)) f = inner ℝ (e i) (kerOp μ (cker τ) f) := kerOp_symm μ (cker_symm τ hK) (e i) f
    rw [← h2, he, real_inner_smul_left]
  obtain ⟨i, hi⟩ : ∃ i, r ≤ lam i := by
    by_contra hcon
    push Not at hcon
    have s1 := e.hasSum_inner_mul_inner f f
    have s2 := e.hasSum_inner_mul_inner f (kerOp μ (cker τ) f)
    rw [real_inner_self_eq_norm_sq] at s1
    have s3 : HasSum (fun i => (r - lam i) * inner ℝ (e i) f ^ 2) (r * ‖f‖ ^ 2 - inner ℝ f (kerOp μ (cker τ) f)) := by
      refine ((s1.mul_left r).sub s2).congr_fun fun i => ?_
      rw [hc, real_inner_comm (e i) f]; ring
    have h0 : ∀ i, 0 ≤ (r - lam i) * inner ℝ (e i) f ^ 2 := fun i => mul_nonneg (sub_nonneg.2 (hcon i).le) (sq_nonneg _)
    have h4 : r * ‖f‖ ^ 2 - inner ℝ f (kerOp μ (cker τ) f) = 0 := le_antisymm (by linarith) (s3.nonneg h0)
    rw [h4] at s3
    have h5 := (hasSum_zero_iff_of_nonneg h0).1 s3
    have h6 : ∀ i, inner ℝ (e i) f = 0 := fun i => by
      have h7 : (r - lam i) * inner ℝ (e i) f ^ 2 = 0 := congrFun h5 i
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h7).resolve_left (sub_pos.2 (hcon i)).ne')
    simp only [h6, mul_zero] at s1
    have h8 := s1.unique hasSum_zero
    exact hf0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8))
  obtain ⟨h2, h3⟩ := cker_eigen τ hn (hr.trans_le hi).ne' (he i)
  exact ⟨e i, fun h4 => by have := e.orthonormal.1 i; rw [h4, norm_zero] at this; exact zero_ne_one this, h2, lam i, hi, h3⟩

end ops

/-! ### Any closed word -/

section orbit

variable {N : ℕ} [NeZero N] {S : Type} [Fintype S] [DecidableEq S] {sh : Fin 3 → S → S} {β : ℝ}

/-- **A closed word that the centre turns bounds the lightest charged state from above.** -/
theorem orbit_above (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) (τ : TwistN (linkHaar N S) (siteKernel N sh β) n) {c : S → Fin 3 → SUN N} (hc : CentralTwist sh c) (hτ : ∀ U, τ.κ U = twistLinks c U)
    {p : List ((S × Fin 3) × Bool)} (hp : (p.map Prod.fst).Nodup) (hg : ∀ g (U : Links N S), ell p (turn sh g U) = ell p U) (hturn : ∀ U : Links N S, ∑ j ∈ Finset.range n, ell p ((⇑τ.κ)^[j] U) = 0)
    {D : ℝ} (hD : ∀ U : Links N S, sAct sh U - sCut sh (lk p) U ≤ D) (hk : 0 < (Cut.quarkMode N hβ).k) :
    ∃ e : L2 (linkHaar N S), e ≠ 0 ∧ τ.proj e = 0 ∧ ∃ l, (Cut.quarkMode N hβ).k ^ p.length * exp (-(β * D)) * ‖kerOp (linkHaar N S) (siteKernel N sh β)‖ ≤ l ∧ kerOp (linkHaar N S) (siteKernel N sh β) e = l • e := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set F := lk p with hF
  set k := (Cut.quarkMode N hβ).k with hkd
  have floor : ∀ K : C(Links N S × Links N S, ℝ), (∀ q, 0 < K q) → ∃ m, 0 < m ∧ ∀ q, m ≤ K q := fun K hK => by
    obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := Links N S × Links N S)) K.continuous.continuousOn
    exact ⟨K q, hK q, fun q' => hq (Set.mem_univ q')⟩
  -- the top of the cut kernel
  obtain ⟨m, hm0, hm⟩ := floor (cutL sh F β) (cutL_pos sh F β)
  obtain ⟨s, -, hs1, lc, X, hlc, hX1, hX, hXf⟩ := exists_hasRatio_symm (linkHaar N S) (cutL_symm sh F β) hm0 hm
  have hsy := kerOp_symm (linkHaar N S) (cutL_symm (N := N) sh F β)
  have hnorm := norm_le_of_ratio hsy hlc hs1.le hX1 hX hXf
  obtain ⟨χ, hχ, hχe⟩ := exists_continuous_eigen (linkHaar N S) (cutL sh F β) hlc.ne' hX
  have hrep : ∀ U, lc * χ U = ∫ V, cutL sh F β (U, V) * χ V ∂(linkHaar N S) := fun U => by rw [← act_apply, hχe]; rfl
  have hfree : ∀ U U' : Links N S, (∀ x i, (x, i) ∉ F → U x i = U' x i) → χ U = χ U' := fun U U' h => by
    refine mul_left_cancel₀ hlc.ne' ?_
    rw [hrep, hrep]
    exact integral_congr_ae (Eventually.of_forall fun V => by simp only; rw [cutL_free sh β h])
  -- it does not see the twist
  have hinv : ∀ U V, cutL sh F β (τ.κ U, τ.κ V) = cutL sh F β (U, V) := fun U V => by rw [hτ, hτ, cutL_twist sh F β hc]
  have hχτ : ∀ U, χ (τ.κ U) = χ U := by
    have h1 := compOp_top (cutL_pos sh F β) τ.κ τ.mp hinv hlc hs1 hX1 hX hXf hsy
    have h2 : (fun U => χ (τ.κ U)) =ᵐ[linkHaar N S] χ := by
      have h3 := compOp_ae τ.κ τ.mp X
      rw [h1] at h3
      have h4 : (X : Links N S → ℝ) =ᵐ[linkHaar N S] χ := by rw [← hχ]; exact cls_ae (linkHaar N S) χ
      have h5 := comp_ae τ.κ τ.mp h4
      filter_upwards [h3, h4, h5] with U a1 a2 a3
      rw [← a3, ← a1, a2]
    intro U
    refine mul_left_cancel₀ hlc.ne' ?_
    rw [hrep, hrep, ← τ.mp.integral_comp' (f := τ.κ) fun V => cutL sh F β (τ.κ U, V) * χ V]
    refine integral_congr_ae (h2.mono fun V hV => ?_)
    simp only at hV ⊢
    rw [hinv, hV]
  have hσ : ∀ U, sig sh β p (τ.κ U) = sig sh β p U := fun U => by
    unfold sig; rw [hτ, sAct_central hc, sCut_twist sh _ hc]
  have hχj : ∀ j U, χ ((⇑τ.κ)^[j] U) = χ U := fun j U => by
    induction j with
    | zero => rfl
    | succ j ih => rw [τ.iterate_succ'', hχτ, ih]
  have hσj : ∀ j U, sig sh β p ((⇑τ.κ)^[j] U) = sig sh β p U := fun j U => by
    induction j with
    | zero => rfl
    | succ j ih => rw [τ.iterate_succ'', hσ, ih]
  -- the trial state
  have hσ0 : ∀ U : Links N S, sig sh β p U ≠ 0 := fun U => (sig_pos sh p U).ne'
  let ψ : C(Links N S, ℝ) := ⟨fun V => ell p V * χ V / sig sh β p V, ((ell p).continuous.mul χ.continuous).div (continuous_sig sh p) hσ0⟩
  have hψ : ∀ V, ψ V = ell p V * χ V / sig sh β p V := fun V => rfl
  have hproj : τ.proj (cls (linkHaar N S) ψ) = 0 := by
    refine proj_of_turns τ fun U => ?_
    have e : ∀ j, ψ ((⇑τ.κ)^[j] U) = ell p ((⇑τ.κ)^[j] U) * (χ U / sig sh β p U) := fun j => by rw [hψ, hχj, hσj]; ring
    simp only [e]
    rw [← Finset.sum_mul, hturn, zero_mul]
  have hact := act_word sh hβ hp hg hχe hfree hψ
  set Y := ∫ U, (ell p U * χ U) ^ 2 ∂(linkHaar N S) with hY
  have ii : ∀ {f : Links N S → ℝ}, Continuous f → Integrable f (linkHaar N S) := fun hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hform : inner ℝ (cls (linkHaar N S) ψ) (kerOp (linkHaar N S) (siteKernel N sh β) (cls (linkHaar N S) ψ)) = k ^ p.length * lc * Y := by
    rw [← cls_act, inner_cls, hY, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [hact, hψ]
    have := hσ0 U
    rw [← hkd]
    field_simp
  have hnψ : exp (-(β * D)) * ‖cls (linkHaar N S) ψ‖ ^ 2 ≤ Y := by
    have h1 : ‖cls (linkHaar N S) ψ‖ ^ 2 = ∫ U, ψ U ^ 2 ∂(linkHaar N S) := by rw [← real_inner_self_eq_norm_sq, inner_cls]; simp only [pow_two]
    rw [h1, ← integral_const_mul]
    refine integral_mono ((ii (ψ.continuous.pow 2)).const_mul _) (ii (((ell p).continuous.mul χ.continuous).pow 2)) fun U => ?_
    show exp (-(β * D)) * ψ U ^ 2 ≤ (ell p U * χ U) ^ 2
    have h2 : exp (-(β * D)) ≤ sig sh β p U ^ 2 := by
      unfold sig
      rw [← exp_nat_mul]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hD U) hβ
      push_cast; linarith
    have h3 : ψ U ^ 2 * sig sh β p U ^ 2 = (ell p U * χ U) ^ 2 := by rw [hψ, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (hσ0 U))]
    rw [← h3, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hYpos : 0 < Y := by
    obtain ⟨V, hV⟩ : ∃ V, χ V ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : inner ℝ (cls (linkHaar N S) χ) (cls (linkHaar N S) χ) = (1 : ℝ) := by rw [hχ, real_inner_self_eq_norm_sq, hX1, one_pow]
      rw [inner_cls] at h1
      simp [hcon] at h1
    set V' : Links N S := fun x i => if (x, i) ∈ F then 1 else V x i with hV'
    have h1 : χ V' = χ V := hfree _ _ fun x i h => by simp [hV', h]
    have h2 : ell p V' = N := by
      have h3 : hol (fl V') p = hol (1 : S × Fin 3 → SUN N) p := hol_congr fun q hq => by
        have : q.1 ∈ F := List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
        show (if (q.1.1, q.1.2) ∈ F then (1 : SUN N) else V q.1.1 q.1.2) = 1
        rw [if_pos (by simpa using this)]
      have h4 : ∀ q : List ((S × Fin 3) × Bool), hol (1 : S × Fin 3 → SUN N) q = 1 := fun q => by
        induction q with
        | nil => rfl
        | cons a q ih => simp only [hol, ih, mul_one, Pi.one_apply]; unfold sgn; split_ifs <;> simp
      show qt N (hol (fl V') p) = N
      rw [h3, h4, qt_one]
    have : (linkHaar N S).IsOpenPosMeasure := by unfold linkHaar sunHaar; infer_instance
    refine (((ell p).continuous.mul χ.continuous).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun U => sq_nonneg _) (x := V') ?_
    show (ell p V' * χ V') ^ 2 ≠ 0
    rw [h1, h2]
    exact pow_ne_zero 2 (mul_ne_zero N_pos.ne' hV)
  have hψ0 : cls (linkHaar N S) ψ ≠ 0 := fun h => by
    rw [h, inner_zero_left] at hform
    exact (mul_pos (mul_pos (pow_pos hk _) hlc) hYpos).ne hform
  have hr : 0 < k ^ p.length * exp (-(β * D)) * lc := mul_pos (mul_pos (pow_pos hk _) (exp_pos _)) hlc
  obtain ⟨e, he0, hep, l, hl, he⟩ := charged_eigen_of_trial τ hn (siteKernel_symm _ β) hψ0 hproj hr (by
    rw [hform]
    calc k ^ p.length * exp (-(β * D)) * lc * ‖cls (linkHaar N S) ψ‖ ^ 2 = k ^ p.length * lc * (exp (-(β * D)) * ‖cls (linkHaar N S) ψ‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnψ (mul_pos (pow_pos hk _) hlc).le)
  -- the norm of the step is at most the top of the cut kernel
  have hT : ‖kerOp (linkHaar N S) (siteKernel N sh β)‖ ≤ lc := by
    have hpos : ∀ q, 0 < siteKernel N sh β q := fun q => siteKernel_pos β q
    obtain ⟨m', hm0', hm'⟩ := floor (siteKernel N sh β) hpos
    obtain ⟨s', -, hs1', lam, Ω, hlam, hΩ1, hΩ, hΩf⟩ := exists_hasRatio_symm (linkHaar N S) (siteKernel_symm sh β) hm0' hm'
    have h1 := norm_le_of_ratio (kerOp_symm (linkHaar N S) (siteKernel_symm sh β)) hlam hs1'.le hΩ1 hΩ hΩf
    have h2 : lam ≤ lc := RH.FixedBox.top_le (linkHaar N S) (fun q => (hpos q).le) (kernel_le_cutL sh F hβ) hnorm hΩ1 hΩ
    exact (ContinuousLinearMap.opNorm_le_bound _ hlam.le h1).trans h2
  exact ⟨e, he0, hep, l, (mul_le_mul_of_nonneg_left hT (mul_nonneg (pow_nonneg hk.le _) (exp_pos _).le)).trans hl, he⟩

end orbit

end RH.ColourClimb

end
