import Vendor.Whole.Dec25.IndexFlow.InertiaFlow

/-!
# Vortex stretching and the gap: the sign of a crossing is enough

Tom, 2026-12-25: "didn't alpoge release a new navirer stokes since we have votex areas law and this stuff are we missing
something for how this work", "can you try a bit more there should be more". The table "The Navier–Stokes and Euler overlap" of
ym_gap's `PLAN.md` (2026-11-22) lists as not built: "the sign of the crossing form at a resonance, which would make the index
monotone", beside Alpöge and Buckmaster's bound of the stretching term mode by mode (`stretch_mean_bound`).

`InertiaFlow` has: along a path of symmetric operators with no kernel the number of negative squares is constant. Here the kernel is
allowed and only the sign of the slope on it is asked.

* **`not_hasNeg_right`**: if the slope of the path at `s` is positive on the kernel of `A s`, no negative square appears just to the
  right of `s`.
* **`not_hasNeg_of_crossing`**: if that holds along the path, no negative square appears at all.
* **`gap_of_stretch_bound`**: for a step `T` moving from rank at most one with a threshold `w`: if a vector exactly at the threshold,
  `T² v = w² v`, always has `⟪T v, T' v⟫ < w w' ‖v‖²`, then at the end every vector orthogonal to a top eigenvector above the
  threshold contracts by `w`. `⟪T v, T' v⟫` is half the growth of `‖T v‖²` with `v` held fixed: the place vortex stretching has in the
  growth of enstrophy. `stretch_eigen`: at an eigenvector it is `μ ⟪v, T' v⟫`.

**What it gains, and what it does not.** `ResonanceFree` asks that no level ever sits at the threshold. This asks only what happens if
one does, so it is an inequality to prove at a resonance, not a resonance to exclude. A strict gap
along the path has no resonance and meets the condition with nothing to check, so this is a form of the gap to prove, not a proof of it. For the transfer step it
reads: an excited state at the threshold must gain less from the coupling than the threshold does. That inequality is open. The
theorem is finite-dimensional, and the likeness to vortex stretching is one of form.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IndexFlow

open YangMills.InertiaFlow Module Set Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The index near one point -/

/-- The form is nonnegative on the span of the eigenvectors with nonnegative eigenvalue, and vanishes there only on the kernel. -/
theorem form_nonneg_signSpace {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n) {u : E}
    (hu : u ∈ signSpace hA hn (0 ≤ ·)) : 0 ≤ form A u ∧ (form A u = 0 → A u = 0) := by
  have hterm : ∀ i, 0 ≤ hA.eigenvalues hn i * ‖(hA.eigenvectorBasis hn).repr u i‖ ^ 2 := fun i => by
    by_cases hi : 0 ≤ hA.eigenvalues hn i
    · positivity
    · rw [hu i hi, norm_zero]; simp
  rw [form_eq_sum hA hn u]
  refine ⟨Finset.sum_nonneg fun i _ => hterm i, fun h0 => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 h0
  apply (hA.eigenvectorBasis hn).repr.injective
  rw [map_zero]
  ext i
  have h2 : (hA.eigenvectorBasis hn).repr (A u) i = hA.eigenvalues hn i * (hA.eigenvectorBasis hn).repr u i :=
    hA.eigenvectorBasis_apply_self_apply hn u i
  have h3 := h1 i (Finset.mem_univ i)
  rw [h2]
  rcases mul_eq_zero.1 h3 with h | h
  · rw [h, zero_mul]; rfl
  · rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h), mul_zero]; rfl

/-- **Just after a crossing in the good direction no negative square has appeared.** If the slope `D` of the path at `s` is positive
on the kernel of `A s`, then just to the right of `s` there are no more negative squares than at `s`. -/
theorem not_hasNeg_right {A : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E} {s : ℝ} (hs : (A s : E →ₗ[ℝ] E).IsSymmetric)
    (hd : HasDerivWithinAt A D (Ioi s) s) (hcross : ∀ v, v ≠ 0 → A s v = 0 → 0 < form D v) {k : ℕ}
    (h0 : ¬ HasNeg (A s) k) : ∀ᶠ t in 𝓝[>] s, ¬ HasNeg (A t) k := by
  have hn : finrank ℝ E = finrank ℝ E := rfl
  set W := signSpace hs hn (0 ≤ ·)
  set S : Set E := Metric.sphere 0 1 ∩ (W : Set E)
  have hSc : IsCompact S := (isCompact_sphere 0 1).inter_right W.closed_of_finiteDimensional
  have cont : ∀ B : E →L[ℝ] E, Continuous fun v : E => form B v := fun B => RCLike.continuous_re.comp (continuous_id.inner B.continuous)
  have hS1 : ∀ v ∈ S, ‖v‖ = 1 := fun v hv => by simpa using hv.1
  have hS0 : ∀ v ∈ S, v ≠ 0 := fun v hv h => by have := hS1 v hv; rw [h, norm_zero] at this; exact zero_ne_one this
  -- the slope is bounded below on the kernel, and the form is bounded below away from it
  obtain ⟨c, hc, hcZ⟩ : ∃ c, 0 < c ∧ ∀ v ∈ S ∩ {v | form (A s) v = 0}, c ≤ form D v :=
    (hSc.inter_right (isClosed_eq (cont _) continuous_const)).exists_forall_le' (cont D).continuousOn
      fun v hv => hcross v (hS0 v hv.1) ((form_nonneg_signSpace hs hn hv.1.2).2 hv.2)
  obtain ⟨m, hm, hmF⟩ : ∃ m, 0 < m ∧ ∀ v ∈ S ∩ {v | form D v ≤ c / 2}, m ≤ form (A s) v :=
    (hSc.inter_right (isClosed_le (cont _) continuous_const)).exists_forall_le' (cont (A s)).continuousOn fun v hv => by
      refine lt_of_le_of_ne (form_nonneg_signSpace hs hn hv.1.2).1 fun h => ?_
      have h1 := hcZ v ⟨hv.1, h.symm⟩
      have h2 : form D v ≤ c / 2 := hv.2
      linarith
  -- the path is its tangent up to `c/4` times the step
  have hlo : ∀ᶠ t in 𝓝[>] s, ‖A t - A s - (t - s) • D‖ ≤ c / 4 * ‖t - s‖ :=
    (hasDerivWithinAt_iff_isLittleO.1 hd).def (by positivity)
  have hsmall : ∀ᶠ t in 𝓝[>] s, t < s + m / (2 * (‖D‖ + c)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_add_of_pos_right s (by positivity)))
  filter_upwards [hlo, hsmall, self_mem_nhdsWithin] with t h1 h2 h3
  have ht : 0 < t - s := sub_pos.2 h3
  rw [Real.norm_of_nonneg ht.le] at h1
  have hpos : ∀ v ∈ S, 0 < form (A t) v := by
    intro v hv
    have e : form (A t) v = form (A s) v + (t - s) * form D v + form (A t - A s - (t - s) • D) v := by
      simp only [form, sub_apply, smul_apply, inner_sub_right, inner_smul_right, map_sub]
      simp
    have b1 : -(c / 4 * (t - s)) ≤ form (A t - A s - (t - s) • D) v := by
      have := form_le_norm (-(A t - A s - (t - s) • D)) v
      rw [form_neg, norm_neg, hS1 v hv] at this
      linarith
    have b2 : -‖D‖ ≤ form D v := by
      have := form_le_norm (-D) v
      rw [form_neg, norm_neg, hS1 v hv] at this
      linarith
    have b3 := (form_nonneg_signSpace hs hn hv.2).1
    rw [e]
    by_cases hD : form D v ≤ c / 2
    · have b4 := hmF v ⟨hv, hD⟩
      have b5 : (t - s) * (2 * (‖D‖ + c)) < m := by
        rw [← lt_div_iff₀ (by positivity)]; linarith
      nlinarith [norm_nonneg D]
    · push Not at hD
      nlinarith
  have hposW : PosDefOn (A t) W := by
    intro v hv hv0
    have hv1 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    have := hpos ((‖v‖⁻¹ : ℝ) • v) ⟨by simp [norm_smul, hv1], W.smul_mem _ hv⟩
    have h5 := form_smul (A t) ‖v‖⁻¹ v
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h5
    rw [h5] at this
    exact (pos_iff_pos_of_mul_pos this).1 (by positivity)
  rintro ⟨V, hV, hVn⟩
  have hdisj : V ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact lt_asymm (hVn v (Submodule.mem_inf.1 hv).1 hv0) (hposW v (Submodule.mem_inf.1 hv).2 hv0)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hle := Submodule.finrank_le (V ⊔ W)
  rw [hdisj, finrank_bot] at hsum
  have hW : _ ≤ finrank ℝ W := card_le_finrank_signSpace hs hn (0 ≤ ·)
  have hN := card_le_finrank_signSpace hs hn (· < 0)
  have hcard : (Finset.univ.filter fun i => 0 ≤ hs.eigenvalues hn i).card +
      (Finset.univ.filter fun i => hs.eigenvalues hn i < 0).card = finrank ℝ E := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => 0 ≤ hs.eigenvalues hn i)
    simpa only [not_le, Finset.card_univ, Fintype.card_fin] using this
  exact h0 ⟨signSpace hs hn (· < 0), by omega, fun v hv hv0 => form_signSpace hs hn hv hv0⟩

/-! ## The index along a path -/

theorem isClosed_not_hasNeg (k : ℕ) : IsClosed {B : E →L[ℝ] E | ¬ HasNeg B k} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro B hB
  have hB' : HasNeg B k := not_not.1 hB
  obtain ⟨V, hV, hVn⟩ := hB'
  obtain ⟨δ, hδ, h⟩ := negDefOn_nhds hVn
  refine ⟨δ, hδ, fun C hC => not_not.2 ⟨V, hV, h C ?_⟩⟩
  rwa [Metric.mem_ball, dist_eq_norm] at hC

/-- **The sign of the crossings makes the index one-way.** Along a path of symmetric operators whose slope is positive on the kernel
wherever there is one, no negative square ever appears. A path with no kernel at all is the case `InertiaFlow` had. -/
theorem not_hasNeg_of_crossing {A A' : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hsym : ∀ s ∈ Icc a b, (A s : E →ₗ[ℝ] E).IsSymmetric) (hd : ∀ s ∈ Ico a b, HasDerivWithinAt A (A' s) (Ioi s) s)
    (hcross : ∀ s ∈ Ico a b, ∀ v, v ≠ 0 → A s v = 0 → 0 < form (A' s) v) {k : ℕ} (ha : ¬ HasNeg (A a) k) :
    ¬ HasNeg (A b) k := by
  have hcl : IsClosed ({t | ¬ HasNeg (A t) k} ∩ Icc a b) := by
    rw [inter_comm]; exact hA.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_not_hasNeg k)
  exact hcl.Icc_subset_of_forall_mem_nhdsWithin ha
    (fun s hs => not_hasNeg_right (hsym s (Ico_subset_Icc_self hs.2)) (hd s hs.2) (hcross s hs.2) hs.1) ⟨hab, le_rfl⟩

/-! ## Stretching against the threshold -/

omit [FiniteDimensional ℝ E] in
/-- The slope of the pencil `w² − T²`. -/
theorem hasDerivWithinAt_pencil {T : ℝ → E →L[ℝ] E} {w : ℝ → ℝ} {T' : E →L[ℝ] E} {w' s : ℝ}
    (hT : HasDerivWithinAt T T' (Ioi s) s) (hw : HasDerivWithinAt w w' (Ioi s) s) :
    HasDerivWithinAt (fun t => pencil (T t) (w t)) ((2 * w s * w') • (1 : E →L[ℝ] E) - (T' * T s + T s * T')) (Ioi s) s := by
  have h1 : HasDerivWithinAt (fun t => w t ^ 2) (2 * w s * w') (Ioi s) s := by
    have h := hw.pow 2; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h; exact h
  exact (h1.smul_const (1 : E →L[ℝ] E)).sub (hT.mul hT)

omit [FiniteDimensional ℝ E] in
/-- The form of that slope on a vector `v`: twice the growth of the threshold less the stretching `⟪T v, T' v⟫`. -/
theorem form_pencil_slope {T T' : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (hT' : (T' : E →ₗ[ℝ] E).IsSymmetric)
    (w w' : ℝ) (v : E) :
    form ((2 * w * w') • (1 : E →L[ℝ] E) - (T' * T + T * T')) v = 2 * (w * w' * ‖v‖ ^ 2 - ⟪T v, T' v⟫_ℝ) := by
  have h1 : ⟪v, T' (T v)⟫_ℝ = ⟪T v, T' v⟫_ℝ := by rw [real_inner_comm (T' v)]; exact (hT' v (T v)).symm
  have h2 : ⟪v, T (T' v)⟫_ℝ = ⟪T v, T' v⟫_ℝ := (hT v (T' v)).symm
  simp only [form, sub_apply, smul_apply, one_apply_eq_self,
    add_apply, mul_apply_eq_comp, inner_sub_right, inner_add_right, inner_smul_right, h1, h2,
    real_inner_self_eq_norm_sq, RCLike.re_to_real]
  ring

omit [FiniteDimensional ℝ E] in
/-- At an eigenvector the stretching is the eigenvalue times the expectation of the slope. -/
theorem stretch_eigen {T T' : E →L[ℝ] E} {μ : ℝ} {v : E} (h : T v = μ • v) : ⟪T v, T' v⟫_ℝ = μ * ⟪v, T' v⟫_ℝ := by
  rw [h, real_inner_smul_left]

/-- **A gap from a bound on the stretching at resonance.** Let `T` move through symmetric steps from rank at most one, with a
threshold `w`. Suppose that whenever a vector sits exactly at the threshold, `T² v = w² v`, its stretching `⟪T v, T' v⟫` is less than the
growth `w w' ‖v‖²` of the threshold. Then at the end every vector orthogonal to a top eigenvector above the threshold contracts by
`w`. -/
theorem gap_of_stretch_bound {T T' : ℝ → E →L[ℝ] E} {w w' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hT : ContinuousOn T (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hsym : ∀ s ∈ Icc a b, (T s : E →ₗ[ℝ] E).IsSymmetric)
    (hsym' : ∀ s ∈ Ico a b, (T' s : E →ₗ[ℝ] E).IsSymmetric) (hdT : ∀ s ∈ Ico a b, HasDerivWithinAt T (T' s) (Ioi s) s)
    (hdw : ∀ s ∈ Ico a b, HasDerivWithinAt w (w' s) (Ioi s) s)
    (hstretch : ∀ s ∈ Ico a b, ∀ v, v ≠ 0 → T s (T s v) = w s ^ 2 • v → ⟪T s v, T' s v⟫_ℝ < w s * w' s * ‖v‖ ^ 2)
    (hstart : finrank ℝ (LinearMap.range (T a : E →ₗ[ℝ] E)) ≤ 1) {e : E} (he : e ≠ 0) {μ : ℝ} (heig : T b e = μ • e)
    (hμ : w b ^ 2 < μ ^ 2) (u : E) (hu : ⟪e, u⟫_ℝ = 0) : ‖T b u‖ ^ 2 ≤ w b ^ 2 * ‖u‖ ^ 2 := by
  have hstart' : ¬ HasNeg (pencil (T a) (w a)) 2 := by
    rw [hasNeg_pencil_iff (hsym a ⟨le_rfl, hab⟩)]; exact not_above_of_rank_le hstart (w a)
  have hend := not_hasNeg_of_crossing (A := fun s => pencil (T s) (w s)) hab
    (((hw.pow 2).smul continuousOn_const).sub (hT.mul hT)) (fun s hs => pencil_isSymmetric (hsym s hs) (w s))
    (fun s hs => hasDerivWithinAt_pencil (hdT s hs) (hdw s hs)) (fun s hs v hv0 hv => by
      have h1 : T s (T s v) = w s ^ 2 • v := by
        have h := hv
        simp only [pencil, sub_apply, smul_apply, one_apply_eq_self,
          mul_apply_eq_comp, sub_eq_zero] at h
        exact h.symm
      rw [form_pencil_slope (hsym s (Ico_subset_Icc_self hs)) (hsym' s hs)]
      have := hstretch s hs v hv0 h1
      linarith) hstart'
  rw [hasNeg_pencil_iff (hsym b ⟨hab, le_rfl⟩)] at hend
  exact contracts_of_index_one (hsym b ⟨hab, le_rfl⟩) hend he (by simpa using heig) hμ u hu

end RH.IndexFlow

#print axioms RH.IndexFlow.not_hasNeg_right
#print axioms RH.IndexFlow.not_hasNeg_of_crossing
#print axioms RH.IndexFlow.gap_of_stretch_bound
