import Vendor.Whole.Dec25.MagneticPath.SplitStep
import Vendor.Whole.Dec25.MagneticPath.RatioPath

/-!
# The 4D mass gap from one inequality on the magnetic energy

Tom, 2026-12-25: "Go straight to 4D. Try it on the 4D transfer step at strong coupling; skip the 2D case".

`magT N L β s` is the 4D step with electric coupling `β` and magnetic coupling `s`; `magT_self`: at `s = β` it is `transfer N L β`.

* `hasDerivAt_magT`: it moves differentiably with `s`, in norm.
* **`stretch_eq`**: at an eigenvector `v` with eigenvalue `κ` the stretching is `⟪v, T' v⟫ = -κ E(v)`, `E(v) = magE v` the magnetic
  energy, the mean of the action of the spatial plaquettes.
* `MagneticBound`: a state orthogonal to the vacuum, exactly at the level `r`, has magnetic energy more than the vacuum's less `m`.
  **`ratio_of_magnetic`**: it carries a ratio from one magnetic coupling to a larger one.
* **`uniformGap_of_magnetic`**: `UniformGap N β` for any `β`, from `MagneticBound` on `s₀ ≤ s < β`, `s₀ = e^{-4β}/512`, uniformly in the
  volume. Up to `s₀` nothing is assumed (`wilsonSplit_hasRatio`).

**The inequality is open.** `magneticBound_of_ratio`: where a gap is already known it says nothing, because no state sits at the level; so
at strong coupling, where it was tried first, it holds and is empty. It is a form of the gap to prove: one comparison of two magnetic
energies, at one level, in place of the exclusion of every crossing. The two energies are each of the order of the volume, so what has to be
bounded is their difference.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.MagneticPath

open MeasureTheory StatementsV3 Filter Topology Set RH.TransferOperator RH.HurwitzGauge

/-! ## The operator of a kernel depends on the kernel linearly and continuously -/

section kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem kerOp_add (K K' : C(X × X, ℝ)) : kerOp μ (K + K') = kerOp μ K + kerOp μ K' := by
  ext1 f
  refine ext_inner_left ℝ fun g => ?_
  rw [add_apply, inner_add_right, inner_kerOp, inner_kerOp, inner_kerOp,
    ← integral_add (integrable_form μ K f g) (integrable_form μ K' f g)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ContinuousMap.add_apply]; ring

theorem kerOp_const_mul (c : ℝ) (K : C(X × X, ℝ)) : kerOp μ (c • K) = c • kerOp μ K := by
  ext1 f
  refine ext_inner_left ℝ fun g => ?_
  rw [smul_apply, inner_smul_right, inner_kerOp, inner_kerOp, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring

theorem norm_kerOp_le (K : C(X × X, ℝ)) : ‖kerOp μ K‖ ≤ ‖K‖ := by
  have hb : ∀ {f : L2 μ} {C : ℝ}, 0 ≤ C → (∀ᵐ x ∂μ, ‖f x‖ ≤ C) → ‖f‖ ≤ C := fun {f C} hC h => by
    have h1 := Lp.norm_le_of_ae_bound hC h
    have h2 : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal]
    rwa [h2, NNReal.coe_one, Real.one_rpow, one_mul] at h1
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun f => ?_
  refine hb (by positivity) ?_
  filter_upwards [kerOp_ae_smooth μ K f] with x hx
  rw [hx, smooth_apply]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  refine hb (norm_nonneg K) ?_
  filter_upwards [rowVec_ae μ K x] with y hy
  rw [hy]; exact K.norm_coe_le_norm (x, y)

/-- `K ↦ kerOp K` as a continuous linear map. -/
def kerL : C(X × X, ℝ) →L[ℝ] (L2 μ →L[ℝ] L2 μ) :=
  LinearMap.mkContinuous { toFun := kerOp μ, map_add' := kerOp_add μ, map_smul' := kerOp_const_mul μ } 1 fun K => by
    rw [one_mul]; exact norm_kerOp_le μ K

theorem kerL_apply (K : C(X × X, ℝ)) : kerL μ K = kerOp μ K := rfl

end kernel

/-! ## The magnetic path -/

variable {N L : ℕ} [NeZero L]

/-- The action of the plaquettes of a slice, as a continuous function: the magnetic energy. -/
def magC (N L : ℕ) [NeZero L] : C(SliceConfig N L, ℝ) := ⟨sliceAction, continuous_sliceAction⟩

/-- Half the magnetic energy of each of the two slices. -/
def magS (N L : ℕ) [NeZero L] : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => (sliceAction p.1 + sliceAction p.2) / 2,
    ((continuous_sliceAction.comp continuous_fst).add (continuous_sliceAction.comp continuous_snd)).div_const 2⟩

/-- The electric kernel. -/
def linkC (N L : ℕ) [NeZero L] (β : ℝ) : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => linkKernel β p.1 p.2, continuous_linkKernel β⟩

/-- The 4D transfer kernel with electric coupling `β` and magnetic coupling `s`. -/
def magK (N L : ℕ) [NeZero L] (β s : ℝ) : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  linkC N L β * NormedSpace.exp (s • -magS N L)

theorem magK_apply (β s : ℝ) (U V : SliceConfig N L) :
    magK N L β s (U, V) = Real.exp (-(s / 2 * sliceAction U)) * linkKernel β U V * Real.exp (-(s / 2 * sliceAction V)) := by
  have h : (NormedSpace.exp (s • -magS N L) : C(SliceConfig N L × SliceConfig N L, ℝ)) (U, V) =
      Real.exp (-(s * ((sliceAction U + sliceAction V) / 2))) := by
    have h1 := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ (U, V) : C(SliceConfig N L × SliceConfig N L, ℝ) →ₐ[ℝ] ℝ)
      (continuous_eval_const (U, V)) (s • -magS N L)
    have h2 : (ContinuousMap.evalAlgHom ℝ ℝ (U, V) : C(SliceConfig N L × SliceConfig N L, ℝ) →ₐ[ℝ] ℝ)
        (NormedSpace.exp (s • -magS N L)) = _ := h1
    rw [← Real.exp_eq_exp_ℝ] at h2
    refine h2.trans ?_
    congr 1
    show s * -((sliceAction U + sliceAction V) / 2) = _
    ring
  show linkKernel β U V * _ = _
  rw [h, mul_right_comm, ← Real.exp_add, mul_comm]
  congr 2; ring

/-- The 4D step with electric coupling `β` and magnetic coupling `s`. -/
def magT (N L : ℕ) [NeZero L] (β s : ℝ) : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L) := kerOp (sliceHaar N L) (magK N L β s)

/-- At equal couplings it is the tree's transfer operator. -/
theorem magT_self (β : ℝ) : magT N L β β = transfer N L β := by
  unfold magT transfer
  congr 1
  ext ⟨U, V⟩
  rw [magK_apply, transferKernel_apply]

theorem sliceW_wilson {s : ℝ} (hs : 0 ≤ s) (U : SliceConfig N L) :
    sliceW (wilson N hs) U = Real.exp (-(s / 2 * sliceAction U)) := by
  have h1 : sliceAction U = ∑ x : SliceSite L, ∑ j : Fin 3, plaq N (slicePlaquette U x (pl1 j) (pl2 j)) :=
    Finset.sum_congr rfl fun x _ => sum_planes fun i j => plaq N (slicePlaquette U x i j)
  unfold sliceW
  simp only [wilson_v, ← Real.exp_sum]
  rw [h1]
  simp only [Finset.mul_sum, Finset.sum_neg_distrib]

theorem linkW_wilson {β : ℝ} (hβ : 0 ≤ β) (U V : SliceConfig N L) : linkW (wilson N hβ) U V = linkKernel β U V := by
  unfold linkW linkKernel
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show ∏ x : SliceSite L, ∏ i : Fin 3, Real.exp (-(β * plaq N (timePlaquette U W V x i))) = _
  simp only [← Real.exp_sum]
  unfold timeAction
  simp only [Finset.mul_sum, Finset.sum_neg_distrib]

theorem magT_eq {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) : magT N L β s = wilsonSplit N L hs hβ := by
  unfold magT wilsonSplit splitT
  congr 1
  ext ⟨U, V⟩
  rw [magK_apply, splitK_apply, sliceW_wilson, sliceW_wilson, linkW_wilson]

theorem magK_symm (β s : ℝ) (U V : SliceConfig N L) : magK N L β s (U, V) = magK N L β s (V, U) := by
  rw [magK_apply, magK_apply, linkKernel_symm]; ring

theorem magK_ge (N L : ℕ) [NeZero L] (β s : ℝ) : ∃ c, 0 < c ∧ ∀ p, c ≤ magK N L β s p := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig N L × SliceConfig N L))
    (magK N L β s).continuous.continuousOn
  refine ⟨magK N L β s p, ?_, fun q => hp (Set.mem_univ q)⟩
  obtain ⟨U, V⟩ := p
  rw [magK_apply]
  exact mul_pos (mul_pos (Real.exp_pos _) (linkKernel_pos β U V)) (Real.exp_pos _)

theorem magT_symm (β s : ℝ) :
    ((magT N L β s : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L)) : L2 (sliceHaar N L) →ₗ[ℝ] L2 (sliceHaar N L)).IsSymmetric :=
  kerOp_symm _ (magK_symm β s)

/-- The step is positive. -/
theorem magT_nonneg {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) (f : L2 (sliceHaar N L)) : 0 ≤ inner ℝ f (magT N L β s f) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (s := (Set.univ : Set (SliceConfig N L)))
    (f := fun U => Real.exp (-(s / 2 * sliceAction U))) (Real.continuous_exp.comp (continuous_const.mul continuous_sliceAction).neg).continuousOn
  have hg : Integrable (fun U => Real.exp (-(s / 2 * sliceAction U)) * f U) (sliceHaar N L) :=
    (integrable_L2 _ f).bdd_mul (c := C)
      (Real.continuous_exp.comp (continuous_const.mul continuous_sliceAction).neg).aestronglyMeasurable
      (Eventually.of_forall fun U => hC U (Set.mem_univ U))
  have h : inner ℝ f (magT N L β s f) = ∫ U, ∫ V, linkKernel β U V *
      ((Real.exp (-(s / 2 * sliceAction U)) * f U) * (Real.exp (-(s / 2 * sliceAction V)) * f V))
        ∂sliceHaar N L ∂sliceHaar N L := by
    unfold magT
    rw [inner_kerOp, integral_prod _ (integrable_form _ _ f f)]
    refine integral_congr_ae (Eventually.of_forall fun U => integral_congr_ae (Eventually.of_forall fun V => ?_))
    show magK N L β s (U, V) * (f U * f V) = _
    rw [magK_apply]; ring
  rw [h]
  exact linkForm_nonneg hβ hg

/-- The slope of the step in the magnetic coupling. -/
def magD (N L : ℕ) [NeZero L] (β s : ℝ) : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L) :=
  kerOp (sliceHaar N L) (magK N L β s * -magS N L)

theorem hasDerivAt_magT (β s : ℝ) : HasDerivAt (fun t => magT N L β t) (magD N L β s) s := by
  have h1 : HasDerivAt (fun t : ℝ => magK N L β t) (magK N L β s * -magS N L) s := by
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-magS N L) s).const_mul (linkC N L β)
    rw [← mul_assoc] at h2
    exact h2
  exact (kerL (sliceHaar N L)).hasFDerivAt.comp_hasDerivAt s h1

/-- **The magnetic energy of a state**: the mean of the action of the spatial plaquettes. -/
def magE (v : L2 (sliceHaar N L)) : ℝ := ∫ U, sliceAction U * v U ^ 2 ∂sliceHaar N L

/-- **Stretching is magnetic energy.** At an eigenvector the slope of the step is minus the eigenvalue times the magnetic energy. -/
theorem stretch_eq {β s κ : ℝ} (hκ : κ ≠ 0) {v : L2 (sliceHaar N L)} (hv : magT N L β s v = κ • v) :
    inner ℝ v (magD N L β s v) = -(κ * magE v) := by
  obtain ⟨f, hf, hfe⟩ := exists_continuous_eigen (sliceHaar N L) (magK N L β s) hκ hv
  have hE : magE v = ∫ U, f U * (magC N L * f) U ∂sliceHaar N L := by
    unfold magE
    rw [← hf]
    refine integral_congr_ae ?_
    filter_upwards [cls_ae (sliceHaar N L) f] with U hU
    rw [hU]
    show sliceAction U * f U ^ 2 = f U * (sliceAction U * f U)
    ring
  have hact : ∀ U, act (sliceHaar N L) (magK N L β s * -magS N L) f U =
      -(1 / 2) * (sliceAction U * act (sliceHaar N L) (magK N L β s) f U + act (sliceHaar N L) (magK N L β s) (magC N L * f) U) := by
    intro U
    have c1 : Integrable (fun V => magK N L β s (U, V) * f V) (sliceHaar N L) :=
      SpectralWeight.int_cont _ (((magK N L β s).continuous.comp (Continuous.prodMk_right U)).mul f.continuous)
    have c2 : Integrable (fun V => magK N L β s (U, V) * (magC N L * f) V) (sliceHaar N L) :=
      SpectralWeight.int_cont _ (((magK N L β s).continuous.comp (Continuous.prodMk_right U)).mul (magC N L * f).continuous)
    rw [act_apply, act_apply, act_apply, ← integral_const_mul, ← integral_add (c1.const_mul _) c2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    show magK N L β s (U, V) * -((sliceAction U + sliceAction V) / 2) * f V =
      -(1 / 2) * (sliceAction U * (magK N L β s (U, V) * f V) + magK N L β s (U, V) * (sliceAction V * f V))
    ring
  have h2 : ∫ U, f U * act (sliceHaar N L) (magK N L β s) (magC N L * f) U ∂sliceHaar N L = κ * magE v := by
    rw [← inner_cls, cls_act]
    have h3 := kerOp_symm (sliceHaar N L) (magK_symm (N := N) (L := L) β s) (cls _ f) (cls _ (magC N L * f))
    simp only [ContinuousLinearMap.coe_coe] at h3
    rw [← h3, ← cls_act, hfe, inner_cls, hE, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring
  have h1 : ∫ U, f U * (sliceAction U * act (sliceHaar N L) (magK N L β s) f U) ∂sliceHaar N L = κ * magE v := by
    rw [hfe, hE, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show f U * (sliceAction U * (κ * f U)) = κ * (f U * (sliceAction U * f U))
    ring
  have i1 : Integrable (fun U => f U * (sliceAction U * act (sliceHaar N L) (magK N L β s) f U)) (sliceHaar N L) :=
    SpectralWeight.int_cont _ (f.continuous.mul (continuous_sliceAction.mul (act (sliceHaar N L) (magK N L β s) f).continuous))
  have i2 : Integrable (fun U => f U * act (sliceHaar N L) (magK N L β s) (magC N L * f) U) (sliceHaar N L) :=
    SpectralWeight.int_cont _ (f.continuous.mul (act (sliceHaar N L) (magK N L β s) (magC N L * f)).continuous)
  have h4 : inner ℝ v (magD N L β s v) =
      ∫ U, f U * act (sliceHaar N L) (magK N L β s * -magS N L) f U ∂sliceHaar N L := by
    rw [← inner_cls, cls_act, hf]; rfl
  have h5 : ∫ U, f U * act (sliceHaar N L) (magK N L β s * -magS N L) f U ∂sliceHaar N L =
      ∫ U, -(1 / 2) * (f U * (sliceAction U * act (sliceHaar N L) (magK N L β s) f U) +
        f U * act (sliceHaar N L) (magK N L β s) (magC N L * f) U) ∂sliceHaar N L :=
    integral_congr_ae (Eventually.of_forall fun U => by simp only [hact]; ring)
  rw [h4, h5, integral_const_mul, integral_add i1 i2, h1, h2]
  ring

/-! ## The inequality that is left -/

/-- **The magnetic inequality.** Of the 4D step with couplings `(β, s)` on a slice of side `L`: a state `v` orthogonal to the vacuum
`Ω`, exactly at the level `r` times the top, has magnetic energy more than the vacuum's less `m`. -/
def MagneticBound (N L : ℕ) [NeZero L] (β s m r : ℝ) : Prop :=
  ∀ (lam : ℝ) (Ω v : L2 (sliceHaar N L)), 0 < lam → (∀ g, ‖magT N L β s g‖ ≤ lam * ‖g‖) → ‖Ω‖ = 1 → magT N L β s Ω = lam • Ω →
    ‖v‖ = 1 → inner ℝ Ω v = 0 → magT N L β s v = (r * lam) • v → magE Ω - magE v < m

/-- **The magnetic inequality carries a ratio from the magnetic coupling `a` to `b`**, the ratio growing like `e^{m (s - a)}`. -/
theorem ratio_of_magnetic {β : ℝ} (hβ : 0 ≤ β) {a b m ρ : ℝ} (hab : a ≤ b) (hm : 0 ≤ m) (hρ : 0 < ρ)
    (hbud : ρ * Real.exp (m * (b - a)) < 1)
    (hmag : ∀ s ∈ Ico a b, MagneticBound N L β s m (ρ * Real.exp (m * (s - a)))) (h0 : HasRatio (magT N L β a) ρ) :
    HasRatio (magT N L β b) (ρ * Real.exp (m * (b - a))) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set r : ℝ → ℝ := fun s => ρ * Real.exp (m * (s - a)) with hr
  have hrd : ∀ s, HasDerivAt r (m * r s) s := fun s => by
    have h1 : HasDerivAt (fun s => m * (s - a)) m s := by simpa using ((hasDerivAt_id s).sub_const a).const_mul m
    have h2 := (h1.exp).const_mul ρ
    refine h2.congr_deriv ?_
    simp only [hr]; ring
  have hr0 : ∀ s, 0 < r s := fun s => mul_pos hρ (Real.exp_pos _)
  refine ratio_of_path (T := fun s => magT N L β s) (T' := fun s => magD N L β s) (r := r) (r' := fun s => m * r s) hab
    (fun s _ => (hasDerivAt_magT β s).continuousAt.continuousWithinAt) (fun s _ => (hrd s).continuousAt.continuousWithinAt)
    (fun s _ => kerOp_compact _ _) (fun s _ => magT_symm β s) (fun s _ => magT_nonneg hβ s)
    (fun s _ => ?_) (fun s _ => hr0 s) (fun s hs => ?_) (fun s _ => (hasDerivAt_magT β s).hasDerivWithinAt)
    (fun s _ => (hrd s).hasDerivWithinAt) (fun s hs lam Ω v hl htop hΩ1 hΩ hv1 ho hv => ?_) ?_
  · obtain ⟨c, hc, hKc⟩ := magK_ge N L β s
    obtain ⟨r₀, -, hr₀, h⟩ := exists_hasRatio_symm (sliceHaar N L) (magK_symm (N := N) (L := L) β s) hc hKc
    exact ⟨r₀, hr₀, h⟩
  · refine lt_of_le_of_lt ?_ hbud
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hm)) hρ.le
  · rw [stretch_eq (mul_pos (hr0 s) hl).ne' hv, stretch_eq hl.ne' hΩ]
    have h1 := hmag s hs lam Ω v hl htop hΩ1 hΩ hv1 ho hv
    have h2 : 0 < r s * lam := mul_pos (hr0 s) hl
    nlinarith
  · show HasRatio (magT N L β a) (r a)
    have : r a = ρ := by simp [hr]
    rw [this]; exact h0

/-- The magnetic coupling up to which the gap is proved. -/
def sStart (β : ℝ) : ℝ := Real.exp (-(4 * β)) / 512

/-- **The mass gap of 4D `SU(N)` Wilson theory at the coupling `β`, from one magnetic inequality.** Up to the magnetic coupling
`s₀ = e^{-4β}/512` the ratio is at most `1 - e^{-4β}/2` at every volume, with nothing assumed (`wilsonSplit_hasRatio`). From there to
`s = β` it is enough that a state at the moving level has magnetic energy at most `m` below the vacuum's, for one `m` with
`(1 - e^{-4β}/2) e^{m (β - s₀)} < 1` and every large side `L`. -/
theorem uniformGap_of_magnetic (N : ℕ) {β m : ℝ} (hβ : 0 ≤ β) (hs : sStart β ≤ β) (hm : 0 ≤ m)
    (hbud : (1 - Real.exp (-(4 * β)) / 2) * Real.exp (m * (β - sStart β)) < 1)
    (h : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s ∈ Ico (sStart β) β,
      MagneticBound N L β s m ((1 - Real.exp (-(4 * β)) / 2) * Real.exp (m * (s - sStart β)))) : UniformGap N β := by
  obtain ⟨L₀, h⟩ := h
  have hs0 : 0 ≤ sStart β := div_nonneg (Real.exp_pos _).le (by norm_num)
  have h1 : Real.exp (-(4 * β)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hρ : 0 < 1 - Real.exp (-(4 * β)) / 2 := by linarith
  set R := (1 - Real.exp (-(4 * β)) / 2) * Real.exp (m * (β - sStart β)) with hR
  have hR0 : 0 < R := mul_pos hρ (Real.exp_pos _)
  refine ⟨-Real.log R, neg_pos.2 (Real.log_neg hR0 hbud), L₀, fun L _ hL => ?_⟩
  rw [neg_neg, Real.exp_log hR0, ← magT_self]
  refine ratio_of_magnetic hβ hs hm hρ hbud (h L hL) ?_
  rw [magT_eq hs0 hβ]
  exact wilsonSplit_hasRatio hs0 hβ (le_of_eq (by unfold sStart; ring)) L

/-- **What the inequality says when there is a gap already: nothing.** If the ratio at `s` is below `r`, no state sits at the level `r`,
so `MagneticBound` holds for every `m`. -/
theorem magneticBound_of_ratio {β s r r₁ : ℝ} (m : ℝ) (h : HasRatio (magT N L β s) r₁) (h1 : r₁ < r) (h2 : r < 1) (hr : 0 ≤ r₁) :
    MagneticBound N L β s m r := by
  intro lam Ω v hl htop hΩ1 hΩ hv1 ho hv
  exfalso
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨lam', Ω', hl', hΩ1', hΩ', hf⟩ := h
  have htop' := norm_le_of_ratio (magT_symm β s) hl' (h1.le.trans h2.le) hΩ1' hΩ' hf
  have e1 : lam ≤ lam' := by
    have := htop' Ω
    rwa [hΩ, norm_smul, hΩ1, mul_one, mul_one, Real.norm_of_nonneg hl.le] at this
  have e2 : lam' ≤ lam := by
    have := htop Ω'
    rwa [hΩ', norm_smul, hΩ1', mul_one, mul_one, Real.norm_of_nonneg hl'.le] at this
  have e : lam' = lam := le_antisymm e2 e1
  subst e
  have hsm : ∀ x y, inner ℝ (magT N L β s x) y = inner ℝ x (magT N L β s y) := magT_symm β s
  -- `v` is orthogonal to `Ω'`, the eigenvalues being different
  have ho' : inner ℝ Ω' v = 0 := by
    have h3 := hsm Ω' v
    rw [hΩ', hv, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h3
    have h4 : (1 - r) * lam' * inner ℝ Ω' v = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left (mul_pos (by linarith) hl').ne'
  have h5 := hf v ho'
  rw [hv, norm_smul, hv1, mul_one, mul_one, Real.norm_of_nonneg (mul_nonneg (hr.trans h1.le) hl'.le)] at h5
  nlinarith

end RH.MagneticPath

#print axioms RH.MagneticPath.hasDerivAt_magT
#print axioms RH.MagneticPath.stretch_eq
#print axioms RH.MagneticPath.ratio_of_magnetic
#print axioms RH.MagneticPath.uniformGap_of_magnetic
#print axioms RH.MagneticPath.magneticBound_of_ratio
