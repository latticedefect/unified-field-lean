import Vendor.Whole.Dec27.ColourClimb.TurnSwap

/-!
# The charged sector of `SU(N)`: what the centre turns

Tom, 2026-12-27: "it climbs it twists and grows and make the SU3 know and keep going".

The states of a slice that the centre of `SU(N)` leaves alone are `RH.CentreFlux.neutralZ` (Dec24). For `SU(3)` the rest are the two trialities. `chargedZ` is their weight in the box, `boxZ - neutralZ`. For `SU(2)` this is the odd flux sector.

* `iter_cker`: the powers of the kernel without its neutral part are the powers of the kernel without the powers of the neutral part. `cker_eigen`: an eigenvector of it is an eigenvector of the step that the average over the centre sends to zero.
* **`spectral_charged`**: the charged weight is a sum of powers of eigenvalues `≥ 0`.
* **`chargedZ_swap`**, by `twZ_swap`: it does not see an exchange of the two sides of the twist plane. Each power of the centre goes to its inverse, and the sum over all of them stays.
* `charged_le_defect`: its share of the box is at most what the box lacks in purity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourClimb

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox RH.CentreFlux

/-! ### A symmetry of finite order -/

section abstract

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)} {n : ℕ} (τ : TwistN μ K n)

/-- The kernel without its neutral part. -/
def cker : C(X × X, ℝ) := K - τ.nker

theorem cker_apply (x y : X) : cker τ (x, y) = K (x, y) - τ.nker (x, y) := rfl

theorem iter_turn (m j : ℕ) (x y : X) : iter μ K m ((⇑τ.κ)^[j] x, (⇑τ.κ)^[j] y) = iter μ K m (x, y) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [τ.iterate_succ'', τ.iterate_succ'', τ.iter_κ, ih]

theorem nker_inv (hn : 0 < n) (m : ℕ) (x y : X) : iter μ τ.nker m (τ.κ x, y) = iter μ τ.nker m (x, y) := by
  rw [τ.iter_nker hn, τ.iter_nker hn]
  congr 1
  have e : ∀ l, iter μ K m (x, (⇑τ.κ)^[l] y) = iter μ K m (τ.κ x, (⇑τ.κ)^[l + 1] y) := fun l => by rw [τ.iterate_succ'', τ.iter_κ]
  simp only [e]
  exact (sum_range_shift (fun l => iter μ K m (τ.κ x, (⇑τ.κ)^[l] y)) (by simp only [τ.order, Function.iterate_zero, id_eq])).symm

/-- One step of the kernel after `m` neutral steps is `m + 1` neutral steps. -/
theorem step_neutral (hn : 0 < n) (m : ℕ) (x y : X) : ∫ z, K (x, z) * iter μ τ.nker m (z, y) ∂μ = iter μ τ.nker (m + 1) (x, y) :=
  (τ.integral_nker_mul hn (g := fun z => iter μ τ.nker m (z, y)) ((iter μ τ.nker m).continuous.comp (Continuous.prodMk_left _)) (fun z => nker_inv τ hn m z y) x).symm

/-- One neutral step after `m` steps is `m + 1` neutral steps. -/
theorem neutral_step (hn : 0 < n) (m : ℕ) (x y : X) : ∫ z, τ.nker (x, z) * iter μ K m (z, y) ∂μ = iter μ τ.nker (m + 1) (x, y) := by
  have hc : ∀ j, Continuous fun z => K (x, (⇑τ.κ)^[j] z) * iter μ K m (z, y) := fun j =>
    (K.continuous.comp (continuous_const.prodMk (τ.iterate_cont j))).mul ((iter μ K m).continuous.comp (Continuous.prodMk_left _))
  have e1 : ∀ z, τ.nker (x, z) * iter μ K m (z, y) = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K (x, (⇑τ.κ)^[j] z) * iter μ K m (z, y) := fun z => by
    rw [τ.nker_apply, mul_assoc, Finset.sum_mul]
  simp only [e1]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => cint μ (hc j), τ.iter_nker hn]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := (Finset.mem_range.1 hj).le
  have h1 := τ.integral_iterate (fun z => K (x, z) * iter μ K m ((⇑τ.κ)^[n - j] z, y)) j
  simp only [τ.iterate_sub j hj'] at h1
  rw [h1]
  show _ = ∫ z, K (x, z) * iter μ K m (z, (⇑τ.κ)^[j] y) ∂μ
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← iter_turn τ m j ((⇑τ.κ)^[n - j] z) y, τ.iterate_sub' j hj']

/-- **The powers of the charged kernel.** -/
theorem iter_cker (hn : 0 < n) (m : ℕ) (x y : X) : iter μ (cker τ) m (x, y) = iter μ K m (x, y) - iter μ τ.nker m (x, y) := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    have c1 : Continuous fun z => K (x, z) := K.continuous.comp (Continuous.prodMk_right x)
    have c2 : Continuous fun z => τ.nker (x, z) := τ.nker.continuous.comp (Continuous.prodMk_right x)
    have c3 : Continuous fun z => iter μ K m (z, y) := (iter μ K m).continuous.comp (Continuous.prodMk_left _)
    have c4 : Continuous fun z => iter μ τ.nker m (z, y) := (iter μ τ.nker m).continuous.comp (Continuous.prodMk_left _)
    have i1 : Integrable (fun z => K (x, z) * iter μ K m (z, y)) μ := cint μ (c1.mul c3)
    have i2 : Integrable (fun z => K (x, z) * iter μ τ.nker m (z, y)) μ := cint μ (c1.mul c4)
    have i3 : Integrable (fun z => τ.nker (x, z) * iter μ K m (z, y)) μ := cint μ (c2.mul c3)
    have i4 : Integrable (fun z => τ.nker (x, z) * iter μ τ.nker m (z, y)) μ := cint μ (c2.mul c4)
    have i12 : Integrable (fun z => K (x, z) * iter μ K m (z, y) - K (x, z) * iter μ τ.nker m (z, y)) μ := i1.sub i2
    have i34 : Integrable (fun z => τ.nker (x, z) * iter μ K m (z, y) - τ.nker (x, z) * iter μ τ.nker m (z, y)) μ := i3.sub i4
    show ∫ z, cker τ (x, z) * iter μ (cker τ) m (z, y) ∂μ = _
    have e : ∀ z, cker τ (x, z) * iter μ (cker τ) m (z, y) = (K (x, z) * iter μ K m (z, y) - K (x, z) * iter μ τ.nker m (z, y)) -
        (τ.nker (x, z) * iter μ K m (z, y) - τ.nker (x, z) * iter μ τ.nker m (z, y)) := fun z => by rw [ih, cker_apply]; ring
    simp only [e]
    rw [integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4, step_neutral τ hn, neutral_step τ hn]
    show _ - _ - (_ - iter μ τ.nker (m + 1) (x, y)) = _
    show iter μ K (m + 1) (x, y) - _ - _ = _
    ring

theorem trZ_cker (hn : 0 < n) (m : ℕ) : trZ μ (cker τ) m = trZ μ K m - τ.neutral m := by
  rw [← τ.trZ_nker hn]
  unfold trZ
  simp only [iter_cker τ hn]
  exact integral_sub (cint μ ((iter μ K (m - 1)).continuous.comp (continuous_id.prodMk continuous_id))) (cint μ ((iter μ τ.nker (m - 1)).continuous.comp (continuous_id.prodMk continuous_id)))

theorem kerOp_cker (f : L2 μ) : kerOp μ (cker τ) f = kerOp μ K f - kerOp μ K (τ.proj f) := by
  have h : kerOp μ τ.nker f = kerOp μ K (τ.proj f) := by rw [τ.kerOp_nker, mul_apply_eq_comp]
  rw [← h]
  apply Lp.ext
  filter_upwards [kerOp_ae μ (cker τ) f, kerOp_ae μ K f, kerOp_ae μ τ.nker f, Lp.coeFn_sub (kerOp μ K f) (kerOp μ τ.nker f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]
  have hb : ∀ k : C(X × X, ℝ), Integrable (fun y => k (x, y) * f y) μ := fun k =>
    (integrable_L2 μ f).bdd_mul (c := ‖k‖) (k.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable (Eventually.of_forall fun _ => k.norm_coe_le_norm _)
  rw [← integral_sub (hb K) (hb τ.nker)]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; rw [cker_apply]; ring)

theorem proj_proj (hn : 0 < n) (f : L2 μ) : τ.proj (τ.proj f) = τ.proj f := by
  have e := congrArg (fun A : L2 μ →L[ℝ] L2 μ => A f) (τ.proj_mul_proj hn)
  simpa only [mul_apply_eq_comp] using e

theorem proj_kerOp (f : L2 μ) : τ.proj (kerOp μ K f) = kerOp μ K (τ.proj f) := by
  have e := congrArg (fun A : L2 μ →L[ℝ] L2 μ => A f) τ.proj_comm
  simpa only [mul_apply_eq_comp] using e

theorem cker_symm (hK : ∀ x y, K (x, y) = K (y, x)) (x y : X) : cker τ (x, y) = cker τ (y, x) := by
  rw [cker_apply, cker_apply, hK, τ.nker_symm hK]

theorem cker_nonneg (hn : 0 < n) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (f : L2 μ) : 0 ≤ inner ℝ f (kerOp μ (cker τ) f) := by
  set g := f - τ.proj f with hg
  have h1 : kerOp μ (cker τ) f = kerOp μ K g := by rw [kerOp_cker, hg, map_sub]
  have h2 : τ.proj g = 0 := by rw [hg, map_sub, proj_proj τ hn, sub_self]
  have h3 : inner ℝ (τ.proj f) (kerOp μ K g) = 0 := by rw [τ.inner_proj, proj_kerOp, h2, map_zero, inner_zero_right]
  have h4 : inner ℝ f (kerOp μ K g) = inner ℝ g (kerOp μ K g) := by
    rw [hg, inner_sub_left, ← hg, h3, sub_zero]
  rw [h1, h4]; exact hpos g

/-- **The charged weight is a sum of powers.** -/
theorem spectral_charged (hn : 0 < n) (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) :
    Spectral fun m => trZ μ K m - τ.neutral m := by
  obtain ⟨ι, -, e, lam, he, hsum⟩ := hasSum_eigenvalues μ (K := cker τ) (cker_symm τ hK)
  refine ⟨ι, lam, fun i => ?_, fun m hm => ?_⟩
  · have h := cker_nonneg τ hn hpos (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    show HasSum _ (trZ μ K (k + 2) - τ.neutral (k + 2))
    rw [← trZ_cker τ hn, trZ_eq_cyclic]
    exact hsum k

/-- **An eigenvector of the charged kernel** at `l ≠ 0` is one of the kernel, and its average over the turns is zero. -/
theorem cker_eigen (hn : 0 < n) {f : L2 μ} {l : ℝ} (hl : l ≠ 0) (h : kerOp μ (cker τ) f = l • f) : τ.proj f = 0 ∧ kerOp μ K f = l • f := by
  have h1 : τ.proj f = 0 := by
    have h2 := congrArg τ.proj h
    rw [kerOp_cker, map_sub, proj_kerOp, proj_kerOp, proj_proj τ hn, sub_self, map_smul] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left hl
  exact ⟨h1, by rw [← h, kerOp_cker, h1, map_zero, sub_zero]⟩

/-- **A charged eigenfunction has turns that add to zero**, at every point. -/
theorem turns_zero (hn : 0 < n) {f : C(X, ℝ)} {l : ℝ} (hl : l ≠ 0) (hf : act μ K f = l • f) (hp : τ.proj (cls μ f) = 0) (x : X) : ∑ j ∈ Finset.range n, f ((⇑τ.κ)^[j] x) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- almost everywhere, from the projection
  have hJ : ∀ᵐ y ∂μ, ∀ j : ℕ, ((τ.J ^ j) (cls μ f)) y = f ((⇑τ.κ)^[j] y) := ae_all_iff.2 fun j => by
    have h1 : ∀ᵐ y ∂μ, (cls μ f) ((⇑τ.κ)^[j] y) = f ((⇑τ.κ)^[j] y) := by
      have hq : Measure.QuasiMeasurePreserving (⇑τ.κ)^[j] μ μ := (τ.mp.iterate j).quasiMeasurePreserving
      exact hq.ae_eq_comp (cls_ae μ f)
    filter_upwards [τ.J_pow_ae j (cls μ f), h1] with y h2 h3
    rw [h2, h3]
  have hae : ∀ᵐ y ∂μ, ∑ j ∈ Finset.range n, f ((⇑τ.κ)^[j] y) = 0 := by
    have h1 : (τ.proj (cls μ f) : X → ℝ) =ᵐ[μ] fun y => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f ((⇑τ.κ)^[j] y) := by
      rw [τ.proj_apply]
      filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (∑ j ∈ Finset.range n, (τ.J ^ j) (cls μ f)), Lp.coeFn_fun_finsetSum (Finset.range n) fun j => (τ.J ^ j) (cls μ f), hJ] with y h1 h2 h3
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      simp only [h3]
    rw [hp] at h1
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 μ] with y h2 h3
    rw [h3] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (inv_ne_zero hn')
  -- everywhere, because one step smooths
  have key : l * ∑ j ∈ Finset.range n, f ((⇑τ.κ)^[j] x) = ∫ y, K (x, y) * ∑ j ∈ Finset.range n, f ((⇑τ.κ)^[j] y) ∂μ := by
    have e1 : ∀ j, l * f ((⇑τ.κ)^[j] x) = ∫ y, K (x, y) * f ((⇑τ.κ)^[j] y) ∂μ := fun j => by
      have h1 : l * f ((⇑τ.κ)^[j] x) = act μ K f ((⇑τ.κ)^[j] x) := by rw [hf]; rfl
      rw [h1, act_apply, ← τ.integral_iterate (fun y => K ((⇑τ.κ)^[j] x, y) * f y) j]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [τ.inv_iterate])
    have hc : ∀ j, Integrable (fun y => K (x, y) * f ((⇑τ.κ)^[j] y)) μ := fun j => cint μ ((K.continuous.comp (Continuous.prodMk_right x)).mul (f.continuous.comp (τ.iterate_cont j)))
    rw [Finset.mul_sum]
    simp only [e1, Finset.mul_sum]
    exact (integral_finsetSum _ fun j _ => hc j).symm
  have h0 : ∫ y, K (x, y) * ∑ j ∈ Finset.range n, f ((⇑τ.κ)^[j] y) ∂μ = 0 := by
    rw [← integral_zero X ℝ (μ := μ)]
    exact integral_congr_ae (hae.mono fun y hy => by simp only; rw [hy, mul_zero])
  rw [h0] at key
  exact (mul_eq_zero.1 key).resolve_left hl

/-- A charged eigenvector at `l` puts `l` among the powers. -/
theorem pow_le_charged (hn : 0 < n) (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {f : L2 μ} (hf0 : f ≠ 0) {l : ℝ} (hp : τ.proj f = 0) (hf : kerOp μ K f = l • f)
    {m : ℕ} (hm : 2 ≤ m) : l ^ m ≤ trZ μ K m - τ.neutral m := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have h1 : kerOp μ (cker τ) f = l • f := by rw [kerOp_cker, hp, map_zero, sub_zero, hf]
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues μ (K := cker τ) (cker_symm τ hK)
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h := cker_nonneg τ hn hpos (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  obtain ⟨i, hi⟩ : ∃ i, inner ℝ (e i) f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h := e.hasSum_inner_mul_inner f f
    have h0 : (fun i => inner ℝ f (e i) * inner ℝ (e i) f) = fun _ => (0 : ℝ) := funext fun i => by rw [hcon i, mul_zero]
    rw [h0] at h
    exact hf0 (inner_self_eq_zero.1 (h.unique hasSum_zero))
  have hμ : lam i = l := by
    have e1 : inner ℝ (kerOp μ (cker τ) (e i)) f = inner ℝ (e i) (kerOp μ (cker τ) f) := kerOp_symm μ (cker_symm τ hK) (e i) f
    rw [he, h1, real_inner_smul_left, inner_smul_right] at e1
    exact mul_right_cancel₀ hi e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hs' := hs k
  rw [← trZ_eq_cyclic, trZ_cker τ hn] at hs'
  rw [← hμ]
  exact le_hasSum hs' i fun j _ => pow_nonneg (hnn j) _

end abstract

/-! ### The boxes -/

variable (N : ℕ) [NeZero N] (β : ℝ)

/-- **The weight of the charged states** of the box `t × a × b × c`: those that the centre turns, through the plane of the first two sides. -/
def chargedZ (t a b c : ℕ) : ℝ := boxZ N β t a b c - neutralZ N β t a b c

variable {N β}

theorem spectral_chargedZ (hβ : 0 ≤ β) (a b c : ℕ) : Spectral fun t => chargedZ N β t a b c := by
  obtain ⟨ι, lam, h0, hs⟩ := spectral_charged (boxTwistN N β a b c) (NeZero.pos N) (siteKernel_symm _ β) (siteKernel_nonneg _ hβ)
  refine ⟨ι, lam, h0, fun t ht => ?_⟩
  have : NeZero t := ⟨by omega⟩
  show HasSum _ (boxZ N β t a b c - neutralZ N β t a b c)
  rw [boxZ_eq_trZ]
  exact hs t ht

theorem chargedZ_nonneg (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) : 0 ≤ chargedZ N β t a b c := (spectral_chargedZ (N := N) hβ a b c).nonneg ht

/-- **Doubling the period at most squares it.** -/
theorem chargedZ_sq_le (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) : chargedZ N β (2 * t) a b c ≤ chargedZ N β t a b c ^ 2 := (spectral_chargedZ (N := N) hβ a b c).sq_le ht

theorem centre_pow_comm (j : ℕ) (g : SUN N) : RH.ColourGlue.centre N ^ j * g = g * RH.ColourGlue.centre N ^ j :=
  ((Commute.pow_left (RH.ColourGlue.centre_comm g) j : Commute (RH.ColourGlue.centre N ^ j) g)).eq

/-- The neutral weight is the mean of the twisted traces over the centre. -/
theorem neutralZ_eq (t a b c : ℕ) : neutralZ N β t a b c = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, twZ N β (RH.ColourGlue.centre N ^ j) t a b c := by
  unfold neutralZ TwistN.neutral
  rw [Fin.sum_univ_eq_sum_range (fun j => ∫ x, iter (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) (t - 1) (x, (⇑(boxTwistN N β a b c).κ)^[j] x) ∂linkHaar N (Fin a × Fin b × Fin c)) N]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold twZ
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  congr 2
  show (twistLinks (centreFlip N a b c))^[j] U = _
  rw [twistLinks_iterate]
  funext q k
  show centreFlip N a b c q k ^ j * U q k = RH.OneBox.flip (RH.ColourGlue.centre N ^ j) a b c q k * U q k
  unfold centreFlip RH.OneBox.flip
  split_ifs <;> simp

/-- **The neutral weight does not see an exchange of the two sides of the twist plane.** -/
theorem neutralZ_swap {t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) (b c : ℕ) : neutralZ N β t a b c = neutralZ N β a t b c := by
  rw [neutralZ_eq, neutralZ_eq]
  congr 1
  rw [← sum_range_sub (fun j => twZ N β (RH.ColourGlue.centre N ^ j) a t b c) (by simp only [RH.ColourGlue.centre_pow, pow_zero])]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := (Finset.mem_range.1 hj).le
  rw [twZ_swap (centre_pow_comm j) β ht ha b c]
  congr 1
  rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_cancel' hj', RH.ColourGlue.centre_pow]

theorem chargedZ_swap {t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) (b c : ℕ) : chargedZ N β t a b c = chargedZ N β a t b c := by
  unfold chargedZ
  rw [neutralZ_swap ht ha, RH.ToricCode.boxZ_swap]

/-- **The share of the charged states is at most what the box lacks in purity.** -/
theorem charged_le_defect (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {v : ℝ} (hp : 1 - v ≤ boxZ N β (2 * t) a b c / boxZ N β t a b c ^ 2) :
    chargedZ N β t a b c ≤ v * boxZ N β t a b c := by
  have h1 := boxZ_double_le_neutral N hβ ht a b c
  have hZ : 0 < boxZ N β t a b c := siteZ_pos _ β
  rw [le_div_iff₀ (by positivity)] at hp
  unfold chargedZ
  have h2 : (1 - v) * boxZ N β t a b c * boxZ N β t a b c ≤ neutralZ N β t a b c * boxZ N β t a b c := by nlinarith
  have := le_of_mul_le_mul_right h2 hZ
  linarith

end RH.ColourClimb

end
