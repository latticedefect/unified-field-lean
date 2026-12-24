import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.ToCartesian

/-!
# The Myers–Perry metric solves the vacuum equations, for any number of spins

`mpMetric_isVacuum`: for every `n`, every mass parameter `μ`, all spins `a : Fin n → ℝ` and every chart of the directions, the
Ricci tensor of `mpMetric μ a c` vanishes on `mpDomain μ a c`. There the metric is `C²`, symmetric, nondegenerate and Lorentzian
(`mpMetric_isMetricOn`, `mpMetric_isLorentzianAt`).

On the proof path: the holes of the record, Kerr (`n = 1`) and the eight-dimensional cell (`n = 3`) among them, are solutions of
Einstein's vacuum equations and not only closed formulas.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Matrix Topology
open Matrix RH.QueensKerr Real RH.GravityLaw.Covariance

variable {n : ℕ}

theorem quad_ksMetric {N : ℕ} (ε : Fin N → ℝ) (H : Coord N → ℝ) (k : Fin N → Coord N → ℝ) (q v : Coord N) :
    quad (ksMetric ε H k) q v = ∑ i, ε i * v i ^ 2 + H q * (∑ i, k i q * v i) ^ 2 := by
  have e : ksMetric ε H k q = diagonal ε + H q • vecMulVec (fun i => k i q) (fun i => k i q) := by
    ext i j
    simp only [ksMetric, pert, of_apply, Matrix.add_apply, diagonal_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    ring
  rw [quad, e, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, quad_vecMulVec, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A Kerr–Schild metric is Lorentzian when `diag ε` is. -/
theorem isLorentzianAt_ksMetric {N : ℕ} {ε : Fin N → ℝ} {H : Coord N → ℝ} {k : Fin N → Coord N → ℝ} {q : Coord N} (o : Fin N)
    (hε : ∀ i, ε i = if i = o then -1 else 1) (hn : ∑ a, ε a * (k a q * k a q) = 0) : IsLorentzianAt (ksMetric ε H k) q := by
  have sy : (ksMetric ε H k q).IsSymm := by
    ext i j
    simp only [ksMetric, pert, transpose_apply, of_apply]
    split_ifs with h1 h2 h2
    · subst h1; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  have sq : ∀ a, ε a * ε a = 1 := fun a => by rw [hε]; split_ifs <;> norm_num
  -- the change of frame `1 − (H/2) k♯ kᵀ`
  set P : Matrix (Fin N) (Fin N) ℝ := of fun i j => (if i = j then 1 else 0) - H q / 2 * (ε i * k i q) * k j q with hP
  have g1 : ∀ i j, (ksMetric ε H k q * P) i j = (if i = j then ε i else 0) + H q / 2 * (k i q * k j q) := by
    intro i j
    have e : ∀ b, ksMetric ε H k q i b * P b j = (if i = b then ε i * (if b = j then 1 else 0) - ε i * (H q / 2 * (ε b * k b q) * k j q) else 0)
        + (if b = j then H q * k i q * k b q else 0) - H q ^ 2 / 2 * k i q * k j q * (ε b * (k b q * k b q)) := by
      intro b; simp only [ksMetric, pert, hP, of_apply]; split_ifs <;> ring
    rw [mul_apply]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.mul_sum, hn]
    split_ifs with h
    · linear_combination (-(H q / 2 * k i q * k j q)) * sq i
    · linear_combination (-(H q / 2 * k i q * k j q)) * sq i
  have g2 : Pᵀ * ksMetric ε H k q * P = diagonal ε := by
    ext i j
    rw [Matrix.mul_assoc, mul_apply]
    have e : ∀ b, Pᵀ i b * (ksMetric ε H k q * P) b j = (if b = i then (if b = j then ε b else 0) + H q / 2 * (k b q * k j q) else 0)
        - (if b = j then H q / 2 * (ε b * ε b) * k b q * k i q else 0) - H q ^ 2 / 4 * k i q * k j q * (ε b * (k b q * k b q)) := by
      intro b; rw [g1]; simp only [hP, transpose_apply, of_apply]; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, hn, diagonal_apply]
    rw [sq j]; ring
  refine ⟨sy, P, o, ?_, by rw [g2]; congr 1; funext i; exact hε i⟩
  have h1 := congrArg det g2
  rw [det_mul, det_mul, det_transpose, det_diagonal] at h1
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, mul_zero] at h1
  refine absurd h1.symm (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  intro h; have := sq i; rw [h] at this; norm_num at this

/-- **Near every point of its domain the Myers–Perry metric is a Kerr–Schild vacuum metric in other coordinates.** -/
theorem mpMetric_local (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p₀ : Coord (2 + (n + n))} (hp₀ : p₀ ∈ mpDomain μ a c) :
    ∃ (X : RotData (2 + (n + n))) (φ : Coord (2 + (n + n)) → Coord (2 + (n + n))) (U : Set (Coord (2 + (n + n)))),
      p₀ ∈ U ∧ IsLocalChange φ U X.V ∧ ∀ p ∈ U, mpMetric μ a c p = pullback φ (ksMetric X.eps (X.H μ) X.k) p := by
  obtain ⟨hW, hr0, hΔ0, hm0⟩ := hp₀
  -- a ball around the radius where the functions of the change of coordinates are smooth
  have cH : ContDiff ℝ 2 (horizonFn μ a) := (contDiff_Pi a 2).sub (contDiff_const.mul contDiff_id)
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ s ∈ Metric.ball (p₀ (iR n)) δ, s ≠ 0 ∧ horizonFn μ a s ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝 (p₀ (iR n)), s ≠ 0 ∧ horizonFn μ a s ≠ 0 :=
      (continuousAt_id.eventually_ne hr0).and (cH.continuous.continuousAt.eventually_ne hΔ0)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨δ, hδ, h2⟩
  set s : ℝ → ℝ := fun r => μ * r / horizonFn μ a r with hs
  have cs : ∀ r ∈ Metric.ball (p₀ (iR n)) δ, ContDiffAt ℝ 2 s r := fun r hr =>
    (contDiff_const.mul contDiff_id).contDiffAt.div cH.contDiffAt (hball r hr).2
  obtain ⟨f, hf⟩ := exists_primitive cs
  have ch : ∀ j, ∀ r ∈ Metric.ball (p₀ (iR n)) δ, ContDiffAt ℝ 2 (fun r => -(a j * (1 + s r)) / (r ^ 2 + a j ^ 2)) r := fun j r hr =>
    ((contDiffAt_const.mul (contDiffAt_const.add (cs r hr))).neg).div ((contDiffAt_id.pow 2).add contDiffAt_const)
      (quadPos (hball r hr).1 (a j)).ne'
  choose h hh using fun j => exists_primitive (ch j)
  set φ := mpMap a c f h with hφ
  set U₀ : Set (Coord (2 + (n + n))) := {p | p (iR n) ∈ Metric.ball (p₀ (iR n)) δ ∧ lat p ∈ c.W ∧ ∀ j, c.m j (lat p) ≠ 0} with hU₀
  have clat : Continuous (lat : Coord (2 + (n + n)) → Coord n) := continuous_pi fun j => continuous_apply (iY j)
  have oU₀ : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨h1, h2, h3⟩
    have e1 : ∀ᶠ q in 𝓝 p, q (iR n) ∈ Metric.ball (p₀ (iR n)) δ := (continuous_apply (iR n)).continuousAt (Metric.isOpen_ball.mem_nhds h1)
    have e2 : ∀ᶠ q in 𝓝 p, lat q ∈ c.W := clat.continuousAt (c.isOpen.mem_nhds h2)
    have e3 : ∀ᶠ q in 𝓝 p, ∀ j, c.m j (lat q) ≠ 0 := Filter.eventually_all.2 fun j =>
      ((c.smooth_m j _ h2).continuousAt.comp clat.continuousAt).eventually_ne (h3 j)
    filter_upwards [e1, e2, e3] with q h1 h2 h3 using ⟨h1, h2, h3⟩
  have p₀U : p₀ ∈ U₀ := ⟨Metric.mem_ball_self hδ, hW, hm0⟩
  have sφ : ∀ p ∈ U₀, ContDiffAt ℝ 3 φ p := fun p hp =>
    mpMap_smooth a c hp.2.1 (hf _ hp.1).2 fun j => (hh j _ hp.1).2
  have inj : ∀ p ∈ U₀, ∀ v, jacobian φ p *ᵥ v = 0 → v = 0 := fun p hp v hv =>
    mpMap_inj a c hp.2.1 (hball _ hp.1).1 hp.2.2 (hf _ hp.1).2 (fun j => (hh j _ hp.1).2) (hf _ hp.1).1 (fun j => (hh j _ hp.1).1) hv
  have detJ : ∀ p ∈ U₀, (jacobian φ p).det ≠ 0 := fun p hp h0 => by
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv (inj p hp v h1)
  have eqv : ∀ p ∈ U₀, ∃ A : Coord (2 + (n + n)) ≃L[ℝ] Coord (2 + (n + n)), HasFDerivAt φ (A : Coord (2 + (n + n)) →L[ℝ] Coord (2 + (n + n))) p := by
    intro p hp
    have hd := ((sφ p hp).differentiableAt (by norm_num)).hasFDerivAt
    have hi : Function.Injective (fderiv ℝ φ p : Coord (2 + (n + n)) →ₗ[ℝ] Coord (2 + (n + n))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => inj p hp v ?_
      have e : jacobian φ p *ᵥ v = fderiv ℝ φ p v := by
        rw [fderiv_vec]
        funext i
        simp only [fderiv_single φ hd.differentiableAt, coordPartial, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]; exact hv
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, hd.congr_fderiv (by ext1 v; rfl)⟩
  obtain ⟨A₀, hA₀⟩ := eqv p₀ p₀U
  set e := ((sφ p₀ p₀U).toOpenPartialHomeomorph φ hA₀ (by norm_num)).restrOpen U₀ oU₀ with he
  have eφ : ∀ p, e p = φ p := fun _ => rfl
  have src : ∀ p ∈ e.source, p ∈ U₀ := fun p hp => hp.2
  have p₀e : p₀ ∈ e.source := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hA₀ (by norm_num), p₀U⟩
  have inU : ∀ q ∈ e.target, e.symm q ∈ U₀ := fun q hq => src _ (e.map_target hq)
  have sinv : ∀ q ∈ e.target, ContDiffAt ℝ 3 e.symm q := fun q hq => by
    obtain ⟨A, hA⟩ := eqv _ (inU q hq)
    exact e.contDiffAt_symm hq hA (sφ _ (inU q hq))
  have right : ∀ q ∈ e.target, φ (e.symm q) = q := fun q hq => e.right_inv hq
  have rne : ∀ q ∈ e.target, e.symm q (iR n) ≠ 0 := fun q hq => (hball _ (inU q hq).1).1
  let X : RotData (2 + (n + n)) :=
    { o := iT n
      J := spinJ a
      V := e.target
      r := fun q => e.symm q (iR n)
      K := fun i q => mpDir c h (e.symm q) i
      P := fun q => spinP a (e.symm q (iR n))
      ψ := psi a
      isOpen := e.open_target
      r_ne := rne
      smooth_r := fun q hq => (smooth_coord (iR n) (e.symm q)).comp q (sinv q hq)
      smooth_K := fun i q hq => (mpDir_smooth c (inU q hq).2.1 (fun j => (hh j _ (inU q hq).1).2) i).comp q (sinv q hq)
      K_o := fun q _ => by simp [mpDir]
      unit := fun q hq => mpDir_unit c h (inU q hq).2.1
      rel := fun q hq i => by
        have h1 := mp_rel a c f h (e.symm q) i
        rw [show mpMap a c f h (e.symm q) = q from right q hq] at h1
        exact h1
      P_inv := fun q hq => spinP_inv a (rne q hq)
      P_o := fun q _ i => spinP_o a i
      h1 := fun q hq => spinP_h1 a (rne q hq)
      h2 := fun q hq => spinP_h2 a (rne q hq)
      smooth_ψ := fun q hq => psi_smooth a (rne q hq)
      deriv_ψ := fun q hq => deriv_psi a (rne q hq) }
  refine ⟨X, φ, e.source, p₀e, ⟨e.open_source, e.open_target, fun p hp => e.map_source hp, fun p hp => sφ p (src p hp),
    fun p hp => detJ p (src p hp)⟩, fun p hp => ?_⟩
  -- the pulled-back form at `p`
  have hpU := src p hp
  have hq : φ p ∈ X.V := e.map_source hp
  have back : e.symm (φ p) = p := e.left_inv hp
  have hr := (hball _ hpU.1).1
  have sy : (ksMetric X.eps (X.H μ) X.k (φ p)).IsSymm :=
    (isLorentzianAt_ksMetric X.o (fun _ => rfl) ((RotData.isKS (X := X) μ).null _ hq)).1
  refine eq_of_quad (mpMetric_symm μ a c p) ?_ fun v => ?_
  · unfold pullback Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, sy, Matrix.mul_assoc]
  change quad (mpMetric μ a c) p v = quad (pullback φ (ksMetric X.eps (X.H μ) X.k)) p v
  have hX_r : X.r (φ p) = p (iR n) := by change e.symm (φ p) (iR n) = _; rw [back]
  have hX_K : ∀ i, X.K i (φ p) = mpDir c h p i := fun i => by change mpDir c h (e.symm (φ p)) i = _; rw [back]
  have hX_P : X.P (φ p) = spinP a (p (iR n)) := by change spinP a (e.symm (φ p) (iR n)) = _; rw [back]
  have hP := fun j => (quadPos hr (a j)).ne'
  have hu := c.unit _ hpU.2.1
  have hF := (mpF_pos (a := a) hr hu).ne'
  -- the value of `H`
  have hs1 : (X.pt hq).s = mpF a (p (iR n)) (fun i => c.m i (lat p)) / p (iR n) := by
    have e0 : (X.pt hq).s = mpDir c h p ⬝ᵥ (spinP a (p (iR n)) *ᵥ mpDir c h p) := by
      change (fun i => X.K i (φ p)) ⬝ᵥ (X.P (φ p) *ᵥ fun i => X.K i (φ p)) = _
      rw [hX_P, funext hX_K]
    rw [e0, spinP, blk_mulVec, dotProduct, sumD]
    simp only [mpDir, vec_T, vec_R, vec_Y, vec_F]
    have eF : mpF a (p (iR n)) (fun i => c.m i (lat p)) / p (iR n) =
        ∑ j, (c.m j (lat p) ^ 2 - a j ^ 2 * c.m j (lat p) ^ 2 / (p (iR n) ^ 2 + a j ^ 2)) / p (iR n) + c.α (lat p) ^ 2 / p (iR n) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← add_div, mpF]; congr 1; linear_combination -hu
    rw [← Finset.sum_add_distrib, eF]
    have : ∀ j, c.m j (lat p) * cos (p (iF j) + h j (p (iR n))) * (p (iR n) / (p (iR n) ^ 2 + a j ^ 2) * (c.m j (lat p) * cos (p (iF j) + h j (p (iR n)))) +
        -a j / (p (iR n) ^ 2 + a j ^ 2) * (c.m j (lat p) * sin (p (iF j) + h j (p (iR n))))) +
        c.m j (lat p) * sin (p (iF j) + h j (p (iR n))) * (a j / (p (iR n) ^ 2 + a j ^ 2) * (c.m j (lat p) * cos (p (iF j) + h j (p (iR n)))) +
        p (iR n) / (p (iR n) ^ 2 + a j ^ 2) * (c.m j (lat p) * sin (p (iF j) + h j (p (iR n))))) =
        (c.m j (lat p) ^ 2 - a j ^ 2 * c.m j (lat p) ^ 2 / (p (iR n) ^ 2 + a j ^ 2)) / p (iR n) := fun j => by
      have := hP j
      field_simp
      linear_combination (c.m j (lat p) ^ 2 * p (iR n) ^ 2) * sin_sq_add_cos_sq (p (iF j) + h j (p (iR n)))
    simp only [this]; ring
  have hH : X.H μ (φ p) = μ * p (iR n) / ((∏ i, (p (iR n) ^ 2 + a i ^ 2)) * mpF a (p (iR n)) fun i => c.m i (lat p)) := by
    rw [RotData.H_eq μ hq, hs1, hX_r]
    change μ * (∏ i, (p (iR n) ^ 2 + a i ^ 2))⁻¹ / _ = _
    have := prod_ne a hr
    field_simp
  rw [quad_pullback, quad_ksMetric, hH, hφ, mpMap_jac a c hpU.2.1 (hf _ hpU.1).2 (fun j => (hh j _ hpU.1).2) (hf _ hpU.1).1
    (fun j => (hh j _ hpU.1).1), quad_mpMetric, sumD, sumD,
    ← form_identity hr (hball _ hpU.1).2 hu (chart_tangent c hpU.2.1 (lat v)) (s := s (p (iR n))) rfl
      (h' := fun j => -(a j * (1 + s (p (iR n)))) / (p (iR n) ^ 2 + a j ^ 2)) (fun _ => rfl)]
  have k1 : ∀ i, X.k i (mpMap a c f h p) = mpDir c h p i + if i = iT n then 1 else 0 := fun i => by
    rw [RotData.k, show mpMap a c f h p = φ p from rfl, hX_K]; rfl
  have ep : ∀ i, X.eps i = if i = iT n then -1 else 1 := fun _ => rfl
  simp only [k1, ep, vec_T, vec_R, vec_Y, vec_F, mpDir, if_true, iR_ne_iT, iY_ne_iT, iF_ne_iT, if_false]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have s1 : ∀ x : ℝ, ∀ A B : ℝ, 1 * (cos x * A - sin x * B) ^ 2 + 1 * (sin x * A + cos x * B) ^ 2 = A ^ 2 + B ^ 2 := fun x A B => by
    linear_combination (A ^ 2 + B ^ 2) * sin_sq_add_cos_sq x
  have s2 : ∀ x m A B : ℝ, (m * cos x + 0) * (cos x * A - sin x * B) + (m * sin x + 0) * (sin x * A + cos x * B) = m * A := fun x m A B => by
    linear_combination (m * A) * sin_sq_add_cos_sq x
  simp only [s1, s2]
  ring

/-- **The Myers–Perry metric is a metric on its domain**: `C²`, symmetric, nondegenerate. -/
theorem mpMetric_isMetricAt (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p : Coord (2 + (n + n))} (hp : p ∈ mpDomain μ a c) :
    SmoothM 2 (mpMetric μ a c) p ∧ (mpMetric μ a c p).IsSymm ∧ (mpMetric μ a c p).det ≠ 0 := by
  obtain ⟨X, φ, U, hpU, hφ, heq⟩ := mpMetric_local μ a c hp
  have hKS := RotData.isKS (X := X) μ
  have hg : IsMetricOn (ksMetric X.eps (X.H μ) X.k) X.V :=
    ⟨fun q hq i j => contDiffAt_const.add (hKS.smooth_pert hq i j),
      fun q hq => (isLorentzianAt_ksMetric X.o (fun _ => rfl) (hKS.null _ hq)).1, fun q hq => det_ks_ne_zero hKS.sq (hKS.null q hq)⟩
  have hm := hg.pullback hφ
  refine ⟨fun i j => (hm.smooth p hpU i j).congr_of_eventuallyEq ?_, mpMetric_symm μ a c p, by rw [heq p hpU]; exact hm.nondeg p hpU⟩
  filter_upwards [hφ.isOpen_source.mem_nhds hpU] with q hq
  rw [heq q hq]

theorem mpMetric_isMetricOn (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) : IsMetricOn (mpMetric μ a c) (mpDomain μ a c) :=
  ⟨fun _ hp => (mpMetric_isMetricAt μ a c hp).1, fun p _ => mpMetric_symm μ a c p, fun _ hp => (mpMetric_isMetricAt μ a c hp).2.2⟩

/-- **The Myers–Perry metric has one time direction** at every point of its domain. -/
theorem mpMetric_isLorentzianAt (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p : Coord (2 + (n + n))} (hp : p ∈ mpDomain μ a c) :
    IsLorentzianAt (mpMetric μ a c) p := by
  obtain ⟨X, φ, U, hpU, hφ, heq⟩ := mpMetric_local μ a c hp
  have h1 := (isLorentzianAt_pullback_iff (g := ksMetric X.eps (X.H μ) X.k) hφ hpU).2
    (isLorentzianAt_ksMetric X.o (fun _ => rfl) ((RotData.isKS (X := X) μ).null _ (hφ.mapsTo hpU)))
  unfold IsLorentzianAt at h1 ⊢
  rw [heq p hpU]; exact h1

/-- **The Myers–Perry metric solves Einstein's vacuum equations**: in `2n + 2` dimensions, for every `n`, every mass parameter and all
spins, in every chart of the directions. -/
theorem mpMetric_isVacuum (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) : IsVacuum (mpMetric μ a c) (mpDomain μ a c) := by
  intro p hp i j
  obtain ⟨X, φ, U, hpU, hφ, heq⟩ := mpMetric_local μ a c hp
  have hKS := RotData.isKS (X := X) μ
  have hg : IsMetricOn (ksMetric X.eps (X.H μ) X.k) X.V :=
    ⟨fun q hq i j => contDiffAt_const.add (hKS.smooth_pert hq i j),
      fun q hq => (isLorentzianAt_ksMetric X.o (fun _ => rfl) (hKS.null _ hq)).1, fun q hq => det_ks_ne_zero hKS.sq (hKS.null q hq)⟩
  have hv : IsVacuum (pullback φ (ksMetric X.eps (X.H μ) X.k)) U :=
    (isVacuum_pullback_iff hφ hg).2 fun q hq => RotData.isVacuum μ q (hφ.mapsTo.image_subset hq)
  exact ((Calculus.isVacuum_congr hφ.isOpen_source heq).2 hv) p hpU i j

end RH.GravityLaw.MyersPerryVacuum
