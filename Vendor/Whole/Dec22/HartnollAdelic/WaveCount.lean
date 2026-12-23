import Vendor.Whole.Dec22.HartnollAdelic.WaveCoeff

/-!
# Hartnoll–Yang's table carries infinitely many odd Hecke waves

* `mem_tile_of_cen`: the kernel ball at `¼ + t + 2i`, `|t| ≤ 1/25`, lies in the tile.
* `bump_sum_eq_zero`: the kernels at `¼ + t_k + 2i`, `t_k = (1 − 2⁻ᵏ)/25`, are linearly independent functions.
* `sum_psi_cen`: for `f = ∑ gᵢ hᵢ` on the tile, `∑ⱼ ḡⱼ psi f(cⱼ) = ∫ |∑ gᵢ hᵢ|²`.
* `Pop_bump_linearIndependent`: their images under the squared smoothing operator are linearly independent.
* `eigenvalues_infinite`: so the squared smoothing operator has infinitely many nonzero eigenvalues (the spectral theorem
  for compact symmetric operators).
* `heckeWave_of_eigenvalue`: each such eigenspace holds an odd Hecke wave whose class on the tile lies in it.
* `exists_heckeWave_seq`: there is a sequence of odd Hecke waves, pairwise orthogonal on the tile.

On the proof path: Hartnoll–Yang's primon gas averages over the spectrum of the table; these theorems show that spectrum
is infinite, with infinitely many independent odd Hecke waves.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Filter

open scoped ENNReal ComplexConjugate MatrixGroups

/-! ## 1. Kernels at shifted centres -/

/-- The point `¼ + t + 2i`. -/
noncomputable def cen (t : ℝ) : ℍ := ⟨((1 / 4 + t : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I, mem_upper two_pos⟩

/-- The kernel ball at `¼ + t + 2i` lies in the tile when `|t| ≤ 1/25`. -/
theorem mem_tile_of_cen {t : ℝ} (ht : |t| ≤ 1 / 25) {w : ℍ} (h : uu (cen t) w < 1 / 100) : w ∈ tile := by
  have hb := w.im_pos
  have e : uu (cen t) w = ((1 / 4 + t - w.re) ^ 2 + (2 - w.im) ^ 2) / (2 * w.im) := uu_xy (1 / 4 + t) 2 w
  rw [e, div_lt_iff₀ (by positivity)] at h
  have h1 : (1 / 4 + t - w.re) ^ 2 < (21 / 100) ^ 2 := by nlinarith [sq_nonneg (w.im - 201 / 100)]
  have h2 : 1 < w.im := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (1 / 4 + t - w.re)]
  have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq h1 (by norm_num))
  have h5 := abs_le.1 ht
  refine ⟨by linarith [h4.2], by linarith [h4.1], ?_⟩
  rw [Complex.normSq_apply]
  show 1 < w.re * w.re + w.im * w.im
  nlinarith [sq_nonneg w.re]

/-- The kernel at `¼ + t + 2i`. -/
noncomputable def bump (t : ℝ) (w : ℍ) : ℂ := ((hb (uu (cen t) w) : ℝ) : ℂ)

theorem bump_continuous (t : ℝ) : Continuous (bump t) :=
  Complex.continuous_ofReal.comp (hb_cut.1.comp (continuous_uu.comp (continuous_const.prodMk continuous_id)))

theorem bump_zero_of_not_tile {t : ℝ} (ht : |t| ≤ 1 / 25) {w : ℍ} (hw : w ∉ tile) : bump t w = 0 := by
  have : hb (uu (cen t) w) = 0 := hb_cut.2 _ (not_lt.1 fun h => hw (mem_tile_of_cen ht h))
  simp [bump, this]

theorem uu_cen (t t' : ℝ) : uu (cen t) (cen t') = (t - t') ^ 2 / 4 := by
  have e := uu_xy (1 / 4 + t) 2 (cen t')
  have hre : (cen t').re = 1 / 4 + t' := by simp [cen, UpperHalfPlane.re]
  have him : (cen t').im = 2 := by simp [cen, UpperHalfPlane.im]
  rw [hre, him] at e
  rw [show uu (cen t) (cen t') = uu (((1 / 4 + t : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) (cen t') from rfl, e]
  ring

theorem dist_cen_le {t : ℝ} (ht : |t| ≤ 1 / 25) : dist (cen t) (cen 0) ≤ 1 := by
  refine dist_le_of_uu ?_
  rw [uu_cen, sub_zero]
  have := sq_abs t
  nlinarith [abs_nonneg t]

/-- All the kernels with `|t| ≤ 1/25` vanish off the ball of radius `3` about `¼ + 2i`. -/
theorem bump_far {t : ℝ} (ht : |t| ≤ 1 / 25) {w : ℍ} (hw : w ∉ Metric.closedBall (cen 0) 3) : bump t w = 0 := by
  rw [Metric.mem_closedBall, not_le] at hw
  have h1 := dist_cen_le ht
  have h2 := dist_triangle w (cen t) (cen 0)
  have : hb (uu (cen t) w) = 0 := hb_cut.zero_of_dist (by rw [dist_comm]; linarith)
  simp [bump, this]

theorem memLp_bump (t : ℝ) : MemLp (bump t) 2 ((volume : Measure ℍ).restrict tile) := by
  have hs : HasCompactSupport (bump t) := HasCompactSupport.intro (isCompact_closedBall (cen t) 2) fun w hw => by
    have : hb (uu (cen t) w) = 0 := kernel_support hb_cut (by rw [dist_self]; exact one_pos) hw
    simp [bump, this]
  exact ((bump_continuous t).memLp_of_hasCompactSupport hs).restrict tile

/-- The kernel at `¼ + t + 2i` as a vector of `L²` of the tile. -/
noncomputable def bv (t : ℝ) : H := (memLp_bump t).toLp _

/-- The shifts `t_k = (1 − 2⁻ᵏ)/25`. -/
noncomputable def sh (k : ℕ) : ℝ := 1 / 25 * (1 - (1 / 2) ^ k)

theorem abs_sh_le (k : ℕ) : |sh k| ≤ 1 / 25 := by
  have h0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have h1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_le]
  unfold sh
  constructor <;> nlinarith

/-! ## 2. The kernels are linearly independent -/

/-- The test point for the `a`-th kernel: inside its ball, outside the balls of the earlier ones. -/
noncomputable def pt (a : ℕ) : ℍ := cen (sh a + 1 / 5 - 1 / 50 * (1 / 2) ^ a)

theorem bump_pt_self (a : ℕ) : bump (sh a) (pt a) ≠ 0 := by
  have hq0 : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hq1 : ((1 : ℝ) / 2) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h : uu (cen (sh a)) (pt a) < 1 / 100 := by
    rw [pt, uu_cen]
    nlinarith
  simp only [bump, ne_eq, Complex.ofReal_eq_zero]
  exact (hb_pos h).ne'

theorem bump_pt_lt {i a : ℕ} (hia : i < a) : bump (sh i) (pt a) = 0 := by
  have hq0 : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hr : 2 * ((1 : ℝ) / 2) ^ a ≤ (1 / 2) ^ i := by
    have h1 : ((1 : ℝ) / 2) ^ a ≤ (1 / 2) ^ (i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hia
    rw [pow_succ] at h1
    linarith
  have hD : sh i - (sh a + 1 / 5 - 1 / 50 * (1 / 2) ^ a) < -(1 / 5) := by
    unfold sh
    nlinarith
  have h : 1 / 100 ≤ uu (cen (sh i)) (pt a) := by
    rw [pt, uu_cen]
    nlinarith
  simp [bump, hb_cut.2 _ h]

/-- **The kernels at `¼ + t_k + 2i` are linearly independent**: the `a`-th one is the only one alive at `pt a` among the
first `a + 1`. -/
theorem bump_sum_eq_zero (s : Finset ℕ) (g : ℕ → ℂ) (hg : ∀ w : ℍ, ∑ i ∈ s, g i * bump (sh i) w = 0) :
    ∀ i ∈ s, g i = 0 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => intro i hi; simp at hi
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hpt := hg (pt a)
    rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun j hj => by rw [bump_pt_lt (hlt j hj), mul_zero]),
      add_zero] at hpt
    have hga : g a = 0 := (mul_eq_zero.1 hpt).resolve_right (bump_pt_self a)
    have hg' : ∀ w : ℍ, ∑ i ∈ s, g i * bump (sh i) w = 0 := fun w => by
      have := hg w
      rwa [Finset.sum_insert ha, hga, zero_mul, zero_add] at this
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hga
    · exact ih hg' i hi

/-! ## 3. Their images under the smoothing are linearly independent -/

/-- **The pairing at the centres**: if `f = ∑ gᵢ hᵢ` on the tile, then `∑ⱼ ḡⱼ psi f(cⱼ) = ∫ |∑ gᵢ hᵢ|²`. -/
theorem sum_psi_cen (f : H) (s : Finset ℕ) (g : ℕ → ℂ)
    (hf : (f : ℍ → ℂ) =ᵐ[volume.restrict tile] fun w => ∑ i ∈ s, g i * bump (sh i) w) :
    ∑ j ∈ s, conj (g j) * psi f (cen (sh j)) = ((∫ w : ℍ, ‖∑ i ∈ s, g i * bump (sh i) w‖ ^ 2 : ℝ) : ℂ) := by
  have e1 : ∀ j, psi f (cen (sh j)) = ∫ w : ℍ, E f w * bump (sh j) w := fun j => rfl
  have hint : ∀ j, Integrable (fun w : ℍ => E f w * bump (sh j) w) := fun j =>
    good_Phi0.integrable (locInt_E f) (coe_mem_upper (cen (sh j)))
  simp_rw [e1, ← integral_const_mul]
  rw [← integral_finsetSum s (fun j _ => (hint j).const_mul _), ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  have h6 := (ae_restrict_iff' measurableSet_tile).1 hf
  filter_upwards [h6] with w hw
  by_cases ht : w ∈ tile
  · rw [E_tile f ht, hw ht]
    set F := ∑ i ∈ s, g i * bump (sh i) w with hF
    have hc : conj F = ∑ j ∈ s, conj (g j) * bump (sh j) w := by
      simp only [hF, map_sum, map_mul, bump, Complex.conj_ofReal]
    calc ∑ j ∈ s, conj (g j) * (F * bump (sh j) w) = F * conj F := by
          rw [hc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · have h0 : ∀ i, bump (sh i) w = 0 := fun i => bump_zero_of_not_tile (abs_sh_le i) ht
    simp [h0]

/-- `ker P = ker K` for the squared smoothing operator. -/
theorem Kop_eq_zero_of_Pop {f : H} (h : Pop f = 0) : Kop f = 0 := by
  have h1 : inner ℂ (Kop f) (Kop f) = 0 := by
    rw [Kop_symm]
    show inner ℂ f (Pop f) = 0
    rw [h]
    simp
  exact inner_self_eq_zero.1 h1

/-- If the smoothing kills `f`, then `psi f` vanishes everywhere. -/
theorem psi_eq_zero_of_Kop {f : H} (h0 : Kop f = 0) (z : ℍ) : psi f z = 0 := by
  have h1 : (fun z : ℍ => psi f z) = fun _ => 0 := by
    refine eq_of_ae (psi_continuous _) continuous_const ?_
    have h2 := E_Kop f
    rw [h0] at h2
    have h3 : E (0 : H) =ᵐ[volume] fun _ => 0 :=
      E_ae (fun g z => by rw [mul_zero]) (Lp.coeFn_zero ℂ 2 _)
    exact h2.symm.trans h3
  exact congrFun h1 z

/-- **The smoothed kernels are linearly independent**: the vectors `P h_k`, `h_k` the kernel at `¼ + t_k + 2i` on the tile,
are linearly independent in `L²` of the tile. -/
theorem Pop_bump_linearIndependent : LinearIndependent ℂ (fun k : ℕ => Pop (bv (sh k))) := by
  rw [linearIndependent_iff']
  intro s g hg
  set f : H := ∑ i ∈ s, g i • bv (sh i) with hfdef
  have hPf : Pop f = 0 := by
    rw [hfdef, map_sum]
    simpa only [map_smul] using hg
  have hpsi := psi_eq_zero_of_Kop (Kop_eq_zero_of_Pop hPf)
  have hfF : (f : ℍ → ℂ) =ᵐ[volume.restrict tile] fun w => ∑ i ∈ s, g i * bump (sh i) w := by
    have hall : ∀ᵐ w ∂(volume.restrict tile), ∀ i : ℕ, (g i • bv (sh i) : H) w = g i * bump (sh i) w := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [Lp.coeFn_smul (g i) (bv (sh i)), (memLp_bump (sh i)).coeFn_toLp] with w h1 h2
      rw [h1, Pi.smul_apply, bv, h2, smul_eq_mul]
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => g i • bv (sh i)), hall] with w h1 h2
    rw [hfdef, h1]
    exact Finset.sum_congr rfl fun i _ => h2 i
  have hsum := sum_psi_cen f s g hfF
  rw [Finset.sum_eq_zero (fun j _ => by rw [hpsi, mul_zero])] at hsum
  set F : ℍ → ℂ := fun w => ∑ i ∈ s, g i * bump (sh i) w with hF
  have hFc : Continuous F := continuous_finsetSum _ fun i _ => continuous_const.mul (bump_continuous _)
  have hzero : ∀ w, F w = 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx⟩ := hc
    have hs : HasCompactSupport fun w => ‖F w‖ ^ 2 :=
      HasCompactSupport.intro (isCompact_closedBall (cen 0) 3) fun w hw => by
        have : F w = 0 := Finset.sum_eq_zero fun i _ => by rw [bump_far (abs_sh_le i) hw, mul_zero]
        simp [this]
    have hpos : 0 < ∫ w : ℍ, ‖F w‖ ^ 2 :=
      (hFc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun w => by positivity) (x := x)
        (by positivity)
    exact hpos.ne' (by exact_mod_cast hsum.symm)
  exact bump_sum_eq_zero s g hzero

/-! ## 4. Infinitely many eigenvalues -/

/-- **The squared smoothing operator has infinitely many nonzero eigenvalues.** Were there finitely many, the spectral
theorem for compact symmetric operators would put its range inside the sum of their eigenspaces, which is
finite-dimensional, against `Pop_bump_linearIndependent`. -/
theorem eigenvalues_infinite :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue (Pop : Module.End ℂ H) μ}.Infinite := by
  intro hfin
  set S := {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue (Pop : Module.End ℂ H) μ} with hS
  have : Finite S := hfin.to_subtype
  have hfd : ∀ μ : S, FiniteDimensional ℂ (Module.End.eigenspace (Pop : Module.End ℂ H) (μ : ℂ)) :=
    fun μ => ContinuousLinearMap.finite_dimensional_eigenspace Pop_compact μ μ.2.1
  set V : Submodule ℂ H := ⨆ μ : S, Module.End.eigenspace (Pop : Module.End ℂ H) (μ : ℂ) with hV
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_iSup _
  have hVc : IsClosed (V : Set H) := V.closed_of_finiteDimensional
  set S' : Submodule ℂ H := V.comap (Pop : H →ₗ[ℂ] H) with hS'
  have hS'c : IsClosed (S' : Set H) := hVc.preimage Pop.continuous
  have hle : (⨆ ν, Module.End.eigenspace (Pop : Module.End ℂ H) ν) ≤ S' := by
    refine iSup_le fun ν v hv => ?_
    have hPv : Pop v = ν • v := Module.End.mem_eigenspace_iff.1 hv
    show Pop v ∈ V
    by_cases hν : ν = 0
    · rw [hPv, hν, zero_smul]; exact V.zero_mem
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]; exact V.zero_mem
    have hev : Module.End.HasEigenvalue (Pop : Module.End ℂ H) ν :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩
    rw [hPv]
    exact V.smul_mem _ (Submodule.mem_iSup_of_mem (⟨ν, hν, hev⟩ : S) hv)
  have hperp : S'ᗮ = ⊥ := by
    have h := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot Pop_compact Pop_symm
    exact eq_bot_iff.2 ((Submodule.orthogonal_le hle).trans h.le)
  have : CompleteSpace S' := hS'c.completeSpace_coe
  have htop : S' = ⊤ := Submodule.orthogonal_eq_bot_iff.1 hperp
  have hmem : ∀ k : ℕ, Pop (bv (sh k)) ∈ V := fun k => by
    have : bv (sh k) ∈ S' := htop ▸ Submodule.mem_top
    exact this
  have hli : LinearIndependent ℂ (fun k : ℕ => (⟨Pop (bv (sh k)), hmem k⟩ : V)) :=
    LinearIndependent.of_comp V.subtype Pop_bump_linearIndependent
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-! ## 5. A wave in each eigenspace -/

/-- **A Hecke eigenfunction in a given eigenspace**: for a nonzero eigenvalue `μ` of the squared smoothing operator, a
vector `v` of its eigenspace and `g` with `v = psi g` on the tile, `psi g` an eigenfunction of the Laplacian and of every
Hecke operator. -/
theorem hecke_eigen_of_eigenvalue {μ : ℂ} (hμ : Module.End.HasEigenvalue (Pop : Module.End ℂ H) μ) (hμ0 : μ ≠ 0) :
    ∃ (g v : H) (ν : ℂ) (lam : ℕ → ℂ), v ∈ Module.End.eigenspace (Pop : Module.End ℂ H) μ ∧
    (v : ℍ → ℂ) =ᵐ[volume.restrict tile] (fun z => psi g z) ∧
    (∃ z ∈ tile, psi g z ≠ 0) ∧ (∀ z : ℍ, Lh (psi g) z = ν * psi g z) ∧
    ∀ (p : ℕ) [Fact p.Prime] (z : ℍ), heckeOp p (fun w : ℍ => psi g w) z = lam p * psi g z := by
  let V := Module.End.eigenspace (Pop : Module.End ℂ H) μ
  have hfd : FiniteDimensional ℂ V := ContinuousLinearMap.finite_dimensional_eigenspace Pop_compact μ hμ0
  have hnt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hμ
  have hV : ∀ v : H, v ∈ V ↔ Kop (Kop v) = μ • v := fun v => Module.End.mem_eigenspace_iff
  let T : H →ₗ[ℂ] H := μ⁻¹ • (Lop ∘ₗ (Kop : H →ₗ[ℂ] H))
  have hT : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    rw [hV] at hv ⊢
    show Kop (Kop (μ⁻¹ • Lop (Kop v))) = μ • (μ⁻¹ • Lop (Kop v))
    rw [map_smul, map_smul, Kop_Lop, Kop_Lop, hv, map_smul, map_smul, smul_comm]
  have hH : ∀ (p : {p : ℕ // p.Prime}), ∀ v ∈ V, (HopP p : H →ₗ[ℂ] H) v ∈ V := by
    intro p v hv
    have : Fact p.1.Prime := ⟨p.2⟩
    rw [hV] at hv ⊢
    show Kop (Kop (Hop p.1 v)) = μ • Hop p.1 v
    rw [Kop_Hop, Kop_Hop, hv, map_smul]
  have cTH : ∀ (p : {p : ℕ // p.Prime}) (v : H), T ((HopP p : H →ₗ[ℂ] H) v) = (HopP p : H →ₗ[ℂ] H) (T v) := by
    intro p v
    have : Fact p.1.Prime := ⟨p.2⟩
    show μ⁻¹ • Lop (Kop (Hop p.1 v)) = Hop p.1 (μ⁻¹ • Lop (Kop v))
    rw [Kop_Hop, Lop_Hop, map_smul]
  have cHH : ∀ (p q : {p : ℕ // p.Prime}) (v : H),
      (HopP p : H →ₗ[ℂ] H) ((HopP q : H →ₗ[ℂ] H) v) = (HopP q : H →ₗ[ℂ] H) ((HopP p : H →ₗ[ℂ] H) v) := by
    intro p q v
    have : Fact p.1.Prime := ⟨p.2⟩
    have : Fact q.1.Prime := ⟨q.2⟩
    exact Hop_comm p.1 q.1 v
  let B : Option {p : ℕ // p.Prime} → Module.End ℂ V
    | none => T.restrict hT
    | some p => (HopP p : H →ₗ[ℂ] H).restrict (hH p)
  have hc : ∀ i j, B i ∘ₗ B j = B j ∘ₗ B i := by
    rintro (_ | p) (_ | q)
    · rfl
    · exact restrict_comm _ _ fun v => (cTH q v)
    · exact restrict_comm _ _ fun v => (cTH p v).symm
    · exact restrict_comm _ _ fun v => cHH p q v
  obtain ⟨v, hv0, hcv⟩ := exists_common_eigenvector B hc
  have hv0' : (v : H) ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨ν, hν⟩ := hcv none
  have hLv : μ⁻¹ • Lop (Kop (v : H)) = ν • (v : H) := by
    have h := congrArg Subtype.val hν
    simp only [B, LinearMap.coe_restrict_apply, Submodule.coe_smul] at h
    exact h
  have hKv : Kop (Kop (v : H)) = μ • (v : H) := (hV v).1 v.2
  obtain ⟨-, hrep, hne, hL⟩ := eigen_of_vector hμ0 hv0' hKv hLv
  set g : H := Kop (μ⁻¹ • (v : H)) with hg
  let lam : ℕ → ℂ := fun p => if hp : p.Prime then Classical.choose (hcv (some ⟨p, hp⟩)) else 0
  have hc1 : ∀ (p : ℕ) [Fact p.Prime], Hop p (v : H) = lam p • (v : H) := by
    intro p _
    have hp : p.Prime := Fact.out
    have h := Classical.choose_spec (hcv (some ⟨p, hp⟩))
    have h2 := congrArg Subtype.val h
    simp only [B, LinearMap.coe_restrict_apply, Submodule.coe_smul] at h2
    simp only [lam, dif_pos hp]
    exact h2
  refine ⟨g, v, ν, lam, v.2, hrep, hne, hL, fun p _ z => ?_⟩
  have hEv : E (v : H) =ᵐ[volume] fun z : ℍ => psi g z := E_ae (psi_odd g) hrep
  have h1 : heckeOp p (fun w : ℍ => psi g w) =ᵐ[volume.restrict tile] fun z : ℍ => lam p * psi g z := by
    filter_upwards [ae_restrict_of_ae (heckeOp_ae p hEv), Hop_ae p (v : H), Lp.coeFn_smul (lam p) (v : H), hrep]
      with z a b d e
    rw [← a, ← b, hc1 p, d, Pi.smul_apply, e, smul_eq_mul]
  have hodd : Odd fun z : ℍ => lam p * psi g z := fun a z => by
    have h := psi_odd g a z
    simp only at h
    show lam p * psi g (a • z : ℍ) = chi a * (lam p * psi g z)
    rw [h]; ring
  have h2 := (heckeOp_odd (psi_odd g)).ae_eq hodd h1
  exact congrFun (eq_of_ae (continuous_heckeOp p (psi_continuous g)) (continuous_const.mul (psi_continuous g)) h2) z

/-- **Each nonzero eigenvalue of the squared smoothing operator carries an odd Hecke wave**, whose class in `L²` of the tile
lies in the eigenspace. -/
theorem heckeWave_of_eigenvalue {μ : ℂ} (hμ : Module.End.HasEigenvalue (Pop : Module.End ℂ H) μ) (hμ0 : μ ≠ 0) :
    ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (v : H), HeckeWave ψ s lam ∧
      v ∈ Module.End.eigenspace (Pop : Module.End ℂ H) μ ∧ (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ z := by
  obtain ⟨g, v, ν, lam, hv, hrep, hne, hL, hH⟩ := hecke_eigen_of_eigenvalue hμ hμ0
  obtain ⟨s, h⟩ := wave_of_eigen g ν hne hL
  have hprime : ∀ p : ℕ, p.Prime → ∀ z : ℍ,
      psi g (p * z) + ∑ j ∈ Finset.range p, psi g ((z + j) / p) = lam p * psi g z := by
    intro p hp z
    have : Fact p.Prime := ⟨hp⟩
    have h1 := hH p z
    simp only [heckeOp, RH.HeckeTau.coe_up, RH.HeckeTau.coe_down, Int.cast_natCast] at h1
    exact h1
  exact ⟨psi g, s, lam, v, ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hprime⟩, hv, hrep⟩

/-! ## 6. Infinitely many orthogonal waves -/

/-- **Hartnoll–Yang's table carries infinitely many odd Hecke waves**, pairwise orthogonal on the tile:
`∫_tile ψ̄ᵢ ψⱼ dμ = 0` for `i ≠ j`. One for each of the infinitely many nonzero eigenvalues of the squared smoothing
operator (`eigenvalues_infinite`); eigenspaces of a symmetric operator for distinct eigenvalues are orthogonal. -/
theorem exists_heckeWave_seq : ∃ (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    (∀ j, HeckeWave (ψ j) (s j) (lam j)) ∧
    ∀ i j, i ≠ j → ∫ z in tile, (starRingEnd ℂ) (ψ i z) * ψ j z = 0 := by
  let e := Set.Infinite.natEmbedding _ eigenvalues_infinite
  have hW : ∀ k : ℕ, ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (v : H), HeckeWave ψ s lam ∧
      v ∈ Module.End.eigenspace (Pop : Module.End ℂ H) (e k : ℂ) ∧
      (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ z :=
    fun k => heckeWave_of_eigenvalue (e k).2.2 (e k).2.1
  choose ψ s lam v hw hv hrep using hW
  refine ⟨ψ, s, lam, hw, fun i j hij => ?_⟩
  have hne : (e i : ℂ) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
  have h0 : inner ℂ (v i) (v j) = 0 :=
    (LinearMap.IsSymmetric.orthogonalFamily_eigenspaces Pop_symm) hne ⟨v i, hv i⟩ ⟨v j, hv j⟩
  rw [inner_eq _ _ (hrep i) (hrep j)] at h0
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans h0
  exact mul_comm _ _

end RH.BilliardBound
