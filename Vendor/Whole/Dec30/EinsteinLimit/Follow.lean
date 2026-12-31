import Vendor.Whole.Dec30.EinsteinLimit.Bounds
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.GroundState

/-!
# The quantum lattice follows a packet

`RayPath c₀ t₀ t₁ u`: the data `u t` of a packet satisfy the equations `Ray` at every time of `[t₀, t₁]`, the centre stays in the open table, the action is real, and the imaginary part of the width is positive.

**`follow_rayPath`**: at a fixed number of points, for all small `ħ`, the lattice of the Gowdy wave map with Planck's constant `ħ` (no renormalisation, `Z = 1`) has a unit state whose configuration at every time of
`[t₀, t₁]` is within `η` of the centre of the packet, up to a part of the state of norm at most `η`. The only hypothesis on the evolution is `IsLatticeFlow`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology ContDiff InnerProductSpace

/-- The data of a packet along an interval of times. -/
structure RayPath {N : ℕ} (c₀ t₀ t₁ : ℝ) (u : ℝ → Data N) : Prop where
  le : t₀ ≤ t₁
  ray : ∀ t ∈ Icc t₀ t₁, ∃ u' : Data N, HasDerivAt u u' t ∧
    Ray c₀ (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1
  real : ∀ t ∈ Icc t₀ t₁, (u t).1.im = 0
  inside : ∀ t ∈ Icc t₀ t₁, (u t).2.2.2.2 ∈ tc N
  pos : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc t₀ t₁, ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * ((u t).2.2.2.1 i j).im * v j

theorem norm_le_crd {N : ℕ} {q : Fin N → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, |crd j q| ≤ C) : ‖q‖ ≤ 2 * C :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have h1 : |(q i).re| ≤ C := h (i, true)
    have h2 : |(q i).im| ≤ C := h (i, false)
    linarith [Complex.norm_le_abs_re_add_abs_im (q i)]

/-- The one step at one time: the packet solves the Schrödinger equation up to a small state. -/
theorem packet_step {n : ℕ} {L t ħ A K c r B : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {χ : (Fin (n + 1) → ℂ) → ℝ} (hχ : Cut r B χ) {κ : Type*} (T : WaveSystem κ)
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {u : ℝ → Data (n + 1)} {u' : Data (n + 1)} (hu : HasDerivAt u u' t)
    (hray : Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1)
    (hin : Metric.closedBall (u t).2.2.2.2 r ⊆ tc (n + 1)) (hS : (u t).1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin (n + 1) × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * ((u t).2.2.2.1 i j).im * v j) (hβ : ‖(u t).2.1‖ ≤ A) (hK : 0 ≤ K)
    (hres : ∀ ζ : Fin (n + 1) → ℂ, ‖-(fderiv ℝ χ (ζ - (u t).2.2.2.2) u'.2.2.2.2 : ℝ) -
        Complex.I * ħ * (((n : ℝ) + 1) / (2 * L) : ℝ) * ∑ j, ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ (fun ζ => fderiv ℝ χ ζ (bv j)) (ζ - (u t).2.2.2.2) (bv j) : ℝ) +
        2 * (((n : ℝ) + 1) / (2 * L) : ℝ) * ∑ j, ((ζ j.1).im : ℂ) ^ 2 * (fderiv ℝ χ (ζ - (u t).2.2.2.2) (bv j) : ℝ) * mom (u t).2.2.1 (u t).2.2.2.1 j (ζ - (u t).2.2.2.2) +
        (χ (ζ - (u t).2.2.2.2) : ℂ) * (Complex.I / ħ) * ((((n : ℝ) + 1) / (2 * L) : ℝ) * ∑ j, (2 * ((u t).2.2.2.2 j.1).im * ((ζ - (u t).2.2.2.2) j.1).im *
          (∑ k, (u t).2.2.2.1 j k * (crd k (ζ - (u t).2.2.2.2) : ℂ)) ^ 2 +
          2 * (((ζ - (u t).2.2.2.2) j.1).im : ℂ) ^ 2 * (u t).2.2.1 j * (∑ k, (u t).2.2.2.1 j k * (crd k (ζ - (u t).2.2.2.2) : ℂ)) +
          (((ζ - (u t).2.2.2.2) j.1).im : ℂ) ^ 2 * (∑ k, (u t).2.2.2.1 j k * (crd k (ζ - (u t).2.2.2.2) : ℂ)) ^ 2) +
          (((n : ℝ) + 1) / (2 * L) : ℝ) * (Real.exp (-2 * t) : ℝ) * (rem3 (u t).2.2.2.2 (ζ - (u t).2.2.2.2) : ℂ) -
          Complex.I * ħ * (((n : ℝ) + 1) / (2 * L) : ℝ) * ∑ j, (2 * ((u t).2.2.2.2 j.1).im * ((ζ - (u t).2.2.2.2) j.1).im + (((ζ - (u t).2.2.2.2) j.1).im : ℂ) ^ 2) * (u t).2.2.2.1 j j)‖ ≤
        K / ħ * (‖ζ - (u t).2.2.2.2‖ ^ 3 + ħ * ‖ζ - (u t).2.2.2.2‖)) (x : HN (n + 1)) :
    ∃ φ' h R : HN (n + 1), HasDerivAt (fun t => pkS ħ hχ (u t)) φ' t ∧ φ' = -(Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℝ) : ℂ)) • h + R ∧
      (⟪pkS ħ hχ (u t), h⟫_ℂ).im = 0 ∧
      HasDerivAt (fun s => ⟪pkS ħ hχ (u s), V s 0 x⟫_ℂ) (⟪φ', V t 0 x⟫_ℂ + -Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℂ) *
        (⟪h, V t 0 x⟫_ℂ - (lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) : ℂ) * ⟪pkS ħ hχ (u t), V t 0 x⟫_ℂ))) t ∧
      ‖R‖ ^ 2 ≤ gC (n + 1) * (K ^ 2 * Real.exp (2 * A) * (min 1 (c / 6))⁻¹ ^ 3) * ((c / 2)⁻¹) ^ (n + 1) * ħ * ħ ^ (n + 1) := by
  obtain ⟨D, hD, hm⟩ := exists_deriv_pkF ħ hχ hu
  obtain ⟨hd, he⟩ := ham_pkS ħ T hχ (u t) hin (eps_nonneg (gRen (fun _ _ => 1) ħ) n t)
  have hdφ := hasDerivAt_pkS ħ hχ hu hD hm
  set h := ham T (n + 1) (eps_nonneg (gRen (fun _ _ => 1) ħ) n t) ⟨_, hd⟩ with hh
  set ρ := rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t with hρ
  have hρ' : ρ = ħ * (((n : ℝ) + 1) / (2 * L)) := by
    rw [hρ, gRen_rate n (by simpa using hħ) hL]; ring
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by
    rw [gRen_eps n (by simpa using hħ.le), mul_one]
  refine ⟨hm.toLp _, h, hm.toLp _ + (Complex.I * (ρ : ℂ)) • h, hdφ, by rw [_root_.neg_smul]; abel, ?_, ?_, ?_⟩
  · exact ham_real T _ ⟨_, hd⟩
  · exact flow_inner hV hdφ _ (pkS_eq ħ hχ (u t) hin) x fun _ => rfl
  · refine err_le (p := (u t).2.2.1) hħ hS hc hpos hβ hK (u t).2.2.2.2 _ ?_
    filter_upwards [Lp.coeFn_add (hm.toLp _) ((Complex.I * (ρ : ℂ)) • h), Lp.coeFn_smul (Complex.I * (ρ : ℂ)) h, hm.coeFn_toLp, he] with z a1 a2 a3 a4
    have eD := (hD (cz z)).unique (pk_time ħ (χ := χ) hu.fst hu.snd.fst (fun j => hasDerivAt_pi.1 hu.snd.snd.fst j)
      (fun j k => hasDerivAt_pi.1 (hasDerivAt_pi.1 hu.snd.snd.snd.fst j) k) hu.snd.snd.snd.snd hray.sym hχ.smooth (cz z))
    have e2 := residual_eq hray hħ (u t).1 (u t).2.1 hχ.smooth z
    rw [a1, Pi.add_apply, a2, Pi.smul_apply, a3, a4, smul_eq_mul, eD, hε, hρ']
    refine le_trans (le_of_eq (congrArg norm e2)) ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hres (cz z)) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **At a fixed number of points the quantum lattice follows a packet**, for all small `ħ`. -/
theorem follow_rayPath {n : ℕ} {L t₀ t₁ : ℝ} (hL : 0 < L) {u : ℝ → Data (n + 1)} (hP : RayPath (((n : ℝ) + 1) / (2 * L)) t₀ t₁ u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ {κ : Type*} (T : WaveSystem κ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V →
      ∃ x : HN (n + 1), ‖x‖ = 1 ∧ ∀ t ∈ Icc t₀ t₁, ‖indV (measurableSet_far η (u t).2.2.2.2) (V t 0 x)‖ ≤ η := by
  set c₀ : ℝ := ((n : ℝ) + 1) / (2 * L) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  obtain ⟨c, hc, hpos⟩ := hP.pos
  have hcont : ContinuousOn u (Icc t₀ t₁) := fun t ht => by
    obtain ⟨u', hu', -⟩ := hP.ray t ht
    exact hu'.continuousAt.continuousWithinAt
  -- bounds of the data
  obtain ⟨A₁, hA₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ t₀ (left_mem_Icc.2 hP.le))
  set A := 1 + A₁ + 2 * (2 * c₀ * A₁ ^ 2 * A₁) with hA
  have hA1 : 1 ≤ A := by have : 0 ≤ 2 * (2 * c₀ * A₁ ^ 2 * A₁) := by positivity
                         linarith
  have hAA : A₁ ≤ A := by have : 0 ≤ 2 * (2 * c₀ * A₁ ^ 2 * A₁) := by positivity
                          linarith
  have b1 : ∀ t ∈ Icc t₀ t₁, ‖(u t).2.1‖ ≤ A₁ := fun t ht => ((norm_fst_le _).trans (norm_snd_le _)).trans (hA₁ t ht)
  have b2' : ∀ t ∈ Icc t₀ t₁, ‖(u t).2.2‖ ≤ A₁ := fun t ht => ((norm_snd_le _).trans (norm_snd_le _)).trans (hA₁ t ht)
  have b2 : ∀ t ∈ Icc t₀ t₁, ∀ j, |(u t).2.2.1 j| ≤ A₁ := fun t ht j => (norm_le_pi_norm (u t).2.2.1 j).trans ((norm_fst_le _).trans (b2' t ht))
  have b3' : ∀ t ∈ Icc t₀ t₁, ‖(u t).2.2.2‖ ≤ A₁ := fun t ht => (norm_snd_le _).trans (b2' t ht)
  have b3 : ∀ t ∈ Icc t₀ t₁, ∀ j k, ‖(u t).2.2.2.1 j k‖ ≤ A₁ := fun t ht j k =>
    (norm_le_pi_norm ((u t).2.2.2.1 j) k).trans ((norm_le_pi_norm (u t).2.2.2.1 j).trans ((norm_fst_le _).trans (b3' t ht)))
  have b4 : ∀ t ∈ Icc t₀ t₁, ‖(u t).2.2.2.2‖ ≤ A₁ := fun t ht => (norm_snd_le _).trans (b3' t ht)
  -- the centre stays in a compact part of the table
  have hqc : ContinuousOn (fun t => (u t).2.2.2.2) (Icc t₀ t₁) := (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp_continuousOn hcont
  set K₀ := (fun t => (u t).2.2.2.2) '' Icc t₀ t₁ with hK₀
  have hK₀c : IsCompact K₀ := isCompact_Icc.image_of_continuousOn hqc
  have hK₀s : K₀ ⊆ tc (n + 1) := by rintro _ ⟨t, ht, rfl⟩; exact hP.inside t ht
  obtain ⟨r₁, hr₁, C₃, hC₃, h3⟩ := taylor_three isOpen_upN (contDiffOn_cpl (by norm_num)) hK₀c (hK₀s.trans tc_subset)
  obtain ⟨r₂, hr₂, h2⟩ := hK₀c.exists_cthickening_subset_open isOpen_tc hK₀s
  set r := min (min r₁ r₂) (min 1 η) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrη : r ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hin : ∀ t ∈ Icc t₀ t₁, Metric.closedBall (u t).2.2.2.2 r ⊆ tc (n + 1) := fun t ht ζ hζ =>
    h2 (Metric.mem_cthickening_of_dist_le ζ _ _ _ ⟨t, ht, rfl⟩ ((Metric.mem_closedBall.1 hζ).trans ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨B, χ, hχ⟩ := exists_cutoff (N := n + 1) hr0
  obtain ⟨K, hK, hres⟩ := residual_le (n + 1) c₀ A (Real.exp (-2 * t₀)) C₃ (r := r) (B := B) hc₀0 hA1 (Real.exp_pos _).le hC₃ hr1 hχ.B_nonneg
  -- the constants
  set U := gC (n + 1) * Real.exp (2 * A) * (c⁻¹) ^ (n + 1) with hU
  set Q := gC (n + 1) * (K ^ 2 * Real.exp (2 * A) * (min 1 (c / 6))⁻¹ ^ 3) * ((c / 2)⁻¹) ^ (n + 1) with hQ
  set Lo := (((A + 1) ^ 2)⁻¹ ^ (n + 1) * (volume (Metric.ball (0 : Fin (n + 1) → ℂ) 1)).toReal) *
      Real.exp (-(A + (Fintype.card (Fin (n + 1) × Bool) : ℝ) * ((Fintype.card (Fin (n + 1) × Bool) : ℝ) * A))) ^ 2 with hLo
  have hU0 : 0 ≤ U := by have := gC_nonneg (N := n + 1); positivity
  have hQ0 : 0 ≤ Q := by have := gC_nonneg (N := n + 1); positivity
  have hLo0 : 0 < Lo := by
    have hv : 0 < (volume (Metric.ball (0 : Fin (n + 1) → ℂ) 1)).toReal := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    positivity
  have lim : Tendsto (fun ħ : ℝ => 4 * √Q * √U * (t₁ - t₀) / Lo * √ħ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ħ : ℝ => 4 * √Q * √U * (t₁ - t₀) / Lo * √ħ) (𝓝 0) (𝓝 (4 * √Q * √U * (t₁ - t₀) / Lo * √0)) := (Real.continuous_sqrt.tendsto 0).const_mul _
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim2 : Tendsto (fun ħ : ℝ => √ħ) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds (show 0 < η ^ 2 by positivity)), lim2.eventually (gt_mem_nhds (show 0 < r / 2 by positivity))] with ħ hħ hs1 hs2
  intro κ T V hV
  have hħ : 0 < ħ := hħ
  have hħ1 : ħ ≤ 1 := by
    have h1 := Real.sq_sqrt hħ.le
    have h2 := Real.sqrt_nonneg ħ
    nlinarith
  set φ : ℝ → HN (n + 1) := fun t => pkS ħ hχ (u t) with hφ
  have hħN : 0 < ħ ^ (n + 1) := by positivity
  have up : ∀ t ∈ Icc t₀ t₁, ‖φ t‖ ≤ √(U * ħ ^ (n + 1)) := fun t ht =>
    Real.le_sqrt_of_sq_le (pkS_le hχ hħ (hP.real t ht) hc (hpos t ht) ((b1 t ht).trans hAA))
  have lo : ∀ t ∈ Icc t₀ t₁, √(Lo * ħ ^ (n + 1)) ≤ ‖φ t‖ := fun t ht =>
    Real.sqrt_le_iff.2 ⟨norm_nonneg _, le_pkS hχ hħ (hP.real t ht) (fun i j => (b3 t ht i j).trans hAA) ((b1 t ht).trans hAA) ((b4 t ht).trans hAA) (hin t ht) hr0 hs2.le hr1⟩
  have hmpos : 0 < √(Lo * ħ ^ (n + 1)) := Real.sqrt_pos.2 (by positivity)
  have ht₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 hP.le
  have hφ0 : 0 < ‖φ t₀‖ := hmpos.trans_le (lo t₀ ht₀)
  set y₀ : HN (n + 1) := ((‖φ t₀‖⁻¹ : ℝ) : ℂ) • φ t₀ with hy₀
  have ny₀ : ‖y₀‖ = 1 := by rw [hy₀, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hφ0.ne']
  refine ⟨V 0 t₀ y₀, by rw [LinearIsometryEquiv.norm_map, ny₀], fun t ht => ?_⟩
  have step : ∀ s : ℝ, ∃ φ' h R : HN (n + 1), s ∈ Icc t₀ t₁ → HasDerivAt φ φ' s ∧ φ' = -(Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s : ℝ) : ℂ)) • h + R ∧
      (⟪φ s, h⟫_ℂ).im = 0 ∧
      HasDerivAt (fun r => ⟪φ r, V r 0 (V 0 t₀ y₀)⟫_ℂ) (⟪φ', V s 0 (V 0 t₀ y₀)⟫_ℂ + -Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s : ℂ) *
        (⟪h, V s 0 (V 0 t₀ y₀)⟫_ℂ - (lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n s) : ℂ) * ⟪φ s, V s 0 (V 0 t₀ y₀)⟫_ℂ))) s ∧
      ‖R‖ ^ 2 ≤ Q * ħ * ħ ^ (n + 1) := fun s => by
    by_cases hs : s ∈ Icc t₀ t₁
    · obtain ⟨u', hu', hray⟩ := hP.ray s hs
      have hq' : ‖u'.2.2.2.2‖ ≤ A := by
        have h1 : ‖u'.2.2.2.2‖ ≤ 2 * (2 * c₀ * A₁ ^ 2 * A₁) := norm_le_crd (by positivity) fun j => by
          rw [hray.centre j, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc₀0, abs_pow, abs_two]
          have h2 : |((u s).2.2.2.2 j.1).im| ≤ A₁ := (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (u s).2.2.2.2 j.1).trans (b4 s hs))
          have h3 := b2 s hs j
          gcongr
        linarith
      obtain ⟨φ', h, R, h1, h2, h3, h4, h5⟩ := packet_step hL hħ hχ T hV hu' hray (hin s hs) (hP.real s hs) hc (hpos s hs) ((b1 s hs).trans hAA) hK
        (fun ζ => hres hχ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith [hs.1])) hħ hħ1 ((b4 s hs).trans hAA) hq' (fun j => (b2 s hs j).trans hAA)
          (fun j k => (b3 s hs j k).trans hAA) (fun ξ hξ => (h3 _ ⟨s, hs, rfl⟩ ξ (hξ.trans ((min_le_left _ _).trans (min_le_left _ _)))).2) ζ) (V 0 t₀ y₀)
      exact ⟨φ', h, R, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hs⟩
  choose φ' h R hstep using step
  have hinit : V t₀ 0 (V 0 t₀ y₀) = ((‖φ t₀‖⁻¹ : ℝ) : ℂ) • φ t₀ := by
    have e := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y₀) (hV.comp t₀ 0 t₀)
    rw [hV.refl] at e
    exact e
  obtain ⟨α, hα⟩ := track (φ := φ) (φ' := φ') (h := h) (R := R) (y := fun s => V s 0 (V 0 t₀ y₀)) (ρ := fun s => rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s)
    (l := fun s => lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n s)) (fun s hs => (hstep s hs).1) (fun s hs => (hstep s hs).2.1) (fun s hs => (hstep s hs).2.2.1)
    (fun s hs => (hstep s hs).2.2.2.1) (fun s => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ny₀])
    (fun s hs => Real.le_sqrt_of_sq_le (hstep s hs).2.2.2.2) up hmpos lo hinit ht
  have hsmall : 4 * √(Q * ħ * ħ ^ (n + 1)) * √(U * ħ ^ (n + 1)) * (t₁ - t₀) / √(Lo * ħ ^ (n + 1)) ^ 2 ≤ η ^ 2 := by
    refine le_trans (le_of_eq ?_) hs1.le
    rw [Real.sq_sqrt (by positivity), show Q * ħ * ħ ^ (n + 1) = Q * (ħ * ħ ^ (n + 1)) by ring, Real.sqrt_mul hQ0, Real.sqrt_mul hħ.le, Real.sqrt_mul hU0]
    have e : √(ħ ^ (n + 1)) * √(ħ ^ (n + 1)) = ħ ^ (n + 1) := Real.mul_self_sqrt hħN.le
    have e2 : 4 * √Q * √U * (t₁ - t₀) / Lo * √ħ * (Lo * ħ ^ (n + 1)) = 4 * √Q * √U * (t₁ - t₀) * √ħ * ħ ^ (n + 1) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hLo0.ne']; ring
    rw [div_eq_iff (by positivity), e2]
    linear_combination (4 * √Q * √ħ * √U * (t₁ - t₀)) * e
  have hzero : indV (measurableSet_far η (u t).2.2.2.2) (φ t) = 0 := by
    refine Lp.ext ?_
    filter_upwards [indV_ae (measurableSet_far η (u t).2.2.2.2) (φ t), (memLp_pkF ħ hχ (u t)).coeFn_toLp, Lp.coeFn_zero ℂ 2 (muN (n + 1))] with z a b d
    rw [a, d]
    by_cases hz : z ∈ far η (u t).2.2.2.2
    · rw [indicator_of_mem hz, show φ t z = pkF ħ χ (u t) (cz z) from b, Pi.zero_apply]
      obtain ⟨j, hj⟩ := hz
      have h1 : η ≤ ‖cz z - (u t).2.2.2.2‖ := hj.trans (norm_le_pi_norm (cz z - (u t).2.2.2.2) j)
      rw [pkF, pk, hχ.zero _ (hrη.trans h1)]; simp
    · rw [indicator_of_notMem hz]; rfl
  have hle : ∀ f : HN (n + 1), ‖indV (measurableSet_far η (u t).2.2.2.2) f‖ ≤ ‖f‖ := fun f => by
    have := norm_split (measurableSet_far η (u t).2.2.2.2) f
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖f - indV (measurableSet_far η (u t).2.2.2.2) f‖]) (norm_nonneg _)
  have e1 : indV (measurableSet_far η (u t).2.2.2.2) (V t 0 (V 0 t₀ y₀)) = indV (measurableSet_far η (u t).2.2.2.2) (V t 0 (V 0 t₀ y₀) - α • φ t) := by
    rw [map_sub (indV (measurableSet_far η (u t).2.2.2.2)), (indV (measurableSet_far η (u t).2.2.2.2)).map_smul α (φ t), hzero, smul_zero, sub_zero]
  rw [e1]
  exact (hle _).trans (le_of_sq_le_sq (hα.trans hsmall) hη.le)

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.packet_step
#print axioms RH.GravityLaw.EinsteinLimit.follow_rayPath
