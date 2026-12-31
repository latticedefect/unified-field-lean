import Vendor.Whole.Dec30.EinsteinLimit.Relative
import Vendor.Whole.Dec30.EinsteinLimit.TrackRel
import Vendor.Whole.Dec30.EinsteinLimit.Uniform

/-!
# The packet follows the lattice with an error that is a power of the number of points times `ħ`

* `resK_poly`: with `n + 1 = m` points, data at most `A₁ m³`, a cut-off of constant `b m⁶` and a coupling remainder `C₃ m`, the constant `resK` is at most a constant times `m¹⁸`.
* `packet_step_rel`: one time: the packet solves the Schrödinger equation up to a state that is at most `δ` times the packet, `δ² = 4e² K² ħ (6(N+1)³/c³ + (N+1)/c)`.
* **`follow_rayPath_rel`**: along a `RayPath` with bounded data the lattice has a unit state that is within `r` of the centre at all times up to a part of norm at most `(6 δ (t₁ − t₀))^{1/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology ContDiff InnerProductSpace

/-! ## 1. The constant of the remainder -/

theorem resK_poly {α₀ A₁ W₀ C₃ b : ℝ} (hα : 0 ≤ α₀) (hA : 0 ≤ A₁) (hW : 0 ≤ W₀) (hC : 0 ≤ C₃) (hb : 0 ≤ b) {m : ℝ} (hm : 1 ≤ m) :
    resK (2 * m) (α₀ * m) (A₁ * m ^ 3) W₀ (C₃ * m) (b * m ^ 6) ≤ (b * A₁ + 2 * α₀ * (A₁ + 1) ^ 2 * b + 12 * α₀ * (A₁ + 1) ^ 2 * b * A₁ + 2 * α₀ * (8 * A₁ ^ 3 + 8 * A₁ ^ 2) + α₀ * W₀ * C₃ + 2 * α₀ * (2 * A₁ + 1) * A₁) * m ^ 18 := by
  have hm0 : 0 ≤ m := by linarith
  have pw : ∀ {j k : ℕ}, j ≤ k → m ^ j ≤ m ^ k := fun h => pow_le_pow_right₀ hm h
  have m3 : (1 : ℝ) ≤ m ^ 3 := one_le_pow₀ hm
  have a1 : A₁ * m ^ 3 + 1 ≤ (A₁ + 1) * m ^ 3 := by linarith
  have a2 : (A₁ * m ^ 3 + 1) ^ 2 ≤ (A₁ + 1) ^ 2 * m ^ 6 := by
    calc _ ≤ ((A₁ + 1) * m ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
      _ = _ := by ring
  have a3 : A₁ * m ^ 3 + 2 * m * (A₁ * m ^ 3) ≤ 3 * A₁ * m ^ 4 := by
    have := mul_le_mul_of_nonneg_left (pw (show 3 ≤ 4 by norm_num)) hA
    nlinarith
  have a4 : 2 * (A₁ * m ^ 3) + 1 ≤ (2 * A₁ + 1) * m ^ 3 := by linarith
  have t1 : b * m ^ 6 * (A₁ * m ^ 3) ≤ b * A₁ * m ^ 18 := by
    calc _ = b * A₁ * m ^ 9 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by positivity)
  have t2 : α₀ * m * (2 * m * ((A₁ * m ^ 3 + 1) ^ 2 * (b * m ^ 6))) ≤ 2 * α₀ * (A₁ + 1) ^ 2 * b * m ^ 18 := by
    calc _ ≤ α₀ * m * (2 * m * ((A₁ + 1) ^ 2 * m ^ 6 * (b * m ^ 6))) := by gcongr
      _ = 2 * α₀ * (A₁ + 1) ^ 2 * b * m ^ 14 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by positivity)
  have t3 : 2 * (α₀ * m) * (2 * m * ((A₁ * m ^ 3 + 1) ^ 2 * (b * m ^ 6) * (A₁ * m ^ 3 + 2 * m * (A₁ * m ^ 3)))) ≤ 12 * α₀ * (A₁ + 1) ^ 2 * b * A₁ * m ^ 18 := by
    calc _ ≤ 2 * (α₀ * m) * (2 * m * ((A₁ + 1) ^ 2 * m ^ 6 * (b * m ^ 6) * (3 * A₁ * m ^ 4))) := by gcongr
      _ = _ := by ring
  have t4 : α₀ * m * (2 * m * (2 * (A₁ * m ^ 3) * (2 * m * (A₁ * m ^ 3)) ^ 2 + 2 * (A₁ * m ^ 3) * (2 * m * (A₁ * m ^ 3)) + (2 * m * (A₁ * m ^ 3)) ^ 2)) ≤ 2 * α₀ * (8 * A₁ ^ 3 + 8 * A₁ ^ 2) * m ^ 18 := by
    calc _ = 2 * α₀ * (8 * A₁ ^ 3 * m ^ 13 + 4 * A₁ ^ 2 * m ^ 9 + 4 * A₁ ^ 2 * m ^ 10) := by ring
      _ ≤ 2 * α₀ * (8 * A₁ ^ 3 * m ^ 18 + 4 * A₁ ^ 2 * m ^ 18 + 4 * A₁ ^ 2 * m ^ 18) := by
          have h13 := pw (show 13 ≤ 18 by norm_num); have h9 := pw (show 9 ≤ 18 by norm_num); have h10 := pw (show 10 ≤ 18 by norm_num)
          gcongr
      _ = _ := by ring
  have t5 : α₀ * m * W₀ * (C₃ * m) ≤ α₀ * W₀ * C₃ * m ^ 18 := by
    calc _ = α₀ * W₀ * C₃ * m ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by positivity)
  have t6 : α₀ * m * (2 * m * ((2 * (A₁ * m ^ 3) + 1) * (A₁ * m ^ 3))) ≤ 2 * α₀ * (2 * A₁ + 1) * A₁ * m ^ 18 := by
    calc _ ≤ α₀ * m * (2 * m * ((2 * A₁ + 1) * m ^ 3 * (A₁ * m ^ 3))) := by gcongr
      _ = 2 * α₀ * (2 * A₁ + 1) * A₁ * m ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by norm_num)) (by positivity)
  unfold resK
  linarith

/-! ## 2. One time -/

/-- The bounds of the data at one time. -/
structure DataBound {N : ℕ} (A c r C₃ : ℝ) (u u' : Data N) : Prop where
  q : ‖u.2.2.2.2‖ ≤ A
  q' : ‖u'.2.2.2.2‖ ≤ A
  p : ∀ j, |u.2.2.1 j| ≤ A
  M : ∀ j k, ‖u.2.2.2.1 j k‖ ≤ A
  pos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j
  real : u.1.im = 0
  inside : Metric.closedBall u.2.2.2.2 r ⊆ tc N
  rem : ∀ ξ : Fin N → ℂ, ‖ξ‖ ≤ r → |rem3 u.2.2.2.2 ξ| ≤ C₃ * ‖ξ‖ ^ 3

/-- The square of the relative error. -/
def relE (N : ℕ) (K c ħ : ℝ) : ℝ := 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (6 * ((N : ℝ) + 1) ^ 3 / c ^ 3 + ((N : ℝ) + 1) / c)

theorem packet_step_rel {n : ℕ} {L t ħ A W₀ C₃ c r B : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) {χ : (Fin (n + 1) → ℂ) → ℝ} (hχ : Cut r B χ) (hr : 0 < r) (hr1 : r ≤ 1) {κ : Type*} (T : WaveSystem κ)
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {u : ℝ → Data (n + 1)} {u' : Data (n + 1)} (hu : HasDerivAt u u' t)
    (hray : Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1)
    (hA : 1 ≤ A) (hW : 0 ≤ W₀) (hwW : Real.exp (-2 * t) ≤ W₀) (hC : 0 ≤ C₃) (hc : 0 < c) (hb : DataBound A c r C₃ (u t) u')
    (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ c * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ 1) (x : HN (n + 1)) :
    ∃ φ' h R : HN (n + 1), HasDerivAt (fun t => pkS ħ hχ (u t)) φ' t ∧ φ' = -(Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℝ) : ℂ)) • h + R ∧
      (⟪pkS ħ hχ (u t), h⟫_ℂ).im = 0 ∧
      HasDerivAt (fun s => ⟪pkS ħ hχ (u s), V s 0 x⟫_ℂ) (⟪φ', V t 0 x⟫_ℂ + -Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℂ) *
        (⟪h, V t 0 x⟫_ℂ - (lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) : ℂ) * ⟪pkS ħ hχ (u t), V t 0 x⟫_ℂ))) t ∧
      ‖R‖ ^ 2 ≤ relE (n + 1) (resK ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) (((n : ℝ) + 1) / (2 * L)) A W₀ C₃ B) c ħ * ‖pkS ħ hχ (u t)‖ ^ 2 := by
  obtain ⟨D, hD, hm⟩ := exists_deriv_pkF ħ hχ hu
  obtain ⟨hd, he⟩ := ham_pkS ħ T hχ (u t) hb.inside (eps_nonneg (gRen (fun _ _ => 1) ħ) n t)
  have hdφ := hasDerivAt_pkS ħ hχ hu hD hm
  set h := ham T (n + 1) (eps_nonneg (gRen (fun _ _ => 1) ħ) n t) ⟨_, hd⟩ with hh
  set ρ := rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t with hρ
  have hρ' : ρ = ħ * (((n : ℝ) + 1) / (2 * L)) := by
    rw [hρ, gRen_rate n (by simpa using hħ) hL]; ring
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by
    rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hc₀ : 0 ≤ ((n : ℝ) + 1) / (2 * L) := by positivity
  have hK := resK_nonneg (n := ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ)) (Nat.cast_nonneg _) hc₀ (show 0 ≤ A by linarith) hW hC hχ.B_nonneg
  refine ⟨hm.toLp _, h, hm.toLp _ + (Complex.I * (ρ : ℂ)) • h, hdφ, by rw [_root_.neg_smul]; abel, ?_, ?_, ?_⟩
  · exact ham_real T _ ⟨_, hd⟩
  · exact flow_inner hV hdφ _ (pkS_eq ħ hχ (u t) hb.inside) x fun _ => rfl
  · refine err_rel hχ hr (Nat.le_add_left 1 n) hħ hb.real hc hb.pos hb.inside hħr hrN hK _ ?_
    filter_upwards [Lp.coeFn_add (hm.toLp _) ((Complex.I * (ρ : ℂ)) • h), Lp.coeFn_smul (Complex.I * (ρ : ℂ)) h, hm.coeFn_toLp, he] with z a1 a2 a3 a4
    have eD := (hD (cz z)).unique (pk_time ħ (χ := χ) hu.fst hu.snd.fst (fun j => hasDerivAt_pi.1 hu.snd.snd.fst j)
      (fun j k => hasDerivAt_pi.1 (hasDerivAt_pi.1 hu.snd.snd.snd.fst j) k) hu.snd.snd.snd.snd hray.sym hχ.smooth (cz z))
    have e2 := residual_eq hray hħ (u t).1 (u t).2.1 hχ.smooth z
    have hres := residual_le_resK (n + 1) (((n : ℝ) + 1) / (2 * L)) A W₀ C₃ hc₀ hA hW hC hr1 hχ.B_nonneg hχ (Real.exp_pos (-2 * t)).le hwW hħ hħ1 hb.q hb.q' hb.p hb.M hb.rem (cz z)
    rw [a1, Pi.add_apply, a2, Pi.smul_apply, a3, a4, smul_eq_mul, eD, hε, hρ']
    refine le_trans (le_of_eq (congrArg norm e2)) ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hres (norm_nonneg _)).trans (le_of_eq ?_)
    split_ifs
    · rfl
    · rw [zero_mul]

/-! ## 3. The interval -/

theorem gI_pos {N : ℕ} {Q : (Fin N → ℂ) → ℝ} {c : ℝ} (h : IsForm2 Q c) (κ : ℝ) : 0 < gI Q κ := by
  have hcQ := h.cont
  have hm : Measurable fun ξ : Fin N → ℂ => ENNReal.ofReal (Real.exp (-κ * Q ξ)) := by fun_prop
  rw [gI, lintegral_pos_iff_support hm]
  have : Function.support (fun ξ : Fin N → ℂ => ENNReal.ofReal (Real.exp (-κ * Q ξ))) = univ := by
    ext ξ; simp [Real.exp_pos]
  rw [this]
  exact NeZero.pos _

/-- **Along a `RayPath` with bounded data the lattice follows the centre**, with the relative error `δ`; at the start the state is the normed packet. -/
theorem follow_rayPath_rel {n : ℕ} {L t₀ t₁ ħ A W₀ C₃ c r B δ : ℝ} (hL : 0 < L) (h01 : t₀ ≤ t₁) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) {χ : (Fin (n + 1) → ℂ) → ℝ} (hχ : Cut r B χ) (hr : 0 < r) (hr1 : r ≤ 1)
    {κ : Type*} (T : WaveSystem κ) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {u : ℝ → Data (n + 1)}
    (hA : 1 ≤ A) (hW : 0 ≤ W₀) (hC : 0 ≤ C₃) (hc : 0 < c)
    (hray : ∀ t ∈ Icc t₀ t₁, ∃ u' : Data (n + 1), HasDerivAt u u' t ∧
      Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1 ∧ DataBound A c r C₃ (u t) u' ∧ Real.exp (-2 * t) ≤ W₀)
    (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ c * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ 1)
    (hδ : 0 ≤ δ) (hδE : relE (n + 1) (resK ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) (((n : ℝ) + 1) / (2 * L)) A W₀ C₃ B) c ħ ≤ δ ^ 2) :
    ∃ x : HN (n + 1), ‖x‖ = 1 ∧ (0 < ‖pkS ħ hχ (u t₀)‖ ∧ V t₀ 0 x = ((‖pkS ħ hχ (u t₀)‖⁻¹ : ℝ) : ℂ) • pkS ħ hχ (u t₀)) ∧ ∀ t ∈ Icc t₀ t₁, (∃ α : ℂ, ‖V t 0 x - α • pkS ħ hχ (u t)‖ ^ 2 ≤ 6 * δ * (t₁ - t₀)) ∧
      ∀ η, r ≤ η → ‖indV (measurableSet_far η (u t).2.2.2.2) (V t 0 x)‖ ^ 2 ≤ 6 * δ * (t₁ - t₀) := by
  set φ : ℝ → HN (n + 1) := fun t => pkS ħ hχ (u t) with hφ
  have hne : ∀ t ∈ Icc t₀ t₁, φ t ≠ 0 := fun t ht h0 => by
    obtain ⟨u', -, -, hb, -⟩ := hray t ht
    have h1 := packet_ge hχ hr (Nat.le_add_left 1 n) hħ hb.real hc hb.pos hb.inside hħr
    have h2 : ‖pkS ħ hχ (u t)‖ = 0 := by rw [show pkS ħ hχ (u t) = φ t from rfl, h0, norm_zero]
    rw [h2] at h1
    have h3 : gI (qF (u t).2.2.2.1) (1 / ħ) = 0 := by
      have h4 : ENNReal.ofReal (Real.exp (-2 * (u t).2.1.im)) * gI (qF (u t).2.2.2.1) (1 / ħ) = 0 := by simpa using h1
      exact (mul_eq_zero.1 h4).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    exact (gI_pos (isForm2_qF hc hb.pos) (1 / ħ)).ne' h3
  have ht₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 h01
  have hφ0 : 0 < ‖φ t₀‖ := norm_pos_iff.2 (hne t₀ ht₀)
  set y₀ : HN (n + 1) := ((‖φ t₀‖⁻¹ : ℝ) : ℂ) • φ t₀ with hy₀
  have ny₀ : ‖y₀‖ = 1 := by rw [hy₀, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hφ0.ne']
  have hinit : V t₀ 0 (V 0 t₀ y₀) = ((‖φ t₀‖⁻¹ : ℝ) : ℂ) • φ t₀ := by
    have e := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y₀) (hV.comp t₀ 0 t₀)
    rw [hV.refl] at e
    exact e
  refine ⟨V 0 t₀ y₀, by rw [LinearIsometryEquiv.norm_map, ny₀], ⟨hφ0, hinit⟩, fun t ht => ?_⟩
  have step : ∀ s : ℝ, ∃ φ' h R : HN (n + 1), s ∈ Icc t₀ t₁ → HasDerivAt φ φ' s ∧ φ' = -(Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s : ℝ) : ℂ)) • h + R ∧
      (⟪φ s, h⟫_ℂ).im = 0 ∧
      HasDerivAt (fun r => ⟪φ r, V r 0 (V 0 t₀ y₀)⟫_ℂ) (⟪φ', V s 0 (V 0 t₀ y₀)⟫_ℂ + -Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s : ℂ) *
        (⟪h, V s 0 (V 0 t₀ y₀)⟫_ℂ - (lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n s) : ℂ) * ⟪φ s, V s 0 (V 0 t₀ y₀)⟫_ℂ))) s ∧
      ‖R‖ ≤ δ * ‖φ s‖ := fun s => by
    by_cases hs : s ∈ Icc t₀ t₁
    · obtain ⟨u', hu', hr', hb, hw⟩ := hray s hs
      obtain ⟨φ', h, R, h1, h2, h3, h4, h5⟩ := packet_step_rel hL hħ hħ1 hχ hr hr1 T hV hu' hr' hA hW hw hC hc hb hħr hrN (V 0 t₀ y₀)
      refine ⟨φ', h, R, fun _ => ⟨h1, h2, h3, h4, ?_⟩⟩
      refine le_of_sq_le_sq (h5.trans ?_) (by positivity)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hδE (sq_nonneg _)
    · exact ⟨0, 0, 0, fun h => absurd h hs⟩
  choose φ' h R hstep using step
  obtain ⟨α, hα⟩ := track_rel (φ := φ) (φ' := φ') (h := h) (R := R) (y := fun s => V s 0 (V 0 t₀ y₀)) (ρ := fun s => rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s)
    (l := fun s => lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n s)) (fun s hs => (hstep s hs).1) (fun s hs => (hstep s hs).2.1) (fun s hs => (hstep s hs).2.2.1)
    (fun s hs => (hstep s hs).2.2.2.1) (fun s => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ny₀]) hδ
    (fun s hs => (hstep s hs).2.2.2.2) hne hinit ht
  refine ⟨⟨α, hα⟩, fun η hη => ?_⟩
  have hzero : indV (measurableSet_far η (u t).2.2.2.2) (φ t) = 0 := by
    refine Lp.ext ?_
    filter_upwards [indV_ae (measurableSet_far η (u t).2.2.2.2) (φ t), (memLp_pkF ħ hχ (u t)).coeFn_toLp, Lp.coeFn_zero ℂ 2 (muN (n + 1))] with z a b d
    rw [a, d]
    by_cases hz : z ∈ far η (u t).2.2.2.2
    · rw [indicator_of_mem hz, show φ t z = pkF ħ χ (u t) (cz z) from b, Pi.zero_apply]
      obtain ⟨j, hj⟩ := hz
      have h1 : η ≤ ‖cz z - (u t).2.2.2.2‖ := hj.trans (norm_le_pi_norm (cz z - (u t).2.2.2.2) j)
      rw [pkF, pk, hχ.zero _ (hη.trans h1)]; simp
    · rw [indicator_of_notMem hz]; rfl
  have hle : ∀ f : HN (n + 1), ‖indV (measurableSet_far η (u t).2.2.2.2) f‖ ≤ ‖f‖ := fun f => by
    have := norm_split (measurableSet_far η (u t).2.2.2.2) f
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖f - indV (measurableSet_far η (u t).2.2.2.2) f‖]) (norm_nonneg _)
  have e1 : indV (measurableSet_far η (u t).2.2.2.2) (V t 0 (V 0 t₀ y₀)) = indV (measurableSet_far η (u t).2.2.2.2) (V t 0 (V 0 t₀ y₀) - α • φ t) := by
    rw [map_sub (indV (measurableSet_far η (u t).2.2.2.2)), (indV (measurableSet_far η (u t).2.2.2.2)).map_smul α (φ t), hzero, smul_zero, sub_zero]
  rw [e1]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hle _) 2).trans hα

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.resK_poly
#print axioms RH.GravityLaw.EinsteinLimit.packet_step_rel
#print axioms RH.GravityLaw.EinsteinLimit.follow_rayPath_rel
