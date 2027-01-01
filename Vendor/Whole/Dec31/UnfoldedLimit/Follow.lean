import Vendor.Whole.Dec31.UnfoldedLimit.Glue
import Vendor.Whole.Dec30.EinsteinLimit.StepRate

/-!
# The lattice relabelled together follows a packet, wherever the packet is

Third file of Root II on the unfolded lattice. The statements are those of `Dec30/EinsteinLimit/StepRate.lean` with the glued packet in the place of the packet in the table, and with the one condition that the ball round its centre does not return (`NoReturn`) in the place of the condition that it lies in the table.

* `ballH q R`: the configurations within `R` of `q`.
* `DataU`: the bounds of the data at one time: as `DataBound`, with heights at least `h₀`, and a ball of radius `R > r` that does not return.
* `pS`: the glued packet as a state.
* **`step_U`**: at one time the glued packet solves the Schrödinger equation of the lattice up to a state of norm at most `δ` times its own.
* **`follow_U`**: so along a `RayPath` the lattice has a unit state that stays within `(6 δ (t₁ − t₀))^{1/2}` of a multiple of the glued packet.

Used by name: `track_rel`, `residual_eq`, `residual_le_resK`, `pk_time`, `uniform_deriv`, `relE`, `resK` (`Dec30/EinsteinLimit`); `gS_deriv`, `gS_ham`, `gS_size`, `err_rel`, `packet_ge` (this folder).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice
open RH.GravityLaw.EinsteinLimit hiding packet_ge err_rel ratio_le

open scoped Topology ContDiff InnerProductSpace ENNReal

variable {M : ℕ} {ħ : ℝ} {χ : (Fin M → ℂ) → ℝ} {r R B : ℝ}

/-! ## 1. Balls of configurations -/

/-- The configurations within `R` of `q`. -/
def ballH (q : Fin M → ℂ) (R : ℝ) : Set (Fin M → ℍ) := cz ⁻¹' Metric.closedBall q R

theorem isCompact_ballH {q : Fin M → ℂ} (h : ∀ i, R < (q i).im) : IsCompact (ballH q R) := by
  refine (isOpenEmbedding_cz.toIsEmbedding.toIsInducing.isCompact_preimage_iff fun ζ hζ => ?_).2 (isCompact_closedBall q R)
  exact ⟨fun i => ⟨ζ i, by linarith [(im_ball hζ i).1, h i]⟩, rfl⟩

theorem ballH_mono {q : Fin M → ℂ} (h : r ≤ R) : ballH q r ⊆ ballH q R := preimage_mono (Metric.closedBall_subset_closedBall h)

theorem c2_cz {F : (Fin M → ℂ) → ℂ} (hF : ContDiff ℝ 2 F) : C2N fun z => F (cz z) := by
  show ContDiffOn ℝ 2 (exN fun z => F (cz z)) (upN M)
  refine hF.contDiffOn.congr fun ζ hζ => ?_
  obtain ⟨w, rfl⟩ := upN_cases hζ
  rw [exN_cz]

theorem hamH_cz (F : (Fin M → ℂ) → ℂ) (ε : ℝ) (z : Fin M → ℍ) : hamH ε (fun z => F (cz z)) z = ∑ i, lapAt i F z + ε * (coupling z * F (cz z)) := by
  simp only [hamH, lapAt_eq_lapH]

/-- The derivative of the packet in the time. -/
theorem exists_deriv (hχ : Cut r B χ) {u : ℝ → EinsteinLimit.Data M} {u' : EinsteinLimit.Data M} {t₀ : ℝ} (hu : HasDerivAt u u' t₀) :
    ∃ D : (Fin M → ℂ) → ℂ, (∀ ζ, HasDerivAt (fun t => pkF ħ χ (u t) ζ) (D ζ) t₀) ∧ Continuous D ∧ ∀ ζ, ζ ∉ Metric.closedBall (u t₀).2.2.2.2 r → D ζ = 0 := by
  have hΨ := contDiff_pkF_joint (N := M) ħ hχ.smooth
  refine ⟨fun ζ => fderiv ℝ (fun x : EinsteinLimit.Data M × (Fin M → ℂ) => pkF ħ χ x.1 x.2) (u t₀, ζ) (u', 0), fun ζ => ?_, ?_, fun ζ hζ => ?_⟩
  · exact ((hΨ.differentiable one_ne_zero) (u t₀, ζ)).hasFDerivAt.comp_hasDerivAt t₀ (hu.prodMk (hasDerivAt_const t₀ ζ))
  · exact ((hΨ.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  · have h1 : (fun x : EinsteinLimit.Data M × (Fin M → ℂ) => pkF ħ χ x.1 x.2) =ᶠ[𝓝 (u t₀, ζ)] fun _ => 0 := by
      have hc : Continuous fun x : EinsteinLimit.Data M × (Fin M → ℂ) => dist x.2 x.1.2.2.2.2 := by fun_prop
      have hm : r < dist ζ (u t₀).2.2.2.2 := by rw [Metric.mem_closedBall, not_le] at hζ; exact hζ
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (show r < dist (u t₀, ζ).2 (u t₀, ζ).1.2.2.2.2 from hm)] with x hx
      refine pkF_zero ħ hχ x.1 ?_
      rw [Metric.mem_closedBall, not_le]; exact hx
    beta_reduce; rw [h1.fderiv_eq]; simp

/-! ## 2. The glued packet -/

/-- The packet as a function of the configurations. -/
def pC (ħ : ℝ) (χ : (Fin M → ℂ) → ℝ) (u : EinsteinLimit.Data M) : (Fin M → ℍ) → ℂ := fun z => pkF ħ χ u (cz z)

theorem continuous_pC (hχ : Cut r B χ) (u : EinsteinLimit.Data M) : Continuous (pC ħ χ u) := (contDiff_pkF ħ hχ.smooth u).continuous.comp continuous_cz

theorem pC_off (hχ : Cut r B χ) (u : EinsteinLimit.Data M) : ∀ z, z ∉ ballH u.2.2.2.2 r → pC ħ χ u z = 0 := fun _ hz => pkF_zero ħ hχ u hz

section lattice

variable {n : ℕ} {χ : (Fin (n + 1) → ℂ) → ℝ}

/-- **The glued packet as a state of the lattice relabelled together.** -/
def pS (ħ : ℝ) (χ : (Fin (n + 1) → ℂ) → ℝ) (r : ℝ) (u : EinsteinLimit.Data (n + 1)) : HU n := gS (ballH u.2.2.2.2 r) (pC ħ χ u)

/-- The bounds of the data at one time. -/
structure DataU {N : ℕ} (A c r R h₀ C₃ : ℝ) (u u' : EinsteinLimit.Data N) : Prop where
  q : ‖u.2.2.2.2‖ ≤ A
  q' : ‖u'.2.2.2.2‖ ≤ A
  p : ∀ j, |u.2.2.1 j| ≤ A
  M : ∀ j k, ‖u.2.2.2.1 j k‖ ≤ A
  pos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j
  real : u.1.im = 0
  high : ∀ i, h₀ ≤ (u.2.2.2.2 i).im
  stay : NoReturn (ballH u.2.2.2.2 R)
  rem : ∀ ξ : Fin N → ℂ, ‖ξ‖ ≤ r → |rem3 u.2.2.2.2 ξ| ≤ C₃ * ‖ξ‖ ^ 3

theorem pS_size {A c R h₀ C₃ : ℝ} {u u' : EinsteinLimit.Data (n + 1)} (hχ : Cut r B χ) (hrR : r ≤ R) (hRh : R < h₀) (hb : DataU A c r R h₀ C₃ u u') :
    ENNReal.ofReal (‖pS ħ χ r u‖ ^ 2) = size (pC ħ χ u) :=
  gS_size (hb.stay.mono (ballH_mono hrR)) (isCompact_ballH fun i => by linarith [hb.high i]) (continuous_pC hχ u) (pC_off hχ u)

/-- **One time.** -/
theorem step_U {L t A W₀ C₃ c R h₀ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) (hχ : Cut r B χ) (hr : 0 < r) (hr1 : r ≤ 1) (hrR : r < R) (hRh : R < h₀)
    {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {u : ℝ → EinsteinLimit.Data (n + 1)} {u' : EinsteinLimit.Data (n + 1)} (hu : HasDerivAt u u' t)
    (hray : Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1)
    (hA : 1 ≤ A) (hW : 0 ≤ W₀) (hwW : Real.exp (-2 * t) ≤ W₀) (hC : 0 ≤ C₃) (hc : 0 < c) (hb : DataU A c r R h₀ C₃ (u t) u')
    (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ c * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ h₀) (x : HU n) :
    ∃ φ' h E : HU n, HasDerivAt (fun t => pS ħ χ r (u t)) φ' t ∧ φ' = -(Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℝ) : ℂ)) • h + E ∧
      (⟪pS ħ χ r (u t), h⟫_ℂ).im = 0 ∧
      HasDerivAt (fun s => ⟪pS ħ χ r (u s), V s 0 x⟫_ℂ) (⟪φ', V t 0 x⟫_ℂ + -Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℂ) *
        (⟪h, V t 0 x⟫_ℂ - (botU n (eps (gRen (fun _ _ => 1) ħ) n t) : ℂ) * ⟪pS ħ χ r (u t), V t 0 x⟫_ℂ))) t ∧
      ‖E‖ ^ 2 ≤ relE (n + 1) (resK ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) (((n : ℝ) + 1) / (2 * L)) A W₀ C₃ B) c ħ * ‖pS ħ χ r (u t)‖ ^ 2 := by
  have hh : 0 < h₀ := by linarith
  set K := ballH (u t).2.2.2.2 R with hK
  have hKc : IsCompact K := isCompact_ballH fun i => by linarith [hb.high i]
  have hd : NoReturn K := hb.stay
  obtain ⟨D, hD, hDc, hD0⟩ := exists_deriv (ħ := ħ) hχ hu
  have hsub : ballH (u t).2.2.2.2 r ⊆ K := ballH_mono hrR.le
  have hP0 : ∀ z, z ∉ K → pC ħ χ (u t) z = 0 := fun z hz => pC_off hχ (u t) z fun h => hz (hsub h)
  have hPc := continuous_pC (ħ := ħ) hχ (u t)
  have hP2 : C2N (pC ħ χ (u t)) := c2_cz (contDiff_pkF ħ hχ.smooth (u t))
  have hDK : ∀ z, z ∉ K → (fun z => D (cz z)) z = 0 := fun z hz => hD0 _ fun h => hz (hsub h)
  have hDcc : Continuous fun z : Fin (n + 1) → ℍ => D (cz z) := hDc.comp continuous_cz
  -- the state near the time `t`, with the larger ball
  have hq : ContinuousAt (fun t => (u t).2.2.2.2) t := (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt.comp hu.continuousAt
  have near : ∀ᶠ s in 𝓝 t, ballH (u s).2.2.2.2 r ⊆ K := by
    filter_upwards [hq.eventually (Metric.ball_mem_nhds _ (sub_pos.2 hrR))] with s hs z hz
    have hs : dist (u s).2.2.2.2 (u t).2.2.2.2 < R - r := hs
    have hz : dist (cz z) (u s).2.2.2.2 ≤ r := hz
    show dist (cz z) (u t).2.2.2.2 ≤ R
    linarith [dist_triangle (cz z) (u s).2.2.2.2 (u t).2.2.2.2]
  have same : ∀ᶠ s in 𝓝 t, pS ħ χ r (u s) = gS K (pC ħ χ (u s)) := near.mono fun s hs => gS_mono hd hs (pC_off hχ (u s))
  have same0 : pS ħ χ r (u t) = gS K (pC ħ χ (u t)) := same.self_of_nhds
  have hdφ : HasDerivAt (fun t => pS ħ χ r (u t)) (gS K fun z => D (cz z)) t := by
    have h0 : ∀ᶠ s in 𝓝 t, ∀ ζ, ζ ∉ Metric.closedBall (u t).2.2.2.2 R → pkF ħ χ (u s) ζ = 0 := by
      filter_upwards [hq.eventually (Metric.ball_mem_nhds _ (sub_pos.2 hrR))] with s hs ζ hζ
      refine pkF_zero ħ hχ (u s) fun h => hζ ?_
      have hs : dist (u s).2.2.2.2 (u t).2.2.2.2 < R - r := hs
      rw [Metric.mem_closedBall] at h ⊢
      linarith [dist_triangle ζ (u s).2.2.2.2 (u t).2.2.2.2]
    refine (gS_deriv hd hKc (F := fun s => pC ħ χ (u s)) (fun s => continuous_pC hχ (u s)) (near.mono fun s hs z hz => pC_off hχ (u s) z fun h => hz (hs h)) hDcc hDK ?_).congr_of_eventuallyEq same
    intro ε hε
    filter_upwards [uniform_deriv (contDiff_pkF_joint ħ hχ.smooth) hu (isCompact_closedBall _ _) h0 hD ε hε] with s hs z using hs (cz z)
  -- the Hamiltonian
  set e := eps (gRen (fun _ _ => 1) ħ) n t with he
  have he0 : 0 ≤ e := eps_nonneg (gRen (fun _ _ => 1) ħ) n t
  obtain ⟨hdom, hham⟩ := gS_ham hd hKc hP2 hP0 he0
  have hst : stU (gC hd hKc hP2 hP0) = gS K (pC ħ χ (u t)) := stU_gC hd hKc hP2 hP0
  have hHc : Continuous (hamH e (pC ħ χ (u t))) := continuous_hamH hP2 e
  have hH0 : ∀ z, z ∉ K → hamH e (pC ħ χ (u t)) z = 0 := fun z hz => hamH_off hKc hP2 hP0 e hz
  set ρ := rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t with hρ
  have hρ' : ρ = ħ * (((n : ℝ) + 1) / (2 * L)) := by
    rw [hρ, gRen_rate n (by simpa using hħ) hL]; ring
  have hε : e = Real.exp (-2 * t) / ħ ^ 2 := by
    rw [he, gRen_eps n (by simpa using hħ.le), mul_one]
  have hc₀ : 0 ≤ ((n : ℝ) + 1) / (2 * L) := by positivity
  have hKn := resK_nonneg (n := ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ)) (Nat.cast_nonneg _) hc₀ (show 0 ≤ A by linarith) hW hC hχ.B_nonneg
  set E : (Fin (n + 1) → ℍ) → ℂ := fun z => D (cz z) + Complex.I * (ρ : ℂ) * hamH e (pC ħ χ (u t)) z with hE
  have hEc : Continuous E := cont_comb hDcc hHc _
  have hE0 : ∀ z, z ∉ K → E z = 0 := fun z hz => by
    have h1 := hDK z hz
    beta_reduce at h1
    rw [hE]; beta_reduce; rw [h1, hH0 z hz]; simp
  have hEs : gS K E = gS K (fun z => D (cz z)) + (Complex.I * (ρ : ℂ)) • gS K (hamH e (pC ħ χ (u t))) := gS_add_smul hd hKc hDcc hDK hHc hH0 _
  refine ⟨gS K fun z => D (cz z), gS K (hamH e (pC ħ χ (u t))), gS K E, hdφ, by rw [hEs, _root_.neg_smul]; abel, ?_, ?_, ?_⟩
  · have h1 := hamU_real ⟨_, hdom⟩
    rw [hham] at h1
    rw [same0, ← hst]; exact h1
  · obtain ⟨hdom', hsch⟩ := hV.schrodinger 0 x (gC hd hKc hP2 hP0) t
    have e1 : hamU n (eps (gRen (fun _ _ => 1) ħ) n t) ⟨stU (gC hd hKc hP2 hP0), hdom'⟩ = gS K (hamH e (pC ħ χ (u t))) := hham
    rw [e1, hst, ← same0] at hsch
    exact hasDerivAt_inner_weak hdφ (hV.continuous 0 x).continuousAt hsch
  · have hres : ∀ z, ‖E z‖ ≤ if ‖cz z - (u t).2.2.2.2‖ ≤ r then resK ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) (((n : ℝ) + 1) / (2 * L)) A W₀ C₃ B / ħ *
        (‖cz z - (u t).2.2.2.2‖ ^ 3 + ħ * ‖cz z - (u t).2.2.2.2‖) * ‖Complex.exp (Complex.I * phs ħ (u t).1 (u t).2.1 (u t).2.2.1 (u t).2.2.2.1 (cz z - (u t).2.2.2.2))‖ else 0 := fun z => by
      have eD := (hD (cz z)).unique (pk_time ħ (χ := χ) hu.fst hu.snd.fst (fun j => hasDerivAt_pi.1 hu.snd.snd.fst j)
        (fun j k => hasDerivAt_pi.1 (hasDerivAt_pi.1 hu.snd.snd.snd.fst j) k) hu.snd.snd.snd.snd hray.sym hχ.smooth (cz z))
      have e2 := residual_eq hray hħ (u t).1 (u t).2.1 hχ.smooth z
      have hres := residual_le_resK (n + 1) (((n : ℝ) + 1) / (2 * L)) A W₀ C₃ hc₀ hA hW hC hr1 hχ.B_nonneg hχ (Real.exp_pos (-2 * t)).le hwW hħ hħ1 hb.q hb.q' hb.p hb.M hb.rem (cz z)
      rw [hE]; beta_reduce
      rw [show hamH e (pC ħ χ (u t)) z = _ from hamH_cz (pkF ħ χ (u t)) e z, eD, hε, hρ']
      refine le_trans (le_of_eq (congrArg norm e2)) ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right hres (norm_nonneg _)).trans (le_of_eq ?_)
      split_ifs
      · rfl
      · rw [zero_mul]
    have h1 := err_rel hh hχ hr (Nat.le_add_left 1 n) hħ hb.real hc hb.pos hb.high hrN hħr hKn E hres
    rw [← gS_size hd hKc hEc hE0, show (fun z => pkF ħ χ (u t) (cz z)) = pC ħ χ (u t) from rfl, ← gS_size hd hKc hPc hP0, ← ENNReal.ofReal_mul (by positivity), ← same0] at h1
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1).trans (le_of_eq ?_)
    rw [relE]

/-- **Along a `RayPath` with bounded data the lattice relabelled together follows the packet**, with the relative error `δ`; at the start the state is the packet, of norm one. -/
theorem follow_U {L t₀ t₁ A W₀ C₃ c R h₀ δ : ℝ} (hL : 0 < L) (h01 : t₀ ≤ t₁) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) (hχ : Cut r B χ) (hr : 0 < r) (hr1 : r ≤ 1) (hrR : r < R) (hRh : R < h₀)
    {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {u : ℝ → EinsteinLimit.Data (n + 1)}
    (hA : 1 ≤ A) (hW : 0 ≤ W₀) (hC : 0 ≤ C₃) (hc : 0 < c)
    (hray : ∀ t ∈ Icc t₀ t₁, ∃ u' : EinsteinLimit.Data (n + 1), HasDerivAt u u' t ∧
      Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1 ∧ DataU A c r R h₀ C₃ (u t) u' ∧ Real.exp (-2 * t) ≤ W₀)
    (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ c * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ h₀)
    (hδ : 0 ≤ δ) (hδE : relE (n + 1) (resK ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) (((n : ℝ) + 1) / (2 * L)) A W₀ C₃ B) c ħ ≤ δ ^ 2) :
    ∃ x : HU n, ‖x‖ = 1 ∧ (0 < ‖pS ħ χ r (u t₀)‖ ∧ V t₀ 0 x = ((‖pS ħ χ r (u t₀)‖⁻¹ : ℝ) : ℂ) • pS ħ χ r (u t₀)) ∧ ∀ t ∈ Icc t₀ t₁, ∃ α : ℂ, ‖V t 0 x - α • pS ħ χ r (u t)‖ ^ 2 ≤ 6 * δ * (t₁ - t₀) := by
  have hh : 0 < h₀ := by linarith
  set φ : ℝ → HU n := fun t => pS ħ χ r (u t) with hφ
  have hne : ∀ t ∈ Icc t₀ t₁, φ t ≠ 0 := fun t ht h0 => by
    obtain ⟨u', -, -, hb, -⟩ := hray t ht
    have h1 := packet_ge hh hχ hr (Nat.le_add_left 1 n) hħ hb.real hc hb.pos hb.high hrN hħr
    have h2 : ‖pS ħ χ r (u t)‖ = 0 := by rw [show pS ħ χ r (u t) = φ t from rfl, h0, norm_zero]
    have h5 := pS_size (ħ := ħ) hχ hrR.le hRh hb
    rw [h2] at h5
    rw [show (fun z => pkF ħ χ (u t) (cz z)) = pC ħ χ (u t) from rfl, ← h5] at h1
    have h4 : ENNReal.ofReal (Real.exp (-2 * (u t).2.1.im)) * gI (qF (u t).2.2.2.1) (1 / ħ) = 0 := by simpa using h1
    exact (gI_pos (isForm2_qF hc hb.pos) (1 / ħ)).ne' ((mul_eq_zero.1 h4).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have ht₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 h01
  have hφ0 : 0 < ‖φ t₀‖ := norm_pos_iff.2 (hne t₀ ht₀)
  set y₀ : HU n := ((‖φ t₀‖⁻¹ : ℝ) : ℂ) • φ t₀ with hy₀
  have ny₀ : ‖y₀‖ = 1 := by rw [hy₀, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hφ0.ne']
  have hinit : V t₀ 0 (V 0 t₀ y₀) = ((‖φ t₀‖⁻¹ : ℝ) : ℂ) • φ t₀ := by
    have e := congrArg (fun S : HU n ≃ₗᵢ[ℂ] HU n => S y₀) (hV.comp t₀ 0 t₀)
    rw [hV.refl] at e
    exact e
  refine ⟨V 0 t₀ y₀, by rw [LinearIsometryEquiv.norm_map, ny₀], ⟨hφ0, hinit⟩, fun t ht => ?_⟩
  have step : ∀ s : ℝ, ∃ φ' h E : HU n, s ∈ Icc t₀ t₁ → HasDerivAt φ φ' s ∧ φ' = -(Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s : ℝ) : ℂ)) • h + E ∧
      (⟪φ s, h⟫_ℂ).im = 0 ∧
      HasDerivAt (fun r => ⟪φ r, V r 0 (V 0 t₀ y₀)⟫_ℂ) (⟪φ', V s 0 (V 0 t₀ y₀)⟫_ℂ + -Complex.I * ((rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s : ℂ) *
        (⟪h, V s 0 (V 0 t₀ y₀)⟫_ℂ - (botU n (eps (gRen (fun _ _ => 1) ħ) n s) : ℂ) * ⟪φ s, V s 0 (V 0 t₀ y₀)⟫_ℂ))) s ∧
      ‖E‖ ≤ δ * ‖φ s‖ := fun s => by
    by_cases hs : s ∈ Icc t₀ t₁
    · obtain ⟨u', hu', hr', hb, hw⟩ := hray s hs
      obtain ⟨φ', h, E, h1, h2, h3, h4, h5⟩ := step_U hL hħ hħ1 hχ hr hr1 hrR hRh hV hu' hr' hA hW hw hC hc hb hħr hrN (V 0 t₀ y₀)
      refine ⟨φ', h, E, fun _ => ⟨h1, h2, h3, h4, ?_⟩⟩
      refine le_of_sq_le_sq (h5.trans ?_) (by positivity)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hδE (sq_nonneg _)
    · exact ⟨0, 0, 0, fun h => absurd h hs⟩
  choose φ' h E hstep using step
  exact track_rel (φ := φ) (φ' := φ') (h := h) (R := E) (y := fun s => V s 0 (V 0 t₀ y₀)) (ρ := fun s => rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s)
    (l := fun s => botU n (eps (gRen (fun _ _ => 1) ħ) n s)) (fun s hs => (hstep s hs).1) (fun s hs => (hstep s hs).2.1) (fun s hs => (hstep s hs).2.2.1)
    (fun s hs => (hstep s hs).2.2.2.1) (fun s => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ny₀]) hδ
    (fun s hs => (hstep s hs).2.2.2.2) hne hinit ht

end lattice

end RH.GravityLaw.UnfoldedLimit

#print axioms RH.GravityLaw.UnfoldedLimit.step_U
#print axioms RH.GravityLaw.UnfoldedLimit.follow_U
