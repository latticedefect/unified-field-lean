import Vendor.Whole.Dec30.EinsteinLimit.OnlyEnergy
import Vendor.Whole.Dec30.EinsteinLimit.OnlyFlux

/-!
# The energies of a slow curve at one time, and the term of the bonds

* `Slow.deriv`: a linear map along a slow curve is differentiable. `energyN_toQ`: the energy of a function of the core as integrals.
* `Snap`: what is used of a slow curve at one time. `Slow.snap` gives it from `Slow`.
* **`Snap.far_energy`**: the energy far from the path is at most twice the part of the state that is far, times the norm of the Hamiltonian, up to `(ħ m)²/ρ²`.
* **`Snap.flux`**: the bond term of the current is `∫ h' ⟨k(w), w_θ⟩` up to the errors. `flux_near` is used near the path, `flux_all` far from it.
* `Path.cont_int`: the integrals round the circle are continuous in the time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-! ## Step 1: tools -/

section tools

variable {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)}

/-- A linear map along a slow curve. -/
theorem Slow.deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (hS : Slow T L ħ n σ τ V y k μ s η E F F') (A : Core (n + 1) →ₗ[ℂ] G) :
    (∀ t ∈ Icc σ τ, HasDerivWithinAt (fun t => A (F t)) (A (F' t)) (Icc σ τ) t) ∧ ContinuousOn (fun t => A (F' t)) (Icc σ τ) := by
  obtain ⟨M, J, c, c', h1, h2, h3⟩ := hS.waves
  have e1 : ∀ t, A (F t) = ∑ i ∈ Finset.range M, c i t • A (T.waveC (J i)) := fun t => by rw [h1, map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have e2 : ∀ t, A (F' t) = ∑ i ∈ Finset.range M, c' i t • A (T.waveC (J i)) := fun t => by rw [h2, map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  constructor
  · intro t ht
    simp only [e1, e2]
    exact HasDerivWithinAt.fun_sum fun i _ => ((h3 i).1 t ht).smul_const _
  · simp only [e2]
    exact continuousOn_finsetSum _ fun i _ => (h3 i).2.smul continuousOn_const

theorem Slow.mem_span (hS : Slow T L ħ n σ τ V y k μ s η E F F') (t : ℝ) : F t ∈ Submodule.span ℂ (range (T.waveC (N := n + 1))) := by
  obtain ⟨M, J, c, c', h1, h2, h3⟩ := hS.waves
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end tools

theorem norm_cv_sq (c : Comp N) (F : Core N) : ‖cv c F‖ ^ 2 = ∫ z, ‖comp F.1 c z‖ ^ 2 ∂muN N ∧ Integrable (fun z => ‖comp F.1 c z‖ ^ 2) (muN N) := norm_sq_int (cv_ae c F)

theorem int_grad2 (F : Core N) (j : Fin N) : Integrable (grad2 F j) (muN N) := (norm_cv_sq _ F).2.add (norm_cv_sq _ F).2

theorem g2_nonneg (F : Core N) (j : Fin N) (z : Fin N → ℍ) : 0 ≤ grad2 F j z := by unfold grad2; positivity

theorem int_F (F : Core N) : Integrable (fun z => ‖F.1 (cz z)‖ ^ 2) (muN N) := (norm_cv_sq none F).2

theorem norm_F_sq (F : Core N) : ‖cv none F‖ ^ 2 = ∫ z, ‖F.1 (cz z)‖ ^ 2 ∂muN N := (norm_cv_sq none F).1

/-- The bonds times the square of a function of the core are integrable. -/
theorem int_VF (F : Core N) : Integrable (fun z => coupling z * ‖F.1 (cz z)‖ ^ 2) (muN N) := by
  have h : ∀ j : Fin N, Integrable (fun z => ManyPoints.gap j z ^ 2 * ‖F.1 (cz z)‖ ^ 2) (muN N) := fun j => by
    have := (norm_sq_int (gv_ae F j)).2
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine (integrable_finsetSum _ fun j (_ : j ∈ Finset.univ) => h j).congr (ae_of_all _ fun z => ?_)
  simp only [coupling, Finset.sum_mul]

theorem energyN_toQ (ε : ℝ) (F : Core N) : energyN N ε (toQ F) = ∑ j, ∫ z, grad2 F j z ∂muN N + ε * ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
  have e1 : ∀ j, ∫ z, grad2 F j z ∂muN N = ‖cv (some (j, true)) F‖ ^ 2 + ‖cv (some (j, false)) F‖ ^ 2 := fun j => by
    rw [(norm_cv_sq _ F).1, (norm_cv_sq _ F).1, ← integral_add (norm_cv_sq _ F).2 (norm_cv_sq _ F).2]; rfl
  simp only [e1]
  have e2 : ∫ z, coupling z * ‖embN N (toQ F) z‖ ^ 2 ∂muN N = ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
    refine integral_congr_ae ?_
    filter_upwards [cv_ae none F] with z hz
    show coupling z * ‖cv none F z‖ ^ 2 = _
    rw [hz]; rfl
  rw [energyN, e2]; rfl

/-- The part of a function of the core on a set. -/
theorem norm_ind_sq {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) (F : Core N) : ‖indV hA (cv none F)‖ ^ 2 = ∫ z in A, ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
  have h : (indV hA (cv none F) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] A.indicator fun z => F.1 (cz z) := by
    filter_upwards [indV_ae hA (cv none F), cv_ae none F] with z h1 h2
    rw [h1]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem hz, h2]; rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [(norm_sq_int h).1, ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp

theorem norm_ind_le {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) (f : HN N) : ‖indV hA f‖ ≤ ‖f‖ := by
  have := norm_split hA f
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖f - indV hA f‖]) (norm_nonneg _)

/-- The points of the path at the time `t`. -/
def smp' (L : ℝ) (n : ℕ) (w : ℝ × ℝ → ℂ) (t : ℝ) : Fin (n + 1) → ℂ := fun j => w (t, j * (L / ((n : ℝ) + 1)))

theorem far_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (q : Fin N → ℂ) : far ρ' q ⊆ far ρ q := fun _ ⟨j, hj⟩ => ⟨j, h.trans hj⟩


/-! ## Step 2: the energies of a slow curve at one time -/

/-- What is used of a slow curve at one time: `r = ħ c₀` the rate, `W = e^{−2t}`. The numbers: `f` the part of the state far from the path, `S` the norm of the Hamiltonian. -/
structure Snap (L ħ : ℝ) (n : ℕ) (t : ℝ) (q : Fin (n + 1) → ℂ) (ρ : ℝ) (F : Core (n + 1)) (E f S : ℝ) : Prop where
  unit : ‖cv none F‖ ≤ 1
  kin : ħ ^ 2 * dens₀ L n * ∑ j, ∫ z, grad2 F j z ∂muN (n + 1) ≤ E
  pot : dens₀ L n * Real.exp (-2 * t) * ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) ≤ E
  part : ‖indV (measurableSet_far (ρ / 2) q) (cv none F)‖ ≤ f
  ham : ħ ^ 2 * dens₀ L n * ‖hamF (Real.exp (-2 * t) / ħ ^ 2) F‖ ≤ S

theorem dens₀_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < dens₀ L n := by unfold dens₀; positivity

theorem sum_grad2_nonneg (F : Core N) : 0 ≤ ∑ j, ∫ z, grad2 F j z ∂muN N := Finset.sum_nonneg fun j _ => integral_nonneg fun z => g2_nonneg F j z

theorem VF_nonneg (F : Core N) (z : Fin N → ℍ) : 0 ≤ coupling z * ‖F.1 (cz z)‖ ^ 2 := mul_nonneg (ManyPoints.coupling_nonneg N z) (by positivity)

theorem Slow.snap {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)}
    (hS : Slow T L ħ n σ τ V y k μ s η E F F') {t : ℝ} (ht : t ∈ Icc σ τ) (q : Fin (n + 1) → ℂ) (ρ : ℝ) {e : ℝ} (he : ‖indV (measurableSet_far (ρ / 2) q) (V t σ y)‖ ≤ e) :
    Snap L ħ n t q ρ (F t) (E + η) (e + (√(k / μ) + η)) (√(k * μ) + s + η) := by
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hρ : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ ^ 2 * dens₀ L n := by rw [gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  have h1 := hS.energy t ht
  have h2 := hS.slow t ht
  rw [hε, hρ] at h1 h2
  rw [energyN_toQ, mul_add] at h1
  have k1 : 0 ≤ ħ ^ 2 * dens₀ L n * ∑ j, ∫ z, grad2 (F t) j z ∂muN (n + 1) := mul_nonneg (by have := dens₀_pos hL n; positivity) (sum_grad2_nonneg _)
  have k2 : ħ ^ 2 * dens₀ L n * (Real.exp (-2 * t) / ħ ^ 2 * ∫ z, coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1)) = dens₀ L n * Real.exp (-2 * t) * ∫ z, coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := by
    field_simp
  have k3 : 0 ≤ dens₀ L n * Real.exp (-2 * t) * ∫ z, coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := mul_nonneg (by have := dens₀_pos hL n; positivity) (integral_nonneg fun z => VF_nonneg _ z)
  rw [k2] at h1
  refine ⟨hS.unit t ht, by linarith, by linarith, ?_, h2⟩
  have e1 : cv none (F t) = V t σ y + (cv none (F t) - V t σ y) := by abel
  rw [e1, map_add]
  exact (norm_add_le _ _).trans (add_le_add he ((norm_ind_le _ _).trans (hS.near t ht)))

theorem Snap.far_le {L ħ t ρ E f S : ℝ} {n : ℕ} {q : Fin (n + 1) → ℂ} {F : Core (n + 1)} (hS : Snap L ħ n t q ρ F E f S) (hρ : 0 < ρ) : ‖indV (measurableSet_far ρ q) (cv none F)‖ ^ 2 ≤ f := by
  have h1 : ‖indV (measurableSet_far ρ q) (cv none F)‖ ^ 2 ≤ ‖indV (measurableSet_far (ρ / 2) q) (cv none F)‖ ^ 2 := by
    rw [norm_ind_sq, norm_ind_sq]
    exact setIntegral_mono_set (int_F F).integrableOn (ae_of_all _ fun z => by positivity) (far_mono (by linarith) q).eventuallyLE
  have h2 := (norm_ind_le (measurableSet_far (ρ / 2) q) (cv none F)).trans hS.unit
  have h3 := hS.part
  nlinarith [norm_nonneg (indV (measurableSet_far (ρ / 2) q) (cv none F))]

/-- **The energy far from the path, in the units of the classical lattice.** -/
theorem Snap.far_energy {A : ℝ} (hA : 1 ≤ A) {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ħ t ρ E f S : ℝ} {n : ℕ} {q : Fin (n + 1) → ℂ} {F : Core (n + 1)}, Snap L ħ n t q ρ F E f S → 0 < ħ → 0 < ρ → ρ ≤ 1 → 0 ≤ f → (∀ j, |(q j).im| ≤ A) →
    ħ ^ 2 * dens₀ L n * ∑ j, ∫ z in far ρ q, grad2 F j z ∂muN (n + 1) + dens₀ L n * Real.exp (-2 * t) * ∫ z in far ρ q, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) ≤
      2 * (f * S) + C * (ħ ^ 2 * ((n : ℝ) + 1) ^ 2 / ρ ^ 2) := by
  obtain ⟨C, hC, h⟩ := energy_far hA
  refine ⟨C / L, by positivity, fun {ħ t ρ E f S n q F} hS hħ hρ hρ1 hf hq => ?_⟩
  have h1 := h F q hρ hρ1 (show 0 ≤ Real.exp (-2 * t) / ħ ^ 2 by positivity) hq
  have hd := dens₀_pos hL n
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ħ ^ 2 * dens₀ L n by positivity)
  have e1 : ħ ^ 2 * dens₀ L n * (∑ j, ∫ z in far ρ q, grad2 F j z ∂muN (n + 1) + Real.exp (-2 * t) / ħ ^ 2 * ∫ z in far ρ q, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) =
      ħ ^ 2 * dens₀ L n * ∑ j, ∫ z in far ρ q, grad2 F j z ∂muN (n + 1) + dens₀ L n * Real.exp (-2 * t) * ∫ z in far ρ q, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) := by field_simp
  rw [e1] at h2
  refine h2.trans ?_
  have hS0 : 0 ≤ ħ ^ 2 * dens₀ L n * ‖hamF (Real.exp (-2 * t) / ħ ^ 2) F‖ := by positivity
  have k1 : ‖indV (measurableSet_far (ρ / 2) q) (cv none F)‖ * (ħ ^ 2 * dens₀ L n * ‖hamF (Real.exp (-2 * t) / ħ ^ 2) F‖) ≤ f * S := mul_le_mul hS.part hS.ham hS0 hf
  have k2 : ‖cv none F‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hS.unit
  have k3 : ħ ^ 2 * dens₀ L n * (C * ((n + 1 : ℕ) : ℝ) / ρ ^ 2 * ‖cv none F‖ ^ 2) ≤ ħ ^ 2 * dens₀ L n * (C * ((n + 1 : ℕ) : ℝ) / ρ ^ 2 * 1) := by gcongr
  have k4 : ħ ^ 2 * dens₀ L n * (C * ((n + 1 : ℕ) : ℝ) / ρ ^ 2 * 1) = C / L * (ħ ^ 2 * ((n : ℝ) + 1) ^ 2 / ρ ^ 2) / 2 := by rw [dens₀]; push_cast; field_simp
  rw [k4] at k3
  calc _ = 2 * (‖indV (measurableSet_far (ρ / 2) q) (cv none F)‖ * (ħ ^ 2 * dens₀ L n * ‖hamF (Real.exp (-2 * t) / ħ ^ 2) F‖)) + 2 * (ħ ^ 2 * dens₀ L n * (C * ((n + 1 : ℕ) : ℝ) / ρ ^ 2 * ‖cv none F‖ ^ 2)) := by ring
    _ ≤ _ := by linarith


/-! ## Step 3: the term of the bonds -/

/-- A continuous function on the slab of a path is bounded, for all times and all points of the circle. -/
theorem slab_bound {L σ τ : ℝ} {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc σ τ ×ˢ univ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc σ τ, ∀ θ ∈ Icc (0 : ℝ) L, |f t θ| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc σ τ ×ˢ Icc (0 : ℝ) L)).exists_bound_of_continuousOn (hf.mono (prod_mono_right (subset_univ _)))
  exact ⟨max C 0, le_max_right _ _, fun t ht θ hθ => (hC (t, θ) ⟨ht, hθ⟩).trans (le_max_left _ _)⟩

theorem Path.im_pos {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {t : ℝ} (ht : t ∈ Icc σ τ) (θ : ℝ) : 0 < (w (t, θ)).im := (hw.inside t ht θ).2.2.2

theorem Path.cont {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) : ContinuousOn w (Icc σ τ ×ˢ univ) := fun r hr => (hw.smooth r hr.1).continuousAt.continuousWithinAt

theorem Path.cont_deriv {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (v : ℝ × ℝ) : ContinuousOn (fun r => fderiv ℝ w r v) (Icc σ τ ×ˢ univ) := fun r hr =>
  (((hw.smooth r hr.1).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt

theorem Path.cont_cur {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (α β : ℝ) (v : ℝ × ℝ) : ContinuousOn (fun r : ℝ × ℝ => cur α β (w r) (fderiv ℝ w r v)) (Icc σ τ ×ˢ univ) := by
  have h1 := hw.cont
  have h2 := hw.cont_deriv v
  unfold cur
  refine ContinuousOn.div (Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul h1))).mul h2)) ((Complex.continuous_im.comp_continuousOn h1).pow 2) fun r hr => ?_
  exact pow_ne_zero 2 (hw.im_pos hr.1 r.2).ne'

/-- The two integrals round the circle are continuous in the time. -/
theorem Path.cont_int {L σ τ : ℝ} (hL : 0 < L) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (α β : ℝ) (v : ℝ × ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun t => ∫ θ in (0 : ℝ)..L, f θ * cur α β (w (t, θ)) (fderiv ℝ w (t, θ) v)) (Icc σ τ) := by
  have h : ContinuousOn (fun p : ℝ × ℝ => f p.2 * cur α β (w p) (fderiv ℝ w p v)) (Icc σ τ ×ˢ univ) := (hf.comp continuous_snd).continuousOn.mul (hw.cont_cur α β v)
  obtain ⟨C, -, hC⟩ := slab_bound (L := L) (f := fun t θ => f θ * cur α β (w (t, θ)) (fderiv ℝ w (t, θ) v)) h
  intro t ht
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : Continuous fun θ : ℝ => f θ * cur α β (w (s, θ)) (fderiv ℝ w (s, θ) v) := continuousOn_univ.1 (h.comp (f := fun θ : ℝ => (s, θ)) (by fun_prop) fun θ _ => ⟨hs, mem_univ _⟩)
    exact this.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ fun θ hθ => by rw [uIoc_of_le hL.le] at hθ; exact hC s hs θ (Ioc_subset_Icc_self hθ)
  · exact ae_of_all _ fun θ _ => (h (t, θ) ⟨ht, mem_univ _⟩).comp (f := fun s : ℝ => (s, θ)) (by fun_prop : Continuous fun s : ℝ => (s, θ)).continuousWithinAt fun s hs => ⟨hs, mem_univ _⟩

theorem continuous_fderiv_cpl {v : Fin N → ℂ → ℂ} (hv : ∀ j, Continuous (v j)) : Continuous fun z : Fin N → ℍ => fderiv ℝ cpl (cz z) (fun j => v j (z j)) := by
  have h1 : ContinuousOn (fderiv ℝ (cpl (N := N))) (upN N) := ((contDiffOn_cpl (n := 1) one_ne_zero).continuousOn_fderiv_of_isOpen isOpen_upN le_rfl)
  have h2 : Continuous fun z : Fin N → ℍ => cz z := continuous_pi fun i => UpperHalfPlane.continuous_coe.comp (continuous_apply i)
  exact (h1.comp_continuous h2 fun z => cz_mem z).clm_apply (continuous_pi fun j => (hv j).comp (UpperHalfPlane.continuous_coe.comp (continuous_apply j)))

theorem continuous_vf {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) : Continuous (vf χ α β) := hχ.smooth.continuous.smul (by fun_prop)

/-- The weights of the test function at the points. -/
def wts (L : ℝ) (n : ℕ) (h : Test L) (j : Fin (n + 1)) : ℝ := h.1 (j * (L / ((n : ℝ) + 1)))

/-- The bond term of the current, in the units of the classical lattice. -/
def bt (L : ℝ) (n : ℕ) (χ : ℂ → ℝ) (α β : ℝ) (h : Test L) (z : Fin (n + 1) → ℍ) : ℝ := dens₀ L n * fderiv ℝ cpl (cz z) fun j => wts L n h j • vf χ α β (z j)

set_option maxHeartbeats 1600000 in
theorem Snap.flux {L σ τ : ℝ} (hL : 0 < L) (hστ : σ ≤ τ) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U) (α β : ℝ) (h : Test L) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ {ħ t ρ E f S : ℝ} {n : ℕ} {F : Core (n + 1)}, t ∈ Icc σ τ → Snap L ħ n t (smp' L n w t) ρ F E f S → 1 ≤ n → 0 < ρ → ρ ≤ ρ₀ → 0 ≤ E →
      |∫ z, bt L n χ α β h z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) - ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤
        C * ((ρ + 1 / ((n : ℝ) + 1)) * (1 + E) + f + dens₀ L n * Real.exp (-2 * t) * ∫ z in far ρ (smp' L n w t), coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) + (1 - ‖cv none F‖ ^ 2)) := by
  obtain ⟨C₆, ρ₀, hC₆, hρ₀, h6⟩ := flux_near hL hστ hw hχ hU α β h
  obtain ⟨C₇, hC₇, h7⟩ := flux_all hL hχ α β h
  have hD : Continuous (Test.D h).1 := (Test.D h).2.1.continuous
  obtain ⟨I₀, hI₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.cont_int hL α β (0, 1) hD)
  have hI0 : 0 ≤ I₀ := (norm_nonneg _).trans (hI₀ σ ⟨le_rfl, hστ⟩)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (2 * τ) := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ Real.exp_pos _
  refine ⟨C₆ * (1 + X) + (C₇ + I₀) * (1 + X) + I₀, ρ₀, by positivity, hρ₀, fun {ħ t ρ E f S n F} ht hS hn hρ hρρ hE => ?_⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ)) := ⟨_, rfl⟩
  have hIb : |I| ≤ I₀ := hI ▸ hI₀ t ht
  rw [← hI]
  have hd := dens₀_pos hL n
  obtain ⟨A, hA⟩ : ∃ A : Set (Fin (n + 1) → ℍ), A = far ρ (smp' L n w t) := ⟨_, rfl⟩
  have hAm : MeasurableSet A := hA ▸ measurableSet_far ρ _
  rw [← hA]
  have iF := int_F F
  have iV := int_VF F
  have hbt : Continuous (bt L n χ α β h) := continuous_const.mul (continuous_fderiv_cpl fun j => (continuous_vf hχ α β).const_smul (wts L n h j))
  -- the bound at almost every configuration
  obtain ⟨g, hg⟩ : ∃ g : (Fin (n + 1) → ℍ) → ℝ, g = fun z => C₆ * (ρ + 1 / ((n : ℝ) + 1)) * (‖F.1 (cz z)‖ ^ 2 + dens₀ L n * (coupling z * ‖F.1 (cz z)‖ ^ 2)) +
      A.indicator (fun z => (C₇ + I₀) * (‖F.1 (cz z)‖ ^ 2 + dens₀ L n * (coupling z * ‖F.1 (cz z)‖ ^ 2))) z := ⟨_, rfl⟩
  have iS : Integrable (fun z => ‖F.1 (cz z)‖ ^ 2 + dens₀ L n * (coupling z * ‖F.1 (cz z)‖ ^ 2)) (muN (n + 1)) := iF.add (iV.const_mul _)
  have ig : Integrable g (muN (n + 1)) := hg ▸ (iS.const_mul _).add ((iS.const_mul _).indicator hAm)
  have hpt : ∀ᵐ z ∂muN (n + 1), ‖(bt L n χ α β h z - I) * ‖F.1 (cz z)‖ ^ 2‖ ≤ g z := by
    filter_upwards [ae_mem_tile (n + 1)] with z hz
    have hV : 0 ≤ dens₀ L n * coupling z := mul_nonneg hd.le (ManyPoints.coupling_nonneg _ z)
    have hF0 : 0 ≤ ‖F.1 (cz z)‖ ^ 2 := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hF0, hg]
    simp only
    have hC6 : 0 ≤ C₆ * (ρ + 1 / ((n : ℝ) + 1)) := by positivity
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA]
      have a1 : |bt L n χ α β h z - I| ≤ (C₇ + I₀) * (1 + dens₀ L n * coupling z) := by
        have b1 := h7 n z hn hz
        have b2 := abs_sub (bt L n χ α β h z) I
        have b3 : |bt L n χ α β h z| ≤ C₇ * (1 + dens₀ L n * coupling z) := b1
        have b4 : 0 ≤ I₀ * (dens₀ L n * coupling z) := mul_nonneg hI0 hV
        linarith
      have a2 := mul_le_mul_of_nonneg_right a1 hF0
      have a3 : 0 ≤ C₆ * (ρ + 1 / ((n : ℝ) + 1)) * (‖F.1 (cz z)‖ ^ 2 + dens₀ L n * (coupling z * ‖F.1 (cz z)‖ ^ 2)) := by
        have : 0 ≤ dens₀ L n * (coupling z * ‖F.1 (cz z)‖ ^ 2) := by rw [← mul_assoc]; exact mul_nonneg hV hF0
        positivity
      linarith
    · rw [indicator_of_notMem hzA, add_zero]
      have a0 : ∀ j : Fin (n + 1), ‖(z j : ℂ) - w (t, j * (L / ((n : ℝ) + 1)))‖ ≤ ρ := fun j => by
        by_contra hc
        exact hzA (hA ▸ ⟨j, (not_le.1 hc).le⟩)
      have a1 : |bt L n χ α β h z - I| ≤ C₆ * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) := by rw [hI]; exact h6 t ht n z ρ hn hρρ a0
      have a2 := mul_le_mul_of_nonneg_right a1 hF0
      linarith
  have ib : Integrable (fun z => bt L n χ α β h z * ‖F.1 (cz z)‖ ^ 2) (muN (n + 1)) := by
    have h1 : Integrable (fun z => (bt L n χ α β h z - I) * ‖F.1 (cz z)‖ ^ 2) (muN (n + 1)) := ig.mono' (((hbt.sub continuous_const).aestronglyMeasurable).mul iF.aestronglyMeasurable) hpt
    refine (h1.add (iF.const_mul I)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]; ring
  have e1 : ∫ z, bt L n χ α β h z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) - I = ∫ z, (bt L n χ α β h z - I) * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) - I * (1 - ‖cv none F‖ ^ 2) := by
    have : ∫ z, (bt L n χ α β h z - I) * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) = ∫ z, bt L n χ α β h z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) - I * ‖cv none F‖ ^ 2 := by
      rw [norm_F_sq, ← integral_const_mul, ← integral_sub ib (iF.const_mul I)]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
    rw [this]; ring
  have h1 := norm_integral_le_of_norm_le ig hpt
  rw [Real.norm_eq_abs] at h1
  -- the integral of the bound
  obtain ⟨Vt, hVt⟩ : ∃ v : ℝ, v = dens₀ L n * ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) := ⟨_, rfl⟩
  obtain ⟨Vf, hVf⟩ : ∃ v : ℝ, v = dens₀ L n * ∫ z in A, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) := ⟨_, rfl⟩
  have e2 : ∫ z, g z ∂muN (n + 1) = C₆ * (ρ + 1 / ((n : ℝ) + 1)) * (‖cv none F‖ ^ 2 + Vt) + (C₇ + I₀) * (‖indV hAm (cv none F)‖ ^ 2 + Vf) := by
    rw [hg, integral_add (iS.const_mul _) ((iS.const_mul _).indicator hAm), integral_const_mul, integral_indicator hAm, integral_const_mul, integral_add iF (iV.const_mul _), integral_const_mul,
      integral_add iF.integrableOn (iV.const_mul _).integrableOn, integral_const_mul, ← norm_F_sq, ← norm_ind_sq hAm, hVt, hVf]
  rw [e2] at h1
  have hXt : Real.exp (2 * t) ≤ X := hX ▸ Real.exp_le_exp.2 (by linarith [ht.2])
  have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
  have hVt0 : 0 ≤ Vt := hVt ▸ mul_nonneg hd.le (integral_nonneg fun z => VF_nonneg F z)
  have hVf0 : 0 ≤ Vf := hVf ▸ mul_nonneg hd.le (setIntegral_nonneg hAm fun z _ => VF_nonneg F z)
  have k1 : Vt ≤ E * X := by
    have a1 : Real.exp (-2 * t) * Vt ≤ E := by rw [hVt]; linarith [hS.pot]
    calc Vt = Real.exp (2 * t) * (Real.exp (-2 * t) * Vt) := by rw [← mul_assoc, mul_comm (Real.exp (2 * t)), hexp, one_mul]
      _ ≤ X * E := mul_le_mul hXt a1 (by positivity) hX0.le
      _ = _ := mul_comm _ _
  obtain ⟨Pf, hPf⟩ : ∃ v : ℝ, v = dens₀ L n * Real.exp (-2 * t) * ∫ z in A, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) := ⟨_, rfl⟩
  have k2 : Vf ≤ Pf * X := by
    have a1 : Pf = Real.exp (-2 * t) * Vf := by rw [hPf, hVf]; ring
    calc Vf = Real.exp (2 * t) * Pf := by rw [a1, ← mul_assoc, mul_comm (Real.exp (2 * t)), hexp, one_mul]
      _ ≤ X * Pf := mul_le_mul_of_nonneg_right hXt (by rw [a1]; positivity)
      _ = _ := mul_comm _ _
  have hPf0 : 0 ≤ Pf := hPf ▸ mul_nonneg (by positivity) (setIntegral_nonneg hAm fun z _ => VF_nonneg F z)
  rw [← hPf]
  have hf0 : 0 ≤ f := (norm_nonneg _).trans hS.part
  have k3 : ‖indV hAm (cv none F)‖ ^ 2 ≤ f := by subst hA; exact hS.far_le hρ
  have k4 : ‖cv none F‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hS.unit
  have hR : 0 ≤ ρ + 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = ρ + 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hRd] at h1 hR ⊢
  have a1 : C₆ * R * (‖cv none F‖ ^ 2 + Vt) ≤ C₆ * (1 + X) * (R * (1 + E)) := by
    have : ‖cv none F‖ ^ 2 + Vt ≤ (1 + X) * (1 + E) := by nlinarith [mul_nonneg hX0.le hE]
    calc _ ≤ C₆ * R * ((1 + X) * (1 + E)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have a2 : (C₇ + I₀) * (‖indV hAm (cv none F)‖ ^ 2 + Vf) ≤ (C₇ + I₀) * (1 + X) * (f + Pf) := by
    have : ‖indV hAm (cv none F)‖ ^ 2 + Vf ≤ (1 + X) * (f + Pf) := by nlinarith [mul_nonneg hX0.le hf0]
    calc _ ≤ (C₇ + I₀) * ((1 + X) * (f + Pf)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have a3 : |I * (1 - ‖cv none F‖ ^ 2)| ≤ I₀ * (1 - ‖cv none F‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - ‖cv none F‖ ^ 2 by linarith)]
    exact mul_le_mul_of_nonneg_right hIb (by linarith)
  rw [e1]
  have b1 := abs_sub (∫ z, (bt L n χ α β h z - I) * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) (I * (1 - ‖cv none F‖ ^ 2))
  have c1 : 0 ≤ R * (1 + E) := by positivity
  have c2 : 0 ≤ f + Pf := by positivity
  have c3 : 0 ≤ 1 - ‖cv none F‖ ^ 2 := by linarith
  have p1 : 0 ≤ C₆ * (1 + X) := by positivity
  have p2 : 0 ≤ (C₇ + I₀) * (1 + X) := by positivity
  calc _ ≤ C₆ * (1 + X) * (R * (1 + E)) + (C₇ + I₀) * (1 + X) * (f + Pf) + I₀ * (1 - ‖cv none F‖ ^ 2) := by linarith
    _ ≤ _ := by
      obtain ⟨u, hu⟩ : ∃ u, u = R * (1 + E) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = f + Pf := ⟨_, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, x = 1 - ‖cv none F‖ ^ 2 := ⟨_, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p, p = C₆ * (1 + X) := ⟨_, rfl⟩
      obtain ⟨p', hp'⟩ : ∃ p', p' = (C₇ + I₀) * (1 + X) := ⟨_, rfl⟩
      rw [add_assoc (R * (1 + E)) f, ← hu, ← hv, ← hx, ← hp, ← hp']
      rw [← hu] at c1; rw [← hv] at c2; rw [← hx] at c3; rw [← hp] at p1; rw [← hp'] at p2
      nlinarith [mul_nonneg p1 c2, mul_nonneg p1 c3, mul_nonneg p2 c1, mul_nonneg p2 c3, mul_nonneg hI0 c1, mul_nonneg hI0 c2]

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Snap.far_energy
#print axioms RH.GravityLaw.EinsteinLimit.Snap.flux
