import Vendor.Whole.Dec31.ExactRipple.Lattice
import Vendor.Whole.Dec31.ExactRipple.Virial

/-!
# The ripples of the quantum lattice lose their energy as light does

Tom, 2026-12-31: "Prove the rate". `RH.ExactRipple.forced_le` has it for classical ripples on a flat table. Here are the states of the interacting lattice, on the curved table.

States follow a solution `w` of the field equations (`Fw`). `exE` is the energy they have beyond that of `w`: ripples that the fields do not see. `Fw.ripple_between` has it between no fall and `e^(−2t)`.

* `Tight`: **no energy escapes.** For every `δ`, the state at the first time is a function of the core on which the Hamiltonian is bounded as `ħ → 0`, and a rest of energy at most `δ`. `tight_of_bounded`: a bounded Hamiltonian on the states is enough.
* **`Fw.ripple_light`**: then `e^t exE(t) − e^σ exE(σ) → 0`. **`Fw.ripple_light_limit`**: if the energy of the ripples tends to `A` at the time `σ`, it tends to `e^(−(t − σ)) A` at every later time.

**Why.** The first law takes twice the bonds from the energy. The current of the field that points from the path to the points of the lattice is small, because the points are near the path, and its derivative is twice the motion of the ripples less twice their bonds (`virial_law`). So in the mean over the time motion and bonds are equal, and the energy falls at its own size.

**The condition is on the states at one time.** Without it a part of the state of vanishing weight may carry a finite energy away from `w`. Such states exist and the rate fails for them: `escape_exists` (`Escape.lean`).

**Not here.** The energy at each place. The lattice at a fixed `ħ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

/-! ## 1. Tools -/

theorem sub_le_int {g g' φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s) (hφ : ContinuousOn φ (Icc a b)) (h : ∀ s ∈ Icc a b, g' s ≤ φ s) : g b - g a ≤ ∫ s in a..b, φ s :=
  intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab (fun s hs => (hg s hs).continuousWithinAt) (fun s hs => ((hg s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
    (hφ.integrableOn_compact isCompact_Icc) fun s hs => h s (Ioo_subset_Icc_self hs)

theorem abs_sub_le_int {g g' φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s) (hφ : ContinuousOn φ (Icc a b)) (h : ∀ s ∈ Icc a b, |g' s| ≤ φ s) : |g b - g a| ≤ ∫ s in a..b, φ s := by
  have h1 := sub_le_int hab hg hφ fun s hs => (le_abs_self _).trans (h s hs)
  have h2 := sub_le_int (g := fun s => -g s) (g' := fun s => -g' s) hab (fun s hs => (hg s hs).neg) hφ fun s hs => (neg_le_abs _).trans (h s hs)
  rw [abs_le]; constructor <;> linarith

/-- The energy of the velocity of a path is continuous in the time. -/
theorem Path.cont_pair {L σ τ : ℝ} (hL : 0 < L) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (v : ℝ × ℝ) : ContinuousOn (fun t => ∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (fderiv ℝ w (t, θ) v) (fderiv ℝ w (t, θ) v)) (Icc σ τ) := by
  have h : ContinuousOn (fun p : ℝ × ℝ => pair (w p) (fderiv ℝ w p v) (fderiv ℝ w p v)) (Icc σ τ ×ˢ univ) := by
    have h1 := hw.cont
    have h2 := hw.cont_deriv v
    unfold pair
    exact (Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn h2).mul h2)).div ((Complex.continuous_im.comp_continuousOn h1).pow 2) fun r hr => pow_ne_zero 2 (hw.im_pos hr.1 r.2).ne'
  obtain ⟨C, -, hC⟩ := slab_bound (L := L) (f := fun t θ => pair (w (t, θ)) (fderiv ℝ w (t, θ) v) (fderiv ℝ w (t, θ) v)) h
  intro t ht
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : Continuous fun θ : ℝ => pair (w (s, θ)) (fderiv ℝ w (s, θ) v) (fderiv ℝ w (s, θ) v) := continuousOn_univ.1 (h.comp (f := fun θ : ℝ => (s, θ)) (by fun_prop) fun θ _ => ⟨hs, mem_univ _⟩)
    exact this.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ fun θ hθ => by rw [uIoc_of_le hL.le] at hθ; exact hC s hs θ (Ioc_subset_Icc_self hθ)
  · exact ae_of_all _ fun θ _ => (h (t, θ) ⟨ht, mem_univ _⟩).comp (f := fun s : ℝ => (s, θ)) (by fun_prop : Continuous fun s : ℝ => (s, θ)).continuousWithinAt fun s hs => ⟨hs, mem_univ _⟩

/-- **A state near a slow curve has at least its energy, and at least its bonds.** -/
theorem Slow.compare {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (hn : 1 ≤ n) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)}
    (hS : Slow T L ħ n σ τ V y k μ s η E F F') (hs : 0 ≤ s) (hη : 0 ≤ η) {t : ℝ} (ht : t ∈ Icc σ τ) {q : QN (n + 1)} (hq : embN (n + 1) q = V t σ y) :
    kinE L ħ (F t) + potE L t (F t) - 2 * ((√(k / μ) + η) * (√(k * μ) + s + η)) ≤ totE L ħ t q ∧
      potE L t (F t) - 2 * ((√(k / μ) + η) * ((√(k * μ) + s + η) + ħ * ((n : ℝ) + 1) ^ 2 * Real.exp (-t) / L)) ≤ bonE L t (V t σ y) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ħ ^ 2 * dens₀ L n := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = Real.exp (-2 * t) / ħ ^ 2 := ⟨_, rfl⟩
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = ε := by rw [hεd, gRen_eps n (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = A := by rw [hA, gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  have hA0 : 0 ≤ A := by rw [hA]; exact mul_nonneg (sq_nonneg _) (dens₀_nonneg hL n)
  have hε0 : 0 ≤ ε := by rw [hεd]; positivity
  have hAε : A * ε = dens₀ L n * Real.exp (-2 * t) := by rw [hA, hεd]; field_simp
  have hnear : ‖embN (n + 1) q - cv none (F t)‖ ≤ √(k / μ) + η := by rw [hq, norm_sub_rev]; exact hS.near t ht
  have hH : A * ‖hamF ε (F t)‖ ≤ √(k * μ) + s + η := by have := hS.slow t ht; rwa [hε, hr] at this
  have hN0 : 0 ≤ √(k / μ) + η := by positivity
  have hS0 : 0 ≤ √(k * μ) + s + η := by positivity
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (energy_low hε0 q (F t)) hA0
    have h2 : A * energyN (n + 1) ε (toQ (F t)) = kinE L ħ (F t) + potE L t (F t) := by rw [← energy_eq hL hħ, totE, hr, hε]
    have h3 : A * energyN (n + 1) ε q = totE L ħ t q := by rw [totE, hr, hε]
    have h4 : A * (‖embN (n + 1) q - cv none (F t)‖ * ‖hamF ε (F t)‖) ≤ (√(k / μ) + η) * (√(k * μ) + s + η) := by
      calc _ = ‖embN (n + 1) q - cv none (F t)‖ * (A * ‖hamF ε (F t)‖) := by ring
        _ ≤ _ := mul_le_mul hnear hH (by positivity) hN0
    rw [mul_sub, h2, h3] at h1
    linarith
  · obtain ⟨B, hB⟩ : ∃ B, B = ‖∑ j, RootIILimit.bv (F t) j‖ := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = ħ * ((n : ℝ) + 1) ^ 2 * Real.exp (-t) / L := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hAB : A * (ε * B) ≤ (√(k * μ) + s + η) + x := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left (bonds_op_le (rot_ne hn) hε0 (F t)) (sq_nonneg A)
      rw [← hB] at h1
      have h2 : (A * ‖hamF ε (F t)‖) ^ 2 ≤ (√(k * μ) + s + η) ^ 2 := pow_le_pow_left₀ (by positivity) hH 2
      have h3 : A ^ 2 * (4 * ε * ((n + 1 : ℕ) : ℝ) * ‖cv none (F t)‖ ^ 2) ≤ x ^ 2 := by
        have h4 : ‖cv none (F t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hS.unit t ht)
        have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have e1 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        calc _ ≤ A ^ 2 * (4 * ε * ((n + 1 : ℕ) : ℝ) * 1) := by gcongr
          _ = ħ ^ 2 * Real.exp (-t) ^ 2 / L ^ 2 * ((n : ℝ) + 1) ^ 3 := by rw [hA, hεd, e1, dens₀]; push_cast; field_simp; ring
          _ ≤ ħ ^ 2 * Real.exp (-t) ^ 2 / L ^ 2 * ((n : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by norm_num)) (by positivity)
          _ = _ := by rw [hx]; field_simp
      have h5 : 0 ≤ (√(k * μ) + s + η) * x := by positivity
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left (bond_low q (F t)) (show 0 ≤ A * ε by positivity)
    rw [← hB, hq, meanV_toQ, mul_sub] at h1
    have h2 : A * ε * ∫ z, coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) = potE L t (F t) := by rw [hAε, potE]
    have h3 : A * ε * meanV (V t σ y) = bonE L t (V t σ y) := by rw [hAε, bonE]; ring
    have h4 : A * ε * (‖V t σ y - cv none (F t)‖ * B) ≤ (√(k / μ) + η) * ((√(k * μ) + s + η) + x) := by
      rw [hq] at hnear
      calc _ = ‖V t σ y - cv none (F t)‖ * (A * (ε * B)) := by ring
        _ ≤ _ := mul_le_mul hnear hAB (by rw [hB]; positivity) hN0
    rw [h2, h3] at h1
    rw [← hx]
    linarith

/-! ## 2. One value of `ħ` -/

/-- The current of the velocity of the path, as a constant field at each point. -/
def velJ (L ħ : ℝ) {n : ℕ} {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (w : ℝ × ℝ → ℂ) (s : ℝ) (F : Core (n + 1)) : ℝ := ħ * (⟪cv none F, Cd hχ (fun j : Fin (n + 1) => dt w (s, j * (L / ((n : ℝ) + 1)))) F⟫_ℂ).im

theorem Path.deriv_dt {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {t : ℝ} (ht : t ∈ Icc σ τ) (x : ℝ) : HasDerivWithinAt (fun s => w (s, x)) (dt w (t, x)) (Icc σ τ) t := by
  have a : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (((hw.smooth (t, x) ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t a).hasDerivWithinAt

/-- That current is continuous along a slow curve. -/
theorem Slow.velJ_cont {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)} (hS : Slow T L ħ n σ τ V y k μ s η E F F')
    {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) : ContinuousOn (fun s => velJ L ħ hχ w s (F s)) (Icc σ τ) := by
  have hv : ∀ x : ℝ, ContinuousOn (fun s => dt w (s, x)) (Icc σ τ) := fun x => (hw.cont_deriv (1, 0)).comp (f := fun s : ℝ => (s, x)) (by fun_prop) fun s hs => ⟨hs, mem_univ _⟩
  have hp : ∀ {χ' : ℂ → ℝ} {U' : Set ℂ} (hχ' : CutF χ' U') (α β : ℝ) (g : ℝ → Fin (n + 1) → ℝ), (∀ j, ContinuousOn (fun s => g s j) (Icc σ τ)) → ContinuousOn (fun s => ħ * (⟪cv none (F s), XF hχ' α β (g s) (F s)⟫_ℂ).im) (Icc σ τ) := fun hχ' α β g hg => by
    refine ContinuousOn.congr (f := fun s => ∑ j, g s j * (ħ * (⟪cv none (F s), XF hχ' α β (Pi.single j 1) (F s)⟫_ℂ).im)) ?_ fun s _ => im_XF_sum hχ' α β ħ (g s) (F s) (cv none (F s))
    exact continuousOn_finsetSum _ fun j _ => (hg j).mul fun s hs => (hS.current_deriv hχ' α β (Pi.single j 1) hs).continuousWithinAt
  have hr : ∀ j : Fin (n + 1), ContinuousOn (fun s => (dt w (s, (j : ℕ) * (L / ((n : ℝ) + 1)))).re) (Icc σ τ) := fun j => Complex.continuous_re.comp_continuousOn (hv _)
  have hi : ∀ j : Fin (n + 1), ContinuousOn (fun s => (dt w (s, (j : ℕ) * (L / ((n : ℝ) + 1)))).im) (Icc σ τ) := fun j => Complex.continuous_im.comp_continuousOn (hv _)
  have h1 := hp hχ 1 0 _ hr
  have h2 := hp (cutA hχ) 0 1 _ hi
  have h3 := hp (cutB hχ) 1 0 _ hi
  refine (h1.add (((continuousOn_const (c := (4 / 3 : ℝ))).mul h2).sub h3)).congr fun s _ => ?_
  rw [velJ, Cd_apply, XV_apply, inner_add_right, inner_sub_right, inner_smul_right]
  simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

theorem errQ_zero_le {ħ k μ ρ e : ℝ} {n : ℕ} (he : 0 ≤ e) : errQ ħ n k μ ρ 0 ≤ errQ ħ n k μ ρ e := by
  have : 0 ≤ (1 + √(k * μ)) * e := by positivity
  unfold errQ; linarith

set_option maxHeartbeats 2000000 in
/-- **The rate of light at one value of `ħ`**, up to the errors: along the evolution of a state near a slow curve. -/
theorem light_step {L σ τ E ρ₁ T0 : ℝ} (hL : 0 < L) (hστ : σ < τ) (hE : 0 ≤ E) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (hZ : IsWave L T0 w) (h0 : T0 < σ) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hρ₁ : 0 < ρ₁)
    (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ {κ : Type*} {T : WaveSystem κ} {ħ k μ ρ t d₀ : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {F F' : ℝ → Core (n + 1)} {e : ℝ → ℝ} {q : ℝ → QN (n + 1)}, t ∈ Icc σ τ → 1 ≤ n → 0 < ħ →
      ħ * ((n : ℝ) + 1) ^ 2 ≤ 1 → 0 < k → k ≤ 1 → 1 ≤ μ → 0 < ρ → ρ ≤ ρ₀ → Slow T L ħ n σ τ V y k μ (slowS L ħ n σ τ) ħ E F F' → ‖y‖ = 1 → ContinuousOn e (Icc σ τ) →
        (∀ s ∈ Icc σ τ, ‖indV (measurableSet_far (ρ / 2) (smp' L n w s)) (V s σ y)‖ ≤ e s) → (∀ s ∈ Icc σ τ, e s ≤ 1) → (∀ s ∈ Icc σ τ, embN (n + 1) (q s) = V s σ y) →
          (∀ s ∈ Icc σ τ, HasDerivAt (fun s => totE L ħ s (q s)) (-2 * bonE L s (V s σ y)) s) → totE L ħ σ (q σ) - (kinE L ħ (F σ) + potE L σ (F σ)) ≤ d₀ → 0 ≤ d₀ →
            |Real.exp t * exE L ħ w t (q t) - Real.exp σ * exE L ħ w σ (q σ)| ≤ C * (errQ ħ n k μ ρ (e σ) + errQ ħ n k μ ρ (e t) + errQ ħ n k μ ρ 0 + (∫ s in σ..t, errQ ħ n k μ ρ (e s)) +
              (∫ s in σ..t, |velJ L ħ hχ w s (F s) - ∫ θ in (0 : ℝ)..L, pair (w (s, θ)) (dt w (s, θ)) (dt w (s, θ))|) + d₀) := by
  obtain ⟨Cv, ρ₂, hCv, hρ₂, hvir⟩ := virial_law hL hστ.le hE hw hχ hρ₁ hU
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 5 + 3 * (Real.exp (-σ) * √(8 * (τ - σ)) / L) := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = c0 + 2 * (Real.exp (-σ) / L) := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = (τ - σ) * (4 * c1 + 2 * c0) + 2 * c0 := ⟨_, rfl⟩
  have hts : 0 < τ - σ := by linarith
  have hc30 : 0 ≤ c3 := by rw [hc3]; positivity
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = Real.exp τ := ⟨_, rfl⟩
  have hZ0 : 0 < Z := hZd ▸ Real.exp_pos _
  refine ⟨Z * (2 * c0 + Cv + 1 + 2 * c3 + 2), min 1 ρ₂, by positivity, by positivity, fun {κ T ħ k μ ρ t d₀ n V y F F' e q} ht hn hħ hx hk hk1 hμ hρ hρρ hS hy ce he he1 hq hqd hd₀ hd₀0 => ?_⟩
  have hρ1 : ρ ≤ 1 := hρρ.trans (min_le_left _ _)
  have hρ₂' : ρ ≤ ρ₂ := hρρ.trans (min_le_right _ _)
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have hsub : Icc σ t ⊆ Icc σ τ := Icc_subset_Icc_right ht.2
  have he0 : ∀ s ∈ Icc σ τ, 0 ≤ e s := fun s hs => (norm_nonneg _).trans (he s hs)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun s => errQ ħ n k μ ρ (e s) := ⟨_, rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ℝ, Q0 = errQ ħ n k μ ρ 0 := ⟨_, rfl⟩
  have hQQ : ∀ s ∈ Icc σ τ, Q0 ≤ Q s := fun s hs => by rw [hQ, hQ0]; exact errQ_zero_le (he0 s hs)
  obtain ⟨q0, -, -, -, -, q5, -, q7⟩ := errQ_bounds (L := L) (σ := σ) (τ := τ) hL hħ hx hk hk1 hμ hρ hρ1 le_rfl zero_le_one
  rw [← hQ0, ← hc0, zero_add] at q7
  rw [← hQ0] at q0 q5
  have hs0 : 0 ≤ slowS L ħ n σ τ := by unfold slowS; positivity
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = √(k * μ) + slowS L ħ n σ τ + ħ := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ, N₀ = √(k / μ) + ħ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSd]; positivity
  have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN2 : N₀ ≤ 2 := by
    have a1 : √(k / μ) ≤ 1 := Real.sqrt_le_one.2 (by rw [div_le_one (by linarith)]; linarith)
    have a2 : ħ ≤ ħ * ((n : ℝ) + 1) ^ 2 := le_mul_of_one_le_right hħ.le (one_le_pow₀ hm1)
    rw [hN₀]; linarith
  have hħN : ħ ≤ N₀ := by rw [hN₀]; linarith [Real.sqrt_nonneg (k / μ)]
  rw [← hSd, ← hN₀] at q7
  have hħS : ħ * S ≤ c0 * Q0 := (mul_le_mul_of_nonneg_right hħN hS0).trans q7
  -- the state and the curve
  have cmp : ∀ s ∈ Icc σ τ, kinE L ħ (F s) + potE L s (F s) - 2 * (c0 * Q0) ≤ totE L ħ s (q s) ∧ potE L s (F s) - 2 * (c1 * Q0) ≤ bonE L s (V s σ y) := fun s hs => by
    obtain ⟨a1, a2⟩ := hS.compare hL hħ hn hs0 hħ.le hs (hq s hs)
    rw [← hSd, ← hN₀] at a1 a2
    refine ⟨by linarith, ?_⟩
    have a3 : ħ * ((n : ℝ) + 1) ^ 2 * Real.exp (-s) / L ≤ Q0 * (Real.exp (-σ) / L) := by
      rw [mul_div_assoc]
      exact mul_le_mul q5 (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hs.1])) hL.le) (by positivity) q0
    have a4 : N₀ * (ħ * ((n : ℝ) + 1) ^ 2 * Real.exp (-s) / L) ≤ 2 * (Q0 * (Real.exp (-σ) / L)) := mul_le_mul hN2 a3 (by positivity) (by norm_num)
    have a5 : c1 * Q0 = c0 * Q0 + 2 * (Q0 * (Real.exp (-σ) / L)) := by rw [hc1]; ring
    rw [mul_add] at a2
    linarith
  choose! d hd1 hd2 using fun s (hs : s ∈ Icc σ τ) => hS.energy_law hL hħ hs
  rw [← hSd] at hd2
  -- the part of the energy that is not on the curve
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => totE L ħ s (q s) - (kinE L ħ (F s) + potE L s (F s)) := ⟨_, rfl⟩
  have gap1 : g t ≤ d₀ + (τ - σ) * (4 * c1 + 2 * c0) * Q0 := by
    have a1 := sub_le_int (g := g) (g' := fun s => -2 * bonE L s (V s σ y) - d s) (φ := fun _ => (4 * c1 + 2 * c0) * Q0) ht.1 (fun s hs => by rw [hg]; exact (hqd s (hsub hs)).hasDerivWithinAt.sub ((hd1 s (hsub hs)).mono hsub)) continuousOn_const fun s hs => by
      have b1 := (cmp s (hsub hs)).2
      have b2 := (abs_le.1 (hd2 s (hsub hs))).1
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at a1
    have a2 : g σ ≤ d₀ := by rw [hg]; exact hd₀
    have a3 : (t - σ) * ((4 * c1 + 2 * c0) * Q0) ≤ (τ - σ) * ((4 * c1 + 2 * c0) * Q0) := mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
    linarith
  have gapb : ∀ s ∈ Icc σ τ, g s ≤ d₀ + (τ - σ) * (4 * c1 + 2 * c0) * Q0 → |g s| ≤ d₀ + c3 * Q0 := fun s hs h1 => by
    have b1 := (cmp s hs).1
    have b2 : -(2 * (c0 * Q0)) ≤ g s := by rw [hg]; linarith
    have b3 : 0 ≤ (τ - σ) * (4 * c1 + 2 * c0) * Q0 := by positivity
    have b4 : 0 ≤ c0 * Q0 := by positivity
    have b5 : c3 * Q0 = (τ - σ) * (4 * c1 + 2 * c0) * Q0 + 2 * (c0 * Q0) := by rw [hc3]; ring
    rw [abs_le]; constructor <;> linarith
  have gt := gapb t ht gap1
  have gσ := gapb σ mσ (by
    have : g σ ≤ d₀ := by rw [hg]; exact hd₀
    have b3 : 0 ≤ (τ - σ) * (4 * c1 + 2 * c0) * Q0 := by positivity
    linarith)
  -- the current
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s => ħ * (⟪cv none (F s), Rd hχ (smp' L n w s) (F s)⟫_ℂ).im := ⟨_, rfl⟩
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : ℝ → ℝ, G₁ = fun s => 2 * ħ * (⟪cv none (F' s), Rd hχ (smp' L n w s) (F s)⟫_ℂ).im := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun s => velJ L ħ hχ w s (F s) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun s => ∫ θ in (0 : ℝ)..L, pair (w (s, θ)) (dt w (s, θ)) (dt w (s, θ)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, Y = fun s => Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, pair (w (s, θ)) (dθ w (s, θ)) (dθ w (s, θ)) := ⟨_, rfl⟩
  have hGd : ∀ s ∈ Icc σ τ, HasDerivWithinAt G (G₁ s - J s) (Icc σ τ) s := fun s hs => by
    rw [hG, hG₁, hJ]; exact hS.Rd_deriv hχ hs fun j => hw.deriv_dt hs _
  have hGs : ∀ s ∈ Icc σ τ, |G s| ≤ Cv * Q s ∧ |G₁ s - (2 * kinE L ħ (F s) - 2 * potE L s (F s) + Y s)| ≤ Cv * Q s := fun s hs => by
    rw [hG, hG₁, hY, hQ]; exact hvir hs hn hħ hx hk hk1 hμ hρ hρ₂' hS hy (he s hs) (he1 s hs)
  have hWd : ∀ s ∈ Icc σ τ, HasDerivAt (waveE L w) (-Y s) s ∧ waveE L w s = 1 / 2 * (X s + Y s) := fun s hs => by
    rw [hX, hY]; exact ⟨waveE_deriv hL hZ (h0.trans_le hs.1), waveE_split hw hστ hs⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun s => Real.exp s * (kinE L ħ (F s) + potE L s (F s) - waveE L w s) - 1 / 2 * (Real.exp s * G s) := ⟨_, rfl⟩
  have cJ : ContinuousOn J (Icc σ τ) := hJ ▸ hS.velJ_cont hχ hw
  have cX : ContinuousOn X (Icc σ τ) := hX ▸ hw.cont_pair hL (1, 0)
  have cQ : ContinuousOn Q (Icc σ τ) := hQ ▸ continuousOn_const.add (continuousOn_const.mul (ce.add continuousOn_const))
  have main := abs_sub_le_int (g := D) (g' := fun s => (Real.exp s * (kinE L ħ (F s) + potE L s (F s) - waveE L w s) + Real.exp s * (d s - -Y s)) - 1 / 2 * (Real.exp s * G s + Real.exp s * (G₁ s - J s))) (φ := fun s => Z * (1 / 2 * |J s - X s|) + Z * ((2 * c0 + Cv) * Q s)) ht.1
    (fun s hs => by
      have hs' := hsub hs
      have a1 := (Real.hasDerivAt_exp s).hasDerivWithinAt (s := Icc σ t)
      have a2 := ((hd1 s hs').mono hsub).fun_sub ((hWd s hs').1.hasDerivWithinAt (s := Icc σ t))
      rw [hD]
      exact (a1.fun_mul a2).fun_sub ((a1.fun_mul ((hGd s hs').mono hsub)).const_mul (1 / 2)))
    ((continuousOn_const.mul (continuousOn_const.mul ((cJ.sub cX).abs))).add (continuousOn_const.mul (continuousOn_const.mul cQ)) |>.mono hsub) fun s hs => by
      have hs' := hsub hs
      obtain ⟨b1, b2⟩ := hGs s hs'
      have b3 := hd2 s hs'
      have b4 := (hWd s hs').2
      have b5 := hQQ s hs'
      have hes : 0 < Real.exp s := Real.exp_pos _
      have hsZ : Real.exp s ≤ Z := hZd ▸ Real.exp_le_exp.2 hs'.2
      have b6 : c0 * Q0 ≤ c0 * Q s := mul_le_mul_of_nonneg_left b5 hc00
      have key : |(kinE L ħ (F s) + potE L s (F s) - waveE L w s) + (d s - -Y s) - 1 / 2 * (G s + (G₁ s - J s))| ≤ 1 / 2 * |J s - X s| + (2 * c0 + Cv) * Q s := by
        have e1 : (kinE L ħ (F s) + potE L s (F s) - waveE L w s) + (d s - -Y s) - 1 / 2 * (G s + (G₁ s - J s)) = 1 / 2 * (J s - X s) + (d s + 2 * potE L s (F s)) - 1 / 2 * G s - 1 / 2 * (G₁ s - (2 * kinE L ħ (F s) - 2 * potE L s (F s) + Y s)) := by rw [b4]; ring
        have b7 := abs_le.1 (le_refl |J s - X s|)
        rw [e1]
        rw [abs_le] at b1 b2 b3 ⊢
        constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b7.1, b7.2]
      have hR0 : 0 ≤ 1 / 2 * |J s - X s| + (2 * c0 + Cv) * Q s := (abs_nonneg _).trans key
      have e2 : (Real.exp s * (kinE L ħ (F s) + potE L s (F s) - waveE L w s) + Real.exp s * (d s - -Y s)) - 1 / 2 * (Real.exp s * G s + Real.exp s * (G₁ s - J s)) =
          Real.exp s * ((kinE L ħ (F s) + potE L s (F s) - waveE L w s) + (d s - -Y s) - 1 / 2 * (G s + (G₁ s - J s))) := by ring
      rw [e2, abs_mul, abs_of_pos hes, ← mul_add]
      exact mul_le_mul hsZ key (abs_nonneg _) hZ0.le
  have i1 : IntervalIntegrable (fun s => |J s - X s|) volume σ t := (((cJ.sub cX).abs).mono hsub).intervalIntegrable_of_Icc ht.1
  have i2 : IntervalIntegrable Q volume σ t := (cQ.mono hsub).intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_add ((i1.const_mul _).const_mul _) ((i2.const_mul _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at main
  have n1 : 0 ≤ ∫ s in σ..t, |J s - X s| := intervalIntegral.integral_nonneg ht.1 fun s _ => abs_nonneg _
  have n2 : 0 ≤ ∫ s in σ..t, Q s := intervalIntegral.integral_nonneg ht.1 fun s hs => q0.trans (hQQ s (hsub hs))
  have etZ : Real.exp t ≤ Z := hZd ▸ Real.exp_le_exp.2 ht.2
  have eσZ : Real.exp σ ≤ Z := hZd ▸ Real.exp_le_exp.2 hστ.le
  have f1 : ∀ s, s ∈ Icc σ τ → |Real.exp s * G s| ≤ Z * (Cv * Q s) := fun s hs => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hZd ▸ Real.exp_le_exp.2 hs.2) (hGs s hs).1 (abs_nonneg _) hZ0.le
  have f2 : ∀ s, s ∈ Icc σ τ → |g s| ≤ d₀ + c3 * Q0 → |Real.exp s * g s| ≤ Z * (d₀ + c3 * Q0) := fun s hs h1 => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hZd ▸ Real.exp_le_exp.2 hs.2) h1 (abs_nonneg _) hZ0.le
  have g1 := f1 t ht
  have g2 := f1 σ mσ
  have g3 := f2 t ht gt
  have g4 := f2 σ mσ gσ
  have e3 : Real.exp t * exE L ħ w t (q t) - Real.exp σ * exE L ħ w σ (q σ) = (D t - D σ) + 1 / 2 * (Real.exp t * G t) - 1 / 2 * (Real.exp σ * G σ) + Real.exp t * g t - Real.exp σ * g σ := by
    rw [hD, hg, exE, exE]; ring
  have eQ : ∀ s, errQ ħ n k μ ρ (e s) = Q s := fun s => by rw [hQ]
  have eJ : ∀ s, velJ L ħ hχ w s (F s) = J s := fun s => by rw [hJ]
  have eX : ∀ s, (∫ θ in (0 : ℝ)..L, pair (w (s, θ)) (dt w (s, θ)) (dt w (s, θ))) = X s := fun s => by rw [hX]
  simp only [eQ, eJ, eX]
  rw [← hQ0, e3]
  obtain ⟨I₁, hI₁⟩ : ∃ I, I = ∫ s in σ..t, |J s - X s| := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I, I = ∫ s in σ..t, Q s := ⟨_, rfl⟩
  rw [← hI₁] at main n1 ⊢
  rw [← hI₂] at main n2 ⊢
  have Qt := q0.trans (hQQ t ht)
  have Qσ := q0.trans (hQQ σ mσ)
  have p1 : |(D t - D σ) + 1 / 2 * (Real.exp t * G t) - 1 / 2 * (Real.exp σ * G σ) + Real.exp t * g t - Real.exp σ * g σ| ≤
      Z * (1 / 2 * I₁) + Z * ((2 * c0 + Cv) * I₂) + Z * (Cv * Q t) + Z * (Cv * Q σ) + 2 * (Z * (d₀ + c3 * Q0)) := by
    have k1 : 0 ≤ Z * (Cv * Q t) := by positivity
    have k2 : 0 ≤ Z * (Cv * Q σ) := by positivity
    rw [abs_le] at main g1 g2 g3 g4 ⊢
    constructor <;> linarith only [main.1, main.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2, k1, k2]
  refine p1.trans ?_
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * c0 + Cv + 1 + 2 * c3 + 2 := ⟨_, rfl⟩
  have K1 : 1 / 2 ≤ K := by rw [hK]; linarith
  have K2 : 2 * c0 + Cv ≤ K := by rw [hK]; linarith
  have K3 : Cv ≤ K := by rw [hK]; linarith
  have K4 : 2 * c3 ≤ K := by rw [hK]; linarith
  have K5 : 2 ≤ K := by rw [hK]; linarith
  rw [← hK]
  have j1 := mul_le_mul_of_nonneg_right K1 n1
  have j2 := mul_le_mul_of_nonneg_right K2 n2
  have j3 := mul_le_mul_of_nonneg_right K3 Qt
  have j4 := mul_le_mul_of_nonneg_right K3 Qσ
  have j5 := mul_le_mul_of_nonneg_right K4 q0
  have j6 := mul_le_mul_of_nonneg_right K5 hd₀0
  have fin : 1 / 2 * I₁ + (2 * c0 + Cv) * I₂ + Cv * Q t + Cv * Q σ + 2 * (d₀ + c3 * Q0) ≤ K * (Q σ + Q t + Q0 + I₂ + I₁ + d₀) := by linarith only [j1, j2, j3, j4, j5, j6]
  calc _ = Z * (1 / 2 * I₁ + (2 * c0 + Cv) * I₂ + Cv * Q t + Cv * Q σ + 2 * (d₀ + c3 * Q0)) := by ring
    _ ≤ Z * (K * (Q σ + Q t + Q0 + I₂ + I₁ + d₀)) := mul_le_mul_of_nonneg_left fin hZ0.le
    _ = _ := by ring

/-! ## 3. The velocity at one time -/

universe u

variable {κ : Type u} {T : WaveSystem κ} {L σ τ : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {wH : ℝ × ℝ → ℍ} {x : ∀ ħ, HN (ptsN ħ + 1)} {E : ℝ} {χ : ℂ → ℝ} {U : Set ℂ} {ρ₁ : ℝ}

/-- The constant field at each point, and the field of the motion with the same value on the path. -/
theorem con_sub (χ : ℂ → ℝ) {p u z : ℂ} (hp : p.im ≠ 0) : χ z • u - vf χ (fA p u) (fB p u) z = χ z • (((fB p u : ℝ) : ℂ) * (p - z)) := by
  have h : ((fA p u : ℝ) : ℂ) + ((fB p u : ℝ) : ℂ) * p = u := motF_fld hp u
  rw [vf, ← smul_sub]
  congr 1
  linear_combination -h

/-- A bound, at all times, for the two fields. -/
theorem con_bounds (hL : 0 < L) (hστ : σ < τ) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (hχ : CutF χ U) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc σ τ, ∀ θ, (∀ z : ℍ, ‖χ z • dt w (t, θ)‖ ≤ z.im * K) ∧
    (∀ z : ℍ, ‖χ z • (((fB (w (t, θ)) (dt w (t, θ)) : ℝ) : ℂ) * (w (t, θ) - z))‖ ≤ z.im * K) ∧ ∀ (z : ℍ) (ρ : ℝ), ρ ≤ 1 / 4 → ‖(z : ℂ) - w (t, θ)‖ ≤ ρ → ‖χ z • (((fB (w (t, θ)) (dt w (t, θ)) : ℝ) : ℂ) * (w (t, θ) - z))‖ ≤ z.im * (K * ρ) := by
  obtain ⟨G, hG, hb⟩ := Along.bounds hL hw (hw.along_dt hστ) (hw.along_dt hστ)
  obtain ⟨R, M, _, hR0, -, _, hR⟩ := hw.exists_bounds hL isOpen_tileC hw.inside
  obtain ⟨R', hR'⟩ := hχ.compact.isCompact.isBounded.exists_norm_le
  refine ⟨2 * ((G + 1) * (|R'| + R + 1)), by positivity, fun t ht θ => ?_⟩
  have hi := im_tileC (hw.inside t ht θ)
  have hwR := (hR t ht θ).1
  have hB := (hb t ht).2.1.1 θ
  have hA := (hb t ht).1.1 θ
  have hP : 0 ≤ (G + 1) * (|R'| + R + 1) := by positivity
  have hab := abs_nonneg R'
  have gen : ∀ (z : ℍ) (v : ℂ), ((z : ℂ) ∈ tsupport χ → ‖v‖ ≤ (G + 1) * (|R'| + R + 1)) → ‖χ z • v‖ ≤ z.im * (2 * ((G + 1) * (|R'| + R + 1))) := fun z v hv => by
    have hy := z.im_pos
    by_cases hz : (z : ℂ) ∈ tsupport χ
    · have hy4 : 3 / 4 ≤ z.im := im_tileC (hχ.inside hz)
      rw [norm_smul, Real.norm_of_nonneg (hχ.nonneg _)]
      have b2 : χ z * ‖v‖ ≤ 1 * ((G + 1) * (|R'| + R + 1)) := mul_le_mul (hχ.le_one _) (hv hz) (norm_nonneg _) zero_le_one
      nlinarith
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, norm_zero]; positivity
  refine ⟨fun z => gen z _ fun _ => ?_, fun z => gen z _ fun hz => ?_, fun z ρ hρ hzw => ?_⟩
  · have h : ((fA (w (t, θ)) (dt w (t, θ)) : ℝ) : ℂ) + ((fB (w (t, θ)) (dt w (t, θ)) : ℝ) : ℂ) * w (t, θ) = dt w (t, θ) := motF_fld (by linarith : 0 < (w (t, θ)).im).ne' _
    rw [← h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have b1 := mul_le_mul hB hwR (norm_nonneg _) hG
    nlinarith [mul_nonneg hG hab]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have b1 : ‖w (t, θ) - z‖ ≤ |R'| + R + 1 := (norm_sub_le _ _).trans (by linarith [(hR' _ hz).trans (le_abs_self R')])
    exact mul_le_mul (by linarith) b1 (norm_nonneg _) (by positivity)
  · have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hzw
    have c1 := (Complex.abs_im_le_norm _).trans hzw
    rw [Complex.sub_im, coe_im] at c1
    have hy : 1 / 2 ≤ z.im := by linarith [(abs_le.1 c1).1]
    rw [norm_smul, Real.norm_of_nonneg (hχ.nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
    have b1 := mul_le_mul hB hzw (norm_nonneg _) hG
    have b2 : χ z * (|fB (w (t, θ)) (dt w (t, θ))| * ‖(z : ℂ) - w (t, θ)‖) ≤ 1 * (G * ρ) := mul_le_mul (hχ.le_one _) b1 (by positivity) zero_le_one
    have b3 : G * ρ ≤ (G + 1) * (|R'| + R + 1) * ρ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hG hab, mul_nonneg hG hR0]) hρ0
    have b4 : 0 ≤ (G + 1) * (|R'| + R + 1) * ρ := by positivity
    nlinarith

/-- The current of the velocity is bounded, at all times. -/
theorem velJ_bound (hL : 0 < L) (hστ : σ < τ) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (hχ : CutF χ U) {E' : ℝ} (hE' : 0 ≤ E') : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc σ τ, ∀ {n : ℕ} {ħ : ℝ} (F : Core (n + 1)), 0 < ħ → ‖cv none F‖ ≤ 1 → kinE L ħ F ≤ E' → |velJ L ħ hχ w t F| ≤ K := by
  obtain ⟨K, hK, hb⟩ := con_bounds hL hστ hw hχ
  refine ⟨2 * √(2 * L * E') * (1 * K) * (0 + 1), by positivity, fun t ht n ħ F hħ h1 h2 => ?_⟩
  have h3 := field_term (A := univ) (D := fun (j : Fin (n + 1)) z => χ z • dt w (t, j * (L / ((n : ℝ) + 1)))) (h := fun _ => 1) (H := 1) (K := K) (ρ := 0) (f := 1) hL hħ hE' le_rfl zero_le_one hK F (fun j => hχ.smooth.continuous.smul continuous_const) MeasurableSet.univ
    (fun j z => (hb t ht _).1 z) (fun z hz => absurd (mem_univ z) hz) (fun _ => by rw [abs_one]) h1 ((norm_ind_le _ _).trans h1) h2
  simp only [one_smul] at h3
  rw [velJ, (Cd_im hχ _ F).2, abs_mul, abs_of_pos hħ]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hħ.le).trans h3

/-- **The current of the velocity, in the limit**, at the first time. -/
theorem Fw.velJ_limit (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) (hχ : CutF χ U) (hρ₁ : 0 < ρ₁) (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - cw wH (t, θ)‖ ≤ ρ₁ → z ∈ U)
    {F : ∀ ħ, Core (ptsN ħ + 1)} (hF : Tendsto (fun ħ => ‖cv none (F ħ) - V ħ (ptsN ħ) σ 0 (x ħ)‖) (𝓝[>] 0) (𝓝 0)) (hF1 : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖cv none (F ħ)‖ ≤ 1) {E' : ℝ} (hE' : 0 ≤ E') (hFE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), kinE L ħ (F ħ) ≤ E') :
    Tendsto (fun ħ => velJ L ħ hχ (cw wH) σ (F ħ)) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (dt (cw wH) (σ, θ)) (dt (cw wH) (σ, θ)))) := by
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have hw := h.path
  obtain ⟨K, hK, hb⟩ := con_bounds hL hστ hw hχ
  obtain ⟨-, -, -, hfar⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  have hJ := h.current hL hστ hχ hρ₁ hU (hw.along_dt hστ) hF hFE
  obtain ⟨r, hr0, hrlim, hfr⟩ := exists_radius (g := fun ρ ħ => if 0 < ρ then ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) σ)) (V ħ (ptsN ħ) σ 0 (x ħ))‖ else 0) fun ρ hρ => by
    simp only [if_pos hρ]; exact hfar σ mσ ρ hρ
  simp only [if_pos (hr0 _)] at hfr
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun ħ => ‖indV (measurableSet_far (r ħ) (smp' L (ptsN ħ) (cw wH) σ)) (cv none (F ħ))‖ := ⟨_, rfl⟩
  have hflim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [hf]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ħ => norm_indV_sub _ _ (V ħ (ptsN ħ) σ 0 (x ħ))) ?_
    simpa using hF.add hfr
  have hlim : Tendsto (fun ħ => 2 * √(2 * L * E') * (1 * K) * (r ħ + f ħ)) (𝓝[>] 0) (𝓝 0) := by simpa using (hrlim.add hflim).const_mul (2 * √(2 * L * E') * (1 * K))
  refine tendsto_of_tendsto_of_dist hJ (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin, hF1, hFE, hrlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with ħ hħ h1 h2 h3
  have hħ : 0 < ħ := hħ
  have hp : ∀ θ, (cw wH (σ, θ)).im ≠ 0 := fun θ => (hw.im_pos mσ θ).ne'
  have h4 := field_term (A := far (r ħ) (smp' L (ptsN ħ) (cw wH) σ)) (D := fun (j : Fin (ptsN ħ + 1)) z => χ z • (((fB (cw wH (σ, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (σ, j * (L / ((ptsN ħ : ℝ) + 1)))) : ℝ) : ℂ) * (cw wH (σ, j * (L / ((ptsN ħ : ℝ) + 1))) - z))) (h := fun _ => 1) (H := 1) (K := K) (ρ := r ħ) (f := f ħ)
    hL hħ hE' (hr0 ħ).le zero_le_one hK (F ħ) (fun j => hχ.smooth.continuous.smul (continuous_const.mul (continuous_const.sub continuous_id))) (measurableSet_far _ _) (fun j z => (hb σ mσ _).2.1 z) (fun z hz j => (hb σ mσ _).2.2 (z j) (r ħ) h3.le (by
      by_contra hcon
      exact hz ⟨j, (not_le.1 hcon).le⟩)) (fun _ => by rw [abs_one]) h1 (by rw [hf]) h2
  simp only [one_smul] at h4
  obtain ⟨i1, e1⟩ := Cd_im hχ (fun j : Fin (ptsN ħ + 1) => dt (cw wH) (σ, j * (L / ((ptsN ħ : ℝ) + 1)))) (F ħ)
  have i2 := (im_siteF (L := L) (w := cw wH) (u := dt (cw wH)) hχ σ (F ħ)).1
  rw [dist_comm, Real.dist_eq, velJ, e1, ← mul_sub, ← Complex.sub_im, ← integral_sub i1 i2, abs_mul, abs_of_pos hħ]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hħ.le).trans (le_trans (le_of_eq ?_) h4)
  congr 2
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← mul_sub, ← map_sub]
  congr 2
  funext j
  rw [Pi.sub_apply, siteF, con_sub χ (hp _)]

/-! ## 4. The rate of light -/

/-- **No energy escapes**, at the time `σ`: up to any `δ` of the energy the state is a function of the core on which the Hamiltonian, in the units of the classical lattice, is bounded as `ħ → 0`. -/
def Tight (L σ : ℝ) (q : ∀ ħ, QN (ptsN ħ + 1)) : Prop := ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ A : Core (ptsN ħ + 1), ħ ^ 2 * dens₀ L (ptsN ħ) * ‖hamF (Real.exp (-2 * σ) / ħ ^ 2) A‖ ≤ M ∧ totE L ħ σ (q ħ - toQ A) ≤ δ

/-- **A bounded Hamiltonian on the states is enough.** -/
theorem tight_of_bounded {q : ∀ ħ, QN (ptsN ħ + 1)} {M : ℝ} (hM : 0 ≤ M) (h : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ A : Core (ptsN ħ + 1), toQ A = q ħ ∧ ħ ^ 2 * dens₀ L (ptsN ħ) * ‖hamF (Real.exp (-2 * σ) / ħ ^ 2) A‖ ≤ M) : Tight L σ q := fun δ hδ =>
  ⟨M, hM, h.mono fun ħ ⟨A, h1, h2⟩ => ⟨A, h2, by rw [h1, sub_self, totE, energyN_form]; simpa using hδ.le⟩⟩

/-- The energy that a curve near the state can lack. -/
theorem start_gap (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) {n : ℕ} (q : QN (n + 1)) (F A : Core (n + 1)) {M δ c : ℝ} (h1 : ħ ^ 2 * dens₀ L n * ‖hamF (Real.exp (-2 * s) / ħ ^ 2) A‖ ≤ M) (h2 : totE L ħ s (q - toQ A) ≤ δ)
    (h3 : ‖cv none F - embN (n + 1) q‖ ≤ c) : totE L ħ s q - (kinE L ħ F + potE L s F) ≤ δ + 2 * (c * M) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ħ ^ 2 * dens₀ L n := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = Real.exp (-2 * s) / ħ ^ 2 := ⟨_, rfl⟩
  have hε : eps (gRen (fun _ _ => 1) ħ) n s = ε := by rw [hεd, gRen_eps n (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s = B := by rw [hB, gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (sq_nonneg _) (dens₀_nonneg hL n)
  have hε0 : 0 ≤ ε := by rw [hεd]; positivity
  have tot : ∀ p : QN (n + 1), totE L ħ s p = B * energyN (n + 1) ε p := fun p => by rw [totE, hr, hε]
  rw [tot] at h2
  rw [← hB, ← hεd] at h1
  rw [← energy_eq hL hħ, tot, tot]
  have a1 := energy_split ε q A
  have a2 := energy_split ε (toQ F) A
  have a3 := energyN_pos hε0 (toQ F - toQ A)
  have a4 : (⟪embN (n + 1) q - cv none A, hamF ε A⟫_ℂ).re - (⟪embN (n + 1) (toQ F) - cv none A, hamF ε A⟫_ℂ).re ≤ c * ‖hamF ε A‖ := by
    rw [← Complex.sub_re, ← inner_sub_left, sub_sub_sub_cancel_right]
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_sub_rev]; exact h3
  have hc0 : 0 ≤ c := (norm_nonneg _).trans h3
  have a5 : energyN (n + 1) ε q - energyN (n + 1) ε (toQ F) ≤ energyN (n + 1) ε (q - toQ A) + 2 * (c * ‖hamF ε A‖) := by linarith
  have a6 := mul_le_mul_of_nonneg_left a5 hB0
  have a7 := mul_le_mul_of_nonneg_left h1 hc0
  have e1 : B * (energyN (n + 1) ε (q - toQ A) + 2 * (c * ‖hamF ε A‖)) = B * energyN (n + 1) ε (q - toQ A) + 2 * (c * (B * ‖hamF ε A‖)) := by ring
  rw [e1] at a6
  linarith

set_option maxHeartbeats 2000000 in
/-- **The ripples of the quantum lattice lose their energy as light does.** States follow a solution of the field equations, and at the first time no energy escapes: then `e^t` times the energy they have beyond that of the solution does not change, in the limit. -/
theorem Fw.ripple_light (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) (hT : Tight L σ fun ħ => q ħ σ) {t : ℝ} (ht : t ∈ Icc σ τ) :
    Tendsto (fun ħ => Real.exp t * exE L ħ (cw wH) t (q ħ t) - Real.exp σ * exE L ħ (cw wH) σ (q ħ σ)) (𝓝[>] 0) (𝓝 0) := by
  have hw := h.path
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := hw.exists_cut hL
  obtain ⟨E₁, hE₁, htot, hfar⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  obtain ⟨C, ρ₀, hC, hρ₀, hstep⟩ := light_step.{u} hL hστ hE₁ hw hZ h0 hχ hρ₁ hU
  obtain ⟨p1, p2, p3⟩ := ptsN_facts
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have hsub : Icc σ t ⊆ Icc σ τ := Icc_subset_Icc_right ht.2
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  -- the radius and the part of the energy
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C * (3 + (τ - σ)) := ⟨_, rfl⟩
  have hts : 0 < τ - σ := by linarith
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨ρ, hρ0, hρρ, hρη⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ B * ρ ≤ η / 4 := by
    refine ⟨min ρ₀ (η / (4 * (B + 1))), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hB0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨δ, hδ0, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ C * δ ≤ η / 4 := by
    refine ⟨η / (4 * (C + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨M, hM, hTδ⟩ := hT δ hδ0
  -- the part of the states that is far
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℝ, e = fun ħ s => ‖mulOp (awayB ρ (smp' L (ptsN ħ) (cw wH) s)) (V ħ (ptsN ħ) s 0 (x ħ))‖ := ⟨_, rfl⟩
  have he0 : ∀ ħ s, 0 ≤ e ħ s := fun ħ s => he ▸ norm_nonneg _
  have he1 : ∀ ħ, 0 < ħ → ∀ s, e ħ s ≤ 1 := fun ħ hħ s => by
    rw [he]; exact (away_le_norm _ _ _).trans (by rw [LinearIsometryEquiv.norm_map, h.unit ħ hħ])
  have hec : ∀ ħ, 0 < ħ → ContinuousOn (e ħ) (Icc σ τ) := fun ħ hħ => by
    rw [he]; exact continuous_away hρ0 (hw.cont_smp _) ((h.flow ħ hħ (ptsN ħ)).continuous 0 (x ħ)).continuousOn
  have hept : ∀ s ∈ Icc σ τ, Tendsto (fun ħ => e ħ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
    refine squeeze_zero (fun ħ => he0 ħ s) (fun ħ => ?_) (hfar s hs (ρ / 4) (by positivity))
    rw [he]; exact away_le_far hρ0 _ _
  have hint : Tendsto (fun ħ => ∫ s in σ..t, e ħ s) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := σ) (b := t) (F := e) (f := fun _ => 0) (l := 𝓝[>] (0 : ℝ)) (fun _ => 1)
      (by
        filter_upwards [self_mem_nhdsWithin] with ħ hħ
        refine ((hec ħ hħ).mono ?_).aestronglyMeasurable measurableSet_uIoc
        rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans hsub)
      (by
        filter_upwards [self_mem_nhdsWithin] with ħ hħ
        exact ae_of_all _ fun s _ => by rw [Real.norm_of_nonneg (he0 ħ s)]; exact he1 ħ hħ s)
      intervalIntegrable_const
      (ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hept s (hsub (Ioc_subset_Icc_self hs)))
    simpa using this
  have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- the cut, slowly
  obtain ⟨kn, hkn⟩ : ∃ kn : ℕ → ℝ, ∀ n : ℕ, kn n = (1 / ((n : ℝ) + 1)) ^ (2 : ℕ) := ⟨fun n => (1 / ((n : ℝ) + 1)) ^ (2 : ℕ), fun _ => rfl⟩
  have kn0 : ∀ n, 0 < kn n := fun n => by rw [hkn]; positivity
  have kn1 : ∀ n, kn n ≤ 1 := fun n => by
    rw [hkn]; refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have knq : ∀ n, √(kn n) = 1 / ((n : ℝ) + 1) := fun n => by rw [hkn]; exact Real.sqrt_sq (by positivity)
  choose Λ hΛ hslow using fun n => exists_slow.{u} hE₁ (kn0 n)
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun ħ => e ħ σ + e ħ t + (∫ s in σ..t, e ħ s) + (3 + (τ - σ)) * ħ := ⟨_, rfl⟩
  have halim : Tendsto a (𝓝[>] 0) (𝓝 0) := by rw [ha]; simpa using (((hept σ mσ).add (hept t ht)).add hint).add (hħ0.const_mul (3 + (τ - σ)))
  have hi0 : ∀ ħ, 0 ≤ ∫ s in σ..t, e ħ s := fun ħ => intervalIntegral.integral_nonneg ht.1 fun s _ => he0 ħ s
  obtain ⟨N, hN, hP⟩ := diagonal_nat (P := fun i n ħ => |(1 + √(kn n * Λ n)) * a ħ| < 1 / ((i : ℝ) + 1)) fun i => ⟨0, fun n _ => by
    have := (halim.const_mul (1 + √(kn n * Λ n))).abs
    rw [mul_zero, abs_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))⟩
  have hPlim : Tendsto (fun ħ => (1 + √(kn (N ħ) * Λ (N ħ))) * a ħ) (𝓝[>] 0) (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
    filter_upwards [hP i] with ħ hħ
    rw [Real.dist_eq, sub_zero]; exact hħ.trans hi
  have hkq : Tendsto (fun ħ => √(kn (N ħ))) (𝓝[>] 0) (𝓝 0) := by
    simp only [knq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  -- the curves
  have hcurve : ∀ ħ, ∃ (μ : ℝ) (F F' : ℝ → Core (ptsN ħ + 1)), (0 < ħ ∧ 1 ≤ ptsN ħ ∧ (∀ s, embN (ptsN ħ + 1) (q ħ s) = V ħ (ptsN ħ) s 0 (x ħ)) ∧ totE L ħ σ (q ħ σ) ≤ E₁) →
      μ ∈ Icc 1 (Λ (N ħ)) ∧ Slow T L ħ (ptsN ħ) σ τ (V ħ (ptsN ħ)) (embN (ptsN ħ + 1) (q ħ σ)) (kn (N ħ)) μ (slowS L ħ (ptsN ħ) σ τ) ħ E₁ F F' := fun ħ => by
    by_cases hg : 0 < ħ ∧ 1 ≤ ptsN ħ ∧ (∀ s, embN (ptsN ħ + 1) (q ħ s) = V ħ (ptsN ħ) s 0 (x ħ)) ∧ totE L ħ σ (q ħ σ) ≤ E₁
    · obtain ⟨g1, g2, g3, g4⟩ := hg
      obtain ⟨μ, hμ, F, F', hS⟩ := hslow (N ħ) T hL g1 g2 hστ.le (h.flow ħ g1 (ptsN ħ)) (q ħ σ) (by rw [g3, LinearIsometryEquiv.norm_map, h.unit ħ g1]) g4 ħ g1
      exact ⟨μ, F, F', fun _ => ⟨hμ, hS⟩⟩
    · exact ⟨0, fun _ => 0, fun _ => 0, fun hg' => absurd hg' hg⟩
  choose μ F F' hcurve using hcurve
  have good : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < ħ ∧ 1 ≤ ptsN ħ ∧ (∀ s, embN (ptsN ħ + 1) (q ħ s) = V ħ (ptsN ħ) s 0 (x ħ)) ∧ totE L ħ σ (q ħ σ) ≤ E₁ := by
    filter_upwards [self_mem_nhdsWithin, p3, hq, htot] with ħ hħ h1 h2 h3
    obtain ⟨q', b1, b2⟩ := h3 σ mσ
    have e1 : q ħ σ = q' := embN_injective ((h2 σ).trans b1.symm)
    exact ⟨hħ, h1, h2, by rw [e1]; exact b2⟩
  have hcomp : ∀ ħ, 0 < ħ → (∀ s, embN (ptsN ħ + 1) (q ħ s) = V ħ (ptsN ħ) s 0 (x ħ)) → ∀ s, V ħ (ptsN ħ) s σ (embN (ptsN ħ + 1) (q ħ σ)) = V ħ (ptsN ħ) s 0 (x ħ) := fun ħ hħ h2 s => by
    rw [h2]; exact congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) ((h.flow ħ hħ (ptsN ħ)).comp 0 σ s)
  have hFnear : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc σ τ, ‖cv none (F ħ s) - V ħ (ptsN ħ) s 0 (x ħ)‖ ≤ √(kn (N ħ)) + ħ := by
    filter_upwards [good] with ħ hg s hs
    obtain ⟨hμ, hS⟩ := hcurve ħ hg
    have b1 := hS.near s hs
    rw [hcomp ħ hg.1 hg.2.2.1] at b1
    refine b1.trans (add_le_add_left (Real.sqrt_le_sqrt (div_le_self (kn0 _).le hμ.1)) _)
  have hFkin : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc σ τ, ‖cv none (F ħ s)‖ ≤ 1 ∧ kinE L ħ (F ħ s) ≤ E₁ + 1 := by
    filter_upwards [good, hħ0.eventually (gt_mem_nhds one_pos)] with ħ hg h1 s hs
    obtain ⟨hμ, hS⟩ := hcurve ħ hg
    exact ⟨hS.unit s hs, ((hS.snap hL hg.1 hs (smp' L (ptsN ħ) (cw wH) s) 1 le_rfl).kin).trans (by linarith)⟩
  -- the velocity
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun s => ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dt (cw wH) (s, θ)) (dt (cw wH) (s, θ)) := ⟨_, rfl⟩
  have cX : ContinuousOn X (Icc σ τ) := hX ▸ hw.cont_pair hL (1, 0)
  obtain ⟨X₀, hX₀⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn cX
  obtain ⟨K, hK, hKb⟩ := velJ_bound hL hστ hw hχ (show 0 ≤ E₁ + 1 by linarith)
  have hJlim : Tendsto (fun ħ => ∫ s in σ..t, |velJ L ħ hχ (cw wH) s (F ħ s) - X s|) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := σ) (b := t) (F := fun ħ s => |velJ L ħ hχ (cw wH) s (F ħ s) - X s|) (f := fun _ => 0) (l := 𝓝[>] (0 : ℝ)) (fun _ => K + X₀)
      (by
        filter_upwards [good] with ħ hg
        obtain ⟨hμ, hS⟩ := hcurve ħ hg
        refine ((((hS.velJ_cont hχ hw).sub cX).abs).mono ?_).aestronglyMeasurable measurableSet_uIoc
        rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans hsub)
      (by
        filter_upwards [self_mem_nhdsWithin, hFkin] with ħ hħ h1
        refine ae_of_all _ fun s hs => ?_
        rw [uIoc_of_le ht.1] at hs
        have hs' := hsub (Ioc_subset_Icc_self hs)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (abs_sub _ _).trans (add_le_add (hKb s hs' (F ħ s) hħ (h1 s hs').1 (h1 s hs').2) (hX₀ s hs')))
      intervalIntegrable_const
      (by
        have hb : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff, measure_singleton]
        filter_upwards [hb] with s hne hs
        rw [uIoc_of_le ht.1] at hs
        have hs' := hsub (Ioc_subset_Icc_self hs)
        have hsτ : s < τ := lt_of_le_of_ne hs'.2 hne
        have hsub' : Icc s τ ⊆ Icc σ τ := Icc_subset_Icc_left hs'.1
        have lim := (h.mono hs'.1 le_rfl).velJ_limit hL hsτ hχ hρ₁ (fun r hr => hU r (hsub' hr)) (F := fun ħ => F ħ s)
          (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hFnear.mono fun ħ h1 => h1 s hs') (by simpa using hkq.add hħ0)) (hFkin.mono fun ħ h1 => (h1 s hs').1) (show 0 ≤ E₁ + 1 by linarith) (hFkin.mono fun ħ h1 => (h1 s hs').2)
        have := (lim.sub_const (X s)).abs
        rw [hX] at this ⊢
        simpa using this)
    simpa using this
  -- the bound and its limit
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun ħ => √(kn (N ħ)) + 1 / ((ptsN ħ : ℝ) + 1) + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 / ρ ^ 2 := ⟨_, rfl⟩
  have hblim : Tendsto b (𝓝[>] 0) (𝓝 0) := by rw [hb]; simpa using (hkq.add p1).add (p2.div_const (ρ ^ 2))
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun ħ => C * ((3 + (τ - σ)) * (ρ + b ħ) + (1 + √(kn (N ħ) * Λ (N ħ))) * a ħ + (∫ s in σ..t, |velJ L ħ hχ (cw wH) s (F ħ s) - X s|) + (δ + 2 * ((√(kn (N ħ)) + ħ) * M))) := ⟨_, rfl⟩
  have hRlim : Tendsto R (𝓝[>] 0) (𝓝 (C * ((3 + (τ - σ)) * (ρ + 0) + 0 + 0 + (δ + 2 * ((0 + 0) * M))))) := by
    rw [hR]
    exact ((((((hblim.const_add ρ).const_mul (3 + (τ - σ))).add hPlim).add hJlim).add ((((hkq.add hħ0).mul_const M).const_mul 2).const_add δ)).const_mul C)
  have hRη : C * ((3 + (τ - σ)) * (ρ + 0) + 0 + 0 + (δ + 2 * ((0 + 0) * M))) < η := by
    have e1 : C * ((3 + (τ - σ)) * (ρ + 0) + 0 + 0 + (δ + 2 * ((0 + 0) * M))) = B * ρ + C * δ := by rw [hB]; ring
    rw [e1]; linarith
  have hrates := h.rates hL hZ h0 hq
  filter_upwards [good, p2.eventually (gt_mem_nhds one_pos), hTδ, hRlim.eventually (gt_mem_nhds hRη), hrates, hFnear] with ħ hg hx1 hA hRħ hrt hnr
  obtain ⟨hħ, hn, hqq, hq4⟩ := hg
  obtain ⟨hμ, hS⟩ := hcurve ħ ⟨hħ, hn, hqq, hq4⟩
  obtain ⟨A, hA1, hA2⟩ := hA
  have hyu : ‖embN (ptsN ħ + 1) (q ħ σ)‖ = 1 := by rw [hqq, LinearIsometryEquiv.norm_map, h.unit ħ hħ]
  have hgap := start_gap hL hħ σ (q ħ σ) (F ħ σ) A (c := √(kn (N ħ)) + ħ) hA1 hA2 (by rw [hqq]; exact hnr σ mσ)
  have hd₀ : 0 ≤ δ + 2 * ((√(kn (N ħ)) + ħ) * M) := by positivity
  have hder : ∀ s ∈ Icc σ τ, HasDerivAt (fun s => totE L ħ s (q ħ s)) (-2 * bonE L s (V ħ (ptsN ħ) s σ (embN (ptsN ħ + 1) (q ħ σ)))) s := fun s hs => by
    have b1 := (hrt s hs).add (waveE_deriv hL hZ (h0.trans_le hs.1))
    rw [hcomp ħ hħ hqq]
    refine (b1.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv (by ring)
    simp only [Pi.add_apply, exE]; ring
  have key := hstep (e := e ħ) (q := q ħ) ht hn hħ hx1.le (kn0 (N ħ)) (kn1 (N ħ)) hμ.1 hρ0 hρρ hS hyu (hec ħ hħ)
    (fun s _ => by rw [hcomp ħ hħ hqq, he]; exact far_le_away hρ0 _ _) (fun s _ => he1 ħ hħ s) (fun s _ => by rw [hcomp ħ hħ hqq, hqq]) hder hgap hd₀
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (key.trans ?_) hRħ
  rw [hR]
  beta_reduce
  have ie : IntervalIntegrable (e ħ) volume σ t := ((hec ħ hħ).mono hsub).intervalIntegrable_of_Icc ht.1
  rw [errQ_integral ie, hX]
  refine mul_le_mul_of_nonneg_left ?_ hC
  obtain ⟨I₁, hI₁⟩ : ∃ I, I = ∫ s in σ..t, e ħ s := ⟨_, rfl⟩
  have hI0 : 0 ≤ I₁ := hI₁ ▸ hi0 ħ
  obtain ⟨P, hPd⟩ : ∃ P, P = √(kn (N ħ) * Λ (N ħ)) := ⟨_, rfl⟩
  have hPμ : √(kn (N ħ) * μ ħ) ≤ P := by rw [hPd]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hμ.2 (kn0 _).le)
  have hP0 : 0 ≤ P := hPd ▸ Real.sqrt_nonneg _
  have hb0 : 0 ≤ ρ + b ħ := by rw [hb]; positivity
  have eqe : ∀ c : ℝ, 0 ≤ c → errQ ħ (ptsN ħ) (kn (N ħ)) (μ ħ) ρ c ≤ (ρ + b ħ) + (1 + P) * (c + ħ) := fun c hc => by
    have : (1 + √(kn (N ħ) * μ ħ)) * (c + ħ) ≤ (1 + P) * (c + ħ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [errQ, hb]; linarith
  have u1 := eqe _ (he0 ħ σ)
  have u2 := eqe _ (he0 ħ t)
  have u3 := eqe 0 le_rfl
  have hQ00 : 0 ≤ (ρ + b ħ) + (1 + P) * (0 + ħ) := by positivity
  have u4 : (t - σ) * errQ ħ (ptsN ħ) (kn (N ħ)) (μ ħ) ρ 0 ≤ (τ - σ) * ((ρ + b ħ) + (1 + P) * (0 + ħ)) :=
    (mul_le_mul_of_nonneg_left u3 (by linarith [ht.1])).trans (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hQ00)
  have u5 : (1 + √(kn (N ħ) * μ ħ)) * I₁ ≤ (1 + P) * I₁ := mul_le_mul_of_nonneg_right (by linarith) hI0
  have e5 : a ħ = e ħ σ + e ħ t + I₁ + (3 + (τ - σ)) * ħ := by rw [ha, hI₁]
  rw [← hI₁, ← hPd, e5]
  linarith

/-- **The ripples redshift as light**: if the energy of the ripples tends to `A` at the first time, and no energy escapes, then it tends to `e^(−(t − σ)) A` at every later time. -/
theorem Fw.ripple_light_limit (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) (hT : Tight L σ fun ħ => q ħ σ) {A : ℝ} (hA : Tendsto (fun ħ => exE L ħ (cw wH) σ (q ħ σ)) (𝓝[>] 0) (𝓝 A)) {t : ℝ} (ht : t ∈ Icc σ τ) :
    Tendsto (fun ħ => exE L ħ (cw wH) t (q ħ t)) (𝓝[>] 0) (𝓝 (Real.exp (-(t - σ)) * A)) := by
  have h1 := ((h.ripple_light hL hστ hZ h0 hq hT ht).add (hA.const_mul (Real.exp σ))).const_mul (Real.exp (-t))
  have e1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-t) * (0 + Real.exp σ * A) = Real.exp (-(t - σ)) * A := by rw [zero_add, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e2] at h1
  refine h1.congr fun ħ => ?_
  rw [sub_add_cancel, ← mul_assoc, e1, one_mul]

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.light_step
#print axioms RH.GravityLaw.EinsteinLimit.Fw.velJ_limit
#print axioms RH.GravityLaw.EinsteinLimit.tight_of_bounded
#print axioms RH.GravityLaw.EinsteinLimit.Fw.ripple_light
#print axioms RH.GravityLaw.EinsteinLimit.Fw.ripple_light_limit
