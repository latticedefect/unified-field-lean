import Vendor.Whole.Dec31.MixConverse.Piece

/-!
# One path of a mixture obeys the two conservation laws

Sixth file of the converse for mixtures: **`piece_law`**, on a short time on which the other paths are the same as the chosen one or apart from it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MixConverse

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit

open scoped Topology InnerProductSpace ComplexConjugate

/-- The paths of `R` are apart from the path `i` as it is at the time `σ`, at the scale `r`; the others are the path `i`, and this one moves little. -/
structure Apart (L σ τ r : ℝ) {ι : Type*} (u : ι → ℝ × ℝ → ℍ) (i : ι) (R : Finset ι) : Prop where
  slow : ∀ t ∈ Icc σ τ, ∀ θ, ‖(u i (t, θ) : ℂ) - u i (σ, θ)‖ ≤ r / 4
  same : ∀ k ∉ R, ∀ t ∈ Icc σ τ, ∀ θ, u k (t, θ) = u i (t, θ)
  apart : ∀ k ∈ R, ∃ g : ℝ → ℝ, Continuous g ∧ (∀ θ, 0 ≤ g θ ∧ g θ ≤ 1) ∧ 0 < ∫ θ in (0 : ℝ)..L, g θ ∧ ∀ t ∈ Icc σ τ, ∀ θ, g θ ≠ 0 → 2 * r ≤ ‖(u k (t, θ) : ℂ) - u i (σ, θ)‖
  seen : ∀ k ∈ R, ∃ a : ℕ × Test L, pv L (fun θ => u i (σ, θ)) a ≠ pv L (fun θ => u k (σ, θ)) a

/-- **The share of the points away from the path `i`**: zero near the path, at least `c` near the others. -/
theorem share {L σ τ r : ℝ} (hL : 0 < L) (hr : 0 < r) {ι : Type*} [Fintype ι] {u : ι → ℝ × ℝ → ℍ} {i : ι} {R : Finset ι} (hA : Apart L σ τ r u i R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b : ℂ → ℝ), (∀ v, b v ≤ 1) → (∀ v, ‖v‖ ≤ 1 / 2 → b v = 1) → (∀ v, 1 ≤ ‖v‖ → b v = 0) → ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc σ τ, ∀ (k : ι) (z : Fin (n + 1) → ℍ), z ∉ far (r / 4) (fun j : Fin (n + 1) => (u k (t, j * (L / ((n : ℝ) + 1))) : ℂ)) →
      (k ∉ R → avg b r (fun j : Fin (n + 1) => (u i (σ, j * (L / ((n : ℝ) + 1))) : ℂ)) (cz z) = 0) ∧ (k ∈ R → c ≤ avg b r (fun j : Fin (n + 1) => (u i (σ, j * (L / ((n : ℝ) + 1))) : ℂ)) (cz z)) := by
  classical
  have h1 : ∀ k, ∃ g : ℝ → ℝ, Continuous g ∧ (∀ θ, 0 ≤ g θ ∧ g θ ≤ 1) ∧ 0 < ∫ θ in (0 : ℝ)..L, g θ ∧ (k ∈ R → ∀ t ∈ Icc σ τ, ∀ θ, g θ ≠ 0 → 2 * r ≤ ‖(u k (t, θ) : ℂ) - u i (σ, θ)‖) := fun k => by
    by_cases h : k ∈ R
    · obtain ⟨g, a, b, c, d⟩ := hA.apart k h; exact ⟨g, a, b, c, fun _ => d⟩
    · exact ⟨fun _ => 1, continuous_const, fun _ => ⟨zero_le_one, le_rfl⟩, by simpa using hL, fun h' => absurd h' h⟩
  choose g gc g01 gi gd using h1
  have hne : Nonempty ι := ⟨i⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k => ∫ θ in (0 : ℝ)..L, g k θ
  obtain ⟨c, hc⟩ : ∃ c, c = (∫ θ in (0 : ℝ)..L, g k₀ θ) / (2 * L) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (gi k₀) (by positivity)
  refine ⟨c, hc0, fun b hb1 hone hzero => ?_⟩
  have hev : ∀ k, ∀ᶠ n : ℕ in atTop, L * c < ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * g k (j * (L / (n + 1))) := fun k =>
    (tendsto_riemann hL (gc k)).eventually (lt_mem_nhds (by
      refine lt_of_lt_of_le ?_ (hk₀ k)
      have := gi k₀
      rw [hc]; field_simp; linarith))
  filter_upwards [eventually_all.2 hev] with n hn t ht k z hz
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  have hzj : ∀ j : Fin (n + 1), ‖(z j : ℂ) - u k (t, j * (L / ((n : ℝ) + 1)))‖ < r / 4 := fun j => not_le.1 fun h => hz ⟨j, h⟩
  have hscale : ∀ v : ℂ, ‖r⁻¹ • v‖ = ‖v‖ / r := fun v => by rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
  constructor
  · intro hk
    refine Finset.sum_eq_zero fun j _ => ?_
    have e : b (r⁻¹ • (cz z j - (u i (σ, j * (L / ((n : ℝ) + 1))) : ℂ))) = 1 := hone _ (by
      rw [hscale, div_le_iff₀ hr]
      have h2 := hzj j
      rw [hA.same k hk t ht] at h2
      have h3 := norm_sub_le_norm_sub_add_norm_sub (z j : ℂ) (u i (t, j * (L / ((n : ℝ) + 1)))) (u i (σ, j * (L / ((n : ℝ) + 1))))
      have h4 := hA.slow t ht (j * (L / ((n : ℝ) + 1)))
      show ‖(z j : ℂ) - _‖ ≤ _
      linarith)
    rw [e, sub_self, mul_zero]
  · intro hk
    have h5 : ∀ j : Fin (n + 1), 1 / ((n + 1 : ℕ) : ℝ) * g k (j * (L / (n + 1))) ≤ 1 / ((n + 1 : ℕ) : ℝ) * (1 - b (r⁻¹ • (cz z j - (u i (σ, j * (L / ((n : ℝ) + 1))) : ℂ)))) := fun j => by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases h0 : g k (j * (L / (n + 1))) = 0
      · rw [h0]; exact sub_nonneg.2 (hb1 _)
      · have h6 := gd k hk t ht _ h0
        rw [hzero _ (by
          rw [hscale, one_le_div hr]
          have h3 := norm_sub_le_norm_sub_add_norm_sub (u k (t, j * (L / ((n : ℝ) + 1))) : ℂ) (z j) (u i (σ, j * (L / ((n : ℝ) + 1))))
          have h7 := hzj j
          rw [norm_sub_rev] at h7
          show _ ≤ ‖(z j : ℂ) - _‖
          linarith), sub_zero]
        exact (g01 k _).2
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => h5 j)
    have h8 := hn k
    have e : ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * g k (j * (L / (n + 1))) = L * ∑ j : Fin (n + 1), 1 / ((n + 1 : ℕ) : ℝ) * g k (j * (L / (n + 1))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hcast]; ring
    rw [e] at h8
    exact (lt_of_mul_lt_mul_left h8 hL.le).le

set_option maxHeartbeats 3200000 in
/-- **A path of positive weight in a mixture obeys the two conservation laws by itself.** -/
theorem piece_law {κ₀ : Type*} (T : WaveSystem κ₀) {L σ τ : ℝ} (hL : 0 < L) (hστ : σ < τ) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {x : ∀ ħ, HN (ptsN ħ + 1)} (hx : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, EnergyLe T L ħ (ptsN ħ) t E (V ħ (ptsN ħ) t 0 (x ħ)))
    {ι : Type*} [Fintype ι] {u : ι → ℝ × ℝ → ℍ} (hu : ∀ k, Path L σ τ fun r => (u k r : ℂ)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hJ : ∀ t ∈ Icc σ τ, Good L (fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) w (fun k θ => u k (t, θ)) (fun _ _ => 1) fun _ => 1)
    {i : ι} (hi : 0 < w i) {R : Finset ι} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hA : Apart L σ τ r u i R) : WeakLaw L σ τ fun p => (u i p : ℂ) := by
  classical
  have hσm : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have huc : ∀ k, ∀ t ∈ Icc σ τ, Continuous fun θ => u k (t, θ) := fun k t ht => by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    exact continuousOn_univ.1 ((hu k).cont.comp (f := fun θ : ℝ => (t, θ)) (by fun_prop : Continuous fun θ : ℝ => (t, θ)).continuousOn (s := univ) fun θ _ => ⟨ht, mem_univ _⟩)
  have hut : ∀ k, ∀ t ∈ Icc σ τ, ∀ θ, u k (t, θ) ∈ tile := fun k t ht θ => coe_mem_tileC.1 ((hu k).inside t ht θ)
  have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨p1, p2, p3⟩ := ptsN_facts
  -- the whole energy
  obtain ⟨C₀, c₀, hC₀, hc₀, hfloor⟩ := lowest_le (L := L) (σ := σ) hL
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = max (E + C₀) 0 := ⟨_, rfl⟩
  have hE₁0 : 0 ≤ E₁ := hE₁ ▸ le_max_right _ _
  have htot : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) t 0 (x ħ) ∧ ħ * (ħ * dens₀ L (ptsN ħ)) * energyN (ptsN ħ + 1) (Real.exp (-2 * t) / ħ ^ 2) q ≤ E₁ := by
    filter_upwards [self_mem_nhdsWithin, hE, tendsto_ptsN_small.eventually (gt_mem_nhds hc₀)] with ħ hħ h1 h2 t ht
    have hħ : 0 < ħ := hħ
    obtain ⟨q, a, b⟩ := energy_total T (by rw [LinearIsometryEquiv.norm_map, hx ħ hħ]) (h1 t ht) (hfloor T (ptsN ħ) ħ t hħ (le_of_lt h2) ht.1)
    refine ⟨q, a, ?_⟩
    rw [dens_eq hL hħ, gRen_eps (ptsN ħ) (by simpa using hħ.le), mul_one] at b
    exact b.trans (hE₁ ▸ le_max_left _ _)
  have hmean : ∀ t ∈ Icc σ τ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) t 0 (x ħ) ∧ ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) ≤ 2 * L * Real.exp (2 * t) * E₁ := fun t ht => by
    filter_upwards [self_mem_nhdsWithin, htot] with ħ hħ h1
    have hħ : 0 < ħ := hħ
    obtain ⟨q, a, b⟩ := h1 t ht
    refine ⟨q, a, ?_⟩
    have h2 : Real.exp (-2 * t) / ħ ^ 2 * meanV (V ħ (ptsN ħ) t 0 (x ħ)) ≤ energyN (ptsN ħ + 1) (Real.exp (-2 * t) / ħ ^ 2) q := by
      rw [← a]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)
    have hd := dens₀_pos hL (ptsN ħ)
    have h3 := (mul_le_mul_of_nonneg_left h2 (show 0 ≤ ħ * (ħ * dens₀ L (ptsN ħ)) by positivity)).trans b
    have hexp : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
    have e1 : ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) = 2 * L * Real.exp (2 * t) * (ħ * (ħ * dens₀ L (ptsN ħ)) * (Real.exp (-2 * t) / ħ ^ 2 * meanV (V ħ (ptsN ħ) t 0 (x ħ)))) := by
      have e0 : 2 * L * Real.exp (2 * t) * (ħ * (ħ * dens₀ L (ptsN ħ)) * (Real.exp (-2 * t) / ħ ^ 2 * meanV (V ħ (ptsN ħ) t 0 (x ħ)))) = ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) * (Real.exp (2 * t) * Real.exp (-2 * t)) := by
        obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = Real.exp (2 * t) := ⟨_, rfl⟩
        obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = Real.exp (-2 * t) := ⟨_, rfl⟩
        rw [dens₀, ← ha₁, ← ha₂]; field_simp
      rw [e0, hexp, mul_one]
    rw [e1]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hbad : ∀ t ∈ Icc σ τ, ∀ ρ : ℝ, 0 < ρ → Tendsto (fun ħ => ‖indV (meas_bad (L := L) ρ (fun k θ => u k (t, θ)) (ptsN ħ)) (V ħ (ptsN ħ) t 0 (x ħ))‖) (𝓝[>] 0) (𝓝 0) := fun t ht ρ hρ =>
    on_union hL tendsto_ptsN (fun k => huc k t ht) (fun k θ => hut k t ht θ) (hJ t ht) (hmean t ht) hρ
  -- the cut-off
  obtain ⟨A, hA1, hAq⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (j : Fin (n + 1)), |((u i (σ, j * (L / ((n : ℝ) + 1))) : ℂ)).im| ≤ A := by
    obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn (f := fun θ => ((u i (σ, θ) : ℂ)).im) (Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp (huc i σ hσm))).continuousOn
    exact ⟨A, (norm_nonneg _).trans (hA 0 ⟨le_rfl, hL.le⟩), fun n j => hA _ (site_mem hL j)⟩
  obtain ⟨c, hc, hshare⟩ := share hL hr hA
  obtain ⟨b, hb0, hb1, hone, hzero, K, P, hP, hcut⟩ := exists_cut hc hA1 hr hr1
  have hshare := tendsto_ptsN.eventually (hshare b hb1 hone hzero)
  have cut : ∀ ħ : ℝ, CutD (fun ζ => gOne c (avg b r (fun j : Fin (ptsN ħ + 1) => (u i (σ, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ)) ζ)) (fun z => tOne c (avg b r (fun j : Fin (ptsN ħ + 1) => (u i (σ, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ)) (cz z))) K (P / ((ptsN ħ + 1 : ℕ) : ℝ)) :=
    fun ħ => hcut (Nat.le_add_left 1 _) _ fun j => hAq _ j
  -- a function of the core near the state at the first time
  have hcore : ∀ ħ : ℝ, ∃ F : Core (ptsN ħ + 1), 0 < ħ → (∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) σ 0 (x ħ) ∧ ħ * (ħ * dens₀ L (ptsN ħ)) * energyN (ptsN ħ + 1) (Real.exp (-2 * σ) / ħ ^ 2) q ≤ E₁) →
      ‖cv none F‖ ≤ 1 ∧ ‖cv none F - V ħ (ptsN ħ) σ 0 (x ħ)‖ ≤ 2 * ħ ∧ ħ * (ħ * dens₀ L (ptsN ħ)) * energyN (ptsN ħ + 1) (Real.exp (-2 * σ) / ħ ^ 2) (toQ F) ≤ E₁ + ħ := fun ħ => by
    by_cases h : 0 < ħ ∧ ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) σ 0 (x ħ) ∧ ħ * (ħ * dens₀ L (ptsN ħ)) * energyN (ptsN ħ + 1) (Real.exp (-2 * σ) / ħ ^ 2) q ≤ E₁
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    obtain ⟨hħ, q, hq, hqE⟩ := h
    obtain ⟨F, f1, f2, -⟩ := exists_core_near q (Real.exp (-2 * σ) / ħ ^ 2) (ħ * (ħ * dens₀ L (ptsN ħ))) 0 hħ
    rw [hq] at f1
    have nX : ‖V ħ (ptsN ħ) σ 0 (x ħ)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hx ħ hħ]
    have nF : ‖cv none F‖ ≤ 1 + ħ := by
      have := norm_le_norm_add_norm_sub' (cv none F) (V ħ (ptsN ħ) σ 0 (x ħ)); linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 + ħ)⁻¹ := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s * (1 + ħ) = 1 := by rw [hs]; exact inv_mul_cancel₀ (by positivity)
    have hs2 : s ≤ 1 := by nlinarith
    have ns : ‖((s : ℝ) : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    refine ⟨((s : ℝ) : ℂ) • F, fun _ _ => ⟨?_, ?_, ?_⟩⟩
    · rw [map_smul, norm_smul, ns]; nlinarith [norm_nonneg (cv none F)]
    · rw [map_smul]
      have e : ((s : ℝ) : ℂ) • cv none F - V ħ (ptsN ħ) σ 0 (x ħ) = (cv none F - V ħ (ptsN ħ) σ 0 (x ħ)) - ((1 - s : ℝ) : ℂ) • cv none F := by push_cast; rw [sub_smul, one_smul]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have : (1 - s) * ‖cv none F‖ ≤ (1 - s) * (1 + ħ) := mul_le_mul_of_nonneg_left nF (by linarith)
      nlinarith
    · rw [map_smul, energyN_smul, ns]
      have h3 := (abs_le.1 f2).2
      have hd := dens₀_pos hL (ptsN ħ)
      have h4 : 0 ≤ energyN (ptsN ħ + 1) (Real.exp (-2 * σ) / ħ ^ 2) (toQ F) := (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2 * ((ptsN ħ + 1 : ℕ) : ℝ) * ‖embN (ptsN ħ + 1) (toQ F)‖ ^ 2).trans (energyN_lower_bound (ptsN ħ + 1) (by positivity) (toQ F))
      have h5 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs2
      have h6 : 0 ≤ ħ * (ħ * dens₀ L (ptsN ħ)) * energyN (ptsN ħ + 1) (Real.exp (-2 * σ) / ħ ^ 2) (toQ F) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h5 h6]
  choose F hF using hcore
  have hF' : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖cv none (F ħ)‖ ≤ 1 ∧ ‖cv none (F ħ) - V ħ (ptsN ħ) σ 0 (x ħ)‖ ≤ 2 * ħ ∧ ħ * (ħ * dens₀ L (ptsN ħ)) * energyN (ptsN ħ + 1) (Real.exp (-2 * σ) / ħ ^ 2) (toQ (F ħ)) ≤ E₁ + ħ := by
    filter_upwards [self_mem_nhdsWithin, htot] with ħ hħ h1 using hF ħ hħ (h1 σ hσm)
  -- the states from the first time on
  have hcomp : ∀ ħ, 0 < ħ → ∀ t, V ħ (ptsN ħ) t σ (V ħ (ptsN ħ) σ 0 (x ħ)) = V ħ (ptsN ħ) t 0 (x ħ) := fun ħ hħ t =>
    congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) ((hV ħ hħ (ptsN ħ)).comp 0 σ t)
  have hnear : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, ‖V ħ (ptsN ħ) t σ (cv none (F ħ)) - V ħ (ptsN ħ) t 0 (x ħ)‖ ≤ 2 * ħ := by
    filter_upwards [self_mem_nhdsWithin, hF'] with ħ hħ h1 t
    rw [← hcomp ħ hħ t, ← map_sub, LinearIsometryEquiv.norm_map]; exact h1.2.1
  obtain ⟨y, hyd⟩ : ∃ y : ∀ ħ, HN (ptsN ħ + 1), y = fun ħ => mulOp (cut ħ).W (cv none (F ħ)) := ⟨_, rfl⟩
  -- the energies
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : ℝ, E₂ = 2 * (E₁ + 1) + 2 * P ^ 2 / L := ⟨_, rfl⟩
  have hE₂0 : 0 ≤ E₂ := by rw [hE₂]; positivity
  have hyE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ v : QN (ptsN ħ + 1), embN (ptsN ħ + 1) v = y ħ ∧ ħ * (ħ * dens₀ L (ptsN ħ)) * energyN (ptsN ħ + 1) (Real.exp (-2 * σ) / ħ ^ 2) v ≤ E₂ := by
    filter_upwards [self_mem_nhdsWithin, hF', hħ0.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h2
    have hħ : 0 < ħ := hħ
    obtain ⟨v, v1, v2⟩ := cut_energy T (cut ħ) (F ħ) (ε := Real.exp (-2 * σ) / ħ ^ 2) (by positivity)
    refine ⟨v, by rw [v1, hyd], ?_⟩
    have hd := dens₀_pos hL (ptsN ħ)
    refine (mul_le_mul_of_nonneg_left v2 (by positivity)).trans ?_
    have e1 : ħ * (ħ * dens₀ L (ptsN ħ)) * (4 * ((ptsN ħ + 1 : ℕ) : ℝ) * (P / ((ptsN ħ + 1 : ℕ) : ℝ)) ^ 2 * ‖cv none (F ħ)‖ ^ 2) = 2 * P ^ 2 / L * (ħ ^ 2 * ‖cv none (F ħ)‖ ^ 2) := by
      rw [dens₀]; push_cast; field_simp; ring
    have h3 : ħ ^ 2 * ‖cv none (F ħ)‖ ^ 2 ≤ 1 := mul_le_one₀ (pow_le_one₀ hħ.le h2.le) (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h1.1)
    rw [mul_add, e1, hE₂]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * P ^ 2 / L by positivity)
    linarith [h1.2.2]
  -- where the cut-offs live
  have hθ : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, ∀ X : HN (ptsN ħ + 1), ‖mulOp (cut ħ).Θ X‖ ≤ ‖indV (meas_bad (L := L) (r / 4) (fun k θ => u k (t, θ)) (ptsN ħ)) X‖ := by
    filter_upwards [hshare] with ħ hs t ht X
    refine ind_le_of _ ?_
    filter_upwards [mulOp_ae (cut ħ).Θ X, indV_ae (meas_bad (L := L) (r / 4) (fun k θ => u k (t, θ)) (ptsN ħ)) X] with z a1 a2
    rw [a1, a2]
    by_cases hz : z ∈ bad L (r / 4) (fun k θ => u k (t, θ)) (ptsN ħ)
    · rw [indicator_of_mem hz, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (bcf_le z)
    · rw [indicator_of_notMem hz]
      obtain ⟨k, hk⟩ : ∃ k, z ∉ far (r / 4) (fun j : Fin (ptsN ħ + 1) => (u k (t, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ)) := by
        by_contra hc; push Not at hc; exact hz (mem_iInter.2 hc)
      obtain ⟨s1, s2⟩ := hs t ht k z hk
      have : (cut ħ).Θ z = 0 := by
        show ((tOne c _ : ℝ) : ℂ) = 0
        rw [t_zero hc (by by_cases h : k ∈ R; exacts [Or.inr (s2 h), Or.inl (s1 h).le]), Complex.ofReal_zero]
      rw [this, zero_mul]
  have hWfar : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, ∀ ρ ρ' : ℝ, ρ' ≤ ρ → ρ' ≤ r / 4 → ∀ X : HN (ptsN ħ + 1), ‖indV (measurableSet_far ρ fun j : Fin (ptsN ħ + 1) => (u i (t, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ)) (mulOp (cut ħ).W X)‖ ≤
      ‖indV (meas_bad (L := L) ρ' (fun k θ => u k (t, θ)) (ptsN ħ)) X‖ := by
    filter_upwards [hshare] with ħ hs t ht ρ ρ' h1 h2 X
    refine ind_le_of _ ?_
    filter_upwards [mulOp_ae (cut ħ).W X, indV_ae (measurableSet_far ρ fun j : Fin (ptsN ħ + 1) => (u i (t, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ)) (mulOp (cut ħ).W X), indV_ae (meas_bad (L := L) ρ' (fun k θ => u k (t, θ)) (ptsN ħ)) X] with z a1 a2 a3
    rw [a2, a3]
    by_cases hz : z ∈ bad L ρ' (fun k θ => u k (t, θ)) (ptsN ħ)
    · rw [indicator_of_mem hz]
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [a1, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (bcf_le z)
    · rw [indicator_of_notMem hz, norm_zero]
      obtain ⟨k, hk⟩ : ∃ k, z ∉ far ρ' (fun j : Fin (ptsN ħ + 1) => (u k (t, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ)) := by
        by_contra hc; push Not at hc; exact hz (mem_iInter.2 hc)
      by_cases h : k ∈ R
      · have s2 := (hs t ht k z fun h' => hk (far_mono h2 _ h')).2 h
        have : (cut ħ).W z = 0 := by
          show ((gOne c _ : ℝ) : ℂ) = 0
          rw [g_zero hc (by linarith), Complex.ofReal_zero]
        have e : (mulOp (cut ħ).W X : HN (ptsN ħ + 1)) z = 0 := by rw [a1, this, zero_mul]
        by_cases hzf : z ∈ far ρ fun j : Fin (ptsN ħ + 1) => (u i (t, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ)
        · rw [indicator_of_mem hzf, e, norm_zero]
        · rw [indicator_of_notMem hzf, norm_zero]
      · have hzf : z ∉ far ρ fun j : Fin (ptsN ħ + 1) => (u i (t, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ) := fun h' => hk (by
          have := far_mono h1 _ h'
          simpa only [hA.same k h t ht] using this)
        rw [indicator_of_notMem hzf, norm_zero]
  -- the piece keeps a fixed part of the norm
  obtain ⟨m, hm0, hmass⟩ : ∃ m : ℝ, 0 < m ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), m ≤ ‖y ħ‖ := by
    obtain ⟨ρ₀, m, hρ₀, hm, hev⟩ := mass_apart hL tendsto_ptsN (fun k => huc k σ hσm) (hJ σ hσm) (by
      filter_upwards [self_mem_nhdsWithin] with ħ hħ; rw [LinearIsometryEquiv.norm_map, hx ħ hħ]) hw hi R hA.seen
    obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = min ρ₀ (r / 4) := ⟨_, rfl⟩
    have hρ'0 : 0 < ρ' := by rw [hρ']; positivity
    have h1 := ((hbad σ hσm ρ' hρ'0).pow 2).eventually (gt_mem_nhds (show (0 : ℝ) ^ 2 < m / 2 by rw [zero_pow two_ne_zero]; positivity))
    refine ⟨√(m / 2) / 2, by positivity, ?_⟩
    have hsm : 0 < √(m / 2) := Real.sqrt_pos.2 (by positivity)
    filter_upwards [hev, h1, hshare, hF', hħ0.eventually (gt_mem_nhds (show 0 < √(m / 2) / 4 by positivity))] with ħ g1 g2 hs g4 g5
    obtain ⟨X, hX⟩ : ∃ X, X = V ħ (ptsN ħ) σ 0 (x ħ) := ⟨_, rfl⟩
    rw [← hX] at g1 g2 g4
    have h2 := sq_le_add (A := X - indV (meas_nearR (L := L) ρ₀ (fun k θ => u k (σ, θ)) R (ptsN ħ)) X) (B := mulOp (cut ħ).W X) (C := indV (meas_bad (L := L) ρ' (fun k θ => u k (σ, θ)) (ptsN ħ)) X) (k := 1) (by
      filter_upwards [Lp.coeFn_sub X (indV (meas_nearR (L := L) ρ₀ (fun k θ => u k (σ, θ)) R (ptsN ħ)) X), indV_ae (meas_nearR (L := L) ρ₀ (fun k θ => u k (σ, θ)) R (ptsN ħ)) X, mulOp_ae (cut ħ).W X, indV_ae (meas_bad (L := L) ρ' (fun k θ => u k (σ, θ)) (ptsN ħ)) X] with z a1 a2 a3 a4
      rw [a1, Pi.sub_apply, a2, a3, a4, one_mul]
      by_cases hn : z ∈ nearR L ρ₀ (fun k θ => u k (σ, θ)) R (ptsN ħ)
      · rw [indicator_of_mem hn, sub_self, norm_zero, zero_pow two_ne_zero]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      · rw [indicator_of_notMem hn, sub_zero]
        by_cases hz : z ∈ bad L ρ' (fun k θ => u k (σ, θ)) (ptsN ħ)
        · rw [indicator_of_mem hz]; exact le_add_of_nonneg_left (sq_nonneg _)
        · obtain ⟨k, hk⟩ : ∃ k, z ∉ far ρ' (fun j : Fin (ptsN ħ + 1) => (u k (σ, j * (L / ((ptsN ħ : ℝ) + 1))) : ℂ)) := by
            by_contra hc; push Not at hc; exact hz (mem_iInter.2 hc)
          have hkR : k ∉ R := fun h => hn (mem_iUnion₂.2 ⟨k, h, fun h' => hk (far_mono (hρ' ▸ min_le_left _ _) _ h')⟩)
          have s1 := (hs σ hσm k z fun h' => hk (far_mono (hρ' ▸ min_le_right _ _) _ h')).1 hkR
          have : (cut ħ).W z = 1 := by
            show ((gOne c _ : ℝ) : ℂ) = 1
            rw [g_one hc (s1.le.trans (by positivity)), Complex.ofReal_one]
          rw [this, one_mul]; exact le_add_of_nonneg_right (sq_nonneg _))
    have h3 : √(m / 2) ≤ ‖mulOp (cut ħ).W X‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, by linarith⟩
    have h4 : ‖mulOp (cut ħ).W X‖ ≤ ‖y ħ‖ + 2 * ħ := by
      have e : mulOp (cut ħ).W X = y ħ - mulOp (cut ħ).W (cv none (F ħ) - X) := by rw [hyd, map_sub]; abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add_right ((mul_le_one bcf_le _).trans g4.2.1) _)
    linarith
  -- cut and move
  have hmove : ∀ t ∈ Icc σ τ, Tendsto (fun ħ => ‖V ħ (ptsN ħ) t σ (y ħ) - mulOp (cut ħ).W (V ħ (ptsN ħ) t σ (cv none (F ħ)))‖) (𝓝[>] 0) (𝓝 0) := fun t ht => by
    obtain ⟨C, hC, hmv⟩ := cut_move (σ := σ) (τ := τ) hL hE₂0 hP
    obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℝ, e = fun ħ s => ‖mulOp (cut ħ).Θ (V ħ (ptsN ħ) s σ (cv none (F ħ)))‖ := ⟨_, rfl⟩
    have he0 : ∀ ħ s, 0 ≤ e ħ s := fun ħ s => he ▸ norm_nonneg _
    have he1 : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s, e ħ s ≤ 1 := hF'.mono fun ħ h1 s => by rw [he]; exact (mul_le_one bcf_le _).trans (by rw [LinearIsometryEquiv.norm_map]; exact h1.1)
    have hec : ∀ ħ, 0 < ħ → Continuous (e ħ) := fun ħ hħ => by rw [he]; exact ((mulOp (cut ħ).Θ).continuous.comp ((hV ħ hħ (ptsN ħ)).continuous σ _)).norm
    have hpt : ∀ s ∈ Icc σ τ, Tendsto (fun ħ => e ħ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
      have h1 := (hbad s hs (r / 4) (by positivity)).add (hħ0.const_mul 2)
      rw [mul_zero, add_zero] at h1
      refine squeeze_zero' (.of_forall fun ħ => he0 ħ s) ?_ h1
      filter_upwards [hθ, hnear] with ħ h2 h3
      have e1 : mulOp (cut ħ).Θ (V ħ (ptsN ħ) s σ (cv none (F ħ))) = mulOp (cut ħ).Θ (V ħ (ptsN ħ) s 0 (x ħ)) + mulOp (cut ħ).Θ (V ħ (ptsN ħ) s σ (cv none (F ħ)) - V ħ (ptsN ħ) s 0 (x ħ)) := by rw [← map_add]; congr 1; abel
      rw [he]; simp only
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add (h2 s hs _) ((mul_le_one bcf_le _).trans (h3 s)))
    have hint : Tendsto (fun ħ => ∫ s in σ..τ, e ħ s) (𝓝[>] 0) (𝓝 0) := by
      have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := σ) (b := τ) (F := e) (f := fun _ => 0) (l := 𝓝[>] (0 : ℝ)) (fun _ => 1)
        (by filter_upwards [self_mem_nhdsWithin] with ħ hħ using (hec ħ hħ).aestronglyMeasurable)
        (by filter_upwards [he1] with ħ h1 using ae_of_all _ fun s _ => by rw [Real.norm_of_nonneg (he0 ħ s)]; exact h1 s)
        intervalIntegrable_const
        (ae_of_all _ fun s hs => by rw [uIoc_of_le hστ.le] at hs; exact hpt s (Ioc_subset_Icc_self hs))
      simpa using this
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    -- the number κ
    obtain ⟨κ, hκ, hκ1, hval⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 2 * (κ ^ 2 + 0) + √(8 * (κ ^ 2 + 0) + 3 * ((τ - σ) * (C * (κ + 2 * κ)))) < δ := by
      have h1 : Continuous fun κ : ℝ => 2 * (κ ^ 2 + 0) + √(8 * (κ ^ 2 + 0) + 3 * ((τ - σ) * (C * (κ + 2 * κ)))) := by fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h3 := h2.eventually (gt_mem_nhds (show _ < δ by simpa using hδ))
      obtain ⟨κ, a, b, c⟩ := (h3.and ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (one_pos (α := ℝ)))))).exists
      exact ⟨κ, b, le_of_lt c, a⟩
    obtain ⟨Λ, hΛ, hslow⟩ := exists_slow hE₂0 (show 0 < κ ^ 4 by positivity)
    obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, I = fun ħ => (τ - σ) * (C * (κ + (κ ^ 2 + κ ^ 2 + 1 / ((ptsN ħ : ℝ) + 1) + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 / (κ ^ 2) ^ 2 + (1 + √(κ ^ 4 * Λ)) * ħ) / κ) + 2 * ħ) + C * ((1 + √(κ ^ 4 * Λ)) / κ) * ∫ s in σ..τ, e ħ s := ⟨_, rfl⟩
    have hIlim : Tendsto I (𝓝[>] 0) (𝓝 ((τ - σ) * (C * (κ + 2 * κ)))) := by
      have h1 := ((((((tendsto_const_nhds (x := κ ^ 2 + κ ^ 2)).add p1).add (p2.div_const ((κ ^ 2) ^ 2))).add (hħ0.const_mul (1 + √(κ ^ 4 * Λ)))).div_const κ).const_add κ).const_mul C
      have h2 := ((h1.add (hħ0.const_mul 2)).const_mul (τ - σ)).add (hint.const_mul (C * ((1 + √(κ ^ 4 * Λ)) / κ)))
      rw [hI]
      convert h2 using 2
      have : (κ ^ 2 + κ ^ 2) / κ = 2 * κ := by field_simp; ring
      simp only [add_zero, zero_div, mul_zero, this]
    have hB : Tendsto (fun ħ => 2 * (κ ^ 2 + ħ) + √(8 * (κ ^ 2 + ħ) + 3 * I ħ)) (𝓝[>] 0) (𝓝 (2 * (κ ^ 2 + 0) + √(8 * (κ ^ 2 + 0) + 3 * ((τ - σ) * (C * (κ + 2 * κ)))))) :=
      ((hħ0.const_add _).const_mul 2).add ((((hħ0.const_add _).const_mul 8).add (hIlim.const_mul 3)).sqrt)
    filter_upwards [self_mem_nhdsWithin, hF', hyE, p3, p2.eventually (gt_mem_nhds one_pos), he1, hB.eventually (gt_mem_nhds hval)] with ħ hħ f1 ⟨v, v1, v2⟩ hn hx1 h1 h2
    have hħ : 0 < ħ := hħ
    have hflow := hV ħ hħ (ptsN ħ)
    have hε : eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) σ = Real.exp (-2 * σ) / ħ ^ 2 := by rw [gRen_eps (ptsN ħ) (by simpa using hħ.le), mul_one]
    have hħ1 : ħ ≤ 1 := by
      have : 1 ≤ ((ptsN ħ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ptsN ħ)])
      nlinarith
    have nv : ‖embN (ptsN ħ + 1) v‖ ≤ 1 := by rw [v1, hyd]; exact (mul_le_one bcf_le _).trans f1.1
    obtain ⟨μ, hμ, A₁, A₂, sA⟩ := hslow T hL hħ hn hστ.le hflow v nv (by rw [dens_eq hL hħ, hε]; exact v2) ħ hħ
    obtain ⟨μ', hμ', B₁, B₂, sB⟩ := hslow T hL hħ hn hστ.le hflow (toQ (F ħ)) f1.1 (by
      rw [dens_eq hL hħ, hε]
      have : 0 ≤ 2 * P ^ 2 / L := by positivity
      rw [hE₂]; linarith [f1.2.2]) ħ hħ
    rw [v1, hyd] at sA
    have h3 := hmv (cut ħ) hħ hx1.le hκ hκ1 hμ.1 hμ'.1 f1.1 (hflow.refl σ) sA sB (e ħ) (hec ħ hħ).continuousOn (fun s _ => h1 s) (fun s _ => by rw [he]) t ht
    have h4 : ∫ s in σ..τ, (C * (κ + errQ ħ (ptsN ħ) (κ ^ 4) μ' (κ ^ 2) (e ħ s) / κ) + 2 * ħ) ≤ I ħ := by
      have hsq : √(κ ^ 4 * μ') ≤ √(κ ^ 4 * Λ) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hμ'.2 (by positivity))
      have hs4 : √(κ ^ 4) = κ ^ 2 := by rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
      obtain ⟨c1, hc1⟩ : ∃ c1, c1 = C * (κ + (κ ^ 2 + κ ^ 2 + 1 / ((ptsN ħ : ℝ) + 1) + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 / (κ ^ 2) ^ 2 + (1 + √(κ ^ 4 * Λ)) * ħ) / κ) + 2 * ħ := ⟨_, rfl⟩
      obtain ⟨c2, hc2⟩ : ∃ c2, c2 = C * ((1 + √(κ ^ 4 * Λ)) / κ) := ⟨_, rfl⟩
      have ie : IntervalIntegrable (e ħ) volume σ τ := (hec ħ hħ).intervalIntegrable _ _
      have e1 : I ħ = ∫ s in σ..τ, (c1 + c2 * e ħ s) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (ie.const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, hI, hc1, hc2]
      rw [e1]
      refine intervalIntegral.integral_mono_on hστ.le (Continuous.intervalIntegrable (by have := hec ħ hħ; unfold errQ; fun_prop) _ _) (intervalIntegrable_const.add (ie.const_mul _)) fun s _ => ?_
      have e2 : errQ ħ (ptsN ħ) (κ ^ 4) μ' (κ ^ 2) (e ħ s) ≤ κ ^ 2 + κ ^ 2 + 1 / ((ptsN ħ : ℝ) + 1) + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 / (κ ^ 2) ^ 2 + (1 + √(κ ^ 4 * Λ)) * ħ + (1 + √(κ ^ 4 * Λ)) * e ħ s := by
        rw [errQ, hs4]
        have := mul_le_mul_of_nonneg_right hsq (add_nonneg (he0 ħ s) hħ.le)
        linarith
      have e3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e2 hκ.le) hC
      rw [hc1, hc2]
      have e4 : C * ((κ ^ 2 + κ ^ 2 + 1 / ((ptsN ħ : ℝ) + 1) + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 / (κ ^ 2) ^ 2 + (1 + √(κ ^ 4 * Λ)) * ħ + (1 + √(κ ^ 4 * Λ)) * e ħ s) / κ) =
          C * ((κ ^ 2 + κ ^ 2 + 1 / ((ptsN ħ : ℝ) + 1) + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 / (κ ^ 2) ^ 2 + (1 + √(κ ^ 4 * Λ)) * ħ) / κ) + C * ((1 + √(κ ^ 4 * Λ)) / κ) * e ħ s := by ring
      rw [e4] at e3
      linarith
    have h5 : √(8 * (κ ^ 2 + ħ) + 3 * ∫ s in σ..τ, (C * (κ + errQ ħ (ptsN ħ) (κ ^ 4) μ' (κ ^ 2) (e ħ s) / κ) + 2 * ħ)) ≤ √(8 * (κ ^ 2 + ħ) + 3 * I ħ) := Real.sqrt_le_sqrt (by linarith)
    rw [dist_zero_right, norm_norm, hyd]
    exact (h3.trans (add_le_add_right h5 _)).trans_lt h2
  -- the piece made of length one
  obtain ⟨xp, hxp⟩ : ∃ xp : ∀ ħ, HN (ptsN ħ + 1), xp = fun ħ => if y ħ = 0 then x ħ else V ħ (ptsN ħ) 0 σ (((‖y ħ‖⁻¹ : ℝ) : ℂ) • y ħ) := ⟨_, rfl⟩
  have nxp : ∀ ħ, 0 < ħ → ‖xp ħ‖ = 1 := fun ħ hħ => by
    rw [hxp]; simp only
    split_ifs with h
    · exact hx ħ hħ
    · rw [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have hxpt : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, V ħ (ptsN ħ) t 0 (xp ħ) = ((‖y ħ‖⁻¹ : ℝ) : ℂ) • V ħ (ptsN ħ) t σ (y ħ) := by
    filter_upwards [self_mem_nhdsWithin, hmass] with ħ hħ h1 t
    have h2 : y ħ ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
    rw [hxp]; simp only
    rw [if_neg h2, ← map_smul]
    exact congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (((‖y ħ‖⁻¹ : ℝ) : ℂ) • y ħ)) ((hV ħ hħ (ptsN ħ)).comp σ 0 t)
  refine weakLaw_of_follow T hL hστ hV (hu i) nxp (E := (m ^ 2)⁻¹ * E₂) ?_ fun t ht v h => ?_
  · filter_upwards [self_mem_nhdsWithin, hmass, hyE, hxpt] with ħ hħ h1 ⟨v, v1, v2⟩ h3 t ht
    have hħ : 0 < ħ := hħ
    refine energyLe_of_form hL hħ T (hV ħ hħ (ptsN ħ)) (nxp ħ hħ) (q₀ := ((‖y ħ‖⁻¹ : ℝ) : ℂ) • v) ?_ ?_ ht.1
    · rw [map_smul, v1, h3 σ, (hV ħ hħ (ptsN ħ)).refl]; rfl
    · rw [energyN_smul, Complex.norm_real, norm_inv, norm_norm, inv_pow]
      have h4 : (‖y ħ‖ ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hm0.le h1 2)
      calc _ = (‖y ħ‖ ^ 2)⁻¹ * (ħ * (ħ * dens₀ L (ptsN ħ)) * energyN (ptsN ħ + 1) (Real.exp (-2 * σ) / ħ ^ 2) v) := by ring
        _ ≤ (‖y ħ‖ ^ 2)⁻¹ * E₂ := mul_le_mul_of_nonneg_left v2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hE₂0
  · have key := fields_of_far hL tendsto_ptsN (huc i t ht) (ψ := fun ħ => V ħ (ptsN ħ) t 0 (xp ħ)) (by filter_upwards [self_mem_nhdsWithin] with ħ hħ; rw [LinearIsometryEquiv.norm_map, nxp ħ hħ]) (fun ρ hρ => by
      have h1 := ((hmove t ht).add ((hbad t ht (min ρ (r / 4)) (by positivity)).add (hħ0.const_mul 2))).const_mul m⁻¹
      simp only [mul_zero, add_zero] at h1
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1
      filter_upwards [hmass, hxpt, hWfar, hnear] with ħ g1 g2 g3 g4
      rw [g2 t, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
      refine mul_le_mul (inv_anti₀ hm0 g1) ?_ (norm_nonneg _) (by positivity)
      obtain ⟨Y, hY⟩ : ∃ Y, Y = V ħ (ptsN ħ) t σ (cv none (F ħ)) := ⟨_, rfl⟩
      obtain ⟨X, hX⟩ : ∃ X, X = V ħ (ptsN ħ) t 0 (x ħ) := ⟨_, rfl⟩
      have g4 := g4 t
      rw [← hY, ← hX] at g4
      rw [← hY, ← hX]
      have e1 : V ħ (ptsN ħ) t σ (y ħ) = (V ħ (ptsN ħ) t σ (y ħ) - mulOp (cut ħ).W Y) + (mulOp (cut ħ).W X + mulOp (cut ħ).W (Y - X)) := by rw [map_sub]; abel
      rw [e1, map_add, map_add, ← e1]
      refine (norm_add_le _ _).trans (add_le_add (norm_ind_le _ _) ((norm_add_le _ _).trans (add_le_add (g3 t ht ρ _ (min_le_left _ _) (min_le_right _ _) X) ((norm_ind_le _ _).trans ((mul_le_one bcf_le _).trans g4))))))
      (v, h)
    refine key.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have hflow := hV ħ hħ (ptsN ħ)
    have e2 : V ħ (ptsN ħ) 0 t (V ħ (ptsN ħ) t 0 (xp ħ)) = xp ħ := by
      have := congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (xp ħ)) (hflow.comp 0 t 0)
      rw [hflow.refl] at this
      exact this
    have e3 := (V ħ (ptsN ħ) 0 t).inner_map_map (V ħ (ptsN ħ) t 0 (xp ħ)) (phaseOp (smear L (fun _ => obsO) (ptsN ħ) v h) (V ħ (ptsN ħ) t 0 (xp ħ)))
    rw [e2] at e3
    exact e3.symm

end RH.GravityLaw.MixConverse

#print axioms RH.GravityLaw.MixConverse.piece_law
