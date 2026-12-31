import Vendor.Whole.Dec30.EinsteinLimit.VacPacketLat
import Vendor.Whole.Dec30.EinsteinLimit.VacPacketEnergy

/-!
# States that follow a wave and start with its energy

* **`fol_sharp`**: for a wave map in the open table and every accuracy `η` there are `c > 0` and `n₀` such that for `n ≥ n₀` and `ħ (n + 1)⁴⁸ ≤ c` some unit state of the lattice follows the wave on `[a, b]` to the accuracy `η`, and its energy at the time `a`, in the
  units of the classical lattice, is at most `waveE L Z a + η`: half the integral of `|Z_t|² + e^{−2a} |Z_θ|²`.

The proof is that of `fol_rate_energy` (`RateLimit.lean`) with the lattice of `exists_lattice_sharp` (`VacPacketLat.lean`), which is near the wave also in its velocities and slopes, and with the energy of the packet of `VacPacketEnergy.lean`: a Riemann sum for `waveE`, up to `η`.
The constants are chosen in this order: `δ`, the compact part of the table, the constant `C` of the lattice; then `θ` and `ε` from `η`, the radius `ρ₁/(n + 1)` of the cut-off from `ε`, and last `n₀` and `c`.

Used by name: `exists_lattice_sharp`, `energy_start_sharp`, `energy_normed`, `waveE_riemann`, `follow_rayPath_rel` (`StepRate.lean`), `exists_rayPath_of_width`, `width_coeffs` (`Phase.lean`), `exists_riccati_bound` (`RiccatiBound.lean`), `dataBound_of`, `relE_small`,
`small_conditions`, `im_tileC` (`Rate.lean`), `exists_cutoff_poly` (`Uniform.lean`), `exists_longer`, `per_all` (`Limit.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace ComplexConjugate

universe u

/-- The choice of the small numbers of `fol_sharp`. -/
theorem packet_budget {k₀ v₀ W Lκ P w η θ ε e₁ : ℝ} (hW : 0 ≤ W) (hLκ : 0 ≤ Lκ) (hη : 0 < η) (hθ : 0 < θ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hk₀ : k₀ ≤ P) (hr : k₀ + W * v₀ ≤ w + η / 4)
    (h1 : θ * (P + Lκ) ≤ η / 8) (h2 : Lκ * ε * (1 + W) ≤ η / 8) (h3 : e₁ ≤ η / 8) : (1 + θ) * (k₀ + 1 / 2 * (Lκ * ε)) + e₁ + W * (v₀ + 1 / 2 * (Lκ * ε)) ≤ w + η := by
  have a1 : Lκ * ε ≤ Lκ := mul_le_of_le_one_right hLκ hε1
  have a0 : 0 ≤ Lκ * ε := by positivity
  have a2 : θ * (k₀ + 1 / 2 * (Lκ * ε)) ≤ θ * (P + Lκ) := mul_le_mul_of_nonneg_left (by linarith) hθ.le
  have a3 : 0 ≤ W * (Lκ * ε) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **States that follow a wave in the table and start with its energy**, to any accuracy. -/
theorem fol_sharp {L T0 a b : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) (ha : T0 < a) (hab : a ≤ b) (hin : ∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ħ : ℝ, 0 < ħ → ħ * ((n : ℝ) + 1) ^ 48 ≤ c → ∀ {κ : Type u} (T : WaveSystem κ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V →
      ∃ x : HN (n + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ‖indV (measurableSet_far η (smp L n Z t)) (V t 0 x)‖ ≤ η) ∧
        ∃ q : QN (n + 1), embN (n + 1) q = V a 0 x ∧ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n a * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n a) q ≤ waveE L Z a + η := by
  obtain ⟨δ, hδ, hδ0, hδin⟩ := exists_longer hL hZ ha hin
  -- a compact part of the table round the solution
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc (a - δ) (b + δ) ×ˢ Icc 0 L := ⟨_, rfl⟩
  have hKc : IsCompact (Z '' K) := by
    rw [hK]; exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((continuousOn_wave hZ).mono fun r hr => hδ0.trans_le hr.1.1)
  obtain ⟨ρ, hρ, hρt⟩ := hKc.exists_cthickening_subset_open isOpen_tileC (by rw [hK]; rintro _ ⟨r, hr, rfl⟩; exact hδin r.1 hr.1 r.2)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Set ℂ, K₁ = Metric.cthickening ρ (Z '' K) := ⟨_, rfl⟩
  rw [← hK₁] at hρt
  have hK₁c : IsCompact K₁ := hK₁ ▸ hKc.cthickening
  obtain ⟨r₁, hr₁, C₃, hC₃, hrem⟩ := rem3_le hK₁c fun w hw => (hρt hw).2.2.2
  obtain ⟨A₀, hA₀0, hA₀b⟩ : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ w ∈ K₁, ‖w‖ ≤ A₀ := by
    obtain ⟨A, hA⟩ := hK₁c.exists_bound_of_continuousOn (f := fun w : ℂ => w) continuousOn_id
    exact ⟨max A 0, le_max_right _ _, fun w hw => (hA w hw).trans (le_max_left _ _)⟩
  obtain ⟨b₀, hb₀, hcut⟩ := exists_cutoff_poly
  obtain ⟨C, hC1, hst⟩ := exists_lattice_sharp hL hδ0 (show a - δ < b + δ by linarith) hZ
  have hC0 : 0 < C := by linarith
  -- the wave at the time `a`
  obtain ⟨μ₀, M, hμ₀, hM1, hMb⟩ := hZ.exists_bounds hL hδ0 (show a - δ ≤ b + δ by linarith)
  have hM0 : 0 ≤ M := by linarith
  have haI' : a ∈ Icc (a - δ) (b + δ) := ⟨by linarith, by linarith⟩
  have hsite : ∀ (n : ℕ) (i : Fin (n + 1)), ((i : ℕ) : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc (-L) (2 * L) := fun n i => by
    have h := pt_mem hL i
    unfold pt at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = Real.exp (-2 * a) := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := hW₀ ▸ (Real.exp_pos _).le
  -- the small numbers
  obtain ⟨Lκ, hLκ⟩ : ∃ Lκ : ℝ, Lκ = L * (2 + 6 * M) ^ 2 := ⟨_, rfl⟩
  have hLκ0 : 0 ≤ Lκ := by rw [hLκ]; positivity
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = η / (8 * (L * M ^ 2 + Lκ + 1)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθd]; positivity
  have hθ1 : θ * (L * M ^ 2 + Lκ) ≤ η / 8 := by
    have : θ * (L * M ^ 2 + Lκ + 1) = η / 8 := by rw [hθd]; field_simp
    linarith
  obtain ⟨ε, hε0, hε1, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ Lκ * ε * (1 + W₀) ≤ η / 8 := by
    refine ⟨min (1 / 4) (η / (8 * (Lκ * (1 + W₀) + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 := min_le_right (1 / 4) (η / (8 * (Lκ * (1 + W₀) + 1)))
    have h2 : 0 ≤ Lκ * (1 + W₀) := by positivity
    have h3 : η / (8 * (Lκ * (1 + W₀) + 1)) * (Lκ * (1 + W₀) + 1) = η / 8 := by field_simp
    have h4 : 0 < η / (8 * (Lκ * (1 + W₀) + 1)) := by positivity
    calc Lκ * min (1 / 4) (η / (8 * (Lκ * (1 + W₀) + 1))) * (1 + W₀) = min (1 / 4) (η / (8 * (Lκ * (1 + W₀) + 1))) * (Lκ * (1 + W₀)) := by ring
      _ ≤ η / (8 * (Lκ * (1 + W₀) + 1)) * (Lκ * (1 + W₀)) := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ _ := by linarith
  obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁r, hρ₁ρ, hρ₁η, hρ₁ε, hρ₁L⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 / 8 ∧ ρ₁ ≤ r₁ ∧ ρ₁ ≤ ρ / 2 ∧ ρ₁ ≤ η / 2 ∧ ρ₁ ≤ ε / 4 ∧ 2 * ρ₁ / L ≤ ε / 4 := by
    refine ⟨min (min (1 / 8) (min r₁ (min (ρ / 2) (η / 2)))) (min (ε / 4) (ε * L / 8)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))), (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [div_le_iff₀ hL]
    linarith [(min_le_right (min (1 / 8) (min r₁ (min (ρ / 2) (η / 2)))) (min (ε / 4) (ε * L / 8))).trans (min_le_right _ _)]
  obtain ⟨n₀, hst⟩ := hst (min (min (ρ / 2) (η / 2)) (ε / 4)) (by positivity)
  obtain ⟨n₁, hriem⟩ := waveE_riemann hL hZ ha (show 0 < η / 4 by positivity)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (4 * C / ε)
  -- the constants
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 1 + A₀ + 2 * C * L + 2 * (A₀ * C) + 4 * C := ⟨_, rfl⟩
  have hA₁1 : 1 ≤ A₁ := by
    have : 0 ≤ 2 * C * L := by positivity
    have : 0 ≤ 2 * (A₀ * C) := by positivity
    linarith
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = b₀ / ρ₁ ^ 5 := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := by rw [hb₁]; positivity
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = b₁ * A₁ + 2 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ + 12 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ * A₁ + 2 * (1 / (2 * L)) * (8 * A₁ ^ 3 + 8 * A₁ ^ 2) +
      (1 / (2 * L)) * W₀ * C₃ + 2 * (1 / (2 * L)) * (2 * A₁ + 1) * A₁ := ⟨_, rfl⟩
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = 4 * Real.exp 1 ^ 2 * CK ^ 2 * (3072 * C ^ 3 + 8 * C) := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  have hba : 0 ≤ b - a := by linarith
  obtain ⟨δe, hδe⟩ : ∃ δe : ℝ, δe = η ^ 2 / (6 * (b - a + 1)) := ⟨_, rfl⟩
  have hδe0 : 0 < δe := by rw [hδe]; positivity
  obtain ⟨CV, hCV⟩ : ∃ CV : ℝ, CV = (1 + 1 / θ) * (32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2) := ⟨_, rfl⟩
  have hCV0 : 0 ≤ CV := by rw [hCV]; positivity
  refine ⟨min (min 1 (min (δe ^ 2 / (CE + 1)) (ρ₁ ^ 2 / (64 * Real.exp 1 * C)))) (η / 8 / (CV + 1)), by positivity, max (max n₀ n₁) n₂, fun n hn ħ hħ hsmall' => ?_⟩
  have hsmall := hsmall'.trans (min_le_left _ _)
  have hsV : CV * (ħ * ((n : ℝ) + 1) ^ 48) ≤ η / 8 := by
    have h1 := hsmall'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : 0 ≤ ħ * ((n : ℝ) + 1) ^ 48 := by positivity
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hm] at hsmall
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hCm' : C / m ≤ ε / 4 := by
    have h1 : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have h2 : 4 * C / ε ≤ m := by linarith
    rw [div_le_iff₀ hε0] at h2
    rw [div_le_iff₀ hm0]; linarith
  obtain ⟨hħ1, hsE, hrN, hħr⟩ := small_conditions hC0 hρ₁0 hρ₁1 hCE0 hm1 hħ hsmall
  -- the classical lattice, its variations, the width
  obtain ⟨z, p, q, hw, hnear, hvelZ, hslopeZ, hvel, hslope, hvar⟩ := hst n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  obtain ⟨c1, c2, c3, c4, c5⟩ := width_coeffs hL hw
  have hR1 : 1 ≤ C * ((n : ℝ) + 1) ^ 2 := by
    rw [← hm]; exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hm1)
  obtain ⟨M', dM, sM, bM, posM⟩ := exists_riccati_bound (show a - δ ≤ b + δ by linarith) hR1 c1 c2 c3 c4 c5 hvar
  have hΛ : 2 * ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) * (C * ((n : ℝ) + 1) ^ 2) = 4 * C * m ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]; push_cast; ring
  rw [hΛ] at bM posM
  obtain ⟨w, hray, hdat⟩ := exists_rayPath_of_width hL hw (t₀ := a) (t₁ := b) (by linarith) hab (by linarith) dM sM
  have hI : ∀ t ∈ Icc a b, t ∈ Icc (a - δ) (b + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the points of the lattice lie near the solution
  have hball : ∀ t ∈ Icc a b, ∀ j, ∀ w : ℂ, ‖w - z t j‖ ≤ ρ / 2 → w ∈ K₁ := fun t ht j w hw => by
    obtain ⟨θ', hθ', e⟩ := per_all hL hZ (hδ0.trans_le (hI t ht).1) (j * (L / (n + 1)))
    have hd : ‖(z t j : ℂ) - Z (t, θ')‖ ≤ ρ / 2 := by rw [← e]; exact (hnear t (hI t ht) j).le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [hK₁]
    refine Metric.mem_cthickening_of_dist_le w (Z (t, θ')) ρ _ ⟨(t, θ'), by rw [hK]; exact ⟨hI t ht, hθ'⟩, rfl⟩ ?_
    rw [dist_eq_norm]
    calc ‖w - Z (t, θ')‖ = ‖(w - z t j) + ((z t j : ℂ) - Z (t, θ'))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  -- the cut-off
  have hr0 : 0 < ρ₁ / m := by positivity
  have hrρ : ρ₁ / m ≤ ρ₁ := div_le_self hρ₁0.le hm1
  have hr1 : ρ₁ / m ≤ 1 := by linarith
  obtain ⟨χ, hχ'⟩ := hcut (n + 1) (ρ₁ / m) (Nat.le_add_left 1 n) hr0 hr1
  have eB : b₀ * ((n + 1 : ℕ) : ℝ) / (ρ₁ / m) ^ 5 = b₁ * m ^ 6 := by rw [e0, hb₁]; field_simp
  rw [eB] at hχ'
  have hdb : ∀ t ∈ Icc a b, ∃ u' : Data (n + 1), HasDerivAt w u' t ∧
      Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (w t).2.2.2.2 u'.2.2.2.2 (w t).2.2.1 u'.2.2.1 (w t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1 ∧
      DataBound (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ (ρ₁ / m) (C₃ * m) (w t) u' ∧ Real.exp (-2 * t) ≤ W₀ := fun t ht => by
    obtain ⟨u', hu', hr'⟩ := hray t ht
    obtain ⟨d1, d2, d3, d4⟩ := hdat t
    exact ⟨u', hu', hr', dataBound_of hL hC1 hA₀0 hm hm1 hA₁ hρt hA₀b hrem (hrρ.trans hρ₁r) (fun j w hw => hball t ht j w (hw.trans (hrρ.trans hρ₁ρ))) hr0.le (fun j => hvel t (hI t ht) j)
      (bM t (hI t ht)) (posM t (hI t ht)) hr' d1 d2 d3 d4, by rw [hW₀]; exact Real.exp_le_exp.2 (by linarith [ht.1])⟩
  have hδE := relE_small (n := n) (L := L) (C := C) (A₁ := A₁) (W₀ := W₀) (C₃ := C₃) (b₁ := b₁) (m := m) (ħ := ħ) (δe := δe) hL hC1 (by linarith) hW₀0 hC₃ hb₁0 hm hm1 hħ hCK (by rw [← hCE]; exact hsE)
  have hAm : 1 ≤ A₁ * m ^ 3 := one_le_mul_of_one_le_of_one_le hA₁1 (one_le_pow₀ hm1)
  have hCm : 0 ≤ C₃ * m := by positivity
  have hcm : 0 < (4 * C * m ^ 3)⁻¹ := by positivity
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  -- the classical energies at the time `a`
  have hε4 : min (min (ρ / 2) (η / 2)) (ε / 4) ≤ ε / 4 := min_le_right _ _
  have gZ : ∀ i : Fin (n + 1), 3 / 4 ≤ (Z (a, i * (L / (n + 1)))).im := fun i => im_tileC (hin a haI _)
  have gU : ∀ i : Fin (n + 1), ‖dt Z (a, i * (L / (n + 1)))‖ ≤ M := fun i => (hMb a haI' _ (hsite n i)).2.1
  have gQ : ∀ i : Fin (n + 1), ‖dθ Z (a, i * (L / (n + 1)))‖ ≤ M := fun i => (hMb a haI' _ (hsite n i)).2.2.1
  have hkin := packet_kin_sum (z := z a) (a := p a) (b := q a) hL gZ gU hε0.le hε1 (fun i => by linarith [hnear a haI' i]) (fun i => by linarith [hvelZ a haI' i])
  have hbond := fun (x : Fin (n + 1) → ℍ) (hx : ‖cz x - cz (z a)‖ ≤ ρ₁ / m) => packet_bond_ball (x := x) (z := z a) hL hm hm0 gZ gQ hε0 hε1 (fun i => (hnear a haI' i).trans_le hε4)
    (fun i => (hslopeZ a haI' i).trans_le hε4) (hslope a haI') hCm' (hrρ.trans hρ₁ε) hρ₁L hx
  have hk₀ := packet_kin_bound (n := n) hL gZ gU
  have hbud := packet_budget (W := W₀) (e₁ := η / 8) hW₀0 hLκ0 hη hθ hε0.le (by linarith) hk₀ (by rw [hW₀]; exact hriem n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)) hθ1 hεη le_rfl
  intro κ T V hV
  obtain ⟨x, hx1, ⟨hx3, hx4⟩, hx2⟩ := follow_rayPath_rel hL hab hħ hħ1 hχ' hr0 hr1 T hV hAm hW₀0 hCm hcm hdb (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hδe0.le hδE
  refine ⟨x, hx1, fun t ht => ?_, ?_⟩
  swap
  · -- the energy
    obtain ⟨u', -, hr', hb, -⟩ := hdb a haI
    obtain ⟨-, d2, -, d4⟩ := hdat a
    refine energy_normed hL hħ (F := ⟨pkF ħ χ (w a), core_pkF ħ hχ' (w a) hb.inside⟩) hx3 hx4 ?_
    refine (energy_start_sharp hL hC1 hA₁1 hb₁0 hm hm1 hħ hħ1 hχ' hr0 (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hb hr'.sym hθ (Eq.trans_le (by rw [d2, d4]) hkin) (fun x hx => hbond x (by rw [← d4]; exact hx))
      (e₁ := η / 8) (by rw [← hCV, hm]; exact hsV)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [← hW₀, show 1 / 2 * L * ((2 + 6 * M) ^ 2 * ε) = 1 / 2 * (Lκ * ε) by rw [hLκ]; ring]
    exact hbud
  have h1 := (hx2 t ht).2 (η / 2) (hrρ.trans hρ₁η)
  have h2 : 6 * δe * (b - a) ≤ η ^ 2 := by
    have h3 : 6 * δe * (b - a + 1) = η ^ 2 := by rw [hδe]; field_simp
    have h4 : 0 ≤ 6 * δe := by positivity
    linarith
  refine (norm_indV_mono _ (measurableSet_far (η / 2) (w t).2.2.2.2) ?_ _).trans (le_of_sq_le_sq (h1.trans h2) hη.le)
  rintro y ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [(hdat t).2.2.2]
  have h3 := (hnear t (hI t ht) j).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h4 : ‖(y j : ℂ) - smp L n Z t j‖ ≤ ‖(y j : ℂ) - cz (z t) j‖ + ‖(z t j : ℂ) - Z (t, j * (L / (n + 1)))‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; simp only [smp, cz]; ring
  linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.fol_sharp
