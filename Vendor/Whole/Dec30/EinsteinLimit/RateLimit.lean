import Vendor.Whole.Dec30.EinsteinLimit.Rate
import Vendor.Whole.Dec30.EinsteinLimit.EnergyRate

/-!
# The quantum lattice follows every Gowdy solution on `⌈ħ^(−1/49)⌉` points

* **`fol_rate_energy`**: for a wave map in the open table there is an energy `E` such that at every accuracy `η` there is `c > 0` such that for all large `n` and all `ħ` with `ħ (n + 1)⁴⁸ ≤ c` some state of the lattice of `n + 1` tables, of energy at most
  `E` at all times, follows it. The power is the same for every solution; `c` and `E` depend on the solution, and `E` does not depend on the accuracy. `fol_rate` is the statement without the energy.
* **`einstein_limit_rate`**: with `N ħ = ⌈ħ^(−1/49)⌉` the lattices satisfy `Root.ClassicalLimit`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open scoped Topology InnerProductSpace

universe u

/-- **Some state of the lattice, of energy at most `E` at all times, follows `Z` on the times `[a, b]`, to the accuracy `η`**, for every wave system and every evolution. -/
def FolE (L : ℝ) (n : ℕ) (ħ a b : ℝ) (Z : ℝ × ℝ → ℂ) (E η : ℝ) : Prop :=
  ∀ {κ : Type u} (T : WaveSystem κ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V →
    ∃ x : HN (n + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ‖indV (measurableSet_far η (smp L n Z t)) (V t 0 x)‖ ≤ η) ∧ ∀ t ∈ Icc a b, EnergyLe T L ħ n t E (V t 0 x)

set_option maxHeartbeats 1000000 in
/-- **A wave map in the table is followed as soon as `ħ (n + 1)⁴⁸` is small**, by states of an energy that does not depend on the accuracy. -/
theorem fol_rate_energy {L T0 a b : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) (ha : T0 < a) (hab : a ≤ b) (hin : ∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) :
    ∃ E : ℝ, ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ħ : ℝ, 0 < ħ → ħ * ((n : ℝ) + 1) ^ 48 ≤ c → FolE.{u} L n ħ a b Z E η := by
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
  obtain ⟨C, hC1, hst⟩ := exists_lattice_stable hL hδ0 (show a - δ < b + δ by linarith) hZ
  refine ⟨4 * Real.exp 1 * C ^ 2 * L + 2 * Real.exp (-2 * a) * (C + 2) ^ 2 / L + 1, fun η hη => ?_⟩
  obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁r, hρ₁ρ, hρ₁η⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 / 8 ∧ ρ₁ ≤ r₁ ∧ ρ₁ ≤ ρ / 2 ∧ ρ₁ ≤ η / 2 :=
    ⟨min (1 / 8) (min r₁ (min (ρ / 2) (η / 2))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨n₀, hst⟩ := hst (min (ρ / 2) (η / 2)) (by positivity)
  have hC0 : 0 < C := by linarith
  -- the constants
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 1 + A₀ + 2 * C * L + 2 * (A₀ * C) + 4 * C := ⟨_, rfl⟩
  have hA₁1 : 1 ≤ A₁ := by
    have : 0 ≤ 2 * C * L := by positivity
    have : 0 ≤ 2 * (A₀ * C) := by positivity
    linarith
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = Real.exp (-2 * a) := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := hW₀ ▸ (Real.exp_pos _).le
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = b₀ / ρ₁ ^ 5 := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := by rw [hb₁]; positivity
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = b₁ * A₁ + 2 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ + 12 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ * A₁ + 2 * (1 / (2 * L)) * (8 * A₁ ^ 3 + 8 * A₁ ^ 2) +
      (1 / (2 * L)) * W₀ * C₃ + 2 * (1 / (2 * L)) * (2 * A₁ + 1) * A₁ := ⟨_, rfl⟩
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = 4 * Real.exp 1 ^ 2 * CK ^ 2 * (3072 * C ^ 3 + 8 * C) := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  have hba : 0 ≤ b - a := by linarith
  obtain ⟨δe, hδe⟩ : ∃ δe : ℝ, δe = η ^ 2 / (6 * (b - a + 1)) := ⟨_, rfl⟩
  have hδe0 : 0 < δe := by rw [hδe]; positivity
  obtain ⟨CV, hCV⟩ : ∃ CV : ℝ, CV = 32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2 := ⟨_, rfl⟩
  have hCV0 : 0 ≤ CV := by rw [hCV]; positivity
  refine ⟨min (min 1 (min (δe ^ 2 / (CE + 1)) (ρ₁ ^ 2 / (64 * Real.exp 1 * C)))) (1 / (CV + 1)), by positivity, n₀, fun n hn ħ hħ hsmall' => ?_⟩
  have hsmall := hsmall'.trans (min_le_left _ _)
  have hsV : CV * (ħ * ((n : ℝ) + 1) ^ 48) ≤ 1 := by
    have h1 := hsmall'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : 0 ≤ ħ * ((n : ℝ) + 1) ^ 48 := by positivity
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hm] at hsmall
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  obtain ⟨hħ1, hsE, hrN, hħr⟩ := small_conditions hC0 hρ₁0 hρ₁1 hCE0 hm1 hħ hsmall
  -- the classical lattice, its variations, the width
  obtain ⟨z, p, q, hw, hnear, hvel, hslope, hvar⟩ := hst n hn
  obtain ⟨c1, c2, c3, c4, c5⟩ := width_coeffs hL hw
  have hR1 : 1 ≤ C * ((n : ℝ) + 1) ^ 2 := by
    rw [← hm]; exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hm1)
  obtain ⟨M, dM, sM, bM, posM⟩ := exists_riccati_bound (show a - δ ≤ b + δ by linarith) hR1 c1 c2 c3 c4 c5 hvar
  have hΛ : 2 * ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) * (C * ((n : ℝ) + 1) ^ 2) = 4 * C * m ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]; push_cast; ring
  rw [hΛ] at bM posM
  obtain ⟨w, hray, hdat⟩ := exists_rayPath_of_width hL hw (t₀ := a) (t₁ := b) (by linarith) hab (by linarith) dM sM
  have hI : ∀ t ∈ Icc a b, t ∈ Icc (a - δ) (b + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the points of the lattice lie near the solution
  have hball : ∀ t ∈ Icc a b, ∀ j, ∀ w : ℂ, ‖w - z t j‖ ≤ ρ / 2 → w ∈ K₁ := fun t ht j w hw => by
    obtain ⟨θ', hθ', e⟩ := per_all hL hZ (hδ0.trans_le (hI t ht).1) (j * (L / (n + 1)))
    have hd : ‖(z t j : ℂ) - Z (t, θ')‖ ≤ ρ / 2 := by rw [← e]; exact (hnear t (hI t ht) j).le.trans (min_le_left _ _)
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
  intro κ T V hV
  obtain ⟨x, hx1, ⟨hx3, hx4⟩, hx2⟩ := follow_rayPath_rel hL hab hħ hħ1 hχ' hr0 hr1 T hV hAm hW₀0 hCm hcm hdb (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hδe0.le hδE
  refine ⟨x, hx1, fun t ht => ?_, fun t ht => ?_⟩
  swap
  · -- the energy
    have haI : a ∈ Icc a b := left_mem_Icc.2 hab
    obtain ⟨u', -, hr', hb, -⟩ := hdb a haI
    obtain ⟨-, d2, -, d4⟩ := hdat a
    refine energyLe_of_start hL hħ T hV hx1 (F := ⟨pkF ħ χ (w a), core_pkF ħ hχ' (w a) hb.inside⟩) hx3 hx4 ?_ ht.1
    refine energy_start hL hC1 hA₁1 hb₁0 hm hm1 hħ hħ1 hχ' hr0 (div_le_div_of_nonneg_right (by linarith) hm0.le) (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hb hr'.sym (fun j => ?_) (fun i => ?_) (by rw [← hCV, hm]; exact hsV)
    · rw [d2, d4]; exact momW_height hL hm (hvel a (hI a haI)) j
    · rw [d4, hm]; exact hslope a (hI a haI) i
  have h1 := (hx2 t ht).2 (η / 2) (hrρ.trans hρ₁η)
  have h2 : 6 * δe * (b - a) ≤ η ^ 2 := by
    have h3 : 6 * δe * (b - a + 1) = η ^ 2 := by rw [hδe]; field_simp
    have h4 : 0 ≤ 6 * δe := by positivity
    linarith
  refine (norm_indV_mono _ (measurableSet_far (η / 2) (w t).2.2.2.2) ?_ _).trans (le_of_sq_le_sq (h1.trans h2) hη.le)
  rintro y ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [(hdat t).2.2.2]
  have h3 := (hnear t (hI t ht) j).le.trans (min_le_right _ _)
  have h4 : ‖(y j : ℂ) - smp L n Z t j‖ ≤ ‖(y j : ℂ) - cz (z t) j‖ + ‖(z t j : ℂ) - Z (t, j * (L / (n + 1)))‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _); congr 1; simp only [smp, cz]; ring
  linarith

/-- The statement without the energy. -/
theorem fol_rate {L T0 a b : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) (ha : T0 < a) (hab : a ≤ b) (hin : ∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ħ : ℝ, 0 < ħ → ħ * ((n : ℝ) + 1) ^ 48 ≤ c → Fol.{u} L n ħ a b Z η := by
  obtain ⟨E, h⟩ := fol_rate_energy.{u} hL hZ ha hab hin
  obtain ⟨c, hc, n₀, h⟩ := h η hη
  refine ⟨c, hc, n₀, fun n hn ħ hħ hs => fun T V hV => ?_⟩
  obtain ⟨x, h1, h2, -⟩ := h n hn ħ hħ hs T V hV
  exact ⟨x, h1, h2⟩

/-! ## The number of points -/

/-- The number of points at the Planck constant `ħ`. -/
def ptsN (ħ : ℝ) : ℕ := ⌈ħ ^ (-(1 / 49) : ℝ)⌉₊

theorem ptsN_ge (ħ : ℝ) : ħ ^ (-(1 / 49) : ℝ) ≤ ptsN ħ := Nat.le_ceil _

theorem tendsto_ptsN : Tendsto ptsN (𝓝[>] 0) atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_rpow_neg_nhdsGT_zero (by norm_num))

/-- With `ptsN ħ` points `ħ (n + 1)⁴⁸` tends to `0`. -/
theorem tendsto_ptsN_small : Tendsto (fun ħ : ℝ => ħ * ((ptsN ħ : ℝ) + 1) ^ 48) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ħ : ℝ => 3 ^ 48 * ħ ^ (1 / 49 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const (0 : ℝ) (1 / 49 : ℝ) (Or.inr (by norm_num))).tendsto.const_mul ((3 : ℝ) ^ 48)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow (by norm_num), mul_zero] at this
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have hħ : 0 < ħ := hħ
    positivity
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
    have hħ0 := hħ.1
    set y := ħ ^ (-(1 / 49) : ℝ) with hy
    have hy1 : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hħ0 hħ.2.le (by norm_num)
    have h2 : (ptsN ħ : ℝ) + 1 ≤ 3 * y := by
      have : (ptsN ħ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have h3 : ħ * y ^ 48 = ħ ^ (1 / 49 : ℝ) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hħ0.le]
      nth_rw 1 [← Real.rpow_one ħ]
      rw [← Real.rpow_add hħ0]; norm_num
    calc _ ≤ ħ * (3 * y) ^ 48 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 48) hħ0.le
      _ = 3 ^ 48 * (ħ * y ^ 48) := by rw [mul_pow]; ring
      _ = _ := by rw [h3]

/-- **`⌈ħ^(−1/49)⌉` points serve every wave map in the table, at every accuracy.** -/
theorem ptsN_choice {L : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} {T0 a b : ℝ} (hZ : IsWave L T0 Z) (ha : T0 < a) (hab : a ≤ b) (hin : ∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Fol.{u} L (ptsN ħ) ħ a b Z η := by
  obtain ⟨c, hc, n₀, h⟩ := fol_rate.{u} hL hZ ha hab hin hη
  filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc)] with ħ hħ h1 h2 using h _ h1 ħ hħ (le_of_lt h2)

/-- `⌈ħ^(−1/49)⌉` points serve every wave map in the table with one energy for all accuracies. -/
theorem ptsN_choice_energy {L : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} {T0 a b : ℝ} (hZ : IsWave L T0 Z) (ha : T0 < a) (hab : a ≤ b) (hin : ∀ t ∈ Icc a b, ∀ θ, Z (t, θ) ∈ tileC) :
    ∃ E : ℝ, ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), FolE.{u} L (ptsN ħ) ħ a b Z E η := by
  obtain ⟨E, h⟩ := fol_rate_energy.{u} hL hZ ha hab hin
  refine ⟨E, fun η hη => ?_⟩
  obtain ⟨c, hc, n₀, h⟩ := h η hη
  filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc)] with ħ hħ h1 h2 using h _ h1 ħ hħ (le_of_lt h2)

/-- **The quantum lattices follow every Gowdy solution of Einstein's vacuum equations in the table, on `⌈ħ^(−1/49)⌉` points.** For every length `L > 0`, every wave system, all observables and all evolutions. -/
theorem einstein_limit_rate {L : ℝ} (hL : 0 < L) {κ : Type u} (T : WaveSystem κ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : ClassicalLimit L f fun ħ => latGowdy T L ħ (ptsN ħ) f (V ħ (ptsN ħ)) :=
  classicalLimit_of_choice hL tendsto_ptsN (fun {_ _ _ _} hZ ha hab hin η hη => ptsN_choice hL hZ ha hab hin η hη) T f V hV

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.fol_rate_energy
#print axioms RH.GravityLaw.EinsteinLimit.fol_rate
#print axioms RH.GravityLaw.EinsteinLimit.einstein_limit_rate
