import Vendor.Whole.Jan01.UnfoldedSharp.StartSharp
import Vendor.Whole.Dec30.EinsteinLimit.VacPacket
import Vendor.Whole.Dec31.UnfoldedLimit.Limit

/-!
# States of the lattice relabelled together that follow a universe and start with its energy

`fol_U` (`UnfoldedLimit/Limit.lean`) gives states that follow a universe across any walls, with an energy below a constant. Here the constant is the energy of the universe's own waves.

* `FolSharp`: on the times `[a, b]` some state within `η` of the exact one lives within `η` of the universe's samples, and at the time `a` the energy of the exact one is at most `waveE + η`: half the integral of `|w_t|² + e^{−2a} |w_θ|²` in the metric of the half-plane, plus `η`.
* **`fol_U_sharp`**: this holds as soon as `ħ (n + 1)⁴⁸` is small, for every universe that no relabelling fixes at any time of `[a, b]`, and for every evolution.
* `fields_of_near`: states that live near the universe have its fields in the limit.
* **`exists_follow_sharp`**: with `ptsN ħ` points, unit states in which every smeared field at every time of `[τ₀, τ₁]` tends to its value on the universe, and whose energy at `τ₀` is in the limit at most that of the universe's waves.

**What it teaches.** The packet carries no energy of its own that survives the limit: what it costs to sit at a point of the half-plane is a power of the number of points times `ħ`. So a universe that crosses walls is reached by states without ripples at the start, as one that stays in the table is.

The proof of `fol_U_sharp` is that of `fol_U` with the lattice of `exists_lattice_sharp`, near the wave also in its velocities and slopes, and with `start_energy_sharp` in the place of `start_energy`. The constants are chosen in this order: the compact part of the half-plane and its lowest height `h₀`, the constant `C` of the lattice; then `θ` and `ε` from `η`,
the radius `ρ₁/(n + 1)` of the cut-off from `ε`, and last `n₀` and `c`. No energy law is used: the bound is at the start only.

Used by name: `no_return`, `dataU_of`, `follow_U`, `expect_U`, `LivesNear` (`UnfoldedLimit`); `exists_lattice_sharp`, `waveE_riemann`, `packet_budget`, `exists_riccati_bound`, `exists_rayPath_of_width`, `width_coeffs`, `rem3_le`, `exists_cutoff_poly`, `relE_small`, `small_conditions`, `modulus`, `tendsto_riemann`, `diagonal_nat`, `tendsto_ptsN_small`, `isWave_of_vacuum` (`Dec30/EinsteinLimit`);
`start_energy_sharp`, `energy_unit`, `kin_sum`, `kin_bound`, `bond_ball` (this folder).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice
open RH.GravityLaw.EinsteinLimit hiding packet_ge err_rel ratio_le
open RH.GravityLaw.Gowdy (late)
open RH.GravityLaw.UnfoldedOnly (kap en epl)

open scoped Topology InnerProductSpace ENNReal

/-! ## 1. One universe -/

/-- **Some state of the lattice follows the universe `w` on the times `[a, b]`, to the accuracy `η`, and starts with its energy**, for every evolution. -/
def FolSharp (L : ℝ) (n : ℕ) (ħ a b : ℝ) (w : ℝ × ℝ → ℍ) (η : ℝ) : Prop :=
  ∀ V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V →
    ∃ x : HU n, ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ∃ ψ : HU n, ‖V t 0 x - ψ‖ ≤ η ∧ LivesNear η (smp L n (fun r => (w r : ℂ)) t) ψ) ∧
      ∃ q : QU n 1, embU n 1 q = V a 0 x ∧ kap L ħ n * en (epl ħ a) q ≤ EinsteinLimit.waveE L (fun r => (w r : ℂ)) a + η

set_option maxHeartbeats 1000000 in
/-- **A universe that no relabelling fixes is followed by states that start with the energy of its waves**, to any accuracy, as soon as `ħ (n + 1)⁴⁸` is small. -/
theorem fol_U_sharp {L T0 a b : ℝ} (hL : 0 < L) {w : ℝ × ℝ → ℍ} (hZ : IsWave L T0 fun r => (w r : ℂ)) (ha : T0 < a) (hab : a ≤ b) (hm : Moves w a b) :
    ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ħ : ℝ, 0 < ħ → ħ * ((n : ℝ) + 1) ^ 48 ≤ c → FolSharp L n ħ a b w η := by
  set Z : ℝ × ℝ → ℂ := fun r => (w r : ℂ) with hZdef
  obtain ⟨ρN, hρN, nN, hnr⟩ := no_return hL hZ ha hm
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, 0 < δ ∧ T0 < a - δ := ⟨(a - T0) / 2, by linarith, by linarith⟩
  -- a compact part of the half-plane round the universe
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc (a - δ) (b + δ) ×ˢ Icc 0 L := ⟨_, rfl⟩
  have hKc : IsCompact (Z '' K) := by
    rw [hK]; exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((continuousOn_wave hZ).mono fun r hr => hδ0.trans_le hr.1.1)
  have hKne : (Z '' K).Nonempty := by rw [hK]; exact ⟨_, (a, 0), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hL.le⟩⟩, rfl⟩
  obtain ⟨w₀, hw₀, hmin⟩ := hKc.exists_isMinOn hKne Complex.continuous_im.continuousOn
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = w₀.im := ⟨_, rfl⟩
  have hH0 : 0 < H := by
    obtain ⟨r, -, rfl⟩ := hw₀
    rw [hH]; exact (w r).im_pos
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = H / 2 := ⟨_, rfl⟩
  have hh0 : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨ρ, hρe⟩ : ∃ ρ : ℝ, ρ = H / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρe]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Set ℂ, K₁ = Metric.cthickening ρ (Z '' K) := ⟨_, rfl⟩
  have hK₁c : IsCompact K₁ := hK₁ ▸ hKc.cthickening
  have hK₁h : ∀ y ∈ K₁, h₀ ≤ y.im := fun y hy => by
    rw [hK₁, hKc.cthickening_eq_biUnion_closedBall hρ.le, mem_iUnion₂] at hy
    obtain ⟨y', hy', hd⟩ := hy
    have h1 : H ≤ y'.im := by rw [hH]; exact hmin hy'
    rw [Metric.mem_closedBall, dist_eq_norm] at hd
    have h2 := (abs_le.1 ((Complex.abs_im_le_norm (y - y')).trans hd)).1
    rw [Complex.sub_im] at h2
    rw [hh₀]; linarith
  obtain ⟨r₁, hr₁, C₃, hC₃, hrem⟩ := rem3_le hK₁c fun y hy => hh0.trans_le (hK₁h y hy)
  obtain ⟨A₀, hA₀0, hA₀b⟩ : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ y ∈ K₁, ‖y‖ ≤ A₀ := by
    obtain ⟨A, hA⟩ := hK₁c.exists_bound_of_continuousOn (f := fun y : ℂ => y) continuousOn_id
    exact ⟨max A 0, le_max_right _ _, fun y hy => (hA y hy).trans (le_max_left _ _)⟩
  obtain ⟨b₀, hb₀, hcut⟩ := exists_cutoff_poly
  obtain ⟨C, hC1, hst⟩ := exists_lattice_sharp hL hδ0 (show a - δ < b + δ by linarith) hZ
  have hC0 : 0 < C := by linarith
  -- the wave at the time `a`
  obtain ⟨μ₀, M₀, -, hM1, hMb⟩ := hZ.exists_bounds hL hδ0 (show a - δ ≤ b + δ by linarith)
  have hM0 : 0 ≤ M₀ := by linarith
  have haI' : a ∈ Icc (a - δ) (b + δ) := ⟨by linarith, by linarith⟩
  have hsite : ∀ (n : ℕ) (i : Fin (n + 1)), ((i : ℕ) : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc (-L) (2 * L) := fun n i => by
    have h := site_mem hL i
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hhigh : ∀ (n : ℕ) (i : Fin (n + 1)), h₀ ≤ (Z (a, i * (L / ((n : ℝ) + 1)))).im := fun n i => by
    have h : H ≤ (Z (a, i * (L / ((n : ℝ) + 1)))).im := by rw [hH]; exact hmin ⟨(a, i * (L / ((n : ℝ) + 1))), by rw [hK]; exact ⟨haI', site_mem hL i⟩, rfl⟩
    rw [hh₀]; linarith
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = Real.exp (-2 * a) := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := hW₀ ▸ (Real.exp_pos _).le
  -- the small numbers
  obtain ⟨Lκ, hLκ⟩ : ∃ Lκ : ℝ, Lκ = L * UnfoldedOnly.nearC h₀ M₀ := ⟨_, rfl⟩
  have hLκ0 : 0 ≤ Lκ := hLκ ▸ mul_nonneg hL.le (UnfoldedOnly.nearC_nonneg hh0 _)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = L * (M₀ ^ 2 / h₀ ^ 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  intro η hη
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = η / (8 * (P + Lκ + 1)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθd]; positivity
  have hθ1 : θ * (P + Lκ) ≤ η / 8 := by
    have : θ * (P + Lκ + 1) = η / 8 := by rw [hθd]; field_simp
    linarith
  obtain ⟨ε, hε0, hε1, hεh, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ h₀ / 3 ∧ Lκ * ε * (1 + W₀) ≤ η / 8 := by
    refine ⟨min (min 1 (h₀ / 3)) (η / (8 * (Lκ * (1 + W₀) + 1))), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 := min_le_right (min 1 (h₀ / 3)) (η / (8 * (Lκ * (1 + W₀) + 1)))
    have h2 : 0 ≤ Lκ * (1 + W₀) := by positivity
    have h3 : η / (8 * (Lκ * (1 + W₀) + 1)) * (Lκ * (1 + W₀) + 1) = η / 8 := by field_simp
    have h4 : 0 < η / (8 * (Lκ * (1 + W₀) + 1)) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h1 h2
    linarith
  obtain ⟨R, hR0, hRN, hRh⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ ρN ∧ R < h₀ := ⟨min ρN (h₀ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁r, hρ₁ρ, hρ₁η, hρ₁R, hρ₁h, hρ₁ε, hρ₁L⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 / 8 ∧ ρ₁ ≤ r₁ ∧ ρ₁ ≤ ρ / 2 ∧ ρ₁ ≤ η / 2 ∧ ρ₁ < R ∧ 8 * ρ₁ ≤ h₀ ∧ ρ₁ ≤ ε / 4 ∧ 2 * ρ₁ / L ≤ ε / 4 := by
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = min (min (min (1 / 8) r₁) (min (ρ / 2) (η / 2))) (min (min (R / 2) (h₀ / 8)) (min (ε / 4) (ε * L / 8))) := ⟨_, rfl⟩
    have h0 : 0 < x := by rw [hx]; positivity
    have h1 := hx.le
    simp only [le_min_iff] at h1
    obtain ⟨⟨⟨i1, i2⟩, i3, i4⟩, ⟨i5, i6⟩, i7, i8⟩ := h1
    exact ⟨x, h0, i1, i2, i3, i4, by linarith, by linarith, i7, by rw [div_le_iff₀ hL]; linarith⟩
  obtain ⟨n₁, hst⟩ := hst (min (min (min (ρ / 2) (η / 2)) ρN) (ε / 4)) (by positivity)
  obtain ⟨n₂, hriem⟩ := waveE_riemann hL hZ ha (show 0 < η / 4 by positivity)
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (4 * C / ε)
  -- the constants
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 1 + A₀ + C * L / h₀ + 2 * (A₀ * C) + 4 * C := ⟨_, rfl⟩
  have hA₁1 : 1 ≤ A₁ := by
    have : 0 ≤ C * L / h₀ := by positivity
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
  refine ⟨min (min 1 (min (δe ^ 2 / (CE + 1)) (ρ₁ ^ 2 / (64 * Real.exp 1 * C)))) (η / 8 / (CV + 1)), by positivity, max (max n₁ nN) (max n₂ n₃), fun n hn ħ hħ hsmall' => ?_⟩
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
    have h1 : (n₃ : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have h2 : 4 * C / ε ≤ m := by linarith
    rw [div_le_iff₀ hε0] at h2
    rw [div_le_iff₀ hm0]; linarith
  obtain ⟨hħ1, hsE, -, hħr⟩ := small_conditions hC0 hρ₁0 hρ₁1 hCE0 hm1 hħ hsmall
  -- the classical lattice, its variations, the width
  obtain ⟨z, p, q, hw, hnear', hvelZ, hslopeZ, hvel, hslope, hvar⟩ := hst n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  have hnear : ∀ t ∈ Icc (a - δ) (b + δ), ∀ j : Fin (n + 1), ‖(z t j : ℂ) - Z (t, j * (L / (n + 1)))‖ < min (min (ρ / 2) (η / 2)) ρN := fun t ht j => (hnear' t ht j).trans_le (min_le_left _ _)
  obtain ⟨c1, c2, c3, c4, c5⟩ := width_coeffs hL hw
  have hR1 : 1 ≤ C * ((n : ℝ) + 1) ^ 2 := by
    rw [← hm]; exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hm1)
  obtain ⟨M, dM, sM, bM, posM⟩ := exists_riccati_bound (show a - δ ≤ b + δ by linarith) hR1 c1 c2 c3 c4 c5 hvar
  have hΛ : 2 * ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) * (C * ((n : ℝ) + 1) ^ 2) = 4 * C * m ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]; push_cast; ring
  rw [hΛ] at bM posM
  obtain ⟨u, hray, hdat⟩ := exists_rayPath_of_width hL hw (t₀ := a) (t₁ := b) (by linarith) hab (by linarith) dM sM
  have hI : ∀ t ∈ Icc a b, t ∈ Icc (a - δ) (b + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the points of the lattice lie near the universe
  have hball : ∀ t ∈ Icc a b, ∀ j, ∀ y : ℂ, ‖y - z t j‖ ≤ ρ / 2 → y ∈ K₁ := fun t ht j y hy => by
    obtain ⟨θ', hθ', e⟩ := per_all hL hZ (hδ0.trans_le (hI t ht).1) (j * (L / (n + 1)))
    have hd : ‖(z t j : ℂ) - Z (t, θ')‖ ≤ ρ / 2 := by rw [← e]; exact (hnear t (hI t ht) j).le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [hK₁]
    refine Metric.mem_cthickening_of_dist_le y (Z (t, θ')) ρ _ ⟨(t, θ'), by rw [hK]; exact ⟨hI t ht, hθ'⟩, rfl⟩ ?_
    rw [dist_eq_norm]
    calc ‖y - Z (t, θ')‖ = ‖(y - z t j) + ((z t j : ℂ) - Z (t, θ'))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hstay : ∀ t ∈ Icc a b, NoReturn (ballH (cz (z t)) R) := fun t ht =>
    (hnr n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) t ht (cz (z t)) fun j => (hnear t (hI t ht) j).le.trans (min_le_right _ _)).mono (ballH_mono hRN)
  -- the cut-off
  have hr0 : 0 < ρ₁ / m := by positivity
  have hrρ : ρ₁ / m ≤ ρ₁ := div_le_self hρ₁0.le hm1
  have hr1 : ρ₁ / m ≤ 1 := by linarith
  have hrN : 8 * m * (ρ₁ / m) ≤ h₀ := by
    have : 8 * m * (ρ₁ / m) = 8 * ρ₁ := by field_simp
    rw [this]; exact hρ₁h
  obtain ⟨χ, hχ'⟩ := hcut (n + 1) (ρ₁ / m) (Nat.le_add_left 1 n) hr0 hr1
  have eB : b₀ * ((n + 1 : ℕ) : ℝ) / (ρ₁ / m) ^ 5 = b₁ * m ^ 6 := by rw [e0, hb₁]; field_simp
  rw [eB] at hχ'
  have hdb : ∀ t ∈ Icc a b, ∃ u' : EinsteinLimit.Data (n + 1), HasDerivAt u u' t ∧
      Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1 ∧
      DataU (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ (ρ₁ / m) R h₀ (C₃ * m) (u t) u' ∧ Real.exp (-2 * t) ≤ W₀ := fun t ht => by
    obtain ⟨u', hu', hr'⟩ := hray t ht
    obtain ⟨d1, d2, d3, d4⟩ := hdat t
    exact ⟨u', hu', hr', dataU_of hL hh0 hC1 hA₀0 hm hm1 hA₁ hK₁h hA₀b hrem (hrρ.trans hρ₁r) (fun j y hy => hball t ht j y (hy.trans (hrρ.trans hρ₁ρ))) hr0.le (fun j => hvel t (hI t ht) j)
      (bM t (hI t ht)) (posM t (hI t ht)) hr' d1 d2 d3 d4 (hstay t ht), by rw [hW₀]; exact Real.exp_le_exp.2 (by linarith [ht.1])⟩
  have hδE := relE_small (n := n) (L := L) (C := C) (A₁ := A₁) (W₀ := W₀) (C₃ := C₃) (b₁ := b₁) (m := m) (ħ := ħ) (δe := δe) hL hC1 (by linarith) hW₀0 hC₃ hb₁0 hm hm1 hħ hCK (by rw [← hCE]; exact hsE)
  have hAm : 1 ≤ A₁ * m ^ 3 := one_le_mul_of_one_le_of_one_le hA₁1 (one_le_pow₀ hm1)
  have hCm : 0 ≤ C₃ * m := by positivity
  have hcm : 0 < (4 * C * m ^ 3)⁻¹ := by positivity
  -- the classical energies at the time `a`
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hε4 : min (min (min (ρ / 2) (η / 2)) ρN) (ε / 4) ≤ ε / 4 := min_le_right _ _
  have gZ := hhigh n
  have gU : ∀ i : Fin (n + 1), ‖dt Z (a, i * (L / (n + 1)))‖ ≤ M₀ := fun i => (hMb a haI' _ (hsite n i)).2.1
  have gQ : ∀ i : Fin (n + 1), ‖dθ Z (a, i * (L / (n + 1)))‖ ≤ M₀ := fun i => (hMb a haI' _ (hsite n i)).2.2.1
  have hkin := UnfoldedOnly.kin_sum (z := z a) (a := p a) (b := q a) hh0 hL gZ gU hε0.le hεh (fun i => by linarith [hnear' a haI' i]) (fun i => by linarith [hvelZ a haI' i])
  have hbond := fun (x : Fin (n + 1) → ℍ) (hx : ‖cz x - cz (z a)‖ ≤ ρ₁ / m) => UnfoldedOnly.bond_ball (x := x) (z := z a) hh0 hL hm hm0 gZ gQ hε0 hεh (fun i => (hnear' a haI' i).trans_le hε4)
    (fun i => (hslopeZ a haI' i).trans_le hε4) (hslope a haI') hCm' (hrρ.trans hρ₁ε) hρ₁L hx
  have hk₀ := UnfoldedOnly.kin_bound (n := n) hh0 hL gZ gU
  have hbud := packet_budget (W := W₀) (e₁ := η / 8) hW₀0 hLκ0 hη hθ hε0.le hε1 (hk₀.trans hP.ge) (by rw [hW₀]; exact hriem n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)) hθ1 hεη le_rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin (n + 1) → ℝ, G = fun i : Fin (n + 1) => (L / m) ^ 2 * (‖dθ Z (a, i * (L / (n + 1)))‖ ^ 2 / (Z (a, i * (L / (n + 1)))).im ^ 2 + UnfoldedOnly.nearC h₀ M₀ * ε) := ⟨_, rfl⟩
  have hG0 : ∀ i, 0 ≤ G i := fun i => by
    have := UnfoldedOnly.nearC_nonneg hh0 M₀
    rw [hG]; positivity
  have hGs : m / (2 * L) * ∑ i, G i = 1 / 2 * ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (‖dθ Z (a, i * (L / (n + 1)))‖ ^ 2 / (Z (a, i * (L / (n + 1)))).im ^ 2) + 1 / 2 * (Lκ * ε) := by
    rw [hLκ, mul_assoc L, ← mul_add, ← UnfoldedOnly.sum_err, hG, Finset.mul_sum, Finset.mul_sum, ← hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  intro V hV
  obtain ⟨x, hx1, ⟨hx3, hx4⟩, hx2⟩ := follow_U hL hab hħ hħ1 hχ' hr0 hr1 (hrρ.trans_lt hρ₁R) hRh hV hAm hW₀0 hCm hcm hdb (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hδe0.le hδE
  refine ⟨x, hx1, fun t ht => ?_, ?_⟩
  swap
  · -- the energy
    obtain ⟨u', -, hr', hb, -⟩ := hdb a haI
    obtain ⟨-, d2, -, d4⟩ := hdat a
    refine UnfoldedOnly.energy_unit hx3 hx4 ?_
    have hGb : ∀ y : Fin (n + 1) → ℍ, ‖cz y - (u a).2.2.2.2‖ ≤ ρ₁ / m → ∀ i, ManyPoints.gap i y ^ 2 ≤ G i := fun y hy i => by
      rw [d4] at hy
      have h3 := mul_le_mul_of_nonneg_left (hbond y hy i) (sq_nonneg (L / m))
      rw [hG]
      refine le_trans (le_of_eq ?_) h3
      field_simp
    obtain ⟨Q, h1, h2⟩ := UnfoldedOnly.start_energy_sharp (t₀ := a) (e₁ := η / 8) hL hC1 hA₁1 hb₁0 hm hm1 hħ hħ1 hχ' hr0 hr1 (hrρ.trans hρ₁R.le) hRh (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hb hr'.sym hθ
      (Eq.trans_le (by rw [d2, d4, hm]) hkin) hG0 hGb hGs.le (by rw [← hCV, hm]; exact hsV)
    refine ⟨Q, h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    rw [← hW₀, ← hLκ]
    exact hbud
  obtain ⟨α, hα⟩ := hx2 t ht
  refine ⟨_, le_of_sq_le_sq (hα.trans ?_) hη.le, ?_⟩
  · have h3 : 6 * δe * (b - a + 1) = η ^ 2 := by rw [hδe]; field_simp
    have h4 : 0 ≤ 6 * δe := by positivity
    linarith
  · obtain ⟨u', -, -, hb, -⟩ := hdb t ht
    have h4 := (hdat t).2.2.2
    have hae := gS_ae (hb.stay.mono (ballH_mono (hrρ.trans_lt hρ₁R).le)) (isCompact_ballH fun i => by linarith [hb.high i]) (continuous_pC (ħ := ħ) hχ' (u t)) (pC_off hχ' (u t))
    filter_upwards [Lp.coeFn_smul α (pS ħ χ (ρ₁ / m) (u t)), hae] with y a1 a2 hy
    rw [a1, Pi.smul_apply, show pS ħ χ (ρ₁ / m) (u t) y = _ from a2] at hy
    by_contra hcon
    refine hy ?_
    rw [glue_of_not, smul_zero]
    rintro ⟨g, hg⟩
    refine hcon ⟨g, fun j => ?_⟩
    have g1 : dist (cz (g • y)) (u t).2.2.2.2 ≤ ρ₁ / m := hg
    rw [h4] at g1
    have g2 : ‖((g • y j : ℍ) : ℂ) - z t j‖ ≤ η / 2 := by
      rw [← dist_eq_norm]; exact ((dist_le_pi_dist (cz (g • y)) (cz (z t)) j).trans g1).trans (hrρ.trans hρ₁η)
    have g3 : ‖(z t j : ℂ) - Z (t, j * (L / (n + 1)))‖ < η / 2 := (hnear t (hI t ht) j).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc _ = ‖(((g • y j : ℍ) : ℂ) - z t j) + ((z t j : ℂ) - Z (t, j * (L / (n + 1))))‖ := by congr 1; simp only [smp]; ring
      _ < _ := (norm_add_le _ _).trans_lt (by linarith)

/-! ## 2. The fields -/

/-- **States that live near a universe have its fields**: at one time `τ`, in any units of accuracy `1/(m + 1)` with `m → ∞`. -/
theorem fields_of_near {L T0 τ : ℝ} (hL : 0 < L) (f : ℕ → Obs) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} {w : ℝ × ℝ → ℍ} (hW : IsWave L T0 fun r => (w r : ℂ)) (hτ0 : T0 < τ)
    {x : ∀ ħ, HU (ptsN ħ)} {m : ℝ → ℕ} (hm : Tendsto m (𝓝[>] 0) atTop)
    (hx : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1 ∧ IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) (V ħ (ptsN ħ)) ∧
      ∃ ψ : HU (ptsN ħ), ‖V ħ (ptsN ħ) τ 0 (x ħ) - ψ‖ ≤ 1 / ((m ħ : ℝ) + 1) ∧ LivesNear (1 / ((m ħ : ℝ) + 1)) (smp L (ptsN ħ) (fun r => (w r : ℂ)) τ) ψ) (v : ℕ) (h : Test L) :
    Tendsto (fun ħ => ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)) : ℝ) : ℂ) * Complex.I))) := by
  have hwc : Continuous fun θ => w (τ, θ) := continuous_iff_continuousAt.2 fun θ => (continuousAt_shape hW (r := (τ, θ)) hτ0).comp (f := fun θ : ℝ => (τ, θ)) (by fun_prop)
  have hhc : Continuous h.1 := h.2.1.continuous
  set Φ : ℕ → ℝ := fun n => ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (h.1 (j * (L / (n + 1))) * (f v).1 (w (τ, j * (L / (n + 1))))) with hΦ
  have hΦlim : Tendsto (fun ħ => Φ (ptsN ħ)) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)))) :=
    (tendsto_riemann hL (hhc.mul ((f v).1.continuous.comp hwc))).comp tendsto_ptsN
  have hexp : Tendsto (fun ħ => Complex.exp ((Φ (ptsN ħ) : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)) : ℝ) : ℂ) * Complex.I))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp hΦlim
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hhc.continuousOn
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 ⟨le_rfl, hL.le⟩)
  have hdiff : Tendsto (fun ħ => ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ - Complex.exp ((Φ (ptsN ħ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨η₀, hη₀, hmod⟩ := modulus (f v).1.continuous ((isCompact_Icc (a := (0 : ℝ)) (b := L)).image hwc) (show 0 < ε / (8 * (L * H + 1)) by positivity)
    have hmη : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / ((m ħ : ℝ) + 1) < min η₀ (min 1 (ε / 8)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm).eventually (gt_mem_nhds (show 0 < min η₀ (min 1 (ε / 8)) by positivity))
    filter_upwards [hx, hmη] with ħ hF hsmall
    obtain ⟨nx, hflow, ψ, hψ1, hψ2⟩ := hF
    have e1 : ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ =
        ⟪V ħ (ptsN ħ) τ 0 (x ħ), UnfoldedLattice.phaseU (smear L (fun _ => f) (ptsN ħ) v h) (V ħ (ptsN ħ) τ 0 (x ħ))⟫_ℂ := by
      have e2 : V ħ (ptsN ħ) 0 τ (V ħ (ptsN ħ) τ 0 (x ħ)) = x ħ := by
        have := congrArg (fun S : HU (ptsN ħ) ≃ₗᵢ[ℂ] HU (ptsN ħ) => S (x ħ)) (hflow.comp 0 τ 0)
        rw [hflow.refl] at this
        exact this
      have e3 := (V ħ (ptsN ħ) 0 τ).inner_map_map (V ħ (ptsN ħ) τ 0 (x ħ)) (UnfoldedLattice.phaseU (smear L (fun _ => f) (ptsN ħ) v h) (V ħ (ptsN ħ) τ 0 (x ħ)))
      rw [e2] at e3
      exact e3
    have hk : (0 : ℝ) < 1 / ((m ħ : ℝ) + 1) := by positivity
    have h3 := expect_U (y := V ħ (ptsN ħ) τ 0 (x ħ)) (by rw [LinearIsometryEquiv.norm_map, nx]) (ε := L * H * (ε / (8 * (L * H + 1)))) (Φ := Φ (ptsN ħ)) (by positivity) hψ1 hψ2
      (s := smear L (fun _ => f) (ptsN ħ) v h) (fun g z => by
        rw [smear_apply, smear_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [show (g • z) j = g • z j from rfl, (f v).2 g]) (fun z hz => by
        rw [smear_apply, hΦ, ← Finset.sum_sub_distrib]
        have hj : ∀ j : Fin (ptsN ħ + 1), |L / ((ptsN ħ : ℝ) + 1) * h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (z j) - L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (w (τ, j * (L / (ptsN ħ + 1)))))| ≤
            L / ((ptsN ħ : ℝ) + 1) * (H * (ε / (8 * (L * H + 1)))) := fun j => by
          have h1 : ‖(z j : ℂ) - w (τ, j * (L / (ptsN ħ + 1)))‖ < η₀ := (hz j).trans (hsmall.trans_le (min_le_left _ _))
          rw [show L / ((ptsN ħ : ℝ) + 1) * h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (z j) - L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (w (τ, j * (L / (ptsN ħ + 1))))) =
            L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * ((f v).1 (z j) - (f v).1 (w (τ, j * (L / (ptsN ħ + 1)))))) by ring, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hH _ (site_mem hL j)) (hmod _ ⟨_, site_mem hL j, rfl⟩ _ h1).le (abs_nonneg _) hH0) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp)
    rw [dist_zero_right, e1]
    refine h3.trans_lt ?_
    have h4 : L * H * (ε / (8 * (L * H + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hL.le hH0]
    have h5 := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h6 := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h7 : L * H * (ε / (8 * (L * H + 1))) * (1 + 1 / ((m ħ : ℝ) + 1)) ≤ ε / 8 * 2 := mul_le_mul h4 (by linarith) (by positivity) (by positivity)
    linarith
  have h6 := hdiff.add hexp
  rw [zero_add] at h6
  exact h6.congr fun ħ => sub_add_cancel _ _

/-! ## 3. Every universe -/

/-- **The states that follow a universe and start with the energy of its waves.** -/
theorem exists_follow_sharp {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {P P' lam : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ}
    (hP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (hP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) (hl : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r)
    (pP : ∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x))
    (hvac : IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0)) (h0 : T0 < τ₀) (h01 : τ₀ ≤ τ₁) (hmov : Moves (fun r => gowdyPt P P' (Gowdy.pt r.1 r.2)) τ₀ τ₁) :
    ∃ x : ∀ ħ, HU (ptsN ħ), (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1) ∧
      (∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
        Tendsto (fun ħ => ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ) (𝓝[>] 0)
          (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I)))) ∧
      ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) τ₀ 0 (x ħ) ∧
        kap L ħ (ptsN ħ) * en (epl ħ τ₀) q ≤ EinsteinLimit.waveE L (fun r => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) τ₀ + ε := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ → ℍ, w = fun r => gowdyPt P P' (Gowdy.pt r.1 r.2) := ⟨_, rfl⟩
  have hW : IsWave L T0 fun r => (w r : ℂ) := by rw [hw]; exact isWave_of_vacuum hP hP' hl pP pP' hvac
  rw [← hw] at hmov
  have hall : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), FolSharp L (ptsN ħ) ħ τ₀ τ₁ w η := fun η hη => by
    obtain ⟨c, hc, n₀, h⟩ := fol_U_sharp hL hW h0 h01 hmov η hη
    filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc)] with ħ hħ h1 h2 using h _ h1 ħ hħ (le_of_lt h2)
  obtain ⟨m, hm, hmF⟩ := diagonal_nat (P := fun _ k ħ => 0 < ħ ∧ FolSharp L (ptsN ħ) ħ τ₀ τ₁ w (1 / ((k : ℝ) + 1))) fun _ => ⟨0, fun k _ => by
    filter_upwards [self_mem_nhdsWithin, hall (1 / ((k : ℝ) + 1)) (by positivity)] with ħ hħ hF using ⟨hħ, hF⟩⟩
  have hmF := hmF 0
  have pick : ∀ ħ : ℝ, ∃ x : HU (ptsN ħ), (0 < ħ ∧ FolSharp L (ptsN ħ) ħ τ₀ τ₁ w (1 / ((m ħ : ℝ) + 1))) → ‖x‖ = 1 ∧
      (∀ t ∈ Icc τ₀ τ₁, ∃ ψ : HU (ptsN ħ), ‖V ħ (ptsN ħ) t 0 x - ψ‖ ≤ 1 / ((m ħ : ℝ) + 1) ∧ LivesNear (1 / ((m ħ : ℝ) + 1)) (smp L (ptsN ħ) (fun r => (w r : ℂ)) t) ψ) ∧
      ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) τ₀ 0 x ∧ kap L ħ (ptsN ħ) * en (epl ħ τ₀) q ≤ EinsteinLimit.waveE L (fun r => (w r : ℂ)) τ₀ + 1 / ((m ħ : ℝ) + 1) := fun ħ => by
    by_cases hh : 0 < ħ ∧ FolSharp L (ptsN ħ) ħ τ₀ τ₁ w (1 / ((m ħ : ℝ) + 1))
    · obtain ⟨x, hx⟩ := hh.2 (V ħ (ptsN ħ)) (hV ħ hh.1 _)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hh⟩
  choose x hx using pick
  refine ⟨x, hmF.mono fun ħ hh => (hx ħ hh).1, fun τ hτ v h => ?_, fun ε hε => ?_⟩
  · have h3 := fields_of_near hL f (V := V) hW (h0.trans_le hτ.1) hm (hmF.mono fun ħ hh => ⟨(hx ħ hh).1, hV ħ hh.1 _, (hx ħ hh).2.1 τ hτ⟩) v h
    rw [hw] at h3
    exact h3
  · have hmε : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / ((m ħ : ℝ) + 1) < ε := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm).eventually (gt_mem_nhds hε)
    filter_upwards [hmF, hmε] with ħ hh hs
    obtain ⟨-, -, q, h1, h2⟩ := hx ħ hh
    rw [hw] at h2
    exact ⟨q, h1, h2.trans (by linarith)⟩

end RH.GravityLaw.UnfoldedLimit

#print axioms RH.GravityLaw.UnfoldedLimit.fol_U_sharp
#print axioms RH.GravityLaw.UnfoldedLimit.fields_of_near
#print axioms RH.GravityLaw.UnfoldedLimit.exists_follow_sharp
