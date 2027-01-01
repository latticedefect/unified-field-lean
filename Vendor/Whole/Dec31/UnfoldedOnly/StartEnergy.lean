import Vendor.Whole.Dec31.UnfoldedOnly.Falls
import Vendor.Whole.Dec31.UnfoldedLimit.Follow
import Vendor.Whole.Dec30.EinsteinLimit.EnergyRate

/-!
# The energy of the glued packet is bounded, whatever the number of points

The statement `EinsteinLimit.energy_start` of the table, for the packet repeated over all relabellings.

* `rel_size`: a function bounded by a constant and a linear part times the Gaussian, compared with the packet, over all configurations.
* `gap_ball`: neighbours of a configuration near `q` are near, in the half-plane.
* `grad_glue`, `gap_glue`: the energy of the glued packet is that of the packet: nothing is counted twice.
* **`energy_later`**: along an evolution where the energy falls, a bound at the start holds at all later times.
* **`start_energy`**: with `m = n + 1` points, neighbours at most `C/m` apart, data at most `A₁ m³` and `ħ m⁴⁸` small, the energy of the glued packet in the units of the classical lattice is at most `4e C² L + 2 e^{−2t₀} (C + 2)²/(L h₀²) + 1`. No `n`, no `ħ`.

Used by name: `packet_ge`, `le_centre`, `ratio_le`, `size_glue`, `gS_size`, `stU_gC` (`UnfoldedLimit`); `gden_glue`, `norm_grad`, `gap_smul` (`UnfoldedLattice.lean`); `comp_pkF_le`, `comp_some_eq`, `one_add_half_sq_le_cosh`, `moment_le`, `isForm2_qF` (`Dec30/EinsteinLimit`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.UnfoldedLimit
open RH.GravityLaw.EinsteinLimit (pkF contDiff_pkF pkF_zero qF isForm2_qF gI normSq_expPhs moment_le lintegral_shift phs comp_pkF_le comp_some_eq bv bv_true bv_false one_add_half_sq_le_cosh dens₀)

open scoped Topology ContDiff InnerProductSpace ENNReal

variable {N : ℕ} {r B ħ c : ℝ} {χ : (Fin N → ℂ) → ℝ}

/-- **A constant and a linear part times the Gaussian, compared with the packet.** -/
theorem rel_size {h : ℝ} (hh : 0 < h) (hχ : EinsteinLimit.Cut r B χ) (hr : 0 < r) (hN : 1 ≤ N) (hħ : 0 < ħ) {u : EinsteinLimit.Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hin : ∀ i, h ≤ (u.2.2.2.2 i).im) (hrN : 8 * N * r ≤ h)
    (hħr : 8 * Real.exp 1 * ((N : ℝ) + 1) * ħ ≤ c * r ^ 2) {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (R : (Fin N → ℍ) → ℂ)
    (hR : ∀ z, ‖R z‖ ≤ if ‖cz z - u.2.2.2.2‖ ≤ r then (a + K * ‖cz z - u.2.2.2.2‖) *
      ‖Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 (cz z - u.2.2.2.2))‖ else 0) :
    size R ≤ ENNReal.ofReal (4 * Real.exp 1 * a ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * ((N : ℝ) + 1) / c) * size fun z => pkF ħ χ u (cz z) := by
  set q := u.2.2.2.2 with hq
  set M := u.2.2.2.1 with hM
  have hQ := isForm2_qF hc hpos
  have hcQ := hQ.cont
  have hκ : 0 < 1 / ħ := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr8 : r ≤ h / 2 := by nlinarith
  set E0 := Real.exp (-2 * u.2.1.im) with hE0
  have hE00 : 0 < E0 := Real.exp_pos _
  set G : (Fin N → ℂ) → ℝ≥0∞ := (Metric.closedBall q r).indicator fun ζ => ENNReal.ofReal ((a + K * ‖ζ - q‖) ^ 2 * (E0 * Real.exp (-(1 / ħ) * qF M (ζ - q)))) with hG
  have hB : MeasurableSet (Metric.closedBall q r) := Metric.isClosed_closedBall.measurableSet
  have hGm : Measurable G := Measurable.indicator (by fun_prop) hB
  have h1 : size R ≤ ∫⁻ z, G (cz z) ∂volN N := by
    refine lintegral_mono fun z => ?_
    have hz := hR z
    by_cases hb : ‖cz z - q‖ ≤ r
    · rw [if_pos hb] at hz
      have hm : cz z ∈ Metric.closedBall q r := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hb
      rw [hG, indicator_of_mem hm]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (le_of_eq ?_))
      rw [mul_pow, normSq_expPhs hS]
    · rw [if_neg hb] at hz
      have : R z = 0 := norm_le_zero_iff.1 hz
      rw [this]; simp
  have h2 := le_centre (q := q) (r := r) (fun i => by have := hin i; change r < (u.2.2.2.2 i).im; linarith) hGm fun ζ hζ => by rw [hG, indicator_of_notMem hζ]
  have hc3 : ∀ ξ, ‖ξ‖ ^ 2 ≤ qF M ξ / c := fun ξ => by rw [le_div_iff₀ hc, mul_comm]; exact hQ.ge ξ
  set Fm : (Fin N → ℂ) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (2 * a ^ 2 * E0 * Real.exp (-(1 / ħ) * qF M ξ)) + ENNReal.ofReal (2 * K ^ 2 * E0 / c * (qF M ξ ^ 1 * Real.exp (-(1 / ħ) * qF M ξ))) with hFm
  have h3 : ∫⁻ ζ, G ζ ≤ ENNReal.ofReal ((2 * a ^ 2 + 2 * Real.exp 1 * K ^ 2 * ħ * ((N : ℝ) + 1) / c) * E0) * gI (qF M) (1 / ħ) := by
    calc _ ≤ ∫⁻ ζ, Fm (ζ - q) := by
          refine lintegral_mono fun ζ => (indicator_le_self' (fun _ _ => bot_le) ζ).trans ?_
          have hQ0 := hQ.nonneg (ζ - q)
          simp only [hFm]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 := hc3 (ζ - q)
          have a3 : (a + K * ‖ζ - q‖) ^ 2 ≤ 2 * a ^ 2 + 2 * K ^ 2 * (qF M (ζ - q) / c) := by
            have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * K ^ 2 by positivity)
            nlinarith [sq_nonneg (a - K * ‖ζ - q‖)]
          calc _ ≤ (2 * a ^ 2 + 2 * K ^ 2 * (qF M (ζ - q) / c)) * (E0 * Real.exp (-(1 / ħ) * qF M (ζ - q))) := mul_le_mul_of_nonneg_right a3 (by positivity)
            _ = _ := by rw [pow_one]; ring
      _ = ∫⁻ ξ, Fm ξ := lintegral_shift Fm q
      _ = ENNReal.ofReal (2 * a ^ 2 * E0) * gI (qF M) (1 / ħ) + ENNReal.ofReal (2 * K ^ 2 * E0 / c) * ∫⁻ ξ, ENNReal.ofReal (qF M ξ ^ 1 * Real.exp (-(1 / ħ) * qF M ξ)) := by
          simp only [hFm]
          rw [lintegral_add_left (by fun_prop), gI]
          congr 1
          · simp only [ENNReal.ofReal_mul (show 0 ≤ 2 * a ^ 2 * E0 by positivity)]
            exact lintegral_const_mul _ (by fun_prop)
          · simp only [ENNReal.ofReal_mul (show 0 ≤ 2 * K ^ 2 * E0 / c by positivity)]
            exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (2 * a ^ 2 * E0) * gI (qF M) (1 / ħ) +
            ENNReal.ofReal (2 * K ^ 2 * E0 / c) * (ENNReal.ofReal (Real.exp 1 * (1 : ℕ).factorial * (((N : ℝ) + 1) / (1 / ħ)) ^ 1) * gI (qF M) (1 / ħ)) :=
          add_le_add le_rfl (mul_le_mul_right (moment_le hQ hN hκ 1) _)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          rw [Nat.factorial_one, pow_one]
          push_cast
          field_simp
  have h4 := UnfoldedLimit.packet_ge hh hχ hr hN hħ hS hc hpos hin hrN hħr
  rw [← hq, ← hM, ← hE0] at h4
  set P1 := ∏ i, (((q i).im - r) ^ 2)⁻¹ with hP1
  set P2 := ∏ i, ((q i).im + r) ^ 2 with hP2
  have hP10 : 0 ≤ P1 := Finset.prod_nonneg fun i _ => by positivity
  have hP20 : 0 ≤ P2 := Finset.prod_nonneg fun i _ => by positivity
  have h5 : P1 * P2 ≤ Real.exp 1 := UnfoldedLimit.ratio_le hh hr.le hrN hr8 hin
  set A := 2 * a ^ 2 + 2 * Real.exp 1 * K ^ 2 * ħ * ((N : ℝ) + 1) / c with hA
  have hA0 : 0 ≤ A := by positivity
  calc _ ≤ ENNReal.ofReal P1 * (ENNReal.ofReal (A * E0) * gI (qF M) (1 / ħ)) := h1.trans (h2.trans (mul_le_mul_right h3 _))
    _ = ENNReal.ofReal P1 * ENNReal.ofReal A * (ENNReal.ofReal E0 * gI (qF M) (1 / ħ)) := by rw [ENNReal.ofReal_mul hA0]; ring
    _ ≤ ENNReal.ofReal P1 * ENNReal.ofReal A * (2 * (ENNReal.ofReal P2 * size fun z => pkF ħ χ u (cz z))) := mul_le_mul_right h4 _
    _ = ENNReal.ofReal ((P1 * P2) * (2 * A)) * size fun z => pkF ħ χ u (cz z) := by
        have key : ENNReal.ofReal ((P1 * P2) * (2 * A)) = ENNReal.ofReal P1 * ENNReal.ofReal P2 * (2 * ENNReal.ofReal A) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hP10 hP20), ENNReal.ofReal_mul hP10, ENNReal.ofReal_mul two_pos.le, show ENNReal.ofReal 2 = 2 by simp]
        rw [key]; ring
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc _ ≤ Real.exp 1 * (2 * A) := mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = _ := by rw [hA]; ring

/-- **Neighbours near a configuration are near in the half-plane.** -/
theorem gap_ball {h s : ℝ} (hh : 0 < h) {q : Fin N → ℂ} (hq : ∀ i, h ≤ (q i).im) (hr : r ≤ h / 2) (hs : ∀ i, ‖q (finRotate N i) - q i‖ ≤ s) {z : Fin N → ℍ} (hz : ‖cz z - q‖ ≤ r) (i : Fin N) :
    gap i z ≤ 2 * (s + 2 * r) / h := by
  have h1 : ∀ i, ‖(z i : ℂ) - q i‖ ≤ r := fun i => (norm_le_pi_norm (cz z - q) i).trans hz
  have h2 : ∀ i, h / 2 ≤ (z i).im := fun i => by
    have a := (Complex.abs_im_le_norm ((z i : ℂ) - q i)).trans (h1 i)
    rw [Complex.sub_im, coe_im] at a
    linarith [hq i, (abs_le.1 a).1]
  have h3 : ‖(z (finRotate N i) : ℂ) - z i‖ ≤ s + 2 * r := by
    calc ‖(z (finRotate N i) : ℂ) - z i‖ = ‖(q (finRotate N i) - q i) + ((z (finRotate N i) : ℂ) - q (finRotate N i)) - ((z i : ℂ) - q i)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by linarith [hs i, h1 i, h1 (finRotate N i)]
  have h0 : 0 ≤ s + 2 * r := (norm_nonneg _).trans h3
  have h4 := one_add_half_sq_le_cosh (dist_nonneg (x := z i) (y := z (finRotate N i)))
  rw [cosh_dist, dist_comm (z i : ℂ), dist_eq_norm] at h4
  have h5 : h ^ 2 / 2 ≤ 2 * (z i).im * (z (finRotate N i)).im := by nlinarith [h2 i, h2 (finRotate N i)]
  have h6 : ‖(z (finRotate N i) : ℂ) - z i‖ ^ 2 / (2 * (z i).im * (z (finRotate N i)).im) ≤ (s + 2 * r) ^ 2 / (h ^ 2 / 2) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by positivity) h5
  have h7 : (s + 2 * r) ^ 2 / (h ^ 2 / 2) = (2 * (s + 2 * r) / h) ^ 2 / 2 := by field_simp
  rw [h7] at h6
  exact le_of_sq_le_sq (by rw [gap]; linarith) (by positivity)

section state

variable {n : ℕ} {χ : (Fin (n + 1) → ℂ) → ℝ} {K : Set (Fin (n + 1) → ℍ)} {U : (Fin (n + 1) → ℍ) → ℂ}

/-- **The gradient of the glued function at the point `i`**: what it is over all configurations, counted once. -/
theorem grad_glue (hd : NoReturn K) (hK : IsCompact K) (hU : C2N U) (h0 : ∀ z, z ∉ K → U z = 0) (i : Fin (n + 1)) {T : ℝ} (hT : 0 ≤ T)
    (h : size (DD 1 i U) + size (DD Complex.I i U) ≤ ENNReal.ofReal T) : ∑ b, ‖gradU i b (toQU 1 (gC hd hK hU h0))‖ ^ 2 ≤ T := by
  have e1 : ∑ b, ‖gradU i b (toQU 1 (gC hd hK hU h0))‖ ^ 2 = ∫ z, gden i (glue K U) z ∂muU n := by
    rw [Fintype.sum_bool]; exact norm_grad 1 (gC hd hK hU h0) i
  have hgn : ∀ G : (Fin (n + 1) → ℍ) → ℂ, ∀ z, 0 ≤ gden i G z := fun G z => by rw [gden]; positivity
  obtain ⟨s, hs⟩ : ∃ s : (Fin (n + 1) → ℍ) → ℂ, s = fun z => ((√(gden i U z) : ℝ) : ℂ) := ⟨_, rfl⟩
  have cs : Continuous s := by rw [hs]; exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_gden hU.c1 i))
  have s2 : ∀ z, ‖s z‖ ^ 2 = gden i U z := fun z => by rw [hs]; simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hgn U z)]
  have s0 : ∀ z, z ∉ K → s z = 0 := fun z hz => by
    have a := fun v => DD_zero_off isOpen_univ hK (fun z _ => h0 z) v i z trivial hz
    rw [hs]; simp only [gden, a]; simp
  have e2 : ∀ z, gden i (glue K U) z = ‖glue K s z‖ ^ 2 := fun z => by
    obtain ⟨g1, g2⟩ := gden_glue hd hK h0 0 hU i z
    by_cases hz : ∃ g : W, g • z ∈ K
    · obtain ⟨g, hg⟩ := hz
      rw [g1 g hg, glue_of_mem hd hg, norm_mul, norm_chi, one_mul, s2]
    · rw [g2 hz, glue_of_not hz]; simp
  have e3 : size s ≤ ENNReal.ofReal T := by
    refine le_trans (le_of_eq ?_) h
    have mD : Measurable fun z => ENNReal.ofReal (‖DD 1 i U z‖ ^ 2) := ((hU.c1.continuous_DD 1 i).norm.pow 2).measurable.ennreal_ofReal
    rw [size, size, size, ← lintegral_add_left mD]
    refine lintegral_congr fun z => ?_
    rw [s2, gden, ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [e1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => hgn _ z) (continuous_gden (isCoreU_glue hd hK h0 0 hU).smooth.c1 i).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hT ?_
  simp only [e2]
  exact (size_glue hd 0 cs s0).trans_le e3

/-- **The bond at the point `i` of the glued function.** -/
theorem gap_glue (hd : NoReturn K) (hK : IsCompact K) (hU : C2N U) (h0 : ∀ z, z ∉ K → U z = 0) (i : Fin (n + 1)) {G : ℝ} (hG : ∀ z ∈ K, gap i z ≤ G) :
    ‖gapC n i (toQU 1 (gC hd hK hU h0))‖ ≤ G * ‖gS K U‖ := by
  rw [← stU_gC hd hK hU h0]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [cvU_ae 1 (Sum.inr i) (gC hd hK hU h0), stU_ae (gC hd hK hU h0)] with z a b
  rw [show (gapC n i (toQU 1 (gC hd hK hU h0)) : (Fin (n + 1) → ℍ) → ℂ) z = _ from a, b]
  show ‖((√1 * gap i z : ℝ) : ℂ) * glue K U z‖ ≤ G * ‖glue K U z‖
  rw [Real.sqrt_one, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ gap i z from dist_nonneg)]
  by_cases hz : ∃ g : W, g • z ∈ K
  · obtain ⟨g, hg⟩ := hz
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← gap_smul g i z]; exact hG _ hg
  · rw [glue_of_not hz, norm_zero, mul_zero, mul_zero]

/-- A component of the gradient of the packet, as a function of the configurations. -/
theorem DD_pC (hχ : EinsteinLimit.Cut r B χ) (u : EinsteinLimit.Data (n + 1)) (i : Fin (n + 1)) (b : Bool) (z : Fin (n + 1) → ℍ) :
    DD (dir b) i (pC ħ χ u) z = comp (pkF ħ χ u) (some (i, b)) z := by
  rw [comp_some_eq ((contDiff_pkF ħ hχ.smooth u).of_le (by norm_num)) (i, b) z, DD]
  have h : exN (pC ħ χ u) =ᶠ[𝓝 (cz z)] pkF ħ χ u := by
    filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ
    obtain ⟨w, rfl⟩ := upN_cases hζ
    rw [exN_cz]; rfl
  rw [h.fderiv_eq]; rfl

/-- **The energy of the glued packet.** -/
theorem start_energy {L t₀ C A₁ b₁ C₃ m R h₀ : ℝ} (hL : 0 < L) (hC : 1 ≤ C) (hA₁ : 1 ≤ A₁) (hb₁ : 0 ≤ b₁) (hm : m = (n : ℝ) + 1) (hm1 : 1 ≤ m) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1)
    (hχ : EinsteinLimit.Cut r (b₁ * m ^ 6) χ) (hr : 0 < r) (hr1 : r ≤ 1) (hrm : r ≤ 1 / m) (hrR : r ≤ R) (hRh : R < h₀) (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ (4 * C * m ^ 3)⁻¹ * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ h₀)
    {u u' : EinsteinLimit.Data (n + 1)} (hb : DataU (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ r R h₀ C₃ u u') (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j)
    (hmom : ∀ j : Fin (n + 1) × Bool, (u.2.2.2.2 j.1).im * |u.2.2.1 j| ≤ C * L / m) (hd : ∀ i, ‖u.2.2.2.2 (finRotate (n + 1) i) - u.2.2.2.2 i‖ ≤ C / m)
    (hsmall : 32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2 * (ħ * m ^ 48) ≤ 1) :
    ∃ q : QU n 1, embU n 1 q = pS ħ χ r u ∧
      kap L ħ n * en (epl ħ t₀) q ≤ (4 * Real.exp 1 * C ^ 2 * L + 2 * Real.exp (-2 * t₀) * (C + 2) ^ 2 / (L * h₀ ^ 2) + 1) * ‖pS ħ χ r u‖ ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hh : 0 < h₀ := by linarith
  have hr2 : r ≤ h₀ / 2 := by rw [e0] at hrN; nlinarith
  have hcard : ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) = 2 * m := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; rw [hm]; ring
  obtain ⟨Kb, hKb⟩ : ∃ Kb : Set (Fin (n + 1) → ℍ), Kb = ballH u.2.2.2.2 r := ⟨_, rfl⟩
  have hKc : IsCompact Kb := hKb ▸ isCompact_ballH fun i => by linarith [hb.high i]
  have hdK : NoReturn Kb := hKb ▸ hb.stay.mono (ballH_mono hrR)
  have hU : C2N (pC ħ χ u) := c2_cz (contDiff_pkF ħ hχ.smooth u)
  have h0 : ∀ z, z ∉ Kb → pC ħ χ u z = 0 := hKb ▸ pC_off hχ u
  have hp : pS ħ χ r u = gS Kb (pC ħ χ u) := by rw [hKb]; rfl
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ‖pS ħ χ r u‖ ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYs : ENNReal.ofReal Y = size (pC ħ χ u) := by rw [hY, hp]; exact gS_size hdK hKc hU.c1.continuous h0
  have hc : 0 < (4 * C * m ^ 3)⁻¹ := by positivity
  refine ⟨toQU 1 (gC hdK hKc hU h0), by rw [embU_toQU, stU_gC, hp], ?_⟩
  -- the constant of the gradient
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁ := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  rw [← hK₂] at hsmall
  have m3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A₁ * m ^ 3 + (A₁ * m ^ 3 + 1) * (2 * m * (A₁ * m ^ 3) + b₁ * m ^ 6) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKle : K ≤ K₂ * m ^ 9 := by
    have a1 : 1 ≤ A₁ * m ^ 3 := one_le_mul_of_one_le_of_one_le hA₁ m3
    have p1 : m ^ 3 ≤ m ^ 9 := pow_le_pow_right₀ hm1 (by norm_num)
    have p2 : m ^ 7 ≤ m ^ 9 := pow_le_pow_right₀ hm1 (by norm_num)
    calc K ≤ A₁ * m ^ 3 + (A₁ * m ^ 3 + A₁ * m ^ 3) * (2 * m * (A₁ * m ^ 3) + b₁ * m ^ 6) := by rw [hK]; gcongr
      _ = A₁ * m ^ 3 + 4 * A₁ ^ 2 * m ^ 7 + 2 * A₁ * b₁ * m ^ 9 := by ring
      _ ≤ A₁ * m ^ 9 + 4 * A₁ ^ 2 * m ^ 9 + 2 * A₁ * b₁ * m ^ 9 := by gcongr
      _ = _ := by rw [hK₂]; ring
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 4 * Real.exp 1 * (C * L / m) ^ 2 + 4 * Real.exp 1 ^ 2 * (K₂ * m ^ 9) ^ 2 * ħ * (2 * m) * (4 * C * m ^ 3) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hhigh : ∀ i, 0 ≤ (u.2.2.2.2 i).im := fun i => hh.le.trans (hb.high i)
  -- one component of the gradient
  have g1 : ∀ i b, size (DD (dir b) i (pC ħ χ u)) ≤ ENNReal.ofReal (T / ħ ^ 2 * Y) := fun i b => by
    have h1 := rel_size hh hχ hr (Nat.le_add_left 1 n) hħ hb.real hc hb.pos hb.high hrN hħr (a := C * L / m) (K := K) (by positivity) hK0 (fun z => (ħ : ℂ) * DD (dir b) i (pC ħ χ u) z) fun z => by
      have h2 := comp_pkF_le hχ hr1 hħ hħ1 (show 0 ≤ A₁ * m ^ 3 by positivity) hb.q hhigh hb.p hb.M hs (i, b) z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hħ.le, DD_pC hχ]
      refine h2.trans ?_
      rw [hcard, ← hK]
      split_ifs
      · exact mul_le_mul_of_nonneg_right (add_le_add_left (hmom (i, b)) _) (norm_nonneg _)
      · exact le_rfl
    have h3 : size (fun z => (ħ : ℂ) * DD (dir b) i (pC ħ χ u) z) = ENNReal.ofReal (ħ ^ 2) * size (DD (dir b) i (pC ħ χ u)) := by
      have mD : Measurable fun z => ENNReal.ofReal (‖DD (dir b) i (pC ħ χ u) z‖ ^ 2) := ((hU.c1.continuous_DD _ i).norm.pow 2).measurable.ennreal_ofReal
      rw [size, size, ← lintegral_const_mul _ mD]
      refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonneg hħ.le, mul_pow]
    rw [h3, show (size fun z => pkF ħ χ u (cz z)) = size (pC ħ χ u) from rfl, ← hYs, ← ENNReal.ofReal_mul (by positivity), e0, div_inv_eq_mul] at h1
    have h4 : 4 * Real.exp 1 * (C * L / m) ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1) * (4 * C * m ^ 3) ≤ T := by
      rw [hT]
      have k2 : K ^ 2 ≤ (K₂ * m ^ 9) ^ 2 := pow_le_pow_left₀ hK0 hKle 2
      have k3 : m + 1 ≤ 2 * m := by linarith
      gcongr
    have h5 := h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 hY0))
    have h6 := mul_le_mul_right h5 (ENNReal.ofReal (ħ ^ 2)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at h6
    refine h6.trans (le_of_eq ?_)
    congr 1; field_simp
  have g2 : ∀ i, ∑ b, ‖gradU i b (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 ≤ 2 * (T / ħ ^ 2 * Y) := fun i => by
    have p : 0 ≤ T / ħ ^ 2 * Y := by positivity
    refine grad_glue hdK hKc hU h0 i (by positivity) ?_
    rw [two_mul, ENNReal.ofReal_add p p]
    exact add_le_add (g1 i true) (g1 i false)
  have g3 : ∀ i, ‖gapC n i (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 ≤ (2 * ((C + 2) / m) / h₀) ^ 2 * Y := fun i => by
    have h1 := gap_glue hdK hKc hU h0 i (G := 2 * ((C + 2) / m) / h₀) fun z hz => by
      rw [hKb] at hz
      have hz : dist (cz z) u.2.2.2.2 ≤ r := hz
      rw [dist_eq_norm] at hz
      refine (gap_ball hh hb.high hr2 hd hz i).trans ?_
      have : C / m + 2 * r ≤ (C + 2) / m := by
        rw [add_div]
        have : 2 * r ≤ 2 / m := by rw [show 2 / m = 2 * (1 / m) by ring]; linarith
        linarith
      gcongr
    rw [hY, hp, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [← hY]
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Real.exp (-2 * t₀) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have s1 : ∑ i, ∑ b, ‖gradU i b (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 ≤ m * (2 * (T / ħ ^ 2 * Y)) :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => g2 i).trans (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, e0]))
  have s2 : ∑ i, ‖gapC n i (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 ≤ m * ((2 * ((C + 2) / m) / h₀) ^ 2 * Y) :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => g3 i).trans (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, e0]))
  have hke : epl ħ t₀ = W / ħ ^ 2 := by rw [hW]; rfl
  have hk : kap L ħ n = ħ ^ 2 * (m / (2 * L)) := by rw [hm]; rfl
  rw [en, hke, hk, ← hW]
  generalize ∑ i, ∑ b, ‖gradU i b (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 = S1 at s1 ⊢
  generalize ∑ i, ‖gapC n i (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 = S2 at s2 ⊢
  calc ħ ^ 2 * (m / (2 * L)) * (S1 + W / ħ ^ 2 * S2) ≤ ħ ^ 2 * (m / (2 * L)) * (m * (2 * (T / ħ ^ 2 * Y)) + W / ħ ^ 2 * (m * ((2 * ((C + 2) / m) / h₀) ^ 2 * Y))) := by gcongr
    _ = (4 * Real.exp 1 * C ^ 2 * L + 2 * W * (C + 2) ^ 2 / (L * h₀ ^ 2) + 32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2 * (ħ * m ^ 24)) * Y := by rw [hT]; field_simp; ring
    _ ≤ (4 * Real.exp 1 * C ^ 2 * L + 2 * W * (C + 2) ^ 2 / (L * h₀ ^ 2) + 32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2 * (ħ * m ^ 48)) * Y := by
        have : m ^ 24 ≤ m ^ 48 := pow_le_pow_right₀ hm1 (by norm_num)
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hY0

/-- **The energy at the start bounds the energy at all later times**, along an evolution where the energy falls. -/
theorem energy_later {L s t E : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) (hF : Falls ħ n V)
    {x φ : HU n} (hφ : 0 < ‖φ‖) (hx : V s 0 x = ((‖φ‖⁻¹ : ℝ) : ℂ) • φ) (h : ∃ q : QU n 1, embU n 1 q = φ ∧ kap L ħ n * en (epl ħ s) q ≤ E * ‖φ‖ ^ 2) (hst : s ≤ t) :
    ∃ q : QU n 1, embU n 1 q = V t 0 x ∧ kap L ħ n * en (epl ħ t) q ≤ E := by
  obtain ⟨q₁, h1, h2⟩ := h
  have h3 : embU n 1 (((‖φ‖⁻¹ : ℝ) : ℂ) • q₁) = V s 0 x := by rw [map_smul, h1, hx]
  obtain ⟨q, h4, h5⟩ := hF s t hst (((‖φ‖⁻¹ : ℝ) : ℂ) • q₁)
  refine ⟨q, ?_, ?_⟩
  · rw [h4, h3]
    exact congrArg (fun S : HU n ≃ₗᵢ[ℂ] HU n => S x) (hV.comp 0 s t)
  · have h6 : en (epl ħ s) (((‖φ‖⁻¹ : ℝ) : ℂ) • q₁) = (‖φ‖ ^ 2)⁻¹ * en (epl ħ s) q₁ := by
      simp only [en, map_smul, norm_smul, mul_pow, ← Finset.mul_sum, Complex.norm_real, norm_inv, norm_norm, inv_pow]; ring
    rw [h6] at h5
    have hk := (kap_pos hL hħ n).le
    have h7 : 0 < ‖φ‖ ^ 2 := by positivity
    calc _ ≤ kap L ħ n * ((‖φ‖ ^ 2)⁻¹ * en (epl ħ s) q₁) := mul_le_mul_of_nonneg_left h5 hk
      _ = (‖φ‖ ^ 2)⁻¹ * (kap L ħ n * en (epl ħ s) q₁) := by ring
      _ ≤ (‖φ‖ ^ 2)⁻¹ * (E * ‖φ‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E := by field_simp

end state

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.rel_size
#print axioms RH.GravityLaw.UnfoldedOnly.start_energy
#print axioms RH.GravityLaw.UnfoldedOnly.energy_later
