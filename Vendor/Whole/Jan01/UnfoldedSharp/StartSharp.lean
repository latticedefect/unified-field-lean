import Vendor.Whole.Dec31.UnfoldedOnly.StartEnergy
import Vendor.Whole.Dec30.EinsteinLimit.VacPacketEnergy

/-!
# The energy of the glued packet is the classical energy of its centre

The statement `EinsteinLimit.energy_start_sharp` of the table, for the packet repeated over all relabellings, and the two classical energies of a lattice near a wave at any height `≥ h > 0` of the half-plane, across walls or not.

* `nearC h M`, `frac_near`, `kin_near`, `kin_sum`, `kin_bound`, `bond_near`, `bond_ball`: the estimates of `VacPacketEnergy.lean` with `h ≤ Im` in the place of `3/4 ≤ Im`. `frac_near` is the one of the table after a dilation by `3/(4h)`, which is an isometry of the half-plane.
* `size_split`: the square of `F` in terms of the squares of `i g P` and of `F − i g P`.
* **`start_energy_sharp`**: for every `θ > 0` the energy of the glued packet, in the units of the classical lattice, is at most `(1 + θ)` times the classical kinetic energy, plus the bonds at their greatest on the support, plus `e₁`, as soon as `ħ m⁴⁸` is small.
* `energy_unit`: the bound for the packet as a bound for the unit state.

Used by name: `comp_pkF_sub_le`, `packet_frac_near`, `packet_add_sq_le`, `packet_dist_sq_le`, `packet_sum_momW` (`VacPacketEnergy.lean`); `rel_size`, `grad_glue`, `gap_glue`, `DD_pC` (`UnfoldedOnly/StartEnergy.lean`); `gS_size`, `stU_gC`, `pC_off` (`UnfoldedLimit`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.UnfoldedLimit
open RH.GravityLaw.EinsteinLimit (pkF contDiff_pkF phs momW dens comp_pkF_sub_le packet_frac_near packet_add_sq_le packet_dist_sq_le packet_sum_momW sum_bool)

open scoped Topology ContDiff InnerProductSpace ENNReal

/-! ## 1. The classical energies at any height -/

/-- The constant of the classical energies near a wave of height at least `h` and velocity at most `M`. -/
def nearC (h M : ℝ) : ℝ := (2 + 6 * (3 / (4 * h) * M)) ^ 2 * (3 / (4 * h))

theorem nearC_nonneg {h : ℝ} (hh : 0 < h) (M : ℝ) : 0 ≤ nearC h M := by unfold nearC; positivity

theorem frac_near {h b M y ε s y₁ y₂ : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (hbM : b ≤ M) (hy : h ≤ y) (hε : 0 ≤ ε) (hε1 : ε ≤ h / 3) (hs : 0 ≤ s) (hsb : s ≤ b + ε) (h1 : y - ε ≤ y₁) (h2 : y - ε ≤ y₂) :
    s ^ 2 / (y₁ * y₂) ≤ b ^ 2 / y ^ 2 + nearC h M * ε := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 3 / (4 * h) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hlh : l * h = 3 / 4 := by rw [hl]; field_simp
  have k := packet_frac_near (b := l * b) (M := l * M) (y := l * y) (ε := l * ε) (s := l * s) (y₁ := l * y₁) (y₂ := l * y₂) (by positivity) (mul_le_mul_of_nonneg_left hbM hl0.le)
    (by rw [← hlh]; exact mul_le_mul_of_nonneg_left hy hl0.le) (by positivity) (by linarith [mul_le_mul_of_nonneg_left hε1 hl0.le]) (by positivity)
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsb hl0.le) (by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left h1 hl0.le) (by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left h2 hl0.le)
  have hl2 : l ^ 2 ≠ 0 := by positivity
  rw [show l * y₁ * (l * y₂) = l ^ 2 * (y₁ * y₂) by ring, mul_pow, mul_pow, mul_pow, mul_div_mul_left _ _ hl2, mul_div_mul_left _ _ hl2] at k
  rw [nearC, ← hl, mul_assoc]
  exact k

theorem im_near {z : ℍ} {Z : ℂ} {ε : ℝ} (h1 : ‖(z : ℂ) - Z‖ ≤ ε) : Z.im - ε ≤ z.im := by
  have := (abs_le.1 ((Complex.abs_im_le_norm _).trans h1)).1
  rw [Complex.sub_im, coe_im] at this; linarith

/-- The velocity of a point near that of the wave. -/
theorem kin_near {h : ℝ} (hh : 0 < h) {z : ℍ} {a b M ε : ℝ} {Z U : ℂ} (hZ : h ≤ Z.im) (hUM : ‖U‖ ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ h / 3) (h1 : ‖(z : ℂ) - Z‖ ≤ ε) (h2 : ‖(z.im : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) - U‖ ≤ ε) :
    a ^ 2 + b ^ 2 ≤ ‖U‖ ^ 2 / Z.im ^ 2 + nearC h M * ε := by
  have hy := z.im_pos
  have k2 : ‖(z.im : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ ‖U‖ + ε := by
    have := norm_le_norm_add_norm_sub' ((z.im : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) U
    linarith
  have k3 := frac_near hh (norm_nonneg U) hUM hZ hε hε1 (norm_nonneg _) k2 (im_near h1) (im_near h1)
  refine le_trans (le_of_eq ?_) k3
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.sq_norm, Complex.normSq_apply]
  simp
  field_simp

/-- A bond near that of the wave: `ν` is the number of points per length. -/
theorem bond_near {h : ℝ} (hh : 0 < h) {x y : ℍ} {ν M ε : ℝ} {Z U : ℂ} (hν : 0 < ν) (hZ : h ≤ Z.im) (hUM : ‖U‖ ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ h / 3) (h1 : ‖(x : ℂ) - Z‖ ≤ ε) (h2 : ‖(y : ℂ) - Z‖ ≤ ε)
    (h3 : ν * ‖(y : ℂ) - x‖ ≤ ‖U‖ + ε) : ν ^ 2 * dist x y ^ 2 ≤ ‖U‖ ^ 2 / Z.im ^ 2 + nearC h M * ε := by
  refine le_trans ?_ (frac_near hh (norm_nonneg U) hUM hZ hε hε1 (by positivity) h3 (im_near h1) (im_near h2))
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (packet_dist_sq_le x y) (by positivity)

/-- A sum of `n + 1` equal errors over the circle. -/
theorem sum_err {n : ℕ} {L : ℝ} (f : Fin (n + 1) → ℝ) (c : ℝ) : ∑ i, L / ((n : ℝ) + 1) * (f i + c) = ∑ i, L / ((n : ℝ) + 1) * f i + L * c := by
  simp only [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1; push_cast; field_simp

/-- The kinetic energy of a lattice near the wave. -/
theorem kin_sum {n : ℕ} {h L M ε : ℝ} (hh : 0 < h) (hL : 0 < L) {z : Fin (n + 1) → ℍ} {a b : Fin (n + 1) → ℝ} {Zs Us : Fin (n + 1) → ℂ} (hZ : ∀ i, h ≤ (Zs i).im) (hU : ∀ i, ‖Us i‖ ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ h / 3)
    (h1 : ∀ i, ‖(z i : ℂ) - Zs i‖ ≤ ε) (h2 : ∀ i, ‖((z i).im : ℂ) * ((a i : ℂ) + (b i : ℂ) * Complex.I) - Us i‖ ≤ ε) :
    ((n : ℝ) + 1) / (2 * L) * ∑ j : Fin (n + 1) × Bool, ((cz z j.1).im * momW (((n : ℝ) + 1) / (2 * L)) z a b j) ^ 2 ≤
      1 / 2 * ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) + 1 / 2 * (L * nearC h M * ε) := by
  rw [packet_sum_momW hL]
  have k : ∑ i, L / ((n : ℝ) + 1) * (a i ^ 2 + b i ^ 2) ≤ ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2 + nearC h M * ε) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (kin_near hh (hZ i) (hU i) hε hε1 (h1 i) (h2 i)) (by positivity)
  rw [sum_err] at k
  linarith

theorem kin_bound {n : ℕ} {h L M : ℝ} (hh : 0 < h) (hL : 0 < L) {Zs Us : Fin (n + 1) → ℂ} (hZ : ∀ i, h ≤ (Zs i).im) (hU : ∀ i, ‖Us i‖ ≤ M) :
    1 / 2 * ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) ≤ L * (M ^ 2 / h ^ 2) := by
  have k : ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) ≤ ∑ _i : Fin (n + 1), L / ((n : ℝ) + 1) * (0 + M ^ 2 / h ^ 2) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
      rw [zero_add]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (hU i) 2) (by positivity) (pow_le_pow_left₀ hh.le (hZ i) 2)) (by positivity)
  rw [sum_err (fun _ => 0)] at k
  simp only [mul_zero, Finset.sum_const_zero, zero_add] at k
  have : 0 ≤ L * (M ^ 2 / h ^ 2) := by positivity
  linarith

/-- The bonds on the support of the packet: every configuration within `ρ₁/m` of a lattice near the wave. -/
theorem bond_ball {n : ℕ} {h L M ε C m ρ₁ : ℝ} (hh : 0 < h) (hL : 0 < L) (hm : m = (n : ℝ) + 1) (hm0 : 0 < m) {z x : Fin (n + 1) → ℍ} {Zs Us : Fin (n + 1) → ℂ} (hZ : ∀ i, h ≤ (Zs i).im) (hU : ∀ i, ‖Us i‖ ≤ M) (hε : 0 < ε)
    (hε1 : ε ≤ h / 3) (h1 : ∀ i, ‖(z i : ℂ) - Zs i‖ < ε / 4) (h2 : ∀ i, ‖(dens L n : ℂ) * ((z (finRotate (n + 1) i) : ℂ) - z i) - Us i‖ < ε / 4)
    (h3 : ∀ i, ‖(z (finRotate (n + 1) i) : ℂ) - z i‖ ≤ C / ((n : ℝ) + 1)) (hC : C / m ≤ ε / 4) (hρ : ρ₁ / m ≤ ε / 4) (hρL : 2 * ρ₁ / L ≤ ε / 4) (hx : ‖cz x - cz z‖ ≤ ρ₁ / m) (i : Fin (n + 1)) :
    (m / L) ^ 2 * gap i x ^ 2 ≤ ‖Us i‖ ^ 2 / (Zs i).im ^ 2 + nearC h M * ε := by
  have g0 : ∀ i, ‖(x i : ℂ) - z i‖ ≤ ρ₁ / m := fun i => (norm_le_pi_norm (cz x - cz z) i).trans hx
  refine bond_near hh (by positivity) (hZ i) (hU i) hε.le hε1 ?_ ?_ ?_
  · calc _ = ‖((x i : ℂ) - z i) + ((z i : ℂ) - Zs i)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [g0 i, h1 i])
  · have g1 := h3 i
    rw [← hm] at g1
    calc _ = ‖((x (finRotate (n + 1) i) : ℂ) - z (finRotate (n + 1) i)) + ((z (finRotate (n + 1) i) : ℂ) - z i) + ((z i : ℂ) - Zs i)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith [g0 (finRotate (n + 1) i), h1 i]))
  · have hdn : dens L n = m / L := by rw [dens, hm]
    have g1 : ‖(dens L n : ℂ) * ((z (finRotate (n + 1) i) : ℂ) - z i)‖ ≤ ‖Us i‖ + ε / 4 := by
      have := norm_le_norm_add_norm_sub' ((dens L n : ℂ) * ((z (finRotate (n + 1) i) : ℂ) - z i)) (Us i)
      linarith [h2 i]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [hdn]; positivity), hdn] at g1
    have g2 : ‖(x (finRotate (n + 1) i) : ℂ) - x i‖ ≤ ‖(z (finRotate (n + 1) i) : ℂ) - z i‖ + 2 * (ρ₁ / m) := by
      calc _ = ‖((x (finRotate (n + 1) i) : ℂ) - z (finRotate (n + 1) i)) + ((z (finRotate (n + 1) i) : ℂ) - z i) - ((x i : ℂ) - z i)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith [g0 (finRotate (n + 1) i), g0 i]))
    have g3 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ m / L by positivity)
    have g4 : m / L * (2 * (ρ₁ / m)) = 2 * ρ₁ / L := by field_simp
    rw [mul_add, g4] at g3
    linarith

/-! ## 2. The energy of the glued packet -/

/-- **The square of `F` in terms of those of `i g P` and of the rest.** -/
theorem size_split {N : ℕ} {F P : (Fin N → ℍ) → ℂ} (hF : Continuous F) (hP : Continuous P) (g : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    size F ≤ ENNReal.ofReal ((1 + θ) * g ^ 2) * size P + ENNReal.ofReal (1 + 1 / θ) * size fun z => F z - (g : ℂ) * Complex.I * P z := by
  have mP : Measurable fun z => ENNReal.ofReal (‖P z‖ ^ 2) := (hP.norm.pow 2).measurable.ennreal_ofReal
  have cR : Continuous fun z => F z - (g : ℂ) * Complex.I * P z := hF.sub (continuous_const.mul hP)
  have mR : Measurable fun z => ENNReal.ofReal (‖F z - (g : ℂ) * Complex.I * P z‖ ^ 2) := (cR.norm.pow 2).measurable.ennreal_ofReal
  rw [size, size, size, ← lintegral_const_mul _ mP, ← lintegral_const_mul _ mR, ← lintegral_add_left (mP.const_mul _)]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖F z‖ ≤ ‖F z - (g : ℂ) * Complex.I * P z‖ + |g| * ‖P z‖ := by
    have := norm_add_le (F z - (g : ℂ) * Complex.I * P z) ((g : ℂ) * Complex.I * P z)
    rwa [sub_add_cancel, norm_mul ((g : ℂ) * Complex.I), norm_mul (g : ℂ), Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((packet_add_sq_le hθ).trans (le_of_eq ?_))
  rw [mul_pow, sq_abs]; ring

section state

variable {n : ℕ} {r ħ : ℝ} {χ : (Fin (n + 1) → ℂ) → ℝ}

/-- **The energy of the glued packet is the classical energy**: at most `(1 + θ)` times the kinetic energy `k` of the classical lattice, plus the bond energy `v` on the support, plus `e₁`. -/
theorem start_energy_sharp {L t₀ C A₁ b₁ C₃ m R h₀ k v e₁ θ : ℝ} (hL : 0 < L) (hC : 1 ≤ C) (hA₁ : 1 ≤ A₁) (hb₁ : 0 ≤ b₁) (hm : m = (n : ℝ) + 1) (hm1 : 1 ≤ m) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1)
    (hχ : EinsteinLimit.Cut r (b₁ * m ^ 6) χ) (hr : 0 < r) (hr1 : r ≤ 1) (hrR : r ≤ R) (hRh : R < h₀) (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ (4 * C * m ^ 3)⁻¹ * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ h₀)
    {u u' : EinsteinLimit.Data (n + 1)} (hb : DataU (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ r R h₀ C₃ u u') (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j) (hθ : 0 < θ)
    (hk : m / (2 * L) * ∑ j : Fin (n + 1) × Bool, ((u.2.2.2.2 j.1).im * u.2.2.1 j) ^ 2 ≤ k) {G : Fin (n + 1) → ℝ} (hG0 : ∀ i, 0 ≤ G i)
    (hG : ∀ z : Fin (n + 1) → ℍ, ‖cz z - u.2.2.2.2‖ ≤ r → ∀ i, gap i z ^ 2 ≤ G i) (hv : m / (2 * L) * ∑ i, G i ≤ v)
    (hsmall : (1 + 1 / θ) * (32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2) * (ħ * m ^ 48) ≤ e₁) :
    ∃ q : QU n 1, embU n 1 q = pS ħ χ r u ∧ kap L ħ n * en (epl ħ t₀) q ≤ ((1 + θ) * k + e₁ + Real.exp (-2 * t₀) * v) * ‖pS ħ χ r u‖ ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hh : 0 < h₀ := by linarith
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
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 4 * Real.exp 1 ^ 2 * (K₂ * m ^ 9) ^ 2 * ħ * (2 * m) * (4 * C * m ^ 3) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨g, hg⟩ : ∃ g : Fin (n + 1) × Bool → ℝ, g = fun j => (u.2.2.2.2 j.1).im * u.2.2.1 j := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Fin (n + 1) × Bool → ℝ, X = fun j => (1 + θ) * g j ^ 2 + (1 + 1 / θ) * T := ⟨_, rfl⟩
  have hX0 : ∀ j, 0 ≤ X j := fun j => by rw [hX]; positivity
  -- one component of the gradient
  have g1 : ∀ i b, size (DD (dir b) i (pC ħ χ u)) ≤ ENNReal.ofReal (X (i, b) / ħ ^ 2 * Y) := fun i b => by
    have cD : Continuous (DD (dir b) i (pC ħ χ u)) := hU.c1.continuous_DD _ i
    have h1 := rel_size hh hχ hr (Nat.le_add_left 1 n) hħ hb.real hc hb.pos hb.high hrN hħr (a := 0) (K := K) le_rfl hK0
      (fun z => (ħ : ℂ) * DD (dir b) i (pC ħ χ u) z - ((g (i, b) : ℝ) : ℂ) * Complex.I * pC ħ χ u z) fun z => by
        have h2 := comp_pkF_sub_le hχ hr1 hħ hħ1 (show 0 ≤ A₁ * m ^ 3 by positivity) hb.q hb.p hb.M hs (i, b) z
        rw [hcard, ← hK] at h2
        rw [DD_pC hχ, hg]
        exact h2
    have h3 : size (fun z => (ħ : ℂ) * DD (dir b) i (pC ħ χ u) z) = ENNReal.ofReal (ħ ^ 2) * size (DD (dir b) i (pC ħ χ u)) := by
      have mD : Measurable fun z => ENNReal.ofReal (‖DD (dir b) i (pC ħ χ u) z‖ ^ 2) := (cD.norm.pow 2).measurable.ennreal_ofReal
      rw [size, size, ← lintegral_const_mul _ mD]
      refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonneg hħ.le, mul_pow]
    rw [show (size fun z => pkF ħ χ u (cz z)) = size (pC ħ χ u) from rfl, ← hYs, ← ENNReal.ofReal_mul (by positivity), e0, div_inv_eq_mul] at h1
    have h4 : 4 * Real.exp 1 * (0 : ℝ) ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1) * (4 * C * m ^ 3) ≤ T := by
      rw [hT]
      have k2 : K ^ 2 ≤ (K₂ * m ^ 9) ^ 2 := pow_le_pow_left₀ hK0 hKle 2
      have k3 : m + 1 ≤ 2 * m := by linarith
      rw [show 4 * Real.exp 1 * (0 : ℝ) ^ 2 = 0 by ring, zero_add]
      gcongr
    have h5 := h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 hY0))
    have h6 := (size_split (F := fun z => (ħ : ℂ) * DD (dir b) i (pC ħ χ u) z) (continuous_const.mul cD) hU.c1.continuous (g (i, b)) hθ).trans (add_le_add le_rfl (mul_le_mul_right h5 (ENNReal.ofReal (1 + 1 / θ))))
    rw [h3, ← hYs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at h6
    have h7 := mul_le_mul_right h6 (ENNReal.ofReal (ħ ^ 2)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at h7
    refine h7.trans (le_of_eq ?_)
    congr 1; rw [hX]; field_simp
  have g2 : ∀ i, ∑ b, ‖gradU i b (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 ≤ (X (i, true) + X (i, false)) * (Y / ħ ^ 2) := fun i => by
    have p : ∀ b, 0 ≤ X (i, b) / ħ ^ 2 * Y := fun b => by have := hX0 (i, b); positivity
    have e : (X (i, true) + X (i, false)) * (Y / ħ ^ 2) = X (i, true) / ħ ^ 2 * Y + X (i, false) / ħ ^ 2 * Y := by ring
    rw [e]
    refine grad_glue hdK hKc hU h0 i (add_nonneg (p _) (p _)) ?_
    rw [ENNReal.ofReal_add (p _) (p _)]
    exact add_le_add (g1 i true) (g1 i false)
  have g3 : ∀ i, ‖gapC n i (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 ≤ G i * Y := fun i => by
    have h1 := gap_glue hdK hKc hU h0 i (G := √(G i)) fun z hz => by
      rw [hKb] at hz
      have hz : dist (cz z) u.2.2.2.2 ≤ r := hz
      rw [dist_eq_norm] at hz
      exact Real.le_sqrt_of_sq_le (hG z hz i)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow, Real.sq_sqrt (hG0 i), ← hp, ← hY] at h2
  rw [← hY]
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Real.exp (-2 * t₀) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j : Fin (n + 1) × Bool, g j ^ 2 := ⟨_, rfl⟩
  have s1 : ∑ i, ∑ b, ‖gradU i b (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 ≤ ((1 + θ) * S + 2 * m * ((1 + 1 / θ) * T)) * (Y / ħ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => g2 i).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← sum_bool X, hX]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have s2 : ∑ i, ‖gapC n i (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 ≤ (∑ i, G i) * Y := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => g3 i
  have hke : epl ħ t₀ = W / ħ ^ 2 := by rw [hW]; rfl
  have hkk : kap L ħ n = ħ ^ 2 * (m / (2 * L)) := by rw [hm]; rfl
  have hk' : m / (2 * L) * S ≤ k := by rw [hS, hg]; exact hk
  rw [en, hke, hkk, ← hW]
  generalize ∑ i, ∑ b, ‖gradU i b (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 = S1 at s1 ⊢
  generalize ∑ i, ‖gapC n i (toQU 1 (gC hdK hKc hU h0))‖ ^ 2 = S2 at s2 ⊢
  generalize ∑ i, G i = SG at s2 hv
  have t1 : (1 + 1 / θ) * (32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2) * (ħ * m ^ 24) ≤ e₁ := by
    refine le_trans ?_ hsmall
    have : m ^ 24 ≤ m ^ 48 := pow_le_pow_right₀ hm1 (by norm_num)
    gcongr
  have t2 := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 1 + θ by positivity)
  have t3 := mul_le_mul_of_nonneg_left hv hW0
  calc ħ ^ 2 * (m / (2 * L)) * (S1 + W / ħ ^ 2 * S2) ≤ ħ ^ 2 * (m / (2 * L)) * (((1 + θ) * S + 2 * m * ((1 + 1 / θ) * T)) * (Y / ħ ^ 2) + W / ħ ^ 2 * (SG * Y)) := by gcongr
    _ = ((1 + θ) * (m / (2 * L) * S) + (1 + 1 / θ) * (32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2) * (ħ * m ^ 24) + W * (m / (2 * L) * SG)) * Y := by
        rw [hT]; generalize 1 + 1 / θ = q; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hY0

/-- **The energy of the unit state.** -/
theorem energy_unit {L ε E : ℝ} {y φ : HU n} (hφ : 0 < ‖φ‖) (hy : y = ((‖φ‖⁻¹ : ℝ) : ℂ) • φ) (h : ∃ q : QU n 1, embU n 1 q = φ ∧ kap L ħ n * en ε q ≤ E * ‖φ‖ ^ 2) :
    ∃ q : QU n 1, embU n 1 q = y ∧ kap L ħ n * en ε q ≤ E := by
  obtain ⟨q, h1, h2⟩ := h
  refine ⟨((‖φ‖⁻¹ : ℝ) : ℂ) • q, by rw [map_smul, h1, hy], ?_⟩
  have h6 : en ε (((‖φ‖⁻¹ : ℝ) : ℂ) • q) = (‖φ‖ ^ 2)⁻¹ * en ε q := by
    simp only [en, map_smul, norm_smul, mul_pow, ← Finset.mul_sum, Complex.norm_real, norm_inv, norm_norm, inv_pow]; ring
  rw [h6]
  calc _ = (‖φ‖ ^ 2)⁻¹ * (kap L ħ n * en ε q) := by ring
    _ ≤ (‖φ‖ ^ 2)⁻¹ * (E * ‖φ‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = E := by field_simp

end state

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.start_energy_sharp
#print axioms RH.GravityLaw.UnfoldedOnly.bond_ball
#print axioms RH.GravityLaw.UnfoldedOnly.kin_sum
