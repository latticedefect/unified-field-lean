import Vendor.Whole.Dec30.EinsteinLimit.VacDefs

/-!
# The energy of a packet is the classical energy of its centre

* `comp_pkF_sub_le`: `ħ` times a component of the gradient of the packet is `i y_j p_j` times the packet, up to `K‖ξ‖ |e^{i phs}|`: the classical momentum, exactly, and not only up to a constant as in `comp_pkF_le`.
* **`energy_packet_sharp`**, `energy_start_sharp`: for every `θ > 0` the energy of the packet is at most `(1 + θ)` times the classical kinetic energy, plus the greatest coupling on its support, plus a power of the number of points times `ħ`.
* `energy_normed`: the bound for the packet as a bound for the normed state.
* `packet_kin_sum`, `packet_bond_ball`: the two classical energies of a lattice near a wave are sums over the points of `|Z_t|²/(Im Z)²` and `|Z_θ|²/(Im Z)²`, up to `ε`; the bond is estimated by `d(z, w)² ≤ |z − w|²/(Im z · Im w)`, on the whole support of the
  packet at once.
* **`waveE_riemann`**: the sums over the points tend to `waveE`.

Used by name: `pk_first` (`Coord.lean`), `comp_some_eq`, `rel_linear`, `one_add_half_sq_le_cosh` (`EnergyStart.lean`), `DataBound` (`StepRate.lean`), `momW` (`Phase.lean`), `dens` (`ClassicalField.lean`), `tendsto_riemann` (`Diagonal.lean`), `energyN_smul` (`EnergyFollow.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace ComplexConjugate

variable {N : ℕ} {ħ : ℝ} {χ : (Fin N → ℂ) → ℝ} {r B c : ℝ}

/-! ## 1. The gradient of the packet -/

/-- **`ħ` times the gradient of the packet is `i` times the classical momentum times the packet**, up to a part that vanishes at the centre. -/
theorem comp_pkF_sub_le (hχ : Cut r B χ) (hr1 : r ≤ 1) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) {A : ℝ} (hA : 0 ≤ A) {u : Data N} (hq : ‖u.2.2.2.2‖ ≤ A) (hp : ∀ j, |u.2.2.1 j| ≤ A)
    (hM : ∀ j k, ‖u.2.2.2.1 j k‖ ≤ A) (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j) (j : Fin N × Bool) (z : Fin N → ℍ) :
    ‖(ħ : ℂ) * comp (pkF ħ χ u) (some j) z - (((u.2.2.2.2 j.1).im * u.2.2.1 j : ℝ) : ℂ) * Complex.I * pkF ħ χ u (cz z)‖ ≤ if ‖cz z - u.2.2.2.2‖ ≤ r then
      (0 + (A + (A + 1) * (((Fintype.card (Fin N × Bool) : ℕ) : ℝ) * A + B)) * ‖cz z - u.2.2.2.2‖) *
        ‖Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 (cz z - u.2.2.2.2))‖ else 0 := by
  obtain ⟨q, hqd⟩ : ∃ q, q = u.2.2.2.2 := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = cz z - q := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((Fintype.card (Fin N × Bool) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have hB := hχ.B_nonneg
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  obtain ⟨X, hX⟩ : ∃ X, X = Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 ξ) := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = ∑ k, u.2.2.2.1 j k * (crd k ξ : ℂ) := ⟨_, rfl⟩
  have e1 : comp (pkF ħ χ u) (some j) z = ((z j.1).im : ℂ) * (((fderiv ℝ χ ξ (bv j) : ℝ) + (χ ξ : ℂ) * (Complex.I * (((u.2.2.1 j : ℂ) + s) / (ħ : ℂ)))) * X) := by
    rw [comp_some_eq ((contDiff_pkF ħ hχ.smooth u).of_le (by norm_num)) j z, hX, hsd]
    have := pk_first ħ u.1 u.2.1 u.2.2.1 hs hχ.smooth j ξ
    rw [mom] at this
    rw [← this, show pkF ħ χ u = fun ζ => pk ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 χ (ζ - q) from by rw [hqd]; rfl, fderiv_shift, hξ]
  have e2 : pkF ħ χ u (cz z) = (χ ξ : ℂ) * X := by rw [hX, hξ, hqd]; rfl
  rw [e1, e2, ← hqd, ← hξ, ← hX, ← hn]
  have e3 : (ħ : ℂ) * (((z j.1).im : ℂ) * (((fderiv ℝ χ ξ (bv j) : ℝ) + (χ ξ : ℂ) * (Complex.I * (((u.2.2.1 j : ℂ) + s) / (ħ : ℂ)))) * X)) -
      (((q j.1).im * u.2.2.1 j : ℝ) : ℂ) * Complex.I * ((χ ξ : ℂ) * X) =
      (((z j.1).im : ℂ) * (ħ : ℂ) * (fderiv ℝ χ ξ (bv j) : ℝ) + (χ ξ : ℂ) * (Complex.I * ((((z j.1).im - (q j.1).im : ℝ) : ℂ) * (u.2.2.1 j : ℂ) + ((z j.1).im : ℂ) * s))) * X := by
    push_cast; field_simp; ring
  rw [e3, norm_mul]
  by_cases hur : ‖ξ‖ ≤ r
  swap
  · have hur' := not_le.1 hur
    rw [if_neg hur, hχ.d1_zero ξ hur', hχ.zero ξ hur'.le]; simp
  rw [if_pos hur]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  obtain ⟨v, hv⟩ : ∃ v, v = ‖ξ‖ := ⟨_, rfl⟩
  rw [← hv] at hur ⊢
  have hv0 : 0 ≤ v := by rw [hv]; exact norm_nonneg _
  have hv1 : v ≤ 1 := hur.trans hr1
  have hbv : ‖bv j‖ ≤ 1 := by rw [bv, Pi.norm_single]; split_ifs <;> simp
  have b1 : ‖((fderiv ℝ χ ξ (bv j) : ℝ) : ℂ)‖ ≤ B * v := by
    rw [Complex.norm_real]
    refine ((fderiv ℝ χ ξ).le_opNorm _).trans ((mul_le_mul (hχ.d1 ξ) hbv (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_one, ← hv]
    have : v ^ 3 ≤ v := by nlinarith [mul_nonneg hv0 (show 0 ≤ 1 - v by linarith), mul_nonneg (mul_nonneg hv0 hv0) (show 0 ≤ 1 - v by linarith)]
    exact mul_le_mul_of_nonneg_left this hB
  have b2 : ‖s‖ ≤ n * A * v := by
    rw [hsd]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (?_ : _ ≤ A * v)).trans (le_of_eq ?_))
    · rw [norm_mul, Complex.norm_real, hv]
      exact mul_le_mul (hM j k) (abs_crd_le k ξ) (norm_nonneg _) hA
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, mul_assoc]
  have b3 : ‖((χ ξ : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (hχ.nonneg ξ)]; exact hχ.le_one ξ
  have b4 : |(z j.1).im - (q j.1).im| ≤ v := by
    have a := (Complex.abs_im_le_norm (ξ j.1)).trans (norm_le_pi_norm ξ j.1)
    have e : (ξ j.1).im = (z j.1).im - (q j.1).im := by rw [hξ]; simp [cz]
    rwa [e, ← hv] at a
  have b6 : (q j.1).im ≤ A := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ((norm_le_pi_norm q j.1).trans (by rw [hqd]; exact hq))
  have hy0 := (z j.1).im_pos.le
  have b5 : (z j.1).im ≤ A + 1 := by linarith [(abs_le.1 b4).2]
  have t1 : ‖((z j.1).im : ℂ) * (ħ : ℂ) * (fderiv ℝ χ ξ (bv j) : ℝ)‖ ≤ (A + 1) * (B * v) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real ħ, Real.norm_of_nonneg hy0, Real.norm_of_nonneg hħ.le]
    calc _ ≤ (A + 1) * 1 * (B * v) := by gcongr
      _ = _ := by ring
  have t2 : ‖(((z j.1).im - (q j.1).im : ℝ) : ℂ) * (u.2.2.1 j : ℂ) + ((z j.1).im : ℂ) * s‖ ≤ v * A + (A + 1) * (n * A * v) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul b4 (hp j) (abs_nonneg _) hv0
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0]
      exact mul_le_mul b5 b2 (norm_nonneg _) (by linarith)
  calc _ ≤ (A + 1) * (B * v) + 1 * (v * A + (A + 1) * (n * A * v)) := by
        refine (norm_add_le _ _).trans (add_le_add t1 ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        exact mul_le_mul b3 t2 (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- The coupling in the packet is at most its greatest value on the ball. -/
theorem meanV_pkS_le_of (hχ : Cut r B χ) {u : Data N} {κ : ℝ} (hκ : ∀ z : Fin N → ℍ, ‖cz z - u.2.2.2.2‖ ≤ r → coupling z ≤ κ) : meanV (pkS ħ hχ u) ≤ κ * ‖pkS ħ hχ u‖ ^ 2 := by
  have hint : Integrable (fun z => ‖pkS ħ hχ u z‖ ^ 2) (muN N) := by
    have := (Lp.memLp (pkS ħ hχ u)).integrable_norm_pow (p := 2) two_ne_zero
    simpa using this
  rw [meanV, ← integral_norm_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (ManyPoints.coupling_nonneg N z) (by positivity)) (hint.const_mul _) ?_
  filter_upwards [(memLp_pkF ħ hχ u).coeFn_toLp] with z hz
  by_cases hb : cz z ∈ Metric.closedBall u.2.2.2.2 r
  · rw [Metric.mem_closedBall, dist_eq_norm] at hb
    exact mul_le_mul_of_nonneg_right (hκ z hb) (by positivity)
  · have : pkS ħ hχ u z = 0 := by rw [show pkS ħ hχ u z = pkF ħ χ u (cz z) from hz, pkF_zero ħ hχ u hb]
    simp only [this, norm_zero]; simp

/-! ## 2. The energy of the packet -/

theorem packet_add_sq_le {x y θ : ℝ} (hθ : 0 < θ) : (x + y) ^ 2 ≤ (1 + θ) * y ^ 2 + (1 + 1 / θ) * x ^ 2 := by
  have h : (1 + θ) * y ^ 2 + (1 + 1 / θ) * x ^ 2 - (x + y) ^ 2 = (θ * y - x) ^ 2 / θ := by field_simp; ring
  have : 0 ≤ (θ * y - x) ^ 2 / θ := by positivity
  linarith

/-- **The energy of the packet is the classical energy**, up to a factor `1 + θ` for the momenta, the variation of the coupling on the support, and a power of the data times `ħ`. -/
theorem energy_packet_sharp (hχ : Cut r B χ) (hr : 0 < r) (hN : 1 ≤ N) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) {A : ℝ} (hA : 0 ≤ A) {u : Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hin : Metric.closedBall u.2.2.2.2 r ⊆ tc N)
    (hħr : 8 * Real.exp 1 * ((N : ℝ) + 1) * ħ ≤ c * r ^ 2) (hrN : 8 * N * r ≤ 1) (hq : ‖u.2.2.2.2‖ ≤ A) (hp : ∀ j, |u.2.2.1 j| ≤ A) (hM : ∀ j k, ‖u.2.2.2.1 j k‖ ≤ A)
    (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j) {κ : ℝ} (hκ : ∀ z : Fin N → ℍ, ‖cz z - u.2.2.2.2‖ ≤ r → coupling z ≤ κ) {ε : ℝ} (hε : 0 ≤ ε) {θ : ℝ} (hθ : 0 < θ) :
    ħ ^ 2 * energyN N ε (toQ ⟨pkF ħ χ u, core_pkF ħ hχ u hin⟩) ≤
      ((1 + θ) * ∑ j, ((u.2.2.2.2 j.1).im * u.2.2.1 j) ^ 2 + (1 + 1 / θ) * (((Fintype.card (Fin N × Bool) : ℕ) : ℝ) *
        (4 * Real.exp 1 ^ 2 * (A + (A + 1) * (((Fintype.card (Fin N × Bool) : ℕ) : ℝ) * A + B)) ^ 2 * ħ * ((N : ℝ) + 1) / c)) + ħ ^ 2 * ε * κ) * ‖pkS ħ hχ u‖ ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr1 : r ≤ 1 := by nlinarith
  have hB := hχ.B_nonneg
  obtain ⟨F, hF⟩ : ∃ F : Core N, F = ⟨pkF ħ χ u, core_pkF ħ hχ u hin⟩ := ⟨_, rfl⟩
  have hF1 : F.1 = pkF ħ χ u := by rw [hF]
  have hF2 : cv none F = pkS ħ hχ u := by rw [hF]; exact (pkS_eq ħ hχ u hin).symm
  rw [← hF]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A + (A + 1) * (((Fintype.card (Fin N × Bool) : ℕ) : ℝ) * A + B) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * ((N : ℝ) + 1) / c := ⟨_, rfl⟩
  rw [← hK, ← hD]
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = pkS ħ hχ u := ⟨_, rfl⟩
  have k1 : ∀ j, ħ ^ 2 * ‖cv (some j) F‖ ^ 2 ≤ ((1 + θ) * ((u.2.2.2.2 j.1).im * u.2.2.1 j) ^ 2 + (1 + 1 / θ) * D) * ‖φ‖ ^ 2 := fun j => by
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (u.2.2.2.2 j.1).im * u.2.2.1 j := ⟨_, rfl⟩
    have h1 := rel_linear hχ hr hN hħ hS hc hpos hin hħr hrN (a := 0) (K := K) le_rfl hK0 ((ħ : ℂ) • cv (some j) F - ((g : ℂ) * Complex.I) • φ) (by
        filter_upwards [Lp.coeFn_sub ((ħ : ℂ) • cv (some j) F) (((g : ℂ) * Complex.I) • φ), Lp.coeFn_smul (ħ : ℂ) (cv (some j) F), Lp.coeFn_smul ((g : ℂ) * Complex.I) φ, cv_ae (some j) F,
          (memLp_pkF ħ hχ u).coeFn_toLp] with z a1 a2 a3 a4 a5
        have a6 : φ z = pkF ħ χ u (cz z) := by rw [hφ]; exact a5
        rw [a1, Pi.sub_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, a4, a6, smul_eq_mul, smul_eq_mul, hF1, hK, hg]
        exact comp_pkF_sub_le hχ hr1 hħ hħ1 hA hq hp hM hs j z)
    rw [← hφ, show 4 * Real.exp 1 * (0 : ℝ) ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * ((N : ℝ) + 1) / c = D by rw [hD]; ring] at h1
    obtain ⟨R, hR⟩ : ∃ R, R = (ħ : ℂ) • cv (some j) F - ((g : ℂ) * Complex.I) • φ := ⟨_, rfl⟩
    rw [← hR] at h1
    have h2 : ħ * ‖cv (some j) F‖ ≤ ‖R‖ + |g| * ‖φ‖ := by
      have e : (ħ : ℂ) • cv (some j) F = R + ((g : ℂ) * Complex.I) • φ := by rw [hR]; abel
      have e' : ‖(ħ : ℂ) • cv (some j) F‖ = ħ * ‖cv (some j) F‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hħ.le]
      rw [← e', e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc ħ ^ 2 * ‖cv (some j) F‖ ^ 2 = (ħ * ‖cv (some j) F‖) ^ 2 := by ring
      _ ≤ (‖R‖ + |g| * ‖φ‖) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ (1 + θ) * (|g| * ‖φ‖) ^ 2 + (1 + 1 / θ) * ‖R‖ ^ 2 := packet_add_sq_le hθ
      _ ≤ (1 + θ) * (|g| * ‖φ‖) ^ 2 + (1 + 1 / θ) * (D * ‖φ‖ ^ 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = _ := by rw [← hg, mul_pow, sq_abs]; ring
  have k2 := meanV_pkS_le_of (ħ := ħ) hχ hκ
  have e : energyN N ε (toQ F) = ∑ j, ‖cv (some j) F‖ ^ 2 + ε * meanV φ := by
    rw [sum_bool, hφ, ← hF2]; rfl
  rw [← hφ] at k2 ⊢
  rw [e, mul_add, Finset.mul_sum]
  calc _ ≤ ∑ j, ((1 + θ) * ((u.2.2.2.2 j.1).im * u.2.2.1 j) ^ 2 + (1 + 1 / θ) * D) * ‖φ‖ ^ 2 + ħ ^ 2 * ε * (κ * ‖φ‖ ^ 2) := by
        refine add_le_add (Finset.sum_le_sum fun j _ => k1 j) ?_
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left k2 (by positivity)
    _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **The energy of the packet at the start**, in the units of the classical lattice: at most `(1 + θ)` times the kinetic energy `k` of the classical lattice, plus the bond energy `v`, plus `e₁`. -/
theorem energy_start_sharp {n : ℕ} {L t₀ C A₁ b₁ C₃ m : ℝ} {χ : (Fin (n + 1) → ℂ) → ℝ} (hL : 0 < L) (hC : 1 ≤ C) (hA₁ : 1 ≤ A₁) (hb₁ : 0 ≤ b₁) (hm : m = (n : ℝ) + 1) (hm1 : 1 ≤ m) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1)
    (hχ : Cut r (b₁ * m ^ 6) χ) (hr : 0 < r) (hħr : 8 * Real.exp 1 * (((n + 1 : ℕ) : ℝ) + 1) * ħ ≤ (4 * C * m ^ 3)⁻¹ * r ^ 2) (hrN : 8 * ((n + 1 : ℕ) : ℝ) * r ≤ 1)
    {u u' : Data (n + 1)} (hb : DataBound (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ r C₃ u u') (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j) {k v e₁ θ : ℝ} (hθ : 0 < θ)
    (hk : ((n : ℝ) + 1) / (2 * L) * ∑ j : Fin (n + 1) × Bool, ((u.2.2.2.2 j.1).im * u.2.2.1 j) ^ 2 ≤ k)
    (hv : ∀ z : Fin (n + 1) → ℍ, ‖cz z - u.2.2.2.2‖ ≤ r → ((n : ℝ) + 1) / (2 * L) * coupling z ≤ v)
    (hsmall : (1 + 1 / θ) * (32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2) * (ħ * m ^ 48) ≤ e₁) :
    ((n : ℝ) + 1) / (2 * L) * (ħ ^ 2 * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) (toQ ⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩)) ≤
      ((1 + θ) * k + e₁ + Real.exp (-2 * t₀) * v) * ‖cv none (⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩ : Core (n + 1))‖ ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hcard : ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) = 2 * m := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; rw [hm]; ring
  rw [← hm] at hk hv ⊢
  have hc₀ : 0 < m / (2 * L) := by positivity
  have hκ : ∀ z : Fin (n + 1) → ℍ, ‖cz z - u.2.2.2.2‖ ≤ r → coupling z ≤ v / (m / (2 * L)) := fun z hz => by rw [le_div_iff₀ hc₀, mul_comm]; exact hv z hz
  have h := energy_packet_sharp hχ hr (Nat.le_add_left 1 n) hħ hħ1 (show 0 ≤ A₁ * m ^ 3 by positivity) hb.real (by positivity) hb.pos hb.inside hħr hrN hb.q hb.p hb.M hs hκ
    (ε := Real.exp (-2 * t₀) / ħ ^ 2) (by positivity) hθ
  rw [show cv none (⟨pkF ħ χ u, core_pkF ħ hχ u hb.inside⟩ : Core (n + 1)) = pkS ħ hχ u from rfl]
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Real.exp (-2 * t₀) := ⟨_, rfl⟩
  have hw : ħ ^ 2 * (Real.exp (-2 * t₀) / ħ ^ 2) = W := by rw [hW]; field_simp
  rw [hcard, e0, hw] at h
  rw [← hW] at h ⊢
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ‖pkS ħ hχ u‖ ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY] at h ⊢
  refine (mul_le_mul_of_nonneg_left h hc₀.le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hY0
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
  rw [← hK]
  have hθ' : 0 ≤ 1 + 1 / θ := by positivity
  have s1 : m / (2 * L) * (2 * m * (4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1) / (4 * C * m ^ 3)⁻¹)) ≤ 32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2 * (ħ * m ^ 48) := by
    rw [div_inv_eq_mul]
    have k2 : K ^ 2 ≤ (K₂ * m ^ 9) ^ 2 := pow_le_pow_left₀ hK0 hKle 2
    have k3 : m + 1 ≤ 2 * m := by linarith
    have k4 : m ^ 24 ≤ m ^ 48 := pow_le_pow_right₀ hm1 (by norm_num)
    calc _ ≤ m / (2 * L) * (2 * m * (4 * Real.exp 1 ^ 2 * (K₂ * m ^ 9) ^ 2 * ħ * (2 * m) * (4 * C * m ^ 3))) := by gcongr
      _ = 32 * Real.exp 1 ^ 2 * C / L * K₂ ^ 2 * (ħ * m ^ 24) := by field_simp; ring
      _ ≤ _ := by gcongr
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j : Fin (n + 1) × Bool, ((u.2.2.2.2 j.1).im * u.2.2.1 j) ^ 2 := ⟨_, rfl⟩
  rw [← hS] at hk ⊢
  have s2 := mul_le_mul_of_nonneg_left s1 hθ'
  have s3 := mul_le_mul_of_nonneg_left hk (show 0 ≤ 1 + θ by positivity)
  have s4 : m / (2 * L) * (W * (v / (m / (2 * L)))) = W * v := by field_simp
  calc _ = (1 + θ) * (m / (2 * L) * S) + (1 + 1 / θ) * (m / (2 * L) * (2 * m * (4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (m + 1) / (4 * C * m ^ 3)⁻¹))) + m / (2 * L) * (W * (v / (m / (2 * L)))) := by ring
    _ ≤ (1 + θ) * k + e₁ + W * v := by rw [s4]; linarith
    _ = _ := by ring

/-- The energy of the normed packet. -/
theorem energy_normed {n : ℕ} {L t₀ E : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {y : HN (n + 1)} {F : Core (n + 1)} (hF : 0 < ‖cv none F‖) (hy : y = ((‖cv none F‖⁻¹ : ℝ) : ℂ) • cv none F)
    (hE : ((n : ℝ) + 1) / (2 * L) * (ħ ^ 2 * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) (toQ F)) ≤ E * ‖cv none F‖ ^ 2) :
    ∃ q : QN (n + 1), embN (n + 1) q = y ∧ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t₀ * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t₀) q ≤ E := by
  refine ⟨((‖cv none F‖⁻¹ : ℝ) : ℂ) • toQ F, by rw [map_smul, hy]; rfl, ?_⟩
  have hε : eps (gRen (fun _ _ => 1) ħ) n t₀ = Real.exp (-2 * t₀) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hρ : rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t₀ = ħ * (((n : ℝ) + 1) / (2 * L)) := by rw [gRen_rate n (by simpa using hħ) hL]; ring
  have hF2 : 0 < ‖cv none F‖ ^ 2 := by positivity
  rw [hε, hρ, energyN_smul, Complex.norm_real, norm_inv, norm_norm, inv_pow]
  calc _ = (‖cv none F‖ ^ 2)⁻¹ * (((n : ℝ) + 1) / (2 * L) * (ħ ^ 2 * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) (toQ F))) := by ring
    _ ≤ (‖cv none F‖ ^ 2)⁻¹ * (E * ‖cv none F‖ ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = E := by field_simp

/-! ## 3. The classical energies, one point at a time -/

theorem packet_frac_near {b M y ε s y₁ y₂ : ℝ} (hb : 0 ≤ b) (hbM : b ≤ M) (hy : 3 / 4 ≤ y) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hs : 0 ≤ s) (hsb : s ≤ b + ε) (h1 : y - ε ≤ y₁) (h2 : y - ε ≤ y₂) :
    s ^ 2 / (y₁ * y₂) ≤ b ^ 2 / y ^ 2 + (2 + 6 * M) ^ 2 * ε := by
  have hy0 : 0 < y := by linarith
  have hd : 1 / 2 ≤ y - ε := by linarith
  have hd0 : 0 < y - ε := by linarith
  have k1 : s ^ 2 / (y₁ * y₂) ≤ (b + ε) ^ 2 / ((y - ε) * (y - ε)) := div_le_div₀ (by positivity) (pow_le_pow_left₀ hs hsb 2) (by positivity) (mul_le_mul h1 h2 hd0.le (hd0.le.trans h1))
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (b + ε) / (y - ε) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = b / y := ⟨_, rfl⟩
  have e1 : (b + ε) ^ 2 / ((y - ε) * (y - ε)) = p ^ 2 := by rw [hp, div_pow]; ring
  have e2 : b ^ 2 / y ^ 2 = w ^ 2 := by rw [hw, div_pow]
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hwM : w ≤ 2 * M := by rw [hw, div_le_iff₀ hy0]; nlinarith
  have k2 : p ≤ w + (2 + 4 * M) * ε := by
    rw [hp, div_le_iff₀ hd0]
    have e3 : b = w * y := by rw [hw]; field_simp
    have a1 : w * ε ≤ 2 * M * ε := mul_le_mul_of_nonneg_right hwM hε
    have a2 : (2 + 4 * M) * ε * (1 / 2) ≤ (2 + 4 * M) * ε * (y - ε) := mul_le_mul_of_nonneg_left hd (by have : 0 ≤ M := hb.trans hbM; positivity)
    calc b + ε = w * y + ε := by rw [← e3]
      _ ≤ _ := by linarith
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hM : 0 ≤ M := hb.trans hbM
  have k3 := pow_le_pow_left₀ hp0 k2 2
  rw [e1] at k1
  rw [e2]
  have a3 : w * ((2 + 4 * M) * ε) ≤ 2 * M * ((2 + 4 * M) * ε) := mul_le_mul_of_nonneg_right hwM (by positivity)
  have a4 : (2 + 4 * M) ^ 2 * (ε * ε) ≤ (2 + 4 * M) ^ 2 * (1 * ε) := by gcongr; linarith
  have a5 : 0 ≤ (4 * M + 12 * M ^ 2) * ε := by positivity
  nlinarith

/-- The velocity of a point near that of the wave. -/
theorem packet_kin_near {z : ℍ} {a b M ε : ℝ} {Z U : ℂ} (hZ : 3 / 4 ≤ Z.im) (hUM : ‖U‖ ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (h1 : ‖(z : ℂ) - Z‖ ≤ ε) (h2 : ‖(z.im : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) - U‖ ≤ ε) :
    a ^ 2 + b ^ 2 ≤ ‖U‖ ^ 2 / Z.im ^ 2 + (2 + 6 * M) ^ 2 * ε := by
  have hy := z.im_pos
  have k1 : Z.im - ε ≤ z.im := by
    have := (abs_le.1 ((Complex.abs_im_le_norm _).trans h1)).1
    rw [Complex.sub_im, coe_im] at this; linarith
  have k2 : ‖(z.im : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ ‖U‖ + ε := by
    have := norm_le_norm_add_norm_sub' ((z.im : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)) U
    linarith
  have k3 := packet_frac_near (norm_nonneg U) hUM hZ hε hε1 (norm_nonneg _) k2 k1 k1
  refine le_trans (le_of_eq ?_) k3
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.sq_norm, Complex.normSq_apply]
  simp
  field_simp

/-- The square of the distance is at most `|z − w|²/(Im z · Im w)`. -/
theorem packet_dist_sq_le (z w : ℍ) : dist z w ^ 2 ≤ ‖(w : ℂ) - z‖ ^ 2 / (z.im * w.im) := by
  have h1 := one_add_half_sq_le_cosh (dist_nonneg (x := z) (y := w))
  rw [cosh_dist, dist_comm (z : ℂ) w, dist_eq_norm] at h1
  have e : ‖(w : ℂ) - z‖ ^ 2 / (2 * z.im * w.im) = ‖(w : ℂ) - z‖ ^ 2 / (z.im * w.im) / 2 := by rw [div_div]; congr 1; ring
  rw [e] at h1
  linarith

/-- A bond near that of the wave: `ν` is the number of points per length. -/
theorem packet_bond_near {x y : ℍ} {ν M ε : ℝ} {Z U : ℂ} (hν : 0 < ν) (hZ : 3 / 4 ≤ Z.im) (hUM : ‖U‖ ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (h1 : ‖(x : ℂ) - Z‖ ≤ ε) (h2 : ‖(y : ℂ) - Z‖ ≤ ε)
    (h3 : ν * ‖(y : ℂ) - x‖ ≤ ‖U‖ + ε) : ν ^ 2 * dist x y ^ 2 ≤ ‖U‖ ^ 2 / Z.im ^ 2 + (2 + 6 * M) ^ 2 * ε := by
  have k : ∀ w : ℍ, ‖(w : ℂ) - Z‖ ≤ ε → Z.im - ε ≤ w.im := fun w h => by
    have := (abs_le.1 ((Complex.abs_im_le_norm _).trans h)).1
    rw [Complex.sub_im, coe_im] at this; linarith
  refine le_trans ?_ (packet_frac_near (norm_nonneg U) hUM hZ hε hε1 (by positivity) h3 (k x h1) (k y h2))
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (packet_dist_sq_le x y) (by positivity)

/-- The sum of the squares of the momenta. -/
theorem packet_sum_momW {n : ℕ} {L : ℝ} (hL : 0 < L) (z : Fin (n + 1) → ℍ) (a b : Fin (n + 1) → ℝ) :
    ((n : ℝ) + 1) / (2 * L) * ∑ j : Fin (n + 1) × Bool, ((cz z j.1).im * momW (((n : ℝ) + 1) / (2 * L)) z a b j) ^ 2 = 1 / 2 * ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (a i ^ 2 + b i ^ 2) := by
  rw [sum_bool, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy := (z i).im_pos
  simp only [momW, if_true, Bool.false_eq_true, if_false, show (cz z i).im = (z i).im from rfl]
  field_simp

/-- The kinetic energy of a lattice near the wave. -/
theorem packet_kin_sum {n : ℕ} {L M ε : ℝ} (hL : 0 < L) {z : Fin (n + 1) → ℍ} {a b : Fin (n + 1) → ℝ} {Zs Us : Fin (n + 1) → ℂ} (hZ : ∀ i, 3 / 4 ≤ (Zs i).im) (hU : ∀ i, ‖Us i‖ ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (h1 : ∀ i, ‖(z i : ℂ) - Zs i‖ ≤ ε) (h2 : ∀ i, ‖((z i).im : ℂ) * ((a i : ℂ) + (b i : ℂ) * Complex.I) - Us i‖ ≤ ε) :
    ((n : ℝ) + 1) / (2 * L) * ∑ j : Fin (n + 1) × Bool, ((cz z j.1).im * momW (((n : ℝ) + 1) / (2 * L)) z a b j) ^ 2 ≤
      1 / 2 * ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) + 1 / 2 * L * ((2 + 6 * M) ^ 2 * ε) := by
  rw [packet_sum_momW hL]
  have h : ∑ i, L / ((n : ℝ) + 1) * (a i ^ 2 + b i ^ 2) ≤ ∑ i, (L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) + L / ((n : ℝ) + 1) * ((2 + 6 * M) ^ 2 * ε)) :=
    Finset.sum_le_sum fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (packet_kin_near (hZ i) (hU i) hε hε1 (h1 i) (h2 i)) (by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have e : ((n + 1 : ℕ) : ℝ) * (L / ((n : ℝ) + 1) * ((2 + 6 * M) ^ 2 * ε)) = L * ((2 + 6 * M) ^ 2 * ε) := by push_cast; field_simp
  rw [e] at h
  linarith

/-- The bond energy of every configuration near a lattice near the wave. -/
theorem packet_bond_sum {n : ℕ} {L M ε : ℝ} (hL : 0 < L) {x : Fin (n + 1) → ℍ} {Zs Us : Fin (n + 1) → ℂ} (hZ : ∀ i, 3 / 4 ≤ (Zs i).im) (hU : ∀ i, ‖Us i‖ ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (h1 : ∀ i, ‖(x i : ℂ) - Zs i‖ ≤ ε) (h2 : ∀ i, ‖(x (finRotate (n + 1) i) : ℂ) - Zs i‖ ≤ ε) (h3 : ∀ i, ((n : ℝ) + 1) / L * ‖(x (finRotate (n + 1) i) : ℂ) - x i‖ ≤ ‖Us i‖ + ε) :
    ((n : ℝ) + 1) / (2 * L) * coupling x ≤ 1 / 2 * ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) + 1 / 2 * L * ((2 + 6 * M) ^ 2 * ε) := by
  have e0 : ((n : ℝ) + 1) / (2 * L) * coupling x = 1 / 2 * ∑ i, L / ((n : ℝ) + 1) * ((((n : ℝ) + 1) / L) ^ 2 * dist (x i) (x (finRotate (n + 1) i)) ^ 2) := by
    rw [coupling, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ManyPoints.gap]; field_simp
  rw [e0]
  have h : ∑ i, L / ((n : ℝ) + 1) * ((((n : ℝ) + 1) / L) ^ 2 * dist (x i) (x (finRotate (n + 1) i)) ^ 2) ≤
      ∑ i, (L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) + L / ((n : ℝ) + 1) * ((2 + 6 * M) ^ 2 * ε)) :=
    Finset.sum_le_sum fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (packet_bond_near (by positivity) (hZ i) (hU i) hε hε1 (h1 i) (h2 i) (h3 i)) (by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have e : ((n + 1 : ℕ) : ℝ) * (L / ((n : ℝ) + 1) * ((2 + 6 * M) ^ 2 * ε)) = L * ((2 + 6 * M) ^ 2 * ε) := by push_cast; field_simp
  rw [e] at h
  linarith

/-- The bond energy on the support of the packet: every configuration within `ρ₁/m` of a lattice near the wave. -/
theorem packet_bond_ball {n : ℕ} {L M ε C m ρ₁ : ℝ} (hL : 0 < L) (hm : m = (n : ℝ) + 1) (hm0 : 0 < m) {z x : Fin (n + 1) → ℍ} {Zs Us : Fin (n + 1) → ℂ} (hZ : ∀ i, 3 / 4 ≤ (Zs i).im) (hU : ∀ i, ‖Us i‖ ≤ M) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 4) (h1 : ∀ i, ‖(z i : ℂ) - Zs i‖ < ε / 4) (h2 : ∀ i, ‖(dens L n : ℂ) * ((z (finRotate (n + 1) i) : ℂ) - z i) - Us i‖ < ε / 4)
    (h3 : ∀ i, ‖(z (finRotate (n + 1) i) : ℂ) - z i‖ ≤ C / ((n : ℝ) + 1)) (hC : C / m ≤ ε / 4) (hρ : ρ₁ / m ≤ ε / 4) (hρL : 2 * ρ₁ / L ≤ ε / 4) (hx : ‖cz x - cz z‖ ≤ ρ₁ / m) :
    ((n : ℝ) + 1) / (2 * L) * coupling x ≤ 1 / 2 * ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) + 1 / 2 * L * ((2 + 6 * M) ^ 2 * ε) := by
  have g0 : ∀ i, ‖(x i : ℂ) - z i‖ ≤ ρ₁ / m := fun i => (norm_le_pi_norm (cz x - cz z) i).trans hx
  refine packet_bond_sum hL hZ hU hε.le hε1 (fun i => ?_) (fun i => ?_) (fun i => ?_)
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
    rw [← hm]
    linarith

/-- The kinetic energy of the wave at the points is bounded. -/
theorem packet_kin_bound {n : ℕ} {L M : ℝ} (hL : 0 < L) {Zs Us : Fin (n + 1) → ℂ} (hZ : ∀ i, 3 / 4 ≤ (Zs i).im) (hU : ∀ i, ‖Us i‖ ≤ M) :
    1 / 2 * ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) ≤ L * M ^ 2 := by
  have h1 : ∑ i, L / ((n : ℝ) + 1) * (‖Us i‖ ^ 2 / (Zs i).im ^ 2) ≤ ∑ _i : Fin (n + 1), L / ((n : ℝ) + 1) * (2 * M ^ 2) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
      have h2 : (1 : ℝ) / 2 ≤ (Zs i).im ^ 2 := by nlinarith [hZ i]
      rw [div_le_iff₀ (by linarith)]
      have h3 : ‖Us i‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hU i) 2
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * M ^ 2 by positivity)
      linarith) (by positivity)
  have h2 : ∑ _i : Fin (n + 1), L / ((n : ℝ) + 1) * (2 * M ^ 2) = 2 * (L * M ^ 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  linarith

theorem packet_pair_self (w v : ℂ) : pair w v v = ‖v‖ ^ 2 / w.im ^ 2 := by
  rw [pair, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **The sums of the classical energies over the points tend to the energy of the wave.** -/
theorem waveE_riemann {L T0 t : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) (ht : T0 < t) {e : ℝ} (he : 0 < e) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    1 / 2 * ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (‖dt Z (t, i * (L / (n + 1)))‖ ^ 2 / (Z (t, i * (L / (n + 1)))).im ^ 2) +
      Real.exp (-2 * t) * (1 / 2 * ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (‖dθ Z (t, i * (L / (n + 1)))‖ ^ 2 / (Z (t, i * (L / (n + 1)))).im ^ 2)) ≤ waveE L Z t + e := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun θ => pair (Z (t, θ)) (dt Z (t, θ)) (dt Z (t, θ)) + Real.exp (-2 * t) * pair (Z (t, θ)) (dθ Z (t, θ)) (dθ Z (t, θ)) := ⟨_, rfl⟩
  have hl : Continuous fun θ : ℝ => (t, θ) := by fun_prop
  have cZ : Continuous fun θ => Z (t, θ) := continuous_iff_continuousAt.2 fun θ => (hZ.smooth (t, θ) ht).continuousAt.comp (f := fun θ : ℝ => (t, θ)) hl.continuousAt
  have cT : Continuous fun θ => dt Z (t, θ) := continuous_iff_continuousAt.2 fun θ => (hZ.smooth_t (r := (t, θ)) ht).continuousAt.comp (f := fun θ : ℝ => (t, θ)) hl.continuousAt
  have cΘ : Continuous fun θ => dθ Z (t, θ) := continuous_iff_continuousAt.2 fun θ => (hZ.smooth_θ (r := (t, θ)) ht).continuousAt.comp (f := fun θ : ℝ => (t, θ)) hl.continuousAt
  have hne : ∀ θ, (Z (t, θ)).im ^ 2 ≠ 0 := fun θ => pow_ne_zero 2 (hZ.upper (t, θ) ht).ne'
  have cy : Continuous fun θ => (Z (t, θ)).im ^ 2 := (Complex.continuous_im.comp cZ).pow 2
  have hGc : Continuous G := by
    rw [hG]
    simp only [packet_pair_self]
    exact ((cT.norm.pow 2).div cy hne).add (continuous_const.mul ((cΘ.norm.pow 2).div cy hne))
  obtain ⟨n₀, h⟩ := Metric.tendsto_atTop.1 (tendsto_riemann hL hGc) (2 * e) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := (abs_lt.1 (by have := h n hn; rwa [Real.dist_eq] at this)).2
  have h2 : ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * G (i * (L / (n + 1))) = ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (‖dt Z (t, i * (L / (n + 1)))‖ ^ 2 / (Z (t, i * (L / (n + 1)))).im ^ 2) +
      Real.exp (-2 * t) * ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (‖dθ Z (t, i * (L / (n + 1)))‖ ^ 2 / (Z (t, i * (L / (n + 1)))).im ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG]; simp only [packet_pair_self]; ring
  have h3 : waveE L Z t = 1 / 2 * ∫ x in (0 : ℝ)..L, G x := by rw [waveE, hG]
  rw [h3]
  rw [h2] at h1
  linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.energy_packet_sharp
#print axioms RH.GravityLaw.EinsteinLimit.energy_start_sharp
#print axioms RH.GravityLaw.EinsteinLimit.waveE_riemann
