import Vendor.Whole.Dec24.SpectralShtuka.SpectralLevels
import AlpogeZeros.P.M33739

/-!
# SpectralConstants: Beal's constant is the completed Dedekind zeta's, and Δ below 40

Continues the spectral join (Tom: "Keep chasing").

* **Beal's `theta` is the complex Γ-factor's.** OpenAI's Beal spectral bound carries
  `theta band = (1 − γ + q/(q−1) log q − log(q−1))/2 − log(2πe)/2`, `q = hi/lo`. Mathlib's `Γ_ℂ(s) = 2(2π)^{−s}Γ(s)`, the
  archimedean factor of a complex place, has `Γ_ℂ'/Γ_ℂ(1) = −(γ + log 2π)` (`logDeriv_Gammaℂ_one`), so
  `theta = ½ Γ_ℂ'/Γ_ℂ(1) + ½ (q/(q−1) log q − log(q−1))` (`theta_eq_gamma`). With the root discriminant, which Beal's bound
  adds to `theta`, it is the completed Dedekind zeta: for a totally complex `K`, Alpöge's factor
  `|d_K|^{−s/2} Γ_ℂ(s)^{−r₂}` of `ζ_K` (`w920300.w930170.w058724.w470266`, project-zeros, the factor that turns the
  completed zeta back into `ζ_K`) has log-derivative `−½ log|d_K| − r₂ Γ_ℂ'/Γ_ℂ(1)` at `1` (`logDeriv_w470266`), and
  `logRootDiscriminant K / 2 + theta band = −Re(w'/w)(1)/[K : ℚ] + ½ (q/(q−1) log q − log(q−1))`
  (`beal_constant_eq_alpoge`): Beal's constant is the completed Dedekind zeta's log-derivative at `1`, per degree.
* **Δ below 40.** The kernel computes `τ(23)`, `τ(29)`, `τ(31)`, `τ(37)` from the tree's `tau`; with the values below 20,
  Deligne and Lehmer hold at every prime below 40, so there Δ's local factor has its zeros on `Re s = ½` and its Satake
  ratios are admissible for Beal's bound (`delta_local_rh_lt_forty`, `delta_admissible_lt_forty`), and the Δ angles at
  any distinct primes below 40 are linearly independent with `π` (`delta_phases_lt_forty`), extending the tree's
  `deltaAngles_lt_twenty_linearIndependent`.
* **Beal's two conditions give the tree's Δ phases.** Δ's local Riemann hypothesis and Beal's admissibility at every
  prime give the conclusion of `RH.PhaseIndependence.delta_phases_of_deligne_lehmer` (`delta_phases_of_beal`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open Complex RH.Rank16Holonomy OAI.NumberTheory.Beal NumberField NumberField.InfinitePlace

/-! ## 23. Beal's `theta` is the complex Γ-factor's -/

section Gamma

/-- **The log-derivative of the complex Γ-factor at `1`**: `Γ_ℂ'/Γ_ℂ(1) = −(γ + log 2π)`. -/
theorem logDeriv_Gammaℂ_one :
    logDeriv Gammaℂ 1 = -((Real.eulerMascheroniConstant : ℂ) + Complex.log (2 * Real.pi)) := by
  rw [logDeriv_apply, Complex.hasDerivAt_Gammaℂ_one.deriv, Gammaℂ_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

theorem log_two_pi : Complex.log (2 * Real.pi) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (by positivity)]
  push_cast
  rfl

theorem logDeriv_Gammaℂ_one_re :
    (logDeriv Gammaℂ 1).re = -(Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) := by
  rw [logDeriv_Gammaℂ_one, log_two_pi]
  simp

/-- The band's term of Beal's `theta`: `q/(q−1) log q − log(q−1)`, `q = hi/lo`. -/
noncomputable def bandTerm (band : Band) : ℝ :=
  band.hi / band.lo / (band.hi / band.lo - 1) * Real.log (band.hi / band.lo) - Real.log (band.hi / band.lo - 1)

/-- **Beal's `theta` is half the complex Γ-factor's log-derivative at `1`, plus half the band's term.** -/
theorem theta_eq_gamma (band : Band) :
    Spectral.theta band = (logDeriv Gammaℂ 1).re / 2 + bandTerm band / 2 := by
  rw [Spectral.theta, logDeriv_Gammaℂ_one_re, bandTerm,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- For a totally complex `K`, Alpöge's factor is `|d_K|^{−s/2} Γ_ℂ(s)^{−r₂}`. -/
theorem w470266_eq (K : Type) [Field K] [NumberField K] (h : nrRealPlaces K = 0) :
    w920300.w930170.w058724.w470266 K =
      fun s => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
  funext s
  simp [w920300.w930170.w058724.w470266, h]

theorem hasDerivAt_Gammaℂ_inv_one :
    HasDerivAt (fun s => (Gammaℂ s)⁻¹) (-(deriv Gammaℂ 1) / Gammaℂ 1 ^ 2) 1 := by
  have h := Complex.hasDerivAt_Gammaℂ_one
  rw [← h.deriv] at h
  exact h.inv (by rw [Gammaℂ_one]; exact one_div_ne_zero (by exact_mod_cast Real.pi_pos.ne'))

theorem logDeriv_Gammaℂ_inv_one : logDeriv (fun s => (Gammaℂ s)⁻¹) 1 = -logDeriv Gammaℂ 1 := by
  rw [logDeriv_apply, hasDerivAt_Gammaℂ_inv_one.deriv, logDeriv_apply]
  have h0 : Gammaℂ 1 ≠ 0 := by rw [Gammaℂ_one]; exact one_div_ne_zero (by exact_mod_cast Real.pi_pos.ne')
  field_simp

/-- **The log-derivative of Alpöge's factor at `1`**: `−½ log |d_K| − r₂ Γ_ℂ'/Γ_ℂ(1)` for a totally complex `K`. -/
theorem logDeriv_w470266 (K : Type) [Field K] [NumberField K] (h : nrRealPlaces K = 0) :
    logDeriv (w920300.w930170.w058724.w470266 K) 1 =
      -((Real.log |(discr K : ℝ)| : ℝ) : ℂ) / 2 - nrComplexPlaces K * logDeriv Gammaℂ 1 := by
  rw [w470266_eq K h]
  set D : ℂ := ((|(discr K : ℝ)| : ℝ) : ℂ) with hD
  have hD0 : D ≠ 0 := w920300.w930170.w058724.w315215 K
  have hDpos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have hf : HasDerivAt (fun s : ℂ => D ^ (-(s / 2))) (D ^ (-((1 : ℂ) / 2)) * Complex.log D * (-(1 / 2))) 1 := by
    have h1 : HasDerivAt (fun s : ℂ => -(s / 2)) (-(1 / 2)) 1 := ((hasDerivAt_id (1 : ℂ)).div_const 2).neg
    exact h1.const_cpow (Or.inl hD0)
  have hG0 : Gammaℂ 1 ≠ 0 := by rw [Gammaℂ_one]; exact one_div_ne_zero (by exact_mod_cast Real.pi_pos.ne')
  have hgd : DifferentiableAt ℂ (fun s => (Gammaℂ s)⁻¹) 1 := hasDerivAt_Gammaℂ_inv_one.differentiableAt
  have hf0 : D ^ (-((1 : ℂ) / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h' => hD0 h'.1
  rw [logDeriv_mul (f := fun s : ℂ => D ^ (-(s / 2))) (g := fun s => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) 1
      hf0 (pow_ne_zero _ (inv_ne_zero hG0)) hf.differentiableAt (hgd.pow _),
    logDeriv_fun_pow hgd, logDeriv_Gammaℂ_inv_one, logDeriv_apply, hf.deriv]
  have hlog : Complex.log D = ((Real.log |(discr K : ℝ)| : ℝ) : ℂ) := by
    rw [hD, Complex.ofReal_log hDpos.le]
  rw [hlog]
  field_simp
  ring

/-- **Beal's constant is the completed Dedekind zeta's log-derivative at `1`, per degree.** For a totally complex `K`
(Beal's setting), `logRootDiscriminant K / 2 + theta band` is minus the real part of the log-derivative at `1` of Alpöge's
factor `|d_K|^{−s/2} Γ_ℂ(s)^{−r₂}`, divided by `[K : ℚ]`, plus half the band's term. -/
theorem beal_constant_eq_alpoge (K : Type) [Field K] [NumberField K] (h : nrRealPlaces K = 0) (band : Band) :
    OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + Spectral.theta band =
      -(logDeriv (w920300.w930170.w058724.w470266 K) 1).re / Module.finrank ℚ K + bandTerm band / 2 := by
  have hn : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K := card_add_two_mul_card_eq_rank K
  rw [h, zero_add] at hn
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : ((Module.finrank ℚ K : ℕ) : ℝ) = 2 * (nrComplexPlaces K : ℝ) := by exact_mod_cast hn.symm
  have hr : (0 : ℝ) < nrComplexPlaces K := by
    have : 0 < nrComplexPlaces K := by omega
    exact_mod_cast this
  rw [theta_eq_gamma, logDeriv_w470266 K h, OAI.NumberTheory.ABC.logRootDiscriminant, hn']
  have hre : (-((Real.log |(discr K : ℝ)| : ℝ) : ℂ) / 2 - (nrComplexPlaces K : ℂ) * logDeriv Gammaℂ 1).re =
      -(Real.log |(discr K : ℝ)|) / 2 - (nrComplexPlaces K : ℝ) * (logDeriv Gammaℂ 1).re := by
    simp [Complex.sub_re, Complex.mul_re, Complex.div_re]
  rw [hre]
  field_simp
  ring

end Gamma

/-! ## 24. Δ below 40 -/

section DeltaForty

set_option maxRecDepth 1000000 in
theorem tau_twentythree : tau 23 = 18643272 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tau_twentynine : tau 29 = 128406630 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tau_thirtyone : tau 31 = -52843168 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem tau_thirtyseven : tau 37 = -182213314 := by decide +kernel

/-- The primes below `40`. -/
def primesBelowForty : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

theorem prime_of_mem_primesBelowForty {p : ℕ} (h : p ∈ primesBelowForty) : p.Prime := by
  simp only [primesBelowForty, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem mem_primesBelowForty {p : ℕ} (h : p ∈ primesBelowForty) :
    p ∈ primesBelowTwenty ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
  simp only [primesBelowForty, primesBelowTwenty, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

theorem tau_sq_le_lt_forty {p : ℕ} (h : p ∈ primesBelowForty) : (tau p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by
  rcases mem_primesBelowForty h with h | rfl | rfl | rfl | rfl
  · exact tau_sq_le_lt_twenty h
  · rw [tau_twentythree]; norm_num
  · rw [tau_twentynine]; norm_num
  · rw [tau_thirtyone]; norm_num
  · rw [tau_thirtyseven]; norm_num

theorem tau_ne_zero_lt_forty {p : ℕ} (h : p ∈ primesBelowForty) : tau p ≠ 0 := by
  rcases mem_primesBelowForty h with h | rfl | rfl | rfl | rfl
  · exact tau_ne_zero_lt_twenty h
  · rw [tau_twentythree]; norm_num
  · rw [tau_twentynine]; norm_num
  · rw [tau_thirtyone]; norm_num
  · rw [tau_thirtyseven]; norm_num

/-- **Below `40`, Δ's local factor has its zeros on `Re s = ½`.** -/
theorem delta_local_rh_lt_forty {p : ℕ} (h : p ∈ primesBelowForty) :
    ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2 :=
  (deligne_at_iff_local_rh (prime_of_mem_primesBelowForty h)).1 ((deligne_at_iff_sq p).2 (tau_sq_le_lt_forty h))

/-- **Below `40`, Δ's Satake ratios are admissible for Beal's bound.** -/
theorem delta_admissible_lt_forty {p : ℕ} (h : p ∈ primesBelowForty) :
    ∀ α β : OAI.NumberTheory.Beal.Cyclic.Qbar, α + β = ((tau p : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
        ∀ t ∈ ({α / β, β / α} : Finset OAI.NumberTheory.Beal.Cyclic.Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 :=
  (lehmer_at_iff_admissible (prime_of_mem_primesBelowForty h)).1 (tau_ne_zero_lt_forty h)

/-- **Δ's angles at distinct primes below `40` are linearly independent with `π`.** -/
theorem delta_phases_lt_forty {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, p j ∈ primesBelowForty)
    (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o Real.pi
      (fun j => RH.PhaseIndependence.deltaAngle (p j))) := by
  refine RH.PhaseIndependence.deltaAngles_linearIndependent_of p (fun j => prime_of_mem_primesBelowForty (hp j))
    hinj (fun j => ?_) (fun j => ?_)
  · have := tau_sq_le_lt_forty (hp j)
    push_cast
    exact this
  · exact RH.PhaseIndependence.not_dvd_tau_sq (prime_of_mem_primesBelowForty (hp j))
      ((deligne_at_iff_sq (p j)).2 (tau_sq_le_lt_forty (hp j))) (tau_ne_zero_lt_forty (hp j))

end DeltaForty

/-! ## 25. Beal's two conditions give the tree's Δ phases -/

/-- **Δ's local Riemann hypothesis and Beal's admissibility at every prime give Δ's phases**: under them, `π` and Δ's
angles at any distinct primes are linearly independent over `ℚ` (`RH.PhaseIndependence.delta_phases_of_deligne_lehmer`). -/
theorem delta_phases_of_beal
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → ∀ α β : OAI.NumberTheory.Beal.Cyclic.Qbar,
      α + β = ((tau p : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
        α * β = (((p : ℤ) ^ 11 : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
          ∀ t ∈ ({α / β, β / α} : Finset OAI.NumberTheory.Beal.Cyclic.Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1)
    {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o Real.pi
      (fun j => RH.PhaseIndependence.deltaAngle (p j))) :=
  RH.PhaseIndependence.delta_phases_of_deligne_lehmer (fun q hq => (deligne_at_iff_local_rh hq).2 (hRH q hq))
    (lehmerTau_iff_admissible.2 hB) p hp hinj

end RH.SpectralShtuka
