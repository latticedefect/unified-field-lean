import Vendor.Whole.Dec29.GLnGalois.WaveParameter
import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin

/-!
# A Langlands parameter for the lattice's SU(2) link: the primes sample Wilson's law

Tom, 2026-12-29: "Langlands for Yang–Mills", "Look for a parameter for the lattice's SU(N) states; no port".

Each wave `ψ` of the billiard has a parameter `ρ_ψ` on constantterm/gln's Langlands group (`one_group`). Its Frobenius element at `p` has
eigenvalues `e^{± iθ_p}`, product `1`. So it is the conjugacy class of an `SU(2)` link variable `U_p`, with `tr U_p = 2 cos θ_p = a_p`, the
wave's normalised Hecke eigenvalue (`wavePhases_sum`, `wavePhases_prod`). Wilson's plaquette weight at `U_p` is `e^{β tr U_p} = e^{β a_p}`.

* `tiltedMean_tendsto` (on `SatoTateLaw` alone): the prime average of `f(θ_p)` weighted by `w(θ_p) p^{−σ}` tends, as `σ → 1⁺`, to
  `∫ f w dHaar / ∫ w dHaar`.
* `wilson_of_wave`: with `w = e^{β tr}` the limit is the tree's one-link Wilson law `RH.WilsonLoops.wilsonLaw β`. The primes, through the
  Frobenius elements of any wave, sample the one-plaquette measure of SU(2) lattice gauge theory at every coupling. At `β = 0` this is
  Sato–Tate.
* `haar_of_wave`: the same as an integral over the group, `∫_{SU(2)} f(½ Re tr U) e^{β Re tr U} dU / Z`, on the genuine Haar measure of
  Seth Schultz's lattice (`RH.MigdalJoin.wilsonLaw_eq_haar`).
* `decayRatio_of_wave`: the spin-`k/2` Wilson ratio `W_k(β)` is the limit of
  `Σ_p b(p^k)/(k + 1) · e^{β b(p)} p^{−σ} / Σ_p e^{β b(p)} p^{−σ}`, with `b` the wave's normalised Hecke coefficients. Every wave gives the
  same limit.
* `migdal_of_wave`, `area_law_of_wave`: so Migdal's coefficients of the 2D lattice torus, `ĉ_k(β) = W_k(β/2)`, and the Wilson loops of the
  class model, `W_k(β)^{n+1}`, are limits of Hecke-weighted prime sums.
* `SU(N)`: `principalPhases_sum`, `principalPhases_prod`. The symmetric power `Sym^{N−1} ρ_ψ(Frob_p)` has eigenvalues `e^{i(N−1−2j)θ_p}`,
  product `1`, trace `χ_{N−1}(θ_p) = b(p^{N−1})`: an element of `SU(N)` on its principal `SU(2)`. `principal_of_wave`: weighted by the SU(N)
  Wilson weight `e^{β b(p^{N−1})}`, the primes sample the Wilson law on that principal `SU(2)`. That is not the Haar measure of `SU(N)` for
  `N ≥ 3`. Their classification (`Sato2.SatoTateGroupClassification`) gives `SU(N)` itself for a form on `GL_N` with a non-lacunary trace and
  one Frobenius with multiplicatively independent eigenvalues; none is supplied here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open RH.BilliardBound RH.PrimeLayer RH.ClassGaugeBridge Filter Topology Real
open RH.BoostRotation (su2Char su2Char_one)
open RH.HeckeAngleLaw (haar)

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. The link variable -/

/-- The trace of the wave's Frobenius element is `2 cos θ_p`. -/
theorem wavePhases_sum (lam : ℕ → ℂ) (v : RamanujanSelberg.Pl ℚ) :
    (wavePhases lam v).sum = ((2 * Real.cos (satakeAngle lam (placePrime v)) : ℝ) : ℂ) := by
  rw [wavePhases]
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  rw [← neg_mul, ← Complex.two_cos]
  push_cast
  ring_nf

/-- Its determinant is `1`: it is an `SU(2)` class. -/
theorem wavePhases_prod (lam : ℕ → ℂ) (v : RamanujanSelberg.Pl ℚ) : (wavePhases lam v).prod = 1 := by
  rw [wavePhases]
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-! ## 2. Tilted prime averages -/

/-- The prime average of `f(θ_p)` weighted by `w(θ_p) p^{−σ}`. -/
def tiltedMean (lam : ℕ → ℂ) (w f : ℝ → ℝ) (σ : ℝ) : ℝ := angleMean lam (fun θ => f θ * w θ) σ / angleMean lam w σ

/-- **Under the Sato–Tate law the tilted prime averages converge to the tilted Haar law.** -/
theorem tiltedMean_tendsto (hST : SatoTateLaw lam) {w f : ℝ → ℝ} (hw : Continuous w) (hf : Continuous f)
    (hw0 : (∫ θ in (0 : ℝ)..π, w θ * haar θ) ≠ 0) :
    Tendsto (tiltedMean lam w f) (𝓝[>] 1)
      (𝓝 ((∫ θ in (0 : ℝ)..π, f θ * w θ * haar θ) / ∫ θ in (0 : ℝ)..π, w θ * haar θ)) :=
  (hST _ (hf.mul hw)).div (hST _ hw) hw0

/-- `∫ g · haar = (2/π) ∫ g sin²`. -/
theorem integral_haar_eq (g : ℝ → ℝ) : (∫ θ in (0 : ℝ)..π, g θ * haar θ) = 2 / π * ∫ θ in (0 : ℝ)..π, g θ * sin θ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [haar]
  ring

/-! ## 3. Wilson's one-link law from the primes -/

/-- The Wilson weight `e^{β tr U}` on the class angle, `tr U = 2 cos θ`. -/
def wilsonWeight (β : ℝ) (θ : ℝ) : ℝ := exp (2 * β * cos θ)

theorem continuous_wilsonWeight (β : ℝ) : Continuous (wilsonWeight β) := by unfold wilsonWeight; fun_prop

/-- **The primes sample Wilson's one-link law**, for every continuous `f` and every coupling `β`, under the Sato–Tate law of the angles. -/
theorem wilson_of_satoTate (hST : SatoTateLaw lam) (β : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (tiltedMean lam (wilsonWeight β) f) (𝓝[>] 1) (𝓝 ((RH.WilsonLoops.wilsonLaw β).E f)) := by
  have hc : (2 / π : ℝ) ≠ 0 := div_ne_zero two_ne_zero pi_ne_zero
  have hZ : (∫ θ in (0 : ℝ)..π, wilsonWeight β θ * haar θ) = 2 / π * classZ β := by
    rw [integral_haar_eq]; rfl
  have hN : (∫ θ in (0 : ℝ)..π, f θ * wilsonWeight β θ * haar θ) = 2 / π * ∫ θ in (0 : ℝ)..π, f θ * classWeight β θ := by
    rw [integral_haar_eq]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [wilsonWeight, classWeight]
    ring
  have h := tiltedMean_tendsto hST (continuous_wilsonWeight β) hf (by rw [hZ]; exact mul_ne_zero hc (classZ_pos β).ne')
  rw [hN, hZ, mul_div_mul_left _ _ hc] at h
  exact h

/-- **On constantterm/gln's theorems, every wave's Frobenius elements sample Wilson's one-link law.** -/
theorem wilson_of_wave (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) (β : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) : Tendsto (tiltedMean lam (wilsonWeight β) f) (𝓝[>] 1) (𝓝 ((RH.WilsonLoops.wilsonLaw β).E f)) :=
  wilson_of_satoTate (satoTate_of_gln hR hT h) β hf

/-- **The same on the group**: the limit is the one-plaquette integral of SU(2) lattice gauge theory on Haar measure,
`∫ f(½ Re tr U) e^{β Re tr U} dU / Z`. -/
theorem haar_of_wave (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) (β : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Tendsto (tiltedMean lam (wilsonWeight β) (fun θ => f (cos θ))) (𝓝[>] 1)
      (𝓝 ((∫ U, f (YMCentre.Compactified.halfReTr U) * YMCentre.Toy2D.plaqWeight (2 * β) U ∂(StatementsV3.sunHaar 2)) /
        YMCentre.Toy2D.Zβ (2 * β))) := by
  rw [← RH.MigdalJoin.wilsonLaw_eq_haar β f hf]
  exact wilson_of_wave hR hT h β (hf.comp continuous_cos)

/-- The spin-`k/2` Wilson ratio is the law's mean of `χ_k/(k + 1)`. -/
theorem wilsonLaw_E_char (β : ℝ) (k : ℕ) :
    (RH.WilsonLoops.wilsonLaw β).E (fun θ => su2Char k θ / ((k : ℝ) + 1)) = decayRatio k β := by
  show (∫ θ in (0 : ℝ)..π, su2Char k θ / ((k : ℝ) + 1) * classWeight β θ) / classZ β = classMoment k β / (((k : ℝ) + 1) * classZ β)
  have e : (∫ θ in (0 : ℝ)..π, su2Char k θ / ((k : ℝ) + 1) * classWeight β θ) =
      (∫ θ in (0 : ℝ)..π, su2Char k θ * classWeight β θ) / ((k : ℝ) + 1) := by
    rw [← intervalIntegral.integral_div (r := ((k : ℝ) + 1))]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [e, classMoment, div_div]

/-- **The spin-`k/2` Wilson ratio from any wave's Hecke coefficients**: with `b` the wave's normalised Hecke coefficients,
`W_k(β) = lim_{σ → 1⁺} Σ_p b(p^k)/(k + 1) · e^{β b(p)} p^{−σ} / Σ_p e^{β b(p)} p^{−σ}`. -/
theorem decayRatio_of_wave (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) :
    ∃ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ ∀ (k : ℕ) (β : ℝ),
      Tendsto (fun σ : ℝ => (∑' p : Nat.Primes, (b ((p : ℕ) ^ k)).re / ((k : ℝ) + 1) * exp (β * (b p).re) * ((p : ℕ) : ℝ) ^ (-σ)) /
        ∑' p : Nat.Primes, exp (β * (b p).re) * ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) (𝓝 (decayRatio k β)) := by
  have hcone := ramanujanPetersson_of_representation hR hT ψ s lam h
  obtain ⟨b, -, hbp, hpow⟩ := wave_coeff_pow h hcone
  refine ⟨b, hbp, fun k β => ?_⟩
  have hlim := wilson_of_wave hR hT h β (f := fun θ => su2Char k θ / ((k : ℝ) + 1)) (by fun_prop)
  rw [wilsonLaw_E_char] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hS := (primeSum_pos (show (1 : ℝ) < σ from hσ)).ne'
  have hb1 : ∀ p : Nat.Primes, (b p).re = 2 * cos (satakeAngle lam p) := fun p => by
    have := hpow p 1
    rw [pow_one, su2Char_one] at this
    rw [this, Complex.ofReal_re]
  have hbk : ∀ p : Nat.Primes, (b ((p : ℕ) ^ k)).re = su2Char k (satakeAngle lam p) := fun p => by
    rw [hpow p k, Complex.ofReal_re]
  rw [tiltedMean, angleMean, angleMean, div_div_div_cancel_right₀ hS]
  congr 1
  · refine tsum_congr fun p => ?_
    rw [hbk, hb1, wilsonWeight]
    ring_nf
  · refine tsum_congr fun p => ?_
    rw [hb1, wilsonWeight]
    ring_nf

/-- **Migdal's coefficients of the 2D lattice torus from any wave**: `ĉ_k(β) = W_k(β/2)` is the limit of the tilted prime averages of
`χ_k(θ_p)/(k + 1)` at coupling `β/2`. -/
theorem migdal_of_wave (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) : Tendsto (tiltedMean lam (wilsonWeight (β / 2)) (fun θ => su2Char k θ / ((k : ℝ) + 1))) (𝓝[>] 1)
      (𝓝 (YMCentre.Toy2D.cHat β k)) := by
  rw [RH.MigdalJoin.cHat_eq_decayRatio hβ, ← wilsonLaw_E_char]
  exact wilson_of_wave hR hT h (β / 2) (by fun_prop)

/-- **The Wilson loops of the class model from any wave**: the spin-`k/2` loop around `n + 1` plaquettes, `W_k(β)^{n+1}`, is the limit of
the `(n + 1)`-th power of the tilted prime average. -/
theorem area_law_of_wave (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) (β : ℝ) (k n : ℕ) :
    Tendsto (fun σ => tiltedMean lam (wilsonWeight β) (fun θ => su2Char k θ / ((k : ℝ) + 1)) σ ^ (n + 1)) (𝓝[>] 1)
      (𝓝 (((RH.WilsonLoops.wilsonLaw β).pow n).ratio k)) := by
  rw [RH.WilsonLoops.wilson_area_law, ← wilsonLaw_E_char]
  exact (wilson_of_wave hR hT h β (by fun_prop)).pow (n + 1)

/-! ## 4. SU(N) on its principal SU(2) -/

/-- The eigenvalues of `Sym^m` of `diag(e^{iθ}, e^{−iθ})`: `e^{i(m − 2j)θ}`, `0 ≤ j ≤ m`. -/
def principalPhases (m : ℕ) (θ : ℝ) : Multiset ℂ :=
  (Finset.range (m + 1)).val.map fun j : ℕ => Complex.exp (((((m : ℝ) - 2 * j) * θ : ℝ)) * Complex.I)

/-- Their sum is the spin-`m/2` character `χ_m(θ)`: the trace of the `SU(m + 1)` element. -/
theorem principalPhases_sum (m : ℕ) (θ : ℝ) : (principalPhases m θ).sum = (su2Char m θ : ℂ) := by
  show (∑ j ∈ Finset.range (m + 1), Complex.exp (((((m : ℝ) - 2 * j) * θ : ℝ)) * Complex.I)) = _
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, su2Char]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_sum, Complex.ofReal_im]
    simp only [Complex.exp_ofReal_mul_I_im]
    have hr := Finset.sum_range_reflect (fun j => Real.sin ((((m : ℝ) - 2 * j) * θ))) (m + 1)
    have hneg : ∀ j ∈ Finset.range (m + 1), Real.sin ((((m : ℝ) - 2 * ((m + 1 - 1 - j : ℕ) : ℝ)) * θ)) =
        -Real.sin ((((m : ℝ) - 2 * j) * θ)) := fun j hj => by
      have hj' : j ≤ m := by have := Finset.mem_range.1 hj; omega
      rw [show m + 1 - 1 - j = m - j by omega, Nat.cast_sub hj', ← Real.sin_neg]
      congr 1
      ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hr
    linarith

/-- Their product is `1`: the element is in `SU(m + 1)`. -/
theorem principalPhases_prod (m : ℕ) (θ : ℝ) : (principalPhases m θ).prod = 1 := by
  show (∏ j ∈ Finset.range (m + 1), Complex.exp (((((m : ℝ) - 2 * j) * θ : ℝ)) * Complex.I)) = 1
  rw [← Complex.exp_sum]
  have hs : ∑ j ∈ Finset.range (m + 1), (((m : ℝ) - 2 * j) * θ) = 0 := by
    have hr := Finset.sum_range_reflect (fun j : ℕ => ((m : ℝ) - 2 * j) * θ) (m + 1)
    have hneg : ∀ j ∈ Finset.range (m + 1), ((m : ℝ) - 2 * ((m + 1 - 1 - j : ℕ) : ℝ)) * θ = -(((m : ℝ) - 2 * j) * θ) :=
      fun j hj => by
        have hj' : j ≤ m := by have := Finset.mem_range.1 hj; omega
        rw [show m + 1 - 1 - j = m - j by omega, Nat.cast_sub hj']
        ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hr
    linarith
  have : ∑ j ∈ Finset.range (m + 1), (((((m : ℝ) - 2 * j) * θ : ℝ)) * Complex.I) = 0 := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_zero, zero_mul]
  rw [this, Complex.exp_zero]

/-- **SU(N) on its principal SU(2) from any wave**: weighted by the SU(N) Wilson weight `e^{β tr Sym^{N−1}(U_p)} = e^{β χ_{N−1}(θ_p)}`, the
primes sample the Wilson law restricted to the principal `SU(2)` of `SU(N)`. -/
theorem principal_of_wave (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) (N : ℕ) (β : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (tiltedMean lam (fun θ => exp (β * su2Char (N - 1) θ)) f) (𝓝[>] 1)
      (𝓝 ((∫ θ in (0 : ℝ)..π, f θ * exp (β * su2Char (N - 1) θ) * sin θ ^ 2) /
        ∫ θ in (0 : ℝ)..π, exp (β * su2Char (N - 1) θ) * sin θ ^ 2)) := by
  have hc : (2 / π : ℝ) ≠ 0 := div_ne_zero two_ne_zero pi_ne_zero
  have hw : Continuous fun θ => exp (β * su2Char (N - 1) θ) := by fun_prop
  have hpos : 0 < ∫ θ in (0 : ℝ)..π, exp (β * su2Char (N - 1) θ) * sin θ ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (by apply Continuous.intervalIntegrable; fun_prop) (fun θ hθ => ?_) pi_pos
    have : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    positivity
  have h1 := tiltedMean_tendsto (satoTate_of_gln hR hT h) hw hf
    (by rw [integral_haar_eq]; exact mul_ne_zero hc hpos.ne')
  rw [integral_haar_eq, integral_haar_eq, mul_div_mul_left _ _ hc] at h1
  exact h1

end RH.GLnGalois
