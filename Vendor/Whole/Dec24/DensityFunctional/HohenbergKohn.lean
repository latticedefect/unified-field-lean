import Vendor.Whole.Dec24.PrimeLayer.WaveClocks
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.MultOneFull

/-!
# Hohenberg–Kohn for the Big Bang waves: the densities of the primes fix the wave

Tom, 2026-12-24: "I sort of applied densitry function theomr what we use in chemsitry to this and it sort of worked", "Write the join.
Hohenberg–Kohn from multiplicityOne and wave_poisson". In chemistry Hohenberg and Kohn's theorem says that the density of the electrons
fixes the potential they move in, so the whole system, and that the energy is one functional of the density. Here the system is an odd
Hecke wave of Hartnoll and Yang (`RH.BilliardBound.HeckeWave`), the potential is its eigenvalues `λ_p` at the primes, and the density
of a prime is its Kuramoto density (`RH.PrimeLayer.prime_kernel`) turned to its Satake angle.

**The density.** `angle lam p` is the Satake angle, `2 cos θ_p = Re λ_p/√p`, the one `RH.PrimeLayer.wave_poisson` reads the kernel at.
`density lam σ p θ = P_{p^{−σ}}(θ − θ_p)`: Poisson's kernel of radius `p^{−σ}`, turned by `θ_p` (the turned kernels are the orbits of
`RH.PrimeLayer.rotating_kuramoto`).
* `density_pos`, `density_moments`: it is positive, of total mass `2π`, and its order parameter, the mean of `e^{iθ}`, is
  `p^{−σ} e^{iθ_p}`.
* **`eigenvalue_of_density`**: inside the light cone the eigenvalue is read off the density, `λ_p = √p p^σ/π · ∫ cos θ ρ_p(θ) dθ`. The
  potential is the first moment of the density.

**Hohenberg–Kohn.**
* `lam_eq_of_factor`: two waves inside the cone at `p` whose kernels take the same value at their angles have the same `λ_p`.
* **`hohenberg_kohn`**: two odd Hecke waves inside the cone at every prime, with the same density at every prime (each prime at any one
  time `σ_p > 0`), have the same eigenvalue at every prime, spectral parameters equal up to `s ↦ 1 − s`, and are proportional on the upper
  half plane. It is `RH.GravityLaw.WaveRamanujan.multiplicityOne` and `proportional` read on the densities.
  `hohenberg_kohn_factors` needs only the values of the densities at the angle `0`; `hohenberg_kohn_rp` is the same under
  `RamanujanPetersson`, with no cone hypothesis.

**The functional.** `functional ρ = ∏_p ρ_p(0)`, the product over the primes of the densities at the photon's angle `0`
(`RH.BornFloor.satakeAngle_photon`). It does not see the wave.
* **`wave_functional`**: for a wave inside the cone at every prime and `σ > 1`, `L(ψ, σ) = ζ(2σ) · functional (density λ σ)`. It is
  `RH.PrimeLayer.wave_poisson` with the kernels written as the wave's densities.

What is a reading and what is not. That `λ_p` plays the potential and the turned kernel the density is a reading: the theorems are about
these kernels, these eigenvalues and these waves. The light cone `(Re λ_p)² ≤ 4p` at every prime is a hypothesis, `RamanujanPetersson` for
the two waves; it is not proved. Not here: which families of densities come from a wave, a minimum principle for `functional`, and
`σ ≤ 1`, where the product does not converge. The Legendre transform of the gas at a real potential is `Legendre.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Real RH.BilliardBound RH.GravityLaw.WaveRamanujan RH.PrimeLayer
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. Poisson's kernel turned by an angle -/

theorem poissonK_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : 0 < poissonK r θ := by
  unfold poissonK
  exact div_pos (by nlinarith) (denom_pos h0 h1 θ)

/-- **The kernel fixes the cosine of its angle.** -/
theorem poissonK_cos_inj {r θ φ : ℝ} (h0 : 0 < r) (h1 : r < 1) (h : poissonK r θ = poissonK r φ) : cos θ = cos φ := by
  have hn : (0 : ℝ) < 1 - r ^ 2 := by nlinarith
  have hd1 := denom_pos h0.le h1 θ
  have hd2 := denom_pos h0.le h1 φ
  unfold poissonK at h
  rw [div_eq_div_iff hd1.ne' hd2.ne'] at h
  have h3 : 1 - 2 * r * cos φ + r ^ 2 = 1 - 2 * r * cos θ + r ^ 2 := mul_left_cancel₀ hn.ne' h
  have h4 : r * cos θ = r * cos φ := by linarith
  exact mul_left_cancel₀ h0.ne' h4

theorem periodic_poissonK (r : ℝ) : Function.Periodic (poissonK r) (2 * π) := fun θ => by
  unfold poissonK; rw [cos_add_two_pi]

/-- Over a period, a turned periodic function has the integral of the function. -/
theorem integral_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (a : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, f (θ - a) = ∫ θ in (0 : ℝ)..2 * π, f θ := by
  rw [intervalIntegral.integral_comp_sub_right (fun θ => f θ) a, show 2 * π - a = 0 - a + 2 * π by ring,
    hf.intervalIntegral_add_eq (0 - a) 0, zero_add]

theorem integral_poissonK_shift {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, poissonK r (θ - a) = 2 * π := by
  rw [integral_shift (periodic_poissonK r) a, integral_poissonK h0 h1]

theorem integral_cos_shift {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (a : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, cos θ * poissonK r (θ - a) = 2 * π * r * cos a := by
  have hg : Function.Periodic (fun φ => cos (φ + a) * poissonK r φ) (2 * π) := fun φ => by
    show cos (φ + 2 * π + a) * poissonK r (φ + 2 * π) = cos (φ + a) * poissonK r φ
    rw [periodic_poissonK r φ, show φ + 2 * π + a = φ + a + 2 * π by ring, cos_add_two_pi]
  have e : (fun θ => cos θ * poissonK r (θ - a)) = fun θ => (fun φ => cos (φ + a) * poissonK r φ) (θ - a) := by
    funext θ
    show cos θ * poissonK r (θ - a) = cos (θ - a + a) * poissonK r (θ - a)
    rw [sub_add_cancel]
  rw [e, integral_shift hg a]
  have e2 : (fun φ => cos (φ + a) * poissonK r φ) =
      fun φ => cos a * (cos φ * poissonK r φ) - sin a * (sin φ * poissonK r φ) := by
    funext φ
    rw [cos_add]; ring
  have hc := continuous_poissonK h0.le h1
  have i1 : IntervalIntegrable (fun φ => cos a * (cos φ * poissonK r φ)) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (continuous_cos.mul hc)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun φ => sin a * (sin φ * poissonK r φ)) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (continuous_sin.mul hc)).intervalIntegrable _ _
  rw [e2, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_poissonK h0 h1, integral_sin_poissonK]
  ring

theorem integral_sin_shift {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (a : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, sin θ * poissonK r (θ - a) = 2 * π * r * sin a := by
  have hg : Function.Periodic (fun φ => sin (φ + a) * poissonK r φ) (2 * π) := fun φ => by
    show sin (φ + 2 * π + a) * poissonK r (φ + 2 * π) = sin (φ + a) * poissonK r φ
    rw [periodic_poissonK r φ, show φ + 2 * π + a = φ + a + 2 * π by ring, sin_add_two_pi]
  have e : (fun θ => sin θ * poissonK r (θ - a)) = fun θ => (fun φ => sin (φ + a) * poissonK r φ) (θ - a) := by
    funext θ
    show sin θ * poissonK r (θ - a) = sin (θ - a + a) * poissonK r (θ - a)
    rw [sub_add_cancel]
  rw [e, integral_shift hg a]
  have e2 : (fun φ => sin (φ + a) * poissonK r φ) =
      fun φ => cos a * (sin φ * poissonK r φ) + sin a * (cos φ * poissonK r φ) := by
    funext φ
    rw [sin_add]; ring
  have hc := continuous_poissonK h0.le h1
  have i1 : IntervalIntegrable (fun φ => cos a * (sin φ * poissonK r φ)) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (continuous_sin.mul hc)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun φ => sin a * (cos φ * poissonK r φ)) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (continuous_cos.mul hc)).intervalIntegrable _ _
  rw [e2, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_poissonK h0 h1, integral_sin_poissonK]
  ring

/-! ## 2. The density of a prime -/

/-- The Satake angle of the eigenvalue at `p`: `2 cos θ_p = Re λ_p/√p`. It is the angle of `RH.PrimeLayer.wave_poisson`. -/
def angle (lam : ℕ → ℂ) (p : ℕ) : ℝ := arccos ((lam p).re / √(p : ℝ) / 2)

/-- **The density of a prime**: its Kuramoto density at the radius `p^{−σ}`, turned to its Satake angle. -/
def density (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) (θ : ℝ) : ℝ := poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p)

theorem radius_mem {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) : 0 < (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) < 1 :=
  ⟨rpow_pos_of_pos (by exact_mod_cast hp.pos) _, rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)⟩

/-- Inside the light cone the angle has the cosine `Re λ_p/(2√p)`. -/
theorem cos_angle {lam : ℕ → ℂ} {p : ℕ} (hp : 0 < p) (hc : (lam p).re ^ 2 ≤ 4 * p) :
    cos (angle lam p) = (lam p).re / √(p : ℝ) / 2 := by
  obtain ⟨a1, a2⟩ := abs_le.1 (coeff_le_two (show (0 : ℝ) < p by exact_mod_cast hp) hc)
  unfold angle
  exact cos_arccos (by linarith) (by linarith)

/-- At the photon's angle `0` the density is the kernel at the Satake angle, the factor of `RH.PrimeLayer.wave_poisson`. -/
theorem density_zero (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) : density lam σ p 0 = poissonK ((p : ℝ) ^ (-σ)) (angle lam p) := by
  unfold density poissonK
  rw [zero_sub, cos_neg]

theorem density_pos (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) : 0 < density lam σ p θ :=
  poissonK_pos (radius_mem hp hσ).1.le (radius_mem hp hσ).2 _

/-- **The moments of the density**: its mass is `2π`, and its order parameter, the mean of `e^{iθ}`, is `p^{−σ} e^{iθ_p}`. -/
theorem density_moments (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    ∫ θ in (0 : ℝ)..2 * π, density lam σ p θ = 2 * π ∧
      ∫ θ in (0 : ℝ)..2 * π, cos θ * density lam σ p θ = 2 * π * (p : ℝ) ^ (-σ) * cos (angle lam p) ∧
      ∫ θ in (0 : ℝ)..2 * π, sin θ * density lam σ p θ = 2 * π * (p : ℝ) ^ (-σ) * sin (angle lam p) := by
  obtain ⟨r0, r1⟩ := radius_mem hp hσ
  exact ⟨integral_poissonK_shift r0.le r1 _, integral_cos_shift r0 r1 _, integral_sin_shift r0 r1 _⟩

/-- **The eigenvalue is read off the density.** Inside the light cone at `p`, `λ_p = √p p^σ/π · ∫₀^{2π} cos θ ρ_p(θ) dθ`: the potential
is the first moment of the density. -/
theorem eigenvalue_of_density {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime)
    (hc : (lam p).re ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 0 < σ) :
    lam p = ((√(p : ℝ) * (p : ℝ) ^ σ / π * ∫ θ in (0 : ℝ)..2 * π, cos θ * density lam σ p θ : ℝ) : ℂ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx : (p : ℝ) ^ σ * (p : ℝ) ^ (-σ) = 1 := by rw [← rpow_add hp0, add_neg_cancel, rpow_zero]
  have hs : 0 < √(p : ℝ) := sqrt_pos.2 hp0
  have hπ := pi_pos
  rw [(density_moments lam hp hσ).2.1, cos_angle hp.pos hc]
  have e : √(p : ℝ) * (p : ℝ) ^ σ / π * (2 * π * (p : ℝ) ^ (-σ) * ((lam p).re / √(p : ℝ) / 2)) =
      (p : ℝ) ^ σ * (p : ℝ) ^ (-σ) * (lam p).re := by
    field_simp
  rw [e, hx, one_mul]
  exact Complex.ext rfl (by simp [h.lam_real hp])

/-! ## 3. Hohenberg–Kohn -/

/-- **The factor fixes the eigenvalue.** Two waves inside the cone at `p` whose kernels of radius `p^{−σ}` take the same value at their
Satake angles have the same eigenvalue at `p`. -/
theorem lam_eq_of_factor {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂)
    {p : ℕ} (hp : p.Prime) (c₁ : (lam₁ p).re ^ 2 ≤ 4 * p) (c₂ : (lam₂ p).re ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 0 < σ)
    (hd : poissonK ((p : ℝ) ^ (-σ)) (angle lam₁ p) = poissonK ((p : ℝ) ^ (-σ)) (angle lam₂ p)) : lam₁ p = lam₂ p := by
  obtain ⟨r0, r1⟩ := radius_mem hp hσ
  have hcos := poissonK_cos_inj r0 r1 hd
  rw [cos_angle hp.pos c₁, cos_angle hp.pos c₂] at hcos
  have hs : 0 < √(p : ℝ) := sqrt_pos.2 (by exact_mod_cast hp.pos)
  have hre : (lam₁ p).re = (lam₂ p).re :=
    (div_left_inj' hs.ne').1 ((div_left_inj' (two_ne_zero (α := ℝ))).1 hcos)
  exact Complex.ext hre (by rw [h₁.lam_real hp, h₂.lam_real hp])

/-- **Hohenberg–Kohn from the factors.** Two odd Hecke waves inside the light cone at every prime, whose densities agree at the angle `0`
at every prime (each prime at one time `σ_p > 0`), have the same eigenvalue at every prime, spectral parameters equal up to `s ↦ 1 − s`,
and are proportional on the upper half plane. -/
theorem hohenberg_kohn_factors {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s₁ lam₁)
    (h₂ : HeckeWave ψ₂ s₂ lam₂) (c₁ : ∀ p : ℕ, p.Prime → (lam₁ p).re ^ 2 ≤ 4 * p) (c₂ : ∀ p : ℕ, p.Prime → (lam₂ p).re ^ 2 ≤ 4 * p)
    (hd : ∀ p : ℕ, p.Prime → ∃ σ : ℝ, 0 < σ ∧ density lam₁ σ p 0 = density lam₂ σ p 0) :
    (∀ p : ℕ, p.Prime → lam₁ p = lam₂ p) ∧ (s₂ = s₁ ∨ s₂ = 1 - s₁) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z := by
  have hl : ∀ p : ℕ, p.Prime → lam₁ p = lam₂ p := fun p hp => by
    obtain ⟨σ, hσ, e⟩ := hd p hp
    rw [density_zero, density_zero] at e
    exact lam_eq_of_factor h₁ h₂ hp (c₁ p hp) (c₂ p hp) hσ e
  have hs := multiplicityOne ψ₁ ψ₂ s₁ s₂ lam₁ lam₂ h₁ h₂ hl
  have h₂l : HeckeWave ψ₂ s₂ lam₁ := heckeWave_congr_lam h₂ fun p hp => (hl p hp).symm
  have h₂' : HeckeWave ψ₂ s₁ lam₁ := by
    rcases hs with e | e
    · rw [e] at h₂l; exact h₂l
    · rw [e] at h₂l; exact heckeWave_of_one_sub h₂l
  exact ⟨hl, hs, proportional h₁ h₂'⟩

/-- **Hohenberg–Kohn for the Big Bang waves.** Two odd Hecke waves inside the light cone at every prime, with the same density at every
prime (each prime at one time `σ_p > 0`), have the same eigenvalue at every prime, spectral parameters equal up to `s ↦ 1 − s`, and are
proportional on the upper half plane: the densities of the primes fix the wave. -/
theorem hohenberg_kohn {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂)
    (c₁ : ∀ p : ℕ, p.Prime → (lam₁ p).re ^ 2 ≤ 4 * p) (c₂ : ∀ p : ℕ, p.Prime → (lam₂ p).re ^ 2 ≤ 4 * p)
    (hd : ∀ p : ℕ, p.Prime → ∃ σ : ℝ, 0 < σ ∧ density lam₁ σ p = density lam₂ σ p) :
    (∀ p : ℕ, p.Prime → lam₁ p = lam₂ p) ∧ (s₂ = s₁ ∨ s₂ = 1 - s₁) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z :=
  hohenberg_kohn_factors h₁ h₂ c₁ c₂ fun p hp => by
    obtain ⟨σ, hσ, e⟩ := hd p hp
    exact ⟨σ, hσ, congrFun e 0⟩

/-- **Hohenberg–Kohn under Ramanujan–Petersson**: with `RH.GravityLaw.WaveRamanujan.RamanujanPetersson` the densities of the primes fix
every odd Hecke wave, with no hypothesis on the two waves. -/
theorem hohenberg_kohn_rp (hRP : RamanujanPetersson) {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s₁ lam₁)
    (h₂ : HeckeWave ψ₂ s₂ lam₂) (hd : ∀ p : ℕ, p.Prime → ∃ σ : ℝ, 0 < σ ∧ density lam₁ σ p = density lam₂ σ p) :
    (∀ p : ℕ, p.Prime → lam₁ p = lam₂ p) ∧ (s₂ = s₁ ∨ s₂ = 1 - s₁) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z :=
  hohenberg_kohn h₁ h₂ (hRP ψ₁ s₁ lam₁ h₁) (hRP ψ₂ s₂ lam₂ h₂) hd

/-! ## 4. The functional -/

/-- **The functional of the densities**: the product over the primes of the densities at the photon's angle `0`. It does not see the
wave. -/
def functional (ρ : ℕ → ℝ → ℝ) : ℂ := ∏' p : Nat.Primes, ((ρ (p : ℕ) 0 : ℝ) : ℂ)

/-- **The wave's `L`-function is `ζ(2σ)` times the functional of its densities**, for `σ > 1`, inside the light cone at every prime. -/
theorem wave_functional {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s₀ lam)
    (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 1 < σ) :
    ∃ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ)) = riemannZeta (2 * (σ : ℂ)) * functional (density lam σ) := by
  obtain ⟨b, hbp, hprod⟩ := wave_poisson h hcone hσ
  refine ⟨b, hbp, ?_⟩
  have hz : riemannZeta (2 * (σ : ℂ)) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have e : functional (density lam σ) = (∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ))) / riemannZeta (2 * (σ : ℂ)) := by
    unfold functional
    simp only [density_zero]
    exact hprod.tprod_eq
  rw [e, mul_comm (riemannZeta (2 * (σ : ℂ))) _, div_mul_cancel₀ _ hz]

/-- **Two waves with the same densities have the same `L`-value**: the value at `σ > 1` is a function of the densities at `σ` alone. -/
theorem functional_congr {ρ₁ ρ₂ : ℕ → ℝ → ℝ} (h : ∀ p : ℕ, p.Prime → ρ₁ p 0 = ρ₂ p 0) : functional ρ₁ = functional ρ₂ := by
  unfold functional
  exact tprod_congr fun p => by rw [h p p.2]

end RH.DensityFunctional
