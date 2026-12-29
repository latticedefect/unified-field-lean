import Vendor.Whole.Dec24.DensityFunctional.HohenbergKohn
import Vendor.Whole.Dec24.DensityFunctional.Legendre
import Vendor.Whole.Dec14.HorizonFreeEnergy.HorizonFreeEnergy

/-!
# The density of a prime, the chemical potential and the fabric's hole are one formula

Tom, 2026-12-28: "look at the viewer at density functional theorem and line it up with our chemical potentials and also our
fabric energy".

**Used by name.** The density of a prime `RH.DensityFunctional.density`, its angle `angle`, `radius_mem`, `cos_angle`
(`Dec24/DensityFunctional/HohenbergKohn.lean`); the gas's free energy `free`, `potentialOf`, `young`, `young_eq_iff`, `grand_eq`,
`potentialOf_spec`, `potentialOf_meanCharge`, `exp_grand` (`Dec24/DensityFunctional/Legendre.lean`); the charged pair `grand`,
`meanCharge`, `chargeProb`, `charge_law`, `potential_temps` (`Dec23/ChemicalPotential/ChargedGas.lean`); the hole's temperatures
`RH.KerrCFT.tL`, `tR`, `twoPi_tL_hole`; its entropies `RH.FabricEntropy.entropyL`, `entropyR`, `angMom`, `entropyL_eq`, `entropyR_eq`,
and its attractor `attractor`, `attractor_polar` (`Dec14/FabricEntropy`); the hole's off-shell free energy `offShell`,
`hasDerivAt_offShell`, `factor_eq` (`Dec14/HorizonFreeEnergy`), `degree`, `hecke` (`Dec14/HorizonHecke`).

Write `ε` for the energy of the pair (the density's `σ log p`) and `w` for its potential. Every object below is a function of
`cosh ε − cosh w`, and `cosh x`, `sinh x` are the left and right temperatures `2πT_L`, `2πT_R` of the fabric's hole whose
potential is `x` (`potential_temps`): the hole of `Λ = 2√q cosh ε` for the energy, the hole of `λ = 2√q cosh w` for the potential.

**1. The density is the gas at an imaginary potential.**
* **`density_charge`**: the Fourier coefficients of the density of a prime are the weights `r^{|Q|}` of the charge sectors of its
  gas against the neutral one, turned by `e^{−iQθ_p}`: the density is the charge law (`charge_law`) at the angle `θ − θ_p`.
* `pairZ r w = 1/(1 − 2r cosh w + r²)`. **`pairZ_real`**: at a real potential `μ`, `|μ| < ε`, it is `exp (grand 1 ε μ)`, the gas of the
  Legendre transform. **`density_pairZ`**: at the imaginary potential `i(θ − θ_p)` it is the density divided by `1 − r²`.
  **`one_gas`**: both, for `r = p^{−σ}`, `ε = σ log p`.

**2. The density is the fabric's hole.**
* **`poissonK_exp`**: `P_{e^{−ε}}(φ) = sinh ε/(cosh ε − cos φ)`.
* **`density_temps`**: `P_{e^{−ε}}(φ) = 2πT_R(Λ)/(2πT_L(Λ) − 2πT_L(λ_φ))`, `Λ = 2√q cosh ε`, `λ_φ = 2√q cos φ`.
* **`density_entropies`**: `P_{e^{−ε}}(φ) = S_R/(S_L − 2πJ cos φ)`, the Cardy entropies and the spin of the hole of `Λ`.
* **`density_fabric`**: the density of a prime at `σ` is `S_R/(S_L − 2πJ cos(θ − θ_p))` of the hole of `2√p cosh(σ log p)`, which
  is `p^{σ+½} + p^{½−σ}` (`two_sqrt_cosh`), the hole of the pair `(p^s, p^{1−s})` at `s = σ + ½`.
* **`attractor_angle`**: inside the light cone the density's centre `θ_p` is the argument of the attractor of the hole of `λ_p`:
  `attractor (Re λ_p) p = √p e^{iθ_p}`.

**3. The mean charge, the partition function and the gap.**
* **`exp_grand_cosh`**, `grand_cosh`: `exp (grand t ε μ) = e^{ε/t}/(2(cosh(ε/t) − cosh(μ/t)))`.
* **`meanCharge_cosh`**: `meanCharge t ε μ = sinh(μ/t)/(t(cosh(ε/t) − cosh(μ/t)))`.
* **`meanCharge_temps`**: `meanCharge 1 ε m = 2πT_R(λ_m)/(2πT_L(Λ) − 2πT_L(λ_m))`, `λ_m = 2√q cosh m`: the density's formula with
  the right temperature of the potential's hole in place of the energy's.
* **`factor_temps`**: for every real `λ`, `1 − λρ + qρ² = 2√q ρ (2πT_L(1/ρ + qρ) − 2πT_L(λ))`: the inverse partition function is the
  gap of left temperatures. **`gap_pos_of_ramanujan`**: under Ramanujan's bound the gap is positive at every radius `ρ ≠ 1/√q`: the
  gas of a tempered eigenvalue never condenses. **`summable_iff_colder`**: a real potential's gas converges exactly while its hole is
  colder on the left than the hole of the energy.

**4. Mermin's minimum principle, and the fabric's energy.**
* **`mermin`**, **`mermin_eq_iff`**: at a real potential below the energy the grand functional `free t ε Q − μQ` is least exactly at
  the mean charge, and its least value is `−grand t ε μ`.
* **`grand_hecke`**, **`grand_offShell`**: with the energy `ε = −log(√q ρ)`, `grand 1 ε m = −log ρ − log(hecke d ρ − λ)` and
  `= (d − 3) log ρ − log F′(ρ)`, `F = offShell d λ` the off-shell free energy of the hole held at `λ = 2√q cosh m`.
* **`mermin_fabric`**: so the least value of the grand functional is `log F′(ρ) − (d − 3) log ρ`, the logarithm of the off-shell
  force `F′(ρ)` over `ρ^{d−3}`; **`mermin_min_eq_log_factor`**: that is `log(1 − λρ + qρ²)`, the logarithm of the Hecke factor.

**What it teaches.** The density of the Hohenberg–Kohn page, the mean charge of the chemical potential's gas and the partition
function of the fabric's hole are one formula: a right temperature over a gap of left temperatures between two holes of the fabric,
the hole of the energy `ε` and the hole of the potential `w`. Under Ramanujan's bound the potential's hole is over-extremal, its left
temperature `cos φ` is at most `1`, and the gap is open at every radius off `1/√q`; that side is the density, with no Legendre
transform. Above the
bound the potential is real, the gap closes where the two holes are equally hot, the gas condenses there (`Hysteresis.Bose`), and the
Legendre transform has Mermin's minimum principle, whose minimum is the logarithm of the Hecke factor `1 − λρ + qρ²`, the off-shell
force over `ρ^{d−3}`.

**Triviality check.** Every identity here is algebra once the objects are lined up: `density_charge` is `charge_law` at a turned
angle, `pairZ_real` is `exp_grand`, the temperature forms are `twoPi_tL_hole` and `potential_temps`, and `mermin` is `young` with
`grand_eq` read as a minimum. What is new is that the same function covers the two sides of the bound, that the density is a ratio of
the fabric's temperatures and entropies, and that the minimum of the grand functional is the logarithm of the off-shell force over
`ρ^{d−3}`. The minimum principle at an imaginary potential is `GibbsDensity.lean`, the product over all the primes `AllPrimes.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real
open RH.Hammer.WeilCohnElkies (poissonK)
open RH.DensityFunctional (density angle free potentialOf)
open RH.ChemicalPotential (grand meanCharge chargeProb)
open RH.KerrCFT (tL tR)
open RH.FabricEntropy (entropyL entropyR angMom attractor)
open RH.HorizonHecke (degree hecke)
open RH.HorizonFreeEnergy (offShell)

/-! ## 1. The density is the charged gas at an imaginary potential -/

/-- The weight of the sector of charge `Q` against the neutral sector: `Pr(Q) · (1 + r)/(1 − r) = r^{|Q|}`. -/
theorem chargeProb_mul {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (Q : ℤ) :
    chargeProb r Q * ((1 + r) / (1 - r)) = r ^ Q.natAbs := by
  have a : 1 + r ≠ 0 := by linarith
  have b : 1 - r ≠ 0 := by linarith
  unfold chargeProb
  field_simp

/-- **The density of a prime is the charge law of its gas, turned to the prime's angle**: its Fourier coefficients are the
weights `r^{|Q|}` of the charge sectors against the neutral one, turned by `e^{−iQθ_p}`, `r = p^{−σ}`. -/
theorem density_charge (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    HasSum (fun Q : ℤ => ((((p : ℝ) ^ (-σ)) ^ Q.natAbs : ℝ) : ℂ) *
        Complex.exp (((θ - angle lam p : ℝ) : ℂ) * Complex.I) ^ Q)
      ((density lam σ p θ : ℝ) : ℂ) := by
  obtain ⟨r0, r1⟩ := RH.DensityFunctional.radius_mem hp hσ
  have a : 1 + (p : ℝ) ^ (-σ) ≠ 0 := by linarith
  have b : 1 - (p : ℝ) ^ (-σ) ≠ 0 := by linarith
  have H := (RH.ChemicalPotential.charge_law r0.le r1 (θ - angle lam p)).mul_right
    ((((1 + (p : ℝ) ^ (-σ)) / (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ))
  convert H using 1
  · funext Q
    rw [mul_right_comm, ← Complex.ofReal_mul, chargeProb_mul r0.le r1]
  · rw [← Complex.ofReal_mul]
    congr 1
    show poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p) = _
    field_simp

/-- The charged pair's partition function `1/(1 − 2r cosh w + r²)` at a complex potential `w`. -/
def pairZ (r : ℝ) (w : ℂ) : ℂ := 1 / (1 - 2 * (r : ℂ) * Complex.cosh w + (r : ℂ) ^ 2)

/-- **At a real potential it is the gas of the Legendre transform**: `pairZ e^{−ε} μ = exp (grand 1 ε μ)` for `|μ| < ε`. -/
theorem pairZ_real {ε μ : ℝ} (h : |μ| < ε) : pairZ (Real.exp (-ε)) μ = ((Real.exp (grand 1 ε μ) : ℝ) : ℂ) := by
  rw [RH.DensityFunctional.exp_grand one_pos h]
  simp only [div_one]
  unfold pairZ
  rw [one_div]
  norm_cast

/-- At an imaginary potential `iφ` the pair's partition function is real: `1/(1 − 2r cos φ + r²)`. -/
theorem pairZ_imag (r φ : ℝ) : pairZ r ((φ : ℂ) * Complex.I) = ((1 / (1 - 2 * r * Real.cos φ + r ^ 2) : ℝ) : ℂ) := by
  unfold pairZ
  rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]
  norm_cast

/-- **At an imaginary potential it is the density**: the density of a prime at `θ` is `1 − r²` times the pair's partition
function at the potential `i(θ − θ_p)`, `r = p^{−σ}`. -/
theorem density_pairZ (lam : ℕ → ℂ) {p : ℕ} {σ : ℝ} (θ : ℝ) :
    ((density lam σ p θ : ℝ) : ℂ) =
      ((1 - ((p : ℝ) ^ (-σ)) ^ 2 : ℝ) : ℂ) * pairZ ((p : ℝ) ^ (-σ)) (((θ - angle lam p : ℝ) : ℂ) * Complex.I) := by
  show ((poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p) : ℝ) : ℂ) = _
  unfold poissonK
  rw [pairZ_imag, ← Complex.ofReal_mul, mul_one_div]

/-- **One gas, both potentials.** For `r = p^{−σ}` and the energy `ε = σ log p`, the one function `pairZ r` is the gas of the
Legendre transform at every real potential below the energy, and the density of the prime, over `1 − r²`, at the imaginary
potentials `i(θ − θ_p)`. -/
theorem one_gas (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (σ : ℝ) :
    (∀ μ : ℝ, |μ| < σ * Real.log p →
      pairZ ((p : ℝ) ^ (-σ)) μ = ((Real.exp (grand 1 (σ * Real.log p) μ) : ℝ) : ℂ)) ∧
    ∀ θ : ℝ, ((density lam σ p θ : ℝ) : ℂ) =
      ((1 - ((p : ℝ) ^ (-σ)) ^ 2 : ℝ) : ℂ) * pairZ ((p : ℝ) ^ (-σ)) (((θ - angle lam p : ℝ) : ℂ) * Complex.I) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : (p : ℝ) ^ (-σ) = Real.exp (-(σ * Real.log p)) := by
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    ring
  refine ⟨fun μ h => ?_, fun θ => density_pairZ lam θ⟩
  rw [e]
  exact pairZ_real h

/-! ## 2. The density is the fabric's hole -/

/-- **Poisson's kernel in the energy**: `P_{e^{−ε}}(φ) = sinh ε/(cosh ε − cos φ)`. -/
theorem poissonK_exp {ε : ℝ} (hε : 0 < ε) (φ : ℝ) :
    poissonK (Real.exp (-ε)) φ = Real.sinh ε / (Real.cosh ε - Real.cos φ) := by
  have hx : 0 < Real.exp ε := Real.exp_pos ε
  have hr0 : 0 ≤ Real.exp (-ε) := (Real.exp_pos _).le
  have hr1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd := RH.PrimeLayer.denom_pos hr0 hr1 φ
  have hc : 0 < Real.cosh ε - Real.cos φ := by
    have h1 : 1 < Real.cosh ε := Real.one_lt_cosh.2 hε.ne'
    linarith [Real.cos_le_one φ]
  unfold poissonK
  rw [div_eq_div_iff hd.ne' hc.ne']
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

/-- **The density is a ratio of the fabric's temperatures**: `P_{e^{−ε}}(φ) = 2πT_R(Λ)/(2πT_L(Λ) − 2πT_L(λ_φ))`, for the hole of
`Λ = 2√q cosh ε` and the over-extremal hole of `λ_φ = 2√q cos φ`. -/
theorem density_temps {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (φ : ℝ) :
    poissonK (Real.exp (-ε)) φ =
      2 * π * tR (2 * √q * Real.cosh ε / 4) (√q / 2) /
        (2 * π * tL (2 * √q * Real.cosh ε / 4) (√q / 2) - 2 * π * tL (2 * √q * Real.cos φ / 4) (√q / 2)) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  obtain ⟨hL, hR⟩ := RH.ChemicalPotential.potential_temps hq hε.le
  have hφ : 2 * π * tL (2 * √q * Real.cos φ / 4) (√q / 2) = Real.cos φ := by
    rw [RH.KerrCFT.twoPi_tL_hole hq]
    field_simp
  rw [hL, hR, hφ, poissonK_exp hε]

/-- **The density is a ratio of the fabric's entropies**: `P_{e^{−ε}}(φ) = S_R/(S_L − 2πJ cos φ)`, the Cardy entropies and the
spin of the hole of `Λ = 2√q cosh ε`. -/
theorem density_entropies {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (φ : ℝ) :
    poissonK (Real.exp (-ε)) φ =
      entropyR (2 * √q * Real.cosh ε / 4) (√q / 2) /
        (entropyL (2 * √q * Real.cosh ε / 4) (√q / 2) -
          2 * π * angMom (2 * √q * Real.cosh ε / 4) (√q / 2) * Real.cos φ) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hJ : 2 * π * angMom (2 * √q * Real.cosh ε / 4) (√q / 2) ≠ 0 := by
    unfold RH.FabricEntropy.angMom
    have := Real.cosh_pos ε
    positivity
  obtain ⟨hL, hR⟩ := RH.ChemicalPotential.potential_temps hq hε.le
  rw [RH.FabricEntropy.entropyR_eq, RH.FabricEntropy.entropyL_eq, hL, hR, ← mul_sub, mul_div_mul_left _ _ hJ,
    poissonK_exp hε]

/-- `2√q cosh(σ log q) = q^{σ+½} + q^{½−σ}`: the hole of the pair `(q^s, q^{1−s})` at `s = σ + ½`. -/
theorem two_sqrt_cosh {q : ℝ} (hq : 0 < q) (σ : ℝ) :
    2 * √q * Real.cosh (σ * Real.log q) = q ^ (σ + 1 / 2) + q ^ (1 / 2 - σ) := by
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_def_of_pos hq]
  have e1 : Real.exp (Real.log q * (σ + 1 / 2)) = Real.exp (Real.log q * (1 / 2)) * Real.exp (σ * Real.log q) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (Real.log q * (1 / 2 - σ)) = Real.exp (Real.log q * (1 / 2)) * Real.exp (-(σ * Real.log q)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, Real.cosh_eq]
  ring

/-- **The density of a prime is the fabric's hole**: `ρ_p(θ) = S_R/(S_L − 2πJ cos(θ − θ_p))`, the entropies and the spin of the
hole of `Λ = 2√p cosh(σ log p) = p^{σ+½} + p^{½−σ}`. -/
theorem density_fabric (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    density lam σ p θ =
      entropyR (2 * √(p : ℝ) * Real.cosh (σ * Real.log p) / 4) (√(p : ℝ) / 2) /
        (entropyL (2 * √(p : ℝ) * Real.cosh (σ * Real.log p) / 4) (√(p : ℝ) / 2) -
          2 * π * angMom (2 * √(p : ℝ) * Real.cosh (σ * Real.log p) / 4) (√(p : ℝ) / 2) * Real.cos (θ - angle lam p)) ∧
      2 * √(p : ℝ) * Real.cosh (σ * Real.log p) = (p : ℝ) ^ (σ + 1 / 2) + (p : ℝ) ^ (1 / 2 - σ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hε : 0 < σ * Real.log p := mul_pos hσ (Real.log_pos (by exact_mod_cast hp.one_lt))
  have e : (p : ℝ) ^ (-σ) = Real.exp (-(σ * Real.log p)) := by
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    ring
  refine ⟨?_, two_sqrt_cosh hp0 σ⟩
  show poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p) = _
  rw [e]
  exact density_entropies hp0 hε _

/-- **The density's centre is the attractor's angle**: inside the light cone at `p` the attractor of the hole of `λ_p` is
`√p e^{iθ_p}`, `θ_p` the angle the density is turned to. -/
theorem attractor_angle {lam : ℕ → ℂ} {p : ℕ} (hp : 0 < p) (hc : (lam p).re ^ 2 ≤ 4 * p) :
    attractor (lam p).re p = (√(p : ℝ) : ℂ) * Complex.exp (angle lam p * Complex.I) := by
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have e : (lam p).re = 2 * √(p : ℝ) * Real.cos (angle lam p) := by
    rw [RH.DensityFunctional.cos_angle hp hc]
    field_simp
  rw [e]
  exact RH.FabricEntropy.attractor_polar (Nat.cast_nonneg p) (Real.arccos_nonneg _) (Real.arccos_le_pi _)

/-! ## 3. The mean charge, the partition function and the gap -/

theorem cosh_gap_pos {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) : 0 < Real.cosh (ε / t) - Real.cosh (μ / t) := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg μ) h
  rw [sub_pos, Real.cosh_lt_cosh, abs_div, abs_div, abs_of_pos ht, abs_of_pos hε]
  exact div_lt_div_of_pos_right h ht

/-- **The pair's partition function is the inverse gap of `cosh`**: `exp (grand t ε μ) = e^{ε/t}/(2(cosh(ε/t) − cosh(μ/t)))`. -/
theorem exp_grand_cosh {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) :
    Real.exp (grand t ε μ) = Real.exp (ε / t) / (2 * (Real.cosh (ε / t) - Real.cosh (μ / t))) := by
  have hc := cosh_gap_pos ht h
  have hx : Real.exp (-(ε / t)) * Real.exp (ε / t) = 1 := by rw [← Real.exp_add]; simp
  have e : 1 - 2 * Real.exp (-(ε / t)) * Real.cosh (μ / t) + Real.exp (-(ε / t)) ^ 2 =
      2 * Real.exp (-(ε / t)) * (Real.cosh (ε / t) - Real.cosh (μ / t)) := by
    rw [Real.cosh_eq (ε / t)]
    linear_combination (-1 : ℝ) * hx
  rw [RH.DensityFunctional.exp_grand ht h, e, Real.exp_neg]
  have hx0 : Real.exp (ε / t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- `grand t ε μ = ε/t − log 2 − log(cosh(ε/t) − cosh(μ/t))`. -/
theorem grand_cosh {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) :
    grand t ε μ = ε / t - Real.log 2 - Real.log (Real.cosh (ε / t) - Real.cosh (μ / t)) := by
  have hc := cosh_gap_pos ht h
  rw [← Real.log_exp (grand t ε μ), exp_grand_cosh ht h, Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_mul two_ne_zero hc.ne']
  ring

/-- **The mean charge in the gap**: `meanCharge t ε μ = sinh(μ/t)/(t(cosh(ε/t) − cosh(μ/t)))`. -/
theorem meanCharge_cosh {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) :
    meanCharge t ε μ = Real.sinh (μ / t) / (t * (Real.cosh (ε / t) - Real.cosh (μ / t))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hc := cosh_gap_pos ht h
  have hX : 0 < Real.exp ((ε - μ) / t) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos (by linarith) ht))
  have hY : 0 < Real.exp ((ε + μ) / t) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos (by linarith) ht))
  have eX : Real.exp ((ε - μ) / t) = Real.exp (ε / t) * Real.exp (-(μ / t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have eY : Real.exp ((ε + μ) / t) = Real.exp (ε / t) * Real.exp (μ / t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbb : Real.exp (μ / t) * Real.exp (-(μ / t)) = 1 := by rw [← Real.exp_add]; simp
  have haa : Real.exp (ε / t) * Real.exp (-(ε / t)) = 1 := by rw [← Real.exp_add]; simp
  have num : (Real.exp ((ε + μ) / t) - 1) - (Real.exp ((ε - μ) / t) - 1) =
      2 * Real.exp (ε / t) * Real.sinh (μ / t) := by
    rw [eX, eY, Real.sinh_eq]; ring
  have den : (Real.exp ((ε - μ) / t) - 1) * (Real.exp ((ε + μ) / t) - 1) =
      2 * Real.exp (ε / t) * (Real.cosh (ε / t) - Real.cosh (μ / t)) := by
    rw [eX, eY, Real.cosh_eq, Real.cosh_eq]
    linear_combination (Real.exp (ε / t)) ^ 2 * hbb - haa
  have hA : 0 < Real.exp (ε / t) := Real.exp_pos _
  unfold meanCharge OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.tail
  rw [← sub_div, div_sub_div _ _ hX.ne' hY.ne', one_mul, mul_one, num, den]
  field_simp

/-- **The mean charge is the density's formula for the potential's hole**:
`meanCharge 1 ε m = 2πT_R(λ_m)/(2πT_L(Λ) − 2πT_L(λ_m))`, `Λ = 2√q cosh ε`, `λ_m = 2√q cosh m`, `0 ≤ m < ε`. -/
theorem meanCharge_temps {q ε m : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (h : m < ε) :
    meanCharge 1 ε m =
      2 * π * tR (2 * √q * Real.cosh m / 4) (√q / 2) /
        (2 * π * tL (2 * √q * Real.cosh ε / 4) (√q / 2) - 2 * π * tL (2 * √q * Real.cosh m / 4) (√q / 2)) := by
  have hε : 0 ≤ ε := hm.trans h.le
  obtain ⟨hLm, hRm⟩ := RH.ChemicalPotential.potential_temps hq hm
  obtain ⟨hLe, -⟩ := RH.ChemicalPotential.potential_temps hq hε
  rw [meanCharge_cosh one_pos (by rwa [abs_of_nonneg hm]), hLm, hRm, hLe]
  simp only [div_one, one_mul]

/-- **The inverse partition function is the gap of left temperatures**: for every real `λ` and `ρ > 0`,
`1 − λρ + qρ² = 2√q ρ (2πT_L(1/ρ + qρ) − 2πT_L(λ))`. The hole of `1/ρ + qρ` is the one `ρ` is a horizon of. -/
theorem factor_temps {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (lam : ℝ) :
    1 - lam * ρ + q * ρ ^ 2 =
      2 * √q * ρ * (2 * π * tL ((1 / ρ + q * ρ) / 4) (√q / 2) - 2 * π * tL (lam / 4) (√q / 2)) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  rw [RH.KerrCFT.twoPi_tL_hole hq, RH.KerrCFT.twoPi_tL_hole hq]
  field_simp
  ring

/-- **Under Ramanujan's bound the gap is open off the critical line**: for `|λ| ≤ 2√q` and `ρ > 0` off `1/√q`, the left temperature of the hole
of `λ` is below that of the hole of `1/ρ + qρ`. -/
theorem gap_pos_of_ramanujan {q ρ lam : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hne : √q * ρ ≠ 1) (hl : |lam| ≤ 2 * √q) :
    2 * π * tL (lam / 4) (√q / 2) < 2 * π * tL ((1 / ρ + q * ρ) / 4) (√q / 2) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hss : √q ^ 2 = q := Real.sq_sqrt hq.le
  rw [RH.KerrCFT.twoPi_tL_hole hq, RH.KerrCFT.twoPi_tL_hole hq]
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  have h1 : lam ≤ 2 * √q := (abs_le.1 hl).2
  have h2 : 2 * √q < 1 / ρ + q * ρ := by
    have hsq : 0 < (√q * ρ - 1) ^ 2 := by positivity
    have e : 1 / ρ + q * ρ - 2 * √q = (√q * ρ - 1) ^ 2 / ρ := by
      field_simp
      linear_combination (-(ρ ^ 2)) * hss
    have : 0 < (√q * ρ - 1) ^ 2 / ρ := div_pos hsq hρ
    linarith
  linarith

/-- **A real potential's gas converges exactly while its hole is colder**: for `ρ > 0` with `√q ρ < 1` and every real `m`, the
pair of `√q e^{±m}` at the fugacity `ρ` converges exactly when the left temperature of the hole of `2√q cosh m` is below that of
the hole of `1/ρ + qρ`. -/
theorem summable_iff_colder {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (h1 : √q * ρ < 1) (m : ℝ) :
    Summable (RH.FabricEntropy.gas (√q * Real.exp m) (√q * Real.exp (-m)) ρ) ↔
      2 * π * tL (2 * √q * Real.cosh m / 4) (√q / 2) < 2 * π * tL ((1 / ρ + q * ρ) / 4) (√q / 2) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hss : √q ^ 2 = q := Real.sq_sqrt hq.le
  have hr : 0 < √q * ρ := mul_pos hs hρ
  set ε := -Real.log (√q * ρ) with hεdef
  have hε : 0 < ε := by rw [hεdef, neg_pos]; exact Real.log_neg hr h1
  have hrε : Real.exp (-(ε / 1)) = √q * ρ := by rw [div_one, hεdef, neg_neg, Real.exp_log hr]
  have hg : RH.FabricEntropy.gas (√q * Real.exp m) (√q * Real.exp (-m)) ρ =
      RH.FabricEntropy.gas (Real.exp (m / 1)) (Real.exp (-(m / 1))) (Real.exp (-(ε / 1))) := by
    rw [hrε]
    funext n
    simp only [RH.FabricEntropy.gas, div_one, mul_pow, pow_add]
    ring
  have hΛ : 1 / ρ + q * ρ = 2 * √q * Real.cosh ε := by
    rw [Real.cosh_eq, hεdef, neg_neg, Real.exp_log hr, Real.exp_neg, Real.exp_log hr]
    field_simp
    linear_combination (-(ρ ^ 2)) * hss
  have key : |m| < ε ↔ Real.cosh m < Real.cosh ε := by rw [Real.cosh_lt_cosh, abs_of_pos hε]
  have h2s : 0 < 2 * √q := by positivity
  rw [hg, RH.ChemicalPotential.pair_summable_iff one_pos, hΛ, RH.KerrCFT.twoPi_tL_hole hq, RH.KerrCFT.twoPi_tL_hole hq,
    div_lt_div_iff_of_pos_right (by positivity), key]
  exact ⟨fun hh => mul_lt_mul_of_pos_left hh h2s, fun hh => lt_of_mul_lt_mul_left hh h2s.le⟩

/-! ## 4. Mermin's minimum principle, and the fabric's energy -/

/-- **Mermin's minimum principle for the gas**: at a real potential below the energy the grand functional `free t ε Q − μQ` has
the least value `−grand t ε μ` over the charges. -/
theorem mermin {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) :
    IsLeast (Set.range fun Q : ℝ => free t ε Q - μ * Q) (-grand t ε μ) := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg μ) h
  refine ⟨⟨meanCharge t ε μ, ?_⟩, ?_⟩
  · have := RH.DensityFunctional.grand_eq ht h
    show free t ε (meanCharge t ε μ) - μ * meanCharge t ε μ = -grand t ε μ
    linarith
  · rintro _ ⟨Q, rfl⟩
    have := RH.DensityFunctional.young ht hε Q h
    show -grand t ε μ ≤ free t ε Q - μ * Q
    linarith

/-- **The minimiser is the mean charge, and only it.** -/
theorem mermin_eq_iff {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) (Q : ℝ) :
    free t ε Q - μ * Q = -grand t ε μ ↔ Q = meanCharge t ε μ := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg μ) h
  have e : free t ε Q - μ * Q = -grand t ε μ ↔ μ * Q - grand t ε μ = free t ε Q := by
    constructor <;> intro h' <;> linarith
  rw [e, RH.DensityFunctional.young_eq_iff ht hε Q h]
  constructor
  · intro hm
    have := (RH.DensityFunctional.potentialOf_spec ht hε Q).2
    rw [← hm] at this
    exact this.symm
  · intro hQ
    rw [hQ]
    exact (RH.DensityFunctional.potentialOf_meanCharge ht h).symm

variable {d : ℝ}

/-- `exp (grand 1 ε m) = 1/((hecke d ρ − λ)ρ)` for the energy `ε = −log(√q ρ)` and `λ = 2√q cosh m`. -/
theorem exp_grand_hecke (hd : 2 < d) {ρ m : ℝ} (hρ : 0 < ρ) (h : |m| < -Real.log (√(degree d) * ρ)) :
    Real.exp (grand 1 (-Real.log (√(degree d) * ρ)) m) = ((hecke d ρ - 2 * √(degree d) * Real.cosh m) * ρ)⁻¹ := by
  have hq := RH.HorizonHecke.degree_pos hd
  have hs : 0 < √(degree d) := Real.sqrt_pos.2 hq
  have H := RH.DensityFunctional.exp_grand one_pos h
  simp only [div_one, neg_neg] at H
  rw [Real.exp_log (mul_pos hs hρ)] at H
  rw [H, ← RH.HorizonFreeEnergy.factor_eq hd hρ.ne', mul_pow, Real.sq_sqrt hq.le]
  ring_nf

theorem hecke_gap_pos (hd : 2 < d) {ρ m : ℝ} (hρ : 0 < ρ) (h : |m| < -Real.log (√(degree d) * ρ)) :
    0 < hecke d ρ - 2 * √(degree d) * Real.cosh m := by
  have hX := Real.exp_pos (grand 1 (-Real.log (√(degree d) * ρ)) m)
  rw [exp_grand_hecke hd hρ h, inv_pos] at hX
  exact pos_of_mul_pos_left hX hρ.le

/-- **The gas's grand potential is the hole's temperature gap**: with the energy `ε = −log(√q ρ)`,
`grand 1 ε m = −log ρ − log(hecke d ρ − 2√q cosh m)`. -/
theorem grand_hecke (hd : 2 < d) {ρ m : ℝ} (hρ : 0 < ρ) (h : |m| < -Real.log (√(degree d) * ρ)) :
    grand 1 (-Real.log (√(degree d) * ρ)) m = -Real.log ρ - Real.log (hecke d ρ - 2 * √(degree d) * Real.cosh m) := by
  have hg := hecke_gap_pos hd hρ h
  rw [← Real.log_exp (grand 1 _ m), exp_grand_hecke hd hρ h, Real.log_inv, Real.log_mul hg.ne' hρ.ne']
  ring

/-- **The gas's grand potential is minus the log of the off-shell force over `ρ^{d−3}`**: `grand 1 ε m = (d − 3) log ρ − log F′(ρ)`, `F` the off-shell free
energy of the hole held at `λ = 2√q cosh m`, `ε = −log(√q ρ)`. -/
theorem grand_offShell (hd : 2 < d) {ρ m : ℝ} (hρ : 0 < ρ) (h : |m| < -Real.log (√(degree d) * ρ)) :
    grand 1 (-Real.log (√(degree d) * ρ)) m =
      (d - 3) * Real.log ρ - Real.log (deriv (offShell d (2 * √(degree d) * Real.cosh m)) ρ) := by
  have hg := hecke_gap_pos hd hρ h
  rw [(RH.HorizonFreeEnergy.hasDerivAt_offShell hd _ hρ).deriv, RH.HorizonFreeEnergy.factor_eq hd hρ.ne',
    Real.log_mul (Real.rpow_pos_of_pos hρ _).ne' (mul_pos hg hρ).ne', Real.log_rpow hρ, Real.log_mul hg.ne' hρ.ne',
    grand_hecke hd hρ h]
  ring

/-- **Mermin's minimum is the logarithm of the off-shell force over `ρ^{d−3}`**: at the energy `ε = −log(√q ρ)` and a real potential `m` below it,
the least value of `free 1 ε Q − mQ` over the charges is `log F′(ρ) − (d − 3) log ρ`, `F` the off-shell free energy of the hole
held at `2√q cosh m`; it is attained exactly at the mean charge. -/
theorem mermin_fabric (hd : 2 < d) {ρ m : ℝ} (hρ : 0 < ρ) (h : |m| < -Real.log (√(degree d) * ρ)) :
    IsLeast (Set.range fun Q : ℝ => free 1 (-Real.log (√(degree d) * ρ)) Q - m * Q)
        (Real.log (deriv (offShell d (2 * √(degree d) * Real.cosh m)) ρ) - (d - 3) * Real.log ρ) ∧
      ∀ Q : ℝ, free 1 (-Real.log (√(degree d) * ρ)) Q - m * Q =
          Real.log (deriv (offShell d (2 * √(degree d) * Real.cosh m)) ρ) - (d - 3) * Real.log ρ ↔
        Q = meanCharge 1 (-Real.log (√(degree d) * ρ)) m := by
  have e : Real.log (deriv (offShell d (2 * √(degree d) * Real.cosh m)) ρ) - (d - 3) * Real.log ρ =
      -grand 1 (-Real.log (√(degree d) * ρ)) m := by
    rw [grand_offShell hd hρ h]; ring
  rw [e]
  exact ⟨mermin one_pos h, mermin_eq_iff one_pos h⟩

/-- **Mermin's minimum is the logarithm of the Hecke factor**: `−grand 1 ε m = log(1 − λρ + qρ²)` for `λ = 2√q cosh m`,
`ε = −log(√q ρ)`; this is `log F′(ρ) − (d − 3) log ρ` of `mermin_fabric`, since `F′(ρ) = ρ^{d−3}(1 − λρ + qρ²)`. -/
theorem mermin_min_eq_log_factor (hd : 2 < d) {ρ m : ℝ} (hρ : 0 < ρ) (h : |m| < -Real.log (√(degree d) * ρ)) :
    -grand 1 (-Real.log (√(degree d) * ρ)) m = Real.log (1 - 2 * √(degree d) * Real.cosh m * ρ + degree d * ρ ^ 2) := by
  rw [← Real.log_exp (grand 1 _ m), exp_grand_hecke hd hρ h, Real.log_inv, neg_neg, ← RH.HorizonFreeEnergy.factor_eq hd hρ.ne']

end RH.DensityFabric
