import Vendor.Whole.Dec25.RootIILimit.PlanckLattice
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Planck
import Vendor.Whole.Dec23.ChemicalPotential.HawkingPotential
import Vendor.Whole.Nov08.FlipTemperature

/-!
# The thermal number of a lattice mode at the flip temperature is Hawking's number

* `bose_beta`: at the period `β = 2π/κ` (`RH.FlipTemperature.beta`) Planck's number is `1/(e^{2πω/κ} − 1)`. `temp_beta`: the temperature by detailed balance is `RH.FlipTemperature.temp κ`.
* `thermal_bogoliubov`: `A = 1 + N`, `B = N` satisfy the two hypotheses of `RH.HawkingRungs.planck_of_bogoliubov` with `y = ω/κ`, and it returns `N`.
* **`thermal_eq_hawking`**: for the horizon of surface gravity `κ`, the mean number of the Boltzmann weights at the period `β` is the limit `B` of `hawking_limit`, the weight of the negative Kruskal
  frequencies of a packet of frequency `ω`; and `1 + N` is the limit `A` of the positive ones.
* **`thermal_eq_tail`**: on the rung `D > 2`, with the frequency `ω − mΩ(D) > 0`, it is `hawkT D · tail` of `hawking_number`, OpenAI's Bose occupation.
* **`lattice_mode_hawking`**: the same for the mode `k` of the lattice of `n + 1` points.

**Which part is a derivation.** `hawking_limit` is one: it computes the weights of the Kruskal frequencies of a packet, with no temperature in it. The Boltzmann mean (`mode_thermal`) is another: a geometric
series. That the two results are the same number, and the same as `tail`, is an identity of functions, `1/(e^x − 1)` written three times. No map from the packet near the horizon to the lattice's mode is built here:
the two share the frequency and nothing else.

Used by name: `hawking_limit`, `meanNumber`, `posPart`, `toU`, `kgForm`, `packet` (`Vendor/Whole/Dec24/GravityLaw/Bogoliubov/`), `planck_of_bogoliubov`, `kap`, `omg`
(`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean`), `hawking_number`, `hawkT` (`Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean`), `beta`, `temp`, `flipRate_eq_temp`
(`Vendor/Whole/Nov08/FlipTemperature.lean`), `PlanckMode.lean`, `PlanckLattice.lean`. New: the joins above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Planck

open Set Filter Topology RH.GravityLaw.Bogoliubov

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem beta_pos {κ : ℝ} (hκ : 0 < κ) : 0 < RH.FlipTemperature.beta κ := by
  unfold RH.FlipTemperature.beta; have := Real.pi_pos; positivity

theorem mul_beta (ω κ : ℝ) : ω * RH.FlipTemperature.beta κ = 2 * Real.pi * (ω / κ) := by
  unfold RH.FlipTemperature.beta; ring

theorem bose_beta (ω κ : ℝ) : bose (ω * RH.FlipTemperature.beta κ) = 1 / (Real.exp (2 * Real.pi * (ω / κ)) - 1) := by
  rw [mul_beta, bose]

/-- The temperature of the mode is the flip rate `κ/2π`. -/
theorem temp_beta {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) : Heat.temp ω (bose (ω * RH.FlipTemperature.beta κ)) = RH.FlipTemperature.temp κ := by
  rw [temp_bose hω (beta_pos hκ), RH.FlipTemperature.flipRate_eq_temp]

/-- **The thermal mode satisfies Bogoliubov's two relations**, with `A = 1 + N` and `B = N`; `planck_of_bogoliubov` gives `N` back. -/
theorem thermal_bogoliubov {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    (1 + bose (ω * RH.FlipTemperature.beta κ)) - bose (ω * RH.FlipTemperature.beta κ) = 1 ∧
    1 + bose (ω * RH.FlipTemperature.beta κ) = Real.exp (2 * Real.pi * (ω / κ)) * bose (ω * RH.FlipTemperature.beta κ) ∧
    bose (ω * RH.FlipTemperature.beta κ) = 1 / (Real.exp (2 * Real.pi * (ω / κ)) - 1) := by
  have h1 : (1 + bose (ω * RH.FlipTemperature.beta κ)) - bose (ω * RH.FlipTemperature.beta κ) = 1 := by ring
  have hx := mul_pos hω (beta_pos hκ)
  have hN := bose_pos hx
  have h2 : 1 + bose (ω * RH.FlipTemperature.beta κ) = Real.exp (2 * Real.pi * (ω / κ)) * bose (ω * RH.FlipTemperature.beta κ) := by
    have h := bose_ratio hx
    rw [div_eq_iff (by positivity)] at h
    rw [← mul_beta]
    have e : Real.exp (ω * RH.FlipTemperature.beta κ) * Real.exp (-(ω * RH.FlipTemperature.beta κ)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-Real.exp (ω * RH.FlipTemperature.beta κ)) * h - (1 + bose (ω * RH.FlipTemperature.beta κ)) * e
  exact ⟨h1, h2, RH.HawkingRungs.planck_of_bogoliubov (div_pos hω hκ) h1 h2⟩

/-- **The thermal mean number at the flip temperature is Hawking's number.** For `κ > 0`, a frequency `ω > 0` and any profile `φ`: the Boltzmann weights of the levels `kω` at the period `β = 2π/κ` have the
mean `N`; as the packet sharpens, its normalised weight of negative Kruskal frequencies tends to the same `N`, and that of the positive ones to `1 + N`. -/
theorem thermal_eq_hawking {κ : ℝ} (hκ : 0 < κ) {ω : ℝ} (hω : 0 < ω) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    HasSum (fun k : ℕ => k * weight ω (RH.FlipTemperature.beta κ) k) (bose (ω * RH.FlipTemperature.beta κ)) ∧
    Tendsto (fun δ => meanNumber κ (packet φ ω δ)) (𝓝[>] 0) (𝓝 (bose (ω * RH.FlipTemperature.beta κ))) ∧
    Tendsto (fun δ => posPart (toU κ (packet φ ω δ)) / (kgForm (packet φ ω δ) (packet φ ω δ)).re) (𝓝[>] 0) (𝓝 (1 + bose (ω * RH.FlipTemperature.beta κ))) := by
  obtain ⟨A, B, hA, hB, h1, -, h3⟩ := hawking_limit hκ hω hφ hc h0
  have e : B = bose (ω * RH.FlipTemperature.beta κ) := h3.trans (bose_beta ω κ).symm
  refine ⟨(mode_thermal hω (beta_pos hκ)).2.1, e ▸ hB, ?_⟩
  rw [← e, show 1 + B = A by linarith]
  exact hA

/-- **On the rung `D` it is OpenAI's Bose occupation**, times the temperature, at the energy `ω − mΩ(D)`. -/
theorem thermal_eq_tail {D : ℝ} (hD : 2 < D) {ω m : ℝ} (h : 0 < ω - m * RH.HawkingRungs.omg D) :
    HasSum (fun k : ℕ => k * weight (ω - m * RH.HawkingRungs.omg D) (RH.FlipTemperature.beta (RH.HawkingRungs.kap D)) k)
      (RH.ChemicalPotential.hawkT D * OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.tail (RH.ChemicalPotential.hawkT D) (ω - m * RH.HawkingRungs.omg D)) := by
  rw [← RH.ChemicalPotential.hawking_number hD]
  have k := (mode_thermal h (beta_pos (RH.ChemicalPotential.kap_pos hD))).2.1
  rw [bose_beta, ← mul_div_assoc] at k
  exact k

/-- **A mode of the lattice at the flip temperature of a horizon has Hawking's mean number**, at the lattice's own frequency. -/
theorem lattice_mode_hawking {L : ℝ} (hL : 0 < L) (τ : ℝ) {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h0 : φ ≠ 0) :
    Tendsto (fun δ => meanNumber κ (packet φ (latW L τ n k) δ)) (𝓝[>] 0) (𝓝 (bose (latW L τ n k / RH.FlipTemperature.temp κ))) := by
  have hw : 0 < latW L τ n k := by simpa using latW_pos hL τ one_pos hk
  have h := (thermal_eq_hawking hκ hw hφ hc h0).2.1
  rwa [← RH.FlipTemperature.flipRate_eq_temp, div_div_eq_mul_div, div_one]

end RH.GravityLaw.RootIILimit.Planck

#print axioms RH.GravityLaw.RootIILimit.Planck.temp_beta
#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_bogoliubov
#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_eq_hawking
#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_eq_tail
#print axioms RH.GravityLaw.RootIILimit.Planck.lattice_mode_hawking
