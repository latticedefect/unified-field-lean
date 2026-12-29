import Vendor.Whole.Dec28.DensityFabric.GibbsDensity
import Vendor.Whole.Dec28.SerreLaw.JointLaw

/-!
# The Kohn–Sham equation for a family of states, with the interaction between two primes

Tom, 2026-12-28: "prove the Kohn–Sham equation with interaction between primes".

**Where the primes interact.** For one Hecke wave the primes do not interact: Hecke's relations make the joint law of the angles a
product (`TorusLaw.lean`), and the functional of `GibbsDensity.lean` is a sum over the primes. They interact in a family of
states, the network's eigenvectors at a level or the states of Hartnoll and Yang's level model: the gas of the family is a sum over
states of products over primes (`RH.ChemicalPotential.jointZ`), and its two potentials act on one another by the covariance of the
eigenvalues (`RH.ChemicalPotential.joint_response`). So the interacting system here is the family's joint density at two primes,
`famDensity α β r s θ φ = avg_a P_r(θ − α_a) P_s(φ − β_a)`, a mixture, not a product.

**Kohn and Sham's construction.** The reference system has no interaction: each prime alone, with the density the interacting
system gives it.
* `gibbs_general`: Gibbs's principle for any positive continuous density `g` of mass `2π` on the circle: `∫ q log(q/g) ≥ 0` over
  continuous trial densities of mass `2π`, with equality only at `q = g`.
* **`famDensity_marginal_left`**, `famDensity_marginal_right`: the interacting density's one-prime densities are
  `ksDensity α r θ = avg_a P_r(θ − α_a)`.
* `ksPot α r θ = −log avg_a e^{−v_a(θ)}`, the effective potential: minus the logarithm of the family's average Boltzmann factor,
  `v_a = extPot r α_a` the potential of the state `a` (`GibbsDensity.lean`).
* **`ks_equation`**: `ksDensity = (1 − r²) e^{−ksPot}`: the one-prime density is the Gibbs state of the effective potential.
* **`ks_minimizer`**: it is the unique minimiser of `∫ q (log q + ksPot)` over continuous trial densities of mass `2π`, with
  minimum `2π log(1 − r²)`, minus the log of the same neutral sector as for one state.
* **`ksPot_le_mean`**: `ksPot ≤ avg_a v_a`: the effective potential lies below the mean of the states' potentials, so the
  exchange–correlation potential `ksPot − avg_a v_a` is never positive (Jensen, the concavity of `log`).

**The interaction.**
* **`connected_correlation`**: `∫∫ cos θ cos φ (famDensity − ksDensity ⊗ ksDensity) = (2π)² r s Cov_a(cos α_a, cos β_a)`: the part
  of the interacting density that the Kohn–Sham system misses is, at the first harmonics, the covariance of the two primes'
  normalised eigenvalues over the family.
* **`covariance_eq_response`**: that covariance is `joint_response`, the mixed derivative of the logarithm of the family's gas at
  zero fugacity, over `4√q√r`.
* **`network_interaction_vanishes`**: on the supersingular networks at the levels for `qr` (`RH.SerreLaw.jointLaw`) the covariance of
  the joint eigenvalues at `q` and at `r` tends to `0`: in the level limit the interaction between the two primes goes away and the
  Kohn–Sham system becomes exact.

**What it teaches.** A family of states makes the primes interact, through the covariance of their eigenvalues, and the Kohn–Sham
system of independent primes reproduces every one-prime density exactly, in an effective potential that is the family's average
gas at the imaginary potential. The exchange–correlation potential is never positive. The interaction it leaves out is the
covariance, and on the networks Serre's joint law sends it to zero: as the level grows, the primes stop interacting. The minimum of
each prime's functional does not change: it is minus the log of the neutral sector, as for one wave.

**Triviality check.** The Kohn–Sham equation `ksDensity = (1 − r²) e^{−ksPot}` holds by the definition of `ksPot`, as Kohn and
Sham's potential is defined to reproduce the density; the content is that it is the average gas of the family, that the marginals
of the interacting density are exactly these densities, that the exchange–correlation potential is non-positive, and the form and
limit of the interaction: `connected_correlation` (iterated integrals of Poisson's kernel), `covariance_eq_response`
(`joint_response`), `network_interaction_vanishes` (`jointLaw` at `xy`, `x`, `y`, with the Plancherel mean `0`). Not here: the
interaction beyond the first harmonics; families other than the networks; a uniqueness statement for the joint density on the
two-torus.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Set MeasureTheory Filter Topology
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. Gibbs's principle for any positive density -/

/-- **Gibbs's principle on the circle**: for a positive continuous `g` of mass `2π` and every continuous trial density `q ≥ 0` of mass
`2π`, `∫ q log(q/g) ≥ 0`, with equality exactly when `q = g` on `[0, 2π]`. -/
theorem gibbs_general {g : ℝ → ℝ} (hg : Continuous g) (hgpos : ∀ θ, 0 < g θ)
    (hgmass : ∫ θ in (0 : ℝ)..2 * π, g θ = 2 * π) {q : ℝ → ℝ} (hq : Continuous q) (hq0 : ∀ θ, 0 ≤ q θ)
    (hmass : ∫ θ in (0 : ℝ)..2 * π, q θ = 2 * π) :
    0 ≤ ∫ θ in (0 : ℝ)..2 * π, (q θ * Real.log (q θ) - q θ * Real.log (g θ)) ∧
      ((∫ θ in (0 : ℝ)..2 * π, (q θ * Real.log (q θ) - q θ * Real.log (g θ))) = 0 ↔ EqOn q g (Icc 0 (2 * π))) := by
  have hπ := Real.pi_pos
  have hlg : Continuous fun θ => Real.log (g θ) := hg.log fun θ => (hgpos θ).ne'
  have hc1 : Continuous fun θ => q θ * Real.log (q θ) - q θ * Real.log (g θ) :=
    (Real.continuous_mul_log.comp hq).sub (hq.mul hlg)
  have hhc : Continuous fun θ => (q θ * Real.log (q θ) - q θ * Real.log (g θ)) - (q θ - g θ) := hc1.sub (hq.sub hg)
  have hh0 : ∀ θ, 0 ≤ (q θ * Real.log (q θ) - q θ * Real.log (g θ)) - (q θ - g θ) := fun θ =>
    sub_nonneg.2 (mul_log_sub_mul_log_ge (hq0 θ) (hgpos θ))
  have i1 : IntervalIntegrable (fun θ => q θ * Real.log (q θ) - q θ * Real.log (g θ)) volume 0 (2 * π) :=
    hc1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => q θ - g θ) volume 0 (2 * π) := (hq.sub hg).intervalIntegrable _ _
  have hdiff : ∫ θ in (0 : ℝ)..2 * π, (q θ - g θ) = 0 := by
    rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) (hg.intervalIntegrable _ _), hmass, hgmass, sub_self]
  have hint : ∫ θ in (0 : ℝ)..2 * π, (q θ * Real.log (q θ) - q θ * Real.log (g θ)) =
      ∫ θ in (0 : ℝ)..2 * π, ((q θ * Real.log (q θ) - q θ * Real.log (g θ)) - (q θ - g θ)) := by
    rw [intervalIntegral.integral_sub i1 i2, hdiff, sub_zero]
  rw [hint]
  refine ⟨intervalIntegral.integral_nonneg (by positivity) fun θ _ => hh0 θ, ⟨fun h0 => ?_, fun heq => ?_⟩⟩
  · have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by positivity)
      (Filter.Eventually.of_forall hh0) (hhc.intervalIntegrable _ _)).1 h0
    have hae' : (fun θ => (q θ * Real.log (q θ) - q θ * Real.log (g θ)) - (q θ - g θ)) =ᵐ[volume.restrict (Ioo 0 (2 * π))] 0 :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae
    have hzero := Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo hhc.continuousOn continuousOn_const
    have hIoo : EqOn q g (Ioo 0 (2 * π)) := fun θ hθ => by
      have h1 := hzero hθ
      simp only [Pi.zero_apply, sub_eq_zero] at h1
      exact (mul_log_sub_mul_log_eq_iff (hq0 θ) (hgpos θ)).1 h1
    refine hIoo.of_subset_closure hq.continuousOn hg.continuousOn Ioo_subset_Icc_self ?_
    rw [closure_Ioo (by positivity)]
  · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ hθ => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le (by positivity)] at hθ
    show (q θ * Real.log (q θ) - q θ * Real.log (g θ)) - (q θ - g θ) = 0
    rw [heq hθ]
    ring

/-! ## 2. The family's densities and the Kohn–Sham system -/

variable {A : Type*} [Fintype A] [Nonempty A]

theorem card_pos' : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos

/-- **The one-prime density of the family**: the average over the states of their densities at the prime. -/
def ksDensity (α : A → ℝ) (r θ : ℝ) : ℝ := (Fintype.card A : ℝ)⁻¹ * ∑ a, poissonK r (θ - α a)

/-- **The Kohn–Sham potential**: minus the logarithm of the family's average Boltzmann factor `e^{−v_a}`. -/
def ksPot (α : A → ℝ) (r θ : ℝ) : ℝ := -Real.log ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.exp (-extPot r (α a) θ))

/-- **The family's joint density at two primes**: `avg_a P_r(θ − α_a) P_s(φ − β_a)`. -/
def famDensity (α β : A → ℝ) (r s θ φ : ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, poissonK r (θ - α a) * poissonK s (φ - β a)

/-- The Kohn–Sham functional: `∫ q (log q + ksPot)`. -/
def ksFunctional (α : A → ℝ) (r : ℝ) (q : ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * π, (q θ * Real.log (q θ) + q θ * ksPot α r θ)

theorem poissonK_eq_exp {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a θ : ℝ) :
    poissonK r (θ - a) = (1 - r ^ 2) * Real.exp (-extPot r a θ) := by
  have hd := RH.PrimeLayer.denom_pos h0 h1 (θ - a)
  rw [Real.exp_neg, extPot, Real.exp_log hd]
  unfold poissonK
  rw [div_eq_mul_inv]

omit [Nonempty A] in
theorem continuous_ksDensity {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (α : A → ℝ) : Continuous (ksDensity α r) := by
  unfold ksDensity
  exact continuous_const.mul (continuous_finsetSum _ fun a _ =>
    (RH.PrimeLayer.continuous_poissonK h0 h1).comp (continuous_id.sub continuous_const))

theorem ksDensity_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (α : A → ℝ) (θ : ℝ) : 0 < ksDensity α r θ := by
  unfold ksDensity
  have : 0 < ∑ a, poissonK r (θ - α a) :=
    Finset.sum_pos (fun a _ => RH.DensityFunctional.poissonK_pos h0 h1 _) Finset.univ_nonempty
  have := card_pos' (A := A)
  positivity

theorem ksDensity_mass {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (α : A → ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, ksDensity α r θ = 2 * π := by
  have hc := card_pos' (A := A)
  unfold ksDensity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (f := fun a θ => poissonK r (θ - α a)) fun a _ =>
    ((RH.PrimeLayer.continuous_poissonK h0 h1).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _]
  simp only [RH.DensityFunctional.integral_poissonK_shift h0 h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The Kohn–Sham equation**: the family's one-prime density is the Gibbs state of the effective potential,
`ksDensity = (1 − r²) e^{−ksPot}`. -/
theorem ks_equation {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (α : A → ℝ) (θ : ℝ) :
    ksDensity α r θ = (1 - r ^ 2) * Real.exp (-ksPot α r θ) := by
  have hc := card_pos' (A := A)
  have hpos : 0 < (Fintype.card A : ℝ)⁻¹ * ∑ a, Real.exp (-extPot r (α a) θ) := by
    have : 0 < ∑ a, Real.exp (-extPot r (α a) θ) := Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
    positivity
  rw [ksPot, neg_neg, Real.exp_log hpos, ksDensity]
  simp only [poissonK_eq_exp h0 h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem log_ksDensity {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (α : A → ℝ) (θ : ℝ) :
    Real.log (ksDensity α r θ) = Real.log (1 - r ^ 2) - ksPot α r θ := by
  have hn : 0 < 1 - r ^ 2 := by nlinarith
  rw [ks_equation h0 h1, Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem continuous_ksPot {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (α : A → ℝ) : Continuous (ksPot α r) := by
  have hn : 0 < 1 - r ^ 2 := by nlinarith
  have e : ksPot α r = fun θ => Real.log (1 - r ^ 2) - Real.log (ksDensity α r θ) := by
    funext θ; rw [log_ksDensity h0 h1]; ring
  rw [e]
  exact continuous_const.sub ((continuous_ksDensity h0 h1 α).log fun θ => (ksDensity_pos h0 h1 α θ).ne')

/-- **The Kohn–Sham density is the unique minimiser**: every continuous trial density `q ≥ 0` of mass `2π` gives
`∫ q (log q + ksPot) ≥ 2π log(1 − r²)`, with equality exactly when `q` is the family's one-prime density on `[0, 2π]`. -/
theorem ks_minimizer {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (α : A → ℝ) {q : ℝ → ℝ} (hq : Continuous q) (hq0 : ∀ θ, 0 ≤ q θ)
    (hmass : ∫ θ in (0 : ℝ)..2 * π, q θ = 2 * π) :
    2 * π * Real.log (1 - r ^ 2) ≤ ksFunctional α r q ∧
      (ksFunctional α r q = 2 * π * Real.log (1 - r ^ 2) ↔ EqOn q (ksDensity α r) (Icc 0 (2 * π))) := by
  have hg := continuous_ksDensity h0 h1 α
  have hlg : Continuous fun θ => Real.log (ksDensity α r θ) := hg.log fun θ => (ksDensity_pos h0 h1 α θ).ne'
  have i1 : IntervalIntegrable (fun θ => q θ * Real.log (q θ) - q θ * Real.log (ksDensity α r θ)) volume 0 (2 * π) :=
    ((Real.continuous_mul_log.comp hq).sub (hq.mul hlg)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => q θ * Real.log (1 - r ^ 2)) volume 0 (2 * π) :=
    (hq.mul continuous_const).intervalIntegrable _ _
  have e : ksFunctional α r q =
      (∫ θ in (0 : ℝ)..2 * π, (q θ * Real.log (q θ) - q θ * Real.log (ksDensity α r θ))) + 2 * π * Real.log (1 - r ^ 2) := by
    have e1 : ksFunctional α r q = ∫ θ in (0 : ℝ)..2 * π,
        ((q θ * Real.log (q θ) - q θ * Real.log (ksDensity α r θ)) + q θ * Real.log (1 - r ^ 2)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      show q θ * Real.log (q θ) + q θ * ksPot α r θ = _
      rw [log_ksDensity h0 h1]
      ring
    rw [e1, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_mul_const, hmass]
  obtain ⟨hge, hiff⟩ := gibbs_general hg (ksDensity_pos h0 h1 α) (ksDensity_mass h0 h1 α) hq hq0 hmass
  rw [e]
  refine ⟨by linarith, ?_⟩
  rw [← hiff]
  constructor <;> intro h <;> linarith

/-- **The exchange–correlation potential is never positive**: the effective potential lies below the mean of the states'
potentials, `ksPot ≤ avg_a v_a` (the concavity of `log`). -/
theorem ksPot_le_mean (r : ℝ) (α : A → ℝ) (θ : ℝ) :
    ksPot α r θ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a, extPot r (α a) θ := by
  have hc := card_pos' (A := A)
  have hw : ∑ _a : A, (Fintype.card A : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ) (w := fun _ : A => (Fintype.card A : ℝ)⁻¹)
    (p := fun a => Real.exp (-extPot r (α a) θ)) (fun _ _ => by positivity) hw (fun a _ => Real.exp_pos _)
  simp only [smul_eq_mul, Real.log_exp] at h
  rw [ksPot]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have e : (Fintype.card A : ℝ)⁻¹ * ∑ a, -extPot r (α a) θ = -((Fintype.card A : ℝ)⁻¹ * ∑ a, extPot r (α a) θ) := by
    rw [Finset.sum_neg_distrib]; ring
  rw [e] at h
  linarith

/-! ## 3. The marginals of the interacting density -/

omit [Nonempty A] in
/-- **The interacting density's density at the first prime is the Kohn–Sham density.** -/
theorem famDensity_marginal_left {r s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (α β : A → ℝ) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, famDensity α β r s θ φ = 2 * π * ksDensity α r θ := by
  have hP : ∀ a, Continuous fun φ => poissonK s (φ - β a) := fun a =>
    (RH.PrimeLayer.continuous_poissonK hs0 hs1).comp (continuous_id.sub continuous_const)
  unfold famDensity ksDensity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (f := fun a φ => poissonK r (θ - α a) * poissonK s (φ - β a)) fun a _ =>
    ((hP a).const_smul (poissonK r (θ - α a))).intervalIntegrable _ _]
  rw [Finset.sum_congr rfl fun a _ => by
    rw [intervalIntegral.integral_const_mul, RH.DensityFunctional.integral_poissonK_shift hs0 hs1]]
  rw [← Finset.sum_mul]
  ring

omit [Nonempty A] in
/-- **The interacting density's density at the second prime is the Kohn–Sham density.** -/
theorem famDensity_marginal_right {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α β : A → ℝ) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, famDensity α β r s θ φ = 2 * π * ksDensity β s φ := by
  have hP : ∀ a, Continuous fun θ => poissonK r (θ - α a) := fun a =>
    (RH.PrimeLayer.continuous_poissonK hr0 hr1).comp (continuous_id.sub continuous_const)
  unfold famDensity ksDensity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (f := fun a θ => poissonK r (θ - α a) * poissonK s (φ - β a)) fun a _ =>
    ((hP a).mul continuous_const).intervalIntegrable _ _]
  rw [Finset.sum_congr rfl fun a _ => by
    rw [intervalIntegral.integral_mul_const, RH.DensityFunctional.integral_poissonK_shift hr0 hr1]]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ## 4. The interaction: the connected correlation is the covariance -/

omit [Nonempty A] in
theorem integral_sum_cos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (β c : A → ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, ∑ a, c a * (Real.cos φ * poissonK s (φ - β a)) =
      ∑ a, c a * (2 * π * s * Real.cos (β a)) := by
  have hP : ∀ a, Continuous fun φ => Real.cos φ * poissonK s (φ - β a) := fun a =>
    Real.continuous_cos.mul ((RH.PrimeLayer.continuous_poissonK hs0.le hs1).comp (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_finsetSum (f := fun a φ => c a * (Real.cos φ * poissonK s (φ - β a))) fun a _ =>
    ((hP a).const_smul (c a)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_const_mul, RH.DensityFunctional.integral_cos_shift hs0 hs1]

omit [Nonempty A] in
theorem integral_cos_ksDensity {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (β : A → ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, Real.cos φ * ksDensity β s φ = 2 * π * s * ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (β a)) := by
  have e : (fun φ => Real.cos φ * ksDensity β s φ) =
      fun φ => ∑ a, (Fintype.card A : ℝ)⁻¹ * (Real.cos φ * poissonK s (φ - β a)) := by
    funext φ
    rw [ksDensity, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [e, integral_sum_cos hs0 hs1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

omit [Nonempty A] in
/-- **The connected correlation is the covariance**: what the Kohn–Sham product misses of the interacting density, at the first
harmonics of the two primes, is `(2π)² r s` times the covariance over the family of the two normalised eigenvalues `cos α_a`,
`cos β_a`. -/
theorem connected_correlation {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) (α β : A → ℝ) :
    (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, Real.cos θ * Real.cos φ * famDensity α β r s θ φ) -
      (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, Real.cos θ * Real.cos φ * (ksDensity α r θ * ksDensity β s φ)) =
      (2 * π) ^ 2 * r * s * ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (α a) * Real.cos (β a) -
        ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (α a)) * ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (β a))) := by
  -- the interacting part
  have hinner : ∀ θ, ∫ φ in (0 : ℝ)..2 * π, Real.cos θ * Real.cos φ * famDensity α β r s θ φ =
      ∑ a, ((Fintype.card A : ℝ)⁻¹ * (2 * π * s * Real.cos (β a))) * (Real.cos θ * poissonK r (θ - α a)) := by
    intro θ
    have e : (fun φ => Real.cos θ * Real.cos φ * famDensity α β r s θ φ) =
        fun φ => ∑ a, ((Fintype.card A : ℝ)⁻¹ * (Real.cos θ * poissonK r (θ - α a))) * (Real.cos φ * poissonK s (φ - β a)) := by
      funext φ
      rw [famDensity, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e, integral_sum_cos hs0 hs1]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h1 : (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, Real.cos θ * Real.cos φ * famDensity α β r s θ φ) =
      ∑ a, ((Fintype.card A : ℝ)⁻¹ * (2 * π * s * Real.cos (β a))) * (2 * π * r * Real.cos (α a)) := by
    rw [intervalIntegral.integral_congr fun θ _ => hinner θ, integral_sum_cos hr0 hr1]
  -- the Kohn–Sham part
  have h2 : (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, Real.cos θ * Real.cos φ * (ksDensity α r θ * ksDensity β s φ)) =
      (2 * π * r * ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (α a))) *
        (2 * π * s * ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (β a))) := by
    have hin : ∀ θ, ∫ φ in (0 : ℝ)..2 * π, Real.cos θ * Real.cos φ * (ksDensity α r θ * ksDensity β s φ) =
        (2 * π * s * ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (β a))) * (Real.cos θ * ksDensity α r θ) := by
      intro θ
      have e : (fun φ => Real.cos θ * Real.cos φ * (ksDensity α r θ * ksDensity β s φ)) =
          fun φ => (Real.cos θ * ksDensity α r θ) * (Real.cos φ * ksDensity β s φ) := by
        funext φ; ring
      rw [e, intervalIntegral.integral_const_mul, integral_cos_ksDensity hs0 hs1]
      ring
    rw [intervalIntegral.integral_congr fun θ _ => hin θ, intervalIntegral.integral_const_mul,
      integral_cos_ksDensity hr0 hr1]
    ring
  have e3 : ∑ a, (Fintype.card A : ℝ)⁻¹ * (2 * π * s * Real.cos (β a)) * (2 * π * r * Real.cos (α a)) =
      (2 * π) ^ 2 * r * s * ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (α a) * Real.cos (β a)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2, e3]
  ring

/-- **The covariance is the gas's response**: with `λ_a = 2√q cos α_a`, `μ_a = 2√r cos β_a`, the covariance of `cos α`, `cos β` over
the family is `joint_response` (the mixed derivative of the logarithm of the family's two-prime gas at zero fugacity) over `4√q√r`. -/
theorem covariance_eq_response {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (α β : A → ℝ) :
    (Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (α a) * Real.cos (β a) -
        ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (α a)) * ((Fintype.card A : ℝ)⁻¹ * ∑ a, Real.cos (β a)) =
      deriv (fun u => deriv (fun v => Real.log (RH.ChemicalPotential.jointZ (fun a => 2 * √q * Real.cos (α a))
        (fun a => 2 * √r * Real.cos (β a)) q r u v)) 0) 0 / (4 * √q * √r) := by
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hc := card_pos' (A := A)
  rw [RH.ChemicalPotential.joint_response]
  have e1 : ∑ a, 2 * √q * Real.cos (α a) * (2 * √r * Real.cos (β a)) = 4 * √q * √r * ∑ a, Real.cos (α a) * Real.cos (β a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, 2 * √q * Real.cos (α a) = 2 * √q * ∑ a, Real.cos (α a) := by rw [Finset.mul_sum]
  have e3 : ∑ a, 2 * √r * Real.cos (β a) = 2 * √r * ∑ a, Real.cos (β a) := by rw [Finset.mul_sum]
  rw [e1, e2, e3]
  field_simp
  ring

/-! ## 5. On the networks the interaction goes away -/

theorem planch_cos_zero {q : ℝ} (hq : 1 < q) : ∫ θ in (0 : ℝ)..π, Real.cos θ * RH.HeckeAngleLaw.plancherel q θ = 0 := by
  have h := RH.HeckeAngleLaw.average_heckePow hq 1
  simp only [RH.BoostRotation.heckePow, Nat.not_even_one, if_false] at h
  have hs : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have e : (fun θ => 2 * √q * Real.cos θ * RH.HeckeAngleLaw.plancherel q θ) =
      fun θ => (2 * √q) * (Real.cos θ * RH.HeckeAngleLaw.plancherel q θ) := by
    funext θ; ring
  rw [e, intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by positivity)

/-- **The covariance tends to `0` under a joint law of independent Serre laws**: if the averages of every continuous `f` of the
normalised eigenvalues tend to the product of the two Plancherel laws, the covariance of `x` and `y` tends to `0`. -/
theorem covariance_tendsto_zero {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x y : ∀ j, ι j → ℝ) {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    (hlim : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, f (x j i, y j i)) atTop (𝓝 (RH.SerreLaw.jointPlanch q r f))) :
    Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, x j i * y j i -
      ((Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, x j i) * ((Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, y j i)) atTop (𝓝 0) := by
  have hpq := RH.PastExtremal.plancherel_continuous hq
  have hpr := RH.PastExtremal.plancherel_continuous hr
  have hxy : RH.SerreLaw.jointPlanch q r (fun z => z.1 * z.2) = 0 := by
    unfold RH.SerreLaw.jointPlanch RH.SerreLaw.innerPl
    have e : ∀ θ, (∫ φ in (0 : ℝ)..π, Real.cos θ * Real.cos φ * RH.HeckeAngleLaw.plancherel r φ) = 0 := fun θ => by
      have e1 : (fun φ => Real.cos θ * Real.cos φ * RH.HeckeAngleLaw.plancherel r φ) =
          fun φ => Real.cos θ * (Real.cos φ * RH.HeckeAngleLaw.plancherel r φ) := by funext φ; ring
      rw [e1, intervalIntegral.integral_const_mul, planch_cos_zero hr, mul_zero]
    simp only [e, zero_mul, intervalIntegral.integral_zero]
  have hx : RH.SerreLaw.jointPlanch q r (fun z => z.1) = 0 := by
    unfold RH.SerreLaw.jointPlanch RH.SerreLaw.innerPl
    have e : ∀ θ, (∫ φ in (0 : ℝ)..π, Real.cos θ * RH.HeckeAngleLaw.plancherel r φ) = Real.cos θ := fun θ => by
      rw [intervalIntegral.integral_const_mul, RH.HeckeAngleLaw.plancherel_mass hr, mul_one]
    simp only [e]
    exact planch_cos_zero hq
  have hy : RH.SerreLaw.jointPlanch q r (fun z => z.2) = 0 := by
    unfold RH.SerreLaw.jointPlanch RH.SerreLaw.innerPl
    simp only [planch_cos_zero hr, zero_mul, intervalIntegral.integral_zero]
  have t1 := hlim (fun z => z.1 * z.2) (continuous_fst.mul continuous_snd)
  have t2 := hlim (fun z => z.1) continuous_fst
  have t3 := hlim (fun z => z.2) continuous_snd
  rw [hxy] at t1
  rw [hx] at t2
  rw [hy] at t3
  have := t1.sub (t2.mul t3)
  simpa using this

section Networks

open Matrix ModularCurve RH.PastExtremal RH.GapSurvival RH.BoostRotation YangMills RH.PastExtremal.HeckeMatrix
  RH.PastExtremal.SupersingularSerre RH.SerreLaw

/-- **On the supersingular networks the interaction between two primes goes away**: for primes `q ≠ r`, on the networks at the
levels for `qr`, the covariance over the joint eigenvectors of the normalised eigenvalues at `q` and at `r` tends to `0`. -/
theorem network_interaction_vanishes (q r : Nat.Primes) (hqr : (q : ℕ) ≠ r) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    ∃ (Fq Fr : ∀ j, HalfStepFamily (vert ((q : ℕ) * r) j))
      (u : ∀ j, OrthonormalBasis (vert ((q : ℕ) * r) j) ℝ (EuclideanSpace ℝ (vert ((q : ℕ) * r) j)))
      (x y : ∀ j, vert ((q : ℕ) * r) j → ℝ),
      (∀ j, (Fq j).q = q ∧ (Fr j).q = r ∧ (Fq j).Ramanujan ∧ (Fr j).Ramanujan ∧
        cntMat (Fq j) = ssStep ((q : ℕ) * r) q j ∧ cntMat (Fr j) = ssStep ((q : ℕ) * r) r j) ∧
      (∀ j a, symStep (Fq j) *ᵥ ⇑(u j a) = (2 * √((q : ℕ) : ℝ) * x j a) • ⇑(u j a) ∧
        symStep (Fr j) *ᵥ ⇑(u j a) = (2 * √((r : ℕ) : ℝ) * y j a) • ⇑(u j a)) ∧
      Tendsto (fun j => (Fintype.card (vert ((q : ℕ) * r) j) : ℝ)⁻¹ * ∑ a, x j a * y j a -
        ((Fintype.card (vert ((q : ℕ) * r) j) : ℝ)⁻¹ * ∑ a, x j a) *
          ((Fintype.card (vert ((q : ℕ) * r) j) : ℝ)⁻¹ * ∑ a, y j a)) atTop (𝓝 0) := by
  obtain ⟨Fq, Fr, u, x, y, h1, h2, h3⟩ := jointLaw q r hqr
  have hq : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have hr : (1 : ℝ) < (r : ℕ) := by exact_mod_cast r.2.one_lt
  exact ⟨Fq, Fr, u, x, y, h1, h2, covariance_tendsto_zero x y hq hr h3⟩

end Networks

end RH.DensityFabric
