import OAI.NumberTheory.BSD.RADCOM.ST.Sigma
import OAI.NumberTheory.BSD.RADCOM.ST.Trace
import OAI.NumberTheory.BSD.RADCOM.ST.Full
import OAI.NumberTheory.BSD.RADCOM.ST.PNT

/-!
# CurveSatoTate.Window: the primes' Frobenius phases in log windows

OpenAI's rank proof (`Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM/ST/`) carries, for an elliptic curve, a system of unit quaternions
`R.h p ω` at the good primes with real part `a_p/(2√p)` (`Rotation.Trace`), and proves that on the window `log p ∈ n + (·)`, weighted by
`log p/p`, the pairs `(log p − n, R.h p ω)` tend vaguely to Lebesgue measure times Haar measure on the closed group `G` they generate
(`Rotation.Haar`). Here that law is read on functions of `a_p` alone, with no hypothesis beyond the three properties:

* **`window_law`**: for every continuous `φ`, `Σ_{n < log p ≤ n + 1} (log p/p) φ(a_p/(2√p)) → ∫_G φ(re g) dg`.
* **`moment_full`**: on a full group (`QGroup.Full`) `∫_G (re g)² dg = 1/4`.
* **`window_square`**: so, on a full group, `Σ_{n < log p ≤ n + 1} (log p/p) (a_p²/p − 1) → 0`.

`G` full does not make `G` all of `SU(2)`: the normaliser of a circle is full too, which is where the curves with complex multiplication
are. The second moment is the same for both, and it is what the prime number theorem for the symmetric square needs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveSatoTate

open MeasureTheory Filter Topology Set
open scoped Quaternion RealInnerProductSpace
open OAI.NumberTheory.BSD.RADCOM

/-! ## On a full group the second moment of the real part is `1/4` -/

/-- **`∫_G (re g)² dg = 1/4` on a full group.** -/
theorem moment_full {G : QGroup} (h : G.Full) : ∫ g : G, (g : ℍ).re ^ 2 ∂G.haar = 1 / 4 := by
  have hint : Integrable (fun g : G => ⟪(g : ℍ), (1 : ℍ)⟫ • (g : ℍ)) G.haar :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hc : ⟪(1 : ℍ), ∫ g : G, ⟪(g : ℍ), (1 : ℍ)⟫ • (g : ℍ) ∂G.haar⟫ = ⟪(1 : ℍ), (4⁻¹ : ℝ) • (1 : ℍ)⟫ := by
    rw [h.cov 1]
  rw [← integral_inner hint] at hc
  simp only [real_inner_smul_right, Quaternion.inner_def, star_one, mul_one, one_mul,
    Quaternion.re_star, Quaternion.re_one] at hc
  calc ∫ g : G, (g : ℍ).re ^ 2 ∂G.haar = ∫ g : G, (g : ℍ).re * (g : ℍ).re ∂G.haar := by simp_rw [pow_two]
    _ = 1 / 4 := by rw [hc]; norm_num

/-! ## The window law -/

section

variable {B : EvalBase} {G : QGroup} {R : Rotation B G} {a : Nat.Primes → ℤ}

/-- The window `0 < t ≤ 1` in the phase space. -/
def unitBand (G : QGroup) : Set (Z G) := Z.t ⁻¹' Ioc 0 1

theorem measurableSet_unitBand : MeasurableSet (unitBand G) := Z.measurable_t measurableSet_Ioc

theorem unitBand_subset : unitBand G ⊆ {z : Z G | z.t ∈ Icc 0 1} := fun _ hz => Ioc_subset_Icc_self hz

theorem isCompact_band : IsCompact {z : Z G | z.t ∈ Icc (0 : ℝ) 1} := Z.isCompact_t isCompact_Icc

theorem isBounded_unitBand : Bornology.IsBounded (unitBand G) :=
  isCompact_band.isBounded.subset unitBand_subset

theorem frontier_unitBand : kappa G (frontier (unitBand G)) = 0 := by
  have hsub : frontier (unitBand G) ⊆ Z.t ⁻¹' ({0, 1} : Set ℝ) := by
    refine (Z.continuous_t.frontier_preimage_subset _).trans ?_
    rw [frontier_Ioc zero_lt_one]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply Z.measurable_t (((finite_singleton 1).insert 0).measurableSet), kappa_time.map_eq]
  exact ((finite_singleton 1).insert 0).measure_zero _

/-- At a site the test function is the one of `a_p`. -/
theorem trace_re (tr : R.Trace a) (p : B.good) (ω : B.Ω p) :
    (R.h p ω : ℍ).re = (a p : ℝ) / (2 * Real.sqrt p.val.val) := by
  have hp : (0 : ℝ) < Real.sqrt p.val.val := Real.sqrt_pos.2 (by exact_mod_cast p.val.property.pos)
  rw [← tr p ω]
  field_simp

/-- **The window integral is a sum over the primes of the window**, once they are all good. -/
theorem setIntegral_window (tr : R.Trace a) {φ : ℝ → ℝ} (hφ : Continuous φ) {n : ℝ}
    (hn : ∀ p ∈ logWindow n (Ioc 0 1), p ∈ B.good) :
    ∫ z in unitBand G, φ (z.g : ℍ).re ∂(R.window n) =
      ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * φ ((a p : ℝ) / (2 * Real.sqrt p.val)) := by
  classical
  have hf : Continuous fun z : Z G => φ (z.g : ℍ).re := by fun_prop
  have hint : Integrable ((unitBand G).indicator fun z : Z G => φ (z.g : ℍ).re) (R.window n) := by
    rw [integrable_indicator_iff measurableSet_unitBand]
    exact (hf.continuousOn.integrableOn_compact isCompact_band).mono_set unitBand_subset
  rw [← integral_indicator measurableSet_unitBand, R.integral_window hint]
  let F : Nat.Primes → ℝ := fun p =>
    if p ∈ logWindow n (Ioc 0 1) then pWeight p * φ ((a p : ℝ) / (2 * Real.sqrt p.val)) else 0
  have hterm : ∀ p : B.good, pWeight p.val * ∫ ω, (unitBand G).indicator (fun z : Z G => φ (z.g : ℍ).re)
      (R.θ n ⟨p, ω⟩) ∂(B.μ p) = F p.val := by
    intro p
    have hval : ∀ ω, (unitBand G).indicator (fun z : Z G => φ (z.g : ℍ).re) (R.θ n ⟨p, ω⟩) =
        if p.val ∈ logWindow n (Ioc 0 1) then φ ((a p : ℝ) / (2 * Real.sqrt p.val.val)) else 0 := by
      intro ω
      by_cases hw : p.val ∈ logWindow n (Ioc 0 1)
      · have hm : R.θ n ⟨p, ω⟩ ∈ unitBand G := by
          show (R.θ n ⟨p, ω⟩).t ∈ Ioc 0 1
          rw [Rotation.θ_t]
          exact (mem_logWindow bddAbove_Ioc).1 hw
        rw [indicator_of_mem hm, if_pos hw, Rotation.θ_g, trace_re tr]
      · have hm : R.θ n ⟨p, ω⟩ ∉ unitBand G := by
          intro h
          apply hw
          refine (mem_logWindow bddAbove_Ioc).2 ?_
          have h' : (R.θ n ⟨p, ω⟩).t ∈ Ioc 0 1 := h
          rwa [Rotation.θ_t] at h'
        rw [indicator_of_notMem hm, if_neg hw]
    simp only [hval, integral_const, probReal_univ, smul_eq_mul, one_mul, F]
    split_ifs <;> simp
  simp_rw [hterm]
  have supp : Function.support F ⊆ B.good := fun p hp => by
    by_contra hg
    apply hp
    simp only [F]
    rw [if_neg (fun hw => hg (hn p hw))]
  rw [tsum_subtype_eq_of_support_subset supp, tsum_eq_sum (s := logWindow n (Ioc 0 1))]
  · exact Finset.sum_congr rfl fun p hp => if_pos hp
  · intro p hp
    exact if_neg hp

/-- The limit: Lebesgue measure of `(0, 1]` times the Haar mean. -/
theorem setIntegral_kappa {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ z in unitBand G, φ (z.g : ℍ).re ∂(kappa G) = ∫ g : G, φ (g : ℍ).re ∂G.haar := by
  have hf : Continuous fun z : Z G => φ (z.g : ℍ).re := by fun_prop
  have hint : Integrable ((unitBand G).indicator fun z : Z G => φ (z.g : ℍ).re) (kappa G) := by
    rw [integrable_indicator_iff measurableSet_unitBand]
    exact (hf.continuousOn.integrableOn_compact isCompact_band).mono_set unitBand_subset
  rw [← integral_indicator measurableSet_unitBand, integral_kappa hint]
  have hin : ∀ t : ℝ, ∫ g : G, (unitBand G).indicator (fun z : Z G => φ (z.g : ℍ).re) ⟨t, g⟩ ∂G.haar =
      (Ioc (0 : ℝ) 1).indicator (fun _ => ∫ g : G, φ (g : ℍ).re ∂G.haar) t := by
    intro t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem ht (fun _ => ∫ g : G, φ (g : ℍ).re ∂G.haar)]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      exact indicator_of_mem (show (⟨t, g⟩ : Z G) ∈ unitBand G from ht) _
    · rw [indicator_of_notMem ht (fun _ => ∫ g : G, φ (g : ℍ).re ∂G.haar)]
      refine (integral_congr_ae (Eventually.of_forall fun g => ?_)).trans (integral_zero _ _)
      exact indicator_of_notMem (show (⟨t, g⟩ : Z G) ∉ unitBand G from ht) _
  simp_rw [hin]
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc, sub_zero,
    max_eq_left zero_le_one, one_smul]

/-- **The window law of the Frobenius phases**, for every continuous function of `a_p/(2√p)`. -/
theorem window_law (haar : R.Haar) (tr : R.Trace a) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n : ℝ => ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * φ ((a p : ℝ) / (2 * Real.sqrt p.val)))
      atTop (𝓝 (∫ g : G, φ (g : ℍ).re ∂G.haar)) := by
  have hf : Continuous fun z : Z G => φ (z.g : ℍ).re := by fun_prop
  have hlim := VagueTendsto.setIntegral (μ := R.window) (ν := kappa G) haar measurableSet_unitBand
    isBounded_unitBand frontier_unitBand hf
  rw [setIntegral_kappa hφ] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_logWindow bddBelow_Ioc (show ∀ᶠ p in cofinite, p ∈ B.good from B.cofinite)] with n hn
  exact setIntegral_window tr hφ hn

/-- **The second moment in every window**: on a full group, `Σ_{n < log p ≤ n+1} (log p/p)(a_p²/p − 1) → 0`. -/
theorem window_square (hG : G.Full) (haar : R.Haar) (tr : R.Trace a) :
    Tendsto (fun n : ℝ => ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * ((a p : ℝ) ^ 2 / p.val - 1)) atTop (𝓝 0) := by
  have h := window_law haar tr (φ := fun u => 4 * u ^ 2 - 1) (by fun_prop)
  have hval : ∫ g : G, (4 * (g : ℍ).re ^ 2 - 1) ∂G.haar = 0 := by
    have hi : Integrable (fun g : G => (g : ℍ).re ^ 2) G.haar :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    rw [integral_sub (hi.const_mul 4) (integrable_const 1), integral_const_mul, moment_full hG,
      integral_const, probReal_univ, one_smul]
    norm_num
  rw [hval] at h
  refine h.congr fun n => Finset.sum_congr rfl fun p _ => ?_
  have hp : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hs : Real.sqrt (p.val : ℝ) ^ 2 = p.val := Real.sq_sqrt hp.le
  congr 1
  rw [div_pow, mul_pow, hs]
  field_simp
  ring

end

end RH.CurveSatoTate
