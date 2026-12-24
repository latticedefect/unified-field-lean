import Vendor.Whole.Dec22.YangMillsTheta.GenusGlue
import Vendor.Whole.Dec22.YangMillsTheta.LatticeZeta

/-!
# The area transform of Yang–Mills in genus `g` is `ζ(2s + 2g − 2)`

`genusHeat g t = e^{−t} ymGenus g t = ∑_{n ≥ 1} n^{2−2g} e^{−n² t}`: the continuum SU(2) gauge theory on the closed surface of genus `g`
(`RH.YangMillsTheta.tendsto_genus`, the limit of the lattice glued from plaquettes and handles), with the vacuum energy put back.

* **`mellin_ymGenus`**: its transform in the area is `Γ(s) ζ(2s + 2g − 2)`, where the integral converges; with one unit of 't Hooft flux
  (`mellin_ymGenusTwisted`) the factor `1 − 2^{3−2g−2s}` at the prime 2 appears. Each handle moves the argument of `ζ` by 2.
* **`genus_continuation`**: `genusXi g s = Γ(s) ζ(2s + 2g − 2)` is the only analytic continuation of the transform to the plane without its poles
  `3/2 − g, 0, −1, −2, …`.
* **`riemannHypothesis_iff_genus`**: for each `g`, `RiemannHypothesis` holds exactly when that continuation vanishes in the strip
  `1 − g < Re s < 3/2 − g` only on `Re s = 5/4 − g`. **`genus_zeros_on_line`**: it does, for any continuation.
* **`tendsto_zero_area`**: for `g ≥ 2` the theory has a finite limit at zero area, `ζ(2g − 2)`; in genus two it is `π²/6`.

Why it is here: it carries `RH.YangMillsTheta.ymTorus_zeros_on_line` from the torus to every closed surface that the flux glues. The zeros are
on the line by `RH.riemann_hypothesis`, not by an argument from the gauge theory.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YangMillsTheta

open Real Filter Topology Set MeasureTheory

/-- The continuum theory in genus `g` with the Casimir shifted from `n² − 1` to `n²`. -/
def genusHeat (g : ℕ) (t : ℝ) : ℝ := rexp (-t) * ymGenus g t

/-- The same with one unit of flux. -/
def genusHeatTwisted (g : ℕ) (t : ℝ) : ℝ := rexp (-t) * ymGenusTwisted g t

theorem summable_genus (g : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) * (k + 2)) * t) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (summable_dim_sq ht)
  refine mul_le_mul (dim_euler_le g k) ?_ (exp_pos _).le (by positivity)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg (mul_nonneg hk hk) ht.le, mul_nonneg hk ht.le]

theorem hasSum_genusHeat (g : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) + 1) ^ 2 * t)) (genusHeat g t) := by
  refine ((summable_genus g ht).hasSum.mul_left (rexp (-t))).congr_fun fun k => ?_
  rw [← shift k t]; ring

theorem hasSum_genusHeatTwisted (g : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (-1) ^ k * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) + 1) ^ 2 * t)) (genusHeatTwisted g t) := by
  have hs : Summable fun k : ℕ => (-1) ^ k * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) * (k + 2)) * t) := by
    refine Summable.of_norm ((summable_genus g ht).congr fun k => ?_)
    rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (hs.hasSum.mul_left (rexp (-t))).congr_fun fun k => ?_
  rw [← shift k t]; ring

/-! ## The transform -/

/-- One term: a handle moves the exponent by 2. -/
theorem genus_term (g k : ℕ) (s : ℂ) :
    ((k : ℂ) + 1) ^ (2 - 2 * (g : ℤ)) / (((((k : ℝ) + 1) ^ 2 : ℝ)) : ℂ) ^ s = 1 / ((k : ℂ) + 1) ^ (2 * s + 2 * g - 2) := by
  have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [sq_cpow, show 2 * s + 2 * (g : ℂ) - 2 = 2 * s - ((2 - 2 * (g : ℤ) : ℤ) : ℂ) by push_cast; ring, Complex.cpow_sub _ _ h1, Complex.cpow_intCast,
    one_div_div]

theorem summable_genus_rpow (g : ℕ) {σ : ℝ} (hσ : 3 / 2 < σ + g) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) / (((k : ℝ) + 1) ^ 2) ^ σ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (show 1 < 2 * σ + 2 * g - 2 by linarith))
  refine h.congr fun k => ?_
  have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e : 2 * σ + 2 * (g : ℝ) - 2 = 2 * σ - ((2 - 2 * (g : ℤ) : ℤ) : ℝ) := by push_cast; ring
  push_cast
  rw [e, Real.rpow_sub h0, Real.rpow_intCast, ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul h0.le, one_div_div]
  norm_num

/-- **The area transform in genus `g` is `Γ(s) ζ(2s + 2g − 2)`.** -/
theorem mellin_ymGenus (g : ℕ) {s : ℂ} (h0 : 0 < s.re) (hs : 3 / 2 < s.re + g) :
    mellin (fun t => (genusHeat g t : ℂ)) s = Complex.Gamma s * riemannZeta (2 * s + 2 * g - 2) := by
  have hz : 1 < (2 * s + 2 * (g : ℂ) - 2).re := by simp; linarith
  have h := hasSum_mellin (a := fun k : ℕ => ((k : ℂ) + 1) ^ (2 - 2 * (g : ℤ))) (p := fun k : ℕ => ((k : ℝ) + 1) ^ 2)
    (F := fun t => (genusHeat g t : ℂ)) (fun k => Or.inr (by positivity)) h0
    (fun t ht => by simpa using Complex.hasSum_ofReal.2 (hasSum_genusHeat g ht))
    ((summable_genus_rpow g hs).congr fun k => by
      rw [norm_zpow, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)])
  refine h.unique (((hasSum_zeta hz).mul_left (Complex.Gamma s)).congr_fun fun k => ?_)
  rw [mul_div_assoc, genus_term]

/-- **With one unit of flux** the transform gains the factor `1 − 2^{1−(2s+2g−2)}` at the prime 2. -/
theorem mellin_ymGenusTwisted (g : ℕ) {s : ℂ} (h0 : 0 < s.re) (hs : 3 / 2 < s.re + g) :
    mellin (fun t => (genusHeatTwisted g t : ℂ)) s =
      (1 - 2 ^ (1 - (2 * s + 2 * g - 2))) * (Complex.Gamma s * riemannZeta (2 * s + 2 * g - 2)) := by
  have hz : 1 < (2 * s + 2 * (g : ℂ) - 2).re := by simp; linarith
  have h := hasSum_mellin (a := fun k : ℕ => (-1) ^ k * ((k : ℂ) + 1) ^ (2 - 2 * (g : ℤ))) (p := fun k : ℕ => ((k : ℝ) + 1) ^ 2)
    (F := fun t => (genusHeatTwisted g t : ℂ)) (fun k => Or.inr (by positivity)) h0
    (fun t ht => by simpa using Complex.hasSum_ofReal.2 (hasSum_genusHeatTwisted g ht))
    ((summable_genus_rpow g hs).congr fun k => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)])
  rw [mul_left_comm]
  refine h.unique (((hasSum_eta hz).mul_left (Complex.Gamma s)).congr_fun fun k => ?_)
  have := genus_term g k s
  rw [mul_div_assoc, mul_div_assoc, this]; ring

/-! ## The continuation and its zeros -/

/-- The continuation of the area transform in genus `g`. -/
def genusXi (g : ℕ) (s : ℂ) : ℂ := Complex.Gamma s * riemannZeta (2 * s + 2 * g - 2)

/-- The plane without the poles of `genusXi g`. -/
def genusDomain (g : ℕ) : Set ℂ := ({(3 / 2 - g : ℂ)} ∪ range fun n : ℕ => -(n : ℂ))ᶜ

theorem mem_genusDomain {g : ℕ} {s : ℂ} : s ∈ genusDomain g ↔ s ≠ 3 / 2 - g ∧ ∀ n : ℕ, s ≠ -(n : ℂ) := by
  simp [genusDomain, not_or, eq_comm]

theorem isOpen_genusDomain (g : ℕ) : IsOpen (genusDomain g) := by
  refine (isClosed_singleton.union ?_).isOpen_compl
  have h := ((Homeomorph.neg ℂ).isClosedEmbedding.comp (Complex.isometry_ofReal.isClosedEmbedding.comp Nat.isClosedEmbedding_coe_real)).isClosed_range
  simpa [Function.comp_def] using h

theorem isPreconnected_genusDomain (g : ℕ) : IsPreconnected (genusDomain g) :=
  (((countable_singleton _).union (countable_range _)).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected

theorem differentiableOn_genusXi (g : ℕ) : DifferentiableOn ℂ (genusXi g) (genusDomain g) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_genusDomain.1 hs
  refine DifferentiableAt.differentiableWithinAt ((Complex.differentiableAt_Gamma s h2).mul ?_)
  have hne : 2 * s + 2 * (g : ℂ) - 2 ≠ 1 := fun h => h1 (by linear_combination h / 2)
  exact DifferentiableAt.comp s (differentiableAt_riemannZeta hne) (by fun_prop)

/-- **The continuation is unique**: a function analytic away from the poles that is the area transform where the integral converges is
`Γ(s) ζ(2s + 2g − 2)`. -/
theorem genus_continuation (g : ℕ) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (genusDomain g))
    (h : ∀ s : ℂ, 0 < s.re → 3 / 2 < s.re + g → Φ s = mellin (fun t => (genusHeat g t : ℂ)) s) : EqOn Φ (genusXi g) (genusDomain g) := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h2 : (2 : ℂ) ∈ genusDomain g := by
    refine mem_genusDomain.2 ⟨fun h => ?_, fun n h => ?_⟩
    · have := congrArg Complex.re h; simp at this; linarith
    · have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (hΦ.analyticOnNhd (isOpen_genusDomain g)).eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_genusXi g).analyticOnNhd (isOpen_genusDomain g)) (isPreconnected_genusDomain g) h2 ?_
  have hU : {s : ℂ | 3 / 2 < s.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with s hs
  have hs' : 3 / 2 < s.re := hs
  rw [h s (by linarith) (by linarith), mellin_ymGenus g (by linarith) (by linarith)]; rfl

theorem strip_mem_genusDomain {g : ℕ} {s : ℂ} (h0 : 1 - g < s.re) (h1 : s.re < 3 / 2 - g) : s ∈ genusDomain g := by
  refine mem_genusDomain.2 ⟨fun h => ?_, fun n h => ?_⟩
  · have := congrArg Complex.re h; simp at this; linarith
  · have := congrArg Complex.re h
    simp at this
    rw [this] at h0 h1
    have h3 : (2 * n : ℝ) < 2 * g - 2 := by linarith
    have h4 : (2 * g : ℝ) - 3 < 2 * n := by linarith
    have h3' : (2 * n : ℤ) < 2 * g - 2 := by exact_mod_cast h3
    have h4' : (2 * g : ℤ) - 3 < 2 * n := by exact_mod_cast h4
    omega

/-- **RH, stated on the gauge theory in genus `g`.** -/
theorem riemannHypothesis_iff_genus (g : ℕ) : RiemannHypothesis ↔
    ∀ s : ℂ, 1 - g < s.re → s.re < 3 / 2 - g → genusXi g s = 0 → s.re = 5 / 4 - g := by
  have hre : ∀ s : ℂ, (2 * s + 2 * (g : ℂ) - 2).re = 2 * s.re + 2 * g - 2 := fun s => by simp
  constructor
  · intro hRH s h0 h1 hz
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero (mem_genusDomain.1 (strip_mem_genusDomain h0 h1)).2
    have h := hRH _ ((mul_eq_zero.1 hz).resolve_left hG) ?_ ?_
    · rw [hre] at h; linarith
    · rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      rw [hre] at this
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro h'
      have := congrArg Complex.re h'
      rw [hre] at this
      simp at this
      linarith
  · intro H
    refine RH.riemann_hypothesis_of_zeta_ne_zero fun w hw hz => ?_
    rcases le_or_gt 1 w.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1 hz
    · have hr : ((w + 2 - 2 * g) / 2 : ℂ).re = w.re / 2 + 1 - g := by
        rw [show ((w + 2 - 2 * g) / 2 : ℂ) = w / 2 + 1 - g by ring]; simp
      have h := H ((w + 2 - 2 * g) / 2) (by rw [hr]; linarith) (by rw [hr]; linarith) (by
        rw [genusXi, show 2 * ((w + 2 - 2 * g) / 2) + 2 * (g : ℂ) - 2 = w by ring, hz, mul_zero])
      rw [hr] at h
      linarith

/-- **The zeros in genus `g` are on one line**, for any analytic continuation of the area transform. -/
theorem genus_zeros_on_line (g : ℕ) {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (genusDomain g))
    (h : ∀ s : ℂ, 0 < s.re → 3 / 2 < s.re + g → Φ s = mellin (fun t => (genusHeat g t : ℂ)) s) {s : ℂ} (h0 : 1 - g < s.re)
    (h1 : s.re < 3 / 2 - g) (hz : Φ s = 0) : s.re = 5 / 4 - g :=
  (riemannHypothesis_iff_genus g).1 RH.riemann_hypothesis s h0 h1 ((genus_continuation g hΦ h (strip_mem_genusDomain h0 h1)).symm.trans hz)

/-! ## Zero area -/

/-- **At zero area the theory in genus `g ≥ 2` is `ζ(2g − 2)`.** -/
theorem tendsto_zero_area {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun t => ((ymGenus g t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (riemannZeta (2 * g - 2))) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hs : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) := by
    refine (summable_genus_rpow g (σ := 0) (by linarith)).congr fun k => by simp
  have h1 : Tendsto (ymGenus g) (𝓝[>] 0) (𝓝 (∑' k : ℕ, ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)))) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun k => ?_) ?_
    · have hc : Continuous fun t : ℝ => ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) * (k + 2)) * t) := by fun_prop
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with t ht k
      have ht' : (0 : ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ (k : ℝ) * (k + 2) * t := by positivity
      linarith
  have hz : 1 < (2 * (g : ℂ) - 2).re := by simp; linarith
  have h2 : ((∑' k : ℕ, ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) : ℝ) : ℂ) = riemannZeta (2 * g - 2) := by
    refine (Complex.hasSum_ofReal.2 hs.hasSum).unique ((hasSum_zeta hz).congr_fun fun k => ?_)
    have h := genus_term g k 0
    simp only [Complex.cpow_zero, div_one, mul_zero, zero_add] at h
    rw [← h]; push_cast; rfl
  rw [← h2]
  exact (Complex.continuous_ofReal.tendsto _).comp h1

/-- **In genus two** the zero-area limit is `π²/6`. -/
theorem tendsto_zero_area_two : Tendsto (ymGenus 2) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
  have h := tendsto_zero_area (g := 2) le_rfl
  rw [show (2 * ((2 : ℕ) : ℂ) - 2) = 2 by norm_num, riemannZeta_two] at h
  have h' := (Complex.continuous_re.tendsto _).comp h
  have e : ((π : ℂ) ^ 2 / 6).re = π ^ 2 / 6 := by
    rw [show ((π : ℂ) ^ 2 / 6) = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [e] at h'
  exact h'

end RH.YangMillsTheta
