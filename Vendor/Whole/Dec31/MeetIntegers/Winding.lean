import Vendor.Whole.Dec31.MeetIntegers.Free
import Vendor.Whole.Dec13.PhaseIndependence.PrimeTouch

/-!
# The free line winds over all the loops together, and the zeros are what its returns leave

Tom, 2026-12-31: "keep going on the points on no loop".

The line of `ℤ` lies over the loop of every prime (`line_to_loop`). At time `t` it has made `t / log p` turns on the loop of `p`. Two questions: where is it on several loops at once, and when is it back?

* **`line_equidistributed`** (no hypothesis): for speeds `ω_i` with no integer relation, the line `t ↦ (t ω_i)` is equidistributed in the torus: Weyl's theorem for a flow. `line_dense`.
* **`two_loops`** (no hypothesis): on the loops of two primes it is equidistributed. The relation to exclude is `m/log p + n/log q = 0`.
* **`all_loops`**: on the loops of any finite set of primes, on OpenAI's theorem that the logarithms of the primes are algebraically independent (`RH.PhaseIndependence.OAIPiPrimeLogs`, a case of Schanuel's conjecture, which they prove). For three primes or more the relation `Σ n_i / log p_i = 0` is not linear in the logarithms: cleared of denominators it has degree
  one less than the number of primes. So linear independence, and Baker's theorem, do not exclude it.
* **`primeMeasure_eq_returns`** (no hypothesis): on the loop of `p` the line is back where it was at the times `k log p`. Give each return the length of its loop. The measure of all the returns, on all the loops, is the prime part of constantterm/gln's `primeMeasure`.
* **`zeros_from_returns`** (no hypothesis): so the sum over the zeros of `ζ` is the two poles, less the infinite place, less the returns of the line. It is the explicit formula (`explicit_primeMeasure`), with its prime side now a count of returns.

**What this is not.** The zeros are not made from the flow: no space is given on which they are its eigenvalues. Equidistribution on finitely many loops says nothing about the zeros, which belong to all of them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Filter Topology Set UnitAddTorus
open ArithmeticFunction (vonMangoldt)
open RH.Thesis RH.Thesis.LevyEnergy RH.Thesis.CC RH.ConnesVSQuad ConnesRZ

/-! ## 1. Weyl's theorem for a line in a torus -/

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

section
variable {d : Type} [Fintype d]

/-- The line with speeds `ω`. -/
def wind (ω : d → ℝ) (t : ℝ) : UnitAddTorus d := fun i => ((t * ω i : ℝ) : UnitAddCircle)

omit [Fintype d] in
theorem continuous_wind (ω : d → ℝ) : Continuous (wind ω) := continuous_pi fun _ => (AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const)

/-- The mean of `f` along the line up to time `T`. -/
def lineMean (ω : d → ℝ) (f : C(UnitAddTorus d, ℂ)) (T : ℝ) : ℂ := (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f (wind ω t)

omit [Fintype d] in
theorem lineMean_integrable (ω : d → ℝ) (f : C(UnitAddTorus d, ℂ)) (T : ℝ) : IntervalIntegrable (fun t => f (wind ω t)) volume 0 T := (f.continuous.comp (continuous_wind ω)).intervalIntegrable _ _

theorem mFourier_wind (ω : d → ℝ) (n : d → ℤ) (t : ℝ) : mFourier n (wind ω t) = Complex.exp ((2 * Real.pi * Complex.I * (∑ i, n i * ω i : ℝ)) * t) := by
  show ∏ i, fourier (n i) (((t * ω i : ℝ) : UnitAddCircle)) = _
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem integral_mFourier (n : d → ℤ) : ∫ x, mFourier n x = if n = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · subst h; simp [mFourier_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [mFourier, ContinuousMap.coe_mk, integral_fintype_prod_volume_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h1 := (orthonormal_iff_ite.1 (orthonormal_fourier (T := 1))) 0 (n i)
    rw [if_neg (show (0 : ℤ) ≠ n i from Ne.symm hi), ContinuousMap.inner_toLp] at h1
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using h1

theorem mean_mFourier {ω : d → ℝ} (h : ∀ n : d → ℤ, ∑ i, n i * ω i = 0 → n = 0) (n : d → ℤ) : Tendsto (lineMean ω (mFourier n)) atTop (𝓝 (∫ x, mFourier n x)) := by
  rw [integral_mFourier]
  split_ifs with h0
  · subst h0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simp [lineMean, mFourier_zero, hT']
  · set l : ℝ := ∑ i, n i * ω i with hl
    have hl0 : l ≠ 0 := fun e => h0 (h n e)
    set c : ℂ := 2 * Real.pi * Complex.I * (l : ℝ) with hc
    have hc0 : c ≠ 0 := by
      have : (l : ℂ) ≠ 0 := by exact_mod_cast hl0
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hc, this, hp]
    have hre : ∀ t : ℝ, ‖Complex.exp (c * t)‖ = 1 := fun t => by
      rw [Complex.norm_exp]; simp [hc]
    have hb : ∀ᶠ T : ℝ in atTop, ‖lineMean ω (mFourier n) T‖ ≤ 2 / ‖c‖ * T⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      have e1 : (∫ t in (0 : ℝ)..T, mFourier n (wind ω t)) = (Complex.exp (c * T) - Complex.exp (c * (0 : ℝ))) / c := by
        simp only [mFourier_wind]
        exact integral_exp_mul_complex hc0
      rw [lineMean, e1, norm_mul, norm_inv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, mul_comm]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)) (inv_nonneg.2 hT.le)
      rw [hre, hre]; norm_num
    refine squeeze_zero_norm' hb ?_
    simpa using tendsto_inv_atTop_zero.const_mul (2 / ‖c‖)

omit [Fintype d] in
theorem lineMean_norm_le (ω : d → ℝ) (f : C(UnitAddTorus d, ℂ)) {T : ℝ} (hT : 0 < T) : ‖lineMean ω f T‖ ≤ ‖f‖ := by
  rw [lineMean, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := fun t => f (wind ω t)) (C := ‖f‖) fun t _ => f.norm_coe_le_norm _
  rw [sub_zero, abs_of_pos hT] at h
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, f (wind ω t)‖ ≤ T⁻¹ * (‖f‖ * T) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hT.le)
    _ = ‖f‖ := by field_simp

omit [Fintype d] in
theorem lineMean_add (ω : d → ℝ) (f g : C(UnitAddTorus d, ℂ)) (T : ℝ) : lineMean ω (f + g) T = lineMean ω f T + lineMean ω g T := by
  simp only [lineMean, ContinuousMap.add_apply]
  rw [intervalIntegral.integral_add (lineMean_integrable ω f T) (lineMean_integrable ω g T), mul_add]

omit [Fintype d] in
theorem lineMean_smul (ω : d → ℝ) (c : ℂ) (f : C(UnitAddTorus d, ℂ)) (T : ℝ) : lineMean ω (c • f) T = c * lineMean ω f T := by
  simp only [lineMean, ContinuousMap.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]; ring

theorem integrable_torus (f : C(UnitAddTorus d, ℂ)) : Integrable (fun x => f x) := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Weyl: a line whose speeds have no integer relation is equidistributed in the torus.** -/
theorem line_equidistributed {ω : d → ℝ} (h : ∀ n : d → ℤ, ∑ i, n i * ω i = 0 → n = 0) (f : C(UnitAddTorus d, ℂ)) : Tendsto (lineMean ω f) atTop (𝓝 (∫ x, f x)) := by
  -- on the trigonometric polynomials
  have hspan : ∀ g ∈ Submodule.span ℂ (range (mFourier (d := d))), Tendsto (lineMean ω g) atTop (𝓝 (∫ x, g x)) := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨n, rfl⟩ := hg; exact mean_mFourier h n
    | zero =>
      have e : lineMean ω (0 : C(UnitAddTorus d, ℂ)) = fun _ => 0 := funext fun T => by simp [lineMean]
      rw [e]; simp
    | add a b _ _ ha hb =>
      have e : (∫ x, (a + b) x) = (∫ x, a x) + ∫ x, b x := integral_add (integrable_torus a) (integrable_torus b)
      rw [e]; exact (ha.add hb).congr fun T => (lineMean_add ω a b T).symm
    | smul c a _ ha =>
      have e : (∫ x, (c • a) x) = c * ∫ x, a x := integral_const_mul c _
      rw [e]; exact (ha.const_mul c).congr fun T => (lineMean_smul ω c a T).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf : f ∈ closure (Submodule.span ℂ (range (mFourier (d := d))) : Set C(UnitAddTorus d, ℂ)) := by
    have := span_mFourier_closure_eq_top (d := d)
    rw [← Submodule.topologicalClosure_coe, this]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 (hspan g hg) (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT1 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have h1 := hT₀ T ((le_max_left _ _).trans hT)
  have hn : ‖f - g‖ < ε / 3 := by rwa [← dist_eq_norm]
  have h2 : ‖lineMean ω f T - lineMean ω g T‖ ≤ ‖f - g‖ := by
    have := lineMean_norm_le ω (f - g) hT1
    have e : lineMean ω f T - lineMean ω g T = lineMean ω (f - g) T := by
      have e1 := lineMean_add ω (f - g) g T
      rw [sub_add_cancel] at e1; rw [e1]; ring
    rwa [e]
  have h3 : ‖(∫ x, g x) - ∫ x, f x‖ ≤ ‖f - g‖ := by
    rw [← integral_sub (integrable_torus g) (integrable_torus f)]
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d))) (f := fun x => g x - f x) (C := ‖f - g‖) (Eventually.of_forall fun x => by
      rw [norm_sub_rev]; exact (f - g).norm_coe_le_norm x)
    simpa using this
  rw [dist_eq_norm] at h1 ⊢
  calc ‖lineMean ω f T - ∫ x, f x‖ = ‖(lineMean ω f T - lineMean ω g T) + (lineMean ω g T - ∫ x, g x) + ((∫ x, g x) - ∫ x, f x)‖ := by congr 1; ring
    _ ≤ ‖lineMean ω f T - lineMean ω g T‖ + ‖lineMean ω g T - ∫ x, g x‖ + ‖(∫ x, g x) - ∫ x, f x‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **And it comes near every point.** -/
theorem line_dense {ω : d → ℝ} (h : ∀ n : d → ℤ, ∑ i, n i * ω i = 0 → n = 0) : DenseRange (wind ω) := by
  intro x₀
  by_contra hx
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed (isClosed_closure (s := range (wind ω))) (isClosed_singleton (x := x₀)) (Set.disjoint_singleton_right.2 hx)
  let g : C(UnitAddTorus d, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h1 := line_equidistributed h g
  have h2 : lineMean ω g = fun _ => 0 := funext fun T => by
    have : ∀ t, g (wind ω t) = 0 := fun t => by
      show ((f (wind ω t) : ℝ) : ℂ) = 0
      rw [hf0 (subset_closure ⟨t, rfl⟩)]; simp
    simp [lineMean, this]
  rw [h2] at h1
  have h3 : (∫ x, g x) = 0 := tendsto_nhds_unique h1 tendsto_const_nhds |>.symm ▸ rfl
  have h4 : (∫ x, f x) = 0 := by
    have e : (∫ x, g x) = ((∫ x, f x : ℝ) : ℂ) := integral_complex_ofReal
    rw [e] at h3; exact_mod_cast h3
  have h5 := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := (volume : Measure (UnitAddTorus d))) (HasCompactSupport.of_compactSpace _) (fun x => (hf x).1) (x := x₀) (by rw [hf1 rfl]; exact one_ne_zero)
  exact h5.ne' h4

end

/-! ## 2. The loops of the primes -/

/-- The turns made on the loops of the primes `p i`, as one line: speed `1 / log p`. -/
def turns {d : Type} (p : d → Nat.Primes) (i : d) : ℝ := (Real.log (p i : ℕ))⁻¹

/-- **The line on the loops of two primes is equidistributed.** -/
theorem two_loops {p q : Nat.Primes} (hpq : p ≠ q) (f : C(UnitAddTorus (Fin 2), ℂ)) : Tendsto (lineMean (turns ![p, q]) f) atTop (𝓝 (∫ x, f x)) := by
  refine line_equidistributed (fun n hn => ?_) f
  have hp := log_prime_pos p
  have hq := log_prime_pos q
  rw [Fin.sum_univ_two] at hn
  have h1 : (n 0 : ℝ) * Real.log (q : ℕ) + n 1 * Real.log (p : ℕ) = 0 := by
    have hn' : (n 0 : ℝ) * (Real.log (p : ℕ))⁻¹ + n 1 * (Real.log (q : ℕ))⁻¹ = 0 := hn
    field_simp at hn'; linarith
  have h2 := linearIndependent_iff'.1 ((LinearIndependent.iff_fractionRing ℤ ℚ).2 RH.PhaseIndependence.log_primes_linearIndependent) {p, q} (fun r => if r = p then n 1 else n 0) (by
    rw [Finset.sum_pair hpq, if_pos rfl, if_neg hpq.symm, zsmul_eq_mul, zsmul_eq_mul]; linarith)
  have a1 := h2 p (by simp)
  have a0 := h2 q (by simp)
  rw [if_pos rfl] at a1
  rw [if_neg hpq.symm] at a0
  funext i; fin_cases i
  · exact a0
  · exact a1

open MvPolynomial in
/-- If the logarithms of the primes are algebraically independent, their inverses have no linear relation. -/
theorem no_relation (h : RH.PhaseIndependence.OAIPiPrimeLogs) {d : Type} [Fintype d] {p : d → Nat.Primes} (hp : Function.Injective p) (n : d → ℤ) (hn : ∑ i, n i * turns p i = 0) : n = 0 := by
  classical
  have hA : AlgebraicIndependent ℚ fun i : d => ((Real.log (p i : ℕ) : ℝ) : ℂ) := by
    have h1 := (RH.PhaseIndependence.rat_of_qbar h).comp (fun i => some (p i)) fun i j e => hp (Option.some.inj e)
    exact h1
  let P : MvPolynomial d ℚ := ∑ i, C (n i : ℚ) * ∏ j ∈ Finset.univ.erase i, X j
  have hP : aeval (fun i : d => ((Real.log (p i : ℕ) : ℝ) : ℂ)) P = 0 := by
    have hL : ∀ i, Real.log (p i : ℕ) ≠ 0 := fun i => (log_prime_pos _).ne'
    have e : ∑ i, (n i : ℝ) * ∏ j ∈ Finset.univ.erase i, Real.log (p j : ℕ) = 0 := by
      have h2 := congrArg (· * ∏ j, Real.log (p j : ℕ)) hn
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), turns]
      field_simp [hL i]
    simp only [P, map_sum, map_mul, map_prod, aeval_C, aeval_X]
    have e' := congrArg (fun x : ℝ => (x : ℂ)) e
    push_cast at e'
    simpa using e'
  have hP0 : P = 0 := (injective_iff_map_eq_zero _).1 hA P hP
  funext i₀
  have h3 := congrArg (eval fun j => if j = i₀ then (0 : ℚ) else 1) hP0
  simp only [P, map_sum, map_mul, map_prod, eval_C, eval_X, map_zero] at h3
  rw [Finset.sum_eq_single i₀] at h3
  · rw [Finset.prod_eq_one fun j hj => if_neg (Finset.ne_of_mem_erase hj), mul_one] at h3
    exact_mod_cast h3
  · intro i _ hi
    have hz : ∏ j ∈ Finset.univ.erase i, (if j = i₀ then (0 : ℚ) else 1) = 0 := Finset.prod_eq_zero (i := i₀) (Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ i₀⟩) (if_pos rfl)
    rw [hz, mul_zero]
  · intro hc; exact absurd (Finset.mem_univ _) hc

/-- **The line on the loops of any finite set of primes is equidistributed**, and comes near every choice of places, on OpenAI's theorem on the logarithms of the primes. -/
theorem all_loops (h : RH.PhaseIndependence.OAIPiPrimeLogs) {d : Type} [Fintype d] {p : d → Nat.Primes} (hp : Function.Injective p) : (∀ f : C(UnitAddTorus d, ℂ), Tendsto (lineMean (turns p) f) atTop (𝓝 (∫ x, f x))) ∧ DenseRange (wind (turns p)) :=
  ⟨fun f => line_equidistributed (no_relation h hp) f, line_dense (no_relation h hp)⟩

/-! ## 3. The returns -/

/-- **The returns of the line**: on each loop, a mass at each time it is back, equal to the length of the loop. -/
def returns (O : OrbitSystem) : Measure ℝ := .sum fun x : O.Orbit × ℕ => ENNReal.ofReal (O.len x.1) • .dirac ((x.2 + 1 : ℕ) * O.len x.1)

/-- They are returns. -/
theorem returns_are (O : OrbitSystem) (v : O.Orbit) (s : ℝ) : O.map ⟨v, (s : AddCircle (O.len v))⟩ = O.map ⟨v, ((0 : ℝ) : AddCircle (O.len v))⟩ ↔ ∃ k : ℤ, k * O.len v = s := by
  rw [O.map_mk, O.map_mk, OrbitSystem.flow_eq_iff, sub_zero, (O.ring_closed v).2, AddSubgroup.mem_zmultiples_iff]
  exact exists_congr fun k => by rw [zsmul_eq_mul]

/-- The closed orbits of the scaling flow are the primes. -/
def orbitsEquiv : lattices.Orbit ≃ Nat.Primes := Equiv.ofBijective lattices.pr ⟨lattices.pr_injective, fun p => by
  obtain ⟨v, hv⟩ := lattices.exists_orbit p p.2 (Nat.zero_le _)
  refine ⟨v, Subtype.ext ?_⟩
  have h1 := lattices.orbit_exp v
  rw [hv, Real.exp_log (by exact_mod_cast p.2.pos)] at h1
  exact_mod_cast h1.symm⟩

/-- **The prime part of constantterm/gln's measure is the returns of the line.** -/
theorem primeMeasure_eq_returns : primeMeasure = (volume.restrict (Ioi 0)).withDensity (fun ξ => .ofReal (1 - Real.exp (-2 * ξ))⁻¹) + returns lattices := by
  rw [primeMeasure]
  congr 1
  ext s hs
  rw [returns, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  let F : ℕ → ENNReal := fun n => (ENNReal.ofReal (vonMangoldt n) • Measure.dirac (Real.log n)) s
  have hF : Function.support F ⊆ {n | IsPrimePow n} := fun n hn => by
    by_contra h
    refine hn ?_
    show (ENNReal.ofReal (vonMangoldt n) • Measure.dirac (Real.log n)) s = 0
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h]; simp
  have h1 : ∑' n, F n = ∑' x : Nat.Primes × ℕ, F (Nat.Primes.prodNatEquiv x) := by
    rw [← tsum_subtype_eq_of_support_subset hF]
    exact (Nat.Primes.prodNatEquiv.tsum_eq fun n : {n | IsPrimePow n} => F n).symm
  refine h1.trans ?_
  rw [← (orbitsEquiv.prodCongr (Equiv.refl ℕ)).tsum_eq]
  refine tsum_congr fun x => ?_
  have hp := (lattices.pr x.1).2
  have e1 : ((Nat.Primes.prodNatEquiv ((orbitsEquiv.prodCongr (Equiv.refl ℕ)) x) : {n | IsPrimePow n}) : ℕ) = (lattices.pr x.1 : ℕ) ^ (x.2 + 1) := rfl
  show (ENNReal.ofReal (vonMangoldt _) • Measure.dirac (Real.log _)) s = _
  rw [e1, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _), ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow, ← lattices.len_eq]

/-- **The sum over the zeros is the poles, less the infinite place, less the returns of the line.** -/
theorem zeros_from_returns {A : ℝ → ℝ} (H : IsPos A) : HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * ∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (ρ.1 * ξ))
    (((∫ ξ, A ξ) + (∫ ξ, Real.exp ξ * A ξ) - ∫ ξ, A ξ ∂((volume.restrict (Ioi 0)).withDensity (fun ξ => .ofReal (1 - Real.exp (-2 * ξ))⁻¹) + returns lattices) : ℝ) : ℂ) := by
  rw [← primeMeasure_eq_returns]; exact explicit_primeMeasure H

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.line_equidistributed
#print axioms RH.MeetIntegers.line_dense
#print axioms RH.MeetIntegers.two_loops
#print axioms RH.MeetIntegers.all_loops
#print axioms RH.MeetIntegers.primeMeasure_eq_returns
#print axioms RH.MeetIntegers.zeros_from_returns
