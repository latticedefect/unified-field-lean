import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Limit
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Pair

/-!
# The Dirichlet walls, from the potential

`f` is a function in `L²` of the half-plane, odd under the relabellings of the axes. `waveQ (qs c η s) f` is the solution, with its gradient, of
`(hypLap + pot c s + 1 + η) u = f` on the whole half-plane (`Form.wave_weak`, `Form.wave_unique`), where `hypLap + pot c s` is the space part of
the quantum constraint of Bianchi IX on the slice `s` (`Potential.quantum_polar`). No condition is put at a wall.

**`dirichlet_walls`**: as `s → ∞`, toward the singularity, the solutions converge in `L²` with their gradients and their potential energy. The
limit is zero beyond the walls, and on the tile it is `(L + 1 + η)⁻¹ f` for `L = lapOp.closure`, the self-adjoint Laplacian with zero on
the walls, whose eigenfunctions are the Hecke waves (`WaveBasis.wave_spectral_theorem`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter UpperHalfPlane Submodule
open scoped Topology
open RH.GravityLaw.BianchiNine RH.BilliardBound RH.GravityLaw.WaveBasis
open RH.Paths.Scattering (hypLap)
open scoped ComplexConjugate ContDiff ENNReal

variable {Y : ℝ} {Φ : ℂ → ℂ}

/-! ## 1. A cut function as a wave of finite energy -/

theorem big_rel {g : W} (hg : (g : Equiv.Perm ℍ) ∈ relabelGroup) (z : ℍ) : g • z ∈ bigTable ↔ z ∈ bigTable := by
  obtain ⟨σ, h⟩ := relabel_perm hg
  have h : ∀ i, betaOf 1 (g • z) i = betaOf 1 z (σ i) := fun i => h z i
  rw [mem_bigTable_iff one_pos, mem_bigTable_iff one_pos]
  simp only [h]
  exact ⟨fun H i => by simpa using H (σ.symm i), fun H i => H (σ i)⟩

/-- `m Φ` cut off at the walls. -/
def cutC (h : Cut Y Φ) (m : ℍ → ℂ) (hm : Continuous m) : L2 :=
  (memLp_indicator (F := fun z : ℍ => m z * Φ z) h.one_le (hm.mul h.cont) fun z hz => by rw [h.thin z hz, mul_zero]).toLp _

theorem cutC_ae (h : Cut Y Φ) (m : ℍ → ℂ) (hm : Continuous m) :
    cutC h m hm =ᵐ[volume] bigTable.indicator fun z : ℍ => m z * Φ z := MemLp.coeFn_toLp _

/-- `y ∂Φ` cut off at the walls. -/
def cutD (h : Cut Y Φ) (v : ℂ) : L2 :=
  (memLp_indicator (F := fun z : ℍ => (z.im : ℂ) * fderiv ℝ Φ z v) h.one_le (continuous_im'.mul (h.cont_d v)) fun z hz => by
    rw [h.fderiv_zero hz, mul_zero]).toLp _

theorem cutD_ae (h : Cut Y Φ) (v : ℂ) :
    cutD h v =ᵐ[volume] bigTable.indicator fun z : ℍ => (z.im : ℂ) * fderiv ℝ Φ z v := MemLp.coeFn_toLp _

/-- A cut function with its gradient and the potential part `m Φ`. -/
def cutV (h : Cut Y Φ) (m : ℍ → ℝ) (hm : Continuous m) : Q4 :=
  WithLp.toLp 2 ![cutC h (fun _ => 1) continuous_const, cutD h 1, cutD h Complex.I,
    cutC h (fun z => (m z : ℂ)) (Complex.continuous_ofReal.comp hm)]

theorem cutV_zero (h : Cut Y Φ) (m : ℍ → ℝ) (hm : Continuous m) :
    (cutV h m hm 0 : ℍ → ℂ) =ᵐ[volume] bigTable.indicator fun z : ℍ => Φ z := by
  refine (cutC_ae h (fun _ => 1) continuous_const).trans (ae_of_all _ fun z => ?_)
  simp only [one_mul]

theorem relOdd_indicator (hR : RelPt fun z : ℍ => Φ z) : RelOdd (bigTable.indicator fun z : ℍ => Φ z) := fun g hg =>
  ae_of_all _ fun z => by
    by_cases hz : z ∈ bigTable
    · simp only [indicator_of_mem hz, indicator_of_mem ((big_rel hg z).2 hz)]; exact hR g hg z
    · simp only [indicator_of_notMem hz, indicator_of_notMem fun h => hz ((big_rel hg z).1 h), mul_zero]

theorem cutV_mem_base (h : Cut Y Φ) (hR : RelPt fun z : ℍ => Φ z) (m : ℍ → ℝ) (hm : Continuous m) : cutV h m hm ∈ base :=
  (mem_base _).2 ⟨(weakGrad_indicator h).congr (cutV_zero h m hm) (cutD_ae h 1) (cutD_ae h Complex.I),
    (relOdd_indicator hR).congr (cutV_zero h m hm)⟩

theorem cutV_mul (h : Cut Y Φ) (m : ℍ → ℝ) (hm : Continuous m) : cutV h m hm ∈ mulG 3 0 fun z => (m z : ℂ) := by
  show (cutV h m hm 3 : ℍ → ℂ) =ᵐ[volume] fun z => (m z : ℂ) * cutV h m hm 0 z
  filter_upwards [cutC_ae h (fun z => (m z : ℂ)) (Complex.continuous_ofReal.comp hm), cutV_zero h m hm] with z a b
  rw [b]
  refine Eq.trans a ?_
  by_cases hz : z ∈ bigTable
  · simp only [indicator_of_mem hz]
  · simp only [indicator_of_notMem hz, mul_zero]

theorem cutV_mem_dom (h : Cut Y Φ) (hR : RelPt fun z : ℍ => Φ z) {q : ℍ → ℝ} (hq : Continuous q) :
    cutV h (fun z => √(q z)) (Real.continuous_sqrt.comp hq) ∈ dom q :=
  ⟨cutV_mem_base h hR _ _, cutV_mul h _ _⟩

theorem cutV_mem_lim (h : Cut Y Φ) (hR : RelPt fun z : ℍ => Φ z) (η : ℝ) : cutV h (fun _ => √η) continuous_const ∈ lim η := by
  refine ⟨⟨cutV_mem_base h hR _ _, ?_⟩, cutV_mul h _ _⟩
  show (cutV h (fun _ => √η) continuous_const 0 : ℍ → ℂ) =ᵐ[volume] fun z => bigTable.indicator 1 z * cutV h (fun _ => √η) continuous_const 0 z
  filter_upwards [cutV_zero h (fun _ => √η) continuous_const] with z a
  rw [a]
  by_cases hz : z ∈ bigTable
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

/-! ## 2. The potential energy near the walls -/

theorem sqrt_sub_sq_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : (√a - √b) ^ 2 ≤ |a - b| := by
  rcases le_total 0 a with ha | ha
  · have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    have h3 := Real.sqrt_nonneg a
    have h4 := Real.sqrt_nonneg b
    have e : a - b = (√a - √b) * (√a + √b) := by nlinarith
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √a + √b), ← sq_abs, sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_sub, neg_sq, Real.sq_sqrt hb, abs_of_nonpos (by linarith)]
    linarith

/-- **The potential energy of a cut function tends to that of the constant**: the walls are sharp in the limit. -/
theorem cutC_tendsto (h : Cut Y Φ) {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) :
    Tendsto (fun s => cutC h (fun z => ((√(qs c η s z) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_qs c η s)))) atTop
      (𝓝 (cutC h (fun _ => ((√η : ℝ) : ℂ)) continuous_const)) := by
  obtain ⟨M, hM, hb⟩ := wall_bound h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set D : ℝ → ℍ → ℂ := fun s => bigTable.indicator fun z => ((√(qs c η s z) - √η : ℝ) : ℂ) * Φ z with hD
  have e1 : ∀ s, ‖cutC h (fun z => ((√(qs c η s z) : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_qs c η s))) -
      cutC h (fun _ => ((√η : ℝ) : ℂ)) continuous_const‖ = (∫⁻ z, ‖D s z‖ₑ ^ 2).toReal ^ (1 / 2 : ℝ) := by
    intro s
    have h1 : eLpNorm (D s) 2 volume = eLpNorm (cutC h (fun z => ((√(qs c η s z) : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_qs c η s))) - cutC h (fun _ => ((√η : ℝ) : ℂ)) continuous_const : L2) 2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (cutC h (fun z => ((√(qs c η s z) : ℝ) : ℂ)) (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_qs c η s)))) (cutC h (fun _ => ((√η : ℝ) : ℂ)) continuous_const), cutC_ae h _ _, cutC_ae h _ _]
        with z a b d
      rw [a, Pi.sub_apply, b, d]
      by_cases hz : z ∈ bigTable
      · simp only [hD, indicator_of_mem hz]; push_cast; ring
      · simp only [hD, indicator_of_notMem hz, sub_zero]
    rw [Lp.norm_def, ← h1, ← eLpNorm_sq, ENNReal.toReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  simp only [e1]
  -- dominated convergence
  have hlim : Tendsto (fun s => ∫⁻ z, ‖D s z‖ₑ ^ 2) atTop (𝓝 (∫⁻ _ : ℍ, 0)) := by
    have hms : MeasurableSet (core Y) := (isCompact_core h.one_le).measurableSet
    refine tendsto_lintegral_filter_of_dominated_convergence ((core Y).indicator fun _ => ENNReal.ofReal (3 * c * M ^ 2)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun s => ?_
      have hcD : Continuous fun z : ℍ => ((√(qs c η s z) - √η : ℝ) : ℂ) * Φ z :=
        (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp (continuous_qs c η s)).sub continuous_const)).mul h.cont
      exact ((hcD.measurable.indicator isOpen_bigTable.measurableSet).enorm.pow_const 2)
    · filter_upwards [eventually_ge_atTop 0] with s hs
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ bigTable
      swap
      · simp only [hD, indicator_of_notMem hz]; simp
      by_cases ht : Thick Y z
      swap
      · simp only [hD, indicator_of_mem hz, h.thin z ht, mul_zero]; simp
      have hzc : z ∈ core Y := mem_box_of_big h.one_le (bigTable_subset hz) ht
      rw [indicator_of_mem hzc]
      simp only [hD, indicator_of_mem hz]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hpos := (mem_bigTable_iff one_pos z).1 hz
      have h1 : (√(qs c η s z) - √η) ^ 2 ≤ |pot c s z| := by
        have := sqrt_sub_sq_le (qs c η s z) hη
        rwa [show qs c η s z - η = pot c s z by unfold qs; ring] at this
      have h2 := abs_pot_le hc hs hz
      have h3 : ∀ i, (betaOf 1 z i ^ 2)⁻¹ * ‖Φ z‖ ^ 2 ≤ M ^ 2 := fun i => by
        rw [inv_mul_le_iff₀ (pow_pos (hpos i) 2)]
        calc ‖Φ z‖ ^ 2 ≤ (M * betaOf 1 z i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb z hz i) 2
          _ = _ := by ring
      calc (√(qs c η s z) - √η) ^ 2 * ‖Φ z‖ ^ 2
          ≤ c * ((betaOf 1 z 0 ^ 2)⁻¹ + (betaOf 1 z 1 ^ 2)⁻¹ + (betaOf 1 z 2 ^ 2)⁻¹) * ‖Φ z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
        _ = c * ((betaOf 1 z 0 ^ 2)⁻¹ * ‖Φ z‖ ^ 2 + (betaOf 1 z 1 ^ 2)⁻¹ * ‖Φ z‖ ^ 2 + (betaOf 1 z 2 ^ 2)⁻¹ * ‖Φ z‖ ^ 2) := by ring
        _ ≤ c * (M ^ 2 + M ^ 2 + M ^ 2) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h3 0) (h3 1)) (h3 2)) hc.le
        _ = 3 * c * M ^ 2 := by ring
    · rw [lintegral_indicator hms, setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_core h.one_le).measure_lt_top.ne
    · refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ bigTable
      · simp only [hD, indicator_of_mem hz]
        have h1 : Tendsto (fun s => qs c η s z) atTop (𝓝 (0 + η)) := (pot_tendsto_zero hc hz).add_const η
        rw [zero_add] at h1
        have h2 : Tendsto (fun s => ((√(qs c η s z) - √η : ℝ) : ℂ) * Φ z) atTop (𝓝 0) := by
          have := ((Real.continuous_sqrt.tendsto η).comp h1).sub_const √η
          rw [sub_self] at this
          have h3 := ((Complex.continuous_ofReal.tendsto 0).comp this).mul_const (Φ z)
          simpa using h3
        have h4 : Tendsto (fun s => ‖((√(qs c η s z) - √η : ℝ) : ℂ) * Φ z‖ₑ ^ 2) atTop (𝓝 (‖(0 : ℂ)‖ₑ ^ 2)) :=
          ((ENNReal.continuous_pow 2).tendsto _).comp h2.enorm
        rw [enorm_zero, zero_pow two_ne_zero] at h4
        exact h4
      · simp only [hD, indicator_of_notMem hz]; simp
  rw [lintegral_zero] at hlim
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have h6 := h5.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
  simpa using h6

theorem cutV_tendsto (h : Cut Y Φ) {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) :
    Tendsto (fun s => cutV h (fun z => √(qs c η s z)) (Real.continuous_sqrt.comp (continuous_qs c η s))) atTop
      (𝓝 (cutV h (fun _ => √η) continuous_const)) := by
  refine ((PiLp.continuous_toLp 2 fun _ : Fin 4 => L2).tendsto _).comp (tendsto_pi_nhds.2 fun k => ?_)
  fin_cases k
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact cutC_tendsto h hc hη

/-! ## 3. Pairing with a wave that is zero beyond the walls -/

theorem inner_ind {F : ℍ → ℂ} {w : L2} (hw : (w : ℍ → ℂ) =ᵐ[volume] bigTable.indicator F) (v : L2) :
    inner ℂ w v = ∫ z in bigTable, v z * conj (F z) := by
  rw [L2.inner_def, ← integral_indicator isOpen_bigTable.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [hw] with z hz
  rw [hz, RCLike.inner_apply]
  by_cases h : z ∈ bigTable
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero, mul_zero]

theorem fderiv_conj (h : Cut Y Φ) (z : ℍ) (v : ℂ) : fderiv ℝ (fun w => conj (Φ w)) z v = conj (fderiv ℝ Φ z v) := by
  have hd : HasFDerivAt Φ (fderiv ℝ Φ z) (z : ℂ) :=
    ((h.smooth_one.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds z.im_pos)).hasFDerivAt
  have h1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := Φ z)).comp (z : ℂ) hd
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h1.fderiv

/-- `⟨Φ, V⟩` in the energy space is `∫ V (hypLap + 1 + η) Φ̄` over the big table. -/
theorem inner_cutV {η : ℝ} (hη : 0 ≤ η) {V : Q4} (hV : V ∈ lim η) (h : Cut Y Φ) (hc : Continuous fun z : ℍ => hypLap (fun w => conj (Φ w)) z)
    (hc0 : ∀ z : ℍ, ¬ Thick Y z → hypLap (fun w => conj (Φ w)) z = 0) :
    inner ℂ (cutV h (fun _ => √η) continuous_const) V =
      ∫ z in bigTable, V 0 z * (hypLap (fun w => conj (Φ w)) z + ((1 + η : ℝ) : ℂ) * conj (Φ z)) := by
  have hi : ∀ (v : L2) {F : ℍ → ℂ}, Continuous F → (∀ z, ¬ Thick Y z → F z = 0) → IntegrableOn (fun z => v z * F z) bigTable := by
    intro v F hF h0
    have h1 : Integrable fun z => v z * bigTable.indicator F z := (Lp.memLp v).integrable_mul (memLp_indicator h.one_le hF h0)
    rw [← integrable_indicator_iff isOpen_bigTable.measurableSet]
    refine h1.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ bigTable
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, mul_zero]
  have hg := green_lim hV h.conj
  rw [inner_Q4, inner_ind (cutV_zero h _ _) (V 0)]
  have e1 : inner ℂ (cutV h (fun _ => √η) continuous_const 1) (V 1) =
      ∫ z in bigTable, V 1 z * ((z.im : ℂ) * fderiv ℝ (fun w => conj (Φ w)) z 1) := by
    refine (inner_ind (cutD_ae h 1) (V 1)).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [fderiv_conj h, map_mul, Complex.conj_ofReal]
  have e2 : inner ℂ (cutV h (fun _ => √η) continuous_const 2) (V 2) =
      ∫ z in bigTable, V 2 z * ((z.im : ℂ) * fderiv ℝ (fun w => conj (Φ w)) z Complex.I) := by
    refine (inner_ind (cutD_ae h Complex.I) (V 2)).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [fderiv_conj h, map_mul, Complex.conj_ofReal]
  have e3 : inner ℂ (cutV h (fun _ => √η) continuous_const 3) (V 3) = ∫ z in bigTable, V 0 z * ((η : ℂ) * conj (Φ z)) := by
    refine (inner_ind (cutC_ae h (fun _ => ((√η : ℝ) : ℂ)) continuous_const) (V 3)).trans (integral_congr_ae ?_)
    have h3 : (V 3 : ℍ → ℂ) =ᵐ[volume] fun z => ((√η : ℝ) : ℂ) * V 0 z := hV.2
    filter_upwards [ae_restrict_of_ae h3] with z hz
    have hs : ((√η : ℝ) : ℂ) * ((√η : ℝ) : ℂ) = (η : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hη]
    rw [hz, map_mul, Complex.conj_ofReal]
    linear_combination (V 0 z * conj (Φ z)) * hs
  have hcc : Continuous fun z : ℍ => conj (Φ z) := Complex.continuous_conj.comp h.cont
  have hct : ∀ z : ℍ, ¬ Thick Y z → conj (Φ z) = 0 := fun z hz => by rw [h.thin z hz, map_zero]
  have i1 : IntegrableOn (fun z : ℍ => V 0 z * conj (Φ z)) bigTable := hi (V 0) hcc hct
  have i2 : IntegrableOn (fun z : ℍ => V 0 z * hypLap (fun w => conj (Φ w)) z) bigTable := hi (V 0) hc hc0
  have i3 : IntegrableOn (fun z : ℍ => V 0 z * ((η : ℂ) * conj (Φ z))) bigTable :=
    hi (V 0) (F := fun z : ℍ => (η : ℂ) * conj (Φ z)) (continuous_const.mul hcc) fun z hz => by rw [hct z hz, mul_zero]
  have i12 : IntegrableOn (fun z : ℍ => V 0 z * conj (Φ z) + V 0 z * hypLap (fun w => conj (Φ w)) z) bigTable := i1.add i2
  rw [add_assoc (∫ z in bigTable, V 0 z * conj (Φ z)), e1, e2, hg, e3, ← integral_add i1 i2, ← integral_add i12 i3]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  push_cast
  ring

/-! ## 4. The test vectors -/

variable {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ}

theorem one_le_cast {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)

/-- The cut-off Hecke waves, as vectors of the limit space. -/
def tests (η : ℝ) : Set Q4 := {t | ∃ (ψ : ℂ → ℂ) (s₀ : ℂ) (lam : ℕ → ℂ) (h : HeckeWave ψ s₀ lam) (n : ℕ) (hn : 2 ≤ n),
  t = cutV (cut_cw h (one_le_cast hn)) (fun _ => √η) continuous_const}

theorem inner_test {η : ℝ} (hη : 0 ≤ η) {V : Q4} (hV : V ∈ lim η) (h : HeckeWave ψ s₀ lam) {n : ℕ} (hn : 2 ≤ n) :
    inner ℂ (cutV (cut_cw h (one_le_cast hn)) (fun _ => √η) continuous_const) V = ∫ z in bigTable, V 0 z * opw (1 + η) n ψ z := by
  have hn1 := one_le_cast hn
  have e : (fun z : ℍ => hypLap (fun w => conj (cw n ψ w)) z) = opw 0 n ψ := funext fun z => by simp [opw]
  refine inner_cutV hη hV (cut_cw h hn1) ?_ fun z hz => ?_
  · rw [e]; exact opw_cont h hn1 0
  · rw [show hypLap (fun w => conj (cw n ψ w)) z = opw 0 n ψ z from congrFun e z]; exact opw_thin h hn1 0 hz

/-- The part on the tile. -/
def res (u : L2) : H := ((Lp.memLp u).restrict tile).toLp _

theorem res_ae (u : L2) : (res u : ℍ → ℂ) =ᵐ[volume.restrict tile] u := MemLp.coeFn_toLp _

/-- A wave that is zero beyond the walls and orthogonal to every cut-off Hecke wave is zero. -/
theorem zero_of_orth {η : ℝ} (hη : 0 ≤ η) {V : Q4} (hV : V ∈ lim η) (h0 : ∀ t ∈ tests η, inner ℂ t V = 0) : V 0 = 0 := by
  obtain ⟨b, ψ, s, lam, hb, -, -, -, -⟩ := exists_waveBasis
  have hR : RelOdd (V 0) := ((mem_base V).1 hV.1.1).2
  have h1 : ∀ j, inner ℂ (b j) (res (V 0)) = 0 := fun j => by
    rw [BilliardBound.inner_eq (b j) (res (V 0)) (hb j).rep (res_ae (V 0))]
    have h2 := pair_tendsto (hb j).wave (V 0) hR (1 + η)
    have h3 : Tendsto (fun n : ℕ => ∫ z in bigTable, V 0 z * opw (1 + η) n (ψ j) z) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [← inner_test hη hV (hb j).wave hn]
      exact (h0 _ ⟨_, _, _, (hb j).wave, n, hn, rfl⟩).symm
    have h4 := tendsto_nhds_unique h2 h3
    have hne : ((ev (s j) + (1 + η) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by unfold ev; positivity)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (by norm_num))).resolve_left hne
  have h2 : res (V 0) = 0 := by
    refine b.repr.injective (lp.ext (funext fun j => ?_))
    rw [b.repr_apply_apply, h1 j, map_zero]; rfl
  have h3 : (V 0 : ℍ → ℂ) =ᵐ[volume.restrict tile] 0 := by
    have := res_ae (V 0)
    rw [h2] at this
    exact this.symm.trans (Lp.coeFn_zero _ _ _)
  have h4 := (ae_restrict_iff' isOpen_bigTable.measurableSet).1 (zero_of_tile hR h3)
  have h5 : (V 0 : ℍ → ℂ) =ᵐ[volume] fun z => bigTable.indicator 1 z * V 0 z := hV.1.2
  refine Lp.ext ?_
  filter_upwards [h4, h5, Lp.coeFn_zero ℂ 2 (volume : Measure ℍ)] with z a d e
  rw [e, Pi.zero_apply]
  by_cases hz : z ∈ bigTable
  · exact a hz
  · rw [d, indicator_of_notMem hz, zero_mul]

/-! ## 5. The limit -/

theorem weak_comp {l : Filter ℝ} {U : ℝ → Q4} {V : Q4} (h : ∀ v : Q4, Tendsto (fun s => inner ℂ v (U s)) l (𝓝 (inner ℂ v V))) (k : Fin 4) (x : L2) :
    Tendsto (fun s => inner ℂ x (U s k)) l (𝓝 (inner ℂ x (V k))) := by
  have e : ∀ W : Q4, inner ℂ x (W k) = inner ℂ ((pr k).adjoint x) W := fun W => by
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  simp only [e]
  exact h _

/-- The limit of the solutions. -/
def limQ (η : ℝ) (f : L2) : Q4 := (span ℂ (tests η)).topologicalClosure.starProjection (emb f)

theorem tests_subset {η : ℝ} : tests η ⊆ lim η := by
  rintro t ⟨ψ, s₀, lam, h, n, hn, rfl⟩
  exact cutV_mem_lim _ (relPt_cw h n) η

theorem limQ_mem (η : ℝ) (f : L2) : limQ η f ∈ lim η :=
  topologicalClosure_minimal _ (span_le.2 tests_subset) (isClosed_lim η) (starProjection_apply_mem _ _)

theorem inner_limQ {η : ℝ} (f : L2) {t : Q4} (ht : t ∈ tests η) : inner ℂ t (limQ η f) = inner ℂ t (emb f) :=
  inner_starProjection_of_mem (fun _ : Unit => (span ℂ (tests η)).topologicalClosure) () (emb f)
    (le_topologicalClosure _ (subset_span ht))

theorem waveQ_tendsto {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (f : L2) :
    Tendsto (fun s => waveQ (qs c η s) f) atTop (𝓝 (limQ η f)) := by
  refine starProjection_tendsto (fun s => dom (qs c η s)) (T := tests η) ?_ (starProjection_apply_mem _ _) (fun t ht => inner_limQ f ht) ?_
  · rintro t ⟨ψ, s₀, lam, h, n, hn, rfl⟩
    exact ⟨fun s => cutV (cut_cw h (one_le_cast hn)) (fun z => √(qs c η s z)) (Real.continuous_sqrt.comp (continuous_qs c η s)),
      Eventually.of_forall fun s => cutV_mem_dom _ (relPt_cw h n) (continuous_qs c η s), cutV_tendsto _ hc hη⟩
  refine inner_tendsto_of_weak (C := ‖emb f‖) (fun s => norm_waveQ_le _ f) fun 𝒰 V h𝒰 hV => ?_
  change ∀ v : Q4, Tendsto (fun s => inner ℂ v (waveQ (qs c η s) f)) 𝒰 (𝓝 (inner ℂ v V)) at hV
  -- the weak limit is a wave of finite energy that is zero beyond the walls
  have hb : V ∈ base := mem_of_weak isClosed_base (Eventually.of_forall fun s => (waveQ_mem (qs c η s) f).1) hV
  have hz : (V 0 : ℍ → ℂ) =ᵐ[volume] fun z => bigTable.indicator 1 z * V 0 z :=
    weak_zero hc (U := fun s => waveQ (qs c η s) f) (C := ‖emb f‖) (fun s => waveQ_mem _ f)
      (fun s => (PiLp.norm_apply_le _ _).trans (norm_waveQ_le _ f)) h𝒰 (weak_comp hV 0)
  -- the same wave with the constant potential
  set V' : Q4 := WithLp.toLp 2 ![V 0, V 1, V 2, ((√η : ℝ) : ℂ) • V 0] with hV'
  have hl : V' ∈ lim η := by
    refine ⟨⟨(mem_base V').2 ((mem_base V).1 hb), hz⟩, ?_⟩
    exact Lp.coeFn_smul ((√η : ℝ) : ℂ) (V 0)
  have key : ∀ t ∈ tests η, inner ℂ t V' = inner ℂ t (emb f) := by
    rintro t ⟨ψ, s₀, lam, h, n, hn, rfl⟩
    set hC := cut_cw h (one_le_cast hn)
    set t₀ := cutV hC (fun _ => √η) continuous_const
    set ts : ℝ → Q4 := fun s => cutV hC (fun z => √(qs c η s z)) (Real.continuous_sqrt.comp (continuous_qs c η s))
    have hts : Tendsto ts 𝒰 (𝓝 t₀) := (cutV_tendsto hC hc hη).mono_left h𝒰
    have h1 : inner ℂ t₀ V = inner ℂ t₀ (emb f) := by
      refine tendsto_nhds_unique (inner_tendsto_strong_weak (C := ‖emb f‖) (fun s => norm_waveQ_le (qs c η s) f) hV hts) ?_
      refine (hts.inner tendsto_const_nhds).congr fun s => ?_
      exact (inner_starProjection_of_mem (fun s => dom (qs c η s)) s (emb f) (cutV_mem_dom hC (relPt_cw h n) (continuous_qs c η s))).symm
    -- the potential parts agree against `t₀`
    have h2 : inner ℂ (t₀ 3) (V 3) = inner ℂ (t₀ 3) (((√η : ℝ) : ℂ) • V 0) := by
      have a1 : Tendsto (fun s => inner ℂ (((√η : ℝ) : ℂ) • ts s 3) (waveQ (qs c η s) f 0)) 𝒰 (𝓝 (inner ℂ (((√η : ℝ) : ℂ) • t₀ 3) (V 0))) := by
        refine inner_tendsto_strong_weak (C := ‖emb f‖) (fun s => (PiLp.norm_apply_le _ _).trans (norm_waveQ_le _ f)) (weak_comp hV 0) ?_
        exact (((pr 3).continuous.tendsto t₀).comp hts).const_smul _
      have a2 := weak_comp hV 3 (t₀ 3)
      have a3 : ∀ s, inner ℂ (((√η : ℝ) : ℂ) • ts s 3) (waveQ (qs c η s) f 0) = inner ℂ (t₀ 3) (waveQ (qs c η s) f 3) := fun s => by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        have b1 : (waveQ (qs c η s) f 3 : ℍ → ℂ) =ᵐ[volume] fun z => ((√(qs c η s z) : ℝ) : ℂ) * waveQ (qs c η s) f 0 z := (waveQ_mem _ f).2
        have b2 : (ts s 3 : ℍ → ℂ) =ᵐ[volume] fun z => ((√(qs c η s z) : ℝ) : ℂ) * ts s 0 z := cutV_mul hC _ _
        have b3 : (t₀ 3 : ℍ → ℂ) =ᵐ[volume] fun z => ((√η : ℝ) : ℂ) * t₀ 0 z := cutV_mul hC _ _
        filter_upwards [b1, b2, b3, Lp.coeFn_smul ((√η : ℝ) : ℂ) (ts s 3), cutV_zero hC (fun _ => √η) continuous_const,
          cutV_zero hC (fun z => √(qs c η s z)) (Real.continuous_sqrt.comp (continuous_qs c η s))] with z d1 d2 d3 d4 d5 d6
        have d7 : ts s 0 z = t₀ 0 z := d6.trans d5.symm
        rw [d1, d3, d4, Pi.smul_apply, d2, d7, smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply]
        simp only [map_mul, Complex.conj_ofReal]
        ring
      simp only [a3] at a1
      have a4 := tendsto_nhds_unique a2 a1
      rw [a4, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← h1, inner_Q4, inner_Q4]
    show inner ℂ (t₀ 0) (V 0) + inner ℂ (t₀ 1) (V 1) + inner ℂ (t₀ 2) (V 2) + inner ℂ (t₀ 3) (((√η : ℝ) : ℂ) • V 0) = _
    rw [h2]
  -- so it is the limit
  have hd : (V' - limQ η f) 0 = 0 := by
    refine zero_of_orth hη ((lim η).sub_mem hl (limQ_mem η f)) fun t ht => ?_
    rw [inner_sub_right, key t ht, inner_limQ f ht, sub_self]
  have hd' : V 0 = limQ η f 0 := sub_eq_zero.1 hd
  have e : ∀ W : Q4, inner ℂ (emb f) W = inner ℂ f (W 0) := fun W => by rw [← inner_conj_symm, inner_emb, inner_conj_symm]
  show inner ℂ (emb f) V = inner ℂ (emb f) (limQ η f)
  rw [e, e, hd']

/-- On the tile the limit is `(L + 1 + η)⁻¹ f`, `L` the Laplacian with zero on the walls. -/
theorem limQ_graph {η : ℝ} (hη : 0 ≤ η) {f : L2} (hf : RelOdd f) :
    (res (limQ η f 0), res f - ((1 + η : ℝ) : ℂ) • res (limQ η f 0)) ∈ lapOp.closure.graph := by
  obtain ⟨b, ψ, s, lam, hb, -, -, -, -⟩ := exists_waveBasis
  have hV := limQ_mem η f
  have hR : RelOdd (limQ η f 0) := ((mem_base _).1 hV.1.1).2
  rw [(wave_spectral_theorem hb).2.2.2.2.1.2, mem_graph_diagOp]
  intro j
  have h2 := pair_tendsto (hb j).wave (limQ η f 0) hR (1 + η)
  have h3 : Tendsto (fun n : ℕ => ∫ z in bigTable, limQ η f 0 z * opw (1 + η) n (ψ j) z) atTop (𝓝 (6 * ∫ z in tile, f z * conj (ψ j z))) := by
    refine (pair_tendsto_zero (hb j).wave f hf).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← inner_test hη hV (hb j).wave hn, inner_limQ f ⟨_, _, _, (hb j).wave, n, hn, rfl⟩, inner_emb, inner_ind (cutV_zero _ _ _) f]
  have h4 := tendsto_nhds_unique h2 h3
  have h5 : ((ev (s j) + (1 + η) : ℝ) : ℂ) * ∫ z in tile, limQ η f 0 z * conj (ψ j z) = ∫ z in tile, f z * conj (ψ j z) :=
    mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) h4
  have e1 : b.repr (res (limQ η f 0)) j = ∫ z in tile, limQ η f 0 z * conj (ψ j z) := by
    rw [b.repr_apply_apply]; exact BilliardBound.inner_eq (b j) _ (hb j).rep (res_ae _)
  have e2 : b.repr (res f) j = ∫ z in tile, f z * conj (ψ j z) := by
    rw [b.repr_apply_apply]; exact BilliardBound.inner_eq (b j) _ (hb j).rep (res_ae _)
  show b.repr (res f - ((1 + η : ℝ) : ℂ) • res (limQ η f 0)) j = _
  have e3 : b.repr (res f - ((1 + η : ℝ) : ℂ) • res (limQ η f 0)) j =
      b.repr (res f) j - ((1 + η : ℝ) : ℂ) * b.repr (res (limQ η f 0)) j := by
    rw [map_sub, map_smul]; rfl
  rw [e3, e1, e2, ← h5]
  unfold ev
  push_cast
  ring

/-- **The Dirichlet walls, derived from the quantum equation with its real potential.** For every coupling `c > 0`, every `η ≥ 0` and every
`f ∈ L²` of the half-plane that is odd under the relabellings of the axes, let `u_s` be the wave of finite energy with
`(hypLap + c s² wallPot(−β(s, ·)) + 1 + η) u_s = f` on the whole half-plane, where nothing is asked at a wall (the space
`dom q` reads `max q 0`; for `η > 0` the potential with `η` is `≥ 0` everywhere once `s` is large, `qs_nonneg`). As `s → ∞`:

1. `u_s` converges in `L²`, with its gradient and with `√(potential) u_s`, to a wave `u`;
2. `u` is zero beyond the walls;
3. its potential energy is that of the constant `η` alone: none is left in the walls;
4. on the tile, `L u = f − (1 + η) u` for `L = lapOp.closure`, the self-adjoint Laplacian of functions that vanish on the walls. -/
theorem dirichlet_walls {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) {f : L2} (hf : RelOdd f) :
    ∃ U : Q4, Tendsto (fun s => waveQ (qs c η s) f) atTop (𝓝 U) ∧ Tendsto (fun s => wave (qs c η s) f) atTop (𝓝 (U 0)) ∧
      (∀ᵐ z, z ∉ bigTable → U 0 z = 0) ∧ ((U 3 : ℍ → ℂ) =ᵐ[volume] fun z => ((√η : ℝ) : ℂ) * U 0 z) ∧
      (res (U 0), res f - ((1 + η : ℝ) : ℂ) • res (U 0)) ∈ lapOp.closure.graph := by
  have h := waveQ_tendsto hc hη f
  have hm := limQ_mem η f
  refine ⟨limQ η f, h, ((pr 0).continuous.tendsto _).comp h, ?_, hm.2, limQ_graph hη hf⟩
  have h0 : (limQ η f 0 : ℍ → ℂ) =ᵐ[volume] fun z => bigTable.indicator 1 z * limQ η f 0 z := hm.1.2
  filter_upwards [h0] with z hz hzb
  rw [hz, indicator_of_notMem hzb, zero_mul]

end RH.GravityLaw.QuantumWalls
