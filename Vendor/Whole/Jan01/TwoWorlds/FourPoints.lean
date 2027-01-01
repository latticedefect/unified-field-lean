import Vendor.Whole.Dec24.GravityLaw.ManyPoints.StateSymmetry
import Vendor.Whole.Jan01.TwoWorlds.Each

/-!
# The distance of two tables is not a sum of a part for each

**In plain words.** Put two tables each at one of two places, in the four ways. For a coupling that is a part for the one plus a part for the other, the four values cancel: both here, both there, less the two mixed ones. For the squared distance they do not: it is zero twice and then
positive twice.

* `put J p`: the configuration with the table `i` at the place `p (J i)`. **`four_points`**: the four values of `RH.GravityLaw.ManyPoints.coupling` do not cancel, for two neighbours on a ring of any number of tables.
* `exists_probe`: a smooth state of one table that sees two given places, and for each place a state that looks only near it.
* `probe_core`: the product of such states is a smooth function of the tables with compact support, where the Hamiltonian is a formula.
* **`reads_coupling`**: looking near a configuration one reads the coupling there.

Used by name: `coupling`, `gap`, `isCore_of_compact`, `memLp_coupling_core`, `tc`, `rot_ne` (`Dec24/GravityLaw/ManyPoints`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoWorlds

open Complex Set Filter MeasureTheory RH.GravityLaw.ManyPoints RH.BilliardBound UpperHalfPlane

open scoped Topology InnerProductSpace ComplexConjugate ENNReal

variable {N : ℕ}

/-! ## 1. Four configurations -/

/-- The table `a` at `P`, the table `b` at `Q`, the others at `O`. -/
def put (a b : Fin N) (O P Q : ℍ) : Fin N → ℍ := fun i => if i = a then P else if i = b then Q else O

/-- **The coupling is not a sum of parts.** -/
theorem four_points (hN : 2 ≤ N) (a : Fin N) {P Q : ℍ} (h : P ≠ Q) :
    coupling (put a (finRotate N a) P P P) - coupling (put a (finRotate N a) P P Q) - coupling (put a (finRotate N a) P Q P) + coupling (put a (finRotate N a) P Q Q) < 0 := by
  have hb := rot_ne hN a
  simp only [coupling, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_neg' (fun i _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
  · simp only [gap, put]
    have e : finRotate N i = finRotate N a ↔ i = a := (finRotate N).injective.eq_iff
    simp only [e]
    have hs := sq_nonneg (dist P Q)
    have hc := dist_comm Q P
    split_ifs <;> simp only [dist_self, hc] <;> nlinarith
  · simp only [gap, put, if_pos, if_neg hb]
    have hs : 0 < dist P Q := dist_pos.2 h
    simp only [dist_self, dist_comm Q P]
    nlinarith

/-! ## 2. Probes -/

/-- The open table in the complex plane. -/
def tileC : Set ℂ := {w | 0 < w.re ∧ w.re < 1 / 2 ∧ 1 < Complex.normSq w ∧ 0 < w.im}

theorem isOpen_tileC : IsOpen tileC :=
  (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_normSq).inter (isOpen_lt continuous_const Complex.continuous_im)))

/-- A smooth function of one table that is zero off a compact part of it. -/
structure Probe (f : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ tileC
  nonneg : ∀ w, 0 ≤ f w
  le : ∀ w, f w ≤ 2

theorem exists_probe {P Q : ℍ} (hP : P ∈ tile) (hQ : Q ∈ tile) : ∃ f : ℂ → ℝ, Probe f ∧ 0 < f P ∧ 0 < f Q := by
  have mem : ∀ {z : ℍ}, z ∈ tile → tileC ∈ 𝓝 (z : ℂ) := fun {z} hz => isOpen_tileC.mem_nhds ⟨hz.1, hz.2.1, hz.2.2, z.im_pos⟩
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := 2) (mem hP)
  obtain ⟨g, k1, k2, k3, k4, k5⟩ := exists_contDiff_tsupport_subset (n := 2) (mem hQ)
  have hf : ∀ w, f w ∈ Icc (0 : ℝ) 1 := fun w => h4 ⟨w, rfl⟩
  have hg : ∀ w, g w ∈ Icc (0 : ℝ) 1 := fun w => k4 ⟨w, rfl⟩
  refine ⟨f + g, ⟨h3.add k3, h2.add k2, (tsupport_add f g).trans (union_subset h1 k1), fun w => add_nonneg (hf w).1 (hg w).1, fun w => ?_⟩, ?_, ?_⟩
  · have := (hf w).2; have := (hg w).2; show f w + g w ≤ 2; linarith
  · show 0 < f P + g P; have := (hg P).1; rw [h5]; linarith
  · show 0 < f Q + g Q; have := (hf Q).1; rw [k5]; linarith

section probe

variable {f : ℂ → ℝ} (hf : Probe f)
include hf

theorem Probe.memLp : MemLp (fun z : ℍ => ((f z : ℝ) : ℂ)) 2 muT :=
  MemLp.of_bound (Complex.continuous_ofReal.comp (hf.smooth.continuous.comp continuous_coe)).aestronglyMeasurable 2
    (ae_of_all _ fun z => by rw [Complex.norm_real, Real.norm_of_nonneg (hf.nonneg _)]; exact hf.le _)

/-- The probe as a state of one table. -/
def Probe.vec : H := hf.memLp.toLp _

/-- The same probe on every table. -/
def probeF (f : ℂ → ℝ) (N : ℕ) (ζ : Fin N → ℂ) : ℂ := ((∏ i, f (ζ i) : ℝ) : ℂ)

theorem Probe.core (N : ℕ) : IsCore (probeF f N) := by
  have hK : IsCompact (Set.pi univ fun _ : Fin N => tsupport f) := isCompact_univ_pi fun _ => hf.compact
  have hs : tsupport (probeF f N) ⊆ Set.pi univ fun _ : Fin N => tsupport f := by
    refine closure_minimal (fun ζ hζ i _ => subset_tsupport f ?_) hK.isClosed
    intro h0
    exact hζ (by show ((∏ i, f (ζ i) : ℝ) : ℂ) = 0; rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]; simp)
  refine isCore_of_compact ?_ (hK.of_isClosed_subset (isClosed_tsupport _) hs) fun ζ hζ i => hf.inside (hs hζ i trivial)
  have h1 : ContDiff ℝ 2 fun ζ : Fin N → ℂ => ∏ i, f (ζ i) := contDiff_prod fun i _ => hf.smooth.comp (contDiff_apply ℝ ℂ i)
  exact Complex.ofRealCLM.contDiff.comp h1

theorem Probe.cv_eq (N : ℕ) : cv none (⟨probeF f N, hf.core N⟩ : Core N) = prodVec fun _ => hf.vec := by
  refine Lp.ext ?_
  filter_upwards [cv_ae none (⟨probeF f N, hf.core N⟩ : Core N), prodVec_ae_of (fun _ => hf.vec) fun _ => hf.memLp.coeFn_toLp] with z a b
  rw [a, b]
  show ((∏ i, f (z i) : ℝ) : ℂ) = _
  push_cast; rfl

/-- The coupling times the probe. -/
def Probe.coup (N : ℕ) : HN N := (memLp_coupling_core N (hf.core N)).toLp _

/-! ## 3. Looking near a configuration -/

/-- A state that looks only at the set `A`, and that the probe sees with the weight `1`. -/
theorem exists_look {A : Set ℍ} (hA : IsOpen A) {P : ℍ} (hP : P ∈ A) (ht : P ∈ tile) (hpos : ∀ z ∈ A, 0 < f z) :
    ∃ (c : ℝ) (g : H), 0 ≤ c ∧ (g : ℍ → ℂ) =ᵐ[muT] A.indicator (fun _ => (c : ℂ)) ∧ ⟪g, hf.vec⟫_ℂ = 1 := by
  have hm : MeasurableSet A := hA.measurableSet
  have hc : Continuous fun z : ℍ => f z := hf.smooth.continuous.comp continuous_coe
  have hi : Integrable (fun z : ℍ => f z) muT := Integrable.of_bound hc.aestronglyMeasurable 2 (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hf.nonneg _)]; exact hf.le _)
  have hmu : 0 < muT A := by
    rw [Measure.restrict_apply hm]
    exact (hA.inter isOpen_tile).measure_pos _ ⟨P, hP, ht⟩
  have hm0 : 0 < ∫ z in A, f z ∂muT := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => hf.nonneg _) hi.integrableOn]
    refine lt_of_lt_of_le hmu (measure_mono fun z hz => ⟨(hpos z hz).ne', hz⟩)
  refine ⟨(∫ z in A, f z ∂muT)⁻¹, indicatorConstLp 2 hm (measure_ne_top _ _) (((∫ z in A, f z ∂muT)⁻¹ : ℝ) : ℂ), (inv_pos.2 hm0).le, indicatorConstLp_coeFn, ?_⟩
  rw [L2.inner_def]
  have e : ∫ z, ⟪(indicatorConstLp 2 hm (measure_ne_top muT A) (((∫ z in A, f z ∂muT)⁻¹ : ℝ) : ℂ) : ℍ → ℂ) z, (hf.vec : ℍ → ℂ) z⟫_ℂ ∂muT =
      ∫ z, A.indicator (fun z : ℍ => (((∫ z in A, f z ∂muT)⁻¹ * f z : ℝ) : ℂ)) z ∂muT := by
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hm) (hμs := measure_ne_top muT A) (c := (((∫ z in A, f z ∂muT)⁻¹ : ℝ) : ℂ)), hf.memLp.coeFn_toLp] with z a b
    have b' : (hf.vec : ℍ → ℂ) z = ((f z : ℝ) : ℂ) := b
    rw [a, b', RCLike.inner_apply]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem hz, Complex.conj_ofReal]; push_cast; ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  rw [e, integral_indicator hm, integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hm0.ne', ofReal_one]

/-- **Looking near a configuration one reads the coupling there.** -/
theorem reads_coupling {A : Fin N → Set ℍ} {g : Fin N → H} {c : Fin N → ℝ} (h0 : ∀ i, 0 ≤ c i) (hg : ∀ i, (g i : ℍ → ℂ) =ᵐ[muT] (A i).indicator fun _ => (c i : ℂ))
    (h1 : ∀ i, ⟪g i, hf.vec⟫_ℂ = 1) {d δ : ℝ} (hd : ∀ z : Fin N → ℍ, (∀ i, z i ∈ A i) → |coupling z - d| ≤ δ) : ‖⟪prodVec g, hf.coup N⟫_ℂ - d‖ ≤ δ := by
  obtain ⟨x, hx⟩ : ∃ x : HN N, x = prodVec fun _ => hf.vec := ⟨_, rfl⟩
  have e1 : ⟪prodVec g, x⟫_ℂ = 1 := by rw [hx, inner_prodVec]; exact Finset.prod_eq_one fun i _ => h1 i
  let w : (Fin N → ℍ) → ℝ := fun z => ∏ i, (A i).indicator (fun _ => c i) (z i) * f (z i)
  have w0 : ∀ z, 0 ≤ w z := fun z => Finset.prod_nonneg fun i _ => mul_nonneg (indicator_nonneg (fun _ _ => h0 i) _) (hf.nonneg _)
  have ag := prodVec_ae_of g hg
  have ax : (x : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∏ i, ((f (z i) : ℝ) : ℂ) := by rw [hx]; exact prodVec_ae_of (fun _ => hf.vec) fun _ => hf.memLp.coeFn_toLp
  have conjg : ∀ z : Fin N → ℍ, conj (∏ i, (A i).indicator (fun _ => (c i : ℂ)) (z i)) * ∏ i, ((f (z i) : ℝ) : ℂ) = ((w z : ℝ) : ℂ) := fun z => by
    rw [map_prod, ← Finset.prod_mul_distrib]
    simp only [w]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    by_cases hz : z i ∈ A i
    · rw [indicator_of_mem hz, indicator_of_mem hz, Complex.conj_ofReal]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  have i1 : Integrable (fun z => ((w z : ℝ) : ℂ)) (muN N) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (prodVec g) x).congr ?_
    filter_upwards [ag, ax] with z a b
    rw [a, b, RCLike.inner_apply, mul_comm, conjg]
  have i1' : Integrable w (muN N) := by simpa using i1.re
  have s1 : ∫ z, w z ∂muN N = 1 := by
    have : ∫ z, ((w z : ℝ) : ℂ) ∂muN N = 1 := by
      rw [← e1, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ag, ax] with z a b
      rw [a, b, RCLike.inner_apply, mul_comm, conjg]
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have e2 : ⟪prodVec g, hf.coup N⟫_ℂ - d = ∫ z, (((coupling z - d) * w z : ℝ) : ℂ) ∂muN N := by
    have e3 : ⟪prodVec g, hf.coup N⟫_ℂ - d = ⟪prodVec g, hf.coup N - (d : ℂ) • x⟫_ℂ := by rw [inner_sub_right, inner_smul_right, e1, mul_one]
    rw [e3, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ag, ax, (memLp_coupling_core N (hf.core N)).coeFn_toLp, Lp.coeFn_sub (hf.coup N) ((d : ℂ) • x), Lp.coeFn_smul (d : ℂ) x] with z a b k l m
    have k' : (hf.coup N : (Fin N → ℍ) → ℂ) z = ((coupling z : ℝ) : ℂ) * probeF f N (cz z) := k
    have k2 : probeF f N (cz z) = ∏ i, ((f (z i) : ℝ) : ℂ) := by show ((∏ i, f (z i) : ℝ) : ℂ) = _; push_cast; rfl
    rw [a, l, Pi.sub_apply, m, Pi.smul_apply, b, k', k2, RCLike.inner_apply, smul_eq_mul]
    have := conjg z
    push_cast at this ⊢
    linear_combination ((coupling z : ℂ) - d) * this
  rw [e2, ← mul_one δ, ← s1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i1'.const_mul δ) (ae_of_all _ fun z => ?_)
  rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (w0 z)]
  by_cases hz : ∀ i, z i ∈ A i
  · exact mul_le_mul_of_nonneg_right (hd z hz) (w0 z)
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have : w z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [indicator_of_notMem hi, zero_mul])
    rw [this, mul_zero, mul_zero]

end probe

end RH.TwoWorlds
