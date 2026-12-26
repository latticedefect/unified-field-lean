import Vendor.Whole.Dec26.DiracTwistor.AngularRegular
import Vendor.Whole.Dec26.DiracTwistor.AngularExist

/-!
# Every whole number keeps a value of the electron's constant when the hole turns

Tom, 2026-12-26: "push it and chase".

`constant_near` (`AngularValues.lean`) says where the constant can be: within `max(|aω|, |aμ|)` of one of `±(n + |k| + ½)`. Here is the other direction.

* `limit_is_solution`: a limit of polynomial pairs that satisfies the equation in the space of square-integrable pairs is a true solution, differentiable between the poles and bounded.
* **`value_near_each`**: for any spin `a`, energy `ω` and rest mass `μ`, near each of the numbers `±(n + |k| + ½)`, within `max(|aω|, |aμ|)`, there is a value of the constant with a bounded solution.

**What it teaches.** Turning the hole cannot remove a value. The electron's angular equation around a hole of any spin has as many values as around a hole at rest, and the same list labels them. This also gives solutions of
the angular equations with spin on, which the tree did not have: they are limits of polynomials in `cos θ`.

**Triviality check.** No smallness is assumed. When the bound is large the bands overlap, and the theorem says that each band holds a value, not that they are different; for that see `AngularOne.lean`, and `GlobalValue.lean` for every spin.

The values as functions of `aω` and `aμ` are in `SpinValue.lean`.

What is not here: that all bounded solutions together fill the space with spin on.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

variable {a w μ : ℝ}

/-- **A limit of polynomial pairs that satisfies the equation is a regular solution**, and the limit is its vector. -/
theorem limit_is_solution_vec (m : ℕ) {l : ℝ} {S : Lp Two 2 angν} (hS : S ≠ 0) {s : ℕ → ℂ[X] × ℂ[X]} (h1 : Tendsto (fun n => polι m (s n)) atTop (𝓝 S))
    (h2 : Tendsto (fun n => polι m (polT m (s n))) atTop (𝓝 ((l : ℂ) • S + spinOp a w μ S))) : ∃ (Sm Sp : ℝ → ℂ) (h : AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l Sm Sp), h.pair.memL.toLp = S := by
  set f := (l : ℂ) • S + spinOp a w μ S with hf
  set h₀ : One := part 0 f with hh0
  set h₁ : One := -flipL (part 1 f) with hh1
  let V : ℝ → ℂ := solFrom m h₀
  let U : ℝ → ℂ := fun θ => solFrom m h₁ (Real.pi - θ)
  have hr : ∀ θ ∈ Ioo 0 Real.pi, Real.pi - θ ∈ Ioo 0 Real.pi := fun θ hθ => ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have cV : ContinuousOn V (Ioo 0 Real.pi) := solFrom_cont m h₀
  have cU : ContinuousOn U (Ioo 0 Real.pi) := (solFrom_cont m h₁).comp (by fun_prop) hr
  -- the pointwise limits
  have pV : ∀ θ ∈ Ioo 0 Real.pi, Tendsto (fun n => polp m (s n).2 θ) atTop (𝓝 (V θ)) := fun θ hθ => by
    have e : ∀ n, polp m (s n).2 θ = solFrom m (part 0 (polι m (polT m (s n)))) θ := fun n => (polPair m (s n)).sol hθ
    simp only [e]
    exact (((solFrom_continuous m hθ).comp (part 0).continuous).tendsto f).comp h2
  have pU : ∀ θ ∈ Ioo 0 Real.pi, Tendsto (fun n => polm m (s n).1 θ) atTop (𝓝 (U θ)) := fun θ hθ => by
    have e : ∀ n, polm m (s n).1 θ = solFrom m (-flipL (part 1 (polι m (polT m (s n))))) (Real.pi - θ) := fun n => (polPair m (s n)).sol' hθ
    simp only [e]
    exact (((solFrom_continuous m (hr θ hθ)).comp (flipL.continuous.comp (part 1).continuous).neg).tendsto f).comp h2
  -- so they are the limit vector, almost everywhere
  have hSae : ∀ᵐ t ∂angν, S t 0 = ((√(Real.sin t) : ℝ) : ℂ) * U t ∧ S t 1 = ((√(Real.sin t) : ℝ) : ℂ) * V t := by
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    have hall : ∀ᵐ t ∂angν, ∀ n, polι m (s (ns n)) t = vec (polm m (s (ns n)).1) (polp m (s (ns n)).2) t := ae_all_iff.2 fun n => (polPair m (s (ns n))).memL.coeFn_toLp
    filter_upwards [hae, hall, ae_restrict_mem measurableSet_Ioo] with t e1 e2 ht
    simp only [e2] at e1
    have comp : ∀ i : Fin 2, Tendsto (fun n => vec (polm m (s (ns n)).1) (polp m (s (ns n)).2) t i) atTop (𝓝 (S t i)) := fun i => ((EuclideanSpace.proj i : Two →L[ℂ] ℂ).continuous.tendsto _).comp e1
    constructor
    · refine tendsto_nhds_unique (comp 0) ?_
      simpa [vec] using ((pU t ht).comp hns.tendsto_atTop).const_mul ((√(Real.sin t) : ℝ) : ℂ)
    · refine tendsto_nhds_unique (comp 1) ?_
      simpa [vec] using ((pV t ht).comp hns.tendsto_atTop).const_mul ((√(Real.sin t) : ℝ) : ℂ)
  -- the sources
  let G₁ : ℝ → ℂ := fun t => l * U t + spin₁ a w μ U V t
  let G₂ : ℝ → ℂ := fun t => l * V t + spin₂ a w μ U V t
  have cc : Continuous fun t : ℝ => ((μ * a * Real.cos t : ℝ) : ℂ) := by fun_prop
  have cs : Continuous fun t : ℝ => Complex.I * ((a * w * Real.sin t : ℝ) : ℂ) := by fun_prop
  have c1 : ContinuousOn G₁ (Ioo 0 Real.pi) := (continuousOn_const.mul cU).add ((cc.continuousOn.mul cU).add (cs.continuousOn.mul cV))
  have c2 : ContinuousOn G₂ (Ioo 0 Real.pi) := (continuousOn_const.mul cV).add (((cc.continuousOn.mul cV).neg).sub (cs.continuousOn.mul cU))
  have hfae : ∀ᵐ t ∂angν, f t = (l : ℂ) • S t + spinMat a w μ t (S t) := by
    filter_upwards [Lp.coeFn_add ((l : ℂ) • S) (spinOp a w μ S), Lp.coeFn_smul (l : ℂ) S, spinOp_ae a w μ S] with t e1 e2 e3
    rw [hf, e1, Pi.add_apply, e2, e3, Pi.smul_apply]
  have hG1 : ∀ᵐ t ∂angν, h₀ t = ((√(Real.sin t) : ℝ) : ℂ) * G₁ t := by
    filter_upwards [part_ae 0 f, hfae, hSae] with t e1 e2 e3
    rw [hh0, e1, e2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spinMat, Matrix.cons_val_zero, e3.1, e3.2, G₁, spin₁]
    ring
  have hG2 : ∀ᵐ t ∂angν, part 1 f t = ((√(Real.sin t) : ℝ) : ℂ) * G₂ t := by
    filter_upwards [part_ae 1 f, hfae, hSae] with t e1 e2 e3
    rw [e1, e2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spinMat, Matrix.cons_val_one, Matrix.cons_val_fin_one, e3.1, e3.2, G₂, spin₂]
    ring
  have hG2' : ∀ᵐ t ∂angν, h₁ t = ((√(Real.sin t) : ℝ) : ℂ) * -G₂ (Real.pi - t) := by
    filter_upwards [Lp.coeFn_neg (flipL (part 1 f)), flipL_ae (part 1 f), flip_mp.quasiMeasurePreserving.ae hG2] with t e1 e2 e3
    rw [hh1, e1, Pi.neg_apply, e2, e3, Real.sin_pi_sub]
    ring
  have c2' : ContinuousOn (fun t => -G₂ (Real.pi - t)) (Ioo 0 Real.pi) := (c2.comp (by fun_prop) hr).neg
  -- the derivatives
  have dV : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt V (-Complex.I * G₁ θ - (((m + 1 / 2) / Real.sin θ + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * V θ) θ := fun θ hθ => solFrom_deriv m c1 hG1 hθ
  have dU : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt U (-Complex.I * G₂ θ - ((-((m + 1 / 2) / Real.sin θ) + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * U θ) θ := fun θ hθ => by
    have hd : HasDerivAt (fun x : ℝ => Real.pi - x) (-1) θ := by simpa using (hasDerivAt_id' θ).const_sub Real.pi
    refine ((solFrom_deriv m c2' hG2' (hr θ hθ)).scomp θ hd).congr_deriv ?_
    rw [Real.sin_pi_sub, Real.cos_pi_sub, Complex.real_smul, sub_sub_cancel]
    push_cast; ring
  -- the bounds
  have hπ := Real.pi_pos
  have nV : ∀ θ ∈ Ioo 0 Real.pi, θ ≤ Real.pi / 2 → ‖V θ‖ ≤ ‖h₀‖ := fun θ hθ h => solFrom_near m h₀ hθ h
  have nU : ∀ θ ∈ Ioo 0 Real.pi, Real.pi / 2 ≤ θ → ‖U θ‖ ≤ ‖h₁‖ := fun θ hθ h => solFrom_near m h₁ (hr θ hθ) (by linarith)
  have hl : ∀ t : ℝ, ∀ σ : ℝ, |σ| ≤ 1 → ‖((l + σ * (μ * a * Real.cos t) : ℝ) : ℂ)‖ ≤ |l| + |μ * a| := fun t σ hσ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_mul (μ * a)]
    calc |σ| * (|μ * a| * |Real.cos t|) ≤ 1 * (|μ * a| * 1) := by gcongr; exact Real.abs_cos_le_one t
      _ = _ := by ring
  have weighted : ∀ (i : Fin 2) (X : ℝ → ℂ), (∀ᵐ t ∂angν, S t i = ((√(Real.sin t) : ℝ) : ℂ) * X t) → IntegrableOn (fun t => ((Real.sin t : ℝ) : ℂ) * X t) (Ioo 0 Real.pi) := fun i X hX => by
    have hi : Integrable (fun t => part i S t) angν := (Lp.memLp (part i S)).integrable one_le_two
    have hc : Continuous fun t : ℝ => ((√(Real.sin t) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Real.continuous_sin)
    refine (hi.bdd_mul (c := 1) hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)).congr ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 (Real.sin_le_one t)
    · filter_upwards [part_ae i S, hX, ae_restrict_mem measurableSet_Ioo] with t e1 e2 ht
      rw [e1, e2, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sin_pos_of_mem_Ioo ht).le]
  have sV := weighted 1 V (hSae.mono fun _ h => h.2)
  have sU := weighted 0 U (hSae.mono fun _ h => h.1)
  have right : Ioo (Real.pi / 2) Real.pi ⊆ Ioo 0 Real.pi := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have left : Ioo 0 (Real.pi / 2) ⊆ Ioo 0 Real.pi := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have iG1 : IntegrableOn G₁ (Ioo (Real.pi / 2) Real.pi) := by
    have iA : IntegrableOn (fun t => ((l + 1 * (μ * a * Real.cos t) : ℝ) : ℂ) * U t) (Ioo (Real.pi / 2) Real.pi) := by
      refine Integrable.of_bound ((((by fun_prop : Continuous fun t : ℝ => ((l + 1 * (μ * a * Real.cos t) : ℝ) : ℂ)).continuousOn.mul cU).mono right).aestronglyMeasurable measurableSet_Ioo) ((|l| + |μ * a|) * ‖h₁‖)
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
      rw [norm_mul]
      exact mul_le_mul (hl t 1 (by simp)) (nU t (right ht) ht.1.le) (norm_nonneg _) (by positivity)
    refine (iA.add ((sV.mono_set right).const_mul (Complex.I * ((a * w : ℝ) : ℂ)))).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.add_apply, G₁, spin₁]
    push_cast; ring
  have iG2 : IntegrableOn G₂ (Ioo 0 (Real.pi / 2)) := by
    have iA : IntegrableOn (fun t => ((l + (-1) * (μ * a * Real.cos t) : ℝ) : ℂ) * V t) (Ioo 0 (Real.pi / 2)) := by
      refine Integrable.of_bound ((((by fun_prop : Continuous fun t : ℝ => ((l + (-1) * (μ * a * Real.cos t) : ℝ) : ℂ)).continuousOn.mul cV).mono left).aestronglyMeasurable measurableSet_Ioo) ((|l| + |μ * a|) * ‖h₀‖)
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
      rw [norm_mul]
      exact mul_le_mul (hl t (-1) (by simp)) (nV t (left ht) ht.2.le) (norm_nonneg _) (by positivity)
    refine (iA.sub ((sU.mono_set left).const_mul (Complex.I * ((a * w : ℝ) : ℂ)))).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.sub_apply, G₂, spin₂]
    push_cast; ring
  have iG2' : IntegrableOn (fun t => -G₂ (Real.pi - t)) (Ioo (Real.pi / 2) Real.pi) := by
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) Real.pi).restrict_preimage (s := Ioo 0 (Real.pi / 2)) measurableSet_Ioo
    have e : (fun t : ℝ => Real.pi - t) ⁻¹' Ioo 0 (Real.pi / 2) = Ioo (Real.pi / 2) Real.pi := by ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [e] at hmp
    exact ((hmp.integrable_comp iG2.aestronglyMeasurable).2 iG2).neg
  set N₁ := ∫ t in Ioo (Real.pi / 2) Real.pi, ‖G₁ t‖ with hN1
  set N₂ := ∫ t in Ioo (Real.pi / 2) Real.pi, ‖-G₂ (Real.pi - t)‖ with hN2
  have hN1' : 0 ≤ N₁ := integral_nonneg fun _ => norm_nonneg _
  have hN2' : 0 ≤ N₂ := integral_nonneg fun _ => norm_nonneg _
  have bV : ∀ θ ∈ Ioo 0 Real.pi, ‖V θ‖ ≤ ‖h₀‖ + N₁ := fun θ hθ => by
    rcases le_total θ (Real.pi / 2) with h | h
    · linarith [nV θ hθ h]
    · exact solFrom_far m hG1 iG1 hθ h
  have bU : ∀ θ ∈ Ioo 0 Real.pi, ‖U θ‖ ≤ ‖h₁‖ + N₂ := fun θ hθ => by
    rcases le_total θ (Real.pi / 2) with h | h
    · exact solFrom_far m hG2' iG2' (hr θ hθ) (by linarith)
    · linarith [nU θ hθ h]
  suffices sol : AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l U V by
    refine ⟨U, V, sol, Lp.ext ?_⟩
    filter_upwards [sol.pair.memL.coeFn_toLp, hSae] with t e1 e2
    rw [e1]
    ext i; fin_cases i
    · show ((√(Real.sin t) : ℝ) : ℂ) * U t = S t 0
      rw [e2.1]
    · show ((√(Real.sin t) : ℝ) : ℂ) * V t = S t 1
      rw [e2.2]
  refine ⟨fun θ hθ => (dU θ hθ).differentiableAt, fun θ hθ => (dV θ hθ).differentiableAt, fun θ hθ => ?_, fun θ hθ => ?_, ?_, ?_⟩
  · rw [angM, (dV θ hθ).deriv]
    simp only [G₁, spin₁]
    push_cast
    linear_combination (-(a * w * Complex.sin θ * V θ)) * Complex.I_mul_I
  · rw [angP, (dU θ hθ).deriv]
    simp only [G₂, spin₂]
    push_cast
    linear_combination (a * w * Complex.sin θ * U θ) * Complex.I_mul_I
  · refine ⟨max (‖h₁‖ + N₂) (‖h₀‖ + N₁), fun θ hθ => ⟨(bU θ hθ).trans (le_max_left _ _), (bV θ hθ).trans (le_max_right _ _)⟩⟩
  · by_contra hcon
    push Not at hcon
    refine hS ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    filter_upwards [hSae, ae_restrict_mem measurableSet_Ioo] with t e1 ht
    obtain ⟨z1, z2⟩ := hcon t ht
    ext i; fin_cases i
    · show S t 0 = 0
      rw [e1.1, z1, mul_zero]
    · show S t 1 = 0
      rw [e1.2, z2, mul_zero]

theorem limit_is_solution (m : ℕ) {l : ℝ} {S : Lp Two 2 angν} (hS : S ≠ 0) {s : ℕ → ℂ[X] × ℂ[X]} (h1 : Tendsto (fun n => polι m (s n)) atTop (𝓝 S))
    (h2 : Tendsto (fun n => polι m (polT m (s n))) atTop (𝓝 ((l : ℂ) • S + spinOp a w μ S))) : ∃ Sm Sp : ℝ → ℂ, AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l Sm Sp := by
  obtain ⟨Sm, Sp, h, _⟩ := limit_is_solution_vec m hS h1 h2
  exact ⟨Sm, Sp, h⟩

/-- The values without spin grow with the degree. -/
theorem polT_grow (m n : ℕ) (ν : ℝ) (v : ℂ[X] × ℂ[X]) (h0 : v ≠ 0) (h : polT m v = (ν : ℂ) • v) (hv : ∀ y ∈ polF n, ⟪polι m y, polι m v⟫_ℂ = 0) : (n : ℝ) ≤ |ν| := by
  obtain ⟨j, hj, hmem⟩ := polT_value_mem m h0 h
  have hnj : n < j := by
    by_contra hle
    push Not at hle
    have := hv v (polF_mono hle hmem)
    exact h0 (polι_injective m (by rw [inner_self_eq_zero.1 this, map_zero]))
  have h2 : ν ^ 2 = ((j + m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hj
  rw [← Real.sqrt_sq_eq_abs, h2, Real.sqrt_sq (Nat.cast_nonneg _)]
  exact_mod_cast (by omega : n ≤ j + m + 1)

/-- For positive angular momentum about the axis. -/
theorem value_near_each_pos (a w μ : ℝ) (m n : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ (l : ℝ) (Sm Sp : ℝ → ℂ), AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l Sm Sp ∧ |l - σ * (n + m + 1)| ≤ max |a * w| |a * μ| := by
  obtain ⟨Φ, h0, hΦ⟩ := polT_exists m n (σ := (σ : ℂ)) (by exact_mod_cast hσ)
  obtain ⟨l, S, s, hl, hS, h1, h2⟩ := exists_limit_value (polι_injective m) (T := polT m) (F := polF) (fun x y => green_inner (polPair m x) (polPair m y)) polF_mono polF_finite (polT_mem m) polF_cover
    (polι_dense m) (polT_grow m) (spinOp a w μ) (spinOp_symm a w μ) ((abs_nonneg _).trans (le_max_left |a * w| |a * μ|)) (spinOp_norm a w μ) (lam := σ * (n + m + 1)) h0 (by rw [hΦ]; push_cast; rfl)
  obtain ⟨Sm, Sp, h⟩ := limit_is_solution m (a := a) (w := w) (μ := μ) (fun h => by rw [h, norm_zero] at hS; exact zero_ne_one hS) h1 h2
  exact ⟨l, Sm, Sp, h, hl⟩

/-- **Every whole number keeps a value near it when the hole turns.** For any spin `a`, energy `ω`, rest mass `μ` and half-integer `k`, and each `±(n + |k| + ½)`, there is a solution bounded between the poles whose constant is
within `max(|aω|, |aμ|)` of it. -/
theorem value_near_each (a w μ : ℝ) {k : ℝ} (m n : ℕ) (hk : |k| = m + 1 / 2) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ (l : ℝ) (Sm Sp : ℝ → ℂ), AngSol a w k μ l Sm Sp ∧ |l - σ * (n + |k| + 1 / 2)| ≤ max |a * w| |a * μ| := by
  have hm : σ * (n + |k| + 1 / 2) = σ * (n + m + 1) := by rw [hk]; ring
  rw [hm]
  rcases le_total 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk
    rw [hk]
    exact value_near_each_pos a w μ m n hσ
  · rw [abs_of_nonpos h0] at hk
    obtain ⟨l, Sm, Sp, h, hl⟩ := value_near_each_pos a (-w) (-μ) m n hσ
    rw [← hk] at h
    have := h.swap
    rw [neg_neg, neg_neg, neg_neg] at this
    exact ⟨l, Sp, Sm, this, by simpa only [mul_neg, abs_neg] using hl⟩

end RH.DiracTwistor
