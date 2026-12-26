import Vendor.Whole.Dec25.WeakCoupling.SharedLink
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Means over `k` independent copies

What the gluing of `k` plaquettes on one link needs, for any law `ν` on a compact space.

* `tilted_map`: a measure-preserving map carries a Gibbs state to a Gibbs state. `pi_tilted`: independent copies with one weight each are the product of the
  one-copy Gibbs states.
* `lf f t P = ∑ t_j f(P_j)`. `mean_lf`, `mean_lf_mul`: its first two moments when `f` has mean zero.
* **`mean_cross`**: for `a`, `b` of mean zero with `E[ab] = 0`, the mean square of `lf a t · lf b t' - lf b t · lf a t'` is
  `2 E[a²] E[b²] (|t|² |t'|² - ⟨t, t'⟩²)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ScaleSplit

open MeasureTheory ProbabilityTheory Finset

section Tilt

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}

/-- A measure-preserving map carries a Gibbs state to a Gibbs state. -/
theorem tilted_map {g : Ω → Ω'} (hg : MeasurePreserving g μ μ') {E : Ω' → ℝ} (hE : Measurable E) :
    MeasurePreserving g (μ.tilted fun ω => E (g ω)) (μ'.tilted E) := by
  refine ⟨hg.measurable, ?_⟩
  ext s hs
  have hn : ∫ ω, Real.exp (E (g ω)) ∂μ = ∫ x, Real.exp (E x) ∂μ' := by
    rw [← hg.map_eq, integral_map hg.measurable.aemeasurable hE.exp.aestronglyMeasurable]
  rw [Measure.map_apply hg.measurable hs, tilted_apply' _ _ (hg.measurable hs), tilted_apply' _ _ hs, hn,
    ← hg.setLIntegral_comp_preimage hs ((hE.exp.div_const _).ennreal_ofReal)]

variable {G : Type*} [MeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

/-- Independent copies with one weight each: the product of the one-copy Gibbs states. -/
theorem pi_tilted_fintype {ι : Type*} [Fintype ι] {f : G → ℝ} (hf : Integrable (fun x => Real.exp (f x)) ν) :
    (Measure.pi fun _ : ι => ν).tilted (fun P => ∑ j, f (P j)) = Measure.pi fun _ : ι => ν.tilted f := by
  have hν : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hf
  set Z : ℝ := ∫ x, Real.exp (f x) ∂ν with hZ
  have hn : ∫ P : ι → G, Real.exp (∑ j, f (P j)) ∂(Measure.pi fun _ : ι => ν) = Z ^ Fintype.card ι := by
    simp only [Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun _ : ι => fun x => Real.exp (f x))]
    simp [hZ]
  have hpi : IsProbabilityMeasure ((Measure.pi fun _ : ι => ν).tilted fun P => ∑ j, f (P j)) := by
    refine isProbabilityMeasure_tilted ?_
    simp only [Real.exp_sum]
    exact Integrable.fintype_prod (f := fun _ : ι => fun x => Real.exp (f x)) fun _ => hf
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _), ENNReal.toReal_prod]
  have h1 : ((Measure.pi fun _ : ι => ν).tilted (fun P => ∑ j, f (P j)) (Set.univ.pi s)).toReal =
      ∫ P, (Set.univ.pi s).indicator (fun _ => (1 : ℝ)) P ∂((Measure.pi fun _ : ι => ν).tilted fun P => ∑ j, f (P j)) := by
    rw [integral_indicator hbox]; simp [Measure.real]
  have h2 : ∀ i, (ν.tilted f (s i)).toReal = ∫ x, (s i).indicator (fun _ => (1 : ℝ)) x ∂(ν.tilted f) := fun i => by
    rw [integral_indicator (hs i)]; simp [Measure.real]
  rw [h1]
  simp only [h2, integral_tilted, hn, ← hZ, smul_eq_mul]
  rw [← integral_fintype_prod_eq_prod (fun i : ι => fun x => Real.exp (f x) / Z * (s i).indicator (fun _ => (1 : ℝ)) x)]
  congr 1; ext P
  rw [prod_mul_distrib, prod_div_distrib, ← Real.exp_sum]
  simp only [prod_const, card_univ]
  congr 1
  by_cases hP : P ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hP]
    exact (prod_eq_one fun i _ => Set.indicator_of_mem (hP i (Set.mem_univ i)) _).symm
  · rw [Set.indicator_of_notMem hP]
    simp only [Set.mem_univ_pi, not_forall] at hP
    obtain ⟨i, hi⟩ := hP
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm

theorem pi_tilted {f : G → ℝ} (hf : Integrable (fun x => Real.exp (f x)) ν) (k : ℕ) :
    (Measure.pi fun _ : Fin k => ν).tilted (fun P => ∑ j, f (P j)) = Measure.pi fun _ : Fin k => ν.tilted f := pi_tilted_fintype ν hf

end Tilt

section Moments

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]

lemma pi_integrable {k : ℕ} {F : (Fin k → G) → ℝ} (hF : Continuous F) : Integrable F (Measure.pi fun _ : Fin k => ν) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma one_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- One copy taken out of `k + 1`. -/
lemma pi_cons {k : ℕ} {F : (Fin (k + 1) → G) → ℝ} (hF : Continuous F) :
    ∫ P, F P ∂(Measure.pi fun _ : Fin (k + 1) => ν) = ∫ p, ∫ P, F (Fin.cons p P) ∂(Measure.pi fun _ : Fin k => ν) ∂ν := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm
  rw [← h.integral_comp' F]
  have e : ∀ q : G × (Fin k → G), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => G) 0).symm q = Fin.cons q.1 q.2 := fun q => by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hcons : Continuous fun q : G × (Fin k → G) => (Fin.cons q.1 q.2 : Fin (k + 1) → G) := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using continuous_fst
    · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd
  have hc : Continuous fun q : G × (Fin k → G) => F (Fin.cons q.1 q.2) := hF.comp hcons
  calc _ = ∫ q : G × (Fin k → G), F (Fin.cons q.1 q.2) ∂(ν.prod (Measure.pi fun _ : Fin k => ν)) := by
        congr 1; ext q; exact congrArg F (e q)
    _ = _ := integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The linear form `∑ t_j f(P_j)`. -/
def lf {k : ℕ} (f : G → ℝ) (t : Fin k → ℝ) (P : Fin k → G) : ℝ := ∑ j, t j * f (P j)

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_lf {k : ℕ} {f : G → ℝ} (hf : Continuous f) (t : Fin k → ℝ) : Continuous (lf f t) := by
  unfold lf; exact continuous_finsetSum _ fun j _ => continuous_const.mul (hf.comp (continuous_apply j))

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma lf_cons {k : ℕ} (f : G → ℝ) (t : Fin (k + 1) → ℝ) (p : G) (P : Fin k → G) :
    lf f t (Fin.cons p P) = t 0 * f p + lf f (Fin.tail t) P := by
  simp only [lf, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

variable {a b : G → ℝ} (ha : Continuous a) (hb : Continuous b) (ha0 : ∫ x, a x ∂ν = 0) (hb0 : ∫ x, b x ∂ν = 0)

include ha ha0 in
lemma mean_lf : ∀ (k : ℕ) (t : Fin k → ℝ), ∫ P, lf a t P ∂(Measure.pi fun _ : Fin k => ν) = 0
  | 0, t => by simp [lf]
  | k + 1, t => by
    rw [pi_cons (continuous_lf ha t)]
    have h : ∀ p, ∫ P, lf a t (Fin.cons p P) ∂(Measure.pi fun _ : Fin k => ν) = t 0 * a p := fun p => by
      simp only [lf_cons]
      rw [integral_add (integrable_const _) (pi_integrable (continuous_lf ha _)), mean_lf k, integral_const]; simp
    simp only [h]
    rw [integral_const_mul, ha0, mul_zero]

include ha hb ha0 hb0 in
lemma mean_lf_mul : ∀ (k : ℕ) (t t' : Fin k → ℝ), ∫ P, lf a t P * lf b t' P ∂(Measure.pi fun _ : Fin k => ν) = (∑ j, t j * t' j) * ∫ x, a x * b x ∂ν
  | 0, t, t' => by simp [lf]
  | k + 1, t, t' => by
    rw [pi_cons (F := fun P => lf a t P * lf b t' P) ((continuous_lf ha t).mul (continuous_lf hb t'))]
    have h : ∀ p, ∫ P, lf a t (Fin.cons p P) * lf b t' (Fin.cons p P) ∂(Measure.pi fun _ : Fin k => ν) =
        (t 0 * t' 0) * (a p * b p) + (∑ j, Fin.tail t j * Fin.tail t' j) * ∫ x, a x * b x ∂ν := fun p => by
      have i1 := pi_integrable (ν := ν) (continuous_lf ha (Fin.tail t))
      have i2 := pi_integrable (ν := ν) (continuous_lf hb (Fin.tail t'))
      have i3 : Integrable (fun P => lf a (Fin.tail t) P * lf b (Fin.tail t') P) (Measure.pi fun _ : Fin k => ν) :=
        pi_integrable ((continuous_lf ha (Fin.tail t)).mul (continuous_lf hb (Fin.tail t')))
      calc _ = ∫ P, (((t 0 * t' 0) * (a p * b p) + (t 0 * a p) * lf b (Fin.tail t') P) + (t' 0 * b p) * lf a (Fin.tail t) P +
            lf a (Fin.tail t) P * lf b (Fin.tail t') P) ∂(Measure.pi fun _ : Fin k => ν) := by
            congr 1; ext P; rw [lf_cons, lf_cons]; ring
        _ = _ := by
            have j1 : Integrable (fun P => (t 0 * t' 0) * (a p * b p) + (t 0 * a p) * lf b (Fin.tail t') P) (Measure.pi fun _ : Fin k => ν) :=
              (integrable_const _).add (i2.const_mul _)
            have j2 : Integrable (fun P => ((t 0 * t' 0) * (a p * b p) + (t 0 * a p) * lf b (Fin.tail t') P) + (t' 0 * b p) * lf a (Fin.tail t) P)
                (Measure.pi fun _ : Fin k => ν) := j1.add (i1.const_mul _)
            have z1 : ∫ P, (t 0 * a p) * lf b (Fin.tail t') P ∂(Measure.pi fun _ : Fin k => ν) = 0 := by
              rw [integral_const_mul, mean_lf hb hb0 k, mul_zero]
            have z2 : ∫ P, (t' 0 * b p) * lf a (Fin.tail t) P ∂(Measure.pi fun _ : Fin k => ν) = 0 := by
              rw [integral_const_mul, mean_lf ha ha0 k, mul_zero]
            rw [integral_add j2 i3, integral_add j1 (i1.const_mul _), integral_add (integrable_const _) (i2.const_mul _), z1, z2,
              mean_lf_mul k, integral_const]
            simp
    simp only [h]
    have iab : Integrable (fun p => (t 0 * t' 0) * (a p * b p)) ν := (one_integrable (ha.mul hb)).const_mul _
    rw [integral_add iab (integrable_const _), integral_const_mul, integral_const, Fin.sum_univ_succ]
    simp only [Fin.tail, probReal_univ, one_smul]; ring

/-- The antisymmetric combination of two linear forms. -/
def cross {k : ℕ} (a b : G → ℝ) (t t' : Fin k → ℝ) (P : Fin k → G) : ℝ := lf a t P * lf b t' P - lf b t P * lf a t' P

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_cross {k : ℕ} {a b : G → ℝ} (ha : Continuous a) (hb : Continuous b) (t t' : Fin k → ℝ) : Continuous (cross a b t t') :=
  ((continuous_lf ha t).mul (continuous_lf hb t')).sub ((continuous_lf hb t).mul (continuous_lf ha t'))

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma cross_cons {k : ℕ} (a b : G → ℝ) (t t' : Fin (k + 1) → ℝ) (p : G) (P : Fin k → G) : cross a b t t' (Fin.cons p P) =
    a p * lf b (fun j => t 0 * Fin.tail t' j - t' 0 * Fin.tail t j) P - b p * lf a (fun j => t 0 * Fin.tail t' j - t' 0 * Fin.tail t j) P +
      cross a b (Fin.tail t) (Fin.tail t') P := by
  have e : ∀ f : G → ℝ, lf f (fun j => t 0 * Fin.tail t' j - t' 0 * Fin.tail t j) P = t 0 * lf f (Fin.tail t') P - t' 0 * lf f (Fin.tail t) P := fun f => by
    simp only [lf, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [cross, lf_cons, e]; ring

include ha hb ha0 hb0 in
/-- **The mean square of the antisymmetric combination.** -/
theorem mean_cross (hab : ∫ x, a x * b x ∂ν = 0) : ∀ (k : ℕ) (t t' : Fin k → ℝ), ∫ P, cross a b t t' P ^ 2 ∂(Measure.pi fun _ : Fin k => ν) =
    2 * (∫ x, a x * a x ∂ν) * (∫ x, b x * b x ∂ν) * ((∑ j, t j ^ 2) * (∑ j, t' j ^ 2) - (∑ j, t j * t' j) ^ 2)
  | 0, t, t' => by simp [cross, lf]
  | k + 1, t, t' => by
    set A := ∫ x, a x * a x ∂ν with hA
    set B := ∫ x, b x * b x ∂ν with hB
    set τ : Fin k → ℝ := fun j => t 0 * Fin.tail t' j - t' 0 * Fin.tail t j with hτ
    set D := cross a b (Fin.tail t) (Fin.tail t') with hD
    have cD : Continuous D := continuous_cross ha hb _ _
    have ca := continuous_lf ha τ
    have cb := continuous_lf hb τ
    rw [pi_cons (F := fun P => cross a b t t' P ^ 2) ((continuous_cross ha hb t t').pow 2)]
    set u := ∫ P, lf b τ P * D P ∂(Measure.pi fun _ : Fin k => ν) with hu
    set v := ∫ P, lf a τ P * D P ∂(Measure.pi fun _ : Fin k => ν) with hv
    set T := ∑ j, τ j * τ j with hT
    have h : ∀ p, ∫ P, cross a b t t' (Fin.cons p P) ^ 2 ∂(Measure.pi fun _ : Fin k => ν) =
        ((((T * B) * (a p * a p) + (T * A) * (b p * b p)) + (2 * u) * a p) + (-(2 * v)) * b p) + ∫ P, D P ^ 2 ∂(Measure.pi fun _ : Fin k => ν) := fun p => by
      have i1 : Integrable (fun P => (a p * a p) * (lf b τ P * lf b τ P)) (Measure.pi fun _ : Fin k => ν) := (pi_integrable (cb.mul cb)).const_mul _
      have i2 : Integrable (fun P => (b p * b p) * (lf a τ P * lf a τ P)) (Measure.pi fun _ : Fin k => ν) := (pi_integrable (ca.mul ca)).const_mul _
      have i3 : Integrable (fun P => (-(2 * (a p * b p))) * (lf a τ P * lf b τ P)) (Measure.pi fun _ : Fin k => ν) := (pi_integrable (ca.mul cb)).const_mul _
      have i4 : Integrable (fun P => (2 * a p) * (lf b τ P * D P)) (Measure.pi fun _ : Fin k => ν) := (pi_integrable (cb.mul cD)).const_mul _
      have i5 : Integrable (fun P => (-(2 * b p)) * (lf a τ P * D P)) (Measure.pi fun _ : Fin k => ν) := (pi_integrable (ca.mul cD)).const_mul _
      have i6 : Integrable (fun P => D P ^ 2) (Measure.pi fun _ : Fin k => ν) := pi_integrable (cD.pow 2)
      have j2 := i1.add i2
      have j3 := j2.add i3
      have j4 := j3.add i4
      have j5 := j4.add i5
      calc _ = ∫ P, (((((fun P => (a p * a p) * (lf b τ P * lf b τ P)) + fun P => (b p * b p) * (lf a τ P * lf a τ P)) +
            fun P => (-(2 * (a p * b p))) * (lf a τ P * lf b τ P)) + fun P => (2 * a p) * (lf b τ P * D P)) + fun P => (-(2 * b p)) * (lf a τ P * D P)) P +
              D P ^ 2 ∂(Measure.pi fun _ : Fin k => ν) := by
            congr 1; ext P; rw [cross_cons]; simp only [Pi.add_apply, ← hτ, ← hD]; ring
        _ = _ := by
            rw [integral_add j5 i6, integral_add' j4 i5, integral_add' j3 i4, integral_add' j2 i3, integral_add' i1 i2]
            simp only [integral_const_mul]
            rw [mean_lf_mul hb hb hb0 hb0 k, mean_lf_mul ha ha ha0 ha0 k, mean_lf_mul ha hb ha0 hb0 k, hab, ← hu, ← hv, ← hA, ← hB, ← hT]; ring
    simp only [h]
    have k1 : Integrable (fun p => (T * B) * (a p * a p)) ν := (one_integrable (ha.mul ha)).const_mul _
    have k2 : Integrable (fun p => (T * A) * (b p * b p)) ν := (one_integrable (hb.mul hb)).const_mul _
    have k3 : Integrable (fun p => (2 * u) * a p) ν := (one_integrable ha).const_mul _
    have k4 : Integrable (fun p => (-(2 * v)) * b p) ν := (one_integrable hb).const_mul _
    have l2 : Integrable (fun p => (T * B) * (a p * a p) + (T * A) * (b p * b p)) ν := k1.add k2
    have l3 : Integrable (fun p => ((T * B) * (a p * a p) + (T * A) * (b p * b p)) + (2 * u) * a p) ν := l2.add k3
    have l4 : Integrable (fun p => (((T * B) * (a p * a p) + (T * A) * (b p * b p)) + (2 * u) * a p) + (-(2 * v)) * b p) ν := l3.add k4
    rw [integral_add l4 (integrable_const _), integral_add l3 k4, integral_add l2 k3, integral_add k1 k2]
    simp only [integral_const_mul]
    rw [ha0, hb0, mean_cross hab k, integral_const, ← hA, ← hB]
    have eT : T = t 0 ^ 2 * (∑ j, Fin.tail t' j ^ 2) + t' 0 ^ 2 * (∑ j, Fin.tail t j ^ 2) - 2 * t 0 * t' 0 * ∑ j, Fin.tail t j * Fin.tail t' j := by
      rw [hT, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [hτ]; ring
    rw [eT, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => t' j ^ 2), Fin.sum_univ_succ (f := fun j => t j * t' j)]
    simp only [Fin.tail, probReal_univ, one_smul]; ring

end Moments

end RH.ScaleSplit

end
