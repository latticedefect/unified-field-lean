import Vendor.Whole.Dec25.WeakCoupling.TwoPlaquettes

/-!
# Gluing two copies of a glued piece, for SU(2)

A `Piece` is a probability space with a glued plaquette `V`, whose law conjugation keeps, and the current `X` of the plaquettes in it. `w` is the mean of
`½tr V` and `r` the mean of `X · tw V`.

* **`Piece.double`**: two independent copies, glued, are a piece: `V₁ V₂`, `X₁ + X₂`, with `w²` and `2 w r`.
* **`Piece.two_mul_sq_le_doubleDrop`**: the drop of that gluing is at least `2 r²`. The trial function is `tw V₂ - tw (V₁ V₂ V₁⁻¹)`: it is seen in the two halves,
  it averages to zero in the whole by the move `(V₁, V₂) ↦ (V₁ V₂ V₁⁻¹, V₁)` (`move_preserving`, `trial_zero`), and it vanishes when the halves commute.

Used for a row of `2ⁿ` plaquettes in `RowDoubling`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology
open YMCentre.Compactified (halfReTr)

/-! ### Means of a law on SU(2) that conjugation keeps -/

/-- The integral of a continuous function against a law on SU(2). -/
def J (ν : Measure (SUN 2)) [IsProbabilityMeasure ν] : C(SUN 2, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ U, f U ∂ν
  map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' r _ := integral_const_mul r _

/-- Conjugation keeps the law. -/
def ClassLaw (ν : Measure (SUN 2)) : Prop := ∀ g : SUN 2, MeasurePreserving (fun U => g * U * g⁻¹) ν ν

section Law

variable {ν : Measure (SUN 2)} [IsProbabilityMeasure ν]

lemma J_apply (f : C(SUN 2, ℝ)) : J ν f = ∫ U, f U ∂ν := rfl

lemma J_conj (hν : ClassLaw ν) (g : SUN 2) {f f' : C(SUN 2, ℝ)} (h : ∀ U, f' U = f (g * U * g⁻¹)) : J ν f' = J ν f := by
  have hm := hν g
  rw [J_apply, J_apply]
  conv_rhs => rw [← hm.map_eq]
  rw [integral_map hm.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall h)

/-- The second moment of one imaginary coordinate. -/
def Q (ν : Measure (SUN 2)) [IsProbabilityMeasure ν] : ℝ := J ν (C1 * C1)

lemma Q_nonneg : 0 ≤ Q ν := integral_nonneg fun _ => mul_self_nonneg _

macro "coords" : tactic => `(tactic| (simp only [ContinuousMap.neg_apply, ContinuousMap.mul_apply, C0_apply, C1_apply, C2_apply, C3_apply, turn,
  c1_mul, c2_mul, c0_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_su2, c1_su2, c2_su2, c3_su2]; ring))

variable (hν : ClassLaw ν)
include hν

lemma J_neg {f : C(SUN 2, ℝ)} (g : SUN 2) (h : ∀ U, (-f) U = f (g * U * g⁻¹)) : J ν f = 0 := by
  have := J_conj hν g h
  rw [map_neg] at this; linarith

lemma J_1 : J ν C1 = 0 := J_neg hν (su2 0 0 1 0 (by norm_num)) fun U => by coords
lemma J_2 : J ν C2 = 0 := J_neg hν (su2 0 1 0 0 (by norm_num)) fun U => by coords
lemma J_3 : J ν C3 = 0 := J_neg hν (su2 0 1 0 0 (by norm_num)) fun U => by coords
lemma J_12 : J ν (C1 * C2) = 0 := J_neg hν (su2 0 1 0 0 (by norm_num)) fun U => by coords
lemma J_13 : J ν (C1 * C3) = 0 := J_neg hν (su2 0 1 0 0 (by norm_num)) fun U => by coords
lemma J_23 : J ν (C2 * C3) = 0 := J_neg hν (su2 0 0 1 0 (by norm_num)) fun U => by coords
lemma J_22 : J ν (C2 * C2) = Q ν := J_conj hν turn fun U => by coords
lemma J_33 : J ν (C3 * C3) = Q ν := by rw [← J_22 hν]; exact J_conj hν turn fun U => by coords

lemma J_quad (r1 r2 r3 : ℝ) : J ν ((r1 • C1 + r2 • C2 + r3 • C3) * (r1 • C1 + r2 • C2 + r3 • C3)) = (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * Q ν := by
  have e : (r1 • C1 + r2 • C2 + r3 • C3) * (r1 • C1 + r2 • C2 + r3 • C3) =
      (r1 ^ 2) • (C1 * C1) + (r2 ^ 2) • (C2 * C2) + (r3 ^ 2) • (C3 * C3) +
        (2 * r1 * r2) • (C1 * C2) + (2 * r1 * r3) • (C1 * C3) + (2 * r2 * r3) • (C2 * C3) := by
    ext U; simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring
  rw [e]
  simp only [map_add, map_smul, smul_eq_mul, J_12 hν, J_13 hν, J_23 hν, J_22 hν, J_33 hν]
  rw [show J ν (C1 * C1) = Q ν from rfl]; ring

lemma J_lin (r0 r1 r2 r3 : ℝ) : J ν (r0 • C0 + r1 • C1 + r2 • C2 + r3 • C3) = r0 * J ν C0 := by
  simp only [map_add, map_smul, smul_eq_mul, J_1 hν, J_2 hν, J_3 hν]; ring

/-- The move `(a, b) ↦ (a b a⁻¹, a)` keeps the law of two independent elements, and their product. -/
lemma move_preserving : MeasurePreserving (fun p : SUN 2 × SUN 2 => (p.1 * p.2 * p.1⁻¹, p.1)) (ν.prod ν) (ν.prod ν) := by
  have h : MeasurePreserving (fun p : SUN 2 × SUN 2 => (p.1, p.1 * p.2 * p.1⁻¹)) (ν.prod ν) (ν.prod ν) :=
    (MeasurePreserving.id ν).skew_product (g := fun a b => a * b * a⁻¹) ((measurable_fst.mul measurable_snd).mul measurable_fst.inv)
      (Eventually.of_forall fun a => (hν a).map_eq)
  exact Measure.measurePreserving_swap.comp h

/-- On every event of the product `a b`, the mean of `tw b` and the mean of `tw (a b a⁻¹)` agree. -/
lemma move_setIntegral {T : Set (SUN 2)} (hT : MeasurableSet T) :
    ∫ p in (fun p : SUN 2 × SUN 2 => p.1 * p.2) ⁻¹' T, (c1 p.2 - c1 (p.1 * p.2 * p.1⁻¹)) ∂(ν.prod ν) = 0 := by
  set S : Set (SUN 2 × SUN 2) := (fun p => p.1 * p.2) ⁻¹' T with hS
  have hSm : MeasurableSet S := (measurable_fst.mul measurable_snd) hT
  have hb := move_preserving hν
  have hpre : (fun p : SUN 2 × SUN 2 => (p.1 * p.2 * p.1⁻¹, p.1)) ⁻¹' S = S := by
    ext p; simp only [hS, Set.mem_preimage]; rw [inv_mul_cancel_right]
  have key : ∀ f : SUN 2 × SUN 2 → ℝ, Continuous f →
      ∫ p in S, f p ∂(ν.prod ν) = ∫ p in S, f (p.1 * p.2 * p.1⁻¹, p.1) ∂(ν.prod ν) := fun f hf => by
    conv_lhs => rw [← hb.map_eq]
    rw [setIntegral_map hSm hf.aestronglyMeasurable hb.measurable.aemeasurable, hpre]
  have h1 := key (fun p => c1 p.2) (continuous_c1.comp continuous_snd)
  have h2 := key (fun p => c1 p.1) (continuous_c1.comp continuous_fst)
  have hint : ∀ f : SUN 2 × SUN 2 → ℝ, Continuous f → IntegrableOn f S (ν.prod ν) := fun f hf =>
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have j1 : IntegrableOn (fun p : SUN 2 × SUN 2 => c1 p.2) S (ν.prod ν) := hint _ (continuous_c1.comp continuous_snd)
  have j2 : IntegrableOn (fun p : SUN 2 × SUN 2 => c1 (p.1 * p.2 * p.1⁻¹)) S (ν.prod ν) := hint _ (continuous_c1.comp (by fun_prop))
  rw [integral_sub j1 j2]
  simp only at h1 h2
  rw [h1, h2, sub_self]

end Law

/-! ### A piece: a glued plaquette `V` and the current `X` of the plaquettes in it -/

/-- What is used of a piece: conjugation keeps the law of `V`, its mean `½tr` is `w`, and the current `X` correlates with `V` only along the axis of the
twist, by `r`. -/
structure Piece {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → SUN 2) (X : Ω → ℝ) (w r : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  measV : Measurable V
  memX : MemLp X 2 μ
  law : ClassLaw (μ.map V)
  mean : ∫ ω, c0 (V ω) ∂μ = w
  corr1 : ∫ ω, X ω * c1 (V ω) ∂μ = r
  corr2 : ∫ ω, X ω * c2 (V ω) ∂μ = 0
  corr3 : ∫ ω, X ω * c3 (V ω) ∂μ = 0

/-- The field that sees the two halves. -/
@[instance_reducible] def halves {Ω : Type*} [MeasurableSpace Ω] (V : Ω → SUN 2) : MeasurableSpace (Ω × Ω) :=
  MeasurableSpace.comap (fun p : Ω × Ω => (V p.1, V p.2)) inferInstance

/-- The field that sees only the glued whole. -/
@[instance_reducible] def whole {Ω : Type*} [MeasurableSpace Ω] (V : Ω → SUN 2) : MeasurableSpace (Ω × Ω) :=
  MeasurableSpace.comap (fun p : Ω × Ω => V p.1 * V p.2) inferInstance

/-- The drop of the gluing of two copies of a piece: of the current still seen in the two halves, the variance not seen in the whole. -/
def doubleDrop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → SUN 2) (X : Ω → ℝ) : ℝ :=
  ∫ p, (Var[(μ.prod μ)[fun p : Ω × Ω => X p.1 + X p.2 | halves V]; μ.prod μ | whole V]) p ∂(μ.prod μ)

namespace Piece

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → SUN 2} {X : Ω → ℝ} {w r : ℝ}

lemma whole_le_halves : whole V ≤ halves V := by
  have : whole V = MeasurableSpace.comap (fun p : Ω × Ω => (V p.1, V p.2)) (MeasurableSpace.comap (fun q : SUN 2 × SUN 2 => q.1 * q.2) inferInstance) := by
    rw [MeasurableSpace.comap_comp]; rfl
  rw [this]
  exact MeasurableSpace.comap_mono (measurable_fst.mul measurable_snd).comap_le

variable (hp : Piece μ V X w r)
include hp

lemma halves_le : halves V ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
  ((hp.measV.comp measurable_fst).prodMk (hp.measV.comp measurable_snd)).comap_le

lemma probMap : IsProbabilityMeasure (μ.map V) := by
  have := hp.prob
  exact Measure.isProbabilityMeasure_map hp.measV.aemeasurable

lemma int_cont {f : SUN 2 → ℝ} (hf : Continuous f) : Integrable (fun ω => f (V ω)) μ := by
  have := hp.probMap
  exact (hf.integrable_of_hasCompactSupport (μ := μ.map V) (HasCompactSupport.of_compactSpace _)).comp_measurable hp.measV

lemma mean_cont (f : C(SUN 2, ℝ)) : ∫ ω, f (V ω) ∂μ = @J (μ.map V) hp.probMap f := by
  rw [@J_apply _ hp.probMap, integral_map hp.measV.aemeasurable f.continuous.aestronglyMeasurable]

lemma intX_mul {f : SUN 2 → ℝ} (hf : Continuous f) : Integrable (fun ω => X ω * f (V ω)) μ := by
  have := hp.prob
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (hp.memX.integrable one_le_two).mul_bdd (hf.measurable.comp hp.measV).aestronglyMeasurable (Eventually.of_forall fun ω => hC _ (Set.mem_univ _))

/-- The mean of a linear form in the coordinates of `V`. -/
lemma mean_lin (r0 r1 r2 r3 : ℝ) : ∫ ω, (r0 * c0 (V ω) + r1 * c1 (V ω) + r2 * c2 (V ω) + r3 * c3 (V ω)) ∂μ = r0 * w := by
  have := hp.probMap
  have h := hp.mean_cont (r0 • C0 + r1 • C1 + r2 • C2 + r3 • C3)
  rw [J_lin hp.law, ← hp.mean_cont C0] at h
  rw [← hp.mean]
  exact h

lemma corr_lin (r0 r1 r2 r3 : ℝ) : ∫ ω, X ω * (r0 * c0 (V ω) + r1 * c1 (V ω) + r2 * c2 (V ω) + r3 * c3 (V ω)) ∂μ =
    r0 * (∫ ω, X ω * c0 (V ω) ∂μ) + r1 * r := by
  have i0 := (hp.intX_mul continuous_c0).const_mul r0
  have i1 := (hp.intX_mul continuous_c1).const_mul r1
  have i2 := (hp.intX_mul continuous_c2).const_mul r2
  have i3 := (hp.intX_mul continuous_c3).const_mul r3
  calc _ = ∫ ω, (((r0 * (X ω * c0 (V ω)) + r1 * (X ω * c1 (V ω))) + r2 * (X ω * c2 (V ω))) + r3 * (X ω * c3 (V ω))) ∂μ := by
        congr 1; ext ω; ring
    _ = _ := by
        have i01 : Integrable (fun ω => r0 * (X ω * c0 (V ω)) + r1 * (X ω * c1 (V ω))) μ := i0.add i1
        have i012 : Integrable (fun ω => (r0 * (X ω * c0 (V ω)) + r1 * (X ω * c1 (V ω))) + r2 * (X ω * c2 (V ω))) μ := i01.add i2
        rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, hp.corr1, hp.corr2, hp.corr3]; ring

lemma mean_quad (r1 r2 r3 : ℝ) : ∫ ω, (r1 * c1 (V ω) + r2 * c2 (V ω) + r3 * c3 (V ω)) ^ 2 ∂μ = (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * ∫ ω, c1 (V ω) ^ 2 ∂μ := by
  have := hp.probMap
  have h := hp.mean_cont ((r1 • C1 + r2 • C2 + r3 • C3) * (r1 • C1 + r2 • C2 + r3 • C3))
  rw [J_quad hp.law, Q, ← hp.mean_cont (C1 * C1)] at h
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, C1_apply, C2_apply, C3_apply] at h
  simp only [sq] at h ⊢
  exact h

lemma mean_perp : ∫ ω, (c2 (V ω) ^ 2 + c3 (V ω) ^ 2) ∂μ = 2 * ∫ ω, c1 (V ω) ^ 2 ∂μ := by
  have h2 := hp.mean_quad 0 1 0
  have h3 := hp.mean_quad 0 0 1
  have i2 : Integrable (fun ω => c2 (V ω) ^ 2) μ := hp.int_cont (f := fun U => c2 U ^ 2) (continuous_c2.pow 2)
  have i3 : Integrable (fun ω => c3 (V ω) ^ 2) μ := hp.int_cont (f := fun U => c3 U ^ 2) (continuous_c3.pow 2)
  rw [integral_add i2 i3]
  norm_num at h2 h3
  rw [h2, h3]; ring

/-! ### Two copies of a piece -/

lemma int2 {F : SUN 2 × SUN 2 → ℝ} (hF : Continuous F) : Integrable (fun p : Ω × Ω => F (V p.1, V p.2)) (μ.prod μ) := by
  have := hp.prob
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound (hF.measurable.comp ((hp.measV.comp measurable_fst).prodMk (hp.measV.comp measurable_snd))).aestronglyMeasurable C
    (Eventually.of_forall fun _ => hC _ (Set.mem_univ _))

lemma memLp2 {F : SUN 2 × SUN 2 → ℝ} (hF : Continuous F) : MemLp (fun p : Ω × Ω => F (V p.1, V p.2)) 2 (μ.prod μ) := by
  have := hp.prob
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound (hF.measurable.comp ((hp.measV.comp measurable_fst).prodMk (hp.measV.comp measurable_snd))).aestronglyMeasurable C
    (Eventually.of_forall fun _ => hC _ (Set.mem_univ _))

lemma memSum : MemLp (fun p : Ω × Ω => X p.1 + X p.2) 2 (μ.prod μ) := by
  have := hp.prob
  exact (hp.memX.comp_fst μ).add (hp.memX.comp_snd μ)

lemma intSum_mul {F : SUN 2 × SUN 2 → ℝ} (hF : Continuous F) :
    Integrable (fun p : Ω × Ω => (X p.1 + X p.2) * F (V p.1, V p.2)) (μ.prod μ) := by
  have := hp.prob
  exact hp.memSum.integrable_mul (hp.memLp2 hF)

/-- The mean over the second copy, against a linear form in its coordinates. -/
lemma inner_lin (x r0 r1 r2 r3 : ℝ) :
    ∫ ω, (x + X ω) * (r0 * c0 (V ω) + r1 * c1 (V ω) + r2 * c2 (V ω) + r3 * c3 (V ω)) ∂μ =
      x * (r0 * w) + (r0 * (∫ ω, X ω * c0 (V ω) ∂μ) + r1 * r) := by
  have hc : Continuous fun U : SUN 2 => r0 * c0 U + r1 * c1 U + r2 * c2 U + r3 * c3 U :=
    (((continuous_c0.const_mul r0).add (continuous_c1.const_mul r1)).add (continuous_c2.const_mul r2)).add (continuous_c3.const_mul r3)
  have i1 := (hp.int_cont hc).const_mul x
  have i2 := hp.intX_mul hc
  rw [← hp.mean_lin r0 r1 r2 r3, ← hp.corr_lin r0 r1 r2 r3, ← integral_const_mul, ← integral_add i1 i2]
  congr 1; ext ω; ring

lemma outer_lin (t s0 s1 s2 s3 u1 u2 u3 : ℝ) :
    ∫ ω, (X ω * (t * (u1 * c1 (V ω) + u2 * c2 (V ω) + u3 * c3 (V ω))) +
      (s0 * c0 (V ω) + s1 * c1 (V ω) + s2 * c2 (V ω) + s3 * c3 (V ω))) ∂μ = t * u1 * r + s0 * w := by
  have hc : Continuous fun U : SUN 2 => 0 * c0 U + (t * u1) * c1 U + (t * u2) * c2 U + (t * u3) * c3 U :=
    (((continuous_c0.const_mul _).add (continuous_c1.const_mul _)).add (continuous_c2.const_mul _)).add (continuous_c3.const_mul _)
  have hc' : Continuous fun U : SUN 2 => s0 * c0 U + s1 * c1 U + s2 * c2 U + s3 * c3 U :=
    (((continuous_c0.const_mul _).add (continuous_c1.const_mul _)).add (continuous_c2.const_mul _)).add (continuous_c3.const_mul _)
  have h1 := hp.corr_lin 0 (t * u1) (t * u2) (t * u3)
  rw [zero_mul, zero_add] at h1
  rw [← h1, ← hp.mean_lin s0 s1 s2 s3, ← integral_add (hp.intX_mul hc) (hp.int_cont hc')]
  congr 1; ext ω; ring

lemma measVV : Measurable (fun p : Ω × Ω => V p.1 * V p.2) := (hp.measV.comp measurable_fst).mul (hp.measV.comp measurable_snd)

lemma law_double : ClassLaw ((μ.prod μ).map fun p : Ω × Ω => V p.1 * V p.2) := by
  have := hp.prob
  have := hp.probMap
  have hm : Measurable fun q : SUN 2 × SUN 2 => q.1 * q.2 := measurable_fst.mul measurable_snd
  have e : (μ.prod μ).map (fun p : Ω × Ω => V p.1 * V p.2) = ((μ.map V).prod (μ.map V)).map fun q => q.1 * q.2 := by
    rw [Measure.map_prod_map μ μ hp.measV hp.measV, Measure.map_map hm (hp.measV.prodMap hp.measV)]; rfl
  intro g
  have hg : Measurable fun U : SUN 2 => g * U * g⁻¹ := (measurable_const_mul g).mul_const _
  refine ⟨hg, ?_⟩
  rw [e, Measure.map_map hg hm]
  have e2 : (fun U : SUN 2 => g * U * g⁻¹) ∘ (fun q : SUN 2 × SUN 2 => q.1 * q.2) =
      (fun q : SUN 2 × SUN 2 => q.1 * q.2) ∘ Prod.map (fun U => g * U * g⁻¹) (fun U => g * U * g⁻¹) := by
    ext1 q; simp only [Function.comp, Prod.map]; group
  rw [e2, ← Measure.map_map hm (hg.prodMap hg), ((hp.law g).prod (hp.law g)).map_eq]

/-- **Two copies of a piece, glued, are a piece.** The mean plaquette squares; the correlation becomes `2 w r`. -/
theorem double : Piece (μ.prod μ) (fun p : Ω × Ω => V p.1 * V p.2) (fun p => X p.1 + X p.2) (w ^ 2) (2 * w * r) := by
  have := hp.prob
  have hm : Continuous fun q : SUN 2 × SUN 2 => q.1 * q.2 := by fun_prop
  refine ⟨inferInstance, hp.measVV, hp.memSum, hp.law_double, ?_, ?_, ?_, ?_⟩
  · rw [integral_prod _ (hp.int2 (F := fun q => c0 (q.1 * q.2)) (continuous_c0.comp hm))]
    have h : ∀ x, ∫ y, c0 (V x * V y) ∂μ = c0 (V x) * w := fun x => by
      rw [← hp.mean_lin (c0 (V x)) (-c1 (V x)) (-c2 (V x)) (-c3 (V x))]
      congr 1; ext y; rw [c0_mul]; ring
    simp only [h]
    rw [integral_mul_const, hp.mean, sq]
  · rw [integral_prod _ (hp.intSum_mul (F := fun q => c1 (q.1 * q.2)) (continuous_c1.comp hm))]
    have h : ∀ x, ∫ y, (X x + X y) * c1 (V x * V y) ∂μ = X x * (w * (1 * c1 (V x) + 0 * c2 (V x) + 0 * c3 (V x))) +
        (r * c0 (V x) + (∫ ω, X ω * c0 (V ω) ∂μ) * c1 (V x) + 0 * c2 (V x) + 0 * c3 (V x)) := fun x => by
      have := hp.inner_lin (X x) (c1 (V x)) (c0 (V x)) (c3 (V x)) (-c2 (V x))
      calc _ = _ := by congr 1; ext y; rw [c1_mul]; ring
        _ = _ := this
        _ = _ := by ring
    simp only [h]
    rw [hp.outer_lin]; ring
  · rw [integral_prod _ (hp.intSum_mul (F := fun q => c2 (q.1 * q.2)) (continuous_c2.comp hm))]
    have h : ∀ x, ∫ y, (X x + X y) * c2 (V x * V y) ∂μ = X x * (w * (0 * c1 (V x) + 1 * c2 (V x) + 0 * c3 (V x))) +
        (0 * c0 (V x) + 0 * c1 (V x) + (∫ ω, X ω * c0 (V ω) ∂μ) * c2 (V x) + (-r) * c3 (V x)) := fun x => by
      have := hp.inner_lin (X x) (c2 (V x)) (-c3 (V x)) (c0 (V x)) (c1 (V x))
      calc _ = _ := by congr 1; ext y; rw [c2_mul]; ring
        _ = _ := this
        _ = _ := by ring
    simp only [h]
    rw [hp.outer_lin]; ring
  · rw [integral_prod _ (hp.intSum_mul (F := fun q => c3 (q.1 * q.2)) (continuous_c3.comp hm))]
    have h : ∀ x, ∫ y, (X x + X y) * c3 (V x * V y) ∂μ = X x * (w * (0 * c1 (V x) + 0 * c2 (V x) + 1 * c3 (V x))) +
        (0 * c0 (V x) + 0 * c1 (V x) + r * c2 (V x) + (∫ ω, X ω * c0 (V ω) ∂μ) * c3 (V x)) := fun x => by
      have := hp.inner_lin (X x) (c3 (V x)) (c2 (V x)) (-c1 (V x)) (c0 (V x))
      calc _ = _ := by congr 1; ext y; rw [c3_mul]; ring
        _ = _ := this
        _ = _ := by ring
    simp only [h]
    rw [hp.outer_lin]; ring

/-! ### The drop of the gluing -/

omit hp in
lemma conj_diff (P Q : SUN 2) : c1 Q - c1 (P * Q * P⁻¹) =
    0 * c0 Q + (2 * (c2 P ^ 2 + c3 P ^ 2)) * c1 Q + (-(2 * (c1 P * c2 P + c0 P * c3 P))) * c2 Q + (-(2 * (c1 P * c3 P - c0 P * c2 P))) * c3 Q := by
  have h := sum_sq P
  simp only [c1_mul, c0_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv]
  linear_combination (-(c1 Q)) * h

omit hp in
lemma cont_diff : Continuous fun q : SUN 2 × SUN 2 => c1 q.2 - c1 (q.1 * q.2 * q.1⁻¹) :=
  (continuous_c1.comp continuous_snd).sub (continuous_c1.comp (by fun_prop))

lemma trial_zero : (μ.prod μ)[fun p : Ω × Ω => c1 (V p.2) - c1 (V p.1 * V p.2 * (V p.1)⁻¹) | whole V] =ᵐ[μ.prod μ] 0 := by
  have := hp.prob
  have := hp.probMap
  have hle : whole V ≤ (inferInstance : MeasurableSpace (Ω × Ω)) := hp.measVV.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle (hp.int2 cont_diff) (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  obtain ⟨T, hT, rfl⟩ := hs
  have h := move_setIntegral hp.law hT
  have hVV : Measurable (Prod.map V V) := hp.measV.prodMap hp.measV
  have hT2 : MeasurableSet ((fun p : SUN 2 × SUN 2 => p.1 * p.2) ⁻¹' T) := (measurable_fst.mul measurable_snd) hT
  rw [Measure.map_prod_map μ μ hp.measV hp.measV, setIntegral_map hT2 cont_diff.aestronglyMeasurable
    hVV.aemeasurable] at h
  simp only [integral_zero]
  exact h.symm

/-- **The drop of gluing two copies of a piece is at least `2 r²`.** The second moment of `V` cancels. -/
theorem two_mul_sq_le_doubleDrop : 2 * r ^ 2 ≤ doubleDrop μ V X := by
  have := hp.prob
  have hle : whole V ≤ halves V := whole_le_halves
  have hYm : AEStronglyMeasurable[halves V] (fun p : Ω × Ω => c1 (V p.2) - c1 (V p.1 * V p.2 * (V p.1)⁻¹)) (μ.prod μ) :=
    (cont_diff.measurable.comp (comap_measurable (fun p : Ω × Ω => (V p.1, V p.2)))).stronglyMeasurable.aestronglyMeasurable
  have h := trial_le hle hp.halves_le hp.memSum (hp.memLp2 cont_diff) hYm hp.trial_zero
  set q : ℝ := ∫ ω, c1 (V ω) ^ 2 ∂μ with hq
  have e1 : ∫ p : Ω × Ω, (X p.1 + X p.2) * (c1 (V p.2) - c1 (V p.1 * V p.2 * (V p.1)⁻¹)) ∂(μ.prod μ) = 4 * q * r := by
    rw [integral_prod _ (hp.intSum_mul cont_diff)]
    have h1 : ∀ x, ∫ y, (X x + X y) * (c1 (V y) - c1 (V x * V y * (V x)⁻¹)) ∂μ = (2 * r) * (c2 (V x) ^ 2 + c3 (V x) ^ 2) := fun x => by
      simp only [conj_diff]
      rw [hp.inner_lin]; ring
    simp only [h1]
    rw [integral_const_mul, hp.mean_perp]; ring
  have e2 : ∫ p : Ω × Ω, (c1 (V p.2) - c1 (V p.1 * V p.2 * (V p.1)⁻¹)) ^ 2 ∂(μ.prod μ) = 8 * q ^ 2 := by
    rw [integral_prod _ (hp.int2 (F := fun q => (c1 q.2 - c1 (q.1 * q.2 * q.1⁻¹)) ^ 2) (cont_diff.pow 2))]
    have h1 : ∀ x, ∫ y, (c1 (V y) - c1 (V x * V y * (V x)⁻¹)) ^ 2 ∂μ = (4 * q) * (c2 (V x) ^ 2 + c3 (V x) ^ 2) := fun x => by
      simp only [conj_diff, zero_mul, zero_add]
      rw [hp.mean_quad]
      linear_combination (4 * q * (c2 (V x) ^ 2 + c3 (V x) ^ 2)) * sum_sq (V x)
    simp only [h1]
    rw [integral_const_mul, hp.mean_perp]; ring
  rw [e1, e2] at h
  have hq0 : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  rcases hq0.eq_or_lt with h0 | h0
  · have h2 := sq_integral_mul_le hp.memX ((memLp_two_iff_integrable_sq (continuous_c1.measurable.comp hp.measV).aestronglyMeasurable).mpr
      (hp.int_cont (f := fun U => c1 U ^ 2) (continuous_c1.pow 2)))
    simp only [Function.comp] at h2
    rw [hp.corr1, ← hq, ← h0, mul_zero] at h2
    have : r ^ 2 = 0 := le_antisymm h2 (sq_nonneg r)
    rw [this, mul_zero]
    exact condVar_integral_nonneg _
  · have h3 : (2 * r ^ 2) * (8 * q ^ 2) ≤ doubleDrop μ V X * (8 * q ^ 2) := by
      calc (2 * r ^ 2) * (8 * q ^ 2) = (4 * q * r) ^ 2 := by ring
        _ ≤ _ := h
    exact le_of_mul_le_mul_right h3 (by positivity)

end Piece

end RH.SharedLink

end
