import Vendor.Whole.Dec25.WeakCoupling.TwoPlaquettesU1

/-!
# A row of `2ⁿ` plaquettes, glued by doubling, for U(1): the drop of every doubling tends to zero

The row of `RowDoubling` with angles. After `n` doublings the glued plaquette is the sum of `2ⁿ` angles and the current is `β` times the sum of their sines.

* **`rowDrop_le`**: for `β > 0` the drop of doubling `n` is at most `4 · 64ⁿ⁺¹ / β`. **`tendsto_rowDrop`**: at each fixed `n` it tends to `0` as `β → ∞`,
  where for SU(2) it stays at least near `2 · 4ⁿ`. The constants are not sharp.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink.U1

open MeasureTheory ProbabilityTheory RH.ScaleSplit Filter Topology

lemma ucos_add (s t : T1) : ucos (s + t) = ucos s * ucos t - usin s * usin t := Real.Angle.cos_add s t

lemma ucos_le_one (t : T1) : ucos t ≤ 1 := by nlinarith [sq_add_sq t, sq_nonneg (usin t), sq_nonneg (ucos t - 1)]

lemma sin_add_sq_le (s t : T1) : usin (s + t) ^ 2 ≤ 2 * usin s ^ 2 + 2 * usin t ^ 2 := by
  rw [usin_add]
  have hs := sq_add_sq s
  have ht := sq_add_sq t
  nlinarith [sq_nonneg (usin s * ucos t - ucos s * usin t), mul_nonneg (sq_nonneg (usin s)) (sq_nonneg (usin t))]

lemma one_sub_cos_add_le (s t : T1) : 1 - ucos (s + t) ≤ 2 * (1 - ucos s) + 2 * (1 - ucos t) := by
  rw [ucos_add]
  have hs := sq_add_sq s
  have ht := sq_add_sq t
  have e : 2 * (2 * (1 - ucos s) + 2 * (1 - ucos t) - (1 - (ucos s * ucos t - usin s * usin t))) =
      (1 - 2 * ucos s + (ucos s * ucos t - usin s * usin t)) ^ 2 + (-2 * usin s + (usin s * ucos t + ucos s * usin t)) ^ 2 := by
    linear_combination (-(4 + (usin t ^ 2 + ucos t ^ 2) - 4 * ucos t)) * hs - ht
  nlinarith [sq_nonneg (1 - 2 * ucos s + (ucos s * ucos t - usin s * usin t)), sq_nonneg (-2 * usin s + (usin s * ucos t + ucos s * usin t))]

/-- What is used of a glued piece: its angle is small, and the current is nearly `β` times the sine of the glued angle. -/
structure Small {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → T1) (X : Ω → ℝ) (β s t e : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  measV : Measurable V
  memX : MemLp X 2 μ
  sin_sq : ∫ ω, usin (V ω) ^ 2 ∂μ ≤ s
  cos_sq : ∫ ω, (1 - ucos (V ω)) ^ 2 ∂μ ≤ t
  err : ∫ ω, (X ω - β * usin (V ω)) ^ 2 ∂μ ≤ e

@[instance_reducible] def halves {Ω : Type*} [MeasurableSpace Ω] (V : Ω → T1) : MeasurableSpace (Ω × Ω) := MeasurableSpace.comap (fun p : Ω × Ω => (V p.1, V p.2)) inferInstance
@[instance_reducible] def whole {Ω : Type*} [MeasurableSpace Ω] (V : Ω → T1) : MeasurableSpace (Ω × Ω) := MeasurableSpace.comap (fun p : Ω × Ω => V p.1 + V p.2) inferInstance

/-- The drop of the gluing of two copies of a piece. -/
def doubleDrop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Ω → T1) (X : Ω → ℝ) : ℝ :=
  ∫ p, (Var[(μ.prod μ)[fun p : Ω × Ω => X p.1 + X p.2 | halves V]; μ.prod μ | whole V]) p ∂(μ.prod μ)

namespace Small

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → T1} {X : Ω → ℝ} {β s t e : ℝ} (hp : Small μ V X β s t e)
include hp

lemma bdd {f : T1 → ℝ} (hf : Continuous f) : MemLp (fun ω => f (V ω)) 2 μ := by
  have := hp.prob
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound (hf.measurable.comp hp.measV).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _ (Set.mem_univ _))

lemma int {f : T1 → ℝ} (hf : Continuous f) : Integrable (fun ω => f (V ω)) μ := by
  have := hp.prob
  exact (hp.bdd hf).integrable one_le_two

lemma fst_int (f : Ω → ℝ) : ∫ p : Ω × Ω, f p.1 ∂(μ.prod μ) = ∫ ω, f ω ∂μ := by
  have := hp.prob
  have h := integral_prod_mul (μ := μ) (ν := μ) f (fun _ => (1 : ℝ))
  simpa using h

lemma snd_int (f : Ω → ℝ) : ∫ p : Ω × Ω, f p.2 ∂(μ.prod μ) = ∫ ω, f ω ∂μ := by
  have := hp.prob
  have h := integral_prod_mul (μ := μ) (ν := μ) (fun _ => (1 : ℝ)) f
  simpa using h

/-- Two copies glued are again small, with larger constants. -/
theorem double : Small (μ.prod μ) (fun p : Ω × Ω => V p.1 + V p.2) (fun p => X p.1 + X p.2) β (4 * s) (16 * t) (6 * e + 12 * β ^ 2 * (s * t)) := by
  have := hp.prob
  have hs := continuous_usin
  have hc := continuous_ucos
  have hV2 : Measurable fun p : Ω × Ω => V p.1 + V p.2 := (hp.measV.comp measurable_fst).add (hp.measV.comp measurable_snd)
  have iS : Integrable (fun ω => usin (V ω) ^ 2) μ := hp.int (f := fun x => usin x ^ 2) (by fun_prop)
  have iC : Integrable (fun ω => (1 - ucos (V ω)) ^ 2) μ := hp.int (f := fun x => (1 - ucos x) ^ 2) (by fun_prop)
  have mE : MemLp (fun ω => X ω - β * usin (V ω)) 2 μ := hp.memX.sub ((hp.bdd hs).const_mul β)
  have iE : Integrable (fun ω => (X ω - β * usin (V ω)) ^ 2) μ := mE.integrable_sq
  have bd2 : ∀ f : T1 → ℝ, Continuous f → MemLp (fun p : Ω × Ω => f (V p.1 + V p.2)) 2 (μ.prod μ) := fun f hf => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound (hf.measurable.comp hV2).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _ (Set.mem_univ _))
  have hs0 : 0 ≤ ∫ ω, usin (V ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have ht0 : 0 ≤ ∫ ω, (1 - ucos (V ω)) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have mX : MemLp (fun p : Ω × Ω => X p.1 + X p.2) 2 (μ.prod μ) := (hp.memX.comp_fst μ).add (hp.memX.comp_snd μ)
  refine ⟨inferInstance, hV2, mX, ?_, ?_, ?_⟩
  · have j1 : Integrable (fun p : Ω × Ω => 2 * usin (V p.1) ^ 2) (μ.prod μ) := (iS.comp_fst μ).const_mul 2
    have j2 : Integrable (fun p : Ω × Ω => 2 * usin (V p.2) ^ 2) (μ.prod μ) := (iS.comp_snd μ).const_mul 2
    calc _ ≤ ∫ p : Ω × Ω, (2 * usin (V p.1) ^ 2 + 2 * usin (V p.2) ^ 2) ∂(μ.prod μ) :=
          integral_mono (bd2 usin hs).integrable_sq (j1.add j2) fun p => sin_add_sq_le _ _
      _ = 4 * ∫ ω, usin (V ω) ^ 2 ∂μ := by
          rw [integral_add j1 j2, integral_const_mul, integral_const_mul, hp.fst_int (fun ω => usin (V ω) ^ 2), hp.snd_int (fun ω => usin (V ω) ^ 2)]; ring
      _ ≤ _ := by linarith [hp.sin_sq]
  · have j1 : Integrable (fun p : Ω × Ω => 8 * (1 - ucos (V p.1)) ^ 2) (μ.prod μ) := (iC.comp_fst μ).const_mul 8
    have j2 : Integrable (fun p : Ω × Ω => 8 * (1 - ucos (V p.2)) ^ 2) (μ.prod μ) := (iC.comp_snd μ).const_mul 8
    calc _ ≤ ∫ p : Ω × Ω, (8 * (1 - ucos (V p.1)) ^ 2 + 8 * (1 - ucos (V p.2)) ^ 2) ∂(μ.prod μ) := by
          refine integral_mono (bd2 (fun x => 1 - ucos x) (by fun_prop)).integrable_sq (j1.add j2) fun p => ?_
          have h1 := one_sub_cos_add_le (V p.1) (V p.2)
          have h2 := ucos_le_one (V p.1 + V p.2)
          have h3 : (1 - ucos (V p.1 + V p.2)) ^ 2 ≤ (2 * (1 - ucos (V p.1)) + 2 * (1 - ucos (V p.2))) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
          simp only
          nlinarith [sq_nonneg ((1 - ucos (V p.1)) - (1 - ucos (V p.2)))]
      _ = 16 * ∫ ω, (1 - ucos (V ω)) ^ 2 ∂μ := by
          rw [integral_add j1 j2, integral_const_mul, integral_const_mul, hp.fst_int (fun ω => (1 - ucos (V ω)) ^ 2),
            hp.snd_int (fun ω => (1 - ucos (V ω)) ^ 2)]; ring
      _ ≤ _ := by linarith [hp.cos_sq]
  · have j1 : Integrable (fun p : Ω × Ω => 3 * (X p.1 - β * usin (V p.1)) ^ 2) (μ.prod μ) := (iE.comp_fst μ).const_mul 3
    have j2 : Integrable (fun p : Ω × Ω => 3 * (X p.2 - β * usin (V p.2)) ^ 2) (μ.prod μ) := (iE.comp_snd μ).const_mul 3
    have j3 : Integrable (fun p : Ω × Ω => (6 * β ^ 2) * (usin (V p.1) ^ 2 * (1 - ucos (V p.2)) ^ 2)) (μ.prod μ) := (iS.mul_prod iC).const_mul _
    have j4 : Integrable (fun p : Ω × Ω => (6 * β ^ 2) * ((1 - ucos (V p.1)) ^ 2 * usin (V p.2) ^ 2)) (μ.prod μ) := (iC.mul_prod iS).const_mul _
    have j12 : Integrable (fun p : Ω × Ω => 3 * (X p.1 - β * usin (V p.1)) ^ 2 + 3 * (X p.2 - β * usin (V p.2)) ^ 2) (μ.prod μ) := j1.add j2
    have j34 : Integrable (fun p : Ω × Ω => (6 * β ^ 2) * (usin (V p.1) ^ 2 * (1 - ucos (V p.2)) ^ 2) +
        (6 * β ^ 2) * ((1 - ucos (V p.1)) ^ 2 * usin (V p.2) ^ 2)) (μ.prod μ) := j3.add j4
    have hst : (∫ ω, usin (V ω) ^ 2 ∂μ) * (∫ ω, (1 - ucos (V ω)) ^ 2 ∂μ) ≤ s * t :=
      mul_le_mul hp.sin_sq hp.cos_sq ht0 (hs0.trans hp.sin_sq)
    calc _ ≤ ∫ p : Ω × Ω, ((3 * (X p.1 - β * usin (V p.1)) ^ 2 + 3 * (X p.2 - β * usin (V p.2)) ^ 2) +
            ((6 * β ^ 2) * (usin (V p.1) ^ 2 * (1 - ucos (V p.2)) ^ 2) + (6 * β ^ 2) * ((1 - ucos (V p.1)) ^ 2 * usin (V p.2) ^ 2))) ∂(μ.prod μ) := by
          refine integral_mono (mX.sub ((bd2 usin hs).const_mul β)).integrable_sq (j12.add j34) fun p => ?_
          simp only [usin_add]
          set a := X p.1 - β * usin (V p.1) with ha
          set b := X p.2 - β * usin (V p.2) with hb
          set c := β * (usin (V p.1) * (1 - ucos (V p.2))) with hc'
          set d := β * ((1 - ucos (V p.1)) * usin (V p.2)) with hd
          have e1 : X p.1 + X p.2 - β * (usin (V p.1) * ucos (V p.2) + ucos (V p.1) * usin (V p.2)) = a + b + (c + d) := by rw [ha, hb, hc', hd]; ring
          have e2 : (6 * β ^ 2) * (usin (V p.1) ^ 2 * (1 - ucos (V p.2)) ^ 2) + (6 * β ^ 2) * ((1 - ucos (V p.1)) ^ 2 * usin (V p.2) ^ 2) =
              6 * c ^ 2 + 6 * d ^ 2 := by rw [hc', hd]; ring
          rw [e1, e2]
          nlinarith [sq_nonneg (a - b), sq_nonneg (a - (c + d)), sq_nonneg (b - (c + d)), sq_nonneg (c - d)]
      _ = 6 * (∫ ω, (X ω - β * usin (V ω)) ^ 2 ∂μ) + 12 * β ^ 2 * ((∫ ω, usin (V ω) ^ 2 ∂μ) * ∫ ω, (1 - ucos (V ω)) ^ 2 ∂μ) := by
          rw [integral_add j12 j34, integral_add j1 j2, integral_add j3 j4, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            hp.fst_int (fun ω => (X ω - β * usin (V ω)) ^ 2), hp.snd_int (fun ω => (X ω - β * usin (V ω)) ^ 2),
            integral_prod_mul (fun ω => usin (V ω) ^ 2) (fun ω => (1 - ucos (V ω)) ^ 2),
            integral_prod_mul (fun ω => (1 - ucos (V ω)) ^ 2) (fun ω => usin (V ω) ^ 2)]; ring
      _ ≤ _ := by nlinarith [hp.err, mul_le_mul_of_nonneg_left hst (sq_nonneg β)]

/-- The drop of the gluing is at most the error of the doubled piece. -/
theorem doubleDrop_le : doubleDrop μ V X ≤ 6 * e + 12 * β ^ 2 * (s * t) := by
  have hd := hp.double
  have := hp.prob
  have hle : whole V ≤ halves V := by
    have h : whole V = MeasurableSpace.comap (fun p : Ω × Ω => (V p.1, V p.2)) (MeasurableSpace.comap (fun q : T1 × T1 => q.1 + q.2) inferInstance) := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [h]
    exact MeasurableSpace.comap_mono (measurable_fst.add measurable_snd).comap_le
  have hh : halves V ≤ (inferInstance : MeasurableSpace (Ω × Ω)) := ((hp.measV.comp measurable_fst).prodMk (hp.measV.comp measurable_snd)).comap_le
  have hgm : StronglyMeasurable[whole V] fun p : Ω × Ω => β * usin (V p.1 + V p.2) :=
    ((continuous_usin.measurable.const_mul β).comp (comap_measurable (fun p : Ω × Ω => V p.1 + V p.2))).stronglyMeasurable
  exact ((drop_le_condVar hle hh hd.memX).trans
    (condVar_le_of_fit (hle.trans hh) hd.memX ((hd.bdd continuous_usin).const_mul β) hgm)).trans hd.err

end Small

/-! ### The row -/

/-- The plaquette angles of a row of length `2ⁿ`, paired up. -/
def Row : ℕ → Type
  | 0 => T1
  | n + 1 => Row n × Row n

instance rowMeasurable : ∀ n, MeasurableSpace (Row n)
  | 0 => inferInstanceAs (MeasurableSpace T1)
  | n + 1 => @Prod.instMeasurableSpace _ _ (rowMeasurable n) (rowMeasurable n)

/-- One plaquette with Wilson's weight. -/
def plaqLaw (β : ℝ) : Measure T1 := haar.tilted fun t => β * ucos t

def rowLaw (β : ℝ) : ∀ n, Measure (Row n)
  | 0 => plaqLaw β
  | n + 1 => (rowLaw β n).prod (rowLaw β n)

def rowLoop : ∀ n, Row n → T1
  | 0 => fun t => t
  | n + 1 => fun p => rowLoop n p.1 + rowLoop n p.2

def rowCurrent (β : ℝ) : ∀ n, Row n → ℝ
  | 0 => fun t => β * usin t
  | n + 1 => fun p => rowCurrent β n p.1 + rowCurrent β n p.2

/-- The drop of doubling number `n`. -/
def rowDrop (β : ℝ) (n : ℕ) : ℝ := doubleDrop (rowLaw β n) (rowLoop n) (rowCurrent β n)

lemma plaq_mean (β : ℝ) (f : T1 → ℝ) : ∫ t, f t ∂(plaqLaw β) = (∫ t, f t * Real.exp (β * ucos t) ∂haar) / Z β := by
  rw [plaqLaw, integral_tilted, ← integral_div]
  congr 1; ext t; rw [smul_eq_mul, Z]; ring

theorem plaq_small {β : ℝ} (hβ : 0 < β) : Small (plaqLaw β) (fun t => t) (fun t => β * usin t) β (1 / β) (16 / β ^ 2) 0 := by
  have hpr : IsProbabilityMeasure (plaqLaw β) := isProbabilityMeasure_tilted (integrable_circle (continuous_weight β))
  have hZ := Z_pos β
  refine ⟨hpr, measurable_id, ?_, ?_, ?_, ?_⟩
  · refine MemLp.of_bound (continuous_usin.measurable.const_mul β).aestronglyMeasurable |β| (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg β) (abs_usin_le t)
  · rw [plaq_mean β fun t => usin t ^ 2, div_le_div_iff₀ hZ hβ]
    linarith [sin_sq_le β]
  · rw [plaq_mean β fun t => (1 - ucos t) ^ 2, div_le_div_iff₀ hZ (by positivity)]
    linarith [one_sub_cos_sq_le hβ]
  · simp

theorem row_small {β : ℝ} (hβ : 0 < β) : ∀ n, Small (rowLaw β n) (rowLoop n) (rowCurrent β n) β (4 ^ n / β) (16 ^ (n + 1) / β ^ 2) (4 * 64 ^ n / β)
  | 0 => by
    have h := plaq_small hβ
    exact ⟨h.prob, h.measV, h.memX, h.sin_sq.trans (by simp), h.cos_sq.trans (by simp), h.err.trans (by positivity)⟩
  | n + 1 => by
    have h := (row_small hβ n).double
    have h64 : (4 : ℝ) ^ n * 16 ^ n = 64 ^ n := by rw [← mul_pow]; norm_num
    refine ⟨h.prob, h.measV, h.memX, h.sin_sq.trans (le_of_eq ?_), h.cos_sq.trans (le_of_eq ?_), h.err.trans ?_⟩
    · rw [pow_succ]; ring
    · rw [pow_succ (16 : ℝ) (n + 1)]; ring
    · have e : 6 * (4 * 64 ^ n / β) + 12 * β ^ 2 * (4 ^ n / β * (16 ^ (n + 1) / β ^ 2)) = 216 * 64 ^ n / β := by
        rw [pow_succ (16 : ℝ) n]
        field_simp
        linear_combination 192 * h64
      rw [e, pow_succ]
      refine div_le_div_of_nonneg_right ?_ hβ.le
      nlinarith [pow_pos (show (0 : ℝ) < 64 by norm_num) n]

/-- **For U(1) the drop of doubling `n` is at most `4 · 64ⁿ⁺¹ / β`.** -/
theorem rowDrop_le {β : ℝ} (hβ : 0 < β) (n : ℕ) : rowDrop β n ≤ 4 * 64 ^ (n + 1) / β := by
  refine (row_small hβ n).doubleDrop_le.trans ?_
  have h64 : (4 : ℝ) ^ n * 16 ^ n = 64 ^ n := by rw [← mul_pow]; norm_num
  have e : 6 * (4 * 64 ^ n / β) + 12 * β ^ 2 * (4 ^ n / β * (16 ^ (n + 1) / β ^ 2)) = 216 * 64 ^ n / β := by
    rw [pow_succ (16 : ℝ) n]
    field_simp
    linear_combination 192 * h64
  rw [e, pow_succ]
  refine div_le_div_of_nonneg_right ?_ hβ.le
  nlinarith [pow_pos (show (0 : ℝ) < 64 by norm_num) n]

/-- **For U(1) the drop of every doubling tends to zero.** -/
theorem tendsto_rowDrop (n : ℕ) : Tendsto (fun β => rowDrop β n) atTop (𝓝 0) := by
  have h : Tendsto (fun β : ℝ => 4 * 64 ^ (n + 1) / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun β => condVar_integral_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ using rowDrop_le hβ n

end RH.SharedLink.U1

end
