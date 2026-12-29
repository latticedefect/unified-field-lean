import Vendor.Whole.Dec28.HopfLink.GaussLink
import Vendor.Whole.Dec28.HopfLink.Flat
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Linking in the three-sphere, from any viewpoint

Tom, 2026-12-29: "Prove Ghys's step".

* `E`: Gauss's element of two curves on the three-sphere, laid out in space from the pole (`st`, `dst` of `HopfLink.Stereo`). It is bounded by the distance on the sphere (`E_le`), also when a curve runs through the pole.
* `I x y`: its integral. If no curve runs through the pole it is Gauss's linking integral of the two curves in space (`I_gauss`).
* **`I_contAt`**: it depends continuously on the curves, also where one runs through the pole; there the element jumps, but only at single times (`ae_level`).
* **`I_int`**: it is a whole number for any two closed curves that do not meet. **`I_const`**: so it stays the same in every motion without contact. **`I_view`**: and it does not depend on the point from which the sphere is laid out.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GhysLink

open Set MeasureTheory Filter Topology Matrix RH.HopfLink

abbrev V4 := Fin 4 → ℝ

/-- Gauss's element on the sphere. -/
def E (x a y b : V4) : ℝ := W (st x - st y) (dst x a) (dst y b)

theorem dst_zero (x : V4) : dst x 0 = 0 := by funext i; fin_cases i <;> simp [dst]

theorem E_zero₁ {x a y b : V4} (h : x = pole ∨ a = 0) : E x a y b = 0 := by
  have : dst x a = 0 := by rcases h with h | h; exacts [dst_pole (by rw [h]; simp [pole]), by rw [h, dst_zero]]
  rw [E, this, W, show det3 (st x - st y) 0 (dst y b) = 0 by simp [det3], zero_div]
theorem E_zero₂ {x a y b : V4} (h : y = pole ∨ b = 0) : E x a y b = 0 := by
  have : dst y b = 0 := by rcases h with h | h; exacts [dst_pole (by rw [h]; simp [pole]), by rw [h, dst_zero]]
  rw [E, this, W, show det3 (st x - st y) (dst x a) 0 = 0 by simp [det3], zero_div]

theorem dot_nonneg (a : V4) : 0 ≤ a ⬝ᵥ a := by rw [unit_iff]; positivity

theorem nsq_dst' {v a : V4} (hv : v ⬝ᵥ v = 1) (h1 : v 3 ≠ 1) (hva : v ⬝ᵥ a = 0) : nsq (dst v a) = (a ⬝ᵥ a) / (1 - v 3) ^ 2 := by
  have h := (lt_one hv h1).ne'
  rw [unit_iff] at hv
  rw [unit_iff]
  simp only [dotProduct, Fin.sum_univ_four] at hva
  simp only [nsq, dst, cons_val_zero, cons_val_one, cons_val]
  field_simp
  linear_combination a 3 ^ 2 * hv + 2 * a 3 * (1 - v 3) * hva

/-- **The element is bounded by the distance on the sphere**, at the pole too. -/
theorem E_le {v w a b : V4} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (hva : v ⬝ᵥ a = 0) (hwb : w ⬝ᵥ b = 0) (h : v ≠ w) : |E v a w b| ≤ √(a ⬝ᵥ a) * √(b ⬝ᵥ b) / d4 v w := by
  have hd := d4_pos h
  by_cases h1 : v 3 = 1
  · rw [E_zero₁ (Or.inl (eq_pole hv h1)), abs_zero]; positivity
  by_cases h2 : w 3 = 1
  · rw [E_zero₂ (Or.inl (eq_pole hw h2)), abs_zero]; positivity
  have p1 := lt_one hv h1
  have p2 := lt_one hw h2
  have e := nsq_st_sub hv hw h1 h2
  have hn : 0 < nsq (st v - st w) := by rw [e]; positivity
  have hs := Real.sqrt_pos.2 hn
  have hs2 := Real.sq_sqrt hn.le
  have aa := dot_nonneg a
  have bb := dot_nonneg b
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have k := det3_sq_le (st v - st w) (dst v a) (dst w b)
  rw [nsq_dst' hv h1 hva, nsq_dst' hw h2 hwb] at k
  have e6 : (√(nsq (st v - st w)) ^ 3) ^ 2 = nsq (st v - st w) ^ 3 := by rw [← hs2]; ring_nf; rw [hs2]
  rw [E, W, div_pow, e6, div_le_iff₀ (by positivity), div_pow, mul_pow, Real.sq_sqrt aa, Real.sq_sqrt bb]
  refine k.trans (le_of_eq ?_)
  rw [e]; field_simp

/-! ## 1. Continuity of the element -/

theorem st_contAt {A : Type*} [TopologicalSpace A] {x : A → V4} {l : Filter A} {x₀ : V4} (hx : Tendsto x l (𝓝 x₀)) (h : x₀ 3 ≠ 1) : Tendsto (fun p => st (x p)) l (𝓝 (st x₀)) := by
  have n : (1 : ℝ) - x₀ 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have c := fun i => (tendsto_pi_nhds.1 hx) i
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact (c 0).div (tendsto_const_nhds.sub (c 3)) n
  · exact (c 1).div (tendsto_const_nhds.sub (c 3)) n
  · exact (c 2).div (tendsto_const_nhds.sub (c 3)) n

theorem dst_contAt {A : Type*} [TopologicalSpace A] {x a : A → V4} {l : Filter A} {x₀ a₀ : V4} (hx : Tendsto x l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀)) (h : x₀ 3 ≠ 1) : Tendsto (fun p => dst (x p) (a p)) l (𝓝 (dst x₀ a₀)) := by
  have n : (1 : ℝ) - x₀ 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have c := fun i => (tendsto_pi_nhds.1 hx) i
  have d := fun i => (tendsto_pi_nhds.1 ha) i
  have m := tendsto_const_nhds (x := (1 : ℝ)) (f := l) |>.sub (c 3)
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact ((d 0).div m n).add (((c 0).mul (d 3)).div (m.pow 2) (pow_ne_zero 2 n))
  · exact ((d 1).div m n).add (((c 1).mul (d 3)).div (m.pow 2) (pow_ne_zero 2 n))
  · exact ((d 2).div m n).add (((c 2).mul (d 3)).div (m.pow 2) (pow_ne_zero 2 n))

theorem dot_cont : Continuous fun p : V4 × V4 => p.1 ⬝ᵥ p.2 := by simp only [dotProduct, Fin.sum_univ_four]; fun_prop
theorem d4_cont : Continuous fun p : V4 × V4 => d4 p.1 p.2 := by unfold d4; fun_prop

theorem dot_tendsto {A : Type*} {l : Filter A} {a b : A → V4} {a₀ b₀ : V4} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) : Tendsto (fun p => a p ⬝ᵥ b p) l (𝓝 (a₀ ⬝ᵥ b₀)) := by
  have c := fun i => tendsto_pi_nhds.1 ha i
  have d := fun i => tendsto_pi_nhds.1 hb i
  simp only [dotProduct, Fin.sum_univ_four]
  exact ((((c 0).mul (d 0)).add ((c 1).mul (d 1))).add ((c 2).mul (d 2))).add ((c 3).mul (d 3))
theorem d4_tendsto {A : Type*} {l : Filter A} {a b : A → V4} {a₀ b₀ : V4} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) : Tendsto (fun p => d4 (a p) (b p)) l (𝓝 (d4 a₀ b₀)) := by
  have c := fun i => (tendsto_pi_nhds.1 ha i).sub (tendsto_pi_nhds.1 hb i) |>.pow 2
  simp only [d4]
  exact (((c 0).add (c 1)).add (c 2)).add (c 3)

/-- The element is continuous, also at the pole when the curve stands still there. -/
theorem E_tendsto {A : Type*} [TopologicalSpace A] {l : Filter A} {x a y b : A → V4} {x₀ a₀ y₀ b₀ : V4} (hx : Tendsto x l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀)) (hy : Tendsto y l (𝓝 y₀)) (hb : Tendsto b l (𝓝 b₀))
    (ux : ∀ p, x p ⬝ᵥ x p = 1) (uy : ∀ p, y p ⬝ᵥ y p = 1) (ux₀ : x₀ ⬝ᵥ x₀ = 1) (uy₀ : y₀ ⬝ᵥ y₀ = 1) (ox : ∀ p, x p ⬝ᵥ a p = 0) (oy : ∀ p, y p ⬝ᵥ b p = 0) (ne : ∀ p, x p ≠ y p) (ne₀ : x₀ ≠ y₀)
    (h₁ : x₀ ≠ pole ∨ a₀ = 0) (h₂ : y₀ ≠ pole ∨ b₀ = 0) : Tendsto (fun p => E (x p) (a p) (y p) (b p)) l (𝓝 (E x₀ a₀ y₀ b₀)) := by
  have bd : Tendsto (fun p => √(a p ⬝ᵥ a p) * √(b p ⬝ᵥ b p) / d4 (x p) (y p)) l (𝓝 (√(a₀ ⬝ᵥ a₀) * √(b₀ ⬝ᵥ b₀) / d4 x₀ y₀)) := by
    have da : Tendsto (fun p => a p ⬝ᵥ a p) l (𝓝 (a₀ ⬝ᵥ a₀)) := dot_tendsto ha ha
    have db : Tendsto (fun p => b p ⬝ᵥ b p) l (𝓝 (b₀ ⬝ᵥ b₀)) := dot_tendsto hb hb
    have dd : Tendsto (fun p => d4 (x p) (y p)) l (𝓝 (d4 x₀ y₀)) := d4_tendsto hx hy
    exact (da.sqrt.mul db.sqrt).div dd (d4_pos ne₀).ne'
  have sq : √(a₀ ⬝ᵥ a₀) * √(b₀ ⬝ᵥ b₀) / d4 x₀ y₀ = 0 → E x₀ a₀ y₀ b₀ = 0 → Tendsto (fun p => E (x p) (a p) (y p) (b p)) l (𝓝 (E x₀ a₀ y₀ b₀)) := fun z e => by
    rw [e]; rw [z] at bd
    exact squeeze_zero_norm (fun p => E_le (ux p) (uy p) (ox p) (oy p) (ne p)) bd
  by_cases a0 : a₀ = 0
  · exact sq (by rw [a0]; simp) (E_zero₁ (Or.inr a0))
  by_cases b0 : b₀ = 0
  · exact sq (by rw [b0]; simp) (E_zero₂ (Or.inr b0))
  have x3 : x₀ 3 ≠ 1 := fun h => (h₁.resolve_right a0) (eq_pole ux₀ h)
  have y3 : y₀ 3 ≠ 1 := fun h => (h₂.resolve_right b0) (eq_pole uy₀ h)
  exact W_tendsto ((st_contAt hx x3).sub (st_contAt hy y3)) (dst_contAt hx ha x3) (dst_contAt hy hb y3) (st_ne ux₀ uy₀ x3 y3 ne₀)

/-! ## 2. Closed curves on the sphere -/

/-- A closed curve on the three-sphere. -/
structure Loop (x : ℝ → V4) : Prop where
  smooth : ContDiff ℝ 1 x
  closed : ∀ t, x (t + 2 * Real.pi) = x t
  unit : ∀ t, x t ⬝ᵥ x t = 1

theorem Loop.has {x : ℝ → V4} (h : Loop x) (t : ℝ) : HasDerivAt x (deriv x t) t := (h.smooth.differentiable one_ne_zero t).hasDerivAt

theorem Loop.orth {x : ℝ → V4} (h : Loop x) (t : ℝ) : x t ⬝ᵥ deriv x t = 0 := by
  have c := fun i => hasDerivAt_pi.1 (h.has t) i
  have d := (((c 0).fun_pow 2).fun_add ((c 1).fun_pow 2)).fun_add (((c 2).fun_pow 2).fun_add ((c 3).fun_pow 2))
  have e : (fun t => x t 0 ^ 2 + x t 1 ^ 2 + (x t 2 ^ 2 + x t 3 ^ 2)) = fun _ => 1 := funext fun t => by have := h.unit t; rw [unit_iff] at this; linarith
  rw [e] at d
  have k := d.unique (hasDerivAt_const t (1 : ℝ))
  simp only [dotProduct, Fin.sum_univ_four]
  norm_num at k
  linarith

/-- A moving curve is at a given point only at single times. -/
theorem ae_level {x : ℝ → V4} (h : ContDiff ℝ 1 x) (c : V4) : ∀ᵐ t : ℝ, x t ≠ c ∨ deriv x t = 0 := by
  let S : Set ℝ := {t | x t = c ∧ deriv x t ≠ 0}
  have d : DiscreteTopology S := discreteTopology_subtype_iff.2 fun t ht => by
    rw [inf_principal_eq_bot]
    have := ((h.differentiable one_ne_zero t).hasDerivAt).eventually_ne (c := c) ht.2
    filter_upwards [this] with z hz k using hz k.1
  have cS : S.Countable := by have := d; exact Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := S))
  have z := cS.measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with t ht
  by_contra k
  push Not at k
  exact ht k

/-- Gauss's integral of two closed curves on the sphere. -/
def I (x y : ℝ → V4) : ℝ := (4 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, E (x t) (deriv x t) (y u) (deriv y u)

theorem three_ne {v : V4} (hv : v ⬝ᵥ v = 1) (h : v ≠ pole) : v 3 ≠ 1 := fun k => h (eq_pole hv k)

/-- **Off the pole it is Gauss's linking integral in space.** -/
theorem I_gauss {x y : ℝ → V4} (hx : Loop x) (hy : Loop y) (px : ∀ t, x t ≠ pole) (py : ∀ u, y u ≠ pole) : gaussLink (fun t => st (x t)) (fun u => st (y u)) = I x y := by
  rw [gaussLink, I]; congr 1
  refine intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun u _ => ?_
  rw [(st_deriv (hx.has t) (three_ne (hx.unit t) (px t))).deriv, (st_deriv (hy.has u) (three_ne (hy.unit u) (py u))).deriv, E]

theorem I_whole₀ {x y : ℝ → V4} (hx : Loop x) (hy : Loop y) (d : ∀ t u, x t ≠ y u) (px : ∀ t, x t ≠ pole) (py : ∀ u, y u ≠ pole) : ∃ k : ℤ, I x y = k := by
  have P : Pair (fun t => st (x t)) (fun u => st (y u)) :=
    { smooth₁ := contDiff_iff_contDiffAt.2 fun t => st_contDiffAt hx.smooth.contDiffAt (three_ne (hx.unit t) (px t))
      smooth₂ := contDiff_iff_contDiffAt.2 fun t => st_contDiffAt hy.smooth.contDiffAt (three_ne (hy.unit t) (py t))
      closed₁ := fun t => by rw [hx.closed]
      closed₂ := fun t => by rw [hy.closed]
      apart := fun t u e => st_ne (hx.unit t) (hy.unit u) (three_ne (hx.unit t) (px t)) (three_ne (hy.unit u) (py u)) (d t u) (sub_eq_zero.2 e) }
  rw [← I_gauss hx hy px py]; exact gauss_whole P

theorem I_still (c : V4) (y : ℝ → V4) : I (fun _ => c) y = 0 := by
  have : ∀ t u, E c (deriv (fun _ : ℝ => c) t) (y u) (deriv y u) = 0 := fun t u => E_zero₁ (Or.inr (deriv_const t c))
  simp only [I, this, intervalIntegral.integral_zero, mul_zero]

/-! ## 3. It depends continuously on the curves -/

theorem st_meas : Measurable st := measurable_pi_iff.2 fun i => by
  fin_cases i <;> exact Measurable.div (measurable_pi_apply _) (measurable_const.sub (measurable_pi_apply _))
theorem dst_meas : Measurable fun p : V4 × V4 => dst p.1 p.2 := measurable_pi_iff.2 fun i => by
  have a : ∀ i, Measurable fun p : V4 × V4 => p.1 i := fun i => (measurable_pi_apply i).comp measurable_fst
  have b : ∀ i, Measurable fun p : V4 × V4 => p.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  have m : Measurable fun p : V4 × V4 => 1 - p.1 3 := measurable_const.sub (a 3)
  fin_cases i
  · exact ((b 0).div m).add (((a 0).mul (b 3)).div (m.pow_const 2))
  · exact ((b 1).div m).add (((a 1).mul (b 3)).div (m.pow_const 2))
  · exact ((b 2).div m).add (((a 2).mul (b 3)).div (m.pow_const 2))

theorem E_meas {x y : ℝ → V4} (hx : Loop x) (hy : Loop y) : Measurable fun z : ℝ × ℝ => E (x z.1) (deriv x z.1) (y z.2) (deriv y z.2) := by
  have a := hx.smooth.continuous.measurable
  have b := hy.smooth.continuous.measurable
  exact W_measurable ((st_meas.comp (a.comp measurable_fst)).sub (st_meas.comp (b.comp measurable_snd))) (dst_meas.comp ((a.comp measurable_fst).prodMk ((measurable_deriv x).comp measurable_fst)))
    (dst_meas.comp ((b.comp measurable_snd).prodMk ((measurable_deriv y).comp measurable_snd)))

/-- A continuous function is bounded near one value of the parameter, along the whole of both curves. -/
theorem near_le {P : Type*} [TopologicalSpace P] {G : P × ℝ × ℝ → ℝ} (hG : Continuous G) (p₀ : P) : ∃ C, 0 ≤ C ∧ ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ u ∈ Icc (0 : ℝ) (2 * Real.pi), G (p, t, u) ≤ C := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℝ × ℝ => G (p₀, z)) (hG.comp (continuous_const.prodMk continuous_id)).continuousOn
  have k := hK.eventually_forall_of_forall_eventually (x₀ := p₀) (P := fun p z => G (p, z) < |C| + 1) fun z hz => by
    have : G (p₀, z) < |C| + 1 := by have := hC z hz; rw [Real.norm_eq_abs] at this; linarith [le_abs_self (G (p₀, z)), le_abs_self C]
    exact hG.continuousAt.eventually (gt_mem_nhds this)
  exact ⟨|C| + 1, by positivity, by filter_upwards [k] with p hp t ht u hu using (hp (t, u) ⟨ht, hu⟩).le⟩

section
variable {P : Type*} [TopologicalSpace P] {X Y : P → ℝ → V4} (hX : ∀ p, Loop (X p)) (hY : ∀ p, Loop (Y p)) (cX : Continuous fun q : P × ℝ => X q.1 q.2) (cX' : Continuous fun q : P × ℝ => deriv (X q.1) q.2)
  (cY : Continuous fun q : P × ℝ => Y q.1 q.2) (cY' : Continuous fun q : P × ℝ => deriv (Y q.1) q.2) (d : ∀ p t u, X p t ≠ Y p u)
include hX hY cX cX' cY cY' d

/-- **The integral depends continuously on the curves**, also where they run through the pole. -/
theorem I_contAt [FirstCountableTopology P] (p₀ : P) : ContinuousAt (fun p => I (X p) (Y p)) p₀ := by
  have hπ := Real.two_pi_pos
  have at₁ : ∀ {Z : P × ℝ → V4}, Continuous Z → Continuous fun q : P × ℝ × ℝ => Z (q.1, q.2.1) := fun h => h.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have at₂ : ∀ {Z : P × ℝ → V4}, Continuous Z → Continuous fun q : P × ℝ × ℝ => Z (q.1, q.2.2) := fun h => h.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have cG : Continuous fun q : P × ℝ × ℝ => √(deriv (X q.1) q.2.1 ⬝ᵥ deriv (X q.1) q.2.1) * √(deriv (Y q.1) q.2.2 ⬝ᵥ deriv (Y q.1) q.2.2) / d4 (X q.1 q.2.1) (Y q.1 q.2.2) := by
    refine Continuous.div (Continuous.mul ?_ ?_) (d4_cont.comp ((at₁ cX).prodMk (at₂ cY))) fun q => (d4_pos (d _ _ _)).ne'
    · exact Real.continuous_sqrt.comp (dot_cont.comp ((at₁ cX').prodMk (at₁ cX')))
    · exact Real.continuous_sqrt.comp (dot_cont.comp ((at₂ cY').prodMk (at₂ cY')))
  obtain ⟨C, hC0, hC⟩ := near_le cG p₀
  have bd : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ u ∈ Icc (0 : ℝ) (2 * Real.pi), ‖E (X p t) (deriv (X p) t) (Y p u) (deriv (Y p) u)‖ ≤ C := by
    filter_upwards [hC] with p hp t ht u hu
    exact (E_le ((hX p).unit t) ((hY p).unit u) ((hX p).orth t) ((hY p).orth u) (d p t u)).trans (hp t ht u hu)
  have sub : ∀ {t : ℝ}, t ∈ uIoc (0 : ℝ) (2 * Real.pi) → t ∈ Icc (0 : ℝ) (2 * Real.pi) := fun h => by rw [uIoc_of_le hπ.le] at h; exact Ioc_subset_Icc_self h
  have tp : ∀ {Z : P → ℝ → V4}, (Continuous fun q : P × ℝ => Z q.1 q.2) → ∀ t, Tendsto (fun p => Z p t) (𝓝 p₀) (𝓝 (Z p₀ t)) := fun {Z} h t => (h.comp (continuous_id.prodMk continuous_const)).tendsto p₀
  refine Tendsto.const_mul _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * |2 * Real.pi - 0|) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun p => ?_
    have m := ((E_meas (hX p) (hY p)).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))))
    simp only [intervalIntegral.integral_of_le hπ.le]
    exact m.aestronglyMeasurable
  · filter_upwards [bd] with p hp
    exact Eventually.of_forall fun t ht => intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => hp t (sub ht) u (sub hu)
  · filter_upwards [ae_level (hX p₀).smooth pole] with t ht ht'
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun p => ((E_meas (hX p) (hY p)).comp measurable_prodMk_left).aestronglyMeasurable
    · filter_upwards [bd] with p hp
      exact Eventually.of_forall fun u hu => hp t (sub ht') u (sub hu)
    · filter_upwards [ae_level (hY p₀).smooth pole] with u hu _
      exact E_tendsto (tp cX t) (tp cX' t) (tp cY u) (tp cY' u) (fun p => (hX p).unit t) (fun p => (hY p).unit u) ((hX p₀).unit t) ((hY p₀).unit u) (fun p => (hX p).orth t) (fun p => (hY p).orth u) (fun p => d p t u) (d p₀ t u) ht hu
end

/-- A continuous function whose values are whole numbers is constant on a connected space. -/
theorem const_of_whole {P : Type*} [TopologicalSpace P] [PreconnectedSpace P] {f : P → ℝ} (hf : Continuous f) (h : ∀ p, ∃ k : ℤ, f p = k) (p q : P) : f p = f q := by
  refine isPreconnected_univ.induction₂ (fun x y => f x = f y) (fun x _ => ?_) (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) (mem_univ p) (mem_univ q)
  rw [nhdsWithin_univ]
  filter_upwards [hf.continuousAt.eventually (Metric.ball_mem_nhds (f x) one_pos)] with y hy
  obtain ⟨m, hm⟩ := h x
  obtain ⟨k, hk⟩ := h y
  rw [Real.dist_eq, hm, hk] at hy
  have : |k - m| < 1 := by exact_mod_cast hy
  rw [hm, hk, sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]

end RH.GhysLink
