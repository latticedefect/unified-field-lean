import Vendor.Whole.Jan01.SelbergQuarter.GL2R
import Mathlib.MeasureTheory.Group.Measure

/-!
# Selberg's ¼, part Q2 (the group): the Haar measure of a hyperbolic shell grows like `e^r`

Plan: `dag/plans/2027-01-01_selberg_quarter_plan.md`, part Q2.

## What is proved

Let `μ` be any Haar measure on `GL (Fin 2) ℝ` (any Borel `MeasurableSpace`), `0 < a < 1`, and
`shell a r = {g : |det g| ∈ (a, 1], det g > 0, r ≤ d(g·i, i) ≤ r + 1}` (Mathlib's hyperbolic metric and action).

* `measurableSet_shell`: the set is measurable (it is cut out by continuous functions).
* `haar_shell_ge` (**main**): `∃ c > 0, ∃ R, ∀ r ≥ R, ENNReal.ofReal (c * exp r) ≤ μ (shell a r)`.

**Proof (packing; no formula for the Haar measure).** Only left invariance and positivity on open sets are used.
The points `q_j = λ · [[s, s j], [0, 1/s]]`, `j = 0, …, ⌊D/2⌋`, with `λ² = (1 + a)/2`, `s² = 1/(2D)`,
`D = cosh (r + 1/4)`, satisfy `cosh d(q_j·i, i) = D + s²(1 + j²)/2 ∈ [D, (21/16) D]`, so `d(q_j·i, i) ∈ [r + 1/4, r + 3/4]`
once `r ≥ 3` (`cosh_step`); and `q_j = q_k · [[1, j − k], [0, 1]]` (`q_mul_n`). A small open `U ∋ 1` with
`|det − 1|` small, `d(u·i, i) < 1/4` and `U U⁻¹ ⊆ {|h₀₁| < 1}` then gives disjoint translates `q_j U ⊆ shell a r`
(isometry of `q_j`: `dist_smul_of_det_pos`), about `D/2 ≥ e^r/4` of them, each of measure `μ U > 0`.

Reuses: `GL2R.lean` (`cosh_hdist`, `dist_smul_of_det_pos`), Mathlib's `measure_preimage_mul`,
`exists_nhds_split_inv`, `IsOpen.measure_pos`. No `sorry`, no `axiom`.

Not here: the upper bound `μ (shell a r) < ∞` (the shell is relatively compact), so the statement is in `ENNReal`.
-/

set_option autoImplicit false

noncomputable section

open Matrix Real UpperHalfPlane MeasureTheory Set Filter Topology
open scoped MatrixGroups

namespace RH.SelbergQuarter

/-- The shell `{g : |det g| ∈ (a, 1], det g > 0, r ≤ d(g·i, i) ≤ r + 1}`. -/
def shell (a r : ℝ) : Set (GL (Fin 2) ℝ) :=
  {g | ‖g.val.det‖ ∈ Set.Ioc a 1 ∧ 0 < g.val.det ∧ r ≤ dist (g • I) I ∧ dist (g • I) I ≤ r + 1}

theorem continuous_det_GL : Continuous fun g : GL (Fin 2) ℝ => g.val.det :=
  Units.continuous_val.matrix_det

theorem continuous_dist_GL : Continuous fun g : GL (Fin 2) ℝ => dist (g • I) I :=
  (continuous_id.smul continuous_const).dist continuous_const

theorem measurableSet_shell [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)] (a r : ℝ) :
    MeasurableSet (shell a r) := by
  have hd := continuous_det_GL.measurable
  have hdn := (continuous_norm.comp continuous_det_GL).measurable
  have hr := continuous_dist_GL.measurable
  have e : shell a r = {g : GL (Fin 2) ℝ | a < ‖g.val.det‖} ∩ {g | ‖g.val.det‖ ≤ 1} ∩ {g | 0 < g.val.det} ∩
      {g | r ≤ dist (g • I) I} ∩ {g | dist (g • I) I ≤ r + 1} := by
    ext g; simp only [shell, mem_ofPred_eq, mem_Ioc, mem_inter_iff]; tauto
  rw [e]
  exact ((((measurableSet_lt measurable_const hdn).inter (measurableSet_le hdn measurable_const)).inter
    (measurableSet_lt measurable_const hd)).inter (measurableSet_le measurable_const hr)).inter
    (measurableSet_le hr measurable_const)

/-! ## 1. The points `q_j` -/

/-- `λ · [[s, s y], [0, 1/s]]`; it sends `i` to `y s² + i s²`. -/
def q (l s y : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![l * s, l * s * y; 0, l / s] (by
    rw [det_fin_two_of]; field_simp; simp [hl])

/-- The unipotent `[[1, t], [0, 1]]`. -/
def nU (t : ℝ) : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [det_fin_two_of])

theorem q_val (l s y : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) :
    (q l s y hl hs).val = !![l * s, l * s * y; 0, l / s] := rfl

theorem q_mul_n (l s y t : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) :
    q l s y hl hs * nU t = q l s (y + t) hl hs := by
  ext i j
  rw [Units.val_mul, q_val, q_val]
  fin_cases i <;> fin_cases j <;> simp [nU, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem det_q (l s y : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) : (q l s y hl hs).val.det = l ^ 2 := by
  rw [q_val, det_fin_two_of]; field_simp; ring

theorem cosh_dist_q (l s y : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) :
    cosh (dist (q l s y hl hs • I) I) = (s ^ 2 * (1 + y ^ 2) + 1 / s ^ 2) / 2 := by
  have h := cosh_hdist (q l s y hl hs) (by rw [det_q]; positivity)
  unfold hdist at h
  rw [h, det_q, abs_of_pos (by positivity), frob, q_val]
  simp
  field_simp

/-- `(21/16) cosh t ≤ cosh (t + 1/2)` for `t ≥ 3`. -/
theorem cosh_step {t : ℝ} (ht : 3 ≤ t) : 21 / 16 * cosh t ≤ cosh (t + 1 / 2) := by
  have h1 : 3 / 2 ≤ exp (1 / 2) := by linarith [add_one_le_exp (1 / 2 : ℝ)]
  have h2 : 7 ≤ exp (2 * t) := by linarith [add_one_le_exp (2 * t)]
  have h3 : exp t = exp (-t) * exp (2 * t) := by rw [← exp_add]; ring_nf
  have hpos := exp_pos (-t)
  have hpos' := exp_pos t
  have h4 : 7 * exp (-t) ≤ exp t := by rw [h3]; nlinarith
  rw [cosh_eq, cosh_eq, exp_add]
  have h5 : 0 ≤ exp (-(t + 1 / 2)) := (exp_pos _).le
  nlinarith

/-! ## 2. The lower bound -/

variable [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)]

/-- **The Haar measure of the shell grows at least like `e^r`.** For every Haar measure `μ` on `GL (Fin 2) ℝ` and
`0 < a < 1` there are `c > 0` and `R` with `ofReal (c e^r) ≤ μ {g : |det g| ∈ (a, 1], det g > 0, d(g·i, i) ∈ [r, r + 1]}`
for all `r ≥ R`. -/
theorem haar_shell_ge (μ : Measure (GL (Fin 2) ℝ)) [μ.IsHaarMeasure] {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ c > 0, ∃ R : ℝ, ∀ r ≥ R, ENNReal.ofReal (c * exp r) ≤ μ (shell a r) := by
  -- the scale `λ² = c₀ = (1 + a)/2`
  set c₀ : ℝ := (1 + a) / 2 with hc₀
  have hc0 : 0 < c₀ := by positivity
  have hac : a < c₀ := by rw [hc₀]; linarith
  have hc1 : c₀ < 1 := by rw [hc₀]; linarith
  set l : ℝ := √c₀
  have hl : 0 < l := Real.sqrt_pos.2 hc0
  have hl2 : l ^ 2 = c₀ := Real.sq_sqrt hc0.le
  -- the open set `O` and the window `W`
  set O : Set (GL (Fin 2) ℝ) :=
    {v | a / c₀ < v.val.det} ∩ {v | v.val.det < 1 / c₀} ∩ {v | dist (v • I) I < 1 / 4}
  have hO : IsOpen O :=
    ((isOpen_lt continuous_const continuous_det_GL).inter (isOpen_lt continuous_det_GL continuous_const)).inter
      (isOpen_lt continuous_dist_GL continuous_const)
  have h1O : (1 : GL (Fin 2) ℝ) ∈ O := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show a / c₀ < (1 : GL (Fin 2) ℝ).val.det
      rw [Units.val_one, det_one, div_lt_one hc0]; exact hac
    · show (1 : GL (Fin 2) ℝ).val.det < 1 / c₀
      rw [Units.val_one, det_one, lt_div_iff₀ hc0, one_mul]; exact hc1
    · show dist ((1 : GL (Fin 2) ℝ) • I) I < 1 / 4
      rw [one_smul, dist_self]; norm_num
  set W : Set (GL (Fin 2) ℝ) := {h | |h.val 0 1| < 1}
  have hW : W ∈ 𝓝 (1 : GL (Fin 2) ℝ) := by
    refine (isOpen_lt (Units.continuous_val.matrix_elem 0 1).abs continuous_const).mem_nhds ?_
    show |(1 : GL (Fin 2) ℝ).val 0 1| < 1
    simp
  obtain ⟨V, hV, hVW⟩ := exists_nhds_split_inv hW
  set U : Set (GL (Fin 2) ℝ) := interior (V ∩ O)
  have hUo : IsOpen U := isOpen_interior
  have h1U : (1 : GL (Fin 2) ℝ) ∈ U := mem_interior_iff_mem_nhds.2 (inter_mem hV (hO.mem_nhds h1O))
  have hUV : U ⊆ V := interior_subset.trans inter_subset_left
  have hUO : U ⊆ O := interior_subset.trans inter_subset_right
  have hμU : 0 < μ U := hUo.measure_pos μ ⟨1, h1U⟩
  -- a positive real below `μ U`
  set m : ℝ := if μ U = ⊤ then 1 else (μ U).toReal
  have hm : 0 < m := by
    by_cases h : μ U = ⊤
    · simp [m, h]
    · simp only [m, h, if_false]; exact ENNReal.toReal_pos hμU.ne' h
  have hmU : ENNReal.ofReal m ≤ μ U := by
    by_cases h : μ U = ⊤
    · simp [h]
    · simp only [m, h, if_false]; rw [ENNReal.ofReal_toReal h]
  refine ⟨m / 4, by positivity, 3, fun r hr => ?_⟩
  -- the points
  set D : ℝ := cosh (r + 1 / 4)
  have hD1 : 1 ≤ D := one_le_cosh _
  have hD0 : 0 < D := by linarith
  set s : ℝ := √((2 * D)⁻¹)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = (2 * D)⁻¹ := Real.sq_sqrt (by positivity)
  set N : ℕ := ⌊D / 2⌋₊ + 1
  set T : ℕ → Set (GL (Fin 2) ℝ) := fun j => (fun h => (q l s j hl.ne' hs.ne')⁻¹ * h) ⁻¹' U
  -- each translate lies in the shell
  have hTS : ∀ j ∈ Finset.range N, T j ⊆ shell a r := by
    intro j hj h hh
    have hjD : (j : ℝ) ≤ D / 2 := by
      have := Finset.mem_range.1 hj
      have hj' : j ≤ ⌊D / 2⌋₊ := Nat.lt_succ_iff.1 this
      exact (Nat.cast_le.2 hj').trans (Nat.floor_le (by positivity))
    set g := q l s j hl.ne' hs.ne'
    set u := g⁻¹ * h
    have hu : u ∈ O := hUO hh
    have hgu : h = g * u := by simp [u]
    have hdg : g.val.det = c₀ := by rw [det_q, hl2]
    have hdh : h.val.det = c₀ * u.val.det := by rw [hgu, Units.val_mul, det_mul, hdg]
    obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
    have hu1' : a / c₀ < u.val.det := hu1
    have hu2' : u.val.det < 1 / c₀ := hu2
    have hu3' : dist (u • I) I < 1 / 4 := hu3
    have hdet_lo : a < h.val.det := by
      rw [hdh]; rw [div_lt_iff₀ hc0] at hu1'; linarith
    have hdet_hi : h.val.det < 1 := by
      rw [hdh]; rw [lt_div_iff₀ hc0] at hu2'; linarith
    have hdpos : 0 < h.val.det := by linarith
    -- the distance of `g · i` from `i`
    have hcg := cosh_dist_q l s j hl.ne' hs.ne'
    have hlow : cosh (r + 1 / 4) ≤ cosh (dist (g • I) I) := by
      rw [hcg, hs2, show (1 : ℝ) / (2 * D)⁻¹ = 2 * D by rw [one_div, inv_inv]]
      have : 0 ≤ (2 * D)⁻¹ * (1 + (j : ℝ) ^ 2) := by positivity
      show D ≤ _
      linarith
    have hup : cosh (dist (g • I) I) ≤ cosh (r + 3 / 4) := by
      rw [hcg, hs2, show (1 : ℝ) / (2 * D)⁻¹ = 2 * D by rw [one_div, inv_inv]]
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hjj : (j : ℝ) ^ 2 ≤ D ^ 2 / 4 := by nlinarith
      have hstep := cosh_step (t := r + 1 / 4) (by linarith)
      have e : r + 1 / 4 + 1 / 2 = r + 3 / 4 := by ring
      rw [e] at hstep
      have key : ((2 * D)⁻¹ * (1 + (j : ℝ) ^ 2) + 2 * D) / 2 ≤ 21 / 16 * D := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hinv : (2 * D)⁻¹ * (1 + (j : ℝ) ^ 2) ≤ (2 * D)⁻¹ * (1 + D ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e2 : (2 * D)⁻¹ * (1 + D ^ 2 / 4) = (2 * D)⁻¹ + D / 8 := by field_simp; ring
        have hinv2 : (2 * D)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        linarith
      linarith
    have hd0 : 0 ≤ dist (g • I) I := dist_nonneg
    have hr0 : 0 ≤ r + 1 / 4 := by linarith
    have hr0' : 0 ≤ r + 3 / 4 := by linarith
    have hlow' : r + 1 / 4 ≤ dist (g • I) I := by
      have := (cosh_le_cosh).1 hlow; rwa [abs_of_nonneg hr0, abs_of_nonneg hd0] at this
    have hup' : dist (g • I) I ≤ r + 3 / 4 := by
      have := (cosh_le_cosh).1 hup; rwa [abs_of_nonneg hr0', abs_of_nonneg hd0] at this
    -- the perturbation by `u`
    have hiso : dist (g • (u • I)) (g • I) = dist (u • I) I :=
      dist_smul_of_det_pos g (by rw [hdg]; exact hc0) _ _
    have hpert := abs_dist_sub_le (g • (u • I)) (g • I) I
    rw [hiso] at hpert
    have hhI : h • I = g • (u • I) := by rw [hgu, mul_smul]
    rw [abs_le] at hpert
    refine ⟨⟨?_, ?_⟩, hdpos, ?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_pos hdpos]; exact hdet_lo
    · rw [Real.norm_eq_abs, abs_of_pos hdpos]; exact hdet_hi.le
    · rw [hhI]; linarith
    · rw [hhI]; linarith
  -- the translates are disjoint
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint T := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro h hj hk
    have hmem : (q l s k hl.ne' hs.ne')⁻¹ * h / ((q l s j hl.ne' hs.ne')⁻¹ * h) ∈ W :=
      hVW _ (hUV hk) _ (hUV hj)
    have hqq : q l s j hl.ne' hs.ne' = q l s k hl.ne' hs.ne' * nU ((j : ℝ) - k) := by
      rw [q_mul_n]; congr 1; ring
    have e : (q l s k hl.ne' hs.ne')⁻¹ * h / ((q l s j hl.ne' hs.ne')⁻¹ * h) = nU ((j : ℝ) - k) := by
      rw [hqq]; simp [div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc]
    rw [e] at hmem
    have hmem' : |((j : ℝ) - k)| < 1 := by simpa [W, nU] using hmem
    have hne : (j : ℤ) ≠ k := by exact_mod_cast hjk
    have : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      have h1 : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast h1
    linarith
  have hmeas : ∀ j ∈ Finset.range N, MeasurableSet (T j) := fun j _ =>
    (hUo.preimage (continuous_const.mul continuous_id)).measurableSet
  have hμT : ∀ j, μ (T j) = μ U := fun j => measure_preimage_mul μ _ U
  -- the count
  have hN : exp r / 4 ≤ (N : ℝ) := by
    have h1 : D / 2 < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have h2 : exp r / 2 ≤ D := by
      have : exp r ≤ exp (r + 1 / 4) := exp_le_exp.2 (by linarith)
      have := exp_pos (-(r + 1 / 4))
      rw [show D = cosh (r + 1 / 4) from rfl, cosh_eq]; linarith
    linarith
  calc ENNReal.ofReal (m / 4 * exp r) ≤ ENNReal.ofReal ((N : ℝ) * m) := by
        apply ENNReal.ofReal_le_ofReal; nlinarith
    _ = (N : ENNReal) * ENNReal.ofReal m := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ (N : ENNReal) * μ U := by gcongr
    _ = ∑ j ∈ Finset.range N, μ (T j) := by simp [hμT]
    _ = μ (⋃ j ∈ Finset.range N, T j) := (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ μ (shell a r) := measure_mono (iUnion₂_subset hTS)

end RH.SelbergQuarter

#print axioms RH.SelbergQuarter.measurableSet_shell
#print axioms RH.SelbergQuarter.haar_shell_ge
