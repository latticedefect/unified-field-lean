import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Cone

/-!
# Two equal scale factors, and the configuration space

* `Flow.equal_small`: if `bᵢ = bⱼ` the two scale factors are `o(|S|)` toward the singularity: the direction tends to the corner of the third.
* `Flow.equal_limit`: then every limit in volume time is the path `l ↦ l eₖ` along that corner.
* `foldPt_eq_iff`, `foldPt_surj`: the closed tile is the space of the directions `−b` in the big table up to a common factor and a
  relabelling of the axes.

On the proof path: together with `Flow.off_cusp` the first two say for which solutions the approach to the singularity is a billiard of
the half-plane; the last two say that the record's table is the configuration space of vacuum Bianchi IX modulo relabelling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave
open Real (exp log)
open UpperHalfPlane Filter Set
open scoped BigOperators Topology

/-! ## 1. Two equal scale factors -/

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

theorem Flow.equal_small_zero (heq : ∀ t < t₀, b 0 t = b 1 t) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ t in atBot, -(b 0 t + b 1 t) ≤ κ * -sumB b t := by
  have hv : ∀ t < t₀, v 0 t = v 1 t := fun t ht => by
    refine (h.d1 t ht 0).unique ((h.d1 t ht 1).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds ht] with r hr using heq r hr
  have hacc : ∀ t < t₀, HasDerivAt (v 2) (-(1 / 2 * exp (2 * b 2 t) ^ 2)) t := fun t ht => by
    refine (h.d2 t ht 2).congr_deriv ?_
    rw [wallForce_two, heq t ht]; ring
  -- the third velocity is positive at some time
  obtain ⟨T₁, hT₁, hc₁⟩ : ∃ T₁ < t₀, 0 < v 2 T₁ := by
    by_contra hcon
    push Not at hcon
    set T := t₀ - 1 with hT
    have hTt : T < t₀ := by linarith
    set m := 1 / 2 * exp (2 * b 2 T) ^ 2 with hm
    have hm0 : 0 < m := by positivity
    have hb2 : ∀ t ≤ T, b 2 T ≤ b 2 t := fun t ht => by
      have := mvt_le (f := b 2) (f' := v 2) (C := 0) (fun x hx => h.d1 x (hx.2.trans_lt hTt) 2)
        (fun x hx => hcon x (hx.2.trans_lt hTt)) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
      linarith
    set t := T - (|v 2 T| + 1) / m with htdef
    have htT : t ≤ T := by have : 0 ≤ (|v 2 T| + 1) / m := by positivity
                           linarith
    have h1 := mvt_le (f := v 2) (C := -m) (fun x hx => hacc x (hx.2.trans_lt hTt)) (fun x hx => by
      have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb2 x hx.2) (by norm_num : (0 : ℝ) ≤ 2))
      have := pow_le_pow_left₀ (Real.exp_pos _).le this 2
      rw [hm]; linarith) (left_mem_Icc.2 htT) (right_mem_Icc.2 htT) htT
    have h2 : m * (T - t) = |v 2 T| + 1 := by rw [htdef]; field_simp; ring
    have h3 := hcon t (htT.trans_lt hTt)
    linarith [neg_abs_le (v 2 T)]
  set c := v 2 T₁ with hc
  have hv2 : ∀ t ≤ T₁, c ≤ v 2 t := fun t ht => by
    have := mvt_le (f := v 2) (C := 0) (fun x hx => hacc x (hx.2.trans_lt hT₁))
      (fun x hx => by linarith [sq_nonneg (exp (2 * b 2 x))]) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    linarith
  have hb2 : ∀ t ≤ T₁, b 2 t ≤ b 2 T₁ - c * (T₁ - t) := fun t ht => by
    have := mvt_ge (f := b 2) (f' := v 2) (fun x hx => h.d1 x (hx.2.trans_lt hT₁) 2) (fun x hx => hv2 x hx.2)
      (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    linarith
  set M := velK b v T₁ * expan v T₁ with hM
  have hM0 : 0 < M := mul_pos (by linarith [one_le_velK b v T₁]) (h.pos T₁ hT₁)
  have hSle : ∀ t ≤ T₁, -sumB b t ≤ -sumB b T₁ + M * (T₁ - t) := fun t ht => by
    have := mvt_le (f := sumB b) (f' := expan v) (fun x hx => h.hasDerivAt_sumB (hx.2.trans_lt hT₁))
      (fun x hx => h.expan_le hx.2 le_rfl hT₁) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    linarith
  -- the sum of the two velocities tends to `0`
  set ε := c / (4 * M) with hε
  have hε0 : 0 < ε := by positivity
  set R := 2 * b 2 T₁ + 2 * ε * |sumB b T₁| with hR
  have hsmall : ∀ δ > 0, ∀ᶠ t in atBot, |v 0 t + v 1 t| ≤ δ := by
    intro δ hδ
    have hlim : Tendsto (fun t => 3 * exp (R + -(3 / 2 * c) * (T₁ - t))) atBot (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => R + -(3 / 2 * c) * (T₁ - t)) atBot atBot := by
        have h2 : Tendsto (fun t : ℝ => T₁ - t) atBot atTop := by
          simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot T₁ tendsto_neg_atBot_atTop
        exact tendsto_atBot_add_const_left _ R (h2.const_mul_atTop_of_neg (by linarith))
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 3
    filter_upwards [eventually_le_atBot T₁, h.scale_le hε0, hlim.eventually_lt_const (show 0 < 3 / 2 * c * δ by positivity)]
      with t ht hsc hl
    have ht0 := ht.trans_lt hT₁
    have hP := h.pos t ht0
    have hv2t := hv2 t ht
    have e := h.sum_sq ht0
    have hVeq : pot b t = _ := wallPot_eq fun k => b k t
    rw [hVeq, heq t ht0] at e
    have hvt := hv t ht0
    have key : (v 0 t + v 1 t) * (1 / 2 * (v 0 t + v 1 t) + 2 * v 2 t) =
        1 / 2 * exp (2 * b 2 t) ^ 2 - exp (2 * b 2 t) * (exp (2 * b 1 t) + exp (2 * b 1 t)) := by
      unfold expan at e
      rw [hvt] at e ⊢
      linear_combination -e
    have hx : ∀ i, exp (2 * b 2 t) * exp (2 * b i t) ≤ exp (R + -(3 / 2 * c) * (T₁ - t)) := fun i => by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have a1 := hb2 t ht
      have a2 := hsc i
      have a3 := mul_le_mul_of_nonneg_left (hSle t ht) hε0.le
      have a4 : ε * (M * (T₁ - t)) = c / 4 * (T₁ - t) := by rw [hε]; field_simp
      have a5 := mul_le_mul_of_nonneg_left (neg_abs_le (sumB b T₁)) hε0.le
      rw [hR]
      linarith
    have h2 := hx 2
    have h1 := hx 1
    have p1 := mul_pos (Real.exp_pos (2 * b 2 t)) (Real.exp_pos (2 * b 1 t))
    have hrhs : |(v 0 t + v 1 t) * (1 / 2 * (v 0 t + v 1 t) + 2 * v 2 t)| ≤ 3 / 2 * c * δ := by
      rw [key, abs_le]
      constructor <;> nlinarith [sq_nonneg (exp (2 * b 2 t))]
    have hfac : 3 / 2 * c ≤ 1 / 2 * (v 0 t + v 1 t) + 2 * v 2 t := by unfold expan at hP; linarith
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 / 2 * (v 0 t + v 1 t) + 2 * v 2 t)] at hrhs
    have h3 := mul_le_mul_of_nonneg_left hfac (abs_nonneg (v 0 t + v 1 t))
    by_contra hcon
    push Not at hcon
    have h4 := mul_lt_mul_of_pos_left hcon (by positivity : 0 < 3 / 2 * c)
    linarith
  -- integrate
  obtain ⟨T₂, hT₂⟩ := ((eventually_le_atBot T₁).and ((hsmall (κ * c / 8) (by positivity)).and
    (hsmall (c / 2) (by positivity)))).exists_forall_of_atBot
  have hT₂1 := (hT₂ T₂ le_rfl).1
  have hT₂0 := hT₂1.trans_lt hT₁
  filter_upwards [eventually_le_atBot T₂,
    eventually_le_atBot (T₂ - (|b 0 T₂ + b 1 T₂| + κ * |sumB b T₂|) * (8 / (3 * (κ * c))))] with t ht ht'
  have h1 := mvt_le (f := fun r => b 0 r + b 1 r) (f' := fun r => v 0 r + v 1 r)
    (fun x hx => (h.d1 x (hx.2.trans_lt hT₂0) 0).fun_add (h.d1 x (hx.2.trans_lt hT₂0) 1))
    (fun x hx => (abs_le.1 (hT₂ x hx.2).2.1).2) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have h2 := mvt_ge (f := sumB b) (f' := expan v) (C := c / 2) (fun x hx => h.hasDerivAt_sumB (hx.2.trans_lt hT₂0))
    (fun x hx => by
      have a1 := (abs_le.1 (hT₂ x hx.2).2.2).1
      have a2 := hv2 x (hx.2.trans hT₂1)
      unfold expan; linarith) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have h3 := mul_le_mul_of_nonneg_left h2 hκ.le
  have h4 : |b 0 T₂ + b 1 T₂| + κ * |sumB b T₂| ≤ 3 / 8 * (κ * c) * (T₂ - t) := by
    have h5 := mul_le_mul_of_nonneg_left (by linarith :
      (|b 0 T₂ + b 1 T₂| + κ * |sumB b T₂|) * (8 / (3 * (κ * c))) ≤ T₂ - t) (by positivity : 0 ≤ 3 / 8 * (κ * c))
    have h6 : 3 / 8 * (κ * c) * ((|b 0 T₂ + b 1 T₂| + κ * |sumB b T₂|) * (8 / (3 * (κ * c)))) =
        |b 0 T₂ + b 1 T₂| + κ * |sumB b T₂| := by field_simp
    linarith
  have h7 := neg_abs_le (b 0 T₂ + b 1 T₂)
  have h8 := mul_le_mul_of_nonneg_left (le_abs_self (sumB b T₂)) hκ.le
  beta_reduce at h1
  linarith

/-- **Two equal scale factors are small against the third.** -/
theorem Flow.equal_small {i j : Fin 3} (hij : i ≠ j) (heq : ∀ t < t₀, b i t = b j t) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ t in atBot, -(b i t + b j t) ≤ κ * -sumB b t := by
  have hperm : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by decide
  obtain ⟨σ, s0, s1⟩ := hperm i j hij
  have h1 := (h.relabel σ).equal_small_zero (by simpa only [s0, s1] using heq) hκ
  simpa only [s0, s1, sumB_relabel] using h1

/-- **With two equal scale factors every limit runs along the corner of the third.** -/
theorem Flow.equal_limit {i j : Fin 3} (hij : i ≠ j) (heq : ∀ t < t₀, b i t = b j t) {ℓ : ℕ → ℝ}
    (hℓ : Tendsto ℓ atTop atTop) {X : Fin 3 → ℝ → ℝ}
    (hX : ∀ i, ∀ l, 0 < l → Tendsto (fun n => blow b t₀ (ℓ n) i l) atTop (𝓝 (X i l))) {l : ℝ} (hl : 0 < l) :
    X i l = 0 ∧ X j l = 0 ∧ ∀ k, k ≠ i → k ≠ j → X k l = l := by
  have pi := h.limit_nonneg hℓ hX hl i
  have pj := h.limit_nonneg hℓ hX hl j
  have key : ∀ κ > 0, X i l + X j l ≤ κ * l := fun κ hκ => by
    refine le_of_tendsto ((hX i l hl).add (hX j l hl)) ?_
    have h1 : Tendsto (fun n => volTime b t₀ (ℓ n * l)) atTop atBot := h.volTime_tendsto.comp (hℓ.atTop_mul_const hl)
    filter_upwards [h.eventually_vol hℓ (t₁ := t₀ - 1) hl, h1.eventually (h.equal_small hij heq hκ)] with n hn h2
    rw [(h.volTime_spec (sub_one_lt t₀) hn.2).2] at h2
    rw [blow, blow, ← add_div, div_le_iff₀ hn.1]
    linarith
  have h0 : X i l + X j l ≤ 0 := by
    by_contra hc
    push Not at hc
    have := key ((X i l + X j l) / (2 * l)) (by positivity)
    have e : (X i l + X j l) / (2 * l) * l = (X i l + X j l) / 2 := by field_simp
    linarith
  have hi : X i l = 0 := by linarith
  have hj : X j l = 0 := by linarith
  refine ⟨hi, hj, fun k hki hkj => ?_⟩
  have hv := h.limit_volume hℓ hX hl
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hki hkj hi hj ⊢ <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hki
      | exact absurd rfl hkj
      | linarith

end

/-! ## 2. The configuration space -/

theorem sOf_smul {c : ℝ} (hc : 0 < c) (x : Coord 3) : sOf (fun i => c * x i) = c * sOf x := by
  rw [sOf, sOf, show c * x 0 * (c * x 1) + c * x 1 * (c * x 2) + c * x 2 * (c * x 0) =
    c ^ 2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]

/-- The point of the half-plane does not depend on the unit of length. -/
theorem planePt_smul {c : ℝ} (hc : 0 < c) (x : Coord 3) : planePt (fun i => c * x i) = planePt x := by
  have hy : yOf (fun i => c * x i) = yOf x := by
    rw [yOf, yOf, sOf_smul hc, ← mul_add, mul_div_mul_left _ _ hc.ne']
  have hx : xOf (fun i => c * x i) = xOf x := by
    show c * x 0 / (c * x 0 + c * x 1) = x 0 / (x 0 + x 1)
    rw [← mul_add, mul_div_mul_left _ _ hc.ne']
  unfold planePt
  simp only [hy, hx]

theorem sorted_perm (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    (fun i => x (σ (Tuple.sort (fun k => x (σ k)) i))) = fun i => x (Tuple.sort x i) :=
  Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := σ)

theorem sorted_smul {c : ℝ} (hc : 0 < c) (x : Fin 3 → ℝ) :
    (fun i => c * x (Tuple.sort (fun k => c * x k) i)) = fun i => c * x (Tuple.sort x i) := by
  have h : Monotone ((fun k => c * x k) ∘ Tuple.sort x) := fun i j hij =>
    mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hij) hc.le
  exact (Tuple.comp_sort_eq_comp_iff_monotone.2 h).symm

theorem dewitt_smul (c : ℝ) (x : Fin 3 → ℝ) : dewitt (fun i => c * x i) = c ^ 2 * dewitt x := by
  rw [dewitt_eq, dewitt_eq]; ring

/-- **The points of the tile are the directions of the scale factors up to relabelling**: two sets of scale factors `≥ 0` inside the cone
have the same point in the tile exactly when one is a multiple of a permutation of the other. -/
theorem foldPt_eq_iff {x x' : Coord 3} (hx : ∀ i, 0 ≤ x i) (hin : dewitt x < 0) (hx' : ∀ i, 0 ≤ x' i) (hin' : dewitt x' < 0) :
    foldPt x = foldPt x' ↔ ∃ (σ : Equiv.Perm (Fin 3)) (c : ℝ), 0 < c ∧ ∀ i, x' i = c * x (σ i) := by
  have key : ∀ {x : Coord 3}, (∀ i, 0 ≤ x i) → dewitt x < 0 → (fun i => x (Tuple.sort x i)) ∈ nappe := fun hx hin =>
    mem_nappe_of_nonneg (fun i => hx _) (by rw [dewitt_relabel]; exact hin)
  constructor
  · intro e
    have n1 := key hx hin
    have n2 := key hx' hin'
    have b1 := betaOf_planePt n1
    have b2 := betaOf_planePt n2
    have e' : planePt (fun i => x (Tuple.sort x i)) = planePt fun i => x' (Tuple.sort x' i) := e
    rw [← e'] at b2
    set s := sOf fun i => x (Tuple.sort x i)
    set s' := sOf fun i => x' (Tuple.sort x' i)
    have hs : 0 < s := sOf_pos n1
    have hs' : 0 < s' := sOf_pos n2
    refine ⟨(Tuple.sort x').symm.trans (Tuple.sort x), s' / s, by positivity, fun i => ?_⟩
    have c1 := congrFun b1 ((Tuple.sort x').symm i)
    have c2 := congrFun b2 ((Tuple.sort x').symm i)
    rw [betaOf_smul] at c1 c2
    simp only [Equiv.apply_symm_apply] at c2
    show x' i = s' / s * x (Tuple.sort x ((Tuple.sort x').symm i))
    rw [← c1, ← c2]
    field_simp
  · rintro ⟨σ, c, hc, h⟩
    have e : x' = fun i => c * x (σ i) := funext h
    have h1 := sorted_smul hc fun k => x (σ k)
    have h2 := sorted_perm x σ
    have h3 : (fun i => x' (Tuple.sort x' i)) = fun i => c * x (Tuple.sort x i) := by
      rw [e]
      refine h1.trans ?_
      funext i
      exact congrArg (c * ·) (congrFun h2 i)
    show planePt _ = planePt _
    rw [h3, planePt_smul hc]

/-- Every point of the closed tile occurs. -/
theorem foldPt_surj {z : ℍ} (hz : z ∈ closedTile) :
    (∀ i, 0 ≤ betaOf 1 z i) ∧ dewitt (betaOf 1 z) < 0 ∧ foldPt (betaOf 1 z) = z := by
  obtain ⟨h0, h1, h2⟩ := hz
  have hy := z.im_pos
  have hc : 0 < 1 / z.im := by positivity
  have e0 : betaOf 1 z 0 = 1 / z.im * z.re := by show 1 * z.re / z.im = _; ring
  have e1 : betaOf 1 z 1 = 1 / z.im * (1 - z.re) := by show 1 * (1 - z.re) / z.im = _; ring
  have e2 : betaOf 1 z 2 = 1 / z.im * (z.re ^ 2 + z.im ^ 2 - z.re) := by
    show 1 * (z.re * (z.re - 1) + z.im ^ 2) / z.im = _; ring
  have p0 : 0 ≤ betaOf 1 z 0 := by rw [e0]; exact mul_nonneg hc.le h0
  have p01 : betaOf 1 z 0 ≤ betaOf 1 z 1 := by rw [e0, e1]; exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have p12 : betaOf 1 z 1 ≤ betaOf 1 z 2 := by rw [e1, e2]; exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  refine ⟨fun i => ?_, (betaVec_mem one_pos hy).1, ?_⟩
  · fin_cases i
    · exact p0
    · exact p0.trans p01
    · exact (p0.trans p01).trans p12
  · have hm : Monotone (betaOf 1 z ∘ (1 : Equiv.Perm (Fin 3))) := by
      intro i j hij
      show betaOf 1 z i ≤ betaOf 1 z j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
        first
        | exact le_rfl
        | exact p01
        | exact p12
        | exact p01.trans p12
        | exact absurd hij (by decide)
    have e : (fun i => betaOf 1 z (Tuple.sort (betaOf 1 z) i)) = betaOf 1 z :=
      (Tuple.comp_sort_eq_comp_iff_monotone.2 hm).symm
    rw [foldPt, e, planePt_betaOf one_pos]

end RH.GravityLaw.BianchiNine
