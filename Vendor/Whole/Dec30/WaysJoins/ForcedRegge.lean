import Vendor.Whole.Dec30.WaysJoins.Forced

/-!
# Regge's rule among those that the units keep; the number is the rule's; the circle

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics", "the split is frobius around the circle".

* `along_units`: `i` and `j` keep each of the three crosses, `ω` turns them round, from the left the one way and from the right the other. **`regge_meets`**: Regge's condition, `σ₀σ₁ + σ₁σ₂ + σ₂σ₀ = 0`, is one of those of `Forced.lean`, with `c = ¾`.
* **`family_number`**: the number is not given by the symmetry. Add `l (σ₀² + σ₁² + σ₂²)` to Regge's condition; it is still such a condition, and `s² = (1 − 2l)/(1 + l) · (split3 n)²`. For `l = ½` the condition is `½ (σ₀ + σ₁ + σ₂)²` and nothing parts; for `l > ½` the right side is negative.
* **`one_direction`**: waves along one axis give the only size that the splitting can have in every other direction. For Regge's rule the axis is `cosh ω = 2 − cos q` (`axis_two`), and that gives `1/12`.
* `circle`, **`split_circle`**: what is left of the three crosses, `δ₀, δ₁, δ₂` with the sum 0, is one complex number `z = δ₀ + ω δ₁ + ω² δ₂`, and the splitting is a third of its size. The unit `ω` carries `z` a third of the way round, and Frobenius at 2 reflects it (`turns_are`: the turns of space by `ω` and by `π = i + j`; the second is `frobTurn` of `FrobeniusWays.lean`, on directions). Neither changes the splitting.

**What it teaches.** This is Tom's picture at the prime 2: the splitting is the radius of a circle. The unit `ω` goes round it by a third, Frobenius `π = i + j` reflects it, and both turn the direction of the wave as well. The other circle, on which Frobenius at an odd prime is a point and the splitting is its shadow on the axis, is that of `RungForm.lean`: there the radius is fixed and the angle makes the splitting.

**Triviality check.** `family_number` is a computation with the three `δ`, and `regge_meets` is `family_meets` at 0. `one_direction` is `forced_waves` used twice. `split_circle` is the discrete Fourier transform on three points; that the turns leave `split3` alone is plain from its formula, which is symmetric in the `nᵢ²`. New in it is what the turns do to `z`.
**Not shown.** That the conditions of the family with `l ≠ 0` belong to a rule for the lengths.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Filter Topology Asymptotics
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Regge's condition -/

/-- Regge's condition for a wave: `σ₀σ₁ + σ₁σ₂ + σ₂σ₀` in the three crosses (`wave_iff`). -/
def reggeCond (K : Fin 4 → ℂ) : ℂ := along K 0 * along K 1 + along K 1 * along K 2 + along K 2 * along K 0

theorem along_analytic (k : Fin 3) : AnalyticAt ℂ (fun K => along K k) 0 := by
  have c : ∀ i : Fin 4, AnalyticAt ℂ (fun K : Fin 4 → ℂ => Complex.cos (K i)) 0 := fun i => by
    have p : AnalyticAt ℂ (fun K : Fin 4 → ℂ => K i) 0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt 0
    exact AnalyticAt.comp (g := Complex.cos) (f := fun K : Fin 4 → ℂ => K i) (Complex.differentiable_cos.analyticAt _) p
  fin_cases k
  · simp only [Fin.zero_eta, fun K => (along_cos K).1]; exact (analyticAt_const.sub ((c 0).mul (c 1))).sub ((c 2).mul (c 3))
  · simp only [Fin.mk_one, fun K => (along_cos K).2.1]; exact (analyticAt_const.sub ((c 0).mul (c 2))).sub ((c 1).mul (c 3))
  · simp only [Fin.reduceFinMk, fun K => (along_cos K).2.2]; exact (analyticAt_const.sub ((c 0).mul (c 3))).sub ((c 1).mul (c 2))

/-- **What the units do with the three crosses**: `i` and `j` keep each of them, `ω` turns them round, from the left the one way and from the right the other. -/
theorem along_units (K : Fin 4 → ℂ) : (∀ k, along (leftI K) k = along K k ∧ along (leftJ K) k = along K k ∧ along (rightI K) k = along K k ∧ along (rightJ K) k = along K k) ∧
    (∀ k, along (leftW K) k = along K (k + 1)) ∧ ∀ k, along (rightW K) k = along K (k + 2) := by
  obtain ⟨a0, a1, a2⟩ := along_cos K
  have pr : ∀ u v a b : ℂ, u + v = a → u - v = b → Complex.cos u * Complex.cos v = (Complex.cos a + Complex.cos b) / 2 := fun u v a b h1 h2 => by
    rw [← h1, ← h2, Complex.cos_add, Complex.cos_sub]; ring
  have ad := Complex.cos_add; have sb := Complex.cos_sub; have ng := Complex.cos_neg; have sn := Complex.sin_neg
  refine ⟨fun k => ⟨?_, ?_, ?_, ?_⟩, fun k => ?_, fun k => ?_⟩
  · obtain ⟨b0, b1, b2⟩ := along_cos (leftI K)
    fin_cases k
    · show along (leftI K) 0 = along K 0; rw [b0, a0]; simp only [leftI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
    · show along (leftI K) 1 = along K 1; rw [b1, a1]; simp only [leftI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
    · show along (leftI K) 2 = along K 2; rw [b2, a2]; simp only [leftI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
  · obtain ⟨b0, b1, b2⟩ := along_cos (leftJ K)
    fin_cases k
    · show along (leftJ K) 0 = along K 0; rw [b0, a0]; simp only [leftJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
    · show along (leftJ K) 1 = along K 1; rw [b1, a1]; simp only [leftJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
    · show along (leftJ K) 2 = along K 2; rw [b2, a2]; simp only [leftJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
  · obtain ⟨b0, b1, b2⟩ := along_cos (rightI K)
    fin_cases k
    · show along (rightI K) 0 = along K 0; rw [b0, a0]; simp only [rightI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
    · show along (rightI K) 1 = along K 1; rw [b1, a1]; simp only [rightI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
    · show along (rightI K) 2 = along K 2; rw [b2, a2]; simp only [rightI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
  · obtain ⟨b0, b1, b2⟩ := along_cos (rightJ K)
    fin_cases k
    · show along (rightJ K) 0 = along K 0; rw [b0, a0]; simp only [rightJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
    · show along (rightJ K) 1 = along K 1; rw [b1, a1]; simp only [rightJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
    · show along (rightJ K) 2 = along K 2; rw [b2, a2]; simp only [rightJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.cos_neg]; ring
  · obtain ⟨b0, b1, b2⟩ := along_cos (leftW K)
    simp only [leftW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at b0 b1 b2
    rw [pr ((K 0 - K 1 - K 2 - K 3) / 2) ((K 0 + K 1 - K 2 + K 3) / 2) (K 0 - K 2) (-K 1 - K 3) (by ring) (by ring), pr ((K 0 + K 1 + K 2 - K 3) / 2) ((K 0 - K 1 + K 2 + K 3) / 2) (K 0 + K 2) (K 1 - K 3) (by ring) (by ring)] at b0
    rw [pr ((K 0 - K 1 - K 2 - K 3) / 2) ((K 0 + K 1 + K 2 - K 3) / 2) (K 0 - K 3) (-K 1 - K 2) (by ring) (by ring), pr ((K 0 + K 1 - K 2 + K 3) / 2) ((K 0 - K 1 + K 2 + K 3) / 2) (K 0 + K 3) (K 1 - K 2) (by ring) (by ring)] at b1
    rw [pr ((K 0 - K 1 - K 2 - K 3) / 2) ((K 0 - K 1 + K 2 + K 3) / 2) (K 0 - K 1) (-K 2 - K 3) (by ring) (by ring), pr ((K 0 + K 1 - K 2 + K 3) / 2) ((K 0 + K 1 + K 2 - K 3) / 2) (K 0 + K 1) (-K 2 + K 3) (by ring) (by ring)] at b2
    simp only [ad, sb, ng, sn] at b0 b1 b2
    fin_cases k
    · show along (leftW K) 0 = along K 1; rw [leftW, b0, a1]; ring
    · show along (leftW K) 1 = along K 2; rw [leftW, b1, a2]; ring
    · show along (leftW K) 2 = along K 0; rw [leftW, b2, a0]; ring
  · obtain ⟨b0, b1, b2⟩ := along_cos (rightW K)
    simp only [rightW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at b0 b1 b2
    rw [pr ((K 0 - K 1 - K 2 - K 3) / 2) ((K 0 + K 1 + K 2 - K 3) / 2) (K 0 - K 3) (-K 1 - K 2) (by ring) (by ring), pr ((K 0 - K 1 + K 2 + K 3) / 2) ((K 0 + K 1 - K 2 + K 3) / 2) (K 0 + K 3) (-K 1 + K 2) (by ring) (by ring)] at b0
    rw [pr ((K 0 - K 1 - K 2 - K 3) / 2) ((K 0 - K 1 + K 2 + K 3) / 2) (K 0 - K 1) (-K 2 - K 3) (by ring) (by ring), pr ((K 0 + K 1 + K 2 - K 3) / 2) ((K 0 + K 1 - K 2 + K 3) / 2) (K 0 + K 1) (K 2 - K 3) (by ring) (by ring)] at b1
    rw [pr ((K 0 - K 1 - K 2 - K 3) / 2) ((K 0 + K 1 - K 2 + K 3) / 2) (K 0 - K 2) (-K 1 - K 3) (by ring) (by ring), pr ((K 0 + K 1 + K 2 - K 3) / 2) ((K 0 - K 1 + K 2 + K 3) / 2) (K 0 + K 2) (K 1 - K 3) (by ring) (by ring)] at b2
    simp only [ad, sb, ng, sn] at b0 b1 b2
    fin_cases k
    · show along (rightW K) 0 = along K 2; rw [rightW, b0, a2]; ring
    · show along (rightW K) 1 = along K 0; rw [rightW, b1, a0]; ring
    · show along (rightW K) 2 = along K 1; rw [rightW, b2, a1]; ring

/-- A function of the three crosses that is the same when they are turned round is kept by the units. -/
theorem crosses_kept {F : ℂ → ℂ → ℂ → ℂ} (h : ∀ x y z, F y z x = F x y z) : Kept fun K => F (along K 0) (along K 1) (along K 2) := fun g hg K => by
  obtain ⟨a, l, r⟩ := along_units K
  simp only [units6, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [(a _).1]
  · simp only [(a _).2.1]
  · show F (along (leftW K) 0) (along (leftW K) 1) (along (leftW K) 2) = _
    rw [l, l, l]; exact h _ _ _
  · simp only [(a _).2.2.1]
  · simp only [(a _).2.2.2]
  · show F (along (rightW K) 0) (along (rightW K) 1) (along (rightW K) 2) = _
    rw [r, r, r]; exact (h _ _ _).trans (h _ _ _)

/-- What a cross measures for long waves: half the square, up to the fourth order. -/
theorem along_near (K : Fin 4 → ℂ) (k : Fin 3) : (fun t : ℂ => along (t • K) k - t ^ 2 * (∑ i, K i ^ 2) / 2) =O[𝓝 0] fun t => t ^ 4 := by
  have r : ∀ x : ℂ, (fun t : ℂ => Complex.cos (t * x) - (1 - (t * x) ^ 2 / 2)) =O[𝓝 0] fun t => t ^ 4 := fun x => by
    have l : Tendsto (fun t : ℂ => ‖t * x‖) (𝓝 0) (𝓝 0) := by
      have c : Continuous fun t : ℂ => ‖t * x‖ := by fun_prop
      simpa using c.tendsto 0
    refine IsBigO.of_bound (‖x‖ ^ 4 * (5 / 96)) ?_
    filter_upwards [l.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
    refine (Complex.cos_bound ht).trans (le_of_eq ?_)
    rw [norm_mul, norm_pow]; ring
  have b : ∀ x : ℂ, (fun t : ℂ => Complex.cos (t * x)) =O[𝓝 0] fun _ => (1 : ℂ) := fun x => by
    have c : Continuous fun t : ℂ => Complex.cos (t * x) := by fun_prop
    exact (c.tendsto 0).isBigO_one ℂ
  have b' : ∀ x : ℂ, (fun t : ℂ => 1 - (t * x) ^ 2 / 2) =O[𝓝 0] fun _ => (1 : ℂ) := fun x => by
    have c : Continuous fun t : ℂ => 1 - (t * x) ^ 2 / 2 := by fun_prop
    exact (c.tendsto 0).isBigO_one ℂ
  have two : ∀ x y : ℂ, (fun t : ℂ => Complex.cos (t * x) * Complex.cos (t * y) - (1 - (t * x) ^ 2 / 2 - (t * y) ^ 2 / 2)) =O[𝓝 0] fun t => t ^ 4 := fun x y => by
    have a1 := (r x).mul (b y); have a2 := (b' x).mul (r y)
    simp only [mul_one, one_mul] at a1 a2
    have a3 : (fun t : ℂ => x ^ 2 * y ^ 2 / 4 * t ^ 4) =O[𝓝 0] fun t => t ^ 4 := (isBigO_refl _ _).const_mul_left _
    refine ((a1.add a2).add a3).congr_left fun t => ?_
    ring
  have go : ∀ x y z w : ℂ, x ^ 2 + y ^ 2 + (z ^ 2 + w ^ 2) = ∑ i, K i ^ 2 → (fun t : ℂ => 2 - Complex.cos (t * x) * Complex.cos (t * y) - Complex.cos (t * z) * Complex.cos (t * w) - t ^ 2 * (∑ i, K i ^ 2) / 2) =O[𝓝 0] fun t => t ^ 4 := fun x y z w e => by
    refine ((two x y).add (two z w)).neg_left.congr_left fun t => ?_
    rw [← e]; ring
  have s := Fin.sum_univ_four fun i => K i ^ 2
  fin_cases k
  · simp only [Fin.zero_eta, fun t : ℂ => (along_cos (t • K)).1, Pi.smul_apply, smul_eq_mul]; exact go _ _ _ _ (by rw [s]; ring)
  · simp only [Fin.mk_one, fun t : ℂ => (along_cos (t • K)).2.1, Pi.smul_apply, smul_eq_mul]; exact go _ _ _ _ (by rw [s]; ring)
  · simp only [Fin.reduceFinMk, fun t : ℂ => (along_cos (t • K)).2.2, Pi.smul_apply, smul_eq_mul]; exact go _ _ _ _ (by rw [s]; ring)

theorem pow_big {m n : ℕ} (h : m ≤ n) : (fun t : ℂ => t ^ n) =O[𝓝 0] fun t => t ^ m := IsBigO.of_bound 1 (by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t ht
  have : ‖t‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 ht).le
  rw [norm_pow, norm_pow, one_mul]; exact pow_le_pow_of_le_one (norm_nonneg _) this h)

/-- Regge's condition, with a number `l` of the sum of the squares added: for `l = 0` it is Regge's. -/
def family (l : ℂ) (K : Fin 4 → ℂ) : ℂ := reggeCond K + l * (along K 0 ^ 2 + along K 1 ^ 2 + along K 2 ^ 2)

/-- **Regge's condition is one of those that `forced` speaks of**, and so is every one of this family. -/
theorem family_meets (l : ℂ) : AnalyticAt ℂ (family l) 0 ∧ Kept (family l) ∧ TwoAtLight (family l) (3 / 4 * (1 + l)) ∧ TogetherFirst (family l) := by
  have an := along_analytic
  refine ⟨?_, ?_, fun K => ?_, fun K hK => ?_⟩
  · exact ((((an 0).mul (an 1)).add ((an 1).mul (an 2))).add ((an 2).mul (an 0))).add (analyticAt_const.mul ((((an 0).pow 2).add ((an 1).pow 2)).add ((an 2).pow 2)))
  · exact crosses_kept (F := fun x y z => x * y + y * z + z * x + l * (x ^ 2 + y ^ 2 + z ^ 2)) fun x y z => by ring
  · set T := ∑ i, K i ^ 2 with hT
    have r := along_near K
    have sq : (fun t : ℂ => t ^ 2 * T / 2) =O[𝓝 0] fun t => t ^ 2 := by
      refine ((isBigO_refl (fun t : ℂ => t ^ 2) (𝓝 0)).const_mul_left (T / 2)).congr_left fun t => by ring
    have p : ∀ i j, (fun t : ℂ => along (t • K) i * along (t • K) j - (t ^ 2 * T / 2) ^ 2) =O[𝓝 0] fun t => t ^ 5 := fun i j => by
      have a1 : (fun t : ℂ => (along (t • K) i - t ^ 2 * T / 2) * (along (t • K) j - t ^ 2 * T / 2)) =O[𝓝 0] fun t => t ^ 5 :=
        (((r i).mul (r j)).congr_right fun t => (pow_add t 4 4).symm).trans (pow_big (by norm_num))
      have a2 : (fun t : ℂ => t ^ 2 * T / 2 * ((along (t • K) i - t ^ 2 * T / 2) + (along (t • K) j - t ^ 2 * T / 2))) =O[𝓝 0] fun t => t ^ 5 :=
        ((sq.mul ((r i).add (r j))).congr_right fun t => (pow_add t 2 4).symm).trans (pow_big (by norm_num))
      exact (a1.add a2).congr_left fun t => by ring
    refine ((((p 0 1).add (p 1 2)).add (p 2 0)).add ((((p 0 0).add (p 1 1)).add (p 2 2)).const_mul_left l)).congr_left fun t => ?_
    simp only [family, reggeCond]; ring
  · have r : ∀ k, (fun t : ℂ => along (t • K) k) =O[𝓝 0] fun t => t ^ 4 := fun k => (along_near K k).congr_left fun t => by rw [hK]; ring
    have p : ∀ i j, (fun t : ℂ => along (t • K) i * along (t • K) j) =O[𝓝 0] fun t => t ^ 7 := fun i j =>
      (((r i).mul (r j)).congr_right fun t => (pow_add t 4 4).symm).trans (pow_big (by norm_num))
    refine ((((p 0 1).add (p 1 2)).add (p 2 0)).add ((((p 0 0).add (p 1 1)).add (p 2 2)).const_mul_left l)).congr_left fun t => ?_
    simp only [family, reggeCond]; ring

theorem regge_meets : AnalyticAt ℂ reggeCond 0 ∧ Kept reggeCond ∧ TwoAtLight reggeCond (3 / 4) ∧ TogetherFirst reggeCond := by
  have h := family_meets 0
  have e : family 0 = reggeCond := by funext K; simp [family]
  rw [e, add_zero, mul_one] at h; exact h

/-! ## 2. The number is the rule's -/

/-- **The number is not given by the symmetry.** For every condition of the family the limit is `3 (1 + l) s² − 3 (1 − 2 l) (split3 n)²`. For Regge's, `l = 0`, the splitting is `split3 n`; for `l = ½` there is none. -/
theorem family_number (l : ℝ) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {s : ℝ → ℝ} {s0 : ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 s0)) :
    Tendsto (fun q : ℝ => family l (inTime (q * (1 + s q * q ^ 2)) (ray q n)) / (q : ℂ) ^ 8) (𝓝[>] 0) (𝓝 (((3 * (1 + l) * s0 ^ 2 - 3 * (1 - 2 * l) * split3 n ^ 2 : ℝ)) : ℂ)) := by
  obtain ⟨C, C0, B⟩ := disp_near hn (S := |s0| + 1) (by positivity)
  have q0 : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have a : ∀ i, Tendsto (fun q => cro (q * (1 + s q * q ^ 2)) (ray q n) i / q ^ 4) (𝓝[>] 0) (𝓝 (-(s0 + lean3 n i))) := fun i => by
    have g : Tendsto (fun q : ℝ => C * q ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using (q0.pow 2).const_mul C
    have z : Tendsto (fun q => cro (q * (1 + s q * q ^ 2)) (ray q n) i / q ^ 4 + (s q + lean3 n i)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ g
      have e1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), |s q| < |s0| + 1 := hs.abs.eventually (Iio_mem_nhds (by linarith))
      have e2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), (|s0| + 1) * q ^ 2 < 1 := by
        have := (q0.pow 2).const_mul (|s0| + 1); simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this; exact this.eventually (Iio_mem_nhds one_pos)
      have e3 : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < 1 / 2 := q0.eventually (Iio_mem_nhds (by norm_num))
      filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with q h1 h2 h3 hq
      exact (B q (s q) hq h1.le h2.le (by linarith)).1 i
    have := z.sub (hs.add_const (lean3 n i)); simp only [zero_sub, add_sub_cancel_right] at this; exact this
  have t := (((a 0).mul (a 1)).add ((a 1).mul (a 2))).add ((a 2).mul (a 0)) |>.add (((((a 0).pow 2).add ((a 1).pow 2)).add ((a 2).pow 2)).const_mul l)
  have v : -(s0 + lean3 n 0) * -(s0 + lean3 n 1) + -(s0 + lean3 n 1) * -(s0 + lean3 n 2) + -(s0 + lean3 n 2) * -(s0 + lean3 n 0) + l * ((-(s0 + lean3 n 0)) ^ 2 + (-(s0 + lean3 n 1)) ^ 2 + (-(s0 + lean3 n 2)) ^ 2) = 3 * (1 + l) * s0 ^ 2 - 3 * (1 - 2 * l) * split3 n ^ 2 := by
    have h1 := lean_sum hn; have h2 := split_sq hn
    rw [h2]; linear_combination (2 * s0 + (lean3 n 0 + lean3 n 1 + lean3 n 2) / 2 + 2 * l * s0) * h1
  rw [v] at t
  refine ((Complex.continuous_ofReal.tendsto _).comp t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq : (q : ℂ) ≠ 0 := by have : 0 < q := hq; exact_mod_cast this.ne'
  simp only [Function.comp, family, reggeCond, along_inTime]; push_cast; field_simp

/-- **One direction gives all.** Take a condition as in `forced`. If along an axis of space there are waves at `1 + s q²` with `s` going to `s₁`, then in every direction `n` waves can only have `s0² = (12 s₁ split3 n)²`. For Regge's rule the axis is `cosh ω = 2 − cos q` (`axis_two`), `s₁ = −1/12`. -/
theorem one_direction {P : (Fin 4 → ℂ) → ℂ} (hA : AnalyticAt ℂ P 0) (hP : Kept P) {c : ℂ} (c0 : c ≠ 0) (hc : TwoAtLight P c) (hf : TogetherFirst P)
    {s : ℝ → ℝ} {s1 : ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 s1)) (z : ∀ᶠ q in 𝓝[>] (0 : ℝ), P (inTime (q * (1 + s q * q ^ 2)) (ray q ![1, 0, 0])) = 0)
    {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {u : ℝ → ℝ} {s0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 s0)) (w : ∀ᶠ q in 𝓝[>] (0 : ℝ), P (inTime (q * (1 + u q * q ^ 2)) (ray q n)) = 0) :
    s0 ^ 2 = (12 * s1 * split3 n) ^ 2 := by
  obtain ⟨m, hm⟩ := forced_waves hA hP c0 hc hf
  have a := hm ![1, 0, 0] (by simp) s s1 hs z
  have b := hm n hn u s0 hu w
  rw [(split_values (r := √(1 / 2)) (t := √(1 / 3)) (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))).1] at a
  have : (s0 : ℂ) ^ 2 = (12 * s1 * split3 n) ^ 2 := by rw [b]; push_cast at a ⊢; linear_combination -144 * (split3 n : ℂ) ^ 2 * a
  exact_mod_cast this

/-! ## 3. The splitting is the radius of a circle; the unit goes round it, and Frobenius reflects it -/

/-- A cube root of 1. -/
def cubeRoot : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem cubeRoot_facts : cubeRoot ^ 2 = starRingEnd ℂ cubeRoot ∧ cubeRoot ^ 3 = 1 ∧ 1 + cubeRoot + cubeRoot ^ 2 = 0 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have a : cubeRoot ^ 2 = starRingEnd ℂ cubeRoot := by
    apply Complex.ext <;> simp only [cubeRoot, sq, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> nlinarith
  have b : 1 + cubeRoot + cubeRoot ^ 2 = 0 := by
    rw [a]; apply Complex.ext <;> simp only [cubeRoot, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im] <;> ring
  exact ⟨a, by linear_combination (cubeRoot - 1) * b, b⟩

/-- **What is left of the three crosses as one complex number**, for a wave of light in the direction `n`. -/
def circle (n : Fin 3 → ℝ) : ℂ := lean3 n 0 + cubeRoot * lean3 n 1 + cubeRoot ^ 2 * lean3 n 2

/-- Turning the three axes of space round, and Frobenius at 2, the turn by `π = i + j`: it exchanges two axes and turns the third over. -/
def turnRound (n : Fin 3 → ℝ) : Fin 3 → ℝ := ![n 2, n 0, n 1]
def frobAxes (n : Fin 3 → ℝ) : Fin 3 → ℝ := ![n 1, n 0, -n 2]

/-- These are the turns by the units and by Frobenius: `K' ω = ω K` for the first and `K' π = π K` for the second. -/
theorem turns_are (ω : ℝ) (n : Fin 3 → ℝ) : rightW (inTime ω (turnRound n)) = leftW (inTime ω n) ∧ rightI (inTime ω (frobAxes n)) + rightJ (inTime ω (frobAxes n)) = leftI (inTime ω n) + leftJ (inTime ω n) := by
  constructor
  · funext i; fin_cases i <;> simp [rightW, leftW, inTime, turnRound] <;> ring
  · funext i; fin_cases i <;> simp [rightI, rightJ, leftI, leftJ, inTime, frobAxes] <;> ring

theorem circle_norm {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : ‖circle n‖ = 3 * split3 n := by
  obtain ⟨a, b, c⟩ := cubeRoot_facts
  have h1 : (lean3 n 0 : ℂ) + lean3 n 1 + lean3 n 2 = 0 := by exact_mod_cast lean_sum hn
  have h2 : (split3 n : ℂ) ^ 2 = ((lean3 n 0 : ℂ) ^ 2 + (lean3 n 1 : ℂ) ^ 2 + (lean3 n 2 : ℂ) ^ 2) / 6 := by exact_mod_cast split_sq hn
  have cc : starRingEnd ℂ (circle n) = lean3 n 0 + cubeRoot ^ 2 * lean3 n 1 + cubeRoot * lean3 n 2 := by
    simp only [circle, map_add, map_mul, map_pow, Complex.conj_ofReal, ← a]; linear_combination cubeRoot * (lean3 n 2 : ℂ) * b
  have sq : ‖circle n‖ ^ 2 = (3 * split3 n) ^ 2 := by
    have : ((‖circle n‖ ^ 2 : ℝ) : ℂ) = (((3 * split3 n) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, cc, circle]; push_cast; rw [mul_pow, h2]
      set x := (lean3 n 0 : ℂ); set y := (lean3 n 1 : ℂ); set z := (lean3 n 2 : ℂ); set o := cubeRoot
      have e : (x + o * y + o ^ 2 * z) * (x + o ^ 2 * y + o * z) = x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x := by linear_combination (y ^ 2 + z ^ 2 + o * y * z) * b + (x * y + x * z + y * z) * c
      rw [e]; linear_combination -(x + y + z) / 2 * h1
    exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (by have := split_nonneg n; linarith) two_ne_zero).1 sq

/-- **The splitting is the radius of a circle; the unit `ω` goes round it, and Frobenius at 2 reflects it.** The number `z = circle n` has `|z| = 3 split3 n`. When the direction of the wave is turned by `ω`, `z` goes a third of the way round; when it is turned by `π = i + j`, `z` is reflected. Neither changes the splitting. -/
theorem split_circle {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : ‖circle n‖ = 3 * split3 n ∧ circle (turnRound n) = cubeRoot * circle n ∧ circle (frobAxes n) = cubeRoot * starRingEnd ℂ (circle n) ∧
    split3 (turnRound n) = split3 n ∧ split3 (frobAxes n) = split3 n := by
  obtain ⟨a, b, c⟩ := cubeRoot_facts
  have tn : turnRound n 0 ^ 2 + turnRound n 1 ^ 2 + turnRound n 2 ^ 2 = 1 := by show n 2 ^ 2 + n 0 ^ 2 + n 1 ^ 2 = 1; linarith
  have fn : frobAxes n 0 ^ 2 + frobAxes n 1 ^ 2 + frobAxes n 2 ^ 2 = 1 := by show n 1 ^ 2 + n 0 ^ 2 + (-n 2) ^ 2 = 1; linarith [neg_sq (n 2)]
  have t0 : lean3 (turnRound n) 0 = lean3 n 2 := by show quart 1 (n 2) (n 0) (n 1) = quart 1 (n 2) (n 0) (n 1); rfl
  have t1 : lean3 (turnRound n) 1 = lean3 n 0 := by show quart 1 (n 0) (n 2) (n 1) = quart 1 (n 0) (n 1) (n 2); simp only [quart]; ring
  have t2 : lean3 (turnRound n) 2 = lean3 n 1 := by show quart 1 (n 1) (n 2) (n 0) = quart 1 (n 1) (n 0) (n 2); simp only [quart]; ring
  have f0 : lean3 (frobAxes n) 0 = lean3 n 1 := by show quart 1 (n 1) (n 0) (-n 2) = quart 1 (n 1) (n 0) (n 2); simp only [quart]; ring
  have f1 : lean3 (frobAxes n) 1 = lean3 n 0 := by show quart 1 (n 0) (n 1) (-n 2) = quart 1 (n 0) (n 1) (n 2); simp only [quart]; ring
  have f2 : lean3 (frobAxes n) 2 = lean3 n 2 := by show quart 1 (-n 2) (n 1) (n 0) = quart 1 (n 2) (n 0) (n 1); simp only [quart]; ring
  have r1 : circle (turnRound n) = cubeRoot * circle n := by simp only [circle, t0, t1, t2]; linear_combination -(lean3 n 2 : ℂ) * b
  have r2 : circle (frobAxes n) = cubeRoot * starRingEnd ℂ (circle n) := by
    simp only [circle, f0, f1, f2, map_add, map_mul, map_pow, Complex.conj_ofReal, ← a]; linear_combination -((lean3 n 1 : ℂ) + cubeRoot ^ 2 * lean3 n 2) * b
  have o : ‖cubeRoot‖ = 1 := by
    have : ‖cubeRoot‖ ^ 3 = 1 := by rw [← norm_pow, b, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  refine ⟨circle_norm hn, r1, r2, ?_, ?_⟩
  · have := circle_norm tn; rw [r1, norm_mul, o, one_mul, circle_norm hn] at this; linarith
  · have := circle_norm fn; rw [r2, norm_mul, o, one_mul, RCLike.norm_conj, circle_norm hn] at this; linarith

end RH.WaysJoins
