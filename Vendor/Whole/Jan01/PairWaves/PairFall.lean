import Vendor.Whole.Jan01.PairWaves.AnyFall
import Vendor.Whole.Jan01.PairWaves.PairLap
import Vendor.Whole.Jan01.PairWaves.Spiral

/-!
# Two bodies with the first correction in their law spiral together at the same rate

`Spiral.lean` had only Newton's pull and the tide in the law, and named what was left out: corrections to the pull that turn with time and are larger than the tide. `PairLaw.lean` has the first of them. Here it is in the law, for the line `x` between the two and its momentum `P`.

* `pairV`, `pairF`: the law. `pair_rates`: only the tide turns the angular momentum down. **`pair_slow`**: its four numbers obey the equations of `AnyFall.lean`, with the correction `pairU ν`.
* `pair_near`, `pair_exist`, `pair_units`: near a circle for the whole fall; there are such motions; other units.
* **`pair_spirals`**: for every pair of masses, every `δ > 0` and every `c` there are two lengths `C` and `R`, such that from every distance `r₀ ≥ R`, across the line and as fast as on Newton's circle up to the part `c M/r₀`: a motion exists for the part `1 − δ` of `S = lifetime m r₀`, and every such motion has `|r − r₀ (1 − t/S)^(1/4)| ≤ C` all that time.

**What it teaches.** The correction is larger than the tide by the factor `r^(3/2)`, and it does not matter: it bends the orbit and takes nothing from it. Over the whole fall, from however far, the distance is off by no more than a fixed length.
**What it is not.** A value for `C`; the last part `δ` of the fall; the second correction, for which `AnyFall.lean` has the theorem and not the numbers.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology RH.ShrinkingPair RH.ColeyProblems
open scoped InnerProductSpace

/-! ## 1. The law of the line between the two -/

/-- The velocity of the line `x`, for its momentum `P` per reduced mass: the slope of the energy in `P`. -/
def pairV (M ν η : ℝ) (x P : E3) : E3 := (1 - η * ((1 - 3 * ν) / 2 * ‖P‖ ^ 2 + (3 + ν) * (M * ‖x‖⁻¹))) • P + (-(η * (ν * (M * ‖x‖⁻¹ ^ 3) * ⟪x, P⟫_ℝ))) • x

/-- The pull on it: the slope of the energy in `x`, turned round. -/
def pairF (M ν η : ℝ) (x P : E3) : E3 :=
  (-(M * ‖x‖⁻¹ ^ 3) + η * (M ^ 2 * ‖x‖⁻¹ ^ 4 - M * ‖x‖⁻¹ ^ 3 / 2 * ((3 + ν) * ‖P‖ ^ 2 + 3 * ν * (⟪x, P⟫_ℝ ^ 2 * ‖x‖⁻¹ ^ 2)))) • x + (η * (ν * (M * ‖x‖⁻¹ ^ 3) * ⟪x, P⟫_ℝ)) • P

/-- **A motion with the first correction, of the strength `η`, and the tide, of the strength `μ`**, up to the time `T`. -/
structure PairFalls (M ν η μ T : ℝ) (x P : ℝ → E3) : Prop where
  ne : ∀ t ∈ Ico 0 T, x t ≠ 0
  dx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (pairV M ν η (x t) (P t)) (Ici 0) t
  dP : ∀ t ∈ Ico 0 T, HasDerivWithinAt P (pairF M ν η (x t) (P t) + μ • (tideA M (x t) (P t) • x t + tideB M (x t) (P t) • P t)) (Ici 0) t

/-- A start at the distance 1, across the line, near the speed of the circle. -/
structure StartsNear (c η : ℝ) (x P : ℝ → E3) : Prop where
  x0 : ‖x 0‖ = 1
  xP : ⟪x 0, P 0⟫_ℝ = 0
  P0 : |‖P 0‖ - 1| ≤ c * η

/-! ## 2. Its numbers -/

section lin
variable {x P : ℝ → E3} {α β γ κ : ℝ} {s : Set ℝ} {t : ℝ}

theorem lin_rates (hx : HasDerivWithinAt x (α • P t + β • x t) s t) (hP : HasDerivWithinAt P (γ • x t + κ • P t) s t) :
    HasDerivWithinAt (fun t => ⟪x t, P t⟫_ℝ) (α * ‖P t‖ ^ 2 + β * ⟪x t, P t⟫_ℝ + (γ * ‖x t‖ ^ 2 + κ * ⟪x t, P t⟫_ℝ)) s t ∧ HasDerivWithinAt (fun t => turn2 (x t) (P t)) (2 * (β + κ) * turn2 (x t) (P t)) s t := by
  have d1 : HasDerivWithinAt (fun t => ‖x t‖ ^ 2) (2 * (α * ⟪x t, P t⟫_ℝ + β * ‖x t‖ ^ 2)) s t := hx.norm_sq.congr_deriv (by
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq])
  have d2 : HasDerivWithinAt (fun t => ⟪x t, P t⟫_ℝ) (α * ‖P t‖ ^ 2 + β * ⟪x t, P t⟫_ℝ + (γ * ‖x t‖ ^ 2 + κ * ⟪x t, P t⟫_ℝ)) s t := (hx.inner ℝ hP).congr_deriv (by
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq]; simp; ring)
  have d3 : HasDerivWithinAt (fun t => ‖P t‖ ^ 2) (2 * (γ * ⟪x t, P t⟫_ℝ + κ * ‖P t‖ ^ 2)) s t := hP.norm_sq.congr_deriv (by
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (x t) (P t)])
  refine ⟨d2, ((d1.fun_mul d3).fun_sub (d2.fun_pow 2)).congr_deriv ?_⟩
  unfold turn2; push_cast; ring
end lin

/-- A number that changes by its own size is never used up. -/
theorem never_up {f B : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (f0 : 0 < f 0) (fn : ∀ t, 0 ≤ f t) (hB : ContinuousOn B (Icc 0 τ)) (hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (2 * B t * f t) (Ici 0) t) : 0 < f τ := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have d : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (fun u => f u * Real.exp (2 * K * u)) (2 * (B u + K) * f u * Real.exp (2 * K * u)) (Ici 0) u := fun u hu => by
    have e : HasDerivWithinAt (fun u : ℝ => Real.exp (2 * K * u)) (Real.exp (2 * K * u) * (2 * K)) (Ici 0) u := by
      have l : HasDerivAt (fun u : ℝ => 2 * K * u) (2 * K) u := by simpa using (hasDerivAt_id u).const_mul (2 * K)
      exact l.exp.hasDerivWithinAt
    exact ((hd u hu).fun_mul e).congr_deriv (by ring)
  have m := image_le_of_deriv_right_le_deriv_boundary (f := fun _ => f 0) (f' := fun _ => 0) (B := fun u => f u * Real.exp (2 * K * u)) (a := 0) (b := τ) continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (by simp) (fun u hu => ((d u hu).continuousWithinAt).mono fun w hw => hw.1) (fun u hu => (d u (Ico_subset_Icc_self hu)).mono (Ici_subset_Ici.2 hu.1))
    (fun u hu => mul_nonneg (mul_nonneg (by have := (abs_le.1 (hK u (Ico_subset_Icc_self hu))).1; linarith) (fn _)) (Real.exp_pos _).le) (right_mem_Icc.2 hτ)
  by_contra c; push Not at c
  have := mul_nonpos_of_nonpos_of_nonneg c (Real.exp_pos (2 * K * τ)).le
  linarith

section numbers
variable {ν η ε T c : ℝ} {x P : ℝ → E3}

/-- The two together, as a motion of the four numbers: only the tide turns the angular momentum down. -/
theorem pair_rates (h : PairFalls 1 ν η ε T x P) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => ‖x t‖⁻¹) (-((‖x t‖⁻¹) ^ 3 * ⟪x t, pairV 1 ν η (x t) (P t)⟫_ℝ)) (Ici 0) t ∧
      HasDerivWithinAt (fun t => ⟪x t, P t⟫_ℝ) ((1 - η * ((1 - 3 * ν) / 2 * ‖P t‖ ^ 2 + (3 + ν) * (1 * ‖x t‖⁻¹))) * ‖P t‖ ^ 2 + (-(η * (ν * (1 * ‖x t‖⁻¹ ^ 3) * ⟪x t, P t⟫_ℝ))) * ⟪x t, P t⟫_ℝ +
        ((-(1 * ‖x t‖⁻¹ ^ 3) + η * (1 ^ 2 * ‖x t‖⁻¹ ^ 4 - 1 * ‖x t‖⁻¹ ^ 3 / 2 * ((3 + ν) * ‖P t‖ ^ 2 + 3 * ν * (⟪x t, P t⟫_ℝ ^ 2 * ‖x t‖⁻¹ ^ 2))) + ε * tideA 1 (x t) (P t)) * ‖x t‖ ^ 2 + (η * (ν * (1 * ‖x t‖⁻¹ ^ 3) * ⟪x t, P t⟫_ℝ) + ε * tideB 1 (x t) (P t)) * ⟪x t, P t⟫_ℝ)) (Ici 0) t ∧
      HasDerivWithinAt (fun t => turn2 (x t) (P t)) (2 * (ε * tideB 1 (x t) (P t)) * turn2 (x t) (P t)) (Ici 0) t := by
  have l := lin_rates (α := 1 - η * ((1 - 3 * ν) / 2 * ‖P t‖ ^ 2 + (3 + ν) * (1 * ‖x t‖⁻¹))) (β := -(η * (ν * (1 * ‖x t‖⁻¹ ^ 3) * ⟪x t, P t⟫_ℝ)))
    (γ := -(1 * ‖x t‖⁻¹ ^ 3) + η * (1 ^ 2 * ‖x t‖⁻¹ ^ 4 - 1 * ‖x t‖⁻¹ ^ 3 / 2 * ((3 + ν) * ‖P t‖ ^ 2 + 3 * ν * (⟪x t, P t⟫_ℝ ^ 2 * ‖x t‖⁻¹ ^ 2))) + ε * tideA 1 (x t) (P t))
    (κ := η * (ν * (1 * ‖x t‖⁻¹ ^ 3) * ⟪x t, P t⟫_ℝ) + ε * tideB 1 (x t) (P t)) (h.dx t ht) ((h.dP t ht).congr_deriv (by rw [pairF, smul_add, smul_smul, smul_smul]; module))
  exact ⟨(hasDeriv_inv_norm (h.dx t ht) (h.ne t ht)).congr_deriv (by ring), l.1, l.2.congr_deriv (by ring)⟩

theorem pair_cont (h : PairFalls 1 ν η ε T x P) {τ : ℝ} (hτ : τ < T) : ContinuousOn x (Icc 0 τ) ∧ ContinuousOn P (Icc 0 τ) :=
  ⟨fun t ht => ((h.dx t ⟨ht.1, ht.2.trans_lt hτ⟩).continuousWithinAt).mono fun _ hu => hu.1, fun t ht => ((h.dP t ⟨ht.1, ht.2.trans_lt hτ⟩).continuousWithinAt).mono fun _ hu => hu.1⟩

theorem pair_turn_pos (h : PairFalls 1 ν η ε T x P) (s : StartsNear c η x P) (hc : c * η ≤ 1 / 2) {t : ℝ} (ht : t ∈ Ico 0 T) : 0 < turn2 (x t) (P t) := by
  obtain ⟨cx, cP⟩ := pair_cont h ht.2
  have nx : ∀ u ∈ Icc 0 t, ‖x u‖ ≠ 0 := fun u hu => norm_ne_zero_iff.2 (h.ne u ⟨hu.1, hu.2.trans_lt ht.2⟩)
  have p0 : 1 / 2 ≤ ‖P 0‖ := by linarith [(abs_le.1 s.P0).1]
  refine never_up (f := fun t => turn2 (x t) (P t)) (B := fun u => ε * tideB 1 (x u) (P u)) ht.1 ?_ (fun t => turn2_nonneg _ _) ?_ fun u hu => (pair_rates h ⟨hu.1, hu.2.trans_lt ht.2⟩).2.2
  · simp only [turn2, s.x0, s.xP]; nlinarith
  · have c1 : ContinuousOn (fun u => ‖x u‖⁻¹) (Icc 0 t) := cx.norm.inv₀ nx
    have c2 : ContinuousOn (fun u => ⟪x u, P u⟫_ℝ) (Icc 0 t) := cx.inner cP
    have c3 := cP.norm
    unfold tideB; fun_prop

/-- **The four numbers of a pair with the first correction in its law obey the equations of `AnyFall.lean`**, with the correction `pairU ν`. -/
theorem pair_slow (h : PairFalls 1 ν η ε T x P) (s : StartsNear c η x P) (hc : c * η ≤ 1 / 2) :
    SlowU (pairU ν) (fun _ => 0) (fun _ => 0) η ε T (fun t => ‖x t‖⁻¹) (fun t => ⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) (fun t => √(turn2 (x t) (P t))) (fun t => (√(turn2 (x t) (P t)))⁻¹) := by
  have pos : ∀ t ∈ Ico 0 T, 0 < √(turn2 (x t) (P t)) := fun t ht => Real.sqrt_pos.2 (pair_turn_pos h s hc ht)
  have sq : ∀ t, √(turn2 (x t) (P t)) ^ 2 = turn2 (x t) (P t) := fun t => Real.sq_sqrt (turn2_nonneg _ _)
  have n0 : ∀ t ∈ Ico 0 T, ‖x t‖ ≠ 0 := fun t ht => norm_ne_zero_iff.2 (h.ne t ht)
  have bB : ∀ t ∈ Ico 0 T, tideB 1 (x t) (P t) = dragB ‖x t‖⁻¹ √(turn2 (x t) (P t)) (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) := fun t ht => by
    have := n0 t ht
    rw [dragB, sq t, tideB, turn2]; field_simp; ring
  have bA : ∀ t ∈ Ico 0 T, tideA 1 (x t) (P t) * ‖x t‖ + tideB 1 (x t) (P t) * (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) = dragA ‖x t‖⁻¹ √(turn2 (x t) (P t)) (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) * (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) := fun t ht => by
    have := n0 t ht
    rw [dragA, ← bB t ht, sq t, tideA, turn2]; field_simp; ring
  have P2 : ∀ t ∈ Ico 0 T, (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) ^ 2 + √(turn2 (x t) (P t)) ^ 2 * ‖x t‖⁻¹ ^ 2 = ‖P t‖ ^ 2 := fun t ht => by
    have := n0 t ht
    rw [sq t, turn2]; field_simp; ring
  have iV : ∀ t, ⟪x t, pairV 1 ν η (x t) (P t)⟫_ℝ = (1 - η * ((1 - 3 * ν) / 2 * ‖P t‖ ^ 2 + (3 + ν) * (1 * ‖x t‖⁻¹))) * ⟪x t, P t⟫_ℝ + (-(η * (ν * (1 * ‖x t‖⁻¹ ^ 3) * ⟪x t, P t⟫_ℝ))) * ‖x t‖ ^ 2 := fun t => by
    rw [pairV, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have dk : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ‖x t‖⁻¹) (-(‖x t‖⁻¹ ^ 2 * (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹ + η * slopeP (pairU ν) (η, ‖x t‖⁻¹, ⟪x t, P t⟫_ℝ * ‖x t‖⁻¹, √(turn2 (x t) (P t)))))) (Ici 0) t := fun t ht => by
    have := n0 t ht
    refine (pair_rates h ht).1.congr_deriv ?_
    rw [(pair_slopes ν η _ _ _).2.1, P2 t ht, iV]; field_simp; ring
  refine ⟨dk, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ⟨pos t ht, mul_inv_cancel₀ (pos t ht).ne'⟩⟩
  · have n1 := n0 t ht
    have L0 := (pos t ht).ne'
    refine ((pair_rates h ht).2.1.fun_mul (dk t ht)).congr_deriv ?_
    rw [mul_zero, add_zero, ← bA t ht, (pair_slopes ν η _ _ _).1, (pair_slopes ν η _ _ _).2.1, P2 t ht]
    have e : ∀ l : ℝ, l ≠ 0 → l ^ 2 = turn2 (x t) (P t) → ‖x t‖⁻¹ ^ 2 * l * (l * ‖x t‖⁻¹ - l⁻¹) = ‖x t‖⁻¹ ^ 3 * turn2 (x t) (P t) - ‖x t‖⁻¹ ^ 2 := fun l l0 hl => by
      rw [← hl]; field_simp
    rw [e _ L0 (sq t), sq t, turn2]; field_simp; ring
  · refine ((pair_rates h ht).2.2.sqrt (pair_turn_pos h s hc ht).ne').congr_deriv ?_
    rw [← bB t ht]
    have L0 := (pos t ht).ne'
    rw [div_eq_iff (by positivity)]
    linear_combination (-(2 * ε * tideB 1 (x t) (P t))) * sq t
  · refine (((pair_rates h ht).2.2.sqrt (pair_turn_pos h s hc ht).ne').fun_inv (pos t ht).ne').congr_deriv ?_
    rw [← bB t ht]
    have L0 := (pos t ht).ne'
    have q := sq t
    generalize √(turn2 (x t) (P t)) = l at *
    rw [← q]; field_simp; ring

theorem pair_start (s : StartsNear c η x P) (hη : 0 ≤ c * η) : NearCircle c η (fun t => ‖x t‖⁻¹) (fun t => ⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) fun t => √(turn2 (x t) (P t)) := by
  refine ⟨by simpa [s.x0] using hη, by simpa [s.xP] using hη, ?_⟩
  have : turn2 (x 0) (P 0) = ‖P 0‖ ^ 2 := by rw [turn2, s.x0, s.xP]; ring
  simp only [this, Real.sqrt_sq (norm_nonneg _)]; exact s.P0
end numbers

/-! ## 3. Near a circle for the whole fall -/

/-- **Every motion from near the circle keeps to a circle that shrinks as the energy of the wave asks**, whatever the share of the masses. -/
theorem pair_near (ν : ℝ) {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (c0 : 0 ≤ c) : ∃ C σ₀ : ℝ, 0 < C ∧ 0 < σ₀ ∧ ∀ η ε T : ℝ, 0 ≤ η → 0 < ε → η + ε ≤ σ₀ → ε * T ≤ (1 - δ) * (5 / 256) →
    ∀ x P : ℝ → E3, PairFalls 1 ν η ε T x P → StartsNear c η x P → ∀ t ∈ Ico 0 T,
      |‖x t‖ - (1 - 256 / 5 * ε * t) ^ (1 / 4 : ℝ)| ≤ C * (η + ε) ∧ |⟪x t, P t⟫_ℝ * ‖x t‖⁻¹| ≤ C * (η + ε) ∧ δ / 256 ≤ ‖x t‖ ∧ ‖x t‖ ≤ 8 ∧ ‖P t‖ ≤ 1 + 512 / δ := by
  obtain ⟨C, σ₁, C0, s0, H⟩ := slow_nearU (pairU_smooth ν (n := 2)) (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) hδ hδ1 c0
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C + 2 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; linarith
  have KC : C ≤ K := by rw [hK]; linarith
  refine ⟨16 * K + K / δ ^ 3, min σ₁ (min (1 / (4 * K)) (1 / (2 * (c + 1)))), by positivity, by positivity, fun η ε T η0 e0 he hT x P h s t ht => ?_⟩
  have he1 := he.trans (min_le_left _ _)
  have he2 : K * (η + ε) ≤ 1 / 4 := by have := he.trans ((min_le_right _ _).trans (min_le_left _ _)); rw [le_div_iff₀ (by positivity)] at this; linarith
  have he3 : (c + 1) * (η + ε) ≤ 1 / 2 := by have := he.trans ((min_le_right _ _).trans (min_le_right _ _)); rw [le_div_iff₀ (by positivity)] at this; linarith
  have hc : c * η ≤ 1 / 2 := by nlinarith [mul_nonneg c0 e0.le]
  have σ0 : 0 < η + ε := by linarith
  have S := pair_slow h s hc
  obtain ⟨a1, a2, a3, a4⟩ := H η ε T η0 e0 he1 hT _ _ _ _ S (pair_start s (mul_nonneg c0 η0)) t ht
  obtain ⟨l0, li⟩ := S.inv t ht
  have n0 : 0 < ‖x t‖ := norm_pos_iff.2 (h.ne t ht)
  unfold above at a1
  have K2 : 2 * C * (η + ε) ^ 2 ≤ (K * (η + ε)) ^ 2 := by
    rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _); rw [hK]; nlinarith
  have Ke : 0 ≤ K * (η + ε) := by positivity
  have pb : |⟪x t, P t⟫_ℝ * ‖x t‖⁻¹| ≤ K * (η + ε) := abs_le_of_sq_le_sq (by linarith [sq_nonneg (√(turn2 (x t) (P t)) * ‖x t‖⁻¹ - (√(turn2 (x t) (P t)))⁻¹)]) Ke
  have wb : |√(turn2 (x t) (P t)) * ‖x t‖⁻¹ - (√(turn2 (x t) (P t)))⁻¹| ≤ K * (η + ε) := abs_le_of_sq_le_sq (by linarith [sq_nonneg (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹)]) Ke
  have tT : ε * t ≤ (1 - δ) * (5 / 256) := (mul_le_mul_of_nonneg_left ht.2.le e0.le).trans hT
  have t0 : 0 ≤ ε * t := mul_nonneg e0.le ht.1
  have q := size_near hδ (inv_pos.2 n0) l0 li a4 wb he2 (a2.trans (mul_le_mul_of_nonneg_right KC σ0.le)) (by linarith) (by linarith) a3
  rw [inv_inv] at q
  refine ⟨q.1, pb.trans (mul_le_mul_of_nonneg_right ?_ σ0.le), q.2.1, q.2.2, ?_⟩
  · have : 0 ≤ K / δ ^ 3 := by positivity
    linarith
  · have v2 : ‖P t‖ ^ 2 = (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) ^ 2 + (√(turn2 (x t) (P t)) * ‖x t‖⁻¹) ^ 2 := by
      rw [mul_pow √_, Real.sq_sqrt (turn2_nonneg _ _), turn2]; field_simp; ring
    have kb : ‖x t‖⁻¹ ≤ 256 / δ := by rw [inv_le_comm₀ n0 (by positivity), inv_div]; exact q.2.1
    have lk : √(turn2 (x t) (P t)) * ‖x t‖⁻¹ ≤ 512 / δ := (mul_le_mul a4 kb (inv_pos.2 n0).le two_pos.le).trans (le_of_eq (by ring))
    have lk0 : 0 ≤ √(turn2 (x t) (P t)) * ‖x t‖⁻¹ := by positivity
    have p1 : (⟪x t, P t⟫_ℝ * ‖x t‖⁻¹) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (pb.trans (he2.trans (by norm_num : (1 : ℝ) / 4 ≤ 1))) 2
      rwa [sq_abs, one_pow] at this
    have l2 := pow_le_pow_left₀ lk0 lk 2
    have d0 : 0 < 512 / δ := by positivity
    exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

/-! ## 4. There are such motions -/

/-- The law, on places and momenta together. -/
def pairBoth (ν η ε : ℝ) (z : E3 × E3) : E3 × E3 := (pairV 1 ν η z.1 z.2, pairF 1 ν η z.1 z.2 + ε • (tideA 1 z.1 z.2 • z.1 + tideB 1 z.1 z.2 • z.2))

theorem pairBoth_smooth (ν η ε : ℝ) {z : E3 × E3} (hz : z.1 ≠ 0) : ContDiffAt ℝ 1 (pairBoth ν η ε) z := by
  have n : ContDiffAt ℝ 1 (fun z : E3 × E3 => ‖z.1‖⁻¹) z := (contDiffAt_fst.norm ℝ hz).inv (norm_ne_zero_iff.2 hz)
  have i : ContDiffAt ℝ 1 (fun z : E3 × E3 => ⟪z.1, z.2⟫_ℝ) z := contDiffAt_fst.inner ℝ contDiffAt_snd
  have w : ContDiffAt ℝ 1 (fun z : E3 × E3 => ‖z.2‖ ^ 2) z := contDiffAt_snd.norm_sq ℝ
  have A : ContDiffAt ℝ 1 (fun z : E3 × E3 => tideA 1 z.1 z.2) z := by unfold tideA; fun_prop
  have B : ContDiffAt ℝ 1 (fun z : E3 × E3 => tideB 1 z.1 z.2) z := by unfold tideB; fun_prop
  have c1 : ContDiffAt ℝ 1 (fun z : E3 × E3 => 1 - η * ((1 - 3 * ν) / 2 * ‖z.2‖ ^ 2 + (3 + ν) * (1 * ‖z.1‖⁻¹))) z := by fun_prop
  have c2 : ContDiffAt ℝ 1 (fun z : E3 × E3 => -(η * (ν * (1 * ‖z.1‖⁻¹ ^ 3) * ⟪z.1, z.2⟫_ℝ))) z := by fun_prop
  have c3 : ContDiffAt ℝ 1 (fun z : E3 × E3 => -(1 * ‖z.1‖⁻¹ ^ 3) + η * (1 ^ 2 * ‖z.1‖⁻¹ ^ 4 - 1 * ‖z.1‖⁻¹ ^ 3 / 2 * ((3 + ν) * ‖z.2‖ ^ 2 + 3 * ν * (⟪z.1, z.2⟫_ℝ ^ 2 * ‖z.1‖⁻¹ ^ 2)))) z := by fun_prop
  have c4 : ContDiffAt ℝ 1 (fun z : E3 × E3 => η * (ν * (1 * ‖z.1‖⁻¹ ^ 3) * ⟪z.1, z.2⟫_ℝ)) z := by fun_prop
  have V : ContDiffAt ℝ 1 (fun z : E3 × E3 => pairV 1 ν η z.1 z.2) z := (c1.smul contDiffAt_snd).add (c2.smul contDiffAt_fst)
  have F : ContDiffAt ℝ 1 (fun z : E3 × E3 => pairF 1 ν η z.1 z.2) z := (c3.smul contDiffAt_fst).add (c4.smul contDiffAt_snd)
  exact V.prodMk (F.add (((A.smul contDiffAt_fst).add (B.smul contDiffAt_snd)).const_smul ε))

/-- **From every start near the circle there is a motion for the whole of its fall but the last part.** -/
theorem pair_exist (ν : ℝ) {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (c0 : 0 ≤ c) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ η ε T : ℝ, 0 ≤ η → 0 < ε → η + ε ≤ σ₀ → ε * T ≤ (1 - δ) * (5 / 256) →
    ∀ x₀ P₀ : E3, ‖x₀‖ = 1 → ⟪x₀, P₀⟫_ℝ = 0 → |‖P₀‖ - 1| ≤ c * η → ∃ x P : ℝ → E3, x 0 = x₀ ∧ P 0 = P₀ ∧ PairFalls 1 ν η ε T x P := by
  obtain ⟨C, σ₀, -, s0, H⟩ := pair_near ν hδ hδ1 c0
  refine ⟨σ₀, s0, fun η ε T η0 e0 he hT x₀ P₀ hx hxP hP => ?_⟩
  have x00 : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have oV : IsOpen {z : E3 × E3 | z.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have toF : ∀ {T : ℝ} {f : ℝ → E3 × E3}, LimitEnds.Runs (pairBoth ν η ε) {z | z.1 ≠ 0} T f → PairFalls 1 ν η ε T (fun t => (f t).1) fun t => (f t).2 := fun hf =>
    ⟨fun t ht => (hf t ht).1, fun t ht => (hf t ht).2.fst, fun t ht => (hf t ht).2.snd⟩
  have d0 : 0 < 512 / δ := by positivity
  obtain ⟨f, f0, hf⟩ := goes_on (F := pairBoth ν η ε) oV (fun z hz => pairBoth_smooth ν η ε hz) (z := (x₀, P₀)) x00 (T₀ := T)
    (K := {z | δ / 256 ≤ ‖z.1‖} ∩ Metric.closedBall 0 (8 + (1 + 512 / δ))) ((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_fst.norm))
    (fun z hz => norm_ne_zero_iff.1 (ne_of_gt (lt_of_lt_of_le (by positivity) hz.1))) fun T' f hT' f0 hf t ht => by
      obtain ⟨-, -, a, b, d⟩ := H η ε T' η0 e0 he ((mul_le_mul_of_nonneg_left hT' e0.le).trans hT) _ _ (toF hf) ⟨by show ‖(f 0).1‖ = 1; rw [f0]; exact hx, by show ⟪(f 0).1, (f 0).2⟫_ℝ = 0; rw [f0]; exact hxP,
        by show |‖(f 0).2‖ - 1| ≤ _; rw [f0]; exact hP⟩ t ht
      refine ⟨a, mem_closedBall_zero_iff.2 ?_⟩
      rw [Prod.norm_def]
      exact max_le (b.trans (by linarith)) (d.trans (by linarith))
  exact ⟨_, _, congrArg Prod.fst f0, congrArg Prod.snd f0, toF hf⟩

/-! ## 5. Other units -/

theorem pair_law_units {M ν η μ σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x P : E3) :
    pairV (σ ^ 3 * τ ^ 2 * M) ν (η / (σ ^ 2 * τ ^ 2)) (σ • x) ((σ * τ) • P) = (σ * τ) • pairV M ν η x P ∧
      pairF (σ ^ 3 * τ ^ 2 * M) ν (η / (σ ^ 2 * τ ^ 2)) (σ • x) ((σ * τ) • P) + (μ / (σ ^ 2 * τ ^ 3)) • (tideA (σ ^ 3 * τ ^ 2 * M) (σ • x) ((σ * τ) • P) • σ • x + tideB (σ ^ 3 * τ ^ 2 * M) (σ • x) ((σ * τ) • P) • (σ * τ) • P) =
        (σ * τ ^ 2) • (pairF M ν η x P + μ • (tideA M x P • x + tideB M x P • P)) := by
  have n1 : ‖σ • x‖⁻¹ = σ⁻¹ * ‖x‖⁻¹ := by rw [norm_smul, Real.norm_of_nonneg hσ.le, mul_inv]
  have n2 : ‖(σ * τ) • P‖ = σ * τ * ‖P‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have i : ⟪σ • x, (σ * τ) • P⟫_ℝ = σ ^ 2 * τ * ⟪x, P⟫_ℝ := by rw [inner_smul_left, inner_smul_right]; simp; ring
  have t : (μ / (σ ^ 2 * τ ^ 3)) • (tideA (σ ^ 3 * τ ^ 2 * M) (σ • x) ((σ * τ) • P) • σ • x + tideB (σ ^ 3 * τ ^ 2 * M) (σ • x) ((σ * τ) • P) • (σ * τ) • P) = (σ * τ ^ 2) • μ • (tideA M x P • x + tideB M x P • P) := by
    have a := law_units (M := M) (μ := μ) hσ hτ x P
    have b := law_units (M := M) (μ := 0) hσ hτ x P
    rw [zero_div] at b
    simp only [fallLaw, zero_smul, add_zero] at a b
    rw [b, smul_add (σ * τ ^ 2)] at a
    exact add_left_cancel a
  constructor
  · rw [pairV, pairV, n1, n2, i, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · field_simp
    · field_simp
  · rw [t, smul_add (σ * τ ^ 2)]
    congr 1
    rw [pairF, pairF, n1, n2, i, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · field_simp
    · field_simp

theorem pair_units {M ν η μ T σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {x P : ℝ → E3} (h : PairFalls M ν η μ T x P) :
    PairFalls (σ ^ 3 * τ ^ 2 * M) ν (η / (σ ^ 2 * τ ^ 2)) (μ / (σ ^ 2 * τ ^ 3)) (T / τ) (fun t => σ • x (τ * t)) fun t => (σ * τ) • P (τ * t) := by
  have mem : ∀ {t}, t ∈ Ico 0 (T / τ) → τ * t ∈ Ico 0 T := fun ht => ⟨mul_nonneg hτ.le ht.1, by have := ht.2; rw [lt_div_iff₀ hτ] at this; linarith⟩
  have d : ∀ {g : ℝ → E3} {g' : E3} {t : ℝ}, HasDerivWithinAt g g' (Ici 0) (τ * t) → HasDerivWithinAt (fun t => g (τ * t)) (τ • g') (Ici 0) t := fun {g g' t} hg => by
    have l : HasDerivWithinAt (fun t : ℝ => τ * t) τ (Ici 0) t := by simpa using ((hasDerivAt_id t).const_mul τ).hasDerivWithinAt
    exact HasDerivWithinAt.scomp t hg l fun u hu => mul_nonneg hτ.le hu
  refine ⟨fun t ht => smul_ne_zero hσ.ne' (h.ne _ (mem ht)), fun t ht => ?_, fun t ht => ?_⟩
  · refine ((d (h.dx _ (mem ht))).const_smul σ).congr_deriv ?_
    rw [(pair_law_units (μ := μ) hσ hτ _ _).1, smul_smul]
  · refine ((d (h.dP _ (mem ht))).const_smul (σ * τ)).congr_deriv ?_
    rw [(pair_law_units hσ hτ _ _).2, smul_smul]; congr 1; ring

/-! ## 6. The pair -/

variable {m : Fin 2 → ℝ}

/-- The mass, the share and the strength of the tide, of two bodies. -/
def massOf (m : Fin 2 → ℝ) : ℝ := m 0 + m 1
def shareOf (m : Fin 2 → ℝ) : ℝ := m 0 * m 1 / (m 0 + m 1) ^ 2
def tideOf' (m : Fin 2 → ℝ) : ℝ := m 0 * m 1 / (m 0 + m 1)

/-- They start at the distance `r₀`, across the line, and as fast as on Newton's circle up to the part `c (m₀ + m₁)/r₀`. -/
structure StartsAt (m : Fin 2 → ℝ) (c r₀ Ω : ℝ) (x P : ℝ → E3) : Prop where
  x0 : ‖x 0‖ = r₀
  xP : ⟪x 0, P 0⟫_ℝ = 0
  P0 : |‖P 0‖ - r₀ * Ω| ≤ c * massOf m * Ω

/-- **Two bodies with the first correction in their law spiral together as the energy of their wave asks.** For every pair of masses, every `δ > 0` and every `c` there are two lengths `C` and `R`, such that from every distance `r₀ ≥ R`: there is a motion for the
part `1 − δ` of `lifetime m r₀`, and every such motion keeps within the fixed length `C` of the distance `r₀ (1 − t/S)^(1/4)`, however wide the two started, and its momentum along the line stays under `C Ω`. -/
theorem pair_spirals (hm : ∀ i, 0 < m i) {δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (c0 : 0 ≤ c) : ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ r₀ Ω : ℝ, R ≤ r₀ → 0 < Ω → Ω ^ 2 * r₀ ^ 3 = massOf m →
    (∃ x P, StartsAt m c r₀ Ω x P ∧ PairFalls (massOf m) (shareOf m) 1 (tideOf' m) ((1 - δ) * lifetime m r₀) x P) ∧
    ∀ T, T ≤ (1 - δ) * lifetime m r₀ → ∀ x P, StartsAt m c r₀ Ω x P → PairFalls (massOf m) (shareOf m) 1 (tideOf' m) T x P → ∀ t ∈ Ico 0 T,
      |‖x t‖ - r₀ * (1 - t / lifetime m r₀) ^ (1 / 4 : ℝ)| ≤ C ∧ |⟪x t, P t⟫_ℝ * ‖x t‖⁻¹| ≤ C * Ω := by
  have m0 := hm 0; have m1 := hm 1
  obtain ⟨M, hM⟩ : ∃ M, M = massOf m := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = tideOf' m := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact add_pos m0 m1
  have μ0 : 0 < μ := by rw [hμ]; unfold tideOf'; positivity
  have pr : μ * M = m 0 * m 1 := by rw [hμ, hM]; unfold tideOf' massOf; field_simp
  rw [← hM, ← hμ]
  obtain ⟨C, σ₁, C0, s1, near⟩ := pair_near (shareOf m) hδ hδ1 c0
  obtain ⟨σ₂, s2, exist⟩ := pair_exist (shareOf m) hδ hδ1 c0
  have W0 : 0 < M + m 0 * m 1 * √M := by positivity
  refine ⟨C * (M + m 0 * m 1 * √M), max 1 ((M + m 0 * m 1 * √M) / min σ₁ σ₂), by positivity, le_max_left _ _, fun r₀ Ω hR hΩ hk => ?_⟩
  have r1 : 1 ≤ r₀ := (le_max_left _ _).trans hR
  have r0 : 0 < r₀ := by linarith
  -- the two strengths in the units of the circle
  obtain ⟨ε, hε⟩ : ∃ ε, ε = μ * r₀ ^ 2 * Ω ^ 3 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = r₀ ^ 2 * Ω ^ 2 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have η0 : 0 < η := by rw [hη]; positivity
  have εr : ε * r₀ = m 0 * m 1 * Ω := by rw [hε, ← pr, ← hk]; ring
  have ηr : η * r₀ = M := by rw [hη, ← hk]; ring
  have Ωs : Ω ≤ √M := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hk]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ r1)
  have σr : (η + ε) * r₀ ≤ M + m 0 * m 1 * √M := by
    rw [add_mul, εr, ηr]; have := mul_le_mul_of_nonneg_left Ωs (by positivity : 0 ≤ m 0 * m 1); linarith
  have small : η + ε ≤ min σ₁ σ₂ := by
    have h1 := (le_max_right _ _).trans hR
    rw [div_le_iff₀ (by positivity)] at h1
    have h3 : (η + ε) * r₀ ≤ min σ₁ σ₂ * r₀ := by linarith
    exact le_of_mul_le_mul_right h3 r0
  have life : ε * (Ω * lifetime m r₀) = 5 / 256 := by
    have q : m 0 + m 1 = M := hM.symm
    rw [lifetime, q, ← pr, hε, ← hk]; field_simp
  have L0 := lifetime_pos hm r0
  have unit : r₀⁻¹ ^ 3 * Ω⁻¹ ^ 2 * M = 1 := by rw [← hk]; field_simp
  have unit2 : μ / (r₀⁻¹ ^ 2 * Ω⁻¹ ^ 3) = ε := by rw [hε]; field_simp
  have unit3 : 1 / (r₀⁻¹ ^ 2 * Ω⁻¹ ^ 2) = η := by rw [hη]; field_simp
  have back1 : r₀ ^ 3 * Ω ^ 2 * 1 = M := by rw [← hk]; ring
  have back2 : ε / (r₀ ^ 2 * Ω ^ 3) = μ := by rw [hε]; field_simp
  have back3 : η / (r₀ ^ 2 * Ω ^ 2) = 1 := by rw [hη]; field_simp
  constructor
  · obtain ⟨x, P, hx, hP, h⟩ := exist η ε ((1 - δ) * (5 / 256) / ε) η0.le ε0 (small.trans (min_le_right _ _)) (le_of_eq (by field_simp)) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (by simp) (by simp [EuclideanSpace.inner_single_left]) (by simp; positivity)
    have g := pair_units r0 hΩ h
    rw [back1, back2, back3] at g
    refine ⟨fun t => r₀ • x (Ω * t), fun t => (r₀ * Ω) • P (Ω * t), ⟨?_, ?_, ?_⟩, ?_⟩
    rotate_left 3
    · have e : (1 - δ) * lifetime m r₀ = (1 - δ) * (5 / 256) / ε / Ω := by rw [← life]; field_simp
      rw [e]; exact g
    · simp only [mul_zero, hx]; rw [norm_smul, Real.norm_of_nonneg r0.le]; simp
    · simp only [mul_zero, hx, hP]; rw [inner_smul_left, inner_smul_right]; simp [EuclideanSpace.inner_single_left]
    · simp only [mul_zero, hP]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have : 0 ≤ c * massOf m * Ω := by rw [← hM]; positivity
      simpa using this
  · intro T hT x P st h t ht
    have g := pair_units (σ := r₀⁻¹) (τ := Ω⁻¹) (by positivity) (by positivity) h
    rw [unit, unit2, unit3] at g
    have s : StartsNear c η (fun t => r₀⁻¹ • x (Ω⁻¹ * t)) fun t => (r₀⁻¹ * Ω⁻¹) • P (Ω⁻¹ * t) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [mul_zero]; rw [norm_smul, st.x0, Real.norm_of_nonneg (by positivity)]; field_simp
      · simp only [mul_zero]; rw [inner_smul_left, inner_smul_right, st.xP]; simp
      · simp only [mul_zero]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have e : r₀⁻¹ * Ω⁻¹ * ‖P 0‖ - 1 = r₀⁻¹ * Ω⁻¹ * (‖P 0‖ - r₀ * Ω) := by field_simp
        have q := mul_le_mul_of_nonneg_left st.P0 (by positivity : 0 ≤ r₀⁻¹ * Ω⁻¹)
        rw [e, abs_mul, abs_of_pos (by positivity : 0 < r₀⁻¹ * Ω⁻¹)]
        refine q.trans (le_of_eq ?_)
        rw [← hM, ← ηr]; field_simp
    have tm : Ω * t ∈ Ico 0 (T / Ω⁻¹) := ⟨mul_nonneg hΩ.le ht.1, by rw [div_inv_eq_mul, mul_comm]; exact mul_lt_mul_of_pos_right ht.2 hΩ⟩
    have bT : ε * (T / Ω⁻¹) ≤ (1 - δ) * (5 / 256) := by
      rw [div_inv_eq_mul, ← life]
      have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ ε * Ω)
      calc _ = ε * Ω * T := by ring
        _ ≤ _ := this
        _ = _ := by ring
    obtain ⟨n1, n2, -⟩ := near η ε _ η0.le ε0 (small.trans (min_le_left _ _)) bT _ _ g s (Ω * t) tm
    have tt : Ω⁻¹ * (Ω * t) = t := by field_simp
    simp only [tt] at n1 n2
    have yy : 1 - 256 / 5 * ε * (Ω * t) = 1 - t / lifetime m r₀ := by
      have : 256 / 5 * ε * Ω = 1 / lifetime m r₀ := by rw [eq_div_iff L0.ne']; linear_combination 256 / 5 * life
      linear_combination -t * this
    rw [yy, norm_smul, norm_inv, Real.norm_of_nonneg r0.le] at n1
    have Cσ : C * ((η + ε) * r₀) ≤ C * (M + m 0 * m 1 * √M) := mul_le_mul_of_nonneg_left σr C0.le
    constructor
    · have k := mul_le_mul_of_nonneg_left n1 r0.le
      rw [← abs_of_pos r0, ← abs_mul, abs_of_pos r0, mul_sub, ← mul_assoc, mul_inv_cancel₀ r0.ne', one_mul] at k
      calc _ ≤ _ := k
        _ = C * ((η + ε) * r₀) := by ring
        _ ≤ _ := Cσ
    · rw [inner_smul_left, inner_smul_right, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, mul_inv, inv_inv] at n2
      have k := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ r₀ * Ω)
      have e : r₀ * Ω * |(starRingEnd ℝ) r₀⁻¹ * (r₀⁻¹ * Ω⁻¹ * ⟪x t, P t⟫_ℝ) * (r₀ * ‖x t‖⁻¹)| = |⟪x t, P t⟫_ℝ * ‖x t‖⁻¹| := by
        have ab : ∀ c : ℝ, r₀ * Ω * |c| = |r₀ * Ω * c| := fun c => by rw [abs_mul, abs_of_pos (by positivity : 0 < r₀ * Ω)]
        rw [ab]; congr 1; simp; field_simp
      rw [e] at k
      calc _ ≤ _ := k
        _ = C * ((η + ε) * r₀) * Ω := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right Cσ hΩ.le

end RH.PairWaves

end

#print axioms RH.PairWaves.pair_slow
#print axioms RH.PairWaves.pair_start
#print axioms RH.PairWaves.pair_near
#print axioms RH.PairWaves.pair_exist
#print axioms RH.PairWaves.pair_law_units
#print axioms RH.PairWaves.pair_spirals
