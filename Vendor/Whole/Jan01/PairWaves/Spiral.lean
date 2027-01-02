import Vendor.Whole.Jan01.PairWaves.Fall
import Vendor.Whole.Jan01.PairWaves.Inspiral
import Vendor.Whole.Jan01.ShrinkingPair.LimitEnds

/-!
# Two bodies in the tide of their own field spiral together

Tom, 2027-01-01: "Derive it". `Inspiral.lean` shrinks the orbit by taking the energy of the wave from it, and puts in that it stays a circle. Here nothing is taken from the orbit by hand. The two bodies move by Newton's force and by the tide of their own field, `ownPull`, and that the orbit stays a circle and shrinks at that rate is the theorem.

**The tide.** `(2/5)` of the fifth change of their second moment without its trace. `OwnTide.lean` derives it from the field that they send out, for Kepler's pair at every size (`own_pull`), and it is the work of `Reaction.lean`. The fifth change is taken by Newton's law at the present places and velocities (`fifth`, `kepler_fifth`), so the law is an equation of the second order.

* `tide_drag`: on the line between the two the tide is a drag, `tideA` along the line and `tideB` along the velocity. **`d_turn2`**, **`turn2_pos`**: only the second turns the angular momentum down, by its own size, and never to nothing.
* `falls_slow`: the four numbers of a motion obey the equations of `Fall.lean`. **`falls_near`**: so from a circle it keeps to a circle. **`falls_exist`**: there are such motions, for longer than any part `1 − δ` of the fall (`RH.ShrinkingPair.LimitEnds.longest`).
* `law_units`, `falls_units`: the strength of the tide is a matter of units; for a wide pair it is small. `spirals_line`, `line_spirals`: two bodies, and the line between them.
* **`bodies_spiral`**: for all masses, every `δ > 0` and every circle of a size `r₀ ≥ R`: a motion of the two bodies exists for more than `(1 − δ) S`, `S = lifetime m r₀`, and every such motion has, up to `(1 − δ) S`, the distance `r₀ (1 − t/S)^(1/4)` up to `C Ω`, and a speed along the line of at most `C Ω²`.

**What it teaches.** The energy argument is right, and why: what the tide feeds into the swing of the orbit it takes back in the same turn. What it takes from the angular momentum it keeps.

**Put in.** Of the bodies' own field only Newton's pull and the leading part of its odd half are in the law. The even half has more: corrections of the relative size `1/r`, which are larger than the tide and turn with time, so they take no energy at their order. They are not here, and neither is the part `(Ω r)²` of the tide that `own_pull` leaves over. Since done: `PairLaw.lean` has the first of them, `PairFall.lean` and `PairMotion.lean` have the spiral with it in the law, and `AnyFall.lean` with any of them.
**What it is not.** The last part `δ` of the fall, and the merger. Orbits that start as ellipses.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology RH.ShrinkingPair RH.ColeyProblems
open scoped InnerProductSpace

/-! ## 1. The law -/

/-- What the tide does along the line between the two, for the mass `M`. -/
def tideA (M : ℝ) (x v : E3) : ℝ := 2 / 5 * (M * ‖x‖⁻¹ ^ 3) * ⟪x, v⟫_ℝ * (8 / 3 * (M * ‖x‖⁻¹ ^ 3) + 72 * (‖v‖ ^ 2 * ‖x‖⁻¹ ^ 2) - 100 * (⟪x, v⟫_ℝ ^ 2 * ‖x‖⁻¹ ^ 4))

/-- What it does along the velocity. -/
def tideB (M : ℝ) (x v : E3) : ℝ := 2 / 5 * (M * ‖x‖⁻¹ ^ 3) * (8 * (M * ‖x‖⁻¹) - 24 * ‖v‖ ^ 2 + 60 * (⟪x, v⟫_ℝ ^ 2 * ‖x‖⁻¹ ^ 2))

/-- **Newton's pull and the tide of the strength `μ`.** -/
def fallLaw (M μ : ℝ) (x v : E3) : E3 := -(M * ‖x‖⁻¹ ^ 3) • x + μ • (tideA M x v • x + tideB M x v • v)

/-- A motion under this law, up to the time `T`. -/
structure Falls (M μ T : ℝ) (x v : ℝ → E3) : Prop where
  ne : ∀ t ∈ Ico 0 T, x t ≠ 0
  dx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v t) (Ici 0) t
  dv : ∀ t ∈ Ico 0 T, HasDerivWithinAt v (fallLaw M μ (x t) (v t)) (Ici 0) t

/-- From a circle of the size 1, in the units in which its mass is 1. -/
structure Starts (x v : ℝ → E3) : Prop where
  x0 : ‖x 0‖ = 1
  v0 : ‖v 0‖ = 1
  xv : ⟪x 0, v 0⟫_ℝ = 0

/-! ## 2. The four numbers of a motion -/

/-- The square of the angular momentum. -/
def turn2 (x v : E3) : ℝ := ‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2

theorem turn2_nonneg (x v : E3) : 0 ≤ turn2 x v := by
  have h := abs_real_inner_le_norm x v
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at h2
  unfold turn2; linarith

section numbers
variable {ε T : ℝ} {x v : ℝ → E3}

theorem d_inner (h : Falls 1 ε T x v) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => ‖x t‖ ^ 2) (2 * ⟪x t, v t⟫_ℝ) (Ici 0) t ∧
      HasDerivWithinAt (fun t => ⟪x t, v t⟫_ℝ) (‖v t‖ ^ 2 - ‖x t‖⁻¹ + ε * (tideA 1 (x t) (v t) * ‖x t‖ ^ 2 + tideB 1 (x t) (v t) * ⟪x t, v t⟫_ℝ)) (Ici 0) t ∧
      HasDerivWithinAt (fun t => ‖v t‖ ^ 2) (2 * (-(‖x t‖⁻¹ ^ 3 * ⟪x t, v t⟫_ℝ) + ε * (tideA 1 (x t) (v t) * ⟪x t, v t⟫_ℝ + tideB 1 (x t) (v t) * ‖v t‖ ^ 2))) (Ici 0) t := by
  have hx := h.dx t ht; have hv := h.dv t ht
  have n0 : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t ht)
  refine ⟨hx.norm_sq, (hx.inner ℝ hv).congr_deriv ?_, hv.norm_sq.congr_deriv ?_⟩
  · simp only [fallLaw, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp; ring
  · simp only [fallLaw, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (v t) (x t)]
    ring

/-- **The drag turns the angular momentum down by its own size.** -/
theorem d_turn2 (h : Falls 1 ε T x v) {t : ℝ} (ht : t ∈ Ico 0 T) : HasDerivWithinAt (fun t => turn2 (x t) (v t)) (2 * ε * tideB 1 (x t) (v t) * turn2 (x t) (v t)) (Ici 0) t := by
  obtain ⟨d1, d2, d3⟩ := d_inner h ht
  have n0 : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t ht)
  refine ((d1.fun_mul d3).fun_sub (d2.fun_pow 2)).congr_deriv ?_
  unfold turn2; push_cast
  field_simp; ring

theorem falls_cont (h : Falls 1 ε T x v) {τ : ℝ} (hτ : τ < T) : ContinuousOn x (Icc 0 τ) ∧ ContinuousOn v (Icc 0 τ) :=
  ⟨fun t ht => ((h.dx t ⟨ht.1, ht.2.trans_lt hτ⟩).continuousWithinAt).mono fun _ hu => hu.1, fun t ht => ((h.dv t ⟨ht.1, ht.2.trans_lt hτ⟩).continuousWithinAt).mono fun _ hu => hu.1⟩

/-- **The angular momentum is never used up** in a finite time in which the two do not meet. -/
theorem turn2_pos (h : Falls 1 ε T x v) (s : Starts x v) {t : ℝ} (ht : t ∈ Ico 0 T) : 0 < turn2 (x t) (v t) := by
  obtain ⟨cx, cv⟩ := falls_cont h ht.2
  have nx : ∀ u ∈ Icc 0 t, ‖x u‖ ≠ 0 := fun u hu => norm_ne_zero_iff.2 (h.ne u ⟨hu.1, hu.2.trans_lt ht.2⟩)
  have cB : ContinuousOn (fun u => 2 * ε * tideB 1 (x u) (v u)) (Icc 0 t) := by
    have c1 : ContinuousOn (fun u => ‖x u‖⁻¹) (Icc 0 t) := cx.norm.inv₀ nx
    have c2 : ContinuousOn (fun u => ⟪x u, v u⟫_ℝ) (Icc 0 t) := cx.inner cv
    have c3 := cv.norm
    unfold tideB; fun_prop
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cB
  have s0 : turn2 (x 0) (v 0) = 1 := by rw [turn2, s.x0, s.v0, s.xv]; norm_num
  have d : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun u => turn2 (x u) (v u) * Real.exp (K * u)) ((2 * ε * tideB 1 (x u) (v u) + K) * turn2 (x u) (v u) * Real.exp (K * u)) (Ici 0) u := fun u hu => by
    have e : HasDerivWithinAt (fun u : ℝ => Real.exp (K * u)) (Real.exp (K * u) * K) (Ici 0) u := by
      have l : HasDerivAt (fun u : ℝ => K * u) K u := by simpa using (hasDerivAt_id u).const_mul K
      exact l.exp.hasDerivWithinAt
    exact ((d_turn2 h ⟨hu.1, hu.2.trans_lt ht.2⟩).fun_mul e).congr_deriv (by ring)
  have m := image_le_of_deriv_right_le_deriv_boundary (f := fun _ => (1 : ℝ)) (f' := fun _ => 0) (B := fun u => turn2 (x u) (v u) * Real.exp (K * u)) (a := 0) (b := t) continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (by simp [s0]) (fun u hu => ((d u hu).continuousWithinAt).mono fun w hw => hw.1) (fun u hu => (d u (Ico_subset_Icc_self hu)).mono (Ici_subset_Ici.2 hu.1))
    (fun u hu => mul_nonneg (mul_nonneg (by have := (abs_le.1 (hK u (Ico_subset_Icc_self hu))).1; linarith) (turn2_nonneg _ _)) (Real.exp_pos _).le) (right_mem_Icc.2 ht.1)
  by_contra c; push Not at c
  have := mul_nonpos_of_nonpos_of_nonneg c (Real.exp_pos (K * t)).le
  linarith

/-- **The four numbers of a motion follow their equations.** -/
theorem falls_slow (h : Falls 1 ε T x v) (s : Starts x v) :
    Slow ε T (fun t => ‖x t‖⁻¹) (fun t => ⟪x t, v t⟫_ℝ * ‖x t‖⁻¹) (fun t => √(turn2 (x t) (v t))) (fun t => (√(turn2 (x t) (v t)))⁻¹) := by
  have dk : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ‖x t‖⁻¹) (-((‖x t‖⁻¹) ^ 2 * (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹))) (Ici 0) t := fun t ht =>
    (hasDeriv_inv_norm (h.dx t ht) (h.ne t ht)).congr_deriv (by ring)
  have pos : ∀ t ∈ Ico 0 T, 0 < √(turn2 (x t) (v t)) := fun t ht => Real.sqrt_pos.2 (turn2_pos h s ht)
  have sq : ∀ t ∈ Ico 0 T, √(turn2 (x t) (v t)) ^ 2 = turn2 (x t) (v t) := fun t _ => Real.sq_sqrt (turn2_nonneg _ _)
  have bB : ∀ t ∈ Ico 0 T, tideB 1 (x t) (v t) = dragB ‖x t‖⁻¹ √(turn2 (x t) (v t)) (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹) := fun t ht => by
    have n0 : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t ht)
    rw [dragB, sq t ht, tideB, turn2]; field_simp; ring
  have bA : ∀ t ∈ Ico 0 T, tideA 1 (x t) (v t) * ‖x t‖ + tideB 1 (x t) (v t) * (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹) = dragA ‖x t‖⁻¹ √(turn2 (x t) (v t)) (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹) * (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹) := fun t ht => by
    have n0 : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t ht)
    rw [dragA, ← bB t ht, sq t ht, tideA, turn2]; field_simp; ring
  refine ⟨dk, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ⟨pos t ht, mul_inv_cancel₀ (pos t ht).ne'⟩, by simp [s.x0], by simp [s.xv], ?_, ?_⟩
  · have n0 : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne t ht)
    have L0 := (pos t ht).ne'
    refine ((d_inner h ht).2.1.fun_mul (dk t ht)).congr_deriv ?_
    rw [← bA t ht]
    have e : ∀ l : ℝ, l ≠ 0 → l ^ 2 = turn2 (x t) (v t) → ‖x t‖⁻¹ ^ 2 * l * (l * ‖x t‖⁻¹ - l⁻¹) = ‖x t‖⁻¹ ^ 3 * turn2 (x t) (v t) - ‖x t‖⁻¹ ^ 2 := fun l l0 hl => by
      rw [← hl]; field_simp
    rw [e _ L0 (sq t ht), turn2]; field_simp; ring
  · refine ((d_turn2 h ht).sqrt (turn2_pos h s ht).ne').congr_deriv ?_
    rw [← bB t ht]
    have L0 := (pos t ht).ne'
    rw [div_eq_iff (by positivity)]
    linear_combination (-(2 * ε * tideB 1 (x t) (v t))) * sq t ht
  · refine (((d_turn2 h ht).sqrt (turn2_pos h s ht).ne').fun_inv (pos t ht).ne').congr_deriv ?_
    rw [← bB t ht]
    have L0 := (pos t ht).ne'
    field_simp
    linear_combination (ε * tideB 1 (x t) (v t)) * sq t ht
  · simp [turn2, s.x0, s.v0, s.xv]
  · simp [turn2, s.x0, s.v0, s.xv]
end numbers

/-! ## 3. Near a circle for the whole fall -/

/-- The size from the angular momentum. -/
theorem size_near {C ε δ y l k i : ℝ} (hδ : 0 < δ) (k0 : 0 < k) (l0 : 0 < l) (hi : l * i = 1) (l2 : l ≤ 2) (hw : |l * k - i| ≤ C * ε) (hs : C * ε ≤ 1 / 4) (h8 : |l ^ 8 - y| ≤ C * ε) (hy : δ ≤ y) (hy1 : y ≤ 1) (hl : δ / 2 ≤ l ^ 8) :
    |k⁻¹ - y ^ (1 / 4 : ℝ)| ≤ (16 * C + C / δ ^ 3) * ε ∧ δ / 256 ≤ k⁻¹ ∧ k⁻¹ ≤ 8 := by
  have y0 : 0 < y := hδ.trans_le hy
  -- the size against the square of the angular momentum
  have z : l ^ 2 * k = 1 + l * (l * k - i) := by linear_combination hi
  have lw : |l * (l * k - i)| ≤ 2 * (C * ε) := by rw [abs_mul, abs_of_pos l0]; exact mul_le_mul l2 hw (abs_nonneg _) two_pos.le
  have lw' := abs_le.1 lw
  have r0 : 0 < k⁻¹ := inv_pos.2 k0
  have e1 : k⁻¹ * (1 + l * (l * k - i)) = l ^ 2 := by rw [← z]; field_simp
  have l4 : l ^ 2 ≤ 4 := by nlinarith
  have r8 : k⁻¹ ≤ 8 := by
    have : k⁻¹ * (1 / 2) ≤ k⁻¹ * (1 + l * (l * k - i)) := mul_le_mul_of_nonneg_left (by linarith [lw'.1]) r0.le
    linarith
  have d1 : |k⁻¹ - l ^ 2| ≤ 16 * C * ε := by
    have : k⁻¹ - l ^ 2 = -(k⁻¹ * (l * (l * k - i))) := by rw [← e1]; ring
    rw [this, abs_neg, abs_mul, abs_of_pos r0]
    exact (mul_le_mul r8 lw (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  -- the fourth root
  set b := y ^ (1 / 4 : ℝ) with hb
  have b0 : 0 < b := Real.rpow_pos_of_pos y0 _
  have b4 : b ^ 4 = y := by rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul y0.le]; norm_num
  have b1 : b ≤ 1 := Real.rpow_le_one y0.le hy1 (by norm_num)
  have bd : δ ≤ b := by
    have : b ^ 4 ≤ b := by
      calc b ^ 4 ≤ b ^ 1 := pow_le_pow_of_le_one b0.le b1 (by norm_num)
        _ = b := pow_one b
    linarith
  have d2 : |l ^ 2 - b| ≤ C / δ ^ 3 * ε := by
    have f : (l ^ 2 - b) * ((l ^ 2) ^ 3 + (l ^ 2) ^ 2 * b + l ^ 2 * b ^ 2 + b ^ 3) = l ^ 8 - y := by rw [← b4]; ring
    have g : δ ^ 3 ≤ (l ^ 2) ^ 3 + (l ^ 2) ^ 2 * b + l ^ 2 * b ^ 2 + b ^ 3 := by
      have := pow_le_pow_left₀ hδ.le bd 3
      have : 0 ≤ (l ^ 2) ^ 3 + (l ^ 2) ^ 2 * b + l ^ 2 * b ^ 2 := by positivity
      linarith
    have h := congrArg abs f
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) g)] at h
    have h3 := mul_le_mul_of_nonneg_left g (abs_nonneg (l ^ 2 - b))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_, r8⟩
  · have := abs_sub_le k⁻¹ (l ^ 2) b
    calc _ ≤ _ := this
      _ ≤ 16 * C * ε + C / δ ^ 3 * ε := add_le_add d1 d2
      _ = _ := by ring
  · have l6 : l ^ 8 ≤ l ^ 2 * 64 := by
      have : l ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ l0.le l2 6
      calc l ^ 8 = l ^ 2 * l ^ 6 := by ring
        _ ≤ l ^ 2 * 2 ^ 6 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by norm_num
    have : k⁻¹ * (1 + l * (l * k - i)) ≤ k⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith [lw'.2]) r0.le
    linarith

/-- **Every motion from the circle keeps to a circle that shrinks as the energy asks**, for the whole of its fall but the last part. -/
theorem falls_near {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε T : ℝ, 0 < ε → ε ≤ ε₀ → ε * T ≤ (1 - δ) * (5 / 256) → ∀ x v : ℝ → E3, Falls 1 ε T x v → Starts x v →
    ∀ t ∈ Ico 0 T, |‖x t‖ - (1 - 256 / 5 * ε * t) ^ (1 / 4 : ℝ)| ≤ C * ε ∧ |⟪x t, v t⟫_ℝ * ‖x t‖⁻¹| ≤ C * ε ∧ δ / 256 ≤ ‖x t‖ ∧ ‖x t‖ ≤ 8 ∧ ‖v t‖ ≤ 1 + 512 / δ := by
  obtain ⟨C, ε₀, C0, e00, H⟩ := slow_near hδ hδ1
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C + 2 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; linarith
  have KC : C ≤ K := by rw [hK]; linarith
  refine ⟨16 * K + K / δ ^ 3, min ε₀ (1 / (4 * K)), by positivity, by positivity, fun ε T e0 he hT x v h s t ht => ?_⟩
  have he1 := he.trans (min_le_left _ _)
  have he2 : K * ε ≤ 1 / 4 := by have := he.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have S := falls_slow h s
  obtain ⟨a1, a2, a3, a4⟩ := H ε T e0 he1 hT _ _ _ _ S t ht
  obtain ⟨l0, li⟩ := S.inv t ht
  have n0 : 0 < ‖x t‖ := norm_pos_iff.2 (h.ne t ht)
  unfold above at a1
  have K2 : 2 * C * ε ^ 2 ≤ (K * ε) ^ 2 := by
    rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _); rw [hK]; nlinarith
  have Ke : 0 ≤ K * ε := by positivity
  have pb : |⟪x t, v t⟫_ℝ * ‖x t‖⁻¹| ≤ K * ε := abs_le_of_sq_le_sq (by linarith [sq_nonneg (√(turn2 (x t) (v t)) * ‖x t‖⁻¹ - (√(turn2 (x t) (v t)))⁻¹)]) Ke
  have wb : |√(turn2 (x t) (v t)) * ‖x t‖⁻¹ - (√(turn2 (x t) (v t)))⁻¹| ≤ K * ε := abs_le_of_sq_le_sq (by linarith [sq_nonneg (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹)]) Ke
  have tT : ε * t ≤ (1 - δ) * (5 / 256) := (mul_le_mul_of_nonneg_left ht.2.le e0.le).trans hT
  have t0 : 0 ≤ ε * t := mul_nonneg e0.le ht.1
  have q := size_near hδ (inv_pos.2 n0) l0 li a4 wb he2 (a2.trans (mul_le_mul_of_nonneg_right KC e0.le)) (by linarith) (by linarith) a3
  rw [inv_inv] at q
  refine ⟨q.1, pb.trans (mul_le_mul_of_nonneg_right ?_ e0.le), q.2.1, q.2.2, ?_⟩
  · have : 0 ≤ K / δ ^ 3 := by positivity
    linarith
  · have v2 : ‖v t‖ ^ 2 = (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹) ^ 2 + (√(turn2 (x t) (v t)) * ‖x t‖⁻¹) ^ 2 := by
      rw [mul_pow √_, Real.sq_sqrt (turn2_nonneg _ _), turn2]; field_simp; ring
    have kb : ‖x t‖⁻¹ ≤ 256 / δ := by rw [inv_le_comm₀ n0 (by positivity), inv_div]; exact q.2.1
    have lk : √(turn2 (x t) (v t)) * ‖x t‖⁻¹ ≤ 512 / δ := (mul_le_mul a4 kb (inv_pos.2 n0).le two_pos.le).trans (le_of_eq (by ring))
    have lk0 : 0 ≤ √(turn2 (x t) (v t)) * ‖x t‖⁻¹ := by positivity
    have p1 : (⟪x t, v t⟫_ℝ * ‖x t‖⁻¹) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (pb.trans (he2.trans (by norm_num : (1 : ℝ) / 4 ≤ 1))) 2
      rwa [sq_abs, one_pow] at this
    have l2 := pow_le_pow_left₀ lk0 lk 2
    have d0 : 0 < 512 / δ := by positivity
    exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

/-! ## 4. There are such motions -/

/-- The law, on places and velocities together. -/
def both (ε : ℝ) (z : E3 × E3) : E3 × E3 := (z.2, fallLaw 1 ε z.1 z.2)

theorem both_smooth (ε : ℝ) {z : E3 × E3} (hz : z.1 ≠ 0) : ContDiffAt ℝ 1 (both ε) z := by
  have n : ContDiffAt ℝ 1 (fun z : E3 × E3 => ‖z.1‖⁻¹) z := (contDiffAt_fst.norm ℝ hz).inv (norm_ne_zero_iff.2 hz)
  have i : ContDiffAt ℝ 1 (fun z : E3 × E3 => ⟪z.1, z.2⟫_ℝ) z := contDiffAt_fst.inner ℝ contDiffAt_snd
  have w : ContDiffAt ℝ 1 (fun z : E3 × E3 => ‖z.2‖ ^ 2) z := contDiffAt_snd.norm_sq ℝ
  have A : ContDiffAt ℝ 1 (fun z : E3 × E3 => tideA 1 z.1 z.2) z := by unfold tideA; fun_prop
  have B : ContDiffAt ℝ 1 (fun z : E3 × E3 => tideB 1 z.1 z.2) z := by unfold tideB; fun_prop
  have c : ContDiffAt ℝ 1 (fun z : E3 × E3 => -((1 : ℝ) * ‖z.1‖⁻¹ ^ 3)) z := (contDiffAt_const.mul (n.pow 3)).neg
  have s1 : ContDiffAt ℝ 1 (fun z : E3 × E3 => tideA 1 z.1 z.2 • z.1) z := A.smul contDiffAt_fst
  have s2 : ContDiffAt ℝ 1 (fun z : E3 × E3 => tideB 1 z.1 z.2 • z.2) z := B.smul contDiffAt_snd
  have s3 : ContDiffAt ℝ 1 (fun z : E3 × E3 => ε • (tideA 1 z.1 z.2 • z.1 + tideB 1 z.1 z.2 • z.2)) z := (s1.add s2).const_smul ε
  have s4 : ContDiffAt ℝ 1 (fun z : E3 × E3 => -((1 : ℝ) * ‖z.1‖⁻¹ ^ 3) • z.1) z := c.smul contDiffAt_fst
  exact contDiffAt_snd.prodMk (s4.add s3)

/-- **From every circle of the size 1 there is a motion for the whole of its fall but the last part.** -/
theorem falls_exist {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ x₀ v₀ : E3, ‖x₀‖ = 1 → ‖v₀‖ = 1 → ⟪x₀, v₀⟫_ℝ = 0 →
    ∃ T : ℝ, (1 - δ) * (5 / 256) < ε * T ∧ ∃ x v : ℝ → E3, x 0 = x₀ ∧ v 0 = v₀ ∧ Falls 1 ε T x v := by
  obtain ⟨C, ε₀, -, e00, H⟩ := falls_near hδ hδ1
  refine ⟨ε₀, e00, fun ε e0 he x₀ v₀ hx hv hxv => ?_⟩
  have x00 : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have oU : IsOpen {z : E3 × E3 | z.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have toF : ∀ {T : ℝ} {f : ℝ → E3 × E3}, LimitEnds.Runs (both ε) {z | z.1 ≠ 0} T f → Falls 1 ε T (fun t => (f t).1) fun t => (f t).2 := fun hf =>
    ⟨fun t ht => (hf t ht).1, fun t ht => (hf t ht).2.fst, fun t ht => (hf t ht).2.snd⟩
  rcases LimitEnds.longest oU (fun z hz => both_smooth ε hz) (z := (x₀, v₀)) x00 with ⟨f, f0, hf⟩ | ⟨T, T0, f, f0, hf, hn⟩
  · refine ⟨((1 - δ) * (5 / 256) + 1) / ε, by rw [mul_div_cancel₀ _ e0.ne']; linarith, fun t => (f t).1, fun t => (f t).2, congrArg Prod.fst f0, congrArg Prod.snd f0, toF (hf _)⟩
  · by_cases hT : (1 - δ) * (5 / 256) < ε * T
    · exact ⟨T, hT, fun t => (f t).1, fun t => (f t).2, congrArg Prod.fst f0, congrArg Prod.snd f0, toF hf⟩
    · exfalso
      push Not at hT
      have near := H ε T e0 he hT _ _ (toF hf) ⟨by show ‖(f 0).1‖ = 1; rw [f0]; exact hx, by show ‖(f 0).2‖ = 1; rw [f0]; exact hv, by show ⟪(f 0).1, (f 0).2⟫_ℝ = 0; rw [f0]; exact hxv⟩
      -- the motion stays in a compact set of places that are not 0
      set K : Set (E3 × E3) := {z | δ / 256 ≤ ‖z.1‖} ∩ Metric.closedBall 0 (8 + (1 + 512 / δ)) with hK
      have cK : IsCompact K := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const (continuous_fst.norm))
      have inK : ∀ t ∈ Ico 0 T, f t ∈ K := fun t ht => by
        obtain ⟨-, -, a, b, c⟩ := near t ht
        refine ⟨a, mem_closedBall_zero_iff.2 ?_⟩
        rw [Prod.norm_def]
        have : 0 < 512 / δ := by positivity
        exact max_le (b.trans (by linarith)) (c.trans (by linarith))
      have KU : ∀ z ∈ K, z.1 ≠ 0 := fun z hz => norm_ne_zero_iff.1 (ne_of_gt (lt_of_lt_of_le (by positivity) hz.1))
      obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn (f := both ε) fun z hz => (both_smooth ε (KU z hz)).continuousAt.continuousWithinAt
      have lip : LipschitzOnWith (Real.toNNReal |B|) f (Ioo 0 T) :=
        (convex_Ioo 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := fun t => both ε (f t)) (fun t ht => (hf t ⟨ht.1.le, ht.2⟩).2.mono fun y hy => hy.1.le)
          fun t ht => NNReal.coe_le_coe.1 (by rw [coe_nnnorm, Real.coe_toNNReal _ (abs_nonneg B)]; exact (hB _ (inK t ⟨ht.1.le, ht.2⟩)).trans (le_abs_self B))
      have cau : Cauchy (map f (𝓝[<] T)) := (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le lip.uniformContinuousOn (le_principal_iff.2 (Ioo_mem_nhdsLT T0))
      obtain ⟨w, hw⟩ := CompleteSpace.complete cau
      refine hn ⟨w, KU w (cK.isClosed.mem_of_tendsto hw ?_), hw⟩
      filter_upwards [Ioo_mem_nhdsLT T0] with t ht using inK t ⟨ht.1.le, ht.2⟩

/-! ## 5. Other units -/

/-- **The law in other units**: lengths `σ` times as large, times `τ` times as short. -/
theorem law_units {M μ σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x v : E3) : fallLaw (σ ^ 3 * τ ^ 2 * M) (μ / (σ ^ 2 * τ ^ 3)) (σ • x) ((σ * τ) • v) = (σ * τ ^ 2) • fallLaw M μ x v := by
  have n1 : ‖σ • x‖⁻¹ = σ⁻¹ * ‖x‖⁻¹ := by rw [norm_smul, Real.norm_of_nonneg hσ.le, mul_inv]
  have n2 : ‖(σ * τ) • v‖ = σ * τ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have i : ⟪σ • x, (σ * τ) • v⟫_ℝ = σ ^ 2 * τ * ⟪x, v⟫_ℝ := by rw [inner_smul_left, inner_smul_right]; simp; ring
  have a : tideA (σ ^ 3 * τ ^ 2 * M) (σ • x) ((σ * τ) • v) = σ ^ 2 * τ ^ 5 * tideA M x v := by rw [tideA, tideA, n1, n2, i]; field_simp
  have b : tideB (σ ^ 3 * τ ^ 2 * M) (σ • x) ((σ * τ) • v) = σ ^ 2 * τ ^ 4 * tideB M x v := by rw [tideB, tideB, n1, n2, i]; field_simp
  rw [fallLaw, fallLaw, a, b, n1]
  simp only [smul_add, smul_smul]
  congr 1
  · congr 1; field_simp
  · congr 1
    · congr 1; field_simp
    · congr 1; field_simp

theorem falls_units {M μ T σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {x v : ℝ → E3} (h : Falls M μ T x v) :
    Falls (σ ^ 3 * τ ^ 2 * M) (μ / (σ ^ 2 * τ ^ 3)) (T / τ) (fun t => σ • x (τ * t)) fun t => (σ * τ) • v (τ * t) := by
  have mem : ∀ {t}, t ∈ Ico 0 (T / τ) → τ * t ∈ Ico 0 T := fun ht => ⟨mul_nonneg hτ.le ht.1, by have := ht.2; rw [lt_div_iff₀ hτ] at this; linarith⟩
  have d : ∀ {g : ℝ → E3} {g' : E3} {t : ℝ}, HasDerivWithinAt g g' (Ici 0) (τ * t) → HasDerivWithinAt (fun t => g (τ * t)) (τ • g') (Ici 0) t := fun {g g' t} hg => by
    have l : HasDerivWithinAt (fun t : ℝ => τ * t) τ (Ici 0) t := by simpa using ((hasDerivAt_id t).const_mul τ).hasDerivWithinAt
    exact HasDerivWithinAt.scomp t hg l fun u hu => mul_nonneg hτ.le hu
  refine ⟨fun t ht => smul_ne_zero hσ.ne' (h.ne _ (mem ht)), fun t ht => ?_, fun t ht => ?_⟩
  · exact ((d (h.dx _ (mem ht))).const_smul σ).congr_deriv (by rw [smul_smul])
  · refine ((d (h.dv _ (mem ht))).const_smul (σ * τ)).congr_deriv ?_
    rw [law_units hσ hτ, smul_smul]; congr 1; ring

/-! ## 6. The two bodies -/

/-- **The fifth change of `x_i x_j` along Newton's motion** under the pull of the mass `M` (`kepler_fifth`). -/
def fifth (M : ℝ) (x v : E3) (i j : Fin 3) : ℝ :=
  60 * (M * ‖x‖⁻¹ ^ 3) * ⟪x, v⟫_ℝ * ‖x‖⁻¹ ^ 2 * (v i * v j) + (-8 * (M * ‖x‖⁻¹ ^ 3) ^ 2 + 24 * (M * ‖x‖⁻¹ ^ 3) * ‖v‖ ^ 2 * ‖x‖⁻¹ ^ 2 - 120 * (M * ‖x‖⁻¹ ^ 3) * ⟪x, v⟫_ℝ ^ 2 * ‖x‖⁻¹ ^ 4) * (x i * v j + v i * x j)
    + (-90 * (M * ‖x‖⁻¹ ^ 3) * ⟪x, v⟫_ℝ * ‖v‖ ^ 2 * ‖x‖⁻¹ ^ 4 + 210 * (M * ‖x‖⁻¹ ^ 3) * ⟪x, v⟫_ℝ ^ 3 * ‖x‖⁻¹ ^ 6) * (x i * x j)

/-- **The pull of a tide** `(2/5)(F_ij − ⅓ δ_ij F_kk)` at the place `y`. -/
def tidePull (F : Fin 3 → Fin 3 → ℝ) (y : E3) : E3 := WithLp.toLp 2 fun i => -(2 / 5) * ((∑ j, F i j * y j) - (∑ k, F k k) / 3 * y i)

theorem tidePull_sub (F : Fin 3 → Fin 3 → ℝ) (y z : E3) : tidePull F (y - z) = tidePull F y - tidePull F z := by
  ext i; simp only [tidePull, PiLp.sub_apply, Fin.sum_univ_three]; ring

theorem tidePull_smul (F : Fin 3 → Fin 3 → ℝ) (c : ℝ) (y : E3) : tidePull F (c • y) = c • tidePull F y := by
  ext i; simp only [tidePull, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

/-- **The tide of the pair's own fifth moment on the line between the two** is the drag. -/
theorem tide_drag {M μ : ℝ} {x v : E3} (hx : x ≠ 0) : tidePull (fun i j => μ * fifth M x v i j) x = μ • (tideA M x v • x + tideB M x v • v) := by
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have s1 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq]
  have s2 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq]
  have s3 : x 0 * v 0 + x 1 * v 1 + x 2 * v 2 = ⟪x, v⟫_ℝ := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have row : ∀ (a b c : ℝ) (i : Fin 3), ∑ j, μ * (a * (v i * v j) + b * (x i * v j + v i * x j) + c * (x i * x j)) * x j = μ * (a * v i * ⟪x, v⟫_ℝ + b * (x i * ⟪x, v⟫_ℝ + v i * ‖x‖ ^ 2) + c * x i * ‖x‖ ^ 2) := fun a b c i => by
    rw [Fin.sum_univ_three, ← s1, ← s3]; ring
  have tr : ∀ (a b c : ℝ), ∑ k, μ * (a * (v k * v k) + b * (x k * v k + v k * x k) + c * (x k * x k)) = μ * (a * ‖v‖ ^ 2 + 2 * b * ⟪x, v⟫_ℝ + c * ‖x‖ ^ 2) := fun a b c => by
    rw [Fin.sum_univ_three, ← s1, ← s2, ← s3]; ring
  ext i
  simp only [tidePull, fifth, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [row, tr, tideA, tideB]
  field_simp; ring

variable {m : Fin 2 → ℝ}

/-- **The tide of their own field on the two bodies**, at the place `y`: that of the fifth change of their second moment about the centre (`RH.PairWaves.own_tide`), the change taken by Newton's law. -/
def ownPull (m : Fin 2 → ℝ) (q v : Fin 2 → E3) : E3 → E3 := tidePull fun i j => m 0 * m 1 / (m 0 + m 1) * fifth (m 0 + m 1) (q 0 - q 1) (v 0 - v 1) i j

/-- **Two bodies that move by Newton's force and the tide of their own field**, up to the time `T`. -/
structure Spirals (m : Fin 2 → ℝ) (T : ℝ) (q v : ℝ → Fin 2 → E3) : Prop where
  apart : ∀ t ∈ Ico 0 T, q t 0 ≠ q t 1
  dq : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (v t) (Ici 0) t
  dv : ∀ t ∈ Ico 0 T, HasDerivWithinAt v (fun a => accel m (q t) a + ownPull m (q t) (v t) (q t a)) (Ici 0) t

/-- They start as Kepler's pair at the distance `r`. -/
def OnCircle (m : Fin 2 → ℝ) (r Ω : ℝ) (q v : ℝ → Fin 2 → E3) : Prop := q 0 = body m r Ω 0 ∧ v 0 = fun a => arm m r a • dir' Ω 0

theorem accel_two (m : Fin 2 → ℝ) (q : Fin 2 → E3) : accel m q 0 = -(m 1 * ‖q 0 - q 1‖⁻¹ ^ 3) • (q 0 - q 1) ∧ accel m q 1 = (m 0 * ‖q 0 - q 1‖⁻¹ ^ 3) • (q 0 - q 1) := by
  constructor
  · rw [accel, Fin.sum_univ_two, if_pos rfl, if_neg (by decide), zero_add, norm_sub_rev, neg_smul, ← smul_neg, neg_sub]
  · rw [accel, Fin.sum_univ_two, if_neg (by decide), if_pos rfl, add_zero]

/-- **The line between the two obeys the law of the fall.** -/
theorem spirals_line {T : ℝ} {q v : ℝ → Fin 2 → E3} (h : Spirals m T q v) : Falls (m 0 + m 1) (m 0 * m 1 / (m 0 + m 1)) T (fun t => q t 0 - q t 1) fun t => v t 0 - v t 1 := by
  refine ⟨fun t ht => sub_ne_zero.2 (h.apart t ht), fun t ht => ?_, fun t ht => ?_⟩
  · have d := hasDerivWithinAt_pi.1 (h.dq t ht); exact (d 0).fun_sub (d 1)
  · have d := hasDerivWithinAt_pi.1 (h.dv t ht)
    refine ((d 0).fun_sub (d 1)).congr_deriv ?_
    obtain ⟨a0, a1⟩ := accel_two m (q t)
    rw [a0, a1, fallLaw, ← tide_drag (sub_ne_zero.2 (h.apart t ht)), tidePull_sub]
    show _ + ownPull m (q t) (v t) (q t 0) - (_ + ownPull m (q t) (v t) (q t 1)) = _ + (ownPull m (q t) (v t) (q t 0) - ownPull m (q t) (v t) (q t 1))
    rw [show -((m 0 + m 1) * ‖q t 0 - q t 1‖⁻¹ ^ 3) • (q t 0 - q t 1) = -(m 1 * ‖q t 0 - q t 1‖⁻¹ ^ 3) • (q t 0 - q t 1) - (m 0 * ‖q t 0 - q t 1‖⁻¹ ^ 3) • (q t 0 - q t 1) by rw [← sub_smul]; congr 1; ring]
    abel

/-- **From the line to the two bodies.** -/
theorem line_spirals (hm : ∀ i, 0 < m i) {T : ℝ} {x v : ℝ → E3} (h : Falls (m 0 + m 1) (m 0 * m 1 / (m 0 + m 1)) T x v) : Spirals m T (fun t a => arm m 1 a • x t) fun t a => arm m 1 a • v t := by
  have hM : m 0 + m 1 ≠ 0 := (add_pos (hm 0) (hm 1)).ne'
  have a0 : arm m 1 0 = m 1 / (m 0 + m 1) := by simp [arm]
  have a1 : arm m 1 1 = -(m 0 / (m 0 + m 1)) := by simp [arm]
  have one : arm m 1 0 - arm m 1 1 = 1 := by rw [a0, a1]; field_simp; ring
  have sub : ∀ y : E3, arm m 1 0 • y - arm m 1 1 • y = y := fun y => by rw [← sub_smul, one, one_smul]
  refine ⟨fun t ht e => h.ne t ht ?_, fun t ht => hasDerivWithinAt_pi.2 fun a => (show HasDerivWithinAt (fun s => arm m 1 a • x s) (arm m 1 a • v t) (Ici 0) t from (h.dx t ht).fun_const_smul _), fun t ht => hasDerivWithinAt_pi.2 fun a => ?_⟩
  · rw [← sub (x t)]; exact sub_eq_zero.2 e
  · have d : HasDerivWithinAt (fun s => arm m 1 a • v s) (arm m 1 a • fallLaw (m 0 + m 1) (m 0 * m 1 / (m 0 + m 1)) (x t) (v t)) (Ici 0) t := (h.dv t ht).fun_const_smul _
    refine d.congr_deriv ?_
    have p : ownPull m (fun a => arm m 1 a • x t) (fun a => arm m 1 a • v t) (arm m 1 a • x t) = arm m 1 a • (m 0 * m 1 / (m 0 + m 1)) • (tideA (m 0 + m 1) (x t) (v t) • x t + tideB (m 0 + m 1) (x t) (v t) • v t) := by
      rw [ownPull]; simp only [sub]; rw [tidePull_smul, tide_drag (h.ne t ht)]
    obtain ⟨c0, c1⟩ := accel_two m fun a => arm m 1 a • x t
    simp only [sub] at c0 c1
    rw [p, fallLaw, smul_add]
    congr 1
    fin_cases a
    · show arm m 1 0 • _ = accel m (fun a => arm m 1 a • x t) 0
      rw [c0, smul_smul, a0]; congr 1; field_simp
    · show arm m 1 1 • _ = accel m (fun a => arm m 1 a • x t) 1
      rw [c1, smul_smul, a1]; congr 1; field_simp

/-- **Two bodies in the tide of their own field spiral together as the energy of their wave asks.** For every pair of masses and every `δ > 0` there are `C` and `R`, such that from Kepler's circle of every size `r₀ ≥ R`:
there is a motion for more than the part `1 − δ` of `lifetime m r₀`; and every such motion keeps, up to that time, within `C Ω` of the size `r₀ (1 − t/S)^(1/4)` that `Inspiral.lean` has from the energy, and its speed along the line stays under `C Ω²`. -/
theorem bodies_spiral (hm : ∀ i, 0 < m i) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ r₀ Ω : ℝ, R ≤ r₀ → 0 < Ω → Ω ^ 2 * r₀ ^ 3 = m 0 + m 1 →
    (∃ T, (1 - δ) * lifetime m r₀ < T ∧ ∃ q v, OnCircle m r₀ Ω q v ∧ Spirals m T q v) ∧
    ∀ T, T ≤ (1 - δ) * lifetime m r₀ → ∀ q v, OnCircle m r₀ Ω q v → Spirals m T q v → ∀ t ∈ Ico 0 T,
      |‖q t 0 - q t 1‖ - r₀ * (1 - t / lifetime m r₀) ^ (1 / 4 : ℝ)| ≤ C * Ω ∧ |⟪q t 0 - q t 1, v t 0 - v t 1⟫_ℝ * ‖q t 0 - q t 1‖⁻¹| ≤ C * Ω ^ 2 := by
  have m0 := hm 0; have m1 := hm 1
  have hM : 0 < m 0 + m 1 := add_pos m0 m1
  obtain ⟨C, ε₁, C0, e1, near⟩ := falls_near hδ hδ1
  obtain ⟨ε₂, e2, exist⟩ := falls_exist hδ hδ1
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m 0 * m 1 / (m 0 + m 1) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have pr : μ * (m 0 + m 1) = m 0 * m 1 := by rw [hμ]; field_simp
  refine ⟨C * (m 0 * m 1), max 1 (m 0 * m 1 * √(m 0 + m 1) / min ε₁ ε₂), by positivity, le_max_left _ _, fun r₀ Ω hR hΩ hk => ?_⟩
  have r1 : 1 ≤ r₀ := (le_max_left _ _).trans hR
  have r0 : 0 < r₀ := by linarith
  -- the strength of the tide in the units of the circle
  obtain ⟨ε, hε⟩ : ∃ ε, ε = μ * r₀ ^ 2 * Ω ^ 3 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εr : ε * r₀ = m 0 * m 1 * Ω := by
    rw [hε, ← pr, ← hk]; ring
  have Ωs : Ω ≤ √(m 0 + m 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hk]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ r1)
  have small : ε ≤ min ε₁ ε₂ := by
    have h1 := (le_max_right _ _).trans hR
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : ε * r₀ ≤ m 0 * m 1 * √(m 0 + m 1) := by rw [εr]; exact mul_le_mul_of_nonneg_left Ωs (by positivity)
    have h3 : ε * r₀ ≤ min ε₁ ε₂ * r₀ := by linarith
    exact le_of_mul_le_mul_right h3 r0
  have life : ε * (Ω * lifetime m r₀) = 5 / 256 := by
    rw [lifetime, hε, ← pr, ← hk]; field_simp
  have L0 := lifetime_pos hm r0
  -- to the units of the circle
  have unit : r₀⁻¹ ^ 3 * Ω⁻¹ ^ 2 * (m 0 + m 1) = 1 := by rw [← hk]; field_simp
  have unit2 : μ / (r₀⁻¹ ^ 2 * Ω⁻¹ ^ 3) = ε := by rw [hε]; field_simp
  have back1 : r₀ ^ 3 * Ω ^ 2 * 1 = m 0 + m 1 := by rw [← hk]; ring
  have back2 : ε / (r₀ ^ 2 * Ω ^ 3) = μ := by rw [hε]; field_simp
  have e0 : ‖dir Ω 0‖ = 1 := norm_dir Ω 0
  have e0' : ‖dir' Ω 0‖ = Ω := by
    have := norm_dir_rate Ω 0
    exact (pow_left_inj₀ (norm_nonneg _) hΩ.le two_ne_zero).1 this
  have e00 : ⟪dir Ω 0, dir' Ω 0⟫_ℝ = 0 := by
    obtain ⟨a, b, c⟩ := dir_coord Ω 0
    obtain ⟨a', b', c'⟩ := dir'_coord Ω 0
    rw [PiLp.inner_apply, Fin.sum_univ_three, a, b, c, a', b', c']; simp
  constructor
  · obtain ⟨T, hT, x, v, hx, hv, h⟩ := exist ε ε0 (small.trans (min_le_right _ _)) (dir Ω 0) (Ω⁻¹ • dir' Ω 0) e0 (by rw [norm_smul, e0', Real.norm_of_nonneg (by positivity)]; field_simp) (by rw [inner_smul_right, e00, mul_zero])
    have g := falls_units r0 hΩ h
    rw [back1, back2, hμ] at g
    refine ⟨T / Ω, ?_, _, _, ⟨?_, ?_⟩, line_spirals hm g⟩
    · rw [lt_div_iff₀ hΩ]
      refine lt_of_mul_lt_mul_left ?_ ε0.le
      calc ε * ((1 - δ) * lifetime m r₀ * Ω) = (1 - δ) * (ε * (Ω * lifetime m r₀)) := by ring
        _ = (1 - δ) * (5 / 256) := by rw [life]
        _ < _ := hT
    · funext a; show arm m 1 a • r₀ • x (Ω * 0) = body m r₀ Ω 0 a
      rw [mul_zero, hx, body, smul_smul, arm_scaled m r₀ a, mul_comm]
    · funext a; show arm m 1 a • (r₀ * Ω) • v (Ω * 0) = arm m r₀ a • dir' Ω 0
      rw [mul_zero, hv, smul_smul, smul_smul, arm_scaled m r₀ a]; congr 1; field_simp
  · intro T hT q v hc hs t ht
    have f := spirals_line hs
    have g := falls_units (σ := r₀⁻¹) (τ := Ω⁻¹) (by positivity) (by positivity) f
    rw [unit, ← hμ, unit2] at g
    have s01 := arm_sub hm r₀
    have st : Starts (fun t => r₀⁻¹ • (q (Ω⁻¹ * t) 0 - q (Ω⁻¹ * t) 1)) fun t => (r₀⁻¹ * Ω⁻¹) • (v (Ω⁻¹ * t) 0 - v (Ω⁻¹ * t) 1) := by
      have q0 : q 0 0 - q 0 1 = r₀ • dir Ω 0 := by rw [hc.1, body, body, ← sub_smul]; congr 1; linarith
      have v0 : v 0 0 - v 0 1 = r₀ • dir' Ω 0 := by rw [hc.2]; show arm m r₀ 0 • _ - arm m r₀ 1 • _ = _; rw [← sub_smul]; congr 1; linarith
      refine ⟨?_, ?_, ?_⟩
      · simp only [mul_zero, q0]; rw [smul_smul, inv_mul_cancel₀ r0.ne', one_smul, e0]
      · simp only [mul_zero, v0]; rw [smul_smul, norm_smul, e0', Real.norm_of_nonneg (by positivity)]; field_simp
      · simp only [mul_zero, q0, v0]; rw [smul_smul, smul_smul, inner_smul_left, inner_smul_right, e00]; simp
    have tm : Ω * t ∈ Ico 0 (T / Ω⁻¹) := ⟨mul_nonneg hΩ.le ht.1, by rw [div_inv_eq_mul, mul_comm]; exact mul_lt_mul_of_pos_right ht.2 hΩ⟩
    have bT : ε * (T / Ω⁻¹) ≤ (1 - δ) * (5 / 256) := by
      rw [div_inv_eq_mul, ← life]
      have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ ε * Ω)
      calc _ = ε * Ω * T := by ring
        _ ≤ _ := this
        _ = _ := by ring
    obtain ⟨n1, n2, -⟩ := near ε _ ε0 (small.trans (min_le_left _ _)) bT _ _ g st (Ω * t) tm
    have tt : Ω⁻¹ * (Ω * t) = t := by field_simp
    simp only [tt] at n1 n2
    have yy : 1 - 256 / 5 * ε * (Ω * t) = 1 - t / lifetime m r₀ := by
      have : 256 / 5 * ε * Ω = 1 / lifetime m r₀ := by rw [eq_div_iff L0.ne']; linear_combination 256 / 5 * life
      linear_combination -t * this
    rw [yy, norm_smul, norm_inv, Real.norm_of_nonneg r0.le] at n1
    constructor
    · have k := mul_le_mul_of_nonneg_left n1 r0.le
      rw [← abs_of_pos r0, ← abs_mul, abs_of_pos r0, mul_sub, ← mul_assoc, mul_inv_cancel₀ r0.ne', one_mul] at k
      calc _ ≤ _ := k
        _ = C * (ε * r₀) := by ring
        _ = _ := by rw [εr]; ring
    · rw [inner_smul_left, inner_smul_right, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, mul_inv, inv_inv] at n2
      have k := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ r₀ * Ω)
      have e : r₀ * Ω * |(starRingEnd ℝ) r₀⁻¹ * (r₀⁻¹ * Ω⁻¹ * ⟪q t 0 - q t 1, v t 0 - v t 1⟫_ℝ) * (r₀ * ‖q t 0 - q t 1‖⁻¹)| = |⟪q t 0 - q t 1, v t 0 - v t 1⟫_ℝ * ‖q t 0 - q t 1‖⁻¹| := by
        have ab : ∀ c : ℝ, r₀ * Ω * |c| = |r₀ * Ω * c| := fun c => by rw [abs_mul, abs_of_pos (by positivity : 0 < r₀ * Ω)]
        rw [ab]; congr 1; simp; field_simp
      rw [e] at k
      calc _ ≤ _ := k
        _ = C * (ε * r₀) * Ω := by ring
        _ = _ := by rw [εr]; ring

end RH.PairWaves

end

#print axioms RH.PairWaves.turn2_pos
#print axioms RH.PairWaves.falls_slow
#print axioms RH.PairWaves.falls_near
#print axioms RH.PairWaves.falls_exist
#print axioms RH.PairWaves.law_units
#print axioms RH.PairWaves.tide_drag
#print axioms RH.PairWaves.spirals_line
#print axioms RH.PairWaves.line_spirals
#print axioms RH.PairWaves.bodies_spiral
