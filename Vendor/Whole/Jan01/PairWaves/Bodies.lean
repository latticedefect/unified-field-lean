import Vendor.Whole.Jan01.PairWaves.Quadrupole
import Vendor.Whole.Jan01.PairWaves.Interference
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The bodies of Newton's problem as the source in Einstein's equations

`Quadrupole.lean` has the formula for every kept stress. Here the stress is that of the bodies.

* `bodies m χ x`: each body is a lump of the shape `χ` that goes where Newton's problem sends it, and the pull between two bodies runs along the straight line between them, as the tension of a string with the strength `m_a m_b / r²`.
* **`bodies_stress`**: if the bodies move by the force of the N-body problem (`RH.ColeyProblems.accel`), this stress is kept: `∂^a T_ab = 0`. So it can stand on the right of Einstein's equations, and `einstein_with_source` holds for it (`bodies_einstein`).

The second moment of this stress, and the formula for Kepler's pair, are in `Pair.lean`.

**What it teaches.** Einstein's equations take only a stress that is kept. Newton's force, carried along the line between each two bodies, is one that keeps it.

**Triviality check.** `bodies_stress` is the sum over the pairs, with the force of `b` on `a` opposite to that of `a` on `b`.

**What it is not.** The strings are not in nature. They stand for the stress of the gravitational field between the bodies, which Einstein's equations have only at second order. By `stress_is_moment` the wave does not depend on how the pull is carried. The size of each lump is a fixed share of the separation.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.ColeyProblems RH.ShrinkingPair RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. An integral with a parameter -/

section param
variable {Φ : Coord 4 × ℝ → ℝ}

theorem param_hasFDerivAt (h : ContDiff ℝ ∞ Φ) (p : Coord 4) : HasFDerivAt (fun p => ∫ s in (0 : ℝ)..1, Φ (p, s)) (∫ s in (0 : ℝ)..1, (fderiv ℝ Φ (p, s)).comp (ContinuousLinearMap.inl ℝ (Coord 4) ℝ)) p := by
  have c1 : Continuous fun x : Coord 4 × ℝ => (fderiv ℝ Φ x).comp (ContinuousLinearMap.inl ℝ (Coord 4) ℝ) := (h.continuous_fderiv (by simp)).clm_comp continuous_const
  have hK : IsCompact (Metric.closedBall p 1 ×ˢ Icc (0 : ℝ) 1) := (isCompact_closedBall p 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn c1.continuousOn
  have sl : ∀ p' : Coord 4, Continuous fun s : ℝ => ((p', s) : Coord 4 × ℝ) := fun p' => by fun_prop
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun p s => Φ (p, s)) (F' := fun p s => (fderiv ℝ Φ (p, s)).comp (ContinuousLinearMap.inl ℝ (Coord 4) ℝ)) (bound := fun _ => C) (Metric.closedBall_mem_nhds p one_pos)
    (.of_forall fun p' => (h.continuous.comp (sl p')).aestronglyMeasurable) ((h.continuous.comp (sl p)).intervalIntegrable _ _) (c1.comp (sl p)).aestronglyMeasurable (.of_forall fun s hs p' hp => ?_) intervalIntegrable_const (.of_forall fun s _ p' _ => ?_)
  · rw [uIoc_of_le zero_le_one] at hs; exact hC (p', s) ⟨hp, hs.1.le, hs.2⟩
  · have h1 := (h.differentiable (by simp) (p', s)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : Coord 4 => (p, s)) (ContinuousLinearMap.inl ℝ (Coord 4) ℝ) p' := hasFDerivAt_prodMk_left p' s
    exact h1.comp p' h2

theorem param_dir (h : ContDiff ℝ ∞ Φ) (p y : Coord 4) : fderiv ℝ (fun p => ∫ s in (0 : ℝ)..1, Φ (p, s)) p y = ∫ s in (0 : ℝ)..1, fderiv ℝ Φ (p, s) (y, 0) := by
  have c1 : Continuous fun s : ℝ => (fderiv ℝ Φ (p, s)).comp (ContinuousLinearMap.inl ℝ (Coord 4) ℝ) := ((h.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun s : ℝ => ((p, s) : Coord 4 × ℝ))).clm_comp continuous_const
  rw [(param_hasFDerivAt h p).fderiv, ContinuousLinearMap.intervalIntegral_apply (c1.intervalIntegrable _ _)]
  rfl

theorem param_smooth (h : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ fun p => ∫ s in (0 : ℝ)..1, Φ (p, s) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing Φ with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (param_hasFDerivAt h p).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun p => (param_hasFDerivAt h p).differentiableAt, by simp, fun y => ?_⟩
    have e : (fun p => fderiv ℝ (fun p => ∫ s in (0 : ℝ)..1, Φ (p, s)) p y) = fun p => ∫ s in (0 : ℝ)..1, (fun x => fderiv ℝ Φ x (y, 0)) (p, s) := funext fun p => param_dir h p y
    rw [e]; exact ih ((h.fderiv_right (by simp)).clm_apply contDiff_const)

end param

/-! ## 2. Lumps and strings -/

/-- A shape: smooth, bounded, and of mass one. -/
structure Shape (χ : Coord 3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  supp : ∃ a : ℝ, ∀ y, χ y ≠ 0 → ‖y‖ ≤ a
  mass : ∫ y, χ y = 1

/-- There is one. -/
theorem exists_shape : ∃ χ : Coord 3 → ℝ, Shape χ := by
  let b : ContDiffBump (0 : Coord 3) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b.normed volume, b.contDiff_normed, ⟨2, fun y hy => ?_⟩, b.integral_normed⟩
  have h : y ∈ Function.support (b.normed volume) := hy
  rw [b.support_normed_eq] at h
  exact (mem_ball_zero_iff.1 h).le

/-- The lump of the shape `χ` at the place `c t`. -/
def lump (χ : Coord 3 → ℝ) (c : ℝ → Coord 3) (q : Coord 4) : ℝ := χ (space q - c (q 0))

/-- The string from `c t` to `c t + d t`. -/
def string (χ : Coord 3 → ℝ) (c d : ℝ → Coord 3) (q : Coord 4) : ℝ := ∫ s in (0 : ℝ)..1, χ (space q - c (q 0) - s • d (q 0))

theorem sum_dir (f : Coord 4 → ℝ) (v : Coord 3) (q : Coord 4) : ∑ k : Fin 3, v k * coordPartial k.succ f q = fderiv ℝ f q (inc v) := by
  have e : inc v = ∑ k : Fin 3, v k • (Pi.single k.succ 1 : Coord 4) := by
    have : v = ∑ k : Fin 3, v k • (Pi.single k 1 : Coord 3) := by funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inc_single]
  rw [e, map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl

section pieces
variable {χ : Coord 3 → ℝ} {c d : ℝ → Coord 3}

theorem time_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → V} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun q : Coord 4 => g (q 0) := hg.comp (contDiff_apply ℝ ℝ (0 : Fin 4))

theorem lump_smooth (hχ : Shape χ) (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (lump χ c) := hχ.smooth.comp (space.contDiff.sub (time_smooth hc))

theorem string_arg (hχ : Shape χ) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ fun x : Coord 4 × ℝ => χ (space x.1 - c (x.1 0) - x.2 • d (x.1 0)) :=
  hχ.smooth.comp (((space.contDiff.comp contDiff_fst).sub ((time_smooth hc).comp contDiff_fst)).sub (contDiff_snd.smul ((time_smooth hd).comp contDiff_fst)))

theorem string_smooth (hχ : Shape χ) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (string χ c d) := param_smooth (string_arg hχ hc hd)

/-- A lump is carried: its change in time is that of its place. -/
theorem lump_flow (hχ : Shape χ) (hc : ContDiff ℝ ∞ c) (q : Coord 4) : coordPartial 0 (lump χ c) q = -∑ k : Fin 3, deriv c (q 0) k * coordPartial k.succ (lump χ c) q := by
  have h0 : HasFDerivAt (fun q : Coord 4 => q 0) (ContinuousLinearMap.proj 0 : Coord 4 →L[ℝ] ℝ) q := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Coord 4 => c (q 0)) ((ContinuousLinearMap.proj 0 : Coord 4 →L[ℝ] ℝ).smulRight (deriv c (q 0))) q := by
    have := (hc.differentiable (by simp) (q 0)).hasDerivAt.hasFDerivAt.comp q h0
    refine this.congr_fderiv ?_
    ext v; simp
  have h2 := (hχ.smooth.differentiable (by simp) (space q - c (q 0))).hasFDerivAt.comp q (space.hasFDerivAt.sub h1)
  have h3 : fderiv ℝ (lump χ c) q = _ := h2.fderiv
  rw [sum_dir, coordPartial, h3, ← add_eq_zero_iff_eq_neg, ← map_add]
  rw [ContinuousLinearMap.comp_apply]
  have z : (space - (ContinuousLinearMap.proj 0 : Coord 4 →L[ℝ] ℝ).smulRight (deriv c (q 0))) (Pi.single 0 1 + inc (deriv c (q 0))) = 0 := by
    funext i
    show (Pi.single 0 1 + inc (deriv c (q 0)) : Coord 4) i.succ - ((Pi.single 0 1 + inc (deriv c (q 0)) : Coord 4) 0 • deriv c (q 0)) i = 0
    rw [Pi.add_apply, Pi.add_apply, inc_succ, inc_zero]; simp
  rw [z, map_zero]

/-- **A string pulls at its two ends and nowhere else.** -/
theorem string_ends (hχ : Shape χ) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (q : Coord 4) : ∑ k : Fin 3, d (q 0) k * coordPartial k.succ (string χ c d) q = lump χ c q - lump χ (fun t => c t + d t) q := by
  set Φ : Coord 4 × ℝ → ℝ := fun x => χ (space x.1 - c (x.1 0) - x.2 • d (x.1 0)) with hΦ
  have hs : ContDiff ℝ ∞ Φ := string_arg hχ hc hd
  have hD : ∀ x, HasFDerivAt Φ (fderiv ℝ Φ x) x := fun x => (hs.differentiable (by simp) x).hasFDerivAt
  have a1 : ∀ s : ℝ, HasDerivAt (fun s => Φ (q, s)) (fderiv ℝ Φ (q, s) (0, 1)) s := fun s => by
    have : HasDerivAt (fun s : ℝ => ((q, s) : Coord 4 × ℝ)) (0, 1) s := (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
    exact (hD (q, s)).comp_hasDerivAt s this
  have a2 : ∀ s : ℝ, fderiv ℝ Φ (q, s) (inc (d (q 0)), 0) = -fderiv ℝ Φ (q, s) (0, 1) := fun s => by
    have b1 : HasDerivAt (fun τ : ℝ => Φ (q + τ • inc (d (q 0)), s)) (fderiv ℝ Φ (q, s) (inc (d (q 0)), 0)) 0 := by
      have l : HasDerivAt (fun τ : ℝ => ((q + τ • inc (d (q 0)), s) : Coord 4 × ℝ)) (inc (d (q 0)), 0) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const (inc (d (q 0)))).const_add q
        simp only [id, one_smul] at this
        exact this.prodMk (hasDerivAt_const _ _)
      have h := hD (q + (0 : ℝ) • inc (d (q 0)), s)
      have := h.comp_hasDerivAt (0 : ℝ) l
      simpa [Function.comp_def] using this
    have b2 : HasDerivAt (fun τ : ℝ => Φ (q, s - τ)) (-fderiv ℝ Φ (q, s) (0, 1)) 0 := by
      have h := a1 (s - 0)
      have := h.comp_const_sub s 0
      simpa using this
    have e : (fun τ : ℝ => Φ (q + τ • inc (d (q 0)), s)) = fun τ => Φ (q, s - τ) := funext fun τ => by
      have t0 : (q + τ • inc (d (q 0))) 0 = q 0 := by rw [Pi.add_apply, Pi.smul_apply, inc_zero, smul_zero, add_zero]
      have sp : space (q + τ • inc (d (q 0))) = space q + τ • d (q 0) := by
        funext i; show (q + τ • inc (d (q 0))) i.succ = q i.succ + τ • d (q 0) i; rw [Pi.add_apply, Pi.smul_apply, inc_succ]
      simp only [hΦ, t0, sp]; congr 1; rw [sub_smul]; abel
    rw [e] at b1; exact b1.unique b2
  have cont : Continuous fun s : ℝ => fderiv ℝ Φ (q, s) (0, 1) := ((hs.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun s : ℝ => ((q, s) : Coord 4 × ℝ))).clm_apply continuous_const
  have p1 : fderiv ℝ (string χ c d) q (inc (d (q 0))) = ∫ s in (0 : ℝ)..1, fderiv ℝ Φ (q, s) (inc (d (q 0)), 0) := param_dir hs q _
  rw [sum_dir, p1]
  simp only [a2]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => a1 s) (cont.intervalIntegrable _ _)]
  simp only [hΦ, lump, zero_smul, one_smul, sub_zero]
  rw [show space q - c (q 0) - d (q 0) = space q - (c (q 0) + d (q 0)) by abel]; ring

end pieces

/-! ## 3. The bodies -/

variable {N : ℕ}

/-- Bodies that move by Newton's force for ever, smoothly and without a collision. -/
structure Moves (m : Fin N → ℝ) (x : ℝ → Fin N → E3) : Prop where
  smooth : ∀ a, ContDiff ℝ ∞ fun t => place (x t a)
  apart : ∀ t a b, a ≠ b → x t a ≠ x t b
  newton : ∀ t a k, deriv (deriv fun t => place (x t a)) t k = accel m (x t) a k

/-- The strength of the pull between `a` and `b`, over their distance. -/
def tension (m : Fin N → ℝ) (x : ℝ → Fin N → E3) (a b : Fin N) (t : ℝ) : ℝ := if a = b then 0 else m a * m b * ‖x t b - x t a‖⁻¹ ^ 3

/-- From `b` to `a`. -/
def gap (x : ℝ → Fin N → E3) (a b : Fin N) (t : ℝ) : Coord 3 := place (x t a) - place (x t b)

/-- The velocity of `a`. -/
def vel3 (x : ℝ → Fin N → E3) (a : Fin N) (t : ℝ) : Coord 3 := deriv (fun t => place (x t a)) t

/-- The lump of `a`. -/
abbrev lumpOf (χ : Coord 3 → ℝ) (x : ℝ → Fin N → E3) (a : Fin N) : Coord 4 → ℝ := lump χ fun t => place (x t a)

/-- The string between `b` and `a`. -/
abbrev stringOf (χ : Coord 3 → ℝ) (x : ℝ → Fin N → E3) (a b : Fin N) : Coord 4 → ℝ := string χ (fun t => place (x t b)) (gap x a b)

/-- The stress along space: what the bodies carry, less the tension of the strings. -/
def pull3 (m : Fin N → ℝ) (χ : Coord 3 → ℝ) (x : ℝ → Fin N → E3) (i j : Fin 3) (q : Coord 4) : ℝ :=
  ∑ a, m a * vel3 x a (q 0) i * vel3 x a (q 0) j * lumpOf χ x a q + -(1 / 2) * ∑ a, ∑ b, tension m x a b (q 0) * gap x a b (q 0) i * gap x a b (q 0) j * stringOf χ x a b q

/-- **The stress of the bodies.** -/
def bodies (m : Fin N → ℝ) (χ : Coord 3 → ℝ) (x : ℝ → Fin N → E3) : MetricField 4 := fun q => Matrix.of
  (Fin.cons (Fin.cons (∑ a, m a * lumpOf χ x a q) fun j => -∑ a, m a * vel3 x a (q 0) j * lumpOf χ x a q)
    fun i => Fin.cons (-∑ a, m a * vel3 x a (q 0) i * lumpOf χ x a q) fun j => pull3 m χ x i j q)

section bodies
variable {m : Fin N → ℝ} {χ : Coord 3 → ℝ} {x : ℝ → Fin N → E3}

theorem bodies_00 (q : Coord 4) : bodies m χ x q 0 0 = ∑ a, m a * lumpOf χ x a q := rfl
theorem bodies_0s (q : Coord 4) (j : Fin 3) : bodies m χ x q 0 j.succ = -∑ a, m a * vel3 x a (q 0) j * lumpOf χ x a q := rfl
theorem bodies_s0 (q : Coord 4) (i : Fin 3) : bodies m χ x q i.succ 0 = -∑ a, m a * vel3 x a (q 0) i * lumpOf χ x a q := rfl
theorem bodies_ss (q : Coord 4) (i j : Fin 3) : bodies m χ x q i.succ j.succ = pull3 m χ x i j q := rfl

theorem bodies_isSymm (q : Coord 4) : (bodies m χ x q).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · rfl
  · rfl
  · rfl
  · rw [bodies_ss, bodies_ss, pull3, pull3]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

section smooth
variable (hx : Moves m x)
include hx

theorem vel_smooth (a : Fin N) : ContDiff ℝ ∞ (vel3 x a) := (hx.smooth a).deriv'

theorem gap_smooth (a b : Fin N) : ContDiff ℝ ∞ (gap x a b) := (hx.smooth a).sub (hx.smooth b)

theorem coord_smooth {g : ℝ → Coord 3} (hg : ContDiff ℝ ∞ g) (i : Fin 3) : ContDiff ℝ ∞ fun t => g t i := (contDiff_apply ℝ ℝ i).comp hg

theorem tension_smooth (a b : Fin N) : ContDiff ℝ ∞ (tension m x a b) := by
  by_cases h : a = b
  · have : tension m x a b = fun _ => 0 := funext fun t => if_pos h
    rw [this]; exact contDiff_const
  · have e : tension m x a b = fun t => m a * m b * (radius (gap x a b t))⁻¹ ^ 3 := funext fun t => by rw [tension, if_neg h, gap, radius_place]
    rw [e]
    have ne : ∀ t, gap x a b t ≠ 0 := fun t => shift_ne (hx.apart t a b h)
    have r1 : ContDiff ℝ ∞ fun t => radius (gap x a b t) := by
      have c := fun i => coord_smooth hx (gap_smooth hx a b) i
      exact ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)).sqrt fun t => (radius_sq_pos (ne t)).ne'
    exact contDiff_const.mul ((r1.inv fun t => radius_ne (ne t)).pow 3)

end smooth

/-- The bodies stay in a bounded region. -/
def Bounded (x : ℝ → Fin N → E3) : Prop := ∃ B : ℝ, ∀ t a, ‖place (x t a)‖ ≤ B

theorem lump_src (hχ : Shape χ) (hx : Moves m x) (hB : Bounded x) (a : Fin N) : Src (lumpOf χ x a) := by
  obtain ⟨A, hA⟩ := hχ.supp
  obtain ⟨B, hB⟩ := hB
  refine ⟨lump_smooth hχ (hx.smooth a), A + B, fun q hq => ?_⟩
  have h1 := hA _ hq
  have h2 := norm_add_le (space q - place (x (q 0) a)) (place (x (q 0) a))
  rw [sub_add_cancel] at h2
  linarith [hB (q 0) a]

theorem string_src (hχ : Shape χ) (hx : Moves m x) (hB : Bounded x) (a b : Fin N) : Src (stringOf χ x a b) := by
  obtain ⟨A, hA⟩ := hχ.supp
  obtain ⟨B, hB⟩ := hB
  refine ⟨string_smooth hχ (hx.smooth b) (gap_smooth hx a b), A + 3 * B, fun q hq => ?_⟩
  by_contra hc
  rw [not_le] at hc
  refine hq ?_
  have z : ∀ s ∈ uIcc (0 : ℝ) 1, χ (space q - place (x (q 0) b) - s • gap x a b (q 0)) = (fun _ => (0 : ℝ)) s := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    by_contra h
    have h1 := hA _ h
    have h2 : ‖s • gap x a b (q 0)‖ ≤ 2 * B := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      have g : ‖gap x a b (q 0)‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _))
      calc s * ‖gap x a b (q 0)‖ ≤ 1 * ‖gap x a b (q 0)‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ _ := by linarith
    have h3 : ‖space q‖ ≤ ‖space q - place (x (q 0) b) - s • gap x a b (q 0)‖ + ‖s • gap x a b (q 0)‖ + ‖place (x (q 0) b)‖ := by
      have e : space q = (space q - place (x (q 0) b) - s • gap x a b (q 0)) + s • gap x a b (q 0) + place (x (q 0) b) := by abel
      conv_lhs => rw [e]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith [hB (q 0) b]
  show ∫ s in (0 : ℝ)..1, χ (space q - place (x (q 0) b) - s • gap x a b (q 0)) = 0
  rw [intervalIntegral.integral_congr z]; simp

theorem d_time (g : ℝ → ℝ) (k : Fin 3) (q : Coord 4) : coordPartial k.succ (fun q : Coord 4 => g (q 0)) q = 0 := by
  rw [coordPartial_coord_fun]; simp

theorem d_time0 (g : ℝ → ℝ) (q : Coord 4) : coordPartial 0 (fun q : Coord 4 => g (q 0)) q = deriv g (q 0) := by
  rw [coordPartial_coord_fun]; simp

/-- **Newton's force keeps the stress.** Bodies that move by the force of the N-body problem, with the pull along the lines between them, have a stress with `∂^a T_ab = 0`. -/
theorem bodies_stress (hχ : Shape χ) (hx : Moves m x) (hB : Bounded x) : Stress (bodies m χ x) := by
  have sL := lump_src hχ hx hB
  have sS := string_src hχ hx hB
  have sv : ∀ a i, ContDiff ℝ ∞ fun t => vel3 x a t i := fun a i => coord_smooth hx (vel_smooth hx a) i
  have sK : ∀ a b i j, ContDiff ℝ ∞ fun t => tension m x a b t * gap x a b t i * gap x a b t j := fun a b i j => ((tension_smooth hx a b).mul (coord_smooth hx (gap_smooth hx a b) i)).mul (coord_smooth hx (gap_smooth hx a b) j)
  have t1 : ∀ i a, Src fun q => m a * vel3 x a (q 0) i * lumpOf χ x a q := fun i a => (sL a).mul (time_smooth (contDiff_const.mul (sv a i)))
  have t2 : ∀ i j a, Src fun q => m a * vel3 x a (q 0) i * vel3 x a (q 0) j * lumpOf χ x a q := fun i j a => (sL a).mul (time_smooth ((contDiff_const.mul (sv a i)).mul (sv a j)))
  have t3 : ∀ i j a b, Src fun q => tension m x a b (q 0) * gap x a b (q 0) i * gap x a b (q 0) j * stringOf χ x a b q := fun i j a b => (sS a b).mul (time_smooth (sK a b i j))
  have neg : ∀ {F : Coord 4 → ℝ}, Src F → Src fun q => -F q := fun hF => by simpa using hF.smul (-1)
  have S1 : ∀ i, Src fun q => ∑ a, m a * vel3 x a (q 0) i * lumpOf χ x a q := fun i => Src.sum Finset.univ fun a _ => t1 i a
  have S2 : ∀ i j, Src fun q => ∑ a, m a * vel3 x a (q 0) i * vel3 x a (q 0) j * lumpOf χ x a q := fun i j => Src.sum Finset.univ fun a _ => t2 i j a
  have S3 : ∀ i j, Src fun q => ∑ a, ∑ b, tension m x a b (q 0) * gap x a b (q 0) i * gap x a b (q 0) j * stringOf χ x a b q := fun i j => Src.sum Finset.univ fun a _ => Src.sum Finset.univ fun b _ => t3 i j a b
  refine ⟨bodies_isSymm, fun a b => ?_, fun b q => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · exact Src.sum Finset.univ fun a _ => (sL a).smul (m a)
    · exact neg (S1 j)
    · exact neg (S1 i)
    · exact (S2 i j).add ((S3 i j).smul _)
  · have hL : ∀ a, DifferentiableAt ℝ (lumpOf χ x a) q := fun a => (sL a).diff q
    have tm : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → DifferentiableAt ℝ (fun q : Coord 4 => g (q 0)) q := fun hg => (time_smooth hg).differentiable (by simp) q
    have fl : ∀ a, coordPartial 0 (lumpOf χ x a) q = -∑ k : Fin 3, vel3 x a (q 0) k * coordPartial k.succ (lumpOf χ x a) q := fun a => lump_flow hχ (hx.smooth a) q
    -- along space only the lump or the string changes
    have ds : ∀ {g : ℝ → ℝ} {F : Coord 4 → ℝ}, ContDiff ℝ ∞ g → Src F → ∀ k : Fin 3, coordPartial k.succ (fun q => g (q 0) * F q) q = g (q 0) * coordPartial k.succ F q := fun hg hF k => by
      rw [coordPartial_mul (tm hg) (hF.diff q), d_time]; ring
    have dt : ∀ {g : ℝ → ℝ} {F : Coord 4 → ℝ}, ContDiff ℝ ∞ g → Src F → coordPartial 0 (fun q => g (q 0) * F q) q = deriv g (q 0) * F q + g (q 0) * coordPartial 0 F q := fun hg hF => by
      rw [coordPartial_mul (tm hg) (hF.diff q), d_time0]
    rw [Fin.sum_univ_succ]
    simp only [sg, if_true, Fin.succ_ne_zero, if_false, one_mul]
    refine Fin.cases ?_ (fun i => ?_) b
    · simp only [bodies_00, bodies_s0]
      rw [coordPartial_sum Finset.univ fun a _ => ((sL a).smul (m a)).diff q]
      have e : ∀ k : Fin 3, coordPartial k.succ (fun q => -∑ a, m a * vel3 x a (q 0) k * lumpOf χ x a q) q = -∑ a, m a * vel3 x a (q 0) k * coordPartial k.succ (lumpOf χ x a) q := fun k => by
        rw [coordPartial_neg, coordPartial_sum Finset.univ fun a _ => (t1 k a).diff q]
        congr 1; exact Finset.sum_congr rfl fun a _ => ds (contDiff_const.mul (sv a k)) (sL a) k
      simp only [e, coordPartial_const_mul, fl, Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [neg_one_mul, Finset.sum_neg_distrib, neg_neg]
      rw [← sub_eq_add_neg, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    · simp only [bodies_0s, bodies_ss]
      have e0 : coordPartial 0 (fun q => -∑ a, m a * vel3 x a (q 0) i * lumpOf χ x a q) q = -∑ a, (m a * deriv (fun t => vel3 x a t i) (q 0) * lumpOf χ x a q + m a * vel3 x a (q 0) i * coordPartial 0 (lumpOf χ x a) q) := by
        rw [coordPartial_neg, coordPartial_sum Finset.univ fun a _ => (t1 i a).diff q]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [dt (g := fun t => m a * vel3 x a t i) (contDiff_const.mul (sv a i)) (sL a), deriv_const_mul_field]
      have ek : ∀ k : Fin 3, coordPartial k.succ (fun q => pull3 m χ x k i q) q = ∑ a, m a * vel3 x a (q 0) k * vel3 x a (q 0) i * coordPartial k.succ (lumpOf χ x a) q
          + -(1 / 2) * ∑ a, ∑ b, tension m x a b (q 0) * gap x a b (q 0) k * gap x a b (q 0) i * coordPartial k.succ (stringOf χ x a b) q := fun k => by
        show coordPartial k.succ (fun q => ∑ a, m a * vel3 x a (q 0) k * vel3 x a (q 0) i * lumpOf χ x a q + -(1 / 2) * ∑ a, ∑ b, tension m x a b (q 0) * gap x a b (q 0) k * gap x a b (q 0) i * stringOf χ x a b q) q = _
        rw [coordPartial_add ((S2 k i).diff q) (((S3 k i).smul _).diff q), coordPartial_const_mul, coordPartial_sum Finset.univ fun a _ => (t2 k i a).diff q, coordPartial_sum Finset.univ fun a _ => (Src.sum Finset.univ fun b _ => t3 k i a b).diff q]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => ds (g := fun t => m a * vel3 x a t k * vel3 x a t i) ((contDiff_const.mul (sv a k)).mul (sv a i)) (sL a) k
        · congr 1; refine Finset.sum_congr rfl fun a _ => ?_
          rw [coordPartial_sum Finset.univ fun b _ => (t3 k i a b).diff q]
          exact Finset.sum_congr rfl fun b _ => ds (sK a b k i) (sS a b) k
      rw [e0]
      simp only [ek, Finset.sum_add_distrib, ← Finset.mul_sum]
      -- the strings
      have st : ∑ k : Fin 3, ∑ a, ∑ b, tension m x a b (q 0) * gap x a b (q 0) k * gap x a b (q 0) i * coordPartial k.succ (stringOf χ x a b) q = -2 * ∑ a, (∑ b, tension m x a b (q 0) * gap x a b (q 0) i) * lumpOf χ x a q := by
        rw [Finset.sum_comm]
        have e1 : ∀ a, ∑ k : Fin 3, ∑ b, tension m x a b (q 0) * gap x a b (q 0) k * gap x a b (q 0) i * coordPartial k.succ (stringOf χ x a b) q = ∑ b, tension m x a b (q 0) * gap x a b (q 0) i * (lumpOf χ x b q - lumpOf χ x a q) := fun a => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have h := string_ends hχ (hx.smooth b) (gap_smooth hx a b) q
          have f : (fun t => place (x t b) + gap x a b t) = fun t => place (x t a) := funext fun t => by rw [gap]; abel
          rw [f] at h
          rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        simp only [e1]
        have an : ∀ a b, tension m x a b (q 0) * gap x a b (q 0) i = -(tension m x b a (q 0) * gap x b a (q 0) i) := fun a b => by
          have g1 : gap x a b (q 0) i = -gap x b a (q 0) i := by simp only [gap, Pi.sub_apply]; ring
          have g2 : tension m x a b (q 0) = tension m x b a (q 0) := by
            simp only [tension, eq_comm (a := a), norm_sub_rev (x (q 0) b), mul_comm (m a)]
          rw [g1, g2]; ring
        have sw : ∑ a, ∑ b, tension m x a b (q 0) * gap x a b (q 0) i * lumpOf χ x b q = -∑ a, ∑ b, tension m x a b (q 0) * gap x a b (q 0) i * lumpOf χ x a q := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun b _ => by rw [an b a]; ring
        simp only [mul_sub, Finset.sum_sub_distrib, sw, Finset.sum_mul]; ring
      -- what the lumps carry
      have ca : ∑ k : Fin 3, ∑ a, m a * vel3 x a (q 0) k * vel3 x a (q 0) i * coordPartial k.succ (lumpOf χ x a) q = -∑ a, m a * vel3 x a (q 0) i * coordPartial 0 (lumpOf χ x a) q := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [fl, mul_neg, neg_neg, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      -- Newton
      have nw : ∀ a, m a * deriv (fun t => vel3 x a t i) (q 0) = -∑ b, tension m x a b (q 0) * gap x a b (q 0) i := fun a => by
        have d1 : deriv (fun t => vel3 x a t i) (q 0) = accel m (x (q 0)) a i := by
          rw [← hx.newton (q 0) a i]
          have h := ((vel_smooth hx a).differentiable (by simp) (q 0)).hasDerivAt
          exact (hasDerivAt_pi.1 h i).deriv
        have ha : accel m (x (q 0)) a i = ∑ j, if j = a then 0 else m j * ‖x (q 0) j - x (q 0) a‖⁻¹ ^ 3 * (x (q 0) j i - x (q 0) a i) := by
          have h := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) (fun j => if j = a then (0 : E3) else (m j * ‖x (q 0) j - x (q 0) a‖⁻¹ ^ 3) • (x (q 0) j - x (q 0) a)) Finset.univ
          refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
          split_ifs <;> simp
        rw [d1, ha, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [tension, gap, place, Pi.sub_apply, eq_comm (a := b)]
        split_ifs <;> ring
      rw [st, ca]
      simp only [nw, neg_mul, Finset.sum_neg_distrib]
      ring

/-- **Einstein's equations to first order, with the bodies of Newton's problem as the source.** -/
theorem bodies_einstein (hχ : Shape χ) (hx : Moves m x) (hB : Bounded x) (k j : Fin 4) (p : Coord 4) : HasDerivAt (fun ε => einsteinTensor (perturb (eta 4) (unbar (sent (bodies m χ x))) ε) k j p) (8 * Real.pi * bodies m χ x p k j) 0 :=
  einstein_with_source (bodies_stress hχ hx hB) k j p

end bodies

end RH.PairWaves

end

#print axioms RH.PairWaves.exists_shape
#print axioms RH.PairWaves.string_ends
#print axioms RH.PairWaves.bodies_stress
#print axioms RH.PairWaves.bodies_einstein
