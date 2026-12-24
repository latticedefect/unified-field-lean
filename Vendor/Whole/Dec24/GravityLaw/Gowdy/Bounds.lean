import Vendor.Whole.Dec24.GravityLaw.Gowdy.Null
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds on the null velocities

* `damp`, `damp_ge`: the scalar comparison `f' ≤ κ(N − f)`.
* `max_principle`: on a region closed under going back along the null curves, a bound on both densities
  `|a|²`, `|b|²` at one time holds at all later times.
* `exists_bounds`: for a periodic solution the null velocities and their first null derivatives are bounded for all
  `τ ≥ T1`; `Bounds.theta`: they vary by at most `C e^τ |Δθ|` in `θ`.

On the proof path: these bounds make the terms with `θ`-derivatives small near each point as `τ → ∞`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology
open Filter Set

/-! ## 1. Comparison -/

theorem damp {f f' : ℝ → ℝ} {κ N t1 t2 : ℝ} (h12 : t1 ≤ t2) (hd : ∀ s ∈ Icc t1 t2, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc t1 t2, f' s ≤ κ * (N - f s)) :
    f t2 ≤ N + (f t1 - N) * Real.exp (-(κ * (t2 - t1))) := by
  have hg : ∀ s ∈ Icc t1 t2, HasDerivAt (fun s => (f s - N) * Real.exp (κ * s))
      ((f' s - κ * (N - f s)) * Real.exp (κ * s)) s := fun s hs => by
    have h1 := ((hd s hs).sub_const N).mul (((hasDerivAt_id' s).const_mul κ).exp)
    exact h1.congr_deriv (by ring)
  have ha : AntitoneOn (fun s => (f s - N) * Real.exp (κ * s)) (Icc t1 t2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => ((hg s (interior_subset hs)).differentiableAt).differentiableWithinAt) fun s hs => ?_
    rw [(hg s (interior_subset hs)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hb s (interior_subset hs))) (Real.exp_pos _).le
  have h := ha (left_mem_Icc.2 h12) (right_mem_Icc.2 h12) h12
  simp only at h
  have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(κ * t2))).le
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add] at h2
  have e1 : κ * t2 + -(κ * t2) = 0 := by ring
  have e2 : κ * t1 + -(κ * t2) = -(κ * (t2 - t1)) := by ring
  rw [e1, e2, Real.exp_zero, mul_one] at h2
  linarith

theorem damp_ge {f f' : ℝ → ℝ} {κ N t1 t2 : ℝ} (h12 : t1 ≤ t2) (hd : ∀ s ∈ Icc t1 t2, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc t1 t2, κ * (N - f s) ≤ f' s) :
    N + (f t1 - N) * Real.exp (-(κ * (t2 - t1))) ≤ f t2 := by
  have h := damp (f := fun s => -f s) (f' := fun s => -f' s) (κ := κ) (N := -N) h12 (fun s hs => (hd s hs).neg)
    (fun s hs => by have := hb s hs; linarith)
  linarith

/-! ## 2. The densities -/

/-- `x² + y²`. -/
def nsq (x y : Coord 2 → ℝ) (r : Coord 2) : ℝ := x r * x r + y r * y r

theorem nsq_nonneg (x y : Coord 2 → ℝ) (r : Coord 2) : 0 ≤ nsq x y r :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem differentiableAt_nsq {x y : Coord 2 → ℝ} {r : Coord 2} (hx : DifferentiableAt ℝ x r)
    (hy : DifferentiableAt ℝ y r) : DifferentiableAt ℝ (nsq x y) r := (hx.fun_mul hx).fun_add (hy.fun_mul hy)

theorem Dm_nsq {x y : Coord 2 → ℝ} {r : Coord 2} (hx : DifferentiableAt ℝ x r) (hy : DifferentiableAt ℝ y r) :
    Dm (nsq x y) r = 2 * (x r * Dm x r + y r * Dm y r) := by
  unfold nsq
  rw [Dm_add (hx.fun_mul hx) (hy.fun_mul hy), Dm_mul hx hx, Dm_mul hy hy]; ring

section Sys

variable {T0 ℓ : ℝ} {a1 a2 b1 b2 : Coord 2 → ℝ}

theorem two_ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num

namespace NullSys

theorem da1 (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} (hr : T0 < r 0) : DifferentiableAt ℝ a1 r :=
  (h.sa1 r hr).differentiableAt two_ne
theorem da2 (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} (hr : T0 < r 0) : DifferentiableAt ℝ a2 r :=
  (h.sa2 r hr).differentiableAt two_ne
theorem db1 (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} (hr : T0 < r 0) : DifferentiableAt ℝ b1 r :=
  (h.sb1 r hr).differentiableAt two_ne
theorem db2 (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} (hr : T0 < r 0) : DifferentiableAt ℝ b2 r :=
  (h.sb2 r hr).differentiableAt two_ne

theorem Dm_A (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} (hr : T0 < r 0) :
    Dm (nsq a1 a2) r = -nsq a1 a2 r + (a1 r * b1 r + a2 r * b2 r) := by
  rw [Dm_nsq (h.da1 hr) (h.da2 hr), h.ea1 r hr, h.ea2 r hr]; unfold nsq; ring

end NullSys

/-- The null curve `θ = x + e^(−s) − e^(−t)` that arrives at `(t, x)` from the right. -/
def cm (t x s : ℝ) : Coord 2 := pt s (x - Real.exp (-t) + Real.exp (-s))

@[simp] theorem cm_zero (t x s : ℝ) : cm t x s 0 = s := rfl
@[simp] theorem cm_self (t x : ℝ) : cm t x t = pt t x := by simp [cm]

theorem hasDerivAt_cm {F : Coord 2 → ℝ} {t x s : ℝ} (hF : DifferentiableAt ℝ F (cm t x s)) :
    HasDerivAt (fun s => F (cm t x s)) (Dm F (cm t x s)) s := hasDerivAt_Dm hF

/-- One pass along a null curve. -/
theorem density_step (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 t x N : ℝ} (hT : T0 < T1) (ht : T1 ≤ t)
    (hB : ∀ s ∈ Icc T1 t, nsq b1 b2 (cm t x s) ≤ N) :
    nsq a1 a2 (pt t x) ≤ N + (nsq a1 a2 (cm t x T1) - N) * Real.exp (-(1 / 2 * (t - T1))) := by
  have hd := damp (f := fun s => nsq a1 a2 (cm t x s)) (f' := fun s => Dm (nsq a1 a2) (cm t x s)) (κ := 1 / 2) (N := N) ht
    (fun s hs => hasDerivAt_cm (differentiableAt_nsq (h.da1 (hT.trans_le hs.1)) (h.da2 (hT.trans_le hs.1))))
    (fun s hs => by
      have hr : T0 < cm t x s 0 := hT.trans_le hs.1
      rw [h.Dm_A hr]
      have := hB s hs
      unfold nsq at this ⊢
      nlinarith [sq_nonneg (a1 (cm t x s) - b1 (cm t x s)), sq_nonneg (a2 (cm t x s) - b2 (cm t x s))])
  simpa using hd

/-! ## 3. The maximum principle -/

/-- Regions closed under going back in `τ` along the null curves. -/
def BackClosed (T1 : ℝ) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ s t x, T1 ≤ s → s ≤ t → R t x →
    R s (x - Real.exp (-t) + Real.exp (-s)) ∧ R s (x + Real.exp (-t) - Real.exp (-s))

theorem BackClosed.swap {T1 : ℝ} {R : ℝ → ℝ → Prop} (h : BackClosed T1 R) : BackClosed T1 fun t x => R t (-x) := by
  intro s t x h1 h2 h3
  have := h s t (-x) h1 h2 h3
  constructor
  · convert this.2 using 1; ring
  · convert this.1 using 1; ring

theorem max_step (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 T2 N K : ℝ} {R : ℝ → ℝ → Prop} (hT : T0 < T1)
    (hR : BackClosed T1 R) (hKN : K ≤ N) (hB : ∀ t ∈ Icc T1 T2, ∀ x, R t x → nsq b1 b2 (pt t x) ≤ N)
    (hK : ∀ x, R T1 x → nsq a1 a2 (pt T1 x) ≤ K) :
    ∀ t ∈ Icc T1 T2, ∀ x, R t x → nsq a1 a2 (pt t x) ≤ N + (K - N) * Real.exp (-(1 / 2 * (T2 - T1))) := by
  intro t ht x hx
  have h1 := density_step h (x := x) (N := N) hT ht.1 fun s hs =>
    hB s ⟨hs.1, hs.2.trans ht.2⟩ _ (hR s t x hs.1 hs.2 hx).1
  have h2 := hK _ (hR T1 t x le_rfl ht.1 hx).1
  have h3 : Real.exp (-(1 / 2 * (T2 - T1))) ≤ Real.exp (-(1 / 2 * (t - T1))) := Real.exp_le_exp.2 (by linarith [ht.2])
  have h4 := Real.exp_pos (-(1 / 2 * (t - T1)))
  have h5 : nsq a1 a2 (cm t x T1) ≤ K := h2
  nlinarith [mul_le_mul_of_nonneg_right h5 h4.le, mul_nonneg (sub_nonneg.2 hKN) (sub_nonneg.2 h3)]

/-- **The maximum principle.** -/
theorem max_principle (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 T2 K N0 : ℝ} {R : ℝ → ℝ → Prop} (hT : T0 < T1)
    (hR : BackClosed T1 R)
    (hN : ∀ t ∈ Icc T1 T2, ∀ x, R t x → nsq a1 a2 (pt t x) ≤ N0 ∧ nsq b1 b2 (pt t x) ≤ N0)
    (hK : ∀ x, R T1 x → nsq a1 a2 (pt T1 x) ≤ K ∧ nsq b1 b2 (pt T1 x) ≤ K) :
    ∀ t ∈ Icc T1 T2, ∀ x, R t x → nsq a1 a2 (pt t x) ≤ K ∧ nsq b1 b2 (pt t x) ≤ K := by
  set S : Set ℝ := {N | K ≤ N ∧ ∀ t ∈ Icc T1 T2, ∀ x, R t x → nsq a1 a2 (pt t x) ≤ N ∧ nsq b1 b2 (pt t x) ≤ N}
    with hS
  have hne : S.Nonempty := ⟨max K N0, le_max_left _ _, fun t ht x hx =>
    ⟨(hN t ht x hx).1.trans (le_max_right _ _), (hN t ht x hx).2.trans (le_max_right _ _)⟩⟩
  have hbd : BddBelow S := ⟨K, fun N hN => hN.1⟩
  have hmem : sInf S ∈ S := ⟨le_csInf hne fun N hN => hN.1, fun t ht x hx =>
    ⟨le_csInf hne fun N hN => (hN.2 t ht x hx).1, le_csInf hne fun N hN => (hN.2 t ht x hx).2⟩⟩
  set N := sInf S with hNdef
  have hq := Real.exp_pos (-(1 / 2 * (T2 - T1)))
  by_cases hT2 : T1 ≤ T2
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) hT2
  have hq1 : Real.exp (-(1 / 2 * (T2 - T1))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have step : N + (K - N) * Real.exp (-(1 / 2 * (T2 - T1))) ∈ S := by
    refine ⟨by nlinarith [hmem.1], fun t ht x hx => ⟨?_, ?_⟩⟩
    · exact max_step h hT hR hmem.1 (fun t ht x hx => (hmem.2 t ht x hx).2) (fun x hx => (hK x hx).1) t ht x hx
    · have := max_step h.swap hT hR.swap hmem.1 (K := K) (N := N) (T2 := T2)
        (fun t ht x hx => (hmem.2 t ht (-x) hx).1) (fun x hx => (hK (-x) hx).2) t ht (-x) (by simpa using hx)
      simpa [nsq] using this
  have h1 := csInf_le hbd step
  have h2 : N ≤ K := by nlinarith
  exact fun t ht x hx => ⟨(hmem.2 t ht x hx).1.trans h2, (hmem.2 t ht x hx).2.trans h2⟩

/-! ## 4. Periodic functions -/

theorem periodic_bound {F : Coord 2 → ℝ} (hℓ : 0 < ℓ) (hc : ∀ r : Coord 2, T0 < r 0 → ContinuousAt F r)
    (hp : ∀ t x, T0 < t → F (pt t (x + ℓ)) = F (pt t x)) {T1 : ℝ} (T2 : ℝ) (hT : T0 < T1) :
    ∃ N, ∀ t ∈ Icc T1 T2, ∀ x, F (pt t x) ≤ N := by
  have hcpt : IsCompact (Icc T1 T2 ×ˢ Icc 0 ℓ) := isCompact_Icc.prod isCompact_Icc
  have hpt : Continuous fun q : ℝ × ℝ => pt q.1 q.2 :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have hco : ContinuousOn (fun q : ℝ × ℝ => F (pt q.1 q.2)) (Icc T1 T2 ×ˢ Icc 0 ℓ) := fun q hq =>
    (ContinuousAt.comp (f := fun q : ℝ × ℝ => pt q.1 q.2) (hc _ (hT.trans_le hq.1.1))
      hpt.continuousAt).continuousWithinAt
  obtain ⟨N, hN⟩ := hcpt.bddAbove_image hco
  refine ⟨N, fun t ht x => ?_⟩
  have hper : Function.Periodic (fun x => F (pt t x)) ℓ := fun x => hp t x (hT.trans_le ht.1)
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hℓ x
  have hxy' : F (pt t x) = F (pt t y) := hxy
  rw [hxy']
  exact hN ⟨(t, y), ⟨ht, hy.1, hy.2.le⟩, rfl⟩

theorem NullSys.continuousAt_nsq (h : NullSys T0 ℓ a1 a2 b1 b2) (r : Coord 2) (hr : T0 < r 0) :
    ContinuousAt (nsq a1 a2) r := (differentiableAt_nsq (h.da1 hr) (h.da2 hr)).continuousAt

theorem NullSys.density_bound (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 : ℝ} (hT : T0 < T1) :
    ∃ K, 0 ≤ K ∧ ∀ t, T1 ≤ t → ∀ x, nsq a1 a2 (pt t x) ≤ K ∧ nsq b1 b2 (pt t x) ≤ K := by
  have key : ∀ T2, ∃ N, ∀ t ∈ Icc T1 T2, ∀ x, nsq a1 a2 (pt t x) ≤ N ∧ nsq b1 b2 (pt t x) ≤ N := fun T2 => by
    obtain ⟨N1, h1⟩ := periodic_bound h.pos h.continuousAt_nsq
      (fun t x ht => by simp only [nsq, h.pa1 t x ht, h.pa2 t x ht]) T2 hT
    obtain ⟨N2, h2⟩ := periodic_bound (F := nsq b1 b2) h.pos
      (fun r hr => (differentiableAt_nsq (h.db1 hr) (h.db2 hr)).continuousAt)
      (fun t x ht => by simp only [nsq, h.pb1 t x ht, h.pb2 t x ht]) T2 hT
    exact ⟨max N1 N2, fun t ht x => ⟨(h1 t ht x).trans (le_max_left _ _), (h2 t ht x).trans (le_max_right _ _)⟩⟩
  obtain ⟨K, hK⟩ := key T1
  have hK' := hK T1 ⟨le_rfl, le_rfl⟩
  refine ⟨K, (nsq_nonneg a1 a2 _).trans (hK' 0).1, fun t ht x => ?_⟩
  obtain ⟨N0, hN0⟩ := key t
  exact max_principle h (R := fun _ _ => True) hT (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun s hs y _ => hN0 s hs y) (fun y _ => hK' y) t ⟨ht, le_rfl⟩ x trivial

/-! ## 5. The transverse derivatives -/

/-- The forcing of the transverse derivative `Dp a` is controlled by `a₂`, `b₂` and `a − b`. -/
def forcing (K x1 x2 y1 y2 : ℝ) : ℝ :=
  6 * (K + 1) * (2 * K * (x2 ^ 2 + y2 ^ 2) + ((x1 - y1) ^ 2 + (x2 - y2) ^ 2))

theorem own_sq {K x1 x2 y1 y2 : ℝ} (hA : x1 * x1 + x2 * x2 ≤ K) :
    (x2 * y2 + (y1 - x1) / 2) ^ 2 + (-(x1 * y2) + (y2 - x2) / 2) ^ 2 ≤
      2 * K * y2 ^ 2 + ((x1 - y1) ^ 2 + (x2 - y2) ^ 2) / 2 := by
  nlinarith [sq_nonneg (x2 * y2 - (y1 - x1) / 2), sq_nonneg (-(x1 * y2) - (y2 - x2) / 2),
    mul_le_mul_of_nonneg_right hA (sq_nonneg y2)]

theorem forcing_sq {K x1 x2 u1 u2 v1 v2 : ℝ} (hK : 0 ≤ K) (hA : x1 * x1 + x2 * x2 ≤ K) :
    (x2 * v2 + v1 / 2 + u1) ^ 2 + (-(x1 * v2) + v2 / 2 + u2) ^ 2 ≤ 6 * (K + 1) * (u1 ^ 2 + u2 ^ 2 + (v1 ^ 2 + v2 ^ 2)) := by
  have h1 : (x2 * v2 + v1 / 2 + u1) ^ 2 ≤ 3 * (x2 ^ 2 * v2 ^ 2 + v1 ^ 2 / 4 + u1 ^ 2) := by
    nlinarith [sq_nonneg (x2 * v2 - v1 / 2), sq_nonneg (x2 * v2 - u1), sq_nonneg (v1 / 2 - u1)]
  have h2 : (-(x1 * v2) + v2 / 2 + u2) ^ 2 ≤ 3 * (x1 ^ 2 * v2 ^ 2 + v2 ^ 2 / 4 + u2 ^ 2) := by
    nlinarith [sq_nonneg (-(x1 * v2) - v2 / 2), sq_nonneg (-(x1 * v2) - u2), sq_nonneg (v2 / 2 - u2)]
  nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg v2), sq_nonneg v1, sq_nonneg v2, sq_nonneg u1, sq_nonneg u2,
    mul_nonneg hK (sq_nonneg v1), mul_nonneg hK (sq_nonneg v2), mul_nonneg hK (sq_nonneg u1),
    mul_nonneg hK (sq_nonneg u2)]

/-- The equation of the transverse derivative along the null curves. -/
theorem NullSys.Dm_c (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} (hr : T0 < r 0) :
    Dm (Dp a1) r = b2 r * Dp a2 r - 3 / 2 * Dp a1 r + (a2 r * Dp b2 r + Dp b1 r / 2 + Dm a1 r) ∧
    Dm (Dp a2) r = -(b2 r * Dp a1 r) - 3 / 2 * Dp a2 r + (-(a1 r * Dp b2 r) + Dp b2 r / 2 + Dm a2 r) := by
  have hev : ∀ᶠ q : Coord 2 in 𝓝 r, T0 < q 0 := (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hr)
  have d1 := h.da1 hr
  have d2 := h.da2 hr
  have d3 := h.db1 hr
  have d4 := h.db2 hr
  have q1 : DifferentiableAt ℝ (fun q => (b1 q - a1 q) / 2) r := by
    simp only [div_eq_mul_inv]; exact (d3.fun_sub d1).mul_const _
  have q2 : DifferentiableAt ℝ (fun q => (b2 q - a2 q) / 2) r := by
    simp only [div_eq_mul_inv]; exact (d4.fun_sub d2).mul_const _
  constructor
  · rw [Dm_Dp_comm (h.sa1 r hr), Dp_congr (hev.mono fun q hq => h.ea1 q hq),
      Dp_add (d2.fun_mul d4) q1, Dp_mul d2 d4,
      Dp_half (F := fun q => b1 q - a1 q), Dp_sub d3 d1]
    ring
  · rw [Dm_Dp_comm (h.sa2 r hr), Dp_congr (hev.mono fun q hq => h.ea2 q hq),
      Dp_add (d1.fun_mul d4).fun_neg q2, Dp_neg (F := fun q => a1 q * b2 q), Dp_mul d1 d4,
      Dp_half (F := fun q => b2 q - a2 q), Dp_sub d4 d2]
    ring

theorem NullSys.diff_c (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} (hr : T0 < r 0) :
    DifferentiableAt ℝ (Dp a1) r ∧ DifferentiableAt ℝ (Dp a2) r :=
  ⟨(contDiffAt_Dp (m := 1) (h.sa1 r hr) (by norm_num)).differentiableAt (by norm_num),
    (contDiffAt_Dp (m := 1) (h.sa2 r hr) (by norm_num)).differentiableAt (by norm_num)⟩

theorem NullSys.Dm_C_le (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} {K : ℝ} (hr : T0 < r 0) (hK : 0 ≤ K)
    (hA : nsq a1 a2 r ≤ K) (hB : nsq b1 b2 r ≤ K) :
    Dm (nsq (Dp a1) (Dp a2)) r ≤
      2 * (forcing K (a1 r) (a2 r) (b1 r) (b2 r) / 2 - nsq (Dp a1) (Dp a2) r) := by
  obtain ⟨d1, d2⟩ := h.diff_c hr
  obtain ⟨e1, e2⟩ := h.Dm_c hr
  rw [Dm_nsq d1 d2, e1, e2]
  have f1 := forcing_sq (u1 := Dm a1 r) (u2 := Dm a2 r) (v1 := Dp b1 r) (v2 := Dp b2 r) hK hA
  have g1 := own_sq (y1 := b1 r) (y2 := b2 r) hA
  have g2 := own_sq (y1 := a1 r) (y2 := a2 r) hB
  rw [← h.ea1 r hr, ← h.ea2 r hr] at g1
  rw [← h.eb1 r hr, ← h.eb2 r hr] at g2
  have hK1 : 0 ≤ 6 * (K + 1) := by linarith
  have f2 : 6 * (K + 1) * (Dm a1 r ^ 2 + Dm a2 r ^ 2 + (Dp b1 r ^ 2 + Dp b2 r ^ 2)) ≤
      forcing K (a1 r) (a2 r) (b1 r) (b2 r) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hK1
  unfold nsq
  set g := a2 r * Dp b2 r + Dp b1 r / 2 + Dm a1 r
  set g' := -(a1 r * Dp b2 r) + Dp b2 r / 2 + Dm a2 r
  nlinarith [sq_nonneg (Dp a1 r - g), sq_nonneg (Dp a2 r - g')]

theorem forcing_le {K x1 x2 y1 y2 : ℝ} (hK : 0 ≤ K) (hA : x1 * x1 + x2 * x2 ≤ K) (hB : y1 * y1 + y2 * y2 ≤ K) :
    forcing K x1 x2 y1 y2 ≤ 6 * (K + 1) * (4 * K * K + 4 * K) := by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h1 : x2 ^ 2 + y2 ^ 2 ≤ 2 * K := by nlinarith [mul_self_nonneg x1, mul_self_nonneg y1]
  nlinarith [sq_nonneg (x1 + y1), sq_nonneg (x2 + y2), mul_le_mul_of_nonneg_left h1 hK]

/-- Along a null curve the transverse derivative is damped toward the forcing. -/
theorem NullSys.c_step (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 t x K G : ℝ} (hT : T0 < T1) (ht : T1 ≤ t) (hK : 0 ≤ K)
    (hAB : ∀ s ∈ Icc T1 t, nsq a1 a2 (cm t x s) ≤ K ∧ nsq b1 b2 (cm t x s) ≤ K)
    (hG : ∀ s ∈ Icc T1 t, forcing K (a1 (cm t x s)) (a2 (cm t x s)) (b1 (cm t x s)) (b2 (cm t x s)) ≤ 2 * G) :
    nsq (Dp a1) (Dp a2) (pt t x) ≤ G + (nsq (Dp a1) (Dp a2) (cm t x T1) - G) * Real.exp (-(2 * (t - T1))) := by
  have hd := damp (f := fun s => nsq (Dp a1) (Dp a2) (cm t x s)) (f' := fun s => Dm (nsq (Dp a1) (Dp a2)) (cm t x s))
    (κ := 2) (N := G) ht
    (fun s hs => by
      have hr : T0 < cm t x s 0 := hT.trans_le hs.1
      exact hasDerivAt_cm (differentiableAt_nsq (h.diff_c hr).1 (h.diff_c hr).2))
    (fun s hs => by
      have hr : T0 < cm t x s 0 := hT.trans_le hs.1
      have := h.Dm_C_le hr hK (hAB s hs).1 (hAB s hs).2
      have := hG s hs
      linarith)
  simpa using hd

theorem periodic_partial {F : Coord 2 → ℝ} (hd : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r)
    (hp : ∀ t x, T0 < t → F (pt t (x + ℓ)) = F (pt t x)) (t x : ℝ) (ht : T0 < t) :
    coordPartial 0 F (pt t (x + ℓ)) = coordPartial 0 F (pt t x) ∧
      coordPartial 1 F (pt t (x + ℓ)) = coordPartial 1 F (pt t x) := by
  constructor
  · have e1 := hasDerivAt_tau (hd (pt t (x + ℓ)) ht)
    have e2 := hasDerivAt_tau (hd (pt t x) ht)
    refine (e1.congr_of_eventuallyEq ?_).unique e2
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (hp s x hs).symm
  · have e1 := (hasDerivAt_theta (hd (pt t (x + ℓ)) ht)).comp_add_const x ℓ
    have e2 := hasDerivAt_theta (hd (pt t x) ht)
    have e : (fun y => F (pt t (y + ℓ))) = fun y => F (pt t y) := by funext y; exact hp t y ht
    rw [e] at e1
    exact e1.unique e2

theorem periodic_Dp {F : Coord 2 → ℝ} (hd : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r)
    (hp : ∀ t x, T0 < t → F (pt t (x + ℓ)) = F (pt t x)) (t x : ℝ) (ht : T0 < t) :
    Dp F (pt t (x + ℓ)) = Dp F (pt t x) := by
  simp only [Dp, periodic_partial hd hp t x ht, pt_zero]

theorem periodic_Dm {F : Coord 2 → ℝ} (hd : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r)
    (hp : ∀ t x, T0 < t → F (pt t (x + ℓ)) = F (pt t x)) (t x : ℝ) (ht : T0 < t) :
    Dm F (pt t (x + ℓ)) = Dm F (pt t x) := by
  simp only [Dm, periodic_partial hd hp t x ht, pt_zero]

theorem NullSys.c_bound (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 : ℝ} (hT : T0 < T1) :
    ∃ H, 0 ≤ H ∧ ∀ t, T1 ≤ t → ∀ x, nsq (Dp a1) (Dp a2) (pt t x) ≤ H := by
  obtain ⟨K, hK, hAB⟩ := h.density_bound hT
  obtain ⟨N, hN⟩ := periodic_bound (F := nsq (Dp a1) (Dp a2)) h.pos
    (fun r hr => (differentiableAt_nsq (h.diff_c hr).1 (h.diff_c hr).2).continuousAt)
    (fun t x ht => by
      simp only [nsq, periodic_Dp (fun r hr => h.da1 hr) h.pa1 t x ht, periodic_Dp (fun r hr => h.da2 hr) h.pa2 t x ht])
    T1 hT
  have hN0 : 0 ≤ N := (nsq_nonneg _ _ _).trans (hN T1 ⟨le_rfl, le_rfl⟩ 0)
  set G := 6 * (K + 1) * (4 * K * K + 4 * K) / 2 with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨G + N, by linarith, fun t ht x => ?_⟩
  have hs := h.c_step (x := x) (G := G) hT ht hK (fun s hs => hAB s hs.1 _) (fun s hs => by
    have := forcing_le hK (hAB s hs.1 (x - Real.exp (-t) + Real.exp (-s))).1
      (hAB s hs.1 (x - Real.exp (-t) + Real.exp (-s))).2
    unfold cm; linarith)
  have h1 : nsq (Dp a1) (Dp a2) (cm t x T1) ≤ N := hN T1 ⟨le_rfl, le_rfl⟩ _
  have h2 := Real.exp_pos (-(2 * (t - T1)))
  have h3 : Real.exp (-(2 * (t - T1))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h1 h2.le, mul_nonneg hG0 h2.le, mul_nonneg hN0 (sub_nonneg.2 h3)]

/-! ## 6. All the bounds together -/

/-- `|F|`, `|Dp F|` and `|Dm F|` are at most `C` at all times `τ ≥ T1`. -/
def BddBy (T1 C : ℝ) (F : Coord 2 → ℝ) : Prop :=
  ∀ t, T1 ≤ t → ∀ x, |F (pt t x)| ≤ C ∧ |Dp F (pt t x)| ≤ C ∧ |Dm F (pt t x)| ≤ C

theorem abs_le_of_nsq {x y M : ℝ} (h : x * x + y * y ≤ M) : |x| ≤ M + 1 ∧ |y| ≤ M + 1 := by
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y,
    mul_self_nonneg (x - 1), mul_self_nonneg (x + 1), mul_self_nonneg (y - 1), mul_self_nonneg (y + 1)]

theorem NullSys.bdd_a (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 : ℝ} (hT : T0 < T1) :
    ∃ C, ∀ C', C ≤ C' → BddBy T1 C' a1 ∧ BddBy T1 C' a2 := by
  obtain ⟨K, hK, hAB⟩ := h.density_bound hT
  obtain ⟨H, hH, hc⟩ := h.c_bound hT
  have e : ∀ t, T1 ≤ t → ∀ x, Dm a1 (pt t x) * Dm a1 (pt t x) + Dm a2 (pt t x) * Dm a2 (pt t x) ≤
      2 * K * K + 2 * K := fun t ht x => by
    have h1 := own_sq (y1 := b1 (pt t x)) (y2 := b2 (pt t x)) (hAB t ht x).1
    rw [← h.ea1 _ (hT.trans_le ht), ← h.ea2 _ (hT.trans_le ht)] at h1
    have hA := (hAB t ht x).1
    have hB := (hAB t ht x).2
    unfold nsq at hA hB
    have h2 : b2 (pt t x) ^ 2 ≤ K := by nlinarith [mul_self_nonneg (b1 (pt t x))]
    nlinarith [mul_le_mul_of_nonneg_left h2 hK, sq_nonneg (a1 (pt t x) + b1 (pt t x)),
      sq_nonneg (a2 (pt t x) + b2 (pt t x))]
  refine ⟨max (K + 1) (max (H + 1) (2 * K * K + 2 * K + 1)), fun C' hC => ⟨fun t ht x => ⟨?_, ?_, ?_⟩, fun t ht x => ⟨?_, ?_, ?_⟩⟩⟩
  · exact (abs_le_of_nsq (hAB t ht x).1).1.trans ((le_max_left _ _).trans hC)
  · exact (abs_le_of_nsq (hc t ht x)).1.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  · exact (abs_le_of_nsq (e t ht x)).1.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hC)
  · exact (abs_le_of_nsq (hAB t ht x).1).2.trans ((le_max_left _ _).trans hC)
  · exact (abs_le_of_nsq (hc t ht x)).2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  · exact (abs_le_of_nsq (e t ht x)).2.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hC)

theorem BddBy.unrefl {T1 C : ℝ} {F : Coord 2 → ℝ} (hT : T0 < T1)
    (hd : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r) (h : BddBy T1 C fun r => F (refl r)) : BddBy T1 C F := by
  intro t ht x
  obtain ⟨h1, h2, h3⟩ := h t ht (-x)
  have hr : DifferentiableAt ℝ F (refl (pt t (-x))) := hd _ (hT.trans_le ht)
  rw [Dp_refl hr] at h2
  rw [Dm_refl hr] at h3
  simp only [refl_pt, neg_neg] at h1 h2 h3
  exact ⟨h1, h3, h2⟩

/-- **Uniform bounds.** For a periodic solution, the null velocities and their null derivatives are bounded for `τ ≥ T1`. -/
theorem NullSys.exists_bounds (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 : ℝ} (hT : T0 < T1) :
    ∃ C, 1 ≤ C ∧ BddBy T1 C a1 ∧ BddBy T1 C a2 ∧ BddBy T1 C b1 ∧ BddBy T1 C b2 := by
  obtain ⟨C1, h1⟩ := h.bdd_a hT
  obtain ⟨C2, h2⟩ := h.swap.bdd_a hT
  have e1 := h1 (max 1 (max C1 C2)) ((le_max_left _ _).trans (le_max_right _ _))
  have e2 := h2 (max 1 (max C1 C2)) ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨_, le_max_left _ _, e1.1, e1.2, e2.1.unrefl hT fun r hr => h.db1 hr, e2.2.unrefl hT fun r hr => h.db2 hr⟩

/-- A bounded function varies by at most `C e^τ |Δθ|` in `θ`. -/
theorem BddBy.theta {T1 C : ℝ} {F : Coord 2 → ℝ} (hT : T0 < T1)
    (hd : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r) (h : BddBy T1 C F) {t : ℝ} (ht : T1 ≤ t) (x y : ℝ) :
    |F (pt t y) - F (pt t x)| ≤ C * Real.exp t * |y - x| := by
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => F (pt t z)) (f' := fun z => coordPartial 1 F (pt t z)) (C := C * Real.exp t) (x := x) (y := y)
    (fun z _ => (hasDerivAt_theta (hd (pt t z) (hT.trans_le ht))).hasDerivWithinAt)
    (fun z _ => by
      obtain ⟨-, h2, h3⟩ := h t ht z
      rw [coordPartial_one_eq, pt_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos t), mul_comm C]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos t).le
      rw [abs_le] at h2 h3 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2])
    (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using this

end Sys

end RH.GravityLaw.Gowdy
