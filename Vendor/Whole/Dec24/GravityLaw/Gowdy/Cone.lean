import Vendor.Whole.Dec24.GravityLaw.Gowdy.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The densities near one point of the circle

* `near_max_cone`: where `|a|²` is nearly the maximum over the backward null cone, `|a|²` and `|b|²` are nearly that
  maximum and `a − b` is nearly zero on the whole cone, over any fixed interval of `τ`.
* `cone_limit`: for every `θ₀` there is an `L ≥ 0` such that on `|θ − θ₀| ≤ e^(−τ)`, as `τ → ∞`,
  `|a|² → L`, `|b|² → L` and `a − b → 0`, uniformly.

On the proof path: `a − b` is twice `e^(−τ)` times the `θ`-derivative, so this is the decoupling of the points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology
open Filter Set

variable {T0 ℓ : ℝ} {a1 a2 b1 b2 : Coord 2 → ℝ}

/-! ## 1. Bounded families -/

section Bdd

variable {T1 C D : ℝ} {F G : Coord 2 → ℝ}

theorem BddBy.sub (hT : T0 < T1) (dF : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r)
    (dG : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ G r) (hF : BddBy T1 C F) (hG : BddBy T1 D G) :
    BddBy T1 (C + D) fun r => F r - G r := fun t ht x => by
  have hr : T0 < pt t x 0 := hT.trans_le ht
  obtain ⟨f1, f2, f3⟩ := hF t ht x
  obtain ⟨g1, g2, g3⟩ := hG t ht x
  rw [Dp_sub (dF _ hr) (dG _ hr), Dm_sub (dF _ hr) (dG _ hr)]
  exact ⟨(abs_sub _ _).trans (add_le_add f1 g1), (abs_sub _ _).trans (add_le_add f2 g2),
    (abs_sub _ _).trans (add_le_add f3 g3)⟩

theorem abs_two_terms {x y u v C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) (hu : |u| ≤ C) (hv : |v| ≤ C) :
    |2 * (x * u + y * v)| ≤ 4 * C ^ 2 := by
  have h1 : |x * u| ≤ C * C := by
    rw [abs_mul]; exact mul_le_mul hx hu (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h2 : |y * v| ≤ C * C := by
    rw [abs_mul]; exact mul_le_mul hy hv (abs_nonneg _) ((abs_nonneg _).trans hy)
  rw [abs_le] at *
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem Dp_nsq {x y : Coord 2 → ℝ} {r : Coord 2} (hx : DifferentiableAt ℝ x r) (hy : DifferentiableAt ℝ y r) :
    Dp (nsq x y) r = 2 * (x r * Dp x r + y r * Dp y r) := by
  unfold nsq
  rw [Dp_add (hx.fun_mul hx) (hy.fun_mul hy), Dp_mul hx hx, Dp_mul hy hy]; ring

theorem BddBy.nsq (hT : T0 < T1) (dF : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r)
    (dG : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ G r) (hF : BddBy T1 C F) (hG : BddBy T1 C G) :
    BddBy T1 (4 * C ^ 2) (nsq F G) := fun t ht x => by
  have hr : T0 < pt t x 0 := hT.trans_le ht
  obtain ⟨f1, f2, f3⟩ := hF t ht x
  obtain ⟨g1, g2, g3⟩ := hG t ht x
  rw [Dp_nsq (dF _ hr) (dG _ hr), Dm_nsq (dF _ hr) (dG _ hr)]
  refine ⟨?_, abs_two_terms f1 g1 f2 g2, abs_two_terms f1 g1 f3 g3⟩
  have h := abs_two_terms f1 g1 f1 g1
  have h0 := nsq_nonneg F G (pt t x)
  rw [abs_of_nonneg h0]
  have := (abs_le.1 h).2
  unfold Gowdy.nsq at h0 ⊢
  linarith

theorem BddBy.toRefl (hT : T0 < T1) (dF : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ F r) (hF : BddBy T1 C F) :
    BddBy T1 C fun r => F (refl r) := fun t ht x => by
  have hr : DifferentiableAt ℝ F (refl (pt t x)) := dF _ (hT.trans_le ht)
  obtain ⟨f1, f2, f3⟩ := hF t ht (-x)
  rw [Dp_refl hr, Dm_refl hr]
  exact ⟨f1, f3, f2⟩

end Bdd

/-- The four null velocities and their derivatives are bounded by `C` for `τ ≥ T1`. -/
structure Good (T1 C : ℝ) (a1 a2 b1 b2 : Coord 2 → ℝ) : Prop where
  one : 1 ≤ C
  a1 : BddBy T1 C a1
  a2 : BddBy T1 C a2
  b1 : BddBy T1 C b1
  b2 : BddBy T1 C b2

theorem NullSys.exists_good (h : NullSys T0 ℓ a1 a2 b1 b2) {T1 : ℝ} (hT : T0 < T1) :
    ∃ C, Good T1 C a1 a2 b1 b2 := by
  obtain ⟨C, h0, h1, h2, h3, h4⟩ := h.exists_bounds hT
  exact ⟨C, h0, h1, h2, h3, h4⟩

theorem Good.swap {T1 C : ℝ} (hT : T0 < T1) (h : NullSys T0 ℓ a1 a2 b1 b2) (g : Good T1 C a1 a2 b1 b2) :
    Good T1 C (fun r => b1 (refl r)) (fun r => b2 (refl r)) (fun r => a1 (refl r)) (fun r => a2 (refl r)) :=
  ⟨g.one, g.b1.toRefl hT fun _ hr => h.db1 hr, g.b2.toRefl hT fun _ hr => h.db2 hr,
    g.a1.toRefl hT fun _ hr => h.da1 hr, g.a2.toRefl hT fun _ hr => h.da2 hr⟩

/-- `|a − b|²`. -/
def gap (a1 a2 b1 b2 : Coord 2 → ℝ) : Coord 2 → ℝ := nsq (fun r => a1 r - b1 r) (fun r => a2 r - b2 r)

theorem gap_nonneg (a1 a2 b1 b2 : Coord 2 → ℝ) (r : Coord 2) : 0 ≤ gap a1 a2 b1 b2 r := nsq_nonneg _ _ _

theorem gap_comm (a1 a2 b1 b2 : Coord 2 → ℝ) (r : Coord 2) : gap a1 a2 b1 b2 r = gap b1 b2 a1 a2 r := by
  unfold gap nsq; ring

section

variable {T1 C : ℝ}

theorem NullSys.diffA (h : NullSys T0 ℓ a1 a2 b1 b2) (r : Coord 2) (hr : T0 < r 0) :
    DifferentiableAt ℝ (nsq a1 a2) r := differentiableAt_nsq (h.da1 hr) (h.da2 hr)
theorem NullSys.diffB (h : NullSys T0 ℓ a1 a2 b1 b2) (r : Coord 2) (hr : T0 < r 0) :
    DifferentiableAt ℝ (nsq b1 b2) r := differentiableAt_nsq (h.db1 hr) (h.db2 hr)
theorem NullSys.diffG (h : NullSys T0 ℓ a1 a2 b1 b2) (r : Coord 2) (hr : T0 < r 0) :
    DifferentiableAt ℝ (gap a1 a2 b1 b2) r :=
  differentiableAt_nsq ((h.da1 hr).fun_sub (h.db1 hr)) ((h.da2 hr).fun_sub (h.db2 hr))

theorem Good.bA (hT : T0 < T1) (h : NullSys T0 ℓ a1 a2 b1 b2) (g : Good T1 C a1 a2 b1 b2) :
    BddBy T1 (4 * C ^ 2) (nsq a1 a2) := g.a1.nsq hT (fun _ hr => h.da1 hr) (fun _ hr => h.da2 hr) g.a2
theorem Good.bB (hT : T0 < T1) (h : NullSys T0 ℓ a1 a2 b1 b2) (g : Good T1 C a1 a2 b1 b2) :
    BddBy T1 (4 * C ^ 2) (nsq b1 b2) := g.b1.nsq hT (fun _ hr => h.db1 hr) (fun _ hr => h.db2 hr) g.b2
theorem Good.bG (hT : T0 < T1) (h : NullSys T0 ℓ a1 a2 b1 b2) (g : Good T1 C a1 a2 b1 b2) :
    BddBy T1 (4 * (C + C) ^ 2) (gap a1 a2 b1 b2) :=
  (g.a1.sub hT (fun _ hr => h.da1 hr) (fun _ hr => h.db1 hr) g.b1).nsq hT
    (fun _ hr => (h.da1 hr).fun_sub (h.db1 hr)) (fun _ hr => (h.da2 hr).fun_sub (h.db2 hr))
    (g.a2.sub hT (fun _ hr => h.da2 hr) (fun _ hr => h.db2 hr) g.b2)

/-! ## 2. Along one null curve -/

theorem near_max_line (h : NullSys T0 ℓ a1 a2 b1 b2) (hT : T0 < T1) (g : Good T1 C a1 a2 b1 b2) {ε S : ℝ}
    (hε : 0 < ε) (_hS : 0 ≤ S) :
    ∃ η, 0 < η ∧ ∀ L t x, T1 + S + 1 ≤ t →
      (∀ s ∈ Icc (t - S - 1) t, nsq a1 a2 (cm t x s) ≤ L + η ∧ nsq b1 b2 (cm t x s) ≤ L + η) →
      L - η ≤ nsq a1 a2 (pt t x) → ∀ s ∈ Icc (t - S) t,
        L - ε ≤ nsq a1 a2 (cm t x s) ∧ L - ε ≤ nsq b1 b2 (cm t x s) ∧ gap a1 a2 b1 b2 (cm t x s) ≤ ε := by
  have hC := g.one
  set H : ℝ := 4 * C ^ 2 + 4 * (C + C) ^ 2 with hH
  have hH0 : 0 < H := by positivity
  set δ : ℝ := min 1 (ε / (2 * H)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδH : H * δ ≤ ε / 2 := by
    have : δ ≤ ε / (2 * H) := min_le_right _ _
    calc H * δ ≤ H * (ε / (2 * H)) := mul_le_mul_of_nonneg_left this hH0.le
      _ = ε / 2 := by field_simp
  have hq : Real.exp (-(1 / 2 * δ)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set m : ℝ := min ε (ε / 2 * (1 - Real.exp (-(1 / 2 * δ))) / 2) with hm
  have hm0 : 0 < m := lt_min hε (by have := sub_pos.2 hq; positivity)
  have hE := Real.exp_pos ((S + 1) / 2)
  refine ⟨m / (2 * Real.exp ((S + 1) / 2)), by positivity, fun L t x ht hb htop s hs => ?_⟩
  set η := m / (2 * Real.exp ((S + 1) / 2)) with hη
  have hη0 : 0 < η := by positivity
  have hηm : 2 * η * Real.exp ((S + 1) / 2) = m := by rw [hη]; field_simp
  have hT0 : ∀ u ∈ Icc (t - S - 1) t, T0 < cm t x u 0 := fun u hu => by
    have : t - S - 1 ≤ u := hu.1
    show T0 < u; linarith
  -- the defect `f` and its forcing `w`
  set f : ℝ → ℝ := fun u => L + η - nsq a1 a2 (cm t x u) with hf
  set w : ℝ → ℝ := fun u => (L + η - nsq b1 b2 (cm t x u)) + gap a1 a2 b1 b2 (cm t x u) with hw
  have hfd : ∀ u ∈ Icc (t - S - 1) t, HasDerivAt f (1 / 2 * w u - 1 / 2 * f u) u := fun u hu => by
    have h1 := (hasDerivAt_cm (h.diffA _ (hT0 u hu))).const_sub (L + η)
    refine h1.congr_deriv ?_
    rw [h.Dm_A (hT0 u hu)]
    simp only [hf, hw, gap, nsq]; ring
  have hwd : ∀ u ∈ Icc (t - S - 1) t, HasDerivAt w (-Dm (nsq b1 b2) (cm t x u) + Dm (gap a1 a2 b1 b2) (cm t x u)) u :=
    fun u hu => ((hasDerivAt_cm (h.diffB _ (hT0 u hu))).const_sub (L + η)).fun_add
      (hasDerivAt_cm (h.diffG _ (hT0 u hu)))
  have hf0 : ∀ u ∈ Icc (t - S - 1) t, 0 ≤ f u := fun u hu => sub_nonneg.2 (hb u hu).1
  have hw0 : ∀ u ∈ Icc (t - S - 1) t, 0 ≤ w u := fun u hu =>
    add_nonneg (sub_nonneg.2 (hb u hu).2) (gap_nonneg _ _ _ _ _)
  have hft : f t ≤ 2 * η := by simp only [hf, cm_self]; linarith
  have hfm : ∀ u ∈ Icc (t - S - 1) t, f u ≤ m := fun u hu => by
    have h1 := damp_ge (κ := 1 / 2) (N := 0) hu.2 (fun v hv => hfd v ⟨hu.1.trans hv.1, hv.2⟩)
      (fun v hv => by have := hw0 v ⟨hu.1.trans hv.1, hv.2⟩; linarith)
    have h2 : f u * Real.exp (-(1 / 2 * (t - u))) ≤ 2 * η := by linarith
    have h3 : Real.exp (-((S + 1) / 2)) ≤ Real.exp (-(1 / 2 * (t - u))) := Real.exp_le_exp.2 (by linarith [hu.1])
    have h4 : f u * Real.exp (-((S + 1) / 2)) ≤ 2 * η := (mul_le_mul_of_nonneg_left h3 (hf0 u hu)).trans h2
    calc f u = f u * Real.exp (-((S + 1) / 2)) * Real.exp ((S + 1) / 2) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 2 * η * Real.exp ((S + 1) / 2) := mul_le_mul_of_nonneg_right h4 hE.le
      _ = m := hηm
  have hs' : s ∈ Icc (t - S - 1) t := ⟨by linarith [hs.1], hs.2⟩
  have hwε : w s ≤ ε := by
    by_contra hcon
    push Not at hcon
    have hsub : Icc (s - δ) s ⊆ Icc (t - S - 1) t := fun v hv => ⟨by linarith [hv.1, hs.1], hv.2.trans hs.2⟩
    have hlow : ∀ v ∈ Icc (s - δ) s, ε / 2 ≤ w v := fun v hv => by
      have h1 := (convex_Icc (s - δ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := w) (C := H)
        (fun z hz => (hwd z (hsub hz)).hasDerivWithinAt) (fun z hz => by
          have hz1 : T1 ≤ z := by linarith [(hsub hz).1]
          have e1 := (g.bB hT h z hz1 (x - Real.exp (-t) + Real.exp (-z))).2.2
          have e2 := (g.bG hT h z hz1 (x - Real.exp (-t) + Real.exp (-z))).2.2
          rw [Real.norm_eq_abs]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
          exact add_le_add e1 e2) hv (right_mem_Icc.2 (by linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hv.2] : 0 ≤ s - v)] at h1
      have h2 : H * (s - v) ≤ H * δ := mul_le_mul_of_nonneg_left (by linarith [hv.1]) hH0.le
      linarith [(abs_le.1 h1).2]
    have h1 := damp_ge (κ := 1 / 2) (N := ε / 2) (by linarith : s - δ ≤ s) (fun v hv => hfd v (hsub hv))
      (fun v hv => by have := hlow v hv; linarith)
    have h2 := hf0 (s - δ) (hsub (left_mem_Icc.2 (by linarith)))
    have h3 := hfm s hs'
    have h4 : m ≤ ε / 2 * (1 - Real.exp (-(1 / 2 * δ))) / 2 := min_le_right _ _
    rw [sub_sub_cancel] at h1
    have h5 := mul_nonneg h2 (Real.exp_pos (-(1 / 2 * δ))).le
    have h6 : 0 < ε / 2 * (1 - Real.exp (-(1 / 2 * δ))) := mul_pos (by linarith) (sub_pos.2 hq)
    nlinarith
  have e1 := hfm s hs'
  have e2 : m ≤ ε := min_le_left _ _
  have e3 := (hb s hs').2
  have e4 := gap_nonneg a1 a2 b1 b2 (cm t x s)
  simp only [hf] at e1
  simp only [hw] at hwε
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## 3. On the whole backward cone -/

theorem near_max_cone (h : NullSys T0 ℓ a1 a2 b1 b2) (hT : T0 < T1) (g : Good T1 C a1 a2 b1 b2) {ε S : ℝ}
    (hε : 0 < ε) (hS : 0 ≤ S) :
    ∃ η, 0 < η ∧ ∀ L t x, T1 + 2 * S + 1 ≤ t →
      (∀ s ∈ Icc (t - 2 * S - 1) t, ∀ y, |y - x| ≤ Real.exp (-s) - Real.exp (-t) →
        nsq a1 a2 (pt s y) ≤ L + η ∧ nsq b1 b2 (pt s y) ≤ L + η) →
      L - η ≤ nsq a1 a2 (pt t x) → ∀ s ∈ Icc (t - S) t, ∀ y, |y - x| ≤ Real.exp (-s) - Real.exp (-t) →
        L - ε ≤ nsq a1 a2 (pt s y) ∧ L - ε ≤ nsq b1 b2 (pt s y) ∧ gap a1 a2 b1 b2 (pt s y) ≤ ε := by
  obtain ⟨η1, h1, H1⟩ := near_max_line h.swap hT (g.swap hT h) hε hS
  obtain ⟨η2, h2, H2⟩ := near_max_line h hT g (lt_min h1 hε) hS
  refine ⟨min η1 η2, lt_min h1 h2, fun L t x ht hb htop s hs y hy => ?_⟩
  have m1 : min η1 η2 ≤ η1 := min_le_left _ _
  have m2 : min η1 η2 ≤ η2 := min_le_right _ _
  have hy' := abs_le.1 hy
  have pt' := Real.exp_pos (-t)
  -- the corner
  set z : ℝ := (y - x + Real.exp (-t) + Real.exp (-s)) / 2 with hz
  have z1 : Real.exp (-t) ≤ z := by rw [hz]; linarith [hy'.1]
  have z2 : z ≤ Real.exp (-s) := by rw [hz]; linarith [hy'.2]
  have hz0 : 0 < z := pt'.trans_le z1
  set u : ℝ := -Real.log z with hu
  have ez : Real.exp (-u) = z := by rw [hu, neg_neg, Real.exp_log hz0]
  have u1 : u ≤ t := by have := (Real.exp_le_exp.1 (z1.trans ez.ge)); linarith
  have u2 : s ≤ u := by have := (Real.exp_le_exp.1 (ez.le.trans z2)); linarith
  have hline := H2 L t x (by linarith) (fun v hv => by
    have hev : Real.exp (-t) ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith [hv.2])
    have := hb v ⟨by linarith [hv.1], hv.2⟩ (x - Real.exp (-t) + Real.exp (-v)) (by rw [abs_le]; constructor <;> linarith)
    exact ⟨this.1.trans (by linarith), this.2.trans (by linarith)⟩) (by linarith) u ⟨by linarith [hs.1], u1⟩
  set c : ℝ := x - Real.exp (-t) + Real.exp (-u) with hc
  have hBu : L - η1 ≤ nsq b1 b2 (pt u c) := by
    have := hline.2.1; have h3 : min η1 ε ≤ η1 := min_le_left _ _
    have h4 : cm t x u = pt u c := rfl
    rw [h4] at this; linarith
  have key := H1 L u (-c) (by linarith [hs.1]) (fun v hv => by
    have e : ∀ x1 x2 : Coord 2 → ℝ, nsq (fun r => x1 (refl r)) (fun r => x2 (refl r)) (cm u (-c) v) =
        nsq x1 x2 (pt v (c + Real.exp (-u) - Real.exp (-v))) := fun x1 x2 => by
      simp only [nsq, cm, refl_pt]
      rw [show -(-c - Real.exp (-u) + Real.exp (-v)) = c + Real.exp (-u) - Real.exp (-v) by ring]
    rw [e, e]
    have hev : Real.exp (-u) ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith [hv.2])
    have := hb v ⟨by linarith [hv.1, hs.1], hv.2.trans u1⟩ (c + Real.exp (-u) - Real.exp (-v))
      (by rw [abs_le, hc]; constructor <;> linarith)
    exact ⟨this.2.trans (by linarith), this.1.trans (by linarith)⟩)
    (by simpa [nsq] using hBu) s ⟨by linarith [hs.1], u2⟩
  have ey : refl (cm u (-c) s) = pt s y := by
    simp only [cm, refl_pt]; congr 1; rw [hc, ez, hz]; ring
  have e1 : nsq (fun r => b1 (refl r)) (fun r => b2 (refl r)) (cm u (-c) s) = nsq b1 b2 (pt s y) := by
    simp only [nsq, ey]
  have e2 : nsq (fun r => a1 (refl r)) (fun r => a2 (refl r)) (cm u (-c) s) = nsq a1 a2 (pt s y) := by
    simp only [nsq, ey]
  have e3 : gap (fun r => b1 (refl r)) (fun r => b2 (refl r)) (fun r => a1 (refl r)) (fun r => a2 (refl r))
      (cm u (-c) s) = gap a1 a2 b1 b2 (pt s y) := by
    rw [gap_comm a1]; simp only [gap, nsq, ey]
  rw [e1, e2, e3] at key
  exact ⟨key.2.1, key.1, key.2.2⟩

/-! ## 4. The limit on the shrinking interval -/

theorem backClosed_cone (T1 θ : ℝ) : BackClosed T1 fun t x => |x - θ| ≤ Real.exp (-t) := by
  intro s t x _ hst hx
  have h1 : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  have h2 := abs_le.1 hx
  constructor <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h2.1, h2.2]

theorem exists_exp_small (X : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S, 0 ≤ S ∧ X * Real.exp (-S) ≤ ε := by
  have h : Tendsto (fun S => X * Real.exp (-S)) atTop (𝓝 (X * 0)) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul X
  rw [mul_zero] at h
  obtain ⟨S, h1, h2⟩ := ((h.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  exact ⟨S, h2, h1.le⟩

/-- **The limit of the densities at a point.** On the interval `|θ − θ₀| ≤ e^(−τ)`, as `τ → ∞`, `|a|²` and `|b|²` tend to
one number `L` and `a − b` tends to `0`, uniformly. -/
theorem cone_limit (h : NullSys T0 ℓ a1 a2 b1 b2) (θ : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ ε, 0 < ε → ∃ τ, T0 < τ ∧ ∀ t, τ ≤ t → ∀ x, |x - θ| ≤ Real.exp (-t) →
      |nsq a1 a2 (pt t x) - L| ≤ ε ∧ |nsq b1 b2 (pt t x) - L| ≤ ε ∧ gap a1 a2 b1 b2 (pt t x) ≤ ε := by
  obtain ⟨T1, hT⟩ : ∃ T1, T0 < T1 := ⟨T0 + 1, by linarith⟩
  obtain ⟨C, g⟩ := h.exists_good hT
  obtain ⟨K, hK, hAB⟩ := h.density_bound hT
  set S : Set ℝ := {N | ∃ t, T1 ≤ t ∧ ∀ x, |x - θ| ≤ Real.exp (-t) → nsq a1 a2 (pt t x) ≤ N ∧ nsq b1 b2 (pt t x) ≤ N}
    with hSdef
  have hne : S.Nonempty := ⟨K, T1, le_rfl, fun x _ => hAB T1 le_rfl x⟩
  have hbd : BddBelow S := ⟨0, by
    rintro N ⟨t, -, hN⟩
    exact (nsq_nonneg a1 a2 _).trans (hN θ (by simpa using (Real.exp_pos (-t)).le)).1⟩
  have hL0 : 0 ≤ sInf S := le_csInf hne (by
    rintro N ⟨t, -, hN⟩
    exact (nsq_nonneg a1 a2 _).trans (hN θ (by simpa using (Real.exp_pos (-t)).le)).1)
  set L := sInf S with hL
  have upper : ∀ η, 0 < η → ∃ t0, T1 ≤ t0 ∧ ∀ t, t0 ≤ t → ∀ x, |x - θ| ≤ Real.exp (-t) →
      nsq a1 a2 (pt t x) ≤ L + η ∧ nsq b1 b2 (pt t x) ≤ L + η := fun η hη => by
    obtain ⟨N, ⟨t0, ht0, hN⟩, hNL⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf S < L + η)
    refine ⟨t0, ht0, fun t ht x hx => ?_⟩
    have := max_principle h (T1 := t0) (T2 := t) (N0 := K) (hT.trans_le ht0) (backClosed_cone t0 θ)
      (fun s hs y _ => hAB s (ht0.trans hs.1) y) hN t ⟨ht, le_rfl⟩ x hx
    exact ⟨this.1.trans hNL.le, this.2.trans hNL.le⟩
  have lower : ∀ η, 0 < η → ∀ t, T1 ≤ t → ∃ x, |x - θ| ≤ Real.exp (-t) ∧
      (L - η ≤ nsq a1 a2 (pt t x) ∨ L - η ≤ nsq b1 b2 (pt t x)) := fun η hη t ht => by
    by_contra hcon
    push Not at hcon
    have : L ≤ L - η := csInf_le hbd ⟨t, ht, fun x hx => ⟨(hcon x hx).1.le, (hcon x hx).2.le⟩⟩
    linarith
  refine ⟨L, hL0, fun ε hε => ?_⟩
  have hC := g.one
  set X : ℝ := 4 * (C + C) ^ 2 with hX
  have hX0 : 0 < X := by positivity
  have hX4 : 4 * C ^ 2 ≤ X := by rw [hX]; nlinarith
  obtain ⟨R, hR0, hR⟩ := exists_exp_small (2 * X) (half_pos hε)
  obtain ⟨η1, h1, H1⟩ := near_max_cone h hT g (half_pos hε) hR0
  obtain ⟨η2, h2, H2⟩ := near_max_cone h.swap hT (g.swap hT h) (half_pos hε) hR0
  set η := min ε (min η1 η2) with hη
  have hη0 : 0 < η := lt_min hε (lt_min h1 h2)
  have η1' : η ≤ η1 := (min_le_right _ _).trans (min_le_left _ _)
  have η2' : η ≤ η2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t0, ht0, hup⟩ := upper η hη0
  refine ⟨t0 + 2 * R + 1, by linarith, fun t ht x hx => ?_⟩
  -- a nearly maximal point at the later time `t + R`
  obtain ⟨x1, hx1, hnear⟩ := lower η hη0 (t + R) (by linarith)
  set w : ℝ := Real.exp (-t) - Real.exp (-(t + R)) with hw
  have hw0 : 0 ≤ w := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have hxa := abs_le.1 hx
  have hxb := abs_le.1 hx1
  have hcone : ∀ s, t0 ≤ s → s ≤ t + R → ∀ y, |y - x1| ≤ Real.exp (-s) - Real.exp (-(t + R)) →
      nsq a1 a2 (pt s y) ≤ L + η ∧ nsq b1 b2 (pt s y) ≤ L + η := fun s hs _ y hy => by
    have := abs_le.1 hy
    exact hup s hs y (by rw [abs_le]; constructor <;> linarith [this.1, this.2])
  have hall : ∀ y, |y - x1| ≤ w → L - ε / 2 ≤ nsq a1 a2 (pt t y) ∧ L - ε / 2 ≤ nsq b1 b2 (pt t y) ∧
      gap a1 a2 b1 b2 (pt t y) ≤ ε / 2 := by
    rcases hnear with hA | hB
    · exact H1 L (t + R) x1 (by linarith) (fun s hs y hy => by
        have := hcone s (by linarith [hs.1]) hs.2 y hy
        exact ⟨this.1.trans (by linarith), this.2.trans (by linarith)⟩) (by linarith) t ⟨by linarith, by linarith⟩
    · intro y hy
      have key := H2 L (t + R) (-x1) (by linarith) (fun s hs y hy => by
        have := hcone s (by linarith [hs.1]) hs.2 (-y) (by rwa [show -y - x1 = -(y - -x1) by ring, abs_neg])
        have e1 : nsq (fun r => b1 (refl r)) (fun r => b2 (refl r)) (pt s y) = nsq b1 b2 (pt s (-y)) := rfl
        have e2 : nsq (fun r => a1 (refl r)) (fun r => a2 (refl r)) (pt s y) = nsq a1 a2 (pt s (-y)) := rfl
        rw [e1, e2]
        exact ⟨this.2.trans (by linarith), this.1.trans (by linarith)⟩)
        (by
          have e1 : nsq (fun r => b1 (refl r)) (fun r => b2 (refl r)) (pt (t + R) (-x1)) =
            nsq b1 b2 (pt (t + R) x1) := by simp only [nsq, refl_pt, neg_neg]
          rw [e1]; linarith)
        t ⟨by linarith, by linarith⟩ (-y) (by rwa [show -y - -x1 = -(y - x1) by ring, abs_neg])
      have e1 : nsq (fun r => b1 (refl r)) (fun r => b2 (refl r)) (pt t (-y)) = nsq b1 b2 (pt t y) := by
        simp only [nsq, refl_pt, neg_neg]
      have e2 : nsq (fun r => a1 (refl r)) (fun r => a2 (refl r)) (pt t (-y)) = nsq a1 a2 (pt t y) := by
        simp only [nsq, refl_pt, neg_neg]
      have e3 : gap (fun r => b1 (refl r)) (fun r => b2 (refl r)) (fun r => a1 (refl r)) (fun r => a2 (refl r))
          (pt t (-y)) = gap a1 a2 b1 b2 (pt t y) := by
        rw [gap_comm a1]; simp only [gap, nsq, refl_pt, neg_neg]
      rw [e1, e2, e3] at key
      exact ⟨key.2.1, key.1, key.2.2⟩
  -- the nearest point of the cone
  obtain ⟨y, hy1, hy2⟩ : ∃ y, |y - x1| ≤ w ∧ |x - y| ≤ 2 * Real.exp (-(t + R)) := by
    rcases le_total x (x1 - w) with hc | hc
    · exact ⟨x1 - w, by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩
    rcases le_total x (x1 + w) with hc' | hc'
    · exact ⟨x, by rw [abs_le]; constructor <;> linarith, by simpa using (Real.exp_pos _).le⟩
    · exact ⟨x1 + w, by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩
  have ht1 : T1 ≤ t := by linarith
  have small : X * Real.exp t * |x - y| ≤ ε / 2 := by
    calc X * Real.exp t * |x - y| ≤ X * Real.exp t * (2 * Real.exp (-(t + R))) :=
          mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = 2 * X * (Real.exp t * Real.exp (-(t + R))) := by ring
      _ = 2 * X * Real.exp (-R) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ ε / 2 := hR
  have hle : 4 * C ^ 2 * Real.exp t * |x - y| ≤ X * Real.exp t * |x - y| := by gcongr
  have k1 := (abs_le.1 (((g.bA hT h).theta hT h.diffA ht1 y x).trans (hle.trans small)))
  have k2 := (abs_le.1 (((g.bB hT h).theta hT h.diffB ht1 y x).trans (hle.trans small)))
  have k3 := (abs_le.1 (((g.bG hT h).theta hT h.diffG ht1 y x).trans small))
  obtain ⟨m1, m2, m3⟩ := hall y hy1
  obtain ⟨n1, n2⟩ := hup t (by linarith) x hx
  have hηε : η ≤ ε := min_le_left _ _
  refine ⟨?_, ?_, by linarith [k3.2]⟩ <;> rw [abs_le] <;> constructor <;> linarith [k1.1, k2.1]

end

end RH.GravityLaw.Gowdy
