import Vendor.Whole.Dec24.GravityLaw.Friedmann.Swaps
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Solutions: existence through any point of the constraint, the static universe, de Sitter and anti-de Sitter space

Through every pair `(a, a')` on the constraint with `a ≠ 0` there is a solution of Einstein's equations with radiation. For
radiation constant `r > 0` there is a solution through `a = 0`, odd in `η`. The constant scale factors that solve them, de Sitter
space in its flat and closed slicings, and anti-de Sitter space in its hyperbolic slicing and its half-space chart.

On the proof path: the existence theorem turns the roots of `RH.SheetSwap.turning` into turning points of actual universes, and the odd
solution is the two-sheeted universe on which `RH.SheetSwap` acts.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Friedmann

open scoped BigOperators Topology Matrix
open Filter Set RH.GravityLaw.Calculus

/-- A universe with cosmological constant `Λ`, spatial curvature `K`, Newton's constant `G` and radiation `ρ₀/a⁴` on the conformal
times `I`: a scale factor whose metric solves Einstein's equations with coupling `8πG`. -/
structure IsUniverse (Λ K G ρ₀ : ℝ) (a : ℝ → ℝ) (I : Set ℝ) : Prop where
  scale : IsScale a I
  einstein : EinsteinEquation (flrw a K) Λ (8 * Real.pi * G) (radiation a K ρ₀) (slab I K)

theorem isUniverse_iff {Λ K G ρ₀ : ℝ} {a : ℝ → ℝ} {I : Set ℝ} :
    IsUniverse Λ K G ρ₀ a I ↔ IsScale a I ∧
      ∀ t ∈ I, Constraint Λ K (8 * Real.pi * G * ρ₀) a t ∧ SecondOrder Λ K a t :=
  ⟨fun h => ⟨h.scale, (einstein_iff h.scale _ _ _ _).1 h.einstein⟩,
    fun h => ⟨h.1, (einstein_iff h.1 _ _ _ _).2 h.2⟩⟩

theorem IsScale.mono {a : ℝ → ℝ} {I J : Set ℝ} (h : IsScale a I) (hJ : IsOpen J) (hJI : J ⊆ I) : IsScale a J :=
  ⟨hJ, h.contDiff.mono hJI, fun t ht => h.ne_zero t (hJI ht)⟩

/-! ## Existence -/

/-- The vector field `(x, y) ↦ (y, (2 Λ x³ − 3 K x)/3)` of the second-order equation. -/
def flow (Λ K : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.2, (2 * Λ * z.1 ^ 3 - 3 * K * z.1) / 3)

theorem contDiff_flow (Λ K : ℝ) : ContDiff ℝ 1 (flow Λ K) := by
  unfold flow
  fun_prop

/-- An integral curve of `flow` on an open set has a twice continuously differentiable first component, solving the
second-order equation, with derivative the second component. -/
theorem of_integralCurve {Λ K : ℝ} {α : ℝ → ℝ × ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hα : ∀ t ∈ I, HasDerivAt α (flow Λ K (α t)) t) :
    ContDiffOn ℝ 2 (fun t => (α t).1) I ∧
      ∀ t ∈ I, deriv (fun s => (α s).1) t = (α t).2 ∧ SecondOrder Λ K (fun s => (α s).1) t := by
  have h1 : ∀ t ∈ I, HasDerivAt (fun s => (α s).1) (α t).2 t := fun t ht =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα t ht)
  have h2 : ∀ t ∈ I, HasDerivAt (fun s => (α s).2) ((2 * Λ * (α t).1 ^ 3 - 3 * K * (α t).1) / 3) t := fun t ht =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα t ht)
  have hc : ContinuousOn α I := fun t ht => (hα t ht).continuousAt.continuousWithinAt
  have hd1 : ∀ t ∈ I, deriv (fun s => (α s).1) t = (α t).2 := fun t ht => (h1 t ht).deriv
  have hd2 : ∀ t ∈ I, deriv (fun s => (α s).2) t = (2 * Λ * (α t).1 ^ 3 - 3 * K * (α t).1) / 3 := fun t ht =>
    (h2 t ht).deriv
  have hs : ContDiffOn ℝ 1 (fun s => (α s).2) I := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun t ht => (h2 t ht).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
    refine ContinuousOn.congr ?_ hd2
    fun_prop
  refine ⟨?_, fun t ht => ⟨hd1 t ht, ?_⟩⟩
  · rw [← one_add_one_eq_two, contDiffOn_succ_iff_deriv_of_isOpen hI]
    exact ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, by simp, hs.congr hd1⟩
  · have hev : deriv (fun s => (α s).1) =ᶠ[𝓝 t] fun s => (α s).2 := eventually_of_mem (hI.mem_nhds ht) hd1
    exact hev.deriv_eq.trans (hd2 t ht)

/-- **Through every point of the constraint with `a ≠ 0` there is a universe**: if `y² = (Λ x⁴ − 3 K x² + 8πGρ₀)/3` and
`x ≠ 0`, some universe near `η = 0` has `a(0) = x` and `a'(0) = y`. -/
theorem exists_universe {Λ K G ρ₀ x y : ℝ} (hx : x ≠ 0)
    (hc : y ^ 2 = (Λ * x ^ 4 - 3 * K * x ^ 2 + 8 * Real.pi * G * ρ₀) / 3) :
    ∃ a : ℝ → ℝ, ∃ ε > 0, IsUniverse Λ K G ρ₀ a (Ioo (-ε) ε) ∧ a 0 = x ∧ deriv a 0 = y := by
  obtain ⟨α, h0, ε, hε, hα⟩ :=
    (contDiff_flow Λ K).contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (x₀ := (x, y)) 0
  simp only [zero_sub, zero_add] at hα
  have hcont : ContinuousAt (fun t => (α t).1) 0 :=
    continuous_fst.continuousAt.comp (hα 0 ⟨by linarith, hε⟩).continuousAt
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), (α t).1 ≠ 0 := hcont.eventually_ne (by simpa [h0] using hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hne
  have hm : 0 < min ε δ := lt_min hε hδ
  have h0m : (0 : ℝ) ∈ Ioo (-min ε δ) (min ε δ) := ⟨by linarith, hm⟩
  obtain ⟨h2, h3⟩ := of_integralCurve (I := Ioo (-min ε δ) (min ε δ)) isOpen_Ioo fun t ht =>
    hα t ⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩
  have hsc : IsScale (fun t => (α t).1) (Ioo (-min ε δ) (min ε δ)) := by
    refine ⟨isOpen_Ioo, h2, fun t ht => hball t ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩
  have ha0 : (α 0).1 = x := by rw [h0]
  have hb0 : deriv (fun s => (α s).1) 0 = y := by rw [(h3 0 h0m).1, h0]
  have hC0 : Constraint Λ K (8 * Real.pi * G * ρ₀) (fun s => (α s).1) 0 := by
    unfold Constraint
    rw [hb0]
    beta_reduce
    rw [ha0]
    exact hc
  refine ⟨fun t => (α t).1, _, hm, isUniverse_iff.2 ⟨hsc, fun t ht => ⟨?_, (h3 t ht).2⟩⟩, ha0, hb0⟩
  exact constraint_conserved hsc isPreconnected_Ioo (fun s hs => (h3 s hs).2) h0m hC0 t ht

/-- **The two-sheeted universe.** For radiation `8πGρ₀ > 0` there is a twice continuously differentiable `a` on `(−ε, ε)`, odd,
with `a(0) = 0` and `a'(0) = √(8πGρ₀/3)`, which is a universe on each side of `η = 0`; the sheet swap `a(η) ↦ −a(−η)` gives `a` back. -/
theorem exists_two_sheeted {Λ K G ρ₀ : ℝ} (hr : 0 < 8 * Real.pi * G * ρ₀) :
    ∃ a : ℝ → ℝ, ∃ ε > 0, ContDiffOn ℝ 2 a (Ioo (-ε) ε) ∧ a 0 = 0 ∧
      deriv a 0 = √(8 * Real.pi * G * ρ₀ / 3) ∧ (∀ t ∈ Ioo (-ε) ε, -a (-t) = a t) ∧
      IsUniverse Λ K G ρ₀ a (Ioo 0 ε) ∧ IsUniverse Λ K G ρ₀ a (Ioo (-ε) 0) := by
  set b := √(8 * Real.pi * G * ρ₀ / 3) with hb
  have hbpos : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hbsq : b ^ 2 = 8 * Real.pi * G * ρ₀ / 3 := Real.sq_sqrt (by positivity)
  obtain ⟨α, h0, ε, hε, hα⟩ :=
    (contDiff_flow Λ K).contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (x₀ := (0, b)) 0
  simp only [zero_sub, zero_add] at hα
  have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  -- the swapped curve solves the same system
  have hβ : ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => (-(α (-s)).1, (α (-s)).2))
      (flow Λ K (-(α (-t)).1, (α (-t)).2)) t := by
    intro t ht
    have h1 := (hα (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)
    have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
    refine (h2.neg.prodMk h3).congr_deriv ?_
    simp [flow]
    ring
  obtain ⟨L, s, hs, hL⟩ := ((contDiff_flow Λ K).contDiffAt (x := ((0 : ℝ), b))).exists_lipschitzOnWith
  have hsα : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ s := (hα 0 h0ε).continuousAt.eventually_mem (by rwa [h0])
  have hsβ : ∀ᶠ t in 𝓝 (0 : ℝ), (-(α (-t)).1, (α (-t)).2) ∈ s :=
    (hβ 0 h0ε).continuousAt.eventually_mem (by simpa [h0] using hs)
  have hI : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-ε) ε := isOpen_Ioo.mem_nhds h0ε
  have heq : α =ᶠ[𝓝 0] fun t => (-(α (-t)).1, (α (-t)).2) :=
    ODE_solution_unique_of_eventually (v := fun _ => flow Λ K) (s := fun _ => s) (K := L)
      (Eventually.of_forall fun _ => hL) ((hI.mono hα).and hsα) ((hI.mono hβ).and hsβ) (by simp [h0])
  have hd0 : HasDerivAt (fun s => (α s).1) b 0 := by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hα 0 h0ε)
    refine h.congr_deriv ?_
    simp [flow, h0]
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → (α t).1 ≠ 0 :=
    eventually_nhdsWithin_iff.1 (hd0.eventually_ne hbpos.ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (heq.and hne)
  set η := min ε δ with hη
  have hm : 0 < η := lt_min hε hδ
  have hJ : ∀ t ∈ Ioo (-η) η, HasDerivAt α (flow Λ K (α t)) t := fun t ht =>
    hα t ⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩
  have hJ' : ∀ t ∈ Ioo (-η) η, α t = (-(α (-t)).1, (α (-t)).2) ∧ (t ≠ 0 → (α t).1 ≠ 0) := by
    intro t ht
    refine hball t ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩
  have h0m : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hm⟩
  obtain ⟨h2, h3⟩ := of_integralCurve isOpen_Ioo hJ
  have ha0 : (α 0).1 = 0 := by rw [h0]
  have hcons : ∀ t ∈ Ioo (-η) η, Constraint Λ K (8 * Real.pi * G * ρ₀) (fun s => (α s).1) t := by
    have hd := fun s hs => hasDerivAt_constraint (Λ := Λ) (K := K) (8 * Real.pi * G * ρ₀)
      (h2.contDiffAt (isOpen_Ioo.mem_nhds (x := s) hs))
    intro t ht
    have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s hs).deriv, sub_eq_zero.2 (h3 s hs).2]; simp) ht h0m
    refine sub_eq_zero.1 (he.trans ?_)
    simp only [ha0, hd0.deriv, hbsq]
    ring
  have huni : ∀ J : Set ℝ, IsOpen J → J ⊆ Ioo (-η) η → (0 : ℝ) ∉ J → IsUniverse Λ K G ρ₀ (fun s => (α s).1) J :=
    fun J hJo hJs hJ0 => isUniverse_iff.2 ⟨⟨hJo, h2.mono hJs, fun t ht =>
      (hJ' t (hJs ht)).2 fun h => hJ0 (h ▸ ht)⟩, fun t ht => ⟨hcons t (hJs ht), (h3 t (hJs ht)).2⟩⟩
  refine ⟨fun s => (α s).1, η, hm, h2, ha0, hd0.deriv, fun t ht => ?_, ?_, ?_⟩
  · exact (congrArg Prod.fst (hJ' t ht).1).symm
  · exact huni _ isOpen_Ioo (Ioo_subset_Ioo_left (by linarith)) (by simp)
  · exact huni _ isOpen_Ioo (Ioo_subset_Ioo_right hm.le) (by simp)

/-! ## The static universe -/

theorem isScale_const {c : ℝ} (hc : c ≠ 0) : IsScale (fun _ => c) univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => hc⟩

/-- A constant scale factor `c ≠ 0` solves Einstein's equations with radiation iff `2 Λ c² = 3 K` and `κ ρ₀ = Λ c⁴`. -/
theorem static_einstein_iff {c : ℝ} (hc : c ≠ 0) (K Λ κ ρ₀ : ℝ) :
    EinsteinEquation (flrw (fun _ => c) K) Λ κ (radiation (fun _ => c) K ρ₀) (slab univ K) ↔
      2 * Λ * c ^ 2 = 3 * K ∧ κ * ρ₀ = Λ * c ^ 4 := by
  rw [einstein_iff (isScale_const hc)]
  have hd : deriv (fun _ : ℝ => c) = fun _ => 0 := funext fun t => deriv_const t c
  simp only [Constraint, SecondOrder, hd, deriv_const, mem_univ, forall_const]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 2 * Λ * c ^ 2 = 3 * K := mul_left_cancel₀ hc (by linear_combination -3 * h2)
    exact ⟨h3, by linear_combination -3 * h1 - c ^ 2 * h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination -(c ^ 2 * h1) / 3 - h2 / 3, by linear_combination -(c * h1) / 3⟩

/-- **The constraint alone is not enough for a constant scale factor**: at `Λ = K = 1`, `κ ρ₀ = 2`, the constant `a = 1` satisfies
`a'² = (Λ a⁴ − 3 K a² + κ ρ₀)/3` at every time and does not solve Einstein's equations. So the condition of
`einstein_iff_constraint` that `a` is constant on no interval cannot be dropped. -/
theorem constraint_not_sufficient :
    (∀ t ∈ univ, Constraint 1 1 (1 * 2) (fun _ => (1 : ℝ)) t) ∧
      ¬ EinsteinEquation (flrw (fun _ => 1) 1) 1 1 (radiation (fun _ => 1) 1 2) (slab univ 1) := by
  refine ⟨fun t _ => ?_, fun h => ?_⟩
  · simp only [Constraint, deriv_const]
    norm_num
  · have h1 := ((static_einstein_iff one_ne_zero _ _ _ _).1 h).1
    norm_num at h1

/-- **The static universe of Einstein's equations.** For any real parameters, some constant scale factor solves Einstein's
equations with cosmological constant `Λ`, curvature `K` and radiation constant `κ ρ₀` iff `(3K)² = 4 Λ κ ρ₀` and either `Λ` and
`K` have the same sign, or all three vanish. -/
theorem exists_static_iff (K Λ κ ρ₀ : ℝ) :
    (∃ c : ℝ, c ≠ 0 ∧ EinsteinEquation (flrw (fun _ => c) K) Λ κ (radiation (fun _ => c) K ρ₀) (slab univ K)) ↔
      (3 * K) ^ 2 = 4 * Λ * (κ * ρ₀) ∧ (0 < Λ * K ∨ Λ = 0 ∧ K = 0 ∧ κ * ρ₀ = 0) := by
  constructor
  · rintro ⟨c, hc, hE⟩
    obtain ⟨h1, h2⟩ := (static_einstein_iff hc K Λ κ ρ₀).1 hE
    have hc2 : 0 < c ^ 2 := by positivity
    refine ⟨by rw [h2, ← h1]; ring, ?_⟩
    by_cases hL : Λ = 0
    · refine Or.inr ⟨hL, ?_, by rw [h2, hL, zero_mul]⟩
      rw [hL] at h1
      linarith
    · left
      have h3 : Λ * K = 2 / 3 * (Λ ^ 2 * c ^ 2) := by linear_combination -(Λ * h1) / 3
      rw [h3]
      positivity
  · rintro ⟨hD, hS | ⟨hL, hK, hr⟩⟩
    · have hL : Λ ≠ 0 := by rintro rfl; simp at hS
      have hpos : 0 < 3 * K / (2 * Λ) := by
        have h : 3 * K / (2 * Λ) = 3 * (Λ * K) / (2 * Λ ^ 2) := by field_simp
        rw [h]
        positivity
      have hsq := Real.sq_sqrt hpos.le
      refine ⟨√(3 * K / (2 * Λ)), (Real.sqrt_pos.2 hpos).ne', (static_einstein_iff (Real.sqrt_pos.2 hpos).ne' _ _ _ _).2 ⟨?_, ?_⟩⟩
      · rw [hsq]
        field_simp
      · have h4 : √(3 * K / (2 * Λ)) ^ 4 = (3 * K / (2 * Λ)) ^ 2 := by
          calc _ = (√(3 * K / (2 * Λ)) ^ 2) ^ 2 := by ring
            _ = _ := by rw [hsq]
        rw [h4]
        field_simp
        linear_combination -hD
    · exact ⟨1, one_ne_zero, (static_einstein_iff one_ne_zero _ _ _ _).2 ⟨by rw [hL, hK]; ring, by rw [hr, hL]; ring⟩⟩

/-! ## de Sitter and anti-de Sitter space -/

section DeSitter

variable {H : ℝ}

/-- The Friedmann equations from an explicit first and second derivative. -/
theorem friedmann_of_hasDerivAt {Λ K r : ℝ} {a b : ℝ → ℝ} {c t : ℝ} {I : Set ℝ} (hI : IsOpen I) (ht : t ∈ I)
    (h1 : ∀ s ∈ I, HasDerivAt a (b s) s) (h2 : HasDerivAt b c t)
    (e1 : b t ^ 2 = (Λ * a t ^ 4 - 3 * K * a t ^ 2 + r) / 3) (e2 : c = (2 * Λ * a t ^ 3 - 3 * K * a t) / 3) :
    Constraint Λ K r a t ∧ SecondOrder Λ K a t := by
  have hev : deriv a =ᶠ[𝓝 t] b := eventually_of_mem (hI.mem_nhds ht) fun s hs => (h1 s hs).deriv
  exact ⟨by rw [Constraint, (h1 t ht).deriv, e1], by rw [SecondOrder, hev.deriv_eq, h2.deriv, e2]⟩

/-- **de Sitter space, flat slicing**: `a = −1/(H η)`, `K = 0`, is an Einstein metric with constant `3 H²` on `η ≠ 0`. -/
theorem deSitter_flat_isEinstein (hH : H ≠ 0) :
    IsEinstein (flrw (fun t => -1 / (H * t)) 0) (3 * H ^ 2) (slab {t | t ≠ 0} 0) := by
  have hne : ∀ t ∈ {t : ℝ | t ≠ 0}, H * t ≠ 0 := fun t ht => mul_ne_zero hH ht
  have hs : IsScale (fun t => -1 / (H * t)) {t | t ≠ 0} :=
    ⟨isOpen_ne, contDiffOn_const.div (by fun_prop) hne, fun t ht => div_ne_zero (by norm_num) (hne t ht)⟩
  refine (isEinstein_iff hs _ _).2 fun t ht => ?_
  have ht' : t ≠ 0 := ht
  refine friedmann_of_hasDerivAt (b := fun s => 1 / (H * s ^ 2)) (c := -2 / (H * t ^ 3)) isOpen_ne ht (fun s hs' => ?_) ?_ ?_ ?_
  · have hs0 : s ≠ 0 := hs'
    refine ((hasDerivAt_const s (-1 : ℝ)).fun_div ((hasDerivAt_id' s).const_mul H) (hne s hs')).congr_deriv ?_
    field_simp
    ring
  · refine ((hasDerivAt_const t (1 : ℝ)).fun_div ((hasDerivAt_pow 2 t).const_mul H) (by positivity)).congr_deriv ?_
    push_cast
    field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- **de Sitter space, closed slicing**: `a = 1/(H cos η)`, `K = 1`, is an Einstein metric with constant `3 H²` on
`−π/2 < η < π/2`. -/
theorem deSitter_closed_isEinstein (hH : H ≠ 0) :
    IsEinstein (flrw (fun t => 1 / (H * Real.cos t)) 1) (3 * H ^ 2) (slab (Ioo (-(Real.pi / 2)) (Real.pi / 2)) 1) := by
  have hcos : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Real.cos t ≠ 0 := fun t ht => (Real.cos_pos_of_mem_Ioo ht).ne'
  have hne : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), H * Real.cos t ≠ 0 := fun t ht => mul_ne_zero hH (hcos t ht)
  have hs : IsScale (fun t => 1 / (H * Real.cos t)) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    ⟨isOpen_Ioo, contDiffOn_const.div (by fun_prop) hne, fun t ht => div_ne_zero one_ne_zero (hne t ht)⟩
  refine (isEinstein_iff hs _ _).2 fun t ht => ?_
  have hc := hcos t ht
  have hsc := Real.sin_sq_add_cos_sq t
  refine friedmann_of_hasDerivAt (b := fun s => Real.sin s / (H * Real.cos s ^ 2))
    (c := (Real.cos t ^ 2 + 2 * Real.sin t ^ 2) / (H * Real.cos t ^ 3)) isOpen_Ioo ht (fun s hs' => ?_) ?_ ?_ ?_
  · have hc' := hcos s hs'
    refine ((hasDerivAt_const s (1 : ℝ)).fun_div ((Real.hasDerivAt_cos s).const_mul H) (hne s hs')).congr_deriv ?_
    field_simp
    ring
  · refine ((Real.hasDerivAt_sin t).fun_div (((Real.hasDerivAt_cos t).fun_pow 2).const_mul H) (by positivity)).congr_deriv ?_
    push_cast
    field_simp
    ring
  · field_simp
    linear_combination 3 * hsc
  · field_simp
    linear_combination 2 * hsc

/-- **Anti-de Sitter space, hyperbolic slicing**: `a = 1/(H cosh η)`, `K = −1`, is an Einstein metric with constant `−3 H²`
at every conformal time. -/
theorem antiDeSitter_isEinstein (hH : H ≠ 0) :
    IsEinstein (flrw (fun t => 1 / (H * Real.cosh t)) (-1)) (-(3 * H ^ 2)) (slab univ (-1)) := by
  have hcos : ∀ t, Real.cosh t ≠ 0 := fun t => (Real.cosh_pos t).ne'
  have hne : ∀ t, H * Real.cosh t ≠ 0 := fun t => mul_ne_zero hH (hcos t)
  have hs : IsScale (fun t => 1 / (H * Real.cosh t)) univ :=
    ⟨isOpen_univ, contDiffOn_const.div (contDiff_const.mul Real.contDiff_cosh).contDiffOn fun t _ => hne t,
      fun t _ => div_ne_zero one_ne_zero (hne t)⟩
  refine (isEinstein_iff hs _ _).2 fun t ht => ?_
  have hc := hcos t
  have hsc := Real.cosh_sq t
  refine friedmann_of_hasDerivAt (b := fun s => -Real.sinh s / (H * Real.cosh s ^ 2))
    (c := (2 * Real.sinh t ^ 2 - Real.cosh t ^ 2) / (H * Real.cosh t ^ 3)) isOpen_univ ht (fun s hs' => ?_) ?_ ?_ ?_
  · have hc' := hcos s
    refine ((hasDerivAt_const s (1 : ℝ)).fun_div ((Real.hasDerivAt_cosh s).const_mul H) (hne s)).congr_deriv ?_
    field_simp
    ring
  · refine ((Real.hasDerivAt_sinh t).fun_neg.fun_div (((Real.hasDerivAt_cosh t).fun_pow 2).const_mul H)
      (by positivity)).congr_deriv ?_
    push_cast
    field_simp
    ring
  · field_simp
    linear_combination -3 * hsc
  · field_simp
    linear_combination -2 * hsc

/-- The half-space chart of anti-de Sitter space, `(−dt² + dz² + dx² + dy²)/(H z)²`, coordinates `(t, z, x, y)`. -/
def adsHalfSpace (H : ℝ) : MetricField 4 := fun p =>
  Matrix.diagonal fun i => sgn i / (H * p 1) ^ 2

/-- **Anti-de Sitter space, half-space chart**: an Einstein metric with constant `−3 H²` on `z ≠ 0`. -/
theorem adsHalfSpace_isEinstein (hH : H ≠ 0) :
    IsEinstein (adsHalfSpace H) (-(3 * H ^ 2)) {p | p 1 ≠ 0} := by
  intro p hp k j
  have hz : p 1 ≠ 0 := hp
  let f : Fin 4 → Coord 4 → ℝ := fun _ q => -Real.log (H * q 1)
  have hev : adsHalfSpace H =ᶠ[𝓝 p] diagExp sgn f := by
    refine ((continuous_apply (1 : Fin 4)).continuousAt.eventually_ne hz).mono fun q hq => ?_
    unfold adsHalfSpace diagExp
    congr 1
    funext i
    have hq' : H * q 1 ≠ 0 := mul_ne_zero hH hq
    simp only [f, mul_neg, Real.exp_neg, exp_two_log hq', div_eq_mul_inv]
  have hl : ContDiffAt ℝ 2 (fun q : Coord 4 => H * q 1) p := by fun_prop
  have hf : ∀ i, ContDiffAt ℝ 2 (f i) p := fun i => (hl.log (mul_ne_zero hH hz)).neg
  have h1 : ∀ (q : Coord 4), q 1 ≠ 0 → ∀ l i, coordPartial l (f i) q = if l = 1 then -(1 / q 1) else 0 := by
    intro q hq l i
    have hd : HasDerivAt (fun x => -Real.log (H * x)) (-(1 / q 1)) (q 1) := by
      refine ((((hasDerivAt_id' (q 1)).const_mul H).log (mul_ne_zero hH hq)).fun_neg).congr_deriv ?_
      field_simp
    have h := coordPartial_coord_fun (fun x => -Real.log (H * x)) l 1 q
    rw [hd.deriv] at h
    exact h
  have h2 : ∀ m l i, coordPartial m (coordPartial l (f i)) p =
      if l = 1 then if m = 1 then 1 / p 1 ^ 2 else 0 else 0 := by
    intro m l i
    have he : coordPartial l (f i) =ᶠ[𝓝 p] fun q => if l = 1 then -(1 / q 1) else 0 :=
      ((continuous_apply (1 : Fin 4)).continuousAt.eventually_ne hz).mono fun q hq => h1 q hq l i
    rw [coordPartial_congr he]
    by_cases hl : l = 1
    · have hd : HasDerivAt (fun x : ℝ => -(1 / x)) (1 / p 1 ^ 2) (p 1) := by
        have h := (hasDerivAt_inv hz).fun_neg
        simpa only [one_div, neg_neg] using h
      simp only [hl, if_true]
      rw [coordPartial_coord_fun (fun x : ℝ => -(1 / x)) m 1 p, hd.deriv]
    · simp [hl]
  have hr : ∀ l i, ratio sgn f l i p = sgn l * sgn i := by
    intro l i
    simp [ratio, f]
  rw [ricci_congr hev, ricci_diagExp sgn_or hf]
  simp only [h1 p hz, h2, hr, Fin.sum_univ_four, adsHalfSpace, Matrix.diagonal_apply]
  fin_cases k <;> fin_cases j <;> simp [sgn] <;> field_simp <;> ring

end DeSitter

end RH.GravityLaw.Friedmann
