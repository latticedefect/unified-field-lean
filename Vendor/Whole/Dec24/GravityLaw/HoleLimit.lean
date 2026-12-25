import Vendor.Whole.Dec24.GravityLaw.KerrMirror
import Vendor.Whole.Dec24.GravityLaw.Root.Theory

/-!
# The classical limit on a domain of dependence, and the interior of the rotating hole

`ClassicalLimit` of `Root/Wave.lean` speaks of vacuum Gowdy metrics that are periodic in `θ` on a half-plane `τ > T0`. The interior
of the rotating hole is a vacuum Gowdy metric only on `wedge k = {|Z| + e^(−τ) < k}` (`KerrInterior.lean`), and it is not periodic.
The wedge is bounded by the two null lines `Z ± e^(−τ) = ±k`: it is a domain of dependence. Here is the clause for a solution on an
open set of the `(τ, θ)` plane, and what it says of the hole.

* `coneRegion τ₀ τ₁ x₀ x₁`: the points at the times `σ` in `[τ₀, τ₁]` within `cone τ₁ σ = |e^(−τ₁) − e^(−σ)|` of `[x₀, x₁]`: what
  the light cones from the interval at the time `τ₁` sweep back to the time `τ₀`. `mem_coneRegion_iff_exists`; `coneRegion_closed`:
  it contains the past light cone, from `τ₀` on, of each of its points; `coneRegion_no_wrap`: no two of its points at one time are a
  period `L` apart exactly when its base is shorter than the circle, `x₁ − x₀ + 2 cone τ₁ τ₀ < L`.
* `VanishesOff h x₀ x₁`: the test function vanishes on the rest of the circle; `exists_test`: there are such functions, positive on
  the open interval.
* **`ClassicalLimitOn L f Q`**: the widened clause. It is a proposition about the quantum theory, not a theorem.
* **`integral_circle_eq`**, **`limit_eq`**, **`limits_agree`**: for a solution as in `ClassicalLimit` and a test function that vanishes
  off the interval, the integral over the circle is the integral over the interval; the two clauses give the same number.
* **`ClassicalLimit.followsOn`**: for a solution that agrees on the region with a periodic one (`PeriodicExtension`), the conclusion
  of `ClassicalLimitOn` follows from `ClassicalLimit`. `classicalLimitOn_of_extensions`: if all have one, the clause follows.
* `coneRegion_subset_wedge_iff`, **`coneRegion_subset_wedge`**: when the region lies in the wedge; for `|Z₀| < k` it does for
  `δ = (k − |Z₀|)/4`, `τ₀ = −log δ` and every `τ₁ ≥ τ₀`.
* **`ClassicalLimitOn.kerr`**, **`ClassicalLimitOn.kerr_inner`**: the clause for the two wedges of the hole. On a circle of length
  `L ≥ 2k` the condition on the base holds by itself (`base_lt_of_subset_wedge`).
* **`lambdaEquations_cover`**, **`cover_isVacuum`**: `λ(zoom c ·)` solves the two equations for `λ` of the cover, for every solution;
  `mem_coneRegion_zoom`: the stretch carries light cones to light cones; **`ClassicalLimitOn.kerr_cover`**: the clause for the
  covers of the hole.
* **`flux_on_region`**: the flux over the interval is `λ(τ, x₁) − λ(τ, x₀)`. **`tilt_hypotheses`**: `P = aτ + bθ + c`, `Q = ¼` meets
  the hypotheses of the clause, with flux `2ab(x₁ − x₀)` over the interval: the clause asks nothing of the flux.
* When the condition on the table can be met: **`exists_region`**: near every point whose shape is inside a copy of the table there
  are times and an interval with all the hypotheses. **`kerr_hypotheses_met`**: a hole, `M : a : k = 41 : 9 : 40`, that has such a point.
  **`cover_hypotheses_met`**: every hole has, near every point of the wedge, covers that have it. **`schwarzschild_not_in_table`**: for
  `a = 0` the shape is on the wall `Re z = 0` at every point, no `g` puts it in the open table, and the clause says nothing of that
  hole itself.

What is not here: a proof of `ClassicalLimitOn`, or of it from `ClassicalLimit`. The step between them is an extension of a solution on
the region to a periodic one, with periodic `λ` and with its points in one copy of the table on the whole circle, or in its place the
causality of the quantum theory. For the hole the region ends before the axis and before `u = θ`, and `τ₁` is finite: nothing is
said of the horizon itself, where `τ = ∞`.

On the proof path: it is the clause that joins the interior of the hole to the stated quantum theory of `Root/Theory.lean`.
-/

set_option autoImplicit false

-- As in `KerrInterior.lean`: a port in the import chain makes these global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.HoleLimit

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open RH.GravityLaw.Gowdy (pt late base gowdy LambdaEquations density gowdy_isVacuum_iff pt_zero pt_one pt_eta)
open RH.GravityLaw.Root.GowdyField (cone)
open RH.GravityLaw.KerrInterior RH.GravityLaw.KerrMirror
open RH.GravityLaw.HoleLattice (zoom coverP coverQ zoom_zero zoom_one zoom_pt contDiff_zoom)
open scoped Topology InnerProductSpace

/-! ## 1. The region -/

/-- **The region swept by the light cones** from the interval `[x₀, x₁]` at the time `τ₁` back to the time `τ₀`: at the time `σ` the
interval, longer on both sides by the coordinate length `cone τ₁ σ` that a null curve travels between `σ` and `τ₁`. -/
def coneRegion (τ₀ τ₁ x₀ x₁ : ℝ) : Set (Coord 2) :=
  {r | r 0 ∈ Icc τ₀ τ₁ ∧ x₀ - cone τ₁ (r 0) ≤ r 1 ∧ r 1 ≤ x₁ + cone τ₁ (r 0)}

variable {τ₀ τ₁ x₀ x₁ L : ℝ}

theorem cone_nonneg (τ σ : ℝ) : 0 ≤ cone τ σ := abs_nonneg _

/-- From a time to an earlier one. -/
theorem cone_of_le {σ τ : ℝ} (h : σ ≤ τ) : cone τ σ = Real.exp (-σ) - Real.exp (-τ) := by
  have := Real.exp_le_exp.2 (neg_le_neg h)
  rw [cone, abs_of_nonpos (by linarith)]
  ring

theorem pt_mem_coneRegion {σ θ : ℝ} : pt σ θ ∈ coneRegion τ₀ τ₁ x₀ x₁ ↔
    σ ∈ Icc τ₀ τ₁ ∧ x₀ - cone τ₁ σ ≤ θ ∧ θ ≤ x₁ + cone τ₁ σ := Iff.rfl

/-- The region is the union of the light cones of the points of the interval. -/
theorem mem_coneRegion_iff_exists (hx : x₀ ≤ x₁) {r : Coord 2} : r ∈ coneRegion τ₀ τ₁ x₀ x₁ ↔
    r 0 ∈ Icc τ₀ τ₁ ∧ ∃ y ∈ Icc x₀ x₁, |r 1 - y| ≤ cone τ₁ (r 0) := by
  have hc := cone_nonneg τ₁ (r 0)
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, max x₀ (min (r 1) x₁), ⟨le_max_left _ _, max_le hx (min_le_right _ _)⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · rcases le_total (r 1) x₁ with a | a
      · rw [min_eq_left a]
        rcases le_total x₀ (r 1) with b | b
        · rw [max_eq_right b]; linarith
        · rw [max_eq_left b]; linarith
      · rw [min_eq_right a, max_eq_right hx]; linarith
    · rcases le_total (r 1) x₁ with a | a
      · rw [min_eq_left a]
        have := le_max_right x₀ (r 1)
        linarith
      · rw [min_eq_right a, max_eq_right hx]; linarith
  · rintro ⟨h, y, ⟨a, b⟩, hy⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    exact ⟨h, by linarith, by linarith⟩

/-- The interval itself lies in the region at every time. -/
theorem interval_mem {τ θ : ℝ} (hτ : τ ∈ Icc τ₀ τ₁) (hθ : θ ∈ Icc x₀ x₁) : pt τ θ ∈ coneRegion τ₀ τ₁ x₀ x₁ := by
  have := cone_nonneg τ₁ τ
  exact ⟨hτ, by show x₀ - cone τ₁ τ ≤ θ; linarith [hθ.1], by show θ ≤ x₁ + cone τ₁ τ; linarith [hθ.2]⟩

/-- **The region is closed under the light cones to the past**, down to the time `τ₀`: it is a domain of dependence. -/
theorem coneRegion_closed {τ σ y x : ℝ} (h : pt τ y ∈ coneRegion τ₀ τ₁ x₀ x₁) (h0 : τ₀ ≤ σ) (hσ : σ ≤ τ)
    (hx : |x - y| ≤ cone τ σ) : pt σ x ∈ coneRegion τ₀ τ₁ x₀ x₁ := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := pt_mem_coneRegion.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 hx
  rw [cone_of_le hσ] at h3 h4
  rw [cone_of_le b] at h1 h2
  rw [pt_mem_coneRegion, cone_of_le (hσ.trans b)]
  exact ⟨⟨h0, hσ.trans b⟩, by linarith, by linarith⟩

/-- **When the region does not meet itself around the circle**: no two of its points at one time differ by the period `L` exactly when
the base, its widest part, is shorter than `L`. -/
theorem coneRegion_no_wrap (hτ : τ₀ ≤ τ₁) (hL : 0 < L) :
    (∀ σ θ, pt σ θ ∈ coneRegion τ₀ τ₁ x₀ x₁ → pt σ (θ + L) ∉ coneRegion τ₀ τ₁ x₀ x₁) ↔ x₁ - x₀ + 2 * cone τ₁ τ₀ < L := by
  constructor
  · intro h
    by_contra hn
    have hc := cone_nonneg τ₁ τ₀
    exact h τ₀ (x₀ - cone τ₁ τ₀) ⟨⟨le_rfl, hτ⟩, le_rfl, by show x₀ - cone τ₁ τ₀ ≤ x₁ + cone τ₁ τ₀; linarith⟩
      ⟨⟨le_rfl, hτ⟩, by show x₀ - cone τ₁ τ₀ ≤ x₀ - cone τ₁ τ₀ + L; linarith,
        by show x₀ - cone τ₁ τ₀ + L ≤ x₁ + cone τ₁ τ₀; linarith⟩
  · intro h σ θ h1 h2
    obtain ⟨⟨a, b⟩, h3, -⟩ := pt_mem_coneRegion.1 h1
    obtain ⟨-, -, h4⟩ := pt_mem_coneRegion.1 h2
    have := Real.exp_le_exp.2 (neg_le_neg a)
    rw [cone_of_le b] at h3 h4
    rw [cone_of_le hτ] at h
    linarith

/-! ## 2. The test functions -/

/-- **The test function vanishes on the rest of the circle.** A function of period `L` is given by its values on `[x₀, x₀ + L]`; this
one is `0` on `[x₁, x₀ + L]`, so it is `0` outside the intervals `(x₀ + nL, x₁ + nL)`. -/
def VanishesOff (h : Test L) (x₀ x₁ : ℝ) : Prop := ∀ θ ∈ Icc x₁ (x₀ + L), h.1 θ = 0

/-- The same at every turn of the circle. -/
theorem VanishesOff.all {h : Test L} (hh : VanishesOff h x₀ x₁) (n : ℤ) {θ : ℝ} (hθ : θ ∈ Icc (x₁ + n * L) (x₀ + L + n * L)) :
    h.1 θ = 0 := by
  have e := h.2.2.sub_int_mul_eq n (x := θ)
  rw [← e]
  exact hh _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- **There are such test functions**, positive on the whole open interval. -/
theorem exists_test (hx : x₀ < x₁) (hL : x₁ - x₀ < L) :
    ∃ h : Test L, VanishesOff h x₀ x₁ ∧ ∀ θ ∈ Ioo x₀ x₁, 0 < h.1 θ := by
  have hL0 : 0 < L := by linarith
  have hπ := Real.pi_pos
  let u : ℝ → ℝ := fun θ => 2 * Real.pi / L * (θ - (x₀ + x₁) / 2)
  let w : ℝ := Real.pi / L * (x₁ - x₀)
  have hw0 : 0 < w := mul_pos (div_pos hπ hL0) (by linarith)
  have hwπ : w < Real.pi := by
    show Real.pi / L * (x₁ - x₀) < Real.pi
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL0]
    exact mul_lt_mul_of_pos_left hL hπ
  have hs : 0 < 2 * Real.pi / L := by positivity
  have e1 : ∀ θ, u θ - w = 2 * Real.pi / L * (θ - x₁) := fun θ => by simp only [u, w]; ring
  have e2 : ∀ θ, u θ + w = 2 * Real.pi / L * (θ - x₀) := fun θ => by simp only [u, w]; ring
  refine ⟨⟨fun θ => expNegInvGlue (Real.cos (u θ) - Real.cos w), ?_, fun θ => ?_⟩, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · exact expNegInvGlue.contDiff.comp ((Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub contDiff_const)
  · show expNegInvGlue (Real.cos (u (θ + L)) - Real.cos w) = _
    have : u (θ + L) = u θ + 2 * Real.pi := by simp only [u]; field_simp; ring
    rw [this, Real.cos_add_two_pi]
  · refine expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ?_)
    have h1 : w ≤ u θ := by
      have := mul_nonneg hs.le (sub_nonneg.2 hθ.1)
      rw [← e1] at this
      linarith
    have h2 : u θ ≤ 2 * Real.pi - w := by
      have h3 : 2 * Real.pi / L * (θ - x₀) ≤ 2 * Real.pi / L * L :=
        mul_le_mul_of_nonneg_left (by linarith [hθ.2]) hs.le
      rw [← e2, div_mul_cancel₀ _ hL0.ne'] at h3
      linarith
    rcases le_total (u θ) Real.pi with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hw0.le h h1
    · rw [← Real.cos_two_pi_sub (u θ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hw0.le (by linarith) (by linarith)
  · refine expNegInvGlue.pos_of_pos (sub_pos.2 ?_)
    have h1 : u θ < w := by
      have := mul_pos hs (sub_pos.2 hθ.2)
      have h := e1 θ
      nlinarith
    have h2 : -w < u θ := by
      have := mul_pos hs (sub_pos.2 hθ.1)
      rw [← e2] at this
      linarith
    rw [← Real.cos_abs (u θ)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ.le (abs_lt.2 ⟨h2, h1⟩)

/-! ## 3. The clause -/

/-- **There are states that follow `(P, P')` on the interval**: unit vectors `x ħ` in which, for every time of `[τ₀, τ₁]`, every field and
every test function that vanishes off `[x₀, x₁]`, the expectation of `e^{iΦ_v(τ, h)}` tends to `e^{i ∫ h(θ) f_v(z(τ, θ)) dθ}`, the
integral over `[x₀, x₁]`, `z` the shape of `(P, P')`. -/
def FollowsOn (L : ℝ) (f : ℕ → Obs) (Q : ℝ → GowdyField L) (P P' : Coord 2 → ℝ) (τ₀ τ₁ x₀ x₁ : ℝ) : Prop :=
  ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), VanishesOff h x₀ x₁ →
    Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I)))

/-- **The classical limit on a domain of dependence.** For every Gowdy metric `gowdy P P' λ` that solves the vacuum equations over an
open set `V` of the `(τ, θ)` plane, all times `τ₀ ≤ τ₁` and every interval `[x₀, x₁]`, there are states that follow the solution on the
interval during `[τ₀, τ₁]`, if:
* `P`, `P'` are `C³` and `λ` is `C²` on `V`: the smoothness of `ClassicalLimit`, asked only where the metric is given;
* `x₁ − x₀ + 2 cone τ₁ τ₀ < L`: the base of the region is shorter than the circle. Then so is the interval, and no point of the
  circle is asked to carry two values of the solution (`coneRegion_no_wrap`). With `x₁ − x₀ < L` alone the light cones could
  meet behind the interval, where the solution on `V` need not have the period `L`;
* `coneRegion τ₀ τ₁ x₀ x₁ ⊆ V`: the values on the interval up to the time `τ₁` depend on the values at `τ₀` on the base, and the
  metric solves the equations everywhere between, so the rest of the circle has no part in them;
* `g` puts the shape of every point of the region in the table: as in `ClassicalLimit`, the lattice follows a solution only while
  its points stay in one copy, and what happens at a wall outside the region does not reach the interval.
No period, no half-plane and no condition on the flux is asked (`flux_on_region`, `tilt_hypotheses`). This is a proposition about the
family `Q`, like `ClassicalLimit`; it is not proved here. -/
def ClassicalLimitOn (L : ℝ) (f : ℕ → Obs) (Q : ℝ → GowdyField L) : Prop :=
  ∀ (P P' lam : Coord 2 → ℝ) (V : Set (Coord 2)) (τ₀ τ₁ x₀ x₁ : ℝ), IsOpen V →
    (∀ r ∈ V, ContDiffAt ℝ 3 P r) → (∀ r ∈ V, ContDiffAt ℝ 3 P' r) → (∀ r ∈ V, ContDiffAt ℝ 2 lam r) →
    IsVacuum (gowdy P P' lam) (base ⁻¹' V) → τ₀ ≤ τ₁ → x₀ < x₁ → x₁ - x₀ + 2 * cone τ₁ τ₀ < L →
    coneRegion τ₀ τ₁ x₀ x₁ ⊆ V → ∀ g : W, (∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, g • gowdyPt P P' r ∈ tile) →
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), VanishesOff h x₀ x₁ →
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I)))

variable {f : ℕ → Obs} {Q : ℝ → GowdyField L}

/-! ## 4. It agrees with the clause of the tree -/

/-- The integral of `h F` over the circle is that over the interval, for `F` of period `L` and `h` that vanishes off the interval. -/
theorem integral_circle_eq {h : Test L} (hh : VanishesOff h x₀ x₁) (hx : x₀ ≤ x₁) (hL : x₁ - x₀ ≤ L) {F : ℝ → ℝ}
    (hF : Function.Periodic F L) : ∫ θ in (0 : ℝ)..L, h.1 θ * F θ = ∫ θ in x₀..x₁, h.1 θ * F θ := by
  have hp : Function.Periodic (fun θ => h.1 θ * F θ) L := fun θ => by
    show h.1 (θ + L) * F (θ + L) = _
    rw [h.2.2, hF]
  have e := hp.intervalIntegral_add_eq 0 x₀
  rw [zero_add] at e
  rw [e, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hx]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right (by linarith)) fun θ hθ => ?_
  have h1 : x₁ < θ := by
    by_contra hn
    exact hθ.2 ⟨hθ.1.1, not_lt.1 hn⟩
  show h.1 θ * F θ = 0
  rw [hh θ ⟨h1.le, hθ.1.2⟩, zero_mul]

/-- **The two right-hand sides are the same number**, for a solution periodic after `T0`, at every time after `T0`. -/
theorem limit_eq {P P' : Coord 2 → ℝ} {T0 : ℝ} (perP : ∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x))
    (perP' : ∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x)) (hx : x₀ ≤ x₁) (hL : x₁ - x₀ ≤ L) {τ : ℝ} (hτ : T0 < τ) (v : ℕ)
    {h : Test L} (hh : VanishesOff h x₀ x₁) :
    Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I) := by
  rw [integral_circle_eq hh hx hL (F := fun θ => (f v).1 (gowdyPt P P' (pt τ θ))) fun θ => ?_]
  have e : gowdyPt P P' (pt τ (θ + L)) = gowdyPt P P' (pt τ θ) := by
    unfold gowdyPt
    simp only [perP τ θ hτ, perP' τ θ hτ]
  show (f v).1 (gowdyPt P P' (pt τ (θ + L))) = _
  rw [e]

/-- **Where both clauses speak they say the same.** For a solution that meets the hypotheses of `ClassicalLimit` the states of
`ClassicalLimit` and those of `ClassicalLimitOn` give, for every time of the interval and every test function that vanishes off
`[x₀, x₁]`, expectations with the same limit. -/
theorem limits_agree (H : ClassicalLimit L f Q) (H' : ClassicalLimitOn L f Q) {P P' lam : Coord 2 → ℝ} {T0 : ℝ}
    (smP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (smP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r)
    (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (perP : ∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x))
    (perP' : ∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x)) (perL : ∀ t x, T0 < t → lam (pt t (x + L)) = lam (pt t x))
    (hvac : IsVacuum (gowdy P P' lam) (base ⁻¹' late T0)) (h0 : T0 < τ₀) (hτ : τ₀ ≤ τ₁) (hx : x₀ < x₁)
    (hL : x₁ - x₀ + 2 * cone τ₁ τ₀ < L) (g : W) (hg : ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (pt τ θ) ∈ tile) :
    ∃ x y : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ (∀ ħ, 0 < ħ → ‖y ħ‖ = 1) ∧
      ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), VanishesOff h x₀ x₁ → ∃ l : ℂ,
        l = Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I) ∧
        l = Complex.exp (((∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I) ∧
        Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 l) ∧
        Tendsto (fun ħ => ⟪y ħ, (Q ħ).W τ v h (y ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨x, hx1, hx2⟩ := H P P' lam T0 τ₀ τ₁ smP smP' smL perP perP' perL hvac h0 ⟨g, hg⟩
  obtain ⟨y, hy1, hy2⟩ := H' P P' lam (late T0) τ₀ τ₁ x₀ x₁ (Gowdy.isOpen_late T0) smP smP' smL hvac hτ hx hL
    (fun r hr => h0.trans_le hr.1.1) g fun r hr => by
      have := hg (r 0) hr.1 (r 1)
      rwa [pt_eta] at this
  refine ⟨x, y, hx1, hy1, fun τ hτ' v h hh => ⟨_, rfl, ?_, hx2 τ hτ' v h, ?_⟩⟩
  · exact limit_eq perP perP' hx.le (by linarith [cone_nonneg τ₁ τ₀]) (h0.trans_le hτ'.1) v hh
  · rw [limit_eq perP perP' hx.le (by linarith [cone_nonneg τ₁ τ₀]) (h0.trans_le hτ'.1) v hh]
    exact hy2 τ hτ' v h hh

/-! ## 5. From periodic extensions -/

/-- **A periodic extension** of `(P, P')` from the region: a vacuum Gowdy metric `(Pe, Pe', μ)` that meets the hypotheses of
`ClassicalLimit` with the element `g`, and has the values of `(P, P')` on the region. -/
structure PeriodicExtension (L : ℝ) (P P' : Coord 2 → ℝ) (τ₀ τ₁ x₀ x₁ : ℝ) (g : W) (Pe Pe' μ : Coord 2 → ℝ) (T0 : ℝ) : Prop where
  smP : ∀ r ∈ late T0, ContDiffAt ℝ 3 Pe r
  smP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 Pe' r
  smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 μ r
  perP : ∀ t x, T0 < t → Pe (pt t (x + L)) = Pe (pt t x)
  perP' : ∀ t x, T0 < t → Pe' (pt t (x + L)) = Pe' (pt t x)
  perL : ∀ t x, T0 < t → μ (pt t (x + L)) = μ (pt t x)
  vacuum : IsVacuum (gowdy Pe Pe' μ) (base ⁻¹' late T0)
  before : T0 < τ₀
  table : ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt Pe Pe' (pt τ θ) ∈ tile
  eqP : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, Pe r = P r
  eqP' : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, Pe' r = P' r

/-- **From a periodic extension the conclusion of the widened clause follows from the clause of the tree.** -/
theorem _root_.RH.GravityLaw.Root.ClassicalLimit.followsOn (H : ClassicalLimit L f Q) {P P' Pe Pe' μ : Coord 2 → ℝ} {T0 : ℝ}
    {g : W} (E : PeriodicExtension L P P' τ₀ τ₁ x₀ x₁ g Pe Pe' μ T0) (hx : x₀ ≤ x₁) (hL : x₁ - x₀ ≤ L) :
    FollowsOn L f Q P P' τ₀ τ₁ x₀ x₁ := by
  obtain ⟨x, hx1, hx2⟩ := H Pe Pe' μ T0 τ₀ τ₁ E.smP E.smP' E.smL E.perP E.perP' E.perL E.vacuum E.before ⟨g, E.table⟩
  refine ⟨x, hx1, fun τ hτ v h hh => ?_⟩
  have e : ∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) = ∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt Pe Pe' (pt τ θ)) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hx] at hθ
    have hm := interval_mem hτ hθ
    have e1 : gowdyPt P P' (pt τ θ) = gowdyPt Pe Pe' (pt τ θ) := by
      unfold gowdyPt
      simp only [E.eqP _ hm, E.eqP' _ hm]
    show h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) = h.1 θ * (f v).1 (gowdyPt Pe Pe' (pt τ θ))
    rw [e1]
  rw [e, ← limit_eq E.perP E.perP' hx hL (E.before.trans_le hτ.1) v hh]
  exact hx2 τ hτ v h

/-- **If every solution on a region has a periodic extension, the widened clause follows from the clause of the tree.** -/
theorem classicalLimitOn_of_extensions (H : ClassicalLimit L f Q)
    (ext : ∀ (P P' lam : Coord 2 → ℝ) (V : Set (Coord 2)) (τ₀ τ₁ x₀ x₁ : ℝ), IsOpen V →
      (∀ r ∈ V, ContDiffAt ℝ 3 P r) → (∀ r ∈ V, ContDiffAt ℝ 3 P' r) → (∀ r ∈ V, ContDiffAt ℝ 2 lam r) →
      IsVacuum (gowdy P P' lam) (base ⁻¹' V) → τ₀ ≤ τ₁ → x₀ < x₁ → x₁ - x₀ + 2 * cone τ₁ τ₀ < L →
      coneRegion τ₀ τ₁ x₀ x₁ ⊆ V → ∀ g : W, (∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, g • gowdyPt P P' r ∈ tile) →
      ∃ Pe Pe' μ T0, PeriodicExtension L P P' τ₀ τ₁ x₀ x₁ g Pe Pe' μ T0) : ClassicalLimitOn L f Q := by
  intro P P' lam V τ₀ τ₁ x₀ x₁ hV h1 h2 h3 h4 hτ hx hL hR g hg
  obtain ⟨Pe, Pe', μ, T0, E⟩ := ext P P' lam V τ₀ τ₁ x₀ x₁ hV h1 h2 h3 h4 hτ hx hL hR g hg
  exact H.followsOn E hx.le (by linarith [cone_nonneg τ₁ τ₀])

/-- **A solution that takes different values a period apart on the region has no periodic extension**, whatever `g`: this is why the
clause asks that the base be shorter than the circle. -/
theorem no_extension_of_wrap {P P' : Coord 2 → ℝ} {σ θ : ℝ} (h1 : pt σ θ ∈ coneRegion τ₀ τ₁ x₀ x₁)
    (h2 : pt σ (θ + L) ∈ coneRegion τ₀ τ₁ x₀ x₁) (hne : P (pt σ (θ + L)) ≠ P (pt σ θ)) (g : W) (Pe Pe' μ : Coord 2 → ℝ) (T0 : ℝ) :
    ¬ PeriodicExtension L P P' τ₀ τ₁ x₀ x₁ g Pe Pe' μ T0 := fun E =>
  hne (by rw [← E.eqP _ h1, ← E.eqP _ h2, E.perP σ θ (E.before.trans_le h1.1.1)])

/-! ## 6. The hole -/

section hole

variable {M a k : ℝ}

/-- **When the region lies in the wedge of the hole**: when its base does. -/
theorem coneRegion_subset_wedge_iff (hτ : τ₀ ≤ τ₁) (hx : x₀ ≤ x₁) : coneRegion τ₀ τ₁ x₀ x₁ ⊆ wedge k ↔
    -k < x₀ - cone τ₁ τ₀ - Real.exp (-τ₀) ∧ x₁ + cone τ₁ τ₀ + Real.exp (-τ₀) < k := by
  have hc := cone_nonneg τ₁ τ₀
  constructor
  · intro h
    have h1 := h (show pt τ₀ (x₀ - cone τ₁ τ₀) ∈ coneRegion τ₀ τ₁ x₀ x₁ from
      ⟨⟨le_rfl, hτ⟩, le_rfl, by show x₀ - cone τ₁ τ₀ ≤ x₁ + cone τ₁ τ₀; linarith⟩)
    have h2 := h (show pt τ₀ (x₁ + cone τ₁ τ₀) ∈ coneRegion τ₀ τ₁ x₀ x₁ from
      ⟨⟨le_rfl, hτ⟩, by show x₀ - cone τ₁ τ₀ ≤ x₁ + cone τ₁ τ₀; linarith, le_rfl⟩)
    exact ⟨h1.1, h2.2⟩
  · rintro ⟨h1, h2⟩ r ⟨⟨a, b⟩, h3, h4⟩
    have := Real.exp_le_exp.2 (neg_le_neg a)
    rw [cone_of_le hτ] at h1 h2
    rw [cone_of_le b] at h3 h4
    exact ⟨by linarith, by linarith⟩

/-- **The hypothesis on the region can be met at every point of the horizon**: for `|Z₀| < k`, with `δ = (k − |Z₀|)/4` and
`τ₀ = −log δ`, the region of `[Z₀ − δ, Z₀ + δ]` from `τ₀` to any later time lies in the wedge. -/
theorem coneRegion_subset_wedge {Z₀ : ℝ} (hZ : |Z₀| < k) : 0 < (k - |Z₀|) / 4 ∧ ∀ τ₁, -Real.log ((k - |Z₀|) / 4) ≤ τ₁ →
    coneRegion (-Real.log ((k - |Z₀|) / 4)) τ₁ (Z₀ - (k - |Z₀|) / 4) (Z₀ + (k - |Z₀|) / 4) ⊆ wedge k := by
  have hδ : 0 < (k - |Z₀|) / 4 := by linarith
  refine ⟨hδ, fun τ₁ hτ => (coneRegion_subset_wedge_iff hτ (by linarith)).2 ?_⟩
  have h1 := Real.exp_pos (-τ₁)
  rw [cone_of_le hτ, neg_neg, Real.exp_log hδ]
  have h2 := le_abs_self Z₀
  have h3 := neg_abs_le Z₀
  constructor <;> linarith

/-- On a circle of length at least `2k` a region in the wedge has a base shorter than the circle. -/
theorem base_lt_of_subset_wedge (hτ : τ₀ ≤ τ₁) (hx : x₀ ≤ x₁) (hR : coneRegion τ₀ τ₁ x₀ x₁ ⊆ wedge k) (hL : 2 * k ≤ L) :
    x₁ - x₀ + 2 * cone τ₁ τ₀ < L := by
  obtain ⟨h1, h2⟩ := (coneRegion_subset_wedge_iff hτ hx).1 hR
  have := Real.exp_pos (-τ₀)
  linarith

/-- **The widened classical limit speaks of the interior of the rotating hole**: there are states of the quantum theory that follow the
shape of the hole's torus on the interval, at all times of `[τ₀, τ₁]`, as `ħ → 0`. -/
theorem ClassicalLimitOn.kerr (H : ClassicalLimitOn L f Q) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (hτ : τ₀ ≤ τ₁) (hx : x₀ < x₁) (hL : x₁ - x₀ + 2 * cone τ₁ τ₀ < L) (hR : coneRegion τ₀ τ₁ x₀ x₁ ⊆ wedge k) (g : W)
    (hg : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, g • gowdyPt (kerrP M a k) (kerrQ M a k) r ∈ tile) :
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), VanishesOff h x₀ x₁ →
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp
        (((∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt (kerrP M a k) (kerrQ M a k) (pt τ θ)) : ℝ) : ℂ) * Complex.I))) :=
  H _ _ (kerrLam M a k) (wedge k) τ₀ τ₁ x₀ x₁ (isOpen_wedge k) (fun _ hr => contDiffAt_kerrP a hM hk hr)
    (fun _ hr => contDiffAt_kerrQ a hM hk hr) (fun _ hr => contDiffAt_kerrLam a hM hk hr) (kerr_interior_isVacuum hM hk hkM)
    hτ hx hL hR g hg

/-- **The same for the inner wedge**, which ends on the inner horizon. -/
theorem ClassicalLimitOn.kerr_inner (H : ClassicalLimitOn L f Q) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (hτ : τ₀ ≤ τ₁) (hx : x₀ < x₁) (hL : x₁ - x₀ + 2 * cone τ₁ τ₀ < L) (hR : coneRegion τ₀ τ₁ x₀ x₁ ⊆ wedge k) (g : W)
    (hg : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, g • gowdyPt (kerrPin M a k) (kerrQin M a k) r ∈ tile) :
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), VanishesOff h x₀ x₁ →
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp
        (((∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt (kerrPin M a k) (kerrQin M a k) (pt τ θ)) : ℝ) : ℂ) * Complex.I))) :=
  H _ _ (kerrLamIn M a k) (wedge k) τ₀ τ₁ x₀ x₁ (isOpen_wedge k) (fun _ hr => contDiffAt_kerrPin hM hk hkM hr)
    (fun _ hr => contDiffAt_kerrQin hM hk hkM hr) (fun _ hr => contDiffAt_kerrLamIn hM hk hkM hr) (kerr_inner_isVacuum hM hk hkM)
    hτ hx hL hR g hg

end hole

/-! ## 7. The covers -/

section cover

variable {P P' lam : Coord 2 → ℝ} {V : Set (Coord 2)}

open RH.GravityLaw.HoleLattice in
/-- **`λ` of the cover is `λ` at the stretched point**: if `λ` solves the two equations for `λ` of `(P, P')` on `V`, then `λ(zoom c ·)`
solves those of the cover `(coverP P α c, coverQ P' α β c)` on the stretched set. -/
theorem lambdaEquations_cover (hP : ∀ r ∈ V, DifferentiableAt ℝ P r) (hP' : ∀ r ∈ V, DifferentiableAt ℝ P' r)
    (hl : ∀ r ∈ V, DifferentiableAt ℝ lam r) (h : LambdaEquations P P' lam V) (α β c : ℝ) :
    LambdaEquations (coverP P α c) (coverQ P' α β c) (fun r => lam (zoom c r)) (zoom c ⁻¹' V) := by
  intro r hr
  have hr' : zoom c r ∈ V := hr
  obtain ⟨h1, h2⟩ := h _ hr'
  have hED := exp_stretch c r
  have hA : Real.exp (2 * (P (zoom c r) - α)) * Real.exp α ^ 2 = Real.exp (2 * P (zoom c r)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  constructor
  · rw [coordPartial_zoom (hl _ hr') 0, h1]
    unfold density
    rw [coordPartial1_coverP α (hP _ hr') 0, coordPartial1_coverP α (hP _ hr') 1, coordPartial1_coverQ α β (hP' _ hr') 0,
      coordPartial1_coverQ α β (hP' _ hr') 1]
    simp only [dil_zero, dil_one, coverP]
    rw [← hED, ← hA]
    ring
  · rw [coordPartial_zoom (hl _ hr') 1, h2]
    unfold Gowdy.flux
    rw [coordPartial1_coverP α (hP _ hr') 0, coordPartial1_coverP α (hP _ hr') 1, coordPartial1_coverQ α β (hP' _ hr') 0,
      coordPartial1_coverQ α β (hP' _ hr') 1]
    simp only [dil_zero, dil_one, coverP]
    rw [← hA]
    ring

theorem contDiffAt_zoom_comp {F : Coord 2 → ℝ} {c : ℝ} {r : Coord 2} {m : WithTop ℕ∞} (hF : ContDiffAt ℝ m F (zoom c r)) :
    ContDiffAt ℝ m (fun x => F (zoom c x)) r := hF.comp r (contDiff_zoom c).contDiffAt

theorem contDiffAt_coverP {c : ℝ} {r : Coord 2} {m : WithTop ℕ∞} (α : ℝ) (hF : ContDiffAt ℝ m P (zoom c r)) :
    ContDiffAt ℝ m (coverP P α c) r := (contDiffAt_zoom_comp hF).sub contDiffAt_const

theorem contDiffAt_coverQ {c : ℝ} {r : Coord 2} {m : WithTop ℕ∞} (α β : ℝ) (hF : ContDiffAt ℝ m P' (zoom c r)) :
    ContDiffAt ℝ m (coverQ P' α β c) r := (contDiffAt_const.mul (contDiffAt_zoom_comp hF)).add contDiffAt_const

open RH.GravityLaw.HoleLattice in
/-- **The cover of a vacuum Gowdy metric over any open set is a vacuum Gowdy metric**, with `λ` at the stretched point. -/
theorem cover_isVacuum (hV : IsOpen V) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hP' : ∀ r ∈ V, ContDiffAt ℝ 2 P' r)
    (hl : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) (h : IsVacuum (gowdy P P' lam) (base ⁻¹' V)) (α β c : ℝ) :
    IsVacuum (gowdy (coverP P α c) (coverQ P' α β c) fun r => lam (zoom c r)) (base ⁻¹' (zoom c ⁻¹' V)) := by
  obtain ⟨hF, hL⟩ := (gowdy_isVacuum_iff hV hP hP' hl).1 h
  have t2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine (gowdy_isVacuum_iff (hV.preimage (contDiff_zoom c (m := 0)).continuous) (fun r hr => contDiffAt_coverP α (hP _ hr))
    (fun r hr => contDiffAt_coverQ α β (hP' _ hr)) (fun r hr => contDiffAt_zoom_comp (hl _ hr))).2 ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hF _ hr
    exact ⟨by rw [waveP_cover α β (hP _ hr) (hP' _ hr), h1], by rw [waveQ_cover α β (hP _ hr) (hP' _ hr), h2, mul_zero]⟩
  · exact lambdaEquations_cover (fun r hr => (hP r hr).differentiableAt t2) (fun r hr => (hP' r hr).differentiableAt t2)
      (fun r hr => (hl r hr).differentiableAt t2) hL α β c

/-- The stretch shortens the light cones by `e^(−c)`. -/
theorem cone_zoom (τ σ c : ℝ) : cone (τ + c) (σ + c) = Real.exp (-c) * cone τ σ := by
  unfold cone
  rw [neg_add, neg_add, Real.exp_add, Real.exp_add, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos (-c)), mul_comm]

/-- **The stretch carries light cones to light cones**: `r` is in the region of `[x₀, x₁]`, `[τ₀, τ₁]` exactly when `zoom c r` is in the
region of `[e^(−c) x₀, e^(−c) x₁]`, `[τ₀ + c, τ₁ + c]`. -/
theorem mem_coneRegion_zoom {c : ℝ} {r : Coord 2} : r ∈ coneRegion τ₀ τ₁ x₀ x₁ ↔
    zoom c r ∈ coneRegion (τ₀ + c) (τ₁ + c) (Real.exp (-c) * x₀) (Real.exp (-c) * x₁) := by
  have hc := Real.exp_pos (-c)
  unfold coneRegion
  simp only [mem_ofPred_eq, mem_Icc, zoom_zero, zoom_one, cone_zoom, add_le_add_iff_right, ← mul_sub, ← mul_add]
  rw [mul_le_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]

variable {M a k : ℝ}

/-- **The widened classical limit speaks of the covers of the hole**: of the cover with shape `e^α z + β` at the stretched point, for
all `α`, `β`, `c`. The region of the cover, stretched, lies in the wedge. -/
theorem ClassicalLimitOn.kerr_cover (H : ClassicalLimitOn L f Q) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (α β c : ℝ) (hτ : τ₀ ≤ τ₁) (hx : x₀ < x₁) (hL : x₁ - x₀ + 2 * cone τ₁ τ₀ < L)
    (hR : coneRegion (τ₀ + c) (τ₁ + c) (Real.exp (-c) * x₀) (Real.exp (-c) * x₁) ⊆ wedge k) (g : W)
    (hg : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, g • gowdyPt (coverP (kerrP M a k) α c) (coverQ (kerrQ M a k) α β c) r ∈ tile) :
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), VanishesOff h x₀ x₁ →
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((∫ θ in x₀..x₁, h.1 θ *
        (f v).1 (gowdyPt (coverP (kerrP M a k) α c) (coverQ (kerrQ M a k) α β c) (pt τ θ)) : ℝ) : ℂ) * Complex.I))) :=
  H _ _ (fun r => kerrLam M a k (zoom c r)) (zoom c ⁻¹' wedge k) τ₀ τ₁ x₀ x₁
    ((isOpen_wedge k).preimage (contDiff_zoom c (m := 0)).continuous)
    (fun _ hr => contDiffAt_coverP α (contDiffAt_kerrP a hM hk hr))
    (fun _ hr => contDiffAt_coverQ α β (contDiffAt_kerrQ a hM hk hr))
    (fun _ hr => contDiffAt_zoom_comp (contDiffAt_kerrLam a hM hk hr))
    (cover_isVacuum (isOpen_wedge k) (fun _ hr => contDiffAt_kerrP a hM hk hr) (fun _ hr => contDiffAt_kerrQ a hM hk hr)
      (fun _ hr => contDiffAt_kerrLam a hM hk hr) (kerr_interior_isVacuum hM hk hkM) α β c)
    hτ hx hL (fun _ hr => hR (mem_coneRegion_zoom.1 hr)) g hg

end cover

/-! ## 8. The flux -/

/-- **What replaces the zero total flux**: for a vacuum Gowdy metric over an open set that contains the region, the flux over the
interval at every time is the difference of the values of `λ` at its ends. -/
theorem flux_on_region {P P' lam : Coord 2 → ℝ} {V : Set (Coord 2)} (hV : IsOpen V) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r)
    (hP' : ∀ r ∈ V, ContDiffAt ℝ 2 P' r) (hl : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) (h : IsVacuum (gowdy P P' lam) (base ⁻¹' V))
    (hx : x₀ ≤ x₁) (hR : coneRegion τ₀ τ₁ x₀ x₁ ⊆ V) {τ : ℝ} (hτ : τ ∈ Icc τ₀ τ₁) :
    ∫ θ in x₀..x₁, Gowdy.flux P P' (pt τ θ) = lam (pt τ x₁) - lam (pt τ x₀) :=
  flux_integral_eq hl ((gowdy_isVacuum_iff hV hP hP' hl).1 h).2 fun θ hθ => hR (interval_mem hτ (by rwa [uIcc_of_le hx] at hθ))

/-- `P = aτ + bθ + c`. -/
def tiltP (a b c : ℝ) (r : Coord 2) : ℝ := a * r 0 + b * r 1 + c

/-- `λ = a²τ − ½ b² e^(−2τ) + 2abθ`. -/
def tiltL (a b : ℝ) (r : Coord 2) : ℝ := a ^ 2 * r 0 - b ^ 2 / 2 * Real.exp (-2 * r 0) + 2 * a * b * r 1

theorem contDiff_tiltP (a b c : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (tiltP a b c) :=
  ((contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 2))).add (contDiff_const.mul (contDiff_apply ℝ ℝ (1 : Fin 2)))).add
    contDiff_const

theorem contDiff_tiltL (a b : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (tiltL a b) :=
  ((contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 2))).sub (contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 2)))))).add
    (contDiff_const.mul (contDiff_apply ℝ ℝ (1 : Fin 2)))

theorem partial_tiltP (a b c : ℝ) (r : Coord 2) :
    coordPartial 0 (tiltP a b c) r = a ∧ coordPartial 1 (tiltP a b c) r = b := by
  refine Gowdy.coordPartial_of_lines ((contDiff_tiltP a b c (m := 1)).differentiable (by norm_num) r) ?_ ?_
  · exact ((((hasDerivAt_id' (r 0)).const_mul a).add_const (b * r 1)).add_const c).congr_deriv (by ring)
  · exact ((((hasDerivAt_id' (r 1)).const_mul b).const_add (a * r 0)).add_const c).congr_deriv (by ring)

theorem partial_tiltL (a b : ℝ) (r : Coord 2) :
    coordPartial 0 (tiltL a b) r = a ^ 2 + Real.exp (-2 * r 0) * b ^ 2 ∧ coordPartial 1 (tiltL a b) r = 2 * a * b := by
  refine Gowdy.coordPartial_of_lines ((contDiff_tiltL a b (m := 1)).differentiable (by norm_num) r) ?_ ?_
  · exact ((((hasDerivAt_id' (r 0)).const_mul (a ^ 2)).sub
      ((((hasDerivAt_id' (r 0)).const_mul (-2)).exp).const_mul (b ^ 2 / 2))).add_const (2 * a * b * r 1)).congr_deriv (by ring)
  · exact (((hasDerivAt_id' (r 1)).const_mul (2 * a * b)).const_add
      (a ^ 2 * r 0 - b ^ 2 / 2 * Real.exp (-2 * r 0))).congr_deriv (by ring)

theorem coordPartial_const' (d : ℝ) (i : Fin 2) : coordPartial i (fun _ : Coord 2 => d) = fun _ => 0 := by
  funext p; simp [coordPartial]

/-- `P = aτ + bθ + c`, `Q = d` and `λ = tiltL a b` solve Einstein's vacuum equations everywhere. -/
theorem tilt_isVacuum (a b c d : ℝ) : IsVacuum (gowdy (tiltP a b c) (fun _ => d) (tiltL a b)) (base ⁻¹' univ) := by
  have e0 : coordPartial 0 (tiltP a b c) = fun _ => a := funext fun r => (partial_tiltP a b c r).1
  have e1 : coordPartial 1 (tiltP a b c) = fun _ => b := funext fun r => (partial_tiltP a b c r).2
  refine (gowdy_isVacuum_iff isOpen_univ (fun _ _ => (contDiff_tiltP a b c).contDiffAt) (fun _ _ => contDiffAt_const)
    fun _ _ => (contDiff_tiltL a b).contDiffAt).2 ⟨fun r _ => ?_, fun r _ => ?_⟩
  · simp only [Gowdy.waveP, Gowdy.waveQ, e0, e1, coordPartial_const']
    constructor <;> ring
  · simp only [density, Gowdy.flux, (partial_tiltL a b r).1, (partial_tiltL a b r).2, e0, e1, coordPartial_const']
    constructor <;> ring

/-- A shape `¼ + e^(−P) i` with `P < 0` is in the table. -/
theorem quarter_mem_tile {P : Coord 2 → ℝ} {r : Coord 2} (hP : P r < 0) : gowdyPt P (fun _ => 1 / 4) r ∈ tile := by
  have hy : 1 < Real.exp (-P r) := Real.one_lt_exp_iff.2 (neg_pos.2 hP)
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) < 1 / 4
    norm_num
  · show (1 / 4 : ℝ) < 1 / 2
    norm_num
  · show 1 < Complex.normSq ⟨1 / 4, Real.exp (-P r)⟩
    rw [Complex.normSq_mk]
    nlinarith

/-- **The clause puts no condition on the flux.** For all `a`, `b`, all times and every interval whose base is shorter than the circle
there is a `c` for which `P = aτ + bθ + c`, `Q = ¼` meets the hypotheses of `ClassicalLimitOn`, with `V` the whole plane and `g = 1`; its
flux over the interval is `2ab(x₁ − x₀)` at every time. For `b ≠ 0` it has no period, and `ClassicalLimit` does not speak of it. -/
theorem tilt_hypotheses (a b : ℝ) (τ₀ τ₁ x₀ x₁ : ℝ) (hx : x₀ ≤ x₁) : ∃ c : ℝ,
    (∀ r, ContDiffAt ℝ 3 (tiltP a b c) r) ∧ (∀ r, ContDiffAt ℝ 2 (tiltL a b) r) ∧
    IsVacuum (gowdy (tiltP a b c) (fun _ => 1 / 4) (tiltL a b)) (base ⁻¹' univ) ∧
    (∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, (1 : W) • gowdyPt (tiltP a b c) (fun _ => 1 / 4) r ∈ tile) ∧
    (∀ τ ∈ Icc τ₀ τ₁, ∫ θ in x₀..x₁, Gowdy.flux (tiltP a b c) (fun _ => 1 / 4) (pt τ θ) = 2 * a * b * (x₁ - x₀)) ∧
    ∀ ℓ, 0 < ℓ → b ≠ 0 → ∀ τ θ, tiltP a b c (pt τ (θ + ℓ)) ≠ tiltP a b c (pt τ θ) := by
  let C : ℝ := |a| * (|τ₀| + |τ₁|) + |b| * (|x₀| + |x₁| + Real.exp (-τ₀))
  refine ⟨-C - 1, fun r => (contDiff_tiltP _ _ _).contDiffAt, fun r => (contDiff_tiltL _ _).contDiffAt, tilt_isVacuum _ _ _ _,
    fun r hr => ?_, fun τ hτ => ?_, fun ℓ hℓ hb τ θ he => ?_⟩
  · rw [one_smul]
    refine quarter_mem_tile ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hr
    have h5 := Real.exp_le_exp.2 (neg_le_neg h1)
    have h6 := Real.exp_pos (-τ₁)
    rw [cone_of_le h2] at h3 h4
    have a1 : |r 0| ≤ |τ₀| + |τ₁| := abs_le.2
      ⟨by linarith [neg_abs_le τ₀, abs_nonneg τ₁], by linarith [le_abs_self τ₁, abs_nonneg τ₀]⟩
    have a2 : |r 1| ≤ |x₀| + |x₁| + Real.exp (-τ₀) := abs_le.2
      ⟨by linarith [neg_abs_le x₀, abs_nonneg x₁], by linarith [le_abs_self x₁, abs_nonneg x₀]⟩
    have b1 := (le_abs_self (a * r 0)).trans ((abs_mul a (r 0)).le.trans (mul_le_mul_of_nonneg_left a1 (abs_nonneg a)))
    have b2 := (le_abs_self (b * r 1)).trans ((abs_mul b (r 1)).le.trans (mul_le_mul_of_nonneg_left a2 (abs_nonneg b)))
    show a * r 0 + b * r 1 + (-C - 1) < 0
    simp only [C]
    linarith
  · rw [flux_on_region isOpen_univ (fun _ _ => (contDiff_tiltP _ _ _).contDiffAt) (fun _ _ => contDiffAt_const)
      (fun _ _ => (contDiff_tiltL _ _).contDiffAt) (tilt_isVacuum _ _ _ _) hx (subset_univ _) hτ]
    simp only [tiltL, pt_zero, pt_one]
    ring
  · simp only [tiltP, pt_zero, pt_one] at he
    exact mul_ne_zero hb hℓ.ne' (by linarith)

/-! ## 9. When the shape lies in a copy of the table -/

theorem continuousAt_gowdyPt {P P' : Coord 2 → ℝ} {q : Coord 2} (hP : ContinuousAt P q) (hP' : ContinuousAt P' q) :
    ContinuousAt (gowdyPt P P') q := by
  rw [UpperHalfPlane.isEmbedding_coe.continuousAt_iff]
  have e : ((↑) : ℍ → ℂ) ∘ gowdyPt P P' = fun r => ((P' r : ℝ) : ℂ) + ((Real.exp (-P r) : ℝ) : ℂ) * Complex.I := by
    funext r
    exact Complex.ext (by simp [gowdyPt, -Complex.ofReal_exp]) (by simp [gowdyPt, -Complex.ofReal_exp])
  rw [e]
  exact (Complex.continuous_ofReal.continuousAt.comp hP').add
    ((Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp hP.neg)).mul continuousAt_const)

/-- **Near a point whose shape is inside a copy of the table the hypotheses can be met**: there are times `τ₀ < τ₁` and an interval
around the point whose region lies in `V`, has its shapes in the same copy, and has a base shorter than the circle. -/
theorem exists_region {P P' : Coord 2 → ℝ} {V : Set (Coord 2)} (hV : IsOpen V) {q : Coord 2} (hq : q ∈ V)
    (hP : ContinuousAt P q) (hP' : ContinuousAt P' q) (g : W) (hg : g • gowdyPt P P' q ∈ tile) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ + 2 * cone (q 0 + δ) (q 0) < L ∧ coneRegion (q 0) (q 0 + δ) (q 1 - δ) (q 1 + δ) ⊆ V ∧
      ∀ r ∈ coneRegion (q 0) (q 0 + δ) (q 1 - δ) (q 1 + δ), g • gowdyPt P P' r ∈ tile := by
  have hc : ContinuousAt (fun r => g • gowdyPt P P' r) q := (continuousAt_gowdyPt hP hP').const_smul g
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (hV.mem_nhds hq) (hc (isOpen_tile.mem_nhds hg)))
  have hs : Tendsto (fun δ : ℝ => 2 * δ + 2 * cone (q 0 + δ) (q 0)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => 2 * δ + 2 * cone (q 0 + δ) (q 0) := by
      unfold cone
      fun_prop
    have h := this.tendsto 0
    simp only [cone, add_zero, sub_self, abs_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, h1, h2⟩ := ((hs.eventually (gt_mem_nhds (lt_min hη hL))).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := h2
  have hsub : ∀ r ∈ coneRegion (q 0) (q 0 + δ) (q 1 - δ) (q 1 + δ), r ∈ Metric.ball q η := by
    rintro r ⟨⟨a, b⟩, h3, h4⟩
    have h5 := h1.trans_le (min_le_left _ _)
    have h6 := cone_nonneg (q 0 + δ) (q 0)
    have h7 := Real.exp_le_exp.2 (neg_le_neg a)
    rw [cone_of_le b] at h3 h4
    rw [cone_of_le (by linarith)] at h5 h6
    rw [Metric.mem_ball, dist_pi_lt_iff hη, Fin.forall_fin_two, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨δ, hδ, h1.trans_le (min_le_right _ _), fun r hr => (hb (hsub r hr)).1, fun r hr => (hb (hsub r hr)).2⟩

/-- **A shape on the wall `Re z = 0` is in no copy of the open table.** -/
theorem not_mem_tile_of_re_zero {z : ℍ} (hz : z.re = 0) (g : W) : g • z ∉ tile := by
  obtain ⟨g, A, rfl⟩ := g
  intro h
  have hJ : rho JZ z = z := by
    rw [rho_apply, toR_JZ]
    refine UpperHalfPlane.ext ?_
    refine Complex.ext ?_ ?_
    · have := J_re z
      rw [hz, neg_zero] at this
      exact this.trans hz.symm
    · exact J_im z
  have h1 : rho A z ∈ tile := h
  have h2 : rho (A * JZ * A⁻¹) (rho A z) = rho A z := by
    rw [map_mul, map_mul, map_inv]
    show rho A (rho JZ ((rho A).symm (rho A z))) = _
    rw [Equiv.symm_apply_apply, hJ]
  rcases tile_rigid h1 (A := A * JZ * A⁻¹) (by rw [h2]; exact h1) with e | e
  · have e' : JZ = 1 := by
      have := congrArg (fun B => A⁻¹ * B * A) e
      simpa [mul_assoc] using this
    have := congrArg (fun B : GL (Fin 2) ℤ => B.val 0 0) e'
    simp [JZ] at this
  · have e' : JZ = -1 := by
      have := congrArg (fun B => A⁻¹ * B * A) e
      simpa [mul_assoc] using this
    have := congrArg (fun B : GL (Fin 2) ℤ => B.val 1 1) e'
    simp [JZ] at this

/-- **The hole without rotation is on the wall**: for `a = 0` the shape of the torus has `Re z = 0` at every point, and no `g` puts it
in the open table. So for `a = 0` the hypothesis on `g` in `ClassicalLimitOn.kerr` is never met; it is met for its covers
(`cover_hypotheses_met`). -/
theorem schwarzschild_not_in_table (M k : ℝ) (q : Coord 2) (g : W) : g • gowdyPt (kerrP M 0 k) (kerrQ M 0 k) q ∉ tile := by
  refine not_mem_tile_of_re_zero ?_ g
  show kerrQ M 0 k q = 0
  simp [kerrQ, gtf]

/-- The reflection `z ↦ −z̄` as an element of `W`. -/
def reflW : W := ⟨rho JZ, JZ, rfl⟩

theorem reflW_smul (z : ℍ) : reflW • z = J • z := by
  show rho JZ z = _
  rw [rho_apply, toR_JZ]

/-- **There is a rotating hole that meets the hypotheses of the clause**: `M = 41/150`, `a = 9/150`, `k = 40/150`. At `Z = 0`,
`cos u = 3/5`, its shape, reflected, is inside the table; so on every circle there are times `τ₀ < τ₁` and an interval with the
region in the wedge, the base shorter than the circle and all the shapes in one copy of the table. -/
theorem kerr_hypotheses_met (hL : 0 < L) : ∃ M a k : ℝ, 0 < M ∧ 0 < a ∧ 0 < k ∧ k ^ 2 = M ^ 2 - a ^ 2 ∧
    ∃ τ₀ τ₁ x₀ x₁ : ℝ, τ₀ < τ₁ ∧ x₀ < x₁ ∧ x₁ - x₀ + 2 * cone τ₁ τ₀ < L ∧ coneRegion τ₀ τ₁ x₀ x₁ ⊆ wedge k ∧
      ∃ g : W, ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, g • gowdyPt (kerrP M a k) (kerrQ M a k) r ∈ tile := by
  have hk : (0 : ℝ) < 40 / 150 := by norm_num
  have hM : (0 : ℝ) < 41 / 150 := by norm_num
  have hc : Real.cos (Real.arccos (3 / 5)) = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsn : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu0 : 0 < Real.arccos (3 / 5) := Real.arccos_pos.2 (by norm_num)
  have hu1 : Real.arccos (3 / 5) < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
  obtain ⟨q, hq, -, -, hr, hcK, hexp⟩ := chart_covers (41 / 150) hk hu0 hu1 (by linarith)
  rw [hc] at hr
  rw [Real.cos_pi_div_two] at hcK
  rw [hsn, Real.sin_pi_div_two] at hexp
  have hF := gff_pos (9 / 150) hM hk hq
  have eQ : kerrQ (41 / 150) (9 / 150) (40 / 150) q = -(110700 / 286532) := by
    unfold kerrQ gtf gff
    rw [hr, hcK]
    norm_num
  have eP : Real.exp (-kerrP (41 / 150) (9 / 150) (40 / 150) q) = 312000 / 286532 := by
    unfold kerrP
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hF, hexp]
    unfold gff
    rw [hr, hcK]
    norm_num
  have hmem : reflW • gowdyPt (kerrP (41 / 150) (9 / 150) (40 / 150)) (kerrQ (41 / 150) (9 / 150) (40 / 150)) q ∈ tile := by
    rw [reflW_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [J_re]
      show 0 < -kerrQ (41 / 150) (9 / 150) (40 / 150) q
      rw [eQ]; norm_num
    · rw [J_re]
      show -kerrQ (41 / 150) (9 / 150) (40 / 150) q < 1 / 2
      rw [eQ]; norm_num
    · rw [J_normSq]
      show 1 < Complex.normSq ⟨kerrQ (41 / 150) (9 / 150) (40 / 150) q, Real.exp (-kerrP (41 / 150) (9 / 150) (40 / 150) q)⟩
      rw [Complex.normSq_mk, eQ, eP]; norm_num
  obtain ⟨δ, h1, h2, h3, h4⟩ := exists_region (isOpen_wedge _) hq (contDiffAt_kerrP (9 / 150) hM hk hq (m := 0)).continuousAt
    (contDiffAt_kerrQ (9 / 150) hM hk hq (m := 0)).continuousAt reflW hmem hL
  exact ⟨41 / 150, 9 / 150, 40 / 150, hM, by norm_num, hk, by norm_num, q 0, q 0 + δ, q 1 - δ, q 1 + δ, by linarith, by linarith,
    by linarith, h3, reflW, h4⟩

/-- **Every hole, rotating or not, has covers that meet the hypotheses of the clause**, near the point over any point `q` of the
wedge and for every stretch `c`: with `e^α` large and `β = ¼ − e^α Q(q)` the shape of the cover there is `¼ + e^α e^(−P(q)) i`. -/
theorem cover_hypotheses_met {M a k : ℝ} (hM : 0 < M) (hk : 0 < k) (hL : 0 < L) (c : ℝ) {q : Coord 2} (hq : zoom c q ∈ wedge k) :
    ∃ α β δ : ℝ, 0 < δ ∧ 2 * δ + 2 * cone (q 0 + δ) (q 0) < L ∧
      coneRegion (q 0 + c) (q 0 + δ + c) (Real.exp (-c) * (q 1 - δ)) (Real.exp (-c) * (q 1 + δ)) ⊆ wedge k ∧
      ∀ r ∈ coneRegion (q 0) (q 0 + δ) (q 1 - δ) (q 1 + δ),
        (1 : W) • gowdyPt (coverP (kerrP M a k) α c) (coverQ (kerrQ M a k) α β c) r ∈ tile := by
  let α : ℝ := kerrP M a k (zoom c q) + 1
  let β : ℝ := 1 / 4 - Real.exp α * kerrQ M a k (zoom c q)
  have hmem : (1 : W) • gowdyPt (coverP (kerrP M a k) α c) (coverQ (kerrQ M a k) α β c) q ∈ tile := by
    rw [one_smul]
    have e : gowdyPt (coverP (kerrP M a k) α c) (coverQ (kerrQ M a k) α β c) q =
        gowdyPt (coverP (kerrP M a k) α c) (fun _ => 1 / 4) q := by
      have : coverQ (kerrQ M a k) α β c q = 1 / 4 := by simp only [coverQ, β]; ring
      unfold gowdyPt
      simp only [this]
    rw [e]
    refine quarter_mem_tile ?_
    simp only [coverP, α]
    linarith
  obtain ⟨δ, h1, h2, h3, h4⟩ := exists_region (V := zoom c ⁻¹' wedge k)
    ((isOpen_wedge k).preimage (contDiff_zoom c (m := 0)).continuous) hq
    (contDiffAt_coverP α (contDiffAt_kerrP a hM hk hq (m := 0))).continuousAt
    (contDiffAt_coverQ α β (contDiffAt_kerrQ a hM hk hq (m := 0))).continuousAt 1 hmem hL
  refine ⟨α, β, δ, h1, h2, fun r hr => ?_, h4⟩
  have e : zoom c (pt (r 0 - c) (Real.exp c * r 1)) = r := by
    rw [zoom_pt, sub_add_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, pt_eta]
  rw [← e] at hr ⊢
  exact h3 (mem_coneRegion_zoom.2 hr)

end RH.GravityLaw.HoleLimit
