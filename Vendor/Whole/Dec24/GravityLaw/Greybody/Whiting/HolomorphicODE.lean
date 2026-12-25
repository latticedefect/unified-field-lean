import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Linear systems with holomorphic coefficients

`E` is a complex normed space, `U` a set in `ℂ`, `A : ℂ → E →L[ℂ] E`. A solution on `U` is a function `Y : ℂ → E` with
complex derivative `A z (Y z)` at every `z ∈ U`.

* `exists_holomorphic_solution`: `U` open and convex, `A` holomorphic on `U`, `E` complete: for `z₀ ∈ U` and `Y₀ : E` there is a
  solution on `U` with `Y z₀ = Y₀`. `exists_holomorphic_solution_of_starConvex` is the same for `U` open and star-shaped about `z₀`.
* `holomorphic_solution_unique`: `A` continuous on `U`, `U` convex: two solutions on `U` that agree at `z₀` agree on `U`.
  `holomorphic_solution_unique_of_starConvex` is the same for `U` star-shaped about `z₀`, not necessarily open.
* `hasDerivAt_line`, `hasDerivAt_horizontal`, `hasDerivAt_vertical`: a solution restricted to a line solves an ordinary equation.
* `norm_sub_le_of_segment`: Gronwall's estimate along a segment on which `‖A‖ ≤ L`.
* `exists_pair_solution`, `pair_solution_unique`: the system `R′ = f P`, `P′ = g R` with `f`, `g` holomorphic on a convex open set.

Method. The Picard terms `D₀ = Y₀`, `D_{n+1}′ = A D_n`, `D_{n+1}(z₀) = 0` exist because a holomorphic function on a convex set has
a primitive (Mathlib's `Convex.exists_forall_hasDerivWithinAt`), and `‖D_n(z)‖ ≤ ‖Y₀‖ (L |z - z₀|)ⁿ / n!` on a convex set where
`‖A‖ ≤ L`, so the series `∑ D_n` can be differentiated term by term. Uniqueness is Gronwall's estimate along the segment from `z₀`.

On the proof path: `Whiting/Continuation.lean` applies this to the radial system `R′ = P/Δ`, `P′ = -((K² - lam Δ)/Δ) R` on the
convex set `H` that contains the real ray and the contour `r₊ + i t`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody.Whiting

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Restriction to lines -/

/-- Along any line `t ↦ z + t v`: if `Y` solves `Y′ = A Y` on `U` and `z + t v ∈ U`, then `t ↦ Y (z + t v)` has derivative
`v • A(z + t v) Y(z + t v)` at `t`. -/
theorem hasDerivAt_line {U : Set ℂ} {A : ℂ → E →L[ℂ] E} {Y : ℂ → E} (hY : ∀ z ∈ U, HasDerivAt Y (A z (Y z)) z)
    (z v : ℂ) {t : ℝ} (ht : z + t * v ∈ U) :
    HasDerivAt (fun s : ℝ => Y (z + s * v)) (v • A (z + t * v) (Y (z + t * v))) t := by
  have h1 : HasDerivAt (fun s : ℝ => z + (s : ℂ) * v) v t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z
  exact HasDerivAt.scomp (h := fun s : ℝ => z + (s : ℂ) * v) t (hY _ ht) h1

/-- Along a horizontal line: `d/dτ Y(z + τ) = A(z + τ) Y(z + τ)` where `z + τ ∈ U`. -/
theorem hasDerivAt_horizontal {U : Set ℂ} {A : ℂ → E →L[ℂ] E} {Y : ℂ → E} (hY : ∀ z ∈ U, HasDerivAt Y (A z (Y z)) z)
    (z : ℂ) {τ : ℝ} (hτ : z + τ ∈ U) :
    HasDerivAt (fun s : ℝ => Y (z + s)) (A (z + τ) (Y (z + τ))) τ := by
  simpa using hasDerivAt_line hY z 1 (t := τ) (by simpa using hτ)

/-- Along a vertical line: `d/dσ Y(z + iσ) = i • A(z + iσ) Y(z + iσ)` where `z + iσ ∈ U`. -/
theorem hasDerivAt_vertical {U : Set ℂ} {A : ℂ → E →L[ℂ] E} {Y : ℂ → E} (hY : ∀ z ∈ U, HasDerivAt Y (A z (Y z)) z)
    (z : ℂ) {σ : ℝ} (hσ : z + Complex.I * σ ∈ U) :
    HasDerivAt (fun s : ℝ => Y (z + Complex.I * s)) (Complex.I • A (z + Complex.I * σ) (Y (z + Complex.I * σ))) σ := by
  simpa only [mul_comm] using hasDerivAt_line hY z Complex.I (t := σ) (by simpa only [mul_comm] using hσ)

/-! ### Gronwall along a segment, and uniqueness -/

/-- The points `z + t (w - z)`, `0 ≤ t ≤ 1`, are on the segment from `z` to `w`. -/
theorem add_mul_sub_mem_segment (z w : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z + t * (w - z) ∈ segment ℝ z w := by
  rw [segment_eq_image']
  exact ⟨t, ht, by simp⟩

/-- **Gronwall's estimate along a segment.** `Y` solves `Y′ = A Y` on `U`, the segment from `z` to `w` is in `U`, and `‖A‖ ≤ L` on it.
Then `‖Y w - Y z‖ ≤ ‖Y z‖ (exp (L ‖w - z‖) - 1)` and `‖Y w‖ ≤ ‖Y z‖ exp (L ‖w - z‖)`. -/
theorem norm_sub_le_of_segment {U : Set ℂ} {A : ℂ → E →L[ℂ] E} {Y : ℂ → E} (hY : ∀ z ∈ U, HasDerivAt Y (A z (Y z)) z)
    {z w : ℂ} (hseg : segment ℝ z w ⊆ U) {L : ℝ} (hL : ∀ x ∈ segment ℝ z w, ‖A x‖ ≤ L) :
    ‖Y w - Y z‖ ≤ ‖Y z‖ * (Real.exp (L * ‖w - z‖) - 1) ∧ ‖Y w‖ ≤ ‖Y z‖ * Real.exp (L * ‖w - z‖) := by
  have key : ‖Y w - Y z‖ ≤ ‖Y z‖ * (Real.exp (L * ‖w - z‖) - 1) := by
    set K : ℝ := L * ‖w - z‖ with hK
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Y (z + s * (w - z)) - Y z)
        ((w - z) • A (z + t * (w - z)) (Y (z + t * (w - z)))) t := fun t ht =>
      (hasDerivAt_line hY z (w - z) (hseg (add_mul_sub_mem_segment z w ht))).sub_const _
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := K * ‖Y z‖)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp) (fun t ht => by
        have hA := hL _ (add_mul_sub_mem_segment z w (Ico_subset_Icc_self ht))
        have hL0 : 0 ≤ L := (norm_nonneg _).trans hA
        have h1 : ‖Y (z + t * (w - z))‖ ≤ ‖Y (z + t * (w - z)) - Y z‖ + ‖Y z‖ := by
          simpa using norm_add_le (Y (z + t * (w - z)) - Y z) (Y z)
        rw [norm_smul]
        calc ‖w - z‖ * ‖A (z + t * (w - z)) (Y (z + t * (w - z)))‖
            ≤ ‖w - z‖ * (L * (‖Y (z + t * (w - z)) - Y z‖ + ‖Y z‖)) := by
              gcongr
              exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
          _ = K * ‖Y (z + t * (w - z)) - Y z‖ + K * ‖Y z‖ := by rw [hK]; ring) 1 ⟨zero_le_one, le_rfl⟩
    have hb : gronwallBound 0 K (K * ‖Y z‖) (1 - 0) = ‖Y z‖ * (Real.exp K - 1) := by
      by_cases h0 : K = 0
      · simp [h0, gronwallBound_K0]
      · rw [gronwallBound_of_K_ne_0 h0]
        field_simp
        simp
    rw [hb] at hG
    simpa using hG
  refine ⟨key, ?_⟩
  have h1 : ‖Y w‖ ≤ ‖Y w - Y z‖ + ‖Y z‖ := by simpa using norm_add_le (Y w - Y z) (Y z)
  linarith

/-- **Uniqueness on a star-shaped set.** `A` is continuous on `U`, and `U` is star-shaped about `z₀`: two solutions of `Y′ = A Y` on `U`
with the same value at `z₀` agree on `U`. -/
theorem holomorphic_solution_unique_of_starConvex {U : Set ℂ} {z₀ : ℂ} (hstar : StarConvex ℝ z₀ U) {A : ℂ → E →L[ℂ] E}
    (hA : ContinuousOn A U) {Y₁ Y₂ : ℂ → E} (h₁ : ∀ z ∈ U, HasDerivAt Y₁ (A z (Y₁ z)) z)
    (h₂ : ∀ z ∈ U, HasDerivAt Y₂ (A z (Y₂ z)) z) (h0 : Y₁ z₀ = Y₂ z₀) : EqOn Y₁ Y₂ U := by
  intro w hw
  have hseg := hstar.segment_subset hw
  have hcomp : IsCompact (segment ℝ z₀ w) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨L, hL⟩ := hcomp.exists_bound_of_continuousOn (hA.mono hseg)
  have hd : ∀ z ∈ U, HasDerivAt (fun z => Y₁ z - Y₂ z) (A z (Y₁ z - Y₂ z)) z := fun z hz => by
    rw [map_sub]
    exact (h₁ z hz).fun_sub (h₂ z hz)
  have h := (norm_sub_le_of_segment hd hseg hL).2
  rw [h0, sub_self, norm_zero, zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **It is unique.** `A` is continuous on the convex set `U`: two solutions of `Y′ = A Y` on `U` with the same value at `z₀ ∈ U` agree
on `U`. (That `U` is open is not used.) -/
theorem holomorphic_solution_unique {U : Set ℂ} (_hU : IsOpen U) (hconv : Convex ℝ U) {A : ℂ → E →L[ℂ] E}
    (hA : ContinuousOn A U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {Y₁ Y₂ : ℂ → E} (h₁ : ∀ z ∈ U, HasDerivAt Y₁ (A z (Y₁ z)) z)
    (h₂ : ∀ z ∈ U, HasDerivAt Y₂ (A z (Y₂ z)) z) (h0 : Y₁ z₀ = Y₂ z₀) : EqOn Y₁ Y₂ U :=
  holomorphic_solution_unique_of_starConvex (hconv.starConvex hz₀) hA h₁ h₂ h0

/-! ### Existence -/

/-- A point `z` of an open set `U` that contains the segment from `z₀` to `z` has with that segment a compact convex neighbourhood in `U`. -/
theorem exists_convex_compact {U : Set ℂ} (hU : IsOpen U) {z₀ z : ℂ} (hseg : segment ℝ z₀ z ⊆ U) :
    ∃ δ > 0, IsCompact (cthickening δ (segment ℝ z₀ z)) ∧ Convex ℝ (cthickening δ (segment ℝ z₀ z)) ∧
      cthickening δ (segment ℝ z₀ z) ⊆ U ∧ z₀ ∈ thickening δ (segment ℝ z₀ z) ∧ z ∈ thickening δ (segment ℝ z₀ z) := by
  have hcomp : IsCompact (segment ℝ z₀ z) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hcomp.exists_cthickening_subset_open hU hseg
  exact ⟨δ, hδ, hcomp.cthickening, (convex_segment z₀ z).cthickening δ, hsub,
    self_subset_thickening hδ _ (left_mem_segment ℝ z₀ z), self_subset_thickening hδ _ (right_mem_segment ℝ z₀ z)⟩

/-- One Picard step in norm: `D′ = A F` on `U`, `D z₀ = 0`, `‖A‖ ≤ L` on a convex set `K ⊆ U` with `z₀ ∈ K`, and
`‖F w‖ ≤ c (L |w - z₀|)ⁿ / n!` on `K`. Then `‖D w‖ ≤ c (L |w - z₀|)ⁿ⁺¹ / (n+1)!` on `K`. -/
theorem picard_step_bound {U K : Set ℂ} (hK : Convex ℝ K) (hKU : K ⊆ U) {A : ℂ → E →L[ℂ] E} {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    {L c : ℝ} (hL : ∀ w ∈ K, ‖A w‖ ≤ L) {F D : ℂ → E} (hD0 : D z₀ = 0) (hD : ∀ z ∈ U, HasDerivAt D (A z (F z)) z) {n : ℕ}
    (hF : ∀ w ∈ K, ‖F w‖ ≤ c * ((L * ‖w - z₀‖) ^ n / n.factorial)) {w : ℂ} (hw : w ∈ K) :
    ‖D w‖ ≤ c * ((L * ‖w - z₀‖) ^ (n + 1) / (n + 1).factorial) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ hz₀)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t * (w - z₀) ∈ K := fun t ht =>
    hK.segment_subset hz₀ hw (add_mul_sub_mem_segment z₀ w ht)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => D (z₀ + s * (w - z₀)))
      ((w - z₀) • A (z₀ + t * (w - z₀)) (F (z₀ + t * (w - z₀)))) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * (w - z₀)) (w - z₀) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z₀)).const_add z₀
    exact HasDerivAt.scomp (h := fun s : ℝ => z₀ + (s : ℂ) * (w - z₀)) t (hD _ (hKU (hmem t ht))) h1
  have hfac : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => c * ((L * ‖w - z₀‖ * s) ^ (n + 1) / (n + 1).factorial))
      (‖w - z₀‖ * (L * (c * ((L * ‖w - z₀‖ * t) ^ n / n.factorial)))) t := fun t => by
    have h := ((((hasDerivAt_id t).const_mul (L * ‖w - z₀‖)).pow (n + 1)).div_const ((n + 1).factorial : ℝ)).const_mul c
    refine h.congr_deriv ?_
    rw [hfac]
    simp only [id, Nat.add_sub_cancel]
    push_cast
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [hD0]) hB (fun t ht => by
      have hm := hmem t (Ico_subset_Icc_self ht)
      have hF' := hF _ hm
      have he : ‖z₀ + t * (w - z₀) - z₀‖ = ‖w - z₀‖ * t := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm]
      rw [he, ← mul_assoc] at hF'
      rw [norm_smul]
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hL _ hm) hF' (norm_nonneg _) hL0))
    (right_mem_Icc.2 zero_le_one)
  simpa using h

/-- **A linear system with holomorphic coefficients on a convex open set has a holomorphic solution with a given value at a point.**
`U` is open and convex, `A` is holomorphic on `U`, `z₀ ∈ U`, `E` is complete. -/
theorem exists_holomorphic_solution [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    {A : ℂ → E →L[ℂ] E} (hA : DifferentiableOn ℂ A U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (Y₀ : E) :
    ∃ Y : ℂ → E, Y z₀ = Y₀ ∧ ∀ z ∈ U, HasDerivAt Y (A z (Y z)) z := by
  have step : ∀ F : ℂ → E, ∃ g : ℂ → E, DifferentiableOn ℂ F U → g z₀ = 0 ∧ ∀ z ∈ U, HasDerivAt g (A z (F z)) z := by
    intro F
    by_cases hF : DifferentiableOn ℂ F U
    · obtain ⟨g, hg⟩ := hconv.exists_forall_hasDerivWithinAt (hA.clm_apply hF)
      obtain ⟨g', h0, hg'⟩ := Complex.IsExactOn.with_val_at
        ⟨g, fun z hz => (hg z hz).hasDerivAt (hU.mem_nhds hz)⟩ z₀ 0
      exact ⟨g', fun _ => ⟨h0, hg'⟩⟩
    · exact ⟨0, fun h => absurd h hF⟩
  choose P hP using step
  let D : ℕ → ℂ → E := fun n => Nat.rec (fun _ => Y₀) (fun _ F => P F) n
  have hDd : ∀ n, DifferentiableOn ℂ (D n) U := by
    intro n
    induction n with
    | zero => exact differentiableOn_const Y₀
    | succ n ih => exact fun z hz => ((hP _ ih).2 z hz).differentiableAt.differentiableWithinAt
  have hD0 : ∀ n, D (n + 1) z₀ = 0 := fun n => (hP _ (hDd n)).1
  have hD : ∀ n, ∀ z ∈ U, HasDerivAt (D (n + 1)) (A z (D n z)) z := fun n => (hP _ (hDd n)).2
  refine ⟨fun z => ∑' n, D n z, ?_, fun z hz => ?_⟩
  · show ∑' n, D n z₀ = Y₀
    refine tsum_eq_single 0 fun n hn => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact hD0 m
  obtain ⟨δ, -, hKc, hKconv, hKU, hz₀V, hzV⟩ := exists_convex_compact hU (hconv.segment_subset hz₀ hz)
  set K := cthickening δ (segment ℝ z₀ z)
  set V := thickening δ (segment ℝ z₀ z)
  have hVK : V ⊆ K := thickening_subset_cthickening _ _
  obtain ⟨L, hL⟩ := hKc.exists_bound_of_continuousOn (hA.continuousOn.mono hKU)
  obtain ⟨ρ, hρ⟩ := hKc.exists_bound_of_continuousOn (f := fun w => w - z₀) (by fun_prop)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ (hVK hz₀V))
  have hb : ∀ n, ∀ w ∈ K, ‖D n w‖ ≤ ‖Y₀‖ * ((L * ‖w - z₀‖) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero => intro w _; simp [D]
    | succ n ih => exact fun w hw => picard_step_bound hKconv hKU (hVK hz₀V) hL (hD0 n) (hD n) ih hw
  have hbρ : ∀ n, ∀ w ∈ K, ‖D n w‖ ≤ ‖Y₀‖ * ((L * ρ) ^ n / n.factorial) := fun n w hw => by
    refine (hb n w hw).trans ?_
    gcongr
    exact hρ w hw
  have hsum : Summable fun n : ℕ => ‖Y₀‖ * ((L * ρ) ^ n / n.factorial) :=
    (Real.summable_pow_div_factorial (L * ρ)).mul_left _
  have hsD : ∀ w ∈ K, Summable fun n => D n w := fun w hw => .of_norm_bounded hsum fun n => hbρ n w hw
  let D' : ℕ → ℂ → E := fun n w => Nat.casesOn n 0 fun m => A w (D m w)
  let u : ℕ → ℝ := fun n => Nat.casesOn n 0 fun m => L * (‖Y₀‖ * ((L * ρ) ^ m / m.factorial))
  have hu : Summable u := (summable_nat_add_iff 1).1 (hsum.mul_left L)
  have hbA : ∀ m, ∀ w ∈ V, ‖A w (D m w)‖ ≤ L * (‖Y₀‖ * ((L * ρ) ^ m / m.factorial)) := fun m w hw =>
    ((A w).le_opNorm _).trans (mul_le_mul (hL w (hVK hw)) (hbρ m w (hVK hw)) (norm_nonneg _) hL0)
  have hbD' : ∀ n, ∀ w ∈ V, ‖D' n w‖ ≤ u n := by
    intro n w hw
    cases n with
    | zero => simp [D', u]
    | succ n => exact hbA n w hw
  have hder := hasDerivAt_tsum_of_isPreconnected (g := D) (g' := D') (u := u) hu isOpen_thickening
    ((convex_segment z₀ z).thickening δ).isPreconnected
    (fun n w hw => by
      cases n with
      | zero => exact hasDerivAt_const w Y₀
      | succ n => exact hD n w (hKU (hVK hw)))
    hbD' hz₀V (hsD z₀ (hVK hz₀V)) hzV
  refine hder.congr_deriv ?_
  have hs' : Summable fun n => D' n z :=
    (summable_nat_add_iff 1).1 ((hsD z (hVK hzV)).mapL (A z))
  rw [hs'.tsum_eq_zero_add, (A z).map_tsum (hsD z (hVK hzV))]
  exact zero_add _

/-- **Existence on a star-shaped open set.** `U` is open and star-shaped about `z₀ ∈ U`, `A` is holomorphic on `U`, `E` is complete.
The solutions on convex neighbourhoods of the segments from `z₀` agree where they meet, by uniqueness. -/
theorem exists_holomorphic_solution_of_starConvex [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ}
    (hstar : StarConvex ℝ z₀ U) (hz₀ : z₀ ∈ U) {A : ℂ → E →L[ℂ] E} (hA : DifferentiableOn ℂ A U) (Y₀ : E) :
    ∃ Y : ℂ → E, Y z₀ = Y₀ ∧ ∀ z ∈ U, HasDerivAt Y (A z (Y z)) z := by
  have hloc : ∀ z : ℂ, ∃ (V : Set ℂ) (F : ℂ → E), z ∈ U → IsOpen V ∧ Convex ℝ V ∧ V ⊆ U ∧ z₀ ∈ V ∧ z ∈ V ∧ F z₀ = Y₀ ∧
      ∀ w ∈ V, HasDerivAt F (A w (F w)) w := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨δ, -, -, -, hKU, h0, h1⟩ := exists_convex_compact hU (hstar.segment_subset hz)
      have hVU := (thickening_subset_cthickening δ (segment ℝ z₀ z)).trans hKU
      have hVc := (convex_segment (𝕜 := ℝ) z₀ z).thickening δ
      obtain ⟨F, hF0, hF⟩ := exists_holomorphic_solution isOpen_thickening hVc (hA.mono hVU) h0 Y₀
      exact ⟨_, F, fun _ => ⟨isOpen_thickening, hVc, hVU, h0, h1, hF0, hF⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hz⟩
  choose V F h using hloc
  refine ⟨fun z => F z z, (h z₀ hz₀).2.2.2.2.2.1, fun z hz => ?_⟩
  obtain ⟨hVo, hVc, hVU, h0, h1, hF0, hF⟩ := h z hz
  refine (hF z h1).congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds h1] with w hw
  obtain ⟨-, hWc, -, h0', h1', hG0, hG⟩ := h w (hVU hw)
  exact holomorphic_solution_unique_of_starConvex ((hWc.inter hVc).starConvex ⟨h0', h0⟩)
    (hA.continuousOn.mono (inter_subset_right.trans hVU)) (fun x hx => hG x hx.1) (fun x hx => hF x hx.2)
    (hG0.trans hF0.symm) ⟨h1', hw⟩

/-! ### The pair `R′ = f P`, `P′ = g R` -/

/-- The coefficient of the system `R′ = f P`, `P′ = g R` on `ℂ × ℂ`: `(R, P) ↦ (f P, g R)`. -/
def pairCoeff (f g : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  f • (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ) +
    g • (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)

@[simp] theorem pairCoeff_apply (f g : ℂ) (Y : ℂ × ℂ) : pairCoeff f g Y = (f * Y.2, g * Y.1) := by
  simp [pairCoeff]

/-- `Y = (R, P)` solves the system with coefficient `pairCoeff` exactly when `R′ = f P` and `P′ = g R`. -/
theorem hasDerivAt_pair_iff {f g z : ℂ} {R P : ℂ → ℂ} :
    HasDerivAt (fun z => (R z, P z)) (pairCoeff f g (R z, P z)) z ↔
      HasDerivAt R (f * P z) z ∧ HasDerivAt P (g * R z) z := by
  rw [pairCoeff_apply]
  refine ⟨fun h => ?_, fun h => h.1.prodMk h.2⟩
  have h1 := (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (R z, P z))).comp_hasDerivAt z h
  have h2 := (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (R z, P z))).comp_hasDerivAt z h
  exact ⟨h1, h2⟩

/-- **The system `R′ = f P`, `P′ = g R`** with `f`, `g` holomorphic on the convex open set `U` has a solution on `U` with given values
`R₀`, `P₀` at `z₀ ∈ U`. -/
theorem exists_pair_solution {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (R₀ P₀ : ℂ) :
    ∃ R P : ℂ → ℂ, R z₀ = R₀ ∧ P z₀ = P₀ ∧ ∀ z ∈ U, HasDerivAt R (f z * P z) z ∧ HasDerivAt P (g z * R z) z := by
  have hA : DifferentiableOn ℂ (fun z => pairCoeff (f z) (g z)) U := (hf.smul_const _).add (hg.smul_const _)
  obtain ⟨Y, hY0, hY⟩ := exists_holomorphic_solution hU hconv hA hz₀ (R₀, P₀)
  exact ⟨fun z => (Y z).1, fun z => (Y z).2, by simp [hY0], by simp [hY0], fun z hz => hasDerivAt_pair_iff.1 (hY z hz)⟩

/-- **The solution of `R′ = f P`, `P′ = g R` is unique**: `f`, `g` continuous on the convex set `U`, two solutions on `U` with the same
values at `z₀ ∈ U` agree on `U`. -/
theorem pair_solution_unique {U : Set ℂ} (hconv : Convex ℝ U) {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {R₁ P₁ R₂ P₂ : ℂ → ℂ}
    (h₁ : ∀ z ∈ U, HasDerivAt R₁ (f z * P₁ z) z ∧ HasDerivAt P₁ (g z * R₁ z) z)
    (h₂ : ∀ z ∈ U, HasDerivAt R₂ (f z * P₂ z) z ∧ HasDerivAt P₂ (g z * R₂ z) z) (hR : R₁ z₀ = R₂ z₀) (hP : P₁ z₀ = P₂ z₀) :
    EqOn R₁ R₂ U ∧ EqOn P₁ P₂ U := by
  have hA : ContinuousOn (fun z => pairCoeff (f z) (g z)) U := (hf.smul continuousOn_const).add (hg.smul continuousOn_const)
  have h := holomorphic_solution_unique_of_starConvex (hconv.starConvex hz₀) hA (fun z hz => hasDerivAt_pair_iff.2 (h₁ z hz))
    (fun z hz => hasDerivAt_pair_iff.2 (h₂ z hz)) (by simp [hR, hP])
  exact ⟨fun z hz => congrArg Prod.fst (h hz), fun z hz => congrArg Prod.snd (h hz)⟩

end RH.GravityLaw.Greybody.Whiting
