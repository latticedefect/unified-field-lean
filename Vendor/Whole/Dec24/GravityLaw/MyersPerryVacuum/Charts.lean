import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Vacuum
import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Charts of the directions, and Kerr

The latitude chart `thetaChart` (`m = sin θ`, `α = cos θ`) for one spin, in which the Myers–Perry metric is the Kerr metric of
the tree, matrix for matrix (`mpMetric_eq_kerrBL`); the charts `sideChart j σ` and `hemi σ`, which solve the constraint for one
direction cosine, for any number of spins. Together they cover the unit sphere (`exists_chart`). The domain of the vacuum theorem
has points at arbitrarily large radius for every mass and spins (`exterior_nonempty`).

On the proof path: Kerr is the case of one spin, and the vacuum theorem is about a nonempty domain.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Matrix Topology
open Matrix RH.QueensKerr Real

variable {n : ℕ}

/-! ## One spin: Kerr -/

theorem hasFDerivAt_sin_coord (y : Coord 1) : HasFDerivAt (fun y : Coord 1 => sin (y 0))
    (cos (y 0) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) y :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.sin

theorem hasFDerivAt_cos_coord (y : Coord 1) : HasFDerivAt (fun y : Coord 1 => cos (y 0))
    (-sin (y 0) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) y :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.cos

/-- The latitude chart of the circle of directions: `m = sin θ`, `α = cos θ`, for every `θ`. -/
def thetaChart : SphereChart 1 where
  W := Set.univ
  m := fun _ y => sin (y 0)
  α := fun y => cos (y 0)
  isOpen := isOpen_univ
  smooth_m := fun _ _ _ => (contDiff_sin.comp (contDiff_apply ℝ ℝ (0 : Fin 1))).contDiffAt
  smooth_α := fun _ _ => (contDiff_cos.comp (contDiff_apply ℝ ℝ (0 : Fin 1))).contDiffAt
  unit := fun y _ => by simp
  immersive := fun y _ v h1 h2 => by
    have e1 := h1 0
    rw [(hasFDerivAt_sin_coord y).fderiv] at e1
    rw [(hasFDerivAt_cos_coord y).fderiv] at h2
    simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at e1 h2
    funext i
    rw [Subsingleton.elim i 0]
    simp only [Pi.zero_apply]
    linear_combination cos (y 0) * e1 - sin (y 0) * h2 - v 0 * sin_sq_add_cos_sq (y 0)

/-- **The Myers–Perry form with one spin is the Kerr form of `ErgoMetric.lean`**, with `μ = 2M` and the spin reversed. -/
theorem myersPerry_one_eq_kerr (M a r θ dt dr dθ dφ : ℝ) :
    myersPerry 1 (2 * M) (fun _ => -a) r (fun _ => sin θ) dt dr (fun _ => cos θ * dθ) (-sin θ * dθ) (fun _ => dφ) =
      kerr M a r θ dt dr dθ dφ := by
  have hc := sin_sq_add_cos_sq θ
  have hc' : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith
  simp only [myersPerry, kerr, Fin.prod_univ_one, Fin.sum_univ_one]
  by_cases h : r ^ 2 + a ^ 2 = 0
  · have hr : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg a]
    have ha : a = 0 := by nlinarith [sq_nonneg r, sq_nonneg a]
    subst hr; subst ha; simp
  · have hS : (r ^ 2 + (-a) ^ 2) * (1 - (-a) ^ 2 * sin θ ^ 2 / (r ^ 2 + (-a) ^ 2)) = r ^ 2 + a ^ 2 * cos θ ^ 2 := by
      rw [neg_sq, hc']; field_simp; ring
    rw [hS, show r ^ 2 + (-a) ^ 2 - 2 * M * r = r ^ 2 - 2 * M * r + a ^ 2 by ring]
    generalize hE : r ^ 2 + a ^ 2 * cos θ ^ 2 = E
    linear_combination (r ^ 2 * dθ ^ 2) * hc + dθ ^ 2 * hE

/-- **With one spin the Myers–Perry metric field is the Kerr metric field**: the same matrix at every point. -/
theorem mpMetric_eq_kerrBL (M a : ℝ) : mpMetric (2 * M) (fun _ => -a) thetaChart = Horizon.kerrBL M a := by
  refine Horizon.eq_kerrBL_of_quad (g := mpMetric (2 * M) (fun _ : Fin 1 => -a) thetaChart)
    (fun p => mpMetric_symm (2 * M) (fun _ : Fin 1 => -a) thetaChart p) fun p v => ?_
  rw [← myersPerry_one_eq_kerr]
  refine (quad_mpMetric (2 * M) (fun _ => -a) thetaChart p v).trans ?_
  have h1 : ∀ i, fderiv ℝ (thetaChart.m i) (lat p) (lat v) = cos (p 2) * v 2 := fun i => by
    change fderiv ℝ (fun y : Coord 1 => sin (y 0)) (lat p) (lat v) = _
    rw [(hasFDerivAt_sin_coord _).fderiv]; rfl
  have h2 : fderiv ℝ thetaChart.α (lat p) (lat v) = -sin (p 2) * v 2 := by
    change fderiv ℝ (fun y : Coord 1 => cos (y 0)) (lat p) (lat v) = _
    rw [(hasFDerivAt_cos_coord _).fderiv]; rfl
  simp only [h1, h2]
  have h3 : (fun i : Fin 1 => v (iF i)) = fun _ => v 3 := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [h3]; rfl

/-- **The Kerr metric of the tree is vacuum**, off `r = 0`, the two horizons and the axis. -/
theorem kerrBL_isVacuum (M a : ℝ) :
    IsVacuum (Horizon.kerrBL M a) {p | p 1 ≠ 0 ∧ p 1 ^ 2 - 2 * M * p 1 + a ^ 2 ≠ 0 ∧ sin (p 2) ≠ 0} := by
  intro p hp
  rw [← mpMetric_eq_kerrBL]
  refine mpMetric_isVacuum (2 * M) (fun _ : Fin 1 => -a) thetaChart p ⟨Set.mem_univ _, hp.1, ?_, fun _ => hp.2.2⟩
  change (∏ _i : Fin 1, (p 1 ^ 2 + (-a) ^ 2)) - 2 * M * p 1 ≠ 0
  rw [Fin.prod_univ_one]
  intro h; exact hp.2.1 (by linarith)

/-! ## Charts for any number of spins -/

/-- `√(1 − ∑ y²)`. -/
def capR (y : Coord n) : ℝ := √(1 - ∑ i, y i ^ 2)

theorem isOpen_ball' : IsOpen {y : Coord n | ∑ i, y i ^ 2 < 1} :=
  isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const

theorem capR_smooth {y : Coord n} (hy : ∑ i, y i ^ 2 < 1) : ContDiffAt ℝ 3 (capR : Coord n → ℝ) y :=
  (contDiffAt_const.sub (ContDiffAt.sum fun i _ => ((contDiff_apply ℝ ℝ i).contDiffAt.pow 2))).sqrt (by
    have : 0 < 1 - ∑ i, y i ^ 2 := by linarith
    exact this.ne')

theorem capR_sq {y : Coord n} (hy : ∑ i, y i ^ 2 < 1) : capR y ^ 2 = 1 - ∑ i, y i ^ 2 := Real.sq_sqrt (by linarith)

theorem fderiv_coord (i : Fin n) (y v : Coord n) : fderiv ℝ (fun y : Coord n => y i) y v = v i := by
  have : HasFDerivAt (fun y : Coord n => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  rw [this.fderiv]; rfl

/-- The half sphere `α = σ √(1 − ∑ m²)`, `σ = ±1`, with the `m i` as coordinates. -/
def hemi (n : ℕ) (σ : ℝ) (hσ : σ ^ 2 = 1) : SphereChart n where
  W := {y | ∑ i, y i ^ 2 < 1}
  m := fun i y => y i
  α := fun y => σ * capR y
  isOpen := isOpen_ball'
  smooth_m := fun i _ _ => (contDiff_apply ℝ ℝ i).contDiffAt
  smooth_α := fun _ hy => contDiffAt_const.mul (capR_smooth hy)
  unit := fun y hy => by rw [mul_pow, hσ, capR_sq hy]; ring
  immersive := fun y _ v h _ => funext fun i => by rw [← fderiv_coord i y v]; exact h i

/-- The half sphere `m j = σ √(1 − ∑_{i≠j} m i² − α²)`, with the other `m i` and `α` (in the place `j`) as coordinates. -/
def sideChart (j : Fin n) (σ : ℝ) (hσ : σ ^ 2 = 1) : SphereChart n where
  W := {y | ∑ i, y i ^ 2 < 1}
  m := fun i y => if i = j then σ * capR y else y i
  α := fun y => y j
  isOpen := isOpen_ball'
  smooth_m := fun i y hy => by
    by_cases h : i = j
    · simp only [h, if_true]; exact contDiffAt_const.mul (capR_smooth hy)
    · simp only [h, if_false]; exact (contDiff_apply ℝ ℝ i).contDiffAt
  smooth_α := fun _ _ => (contDiff_apply ℝ ℝ j).contDiffAt
  unit := fun y hy => by
    have e : ∀ i, (if i = j then σ * capR y else y i) ^ 2 = y i ^ 2 + if i = j then capR y ^ 2 - y j ^ 2 else 0 := fun i => by
      split_ifs with h
      · subst h; rw [mul_pow, hσ]; ring
      · ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [capR_sq hy]; ring
  immersive := fun y _ v h1 h2 => funext fun i => by
    by_cases h : i = j
    · subst h; rw [← fderiv_coord i y v]; exact h2
    · have := h1 i
      simp only [h, if_false] at this
      rw [← fderiv_coord i y v]; exact this

/-- **The charts cover the sphere of directions.** -/
theorem exists_chart (m₀ : Fin n → ℝ) (α₀ : ℝ) (hu : ∑ i, m₀ i ^ 2 + α₀ ^ 2 = 1) :
    ∃ c : SphereChart n, ∃ y ∈ c.W, (∀ i, c.m i y = m₀ i) ∧ c.α y = α₀ := by
  have sg : ∀ x : ℝ, x ≠ 0 → ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * √(x ^ 2) = x := fun x _ => by
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 x with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  by_cases h : α₀ = 0
  · obtain ⟨j, hj⟩ : ∃ j, m₀ j ≠ 0 := by
      by_contra hn; push Not at hn; simp [hn, h] at hu
    obtain ⟨σ, hσ, hs⟩ := sg _ hj
    have e : ∑ i, Function.update m₀ j α₀ i ^ 2 = 1 - m₀ j ^ 2 := by
      have : ∀ i, Function.update m₀ j α₀ i ^ 2 = m₀ i ^ 2 + if i = j then α₀ ^ 2 - m₀ j ^ 2 else 0 := fun i => by
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; linarith
    refine ⟨sideChart j σ hσ, Function.update m₀ j α₀, ?_, fun i => ?_, ?_⟩
    · change ∑ i, Function.update m₀ j α₀ i ^ 2 < 1
      rw [e]; have := pow_pos (abs_pos.2 hj) 2; rw [sq_abs] at this; linarith
    · change (if i = j then σ * capR (Function.update m₀ j α₀) else Function.update m₀ j α₀ i) = m₀ i
      split_ifs with hi
      · rw [capR, e, hi, show 1 - (1 - m₀ j ^ 2) = m₀ j ^ 2 by ring, hs]
      · exact Function.update_of_ne hi _ _
    · change Function.update m₀ j α₀ j = α₀; simp
  · obtain ⟨σ, hσ, hs⟩ := sg _ h
    refine ⟨hemi n σ hσ, m₀, ?_, fun i => rfl, ?_⟩
    · change ∑ i, m₀ i ^ 2 < 1
      have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; linarith
    · change σ * capR m₀ = α₀
      rw [capR, show 1 - ∑ i, m₀ i ^ 2 = α₀ ^ 2 by linarith, hs]

/-- **The vacuum domain is not empty**: with at least one spin plane it has points beyond every radius, outside the horizon. -/
theorem exterior_nonempty (hn : 0 < n) (μ : ℝ) (a : Fin n → ℝ) (R : ℝ) :
    ∃ p ∈ mpDomain μ a (hemi n 1 (one_pow 2)), R < p (iR n) ∧ 0 < horizonFn μ a (p (iR n)) := by
  set r : ℝ := |R| + |μ| + 1 with hr
  have hR := le_abs_self R; have hR0 := abs_nonneg R; have hμ := le_abs_self μ; have hμ0 := abs_nonneg μ
  have h1 : 1 ≤ r := by linarith
  have hΔ : 0 < horizonFn μ a r := by
    have h2 : r ^ 2 ≤ ∏ i, (r ^ 2 + a i ^ 2) := by
      calc r ^ 2 ≤ (r ^ 2) ^ n := le_self_pow₀ (by nlinarith) hn.ne'
        _ = ∏ _i : Fin n, r ^ 2 := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => sq_nonneg r) fun i _ => le_add_of_nonneg_right (sq_nonneg (a i))
    have h3 : μ * r < r ^ 2 := by nlinarith
    unfold horizonFn; linarith
  have hN : (0 : ℝ) < n + 1 := by positivity
  refine ⟨vec 0 r (fun _ => 1 / (n + 1)) 0, ⟨?_, ?_, ?_, fun j => ?_⟩, ?_, ?_⟩
  · change ∑ i, (vec 0 r (fun _ => 1 / ((n : ℝ) + 1)) 0 : Coord (2 + (n + n))) (iY i) ^ 2 < 1
    simp only [vec_Y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · rw [vec_R]; linarith
  · rw [vec_R]; exact hΔ.ne'
  · change (vec 0 r (fun _ => 1 / ((n : ℝ) + 1)) 0 : Coord (2 + (n + n))) (iY j) ≠ 0
    rw [vec_Y]; positivity
  · rw [vec_R]; linarith
  · rw [vec_R]; exact hΔ

end RH.GravityLaw.MyersPerryVacuum
