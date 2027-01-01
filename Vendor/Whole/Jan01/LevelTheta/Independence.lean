import Vendor.Whole.Jan01.LevelTheta.Binary
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Periodic
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The eleven weight-3 theta series of discriminant `−167` are linearly independent

Tom, 2027-01-01: "Prove independence" (`dag/plans/2027-01-01_level_N_theta_plan.md`, step 7; ch. 8, item 68).

* **`coeffs_zero`**: a power series `∑ bₘ qᵐ` with `∑ |bₘ| rᵐ < ∞`, `b₀ = 0`, vanishing for `0 < |q| < r`, has every
  `bₘ = 0` (Mathlib's `HasFPowerSeriesAt.eq_zero`).
* **`shell_sum_binL`**: the `qᵐ` coefficient of `Θ_{[A,B,C],(v₁+iv₂)²}` (the tree's `hasSum_wSeries`) is
  `(1/2A) ∑_{Am² + Bmn + Cn² = m} ((2Am + Bn) + in√D)² = (R(m) + i√D S(m))/(2A)` with
  `R = ∑ (2Am + Bn)² − Dn²`, `S = ∑ 2(2Am + Bn)n`, over the box `|m| ≤ 4Cm/D`, `|n| ≤ 4Am/D`.
* **`independent_167`**: the eleven functions `τ ↦ Θ_{f,(v₁+iv₂)²}(τ)`, `f` the reduced forms of discriminant `−167`, are
  linearly independent over `ℂ`. The coefficients at `m = 1, 2, 3, 4, 6, 7, 8, 9, 11, 14, 21` (computed by `decide`) form an
  invertible system: `(A, ±B, C)` have conjugate coefficients, so the combination splits into the real parts `R` of the six
  classes up to inversion and the imaginary parts `S` of the five non-ambiguous pairs, and the `11 × 11` integer system in
  those is triangular up to one `2 × 2` block.
So the CM part of `S₃(Γ₀(167), χ₋₁₆₇)` has dimension at least eleven.
-/

set_option autoImplicit false

open Complex MeasureTheory Module Filter Topology
open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify
open RH.ThetaEveryRank RH.EichlerTheta
open scoped UpperHalfPlane

namespace RH.LevelTheta

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **Uniqueness of `q`-expansions.** -/
theorem coeffs_zero (b : ℕ → ℂ) (hb0 : b 0 = 0) (r : ℝ) (hr0 : 0 < r)
    (hsum : Summable fun m => ‖b m‖ * r ^ m)
    (hz : ∀ q : ℂ, q ≠ 0 → ‖q‖ < r → HasSum (fun m => b m * q ^ m) 0) : ∀ m, b m = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℂ b
  have hn : ∀ n, ‖p n‖ = ‖b n‖ := fun n => FormalMultilinearSeries.ofScalars_norm ℂ b n
  have hrad : ((r.toNNReal : NNReal) : ENNReal) ≤ p.radius :=
    p.le_radius_of_summable (by
      refine hsum.congr fun n => ?_
      rw [hn, Real.coe_toNNReal _ hr0.le])
  have hpos : 0 < p.radius := lt_of_lt_of_le (by simpa using hr0) hrad
  have hp := p.hasFPowerSeriesOnBall hpos
  have hzero : ∀ q ∈ Metric.ball (0 : ℂ) r, p.sum q = 0 := by
    intro q hq
    rw [mem_ball_zero_iff] at hq
    have hs : p.sum q = ∑' n, b n • q ^ n := FormalMultilinearSeries.ofScalars_sum_eq b q
    rw [hs]
    by_cases h0 : q = 0
    · subst h0
      rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp [hb0]
    · simpa [smul_eq_mul] using (hz q h0 hq).tsum_eq
  have hat : HasFPowerSeriesAt 0 p 0 := by
    refine (hp.hasFPowerSeriesAt).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with q hq
    exact hzero q hq
  have hp0 := hat.eq_zero
  intro m
  have := FormalMultilinearSeries.coeff_ofScalars (p := b) (n := m)
  rw [← this]
  change p.coeff m = 0
  rw [hp0]; rfl

section Box

variable (A B C : ℤ)

/-- `{−X, …, X}`. -/
def boxZ (X : ℕ) : Finset ℤ :=
  (Finset.range (2 * X + 1)).image fun i : ℕ => (i : ℤ) - X

theorem mem_boxZ (X : ℕ) (x : ℤ) : x ∈ boxZ X ↔ -(X : ℤ) ≤ x ∧ x ≤ X := by
  simp only [boxZ, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(x + X).toNat, by omega, by omega⟩

/-- The representations of `m` by `[A, B, C]`, in the box `|x| ≤ 4Cm/D`, `|y| ≤ 4Am/D`. -/
def reps (m : ℕ) : Finset (ℤ × ℤ) :=
  ((boxZ ((4 * C * m) / (4 * A * C - B ^ 2)).toNat) ×ˢ (boxZ ((4 * A * m) / (4 * A * C - B ^ 2)).toNat)).filter
    fun p => A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 = m

theorem abs_le_of_sq_le {x X : ℤ} (h : x ^ 2 ≤ X) : -X ≤ x ∧ x ≤ X := by
  constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]

variable {A B C}

theorem mem_reps (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (m : ℕ) (p : ℤ × ℤ) :
    p ∈ reps A B C m ↔ A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 = m := by
  simp only [reps, Finset.mem_filter, Finset.mem_product, mem_boxZ]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · have hC : 0 < C := by nlinarith [sq_nonneg B]
    have key : (4 * A * C - B ^ 2) * p.1 ^ 2 ≤ 4 * C * m := by
      rw [← h]; nlinarith [sq_nonneg (B * p.1 + 2 * C * p.2)]
    have hx : p.1 ^ 2 ≤ (4 * C * m) / (4 * A * C - B ^ 2) := (Int.le_ediv_iff_mul_le hD).2 (by linarith)
    have hnn : 0 ≤ (4 * C * m) / (4 * A * C - B ^ 2) := le_trans (sq_nonneg _) hx
    rw [Int.toNat_of_nonneg hnn]
    exact abs_le_of_sq_le hx
  · have key : (4 * A * C - B ^ 2) * p.2 ^ 2 ≤ 4 * A * m := by
      rw [← h]; nlinarith [sq_nonneg (2 * A * p.1 + B * p.2)]
    have hy : p.2 ^ 2 ≤ (4 * A * m) / (4 * A * C - B ^ 2) := (Int.le_ediv_iff_mul_le hD).2 (by linarith)
    have hnn : 0 ≤ (4 * A * m) / (4 * A * C - B ^ 2) := le_trans (sq_nonneg _) hy
    rw [Int.toNat_of_nonneg hnn]
    exact abs_le_of_sq_le hy

variable (A B C)

/-- `R(m) = ∑ (2Ax + By)² − Dy²`. -/
def repR (m : ℕ) : ℤ :=
  ∑ p ∈ reps A B C m, ((2 * A * p.1 + B * p.2) ^ 2 - (4 * A * C - B ^ 2) * p.2 ^ 2)

/-- `S(m) = ∑ 2(2Ax + By)y`. -/
def repS (m : ℕ) : ℤ := ∑ p ∈ reps A B C m, 2 * (2 * A * p.1 + B * p.2) * p.2

end Box

variable {A B C : ℤ}

/-- The lattice point `x e₁ + y e₂`. -/
noncomputable def pt (A B C : ℤ) (p : ℤ × ℤ) : ℝ² := (p.1 : ℝ) • e₁ A + (p.2 : ℝ) • e₂ A B C

theorem pt_inj (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) : Function.Injective (pt A B C) := by
  intro p q h
  have hli := e_li hA hD
  rw [LinearIndependent.pair_iff] at hli
  have := hli (p.1 - q.1 : ℝ) (p.2 - q.2 : ℝ) (by
    simp only [pt] at h
    rw [sub_smul, sub_smul]
    linear_combination (norm := abel) h)
  obtain ⟨h1, h2⟩ := this
  exact Prod.ext (by exact_mod_cast sub_eq_zero.1 h1) (by exact_mod_cast sub_eq_zero.1 h2)

theorem Psq_pt (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (p : ℤ × ℤ) :
    Psq (pt A B C p) = (1 / (2 * A : ℂ)) *
      ((((2 * A * p.1 + B * p.2) ^ 2 - (4 * A * C - B ^ 2) * p.2 ^ 2 : ℤ) : ℂ) +
        I * (Real.sqrt (4 * A * C - B ^ 2) : ℂ) * ((2 * (2 * A * p.1 + B * p.2) * p.2 : ℤ) : ℂ)) := by
  have h2A : (0 : ℝ) < 2 * A := by exact_mod_cast (by omega : (0 : ℤ) < 2 * A)
  have hDR : (0 : ℝ) ≤ (4 * A * C - B ^ 2 : ℝ) := by exact_mod_cast hD.le
  have hs := Real.sq_sqrt h2A.le
  have hs0 : Real.sqrt (2 * A) ≠ 0 := (Real.sqrt_pos.2 h2A).ne'
  have hw := Real.sq_sqrt hDR
  have hsd : Real.sqrt ((4 * A * C - B ^ 2) / (2 * A)) = Real.sqrt (4 * A * C - B ^ 2) / Real.sqrt (2 * A) :=
    Real.sqrt_div' _ h2A.le
  have hiso : isoForm ![1, I] (pt A B C p) =
      (((2 * A * p.1 + B * p.2 : ℤ) : ℂ) + I * (p.2 : ℂ) * (Real.sqrt (4 * A * C - B ^ 2) : ℂ)) /
        (Real.sqrt (2 * A) : ℂ) := by
    simp only [isoForm, pt, e₁, e₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
    rw [hsd]
    have hs0C : (Real.sqrt (2 * A) : ℂ) ≠ 0 := by exact_mod_cast hs0
    have hsC : (Real.sqrt (2 * A) : ℂ) ^ 2 = 2 * A := by exact_mod_cast hs
    push_cast
    field_simp
    linear_combination (p.1 : ℂ) * hsC
  have hwC : (Real.sqrt (4 * A * C - B ^ 2) : ℂ) ^ 2 = (4 * A * C - B ^ 2 : ℂ) := by exact_mod_cast hw
  have hsC : (Real.sqrt (2 * A) : ℂ) ^ 2 = 2 * A := by exact_mod_cast hs
  have hs0C : (Real.sqrt (2 * A) : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [Psq, hiso, div_pow, hsC]
  push_cast
  field_simp
  linear_combination ((p.2 : ℂ) ^ 2 * I ^ 2) * hwC + (p.2 : ℂ) ^ 2 * (4 * A * C - B ^ 2 : ℂ) * (I_sq)

/-- **The `qᵐ` coefficient of a binary weight-3 theta series.** -/
theorem shell_sum_binL (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (m : ℕ) :
    ∑ v ∈ shell (binL hA hD) m, Psq v = (1 / (2 * A : ℂ)) *
      ((repR A B C m : ℂ) + I * (Real.sqrt (4 * A * C - B ^ 2) : ℂ) * (repS A B C m : ℂ)) := by
  have himg : shell (binL hA hD) m = (reps A B C m).image (pt A B C) := by
    ext v
    rw [mem_shell, Finset.mem_image]
    constructor
    · rintro ⟨hv, hn⟩
      obtain ⟨x, y, rfl⟩ := (mem_binL hA hD v).1 hv
      refine ⟨(x, y), (mem_reps hA hD m _).2 ?_, rfl⟩
      rw [← real_inner_self_eq_norm_sq, binL_gram hA hD] at hn
      have : ((2 * A * x * x + B * (x * y + y * x) + 2 * C * y * y : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
        rw [hn]; push_cast; ring
      have h2 := Int.cast_injective this
      simp only
      linarith
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(mem_binL hA hD _).2 ⟨q.1, q.2, rfl⟩, ?_⟩
      rw [← real_inner_self_eq_norm_sq, pt, binL_gram hA hD]
      have := (mem_reps hA hD m q).1 hq
      have : (2 * A * q.1 * q.1 + B * (q.1 * q.2 + q.2 * q.1) + 2 * C * q.2 * q.2 : ℤ) = 2 * m := by
        rw [← this]; ring
      exact_mod_cast this
  rw [himg, Finset.sum_image (fun p _ q _ h => pt_inj hA hD h)]
  simp only [Psq_pt hA hD, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, repR, repS]
  push_cast
  rfl

section Values

attribute [local instance 10000] Int.instDecidableEq

theorem vals_1 : repR 1 1 42 1 = 8 ∧ repS 1 1 42 1 = 0 ∧
    repR 2 1 21 1 = 0 ∧ repS 2 1 21 1 = 0 ∧
    repR 2 (-1) 21 1 = 0 ∧ repS 2 (-1) 21 1 = 0 ∧
    repR 3 1 14 1 = 0 ∧ repS 3 1 14 1 = 0 ∧
    repR 3 (-1) 14 1 = 0 ∧ repS 3 (-1) 14 1 = 0 ∧
    repR 4 3 11 1 = 0 ∧ repS 4 3 11 1 = 0 ∧
    repR 4 (-3) 11 1 = 0 ∧ repS 4 (-3) 11 1 = 0 ∧
    repR 6 1 7 1 = 0 ∧ repS 6 1 7 1 = 0 ∧
    repR 6 (-1) 7 1 = 0 ∧ repS 6 (-1) 7 1 = 0 ∧
    repR 6 5 8 1 = 0 ∧ repS 6 5 8 1 = 0 ∧
    repR 6 (-5) 8 1 = 0 ∧ repS 6 (-5) 8 1 = 0 := by
  decide +kernel

theorem vals_2 : repR 1 1 42 2 = 0 ∧ repS 1 1 42 2 = 0 ∧
    repR 2 1 21 2 = 32 ∧ repS 2 1 21 2 = 0 ∧
    repR 2 (-1) 21 2 = 32 ∧ repS 2 (-1) 21 2 = 0 ∧
    repR 3 1 14 2 = 0 ∧ repS 3 1 14 2 = 0 ∧
    repR 3 (-1) 14 2 = 0 ∧ repS 3 (-1) 14 2 = 0 ∧
    repR 4 3 11 2 = 0 ∧ repS 4 3 11 2 = 0 ∧
    repR 4 (-3) 11 2 = 0 ∧ repS 4 (-3) 11 2 = 0 ∧
    repR 6 1 7 2 = 0 ∧ repS 6 1 7 2 = 0 ∧
    repR 6 (-1) 7 2 = 0 ∧ repS 6 (-1) 7 2 = 0 ∧
    repR 6 5 8 2 = 0 ∧ repS 6 5 8 2 = 0 ∧
    repR 6 (-5) 8 2 = 0 ∧ repS 6 (-5) 8 2 = 0 := by
  decide +kernel

theorem vals_3 : repR 1 1 42 3 = 0 ∧ repS 1 1 42 3 = 0 ∧
    repR 2 1 21 3 = 0 ∧ repS 2 1 21 3 = 0 ∧
    repR 2 (-1) 21 3 = 0 ∧ repS 2 (-1) 21 3 = 0 ∧
    repR 3 1 14 3 = 72 ∧ repS 3 1 14 3 = 0 ∧
    repR 3 (-1) 14 3 = 72 ∧ repS 3 (-1) 14 3 = 0 ∧
    repR 4 3 11 3 = 0 ∧ repS 4 3 11 3 = 0 ∧
    repR 4 (-3) 11 3 = 0 ∧ repS 4 (-3) 11 3 = 0 ∧
    repR 6 1 7 3 = 0 ∧ repS 6 1 7 3 = 0 ∧
    repR 6 (-1) 7 3 = 0 ∧ repS 6 (-1) 7 3 = 0 ∧
    repR 6 5 8 3 = 0 ∧ repS 6 5 8 3 = 0 ∧
    repR 6 (-5) 8 3 = 0 ∧ repS 6 (-5) 8 3 = 0 := by
  decide +kernel

theorem vals_4 : repR 1 1 42 4 = 32 ∧ repS 1 1 42 4 = 0 ∧
    repR 2 1 21 4 = 0 ∧ repS 2 1 21 4 = 0 ∧
    repR 2 (-1) 21 4 = 0 ∧ repS 2 (-1) 21 4 = 0 ∧
    repR 3 1 14 4 = 0 ∧ repS 3 1 14 4 = 0 ∧
    repR 3 (-1) 14 4 = 0 ∧ repS 3 (-1) 14 4 = 0 ∧
    repR 4 3 11 4 = 128 ∧ repS 4 3 11 4 = 0 ∧
    repR 4 (-3) 11 4 = 128 ∧ repS 4 (-3) 11 4 = 0 ∧
    repR 6 1 7 4 = 0 ∧ repS 6 1 7 4 = 0 ∧
    repR 6 (-1) 7 4 = 0 ∧ repS 6 (-1) 7 4 = 0 ∧
    repR 6 5 8 4 = 0 ∧ repS 6 5 8 4 = 0 ∧
    repR 6 (-5) 8 4 = 0 ∧ repS 6 (-5) 8 4 = 0 := by
  decide +kernel

theorem vals_6 : repR 1 1 42 6 = 0 ∧ repS 1 1 42 6 = 0 ∧
    repR 2 1 21 6 = 0 ∧ repS 2 1 21 6 = 0 ∧
    repR 2 (-1) 21 6 = 0 ∧ repS 2 (-1) 21 6 = 0 ∧
    repR 3 1 14 6 = 0 ∧ repS 3 1 14 6 = 0 ∧
    repR 3 (-1) 14 6 = 0 ∧ repS 3 (-1) 14 6 = 0 ∧
    repR 4 3 11 6 = 0 ∧ repS 4 3 11 6 = 0 ∧
    repR 4 (-3) 11 6 = 0 ∧ repS 4 (-3) 11 6 = 0 ∧
    repR 6 1 7 6 = 288 ∧ repS 6 1 7 6 = 0 ∧
    repR 6 (-1) 7 6 = 288 ∧ repS 6 (-1) 7 6 = 0 ∧
    repR 6 5 8 6 = 288 ∧ repS 6 5 8 6 = 0 ∧
    repR 6 (-5) 8 6 = 288 ∧ repS 6 (-5) 8 6 = 0 := by
  decide +kernel

theorem vals_7 : repR 1 1 42 7 = 0 ∧ repS 1 1 42 7 = 0 ∧
    repR 2 1 21 7 = 0 ∧ repS 2 1 21 7 = 0 ∧
    repR 2 (-1) 21 7 = 0 ∧ repS 2 (-1) 21 7 = 0 ∧
    repR 3 1 14 7 = 0 ∧ repS 3 1 14 7 = 0 ∧
    repR 3 (-1) 14 7 = 0 ∧ repS 3 (-1) 14 7 = 0 ∧
    repR 4 3 11 7 = 0 ∧ repS 4 3 11 7 = 0 ∧
    repR 4 (-3) 11 7 = 0 ∧ repS 4 (-3) 11 7 = 0 ∧
    repR 6 1 7 7 = (-332) ∧ repS 6 1 7 7 = 4 ∧
    repR 6 (-1) 7 7 = (-332) ∧ repS 6 (-1) 7 7 = (-4) ∧
    repR 6 5 8 7 = 0 ∧ repS 6 5 8 7 = 0 ∧
    repR 6 (-5) 8 7 = 0 ∧ repS 6 (-5) 8 7 = 0 := by
  decide +kernel

theorem vals_8 : repR 1 1 42 8 = 0 ∧ repS 1 1 42 8 = 0 ∧
    repR 2 1 21 8 = 128 ∧ repS 2 1 21 8 = 0 ∧
    repR 2 (-1) 21 8 = 128 ∧ repS 2 (-1) 21 8 = 0 ∧
    repR 3 1 14 8 = 0 ∧ repS 3 1 14 8 = 0 ∧
    repR 3 (-1) 14 8 = 0 ∧ repS 3 (-1) 14 8 = 0 ∧
    repR 4 3 11 8 = 0 ∧ repS 4 3 11 8 = 0 ∧
    repR 4 (-3) 11 8 = 0 ∧ repS 4 (-3) 11 8 = 0 ∧
    repR 6 1 7 8 = 0 ∧ repS 6 1 7 8 = 0 ∧
    repR 6 (-1) 7 8 = 0 ∧ repS 6 (-1) 7 8 = 0 ∧
    repR 6 5 8 8 = (-284) ∧ repS 6 5 8 8 = 20 ∧
    repR 6 (-5) 8 8 = (-284) ∧ repS 6 (-5) 8 8 = (-20) := by
  decide +kernel

theorem vals_9 : repR 1 1 42 9 = 72 ∧ repS 1 1 42 9 = 0 ∧
    repR 2 1 21 9 = 0 ∧ repS 2 1 21 9 = 0 ∧
    repR 2 (-1) 21 9 = 0 ∧ repS 2 (-1) 21 9 = 0 ∧
    repR 3 1 14 9 = 0 ∧ repS 3 1 14 9 = 0 ∧
    repR 3 (-1) 14 9 = 0 ∧ repS 3 (-1) 14 9 = 0 ∧
    repR 4 3 11 9 = 0 ∧ repS 4 3 11 9 = 0 ∧
    repR 4 (-3) 11 9 = 0 ∧ repS 4 (-3) 11 9 = 0 ∧
    repR 6 1 7 9 = 0 ∧ repS 6 1 7 9 = 0 ∧
    repR 6 (-1) 7 9 = 0 ∧ repS 6 (-1) 7 9 = 0 ∧
    repR 6 5 8 9 = (-236) ∧ repS 6 5 8 9 = (-28) ∧
    repR 6 (-5) 8 9 = (-236) ∧ repS 6 (-5) 8 9 = 28 := by
  decide +kernel

theorem vals_11 : repR 1 1 42 11 = 0 ∧ repS 1 1 42 11 = 0 ∧
    repR 2 1 21 11 = 0 ∧ repS 2 1 21 11 = 0 ∧
    repR 2 (-1) 21 11 = 0 ∧ repS 2 (-1) 21 11 = 0 ∧
    repR 3 1 14 11 = 0 ∧ repS 3 1 14 11 = 0 ∧
    repR 3 (-1) 14 11 = 0 ∧ repS 3 (-1) 14 11 = 0 ∧
    repR 4 3 11 11 = (-316) ∧ repS 4 3 11 11 = 12 ∧
    repR 4 (-3) 11 11 = (-316) ∧ repS 4 (-3) 11 11 = (-12) ∧
    repR 6 1 7 11 = 0 ∧ repS 6 1 7 11 = 0 ∧
    repR 6 (-1) 7 11 = 0 ∧ repS 6 (-1) 7 11 = 0 ∧
    repR 6 5 8 11 = 0 ∧ repS 6 5 8 11 = 0 ∧
    repR 6 (-5) 8 11 = 0 ∧ repS 6 (-5) 8 11 = 0 := by
  decide +kernel

theorem vals_14 : repR 1 1 42 14 = 0 ∧ repS 1 1 42 14 = 0 ∧
    repR 2 1 21 14 = 0 ∧ repS 2 1 21 14 = 0 ∧
    repR 2 (-1) 21 14 = 0 ∧ repS 2 (-1) 21 14 = 0 ∧
    repR 3 1 14 14 = (-332) ∧ repS 3 1 14 14 = 4 ∧
    repR 3 (-1) 14 14 = (-332) ∧ repS 3 (-1) 14 14 = (-4) ∧
    repR 4 3 11 14 = 0 ∧ repS 4 3 11 14 = 0 ∧
    repR 4 (-3) 11 14 = 0 ∧ repS 4 (-3) 11 14 = 0 ∧
    repR 6 1 7 14 = 4 ∧ repS 6 1 7 14 = 52 ∧
    repR 6 (-1) 7 14 = 4 ∧ repS 6 (-1) 7 14 = (-52) ∧
    repR 6 5 8 14 = 0 ∧ repS 6 5 8 14 = 0 ∧
    repR 6 (-5) 8 14 = 0 ∧ repS 6 (-5) 8 14 = 0 := by
  decide +kernel

theorem vals_21 : repR 1 1 42 21 = 0 ∧ repS 1 1 42 21 = 0 ∧
    repR 2 1 21 21 = (-332) ∧ repS 2 1 21 21 = 4 ∧
    repR 2 (-1) 21 21 = (-332) ∧ repS 2 (-1) 21 21 = (-4) ∧
    repR 3 1 14 21 = 0 ∧ repS 3 1 14 21 = 0 ∧
    repR 3 (-1) 14 21 = 0 ∧ repS 3 (-1) 14 21 = 0 ∧
    repR 4 3 11 21 = 4 ∧ repS 4 3 11 21 = (-52) ∧
    repR 4 (-3) 11 21 = 4 ∧ repS 4 (-3) 11 21 = 52 ∧
    repR 6 1 7 21 = 0 ∧ repS 6 1 7 21 = 0 ∧
    repR 6 (-1) 7 21 = 0 ∧ repS 6 (-1) 7 21 = 0 ∧
    repR 6 5 8 21 = 0 ∧ repS 6 5 8 21 = 0 ∧
    repR 6 (-5) 8 21 = 0 ∧ repS 6 (-5) 8 21 = 0 := by
  decide +kernel

end Values

/-- **The linear algebra**: the eleven coefficient equations force every weight to vanish. -/
theorem solve11 (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 w : ℂ) (hJ : (I * w) ^ 2 = -167)
    (E1 : g0 * ((1 / (2 * 1 : ℂ)) * ((8 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) = 0)
    (E2 : g0 * ((1 / (2 * 1 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((32 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((32 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) = 0)
    (E3 : g0 * ((1 / (2 * 1 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((72 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((72 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) = 0)
    (E4 : g0 * ((1 / (2 * 1 : ℂ)) * ((32 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((128 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((128 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) = 0)
    (E6 : g0 * ((1 / (2 * 1 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((288 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((288 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((288 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((288 : ℂ) + I * w * (0 : ℂ))) = 0)
    (E7 : g0 * ((1 / (2 * 1 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((-332 : ℂ) + I * w * (4 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((-332 : ℂ) + I * w * (-4 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) = 0)
    (E8 : g0 * ((1 / (2 * 1 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((128 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((128 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((-284 : ℂ) + I * w * (20 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((-284 : ℂ) + I * w * (-20 : ℂ))) = 0)
    (E9 : g0 * ((1 / (2 * 1 : ℂ)) * ((72 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((-236 : ℂ) + I * w * (-28 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((-236 : ℂ) + I * w * (28 : ℂ))) = 0)
    (E11 : g0 * ((1 / (2 * 1 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((-316 : ℂ) + I * w * (12 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((-316 : ℂ) + I * w * (-12 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) = 0)
    (E14 : g0 * ((1 / (2 * 1 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((-332 : ℂ) + I * w * (4 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((-332 : ℂ) + I * w * (-4 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((4 : ℂ) + I * w * (52 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((4 : ℂ) + I * w * (-52 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) = 0)
    (E21 : g0 * ((1 / (2 * 1 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g1 * ((1 / (2 * 2 : ℂ)) * ((-332 : ℂ) + I * w * (4 : ℂ))) + g2 * ((1 / (2 * 2 : ℂ)) * ((-332 : ℂ) + I * w * (-4 : ℂ))) + g3 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g4 * ((1 / (2 * 3 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g5 * ((1 / (2 * 4 : ℂ)) * ((4 : ℂ) + I * w * (-52 : ℂ))) + g6 * ((1 / (2 * 4 : ℂ)) * ((4 : ℂ) + I * w * (52 : ℂ))) + g7 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g8 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g9 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) + g10 * ((1 / (2 * 6 : ℂ)) * ((0 : ℂ) + I * w * (0 : ℂ))) = 0)
    : g0 = 0 ∧ g1 = 0 ∧ g2 = 0 ∧ g3 = 0 ∧ g4 = 0 ∧ g5 = 0 ∧ g6 = 0 ∧ g7 = 0 ∧ g8 = 0 ∧ g9 = 0 ∧ g10 = 0 := by
  have h0 : g0 = 0 := by
    linear_combination ((1/4 : ℂ) + (0 : ℂ) * (I * w)) * E1 + 0 * hJ
  have h1 : g1 = 0 := by
    linear_combination ((0 : ℂ) + (64/501 : ℂ) * (I * w)) * E1 + ((1/16 : ℂ) + (-83/2672 : ℂ) * (I * w)) * E2 + ((0 : ℂ) + (-16/501 : ℂ) * (I * w)) * E4 + ((0 : ℂ) + (-13/1002 : ℂ) * (I * w)) * E11 + ((0 : ℂ) + (-1/334 : ℂ) * (I * w)) * E21 + (-((-1/334 : ℂ) * g1 + (1/334 : ℂ) * g2)) * hJ
  have h2 : g2 = 0 := by
    linear_combination ((0 : ℂ) + (-64/501 : ℂ) * (I * w)) * E1 + ((1/16 : ℂ) + (83/2672 : ℂ) * (I * w)) * E2 + ((0 : ℂ) + (16/501 : ℂ) * (I * w)) * E4 + ((0 : ℂ) + (13/1002 : ℂ) * (I * w)) * E11 + ((0 : ℂ) + (1/334 : ℂ) * (I * w)) * E21 + (-((1/334 : ℂ) * g1 + (-1/334 : ℂ) * g2)) * hJ
  have h3 : g3 = 0 := by
    linear_combination ((0 : ℂ) + (-2025/7348 : ℂ) * (I * w)) * E1 + ((0 : ℂ) + (-315/1837 : ℂ) * (I * w)) * E2 + ((1/24 : ℂ) + (-83/4008 : ℂ) * (I * w)) * E3 + ((0 : ℂ) + (45/668 : ℂ) * (I * w)) * E6 + ((0 : ℂ) + (39/668 : ℂ) * (I * w)) * E7 + ((0 : ℂ) + (315/7348 : ℂ) * (I * w)) * E8 + ((0 : ℂ) + (225/7348 : ℂ) * (I * w)) * E9 + ((0 : ℂ) + (-3/668 : ℂ) * (I * w)) * E14 + (-((-1/334 : ℂ) * g3 + (1/334 : ℂ) * g4)) * hJ
  have h4 : g4 = 0 := by
    linear_combination ((0 : ℂ) + (2025/7348 : ℂ) * (I * w)) * E1 + ((0 : ℂ) + (315/1837 : ℂ) * (I * w)) * E2 + ((1/24 : ℂ) + (83/4008 : ℂ) * (I * w)) * E3 + ((0 : ℂ) + (-45/668 : ℂ) * (I * w)) * E6 + ((0 : ℂ) + (-39/668 : ℂ) * (I * w)) * E7 + ((0 : ℂ) + (-315/7348 : ℂ) * (I * w)) * E8 + ((0 : ℂ) + (-225/7348 : ℂ) * (I * w)) * E9 + ((0 : ℂ) + (3/668 : ℂ) * (I * w)) * E14 + (-((1/334 : ℂ) * g3 + (-1/334 : ℂ) * g4)) * hJ
  have h5 : g5 = 0 := by
    linear_combination ((-1/8 : ℂ) + (79/4008 : ℂ) * (I * w)) * E1 + ((1/32 : ℂ) + (-79/16032 : ℂ) * (I * w)) * E4 + ((0 : ℂ) + (-1/501 : ℂ) * (I * w)) * E11 + (-((-1/334 : ℂ) * g5 + (1/334 : ℂ) * g6)) * hJ
  have h6 : g6 = 0 := by
    linear_combination ((-1/8 : ℂ) + (-79/4008 : ℂ) * (I * w)) * E1 + ((1/32 : ℂ) + (79/16032 : ℂ) * (I * w)) * E4 + ((0 : ℂ) + (1/501 : ℂ) * (I * w)) * E11 + (-((1/334 : ℂ) * g5 + (-1/334 : ℂ) * g6)) * hJ
  have h7 : g7 = 0 := by
    linear_combination ((-15/176 : ℂ) + (1245/29392 : ℂ) * (I * w)) * E1 + ((-7/132 : ℂ) + (581/22044 : ℂ) * (I * w)) * E2 + ((1/48 : ℂ) + (-83/8016 : ℂ) * (I * w)) * E6 + ((0 : ℂ) + (-3/334 : ℂ) * (I * w)) * E7 + ((7/528 : ℂ) + (-581/88176 : ℂ) * (I * w)) * E8 + ((5/528 : ℂ) + (-415/88176 : ℂ) * (I * w)) * E9 + (-((-1/334 : ℂ) * g7 + (1/334 : ℂ) * g8)) * hJ
  have h8 : g8 = 0 := by
    linear_combination ((-15/176 : ℂ) + (-1245/29392 : ℂ) * (I * w)) * E1 + ((-7/132 : ℂ) + (-581/22044 : ℂ) * (I * w)) * E2 + ((1/48 : ℂ) + (83/8016 : ℂ) * (I * w)) * E6 + ((0 : ℂ) + (3/334 : ℂ) * (I * w)) * E7 + ((7/528 : ℂ) + (581/88176 : ℂ) * (I * w)) * E8 + ((5/528 : ℂ) + (415/88176 : ℂ) * (I * w)) * E9 + (-((1/334 : ℂ) * g7 + (-1/334 : ℂ) * g8)) * hJ
  have h9 : g9 = 0 := by
    linear_combination ((15/176 : ℂ) + (-213/29392 : ℂ) * (I * w)) * E1 + ((7/132 : ℂ) + (59/22044 : ℂ) * (I * w)) * E2 + ((-7/528 : ℂ) + (-59/88176 : ℂ) * (I * w)) * E8 + ((-5/528 : ℂ) + (71/88176 : ℂ) * (I * w)) * E9 + (-((-1/334 : ℂ) * g9 + (1/334 : ℂ) * g10)) * hJ
  have h10 : g10 = 0 := by
    linear_combination ((15/176 : ℂ) + (213/29392 : ℂ) * (I * w)) * E1 + ((7/132 : ℂ) + (-59/22044 : ℂ) * (I * w)) * E2 + ((-7/528 : ℂ) + (59/88176 : ℂ) * (I * w)) * E8 + ((-5/528 : ℂ) + (-71/88176 : ℂ) * (I * w)) * E9 + (-((1/334 : ℂ) * g9 + (-1/334 : ℂ) * g10)) * hJ
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The eleven reduced forms of discriminant `−167`, indexed. -/
def F167 : Fin 11 → ℤ × ℤ × ℤ :=
  ![(1, 1, 42), (2, 1, 21), (2, -1, 21), (3, 1, 14), (3, -1, 14), (4, 3, 11), (4, -3, 11), (6, 1, 7), (6, -1, 7),
    (6, 5, 8), (6, -5, 8)]

theorem F167_A (i : Fin 11) : 0 < (F167 i).1 := by fin_cases i <;> decide

theorem F167_D (i : Fin 11) : 4 * (F167 i).1 * (F167 i).2.2 - (F167 i).2.1 ^ 2 = 167 := by fin_cases i <;> decide

theorem F167_D' (i : Fin 11) : 0 < 4 * (F167 i).1 * (F167 i).2.2 - (F167 i).2.1 ^ 2 := by rw [F167_D]; norm_num

/-- The eleven weight-3 theta series `Θ_{f,(v₁+iv₂)²}` of discriminant `−167`, as functions on `ℍ`. -/
noncomputable def theta167 (i : Fin 11) : ℍ → ℂ := fun τ => wSeries (binL (F167_A i) (F167_D' i)) Psq τ

theorem sum11 (f : Fin 11 → ℂ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero]
  ring_nf
  rfl

/-- **Independence**: the eleven weight-3 theta series of discriminant `−167` are linearly independent over `ℂ`. -/
theorem independent_167 : LinearIndependent ℂ theta167 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set w : ℝ := Real.sqrt 167 with hwdef
  have hJ : (I * (w : ℂ)) ^ 2 = -167 := by
    rw [mul_pow, I_sq, ← ofReal_pow, hwdef, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hE : ∀ i, EvenNormSq (binL (F167_A i) (F167_D' i)) := fun i v hv => by
    obtain ⟨k, hk⟩ := binL_even (F167_A i) (F167_D' i) ⟨v, hv⟩
    have hk0 : 0 ≤ k := by
      have h1 : (0 : ℝ) ≤ 2 * k := by rw [← hk]; positivity
      have : (0 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    exact ⟨k.toNat, by rw [hk]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk0).symm⟩
  set a : Fin 11 → ℕ → ℂ := fun i m => ∑ v ∈ shell (binL (F167_A i) (F167_D' i)) m, Psq v with ha
  set b : ℕ → ℂ := fun m => ∑ i, g i * a i m with hbdef
  have hPsq0 : Psq 0 = 0 := by simp [Psq, isoForm]
  have hb0 : b 0 = 0 := by
    simp only [hbdef, ha, shell_zero, Finset.sum_singleton, hPsq0, mul_zero, Finset.sum_const_zero]
  set r : ℝ := Real.exp (-(2 * Real.pi)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
  have hqI : Function.Periodic.qParam 1 ((⟨I, by simp⟩ : ℍ) : ℂ) = (r : ℂ) := by
    rw [Function.Periodic.qParam, hr, ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  -- Summability of `∑ |bₘ| rᵐ`.
  have hsumi : ∀ i, Summable fun m => (∑ v ∈ shell (binL (F167_A i) (F167_D' i)) m, ‖Psq v‖) * r ^ m := by
    intro i
    have h := (hasSum_wSeries (binL (F167_A i) (F167_D' i)) (c := fun v => ((‖Psq v‖ : ℝ) : ℂ)) (K := 1) (hE i)
      (fun v => by rw [Complex.norm_real, Real.norm_eq_abs, abs_norm]; exact Psq_le v) ⟨I, by simp⟩).summable.norm
    refine h.congr fun m => ?_
    rw [hqI, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, ← ofReal_sum, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  have hsum : Summable fun m => ‖b m‖ * r ^ m := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (summable_sum (s := Finset.univ) fun i _ => (hsumi i).mul_left ‖g i‖)
    simp only [hbdef, ha]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)) (norm_nonneg _)
  -- Vanishing on the punctured disc.
  have hz : ∀ q : ℂ, q ≠ 0 → ‖q‖ < r → HasSum (fun m => b m * q ^ m) 0 := by
    intro q hq hqr
    have hlog : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq) (hqr.trans hr1)
    have him : 0 < (Function.Periodic.invQParam 1 q).im := by
      rw [Function.Periodic.im_invQParam]
      have : 0 < 2 * Real.pi := by positivity
      have : -(1 : ℝ) / (2 * Real.pi) < 0 := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
      nlinarith
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq
    have hs := hasSum_sum (s := Finset.univ) fun i _ =>
      (hasSum_wSeries (binL (F167_A i) (F167_D' i)) (c := Psq) (K := 1) (hE i) Psq_le τ).mul_left (g i)
    have h0 : ∑ i, g i * wSeries (binL (F167_A i) (F167_D' i)) Psq τ = 0 := by
      have := congrFun hg τ
      simpa [theta167, Finset.sum_apply] using this
    rw [h0] at hs
    refine hs.congr_fun fun m => ?_
    simp only [hbdef, ha, hqτ, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by
      rw [mul_assoc, Finset.sum_mul]
  have hb := coeffs_zero b hb0 r hr0 hsum hz
  -- The coefficients.
  have hcoef : ∀ i m, a i m = (1 / (2 * ((F167 i).1 : ℂ))) *
      ((repR (F167 i).1 (F167 i).2.1 (F167 i).2.2 m : ℂ) + I * (w : ℂ) * (repS (F167 i).1 (F167 i).2.1 (F167 i).2.2 m : ℂ)) := by
    intro i m
    simp only [ha]
    rw [shell_sum_binL]
    have : ((4 * (F167 i).1 * (F167 i).2.2 - (F167 i).2.1 ^ 2 : ℤ) : ℝ) = 167 := by exact_mod_cast F167_D i
    push_cast at this
    rw [this]
  have E1 := hb 1
  simp only [hbdef, sum11, hcoef] at E1
  simp only [F167, Matrix.cons_val] at E1
  simp only [vals_1] at E1
  push_cast at E1
  have E2 := hb 2
  simp only [hbdef, sum11, hcoef] at E2
  simp only [F167, Matrix.cons_val] at E2
  simp only [vals_2] at E2
  push_cast at E2
  have E3 := hb 3
  simp only [hbdef, sum11, hcoef] at E3
  simp only [F167, Matrix.cons_val] at E3
  simp only [vals_3] at E3
  push_cast at E3
  have E4 := hb 4
  simp only [hbdef, sum11, hcoef] at E4
  simp only [F167, Matrix.cons_val] at E4
  simp only [vals_4] at E4
  push_cast at E4
  have E6 := hb 6
  simp only [hbdef, sum11, hcoef] at E6
  simp only [F167, Matrix.cons_val] at E6
  simp only [vals_6] at E6
  push_cast at E6
  have E7 := hb 7
  simp only [hbdef, sum11, hcoef] at E7
  simp only [F167, Matrix.cons_val] at E7
  simp only [vals_7] at E7
  push_cast at E7
  have E8 := hb 8
  simp only [hbdef, sum11, hcoef] at E8
  simp only [F167, Matrix.cons_val] at E8
  simp only [vals_8] at E8
  push_cast at E8
  have E9 := hb 9
  simp only [hbdef, sum11, hcoef] at E9
  simp only [F167, Matrix.cons_val] at E9
  simp only [vals_9] at E9
  push_cast at E9
  have E11 := hb 11
  simp only [hbdef, sum11, hcoef] at E11
  simp only [F167, Matrix.cons_val] at E11
  simp only [vals_11] at E11
  push_cast at E11
  have E14 := hb 14
  simp only [hbdef, sum11, hcoef] at E14
  simp only [F167, Matrix.cons_val] at E14
  simp only [vals_14] at E14
  push_cast at E14
  have E21 := hb 21
  simp only [hbdef, sum11, hcoef] at E21
  simp only [F167, Matrix.cons_val] at E21
  simp only [vals_21] at E21
  push_cast at E21
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := solve11 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8)
    (g 9) (g 10) (w : ℂ) hJ
    (by linear_combination E1)
    (by linear_combination E2)
    (by linear_combination E3)
    (by linear_combination E4)
    (by linear_combination E6)
    (by linear_combination E7)
    (by linear_combination E8)
    (by linear_combination E9)
    (by linear_combination E11)
    (by linear_combination E14)
    (by linear_combination E21)
  intro i
  fin_cases i
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10

end RH.LevelTheta
