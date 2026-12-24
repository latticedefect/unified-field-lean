import Vendor.Whole.Dec24.GravityLaw.BianchiNine.SharpWall

/-!
# Limits of rescaled mixmaster solutions are billiard paths

`IsBilliard B`: a path `B(τ) ∈ ℝ³`, `τ ≥ 0`, in the cone `Bᵢ ≥ 0`, which moves on straight lines with null velocity of the DeWitt form
where all `Bᵢ > 0`, and whose velocity is reflected by `RH.WallLattice.reflect3 (curvWall i)` where `Bᵢ = 0` and the other two are positive.

`Rescaled u w L K`: solutions `u n` of the mixmaster equations in units of length `L n`, `L n → ∞`, with velocities `w n` at most `K`.

* `Rescaled.isBilliard`: if `u n → B` pointwise and `Bᵢ ≥ 0`, then `B` is a billiard.
* `Rescaled.inside`: if `B 0` is inside the cone of the DeWitt form, `B` stays inside, so it meets one wall at a time.
* `Rescaled.speed`: then `∑ B` grows at a positive rate on every bounded interval: the billiard does not stop.

On the proof path: the reflection law is not put in; it comes out of Einstein's equations, from the constraint and `Bᵢ ≥ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open RH.WallLattice (reflect3)
open Real (exp)
open Filter Set
open scoped BigOperators Topology

/-! ## 1. Billiards -/

/-- A path in the cone `Bᵢ ≥ 0` that moves with null velocity where all `Bᵢ > 0` and is reflected where exactly one vanishes. The velocity
may be `0`, and nothing is said where two `Bᵢ` vanish; `ConeBilliard` is the path in volume time, for which both are determined. -/
structure IsBilliard (B : Fin 3 → ℝ → ℝ) : Prop where
  nonneg : ∀ τ, 0 ≤ τ → ∀ i, 0 ≤ B i τ
  lipschitz : ∃ K, ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → ∀ i, |B i t - B i s| ≤ K * |t - s|
  free : ∀ τ₀, 0 < τ₀ → (∀ i, 0 < B i τ₀) → ∃ ε > 0, ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧
    ∀ τ ∈ Icc (τ₀ - ε) (τ₀ + ε), ∀ i, B i τ = B i τ₀ + v i * (τ - τ₀)
  bounce : ∀ τ₀, 0 < τ₀ → ∀ i, B i τ₀ = 0 → (∀ j, j ≠ i → 0 < B j τ₀) → ∃ ε > 0, ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧ v i ≤ 0 ∧
    (∀ τ ∈ Icc (τ₀ - ε) τ₀, ∀ j, B j τ = B j τ₀ + v j * (τ - τ₀)) ∧
      ∀ τ ∈ Icc τ₀ (τ₀ + ε), ∀ j, B j τ = B j τ₀ + reflect3 (curvWall i) v j * (τ - τ₀)

/-! ## 2. Rescaled solutions -/

/-- Mixmaster solutions in units of length `L n`, with `β = −b` and time toward the singularity: `u'' = −L wallForce (−L u)`,
`dewitt(u') + wallPot (−L u) = 0`. -/
structure Rescaled (u w : ℕ → Fin 3 → ℝ → ℝ) (L : ℕ → ℝ) (K : ℝ) : Prop where
  d1 : ∀ n τ, 0 ≤ τ → ∀ i, HasDerivAt (u n i) (w n i τ) τ
  d2 : ∀ n τ, 0 ≤ τ → ∀ i, HasDerivAt (w n i) (-(L n * wallForce (fun k => -(L n * u n k τ)) i)) τ
  con : ∀ n τ, 0 ≤ τ → dewitt (fun i => w n i τ) + wallPot (fun k => -(L n * u n k τ)) = 0
  bd : ∀ n τ, 0 ≤ τ → ∀ i, |w n i τ| ≤ K
  Lpos : ∀ n, 0 < L n
  Ltop : Tendsto L atTop atTop
  vol : ∀ n τ, 0 ≤ τ → 1 ≤ u n 0 τ + u n 1 τ + u n 2 τ
  grow : ∀ n τ, 0 ≤ τ → 0 < w n 0 τ + w n 1 τ + w n 2 τ

theorem Rescaled.relabel {u w : ℕ → Fin 3 → ℝ → ℝ} {L : ℕ → ℝ} {K : ℝ} (h : Rescaled u w L K)
    (σ : Equiv.Perm (Fin 3)) : Rescaled (fun n i => u n (σ i)) (fun n i => w n (σ i)) L K where
  d1 n τ hτ i := h.d1 n τ hτ (σ i)
  d2 n τ hτ i := by
    rw [wallForce_relabel σ fun k => -(L n * u n k τ)]; exact h.d2 n τ hτ (σ i)
  con n τ hτ := by
    rw [dewitt_relabel σ fun i => w n i τ, wallPot_relabel σ fun k => -(L n * u n k τ)]; exact h.con n τ hτ
  bd n τ hτ i := h.bd n τ hτ (σ i)
  Lpos := h.Lpos
  Ltop := h.Ltop
  vol n τ hτ := by
    have := Equiv.sum_comp σ fun i => u n i τ
    simp only [Fin.sum_univ_three] at this
    rw [this]; exact h.vol n τ hτ
  grow n τ hτ := by
    have := Equiv.sum_comp σ fun i => w n i τ
    simp only [Fin.sum_univ_three] at this
    rw [this]; exact h.grow n τ hτ

/-- Near the first wall, away from the other two: the pointwise estimates, in the squares `x, y, z` of the scale factors. -/
theorem near_wall {x y z w0 w1 w2 K L η : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hK : 0 ≤ K) (hL : 0 < L)
    (h0 : |w0| ≤ K) (h1 : |w1| ≤ K) (h2 : |w2| ≤ K) (hyη : y ≤ η) (hzη : z ≤ η) (hη : η ≤ 1)
    (hc : (w0 + w1) * (w0 + w2) - w0 ^ 2 = 1 / 2 * (1 / 2 * (x ^ 2 + y ^ 2 + z ^ 2) - (x * y + y * z + z * x))) :
    |-(L * (1 / 2 * ((y - z) ^ 2 - x ^ 2))) + -(L * (1 / 2 * ((z - x) ^ 2 - y ^ 2)))| ≤ L * (12 + 12 * K) * η ∧
    |-(L * (1 / 2 * ((y - z) ^ 2 - x ^ 2))) + -(L * (1 / 2 * ((x - y) ^ 2 - z ^ 2)))| ≤ L * (12 + 12 * K) * η ∧
    -((12 + 12 * K) * η) ≤ (w0 + w1) * (w0 + w2) - w0 ^ 2 ∧
    |-(L * (1 / 2 * ((y - z) ^ 2 - x ^ 2))) - 2 * L * ((w0 + w1) * (w0 + w2) - w0 ^ 2)| ≤ L * (12 + 12 * K) * η ∧
    (x ≤ η → |-(L * (1 / 2 * ((y - z) ^ 2 - x ^ 2)))| ≤ L * (12 + 12 * K) * η ∧
      |(w0 + w1) * (w0 + w2) - w0 ^ 2| ≤ (12 + 12 * K) * η) := by
  have hη0 : 0 < η := hy.trans_le hyη
  -- the first scale factor is bounded, by the constraint
  have hxK : x ≤ 4 + 4 * K := by
    have b1 := abs_le.1 h0
    have b2 := abs_le.1 h1
    have b3 := abs_le.1 h2
    have m1 : (w0 + w1) * (w0 + w2) ≤ 4 * K ^ 2 := by
      have e1 : |w0 + w1| ≤ 2 * K := abs_le.2 ⟨by linarith, by linarith⟩
      have e2 : |w0 + w2| ≤ 2 * K := abs_le.2 ⟨by linarith, by linarith⟩
      have := mul_le_mul e1 e2 (abs_nonneg _) (by linarith)
      rw [← abs_mul] at this
      linarith [le_abs_self ((w0 + w1) * (w0 + w2))]
    by_contra hcon
    push Not at hcon
    have hxy : x * y ≤ x * 1 := mul_le_mul_of_nonneg_left (hyη.trans hη) hx.le
    have hxz : x * z ≤ x * 1 := mul_le_mul_of_nonneg_left (hzη.trans hη) hx.le
    have h5 : x * (4 + 4 * K) < x * x := mul_lt_mul_of_pos_left hcon hx
    have h6 : 4 * K * (4 + 4 * K) ≤ 4 * K * x := mul_le_mul_of_nonneg_left hcon.le (by linarith)
    linarith [sq_nonneg w0, sq_nonneg (y - z)]
  have hxη : x * η ≤ (4 + 4 * K) * η := mul_le_mul_of_nonneg_right hxK hη0.le
  have hxy : 0 ≤ x * y ∧ x * y ≤ (4 + 4 * K) * η :=
    ⟨by positivity, (mul_le_mul_of_nonneg_left hyη hx.le).trans hxη⟩
  have hxz : 0 ≤ z * x ∧ z * x ≤ (4 + 4 * K) * η :=
    ⟨by positivity, by rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hzη hx.le).trans hxη⟩
  have hyz : 0 ≤ y * z ∧ y * z ≤ η := ⟨by positivity, by nlinarith⟩
  have hyy : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ η := ⟨by positivity, by nlinarith⟩
  have hzz : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ η := ⟨by positivity, by nlinarith⟩
  have hKη : 0 ≤ K * η := by positivity
  have scale : ∀ {r : ℝ}, |r| ≤ (12 + 12 * K) * η → |L * r| ≤ L * (12 + 12 * K) * η := fun {r} hr => by
    rw [abs_mul, abs_of_pos hL, mul_assoc]; exact mul_le_mul_of_nonneg_left hr hL.le
  refine ⟨?_, ?_, ?_, ?_, fun hxη' => ⟨?_, ?_⟩⟩
  · rw [show -(L * (1 / 2 * ((y - z) ^ 2 - x ^ 2))) + -(L * (1 / 2 * ((z - x) ^ 2 - y ^ 2))) =
      L * (-z ^ 2 + y * z + z * x) by ring]
    exact scale (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [show -(L * (1 / 2 * ((y - z) ^ 2 - x ^ 2))) + -(L * (1 / 2 * ((x - y) ^ 2 - z ^ 2))) =
      L * (-y ^ 2 + y * z + x * y) by ring]
    exact scale (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [hc]; linarith [sq_nonneg x, sq_nonneg (y - z)]
  · rw [hc, show -(L * (1 / 2 * ((y - z) ^ 2 - x ^ 2))) -
      2 * L * (1 / 2 * (1 / 2 * (x ^ 2 + y ^ 2 + z ^ 2) - (x * y + y * z + z * x))) =
        L * (-y ^ 2 - z ^ 2 + 2 * (y * z) + x * y + z * x) by ring]
    exact scale (abs_le.2 ⟨by linarith, by linarith⟩)
  · have hxx : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ η := ⟨by positivity, by nlinarith⟩
    rw [show -(L * (1 / 2 * ((y - z) ^ 2 - x ^ 2))) = L * (1 / 2 * x ^ 2 - 1 / 2 * y ^ 2 - 1 / 2 * z ^ 2 + y * z) by ring]
    exact scale (abs_le.2 ⟨by linarith, by linarith⟩)
  · have hxx : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ η := ⟨by positivity, by nlinarith⟩
    rw [hc]
    exact abs_le.2 ⟨by linarith, by linarith⟩

section

variable {u w : ℕ → Fin 3 → ℝ → ℝ} {L : ℕ → ℝ} {K : ℝ} (h : Rescaled u w L K)

include h

theorem Rescaled.K_nonneg : 0 ≤ K := (abs_nonneg _).trans (h.bd 0 0 le_rfl 0)

/-- The error of the free motion at distance `m` from a wall. -/
theorem Rescaled.err_tendsto {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n => L n * (12 + 12 * K) * exp (-(2 * m * L n)) + (12 + 12 * K) * exp (-(2 * m * L n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x * exp (-(2 * m * x))) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := (this.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * m))).const_mul (1 / (2 * m))
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, id, pow_one]
    field_simp
  have h2 : Tendsto (fun x : ℝ => exp (-(2 * m * x))) atTop (𝓝 0) := tendsto_exp_neg_mul (by positivity)
  have h3 := ((h1.comp h.Ltop).const_mul (12 + 12 * K)).add ((h2.comp h.Ltop).const_mul (12 + 12 * K))
  rw [mul_zero, add_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp]
  ring

theorem Rescaled.con' (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - w n 0 τ ^ 2 = 1 / 2 * wallPot fun k => -(L n * u n k τ) := by
  have := h.con n τ hτ
  rw [dewitt_eq] at this
  linarith

theorem Rescaled.lip (n : ℕ) (i : Fin 3) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |u n i t - u n i s| ≤ K * |t - s| :=
  mvt_bound (α := 0) (β := max s t) (fun x hx => h.d1 n x hx.1 i) (fun x hx => h.bd n x hx.1 i) ⟨hs, le_max_left _ _⟩
    ⟨ht, le_max_right _ _⟩

variable {B : Fin 3 → ℝ → ℝ} (hB : ∀ i, ∀ τ, 0 ≤ τ → Tendsto (fun n => u n i τ) atTop (𝓝 (B i τ)))

include hB

theorem Rescaled.lipB {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i : Fin 3) : |B i t - B i s| ≤ K * |t - s| :=
  le_of_tendsto ((hB i t ht).sub (hB i s hs)).abs (Eventually.of_forall fun n => h.lip n i hs ht)

/-- If `B i ≥ 2 m` at a time of a short interval, `u n i ≥ m` on all of it, for large `n`. -/
theorem Rescaled.eventually_ge {α β m : ℝ} (hα : 0 ≤ α) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc α β) (hKm : K * (β - α) ≤ m / 2)
    (hm : 0 < m) {i : Fin 3} (hi : 2 * m ≤ B i τ₀) : ∀ᶠ n in atTop, ∀ τ ∈ Icc α β, m ≤ u n i τ := by
  have hτ0 : 0 ≤ τ₀ := hα.trans hτ₀.1
  filter_upwards [(hB i τ₀ hτ0).eventually_const_lt (show 3 / 2 * m < B i τ₀ by linarith)] with n hn τ hτ
  have h1 := h.lip n i hτ0 (hα.trans hτ.1)
  have h2 : |τ - τ₀| ≤ β - α := abs_le.2 ⟨by linarith [hτ.1, hτ₀.2], by linarith [hτ.2, hτ₀.1]⟩
  have h3 := mul_le_mul_of_nonneg_left h2 h.K_nonneg
  linarith [(abs_le.1 h1).1]

/-- **One wall**: on an interval where `u₁, u₂ ≥ m`, there are `P, Q` with `P Q ≥ 0`: `B₀ + B₁` and `B₀ + B₂` are affine with these slopes,
the velocities converge, and `B₀` obeys the sharp-wall equation. -/
theorem Rescaled.one_wall {α β m : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hm : 0 < m)
    (h1 : ∀ᶠ n in atTop, ∀ τ ∈ Icc α β, m ≤ u n 1 τ) (h2 : ∀ᶠ n in atTop, ∀ τ ∈ Icc α β, m ≤ u n 2 τ) :
    ∃ P Q : ℝ, 0 ≤ P * Q ∧ (∀ τ ∈ Icc α β, B 0 τ + B 1 τ = B 0 α + B 1 α + P * (τ - α)) ∧
      (∀ τ ∈ Icc α β, B 0 τ + B 2 τ = B 0 α + B 2 α + Q * (τ - α)) ∧
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ τ ∈ Icc α β,
        |w n 0 τ + w n 1 τ - P| ≤ δ n ∧ |w n 0 τ + w n 2 τ - Q| ≤ δ n ∧
        |(w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - (√(P * Q)) ^ 2| ≤ δ n ∧
        -δ n ≤ (w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - w n 0 τ ^ 2 ∧
        |-(L n * wallForce (fun k => -(L n * u n k τ)) 0) -
          2 * L n * ((w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - w n 0 τ ^ 2)| ≤ δ n ∧
        (m ≤ u n 0 τ → |-(L n * wallForce (fun k => -(L n * u n k τ)) 0)| ≤ δ n ∧
          |(w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - w n 0 τ ^ 2| ≤ δ n) := by
  have hK := h.K_nonneg
  have hin : ∀ τ ∈ Icc α β, 0 ≤ τ := fun τ hτ => hα.trans hτ.1
  set ρ := fun n => L n * (12 + 12 * K) * exp (-(2 * m * L n)) + (12 + 12 * K) * exp (-(2 * m * L n)) with hρ
  have hρ0 : Tendsto ρ atTop (𝓝 0) := h.err_tendsto hm
  have hnear : ∀ᶠ n in atTop, ∀ τ ∈ Icc α β,
      |-(L n * wallForce (fun k => -(L n * u n k τ)) 0) + -(L n * wallForce (fun k => -(L n * u n k τ)) 1)| ≤ ρ n ∧
      |-(L n * wallForce (fun k => -(L n * u n k τ)) 0) + -(L n * wallForce (fun k => -(L n * u n k τ)) 2)| ≤ ρ n ∧
      -ρ n ≤ (w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - w n 0 τ ^ 2 ∧
      |-(L n * wallForce (fun k => -(L n * u n k τ)) 0) -
        2 * L n * ((w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - w n 0 τ ^ 2)| ≤ ρ n ∧
      (m ≤ u n 0 τ → |-(L n * wallForce (fun k => -(L n * u n k τ)) 0)| ≤ ρ n ∧
        |(w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - w n 0 τ ^ 2| ≤ ρ n) := by
    filter_upwards [h1, h2] with n hn1 hn2 τ hτ
    have hLn := h.Lpos n
    have small : ∀ i, m ≤ u n i τ → exp (2 * -(L n * u n i τ)) ≤ exp (-(2 * m * L n)) := fun i hi =>
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left hi hLn.le; linarith)
    have hη : exp (-(2 * m * L n)) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 < 2 * m * L n := by positivity
                                                                    linarith)
    have hτ0 := hin τ hτ
    have hc := h.con' n hτ0
    rw [wallPot_eq] at hc
    obtain ⟨g1, g2, g3, g4, g5⟩ := near_wall (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) hK hLn (h.bd n τ hτ0 0)
      (h.bd n τ hτ0 1) (h.bd n τ hτ0 2) (small 1 (hn1 τ hτ)) (small 2 (hn2 τ hτ)) hη hc
    have pa : 0 ≤ (12 + 12 * K) * exp (-(2 * m * L n)) := by positivity
    have pb : 0 ≤ L n * (12 + 12 * K) * exp (-(2 * m * L n)) := by positivity
    rw [wallForce_zero, wallForce_one, wallForce_two]
    refine ⟨g1.trans (by simp only [hρ]; linarith), g2.trans (by simp only [hρ]; linarith),
      le_trans (by simp only [hρ]; linarith) g3, g4.trans (by simp only [hρ]; linarith), fun h0 => ?_⟩
    obtain ⟨g6, g7⟩ := g5 (small 0 h0)
    exact ⟨g6.trans (by simp only [hρ]; linarith), g7.trans (by simp only [hρ]; linarith)⟩
  -- the two sums
  obtain ⟨P, hP1, δP, hδP, hP2⟩ := affine_limit (f := fun n τ => u n 0 τ + u n 1 τ) (g := fun n τ => w n 0 τ + w n 1 τ)
    (F := fun τ => B 0 τ + B 1 τ) hαβ (fun n τ hτ => (h.d1 n τ (hin τ hτ) 0).fun_add (h.d1 n τ (hin τ hτ) 1))
    (fun n τ hτ => (h.d2 n τ (hin τ hτ) 0).fun_add (h.d2 n τ (hin τ hτ) 1)) hρ0
    (hnear.mono fun n hn τ hτ => (hn τ hτ).1) fun τ hτ => (hB 0 τ (hin τ hτ)).add (hB 1 τ (hin τ hτ))
  obtain ⟨Q, hQ1, δQ, hδQ, hQ2⟩ := affine_limit (f := fun n τ => u n 0 τ + u n 2 τ) (g := fun n τ => w n 0 τ + w n 2 τ)
    (F := fun τ => B 0 τ + B 2 τ) hαβ (fun n τ hτ => (h.d1 n τ (hin τ hτ) 0).fun_add (h.d1 n τ (hin τ hτ) 2))
    (fun n τ hτ => (h.d2 n τ (hin τ hτ) 0).fun_add (h.d2 n τ (hin τ hτ) 2)) hρ0
    (hnear.mono fun n hn τ hτ => (hn τ hτ).2.1) fun τ hτ => (hB 0 τ (hin τ hτ)).add (hB 2 τ (hin τ hτ))
  -- the product of the two sums
  set δ' := fun n => δP n * (2 * K) + |P| * δQ n with hδ'
  have hδ'0 : Tendsto δ' atTop (𝓝 0) := by
    simpa using (hδP.mul_const (2 * K)).add (hδQ.const_mul |P|)
  have hprod : ∀ᶠ n in atTop, ∀ τ ∈ Icc α β,
      |(w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - P * Q| ≤ δ' n := by
    filter_upwards [hP2, hQ2] with n a1 a2 τ hτ
    have b1 := a1 τ hτ
    have b2 := a2 τ hτ
    have b3 : |w n 0 τ + w n 2 τ| ≤ 2 * K := by
      refine (abs_add_le _ _).trans ?_
      linarith [h.bd n τ (hin τ hτ) 0, h.bd n τ (hin τ hτ) 2]
    have e : (w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ) - P * Q =
        (w n 0 τ + w n 1 τ - P) * (w n 0 τ + w n 2 τ) + P * (w n 0 τ + w n 2 τ - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul b1 b3 (abs_nonneg _) ((abs_nonneg _).trans b1)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
  have hαm : α ∈ Icc α β := left_mem_Icc.2 hαβ.le
  have hPQ : 0 ≤ P * Q := by
    have h3 : Tendsto (fun n => -(δ' n + ρ n)) atTop (𝓝 0) := by simpa using (hδ'0.add hρ0).neg
    refine le_of_tendsto h3 ?_
    filter_upwards [hprod, hnear] with n a1 a2
    have b1 := (abs_le.1 (a1 α hαm)).2
    have b2 := (a2 α hαm).2.2.1
    linarith [sq_nonneg (w n 0 α)]
  refine ⟨P, Q, hPQ, hP1, hQ1, fun n => |δP n| + |δQ n| + |δ' n| + |ρ n|, ?_, ?_⟩
  · simpa using ((hδP.abs.add hδQ.abs).add hδ'0.abs).add hρ0.abs
  · filter_upwards [hP2, hQ2, hprod, hnear] with n a1 a2 a3 a4 τ hτ
    obtain ⟨-, -, c3, c4, c5⟩ := a4 τ hτ
    have d1 := le_abs_self (δP n)
    have d2 := le_abs_self (δQ n)
    have d3 := le_abs_self (δ' n)
    have d4 := le_abs_self (ρ n)
    have p1 := abs_nonneg (δP n)
    have p2 := abs_nonneg (δQ n)
    have p3 := abs_nonneg (δ' n)
    have p4 := abs_nonneg (ρ n)
    rw [Real.sq_sqrt hPQ]
    exact ⟨(a1 τ hτ).trans (by linarith), (a2 τ hτ).trans (by linarith), (a3 τ hτ).trans (by linarith), by linarith,
      c4.trans (by linarith), fun h0 => ⟨(c5 h0).1.trans (by linarith), (c5 h0).2.trans (by linarith)⟩⟩

end

end RH.GravityLaw.BianchiNine
