import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Cusp

/-!
# The attractor

With `nᵢ = e^(2 bᵢ)/P`, `P = ∑ b'`:

* `pair_ineq_sharp`: the derivative of `log(n₀ n₁)`, corrected by the oscillation of `n₀ − n₁`, is at least `−(½ n₂² + ⅛ (V/P²)²) P`.
* `Flow.episode`: while the direction of the solution is near the corner `(0, 0, 1)`, `log(n₀ n₁)` grows toward the singularity by at most
  a constant, however long this lasts.
* `Flow.attractor`: if no two scale factors agree, `n₀ n₁ + n₁ n₂ + n₂ n₀ → 0` toward the singularity.

On the proof path: this is the statement of Ringström's attractor theorem for vacuum Bianchi IX: the normalised solution tends to the
solutions of Bianchi types I and II, the free motion and the bounce of the billiard.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

/-- The derivative of the corrected `log(n₀ n₁)` in normalised variables. -/
theorem pair_ineq_sharp {s0 s1 s2 x y z V : ℝ} (hs : s0 + s1 + s2 = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : s0 ^ 2 + s1 ^ 2 + s2 ^ 2 = 1 - V)
    (hV : V = 1 / 2 * (x ^ 2 + y ^ 2 + z ^ 2) - (x * y + y * z + z * x)) :
    -(1 / 2 * z ^ 2 + 1 / 8 * V ^ 2) ≤
      2 * (s0 + s1) - 2 * V - 1 / 2 * (4 * x * y / (x + y) ^ 2 * (s0 - s1) ^ 2 +
        (x - y) / (x + y) * ((y - x) * (x + y - z)) - (x - y) / (x + y) * (s0 - s1) * V) := by
  have hE : 0 < x + y := add_pos hx hy
  set D := (x - y) / (x + y) with hD
  have hD1 : 4 * x * y / (x + y) ^ 2 = 1 - D ^ 2 := by rw [hD]; field_simp; ring
  have hD2 : D * (x + y) = x - y := by rw [hD]; field_simp
  have hDle : |D| ≤ 1 := by
    rw [hD, abs_div, abs_of_pos hE, div_le_one hE, abs_le]; constructor <;> linarith
  have h2 : D * ((x - y) * z) ≤ (x + y) * z := by
    have h3 : |D * (x - y)| ≤ x + y := by
      rw [abs_mul]
      have h4 : |x - y| ≤ x + y := abs_le.2 ⟨by linarith, by linarith⟩
      calc |D| * |x - y| ≤ 1 * (x + y) := mul_le_mul hDle h4 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc D * ((x - y) * z) = D * (x - y) * z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) hz.le
  rw [hD1]
  have h5 : s2 = 1 - s0 - s1 := by linarith
  have e : 2 * (s0 + s1) - 2 * V - 1 / 2 * ((1 - D ^ 2) * (s0 - s1) ^ 2 + D * ((y - x) * (x + y - z)) -
      D * (s0 - s1) * V) = 3 / 2 * (s0 + s1) ^ 2 + 1 / 2 * D ^ 2 * (s0 - s1) ^ 2 - 1 / 2 * z ^ 2 + (x + y) * z -
        1 / 2 * (D * ((x - y) * z)) + 1 / 2 * (D * (s0 - s1) * V) := by
    have h6 : D * ((y - x) * (x + y - z)) = -(x - y) ^ 2 + D * ((x - y) * z) := by
      linear_combination (-(x - y)) * hD2
    rw [h6]
    rw [h5] at hc
    linear_combination (-1 : ℝ) * hc - hV
  rw [e]
  have h7 : 0 < (x + y) * z := mul_pos hE hz
  linarith [sq_nonneg (s0 + s1), sq_nonneg (D * (s0 - s1) + V / 2)]

/-- `log (n₀ n₁)`. -/
def pairLog (b v : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ := 2 * (b 0 t + b 1 t) - 2 * log (expan v t)

/-- The correction by the oscillation of `n₀ − n₁`. -/
def pairCorr (b v : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * ((exp (2 * b 0 t) - exp (2 * b 1 t)) / (exp (2 * b 0 t) + exp (2 * b 1 t)) * ((v 0 t - v 1 t) / expan v t))

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

theorem Flow.pairCorr_le {t t₁ : ℝ} (ht : t ≤ t₁) (ht₁ : t₁ < t₀) : |pairCorr b v t| ≤ velK b v t₁ := by
  have hP := h.pos t (ht.trans_lt ht₁)
  have e0 := Real.exp_pos (2 * b 0 t)
  have e1 := Real.exp_pos (2 * b 1 t)
  have h1 : |(exp (2 * b 0 t) - exp (2 * b 1 t)) / (exp (2 * b 0 t) + exp (2 * b 1 t))| ≤ 1 := by
    rw [abs_div, abs_of_pos (add_pos e0 e1), div_le_one (add_pos e0 e1), abs_le]
    constructor <;> linarith
  have h2 : |(v 0 t - v 1 t) / expan v t| ≤ 2 * velK b v t₁ := by
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    have a0 := abs_le.1 (h.vel_le ht ht₁ 0)
    have a1 := abs_le.1 (h.vel_le ht ht₁ 1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [pairCorr, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  linarith

/-- The derivative of the corrected logarithm. -/
theorem Flow.pair_deriv {t : ℝ} (ht : t < t₀) : ∃ d, HasDerivAt (fun r => pairLog b v r - pairCorr b v r) d t ∧
    -(1 / 2 * exp (2 * b 2 t) ^ 2 / expan v t + 1 / 8 * pot b t ^ 2 / expan v t ^ 3) ≤ d := by
  have hP := h.pos t ht
  have e0 := Real.exp_pos (2 * b 0 t)
  have e1 := Real.exp_pos (2 * b 1 t)
  have e2 := Real.exp_pos (2 * b 2 t)
  have hE0 := h.hasDerivAt_e ht 0
  have hE1 := h.hasDerivAt_e ht 1
  have hq : HasDerivAt (pairLog b v) (2 * (v 0 t + v 1 t) - 2 * (pot b t / expan v t)) t :=
    (((h.d1 t ht 0).fun_add (h.d1 t ht 1)).const_mul 2).fun_sub (((h.hasDerivAt_expan ht).log hP.ne').const_mul 2)
  refine ⟨_, hq.fun_sub ((((hE0.fun_sub hE1).fun_div (hE0.fun_add hE1) (add_pos e0 e1).ne').fun_mul
      (((h.d2 t ht 0).fun_sub (h.d2 t ht 1)).fun_div (h.hasDerivAt_expan ht) hP.ne')).const_mul (1 / 2)), ?_⟩
  have hVeq : pot b t = _ := wallPot_eq fun k => b k t
  have hsum : v 0 t / expan v t + v 1 t / expan v t + v 2 t / expan v t = 1 := by
    rw [← add_div, ← add_div]; exact div_self hP.ne'
  have hVn : pot b t / expan v t ^ 2 = 1 / 2 * ((exp (2 * b 0 t) / expan v t) ^ 2 +
      (exp (2 * b 1 t) / expan v t) ^ 2 + (exp (2 * b 2 t) / expan v t) ^ 2) -
      (exp (2 * b 0 t) / expan v t * (exp (2 * b 1 t) / expan v t) +
        exp (2 * b 1 t) / expan v t * (exp (2 * b 2 t) / expan v t) +
        exp (2 * b 2 t) / expan v t * (exp (2 * b 0 t) / expan v t)) := by
    rw [hVeq]; field_simp
  have h1 := pair_ineq_sharp hsum (div_pos e0 hP) (div_pos e1 hP) (div_pos e2 hP) (h.sum_sq_div ht) hVn
  have h4 := mul_le_mul_of_nonneg_left h1 hP.le
  refine (le_of_eq ?_).trans (h4.trans_eq ?_)
  · field_simp
  · rw [wallForce_zero, wallForce_one]
    have hE' := (add_pos e0 e1).ne'
    generalize exp (2 * b 0 t) = x at *
    generalize exp (2 * b 1 t) = y at *
    generalize exp (2 * b 2 t) = z at *
    have hP' := hP.ne'
    generalize pot b t = V at *
    generalize expan v t = P at *
    field_simp
    ring

/-- The sum of two velocities is at most `(8/3) P`. -/
theorem Flow.pair_le {t : ℝ} (ht : t < t₀) (hlu : lu b v t ≤ 0) (k : Fin 3) :
    expan v t - v k t ≤ 8 / 3 * expan v t := by
  have a1 := h.pot_le_pair ht k
  have a2 := pot_ge b t
  rw [h.exp_lu ht] at a2
  have hPp := h.pos t ht
  have a4 := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 hlu) (sq_nonneg (expan v t))
  set A := expan v t - v k t
  by_contra h5
  push Not at h5
  have h7 : 8 / 3 * expan v t * (2 * expan v t) ≤ A * (3 / 2 * A - 2 * expan v t) :=
    mul_le_mul h5.le (by linarith) (by positivity) (by linarith)
  have h8 := pow_pos hPp 2
  linarith

/-- **An episode near a corner**: while `−b₂ > (9/10) |S|`, the logarithm of `n₀ n₁` grows toward the singularity by at most a constant. -/
theorem Flow.episode {t₁ T E : ℝ} (ht₁ : t₁ < t₀) (hTE : T ≤ E) (hE : E ≤ t₁) (hlu : lu b v E ≤ 0)
    (hbd : ∀ t ∈ Icc T E, sumB b t < -10 ∧ (∀ i, b i t ≤ 1 / 40 * -sumB b t) ∧
      |log (expan v t)| ≤ 1 / 20 * -sumB b t ∧ 9 / 10 * -sumB b t ≤ -b 2 t) :
    pairLog b v T ≤ pairLog b v E + (2 + 4 * velK b v t₁) := by
  set K := velK b v t₁ with hK
  have hK1 : 1 ≤ K := one_le_velK b v t₁
  have hlt : ∀ t ∈ Icc T E, t < t₀ := fun t ht => (ht.2.trans hE).trans_lt ht₁
  have hTm : T ∈ Icc T E := left_mem_Icc.2 hTE
  have hP1 : ∀ t ∈ Icc T E, exp (1 / 20 * sumB b t) ≤ expan v t := fun t ht => by
    rw [← Real.exp_log (h.pos t (hlt t ht))]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hbd t ht).2.2.1).1])
  have hx2 : ∀ t ∈ Icc T E, exp (2 * b 2 t) ≤ exp (18 / 10 * sumB b t) := fun t ht =>
    Real.exp_le_exp.2 (by linarith [(hbd t ht).2.2.2])
  have hxi : ∀ t ∈ Icc T E, ∀ i, exp (2 * b i t) ≤ exp (-(1 / 20) * sumB b t) := fun t ht i =>
    Real.exp_le_exp.2 (by linarith [(hbd t ht).2.1 i])
  have h5e : ∀ t ∈ Icc T E, 5 * exp (1 / 5 * sumB b t) ≤ 1 := fun t ht => by
    have h1 : exp (1 / 5 * sumB b t) ≤ exp (-2) := Real.exp_le_exp.2 (by linarith [(hbd t ht).1])
    have h2 : exp (-2) * exp 2 = 1 := by rw [← Real.exp_add]; norm_num
    have h3 : 5 ≤ exp 2 := by
      have h4 := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
      norm_num at h4; exact h4
    nlinarith [Real.exp_pos (-2)]
  -- a power of the volume above `21/20` is below `P e^S`
  have hpw : ∀ t ∈ Icc T E, ∀ c, 21 / 20 ≤ c → exp (c * sumB b t) ≤ expan v t * exp (sumB b t) := fun t ht c hc => by
    have h1 : exp (c * sumB b t) ≤ exp (1 / 20 * sumB b t) * exp (sumB b t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [(hbd t ht).1]
    exact h1.trans (mul_le_mul_of_nonneg_right (hP1 t ht) (Real.exp_pos _).le)
  have hacc : ∀ t ∈ Icc T E, |exp (2 * b 2 t) * (2 * exp (2 * b 2 t) - (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)))| ≤
      3 / 2 * expan v t * exp (3 / 2 * sumB b t) := fun t ht => by
    have x0 := hxi t ht 0
    have x1 := hxi t ht 1
    have x2 := hxi t ht 2
    have p0 := Real.exp_pos (2 * b 0 t)
    have p1 := Real.exp_pos (2 * b 1 t)
    have p2 := Real.exp_pos (2 * b 2 t)
    rw [abs_mul, abs_of_pos p2]
    have h1 := mul_le_mul (hx2 t ht) (abs_le.2 ⟨by linarith, by linarith⟩ :
      |2 * exp (2 * b 2 t) - (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t))| ≤ 5 * exp (-(1 / 20) * sumB b t))
      (abs_nonneg _) (Real.exp_pos _).le
    refine h1.trans ?_
    have e1 : exp (18 / 10 * sumB b t) * (5 * exp (-(1 / 20) * sumB b t)) =
        5 * exp (1 / 5 * sumB b t) * (exp (1 / 20 * sumB b t) * exp (3 / 2 * sumB b t)) := by
      rw [show 5 * exp (1 / 5 * sumB b t) * (exp (1 / 20 * sumB b t) * exp (3 / 2 * sumB b t)) =
        5 * (exp (1 / 5 * sumB b t) * exp (1 / 20 * sumB b t) * exp (3 / 2 * sumB b t)) by ring,
        ← Real.exp_add, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_right (hP1 t ht) (Real.exp_pos (3 / 2 * sumB b t)).le
    have h3 := mul_le_mul_of_nonneg_right (h5e t ht)
      (by positivity : 0 ≤ exp (1 / 20 * sumB b t) * exp (3 / 2 * sumB b t))
    have h4 := mul_pos (h.pos t (hlt t ht)) (Real.exp_pos (3 / 2 * sumB b t))
    linarith
  have hdG : ∀ (m t : ℝ), t ∈ Icc T E →
      HasDerivAt (fun r => exp (m * sumB b r)) (exp (m * sumB b t) * (m * expan v t)) t :=
    fun m t ht => ((h.hasDerivAt_sumB (hlt t ht)).const_mul m).exp
  -- the sum of the two velocities, compared with its value at `T`
  set A := fun t => expan v t - v 2 t with hA
  set a := max (A T) 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have hAt : ∀ t ∈ Icc T E, A t ≤ a + exp (3 / 2 * sumB b t) := fun t ht => by
    have h1 := mvt_le (f := fun r => A r - exp (3 / 2 * sumB b r)) (C := 0)
      (fun x hx => (h.pair_accel (hlt x hx) 2).fun_sub (hdG (3 / 2) x hx))
      (fun x hx => by linarith [(abs_le.1 (hacc x hx)).2]) hTm ht ht.1
    beta_reduce at h1
    linarith [Real.exp_pos (3 / 2 * sumB b T), le_max_left (A T) 0]
  have hPT := h.pos T (hlt T hTm)
  have haP : a ≤ 8 / 3 * expan v T :=
    max_le (h.pair_le (hlt T hTm) ((h.lu_mono hTE (hE.trans_lt ht₁)).trans hlu) 2) (by positivity)
  -- the monotone quantity
  have hd := fun t (ht : t ∈ Icc T E) => h.pair_deriv (hlt t ht)
  choose! F' hF hF' using hd
  set N := 1 + 2 * K with hN
  have hmono := mvt_ge (f := fun r => pairLog b v r - pairCorr b v r - 1 / 4 * a * (expan v r)⁻¹ + N * exp (1 * sumB b r))
    (C := 0) (fun x hx => ((hF x hx).fun_sub (((h.hasDerivAt_expan (hlt x hx)).fun_inv
      (h.pos x (hlt x hx)).ne').const_mul (1 / 4 * a))).fun_add ((hdG 1 x hx).const_mul N)) (fun t ht => by
      have ht0 := hlt t ht
      have hP := h.pos t ht0
      have f1 := hF' t ht
      rw [one_mul, one_mul]
      have hz0 := Real.exp_pos (2 * b 2 t)
      have hV1 : pot b t ≤ 2 * expan v t * A t - 3 / 2 * A t ^ 2 := h.pot_le_pair ht0 2
      have hV2 := h.pot_le ht0
      have hVeq : pot b t = _ := wallPot_eq fun k => b k t
      have hS := (hbd t ht).1
      have hPS : 0 < expan v t * exp (sumB b t) := mul_pos hP (Real.exp_pos _)
      -- the term of the third scale factor
      have g1 : 1 / 2 * exp (2 * b 2 t) ^ 2 / expan v t ≤ 1 / 2 * (expan v t * exp (sumB b t)) := by
        rw [div_le_iff₀ hP]
        have k1 := mul_le_mul (hx2 t ht) (hx2 t ht) hz0.le (Real.exp_pos _).le
        have k2 : exp (18 / 10 * sumB b t) * exp (18 / 10 * sumB b t) ≤ exp (21 / 20 * sumB b t) * exp (1 / 20 * sumB b t) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have k3 := mul_le_mul (hpw t ht (21 / 20) le_rfl) (hP1 t ht) (Real.exp_pos _).le hPS.le
        nlinarith
      -- the term of the potential
      have g2 : 1 / 8 * pot b t ^ 2 / expan v t ^ 3 ≤ 1 / 4 * a * (pot b t / expan v t ^ 2) +
          (1 / 2 + 2 * K) * (expan v t * exp (sumB b t)) := by
        rcases le_total 0 (pot b t) with hV | hV
        · have k1 : pot b t ≤ 2 * expan v t * (a + exp (3 / 2 * sumB b t)) := by
            have := mul_le_mul_of_nonneg_left (hAt t ht) (by positivity : 0 ≤ 2 * expan v t)
            linarith [sq_nonneg (A t)]
          have k2 := mul_le_mul_of_nonneg_left k1 hV
          have k3 : pot b t / expan v t ^ 2 ≤ 2 / 3 := by rw [div_le_iff₀ (by positivity)]; exact hV2
          have k4 := mul_le_mul_of_nonneg_left k3 (Real.exp_pos (3 / 2 * sumB b t)).le
          have k5 := hpw t ht (3 / 2) (by norm_num)
          have k6 : 1 / 8 * pot b t ^ 2 / expan v t ^ 3 ≤
              1 / 4 * a * (pot b t / expan v t ^ 2) + 1 / 4 * (exp (3 / 2 * sumB b t) * (pot b t / expan v t ^ 2)) := by
            rw [show 1 / 4 * a * (pot b t / expan v t ^ 2) + 1 / 4 * (exp (3 / 2 * sumB b t) * (pot b t / expan v t ^ 2)) =
              1 / 8 * (pot b t * (2 * expan v t * (a + exp (3 / 2 * sumB b t)))) / expan v t ^ 3 by field_simp; ring]
            gcongr
            rw [sq]; exact k2
          have k7 : 0 ≤ K * (expan v t * exp (sumB b t)) := by positivity
          linarith
        · -- where the potential is negative it is small
          have k1 : -pot b t ≤ 2 * exp (7 / 4 * sumB b t) := by
            have m1 := mul_le_mul (hx2 t ht) (add_le_add (hxi t ht 0) (hxi t ht 1)) (by positivity) (Real.exp_pos _).le
            have m2 : exp (18 / 10 * sumB b t) * exp (-(1 / 20) * sumB b t) = exp (7 / 4 * sumB b t) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hVeq]
            linarith [sq_nonneg (exp (2 * b 0 t) - exp (2 * b 1 t)), sq_nonneg (exp (2 * b 2 t))]
          set w := -pot b t / expan v t ^ 2 with hw
          have hw0 : 0 ≤ w := div_nonneg (by linarith) (by positivity)
          have k2 : w ≤ 2 * exp (33 / 20 * sumB b t) := by
            rw [hw, div_le_iff₀ (by positivity)]
            have m1 := mul_le_mul (hP1 t ht) (hP1 t ht) (Real.exp_pos _).le hP.le
            have m2 := mul_le_mul_of_nonneg_left m1 (Real.exp_pos (33 / 20 * sumB b t)).le
            have m3 : exp (33 / 20 * sumB b t) * (exp (1 / 20 * sumB b t) * exp (1 / 20 * sumB b t)) =
                exp (7 / 4 * sumB b t) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [m3] at m2
            linarith
          have k3 : exp (33 / 20 * sumB b t) ≤ exp (sumB b t) := Real.exp_le_exp.2 (by linarith)
          have k4 : w ≤ 1 := by
            have : exp (33 / 20 * sumB b t) ≤ exp (1 / 5 * sumB b t) := Real.exp_le_exp.2 (by linarith)
            linarith [h5e t ht]
          have k5 : w ^ 2 ≤ 2 * exp (sumB b t) := by nlinarith
          have k6 : a * w ≤ 8 / 3 * K * expan v t * (2 * exp (sumB b t)) := by
            have m1 := h.expan_le ht.1 (ht.2.trans hE) ht₁
            exact mul_le_mul (by linarith) (by linarith) hw0 (by positivity)
          have e1 : 1 / 8 * pot b t ^ 2 / expan v t ^ 3 = 1 / 8 * w ^ 2 * expan v t := by rw [hw]; field_simp
          have e2 : pot b t / expan v t ^ 2 = -w := by rw [hw]; ring
          rw [e1, e2]
          have k7 := mul_le_mul_of_nonneg_right k5 hP.le
          have k8 : 0 ≤ K * (expan v t * exp (sumB b t)) := by positivity
          linarith
      have e3 : 1 / 4 * a * (-pot b t / expan v t ^ 2) = -(1 / 4 * a * (pot b t / expan v t ^ 2)) := by ring
      rw [e3, hN]
      linarith) hTm (right_mem_Icc.2 hTE) hTE
  beta_reduce at hmono
  have hEm : E ∈ Icc T E := right_mem_Icc.2 hTE
  have c1 := (abs_le.1 (h.pairCorr_le (hTE.trans hE) ht₁)).2
  have c2 := (abs_le.1 (h.pairCorr_le hE ht₁)).1
  have c3 : 1 / 4 * a * (expan v T)⁻¹ ≤ 2 / 3 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hPT]; linarith
  have c4 : 0 ≤ 1 / 4 * a * (expan v E)⁻¹ := by have := h.pos E (hlt E hEm); positivity
  have c5 : N * exp (1 * sumB b E) ≤ N * 1 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith [(hbd E hEm).1])) (by rw [hN]; linarith)
  have c6 : 0 ≤ N * exp (1 * sumB b T) := mul_nonneg (by rw [hN]; linarith) (Real.exp_pos _).le
  rw [hN] at c5
  linarith

end

theorem velK_relabel (b v : Fin 3 → ℝ → ℝ) (σ : Equiv.Perm (Fin 3)) (t : ℝ) :
    velK (fun i => b (σ i)) (fun i => v (σ i)) t = velK b v t := by rw [velK, velK, lu_relabel]

/-- `log (nᵢ nⱼ)`. -/
def pairL (b v : Fin 3 → ℝ → ℝ) (i j : Fin 3) (t : ℝ) : ℝ := 2 * (b i t + b j t) - 2 * log (expan v t)

/-- **The attractor theorem for vacuum Bianchi IX**: if no two scale factors agree, then for `nᵢ = e^(2 bᵢ)/P` the products `nᵢ nⱼ`,
`i ≠ j`, tend to `0` toward the singularity. -/
theorem Flow.attractor {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀) (hne : ∀ i j, i ≠ j → ∃ t < t₀, b i t ≠ b j t)
    {i j : Fin 3} (hij : i ≠ j) : Tendsto (pairL b v i j) atBot atBot := by
  obtain ⟨κ₀, hκ₀, hfreq⟩ := h.off_cusp hne
  set κ := min (κ₀ / 2) (1 / 200) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ1 : κ ≤ 1 / 200 := min_le_right _ _
  have hlt := sub_one_lt t₀
  set K := velK b v (t₀ - 1) with hK
  have hvol := h.vol_tendsto
  set y := fun t (i : Fin 3) => -b i t / -sumB b t with hy
  set G := fun t => y t 0 * y t 1 + y t 1 * y t 2 + y t 2 * y t 0 with hG
  rw [tendsto_atBot]
  intro M
  -- the conditions that hold near the singularity
  obtain ⟨T₁, hT₁⟩ := ((eventually_le_atBot (t₀ - 1)).and ((hvol.eventually_gt_atTop 10).and
    ((h.scale_le (ε := κ / 40) (by positivity)).and ((h.log_expan_small (ε := κ / 20) (by positivity)).and
      ((h.len_tendsto.eventually_ge_atTop 0).and
        (hvol.eventually_gt_atTop ((|M| + (2 + 4 * K)) * (4 / κ)))))))).exists_forall_of_atBot
  have hb40 : ∀ t ≤ T₁, ∀ i, b i t ≤ 1 / 40 * -sumB b t := fun t ht i => by
    have h1 := (hT₁ t ht).2.2.1 i
    have h2 := mul_le_mul_of_nonneg_right (by linarith : κ / 40 ≤ 1 / 40) (by linarith [(hT₁ t ht).2.1] : 0 ≤ -sumB b t)
    linarith
  have hl20 : ∀ t ≤ T₁, |log (expan v t)| ≤ 1 / 20 * -sumB b t := fun t ht => by
    have h1 := (hT₁ t ht).2.2.2.1
    have h2 := mul_le_mul_of_nonneg_right (by linarith : κ / 20 ≤ 1 / 20) (by linarith [(hT₁ t ht).2.1] : 0 ≤ -sumB b t)
    linarith
  have hysum : ∀ t ≤ T₁, y t 0 + y t 1 + y t 2 = 1 := fun t ht => by
    simp only [hy]
    rw [← add_div, ← add_div, div_eq_one_iff_eq (by linarith [(hT₁ t ht).2.1] : (0 : ℝ) < -sumB b t).ne', sumB]; ring
  have hylow : ∀ t ≤ T₁, ∀ i, -(κ / 40) ≤ y t i := fun t ht i => by
    simp only [hy]
    rw [le_div_iff₀ (by linarith [(hT₁ t ht).2.1])]; linarith [(hT₁ t ht).2.2.1 i]
  have hMb : ∀ t ≤ T₁, |M| + (2 + 4 * K) < κ / 4 * -sumB b t := fun t ht => by
    have h1 := (hT₁ t ht).2.2.2.2.2
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < κ / 4)
    have e : κ / 4 * ((|M| + (2 + 4 * K)) * (4 / κ)) = |M| + (2 + 4 * K) := by field_simp
    linarith
  -- at a point inside the cone all products are small
  have hinside : ∀ t ≤ T₁, κ ≤ G t → ∀ i j, i ≠ j → pairL b v i j t ≤ -|M| - (2 + 4 * K) := by
    intro t ht hGt i j hij
    have h1 := hysum t ht
    have h2 := hylow t ht
    have hs := (hT₁ t ht).2.1
    have key : ∀ p q r : ℝ, p + q + r = 1 → -(κ / 40) ≤ p → -(κ / 40) ≤ q → -(κ / 40) ≤ r → κ ≤ p * q + q * r + r * p →
        κ / 2 ≤ p + q := by
      intro p q r e hp hq hr hk
      have e1 : p * q + q * r + r * p = (p + q) * (1 - (p + q)) + p * q := by rw [← e]; ring
      rw [e1] at hk
      have e2 : p * q ≤ 1 / 4 * (p + q) ^ 2 := by linarith [sq_nonneg (p - q)]
      by_contra hc
      push Not at hc
      nlinarith [sq_nonneg (p + q)]
    have hpq : κ / 2 ≤ y t i + y t j := by
      have a0 := h2 0
      have a1 := h2 1
      have a2 := h2 2
      have hGt' : κ ≤ y t 0 * y t 1 + y t 1 * y t 2 + y t 2 * y t 0 := hGt
      have k01 := key (y t 0) (y t 1) (y t 2) (by linarith) a0 a1 a2 (by linarith)
      have k12 := key (y t 1) (y t 2) (y t 0) (by linarith) a1 a2 a0 (by linarith)
      have k20 := key (y t 2) (y t 0) (y t 1) (by linarith) a2 a0 a1 (by linarith)
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
        first
        | exact absurd rfl hij
        | linarith
    have e : b i t + b j t = -((y t i + y t j) * -sumB b t) := by
      simp only [hy]
      rw [← add_div, div_mul_cancel₀ _ (by linarith : (0 : ℝ) < -sumB b t).ne']; ring
    have h3 := mul_le_mul_of_nonneg_right hpq (by linarith : 0 ≤ -sumB b t)
    have h4 := (abs_le.1 (hT₁ t ht).2.2.2.1).1
    have h5 := hMb t ht
    have h6 : 0 < κ * -sumB b t := mul_pos hκ0 (by linarith)
    rw [pairL, e]
    linarith
  have hcontb : ∀ t < t₀, ∀ i, ContinuousAt (b i) t := fun t ht i => (h.d1 t ht i).continuousAt
  have hT₁0 : ∀ t ≤ T₁, t < t₀ := fun t ht => (hT₁ t ht).1.trans_lt hlt
  have hcy : ∀ t ≤ T₁, ∀ i, ContinuousAt (fun t => y t i) t := fun t ht i =>
    (hcontb t (hT₁0 t ht) i).neg.div (h.hasDerivAt_sumB (hT₁0 t ht)).continuousAt.neg
      (by linarith [(hT₁ t ht).2.1] : (0 : ℝ) < -sumB b t).ne'
  have hcG : ∀ t ≤ T₁, ContinuousAt G t := fun t ht =>
    (((hcy t ht 0).mul (hcy t ht 1)).add ((hcy t ht 1).mul (hcy t ht 2))).add ((hcy t ht 2).mul (hcy t ht 0))
  -- a time inside the cone
  obtain ⟨E₁, hE₁d, hE₁T⟩ := (hfreq.and_eventually (eventually_le_atBot T₁)).exists
  have hE₁ : κ ≤ G E₁ := by
    rw [dewitt_eq] at hE₁d
    have h1 : κ ≤ κ₀ / 2 := min_le_left _ _
    simp only [hG, hy]
    linarith
  filter_upwards [eventually_le_atBot E₁] with T hT
  have hTT := hT.trans hE₁T
  have hK0 : 1 ≤ K := one_le_velK b v (t₀ - 1)
  have hMM := neg_abs_le M
  by_cases hGT : κ ≤ G T
  · linarith [hinside T hTT hGT i j hij]
  push Not at hGT
  -- the episode that contains `T`
  obtain ⟨E, hEm, hEmin⟩ : ∃ E ∈ Icc T E₁ ∩ G ⁻¹' Ici κ, ∀ r ∈ Icc T E₁ ∩ G ⁻¹' Ici κ, E ≤ r := by
    have hc' : IsClosed (Icc T E₁ ∩ G ⁻¹' Ici κ) :=
      ContinuousOn.preimage_isClosed_of_isClosed (fun r hr => (hcG r (hr.2.trans hE₁T)).continuousWithinAt)
        isClosed_Icc isClosed_Ici
    obtain ⟨m, hm⟩ := (isCompact_Icc.of_isClosed_subset hc' inter_subset_left).exists_isLeast ⟨E₁, ⟨hT, le_rfl⟩, hE₁⟩
    exact ⟨m, hm.1, fun r hr => hm.2 hr⟩
  have hTE := hEm.1.1
  have hET := hEm.1.2.trans hE₁T
  have hbefore : ∀ r ∈ Ico T E, G r < κ := fun r hr => by
    by_contra hc
    exact absurd (hEmin r ⟨⟨hr.1, hr.2.le.trans hEm.1.2⟩, not_lt.1 hc⟩) (not_le.2 hr.2)
  have hTltE : T < E := lt_of_le_of_ne hTE fun e => by
    have : κ ≤ G E := hEm.2
    rw [← e] at this; linarith
  have hGle : ∀ r ∈ Icc T E, G r < 1 / 100 := fun r hr => by
    rcases hr.2.eq_or_lt with e | e
    · rw [e]
      have : G E ≤ κ := by
        refine le_of_tendsto ((hcG E hET).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio E))) ?_
        filter_upwards [Ioo_mem_nhdsLT hTltE] with r hr
        exact (hbefore r ⟨hr.1.le, hr.2⟩).le
      linarith
    · linarith [hbefore r ⟨hr.1, e⟩]
  have hcor : ∀ r ∈ Icc T E, ∃ k, 9 / 10 < y r k := fun r hr =>
    near_corner (hysum r (hr.2.trans hET)) (fun i => by linarith [hylow r (hr.2.trans hET) i]) (hGle r hr)
  obtain ⟨k, hk⟩ := hcor E (right_mem_Icc.2 hTE)
  have hstay : ∀ t ∈ Icc T E, 9 / 10 < y t k := by
    intro t ht
    by_contra hc
    push Not at hc
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc ht.2
      (fun r hr => (hcy r (hr.2.trans hET) k).continuousWithinAt) ⟨hc, hk.le⟩
    beta_reduce at hre
    have hrm : r ∈ Icc T E := ⟨ht.1.trans hr.1, hr.2⟩
    obtain ⟨j, hj⟩ := hcor r hrm
    have hs := hysum r (hr.2.trans hET)
    have hl := hylow r (hr.2.trans hET)
    have l0 := hl 0
    have l1 := hl 1
    have l2 := hl 2
    have hjk : j ≠ k := fun e => by rw [e] at hj; linarith
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj hre hjk <;>
      first
      | exact hjk rfl
      | linarith
  have hbk : ∀ t ∈ Icc T E, 9 / 10 * -sumB b t ≤ -b k t := fun t ht => by
    have h1 := hstay t ht
    simp only [hy] at h1
    rw [lt_div_iff₀ (by linarith [(hT₁ t (ht.2.trans hET)).2.1])] at h1
    exact h1.le
  have hTm : T ∈ Icc T E := left_mem_Icc.2 hTE
  by_cases hik : k = i ∨ k = j
  · -- one of the two is the far one
    have hS := (hT₁ T hTT).2.1
    have h1 := hbk T hTm
    have h2 := hb40 T hTT
    have h3 := (abs_le.1 (hl20 T hTT)).1
    have h4 := hMb T hTT
    have h5 := mul_le_mul_of_nonneg_right (by linarith : κ / 4 ≤ 1) (by linarith : 0 ≤ -sumB b T)
    rw [pairL]
    rcases hik with e | e <;> rw [e] at h1
    · linarith [h2 j]
    · linarith [h2 i]
  · push Not at hik
    have hperm : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by decide
    obtain ⟨σ, s0, s1, s2⟩ := hperm i j k hij hik.1 hik.2
    have h1 := (h.relabel σ).episode hlt hTE (hEm.1.2.trans (hE₁T.trans (hT₁ T₁ le_rfl).1))
      (by
        rw [lu_relabel]
        have := (hT₁ E hET).2.2.2.2.1
        rw [len] at this; linarith)
      (fun t ht => by
        have ht' := ht.2.trans hET
        rw [sumB_relabel, show expan (fun i => v (σ i)) t = expan v t from sumB_relabel v σ t, s2]
        exact ⟨by linarith [(hT₁ t ht').2.1], fun i => hb40 t ht' _, hl20 t ht', hbk t ht⟩)
    have e : ∀ t, pairLog (fun i => b (σ i)) (fun i => v (σ i)) t = pairL b v i j t := fun t => by
      rw [pairLog, pairL, show expan (fun i => v (σ i)) t = expan v t from sumB_relabel v σ t, s0, s1]
    rw [e, e, velK_relabel] at h1
    linarith [hinside E hET hEm.2 i j hij]

end RH.GravityLaw.BianchiNine
