import Vendor.Whole.Dec28.HopfLink.Stereo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The circle through infinity

Tom, 2026-12-28: "Prove the Hopf circles are linked once".

The circle of the fibration through the point that goes to infinity is a straight line in space. The part of Gauss's integral along that line can be done: `line_integral`, it is `2 pf M` for every point of the
other circle, by an antiderivative in the half angle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Matrix Set MeasureTheory Filter Topology

/-- The element of Gauss's integral at the points `X`, `Y` of two circles. -/
def K (M : Matrix (Fin 4) (Fin 4) ℝ) (X Y : Fin 4 → ℝ) : ℝ := W (st X - st Y) (dst X (M *ᵥ X)) (dst Y (M *ᵥ Y))

variable {M : Matrix (Fin 4) (Fin 4) ℝ}

theorem hline_periodic (x : Fin 4 → ℝ) (t : ℝ) : hline M x (t + 2 * Real.pi) = hline M x t := by rw [hline, hline, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hline_zero (x : Fin 4 → ℝ) : hline M x 0 = x := by simp [hline]

section
variable (hM : IsHopf M)
include hM

theorem hline_add (x : Fin 4 → ℝ) (s t : ℝ) : hline M (hline M x s) t = hline M x (s + t) := by
  simp only [hline, mulVec_add, mulVec_smul, hM.mm, Real.cos_add, Real.sin_add]; module

theorem M_hline (x : Fin 4 → ℝ) (t : ℝ) : M *ᵥ hline M x t = Real.cos t • (M *ᵥ x) - Real.sin t • x := by
  simp only [hline, mulVec_add, mulVec_smul, hM.mm]; module

theorem hline_symm {x y : Fin 4 → ℝ} {t : ℝ} (h : y = hline M x t) : x = hline M y (-t) := by rw [h, hline_add hM, add_neg_cancel, hline_zero]

theorem hline_deriv (x : Fin 4 → ℝ) (t : ℝ) : HasDerivAt (hline M x) (M *ᵥ hline M x t) t := by
  rw [M_hline hM]
  exact (((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const (M *ᵥ x))).congr_deriv (by module)

omit hM in
/-- The direction of the line. -/
theorem mpole (i : Fin 4) : (M *ᵥ pole) i = M i 3 := by simp [mulVec, dotProduct, Fin.sum_univ_four, pole]

theorem line_pt (θ : ℝ) : hline M pole θ 0 = Real.sin θ * M 0 3 ∧ hline M pole θ 1 = Real.sin θ * M 1 3 ∧ hline M pole θ 2 = Real.sin θ * M 2 3 ∧ hline M pole θ 3 = Real.cos θ := by
  have hz := hM.entries.2.2.2.2.2 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hline] <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mpole, hz] <;> simp [pole]

theorem line_dir (θ : ℝ) : (M *ᵥ hline M pole θ) 0 = Real.cos θ * M 0 3 ∧ (M *ᵥ hline M pole θ) 1 = Real.cos θ * M 1 3 ∧ (M *ᵥ hline M pole θ) 2 = Real.cos θ * M 2 3 ∧ (M *ᵥ hline M pole θ) 3 = -Real.sin θ := by
  have hz := hM.entries.2.2.2.2.2 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [M_hline hM] <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mpole, hz] <;> simp [pole]

theorem dir_unit : M 0 3 ^ 2 + M 1 3 ^ 2 + M 2 3 ^ 2 = 1 := by
  obtain ⟨e1, e2, -, e4, e5, -⟩ := hM.entries
  rw [e1, e2]; linear_combination e4 + (M 0 1 ^ 2 + M 0 2 ^ 2) * e5

/-- **The part along the line**, for one point `Y` of the other circle. -/
theorem line_integral {Y : Fin 4 → ℝ} (hY : Y ⬝ᵥ Y = 1) (hY1 : Y 3 ≠ 1) (hY2 : ∀ t, Y ≠ hline M pole t) : ∫ θ in (0 : ℝ)..2 * Real.pi, K M (hline M pole θ) Y = 2 * pf M := by
  have hz := hM.entries.2.2.2.2.2 3
  have hm := dir_unit hM
  have h3 := (lt_one hY hY1).ne'
  set m : V3 := ![M 0 3, M 1 3, M 2 3] with hmd
  set p := st Y with hp
  set p' := dst Y (M *ᵥ Y) with hp'
  set c := m 0 * p 0 + m 1 * p 1 + m 2 * p 2 with hc
  set q := nsq p - c ^ 2 with hq
  set D := det3 p m p' with hD
  -- the distance of `Y` from the line
  have hqe : q * (1 - Y 3) ^ 2 = Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 - (M 0 3 * Y 0 + M 1 3 * Y 1 + M 2 3 * Y 2) ^ 2 := by
    rw [hq, hc, hp, hmd]; simp only [nsq, st, cons_val_zero, cons_val_one, cons_val]; field_simp
  have hDe : D * (1 - Y 3) ^ 2 = det3 ![Y 0, Y 1, Y 2] ![M 0 3, M 1 3, M 2 3] ![(M *ᵥ Y) 0, (M *ᵥ Y) 1, (M *ᵥ Y) 2] := by
    rw [hD, hp, hmd, hp']; simp only [det3, st, dst, cons_val_zero, cons_val_one, cons_val]; field_simp; ring
  have hDq : D = pf M * q := by
    have := pf_identity hM Y
    rw [← hDe, ← hqe] at this
    have h9 : (1 - Y 3) ^ 2 ≠ 0 := pow_ne_zero 2 h3
    exact mul_right_cancel₀ h9 (by rw [this]; ring)
  have hq0 : 0 < q := by
    refine pos_of_mul_pos_left (b := (1 - Y 3) ^ 2) ?_ (sq_nonneg _)
    rw [hqe]
    set k := M 0 3 * Y 0 + M 1 3 * Y 1 + M 2 3 * Y 2 with hk
    have e : Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 - k ^ 2 = (Y 0 - k * M 0 3) ^ 2 + (Y 1 - k * M 1 3) ^ 2 + (Y 2 - k * M 2 3) ^ 2 := by linear_combination (-(k ^ 2)) * hm + 2 * k * hk
    refine lt_of_le_of_ne (by rw [e]; positivity) fun h0 => ?_
    rw [e] at h0
    have s0 := sq_nonneg (Y 0 - k * M 0 3); have s1 := sq_nonneg (Y 1 - k * M 1 3); have s2 := sq_nonneg (Y 2 - k * M 2 3)
    have k0 : Y 0 = k * M 0 3 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    have k1 : Y 1 = k * M 1 3 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    have k2 : Y 2 = k * M 2 3 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    have hu := hY
    rw [unit_iff, k0, k1, k2] at hu
    obtain ⟨t, ct, st'⟩ := exists_angle (a := Y 3) (b := k) (by linear_combination hu - k ^ 2 * hm)
    refine hY2 t (funext fun i => ?_)
    simp only [hline, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mpole, ct, st']
    fin_cases i
    · simpa [pole] using k0
    · simpa [pole] using k1
    · simpa [pole] using k2
    · simp [pole, hz]
  -- the distance in the half angle
  let N : ℝ → ℝ := fun θ => (Real.cos (θ / 2) - c * Real.sin (θ / 2)) ^ 2 + q * Real.sin (θ / 2) ^ 2
  have hN : ∀ θ, 0 < N θ := fun θ => by
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    by_cases hs : Real.sin (θ / 2) = 0
    · have : Real.cos (θ / 2) ^ 2 = 1 := by rw [hs] at h1; linarith
      show 0 < (Real.cos (θ / 2) - c * Real.sin (θ / 2)) ^ 2 + q * Real.sin (θ / 2) ^ 2
      rw [hs]; simp [this]
    · have : 0 < Real.sin (θ / 2) ^ 2 := by positivity
      show 0 < (Real.cos (θ / 2) - c * Real.sin (θ / 2)) ^ 2 + q * Real.sin (θ / 2) ^ 2
      have := mul_pos hq0 this
      nlinarith [sq_nonneg (Real.cos (θ / 2) - c * Real.sin (θ / 2))]
  have hNc : Continuous N := by fun_prop
  let F : ℝ → ℝ := fun θ => (Real.cos (θ / 2) - c * Real.sin (θ / 2)) / (q * √(N θ))
  let f : ℝ → ℝ := fun θ => -(Real.sin (θ / 2)) / (2 * √(N θ) ^ 3)
  have hF : ∀ θ, HasDerivAt F (f θ) θ := fun θ => by
    have hh : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have dc := hh.cos
    have ds := hh.sin
    have du := dc.sub (ds.const_mul c)
    have dN : HasDerivAt N (2 * (Real.cos (θ / 2) - c * Real.sin (θ / 2)) * (-(Real.sin (θ / 2) + c * Real.cos (θ / 2)) / 2) + q * (Real.sin (θ / 2) * Real.cos (θ / 2))) θ :=
      ((du.fun_pow 2).add ((ds.fun_pow 2).const_mul q)).congr_deriv (by simp only [Pi.sub_apply]; push_cast; ring)
    have hs := Real.sqrt_pos.2 (hN θ)
    have hs2 : √(N θ) ^ 2 = N θ := Real.sq_sqrt (hN θ).le
    refine (du.div ((dN.sqrt (hN θ).ne').const_mul q) (by positivity)).congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    have hNe : N θ = (Real.cos (θ / 2) - c * Real.sin (θ / 2)) ^ 2 + q * Real.sin (θ / 2) ^ 2 := rfl
    simp only [f, Pi.sub_apply]
    generalize √(N θ) = n at *
    generalize Real.sin (θ / 2) = S at *
    generalize Real.cos (θ / 2) = C at *
    rw [← hs2] at hNe
    field_simp
    linear_combination (-(S + c * C)) * hNe - q * S * h1
  -- on the line the element is a derivative
  have key : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), K M (hline M pole θ) Y = -D * f θ := fun θ hθ => by
    rw [uIcc_of_le Real.two_pi_pos.le] at hθ
    obtain ⟨e0, e1, e2, e3⟩ := line_pt hM θ
    obtain ⟨g0, g1, g2, g3⟩ := line_dir hM θ
    have hS0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have cc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have ss : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
    rcases hS0.eq_or_lt with h0 | h0
    · have h1 : hline M pole θ 3 = 1 := by rw [e3, cc, ← h0]; ring
      rw [K, dst_pole h1, W, show det3 (st (hline M pole θ) - st Y) 0 (dst Y (M *ᵥ Y)) = 0 by simp [det3], zero_div]
      simp only [f]; rw [← h0]; simp
    · have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      set S := Real.sin (θ / 2) with hSd
      set C := Real.cos (θ / 2) with hCd
      have h2S : (1 : ℝ) - (1 - 2 * S ^ 2) = 2 * S ^ 2 := by ring
      have b1 : ∀ μ v : ℝ, 2 * S * C * μ / (2 * S ^ 2) - v = (C * μ - S * v) / S := fun μ v => by field_simp
      have b2 : ∀ μ : ℝ, (1 - 2 * S ^ 2) * μ / (2 * S ^ 2) + 2 * S * C * μ * -(2 * S * C) / (2 * S ^ 2) ^ 2 = -μ / (2 * S ^ 2) := fun μ => by
        rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (-(16 : ℝ) * S ^ 6 * μ) * hsc
      have a1 : st (hline M pole θ) - st Y = fun i => (C * m i - S * p i) / S := by
        funext i
        fin_cases i
        · show hline M pole θ 0 / (1 - hline M pole θ 3) - p 0 = _
          rw [e0, e3, cc, ss, h2S]; exact b1 _ _
        · show hline M pole θ 1 / (1 - hline M pole θ 3) - p 1 = _
          rw [e1, e3, cc, ss, h2S]; exact b1 _ _
        · show hline M pole θ 2 / (1 - hline M pole θ 3) - p 2 = _
          rw [e2, e3, cc, ss, h2S]; exact b1 _ _
      have a2 : dst (hline M pole θ) (M *ᵥ hline M pole θ) = fun i => -(m i) / (2 * S ^ 2) := by
        funext i
        fin_cases i
        · show (M *ᵥ hline M pole θ) 0 / (1 - hline M pole θ 3) + hline M pole θ 0 * (M *ᵥ hline M pole θ) 3 / (1 - hline M pole θ 3) ^ 2 = _
          rw [g0, g3, e0, e3, cc, ss, h2S]; exact b2 _
        · show (M *ᵥ hline M pole θ) 1 / (1 - hline M pole θ 3) + hline M pole θ 1 * (M *ᵥ hline M pole θ) 3 / (1 - hline M pole θ 3) ^ 2 = _
          rw [g1, g3, e1, e3, cc, ss, h2S]; exact b2 _
        · show (M *ᵥ hline M pole θ) 2 / (1 - hline M pole θ 3) + hline M pole θ 2 * (M *ᵥ hline M pole θ) 3 / (1 - hline M pole θ 3) ^ 2 = _
          rw [g2, g3, e2, e3, cc, ss, h2S]; exact b2 _
      have n1 : nsq (fun i => (C * m i - S * p i) / S) = N θ / S ^ 2 := by
        have hm' : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by simpa [hmd] using hm
        show _ = ((C - c * S) ^ 2 + q * S ^ 2) / S ^ 2
        rw [hq]; simp only [nsq]; field_simp; rw [hc]
        linear_combination C ^ 2 * hm'
      rw [K, a1, a2, W, n1, Real.sqrt_div (hN θ).le, Real.sqrt_sq h0.le]
      have hs := Real.sqrt_pos.2 (hN θ)
      simp only [f, hD, det3, ← hp']
      field_simp
      ring
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF θ) ?_]
  · have n0 : N 0 = 1 := by simp [N]
    have n1 : N (2 * Real.pi) = 1 := by simp [N]
    simp only [F, n0, n1]
    rw [show 2 * Real.pi / 2 = Real.pi by ring, zero_div, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, Real.sqrt_one, hDq]
    field_simp; ring
  · refine Continuous.intervalIntegrable ?_ _ _
    exact ((Real.continuous_sin.comp (continuous_id.div_const 2)).neg).div (by fun_prop) fun θ => by have := Real.sqrt_pos.2 (hN θ); positivity

end

end RH.HopfLink
