import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.DiscSpace
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The trace of a weighted composition operator

An operator `T` of `W` acting by `(T f)(t) = φ(t) f(τ(t))`, with `φ, τ` holomorphic beyond the closed unit disc and `τ` mapping
it into a smaller disc, has trace `φ(t₀)/(1 − τ'(t₀))` at the fixed point `t₀` of `τ` (`tendsto_diag`).

On the proof path: the branches of the Gauss map and their composites are such operators, and `t₀` is the closed orbit; this is
where the trace of the transfer operator becomes a sum over closed orbits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real
open Filter Metric

/-- The `j`-th Taylor coefficient at `0`. -/
def taylor (F : ℂ → ℂ) (j : ℕ) : ℂ := (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j F 0

theorem hasSum_taylor {F : ℂ → ℂ} {r : ℝ} (hF : DifferentiableOn ℂ F (ball 0 r)) {t : ℂ} (ht : ‖t‖ < r) :
    HasSum (fun j => taylor F j * t ^ j) (F t) := by
  have := Complex.hasSum_taylorSeries_on_ball hF (z := t) (by simpa using ht)
  convert! this using 2 with j
  simp [taylor]; ring

theorem norm_taylor_le {F : ℂ → ℂ} {r ρ M : ℝ} (hF : DifferentiableOn ℂ F (ball 0 r)) (h0 : 0 < ρ) (h1 : ρ < r)
    (hM : ∀ t, ‖t‖ = ρ → ‖F t‖ ≤ M) (j : ℕ) : ‖taylor F j‖ ≤ M * (ρ⁻¹) ^ j := by
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j h0 (f := F) (c := 0) (C := M)
    ((hF.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball h1))).diffContOnCl)
    fun z hz => hM z (by simpa using hz)
  have h3 : (0 : ℝ) < Nat.factorial j := by exact_mod_cast j.factorial_pos
  rw [taylor, norm_mul, norm_inv, Complex.norm_natCast]
  calc (Nat.factorial j : ℝ)⁻¹ * ‖iteratedDeriv j F 0‖ ≤ (Nat.factorial j : ℝ)⁻¹ * (Nat.factorial j * M / ρ ^ j) := by gcongr
    _ = M * (ρ⁻¹) ^ j := by rw [inv_pow]; field_simp

/-- **A coefficient is a contour integral**: if `F` is the function of `a ∈ W` on the closed unit disc. -/
theorem coeff_eq_integral {F : ℂ → ℂ} {a : W} (hF : DifferentiableOn ℂ F (closedBall 0 1))
    (ha : ∀ t : ℂ, ∀ ht : ‖t‖ ≤ 1, pt t ht a = F t) (k : ℕ) :
    a k = (2 * π * Complex.I)⁻¹ * ∮ t in C(0, 1), (t⁻¹) ^ (k + 1) * F t := by
  have h1 : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 (1 : NNReal)) 0 (1 : NNReal) :=
    DifferentiableOn.hasFPowerSeriesOnBall (by simpa using hF) one_pos
  let p : FormalMultilinearSeries ℂ ℂ ℂ := fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)
  have hp : ∀ n, p.coeff n = a n := fun n => by simp [p, FormalMultilinearSeries.coeff]
  have h2 : HasFPowerSeriesAt F p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht
    have ht' : ‖t‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 ht).le
    rw [zero_add, ← ha t ht', pt_apply]
    simp_rw [hp, smul_eq_mul, mul_comm (t ^ _)]
    exact (summable_pt a ht').of_norm.hasSum
  have h3 := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2
  have h4 := cauchyPowerSeries_apply F 0 (1 : ℝ) k 1
  have h5 : cauchyPowerSeries F 0 (1 : ℝ) k (fun _ => (1 : ℂ)) = a k := by
    rw [show cauchyPowerSeries F 0 (1 : ℝ) = p from h3]
    simp [p]
  rw [← h5, h4, smul_eq_mul]
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun t _ => ?_
  simp [pow_succ]
  ring

/-- **The trace of a weighted composition**: the partial sums of the diagonal tend to `φ(t₀)/(1 − τ'(t₀))`. -/
theorem tendsto_diag {T : W →L[ℂ] W} {φ τ : ℂ → ℂ} {r q : ℝ} {t₀ : ℂ} (hr : 1 < r)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) (hτ : DifferentiableOn ℂ τ (ball 0 r)) (hq : q < 1)
    (hτq : ∀ t, ‖t‖ ≤ 1 → ‖τ t‖ ≤ q)
    (hT : ∀ (k : ℕ) (t : ℂ) (ht : ‖t‖ ≤ 1), pt t ht (T (e k)) = φ t * τ t ^ k)
    (h₀ : τ t₀ = t₀) (h₀1 : ‖t₀‖ < 1) (huniq : ∀ t, ‖t‖ ≤ 1 → τ t = t → t = t₀) (hd : deriv τ t₀ ≠ 1) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, entry T k k) atTop (𝓝 (φ t₀ / (1 - deriv τ t₀))) := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 r := closedBall_subset_ball hr
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (hτq 0 (by simp))
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hne : ∀ t : ℂ, ‖t‖ = 1 → t - τ t ≠ 0 := by
    intro t ht h
    have := hτq t ht.le
    rw [← sub_eq_zero.1 h, ht] at this
    linarith
  -- the sum of the first `N` diagonal entries as one integral
  have hent : ∀ k, entry T k k = (2 * π * Complex.I)⁻¹ * ∮ t in C(0, 1), (t⁻¹) ^ (k + 1) * (φ t * τ t ^ k) := by
    intro k
    exact coeff_eq_integral ((hφ.mul (hτ.pow k)).mono hsub) (hT k) k
  have hcφ : ContinuousOn φ (sphere 0 1) := (hφ.continuousOn.mono hsub).mono sphere_subset_closedBall
  have hcτ : ContinuousOn τ (sphere 0 1) := (hτ.continuousOn.mono hsub).mono sphere_subset_closedBall
  have hcinv : ContinuousOn (fun t : ℂ => t⁻¹) (sphere 0 1) :=
    continuousOn_inv₀.mono fun t ht => by
      rintro rfl; simp at ht
  have hcsub : ContinuousOn (fun t : ℂ => (t - τ t)⁻¹) (sphere 0 1) :=
    (continuousOn_id.sub hcτ).inv₀ fun t ht => hne t (by simpa using ht)
  have hsum : ∀ N, ∑ k ∈ Finset.range N, entry T k k = (2 * π * Complex.I)⁻¹ *
      ((∮ t in C(0, 1), (t - τ t)⁻¹ * φ t) - ∮ t in C(0, 1), (t - τ t)⁻¹ * φ t * (t⁻¹ * τ t) ^ N) := by
    intro N
    rw [← circleIntegral.integral_sub]
    · rw [Finset.sum_congr rfl fun k _ => hent k, ← Finset.mul_sum, ← circleIntegral.integral_fun_sum]
      · congr 1
        refine circleIntegral.integral_congr zero_le_one fun t ht => ?_
        have ht1 : ‖t‖ = 1 := by simpa using ht
        have ht0 : t ≠ 0 := by rintro rfl; simp at ht1
        have h1 := hne t ht1
        have h2 : t⁻¹ * τ t - 1 ≠ 0 := by
          intro h
          apply h1
          field_simp at h
          linear_combination -h
        have h3 : ∑ k ∈ Finset.range N, (t⁻¹) ^ (k + 1) * (φ t * τ t ^ k) =
            t⁻¹ * φ t * ∑ k ∈ Finset.range N, (t⁻¹ * τ t) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow, pow_succ]; ring
        rw [h3, geom_sum_eq (sub_ne_zero.1 h2)]
        generalize (t⁻¹ * τ t) ^ N = X
        have h4 : t⁻¹ * τ t - 1 = -(t⁻¹ * (t - τ t)) := by field_simp; ring
        rw [h4]
        field_simp
        ring
      · intro k _
        exact ((hcinv.pow _).mul (hcφ.mul (hcτ.pow _))).circleIntegrable zero_le_one
    · exact (hcsub.mul hcφ).circleIntegrable zero_le_one
    · exact ((hcsub.mul hcφ).mul ((hcinv.mul hcτ).pow _)).circleIntegrable zero_le_one
  -- the remainder tends to zero
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn (hcsub.mul hcφ)
  have hrem : Tendsto (fun N : ℕ => ∮ t in C(0, 1), (t - τ t)⁻¹ * φ t * (t⁻¹ * τ t) ^ N) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => 2 * π * 1 * (|C| * q ^ N)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul |C|).const_mul (2 * π * 1)
      simpa using this
    refine squeeze_zero_norm (fun N => ?_) hlim
    refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun t ht => ?_
    have ht1 : ‖t‖ = 1 := by simpa using ht
    rw [norm_mul, norm_pow, norm_mul t⁻¹, norm_inv, ht1, inv_one, one_mul]
    exact mul_le_mul ((hC t ht).trans (le_abs_self _)) (pow_le_pow_left₀ (norm_nonneg _) (hτq t ht1.le) N)
      (by positivity) (abs_nonneg _)
  -- the main integral by Cauchy's formula
  have hmain : (∮ t in C(0, 1), (t - τ t)⁻¹ * φ t) = 2 * π * Complex.I * (φ t₀ / (1 - deriv τ t₀)) := by
    set g : ℂ → ℂ := fun t => t - τ t with hg
    have ht₀r : ball (0 : ℂ) r ∈ 𝓝 t₀ := isOpen_ball.mem_nhds (hsub (by simpa using h₀1.le))
    have hgd : DifferentiableOn ℂ g (ball 0 r) := differentiableOn_id.sub hτ
    have hg0 : g t₀ = 0 := by simp [hg, h₀]
    have hdd : DifferentiableOn ℂ (dslope g t₀) (ball 0 r) := (Complex.differentiableOn_dslope ht₀r).2 hgd
    have hdt : dslope g t₀ t₀ = 1 - deriv τ t₀ := by
      rw [dslope_same]
      have hτ' := (hτ.differentiableAt ht₀r).hasDerivAt
      exact ((hasDerivAt_id t₀).sub hτ').deriv
    have hdne : ∀ t ∈ closedBall (0 : ℂ) 1, dslope g t₀ t ≠ 0 := by
      intro t ht h
      rcases eq_or_ne t t₀ with rfl | hne'
      · rw [hdt] at h; exact hd (sub_eq_zero.1 h).symm
      · have h5 := sub_smul_dslope g t₀ t
        rw [h, smul_zero, hg0, sub_zero] at h5
        exact hne' (huniq t (by simpa using ht) (sub_eq_zero.1 h5.symm).symm)
    have h6 := DifferentiableOn.circleIntegral_sub_inv_smul (c := 0) (R := 1) (w := t₀)
      (f := fun t => φ t / dslope g t₀ t) ((hφ.mono hsub).div (hdd.mono hsub) hdne) (by simpa using h₀1)
    rw [hdt] at h6
    rw [← smul_eq_mul, ← h6]
    refine circleIntegral.integral_congr zero_le_one fun t ht => ?_
    have ht1 : ‖t‖ = 1 := by simpa using ht
    have h7 := sub_smul_dslope g t₀ t
    rw [hg0, sub_zero, smul_eq_mul] at h7
    have h8 : t - t₀ ≠ 0 := by
      intro h; rw [sub_eq_zero.1 h] at ht1; linarith
    have h9 := hdne t (by simp [ht1])
    show (g t)⁻¹ * φ t = (t - t₀)⁻¹ • (φ t / dslope g t₀ t)
    rw [← h7, smul_eq_mul]
    field_simp
  rw [show (fun N => ∑ k ∈ Finset.range N, entry T k k) = _ from funext hsum, hmain]
  have := ((tendsto_const_nhds (x := 2 * π * Complex.I * (φ t₀ / (1 - deriv τ t₀)))).sub hrem).const_mul
    (2 * π * Complex.I : ℂ)⁻¹
  rwa [sub_zero, inv_mul_cancel_left₀ h2pi] at this

/-- The trace itself, when the rows are summable. -/
theorem Tr_eq_of_tendsto {T : W →L[ℂ] W} {R : ℕ → ℝ} (h : RowBound (entry T) R) {x : ℂ}
    (ht : Tendsto (fun N => ∑ k ∈ Finset.range N, entry T k k) atTop (𝓝 x)) : Tr T = x := by
  have hs : Summable fun k => entry T k k := Summable.of_norm_bounded h.sum fun k => h.entry_le k k
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht

end RH.GravityLaw.ClassicalLimit
