import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Approach
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Every initial datum with growing volume evolves back to the singularity

* `global_backward`: an ordinary differential equation with a `C¹` field, whose solutions from `y₀` are bounded on bounded intervals of the
  past, has a solution for all `t < 0`.
* `exists_mixmaster`: for every `(b⁰, v⁰)` on the constraint surface with `∑ v⁰ > 0` there is a mixmaster solution of class `C²` for all
  `t < 0`, with growing volume, that takes these values at `t = 0`.

On the proof path: it shows that the solutions whose approach to the singularity is described exist, through every initial datum with growing volume.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set Metric
open scoped BigOperators Topology NNReal

/-! ## 1. Solutions for all past times -/

section ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A solution on a bounded interval of the past, from the bound on solutions. -/
theorem exists_on_interval {X : E → E} (hX : ContDiff ℝ 1 X) {y₀ : E} {T R : ℝ} (hT : 0 < T) (hR : ‖y₀‖ ≤ R)
    (hbd : ∀ a ∈ Ico (-T) 0, ∀ γ : ℝ → E, γ 0 = y₀ → ContinuousOn γ (Icc a 0) →
      (∀ t ∈ Ioo a 0, HasDerivAt γ (X (γ t)) t) → ∀ t ∈ Icc a 0, ‖γ t‖ ≤ R) :
    ∃ γ : ℝ → E, γ 0 = y₀ ∧ ∀ t ∈ Icc (-T) 0, HasDerivWithinAt γ (X (γ t)) (Icc (-T) 0) t ∧ ‖γ t‖ ≤ R := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  -- cut the field off outside the ball of radius `R + 1`
  let f : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  set Y : E → E := fun y => f y • X y with hY
  have hYc : ContDiff ℝ 1 Y := f.contDiff.smul hX
  have hYs : HasCompactSupport Y := f.hasCompactSupport.smul_right
  have hYX : ∀ y, ‖y‖ ≤ R + 1 → Y y = X y := fun y hy => by
    rw [hY]; beta_reduce
    rw [f.one_of_mem_closedBall (by simpa using hy), one_smul]
  obtain ⟨K, hK⟩ := hYc.lipschitzWith_of_hasCompactSupport hYs one_ne_zero
  obtain ⟨M, hM⟩ := hYc.continuous.bounded_above_of_compact_support hYs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h0 : (0 : ℝ) ∈ Icc (-T) 0 := ⟨by linarith, le_rfl⟩
  have hPL : IsPicardLindelof (fun _ => Y) (⟨0, h0⟩ : Icc (-T) 0) y₀ ⟨M * T, by positivity⟩ 0 ⟨M, hM0⟩ K := by
    refine ⟨fun t _ => hK.lipschitzOnWith, fun x _ => continuousOn_const, fun t _ x _ => hM x, ?_⟩
    show M * max (0 - 0) (0 - -T) ≤ M * T - 0
    rw [sub_zero, sub_zero, zero_sub, neg_neg, max_eq_right hT.le]
  obtain ⟨γ, hγ0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ0' : γ 0 = y₀ := hγ0
  have hcont : ContinuousOn γ (Icc (-T) 0) := fun t ht => (hγ t ht).continuousWithinAt
  -- the solution never reaches the radius `R + 1`
  have hlt : ∀ t ∈ Icc (-T) 0, ‖γ t‖ < R + 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨t, ht, hge⟩ := hc
    set A := Icc (-T) 0 ∩ (fun t => ‖γ t‖) ⁻¹' Ici (R + 1) with hA
    have hAc : IsClosed A := hcont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hbdd : BddAbove A := ⟨0, fun s hs => hs.1.2⟩
    have hsA : sSup A ∈ A := hAc.csSup_mem ⟨t, ht, hge⟩ hbdd
    set s := sSup A with hs
    have hs2 : R + 1 ≤ ‖γ s‖ := hsA.2
    have hs0 : s < 0 := lt_of_le_of_ne hsA.1.2 fun e => by
      rw [e, hγ0'] at hs2; linarith
    have hafter : ∀ r, s < r → r ≤ 0 → ‖γ r‖ < R + 1 := fun r h1 h2 => by
      by_contra h3
      exact absurd (le_csSup hbdd ⟨⟨hsA.1.1.trans h1.le, h2⟩, not_lt.1 h3⟩) (not_le.2 h1)
    have h1 := hbd s ⟨hsA.1.1, hs0⟩ γ hγ0' (hcont.mono (Icc_subset_Icc_left hsA.1.1)) (fun r hr => by
      have h2 := (hγ r ⟨hsA.1.1.trans hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds (hsA.1.1.trans_lt hr.1) hr.2)
      rwa [hYX _ (hafter r hr.1 hr.2.le).le] at h2) s (left_mem_Icc.2 hs0.le)
    linarith
  have hsol : ∀ t ∈ Icc (-T) 0, HasDerivWithinAt γ (X (γ t)) (Icc (-T) 0) t := fun t ht => by
    have := hγ t ht
    rwa [hYX _ (hlt t ht).le] at this
  refine ⟨γ, hγ0', fun t ht => ⟨hsol t ht, ?_⟩⟩
  exact hbd (-T) ⟨le_rfl, by linarith⟩ γ hγ0' hcont
    (fun r hr => (hsol r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)) t ht

/-- **Global existence in the past**: if solutions from `y₀` are bounded on bounded intervals, there is one for all `t < 0`. -/
theorem global_backward {X : E → E} (hX : ContDiff ℝ 1 X) {y₀ : E}
    (hbd : ∀ T > 0, ∃ R, ∀ a ∈ Ico (-T) 0, ∀ γ : ℝ → E, γ 0 = y₀ → ContinuousOn γ (Icc a 0) →
      (∀ t ∈ Ioo a 0, HasDerivAt γ (X (γ t)) t) → ∀ t ∈ Icc a 0, ‖γ t‖ ≤ R) :
    ∃ γ : ℝ → E, γ 0 = y₀ ∧ Tendsto γ (𝓝[<] 0) (𝓝 y₀) ∧ ∀ t < 0, HasDerivAt γ (X (γ t)) t := by
  have h1 : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = y₀ ∧ ∃ R, ∀ t ∈ Icc (-((n : ℝ) + 1)) 0,
      HasDerivWithinAt γ (X (γ t)) (Icc (-((n : ℝ) + 1)) 0) t ∧ ‖γ t‖ ≤ R := fun n => by
    obtain ⟨R, hR⟩ := hbd ((n : ℝ) + 1) (by positivity)
    obtain ⟨γ, h2, h3⟩ := exists_on_interval hX (T := (n : ℝ) + 1) (R := max R ‖y₀‖) (by positivity) (le_max_right _ _)
      fun a ha γ g1 g2 g3 t ht => (hR a ha γ g1 g2 g3 t ht).trans (le_max_left _ _)
    exact ⟨γ, h2, _, h3⟩
  choose γ hγ0 R hγ using h1
  -- two of them agree where both are defined
  have huniq : ∀ m n : ℕ, ∀ t, -((m : ℝ) + 1) ≤ t → -((n : ℝ) + 1) ≤ t → t ≤ 0 → γ m t = γ n t := by
    intro m n t hm hn ht
    set ρ := max (R m) (R n) with hρ
    obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzOnWith K X (closedBall 0 ρ) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
        (hX.continuous_fderiv one_ne_zero).continuousOn
      refine ⟨Real.toNNReal C, (convex_closedBall (0 : E) ρ).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x _ => (hX.differentiable one_ne_zero) x) fun x hx => ?_⟩
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC x hx).trans (Real.le_coe_toNNReal C)
    have hw : ∀ k : ℕ, -((k : ℝ) + 1) ≤ t → ∀ s ∈ Ioc t 0, HasDerivWithinAt (γ k) (X (γ k s)) (Iic s) s := fun k hk s hs => by
      refine (hγ k s ⟨hk.trans hs.1.le, hs.2⟩).1.mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Ioc_mem_nhdsLE (hk.trans_lt hs.1)) fun r hr => ⟨hr.1.le, hr.2.trans hs.2⟩
    have hc : ∀ k : ℕ, -((k : ℝ) + 1) ≤ t → ContinuousOn (γ k) (Icc t 0) := fun k hk s hs =>
      ((hγ k s ⟨hk.trans hs.1, hs.2⟩).1.continuousWithinAt).mono (Icc_subset_Icc_left hk)
    have hb : ∀ k : ℕ, -((k : ℝ) + 1) ≤ t → R k ≤ ρ → ∀ s ∈ Ioc t 0, γ k s ∈ closedBall (0 : E) ρ := fun k hk hρ s hs => by
      simpa using (hγ k s ⟨hk.trans hs.1.le, hs.2⟩).2.trans hρ
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => X) (s := fun _ => closedBall 0 ρ) (fun _ _ => hK) (hc m hm)
      (hw m hm) (hb m hm (le_max_left _ _)) (hc n hn) (hw n hn) (hb n hn (le_max_right _ _))
      ((hγ0 m).trans (hγ0 n).symm) (left_mem_Icc.2 ht)
  have hceil : ∀ t : ℝ, -(((⌈-t⌉₊ : ℕ) : ℝ) + 1) ≤ t := fun t => by linarith [Nat.le_ceil (-t)]
  set Γ : ℝ → E := fun t => γ ⌈-t⌉₊ t with hΓ
  have hΓeq : ∀ n : ℕ, ∀ t, -((n : ℝ) + 1) ≤ t → t ≤ 0 → Γ t = γ n t := fun n t hn ht => huniq _ n t (hceil t) hn ht
  refine ⟨Γ, by rw [hΓeq 0 0 (by norm_num) le_rfl]; exact hγ0 0, ?_, fun t ht => ?_⟩
  · have h2 : Tendsto (γ 0) (𝓝[<] 0) (𝓝 (γ 0 0)) := by
      have h3 := (hγ 0 0 ⟨by norm_num, le_rfl⟩).1.continuousWithinAt
      refine h3.tendsto.mono_left ?_
      rw [nhdsWithin_le_iff]
      exact mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-(((0 : ℕ) : ℝ) + 1)) < 0)) Ioo_subset_Icc_self
    rw [hγ0 0] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-(((0 : ℕ) : ℝ) + 1)) < 0)] with t ht
    exact (hΓeq 0 t ht.1.le ht.2.le).symm
  · set n := ⌈-t⌉₊ with hn
    have hlt : -((n : ℝ) + 1) < t := by linarith [Nat.le_ceil (-t)]
    have h2 := (hγ n t ⟨hlt.le, ht.le⟩).1.hasDerivAt (Icc_mem_nhds hlt ht)
    have h3 : Γ =ᶠ[𝓝 t] γ n := by
      filter_upwards [Icc_mem_nhds hlt ht] with s hs
      exact hΓeq n s hs.1 hs.2
    rw [h3.eq_of_nhds]
    exact h2.congr_of_eventuallyEq h3

end ODE

/-! ## 2. The mixmaster system as a field -/

/-- The mixmaster equations as a vector field on `(b, b')`. -/
def mixField (y : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (y.2, wallForce y.1)

theorem contDiff_wallForce : ContDiff ℝ 1 (wallForce : (Fin 3 → ℝ) → Fin 3 → ℝ) := by
  rw [contDiff_pi]
  intro i
  unfold wallForce
  fun_prop

theorem contDiff_mixField : ContDiff ℝ 1 mixField := contDiff_snd.prodMk (contDiff_wallForce.comp contDiff_fst)

section

variable {b v : Fin 3 → ℝ → ℝ} {a t₀ : ℝ} (d1 : ∀ t ∈ Ioo a t₀, ∀ i, HasDerivAt (b i) (v i t) t)
  (d2 : ∀ t ∈ Ioo a t₀, ∀ i, HasDerivAt (v i) (wallForce (fun k => b k t) i) t)

include d1 d2

/-- **The constraint is preserved** by the evolution equations. -/
theorem hasDerivAt_constraint {t : ℝ} (ht : t ∈ Ioo a t₀) :
    HasDerivAt (fun t => dewitt (fun i => v i t) + pot b t) 0 t := by
  have e : (fun t => dewitt (fun i => v i t) + pot b t) = fun t =>
      -2 * (v 0 t * v 1 t + v 1 t * v 2 t + v 2 t * v 0 t) + (1 / 2 * (exp (2 * b 0 t) ^ 2 + exp (2 * b 1 t) ^ 2 +
        exp (2 * b 2 t) ^ 2) - (exp (2 * b 0 t) * exp (2 * b 1 t) + exp (2 * b 1 t) * exp (2 * b 2 t) +
          exp (2 * b 2 t) * exp (2 * b 0 t))) := by
    funext t
    rw [dewitt_eq, pot, wallPot_eq]
  rw [e]
  have E : ∀ i, HasDerivAt (fun t => exp (2 * b i t)) (exp (2 * b i t) * (2 * v i t)) t := fun i =>
    ((d1 t ht i).const_mul 2).exp
  have F := d2 t ht
  have h := (((((F 0).fun_mul (F 1)).fun_add ((F 1).fun_mul (F 2))).fun_add ((F 2).fun_mul (F 0))).const_mul (-2)).fun_add
    (((((((E 0).fun_pow 2).fun_add ((E 1).fun_pow 2)).fun_add ((E 2).fun_pow 2)).const_mul (1 / 2)).fun_sub
      ((((E 0).fun_mul (E 1)).fun_add ((E 1).fun_mul (E 2))).fun_add ((E 2).fun_mul (E 0)))))
  refine h.congr_deriv ?_
  rw [wallForce_zero, wallForce_one, wallForce_two]
  push_cast
  ring

/-- `P² + (9/4) e^(4S/3)` increases while the volume grows. -/
theorem energy_mono_on (hpos : ∀ t ∈ Ioo a t₀, 0 ≤ expan v t) {s t : ℝ} (hs : a < s) (hst : s ≤ t) (ht : t < t₀) :
    expan v s ^ 2 + 9 / 4 * exp (4 / 3 * sumB b s) ≤ expan v t ^ 2 + 9 / 4 * exp (4 / 3 * sumB b t) := by
  have hin : ∀ r ∈ Icc s t, r ∈ Ioo a t₀ := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
  have key := mvt_ge (f := fun r => expan v r ^ 2 + 9 / 4 * exp (4 / 3 * sumB b r))
    (f' := fun r => expan v r * (2 * pot b r + 3 * exp (4 / 3 * sumB b r))) (C := 0) (fun r hr => ?_) (fun r hr => ?_)
    (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  · linarith
  · have hr' := hin r hr
    have hE : HasDerivAt (expan v) (pot b r) r := by
      have h1 : HasDerivAt (expan v) _ r := ((d2 r hr' 0).add (d2 r hr' 1)).add (d2 r hr' 2)
      refine h1.congr_deriv ?_
      rw [pot, wallPot_eq, wallForce_zero, wallForce_one, wallForce_two]
      ring
    have hS : HasDerivAt (sumB b) (expan v r) r := ((d1 r hr' 0).add (d1 r hr' 1)).add (d1 r hr' 2)
    have h1 := (hE.fun_pow 2).fun_add (((hS.const_mul (4 / 3)).exp).const_mul (9 / 4))
    exact h1.congr_deriv (by push_cast; ring)
  · exact mul_nonneg (hpos r (hin r hr)) (by linarith [pot_ge b r])

end

/-! ## 3. Existence -/

theorem mixField_bound {b₀ v₀ : Fin 3 → ℝ} (hc : dewitt v₀ + wallPot b₀ = 0) (hs : 0 < ∑ i, v₀ i) (T : ℝ) (hT : 0 < T) :
    ∃ R, ∀ a ∈ Ico (-T) 0, ∀ γ : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ), γ 0 = (b₀, v₀) → ContinuousOn γ (Icc a 0) →
      (∀ t ∈ Ioo a 0, HasDerivAt γ (mixField (γ t)) t) → ∀ t ∈ Icc a 0, ‖γ t‖ ≤ R := by
  set K := 1 + ((∑ i, v₀ i) ^ 2 + 9 / 4 * exp (4 / 3 * ∑ i, b₀ i)) with hK
  have hK1 : 1 ≤ K := by have := Real.exp_pos (4 / 3 * ∑ i, b₀ i); have := sq_nonneg (∑ i, v₀ i); linarith
  refine ⟨‖b₀‖ + K * T + K, fun a ha γ hγ0 hcont hγ => ?_⟩
  have haT : -T ≤ a := ha.1
  have ha0 : a < 0 := ha.2
  set b : Fin 3 → ℝ → ℝ := fun i t => (γ t).1 i with hb
  set v : Fin 3 → ℝ → ℝ := fun i t => (γ t).2 i with hv
  have d1 : ∀ t ∈ Ioo a 0, ∀ i, HasDerivAt (b i) (v i t) t := fun t ht i =>
    (hasDerivAt_pi.1 (hγ t ht).fst) i
  have d2 : ∀ t ∈ Ioo a 0, ∀ i, HasDerivAt (v i) (wallForce (fun k => b k t) i) t := fun t ht i =>
    (hasDerivAt_pi.1 (hγ t ht).snd) i
  have cb : ∀ i, ContinuousOn (b i) (Icc a 0) := fun i => (continuous_apply i).comp_continuousOn hcont.fst
  have cv : ∀ i, ContinuousOn (v i) (Icc a 0) := fun i => (continuous_apply i).comp_continuousOn hcont.snd
  have b0 : ∀ i, b i 0 = b₀ i := fun i => by simp only [hb, hγ0]
  have v0 : ∀ i, v i 0 = v₀ i := fun i => by simp only [hv, hγ0]
  have cP : ContinuousOn (expan v) (Icc a 0) := ((cv 0).add (cv 1)).add (cv 2)
  have cS : ContinuousOn (sumB b) (Icc a 0) := ((cb 0).add (cb 1)).add (cb 2)
  have h0m : (0 : ℝ) ∈ Icc a 0 := right_mem_Icc.2 ha0.le
  have hP0 : expan v 0 = ∑ i, v₀ i := by rw [expan, v0, v0, v0, Fin.sum_univ_three]
  have hS0 : sumB b 0 = ∑ i, b₀ i := by rw [sumB, b0, b0, b0, Fin.sum_univ_three]
  -- limits at `0` from the left
  have lim : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a 0) → Tendsto f (𝓝[<] 0) (𝓝 (f 0)) := fun {f} hf => by
    refine (hf 0 h0m).tendsto.mono_left ?_
    rw [nhdsWithin_le_iff]
    exact mem_of_superset (Ioo_mem_nhdsLT ha0) Ioo_subset_Icc_self
  -- the constraint
  have hcon : ∀ t ∈ Ioo a 0, dewitt (fun i => v i t) + pot b t = 0 := by
    intro t ht
    set c := fun t => dewitt (fun i => v i t) + pot b t with hcdef
    have hconst : ∀ s ∈ Ioo a 0, c s = c t := fun s hs =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun x hx => (hasDerivAt_constraint d1 d2 hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hasDerivAt_constraint d1 d2 hx).deriv) hs ht
    have cc : ContinuousOn c (Icc a 0) := by
      have e : c = fun t => -2 * (v 0 t * v 1 t + v 1 t * v 2 t + v 2 t * v 0 t) + (1 / 2 * (exp (2 * b 0 t) ^ 2 +
          exp (2 * b 1 t) ^ 2 + exp (2 * b 2 t) ^ 2) - (exp (2 * b 0 t) * exp (2 * b 1 t) + exp (2 * b 1 t) * exp (2 * b 2 t) +
            exp (2 * b 2 t) * exp (2 * b 0 t))) := by
        funext t
        rw [hcdef]; beta_reduce
        rw [dewitt_eq, pot, wallPot_eq]
      rw [e]
      have c0 := cb 0
      have c1 := cb 1
      have c2 := cb 2
      have c3 := cv 0
      have c4 := cv 1
      have c5 := cv 2
      fun_prop
    have h1 := lim cc
    have h2 : Tendsto c (𝓝[<] 0) (𝓝 (c t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ha0] with s hs using (hconst s hs).symm
    have h3 := tendsto_nhds_unique h2 h1
    have h4 : c 0 = 0 := by
      rw [hcdef]; beta_reduce
      simp only [pot, v0, b0]
      exact hc
    exact h3.trans h4
  -- the volume grows
  have hpos : ∀ t ∈ Ioo a 0, 0 < expan v t := by
    intro t ht
    have h1 : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 < expan v s := (lim cP).eventually_const_lt (by rw [hP0]; exact hs)
    obtain ⟨t₁, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT ht.2)).exists
    exact expanding_before (a := a) h3.2 d2 hcon h2 t ht.1 h3.1.le
  -- the velocities
  have hvel : ∀ t ∈ Ioo a 0, ∀ i, |v i t| ≤ K := by
    intro t ht i
    have h1 : Tendsto (fun s => expan v s ^ 2 + 9 / 4 * exp (4 / 3 * sumB b s)) (𝓝[<] 0)
        (𝓝 (expan v 0 ^ 2 + 9 / 4 * exp (4 / 3 * sumB b 0))) :=
      ((lim cP).pow 2).add (((Real.continuous_exp.tendsto _).comp ((lim cS).const_mul (4 / 3))).const_mul (9 / 4))
    have h2 : expan v t ^ 2 + 9 / 4 * exp (4 / 3 * sumB b t) ≤ expan v 0 ^ 2 + 9 / 4 * exp (4 / 3 * sumB b 0) := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      exact energy_mono_on d1 d2 (fun r hr => (hpos r hr).le) ht.1 hs.1.le hs.2
    rw [hP0, hS0] at h2
    have h3 := hcon t ht
    simp only [dewitt, Fin.sum_univ_three] at h3
    have h4 := pot_ge b t
    have h5 := (Real.exp_pos (4 / 3 * sumB b t)).le
    have h6 : v 0 t ^ 2 + v 1 t ^ 2 + v 2 t ^ 2 ≤ K - 1 := by
      rw [expan] at h2; linarith
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    have h7 : v i t ^ 2 ≤ K - 1 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [sq_nonneg (v 0 t), sq_nonneg (v 1 t), sq_nonneg (v 2 t)]
    nlinarith
  -- on the closed interval
  have hvel' : ∀ t ∈ Icc a 0, ∀ i, |v i t| ≤ K := by
    intro t ht i
    have hcl : closure (Ioo a 0) = Icc a 0 := closure_Ioo ha0.ne
    exact le_on_closure (f := fun t => |v i t|) (g := fun _ => K) (fun x hx => hvel x hx i) (by rw [hcl]; exact (cv i).abs)
      continuousOn_const (by rw [hcl]; exact ht)
  have hpath : ∀ t ∈ Icc a 0, ∀ i, |b i t| ≤ ‖b₀‖ + K * T := by
    intro t ht i
    have h1 : |b i 0 - b i t| ≤ K * (0 - t) := by
      have h2 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := b i) (f' := v i) (C := K) (a := t) (b := 0)
        ((cb i).mono (Icc_subset_Icc_left ht.1)) (fun x hx => ?_) (fun x hx => hvel' x ⟨ht.1.trans hx.1, hx.2.le⟩ i) 0
        (right_mem_Icc.2 ht.2)
      · simpa [Real.norm_eq_abs] using h2
      · rcases (ht.1.trans hx.1).eq_or_lt with e | e
        · -- the derivative at the left end, from the limit of derivatives
          rw [← e]
          refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo a 0)
            (fun y hy => (d1 y hy i).differentiableAt.differentiableWithinAt)
            ((cb i a ⟨le_rfl, ha0.le⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT ha0) ?_
          have h3 : Tendsto (v i) (𝓝[>] a) (𝓝 (v i a)) := by
            refine (cv i a ⟨le_rfl, ha0.le⟩).tendsto.mono_left ?_
            rw [nhdsWithin_le_iff]
            exact mem_of_superset (Ioo_mem_nhdsGT ha0) Ioo_subset_Icc_self
          refine h3.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT ha0] with y hy using (d1 y hy i).deriv.symm
        · exact (d1 x ⟨e, hx.2⟩ i).hasDerivWithinAt
    have h2 : K * (0 - t) ≤ K * T := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by linarith)
    have h3 : |b i 0| ≤ ‖b₀‖ := by rw [b0 i]; exact norm_le_pi_norm b₀ i
    have h4 := abs_le.1 h1
    have h5 := abs_le.1 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  intro t ht
  have hn : 0 ≤ ‖b₀‖ + K * T := by positivity
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    exact (hpath t ht i).trans (by linarith)
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    exact (hvel' t ht i).trans (by linarith)

/-- **Every initial datum with growing volume evolves back to the singularity.** For `(b₀, v₀)` with `dewitt v₀ + wallPot b₀ = 0` and `∑ v₀ > 0` there is a
mixmaster solution of class `C²` on `t < 0` with growing volume, whose values and velocities tend to `b₀, v₀` as `t → 0`. -/
theorem exists_mixmaster {b₀ v₀ : Fin 3 → ℝ} (hc : dewitt v₀ + wallPot b₀ = 0) (hs : 0 < ∑ i, v₀ i) :
    ∃ b : Fin 3 → ℝ → ℝ, (∀ i, ContDiffOn ℝ 2 (b i) (Iio 0)) ∧ IsMixmaster b (Iio 0) ∧
      (∀ t < 0, 0 < ∑ i, deriv (b i) t) ∧ (∀ i, Tendsto (b i) (𝓝[<] 0) (𝓝 (b₀ i))) ∧
      ∀ i, Tendsto (deriv (b i)) (𝓝[<] 0) (𝓝 (v₀ i)) := by
  obtain ⟨γ, -, hγt, hγ⟩ := global_backward contDiff_mixField (y₀ := (b₀, v₀)) (mixField_bound hc hs)
  set b : Fin 3 → ℝ → ℝ := fun i t => (γ t).1 i with hb
  set v : Fin 3 → ℝ → ℝ := fun i t => (γ t).2 i with hv
  have d1 : ∀ t < 0, ∀ i, HasDerivAt (b i) (v i t) t := fun t ht i => (hasDerivAt_pi.1 (hγ t ht).fst) i
  have d2 : ∀ t < 0, ∀ i, HasDerivAt (v i) (wallForce (fun k => b k t) i) t := fun t ht i =>
    (hasDerivAt_pi.1 (hγ t ht).snd) i
  have e1 : ∀ i, ∀ t < 0, deriv (b i) t = v i t := fun i t ht => (d1 t ht i).deriv
  have e2 : ∀ i, ∀ t < 0, deriv (deriv (b i)) t = wallForce (fun k => b k t) i := fun i t ht => by
    have : deriv (b i) =ᶠ[𝓝 t] v i := eventually_of_mem (Iio_mem_nhds ht) (e1 i)
    rw [this.deriv_eq, (d2 t ht i).deriv]
  have tb : ∀ i, Tendsto (b i) (𝓝[<] 0) (𝓝 (b₀ i)) := fun i =>
    ((continuous_apply i).tendsto _).comp ((continuous_fst.tendsto _).comp hγt)
  have tv : ∀ i, Tendsto (v i) (𝓝[<] 0) (𝓝 (v₀ i)) := fun i =>
    ((continuous_apply i).tendsto _).comp ((continuous_snd.tendsto _).comp hγt)
  have hb2 : ∀ i, ContDiffOn ℝ 2 (b i) (Iio 0) := by
    intro i
    have cb : ∀ i, ContinuousOn (b i) (Iio 0) := fun i t ht => (d1 t ht i).continuousAt.continuousWithinAt
    have c0 : ContinuousOn (fun t => wallForce (fun k => b k t) i) (Iio 0) := by
      have h1 : ContinuousOn (fun t => (fun k => b k t : Fin 3 → ℝ)) (Iio 0) := continuousOn_pi.2 cb
      exact ((continuous_apply i).comp contDiff_wallForce.continuous).comp_continuousOn h1
    have c1 : ContDiffOn ℝ 1 (deriv (b i)) (Iio 0) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
      refine ⟨fun t ht => ?_, by simp, ?_⟩
      · have h2 : deriv (b i) =ᶠ[𝓝 t] v i := eventually_of_mem (Iio_mem_nhds ht) (e1 i)
        exact ((d2 t ht i).congr_of_eventuallyEq h2).differentiableAt.differentiableWithinAt
      · rw [contDiffOn_zero]; exact c0.congr (e2 i)
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    exact ⟨fun t ht => (d1 t ht i).differentiableAt.differentiableWithinAt, by simp, c1⟩
  -- the constraint holds, by its value in the limit
  have hcon : ∀ t < 0, dewitt (fun i => v i t) + pot b t = 0 := by
    intro t ht
    set c := fun t => dewitt (fun i => v i t) + pot b t with hcdef
    have hconst : ∀ s ∈ Iio (0 : ℝ), c s = c t := fun s hs => by
      have hd : ∀ x ∈ Iio (0 : ℝ), HasDerivAt c 0 x := fun x hx =>
        hasDerivAt_constraint (a := x - 1) (t₀ := 0) (fun t ht => d1 t ht.2) (fun t ht => d2 t ht.2) ⟨by linarith, hx⟩
      exact isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) hs ht
    have h1 : Tendsto c (𝓝[<] 0) (𝓝 (dewitt v₀ + wallPot b₀)) := by
      have E : ∀ i, Tendsto (fun t => exp (2 * b i t)) (𝓝[<] 0) (𝓝 (exp (2 * b₀ i))) := fun i =>
        (Real.continuous_exp.tendsto _).comp ((tb i).const_mul 2)
      have h2 := (((((tv 0).mul (tv 1)).add ((tv 1).mul (tv 2))).add ((tv 2).mul (tv 0))).const_mul (-2)).add
        (((((((E 0).pow 2).add ((E 1).pow 2)).add ((E 2).pow 2)).const_mul (1 / 2)).sub
          ((((E 0).mul (E 1)).add ((E 1).mul (E 2))).add ((E 2).mul (E 0)))))
      rw [dewitt_eq, wallPot_eq]
      refine h2.congr fun t => ?_
      rw [hcdef]; beta_reduce
      rw [dewitt_eq, pot, wallPot_eq]
    have h2 : Tendsto c (𝓝[<] 0) (𝓝 (c t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hconst s hs).symm
    exact (tendsto_nhds_unique h2 h1).trans hc
  have hmix : IsMixmaster b (Iio 0) := fun t ht => by
    refine ⟨?_, fun j => e2 j t ht⟩
    have h1 := hcon t ht
    simp only [e1 _ t ht]
    exact h1
  refine ⟨b, hb2, hmix, fun t ht => ?_, tb, fun i => ?_⟩
  · have h1 : Tendsto (expan v) (𝓝[<] 0) (𝓝 (v₀ 0 + v₀ 1 + v₀ 2)) := ((tv 0).add (tv 1)).add (tv 2)
    rw [Fin.sum_univ_three] at hs
    obtain ⟨t₁, h2, h3⟩ := ((h1.eventually_const_lt hs).and (Ioo_mem_nhdsLT ht)).exists
    have h4 := expanding_before (a := t - 1) h3.2 (fun s hs => d2 s hs.2) (fun s hs => hcon s hs.2) h2 t (by linarith)
      h3.1.le
    rw [Fin.sum_univ_three, e1 _ t ht, e1 _ t ht, e1 _ t ht]
    exact h4
  · refine (tv i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (e1 i t ht).symm

/-- **Every initial datum with growing volume is a vacuum spacetime**: for `(b₀, v₀)` with `dewitt v₀ + wallPot b₀ = 0` and `∑ v₀ > 0` there
is on `t < 0` a Bianchi IX metric that solves Einstein's vacuum equations and takes the values `b₀` and velocities `v₀` as `t → 0`. -/
theorem exists_vacuum {b₀ v₀ : Fin 3 → ℝ} (hc : dewitt v₀ + wallPot b₀ = 0) (hs : 0 < ∑ i, v₀ i) :
    ∃ b : Fin 3 → ℝ → ℝ, (∀ i, ContDiffOn ℝ 2 (b i) (Iio 0)) ∧ IsVacuum (mixmasterMetric b) (eulerSlab (Iio 0)) ∧
      (∀ t < 0, 0 < ∑ i, deriv (b i) t) ∧ (∀ i, Tendsto (b i) (𝓝[<] 0) (𝓝 (b₀ i))) ∧
      ∀ i, Tendsto (deriv (b i)) (𝓝[<] 0) (𝓝 (v₀ i)) := by
  obtain ⟨b, h1, h2, h3⟩ := exists_mixmaster hc hs
  exact ⟨b, h1, (bianchiNine_gauge_isVacuum_iff isOpen_Iio h1).2 h2, h3⟩

end RH.GravityLaw.BianchiNine
