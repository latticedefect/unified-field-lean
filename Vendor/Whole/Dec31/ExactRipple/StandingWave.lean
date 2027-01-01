import Vendor.Whole.Dec30.EinsteinLimit.VacLater

/-!
# Fast ripples of a universe that stands still: exact classical waves

For `Exist.lean`. `P_tt = e^(−2t) P_θθ` is the equation of a Gowdy universe whose points move on one vertical line of the table. For every `κ` it has the solution `f(t) cos(κθ)` with `f'' = −κ² e^(−2t) f`.

* `exists_mode`: for all times after `a − 1`, with no height and a given speed at the time `a`.
* `mode_small`: its height is at most `|α| e^t/κ`: the faster the ripple, the lower.
* **`standing_wave`**: for every energy `A` and every `η` there is a wave map in the table, within `η` of a point that does not move, with the energy `A` at the time `a`, no slope then, and a velocity bounded by a number that depends on `A` and `L` only.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory RH.GravityLaw.RootIILimit

open scoped Topology ContDiff

/-! ## 1. The equation in the time -/

/-- The system for `(f, f')`. -/
def modeA (κ : ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-(κ ^ 2 * Real.exp (-2 * t))) • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem modeA_cont (κ : ℝ) : Continuous (modeA κ) := by
  have h : Continuous fun t : ℝ => (-(κ ^ 2 * Real.exp (-2 * t))) • ContinuousLinearMap.fst ℝ ℝ ℝ := (by fun_prop : Continuous fun t : ℝ => -(κ ^ 2 * Real.exp (-2 * t))).smul continuous_const
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk h)

theorem linear_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {σ τ : ℝ} {u v : ℝ → E} (hu : ∀ t ∈ Icc σ τ, HasDerivWithinAt u (A t (u t)) (Icc σ τ) t)
    (hv : ∀ t ∈ Icc σ τ, HasDerivWithinAt v (A t (v t)) (Icc σ τ) t) (h : u σ = v σ) : ∀ t ∈ Icc σ τ, u t = v t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn hA.continuousOn
  have hr : ∀ {w : ℝ → E}, (∀ t ∈ Icc σ τ, HasDerivWithinAt w (A t (w t)) (Icc σ τ) t) → ∀ t ∈ Ico σ τ, HasDerivWithinAt w (A t (w t)) (Ici t) t := fun hw t ht =>
    (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => A t x) (s := fun _ => univ) (K := ⟨max M 0, le_max_right _ _⟩)
    (fun t ht => (LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((hM t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _))).lipschitzOnWith)
    (fun t ht => (hu t ht).continuousWithinAt) (hr hu) (fun _ _ => mem_univ _) (fun t ht => (hv t ht).continuousWithinAt) (hr hv) (fun _ _ => mem_univ _) h

/-- **A linear equation has a solution for all times after `a − 1`, with a given value at `a`.** -/
theorem exists_forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (a : ℝ) (x : E) : ∃ u : ℝ → E, u a = x ∧ ∀ t, a - 1 < t → HasDerivAt u (A t (u t)) t := by
  -- back to the time `a − 1`
  obtain ⟨v, hv0, hv⟩ := exists_linear_flow (A := fun s => -A (a - s)) (σ := 0) (τ := 1) zero_le_one ((hA.comp (continuous_const.sub continuous_id)).neg.continuousOn) x
  have hback : ∀ t ∈ Icc (a - 1) a, HasDerivWithinAt (fun t => v (a - t)) (A t (v (a - t))) (Icc (a - 1) a) t := fun t ht => by
    have h1 := hv (a - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 : HasDerivWithinAt (fun t : ℝ => a - t) (-1) (Icc (a - 1) a) t := by simpa using ((hasDerivAt_id t).const_sub a).hasDerivWithinAt
    have h3 := h1.scomp t h2 fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine h3.congr_deriv ?_
    simp
  -- forward from there
  have hf := fun n : ℕ => exists_linear_flow (A := A) (σ := a - 1) (τ := a + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hA.continuousOn (v 1)
  choose u hu0 hu using hf
  have hag : ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc (a - 1) (a + n), u n t = u m t := fun n m hnm => by
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hs : Icc (a - 1) (a + (n : ℝ)) ⊆ Icc (a - 1) (a + m) := Icc_subset_Icc_right (by linarith)
    exact linear_unique hA (hu n) (fun t ht => (hu m t (hs ht)).mono hs) ((hu0 n).trans (hu0 m).symm)
  have hua : ∀ n, u n a = x := fun n => by
    have h1 := linear_unique hA (u := u n) (v := fun t => v (a - t)) (σ := a - 1) (τ := a) (fun t ht => (hu n t ⟨ht.1, by linarith [ht.2, Nat.cast_nonneg (α := ℝ) n]⟩).mono (Icc_subset_Icc_right (by linarith [Nat.cast_nonneg (α := ℝ) n]))) hback
      (by rw [hu0]; congr 1; ring) a ⟨by linarith, le_rfl⟩
    rw [h1, sub_self, hv0]
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℕ, ∀ t, t < a + c t := ⟨fun t => ⌊|t - a|⌋₊ + 1, fun t => by have := Nat.lt_floor_add_one |t - a|; push_cast; linarith [le_abs_self (t - a)]⟩
  refine ⟨fun t => u (c t) t, hua _, fun t ht => ?_⟩
  have h1 : (fun s => u (c s) s) =ᶠ[𝓝 t] u (c t) := by
    filter_upwards [Ioo_mem_nhds ht (hc t)] with s hs
    rcases le_total (c s) (c t) with h | h
    · exact hag _ _ h s ⟨hs.1.le, (hc s).le⟩
    · exact (hag _ _ h s ⟨hs.1.le, hs.2.le⟩).symm
  exact ((hu (c t) t ⟨ht.le, (hc t).le⟩).hasDerivAt (Icc_mem_nhds ht (hc t))).congr_of_eventuallyEq h1

theorem exists_mode (κ a α : ℝ) : ∃ f g : ℝ → ℝ, f a = 0 ∧ g a = α ∧ ∀ t, a - 1 < t → HasDerivAt f (g t) t ∧ HasDerivAt g (-(κ ^ 2 * Real.exp (-2 * t)) * f t) t := by
  obtain ⟨u, h0, hu⟩ := exists_forward (modeA_cont κ) a ((0 : ℝ), α)
  refine ⟨fun t => (u t).1, fun t => (u t).2, congrArg Prod.fst h0, congrArg Prod.snd h0, fun t ht => ?_⟩
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t ht), (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t ht)⟩

section mode
variable {κ a α : ℝ} {f g : ℝ → ℝ} (hf : ∀ t, a - 1 < t → HasDerivAt f (g t) t ∧ HasDerivAt g (-(κ ^ 2 * Real.exp (-2 * t)) * f t) t)
include hf

theorem mode_smooth (n : ℕ) : ContDiffOn ℝ n f (Ioi (a - 1)) ∧ ContDiffOn ℝ n g (Ioi (a - 1)) := by
  induction n with
  | zero => exact ⟨contDiffOn_zero.2 fun t ht => (hf t ht).1.continuousAt.continuousWithinAt, contDiffOn_zero.2 fun t ht => (hf t ht).2.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨⟨fun t ht => (hf t ht).1.differentiableAt.differentiableWithinAt, by simp, ih.2.congr fun t ht => (hf t ht).1.deriv⟩, ⟨fun t ht => (hf t ht).2.differentiableAt.differentiableWithinAt, by simp, ?_⟩⟩
    refine ContDiffOn.congr (f := fun t => -(κ ^ 2 * Real.exp (-2 * t)) * f t) ?_ fun t ht => (hf t ht).2.deriv
    exact ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).neg.contDiffOn).mul ih.1

/-- **The faster the ripple, the lower.** -/
theorem mode_small (hκ : 0 < κ) (h0 : f a = 0) (h1 : g a = α) {t : ℝ} (ht : a ≤ t) : |f t| ≤ |α| * Real.exp t / κ := by
  have hd : ∀ s ∈ Icc a t, HasDerivAt (fun s => g s ^ 2 + κ ^ 2 * Real.exp (-2 * s) * f s ^ 2) (-2 * (κ ^ 2 * Real.exp (-2 * s) * f s ^ 2)) s := fun s hs => by
    obtain ⟨d1, d2⟩ := hf s (by linarith [hs.1])
    have d3 : HasDerivAt (fun s : ℝ => κ ^ 2 * Real.exp (-2 * s)) (κ ^ 2 * (Real.exp (-2 * s) * -2)) s := by simpa using (((hasDerivAt_id s).const_mul (-2)).exp).const_mul (κ ^ 2)
    refine ((d2.fun_pow 2).fun_add (d3.fun_mul (d1.fun_pow 2))).congr_deriv ?_
    push_cast; ring
  have hm : AntitoneOn (fun s => g s ^ 2 + κ ^ 2 * Real.exp (-2 * s) * f s ^ 2) (Icc a t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s _ => by
      have : 0 ≤ κ ^ 2 * Real.exp (-2 * s) * f s ^ 2 := by positivity
      linarith
  have h2 := hm (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only [h0, h1] at h2
  have e1 : Real.exp (-2 * t) * Real.exp t ^ 2 = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  have h3 : (κ * f t) ^ 2 ≤ (|α| * Real.exp t) ^ 2 := by
    have h4 : κ ^ 2 * Real.exp (-2 * t) * f t ^ 2 ≤ α ^ 2 := by nlinarith [sq_nonneg (g t)]
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (Real.exp t))
    have h6 : κ ^ 2 * Real.exp (-2 * t) * f t ^ 2 * Real.exp t ^ 2 = (κ * f t) ^ 2 := by linear_combination κ ^ 2 * f t ^ 2 * e1
    rw [h6] at h5
    rw [mul_pow |α|, sq_abs]; exact h5
  have h7 := sq_le_sq.1 h3
  rw [abs_mul, abs_of_pos hκ, abs_of_nonneg (by positivity : 0 ≤ |α| * Real.exp t)] at h7
  rw [le_div_iff₀ hκ]; linarith

end mode

/-! ## 2. The wave map -/

/-- The point that does not move. -/
def still : ℂ := 1 / 4 + 2 * Complex.I

theorem still_mem : still ∈ tileC := by norm_num [still, tileC, Complex.normSq_apply]

/-- The ripple on the vertical line through that point. -/
def stand (f : ℝ → ℝ) (κ : ℝ) (r : ℝ × ℝ) : ℂ := 1 / 4 + ((2 * Real.exp (f r.1 * Real.cos (κ * r.2)) : ℝ) : ℂ) * Complex.I

theorem stand_im (f : ℝ → ℝ) (κ : ℝ) (r : ℝ × ℝ) : (stand f κ r).im = 2 * Real.exp (f r.1 * Real.cos (κ * r.2)) := by
  rw [stand, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; norm_num

theorem dt_of_slice {Z : ℝ × ℝ → ℂ} {t θ : ℝ} {d : ℂ} (hZ : DifferentiableAt ℝ Z (t, θ)) (h : HasDerivAt (fun s => Z (s, θ)) d t) : dt Z (t, θ) = d := by
  have a : HasDerivAt (fun s : ℝ => (s, θ)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
  exact (hZ.hasFDerivAt.comp_hasDerivAt t a).unique h

theorem dθ_of_slice {Z : ℝ × ℝ → ℂ} {t θ : ℝ} {d : ℂ} (hZ : DifferentiableAt ℝ Z (t, θ)) (h : HasDerivAt (fun s => Z (t, s)) d θ) : dθ Z (t, θ) = d := by
  have a : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) θ := (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
  exact (hZ.hasFDerivAt.comp_hasDerivAt θ a).unique h

section stand
variable {κ a α L : ℝ} {f g : ℝ → ℝ} (hf : ∀ t, a - 1 < t → HasDerivAt f (g t) t ∧ HasDerivAt g (-(κ ^ 2 * Real.exp (-2 * t)) * f t) t)
include hf

theorem stand_smooth {r : ℝ × ℝ} (hr : a - 1 < r.1) : ContDiffAt ℝ 3 (stand f κ) r := by
  have h1 : ContDiffAt ℝ 3 (fun r : ℝ × ℝ => f r.1) r := ((mode_smooth hf 3).1.contDiffAt (isOpen_Ioi.mem_nhds hr)).comp r contDiffAt_fst
  have h2 : ContDiffAt ℝ 3 (fun r : ℝ × ℝ => Real.cos (κ * r.2)) r := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffAt
  have h3 : ContDiffAt ℝ 3 (fun r : ℝ × ℝ => 2 * Real.exp (f r.1 * Real.cos (κ * r.2))) r := contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp r (h1.mul h2))
  exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp r h3).mul contDiffAt_const)

theorem stand_dt {t : ℝ} (ht : a - 1 < t) (θ : ℝ) : dt (stand f κ) (t, θ) = ((2 * Real.exp (f t * Real.cos (κ * θ)) * (g t * Real.cos (κ * θ)) : ℝ) : ℂ) * Complex.I := by
  refine dt_of_slice ((stand_smooth hf (r := (t, θ)) ht).differentiableAt (by norm_num)) ?_
  have h1 := ((((hf t ht).1.mul_const (Real.cos (κ * θ))).exp).const_mul 2).ofReal_comp.mul_const Complex.I
  exact (h1.const_add (1 / 4 : ℂ)).congr_deriv (by push_cast; ring)

theorem stand_dθ {t : ℝ} (ht : a - 1 < t) (θ : ℝ) : dθ (stand f κ) (t, θ) = ((2 * Real.exp (f t * Real.cos (κ * θ)) * (-(f t * κ * Real.sin (κ * θ))) : ℝ) : ℂ) * Complex.I := by
  refine dθ_of_slice ((stand_smooth hf (r := (t, θ)) ht).differentiableAt (by norm_num)) ?_
  have h0 : HasDerivAt (fun θ => Real.cos (κ * θ)) (-Real.sin (κ * θ) * κ) θ := by simpa using ((hasDerivAt_id θ).const_mul κ).cos
  have h1 := (((h0.const_mul (f t)).exp).const_mul 2).ofReal_comp.mul_const Complex.I
  exact (h1.const_add (1 / 4 : ℂ)).congr_deriv (by push_cast; ring)

/-- **The ripple solves the field equations.** -/
theorem stand_wave {k : ℕ} (hL : 0 < L) (hκ : κ = 2 * Real.pi * k / L) : IsWave L (a - 1) (stand f κ) := by
  refine ⟨fun r hr => stand_smooth hf hr, fun t x _ => ?_, fun r _ => ?_, fun r hr => ?_⟩
  · have e : κ * (x + L) = κ * x + k * (2 * Real.pi) := by rw [hκ]; field_simp
    simp only [stand, e, Real.cos_add_nat_mul_two_pi]
  · rw [stand_im]; positivity
  obtain ⟨t, θ⟩ := r
  have ht : a - 1 < t := hr
  have hopen : ∀ᶠ r : ℝ × ℝ in 𝓝 (t, θ), a - 1 < r.1 := (isOpen_lt continuous_const continuous_fst).mem_nhds ht
  have sm := stand_smooth hf (κ := κ) (r := (t, θ)) ht
  have d1 : DifferentiableAt ℝ (dt (stand f κ)) (t, θ) := ((sm.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (dθ (stand f κ)) (t, θ) := ((sm.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have c0 : HasDerivAt (fun θ => Real.cos (κ * θ)) (-Real.sin (κ * θ) * κ) θ := by simpa using ((hasDerivAt_id θ).const_mul κ).cos
  have s0 : HasDerivAt (fun θ => Real.sin (κ * θ)) (Real.cos (κ * θ) * κ) θ := by simpa using ((hasDerivAt_id θ).const_mul κ).sin
  have e1 : dt (dt (stand f κ)) (t, θ) = ((2 * Real.exp (f t * Real.cos (κ * θ)) * ((g t * Real.cos (κ * θ)) ^ 2 - κ ^ 2 * Real.exp (-2 * t) * f t * Real.cos (κ * θ)) : ℝ) : ℂ) * Complex.I := by
    refine dt_of_slice d1 ?_
    have h1 := (((((hf t ht).1.mul_const (Real.cos (κ * θ))).exp).const_mul 2).fun_mul ((hf t ht).2.mul_const (Real.cos (κ * θ)))).ofReal_comp.mul_const Complex.I
    refine (h1.congr_deriv (congrArg (fun x : ℝ => (x : ℂ) * Complex.I) (by ring))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using stand_dt hf hs θ
  have e2 : dθ (dθ (stand f κ)) (t, θ) = ((2 * Real.exp (f t * Real.cos (κ * θ)) * ((f t * κ * Real.sin (κ * θ)) ^ 2 - κ ^ 2 * f t * Real.cos (κ * θ)) : ℝ) : ℂ) * Complex.I := by
    refine dθ_of_slice d2 ?_
    have h1 := ((((c0.const_mul (f t)).exp).const_mul 2).fun_mul ((s0.const_mul (f t * κ)).neg)).ofReal_comp.mul_const Complex.I
    refine (h1.congr_deriv (congrArg (fun x : ℝ => (x : ℂ) * Complex.I) (by simp only [Pi.neg_apply]; ring))).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact stand_dθ hf ht s
  have im : (stand f κ (t, θ)).im = 2 * Real.exp (f t * Real.cos (κ * θ)) := stand_im f κ (t, θ)
  have ex : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e1, e2, stand_dt hf ht, stand_dθ hf ht, im, ex]
  have hy : ((Real.exp (f t * Real.cos (κ * θ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have e0 : (Real.exp (-(t, θ).1) : ℂ) = ((Real.exp (-t) : ℝ) : ℂ) := by norm_cast
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_exp] at hy ⊢
  field_simp
  ring_nf
  simp only [hI, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, hI]; ring]
  ring

end stand

/-! ## 3. The energy -/

theorem int_cos_sq {L : ℝ} (hL : 0 < L) (k : ℕ) : ∫ θ in (0 : ℝ)..L, Real.cos (2 * Real.pi * (k + 1 : ℕ) / L * θ) ^ 2 = L / 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * Real.pi * (k + 1 : ℕ) / L := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; have := Real.pi_pos; positivity
  have hd : ∀ θ ∈ uIcc 0 L, HasDerivAt (fun θ => θ / 2 + Real.sin (2 * κ * θ) / (4 * κ)) (Real.cos (κ * θ) ^ 2) θ := fun θ _ => by
    have h1 : HasDerivAt (fun θ => Real.sin (2 * κ * θ)) (Real.cos (2 * κ * θ) * (2 * κ)) θ := by simpa using ((hasDerivAt_id θ).const_mul (2 * κ)).sin
    refine (((hasDerivAt_id θ).div_const 2).add (h1.div_const (4 * κ))).congr_deriv ?_
    rw [mul_assoc 2 κ θ, Real.cos_two_mul]; field_simp; ring
  rw [← hκ, intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun θ => Real.cos (κ * θ) ^ 2).intervalIntegrable _ _)]
  have e : 2 * κ * L = ((4 * (k + 1) : ℕ) : ℝ) * Real.pi := by rw [hκ]; push_cast; field_simp; ring
  rw [e, Real.sin_nat_mul_pi]; simp

/-- **Ripples of a given energy, as low as we like**, on a universe that stands still. -/
theorem standing_wave {L : ℝ} (hL : 0 < L) (a b : ℝ) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) : ∃ Z : ℝ × ℝ → ℂ, IsWave L (a - 1) Z ∧ (∀ r, 0 < (Z r).im) ∧ (∀ t ∈ Icc a b, ∀ θ, ‖Z (t, θ) - still‖ ≤ η) ∧ waveE L Z a = A ∧
    (∀ θ, Z (a, θ) = still) ∧ ∀ θ, ‖dt Z (a, θ)‖ ≤ 2 * √(4 * A / L) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = √(4 * A / L) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ Real.sqrt_nonneg _
  have hα2 : α ^ 2 = 4 * A / L := by rw [hα]; exact Real.sq_sqrt (by positivity)
  obtain ⟨ε, hε0, hε1, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 4 * ε ≤ η := ⟨min 1 (η / 4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (η / 4)]⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (α * Real.exp b * L / (2 * Real.pi * ε))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * Real.pi * (k + 1 : ℕ) / L := ⟨_, rfl⟩
  have hpi := Real.pi_pos
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hsmall : α * Real.exp b / κ ≤ ε := by
    rw [div_le_iff₀ (by positivity)] at hk
    rw [div_le_iff₀ hκ0, hκ, mul_div_assoc', le_div_iff₀ hL]
    push_cast
    have : 0 < ε * (2 * Real.pi) := by positivity
    nlinarith
  obtain ⟨f, g, f0, g0, hf⟩ := exists_mode κ a α
  have hW := stand_wave hf (k := k + 1) hL hκ
  have ha1 : a - 1 < a := by linarith
  have hat : ∀ θ, stand f κ (a, θ) = still := fun θ => by simp [stand, f0, still]
  refine ⟨stand f κ, hW, fun r => by rw [stand_im]; positivity, fun t ht θ => ?_, ?_, hat, fun θ => ?_⟩
  · have h1 := mode_small hf hκ0 f0 g0 ht.1
    rw [abs_of_nonneg hα0] at h1
    have h2 : |f t * Real.cos (κ * θ)| ≤ ε := by
      rw [abs_mul]
      calc _ ≤ α * Real.exp t / κ * 1 := mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ α * Real.exp b / κ := by rw [mul_one]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht.2) hα0) hκ0.le
        _ ≤ ε := hsmall
    have h3 := Real.abs_exp_sub_one_le (h2.trans hε1)
    have e : stand f κ (t, θ) - still = ((2 * (Real.exp (f t * Real.cos (κ * θ)) - 1) : ℝ) : ℂ) * Complex.I := by rw [stand, still]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    linarith
  · have e : ∀ θ, pair (stand f κ (a, θ)) (dt (stand f κ) (a, θ)) (dt (stand f κ) (a, θ)) + Real.exp (-2 * a) * pair (stand f κ (a, θ)) (dθ (stand f κ) (a, θ)) (dθ (stand f κ) (a, θ)) = α ^ 2 * Real.cos (κ * θ) ^ 2 := fun θ => by
      have im : still.im = 2 := by simp [still]
      rw [hat, stand_dt hf ha1, stand_dθ hf ha1, f0, g0, Along.pair_eq, Along.pair_eq, im]
      simp only [zero_mul, Real.exp_zero, mul_one, neg_zero, mul_zero, Complex.ofReal_zero, Complex.zero_re, Complex.zero_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
      ring
    rw [waveE, intervalIntegral.integral_congr fun θ _ => e θ, intervalIntegral.integral_const_mul, hκ, int_cos_sq hL, hα2]
    field_simp; ring
  · rw [stand_dt hf ha1, f0, g0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one, abs_mul, abs_of_pos two_pos, abs_mul, abs_of_nonneg hα0, ← hα]
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (κ * θ)) hα0
    linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.stand_wave
#print axioms RH.GravityLaw.EinsteinLimit.standing_wave
