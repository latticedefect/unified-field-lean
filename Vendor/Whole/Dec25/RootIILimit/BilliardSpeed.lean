import Vendor.Whole.Dec25.RootIILimit.BilliardCut
import Vendor.Whole.Dec25.RootIILimit.BilliardDecouple

/-!
# The speed of signals on the Gowdy lattices, with the coupling not cut, and the ceiling it puts on the renormalisation

`BilliardCut.act_cut_close` with the cut `κ = 6 log (n + 1)`, and the speed bound of `CausalCone.lean` for the cut lattices.

* **`commutator_tendsto`**: the commutators of insertions of the lattices of the tree tend to `0` for supports farther apart than `3D`, as soon as
  `36 log² (n + 1)/(ħ Z ħ n) · |e^{−2τ} − e^{−2σ}| ≤ D` for the lattices considered.
* **`gowdy_speed`**: so if `ħ Z ħ n ≥ c log² (n + 1)`, the lattices of the tree have light cones of finite width `(108/c) |e^{−2τ} − e^{−2σ}|`, uniform in the number of points. For
  a bounded `Z` the width of this bound grows like `log² n`, and nothing uniform is proved.
* **`signal_ceiling`**: `LatticeSignal` (the field `signal` of `CoreInputs'`) forces `ħ Z ħ n ≤ K log² (n + 1)` for all large `n`. **`clauses_ceiling`**: the same from `GowdyField.Clauses` for
  a limit field, along its lattices. So `Renormalised'`, which puts no bound on `Z` at a fixed `ħ`, allows factors that no limit with the clauses can have.
* **`growth_excludes_signal`, `zGrow_fields`**: the factors of `BilliardDecouple.lean`, for which `billiards` is proved, satisfy `causal` and `billiards` and **fail** `signal`: every family of
  limits of those lattices fails the clauses, and `ClassicalOfLimits` holds for them because there is nothing to check (`zGrow_classical_vacuous`).
* **`no_uniform_wave_time`**: with `signal`, no time of decoupling serves for all numbers of points for the products of waves of `WaveExcess`, for **every** `Z`. `no_uniform_time` asked for a
  bounded `ħ Z`.

Two other modules of the same day have weaker ceilings by another way, the gap at coupling `0`: `SliceNumbers.signal_bound`, `(ħZ)² ≤ C (n + 1)`, and `SeedCollapse.renormalisation_small`, from the
evolution clause; and `SeedFast.fast_billiards` has the decoupling for `(n + 1)³/(ħZ) → 0`. In exchange they show that beyond their thresholds the fields become numbers, which is not shown here.

The bound holds for any insertions with `Slope`; the table enters through its cusp, which makes the distance a logarithm of the height.

Used by name: `cut_commutator`, `act_commutator`, `steps`, `tendsto_bound`, `exists_gowdyCut`, `cutCone_eq` (`CausalCone.lean`), `act_cut_close` (`BilliardCut.lean`), `commute_iff`
(`CausalClause.lean`), `growth_of_wave_uniform`, `uniformDecoupling_of_growth` (`BilliardDecouple.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real

variable {L : ℝ} (T : WaveSystem ℕ)

/-! ## 1. The cut lattices with a cut that depends on the number of points -/

/-- The bound of the commutator on `n + 1` points when the strength is `D`. -/
def commB (L D : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * (2 * ((D * (n + 1) / L) ^ steps L D n / (steps L D n).factorial))

theorem commB_nonneg (hL : 0 < L) {D : ℝ} (hD : 0 ≤ D) (n : ℕ) : 0 ≤ commB L D n := by unfold commB; positivity

section one

variable {Z : ℝ → ℕ → ℝ} {ħ κ : ℝ} {n : ℕ} {W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

theorem gowdyCut_comm_aux (hL : 0 < L) (hn : 0 < ħ * Z ħ n) (hW : IsGowdyCut L T Z ħ κ n W) (A : ℝ → ℕ → ℕ → Obs) (v u : ℕ) (h k : Test L) {τ σ D : ℝ}
    (hD0 : 0 ≤ D) (hτ : σ ≤ τ) (hD : κ ^ 2 / (ħ * Z ħ n) * |Real.exp (-2 * τ) - Real.exp (-2 * σ)| ≤ D) (hA : Apart h k (3 * D)) (y : HN (n + 1)) :
    ‖latU n A W (τ, v, h) (latU n A W (σ, u, k) y) - latU n A W (σ, u, k) (latU n A W (τ, v, h) y)‖ ≤ commB L D n * ‖y‖ := by
  refine (act_commutator hW.refl hW.comp A v u h k τ σ y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hΛ : ∀ t, HasDerivAt (fun t => -(κ ^ 2 * ((n : ℝ) + 1) / (L * (ħ * Z ħ n))) * Real.exp (-2 * t))
      (4 * κ ^ 2 * (rate L (gRen Z ħ) (cCl ħ) n t * eps (gRen Z ħ) n t)) t := fun t => by
    refine ((((hasDerivAt_id t).const_mul (-2)).exp).const_mul (-(κ ^ 2 * ((n : ℝ) + 1) / (L * (ħ * Z ħ n))))).congr_deriv ?_
    rw [gRen_rate n hn hL, gRen_eps n hn.le]
    have := hn.ne'
    generalize ħ * Z ħ n = y at this ⊢
    simp only [id]
    field_simp
    ring
  refine (cut_commutator T hL (gRen_data n hn hL).2.2 (fun t => by rw [gRen_rate n hn hL]; positivity) (gRen_data n hn hL).1 (gRen_data n hn hL).2.1
    (fun t => eps_nonneg _ n t) (continuous_shift T n hn hL) hW hΛ (A τ) (A σ) v u hA (p := steps L D n) (fun q hq => ?_) hτ).trans ?_
  · have h1 : (q : ℝ) ≤ 3 * D * (n + 1) / L := by
      have h2 : q ≤ ⌊3 * D * (n + 1) / L⌋₊ := Nat.lt_succ_iff.1 hq
      exact (Nat.le_floor_iff (by positivity)).1 h2
    calc (q : ℝ) * (L / (n + 1)) ≤ 3 * D * (n + 1) / L * (L / (n + 1)) := by gcongr
      _ = _ := by field_simp
  · have h1 : Real.exp (-2 * τ) ≤ Real.exp (-2 * σ) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonpos (sub_nonpos.2 h1)] at hD
    have e : -(κ ^ 2 * ((n : ℝ) + 1) / (L * (ħ * Z ħ n))) * Real.exp (-2 * τ) - -(κ ^ 2 * ((n : ℝ) + 1) / (L * (ħ * Z ħ n))) * Real.exp (-2 * σ) =
        κ ^ 2 / (ħ * Z ħ n) * -(Real.exp (-2 * τ) - Real.exp (-2 * σ)) * (n + 1) / L := by
      have := hn.ne'
      generalize ħ * Z ħ n = y at this ⊢
      field_simp
      ring
    rw [e, commB]
    have h2 := sub_nonneg.2 h1
    have h3 : 0 ≤ κ ^ 2 / (ħ * Z ħ n) * -(Real.exp (-2 * τ) - Real.exp (-2 * σ)) * (n + 1) / L := by
      rw [neg_sub]; positivity
    gcongr

/-- **The commutator of two insertions of one cut lattice**, for the times in any order. -/
theorem gowdyCut_comm (hL : 0 < L) (hn : 0 < ħ * Z ħ n) (hW : IsGowdyCut L T Z ħ κ n W) (A : ℝ → ℕ → ℕ → Obs) (v u : ℕ) (h k : Test L) {τ σ D : ℝ}
    (hD0 : 0 ≤ D) (hD : κ ^ 2 / (ħ * Z ħ n) * |Real.exp (-2 * τ) - Real.exp (-2 * σ)| ≤ D) (hA : Apart h k (3 * D)) (y : HN (n + 1)) :
    ‖latU n A W (τ, v, h) (latU n A W (σ, u, k) y) - latU n A W (σ, u, k) (latU n A W (τ, v, h) y)‖ ≤ commB L D n * ‖y‖ := by
  rcases le_total σ τ with hτ | hτ
  · exact gowdyCut_comm_aux T hL hn hW A v u h k hD0 hτ hD hA y
  · rw [norm_sub_rev]
    exact gowdyCut_comm_aux T hL hn hW A u v k h hD0 hτ (by rwa [abs_sub_comm]) (fun x y h1 h2 => by rw [circDist_comm]; exact hA y x h2 h1) y

end one

/-! ## 2. The lattices of the tree -/

/-- The cut, `6 log (n + 1)`. -/
def logCut (n : ℕ) : ℝ := 6 * Real.log ((n : ℝ) + 1)

theorem log_nonneg' (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The square of the logarithm is at most four times the number. -/
theorem log_sq_le (n : ℕ) : Real.log ((n : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : Real.log ((n : ℝ) + 1) ≤ 2 * √((n : ℝ) + 1) := by
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN)
    rw [Real.log_sqrt hN.le] at h2
    linarith
  calc _ ≤ (2 * √((n : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (log_nonneg' n) h1 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hN.le]; norm_num

theorem left_logCut (n : ℕ) : left n (logCut n) ≤ 1 / √((n : ℝ) + 1) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : Real.exp (-|logCut n| / 2) = 1 / ((n : ℝ) + 1) ^ 3 := by
    have h0 : 0 ≤ logCut n := mul_nonneg (by norm_num) (log_nonneg' n)
    rw [abs_of_nonneg h0, logCut, show -(6 * Real.log ((n : ℝ) + 1)) / 2 = -(((3 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN, one_div]
  have h2 : √((n : ℝ) + 1) * √((n : ℝ) + 1) = (n : ℝ) + 1 := Real.mul_self_sqrt hN.le
  have h3 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 hN
  rw [left, h1, le_div_iff₀ h3]
  refine le_of_eq ?_
  calc _ = ((n : ℝ) + 1) ^ 2 * (√((n : ℝ) + 1) * √((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1) ^ 3) := by ring
    _ = 1 := by rw [h2]; field_simp

theorem tendsto_left : Tendsto (fun n : ℕ => √(left n (logCut n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 / √((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  have h2 := squeeze_zero (fun n => left_nonneg n (logCut n)) left_logCut h1
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rwa [Real.sqrt_zero] at h3

section lattices

variable {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hz : 0 < z) (hL : 0 < L) {S : Set ℕ} (hn : ∀ n ∈ S, z ≤ ħ * Z ħ n) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {A : ℝ → ℕ → ℕ → Obs} (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v))
include hz hL hn hV hA

/-- **The commutators of the lattices of the tree**, along any family of lattices. -/
theorem commutator_tendsto {l : Filter ℕ} (hl : l ≤ atTop) (hS : ∀ᶠ n in l, n ∈ S) (v u : ℕ) (h k : Test L) {τ σ D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ᶠ n in l, logCut n ^ 2 / (ħ * Z ħ n) * |Real.exp (-2 * τ) - Real.exp (-2 * σ)| ≤ D) (hAp : Apart h k (3 * D)) (w w' : List (Insertion L)) :
    Tendsto (fun n => ⟪act n A (V n) (vac0 T (gRen Z ħ) n ()) w, act n A (V n) (vac0 T (gRen Z ħ) n ()) ((τ, v, h) :: (σ, u, k) :: w') -
      act n A (V n) (vac0 T (gRen Z ħ) n ()) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) l (𝓝 0) := by
  obtain ⟨C₁, h10, h1⟩ := act_cut_close T hz hL hn hV hA w
  obtain ⟨C₂, h20, h2⟩ := act_cut_close T hz hL hn hV hA ((τ, v, h) :: (σ, u, k) :: w')
  obtain ⟨C₃, h30, h3⟩ := act_cut_close T hz hL hn hV hA ((σ, u, k) :: (τ, v, h) :: w')
  have hlim : Tendsto (fun n => (2 * C₁ + C₂ + C₃) * √(left n (logCut n)) + commB L D n) l (𝓝 0) := by
    have := ((tendsto_left.const_mul (2 * C₁ + C₂ + C₃)).add (tendsto_bound hL hD0)).mono_left hl
    simpa [commB] using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hS, hD] with n hnS hDn
  have hn0 := hz.trans_le (hn n hnS)
  obtain ⟨W, hW⟩ := exists_gowdyCut T n hn0 hL (logCut n)
  have a := h1 n hnS _ W hW
  have b := h2 n hnS _ W hW
  have c := h3 n hnS _ W hW
  set ω := vac0 T (gRen Z ħ) n ()
  have nω : ‖ω‖ = 1 := norm_vac _ _ _
  set x := act n A (V n) ω w
  set x' := act n A W ω w
  set p := act n A (V n) ω ((τ, v, h) :: (σ, u, k) :: w')
  set p' := act n A W ω ((τ, v, h) :: (σ, u, k) :: w')
  set q := act n A (V n) ω ((σ, u, k) :: (τ, v, h) :: w')
  set q' := act n A W ω ((σ, u, k) :: (τ, v, h) :: w')
  have nx' : ‖x'‖ = 1 := (norm_act _ _ _ _ _).trans nω
  have np : ‖p‖ = 1 := (norm_act _ _ _ _ _).trans nω
  have nq : ‖q‖ = 1 := (norm_act _ _ _ _ _).trans nω
  have d : ‖p' - q'‖ ≤ commB L D n := by
    have := gowdyCut_comm T hL hn0 hW A v u h k hD0 hDn hAp (act n A W ω w')
    rw [norm_act, nω, mul_one] at this
    exact this
  have e : ⟪x, p - q⟫_ℂ = ⟪x - x', p - q⟫_ℂ + ⟪x', (p - p') - (q - q')⟫_ℂ + ⟪x', p' - q'⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [e]
  have f1 : ‖⟪x - x', p - q⟫_ℂ‖ ≤ C₁ * √(left n (logCut n)) * 2 :=
    (norm_inner_le_norm _ _).trans (mul_le_mul a ((norm_sub_le _ _).trans (by rw [np, nq]; norm_num)) (norm_nonneg _) (by positivity))
  have f2 : ‖⟪x', (p - p') - (q - q')⟫_ℂ‖ ≤ C₂ * √(left n (logCut n)) + C₃ * √(left n (logCut n)) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [nx', one_mul]
    exact (norm_sub_le _ _).trans (add_le_add b c)
  have f3 : ‖⟪x', p' - q'⟫_ℂ‖ ≤ commB L D n := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [nx', one_mul]; exact d
  refine norm_add₃_le.trans ?_
  linarith

end lattices

/-- The exponentials of twice the times are the light cone times the sum of the lapses. -/
theorem exp_two_eq (τ σ : ℝ) : |Real.exp (-2 * τ) - Real.exp (-2 * σ)| = (Real.exp (-τ) + Real.exp (-σ)) * GowdyField.cone τ σ := by
  have h : Real.exp (-2 * τ) - Real.exp (-2 * σ) = (Real.exp (-τ) + Real.exp (-σ)) * (Real.exp (-τ) - Real.exp (-σ)) := by
    rw [show -2 * τ = -τ + -τ by ring, show -2 * σ = -σ + -σ by ring, Real.exp_add, Real.exp_add]; ring
  rw [h, abs_mul, abs_of_pos (by positivity), GowdyField.cone]

section speed

variable {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hL : 0 < L) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {A : ℝ → ℕ → ℕ → Obs} (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v))
include hL hV hA

/-- **A finite speed, uniform in the number of points, for the lattices of the tree**, with nothing cut, when the factor of the coupling is at least a multiple of `log² (n + 1)`. -/
theorem gowdy_speed (hz : 0 < z) (hn : ∀ n, z ≤ ħ * Z ħ n) {c : ℝ} (hc : 0 < c) (hG : ∀ n : ℕ, c * Real.log ((n : ℝ) + 1) ^ 2 ≤ ħ * Z ħ n) :
    LatticeCausalCone L A V (fun n => vac0 T (gRen Z ħ) n ()) fun τ σ => 3 * (36 / c * |Real.exp (-2 * τ) - Real.exp (-2 * σ)|) := fun v u h k τ σ hAp w w' => by
  refine commutator_tendsto T hz hL (S := univ) (fun n _ => hn n) hV hA le_rfl (Eventually.of_forall fun _ => mem_univ _) v u h k (by positivity) (Eventually.of_forall fun n => ?_) hAp w w'
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_div_iff₀ (hz.trans_le (hn n)) hc, logCut]
  nlinarith [hG n]

/-- Along lattices whose factor is large against `log² (n + 1)`, the commutators at the times `τ`, `σ` vanish in the limit beyond `q` times the light cone. -/
theorem commutator_slow {q K τ σ : ℝ} (hq : 0 < q) (hK : 0 < K) (hKq : 108 * (Real.exp (-τ) + Real.exp (-σ)) ≤ q * K) {l : Filter ℕ} (hl : l ≤ atTop)
    (hG : ∀ᶠ n : ℕ in l, K * Real.log ((n : ℝ) + 1) ^ 2 ≤ ħ * Z ħ n) (v u : ℕ) (h k : Test L) (hAp : Apart h k (q * GowdyField.cone τ σ)) (w w' : List (Insertion L)) :
    Tendsto (fun n => ⟪act n A (V n) (vac0 T (gRen Z ħ) n ()) w, act n A (V n) (vac0 T (gRen Z ħ) n ()) ((τ, v, h) :: (σ, u, k) :: w') -
      act n A (V n) (vac0 T (gRen Z ħ) n ()) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) l (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : ∀ n : ℕ, 1 ≤ n → Real.log 2 ≤ Real.log ((n : ℝ) + 1) := fun n hn => Real.log_le_log (by norm_num) (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hcone : 0 ≤ GowdyField.cone τ σ := abs_nonneg _
  refine commutator_tendsto T (z := K * Real.log 2 ^ 2) (by positivity) hL (S := {n | 1 ≤ n ∧ K * Real.log ((n : ℝ) + 1) ^ 2 ≤ ħ * Z ħ n}) (fun n hS => ?_) hV hA hl
    ((Filter.Eventually.filter_mono hl (eventually_ge_atTop 1)).and hG) v u h k (D := q * GowdyField.cone τ σ / 3) (by positivity) ?_ (by rwa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]) w w'
  · refine le_trans ?_ hS.2
    have := h2 n hS.1
    gcongr
  · filter_upwards [hl (eventually_ge_atTop 1), hG] with n h1 h3
    have h4 := hl2.trans_le (h2 n h1)
    have h5 : 0 < ħ * Z ħ n := lt_of_lt_of_le (by positivity) h3
    have h6 : logCut n ^ 2 / (ħ * Z ħ n) ≤ 36 / K := by
      rw [div_le_div_iff₀ h5 hK, logCut]
      nlinarith
    rw [exp_two_eq]
    calc _ ≤ 36 / K * ((Real.exp (-τ) + Real.exp (-σ)) * GowdyField.cone τ σ) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (108 * (Real.exp (-τ) + Real.exp (-σ))) / K * GowdyField.cone τ σ / 3 := by ring
      _ ≤ q * K / K * GowdyField.cone τ σ / 3 := by gcongr
      _ = _ := by rw [mul_div_cancel_right₀ _ hK.ne']

/-- **The clause `signal` puts a ceiling on the renormalisation.** -/
theorem signal_ceiling (H : LatticeSignal L A V fun n => vac0 T (gRen Z ħ) n ()) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ħ * Z ħ n ≤ K * Real.log ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨v, u, h, k, τ, σ, hAp, w, w', γ, hγ, h1⟩ := H (1 / 2) (by norm_num) (by norm_num)
  refine ⟨216 * (Real.exp (-τ) + Real.exp (-σ)), by positivity, ?_⟩
  by_contra hc
  have hf : ∃ᶠ n : ℕ in atTop, n ∈ {n : ℕ | 216 * (Real.exp (-τ) + Real.exp (-σ)) * Real.log ((n : ℝ) + 1) ^ 2 ≤ ħ * Z ħ n} :=
    (not_eventually.1 hc).mono fun n hn => (not_le.1 hn).le
  have := frequently_mem_iff_neBot.1 hf
  have h2 := (commutator_slow T hL hV hA (q := 1 / 2) (by norm_num) (by positivity) (by linarith) (l := atTop ⊓ 𝓟 {n : ℕ | 216 * (Real.exp (-τ) + Real.exp (-σ)) *
    Real.log ((n : ℝ) + 1) ^ 2 ≤ ħ * Z ħ n}) inf_le_left (mem_inf_of_right (mem_principal_self _)) v u h k hAp w w').norm
  rw [norm_zero] at h2
  exact absurd (ge_of_tendsto h2 (h1.filter_mono inf_le_left)) (not_le.2 hγ)

/-- **The same from the clauses of a limit field**, along the lattices of the limit. -/
theorem clauses_ceiling {Q : GowdyField L} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hQ : Q.IsLimit T (gRen Z ħ) A V r) (hcl : Q.Clauses) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ħ * Z ħ (r n) ≤ K * Real.log ((r n : ℝ) + 1) ^ 2 := by
  obtain ⟨v, u, h, k, τ, σ, hAp, hne⟩ := hcl.signal (1 / 2) (by norm_num) (by norm_num)
  refine ⟨216 * (Real.exp (-τ) + Real.exp (-σ)), by positivity, ?_⟩
  by_contra hc
  obtain ⟨s, hs, hG⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
  refine hne ((commute_iff (r := r ∘ s) (fun w w' => (hQ w w').comp hs.tendsto_atTop) hcl.cyclic v u h k τ σ).2 fun w w' => ?_)
  have h2 := commutator_slow T hL hV hA (q := 1 / 2) (K := 216 * (Real.exp (-τ) + Real.exp (-σ))) (by norm_num) (by positivity) (by linarith) (l := map (r ∘ s) atTop) (hr.comp hs.tendsto_atTop)
    (eventually_map.2 (Eventually.of_forall fun n => (not_le.1 (hG n)).le)) v u h k hAp w w'
  exact tendsto_map'_iff.1 h2

omit hL hV hA in
/-- A quadratic growth is above every ceiling of `signal_ceiling`. -/
theorem not_ceiling {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (h1 : ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) + 1) ^ 2 ≤ ħ * Z ħ n)
    (h2 : ∀ᶠ n : ℕ in atTop, ħ * Z ħ n ≤ K * Real.log ((n : ℝ) + 1) ^ 2) : False := by
  obtain ⟨n, a, b, d⟩ := (h1.and (h2.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (4 * K / c)))).exists
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hc] at d
  have e := mul_le_mul_of_nonneg_left (log_sq_le n) hK.le
  nlinarith

/-- **The growth for which `billiards` is proved excludes `signal`.** -/
theorem growth_excludes_signal {K : ℝ} (hK : 0 < K) (hG : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) ≤ K * (ħ * Z ħ n)) :
    ¬ LatticeSignal L A V fun n => vac0 T (gRen Z ħ) n () := fun H => by
  obtain ⟨K', hK', h1⟩ := signal_ceiling T hL hV hA H
  refine not_ceiling (c := 1 / K) (by positivity) hK' (Eventually.of_forall fun n => ?_) h1
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 hN)
  rw [one_div, inv_mul_le_iff₀ hK]
  exact h2.trans (hG n)

/-- **With `signal`, no time of decoupling serves for all numbers of points, for the products of waves of `WaveExcess`**, whatever the renormalisation. -/
theorem no_uniform_wave_time (hn : ∀ n, 0 < ħ * Z ħ n) (H : LatticeSignal L A V fun n => vac0 T (gRen Z ħ) n ()) {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M)
    {J J₀ : ∀ n, Fin (n + 1) → ℕ} (E : WaveExcess T γ M J J₀) {η : ℝ} (hη : 0 < η) (hη' : η ≤ γ / (2 * M)) :
    ¬ ∃ T0 : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ, 0 ≤ s →
      ‖V n (T0 + s) T0 (T.waveBasis (n + 1) (J n)) - freeFlow T n (freeRate L Z ħ n) s (T.waveBasis (n + 1) (J n))‖ ≤ η := by
  rintro ⟨T0, h0⟩
  obtain ⟨K, hK, h1⟩ := signal_ceiling T hL hV hA H
  exact not_ceiling (by positivity) hK (growth_of_wave_uniform T hL hn hV hγ hM E hη hη' h0) h1

end speed

/-! ## 3. The factor `zGrow` -/

section zgrow

variable {ħ : ℝ} (hħ : 0 < ħ) (hL : 0 < L) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : ∀ n, IsLatticeFlow T L (gRen zGrow ħ) (cCl ħ) n (V n)) {A : ℝ → ℕ → ℕ → Obs} (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v))
include hħ hL hV hA

/-- **For the factor `zGrow` the lattices satisfy `causal` and `billiards` and fail `signal`.** -/
theorem zGrow_fields : LatticeCausal L A V (fun n => vac0 T (gRen zGrow ħ) n ()) ∧ UniformDecoupling T L (gRen zGrow ħ) A V (freeRate L zGrow ħ) ∧
    ¬ LatticeSignal L A V fun n => vac0 T (gRen zGrow ħ) n () := by
  have hz : ∀ n, ħ ≤ ħ * zGrow ħ n := fun n => by
    have : 0 ≤ ħ * ((n : ℝ) + 1) ^ 3 := by positivity
    exact le_mul_of_one_le_right hħ.le (by unfold zGrow; linarith)
  refine ⟨fun v u h k τ σ hAp w w' => ?_, uniformDecoupling_of_growth T hħ hL hz hV hA (K := 1 / ħ ^ 2) (by positivity) (zGrow_growth hħ),
    growth_excludes_signal T hL hV hA (K := 1 / ħ ^ 2) (by positivity) (zGrow_growth hħ)⟩
  refine commutator_slow T hL hV hA (q := 1) (K := 108 * (Real.exp (-τ) + Real.exp (-σ))) one_pos (by positivity) (by rw [one_mul]) le_rfl ?_ v u h k (by rwa [one_mul]) w w'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * (108 * (Real.exp (-τ) + Real.exp (-σ))) / ħ ^ 2)] with n hn
  have hK : 0 < 108 * (Real.exp (-τ) + Real.exp (-σ)) := by positivity
  set K := 108 * (Real.exp (-τ) + Real.exp (-σ))
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_le_iff₀ (by positivity)] at hn
  have h1 : 4 * K ≤ ħ ^ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ħ, mul_nonneg (sq_nonneg ħ) (mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hN))]
  calc _ ≤ K * (4 * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left (log_sq_le n) hK.le
    _ = 4 * K * ((n : ℝ) + 1) := by ring
    _ ≤ ħ ^ 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) := by gcongr
    _ ≤ _ := by unfold zGrow; nlinarith

/-- No limit of these lattices has the clauses. -/
theorem zGrow_no_clauses {Q : GowdyField L} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hQ : Q.IsLimit T (gRen zGrow ħ) A V r) : ¬ Q.Clauses := fun hcl => by
  obtain ⟨K, hK, h1⟩ := clauses_ceiling T hL hV hA hr hQ hcl
  obtain ⟨n, a, b⟩ := (h1.and (hr.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (4 * K / ħ ^ 2)))).exists
  have hN : (1 : ℝ) ≤ (r n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (r n)]
  rw [div_lt_iff₀ (by positivity)] at b
  have h2 := mul_le_mul_of_nonneg_left (log_sq_le (r n)) hK.le
  have h3 : ħ ^ 2 * ((r n : ℝ) + 1) ^ 3 ≤ ħ * zGrow ħ (r n) := by unfold zGrow; nlinarith
  have h4 : 4 * K * ((r n : ℝ) + 1) < ħ ^ 2 * ((r n : ℝ) + 1) * ((r n : ℝ) + 1) := by
    refine mul_lt_mul_of_pos_right ?_ (by linarith)
    nlinarith [sq_nonneg ħ]
  have h5 : ħ ^ 2 * ((r n : ℝ) + 1) * ((r n : ℝ) + 1) ≤ ħ ^ 2 * ((r n : ℝ) + 1) ^ 3 := by
    have : ((r n : ℝ) + 1) ^ 2 ≤ ((r n : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hN (by norm_num)
    nlinarith [sq_nonneg ħ]
  linarith

end zgrow

/-- **`ClassicalOfLimits` holds for the factor `zGrow` because no family of limits has the clauses**: the definition is met with nothing to check. -/
theorem zGrow_classical_vacuous (hL : 0 < L) (f : ℕ → Obs) (hs : ∀ v, ∃ C, Slope C (f v)) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen zGrow ħ) (cCl ħ) n (V ħ n)) : ClassicalOfLimits T L f zGrow (fun _ _ => f) V := fun Q hQ => by
  obtain ⟨r, hr, h1, h2⟩ := hQ 1 one_pos
  have hA : ∀ (τ : ℝ) (v : ℕ), ∃ C, ∀ n, Slope C ((fun (_ : ℝ) (_ : ℕ) => f) τ n v) := fun _ v => (hs v).imp fun _ h _ => h
  have h3 := zGrow_no_clauses T (ħ := 1) one_pos hL (V := V 1) (hV 1 one_pos) (A := fun _ _ => f) hA hr.tendsto_atTop h1
  exact (h3 h2).elim

/-! ## 4. The ceiling for the statement of the root -/

/-- **Every renormalisation for which the lattices satisfy the core of the repaired statement is `O(log² n)`** at every `ħ`, when the insertions have `Slope` uniformly in `n`. -/
theorem core_ceiling (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
    {A : ℕ → ℕ → Obs} (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L (gRen Z ħ) (fun _ => A) V (freeRate L Z ħ) θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ħ * Z ħ n ≤ K * Real.log ((n : ℝ) + 1) ^ 2 :=
  signal_ceiling T hL hV (fun _ => hA) I.signal

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.commutator_tendsto
#print axioms RH.GravityLaw.RootIILimit.gowdy_speed
#print axioms RH.GravityLaw.RootIILimit.signal_ceiling
#print axioms RH.GravityLaw.RootIILimit.clauses_ceiling
#print axioms RH.GravityLaw.RootIILimit.growth_excludes_signal
#print axioms RH.GravityLaw.RootIILimit.no_uniform_wave_time
#print axioms RH.GravityLaw.RootIILimit.zGrow_fields
#print axioms RH.GravityLaw.RootIILimit.zGrow_no_clauses
#print axioms RH.GravityLaw.RootIILimit.zGrow_classical_vacuous
#print axioms RH.GravityLaw.RootIILimit.core_ceiling
