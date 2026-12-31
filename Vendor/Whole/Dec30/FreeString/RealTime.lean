import Vendor.Whole.Dec30.FreeString.Bounds

/-!
# Real time

* `exists_continuation`: functions on the closed half plane with a common bound and a common modulus of continuity, that converge at every Euclidean time, converge at every real time to
  the continuation of the limit, which exists.
* `word_realTime`: so every correlation of a limit has a real-time continuation, and it is the limit of those of the lattices.
* `zfl`: the two-point function of the string in complex time. **`real_two_pt`**: the kicks on the lattice have it in real time, uniformly.
* **`comm_kick`**: the vacuum expectation of the commutator of two kicks `c`, `c'` at the real time `τ` is at most `2 |quad (sigF σ) c c'|`, `σ = τ(n + 1)/(2L)`, up to a small error.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. Convergence on the closed half plane -/

/-- Two continuations of the same Euclidean function agree in real time. -/
theorem continuation_unique {k : ℝ≥0 → ℂ} {Φ Ψ : ℂ → ℂ} (h1 : DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re}) (h2 : DiffContOnCl ℂ Ψ {ζ : ℂ | 0 < ζ.re})
    (e1 : ∀ t : ℝ≥0, Φ ((t : ℝ) : ℂ) = k t) (e2 : ∀ t : ℝ≥0, Ψ ((t : ℝ) : ℂ) = k t) (τ : ℝ) : Φ (τ * Complex.I) = Ψ (τ * Complex.I) := by
  let K : List (Letter 1) → List (Letter 1) → ℂ := fun _ w' => match w' with
    | Letter.evolve t :: _ => k t
    | _ => 0
  exact RealTime.unique (K := K) (w := []) (w' := []) ⟨h1, e1⟩ ⟨h2, e2⟩ τ

/-- **Convergence at Euclidean times gives convergence at real times**, under a common bound and a common modulus of continuity. -/
theorem exists_continuation {f : ℕ → ℂ → ℂ} (hd : ∀ n, DiffContOnCl ℂ (f n) {ζ : ℂ | 0 < ζ.re}) {R : ℝ} (hb : ∀ n ζ, 0 ≤ ζ.re → ‖f n ζ‖ ≤ R)
    (hl : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ ζ ζ' : ℂ, 0 ≤ ζ.re → 0 ≤ ζ'.re → ‖ζ - ζ'‖ ≤ ρ → ‖f n ζ - f n ζ'‖ ≤ η)
    {k : ℝ≥0 → ℂ} (hk : ∀ t : ℝ≥0, Tendsto (fun n => f n ((t : ℝ) : ℂ)) atTop (𝓝 (k t))) :
    ∃ Φ : ℂ → ℂ, DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re} ∧ (∀ t : ℝ≥0, Φ ((t : ℝ) : ℂ) = k t) ∧ ∀ τ : ℝ, Tendsto (fun n => f n (τ * Complex.I)) atTop (𝓝 (Φ (τ * Complex.I))) := by
  have hO : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ F : ℂ → ℂ, DiffContOnCl ℂ F {ζ : ℂ | 0 < ζ.re} ∧ (∀ t : ℝ≥0, F ((t : ℝ) : ℂ) = k t) ∧
      ∀ ζ : ℂ, 0 ≤ ζ.re → Tendsto (fun n => f n ζ) U (𝓝 (F ζ)) := fun U hU => by
    have hex : ∀ ζ : ℂ, ∃ z, 0 ≤ ζ.re → Tendsto (fun n => f n ζ) U (𝓝 z) := fun ζ => by
      by_cases hζ : 0 ≤ ζ.re
      · have hc : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
        have hm : Metric.closedBall (0 : ℂ) R ∈ (U.map fun n => f n ζ) := by
          rw [Ultrafilter.mem_map]
          exact Filter.univ_mem' fun n => by simpa using hb n ζ hζ
        obtain ⟨z, -, hz⟩ := hc.ultrafilter_le_nhds' _ hm
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h => absurd h hζ⟩
    choose F hF using hex
    have hFl : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ (∀ ζ ζ' : ℂ, 0 ≤ ζ.re → 0 ≤ ζ'.re → ‖ζ - ζ'‖ ≤ ρ → ‖F ζ - F ζ'‖ ≤ η) ∧
        ∀ᶠ n in atTop, ∀ ζ ζ' : ℂ, 0 ≤ ζ.re → 0 ≤ ζ'.re → ‖ζ - ζ'‖ ≤ ρ → ‖f n ζ - f n ζ'‖ ≤ η := fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := hl η hη
      exact ⟨ρ, hρ, fun ζ ζ' h1 h2 h3 => le_of_tendsto ((hF ζ h1).sub (hF ζ' h2)).norm (hU (h.mono fun n hn => hn ζ ζ' h1 h2 h3)), h⟩
    have hunif : TendstoLocallyUniformlyOn f F U {ζ : ℂ | 0 < ζ.re} := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro η hη ζ hζ
      have hζ0 : 0 ≤ ζ.re := le_of_lt hζ
      obtain ⟨ρ, hρ, h1, h2⟩ := hFl (η / 4) (by positivity)
      refine ⟨Metric.ball ζ ρ ∩ {ζ | 0 < ζ.re}, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ζ hρ)) self_mem_nhdsWithin, ?_⟩
      have h3 := (Metric.tendsto_nhds.1 (hF ζ hζ0)) (η / 4) (by positivity)
      filter_upwards [h3, hU h2] with n hn hn2 ζ' hζ'
      have hζ'0 : 0 ≤ ζ'.re := le_of_lt hζ'.2
      have hdist : ‖ζ' - ζ‖ ≤ ρ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hζ'.1).le
      have a1 := h1 ζ' ζ hζ'0 hζ0 hdist
      have a2 := hn2 ζ' ζ hζ'0 hζ0 hdist
      rw [dist_eq_norm] at hn ⊢
      have e : F ζ' - f n ζ' = (F ζ' - F ζ) - (f n ζ - F ζ) - (f n ζ' - f n ζ) := by ring
      rw [e]
      have := norm_sub_le (F ζ' - F ζ - (f n ζ - F ζ)) (f n ζ' - f n ζ)
      have := norm_sub_le (F ζ' - F ζ) (f n ζ - F ζ)
      linarith
    refine ⟨F, ⟨hunif.differentiableOn (Eventually.of_forall fun n => (hd n).differentiableOn) hO, fun ζ hζ => ?_⟩, fun t => ?_, hF⟩
    · have hζ0 := re_nonneg_of_closure hζ
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      obtain ⟨ρ, hρ, h1, -⟩ := hFl (η / 2) (by positivity)
      refine ⟨ρ, hρ, fun ζ' hζ' hdist => ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      exact (h1 ζ' ζ (re_nonneg_of_closure hζ') hζ0 hdist.le).trans_lt (half_lt_self hη)
    · exact tendsto_nhds_unique (hF _ (by simp)) ((hk t).mono_left hU)
  obtain ⟨Φ, h1, h2, -⟩ := key (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  refine ⟨Φ, h1, h2, fun τ => (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_⟩
  obtain ⟨F, h3, h4, h5⟩ := key U hU
  rw [continuation_unique h1 h3 h2 h4 τ]
  exact h5 _ (by simp)

/-! ## 2. The modulus of the evolution -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) {g : ℕ → ℝ}

theorem evoN_coef (n : ℕ) (ζ : ℂ) (x : HN (n + 1)) (k : ℕ) : ⟪bN T g n k, evoN T L g n ζ x⟫_ℂ = mult (enK T L g n) ζ k * ⟪bN T g n k, x⟫_ℂ := coef_evo _ _ ζ x k

/-- After a Euclidean time `δ` every state has energy at most `‖x‖²/δ`. -/
theorem energyLe_heat (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : HN (n + 1)) : EnergyLe (bN T g n) (enK T L g n) (evoN T L g n (δ : ℂ) x) (‖x‖ ^ 2 / δ) := fun s => by
  have h1 : ∀ k ∈ s, enK T L g n k * ‖⟪bN T g n k, evoN T L g n (δ : ℂ) x⟫_ℂ‖ ^ 2 ≤ δ⁻¹ * ‖⟪bN T g n k, x⟫_ℂ‖ ^ 2 := fun k _ => by
    have hE := enK_nonneg T L g n k
    rw [evoN_coef, mult_real _ hδ.le, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 := Real.add_one_le_exp (δ * enK T L g n k)
    have h3 := Real.exp_pos (δ * enK T L g n k)
    have h4 : 1 ≤ Real.exp (δ * enK T L g n k) := Real.one_le_exp (by positivity)
    rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hδ]
    nlinarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_sq (bN T g n) x)) (by positivity)

/-- **States that short evolutions move little have a common modulus of continuity in complex time.** -/
theorem evo_modulus {x : ∀ n, HN (n + 1)} (h1 : ∀ n, ‖x n‖ ≤ 1)
    (hx : ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ‖heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) δ (x n) - x n‖ ≤ η) (η : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ ζ ζ' : ℂ, 0 ≤ ζ.re → 0 ≤ ζ'.re → ‖ζ - ζ'‖ ≤ ρ → ‖evoN T L g n ζ (x n) - evoN T L g n ζ' (x n)‖ ≤ η := by
  obtain ⟨δ, hδ, h⟩ := hx (η / 4) (by positivity)
  have hδ' : (0 : ℝ) < δ := hδ
  refine ⟨(η / 2) ^ 2 * δ / 2, by positivity, h.mono fun n hn ζ ζ' hζ hζ' hd => ?_⟩
  rw [← evoN_real] at hn
  set y := evoN T L g n ((δ : ℝ) : ℂ) (x n)
  have hy : EnergyLe (bN T g n) (enK T L g n) y (1 / δ) := (energyLe_heat T L n hδ' (x n)).mono (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (h1 n)) hδ'.le)
  have a1 : ‖evoN T L g n ζ y - evoN T L g n ζ' y‖ ≤ η / 2 := by
    refine le_of_sq_le_sq ((evo_sub_sq_le (bN T g n) (enK_nonneg T L g n) hζ hζ' hy).trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd two_pos.le) (show 0 ≤ 1 / (δ : ℝ) by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  have a2 : ∀ ζ : ℂ, ‖evoN T L g n ζ (y - x n)‖ ≤ η / 4 := fun ζ => (norm_evoN_le T L g n ζ _).trans hn
  have e : evoN T L g n ζ (x n) - evoN T L g n ζ' (x n) = (evoN T L g n ζ y - evoN T L g n ζ' y) - evoN T L g n ζ (y - x n) + evoN T L g n ζ' (y - x n) := by
    rw [map_sub, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (evoN T L g n ζ y - evoN T L g n ζ' y) (evoN T L g n ζ (y - x n))
  linarith [a2 ζ, a2 ζ']

theorem inner_evo_diff (n : ℕ) (x y : HN (n + 1)) : DiffContOnCl ℂ (fun ζ => ⟪x, evoN T L g n ζ y⟫_ℂ) {ζ : ℂ | 0 < ζ.re} := evo_diffContOnCl _ _ x y

variable {T L} (hg : Tuned T errN g)
include hg

/-- **Every correlation of a limit continues to real time, and the continuation is the limit of those of the lattices.** -/
theorem word_realTime (hL : 0 < L) {p : ℕ → ℕ} (hp : StrictMono p) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g (insA g) p K) (w w' : List (Letter L)) :
    ∃ Φ, RealTime K w w' Φ ∧ ∀ τ : ℝ, Tendsto (fun k => ⟪word T L g (insA g) (p k) w, evoN T L g (p k) (τ * Complex.I) (word T L g (insA g) (p k) w')⟫_ℂ) atTop (𝓝 (Φ (τ * Complex.I))) := by
  have h1 : ∀ n w, ‖word T L g (insA g) n w‖ ≤ 1 := norm_word_le T L g (insA g)
  obtain ⟨Φ, a, b, c⟩ := exists_continuation (f := fun k ζ => ⟪word T L g (insA g) (p k) w, evoN T L g (p k) ζ (word T L g (insA g) (p k) w')⟫_ℂ) (R := 1)
    (fun k => inner_evo_diff T L (p k) _ _)
    (fun k ζ _ => (norm_inner_le_norm _ _).trans (mul_le_one₀ (h1 _ _) (norm_nonneg _) ((norm_evoN_le T L g _ ζ _).trans (h1 _ _))))
    (fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := evo_modulus T L (x := fun n => word T L g (insA g) n w') (fun n => h1 n w') (fun η hη => word_time hg hL (finApprox_word hg hL w') η hη) η hη
      refine ⟨ρ, hρ, (hp.tendsto_atTop.eventually h).mono fun k hk ζ ζ' a b c => ?_⟩
      rw [← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h1 _ _)).trans (hk ζ ζ' a b c)))
    (k := fun t => K w (Letter.evolve t :: w')) (fun t => by
      refine (hK w (Letter.evolve t :: w')).congr fun k => ?_
      rw [evoN_real]; rfl)
  exact ⟨Φ, ⟨a, b⟩, c⟩

end lattice

/-! ## 3. The two-point function of the string in complex time -/

section flat

variable {N : ℕ} [NeZero N]

/-- The product of the coefficients of two kicks at the mode `k`. -/
def cp (c c' : Fin N → ℝ) (k : ℕ) : ℝ := coefC c k * coefC c' k + coefS c k * coefS c' k

theorem quad_cp (f : ℝ → ℝ) (c c' : Fin N → ℝ) : quad f c c' = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (nu N k) * cp c c' k := quad_eq f c c'

theorem abs_cp_le (c c' : Fin N → ℝ) (k : ℕ) : |cp c c' k| ≤ cp c c k / 2 + cp c' c' k / 2 := by
  unfold cp
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (coefC c k - coefC c' k), sq_nonneg (coefC c k + coefC c' k), sq_nonneg (coefS c k - coefS c' k), sq_nonneg (coefS c k + coefS c' k)]

/-- The oscillating part of the exponent. -/
def zq (σ : ℂ) (c c' : Fin N → ℝ) : ℂ := (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, ((covF (nu N k) * cp c c' k : ℝ) : ℂ) * Complex.exp (-(2 * σ * (nu N k : ℂ)))

/-- The exponent. -/
def zex (σ : ℂ) (c c' : Fin N → ℝ) : ℂ := -(σ * (((∑ j, c' j) ^ 2 / N : ℝ) : ℂ)) - ((quad covF c c / 2 + quad covF c' c' / 2 : ℝ) : ℂ) + zq σ c c'

/-- **The two-point function of the string at the complex time `σ`.** -/
def zfl (σ : ℂ) (c c' : Fin N → ℝ) : ℂ := if ∑ j, c j = ∑ j, c' j then Complex.exp (zex σ c c') else 0

theorem zfl_real (s : ℝ) (c c' : Fin N → ℝ) : zfl (s : ℂ) c c' = ((flat s c c' : ℝ) : ℂ) := by
  unfold zfl flat
  split_ifs
  · rw [Complex.ofReal_exp]
    congr 1
    have h : zq (s : ℂ) c c' = ((quad (decF s) c c' : ℝ) : ℂ) := by
      rw [zq, quad_cp]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [decF, dampF]; push_cast; ring
    rw [zex, h]; push_cast; ring
  · simp

theorem norm_zq_le {σ : ℂ} (hσ : 0 ≤ σ.re) (c c' : Fin N → ℝ) : ‖zq σ c c'‖ ≤ quad covF c c / 2 + quad covF c' c' / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [zq, norm_mul, norm_inv, Complex.norm_natCast, quad_cp, quad_cp, ← mul_div_assoc', ← mul_div_assoc', ← mul_add]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hν := nu_nonneg (Finset.mem_range.1 hk)
  have hc := covF_nonneg hν
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, Complex.norm_exp]
  have h1 : Real.exp (-(2 * σ * (nu N k : ℂ))).re ≤ 1 := by
    rw [Real.exp_le_one_iff, Complex.neg_re, show 2 * σ * (nu N k : ℂ) = ((2 * nu N k : ℝ) : ℂ) * σ by push_cast; ring, Complex.re_ofReal_mul, neg_nonpos]
    positivity
  refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
  have := mul_le_mul_of_nonneg_left (abs_cp_le c c' k) hc
  linarith

theorem zex_re_le {σ : ℂ} (hσ : 0 ≤ σ.re) (c c' : Fin N → ℝ) : (zex σ c c').re ≤ 0 := by
  have h1 := (Complex.re_le_norm _).trans (norm_zq_le hσ c c')
  have h2 : 0 ≤ σ.re * ((∑ j, c' j) ^ 2 / N) := by positivity
  rw [zex, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_mul_ofReal, Complex.ofReal_re]
  linarith

theorem norm_zfl_le {σ : ℂ} (hσ : 0 ≤ σ.re) (c c' : Fin N → ℝ) : ‖zfl σ c c'‖ ≤ 1 := by
  unfold zfl
  split_ifs
  · rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 (zex_re_le hσ c c')
  · simp

theorem differentiable_zfl (c c' : Fin N → ℝ) : Differentiable ℂ fun σ => zfl σ c c' := by
  unfold zfl
  split_ifs
  · unfold zex zq; fun_prop
  · exact differentiable_const 0

theorem sq_sum_div_le (c : Fin N → ℝ) : (∑ j, c j) ^ 2 / N ≤ ∑ j, c j ^ 2 := by
  have h := sq_sum_le_quad (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) c
  rw [mul_one, quad_one] at h
  exact h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => (sq _).symm))

/-- The two-point function is Lipschitz in the time, with the energies of the kicks. -/
theorem zfl_sub_le {σ σ' : ℂ} (hσ : 0 ≤ σ.re) (hσ' : 0 ≤ σ'.re) (c c' : Fin N → ℝ) :
    ‖zfl σ c c' - zfl σ' c c'‖ ≤ ‖σ - σ'‖ * (∑ j, c j ^ 2 + 2 * ∑ j, c' j ^ 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h0 : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0' : 0 ≤ ∑ j, c' j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold zfl
  split_ifs
  · refine (norm_exp_sub_exp_le (zex_re_le hσ c c') (zex_re_le hσ' c c')).trans ?_
    have e : zex σ c c' - zex σ' c c' = -((σ - σ') * (((∑ j, c' j) ^ 2 / N : ℝ) : ℂ)) + (zq σ c c' - zq σ' c c') := by unfold zex; ring
    have a1 : ‖-((σ - σ') * (((∑ j, c' j) ^ 2 / N : ℝ) : ℂ))‖ ≤ ‖σ - σ'‖ * ∑ j, c' j ^ 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (sq_sum_div_le c') (norm_nonneg _)
    have a2 : ‖zq σ c c' - zq σ' c c'‖ ≤ ‖σ - σ'‖ * ((∑ j, c j ^ 2) / 2 + (∑ j, c' j ^ 2) / 2) := by
      have q : ∀ d : Fin N → ℝ, ∑ j, d j ^ 2 = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, cp d d k := fun d => by
        have h := quad_one d d
        rw [quad_cp] at h
        simp only [one_mul] at h
        rw [h]; exact Finset.sum_congr rfl fun j _ => sq _
      rw [zq, zq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast, q c, q c', ← mul_div_assoc', ← mul_div_assoc', ← mul_add, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hν := nu_nonneg (Finset.mem_range.1 hk)
      have hc := covF_nonneg hν
      have r : ∀ {ζ : ℂ}, 0 ≤ ζ.re → (-(2 * ζ * (nu N k : ℂ))).re ≤ 0 := fun {ζ} hζ => by
        rw [Complex.neg_re, show 2 * ζ * (nu N k : ℂ) = ((2 * nu N k : ℝ) : ℂ) * ζ by push_cast; ring, Complex.re_ofReal_mul, neg_nonpos]
        positivity
      have b1 := norm_exp_sub_exp_le (r hσ) (r hσ')
      have b2 : ‖-(2 * σ * (nu N k : ℂ)) - -(2 * σ' * (nu N k : ℂ))‖ = ‖σ - σ'‖ * (2 * nu N k) := by
        rw [show -(2 * σ * (nu N k : ℂ)) - -(2 * σ' * (nu N k : ℂ)) = -((σ - σ') * ((2 * nu N k : ℝ) : ℂ)) by push_cast; ring, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [b2] at b1
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      have b3 : covF (nu N k) * (2 * nu N k) ≤ 1 := by
        unfold covF
        split_ifs with h
        · simp
        · rw [one_div, inv_mul_cancel₀ (by positivity)]
      have b4 : 0 ≤ cp c c k / 2 + cp c' c' k / 2 := (abs_nonneg _).trans (abs_cp_le c c' k)
      calc covF (nu N k) * |cp c c' k| * ‖_‖ ≤ covF (nu N k) * (cp c c k / 2 + cp c' c' k / 2) * (‖σ - σ'‖ * (2 * nu N k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_cp_le c c' k) hc) b1 (norm_nonneg _) (by positivity)
        _ = ‖σ - σ'‖ * (cp c c k / 2 + cp c' c' k / 2) * (covF (nu N k) * (2 * nu N k)) := by ring
        _ ≤ ‖σ - σ'‖ * (cp c c k / 2 + cp c' c' k / 2) := mul_le_of_le_one_right (by positivity) b3
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith [norm_nonneg (σ - σ')]
  · simp only [sub_self, norm_zero]; positivity

/-- The form of the function that is `1` at frequency zero, on two kicks. -/
theorem quad_delta' (c c' : Fin N → ℝ) : quad (fun ν => if ν = 0 then 1 else 0) c c' = (∑ j, c j) * (∑ j, c' j) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [quad_eq, Finset.sum_eq_single 0]
  · rw [nu_zero, if_pos rfl, coefC_zero, coefS_zero, coefC_zero, coefS_zero]; field_simp; ring
  · intro k hk hk0
    have := lt_of_lt_of_le (four_div_pos (N := N)) (nu_ge (Nat.one_le_iff_ne_zero.2 hk0) (Finset.mem_range.1 hk))
    rw [if_neg this.ne', zero_mul]
  · exact fun h => absurd (Finset.mem_range.2 (NeZero.pos N)) h

/-- **The exponent in real time.** -/
theorem zex_imag (σ : ℝ) (c c' : Fin N → ℝ) (e : (∑ j, c' j) ^ 2 = (∑ j, c j) * ∑ j, c' j) : zex (((-σ : ℝ) : ℂ) * Complex.I) c c' =
    ((-(quad covF c c / 2 + quad covF c' c' / 2) + quad (cosF σ) c c' : ℝ) : ℂ) + ((quad (sigF σ) c c' : ℝ) : ℂ) * Complex.I := by
  have h1 : quad (sigF σ) c c' = σ * ((∑ j, c' j) ^ 2 / N) + quad (fun ν => covF ν * Real.sin (2 * σ * ν)) c c' := by
    rw [e, ← quad_delta', ← quad_mul_const, ← quad_add_fun]
    refine quad_congr (fun k _ => ?_) _ _
    unfold sigF covF
    split_ifs with h
    · rw [h]; simp
    · ring
  have h2 : quad (cosF σ) c c' = quad (fun ν => covF ν * Real.cos (2 * σ * ν)) c c' := quad_congr (fun k _ => by
    unfold cosF covF
    split_ifs with h
    · simp
    · ring) _ _
  have h3 : zq (((-σ : ℝ) : ℂ) * Complex.I) c c' = ((quad (fun ν => covF ν * Real.cos (2 * σ * ν)) c c' : ℝ) : ℂ) + ((quad (fun ν => covF ν * Real.sin (2 * σ * ν)) c c' : ℝ) : ℂ) * Complex.I := by
    rw [zq, quad_cp, quad_cp]
    push_cast
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show -(2 * (-(σ : ℂ) * Complex.I) * (nu N k : ℂ)) = (2 * σ * nu N k : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    ring
  rw [zex, h3, h1, h2]
  push_cast
  ring

/-- **The commutator of two kicks of the string**: its vacuum expectation is at most twice the signal between them. -/
theorem zfl_comm_le (σ : ℝ) (c c' : Fin N → ℝ) : ‖zfl (((-σ : ℝ) : ℂ) * Complex.I) (-c) c' - zfl ((σ : ℂ) * Complex.I) (-c') c‖ ≤ 2 * |quad (sigF σ) c c'| := by
  have s1 : ∑ j, (-c) j = -∑ j, c j := by simp
  have s2 : ∑ j, (-c') j = -∑ j, c' j := by simp
  by_cases h : -∑ j, c j = ∑ j, c' j
  · have h' : -∑ j, c' j = ∑ j, c j := by rw [← h, neg_neg]
    rw [zfl, zfl, if_pos (s1.trans h), if_pos (s2.trans h')]
    refine (norm_exp_sub_exp_le (zex_re_le (by simp) _ _) (zex_re_le (by simp) _ _)).trans (le_of_eq ?_)
    have e1 := zex_imag σ (-c) c' (by rw [s1, h]; ring)
    have e2 := zex_imag (-σ) (-c') c (by rw [s2, h']; ring)
    rw [neg_neg] at e2
    have q1 : quad (cosF (-σ)) (-c') c = quad (cosF σ) (-c) c' := by
      rw [quad_neg_left, quad_neg_left, quad_symm (cosF (-σ)) c' c]
      congr 1
      exact quad_congr (fun k _ => by unfold cosF; rw [show 2 * -σ * nu N k = -(2 * σ * nu N k) by ring, Real.cos_neg]) _ _
    have q2 : quad (sigF (-σ)) (-c') c = quad (sigF σ) c c' := by
      rw [quad_neg_left, quad_symm (sigF (-σ)) c' c, ← neg_one_mul, ← quad_mul_const]
      refine quad_congr (fun k _ => ?_) _ _
      unfold sigF
      split_ifs
      · ring
      · rw [show 2 * -σ * nu N k = -(2 * σ * nu N k) by ring, Real.sin_neg]; ring
    rw [e1, e2, q1, q2]
    simp only [quad_neg_left, quad_neg_right, neg_neg]
    have : ((-(quad covF c c / 2 + quad covF c' c' / 2) + -quad (cosF σ) c c' : ℝ) : ℂ) + ((-quad (sigF σ) c c' : ℝ) : ℂ) * Complex.I -
        (((-(quad covF c' c' / 2 + quad covF c c / 2) + -quad (cosF σ) c c' : ℝ) : ℂ) + ((quad (sigF σ) c c' : ℝ) : ℂ) * Complex.I) =
        ((-(2 * quad (sigF σ) c c') : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_two]
  · have h' : ¬ -∑ j, c' j = ∑ j, c j := fun h2 => h (by rw [← h2, neg_neg])
    rw [zfl, zfl, if_neg fun h2 => h (s1.symm.trans h2), if_neg fun h2 => h' (s2.symm.trans h2), sub_self, norm_zero]
    positivity

end flat

/-! ## 4. The lattice in real time -/

section lattice

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {g : ℕ → ℝ} (hg : Tuned T errN g)
include hg

/-- **The kicks on the lattice have the two-point function of the string in real time**, uniformly. -/
theorem real_two_pt (hL : 0 < L) (Q : ℝ) (D : ℕ) (hQ : 0 ≤ Q) (hD : 0 < D) (τ ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ c c' : Fin (n + 1) → ℝ, Adm Q D n c → Adm Q D n c' →
    ‖⟪kick T (n + 1) (g n) c, evoN T L g n (τ * Complex.I) (kick T (n + 1) (g n) c')⟫_ℂ - zfl (((τ * (((n : ℝ) + 1) / (2 * L)) : ℝ) : ℂ) * Complex.I) c c'‖ ≤ ε := by
  classical
  let bad : ∀ n : ℕ, (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → Prop := fun n u => Adm Q D n u.1 ∧ Adm Q D n u.2 ∧
    ε < ‖⟪kick T (n + 1) (g n) u.1, evoN T L g n (τ * Complex.I) (kick T (n + 1) (g n) u.2)⟫_ℂ - zfl (((τ * (((n : ℝ) + 1) / (2 * L)) : ℝ) : ℂ) * Complex.I) u.1 u.2‖
  let u : ∀ n : ℕ, (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := fun n => if h : ∃ v, bad n v then h.choose else (0, 0)
  have h0 : ∀ n : ℕ, Adm Q D n (0 : Fin (n + 1) → ℝ) := fun n => ⟨by simp [hQ], 0, by simp⟩
  have hu : ∀ n, Adm Q D n (u n).1 ∧ Adm Q D n (u n).2 := fun n => by
    by_cases h : ∃ v, bad n v
    · simp only [u, dif_pos h]; exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · simp only [u, dif_neg h]; exact ⟨h0 n, h0 n⟩
  let a : ℕ → ℂ := fun n => ((((n : ℝ) + 1) / (2 * L) : ℝ) : ℂ)
  have ha : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1) / (2 * L) := fun n => by positivity
  have hre : ∀ n (ζ : ℂ), 0 ≤ ζ.re → 0 ≤ (ζ * a n).re := fun n ζ hζ => by
    rw [Complex.re_mul_ofReal]; exact mul_nonneg hζ (ha n).le
  obtain ⟨Φ, k1, k2, k3⟩ := exists_continuation (f := fun n ζ => ⟪kick T (n + 1) (g n) (u n).1, evoN T L g n ζ (kick T (n + 1) (g n) (u n).2)⟫_ℂ - zfl (ζ * a n) (u n).1 (u n).2) (R := 2)
    (fun n => (inner_evo_diff T L n _ _).sub ((differentiable_zfl _ _).comp (differentiable_id.mul_const _)).diffContOnCl)
    (fun n ζ hζ => by
      refine (norm_sub_le _ _).trans ?_
      have a1 : ‖⟪kick T (n + 1) (g n) (u n).1, evoN T L g n ζ (kick T (n + 1) (g n) (u n).2)⟫_ℂ‖ ≤ 1 := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_kick, one_mul]; exact (norm_evoN_le T L g n ζ _).trans (norm_kick T (g n) _).le
      linarith [norm_zfl_le (hre n ζ hζ) (u n).1 (u n).2])
    (fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := evo_modulus T L (g := g) (x := fun n => kick T (n + 1) (g n) (u n).2) (fun n => (norm_kick T (g n) _).le) (fun η hη => by
        have hpos : 0 < η ^ 2 / 2 * (L / (Q + 1)) := by positivity
        refine ⟨⟨_, hpos.le⟩, hpos, ?_⟩
        have h2 : Tendsto (fun n => 4 * errN n) atTop (𝓝 (4 * 0)) := errN_tendsto.const_mul 4
        rw [mul_zero] at h2
        filter_upwards [kick_time hg hL Q D hD ⟨_, hpos.le⟩, h2.eventually (gt_mem_nhds (show (0 : ℝ) < η ^ 2 / 2 by positivity))] with n h3 h4
        refine le_of_sq_le_sq ((h3 _ (hu n).2).trans ?_) hη.le
        have k2 : 2 * ((η ^ 2 / 2 * (L / (Q + 1))) * Q / (2 * L)) ≤ η ^ 2 / 2 := by
          have : 2 * (η ^ 2 / 2 * (L / (Q + 1)) * Q / (2 * L)) = η ^ 2 / 2 * (Q / (Q + 1)) := by field_simp
          rw [this]
          exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
        exact (add_le_add (show _ ≤ η ^ 2 / 2 from k2) h4.le).trans (le_of_eq (by ring))) (η / 2) (by positivity)
      refine ⟨min ρ (η / 2 * (2 * L / (3 * Q + 1))), lt_min hρ (by positivity), h.mono fun n hn ζ ζ' h1 h2 h3 => ?_⟩
      have b1 := hn ζ ζ' h1 h2 (h3.trans (min_le_left _ _))
      have b2 := zfl_sub_le (hre n ζ h1) (hre n ζ' h2) (u n).1 (u n).2
      have b3 : ‖ζ * a n - ζ' * a n‖ * (∑ j, (u n).1 j ^ 2 + 2 * ∑ j, (u n).2 j ^ 2) ≤ η / 2 := by
        have c1 := (hu n).1.1
        have c2 := (hu n).2.1
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha n).le]
        have c3 : ‖ζ - ζ'‖ * (((n : ℝ) + 1) / (2 * L)) * (∑ j, (u n).1 j ^ 2 + 2 * ∑ j, (u n).2 j ^ 2) =
            ‖ζ - ζ'‖ / (2 * L) * (((n : ℝ) + 1) * ∑ j, (u n).1 j ^ 2 + 2 * (((n : ℝ) + 1) * ∑ j, (u n).2 j ^ 2)) := by ring
        rw [c3]
        have c4 : ‖ζ - ζ'‖ / (2 * L) * (((n : ℝ) + 1) * ∑ j, (u n).1 j ^ 2 + 2 * (((n : ℝ) + 1) * ∑ j, (u n).2 j ^ 2)) ≤ ‖ζ - ζ'‖ / (2 * L) * (3 * Q) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        refine c4.trans ?_
        have c5 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h3.trans (min_le_right _ _)) (show 0 ≤ 2 * L by positivity)) (show 0 ≤ 3 * Q by positivity)
        refine c5.trans ?_
        have c6 : η / 2 * (2 * L / (3 * Q + 1)) / (2 * L) * (3 * Q) = η / 2 * (3 * Q / (3 * Q + 1)) := by field_simp
        rw [c6]
        exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
      have e : (⟪kick T (n + 1) (g n) (u n).1, evoN T L g n ζ (kick T (n + 1) (g n) (u n).2)⟫_ℂ - zfl (ζ * a n) (u n).1 (u n).2) -
          (⟪kick T (n + 1) (g n) (u n).1, evoN T L g n ζ' (kick T (n + 1) (g n) (u n).2)⟫_ℂ - zfl (ζ' * a n) (u n).1 (u n).2) =
          ⟪kick T (n + 1) (g n) (u n).1, evoN T L g n ζ (kick T (n + 1) (g n) (u n).2) - evoN T L g n ζ' (kick T (n + 1) (g n) (u n).2)⟫_ℂ -
            (zfl (ζ * a n) (u n).1 (u n).2 - zfl (ζ' * a n) (u n).1 (u n).2) := by rw [inner_sub_right]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have b4 := norm_inner_le_norm (𝕜 := ℂ) (kick T (n + 1) (g n) (u n).1) (evoN T L g n ζ (kick T (n + 1) (g n) (u n).2) - evoN T L g n ζ' (kick T (n + 1) (g n) (u n).2))
      rw [norm_kick, one_mul] at b4
      linarith [b4.trans b1, b2.trans b3])
    (k := fun _ => 0) (fun t => by
      have h2 : Tendsto (fun n => 2 * errN n) atTop (𝓝 (2 * 0)) := errN_tendsto.const_mul 2
      rw [mul_zero] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [two_pt hg hL t Q D hD] with n hn
      have h3 := hn _ _ (hu n).1 (hu n).2
      rw [evoN_real]
      have e : ((t : ℝ) : ℂ) * a n = ((tst hL n t : ℝ) : ℂ) := by rw [tst_coe]; push_cast [a]; ring
      rw [e, zfl_real]; exact h3)
  have hz : Φ (τ * Complex.I) = 0 := continuation_unique k1 (differentiable_const (0 : ℂ)).diffContOnCl k2 (fun _ => rfl) τ
  have k4 := (k3 τ).norm
  rw [hz, norm_zero] at k4
  filter_upwards [k4.eventually (gt_mem_nhds hε)] with n hn c c' hc hc'
  by_contra hcon
  push Not at hcon
  have hb : ∃ v, bad n v := ⟨(c, c'), hc, hc', hcon⟩
  have hs := hb.choose_spec.2.2
  have eu : u n = hb.choose := by simp only [u, dif_pos hb]
  rw [← eu] at hs
  have e2 : (((τ * (((n : ℝ) + 1) / (2 * L)) : ℝ) : ℂ) * Complex.I) = (τ : ℂ) * Complex.I * a n := by push_cast [a]; ring
  rw [e2] at hs
  exact absurd hn (not_lt.2 hs.le)

omit hg in
theorem Adm.neg {Q : ℝ} {D n : ℕ} {c : Fin (n + 1) → ℝ} (h : Adm Q D n c) : Adm Q D n (-c) := by
  refine ⟨by simpa using h.1, ?_⟩
  obtain ⟨k, hk⟩ := h.2
  exact ⟨-k, by simp only [Pi.neg_apply]; rw [Finset.sum_neg_distrib, hk]; push_cast; ring⟩

/-- **The commutator of two kicks on the lattice is at most twice the signal of the string between them.** -/
theorem comm_kick (hL : 0 < L) (Q : ℝ) (D : ℕ) (hQ : 0 ≤ Q) (hD : 0 < D) (τ ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ c c' : Fin (n + 1) → ℝ, Adm Q D n c → Adm Q D n c' →
    ‖⟪kick T (n + 1) (g n) (-c), evoN T L g n (((-τ : ℝ) : ℂ) * Complex.I) (kick T (n + 1) (g n) c')⟫_ℂ -
      ⟪kick T (n + 1) (g n) (-c'), evoN T L g n ((τ : ℂ) * Complex.I) (kick T (n + 1) (g n) c)⟫_ℂ‖ ≤ 2 * |quad (sigF (τ * (((n : ℝ) + 1) / (2 * L)))) c c'| + 2 * ε := by
  filter_upwards [real_two_pt hg hL Q D hQ hD τ ε hε, real_two_pt hg hL Q D hQ hD (-τ) ε hε] with n h1 h2 c c' hc hc'
  have a1 := h2 (-c) c' hc.neg hc'
  have a2 := h1 (-c') c hc'.neg hc
  have a3 := zfl_comm_le (τ * (((n : ℝ) + 1) / (2 * L))) c c'
  rw [show (-τ * (((n : ℝ) + 1) / (2 * L)) : ℝ) = -(τ * (((n : ℝ) + 1) / (2 * L))) by ring] at a1
  set X := ⟪kick T (n + 1) (g n) (-c), evoN T L g n (((-τ : ℝ) : ℂ) * Complex.I) (kick T (n + 1) (g n) c')⟫_ℂ
  set Y := ⟪kick T (n + 1) (g n) (-c'), evoN T L g n ((τ : ℂ) * Complex.I) (kick T (n + 1) (g n) c)⟫_ℂ
  set A := zfl (((-(τ * (((n : ℝ) + 1) / (2 * L))) : ℝ) : ℂ) * Complex.I) (-c) c'
  set B := zfl (((τ * (((n : ℝ) + 1) / (2 * L)) : ℝ) : ℂ) * Complex.I) (-c') c
  have e : X - Y = (X - A) + (A - B) - (Y - B) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (X - A) (A - B)
  linarith

end lattice

end RH.GravityLaw.FreeString
