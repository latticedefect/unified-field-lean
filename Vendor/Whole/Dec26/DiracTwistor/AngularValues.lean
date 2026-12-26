import Vendor.Whole.Dec26.DiracTwistor.AngularGreen
import Vendor.Whole.Dec26.DiracTwistor.AngularDense
import Vendor.Whole.Dec26.DiracTwistor.AngularHilbert
import Vendor.Whole.Dec26.DiracTwistor.AngularReal

/-!
# The values the electron's constant can take around a spinning hole

Tom, 2026-12-26: "do all 3", the first being which values the electron's constant can take.

`ℓ` is the constant of the separation of Dirac's equation (`dirac_separation`), the eigenvalue of the operator built from the twistor (`holeOp_eigen`), and the root of Carter's constant (`holeSymb_sq`). Here `k` is
the angular momentum about the axis, a half-integer, `a` the hole's spin, `ω` the energy (`w`) and `μ` the rest mass.

* **`constant_near`**: `ℓ` is real and within `max(|aω|, |aμ|)` of one of the numbers `±(n + |k| + ½)`, `n = 0, 1, 2, …`: for every solution bounded between the poles, with no smallness assumed.
* **`constant_exact`**: without spin it is one of these numbers.
* **`constant_taken`**: and each of them is taken, by polynomials in `cos θ`.
* `constant_away`: `|ℓ| ≥ |k| + ½ − max(|aω|, |aμ|)`.
* `spin_size`: why the bound is what it is. The spin and the mass add to the operator a matrix whose square is exactly `(μ a cos θ)² + (a ω sin θ)²`.

**What it teaches.** The electron's root of Carter's constant is a whole number, `±1, ±2, ±3, …`, until the hole turns. With `j = n + |k|` it is `±(j + ½)`, so `ℓ² = j(j+1) + ¼`: Carter's constant without spin is
the square of the angular momentum, and the electron's is that with the quarter that makes it a perfect square. It cannot be zero, because the electron's angular momentum about an axis is never zero. The spin of the hole
moves a value by no more than the larger of its two effects, `aω`, full at the equator, and `aμ`, full at the poles.

**Triviality check.** `AngSol` asks for the two equations of `dirac_separation`, boundedness and not being zero. Completeness of the polynomial pairs is proved (`polι_dense`), and is what excludes other values.

That with spin each of the numbers still has a value near it is in `AngularEach.lean`, and that it is one value in `AngularOne.lean`.

The values as functions of `aω` and `aμ` are in `SpinValue.lean`.

What is not here: the radial equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

/-! ## The polynomial pairs are independent and dense -/

theorem wtm_pos (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < wtm m θ := by
  obtain ⟨h1, h2⟩ := half_pos hθ
  unfold wtm; positivity

theorem wtp_pos (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < wtp m θ := by
  obtain ⟨h1, h2⟩ := half_pos hθ
  unfold wtp; positivity

theorem poly_zero {P : ℂ[X]} (h : ∀ θ ∈ Ioo 0 Real.pi, P.eval ((Real.cos θ : ℝ) : ℂ) = 0) : P = 0 := by
  refine eq_zero_of_infinite_isRoot P (((Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn).mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  have := h (Real.arccos x) ⟨Real.arccos_pos.2 hx.2, by
    rw [← Real.arccos_neg_one]; exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2.le⟩ hx.1⟩
  rwa [Real.cos_arccos hx.1.le hx.2.le] at this

/-- A continuous pair that is zero as a vector is zero at every angle between the poles. -/
theorem vec_zero {u v : ℝ → ℂ} (hu : ContinuousOn u (Ioo 0 Real.pi)) (hv : ContinuousOn v (Ioo 0 Real.pi)) (hm : MemLp (vec u v) 2 angν) (h : hm.toLp = 0) :
    ∀ θ ∈ Ioo 0 Real.pi, u θ = 0 ∧ v θ = 0 := fun θ hθ => by
  have h1 : vec u v =ᵐ[volume.restrict (Ioo 0 Real.pi)] fun _ => (0 : Two) := hm.coeFn_toLp.symm.trans (by rw [h]; exact Lp.coeFn_zero _ _ _)
  have h2 := Measure.eqOn_open_of_ae_eq h1 isOpen_Ioo (vec_cont hu hv) continuousOn_const hθ
  have h3 := vec_norm_sq u v hθ
  rw [h2, norm_zero] at h3
  have h4 := Real.sin_pos_of_mem_Ioo hθ
  have h5 := Complex.normSq_nonneg (u θ)
  have h6 := Complex.normSq_nonneg (v θ)
  have h7 : Complex.normSq (u θ) + Complex.normSq (v θ) = 0 := by
    rcases mul_eq_zero.1 (h3.symm.trans (by norm_num)) with h | h
    · exact absurd h h4.ne'
    · exact h
  exact ⟨Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith)⟩

theorem polι_injective (m : ℕ) : Function.Injective (polι m) := by
  rw [injective_iff_map_eq_zero]
  intro Φ h
  have hz := vec_zero (polm_cont m Φ.1).continuousOn (polp_cont m Φ.2).continuousOn _ ((polι_apply m Φ).symm.trans h)
  refine Prod.ext (poly_zero fun θ hθ => ?_) (poly_zero fun θ hθ => ?_)
  · refine (mul_eq_zero.1 (hz θ hθ).1).resolve_left ?_
    exact_mod_cast (wtm_pos m hθ).ne'
  · refine (mul_eq_zero.1 ((mul_eq_zero.1 (hz θ hθ).2).resolve_left ?_)).resolve_left Complex.I_ne_zero
    exact_mod_cast (wtp_pos m hθ).ne'

theorem eval_real (p : ℝ[X]) (x : ℝ) : (p.map (algebraMap ℝ ℂ)).eval ((x : ℝ) : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [eval_map]; exact eval₂_at_apply (algebraMap ℝ ℂ) x

/-- **The polynomial pairs fill the space.** -/
theorem polι_dense (m : ℕ) : Dense (Set.range (polι m)) := by
  rw [← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro S hS
  rw [Submodule.mem_orthogonal] at hS
  have hint : ∀ i : Fin 2, Integrable (fun θ => (S θ) i) angν := fun i =>
    (EuclideanSpace.proj i : Two →L[ℂ] ℂ).integrable_comp ((Lp.memLp S).integrable one_le_two)
  have pair : ∀ Φ : ℂ[X] × ℂ[X], ∫ θ in Ioo 0 Real.pi, ((√(Real.sin θ) : ℝ) : ℂ) * (conj (polm m Φ.1 θ) * (S θ) 0 + conj (polp m Φ.2 θ) * (S θ) 1) = 0 := fun Φ => by
    rw [← hS _ ⟨Φ, rfl⟩, polι_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(polPair m Φ).memL.coeFn_toLp] with θ e1
    rw [e1, vec, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have moment : ∀ (W : ℝ → ℝ) (i : Fin 2), Continuous W → (∀ θ ∈ Ioo 0 Real.pi, W θ ≠ 0) →
      (∀ p : ℝ[X], ∫ θ in Ioo 0 Real.pi, (p.eval (Real.cos θ)) • (((√(Real.sin θ) * W θ : ℝ) : ℂ) * (S θ) i) = 0) → ∀ᵐ θ ∂angν, (S θ) i = 0 := fun W i hW hne hp => by
    have hc : Continuous fun θ => ((√(Real.sin θ) * W θ : ℝ) : ℂ) := Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp Real.continuous_sin).mul hW)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) hc.continuousOn
    have hf : IntegrableOn (fun θ => ((√(Real.sin θ) * W θ : ℝ) : ℂ) * (S θ) i) (Ioo 0 Real.pi) :=
      (hint i).bdd_mul hc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ => hC θ (Ioo_subset_Icc_self hθ)))
    filter_upwards [zero_of_moments hf hp, ae_restrict_mem measurableSet_Ioo] with θ h1 hθ
    refine (mul_eq_zero.1 h1).resolve_left ?_
    exact_mod_cast mul_ne_zero (Real.sqrt_pos.2 (Real.sin_pos_of_mem_Ioo hθ)).ne' (hne θ hθ)
  have z0 := moment (wtm m) 0 (by unfold wtm; fun_prop) (fun θ hθ => (wtm_pos m hθ).ne') fun p => by
    rw [← pair (p.map (algebraMap ℝ ℂ), 0)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [polm, polp, eval_real, eval_zero, map_mul, Complex.conj_ofReal, mul_zero, map_zero, zero_mul, add_zero, Complex.real_smul]
    push_cast; ring
  have z1 := moment (wtp m) 1 (by unfold wtp; fun_prop) (fun θ hθ => (wtp_pos m hθ).ne') fun p => by
    refine (mul_eq_zero.1 (Eq.trans ?_ (pair (0, p.map (algebraMap ℝ ℂ))))).resolve_left (neg_ne_zero.2 Complex.I_ne_zero)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [polm, polp, eval_real, eval_zero, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_zero, map_zero, zero_mul, zero_add, Complex.real_smul]
    push_cast; ring
  rw [Submodule.mem_bot, Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [z0, z1] with θ h0 h1
  ext i; fin_cases i
  · exact h0
  · exact h1

/-! ## With spin and mass -/

variable {a w k μ : ℝ} {l : ℂ} {Sm Sp : ℝ → ℂ}

/-- What the spin of the hole and the mass of the electron add to the first equation. -/
def spin₁ (a w μ : ℝ) (Sm Sp : ℝ → ℂ) (θ : ℝ) : ℂ := ((μ * a * Real.cos θ : ℝ) : ℂ) * Sm θ + Complex.I * ((a * w * Real.sin θ : ℝ) : ℂ) * Sp θ

/-- What they add to the second. -/
def spin₂ (a w μ : ℝ) (Sm Sp : ℝ → ℂ) (θ : ℝ) : ℂ := -(((μ * a * Real.cos θ : ℝ) : ℂ) * Sp θ) - Complex.I * ((a * w * Real.sin θ : ℝ) : ℂ) * Sm θ

/-- **The size of what they add**: exactly `μ²a² cos²θ + a²ω² sin²θ` times the size of the solution. -/
theorem spin_size (a w μ : ℝ) (Sm Sp : ℝ → ℂ) (θ : ℝ) : Complex.normSq (spin₁ a w μ Sm Sp θ) + Complex.normSq (spin₂ a w μ Sm Sp θ) =
    ((μ * a * Real.cos θ) ^ 2 + (a * w * Real.sin θ) ^ 2) * (Complex.normSq (Sm θ) + Complex.normSq (Sp θ)) := by
  simp only [spin₁, spin₂, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem AngSol.cm (h : AngSol a w k μ l Sm Sp) : ContinuousOn Sm (Ioo 0 Real.pi) := fun θ hθ => (h.diffm θ hθ).continuousAt.continuousWithinAt
theorem AngSol.cp (h : AngSol a w k μ l Sm Sp) : ContinuousOn Sp (Ioo 0 Real.pi) := fun θ hθ => (h.diffp θ hθ).continuousAt.continuousWithinAt

theorem spin₁_cont (h : AngSol a w k μ l Sm Sp) : ContinuousOn (spin₁ a w μ Sm Sp) (Ioo 0 Real.pi) :=
  ((by fun_prop : Continuous fun θ : ℝ => ((μ * a * Real.cos θ : ℝ) : ℂ)).continuousOn.mul h.cm).add
    ((by fun_prop : Continuous fun θ : ℝ => Complex.I * ((a * w * Real.sin θ : ℝ) : ℂ)).continuousOn.mul h.cp)

theorem spin₂_cont (h : AngSol a w k μ l Sm Sp) : ContinuousOn (spin₂ a w μ Sm Sp) (Ioo 0 Real.pi) :=
  (((by fun_prop : Continuous fun θ : ℝ => ((μ * a * Real.cos θ : ℝ) : ℂ)).continuousOn.mul h.cp).neg).sub
    ((by fun_prop : Continuous fun θ : ℝ => Complex.I * ((a * w * Real.sin θ : ℝ) : ℂ)).continuousOn.mul h.cm)

theorem spin_factor (a w μ θ : ℝ) : (μ * a * Real.cos θ) ^ 2 + (a * w * Real.sin θ) ^ 2 ≤ (max |a * w| |a * μ|) ^ 2 := by
  have h1 : (a * w) ^ 2 ≤ (max |a * w| |a * μ|) ^ 2 := by rw [← sq_abs (a * w)]; gcongr; exact le_max_left _ _
  have h2 : (a * μ) ^ 2 ≤ (max |a * w| |a * μ|) ^ 2 := by rw [← sq_abs (a * μ)]; gcongr; exact le_max_right _ _
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (Real.sin θ)), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (Real.cos θ))]

theorem spin_bound (h : AngSol a w k μ l Sm Sp) : ∃ B : ℝ, ∀ θ ∈ Ioo 0 Real.pi, ‖spin₁ a w μ Sm Sp θ‖ ≤ B ∧ ‖spin₂ a w μ Sm Sp θ‖ ≤ B := by
  obtain ⟨B, hB⟩ := h.bdd
  refine ⟨max |a * w| |a * μ| * (2 * B), fun θ hθ => ?_⟩
  obtain ⟨b1, b2⟩ := hB θ hθ
  have hB0 := (norm_nonneg _).trans b1
  have hs := spin_size a w μ Sm Sp θ
  have hf := spin_factor a w μ θ
  have hm : 0 ≤ max |a * w| |a * μ| := (abs_nonneg _).trans (le_max_left _ _)
  have hn : Complex.normSq (Sm θ) + Complex.normSq (Sp θ) ≤ (2 * B) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have h3 : ‖Sm θ‖ ^ 2 ≤ B ^ 2 := by gcongr
    have h4 : ‖Sp θ‖ ^ 2 ≤ B ^ 2 := by gcongr
    nlinarith [sq_nonneg B]
  have hn0 : 0 ≤ Complex.normSq (Sm θ) + Complex.normSq (Sp θ) := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have ht : Complex.normSq (spin₁ a w μ Sm Sp θ) + Complex.normSq (spin₂ a w μ Sm Sp θ) ≤ (max |a * w| |a * μ| * (2 * B)) ^ 2 := by
    rw [hs, mul_pow (max |a * w| |a * μ|) (2 * B)]
    exact mul_le_mul hf hn hn0 (sq_nonneg _)
  constructor <;> refine le_of_sq_le_sq ?_ (by positivity) <;> rw [← Complex.normSq_eq_norm_sq]
  · linarith [Complex.normSq_nonneg (spin₂ a w μ Sm Sp θ)]
  · linarith [Complex.normSq_nonneg (spin₁ a w μ Sm Sp θ)]

/-- A regular solution, read as a pair for the operator without spin. -/
theorem AngSol.pair (h : AngSol a w k μ l Sm Sp) :
    Pair k Sm Sp (fun θ => l * Sm θ + spin₁ a w μ Sm Sp θ) (fun θ => l * Sp θ + spin₂ a w μ Sm Sp θ) where
  du θ hθ := by
    refine (h.diffm θ hθ).hasDerivAt.congr_deriv ?_
    have e := h.eqp θ hθ
    rw [angP] at e
    rw [spin₂]
    push_cast at e ⊢
    linear_combination e - (a * w * Complex.sin θ * Sm θ) * Complex.I_mul_I
  dv θ hθ := by
    refine (h.diffp θ hθ).hasDerivAt.congr_deriv ?_
    have e := h.eqm θ hθ
    rw [angM] at e
    rw [spin₁]
    push_cast at e ⊢
    linear_combination e + (a * w * Complex.sin θ * Sp θ) * Complex.I_mul_I
  c₁ := (continuousOn_const.mul h.cm).add (spin₁_cont h)
  c₂ := (continuousOn_const.mul h.cp).add (spin₂_cont h)
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    obtain ⟨C, hC⟩ := spin_bound h
    have hh : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hB0 := (norm_nonneg _).trans (hB _ hh).1
    have hC0 := (norm_nonneg _).trans (hC _ hh).1
    refine ⟨max B (‖l‖ * B + C), fun θ hθ => ⟨(hB θ hθ).1.trans (le_max_left _ _), (hB θ hθ).2.trans (le_max_left _ _), ?_, ?_⟩⟩
    · refine ((norm_add_le _ _).trans ?_).trans (le_max_right _ _)
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hB θ hθ).1 (norm_nonneg _)) (hC θ hθ).1
    · refine ((norm_add_le _ _).trans ?_).trans (le_max_right _ _)
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hB θ hθ).2 (norm_nonneg _)) (hC θ hθ).2

/-- The list of values without spin is closed, so the nearest one is attained. -/
theorem exists_nearest (m : ℕ) (x : ℝ) : ∃ n : ℕ, ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ y : ℝ, (∃ j : ℕ, y ^ 2 = ((j + m + 1 : ℕ) : ℝ) ^ 2) → |σ * (n + m + 1) - x| ≤ |y - x| := by
  set Λ : Set ℝ := ((↑) : ℤ → ℝ) '' {z : ℤ | ∃ j : ℕ, z ^ 2 = ((j + m + 1 : ℕ) : ℤ) ^ 2} with hΛ
  have hmem : ∀ y : ℝ, (∃ j : ℕ, y ^ 2 = ((j + m + 1 : ℕ) : ℝ) ^ 2) → y ∈ Λ := fun y ⟨j, hj⟩ => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hj with h | h
    · exact ⟨((j + m + 1 : ℕ) : ℤ), ⟨j, rfl⟩, by rw [h]; push_cast; ring⟩
    · exact ⟨-((j + m + 1 : ℕ) : ℤ), ⟨j, by ring⟩, by rw [h]; push_cast; ring⟩
  have hc : IsClosed Λ := Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  obtain ⟨y, ⟨z, ⟨n, hn⟩, rfl⟩, hy⟩ := hc.exists_infDist_eq_dist (hmem ((m : ℝ) + 1) ⟨0, by push_cast; ring⟩ |> fun h => ⟨_, h⟩) x
  have near : ∀ y : ℝ, (∃ j : ℕ, y ^ 2 = ((j + m + 1 : ℕ) : ℝ) ^ 2) → |(z : ℝ) - x| ≤ |y - x| := fun y' h' => by
    rw [abs_sub_comm (z : ℝ), abs_sub_comm y', ← Real.dist_eq, ← Real.dist_eq, ← hy]
    exact Metric.infDist_le_dist_of_mem (hmem y' h')
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hn with h | h
  · refine ⟨n, 1, by norm_num, fun y' h' => ?_⟩
    have e : (1 : ℝ) * (n + m + 1) = (z : ℝ) := by rw [h]; push_cast; ring
    rw [e]; exact near y' h'
  · refine ⟨n, -1, by norm_num, fun y' h' => ?_⟩
    have e : (-1 : ℝ) * (n + m + 1) = (z : ℝ) := by rw [h]; push_cast; ring
    rw [e]; exact near y' h'

/-- The bound, for positive angular momentum about the axis. -/
theorem constant_near_pos (m : ℕ) (h : AngSol a w ((m + 1 / 2 : ℝ) : ℂ) μ l Sm Sp) :
    ∃ n : ℕ, ∃ σ : ℝ, σ ^ 2 = 1 ∧ ‖l - ((σ * (n + m + 1) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ| := by
  have him : l.im = 0 := constant_real h
  have hl : l = ((l.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
  obtain ⟨n, σ, hσ, hnear⟩ := exists_nearest m l.re
  refine ⟨n, σ, hσ, ?_⟩
  have hb : 0 ≤ max |a * w| |a * μ| := (abs_nonneg _).trans (le_max_left _ _)
  have hp := h.pair
  obtain ⟨C, hC⟩ := spin_bound h
  have hRm : MemLp (vec (spin₁ a w μ Sm Sp) (spin₂ a w μ Sm Sp)) 2 angν := vec_mem (spin₁_cont h) (spin₂_cont h) hC
  have hsplit : hp.memR.toLp = ((l.re : ℝ) : ℂ) • hp.memL.toLp + hRm.toLp := by
    rw [← hl, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    congr 1
    rw [← vec_smul, ← vec_add]
  have key := near_values (polι m) (polι_injective m) (polT m) polF polF_finite (polT_mem m) polF_cover (fun x y => green_inner (polPair m x) (polPair m y)) (polι_dense m)
    (S := hp.memL.toLp) (R := hRm.toLp) (l := l.re) (b := max |a * w| |a * μ|) (δ := |σ * (n + m + 1) - l.re|) hb ?_ ?_ ?_ ?_
  · rw [hl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    simpa using key
  · intro h0
    obtain ⟨θ, hθ, hne⟩ := h.ne
    have hz := vec_zero h.cm h.cp _ h0 θ hθ
    rcases hne with h | h
    · exact h hz.1
    · exact h hz.2
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hRm.coeFn_toLp, hp.memL.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with θ e1 e2 hθ
    rw [e1, e2]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, vec_norm_sq _ _ hθ, vec_norm_sq _ _ hθ, spin_size]
    have hs := (Real.sin_pos_of_mem_Ioo hθ).le
    have hN : 0 ≤ Complex.normSq (Sm θ) + Complex.normSq (Sp θ) := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have := mul_le_mul_of_nonneg_right (spin_factor a w μ θ) (mul_nonneg hs hN)
    linarith
  · intro x
    rw [← hsplit]
    exact green_inner (polPair m x) hp
  · rintro ν ⟨v, h0, hv⟩
    obtain ⟨j, hj⟩ := polT_value m h0 hv
    exact hnear ν ⟨j, by exact_mod_cast hj⟩

/-- Turning the axis over: the two components change places, and energy, angular momentum and mass change sign. -/
theorem AngSol.swap (h : AngSol a w k μ l Sm Sp) : AngSol a ((-w : ℝ) : ℂ) ((-k : ℝ) : ℂ) ((-μ : ℝ) : ℂ) l Sp Sm where
  diffm := h.diffp
  diffp := h.diffm
  eqm θ hθ := by
    have e := h.eqp θ hθ
    rw [angP] at e; rw [angM]; push_cast at e ⊢
    linear_combination e
  eqp θ hθ := by
    have e := h.eqm θ hθ
    rw [angM] at e; rw [angP]; push_cast at e ⊢
    linear_combination e
  bdd := by obtain ⟨B, hB⟩ := h.bdd; exact ⟨B, fun θ hθ => (hB θ hθ).symm⟩
  ne := by obtain ⟨θ, hθ, hne⟩ := h.ne; exact ⟨θ, hθ, hne.symm⟩

/-- **Where the electron's constant can be.** Around a hole of any spin, for any energy `ω`, rest mass `μ` and half-integer angular momentum `k` about the axis, the constant of every solution that is
bounded between the poles is real and lies within `max(|aω|, |aμ|)` of one of the values `±(n + |k| + ½)`. -/
theorem constant_near (m : ℕ) (hk : |k| = m + 1 / 2) (h : AngSol a w k μ l Sm Sp) :
    ∃ n : ℕ, ∃ σ : ℝ, σ ^ 2 = 1 ∧ ‖l - ((σ * (n + |k| + 1 / 2) : ℝ) : ℂ)‖ ≤ max |a * w| |a * μ| := by
  have hm : ∀ n : ℕ, ∀ σ : ℝ, σ * (n + |k| + 1 / 2) = σ * (n + m + 1) := fun n σ => by rw [hk]; ring
  simp only [hm]
  rcases le_total 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk
    rw [hk] at h
    exact constant_near_pos m h
  · rw [abs_of_nonpos h0] at hk
    have h' := h.swap
    rw [hk] at h'
    have := constant_near_pos m h'
    simpa only [mul_neg, abs_neg] using this

/-- **Without spin the values are exact.** -/
theorem constant_exact (m : ℕ) (hk : |k| = m + 1 / 2) (h : AngSol 0 w k μ l Sm Sp) : ∃ n : ℕ, ∃ σ : ℝ, σ ^ 2 = 1 ∧ l = ((σ * (n + |k| + 1 / 2) : ℝ) : ℂ) := by
  obtain ⟨n, σ, hσ, hl⟩ := constant_near m hk h
  refine ⟨n, σ, hσ, sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (hl.trans (by simp)) (norm_nonneg _)))⟩

/-- The polynomial solutions, for positive `k`. -/
theorem constant_taken_pos (w μ : ℂ) (m n : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) : ∃ Sm Sp : ℝ → ℂ, AngSol 0 w ((m + 1 / 2 : ℝ) : ℂ) μ ((σ * (n + m + 1) : ℝ) : ℂ) Sm Sp := by
  obtain ⟨Φ, h0, hΦ⟩ := polT_exists m n (σ := (σ : ℂ)) (by exact_mod_cast hσ)
  have hp := polPair m Φ
  have e1 : ∀ θ, polm m (polT m Φ).1 θ = ((σ * (n + m + 1) : ℝ) : ℂ) * polm m Φ.1 θ := fun θ => by rw [hΦ, Prod.smul_fst, polm_smul]; push_cast; ring
  have e2 : ∀ θ, polp m (polT m Φ).2 θ = ((σ * (n + m + 1) : ℝ) : ℂ) * polp m Φ.2 θ := fun θ => by rw [hΦ, Prod.smul_snd, polp_smul]; push_cast; ring
  refine ⟨polm m Φ.1, polp m Φ.2, fun θ hθ => (hp.du θ hθ).differentiableAt, fun θ hθ => (hp.dv θ hθ).differentiableAt, fun θ hθ => ?_, fun θ hθ => ?_, ?_, ?_⟩
  · rw [angM, (hp.dv θ hθ).deriv, e1]; push_cast; ring
  · rw [angP, (hp.du θ hθ).deriv, e2]; push_cast; ring
  · obtain ⟨B, hB⟩ := hp.bdd
    exact ⟨B, fun θ hθ => ⟨(hB θ hθ).1, (hB θ hθ).2.1⟩⟩
  · by_contra hcon
    push Not at hcon
    refine h0 (Prod.ext (poly_zero fun θ hθ => ?_) (poly_zero fun θ hθ => ?_))
    · refine (mul_eq_zero.1 (hcon θ hθ).1).resolve_left ?_
      exact_mod_cast (wtm_pos m hθ).ne'
    · refine (mul_eq_zero.1 ((mul_eq_zero.1 (hcon θ hθ).2).resolve_left ?_)).resolve_left Complex.I_ne_zero
      exact_mod_cast (wtp_pos m hθ).ne'

/-- **And every one of them is taken**, by an explicit solution that is a polynomial in `cos θ` times the two weights. -/
theorem constant_taken (w μ : ℝ) (m n : ℕ) (hk : |k| = m + 1 / 2) {σ : ℝ} (hσ : σ ^ 2 = 1) : ∃ Sm Sp : ℝ → ℂ, AngSol 0 w k μ ((σ * (n + |k| + 1 / 2) : ℝ) : ℂ) Sm Sp := by
  have hm : σ * (n + |k| + 1 / 2) = σ * (n + m + 1) := by rw [hk]; ring
  rw [hm]
  rcases le_total 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk
    rw [hk]
    exact constant_taken_pos w μ m n hσ
  · rw [abs_of_nonpos h0] at hk
    obtain ⟨Sm, Sp, h⟩ := constant_taken_pos ((-w : ℝ) : ℂ) ((-μ : ℝ) : ℂ) m n hσ
    rw [← hk] at h
    have := h.swap
    rw [neg_neg, neg_neg, neg_neg] at this
    exact ⟨Sp, Sm, this⟩

/-- **The constant cannot vanish while the hole turns slowly on the electron's scale**: if `|aω|` and `|aμ|` are below `|k| + ½` it stays away from zero. -/
theorem constant_away (m : ℕ) (hk : |k| = m + 1 / 2) (h : AngSol a w k μ l Sm Sp) : |k| + 1 / 2 - max |a * w| |a * μ| ≤ ‖l‖ := by
  obtain ⟨n, σ, hσ, hl⟩ := constant_near m hk h
  have h1 : |σ| = 1 := ((sq_eq_sq_iff_abs_eq_abs σ 1).1 (by rw [hσ, one_pow])).trans abs_one
  have h2 : ‖((σ * (n + |k| + 1 / 2) : ℝ) : ℂ)‖ = n + |k| + 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, h1, one_mul, abs_of_nonneg (by positivity)]
  have h3 := norm_sub_norm_le ((σ * (n + |k| + 1 / 2) : ℝ) : ℂ) l
  rw [h2, norm_sub_rev] at h3
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end RH.DiracTwistor
