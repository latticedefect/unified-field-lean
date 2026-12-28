import Vendor.Whole.Dec25.CircleBox.SpaceHeat
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Clauses

/-!
# Evolution in complex time for a list of energies, and four estimates

For a Hilbert basis `b` with energies `E k ≥ 0`: `evo ζ = e^{−ζH}`, `Re ζ ≥ 0`; `EnergyLe x κ`: the mean energy of `x` is at most `κ`.

* `evo_sub_sq_le`: `‖e^{−ζH} x − e^{−ζ'H} x‖² ≤ 2 |ζ − ζ'| κ`: one modulus of continuity on the closed half plane, for all states of energy at most `κ`.
* **`realTime_tendsto`**: if correlations with one such modulus converge at every Euclidean time to `K`, they converge at every **real** time to the continuation `RealTime K`.
* **`evo_real_sub_le`**: at the times `|τ| ≤ T`, `‖e^{iτH} x − x‖² ≤ η² ‖x‖² + 16 ‖(e^{−s'H} − e^{−sH}) x‖² + 4Tκ/N`, `s' = T/4N`, `s = 4T/η`: what moves in the time `T` has energy near `1/T`.
* **`sum_scales_le`**: along decreasing `s_0 ≥ s_1 ≥ …` the pieces `‖(e^{−s_{j+1}H} − e^{−s_jH}) x‖²` add up to at most `‖x‖²`: on most scales almost nothing has energy near `1/T`.
* **`still_of_integral`**: `‖x‖² − ⟪x, e^{−tH} x⟫ ≤ 5tδ + Tκ` when `∫_0^T Im ⟪x, e^{iτH} x⟫ dτ ≤ δT²`: a commutator that is small against the time leaves the state at rest.

**Triviality.** These are statements about a list of nonnegative numbers with weights. No lattice enters.

Used by name: `Evolution.diag`, `parseval`-type sums of Mathlib, `diffContOnCl_tsum_exp`, `RealTime`, `RealTime.unique` (`ManyPoints/Clauses.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace NNReal ComplexConjugate

/-! ## 1. The evolution -/

section evo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) {E : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k)

/-- The multiplier `e^{−ζ E_k}`, for `Re ζ ≥ 0`. -/
def mult (E : ℕ → ℝ) (ζ : ℂ) (k : ℕ) : ℂ := if 0 ≤ ζ.re then Complex.exp (-(ζ * (E k : ℂ))) else 0

theorem mult_of_nonneg (E : ℕ → ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) (k : ℕ) : mult E ζ k = Complex.exp (-(ζ * (E k : ℂ))) := if_pos hζ

include hE in
theorem norm_mult_le (ζ : ℂ) (k : ℕ) : ‖mult E ζ k‖ ≤ 1 := by
  unfold mult
  split_ifs with h
  · rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h (hE k)))
  · simp

/-- **`e^{−ζH}`** for `Re ζ ≥ 0`. -/
def evo (ζ : ℂ) : H →L[ℂ] H := Evolution.diag b (mult E ζ) 1 (norm_mult_le hE ζ)

theorem coef_evo (ζ : ℂ) (x : H) (k : ℕ) : ⟪b k, evo b hE ζ x⟫_ℂ = mult E ζ k * ⟪b k, x⟫_ℂ := by
  have h := Evolution.repr_diag b (norm_mult_le hE ζ) x k
  rwa [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply] at h

theorem norm_evo_le (ζ : ℂ) (x : H) : ‖evo b hE ζ x‖ ≤ ‖x‖ := by
  have := Evolution.norm_diag_le b (norm_mult_le hE ζ) x
  rwa [one_mul] at this

theorem hasSum_sq (x : H) : HasSum (fun k => ‖⟪b k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h2 := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  have e1 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [e1] at h2
  refine h2.congr_fun fun k => ?_
  rw [← inner_conj_symm x, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The matrix elements of the evolution as a sum. -/
theorem hasSum_evo (ζ : ℂ) (x y : H) : HasSum (fun k => mult E ζ k * (conj ⟪b k, x⟫_ℂ * ⟪b k, y⟫_ℂ)) ⟪x, evo b hE ζ y⟫_ℂ := by
  refine (b.hasSum_inner_mul_inner x (evo b hE ζ y)).congr_fun fun k => ?_
  rw [coef_evo, inner_conj_symm]; ring

theorem mult_conj {ζ : ℂ} (k : ℕ) : conj (mult E ζ k) = mult E (conj ζ) k := by
  unfold mult
  rw [Complex.conj_re]
  split_ifs
  · rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]
  · simp

theorem evo_adjoint (ζ : ℂ) (x y : H) : ⟪evo b hE ζ x, y⟫_ℂ = ⟪x, evo b hE (conj ζ) y⟫_ℂ := by
  have h1 := hasSum_evo b hE (conj ζ) x y
  have h2 := b.hasSum_inner_mul_inner (evo b hE ζ x) y
  refine h2.unique (h1.congr_fun fun k => ?_)
  rw [← inner_conj_symm (evo b hE ζ x), coef_evo, map_mul, mult_conj]
  ring

/-- A state of energy `0` is fixed. -/
theorem evo_basis_zero {ζ : ℂ} (hζ : 0 ≤ ζ.re) (h0 : E 0 = 0) : evo b hE ζ (b 0) = b 0 := by
  refine Evolution.ext_coef b fun k => ?_
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, coef_evo, mult_of_nonneg E hζ]
  by_cases hk : k = 0
  · subst hk; simp [h0]
  · rw [b.orthonormal.2 hk, mul_zero]

/-! ## 2. Energy -/

/-- **The mean energy of `x` is at most `κ`.** -/
def EnergyLe (E : ℕ → ℝ) (x : H) (κ : ℝ) : Prop := ∀ s : Finset ℕ, ∑ k ∈ s, E k * ‖⟪b k, x⟫_ℂ‖ ^ 2 ≤ κ

variable {b}

include hE in
theorem EnergyLe.summable {x : H} {κ : ℝ} (h : EnergyLe b E x κ) : Summable (fun k => E k * ‖⟪b k, x⟫_ℂ‖ ^ 2) ∧ ∑' k, E k * ‖⟪b k, x⟫_ℂ‖ ^ 2 ≤ κ := by
  have hs : Summable fun k => E k * ‖⟪b k, x⟫_ℂ‖ ^ 2 := summable_of_sum_le (fun k => mul_nonneg (hE k) (sq_nonneg _)) h
  exact ⟨hs, hs.tsum_le_of_sum_le h⟩

theorem EnergyLe.mono {x : H} {κ κ' : ℝ} (h : EnergyLe b E x κ) (hk : κ ≤ κ') : EnergyLe b E x κ' := fun s => (h s).trans hk

theorem EnergyLe.smul {x : H} {κ : ℝ} (h : EnergyLe b E x κ) (c : ℂ) : EnergyLe b E (c • x) (‖c‖ ^ 2 * κ) := fun s => by
  have e : ∑ k ∈ s, E k * ‖⟪b k, c • x⟫_ℂ‖ ^ 2 = ‖c‖ ^ 2 * ∑ k ∈ s, E k * ‖⟪b k, x⟫_ℂ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, norm_mul, mul_pow]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (h s) (sq_nonneg _)

theorem norm_exp_sub_exp_le {z w : ℂ} (hz : z.re ≤ 0) (hw : w.re ≤ 0) : ‖Complex.exp z - Complex.exp w‖ ≤ ‖z - w‖ := by
  have hc : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_re_le 0
  have k := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.exp) (f' := Complex.exp) (C := 1)
    (fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt) (fun x hx => by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 hx) hw hz
  rwa [one_mul] at k

theorem mult_sub_sq_le {ζ ζ' : ℂ} (hζ : 0 ≤ ζ.re) (hζ' : 0 ≤ ζ'.re) {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) (k : ℕ) : ‖mult e ζ k - mult e ζ' k‖ ^ 2 ≤ 2 * ‖ζ - ζ'‖ * e k := by
  have h1 : ‖mult e ζ k - mult e ζ' k‖ ≤ ‖ζ - ζ'‖ * e k := by
    rw [mult_of_nonneg e hζ, mult_of_nonneg e hζ']
    refine (norm_exp_sub_exp_le ?_ ?_).trans (le_of_eq ?_)
    · rw [Complex.neg_re, Complex.re_mul_ofReal]; exact neg_nonpos.2 (mul_nonneg hζ (he k))
    · rw [Complex.neg_re, Complex.re_mul_ofReal]; exact neg_nonpos.2 (mul_nonneg hζ' (he k))
    · rw [show -(ζ * (e k : ℂ)) - -(ζ' * (e k : ℂ)) = -((ζ - ζ') * (e k : ℂ)) by ring, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he k)]
  have h2 : ‖mult e ζ k - mult e ζ' k‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [norm_mult_le he ζ k, norm_mult_le he ζ' k])
  calc ‖mult e ζ k - mult e ζ' k‖ ^ 2 = ‖mult e ζ k - mult e ζ' k‖ * ‖mult e ζ k - mult e ζ' k‖ := sq _
    _ ≤ 2 * (‖ζ - ζ'‖ * e k) := mul_le_mul h2 h1 (norm_nonneg _) two_pos.le
    _ = _ := by ring

variable (b)

/-- **One modulus of continuity on the closed half plane for all states of energy at most `κ`.** -/
theorem evo_sub_sq_le {ζ ζ' : ℂ} (hζ : 0 ≤ ζ.re) (hζ' : 0 ≤ ζ'.re) {x : H} {κ : ℝ} (hx : EnergyLe b E x κ) :
    ‖evo b hE ζ x - evo b hE ζ' x‖ ^ 2 ≤ 2 * ‖ζ - ζ'‖ * κ := by
  obtain ⟨h1, h2⟩ := hx.summable hE
  have h3 := h1.hasSum.mul_left (2 * ‖ζ - ζ'‖)
  refine (hasSum_le (fun k => ?_) (hasSum_sq b (evo b hE ζ x - evo b hE ζ' x)) h3).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [inner_sub_right, coef_evo, coef_evo, ← sub_mul, norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mult_sub_sq_le hζ hζ' hE k) (sq_nonneg _)

theorem re_nonneg_of_closure {ζ : ℂ} (hζ : ζ ∈ closure {ζ : ℂ | 0 < ζ.re}) : 0 ≤ ζ.re := by
  have h : closure {ζ : ℂ | 0 < ζ.re} ⊆ {ζ : ℂ | 0 ≤ ζ.re} :=
    closure_minimal (fun ζ (h : 0 < ζ.re) => h.le) (isClosed_le continuous_const Complex.continuous_re)
  exact h hζ

/-- The matrix elements continue to the half plane. -/
theorem evo_diffContOnCl (x y : H) : DiffContOnCl ℂ (fun ζ => ⟪x, evo b hE ζ y⟫_ℂ) {ζ : ℂ | 0 < ζ.re} := by
  have hs : Summable fun k => ‖conj ⟪b k, x⟫_ℂ * ⟪b k, y⟫_ℂ‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) ((hasSum_sq b x).summable.add (hasSum_sq b y).summable)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖⟪b k, x⟫_ℂ‖ - ‖⟪b k, y⟫_ℂ‖), sq_nonneg ‖⟪b k, x⟫_ℂ‖, sq_nonneg ‖⟪b k, y⟫_ℂ‖]
  have h1 := diffContOnCl_tsum_exp hs hE
  have e : EqOn (fun ζ => ⟪x, evo b hE ζ y⟫_ℂ) (fun ζ : ℂ => ∑' k, conj ⟪b k, x⟫_ℂ * ⟪b k, y⟫_ℂ * Complex.exp (-(ζ * (E k : ℂ)))) (closure {ζ : ℂ | 0 < ζ.re}) := fun ζ hζ => by
    have hζ' : 0 ≤ ζ.re := re_nonneg_of_closure hζ
    show ⟪x, evo b hE ζ y⟫_ℂ = _
    rw [← (hasSum_evo b hE ζ x y).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [mult_of_nonneg E hζ']; ring
  exact ⟨h1.differentiableOn.congr fun ζ hζ => e (subset_closure hζ), h1.continuousOn.congr e⟩

end evo

/-! ## 3. From Euclidean to real time in the limit -/

/-- **Correlations with one modulus of continuity on the closed half plane that converge at every Euclidean time converge at every real time**, to the continuation of the limit. -/
theorem realTime_tendsto {L : ℝ} {K : List (Letter L) → List (Letter L) → ℂ} {w w' : List (Letter L)} {Φ : ℂ → ℂ} (h : RealTime K w w' Φ) {f : ℕ → ℂ → ℂ}
    (hd : ∀ n, DiffContOnCl ℂ (f n) {ζ : ℂ | 0 < ζ.re}) {R C : ℝ} (hb : ∀ n ζ, 0 ≤ ζ.re → ‖f n ζ‖ ≤ R)
    (hl : ∀ n ζ ζ', 0 ≤ ζ.re → 0 ≤ ζ'.re → ‖f n ζ - f n ζ'‖ ≤ C * √‖ζ - ζ'‖)
    (hK : ∀ t : ℝ≥0, Tendsto (fun n => f n ((t : ℝ) : ℂ)) atTop (𝓝 (K w (Letter.evolve t :: w')))) (τ : ℝ) :
    Tendsto (fun n => f n (τ * Complex.I)) atTop (𝓝 (Φ (τ * Complex.I))) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  -- the limit along the ultrafilter
  have hex : ∀ ζ : ℂ, 0 ≤ ζ.re → ∃ z, Tendsto (fun n => f n ζ) U (𝓝 z) := fun ζ hζ => by
    have hc : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    have hm : Metric.closedBall (0 : ℂ) R ∈ (U.map fun n => f n ζ) := by
      rw [Ultrafilter.mem_map]
      exact Filter.univ_mem' fun n => by simpa using hb n ζ hζ
    obtain ⟨z, -, hz⟩ := hc.ultrafilter_le_nhds' _ hm
    exact ⟨z, hz⟩
  have hex' : ∀ ζ : ℂ, ∃ z, 0 ≤ ζ.re → Tendsto (fun n => f n ζ) U (𝓝 z) := fun ζ => by
    by_cases hζ : 0 ≤ ζ.re
    · obtain ⟨z, hz⟩ := hex ζ hζ; exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hζ⟩
  choose F hF using hex'
  have hFl : ∀ ζ ζ', 0 ≤ ζ.re → 0 ≤ ζ'.re → ‖F ζ - F ζ'‖ ≤ C * √‖ζ - ζ'‖ := fun ζ ζ' h1 h2 =>
    le_of_tendsto ((hF ζ h1).sub (hF ζ' h2)).norm (Eventually.of_forall fun n => hl n ζ ζ' h1 h2)
  have hsq : ∀ ζ : ℂ, Tendsto (fun ζ' : ℂ => C * √‖ζ' - ζ‖) (𝓝 ζ) (𝓝 0) := fun ζ => by
    have : Continuous fun ζ' : ℂ => C * √‖ζ' - ζ‖ := by fun_prop
    simpa using this.tendsto ζ
  have hcl : ∀ ζ ∈ closure {ζ : ℂ | 0 < ζ.re}, 0 ≤ ζ.re := fun ζ hζ => re_nonneg_of_closure hζ
  have hunif : TendstoLocallyUniformlyOn f F U {ζ : ℂ | 0 < ζ.re} := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη ζ hζ
    have h0 : (0 : ℝ) < η / 3 := by positivity
    refine ⟨{ζ' | C * √‖ζ' - ζ‖ < η / 3} ∩ {ζ | 0 < ζ.re}, inter_mem (mem_nhdsWithin_of_mem_nhds ((hsq ζ).eventually (gt_mem_nhds h0))) self_mem_nhdsWithin, ?_⟩
    have h1 := (Metric.tendsto_nhds.1 (hF ζ (le_of_lt hζ))) (η / 3) h0
    filter_upwards [h1] with n hn ζ' hζ'
    have a1 := hFl ζ' ζ (le_of_lt hζ'.2) (le_of_lt hζ)
    have a2 := hl n ζ' ζ (le_of_lt hζ'.2) (le_of_lt hζ)
    have a3 : C * √‖ζ' - ζ‖ < η / 3 := hζ'.1
    rw [dist_eq_norm] at hn ⊢
    have e : F ζ' - f n ζ' = (F ζ' - F ζ) - (f n ζ - F ζ) - (f n ζ' - f n ζ) := by ring
    rw [e]
    have := norm_sub_le (F ζ' - F ζ - (f n ζ - F ζ)) (f n ζ' - f n ζ)
    have := norm_sub_le (F ζ' - F ζ) (f n ζ - F ζ)
    linarith
  have hO : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hRT : RealTime K w w' F := by
    refine ⟨⟨hunif.differentiableOn (Eventually.of_forall fun n => (hd n).differentiableOn) hO, fun ζ hζ => ?_⟩, fun t => ?_⟩
    · rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ((hsq ζ).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with ζ' hζ'
      exact hFl ζ' ζ (hcl _ hζ') (hcl _ hζ)
    · exact tendsto_nhds_unique (hF _ (by simp)) ((hK t).mono_left hU)
  rw [h.unique hRT τ]
  exact hF _ (by simp)

/-! ## 4. Scales -/

section scales

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) {E : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k)

theorem mult_real (E : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : mult E ((s : ℝ) : ℂ) k = ((Real.exp (-(s * E k)) : ℝ) : ℂ) := by
  rw [mult_of_nonneg E (by simpa using hs)]; push_cast; rfl

theorem mult_imag (E : ℕ → ℝ) (τ : ℝ) (k : ℕ) : mult E (-(τ : ℂ) * Complex.I) k = Complex.exp (Complex.I * ((τ * E k : ℝ) : ℂ)) := by
  rw [mult_of_nonneg E (by simp)]; congr 1; push_cast; ring

/-- One energy: the time `T` sees only the energies near `1/T`. -/
theorem band {T η N e τ : ℝ} (hT : 0 < T) (hη : 0 < η) (hN : 0 < N) (he : 0 ≤ e) (hτ : |τ| ≤ T) :
    ‖Complex.exp (Complex.I * ((τ * e : ℝ) : ℂ)) - 1‖ ^ 2 ≤
      η ^ 2 + 16 * (Real.exp (-(T / (4 * N) * e)) - Real.exp (-(4 * T / η * e))) ^ 2 + 4 * T / N * e := by
  have h1 : ‖Complex.exp (Complex.I * ((τ * e : ℝ) : ℂ)) - 1‖ ≤ T * e := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right hτ he
  have h2 : ‖Complex.exp (Complex.I * ((τ * e : ℝ) : ℂ)) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
  have h2' : ‖Complex.exp (Complex.I * ((τ * e : ℝ) : ℂ)) - 1‖ ^ 2 ≤ 4 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (by norm_num)
  have p1 : 0 ≤ 16 * (Real.exp (-(T / (4 * N) * e)) - Real.exp (-(4 * T / η * e))) ^ 2 := by positivity
  have p2 : 0 ≤ 4 * T / N * e := by positivity
  rcases le_total (T * e) η with h | h
  · have := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h) 2
    linarith
  rcases le_total N (T * e) with h' | h'
  · have : 4 ≤ 4 * T / N * e := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN]; linarith
    linarith [sq_nonneg η]
  · have a1 : T / (4 * N) * e ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have a2 : 4 ≤ 4 * T / η * e := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
    have b1 : 3 / 4 ≤ Real.exp (-(T / (4 * N) * e)) := by
      have := Real.add_one_le_exp (-(T / (4 * N) * e)); linarith
    have b2 : Real.exp (-(4 * T / η * e)) ≤ 1 / 5 := by
      have c1 : Real.exp (-(4 * T / η * e)) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      have c2 : Real.exp (-4) ≤ 1 / 5 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
      exact c1.trans c2
    have b3 : (11 / 20 : ℝ) ^ 2 ≤ (Real.exp (-(T / (4 * N) * e)) - Real.exp (-(4 * T / η * e))) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [sq_nonneg η]

/-- **What moves in the time `T` has energy near `1/T`.** -/
theorem evo_real_sub_le {T η N τ : ℝ} (hT : 0 < T) (hη : 0 < η) (hN : 0 < N) (hτ : |τ| ≤ T) {x : H} {κ : ℝ} (hx : EnergyLe b E x κ) :
    ‖evo b hE (-(τ : ℂ) * Complex.I) x - x‖ ^ 2 ≤
      η ^ 2 * ‖x‖ ^ 2 + 16 * ‖evo b hE ((T / (4 * N) : ℝ) : ℂ) x - evo b hE ((4 * T / η : ℝ) : ℂ) x‖ ^ 2 + 4 * T / N * κ := by
  obtain ⟨h1, h2⟩ := hx.summable hE
  have s1 := (hasSum_sq b x).mul_left (η ^ 2)
  have s2 := (hasSum_sq b (evo b hE ((T / (4 * N) : ℝ) : ℂ) x - evo b hE ((4 * T / η : ℝ) : ℂ) x)).mul_left 16
  have s3 := h1.hasSum.mul_left (4 * T / N)
  refine (hasSum_le (fun k => ?_) (hasSum_sq b (evo b hE (-(τ : ℂ) * Complex.I) x - x)) ((s1.add s2).add s3)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have k1 := mul_le_mul_of_nonneg_right (band hT hη hN (hE k) hτ) (sq_nonneg ‖⟪b k, x⟫_ℂ‖)
  have e1 : ‖⟪b k, evo b hE (-(τ : ℂ) * Complex.I) x - x⟫_ℂ‖ ^ 2 = ‖Complex.exp (Complex.I * ((τ * E k : ℝ) : ℂ)) - 1‖ ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2 := by
    rw [inner_sub_right, coef_evo, mult_imag, ← sub_one_mul, norm_mul, mul_pow]
  have e2 : ‖⟪b k, evo b hE ((T / (4 * N) : ℝ) : ℂ) x - evo b hE ((4 * T / η : ℝ) : ℂ) x⟫_ℂ‖ ^ 2 =
      (Real.exp (-(T / (4 * N) * E k)) - Real.exp (-(4 * T / η * E k))) ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2 := by
    rw [inner_sub_right, coef_evo, coef_evo, mult_real E (by positivity), mult_real E (by positivity), ← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [e1, e2]
  linarith

/-- **The scales share the state.** -/
theorem sum_scales_le {s : ℕ → ℝ} (hs : Antitone s) (h0 : ∀ j, 0 ≤ s j) (x : H) (J : ℕ) :
    ∑ j ∈ Finset.range J, ‖evo b hE ((s (j + 1) : ℝ) : ℂ) x - evo b hE ((s j : ℝ) : ℂ) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have k := hasSum_sum fun j (_ : j ∈ Finset.range J) => hasSum_sq b (evo b hE ((s (j + 1) : ℝ) : ℂ) x - evo b hE ((s j : ℝ) : ℂ) x)
  refine hasSum_le (fun k => ?_) k (hasSum_sq b x)
  have e : ∀ j, ‖⟪b k, evo b hE ((s (j + 1) : ℝ) : ℂ) x - evo b hE ((s j : ℝ) : ℂ) x⟫_ℂ‖ ^ 2 =
      (Real.exp (-(s (j + 1) * E k)) - Real.exp (-(s j * E k))) ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2 := fun j => by
    rw [inner_sub_right, coef_evo, coef_evo, mult_real E (h0 _), mult_real E (h0 _), ← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  simp only [e]
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  have hle : ∀ j, (Real.exp (-(s (j + 1) * E k)) - Real.exp (-(s j * E k))) ^ 2 ≤ Real.exp (-(s (j + 1) * E k)) - Real.exp (-(s j * E k)) := fun j => by
    have a1 : Real.exp (-(s j * E k)) ≤ Real.exp (-(s (j + 1) * E k)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hs (Nat.le_succ j)) (hE k)))
    have a2 : Real.exp (-(s (j + 1) * E k)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (h0 _) (hE k)))
    have a3 := Real.exp_pos (-(s j * E k))
    nlinarith
  refine (Finset.sum_le_sum fun j _ => hle j).trans ?_
  rw [Finset.sum_range_sub fun j => Real.exp (-(s j * E k))]
  have a2 : Real.exp (-(s J * E k)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (h0 _) (hE k)))
  linarith [Real.exp_pos (-(s 0 * E k))]

/-! ## 5. A small commutator leaves the state at rest -/

theorem hasSum_im (τ : ℝ) (x : H) : HasSum (fun k => ‖⟪b k, x⟫_ℂ‖ ^ 2 * Real.sin (τ * E k)) (⟪x, evo b hE (-(τ : ℂ) * Complex.I) x⟫_ℂ).im := by
  refine (Complex.hasSum_im (hasSum_evo b hE (-(τ : ℂ) * Complex.I) x x)).congr_fun fun k => ?_
  rw [mult_imag, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, mul_comm]

theorem integral_sin_scaled {T e : ℝ} (he : 0 < e) : ∫ τ in (0 : ℝ)..T, Real.sin (τ * e) = (1 - Real.cos (T * e)) / e := by
  rw [intervalIntegral.integral_comp_mul_right (fun u => Real.sin u) he.ne', integral_sin, zero_mul, Real.cos_zero, smul_eq_mul]
  field_simp

/-- One energy: rest against the time average of the sine. -/
theorem rest_le {T t e : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (he : 0 ≤ e) :
    1 - Real.exp (-(t * e)) ≤ 5 * t / T ^ 2 * (∫ τ in (0 : ℝ)..T, Real.sin (τ * e)) + T * e := by
  rcases he.eq_or_lt with rfl | he
  · simp
  rw [integral_sin_scaled he]
  have h0 : 0 ≤ 5 * t / T ^ 2 * ((1 - Real.cos (T * e)) / e) := mul_nonneg (by positivity) (div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) he.le)
  rcases le_total 1 (T * e) with h | h
  · linarith [Real.exp_pos (-(t * e))]
  · have k1 : 1 - Real.exp (-(t * e)) ≤ t * e := by linarith [Real.one_sub_le_exp_neg (t * e)]
    have hTe : 0 < T * e := by positivity
    have k4 : (T * e) ^ 2 / 5 ≤ 1 - Real.cos (T * e) := by
      have hp := Real.pi_gt_three
      have c1 : 2 / Real.pi * (T * e / 2) ≤ Real.sin (T * e / 2) := Real.mul_le_sin (by positivity) (by linarith)
      have c2 : T * e / 3.15 ≤ Real.sin (T * e / 2) := by
        refine le_trans ?_ c1
        rw [show 2 / Real.pi * (T * e / 2) = T * e / Real.pi by ring]
        exact div_le_div_of_nonneg_left hTe.le Real.pi_pos Real.pi_lt_d2.le
      have c3 := pow_le_pow_left₀ (by positivity) c2 2
      have c4 : Real.cos (T * e) = 1 - 2 * Real.sin (T * e / 2) ^ 2 := by
        rw [show T * e = 2 * (T * e / 2) by ring, Real.cos_two_mul, show 2 * (T * e / 2) / 2 = T * e / 2 by ring]
        linarith [Real.sin_sq_add_cos_sq (T * e / 2)]
      rw [c4]
      rw [div_pow] at c3
      have c5 : (T * e) ^ 2 / 10 ≤ (T * e) ^ 2 / 3.15 ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)
      linarith
    have k5 : t * e ≤ 5 * t / T ^ 2 * ((1 - Real.cos (T * e)) / e) := by
      have : 5 * t / T ^ 2 * ((T * e) ^ 2 / 5 / e) = t * e := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right k4 he.le) (by positivity)
    linarith

/-- **A commutator small against the time leaves the state at rest.** -/
theorem still_of_integral {T t δ : ℝ} (hT : 0 < T) (ht : 0 ≤ t) {x : H} {κ : ℝ} (hx : EnergyLe b E x κ)
    (h : ∫ τ in (0 : ℝ)..T, (⟪x, evo b hE (-(τ : ℂ) * Complex.I) x⟫_ℂ).im ≤ δ * T ^ 2) :
    ‖x‖ ^ 2 - (⟪x, evo b hE ((t : ℝ) : ℂ) x⟫_ℂ).re ≤ 5 * t * δ + T * κ := by
  obtain ⟨h1, h2⟩ := hx.summable hE
  -- the integral of the sum
  have s1 : HasSum (fun k => ∫ τ in (0 : ℝ)..T, ‖⟪b k, x⟫_ℂ‖ ^ 2 * Real.sin (τ * E k)) (∫ τ in (0 : ℝ)..T, (⟪x, evo b hE (-(τ : ℂ) * Complex.I) x⟫_ℂ).im) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => ‖⟪b k, x⟫_ℂ‖ ^ 2) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun τ => ‖⟪b k, x⟫_ℂ‖ ^ 2 * Real.sin (τ * E k)).aestronglyMeasurable
    · refine Eventually.of_forall fun τ _ => ?_
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)
    · exact Eventually.of_forall fun _ _ => (hasSum_sq b x).summable
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun τ _ => hasSum_im b hE τ x
  -- the rest
  have s2 : HasSum (fun k => ‖⟪b k, x⟫_ℂ‖ ^ 2 * (1 - Real.exp (-(t * E k)))) (‖x‖ ^ 2 - (⟪x, evo b hE ((t : ℝ) : ℂ) x⟫_ℂ).re) := by
    refine ((hasSum_sq b x).sub (Complex.hasSum_re (hasSum_evo b hE ((t : ℝ) : ℂ) x x))).congr_fun fun k => ?_
    rw [mult_real E ht, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have s3 := (s1.mul_left (5 * t / T ^ 2)).add (h1.hasSum.mul_left T)
  refine (hasSum_le (fun k => ?_) s2 s3).trans ?_
  · rw [intervalIntegral.integral_const_mul]
    have k := mul_le_mul_of_nonneg_left (rest_le hT ht (hE k)) (sq_nonneg ‖⟪b k, x⟫_ℂ‖)
    linarith
  · have a1 : 5 * t / T ^ 2 * (∫ τ in (0 : ℝ)..T, (⟪x, evo b hE (-(τ : ℂ) * Complex.I) x⟫_ℂ).im) ≤ 5 * t / T ^ 2 * (δ * T ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    have a2 : 5 * t / T ^ 2 * (δ * T ^ 2) = 5 * t * δ := by field_simp
    have a3 := mul_le_mul_of_nonneg_left h2 hT.le
    linarith

end scales

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.evo_sub_sq_le
#print axioms RH.GravityLaw.CircleTime.realTime_tendsto
#print axioms RH.GravityLaw.CircleTime.evo_real_sub_le
#print axioms RH.GravityLaw.CircleTime.sum_scales_le
#print axioms RH.GravityLaw.CircleTime.still_of_integral
