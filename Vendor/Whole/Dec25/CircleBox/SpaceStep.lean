import Vendor.Whole.Dec25.CircleBox.SpaceTrotter
import Vendor.Whole.Dec25.CircleBox.SmallCoupling

/-!
# The partition function with the time cut into `2^n` steps, and its limit

`Zst T ε t n N` is the integral over an array of `2^{n+1} × N` points of the table: `2^{n+1}` times on a circle of length `t`, heat kernels
along the time, and the weight `e^{-(t/2^n) ε c}` of the coupling `c` of the `N` tables at every second time. As an operator in the time it
is `Tr (e^{-sA/2} e^{-sεc} e^{-sA/2})^{2^n}`, `s = t/2^n`.

* `finite_trace`: it is finite and equals `∑ μ_j^{2^n}`, the `μ_j ≥ 0` the eigenvalues of that operator.
* `Zst_tendsto`: **it tends to `Tr e^{-tH}`**, `H` the coupled Hamiltonian, for every `N ≥ 1`, `ε ≥ 0`, `t > 0`. No hypothesis.
* `Mst T ε t n r`: two tables with half the coupling read on the coarse times of level `n` and half on the fine times of level
  `n + 1 + r`. `Mst_lower`: it is at least `Tr e^{-tH} - δ` from some `n` on, **whatever `r` is**. This is what keeps the mass of the
  transfer operator along the circle from escaping to zero, so that the list of numbers is right from `N = 2` on.

Used by name: `exists_tk` (`SpaceHeat.lean`), `fold`, `fold_iter`, `cyc_trace` (`SpaceLoops.lean`), `upper_sum`, `slow_word`, `lower_sum`
(`SpaceTrotter.lean`), `ManyPoints.exists_eigenbasis`. New: the statements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints MeasureTheory Filter Set Function UpperHalfPlane RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate InnerProductSpace Real

variable {κ : Type*} (T : WaveSystem κ)

/-! ## 1. The kernels -/

/-- The heat kernel of the table at the time `s` (`0` for `s ≤ 0`). -/
def tk (s : ℝ) : ℍ → ℍ → ℝ≥0∞ := if hs : 0 < s then (exists_tk T hs).choose else fun _ _ => 0

theorem tk_spec {s : ℝ} (hs : 0 < s) : Measurable (uncurry (tk T s)) ∧ (∀ x y, tk T s x y = tk T s y x) ∧
    (∃ A : H →L[ℂ] H, HasK muT A (tk T s) ∧ ∀ j, A (T.b j) = ((Real.exp (-(s * T.ev j)) : ℝ) : ℂ) • T.b j) ∧
    ∀ (N : ℕ) [NeZero N], HasK (muN N) (heatN T N hs.le) fun z z' => ∏ i, tk T s (z i) (z' i) := by
  unfold tk
  rw [dif_pos hs]
  exact (exists_tk T hs).choose_spec

/-- The heat kernel of `N` tables. -/
def tkN (N : ℕ) (s : ℝ) (z z' : Fin N → ℍ) : ℝ≥0∞ := ∏ i, tk T s (z i) (z' i)

theorem tkN_symm (N : ℕ) {s : ℝ} (hs : 0 < s) (z z' : Fin N → ℍ) : tkN T N s z z' = tkN T N s z' z :=
  Finset.prod_congr rfl fun _ _ => (tk_spec T hs).2.1 _ _

theorem tkN_hasK (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) : HasK (muN N) (heatN T N hs.le) (tkN T N s) := (tk_spec T hs).2.2.2 N

/-- The weight on the left of a kernel. -/
def wk {N : ℕ} (θ : ℝ) (K : (Fin N → ℍ) → (Fin N → ℍ) → ℝ≥0∞) : (Fin N → ℍ) → (Fin N → ℍ) → ℝ≥0∞ :=
  fun x y => ENNReal.ofReal (wt θ x) * K x y

/-- The kernel of `e^{-hA} e^{-θc} e^{-hA}`. -/
def sK (N : ℕ) (h θ : ℝ) : (Fin N → ℍ) → (Fin N → ℍ) → ℝ≥0∞ := kc (muN N) (tkN T N h) (wk θ (tkN T N h))

theorem HasK.weight {N : ℕ} {A : HN N →L[ℂ] HN N} {K : (Fin N → ℍ) → (Fin N → ℍ) → ℝ≥0∞} (h : HasK (muN N) A K) {θ : ℝ} (hθ : 0 ≤ θ) :
    HasK (muN N) (mulW N hθ ∘L A) (wk θ K) := h.mul_left (measurable_wt θ) (wt_nonneg θ) (wt_le_one hθ) (mulW_ae hθ)

theorem kc_wk_symm {N : ℕ} {K : (Fin N → ℍ) → (Fin N → ℍ) → ℝ≥0∞} (hs : ∀ x y, K x y = K y x) (θ : ℝ) (x y : Fin N → ℍ) :
    kc (muN N) K (wk θ K) x y = kc (muN N) K (wk θ K) y x := by
  refine lintegral_congr fun z => ?_
  unfold wk
  rw [hs x z, hs z y]
  ring

theorem sK_hasK (N : ℕ) [NeZero N] {h θ : ℝ} (hh : 0 < h) (hθ : 0 ≤ θ) : HasK (muN N) (sand T N hh.le hθ) (sK T N h θ) :=
  (tkN_hasK T N hh).comp ((tkN_hasK T N hh).weight hθ)

theorem sK_symm (N : ℕ) {h : ℝ} (hh : 0 < h) (θ : ℝ) (x y : Fin N → ℍ) : sK T N h θ x y = sK T N h θ y x :=
  kc_wk_symm (tkN_symm T N hh) θ x y

theorem sK_le (N : ℕ) {h θ : ℝ} (hθ : 0 ≤ θ) (x y : Fin N → ℍ) : sK T N h θ x y ≤ kc (muN N) (tkN T N h) (tkN T N h) x y :=
  lintegral_mono fun z => mul_le_mul' le_rfl (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (wt_le_one hθ z)))

/-- The uncoupled loops. -/
theorem cyc_heat (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) (r : ℕ) : cyc (muN N) (r + 1) (kc (muN N) (tkN T N h) (tkN T N h)) ≠ ∞ ∧
    (cyc (muN N) (r + 1) (kc (muN N) (tkN T N h) (tkN T N h))).toReal = tableZ T (2 ^ (r + 1) * (2 * h)) ^ N := by
  have hK := (tkN_hasK T N hh).comp (tkN_hasK T N hh)
  rw [heatN_comp] at hK
  obtain ⟨h1, h2⟩ := cyc_trace hK (fun x y => lintegral_congr fun z => by
    rw [tkN_symm T N hh x z, tkN_symm T N hh z y, mul_comm]) r (spec0 T N).e
  refine ⟨h1, h2.unique ((hasSum_zero T N (by positivity : 0 < 2 ^ (r + 1) * (2 * h))).congr_fun fun n => ?_)⟩
  have hp : ∀ m : ℕ, (heatN T N (add_nonneg hh.le hh.le) ^ m) ((spec0 T N).e n) =
      ((Real.exp (-((h + h) * lamN T N n 0)) ^ m : ℝ) : ℂ) • (spec0 T N).e n := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heatN_basis, smul_smul, ← Complex.ofReal_mul, pow_succ]
  rw [hp, norm_smul, (spec0 T N).e.orthonormal.1 n, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The operator of one step has a Hilbert basis of eigenvectors, with nonnegative eigenvalues. -/
theorem exists_sand_eigen (N : ℕ) [NeZero N] {h θ : ℝ} (hh : 0 < h) (hθ : 0 ≤ θ) : ∃ (ι : Type) (_ : Countable ι)
    (u : HilbertBasis ι ℂ (HN N)) (μ : ι → ℝ), (∀ j, sand T N hh.le hθ (u j) = (μ j : ℂ) • u j) ∧ ∀ j, 0 ≤ μ j := by
  classical
  have hsep := separable_HN T N
  obtain ⟨ι, u, lam, hu⟩ := exists_eigenbasis (sK_hasK T N hh hθ).compact fun f g => sand_symm T N hh.le hθ f g
  have hself : ∀ i, ⟪u i, u i⟫_ℂ = 1 := fun i => by rw [orthonormal_iff_ite.1 u.orthonormal, if_pos rfl]
  have hreal : ∀ i, lam i = ((lam i).re : ℂ) := fun i => by
    have h1 := sand_symm T N hh.le hθ (u i) (u i)
    rw [hu, inner_smul_left, inner_smul_right, hself, mul_one, mul_one] at h1
    exact (Complex.conj_eq_iff_re.1 h1).symm
  refine ⟨ι, countable_of_orthonormal u.orthonormal, u, fun i => (lam i).re, fun i => by rw [← hreal]; exact hu i, fun i => ?_⟩
  have h2 : (⟪u i, sand T N hh.le hθ (u i)⟫_ℂ).re = (lam i).re := by rw [hu, inner_smul_right, hself, mul_one]
  show 0 ≤ (lam i).re
  rw [← h2, sand_apply, ← heatN_symm, re_inner_mulW]
  exact integral_nonneg fun z => mul_nonneg (wt_nonneg _ z) (by positivity)

theorem eigen_pow {N : ℕ} {X : HN N →L[ℂ] HN N} {u : HN N} {μ : ℝ} (hμ : 0 ≤ μ) (hu : ‖u‖ = 1) (h : X u = (μ : ℂ) • u) (r : ℕ) :
    ‖(X ^ 2 ^ r) u‖ ^ 2 = μ ^ 2 ^ (r + 1) := by
  have hp : ∀ m : ℕ, (X ^ m) u = ((μ ^ m : ℝ) : ℂ) • u := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, ← Complex.ofReal_mul, pow_succ]
  rw [hp, norm_smul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, pow_succ]

/-! ## 2. The finite step -/

/-- **The partition function with the time cut into steps**: an integral over `2^{n+1} × N` points, the new times integrated out. -/
def Zst (ε t : ℝ) (n N : ℕ) : ℝ≥0∞ := cyc (muN N) n (sK T N (t / 2 ^ (n + 1)) (t / 2 ^ n * ε))

section finite

variable (N : ℕ) [NeZero N] {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t)
include hε ht

/-- **At a finite step it is the trace of a power**, `n = r + 1`. -/
theorem finite_trace (r : ℕ) : Zst T ε t (r + 1) N ≠ ∞ ∧ ∃ (ι : Type) (μ : ι → ℝ), (∀ j, 0 ≤ μ j) ∧
    HasSum (fun j => μ j ^ 2 ^ (r + 1)) (Zst T ε t (r + 1) N).toReal := by
  have hh : 0 < t / 2 ^ (r + 1 + 1) := by positivity
  have hθ : 0 ≤ t / 2 ^ (r + 1) * ε := by positivity
  obtain ⟨ι, _, u, μ, h1, h2⟩ := exists_sand_eigen T N hh hθ
  obtain ⟨h3, h4⟩ := cyc_trace (sK_hasK T N hh hθ) (sK_symm T N hh _) r u
  exact ⟨h3, ι, μ, h2, h4.congr_fun fun j => (eigen_pow (h2 j) (u.orthonormal.1 j) (h1 j) r).symm⟩

theorem Zst_upper {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Zst T ε t n N ≠ ∞ ∧ (Zst T ε t n N).toReal ≤ circleZ T ε t N + δ := by
  set C₁ := tableZ T t ^ N with hC₁
  set C₂ := tableZ T (t / 2) ^ N with hC₂
  have hC₂0 : 0 ≤ C₂ := pow_nonneg ((Real.exp_pos _).le.trans (tableZ_ge T (half_pos ht))) N
  set θ := min 1 (δ / (2 * (C₂ + 1))) with hθdef
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hθ2 : θ * C₂ ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hC₂0).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hs0 : Tendsto (fun q : ℕ => t / 2 ^ (q + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul t
    rw [mul_zero] at h1
    refine ((tendsto_add_atTop_iff_nat 2).2 h1).congr fun q => ?_
    rw [one_div, inv_pow]; rfl
  have e1 : Tendsto (fun q : ℕ => C₁ / θ ^ 2 * errU N ε t (-(2 * Real.log θ)) (t / 2 ^ (q + 2))) atTop (𝓝 0) := by
    have := ((errU_tendsto N (ε := ε) t (-(2 * Real.log θ))).comp hs0).const_mul (C₁ / θ ^ 2)
    rwa [mul_zero] at this
  have e2 : Tendsto (fun q : ℕ => t / 2 ^ (q + 2) * ε ^ 2 * cD N) atTop (𝓝 0) := by
    have := (hs0.mul_const (ε ^ 2)).mul_const (cD N)
    rwa [zero_mul, zero_mul] at this
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((e1.eventually (gt_mem_nhds (half_pos hδ))).and
    (e2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  refine ⟨q₀ + 2, fun n hn => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k1, k2⟩ := hq₀ q (by omega)
  set s := t / 2 ^ (q + 2) with hsdef
  have hs : 0 < s := by positivity
  have hhs : t / 2 ^ (q + 2 + 1) = s / 2 := by rw [hsdef, pow_succ 2 (q + 2)]; field_simp
  have hθs : 0 ≤ s * ε := mul_nonneg hs.le hε
  have hZ : ∀ m, cyc (muN N) m (sK T N (s / 2) (s * ε)) ≤ cyc (muN N) m (kc (muN N) (tkN T N (s / 2)) (tkN T N (s / 2))) := fun m =>
    cyc_mono (muN N) m (sK_le T N hθs)
  obtain ⟨ι, _, u, μ, h1, h2⟩ := exists_sand_eigen T N (half_pos hs) hθs
  have hsum : ∀ r, cyc (muN N) (r + 1) (sK T N (s / 2) (s * ε)) ≠ ∞ ∧
      HasSum (fun j => μ j ^ 2 ^ (r + 1)) (cyc (muN N) (r + 1) (sK T N (s / 2) (s * ε))).toReal := fun r => by
    obtain ⟨h3, h4⟩ := cyc_trace (sK_hasK T N (half_pos hs) hθs) (sK_symm T N (half_pos hs) _) r u
    exact ⟨h3, h4.congr_fun fun j => (eigen_pow (h2 j) (u.orthonormal.1 j) (h1 j) r).symm⟩
  have hbd : ∀ r, (cyc (muN N) (r + 1) (sK T N (s / 2) (s * ε))).toReal ≤ tableZ T (2 ^ (r + 1) * s) ^ N := fun r => by
    obtain ⟨h5, h6⟩ := cyc_heat T N (half_pos hs) r
    have := ENNReal.toReal_mono h5 (hZ (r + 1))
    rw [h6] at this
    rwa [show 2 * (s / 2) = s by ring] at this
  have hE : Zst T ε t (q + 2) N = cyc (muN N) (q + 1 + 1) (sK T N (s / 2) (s * ε)) := by unfold Zst; rw [hhs]
  rw [hE]
  refine ⟨(hsum (q + 1)).1, ?_⟩
  have hpos2 : (2 : ℝ) ^ (q + 2) ≠ 0 := by positivity
  have h7 := upper_sum T N hε hs ht k2.le u h1 h2 (k := 2 ^ (q + 1)) (by rw [← pow_succ', hsdef]; push_cast; field_simp)
    (by rw [← pow_succ']; exact (hsum (q + 1)).2) (hsum q).2 (C₁ := C₁) (C₂ := C₂)
    ((hbd (q + 1)).trans (le_of_eq (by rw [hC₁, hsdef]; congr 2; field_simp)))
    ((hbd q).trans (le_of_eq (by rw [hC₂, hsdef, show q + 2 = q + 1 + 1 from rfl, pow_succ 2 (q + 1)]; congr 2; field_simp)))
    hθ (min_le_left _ _)
  linarith

theorem Zst_lower {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, circleZ T ε t N - δ ≤ (Zst T ε t n N).toReal := by
  obtain ⟨n₀, hn₀⟩ := lower_sum T N hε ht hδ
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hh : 0 < t / 2 ^ (m + 1 + 1) := by positivity
  have hθ : 0 ≤ t / 2 ^ (m + 1) * ε := by positivity
  have h1 := (cyc_trace (sK_hasK T N hh hθ) (sK_symm T N hh _) m (specE N T hε).e).2
  refine hn₀ m (by omega) _ ?_ _ h1
  have hG : ∀ F : Core N, Gd N (cv none F) (sand T N hh.le hθ) (heatN T N hh.le * mulW N hθ * heatN T N hh.le) _ _ := fun F =>
    (gd_heat T N hh.le F).mul ((gd_weight N hθ F).mul (gd_heat T N hh.le F))
  refine ⟨sand_symm T N hh.le hθ, norm_sand_le T N hh.le hθ, fun F => ?_⟩
  have h3 := (hG F).loss
  have e1 : (⟪cv none F, cv none F⟫_ℂ).re = ‖cv none F‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [inner_sub_right, Complex.sub_re, e1] at h3
  refine h3.trans (le_of_eq ?_)
  have hs : t / 2 ^ (m + 1) = 2 * (t / 2 ^ (m + 1 + 1)) := by rw [pow_succ 2 (m + 1)]; field_simp
  unfold enQ
  rw [hs]
  ring

/-- **The partition function with the time cut into steps tends to the trace of `e^{-tH}`.** -/
theorem Zst_tendsto : Tendsto (fun n => (Zst T ε t n N).toReal) atTop (𝓝 (circleZ T ε t N)) := by
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  obtain ⟨n₁, h1⟩ := Zst_upper T N hε ht (half_pos hδ)
  obtain ⟨n₂, h2⟩ := Zst_lower T N hε ht (half_pos hδ)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have a := (h1 n ((le_max_left _ _).trans hn)).2
  have b := h2 n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end finite

/-! ## 3. Two tables with the coupling read on two sets of times -/

/-- Half the coupling at the `2^n` coarse times, half at the `2^{n+1+r}` fine ones. -/
def Mst (ε t : ℝ) (n r : ℕ) : ℝ≥0∞ := ∫⁻ ω : Lev (n + 1 + r + 1) → Fin 2 → ℍ,
  ((∏ i : Lev n, ENNReal.ofReal (wt (t / 2 ^ n * (ε / 2)) (ω (emb (n + 1) (r + 1) (i, true))))) *
    ∏ i : Lev (n + 1 + r), ENNReal.ofReal (wt (t / 2 ^ (n + 1 + r) * (ε / 2)) (ω (i, true)))) *
    ∏ i, tkN T 2 (t / 2 ^ (n + 1 + r + 1)) (ω i) (ω (lsucc (n + 1 + r + 1) i)) ∂Measure.pi fun _ => muN 2

variable {ε t : ℝ}

/-- The kernel of `X^{2^r} e^{-θc} X^{2^r}`. -/
def mK (ε t : ℝ) (n r : ℕ) : (Fin 2 → ℍ) → (Fin 2 → ℍ) → ℝ≥0∞ :=
  kc (muN 2) ((sqk (muN 2))^[r] (sK T 2 (t / 2 ^ (n + 1 + r + 1)) (t / 2 ^ (n + 1 + r) * (ε / 2))))
    (wk (t / 2 ^ n * (ε / 2)) ((sqk (muN 2))^[r] (sK T 2 (t / 2 ^ (n + 1 + r + 1)) (t / 2 ^ (n + 1 + r) * (ε / 2)))))

theorem measurable_ofReal_wt {N : ℕ} (θ : ℝ) : Measurable fun z : Fin N → ℍ => ENNReal.ofReal (wt θ z) :=
  ENNReal.measurable_ofReal.comp (measurable_wt θ)

/-- Folding a loop with weights `w₁` on the newest points and `w₂` on the points that were new at the level `n + 1`. -/
theorem mixed_fold {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] (n r : ℕ) {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K))
    {w₁ w₂ : Y → ℝ≥0∞} (h1 : Measurable w₁) (h2 : Measurable w₂) :
    ∫⁻ ω : Lev (n + 1 + r + 1) → Y, ((∏ i : Lev n, w₂ (ω (emb (n + 1) (r + 1) (i, true)))) * ∏ i : Lev (n + 1 + r), w₁ (ω (i, true))) *
      ∏ i, K (ω i) (ω (lsucc (n + 1 + r + 1) i)) ∂Measure.pi (fun _ => ν) =
    cyc ν n (kc ν ((sqk ν)^[r] (kc ν K fun x y => w₁ x * K x y)) fun x y => w₂ x * (sqk ν)^[r] (kc ν K fun x y => w₁ x * K x y) x y) := by
  have hKw : Measurable (uncurry fun x y => w₁ x * K x y) := (h1.comp measurable_fst).mul hK
  have hsKm : Measurable (uncurry (kc ν K fun x y => w₁ x * K x y)) := measurable_kc hK hKw
  let F : (Lev (n + 1) → Y) → ℝ≥0∞ := fun ω => ∏ i : Lev n, w₂ (ω (i, true))
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    h2.comp (measurable_pi_apply (X := fun _ : Lev (n + 1) => Y) (i, true))
  have hFe : Measurable fun ω : Lev (n + 1 + r) → Y => F fun i => ω (emb (n + 1) r i) :=
    hF.comp (measurable_pi_lambda (fun (ω : Lev (n + 1 + r) → Y) i => ω (emb (n + 1) r i)) fun i => measurable_pi_apply _)
  have step1 := fold ν (lsucc (n + 1 + r)) hFe hK hKw
  have step2 := fold_iter ν (n + 1) r hF hsKm
  have hLm := measurable_sqk (ν := ν) hsKm r
  generalize (sqk ν)^[r] (kc ν K fun x y => w₁ x * K x y) = L at step2 hLm ⊢
  have hLw : Measurable (uncurry fun x y => w₂ x * L x y) := (h2.comp measurable_fst).mul hLm
  have step3 := fold ν (lsucc n) (F := fun _ => 1) measurable_const hLm hLw
  have e1 : ∀ ω : Lev (n + 1 + r + 1) → Y,
      ((∏ i : Lev n, w₂ (ω (emb (n + 1) (r + 1) (i, true)))) * ∏ i : Lev (n + 1 + r), w₁ (ω (i, true))) *
        ∏ i, K (ω i) (ω (lsucc (n + 1 + r + 1) i)) =
      (F fun i => ω (emb (n + 1) r i, false)) * ∏ i : Lev (n + 1 + r),
        (K (ω (i, false)) (ω (i, true)) * (w₁ (ω (i, true)) * K (ω (i, true)) (ω (lsucc (n + 1 + r) i, false)))) := fun ω => by
    have h3 : ∏ i, K (ω i) (ω (lsucc (n + 1 + r + 1) i)) = ∏ i : Lev (n + 1 + r),
        (K (ω (i, false)) (ω (i, true)) * K (ω (i, true)) (ω (lsucc (n + 1 + r) i, false))) :=
      prod_lev_succ (n + 1 + r) fun i => K (ω i) (ω (lsucc (n + 1 + r + 1) i))
    have h4 : (∏ i : Lev n, w₂ (ω (emb (n + 1) (r + 1) (i, true)))) = F fun i => ω (emb (n + 1) r i, false) := rfl
    rw [h3, h4, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => mul_left_comm _ _ _
  have e2 : ∀ ω : Lev (n + 1) → Y, F ω * ∏ i, L (ω i) (ω (lsucc (n + 1) i)) =
      1 * ∏ i : Lev n, (L (ω (i, false)) (ω (i, true)) * (w₂ (ω (i, true)) * L (ω (i, true)) (ω (lsucc n i, false)))) := fun ω => by
    have h3 : ∏ i, L (ω i) (ω (lsucc (n + 1) i)) = ∏ i : Lev n,
        (L (ω (i, false)) (ω (i, true)) * L (ω (i, true)) (ω (lsucc n i, false))) := prod_lev_succ n fun i => L (ω i) (ω (lsucc (n + 1) i))
    rw [h3, one_mul]
    show (∏ i : Lev n, w₂ (ω (i, true))) * _ = _
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_left_comm _ _ _
  refine (lintegral_congr e1).trans (step1.trans (step2.trans ((lintegral_congr e2).trans (step3.trans ?_))))
  exact lintegral_congr fun ω => one_mul _

theorem Mst_eq (ht : 0 < t) (n r : ℕ) : Mst T ε t n r = cyc (muN 2) n (mK T ε t n r) :=
  mixed_fold (muN 2) n r (tkN_hasK T 2 (by positivity : 0 < t / 2 ^ (n + 1 + r + 1))).meas
    (measurable_ofReal_wt (t / 2 ^ (n + 1 + r) * (ε / 2))) (measurable_ofReal_wt (t / 2 ^ n * (ε / 2)))

/-- **The mixed integral is not below the trace of `e^{-tH}`**, from some coarse step on and for every finer one. -/
theorem Mst_lower (hε : 0 ≤ ε) (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r,
    Mst T ε t n r ≠ ∞ ∧ circleZ T ε t 2 - δ ≤ (Mst T ε t n r).toReal := by
  obtain ⟨n₀, hn₀⟩ := lower_sum T 2 hε ht hδ
  refine ⟨n₀ + 1, fun n hn r => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Mst_eq T ht]
  have hh : 0 < t / 2 ^ (m + 1 + 1 + r + 1) := by positivity
  have h1 : 0 ≤ t / 2 ^ (m + 1 + 1 + r) * (ε / 2) := by positivity
  have h2 : 0 ≤ t / 2 ^ (m + 1) * (ε / 2) := by positivity
  have hL := (sK_hasK T 2 hh h1).pow_two r
  have hG := hL.comp (hL.weight h2)
  have hs := kc_wk_symm (sqk_symm (ν := muN 2) (sK_symm T 2 hh (t / 2 ^ (m + 1 + 1 + r) * (ε / 2))) r) (t / 2 ^ (m + 1) * (ε / 2))
  obtain ⟨k1, k2⟩ := cyc_trace hG hs m (specE 2 T hε).e
  refine ⟨k1, hn₀ m (by omega) _ ?_ _ k2⟩
  have hw := slow_word T 2 (s := t / 2 ^ (m + 1)) (ε := ε) hh.le h1 h2 (2 ^ r) (by
    have : (2 : ℝ) ^ (m + 1 + 1 + r + 1) = 2 ^ (m + 1) * 2 ^ r * 4 := by ring
    rw [this]; push_cast; field_simp) (by
    have : (2 : ℝ) ^ (m + 1 + 1 + r) = 2 ^ (m + 1) * 2 ^ r * 2 := by ring
    rw [this]; push_cast; field_simp; ring)
  rwa [mul_assoc] at hw

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.finite_trace
#print axioms RH.GravityLaw.CircleBox.Zst_tendsto
#print axioms RH.GravityLaw.CircleBox.Mst_lower
