import Mathlib

/-!
# A circle with a mirror has a list of energies

**In plain words.** Take vectors `e s`, one for each place `0 < s < a` on half a circle of length `2a`, whose products depend on the sum of the places only: `⟪e s, e t⟫ = k (s + t)`. That is what reflection positivity gives. Then `k` is a sum of exponentials with positive weights:
there is a positive measure `μ` on the energies with `k (a + β) = ∫ e^{βx} dμ(x)` for every `|β| ≤ a`.

* `atoms`: on a grid of places the step is a symmetric matrix, and its eigenvalues are the energies.
* **`energies`**: the grids get finer and the measures stay tight, so one of their limits is the measure (Prokhorov's theorem, from Mathlib).

**What it teaches.** The step from an imaginary time to a list of energies needs the mirror and nothing else.

**What it is not.** New as mathematics: it is Widder's theorem on exponentially convex functions (1934), and in physics the step of Osterwalder and Schrader for a circle (Klein and Landau 1981, Fröhlich). It was not in Mathlib or the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SphereField

open Set Filter MeasureTheory

open scoped Topology InnerProductSpace

/-! ## 1. A grid -/

section grid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The moments of a grid**: if `⟪v i, v j⟫ = a (i + j)` and the half steps are positive too, then `a m = ∑ w x^m`, with `w, x ≥ 0`. -/
theorem atoms (n : ℕ) (v : ℕ → E) (a : ℕ → ℝ) (hv : ∀ i j, i ≤ n + 1 → j ≤ n + 1 → ⟪v i, v j⟫_ℝ = a (i + j))
    (hp : ∀ c : Fin (n + 1) → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * a (i + j + 1)) :
    ∃ (r : ℕ) (w x : Fin r → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ x i) ∧ ∀ m ≤ 2 * n, a m = ∑ i, w i * x i ^ m := by
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ E, V = Submodule.span ℝ (range fun i : Fin (n + 1) => v i) := ⟨_, rfl⟩
  have hfin : FiniteDimensional ℝ V := by rw [hV]; exact FiniteDimensional.span_of_finite ℝ (finite_range _)
  have mem : ∀ i : Fin (n + 1), v i ∈ V := fun i => by rw [hV]; exact Submodule.subset_span ⟨i, rfl⟩
  let Φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ fun i : Fin (n + 1) => (⟨v i, mem i⟩ : V)
  let S : (Fin (n + 1) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ fun i : Fin (n + 1) => v (i + 1)
  have hΦ : ∀ c, ((Φ c : V) : E) = ∑ i, c i • v i := fun c => by simp [Φ, Fintype.linearCombination_apply]
  have hS : ∀ c, S c = ∑ i, c i • v (i + 1) := fun c => by simp [S, Fintype.linearCombination_apply]
  have hsurj : Function.Surjective Φ := fun u => by
    have h := hV.le u.2
    rw [← Fintype.range_linearCombination] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, Subtype.ext (by rw [hΦ, ← hc, Fintype.linearCombination_apply])⟩
  have cross : ∀ c d, ⟪S c, ((Φ d : V) : E)⟫_ℝ = ∑ i, ∑ j, c i * d j * a (i + j + 1) := fun c d => by
    rw [hS, hΦ, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hv _ _ (by omega) (by omega), show (i : ℕ) + 1 + j = i + j + 1 by omega]; ring
  have symm : ∀ c d, ⟪S c, ((Φ d : V) : E)⟫_ℝ = ⟪S d, ((Φ c : V) : E)⟫_ℝ := fun c d => by
    rw [cross, cross, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (j : ℕ) + i + 1 = i + j + 1 by omega]; ring
  obtain ⟨σ, hσ⟩ := Φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hσ' : ∀ u, Φ (σ u) = u := fun u => by simpa using congrArg (fun L : V →ₗ[ℝ] V => L u) hσ
  let P : E →L[ℝ] V := V.orthogonalProjectionOnto
  have hP : ∀ (x : E) (u : V), ⟪P x, u⟫_ℝ = ⟪x, (u : E)⟫_ℝ := fun x u => by
    simp [P]
  let A : V →ₗ[ℝ] V := (P : E →ₗ[ℝ] V) ∘ₗ S ∘ₗ σ
  have hA : ∀ u w : V, ⟪A u, w⟫_ℝ = ⟪S (σ u), (w : E)⟫_ℝ := fun u w => hP _ _
  have hAΦ : ∀ c, ∀ w : V, ⟪A (Φ c), w⟫_ℝ = ⟪S c, (w : E)⟫_ℝ := fun c w => by
    rw [hA, ← hσ' w, symm, symm c, hσ']
  have hsym : A.IsSymmetric := fun u w => by
    have h := symm (σ u) (σ w)
    rw [hσ', hσ', ← hA, ← hA] at h
    exact h.trans (real_inner_comm _ _)
  have hpos : ∀ u : V, 0 ≤ ⟪A u, u⟫_ℝ := fun u => by
    rw [← hσ' u, hAΦ, cross]; exact hp _
  -- the powers of the step
  have pw : ∀ i, (hi : i ≤ n) → (A ^ i) ⟨v 0, mem 0⟩ = ⟨v i, mem ⟨i, by omega⟩⟩ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [pow_succ', Module.End.mul_apply, ih (by omega)]
      have e : (⟨v i, mem ⟨i, by omega⟩⟩ : V) = Φ (Pi.single ⟨i, by omega⟩ 1) := Subtype.ext (by rw [hΦ]; simp [Pi.single_apply])
      refine ext_inner_right ℝ fun w => ?_
      rw [e, hAΦ, hS]; simp [Pi.single_apply]
  have sh : ∀ i, ∀ u w : V, ⟪(A ^ i) u, w⟫_ℝ = ⟪u, (A ^ i) w⟫_ℝ := fun i => hsym.pow i
  have key : ∀ m ≤ 2 * n, a m = ⟪(⟨v 0, mem 0⟩ : V), (A ^ m) ⟨v 0, mem 0⟩⟫_ℝ := fun m hm => by
    obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i ≤ n ∧ j ≤ n ∧ m = i + j := ⟨m / 2, m - m / 2, by omega, by omega, by omega⟩
    rw [pow_add, Module.End.mul_apply, ← sh, pw i hi, pw j hj]
    exact (hv i j (by omega) (by omega)).symm
  let b := hsym.eigenvectorBasis rfl
  have hb1 : ∀ i, A (b i) = (hsym.eigenvalues rfl i : ℝ) • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  have hb : ∀ m i, (A ^ m) (b i) = (hsym.eigenvalues rfl i) ^ m • b i := fun m i => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hb1, smul_smul, pow_succ]
  refine ⟨_, fun i => ⟪b i, (⟨v 0, mem 0⟩ : V)⟫_ℝ ^ 2, fun i => hsym.eigenvalues rfl i, fun i => sq_nonneg _, fun i => ?_, fun m hm => ?_⟩
  · have h1 := hpos (b i)
    have h2 : ⟪b i, b i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
    rwa [hb1, real_inner_smul_left, h2, mul_one] at h1
  · rw [key m hm, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sh, hb, real_inner_smul_left, real_inner_comm]; ring

end grid

/-! ## 2. The limit of the grids -/

/-- Fatou's lemma, in the form used here. -/
theorem fatou {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ} (h0 : ∀ n x, 0 ≤ f n x) (hi : ∀ n, Integrable (f n) μ) (hC : ∀ n, ∫ x, f n x ∂μ ≤ C)
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ C := by
  have g0 : ∀ x, 0 ≤ g x := fun x => ge_of_tendsto' (hl x) fun n => h0 n x
  have gm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) (ae_of_all _ hl)
  have C0 : 0 ≤ C := (integral_nonneg (h0 0)).trans (hC 0)
  have b : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal C := by
    have e : ∀ x, ENNReal.ofReal (g x) = liminf (fun n => ENNReal.ofReal (f n x)) atTop := fun x => ((ENNReal.continuous_ofReal.tendsto _).comp (hl x)).liminf_eq.symm
    simp only [e]
    refine (lintegral_liminf_le' fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (h0 n))]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have gi : Integrable g μ := ⟨gm, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ g0)]; exact b.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨gi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal gi (ae_of_all _ g0)] at b
  exact (ENNReal.ofReal_le_ofReal_iff C0).1 b

/-- The cut of a number at `± r`. -/
def cl (r x : ℝ) : ℝ := max (-r) (min x r)

theorem cl_cont (r : ℝ) : Continuous (cl r) := by unfold cl; fun_prop
theorem cl_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |cl r x| ≤ r := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
theorem cl_eq {r x : ℝ} (h : |x| ≤ r) : cl r x = x := by have := abs_le.1 h; rw [cl, min_eq_left this.2, max_eq_right this.1]
theorem cl_abs {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |cl r x| ≤ |x| := by
  rcases le_total |x| r with h | h
  · rw [cl_eq h]
  · exact (cl_le hr x).trans h

theorem exp_le_two {β γ x : ℝ} (h : |β| ≤ γ) : Real.exp (β * x) ≤ Real.exp (γ * x) + Real.exp (-γ * x) := by
  have h1 : β * x ≤ |γ * x| := by
    rw [abs_mul, abs_of_nonneg ((abs_nonneg β).trans h)]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg x))
  refine (Real.exp_le_exp.2 h1).trans ?_
  rcases abs_cases (γ * x) with h2 | h2 <;> rw [h2.1]
  · linarith [Real.exp_pos (-γ * x)]
  · rw [← neg_mul]; linarith [Real.exp_pos (γ * x)]

section limit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℝ} {e : ℝ → E} {k : ℝ → ℝ}

/-- The measure of a grid of `N` steps. -/
theorem grid (ha : 0 < a) (he : ∀ s ∈ Ioo 0 a, ∀ t ∈ Ioo 0 a, ⟪e s, e t⟫_ℝ = k (s + t)) (N : ℕ) (hN : 4 ≤ N) :
    ∃ μ : FiniteMeasure ℝ, ∀ j : ℤ, 3 - N ≤ j → j ≤ N - 4 → Integrable (fun x => Real.exp (j * (a / N) * x)) (μ : Measure ℝ) ∧ ∫ x, Real.exp (j * (a / N) * x) ∂(μ : Measure ℝ) = k (a + j * (a / N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨h, hh⟩ : ∃ h, h = a / N := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ div_pos ha hN0
  have hNh : N * h = a := by rw [hh]; field_simp
  have pl : ∀ c : ℝ, 0 < c → c < N → c * h ∈ Ioo 0 a := fun c hc hcN => ⟨mul_pos hc h0, by rw [← hNh]; exact mul_lt_mul_of_pos_right hcN h0⟩
  have cast3 : ((N - 3 : ℕ) : ℝ) = N - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  obtain ⟨r, w, x, hw, hx, hm⟩ := atoms (N - 3) (fun i => e (((i : ℝ) + 1) * h)) (fun m => k (((m : ℝ) + 2) * h))
    (fun i j hi hj => by
      have hi' : (i : ℝ) ≤ N - 3 + 1 := by rw [← cast3]; exact_mod_cast hi
      have hj' : (j : ℝ) ≤ N - 3 + 1 := by rw [← cast3]; exact_mod_cast hj
      rw [he _ (pl _ (by positivity) (by linarith)) _ (pl _ (by positivity) (by linarith))]
      congr 1; push_cast; ring)
    (fun c => by
      have e1 : ∑ i : Fin (N - 3 + 1), ∑ j : Fin (N - 3 + 1), c i * c j * k ((((i : ℕ) + (j : ℕ) + 1 : ℕ) + 2 : ℝ) * h) = ⟪∑ i : Fin (N - 3 + 1), c i • e (((i : ℕ) + 3 / 2 : ℝ) * h), ∑ i : Fin (N - 3 + 1), c i • e (((i : ℕ) + 3 / 2 : ℝ) * h)⟫_ℝ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hi' : ((i : ℕ) : ℝ) ≤ N - 3 := by rw [← cast3]; exact_mod_cast Nat.lt_succ_iff.1 i.2
        have hj' : ((j : ℕ) : ℝ) ≤ N - 3 := by rw [← cast3]; exact_mod_cast Nat.lt_succ_iff.1 j.2
        rw [real_inner_smul_left, real_inner_smul_right, he _ (pl _ (by positivity) (by linarith)) _ (pl _ (by positivity) (by linarith)), ← mul_assoc]
        congr 2; push_cast; ring
      rw [e1]; exact real_inner_self_nonneg)
  have hfm : IsFiniteMeasure (∑ i, ENNReal.ofReal (w i * x i ^ (N - 2)) • Measure.dirac (Real.log (x i) / h)) := ⟨by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun i _ => by simp [ENNReal.ofReal_lt_top]⟩
  refine ⟨⟨∑ i, ENNReal.ofReal (w i * x i ^ (N - 2)) • Measure.dirac (Real.log (x i) / h), hfm⟩, fun j h1 h2 => ?_⟩
  have ii : ∀ i ∈ Finset.univ, Integrable (fun y => Real.exp (j * (a / N) * y)) (ENNReal.ofReal (w i * x i ^ (N - 2)) • Measure.dirac (Real.log (x i) / h)) := fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i0 : Integrable (fun y => Real.exp (j * (a / N) * y)) (∑ i, ENNReal.ofReal (w i * x i ^ (N - 2)) • Measure.dirac (Real.log (x i) / h)) := integrable_finsetSum_measure.2 ii
  refine ⟨i0, ?_⟩
  show ∫ y, _ ∂(∑ i, ENNReal.ofReal (w i * x i ^ (N - 2)) • Measure.dirac (Real.log (x i) / h)) = _
  rw [integral_finsetSum_measure ii]
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, (m : ℤ) = N - 2 + j := ⟨(N - 2 + j : ℤ).toNat, by omega⟩
  have mR : (m : ℝ) + 2 = N + j := by have : (m : ℤ) + 2 = N + j := by omega
                                      exact_mod_cast this
  have e2 : k (a + j * (a / N)) = k (((m : ℝ) + 2) * h) := by rw [mR, ← hh, add_mul, hNh]
  rw [e2, hm m (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_nonneg (hw i) (pow_nonneg (hx i) _)), smul_eq_mul, ← hh]
  rcases (hx i).eq_or_lt with h3 | h3
  · rw [← h3, zero_pow (by omega), zero_pow (by omega)]; ring
  · rw [show (j : ℝ) * h * (Real.log (x i) / h) = Real.log (x i) * j by field_simp, Real.exp_mul, Real.exp_log h3, Real.rpow_intCast, mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_add₀ h3.ne', ← zpow_natCast]
    congr 1; omega

/-- The dyadic fractions of `a`. -/
def dy (a : ℝ) (r : ℕ) (q : ℤ) : ℝ := a * (q / 2 ^ r)

/-- **A circle with a mirror has a list of energies.** -/
theorem energies (ha : 0 < a) (hk : ContinuousOn k (Icc 0 (2 * a))) (he : ∀ s ∈ Ioo 0 a, ∀ t ∈ Ioo 0 a, ⟪e s, e t⟫_ℝ = k (s + t)) :
    ∃ μ : FiniteMeasure ℝ, ∀ β ∈ Icc (-a) a, Integrable (fun x => Real.exp (β * x)) (μ : Measure ℝ) ∧ ∫ x, Real.exp (β * x) ∂(μ : Measure ℝ) = k (a + β) := by
  have step : ∀ p : ℕ, ∃ μ : FiniteMeasure ℝ, 2 ≤ p → ∀ j : ℤ, 3 - (2 ^ p : ℕ) ≤ j → j ≤ (2 ^ p : ℕ) - 4 →
      Integrable (fun x => Real.exp (j * (a / (2 ^ p : ℕ)) * x)) (μ : Measure ℝ) ∧ ∫ x, Real.exp (j * (a / (2 ^ p : ℕ)) * x) ∂(μ : Measure ℝ) = k (a + j * (a / (2 ^ p : ℕ))) := fun p => by
    by_cases hp : 2 ≤ p
    · obtain ⟨μ, h⟩ := grid (k := k) ha he (2 ^ p) (by calc 4 = 2 ^ 2 := by norm_num
                                                      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp)
      exact ⟨μ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose M hM using step
  have mom : ∀ (r : ℕ) (q : ℤ), |q| < 2 ^ r → ∀ p, r + 2 ≤ p → Integrable (fun x => Real.exp (dy a r q * x)) (M p : Measure ℝ) ∧ ∫ x, Real.exp (dy a r q * x) ∂(M p : Measure ℝ) = k (a + dy a r q) := fun r q hq p hp => by
    obtain ⟨d, rfl⟩ : ∃ d, p = r + 2 + d := ⟨p - (r + 2), by omega⟩
    have e1 : ((q * 2 ^ (2 + d) : ℤ) : ℝ) * (a / (2 ^ (r + 2 + d) : ℕ)) = dy a r q := by
      rw [dy]; push_cast; rw [show r + 2 + d = r + (2 + d) by ring, pow_add _ r]; field_simp
    have b := abs_le.1 (show |q| ≤ 2 ^ r - 1 by omega)
    have c4 : (4 : ℤ) ≤ 2 ^ (2 + d) := by rw [pow_add]; nlinarith [pow_pos (show (0 : ℤ) < 2 by norm_num) d]
    have e2 : ((2 ^ (r + 2 + d) : ℕ) : ℤ) = 2 ^ r * 2 ^ (2 + d) := by push_cast; rw [← pow_add]; ring_nf
    have := hM (r + 2 + d) (by omega) (q * 2 ^ (2 + d)) (by rw [e2]; nlinarith) (by rw [e2]; nlinarith)
    rwa [e1] at this
  -- the weight `e^{γx} + e^{-γx}`
  have ch : ∀ (r : ℕ) (q : ℤ), |q| < 2 ^ r → ∃ C, 0 ≤ C ∧ ∀ p, r + 2 ≤ p → Integrable (fun x => Real.exp (dy a r q * x) + Real.exp (-dy a r q * x)) (M p : Measure ℝ) ∧
      ∫ x, (Real.exp (dy a r q * x) + Real.exp (-dy a r q * x)) ∂(M p : Measure ℝ) = C := fun r q hq => by
    have hn : dy a r (-q) = -dy a r q := by rw [dy, dy]; push_cast; ring
    have m2 := mom r (-q) (by rwa [abs_neg])
    rw [hn] at m2
    have all : ∀ p, r + 2 ≤ p → Integrable (fun x => Real.exp (dy a r q * x) + Real.exp (-dy a r q * x)) (M p : Measure ℝ) ∧
      ∫ x, (Real.exp (dy a r q * x) + Real.exp (-dy a r q * x)) ∂(M p : Measure ℝ) = k (a + dy a r q) + k (a + -dy a r q) := fun p hp =>
      ⟨(mom r q hq p hp).1.add (m2 p hp).1, by rw [integral_add (mom r q hq p hp).1 (m2 p hp).1, (mom r q hq p hp).2, (m2 p hp).2]⟩
    refine ⟨_, ?_, all⟩
    rw [← (all (r + 2) le_rfl).2]; exact integral_nonneg fun x => by positivity
  -- tightness
  obtain ⟨C, hC0, hC⟩ := ch 1 1 (by norm_num)
  have hd : dy a 1 1 = a / 2 := by rw [dy]; push_cast; ring
  rw [hd] at hC
  have mass : ∀ p, 2 ≤ p → (M p).mass = ⟨k a, by
      have := mom 0 0 (by norm_num) 2 le_rfl
      simp only [dy, Int.cast_zero, zero_div, mul_zero, zero_mul, Real.exp_zero, add_zero] at this
      rw [← this.2]; exact integral_nonneg fun _ => zero_le_one⟩ := fun p hp => by
    have := mom 0 0 (by norm_num) p (by omega)
    simp only [dy, Int.cast_zero, zero_div, mul_zero, zero_mul, Real.exp_zero, add_zero, integral_const, smul_eq_mul, mul_one] at this
    exact Subtype.ext this.2
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Set ℝ, K = fun n : ℕ => Metric.closedBall 0 (2 / a * n) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : NNReal, (D : ℝ) = C := ⟨⟨C, hC0⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → NNReal, u = fun n : ℕ => D * (1 / ((n : NNReal) + 1)) := ⟨_, rfl⟩
  have ulim : Tendsto u atTop (𝓝 0) := by
    rw [hu]
    refine NNReal.tendsto_coe.1 ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D : ℝ)
    rw [mul_zero] at this
    exact this.congr fun n => by push_cast; rfl
  have tight : ∀ p, 3 ≤ p → ∀ n, M p (K n)ᶜ ≤ u n := fun p hp n => by
    obtain ⟨h1, h2⟩ := hC p hp
    have ms : MeasurableSet (K n)ᶜ := by rw [hK]; exact measurableSet_closedBall.compl
    have n1 : (0 : ℝ) < n + 1 := by positivity
    have h3 : ((n : ℝ) + 1) * (M p : Measure ℝ).real (K n)ᶜ ≤ C := by
      rw [← h2, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ ms]
      refine integral_mono ((integrable_const _).indicator ms) h1 fun x => ?_
      by_cases hx : x ∈ (K n)ᶜ
      · rw [indicator_of_mem hx]
        have h4 : 2 / a * n < |x| := by rw [hK] at hx; simpa using hx
        have h5 : (n : ℝ) ≤ |a / 2 * x| := by
          rw [abs_mul, abs_of_pos (by positivity)]
          have := mul_le_mul_of_nonneg_left h4.le (show 0 ≤ a / 2 by positivity)
          calc (n : ℝ) = a / 2 * (2 / a * n) := by field_simp
            _ ≤ _ := this
        have h6 := Real.add_one_le_exp |a / 2 * x|
        rcases abs_cases (a / 2 * x) with h7 | h7 <;> rw [h7.1] at h5 h6
        · show (n : ℝ) + 1 ≤ _; linarith [Real.exp_pos (-(a / 2) * x)]
        · rw [← neg_mul] at h5 h6; show (n : ℝ) + 1 ≤ _; linarith [Real.exp_pos (a / 2 * x)]
      · rw [indicator_of_notMem hx]; positivity
    have h8 : (M p : Measure ℝ).real (K n)ᶜ ≤ C * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ n1]; linarith
    rw [hu]
    exact NNReal.coe_le_coe.1 (by push_cast; rw [hD]; exact h8)
  have comp := isCompact_setOfPred_finiteMeasure_mass_eq_compl_isCompact_le (E := ℝ) (K := K) ((M 3).mass) ulim (fun n => by rw [hK]; exact isCompact_closedBall _ _) (Or.inl inferInstance)
  obtain ⟨μ, -, hμ⟩ := isCompact_iff_ultrafilter_le_nhds.1 comp ((hyperfilter ℕ).map M) (by
    refine le_principal_iff.2 (Ultrafilter.mem_map.2 ?_)
    refine Nat.hyperfilter_le_atTop (mem_of_superset (Ici_mem_atTop 3) fun p hp => ?_)
    exact ⟨(mass p (by have : 3 ≤ p := hp; omega)).trans (mass 3 (by norm_num)).symm, tight p hp⟩)
  have lim : ∀ f : ℝ → ℝ, Continuous f → ∀ B, (∀ x, |f x| ≤ B) → Tendsto (fun p => ∫ x, f x ∂(M p : Measure ℝ)) (hyperfilter ℕ) (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := fun f hf B hB =>
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (show Tendsto M (hyperfilter ℕ) (𝓝 μ) from hμ) (BoundedContinuousFunction.ofNormedAddCommGroup f hf B hB)
  have ev : ∀ r : ℕ, ∀ᶠ p in (hyperfilter ℕ : Filter ℕ), r ≤ p := fun r => Nat.hyperfilter_le_atTop (Ici_mem_atTop r)
  -- the weights are integrable in the limit
  have wt : ∀ (r : ℕ) (q : ℤ), |q| < 2 ^ r → ∀ C, (∀ p, r + 2 ≤ p → Integrable (fun x => Real.exp (dy a r q * x) + Real.exp (-dy a r q * x)) (M p : Measure ℝ) ∧
      ∫ x, (Real.exp (dy a r q * x) + Real.exp (-dy a r q * x)) ∂(M p : Measure ℝ) = C) →
      Integrable (fun x => Real.exp (dy a r q * x) + Real.exp (-dy a r q * x)) (μ : Measure ℝ) ∧ ∫ x, (Real.exp (dy a r q * x) + Real.exp (-dy a r q * x)) ∂(μ : Measure ℝ) ≤ C := fun r q hq C hC => by
    obtain ⟨g, hg⟩ : ∃ g, g = dy a r q := ⟨_, rfl⟩
    rw [← hg] at hC ⊢
    have cc : ∀ n : ℕ, Continuous fun x => Real.exp (g * cl n x) + Real.exp (-g * cl n x) := fun n => by have := cl_cont n; fun_prop
    have cb : ∀ (n : ℕ) x, |Real.exp (g * cl n x) + Real.exp (-g * cl n x)| ≤ 2 * Real.exp (|g| * n) := fun n x => by
      have h1 : |g * cl n x| ≤ |g| * n := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cl_le (Nat.cast_nonneg n) x) (abs_nonneg g)
      have h2 := abs_le.1 h1
      rw [abs_of_pos (by positivity), neg_mul]
      have := Real.exp_le_exp.2 h2.2
      have := Real.exp_le_exp.2 (show -(g * cl n x) ≤ |g| * n by linarith)
      linarith
    refine fatou (f := fun n x => Real.exp (g * cl n x) + Real.exp (-g * cl n x)) (fun n x => by positivity) (fun n => Integrable.of_bound (cc n).aestronglyMeasurable _ (ae_of_all _ (cb n))) (fun n => ?_) fun x => ?_
    · refine le_of_tendsto (lim _ (cc n) _ (cb n)) ?_
      filter_upwards [ev (r + 2)] with p hp
      rw [← (hC p hp).2]
      refine integral_mono (Integrable.of_bound (cc n).aestronglyMeasurable _ (ae_of_all _ (cb n))) (hC p hp).1 fun x => ?_
      have h1 : |g * cl n x| ≤ |g * x| := by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (cl_abs (Nat.cast_nonneg n) x) (abs_nonneg g)
      have h2 := Real.cosh_le_cosh.2 h1
      rw [Real.cosh_eq, Real.cosh_eq] at h2
      simp only [neg_mul]; linarith
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      filter_upwards [Ici_mem_atTop n] with m hm
      rw [cl_eq (hn.trans (by exact_mod_cast hm))]
  -- room for a larger weight
  have room : ∀ β, |β| < a → ∃ (r : ℕ) (q : ℤ), |q| < 2 ^ r ∧ |β| < dy a r q := fun β hβ => by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (a / (a - |β|)) (show (1 : ℝ) < 2 by norm_num)
    have h1 : 0 < a - |β| := by linarith
    have p0 : (0 : ℝ) < 2 ^ r := by positivity
    have p1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    refine ⟨r, 2 ^ r - 1, by rw [abs_of_nonneg (by omega)]; omega, ?_⟩
    rw [div_lt_iff₀ h1] at hr
    rw [dy]; push_cast
    rw [← mul_div_assoc, lt_div_iff₀ p0]; nlinarith
  -- the moments at the dyadic places
  have dyad : ∀ (r : ℕ) (q : ℤ), |q| < 2 ^ r → ∫ x, Real.exp (dy a r q * x) ∂(μ : Measure ℝ) = k (a + dy a r q) := fun r q hq => by
    obtain ⟨β, hβ⟩ : ∃ β, β = dy a r q := ⟨_, rfl⟩
    have hβa : |β| < a := by
      rw [hβ, dy, abs_mul, abs_of_pos ha, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ r by positivity)]
      have : |(q : ℝ)| < 2 ^ r := by exact_mod_cast hq
      exact mul_lt_of_lt_one_right ha ((div_lt_one (by positivity)).2 this)
    obtain ⟨r', q', hq', hγ⟩ := room β hβa
    obtain ⟨C, hC0, hC⟩ := ch r' q' hq'
    have hw := wt r' q' hq' C hC
    have hm := mom r q hq
    rw [← hβ] at hm ⊢
    obtain ⟨γ, hg⟩ : ∃ γ, γ = dy a r' q' := ⟨_, rfl⟩
    rw [← hg] at hγ hC hw
    have iμ : Integrable (fun x => Real.exp (β * x)) (μ : Measure ℝ) := hw.1.mono' (by fun_prop) (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_le_two hγ.le)
    -- the error of a cut
    have cut : ∀ (n : ℕ) (x : ℝ), |Real.exp (β * x) - Real.exp (β * cl n x)| ≤ 2 * Real.exp (-((γ - |β|) * n)) * (Real.exp (γ * x) + Real.exp (-γ * x)) := fun n x => by
      rcases le_or_gt |x| n with h | h
      · rw [cl_eq h, sub_self, abs_zero]; positivity
      · have b1 : ∀ y, |y| ≤ |x| → Real.exp (β * y) ≤ Real.exp (-((γ - |β|) * n)) * (Real.exp (γ * x) + Real.exp (-γ * x)) := fun y hy => by
          have h2 : β * y ≤ |β| * |x| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          have h3 : |β| * |x| ≤ -((γ - |β|) * n) + γ * |x| := by nlinarith
          refine (Real.exp_le_exp.2 (h2.trans h3)).trans ?_
          rw [Real.exp_add]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rcases abs_cases x with h4 | h4 <;> rw [h4.1]
          · linarith [Real.exp_pos (-γ * x)]
          · rw [show γ * -x = -γ * x by ring]; linarith [Real.exp_pos (γ * x)]
        have h5 := b1 x le_rfl
        have h6 := b1 _ (cl_abs (Nat.cast_nonneg n) x)
        rw [abs_le]; constructor <;> nlinarith [Real.exp_pos (β * x), Real.exp_pos (β * cl n x)]
    have cc : ∀ n : ℕ, Continuous fun x => Real.exp (β * cl n x) := fun n => by have := cl_cont n; fun_prop
    have cb : ∀ (n : ℕ) x, |Real.exp (β * cl n x)| ≤ Real.exp (|β| * n) := fun n x => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cl_le (Nat.cast_nonneg n) x) (abs_nonneg β)
    have err : ∀ (ν : FiniteMeasure ℝ), Integrable (fun x => Real.exp (β * x)) (ν : Measure ℝ) → Integrable (fun x => Real.exp (γ * x) + Real.exp (-γ * x)) (ν : Measure ℝ) → ∫ x, (Real.exp (γ * x) + Real.exp (-γ * x)) ∂(ν : Measure ℝ) ≤ C →
        ∀ n : ℕ, |∫ x, Real.exp (β * x) ∂(ν : Measure ℝ) - ∫ x, Real.exp (β * cl n x) ∂(ν : Measure ℝ)| ≤ 2 * Real.exp (-((γ - |β|) * n)) * C := fun ν i1 i2 i3 n => by
      have i4 : Integrable (fun x => Real.exp (β * cl n x)) (ν : Measure ℝ) := Integrable.of_bound (cc n).aestronglyMeasurable _ (ae_of_all _ (cb n))
      rw [← integral_sub i1 i4, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (i2.const_mul _) (ae_of_all _ (cut n))).trans ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left i3 (by positivity)
    have fin : ∀ n : ℕ, |∫ x, Real.exp (β * x) ∂(μ : Measure ℝ) - k (a + β)| ≤ 2 * (2 * Real.exp (-((γ - |β|) * n)) * C) := fun n => by
      have h1 := err μ iμ hw.1 hw.2 n
      have h2 : |k (a + β) - ∫ x, Real.exp (β * cl n x) ∂(μ : Measure ℝ)| ≤ 2 * Real.exp (-((γ - |β|) * n)) * C := by
        refine le_of_tendsto ((tendsto_const_nhds.sub (lim _ (cc n) _ (cb n))).abs) ?_
        filter_upwards [ev (r + 2), ev (r' + 2)] with p hp hp'
        rw [← (hm p hp).2]
        exact err (M p) (hm p hp).1 (hC p hp').1 (hC p hp').2.le n
      have := abs_sub_le (∫ x, Real.exp (β * x) ∂(μ : Measure ℝ)) (∫ x, Real.exp (β * cl n x) ∂(μ : Measure ℝ)) (k (a + β))
      rw [abs_sub_comm (∫ x, Real.exp (β * cl n x) ∂(μ : Measure ℝ))] at this
      linarith
    have z : Tendsto (fun n : ℕ => 2 * (2 * Real.exp (-((γ - |β|) * n)) * C)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (γ - |β|) * n) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
      have := (((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2).mul_const C).const_mul 2
      simpa using this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (ge_of_tendsto' z fin) (abs_nonneg _)))
  -- every place inside
  have inside : ∀ β, |β| < a → Integrable (fun x => Real.exp (β * x)) (μ : Measure ℝ) ∧ ∫ x, Real.exp (β * x) ∂(μ : Measure ℝ) = k (a + β) := fun β hβ => by
    obtain ⟨r, q, hq, hγ⟩ := room β hβ
    obtain ⟨C, -, hC⟩ := ch r q hq
    have hw := (wt r q hq C hC).1
    refine ⟨hw.mono' (by fun_prop) (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_le_two hγ.le), ?_⟩
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => dy a n ⌊β / a * 2 ^ n⌋ := ⟨_, rfl⟩
    have p0 : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
    have up : ∀ n, f n ≤ β := fun n => by
      rw [hf]; show a * (_ / _) ≤ β
      rw [← mul_div_assoc, div_le_iff₀ (p0 n)]
      calc a * (⌊β / a * 2 ^ n⌋ : ℝ) ≤ a * (β / a * 2 ^ n) := mul_le_mul_of_nonneg_left (Int.floor_le _) ha.le
        _ = _ := by field_simp
    have lo : ∀ n, β - a * (1 / 2) ^ n ≤ f n := fun n => by
      rw [hf]; show _ ≤ a * (_ / _)
      have h1 := (Int.sub_one_lt_floor (β / a * 2 ^ n)).le
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (p0 n).le) ha.le
      refine le_trans (le_of_eq ?_) h2
      rw [one_div, inv_pow]; field_simp
    have fl : Tendsto f atTop (𝓝 β) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds lo up
      simpa using (tendsto_const_nhds (x := β)).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul a)
    have small : ∀ᶠ n in atTop, |f n| < dy a r q := (fl.abs).eventually (gt_mem_nhds hγ)
    have small2 : ∀ᶠ n in atTop, |f n| < a := (fl.abs).eventually (gt_mem_nhds hβ)
    have t1 : Tendsto (fun n => ∫ x, Real.exp (f n * x) ∂(μ : Measure ℝ)) atTop (𝓝 (∫ x, Real.exp (β * x) ∂(μ : Measure ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => by fun_prop) ?_ hw (ae_of_all _ fun x => ?_)
      · filter_upwards [small] with n hn
        exact ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_le_two hn.le
      · exact (Real.continuous_exp.tendsto _).comp (fl.mul_const x)
    have t2 : Tendsto (fun n => k (a + f n)) atTop (𝓝 (k (a + β))) := by
      have b := abs_lt.1 hβ
      have := hk.continuousAt (Icc_mem_nhds (show 0 < a + β by linarith) (show a + β < 2 * a by linarith))
      exact this.tendsto.comp (fl.const_add a)
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [small2] with n hn
    have hn : |dy a n ⌊β / a * 2 ^ n⌋| < a := by rw [hf] at hn; exact hn
    rw [hf]
    refine (dyad _ _ ?_).symm
    rw [dy, abs_mul, abs_of_pos ha, abs_div, abs_of_pos (p0 n)] at hn
    have := (mul_lt_iff_lt_one_right ha).1 hn
    rw [div_lt_one (p0 n)] at this
    exact_mod_cast this
  -- the two ends
  have ends : ∀ s : ℝ, |s| = 1 → Integrable (fun x => Real.exp (s * a * x)) (μ : Measure ℝ) := fun s hs => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have c1 : ∀ n, 0 ≤ c n ∧ c n < 1 := fun n => by
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [hc]; exact ⟨by show 0 ≤ 1 - _; linarith, by show 1 - _ < 1; linarith⟩
    have hin : ∀ n, |s * a * c n| < a := fun n => by rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos ha, abs_of_nonneg (c1 n).1]; exact mul_lt_of_lt_one_right ha (c1 n).2
    have cl1 : Tendsto c atTop (𝓝 1) := by rw [hc]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine (fatou (f := fun n x => Real.exp (s * a * c n * x)) (C := B) (fun _ _ => (Real.exp_pos _).le) (fun n => (inside _ (hin n)).1) (fun n => ?_) fun x => ?_).1
    · rw [(inside _ (hin n)).2]
      have b := abs_lt.1 (hin n)
      exact (le_abs_self _).trans (hB _ ⟨by linarith, by linarith⟩)
    · have : Tendsto (fun n => s * a * c n * x) atTop (𝓝 (s * a * 1 * x)) := (cl1.const_mul (s * a)).mul_const x
      rw [mul_one] at this
      exact (Real.continuous_exp.tendsto _).comp this
  have top : Integrable (fun x => Real.exp (a * x) + Real.exp (-a * x)) (μ : Measure ℝ) := by
    have h1 := ends 1 (by norm_num)
    have h2 := ends (-1) (by norm_num)
    rw [one_mul] at h1
    rw [neg_one_mul] at h2
    exact h1.add h2
  refine ⟨μ, fun β hβ => ?_⟩
  have hβ' : |β| ≤ a := abs_le.2 hβ
  refine ⟨top.mono' (by fun_prop) (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_le_two hβ'), ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have c1 : ∀ n, 0 ≤ c n ∧ c n < 1 := fun n => by
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hc]; exact ⟨by show 0 ≤ 1 - _; linarith, by show 1 - _ < 1; linarith⟩
  have cl1 : Tendsto c atTop (𝓝 1) := by rw [hc]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hin : ∀ n, |β * c n| < a := fun n => by
    rw [abs_mul, abs_of_nonneg (c1 n).1]
    nlinarith [mul_le_mul_of_nonneg_right hβ' (c1 n).1, mul_lt_of_lt_one_right ha (c1 n).2]
  have bl : Tendsto (fun n => β * c n) atTop (𝓝 β) := by simpa using cl1.const_mul β
  have t1 : Tendsto (fun n => ∫ x, Real.exp (β * c n * x) ∂(μ : Measure ℝ)) atTop (𝓝 (∫ x, Real.exp (β * x) ∂(μ : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => by fun_prop) top (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (Real.continuous_exp.tendsto _).comp (bl.mul_const x))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_le_two (hin n).le
  have t2 : Tendsto (fun n => k (a + β * c n)) atTop (𝓝 (k (a + β))) := by
    have h1 : Tendsto (fun n => a + β * c n) atTop (𝓝[Icc 0 (2 * a)] (a + β)) := tendsto_nhdsWithin_iff.2 ⟨bl.const_add a, Eventually.of_forall fun n => by
      have b := abs_lt.1 (hin n); exact ⟨by linarith, by linarith⟩⟩
    exact (hk (a + β) ⟨by linarith [hβ.1], by linarith [hβ.2]⟩).tendsto.comp h1
  exact tendsto_nhds_unique t1 (t2.congr fun n => (inside _ (hin n)).2.symm)

end limit

end RH.SphereField
