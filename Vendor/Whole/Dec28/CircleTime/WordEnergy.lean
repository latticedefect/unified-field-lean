import Vendor.Whole.Dec25.RootIILimit.GibbsLattice
import Vendor.Whole.Dec25.RootIILimit.RunTests
import Vendor.Whole.Dec25.RootIILimit.SplitGap

/-!
# `UniformTime` for insertions of slope `C/g`

`UniformTime` (`ManyPoints/Compactness.lean`) is the clause of `ContinuumCore` that says the Euclidean evolution is continuous at the time `0`, uniformly in the
number of points. Here it is a theorem, with nothing assumed about the interacting theory. The insertions need not be bounded; what counts is their slope in the hyperbolic metric
(`Slope C`, `RootIILimit/TimesPhase.lean`) times the coupling `g n`.

* **`heat_energy`**: the evolution `e^{−t(H − E₀)}` maps the form domain into itself and does not raise the energy above the lowest one, `enN`.
* **`word_energy`**: if the insertion number `v` has slope at most `C_v · S n`, then for every word `w` there is one `E` with `(n + 1) · enN(word w) ≤ S n² · E` for every number of points
  **and every coupling**. The vacuum has none; an evolution adds none; one exponential takes `E` to `2E + 4 C² L² sup|h|²` (`insertion_energy`).
* `heat_sub_le`: `|⟪x, e^{−tcH'} x⟫ − ⟪x, x⟫| ≤ t c · enN(x)`, `H' = ham − λ_0`.
* **`time_modulus`**: `|K_n(w, t w) − K_n(w, w)| ≤ t · (g_n S_n)² · E_w/(2L)`, for all `n`, `t` and all couplings: linear in `t`.
* **`uniformTime_of_scaled`**: so `UniformTime` holds when `g n · S n` is bounded. Its two cases:
  **`uniformTime_of_normalised`**: slopes at most `C/g n`, and **no bound on the couplings**; **`uniformTime_of_slope`**: slopes at most `C` and `g n ≤ G`.
* `coupling_bounded_of_coreAt`, `coreAt_iff_of_slope`: whatever satisfies the clauses of `ContinuumCore` has bounded couplings (`core_coupling_bounded`), so for insertions of bounded slope
  the clause `UniformTime` is the boundedness of `g`.

**Triviality.** `heat_energy` and `heat_sub_le` hold for any operator with discrete spectrum. What is about the lattice is `insertion_energy` with `smear_cost`: the smearing `L/(n+1)`
pays for the rate `g² (n+1)/2L` of the Hamiltonian.

**What bounded slope does not give**: `not_uniformField_const`: the insertions `A n v = n` have slope `0` and fail `UniformField` at every coupling (`FieldModulus.lean` says what has to be
added); and bounded slope pins the couplings between two positive numbers (`CouplingFloor.lean`).

Used by name: `insertion_energy`, `enN`, `enN_nonneg`, `enN_vac` (`TimesEnergy.lean`), `exists_of_coeff` (`GibbsLattice.lean`), `eigSpec`, `heat_hasSum`, `hasSum_norm_sq`
(`FlipHeat.lean`), `hasSum_form` (`FlipForm.lean`), `Slope`, `test_bound` (`TimesPhase.lean`), `core_coupling_bounded` (`CircleBox/SpaceGap.lean`), `CoreAt`, `scaleL_eq`
(`CircleBox/Physical.lean`), `constObs`, `constTest`, `smear_const` (`SliceTests.lean`), `small_constTest` (`RunTests.lean`), `Slope.of_le` (`SplitGap.lean`). The argument is that of `notes/ManyPoints.verify.md` §5a, whose
hypothesis is `g_n ‖∇A_{n,v}‖ ≤ G_v`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ)

/-! ## 1. The evolution and the energy above the lowest one -/

section heat

variable (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)

/-- The evolution multiplies the coefficient of the level `k` by its decay factor. -/
theorem inner_eigB_heat (c t : ℝ≥0) (x : HN (n + 1)) (k : ℕ) : ⟪eigB T (n + 1) hε k, heat T (n + 1) hε c t x⟫_ℂ =
    decay T (n + 1) (ε := ε) c t k * ⟪eigB T (n + 1) hε k, x⟫_ℂ := by
  have h := Evolution.repr_diag (eigB T (n + 1) hε) (norm_decay_le T (n + 1) hε c t) x k
  rwa [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply] at h

/-- **The Euclidean evolution keeps the form domain and does not raise the energy above the lowest one.** -/
theorem heat_energy (c t : ℝ≥0) (q : QN (n + 1)) : ∃ q' : QN (n + 1), embN (n + 1) q' = heat T (n + 1) hε c t (embN (n + 1) q) ∧
    enN T n ε q' ≤ enN T n ε q := by
  have hM := one_le_formM (n + 1) hε
  have hd : ∀ k, ‖decay T (n + 1) (ε := ε) c t k‖ ^ 2 ≤ 1 := fun k => pow_le_one₀ (norm_nonneg _) (norm_decay_le T (n + 1) hε c t k)
  have h1 := (hasSum_form (eigSpec T n hε) hM q).summable
  have hl : ∀ k, 0 ≤ 1 + (eigSpec T n hε).lam k := fun k => by have := (eigSpec T n hε).nonneg hM k; linarith
  have h2 : Summable fun k => (1 + (eigSpec T n hε).lam k) *
      ‖decay T (n + 1) (ε := ε) c t k * ⟪(eigSpec T n hε).e k, (formE T (n + 1)).emb q⟫_ℂ‖ ^ 2 := by
    refine h1.of_nonneg_of_le (fun k => mul_nonneg (hl k) (sq_nonneg _)) fun k => mul_le_mul_of_nonneg_left ?_ (hl k)
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (hd k)
  obtain ⟨q', hq'⟩ := exists_of_coeff (eigSpec T n hε) hM h2
  have e : embN (n + 1) q' = heat T (n + 1) hε c t (embN (n + 1) q) := by
    refine Evolution.ext_coef (eigB T (n + 1) hε) fun k => ?_
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_eigB_heat]
    exact hq' k
  refine ⟨q', e, hasSum_le (fun k => ?_) (heat_hasSum T n hε q') (heat_hasSum T n hε q)⟩
  rw [e, inner_eigB_heat, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hd k)) (sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k)))

/-- **The evolution moves the square norm of a state at most at the rate of its energy above the lowest one.** -/
theorem heat_sub_le (c t : ℝ≥0) (q : QN (n + 1)) :
    ‖⟪embN (n + 1) q, heat T (n + 1) hε c t (embN (n + 1) q)⟫_ℂ - ⟪embN (n + 1) q, embN (n + 1) q⟫_ℂ‖ ≤ t * c * enN T n ε q := by
  set x := embN (n + 1) q
  have h1 := (eigB T (n + 1) hε).hasSum_inner_mul_inner x (heat T (n + 1) hε c t x)
  have h2 := (eigB T (n + 1) hε).hasSum_inner_mul_inner x x
  refine (h1.sub h2).norm_le_of_bounded ((heat_hasSum T n hε q).mul_left ((t : ℝ) * c)) fun k => ?_
  set u : ℝ := t * c * (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) with hu
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) (sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k)))
  have e : ⟪x, eigB T (n + 1) hε k⟫_ℂ * ⟪eigB T (n + 1) hε k, heat T (n + 1) hε c t x⟫_ℂ -
      ⟪x, eigB T (n + 1) hε k⟫_ℂ * ⟪eigB T (n + 1) hε k, x⟫_ℂ = ((Real.exp (-u) - 1 : ℝ) : ℂ) * ((‖⟪eigB T (n + 1) hε k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_eigB_heat, ← inner_conj_symm x, decay, ← hu]
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [e, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hu0)))]
  refine (mul_le_mul_of_nonneg_right (show 1 - Real.exp (-u) ≤ u by linarith [Real.one_sub_le_exp_neg u]) (sq_nonneg _)).trans (le_of_eq ?_)
  rw [hu]
  ring

end heat

/-! ## 2. The words -/

section words

variable {L : ℝ} {A : ℕ → ℕ → Obs} {S : ℕ → ℝ}

/-- **Every word has an energy above the lowest one of order `S²/n` before the rate, at every number of points and every coupling**, for insertions of slope at most `C · S n`. -/
theorem word_energy (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A n v)) (w : List (Letter L)) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (g : ℕ → ℝ) (n : ℕ),
    ∃ q : QN (n + 1), embN (n + 1) q = word T L g A n w ∧ ((n : ℝ) + 1) * enN T n (epsL g n) q ≤ S n ^ 2 * E := by
  induction w with
  | nil =>
    refine ⟨0, le_rfl, fun g n => ?_⟩
    obtain ⟨q, h1, h2⟩ := enN_vac T n (epsL_nonneg g n)
    exact ⟨q, h1, by rw [h2, mul_zero, mul_zero]⟩
  | cons l w ih =>
    obtain ⟨E, hE0, hE⟩ := ih
    cases l with
    | evolve t =>
      refine ⟨E, hE0, fun g n => ?_⟩
      obtain ⟨q, h1, h2⟩ := hE g n
      obtain ⟨q', h3, h4⟩ := heat_energy T n (epsL_nonneg g n) (scaleL L g n) t q
      exact ⟨q', by rw [h3, h1]; rfl, (mul_le_mul_of_nonneg_left h4 (by positivity)).trans h2⟩
    | weyl v h =>
      obtain ⟨C, hC⟩ := hA v
      obtain ⟨b, -, hb⟩ := test_bound hL h
      refine ⟨2 * E + 2 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)), by positivity, fun g n => ?_⟩
      obtain ⟨q, h1, h2⟩ := hE g n
      obtain ⟨m, m', γ, hγ0, hγ, hm, -, hW⟩ := insertion_energy T (hC n) h hb
      refine ⟨m q, by rw [hm, h1]; rfl, ?_⟩
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have nq : ‖embN (n + 1) q‖ ^ 2 ≤ 1 := by
        rw [h1]; exact pow_le_one₀ (norm_nonneg _) (norm_word_le T L g A n w)
      have k1 := hW (epsL g n) q
      have k2 := enN_nonneg T n (epsL_nonneg g n) (m' q)
      have k3 : enN T n (epsL g n) (m q) ≤ 2 * enN T n (epsL g n) q + 2 * γ := by
        have : γ * ‖embN (n + 1) q‖ ^ 2 ≤ γ := mul_le_of_le_one_right hγ0 nq
        linarith
      calc ((n : ℝ) + 1) * enN T n (epsL g n) (m q) ≤ ((n : ℝ) + 1) * (2 * enN T n (epsL g n) q + 2 * γ) := mul_le_mul_of_nonneg_left k3 hn.le
        _ = 2 * (((n : ℝ) + 1) * enN T n (epsL g n) q) + 2 * (((n : ℝ) + 1) * γ) := by ring
        _ ≤ 2 * (S n ^ 2 * E) + 2 * (2 * (C * S n) ^ 2 * (L ^ 2 * b ^ 2)) := by linarith
        _ = _ := by ring

/-- **The modulus of continuity in the time**, linear in `t`, with a constant that depends on the word and the slopes alone. -/
theorem time_modulus (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A n v)) (w : List (Letter L)) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (g : ℕ → ℝ) (n : ℕ) (t : ℝ≥0),
    ‖latK T L g A n w (Letter.evolve t :: w) - latK T L g A n w w‖ ≤ t * ((g n * S n) ^ 2 * (E / (2 * L))) := by
  obtain ⟨E, hE0, hE⟩ := word_energy T hL hA w
  refine ⟨E, hE0, fun g n t => ?_⟩
  obtain ⟨q, h1, h2⟩ := hE g n
  have k := heat_sub_le T n (epsL_nonneg g n) (scaleL L g n) t q
  rw [h1] at k
  refine (show ‖latK T L g A n w (Letter.evolve t :: w) - latK T L g A n w w‖ ≤ _ from k).trans ?_
  rw [mul_assoc, scaleL_eq hL]
  refine mul_le_mul_of_nonneg_left ?_ t.2
  calc g n ^ 2 * ((n : ℝ) + 1) / (2 * L) * enN T n (epsL g n) q = g n ^ 2 * (((n : ℝ) + 1) * enN T n (epsL g n) q / (2 * L)) := by ring
    _ ≤ g n ^ 2 * (S n ^ 2 * E / (2 * L)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) (sq_nonneg _)
    _ = _ := by ring

variable {g : ℕ → ℝ}

/-- **`UniformTime` holds when the coupling times the slope of the insertions is bounded in the number of points.** -/
theorem uniformTime_of_scaled (hL : 0 < L) {G : ℝ} (hG : ∀ n, |g n * S n| ≤ G) (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A n v)) :
    UniformTime T g A L := fun w η hη => by
  obtain ⟨E, hE0, hE⟩ := time_modulus T hL hA w
  set K : ℝ := G ^ 2 * (E / (2 * L)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨⟨η / (K + 1), by positivity⟩, NNReal.coe_pos.1 (show 0 < η / (K + 1) by positivity), fun n t ht => (hE g n t).trans ?_⟩
  have h1 : (t : ℝ) ≤ η / (K + 1) := ht
  have h2 : (g n * S n) ^ 2 * (E / (2 * L)) ≤ K :=
    mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG n) 2) (by positivity)
  calc (t : ℝ) * ((g n * S n) ^ 2 * (E / (2 * L))) ≤ η / (K + 1) * K := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = η * (K / (K + 1)) := by ring
    _ ≤ η := mul_le_of_le_one_right hη.le (div_le_one_of_le₀ (by linarith) (by positivity))

/-- **`UniformTime` for normalised insertions**, of slope at most `C/g n`: any positive couplings, bounded or not. -/
theorem uniformTime_of_normalised (hL : 0 < L) (h0 : ∀ n, 0 < g n) (hA : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v)) : UniformTime T g A L :=
  uniformTime_of_scaled T (S := fun n => (g n)⁻¹) (G := 1) hL (fun n => by rw [mul_inv_cancel₀ (h0 n).ne', abs_one]) fun v =>
    (hA v).imp fun _ hC n => by rw [← div_eq_mul_inv]; exact hC n

/-- **`UniformTime` for bounded couplings and insertions of uniformly bounded slope.** -/
theorem uniformTime_of_slope (hL : 0 < L) {G : ℝ} (h0 : ∀ n, 0 ≤ g n) (hG : ∀ n, g n ≤ G) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) :
    UniformTime T g A L :=
  uniformTime_of_scaled T (S := fun _ => 1) (G := G) hL (fun n => by rw [mul_one, abs_of_nonneg (h0 n)]; exact hG n) fun v =>
    (hA v).imp fun _ hC n => by rw [mul_one]; exact hC n

/-- Insertions of bounded slope are normalised when the couplings are bounded. -/
theorem normalised_of_slope {G : ℝ} (h0 : ∀ n, 0 < g n) (hG : ∀ n, g n ≤ G) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v) := fun v => by
  obtain ⟨C, hC⟩ := hA v
  refine ⟨|C| * G, fun n => (hC n).of_le ?_⟩
  rw [le_div_iff₀ (h0 n)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (h0 n).le).trans (mul_le_mul_of_nonneg_left (hG n) (abs_nonneg C))

/-! ## 3. Inside `ContinuumCore` -/

/-- Couplings that satisfy the clauses of `ContinuumCore` are bounded. -/
theorem coupling_bounded_of_coreAt (H : CoreAt T L g A) (hL : 0 < L) : ∃ G : ℝ, ∀ n, g n ≤ G := by
  have he := epsStar_pos T
  have h1 : IsBoundedUnder (· ≤ ·) atTop g := ⟨max 1 (epsStar T)⁻¹, by
    rw [eventually_map]
    filter_upwards [core_coupling_bounded T H hL] with n hn
    rcases le_total (g n) 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h4 : 0 < g n ^ 4 := pow_pos (H.1 n) 4
      have h5 : g n ^ 4 ≤ (epsStar T)⁻¹ := (le_inv_comm₀ he h4).1 hn.le
      exact (le_self_pow₀ h (by norm_num)).trans h5⟩
  obtain ⟨G, hG⟩ := h1.bddAbove_range
  exact ⟨G, fun n => hG ⟨n, rfl⟩⟩

/-- **For insertions of bounded slope the clause `UniformTime` of `ContinuumCore` is the boundedness of the couplings.** -/
theorem coreAt_iff_of_slope (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) : CoreAt T L g A ↔ (∀ n, 0 < g n) ∧ (∃ G : ℝ, ∀ n, g n ≤ G) ∧
    UniformField T g A L ∧ ∀ (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p → Converges L T g A p K →
      SpeedOne K ∧ Interacting K ∧ Clustering K := by
  constructor
  · intro H
    exact ⟨H.1, coupling_bounded_of_coreAt T H hL, H.2.2.1, H.2.2.2⟩
  · rintro ⟨h1, ⟨G, hG⟩, h2, h3⟩
    exact ⟨h1, uniformTime_of_slope T hL (fun n => (h1 n).le) hG hA, h2, h3⟩

end words

/-! ## 4. `Slope` does not bound the insertion -/

/-- A constant insertion has slope `0`, whatever its size. -/
theorem slope_constObs (c : ℝ) : Slope 0 (constObs c) :=
  ⟨fun _ => c, contDiffOn_const, fun _ _ => rfl, fun z => by simp⟩

/-- **`UniformField` does not follow from bounded slope**: at every choice of couplings the insertions `A n v = n`, whose slope is `0`, fail it. By `uniformTime_of_slope` they satisfy
`UniformTime` when the couplings are bounded, so on this class the first clause does not give the second. The Euclidean form of `not_uniformTests_unbounded` (`SliceTests.lean`). -/
theorem not_uniformField_const {L : ℝ} (hL : 0 < L) (g : ℕ → ℝ) : ¬ UniformField T g (fun n _ => constObs n) L := fun H => by
  obtain ⟨r, δ, hδ, h⟩ := H 0 [] 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / (L * δ))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hc : |Real.pi / (L * n)| ≤ δ := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  have h1 := h n (constTest L (Real.pi / (L * n))) (small_constTest hc)
  set x := vac T (n + 1) (epsL_nonneg g n) with hx
  have e : phaseOp (smear L (fun n _ => constObs n) n 0 (constTest L (Real.pi / (L * n)))) x = (-1 : ℂ) • x := by
    refine Lp.ext ?_
    filter_upwards [phaseOp_ae (smear L (fun n _ => constObs n) n 0 (constTest L (Real.pi / (L * n)))) x, Lp.coeFn_smul (-1 : ℂ) x] with z a b
    rw [a, b, Pi.smul_apply, smul_eq_mul, smear_const hL, show L * (Real.pi / (L * n)) * n = Real.pi by field_simp, Complex.exp_pi_mul_I]
  have e1 : latK T L g (fun n _ => constObs n) n [] (Letter.weyl 0 (constTest L (Real.pi / (L * n))) :: []) -
      latK T L g (fun n _ => constObs n) n [] [] = -2 := by
    have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx, norm_vac]; simp
    show ⟪x, phaseOp _ x⟫_ℂ - ⟪x, x⟫_ℂ = -2
    rw [e, inner_smul_right, hxx]
    norm_num
  rw [e1] at h1
  norm_num at h1

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.heat_energy
#print axioms RH.GravityLaw.CircleTime.heat_sub_le
#print axioms RH.GravityLaw.CircleTime.word_energy
#print axioms RH.GravityLaw.CircleTime.time_modulus
#print axioms RH.GravityLaw.CircleTime.uniformTime_of_scaled
#print axioms RH.GravityLaw.CircleTime.uniformTime_of_normalised
#print axioms RH.GravityLaw.CircleTime.uniformTime_of_slope
#print axioms RH.GravityLaw.CircleTime.normalised_of_slope
#print axioms RH.GravityLaw.CircleTime.coupling_bounded_of_coreAt
#print axioms RH.GravityLaw.CircleTime.coreAt_iff_of_slope
#print axioms RH.GravityLaw.CircleTime.not_uniformField_const
