import Vendor.Whole.Dec28.SerreLaw.TwistedGram
import Vendor.Nov01.Polya
import Vendor.Nov05.Hardy
import Theorems.Thm_RH_Hardy_PhiC_eq_Phi
import Theorems.Thm_RH_Hammer_JensenClosed_RH_Jensen_Phi_pos
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.PSeries

/-!
# The Pólya prime edges, and the networks' limit as the prime side of the explicit formula

Tom, 2026-12-28: "Port the edges".

The thesis's edge vectors (`RHClose.PolyaPeterssonEdge`): for a window `f` and a prime power `n`,

  `e(n) = √(Λ(n)/√n) · √(Φ(w) Φ(w + log n)) (f(w) − f(w + log n))` in `L²(ℝ)`,

with `Φ` Pólya's kernel, so `‖e(n)‖² = (Λ(n)/√n) ∫ Φ(w) Φ(w + log n) (f(w) − f(w + log n))² dw`, the prime term of Weil's
explicit formula in Pólya's form (`fullWeightedPrimeTerm`, its sum `fullWeightedPrimeEnergy`). Ported on the tree's own kernel
`RH.Thesis.Polya.Phi`, formula for formula the thesis's `RiemannHypothesis.PolyaKernel.Phi`, with the tree's facts about it:
`Phi_pos` (`JensenClosed`), `HZero.polya_even_vendored` (the theta functional equation), `Phi_bound`
(`|Φ(u)| ≤ C e^{9u/2 − π e^{2u}}`, `u ≥ 0`), and continuity from `Hardy.continuous_PhiC_line_vendored` and `PhiC_eq_Phi`.

* **`phi_tail`**: `Φ(t) ≤ C e^{−k|t|}` for `|t|` large, every `k`: the super-exponential bound and evenness (the thesis's
  `PolyaWeightedJumpRapidTail.phi_exp_tail`, from its `polya_decay_two_sided`; here from `Phi_bound`).
* **`weightedJump_le`**: for a continuous compactly supported `f`, `∫ Φ(w) Φ(w + u) (f(w) − f(w + u))² dw ≤ K e^{−20u}`.
* **`summable_primeEdge`**: `Σ n ‖e(n)‖ < ∞` (the thesis's `summable_pow5_primeEdge_norm` asks `n⁵`; the networks need `n`).
* **`twistedTraceGram_tendsto_polya`**, **`twistedTraceGram_tendsto_window`**: on the supersingular networks, the twisted
  `V`-trace Gram on the Pólya edges tends to `fullWeightedPrimeEnergy f`, for every continuous compactly supported `f`, in
  particular every window of the tree's `RH.Thesis.IsWindow`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace ArithmeticFunction.vonMangoldt

namespace RH.SerreLaw

open RH.PastExtremal RH.PastExtremal.SupersingularSerre
open RH.Thesis.Polya (Phi)

/-! ## Pólya's kernel -/

theorem phi_pos (u : ℝ) : 0 < Phi u := RH.Hammer.JensenClosed.RH.Jensen.Phi_pos u

theorem phi_even (u : ℝ) : Phi (-u) = Phi u := RH.Thesis.Polya.HZero.polya_even_vendored u

theorem phi_continuous : Continuous Phi := by
  have h := RH.Hardy.continuous_PhiC_line_vendored (y := 0) (by rw [abs_zero]; positivity)
  have h2 : Continuous fun u : ℝ => (RH.Hardy.PhiC ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re :=
    Complex.continuous_re.comp h
  refine h2.congr fun u => ?_
  simp [RH.Hardy.PhiC_eq_Phi]

theorem phi_neg_eq (v : ℝ) : Phi v = Phi (-v) := by
  have e := phi_even (-v)
  rw [neg_neg] at e
  exact e

/-- **`Φ` is bounded.** -/
theorem phi_le_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ v, Phi v ≤ B := by
  obtain ⟨C, hC, h⟩ := RH.Thesis.Polya.Phi_bound
  have key : ∀ u : ℝ, 0 ≤ u → Phi u ≤ C := fun u hu => by
    have h1 := h u hu
    have he : Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [Real.pi_gt_three, Real.add_one_le_exp (2 * u), Real.exp_pos (2 * u)]
    calc Phi u ≤ |Phi u| := le_abs_self _
      _ ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := h1
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left he hC
      _ = C := mul_one C
  refine ⟨C, hC, fun v => ?_⟩
  rcases le_or_gt 0 v with hv | hv
  · exact key v hv
  · rw [phi_neg_eq v]
    exact key (-v) (by linarith)

/-- **`Φ` beats every exponential**, on both sides: `Φ(t) ≤ C e^{−k|t|}` for `|t| ≥ T`. -/
theorem phi_tail (k : ℝ) (hk : 0 ≤ k) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ t, T ≤ |t| → Phi t ≤ C * Real.exp (-k * |t|) := by
  obtain ⟨C, hC, h⟩ := RH.Thesis.Polya.Phi_bound
  have hpi := Real.pi_pos
  have key : ∀ s : ℝ, (9 / 2 + k) / Real.pi + 1 ≤ s → Phi s ≤ C * Real.exp (-k * s) := fun s hs => by
    have hs0 : 0 ≤ s := le_trans (by positivity) hs
    have hlin : 9 / 2 + k ≤ Real.pi * s := by
      have h1 : (9 / 2 + k) / Real.pi ≤ s := by linarith
      rw [div_le_iff₀ hpi] at h1
      linarith
    have hsq : s ^ 2 ≤ Real.exp (2 * s) := by
      have h1 := Real.add_one_le_exp s
      have h2 : Real.exp (2 * s) = Real.exp s ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h2]
      nlinarith
    have hexp : 9 * s / 2 - Real.pi * Real.exp (2 * s) ≤ -k * s := by
      nlinarith [mul_le_mul_of_nonneg_right hlin hs0, mul_le_mul_of_nonneg_left hsq hpi.le]
    calc Phi s ≤ |Phi s| := le_abs_self _
      _ ≤ C * Real.exp (9 * s / 2 - Real.pi * Real.exp (2 * s)) := h s hs0
      _ ≤ C * Real.exp (-k * s) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hC
  refine ⟨C, (9 / 2 + k) / Real.pi + 1, hC, by positivity, fun t ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact key t ht
  · rw [abs_of_neg h0] at ht ⊢
    rw [phi_neg_eq t]
    exact key (-t) ht

/-! ## The edges (the thesis's `PolyaPeterssonEdge`, on the tree's kernel) -/

/-- The real square-root edge at shift `u`. -/
def polyaEdge (f : ℝ → ℝ) (u w : ℝ) : ℝ :=
  Real.sqrt (Phi w * Phi (w + u)) * (f w - f (w + u))

theorem polyaEdge_sq (f : ℝ → ℝ) (u w : ℝ) :
    polyaEdge f u w ^ 2 = Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 := by
  unfold polyaEdge
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (phi_pos w).le (phi_pos (w + u)).le)]

theorem polyaEdge_continuous {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) : Continuous (polyaEdge f u) := by
  unfold polyaEdge
  have hPhi : Continuous Phi := phi_continuous
  fun_prop

theorem polyaEdge_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) (u : ℝ) :
    HasCompactSupport (polyaEdge f u) := by
  have hshift : HasCompactSupport (fun w => f (w + u)) := by
    simpa [Function.comp_def] using hf.comp_homeomorph (Homeomorph.addRight u)
  have hdiff : HasCompactSupport (fun w => f w - f (w + u)) := hf.sub hshift
  unfold polyaEdge
  exact hdiff.mul_left

theorem polyaEdge_memLp {f : ℝ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) (u : ℝ) :
    MemLp (polyaEdge f u) 2 (volume : Measure ℝ) := by
  have hc := polyaEdge_continuous hfc u
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  exact (hc.pow 2).integrable_of_hasCompactSupport
    (by simpa [pow_two] using (polyaEdge_hasCompactSupport hfs u).mul_right (f' := polyaEdge f u))

/-- The canonical real `L²` edge vector. -/
def polyaEdgeLp (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) (u : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (polyaEdge_memLp hfc hfs u).toLp (polyaEdge f u)

/-- The weighted jump `∫ Φ(w) Φ(w + u) (f(w) − f(w + u))² dw` (the thesis's `weightedJump Phi`). -/
def weightedJump (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w : ℝ, Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2

theorem norm_sq_polyaEdgeLp (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) (u : ℝ) :
    ‖polyaEdgeLp f hfc hfs u‖ ^ 2 = weightedJump f u := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  unfold weightedJump
  apply integral_congr_ae
  filter_upwards [(polyaEdge_memLp hfc hfs u).coeFn_toLp] with w hw
  rw [polyaEdgeLp, hw]
  simp only [RCLike.inner_apply, Real.ringHom_apply]
  simpa [pow_two] using polyaEdge_sq f u w

/-- **The arithmetic Pólya tooth as a real Hilbert vector**: `√(Λ(n)/√n) · e_{log n}`. -/
def primeEdgeLp (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  Real.sqrt (Λ n / Real.sqrt (n : ℝ)) • polyaEdgeLp f hfc hfs (Real.log (n : ℝ))

/-- The prime term of the explicit formula in Pólya's form, `(Λ(n)/√n) · weightedJump(log n)`. -/
def fullWeightedPrimeTerm (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (Λ n / Real.sqrt (n : ℝ)) * weightedJump f (Real.log (n : ℝ))

/-- **The Pólya prime energy**, the prime side of Weil's explicit formula. -/
def fullWeightedPrimeEnergy (f : ℝ → ℝ) : ℝ := ∑' n : ℕ, fullWeightedPrimeTerm f n

theorem norm_sq_primeEdgeLp (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) (n : ℕ) :
    ‖primeEdgeLp f hfc hfs n‖ ^ 2 = fullWeightedPrimeTerm f n := by
  have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  unfold primeEdgeLp fullWeightedPrimeTerm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw, norm_sq_polyaEdgeLp]

/-! ## The rapid tail -/

theorem f_bounds {f : ℝ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧ (∀ w, |f w| ≤ M) ∧ ∀ w, R < |w| → f w = 0 := by
  obtain ⟨M, hM⟩ := hfc.bounded_above_of_compact_support hfs
  obtain ⟨R, hR⟩ := (hfs.isCompact.isBounded).subset_closedBall 0
  refine ⟨max M 0, max R 0, le_max_right _ _, le_max_right _ _, fun w => ?_, fun w hw => ?_⟩
  · have := hM w
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · by_contra h
    have hmem : w ∈ tsupport f := subset_tsupport f h
    have h2 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h2
    have := le_max_left R 0
    linarith

/-- **The weighted jump decays like `e^{−20u}`**, for a continuous compactly supported `f`. -/
theorem weightedJump_le {f : ℝ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∃ K A : ℝ, 0 ≤ K ∧ 0 ≤ A ∧ ∀ u, A ≤ u → 0 ≤ weightedJump f u ∧ weightedJump f u ≤ K * Real.exp (-20 * u) := by
  obtain ⟨M, R, hM0, hR0, hM, hR⟩ := f_bounds hfc hfs
  obtain ⟨B, hB0, hB⟩ := phi_le_bound
  obtain ⟨C, T, hC0, hT0, hT⟩ := phi_tail 21 (by norm_num)
  refine ⟨4 * M ^ 2 * B * C * Real.exp (21 * R) * (1 + 2 * R), 2 * R + T, by positivity, by positivity,
    fun u hu => ⟨?_, ?_⟩⟩
  · unfold weightedJump
    exact integral_nonneg fun w => by
      have := phi_pos w
      have := phi_pos (w + u)
      positivity
  · have hu0 : 0 ≤ u := by linarith
    set E : ℝ := C * Real.exp (21 * R) * Real.exp (-21 * u) with hE
    have hE0 : 0 ≤ E := by positivity
    have hshift : Real.exp (-21 * (u - R)) = Real.exp (21 * R) * Real.exp (-21 * u) := by
      rw [← Real.exp_add]; ring_nf
    -- the pair `Φ(w) Φ(w + u)` is small where `f(w)` or `f(w + u)` lives
    have hprod : ∀ w, (|w| ≤ R ∨ |w + u| ≤ R) → Phi w * Phi (w + u) ≤ B * E := by
      intro w hw
      rcases hw with hw | hw
      · have hwu : u - R ≤ |w + u| := by
          have := neg_abs_le w
          have := le_abs_self (w + u)
          linarith
        have h1 : Phi (w + u) ≤ C * Real.exp (-21 * |w + u|) := hT _ (by linarith)
        have h2 : C * Real.exp (-21 * |w + u|) ≤ E := by
          rw [hE, mul_assoc, ← hshift]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC0
        exact mul_le_mul (hB w) (h1.trans h2) (phi_pos _).le hB0
      · have hwu : u - R ≤ |w| := by
          have := le_abs_self (w + u)
          have := neg_le_abs w
          linarith
        have h1 : Phi w ≤ C * Real.exp (-21 * |w|) := hT _ (by linarith)
        have h2 : C * Real.exp (-21 * |w|) ≤ E := by
          rw [hE, mul_assoc, ← hshift]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC0
        calc Phi w * Phi (w + u) ≤ E * B := mul_le_mul (h1.trans h2) (hB _) (phi_pos _).le hE0
          _ = B * E := mul_comm _ _
    set g : ℝ → ℝ := fun w => Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 with hg
    have hzero : ∀ w, w ∉ Set.Icc (-R - u) R → g w = 0 := by
      intro w hw
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      have hf1 : f w = 0 := hR w (by
        rcases hw with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith)
      have hf2 : f (w + u) = 0 := hR (w + u) (by
        rcases hw with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith)
      simp only [hg, hf1, hf2, sub_self]
      ring
    have hbnd : ∀ w ∈ Set.Icc (-R - u) R, ‖g w‖ ≤ 4 * M ^ 2 * (B * E) := by
      intro w _
      have hg0 : 0 ≤ g w := by
        have := phi_pos w
        have := phi_pos (w + u)
        simp only [hg]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hg0]
      by_cases hcase : |w| ≤ R ∨ |w + u| ≤ R
      · have hp := hprod w hcase
        have hff : (f w - f (w + u)) ^ 2 ≤ 4 * M ^ 2 := by
          have h1 := hM w
          have h2 := hM (w + u)
          have h3 : |f w - f (w + u)| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
          calc (f w - f (w + u)) ^ 2 = |f w - f (w + u)| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
            _ = 4 * M ^ 2 := by ring
        have hpp : 0 ≤ Phi w * Phi (w + u) := mul_nonneg (phi_pos _).le (phi_pos _).le
        calc g w = Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2 := rfl
          _ ≤ (B * E) * (4 * M ^ 2) := mul_le_mul hp hff (sq_nonneg _) (by positivity)
          _ = 4 * M ^ 2 * (B * E) := by ring
      · push_neg at hcase
        have hf1 : f w = 0 := hR w hcase.1
        have hf2 : f (w + u) = 0 := hR (w + u) hcase.2
        have : g w = 0 := by simp only [hg, hf1, hf2, sub_self]; ring
        rw [this]
        positivity
    have hint : weightedJump f u = ∫ w in Set.Icc (-R - u) R, g w :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    have hfin : (volume : Measure ℝ) (Set.Icc (-R - u) R) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hle := norm_setIntegral_le_of_norm_le_const hfin hbnd
    rw [Real.volume_real_Icc_of_le (by linarith)] at hle
    have hJ : weightedJump f u ≤ 4 * M ^ 2 * (B * E) * (R - (-R - u)) := by
      rw [hint]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hle)
    have hexp : Real.exp (-21 * u) * (2 * R + u) ≤ Real.exp (-20 * u) * (1 + 2 * R) := by
      have h1 := Real.add_one_le_exp u
      have h2 : 1 ≤ Real.exp u := Real.one_le_exp hu0
      have hsplit : Real.exp (-20 * u) = Real.exp (-21 * u) * Real.exp u := by
        rw [← Real.exp_add]; ring_nf
      rw [hsplit, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left h2 hR0]
    calc weightedJump f u ≤ 4 * M ^ 2 * (B * E) * (R - (-R - u)) := hJ
      _ = 4 * M ^ 2 * B * C * Real.exp (21 * R) * (Real.exp (-21 * u) * (2 * R + u)) := by rw [hE]; ring
      _ ≤ 4 * M ^ 2 * B * C * Real.exp (21 * R) * (Real.exp (-20 * u) * (1 + 2 * R)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 4 * M ^ 2 * B * C * Real.exp (21 * R) * (1 + 2 * R) * Real.exp (-20 * u) := by ring

/-- **The edges are summable against `n`**: `Σ n ‖e(n)‖ < ∞`. -/
theorem summable_primeEdge (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Summable fun n : ℕ => (n : ℝ) * ‖primeEdgeLp f hfc hfs n‖ := by
  obtain ⟨K, A, hK0, hA0, hJ⟩ := weightedJump_le hfc hfs
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => Real.sqrt K * (1 / (n : ℝ) ^ 2))
    ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _) ?_
  have hlog : ∀ᶠ n : ℕ in atTop, A ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A
  filter_upwards [hlog, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  set e := primeEdgeLp f hfc hfs n
  have hsq : ‖e‖ ^ 2 ≤ K / (n : ℝ) ^ 19 := by
    rw [norm_sq_primeEdgeLp]
    unfold fullWeightedPrimeTerm
    obtain ⟨hJ0, hJle⟩ := hJ (Real.log n) hn
    have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
    have hsqrt : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn1'
    have hfac : Λ n / Real.sqrt n ≤ n := (div_le_self hΛ0 hsqrt).trans (hΛ.trans hlogn)
    have hexp : Real.exp (-20 * Real.log n) = 1 / (n : ℝ) ^ 20 := by
      rw [show (-20 : ℝ) * Real.log n = -((20 : ℕ) * Real.log n) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hnpos, one_div]
    calc Λ n / Real.sqrt n * weightedJump f (Real.log n) ≤ n * (K * Real.exp (-20 * Real.log n)) :=
          mul_le_mul hfac hJle hJ0 (by positivity)
      _ = K / (n : ℝ) ^ 19 := by rw [hexp]; field_simp <;> ring
  have h6 : ((n : ℝ) ^ 3 * ‖e‖) ^ 2 ≤ K := by
    calc ((n : ℝ) ^ 3 * ‖e‖) ^ 2 = (n : ℝ) ^ 6 * ‖e‖ ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 6 * (K / (n : ℝ) ^ 19) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K / (n : ℝ) ^ 13 := by field_simp <;> ring
      _ ≤ K := div_le_self hK0 (one_le_pow₀ hn1')
  have h7 : (n : ℝ) ^ 3 * ‖e‖ ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3 * ‖e‖)]
    exact Real.sqrt_le_sqrt h6
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (n : ℝ) * ‖e‖ = ((n : ℝ) ^ 3 * ‖e‖) * (1 / (n : ℝ) ^ 2) := by field_simp <;> ring
    _ ≤ Real.sqrt K * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h7 (by positivity)

/-! ## The networks' limit is the prime side of the explicit formula -/

/-- **The networks carry the prime side of Weil's explicit formula**: on the supersingular networks at the thesis's levels,
the twisted `V`-trace Gram on the Pólya edges of any continuous compactly supported `f` tends to `fullWeightedPrimeEnergy f`,
for every sequence of phases. -/
theorem twistedTraceGram_tendsto_polya {f : ℝ → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℕ → ℝ) :
    Tendsto (fun j => ∑ i ∈ primePowerLabels (level 0 j), ∑ k ∈ primePowerLabels (level 0 j),
      (12 / (((level 0 j : ℕ) : ℝ) - 1) * (vMat j i * vMat j k).trace) *
        (twistKernel (γ j) i k * ⟪normEdge (primeEdgeLp f hfc hfs) i, normEdge (primeEdgeLp f hfc hfs) k⟫))
      atTop (𝓝 (fullWeightedPrimeEnergy f)) := by
  have h := twistedTraceGram_tendsto (primeEdgeLp f hfc hfs) (summable_primeEdge f hfc hfs) γ
  have e : (∑' n : ℕ, if IsPrimePow n then ‖primeEdgeLp f hfc hfs n‖ ^ 2 else 0) = fullWeightedPrimeEnergy f := by
    unfold fullWeightedPrimeEnergy
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · exact norm_sq_primeEdgeLp f hfc hfs n
    · unfold fullWeightedPrimeTerm
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn, zero_div, zero_mul]
  rw [← e]
  exact h

theorem window_continuous {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : Continuous g :=
  hg.smooth.continuous

theorem window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (Real.log x / 2)) fun w hw => by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hw
    exact hg.support w hw

/-- **For the tree's windows** (`RH.Thesis.IsWindow`, the windows of its Weil form): the networks' twisted trace Gram tends
to the Pólya prime energy of the window. -/
theorem twistedTraceGram_tendsto_window {x : ℝ} {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) (γ : ℕ → ℝ) :
    Tendsto (fun j => ∑ i ∈ primePowerLabels (level 0 j), ∑ k ∈ primePowerLabels (level 0 j),
      (12 / (((level 0 j : ℕ) : ℝ) - 1) * (vMat j i * vMat j k).trace) *
        (twistKernel (γ j) i k * ⟪normEdge (primeEdgeLp g (window_continuous hg) (window_hasCompactSupport hg)) i,
          normEdge (primeEdgeLp g (window_continuous hg) (window_hasCompactSupport hg)) k⟫))
      atTop (𝓝 (fullWeightedPrimeEnergy g)) :=
  twistedTraceGram_tendsto_polya (window_continuous hg) (window_hasCompactSupport hg) γ

end RH.SerreLaw

#print axioms RH.SerreLaw.phi_continuous
#print axioms RH.SerreLaw.phi_tail
#print axioms RH.SerreLaw.norm_sq_primeEdgeLp
#print axioms RH.SerreLaw.weightedJump_le
#print axioms RH.SerreLaw.summable_primeEdge
#print axioms RH.SerreLaw.twistedTraceGram_tendsto_polya
#print axioms RH.SerreLaw.twistedTraceGram_tendsto_window
