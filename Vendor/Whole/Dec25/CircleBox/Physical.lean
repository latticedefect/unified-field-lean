import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Compactness
import Vendor.Whole.Dec23.TransferOperator.KernelGap
import Vendor.Whole.Dec25.CircleBox.SmallCoupling

/-!
# The ratio of the circle of tables, and what it gives and forbids in the continuum

The dictionary with the Yang–Mills lattice. There the slice of side `L` carries the operator `transfer N L β` of one step of time, and
the gap is `HasRatio (transfer N L β) e^{-δ}` with one `δ` for every `L`. Here the slice is the circle of `n + 1` tables and the operator
is the Euclidean evolution for one unit of time, `heat T (n+1) _ (scaleL L g n) 1`.

* `HasRatioK 𝕜 S r`: the definition of `RH.TransferOperator.HasRatio` over `𝕜`; at `𝕜 = ℝ` it is that one by `Iff.rfl`.
* `CircleRatio T L g n r`, `CircleUniformGap T L g`: one ratio `r < 1` at every number of points.
* `circleRatio_iff`: for `0 ≤ r < 1` the ratio holds exactly when `e^{-physGap} ≤ r`, `physGap = (g²(n+1)/2L)(λ_1 - λ_0)`.
  `circleUniformGap_iff`: the uniform gap is one `γ > 0` with `γ ≤ physGap` at every `n`, the hypothesis of `limit_clustering`.
* `clustering_of_uniformGap`: it gives the clause `Clustering` of every limit.
* **The other side.** `factorises_of_gap_top`: if `physGap → ∞` along a sequence and the bound `UniformTime` holds, the limit is trivial,
  `K w w' = K w [] · K [] w'`; `Factorised.not_speedOne`, `Factorised.not_interacting`: a trivial limit has neither clause.
* `core_gap_bounded`: so couplings that satisfy `ContinuumCore` have `physGap` bounded above.
* `leaves_window`: and leave every window `ε_n = g_n⁻⁴ ≤ C` in which `λ_1 - λ_0 ≥ γ > 0`, for all large `n`.
  `core_coupling`: `cStar T < ε_n (n+1)` for all large `n`, no hypothesis; `core_coupling_strong`: `epsStar T < ε_n` for all large `n`,
  given `SpaceSpectral` on `[0, epsStar T]`. The window of small coupling, where the one-box method gives the gap, covers no part of
  `ContinuumCore`'s `g`.

Used by name: `heat_gap`, `heat_eigen`, `latK_clustering` (`ManyPoints/Vacuum.lean`), `limit_clustering`, `exists_subseq_converges`,
`evolve_close` (`Compactness.lean`), `RealTime.unique`, `Interacting.moves` (`Clauses.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints Filter Set

open scoped Topology Real NNReal InnerProductSpace ComplexConjugate

/-! ## 1. The ratio -/

/-- **The spectral ratio** over a field `𝕜`. -/
def HasRatioK (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (S : H →L[𝕜] H) (r : ℝ) : Prop :=
  ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ S Ω = (lam : 𝕜) • Ω ∧ ∀ f, inner 𝕜 Ω f = 0 → ‖S f‖ ≤ r * lam * ‖f‖

/-- Over `ℝ` it is the ratio of the Yang–Mills transfer operator. -/
theorem hasRatioK_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : H →L[ℝ] H) (r : ℝ) :
    HasRatioK ℝ S r ↔ RH.TransferOperator.HasRatio S r := Iff.rfl

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ)

/-- The energy gap of the circle of `n + 1` tables in the units of the continuum. -/
def physGap (n : ℕ) : ℝ := scaleL L g n * (lamN T (n + 1) 1 (epsL g n) - lamN T (n + 1) 0 (epsL g n))

/-- The Euclidean evolution of the circle of `n + 1` tables for one unit of time has the ratio `r`. -/
def CircleRatio (n : ℕ) (r : ℝ) : Prop := HasRatioK ℂ (heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) 1) r

/-- **One ratio below one at every number of points.** -/
def CircleUniformGap : Prop := ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n, CircleRatio T L g n r

variable {L g}

theorem scaleL_eq (hL : 0 < L) (n : ℕ) : (scaleL L g n : ℝ) = g n ^ 2 * ((n : ℝ) + 1) / (2 * L) :=
  Real.coe_toNNReal _ (by positivity)

theorem scaleL_pos (hL : 0 < L) {n : ℕ} (hg : 0 < g n) : (0 : ℝ) < scaleL L g n := by
  rw [scaleL_eq hL]; positivity

/-- **At every number of points there is a gap.** -/
theorem physGap_pos (hL : 0 < L) {n : ℕ} (hg : 0 < g n) : 0 < physGap T L g n :=
  mul_pos (scaleL_pos hL hg) (sub_pos.2 (lamN_gap (N := n + 1) T (epsL_nonneg g n)))

/-- **The ratio is `e^{-physGap}`.** -/
theorem circleRatio_iff (hL : 0 < L) {n : ℕ} (hg : 0 < g n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    CircleRatio T L g n r ↔ Real.exp (-physGap T L g n) ≤ r := by
  have hε := epsL_nonneg g n
  have hd : ∀ i, heat T (n + 1) hε (scaleL L g n) 1 (eigB T (n + 1) hε i) =
      ((Real.exp (-(scaleL L g n * (lamN T (n + 1) i (epsL g n) - lamN T (n + 1) 0 (epsL g n)))) : ℝ) : ℂ) •
        eigB T (n + 1) hε i := fun i => by
    have := heat_eigen T (n + 1) hε (scaleL L g n) 1 (eigB_eigen T (n + 1) hε i)
    simpa using this
  have hn : ∀ i, ‖eigB T (n + 1) hε i‖ = 1 := (eigB T (n + 1) hε).orthonormal.1
  constructor
  · rintro ⟨lam, Ω, hl, hΩ, hS', hf⟩
    have hS : heat T (n + 1) hε (scaleL L g n) 1 Ω = ((lam : ℝ) : ℂ) • Ω := hS'
    have hl1 : lam ≤ 1 := by
      have := norm_heat_le T (n + 1) hε (scaleL L g n) 1 Ω
      rw [hS, norm_smul, hΩ, mul_one, Complex.norm_real, Real.norm_of_nonneg hl.le] at this
      exact this
    have hrl : r * lam ≤ r := mul_le_of_le_one_right hr0 hl1
    have hs : ∀ i, (lam : ℂ) * ⟪Ω, eigB T (n + 1) hε i⟫_ℂ =
        ((Real.exp (-(scaleL L g n * (lamN T (n + 1) i (epsL g n) - lamN T (n + 1) 0 (epsL g n)))) : ℝ) : ℂ) *
          ⟪Ω, eigB T (n + 1) hε i⟫_ℂ := fun i => by
      have := heat_symm T (n + 1) hε (scaleL L g n) 1 Ω (eigB T (n + 1) hε i)
      rwa [hS, hd, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at this
    have hb : ∀ i, ⟪Ω, eigB T (n + 1) hε i⟫_ℂ = 0 →
        Real.exp (-(scaleL L g n * (lamN T (n + 1) i (epsL g n) - lamN T (n + 1) 0 (epsL g n)))) ≤ r * lam := fun i hi => by
      have := hf _ hi
      rwa [hd, norm_smul, hn, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
    by_cases h1 : ⟪Ω, eigB T (n + 1) hε 1⟫_ℂ = 0
    · exact (hb 1 h1).trans hrl
    · exfalso
      have e1 := mul_right_cancel₀ h1 (hs 1)
      have e2 : lam = Real.exp (-physGap T L g n) := by exact_mod_cast e1
      have hlt : lam < 1 := by
        rw [e2, Real.exp_lt_one_iff]; exact neg_neg_of_pos (physGap_pos T hL hg)
      have h0 : ⟪Ω, eigB T (n + 1) hε 0⟫_ℂ = 0 := by
        by_contra h0
        have e3 := mul_right_cancel₀ h0 (hs 0)
        have e4 : lam = 1 := by simpa using e3
        linarith
      have := hb 0 h0
      rw [sub_self, mul_zero, neg_zero, Real.exp_zero] at this
      linarith
  · intro h
    refine ⟨1, vac T (n + 1) hε, one_pos, norm_vac T (n + 1) hε, ?_, fun f hf => ?_⟩
    · rw [heat_vac]; simp
    · have h1 := heat_gap T (n + 1) hε (scaleL L g n) 1 f
      have h2 : ⟪vac T (n + 1) hε, f⟫_ℂ = 0 := hf
      rw [h2, zero_smul, sub_zero, NNReal.coe_one, one_mul] at h1
      rw [mul_one]
      exact h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg f))

/-- **The uniform gap is a lower bound on the energy gap**, the hypothesis of `limit_clustering`. -/
theorem circleUniformGap_iff (hL : 0 < L) (hg : ∀ n, 0 < g n) :
    CircleUniformGap T L g ↔ ∃ γ : ℝ, 0 < γ ∧ ∀ n, γ ≤ physGap T L g n := by
  constructor
  · rintro ⟨r, h0, h1, h⟩
    have h' := fun n => (circleRatio_iff T hL (hg n) h0 h1).1 (h n)
    have hr : 0 < r := (Real.exp_pos _).trans_le (h' 0)
    refine ⟨-Real.log r, neg_pos.2 (Real.log_neg hr h1), fun n => ?_⟩
    have := (Real.le_log_iff_exp_le hr).2 (h' n)
    linarith
  · rintro ⟨γ, hγ, h⟩
    have h1 : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hγ)
    exact ⟨Real.exp (-γ), (Real.exp_pos _).le, h1, fun n =>
      (circleRatio_iff T hL (hg n) (Real.exp_pos _).le h1).2 (Real.exp_le_exp.2 (neg_le_neg (h n)))⟩

/-- A lower bound for all large `n` is enough. -/
theorem circleUniformGap_of_eventually (hL : 0 < L) (hg : ∀ n, 0 < g n) {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ᶠ n in atTop, γ ≤ physGap T L g n) : CircleUniformGap T L g := by
  rw [circleUniformGap_iff T hL hg]
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  have key : ∀ m, ∃ δ : ℝ, 0 < δ ∧ ∀ n < m, δ ≤ physGap T L g n := fun m => by
    induction m with
    | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ m ih =>
      obtain ⟨δ, h1, h2⟩ := ih
      refine ⟨min δ (physGap T L g m), lt_min h1 (physGap_pos T hL (hg m)), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h3 | rfl
      · exact (min_le_left _ _).trans (h2 n h3)
      · exact min_le_right _ _
  obtain ⟨δ, h1, h2⟩ := key M
  refine ⟨min γ δ, lt_min hγ h1, fun n => ?_⟩
  rcases lt_or_ge n M with h3 | h3
  · exact (min_le_right _ _).trans (h2 n h3)
  · exact (min_le_left _ _).trans (hM n h3)

/-- **The uniform gap gives the unique vacuum of every limit.** -/
theorem clustering_of_uniformGap (hL : 0 < L) (hg : ∀ n, 0 < g n) (H : CircleUniformGap T L g) (A : ℕ → ℕ → Obs) {p : ℕ → ℕ}
    {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g A p K) : Clustering K := by
  obtain ⟨γ, hγ, h⟩ := (circleUniformGap_iff T hL hg).1 H
  exact (limit_clustering hγ h hK).2

/-! ## 2. A trivial limit -/

/-- The correlations are the products of the vacuum expectations. -/
def Factorised (K : List (Letter L) → List (Letter L) → ℂ) : Prop := ∀ w w', K w w' = K w [] * K [] w'

variable {A : ℕ → ℕ → Obs} {K : List (Letter L) → List (Letter L) → ℂ}

/-- **If the gap of the lattice theories grows without bound and the evolution is uniformly continuous, the limit is trivial.** -/
theorem factorises_of_gap_top (HT : UniformTime T g A L) {p : ℕ → ℕ} (hgap : Tendsto (fun n => physGap T L g (p n)) atTop atTop)
    (hK : Converges L T g A p K) : Factorised K := fun w w' => by
  have h1 : ∀ t : ℝ≥0, 0 < t → K w (Letter.evolve t :: w') = K w [] * K [] w' := fun t ht => by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    have h2 : Tendsto (fun n => Real.exp (-((t : ℝ) * physGap T L g (p n)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hgap.const_mul_atTop (NNReal.coe_pos.2 ht))
    refine le_of_tendsto_of_tendsto ((hK _ _).sub ((hK _ _).mul (hK _ _))).norm h2 (Eventually.of_forall fun n => ?_)
    refine (latK_clustering T g A (p n) t w w').trans (le_of_eq ?_)
    simp only [physGap, mul_assoc]
  refine eq_of_forall_dist_le fun η hη => ?_
  obtain ⟨δ, h2, h3⟩ := evolve_close HT w' hη
  rw [← h1 δ h2, dist_eq_norm, norm_sub_rev]
  refine le_of_tendsto ((hK _ _).sub (hK _ _)).norm (Eventually.of_forall fun n => ?_)
  refine (latK_close (p n) _ _ _ _).trans ?_
  rw [sub_self, norm_zero, zero_add]
  have h4 := h3 (p n) δ 0 (zero_le) (by rw [zero_add])
  have h5 : word T L g A (p n) (Letter.evolve 0 :: w') = word T L g A (p n) w' := heat_zero _ _ _ _ _
  rwa [h5] at h4

theorem Factorised.evolve (hF : Factorised K) (hA : KernelAxioms L K) (t : ℝ≥0) (w w' : List (Letter L)) :
    K w (Letter.evolve t :: w') = K w [] * K [] w' := by
  rw [hF, ← hA.evolve_symmetric, hA.hermitian [Letter.evolve t] w', hA.vacuum_invariant, ← hA.hermitian]

/-- **A trivial limit carries no signals.** -/
theorem Factorised.not_speedOne (hF : Factorised K) (hA : KernelAxioms L K) : ¬ SpeedOne K := fun H => by
  obtain ⟨v, u, h, k, τ, -, Φ, Ψ, a, b, c⟩ := H.2 (1 / 2) (by norm_num) (by norm_num)
  have hc : ∀ w w', RealTime K w w' fun _ => K w [] * K [] w' := fun w w' =>
    ⟨diffContOnCl_const, fun t => (hF.evolve hA t w w').symm⟩
  refine c ?_
  rw [a.unique (hc _ _), b.unique (hc _ _)]
  have e : ∀ (v : ℕ) (h : Test L), K [Letter.weyl v (-h)] [] = K [] [Letter.weyl v h] := fun v h => by
    rw [hA.weyl_adjoint, neg_neg]
  rw [e, e, mul_comm]

/-- **A trivial limit has the spectrum of no field at all**, so it fails the clause `Interacting`. -/
theorem Factorised.not_interacting (hF : Factorised K) (hA : KernelAxioms L K) : ¬ Interacting K := fun H => by
  obtain ⟨w, w', r, t, -, -, h⟩ := H.moves
  exact h (by rw [hF.evolve hA, hF.evolve hA])

/-! ## 3. What `ContinuumCore` asks of the couplings -/

/-- **Couplings with the two bounds, all of whose limits carry signals, have a bounded energy gap.** -/
theorem core_gap_bounded (hL : 0 < L) (hg : ∀ n, 0 < g n) (HT : UniformTime T g A L) (HF : UniformField T g A L)
    (H : ∀ (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p → Converges L T g A p K →
      SpeedOne K ∨ Interacting K) : ∃ B : ℝ, ∀ n, physGap T L g n ≤ B := by
  by_contra hcon
  push Not at hcon
  have hfr : ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) < physGap T L g n := fun m => by
    refine frequently_atTop.2 fun M => ?_
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := hcon (∑ i ∈ Finset.range M, physGap T L g i + m)
    have h0 : ∀ i ∈ Finset.range M, 0 ≤ physGap T L g i := fun i _ => (physGap_pos T hL (hg i)).le
    rcases lt_or_ge n M with h1 | h1
    · have := Finset.single_le_sum h0 (Finset.mem_range.2 h1)
      have := Nat.cast_nonneg (α := ℝ) m
      linarith
    · have := h n h1
      have := Finset.sum_nonneg h0
      linarith
  obtain ⟨p, hp, hp1⟩ := extraction_forall_of_frequently hfr
  obtain ⟨q, hq, K, hK⟩ := exists_subseq_converges hL HT HF p
  have htop : Tendsto (fun n => physGap T L g ((p ∘ q) n)) atTop atTop :=
    (tendsto_atTop_mono (fun n => (hp1 n).le) tendsto_natCast_atTop_atTop).comp hq.tendsto_atTop
  have hF := factorises_of_gap_top T HT htop hK
  have hA : KernelAxioms L K := KernelAxioms.of_tendsto (fun n => latK_axioms T L g A ((p ∘ q) n)) hK
  rcases H (p ∘ q) K (hp.comp hq) hK with h | h
  · exact hF.not_speedOne hA h
  · exact hF.not_interacting hA h

/-- **They leave every window of bounded `ε_n = g_n⁻⁴` in which the lattice gap `λ_1 - λ_0` has a positive lower bound.** -/
theorem leaves_window (hL : 0 < L) (hg : ∀ n, 0 < g n) {B : ℝ} (hB : ∀ n, physGap T L g n ≤ B) {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) :
    ∀ᶠ n in atTop, epsL g n ≤ C → lamN T (n + 1) 1 (epsL g n) - lamN T (n + 1) 0 (epsL g n) < γ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * L ^ 2 * C * (B / γ) ^ 2)
  filter_upwards [eventually_ge_atTop M] with n hn hε
  by_contra hcon
  push Not at hcon
  have hs := scaleL_pos hL (hg n)
  have h1 : scaleL L g n * γ ≤ B := (mul_le_mul_of_nonneg_left hcon hs.le).trans (hB n)
  have h2 : (scaleL L g n : ℝ) ≤ B / γ := (le_div_iff₀ hγ).2 h1
  have h3 := pow_le_pow_left₀ hs.le h2 2
  have hg4 : 0 < g n ^ 4 := pow_pos (hg n) 4
  have h4 : 1 ≤ C * g n ^ 4 := by
    unfold epsL at hε
    have := mul_le_mul_of_nonneg_right hε hg4.le
    rwa [inv_mul_cancel₀ hg4.ne'] at this
  have hn1 : (M : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h5 : (n : ℝ) + 1 ≤ 4 * L ^ 2 * C * (scaleL L g n : ℝ) ^ 2 := by
    rw [scaleL_eq hL]
    have e : 4 * L ^ 2 * C * (g n ^ 2 * ((n : ℝ) + 1) / (2 * L)) ^ 2 = C * g n ^ 4 * ((n : ℝ) + 1) ^ 2 := by field_simp; ring
    rw [e]
    calc (n : ℝ) + 1 ≤ 1 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * L ^ 2 * C)
  linarith

/-- The clauses of `ContinuumCore` for one circle, one choice of couplings and one of insertions. -/
def CoreAt (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs) : Prop := (∀ n, 0 < g n) ∧ UniformTime T g A L ∧
  UniformField T g A L ∧ ∀ (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p → Converges L T g A p K →
    SpeedOne K ∧ Interacting K ∧ Clustering K

theorem continuumCore_iff : ContinuumCore T ↔ ∀ L : ℝ, 0 < L → ∃ (g : ℕ → ℝ) (A : ℕ → ℕ → Obs), CoreAt T L g A := Iff.rfl

theorem CoreAt.gap_bounded (H : CoreAt T L g A) (hL : 0 < L) : ∃ B : ℝ, ∀ n, physGap T L g n ≤ B :=
  core_gap_bounded T hL H.1 H.2.1 H.2.2.1 fun p K hp hK => Or.inl (H.2.2.2 p K hp hK).1

/-- **`ContinuumCore`'s couplings satisfy `g_n⁴ < (n+1)/cStar T` for all large `n`.** No hypothesis. -/
theorem core_coupling (H : CoreAt T L g A) (hL : 0 < L) : ∀ᶠ n : ℕ in atTop, cStar T < epsL g n * ((n : ℝ) + 1) := by
  obtain ⟨B, hB⟩ := H.gap_bounded T hL
  filter_upwards [leaves_window T hL H.1 hB (cStar_pos T) (half_pos (firstGap_pos T))] with n hn
  by_contra h
  push Not at h
  have h0 := epsL_nonneg g n
  have h1 : epsL g n ≤ cStar T := le_trans (le_mul_of_one_le_right h0 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) h
  exact absurd (gap_half T (n + 1) h0 (by push_cast; exact h)) (not_le.2 (hn h1))

/-- **They leave the window of small coupling for good**: `epsStar T < ε_n`, so `g_n` stays bounded, given the transfer operator along
the circle at small coupling. -/
theorem core_coupling_strong (H : CoreAt T L g A) (hL : 0 < L)
    (HS : ∀ ε, 0 ≤ ε → ε ≤ epsStar T → SpaceSpectral T ε) : ∀ᶠ n in atTop, epsStar T < epsL g n := by
  obtain ⟨B, hB⟩ := H.gap_bounded T hL
  filter_upwards [leaves_window T hL H.1 hB (epsStar_pos T) (gammaStar_pos T)] with n hn
  by_contra h
  push Not at h
  have h0 := epsL_nonneg g n
  exact absurd (circle_gap_small T h0 h (HS _ h0 h) (n + 1)) (not_le.2 (hn h))

/-! ## 4. The clauses from one box -/

/-- **The one box of the circle, in the units of the continuum**: one time `t` and one bound `u < 1/20` such that for all large `n` some
box of an even number `N ≤ n + 1` of tables has defect at most `u` at the inverse temperature `t`.

This is a sufficient condition for a gap. The doubling in the size compares the lowest energy of `2N` tables with twice that of `N`, so
the box has to be longer than the correlation length: on a circle shorter than that it can fail although each `physGap` is positive. -/
def CircleSmallBox (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) : Prop := ∃ t : ℝ, 0 < t ∧ ∃ u : ℝ, 0 < u ∧ u < 1 / 20 ∧
  ∀ᶠ n in atTop, ∃ N, 2 ≤ N ∧ Even N ∧ N ≤ n + 1 ∧ circleBox T (epsL g n) (scaleL L g n * t) N ≤ u

/-- **The one box gives the uniform gap.** -/
theorem circleUniformGap_of_smallBox (hL : 0 < L) (hg : ∀ n, 0 < g n) (HS : ∀ n, SpaceSpectral T (epsL g n))
    (H : CircleSmallBox T L g) : CircleUniformGap T L g := by
  obtain ⟨t, ht, u, hu0, hu, h⟩ := H
  refine circleUniformGap_of_eventually T hL hg (γ := -Real.log (5 * u) / t)
    (div_pos (neg_pos.2 (Real.log_neg (by linarith) (by linarith))) ht) ?_
  filter_upwards [h] with n hn
  obtain ⟨N, h1, h2, h3, h4⟩ := hn
  have hs := scaleL_pos hL (hg n)
  have := mul_le_mul_of_nonneg_left
    (circle_gap_of_box T (epsL_nonneg g n) (mul_pos hs ht) (HS n) h1 h2 hu0 hu h4 (n + 1) h3) hs.le
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- **`ContinuumCore` from the one box and the clauses that do not concern the gap**: insertions bounded uniformly, the bound
`UniformTime`, signals of speed one and an interacting spectrum in the limits, and the transfer operator along the circle. -/
theorem continuumCore_of_box (H : ∀ L : ℝ, 0 < L → ∃ (g : ℕ → ℝ) (A : ℕ → ℕ → Obs), (∀ n, 0 < g n) ∧
    (∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) ∧ UniformTime T g A L ∧ (∀ n, SpaceSpectral T (epsL g n)) ∧ CircleSmallBox T L g ∧
    ∀ (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p → Converges L T g A p K →
      SpeedOne K ∧ Interacting K) : ContinuumCore T := fun L hL => by
  obtain ⟨g, A, hg, hA, HT, HS, HB, h⟩ := H L hL
  refine ⟨g, A, hg, HT, uniformField_of_bounded T g A L hL hA, fun p K hp hK => ?_⟩
  obtain ⟨h1, h2⟩ := h p K hp hK
  exact ⟨h1, h2, clustering_of_uniformGap T hL hg (circleUniformGap_of_smallBox T hL hg HS HB) A hK⟩

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.circleUniformGap_iff
#print axioms RH.GravityLaw.CircleBox.clustering_of_uniformGap
#print axioms RH.GravityLaw.CircleBox.factorises_of_gap_top
#print axioms RH.GravityLaw.CircleBox.core_gap_bounded
#print axioms RH.GravityLaw.CircleBox.core_coupling
#print axioms RH.GravityLaw.CircleBox.core_coupling_strong
#print axioms RH.GravityLaw.CircleBox.circleUniformGap_of_smallBox
#print axioms RH.GravityLaw.CircleBox.continuumCore_of_box
