import Vendor.Whole.Dec28.CircleTime.Rest
import Vendor.Whole.Dec28.CircleTime.CouplingFloor

/-!
# Insertions of bounded slope cannot serve `ContinuumCore`; with slopes `C/g` the coupling tends to zero

The clause `SpeedOne` asks that signals stay inside the light cone and that some signal is carried. At couplings kept away from `0` the two halves exclude each other, given `Clustering`.

* **`lattice_realTime`**: the correlations of the lattices converge at every **real** time to the continuation of the limit, for all words.
* **`im_tendsto`**: where the exponentials of distant fields commute in the vacuum of the limit (first half of `SpeedOne`), `Im ⟪Φ(h) vac, e^{iτH} Φ(k) vac⟫ → 0` on the lattices for `|τ|` below the
  distance of the supports.
* **`fld_tendsto`**: so the field on the vacuum comes to rest (`rest_limit`), and `Clustering` sends it to its vacuum component, which is `0`: `‖Φ_v(h) vac‖ → 0` for every field and test function.
* **`refused_along`**: then every exponential acts on the vacuum of the limit as a number, all commutators vanish there, and the second half of `SpeedOne` fails. So no limit along lattices with
  `0 < c ≤ g ≤ G` and slopes at most `C/g` has `SpeedOne` and `Clustering`.
* **`coreAt_tendsto_zero`**: whatever satisfies the clauses of `ContinuumCore` with slopes at most `C/g_n` has `g_n → 0`.
* **`not_coreAt_of_slope`**: insertions of slope bounded in `n` never satisfy them, at any couplings.

What makes this true is the table: its walls bound the height at one point by the energy, so `f(z_i) vac` has a norm bounded in `n` (`fourth_moment`), while a field with a sharp light cone and a
nonzero commutator must have a norm at one point that grows. `ContinuumCore` itself is **not** refuted: insertions of slope `C/g_n` with `g_n → 0` are left, and there `UniformTime` is a theorem.

Used by name: `rest_limit` (`Rest.lean`), `fourth_moment` (`OnePoint.lean`), `comm_expand`, `expand_le`, `exv_sub_le` (`LinearField.lean`), `realTime_tendsto` (`Spectrum.lean`), `word_energy`,
`normalised_of_slope` (`WordEnergy.lean`), `pinned_of_slope` (`CouplingFloor.lean`), `centre`, `centred_centre`, `slope_centre` (`FieldModulus.lean`), `exists_subseq_converges`, `CoreAt`,
`coupling_bounded_of_coreAt`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open MeasureTheory Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox

open scoped Topology InnerProductSpace NNReal ComplexConjugate

/-! ## 0. Clustering to second order, in any Hilbert space -/

theorem cluster_abstract {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {o x a : H} {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ ≤ ‖x‖)
    (hVV : ∀ x y, ⟪V x, y⟫_ℂ = ⟪x, V y⟫_ℂ) (ho : V o = o) (h1 : ‖o‖ = 1) (h0 : ⟪o, a⟫_ℂ = 0) {ε N D : ℝ} (hε : 0 ≤ ε) (hN : ‖a‖ ≤ N)
    (hr : ‖x - o - ((ε : ℂ) * Complex.I) • a‖ ≤ D) :
    ε ^ 2 * (⟪a, V a⟫_ℂ).re ≤ ‖⟪x, V x⟫_ℂ - ⟪x, o⟫_ℂ * ⟪o, x⟫_ℂ‖ + (2 * D ^ 2 + 2 * ε * N * D) := by
  set c : ℂ := (ε : ℂ) * Complex.I with hc
  have nc : ‖c‖ = ε := by rw [hc, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε]
  have cc : conj c * c = ((ε ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', nc]; push_cast; rfl
  have hD : 0 ≤ D := (norm_nonneg _).trans hr
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  set R := x - o - c • a with hR
  set b := c • a + R with hb
  have ex : x = o + b := by rw [hb, hR]; module
  have oo : ⟪o, o⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; simp
  have obR : ⟪o, b⟫_ℂ = ⟪o, R⟫_ℂ := by rw [hb, inner_add_right, inner_smul_right, h0, mul_zero, zero_add]
  have nb : ‖b‖ ≤ ε * N + D := (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, nc]; exact mul_le_mul_of_nonneg_left hN hε) hr)
  have nob : ‖⟪o, b⟫_ℂ‖ ≤ D := by
    rw [obR]; exact (norm_inner_le_norm _ _).trans (by rw [h1, one_mul]; exact hr)
  have nbo : ‖⟪b, o⟫_ℂ‖ ≤ D := by rw [← inner_conj_symm, RCLike.norm_conj]; exact nob
  have key : ((ε ^ 2 : ℝ) : ℂ) * ⟪a, V a⟫_ℂ = (⟪x, V x⟫_ℂ - ⟪x, o⟫_ℂ * ⟪o, x⟫_ℂ) + ⟪b, o⟫_ℂ * ⟪o, b⟫_ℂ - ⟪R, V b⟫_ℂ - ⟪c • a, V R⟫_ℂ := by
    have e1 : ⟪x, V x⟫_ℂ = 1 + ⟪o, b⟫_ℂ + ⟪b, o⟫_ℂ + ⟪b, V b⟫_ℂ := by
      rw [ex, map_add, ho, inner_add_left, inner_add_right, inner_add_right, ← hVV o b, ho, oo]; ring
    have e2 : ⟪x, o⟫_ℂ * ⟪o, x⟫_ℂ = (1 + ⟪b, o⟫_ℂ) * (1 + ⟪o, b⟫_ℂ) := by rw [ex, inner_add_left, inner_add_right, oo]
    have e3 : ⟪b, V b⟫_ℂ = ((ε ^ 2 : ℝ) : ℂ) * ⟪a, V a⟫_ℂ + ⟪R, V b⟫_ℂ + ⟪c • a, V R⟫_ℂ := by
      conv_lhs => rw [hb]
      rw [inner_add_left, map_add, inner_add_right (c • a), map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, cc, ← map_smul, ← map_add]
      ring
    rw [e1, e2, e3]; ring
  have k1 : ‖((ε ^ 2 : ℝ) : ℂ) * ⟪a, V a⟫_ℂ‖ ≤ ‖⟪x, V x⟫_ℂ - ⟪x, o⟫_ℂ * ⟪o, x⟫_ℂ‖ + D * D + D * (ε * N + D) + ε * N * D := by
    rw [key]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_)
    · rw [norm_mul]; exact mul_le_mul nbo nob (norm_nonneg _) hD
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul hr ((hV _).trans nb) (norm_nonneg _) hD)
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ((hV _).trans hr) (norm_nonneg _) (by positivity))
      rw [norm_smul, nc]; exact mul_le_mul_of_nonneg_left hN hε
  have k2 : ε ^ 2 * (⟪a, V a⟫_ℂ).re ≤ ‖((ε ^ 2 : ℝ) : ℂ) * ⟪a, V a⟫_ℂ‖ := by
    have := Complex.re_le_norm (((ε ^ 2 : ℝ) : ℂ) * ⟪a, V a⟫_ℂ)
    rwa [Complex.re_ofReal_mul] at this
  linarith

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} {g : ℕ → ℝ} {A : ℕ → ℕ → Obs}

/-! ## 1. Real time for all words -/

section realtime

variable (hL : 0 < L) (h0 : ∀ n, 0 < g n) (hA : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v))
include hL h0 hA

/-- Every word has bounded energy, for insertions of slope at most `C/g`. -/
theorem word_energyLe (w : List (Letter L)) : ∃ E : ℝ, 0 ≤ E ∧ ∀ n, EnergyLe (bN T g n) (enK T L g n) (word T L g A n w) E := by
  obtain ⟨E, hE0, hE⟩ := word_energy T (S := fun n => (g n)⁻¹) hL (fun v => (hA v).imp fun _ hC n => by rw [← div_eq_mul_inv]; exact hC n) w
  refine ⟨E / (2 * L), by positivity, fun n s => ?_⟩
  obtain ⟨q, h1, h2⟩ := hE g n
  have hgn := h0 n
  have k := heat_hasSum T n (epsL_nonneg g n) q
  rw [h1] at k
  have k1 : ∑ i ∈ s, levN T n (epsL g n) i * ‖⟪bN T g n i, word T L g A n w⟫_ℂ‖ ^ 2 ≤ enN T n (epsL g n) q :=
    sum_le_hasSum s (fun i _ => mul_nonneg ((levels_lattice T n (epsL_nonneg g n)).nonneg i) (sq_nonneg _)) k
  calc ∑ i ∈ s, enK T L g n i * ‖⟪bN T g n i, word T L g A n w⟫_ℂ‖ ^ 2 =
        scaleL L g n * ∑ i ∈ s, levN T n (epsL g n) i * ‖⟪bN T g n i, word T L g A n w⟫_ℂ‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [enK]; ring
    _ ≤ scaleL L g n * enN T n (epsL g n) q := mul_le_mul_of_nonneg_left k1 (NNReal.coe_nonneg _)
    _ = g n ^ 2 / (2 * L) * (((n : ℝ) + 1) * enN T n (epsL g n) q) := by rw [scaleL_eq hL]; ring
    _ ≤ g n ^ 2 / (2 * L) * ((g n)⁻¹ ^ 2 * E) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = E / (2 * L) := by field_simp

/-- **The correlations of the lattices converge at every real time**, to the continuation of the limit. -/
theorem lattice_realTime {p : ℕ → ℕ} {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g A p K) {w w' : List (Letter L)} {Φ : ℂ → ℂ}
    (h : RealTime K w w' Φ) (τ : ℝ) :
    Tendsto (fun k => ⟪word T L g A (p k) w, evoN T L g (p k) (τ * Complex.I) (word T L g A (p k) w')⟫_ℂ) atTop (𝓝 (Φ (τ * Complex.I))) := by
  obtain ⟨E, hE0, hE⟩ := word_energyLe T hL h0 hA w'
  refine realTime_tendsto h (f := fun k ζ => ⟪word T L g A (p k) w, evoN T L g (p k) ζ (word T L g A (p k) w')⟫_ℂ) (R := 1) (C := √(2 * E))
    (fun k => evo_diffContOnCl _ _ _ _) (fun k ζ _ => ?_) (fun k ζ ζ' h1 h2 => ?_) (fun t => ?_) τ
  · exact (norm_inner_le_norm _ _).trans (mul_le_one₀ (norm_word_le T L g A _ w) (norm_nonneg _) ((norm_evoN_le T L g _ ζ _).trans (norm_word_le T L g A _ w')))
  · rw [← inner_sub_right]
    refine ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_word_le T L g A _ w))).trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ((evo_sub_sq_le _ (enK_nonneg T L g (p k)) h1 h2 (hE (p k))).trans (le_of_eq (by ring)))
  · refine (hK w (Letter.evolve t :: w')).congr fun k => ?_
    rw [evoN_real]; rfl

end realtime

/-! ## 2. The constant of an insertion is a phase -/

/-- The phase of the subtracted mean. -/
def phs (n v : ℕ) (h : Test L) : ℝ := vacMean T g n (A n v) 0 * ∑ i, wgt L n h i

variable (g A) in
theorem word_one (n v : ℕ) (h : Test L) : word T L g A n [Letter.weyl v h] =
    Complex.exp ((phs T (g := g) (A := A) n v h : ℂ) * Complex.I) • exv T L g n (centre T g A n v) h := by
  refine Lp.ext ?_
  filter_upwards [phaseOp_ae (smear L A n v h) (vN T g n), phaseOp_ae (sm L n (centre T g A n v) h) (vN T g n),
    Lp.coeFn_smul (Complex.exp ((phs T (g := g) (A := A) n v h : ℂ) * Complex.I)) (exv T L g n (centre T g A n v) h)] with z a b c
  have a' : word T L g A n [Letter.weyl v h] z = Complex.exp ((smear L A n v h z : ℂ) * Complex.I) * vN T g n z := a
  have b' : exv T L g n (centre T g A n v) h z = Complex.exp ((sm L n (centre T g A n v) h z : ℂ) * Complex.I) * vN T g n z := b
  have e : smear L A n v h z = phs T (g := g) (A := A) n v h + sm L n (centre T g A n v) h z := by
    rw [phs, sm_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    show ∑ i, wgt L n h i * (A n v).1 (z i) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = _ + wgt L n h i * ((A n v).1 (z i) + -vacMean T g n (A n v) 0)
    ring
  rw [a', c, Pi.smul_apply, b', smul_eq_mul, e, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem phs_neg (n v : ℕ) (h : Test L) : phs T (g := g) (A := A) n v (-h) = -phs T (g := g) (A := A) n v h := by
  have e : ∀ i, wgt L n (-h) i = -wgt L n h i := fun i => by
    rw [wgt, wgt, show (-h).1 (i * (L / (n + 1))) = -h.1 (i * (L / (n + 1))) from rfl]; ring
  rw [phs, phs]
  simp only [e, Finset.sum_neg_distrib]
  ring

/-- Two exponentials with their phases. -/
theorem word_pair (n v u : ℕ) (h k : Test L) (U : HN (n + 1) →L[ℂ] HN (n + 1)) :
    ⟪word T L g A n [Letter.weyl v (-h)], U (word T L g A n [Letter.weyl u k])⟫_ℂ =
      Complex.exp (((phs T (g := g) (A := A) n v h + phs T (g := g) (A := A) n u k : ℝ) : ℂ) * Complex.I) *
        ⟪exv T L g n (centre T g A n v) (-h), U (exv T L g n (centre T g A n u) k)⟫_ℂ := by
  rw [word_one, word_one, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, phs_neg, ← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem norm_word_com (n v : ℕ) (h k : Test L) (τ : ℝ) :
    ‖⟪word T L g A n [Letter.weyl v (-h)], evoN T L g n (((-τ : ℝ) : ℂ) * Complex.I) (word T L g A n [Letter.weyl v k])⟫_ℂ -
      ⟪word T L g A n [Letter.weyl v (-k)], evoN T L g n ((τ : ℂ) * Complex.I) (word T L g A n [Letter.weyl v h])⟫_ℂ‖ =
      ‖comN T L g n (centre T g A n v) h k τ‖ := by
  rw [word_pair, word_pair, add_comm (phs T (g := g) (A := A) n v k), ← mul_sub, norm_mul, norm_phase, one_mul, comN, Complex.ofReal_neg]

/-! ## 3. Along lattices with couplings between two positive numbers -/

section along

variable (hL : 0 < L) (h0 : ∀ n, 0 < g n) (hA : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v)) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) {c G : ℝ} (hc : 0 < c)
  (hcp : ∀ k, c ≤ g (p k)) (hG : ∀ k, g (p k) ≤ G) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g A p K)

include h0 hA hc hcp in
/-- The slope and the fourth moment of the centred insertions along the lattices. -/
theorem exists_moment (v : ℕ) : ∃ C M : ℝ, (∀ k, Slope C (centre T g A (p k) v)) ∧
    ∀ k, ∀ i : Fin (p k + 1), ∫ z, (centre T g A (p k) v).1 (z i) ^ 4 * ‖vN T g (p k) z‖ ^ 2 ∂muN (p k + 1) ≤ M := by
  obtain ⟨C, hC⟩ := hA v
  have h1 : ∀ k, Slope (|C| / c) (centre T g A (p k) v) := fun k => slope_centre T g A ((hC (p k)).of_le ((div_le_div_of_nonneg_right (le_abs_self C) (h0 _).le).trans
    (div_le_div_of_nonneg_left (abs_nonneg C) hc (hcp k))))
  exact ⟨|C| / c, fourB T (|C| / c) c, h1, fun k i => fourth_moment T hc (hcp k) (h1 k) (fun i => centred_centre T g A (p k) v i) i⟩

include hL h0 hA hK in
/-- The commutator of two exponentials on the lattices tends to `0` where it is `0` in the limit. -/
theorem com_tendsto {v : ℕ} {h k : Test L} {τ : ℝ} (H : VacCommute K v v h k τ) :
    Tendsto (fun m => ‖comN T L g (p m) (centre T g A (p m) v) h k τ‖) atTop (𝓝 0) := by
  obtain ⟨Φ, Ψ, a, b, e⟩ := H
  have t1 := lattice_realTime T hL h0 hA hK a (-τ)
  have t2 := lattice_realTime T hL h0 hA hK b τ
  have t3 := (t1.sub t2).norm
  rw [e, sub_self, norm_zero] at t3
  exact t3.congr fun m => norm_word_com T (p m) v h k τ

theorem Apart.smul {h k : Test L} {d : ℝ} (H : Apart h k d) (ε : ℝ) : Apart (ε • h) (ε • k) d := fun x y hx hy =>
  H x y (fun h0 => hx (by show ε * h.1 x = 0; rw [h0, mul_zero])) fun h0 => hy (by show ε * k.1 y = 0; rw [h0, mul_zero])

include hL h0 hA hc hcp hK in
/-- **Distant fields commute in the vacuum in the limit, to first order in each.** -/
theorem im_tendsto (H1 : ∀ (v : ℕ) (h k : Test L) (τ : ℝ), Apart h k |τ| → VacCommute K v v h k τ) (v : ℕ) {h k : Test L} {τ : ℝ} (hhk : Apart h k |τ|) :
    Tendsto (fun m => (⟪fld T L g (p m) (centre T g A (p m) v) h, evoN T L g (p m) (-(τ : ℂ) * Complex.I) (fld T L g (p m) (centre T g A (p m) v) k)⟫_ℂ).im) atTop (𝓝 0) := by
  obtain ⟨C, M, hC, hM⟩ := exists_moment T h0 hA hc hcp v
  obtain ⟨B, hB0, hB⟩ := test_bound hL h
  obtain ⟨B', hB0', hB'⟩ := test_bound hL k
  set a : ℝ := (B + B') * L with ha
  have ha0 : 0 ≤ a := by positivity
  have l1h : ∀ n, l1 L n h ≤ a := fun n => (l1_le hL hB).trans (by rw [ha]; nlinarith)
  have l1k : ∀ n, l1 L n k ≤ a := fun n => (l1_le hL hB').trans (by rw [ha]; nlinarith)
  set Q : ℝ := 8 * (a ^ 3 * (√(1 + M) * √M) + a ^ 4 * √M ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set ε : ℝ := min 1 (η / (Q + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε * (Q + 1) ≤ η := by
    have := min_le_right (1 : ℝ) (η / (Q + 1))
    rwa [← hε, le_div_iff₀ (by positivity)] at this
  have hcom := com_tendsto T hL h0 hA hK (H1 v (ε • h) (ε • k) τ (Apart.smul hhk ε))
  filter_upwards [hcom.eventually (gt_mem_nhds (show 0 < ε ^ 2 * η by positivity))] with m hm
  have key := comm_expand T L g (p m) (centre T g A (p m) v) (hM m) h k τ hε0.le hε1 (l1h _) (l1k _)
  rw [← hQ] at key
  rw [dist_zero_right, Real.norm_eq_abs]
  have h2 : ε ^ 3 * Q ≤ ε ^ 2 * η := by
    calc ε ^ 3 * Q = ε ^ 2 * (ε * Q) := by ring
      _ ≤ ε ^ 2 * η := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h3 : 2 * ε ^ 2 * |(⟪fld T L g (p m) (centre T g A (p m) v) h, evoN T L g (p m) (-(τ : ℂ) * Complex.I) (fld T L g (p m) (centre T g A (p m) v) k)⟫_ℂ).im| < 2 * ε ^ 2 * η := by linarith
  exact lt_of_mul_lt_mul_left h3 (by positivity)

/-- Bounded continuous functions that tend to `0` at every time have time averages that tend to `0`. -/
theorem integral_tendsto_zero {F : ℕ → ℝ → ℝ} {w b : ℝ} (hw : 0 < w) (hc : ∀ m, Continuous (F m)) (hb : ∀ m τ, |F m τ| ≤ b)
    (hl : ∀ τ ∈ Ioc (0 : ℝ) w, Tendsto (fun m => F m τ) atTop (𝓝 0)) : Tendsto (fun m => ∫ τ in (0 : ℝ)..w, F m τ) atTop (𝓝 0) := by
  have key : Tendsto (fun m => ∫ τ in (0 : ℝ)..w, F m τ) atTop (𝓝 (∫ _τ in (0 : ℝ)..w, (0 : ℝ))) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop) (F := F) (f := fun _ => 0) (fun _ => b)
      (Eventually.of_forall fun m => (hc m).aestronglyMeasurable) (Eventually.of_forall fun m => Eventually.of_forall fun τ _ => by rw [Real.norm_eq_abs]; exact hb m τ)
      intervalIntegrable_const (Eventually.of_forall fun τ hτ => hl τ (by rwa [uIoc_of_le hw.le] at hτ))
  simpa using key

include hL h0 hA hc hcp hG hK in
/-- The same for the integral over the time in which light does not cross the gap between the supports. -/
theorem int_tendsto (H1 : ∀ (v : ℕ) (h k : Test L) (τ : ℝ), Apart h k |τ| → VacCommute K v v h k τ) (v : ℕ) (h k : Test L) (w : ℝ) (hw : 0 < w) (hhk : Apart h k w) :
    Tendsto (fun m => ∫ τ in (0 : ℝ)..w, (⟪fld T L g (p m) (centre T g A (p m) v) h, evoN T L g (p m) (-(τ : ℂ) * Complex.I)
      (fld T L g (p m) (centre T g A (p m) v) k)⟫_ℂ).im) atTop (𝓝 0) := by
  obtain ⟨C, M, hC, hM⟩ := exists_moment T h0 hA hc hcp v
  obtain ⟨B, hB0, hB⟩ := test_bound hL h
  obtain ⟨B', hB0', hB'⟩ := test_bound hL k
  refine integral_tendsto_zero (b := (B * L * √(1 + M)) * (B' * L * √(1 + M))) hw (fun m => continuous_im_fld hL (hC m) (hM m) (h0 _).le (hG m) h k) (fun m τ => ?_) fun τ hτ => ?_
  · refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul ?_ ((norm_evoN_le T L g _ _ _).trans ?_) (norm_nonneg _) (by positivity)))
    · exact (norm_fld_le (hM m) h).trans (mul_le_mul_of_nonneg_right (l1_le hL hB) (Real.sqrt_nonneg _))
    · exact (norm_fld_le (hM m) k).trans (mul_le_mul_of_nonneg_right (l1_le hL hB') (Real.sqrt_nonneg _))
  · refine im_tendsto T hL h0 hA hc hcp hK H1 v fun x y hx hy => ?_
    rw [abs_of_pos hτ.1]
    exact hτ.2.trans_lt (hhk x y hx hy)

include hL h0 hA hp hc hcp hG hK in
/-- **The field on the vacuum tends to `0`**: it is at rest, and the vacuum is the only state at rest. -/
theorem fld_tendsto (H1 : ∀ (v : ℕ) (h k : Test L) (τ : ℝ), Apart h k |τ| → VacCommute K v v h k τ) (H2 : Clustering K) (v : ℕ) (h : Test L) :
    Tendsto (fun m => ‖fld T L g (p m) (centre T g A (p m) v) h‖) atTop (𝓝 0) := by
  obtain ⟨C, M, hC, hM⟩ := exists_moment T h0 hA hc hcp v
  obtain ⟨B, hB0, hB⟩ := test_bound hL h
  set D₀ : ℝ := (B * L) ^ 2 * √M with hD₀
  set N : ℝ := B * L * √(1 + M) with hN
  have hD0 : 0 ≤ D₀ := by positivity
  have hN0 : 0 ≤ N := by positivity
  set Q : ℝ := 8 * D₀ ^ 2 + 4 * N * D₀ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the squares
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ‖fld T L g (p m) (centre T g A (p m) v) h‖ ^ 2 ≤ η := fun η hη => by
    set ε : ℝ := min 1 (η / (3 * (Q + 1))) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε * Q ≤ η / 3 := by
      have h1 := min_le_right (1 : ℝ) (η / (3 * (Q + 1)))
      rw [← hε, le_div_iff₀ (by positivity)] at h1
      nlinarith
    set w : List (Letter L) := [Letter.weyl v (ε • h)] with hw
    have hη2 : 0 < ε ^ 2 * η / 6 := by positivity
    obtain ⟨t, ht⟩ := ((Metric.tendsto_nhds.1 (H2 w w)) _ hη2).exists
    rw [dist_eq_norm] at ht
    have hlim := (hK w (Letter.evolve t :: w)).sub ((hK w []).mul (hK [] w))
    have hrest := rest_limit T hL g hp hC hM (fun k => (h0 _).le) hG h (int_tendsto T hL h0 hA hc hcp hG hK H1 v) t.2 (show 0 < η / 3 by positivity)
    filter_upwards [(Metric.tendsto_nhds.1 hlim) _ hη2, hrest] with m hm hr
    rw [dist_eq_norm] at hm
    -- the correlations are those of the centred exponential
    set f := centre T g A (p m) v with hf
    set x := exv T L g (p m) f (ε • h) with hx
    set θ : ℂ := Complex.exp ((phs T (g := g) (A := A) (p m) v (ε • h) : ℂ) * Complex.I) with hθ
    have nθ : conj θ * θ = 1 := by rw [Complex.conj_mul', hθ, norm_phase]; simp
    have ew : word T L g A (p m) w = θ • x := word_one T g A (p m) v (ε • h)
    have e1 : latK T L g A (p m) w (Letter.evolve t :: w) = ⟪x, evoN T L g (p m) ((t : ℝ) : ℂ) x⟫_ℂ := by
      rw [evoN_real]
      show ⟪word T L g A (p m) w, heat T (p m + 1) _ _ t (word T L g A (p m) w)⟫_ℂ = _
      rw [ew, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, nθ, one_mul]
    have e2 : latK T L g A (p m) w [] * latK T L g A (p m) [] w = ⟪x, vN T g (p m)⟫_ℂ * ⟪vN T g (p m), x⟫_ℂ := by
      show ⟪word T L g A (p m) w, vN T g (p m)⟫_ℂ * ⟪vN T g (p m), word T L g A (p m) w⟫_ℂ = _
      rw [ew, inner_smul_left, inner_smul_right]
      linear_combination (⟪x, vN T g (p m)⟫_ℂ * ⟪vN T g (p m), x⟫_ℂ) * nθ
    have hdiff : ‖⟪x, evoN T L g (p m) ((t : ℝ) : ℂ) x⟫_ℂ - ⟪x, vN T g (p m)⟫_ℂ * ⟪vN T g (p m), x⟫_ℂ‖ ≤ ε ^ 2 * η / 3 := by
      rw [← e1, ← e2]
      have := norm_add_le (latK T L g A (p m) w (Letter.evolve t :: w) - latK T L g A (p m) w [] * latK T L g A (p m) [] w -
        (K w (Letter.evolve t :: w) - K w [] * K [] w)) (K w (Letter.evolve t :: w) - K w [] * K [] w)
      rw [sub_add_cancel] at this
      linarith
    have hl := l1_le hL (n := p m) hB
    have hl0 := l1_nonneg L (p m) h
    have hexp : ‖x - vN T g (p m) - ((ε : ℂ) * Complex.I) • fld T L g (p m) f h‖ ≤ 2 * ε ^ 2 * D₀ :=
      (expand_le (hM m) h ε).trans (by have := pow_le_pow_left₀ hl0 hl 2; rw [hD₀]; gcongr)
    have nf : ‖fld T L g (p m) f h‖ ≤ N := (norm_fld_le (hM m) h).trans (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))
    have k := cluster_abstract (V := evoN T L g (p m) ((t : ℝ) : ℂ)) (norm_evoN_le T L g (p m) _) (fun x y => by rw [evoN_adjoint, Complex.conj_ofReal])
      (evoN_vac T L g (p m) (by simp)) (norm_vac _ _ _) (inner_vac_fld T L g (p m) f (fun i => centred_centre T g A (p m) v i) h) hε0.le nf hexp
    have k2 : 2 * (2 * ε ^ 2 * D₀) ^ 2 + 2 * ε * N * (2 * ε ^ 2 * D₀) ≤ ε ^ 2 * (η / 3) := by
      have e4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      calc 2 * (2 * ε ^ 2 * D₀) ^ 2 + 2 * ε * N * (2 * ε ^ 2 * D₀) = ε ^ 4 * (8 * D₀ ^ 2) + ε ^ 3 * (4 * N * D₀) := by ring
        _ ≤ ε ^ 3 * (8 * D₀ ^ 2) + ε ^ 3 * (4 * N * D₀) := by gcongr
        _ = ε ^ 2 * (ε * Q) := by rw [hQ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε2 (by positivity)
    have k3 : ε ^ 2 * (⟪fld T L g (p m) f h, evoN T L g (p m) ((t : ℝ) : ℂ) (fld T L g (p m) f h)⟫_ℂ).re ≤ ε ^ 2 * (2 * η / 3) := by linarith
    have k4 := le_of_mul_le_mul_left k3 (by positivity : 0 < ε ^ 2)
    have hr' : ‖fld T L g (p m) f h‖ ^ 2 - (⟪fld T L g (p m) f h, evoN T L g (p m) ((t : ℝ) : ℂ) (fld T L g (p m) f h)⟫_ℂ).re ≤ η / 3 := hr
    linarith
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  filter_upwards [key (η ^ 2 / 4) (by positivity)] with m hm
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have : ‖fld T L g (p m) (centre T g A (p m) v) h‖ ≤ η / 2 := le_of_sq_le_sq (hm.trans (le_of_eq (by ring))) (by positivity)
  linarith

/-- Two vectors near the vacuum have an inner product near `1`, at every time. -/
theorem near_one {n : ℕ} {x y : HN (n + 1)} (hy : ‖y‖ ≤ 1) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖⟪x, evoN T L g n ζ y⟫_ℂ - 1‖ ≤ ‖x - vN T g n‖ + ‖y - vN T g n‖ := by
  have oo : ⟪vN T g n, vN T g n⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_vac]; simp
  have e : ⟪x, evoN T L g n ζ y⟫_ℂ - 1 = ⟪x - vN T g n, evoN T L g n ζ y⟫_ℂ + ⟪vN T g n, evoN T L g n ζ (y - vN T g n)⟫_ℂ := by
    rw [map_sub, evoN_vac T L g n hζ, inner_sub_left, inner_sub_right, oo]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ((norm_evoN_le T L g n ζ y).trans hy))
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_vac, one_mul]
    exact norm_evoN_le T L g n ζ _

include hL h0 hA hp hc hcp hG hK in
/-- **No limit along lattices with couplings in `[c, G]`, `c > 0`, and slopes at most `C/g` has both `SpeedOne` and `Clustering`.** -/
theorem refused_along (H1 : SpeedOne K) (H2 : Clustering K) : False := by
  obtain ⟨v, u, h, k, τ, -, Φ, Ψ, a, b, hne⟩ := H1.2 (1 / 2) (by norm_num) (by norm_num)
  have hz : ∀ (v : ℕ) (h : Test L), Tendsto (fun m => ‖exv T L g (p m) (centre T g A (p m) v) h - vN T g (p m)‖) atTop (𝓝 0) := fun v h =>
    squeeze_zero (fun _ => norm_nonneg _) (fun m => exv_sub_le T L g (p m) _ h) (fld_tendsto T hL h0 hA hp hc hcp hG hK (fun v h k τ => H1.1 v v h k τ) H2 v h)
  have t1 := lattice_realTime T hL h0 hA hK a (-τ)
  have t2 := lattice_realTime T hL h0 hA hK b τ
  refine hne (sub_eq_zero.1 (tendsto_nhds_unique (t1.sub t2) (squeeze_zero_norm (fun m => ?_)
    (by simpa using ((hz v (-h)).add (hz u k)).add ((hz u (-k)).add (hz v h))))))
  have nx : ∀ (v : ℕ) (h : Test L), ‖exv T L g (p m) (centre T g A (p m) v) h‖ ≤ 1 := fun v h => (norm_phaseOp_le _ _).trans (norm_vac _ _ _).le
  rw [word_pair, word_pair, add_comm (phs T (g := g) (A := A) (p m) u k), ← mul_sub, norm_mul, norm_phase, one_mul]
  have n1 := near_one T (L := L) (g := g) (x := exv T L g (p m) (centre T g A (p m) v) (-h)) (nx u k) (ζ := ((-τ : ℝ) : ℂ) * Complex.I) (by simp)
  have n2 := near_one T (L := L) (g := g) (x := exv T L g (p m) (centre T g A (p m) u) (-k)) (nx v h) (ζ := (τ : ℂ) * Complex.I) (by simp)
  have e := norm_sub_le (⟪exv T L g (p m) (centre T g A (p m) v) (-h), evoN T L g (p m) (((-τ : ℝ) : ℂ) * Complex.I) (exv T L g (p m) (centre T g A (p m) u) k)⟫_ℂ - 1)
    (⟪exv T L g (p m) (centre T g A (p m) u) (-k), evoN T L g (p m) ((τ : ℂ) * Complex.I) (exv T L g (p m) (centre T g A (p m) v) h)⟫_ℂ - 1)
  rw [sub_sub_sub_cancel_right] at e
  exact e.trans (add_le_add n1 n2)

end along

/-! ## 4. `ContinuumCore` -/

/-- **With slopes at most `C/g_n` the couplings of `ContinuumCore` tend to `0`.** -/
theorem coreAt_tendsto_zero (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope (C / g n) (A n v)) (H : CoreAt T L g A) : Tendsto g atTop (𝓝 0) := by
  obtain ⟨G, hG⟩ := coupling_bounded_of_coreAt T H hL
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans (H.1 n), fun c hc => ?_⟩
  by_contra hcon
  have hf : ∃ᶠ n in atTop, c ≤ g n := (not_eventually.1 hcon).mono fun n hn => not_lt.1 hn
  obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hf
  obtain ⟨q, hq, K, hK⟩ := exists_subseq_converges hL H.2.1 H.2.2.1 φ
  obtain ⟨h1, -, h3⟩ := H.2.2.2 (φ ∘ q) K (hφ.comp hq) hK
  exact refused_along T hL H.1 hA (hφ.comp hq).tendsto_atTop hc (fun k => hφc (q k)) (fun k => hG _) hK h1 h3

/-- **Insertions of slope bounded in the number of points never satisfy the clauses of `ContinuumCore`**, at any couplings. -/
theorem not_coreAt_of_slope (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) : ¬ CoreAt T L g A := fun H => by
  obtain ⟨c, G, hc, h⟩ := pinned_of_slope T hL hA H
  have h1 := coreAt_tendsto_zero T hL (normalised_of_slope H.1 (fun n => (h n).2) hA) H
  exact absurd (ge_of_tendsto' h1 fun n => (h n).1) (not_le.2 hc)

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.lattice_realTime
#print axioms RH.GravityLaw.CircleTime.im_tendsto
#print axioms RH.GravityLaw.CircleTime.fld_tendsto
#print axioms RH.GravityLaw.CircleTime.refused_along
#print axioms RH.GravityLaw.CircleTime.coreAt_tendsto_zero
#print axioms RH.GravityLaw.CircleTime.not_coreAt_of_slope
