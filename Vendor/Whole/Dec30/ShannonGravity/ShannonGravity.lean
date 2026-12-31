import Vendor.Dec13.PhaseIndependence
import Vendor.Whole.Dec25.RootIILimit.GibbsLattice
import Vendor.Whole.Dec25.RootIILimit.PlanckCardy
import Vendor.Whole.Dec30.MeasurementFrobenius.GoldenBell

/-!
# Shannon's entropy for gravity: the golden bit, the quantised lattice and a quarter of the area

Tom, 2026-12-30: "we've proved the golden quibit and we have entropy can't we just prove shannan enropty for gravity".

`shannon p = Σ −p log p` for a law on finitely many states (`Law`), in nats.

* **`shannon_le`**, **`shannon_eq_iff`**: it is at most the logarithm of the number of states, with equality only for the uniform law. **`exists_law_iff`**: the values on `W` states are exactly
  `[0, log W]`.
* **The golden qubit is one bit.** `half_ground`: one half of any state of zero matching energy (`RH.MeasurementFrobenius.gH`) is `½ · 1`. **`golden_bits`**: `N` independent golden pairs, one
  half of each measured in any frame, have entropy exactly `N log 2`. `golden_no_horizon`: the golden eigenvalues `1/φ`, `−φ` of `T₂` have `λ² < 4 · 2`, so their own hole has no horizon.
* **The quantised lattice.** `flipEntropy` (`GibbsLattice.lean`) is the Shannon entropy of the measured level. **`lattice_carries_iff`**: a state of the lattice in its first `W` levels with
  entropy `S` exists exactly when `0 ≤ S ≤ log W`.
* **The area.** **`area_is_shannon`**: `A/4` of the hole of `λ² > 4q` is the limit of `c = 12J` times the Shannon entropies of the numbers of quanta at the hole's two temperatures, per `2π`
  of length (`hole_entropy` with `mode_thermal`).
* **`area_ne_log`** (from Schanuel, `OAISchanuel`): for algebraic `λ`, `q` the number `exp(A/4)` is transcendental, so `A/4 ≠ log W` for every whole `W`.
  **`gravity_carries_area_iff`**: the lattice has a state in its first `W` levels with entropy `A/4` exactly when `A/4 < log W`, and its law is never the uniform one.
  **`qubits_carry_area_iff`**: the same for `N` golden qubits, `A/4 < N log 2`. **`photon_two`**: the photon's hole at `2` has `A/4 = 3π/2` and needs exactly seven.

**Triviality check.** `shannon_le` is Gibbs' inequality for the uniform law, and it was in the tree before this file as OpenAI's `OAI.NumberTheory.HeckeWeil.T.Gibbs.Prob.entropy_le`
(`Ports/OpenaiErh/OAI/NumberTheory/HeckeWeil/T/Volume/Gibbs.lean`), and for observations under the uniform law as `Information.info_le_log_card`; the equality case is proved here. `lattice_carries_iff` holds for any operator with discrete spectrum: it uses of the lattice only that every finite law on its
levels is a state. The `N` golden pairs are independent by definition. `area_ne_log` needs only the case `e^{πβ}` of Gelfond and Schneider's theorem; it is taken here from the named `OAISchanuel`.

**Not here.** The number of a hole's states: nothing derives `A/4` from states of gravity. The hole enters through `area`, `charge = 12J` and the temperatures, which are definitions
(`FabricEntropy.lean`, `KerrCFT.lean`), and `N` is not computed from the hole. That a horizon is made of golden pairs is not claimed. Item C5 of `LIVE_PROOF.md` stays open; `area_ne_log` says it cannot hold
on these holes as an exact count of equally likely states.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ShannonGravity

open Filter Topology Matrix RH.FabricEntropy RH.KerrCFT RH.PhaseIndependence RH.MeasurementFrobenius
open RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.RootIILimit.Planck

/-! ## 1. Shannon's entropy of a finite law -/

section finite

variable {ι : Type*} [Fintype ι]

/-- Shannon's entropy, in nats. -/
def shannon (p : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

/-- A law on finitely many states. -/
structure Law (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

theorem Law.le_one {p : ι → ℝ} (hp : Law p) (i : ι) : p i ≤ 1 :=
  hp.sum ▸ Finset.single_le_sum (fun j _ => hp.nonneg j) (Finset.mem_univ i)

theorem shannon_nonneg {p : ι → ℝ} (hp : Law p) : 0 ≤ shannon p :=
  Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hp.nonneg i) (hp.le_one i)

variable [Nonempty ι]

theorem card_pos' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

theorem sum_gap {p : ι → ℝ} (hp : Law p) : ∑ i, ((1 / (Fintype.card ι : ℝ) - p i) - (Real.negMulLog (p i) + p i * Real.log (1 / (Fintype.card ι : ℝ)))) =
    Real.log (Fintype.card ι) - shannon p := by
  have hc := (card_pos' (ι := ι)).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div_cancel hc, one_div, Real.log_inv, shannon]
  ring

/-- **Shannon's bound**: the entropy is at most the logarithm of the number of states. -/
theorem shannon_le {p : ι → ℝ} (hp : Law p) : shannon p ≤ Real.log (Fintype.card ι) := by
  have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sub_nonneg.2 (Gibbs.term_le (hp.nonneg i) (one_div_pos.2 (card_pos' (ι := ι))))
  rw [sum_gap hp] at h
  linarith

/-- **Equality only for equally likely states.** -/
theorem shannon_eq_iff {p : ι → ℝ} (hp : Law p) : shannon p = Real.log (Fintype.card ι) ↔ ∀ i, p i = 1 / (Fintype.card ι : ℝ) := by
  have hg := one_div_pos.2 (card_pos' (ι := ι))
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    have h1 := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) => sub_nonneg.2 (Gibbs.term_le (hp.nonneg i) hg))
      ⟨i, Finset.mem_univ i, sub_pos.2 (Gibbs.term_lt (hp.nonneg i) hg hi)⟩
    rw [sum_gap hp, h, sub_self] at h1
    exact lt_irrefl _ h1
  · intro h
    have hc := (card_pos' (ι := ι)).ne'
    simp only [shannon, h, Real.negMulLog, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, Real.log_inv]
    field_simp

/-- **The entropies of laws on `W` states are exactly the numbers from `0` to `log W`.** -/
theorem exists_law_iff {S : ℝ} : (∃ p : ι → ℝ, Law p ∧ shannon p = S) ↔ 0 ≤ S ∧ S ≤ Real.log (Fintype.card ι) := by
  classical
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨shannon_nonneg hp, shannon_le hp⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨a⟩ := ‹Nonempty ι›
    have hc := card_pos' (ι := ι)
    let f : ℝ → ι → ℝ := fun t i => (1 - t) * (if i = a then 1 else 0) + t * (1 / (Fintype.card ι : ℝ))
    have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, Law (f t) := fun t ht => by
      refine ⟨fun i => ?_, ?_⟩
      · have h2 : (0 : ℝ) ≤ if i = a then 1 else 0 := by split_ifs <;> norm_num
        exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) h2) (mul_nonneg ht.1 (one_div_pos.2 hc).le)
      · simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
        ring
    have hcont : ContinuousOn (fun t => shannon (f t)) (Set.Icc 0 1) := by
      refine Continuous.continuousOn (continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp ?_)
      fun_prop
    have e0 : shannon (f 0) = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases h : i = a <;> simp [f, h]
    have e1 : shannon (f 1) = Real.log (Fintype.card ι) := (shannon_eq_iff (hf 1 ⟨zero_le_one, le_rfl⟩)).2 fun i => by simp [f]
    obtain ⟨t, ht, h2⟩ := intermediate_value_Icc zero_le_one hcont (show S ∈ Set.Icc (shannon (f 0)) (shannon (f 1)) by rw [e0, e1]; exact ⟨h0, h1⟩)
    exact ⟨f t, hf t ht, h2⟩

end finite

/-! ## 2. The golden qubit is one bit -/

/-- The state of the first of two golden qubits, for a vector `v` of the pair, over its norm. -/
def half (v : Fin 2 × Fin 2 → ℚ) : Matrix (Fin 2) (Fin 2) ℚ := (∑ p, v p ^ 2)⁻¹ • Matrix.of fun i k => ∑ j, v (i, j) * v (k, j)

/-- **One half of a state of zero matching energy is `½ · 1`.** -/
theorem half_ground {v : Fin 2 × Fin 2 → ℚ} (hv : gH *ᵥ v = 0) (h0 : v ≠ 0) : half v = (1 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have h := H_ker v hv
  set c := v (0, 0) with hc
  have hc0 : c ≠ 0 := fun h1 => h0 (by rw [h, h1, zero_smul])
  rw [h]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [half, omega, Fintype.sum_prod_type] <;> field_simp

/-- The law of the outcomes when one qubit in the state `ρ` is measured in the frame of the rows of `O`. -/
def outcome (O : Matrix (Fin 2) (Fin 2) ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℚ) (i : Fin 2) : ℝ := (O * ρ.map (Rat.cast : ℚ → ℝ) * Oᵀ) i i

theorem outcome_ground {v : Fin 2 × Fin 2 → ℚ} (hv : gH *ᵥ v = 0) (h0 : v ≠ 0) {O : Matrix (Fin 2) (Fin 2) ℝ} (hO : O * Oᵀ = 1) (i : Fin 2) :
    outcome O (half v) i = 1 / 2 := by
  have e : (half v).map (Rat.cast : ℚ → ℝ) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [half_ground hv h0]
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [outcome, e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hO]
  simp

/-- The law of the outcomes on `N` independent golden pairs, one half of each measured in a frame of its own. -/
def cutLaw {N : ℕ} (v : Fin N → Fin 2 × Fin 2 → ℚ) (O : Fin N → Matrix (Fin 2) (Fin 2) ℝ) (r : Fin N → Fin 2) : ℝ := ∏ k, outcome (O k) (half (v k)) (r k)

theorem card_bits (N : ℕ) : (Fintype.card (Fin N → Fin 2) : ℝ) = 2 ^ N := by simp

/-- **`N` golden pairs are `N` bits**: whatever the frames, the entropy of the outcomes is `N log 2`, the most that `N` qubits can have. -/
theorem golden_bits {N : ℕ} {v : Fin N → Fin 2 × Fin 2 → ℚ} (hv : ∀ k, gH *ᵥ v k = 0) (h0 : ∀ k, v k ≠ 0) {O : Fin N → Matrix (Fin 2) (Fin 2) ℝ}
    (hO : ∀ k, O k * (O k)ᵀ = 1) : Law (cutLaw v O) ∧ shannon (cutLaw v O) = N * Real.log 2 := by
  have e : ∀ r, cutLaw v O r = 1 / (Fintype.card (Fin N → Fin 2) : ℝ) := fun r => by
    rw [cutLaw, Finset.prod_congr rfl fun k _ => outcome_ground (hv k) (h0 k) (hO k) (r k), card_bits]
    simp
  have hc := card_pos' (ι := Fin N → Fin 2)
  have hl : Law (cutLaw v O) := ⟨fun r => by rw [e]; exact (one_div_pos.2 hc).le, by
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hc.ne']⟩
  exact ⟨hl, by rw [(shannon_eq_iff hl).2 e, card_bits, Real.log_pow]⟩

/-- **The golden qubit's own hole has no horizon**: both eigenvalues of `T₂` on it have `λ² < 4 · 2`. -/
theorem golden_no_horizon : (Real.goldenRatio⁻¹) ^ 2 < 4 * 2 ∧ (-Real.goldenRatio) ^ 2 < 4 * 2 := by
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  have h3 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have h4 : 0 < Real.goldenRatio⁻¹ := inv_pos.2 Real.goldenRatio_pos
  constructor <;> nlinarith

/-! ## 3. The quantised lattice -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {W : ℕ}

/-- For a state in the first `W` levels the entropy of the flips is Shannon's entropy of its `W` probabilities. -/
theorem flipEntropy_eq_shannon {x : HN (n + 1)} (h : ∀ k, W ≤ k → levW T n hε x k = 0) : flipEntropy T n hε x = shannon fun k : Fin W => levW T n hε x k := by
  rw [flipEntropy, Gibbs.ent, tsum_eq_sum (s := Finset.range W) fun k hk => by rw [h k (by simpa using hk), Real.negMulLog_zero], shannon,
    Finset.sum_range fun k => Real.negMulLog (levW T n hε x k)]

theorem law_levW {x : HN (n + 1)} (hx : ‖x‖ = 1) (h : ∀ k, W ≤ k → levW T n hε x k = 0) : Law fun k : Fin W => levW T n hε x k := by
  refine ⟨fun k => levW_nonneg T n hε x k, ?_⟩
  have h1 := (hasSum_levW T n hε hx).tsum_eq
  rwa [tsum_eq_sum (s := Finset.range W) fun k hk => h k (by simpa using hk), Finset.sum_range fun k => levW T n hε x k] at h1

/-- **Every law on the first `W` levels is that of a state of the lattice**, in the form domain. -/
theorem exists_state {p : Fin W → ℝ} (hp : Law p) : ∃ q : QN (n + 1), ‖embN (n + 1) q‖ = 1 ∧ (∀ k : Fin W, levW T n hε (embN (n + 1) q) k = p k) ∧
    ∀ k, W ≤ k → levW T n hε (embN (n + 1) q) k = 0 := by
  let w : ℕ → ℝ := fun k => if h : k < W then p ⟨k, h⟩ else 0
  have hw : ∀ k, 0 ≤ w k := fun k => by
    by_cases h : k < W
    · simp only [w, dif_pos h]; exact hp.nonneg _
    · simp only [w, dif_neg h]; exact le_rfl
  have hw0 : ∀ k, W ≤ k → w k = 0 := fun k hk => dif_neg (not_lt.2 hk)
  have hsq : ∀ k, ‖((√(w k) : ℝ) : ℂ)‖ ^ 2 = w k := fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw k)]
  obtain ⟨q, hq⟩ := exists_of_coeff (eigSpec T n hε) (one_le_formM (n + 1) hε) (c := fun k => ((√(w k) : ℝ) : ℂ))
    (summable_of_ne_finset_zero (s := Finset.range W) fun k hk => by rw [hsq, hw0 k (by simpa using hk), mul_zero])
  have h1 : ∀ k, levW T n hε (embN (n + 1) q) k = w k := fun k => by rw [← hsq k]; exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hq k)
  have h2 : HasSum w 1 := by
    have h : HasSum w (∑ k ∈ Finset.range W, w k) := hasSum_sum_of_ne_finset_zero fun k hk => hw0 k (by simpa using hk)
    rwa [Finset.sum_range, show ∑ k : Fin W, w k = 1 from (Finset.sum_congr rfl fun k _ => dif_pos k.2).trans hp.sum] at h
  refine ⟨q, ?_, fun k => (h1 k).trans (dif_pos k.2), fun k hk => (h1 k).trans (hw0 k hk)⟩
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((hasSum_norm_sq T n hε (embN (n + 1) q)).unique (h2.congr_fun h1))

/-- **The entropies of the quantised lattice in its first `W` levels are exactly the numbers from `0` to `log W`.** -/
theorem lattice_carries_iff (hW : 0 < W) {S : ℝ} : (∃ q : QN (n + 1), ‖embN (n + 1) q‖ = 1 ∧ (∀ k, W ≤ k → levW T n hε (embN (n + 1) q) k = 0) ∧
    flipEntropy T n hε (embN (n + 1) q) = S) ↔ 0 ≤ S ∧ S ≤ Real.log W := by
  have : Nonempty (Fin W) := ⟨⟨0, hW⟩⟩
  have key := exists_law_iff (ι := Fin W) (S := S)
  rw [Fintype.card_fin] at key
  rw [← key]
  constructor
  · rintro ⟨q, h1, h2, h3⟩
    exact ⟨_, law_levW T n hε h1 h2, by rw [← flipEntropy_eq_shannon T n hε h2, h3]⟩
  · rintro ⟨p, hp, h3⟩
    obtain ⟨q, h1, h2, h4⟩ := exists_state T n hε hp
    exact ⟨q, h1, h4, by rw [flipEntropy_eq_shannon T n hε h4, funext h2, h3]⟩

end lattice

/-! ## 4. A quarter of the area as Shannon's entropy of the numbers of quanta -/

/-- Shannon's entropy of the number of quanta in a mode of frequency `ω` at the temperature `τ`. -/
def modeShannon (ω τ : ℝ) : ℝ := ∑' k, Real.negMulLog (weight ω (1 / τ) k)

theorem modeShannon_eq {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) : modeShannon ω τ = entF (ω / τ) := by
  rw [modeShannon, (mode_thermal hω (one_div_pos.2 hτ)).2.2.2.tsum_eq, mul_one_div]
  rfl

theorem contW_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < contW L 0 k := by
  have := Real.pi_pos
  unfold contW
  positivity

/-- **A quarter of the area is a Shannon entropy**: with real horizons apart, `A/4` is the limit, as the circle grows, of `c = 12J` times the entropy per `2π` of length of the numbers of quanta, one
direction of motion at `T_L` and the other at `T_R`. -/
theorem area_is_shannon {q lam : ℝ} (hq : 0 < q) (hlam : 0 < lam) (h : 4 * q < lam ^ 2) :
    Tendsto (fun L => charge (lam / 4) (√q / 2) * (2 * Real.pi / L * (∑' k, modeShannon (contW L 0 k) (tL (lam / 4) (√q / 2)) + ∑' k, modeShannon (contW L 0 k) (tR (lam / 4) (√q / 2)))))
      atTop (𝓝 (area (lam / 4) (√q / 2) / 4)) := by
  obtain ⟨-, h2, h3⟩ := hole_entropy hq hlam h.le
  have hl := (hole_temps hq hlam).1
  have hr : 0 < tR (lam / 4) (√q / 2) := by
    have hs : 0 < √q := Real.sqrt_pos.2 hq
    have hd : 0 < √(lam ^ 2 - 4 * q) := Real.sqrt_pos.2 (by linarith)
    refine pos_of_mul_pos_right (a := 2 * Real.pi) ?_ (by have := Real.pi_pos; positivity)
    rw [twoPi_tR_hole hq lam]; positivity
  rw [← h3]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [contMover, tsum_congr fun k => (modeShannon_eq (contW_pos hL k) hl).symm, tsum_congr fun k => (modeShannon_eq (contW_pos hL k) hr).symm]

/-! ## 5. The area is never the logarithm of a whole number -/

/-- **`e^{πβ}` is transcendental for real algebraic `β ≠ 0`** (Gelfond and Schneider; here from Schanuel). -/
theorem transcendental_exp_pi_mul (hS : OAISchanuel) {β : ℝ} (hβ : IsAlgebraic ℚ β) (h0 : β ≠ 0) : Transcendental ℚ (Real.exp (Real.pi * β)) := by
  intro halg
  have hp := Real.pi_pos.ne'
  have hβc : IsAlgebraic ℚ (β : ℂ) := by
    by_contra h
    exact (transcendental_ofReal_iff_vendored β).1 h hβ
  have hEc : IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * β)) := by
    have : IsAlgebraic ℚ ((Real.exp (Real.pi * β) : ℝ) : ℂ) := by
      by_contra h
      exact (transcendental_ofReal_iff_vendored _).1 h halg
    simpa using this
  have hlin : LinearIndependent ℚ ![(Real.pi : ℂ) * Complex.I, (Real.pi : ℂ) * β] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    simp [Rat.smul_def] at hre him
    exact ⟨by simpa [hp] using him, by simpa [hp, h0] using hre⟩
  have hind : AlgebraicIndependent ℚ ![(Real.pi : ℂ) * Complex.I, (Real.pi : ℂ) * β] := by
    refine algebraicIndependent_of_le_trdeg_vendored _ _ (fun j => IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨j, rfl⟩)) ?_ (hS 2 _ hlin)
    rintro t (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl (Algebra.subset_adjoin ⟨j, rfl⟩)
    · right
      fin_cases j
      · simpa [Complex.exp_pi_mul_I] using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)
      · simpa using hEc
  have hI : IsAlgebraic ℚ (-Complex.I) := (mem_algebraicClosure_iff.1 I_mem_qbar).neg
  have hc : IsAlgebraic ℚ (-Complex.I * (β : ℂ)) := hI.mul hβc
  have h2 := algebraicIndependent_rat_mul_vendored hind ![⟨-Complex.I * β, mem_algebraicClosure_iff.2 hc⟩, 1] (by
    intro i
    fin_cases i
    · intro h
      have := congrArg Subtype.val h
      simp [h0] at this
    · simp)
  have h3 := h2.injective (a₁ := (0 : Fin 2)) (a₂ := 1) (by
    simp
    ring_nf
    simp)
  exact absurd h3 (by decide)

theorem isAlgebraic_sqrt {x : ℝ} (hx : IsAlgebraic ℚ x) (h0 : 0 ≤ x) : IsAlgebraic ℚ (√x) :=
  IsAlgebraic.of_pow two_pos (by rwa [Real.sq_sqrt h0])

theorem isAlgebraic_ofNat (m : ℕ) : IsAlgebraic ℚ (m : ℝ) := by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (m : ℚ)

section hole

variable {q lam : ℝ} (hq : 0 < q) (hlam : 0 < lam) (h : 4 * q ≤ lam ^ 2)
include hq hlam h

theorem area_quarter_pos : 0 < area (lam / 4) (√q / 2) / 4 := by
  rw [outer_entropy_hole hq h]
  have h1 : 0 < frobA q lam := by unfold frobA; positivity
  have := Real.pi_pos
  positivity

variable (hS : OAISchanuel) (hqa : IsAlgebraic ℚ q) (hla : IsAlgebraic ℚ lam)
include hS hqa hla

/-- **`exp(A/4)` is transcendental** on the hole of an algebraic `λ` at an algebraic `q`. -/
theorem transcendental_exp_area : Transcendental ℚ (Real.exp (area (lam / 4) (√q / 2) / 4)) := by
  have h4 : IsAlgebraic ℚ ((4 : ℕ) : ℝ) := isAlgebraic_ofNat 4
  have h2 : IsAlgebraic ℚ ((2 : ℕ) : ℝ) := isAlgebraic_ofNat 2
  have hd : IsAlgebraic ℚ (√(lam ^ 2 - 4 * q)) := isAlgebraic_sqrt ((hla.pow 2).sub (by simpa using h4.mul hqa)) (by linarith)
  have hA : IsAlgebraic ℚ (frobA q lam) := by
    unfold frobA
    rw [div_eq_mul_inv]
    exact (hla.add hd).mul (by simpa using h2.inv)
  have hb : IsAlgebraic ℚ (lam * frobA q lam * (4 : ℝ)⁻¹) := (hla.mul hA).mul (by simpa using h4.inv)
  have h1 : 0 < frobA q lam := by unfold frobA; positivity
  have e : area (lam / 4) (√q / 2) / 4 = Real.pi * (lam * frobA q lam * (4 : ℝ)⁻¹) := by rw [outer_entropy_hole hq h]; ring
  rw [e]
  exact transcendental_exp_pi_mul hS hb (by positivity)

/-- **A quarter of the area is not the logarithm of a whole number**: no number of equally likely states has it as its entropy. -/
theorem area_ne_log (W : ℕ) : area (lam / 4) (√q / 2) / 4 ≠ Real.log W := by
  intro h1
  have hpos := area_quarter_pos hq hlam h
  have hW : (0 : ℝ) < W := by
    rcases Nat.eq_zero_or_pos W with h0 | h0
    · rw [h1, h0] at hpos; simp at hpos
    · exact_mod_cast h0
  have h2 := transcendental_exp_area hq hlam h hS hqa hla
  rw [h1, Real.exp_log hW] at h2
  exact h2 (isAlgebraic_ofNat W)

/-- **The quantised lattice and the hole's area**: it has a state in its first `W` levels with the entropy `A/4` exactly when `A/4 < log W`; the bound is never attained. -/
theorem gravity_carries_area_iff {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {W : ℕ} (hW : 0 < W) :
    (∃ s : QN (n + 1), ‖embN (n + 1) s‖ = 1 ∧ (∀ k, W ≤ k → levW T n hε (embN (n + 1) s) k = 0) ∧
      flipEntropy T n hε (embN (n + 1) s) = area (lam / 4) (√q / 2) / 4) ↔ area (lam / 4) (√q / 2) / 4 < Real.log W := by
  rw [lattice_carries_iff T n hε hW]
  exact ⟨fun h1 => lt_of_le_of_ne h1.2 (area_ne_log hq hlam h hS hqa hla W), fun h1 => ⟨(area_quarter_pos hq hlam h).le, h1.le⟩⟩

/-- **Golden qubits and the hole's area**: `N` qubits have a law with the entropy `A/4` exactly when `A/4 < N log 2`; so `N` golden pairs (`golden_bits`) always have more. -/
theorem qubits_carry_area_iff (N : ℕ) : (∃ p : (Fin N → Fin 2) → ℝ, Law p ∧ shannon p = area (lam / 4) (√q / 2) / 4) ↔
    area (lam / 4) (√q / 2) / 4 < N * Real.log 2 := by
  have e : Real.log ((2 ^ N : ℕ) : ℝ) = N * Real.log 2 := by push_cast; rw [Real.log_pow]
  rw [exists_law_iff, card_bits, Real.log_pow]
  exact ⟨fun h1 => lt_of_le_of_ne h1.2 (e ▸ area_ne_log hq hlam h hS hqa hla (2 ^ N)), fun h1 => ⟨(area_quarter_pos hq hlam h).le, h1.le⟩⟩

end hole

/-- **The photon's hole at the prime `2`** has `A/4 = 3π/2`, and qubits can carry it exactly from seven on (no hypothesis). -/
theorem photon_two : area ((2 + 1) / 4) (√2 / 2) / 4 = 3 * Real.pi / 2 ∧
    ∀ N : ℕ, (∃ p : (Fin N → Fin 2) → ℝ, Law p ∧ shannon p = area ((2 + 1) / 4) (√2 / 2) / 4) ↔ 7 ≤ N := by
  have e : area ((2 + 1) / 4) (√2 / 2) / 4 = 3 * Real.pi / 2 := by
    rw [← (cardy_eq_area (q := 2) (lam := 2 + 1) two_pos (by norm_num)).1, photon_entropy one_le_two]
    ring
  refine ⟨e, fun N => ?_⟩
  rw [e, exists_law_iff, card_bits, Real.log_pow]
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  constructor
  · rintro ⟨-, h5⟩
    by_contra hN
    have h6 : (N : ℝ) ≤ 6 := by exact_mod_cast (by omega : N ≤ 6)
    nlinarith
  · intro hN
    have h6 : (7 : ℝ) ≤ N := by exact_mod_cast hN
    exact ⟨by positivity, by nlinarith⟩

end RH.ShannonGravity
