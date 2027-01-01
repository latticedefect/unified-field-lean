import Vendor.Whole.Jan01.LightVortex.Wave
import Vendor.Whole.Dec30.OpenEnd.LeakRate

/-!
# The leak law for any number of exits, the electron that does not leak off its ring, and the old chain's three leptons

Tom, 2027-01-01: "the electron is a harmonic on the lattice, a defective and leaky particle", "now join the leak rate to the three leptons".

His derivation chain (`docs/DERIVATION_CHAIN_CLEAN.md`, the tau mass and the master formula) has each charged lepton as a cavity of `B` cells of which `k` are exits, with the depth `n = (B² − B − k)/B = B − 1 − k/B` in golden steps above the electron: the muon is a cell and its twelve neighbours, all exits, `B = 13`, `k = 12`; the tau has 18 cells and one exit; the electron is the base, with no cavity.

**What the tree had**, used by name: what a wave of an opened network loses is `½ − Re s = −½ log_q(1 − f)`, `f` its share at the one opened cell (`RH.OpenEnd.LeakRate.leak_rate`). The electron's wave and its step at 197 (`RH.ThesisDirac.electron_line`, `eStep`).

**1. Many exits.** **`leak_many`**: the same law with any set of exits, `f` the share of the wave at all of them together. **`cavity_leak`**: for a wave that is equally strong at all `B` cells of a cavity with `k` exits the share is `k/B`, and the rate is `½ log_q (B/(B − k))`.

**2. The three leptons.** **`depth_is_rung_less_leak`**: the chain's depth is the whole rung `B − 1` less the share `k/B`. **`mass_from_leak`**: with `λ` the rate of the leak, the depth is `B − 2 + q^{−2λ}`. **`three_leptons`**: the electron leaks nothing, the muon at `½ log_q 13`, the tau at `½ log_q (18/17)`, with the depths `0`, `144/13`, `305/18`.

**3. The electron at 197 does not leak.** **`electron_never_leaks`**: open its network at any of the seven cells off its ring. Then `(−1 + i)/2`, the step by which the electron at rest changes in time on the one operator (`electron_at_rest`), is a resonance of the opened network, and it lies on the critical circle `q|u|² = 1`: its rate is zero.

**Part 2 is a guide and not evidence** (Tom: "that might be numerology", "it's very old", "use it as a guide"). The formula gives `B` by itself: every depth between `B − 2` and `B − 1` has that `B` and no other, so 13 and 18 are read off the masses and predict nothing. What is left to fit is `k`. The measured masses ask for the shares `0.9205` and `0.0552`, and the chain has `12/13 = 0.9231` and `1/18 = 0.0556`; two masses drawn at random are met as well about once in 1,300 times, and that does not count the choice of the formula. Read as exact it is false: the muon comes out 0.125 % too light, which is far outside the error of its measured mass.

**What does not come out.** That a lepton is such a cavity: `B` and `k` are the chain's, and that the wave is equally strong at all its cells is put in. The networks at 263 and 349 were opened at each of their cells (computed): no wave there leaks `12/13`, and the shares near `1/18` are no nearer than chance. The leak here is not the decay that is seen: the muon has the greater share and lives millions of times longer than the tau. Opened at a cell of its own ring the electron's network has no such wave at rest.

**Triviality check.** `leak_many` is `resonance_outside` with a set in the place of a cell. `depth_is_rung_less_leak` is one line, and it is the chain's own line; the content is that `k/B` is the `f` of a proved law.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix RH.OpenEnd RH.OpenEnd.ResonanceLocation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## 1. Many exits -/

/-- The exits of a network. -/
def exits (S : Finset n) : Matrix n n ℂ := diagonal fun i => if i ∈ S then 1 else 0

/-- The share of a wave at the exits. -/
def share (m : n → ℝ) (S : Finset n) (ψ : n → ℂ) : ℝ := (∑ i ∈ S, m i * ‖ψ i‖ ^ 2) / ∑ i, m i * ‖ψ i‖ ^ 2

theorem form_exits (m : n → ℝ) (ψ : n → ℂ) (S : Finset n) : form m ψ (exits S *ᵥ ψ) = ((∑ i ∈ S, m i * ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  unfold form exits
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have a : ∑ i ∈ Finset.univ.filter (· ∉ S), (m i : ℂ) * (starRingEnd ℂ) (ψ i) * ((diagonal fun i => if i ∈ S then (1 : ℂ) else 0) *ᵥ ψ) i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Matrix.mulVec_diagonal, (Finset.mem_filter.1 hi).2]
  rw [a, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mulVec_diagonal, if_pos hi, one_mul, mul_assoc, Complex.conj_mul']

/-- **The leak with any number of exits**: a wave of a real network balanced for positive masses, opened at the cells `S`, that changes by a number `q^{−s}` that is not real, goes at the rate `½ − Re s = −log(1 − f)/(2 log q)`, `f` its share at the exits. -/
theorem leak_many (B : Matrix n n ℂ) (m : n → ℝ) (hm : ∀ i, 0 < m i) (hreal : ∀ i j, (starRingEnd ℂ) (B i j) = B i j) (hsym : ∀ i j, (m i : ℂ) * B i j = m j * B j i)
    (S : Finset n) {q : ℝ} (hq : 1 < q) {s : ℂ} (hu : ((q : ℂ) ^ (-s)).im ≠ 0) {ψ : n → ℂ} (hne : ψ ≠ 0)
    (hψ : ((1 + (q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2) • (1 : Matrix n n ℂ) - (q : ℂ) ^ (-s) • B + ((q : ℂ) ^ (-s) - q * ((q : ℂ) ^ (-s)) ^ 2) • exits S) *ᵥ ψ = 0) :
    0 ≤ share m S ψ ∧ share m S ψ < 1 ∧ 1 / 2 - s.re = -Real.log (1 - share m S ψ) / (2 * Real.log q) := by
  have hq0 : 0 < q := by linarith
  have hn : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  have hpow : q * ‖(q : ℂ) ^ (-s)‖ ^ 2 = q ^ (1 - 2 * s.re) := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, show (1 - 2 * s.re : ℝ) = 1 + (-s.re * ((2 : ℕ) : ℝ)) by push_cast; ring, Real.rpow_add hq0, Real.rpow_one]
  generalize (q : ℂ) ^ (-s) = u at hu hψ hpow
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ i, m i * ‖ψ i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i ∈ S, m i * ‖ψ i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, (β : ℂ) = form m ψ (B *ᵥ ψ) := ⟨_, Complex.conj_eq_iff_re.1 (form_B_real B m hreal hsym ψ)⟩
  have E0 : (1 + (q : ℂ) * u ^ 2) * N - u * β + (u - q * u ^ 2) * M = 0 := by
    have h0 := congrArg (form m ψ) hψ
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, form_add, form_sub, form_smul, form_smul, form_smul, form_exits, form_zero, form_self, ← hβ, ← hN, ← hM] at h0
    exact h0
  have E : ((q * (N - M) : ℝ) : ℂ) * u ^ 2 - ((β - M : ℝ) : ℂ) * u + (N : ℂ) = 0 := by push_cast; linear_combination E0
  have Ec := congrArg (starRingEnd ℂ) E
  simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal, map_zero] at Ec
  have hsub : u - (starRingEnd ℂ) u ≠ 0 := by
    rw [Complex.sub_conj]; exact mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero hu) Complex.I_ne_zero
  have hb : ((β - M : ℝ) : ℂ) = ((q * (N - M) : ℝ) : ℂ) * (u + (starRingEnd ℂ) u) := by
    have k : (u - (starRingEnd ℂ) u) * (((q * (N - M) : ℝ) : ℂ) * (u + (starRingEnd ℂ) u) - ((β - M : ℝ) : ℂ)) = 0 := by linear_combination E - Ec
    have := (mul_eq_zero.1 k).resolve_left hsub
    linear_combination -this
  have key : ((q * (N - M) : ℝ) : ℂ) * (u * (starRingEnd ℂ) u) = (N : ℂ) := by linear_combination (-1 : ℂ) * E + (-u) * hb
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at key
  have key' : q * (N - M) * ‖u‖ ^ 2 = N := by exact_mod_cast key
  have t0 : ∀ j, 0 ≤ m j * ‖ψ j‖ ^ 2 := fun j => mul_nonneg (hm j).le (sq_nonneg _)
  have hNpos : 0 < N := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [hN]; exact Finset.sum_pos' (fun j _ => t0 j) ⟨i, Finset.mem_univ _, mul_pos (hm i) (pow_pos (norm_pos_iff.2 hi) 2)⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun j _ => t0 j
  have hx : 0 < q ^ (1 - 2 * s.re) := Real.rpow_pos_of_pos hq0 _
  have k2 : q ^ (1 - 2 * s.re) * (N - M) = N := by rw [← hpow]; linear_combination key'
  have hNM : 0 < N - M := by
    by_contra hle
    push Not at hle
    nlinarith
  have sh : share m S ψ = M / N := by rw [share, ← hN, ← hM]
  rw [sh]
  refine ⟨div_nonneg hM0 hNpos.le, (div_lt_one hNpos).2 (by linarith), ?_⟩
  have h1f : 1 - M / N = (N - M) / N := by field_simp
  have heq : q ^ (1 - 2 * s.re) = N / (N - M) := by field_simp; linarith
  have hlog : Real.log (q ^ (1 - 2 * s.re)) = (1 - 2 * s.re) * Real.log q := Real.log_rpow hq0 _
  have hlq : 0 < Real.log q := Real.log_pos hq
  rw [h1f, Real.log_div hNM.ne' hNpos.ne', show Real.log (N - M) - Real.log N = -(Real.log N - Real.log (N - M)) by ring, neg_neg, ← Real.log_div hNpos.ne' hNM.ne', ← heq, hlog]
  field_simp

/-- **A wave equally strong at every cell** of a cavity has at `k` of its `B` cells the share `k/B`. -/
theorem cavity_share [Nonempty n] (S : Finset n) {w a : ℝ} (hw : 0 < w) (ha : 0 < a) {ψ : n → ℂ} (h : ∀ i, ‖ψ i‖ = a) : share (fun _ => w) S ψ = S.card / Fintype.card n := by
  have c : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  simp only [share, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The leak of a cavity** with `k` exits among `B` cells, for a wave equally strong at all: `½ log_q (B/(B − k))`. -/
theorem cavity_leak [Nonempty n] (B : Matrix n n ℂ) (hreal : ∀ i j, (starRingEnd ℂ) (B i j) = B i j) (hsym : ∀ i j, B i j = B j i) (S : Finset n) {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hu : ((q : ℂ) ^ (-s)).im ≠ 0) {ψ : n → ℂ} {a : ℝ} (ha : 0 < a) (h : ∀ i, ‖ψ i‖ = a)
    (hψ : ((1 + (q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2) • (1 : Matrix n n ℂ) - (q : ℂ) ^ (-s) • B + ((q : ℂ) ^ (-s) - q * ((q : ℂ) ^ (-s)) ^ 2) • exits S) *ᵥ ψ = 0) :
    1 / 2 - s.re = -Real.log (1 - S.card / Fintype.card n) / (2 * Real.log q) := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have hne : ψ ≠ 0 := fun z => by have := h i; rw [z, Pi.zero_apply, norm_zero] at this; exact ha.ne this
  have := (leak_many B (fun _ => 1) (fun _ => one_pos) hreal (fun i j => by rw [hsym i j]) S hq hu hne hψ).2.2
  have : Nonempty n := ⟨i⟩
  rwa [cavity_share S one_pos ha h] at *

/-! ## 2. The three leptons -/

/-- The chain's depth of a cavity of `B` cells with `k` exits, in golden steps above the electron. -/
def depth (B k : ℝ) : ℝ := (B ^ 2 - B - k) / B

/-- The rate of its leak. -/
def cavityRate (q B k : ℝ) : ℝ := -Real.log (1 - k / B) / (2 * Real.log q)

/-- **The depth is a whole rung less the share that leaks.** -/
theorem depth_is_rung_less_leak {B : ℝ} (hB : B ≠ 0) (k : ℝ) : depth B k = (B - 1) - k / B := by rw [depth]; field_simp

/-- **The mass from the leak**: the depth is `B − 2 + q^{−2λ}`, `λ` the rate of the leak; and in masses the leak takes away the factor `φ^{k/B}`. -/
theorem mass_from_leak {q B k : ℝ} (hq : 1 < q) (hB : 0 < B) (hk : k < B) : depth B k = B - 2 + q ^ (-(2 * cavityRate q B k)) ∧ Real.goldenRatio ^ depth B k = Real.goldenRatio ^ (B - 1) / Real.goldenRatio ^ (k / B) := by
  have hq0 : 0 < q := by linarith
  have hl : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have p : 0 < 1 - k / B := by rw [sub_pos, div_lt_one hB]; exact hk
  refine ⟨?_, by rw [depth_is_rung_less_leak hB.ne', Real.rpow_sub Real.goldenRatio_pos]⟩
  have e : q ^ (-(2 * cavityRate q B k)) = 1 - k / B := by
    rw [Real.rpow_def_of_pos hq0, cavityRate, show Real.log q * -(2 * (-Real.log (1 - k / B) / (2 * Real.log q))) = Real.log (1 - k / B) by field_simp, Real.exp_log p]
  rw [e, depth_is_rung_less_leak hB.ne']; ring

/-- **The three leptons**: the electron is no cavity and leaks nothing; the muon is 13 cells with 12 exits; the tau is 18 cells with one. -/
theorem three_leptons (q : ℝ) : (depth 1 0 = 0 ∧ cavityRate q 1 0 = 0) ∧ (depth 13 12 = 144 / 13 ∧ cavityRate q 13 12 = Real.log 13 / (2 * Real.log q)) ∧ (depth 18 1 = 305 / 18 ∧ cavityRate q 18 1 = Real.log (18 / 17) / (2 * Real.log q)) := by
  refine ⟨⟨by norm_num [depth], by norm_num [cavityRate]⟩, ⟨by norm_num [depth], ?_⟩, by norm_num [depth], ?_⟩
  · rw [cavityRate, show (1 - 12 / 13 : ℝ) = 13⁻¹ by norm_num, Real.log_inv, neg_neg]
  · rw [cavityRate, show (1 - 1 / 18 : ℝ) = (18 / 17)⁻¹ by norm_num, Real.log_inv, neg_neg]

/-! ## 3. The electron at 197 -/

open RH.ThesisDirac RH.FillM8

/-- The electron's network over the complex numbers. -/
def netC : Matrix (Fin 17) (Fin 17) ℂ := Matrix.of fun i j => (c197.B i j : ℂ)

/-- **The electron never leaks off its ring**: open its network at any cell where its wave is zero, and there are seven. Its own step in time is a resonance of the opened network, and it lies on the critical circle, where the rate of the leak is zero. -/
theorem electron_never_leaks : (Finset.univ.filter fun c : Fin 17 => eWave c = 0).card = 7 ∧ ∀ c, eWave c = 0 → Dop netC c 2 eStep = 0 ∧ eStep.im ≠ 0 ∧ 2 * ‖eStep‖ ^ 2 = 1 := by
  refine ⟨by decide +kernel, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · have hv : netC *ᵥ (fun i => (eWave i : ℂ)) = (-2 : ℂ) • fun i => (eWave i : ℂ) := by
      ext i
      have := electron_line i
      simp only [netC, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast this
    have hP : P c *ᵥ (fun i => (eWave i : ℂ)) = 0 := by
      ext i
      rw [P, Matrix.mulVec_diagonal]
      by_cases h : i = c
      · subst h; simp [hc]
      · simp [Pi.single_apply, h]
    have q0 : 1 + 2 * eStep ^ 2 + 2 * eStep = 0 := by rw [eStep]; linear_combination (1 / 2 : ℂ) * Complex.I_sq
    unfold Dop
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun i => (eWave i : ℂ), fun z => ?_, ?_⟩
    · have := congrFun z 5
      have e5 : eWave 5 = -1 := by decide
      simp [e5] at this
    · rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, hP, smul_zero, add_zero, smul_smul, ← sub_smul]
      rw [show 1 + 2 * eStep ^ 2 - eStep * -2 = 0 by linear_combination q0, zero_smul]
  · rw [eStep]; norm_num
  · have := electron_is_between.1
    rw [Complex.normSq_eq_norm_sq] at this
    linarith

end RH.LightVortex

end

#print axioms RH.LightVortex.leak_many
#print axioms RH.LightVortex.cavity_share
#print axioms RH.LightVortex.cavity_leak
#print axioms RH.LightVortex.depth_is_rung_less_leak
#print axioms RH.LightVortex.mass_from_leak
#print axioms RH.LightVortex.three_leptons
#print axioms RH.LightVortex.electron_never_leaks
