import Vendor.Whole.Dec30.OpenEnd.ResonanceEveryLevel

/-!
# The leak rate of every resonance is `−½ log_q(1 − f)`, `f` its mode's weight at the opened cell

Tom, 2026-12-30: "okay andd...", after "okay lets get crazy with it".

Join 539 put every non-real resonance of an opened network at `Re s ≤ ½`, with a null vector `ψ` for which `q|u|²(N − M) = N`,
`N = Σ mᵢ|ψᵢ|²`, `M = m_c|ψ_c|²` (`RH.OpenEnd.ResonanceLocation.resonance_outside`). In the time `log x` a resonance at `s` goes as
`x^{s − ½}` against the line, so `½ − Re s` is its rate of decay. Here that rate is computed exactly.

* **`leak_rate`**: for any real network balanced for positive masses, opened at a cell, every non-real resonance `u = q^{−s}`,
  `q > 1`, has a null vector whose weight at the cell is a fraction `f = M/N ∈ [0, 1)` of its whole weight, and
  `½ − Re s = −log(1 − f) / (2 log q)`.
* **`family_leak_rate`**: the same for every half-step family; **`every_level_leak_rate`**: for the supersingular Hecke family at every
  prime level `p` and every prime `ℓ ≠ p`.

**What it teaches.** The rate at which a mode leaks out of the opened cell is set by one number, the fraction of it that sits at the
cell: `−½ log_q(1 − f)`, which is `f/(2 log q)` to first order, the golden rule of decay, and exact here. A cusp form (`f = 0`) does
not decay; a mode that lives almost entirely at the cell leaks without bound. On the arithmetic side every resonance of the modular
echo and of every number field's echo has the one rate `½ − ¼ = ¼` (`RH.OpenEnd.ArithmeticEcho.modular_resonance`,
`number_field_resonance`): RH says the arithmetic scatterer leaks every mode at the same rate.

**Triviality check.** `resonance_outside`'s equation with `|u| = q^{−Re s}` and a logarithm. Not here: the real resonances; which
fraction `f` belongs to which resonance at a given level (that is the null vector's, computed per network).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.LeakRate

open Matrix Complex RH.OpenEnd ComplexConjugate YangMills RH.OpenEnd.ResonanceLocation RH.OpenEnd.ResonanceEveryLevel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The leak rate of a resonance is `−log(1 − f)/(2 log q)`**, `f` the fraction of its mode's weight at the opened cell. -/
theorem leak_rate (B : Matrix n n ℂ) (m : n → ℝ) (hm : ∀ i, 0 < m i) (hreal : ∀ i j, conj (B i j) = B i j)
    (hsym : ∀ i j, (m i : ℂ) * B i j = m j * B j i) (c : n) {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hu : ((q : ℂ) ^ (-s)).im ≠ 0) (h0 : Dop B c q ((q : ℂ) ^ (-s)) = 0) :
    ∃ ψ : n → ℂ, ψ ≠ 0 ∧ 0 ≤ m c * ‖ψ c‖ ^ 2 / ∑ i, m i * ‖ψ i‖ ^ 2 ∧
      m c * ‖ψ c‖ ^ 2 / ∑ i, m i * ‖ψ i‖ ^ 2 < 1 ∧
      1 / 2 - s.re = -Real.log (1 - m c * ‖ψ c‖ ^ 2 / ∑ i, m i * ‖ψ i‖ ^ 2) / (2 * Real.log q) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨ψ, hne, key, -, -⟩ := resonance_outside B m hm hreal hsym c hq0 hu h0
  refine ⟨ψ, hne, ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ i, m i * ‖ψ i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m c * ‖ψ c‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN, ← hM] at key ⊢
  have hNpos : 0 < N := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [hN]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hm j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hm i) (pow_pos (norm_pos_iff.2 hi) 2)⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (hm c).le (sq_nonneg _)
  have hn : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  have hpow : q * ‖(q : ℂ) ^ (-s)‖ ^ 2 = q ^ (1 - 2 * s.re) := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
      show (1 - 2 * s.re : ℝ) = 1 + (-s.re * ((2 : ℕ) : ℝ)) by push_cast; ring, Real.rpow_add hq0, Real.rpow_one]
  rw [hpow] at key
  have hx : 0 < q ^ (1 - 2 * s.re) := Real.rpow_pos_of_pos hq0 _
  have hNM : 0 < N - M := by
    by_contra hle
    push Not at hle
    nlinarith
  have hf1 : M / N < 1 := (div_lt_one hNpos).2 (by linarith)
  refine ⟨div_nonneg hM0 hNpos.le, hf1, ?_⟩
  have h1f : 1 - M / N = (N - M) / N := by field_simp
  have heq : q ^ (1 - 2 * s.re) = N / (N - M) := by field_simp; linarith
  have hlog : Real.log (q ^ (1 - 2 * s.re)) = (1 - 2 * s.re) * Real.log q := Real.log_rpow hq0 _
  have hlq : 0 < Real.log q := Real.log_pos hq
  rw [h1f, Real.log_div hNM.ne' hNpos.ne', show Real.log (N - M) - Real.log N = -(Real.log N - Real.log (N - M)) by ring,
    neg_neg, ← Real.log_div hNpos.ne' hNM.ne', ← heq, hlog]
  field_simp

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- **Every half-step family**: the leak rate of each non-real resonance is `−log(1 − f)/(2 log q)`. -/
theorem family_leak_rate (hq : 1 < F.q) (c : ι) {s : ℂ} (hu : (((F.q : ℝ) : ℂ) ^ (-s)).im ≠ 0)
    (h0 : Dop (stepC F) c ((F.q : ℝ) : ℂ) (((F.q : ℝ) : ℂ) ^ (-s)) = 0) :
    ∃ ψ : ι → ℂ, ψ ≠ 0 ∧ 0 ≤ F.mass c * ‖ψ c‖ ^ 2 / ∑ i, F.mass i * ‖ψ i‖ ^ 2 ∧
      F.mass c * ‖ψ c‖ ^ 2 / ∑ i, F.mass i * ‖ψ i‖ ^ 2 < 1 ∧
      1 / 2 - s.re = -Real.log (1 - F.mass c * ‖ψ c‖ ^ 2 / ∑ i, F.mass i * ‖ψ i‖ ^ 2) / (2 * Real.log F.q) :=
  leak_rate (stepC F) F.mass F.mass_pos (stepC_real F) (stepC_balance F) c (by exact_mod_cast hq) hu h0

end Family

/-- **At every prime level**: every non-real resonance of the supersingular Hecke network opened at a cell leaks at
`−log(1 − f)/(2 log ℓ)`, `f` its mode's weight at the cell. -/
theorem every_level_leak_rate (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p)
    [NeZero (ℓ : ℕ)]
    (hαc : (ModularCurve.heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (ModularCurve.heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      ∀ (c : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))) {s : ℂ},
        ((((ℓ : ℕ) : ℝ) : ℂ) ^ (-s)).im ≠ 0 → Dop (stepC F) c (((ℓ : ℕ) : ℝ) : ℂ) ((((ℓ : ℕ) : ℝ) : ℂ) ^ (-s)) = 0 →
          ∃ ψ : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ, ψ ≠ 0 ∧
            0 ≤ F.mass c * ‖ψ c‖ ^ 2 / ∑ i, F.mass i * ‖ψ i‖ ^ 2 ∧
            F.mass c * ‖ψ c‖ ^ 2 / ∑ i, F.mass i * ‖ψ i‖ ^ 2 < 1 ∧
            1 / 2 - s.re = -Real.log (1 - F.mass c * ‖ψ c‖ ^ 2 / ∑ i, F.mass i * ‖ψ i‖ ^ 2) / (2 * Real.log ((ℓ : ℕ) : ℝ)) := by
  obtain ⟨F, hq, hc, -, -⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have h1 : 1 < F.q := by rw [hq]; exact ℓ.prop.one_lt
  have hq' : ((F.q : ℝ) : ℂ) = (((ℓ : ℕ) : ℝ) : ℂ) := by rw [hq]
  have hqr : (F.q : ℝ) = ((ℓ : ℕ) : ℝ) := by rw [hq]
  refine ⟨F, hq, hc, fun c s hu h0 => ?_⟩
  have h := family_leak_rate F h1 c (by rw [hq']; exact hu) (by rw [hq']; exact h0)
  rw [hqr] at h
  exact h

end RH.OpenEnd.LeakRate
