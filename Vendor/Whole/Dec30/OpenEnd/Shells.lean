import Vendor.Whole.Dec30.OpenEnd.EveryLevel
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits

/-!
# The chain's shell corrections `φ/Z_Aᵏ`: the shell phases are the golden step's closed rounds, and all the shells together are
# minus the log of one closed determinant

**Status: speculative and exploratory** as far as `α` and `g − 2` go (Tom, 2026-12-29, on all the `α` work). The theorems are
mathematics; no value of `α` is derived, and the chain's precision claims are not tested here.

Tom, 2026-12-30: "put the shell corrections φ/Z_A^k into lean".

**What the chain says** (`docs/DERIVATION_CHAIN_CLEAN.md`). §6.3 and §8.8.4: shell `k` contributes `c_k/Z_Aᵏ`, `Z_A = 12`, and
"loop order `n` ↔ shell `n`": `−(9/8)φ/Z_A²`, `+(9/8)φ/Z_A⁵`, `+φ²/Z_A⁷`, `+(φ − 7/6)/Z_A⁸`, `+(11/12)/Z_A⁹` (§17.3.5, the
"shell correction operators" `C_k`, and the loop table, lines 3417–3421). §17.3.5 also states where they come from: "phase at
shell `k`: `θ_k = kπ/5`; correction `C_k ∝ cos(kπ/5)`", with `φ = 2cos(π/5) = e^{iπ/5} + e^{−iπ/5}`, and the Laplacian
`L = D − A + Σ C_k` is real symmetric.

**What the tree had**, used by name: `Z_A = 12` (`RH.AlphaDigits.ZA`, the final thesis's framework integer, with
`Z_A² = N_{B₆} = 144`, `RH.AlphaDigits.ZA_sq`); Ihara's weights and the exponent ladder (`RH.BrandtLoops.ihPow`, `ihPow_cos`,
`RH.ExponentEveryLevel.dk`, `RH.OpenEnd.EveryLevel.ihPow_eq_dk`); the transfer's determinant (`RH.OpenEnd.det_one_sub_transfer`);
the cusp modes at every level (`RH.OpenEnd.EveryLevel.rounds_trapped`, `RH.FltInputs.ramanujan_every_level`).

**1. The coefficients.** `coeff`, `corr`: the chain's numbers as stated; `corr_eq`: shell `k` is `c_k uᵏ` with `u = 1/Z_A`, the
weight of a closed round of length `k` in the loop series below.

**2. The phase.** `gold_two_cos`, `gold_euler`: `φ = 2cos(π/5) = e^{iπ/5} + e^{−iπ/5}`. **`phase_rounds`**: the chain's shell phase
`2cos(kπ/5)` is the closed round `k` of the golden step (`λ = φ`, `q = 1`): Ihara's weight `ihPow 1 φ k`, the exponent ladder's
rung `dk φ 1 k`. `phase_values`: `2, φ, φ − 1, 1 − φ, −φ, −2, −φ, 1 − φ, φ − 1, φ, 2` (period 10).
**`off_phase`**: the chain's coefficients do not follow its own phase law: no constant `K` has `c₂ = K · 2cos(2π/5)` and
`c₅ = K · 2cos(5π/5)` (the phase at shell 5 is `−2`, the coefficient `+(9/8)φ`).

**3. All the shells at once.** **`rounds_log`**: for a mode `λ = 2√q cos θ` and `|√q u| < 1`,
`Σ_m ihPow q λ m · uᵐ/m = −log(1 − λu + qu²)`: the sum over all closed rounds, each of length `m` weighted by `uᵐ/m`, is minus
the log of the mode's Ihara factor. **`shells_golden`**: with the chain's own phase law and `u = 1/Z_A`,
`Σ_k 2cos(kπ/5)/k · 12^{−k} = −log((145 − 12φ)/144)`, and `(145 − 12φ)/144 = det(1 − T/12)` for the golden step's transfer.
**`cusp_loops`**, **`every_level_loops`**: at every prime level, for every cusp mode of the supersingular Hecke step, the sum
over all shells is `−log(1 − λu + ℓu²)`, for `|u| < 1/√ℓ`.

**4. The operator.** `laplacian_symm`: `D − A + Σ C_k` is symmetric when `A` is and the corrections are diagonal and real (the
chain's Hermiticity, which holds for any such matrix).

**What it teaches.** The chain reads Feynman's loop expansion as shells weighted by `1/Z_Aᵏ`. In Lean that is the generating
function of closed rounds at `u = 1/Z_A`, and its sum over all orders is the logarithm of one determinant, the same `det(1 − uT)`
that gives Wilson's loops, the Kazakov–Migdal vacuum and the echo (`Rounds.lean`, `Echo.lean`). The phase the chain names,
`cos(kπ/5)`, is exactly the golden step's closed rounds. Its listed coefficients are not that phase: they are a separate choice.

**Triviality check.** `phase_rounds` is `ihPow_cos` at `q = 1`; `rounds_log` is the series of `−log(1 − z)` at `z = √q u e^{iθ}`,
real parts taken; `laplacian_symm` is a transpose. What is not here: the chain's `α⁻¹` with shells (the chain gives no complete
formula; its checker `intake/raw/thesis_other/scripts/verify_dc_particle_formulas.py` says so), the `g − 2` and muon numbers,
and the step from a `144 × 144` symmetric matrix to the zeros of `ζ`, which does not follow (the tree's reading,
`drh_challenge/DERIVATION_READING.md` row 16).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.Shells

open Real Matrix

/-! ## 1. The coefficients -/

theorem za : ((RH.AlphaDigits.ZA : ℤ) : ℝ) = 12 := by norm_num [RH.AlphaDigits.ZA]

/-- The chain's shell coefficients (§17.3.5, the loop table of §8.8.4). -/
def coeff : ℕ → ℝ
  | 2 => -(9 / 8) * goldenRatio
  | 5 => (9 / 8) * goldenRatio
  | 7 => goldenRatio ^ 2
  | 8 => goldenRatio - 7 / 6
  | 9 => 11 / 12
  | _ => 0

/-- The shell correction `c_k/Z_Aᵏ`. -/
def corr (k : ℕ) : ℝ := coeff k / ((RH.AlphaDigits.ZA : ℤ) : ℝ) ^ k

/-- **Shell `k` is `c_k uᵏ` with `u = 1/Z_A`.** -/
theorem corr_eq (k : ℕ) : corr k = coeff k * (1 / 12 : ℝ) ^ k := by
  rw [corr, za, one_div, inv_pow, div_eq_mul_inv]

/-! ## 2. The phase -/

/-- `φ = 2cos(π/5)`. -/
theorem gold_two_cos : goldenRatio = 2 * Real.cos (π / 5) := by
  rw [cos_pi_div_five, goldenRatio]
  ring

/-- `φ = e^{iπ/5} + e^{−iπ/5}`. -/
theorem gold_euler : (goldenRatio : ℂ) = Complex.exp ((π / 5 : ℝ) * Complex.I) + Complex.exp (-((π / 5 : ℝ) : ℂ) * Complex.I) := by
  rw [gold_two_cos, ← Complex.two_cos]
  push_cast
  rfl

/-- **The shell phase is the golden step's closed round**: `2cos(kπ/5) = ihPow 1 φ k = dk φ 1 k`. -/
theorem phase_rounds (k : ℕ) :
    RH.BrandtLoops.ihPow 1 goldenRatio k = 2 * Real.cos (k * (π / 5)) ∧
      RH.BrandtLoops.ihPow 1 goldenRatio k = RH.ExponentEveryLevel.dk goldenRatio 1 k := by
  have h := RH.BrandtLoops.ihPow_cos 1 (π / 5) zero_le_one k
  simp only [Real.sqrt_one, mul_one, one_pow] at h
  rw [← gold_two_cos] at h
  exact ⟨h, RH.OpenEnd.EveryLevel.ihPow_eq_dk 1 goldenRatio k⟩

/-- **The shell phases**: `2cos(kπ/5)` at `k = 2, 3, 4, 5, 6, 7, 8, 9, 10` is `φ − 1, 1 − φ, −φ, −2, −φ, 1 − φ, φ − 1, φ, 2`. -/
theorem phase_values :
    RH.BrandtLoops.ihPow 1 goldenRatio 2 = goldenRatio - 1 ∧ RH.BrandtLoops.ihPow 1 goldenRatio 3 = 1 - goldenRatio ∧
      RH.BrandtLoops.ihPow 1 goldenRatio 4 = -goldenRatio ∧ RH.BrandtLoops.ihPow 1 goldenRatio 5 = -2 ∧
      RH.BrandtLoops.ihPow 1 goldenRatio 6 = -goldenRatio ∧ RH.BrandtLoops.ihPow 1 goldenRatio 7 = 1 - goldenRatio ∧
      RH.BrandtLoops.ihPow 1 goldenRatio 8 = goldenRatio - 1 ∧ RH.BrandtLoops.ihPow 1 goldenRatio 9 = goldenRatio ∧
      RH.BrandtLoops.ihPow 1 goldenRatio 10 = 2 := by
  have g := Real.goldenRatio_sq
  have h0 : RH.BrandtLoops.ihPow 1 goldenRatio 0 = 2 := rfl
  have h1 : RH.BrandtLoops.ihPow 1 goldenRatio 1 = goldenRatio := rfl
  have h2 : RH.BrandtLoops.ihPow 1 goldenRatio 2 = goldenRatio - 1 := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 1 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 0 = _
    rw [h1, h0]; linear_combination g
  have h3 : RH.BrandtLoops.ihPow 1 goldenRatio 3 = 1 - goldenRatio := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 2 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 1 = _
    rw [h2, h1]; linear_combination g
  have h4 : RH.BrandtLoops.ihPow 1 goldenRatio 4 = -goldenRatio := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 3 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 2 = _
    rw [h3, h2]; linear_combination (-1 : ℝ) * g
  have h5 : RH.BrandtLoops.ihPow 1 goldenRatio 5 = -2 := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 4 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 3 = _
    rw [h4, h3]; linear_combination (-1 : ℝ) * g
  have h6 : RH.BrandtLoops.ihPow 1 goldenRatio 6 = -goldenRatio := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 5 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 4 = _
    rw [h5, h4]; ring
  have h7 : RH.BrandtLoops.ihPow 1 goldenRatio 7 = 1 - goldenRatio := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 6 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 5 = _
    rw [h6, h5]; linear_combination (-1 : ℝ) * g
  have h8 : RH.BrandtLoops.ihPow 1 goldenRatio 8 = goldenRatio - 1 := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 7 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 6 = _
    rw [h7, h6]; linear_combination (-1 : ℝ) * g
  have h9 : RH.BrandtLoops.ihPow 1 goldenRatio 9 = goldenRatio := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 8 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 7 = _
    rw [h8, h7]; linear_combination g
  have h10 : RH.BrandtLoops.ihPow 1 goldenRatio 10 = 2 := by
    show goldenRatio * RH.BrandtLoops.ihPow 1 goldenRatio 9 - 1 * RH.BrandtLoops.ihPow 1 goldenRatio 8 = _
    rw [h9, h8]; linear_combination g
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **The chain's coefficients do not follow its own phase law**: no `K` has `c₂ = K · 2cos(2π/5)` and `c₅ = K · 2cos(5π/5)`. -/
theorem off_phase :
    ¬∃ K : ℝ, coeff 2 = K * RH.BrandtLoops.ihPow 1 goldenRatio 2 ∧ coeff 5 = K * RH.BrandtLoops.ihPow 1 goldenRatio 5 := by
  rintro ⟨K, h2, h5⟩
  obtain ⟨p2, -, -, p5, -⟩ := phase_values
  rw [p2] at h2
  rw [p5] at h5
  change -(9 / 8) * goldenRatio = K * (goldenRatio - 1) at h2
  change (9 / 8) * goldenRatio = K * (-2) at h5
  have hK : K = -(9 / 16) * goldenRatio := by linarith
  rw [hK] at h2
  have h : goldenRatio = 1 / 2 := by linear_combination (-8 / 9 : ℝ) * h2 + (1 / 2 : ℝ) * Real.goldenRatio_sq
  linarith [Real.one_lt_goldenRatio]

/-! ## 3. All the shells at once -/

/-- **The sum over all closed rounds is minus the log of the Ihara factor**: for `λ = 2√q cos θ` and `|√q u| < 1`,
`Σ_m ihPow q λ m · uᵐ/m = −log(1 − λu + qu²)`. -/
theorem rounds_log {q u θ : ℝ} (hq : 0 ≤ q) (hu : |√q * u| < 1) :
    HasSum (fun m : ℕ => RH.BrandtLoops.ihPow q (2 * √q * Real.cos θ) m / m * u ^ m)
      (-Real.log (1 - 2 * √q * Real.cos θ * u + q * u ^ 2)) := by
  set r := √q * u with hr
  set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I) with hzdef
  have hzn : ‖z‖ = |r| := by
    rw [hzdef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hz : ‖z‖ < 1 := by rw [hzn]; exact hu
  have h := (Complex.hasSum_taylorSeries_neg_log hz).mapL Complex.reCLM
  have hterm : ∀ m : ℕ, Complex.reCLM (z ^ m / m) = r ^ m * Real.cos (m * θ) / m := by
    intro m
    rw [Complex.reCLM_apply, Complex.div_natCast_re, hzdef, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
    congr 2
    rw [show (m : ℂ) * (θ * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hsq : ‖1 - z‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
    have e : 1 - z = ((1 - r * Real.cos θ : ℝ) : ℂ) + ((-(r * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
      rw [hzdef, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hval : Complex.reCLM (-Complex.log (1 - z)) = -(1 / 2) * Real.log (1 - 2 * r * Real.cos θ + r ^ 2) := by
    rw [Complex.reCLM_apply, Complex.neg_re, Complex.log_re, ← hsq, Real.log_pow]
    push_cast
    ring
  simp only [hterm, hval] at h
  have h2 := h.mul_left 2
  have hr2 : 1 - 2 * r * Real.cos θ + r ^ 2 = 1 - 2 * √q * Real.cos θ * u + q * u ^ 2 := by
    rw [hr, mul_pow, Real.sq_sqrt hq]
    ring
  rw [hr2] at h2
  have hf : (fun m : ℕ => RH.BrandtLoops.ihPow q (2 * √q * Real.cos θ) m / m * u ^ m) =
      fun i : ℕ => 2 * (r ^ i * Real.cos (i * θ) / i) := by
    funext m
    rw [RH.BrandtLoops.ihPow_cos q θ hq m, hr, mul_pow]
    ring
  have hv : -Real.log (1 - 2 * √q * Real.cos θ * u + q * u ^ 2) =
      2 * (-(1 / 2) * Real.log (1 - 2 * √q * Real.cos θ * u + q * u ^ 2)) := by ring
  rw [hf, hv]
  exact h2

/-- The golden step on one cell: `λ = φ`. -/
def goldStep : Matrix Unit Unit ℝ := Matrix.of fun _ _ => goldenRatio

/-- **All the chain's shells at once, with its own phase law**: `Σ_k 2cos(kπ/5)/k · 12^{−k} = −log((145 − 12φ)/144)`, and
`(145 − 12φ)/144 = det(1 − T/12)` for the transfer of the golden step `λ = φ`, `q = 1`. -/
theorem shells_golden :
    HasSum (fun k : ℕ => 2 * Real.cos (k * (π / 5)) / k * (1 / 12 : ℝ) ^ k) (-Real.log ((145 - 12 * goldenRatio) / 144)) ∧
      (1 - (1 / 12 : ℝ) • transfer (1 : ℝ) goldStep).det = (145 - 12 * goldenRatio) / 144 := by
  constructor
  · have h := rounds_log (q := 1) (u := 1 / 12) (θ := π / 5) zero_le_one (by rw [Real.sqrt_one]; norm_num)
    convert h using 1
    · funext k
      rw [show (2 * √(1 : ℝ) * Real.cos (π / 5)) = goldenRatio by rw [Real.sqrt_one, mul_one, gold_two_cos],
        (phase_rounds k).1]
    · rw [Real.sqrt_one, mul_one, ← gold_two_cos]
      congr 2
      ring
  · have h1 : ((1 + 1 * (1 / 12 : ℝ) ^ 2) • (1 : Matrix Unit Unit ℝ) - (1 / 12 : ℝ) • goldStep).det =
        (145 - 12 * goldenRatio) / 144 := by
      rw [det_unique]
      simp [goldStep]
      ring
    convert (det_one_sub_transfer (1 : ℝ) (1 / 12) goldStep).trans h1 using 3
    congr
    exact Subsingleton.elim _ _

/-- **Every cusp mode's shells, summed**: for a Ramanujan family, a mode on a vector of mass zero with eigenvalue `λ` has
`Σ_m ihPow q λ m · uᵐ/m = −log(1 − λu + qu²)` for `|√q u| < 1`. -/
theorem cusp_loops {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : 0 < F.q)
    {v : ι → ℝ} {lam : ℝ} (hv : v ≠ 0) (hperp : ∑ i, F.mass i * v i = 0)
    (hev : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) {u : ℝ} (hu : |√(F.q : ℝ) * u| < 1) :
    HasSum (fun m : ℕ => RH.BrandtLoops.ihPow F.q lam m / m * u ^ m) (-Real.log (1 - lam * u + F.q * u ^ 2)) := by
  obtain ⟨θ, hθ, -⟩ := RH.OpenEnd.EveryLevel.rounds_trapped F hR hq hv hperp hev
  have h := rounds_log (q := F.q) (θ := θ) (Nat.cast_nonneg _) hu
  rw [← hθ] at h
  exact h

open ModularCurve in
/-- **At every prime level**, for every cusp mode of the supersingular Hecke step at `ℓ`, the sum over all shells is
`−log(1 − λu + ℓu²)` for `|u| < 1/√ℓ`. -/
theorem every_level_loops (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      ∀ (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam u : ℝ), v ≠ 0 → ∑ i, F.mass i * v i = 0 →
        (∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) → |√((ℓ : ℕ) : ℝ) * u| < 1 →
        HasSum (fun m : ℕ => RH.BrandtLoops.ihPow ((ℓ : ℕ) : ℝ) lam m / m * u ^ m)
          (-Real.log (1 - lam * u + ((ℓ : ℕ) : ℝ) * u ^ 2)) := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have hq0 : 0 < F.q := by rw [hq]; exact ℓ.2.pos
  refine ⟨F, hq, hc, fun v lam u hv hperp hev hu => ?_⟩
  have h := cusp_loops F hR hq0 hv hperp hev (u := u) (by rw [hq]; exact hu)
  rw [hq] at h
  exact h

/-! ## 4. The operator -/

/-- **The chain's Laplacian is symmetric**: `D − A + Σ C_k` with `A` symmetric and `D`, `C_k` diagonal. -/
theorem laplacian_symm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsSymm) (d c : n → ℝ) :
    (diagonal d - A + diagonal c).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_add, transpose_sub, diagonal_transpose, diagonal_transpose, hA.eq]

end RH.OpenEnd.Shells
