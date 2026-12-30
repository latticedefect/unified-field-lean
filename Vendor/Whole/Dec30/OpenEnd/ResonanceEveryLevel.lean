import Vendor.Whole.Dec30.OpenEnd.ResonanceLocation
import Vendor.Whole.Dec30.OpenEnd.WindingEveryLevel

/-!
# The leaking resonances at every prime level: one secular equation, and every non-real resonance at `Re s ≤ ½`

Tom, 2026-12-30: "167 is just one prime we have tons of mechanism to generlize".

Joins 506 and 539 proved two things about the 167 network opened at a cell: its resonances are the roots of one secular equation
whose weights are a probability measure (`RH.OpenEnd.Resonances.leaking167`), and every non-real resonance has `Re s ≤ ½`, on the
line only for a mode dark at the cell (`RH.OpenEnd.ResonanceLocation.resonance_167`). Both are carried here to every half-step family
(`YangMills.HalfStepFamily`: Ward's `q + 1`, Eichler's balance for the masses) and, through `RH.FltInputs.ramanujan_every_level`, to
the supersingular Hecke family at every prime level `p` and every prime `ℓ ≠ p`.

* `stepC`, `stepC_real`, `stepC_balance`; **`family_resonance`**: opened at any cell, every non-real resonance `u = q^{−s}` has
  `Re s ≤ ½`, with `Re s = ½` exactly for a mode dark at the cell (`resonance_left_of_line`).
* `sq`, `symm`, **`symm_herm`**: with `D = diag(√mᵢ)` the symmetrised step `D B D⁻¹` is Hermitian, by Eichler's balance.
* **`family_diag`**: by the spectral theorem (`Matrix.IsHermitian.spectral_theorem`), `B = P · diag λ · Q` with `QP = 1`, real `λ`, and
  weights `P_ci Q_ic = |U_ci|² ≥ 0`, `U` the unitary of eigenvectors.
* **`family_secular`**: for every cell `c` the opened determinant is
  `Π_i (1 + qu² − uλ_i) · (1 + (u − qu²) Σ_i w_i/(1 + qu² − uλ_i))`, the weights `w_i ≥ 0` summing to `1` with the closed walks at `c`
  as moments (`Resonances.secular`, `weights_sum`, `weights_moments`).
* **`every_level_resonances`**: at every prime level `p` and every prime `ℓ ≠ p`, the supersingular Hecke family at `ℓ` has both: the
  secular equation at every cell, and every non-real resonance at `Re s ≤ ½`, on the line only if dark.

**What it teaches.** Nothing in the leaking resonances was special to 167: at every prime level, opening a cell turns the
network's spectrum into one Stieltjes function of a probability measure on its eigenvalues, and pushes every mode that touches
the cell off the critical line to the same side. The mechanism is the balance of the masses, which every half-step family has.

**Triviality check.** `family_diag` is the spectral theorem for the symmetrised step; `family_secular` is join 506's secular equation
with that diagonalisation; `family_resonance` is join 539 with the family's balance. Not here: the real resonances, and any
statement about `ζ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.ResonanceEveryLevel

open Matrix Complex RH.OpenEnd ComplexConjugate YangMills RH.OpenEnd.ResonanceLocation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- The family's step as a complex matrix, `Bᵢⱼ = count i j`. -/
def stepC : Matrix ι ι ℂ := fun i j => (F.count i j : ℂ)

theorem stepC_real (i j : ι) : conj (stepC F i j) = stepC F i j := by
  simp [stepC]

theorem stepC_balance (i j : ι) : (F.mass i : ℂ) * stepC F i j = F.mass j * stepC F j i := by
  unfold stepC
  exact_mod_cast F.balance i j

/-- **Every non-real resonance of a half-step family opened at a cell has `Re s ≤ ½`**, on the line only for a dark mode. -/
theorem family_resonance (hq : 1 < F.q) (c : ι) {s : ℂ} (hu : (((F.q : ℝ) : ℂ) ^ (-s)).im ≠ 0)
    (h0 : Dop (stepC F) c ((F.q : ℝ) : ℂ) (((F.q : ℝ) : ℂ) ^ (-s)) = 0) :
    s.re ≤ 1 / 2 ∧ ∃ ψ : ι → ℂ, ψ ≠ 0 ∧ (s.re = 1 / 2 ↔ ψ c = 0) :=
  resonance_left_of_line (stepC F) F.mass F.mass_pos (stepC_real F) (stepC_balance F) c (by exact_mod_cast hq) hu h0

/-- `√mᵢ`. -/
def sq (i : ι) : ℝ := √(F.mass i)

theorem sq_pos (i : ι) : 0 < sq F i := Real.sqrt_pos.2 (F.mass_pos i)

theorem sq_sq (i : ι) : ((sq F i : ℝ) : ℂ) ^ 2 = (F.mass i : ℂ) := by
  rw [sq, ← Complex.ofReal_pow, Real.sq_sqrt (F.mass_pos i).le]

/-- The symmetrised step `D B D⁻¹`, `D = diag(√mᵢ)`. -/
def symm : Matrix ι ι ℂ := fun i j => (sq F i : ℂ) * stepC F i j / (sq F j : ℂ)

/-- **The symmetrised step is Hermitian**, by Eichler's balance. -/
theorem symm_herm : (symm F).IsHermitian := by
  ext i j
  have hi : ((sq F i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos F i).ne'
  have hj : ((sq F j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos F j).ne'
  simp only [Matrix.conjTranspose_apply, symm, star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, stepC_real]
  rw [div_eq_div_iff hi hj]
  linear_combination stepC F j i * sq_sq F j - stepC F i j * sq_sq F i - stepC_balance F i j

/-- **The family's step diagonalised**: `B = P · diag λ · Q`, `QP = 1`, real eigenvalues, nonnegative weights `P_ci Q_ic`. -/
theorem family_diag : ∃ (P Q : Matrix ι ι ℂ) (lam : ι → ℝ) (w : ι → ι → ℝ), Q * P = 1 ∧
    stepC F = P * diagonal (fun i => (lam i : ℂ)) * Q ∧ (∀ c i, 0 ≤ w c i) ∧ ∀ c i, P c i * Q i c = (w c i : ℂ) := by
  have hS := symm_herm F
  set U : Matrix ι ι ℂ := (hS.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hne : ∀ i, ((sq F i : ℝ) : ℂ) ≠ 0 := fun i => by exact_mod_cast (sq_pos F i).ne'
  refine ⟨diagonal (fun i => ((sq F i : ℝ) : ℂ)⁻¹) * U, star U * diagonal (fun i => ((sq F i : ℝ) : ℂ)),
    hS.eigenvalues, fun c i => ‖U c i‖ ^ 2, ?_, ?_, fun c i => sq_nonneg _, ?_⟩
  · have hDD : diagonal (fun i => ((sq F i : ℝ) : ℂ)) * diagonal (fun i => ((sq F i : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hne i)
    calc star U * diagonal (fun i => ((sq F i : ℝ) : ℂ)) * (diagonal (fun i => ((sq F i : ℝ) : ℂ)⁻¹) * U)
        = star U * (diagonal (fun i => ((sq F i : ℝ) : ℂ)) * diagonal (fun i => ((sq F i : ℝ) : ℂ)⁻¹)) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hDD, Matrix.mul_one, hU, ← Unitary.coe_star]
          exact Unitary.coe_star_mul_self hS.eigenvectorUnitary
  · have hspec := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hB : stepC F = diagonal (fun i => ((sq F i : ℝ) : ℂ)⁻¹) * symm F * diagonal (fun i => ((sq F i : ℝ) : ℂ)) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [symm]
      field_simp [hne i, hne j]
    rw [hB]
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rfl
  · intro c i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def]
    have h := Complex.mul_conj (U c i)
    rw [Complex.normSq_eq_norm_sq] at h
    calc ((sq F c : ℝ) : ℂ)⁻¹ * U c i * (conj (U c i) * ((sq F c : ℝ) : ℂ)) = U c i * conj (U c i) := by
          field_simp [hne c]
      _ = _ := by rw [h]

/-- **The secular equation for every half-step family**: at every cell the opened determinant is
`Π_i (1 + qu² − uλ_i) · (1 + (u − qu²) Σ_i w_i/(1 + qu² − uλ_i))`, with weights `w_i ≥ 0` summing to `1`, the closed walks at the
cell as their moments. -/
theorem family_secular : ∃ (lam : ι → ℝ) (w : ι → ι → ℝ), (∀ c i, 0 ≤ w c i) ∧ (∀ c, ∑ i, w c i = 1) ∧
    (∀ c (k : ℕ), ∑ i, (w c i : ℂ) * (lam i : ℂ) ^ k = (stepC F ^ k) c c) ∧
    ∀ (c : ι) (q u : ℂ), (∀ i, 1 + q * u ^ 2 - u * lam i ≠ 0) →
      Dop (stepC F) c q u = (∏ i, (1 + q * u ^ 2 - u * lam i)) *
        (1 + (u - q * u ^ 2) * ∑ i, (w c i : ℂ) / (1 + q * u ^ 2 - u * lam i)) := by
  obtain ⟨P, Q, lam, w, hQP, hB, hw0, hw⟩ := family_diag F
  refine ⟨lam, w, hw0, fun c => ?_, fun c k => ?_, fun c q u hd => ?_⟩
  · have h := RH.OpenEnd.Resonances.weights_sum hQP c
    simp only [hw] at h
    exact_mod_cast h
  · have h := RH.OpenEnd.Resonances.weights_moments hQP hB c k
    simp only [hw] at h
    exact h
  · have h := RH.OpenEnd.Resonances.secular hQP hB c q u hd
    simp only [hw] at h
    unfold Dop
    rw [← RH.OpenEnd.Resonances.Pc_eq]
    exact h

/-- **At every prime level, the leaking resonances of the supersingular Hecke family**: the secular equation at every cell, with a
probability measure of weights, and every non-real resonance at `Re s ≤ ½`, on the line only for a mode dark at the cell. -/
theorem every_level_resonances (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p)
    [NeZero (ℓ : ℕ)]
    (hαc : (ModularCurve.heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (ModularCurve.heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∃ (lam : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (w : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ), (∀ c i, 0 ≤ w c i) ∧ (∀ c, ∑ i, w c i = 1) ∧
        ∀ (c : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))) (q u : ℂ), (∀ i, 1 + q * u ^ 2 - u * lam i ≠ 0) →
          Dop (stepC F) c q u = (∏ i, (1 + q * u ^ 2 - u * lam i)) *
            (1 + (u - q * u ^ 2) * ∑ i, (w c i : ℂ) / (1 + q * u ^ 2 - u * lam i))) ∧
      ∀ (c : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))) {s : ℂ},
        ((((ℓ : ℕ) : ℝ) : ℂ) ^ (-s)).im ≠ 0 → Dop (stepC F) c (((ℓ : ℕ) : ℝ) : ℂ) ((((ℓ : ℕ) : ℝ) : ℂ) ^ (-s)) = 0 →
          s.re ≤ 1 / 2 ∧ ∃ ψ : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ, ψ ≠ 0 ∧ (s.re = 1 / 2 ↔ ψ c = 0) := by
  obtain ⟨F, hq, hc, -, -⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  obtain ⟨lam, w, hw0, hw1, -, hsec⟩ := family_secular F
  refine ⟨F, hq, hc, ⟨lam, w, hw0, hw1, hsec⟩, fun c s hu h0 => ?_⟩
  have h1 : 1 < F.q := by rw [hq]; exact ℓ.prop.one_lt
  have hq' : ((F.q : ℝ) : ℂ) = (((ℓ : ℕ) : ℝ) : ℂ) := by rw [hq]
  exact family_resonance F h1 c (by rw [hq']; exact hu) (by rw [hq']; exact h0)

end RH.OpenEnd.ResonanceEveryLevel
