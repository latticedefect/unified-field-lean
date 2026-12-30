import Vendor.Whole.Dec30.OpenEnd.ResonanceEveryLevel

/-!
# A mode dark at the opened cell is a cusp form: it stays a resonance on the critical line

Tom, 2026-12-30: "okay lets get crazy with it".

A network opened at one cell, with an end attached there, is the graph form of a surface with one cusp, and its echo is the
scattering matrix (`RH.OpenEnd.Echo`, `Ray.lean`'s `two_echoes`). A mode that vanishes at the opened cell has no constant term at
the cusp: it is the graph's cusp form. Join 541 proved one half: a non-real resonance on the critical line comes from a mode dark at
the cell (`RH.OpenEnd.ResonanceEveryLevel.family_resonance`). Here is the other half.

* **`dark_stays`**: for any network, an eigenvector `Bψ = λψ` with `ψ_c = 0` keeps both roots of `1 − λu + qu²` as zeros of the
  opened determinant `D_op` (`RH.OpenEnd.Dop`): opening the cell does not touch it.
* **`dark_on_line`**: for a mode with `λ² ≤ 4q`, those roots lie on the critical circle `|u| = 1/√q`: the cusp form is an embedded
  eigenvalue on the line.
* **`family_dark_on_line`**: for a Ramanujan half-step family, every eigenvector other than the vacuum that is dark at `c` gives two
  resonances of the family opened at `c` on the critical circle (`RH.OpenEnd.WindingFamily.eigen_sq_le`).
* **`every_level_cusp_forms`**: at every prime level `p` and every prime `ℓ ≠ p`, for the supersingular Hecke family: every mode
  dark at a cell is a resonance on the critical circle, and every non-real resonance on the critical line has a null vector dark at
  the cell. On the line exactly the cusp forms; every other resonance strictly to the left.

**What it teaches.** The opened network sorts its modes the way a cusp sorts automorphic forms: cusp forms (no weight at the cell)
stay on the critical line as embedded eigenvalues, everything that touches the cell leaks to `Re s < ½`. The modular surface does the
same with one difference, read in `ArithmeticEcho.lean`: there every leaking resonance sits on one line, `Re s = ¼`, and that is RH.

**Triviality check.** `dark_stays` is the opened matrix applied to a vector it does not see; `dark_on_line` is `Winding.lean`'s roots.
Not here: the real resonances; the scattering matrix of the modular surface as an operator.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.CuspForms

open Matrix Complex RH.OpenEnd YangMills RH.OpenEnd.Winding RH.OpenEnd.ResonanceEveryLevel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A mode dark at the opened cell keeps its roots**: `Bψ = λψ`, `ψ_c = 0`, `1 − λu + qu² = 0` give `D_op(u) = 0`. -/
theorem dark_stays (B : Matrix n n ℂ) (c : n) {lam q u : ℂ} {ψ : n → ℂ} (hne : ψ ≠ 0) (heig : B *ᵥ ψ = lam • ψ)
    (hc : ψ c = 0) (hroot : 1 + q * u ^ 2 - u * lam = 0) : Dop B c q u = 0 := by
  unfold Dop
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨ψ, hne, ?_⟩
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, heig]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, P, Matrix.mulVec_diagonal]
  by_cases h : i = c
  · subst h
    simp [hc]
  · simp only [Pi.single_apply, h, if_false, zero_mul, mul_zero, add_zero]
    linear_combination ψ i * hroot

/-- **The cusp form is an embedded eigenvalue on the line**: for `λ² ≤ 4q` both roots of `1 − λu + qu²` are zeros of `D_op` on the
critical circle `|u| = 1/√q`. -/
theorem dark_on_line (B : Matrix n n ℂ) (c : n) {lam q : ℝ} (hq : 0 < q) (ha : lam ^ 2 ≤ 4 * q) {ψ : n → ℂ} (hne : ψ ≠ 0)
    (heig : B *ᵥ ψ = (lam : ℂ) • ψ) (hc : ψ c = 0) :
    ∀ s : ℝ, s ^ 2 = 1 → Dop B c q (rootR q lam s) = 0 ∧ ‖rootR q lam s‖ = 1 / √q := by
  intro s hs
  obtain ⟨h1, h2⟩ := rootR_vieta hq ha
  refine ⟨dark_stays B c hne heig hc ?_, rootR_norm hq ha hs⟩
  have hf := ihara_factor hq.ne' h1 h2 (rootR q lam s)
  rcases (show s = 1 ∨ s = -1 by
      have : (s - 1) * (s + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith) with rfl | rfl
  · rw [sub_self, zero_mul, mul_zero] at hf
    linear_combination hf
  · rw [sub_self, mul_zero, mul_zero] at hf
    linear_combination hf

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

theorem stepC_mulVec (v : ι → ℝ) : stepC F *ᵥ (fun i => (v i : ℂ)) = fun i => (RH.OpenEnd.WindingFamily.hop F v i : ℂ) := by
  funext i
  simp [stepC, Matrix.mulVec, dotProduct, RH.OpenEnd.WindingFamily.hop]

/-- **Every dark mode of a Ramanujan family is a resonance on the critical circle**: an eigenvector other than the vacuum, dark at
`c`, gives two zeros of the family's opened determinant at `|u| = 1/√q`. -/
theorem family_dark_on_line (hR : F.Ramanujan) (hq : 1 < F.q) (c : ι) {v : ι → ℝ} {lam : ℝ} (hne : v ≠ 0)
    (he : ∀ i, RH.OpenEnd.WindingFamily.hop F v i = lam * v i) (hl : lam ≠ (F.q : ℝ) + 1) (hc : v c = 0) :
    ∀ s : ℝ, s ^ 2 = 1 → Dop (stepC F) c ((F.q : ℝ) : ℂ) (rootR F.q lam s) = 0 ∧ ‖rootR F.q lam s‖ = 1 / √(F.q : ℝ) := by
  have ha := RH.OpenEnd.WindingFamily.eigen_sq_le F hR hne he hl
  have hq0 : (0 : ℝ) < F.q := by exact_mod_cast (show 0 < F.q by omega)
  have hneC : (fun i => (v i : ℂ)) ≠ 0 := by
    intro e
    apply hne
    funext i
    have := congrFun e i
    simpa using this
  have heig : stepC F *ᵥ (fun i => (v i : ℂ)) = (lam : ℂ) • (fun i => (v i : ℂ)) := by
    rw [stepC_mulVec]
    funext i
    simp [he i]
  exact dark_on_line (stepC F) c hq0 ha hneC heig (by simp [hc])

end Family

/-- **At every prime level, on the critical line exactly the cusp forms**: for the supersingular Hecke family at `ℓ`, every mode
other than the vacuum that is dark at a cell is a resonance of the network opened there on the critical circle, and every non-real
resonance on the critical line has a null vector dark at the cell. -/
theorem every_level_cusp_forms (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p)
    [NeZero (ℓ : ℕ)]
    (hαc : (ModularCurve.heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (ModularCurve.heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ (c : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)))
          (v : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ),
        v ≠ 0 → (∀ i, RH.OpenEnd.WindingFamily.hop F v i = lam * v i) → lam ≠ ((ℓ : ℕ) : ℝ) + 1 → v c = 0 →
          ∀ s : ℝ, s ^ 2 = 1 → Dop (stepC F) c (((ℓ : ℕ) : ℝ) : ℂ) (rootR ((ℓ : ℕ) : ℝ) lam s) = 0 ∧
            ‖rootR ((ℓ : ℕ) : ℝ) lam s‖ = 1 / √((ℓ : ℕ) : ℝ)) ∧
      ∀ (c : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))) {s : ℂ},
        ((((ℓ : ℕ) : ℝ) : ℂ) ^ (-s)).im ≠ 0 → Dop (stepC F) c (((ℓ : ℕ) : ℝ) : ℂ) ((((ℓ : ℕ) : ℝ) : ℂ) ^ (-s)) = 0 →
          s.re ≤ 1 / 2 ∧
            ∃ ψ : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ, ψ ≠ 0 ∧ (s.re = 1 / 2 ↔ ψ c = 0) := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have h1 : 1 < F.q := by rw [hq]; exact ℓ.prop.one_lt
  have hq' : ((F.q : ℝ) : ℂ) = (((ℓ : ℕ) : ℝ) : ℂ) := by rw [hq]
  have hqr : (F.q : ℝ) = ((ℓ : ℕ) : ℝ) := by rw [hq]
  refine ⟨F, hq, hc, fun c v lam hne he hl hvc => ?_, fun c s hu h0 => ?_⟩
  · have h := family_dark_on_line F hR h1 c hne he (by rw [hqr]; exact hl) hvc
    rw [hq', hqr] at h
    exact h
  · exact family_resonance F h1 c (by rw [hq']; exact hu) (by rw [hq']; exact h0)

end RH.OpenEnd.CuspForms
