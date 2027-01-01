import Vendor.Whole.Dec31.MeetIntegers.Eigen
import Vendor.Whole.Nov20.FamilyDoor.FamilyDoor
import New.Main

/-!
# The zeros of every Dirichlet `L`-function as eigenvalues, and `χ` paired with `χ̄`

Tom, 2027-01-01: "keep going on gln".

constantterm/gln's space of rational points `H1` (`Challenge.lean` line 18879) splits over the irreducible representations `π` of the
compact part of their flow, each with a height `t` (`Irrep`, line 18904). In the idèle class group the compact part is `Ẑ^×`, and
its characters are the Dirichlet characters. `HasOrder π m` (line 18926) is "the `L`-function of `π` has a zero of order `m` at
`½ − i t`", and their statements say:
* `TheoremB.le`: the multiplicity of `π` in `H1` is at most that order;
* `ZerosArePoints₂.eq`: it is equal;
* `RationalPointsDuality.star` pairs `π` with its conjugate `π'` (`Irrep.IsConjugate`: the traces are conjugate), with the same
  multiplicity.

Here is the zeros' side of that, for every nontrivial Dirichlet character `χ` mod `N`. `Eigen.lean` is the case of `ζ`.

* **`Hc χ`**: `ℓ²` over the zeros of `L(χ, s)` in the strip, and **`turnc`**: the flow, turning the coordinate of `½ + iγ` by `e^{iγt}`.
  It is unitary (`norm_turnc`) and a group in `t` (`turnc_add`).
* **`eigen_iff`**: its eigenvalues are exactly the zeros on the line: `turnc t v = e^{ilt} v` for all `t`, with `v ≠ 0`, iff
  `L(χ, ½ + il) = 0`. The zeros are on the line by grh-compact's `New.grh` (`New.zeros_on_line`), so the flow is unitary with exactly
  these eigenvalues.
* **`conjc`**: the antiunitary `Hc χ → Hc χ̄`, `a ↦ conj (a (conj ·))`. It is an isometry (`norm_conjc`) and takes the flow of `χ` to
  the flow of `χ̄` (`conjc_turnc`), and an eigenvector of `χ` at `l` to one of `χ̄` at `−l` (`conjc_eigen`): gln's conjugate pair. It
  rests on `L(χ̄, s) = conj L(χ, s̄)` (`RH.FamilyDoor.LFunction_inv_eq_conj`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.DirichletZeros

open Complex DirichletCharacter ComplexConjugate RH.MeetIntegers

variable {N : ℕ} [NeZero N]

/-- The zeros of `L(χ, s)` in the critical strip. -/
def Zc (χ : DirichletCharacter ℂ N) : Type := {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0}

/-- The space of the zeros of `L(χ, s)`. -/
abbrev Hc (χ : DirichletCharacter ℂ N) : Type := lp (fun _ : Zc χ => ℂ) 2

variable {χ : DirichletCharacter ℂ N}

/-- The ordinate of a zero. -/
def ordc (ρ : Zc χ) : ℝ := ρ.val.im

/-- **Every zero is on the line**, by grh-compact's `New.grh`. -/
theorem on_line (ρ : Zc χ) : ρ.val = 1 / 2 + (ordc ρ : ℂ) * I := by
  have h := New.zeros_on_line New.grh N χ ρ.val ρ.2.1 ρ.2.2.1 ρ.2.2.2
  apply Complex.ext <;> simp [ordc, h]

/-- **The flow** on the zeros of `L(χ, s)`. -/
def turnc (t : ℝ) (a : Hc χ) : Hc χ :=
  ⟨fun ρ => Complex.exp ((ordc ρ * t : ℝ) * I) * a ρ, (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by
    have h := (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).1 a.2
    simpa only [norm_mul, norm_phase, one_mul] using h)⟩

theorem turnc_apply (t : ℝ) (a : Hc χ) (ρ : Zc χ) : turnc t a ρ = Complex.exp ((ordc ρ * t : ℝ) * I) * a ρ := rfl

/-- **It is unitary.** -/
theorem norm_turnc (t : ℝ) (a : Hc χ) : ‖turnc t a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (turnc t a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) a
  have e : ‖turnc t a‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal := by
    rw [h1, h2]; exact tsum_congr fun ρ => by rw [turnc_apply, norm_mul, norm_phase, one_mul]
  rw [two_toReal] at e
  exact (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 e

/-- **It is a group in `t`.** -/
theorem turnc_add (s t : ℝ) (a : Hc χ) : turnc (s + t) a = turnc s (turnc t a) := by
  ext ρ
  rw [turnc_apply, turnc_apply, turnc_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The coordinate of one zero. -/
def basisc (ρ : Zc χ) : Hc χ := lp.single 2 ρ (1 : ℂ)

theorem eigen_basisc (ρ : Zc χ) (t : ℝ) : turnc t (basisc ρ) = Complex.exp ((ordc ρ * t : ℝ) * I) • basisc ρ := by
  ext σ
  rw [turnc_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : σ = ρ
  · subst h; rfl
  · simp [basisc, lp.single_apply, h]

/-- **The eigenvalues of the flow are exactly the zeros of `L(χ, s)` on the line.** -/
theorem eigen_iff (l : ℝ) :
    (∃ v : Hc χ, v ≠ 0 ∧ ∀ t, turnc t v = Complex.exp ((l * t : ℝ) * I) • v) ↔ LFunction χ (1 / 2 + (l : ℂ) * I) = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ, v ρ ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (lp.ext (funext hc))
    have hγ : ordc ρ = l := phase_eq fun t => by
      have h1 := congrArg (fun w : Hc χ => w ρ) (h t)
      simp only [turnc_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
      exact mul_right_cancel₀ hρ h1
    have e := on_line ρ
    rw [hγ] at e
    rw [← e]; exact ρ.2.2.2
  · intro h
    let ρ : Zc χ := ⟨_, by simp, by simp; norm_num, h⟩
    have hγ : ordc ρ = l := by simp [ordc, ρ]
    refine ⟨basisc ρ, fun h0 => ?_, fun t => by rw [eigen_basisc, hγ]⟩
    have := congrArg (fun w : Hc χ => w ρ) h0
    simp [basisc, lp.single_apply] at this

/-! ## `χ` and `χ̄` -/

/-- Conjugation of the zeros, `L(χ) → L(χ̄)`. -/
def cj (hχ : χ ≠ 1) (ρ : Zc χ) : Zc χ⁻¹ :=
  ⟨conj ρ.val, by simpa using ρ.2.1, by simpa using ρ.2.2.1, by
    rw [RH.FamilyDoor.LFunction_inv_eq_conj χ hχ, Complex.conj_conj, ρ.2.2.2, map_zero]⟩

/-- Conjugation back, `L(χ̄) → L(χ)`. -/
def cjb (hχ : χ ≠ 1) (σ : Zc χ⁻¹) : Zc χ :=
  ⟨conj σ.val, by simpa using σ.2.1, by simpa using σ.2.2.1, by
    have h := RH.FamilyDoor.LFunction_inv_eq_conj χ⁻¹ (inv_ne_one.2 hχ) (conj σ.val)
    rw [inv_inv, Complex.conj_conj, σ.2.2.2, map_zero] at h
    exact h⟩

/-- The two conjugations are inverse: a bijection of the zeros of `L(χ̄)` with those of `L(χ)`. -/
def cjEquiv (hχ : χ ≠ 1) : Zc χ⁻¹ ≃ Zc χ where
  toFun := cjb hχ
  invFun := cj hχ
  left_inv σ := Subtype.ext (by simp [cj, cjb])
  right_inv ρ := Subtype.ext (by simp [cj, cjb])

theorem ordc_cjb (hχ : χ ≠ 1) (σ : Zc χ⁻¹) : ordc (cjb hχ σ) = -ordc σ := by simp [ordc, cjb]

/-- **The antiunitary `Hc χ → Hc χ̄`**: `a ↦ conj (a (conj ·))`. -/
def conjc (hχ : χ ≠ 1) (a : Hc χ) : Hc χ⁻¹ :=
  ⟨fun σ => conj (a (cjb hχ σ)), (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by
    have h := (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).1 a.2
    have h' : Summable fun σ => ‖a (cjb hχ σ)‖ ^ (2 : ENNReal).toReal :=
      ((cjEquiv hχ).summable_iff (f := fun ρ => ‖a ρ‖ ^ (2 : ENNReal).toReal)).2 h
    simpa only [Complex.norm_conj] using h')⟩

theorem conjc_apply (hχ : χ ≠ 1) (a : Hc χ) (σ : Zc χ⁻¹) : conjc hχ a σ = conj (a (cjb hχ σ)) := rfl

/-- **It is an isometry.** -/
theorem norm_conjc (hχ : χ ≠ 1) (a : Hc χ) : ‖conjc hχ a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (conjc hχ a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) a
  have e : ‖conjc hχ a‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal := by
    rw [h1, h2]
    have : (fun σ => ‖conjc hχ a σ‖ ^ (2 : ENNReal).toReal) = fun σ => ‖a (cjEquiv hχ σ)‖ ^ (2 : ENNReal).toReal := by
      funext σ; rw [conjc_apply, Complex.norm_conj]; rfl
    rw [this]
    exact (cjEquiv hχ).tsum_eq (fun ρ => ‖a ρ‖ ^ (2 : ENNReal).toReal)
  rw [two_toReal] at e
  exact (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 e

/-- It is antilinear. -/
theorem conjc_smul (hχ : χ ≠ 1) (c : ℂ) (a : Hc χ) : conjc hχ (c • a) = conj c • conjc hχ a := by
  ext σ
  show conj ((c • a) (cjb hχ σ)) = conj c * conj (a (cjb hχ σ))
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]

/-- **It takes the flow of `χ` to the flow of `χ̄`.** -/
theorem conjc_turnc (hχ : χ ≠ 1) (t : ℝ) (a : Hc χ) : conjc hχ (turnc t a) = turnc t (conjc hχ a) := by
  ext σ
  rw [conjc_apply, turnc_apply, turnc_apply, conjc_apply, map_mul, ordc_cjb, ← Complex.exp_conj]
  have : conj (((-ordc σ * t : ℝ) : ℂ) * I) = ((ordc σ * t : ℝ) : ℂ) * I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [this]

/-- **The conjugate pair.** An eigenvector of the flow of `χ` at `l` goes to one of the flow of `χ̄` at `−l`: the zero `½ + il` of
`L(χ)` to the zero `½ − il` of `L(χ̄)`. -/
theorem conjc_eigen (hχ : χ ≠ 1) {l : ℝ} {v : Hc χ} (h : ∀ t, turnc t v = Complex.exp ((l * t : ℝ) * I) • v) (t : ℝ) :
    turnc t (conjc hχ v) = Complex.exp ((-l * t : ℝ) * I) • conjc hχ v := by
  rw [← conjc_turnc, h t, conjc_smul, ← Complex.exp_conj]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

end RH.MeetIntegers.DirichletZeros
