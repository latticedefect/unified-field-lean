import Vendor.Whole.Dec31.MeetIntegers.DirichletZeros

/-!
# One space at level `N` for all its characters: the flow of `ℝ × (ℤ/N)ˣ`, whose joint eigenvalues are the zeros of every `L(χ)`

Tom, 2027-01-01: "keep going on gln".

constantterm/gln's flow `Z` has a compact part, the kernel of its time `pos` (`Flow.ker`, `Challenge.lean` line 10700), and their space of
rational points `H1` (line 18879) splits over the irreducible representations of that compact part, each with a height `t` (`Irrep`,
`Irrep.matrix z = e^{i t pos z} · π(phase z)`, line 18904). The multiplicity of `(π, t)` is the order of `L(π)` at `½ − i t`
(`HasOrder`, `TheoremB`, `ZerosArePoints₂.eq`). In the idèle class group of `ℚ` the compact part is `Ẑ^×`, whose characters of level `N`
are the Dirichlet characters mod `N`.

Here is that shape at level `N`, on the zeros' side. `DirichletZeros.lean` has one character at a time.

* **`HN N`**: `ℓ²` over the pairs `(χ, ρ)`, `χ` a Dirichlet character mod `N` and `ρ` a zero of `L(χ)` in the strip.
* **`act t u`**: the flow of `ℝ × (ℤ/N)ˣ`. Time `t` turns the coordinate of `(χ, ½ + iγ)` by `e^{iγt}`, and `u` multiplies it by `χ(u)`.
  It is unitary (`norm_act`) and an action (`act_mul`).
* **`joint_eigen_iff`**: its joint eigenvalues are exactly the pairs `(χ₀, l)` with `L(χ₀, ½ + il) = 0`. Precisely: there is `v ≠ 0`
  with `act t u v = χ₀(u) e^{ilt} v` for every `t` and `u` exactly when `L(χ₀, ½ + il) = 0`. A Dirichlet character is determined by its
  values on units, so the compact part separates the characters, and time separates the zeros.

So every Dirichlet `L`-function of level `N` is read off one unitary flow, as gln's `H1` is read off theirs, with the character in the
compact part and the zero in the time. It rests on grh-compact's `New.grh`, which puts every zero on the line.

**Not here.** Multiplicities: one coordinate per zero, not one per order. And the passage from level `N` to level `NM`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.LevelSpace

open Complex DirichletCharacter RH.MeetIntegers RH.MeetIntegers.DirichletZeros

variable (N : ℕ) [NeZero N]

/-- The pairs `(χ, ρ)`: a Dirichlet character mod `N` and a zero of `L(χ)` in the strip. -/
abbrev Pt : Type := Σ χ : DirichletCharacter ℂ N, Zc χ

/-- **The space at level `N`.** -/
abbrev HN : Type := lp (fun _ : Pt N => ℂ) 2

variable {N}

omit [NeZero N] in
theorem norm_char_unit (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) : ‖χ u‖ = 1 := by
  have h := χ.unit_norm_eq_one u
  simp at h ⊢

/-- The phase of the flow at `(t, u)` on the coordinate `(χ, ρ)`. -/
def phase (t : ℝ) (u : (ZMod N)ˣ) (x : Pt N) : ℂ := x.1 u * Complex.exp ((ordc x.2 * t : ℝ) * I)

theorem norm_phase' (t : ℝ) (u : (ZMod N)ˣ) (x : Pt N) : ‖phase t u x‖ = 1 := by
  rw [phase, norm_mul, norm_char_unit, norm_phase, one_mul]

/-- **The flow of `ℝ × (ℤ/N)ˣ`.** -/
def act (t : ℝ) (u : (ZMod N)ˣ) (a : HN N) : HN N :=
  ⟨fun x => phase t u x * a x, (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by
    have h := (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).1 a.2
    simpa only [norm_mul, norm_phase', one_mul] using h)⟩

theorem act_apply (t : ℝ) (u : (ZMod N)ˣ) (a : HN N) (x : Pt N) : act t u a x = phase t u x * a x := rfl

/-- **It is unitary.** -/
theorem norm_act (t : ℝ) (u : (ZMod N)ˣ) (a : HN N) : ‖act t u a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (act t u a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) a
  have e : ‖act t u a‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal := by
    rw [h1, h2]; exact tsum_congr fun x => by rw [act_apply, norm_mul, norm_phase', one_mul]
  rw [two_toReal] at e
  exact (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 e

/-- **It is an action of `ℝ × (ℤ/N)ˣ`.** -/
theorem act_mul (s t : ℝ) (u w : (ZMod N)ˣ) (a : HN N) : act (s + t) (u * w) a = act s u (act t w a) := by
  ext x
  rw [act_apply, act_apply, act_apply, phase, phase, phase, Units.val_mul, map_mul]
  have : Complex.exp ((ordc x.2 * (s + t) : ℝ) * I) = Complex.exp ((ordc x.2 * s : ℝ) * I) * Complex.exp ((ordc x.2 * t : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

/-- The coordinate of one pair. -/
def basis (x : Pt N) : HN N := lp.single 2 x (1 : ℂ)

theorem act_basis (t : ℝ) (u : (ZMod N)ˣ) (x : Pt N) : act t u (basis x) = phase t u x • basis x := by
  ext y
  rw [act_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h; rfl
  · simp [basis, lp.single_apply, h]

omit [NeZero N] in
/-- A character is determined by its values on units. -/
theorem char_eq_of_units {χ ψ : DirichletCharacter ℂ N} (h : ∀ u : (ZMod N)ˣ, χ u = ψ u) : χ = ψ :=
  MulChar.ext h

/-- **The joint eigenvalues of the flow are exactly the zeros of the `L(χ)` of level `N`.** -/
theorem joint_eigen_iff (χ₀ : DirichletCharacter ℂ N) (l : ℝ) :
    (∃ v : HN N, v ≠ 0 ∧ ∀ t u, act t u v = (χ₀ u * Complex.exp ((l * t : ℝ) * I)) • v) ↔
      LFunction χ₀ (1 / 2 + (l : ℂ) * I) = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (lp.ext (funext hc))
    have hev : ∀ t u, phase t u x = χ₀ u * Complex.exp ((l * t : ℝ) * I) := fun t u => by
      have h1 := congrArg (fun w : HN N => w x) (h t u)
      simp only [act_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
      exact mul_right_cancel₀ hx h1
    have hγ : ordc x.2 = l := phase_eq fun t => by
      have := hev t 1
      simpa [phase] using this
    have hχ : x.1 = χ₀ := char_eq_of_units fun u => by
      have := hev 0 u
      simpa [phase] using this
    obtain ⟨χ, ρ⟩ := x
    simp only at hγ hχ
    subst hχ
    have e := on_line ρ
    rw [hγ] at e
    rw [← e]; exact ρ.2.2.2
  · intro h
    let ρ : Zc χ₀ := ⟨_, by simp, by simp; norm_num, h⟩
    have hγ : ordc ρ = l := by simp [ordc, ρ]
    refine ⟨basis ⟨χ₀, ρ⟩, fun h0 => ?_, fun t u => by rw [act_basis, phase, hγ]⟩
    have := congrArg (fun w : HN N => w ⟨χ₀, ρ⟩) h0
    simp [basis, lp.single_apply] at this

end RH.MeetIntegers.LevelSpace
