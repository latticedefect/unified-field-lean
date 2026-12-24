import Vendor.Whole.Dec12.OpenaiErh.DoublingChain
import Vendor.Whole.Dec18.TurokCmHartnollMp.SheetSwap

/-!
# One hole: the rung's hole, Turok's hole and the bit

The code chain's hole (`RH.OpenAIERH.Tensor.kerrRp`, `kerrRm`, `rungMass`, `rungSpin`) and the hole of the Kerr and Hecke
modules (`RH.KerrComplexTime.rp`, `rm`, `RH.HeckeHoles.kerrDelta`) are one object. On it:

* `kerrRp_eq_rp`, `kerrRm_eq_rm`, `rung_eq_photon_hole`, `rung_horizons_kerrDelta`: the two definitions agree, the rung
  `p + 1` is the hole of `λ = p + 1` at `q = p`, and its horizons are roots of the horizon function.
* `kerr_inversion`: for any hole with two distinct horizons, `r ↦ a²/r` exchanges them.
* `turok_swap_is_inversion`: the two Friedmann turning points are twice the horizons of a hole, the inversion exchanges
  them, and it sends their ratio `m` to `1/m`.
* `inversion_shift`, `hole_shift`, `hole_rows_are_characters`: labelling the two horizons by a bit, the inversion is the
  shift of the bit, and the rows of `hole` are exactly the functions that the shift multiplies by a sign.

On the proof path: these put Turok's sheet swap, the Frobenius inversion of a rung and the `ℤ/2` of the code tensor on one
hole, so that the path from the sheet swap to the codes is a statement about one object.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.OpenAIERH.Tensor RH.HeckeHoles RH.SheetSwap

/-! ## The two holes are one -/

/-- The outer horizon of the code chain's hole is the outer horizon of the Kerr module's hole. It lets every statement
about a rung be read on the hole the Hecke and Turok statements use. -/
theorem kerrRp_eq_rp (M a : ℝ) : kerrRp M a = RH.KerrComplexTime.rp M a := by
  simp only [kerrRp, RH.KerrComplexTime.rp, RH.KerrComplexTime.D]

/-- The inner horizon of the code chain's hole is the inner horizon of the Kerr module's hole. -/
theorem kerrRm_eq_rm (M a : ℝ) : kerrRm M a = RH.KerrComplexTime.rm M a := by
  simp only [kerrRm, RH.KerrComplexTime.rm, RH.KerrComplexTime.D]

/-- The rung `p + 1` has mass `(p + 1)/4` and spin `√p/2`: it is the hole of the Hecke value `λ = p + 1` at `q = p`, the
photon's hole. -/
theorem rung_eq_photon_hole (p : ℝ) : rungMass (p + 1) = (p + 1) / 4 ∧ rungSpin (p + 1) = Real.sqrt p / 2 := by
  constructor
  · rfl
  · simp only [rungSpin, add_sub_cancel_right]

/-- Both horizons of the rung `D ≥ 2` are zeros of the horizon function `r² − 2Mr + a²` of its hole. It ties the rung's
closed forms `½`, `(D − 1)/2` to the horizon function the Hecke holes are defined by. -/
theorem rung_horizons_kerrDelta {D : ℝ} (hD : 2 ≤ D) :
    kerrDelta (rungMass D) (rungSpin D) (kerrRp (rungMass D) (rungSpin D)) = 0 ∧
      kerrDelta (rungMass D) (rungSpin D) (kerrRm (rungMass D) (rungSpin D)) = 0 := by
  obtain ⟨h1, h2⟩ := rung_horizons hD
  have hs : rungSpin D ^ 2 = (D - 1) / 4 := by
    simp only [rungSpin, div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ D - 1)]
    ring
  rw [h1, h2]
  unfold kerrDelta
  rw [hs]
  simp only [rungMass]
  constructor <;> ring

/-! ## The inversion exchanges the horizons of any hole -/

/-- If `ρ₁ ≠ ρ₂` are two zeros of the horizon function of the hole `(M, a)` and `a ≠ 0`, then `a²/ρ₁ = ρ₂` and
`a²/ρ₂ = ρ₁`. This is the Frobenius inversion `α ↦ q/α` on the halved roots, for every hole and not only a rung. -/
theorem kerr_inversion {M a ρ₁ ρ₂ : ℝ} (hne : ρ₁ ≠ ρ₂) (h1 : kerrDelta M a ρ₁ = 0) (h2 : kerrDelta M a ρ₂ = 0)
    (ha : a ≠ 0) : a ^ 2 / ρ₁ = ρ₂ ∧ a ^ 2 / ρ₂ = ρ₁ := by
  unfold kerrDelta at h1 h2
  have hs : (ρ₁ - ρ₂) * (ρ₁ + ρ₂ - 2 * M) = 0 := by linear_combination h1 - h2
  have hsum : ρ₁ + ρ₂ = 2 * M := by
    have := (mul_eq_zero.1 hs).resolve_left (sub_ne_zero.2 hne)
    linarith
  have hprod : ρ₁ * ρ₂ = a ^ 2 := by linear_combination (-1 : ℝ) * h1 + ρ₁ * hsum
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h1ne : ρ₁ ≠ 0 := by
    intro h
    apply ha2
    rw [← hprod, h, zero_mul]
  have h2ne : ρ₂ ≠ 0 := by
    intro h
    apply ha2
    rw [← hprod, h, mul_zero]
  constructor
  · rw [div_eq_iff h1ne]
    linear_combination (-1 : ℝ) * hprod
  · rw [div_eq_iff h2ne]
    linear_combination (-1 : ℝ) * hprod

/-- **Turok's swap is the inversion of a hole.** For `λ, r > 0` and two distinct Friedmann turning points `A₁ ≠ A₂`
(zeros of `λA² − 3κA + r`): `A₁/2` and `A₂/2` are the horizons of the hole `M = 3κ/(4λ)`, `a = √(r/λ)/2`; the inversion
`ρ ↦ a²/ρ` exchanges them; and it carries the ratio `m = A₁/A₂` to `1/m`. So the sheet swap `m ↔ 1/m` of the two-sheeted
universe is the exchange of the two horizons. -/
theorem turok_swap_is_inversion {lam κ r A₁ A₂ : ℝ} (hl : 0 < lam) (hr : 0 < r) (hne : A₁ ≠ A₂)
    (h1 : turning lam κ r A₁ = 0) (h2 : turning lam κ r A₂ = 0) :
    kerrDelta ((3 * κ / lam) / 4) (Real.sqrt (r / lam) / 2) (A₁ / 2) = 0 ∧
      kerrDelta ((3 * κ / lam) / 4) (Real.sqrt (r / lam) / 2) (A₂ / 2) = 0 ∧
      (Real.sqrt (r / lam) / 2) ^ 2 / (A₁ / 2) = A₂ / 2 ∧
      (Real.sqrt (r / lam) / 2) ^ 2 / (A₂ / 2) = A₁ / 2 ∧
      (Real.sqrt (r / lam) / 2) ^ 2 / (A₁ / 2) / ((Real.sqrt (r / lam) / 2) ^ 2 / (A₂ / 2)) = 1 / (A₁ / A₂) := by
  have hk : ∀ A, turning lam κ r A = 0 →
      kerrDelta ((3 * κ / lam) / 4) (Real.sqrt (r / lam) / 2) (A / 2) = 0 := by
    intro A hA
    have h := turning_kerr (κ := κ) hl hr.le (A / 2)
    rw [show 2 * (A / 2) = A by ring, hA] at h
    have h4 : 4 * lam ≠ 0 := by positivity
    exact (mul_eq_zero.1 h.symm).resolve_left h4
  have ha : Real.sqrt (r / lam) / 2 ≠ 0 := by
    have : 0 < Real.sqrt (r / lam) := Real.sqrt_pos.2 (div_pos hr hl)
    positivity
  have hne' : A₁ / 2 ≠ A₂ / 2 := fun h => hne (by linarith)
  obtain ⟨i1, i2⟩ := kerr_inversion hne' (hk A₁ h1) (hk A₂ h2) ha
  refine ⟨hk A₁ h1, hk A₂ h2, i1, i2, ?_⟩
  rw [i1, i2, div_div_div_cancel_right₀ (two_ne_zero), one_div, inv_div]

/-! ## The hole is the character table of the inversion -/

/-- The two horizons of the rung `D`, labelled by a bit: `0 ↦ r₊`, `1 ↦ r₋`. -/
noncomputable def horizon (D : ℝ) : Fin 2 → ℝ :=
  ![kerrRp (rungMass D) (rungSpin D), kerrRm (rungMass D) (rungSpin D)]

/-- On the labelled horizons of a rung `D ≥ 2` the inversion `r ↦ a²/r` is the shift `x ↦ x + 1` of the bit. It makes
the inversion the generator of a group `ℤ/2` acting on the labels. -/
theorem inversion_shift {D : ℝ} (hD : 2 ≤ D) :
    ∀ x : Fin 2, rungSpin D ^ 2 / horizon D x = horizon D (x + 1) := by
  obtain ⟨h1, h2⟩ := rung_inversion hD
  rw [Fin.forall_fin_two]
  exact ⟨h2, h1⟩

/-- Each row of `hole` is multiplied by the sign `(−1)^a` when its argument is shifted: `hole (a, x + 1) = (−1)^a
hole (a, x)`. -/
theorem hole_shift (K : Type) [Field K] : ∀ a x : Fin 2, hole K (a, x + 1) = (-1) ^ a.val * hole K (a, x) := by
  intro a x
  fin_cases a <;> fin_cases x <;> simp [hole]

/-- A function `f` of the bit with `f 0 = 1` that the shift multiplies by a constant `ε` is a row of `hole`, and `ε` is
that row's sign. With `hole_shift`: the rows of the hole are exactly the characters of the group generated by the shift. -/
theorem hole_rows_are_characters (K : Type) [Field K] (f : Fin 2 → K) (ε : K) (h0 : f 0 = 1)
    (hf : ∀ x, f (x + 1) = ε * f x) : ∃ a : Fin 2, ε = (-1) ^ a.val ∧ ∀ x, f x = hole K (a, x) := by
  have h1 : f 1 = ε := by
    have := hf 0
    rwa [zero_add, h0, mul_one] at this
  have h2 : ε * ε = 1 := by
    have := hf 1
    rw [show (1 : Fin 2) + 1 = 0 by decide, h0, h1] at this
    exact this.symm
  have hε : ε = 1 ∨ ε = -1 := by
    have : (ε - 1) * (ε + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hε with rfl | rfl
  · refine ⟨0, by simp, ?_⟩
    rw [Fin.forall_fin_two]
    exact ⟨by simp [hole, h0], by simp [hole, h1]⟩
  · refine ⟨1, by simp, ?_⟩
    rw [Fin.forall_fin_two]
    exact ⟨by simp [hole, h0], by simp [hole, h1]⟩

/-- **The hole is the character table of the inversion.** On a rung `D ≥ 2`: the inversion of the two horizons is the
shift of their label, every row of `hole` is a character of that shift, and every character is a row. This is the sense
in which one hole is one bit: the `ℤ/2` of the code tensor is the group generated by the exchange of the horizons. -/
theorem hole_is_inversion_character {D : ℝ} (hD : 2 ≤ D) (K : Type) [Field K] :
    (∀ x : Fin 2, rungSpin D ^ 2 / horizon D x = horizon D (x + 1)) ∧
      (∀ a x : Fin 2, hole K (a, x + 1) = (-1) ^ a.val * hole K (a, x)) ∧
      ∀ (f : Fin 2 → K) (ε : K), f 0 = 1 → (∀ x, f (x + 1) = ε * f x) →
        ∃ a : Fin 2, ε = (-1) ^ a.val ∧ ∀ x, f x = hole K (a, x) :=
  ⟨inversion_shift hD, hole_shift K, hole_rows_are_characters K⟩

end RH.InversionPath
