import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two fields of `WightmanMassGapQFT` follow from the others

* `hamiltonian_gap_of_semigroup`: if `T 0 = id`, `‖T t ψ‖ ≤ e^{-Δ t} ‖ψ‖` for `t ≥ 0`, and `t ↦ T t ψ` has right
  derivative `-Hψ` at `0`, then `Δ ‖ψ‖² ≤ ⟪ψ, Hψ⟫`.
* `hamiltonian_mass_gap_of`: in every `WightmanMassGapQFT`, the field `hamiltonian_mass_gap` follows from `T_zero`,
  `semigroup_mass_gap` and `H_generates_T`.
* `Δ_pos_of`: the field `Δ_pos` follows from `Δ_eq_os` and the package's `massGap_pos`.

Why it is here: the gap content of the target `ClayYangMillsSUN` is `semigroup_mass_gap` alone, whose lattice form at
integer times is the transfer-matrix gap `RH.TransferOperator.UniformGap`; a construction of `WightmanMassGapQFT` does
not have to prove `hamiltonian_mass_gap` or `Δ_pos` separately.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OSFields

open Filter Topology StatementsV3

/-- A contraction semigroup with rate `Δ` on `ψ` and right generator `-Hψ` at `0` gives the quadratic-form gap
`Δ ‖ψ‖² ≤ ⟪ψ, Hψ⟫`. -/
theorem hamiltonian_gap_of_semigroup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ → E →L[ℝ] E) (ψ Hψ : E) (Δ : ℝ)
    (hT0 : T 0 = ContinuousLinearMap.id ℝ E)
    (hgap : ∀ t : ℝ, 0 ≤ t → ‖T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖)
    (hgen : HasDerivWithinAt (fun t : ℝ => T t ψ) (-Hψ) (Set.Ici 0) 0) :
    Δ * ‖ψ‖ ^ 2 ≤ inner ℝ ψ Hψ := by
  -- `f t = ⟪ψ, T t ψ⟫` and `g t = e^{-Δ t} ‖ψ‖²`
  set f : ℝ → ℝ := fun t => inner ℝ ψ (T t ψ) with hf_def
  set g : ℝ → ℝ := fun t => Real.exp (-Δ * t) * ‖ψ‖ ^ 2 with hg_def
  have hf : HasDerivWithinAt f (inner ℝ ψ (-Hψ)) (Set.Ici 0) 0 := by
    have h := HasDerivWithinAt.inner ℝ (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) ψ) hgen
    simpa [hf_def] using h
  have hg : HasDerivWithinAt g (-Δ * ‖ψ‖ ^ 2) (Set.Ici 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -Δ * t) (-Δ) 0 := by
      simpa using HasDerivAt.const_mul (-Δ) (hasDerivAt_id (0 : ℝ))
    have h2 := HasDerivAt.hasDerivWithinAt (s := Set.Ici 0)
      (HasDerivAt.mul_const (HasDerivAt.exp h1) (‖ψ‖ ^ 2))
    simpa [hg_def] using h2
  have hd := HasDerivWithinAt.sub hg hf
  have hle : ∀ t : ℝ, 0 ≤ t → f t ≤ g t := fun t ht => by
    calc f t ≤ ‖ψ‖ * ‖T t ψ‖ := real_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (Real.exp (-Δ * t) * ‖ψ‖) := mul_le_mul_of_nonneg_left (hgap t ht) (norm_nonneg _)
      _ = g t := by rw [hg_def]; ring
  have h0 : g 0 - f 0 = 0 := by
    simp [hf_def, hg_def, hT0]
  -- the slopes of `g - f` at `0` from the right are `≥ 0`
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hd
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun t => g t - f t) 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, h0, sub_zero, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hle t (le_of_lt ht))) (le_of_lt ht)
  have hlim := ge_of_tendsto hd hpos
  rw [inner_neg_right] at hlim
  linarith

/-- In every `WightmanMassGapQFT`, `hamiltonian_mass_gap` follows from `T_zero`, `semigroup_mass_gap` and
`H_generates_T`. -/
theorem hamiltonian_mass_gap_of {N : ℕ} (Q : WightmanMassGapQFT N) (ψ : Q.core)
    (hψ : inner ℝ Q.vacuum ψ.1 = 0) : Q.Δ * ‖ψ.1‖ ^ 2 ≤ inner ℝ ψ.1 (Q.H ψ) :=
  hamiltonian_gap_of_semigroup Q.T ψ.1 (Q.H ψ) Q.Δ Q.T_zero
    (fun t ht => Q.semigroup_mass_gap t ψ.1 ht hψ) (Q.H_generates_T ψ)

/-- In every `WightmanMassGapQFT`, `Δ_pos` follows from `Δ_eq_os` and the Euclidean package's `massGap_pos`. -/
theorem Δ_pos_of {N : ℕ} (Q : WightmanMassGapQFT N) : 0 < Q.Δ :=
  Q.Δ_eq_os ▸ Q.osData.massGap_pos

end RH.OSFields
