import Vendor.Whole.Dec30.GoldenLadder.GoldenZetaIdeals
import Vendor.Nov03.GoldenDigamma

/-!
# `ζ_{ℚ(√5)}(2) = 2π⁴/(75√5)`, and the residue of the golden series in closed form

**What the tree had**, used here by name: `ζ_K = ζ · L(χ₅)` (`RH.GoldenResidue.dedekindZeta_eq`), the values of `χ₅`
(`chi5_of_isSquare`, `chi5_of_not_isSquare`, `Vendor/Whole/Nov08/GoldenResidue.lean`); the cosines of the pentagon,
`cos(2π/5) = (√5 − 1)/4`, `cos(4π/5) = −(1 + √5)/4` (`RH.GoldenDigamma.cos_two_pi_div_five_vendored`,
`cos_four_pi_div_five_vendored`, `Vendor/Nov03/GoldenDigamma.lean`); the Gauss sum `2cos(2π/5) − 2cos(4π/5) = √5`
(`gaussSum_chi5`, `intake/raw/plans_2026-12-13/nf_explicit/NFGolden.lean`, here in its real form `cos_fifths`); the pole of the
golden series at `s = 2` (`tendsto_zcoef_residue`, `lseries_icosian_ideals`, `GoldenZetaIdeals.lean`). From Mathlib: the Fourier
series of the Bernoulli polynomials (`hasSum_one_div_nat_pow_mul_cos`, `bernoulliFun_two`) and `ζ(2) = π²/6` (`riemannZeta_two`).

* **`chi5_cos`**: `χ₅(n) = (2/√5)(cos(2πn/5) − cos(4πn/5))` for every `n`: the Gauss sum read backwards.
* **`LFunction_chi5_two`**: `L(2, χ₅) = 4π²/(25√5)`, from `Σ cos(2πnx)/n² = π² B₂(x)` at `x = 1/5, 2/5`, with
  `B₂(1/5) − B₂(2/5) = 2/25`.
* **`dedekindZeta_two`**: `ζ_K(2) = 2π⁴/(75√5)`.
* **`residue_closed`**, **`tendsto_zcoef_residue_closed`**: the golden series `Σ_𝔫 σ(𝔫) N𝔫^{−s}` has residue `4π⁴ log φ/375` at
  `s = 2`; **`tendsto_icosian_ideals_residue`**: the icosians over all ideals, `32π⁴ log φ/25`.

**What it teaches.** The residue is a product of the two golden constants: the pentagon gives `L(2, χ₅) = 4π²/(25√5)` through
`cos(2π/5) − cos(4π/5) = √5/2`, and the regulator gives `log φ`. The `√5` of the Gauss sum and the `√5` of the discriminant in the
class number formula meet and multiply to `5`, so the residue `4π⁴ log φ/375` has no square root left.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

attribute [-instance] Classical.decEq Classical.propDecidable

open NumberField Real

local notation "Kg" => RH.GoldenResidue.K

/-! ### `χ₅` by the cosines of the pentagon -/

/-- `cos(2π/5) − cos(4π/5) = √5/2`: the Gauss sum of `χ₅`, `√5`, in real form. -/
theorem cos_fifths : Real.cos (2 * π / 5) - Real.cos (4 * π / 5) = √5 / 2 := by
  rw [RH.GoldenDigamma.cos_two_pi_div_five_vendored, RH.GoldenDigamma.cos_four_pi_div_five_vendored]
  ring

theorem sqrt5_ne : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'

theorem chi5_two : RH.Golden.chi5 ((2 : ℕ) : ZMod 5) = -1 :=
  RH.GoldenResidue.chi5_of_not_isSquare (by decide)

theorem chi5_three : RH.Golden.chi5 ((3 : ℕ) : ZMod 5) = -1 :=
  RH.GoldenResidue.chi5_of_not_isSquare (by decide)

theorem chi5_four : RH.Golden.chi5 ((4 : ℕ) : ZMod 5) = 1 :=
  RH.GoldenResidue.chi5_of_isSquare (by decide) (by decide)

/-- **`χ₅(n) = (2/√5)(cos(2πn/5) − cos(4πn/5))`** for every `n`. -/
theorem chi5_cos (n : ℕ) :
    RH.Golden.chi5 (n : ZMod 5) =
      ((2 / √5 * (Real.cos (2 * π * n * (1 / 5)) - Real.cos (2 * π * n * (2 / 5))) : ℝ) : ℂ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  have e1 : 2 * π * ((5 * q + r : ℕ) : ℝ) * (1 / 5) = 2 * π * r / 5 + (q : ℕ) * (2 * π) := by push_cast; ring
  have e2 : 2 * π * ((5 * q + r : ℕ) : ℝ) * (2 / 5) = 4 * π * r / 5 + ((2 * q : ℕ) : ℝ) * (2 * π) := by
    push_cast; ring
  have hz : ((5 * q + r : ℕ) : ZMod 5) = (r : ZMod 5) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [e1, e2, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, hz]
  have hc := cos_fifths
  have h5 := sqrt5_ne
  interval_cases r
  · simp [MulChar.map_zero]
  · have : 2 / √5 * (Real.cos (2 * π * ((1 : ℕ) : ℝ) / 5) - Real.cos (4 * π * ((1 : ℕ) : ℝ) / 5)) = 1 := by
      simp only [Nat.cast_one, mul_one]
      rw [hc]; field_simp
    rw [this]; simp
  · have a1 : 2 * π * ((2 : ℕ) : ℝ) / 5 = 4 * π / 5 := by push_cast; ring
    have a2 : 4 * π * ((2 : ℕ) : ℝ) / 5 = 2 * π - 2 * π / 5 := by push_cast; ring
    have : 2 / √5 * (Real.cos (2 * π * ((2 : ℕ) : ℝ) / 5) - Real.cos (4 * π * ((2 : ℕ) : ℝ) / 5)) = -1 := by
      rw [a1, a2, Real.cos_two_pi_sub]
      linear_combination (-(2 / √5)) * hc - (by field_simp : 2 / √5 * (√5 / 2) = 1)
    rw [this, chi5_two]; simp
  · have a1 : 2 * π * ((3 : ℕ) : ℝ) / 5 = 2 * π - 4 * π / 5 := by push_cast; ring
    have a2 : 4 * π * ((3 : ℕ) : ℝ) / 5 = 2 * π / 5 + 2 * π := by push_cast; ring
    have : 2 / √5 * (Real.cos (2 * π * ((3 : ℕ) : ℝ) / 5) - Real.cos (4 * π * ((3 : ℕ) : ℝ) / 5)) = -1 := by
      rw [a1, a2, Real.cos_two_pi_sub, Real.cos_add_two_pi]
      linear_combination (-(2 / √5)) * hc - (by field_simp : 2 / √5 * (√5 / 2) = 1)
    rw [this, chi5_three]; simp
  · have a1 : 2 * π * ((4 : ℕ) : ℝ) / 5 = 2 * π - 2 * π / 5 := by push_cast; ring
    have a2 : 4 * π * ((4 : ℕ) : ℝ) / 5 = (2 * π - 4 * π / 5) + 2 * π := by push_cast; ring
    have : 2 / √5 * (Real.cos (2 * π * ((4 : ℕ) : ℝ) / 5) - Real.cos (4 * π * ((4 : ℕ) : ℝ) / 5)) = 1 := by
      rw [a1, a2, Real.cos_add_two_pi, Real.cos_two_pi_sub, Real.cos_two_pi_sub]
      linear_combination (2 / √5) * hc + (by field_simp : 2 / √5 * (√5 / 2) = 1)
    rw [this, chi5_four]; simp

/-! ### `L(2, χ₅)` -/

/-- `Σ (2/√5)(cos(2πn/5) − cos(4πn/5))/n² = 4π²/(25√5)`, from `Σ cos(2πnx)/n² = π² B₂(x)`. -/
theorem hasSum_chi5_two :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * (2 / √5 * (Real.cos (2 * π * n * (1 / 5)) - Real.cos (2 * π * n * (2 / 5)))))
      (4 * π ^ 2 / (25 * √5)) := by
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := 1 / 5) ⟨by norm_num, by norm_num⟩
  have h2 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := 2 / 5) ⟨by norm_num, by norm_num⟩
  have hb : ∀ x : ℝ, (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x = x ^ 2 - x + 6⁻¹ :=
    fun x => bernoulliFun_two x
  rw [hb] at h1 h2
  have h := (h1.sub h2).mul_left (2 / √5)
  convert h using 1
  · rfl
  · funext n; ring
  · have h5 := sqrt5_ne
    norm_num [Nat.factorial]
    field_simp
    ring

/-- **`L(2, χ₅) = 4π²/(25√5)`.** -/
theorem LFunction_chi5_two :
    DirichletCharacter.LFunction RH.Golden.chi5 2 = ((4 * π ^ 2 / (25 * √5) : ℝ) : ℂ) := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ (by norm_num : 1 < (2 : ℂ).re)]
  unfold LSeries
  apply HasSum.tsum_eq
  have h := Complex.hasSum_ofReal.2 hasSum_chi5_two
  convert h using 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne', chi5_cos n, Complex.cpow_ofNat]
    push_cast
    ring

/-! ### `ζ_K(2)` and the residue -/

/-- **`ζ_{ℚ(√5)}(2) = 2π⁴/(75√5)`.** -/
theorem dedekindZeta_two : dedekindZeta Kg 2 = ((2 * π ^ 4 / (75 * √5) : ℝ) : ℂ) := by
  rw [RH.GoldenResidue.dedekindZeta_eq 2 (by norm_num), riemannZeta_two, LFunction_chi5_two]
  have h5 : ((√5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt5_ne
  push_cast
  field_simp
  ring

/-- **The residue in closed form**: `ζ_K(2) · 2 log φ/√5 = 4π⁴ log φ/375`. -/
theorem residue_closed :
    dedekindZeta Kg 2 * ((2 * Real.log goldenRatio / √5 : ℝ) : ℂ) = ((4 * π ^ 4 * Real.log goldenRatio / 375 : ℝ) : ℂ) := by
  rw [dedekindZeta_two, ← Complex.ofReal_mul]
  congr 1
  have h5 := sqrt5_ne
  have hs : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linear_combination (-300 * Real.log goldenRatio) * hs

/-- **`(s − 2) Σ_𝔫 σ(𝔫) N𝔫^{−s} → 4π⁴ log φ/375`** as `s → 2⁺`. -/
theorem tendsto_zcoef_residue_closed :
    Filter.Tendsto (fun s : ℝ => (s - 2) * LSeries (fun m => (zcoef m : ℂ)) s) (nhdsWithin 2 (Set.Ioi 2))
      (nhds ((4 * π ^ 4 * Real.log goldenRatio / 375 : ℝ) : ℂ)) := by
  rw [← residue_closed]
  exact tendsto_zcoef_residue

/-- **The icosians over all ideals**: `(s − 2) Σ_𝔫 #T(ν_𝔫) N𝔫^{−s} → 32π⁴ log φ/25` as `s → 2⁺`. -/
theorem tendsto_icosian_ideals_residue :
    Filter.Tendsto (fun s : ℝ => (s - 2) *
        LSeries (fun m => ((∑ I ∈ (RH.GoldenResidue.S_finite m).toFinset, (Tn (gen I)).card : ℕ) : ℂ)) s)
      (nhdsWithin 2 (Set.Ioi 2)) (nhds ((32 * π ^ 4 * Real.log goldenRatio / 25 : ℝ) : ℂ)) := by
  have h := tendsto_zcoef_residue_closed.const_mul (120 : ℂ)
  have e : (120 : ℂ) * ((4 * π ^ 4 * Real.log goldenRatio / 375 : ℝ) : ℂ) =
      ((32 * π ^ 4 * Real.log goldenRatio / 25 : ℝ) : ℂ) := by push_cast; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hs' : 2 < (s : ℂ).re := by simpa using hs
  rw [lseries_icosian_ideals s hs', lseries_zcoef s hs']
  ring

end RH.GoldenLadder

end
