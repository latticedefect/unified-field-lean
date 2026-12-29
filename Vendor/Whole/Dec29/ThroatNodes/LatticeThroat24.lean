import Vendor.Whole.Dec29.ThroatNodes.LeechMinimal

/-!
# LatticeThroat24: the throat over every even unimodular lattice of `ℝ²⁴`, minimal exactly when rootless

Tom 2026-12-29: "All of ℝ²⁴. Set up the throat over any even unimodular L ⊂ ℝ²⁴; minimal exactly when rootless".

For any lattice `L ⊂ ℝ²⁴` that is even (`EvenNormSq`) and unimodular, `latThroat L a b` is the throat's integrand `(U_a ξ₂₄)(U_b ξ₂₄)` summed over
`L`; the Leech throat of `LeechThroat` is `latThroat Λ` (`leechThroat_eq`). With `s = e^{2a} + e^{2b}`:

* **`lat_throat_theta`**, **`lat_S`**: the sum is `K²⁴ Θ_L(i s) = cosh(a − b)^{−12} Θ_L(i/s)`, by the port's `S` law for every even unimodular lattice
  of `ℝ²⁴`.
* **`lat_throat_hasSum`**: the throat over `L` converges, and its value is `cosh(a − b)^{−12} (Θ_Leech(i/s) + r_L(1) Δ(i/s))`, by `lattice_theta`.
* **`lat_minus_leech`**: `latThroat L − leechThroat = cosh(a − b)^{−12} r_L(1) Δ(i/s)`, with `Δ(i/s) > 0` (`deltaR_pos`).
* **`leech_throat_le`**: the Leech throat is at most the throat over every even unimodular lattice of `ℝ²⁴`;
  **`lat_throat_eq_leech_iff`**: equality holds exactly when `r_L(1) = 0`, and **`rootless_iff`**: that is the port's `Rootless L`.
  **`lat_throat_minimal_iff_rootless`**: so the throat over `L` is the minimum, at one and then at every `(a, b)`, exactly when `L` is rootless.

**What it teaches.** Over all even unimodular lattices of `ℝ²⁴` the throat depends on the lattice through one number, its root count, and every root
raises it by the same positive amount `cosh(a − b)^{−12} Δ(i/s)`. So the minimum is reached exactly by the rootless lattices, at every pair of
dilations at once.

**What it does not say.** That a rootless even unimodular lattice of `ℝ²⁴` is the Leech lattice (Conway) is not used or proved here. The port has
pieces of that classification (`spanZ_minShell_eq_leechLattice`, `lattice_isometric_leech_of_contactSet_is_leech`), but no single theorem that was found
in the search. Here "minimal" is stated for rootless lattices; with Conway's theorem it would be the Leech lattice alone.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Filter Topology Complex RH.LeechLattice ModularForm RH.Thesis.Throat
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24 (EvenNormSq Unimodular Rootless leech_evenNormSq leech_unimodular)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The throat over a lattice of `ℝ²⁴`. -/
def latThroat (L : Submodule ℤ ℝ²⁴) (a b : ℝ) : ℝ :=
  ∑' z : L, dilateN 24 a (fun i => (z : ℝ²⁴) i) * dilateN 24 b (fun i => (z : ℝ²⁴) i)

theorem leechThroat_eq (a b : ℝ) : leechThroat a b = latThroat Λ a b := rfl

theorem thetaTerm_throat_gen (L : Submodule ℤ ℝ²⁴) (a b : ℝ) (z : L) :
    thetaTerm L (I * (latS a b : ℂ)) z = ((Real.exp (-(π * latS a b) * ‖(z : ℝ²⁴)‖ ^ 2) : ℝ) : ℂ) := by
  rw [thetaTerm, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * (latS a b : ℂ) * ((‖(z : ℝ²⁴)‖ : ℂ) ^ 2)) * Complex.I_sq

section Lattice

variable {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L)
include hE hU

/-- **The throat over `L` is `K²⁴ Θ_L(i s)`.** -/
theorem lat_throat_theta (a b : ℝ) :
    HasSum (fun z : L => ((dilateN 24 a (fun i => (z : ℝ²⁴) i) * dilateN 24 b (fun i => (z : ℝ²⁴) i) : ℝ) : ℂ))
      ((latK a b : ℂ) ^ 24 * thetaSeries L (I * (latS a b : ℂ))) := by
  haveI := RH.PlaneJoins.discrete_of_even hE
  haveI : IsZLattice ℝ L := IsZLatticeOfUnimodular.isZLattice_of_unimodular_work (L := L) hU
  have hτ : 0 < (I * (latS a b : ℂ)).im := by simpa using latS_pos a b
  refine ((summable_thetaTerm L hτ).hasSum.mul_left ((latK a b : ℂ) ^ 24)).congr_fun fun z => ?_
  rw [leech_integrand_eq, thetaTerm_throat_gen]
  push_cast; ring

/-- **Poisson on `L`**: `Θ_L(i s) = s^{−12} Θ_L(i/s)`. -/
theorem lat_S (a b : ℝ) :
    thetaSeries L (I * (latS a b : ℂ)) = (((1 / latS a b) ^ 12 : ℝ) : ℂ) * thetaSeries L (I / (latS a b : ℂ)) := by
  haveI := RH.PlaneJoins.discrete_of_even hE
  haveI : IsZLattice ℝ L := IsZLatticeOfUnimodular.isZLattice_of_unimodular_work (L := L) hU
  have hs : (latS a b : ℂ) ≠ 0 := by exact_mod_cast (latS_pos a b).ne'
  have h := thetaSeries_transform_S_of_even_unimodular L hE hU (dual_im_pos a b)
  have e1 : -1 / (I / (latS a b : ℂ)) = I * (latS a b : ℂ) := by
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  have e2 : -(I / (latS a b : ℂ) * I) = ((1 / latS a b : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  rw [e1, e2, show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at h
  rw [h]
  push_cast
  ring

/-- **The throat over `L` converges, to `cosh(a − b)^{−12} (Θ_Leech(i/s) + r_L(1) Δ(i/s))`.** -/
theorem lat_throat_hasSum (a b : ℝ) :
    HasSum (fun z : L => dilateN 24 a (fun i => (z : ℝ²⁴) i) * dilateN 24 b (fun i => (z : ℝ²⁴) i)) (latThroat L a b) ∧
      (latThroat L a b : ℂ) = (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) *
        (RH.LeechLock.ThetaLeech (dualPt a b) + (RH.PlaneJoins.rR L 1 : ℂ) * ModularForm.discriminant (dualPt a b)) := by
  have hv : (latK a b : ℂ) ^ 24 * thetaSeries L (I * (latS a b : ℂ)) = (((Real.cosh (a - b))⁻¹ ^ 12 : ℝ) : ℂ) *
      (RH.LeechLock.ThetaLeech (dualPt a b) + (RH.PlaneJoins.rR L 1 : ℂ) * ModularForm.discriminant (dualPt a b)) := by
    rw [lat_S hE hU, ← mul_assoc]
    have ht := RH.PlaneJoins.lattice_theta hE hU (dualPt a b)
    have ht' : thetaSeries L (I / (latS a b : ℂ)) =
        RH.LeechLock.ThetaLeech (dualPt a b) + (RH.PlaneJoins.rR L 1 : ℂ) * ModularForm.discriminant (dualPt a b) := by
      simpa [thetaSeriesUHP, dualPt_coe] using ht
    rw [ht']
    congr 1
    rw [← latK_sq_div, div_pow, show (24 : ℕ) = 2 * 12 by norm_num, pow_mul]
    push_cast
    ring
  have hc := lat_throat_theta hE hU a b
  rw [hv] at hc
  obtain ⟨X, hX⟩ := Complex.summable_ofReal.1 hc.summable
  have hval : latThroat L a b = X := hX.tsum_eq
  rw [hval]
  exact ⟨hX, (Complex.hasSum_ofReal.2 hX).unique hc⟩

/-- **Against Leech**: `latThroat L − leechThroat = cosh(a − b)^{−12} r_L(1) Δ(i/s)`. -/
theorem lat_minus_leech (a b : ℝ) :
    latThroat L a b - leechThroat a b = (Real.cosh (a - b))⁻¹ ^ 12 * (RH.PlaneJoins.rR L 1 : ℝ) * deltaR a b := by
  have h1 := (lat_throat_hasSum hE hU a b).2
  have h2 := (lat_throat_hasSum leech_evenNormSq leech_unimodular a b).2
  rw [RH.PlaneJoins.rR_leech_one, ← leechThroat_eq] at h2
  have h3 : ((latThroat L a b - leechThroat a b : ℝ) : ℂ) =
      (((Real.cosh (a - b))⁻¹ ^ 12 * (RH.PlaneJoins.rR L 1 : ℝ) * deltaR a b : ℝ) : ℂ) := by
    push_cast
    rw [h1, h2, discriminant_dual]
    push_cast
    ring
  exact_mod_cast h3

/-- **The Leech throat is at most the throat over every even unimodular lattice of `ℝ²⁴`.** -/
theorem leech_throat_le (a b : ℝ) : leechThroat a b ≤ latThroat L a b := by
  have h := lat_minus_leech hE hU a b
  have : 0 ≤ (Real.cosh (a - b))⁻¹ ^ 12 * (RH.PlaneJoins.rR L 1 : ℝ) * deltaR a b := by
    have := (deltaR_pos a b).le
    positivity
  linarith

/-- **Equality exactly when `L` has no roots.** -/
theorem lat_throat_eq_leech_iff (a b : ℝ) : latThroat L a b = leechThroat a b ↔ RH.PlaneJoins.rR L 1 = 0 := by
  have h := lat_minus_leech hE hU a b
  have hC : 0 < (Real.cosh (a - b))⁻¹ ^ 12 := pow_pos (inv_pos.2 (Real.cosh_pos _)) _
  have hD := deltaR_pos a b
  constructor
  · intro he
    rw [he, sub_self] at h
    have : (RH.PlaneJoins.rR L 1 : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' hC.ne'
        · exact h''
      · exact absurd h' hD.ne'
    exact_mod_cast this
  · intro h0
    rw [h0, Nat.cast_zero, mul_zero, zero_mul] at h
    linarith

/-- **`r_L(1) = 0` is the port's `Rootless L`.** -/
theorem rootless_iff : Rootless L ↔ RH.PlaneJoins.rR L 1 = 0 := by
  haveI := RH.PlaneJoins.discrete_of_even hE
  rw [RH.PlaneJoins.rR, Set.ncard_eq_zero (finite_thetaShell L 1), Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hr v hv
    obtain ⟨hvL, hv2⟩ := hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv2
    exact hr v hvL hv0 (by rw [hv2]; norm_num)
  · intro he v hvL _ hv2
    exact he v ⟨hvL, by rw [hv2]; norm_num⟩

/-- **The throat over `L` is the minimum exactly when `L` is rootless**: at one pair `(a, b)`, and then at every pair. -/
theorem lat_throat_minimal_iff_rootless (a b : ℝ) :
    (latThroat L a b = leechThroat a b ↔ Rootless L) ∧
      (Rootless L → ∀ a' b' : ℝ, latThroat L a' b' = leechThroat a' b') ∧
      ∀ L' : Submodule ℤ ℝ²⁴, EvenNormSq L' → Unimodular L' → Rootless L → latThroat L a b ≤ latThroat L' a b := by
  refine ⟨(lat_throat_eq_leech_iff hE hU a b).trans (rootless_iff hE hU).symm, fun hr a' b' =>
    (lat_throat_eq_leech_iff hE hU a' b').2 ((rootless_iff hE hU).1 hr), fun L' hE' hU' hr => ?_⟩
  rw [(lat_throat_eq_leech_iff hE hU a b).2 ((rootless_iff hE hU).1 hr)]
  exact leech_throat_le hE' hU' a b

end Lattice

end RH.ThroatNodes
