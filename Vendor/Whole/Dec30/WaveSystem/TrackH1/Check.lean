import Vendor.Whole.Dec30.WaveSystem.TrackH1.Eigen
import Vendor.Whole.Dec30.WaveSystem.Resonances
import Vendor.Nov05.Hardy

/-!
# Wave system, layer L5, Track H1, module 4: checks against the resonance vectors, and the hypothesis is met

**Hits used by name.**
* `Resonances.lean`: **`resVec`**, **`resVec_mem_K`**, **`Z_resVec`** (`Z(τ) e_ρ = e^{conj(ρ/2 − ½)τ} e_ρ`).
* Track G1: `half_lt_re`, **`neg_resA_one_sub_half`** (`−resA (1 − ρ/2) = conj (ρ/2 − ½)`).
* `Vendor/Nov05/Hardy.lean`: **`RH.Hardy.hardy_zeta_vendored`** (Hardy's theorem: for every `T` there is `t > T` with
  `ζ(½ + it) = 0`).
* Module 3: `expVec`, `Z_of_outRep_eq`, `isEigen_of_expVec_mem_K`.

## Here

* `re_rate_neg`, **`expVec_eq_resVec`**: for `Re ρ < 1` the exponential vector of the rate `μ = conj(ρ/2 − ½)` is the resonance
  vector `e_ρ` of `Resonances.lean` (`½ − μ̄ = 1 − ρ/2`).
* **`Z_resVec_of_general`**: `Z_of_outRep_eq` with `C = 1`, `s₀ = 1 − ρ/2` gives exactly the statement of `Z_resVec`.
* **`exists_isEigen_hardy`**: for every `T` there is `t > T` such that `−¼ − it/2` is an eigenvalue of the surface's semigroup.
  So the hypothesis of `eigen_exp` is met, unconditionally and for eigenvalues of unbounded imaginary part: Hardy's zeros on
  the critical line are eigenvalues on `Re μ = −¼`.

## What is not here

That these are all the eigenvalues (step 3, Track H2, and the assembly).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH1

open Complex
open scoped ComplexConjugate

open RH.WaveSystem.TrackF2 (En outRep)
open RH.WaveSystem.TrackG2 (surface)

theorem re_rate_neg {ρ : ℂ} (h1 : ρ.re < 1) : (conj (ρ / 2 - 1 / 2)).re < 0 := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e : (conj (ρ / 2 - 1 / 2)).re = ρ.re / 2 - 1 / 2 := by simp [h2]
  rw [e]
  linarith

theorem half_sub_conj_rate (ρ : ℂ) : 1 / 2 - conj (conj (ρ / 2 - 1 / 2)) = 1 - ρ / 2 := by
  rw [Complex.conj_conj]
  ring

theorem resL_congr {a b : ℂ} (pa : 1 / 2 < a.re) (pb : 1 / 2 < b.re) (h : a = b) :
    TrackG1.resL a pa = TrackG1.resL b pb := by
  subst h
  rfl

/-- **The exponential vector of the rate `conj(ρ/2 − ½)` is the resonance vector `e_ρ`.** -/
theorem expVec_eq_resVec {ρ : ℂ} (h1 : ρ.re < 1) : expVec (re_rate_neg h1) = RH.WaveSystem.resVec h1 := by
  unfold expVec RH.WaveSystem.resVec
  rw [resL_congr _ (TrackG1.half_lt_re h1) (half_sub_conj_rate ρ)]

/-- **`Z_of_outRep_eq` contains `Z_resVec`**: the same statement, from the general converse. -/
theorem Z_resVec_of_general {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    surface.Z τ (RH.WaveSystem.resVec h1) = cexp (conj (ρ / 2 - 1 / 2) * τ) • RH.WaveSystem.resVec h1 := by
  have hx : outRep (RH.WaveSystem.resVec h1) = (1 : ℂ) • TrackG1.resL (1 - ρ / 2) (TrackG1.half_lt_re h1) := by
    rw [RH.WaveSystem.resVec, LinearIsometryEquiv.apply_symm_apply, one_smul]
  rw [Z_of_outRep_eq (TrackG1.half_lt_re h1) (RH.WaveSystem.resVec_mem_K hz h0 h1) hx hτ, ← neg_mul,
    TrackG1.neg_resA_one_sub_half]

/-- **Eigenvalues beyond every height** (Hardy's theorem): for every `T` there is `t > T` such that `−¼ − it/2` is an
eigenvalue of the surface's Lax–Phillips semigroup. -/
theorem exists_isEigen_hardy (T : ℝ) : ∃ t : ℝ, T < t ∧ surface.IsEigen (-1 / 4 - t / 2 * I) := by
  obtain ⟨t, ht, hz⟩ := RH.Hardy.hardy_zeta_vendored T
  refine ⟨t, ht, ?_⟩
  have h0 : 0 < (1 / 2 + t * I : ℂ).re := by simp
  have h1 : (1 / 2 + t * I : ℂ).re < 1 := by norm_num
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have hμ : conj ((1 / 2 + t * I : ℂ) / 2 - 1 / 2) = -1 / 4 - t / 2 * I := by
    rw [show (1 / 2 + t * I : ℂ) / 2 - 1 / 2 = -1 / 4 + t / 2 * I by ring, map_add, map_mul, map_div₀, map_div₀,
      Complex.conj_ofReal, Complex.conj_I, map_neg, map_one, h2,
      show (starRingEnd ℂ) (4 : ℂ) = 4 from map_ofNat _ 4]
    ring
  rw [← hμ]
  exact isEigen_of_expVec_mem_K (re_rate_neg h1)
    (by rw [expVec_eq_resVec h1]; exact RH.WaveSystem.resVec_mem_K hz h0 h1)

end RH.WaveSystem.TrackH1
