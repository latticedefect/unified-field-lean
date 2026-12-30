import Vendor.Whole.Dec30.WaveSystem.TrackD2.Parseval
import Vendor.Whole.Dec30.WaveSystem.TrackD2.Contour

/-!
# Layer 2c, Track D2, stage 4: the line form is the Eisenstein transform's Gram form

**Tree hits used by name.**
* `RH.WaveSystem.ipLine`, `RH.WaveSystem.eisT` (`WaveSystem/Profile.lean`).
* `parseval_half` (`TrackD2/Parseval.lean`): the first term of `ipLine` on the line `½`.
* `contour`, `integrable_Ff_line`, `conj_hhat_sub`, `Ff`, `Gf` (`TrackD2/Contour.lean`), `phiT_of_ne`, `norm_phiT_line`
  (`TrackD2/PhiStrip.lean`): the second term moved to the line `½` past the pole at `1`.
* `RH.Paths.Scattering.phi_conj_vendored` (`φ(s̄) = conj φ(s)`), `norm_phi_critical_vendored` (`|φ(½ + it)| = 1`)
  (`Vendor/Nov01/Scattering.lean`): the symmetrisation `t ↔ −t`.
* `integrable_hhat_line`, `norm_hhat_le` (`TrackD2/Transform.lean`).

**Here.**
* **`eisT_mul_conj`**: `eisT_h(t) conj eisT_g(t) = P₁(t) + P₁(−t) + P₂(t) + P₂(−t)` with
  `P₁(t) = ĥ_h(½+it) conj ĥ_g(½+it)`, `P₂(t) = φ(½+it) ĥ_h(½+it) conj ĥ_g(½−it)` (uses `conj φ(½ − it) = φ(½ + it)` and
  `|φ(½ − it)| = 1`).
* **`ipLine_eq`**: for `σ > 1`, `ipLine g h σ = (3/π) ĥ_h(1) conj ĥ_g(1) + (1/4π) ∫ eisT_h(t) conj eisT_g(t) dt`.
* **`ipLine_self`**: `ipLine h h σ = (3/π)‖ĥ_h(1)‖² + (1/4π) ∫ ‖eisT_h(t)‖² dt`; **`ipLine_self_im`**,
  **`ipLine_self_re_nonneg`**: it is real and nonnegative.

**What it teaches.** The line form is a sum of two positive pieces: the residue at `s = 1` (the constant function, weight
`3/π = 1/vol`) and the critical-line integral of `|eisT|²`. The Eisenstein transform `t ↦ ½ eisT(t)` is therefore an isometry
from the pseudo-Eisenstein span, minus the constants, into `L²(ℝ, dt/2π)`; the scattering function enters only through the
facts that it has one simple pole right of the line and modulus one on it.

**What is not here.** The automorphic side (`⟪Ψ_g, Ψ_h⟫ = ½ ipLine g h σ`, Track D1) and the assembly into the
spectral decomposition of the even continuous subspace (step 5 of the plan).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD2

open Complex MeasureTheory RH.Paths.Scattering
open scoped ComplexConjugate Real

/-- `P₁(t) = ĥ_h(½+it) conj ĥ_g(½+it)`. -/
def P1 (g h : Profile) (t : ℝ) : ℂ := hhat h (1 / 2 + t * I) * conj (hhat g (1 / 2 + t * I))

/-- `P₂(t) = φ(½+it) ĥ_h(½+it) conj ĥ_g(½−it)`. -/
def P2 (g h : Profile) (t : ℝ) : ℂ := phi (1 / 2 + t * I) * hhat h (1 / 2 + t * I) * conj (hhat g (1 / 2 - t * I))

/-- **The Gram density on the line is the symmetrised sum**:
`eisT_h(t) conj eisT_g(t) = P₁(t) + P₁(−t) + P₂(t) + P₂(−t)`. -/
theorem eisT_mul_conj (g h : Profile) (t : ℝ) :
    eisT h t * conj (eisT g t) = P1 g h t + P1 g h (-t) + P2 g h t + P2 g h (-t) := by
  have hm : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = 1 / 2 - t * I := by push_cast; ring
  have hp : (1 / 2 : ℂ) - ((-t : ℝ) : ℂ) * I = 1 / 2 + t * I := by push_cast; ring
  have hconj : conj (phi (1 / 2 - t * I)) = phi (1 / 2 + t * I) := by
    rw [← phi_conj_vendored]
    congr 1
    apply Complex.ext <;> simp
  have hnorm : phi (1 / 2 - t * I) * phi (1 / 2 + t * I) = 1 := by
    rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hm, norm_phi_critical_vendored]
    simp
  unfold eisT P1 P2
  rw [hm, hp]
  simp only [map_add, map_mul]
  rw [hconj]
  linear_combination (hhat h (1 / 2 - t * I) * conj (hhat g (1 / 2 - t * I))) * hnorm

theorem integrable_P1 (g h : Profile) : Integrable (P1 g h) := by
  obtain ⟨C, hC0, hC⟩ := norm_hhat_le g (1 / 2) (1 / 2)
  have ehalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have hih : Integrable fun t : ℝ => hhat h (1 / 2 + t * I) := by
    simpa [ehalf] using integrable_hhat_line h (1 / 2)
  have hcg : Continuous fun t : ℝ => conj (hhat g (1 / 2 + t * I)) :=
    continuous_conj.comp ((differentiable_hhat g).continuous.comp (by fun_prop))
  have hc : Continuous (P1 g h) := ((differentiable_hhat h).continuous.comp (by fun_prop)).mul hcg
  refine (hih.norm.const_mul C).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hb := hC (1 / 2) ⟨le_rfl, le_rfl⟩ t
  rw [ehalf] at hb
  have hb' : ‖hhat g (1 / 2 + t * I)‖ ≤ C := hb.trans (div_le_self hC0 (by nlinarith [sq_nonneg t]))
  rw [P1, norm_mul, RCLike.norm_conj, mul_comm C]
  exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _)

/-- `P₂` is a.e. the integrand `Ff` on the line `½` (they differ only at `t = 0`). -/
theorem P2_ae_eq (g h : Profile) : P2 g h =ᵐ[volume] fun y : ℝ => Ff g h (((1 / 2 : ℝ) : ℂ) + y * I) := by
  have ehalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with t ht
  have hne : (1 / 2 : ℂ) + t * I ≠ 1 / 2 := by
    intro h0
    apply ht
    have := congrArg Complex.im h0
    simpa using this
  have hc := conj_hhat_sub g (1 / 2) t
  rw [ehalf] at hc
  rw [P2, ehalf, hc, Ff, Gf, phiT_of_ne hne]
  ring

theorem integrable_P2 (g h : Profile) : Integrable (P2 g h) := by
  have ehalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have hI := integrable_Ff_line g h (c := 1 / 2) le_rfl (by norm_num) (B := 1)
    (fun y => by rw [ehalf, norm_phiT_line])
  exact hI.congr (P2_ae_eq g h).symm

/-- **The line form on the critical line**: for `σ > 1`,
`ipLine g h σ = (3/π) ĥ_h(1) conj ĥ_g(1) + (1/4π) ∫ eisT_h(t) conj eisT_g(t) dt`. -/
theorem ipLine_eq (g h : Profile) {σ : ℝ} (hσ : 1 < σ) :
    ipLine g h σ = (3 / π : ℂ) * hhat h 1 * conj (hhat g 1) +
      (1 / (4 * π) : ℂ) * ∫ t : ℝ, eisT h t * conj (eisT g t) := by
  have i1 := integrable_P1 g h
  have i2 := integrable_P2 g h
  have i1n : Integrable fun t : ℝ => P1 g h (-t) := i1.comp_neg
  have i2n : Integrable fun t : ℝ => P2 g h (-t) := i2.comp_neg
  have hsum : ∫ t : ℝ, eisT h t * conj (eisT g t) = 2 * (∫ t : ℝ, P1 g h t) + 2 * ∫ t : ℝ, P2 g h t := by
    simp_rw [eisT_mul_conj]
    have e1 : ∫ t : ℝ, P1 g h t + P1 g h (-t) + P2 g h t + P2 g h (-t) =
        (∫ t : ℝ, P1 g h t + P1 g h (-t) + P2 g h t) + ∫ t : ℝ, P2 g h (-t) :=
      integral_add ((i1.add i1n).add i2) i2n
    have e2 : ∫ t : ℝ, P1 g h t + P1 g h (-t) + P2 g h t =
        (∫ t : ℝ, P1 g h t + P1 g h (-t)) + ∫ t : ℝ, P2 g h t :=
      integral_add (i1.add i1n) i2
    have e3 : ∫ t : ℝ, P1 g h t + P1 g h (-t) = (∫ t : ℝ, P1 g h t) + ∫ t : ℝ, P1 g h (-t) :=
      integral_add i1 i1n
    rw [e1, e2, e3, integral_neg_eq_self (P1 g h), integral_neg_eq_self (P2 g h)]
    ring
  have hpar : ∫ u : ℝ, conj (g.k u) * h.k u * (Real.exp (-u) : ℂ) = (1 / (2 * π) : ℂ) * ∫ t : ℝ, P1 g h t :=
    parseval_half g h
  have hcon : ∫ t : ℝ, phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) * conj (hhat g ((σ : ℂ) - t * I)) =
      2 * π * (3 / π * hhat h 1 * conj (hhat g 1)) + ∫ t : ℝ, P2 g h t := contour g h hσ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold ipLine
  rw [hpar, hcon, hsum]
  field_simp
  ring

/-- **The line form of a profile with itself**: `(3/π)‖ĥ(1)‖² + (1/4π) ∫ ‖eisT(t)‖² dt`. -/
theorem ipLine_self (h : Profile) {σ : ℝ} (hσ : 1 < σ) :
    ipLine h h σ = (3 / π : ℂ) * ((‖hhat h 1‖ ^ 2 : ℝ) : ℂ) +
      (1 / (4 * π) : ℂ) * ((∫ t : ℝ, ‖eisT h t‖ ^ 2 : ℝ) : ℂ) := by
  rw [ipLine_eq h h hσ, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal.symm]
  congr 3
  ext t
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- It is real ... -/
theorem ipLine_self_im (h : Profile) {σ : ℝ} (hσ : 1 < σ) : (ipLine h h σ).im = 0 := by
  rw [ipLine_self h hσ]
  simp only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero]
  have e1 : (3 / π : ℂ) = ((3 / π : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 / (4 * π) : ℂ) = ((1 / (4 * π) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, ofReal_im, ofReal_im]
  ring

/-- ... and nonnegative. -/
theorem ipLine_self_re_nonneg (h : Profile) {σ : ℝ} (hσ : 1 < σ) : 0 ≤ (ipLine h h σ).re := by
  rw [ipLine_self h hσ]
  have e1 : (3 / π : ℂ) = ((3 / π : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 / (4 * π) : ℂ) = ((1 / (4 * π) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, ← ofReal_mul, ← ofReal_mul, ← ofReal_add, ofReal_re]
  have hI : 0 ≤ ∫ t : ℝ, ‖eisT h t‖ ^ 2 := integral_nonneg fun t => sq_nonneg _
  positivity

end RH.WaveSystem.TrackD2
