import Vendor.Whole.Dec30.KissingSlope.DilationCharge
import Vendor.Whole.Dec30.KissingSlope.FlipLemma

/-!
# The flip and the dilation: zero dilation charge is the flip lemma

Tom, 2026-12-30: "okay so the sphere packing has flow and dilation that should line up with more", "it should be connected
to the modular curve and the qubits, the qubits just frobenius flips and grow here".

The Fourier transform reverses the dilation: `𝓕 D = −D 𝓕` for `D = x · ∇ + d/2` (**`fourier_dil`**, from
`fourier_euler_apply`). `𝓕` has order 4 (it is an involution on even functions); the flip lemma does not need an involution. The
golden qubit of `B₂(167)` has the same algebra: its `Z` (the golden block's energy, centred and normalised; the golden plane is the
`−1` outcome of the Frobenius flip at 167) and its `X` (the Galois swap) anticommute (`RH.MeasurementFrobenius.Z_anticomm_X`). Both
are instances of `flip_unbiased` (`FlipLemma.lean`), the functional form of the tree's `inner_fixed_odd_vendored`.

* **`lattice_sum_flip`**: on a self-dual lattice the lattice sum is invariant under `𝓕`, `Σ_Λ 𝓕g = Σ_Λ g` (the port's
  `SPPort.SchwartzMap.PoissonSummation_Lattices` at `v = 0`, with `covolume_eq_one_of_dual` and `tsum_dual_self`; the rank-24 case
  for even unimodular lattices is inline in `phantom_eq_of`, `Leech.lean`). Same as, in real parts on any lattice with its covolume
  and dual: `RH.EnergyLP.tsum_re_eq_dual` (`Vendor/Whole/Dec30/EnergyLP/Universal.lean:79`).
* **`dilation_unbiased`**: so a function equal to its own transform has `Σ_Λ (D g)(v) = 0` (`flip_unbiased` with `L` the lattice
  sum, `Z = 𝓕`, `X = D`).
* **`tsum_dil_split`**, **`dilation_charge_zero_from_flip`**: the sum splits as `Σ Eg + (d/2) Σ g`, so `dilation_unbiased` has the
  statement of `dilation_charge_zero` (`DilationCharge.lean`). This is a second proof by the flip route; it uses the same two
  ingredients, Poisson summation and `fourier_euler_apply`, so it repackages that proof rather than replacing it.
* **`gaussianS_eq_gauss_I`** (by definition: both are the port's `thetaKernel` at `i`), **`fourier_gaussianS_from_S`** (a second
  proof of `fourier_gaussianS`): the Gaussian `e^{−π‖x‖²}` of the `d/4` law is the Gaussian of the point `i` of `ℍ`, and its
  self-duality is `S · i = i` (`fourier_gauss_I`).

**The modular curve** (`RH.BerryKeating.Modular`, through `packing_modular_dictionary` in `FlipLemma.lean`). Dilating space by `eᵗ`
is the modular dilation `D_{2t}` (on the imaginary axis, a translation along the geodesic); `𝓕` is `S` with the weight
`(τ/i)^{d/2}`; the self-dual scale is `τ = i`, the fixed point of `S` and the elliptic point of order two. The `d/2` in `D` is what
cancels that weight: on the self-dual Gaussian's orbit `𝓕` reverses the unitary dilation flow exactly, `𝓕 U_t = U_{−t} 𝓕`
(`fourier_reverses_flow`), which is `S D_{2t} = D_{−2t} S` carried to the Gaussians (the law on every function is the tree's Fourier
transform of a dilation, `fourier_schwartzDilation_apply`, `fourier_dilate_apply`, `RH.BerryKeating.Heisenberg.fhat_dilate`). `fourier_dil` is the infinitesimal statement on
all Schwartz functions; it is proved here from `fourier_euler_apply`, not from the group form. *Reading:* the `d/4` law is
`neumann_at_I` for `(Im τ)^{d/4}|Θ_Λ|`; for a general Fourier-even `g`, zero dilation charge is evenness of `s^{d/2} Σ_Λ g(s v)` under
`s ↦ 1/s`, on the scale line, not a function on `ℍ`.

**Growth (a reading).** The golden qubit grows by Hecke's recursion `T_{2^{k+1}} = T₂ T_{2^k} − 2 T_{2^{k−1}}`
(`RH.MeasurementFrobenius.heckePowM`), and one step up is the Galois swap, `T₄ = X T₂ X` (`T4_eq_conj`); that `T₂` acts on the
two-dimensional golden block of `B₂(167)`. Leech's `T₂` acts on weight-12 forms, where the kissing number is the gap between the
eigenvalues of the Eisenstein vector and of `Δ`, times `2/ζ(−11)` (`leech_kissing_zeta`, `SlopeArithmetic.lean`). Both `T₂` contain
the dilation `τ ↦ 2τ`, a step of `log 2` along the geodesic; reading the qubit's growth as the discrete dilation flow is a reading,
not a theorem here.

**Triviality check.** `lattice_sum_flip` is Poisson summation at a self-dual lattice and `fourier_dil` is `fourier_euler_apply` plus
linearity; the content is that the lattice sum, `𝓕` and `D` meet the flip lemma's hypotheses, so the qubit's "definite in `Z`,
unbiased in `X`" and the packing's zero dilation charge are two instances of one lemma. The hypotheses are met non-vacuously: the
Gaussian on `E₈` or Leech satisfies those of `dilation_unbiased`.
-/

set_option autoImplicit false

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open FourierTransform

namespace RH.KissingSlope

/-! ## The packing -/

section Packing

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- The dilation generator `D = x · ∇ + d/2` on Schwartz functions. -/
def dil (g : 𝓢(ℝᵈ, ℂ)) : 𝓢(ℝᵈ, ℂ) := euler g + ((d : ℂ) / 2) • g

/-- **The Fourier transform reverses dilation**: `𝓕 (D g) = −D (𝓕 g)` (`fourier_euler_apply`). -/
theorem fourier_dil (g : 𝓢(ℝᵈ, ℂ)) : 𝓕 (dil g) = -dil (𝓕 g) := by
  have h1 : 𝓕 (dil g) = 𝓕 (euler g) + ((d : ℂ) / 2) • 𝓕 g := by
    rw [show 𝓕 (dil g) = FourierTransform.fourierCLE ℂ (SchwartzMap ℝᵈ ℂ) (dil g) from
      (FourierTransform.fourierCLE_apply _).symm, dil, map_add, map_smul, FourierTransform.fourierCLE_apply,
      FourierTransform.fourierCLE_apply]
  rw [h1]
  ext ξ
  simp [dil, fourier_euler_apply]
  ring

/-- **The lattice sum is invariant under the flip** on a self-dual lattice: `Σ_Λ 𝓕g = Σ_Λ g` (the port's
`SPPort.SchwartzMap.PoissonSummation_Lattices` at `v = 0`, `covolume_eq_one_of_dual`, `tsum_dual_self`). -/
theorem lattice_sum_flip (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hdual : SPPort.SchwartzMap.dualLattice (d := d) Λ = Λ) (g : 𝓢(ℝᵈ, ℂ)) :
    ∑' v : Λ, 𝓕 g v = ∑' v : Λ, g v := by
  have hP := SPPort.SchwartzMap.PoissonSummation_Lattices Λ g 0
  have hexp : ∀ m : SPPort.SchwartzMap.dualLattice (d := d) Λ, 𝓕 ⇑g m *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : ℝᵈ), (m : ℝᵈ)⟫_[ℝ]) = 𝓕 g m := by
    intro m
    rw [← SchwartzMap.fourier_coe]
    simp
  simp only [zero_add] at hP
  rw [tsum_congr hexp, covolume_eq_one_of_dual Λ hdual, tsum_dual_self Λ hdual (fun x => 𝓕 g x)] at hP
  rw [hP]
  simp

/-- **Zero dilation charge as the flip lemma**: on a self-dual lattice, `𝓕g = g` gives `Σ_Λ (D g)(v) = 0`
(`flip_unbiased` with the lattice sum, the flip `𝓕` and the dilation `D`). -/
theorem dilation_unbiased (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hdual : SPPort.SchwartzMap.dualLattice (d := d) Λ = Λ) (g : 𝓢(ℝᵈ, ℂ)) (hg : 𝓕 g = g) :
    ∑' v : Λ, dil g v = 0 :=
  flip_unbiased (K := ℂ) (fun h : 𝓢(ℝᵈ, ℂ) => ∑' v : Λ, h v) (fun h => 𝓕 h) dil
    (fun h => lattice_sum_flip Λ hdual h) (fun h => by simp [tsum_neg]) (fun h => fourier_dil h) hg

/-- **The lattice sum of `D g` splits** into `Σ Eg + (d/2) Σ g` (summability: the port's `summable_lattice_translate`). -/
theorem tsum_dil_split (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] (g : 𝓢(ℝᵈ, ℂ)) :
    ∑' v : Λ, dil g v = ∑' v : Λ, euler g v + ((d : ℂ) / 2) * ∑' v : Λ, g v := by
  have hs1 : Summable fun v : Λ => g v := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate Λ g 0
  have hs2 : Summable fun v : Λ => euler g v := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate Λ (euler g) 0
  have hpt : ∀ v : Λ, dil g v = euler g v + ((d : ℂ) / 2) * g v := fun v => by
    simp [dil, smul_eq_mul]
  rw [tsum_congr hpt, hs2.tsum_add (hs1.mul_left _), tsum_mul_left]

/-- **Zero dilation charge as an instance of the flip lemma**: the statement of `dilation_charge_zero`, from
`dilation_unbiased` and `tsum_dil_split` (a second proof, by the flip route). -/
theorem dilation_charge_zero_from_flip (Λ : Submodule ℤ ℝᵈ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hdual : SPPort.SchwartzMap.dualLattice (d := d) Λ = Λ) (g : 𝓢(ℝᵈ, ℂ)) (hg : 𝓕 g = g) :
    ∑' v : Λ, euler g v + ((d : ℂ) / 2) * ∑' v : Λ, g v = 0 := by
  rw [← tsum_dil_split Λ g]
  exact dilation_unbiased Λ hdual g hg

/-- **The `d/4` law's Gaussian is the Gaussian of the point `i`**: `gaussianS = gauss i` (by definition: both are the port's
`thetaKernel` at `i`). -/
theorem gaussianS_eq_gauss_I : gaussianS (d := d) = gauss (n := d) UpperHalfPlane.I := by
  ext x
  rw [gauss_apply, UpperHalfPlane.coe_I]
  exact SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel_apply _ _ x

/-- **The self-duality of `e^{−π‖x‖²}` is `S · i = i`**: a second proof of `fourier_gaussianS`, through the modular curve
(`fourier_gauss_I`). -/
theorem fourier_gaussianS_from_S : 𝓕 (gaussianS (d := d)) = gaussianS := by
  rw [gaussianS_eq_gauss_I]
  ext ξ
  exact fourier_gauss_I ξ

end Packing

end RH.KissingSlope
