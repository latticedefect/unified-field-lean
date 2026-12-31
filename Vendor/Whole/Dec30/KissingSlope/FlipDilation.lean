import Vendor.Whole.Dec30.KissingSlope.DilationCharge

/-!
# The flip and the dilation: zero dilation charge is the qubit's "definite in Z, unbiased in X"

Tom, 2026-12-30: "okay so the sphere packing has flow and dilation that should line up with more", "it should be connected
to the modular curve and the qubits, the qubits just frobenius flips and grow here".

The Fourier transform is a flip and the dilation is reversed by it: `𝓕 D = −D 𝓕` for `D = x · ∇ + d/2`
(**`fourier_dil`**, from `fourier_euler_apply`). The golden qubit of `B₂(167)` has the same algebra: its `Z` (the
Frobenius-flip outcome, `RH.MeasurementFrobenius`) and its `X` (the Galois swap) anticommute. Both facts are one lemma:

* **`flip_unbiased`**: if a functional `L` is invariant under a flip `Z` and `X` anticommutes with `Z`, then `L(X v) = 0`
  for every `v` with `Z v = v`. A flip-invariant functional sees nothing of what the flip reverses, on a flip-definite state.
* **`definite_unbiased_from_flip`** (the qubit): `L w = ψ · w`, `Z` symmetric with `Z ψ = ψ`, `ZX + XZ = 0` gives
  `ψ · Xψ = 0`. This is `RH.MeasurementFrobenius.definite_unbiased` with fewer hypotheses: neither `Z² = X² = 1`, nor `Xᵀ = X`,
  nor `ψ · ψ = 1` is needed.
* **`dilation_unbiased`** (the packing): on a self-dual lattice the lattice sum is invariant under the flip
  (`lattice_sum_flip`, Poisson summation), so a function equal to its own transform has `Σ_Λ (D g)(v) = 0`: zero dilation
  charge (`dilation_charge_zero` is this sum split into `Σ Eg + (d/2) Σ g`).

**The modular curve.** On a theta series the dilation `x ↦ e^t x` is the flow up the imaginary axis, `τ = iβ ↦ i e^{2t} β`,
and the flip `𝓕` is `S : τ ↦ −1/τ` (the theta law, `RH.HermiteJoin.twinZ_leech_crossing`, `twinZ_e8_crossing`). The
self-dual scale `β = 1` is `τ = i`, the fixed point of `S` (**`S_fixes_I`**), the elliptic point of order two of the modular
curve. The d/4 law, the kissing law and zero dilation charge are statements at that point.

**Growth.** The Hecke operator `T₂` contains the dilation `τ ↦ 2τ`, the lattice scaled by `√2`; its powers are the qubit's
tower `T_{2^k}`, and one step up is the Galois swap, `T₄ = X T₂ X` (`RH.MeasurementFrobenius.T4_eq_conj`). Leech's kissing
number is the gap between the `T₂` eigenvalues of the Eisenstein vector and of `Δ`, times `2/ζ(−11)`
(`RH.KissingSlope.leech_kissing_zeta`). The reading of the qubit's growth as the discrete dilation flow is a reading.
-/

set_option autoImplicit false

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open FourierTransform

namespace RH.KissingSlope

/-! ## 1. One lemma -/

/-- **A flip-invariant functional sees nothing that the flip reverses, on a flip-definite state**: if `L ∘ Z = L`,
`L(−w) = −L(w)` and `Z X = −X Z`, then `L(X v) = 0` whenever `Z v = v`. -/
theorem flip_unbiased {K V : Type*} [Field K] [CharZero K] (L : V → K) (Z X : V → V) [Neg V]
    (hL : ∀ w, L (Z w) = L w) (hneg : ∀ w, L (-w) = -L w) (hZX : ∀ w, Z (X w) = -X (Z w)) {v : V} (hv : Z v = v) :
    L (X v) = 0 := by
  have h := hL (X v)
  rw [hZX, hv, hneg] at h
  have h2 : (2 : K) * L (X v) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact absurd h0 two_ne_zero
  · exact h0

/-! ## 2. The qubit -/

open Matrix in
/-- **The qubit instance**: for a symmetric `Z` with `Z ψ = ψ` and `X` anticommuting with `Z`, `ψ · Xψ = 0`
(`RH.MeasurementFrobenius.definite_unbiased`, without its involution, symmetry-of-`X` and normalisation hypotheses). -/
theorem definite_unbiased_from_flip {n : Type*} [Fintype n] [DecidableEq n] {Z X : Matrix n n ℝ}
    (hZt : Zᵀ = Z) (hZX : Z * X + X * Z = 0) (ψ : n → ℝ) (hdef : Z.mulVec ψ = ψ) :
    dotProduct ψ (X.mulVec ψ) = 0 := by
  refine flip_unbiased (K := ℝ) (fun w => dotProduct ψ w) (fun w => Z.mulVec w) (fun w => X.mulVec w)
    (fun w => ?_) (fun w => dotProduct_neg ψ w) (fun w => ?_) hdef
  · show dotProduct ψ (Z.mulVec w) = dotProduct ψ w
    rw [dotProduct_mulVec, ← mulVec_transpose, hZt, hdef]
  · show Z.mulVec (X.mulVec w) = -X.mulVec (Z.mulVec w)
    rw [mulVec_mulVec, mulVec_mulVec, eq_neg_of_add_eq_zero_left hZX, neg_mulVec]

/-! ## 3. The packing -/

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
  simp [dil, fourier_euler_apply] <;> ring

/-- **The lattice sum is invariant under the flip** on a self-dual lattice: `Σ_Λ 𝓕g = Σ_Λ g` (Poisson summation,
`covolume_eq_one_of_dual`, `tsum_dual_self`). -/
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

end Packing

/-! ## 4. The modular curve -/

/-- **The self-dual point is the fixed point of `S`**: `S · i = i` on the upper half-plane. -/
theorem S_fixes_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  simp [UpperHalfPlane.coe_I]

end RH.KissingSlope
