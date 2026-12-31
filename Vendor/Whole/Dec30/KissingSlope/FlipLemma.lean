import Mathlib
import Vendor.Whole.Dec30.MeasurementFrobenius.Uncertainty
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.ThetaTransform

/-!
# The flip lemma: a flip-invariant functional does not see the flip-odd part

Tom, 2026-12-30: "it should be connected to the modular curve and the qubits, the qubits just frobenius flips and grow
here", "make sure the entire tree".

**What the tree had, used by name.** The Frobenius-flip lemma `RH.Thesis.Ricci.inner_fixed_odd` (`Vendor/Oct31/FixedOdd.lean`):
for a self-adjoint involution `W` (Fricke = Atkin–Lehner = the Frobenius flip on supersingular classes), every `W`-fixed
vector is orthogonal to every `W`-odd vector; with its instances `RH.BrandtTower.ip_fixed_odd`, `odd_vanishes_at_fixed`,
`RH.HornWick.Shed.Level.odd_vanishes_at_shed`, `RH.LocalWeil.pen_frickeOdd_nonneg`, and `odd_preserved` (an evolution
commuting with `W` keeps parity). The golden qubit of `B₂(167)` (`RH.MeasurementFrobenius`): its `Z` (`gZ`, the `−1` plane of
the Frobenius flip at 167) and `X` (`gX`, the Galois swap) with `Z_anticomm_X`, and `definite_unbiased`,
`golden_energy_unbiased`. The port's theta `S`-law `thetaSeries_transform_S`, whose Fourier step is inline.

**Here.**
* **`odd_unseen`**: the functional form of `inner_fixed_odd`: if `L ∘ Z = L` and `L(−w) = −L(w)`, then `L u = 0` for every
  `Z`-odd `u` (for `L = ⟪x, ·⟫` with `W x = x` and `W` self-adjoint this is `inner_fixed_odd`).
* **`anticomm_fixed_odd`**: the one new step: an operator the flip reverses (`Z X = −X Z`) sends `Z`-fixed vectors to `Z`-odd
  ones. **`flip_unbiased`**: the two together: `L(X v) = 0` for `Z v = v`.
* The qubit: **`definite_unbiased_from_flip`** (`definite_unbiased` with only `Zᵀ = Z` and the anticommutation),
  **`golden_definite`** (`gZ` fixes the golden eigenvector `(φ, −1)`), **`golden_energy_unbiased_from_flip`**
  (`golden_energy_unbiased` as an instance).
* The modular curve: **`fourier_flip_is_S`**: the Fourier transform acts on the Gaussian family `e^{πiτ‖x‖²}` as `S`:
  `𝓕[e^{πi(−1/τ)‖x‖²}] = (τ/i)^{n/2} e^{πiτ‖x‖²}`, the Fourier step of `thetaSeries_transform_S` as a named theorem. So the
  Fourier flip is `S : τ ↦ −1/τ` with the weight factor `(τ/i)^{n/2}`.

**Triviality check.** `odd_unseen` and `anticomm_fixed_odd` are two-line lemmas (`2L = 0`; `Z X v = −X Z v = −X v`); the
content is in the instances: that the golden qubit's `Z`, `X` and eigenvector, and (in `FlipDilation.lean`) the Fourier flip,
the dilation and the Poisson lattice sum, satisfy them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KissingSlope

/-! ## 1. The lemma -/

/-- **A flip-invariant functional vanishes on flip-odd vectors** (the functional form of `RH.Thesis.Ricci.inner_fixed_odd`). -/
theorem odd_unseen {K V : Type*} [Field K] [CharZero K] [Neg V] (L : V → K) (Z : V → V)
    (hL : ∀ w, L (Z w) = L w) (hneg : ∀ w, L (-w) = -L w) {u : V} (hu : Z u = -u) : L u = 0 := by
  have h := hL u
  rw [hu, hneg] at h
  have h2 : (2 : K) * L u = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact absurd h0 two_ne_zero
  · exact h0

/-- **An operator the flip reverses sends flip-fixed vectors to flip-odd ones**: `Z X = −X Z`, `Z v = v` give
`Z (X v) = −X v`. -/
theorem anticomm_fixed_odd {V : Type*} [Neg V] (Z X : V → V) (hZX : ∀ w, Z (X w) = -X (Z w)) {v : V} (hv : Z v = v) :
    Z (X v) = -X v := by
  rw [hZX, hv]

/-- **A flip-invariant functional sees nothing that the flip reverses, on a flip-fixed state**: `L(X v) = 0` whenever
`Z v = v` (`odd_unseen` after `anticomm_fixed_odd`). -/
theorem flip_unbiased {K V : Type*} [Field K] [CharZero K] [Neg V] (L : V → K) (Z X : V → V)
    (hL : ∀ w, L (Z w) = L w) (hneg : ∀ w, L (-w) = -L w) (hZX : ∀ w, Z (X w) = -X (Z w)) {v : V} (hv : Z v = v) :
    L (X v) = 0 :=
  odd_unseen L Z hL hneg (anticomm_fixed_odd Z X hZX hv)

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

/-- **The golden qubit's `Z` fixes the golden eigenvector** `(φ, −1)`: `(2A + 1)(φ, −1) = √5 (φ, −1)`. -/
theorem golden_definite : RH.MeasurementFrobenius.gZ.mulVec RH.MeasurementFrobenius.goldVec =
    RH.MeasurementFrobenius.goldVec := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 5 ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [RH.MeasurementFrobenius.gZ, RH.MeasurementFrobenius.gZc, RH.MeasurementFrobenius.gM,
      RH.MeasurementFrobenius.goldVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.goldenRatio] <;>
    field_simp <;>
    nlinarith [h5, Real.sqrt_nonneg 5]

/-- **`golden_energy_unbiased` as an instance of the flip lemma**: the golden eigenvector of `B₂(167)`, fixed by the qubit's
`Z`, has `⟨X⟩ = 0` for the Galois swap `X`. -/
theorem golden_energy_unbiased_from_flip :
    dotProduct RH.MeasurementFrobenius.goldVec (RH.MeasurementFrobenius.gX.mulVec RH.MeasurementFrobenius.goldVec) = 0 :=
  definite_unbiased_from_flip RH.MeasurementFrobenius.gZ_transpose RH.MeasurementFrobenius.Z_anticomm_X _ golden_definite

/-! ## 3. The modular curve: the Fourier flip is `S` on the Gaussian family -/

section ModularS

open scoped FourierTransform SchwartzMap
open Complex

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **The Fourier flip is `S`**: `𝓕[e^{πi(−1/τ)‖x‖²}](ξ) = (τ/i)^{n/2} e^{πiτ‖ξ‖²}`, i.e. the Fourier transform carries the
Gaussian of parameter `S · τ = −1/τ` to `(τ/i)^{n/2}` times the Gaussian of parameter `τ` (the Fourier step of the port's
`thetaSeries_transform_S`, named). -/
theorem fourier_flip_is_S {τ : ℂ} (hτ : 0 < τ.im) (ξ : ℝⁿ) :
    𝓕 (SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel (n := n) (-1 / τ)
        (SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.neg_one_div_im_pos hτ)) ξ =
      (τ / Complex.I) ^ ((n : ℂ) / 2) *
        SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel (n := n) τ hτ ξ := by
  set f : 𝓢(ℝⁿ, ℂ) := SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel (n := n) (-1 / τ)
    (SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.neg_one_div_im_pos hτ) with hfdef
  have hτ₁ : 0 < (-1 / τ).im := SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.neg_one_div_im_pos hτ
  rw [SchwartzMap.fourier_coe, SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel_apply]
  let τ₁ : ℂ := -1 / τ
  let b : ℂ := (Real.pi : ℂ) * (-Complex.I * τ₁)
  have hτ0 : τ ≠ 0 := by
    intro hτ0
    have hτ' := hτ
    simp [hτ0] at hτ'
  have hb' : b = (Real.pi : ℂ) * (Complex.I / τ) := by
    simp [b, τ₁, div_eq_mul_inv, mul_left_comm, mul_comm]
  have hb : 0 < b.re := by
    have : b.re = Real.pi * τ₁.im := by
      simp [b, τ₁, mul_left_comm, mul_comm]
    nlinarith [this, Real.pi_pos, hτ₁]
  have hgauss :
      𝓕 (fun x : ℝⁿ => Complex.exp (-b * ‖x‖ ^ 2)) ξ =
        (Real.pi / b) ^ (Module.finrank ℝ ℝⁿ / 2 : ℂ) * Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
    simpa using (fourier_gaussian_innerProductSpace (V := ℝⁿ) hb ξ)
  have hf : (fun x : ℝⁿ => f x) = fun x : ℝⁿ => Complex.exp (-b * ‖x‖ ^ 2) := by
    funext x
    simp [f, SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel_apply, τ₁, b, mul_assoc,
      mul_left_comm, mul_comm]
  have hπb : (Real.pi : ℂ) / b = τ / Complex.I := by
    calc
      (Real.pi : ℂ) / b = (Real.pi : ℂ) / ((Real.pi : ℂ) * (Complex.I / τ)) := by simp [hb']
      _ = 1 / (Complex.I / τ) := by field_simp [Real.pi_ne_zero]
      _ = τ / Complex.I := by field_simp [hτ0, Complex.I_ne_zero]
  have hexp : (-((Real.pi : ℂ) ^ 2) / b) = (Real.pi : ℂ) * Complex.I * τ := by
    calc
      -((Real.pi : ℂ) ^ 2) / b = -((Real.pi : ℂ) ^ 2) / ((Real.pi : ℂ) * (Complex.I / τ)) := by simp [hb']
      _ = -((Real.pi : ℂ)) / (Complex.I / τ) := by field_simp [Real.pi_ne_zero]
      _ = (Real.pi : ℂ) * Complex.I * τ := by
        field_simp [hτ0, Complex.I_ne_zero]
        ring_nf
        simp [Complex.I_sq]
  calc
    (𝓕 (fun x : ℝⁿ => f x) ξ)
        = (Real.pi / b) ^ ((Module.finrank ℝ ℝⁿ : ℂ) / 2) * Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
          simpa [hf] using hgauss
    _ = (Real.pi / b) ^ ((n : ℂ) / 2) * Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
          rw [finrank_euclideanSpace_fin]
    _ = ((τ / Complex.I) ^ ((n : ℂ) / 2)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hπb]
          have harg :
              (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) = (Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
            set X : ℂ := ((‖ξ‖ ^ 2 : ℝ) : ℂ)
            calc
              (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) = (-((Real.pi : ℂ) ^ 2) / b) * X := by
                simp [X, div_eq_mul_inv, mul_assoc, mul_comm]
              _ = ((Real.pi : ℂ) * Complex.I * τ) * X := by
                simpa [mul_assoc] using congrArg (fun z : ℂ => z * X) hexp
              _ = (Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
                simp [X, mul_assoc]
          exact ext (congrArg re (congrArg (HMul.hMul ((τ / I) ^ ((n : ℂ) / 2))) (congrArg cexp harg)))
            (congrArg im (congrArg (HMul.hMul ((τ / I) ^ ((n : ℂ) / 2))) (congrArg cexp harg)))

end ModularS

end RH.KissingSlope
