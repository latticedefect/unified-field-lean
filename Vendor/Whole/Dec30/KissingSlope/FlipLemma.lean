import Mathlib
import Vendor.Oct31.FixedOdd
import Vendor.Nov02.BKModular
import Vendor.Whole.Dec19.HeckeDimension.WidthFour
import Vendor.Whole.Dec30.MeasurementFrobenius.Uncertainty
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.ThetaTransform
import Vendor.Whole.Dec24.ThetaEveryRank.HarmFourierN

/-!
# The flip lemma, the golden qubit, and the packing's Gaussians on the modular curve

Tom, 2026-12-30: "it should be connected to the modular curve and the qubits, the qubits just frobenius flips and grow
here", "make sure the entire tree".

**What the tree had, used by name.**
* The Frobenius-flip lemma `RH.Thesis.Ricci.inner_fixed_odd_vendored` (`Vendor/Oct31/FixedOdd.lean`; `RH.Thesis.Ricci.inner_fixed_odd`
  in `Theorems/`): for a self-adjoint involution `W` (Fricke = Atkin–Lehner = the Frobenius flip on supersingular classes), every
  `W`-fixed vector is orthogonal to every `W`-odd vector. Its instances `RH.BrandtTower.ip_fixed_odd`, `odd_vanishes_at_fixed`,
  `RH.HornWick.Shed.Level.odd_vanishes_at_shed`, `RH.LocalWeil.pen_frickeOdd_nonneg`; its companion
  `RH.Thesis.Ricci.odd_preserved_vendored` (an evolution commuting with `W` keeps parity). The same lemma on the Dirac carrier,
  `RH.ThesisDirac.mean_of_anticomm` at `c = 0`: an observable anticommuting with `H` has zero mean in an eigenstate of nonzero
  energy.
* The golden qubit (`RH.MeasurementFrobenius`). It lives on the golden plane of `B₂(167)`, the `−1` outcome of the Frobenius flip
  at 167 (`frob_minus_space`). Its `Z` is the block's energy, centred and normalised, `gZ = (2A + 1)/√5` (`M_eq`), with outcomes
  `±1` separating `φ⁻¹` from `−φ`; its `X` (`gX`) is the Galois swap; `Z_anticomm_X`, `gZ_transpose`, `definite_unbiased`,
  `golden_energy_unbiased`. In the qubit instance below the flip of the lemma is `gZ`, not the Frobenius flip itself.
* The Fourier transform of the Gaussian kernel at `−1/τ`, the step inside the port's `thetaSeries_transform_S`, named twice in the
  tree: `RH.ThetaEveryRank.Harm.fourier_kernel` and `RH.WittSixteen.RankN.fourier_kernel`. `S` on `ℍ` as `τ ↦ −τ⁻¹`:
  `RH.HeckeDimension.coe_S_smul`.
* The modular curve of Berry–Keating (`RH.BerryKeating.Modular`, `Vendor/Nov02/BKModular.lean`): the modular dilation
  `D_x = diag(e^{x/2}, e^{−x/2})` (`diagMat`) acts on `ℍ` as `τ ↦ eˣ τ` (`diagMat_smul_coe`) and translates the imaginary axis along
  itself by `|x|` (`dilation_is_geodesic_translation_vendored`); `S` reverses it, `S D_x = D_{−x} S` (`S_smul_diagMat_smul`,
  `Sr_conj_diagMat_vendored`); `S` fixes `i` (`S_smul_I`); an `S`-even function has zero slope along the axis at `i`
  (`neumann_at_I`); the Fricke reflection of the throat is `S` and reverses the throat's dilation (`fricke_dictionary_vendored`).

**Here.**
* **`odd_unseen`**: the functional form of `inner_fixed_odd_vendored`: if `L ∘ Z = L` and `L(−w) = −L(w)`, then `L u = 0` for every
  `Z`-odd `u`. **`anticomm_fixed_odd`**: the one new step: an operator the flip reverses (`Z X = −X Z`) sends `Z`-fixed vectors to
  `Z`-odd ones. **`flip_unbiased`**: the two together, `L(X v) = 0` for `Z v = v`. **`flip_unbiased_inner`**: the inner-product
  form, through `inner_fixed_odd_vendored` itself. The flip need not be an involution.
* The qubit: **`definite_unbiased_from_flip`** (`definite_unbiased` with only `Zᵀ = Z` and the anticommutation),
  **`golden_definite`** (`gZ` fixes the golden eigenvector `(φ, −1)`), **`golden_energy_unbiased_from_flip`** (a second proof of
  `golden_energy_unbiased`, as an instance).
* **The dictionary** between the packing's Gaussian family `gauss τ = e^{πiτ‖x‖²}` (`τ ∈ ℍ`) and the modular curve.
  **`gauss_dilate`**: dilating space by `eᵗ` is the modular dilation `D_{2t}`, `τ ↦ e^{2t} τ` (on the imaginary axis, a translation
  by `2|t|` along the geodesic). **`fourier_gauss_S`**: the Fourier transform is `S`, with the weight `(τ/i)^{n/2}`.
  **`fourier_gauss_I`**: at the fixed point `i` of `S` the Gaussian `e^{−π‖x‖²}` is its own transform. **`fourier_reverses_flow`**:
  with the unitary dilation `U_t g(x) = e^{nt/2} g(eᵗ x)`, whose generator is `D = x · ∇ + n/2`, the Fourier transform reverses the
  flow on the self-dual Gaussian with no weight left, `𝓕(U_t g_i) = U_{−t} g_i`: the normaliser `e^{nt/2} = (Im τ)^{n/4}` at
  `τ = D_{2t} · i` cancels the weight of `S`, which is what the `n/2` in `D` does. It is `S D_{2t} = D_{−2t} S` carried to the
  Gaussians, the group form on this orbit of `𝓕 D = −D 𝓕` (`fourier_dil`, `FlipDilation.lean`, which is not derived from it). The
  law itself, `𝓕 U_t = U_{−t} 𝓕` on every function, is in the tree as the Fourier transform of a dilation: in rank `d`,
  `fourier_schwartzDilation_apply` (`Vendor/Whole/Dec24/MetricCodes/SpherePackingRest.lean`) and `fourier_dilate_apply`
  (`Vendor/P2M/Definitions/Def_SpherePacking.lean`); in rank one, Berry–Keating's `RH.BerryKeating.Heisenberg.fhat_dilate`. What is
  new here is the route: on the self-dual Gaussian it is `S` reversing `D_{2t}` on `ℍ`.
  **`packing_modular_dictionary`**: the five together with `S D_t = D_{−t} S`.
* Same idea on the throat: `RH.ThroatNodes.lattice_throat_poisson` (`Vendor/Whole/Dec29/ThroatNodes/LatticeLevels.lean:113`) and
  `RH.ThroatNodes.leech_throat_poisson` (`LeechThroat.lean:124`): the lattice sum of two dilated Gaussians (`dilateN n a`,
  `dilateN n b`) is the integral throat `cosh(a − b)^{−d/2}` times `Θ_Λ` at the point `i/(e^{2a} + e^{2b})` of `ℍ` (`dualPt`), through the
  theta `S`-law: the throat's dilation parameters are a point of the modular curve, as in `gauss_dilate` and `fourier_gauss_S`.
* Notation: `D` (`dil` in `FlipDilation.lean`) is the generator acting on functions; `D_x` (`diagMat`) is the matrix acting on `ℍ`.

**Triviality check.** `odd_unseen` and `anticomm_fixed_odd` are two-line lemmas (`2L = 0`; `Z X v = −X Z v = −X v`); the content is
in the instances: that the golden qubit's `Z`, `X` and eigenvector, and (in `FlipDilation.lean`) the Fourier transform, the
dilation and the Poisson lattice sum, satisfy them. `gauss_dilate` is `(eᵗ‖x‖)² = e^{2t}‖x‖²` read on `ℍ`; `fourier_gauss_S` is the
tree's `fourier_kernel` at the parameter `S · τ`; `fourier_reverses_flow` is `fourier_gauss_S` at `τ = D_{−2t} · i` with
`(e^{−2t})^{n/2} = e^{−nt}`. Their content is the identification of the two pictures, not new analysis.

**Readings (not theorems).** The `d/4` law (`quarter_law`) is `neumann_at_I` for the `S`-even function `(Im τ)^{d/4} |Θ_Λ(τ)|` of a
self-dual lattice, read through this dictionary; the tree proves it from Poisson summation, with no termwise derivative of `Θ_Λ`.
For a general Fourier-even `g`, zero dilation charge (`dilation_charge_zero`) is evenness on the scale line, `s^{d/2} Σ_Λ g(s v)`
under `s ↦ 1/s`, not a function on `ℍ`.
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

/-- **The inner-product form, through the tree's lemma**: for a self-adjoint `W` with `W x = x`, `W v = v`, and `X` reversed by
`W` (`W X = −X W`), `⟪x, X v⟫ = 0` (`anticomm_fixed_odd`, then `RH.Thesis.Ricci.inner_fixed_odd_vendored`). -/
theorem flip_unbiased_inner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (W : E →ₗ[𝕜] E) (hW : ∀ x y, inner 𝕜 (W x) y = inner 𝕜 x (W y)) (X : E → E)
    (hWX : ∀ w, W (X w) = -X (W w)) {x v : E} (hx : W x = x) (hv : W v = v) :
    inner 𝕜 x (X v) = (0 : 𝕜) :=
  RH.Thesis.Ricci.inner_fixed_odd_vendored W hW hx (anticomm_fixed_odd (fun w => W w) X hWX hv)

/-! ## 2. The qubit -/

open Matrix in
/-- **The qubit instance**: for a symmetric `Z` with `Z ψ = ψ` and `X` anticommuting with `Z`, `ψ · Xψ = 0`. This strictly
generalises `RH.MeasurementFrobenius.definite_unbiased`, which adds `Z² = X² = 1`, `Xᵀ = X` and `ψ · ψ = 1`; that theorem
follows. -/
theorem definite_unbiased_from_flip {n : Type*} [Fintype n] [DecidableEq n] {Z X : Matrix n n ℝ}
    (hZt : Zᵀ = Z) (hZX : Z * X + X * Z = 0) (ψ : n → ℝ) (hdef : Z.mulVec ψ = ψ) :
    dotProduct ψ (X.mulVec ψ) = 0 := by
  refine flip_unbiased (K := ℝ) (fun w => dotProduct ψ w) (fun w => Z.mulVec w) (fun w => X.mulVec w)
    (fun w => ?_) (fun w => dotProduct_neg ψ w) (fun w => ?_) hdef
  · show dotProduct ψ (Z.mulVec w) = dotProduct ψ w
    rw [dotProduct_mulVec, ← mulVec_transpose, hZt, hdef]
  · show Z.mulVec (X.mulVec w) = -X.mulVec (Z.mulVec w)
    rw [mulVec_mulVec, mulVec_mulVec, eq_neg_of_add_eq_zero_left hZX, neg_mulVec]

/-- **The golden qubit's `Z` fixes the golden eigenvector** `(φ, −1)`: `gZ = (2A + 1)/√5` (`RH.MeasurementFrobenius.M_eq`),
`A (φ, −1) = φ⁻¹ (φ, −1)` (`RH.MeasurementFrobenius.gAr_goldVec`), and `2φ⁻¹ + 1 = √5`. -/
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

/-- **`golden_energy_unbiased` as an instance of the flip lemma** (a second proof of
`RH.MeasurementFrobenius.golden_energy_unbiased`, by the flip route): the golden eigenvector of `B₂(167)`, fixed by the qubit's
`Z`, has `⟨X⟩ = 0` for the Galois swap `X`. -/
theorem golden_energy_unbiased_from_flip :
    dotProduct RH.MeasurementFrobenius.goldVec (RH.MeasurementFrobenius.gX.mulVec RH.MeasurementFrobenius.goldVec) = 0 :=
  definite_unbiased_from_flip RH.MeasurementFrobenius.gZ_transpose RH.MeasurementFrobenius.Z_anticomm_X _ golden_definite

/-! ## 3. The dictionary: the packing's Gaussian family on the modular curve -/

section Dictionary

open scoped FourierTransform SchwartzMap
open UpperHalfPlane

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- The Gaussian `e^{πiτ‖x‖²}` of a point `τ` of the upper half-plane (the port's `thetaKernel`). -/
abbrev gauss (τ : ℍ) : 𝓢(ℝⁿ, ℂ) :=
  SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel (n := n) (τ : ℂ) τ.im_pos

theorem gauss_apply (τ : ℍ) (x : ℝⁿ) :
    gauss (n := n) τ x = Complex.exp ((Real.pi : ℂ) * Complex.I * (τ : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) :=
  SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel_apply _ _ x

/-- **Dilating space is the modular dilation**: `gauss τ (eᵗ x) = gauss (D_{2t} · τ) x`, where `D_{2t}` (`diagMat`) acts as
`τ ↦ e^{2t} τ`; on the imaginary axis it is the translation by `2|t|` along the geodesic
(`RH.BerryKeating.Modular.dilation_is_geodesic_translation_vendored`). -/
theorem gauss_dilate (τ : ℍ) (t : ℝ) (x : ℝⁿ) :
    gauss (n := n) τ (Real.exp t • x) = gauss (n := n) (RH.BerryKeating.Modular.diagMat (2 * t) • τ) x := by
  rw [gauss_apply, gauss_apply, RH.BerryKeating.Modular.diagMat_smul_coe, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos t)]
  have h2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t by norm_num, Real.exp_nat_mul]
  rw [h2]
  congr 1
  push_cast
  ring

/-- **The Fourier transform is `S`** on the Gaussian family: `𝓕 (gauss (S · τ)) = (τ/i)^{n/2} · gauss τ`
(the tree's `RH.ThetaEveryRank.Harm.fourier_kernel`, with `S · τ = −τ⁻¹`, `RH.HeckeDimension.coe_S_smul`). -/
theorem fourier_gauss_S (τ : ℍ) (ξ : ℝⁿ) :
    𝓕 (gauss (n := n) (ModularGroup.S • τ)) ξ = ((τ : ℂ) / Complex.I) ^ ((n : ℂ) / 2) * gauss (n := n) τ ξ := by
  have h : gauss (n := n) (ModularGroup.S • τ) =
      SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel (n := n) (-1 / (τ : ℂ))
        (SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.neg_one_div_im_pos τ.im_pos) := by
    ext x
    rw [gauss_apply, SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify.thetaKernel_apply,
      RH.HeckeDimension.coe_S_smul, neg_div, one_div]
  rw [h, RH.ThetaEveryRank.Harm.fourier_kernel τ.im_pos ξ, gauss_apply]

/-- **At the fixed point of `S` the Gaussian is its own transform**: `𝓕 (gauss i) = gauss i`, `gauss i = e^{−π‖x‖²}`
(`fourier_gauss_S` at `τ = i`, with `S · i = i`, `RH.BerryKeating.Modular.S_smul_I`). -/
theorem fourier_gauss_I (ξ : ℝⁿ) : 𝓕 (gauss (n := n) UpperHalfPlane.I) ξ = gauss (n := n) UpperHalfPlane.I ξ := by
  have h := fourier_gauss_S (n := n) UpperHalfPlane.I ξ
  rw [RH.BerryKeating.Modular.S_smul_I, UpperHalfPlane.coe_I, div_self Complex.I_ne_zero, Complex.one_cpow,
    one_mul] at h
  exact h

/-- **The Fourier transform reverses the unitary dilation flow on the self-dual Gaussian, with no weight left**: with
`U_t g(x) = e^{nt/2} g(eᵗ x)`, `U_t (gauss i) = e^{nt/2} · gauss (D_{2t} · i)` (`gauss_dilate`), and
`𝓕 (U_t (gauss i)) (ξ) = e^{−nt/2} gauss i (e^{−t} ξ) = (U_{−t} (gauss i)) (ξ)`. The normaliser `e^{nt/2}` cancels the weight
`(τ/i)^{n/2} = e^{−nt}` of `S` at `τ = D_{−2t} · i`; the proof is `S D_{−2t} = D_{2t} S` (`S_smul_diagMat_smul`), `S · i = i`
and `fourier_gauss_S`. A special case of the tree's Fourier transform of a dilation (`fourier_schwartzDilation_apply`,
`fourier_dilate_apply`; in rank one `RH.BerryKeating.Heisenberg.fhat_dilate`), reached here through `S`. -/
theorem fourier_reverses_flow (t : ℝ) (ξ : ℝⁿ) :
    𝓕 (((Real.exp (n * t / 2) : ℝ) : ℂ) •
        gauss (n := n) (RH.BerryKeating.Modular.diagMat (2 * t) • UpperHalfPlane.I)) ξ =
      ((Real.exp (-(n * t / 2)) : ℝ) : ℂ) * gauss (n := n) UpperHalfPlane.I (Real.exp (-t) • ξ) := by
  have hsm : ∀ (c : ℂ) (g : 𝓢(ℝⁿ, ℂ)), 𝓕 (c • g) = c • 𝓕 g := fun c g => by
    rw [show 𝓕 (c • g) = FourierTransform.fourierCLE ℂ (SchwartzMap ℝⁿ ℂ) (c • g) from
      (FourierTransform.fourierCLE_apply _).symm, map_smul, FourierTransform.fourierCLE_apply]
  have hS : ModularGroup.S • (RH.BerryKeating.Modular.diagMat (2 * -t) • UpperHalfPlane.I) =
      RH.BerryKeating.Modular.diagMat (2 * t) • UpperHalfPlane.I := by
    rw [RH.BerryKeating.Modular.S_smul_diagMat_smul, RH.BerryKeating.Modular.S_smul_I,
      show -(2 * -t) = 2 * t by ring]
  have hτc : ((RH.BerryKeating.Modular.diagMat (2 * -t) • UpperHalfPlane.I : ℍ) : ℂ) / Complex.I =
      ((Real.exp (2 * -t) : ℝ) : ℂ) := by
    rw [RH.BerryKeating.Modular.diagMat_smul_coe, UpperHalfPlane.coe_I, mul_div_assoc, div_self Complex.I_ne_zero,
      mul_one]
  have he : Real.exp (n * t / 2) * Real.exp (2 * -t * (n / 2)) = Real.exp (-(n * t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsm, smul_apply, smul_eq_mul, ← hS, fourier_gauss_S, gauss_dilate UpperHalfPlane.I (-t) ξ, hτc,
    show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by simp,
    ← Complex.ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc, ← Complex.ofReal_mul, he]

/-- **The packing–modular dictionary** on the Gaussian family: dilation of space is the modular dilation; the Fourier transform
is `S` with weight `(τ/i)^{n/2}`; `S` reverses the modular dilation (`S D_t = D_{−t} S`); the self-dual Gaussian sits at `S`'s
fixed point `i`; and on its orbit the Fourier transform reverses the unitary dilation flow with no weight left. -/
theorem packing_modular_dictionary (τ : ℍ) (t : ℝ) :
    (∀ x : ℝⁿ, gauss (n := n) τ (Real.exp t • x) = gauss (n := n) (RH.BerryKeating.Modular.diagMat (2 * t) • τ) x) ∧
    (∀ ξ : ℝⁿ, 𝓕 (gauss (n := n) (ModularGroup.S • τ)) ξ =
      ((τ : ℂ) / Complex.I) ^ ((n : ℂ) / 2) * gauss (n := n) τ ξ) ∧
    ModularGroup.S • (RH.BerryKeating.Modular.diagMat t • τ) =
      RH.BerryKeating.Modular.diagMat (-t) • (ModularGroup.S • τ) ∧
    (∀ ξ : ℝⁿ, 𝓕 (gauss (n := n) UpperHalfPlane.I) ξ = gauss (n := n) UpperHalfPlane.I ξ) ∧
    (∀ ξ : ℝⁿ, 𝓕 (((Real.exp (n * t / 2) : ℝ) : ℂ) •
        gauss (n := n) (RH.BerryKeating.Modular.diagMat (2 * t) • UpperHalfPlane.I)) ξ =
      ((Real.exp (-(n * t / 2)) : ℝ) : ℂ) * gauss (n := n) UpperHalfPlane.I (Real.exp (-t) • ξ)) :=
  ⟨gauss_dilate τ t, fourier_gauss_S τ, RH.BerryKeating.Modular.S_smul_diagMat_smul t τ, fourier_gauss_I,
    fourier_reverses_flow t⟩

end Dictionary

end RH.KissingSlope
