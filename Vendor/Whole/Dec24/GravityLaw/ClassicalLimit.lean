import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Joins
import Vendor.Whole.Dec24.GravityLaw.WaveBasis
import Definitions.Def_RH_Triangle_Horn
import Definitions.Def_RH_Triangle_TriangleFamily

/-!
# The waves against the classical billiard

* `waves_and_cycles`: Mayer's operator is nuclear and is the tree's `mayer s`; the product of its determinants
  `det (1 − L_s)`, `det (1 + L_s)` is the product over the primitive closed orbits of the billiard's era map; both continue
  holomorphically to `Re s > 0`, `s ≠ ½`; and the parameter of every odd Hecke wave is a zero of the second.
* `selbergZeta_classes`: under `OrbitClasses`, that product is the Selberg zeta function over the primitive hyperbolic classes
  of the modular group.
* `OddTraceFormula`, `MayerMeromorphic`, `OrbitClasses`, `QuantumUniqueErgodicity`: four statements, not proved here.

On the proof path: `waves_and_cycles` is the join of the quantum spectrum of the table with its classical closed orbits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real MatrixGroups
open Filter Set MeasureTheory RH.BilliardBound RH.GravityLaw.WaveBasis

/-- `det (1 + L_s)` has no zero in `Re s > 1`; in particular it is not identically zero. -/
theorem detPlus_ne_zero {s : ℂ} (hs : 1 < s.re) : detPlus s ≠ 0 := fun h => by
  have h1 := det_mul_eq_selbergZeta hs
  rw [h, mul_zero] at h1
  exact selbergZeta_ne_zero hs h1.symm

/-- **The waves and the cycles.** For `Re s > ½` the operator `mayerOp s` on the holomorphic functions of the disc is `mayer s`
and is nuclear, and `detMinus`, `detPlus` are the determinants of `1 ∓ mayerOp s`; for `Re s > 1` their product is the
convergent product over the primitive closed orbits `O` and `k ≥ 0` of `1 − e^{−(s+k) len O}`; both are holomorphic on
`Re s > 0`, `s ≠ ½`; and there every odd Hecke wave has an eigenfunction of `mayer s` with eigenvalue `−1`, not zero, and its
parameter is a zero of `detPlus`. -/
theorem waves_and_cycles :
    (∀ s : ℂ, 1 / 2 < s.re → IsNuclear (mayerOp s) ∧ (∀ (a : W) (z : ℂ), z ∈ disc → fn (mayerOp s a) z = mayer s (fn a) z) ∧
      detMinus s = Det (mayerOp s) ∧ detPlus s = Det (-mayerOp s)) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (factor s) (detMinus s * detPlus s) ∧ detMinus s * detPlus s ≠ 0) ∧
    DifferentiableOn ℂ detMinus extU ∧ DifferentiableOn ℂ detPlus extU ∧
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → s.re = 1 / 2 ∧ detPlus s = 0 ∧
      (∀ z : ℂ, -1 < z.re → mayer s (perW ψ s) z = -perW ψ s z) ∧ ∃ z ∈ Metric.ball (1 : ℂ) (3 / 2), perW ψ s z ≠ 0 := by
  refine ⟨fun s hs => ⟨mayerOp_nuclear hs, fun a z hz => fn_mayerOp hs a hz, detMinus_eq hs, detPlus_eq hs⟩, fun s hs => ?_,
    differentiableOn_detMinus, differentiableOn_detPlus, fun ψ s lam h => ⟨h.half, detPlus_wave h, fun z hz => mayer_perW h hz,
      exists_perW_ne_zero h⟩⟩
  refine ⟨?_, by rw [det_mul_eq_selbergZeta hs]; exact selbergZeta_ne_zero hs⟩
  rw [detMinus_eq (by linarith), detPlus_eq (by linarith)]
  exact hasProd_mayer_selberg hs

/-- For a Hilbert basis of Hecke waves, every parameter `s_j` is a zero of `det (1 + L_s)`. -/
theorem basis_zeros {ι : Type} {b : HilbertBasis ι ℂ H} {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
    (hb : IsWaveBasis b ψ s lam) (j : ι) : detPlus (s j) = 0 := detPlus_wave (hb j).wave

/-! ## The conjugacy classes of the modular group -/

/-- A primitive hyperbolic matrix: trace greater than `2`, and not `± δᵏ` with `|k| ≠ 1`. -/
def IsPrimHyp (γ : SL(2, ℤ)) : Prop :=
  2 < (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ∧ ∀ (δ : SL(2, ℤ)) (k : ℤ), γ = δ ^ k ∨ γ = -δ ^ k → k.natAbs = 1

/-- The primitive hyperbolic classes of the modular group. -/
def HypClass : Type := {c : ConjClasses SL(2, ℤ) // ∃ γ, ConjClasses.mk γ = c ∧ IsPrimHyp γ}

/-- The trace of a class. -/
def classTrace (c : HypClass) : ℝ := ((c.2.choose : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ)

/-- The length of the closed geodesic of a class: `2 cosh (ℓ/2) = tr`. -/
def classLen (c : HypClass) : ℝ := 2 * Real.arcosh (classTrace c / 2)

/-- **The statement of Gauss's reduction**: the primitive closed orbits of the square of the Gauss map correspond to the
primitive hyperbolic classes of the modular group, with the same lengths. -/
def OrbitClasses : Prop := ∃ e : Orb ≃ HypClass, ∀ O, classLen (e O) = len O

/-- **Mayer's identity for the modular surface**: under `OrbitClasses`, the product of the two determinants is the Selberg zeta
function `∏_c ∏_{k ≥ 0} (1 − e^{−(s+k) ℓ(c)})` over the primitive hyperbolic classes, `Re s > 1`. -/
theorem selbergZeta_classes (h : OrbitClasses) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : HypClass × ℕ => 1 - Complex.exp (-((s + p.2) * (classLen p.1 : ℝ))))
      (Det (mayerOp s) * Det (-mayerOp s)) := by
  obtain ⟨e, he⟩ := h
  rw [← (e.prodCongr (Equiv.refl ℕ)).hasProd_iff]
  refine (hasProd_mayer_selberg hs).congr_fun fun p => ?_
  show 1 - Complex.exp (-((s + p.2) * (classLen (e p.1) : ℝ))) = factor s p
  rw [he, factor]

/-- **The continuation to the whole plane**, a statement: `detMinus` and `detPlus` are the restrictions to `Re s > 0`, `s ≠ ½`
of functions meromorphic on `ℂ`. -/
def MayerMeromorphic : Prop :=
  ∃ D₁ D₂ : ℂ → ℂ, MeromorphicOn D₁ univ ∧ MeromorphicOn D₂ univ ∧ EqOn D₁ detMinus extU ∧ EqOn D₂ detPlus extU

/-! ## The trace formula of the odd spectrum -/

/-- The primitive closed orbits of the Gauss map itself, orientation-reversing ones included. -/
def OrbT : Type := {O : Cycle ℝ // ∃ x ∈ Ioo (0 : ℝ) 1, x ∈ Function.periodicPts gaussMap ∧ O = Function.periodicOrbit gaussMap x}

/-- The length `2 log μ` of a closed orbit of the Gauss map: the sum of `−2 log x` over its points. -/
def lenT (O : OrbT) : ℝ := (O.1.toMultiset.map fun x => -2 * Real.log x).sum

/-- The sign `(−1)^{rn}` of the `r`-fold orbit of `n` points. -/
def sgnT (O : OrbT) (r : ℕ) : ℝ := (-1) ^ (r * O.1.length)

/-- The orbit term: over the closed orbits and their repetitions `r ≥ 1`,
`(−1)^{rn} ℓ e^{−rℓ/2}/(1 − (−1)^{rn} e^{−rℓ}) g(rℓ)`, `g` the cosine transform of `h`. -/
def orbTerm (h : ℝ → ℝ) : ℝ :=
  ∑' O : OrbT, ∑' r : ℕ, sgnT O (r + 1) * lenT O * Real.exp (-((r + 1) * lenT O / 2)) /
    (1 - sgnT O (r + 1) * Real.exp (-((r + 1) * lenT O))) * RH.TriangleFamily.gFun h ((r + 1) * lenT O)

/-- The area, elliptic and boundary terms of the table:
`r tanh(πr)/24 + 1/(16 cosh πr) + cosh(πr/3)/(6√3 cosh πr) − (Re ψ(½ + ir) + (3/2) log 2)/(4π)`. -/
def oddKernel (r : ℝ) : ℝ :=
  r * Real.tanh (π * r) / 24 + 1 / (16 * Real.cosh (π * r)) + Real.cosh (π * r / 3) / (6 * √3 * Real.cosh (π * r)) -
    (RH.TriangleFamily.reDigammaHalf r + 3 / 2 * Real.log 2) / (4 * π)

/-- **The tree's `TraceData` built from the waves**: the discrete term is `∑_j h(Im s_j)`; no continuous and no parabolic term. -/
def oddTraceData (s : ℕ → ℂ) : RH.Horn.TraceData where
  K := oddKernel
  disc := fun h => ∑' j, h (s j).im
  cont := fun _ => 0
  hyp := orbTerm
  par := fun _ => 0

/-- The test functions: even, holomorphic on `|Im z| < ½ + δ`, and `O((1 + |z|)^{−2−δ})` there, for some `δ > 0`. -/
def Adm (h : ℝ → ℝ) : Prop :=
  ∃ (δ C : ℝ) (F : ℂ → ℂ), 0 < δ ∧ DifferentiableOn ℂ F {z | |z.im| < 1 / 2 + δ} ∧ (∀ z, F (-z) = F z) ∧
    (∀ r : ℝ, F r = h r) ∧ ∀ z : ℂ, |z.im| < 1 / 2 + δ → ‖F z‖ ≤ C * (1 + ‖z‖) ^ (-2 - δ)

/-- The class is not empty: `h(r) = 1/(r² + 4)²`. -/
theorem adm_example : Adm fun r => 1 / (r ^ 2 + 4) ^ 2 := by
  have hf : ∀ z : ℂ, |z.im| < 1 / 2 + 1 / 2 → (1 + ‖z‖) / 4 ≤ ‖z + 2 * Complex.I‖ ∧ (1 + ‖z‖) / 4 ≤ ‖z - 2 * Complex.I‖ := by
    intro z hz
    have h0 := abs_lt.1 hz
    have e : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
    have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (z + 2 * Complex.I))
    have h2 := (neg_le_abs _).trans (Complex.abs_im_le_norm (z - 2 * Complex.I))
    have h3 := norm_sub_norm_le z (-(2 * Complex.I))
    have h4 := norm_sub_norm_le z (2 * Complex.I)
    rw [norm_neg, sub_neg_eq_add, e] at h3
    rw [e] at h4
    simp at h1 h2
    constructor <;> rcases le_total ‖z‖ 3 with h5 | h5 <;> linarith
  have hfac : ∀ z : ℂ, z ^ 2 + 4 = (z + 2 * Complex.I) * (z - 2 * Complex.I) := fun z => by
    linear_combination 4 * Complex.I_sq
  have hlow : ∀ z : ℂ, |z.im| < 1 / 2 + 1 / 2 → ((1 + ‖z‖) / 4) ^ 2 ≤ ‖z ^ 2 + 4‖ := fun z hz => by
    obtain ⟨h1, h2⟩ := hf z hz
    rw [hfac, norm_mul, sq]
    exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  refine ⟨1 / 2, 256, fun z => 1 / (z ^ 2 + 4) ^ 2, by norm_num, ?_, fun z => by simp, fun r => by push_cast; rfl, ?_⟩
  · refine DifferentiableOn.div (differentiableOn_const _) (by fun_prop) fun z hz => pow_ne_zero 2 ?_
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hlow z hz))
  · intro z hz
    have h1 := hlow z hz
    have h2 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have h3 : 0 < 1 + ‖z‖ := by linarith
    rw [norm_div, norm_one, norm_pow]
    calc 1 / ‖z ^ 2 + 4‖ ^ 2 ≤ 1 / (((1 + ‖z‖) / 4) ^ 2) ^ 2 := by gcongr
      _ = 256 * (1 + ‖z‖) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg h3.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp; norm_num
      _ ≤ 256 * (1 + ‖z‖) ^ (-2 - 1 / 2 : ℝ) := by
          gcongr
          norm_num

/-- **The trace formula of the odd spectrum**, a statement: for every Hilbert basis of Hecke waves of the table, the tree's
`TraceData.Trace` holds for `oddTraceData` on the class `Adm`. -/
def OddTraceFormula : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    (oddTraceData s).Trace Adm

/-! ## Quantum unique ergodicity -/

/-- **Quantum unique ergodicity on the table**, a statement: for every Hilbert basis of Hecke waves, `∫ f |ψ_j|²` over the table
tends to the mean of `f`, for every continuous `f` of compact support. -/
def QuantumUniqueErgodicity : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ f : UpperHalfPlane → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z in tile, f z * ‖ψ j z‖ ^ 2) atTop
        (𝓝 ((volume.real tile)⁻¹ * ∫ z in tile, f z))

end RH.GravityLaw.ClassicalLimit
