import Vendor.Whole.Dec25.EichlerTheta.Join

/-!
# N1 of Eichler's link: `W₂` acts on Eichler's theta series as the uniformiser `1 + i`

Tom, 2026-12-26: "write the N1 join for Eichler's theta series".

`RH.EichlerNew.eichler_link_atkinLehner` gives every form of Eichler's link at level 2 the coefficient `a(2) = −w · 2^{n/2}`
with `w² = 1`, and says that the classical relation `a_p = −w_p p^{k/2−1}`, the action of `W₂` on these forms, is not proved
there. This file proves that action on the theta series the link is built from.

* **The uniformiser and the shells** (§1). `piH = 1 + i`, of norm `2`. Every Hurwitz quaternion of even norm is `(1 + i) x`
  (`exists_piH_mul`), so **`S_two_mul`**: the quaternions of norm `2m` are `(1 + i)` times those of norm `m`, and
  **`B_two_mul`**: `B n (2m) = ρ_n(1 + i) · B n m` (Part A's `B`, `ρ_mul`).
* **The dual lattice** (§2). `piMap` is left multiplication by `1 + i` on the coordinates (`coords_piH_mul`). **`mem_dual_iff`**:
  the dual of the Hurwitz lattice `hurL = √2 ℌ` is `½ (1 + i) hurL`; `covolume_hurL`: its covolume is `2`. So
  **`thetaD_two_mul`**: `Θ_{L*,P}(2τ) = 2^{−n} Θ_{P∘(1+i)}(τ)` for every `P ∈ isoSpan 4 n` (homogeneity, `isoSpan_smul_apply`).
* **`W₂`** (§3). `W₂ = (0 −1; 2 0)`. **`slash_W₂_thetaH`**: for `n` even and `P ∈ isoSpan 4 n`,
  `Θ_P ∣[n+2] W₂ = −Θ_{P∘(1+i)}`, from `RH.EichlerTheta.iso_transform_S` at `2τ`.
* **Eichler's series** (§4). **`eichler_trace_W₂`**: the trace series `Σ heckeTr n m qᵐ` slashed by `W₂` is
  `−Σ heckeTr n (2m) qᵐ`. **`eichler_matrixCoeff_W₂`**: the series `Σ u ⬝ B n m v qᵐ` slashed by `W₂` is minus the series with
  `u` replaced by `ρ_n(1 + i)ᵀ u`, whose coefficients are `u ⬝ B n (2m) v`.

In the classical normalisation of `W₂` (the factor `det^{k/2}` where Mathlib's slash has `det^{k−1}`), the trace identity reads
`Θ ‖ W₂ = −2^{−n/2} U₂ Θ`, with `U₂ Θ = Σ a(2m) qᵐ`: on a newform that is `a(2) = −w 2^{n/2}` with `w` its `W₂`-eigenvalue, the
relation `eichler_link_atkinLehner` names. Read with `RH.HalfTurns.uniformiser_is_fricke_jB`: the element that `W₂` acts by is the
uniformiser of the definite algebra at its ramified prime, here `1 + i` in `ℍ(−1, −1)` at `2`.

**Triviality check.** The identities of §1–§2 are coordinate computations; `slash_W₂_thetaH` is one Poisson summation (in the tree)
and a change of lattice. What the file adds is that `W₂` on Eichler's series is the uniformiser, as a theorem on the series of the
link, with the constant computed (`covolume_hurL`).

What is not here: the statement for each eigenform `g_i` of the link separately, which needs Part C's construction of the `g_i`
from the unit-invariant eigenvectors.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.EichlerW2

open RH.EichlerTheta RH.EichlerHurwitz RH.DLadder.Four RH.ThetaEveryRank
open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify
open UpperHalfPlane MeasureTheory Matrix
open scoped RealInnerProductSpace MatrixGroups ModularForm

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## 1. The uniformiser `1 + i` and the shells -/

/-- **The uniformiser of the Hurwitz order at `2`**: `1 + i`. -/
def piH : ℌ := ofC 1 1 0 0

theorem piH_val : (piH : Quaternion ℚ) = hq 1 1 0 0 := rfl

theorem nrm_piH : nrm piH = 2 := by
  have h := nrm_ofC 1 1 0 0
  simp only [hnorm] at h
  have : ((nrm (ofC 1 1 0 0) : ℕ) : ℤ) = 2 := by rw [h]; norm_num
  exact_mod_cast this

theorem piH_ne_zero : piH ≠ 0 := by
  intro h
  have := nrm_piH
  rw [h, nrm_eq_zero.2 rfl] at this
  norm_num at this

/-- **Parity of the reduced norm**: if `hq a b c d` has even norm, then `d` and `a + b + c + d` are even. -/
theorem even_of_even_hnorm (a b c d : ℤ) (h : Even (hnorm a b c d)) : Even d ∧ Even (a + b + c + d) := by
  unfold hnorm at h
  simp [parity_simps] at h ⊢
  tauto

/-- **Every Hurwitz quaternion of even norm is `(1 + i) x`.** -/
theorem exists_piH_mul (y : ℌ) (hy : Even (nrm y)) : ∃ x : ℌ, y = piH * x := by
  have hy' : y = ofC (crd y).1 (crd y).2.1 (crd y).2.2.1 (crd y).2.2.2 := eq_ofC y
  set a := (crd y).1
  set b := (crd y).2.1
  set c := (crd y).2.2.1
  set d := (crd y).2.2.2
  have hn : Even (hnorm a b c d) := by
    rw [← nrm_crd y]
    exact (Int.even_coe_nat _).2 hy
  obtain ⟨⟨e, he⟩, ⟨f, hf⟩⟩ := even_of_even_hnorm a b c d hn
  refine ⟨ofC f (f - a - e) (c + e) (-c), ?_⟩
  rw [hy']
  apply Subtype.ext
  rw [Subring.coe_mul, piH_val, ofC_val, ofC_val, hq_mul]
  congr 1 <;> omega

theorem even_nrm_iff (y : ℌ) : Even (nrm y) ↔ ∃ x : ℌ, y = piH * x := by
  refine ⟨exists_piH_mul y, ?_⟩
  rintro ⟨x, rfl⟩
  rw [nrm_mul, nrm_piH]
  exact even_two_mul _

/-- **The quaternions of norm `2m` are `(1 + i)` times those of norm `m`.** -/
theorem S_two_mul (m : ℕ) : S (2 * m) = (S m).image (piH * ·) := by
  ext y
  simp only [Finset.mem_image, mem_S]
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := exists_piH_mul y (by rw [hy]; exact even_two_mul m)
    refine ⟨x, ?_, rfl⟩
    rw [nrm_mul, nrm_piH] at hy
    omega
  · rintro ⟨x, hx, rfl⟩
    rw [nrm_mul, nrm_piH, hx]

theorem piH_mul_injective : Function.Injective (piH * · : ℌ → ℌ) :=
  fun _ _ h => mul_left_cancel₀ piH_ne_zero h

/-- **`B n (2m) = ρ_n(1 + i) · B n m`**: the Hecke sum at `2m` is the uniformiser times the sum at `m`. -/
theorem B_two_mul (n m : ℕ) : B n (2 * m) = ρ n piH * B n m := by
  rw [B, S_two_mul, Finset.sum_image fun x _ y _ h => piH_mul_injective h, B, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => ρ_mul n piH x

theorem heckeTr_two_mul (n m : ℕ) : (heckeTr n (2 * m) : ℂ) = (ρ n piH * B n m).trace := by
  rw [← trace_B, B_two_mul]

/-! ## 2. The dual lattice -/

/-- Left multiplication by `1 + i` on the coordinates. -/
def piMap (v : ℝ⁴) : ℝ⁴ := WithLp.toLp 2 ![v 0 - v 1, v 0 + v 1, v 2 - v 3, v 2 + v 3]

@[simp] theorem piMap_apply_zero (v : ℝ⁴) : piMap v 0 = v 0 - v 1 := rfl
@[simp] theorem piMap_apply_one (v : ℝ⁴) : piMap v 1 = v 0 + v 1 := rfl
@[simp] theorem piMap_apply_two (v : ℝ⁴) : piMap v 2 = v 2 - v 3 := rfl
@[simp] theorem piMap_apply_three (v : ℝ⁴) : piMap v 3 = v 2 + v 3 := rfl

theorem piMap_smul (t : ℝ) (v : ℝ⁴) : piMap (t • v) = t • piMap v := by
  ext i; fin_cases i <;> simp <;> ring

/-- **`coords ((1 + i) x) = piMap (coords x)`.** -/
theorem coords_piH_mul (x : ℌ) : coords ((piH * x : ℌ) : Quaternion ℚ) = piMap (coords x) := by
  rw [Subring.coe_mul, piH_val, crd_spec x]
  ext i
  fin_cases i <;>
    simp [coords, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> push_cast <;> ring

theorem norm_piMap_sq (v : ℝ⁴) : ‖piMap v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, piMap_apply_zero, piMap_apply_one, piMap_apply_two, piMap_apply_three]
  ring

theorem piMap_injective : Function.Injective piMap := by
  intro v w h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  have h3 := congrFun (congrArg WithLp.ofLp h) 3
  simp [piMap] at h0 h1 h2 h3
  ext i; fin_cases i
  · show v 0 = w 0; linarith
  · show v 1 = w 1; linarith
  · show v 2 = w 2; linarith
  · show v 3 = w 3; linarith

/-- `½ piMap`, which carries the Hurwitz lattice onto its dual. -/
def phi (v : ℝ⁴) : ℝ⁴ := (1 / 2 : ℝ) • piMap v

theorem norm_phi_sq (v : ℝ⁴) : ‖phi v‖ ^ 2 = ‖v‖ ^ 2 / 2 := by
  rw [phi, norm_smul, mul_pow, norm_piMap_sq]
  norm_num
  ring

theorem phi_injective : Function.Injective phi := by
  intro v w h
  apply piMap_injective
  have := congrArg (fun u => (2 : ℝ) • u) h
  simpa [phi, smul_smul] using this

theorem inner_coords (p q : Quaternion ℚ) : ⟪coords p, coords q⟫ = (((p * star q).re : ℚ) : ℝ) := by
  simp only [coords, PiLp.inner_apply, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  simp [RCLike.inner_apply]
  push_cast
  ring

/-- The real part of `(1 + i) u` is an integer. -/
theorem re_piH_mul (u : ℌ) : ∃ k : ℤ, ((piH * u : ℌ) : Quaternion ℚ).re = k := by
  refine ⟨(crd u).1 - (crd u).2.1, ?_⟩
  rw [Subring.coe_mul, piH_val, crd_spec u, Quaternion.re_mul]
  simp

theorem phi_hurVec (x : ℌ) : phi (hurVec x) = (Real.sqrt 2 / 2) • coords ((piH * x : ℌ) : Quaternion ℚ) := by
  rw [phi, hurVec, piMap_smul, coords_piH_mul, smul_smul]
  congr 1
  ring

theorem inner_phi_hurVec (x y : ℌ) :
    ⟪phi (hurVec x), hurVec y⟫ = ((((piH * (x * hstar y) : ℌ) : Quaternion ℚ).re : ℚ) : ℝ) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hq' : ((piH * (x * hstar y) : ℌ) : Quaternion ℚ) = ((piH * x : ℌ) : Quaternion ℚ) * star (y : Quaternion ℚ) := by
    rw [← mul_assoc, Subring.coe_mul, hstar_val]
  have key : ∀ A : ℝ, Real.sqrt 2 / 2 * (Real.sqrt 2 * A) = A := fun A => by linear_combination (A / 2) * hs
  rw [phi_hurVec, hurVec, inner_smul_left, inner_smul_right, inner_coords, hq']
  simp only [starRingEnd_apply, star_trivial]
  exact key _

/-- **The dual of the Hurwitz lattice is `½ (1 + i)` times the lattice.** -/
theorem mem_dual_iff (m : ℝ⁴) : m ∈ DualLattice hurL ↔ ∃ x : ℌ, phi (hurVec x) = m := by
  constructor
  · intro hm
    have hint : ∀ i : Fin 4, ∃ z : ℤ, ⟪m, hurGen i⟫ = z := by
      intro i
      have hi : hurGen i ∈ hurL := by
        rw [hurL, coe_hurBasis]
        exact Submodule.subset_span ⟨i, rfl⟩
      have h := (LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝ⁴ : LinearMap.BilinForm ℝ ℝ⁴))
        (N := hurL) (x := m)).1 hm _ hi
      obtain ⟨z, hz⟩ := (Submodule.mem_one).1 h
      exact ⟨z, by simpa [innerₗ_apply_apply] using hz.symm⟩
    obtain ⟨z0, h0⟩ := hint 0
    obtain ⟨z1, h1⟩ := hint 1
    obtain ⟨z2, h2⟩ := hint 2
    obtain ⟨z3, h3⟩ := hint 3
    obtain ⟨i0, i1, i2, i3⟩ := inner_hurGen m
    rw [i0] at h0
    rw [i1] at h1
    rw [i2] at h2
    rw [i3] at h3
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3' : Real.sqrt 2 * m 3 = 2 * z3 - z0 - z1 - z2 := by linear_combination 2 * h3 - h0 - h1 - h2
    refine ⟨ofC (z0 + z1 + z2 - z3) (z1 + z2 - z3) z2 (2 * z3 - z0 - z1 - 2 * z2), ?_⟩
    ext i
    fin_cases i <;> simp [phi, hurVec, coords, hq] <;> push_cast
    · linear_combination (-Real.sqrt 2 / 2) * h0 + (m 0 / 2) * hs
    · linear_combination (-Real.sqrt 2 / 2) * h1 + (m 1 / 2) * hs
    · linear_combination (-Real.sqrt 2 / 2) * h2 + (m 2 / 2) * hs
    · linear_combination (-Real.sqrt 2 / 2) * h3' + (m 3 / 2) * hs
  · rintro ⟨x, rfl⟩
    refine (LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝ⁴ : LinearMap.BilinForm ℝ ℝ⁴))
      (N := hurL) (x := phi (hurVec x))).2 fun v hv => ?_
    obtain ⟨y, rfl⟩ := mem_hurL.1 hv
    obtain ⟨k, hk⟩ := re_piH_mul (x * hstar y)
    refine (Submodule.mem_one).2 ⟨k, ?_⟩
    rw [innerₗ_apply_apply, inner_phi_hurVec, hk]
    simp

theorem phi_mem_dual {v : ℝ⁴} (hv : v ∈ hurL) : phi v ∈ DualLattice hurL := by
  obtain ⟨x, rfl⟩ := mem_hurL.1 hv
  exact (mem_dual_iff _).2 ⟨x, rfl⟩

/-- The bijection `hurL ≃ hurL*`, `v ↦ ½ (1 + i) v`. -/
def dualEquiv : hurL ≃ DualLattice hurL :=
  Equiv.ofBijective (fun v => ⟨phi v, phi_mem_dual v.2⟩)
    ⟨fun v w h => Subtype.ext (phi_injective (congrArg Subtype.val h)), fun m => by
      obtain ⟨x, hx⟩ := (mem_dual_iff m).1 m.2
      exact ⟨⟨hurVec x, hurVec_mem x⟩, Subtype.ext hx⟩⟩

/-- **The covolume of the Hurwitz lattice is `2`.** -/
theorem covolume_hurL : ZLattice.covolume hurL volume = 2 := by
  let e : (Fin 4 → ℝ) ≃L[ℝ] ℝ⁴ := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have he : MeasurePreserving e volume volume := by
    simpa [e, EuclideanSpace.equiv] using! (PiLp.volume_preserving_toLp (ι := Fin 4))
  let b : Module.Basis (Fin 4) ℤ hurL := hurBasis.restrictScalars ℤ
  rw [← ZLattice.covolume_comap (L := hurL) (μ := volume) (ν := volume) he,
    ZLattice.covolume_eq_det _ (b.ofZLatticeComap ℝ hurL e.toLinearEquiv)]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : ∀ i, ((b.ofZLatticeComap ℝ hurL e.toLinearEquiv i : Fin 4 → ℝ)) = WithLp.ofLp (hurGen i) := by
    intro i
    rw [Module.Basis.ofZLatticeComap_apply]
    have h1 : (((hurBasis.restrictScalars ℤ) i : Submodule.span ℤ (Set.range hurBasis)) : ℝ⁴) = hurGen i := by
      rw [Module.Basis.restrictScalars_apply, coe_hurBasis]
    exact congrArg WithLp.ofLp h1
  have hM : Matrix.of (Subtype.val ∘ ⇑(b.ofZLatticeComap ℝ hurL e.toLinearEquiv)) =
      !![Real.sqrt 2, 0, 0, 0; 0, Real.sqrt 2, 0, 0; 0, 0, Real.sqrt 2, 0;
        Real.sqrt 2 / 2, Real.sqrt 2 / 2, Real.sqrt 2 / 2, Real.sqrt 2 / 2] := by
    ext i j
    simp only [Matrix.of_apply, Function.comp, hb]
    fin_cases i <;> fin_cases j <;> simp [hurGen, hurVec, coords, hq] <;> ring
  rw [hM, Matrix.det_of_lowerTriangular]
  · rw [Fin.prod_univ_four]
    simp
    rw [abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (by positivity)]
    linear_combination hs
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all

/-! ## 3. `W₂` -/

/-- **Homogeneity**: `P (t v) = tⁿ P(v)` on `isoSpan d n`. -/
theorem isoSpan_smul_apply {d n : ℕ} {P : EuclideanSpace ℝ (Fin d) → ℂ} (hP : P ∈ isoSpan d n) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : P (t • v) = (t : ℂ) ^ n * P v := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, -, rfl⟩ := hP
    have h : isoForm a (t • v) = (t : ℂ) * isoForm a v := by
      simp only [isoForm, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h, mul_pow]
  | zero => simp
  | add P Q _ _ hP hQ => simp only [Pi.add_apply, hP, hQ, mul_add]
  | smul c P _ hP => simp only [Pi.smul_apply, smul_eq_mul, hP]; ring

variable {n : ℕ} {P : ℝ⁴ → ℂ}

theorem weightP_phi (hP : P ∈ isoSpan 4 n) (v : ℝ⁴) :
    weightP P (phi v) = (1 / 2 : ℂ) ^ n * weightP (P ∘ piMap) v := by
  simp only [weightP, phi, Function.comp, piMap_smul]
  rw [smul_comm, isoSpan_smul_apply hP]
  push_cast
  ring

/-- **The dual theta series at `2τ`**: `Θ_{L*,P}(2τ) = 2^{−n} Θ_{P∘(1+i)}(τ)`. -/
theorem thetaD_two_mul (hP : P ∈ isoSpan 4 n) (τ : ℂ) :
    thetaD P (2 * τ) = (1 / 2 : ℂ) ^ n * thetaH (P ∘ piMap) τ := by
  rw [thetaD, thetaH, wSeries, wSeries, ← dualEquiv.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have hv : ((dualEquiv v : DualLattice hurL) : ℝ⁴) = phi v := rfl
  simp only [wTerm, thetaTerm, hv, weightP_phi hP, norm_phi_sq]
  rw [mul_assoc]
  congr 2
  push_cast
  ring

/-- **The Fricke matrix at `2`**, `(0 −1; 2 0)`. -/
def W₂ : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 2, 0] (by rw [Matrix.det_fin_two_of]; norm_num)

theorem det_W₂_mat : (W₂ : Matrix (Fin 2) (Fin 2) ℝ).det = 2 := by
  show (!![0, -1; 2, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 2
  rw [Matrix.det_fin_two_of]; norm_num

theorem det_W₂ : (Matrix.GeneralLinearGroup.det W₂ : ℝ) = 2 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_W₂_mat]

theorem coe_W₂_smul (τ : ℍ) : ((W₂ • τ : ℍ) : ℂ) = -1 / (2 * (τ : ℂ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [det_W₂]; norm_num)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, W₂, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem slash_W₂_apply (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) :
    (f ∣[k] W₂) τ = f (W₂ • τ) * (2 : ℂ) ^ (k - 1) * (2 * (τ : ℂ)) ^ (-k) := by
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ W₂ = ContinuousAlgEquiv.refl ℝ ℂ := by
    simp [UpperHalfPlane.σ]
    intro h
    have := det_W₂
    simp at this
    linarith
  have hd : UpperHalfPlane.denom W₂ (τ : ℂ) = 2 * (τ : ℂ) := by
    simp [UpperHalfPlane.denom, W₂, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [hσ, hd, det_W₂]
  simp

/-- **`W₂` acts on the theta series as the uniformiser**: for `n` even and `P ∈ isoSpan 4 n`,
`Θ_P ∣[n+2] W₂ = −Θ_{P∘(1+i)}`. -/
theorem slash_W₂_thetaH (hn : Even n) (hP : P ∈ isoSpan 4 n) :
    (fun z : ℍ => thetaH P z) ∣[(n : ℤ) + 2] W₂ = fun z : ℍ => -thetaH (P ∘ piMap) z := by
  ext τ
  rw [slash_W₂_apply, coe_W₂_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h2τ : 0 < (2 * (τ : ℂ)).im := by simpa using τ.im_pos
  have hS := iso_transform_S hurL (weightP_mem hP) h2τ
  rw [thetaH, hS, ← thetaD, thetaD_two_mul hP, covolume_hurL]
  have h2 : ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_natCast, hn.neg_pow]
  rw [show ((n : ℤ) + 2 - 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    show (-((n : ℤ) + 2)) = -((n + 2 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
  simp only [Complex.ofReal_ofNat]
  rw [one_div (2 : ℂ), inv_pow]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp
  ring_nf
  rw [hI]
  ring

/-! ## 4. Eichler's series -/

/-- `P ∘ piMap` stays in the span of the isotropic weights. -/
theorem isoSpan_comp_piMap (hP : P ∈ isoSpan 4 n) : P ∘ piMap ∈ isoSpan 4 n := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, ha, rfl⟩ := hP
    refine Submodule.subset_span ⟨![a 0 + a 1, a 1 - a 0, a 2 + a 3, a 3 - a 2], ?_, ?_⟩
    · unfold IsIso at ha ⊢
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at ha ⊢
      linear_combination 2 * ha
    · funext v
      simp only [Function.comp, isoForm, Fin.sum_univ_four, piMap_apply_zero, piMap_apply_one, piMap_apply_two,
        piMap_apply_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast
      ring_nf
  | zero => exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => exact Submodule.add_mem _ hP hQ
  | smul c P _ hP => exact Submodule.smul_mem _ c hP

/-- **Eichler's trace series under `W₂`**: `Σ heckeTr n m qᵐ` slashed by `W₂` is `−Σ heckeTr n (2m) qᵐ`, `n` even. -/
theorem eichler_trace_W₂ (hn : Even n) :
    ∃ Q ∈ isoSpan 4 n,
      (∀ τ : ℍ, HasSum (fun m : ℕ => (heckeTr n m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (thetaH Q τ)) ∧
      ((fun z : ℍ => thetaH Q z) ∣[(n : ℤ) + 2] W₂ = fun z : ℍ => -thetaH (Q ∘ piMap) z) ∧
      ∀ τ : ℍ, HasSum (fun m : ℕ => (heckeTr n (2 * m) : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
        (thetaH (Q ∘ piMap) τ) := by
  obtain ⟨Q, hQ, hQx⟩ := trace_ρ_mem n
  refine ⟨Q, hQ, fun τ => ?_, slash_W₂_thetaH hn hQ, fun τ => ?_⟩
  · refine (hasSum_thetaH hQ τ).congr_fun fun m => ?_
    rw [← trace_B, B, Matrix.trace_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hQx x
  · refine (hasSum_thetaH (isoSpan_comp_piMap hQ) τ).congr_fun fun m => ?_
    rw [heckeTr_two_mul, B, Finset.mul_sum, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ρ_mul, hQx, Function.comp, coords_piH_mul]

/-- The theta series over the Hurwitz lattice sees a weight only at the Hurwitz quaternions. -/
theorem thetaH_congr {Q₁ Q₂ : ℝ⁴ → ℂ} (h : ∀ x : ℌ, Q₁ (coords x) = Q₂ (coords x)) : thetaH Q₁ = thetaH Q₂ := by
  funext τ
  rw [thetaH, thetaH, wSeries, wSeries]
  refine tsum_congr fun z => ?_
  obtain ⟨x, hx⟩ := mem_hurL.1 z.2
  simp only [wTerm]
  rw [← hx, weightP_hurVec, weightP_hurVec, h]

/-- **Eichler's matrix-coefficient series under `W₂`**: the series `Σ u ⬝ B n m v qᵐ` slashed by `W₂` is minus the series with
`u` replaced by `ρ_n(1 + i)ᵀ u`, whose coefficients are `u ⬝ B n (2m) v`. -/
theorem eichler_matrixCoeff_W₂ (hn : Even n) (u v : Fin (n + 1) → ℂ) :
    ∃ Q₁ ∈ isoSpan 4 n, ∃ Q₂ ∈ isoSpan 4 n,
      (∀ τ : ℍ, HasSum (fun m : ℕ => (u ⬝ᵥ (B n m *ᵥ v)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (thetaH Q₁ τ)) ∧
      (∀ τ : ℍ, HasSum (fun m : ℕ => (((ρ n piH)ᵀ *ᵥ u) ⬝ᵥ (B n m *ᵥ v)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
        (thetaH Q₂ τ)) ∧
      ((fun z : ℍ => thetaH Q₁ z) ∣[(n : ℤ) + 2] W₂ = fun z : ℍ => -thetaH Q₂ z) ∧
      ∀ m : ℕ, ((ρ n piH)ᵀ *ᵥ u) ⬝ᵥ (B n m *ᵥ v) = u ⬝ᵥ (B n (2 * m) *ᵥ v) := by
  obtain ⟨Q₁, hQ₁, hQ₁x⟩ := matrixCoeff_ρ n u v
  obtain ⟨Q₂, hQ₂, hQ₂x⟩ := matrixCoeff_ρ n ((ρ n piH)ᵀ *ᵥ u) v
  have hdot : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      ((ρ n piH)ᵀ *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ ((ρ n piH * M) *ᵥ v) := fun M => by
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
  have hcomp : thetaH (Q₁ ∘ piMap) = thetaH Q₂ := thetaH_congr fun x => by
    rw [Function.comp, ← coords_piH_mul, ← hQ₁x, ← hQ₂x, ρ_mul, hdot]
  refine ⟨Q₁, hQ₁, Q₂, hQ₂, fun τ => ?_, fun τ => ?_, ?_, fun m => ?_⟩
  · refine (hasSum_thetaH hQ₁ τ).congr_fun fun m => ?_
    rw [B, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hQ₁x x
  · refine (hasSum_thetaH hQ₂ τ).congr_fun fun m => ?_
    rw [B, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hQ₂x x
  · rw [slash_W₂_thetaH hn hQ₁, hcomp]
  · rw [hdot, ← B_two_mul]

end RH.EichlerW2

#print axioms RH.EichlerW2.exists_piH_mul
#print axioms RH.EichlerW2.S_two_mul
#print axioms RH.EichlerW2.B_two_mul
#print axioms RH.EichlerW2.mem_dual_iff
#print axioms RH.EichlerW2.covolume_hurL
#print axioms RH.EichlerW2.thetaD_two_mul
#print axioms RH.EichlerW2.slash_W₂_thetaH
#print axioms RH.EichlerW2.isoSpan_comp_piMap
#print axioms RH.EichlerW2.eichler_trace_W₂
#print axioms RH.EichlerW2.eichler_matrixCoeff_W₂
