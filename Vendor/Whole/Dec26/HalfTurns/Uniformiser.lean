import Vendor.Whole.Dec26.HalfTurns.HalfTurns
import Vendor.Whole.Dec15.CdData.CdShift
import Vendor.Whole.Dec15.CdData.FamilyDoors

/-!
# The FLT tree's uniformiser is Fricke's matrix

Tom, 2026-12-26: "Write the map", "Join the FLT tree's uniformiser π to frickeM in Lean".

**What the tree had.** At the prime `p` where the definite algebra `ℍ[ℚ, a, b]` ramifies, the FLT tree gives an adelic `π`
with `π · π = p · u` whose coset `πU` is the prime Hecke set, and the Hecke operator at `p` on the class set is the shift by `π`
(`QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt`); Čerednik–Drinfeld
carries that shift to Frobenius on the supersingular places (`RH.OggShtuka.frob_eq_shift_of_matrix`). `RH.CdBalance.cd_shift_jB`
and `cd_shift_jA` find a global stand-in: in `(−1, −p)` (`p = 4m + 3`) and `(−3, −p)` (`p = 3m + 2`, odd) the diagonal image of
`j` lies in `πU`, and the shift by `π` is the shift by `j`, where `j² = −p` (`jB_mul_jB_mul`, `jA_mul_jA_mul`) and `j` generates
the prime above `p` (`RH.Thesis.Ricci.FLTAtkinLehner.normIdeal_Lam1_vendored`). `RH.HalfTurns` has Fricke's matrix
`frickeM N = (0 −1; N 0)` as Penrose's crossover seen from the frame boosted by `½ log N`.

**The map** (§1). For `α² = a` and `β β' = b`, `qMat α β β'` sends `x = x₀ + x₁ i + x₂ j + x₃ k` to
`(x₀ + α x₁, β x₂ + α β x₃; β' x₂ − α β' x₃, x₀ − α x₁)`. It is a ring map (`qRep`, from `qMat_mul`), injective when `α, β, β'`
are not zero (`qMat_injective`), with determinant the reduced norm and trace twice the real part (`qMat_det`, `qMat_trace`).

* **Two frames** (§2). With `α = is`, `β = β' = it` the units `i, j, k` go to `s · sheetM`, `t · dualM`, `st · crossM`, the three
  half-turns of the sky (`units_are_half_turns`): in this frame the definite algebra acts by rotations. With `β = −1`, `β' = p`
  the element `j` goes to `frickeM p` itself (`qMat_j_fricke`). The two frames differ by `D = diag(i, √p)` (`split_conj`), and `D`
  acts on the sky as the boost by `−½ log p` turned by a quarter (`sky_splitD`): the touch.
* **The join** (§3). **`uniformiser_is_fricke_jB`**, **`uniformiser_is_fricke_jA`**: with the algebra definite and ramified
  exactly at `p`, there is a global `γ = j` whose diagonal image lies in the FLT tree's prime Hecke set, the class-set shift by the
  FLT tree's `π` is the shift by `γ`, and an injective ring map of the algebra into `2 × 2` complex matrices sends `γ` to
  `frickeM p` and `i` to the sheet swap (times `√3` in the second family). The images square to `−p`, as `π · π = p · u`.
* **Unconditional at `3`, `5`, `7` and `167`** (`uniformiser_is_fricke_three`, `_five`, `_seven`, `_167`), from
  `RH.CdData.isDefiniteRamifiedExactlyAt_three`, `_five`, `_seven` and `RH.CdData.isDefiniteRamifiedExactlyAt_167`.

So the Hecke operator at the ramified prime, which is Frobenius on the supersingular places, is the shift by an element that the
algebra's own matrices write as Fricke's involution: the crossover in the frame boosted by the touch, a half-turn of the sky in
the frame where the algebra acts by rotations.

**Triviality check.** `qMat_mul` is the multiplication table of `ℍ[ℚ, a, b]` against `2 × 2` matrices, checked by `ring`; the
content of `qMat_j_fricke` is the choice of frame, and every square root of `−p` of trace zero would go to a conjugate of
`frickeM p`. What the join adds is that the element so written is the FLT tree's uniformiser, through `cd_shift_jB` and
`cd_shift_jA`; all the arithmetic is in those.

What is not here: the uniformiser at primes outside the two families (`2`, `13`, and `p ≡ 1 mod 12`), where the tree has no global
stand-in; the map on the adelic `π` itself, which lives at the finite places while these matrices live at `∞`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalfTurns

open Matrix RH.PenroseSky
open scoped Quaternion TensorProduct
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld RH.Thesis.Ricci.CMOrders

/-! ## 1. The map -/

section Rep

variable {a b : ℚ}

/-- The matrix of `x ∈ ℍ[ℚ, a, b]`, for `α² = a` and `β β' = b`. -/
def qMat (α β β' : ℂ) (x : ℍ[ℚ, a, b]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x.re : ℂ) + α * x.imI, β * x.imJ + α * β * x.imK; β' * x.imJ - α * β' * x.imK, (x.re : ℂ) - α * x.imI]

theorem qMat_one (α β β' : ℂ) : qMat α β β' (1 : ℍ[ℚ, a, b]) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qMat]

theorem qMat_zero (α β β' : ℂ) : qMat α β β' (0 : ℍ[ℚ, a, b]) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qMat]

theorem qMat_add (α β β' : ℂ) (x y : ℍ[ℚ, a, b]) : qMat α β β' (x + y) = qMat α β β' x + qMat α β β' y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qMat] <;> ring

/-- **The map is multiplicative.** -/
theorem qMat_mul {α β β' : ℂ} (ha : (a : ℂ) = α ^ 2) (hb : (b : ℂ) = β * β') (x y : ℍ[ℚ, a, b]) :
    qMat α β β' (x * y) = qMat α β β' x * qMat α β β' y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qMat, Matrix.mul_apply, Fin.sum_univ_two, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    (try simp only [ha, hb]) <;> ring

/-- **The map as a ring map** `ℍ[ℚ, a, b] → M₂(ℂ)`. -/
def qRep (α β β' : ℂ) (ha : (a : ℂ) = α ^ 2) (hb : (b : ℂ) = β * β') : ℍ[ℚ, a, b] →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := qMat α β β'
  map_one' := qMat_one α β β'
  map_mul' := qMat_mul ha hb
  map_zero' := qMat_zero α β β'
  map_add' := qMat_add α β β'

theorem qRep_apply (α β β' : ℂ) (ha : (a : ℂ) = α ^ 2) (hb : (b : ℂ) = β * β') (x : ℍ[ℚ, a, b]) :
    qRep α β β' ha hb x = qMat α β β' x := rfl

/-- **The determinant is the reduced norm.** -/
theorem qMat_det {α β β' : ℂ} (ha : (a : ℂ) = α ^ 2) (hb : (b : ℂ) = β * β') (x : ℍ[ℚ, a, b]) :
    (qMat α β β' x).det = ((nrd x : ℚ) : ℂ) := by
  rw [det2]
  simp [qMat, nrd]
  rw [ha, hb]
  ring

theorem qMat_trace (α β β' : ℂ) (x : ℍ[ℚ, a, b]) : (qMat α β β' x).trace = 2 * (x.re : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp [qMat]
  ring

/-- **The map is injective** when `α`, `β`, `β'` are not zero. -/
theorem qMat_injective {α β β' : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    Function.Injective (qMat (a := a) (b := b) α β β') := by
  intro x y h
  have h00 : (x.re : ℂ) + α * x.imI = y.re + α * y.imI := congrFun (congrFun h 0) 0
  have h11 : (x.re : ℂ) - α * x.imI = y.re - α * y.imI := congrFun (congrFun h 1) 1
  have h01 : β * (x.imJ : ℂ) + α * β * x.imK = β * y.imJ + α * β * y.imK := congrFun (congrFun h 0) 1
  have h10 : β' * (x.imJ : ℂ) - α * β' * x.imK = β' * y.imJ - α * β' * y.imK := congrFun (congrFun h 1) 0
  have hre : (x.re : ℂ) = y.re := by linear_combination (h00 + h11) / 2
  have hI : α * (x.imI : ℂ) = α * y.imI := by linear_combination (h00 - h11) / 2
  have hJ : β * β' * (x.imJ : ℂ) = β * β' * y.imJ := by linear_combination (β' * h01 + β * h10) / 2
  have hK : α * β * β' * (x.imK : ℂ) = α * β * β' * y.imK := by linear_combination (β' * h01 - β * h10) / 2
  ext
  · exact_mod_cast hre
  · exact_mod_cast mul_left_cancel₀ hα hI
  · exact_mod_cast mul_left_cancel₀ (mul_ne_zero hβ hβ') hJ
  · exact_mod_cast mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hα hβ) hβ') hK

end Rep

/-! ## 2. Two frames -/

section Frames

variable {a b : ℚ}

/-- **In the frame `α = is`, `β = β' = it` the units are the three half-turns**: `i ↦ s · sheetM`, `j ↦ t · dualM`,
`k ↦ st · crossM`. -/
theorem units_are_half_turns (s t : ℝ) :
    qMat (a := a) (b := b) (Complex.I * s) (Complex.I * t) (Complex.I * t) ⟨0, 1, 0, 0⟩ = (s : ℂ) • sheetM ∧
      qMat (a := a) (b := b) (Complex.I * s) (Complex.I * t) (Complex.I * t) ⟨0, 0, 1, 0⟩ = (t : ℂ) • dualM ∧
      qMat (a := a) (b := b) (Complex.I * s) (Complex.I * t) (Complex.I * t) ⟨0, 0, 0, 1⟩ =
        ((s * t : ℝ) : ℂ) • crossM := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [qMat, sheetM, dualM, crossM] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **In the frame `β = −1`, `β' = p` the element `j` is Fricke's matrix at `p`.** -/
theorem qMat_j_fricke (α p : ℂ) : qMat (a := a) (b := b) α (-1) p ⟨0, 0, 1, 0⟩ = frickeM p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qMat, frickeM]

/-- In that frame with `α = i`, the element `i` is the sheet swap. -/
theorem qMat_i_sheet (β β' : ℂ) : qMat (a := a) (b := b) Complex.I β β' ⟨0, 1, 0, 0⟩ = sheetM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qMat, sheetM]

/-- The matrix that carries one frame to the other, `D = diag(i, √p)`. -/
def splitD (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, (Real.sqrt p : ℂ)]

/-- **The two frames differ by `D`**: `qMat α (−1) p x · D = D · qMat α (i√p) (i√p) x` for every `x`. -/
theorem split_conj {p : ℝ} (hp : 0 ≤ p) (α : ℂ) (x : ℍ[ℚ, a, b]) :
    qMat α (-1) p x * splitD p =
      splitD p * qMat α (Complex.I * Real.sqrt p) (Complex.I * Real.sqrt p) x := by
  have hs : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = p := by rw [← Complex.ofReal_pow, Real.sq_sqrt hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMat, splitD, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq, hs] <;> ring

theorem exp_half_log {p : ℝ} (hp : 0 < p) : Real.exp (Real.log p / 2) = Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
  congr 1
  ring

/-- **`D` acts on the sky as the boost by `−½ log p`, turned by a quarter.** -/
theorem sky_splitD {p : ℝ} (hp : 0 < p) (w : ℂ) :
    sky (splitD p) w = sky (boost (((-(Real.log p / 2) : ℝ) : ℂ) + Complex.I * (Real.pi / 2))) w := by
  rw [boost_sky, Complex.exp_add]
  have h1 : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
    rw [show Complex.I * (Real.pi / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two, zero_add, one_mul]
  have h2 : Complex.exp (((-(Real.log p / 2) : ℝ) : ℂ)) = ((Real.sqrt p : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_exp, Real.exp_neg, exp_half_log hp, Complex.ofReal_inv]
  rw [h1, h2]
  show (Complex.I * w + 0) / (0 * w + ((Real.sqrt p : ℝ) : ℂ)) = _
  rw [add_zero, zero_mul, zero_add]
  ring

end Frames

/-! ## 3. The join -/

section Join

/-- **The FLT tree's uniformiser is Fricke's matrix, family `(−1, −p)`, `p = 4m + 3`.** With the algebra definite and ramified
exactly at `p`: the global `γ = j` lies in the FLT tree's prime Hecke set `πU`, the class-set shift by the FLT tree's `π` is the
shift by `γ`, and an injective ring map of the algebra into `2 × 2` complex matrices sends `γ` to `frickeM p` and `i` to the
sheet swap; the image of `γ` squares to `−p`. -/
theorem uniformiser_is_fricke_jB (m : ℤ) (p : ℕ) [Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3)
    (hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (m : ℚ) + 3)) p) :
    ∃ γ : (BB m)ˣ, (γ : BB m) = jB m ∧
      Submodule.finiteIdeleDiagonal (BB m) γ ∈ primeHeckeSet (Lam1 m) p ∧
      (∃ π : (BB m ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam1 m) p = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam1 m), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam1 m)) (Submodule.finiteIdeleDiagonal (BB m) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam1 m)) π) ∧
      ∃ ρ : BB m →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧ ρ γ = frickeM p ∧
        ρ ⟨0, 1, 0, 0⟩ = sheetM ∧ ρ γ * ρ γ = -((p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨γ, hγ, hmem, hπ⟩ := RH.CdBalance.cd_shift_jB m p hpm hdef
  have hpC : (p : ℂ) = 4 * (m : ℂ) + 3 := by exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) hpm
  have ha : (((-1 : ℚ)) : ℂ) = Complex.I ^ 2 := by rw [Complex.I_sq]; push_cast; ring
  have hb : ((-(4 * (m : ℚ) + 3) : ℚ) : ℂ) = -1 * (p : ℂ) := by rw [hpC]; push_cast; ring
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hj : qRep Complex.I (-1) p ha hb (γ : BB m) = frickeM p := by
    rw [qRep_apply, hγ]
    exact qMat_j_fricke _ _
  refine ⟨γ, hγ, hmem, hπ, qRep Complex.I (-1) p ha hb,
    qMat_injective Complex.I_ne_zero (neg_ne_zero.2 one_ne_zero) hp0, hj, qMat_i_sheet _ _, ?_⟩
  rw [hj, frickeM_sq]

/-- **The FLT tree's uniformiser is Fricke's matrix, family `(−3, −p)`, `p = 3m + 2` odd.** As `uniformiser_is_fricke_jB`, with
`i` sent to `√3` times the sheet swap. -/
theorem uniformiser_is_fricke_jA (m : ℤ) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpm : (p : ℤ) = 3 * m + 2)
    (hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (m : ℚ) + 2)) p) :
    ∃ γ : (BA m)ˣ, (γ : BA m) = jA m ∧
      Submodule.finiteIdeleDiagonal (BA m) γ ∈ primeHeckeSet (Lam0 m) p ∧
      (∃ π : (BA m ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam0 m) p = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam0 m), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam0 m)) (Submodule.finiteIdeleDiagonal (BA m) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam0 m)) π) ∧
      ∃ ρ : BA m →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧ ρ γ = frickeM p ∧
        ρ ⟨0, 1, 0, 0⟩ = ((Real.sqrt 3 : ℝ) : ℂ) • sheetM ∧
        ρ γ * ρ γ = -((p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨γ, hγ, hmem, hπ⟩ := RH.CdBalance.cd_shift_jA m p hp2 hpm hdef
  have hpC : (p : ℂ) = 3 * (m : ℂ) + 2 := by exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) hpm
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha : (((-3 : ℚ)) : ℂ) = (Complex.I * (Real.sqrt 3 : ℝ)) ^ 2 := by
    rw [mul_pow, Complex.I_sq, h3]; push_cast; ring
  have hb : ((-(3 * (m : ℚ) + 2) : ℚ) : ℂ) = -1 * (p : ℂ) := by rw [hpC]; push_cast; ring
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hα : Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne')
  have hj : qRep (Complex.I * (Real.sqrt 3 : ℝ)) (-1) p ha hb (γ : BA m) = frickeM p := by
    rw [qRep_apply, hγ]
    exact qMat_j_fricke _ _
  refine ⟨γ, hγ, hmem, hπ, qRep (Complex.I * (Real.sqrt 3 : ℝ)) (-1) p ha hb,
    qMat_injective hα (neg_ne_zero.2 one_ne_zero) hp0, hj, ?_, ?_⟩
  · rw [qRep_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [qMat, sheetM] <;> ring
  · rw [hj, frickeM_sq]

/-- **At `3`**: the FLT tree's uniformiser in `(−1, −3)` is Fricke's matrix at `3`. -/
theorem uniformiser_is_fricke_three :
    ∃ γ : (BB 0)ˣ, (γ : BB 0) = jB 0 ∧ Submodule.finiteIdeleDiagonal (BB 0) γ ∈ primeHeckeSet (Lam1 0) 3 ∧
      (∃ π : (BB 0 ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam1 0) 3 = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam1 0), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam1 0)) (Submodule.finiteIdeleDiagonal (BB 0) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam1 0)) π) ∧
      ∃ ρ : BB 0 →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧ ρ γ = frickeM 3 ∧
        ρ ⟨0, 1, 0, 0⟩ = sheetM ∧ ρ γ * ρ γ = -((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := uniformiser_is_fricke_jB 0 3 (by norm_num)
    (by convert RH.CdData.isDefiniteRamifiedExactlyAt_three using 2; norm_num)
  push_cast at h
  exact h

/-- **At `7`**: the FLT tree's uniformiser in `(−1, −7)` is Fricke's matrix at `7`. -/
theorem uniformiser_is_fricke_seven :
    ∃ γ : (BB 1)ˣ, (γ : BB 1) = jB 1 ∧ Submodule.finiteIdeleDiagonal (BB 1) γ ∈ primeHeckeSet (Lam1 1) 7 ∧
      (∃ π : (BB 1 ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam1 1) 7 = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam1 1), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam1 1)) (Submodule.finiteIdeleDiagonal (BB 1) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam1 1)) π) ∧
      ∃ ρ : BB 1 →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧ ρ γ = frickeM 7 ∧
        ρ ⟨0, 1, 0, 0⟩ = sheetM ∧ ρ γ * ρ γ = -((7 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := uniformiser_is_fricke_jB 1 7 (by norm_num)
    (by convert RH.CdData.isDefiniteRamifiedExactlyAt_seven using 2; norm_num)
  push_cast at h
  exact h

/-- **At `5`**: the FLT tree's uniformiser in `(−3, −5)` is Fricke's matrix at `5`. -/
theorem uniformiser_is_fricke_five :
    ∃ γ : (BA 1)ˣ, (γ : BA 1) = jA 1 ∧ Submodule.finiteIdeleDiagonal (BA 1) γ ∈ primeHeckeSet (Lam0 1) 5 ∧
      (∃ π : (BA 1 ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam0 1) 5 = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam0 1), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam0 1)) (Submodule.finiteIdeleDiagonal (BA 1) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam0 1)) π) ∧
      ∃ ρ : BA 1 →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧ ρ γ = frickeM 5 ∧
        ρ ⟨0, 1, 0, 0⟩ = ((Real.sqrt 3 : ℝ) : ℂ) • sheetM ∧
        ρ γ * ρ γ = -((5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := uniformiser_is_fricke_jA 1 5 (by norm_num) (by norm_num)
    (by convert RH.CdData.isDefiniteRamifiedExactlyAt_five using 2; norm_num)
  push_cast at h
  exact h

/-- **At `167`**: the FLT tree's uniformiser in `(−1, −167)` is Fricke's matrix at `167`. -/
theorem uniformiser_is_fricke_167 :
    ∃ γ : (BB 41)ˣ, (γ : BB 41) = jB 41 ∧ Submodule.finiteIdeleDiagonal (BB 41) γ ∈ primeHeckeSet (Lam1 41) 167 ∧
      (∃ π : (BB 41 ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam1 41) 167 = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam1 41), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam1 41)) (Submodule.finiteIdeleDiagonal (BB 41) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam1 41)) π) ∧
      ∃ ρ : BB 41 →+* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧ ρ γ = frickeM 167 ∧
        ρ ⟨0, 1, 0, 0⟩ = sheetM ∧ ρ γ * ρ γ = -((167 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have h := uniformiser_is_fricke_jB 41 167 (by norm_num)
    (by convert RH.CdData.isDefiniteRamifiedExactlyAt_167 using 2; norm_num)
  push_cast at h
  exact h

end Join

end RH.HalfTurns

#print axioms RH.HalfTurns.qMat_mul
#print axioms RH.HalfTurns.qMat_det
#print axioms RH.HalfTurns.qMat_injective
#print axioms RH.HalfTurns.units_are_half_turns
#print axioms RH.HalfTurns.qMat_j_fricke
#print axioms RH.HalfTurns.split_conj
#print axioms RH.HalfTurns.sky_splitD
#print axioms RH.HalfTurns.uniformiser_is_fricke_jB
#print axioms RH.HalfTurns.uniformiser_is_fricke_jA
#print axioms RH.HalfTurns.uniformiser_is_fricke_three
#print axioms RH.HalfTurns.uniformiser_is_fricke_five
#print axioms RH.HalfTurns.uniformiser_is_fricke_seven
#print axioms RH.HalfTurns.uniformiser_is_fricke_167
