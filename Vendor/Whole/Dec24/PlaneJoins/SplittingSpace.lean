import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.SplittingPlane
import Vendor.Whole.Dec24.PlaneJoins.HalfSpacePlane
import Vendor.Nov02.E8Hodge
import Vendor.Whole.Dec14.LeechLattice.LeechLattice
import New.Exchange.EqualRankValue
import New.Seesaw.EdgePair
import Lib.SiegelWeil.Formula.ZeroTermHeight
import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs

/-!
# The step's splitting in an actual grh-compact space

# The step's splitting in an actual grh-compact space

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"; the coordinator: "prove
the three things you listed as not done, and read the files you left unread".

`SplittingPlane` put the Kneser step into grh-compact's language for a `Space V` assumed to carry the base-changed form.
This file builds the space and proves what `SplittingPlane` left open.

**1. The space.** `spCholesky` (Mathlib's LDL decomposition), `spInfPoint`, `spFinPoint` (grh-compact's
`exists_orthonormal_Ô`), and **`spSpace`**: for an integral symmetric unimodular positive definite `Jz`, the grh-compact
`Space E (Fin k) 1` with matrix `Jz`. Its point is `mkAdelicGL (a, k)`, and `gram_point` is `gram_mkAdelicGL`, as in
`hypSpace` and `exists_spaceY`. `spSpace_J`: its matrix is `J.map (Rat.castHom E)`. `spSpace_x_fin`: the finite part of
the point lies in `GL_n(Ô)`. The tree's forms: `spaceE8` (Mathlib's `CartanMatrix.E₈`, the tree's
`e8_posDef_vendored`), `spaceE8E8` (grh-compact's `Space.sum`), `spaceLeech` (`spLeech_posDef` from `leech_gram`,
`leechM_mul_N`; `spLeech_symm`). `spSpace_hypSum_J` and **`spStepSplittingOf`** are `spHypSum_J` and
`spStepSplitting` for the actual space, with no `V` assumed.

**2. Adapted away from `p`.**
* `spNbr_int`, `spStep_int`: `p` times the step matrix is integral, for an even integral `Jz`.
* `spHypSum_x_int`: the point of `hypSum Unit V` is integral (grh-compact's `isOrthoIntegral_hypSpace`).
* `spMove_frame`: the frame of a moved splitting is the moved frame.
* **`spStep_frame_int`**: `p` times the finite part of the adelic frame of `spStepSplittingOf` lies in `Ô`.
* **`spStep_frame_int_at`**: at every finite place `w` with `v(p) = 1`, that frame is integral. This is the finite half
  of `IsBaseAdapted`, place by place.
* At `p`: **`spInv_not_mem_Ô`** (through grh-compact's `algebraMap_mem_Ô`) and `spBoost_apply_e` show the boost's entry
  `p⁻¹` is not integral. `RH.PlaneJoins.spStep_lattice` shows the frame's lattice is the neighbour's.

**3. The moves are grh-compact's group elements.**
* `spFrame_ext`: from `sum_frame_mul_coord_eq_one`.
* **`spLevi_eq`**: a rational isometry scaling `k` by `m`, `l` by `m*⁻¹` and fixing `i` is `levi (m, 1)`.
* `spRadical_mul_lAdelic` and **`spRadical_eq`**: an isometry fixing `k`, with `i ↦ i − k u*J₀` and
  `l ↦ l + i u − k ½u*J₀u`, is `radicalElt (x₀⁻¹(−u)) 0`.
* `spShearF_frames`, `spShearE_frames`: the shears on the rational frames.
* **`spBoost_levi`**, **`spShearF_radical`**, **`spShearE_radical`**: in `hypSum Unit V`, the boost is `levi (p, 1)` of
  `removePlanes Unit V`, and the shears are `radicalElt` of `removePlanes` and of its `symm`, each in `Γ`
  (`radicalElt_mem_Gamma`, `levi_mem_Γ`: `spBoost_mem_Γ`).
* **`spStep_moves`**: the step is their product. `spStep_mem_Γ`: the step is a rational point.
* So all three moves are rational: what fails at `p` is integrality, not membership in `Γ`.

**4. The two splittings.**
* **`spWitt_step`**: the element of `spWitt_splittings` is the step itself.
* **`spStep_zeroTerm`**: for `isometrySplitting γ ∘ removePlanes`, the zero term is in stages (grh-compact's
  `zeroTerm_comp`).
* `spRemovePlanes_adapted`: `removePlanes Unit V` meets `[IsBaseAdapted A]`, the hypothesis of
  `exists_stdExchange_removing_planes` and `exchange_of_partners`. The moved splitting meets it only away from `p`
  (§2).

**5. `lastPair` beside the step.**
* **`spLastPair_incl`**: its inclusion matrix is the index inclusion with the last column divided by `p` (by `rfl`).
* `spLastPair_gram`: that column has the target's Gram entry (`gram_incl`).
* **`spStep_vp`**: the step's `p⁻¹` direction is the shear along `v/p`, of norm `B(v/p, v/p) = 2z`.

**6. OpenAI's split form.** **`spFramesJ_pm`**: `Frames.J` is null on `(x, x)` and on `(x, −x)` (Launch's `pm`, its
`J_pm_same`), and pairs them by `2 x·y`. **`spFramesJ_plane`**: on their span it is `2 (x·x)` times `formR` of
`HalfSpacePlane`.

Why it is here: the coordinator's list of what `SplittingPlane` left undone, done in Lean.

Not here:
* The archimedean half of `IsBaseAdapted` for the moved frame. The boost is not unitary for the positive form at
  infinity, and nothing is claimed there.
* A Gram matrix of `D16⁺` in a lattice basis: none is in the tree. `D16⁺ ⊕ U ≅ E₈ ⊕ E₈ ⊕ U` is
  `RH.D16Rung.e8e8_d16_rank18`, over `ℚ`.
* `siegel_weil`: it needs a complete splitting, a complement of rank `0`.
* `exchange_of_partners` applied to the moved splitting: it needs `IsBaseAdapted`, which holds only away from `p`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneJoins

open Matrix RH.D16Rung

/-! ## 1. The space of an even unimodular positive definite form -/

section Point

/-- **Cholesky over `ℝ`** (from Mathlib's LDL decomposition): a positive definite `S` has `a` with `aᵀ S a = 1`. -/
theorem spCholesky {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    ∃ a : Matrix (Fin k) (Fin k) ℝ, aᵀ * S * a = 1 := by
  have hE : ∀ i j, (LDL.lowerInv hS * S * (LDL.lowerInv hS)ᵀ) i j =
      if i = j then LDL.diagEntries hS i else 0 := by
    intro i j
    have h := congrFun (congrFun (LDL.diag_eq_lowerInv_conj hS) i) j
    rw [conjTranspose_eq_transpose_of_trivial] at h
    rw [← h]
    simp [LDL.diag, diagonal_apply]
  have hdet : (LDL.lowerInv hS).det ≠ 0 := by
    have h := @isUnit_det_of_invertible (Fin k) ℝ _ (fun a b => LinearOrder.toDecidableEq a b) _
      (LDL.lowerInv hS) (LDL.invertibleLowerInv hS)
    convert h.ne_zero
  have hd : ∀ i, 0 < LDL.diagEntries hS i := by
    intro i
    have hL : (fun j => LDL.lowerInv hS i j) ≠ 0 := by
      intro h0
      exact hdet (det_eq_zero_of_row_eq_zero i (fun j => congrFun h0 j))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hS).2 hL
    have hst : star (fun j => LDL.lowerInv hS i j) = fun j => LDL.lowerInv hS i j := star_trivial _
    rw [hst] at hpos
    have h2 := hE i i
    rw [if_pos rfl, mul_mul_apply, transpose_transpose] at h2
    rw [← h2]
    exact hpos
  set M := LDL.lowerInv hS * S * (LDL.lowerInv hS)ᵀ with hM
  set D : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of (fun i j => if i = j then (Real.sqrt (LDL.diagEntries hS i))⁻¹ else 0) with hDdef
  refine ⟨(LDL.lowerInv hS)ᵀ * D, ?_⟩
  have e : ((LDL.lowerInv hS)ᵀ * D)ᵀ * S * ((LDL.lowerInv hS)ᵀ * D) = Dᵀ * M * D := by
    simp only [hM, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [e]
  ext i j
  simp only [mul_apply, transpose_apply, hDdef, of_apply, hE, one_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  by_cases h : i = j
  · subst h
    have hdi := hd i
    have hs : Real.sqrt (LDL.diagEntries hS i) ≠ 0 := (Real.sqrt_pos.2 hdi).ne'
    simp only [if_true]
    field_simp
    exact (Real.sq_sqrt hdi.le).symm
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- The archimedean point: `a ∈ GL_n(ℂ)` with `aᴴ S a = 1`. -/
theorem spInfPoint {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    ∃ a : GL (Fin k) ℂ, a.1ᴴ * S.map Complex.ofRealHom * a.1 = 1 := by
  obtain ⟨a, ha⟩ := spCholesky hS
  have hA : (a.map Complex.ofRealHom)ᴴ = aᵀ.map Complex.ofRealHom := by
    ext i j; simp [conjTranspose_apply]
  have h : (a.map Complex.ofRealHom)ᴴ * S.map Complex.ofRealHom * a.map Complex.ofRealHom = 1 := by
    rw [hA, ← Matrix.map_mul, ← Matrix.map_mul, ha, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨⟨_, _, mul_eq_one_comm.1 h, h⟩, h⟩

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The finite point: an integral `k ∈ GL_n(Ô)` with `kᴴ J k = 1`, from grh-compact's `exists_orthonormal_Ô`. -/
theorem spFinPoint {n : Type} [Fintype n] {Jz : Matrix n n ℤ} (hsym : Jzᵀ = Jz)
    (hdet : IsUnit Jz.det) :
    ∃ k ∈ intGL n (Ô E), k.1ᴴ * Jz.map (Int.castRingHom (𝔸f E)) * k.1 = 1 := by
  apply exists_orthonormal_Ô
  have h1 : Jz.map (Int.castRingHom (𝔸f E)) * Jz⁻¹.map (Int.castRingHom (𝔸f E)) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨?_, ⟨Jz.map (Int.castRingHom (𝔸f E)), Jz⁻¹.map (Int.castRingHom (𝔸f E)), h1,
    mul_eq_one_comm.1 h1⟩, mem_intGL.2 ⟨fun i j => ?_, fun i j => ?_⟩, rfl⟩
  · ext i j
    have hij := congrFun (congrFun hsym i) j
    rw [transpose_apply] at hij
    simp only [conjTranspose_apply, map_apply, eq_intCast, star_intCast, hij]
  · simpa using intCast_mem (Ô E) (Jz i j)
  · simpa using intCast_mem (Ô E) (Jz⁻¹ i j)

/-- **The space of a positive definite unimodular integral form** over a CM field with Weil data: grh-compact's
`Space` with matrix `Jz`, built with their `mkAdelicGL` and `gram_mkAdelicGL`. -/
def spSpace (E : Type) [Field E] [CMType E] [WeilData E] {k : ℕ} (Jz : Matrix (Fin k) (Fin k) ℤ) (hsym : Jzᵀ = Jz)
    (hdet : IsUnit Jz.det) (hpos : (Jz.map (Int.cast : ℤ → ℝ)).PosDef) : Space E (Fin k) 1 :=
  ⟨Jz.map (Int.cast : ℤ → E), mkAdelicGL (fun _ => (spInfPoint hpos).choose, (spFinPoint (E := E) hsym hdet).choose),
    gram_mkAdelicGL (fun w => by
      have h := (spInfPoint hpos).choose_spec
      have e : (Jz.map (Int.cast : ℤ → E)).map (Φ w) = (Jz.map (Int.cast : ℤ → ℝ)).map Complex.ofRealHom := by
        ext i j; simp
      rw [e, h]
      simp [signMatrix])
      (by
        have h := (spFinPoint (E := E) hsym hdet).choose_spec.2
        have e : (Jz.map (Int.cast : ℤ → E)).map ((↑) : E → 𝔸f E) = Jz.map (Int.castRingHom (𝔸f E)) := by
          ext i j; simp
        rw [e]
        exact h)⟩

theorem spSpace_J {k : ℕ} (Jz : Matrix (Fin k) (Fin k) ℤ) (hsym : Jzᵀ = Jz) (hdet : IsUnit Jz.det)
    (hpos : (Jz.map (Int.cast : ℤ → ℝ)).PosDef) :
    (spSpace E Jz hsym hdet hpos).J = (Jz.map (Int.cast : ℤ → ℚ)).map (Rat.castHom E) := by
  ext i j; simp [spSpace]

/-- The finite part of the point of `spSpace` and of its inverse lie in `GL_n(Ô)`. -/
theorem spSpace_x_fin {k : ℕ} (Jz : Matrix (Fin k) (Fin k) ℤ) (hsym : Jzᵀ = Jz) (hdet : IsUnit Jz.det)
    (hpos : (Jz.map (Int.cast : ℤ → ℝ)).PosDef) :
    (∀ i j, ((spSpace E Jz hsym hdet hpos).x.1 i j).2 ∈ Ô E) ∧
      ∀ i j, ((spSpace E Jz hsym hdet hpos).x⁻¹.1 i j).2 ∈ Ô E := by
  have hk := (mem_intGL.1 (spFinPoint (E := E) hsym hdet).choose_spec.1)
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa [spSpace] using hk.1 i j
  · rw [spSpace, ← map_inv]
    simpa using hk.2 i j

end Point

/-! ### The tree's forms -/

section Forms

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- **`E₈`** as a grh-compact space (Mathlib's `CartanMatrix.E₈`, the tree's `e8_posDef_vendored`). -/
def spaceE8 : Space E (Fin 8) 1 :=
  spSpace E CartanMatrix.E₈ CartanMatrix.E₈_transpose (by convert (isUnit_one : IsUnit (1 : ℤ)); convert CartanMatrix.E₈_det <;> first | rfl | exact Subsingleton.elim _ _)
    (by convert RH.E8Hodge.e8_posDef_vendored using 1; ext i j; simp [RH.E8Hodge.C8_apply])

/-- **`E₈ ⊕ E₈`**, grh-compact's orthogonal sum of two copies. -/
def spaceE8E8 : Space E (Fin 8 ⊕ Fin 8) (1 ⊕ᵥ 1) := (spaceE8 E).sum (spaceE8 E)

/-- The Leech Gram matrix is positive definite: it is `(1/8) Mᵀᴴ Mᵀ` for the invertible generator matrix `M`
(`RH.LeechLattice.leech_gram`, `leechM_mul_N`). -/
theorem spLeech_posDef : (RH.LeechLattice.leechGram.map (Int.cast : ℤ → ℝ)).PosDef := by
  set A := (RH.LeechLattice.leechMᵀ).map (Int.castRingHom ℝ)
  have hA : Aᴴ * A = (8 : ℝ) • RH.LeechLattice.leechGram.map (Int.castRingHom ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [A, ← Matrix.transpose_map, transpose_transpose, ← Matrix.map_mul, RH.LeechLattice.leech_gram]
    ext i j
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast]
    push_cast; ring
  have hinj : Function.Injective A.mulVec := by
    set B := (RH.LeechLattice.leechNᵀ).map (Int.castRingHom ℝ)
    have hBA : ((8 : ℝ)⁻¹ • B) * A = 1 := by
      rw [Matrix.smul_mul]
      have hMN : RH.LeechLattice.leechM * RH.LeechLattice.leechN = (8 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by
        ext i j
        have h := congrFun (congrFun RH.LeechLattice.leechM_mul_N i) j
        by_cases hij : i = j
        · subst hij; simpa using h
        · simpa [hij] using h
      simp only [A, B, ← Matrix.map_mul, ← transpose_mul, hMN]
      ext i j
      simp only [Matrix.smul_apply, map_apply, transpose_apply, one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    intro x y hxy
    have := congrArg (((8 : ℝ)⁻¹ • B) *ᵥ ·) hxy
    simpa [mulVec_mulVec, hBA] using this
  have hP := (Matrix.PosDef.conjTranspose_mul_self A hinj).smul (show (0 : ℝ) < 8⁻¹ by norm_num)
  rw [hA, smul_smul] at hP
  convert hP using 1
  ext i j; simp

theorem spLeech_symm : RH.LeechLattice.leechGramᵀ = RH.LeechLattice.leechGram := by
  rw [RH.LeechLattice.leech_gram_U, transpose_add, transpose_transpose, add_comm]

/-- **The Leech lattice** as a grh-compact space. -/
def spaceLeech : Space E (Fin 24) 1 :=
  spSpace E RH.LeechLattice.leechGram spLeech_symm
    (Matrix.isUnit_det_of_left_inverse (B := RH.LeechLattice.leechGramInv)
      (by
        ext i j
        have h := congrFun (congrFun RH.LeechLattice.leech_gram_inv i) j
        by_cases hij : i = j
        · subst hij; simpa using h
        · simpa [hij] using h)) spLeech_posDef

end Forms

/-! ## 2. The joins of `SplittingPlane` for the actual space -/

section Actual

variable {E : Type} [Field E] [CMType E] [WeilData E] {k : ℕ} (Jz : Matrix (Fin k) (Fin k) ℤ) (hsym : Jzᵀ = Jz)
  (hdet : IsUnit Jz.det) (hpos : (Jz.map (Int.cast : ℤ → ℝ)).PosDef)

include hsym in
theorem spJz_symm (x y : Fin k → ℚ) :
    frm (Jz.map (Int.cast : ℤ → ℚ)) x y = frm (Jz.map (Int.cast : ℤ → ℚ)) y x :=
  spFrm_symm (by rw [← Matrix.transpose_map, hsym]) x y

/-- `hypSum Unit V` for the actual space is `Jz` plus the plane. -/
theorem spSpace_hypSum_J :
    (hypSum Unit (spSpace E Jz hsym hdet hpos)).J =
      ((Jp (Jz.map (Int.cast : ℤ → ℚ))).map (Rat.castHom E)).submatrix (spIdx2 (Fin k)) (spIdx2 (Fin k)) :=
  spHypSum_J _ _ (spSpace_J Jz hsym hdet hpos)

/-- **The step's splitting of the actual space**: `removePlanes Unit V` moved by the step, a splitting of
`hypSum Unit V` over `V = spSpace E Jz`, with no `V` assumed. -/
def spStepSplittingOf {p : ℚ} (hp : p ≠ 0) (v y : Fin k → ℚ) :
    (hypSum Unit (spSpace E Jz hsym hdet hpos)).Splitting (spSpace E Jz hsym hdet hpos) Unit :=
  spStepSplitting _ _ (spSpace_J Jz hsym hdet hpos) (spJz_symm Jz hsym) hp v y

end Actual

/-! ## 3. Integral away from `p`, and the neighbour at `p` -/

section Integral

variable {n : Type*} [Fintype n]

/-- An integer vector in `ℚⁿ`. -/
abbrev zq (z : n → ℤ) : n → ℚ := fun i => (z i : ℚ)

theorem spFrm_int (Jz : Matrix n n ℤ) (x y : n → ℤ) :
    frm (Jz.map (Int.cast : ℤ → ℚ)) (zq x) (zq y) = ((x ⬝ᵥ Jz *ᵥ y : ℤ) : ℚ) := by
  simp [frm, dotProduct, mulVec, Finset.mul_sum]

/-- **`p` times the step of an integral vector is integral**, for an even integral form. -/
theorem spNbr_int (Jz : Matrix n n ℤ) (hev : ∀ z : n → ℤ, 2 ∣ z ⬝ᵥ Jz *ᵥ z) {p : ℕ} (hp : p ≠ 0)
    (vz yz xz : n → ℤ) (az bz : ℤ) (r : n ⊕ Fin 2) :
    ∃ m : ℤ, (p : ℚ) * tov (nbrIso (frm (Jz.map (Int.cast : ℤ → ℚ))) p (zq vz) (zq yz)
      (zq xz, (az : ℚ), (bz : ℚ))) r = m := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨ey, hey⟩ := hev yz
  obtain ⟨ev, hev'⟩ := hev vz
  rw [nbrIso_apply _ hp']
  simp only [spFrm_int, hey, hev']
  rcases r with i | i
  · refine ⟨p * (xz i + az * yz i + (bz - (xz ⬝ᵥ Jz *ᵥ yz) - az * ey) * vz i), ?_⟩
    simp only [tov, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zq]
    push_cast; ring
  · fin_cases i
    · refine ⟨az - (xz ⬝ᵥ Jz *ᵥ vz) - az * (yz ⬝ᵥ Jz *ᵥ vz) - (bz - (xz ⬝ᵥ Jz *ᵥ yz) - az * ey) * ev, ?_⟩
      simp only [tov, Sum.elim_inr]
      simp
      all_goals (push_cast; field_simp; try ring)
    · refine ⟨p * (p * (bz - (xz ⬝ᵥ Jz *ᵥ yz) - az * ey)), ?_⟩
      simp only [tov, Sum.elim_inr]
      simp
      all_goals (push_cast; try ring)

/-- **`p` times the step matrix is integral** (`J = Jz` even integral, `v`, `y` integral). -/
theorem spStep_int (Jz : Matrix n n ℤ) (hev : ∀ z : n → ℤ, 2 ∣ z ⬝ᵥ Jz *ᵥ z) {p : ℕ} (hp : p ≠ 0)
    (vz yz : n → ℤ) (r c : n ⊕ Fin 2) :
    ∃ m : ℤ, (p : ℚ) * spStep (Jz.map (Int.cast : ℤ → ℚ)) p (zq vz) (zq yz) r c = m := by
  have h := congrFun (spStep_mulVec (Jz.map (Int.cast : ℤ → ℚ)) p (zq vz) (zq yz) (spFromv (Pi.single c 1))) r
  rw [spTov_fromv] at h
  let sc : n ⊕ Fin 2 → ℤ := Pi.single c 1
  have hsc : ∀ r', ((sc r' : ℤ) : ℚ) = (Pi.single c (1 : ℚ) : n ⊕ Fin 2 → ℚ) r' := by
    intro r'; simp only [sc, Pi.single_apply]; split_ifs <;> simp
  have hX : spFromv (Pi.single c (1 : ℚ)) = (zq (fun i => sc (Sum.inl i)),
      ((sc (Sum.inr 0) : ℤ) : ℚ), ((sc (Sum.inr 1) : ℤ) : ℚ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; exact (hsc _).symm
    · exact (hsc _).symm
    · exact (hsc _).symm
  rw [hX] at h
  obtain ⟨m, hm⟩ := spNbr_int Jz hev hp vz yz _ _ _ r
  refine ⟨m, ?_⟩
  rw [← hm, ← h, Matrix.mulVec_single_one]
  rfl

/-- **At `p` the boost is not integral**: its entry `p⁻¹` is not in `Ô` for `p ≥ 2`
(grh-compact's `algebraMap_mem_Ô`). -/
theorem spInv_not_mem_Ô {E : Type} [Field E] [CMType E] {p : ℕ} (hp : 2 ≤ p) :
    algebraMap E (𝔸f E) ((p : E)⁻¹) ∉ Ô E := by
  rw [algebraMap_mem_Ô]
  intro h
  have h' : IsIntegral ℤ (algebraMap ℚ E ((p : ℚ)⁻¹)) := by simpa using h
  have h2 : IsIntegral ℤ ((p : ℚ)⁻¹) :=
    (isIntegral_algHom_iff ((Algebra.ofId ℚ E).restrictScalars ℤ) (algebraMap ℚ E).injective).1 h'
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h3 : ((p : ℤ) * m : ℚ) = 1 := by
    rw [show ((m : ℤ) : ℚ) = (p : ℚ)⁻¹ by simpa using hm]; push_cast; field_simp
  have h4 : (p : ℤ) * m = 1 := by exact_mod_cast h3
  have h5 : (p : ℤ) ∣ 1 := ⟨m, h4.symm⟩
  have h6 := Int.eq_one_of_dvd_one (by positivity) h5
  omega

theorem spBoost_apply_e (p : ℚ) : spBoost n p (Sum.inr 0) (Sum.inr 0) = p⁻¹ := by
  have h := congrFun (spBoost_mulVec (n := n) p (spFromv (Pi.single (Sum.inr 0) 1))) (Sum.inr 0)
  rw [spTov_fromv] at h
  simpa [spFromv, tov, boostU_apply, Pi.single_apply, div_eq_inv_mul] using h

end Integral

/-! ### The adelic frame of the step's splitting -/

section Adelic

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The frame of a moved splitting is the moved frame. -/
theorem spMove_frame {n n₀ p : Type} [Fintype n] [Fintype n₀] [Fintype p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
    {W : Space E n s} {V₀ : Space E n₀ s₀} (D : W.Splitting V₀ p) (g : Matrix n n E) (hg : gᴴ * W.J * g = W.J) :
    ((spMove D g hg).lAdelic.fromCols (spMove D g hg).kAdelic).fromCols (spMove D g hg).iAdelic =
      W.ratMap W g * ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic) := by
  simp only [Matrix.mul_fromCols, Space.Splitting.lAdelic, Space.Splitting.kAdelic, Space.Splitting.iAdelic]
  rw [Space.ratMap_mul_toAdele, Space.ratMap_mul_toAdele, Space.ratMap_mul_ratMap]
  rfl

end Adelic

/-! ### The step's splitting is adapted at every finite place not above `p` -/

section AdaptedAway

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The finite parts of the point of `hypSum Unit V` and its inverse are integral when those of `V` are
(grh-compact's `isOrthoIntegral_hypSpace`). -/
theorem spHypSum_x_int {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s)
    (hV : (∀ i j, (V.x.1 i j).2 ∈ Ô E) ∧ ∀ i j, (V.x⁻¹.1 i j).2 ∈ Ô E) :
    (∀ i j, ((hypSum Unit V).x.1 i j).2 ∈ Ô E) ∧ ∀ i j, ((hypSum Unit V).x⁻¹.1 i j).2 ∈ Ô E := by
  have hH := isOrthoIntegral_hypSpace (E := E) (p := Unit)
  simp only [IsOrthoIntegral] at hH
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    all_goals simp [hypSum, Space.sum, blockGL, hH.1.2, hV.1]
  · have hinv : (hypSum Unit V).x⁻¹ = blockGL ((hypSpace E Unit).x⁻¹, V.x⁻¹) := by
      rw [← Prod.inv_mk, map_inv]; rfl
    rw [hinv]
    rcases i with i | i <;> rcases j with j | j
    all_goals simp [blockGL, hH.2.2, hV.2, -Matrix.coe_units_inv]

/-- **The step's splitting is integral up to the single factor `p`**: for the actual space of an even unimodular
form, `p` times the finite part of its adelic frame `(l, k, i)` has entries in `Ô`. -/
theorem spStep_frame_int {k : ℕ} (Jz : Matrix (Fin k) (Fin k) ℤ) (hsym : Jzᵀ = Jz) (hdet : IsUnit Jz.det)
    (hpos : (Jz.map (Int.cast : ℤ → ℝ)).PosDef) (hev : ∀ z : Fin k → ℤ, 2 ∣ z ⬝ᵥ Jz *ᵥ z) {p : ℕ} (hp : p ≠ 0)
    (vz yz : Fin k → ℤ) (i j : _) :
    (p : 𝔸f E) * (((((spStepSplittingOf Jz hsym hdet hpos (p := (p : ℚ)) (by exact_mod_cast hp) (zq vz) (zq yz)).lAdelic.fromCols
      (spStepSplittingOf Jz hsym hdet hpos (p := (p : ℚ)) (by exact_mod_cast hp) (zq vz) (zq yz)).kAdelic).fromCols
      (spStepSplittingOf Jz hsym hdet hpos (p := (p : ℚ)) (by exact_mod_cast hp) (zq vz) (zq yz)).iAdelic) i j).2) ∈ Ô E := by
  set V := spSpace E Jz hsym hdet hpos
  set g := ((spStep (Jz.map (Int.cast : ℤ → ℚ)) p (zq vz) (zq yz)).map (Rat.castHom E)).submatrix
    (spIdx2 (Fin k)) (spIdx2 (Fin k)) with hgdef
  have hF := spMove_frame (removePlanes Unit V) g
    (spStep_hypSum V _ (spSpace_J Jz hsym hdet hpos) (spJz_symm Jz hsym) (by exact_mod_cast hp) (zq vz) (zq yz))
  have hframe : spStepSplittingOf Jz hsym hdet hpos (p := (p : ℚ)) (by exact_mod_cast hp) (zq vz) (zq yz) =
      spMove (removePlanes Unit V) g
        (spStep_hypSum V _ (spSpace_J Jz hsym hdet hpos) (spJz_symm Jz hsym) (by exact_mod_cast hp) (zq vz) (zq yz)) :=
    rfl
  rw [hframe, hF]
  set F := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)
  set ν := (((removePlanes Unit V).lAdelic.fromCols (removePlanes Unit V).kAdelic).fromCols
    (removePlanes Unit V).iAdelic)
  have hx := spHypSum_x_int V (spSpace_x_fin Jz hsym hdet hpos)
  have hν : ∀ a b, (ν a b).2 ∈ Ô E :=
    (IsBaseAdapted.isOrthoIntegral (D := removePlanes Unit V)).2
  have hg : ∀ a b, (p : 𝔸f E) * algebraMap E (𝔸f E) (g a b) ∈ Ô E := by
    intro a b
    obtain ⟨m, hm⟩ := spStep_int Jz hev hp vz yz (spIdx2 (Fin k) a) (spIdx2 (Fin k) b)
    have hq : (p : E) * ((spStep (Jz.map (Int.cast : ℤ → ℚ)) p (zq vz) (zq yz) (spIdx2 (Fin k) a)
        (spIdx2 (Fin k) b) : ℚ) : E) = (m : E) := by
      have := congrArg (fun q : ℚ => (q : E)) hm
      push_cast at this
      exact this
    have : (p : 𝔸f E) * algebraMap E (𝔸f E) (g a b) = ((m : ℤ) : 𝔸f E) := by
      rw [hgdef]
      simp only [submatrix_apply, map_apply, eq_ratCast]
      rw [show (p : 𝔸f E) = algebraMap E (𝔸f E) (p : E) from (map_natCast _ _).symm, ← map_mul, hq, map_intCast]
    rw [this]
    exact intCast_mem _ _
  set A := (hypSum Unit V).x⁻¹.1
  set C := (hypSum Unit V).x.1
  have h1 : (A * g.map toAdele * C * ν).map F = A.map F * g.map (algebraMap E (𝔸f E)) * C.map F * ν.map F := by
    simp only [Matrix.map_mul]
    congr 3
  have key : (p : 𝔸f E) * ((A * g.map toAdele * C * ν) i j).2 =
      (A.map F * ((p : 𝔸f E) • g.map (algebraMap E (𝔸f E))) * C.map F * ν.map F) i j := by
    have e : (p : 𝔸f E) * ((A * g.map toAdele * C * ν) i j).2 = ((p : 𝔸f E) • (A * g.map toAdele * C * ν).map F) i j := by
      simp [F, RingHom.coe_snd]
    rw [e, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  show (p : 𝔸f E) * ((A * g.map toAdele * C * ν) i j).2 ∈ Ô E
  rw [key]
  refine IsIntMatrix.mul (IsIntMatrix.mul (IsIntMatrix.mul ?_ ?_) ?_) ?_ i j
  · intro a b; simpa [A, F, RingHom.coe_snd] using hx.2 a b
  · intro a b; simpa [smul_eq_mul] using hg a b
  · intro a b; simpa [C, F, RingHom.coe_snd] using hx.1 a b
  · intro a b; simpa [F, RingHom.coe_snd] using hν a b

/-- **Adapted at every finite place not above `p`**: at a place `w` where `p` is a unit, the finite part of the step's
frame is integral. -/
theorem spStep_frame_int_at {k : ℕ} (Jz : Matrix (Fin k) (Fin k) ℤ) (hsym : Jzᵀ = Jz) (hdet : IsUnit Jz.det)
    (hpos : (Jz.map (Int.cast : ℤ → ℝ)).PosDef) (hev : ∀ z : Fin k → ℤ, 2 ∣ z ⬝ᵥ Jz *ᵥ z) {p : ℕ} (hp : p ≠ 0)
    (vz yz : Fin k → ℤ) (w : FinPlace E) (hw : Valued.v ((p : 𝔸f E) w) = 1) (i j : _) :
    Valued.v (((((spStepSplittingOf Jz hsym hdet hpos (p := (p : ℚ)) (by exact_mod_cast hp) (zq vz) (zq yz)).lAdelic.fromCols
      (spStepSplittingOf Jz hsym hdet hpos (p := (p : ℚ)) (by exact_mod_cast hp) (zq vz) (zq yz)).kAdelic).fromCols
      (spStepSplittingOf Jz hsym hdet hpos (p := (p : ℚ)) (by exact_mod_cast hp) (zq vz) (zq yz)).iAdelic) i j).2 w) ≤ 1 := by
  have h := (mem_Ô.1 (spStep_frame_int Jz hsym hdet hpos hev hp vz yz i j)) w
  rw [show ∀ a b : 𝔸f E, (a * b) w = a w * b w from fun _ _ => rfl, map_mul, hw, one_mul] at h
  exact h

end AdaptedAway

/-! ## 4. The three moves are grh-compact's Levi and radical elements -/

section LeviRadical

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n₀ p : Type} [Fintype n] [Fintype n₀] [Fintype p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {W : Space E n s} {V₀ : Space E n₀ s₀}

/-- Two matrices agreeing on the three adelic frames of a splitting are equal (`sum_frame_mul_coord_eq_one`). -/
theorem spFrame_ext (D : W.Splitting V₀ p) {A B : Matrix n n (𝔸 E)} (hk : A * D.kAdelic = B * D.kAdelic)
    (hl : A * D.lAdelic = B * D.lAdelic) (hi : A * D.iAdelic = B * D.iAdelic) : A = B := by
  rw [← Matrix.mul_one A, ← Matrix.mul_one B, ← D.sum_frame_mul_coord_eq_one]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hk, hl, hi]

/-- **A rational isometry that scales `k` by `m`, `l` by `m*⁻¹` and fixes `i` is grh-compact's Levi element
`levi (m, 1)`**. -/
theorem spLevi_eq (D : W.Splitting V₀ p) (m : GL p E) (g : Matrix n n E) (hk : g * D.k = D.k * m.1)
    (hl : g * D.l = D.l * (m⁻¹).1ᴴ) (hi : g * D.i = D.i) :
    (D.levi (Matrix.GeneralLinearGroup.map toAdele m, 1)).mat = W.ratMap W g := by
  apply spFrame_ext D
  · rw [D.levi_mul_kAdelic, Space.Splitting.kAdelic, Space.ratMap_mul_toAdele, hk, Matrix.map_mul,
      Matrix.mul_assoc]
    rfl
  · rw [Space.Splitting.levi_mul_lAdelic, Space.Splitting.lAdelic, Space.ratMap_mul_toAdele, hl, Matrix.map_mul,
      Matrix.mul_assoc, conjTranspose_map _ (fun x => (star_toAdele x).symm)]
    rfl
  · rw [Space.Splitting.levi_mul_iAdelic, G.mat_one, Matrix.mul_one, Space.Splitting.iAdelic,
      Space.ratMap_mul_ratMap, hi]

/-- The radical element with `b = 0` on the third frame `l`. -/
theorem spRadical_mul_lAdelic (D : W.Splitting V₀ p) (c : Matrix n₀ p (𝔸 E)) :
    (D.radicalElt c 0).mat * D.lAdelic =
      D.lAdelic - D.iAdelic * c - D.kAdelic * (toAdele (2⁻¹ : E) • (cᴴ * stdForm E s₀ * c)) := by
  have h := D.coord_mul_frame
  simp only [Space.Splitting.radicalElt, G.mat_ofMat, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_assoc, h.1.2.2, h.2.1.2.1, h.2.2.2.1, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero,
    conjTranspose_zero, smul_zero, sub_zero]

/-- **A rational isometry fixing `k`, sending `i ↦ i − k (u*J₀)` and `l ↦ l + i u − k (½ u*J₀u)` is grh-compact's
radical element `radicalElt (x₀⁻¹(−u)) 0`**. -/
theorem spRadical_eq (D : W.Splitting V₀ p) (u : Matrix n₀ p E) (g : Matrix n n E) (hk : g * D.k = D.k)
    (hi : g * D.i = D.i - D.k * (uᴴ * V₀.J))
    (hl : g * D.l = D.l + D.i * u - D.k * ((2⁻¹ : E) • (uᴴ * V₀.J * u))) :
    (D.radicalElt (V₀.x⁻¹.1 * (-u).map toAdele) 0).mat = W.ratMap W g := by
  have hJ0 := V₀.map_J
  apply spFrame_ext D
  · have h := D.radicalElt_mul_kAdelic (V₀.x⁻¹.1 * (-u).map toAdele) 0
    simp only [Space.Splitting.ActsOnFrame, Matrix.mul_one] at h
    rw [h, Space.Splitting.kAdelic, Space.ratMap_mul_toAdele, hk]
  · rw [spRadical_mul_lAdelic, Space.Splitting.lAdelic, Space.ratMap_mul_toAdele, hl]
    have e1 := Space.ratMap_mul_toAdele W V₀ D.i (-u)
    have e2 := V₀.gram_at_point_eq_map (-u) (-u)
    have e3 : ((2⁻¹ : E) • (uᴴ * V₀.J * u)).map toAdele = toAdele (2⁻¹ : E) • (uᴴ * V₀.J * u).map toAdele := by
      funext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    have e3' : (D.k * (2⁻¹ : E) • (uᴴ * V₀.J * u)).map toAdele =
        D.k.map toAdele * (toAdele (2⁻¹ : E) • (uᴴ * V₀.J * u).map toAdele) := by
      rw [Matrix.map_mul, e3]
    rw [show D.iAdelic = W.ratMap V₀ D.i from rfl, e1, e2]
    rw [Matrix.map_sub _ (map_sub (toAdele (E := E))), Matrix.map_add _ (map_add (toAdele (E := E))), e3', Space.Splitting.kAdelic,
      Matrix.mul_neg, Matrix.map_neg _ (map_neg (toAdele (E := E))), conjTranspose_neg]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_neg_eq_add]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul]
  · rw [Space.Splitting.radicalElt_mul_iAdelic, Space.Splitting.iAdelic, Space.ratMap_mul_ratMap, hi]
    have e5 : (V₀.x⁻¹.1 * (-u).map toAdele)ᴴ * stdForm E s₀ = -((uᴴ * V₀.J).map toAdele * V₀.x.1) := by
      rw [Matrix.map_mul, hJ0, conjTranspose_mul, Matrix.map_neg _ (map_neg (toAdele (E := E))), conjTranspose_neg,
        conjTranspose_map _ (fun x => (star_toAdele x).symm)]
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg]
    rw [e5]
    simp only [Space.ratMap, Space.Splitting.kAdelic, Matrix.map_sub, Matrix.map_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    rw [Matrix.map_add _ (map_add (toAdele (E := E))), Matrix.map_neg _ (map_neg (toAdele (E := E))), Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

end LeviRadical

/-! ### The shears are radical elements of `removePlanes` and of its `symm` -/

section Shears

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} [Fintype n]

/-- The frames over `ℚ`: `f`, `e` and the basis of `V`, in `tov` coordinates. -/
def spKq (n : Type) : Matrix (n ⊕ Fin 2) Unit ℚ := fun r _ => tov ((0 : n → ℚ), (0 : ℚ), (1 : ℚ)) r
def spLq (n : Type) : Matrix (n ⊕ Fin 2) Unit ℚ := fun r _ => tov ((0 : n → ℚ), (1 : ℚ), (0 : ℚ)) r
def spIq (n : Type) : Matrix (n ⊕ Fin 2) n ℚ := fun r j => tov ((Pi.single j 1 : n → ℚ), (0 : ℚ), (0 : ℚ)) r
/-- A vector of `V` as a column. -/
def spCol (u : n → ℚ) : Matrix n Unit ℚ := fun i _ => u i

theorem spMul_col (M : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℚ) (X : (n → ℚ) × ℚ × ℚ) (f : (n → ℚ) × ℚ × ℚ →ₗ[ℚ] _)
    (hM : M = spMat f) (r : n ⊕ Fin 2) :
    (M * Matrix.of fun r' (_ : Unit) => tov X r') r () = tov (f X) r := by
  rw [show (M * Matrix.of fun r' (_ : Unit) => tov X r') r () = (M *ᵥ tov X) r from rfl, hM, spMat_mulVec]

/-- **The shear along `f` on the frames**: it fixes `f`, sends `i ↦ i − f (uᵀJ)` and `e ↦ e + i u − f (½ uᵀJu)`. -/
theorem spShearF_frames (J : Matrix n n ℚ) (hJ : Jᵀ = J) (u : n → ℚ) :
    spShearF J u * spKq n = spKq n ∧
      spShearF J u * spIq n = spIq n - spKq n * ((spCol u)ᵀ * J) ∧
      spShearF J u * spLq n = spLq n + spIq n * spCol u - spKq n * ((2⁻¹ : ℚ) • ((spCol u)ᵀ * J * spCol u)) := by
  have hsym := spFrm_symm hJ
  have hJe0 : ∀ a b, J a b = J b a := fun a b => by
    have := congrFun (congrFun hJ b) a
    rw [transpose_apply] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    rcases c
    rw [show spKq n = Matrix.of fun r' (_ : Unit) => tov ((0 : n → ℚ), (0 : ℚ), (1 : ℚ)) r' from rfl,
      spMul_col (spShearF J u) _ (shearF (frm J) u) rfl]
    simp [shearF_apply]
  · ext r j
    have h := congrFun (spShearF_mulVec J u ((Pi.single j 1 : n → ℚ), (0 : ℚ), (0 : ℚ))) r
    rw [show (spShearF J u * spIq n) r j = (spShearF J u *ᵥ tov ((Pi.single j 1 : n → ℚ), (0 : ℚ), (0 : ℚ))) r
      from rfl, h, shearF_apply]
    have hJe : ∀ a b, J a b = J b a := fun a b => by
      have := congrFun (congrFun hJ b) a
      rw [transpose_apply] at this
      exact this
    rcases r with i | i
    · simp [tov, spIq, spKq, Matrix.mul_apply]
    · fin_cases i
      · simp [tov, spIq, spKq, Matrix.mul_apply]
      · simp [tov, spIq, spKq, spCol, Matrix.mul_apply, frm, dotProduct, mulVec, Pi.single_apply]
        exact Finset.sum_congr rfl fun x _ => by rw [hJe j x, mul_comm]
  · ext r c
    rcases c
    rw [show spLq n = Matrix.of fun r' (_ : Unit) => tov ((0 : n → ℚ), (1 : ℚ), (0 : ℚ)) r' from rfl,
      spMul_col (spShearF J u) _ (shearF (frm J) u) rfl, shearF_apply]
    rcases r with i | i
    · simp [tov, spIq, spKq, spCol, Matrix.mul_apply, Pi.single_apply]
    · fin_cases i
      · simp [tov, spIq, spKq, spCol, Matrix.mul_apply]
      · simp [tov, spIq, spKq, spCol, Matrix.mul_apply, frm, dotProduct, mulVec, Finset.mul_sum]
        simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hJe0 x y]; ring

/-- **The shear along `e` on the frames**: it fixes `e`, sends `i ↦ i − e (wᵀJ)` and `f ↦ f + i w − e (½ wᵀJw)`. -/
theorem spShearE_frames (J : Matrix n n ℚ) (hJ : Jᵀ = J) (w : n → ℚ) :
    spShearE J w * spLq n = spLq n ∧
      spShearE J w * spIq n = spIq n - spLq n * ((spCol w)ᵀ * J) ∧
      spShearE J w * spKq n = spKq n + spIq n * spCol w - spLq n * ((2⁻¹ : ℚ) • ((spCol w)ᵀ * J * spCol w)) := by
  have hsym := spFrm_symm hJ
  have hJe0 : ∀ a b, J a b = J b a := fun a b => by
    have := congrFun (congrFun hJ b) a
    rw [transpose_apply] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    rcases c
    rw [show spLq n = Matrix.of fun r' (_ : Unit) => tov ((0 : n → ℚ), (1 : ℚ), (0 : ℚ)) r' from rfl,
      spMul_col (spShearE J w) _ (shearE (frm J) w) rfl]
    simp [shearE_apply]
  · ext r j
    have h := congrFun (spShearE_mulVec J w ((Pi.single j 1 : n → ℚ), (0 : ℚ), (0 : ℚ))) r
    rw [show (spShearE J w * spIq n) r j = (spShearE J w *ᵥ tov ((Pi.single j 1 : n → ℚ), (0 : ℚ), (0 : ℚ))) r
      from rfl, h, shearE_apply]
    have hJe : ∀ a b, J a b = J b a := fun a b => by
      have := congrFun (congrFun hJ b) a
      rw [transpose_apply] at this
      exact this
    rcases r with i | i
    · simp [tov, spIq, spLq, Matrix.mul_apply]
    · fin_cases i
      · simp [tov, spIq, spLq, spCol, Matrix.mul_apply, frm, dotProduct, mulVec, Pi.single_apply]
        exact Finset.sum_congr rfl fun x _ => by rw [hJe j x, mul_comm]
      · simp [tov, spIq, spLq, Matrix.mul_apply]
  · ext r c
    rcases c
    rw [show spKq n = Matrix.of fun r' (_ : Unit) => tov ((0 : n → ℚ), (0 : ℚ), (1 : ℚ)) r' from rfl,
      spMul_col (spShearE J w) _ (shearE (frm J) w) rfl, shearE_apply]
    rcases r with i | i
    · simp [tov, spIq, spLq, spCol, Matrix.mul_apply, Pi.single_apply]
    · fin_cases i
      · simp [tov, spIq, spLq, spCol, Matrix.mul_apply, frm, dotProduct, mulVec, Finset.mul_sum]
        simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hJe0 x y]; ring
      · simp [tov, spIq, spLq, spCol, Matrix.mul_apply]

end Shears

/-! ### The boost is the Levi element of `removePlanes`, and all three moves are rational points -/

section Boost

variable {E : Type} [Field E] [CMType E] [WeilData E]

theorem spBoost_eq (n : Type) [Fintype n] (c : ℚ) :
    spBoost n c = diagonal (Sum.elim (fun _ => 1) ![c⁻¹, c]) := by
  apply spMat_ext
  intro X
  obtain ⟨x, a, b⟩ := X
  rw [spBoost_mulVec]
  funext r
  rw [mulVec_diagonal]
  rcases r with i | i
  · simp [tov, boostU_apply]
  · fin_cases i <;> simp [tov, boostU_apply, div_eq_inv_mul]

/-- The scalar `p` in `GL₁`. -/
def spScalar (q : E) (hq : q ≠ 0) : GL Unit E :=
  ⟨Matrix.scalar Unit q, Matrix.scalar Unit q⁻¹, by ext; simp [hq], by ext; simp [hq]⟩

theorem spRP_k {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) :
    (∀ u, (removePlanes Unit V).k (Sum.inl (Sum.inl ())) u = 0) ∧
      (∀ u, (removePlanes Unit V).k (Sum.inl (Sum.inr ())) u = 1) ∧
      ∀ i u, (removePlanes Unit V).k (Sum.inr i) u = 0 :=
  ⟨fun _ => rfl, fun u => by rcases u; exact Matrix.one_apply_eq _, fun _ _ => rfl⟩

theorem spRP_l {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) :
    (∀ u, (removePlanes Unit V).l (Sum.inl (Sum.inl ())) u = 1) ∧
      (∀ u, (removePlanes Unit V).l (Sum.inl (Sum.inr ())) u = 0) ∧
      ∀ i u, (removePlanes Unit V).l (Sum.inr i) u = 0 :=
  ⟨fun u => by rcases u; exact Matrix.one_apply_eq _, fun _ => rfl, fun _ _ => rfl⟩

theorem spRP_i {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) :
    (∀ a u, (removePlanes Unit V).i (Sum.inl a) u = 0) ∧
      ∀ i u, (removePlanes Unit V).i (Sum.inr i) u = (1 : Matrix n n E) i u :=
  ⟨fun a _ => by rcases a with _ | _ <;> rfl, fun _ _ => rfl⟩

/-- **The boost by `p` is the Levi element `levi (p, 1)` of `removePlanes Unit V`.** -/
theorem spBoost_levi {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) {q : ℚ} (hq : q ≠ 0) :
    ((removePlanes Unit V).levi (Matrix.GeneralLinearGroup.map toAdele
        (spScalar (Rat.castHom E q) (by simpa using hq)), 1)).mat =
      (hypSum Unit V).ratMap (hypSum Unit V)
        (((spBoost n q).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n)) := by
  have hg : ((spBoost n q).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n) =
      diagonal (fun r => Rat.castHom E (Sum.elim (fun _ => 1) ![q⁻¹, q] (spIdx2 n r))) := by
    rw [spBoost_eq, diagonal_map (map_zero _), submatrix_diagonal_equiv]
    rfl
  have hq' : (q : E) ≠ 0 := by exact_mod_cast hq
  obtain ⟨k1, k2, k3⟩ := spRP_k V
  obtain ⟨l1, l2, l3⟩ := spRP_l V
  obtain ⟨i1, i2⟩ := spRP_i V
  apply spLevi_eq
  all_goals
    rw [hg]
    ext ((a | a) | i) u
  all_goals simp [diagonal_mul, spScalar, spIdx2, k1, k2, k3, l1, l2, l3, i1, i2, Matrix.mul_apply,
    Units.inv_mk, conjTranspose_apply, hq', diagonal_apply, Matrix.one_apply]

/-- The frames of `removePlanes Unit V` are the base change of the rational frames `f`, `e`, basis. -/
theorem spRP_frames {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) :
    (removePlanes Unit V).k = ((spKq n).map (Rat.castHom E)).submatrix (spIdx2 n) id ∧
      (removePlanes Unit V).l = ((spLq n).map (Rat.castHom E)).submatrix (spIdx2 n) id ∧
      (removePlanes Unit V).i = ((spIq n).map (Rat.castHom E)).submatrix (spIdx2 n) id := by
  obtain ⟨k1, k2, k3⟩ := spRP_k V
  obtain ⟨l1, l2, l3⟩ := spRP_l V
  obtain ⟨i1, i2⟩ := spRP_i V
  refine ⟨?_, ?_, ?_⟩
  · ext ((a | a) | i) u
    all_goals simp [k1, k2, k3, spKq, tov, spIdx2]
  · ext ((a | a) | i) u
    all_goals simp [l1, l2, l3, spLq, tov, spIdx2]
  · ext ((a | a) | i) u
    · simp [i1, spIq, tov, spIdx2]
    · simp [i1, spIq, tov, spIdx2]
    · simp [i2, spIq, tov, spIdx2, Pi.single_apply, Matrix.one_apply, eq_comm]
      split_ifs <;> simp

theorem spSub_mul {n m : Type} [Fintype n] (A : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℚ) (B : Matrix (n ⊕ Fin 2) m ℚ) :
    (A.map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n) * (B.map (Rat.castHom E)).submatrix (spIdx2 n) id =
      ((A * B).map (Rat.castHom E)).submatrix (spIdx2 n) id := by
  rw [submatrix_mul_equiv, Matrix.map_mul]

theorem spSub_mul' {n m m' : Type} [Fintype n] [Fintype m] (B : Matrix (n ⊕ Fin 2) m ℚ) (C : Matrix m m' ℚ) :
    (B.map (Rat.castHom E)).submatrix (spIdx2 n) id * C.map (Rat.castHom E) =
      ((B * C).map (Rat.castHom E)).submatrix (spIdx2 n) id := by
  ext a b
  simp [Matrix.mul_apply]

theorem spStar_map {m m' : Type} (M : Matrix m m' ℚ) : (M.map (Rat.castHom E))ᴴ = Mᵀ.map (Rat.castHom E) := by
  ext a b; simp [conjTranspose_apply, spRat_star]

/-- **The shear along `f` is grh-compact's radical element of `removePlanes Unit V`**, and so a rational point. -/
theorem spShearF_radical {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) (J : Matrix n n ℚ)
    (hV : V.J = J.map (Rat.castHom E)) (hJ : Jᵀ = J) (u : n → ℚ) :
    ((removePlanes Unit V).radicalElt (V.x⁻¹.1 * (-((spCol u).map (Rat.castHom E))).map toAdele) 0).mat =
        (hypSum Unit V).ratMap (hypSum Unit V) (((spShearF J u).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n)) ∧
      (removePlanes Unit V).radicalElt (V.x⁻¹.1 * (-((spCol u).map (Rat.castHom E))).map toAdele) 0 ∈
        (hypSum Unit V).Γ := by
  obtain ⟨hk, hi, hl⟩ := spShearF_frames J hJ u
  obtain ⟨fk, fl, fi⟩ := spRP_frames V
  refine ⟨spRadical_eq _ _ _ ?_ ?_ ?_, (removePlanes Unit V).radicalElt_mem_Gamma _ ⟨0, by simp⟩⟩
  · rw [fk, spSub_mul, hk]
  · rw [fi, fk, spSub_mul, hi]
    ext a b
    simp [Matrix.mul_apply, hV, conjTranspose_apply, spRat_star, spCol]
  · rw [fl, fi, fk, spSub_mul, hl]
    ext a b
    simp [Matrix.mul_apply, hV, conjTranspose_apply, spRat_star, spCol, Finset.mul_sum]

/-- **The shear along `e` is the radical element of `(removePlanes Unit V).symm`** (`k` and `l` exchanged). -/
theorem spShearE_radical {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) (J : Matrix n n ℚ)
    (hV : V.J = J.map (Rat.castHom E)) (hJ : Jᵀ = J) (w : n → ℚ) :
    ((removePlanes Unit V).symm.radicalElt (V.x⁻¹.1 * (-((spCol w).map (Rat.castHom E))).map toAdele) 0).mat =
        (hypSum Unit V).ratMap (hypSum Unit V) (((spShearE J w).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n)) ∧
      (removePlanes Unit V).symm.radicalElt (V.x⁻¹.1 * (-((spCol w).map (Rat.castHom E))).map toAdele) 0 ∈
        (hypSum Unit V).Γ := by
  obtain ⟨hk, hi, hl⟩ := spShearE_frames J hJ w
  obtain ⟨fk, fl, fi⟩ := spRP_frames V
  refine ⟨spRadical_eq _ _ _ ?_ ?_ ?_, (removePlanes Unit V).symm.radicalElt_mem_Gamma _ ⟨0, by simp⟩⟩
  · show _ * (removePlanes Unit V).l = (removePlanes Unit V).l
    rw [fl, spSub_mul, hk]
  · show _ * (removePlanes Unit V).i = (removePlanes Unit V).i - (removePlanes Unit V).l * _
    rw [fi, fl, spSub_mul, hi]
    ext a b
    simp [Matrix.mul_apply, hV, conjTranspose_apply, spRat_star, spCol]
  · show _ * (removePlanes Unit V).k = (removePlanes Unit V).k + (removePlanes Unit V).i * _ -
      (removePlanes Unit V).l * _
    rw [fk, fi, fl, spSub_mul, hl]
    ext a b
    simp [Matrix.mul_apply, hV, conjTranspose_apply, spRat_star, spCol, Finset.mul_sum]

/-- **The step is (shear along `e`) · (Levi) · (shear along `f`)**, each a rational point of grh-compact's group of
`hypSum Unit V`: `radicalElt` of `removePlanes.symm`, `levi`, `radicalElt` of `removePlanes` (`spStep_eq`). -/
theorem spStep_moves {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) (J : Matrix n n ℚ)
    (hV : V.J = J.map (Rat.castHom E)) (hJ : Jᵀ = J) {q : ℚ} (hq : q ≠ 0) (v y : n → ℚ) :
    (hypSum Unit V).ratMap (hypSum Unit V) (((spStep J q v y).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n)) =
      ((removePlanes Unit V).symm.radicalElt
          (V.x⁻¹.1 * (-((spCol (q⁻¹ • v)).map (Rat.castHom E))).map toAdele) 0).mat *
        ((removePlanes Unit V).levi (Matrix.GeneralLinearGroup.map toAdele
          (spScalar (Rat.castHom E q) (by simpa using hq)), 1)).mat *
        ((removePlanes Unit V).radicalElt (V.x⁻¹.1 * (-((spCol y).map (Rat.castHom E))).map toAdele) 0).mat := by
  rw [(spShearE_radical V J hV hJ _).1, spBoost_levi V hq, (spShearF_radical V J hV hJ y).1,
    Space.ratMap_mul_ratMap, Space.ratMap_mul_ratMap, spStep_eq, Matrix.map_mul, Matrix.map_mul,
    ← submatrix_mul_equiv _ _ _ (spIdx2 n) _, ← submatrix_mul_equiv _ _ _ (spIdx2 n) _]

/-- **The boost is a rational point** of the unitary group of `hypSum Unit V` (grh-compact's `levi_mem_Γ`): it lies
in `Γ`. Its failure is integrality at `p` (`spInv_not_mem_Ô`), not rationality. -/
theorem spBoost_mem_Γ {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) {q : ℚ} (hq : q ≠ 0) :
    (removePlanes Unit V).levi (Matrix.GeneralLinearGroup.map toAdele
        (spScalar (Rat.castHom E q) (by simpa using hq)), 1) ∈ (hypSum Unit V).Γ :=
  (removePlanes Unit V).levi_mem_Γ _ (one_mem _)

/-- **The step is a rational point**: `ratEmbed` of the unitary element of `spStep_U`, in `Γ` of `hypSum Unit V`. -/
theorem spStep_mem_Γ {n : Type} [Fintype n] {s : n → ℤˣ} (V : Space E n s) (J : Matrix n n ℚ)
    (hV : V.J = J.map (Rat.castHom E)) (hJ : ∀ x y, frm J x y = frm J y x) {q : ℚ} (hq : q ≠ 0) (v y : n → ℚ) :
    ∃ γ : U (hypSum Unit V).J, γ.1.1 = ((spStep J q v y).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n) ∧
      (hypSum Unit V).ratEmbed γ ∈ (hypSum Unit V).Γ ∧
      ((hypSum Unit V).ratEmbed γ).mat = (hypSum Unit V).ratMap (hypSum Unit V) γ.1.1 :=
  ⟨U.of (Space.isUnit_J _) _ (spStep_hypSum V J hV hJ hq v y), rfl, ⟨_, rfl⟩, rfl⟩

end Boost

/-! ## 5. Witt, zero terms, exchange for the two splittings -/

section TwoSplittings

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} [Fintype n] {s : n → ℤˣ}

/-- **The element of `spWitt_splittings` is the step**: `γ = step ∈ U(hypSum Unit V)` carries the frame `(l, k, i)` of
`removePlanes Unit V` to that of `spStepSplitting`. -/
theorem spWitt_step (V : Space E n s) (J : Matrix n n ℚ) (hV : V.J = J.map (Rat.castHom E))
    (hJ : ∀ x y, frm J x y = frm J y x) {q : ℚ} (hq : q ≠ 0) (v y : n → ℚ) :
    ∃ γ : U (hypSum Unit V).J,
      γ.1.1 = ((spStep J q v y).map (Rat.castHom E)).submatrix (spIdx2 n) (spIdx2 n) ∧
      γ.1.1 * (((removePlanes Unit V).l.fromCols (removePlanes Unit V).k).fromCols (removePlanes Unit V).i) =
        ((spStepSplitting V J hV hJ hq v y).l.fromCols (spStepSplitting V J hV hJ hq v y).k).fromCols
          (spStepSplitting V J hV hJ hq v y).i :=
  ⟨U.of (Space.isUnit_J _) _ (spStep_hypSum V J hV hJ hq v y), rfl, by
    simp only [Matrix.mul_fromCols]; rfl⟩

/-- **Zero terms in stages for the moved splitting** (grh-compact's `zeroTerm_comp`, `isometrySplitting`): the
splitting `isometrySplitting γ ∘ removePlanes` has frames `γ k`, `γ l`, `γ i`, and its zero term is that of
`removePlanes` after that of `isometrySplitting γ`. -/
theorem spStep_zeroTerm (V : Space E n s) (γ : U (hypSum Unit V).J) (f : 𝒮 (hypSum Unit V)) :
    ((isometrySplitting γ).comp (removePlanes Unit V)).i = γ.1.1 * (removePlanes Unit V).i ∧
      ((isometrySplitting γ).comp (removePlanes Unit V)).zeroTerm f =
        (removePlanes Unit V).zeroTerm ((isometrySplitting γ).zeroTerm f) :=
  ⟨rfl, Space.Splitting.zeroTerm_comp _ _ f⟩

/-- `removePlanes Unit V` is adapted (grh-compact's instance), so it meets the hypothesis `[IsBaseAdapted A]` of
`exists_stdExchange_removing_planes` and `exchange_of_partners`. -/
theorem spRemovePlanes_adapted (V : Space E n s) : Nonempty (IsBaseAdapted (removePlanes Unit V)) :=
  ⟨inferInstance⟩

end TwoSplittings

/-! ## 6. `lastPair` beside the step -/

section LastPair

variable {E ι ι' ι'' X X' X₀ : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype ι'] [Fintype ι'']
  [Fintype X] [Fintype X'] [Fintype X₀] {ε ε' ε'' s s' s''} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} {N p : E} (Y : Grading V N X s) (Y' : Grading V' N X' s') (Y'' : Grading V'' N X₀ s'')
  (H : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 ∧ Y'.c = Y.c) (H' : Even (Fintype.card ι + Fintype.card ι''))

/-- **`lastPair`'s inclusion matrix** is the inclusion along its index map with the last column divided by `p`. -/
theorem spLastPair_incl (e : p * star p = N) (h : s = 1) :
    (lastPair Y Y' Y'' H H' e h).zeroPart.incl = Matrix.of fun a b =>
      if a = (lastPair Y Y' Y'' H H' e h).zeroPart.index b then
        (if b = Sum.inr (Sum.inr (Sum.inr ())) then p⁻¹ else 1) else 0 := rfl

/-- **Its last column has norm one**: `(z/p)ᴴ J (z/p)` is the corresponding entry of the target form
(grh-compact's `gram_incl`). -/
theorem spLastPair_gram (e : p * star p = N) (h : s = 1) (b b' : _) :
    ((lastPair Y Y' Y'' H H' e h).zeroPart.inclᴴ * (flipSum V V'').J * (lastPair Y Y' Y'' H H' e h).zeroPart.incl) b b' =
      (hypSum Empty (flipSum (stdSpace E X) (stdSpace E (X₀ ⊕ Unit)))).J b b' := by
  rw [(lastPair Y Y' Y'' H H' e h).zeroPart.gram_incl]

end LastPair

/-- **The step's `p⁻¹` direction**: the shear of the step is along `v/p`, of norm `B(v/p, v/p) = 2z` (Kneser's
`v/p` adjoined to `L`); `lastPair` divides one column by `p` (`spLastPair_incl`). -/
theorem spStep_vp {n : Type*} [Fintype n] (J : Matrix n n ℚ) {p : ℚ} (hp : p ≠ 0) (v y : n → ℚ) {z : ℚ}
    (hvv : frm J v v = 2 * p ^ 2 * z) :
    spStep J p v y = spShearE J (p⁻¹ • v) * spBoost n p * spShearF J y ∧ frm J (p⁻¹ • v) (p⁻¹ • v) = 2 * z := by
  refine ⟨spStep_eq J p v y, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hvv]
  field_simp

/-! ## 7. OpenAI's split form `Frames.J` is the plane -/

section Frames

open OAI.NumberTheory.BSD.RADCOM

/-- On the two isotropic inclusions `x ↦ (x, x)` and `x ↦ (x, −x)` (Launch's `pm false`, `pm true`) the split form is
null on each and pairs them by `2 x · y`. -/
theorem spFramesJ_pm {l : ℕ} (x y : Fin l → ℝ) :
    Frames.J ((x, x) : Frames.Param l) (y, y) = 0 ∧ Frames.J ((x, -x) : Frames.Param l) (y, -y) = 0 ∧
      Frames.J ((x, x) : Frames.Param l) (y, -y) = 2 * (x ⬝ᵥ y) := by
  simp only [Frames.J, dotProduct_neg, neg_dotProduct, neg_neg]
  refine ⟨sub_self _, sub_self _, by ring⟩

/-- **`Frames.J` on the span of `(x, x)` and `(x, −x)` is `2 (x·x)` times the plane form `formR`** of
`HalfSpacePlane` on the plane coordinates `(a, b)`. -/
theorem spFramesJ_plane {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) {l : ℕ}
    (x : Fin l → ℝ) (a b a' b' : ℝ) :
    Frames.J ((a • x + b • x, a • x - b • x) : Frames.Param l) (a' • x + b' • x, a' • x - b' • x) =
      2 * (x ⬝ᵥ x) * RealPlane.formR B ((0 : V), a, b) (0, a', b') := by
  simp only [Frames.J, RealPlane.formR, map_zero, LinearMap.zero_apply, zero_add, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

end Frames

end RH.PlaneJoins

end

#print axioms RH.PlaneJoins.spCholesky
#print axioms RH.PlaneJoins.spInfPoint
#print axioms RH.PlaneJoins.spFinPoint
#print axioms RH.PlaneJoins.spSpace
#print axioms RH.PlaneJoins.spSpace_J
#print axioms RH.PlaneJoins.spSpace_x_fin
#print axioms RH.PlaneJoins.spaceE8
#print axioms RH.PlaneJoins.spaceE8E8
#print axioms RH.PlaneJoins.spLeech_posDef
#print axioms RH.PlaneJoins.spLeech_symm
#print axioms RH.PlaneJoins.spaceLeech
#print axioms RH.PlaneJoins.spJz_symm
#print axioms RH.PlaneJoins.spSpace_hypSum_J
#print axioms RH.PlaneJoins.spStepSplittingOf
#print axioms RH.PlaneJoins.spFrm_int
#print axioms RH.PlaneJoins.spNbr_int
#print axioms RH.PlaneJoins.spStep_int
#print axioms RH.PlaneJoins.spInv_not_mem_Ô
#print axioms RH.PlaneJoins.spBoost_apply_e
#print axioms RH.PlaneJoins.spMove_frame
#print axioms RH.PlaneJoins.spHypSum_x_int
#print axioms RH.PlaneJoins.spStep_frame_int
#print axioms RH.PlaneJoins.spStep_frame_int_at
#print axioms RH.PlaneJoins.spFrame_ext
#print axioms RH.PlaneJoins.spLevi_eq
#print axioms RH.PlaneJoins.spRadical_mul_lAdelic
#print axioms RH.PlaneJoins.spRadical_eq
#print axioms RH.PlaneJoins.spKq
#print axioms RH.PlaneJoins.spLq
#print axioms RH.PlaneJoins.spIq
#print axioms RH.PlaneJoins.spCol
#print axioms RH.PlaneJoins.spMul_col
#print axioms RH.PlaneJoins.spShearF_frames
#print axioms RH.PlaneJoins.spShearE_frames
#print axioms RH.PlaneJoins.spBoost_eq
#print axioms RH.PlaneJoins.spScalar
#print axioms RH.PlaneJoins.spRP_k
#print axioms RH.PlaneJoins.spRP_l
#print axioms RH.PlaneJoins.spRP_i
#print axioms RH.PlaneJoins.spBoost_levi
#print axioms RH.PlaneJoins.spRP_frames
#print axioms RH.PlaneJoins.spSub_mul
#print axioms RH.PlaneJoins.spSub_mul'
#print axioms RH.PlaneJoins.spStar_map
#print axioms RH.PlaneJoins.spShearF_radical
#print axioms RH.PlaneJoins.spShearE_radical
#print axioms RH.PlaneJoins.spStep_moves
#print axioms RH.PlaneJoins.spBoost_mem_Γ
#print axioms RH.PlaneJoins.spStep_mem_Γ
#print axioms RH.PlaneJoins.spWitt_step
#print axioms RH.PlaneJoins.spStep_zeroTerm
#print axioms RH.PlaneJoins.spRemovePlanes_adapted
#print axioms RH.PlaneJoins.spLastPair_incl
#print axioms RH.PlaneJoins.spLastPair_gram
#print axioms RH.PlaneJoins.spStep_vp
#print axioms RH.PlaneJoins.spFramesJ_pm
#print axioms RH.PlaneJoins.spFramesJ_plane
