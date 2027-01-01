import Mathlib
import Vendor.Nov01.BrandtGolden
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 11 (September text), §11.5.2c–h: the golden sector of `B₂(167)` carries the Bell algebra

Source: `thesis_final/11_qm_brandt_arithmetic/chapter.md` at `df9e46f0c`, receipts 184–190. Work list
`dag/plans/2027-01-01_thesis_ch11_lean_todo.md`, items 82–100, 109, 110.

The chapter's chain `B₂(167) → G = ker(B² + B − I) → {Z_g, X_g} → P_Ω → S_CHSH = 2√2`, on the tree's matrix:

* `G` is spanned by the tree's golden vectors `e₄ − e₆`, `e₇ − e₈` (`R`), with `BR = RA`, `A = [[0, −1], [−1, −1]]` (`BR_eq_RA`, the
  tree's `brandt_on_golden_vendored`), and `RᵀR = 2I` on cells of mass weight `6` (`golden_gram`).
* `√5 Z_g = 2A + I`, `√5 X_g = J(2A + I)`: squares `5I`, anticommuting, and `X_g A X_g = −I − A`, the Galois exchange of the two
  roots of `x² + x − 1` (`golden_pauli`, `galois_exchange`); `{I, Z_g, X_g, J}` is a basis of `M₂(ℚ)` (`golden_pauli_basis`).
* Two copies: `(B ⊗ I)(R ⊗ R) = (R ⊗ R)(A ⊗ I)` (`two_copy`). The coevaluation `ω = vec I` has `⟨ω|C ⊗ D|ω⟩ = tr(CᵀD)`
  (`coev_pairing`), reduced states `I` (`coev_reduced`), and `Δ_O ω = 0` for every `O` (`residual_coev`).
* `P_Ω = (I + Z⊗Z + X⊗X + J⊗J)/4 = ωωᵀ/2` (`pair_projector`); `C_pair` has `ω` at `3` and the three vectors orthogonal to `ω` at
  `−1` (`pair_spectrum`), so `H_pair = −C_pair` has spectrum `−3, 1, 1, 1`.
* The Ward squares `½Δ_ZᵀΔ_Z = I − Z⊗Z`, `½Δ_XᵀΔ_X = I − X⊗X` (`ward_square`); `H_sync = K_Z + K_X` has eigenvectors
  `ω, v₁, v₂, v₃` at `0, 2, 2, 4` (`sync_spectrum`), and `αK_Z + βK_X` at `0, 2β, 2α, 2(α + β)` for every `α, β` (`sync_family`):
  for `α, β > 0` the kernel is `ℚω` alone, and either residual alone has a two-dimensional kernel.
* `((I + Z⊗Z)/2)((I + X⊗X)/2) = P_Ω` (`zero_mismatch`).
* The CHSH value on the golden operators: `E₀₀ = E₀₁ = E₁₀ = 1/√2`, `E₁₁ = −1/√2`, `S = 2√2` (`chsh_golden`), with `p = (1 + abE)/4`
  no-signalling (`no_signalling`), and every local deterministic assignment gives `S_λ = ±2`, so every local mixture `|S| ≤ 2`
  (`local_chsh`, `local_mixture`). The Bell circuit `CNOT(H ⊗ I)|00⟩ = |00⟩ + |11⟩` (`bell_circuit`).
* The vectorised residual is the intertwining defect `Δ vec T = vec(TO_Lᵀ − O_RᵀT)` (`vec_identity`), and a transport commuting with
  `Z_g` and `X_g` is a scalar (`commutant`).

The Bell value `2√2` comes from the anticommuting golden pair, not from Deligne's bound; the chapter says so and so does the proof.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh11.Bell

open Matrix
open scoped Kronecker

local notation "Bm" => RH.Connect.BrandtGolden.brandt167

/-! ## The golden sector -/

/-- The golden block: `B₂(167)` on `(e₄ − e₆, e₇ − e₈)`. -/
def A : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, -1]

theorem A_eq_goldBlock : A = RH.Connect.BrandtGolden.goldBlock := by decide

/-- The embedding `R = (e₄ − e₆ | e₇ − e₈)`. -/
def R : Matrix (Fin 15) (Fin 2) ℤ := Matrix.of fun i k => if k = 0 then RH.Connect.BrandtGolden.gold1 i
  else RH.Connect.BrandtGolden.gold2 i

/-- **`BR = RA`**: the golden plane is invariant and `B₂(167)` acts on it by `A`, with `A² + A − I = 0`. -/
theorem BR_eq_RA : Bm * R = R * A ∧ A * A + A - 1 = 0 := ⟨by decide +kernel, by decide⟩

/-- **`RᵀR = 2I`** on cells whose mass weight is the generic `6`: `F = R/√2` is an isometric embedding. -/
theorem golden_gram : Rᵀ * R = 2 • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧ RH.Connect.BrandtGolden.mass167 4 = 6 ∧
    RH.Connect.BrandtGolden.mass167 6 = 6 ∧ RH.Connect.BrandtGolden.mass167 7 = 6 ∧
    RH.Connect.BrandtGolden.mass167 8 = 6 := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide⟩

/-- `√5 Z_g`. -/
def Zi : Matrix (Fin 2) (Fin 2) ℤ := !![1, -2; -2, -1]
/-- The orientation `J`. -/
def Jm : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
/-- `√5 X_g`. -/
def Xi : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, -2]

/-- **The golden Pauli pair**: `√5 Z_g = 2A + I`, `√5 X_g = J√5 Z_g`, both square to `5I`, they anticommute, both are symmetric,
`Jᵀ = −J`, `J² = −I`. -/
theorem golden_pauli : Zi = 2 • A + 1 ∧ Xi = Jm * Zi ∧ Zi * Zi = 5 • 1 ∧ Xi * Xi = 5 • 1 ∧ Zi * Xi + Xi * Zi = 0 ∧
    Ziᵀ = Zi ∧ Xiᵀ = Xi ∧ Jmᵀ = -Jm ∧ Jm * Jm = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **`X_g A X_g = −I − A`**: `X_g` exchanges the two roots of `x² + x − 1` (the Galois involution `√5 ↦ −√5`). -/
theorem galois_exchange : Xi * A * Xi = 5 • (-1 - A) := by decide

/-- **`{I, Z_g, X_g, J}` spans `M₂(ℚ)`**: every `M` is `(tr M/2)I + (tr(Z M)/10)Z + (tr(X M)/10)X − (tr(J M)/2)J` (integer forms). -/
theorem golden_pauli_basis (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M = (M.trace / 2) • 1 + ((Zi.map (Int.castRingHom ℚ) * M).trace / 10) • Zi.map (Int.castRingHom ℚ) +
      ((Xi.map (Int.castRingHom ℚ) * M).trace / 10) • Xi.map (Int.castRingHom ℚ) -
      ((Jm.map (Int.castRingHom ℚ) * M).trace / 2) • Jm.map (Int.castRingHom ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Zi, Xi, Jm, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

/-! ## Two copies -/

/-- **The two-copy embedding**: `(B ⊗ I)(R ⊗ R) = (R ⊗ R)(A ⊗ I)` and `(I ⊗ B)(R ⊗ R) = (R ⊗ R)(I ⊗ A)` in `ℚ²²⁵`. -/
theorem two_copy : (Bm ⊗ₖ (1 : Matrix (Fin 15) (Fin 15) ℤ)) * (R ⊗ₖ R) = (R ⊗ₖ R) * (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    ((1 : Matrix (Fin 15) (Fin 15) ℤ) ⊗ₖ Bm) * (R ⊗ₖ R) = (R ⊗ₖ R) * ((1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ A) := by
  refine ⟨?_, ?_⟩ <;> rw [← mul_kronecker_mul, ← mul_kronecker_mul, BR_eq_RA.1] <;> simp

/-- The coevaluation `ω = vec I = |00⟩ + |11⟩`. -/
def vecI {α : Type*} [Zero α] [One α] : Fin 2 × Fin 2 → α := fun p => if p.1 = p.2 then 1 else 0

/-- Column vectorisation `vec T (a, b) = T b a`. -/
def vec {α : Type*} (T : Matrix (Fin 2) (Fin 2) α) : Fin 2 × Fin 2 → α := fun p => T p.2 p.1

/-- **The coevaluation pairing** `⟨ω|C ⊗ D|ω⟩ = tr(CᵀD)`. -/
theorem coev_pairing {α : Type*} [CommRing α] (C D : Matrix (Fin 2) (Fin 2) α) :
    vecI ⬝ᵥ ((C ⊗ₖ D) *ᵥ vecI) = (Cᵀ * D).trace := by
  simp [vecI, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace,
    Matrix.mul_apply]
  ring

/-- **The reduced states of `ω` are `I`** (of `Ω = ω/√2`, `I/2`): `∑_b ω(a, b)ω(a', b) = δ_{aa'}`. -/
theorem coev_reduced : ∀ a a' : Fin 2, (∑ b : Fin 2, (vecI (a, b) : ℤ) * vecI (a', b)) = (1 : Matrix (Fin 2) (Fin 2) ℤ) a a' := by
  intro a a'
  fin_cases a <;> fin_cases a' <;> simp [vecI, Fin.sum_univ_two, Matrix.one_apply]

/-- **The gluing residual kills `ω`**: `(O ⊗ I − I ⊗ Oᵀ)ω = 0` for every `O`. -/
theorem residual_coev {α : Type*} [CommRing α] (O : Matrix (Fin 2) (Fin 2) α) :
    (O ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) α) - (1 : Matrix (Fin 2) (Fin 2) α) ⊗ₖ Oᵀ) *ᵥ vecI = 0 := by
  funext p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;>
    simp [vecI, sub_mulVec, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply]

/-- **The vectorised residual is an intertwining defect**: `(O_L ⊗ I − I ⊗ O_Rᵀ) vec T = vec(T O_Lᵀ − O_Rᵀ T)`. -/
theorem vec_identity {α : Type*} [CommRing α] (OL OR T : Matrix (Fin 2) (Fin 2) α) :
    (OL ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) α) - (1 : Matrix (Fin 2) (Fin 2) α) ⊗ₖ ORᵀ) *ᵥ vec T = vec (T * OLᵀ - ORᵀ * T) := by
  funext p
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;>
    simp [vec, sub_mulVec, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.mul_apply] <;> ring

/-- **Aligned transport is a scalar**: a `T` commuting with `Z_g` and `X_g` is `t I`. -/
theorem commutant (T : Matrix (Fin 2) (Fin 2) ℚ) (hZ : T * Zi.map (Int.castRingHom ℚ) = Zi.map (Int.castRingHom ℚ) * T)
    (hX : T * Xi.map (Int.castRingHom ℚ) = Xi.map (Int.castRingHom ℚ) * T) : T = T 0 0 • 1 := by
  have z00 := congrFun (congrFun hZ 0) 0
  have z01 := congrFun (congrFun hZ 0) 1
  have z10 := congrFun (congrFun hZ 1) 0
  have x00 := congrFun (congrFun hX 0) 0
  have x01 := congrFun (congrFun hX 0) 1
  simp [Zi, Xi, Matrix.mul_apply, Fin.sum_univ_two] at z00 z01 z10 x00 x01
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-! ## The pair operators (integer forms, `5 Z_g ⊗ Z_g = Zi ⊗ Zi`) -/

def ZZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Zi ⊗ₖ Zi
def XX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Xi ⊗ₖ Xi
def JJ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Jm ⊗ₖ Jm
/-- `5 C_pair`. -/
def Cpair : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := ZZ + XX + 5 • JJ
/-- `5 K_Z`, `5 K_X`, `5 H_sync`. -/
def KZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := 5 • 1 - ZZ
def KX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := 5 • 1 - XX
def Hsync : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := KZ + KX

def wv : Fin 2 × Fin 2 → ℤ := vecI
def v₁ : Fin 2 × Fin 2 → ℤ := fun p => ![![-1, 2], ![2, 1]] p.1 p.2
def v₂ : Fin 2 × Fin 2 → ℤ := fun p => ![![-2, -1], ![-1, 2]] p.1 p.2
def v₃ : Fin 2 × Fin 2 → ℤ := fun p => ![![0, -1], ![1, 0]] p.1 p.2

/-- **`P_Ω = (I + C_pair)/4 = ωωᵀ/2`**, a rank-one projector (`(ωωᵀ)² = 2ωωᵀ`). -/
theorem pair_projector : 5 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) + Cpair = 10 • vecMulVec wv wv ∧
    vecMulVec wv wv * vecMulVec wv wv = 2 • vecMulVec wv wv := by
  refine ⟨by decide, by decide⟩

/-- **The pair Casimir's eigenbasis**: `C_pair ω = 3ω` and `C_pair v = −v` on `v₁, v₂, v₃`, which with `ω` are pairwise orthogonal
with norms `2, 10, 10, 2`. So `H_pair = −C_pair` has the unique ground state `Ω` at `−3` and `1` three times. -/
theorem pair_spectrum : Cpair *ᵥ wv = 15 • wv ∧ Cpair *ᵥ v₁ = -5 • v₁ ∧ Cpair *ᵥ v₂ = -5 • v₂ ∧ Cpair *ᵥ v₃ = -5 • v₃ ∧
    wv ⬝ᵥ wv = 2 ∧ v₁ ⬝ᵥ v₁ = 10 ∧ v₂ ⬝ᵥ v₂ = 10 ∧ v₃ ⬝ᵥ v₃ = 2 ∧ wv ⬝ᵥ v₁ = 0 ∧ wv ⬝ᵥ v₂ = 0 ∧ wv ⬝ᵥ v₃ = 0 ∧
    v₁ ⬝ᵥ v₂ = 0 ∧ v₁ ⬝ᵥ v₃ = 0 ∧ v₂ ⬝ᵥ v₃ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **The Ward squares**: `Δ_ZᵀΔ_Z = 2(5I − √5Z⊗√5Z)`, i.e. `½Δ_ZᵀΔ_Z = I − Z⊗Z`, and the same for `X`. -/
theorem ward_square :
    (Zi ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ) - (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ Ziᵀ)ᵀ *
        (Zi ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ) - (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ Ziᵀ) = 2 • KZ ∧
      (Xi ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ) - (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ Xiᵀ)ᵀ *
        (Xi ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ) - (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ Xiᵀ) = 2 • KX := by
  refine ⟨by decide, by decide⟩

/-- **The joint eigenbasis of `K_Z` and `K_X`**: `(K_Z, K_X) = (0, 0), (0, 2), (2, 0), (2, 2)` on `ω, v₁, v₂, v₃`; so `H_sync`
has spectrum `0, 2, 2, 4` with kernel `ℚω` and rank three. -/
theorem sync_spectrum : KZ *ᵥ wv = 0 ∧ KX *ᵥ wv = 0 ∧ KZ *ᵥ v₁ = 0 ∧ KX *ᵥ v₁ = 10 • v₁ ∧ KZ *ᵥ v₂ = 10 • v₂ ∧
    KX *ᵥ v₂ = 0 ∧ KZ *ᵥ v₃ = 10 • v₃ ∧ KX *ᵥ v₃ = 10 • v₃ ∧ Hsync *ᵥ wv = 0 ∧ Hsync *ᵥ v₁ = 10 • v₁ ∧
    Hsync *ᵥ v₂ = 10 • v₂ ∧ Hsync *ᵥ v₃ = 20 • v₃ ∧ ZZ * XX = XX * ZZ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `K` over `ℚ`: `K_Z = KZ/5`. -/
noncomputable def Kq (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  (1 / 5 : ℚ) • M.map (Int.castRingHom ℚ)

/-- The vector `v` over `ℚ`. -/
def vq (v : Fin 2 × Fin 2 → ℤ) : Fin 2 × Fin 2 → ℚ := fun p => (v p : ℚ)

theorem kq_mulVec (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) (v : Fin 2 × Fin 2 → ℤ) :
    Kq M *ᵥ vq v = (1 / 5 : ℚ) • vq (M *ᵥ v) := by
  funext p
  simp only [Kq, smul_mulVec, Pi.smul_apply, vq, smul_eq_mul]
  congr 1
  have := RingHom.map_mulVec (Int.castRingHom ℚ) M v p
  rw [show vq v = (fun x => ((v x : ℤ) : ℚ)) from rfl]
  simpa [Function.comp_def] using this.symm

/-- **No tuning**: for all `α, β`, `αK_Z + βK_X` has `ω, v₁, v₂, v₃` at `0, 2β, 2α, 2(α + β)`. For `α, β > 0` the kernel is `ℚω`;
at `β = 0` it contains `ω` and `v₁`, at `α = 0` `ω` and `v₂`: each residual alone has a two-dimensional kernel. -/
theorem sync_family (α β : ℚ) :
    (α • Kq KZ + β • Kq KX) *ᵥ vq wv = 0 ∧ (α • Kq KZ + β • Kq KX) *ᵥ vq v₁ = (2 * β) • vq v₁ ∧
      (α • Kq KZ + β • Kq KX) *ᵥ vq v₂ = (2 * α) • vq v₂ ∧
      (α • Kq KZ + β • Kq KX) *ᵥ vq v₃ = (2 * (α + β)) • vq v₃ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := sync_spectrum
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [add_mulVec, smul_mulVec, smul_mulVec, kq_mulVec, kq_mulVec]
     first
       | rw [h1, h2] | rw [h3, h4] | rw [h5, h6] | rw [h7, h8]
     funext p
     simp [vq]
     try ring)

/-- **The zero-mismatch projector is `P_Ω`**: `((I + Z⊗Z)/2)((I + X⊗X)/2) = (I + C_pair)/4` (integer form, with the commuting
factors). -/
theorem zero_mismatch : (5 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) + ZZ) * (5 • 1 + XX) =
    5 • (5 • 1 + Cpair) := by decide

/-! ## The Bell experiment -/

/-- `√2 H`, the unnormalised Hadamard. -/
def Hs : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
/-- `CNOT|a, b⟩ = |a, a + b⟩`. -/
def CNOT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0
def e00 : Fin 2 × Fin 2 → ℤ := fun p => if p = (0, 0) then 1 else 0

/-- **The Bell circuit**: `(√2H ⊗ I)|00⟩ = |00⟩ + |10⟩` (two histories), and `CNOT` of it is `|00⟩ + |11⟩ = ω`. -/
theorem bell_circuit : (Hs ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) *ᵥ e00 = (fun p => if p = (0, 0) ∨ p = (1, 0) then 1 else 0) ∧
    CNOT *ᵥ ((Hs ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) *ᵥ e00) = wv := by
  refine ⟨by decide, by decide⟩

/-- The integer correlators `⟨ω|A_x ⊗ √5√2 B_y|ω⟩` with `A₀ = √5Z_g`, `A₁ = √5X_g`, `√10 B₀ = √5(Z_g + X_g)`, `√10 B₁ = √5(Z_g − X_g)`. -/
theorem correlators :
    vecI ⬝ᵥ ((Zi ⊗ₖ (Zi + Xi)) *ᵥ vecI) = (10 : ℤ) ∧ vecI ⬝ᵥ ((Zi ⊗ₖ (Zi - Xi)) *ᵥ vecI) = (10 : ℤ) ∧
      vecI ⬝ᵥ ((Xi ⊗ₖ (Zi + Xi)) *ᵥ vecI) = (10 : ℤ) ∧ vecI ⬝ᵥ ((Xi ⊗ₖ (Zi - Xi)) *ᵥ vecI) = (-10 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The real expectation `⟨Ω|(c M) ⊗ (d N)|Ω⟩` at `Ω = ω/√2` is `(cd/2)⟨ω|M ⊗ N|ω⟩`. -/
theorem expectation (M N : Matrix (Fin 2) (Fin 2) ℤ) (c d : ℝ) :
    ((√2)⁻¹ • (vecI : Fin 2 × Fin 2 → ℝ)) ⬝ᵥ (((c • M.map (Int.castRingHom ℝ)) ⊗ₖ (d • N.map (Int.castRingHom ℝ))) *ᵥ
        ((√2)⁻¹ • (vecI : Fin 2 × Fin 2 → ℝ))) = c * d / 2 * ((vecI ⬝ᵥ ((M ⊗ₖ N) *ᵥ vecI) : ℤ) : ℝ) := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, vecI, Pi.smul_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  simp
  linear_combination (c * d * (M 0 0 * N 0 0 + M 0 1 * N 0 1 + M 1 0 * N 1 0 + M 1 1 * N 1 1 : ℝ)) * h2

/-- **The CHSH value on the golden operators**: with `Z_g = Zi/√5`, `X_g = Xi/√5`, `B₀ = (Z_g + X_g)/√2`, `B₁ = (Z_g − X_g)/√2`
and `Ω = ω/√2`, `E₀₀ = E₀₁ = E₁₀ = 1/√2`, `E₁₁ = −1/√2`, `S_CHSH = 2√2`. -/
theorem chsh_golden :
    let c : ℝ := (√5)⁻¹
    let d : ℝ := (√5)⁻¹ * (√2)⁻¹
    let E : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ → ℝ := fun M N =>
      ((√2)⁻¹ • (vecI : Fin 2 × Fin 2 → ℝ)) ⬝ᵥ (((c • M.map (Int.castRingHom ℝ)) ⊗ₖ (d • N.map (Int.castRingHom ℝ))) *ᵥ
        ((√2)⁻¹ • (vecI : Fin 2 × Fin 2 → ℝ)))
    E Zi (Zi + Xi) = (√2)⁻¹ ∧ E Zi (Zi - Xi) = (√2)⁻¹ ∧ E Xi (Zi + Xi) = (√2)⁻¹ ∧ E Xi (Zi - Xi) = -(√2)⁻¹ ∧
      E Zi (Zi + Xi) + E Zi (Zi - Xi) + E Xi (Zi + Xi) - E Xi (Zi - Xi) = 2 * √2 := by
  intro c d E
  obtain ⟨h1, h2, h3, h4⟩ := correlators
  have hE : ∀ M N, E M N = c * d / 2 * ((vecI ⬝ᵥ ((M ⊗ₖ N) *ᵥ vecI) : ℤ) : ℝ) := fun M N => expectation M N c d
  have s5 : (√5)⁻¹ * (√5)⁻¹ = (1 / 5 : ℝ) := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have key : c * d / 2 * 10 = (√2)⁻¹ := by
    simp only [c, d]
    rw [show (√5)⁻¹ * ((√5)⁻¹ * (√2)⁻¹) / 2 * 10 = ((√5)⁻¹ * (√5)⁻¹) * 5 * (√2)⁻¹ by ring, s5]; ring
  have t2 : (√2)⁻¹ * 4 = 2 * √2 := by
    have : (√2) ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hE, h1]; push_cast; exact key
  · rw [hE, h2]; push_cast; exact key
  · rw [hE, h3]; push_cast; exact key
  · rw [hE, h4]; push_cast; linear_combination (-1 : ℝ) * key
  · rw [hE, hE, hE, hE, h1, h2, h3, h4]; push_cast; linear_combination 4 * key + t2

/-- **No-signalling**: with `p(a, b|x, y) = (1 + abE)/4`, each marginal is `½`. -/
theorem no_signalling (E : ℝ) (a : ℝ) : (1 + a * 1 * E) / 4 + (1 + a * (-1) * E) / 4 = 1 / 2 := by ring

/-- **Local deterministic responses give `S_λ = ±2`** (all sixteen assignments). -/
theorem local_chsh : ∀ a₀ a₁ b₀ b₁ : ℤ, (a₀ = 1 ∨ a₀ = -1) → (a₁ = 1 ∨ a₁ = -1) → (b₀ = 1 ∨ b₀ = -1) →
    (b₁ = 1 ∨ b₁ = -1) → a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) = 2 ∨ a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) = -2 := by
  rintro a₀ a₁ b₀ b₁ (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> norm_num

/-- **Every local mixture obeys `|S| ≤ 2`**, so it cannot reach `2√2`. -/
theorem local_mixture {ι : Type*} (s : Finset ι) (p S : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1)
    (hS : ∀ i ∈ s, |S i| ≤ 2) : |∑ i ∈ s, p i * S i| ≤ 2 := by
  calc |∑ i ∈ s, p i * S i| ≤ ∑ i ∈ s, |p i * S i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, p i * 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hp i hi)]
        exact mul_le_mul_of_nonneg_left (hS i hi) (hp i hi)
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

/-- `2√2 > 2`: the golden value is out of reach of every local mixture. -/
theorem tsirelson_gt_local : (2 : ℝ) < 2 * √2 := by
  have : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end RH.ThesisCh11.Bell
