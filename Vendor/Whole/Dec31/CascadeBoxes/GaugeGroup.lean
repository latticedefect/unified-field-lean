import Mathlib

/-!
# The gauge group of the Standard Model is what commutes with hypercharge in `SU(5)`

Tom, 2026-12-31: "do all of it". The box is from Emad Mostaque's CASCADE (`Physics/Cascade/Gauge.lean`, `Facts.split`).

**In plain words.** Five directions, three of one hypercharge and two of another. The turns of determinant one that leave the hypercharge alone are a turn of the three and a turn of the two whose determinants cancel: colour, the weak force and hypercharge, and nothing else. The map from `SU(3) × SU(2) × U(1)` is onto, and it forgets exactly six elements.

* `hyperM`: `diag(−⅓, −⅓, −⅓, ½, ½)`. **`commutes_iff`**: a matrix of `SU(5)` commutes with it iff it is `A ⊕ B` with `A ∈ U(3)`, `B ∈ U(2)`, `det A · det B = 1`.
* `smMap`: `(a, b, z) ↦ z^{−2} a ⊕ z³ b`. **`smMap_surj`**: every such matrix is one of these. **`smMap_ker`**: `(a, b, z)` goes to `1` iff `z⁶ = 1`, `a = z²`, `b = z^{−3}`. **`six`**: six elements.
-/

set_option autoImplicit false

open Matrix

noncomputable section

namespace RH.CascadeBoxes

/-- Three colours and two weak directions. -/
abbrev Five := Fin 3 ⊕ Fin 2

/-- **Hypercharge on the five directions.** -/
def hyperM : Matrix Five Five ℂ := Matrix.diagonal (Sum.elim (fun _ => -1 / 3) fun _ => 1 / 2)

theorem commutes_blocks (M : Matrix Five Five ℂ) : M * hyperM = hyperM * M ↔ M = fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
  constructor
  · intro h
    have key : ∀ i j, M i j * (Sum.elim (fun _ => -1 / 3) (fun _ => 1 / 2) j : ℂ) = (Sum.elim (fun _ => -1 / 3) (fun _ => 1 / 2) i : ℂ) * M i j := fun i j => by
      have := congrFun (congrFun h i) j
      rwa [hyperM, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    ext (i | i) (j | j)
    · rfl
    · have := key (Sum.inl i) (Sum.inr j)
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      show M (Sum.inl i) (Sum.inr j) = 0
      linear_combination (6 / 5) * this
    · have := key (Sum.inr i) (Sum.inl j)
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      show M (Sum.inr i) (Sum.inl j) = 0
      linear_combination (-6 / 5) * this
    · rfl
  · intro h
    rw [h]
    ext (i | i) (j | j) <;> simp [hyperM, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- **The gauge group**: a matrix of `SU(5)` commutes with hypercharge iff it is a `U(3)` block and a `U(2)` block whose determinants cancel. -/
theorem commutes_iff (M : Matrix Five Five ℂ) : (M ∈ specialUnitaryGroup Five ℂ ∧ M * hyperM = hyperM * M) ↔
    ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ, A.det * B.det = 1 ∧ M = fromBlocks A 0 0 B := by
  have bl : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ), fromBlocks A 0 0 B ∈ specialUnitaryGroup Five ℂ ↔ A ∈ unitaryGroup (Fin 3) ℂ ∧ B ∈ unitaryGroup (Fin 2) ℂ ∧ A.det * B.det = 1 := fun A B => by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, mem_unitaryGroup_iff, mem_unitaryGroup_iff, det_fromBlocks_zero₂₁, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    simp [star_eq_conjTranspose, and_assoc]
  constructor
  · rintro ⟨h1, h2⟩
    rw [commutes_blocks] at h2
    rw [h2] at h1
    obtain ⟨a, b, c⟩ := (bl _ _).1 h1
    exact ⟨_, a, _, b, c, h2⟩
  · rintro ⟨A, a, B, b, c, rfl⟩
    exact ⟨(bl A B).2 ⟨a, b, c⟩, (commutes_blocks _).2 (by simp)⟩

/-- **From the three groups.** -/
def smMap (a : Matrix (Fin 3) (Fin 3) ℂ) (b : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Matrix Five Five ℂ := fromBlocks ((z ^ 2)⁻¹ • a) 0 0 (z ^ 3 • b)

theorem smMap_mul (a a' : Matrix (Fin 3) (Fin 3) ℂ) (b b' : Matrix (Fin 2) (Fin 2) ℂ) (z z' : ℂ) : smMap (a * a') (b * b') (z * z') = smMap a b z * smMap a' b' z' := by
  simp only [smMap, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_pow, mul_inv, smul_zero]
  rw [mul_comm (z' ^ 2)⁻¹, mul_comm (z' ^ 3)]

theorem smul_unitary {k : Type*} [Fintype k] [DecidableEq k] {c : ℂ} (hc : ‖c‖ = 1) {A : Matrix k k ℂ} (hA : A ∈ unitaryGroup k ℂ) : c • A ∈ unitaryGroup k ℂ := by
  rw [mem_unitaryGroup_iff] at hA ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp

/-- **Onto**: every element of the gauge group comes from `SU(3) × SU(2) × U(1)`. -/
theorem smMap_surj {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A ∈ unitaryGroup (Fin 3) ℂ) {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B ∈ unitaryGroup (Fin 2) ℂ) (h : A.det * B.det = 1) :
    ∃ a ∈ specialUnitaryGroup (Fin 3) ℂ, ∃ b ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ z : ℂ, ‖z‖ = 1 ∧ smMap a b z = fromBlocks A 0 0 B := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq B.det (n := 6) (by norm_num)
  have nB : ‖B.det‖ = 1 := by
    have := det_of_mem_unitary hB
    exact CStarRing.norm_of_mem_unitary this
  have nz : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 6 = 1 := by rw [← norm_pow, hz, nB]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1
  have z0 : z ≠ 0 := fun e => by rw [e, norm_zero] at nz; exact zero_ne_one nz
  refine ⟨z ^ 2 • A, mem_specialUnitaryGroup_iff.2 ⟨smul_unitary (by rw [norm_pow, nz, one_pow]) hA, ?_⟩, (z ^ 3)⁻¹ • B, mem_specialUnitaryGroup_iff.2 ⟨smul_unitary (by rw [norm_inv, norm_pow, nz, one_pow, inv_one]) hB, ?_⟩, z, nz, ?_⟩
  · rw [det_smul, Fintype.card_fin, ← pow_mul, hz, mul_comm]; exact h
  · have : B.det ≠ 0 := fun e => by rw [e, norm_zero] at nB; exact zero_ne_one nB
    rw [det_smul, Fintype.card_fin, inv_pow, ← pow_mul, hz, inv_mul_cancel₀ this]
  · rw [smMap, smul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 z0), mul_inv_cancel₀ (pow_ne_zero 3 z0), one_smul, one_smul]

/-- **What is forgotten.** -/
theorem smMap_ker {a : Matrix (Fin 3) (Fin 3) ℂ} (ha : a.det = 1) {b : Matrix (Fin 2) (Fin 2) ℂ} (hb : b.det = 1) {z : ℂ} (hz : z ≠ 0) :
    smMap a b z = 1 ↔ z ^ 6 = 1 ∧ a = z ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧ b = (z ^ 3)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h2 := pow_ne_zero 2 hz
  have h3 := pow_ne_zero 3 hz
  rw [smMap, ← fromBlocks_one, fromBlocks_inj]
  constructor
  · rintro ⟨h, -, -, h'⟩
    have e1 : a = z ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rw [← h, smul_smul, mul_inv_cancel₀ h2, one_smul]
    have e2 : b = (z ^ 3)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [← h', smul_smul, inv_mul_cancel₀ h3, one_smul]
    refine ⟨?_, e1, e2⟩
    rw [e1, det_smul, Fintype.card_fin, det_one, mul_one, ← pow_mul] at ha
    exact ha
  · rintro ⟨-, rfl, rfl⟩
    rw [smul_smul, smul_smul, inv_mul_cancel₀ h2, mul_inv_cancel₀ h3, one_smul, one_smul]; simp

/-- **Six elements.** -/
theorem six : {z : ℂ | z ^ 6 = 1}.ncard = 6 := by
  have h := (Complex.isPrimitiveRoot_exp 6 (by norm_num)).card_nthRootsFinset
  have e : {z : ℂ | z ^ 6 = 1} = (Polynomial.nthRootsFinset 6 (1 : ℂ) : Set ℂ) := by
    ext z; simp [Polynomial.mem_nthRootsFinset]
  rw [e, Set.ncard_coe_finset, h]

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.commutes_iff
#print axioms RH.CascadeBoxes.smMap_surj
#print axioms RH.CascadeBoxes.smMap_ker
#print axioms RH.CascadeBoxes.six
