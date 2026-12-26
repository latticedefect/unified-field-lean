import Vendor.Whole.Dec26.GrassmannCluster.LadderLattice

/-!
# The X₁₁₅₂ lattice in the `Gr(3, 14)` rung

Tom 2026-12-26: "Yes, do X₁₁₅₂".

The rank-33 search (`intake/raw/plans_2026-12-25/rank33_search/`) found the 17 sections of the rank-17 elliptic fibration
of the K3 surface `X₁₁₅₂` and their Mordell–Weil lattice `L` (job A, `sections.json`: even, positive definite, rank 17,
determinant 1152, minimum 4, discriminant group `ℤ/1152`), the lattice behind the rank-32 record #4239. All fibres are
`I₁`, so `NS(X) = U ⊕ L(−1)` and `L(−1)` sits in the frame `U^⊥ = II_{2,18}` of the K3 lattice with a rank-3
transcendental complement. With our sign (the rung is the frame with the sign flipped):

* `Lx1152`: `L`, from `sections.json`. `R20`: the `Gr(3, 14)` rung `E₈ ⊕ E₈ ⊕ U ⊕ U` (`frame_chi2`).
* **`x1152_embedding`**: an explicit primitive embedding `L ↪ R20` (`Eembᵀ R20 Eemb = L`, a left inverse `Yl`), whose
  orthogonal complement contains `T' = [[2, 1, 1], [1, −2, 0], [1, 0, −230]]` (signature `(1, 2)`, determinant 1152,
  discriminant form `−q_L`): `L ⊕ T'` glued along `ℤ/1152` is the rung. `T'(−1)` is in the genus of the transcendental
  lattice of `X₁₁₅₂`.
* `IsoZ.embed`: an embedding carries along an integral congruence. **`x1152_in_rung`**: so `L` embeds primitively in the
  all-plus form of the `Gr(3, 14)` seed itself.

The sections and their lattice are a Sage computation (job A); Lean checks the lattice facts.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

/-- The Mordell–Weil lattice of the rank-17 fibration of `X₁₁₅₂` (`sections.json`, `basis_gram`). -/
def Lx1152 : Matrix (Fin 17) (Fin 17) ℤ :=
  !![4, 2, -2, -2, 1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 0, 1, 1;
      2, 4, -1, -1, 2, -1, -1, 1, 1, 1, 2, -1, 2, -1, 1, -1, 0;
      -2, -1, 4, 2, -2, 0, 0, -1, -2, -1, -1, 0, -1, 1, 1, 0, -1;
      -2, -1, 2, 4, -2, -1, -1, -1, 0, -1, -1, 0, 0, 2, 0, -1, 0;
      1, 2, -2, -2, 4, 0, -1, 0, 2, 1, 2, 0, 1, -1, -1, 0, 0;
      0, -1, 0, -1, 0, 4, 2, 0, -1, 0, 0, 0, -1, -2, 1, 2, 0;
      1, -1, 0, -1, -1, 2, 4, 0, -2, -1, -1, 0, -1, -1, 1, 2, 1;
      0, 1, -1, -1, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0, 1, -1, 0;
      1, 1, -2, 0, 2, -1, -2, 0, 4, 1, 1, 0, 0, 0, -2, -1, 1;
      0, 1, -1, -1, 1, 0, -1, 1, 1, 4, 2, 1, 1, -1, 0, 0, -2;
      1, 2, -1, -1, 2, 0, -1, 0, 1, 2, 4, 0, 0, 0, 0, 1, -1;
      0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4, -1, 1, -1, 1, -1;
      0, 2, -1, 0, 1, -1, -1, 0, 0, 1, 0, -1, 4, -1, 1, -2, -1;
      -1, -1, 1, 2, -1, -2, -1, 0, 0, -1, 0, 1, -1, 4, -1, -1, -1;
      0, 1, 1, 0, -1, 1, 1, 1, -2, 0, 0, -1, 1, -1, 4, 0, -1;
      1, -1, 0, -1, 0, 2, 2, -1, -1, 0, 1, 1, -2, -1, 0, 4, 0;
      1, 0, -1, 0, 0, 0, 1, 0, 1, -2, -1, -1, -1, -1, -1, 0, 4]

/-- The `Gr(3, 14)` rung, `E₈ ⊕ E₈ ⊕ U ⊕ U`, on `Fin 20`. -/
def R20 : Matrix (Fin 20) (Fin 20) ℤ :=
  (Matrix.fromBlocks CartanMatrix.E₈ 0 0 W12).submatrix (finSumFinEquiv (m := 8) (n := 12)).symm
    (finSumFinEquiv (m := 8) (n := 12)).symm

/-- The embedding, columns the images of the 17 basis sections. -/
def Eemb : Matrix (Fin 20) (Fin 17) ℤ :=
  !![87, 88, 42, 0, 0, -86, -43, 2, -42, -84, -43, 43, 45, 85, -42, -88, 0;
      133, 135, 66, 0, 1, -134, -67, 2, -65, -131, -67, 67, 69, 133, -67, -137, 0;
      178, 180, 88, 2, -1, -177, -88, 3, -87, -174, -90, 89, 92, 176, -87, -181, 0;
      264, 267, 131, 1, 0, -265, -132, 4, -129, -260, -133, 132, 136, 264, -132, -271, 0;
      223, 226, 111, 1, 0, -224, -112, 3, -109, -220, -112, 111, 115, 223, -111, -229, 0;
      168, 170, 84, 1, 0, -169, -85, 2, -82, -166, -84, 84, 86, 169, -84, -173, 0;
      104, 105, 52, 1, 0, -103, -52, 1, -50, -102, -52, 52, 53, 103, -51, -106, 0;
      35, 35, 17, 0, 0, -34, -17, 1, -16, -33, -17, 18, 17, 34, -17, -35, 0;
      82, 83, 41, 0, 0, -84, -43, 1, -41, -83, -42, 41, 42, 83, -41, -85, 0;
      121, 122, 61, 1, -1, -124, -64, 1, -60, -122, -63, 61, 62, 122, -61, -125, 0;
      163, 165, 82, 0, 0, -167, -86, 2, -81, -165, -84, 81, 83, 165, -82, -169, 0;
      243, 246, 122, 1, 0, -250, -129, 3, -120, -246, -125, 122, 124, 247, -123, -252, 0;
      206, 208, 103, 1, 0, -212, -109, 2, -101, -208, -106, 103, 105, 209, -104, -213, 0;
      157, 159, 79, 1, 0, -162, -84, 2, -77, -159, -81, 79, 80, 160, -80, -163, 0;
      104, 106, 53, 1, 0, -108, -56, 1, -51, -105, -53, 52, 53, 106, -53, -108, 0;
      53, 54, 28, 1, -1, -55, -28, 1, -27, -54, -28, 27, 27, 54, -26, -55, 0;
      -3, -2, -1, -2, 2, 0, -1, 0, 1, 2, 3, -1, -1, 1, -1, 0, -2;
      1, 1, 1, 1, -1, 0, 0, 0, -1, 0, -1, 1, 1, 0, 1, 0, -1;
      -1332, -1372, -676, -20, 0, 1392, 716, -20, 656, 1352, 696, -656, -716, -1372, 676, 1432, 0;
      2, 2, 1, 0, 0, -2, -1, 0, -1, -2, -1, 1, 1, 2, -1, -2, 0]

/-- A left inverse: the embedding is primitive. -/
def Yl : Matrix (Fin 17) (Fin 20) ℤ :=
  !![87, -36, -106, 108, -215, -136, -79, 523, -10139, 0, -15, 10189, -166, -10200, 41, -50, -30, 60, -30, 34;
      -56, 23, 68, -70, 138, 86, 49, -330, 6421, 0, 10, -6453, 105, 6460, -26, 31, 19, -38, 19, -19;
      1, 0, -1, 1, -1, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5;
      214, -89, -263, 266, -532, -341, -200, 1310, -25347, 0, -38, 25474, -416, -25500, 102, -126, -75, 150, -75, 70;
      280, -115, -344, 346, -694, -445, -262, 1712, -33122, 0, -49, 33286, -543, -33320, 132, -164, -98, 196, -98, 101;
      -60, 25, 74, -75, 149, 96, 56, -367, 7096, 0, 11, -7132, 116, 7140, -29, 35, 21, -42, 21, -19;
      105, -44, -130, 131, -261, -169, -99, 647, -12504, 0, -19, 12567, -205, -12580, 50, -62, -37, 74, -37, 35;
      198, -82, -243, 245, -489, -314, -184, 1205, -23321, 0, -35, 23437, -383, -23460, 93, -115, -69, 138, -69, 69;
      -20, 8, 24, -25, 51, 31, 19, -122, 2365, 0, 3, -2377, 39, 2380, -10, 12, 7, -14, 7, -11;
      -97, 41, 120, -121, 240, 156, 90, -594, 11490, 0, 18, -11549, 189, 11560, -46, 57, 34, -68, 34, -34;
      35, -15, -43, 44, -86, -55, -31, 209, -4054, 0, -7, 4076, -67, -4080, 17, -20, -12, 24, -12, 13;
      -106, 44, 130, -131, 262, 168, 99, -646, 12506, 0, 18, -12567, 205, 12580, -50, 62, 37, -74, 37, -37;
      -93, 39, 115, -116, 233, 150, 89, -578, 11152, 0, 16, -11208, 183, 11220, -45, 56, 33, -66, 33, -30;
      -3, 2, 4, -6, 9, 6, 1, -17, 335, 0, 1, -339, 6, 340, -3, 2, 1, -2, 1, 7;
      40, -16, -49, 48, -98, -63, -38, 245, -4732, 0, -7, 4755, -77, -4760, 18, -23, -14, 28, -14, 12;
      6, -2, -7, 6, -13, -9, -6, 35, -678, 0, -1, 680, -11, -680, 2, -3, -2, 4, -2, 19;
      -208, 87, 257, -259, 516, 333, 195, -1276, 24671, 0, 37, -24795, 405, 24820, -99, 123, 73, -147, 73, -68]

/-- Three vectors orthogonal to the image, spanning `T'`. -/
def Tc : Matrix (Fin 20) (Fin 3) ℤ :=
  !![0, -173, 1241; 0, -267, 1939; 0, -357, 2549; 0, -529, 3833; 0, -447, 3239; 0, -337, 2449; 0, -208, 1496;
      0, -69, 493; 0, -165, 1205; 1, -244, 1768; 1, -328, 2396; 2, -489, 3573; 1, -414, 3018; 0, -317, 2309;
      0, -210, 1530; 0, -108, 776; 0, 6, 18; 0, -3, -9; -2, 2710, -19834; 0, -4, 29]

/-- `T'`: signature `(1, 2)`, determinant 1152, discriminant form `−q_L`. -/
def Tx : Matrix (Fin 3) (Fin 3) ℤ := !![2, 1, 1; 1, -2, 0; 1, 0, -230]

/-- **The X₁₁₅₂ lattice embeds primitively in the `Gr(3, 14)` rung, with complement `T'`.** -/
theorem x1152_embedding :
    Eembᵀ * R20 * Eemb = Lx1152 ∧ Yl * Eemb = 1 ∧ Tcᵀ * R20 * Eemb = 0 ∧ Tcᵀ * R20 * Tc = Tx :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- An embedding carries along an integral congruence. -/
theorem IsoZ.embed {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (h : IsoZ A B) {Lm : Matrix μ μ ℤ} {E : Matrix κ μ ℤ} {Y : Matrix μ κ ℤ}
    (hE : Eᵀ * B * E = Lm) (hY : Y * E = 1) :
    ∃ (E' : Matrix ι μ ℤ) (Y' : Matrix μ ι ℤ), E'ᵀ * A * E' = Lm ∧ Y' * E' = 1 := by
  obtain ⟨e, P, Q, hPQ, hB⟩ := h
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  refine ⟨P * E.submatrix e.symm id, Y.submatrix id e.symm * Q, ?_, ?_⟩
  · rw [← hE, ← hB, Matrix.transpose_mul, Matrix.transpose_submatrix]
    have h1 : (Pᵀ * A * P) = ((Pᵀ * A * P).submatrix e e).submatrix e.symm e.symm := by ext; simp
    calc (Eᵀ.submatrix id e.symm * Pᵀ) * A * (P * E.submatrix e.symm id)
        = Eᵀ.submatrix id e.symm * (Pᵀ * A * P) * E.submatrix e.symm id := by simp only [Matrix.mul_assoc]
      _ = Eᵀ.submatrix id e.symm * ((Pᵀ * A * P).submatrix e e).submatrix e.symm e.symm * E.submatrix e.symm id := by
          rw [← h1]
      _ = Eᵀ * (Pᵀ * A * P).submatrix e e * E := by
          rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  · calc Y.submatrix id e.symm * Q * (P * E.submatrix e.symm id)
        = Y.submatrix id e.symm * (Q * P) * E.submatrix e.symm id := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQP, Matrix.mul_one, Matrix.submatrix_mul_equiv, hY, Matrix.submatrix_id_id]

theorem rung_chi2_R20 : IsoZ (allPlus (grid 2 10)) R20 :=
  frame_chi2.trans (IsoZ.of_submatrix (finSumFinEquiv (m := 8) (n := 12)).symm rfl)

/-- **The X₁₁₅₂ lattice in the Grassmannian**: it embeds primitively in the all-plus form of the `Gr(3, 14)` seed. -/
theorem x1152_in_rung : ∃ (E : Matrix (Fin (2 * 10)) (Fin 17) ℤ) (Y : Matrix (Fin 17) (Fin (2 * 10)) ℤ),
    Eᵀ * allPlus (grid 2 10) * E = Lx1152 ∧ Y * E = 1 :=
  IsoZ.embed rung_chi2_R20 x1152_embedding.1 x1152_embedding.2.1

end RH.GrassmannCluster
