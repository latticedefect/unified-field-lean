
/-! ## Levels multiply -/

section Prod

variable {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]

/-- The matrix over `R₁ × R₂` of two matrices. -/
def pairM (M : Matrix (Fin 2) (Fin 2) R₁) (N : Matrix (Fin 2) (Fin 2) R₂) : Matrix (Fin 2) (Fin 2) (R₁ × R₂) :=
  Matrix.of fun i j => (M i j, N i j)

theorem pairM_mul (M M' : Matrix (Fin 2) (Fin 2) R₁) (N N' : Matrix (Fin 2) (Fin 2) R₂) :
    pairM M N * pairM M' N' = pairM (M * M') (N * N') := by
  ext i j <;> simp [pairM, Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum]

theorem pairM_add (M M' : Matrix (Fin 2) (Fin 2) R₁) (N N' : Matrix (Fin 2) (Fin 2) R₂) :
    pairM M N + pairM M' N' = pairM (M + M') (N + N') := by
  ext i j <;> simp [pairM]

theorem pairM_sub (M M' : Matrix (Fin 2) (Fin 2) R₁) (N N' : Matrix (Fin 2) (Fin 2) R₂) :
    pairM M N - pairM M' N' = pairM (M - M') (N - N') := by
  ext i j <;> simp [pairM]

theorem pairM_smul (c : R₁ × R₂) (M : Matrix (Fin 2) (Fin 2) R₁) (N : Matrix (Fin 2) (Fin 2) R₂) :
    c • pairM M N = pairM (c.1 • M) (c.2 • N) := by
  ext i j <;> simp [pairM]

theorem one_eq_pairM : (1 : Matrix (Fin 2) (Fin 2) (R₁ × R₂)) = pairM 1 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [pairM]

/-- **Levels multiply**: two levels give one over the product ring. By the Chinese remainder theorem (cited) the ring of
the product of two coprime levels is the product of their rings, so every squarefree level prime to `6` is a product of
prime levels (`exists_level`). -/
def IcoLevel.prod (L₁ : IcoLevel R₁) (L₂ : IcoLevel R₂) : IcoLevel (R₁ × R₂) where
  r := (L₁.r, L₂.r)
  hr := Prod.ext L₁.hr L₂.hr
  two := Prod.isUnit_iff.2 ⟨L₁.two, L₂.two⟩
  three := Prod.isUnit_iff.2 ⟨L₁.three, L₂.three⟩
  split :=
    { i := pairM L₁.split.i L₂.split.i
      j := pairM L₁.split.j L₂.split.j
      k := pairM L₁.split.k L₂.split.k
      i_mul_i := by
        rw [pairM_mul, L₁.split.i_mul_i, L₂.split.i_mul_i, one_eq_pairM, pairM_smul, pairM_smul, pairM_add]; rfl
      j_mul_j := by
        rw [pairM_mul, L₁.split.j_mul_j, L₂.split.j_mul_j, one_eq_pairM, pairM_smul]; rfl
      i_mul_j := by rw [pairM_mul, L₁.split.i_mul_j, L₂.split.i_mul_j]
      j_mul_i := by
        rw [pairM_mul, L₁.split.j_mul_i, L₂.split.j_mul_i, pairM_smul, pairM_sub]; rfl }

end Prod

/-- **The level `1`**: the zero ring, one class, the ten neighbours all in it. -/
def IcoLevel.one : IcoLevel PUnit where
  r := 0
  hr := Subsingleton.elim _ _
  two := isUnit_of_subsingleton _
  three := isUnit_of_subsingleton _
  split :=
    { i := 0
      j := 0
      k := 0
      i_mul_i := Subsingleton.elim _ _
      j_mul_j := Subsingleton.elim _ _
      i_mul_j := Subsingleton.elim _ _
      j_mul_i := Subsingleton.elim _ _ }
