import Vendor.Whole.Dec29.HurwitzP2.Reduction

/-!
# The integer matrices of determinant `p`, by right and by left cosets of `SL₂(ℤ)`

Tom, 2026-12-29: "Prove TowerShape". The `p + 1` sublattices of index `p` of `ℤ²` and the `p + 1` superlattices of
index `p` are the two coset decompositions of `{B ∈ M₂(ℤ) : det B = p}`.

* `Ar p o`: `(p 0; 0 1)` (`o = none`) and `(1 0; i p)` (`o = some i`, `i ∈ ℤ/p`);
* **`exists_Ar_mul`**, **`Ar_mul_inj`**: every `B` of determinant `p` is `Ar p o · γ` for exactly one `(o, γ)`,
  `γ ∈ SL₂(ℤ)`; the index is read off `B` mod `p` (`idx_Ar_mul`);
* **`card_det_eq_sum`** and **`card_det_eq_sum_left`**: for every property `Q` of matrices,
  `#{B : det B = p, Q B} = Σ_o #{γ : Q (Ar p o · γ)} = Σ_o #{δ : Q (δ · (Ar p o)ᵀ)}` (the left one by transposing);
* `IntAt p o g`, `down p o g`, **`act_Ar_transpose_iff`**: `h ∘ (Ar p o)ᵀ = g` exactly when `g` is integral on the
  superlattice of index `p` named by `o` (`IntAt`) and `h = down p o g`, the form `g` read on that superlattice.
-/

set_option autoImplicit false

open scoped MatrixGroups Matrix

namespace RH.HurwitzP2

variable (p : ℕ) [hp : Fact p.Prime]

/-- The right coset representatives `(p 0; 0 1)` and `(1 0; i p)`. -/
def Ar : Option (ZMod p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(p : ℤ), 0; 0, 1]
  | some i => !![1, 0; ((i.val : ℕ) : ℤ), (p : ℤ)]

theorem det_Ar (o : Option (ZMod p)) : (Ar p o).det = p := by
  cases o <;> simp [Ar, Matrix.det_fin_two]

omit hp in
theorem Ar_none_mul (γ : SL(2, ℤ)) :
    Ar p none * (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![p * γ 0 0, p * γ 0 1; γ 1 0, γ 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ar, Matrix.mul_apply, Fin.sum_univ_two]

theorem Ar_some_mul (i : ZMod p) (γ : SL(2, ℤ)) :
    Ar p (some i) * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0, γ 0 1; (i.val : ℤ) * γ 0 0 + p * γ 1 0, (i.val : ℤ) * γ 0 1 + p * γ 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ar, Matrix.mul_apply, Fin.sum_univ_two]

theorem cast_val (i : ZMod p) : (((i.val : ℕ) : ℤ) : ZMod p) = i := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem cast_p : ((p : ℤ) : ZMod p) = 0 := by
  rw [Int.cast_natCast, ZMod.natCast_self]

theorem dvd_of_cast {x : ℤ} (h : (x : ZMod p) = 0) : (p : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x p).1 h

/-- The coset index of a matrix, read mod `p`. -/
noncomputable def idx (B : Matrix (Fin 2) (Fin 2) ℤ) : Option (ZMod p) :=
  if (B 0 0 : ZMod p) = 0 ∧ (B 0 1 : ZMod p) = 0 then none
  else some (if (B 0 0 : ZMod p) ≠ 0 then (B 1 0 : ZMod p) / (B 0 0 : ZMod p) else (B 1 1 : ZMod p) / (B 0 1 : ZMod p))

theorem det_SL_zmod (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod p) * (γ 1 1 : ZMod p) - (γ 0 1 : ZMod p) * (γ 1 0 : ZMod p) = 1 := by
  have := congrArg (Int.cast : ℤ → ZMod p) (det_SL γ)
  push_cast at this
  exact this

theorem idx_Ar_mul (o : Option (ZMod p)) (γ : SL(2, ℤ)) : idx p (Ar p o * γ) = o := by
  cases o with
  | none =>
    rw [Ar_none_mul]
    simp [idx]
  | some i =>
    rw [Ar_some_mul]
    have hdet := det_SL_zmod p γ
    simp only [idx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
    have hne : ¬((γ 0 0 : ZMod p) = 0 ∧ (γ 0 1 : ZMod p) = 0) := by
      rintro ⟨h0, h1⟩; rw [h0, h1] at hdet; simp at hdet
    rw [if_neg hne]
    congr 1
    by_cases h0 : (γ 0 0 : ZMod p) = 0
    · rw [if_neg (not_not.2 h0)]
      have h1 : (γ 0 1 : ZMod p) ≠ 0 := fun h1 => hne ⟨h0, h1⟩
      field_simp
    · rw [if_pos h0]
      field_simp

/-- Left cancellation by a matrix of nonzero determinant. -/
theorem mul_cancel_of_det {A X Y : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) (h : A * X = A * Y) : X = Y := by
  have h2 : A.adjugate * A * X = A.adjugate * A * Y := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at h2
  exact smul_right_injective _ hA h2

theorem Ar_mul_inj {o o' : Option (ZMod p)} {γ γ' : SL(2, ℤ)}
    (h : Ar p o * (γ : Matrix (Fin 2) (Fin 2) ℤ) = Ar p o' * γ') : o = o' ∧ γ = γ' := by
  have ho : o = o' := by rw [← idx_Ar_mul p o γ, h, idx_Ar_mul]
  subst ho
  refine ⟨rfl, Subtype.ext (mul_cancel_of_det ?_ h)⟩
  rw [det_Ar]; exact_mod_cast hp.out.ne_zero

/-- **Every matrix of determinant `p` is `Ar p o · γ`.** -/
theorem exists_Ar_mul {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.det = p) :
    ∃ (o : Option (ZMod p)) (γ : SL(2, ℤ)), Ar p o * (γ : Matrix (Fin 2) (Fin 2) ℤ) = B := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = p := by rwa [Matrix.det_fin_two] at hB
  have hdetZ : (B 0 0 : ZMod p) * (B 1 1 : ZMod p) - (B 0 1 : ZMod p) * (B 1 0 : ZMod p) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hdet
    push_cast at this
    rw [this, ZMod.natCast_self]
  by_cases hn : (B 0 0 : ZMod p) = 0 ∧ (B 0 1 : ZMod p) = 0
  · obtain ⟨u, hu⟩ := dvd_of_cast p hn.1
    obtain ⟨v, hv⟩ := dvd_of_cast p hn.2
    have hd1 : u * B 1 1 - v * B 1 0 = 1 := by
      have : (p : ℤ) * (u * B 1 1 - v * B 1 0) = p * 1 := by
        linear_combination hdet - B 1 1 * hu + B 1 0 * hv
      exact mul_left_cancel₀ hp0 this
    refine ⟨none, ⟨!![u, v; B 1 0, B 1 1], by rw [Matrix.det_fin_two_of]; exact hd1⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ar, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination -hu | linear_combination -hv
  · set i : ZMod p := if (B 0 0 : ZMod p) ≠ 0 then (B 1 0 : ZMod p) / (B 0 0 : ZMod p)
      else (B 1 1 : ZMod p) / (B 0 1 : ZMod p) with hi
    have hc1 : (B 1 0 : ZMod p) = i * (B 0 0 : ZMod p) ∧ (B 1 1 : ZMod p) = i * (B 0 1 : ZMod p) := by
      by_cases h0 : (B 0 0 : ZMod p) = 0
      · have h1 : (B 0 1 : ZMod p) ≠ 0 := fun h1 => hn ⟨h0, h1⟩
        rw [hi, if_neg (not_not.2 h0)]
        rw [h0] at hdetZ ⊢
        constructor
        · simp only [mul_zero]
          have : (B 0 1 : ZMod p) * (B 1 0 : ZMod p) = 0 := by linear_combination -hdetZ
          exact (mul_eq_zero.1 this).resolve_left h1
        · field_simp
      · rw [hi, if_pos h0]
        constructor
        · field_simp
        · field_simp
          linear_combination hdetZ
    obtain ⟨u, hu⟩ := dvd_of_cast p (x := B 1 0 - (i.val : ℤ) * B 0 0) (by push_cast; rw [ZMod.natCast_zmod_val, hc1.1]; ring)
    obtain ⟨v, hv⟩ := dvd_of_cast p (x := B 1 1 - (i.val : ℤ) * B 0 1) (by push_cast; rw [ZMod.natCast_zmod_val, hc1.2]; ring)
    have hd1 : B 0 0 * v - B 0 1 * u = 1 := by
      have : (p : ℤ) * (B 0 0 * v - B 0 1 * u) = p * 1 := by
        linear_combination hdet - B 0 0 * hv + B 0 1 * hu
      exact mul_left_cancel₀ hp0 this
    refine ⟨some i, ⟨!![B 0 0, B 0 1; u, v], by rw [Matrix.det_fin_two_of]; exact hd1⟩, ?_⟩
    ext r s; fin_cases r <;> fin_cases s <;> simp [Ar, Matrix.mul_apply, Fin.sum_univ_two, -ZMod.natCast_val]
    · linear_combination -hu
    · linear_combination -hv

/-- **`#{B : det B = p, Q B} = Σ_o #{γ ∈ SL₂(ℤ) : Q (Ar p o · γ)}`.** -/
theorem card_det_eq_sum (Q : Matrix (Fin 2) (Fin 2) ℤ → Prop)
    (hfin : ∀ o, Finite {γ : SL(2, ℤ) // Q (Ar p o * γ)}) :
    Nat.card {B : Matrix (Fin 2) (Fin 2) ℤ // B.det = p ∧ Q B} =
      ∑ o : Option (ZMod p), Nat.card {γ : SL(2, ℤ) // Q (Ar p o * γ)} := by
  rw [← Nat.card_sigma]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨Ar p x.1 * x.2.1, by rw [Matrix.det_mul, det_Ar, x.2.1.det_coe, mul_one], x.2.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨o, γ, hγ⟩ ⟨o', γ', hγ'⟩ h
    have h' := congrArg Subtype.val h
    simp only at h'
    obtain ⟨rfl, rfl⟩ := Ar_mul_inj p h'
    rfl
  · rintro ⟨B, hB, hQ⟩
    obtain ⟨o, γ, h⟩ := exists_Ar_mul p hB
    exact ⟨⟨o, γ, by rw [h]; exact hQ⟩, Subtype.ext h⟩

/-- The transpose in `SL₂(ℤ)`. -/
def trSL (γ : SL(2, ℤ)) : SL(2, ℤ) := ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ, by rw [Matrix.det_transpose]; exact γ.2⟩

theorem trSL_trSL (γ : SL(2, ℤ)) : trSL (trSL γ) = γ := Subtype.ext (Matrix.transpose_transpose _)

/-- **`#{B : det B = p, Q B} = Σ_o #{δ ∈ SL₂(ℤ) : Q (δ · (Ar p o)ᵀ)}`**, by transposing. -/
theorem card_det_eq_sum_left (Q : Matrix (Fin 2) (Fin 2) ℤ → Prop)
    (hfin : ∀ o, Finite {δ : SL(2, ℤ) // Q (δ * (Ar p o)ᵀ)}) :
    Nat.card {B : Matrix (Fin 2) (Fin 2) ℤ // B.det = p ∧ Q B} =
      ∑ o : Option (ZMod p), Nat.card {δ : SL(2, ℤ) // Q (δ * (Ar p o)ᵀ)} := by
  -- the transpose of each piece
  have e : ∀ o, {δ : SL(2, ℤ) // Q (δ * (Ar p o)ᵀ)} ≃ {γ : SL(2, ℤ) // Q ((Ar p o * γ)ᵀ)} := fun o =>
    { toFun := fun δ => ⟨trSL δ.1, by
        show Q ((Ar p o * (δ.1 : Matrix (Fin 2) (Fin 2) ℤ)ᵀ)ᵀ)
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; exact δ.2⟩
      invFun := fun γ => ⟨trSL γ.1, by
        show Q ((γ.1 : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * (Ar p o)ᵀ)
        rw [← Matrix.transpose_mul]; exact γ.2⟩
      left_inv := fun δ => Subtype.ext (trSL_trSL δ.1)
      right_inv := fun γ => Subtype.ext (trSL_trSL γ.1) }
  have hT : Nat.card {B : Matrix (Fin 2) (Fin 2) ℤ // B.det = p ∧ Q B} =
      Nat.card {B : Matrix (Fin 2) (Fin 2) ℤ // B.det = p ∧ Q Bᵀ} :=
    Nat.card_congr
      { toFun := fun B => ⟨B.1ᵀ, by rw [Matrix.det_transpose]; exact B.2.1, by rw [Matrix.transpose_transpose]; exact B.2.2⟩
        invFun := fun B => ⟨B.1ᵀ, by rw [Matrix.det_transpose]; exact B.2.1, B.2.2⟩
        left_inv := fun B => Subtype.ext (Matrix.transpose_transpose _)
        right_inv := fun B => Subtype.ext (Matrix.transpose_transpose _) }
  rw [hT, card_det_eq_sum p (fun B => Q Bᵀ) (fun o => (e o).finite_iff.1 (hfin o))]
  exact Finset.sum_congr rfl fun o _ => (Nat.card_congr (e o)).symm

/-! ## Forms on the superlattices of index `p` -/

/-- `g` is integral on the superlattice of index `p` named by `o`: `p² ∣ a, p ∣ b` (`o = none`); `p ∣ b − 2aj`,
`p² ∣ aj² − bj + c` (`o = some j`). -/
def IntAt (o : Option (ZMod p)) (g : ℤ × ℤ × ℤ) : Prop :=
  match o with
  | none => (p : ℤ) ^ 2 ∣ g.1 ∧ (p : ℤ) ∣ g.2.1
  | some i => (p : ℤ) ∣ g.2.1 - 2 * g.1 * (i.val : ℤ) ∧ (p : ℤ) ^ 2 ∣ g.1 * (i.val : ℤ) ^ 2 - g.2.1 * (i.val : ℤ) + g.2.2

instance (o : Option (ZMod p)) (g : ℤ × ℤ × ℤ) : Decidable (IntAt p o g) :=
  match o with
  | none => inferInstanceAs (Decidable (_ ∧ _))
  | some _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `g` read on the superlattice named by `o`. -/
def down (o : Option (ZMod p)) (g : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match o with
  | none => (g.1 / (p : ℤ) ^ 2, g.2.1 / p, g.2.2)
  | some i => (g.1, (g.2.1 - 2 * g.1 * (i.val : ℤ)) / p, (g.1 * (i.val : ℤ) ^ 2 - g.2.1 * (i.val : ℤ) + g.2.2) / (p : ℤ) ^ 2)

omit hp in
theorem act_Ar_none_transpose (h : ℤ × ℤ × ℤ) : act h (Ar p none)ᵀ = (h.1 * (p : ℤ) ^ 2, h.2.1 * p, h.2.2) := by
  simp [act, val, Ar]

theorem act_Ar_some_transpose (i : ZMod p) (h : ℤ × ℤ × ℤ) :
    act h (Ar p (some i))ᵀ = (h.1, 2 * h.1 * (i.val : ℤ) + h.2.1 * p,
      h.1 * (i.val : ℤ) ^ 2 + h.2.1 * (i.val : ℤ) * p + h.2.2 * (p : ℤ) ^ 2) := by
  simp [act, val, Ar]

/-- **`h ∘ (Ar p o)ᵀ = g` exactly when `g` is integral on the superlattice `o` and `h` is `g` read there.** -/
theorem act_Ar_transpose_iff (o : Option (ZMod p)) (h g : ℤ × ℤ × ℤ) :
    act h (Ar p o)ᵀ = g ↔ IntAt p o g ∧ h = down p o g := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  obtain ⟨a, b, c⟩ := g
  obtain ⟨x, y, z⟩ := h
  cases o with
  | none =>
    rw [act_Ar_none_transpose]
    simp only [IntAt, down, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨⟨⟨x, by ring⟩, ⟨y, by ring⟩⟩, by rw [Int.mul_ediv_cancel _ hp2], by rw [Int.mul_ediv_cancel _ hp0], rfl⟩
    · rintro ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl, rfl, rfl⟩
      rw [Int.mul_ediv_cancel_left _ hp2, Int.mul_ediv_cancel_left _ hp0]
      exact ⟨by ring, by ring, rfl⟩
  | some i =>
    rw [act_Ar_some_transpose]
    simp only [IntAt, down, Prod.mk.injEq]
    set j : ℤ := (i.val : ℤ)
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      have e1 : 2 * x * j + y * p - 2 * x * j = p * y := by ring
      have e2 : x * j ^ 2 - (2 * x * j + y * p) * j + (x * j ^ 2 + y * j * p + z * p ^ 2) = p ^ 2 * z := by ring
      rw [e1, e2]
      exact ⟨⟨⟨y, rfl⟩, ⟨z, rfl⟩⟩, rfl, by rw [Int.mul_ediv_cancel_left _ hp0],
        by rw [Int.mul_ediv_cancel_left _ hp2]⟩
    · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl, rfl, rfl⟩
      rw [hu, hv, Int.mul_ediv_cancel_left _ hp2, Int.mul_ediv_cancel_left _ hp0]
      refine ⟨rfl, by linear_combination -hu, by linear_combination -hv - j * hu⟩

end RH.HurwitzP2
