/-- The bits of `a` as a number below `2¹⁶`. -/
def natOf (a : Fin 16 → ZMod 2) : Fin (2 ^ 16) :=
  finFunctionFinEquiv (fun j => (⟨(a j).val, ZMod.val_lt (a j)⟩ : Fin 2))

theorem vecNat_natOf (a : Fin 16 → ZMod 2) : vecNat (natOf a : ℕ) = a := by
  funext j
  have h := finFunctionFinEquiv_symm_apply_val (natOf a) j
  rw [natOf, Equiv.symm_apply_apply] at h
  show (((natOf a : ℕ) / 2 ^ (j : ℕ) % 2 : ℕ) : ZMod 2) = a j
  rw [natOf, ← h]
  exact ZMod.natCast_zmod_val (a j)

theorem natOf_bijective : Function.Bijective natOf := by
  have hinj : Function.Injective natOf := fun a b h => by
    rw [← vecNat_natOf a, ← vecNat_natOf b, h]
  exact (Fintype.bijective_iff_injective_and_card natOf).2 ⟨hinj, by simp [Fintype.card_fun, ZMod.card]⟩

theorem sum_fun_eq_range (f : (Fin 16 → ZMod 2) → ℕ) :
    ∑ v, f v = ∑ k ∈ range (2 ^ 16), f (vecNat k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (vecNat k))]
  exact Fintype.sum_bijective natOf natOf_bijective f (fun x => f (vecNat x)) fun a => by
    show f a = f (vecNat (natOf a : ℕ))
    rw [vecNat_natOf]

theorem wt_vecNat (g : Fin 16 → ℕ) (k : ℕ) : wt (vecNat k ᵥ* Gm g) = (setBits (wordOfF 16 g k)).length := by
  rw [setBits, ← card_filter_range, wt]
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  rw [Gm, vecMul_mask_eq]
  cases h : (wordOfF 16 g k).testBit x <;> simp [b2z, h]

/-- The number of weight-8 words of the code spanned by a mask basis is the kernel's count. -/
theorem count_w8 (g : Fin 16 → ℕ) :
    (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm g) = 8).card = countR (isW8 g) 16 0 := by
  rw [Finset.card_filter, countR_spec, sum_fun_eq_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wt_vecNat, zero_add]
  simp only [isW8, beq_iff_eq]

/-- **`RM(2, 5)` has 620 words of weight 8.** -/
theorem rm_w8 : (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm rmMasksF) = 8).card = 620 := by
  rw [count_w8, show (16 : ℕ) = 12 + 4 from rfl, countR_split, show (2 : ℕ) ^ 4 = 16 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [rm_w8_0, rm_w8_1, rm_w8_2, rm_w8_3, rm_w8_4, rm_w8_5, rm_w8_6, rm_w8_7, rm_w8_8, rm_w8_9, rm_w8_10,
    rm_w8_11, rm_w8_12, rm_w8_13, rm_w8_14, rm_w8_15]

/-- **`QR(31)` has 620 words of weight 8.** -/
theorem qr_w8 : (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm qrBasisF) = 8).card = 620 := by
  rw [count_w8, show (16 : ℕ) = 12 + 4 from rfl, countR_split, show (2 : ℕ) ^ 4 = 16 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [qr_w8_0, qr_w8_1, qr_w8_2, qr_w8_3, qr_w8_4, qr_w8_5, qr_w8_6, qr_w8_7, qr_w8_8, qr_w8_9, qr_w8_10,
    qr_w8_11, qr_w8_12, qr_w8_13, qr_w8_14, qr_w8_15]

