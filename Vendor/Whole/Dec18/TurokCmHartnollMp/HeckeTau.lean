import Mathlib

/-!
# The Hecke operator `T_p` on level-one forms, and `τ(p²) = τ(p)² − p¹¹`

For a prime `p` and a level-one form `f` of weight `k ≥ 1`,
`(T_p f)(τ) = p^{k−1} f(pτ) + p⁻¹ ∑_{j<p} f((τ + j)/p)` (`heckeT`).
* `heckeT_add_one`, `heckeT_S`: `T_p f` has period 1 (the shifts are permuted), and `(T_p f)(−1/τ) = τᵏ (T_p f)(τ)`:
  `S` exchanges `f(pτ)` and the shift `j = 0`, and sends the shift `j ≠ 0` to `j' = −j⁻¹ mod p` through
  `γ = [[j, −m], [p, −j']] ∈ SL₂(ℤ)` (`gam_smul`, `gam_denom`).
* `hasSum_heckeT`: `T_p f = ∑ₘ (a(pm) + p^{k−1} a(m/p)) qᵐ` (roots of unity, `sum_roots_pow`). `heckeMF`: `T_p f` is a
  modular form of weight `k`, with those coefficients (`heckeMF_coeff`).
* For `Δ`: `T_p Δ` is a cusp form of weight 12, so a multiple of `Δ` (Mathlib's
  `CuspForm.exists_smul_discriminant_of_weight_eq_twelve`); comparing coefficients gives
  `τ(pn) + p¹¹ τ(n/p) = τ(p) τ(n)` (`hecke_eigen`), and at `n = p`, `τ(p²) = τ(p)² − p¹¹` (`tau_sq`).

On the path: Hecke's relation turns the jitterbug on `E8` (`RH.E8Jitterbug.jitter_eq`, `τ(p²)`) into its `Sym² Δ` form
`τ(p)²`, and removes the hypothesis of `RH.Rank24Ladder.gap24_sigma`, `gap24_leech`.
-/

namespace RH.HeckeTau

open UpperHalfPlane hiding I
open ModularForm Complex
open scoped MatrixGroups Real

variable (p : ℕ) [hp : Fact p.Prime]

theorem p_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem p_ne_zero : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

/-- `pτ` on the upper half plane. -/
noncomputable def up (τ : ℍ) : ℍ :=
  ⟨(p : ℂ) * τ, by rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
                   exact mul_pos (p_pos p) τ.im_pos⟩

/-- `(τ + j)/p` on the upper half plane. -/
noncomputable def down (j : ℤ) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + j) / p, by
    rw [show ((τ : ℂ) + j) / p = ((p : ℝ)⁻¹ : ℝ) * ((τ : ℂ) + j) by push_cast; ring, Complex.im_ofReal_mul]
    simpa using mul_pos (inv_pos.mpr (p_pos p)) τ.im_pos⟩

theorem coe_up (τ : ℍ) : (up p τ : ℂ) = p * τ := rfl

theorem coe_down (j : ℤ) (τ : ℍ) : (down p j τ : ℂ) = ((τ : ℂ) + j) / p := rfl

variable (k : ℕ)

/-- **The Hecke operator** `(T_p f)(τ) = p^{k−1} f(pτ) + p⁻¹ ∑_{j<p} f((τ + j)/p)` in weight `k`. -/
noncomputable def heckeT (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (k - 1) * f (up p τ) + (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (down p j τ)

variable {p k}

/-- Period `1` for `f` gives period `1` for `T_p f`: the shifts are permuted, `j ↦ j + 1`, and `pτ + p ~ pτ`. -/
theorem heckeT_add_one {f : ℍ → ℂ} (hT : ∀ (n : ℤ) (τ : ℍ), f ((n : ℝ) +ᵥ τ) = f τ) (τ : ℍ) :
    heckeT p k f ((1 : ℝ) +ᵥ τ) = heckeT p k f τ := by
  have hup : up p ((1 : ℝ) +ᵥ τ) = ((p : ℤ) : ℝ) +ᵥ up p τ := by
    ext; simp [coe_up, coe_vadd]; ring
  have hdown : ∀ j : ℕ, down p j ((1 : ℝ) +ᵥ τ) = down p ((j + 1 : ℕ) : ℤ) τ := by
    intro j; ext; simp [coe_down, coe_vadd]; ring
  set F : ℕ → ℂ := fun j ↦ f (down p (j : ℤ) τ) with hF
  have hlast : F p = F 0 := by
    have : down p ((p : ℕ) : ℤ) τ = ((1 : ℤ) : ℝ) +ᵥ down p ((0 : ℕ) : ℤ) τ := by
      ext; simp [coe_down, coe_vadd]; field_simp [p_ne_zero p]; ring
    simp only [hF]
    rw [this, hT]
  have key : ∑ j ∈ Finset.range p, F (j + 1) = ∑ j ∈ Finset.range p, F j := by
    have h1 := Finset.sum_range_succ' F p
    have h2 := Finset.sum_range_succ F p
    linear_combination -h1 + h2 + hlast
  unfold heckeT
  rw [hup, hT]
  congr 2
  simp only [hdown]
  exact key

/-! ## The `S` law -/

variable (p) in
/-- `j' = −j⁻¹ mod p`, as a natural number below `p`. -/
noncomputable def jbar (j : ℕ) : ℕ := (-((j : ZMod p)⁻¹)).val

theorem natCast_ne_zero_of_mem {j : ℕ} (hj : j ∈ Finset.Ico 1 p) : (j : ZMod p) ≠ 0 := by
  rw [Finset.mem_Ico] at hj
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hj.2

theorem cast_jbar (j : ℕ) : ((jbar p j : ℕ) : ZMod p) = -((j : ZMod p)⁻¹) := ZMod.natCast_zmod_val _

theorem jbar_mem {j : ℕ} (hj : j ∈ Finset.Ico 1 p) : jbar p j ∈ Finset.Ico 1 p := by
  have h0 := natCast_ne_zero_of_mem hj
  rw [Finset.mem_Ico]
  refine ⟨Nat.one_le_iff_ne_zero.mpr fun h ↦ ?_, ZMod.val_lt _⟩
  rw [jbar, ZMod.val_eq_zero, neg_eq_zero, inv_eq_zero] at h
  exact h0 h

theorem jbar_jbar {j : ℕ} (hj : j ∈ Finset.Ico 1 p) : jbar p (jbar p j) = j := by
  rw [jbar, cast_jbar, inv_neg, inv_inv, neg_neg, ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hj).2]

theorem dvd_jbar {j : ℕ} (hj : j ∈ Finset.Ico 1 p) : p ∣ j * jbar p j + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [cast_jbar, mul_neg, mul_inv_cancel₀ (natCast_ne_zero_of_mem hj), neg_add_cancel]

variable (p) in
/-- `γ = [[j, −m], [p, −j']]`, of determinant `pm − jj' = 1`. -/
def gam (j j' m : ℤ) (h : j * j' + 1 = p * m) : SL(2, ℤ) :=
  ⟨!![j, -m; (p : ℤ), -j'], by simp [Matrix.det_fin_two]; linarith⟩

theorem gam_smul (j j' m : ℤ) (h : j * j' + 1 = p * m) (τ : ℍ) :
    gam p j j' m h • down p j' τ = down p j (ModularGroup.S • τ) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hp0 := p_ne_zero p
  ext
  rw [coe_specialLinearGroup_apply, coe_down, coe_down, modular_S_smul]
  simp only [gam, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Int.cast_neg, Int.cast_natCast, ofReal_intCast, ofReal_neg, ofReal_natCast]
  have h' : (j : ℂ) * j' + 1 = p * m := by exact_mod_cast h
  have hden : (p : ℂ) * ((τ + j') / p) + -(j' : ℂ) = τ := by field_simp; ring
  rw [hden]
  field_simp
  linear_combination h'

theorem gam_denom (j j' m : ℤ) (h : j * j' + 1 = p * m) (τ : ℍ) :
    (((gam p j j' m h) 1 0 : ℤ) : ℂ) * (down p j' τ : ℂ) + (((gam p j j' m h) 1 1 : ℤ) : ℂ) = τ := by
  simp only [gam, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, coe_down, Int.cast_neg, Int.cast_natCast]
  field_simp [p_ne_zero p]
  ring

theorem up_S (τ : ℍ) : up p (ModularGroup.S • τ) = ModularGroup.S • down p 0 τ := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  ext
  rw [coe_up, modular_S_smul, modular_S_smul]
  simp only [coe_down, Int.cast_zero, add_zero]
  field_simp [p_ne_zero p]

theorem down0_S (τ : ℍ) : down p 0 (ModularGroup.S • τ) = ModularGroup.S • up p τ := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  ext
  rw [coe_down, modular_S_smul, modular_S_smul]
  simp only [coe_up, Int.cast_zero, add_zero]
  field_simp [p_ne_zero p]

/-- **The `S` law of `T_p f`**: `(T_p f)(−1/τ) = τᵏ (T_p f)(τ)`. The term `f(pτ)` and the shift `j = 0` are exchanged by
`S`, and the shift `j ≠ 0` goes to the shift `j' = −j⁻¹` through `γ = [[j, −m], [p, −j']]`. -/
theorem heckeT_S (hk : 1 ≤ k) {f : ℍ → ℂ}
    (hS : ∀ (γ : SL(2, ℤ)) (z : ℍ), f (γ • z) = (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ k * f z)
    (τ : ℍ) : heckeT p k f (ModularGroup.S • τ) = (τ : ℂ) ^ k * heckeT p k f τ := by
  have hp0 := p_ne_zero p
  have hA : f (up p (ModularGroup.S • τ)) = ((τ : ℂ) / p) ^ k * f (down p 0 τ) := by
    rw [up_S, hS]
    simp [ModularGroup.S, coe_down]
  have hB0 : f (down p ((0 : ℕ) : ℤ) (ModularGroup.S • τ)) = ((p : ℂ) * τ) ^ k * f (up p τ) := by
    rw [Nat.cast_zero, down0_S, hS]
    simp [ModularGroup.S, coe_up]
  have hBj : ∀ j ∈ Finset.Ico 1 p,
      f (down p (j : ℤ) (ModularGroup.S • τ)) = (τ : ℂ) ^ k * f (down p ((jbar p j : ℕ) : ℤ) τ) := by
    intro j hj
    obtain ⟨m, hm⟩ := dvd_jbar hj
    have h : (j : ℤ) * (jbar p j : ℤ) + 1 = p * (m : ℤ) := by exact_mod_cast hm
    rw [← gam_smul (j : ℤ) (jbar p j : ℤ) m h τ, hS, gam_denom]
  have hsum : ∑ j ∈ Finset.Ico 1 p, f (down p (j : ℤ) (ModularGroup.S • τ)) =
      (τ : ℂ) ^ k * ∑ j ∈ Finset.Ico 1 p, f (down p (j : ℤ) τ) := by
    rw [Finset.sum_congr rfl hBj, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_nbij' (jbar p) (jbar p) (fun j hj ↦ jbar_mem hj) (fun j hj ↦ jbar_mem hj)
      (fun j hj ↦ jbar_jbar hj) (fun j hj ↦ jbar_jbar hj) (fun _ _ ↦ rfl)
  have hsplit : ∀ g : ℕ → ℂ, ∑ j ∈ Finset.range p, g j = g 0 + ∑ j ∈ Finset.Ico 1 p, g j := fun g ↦ by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.out.pos]
  unfold heckeT
  rw [hsplit, hsplit, hA, hB0, hsum]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_zero]
  rw [div_pow, mul_pow]
  have hpk : (p : ℂ) ^ (k' + 1) ≠ 0 := pow_ne_zero _ hp0
  field_simp
  ring

/-! ## `T_p f` for a level-one modular form -/

theorem hT_of {k : ℕ} {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ (k : ℤ)] (f : F) (n : ℤ) (τ : ℍ) :
    f ((n : ℝ) +ᵥ τ) = f τ := by
  refine SlashInvariantForm.vAdd_apply_of_mem_strictPeriods (Γ := 𝒮ℒ) (k := (k : ℤ)) f τ ?_
  rw [show (n : ℝ) = n • (1 : ℝ) by simp]
  exact AddSubgroup.zsmul_mem _ one_mem_strictPeriods_SL n

section Form

variable {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ (k : ℤ)] (f : F)

theorem hS_of (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) = (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ k * f z := by
  have h := SlashInvariantForm.slash_action_eqn (Γ := 𝒮ℒ) (k := (k : ℤ)) f
    (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
  have h2 := (slash_action_eq'_iff (k : ℤ) (⇑f) γ z).mp (congrFun h z)
  rw [h2, zpow_natCast]

theorem heckeT_slash_T : heckeT p k ⇑f ∣[(k : ℤ)] ModularGroup.T = heckeT p k ⇑f := by
  funext τ
  rw [slash_action_eq'_iff, modular_T_smul, heckeT_add_one (hT_of (k := k) f)]
  simp [ModularGroup.T]

theorem heckeT_slash_S (hk : 1 ≤ k) : heckeT p k ⇑f ∣[(k : ℤ)] ModularGroup.S = heckeT p k ⇑f := by
  funext τ
  rw [slash_action_eq'_iff, heckeT_S hk (hS_of f)]
  simp [ModularGroup.S]

theorem heckeT_slash (hk : 1 ≤ k) (γ : SL(2, ℤ)) : heckeT p k ⇑f ∣[(k : ℤ)] γ = heckeT p k ⇑f :=
  SlashInvariantForm.slash_action_generators_SL2Z (heckeT_slash_S f hk) (heckeT_slash_T f) γ

/-- The sum of the `n`-th powers of the `p`-th roots of unity. -/
theorem sum_roots_pow (n : ℕ) :
    ∑ j ∈ Finset.range p, (cexp (2 * π * I / p) ^ n) ^ j = if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  set ζ := cexp (2 * π * I / p)
  split_ifs with h
  · have : ζ ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr h
    simp [this]
  · have hne : ζ ^ n ≠ 1 := fun h1 ↦ h ((hζ.pow_eq_one_iff_dvd n).mp h1)
    have hpow : (ζ ^ n) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

theorem qParam_up (τ : ℍ) : Function.Periodic.qParam 1 (up p τ) = Function.Periodic.qParam 1 τ ^ p := by
  simp only [Function.Periodic.qParam, coe_up, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem qParam_down (j : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 (down p (j : ℤ) τ) = cexp (2 * π * I * τ / p) * cexp (2 * π * I / p) ^ j := by
  simp only [Function.Periodic.qParam, coe_down, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; field_simp [p_ne_zero p]

theorem r_pow (τ : ℍ) : cexp (2 * π * I * τ / p) ^ p = Function.Periodic.qParam 1 τ := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp [p_ne_zero p]

variable (p k) in
/-- The coefficients of `T_p f`: `b(m) = a(pm) + p^{k−1} a(m/p)` (the second term when `p ∣ m`). -/
noncomputable def heckeCoeff (m : ℕ) : ℂ :=
  PowerSeries.coeff (p * m) (qExpansion 1 ⇑f) +
    (p : ℂ) ^ (k - 1) * if p ∣ m then PowerSeries.coeff (m / p) (qExpansion 1 ⇑f) else 0

/-- **The `q`-expansion of `T_p f`**: `T_p f = ∑ₘ (a(pm) + p^{k−1} a(m/p)) qᵐ`. -/
theorem hasSum_heckeT (τ : ℍ) :
    HasSum (fun m ↦ heckeCoeff p k f m • Function.Periodic.qParam 1 τ ^ m) (heckeT p k ⇑f τ) := by
  set q := Function.Periodic.qParam 1 τ
  set a := fun n ↦ PowerSeries.coeff n (qExpansion 1 ⇑f)
  have hpinj : Function.Injective (fun n : ℕ ↦ p * n) := fun x y h ↦ Nat.eq_of_mul_eq_mul_left hp.out.pos h
  -- the term `f(pτ)`
  have hA : HasSum (fun m ↦ if p ∣ m then a (m / p) * q ^ m else 0) (f (up p τ)) := by
    have h0 := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL (up p τ)
    rw [qParam_up] at h0
    rw [← hpinj.hasSum_iff (fun m hm ↦ by
      rw [if_neg]; rintro ⟨c, rfl⟩; exact hm ⟨c, rfl⟩)]
    refine h0.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp.out.pos, ← pow_mul]
    rfl
  -- the shifts `f((τ + j)/p)`
  have hB : HasSum (fun m ↦ (p : ℂ) * a (p * m) * q ^ m) (∑ j ∈ Finset.range p, f (down p (j : ℤ) τ)) := by
    have h0 := hasSum_sum (s := Finset.range p) fun j _ ↦
      ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL (down p (j : ℤ) τ)
    have hterm : ∀ n, ∑ j ∈ Finset.range p, a n * Function.Periodic.qParam 1 (down p (j : ℤ) τ) ^ n =
        a n * cexp (2 * π * I * τ / p) ^ n * (if p ∣ n then (p : ℂ) else 0) := by
      intro n
      rw [← sum_roots_pow n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [qParam_down, mul_pow, ← pow_mul, ← pow_mul, mul_comm j n]
      ring
    have h1 := h0.congr_fun fun n ↦ (hterm n).symm
    rw [← hpinj.hasSum_iff (fun m hm ↦ by
      rw [if_neg (fun hd ↦ hm (by obtain ⟨c, rfl⟩ := hd; exact ⟨c, rfl⟩)), mul_zero])] at h1
    refine h1.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, dvd_mul_right, if_true, pow_mul, r_pow]
    ring
  have h := (hA.mul_left ((p : ℂ) ^ (k - 1))).add (hB.mul_left ((p : ℂ)⁻¹))
  refine h.congr_fun fun m ↦ ?_
  simp only [heckeCoeff, smul_eq_mul, a]
  have hp0 := p_ne_zero p
  split_ifs <;> field_simp <;> ring

/-- **`T_p f` is a modular form of weight `k` for `SL₂(ℤ)`.** -/
noncomputable def heckeMF (hk : 1 ≤ k) : ModularForm 𝒮ℒ (k : ℤ) where
  toFun := heckeT p k ⇑f
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact heckeT_slash f hk A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hF := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)
    have hp0 := p_ne_zero p
    have hmap1 : Set.MapsTo (fun z : ℂ ↦ (p : ℂ) * z) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z hz ↦ by
      show 0 < ((p : ℂ) * z).im
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
      exact mul_pos (p_pos p) hz
    have hmap2 : ∀ j : ℕ, Set.MapsTo (fun z : ℂ ↦ (z + j) / p) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
      fun j z hz ↦ by
        show 0 < ((z + j) / p).im
        rw [show (z + j) / p = ((p : ℝ)⁻¹ : ℝ) * (z + j) by push_cast; ring, Complex.im_ofReal_mul]
        simpa using mul_pos (inv_pos.mpr (p_pos p)) hz
    have hd : DifferentiableOn ℂ (fun z ↦ (p : ℂ) ^ (k - 1) * (⇑f ∘ ofComplex) ((p : ℂ) * z) +
        (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, (⇑f ∘ ofComplex) ((z + j) / p)) {z : ℂ | 0 < z.im} := by
      refine ((hF.comp (by fun_prop) hmap1).const_mul _).add
        ((DifferentiableOn.fun_sum fun j _ ↦ hF.comp (by fun_prop) (hmap2 j)).const_mul _)
    refine hd.congr fun z hz ↦ ?_
    have hz' : 0 < z.im := hz
    have h1 : (ofComplex ((p : ℂ) * z) : ℍ) = up p ⟨z, hz'⟩ := by
      ext; rw [ofComplex_apply_of_im_pos (hmap1 hz)]; rfl
    have h2 : ∀ j : ℕ, (ofComplex ((z + j) / p) : ℍ) = down p (j : ℤ) ⟨z, hz'⟩ := fun j ↦ by
      ext; rw [ofComplex_apply_of_im_pos (hmap2 j hz)]; simp [coe_down]
    simp only [Function.comp_apply, h1, h2, ofComplex_apply_of_im_pos hz']
    rfl
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [heckeT_slash f hk γ]
    exact UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos fun τ ↦ hasSum_heckeT f τ

theorem heckeMF_coeff (hk : 1 ≤ k) (m : ℕ) :
    PowerSeries.coeff m (qExpansion 1 ⇑(heckeMF (p := p) f hk)) = heckeCoeff p k f m :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := heckeMF (p := p) f hk)
    (fun τ ↦ hasSum_heckeT f τ) m).symm

end Form

/-! ## `Δ` is a `T_p`-eigenform: `τ(p²) = τ(p)² − p¹¹` -/

/-- `τ(n)`, the `q`-expansion coefficients of `Δ`. -/
noncomputable def tau (n : ℕ) : ℂ := PowerSeries.coeff n (qExpansion 1 ModularForm.discriminant)

variable (p) in
/-- **`T_p Δ = τ(p) Δ`, coefficientwise**: `τ(pn) + p¹¹ τ(n/p) = τ(p) τ(n)` (the second term when `p ∣ n`). -/
theorem hecke_eigen (n : ℕ) :
    tau (p * n) + (p : ℂ) ^ 11 * (if p ∣ n then tau (n / p) else 0) = tau p * tau n := by
  set D : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ) := CuspForm.discriminant
  have hcoe : ⇑D = ModularForm.discriminant := CuspForm.coe_discriminant
  set g := heckeMF (p := p) (k := 12) D (by norm_num)
  have hgc : ∀ m, PowerSeries.coeff m (qExpansion 1 ⇑g) =
      tau (p * m) + (p : ℂ) ^ 11 * (if p ∣ m then tau (m / p) else 0) := fun m ↦ by
    rw [heckeMF_coeff, heckeCoeff, hcoe]; rfl
  have h0 : PowerSeries.coeff 0 (qExpansion 1 ⇑g) = 0 := by
    rw [hgc, mul_zero]
    have hz : tau 0 = 0 := by
      have := CuspFormClass.qExpansion_coeff_zero D one_pos one_mem_strictPeriods_SL
      rwa [hcoe] at this
    simp [hz]
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (ModularForm.toCuspForm g h0)
  have hfun : ⇑g = c • ModularForm.discriminant := by
    have := congrArg (fun F : CuspForm 𝒮ℒ 12 ↦ (F : UpperHalfPlane → ℂ)) hc
    have hcoe' : ⇑(ModularForm.toCuspForm g h0) = ⇑g := rfl
    simpa [hcoe'] using this.symm
  have hsmul : qExpansion 1 (c • ModularForm.discriminant) = c • qExpansion 1 ModularForm.discriminant := by
    simpa using ModularForm.qExpansion_smul (Γ := 𝒮ℒ) (k := 12) one_pos one_mem_strictPeriods_SL c
      CuspForm.discriminant
  have hcoef : ∀ m, tau (p * m) + (p : ℂ) ^ 11 * (if p ∣ m then tau (m / p) else 0) = c * tau m := fun m ↦ by
    rw [← hgc, hfun, hsmul, map_smul, smul_eq_mul]; rfl
  have hc1 : c = tau p := by
    have h1 := hcoef 1
    rw [if_neg (Nat.Prime.not_dvd_one hp.out), mul_zero, add_zero, mul_one,
      show tau 1 = 1 from ModularForm.discriminant_qExpansion_coeff_one, mul_one] at h1
    exact h1.symm
  rw [hcoef, hc1]

/-- **Hecke's relation `τ(p²) = τ(p)² − p¹¹`** for every prime `p`. -/
theorem tau_sq : tau (p ^ 2) = tau p ^ 2 - (p : ℂ) ^ 11 := by
  have h := hecke_eigen p p
  rw [if_pos (dvd_refl p), Nat.div_self hp.out.pos, ← sq,
    show tau 1 = 1 from ModularForm.discriminant_qExpansion_coeff_one, mul_one] at h
  linear_combination h

end RH.HeckeTau
