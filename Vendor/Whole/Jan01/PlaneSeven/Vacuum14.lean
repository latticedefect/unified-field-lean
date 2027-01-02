import Vendor.Whole.Jan01.PlaneSeven.Cell349

/-!
# Cell 14 of the network at 167: the `√−2` cell, its Frobenius `π`, and the pass

Tom, 2027-01-02: "Build it at 167".

At 167 the curve with `√−2`, `j = 8000`, is supersingular too (`167 ≡ 7 mod 8`), as at the lepton levels 197, 263, 349. Its cell is the network's **cell 14**: the tree
has `jss 14 = 151 = 8000` and the loops of cell 14 of discriminant `−8` (`RH.SupersingularJ.jss`, `loops_everywhere`); `Cell14.is_cell_fourteen` matches the lattice below
with `Gz 14`. Its algebra is `(−2, −167)`, the same quaternion algebra as cell 12's `(−7, −167)` in other generators.

**Proved here**, no hypothesis; `Electron263.lean` with the numbers of 167 (`167 ≡ 7 mod 8`, the same shape).
* `ramifiedc14`: `(−2, −167)` is ramified exactly at 167; **`Oc14`**: basis `1, i, (1 + j)/2, (i + k)/4`, an order and **maximal** (`maximalc14`;
  `1336 n = 334 t₀² + 167 t₁² + 2V² + W²`).
* `frobc14 = j = (−1, 0, 2, 0)`, `π² = −167`; `sqrtc14 = i`; `πi = −iπ` (`relationsc14`).
* **The residue field** `𝔽₁₆₇[s]/(s² + 2) = 𝔽_{167²}`: `rhoc14` a map of rings with kernel `πO`, `s¹⁶⁷ = −s`; conjugation by `π` is `z ↦ z¹⁶⁷` (`residue_frobeniusc14`).
* **The half-turn**: `π/√167` is exactly `crossM` (`frobeniusc14_is_crossM`), and it makes the electron's pass (`the_pass_at_c14`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open Polynomial QuaternionAlgebra Matrix
open scoped Quaternion

/-! ## The algebra `(−2, −167)` -/

theorem not_square_neg_twoc14 : ∀ r : ZMod 167, r ^ 2 ≠ -2 := by decide +kernel

theorem aniso_c14 (s t : ZMod 167) (h : s ^ 2 + 2 * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    by_contra ht
    refine not_square_neg_twoc14 (s / t) ?_
    field_simp
    linear_combination h
  subst ht
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by simpa using h), rfl⟩

/-- **The algebra `(−2, −167)` is ramified exactly at 167 and infinity.** -/
theorem ramifiedc14 : IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-167) 167 := by
  have h := RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff (-2) (-167) 167 (by norm_num) (by norm_num) (by norm_num) ?_
  · exact_mod_cast h
  intro P hP
  constructor
  · intro h
    by_contra h197
    by_cases h2 : P = 2
    · subst h2
      obtain ⟨z, hz⟩ := RH.CdData.exists_sq_two (-2 * 0 ^ 2 + -167 * 1 ^ 2 - -2 * -167 * 0 ^ 2) (by norm_num)
      exact RH.CdData.not_aniso_of_int_sq (-2) (-167) 0 1 0 z hz (by norm_num) h
    exact RH.CdData.not_aniso_odd h2 (-2) (-167) (RH.CdData.not_dvd_neg_of_ne 2 (by norm_num) h2)
      (RH.CdData.not_dvd_neg_of_ne 167 (by norm_num) h197) h
  · rintro rfl
    have := RH.CdData.aniso_of_nonresidue (p := 167) 2 (fun s t h => aniso_c14 s t (by push_cast at h; exact h))
    push_cast at this ⊢
    exact this

/-- The lattice of the `√−2` cell at 167: `x₀ + x₁ i + x₂ (1 + j)/2 + x₃ (i + k)/4`. -/
def embc14 (x : Fin 4 → ℤ) : ℍ[ℚ, -2, -167] :=
  ⟨x 0 + x 2 / 2, x 1 + x 3 / 4, x 2 / 2, x 3 / 4⟩

/-- The product in its coordinates. -/
def prodc14 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 2 * x 1 * y 1 - 42 * x 2 * y 2 - x 3 * y 1 - 21 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 1 + 21 * x 2 * y 3 - 21 * x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 2 + x 3 * y 1,
    x 0 * y 3 + 2 * x 1 * y 2 - 2 * x 2 * y 1 + x 3 * y 0 + x 3 * y 2]

theorem embc14_mul (x y : Fin 4 → ℤ) : embc14 x * embc14 y = embc14 (prodc14 x y) := by
  ext <;> simp [embc14, prodc14] <;> ring

theorem embc14_add (x y : Fin 4 → ℤ) : embc14 (x + y) = embc14 x + embc14 y := by
  ext <;> simp [embc14] <;> ring

theorem embc14_zsmul (n : ℤ) (x : Fin 4 → ℤ) : embc14 (n • x) = n • embc14 x := by
  ext <;> simp [embc14] <;> ring

theorem embc14_one : embc14 ![1, 0, 0, 0] = 1 := by
  ext <;> simp [embc14]

theorem embc14_injective : Function.Injective embc14 := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [embc14] at h0 h1 h2 h3
  have e3 : (x 3 : ℚ) = y 3 := by linarith
  have e2 : (x 2 : ℚ) = y 2 := by linarith
  have e1 : (x 1 : ℚ) = y 1 := by linarith
  have e0 : (x 0 : ℚ) = y 0 := by linarith
  funext i
  fin_cases i
  · exact_mod_cast e0
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast e3

/-- The lattice as a linear map. -/
def embLc14 : (Fin 4 → ℤ) →ₗ[ℤ] ℍ[ℚ, -2, -167] where
  toFun := embc14
  map_add' := embc14_add
  map_smul' := embc14_zsmul

/-- **The ring of the `√−2` cell at 167.** -/
def Oc14 : Submodule ℤ ℍ[ℚ, -2, -167] := LinearMap.range embLc14

theorem mem_Oc14 {q : ℍ[ℚ, -2, -167]} : q ∈ Oc14 ↔ ∃ x, embc14 x = q := LinearMap.mem_range

theorem isOrder_Oc14 : IsOrder Oc14 where
  one_mem := mem_Oc14.2 ⟨_, embc14_one⟩
  mul_mem := by
    rintro a b ha hb
    obtain ⟨x, rfl⟩ := mem_Oc14.1 ha
    obtain ⟨y, rfl⟩ := mem_Oc14.1 hb
    exact mem_Oc14.2 ⟨_, (embc14_mul x y).symm⟩
  spanTop := by
    refine top_unique fun q _ => ?_
    have h : ∀ x, embc14 x ∈ Submodule.span ℚ (Oc14 : Set ℍ[ℚ, -2, -167]) := fun x => Submodule.subset_span (mem_Oc14.2 ⟨x, rfl⟩)
    have e : q = (q.re - q.imJ) • embc14 ![1, 0, 0, 0] + (q.imI - q.imK) • embc14 ![0, 1, 0, 0] +
        (2 * q.imJ) • embc14 ![0, 0, 1, 0] + (4 * q.imK) • embc14 ![0, 0, 0, 1] := by
      ext <;> simp [embc14] <;> ring
    rw [e]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (h _)) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))
  fg := by
    rw [Oc14, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top

theorem dvd_of_normc14 {v w : ℤ} (h : (167 : ℤ) ∣ 2 * v ^ 2 + w ^ 2) : (167 : ℤ) ∣ v ∧ (167 : ℤ) ∣ w := by
  have hz : ((w : ZMod 167)) ^ 2 + 2 * ((v : ZMod 167)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).2 h
    push_cast at this
    linear_combination this
  obtain ⟨h1, h2⟩ := aniso_c14 _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).1 h2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).1 h1⟩

/-- **The arithmetic of maximality at 167.** -/
theorem coordsc14 {a b c d : ℚ} {t0 t1 t2 t3 n : ℤ} (h0 : 2 * a = t0) (h1 : -4 * b = t1) (h2 : a - 167 * c = t2)
    (h3 : -b - 167 * d = t3) (hn : a ^ 2 + 2 * b ^ 2 + 167 * c ^ 2 + 334 * d ^ 2 = n) :
    ∃ z0 z1 z2 z3 : ℤ, a = z0 + z2 / 2 ∧ b = z1 + z3 / 4 ∧ c = z2 / 2 ∧ d = z3 / 4 := by
  have ea : a = t0 / 2 := by linarith
  have eb : b = -t1 / 4 := by linarith
  have ec : c = ((t0 - 2 * t2 : ℤ) : ℚ) / 334 := by push_cast; linarith
  have ed : d = ((t1 - 4 * t3 : ℤ) : ℚ) / 668 := by push_cast; linarith
  have hE : 334 * t0 ^ 2 + 167 * t1 ^ 2 + 2 * (t0 - 2 * t2) ^ 2 + (t1 - 4 * t3) ^ 2 = 1336 * n := by
    have : ((334 * t0 ^ 2 + 167 * t1 ^ 2 + 2 * (t0 - 2 * t2) ^ 2 + (t1 - 4 * t3) ^ 2 : ℤ) : ℚ) = ((1336 * n : ℤ) : ℚ) := by
      rw [ea, eb, ec, ed] at hn
      push_cast at hn ⊢
      linear_combination 1336 * hn
    exact_mod_cast this
  obtain ⟨⟨V, hV⟩, ⟨W, hW⟩⟩ := dvd_of_normc14 (v := t0 - 2 * t2) (w := t1 - 4 * t3)
    ⟨8 * n - 2 * t0 ^ 2 - t1 ^ 2, by linarith⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℤ, t0 - V = 2 * z0 := ⟨(t0 - V) / 2, by omega⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : ℤ, -t1 - W = 4 * z1 := ⟨(-t1 - W) / 4, by omega⟩
  have q0 : (t0 : ℚ) - V = 2 * z0 := by exact_mod_cast hz0
  have q1 : -(t1 : ℚ) - W = 4 * z1 := by exact_mod_cast hz1
  rw [hV] at ec
  rw [hW] at ed
  push_cast at ec ed
  refine ⟨z0, z1, V, W, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The `√−2` cell at 167 is a maximal order.** -/
theorem maximalc14 : IsMaximalOrder Oc14 := by
  refine ⟨isOrder_Oc14, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hint : ∀ y ∈ Λ, (∃ m : ℤ, 2 * y.re = m) ∧ ∃ m : ℤ, nrd y = m := fun y hy =>
    RH.CdBalance.trd_nrd_int_gen y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  have hm : ∀ z, x * embc14 z ∈ Λ := fun z => hΛ.mul_mem hx (hle (mem_Oc14.2 ⟨z, rfl⟩))
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hm ![0, 1, 0, 0])
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hm ![0, 0, 1, 0])
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hm ![0, 0, 0, 1])
  simp [embc14] at ht1 ht2 ht3
  simp only [nrd] at hn
  obtain ⟨z0, z1, z2, z3, h0, h1, h2, h3⟩ := coordsc14 (a := x.re) (b := x.imI) (c := x.imJ) (d := x.imK) ht0
    (t1 := t1) (by rw [← ht1]; ring) (t2 := t2) (by rw [← ht2]; ring) (t3 := t3) (by rw [← ht3]; ring) (n := n) (by rw [← hn]; ring)
  refine mem_Oc14.2 ⟨![z0, z1, z2, z3], ?_⟩
  ext
  · rw [h0]; simp [embc14]
  · rw [h1]; simp [embc14]
  · rw [h2]; simp [embc14]
  · rw [h3]; simp [embc14]

/-! ## The loop `√−2` and the Frobenius `π` -/

/-- The Frobenius at 167, `π = j`. -/
def frobc14 : Fin 4 → ℤ := ![-1, 0, 2, 0]

/-- The loop, `√−2 = i`. -/
def sqrtc14 : Fin 4 → ℤ := ![0, 1, 0, 0]

/-- **The relations**: `π² = −167`, trace 0; `i² = −2`; `πi = −iπ`. -/
theorem relationsc14 : embc14 frobc14 * embc14 frobc14 = -167 ∧ (embc14 frobc14).re = 0 ∧ embc14 sqrtc14 * embc14 sqrtc14 = -2 ∧
    embc14 frobc14 * embc14 sqrtc14 = -(embc14 sqrtc14 * embc14 frobc14) ∧ embc14 frobc14 = ⟨0, 0, 1, 0⟩ ∧ embc14 sqrtc14 = ⟨0, 1, 0, 0⟩ := by
  refine ⟨?_, by simp [embc14, frobc14], ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [embc14, frobc14, sqrtc14] <;> norm_num

/-! ## The residue field `𝔽_{167²}` -/

/-- `𝔽_{167²} = 𝔽₁₆₇[X]/(X² + 2)`. -/
abbrev Fc14 : Type := AdjoinRoot (X ^ 2 + 2 : (ZMod 167)[X])

/-- The root `s = √−2`. -/
def ssc14 : Fc14 := AdjoinRoot.root _

theorem ssc14_sq : ssc14 ^ 2 + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 2 : (ZMod 167)[X])
  simpa [ssc14] using h

theorem charc14 : (167 : Fc14) = 0 := by
  have : ((167 : ℕ) : Fc14) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 167) Fc14), ZMod.natCast_self, map_zero]
  exact_mod_cast this

theorem fc14_degree : (X ^ 2 + 2 : (ZMod 167)[X]).degree = 2 := by compute_degree!

instance fc14_nontrivial : Nontrivial Fc14 := AdjoinRoot.nontrivial _ (by rw [fc14_degree]; decide)

instance fc14_char : CharP Fc14 167 := charP_of_injective_algebraMap (algebraMap (ZMod 167) Fc14).injective 167

/-- **`s¹⁶⁷ = −s`**: `(−2)¹³¹ = −1` modulo 167, as `−2` is not a square. -/
theorem ss_pow_c14 : ssc14 ^ 167 = -ssc14 := by
  have h98 : ((-2 : ZMod 167)) ^ 83 = -1 := by decide +kernel
  have h : (-2 : Fc14) ^ 83 = -1 := by
    have := congrArg (algebraMap (ZMod 167) Fc14) h98
    simpa [map_pow, map_neg, map_ofNat] using this
  have e : ssc14 ^ 2 = -2 := by linear_combination ssc14_sq
  rw [show ssc14 ^ 167 = ssc14 * (ssc14 ^ 2) ^ 83 by ring, e, h]
  ring

theorem intCast_powc14 (n : ℤ) : (n : Fc14) ^ 167 = n := by
  rw [← map_intCast (algebraMap (ZMod 167) Fc14), ← map_pow, ZMod.pow_card]

theorem frob_Fc14 (c d : ℤ) : ((c : Fc14) + (d : Fc14) * ssc14) ^ 167 = (c : Fc14) + (d : Fc14) * ssc14 ^ 167 := by
  rw [add_pow_char, mul_pow, intCast_powc14, intCast_powc14]

theorem Fc14_eq_zero {c d : ℤ} (h : (c : Fc14) + (d : Fc14) * ssc14 = 0) : (167 : ℤ) ∣ c ∧ (167 : ℤ) ∣ d := by
  have e : (c : Fc14) + (d : Fc14) * ssc14 = AdjoinRoot.mk _ (C (c : ZMod 167) + C (d : ZMod 167) * X) := by
    simp [ssc14, AdjoinRoot.mk_X, map_intCast]
  rw [e, AdjoinRoot.mk_eq_zero] at h
  have hdeg : (C (c : ZMod 167) + C (d : ZMod 167) * X).degree < (X ^ 2 + 2 : (ZMod 167)[X]).degree := by
    rw [fc14_degree]
    exact lt_of_le_of_lt (by compute_degree) (by decide)
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hdeg
  have h1 : (C (c : ZMod 167) + C (d : ZMod 167) * X).coeff 0 = (0 : (ZMod 167)[X]).coeff 0 := by rw [h0]
  have h2 : (C (c : ZMod 167) + C (d : ZMod 167) * X).coeff 1 = (0 : (ZMod 167)[X]).coeff 1 := by rw [h0]
  rw [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero, coeff_zero] at h1
  rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, if_neg one_ne_zero, zero_add, coeff_zero] at h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).1 h1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).1 h2⟩

/-- `c = x₀ + 84x₂` (`84 = 2⁻¹`). -/
def cCc14 (x : Fin 4 → ℤ) : ℤ := x 0 + 84 * x 2

/-- `d = x₁ + 42x₃` (`42 = 4⁻¹`). -/
def cDc14 (x : Fin 4 → ℤ) : ℤ := x 1 + 42 * x 3

/-- **The residue map** `O → 𝔽_{167²}`. -/
def rhoc14 (x : Fin 4 → ℤ) : Fc14 := (cCc14 x : Fc14) + (cDc14 x : Fc14) * ssc14

theorem rhoc14_mul (x y : Fin 4 → ℤ) : rhoc14 (prodc14 x y) = rhoc14 x * rhoc14 y := by
  simp [rhoc14, cCc14, cDc14, prodc14]
  linear_combination (-(((x 1 : Fc14) + 42 * (x 3 : Fc14)) * ((y 1 : Fc14) + 42 * (y 3 : Fc14)))) * ssc14_sq +
    ((-42*(x 2 : Fc14)*(y 2 : Fc14) + (x 3 : Fc14)*(y 1 : Fc14) + 21*(x 3 : Fc14)*(y 3 : Fc14)) +
      (-(x 2 : Fc14)*(y 1 : Fc14) - 21*(x 2 : Fc14)*(y 3 : Fc14) - 21*(x 3 : Fc14)*(y 2 : Fc14)) * ssc14) * charc14

theorem rhoc14_one : rhoc14 ![1, 0, 0, 0] = 1 := by simp [rhoc14, cCc14, cDc14]

theorem rhoc14_sqrt : rhoc14 sqrtc14 = ssc14 := by simp [rhoc14, cCc14, cDc14, sqrtc14]

theorem rhoc14_frob : rhoc14 frobc14 = 0 := by
  simp [rhoc14, cCc14, cDc14, frobc14]
  linear_combination charc14

/-- **The kernel of the residue map is `πO`.** -/
theorem rhoc14_eq_zero (x : Fin 4 → ℤ) : rhoc14 x = 0 ↔ ∃ y, embc14 x = embc14 frobc14 * embc14 y := by
  constructor
  · intro h
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := Fc14_eq_zero h
    simp only [cCc14, cDc14] at hc hd
    refine ⟨![c, -d, -2 * c + x 2, 4 * d - x 3], ?_⟩
    rw [embc14_mul]
    congr 1
    funext k
    fin_cases k <;> simp [prodc14, frobc14] <;> omega
  · rintro ⟨y, hy⟩
    rw [embc14_mul] at hy
    rw [embc14_injective hy, rhoc14_mul, rhoc14_frob, zero_mul]

/-! ## Conjugation by `π` -/

/-- `x^σ = π x π⁻¹`. -/
def conjc14 (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![x 0, -x 1, x 2, -x 3]

theorem pi_conjc14 (x : Fin 4 → ℤ) : embc14 frobc14 * embc14 x = embc14 (conjc14 x) * embc14 frobc14 := by
  ext <;> simp [embc14, frobc14, conjc14] <;> ring

/-- **Conjugation by `π` is the Frobenius of `𝔽_{167²}`.** -/
theorem residue_frobeniusc14 (x : Fin 4 → ℤ) : rhoc14 (conjc14 x) = rhoc14 x ^ 167 := by
  simp only [rhoc14]
  rw [frob_Fc14, ss_pow_c14]
  simp [cCc14, cDc14, conjc14]
  linear_combination (0 : Fc14) * charc14

/-! ## The half-turn -/

theorem s2_posc14 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem sc14_pos : 0 < √(167 : ℝ) := Real.sqrt_pos.2 (by norm_num)

/-- The normalised Frobenius at 167, `π/√167`. -/
def frobMatc14 : Matrix (Fin 2) (Fin 2) ℂ := ((1 / √(167 : ℝ) : ℝ) : ℂ) • qmat (embc14 frobc14)

/-- **`π/√167` is the tree's half-turn `crossM`.** -/
theorem frobeniusc14_is_crossM : frobMatc14 = RH.HalfTurns.crossM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [frobMatc14, qmat, YMCentre.StrongCoupling.quatMat, embc14, frobc14, RH.HalfTurns.crossM]
  all_goals (try field_simp)
  all_goals norm_num

/-- **`√−2/√2` is `sheetM`.** -/
theorem sqrtc14_is_sheetM : ((1 / √(2 : ℝ) : ℝ) : ℂ) • qmat (embc14 sqrtc14) = RH.HalfTurns.sheetM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qmat, YMCentre.StrongCoupling.quatMat, embc14, sqrtc14, RH.HalfTurns.sheetM]
  all_goals (try field_simp)
  all_goals norm_num

/-- The loop's two characters `±√−2`. -/
def lpc14 : ℂ := qmat (embc14 sqrtc14) 0 0

def lmc14 : ℂ := qmat (embc14 sqrtc14) 1 1

theorem lpc14_ne_lmc14 : lpc14 ≠ lmc14 := by
  intro h
  have := congrArg Complex.im h
  simp [lpc14, lmc14, qmat, YMCentre.StrongCoupling.quatMat, embc14, sqrtc14] at this
  linarith [s2_posc14]

theorem sqrtc14_diag : qmat (embc14 sqrtc14) = diagonal ![lpc14, lmc14] ∧ qmat (-embc14 sqrtc14) = diagonal ![lmc14, lpc14] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [lpc14, lmc14, qmat, YMCentre.StrongCoupling.quatMat, embc14, sqrtc14]

/-- **`π/√167` exchanges the loop's two characters**, with determinant 1. -/
theorem frobeniusc14_exchanges : frobMatc14 * diagonal ![lpc14, lmc14] = diagonal ![lmc14, lpc14] * frobMatc14 ∧ frobMatc14.det = 1 := by
  refine ⟨?_, by rw [frobeniusc14_is_crossM, Matrix.det_fin_two]; simp [RH.HalfTurns.crossM]⟩
  have h := congrArg qmat relationsc14.2.2.2.1
  rw [neg_mul_eq_neg_mul, qmat_mul (by norm_num) (by norm_num), qmat_mul (by norm_num) (by norm_num), sqrtc14_diag.1, sqrtc14_diag.2] at h
  rw [frobMatc14, smul_mul_assoc, h, mul_smul_comm]

theorem frobeniusc14_half_turn : frobMatc14 ^ 2 = -1 ∧ frobMatc14 ^ 4 = 1 ∧
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ frobMatc14 * P = P * RH.PenroseSky.boost (Complex.I * Real.pi) :=
  ⟨(RH.LightVortex.four_passes lpc14_ne_lmc14 frobeniusc14_exchanges.1 frobeniusc14_exchanges.2).1,
    (RH.LightVortex.four_passes lpc14_ne_lmc14 frobeniusc14_exchanges.1 frobeniusc14_exchanges.2).2,
    RH.LightVortex.exchange_is_half_turn lpc14_ne_lmc14 frobeniusc14_exchanges.1 frobeniusc14_exchanges.2⟩

/-- **The Frobenius at 167 makes the electron's pass.** -/
theorem frobeniusc14_makes_the_pass {z : ℂ} (hz : z ^ 143 = 1) : RH.LightVortex.MakesPass frobMatc14 z := by
  rw [frobeniusc14_is_crossM]
  exact (RH.LightVortex.pass_exchanges hz).2.1

/-- **The pass at the muon's level.** -/
theorem the_pass_at_c14 :
    IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-167) 167 ∧ IsMaximalOrder Oc14 ∧
    (embc14 frobc14 * embc14 frobc14 = -167 ∧ embc14 sqrtc14 * embc14 sqrtc14 = -2 ∧ embc14 frobc14 * embc14 sqrtc14 = -(embc14 sqrtc14 * embc14 frobc14)) ∧
    (∀ x y, rhoc14 (prodc14 x y) = rhoc14 x * rhoc14 y) ∧ rhoc14 sqrtc14 = ssc14 ∧ (∀ x, rhoc14 x = 0 ↔ ∃ y, embc14 x = embc14 frobc14 * embc14 y) ∧
    (∀ x, embc14 frobc14 * embc14 x = embc14 (conjc14 x) * embc14 frobc14 ∧ rhoc14 (conjc14 x) = rhoc14 x ^ 167) ∧ ssc14 ^ 167 = -ssc14 ∧
    frobMatc14 = RH.HalfTurns.crossM ∧ ((1 / √(2 : ℝ) : ℝ) : ℂ) • qmat (embc14 sqrtc14) = RH.HalfTurns.sheetM ∧
    (frobMatc14 * diagonal ![lpc14, lmc14] = diagonal ![lmc14, lpc14] * frobMatc14 ∧ lpc14 ≠ lmc14) ∧ frobMatc14 ^ 2 = -1 ∧
    RH.LightVortex.MakesPass frobMatc14 (RH.LightVortex.roundTurn 428) := by
  have h428 : RH.LightVortex.roundTurn 428 ^ 143 = 1 := (RH.LightVortex.roundTurn_pow _ _).2 (by norm_num)
  exact ⟨ramifiedc14, maximalc14, ⟨relationsc14.1, relationsc14.2.2.1, relationsc14.2.2.2.1⟩, rhoc14_mul, rhoc14_sqrt, rhoc14_eq_zero,
    fun x => ⟨pi_conjc14 x, residue_frobeniusc14 x⟩, ss_pow_c14, frobeniusc14_is_crossM, sqrtc14_is_sheetM,
    ⟨frobeniusc14_exchanges.1, lpc14_ne_lmc14⟩, frobeniusc14_half_turn.1, frobeniusc14_makes_the_pass h428⟩

end RH.PlaneSeven
