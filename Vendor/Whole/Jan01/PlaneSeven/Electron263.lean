import Vendor.Whole.Jan01.PlaneSeven.Electron197

/-!
# The muon's level 263: the `√−2` cell, its Frobenius `π`, and the pass

Tom, 2027-01-01: "prove it at 263 for the muon".

263 is the muon's level of the tower 167, 197, 263, 349. There, as at 197, the `−7` curve is ordinary (`−7 ≡ 16²`), and the curve with `√−2`, `j = 8000`, is
supersingular (`263 ≡ 7 mod 8`). Its cell is the algebra `(−2, −263)`: `i² = −2`, the loop `√−2`, and `j² = −263`, the Frobenius. `Electron197.lean` is the same at 197.

**Proved here**, no hypothesis.
* `ramified263`: `(−2, −263)` is definite and ramified exactly at 263. **`O263`**: the lattice with basis `1, i, (1 + j)/2, (i + k)/4`, `k = ij` (for `p ≡ 7 mod 8`; at 197,
  `p ≡ 5`, the basis is another), closed under products, an order and a **maximal** one (`maximal263`; `2104 n = 526 t₀² + 263 t₁² + 2V² + W²`, `−2` not a square mod 263).
* `frob263 = j = (−1, 0, 2, 0)`, `π² = −263`, trace 0; `sqrt263 = i`; `πi = −iπ` (`relations263`).
* **The residue field** `O/πO = 𝔽_{263²} = 𝔽₂₆₃[s]/(s² + 2)`: `rho263` a map of rings, `√−2 ↦ s`, kernel `πO` (`rho263_eq_zero`); `s²⁶³ = −s`; conjugation by `π`, here
  `x ↦ (x₀, −x₁, x₂, −x₃)`, is `z ↦ z²⁶³` on it (`residue_frobenius263`).
* **The half-turn**: `π/√263` is exactly `crossM` (`frobenius263_is_crossM`), `√−2/√2 = sheetM`, it exchanges `±√−2`, and **it makes the electron's pass**
  (`frobenius263_makes_the_pass`); `the_pass_at_263` gathers them.

**Next.** `Frobenius263.lean`: on `y² = x³ + 4x² + 2x` in characteristic 263 the Frobenius anticommutes with `√−2` and squares to `−263`; `Cell263.lean`: the endomorphism ring of that
curve is `O263`, and its Frobenius is `±π`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open Polynomial QuaternionAlgebra Matrix
open scoped Quaternion

instance fact263 : Fact (Nat.Prime 263) := ⟨by norm_num⟩

/-! ## The algebra `(−2, −263)` -/

theorem not_square_neg_two263 : ∀ r : ZMod 263, r ^ 2 ≠ -2 := by decide +kernel

theorem aniso_263 (s t : ZMod 263) (h : s ^ 2 + 2 * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    by_contra ht
    refine not_square_neg_two263 (s / t) ?_
    field_simp
    linear_combination h
  subst ht
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by simpa using h), rfl⟩

/-- **The algebra `(−2, −263)` is ramified exactly at 263 and infinity.** -/
theorem ramified263 : IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-263) 263 := by
  have h := RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff (-2) (-263) 263 (by norm_num) (by norm_num) (by norm_num) ?_
  · exact_mod_cast h
  intro P hP
  constructor
  · intro h
    by_contra h197
    by_cases h2 : P = 2
    · subst h2
      obtain ⟨z, hz⟩ := RH.CdData.exists_sq_two (-2 * 0 ^ 2 + -263 * 1 ^ 2 - -2 * -263 * 0 ^ 2) (by norm_num)
      exact RH.CdData.not_aniso_of_int_sq (-2) (-263) 0 1 0 z hz (by norm_num) h
    exact RH.CdData.not_aniso_odd h2 (-2) (-263) (RH.CdData.not_dvd_neg_of_ne 2 (by norm_num) h2)
      (RH.CdData.not_dvd_neg_of_ne 263 (by norm_num) h197) h
  · rintro rfl
    have := RH.CdData.aniso_of_nonresidue (p := 263) 2 (fun s t h => aniso_263 s t (by push_cast at h; exact h))
    push_cast at this ⊢
    exact this

/-- The lattice of the `√−2` cell at 263: `x₀ + x₁ i + x₂ (1 + j)/2 + x₃ (i + k)/4`. -/
def emb263 (x : Fin 4 → ℤ) : ℍ[ℚ, -2, -263] :=
  ⟨x 0 + x 2 / 2, x 1 + x 3 / 4, x 2 / 2, x 3 / 4⟩

/-- The product in its coordinates. -/
def prod263 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 2 * x 1 * y 1 - 66 * x 2 * y 2 - x 3 * y 1 - 33 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 1 + 33 * x 2 * y 3 - 33 * x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 2 + x 3 * y 1,
    x 0 * y 3 + 2 * x 1 * y 2 - 2 * x 2 * y 1 + x 3 * y 0 + x 3 * y 2]

theorem emb263_mul (x y : Fin 4 → ℤ) : emb263 x * emb263 y = emb263 (prod263 x y) := by
  ext <;> simp [emb263, prod263] <;> ring

theorem emb263_add (x y : Fin 4 → ℤ) : emb263 (x + y) = emb263 x + emb263 y := by
  ext <;> simp [emb263] <;> ring

theorem emb263_zsmul (n : ℤ) (x : Fin 4 → ℤ) : emb263 (n • x) = n • emb263 x := by
  ext <;> simp [emb263] <;> ring

theorem emb263_one : emb263 ![1, 0, 0, 0] = 1 := by
  ext <;> simp [emb263]

theorem emb263_injective : Function.Injective emb263 := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [emb263] at h0 h1 h2 h3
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
def embL263 : (Fin 4 → ℤ) →ₗ[ℤ] ℍ[ℚ, -2, -263] where
  toFun := emb263
  map_add' := emb263_add
  map_smul' := emb263_zsmul

/-- **The ring of the `√−2` cell at 263.** -/
def O263 : Submodule ℤ ℍ[ℚ, -2, -263] := LinearMap.range embL263

theorem mem_O263 {q : ℍ[ℚ, -2, -263]} : q ∈ O263 ↔ ∃ x, emb263 x = q := LinearMap.mem_range

theorem isOrder_O263 : IsOrder O263 where
  one_mem := mem_O263.2 ⟨_, emb263_one⟩
  mul_mem := by
    rintro a b ha hb
    obtain ⟨x, rfl⟩ := mem_O263.1 ha
    obtain ⟨y, rfl⟩ := mem_O263.1 hb
    exact mem_O263.2 ⟨_, (emb263_mul x y).symm⟩
  spanTop := by
    refine top_unique fun q _ => ?_
    have h : ∀ x, emb263 x ∈ Submodule.span ℚ (O263 : Set ℍ[ℚ, -2, -263]) := fun x => Submodule.subset_span (mem_O263.2 ⟨x, rfl⟩)
    have e : q = (q.re - q.imJ) • emb263 ![1, 0, 0, 0] + (q.imI - q.imK) • emb263 ![0, 1, 0, 0] +
        (2 * q.imJ) • emb263 ![0, 0, 1, 0] + (4 * q.imK) • emb263 ![0, 0, 0, 1] := by
      ext <;> simp [emb263] <;> ring
    rw [e]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (h _)) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))
  fg := by
    rw [O263, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top

theorem dvd_of_norm263 {v w : ℤ} (h : (263 : ℤ) ∣ 2 * v ^ 2 + w ^ 2) : (263 : ℤ) ∣ v ∧ (263 : ℤ) ∣ w := by
  have hz : ((w : ZMod 263)) ^ 2 + 2 * ((v : ZMod 263)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 263).2 h
    push_cast at this
    linear_combination this
  obtain ⟨h1, h2⟩ := aniso_263 _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 263).1 h2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 263).1 h1⟩

/-- **The arithmetic of maximality at 263.** -/
theorem coords263 {a b c d : ℚ} {t0 t1 t2 t3 n : ℤ} (h0 : 2 * a = t0) (h1 : -4 * b = t1) (h2 : a - 263 * c = t2)
    (h3 : -b - 263 * d = t3) (hn : a ^ 2 + 2 * b ^ 2 + 263 * c ^ 2 + 526 * d ^ 2 = n) :
    ∃ z0 z1 z2 z3 : ℤ, a = z0 + z2 / 2 ∧ b = z1 + z3 / 4 ∧ c = z2 / 2 ∧ d = z3 / 4 := by
  have ea : a = t0 / 2 := by linarith
  have eb : b = -t1 / 4 := by linarith
  have ec : c = ((t0 - 2 * t2 : ℤ) : ℚ) / 526 := by push_cast; linarith
  have ed : d = ((t1 - 4 * t3 : ℤ) : ℚ) / 1052 := by push_cast; linarith
  have hE : 526 * t0 ^ 2 + 263 * t1 ^ 2 + 2 * (t0 - 2 * t2) ^ 2 + (t1 - 4 * t3) ^ 2 = 2104 * n := by
    have : ((526 * t0 ^ 2 + 263 * t1 ^ 2 + 2 * (t0 - 2 * t2) ^ 2 + (t1 - 4 * t3) ^ 2 : ℤ) : ℚ) = ((2104 * n : ℤ) : ℚ) := by
      rw [ea, eb, ec, ed] at hn
      push_cast at hn ⊢
      linear_combination 2104 * hn
    exact_mod_cast this
  obtain ⟨⟨V, hV⟩, ⟨W, hW⟩⟩ := dvd_of_norm263 (v := t0 - 2 * t2) (w := t1 - 4 * t3)
    ⟨8 * n - 2 * t0 ^ 2 - t1 ^ 2, by linarith⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℤ, t0 - V = 2 * z0 := ⟨(t0 - V) / 2, by omega⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : ℤ, -t1 - W = 4 * z1 := ⟨(-t1 - W) / 4, by omega⟩
  have q0 : (t0 : ℚ) - V = 2 * z0 := by exact_mod_cast hz0
  have q1 : -(t1 : ℚ) - W = 4 * z1 := by exact_mod_cast hz1
  rw [hV] at ec
  rw [hW] at ed
  push_cast at ec ed
  refine ⟨z0, z1, V, W, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The `√−2` cell at 263 is a maximal order.** -/
theorem maximal263 : IsMaximalOrder O263 := by
  refine ⟨isOrder_O263, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hint : ∀ y ∈ Λ, (∃ m : ℤ, 2 * y.re = m) ∧ ∃ m : ℤ, nrd y = m := fun y hy =>
    RH.CdBalance.trd_nrd_int_gen y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  have hm : ∀ z, x * emb263 z ∈ Λ := fun z => hΛ.mul_mem hx (hle (mem_O263.2 ⟨z, rfl⟩))
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hm ![0, 1, 0, 0])
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hm ![0, 0, 1, 0])
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hm ![0, 0, 0, 1])
  simp [emb263] at ht1 ht2 ht3
  simp only [nrd] at hn
  obtain ⟨z0, z1, z2, z3, h0, h1, h2, h3⟩ := coords263 (a := x.re) (b := x.imI) (c := x.imJ) (d := x.imK) ht0
    (t1 := t1) (by rw [← ht1]; ring) (t2 := t2) (by rw [← ht2]; ring) (t3 := t3) (by rw [← ht3]; ring) (n := n) (by rw [← hn]; ring)
  refine mem_O263.2 ⟨![z0, z1, z2, z3], ?_⟩
  ext
  · rw [h0]; simp [emb263]
  · rw [h1]; simp [emb263]
  · rw [h2]; simp [emb263]
  · rw [h3]; simp [emb263]

/-! ## The loop `√−2` and the Frobenius `π` -/

/-- The Frobenius at 263, `π = j`. -/
def frob263 : Fin 4 → ℤ := ![-1, 0, 2, 0]

/-- The loop, `√−2 = i`. -/
def sqrt263 : Fin 4 → ℤ := ![0, 1, 0, 0]

/-- **The relations**: `π² = −263`, trace 0; `i² = −2`; `πi = −iπ`. -/
theorem relations263 : emb263 frob263 * emb263 frob263 = -263 ∧ (emb263 frob263).re = 0 ∧ emb263 sqrt263 * emb263 sqrt263 = -2 ∧
    emb263 frob263 * emb263 sqrt263 = -(emb263 sqrt263 * emb263 frob263) ∧ emb263 frob263 = ⟨0, 0, 1, 0⟩ ∧ emb263 sqrt263 = ⟨0, 1, 0, 0⟩ := by
  refine ⟨?_, by simp [emb263, frob263], ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [emb263, frob263, sqrt263] <;> norm_num

/-! ## The residue field `𝔽_{263²}` -/

/-- `𝔽_{263²} = 𝔽₂₆₃[X]/(X² + 2)`. -/
abbrev F263 : Type := AdjoinRoot (X ^ 2 + 2 : (ZMod 263)[X])

/-- The root `s = √−2`. -/
def ss263 : F263 := AdjoinRoot.root _

theorem ss263_sq : ss263 ^ 2 + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 2 : (ZMod 263)[X])
  simpa [ss263] using h

theorem char263 : (263 : F263) = 0 := by
  have : ((263 : ℕ) : F263) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 263) F263), ZMod.natCast_self, map_zero]
  exact_mod_cast this

theorem f263_degree : (X ^ 2 + 2 : (ZMod 263)[X]).degree = 2 := by compute_degree!

instance f263_nontrivial : Nontrivial F263 := AdjoinRoot.nontrivial _ (by rw [f263_degree]; decide)

instance f263_char : CharP F263 263 := charP_of_injective_algebraMap (algebraMap (ZMod 263) F263).injective 263

/-- **`s²⁶³ = −s`**: `(−2)¹³¹ = −1` modulo 263, as `−2` is not a square. -/
theorem ss_pow_263 : ss263 ^ 263 = -ss263 := by
  have h98 : ((-2 : ZMod 263)) ^ 131 = -1 := by decide +kernel
  have h : (-2 : F263) ^ 131 = -1 := by
    have := congrArg (algebraMap (ZMod 263) F263) h98
    simpa [map_pow, map_neg, map_ofNat] using this
  have e : ss263 ^ 2 = -2 := by linear_combination ss263_sq
  rw [show ss263 ^ 263 = ss263 * (ss263 ^ 2) ^ 131 by ring, e, h]
  ring

theorem intCast_pow263 (n : ℤ) : (n : F263) ^ 263 = n := by
  rw [← map_intCast (algebraMap (ZMod 263) F263), ← map_pow, ZMod.pow_card]

theorem frob_F263 (c d : ℤ) : ((c : F263) + (d : F263) * ss263) ^ 263 = (c : F263) + (d : F263) * ss263 ^ 263 := by
  rw [add_pow_char, mul_pow, intCast_pow263, intCast_pow263]

theorem F263_eq_zero {c d : ℤ} (h : (c : F263) + (d : F263) * ss263 = 0) : (263 : ℤ) ∣ c ∧ (263 : ℤ) ∣ d := by
  have e : (c : F263) + (d : F263) * ss263 = AdjoinRoot.mk _ (C (c : ZMod 263) + C (d : ZMod 263) * X) := by
    simp [ss263, AdjoinRoot.mk_X, map_intCast]
  rw [e, AdjoinRoot.mk_eq_zero] at h
  have hdeg : (C (c : ZMod 263) + C (d : ZMod 263) * X).degree < (X ^ 2 + 2 : (ZMod 263)[X]).degree := by
    rw [f263_degree]
    exact lt_of_le_of_lt (by compute_degree) (by decide)
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hdeg
  have h1 : (C (c : ZMod 263) + C (d : ZMod 263) * X).coeff 0 = (0 : (ZMod 263)[X]).coeff 0 := by rw [h0]
  have h2 : (C (c : ZMod 263) + C (d : ZMod 263) * X).coeff 1 = (0 : (ZMod 263)[X]).coeff 1 := by rw [h0]
  rw [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero, coeff_zero] at h1
  rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, if_neg one_ne_zero, zero_add, coeff_zero] at h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 263).1 h1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 263).1 h2⟩

/-- `c = x₀ + 132x₂` (`132 = 2⁻¹`). -/
def cC263 (x : Fin 4 → ℤ) : ℤ := x 0 + 132 * x 2

/-- `d = x₁ + 66x₃` (`66 = 4⁻¹`). -/
def cD263 (x : Fin 4 → ℤ) : ℤ := x 1 + 66 * x 3

/-- **The residue map** `O → 𝔽_{263²}`. -/
def rho263 (x : Fin 4 → ℤ) : F263 := (cC263 x : F263) + (cD263 x : F263) * ss263

theorem rho263_mul (x y : Fin 4 → ℤ) : rho263 (prod263 x y) = rho263 x * rho263 y := by
  simp [rho263, cC263, cD263, prod263]
  linear_combination (-(((x 1 : F263) + 66 * (x 3 : F263)) * ((y 1 : F263) + 66 * (y 3 : F263)))) * ss263_sq +
    ((-66*(x 2 : F263)*(y 2 : F263) + (x 3 : F263)*(y 1 : F263) + 33*(x 3 : F263)*(y 3 : F263)) +
      (-(x 2 : F263)*(y 1 : F263) - 33*(x 2 : F263)*(y 3 : F263) - 33*(x 3 : F263)*(y 2 : F263)) * ss263) * char263

theorem rho263_one : rho263 ![1, 0, 0, 0] = 1 := by simp [rho263, cC263, cD263]

theorem rho263_sqrt : rho263 sqrt263 = ss263 := by simp [rho263, cC263, cD263, sqrt263]

theorem rho263_frob : rho263 frob263 = 0 := by
  simp [rho263, cC263, cD263, frob263]
  linear_combination char263

/-- **The kernel of the residue map is `πO`.** -/
theorem rho263_eq_zero (x : Fin 4 → ℤ) : rho263 x = 0 ↔ ∃ y, emb263 x = emb263 frob263 * emb263 y := by
  constructor
  · intro h
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := F263_eq_zero h
    simp only [cC263, cD263] at hc hd
    refine ⟨![c, -d, -2 * c + x 2, 4 * d - x 3], ?_⟩
    rw [emb263_mul]
    congr 1
    funext k
    fin_cases k <;> simp [prod263, frob263] <;> omega
  · rintro ⟨y, hy⟩
    rw [emb263_mul] at hy
    rw [emb263_injective hy, rho263_mul, rho263_frob, zero_mul]

/-! ## Conjugation by `π` -/

/-- `x^σ = π x π⁻¹`. -/
def conj263 (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![x 0, -x 1, x 2, -x 3]

theorem pi_conj263 (x : Fin 4 → ℤ) : emb263 frob263 * emb263 x = emb263 (conj263 x) * emb263 frob263 := by
  ext <;> simp [emb263, frob263, conj263] <;> ring

/-- **Conjugation by `π` is the Frobenius of `𝔽_{263²}`.** -/
theorem residue_frobenius263 (x : Fin 4 → ℤ) : rho263 (conj263 x) = rho263 x ^ 263 := by
  simp only [rho263]
  rw [frob_F263, ss_pow_263]
  simp [cC263, cD263, conj263]
  linear_combination (0 : F263) * char263

/-! ## The half-turn -/

theorem s2_pos263 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem s263_pos : 0 < √(263 : ℝ) := Real.sqrt_pos.2 (by norm_num)

/-- The normalised Frobenius at 263, `π/√263`. -/
def frobMat263 : Matrix (Fin 2) (Fin 2) ℂ := ((1 / √(263 : ℝ) : ℝ) : ℂ) • qmat (emb263 frob263)

/-- **`π/√263` is the tree's half-turn `crossM`.** -/
theorem frobenius263_is_crossM : frobMat263 = RH.HalfTurns.crossM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [frobMat263, qmat, YMCentre.StrongCoupling.quatMat, emb263, frob263, RH.HalfTurns.crossM]
  all_goals (try field_simp)
  all_goals norm_num

/-- **`√−2/√2` is `sheetM`.** -/
theorem sqrt263_is_sheetM : ((1 / √(2 : ℝ) : ℝ) : ℂ) • qmat (emb263 sqrt263) = RH.HalfTurns.sheetM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qmat, YMCentre.StrongCoupling.quatMat, emb263, sqrt263, RH.HalfTurns.sheetM]
  all_goals (try field_simp)
  all_goals norm_num

/-- The loop's two characters `±√−2`. -/
def lp263 : ℂ := qmat (emb263 sqrt263) 0 0

def lm263 : ℂ := qmat (emb263 sqrt263) 1 1

theorem lp263_ne_lm263 : lp263 ≠ lm263 := by
  intro h
  have := congrArg Complex.im h
  simp [lp263, lm263, qmat, YMCentre.StrongCoupling.quatMat, emb263, sqrt263] at this
  linarith [s2_pos263]

theorem sqrt263_diag : qmat (emb263 sqrt263) = diagonal ![lp263, lm263] ∧ qmat (-emb263 sqrt263) = diagonal ![lm263, lp263] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [lp263, lm263, qmat, YMCentre.StrongCoupling.quatMat, emb263, sqrt263]

/-- **`π/√263` exchanges the loop's two characters**, with determinant 1. -/
theorem frobenius263_exchanges : frobMat263 * diagonal ![lp263, lm263] = diagonal ![lm263, lp263] * frobMat263 ∧ frobMat263.det = 1 := by
  refine ⟨?_, by rw [frobenius263_is_crossM, Matrix.det_fin_two]; simp [RH.HalfTurns.crossM]⟩
  have h := congrArg qmat relations263.2.2.2.1
  rw [neg_mul_eq_neg_mul, qmat_mul (by norm_num) (by norm_num), qmat_mul (by norm_num) (by norm_num), sqrt263_diag.1, sqrt263_diag.2] at h
  rw [frobMat263, smul_mul_assoc, h, mul_smul_comm]

theorem frobenius263_half_turn : frobMat263 ^ 2 = -1 ∧ frobMat263 ^ 4 = 1 ∧
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ frobMat263 * P = P * RH.PenroseSky.boost (Complex.I * Real.pi) :=
  ⟨(RH.LightVortex.four_passes lp263_ne_lm263 frobenius263_exchanges.1 frobenius263_exchanges.2).1,
    (RH.LightVortex.four_passes lp263_ne_lm263 frobenius263_exchanges.1 frobenius263_exchanges.2).2,
    RH.LightVortex.exchange_is_half_turn lp263_ne_lm263 frobenius263_exchanges.1 frobenius263_exchanges.2⟩

/-- **The Frobenius at 263 makes the electron's pass.** -/
theorem frobenius263_makes_the_pass {z : ℂ} (hz : z ^ 143 = 1) : RH.LightVortex.MakesPass frobMat263 z := by
  rw [frobenius263_is_crossM]
  exact (RH.LightVortex.pass_exchanges hz).2.1

/-- **The pass at the muon's level.** -/
theorem the_pass_at_263 :
    IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-263) 263 ∧ IsMaximalOrder O263 ∧
    (emb263 frob263 * emb263 frob263 = -263 ∧ emb263 sqrt263 * emb263 sqrt263 = -2 ∧ emb263 frob263 * emb263 sqrt263 = -(emb263 sqrt263 * emb263 frob263)) ∧
    (∀ x y, rho263 (prod263 x y) = rho263 x * rho263 y) ∧ rho263 sqrt263 = ss263 ∧ (∀ x, rho263 x = 0 ↔ ∃ y, emb263 x = emb263 frob263 * emb263 y) ∧
    (∀ x, emb263 frob263 * emb263 x = emb263 (conj263 x) * emb263 frob263 ∧ rho263 (conj263 x) = rho263 x ^ 263) ∧ ss263 ^ 263 = -ss263 ∧
    frobMat263 = RH.HalfTurns.crossM ∧ ((1 / √(2 : ℝ) : ℝ) : ℂ) • qmat (emb263 sqrt263) = RH.HalfTurns.sheetM ∧
    (frobMat263 * diagonal ![lp263, lm263] = diagonal ![lm263, lp263] * frobMat263 ∧ lp263 ≠ lm263) ∧ frobMat263 ^ 2 = -1 ∧
    RH.LightVortex.MakesPass frobMat263 (RH.LightVortex.roundTurn 428) := by
  have h428 : RH.LightVortex.roundTurn 428 ^ 143 = 1 := (RH.LightVortex.roundTurn_pow _ _).2 (by norm_num)
  exact ⟨ramified263, maximal263, ⟨relations263.1, relations263.2.2.1, relations263.2.2.2.1⟩, rho263_mul, rho263_sqrt, rho263_eq_zero,
    fun x => ⟨pi_conj263 x, residue_frobenius263 x⟩, ss_pow_263, frobenius263_is_crossM, sqrt263_is_sheetM,
    ⟨frobenius263_exchanges.1, lp263_ne_lm263⟩, frobenius263_half_turn.1, frobenius263_makes_the_pass h428⟩

end RH.PlaneSeven
