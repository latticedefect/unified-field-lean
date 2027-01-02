import Vendor.Whole.Jan01.PlaneSeven.FrobeniusPass

/-!
# The electron's level 197: the `√−2` cell, its Frobenius `π`, and the pass

Tom, 2027-01-01: "what about 197 for the electron", "Build it at 197".

At 197, the electron's level of the tower 167, 197, 263, 349 (`RH.Pauli.depth_is_197`, `RH.LightVortex.electron_ring_is_mobius`), the `−7` curve is ordinary
(`197 ≡ 1 mod 7`), and so the cell of `FrobeniusPass` does not exist there. The curve with multiplication by `√−2`, `j = 8000`, is supersingular at 197 (`197 ≡ 5 mod 8`,
`RH.OggShtuka.cm8_supersingular`). Its cell is the algebra `(−2, −197)`: `i² = −2`, the loop `√−2`, and `j² = −197`, the Frobenius.

**Proved here**, no hypothesis.
* `ramified197`: `(−2, −197)` is definite and ramified exactly at 197. **`O197`**: the lattice with basis `1, i, (1 + i + j)/2, (2 + 3i + k)/4`, `k = ij`, closed under
  products (`emb9_mul`), an order (`isOrder_O197`) and a **maximal** one (`maximal197`): a cell of the network at 197. The arithmetic: `1576 n = 394 t₀² + 197 t₁² + 2V² + W²`,
  and `−2` is not a square modulo 197.
* `frob9 = j = (−1, −1, 2, 0)`, `π² = −197`, trace 0; `sqrt9 = i`, `i² = −2`; `πi = −iπ` (`relations197`).
* **The residue field** `O/πO = 𝔽_{197²} = 𝔽₁₉₇[s]/(s² + 2)`: `rho9` is a map of rings (`rho9_mul`), `√−2 ↦ s`, and its kernel is `πO` (`rho9_eq_zero`). `ss_pow_197`: `s¹⁹⁷ = −s`.
  **`residue_frobenius197`**: conjugation by `π` is `z ↦ z¹⁹⁷` on it.
* **The half-turn**: `frobenius197_is_crossM`: `π/√197` is exactly the tree's `crossM`; `sqrt9_is_sheetM`: `√−2/√2 = sheetM`. `frobenius197_exchanges`: `π/√197` exchanges the
  loop's two characters `±√−2`, with determinant 1, so it squares to `−1` and is the turn by `180°` in some frame. **`frobenius197_makes_the_pass`**: it makes the electron's pass.
* **`the_pass_at_197`**: the statements together.

**What is not here.** `Frobenius197.lean` has the curve: on `y² = x³ + 4x² + 2x` in characteristic 197 the Frobenius anticommutes with `√−2` and squares to `−197`, the relations of
`j` and `i` here. That the curve's endomorphism ring is this lattice (Deuring's correspondence for this cell) is not proved: it would need `j = 8000` for the curve `RH.RootTriangle.deuring`
gives. The exponent of the pass, 12, is not 197.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open Polynomial QuaternionAlgebra Matrix
open scoped Quaternion

instance fact197 : Fact (Nat.Prime 197) := ⟨by norm_num⟩

/-! ## The algebra `(−2, −197)` -/

theorem not_square_neg_two : ∀ r : ZMod 197, r ^ 2 ≠ -2 := by decide +kernel

theorem aniso_197 (s t : ZMod 197) (h : s ^ 2 + 2 * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    by_contra ht
    refine not_square_neg_two (s / t) ?_
    field_simp
    linear_combination h
  subst ht
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by simpa using h), rfl⟩

/-- **The algebra `(−2, −197)` is ramified exactly at 197 and infinity.** -/
theorem ramified197 : IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-197) 197 := by
  have h := RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff (-2) (-197) 197 (by norm_num) (by norm_num) (by norm_num) ?_
  · exact_mod_cast h
  intro P hP
  constructor
  · intro h
    by_contra h197
    by_cases h2 : P = 2
    · subst h2
      obtain ⟨z, hz⟩ := RH.CdData.exists_sq_two (-2 * 1 ^ 2 + -197 * 1 ^ 2 - -2 * -197 * 0 ^ 2) (by norm_num)
      exact RH.CdData.not_aniso_of_int_sq (-2) (-197) 1 1 0 z hz (by norm_num) h
    exact RH.CdData.not_aniso_odd h2 (-2) (-197) (RH.CdData.not_dvd_neg_of_ne 2 (by norm_num) h2)
      (RH.CdData.not_dvd_neg_of_ne 197 (by norm_num) h197) h
  · rintro rfl
    have := RH.CdData.aniso_of_nonresidue (p := 197) 2 (fun s t h => aniso_197 s t (by push_cast at h; exact h))
    push_cast at this ⊢
    exact this

/-- The lattice of the `√−2` cell at 197: `x₀ + x₁ i + x₂ (1 + i + j)/2 + x₃ (2 + 3i + k)/4`. -/
def emb9 (x : Fin 4 → ℤ) : ℍ[ℚ, -2, -197] :=
  ⟨x 0 + x 2 / 2 + x 3 / 2, x 1 + x 2 / 2 + 3 * x 3 / 4, x 2 / 2, x 3 / 4⟩

/-- The product in its coordinates. -/
def prod9 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 2 * x 1 * y 1 - 2 * x 1 * y 2 - x 1 * y 3 - 50 * x 2 * y 2 - 2 * x 3 * y 1 - 2 * x 3 * y 2 - 26 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 2 + x 1 * y 3 + 2 * x 2 * y 1 + 26 * x 2 * y 3 - 26 * x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 2 + x 3 * y 1 + x 3 * y 2,
    x 0 * y 3 + 2 * x 1 * y 2 - 2 * x 2 * y 1 - x 2 * y 3 + x 3 * y 0 + 2 * x 3 * y 2 + x 3 * y 3]

theorem emb9_mul (x y : Fin 4 → ℤ) : emb9 x * emb9 y = emb9 (prod9 x y) := by
  ext <;> simp [emb9, prod9] <;> ring

theorem emb9_add (x y : Fin 4 → ℤ) : emb9 (x + y) = emb9 x + emb9 y := by
  ext <;> simp [emb9] <;> ring

theorem emb9_zsmul (n : ℤ) (x : Fin 4 → ℤ) : emb9 (n • x) = n • emb9 x := by
  ext <;> simp [emb9] <;> ring

theorem emb9_one : emb9 ![1, 0, 0, 0] = 1 := by
  ext <;> simp [emb9]

theorem emb9_injective : Function.Injective emb9 := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [emb9] at h0 h1 h2 h3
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
def embL9 : (Fin 4 → ℤ) →ₗ[ℤ] ℍ[ℚ, -2, -197] where
  toFun := emb9
  map_add' := emb9_add
  map_smul' := emb9_zsmul

/-- **The ring of the `√−2` cell at 197.** -/
def O197 : Submodule ℤ ℍ[ℚ, -2, -197] := LinearMap.range embL9

theorem mem_O197 {q : ℍ[ℚ, -2, -197]} : q ∈ O197 ↔ ∃ x, emb9 x = q := LinearMap.mem_range

theorem isOrder_O197 : IsOrder O197 where
  one_mem := mem_O197.2 ⟨_, emb9_one⟩
  mul_mem := by
    rintro a b ha hb
    obtain ⟨x, rfl⟩ := mem_O197.1 ha
    obtain ⟨y, rfl⟩ := mem_O197.1 hb
    exact mem_O197.2 ⟨_, (emb9_mul x y).symm⟩
  spanTop := by
    refine top_unique fun q _ => ?_
    have h : ∀ x, emb9 x ∈ Submodule.span ℚ (O197 : Set ℍ[ℚ, -2, -197]) := fun x => Submodule.subset_span (mem_O197.2 ⟨x, rfl⟩)
    have e : q = (q.re - q.imJ - 2 * q.imK) • emb9 ![1, 0, 0, 0] + (q.imI - q.imJ - 3 * q.imK) • emb9 ![0, 1, 0, 0] +
        (2 * q.imJ) • emb9 ![0, 0, 1, 0] + (4 * q.imK) • emb9 ![0, 0, 0, 1] := by
      ext <;> simp [emb9] <;> ring
    rw [e]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (h _)) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))
  fg := by
    rw [O197, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top

theorem dvd_of_norm197 {v w : ℤ} (h : (197 : ℤ) ∣ 2 * v ^ 2 + w ^ 2) : (197 : ℤ) ∣ v ∧ (197 : ℤ) ∣ w := by
  have hz : ((w : ZMod 197)) ^ 2 + 2 * ((v : ZMod 197)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 197).2 h
    push_cast at this
    linear_combination this
  obtain ⟨h1, h2⟩ := aniso_197 _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 197).1 h2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 197).1 h1⟩

/-- **The arithmetic of maximality at 197.** -/
theorem coords197 {a b c d : ℚ} {t0 t1 t2 t3 n : ℤ} (h0 : 2 * a = t0) (h1 : -4 * b = t1) (h2 : a - 2 * b - 197 * c = t2)
    (h3 : a - 3 * b - 197 * d = t3) (hn : a ^ 2 + 2 * b ^ 2 + 197 * c ^ 2 + 394 * d ^ 2 = n) :
    ∃ z0 z1 z2 z3 : ℤ, a = z0 + z2 / 2 + z3 / 2 ∧ b = z1 + z2 / 2 + 3 * z3 / 4 ∧ c = z2 / 2 ∧ d = z3 / 4 := by
  have ea : a = t0 / 2 := by linarith
  have eb : b = -t1 / 4 := by linarith
  have ec : c = ((t0 + t1 - 2 * t2 : ℤ) : ℚ) / 394 := by push_cast; linarith
  have ed : d = ((2 * t0 + 3 * t1 - 4 * t3 : ℤ) : ℚ) / 788 := by push_cast; linarith
  have hE : 394 * t0 ^ 2 + 197 * t1 ^ 2 + 2 * (t0 + t1 - 2 * t2) ^ 2 + (2 * t0 + 3 * t1 - 4 * t3) ^ 2 = 1576 * n := by
    have : ((394 * t0 ^ 2 + 197 * t1 ^ 2 + 2 * (t0 + t1 - 2 * t2) ^ 2 + (2 * t0 + 3 * t1 - 4 * t3) ^ 2 : ℤ) : ℚ) = ((1576 * n : ℤ) : ℚ) := by
      rw [ea, eb, ec, ed] at hn
      push_cast at hn ⊢
      linear_combination 1576 * hn
    exact_mod_cast this
  obtain ⟨⟨V, hV⟩, ⟨W, hW⟩⟩ := dvd_of_norm197 (v := t0 + t1 - 2 * t2) (w := 2 * t0 + 3 * t1 - 4 * t3)
    ⟨8 * n - 2 * t0 ^ 2 - t1 ^ 2, by linarith⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℤ, t0 - V - W = 2 * z0 := ⟨(t0 - V - W) / 2, by omega⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : ℤ, -t1 - 2 * V - 3 * W = 4 * z1 := ⟨(-t1 - 2 * V - 3 * W) / 4, by omega⟩
  have q0 : (t0 : ℚ) - V - W = 2 * z0 := by exact_mod_cast hz0
  have q1 : -(t1 : ℚ) - 2 * V - 3 * W = 4 * z1 := by exact_mod_cast hz1
  rw [hV] at ec
  rw [hW] at ed
  push_cast at ec ed
  refine ⟨z0, z1, V, W, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The `√−2` cell at 197 is a maximal order.** -/
theorem maximal197 : IsMaximalOrder O197 := by
  refine ⟨isOrder_O197, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hint : ∀ y ∈ Λ, (∃ m : ℤ, 2 * y.re = m) ∧ ∃ m : ℤ, nrd y = m := fun y hy =>
    RH.CdBalance.trd_nrd_int_gen y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  have hm : ∀ z, x * emb9 z ∈ Λ := fun z => hΛ.mul_mem hx (hle (mem_O197.2 ⟨z, rfl⟩))
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hm ![0, 1, 0, 0])
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hm ![0, 0, 1, 0])
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hm ![0, 0, 0, 1])
  simp [emb9] at ht1 ht2 ht3
  simp only [nrd] at hn
  obtain ⟨z0, z1, z2, z3, h0, h1, h2, h3⟩ := coords197 (a := x.re) (b := x.imI) (c := x.imJ) (d := x.imK) ht0
    (t1 := t1) (by rw [← ht1]; ring) (t2 := t2) (by rw [← ht2]; ring) (t3 := t3) (by rw [← ht3]; ring) (n := n) (by rw [← hn]; ring)
  refine mem_O197.2 ⟨![z0, z1, z2, z3], ?_⟩
  ext
  · rw [h0]; simp [emb9]
  · rw [h1]; simp [emb9]
  · rw [h2]; simp [emb9]
  · rw [h3]; simp [emb9]

/-! ## The loop `√−2` and the Frobenius `π` -/

/-- The Frobenius at 197, `π = j`. -/
def frob9 : Fin 4 → ℤ := ![-1, -1, 2, 0]

/-- The loop, `√−2 = i`. -/
def sqrt9 : Fin 4 → ℤ := ![0, 1, 0, 0]

/-- **The relations**: `π² = −197`, trace 0; `i² = −2`; `πi = −iπ`. -/
theorem relations197 : emb9 frob9 * emb9 frob9 = -197 ∧ (emb9 frob9).re = 0 ∧ emb9 sqrt9 * emb9 sqrt9 = -2 ∧
    emb9 frob9 * emb9 sqrt9 = -(emb9 sqrt9 * emb9 frob9) ∧ emb9 frob9 = ⟨0, 0, 1, 0⟩ ∧ emb9 sqrt9 = ⟨0, 1, 0, 0⟩ := by
  refine ⟨?_, by simp [emb9, frob9], ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [emb9, frob9, sqrt9] <;> norm_num

/-! ## The residue field `𝔽_{197²}` -/

/-- `𝔽_{197²} = 𝔽₁₉₇[X]/(X² + 2)`. -/
abbrev F197 : Type := AdjoinRoot (X ^ 2 + 2 : (ZMod 197)[X])

/-- The root `s = √−2`. -/
def ss : F197 := AdjoinRoot.root _

theorem ss_sq : ss ^ 2 + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 2 : (ZMod 197)[X])
  simpa [ss] using h

theorem char197 : (197 : F197) = 0 := by
  have : ((197 : ℕ) : F197) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 197) F197), ZMod.natCast_self, map_zero]
  exact_mod_cast this

theorem f197_degree : (X ^ 2 + 2 : (ZMod 197)[X]).degree = 2 := by compute_degree!

instance f197_nontrivial : Nontrivial F197 := AdjoinRoot.nontrivial _ (by rw [f197_degree]; decide)

instance f197_char : CharP F197 197 := charP_of_injective_algebraMap (algebraMap (ZMod 197) F197).injective 197

/-- **`s¹⁹⁷ = −s`**: `(−2)⁹⁸ = −1` modulo 197, as `−2` is not a square. -/
theorem ss_pow_197 : ss ^ 197 = -ss := by
  have h98 : ((-2 : ZMod 197)) ^ 98 = -1 := by decide +kernel
  have h : (-2 : F197) ^ 98 = -1 := by
    have := congrArg (algebraMap (ZMod 197) F197) h98
    simpa [map_pow, map_neg, map_ofNat] using this
  have e : ss ^ 2 = -2 := by linear_combination ss_sq
  rw [show ss ^ 197 = ss * (ss ^ 2) ^ 98 by ring, e, h]
  ring

theorem intCast_pow197 (n : ℤ) : (n : F197) ^ 197 = n := by
  rw [← map_intCast (algebraMap (ZMod 197) F197), ← map_pow, ZMod.pow_card]

theorem frob_F197 (c d : ℤ) : ((c : F197) + (d : F197) * ss) ^ 197 = (c : F197) + (d : F197) * ss ^ 197 := by
  rw [add_pow_char, mul_pow, intCast_pow197, intCast_pow197]

theorem F197_eq_zero {c d : ℤ} (h : (c : F197) + (d : F197) * ss = 0) : (197 : ℤ) ∣ c ∧ (197 : ℤ) ∣ d := by
  have e : (c : F197) + (d : F197) * ss = AdjoinRoot.mk _ (C (c : ZMod 197) + C (d : ZMod 197) * X) := by
    simp [ss, AdjoinRoot.mk_X, map_intCast]
  rw [e, AdjoinRoot.mk_eq_zero] at h
  have hdeg : (C (c : ZMod 197) + C (d : ZMod 197) * X).degree < (X ^ 2 + 2 : (ZMod 197)[X]).degree := by
    rw [f197_degree]
    exact lt_of_le_of_lt (by compute_degree) (by decide)
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hdeg
  have h1 : (C (c : ZMod 197) + C (d : ZMod 197) * X).coeff 0 = (0 : (ZMod 197)[X]).coeff 0 := by rw [h0]
  have h2 : (C (c : ZMod 197) + C (d : ZMod 197) * X).coeff 1 = (0 : (ZMod 197)[X]).coeff 1 := by rw [h0]
  rw [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero, coeff_zero] at h1
  rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, if_neg one_ne_zero, zero_add, coeff_zero] at h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 197).1 h1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 197).1 h2⟩

/-- `c = x₀ + 99x₂ + 99x₃` (`99 = 2⁻¹`). -/
def cC (x : Fin 4 → ℤ) : ℤ := x 0 + 99 * x 2 + 99 * x 3

/-- `d = x₁ + 99x₂ + 50x₃` (`50 = 3/4`). -/
def cD (x : Fin 4 → ℤ) : ℤ := x 1 + 99 * x 2 + 50 * x 3

/-- **The residue map** `O → 𝔽_{197²}`. -/
def rho9 (x : Fin 4 → ℤ) : F197 := (cC x : F197) + (cD x : F197) * ss

theorem rho9_mul (x y : Fin 4 → ℤ) : rho9 (prod9 x y) = rho9 x * rho9 y := by
  simp [rho9, cC, cD, prod9]
  linear_combination (-(((x 1 : F197) + 99 * (x 2 : F197) + 50 * (x 3 : F197)) * ((y 1 : F197) + 99 * (y 2 : F197) + 50 * (y 3 : F197)))) * ss_sq +
    ((2*(x 1 : F197)*(y 2 : F197) + 50*(x 2 : F197)*(y 2 : F197) + (x 3 : F197)*(y 1 : F197) + 2*(x 3 : F197)*(y 2 : F197) - 24*(x 3 : F197)*(y 3 : F197)) + (-(x 1 : F197)*(y 3 : F197) - (x 2 : F197)*(y 1 : F197) - 99*(x 2 : F197)*(y 2 : F197) - 75*(x 2 : F197)*(y 3 : F197) - 74*(x 3 : F197)*(y 2 : F197) - 50*(x 3 : F197)*(y 3 : F197)) * ss) * char197

theorem rho9_one : rho9 ![1, 0, 0, 0] = 1 := by simp [rho9, cC, cD]

theorem rho9_sqrt : rho9 sqrt9 = ss := by simp [rho9, cC, cD, sqrt9]

theorem rho9_frob : rho9 frob9 = 0 := by
  simp [rho9, cC, cD, frob9]
  linear_combination (1 + ss) * char197

/-- **The kernel of the residue map is `πO`.** -/
theorem rho9_eq_zero (x : Fin 4 → ℤ) : rho9 x = 0 ↔ ∃ y, emb9 x = emb9 frob9 * emb9 y := by
  constructor
  · intro h
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := F197_eq_zero h
    simp only [cC, cD] at hc hd
    refine ⟨![c - 2 * d + x 2, c - 3 * d + x 2, -2 * c + x 2 + x 3, 4 * d - 2 * x 2 - x 3], ?_⟩
    rw [emb9_mul]
    congr 1
    funext k
    fin_cases k <;> simp [prod9, frob9] <;> omega
  · rintro ⟨y, hy⟩
    rw [emb9_mul] at hy
    rw [emb9_injective hy, rho9_mul, rho9_frob, zero_mul]

/-! ## Conjugation by `π` -/

/-- `x^σ = π x π⁻¹`. -/
def conj9 (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![x 0 + x 3, -x 1 - x 2, x 2, -x 3]

theorem pi_conj9 (x : Fin 4 → ℤ) : emb9 frob9 * emb9 x = emb9 (conj9 x) * emb9 frob9 := by
  ext <;> simp [emb9, frob9, conj9] <;> ring

/-- **Conjugation by `π` is the Frobenius of `𝔽_{197²}`.** -/
theorem residue_frobenius197 (x : Fin 4 → ℤ) : rho9 (conj9 x) = rho9 x ^ 197 := by
  simp only [rho9]
  rw [frob_F197, ss_pow_197]
  simp [cC, cD, conj9]
  linear_combination (-(x 3 : F197) + (x 2 : F197) * ss) * char197

/-! ## The half-turn -/

theorem s2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem s197_pos : 0 < √(197 : ℝ) := Real.sqrt_pos.2 (by norm_num)

/-- The normalised Frobenius at 197, `π/√197`. -/
def frobMat9 : Matrix (Fin 2) (Fin 2) ℂ := ((1 / √(197 : ℝ) : ℝ) : ℂ) • qmat (emb9 frob9)

/-- **`π/√197` is the tree's half-turn `crossM`.** -/
theorem frobenius197_is_crossM : frobMat9 = RH.HalfTurns.crossM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [frobMat9, qmat, YMCentre.StrongCoupling.quatMat, emb9, frob9, RH.HalfTurns.crossM]
  all_goals (try field_simp)
  all_goals norm_num

/-- **`√−2/√2` is `sheetM`.** -/
theorem sqrt9_is_sheetM : ((1 / √(2 : ℝ) : ℝ) : ℂ) • qmat (emb9 sqrt9) = RH.HalfTurns.sheetM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qmat, YMCentre.StrongCoupling.quatMat, emb9, sqrt9, RH.HalfTurns.sheetM]
  all_goals (try field_simp)
  all_goals norm_num

/-- The loop's two characters `±√−2`. -/
def lp9 : ℂ := qmat (emb9 sqrt9) 0 0

def lm9 : ℂ := qmat (emb9 sqrt9) 1 1

theorem lp9_ne_lm9 : lp9 ≠ lm9 := by
  intro h
  have := congrArg Complex.im h
  simp [lp9, lm9, qmat, YMCentre.StrongCoupling.quatMat, emb9, sqrt9] at this
  linarith [s2_pos]

theorem sqrt9_diag : qmat (emb9 sqrt9) = diagonal ![lp9, lm9] ∧ qmat (-emb9 sqrt9) = diagonal ![lm9, lp9] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [lp9, lm9, qmat, YMCentre.StrongCoupling.quatMat, emb9, sqrt9]

/-- **`π/√197` exchanges the loop's two characters**, with determinant 1. -/
theorem frobenius197_exchanges : frobMat9 * diagonal ![lp9, lm9] = diagonal ![lm9, lp9] * frobMat9 ∧ frobMat9.det = 1 := by
  refine ⟨?_, by rw [frobenius197_is_crossM, Matrix.det_fin_two]; simp [RH.HalfTurns.crossM]⟩
  have h := congrArg qmat relations197.2.2.2.1
  rw [neg_mul_eq_neg_mul, qmat_mul (by norm_num) (by norm_num), qmat_mul (by norm_num) (by norm_num), sqrt9_diag.1, sqrt9_diag.2] at h
  rw [frobMat9, smul_mul_assoc, h, mul_smul_comm]

theorem frobenius197_half_turn : frobMat9 ^ 2 = -1 ∧ frobMat9 ^ 4 = 1 ∧
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ frobMat9 * P = P * RH.PenroseSky.boost (Complex.I * Real.pi) :=
  ⟨(RH.LightVortex.four_passes lp9_ne_lm9 frobenius197_exchanges.1 frobenius197_exchanges.2).1,
    (RH.LightVortex.four_passes lp9_ne_lm9 frobenius197_exchanges.1 frobenius197_exchanges.2).2,
    RH.LightVortex.exchange_is_half_turn lp9_ne_lm9 frobenius197_exchanges.1 frobenius197_exchanges.2⟩

/-- **The Frobenius at 197 makes the electron's pass.** -/
theorem frobenius197_makes_the_pass {z : ℂ} (hz : z ^ 143 = 1) : RH.LightVortex.MakesPass frobMat9 z := by
  rw [frobenius197_is_crossM]
  exact (RH.LightVortex.pass_exchanges hz).2.1

/-- **The pass at the electron's level.** -/
theorem the_pass_at_197 :
    IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-197) 197 ∧ IsMaximalOrder O197 ∧
    (emb9 frob9 * emb9 frob9 = -197 ∧ emb9 sqrt9 * emb9 sqrt9 = -2 ∧ emb9 frob9 * emb9 sqrt9 = -(emb9 sqrt9 * emb9 frob9)) ∧
    (∀ x y, rho9 (prod9 x y) = rho9 x * rho9 y) ∧ rho9 sqrt9 = ss ∧ (∀ x, rho9 x = 0 ↔ ∃ y, emb9 x = emb9 frob9 * emb9 y) ∧
    (∀ x, emb9 frob9 * emb9 x = emb9 (conj9 x) * emb9 frob9 ∧ rho9 (conj9 x) = rho9 x ^ 197) ∧ ss ^ 197 = -ss ∧
    frobMat9 = RH.HalfTurns.crossM ∧ ((1 / √(2 : ℝ) : ℝ) : ℂ) • qmat (emb9 sqrt9) = RH.HalfTurns.sheetM ∧
    (frobMat9 * diagonal ![lp9, lm9] = diagonal ![lm9, lp9] * frobMat9 ∧ lp9 ≠ lm9) ∧ frobMat9 ^ 2 = -1 ∧
    RH.LightVortex.MakesPass frobMat9 (RH.LightVortex.roundTurn 428) := by
  have h428 : RH.LightVortex.roundTurn 428 ^ 143 = 1 := (RH.LightVortex.roundTurn_pow _ _).2 (by norm_num)
  exact ⟨ramified197, maximal197, ⟨relations197.1, relations197.2.2.1, relations197.2.2.2.1⟩, rho9_mul, rho9_sqrt, rho9_eq_zero,
    fun x => ⟨pi_conj9 x, residue_frobenius197 x⟩, ss_pow_197, frobenius197_is_crossM, sqrt9_is_sheetM,
    ⟨frobenius197_exchanges.1, lp9_ne_lm9⟩, frobenius197_half_turn.1, frobenius197_makes_the_pass h428⟩

end RH.PlaneSeven
