import Vendor.Whole.Jan01.PlaneSeven.Electron263

/-!
# The tau's level 349: the `√−2` cell, its Frobenius `π`, and the pass

Tom, 2027-01-01: "prove it at 349 for the tau".

349 is the tau's level of the tower 167, 197, 263, 349. The curve with `√−2`, `j = 8000`, is supersingular there (`349 ≡ 5 mod 8`), and its cell is the algebra `(−2, −349)`:
`i² = −2`, the loop `√−2`, and `j² = −349`, the Frobenius. `349 ≡ 5 mod 8` as `197` is, and the construction is `Electron197.lean`'s with the numbers of 349.

**Proved here**, no hypothesis.
* `ramified349`: `(−2, −349)` is definite and ramified exactly at 349. **`O349`**: the lattice with basis `1, i, (1 + i + j)/2, (2 + 3i + k)/4`, an order and a **maximal** one
  (`maximal349`; `2792 n = 698 t₀² + 349 t₁² + 2V² + W²`, `−2` not a square mod 349).
* `frob349 = j = (−1, −1, 2, 0)`, `π² = −349`, trace 0; `sqrt349 = i`; `πi = −iπ` (`relations349`).
* **The residue field** `O/πO = 𝔽_{349²} = 𝔽₃₄₉[s]/(s² + 2)`: `rho349` a map of rings, `√−2 ↦ s`, kernel `πO`; `s³⁴⁹ = −s`; conjugation by `π` is `z ↦ z³⁴⁹` on it
  (`residue_frobenius349`).
* **The half-turn**: `π/√349` is exactly `crossM` (`frobenius349_is_crossM`), `√−2/√2 = sheetM`, it exchanges `±√−2`, and **it makes the electron's pass**
  (`frobenius349_makes_the_pass`); `the_pass_at_349` gathers them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open Polynomial QuaternionAlgebra Matrix
open scoped Quaternion

instance fact349 : Fact (Nat.Prime 349) := ⟨by norm_num⟩

/-! ## The algebra `(−2, −349)` -/

theorem not_square_neg_two349 : ∀ r : ZMod 349, r ^ 2 ≠ -2 := by decide +kernel

theorem aniso_349 (s t : ZMod 349) (h : s ^ 2 + 2 * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    by_contra ht
    refine not_square_neg_two349 (s / t) ?_
    field_simp
    linear_combination h
  subst ht
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by simpa using h), rfl⟩

/-- **The algebra `(−2, −349)` is ramified exactly at 349 and infinity.** -/
theorem ramified349 : IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-349) 349 := by
  have h := RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff (-2) (-349) 349 (by norm_num) (by norm_num) (by norm_num) ?_
  · exact_mod_cast h
  intro P hP
  constructor
  · intro h
    by_contra h349
    by_cases h2 : P = 2
    · subst h2
      obtain ⟨z, hz⟩ := RH.CdData.exists_sq_two (-2 * 1 ^ 2 + -349 * 1 ^ 2 - -2 * -349 * 0 ^ 2) (by norm_num)
      exact RH.CdData.not_aniso_of_int_sq (-2) (-349) 1 1 0 z hz (by norm_num) h
    exact RH.CdData.not_aniso_odd h2 (-2) (-349) (RH.CdData.not_dvd_neg_of_ne 2 (by norm_num) h2)
      (RH.CdData.not_dvd_neg_of_ne 349 (by norm_num) h349) h
  · rintro rfl
    have := RH.CdData.aniso_of_nonresidue (p := 349) 2 (fun s t h => aniso_349 s t (by push_cast at h; exact h))
    push_cast at this ⊢
    exact this

/-- The lattice of the `√−2` cell at 349: `x₀ + x₁ i + x₂ (1 + i + j)/2 + x₃ (2 + 3i + k)/4`. -/
def emb349 (x : Fin 4 → ℤ) : ℍ[ℚ, -2, -349] :=
  ⟨x 0 + x 2 / 2 + x 3 / 2, x 1 + x 2 / 2 + 3 * x 3 / 4, x 2 / 2, x 3 / 4⟩

/-- The product in its coordinates. -/
def prod349 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 2 * x 1 * y 1 - 2 * x 1 * y 2 - x 1 * y 3 - 88 * x 2 * y 2 - 2 * x 3 * y 1 - 2 * x 3 * y 2 - 45 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 2 + x 1 * y 3 + 2 * x 2 * y 1 + 45 * x 2 * y 3 - 45 * x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 2 + x 3 * y 1 + x 3 * y 2,
    x 0 * y 3 + 2 * x 1 * y 2 - 2 * x 2 * y 1 - x 2 * y 3 + x 3 * y 0 + 2 * x 3 * y 2 + x 3 * y 3]

theorem emb349_mul (x y : Fin 4 → ℤ) : emb349 x * emb349 y = emb349 (prod349 x y) := by
  ext <;> simp [emb349, prod349] <;> ring

theorem emb349_add (x y : Fin 4 → ℤ) : emb349 (x + y) = emb349 x + emb349 y := by
  ext <;> simp [emb349] <;> ring

theorem emb349_zsmul (n : ℤ) (x : Fin 4 → ℤ) : emb349 (n • x) = n • emb349 x := by
  ext <;> simp [emb349] <;> ring

theorem emb349_one : emb349 ![1, 0, 0, 0] = 1 := by
  ext <;> simp [emb349]

theorem emb349_injective : Function.Injective emb349 := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [emb349] at h0 h1 h2 h3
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
def embL349 : (Fin 4 → ℤ) →ₗ[ℤ] ℍ[ℚ, -2, -349] where
  toFun := emb349
  map_add' := emb349_add
  map_smul' := emb349_zsmul

/-- **The ring of the `√−2` cell at 349.** -/
def O349 : Submodule ℤ ℍ[ℚ, -2, -349] := LinearMap.range embL349

theorem mem_O349 {q : ℍ[ℚ, -2, -349]} : q ∈ O349 ↔ ∃ x, emb349 x = q := LinearMap.mem_range

theorem isOrder_O349 : IsOrder O349 where
  one_mem := mem_O349.2 ⟨_, emb349_one⟩
  mul_mem := by
    rintro a b ha hb
    obtain ⟨x, rfl⟩ := mem_O349.1 ha
    obtain ⟨y, rfl⟩ := mem_O349.1 hb
    exact mem_O349.2 ⟨_, (emb349_mul x y).symm⟩
  spanTop := by
    refine top_unique fun q _ => ?_
    have h : ∀ x, emb349 x ∈ Submodule.span ℚ (O349 : Set ℍ[ℚ, -2, -349]) := fun x => Submodule.subset_span (mem_O349.2 ⟨x, rfl⟩)
    have e : q = (q.re - q.imJ - 2 * q.imK) • emb349 ![1, 0, 0, 0] + (q.imI - q.imJ - 3 * q.imK) • emb349 ![0, 1, 0, 0] +
        (2 * q.imJ) • emb349 ![0, 0, 1, 0] + (4 * q.imK) • emb349 ![0, 0, 0, 1] := by
      ext <;> simp [emb349] <;> ring
    rw [e]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (h _)) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))) (Submodule.smul_mem _ _ (h _))
  fg := by
    rw [O349, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top

theorem dvd_of_norm349 {v w : ℤ} (h : (349 : ℤ) ∣ 2 * v ^ 2 + w ^ 2) : (349 : ℤ) ∣ v ∧ (349 : ℤ) ∣ w := by
  have hz : ((w : ZMod 349)) ^ 2 + 2 * ((v : ZMod 349)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 349).2 h
    push_cast at this
    linear_combination this
  obtain ⟨h1, h2⟩ := aniso_349 _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 349).1 h2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 349).1 h1⟩

/-- **The arithmetic of maximality at 349.** -/
theorem coords349 {a b c d : ℚ} {t0 t1 t2 t3 n : ℤ} (h0 : 2 * a = t0) (h1 : -4 * b = t1) (h2 : a - 2 * b - 349 * c = t2)
    (h3 : a - 3 * b - 349 * d = t3) (hn : a ^ 2 + 2 * b ^ 2 + 349 * c ^ 2 + 698 * d ^ 2 = n) :
    ∃ z0 z1 z2 z3 : ℤ, a = z0 + z2 / 2 + z3 / 2 ∧ b = z1 + z2 / 2 + 3 * z3 / 4 ∧ c = z2 / 2 ∧ d = z3 / 4 := by
  have ea : a = t0 / 2 := by linarith
  have eb : b = -t1 / 4 := by linarith
  have ec : c = ((t0 + t1 - 2 * t2 : ℤ) : ℚ) / 698 := by push_cast; linarith
  have ed : d = ((2 * t0 + 3 * t1 - 4 * t3 : ℤ) : ℚ) / 1396 := by push_cast; linarith
  have hE : 698 * t0 ^ 2 + 349 * t1 ^ 2 + 2 * (t0 + t1 - 2 * t2) ^ 2 + (2 * t0 + 3 * t1 - 4 * t3) ^ 2 = 2792 * n := by
    have : ((698 * t0 ^ 2 + 349 * t1 ^ 2 + 2 * (t0 + t1 - 2 * t2) ^ 2 + (2 * t0 + 3 * t1 - 4 * t3) ^ 2 : ℤ) : ℚ) = ((2792 * n : ℤ) : ℚ) := by
      rw [ea, eb, ec, ed] at hn
      push_cast at hn ⊢
      linear_combination 2792 * hn
    exact_mod_cast this
  obtain ⟨⟨V, hV⟩, ⟨W, hW⟩⟩ := dvd_of_norm349 (v := t0 + t1 - 2 * t2) (w := 2 * t0 + 3 * t1 - 4 * t3)
    ⟨8 * n - 2 * t0 ^ 2 - t1 ^ 2, by linarith⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℤ, t0 - V - W = 2 * z0 := ⟨(t0 - V - W) / 2, by omega⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : ℤ, -t1 - 2 * V - 3 * W = 4 * z1 := ⟨(-t1 - 2 * V - 3 * W) / 4, by omega⟩
  have q0 : (t0 : ℚ) - V - W = 2 * z0 := by exact_mod_cast hz0
  have q1 : -(t1 : ℚ) - 2 * V - 3 * W = 4 * z1 := by exact_mod_cast hz1
  rw [hV] at ec
  rw [hW] at ed
  push_cast at ec ed
  refine ⟨z0, z1, V, W, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The `√−2` cell at 349 is a maximal order.** -/
theorem maximal349 : IsMaximalOrder O349 := by
  refine ⟨isOrder_O349, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hint : ∀ y ∈ Λ, (∃ m : ℤ, 2 * y.re = m) ∧ ∃ m : ℤ, nrd y = m := fun y hy =>
    RH.CdBalance.trd_nrd_int_gen y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  have hm : ∀ z, x * emb349 z ∈ Λ := fun z => hΛ.mul_mem hx (hle (mem_O349.2 ⟨z, rfl⟩))
  obtain ⟨⟨t0, ht0⟩, ⟨n, hn⟩⟩ := hint x hx
  obtain ⟨⟨t1, ht1⟩, -⟩ := hint _ (hm ![0, 1, 0, 0])
  obtain ⟨⟨t2, ht2⟩, -⟩ := hint _ (hm ![0, 0, 1, 0])
  obtain ⟨⟨t3, ht3⟩, -⟩ := hint _ (hm ![0, 0, 0, 1])
  simp [emb349] at ht1 ht2 ht3
  simp only [nrd] at hn
  obtain ⟨z0, z1, z2, z3, h0, h1, h2, h3⟩ := coords349 (a := x.re) (b := x.imI) (c := x.imJ) (d := x.imK) ht0
    (t1 := t1) (by rw [← ht1]; ring) (t2 := t2) (by rw [← ht2]; ring) (t3 := t3) (by rw [← ht3]; ring) (n := n) (by rw [← hn]; ring)
  refine mem_O349.2 ⟨![z0, z1, z2, z3], ?_⟩
  ext
  · rw [h0]; simp [emb349]
  · rw [h1]; simp [emb349]
  · rw [h2]; simp [emb349]
  · rw [h3]; simp [emb349]

/-! ## The loop `√−2` and the Frobenius `π` -/

/-- The Frobenius at 349, `π = j`. -/
def frob349 : Fin 4 → ℤ := ![-1, -1, 2, 0]

/-- The loop, `√−2 = i`. -/
def sqrt349 : Fin 4 → ℤ := ![0, 1, 0, 0]

/-- **The relations**: `π² = −349`, trace 0; `i² = −2`; `πi = −iπ`. -/
theorem relations349 : emb349 frob349 * emb349 frob349 = -349 ∧ (emb349 frob349).re = 0 ∧ emb349 sqrt349 * emb349 sqrt349 = -2 ∧
    emb349 frob349 * emb349 sqrt349 = -(emb349 sqrt349 * emb349 frob349) ∧ emb349 frob349 = ⟨0, 0, 1, 0⟩ ∧ emb349 sqrt349 = ⟨0, 1, 0, 0⟩ := by
  refine ⟨?_, by simp [emb349, frob349], ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [emb349, frob349, sqrt349] <;> norm_num

/-! ## The residue field `𝔽_{349²}` -/

/-- `𝔽_{349²} = 𝔽₃₄₉[X]/(X² + 2)`. -/
abbrev F349 : Type := AdjoinRoot (X ^ 2 + 2 : (ZMod 349)[X])

/-- The root `s = √−2`. -/
def ss349 : F349 := AdjoinRoot.root _

theorem ss349_sq : ss349 ^ 2 + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 2 : (ZMod 349)[X])
  simpa [ss349] using h

theorem char349 : (349 : F349) = 0 := by
  have : ((349 : ℕ) : F349) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 349) F349), ZMod.natCast_self, map_zero]
  exact_mod_cast this

theorem f349_degree : (X ^ 2 + 2 : (ZMod 349)[X]).degree = 2 := by compute_degree!

instance f349_nontrivial : Nontrivial F349 := AdjoinRoot.nontrivial _ (by rw [f349_degree]; decide)

instance f349_char : CharP F349 349 := charP_of_injective_algebraMap (algebraMap (ZMod 349) F349).injective 349

/-- **`s³⁴⁹ = −s`**: `(−2)¹⁷⁴ = −1` modulo 349, as `−2` is not a square. -/
theorem ss_pow_349 : ss349 ^ 349 = -ss349 := by
  have h98 : ((-2 : ZMod 349)) ^ 174 = -1 := by decide +kernel
  have h : (-2 : F349) ^ 174 = -1 := by
    have := congrArg (algebraMap (ZMod 349) F349) h98
    simpa [map_pow, map_neg, map_ofNat] using this
  have e : ss349 ^ 2 = -2 := by linear_combination ss349_sq
  rw [show ss349 ^ 349 = ss349 * (ss349 ^ 2) ^ 174 by ring, e, h]
  ring

theorem intCast_pow349 (n : ℤ) : (n : F349) ^ 349 = n := by
  rw [← map_intCast (algebraMap (ZMod 349) F349), ← map_pow, ZMod.pow_card]

theorem frob_F349 (c d : ℤ) : ((c : F349) + (d : F349) * ss349) ^ 349 = (c : F349) + (d : F349) * ss349 ^ 349 := by
  rw [add_pow_char, mul_pow, intCast_pow349, intCast_pow349]

theorem F349_eq_zero {c d : ℤ} (h : (c : F349) + (d : F349) * ss349 = 0) : (349 : ℤ) ∣ c ∧ (349 : ℤ) ∣ d := by
  have e : (c : F349) + (d : F349) * ss349 = AdjoinRoot.mk _ (C (c : ZMod 349) + C (d : ZMod 349) * X) := by
    simp [ss349, AdjoinRoot.mk_X, map_intCast]
  rw [e, AdjoinRoot.mk_eq_zero] at h
  have hdeg : (C (c : ZMod 349) + C (d : ZMod 349) * X).degree < (X ^ 2 + 2 : (ZMod 349)[X]).degree := by
    rw [f349_degree]
    exact lt_of_le_of_lt (by compute_degree) (by decide)
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hdeg
  have h1 : (C (c : ZMod 349) + C (d : ZMod 349) * X).coeff 0 = (0 : (ZMod 349)[X]).coeff 0 := by rw [h0]
  have h2 : (C (c : ZMod 349) + C (d : ZMod 349) * X).coeff 1 = (0 : (ZMod 349)[X]).coeff 1 := by rw [h0]
  rw [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero, coeff_zero] at h1
  rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, if_neg one_ne_zero, zero_add, coeff_zero] at h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 349).1 h1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 349).1 h2⟩

/-- `c = x₀ + 175x₂ + 175x₃` (`175 = 2⁻¹`). -/
def cC349 (x : Fin 4 → ℤ) : ℤ := x 0 + 175 * x 2 + 175 * x 3

/-- `d = x₁ + 175x₂ + 88x₃` (`88 = 3/4`). -/
def cD349 (x : Fin 4 → ℤ) : ℤ := x 1 + 175 * x 2 + 88 * x 3

/-- **The residue map** `O → 𝔽_{349²}`. -/
def rho349 (x : Fin 4 → ℤ) : F349 := (cC349 x : F349) + (cD349 x : F349) * ss349

theorem rho349_mul (x y : Fin 4 → ℤ) : rho349 (prod349 x y) = rho349 x * rho349 y := by
  simp [rho349, cC349, cD349, prod349]
  linear_combination (-(((x 1 : F349) + 175 * (x 2 : F349) + 88 * (x 3 : F349)) * ((y 1 : F349) + 175 * (y 2 : F349) + 88 * (y 3 : F349)))) * ss349_sq +
    ((2*(x 1 : F349)*(y 2 : F349) + 88*(x 2 : F349)*(y 2 : F349) + (x 3 : F349)*(y 1 : F349) + 2*(x 3 : F349)*(y 2 : F349) - 43*(x 3 : F349)*(y 3 : F349)) +
      (-(x 1 : F349)*(y 3 : F349) - (x 2 : F349)*(y 1 : F349) - 175*(x 2 : F349)*(y 2 : F349) - 132*(x 2 : F349)*(y 3 : F349) - 131*(x 3 : F349)*(y 2 : F349) - 88*(x 3 : F349)*(y 3 : F349)) * ss349) * char349

theorem rho349_one : rho349 ![1, 0, 0, 0] = 1 := by simp [rho349, cC349, cD349]

theorem rho349_sqrt : rho349 sqrt349 = ss349 := by simp [rho349, cC349, cD349, sqrt349]

theorem rho349_frob : rho349 frob349 = 0 := by
  simp [rho349, cC349, cD349, frob349]
  linear_combination (1 + ss349) * char349

/-- **The kernel of the residue map is `πO`.** -/
theorem rho349_eq_zero (x : Fin 4 → ℤ) : rho349 x = 0 ↔ ∃ y, emb349 x = emb349 frob349 * emb349 y := by
  constructor
  · intro h
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := F349_eq_zero h
    simp only [cC349, cD349] at hc hd
    refine ⟨![c - 2 * d + x 2, c - 3 * d + x 2, -2 * c + x 2 + x 3, 4 * d - 2 * x 2 - x 3], ?_⟩
    rw [emb349_mul]
    congr 1
    funext k
    fin_cases k <;> simp [prod349, frob349] <;> omega
  · rintro ⟨y, hy⟩
    rw [emb349_mul] at hy
    rw [emb349_injective hy, rho349_mul, rho349_frob, zero_mul]

/-! ## Conjugation by `π` -/

/-- `x^σ = π x π⁻¹`. -/
def conj349 (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![x 0 + x 3, -x 1 - x 2, x 2, -x 3]

theorem pi_conj349 (x : Fin 4 → ℤ) : emb349 frob349 * emb349 x = emb349 (conj349 x) * emb349 frob349 := by
  ext <;> simp [emb349, frob349, conj349] <;> ring

/-- **Conjugation by `π` is the Frobenius of `𝔽_{349²}`.** -/
theorem residue_frobenius349 (x : Fin 4 → ℤ) : rho349 (conj349 x) = rho349 x ^ 349 := by
  simp only [rho349]
  rw [frob_F349, ss_pow_349]
  simp [cC349, cD349, conj349]
  linear_combination (-(x 3 : F349) + (x 2 : F349) * ss349) * char349

/-! ## The half-turn -/

theorem s2_pos349 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem s349_pos : 0 < √(349 : ℝ) := Real.sqrt_pos.2 (by norm_num)

/-- The normalised Frobenius at 349, `π/√349`. -/
def frobMat349 : Matrix (Fin 2) (Fin 2) ℂ := ((1 / √(349 : ℝ) : ℝ) : ℂ) • qmat (emb349 frob349)

/-- **`π/√349` is the tree's half-turn `crossM`.** -/
theorem frobenius349_is_crossM : frobMat349 = RH.HalfTurns.crossM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [frobMat349, qmat, YMCentre.StrongCoupling.quatMat, emb349, frob349, RH.HalfTurns.crossM]
  all_goals (try field_simp)
  all_goals norm_num

/-- **`√−2/√2` is `sheetM`.** -/
theorem sqrt349_is_sheetM : ((1 / √(2 : ℝ) : ℝ) : ℂ) • qmat (emb349 sqrt349) = RH.HalfTurns.sheetM := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qmat, YMCentre.StrongCoupling.quatMat, emb349, sqrt349, RH.HalfTurns.sheetM]
  all_goals (try field_simp)
  all_goals norm_num

/-- The loop's two characters `±√−2`. -/
def lp349 : ℂ := qmat (emb349 sqrt349) 0 0

def lm349 : ℂ := qmat (emb349 sqrt349) 1 1

theorem lp349_ne_lm349 : lp349 ≠ lm349 := by
  intro h
  have := congrArg Complex.im h
  simp [lp349, lm349, qmat, YMCentre.StrongCoupling.quatMat, emb349, sqrt349] at this
  linarith [s2_pos349]

theorem sqrt349_diag : qmat (emb349 sqrt349) = diagonal ![lp349, lm349] ∧ qmat (-emb349 sqrt349) = diagonal ![lm349, lp349] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [lp349, lm349, qmat, YMCentre.StrongCoupling.quatMat, emb349, sqrt349]

/-- **`π/√349` exchanges the loop's two characters**, with determinant 1. -/
theorem frobenius349_exchanges : frobMat349 * diagonal ![lp349, lm349] = diagonal ![lm349, lp349] * frobMat349 ∧ frobMat349.det = 1 := by
  refine ⟨?_, by rw [frobenius349_is_crossM, Matrix.det_fin_two]; simp [RH.HalfTurns.crossM]⟩
  have h := congrArg qmat relations349.2.2.2.1
  rw [neg_mul_eq_neg_mul, qmat_mul (by norm_num) (by norm_num), qmat_mul (by norm_num) (by norm_num), sqrt349_diag.1, sqrt349_diag.2] at h
  rw [frobMat349, smul_mul_assoc, h, mul_smul_comm]

theorem frobenius349_half_turn : frobMat349 ^ 2 = -1 ∧ frobMat349 ^ 4 = 1 ∧
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ frobMat349 * P = P * RH.PenroseSky.boost (Complex.I * Real.pi) :=
  ⟨(RH.LightVortex.four_passes lp349_ne_lm349 frobenius349_exchanges.1 frobenius349_exchanges.2).1,
    (RH.LightVortex.four_passes lp349_ne_lm349 frobenius349_exchanges.1 frobenius349_exchanges.2).2,
    RH.LightVortex.exchange_is_half_turn lp349_ne_lm349 frobenius349_exchanges.1 frobenius349_exchanges.2⟩

/-- **The Frobenius at 349 makes the electron's pass.** -/
theorem frobenius349_makes_the_pass {z : ℂ} (hz : z ^ 143 = 1) : RH.LightVortex.MakesPass frobMat349 z := by
  rw [frobenius349_is_crossM]
  exact (RH.LightVortex.pass_exchanges hz).2.1

/-- **The pass at the electron's level.** -/
theorem the_pass_at_349 :
    IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-349) 349 ∧ IsMaximalOrder O349 ∧
    (emb349 frob349 * emb349 frob349 = -349 ∧ emb349 sqrt349 * emb349 sqrt349 = -2 ∧ emb349 frob349 * emb349 sqrt349 = -(emb349 sqrt349 * emb349 frob349)) ∧
    (∀ x y, rho349 (prod349 x y) = rho349 x * rho349 y) ∧ rho349 sqrt349 = ss349 ∧ (∀ x, rho349 x = 0 ↔ ∃ y, emb349 x = emb349 frob349 * emb349 y) ∧
    (∀ x, emb349 frob349 * emb349 x = emb349 (conj349 x) * emb349 frob349 ∧ rho349 (conj349 x) = rho349 x ^ 349) ∧ ss349 ^ 349 = -ss349 ∧
    frobMat349 = RH.HalfTurns.crossM ∧ ((1 / √(2 : ℝ) : ℝ) : ℂ) • qmat (emb349 sqrt349) = RH.HalfTurns.sheetM ∧
    (frobMat349 * diagonal ![lp349, lm349] = diagonal ![lm349, lp349] * frobMat349 ∧ lp349 ≠ lm349) ∧ frobMat349 ^ 2 = -1 ∧
    RH.LightVortex.MakesPass frobMat349 (RH.LightVortex.roundTurn 428) := by
  have h428 : RH.LightVortex.roundTurn 428 ^ 143 = 1 := (RH.LightVortex.roundTurn_pow _ _).2 (by norm_num)
  exact ⟨ramified349, maximal349, ⟨relations349.1, relations349.2.2.1, relations349.2.2.2.1⟩, rho349_mul, rho349_sqrt, rho349_eq_zero,
    fun x => ⟨pi_conj349 x, residue_frobenius349 x⟩, ss_pow_349, frobenius349_is_crossM, sqrt349_is_sheetM,
    ⟨frobenius349_exchanges.1, lp349_ne_lm349⟩, frobenius349_half_turn.1, frobenius349_makes_the_pass h428⟩

end RH.PlaneSeven
