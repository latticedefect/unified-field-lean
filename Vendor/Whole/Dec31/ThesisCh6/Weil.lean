import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh6.EtaCharacter
import Vendor.Whole.Dec31.ThesisCh6.Characters

/-!
# Thesis chapter 6 (September text), §6.4.6–6.4.7: the rows of `A` are rows of the Weil `S`-matrix of `(ℤ/12, x²/24)`

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Items 120, 131, 138, 139, 140 of `dag/plans/2026-12-31_thesis_ch6_lean_todo.md`
(receipts `98_digit_rows_are_modular_characters.sage`, `99_weil_representation_and_the_corner_forms.sage`). Searched first:
the tree has no discriminant forms, Weil representations or Gauss sums of `ℤ/12`; the colour rows as character sums are
`Characters.mod3_is_character_sum`, used here. Fresh proofs otherwise.

* **The `S`-matrix** (item 138). `W(m, k) = ζ₁₂^{−mk}` on `ℤ/12` (the Weil `ρ(S)` without its scalar
  `e(−sig/8)/√12`): `W² = 12·(m ↦ −m)` (`W_sq`) and `W⁴ = 144` (`W_four`), from the orthogonality of the characters
  (`sum_e12_mul`).
* **The rows of `A` are rows of `W`** (items 120, 138). For every digit vector, the six non-derivative corner values of the
  tree's `A` (`RH.AlphaDigits.corner`) are the character sums `χ_m(c) = Σ c_k ζ₁₂^{mk}` at `m ∈ {0, 6, 3, 9, 4, 8}`:
  `g(1) = χ₀`, `g(−1) = χ₆`, `2 Re g(i) = χ₃ + χ₉`, `2i Im g(i) = χ₃ − χ₉`, `3·mod3₁ = χ₀ + ω²χ₄ + ωχ₈`,
  `3·mod3₂ = χ₀ + ωχ₄ + ω²χ₈` with `ω = ζ₁₂⁴` (`corner_rows`); and `χ_m` is row `−m` of `W` on the slots (`chi_is_W_row`).
  The derivative rows are the confluent `m = 0, 6`: `g′(1) = Σ k c_k`, `g′(−1) = −Σ k c_k ζ₁₂^{6k}` (`derivative_rows`).
* **The discriminant form** (item 139). `q(x) = x²/24` is well defined on `ℤ/12` with bilinear form `xy/12`
  (`q_well_defined`, `q_bilinear`). `A₃` has Gram determinant 4 and `(G⁻¹)₀₀ = 3/4`; `A₂(−1)` has determinant 3 and
  `(G⁻¹)₀₀ = −2/3` (`A3_data`, `A2m_data`); under `ℤ/4 × ℤ/3 ≅ ℤ/12`, `(a, b) ↦ 3a + 4b` (`crt_bijective`),
  `q(3a + 4b) = a²·(3/4)/2 + b²·(−2/3)/2 + (ab + b²)` (`q_splits`): `(ℤ/12, x²/24) = disc A₃ ⊕ disc A₂(−1)`, the two
  pieces orthogonal (`b(3, 4) = 1 ∈ ℤ`). The values: `q = 0, 3/8, 1/2, 3/8` on `⟨3⟩`, `0, 2/3, 2/3` on `⟨4⟩` (`q_values`).
  **The Gauss sum** `Σ_x e(x²/24) = √6(1 + i) = √12·e(1/8)` (`gauss_sum`): `|G|² = 12`, argument `2π/8`, signature `1 mod 8`.
* **The other refinement** (item 140). `q′(x) = x(x + 12)/24` is well defined with the same bilinear form
  (`q'_well_defined`, `q'_bilinear`), splits as `disc⟨−4⟩ ⊕ disc A₂(−1)` (`q'_splits`), and its Gauss sum is
  `−√6(1 + i) = √12·e(5/8)` (`gauss_sum'`): signature `5 mod 8`. Both refinements have the same `W`: the rows do not choose.
* **The η line** (item 131). The negations of the `ℤ/4` and `ℤ/3` factors are `x ↦ 7x` and `x ↦ 5x` (`negations`);
  `W` and `q` commute with both (`W_units`, `q_units`). The functions odd under both are exactly the multiples of the
  Kronecker vector `v_η = (12/·)` (`eta_line`): the one-dimensional piece. On it `ρ(T)` acts by `e(1/24)` (`T_on_eta`) and
  `W v_η = 2√3·v_η = √12·v_η` (`W_on_eta`), so `ρ(S) = e(−1/8)W/√12` acts by `e(−1/8)`: Dedekind η's multiplier.
  The dimensions of the other three pieces (6, 3, 2) are the orbit count of `{1, 5, 7, 11}` on `ℤ/12` (`orbits`);
  their irreducibility is not proved here.

**Physics logic (the chapter's; speculative reading, beyond the derivation).** The time corner's characters are the glue group of `A₃` (the FCC lattice), the space
corner's the glue group of the colour triangle `A₂`; the constraint matrix of `α` is the `S`-matrix of that quadratic module.
What it does for the right-hand integers is not claimed.
-/

set_option autoImplicit false

namespace RH.ThesisCh6.Weil

open Complex Matrix RH.ThesisCh6.EtaCharacter
open scoped Real

/-! ## 1. Characters of `ℤ/12` and the `S`-matrix -/

theorem zeta12_pow_twelve : zeta12 ^ 12 = 1 := zeta12_prim.pow_eq_one

theorem zeta12_pow_mod (n : ℕ) : zeta12 ^ n = zeta12 ^ (n % 12) := by
  conv_lhs => rw [← Nat.div_add_mod n 12, pow_add, pow_mul, zeta12_pow_twelve, one_pow, one_mul]

/-- `e(x/12)` for `x ∈ ℤ/12`. -/
noncomputable def e12 (x : ZMod 12) : ℂ := zeta12 ^ x.val

theorem e12_zero : e12 0 = 1 := by simp [e12]

theorem e12_add (x y : ZMod 12) : e12 (x + y) = e12 x * e12 y := by
  rw [e12, e12, e12, ZMod.val_add, ← pow_add, ← zeta12_pow_mod]

theorem e12_natMul (n : ℕ) (c : ZMod 12) : e12 ((n : ZMod 12) * c) = e12 c ^ n := by
  induction n with
  | zero => simp [e12_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, e12_add, ih, pow_succ]

/-- **Orthogonality**: `Σ_k e(kc/12) = 12` if `c = 0`, else `0`. -/
theorem sum_e12_mul (c : ZMod 12) : ∑ k : ZMod 12, e12 (k * c) = if c = 0 then 12 else 0 := by
  have hk : ∀ k : ZMod 12, e12 (k * c) = e12 c ^ k.val := by
    intro k; rw [← e12_natMul, ZMod.natCast_zmod_val]
  simp_rw [hk]
  split_ifs with h
  · subst h; simp [e12_zero]
  · have hne : e12 c ≠ 1 := by
      unfold e12
      exact zeta12_prim.pow_ne_one_of_pos_of_lt ((ZMod.val_ne_zero c).2 h) (ZMod.val_lt c)
    have h12 : e12 c ^ 12 = 1 := by
      unfold e12; rw [← pow_mul, mul_comm, pow_mul, zeta12_pow_twelve, one_pow]
    have hs : ∑ k : ZMod 12, e12 c ^ k.val = ∑ j ∈ Finset.range 12, e12 c ^ j :=
      Fin.sum_univ_eq_sum_range (fun j => e12 c ^ j) 12
    rw [hs, geom_sum_eq hne, h12, sub_self, zero_div]

/-- **The `S`-matrix** `W(m, k) = ζ₁₂^{−mk}`. -/
noncomputable def W : Matrix (ZMod 12) (ZMod 12) ℂ := Matrix.of fun m k => e12 (-(m * k))

/-- The negation `m ↦ −m` as a permutation matrix. -/
def negP : Matrix (ZMod 12) (ZMod 12) ℂ := Matrix.of fun m n => if m + n = 0 then 1 else 0

/-- **`W² = 12·(m ↦ −m)`.** -/
theorem W_sq : W * W = (12 : ℂ) • negP := by
  ext m n
  simp only [mul_apply, W, of_apply, ← e12_add, negP, Matrix.smul_apply, smul_eq_mul]
  have : ∀ k : ZMod 12, -(m * k) + -(k * n) = k * (-(m + n)) := fun k => by ring
  simp_rw [this, sum_e12_mul, neg_eq_zero]
  by_cases h : m + n = 0 <;> simp [h]

theorem negP_sq : negP * negP = 1 := by
  ext m n
  simp only [mul_apply, negP, of_apply, one_apply]
  rw [Finset.sum_eq_single (-m)]
  · simp only [add_neg_cancel, if_true, one_mul]
    by_cases h : m = n
    · subst h; simp
    · rw [if_neg (by intro h'; apply h; linear_combination -h'), if_neg h]
  · intro b _ hb; rw [if_neg (by intro h'; apply hb; linear_combination h')]; simp
  · simp

/-- **`W⁴ = 144`.** -/
theorem W_four : W ^ 4 = (144 : ℂ) • (1 : Matrix (ZMod 12) (ZMod 12) ℂ) := by
  rw [show W ^ 4 = (W * W) * (W * W) by noncomm_ring, W_sq, smul_mul_smul_comm, negP_sq]
  norm_num

/-! ## 2. The rows of `A` -/

/-- The slot index `k + 1` of `Fin 8` in `ℤ/12`. -/
def slot (k : Fin 8) : ZMod 12 := ((k.val + 1 : ℕ) : ZMod 12)

/-- **`χ_m` is row `−m` of `W` on the slots**: `ζ₁₂^{m(k+1)} = W(−m, k + 1)`. -/
theorem chi_is_W_row (m : ℕ) (c : Fin 8 → ℂ) :
    RH.ThesisCh6.Characters.chi zeta12 c m = ∑ k : Fin 8, c k * W (-(m : ZMod 12)) (slot k) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [W, of_apply, neg_mul, neg_neg, slot, e12]
  rw [zeta12_pow_mod, ← Nat.cast_mul, ZMod.val_natCast]

/-- A ring hom commutes with the digit polynomial. -/
theorem map_gval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : Fin 8 → R) (z : R) :
    f (RH.AlphaDigits.gval c z) = RH.AlphaDigits.gval (fun k => f (c k)) (f z) := by
  simp [RH.AlphaDigits.gval, map_sum, map_mul, map_pow]

/-- `ℤ[i] → ℂ`, `i ↦ ±i`. -/
noncomputable def toC (s : ℂ) (hs : s * s = -1) : ℤ√(-1) →+* ℂ := Zsqrtd.lift ⟨s, by simpa using hs⟩

theorem toC_apply (s : ℂ) (hs : s * s = -1) (x : ℤ√(-1)) : toC s hs x = x.re + x.im * s := by
  simp [toC, Zsqrtd.lift_apply_apply]

theorem toC_gi (s : ℂ) (hs : s * s = -1) : toC s hs RH.AlphaDigits.gi = s := by
  rw [toC_apply]; simp [RH.AlphaDigits.gi]

theorem zeta12_pow_nine : zeta12 ^ 9 = -I := by
  rw [show 9 = 6 + 3 from rfl, pow_add, zeta12_pow_six, zeta12_pow_three]; ring

theorem chi_eq_gval (m : ℕ) (c : Fin 8 → ℂ) :
    RH.ThesisCh6.Characters.chi zeta12 c m = RH.AlphaDigits.gval c (zeta12 ^ m) := by
  simp only [RH.ThesisCh6.Characters.chi, RH.AlphaDigits.gval, ← pow_mul]

/-- The character sums of an integer digit vector, `χ_m(c) = Σ c_k ζ₁₂^{m(k+1)}`. -/
noncomputable def chiZ (c : Fin 8 → ℤ) (m : ℕ) : ℂ := RH.ThesisCh6.Characters.chi zeta12 (fun k => (c k : ℂ)) m

/-- `ω = ζ₁₂⁴ = e^{2πi/3}`. -/
noncomputable def om : ℂ := zeta12 ^ 4

/-- **Item 120: the six character rows of `A`.** -/
theorem corner_rows (c : Fin 8 → ℤ) :
    ((RH.AlphaDigits.corner c 0 : ℤ) : ℂ) = chiZ c 0 ∧ ((RH.AlphaDigits.corner c 1 : ℤ) : ℂ) = chiZ c 6 ∧
      2 * ((RH.AlphaDigits.corner c 4 : ℤ) : ℂ) = chiZ c 3 + chiZ c 9 ∧
      2 * I * ((RH.AlphaDigits.corner c 5 : ℤ) : ℂ) = chiZ c 3 - chiZ c 9 ∧
      3 * ((RH.AlphaDigits.corner c 6 : ℤ) : ℂ) = chiZ c 0 + om ^ 2 * chiZ c 4 + om * chiZ c 8 ∧
      3 * ((RH.AlphaDigits.corner c 7 : ℤ) : ℂ) = chiZ c 0 + om * chiZ c 4 + om ^ 2 * chiZ c 8 := by
  set cc : Fin 8 → ℂ := fun k => (c k : ℂ) with hcc
  have hI : I * I = -1 := I_mul_I
  have hJ : (-I) * (-I) = -1 := by rw [neg_mul_neg, I_mul_I]
  have hx := map_gval (toC I hI) (fun k => ((c k : ℤ) : ℤ√(-1))) RH.AlphaDigits.gi
  have hy := map_gval (toC (-I) hJ) (fun k => ((c k : ℤ) : ℤ√(-1))) RH.AlphaDigits.gi
  rw [toC_gi, toC_apply] at hx
  rw [toC_gi, toC_apply] at hy
  simp only [map_intCast] at hx hy
  have hω3 : om ^ 3 = 1 := by
    simp only [om]; rw [← pow_mul, zeta12_pow_twelve]
  have hω : 1 + om + om ^ 2 = 0 := by
    have hp : IsPrimitiveRoot om 3 := zeta12_prim.pow_of_dvd (by norm_num) (by norm_num)
    have := hp.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using this
  have hm := RH.ThesisCh6.Characters.mod3_is_character_sum om hω3 hω cc
  have hchi : ∀ j : ℕ, RH.ThesisCh6.Characters.chi om cc j = chiZ c (4 * j) := by
    intro j; simp only [chiZ, RH.ThesisCh6.Characters.chi, om, ← pow_mul, hcc]; congr 1; ext k; ring_nf
  have hmod : ∀ j : ℕ, ((RH.AlphaDigits.mod3 c j : ℤ) : ℂ) = RH.AlphaDigits.mod3 cc j := by
    intro j; simp [RH.AlphaDigits.mod3, hcc]
  have g1 : ((RH.AlphaDigits.gval c 1 : ℤ) : ℂ) = RH.AlphaDigits.gval cc 1 := by
    simp [RH.AlphaDigits.gval, hcc]
  have gm1 : ((RH.AlphaDigits.gval c (-1) : ℤ) : ℂ) = RH.AlphaDigits.gval cc (-1) := by
    simp [RH.AlphaDigits.gval, hcc]
  have hz : ∀ m : ℕ, chiZ c m = RH.AlphaDigits.gval cc (zeta12 ^ m) := fun m => chi_eq_gval m cc
  simp only [RH.AlphaDigits.corner, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g1, hz, pow_zero]
  · rw [gm1, hz, zeta12_pow_six]
  · rw [hz, hz, zeta12_pow_three, zeta12_pow_nine, ← hx, ← hy]; ring
  · rw [hz, hz, zeta12_pow_three, zeta12_pow_nine, ← hx, ← hy]; ring
  · rw [hmod, hm.1, hchi, hchi, hchi]
  · rw [hmod, hm.2, hchi, hchi, hchi]

/-- **The derivative rows are the confluent characters `m = 0, 6`.** -/
theorem derivative_rows (c : Fin 8 → ℤ) :
    ((RH.AlphaDigits.corner c 2 : ℤ) : ℂ) = ∑ k : Fin 8, ((k.val + 1 : ℕ) : ℂ) * c k ∧
      ((RH.AlphaDigits.corner c 3 : ℤ) : ℂ) = -∑ k : Fin 8, ((k.val + 1 : ℕ) : ℂ) * c k * zeta12 ^ (6 * (k.val + 1)) := by
  simp only [RH.AlphaDigits.corner, Matrix.cons_val, RH.AlphaDigits.gder]
  refine ⟨by push_cast; simp, ?_⟩
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_mul, zeta12_pow_six, pow_succ]
  ring

/-! ## 3. The discriminant form `(ℤ/12, x²/24)` -/

/-- `q(x) = x²/24`, on representatives. -/
def q (x : ℤ) : ℚ := (x : ℚ) ^ 2 / 24

/-- The other refinement `q′(x) = x(x + 12)/24`. -/
def q' (x : ℤ) : ℚ := (x : ℚ) * (x + 12) / 24

/-- `q` is well defined on `ℤ/12` (mod 1). -/
theorem q_well_defined (x : ℤ) : q (x + 12) - q x = ((x + 6 : ℤ) : ℚ) := by
  simp only [q]; push_cast; ring

theorem q'_well_defined (x : ℤ) : q' (x + 12) - q' x = ((x + 12 : ℤ) : ℚ) := by
  simp only [q']; push_cast; ring

/-- The bilinear form of `q` is `xy/12`. -/
theorem q_bilinear (x y : ℤ) : q (x + y) - q x - q y = (x : ℚ) * y / 12 := by
  simp only [q]; push_cast; ring

/-- **The same bilinear form** for `q′`: the `S`-matrix does not choose between the two. -/
theorem q'_bilinear (x y : ℤ) : q' (x + y) - q' x - q' y = (x : ℚ) * y / 12 := by
  simp only [q']; push_cast; ring

/-- The Gram matrix of `A₃ = D₃` (FCC). -/
def A3 : Matrix (Fin 3) (Fin 3) ℚ := !![2, -1, 0; -1, 2, -1; 0, -1, 2]

def A3inv : Matrix (Fin 3) (Fin 3) ℚ := !![3/4, 1/2, 1/4; 1/2, 1, 1/2; 1/4, 1/2, 3/4]

/-- The Gram matrix of `A₂(−1)`. -/
def A2m : Matrix (Fin 2) (Fin 2) ℚ := !![-2, 1; 1, -2]

def A2minv : Matrix (Fin 2) (Fin 2) ℚ := !![-2/3, -1/3; -1/3, -2/3]

/-- `det A₃ = 4`, `A₃⁻¹` with `(A₃⁻¹)₀₀ = 3/4`: the dual vector `v = A₃⁻¹e₀` has order 4 mod `A₃` (`4v ∈ ℤ³`, `2v ∉`),
so `A₃*/A₃ ≅ ℤ/4` with `q(nv) = n²·(3/4)/2`. -/
theorem A3_data : A3.det = 4 ∧ A3 * A3inv = 1 ∧ A3inv 0 0 = 3 / 4 ∧
    (∀ i, ∃ n : ℤ, 4 * A3inv i 0 = n) ∧ ¬ (∃ n : ℤ, 2 * A3inv 0 0 = n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [A3, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_fin_const]
    norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A3, A3inv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [A3inv]
  · intro i; fin_cases i
    · exact ⟨3, by norm_num [A3inv]⟩
    · exact ⟨2, by norm_num [A3inv]⟩
    · exact ⟨1, by norm_num [A3inv]⟩
  · rintro ⟨n, hn⟩
    simp [A3inv] at hn
    have : (2 * n : ℚ) = 3 := by linarith
    have h : (2 * n : ℤ) = 3 := by exact_mod_cast this
    omega

/-- `det A₂(−1) = 3`, `(A₂(−1)⁻¹)₀₀ = −2/3`: `A₂(−1)*/A₂(−1) ≅ ℤ/3` with `q(nv) = n²·(−2/3)/2`. -/
theorem A2m_data : A2m.det = 3 ∧ A2m * A2minv = 1 ∧ A2minv 0 0 = -2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [A2m, Matrix.det_fin_two_of]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A2m, A2minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [A2minv]

/-- `ℤ/4 × ℤ/3 ≅ ℤ/12`, `(a, b) ↦ 3a + 4b`. -/
theorem crt_bijective : Function.Bijective fun p : ZMod 4 × ZMod 3 => (3 * (p.1.val : ZMod 12) + 4 * (p.2.val : ZMod 12)) := by
  decide

/-- **Item 139: `(ℤ/12, x²/24) = disc A₃ ⊕ disc A₂(−1)`**: `q(3a + 4b)` is `q_{A₃}(a) + q_{A₂(−1)}(b)` up to the integer
`ab + b²`. -/
theorem q_splits (a b : ℤ) :
    q (3 * a + 4 * b) = (a : ℚ) ^ 2 * A3inv 0 0 / 2 + (b : ℚ) ^ 2 * A2minv 0 0 / 2 + ((a * b + b ^ 2 : ℤ) : ℚ) := by
  simp only [q, A3inv, A2minv]; simp; push_cast; ring

/-- **Item 140: `q′ = disc⟨−4⟩ ⊕ disc A₂(−1)`**: `⟨−4⟩*/⟨−4⟩ = ℤ/4` with `q(n/4) = −n²/8`, and `q′(3a + 4b)` is
`−a²/8 − b²/3` up to the integer `a(a + 3)/2 + ab + b² + 2b`. -/
theorem q'_splits (a b : ℤ) :
    q' (3 * a + 4 * b) = -(a : ℚ) ^ 2 / 8 + (b : ℚ) ^ 2 * A2minv 0 0 / 2 +
      (((a * (a + 3)) / 2 + a * b + b ^ 2 + 2 * b : ℤ) : ℚ) := by
  have he : (a * (a + 3)) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one a with h | h <;>
      simp [Int.mul_emod, Int.add_emod, h]
  have hd : (((a * (a + 3)) / 2 : ℤ) : ℚ) = (a : ℚ) * (a + 3) / 2 := by
    rw [Int.cast_div (Int.dvd_of_emod_eq_zero he) (by norm_num)]; push_cast; ring
  simp only [q', A2minv]; simp; push_cast; rw [hd]; ring

/-- **The values of `q`**: `0, 3/8, 1/2, 3/8` on `⟨3⟩ = ℤ/4`, `0, 2/3, 2/3` on `⟨4⟩ = ℤ/3`; `b(3, 4) = 1`. -/
theorem q_values :
    Int.fract (q 3) = 3 / 8 ∧ Int.fract (q 6) = 1 / 2 ∧ Int.fract (q 9) = 3 / 8 ∧
      Int.fract (q 4) = 2 / 3 ∧ Int.fract (q 8) = 2 / 3 ∧ (3 : ℚ) * 4 / 12 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩ <;> rw [Int.fract_eq_iff]
  · exact ⟨by norm_num, by norm_num, 0, by norm_num [q]⟩
  · exact ⟨by norm_num, by norm_num, 1, by norm_num [q]⟩
  · exact ⟨by norm_num, by norm_num, 3, by norm_num [q]⟩
  · exact ⟨by norm_num, by norm_num, 0, by norm_num [q]⟩
  · exact ⟨by norm_num, by norm_num, 2, by norm_num [q]⟩

/-! ## 4. The Gauss sums -/

/-- `ζ₂₄ = e^{2πi/24}`. -/
noncomputable def zeta24 : ℂ := cexp (2 * π * I / 24)

theorem zeta24_pow (n : ℕ) : zeta24 ^ n = cexp (n * π / 12 * I) := by
  rw [zeta24, ← Complex.exp_nat_mul]; congr 1; ring

theorem zeta24_pow_mod (n : ℕ) : zeta24 ^ n = zeta24 ^ (n % 24) := by
  have h24 : zeta24 ^ 24 = 1 := by
    rw [zeta24_pow]; push_cast
    rw [show (24 : ℂ) * π / 12 * I = 2 * π * I by ring, Complex.exp_two_pi_mul_I]
  conv_lhs => rw [← Nat.div_add_mod n 24, pow_add, pow_mul, h24, one_pow, one_mul]

theorem zeta24_twelve : zeta24 ^ 12 = -1 := by
  rw [zeta24_pow]; push_cast
  rw [show (12 : ℂ) * π / 12 * I = π * I by ring, Complex.exp_pi_mul_I]

theorem zeta24_six : zeta24 ^ 6 = I := by
  rw [zeta24_pow, Complex.exp_mul_I]; push_cast
  rw [show (6 : ℂ) * π / 12 = ((π / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

theorem zeta24_four : zeta24 ^ 4 = 1 / 2 + (√3 / 2 : ℝ) * I := by
  rw [zeta24_pow, Complex.exp_mul_I]; push_cast
  rw [show (4 : ℂ) * π / 12 = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring

/-- `ζ₂₄⁸ − ζ₂₄⁴ + 1 = 0` (the 24th cyclotomic polynomial). -/
theorem zeta24_cyc : zeta24 ^ 8 - zeta24 ^ 4 + 1 = 0 := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  rw [show zeta24 ^ 8 = (zeta24 ^ 4) ^ 2 by ring, zeta24_four]
  push_cast
  linear_combination (I ^ 2 / 4) * h3 + (3 / 4) * I_sq

/-- `Σ_{x ∈ ℤ/12} e(x²/24)`. -/
noncomputable def gauss : ℂ := ∑ x : ZMod 12, zeta24 ^ (x.val ^ 2)

/-- `Σ_{x ∈ ℤ/12} e(x(x + 12)/24)`. -/
noncomputable def gauss' : ℂ := ∑ x : ZMod 12, zeta24 ^ (x.val * (x.val + 12))

theorem gauss_eq : gauss = 4 * zeta24 + 2 * zeta24 ^ 9 := by
  have hs : gauss = ∑ j ∈ Finset.range 12, zeta24 ^ (j ^ 2) := Fin.sum_univ_eq_sum_range (fun j => zeta24 ^ (j ^ 2)) 12
  rw [hs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [zeta24_pow_mod 25, zeta24_pow_mod 36, zeta24_pow_mod 49, zeta24_pow_mod 64, zeta24_pow_mod 81,
    zeta24_pow_mod 100, zeta24_pow_mod 121]
  norm_num
  have h16 : zeta24 ^ 16 = zeta24 ^ 12 * zeta24 ^ 4 := by ring
  rw [h16, zeta24_twelve]
  ring

theorem gauss'_eq : gauss' = -(4 * zeta24 + 2 * zeta24 ^ 9) := by
  have hs : gauss' = ∑ j ∈ Finset.range 12, zeta24 ^ (j * (j + 12)) :=
    Fin.sum_univ_eq_sum_range (fun j => zeta24 ^ (j * (j + 12))) 12
  rw [hs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [zeta24_pow_mod 28, zeta24_pow_mod 45, zeta24_pow_mod 64, zeta24_pow_mod 85, zeta24_pow_mod 108,
    zeta24_pow_mod 133, zeta24_pow_mod 160, zeta24_pow_mod 189, zeta24_pow_mod 220, zeta24_pow_mod 253]
  norm_num
  have h13 : zeta24 ^ 13 = zeta24 ^ 12 * zeta24 := by ring
  have h16 : zeta24 ^ 16 = zeta24 ^ 12 * zeta24 ^ 4 := by ring
  have h21 : zeta24 ^ 21 = zeta24 ^ 12 * zeta24 ^ 9 := by ring
  rw [h13, h16, h21, zeta24_twelve]
  ring

/-- `G² = 12i`. -/
theorem gauss_sq : gauss ^ 2 = 12 * I := by
  rw [gauss_eq, ← zeta24_six]
  linear_combination (16 * zeta24 ^ 2 + 4 * zeta24 ^ 6 * (zeta24 ^ 12 + 1) * 0) * zeta24_cyc +
    (4 * zeta24 ^ 6) * (zeta24_twelve)

theorem gauss_re_pos : 0 < gauss.re := by
  rw [gauss_eq]
  have h1 : zeta24 = cexp (((π / 12 : ℝ) : ℂ) * I) := by
    rw [zeta24]; congr 1; push_cast; ring
  have h9 : zeta24 ^ 9 = cexp (((3 * π / 4 : ℝ) : ℂ) * I) := by
    rw [zeta24_pow]; congr 1; push_cast; ring
  rw [h9, h1]
  simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  norm_num
  have hc : Real.cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hlt : Real.cos (π / 4) < Real.cos (π / 12) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_four] at hlt
  rw [hc]
  have : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- **The Gauss sum of `(ℤ/12, x²/24)`** is `√6(1 + i) = √12·e(1/8)`: `|G|² = 12`, argument `2π/8`, signature `1 mod 8`. -/
theorem gauss_sum : gauss = (√6 : ℝ) * (1 + I) ∧ Complex.normSq gauss = 12 := by
  have hsq := gauss_sq
  have hre := gauss_re_pos
  set a := gauss.re
  set b := gauss.im
  have hG : gauss = a + b * I := (Complex.re_add_im gauss).symm
  have h1 : a ^ 2 - b ^ 2 = 0 ∧ 2 * a * b = 12 := by
    rw [hG] at hsq
    have hr := congrArg Complex.re hsq
    have hi := congrArg Complex.im hsq
    simp [sq, Complex.mul_re, Complex.mul_im] at hr hi
    constructor <;> nlinarith
  have hb : b = a := by
    have hbpos : 0 < b := by nlinarith
    nlinarith [h1.1]
  have ha : a = √6 := by
    have h6 : a ^ 2 = 6 := by rw [hb] at h1; nlinarith [h1.2]
    rw [← Real.sqrt_sq hre.le, h6]
  refine ⟨?_, ?_⟩
  · rw [hG, hb, ha]; ring
  · rw [Complex.normSq_apply]
    change a * a + b * b = 12
    have := h1.2
    rw [hb] at this ⊢
    nlinarith

/-- **The Gauss sum of `q′`** is `−√6(1 + i) = √12·e(5/8)`: signature `5 mod 8`. -/
theorem gauss_sum' : gauss' = -((√6 : ℝ) * (1 + I)) := by
  rw [gauss'_eq, ← gauss_eq, gauss_sum.1]

/-! ## 5. The η line -/

/-- The two negations: of the `ℤ/4` factor, `x ↦ 7x`; of the `ℤ/3` factor, `x ↦ 5x` (on `3a + 4b`). -/
theorem negations (a : ZMod 4) (b : ZMod 3) :
    7 * (3 * (a.val : ZMod 12) + 4 * (b.val : ZMod 12)) = 3 * ((-a).val : ZMod 12) + 4 * (b.val : ZMod 12) ∧
      5 * (3 * (a.val : ZMod 12) + 4 * (b.val : ZMod 12)) = 3 * (a.val : ZMod 12) + 4 * ((-b).val : ZMod 12) := by
  revert a b; decide

/-- `W` commutes with the two negations (`u² = 1` in `(ℤ/12)ˣ`). -/
theorem W_units (m k : ZMod 12) : W (7 * m) (7 * k) = W m k ∧ W (5 * m) (5 * k) = W m k := by
  have h7 : 7 * m * (7 * k) = m * k := by ring_nf; rw [show (49 : ZMod 12) = 1 by decide]; ring
  have h5 : 5 * m * (5 * k) = m * k := by ring_nf; rw [show (25 : ZMod 12) = 1 by decide]; ring
  simp [W, h7, h5]

/-- `q(7x) − q(x)`, `q(5x) − q(x)` are integers: `ρ(T)` commutes with the negations. -/
theorem q_units (x : ℤ) : q (7 * x) - q x = ((2 * x ^ 2 : ℤ) : ℚ) ∧ q (5 * x) - q x = ((x ^ 2 : ℤ) : ℚ) := by
  simp only [q]; push_cast; constructor <;> ring

/-- The Kronecker vector `v_η = (12/n)`. -/
def vEta (x : ZMod 12) : ℤ := if x = 1 ∨ x = 11 then 1 else if x = 5 ∨ x = 7 then -1 else 0

theorem vEta_vals : vEta 0 = 0 ∧ vEta 1 = 1 ∧ vEta 2 = 0 ∧ vEta 3 = 0 ∧ vEta 4 = 0 ∧ vEta 5 = -1 ∧ vEta 6 = 0 ∧
    vEta 7 = -1 ∧ vEta 8 = 0 ∧ vEta 9 = 0 ∧ vEta 10 = 0 ∧ vEta 11 = 1 := by decide

theorem e12_vals : e12 0 = 1 ∧ e12 1 = zeta12 ∧ e12 2 = zeta12 ^ 2 ∧ e12 3 = zeta12 ^ 3 ∧ e12 4 = zeta12 ^ 4 ∧
    e12 5 = zeta12 ^ 5 ∧ e12 6 = zeta12 ^ 6 ∧ e12 7 = zeta12 ^ 7 ∧ e12 8 = zeta12 ^ 8 ∧ e12 9 = zeta12 ^ 9 ∧
    e12 10 = zeta12 ^ 10 ∧ e12 11 = zeta12 ^ 11 := by
  have h : ∀ k : ℕ, k < 12 → e12 (k : ZMod 12) = zeta12 ^ k := fun k hk => by
    rw [e12, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h 0 (by norm_num)
  · simpa using h 1 (by norm_num)
  all_goals first
    | exact_mod_cast h 2 (by norm_num) | exact_mod_cast h 3 (by norm_num) | exact_mod_cast h 4 (by norm_num)
    | exact_mod_cast h 5 (by norm_num) | exact_mod_cast h 6 (by norm_num) | exact_mod_cast h 7 (by norm_num)
    | exact_mod_cast h 8 (by norm_num) | exact_mod_cast h 9 (by norm_num) | exact_mod_cast h 10 (by norm_num)
    | exact_mod_cast h 11 (by norm_num)

/-- **The η line**: a function odd under both negations is a multiple of `v_η`. -/
theorem eta_line (f : ZMod 12 → ℂ) (h7 : ∀ x, f (7 * x) = -f x) (h5 : ∀ x, f (5 * x) = -f x) :
    f = fun x => f 1 * (vEta x : ℂ) := by
  have z0 : f 0 = 0 := by have := h7 0; simp at this; linear_combination this / 2
  have z6 : f 6 = 0 := by
    have := h7 6; rw [show (7 : ZMod 12) * 6 = 6 by decide] at this; linear_combination this / 2
  have z3 : f 3 = 0 := by
    have := h5 3; rw [show (5 : ZMod 12) * 3 = 3 by decide] at this; linear_combination this / 2
  have z9 : f 9 = 0 := by
    have := h5 9; rw [show (5 : ZMod 12) * 9 = 9 by decide] at this; linear_combination this / 2
  have z4 : f 4 = 0 := by
    have := h7 4; rw [show (7 : ZMod 12) * 4 = 4 by decide] at this; linear_combination this / 2
  have z8 : f 8 = 0 := by
    have := h7 8; rw [show (7 : ZMod 12) * 8 = 8 by decide] at this; linear_combination this / 2
  have z2 : f 2 = 0 := by
    have := h7 2; rw [show (7 : ZMod 12) * 2 = 2 by decide] at this; linear_combination this / 2
  have z10 : f 10 = 0 := by
    have := h7 10; rw [show (7 : ZMod 12) * 10 = 10 by decide] at this; linear_combination this / 2
  have f5 : f 5 = -f 1 := by have := h5 1; rwa [mul_one] at this
  have f7 : f 7 = -f 1 := by have := h7 1; rwa [mul_one] at this
  have f11 : f 11 = f 1 := by
    have := h7 5; rw [show (7 : ZMod 12) * 5 = 11 by decide, f5] at this; linear_combination this
  funext x
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := vEta_vals
  have hx : ∀ x : ZMod 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨
      x = 10 ∨ x = 11 := by decide
  rcases hx x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, z0, z2, z3, z4, z6, z8, z9, z10, f5, f7, f11]

theorem vEta_odd : (∀ x, vEta (7 * x) = -vEta x) ∧ ∀ x, vEta (5 * x) = -vEta x := by
  constructor <;> decide

/-- **`ρ(T)` on `v_η`**: `x² ≡ 1 (mod 24)` on the support of `v_η`, so `e(q(x))v_η(x) = e(1/24)v_η(x)`. -/
theorem T_on_eta (x : ZMod 12) : zeta24 ^ (x.val ^ 2) * (vEta x : ℂ) = zeta24 * (vEta x : ℂ) := by
  by_cases h : vEta x = 0
  · simp [h]
  · have key : ∀ y : ZMod 12, vEta y ≠ 0 → y.val ^ 2 % 24 = 1 := by decide
    rw [zeta24_pow_mod, key x h, pow_one]

/-- `ζ₁₂ + ζ₁₂⁻¹ = √3`, with `ζ₁₂¹¹ = ζ₁₂⁻¹`. -/
theorem zeta12_cos : zeta12 + zeta12 ^ 11 = (√3 : ℝ) := by
  have h1 : zeta12 = cexp (((π / 6 : ℝ) : ℂ) * I) := by rw [zeta12]; congr 1; push_cast; ring
  have h11 : zeta12 ^ 11 = cexp (((-(π / 6) : ℝ) : ℂ) * I) := by
    rw [zeta12, ← Complex.exp_nat_mul, show (-(π / 6) : ℝ) = π / 6 * 11 - 2 * π by ring]
    rw [show (((π / 6 * 11 - 2 * π : ℝ) : ℂ) * I) = ((11 : ℕ) : ℂ) * (2 * π * I / 12) - 2 * π * I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [h11, h1, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six]
  push_cast; ring

/-- **`W v_η = 2√3·v_η = √12·v_η`**: `Σ_x ζ₁₂^{−xy}(12/x) = (12/y)·τ` with `τ = ζ + ζ¹¹ − ζ⁵ − ζ⁷ = 2√3`; so
`ρ(S) = e(−1/8)W/√12` acts on `v_η` by `e(−1/8)`. -/
theorem W_on_eta (y : ZMod 12) :
    ∑ x : ZMod 12, W y x * (vEta x : ℂ) = 2 * (√3 : ℝ) * (vEta y : ℂ) ∧ (2 * √3 : ℝ) = √12 := by
  refine ⟨?_, ?_⟩
  · have hτ : zeta12 + zeta12 ^ 11 - zeta12 ^ 5 - zeta12 ^ 7 = 2 * (√3 : ℝ) := by
      have h5 : zeta12 ^ 5 = -zeta12 ^ 11 := by
        have : zeta12 ^ 11 = zeta12 ^ 6 * zeta12 ^ 5 := by ring
        rw [this, zeta12_pow_six]; ring
      have h7 : zeta12 ^ 7 = -zeta12 := by
        rw [show zeta12 ^ 7 = zeta12 ^ 6 * zeta12 by ring, zeta12_pow_six]; ring
      rw [h5, h7]; linear_combination 2 * zeta12_cos
    rw [← hτ]
    have key : ∀ y n : ZMod 12, ∑ x ∈ Finset.univ.filter (fun x => -(y * x) = n), vEta x = vEta y * vEta n := by
      decide
    have h1 : ∑ x : ZMod 12, W y x * (vEta x : ℂ) =
        ∑ n : ZMod 12, ((∑ x ∈ Finset.univ.filter (fun x => -(y * x) = n), vEta x : ℤ) : ℂ) * e12 n := by
      simp only [W, of_apply]
      rw [← Finset.sum_fiberwise Finset.univ (fun x => -(y * x)) (fun x => e12 (-(y * x)) * (vEta x : ℂ))]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]; ring
    have hτs : ∑ n : ZMod 12, (vEta n : ℂ) * e12 n = zeta12 + zeta12 ^ 11 - zeta12 ^ 5 - zeta12 ^ 7 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({1, 5, 7, 11} : Finset (ZMod 12)))]
      · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        obtain ⟨-, t1, -, -, -, t5, -, t7, -, -, -, t11⟩ := vEta_vals
        obtain ⟨-, e1, -, -, -, e5, -, e7, -, -, -, e11⟩ := e12_vals
        simp only [t1, t5, t7, t11, e1, e5, e7, e11]; push_cast; ring
      · intro x _ hx
        have : vEta x = 0 := by revert x; decide
        simp [this]
    rw [h1, ← hτs]
    simp_rw [key]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  · rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The orbits of `(ℤ/12)ˣ = {1, 5, 7, 11}` on `ℤ/12`: `{0}, {6}, {3, 9}` (fixed by `5`), `{4, 8}`, `{2, 10}` (fixed by `7`),
and one free orbit `{1, 5, 7, 11}`: so the joint eigenspaces of the two negations have dimensions `6` (even, even), `3`
(even on `ℤ/4`, odd on `ℤ/3`), `2` (odd, even), `1` (odd, odd: the η line). -/
theorem orbits :
    (5 : ZMod 12) * 3 = 3 ∧ (5 : ZMod 12) * 9 = 9 ∧ (7 : ZMod 12) * 4 = 4 ∧ (7 : ZMod 12) * 8 = 8 ∧
      (7 : ZMod 12) * 2 = 2 ∧ (7 : ZMod 12) * 10 = 10 ∧ (7 : ZMod 12) * 3 = 9 ∧ (5 : ZMod 12) * 4 = 8 ∧
      (5 : ZMod 12) * 2 = 10 ∧ (5 : ZMod 12) * 1 = 5 ∧ (7 : ZMod 12) * 1 = 7 ∧ (5 : ZMod 12) * 7 = 11 := by
  decide

end RH.ThesisCh6.Weil
