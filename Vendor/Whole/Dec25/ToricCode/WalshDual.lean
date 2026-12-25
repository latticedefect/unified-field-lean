import Vendor.Whole.Dec12.OpenaiErh.CodeTensor

/-!
# The code transform carries a linear code to its orthogonal code

The tree's tensor code `RH.OpenAIERH.Tensor.code K n (a, x) = (−1)^{a·x}` is OpenAI's tensor power of the hole, the
character table of `ℤ/2` (the Hadamard gate, unnormalised) on every one of `n` bits, and `walsh` is its transform. Both
are stated on the cube `Fin n → Fin 2`. Here they are carried to the words `ι → ZMod 2` on any finite set `ι` of bits,
such as the edges of a lattice, and applied to linear codes.

**The join with the tree**, for every enumeration `e : ι ≃ Fin n` of the bits:
- `codeOn_eq_code`, `codeOn_eq_tpow`: `codeOn` is the tree's `code`, hence the tensor power of the hole
  (`code_eq_tpow`).
- `walshOn_eq_walsh`: `walshOn` is the tree's `walsh`.
- `walshOn_walshOn`: the transform applied twice is multiplication by `2^{|ι|}`; this is the tree's `walsh_walsh`.

**The transform of a linear code** `C`, with `perp C` the words orthogonal to all of `C`:
- `walshOn_indicator`: the transform of the indicator of `C` is `|C|` times the indicator of `perp C`.
- `walshOn_indicator_perp`: the transform of the indicator of `perp C`, times `|C|`, is `2^{|ι|}` times the indicator of
  `C`. It comes from the line before and `walshOn_walshOn`, with no separation argument.
- `card_mul_card_perp`, `perp_perp`: `|C| · |perp C| = 2^{|ι|}` and `perp (perp C) = C`, read off over `ℚ`.

Why it is here: it is the step that lets the tensor code act on the words of a lattice's edges. In the toric code the
transform exchanges the code's two sides, a linear code and its orthogonal code.

The same Fourier analysis is in ym_gap's `YMGap/Z2Poisson.lean`, over `ℝ` and for a matrix `M`: its `hat` is
`walshOn ℝ`, and its `char_sum` (the characters of `ker Mᵀ` summed) is the direction `walshOn_indicator_perp`, obtained
here from `walsh_walsh`. For a code given by the rows of a matrix, the dimension form of `card_mul_card_perp` is
`RH.PrimeLadder.finrank_ker_eq`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open RH.OpenAIERH.Tensor OAI.NumberTheory.Transcendence.Tensor

variable {ι : Type} [Fintype ι]

/-! ## 1. The tensor code on the words of any finite set of bits -/

/-- The code tensor on the words `ι → ZMod 2`: `(−1)^{a·x}`. -/
def codeOn (K : Type) [Field K] (a x : ι → ZMod 2) : K := (-1) ^ (∑ i, (a i).val * (x i).val)

/-- A word as a point of the cube, by an enumeration of the bits (`ZMod 2` is `Fin 2`). -/
def toCube {n : ℕ} (e : ι ≃ Fin n) (c : ι → ZMod 2) : Cube n := fun i => c (e.symm i)

/-- The words on `ι` are the points of the cube. -/
def toCubeEquiv {n : ℕ} (e : ι ≃ Fin n) : (ι → ZMod 2) ≃ Cube n where
  toFun := toCube e
  invFun z := fun i => z (e i)
  left_inv c := by funext i; exact congrArg c (e.symm_apply_apply i)
  right_inv z := by funext i; exact congrArg z (e.apply_symm_apply i)

/-- `codeOn` is the tree's tensor code, by any enumeration of the bits. -/
theorem codeOn_eq_code (K : Type) [Field K] {n : ℕ} (e : ι ≃ Fin n) (a x : ι → ZMod 2) :
    codeOn K a x = code K n (toCube e a, toCube e x) := by
  unfold codeOn code
  congr 1
  exact (e.symm.sum_comp (fun i => (a i).val * (x i).val)).symm

/-- `codeOn` is OpenAI's tensor power of the hole, one hole per bit. -/
theorem codeOn_eq_tpow (K : Type) [Field K] {n : ℕ} (e : ι ≃ Fin n) (a x : ι → ZMod 2) :
    codeOn K a x = tpow (hole K) n (fun i => (toCube e a i, toCube e x i)) := by
  rw [codeOn_eq_code K e, code_eq_tpow]

/-- `codeOn` is the sign of the dot product in `ZMod 2`. -/
theorem codeOn_eq_ite (K : Type) [Field K] (a x : ι → ZMod 2) :
    codeOn K a x = if ∑ i, a i * x i = 0 then 1 else -1 := by
  have h : ((∑ i, (a i).val * (x i).val : ℕ) : ZMod 2) = ∑ i, a i * x i := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← h, codeOn]
  split_ifs with h0
  · exact ((ZMod.natCast_eq_zero_iff_even).1 h0).neg_one_pow
  · exact (Nat.not_even_iff_odd.1 fun he => h0 ((ZMod.natCast_eq_zero_iff_even).2 he)).neg_one_pow

/-- `codeOn` is a character in its first word. -/
theorem codeOn_add_left (K : Type) [Field K] (a b x : ι → ZMod 2) :
    codeOn K (a + b) x = codeOn K a x * codeOn K b x := by
  have h : ∑ i, (a + b) i * x i = ∑ i, a i * x i + ∑ i, b i * x i := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [codeOn_eq_ite, codeOn_eq_ite, codeOn_eq_ite, h]
  generalize ∑ i, a i * x i = s
  generalize ∑ i, b i * x i = t
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases h01 s with rfl | rfl <;> rcases h01 t with rfl | rfl <;> simp [h11]

/-- The words orthogonal to every word of `C`. -/
def perp (C : Submodule (ZMod 2) (ι → ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {y | ∀ x ∈ C, ∑ i, x i * y i = 0}
  zero_mem' := fun x _ => by simp
  add_mem' := fun {y z} hy hz x hx => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy x hx, hz x hx, add_zero]
  smul_mem' := fun c y hy x hx => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hy x hx, mul_zero]

theorem mem_perp {C : Submodule (ZMod 2) (ι → ZMod 2)} {y : ι → ZMod 2} :
    y ∈ perp C ↔ ∀ x ∈ C, ∑ i, x i * y i = 0 := Iff.rfl

variable [DecidableEq ι]

/-- The code transform of a function of the words. -/
def walshOn (K : Type) [Field K] (T : (ι → ZMod 2) → K) (y : ι → ZMod 2) : K := ∑ x, T x * codeOn K x y

/-- `walshOn` is the tree's code transform, by any enumeration of the bits. -/
theorem walshOn_eq_walsh (K : Type) [Field K] {n : ℕ} (e : ι ≃ Fin n) (T : (ι → ZMod 2) → K) (y : ι → ZMod 2) :
    walshOn K T y = walsh K (fun z : Cube n => T (fun i => z (e i))) (toCube e y) := by
  unfold walshOn walsh
  rw [← (toCubeEquiv e).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [codeOn_eq_code K e]
  exact congrArg (fun w => T w * _) ((toCubeEquiv e).symm_apply_apply x).symm

/-- The code transform applied twice is multiplication by `2^{|ι|}`: the tree's `walsh_walsh`. -/
theorem walshOn_walshOn (K : Type) [Field K] (T : (ι → ZMod 2) → K) :
    walshOn K (walshOn K T) = (2 ^ Fintype.card ι : K) • T := by
  funext y
  let e := Fintype.equivFin ι
  have h : (fun z : Cube (Fintype.card ι) => walshOn K T (fun i => z (e i))) =
      walsh K (fun z : Cube (Fintype.card ι) => T (fun i => z (e i))) := by
    funext z
    exact (walshOn_eq_walsh K e T ((toCubeEquiv e).symm z)).trans
      (congrArg (walsh K (fun z : Cube (Fintype.card ι) => T (fun i => z (e i)))) ((toCubeEquiv e).apply_symm_apply z))
  rw [walshOn_eq_walsh K e, h, walsh_walsh]
  exact congrArg (fun w => (2 ^ Fintype.card ι : K) • T w) ((toCubeEquiv e).symm_apply_apply y)

/-! ## 2. The transform of a linear code -/

open Classical in
/-- **The code transform carries a linear code to its orthogonal code.** On `perp C` every term is `1`; off it, translation
by a word of `C` with sign `−1` turns the sum into its negative. -/
theorem walshOn_indicator (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (C : Submodule (ZMod 2) (ι → ZMod 2))
    (y : ι → ZMod 2) :
    walshOn K (fun x => if x ∈ C then 1 else 0) y = if y ∈ perp C then (Nat.card C : K) else 0 := by
  have hS : walshOn K (fun x => if x ∈ C then 1 else 0) y = ∑ x : C, codeOn K (x : ι → ZMod 2) y := by
    simp only [walshOn, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun x => by simp) _
  rw [hS]
  split_ifs with hy
  · rw [Finset.sum_congr rfl fun (x : C) _ => (codeOn_eq_ite K (x : ι → ZMod 2) y).trans (if_pos (hy x x.2))]
    simp [Nat.card_eq_fintype_card]
  · obtain ⟨x₀, hx₀, hne⟩ : ∃ x ∈ C, ∑ i, x i * y i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy hcon
    have hs : codeOn K x₀ y = -1 := by rw [codeOn_eq_ite, if_neg hne]
    have hshift : ∑ x : C, codeOn K ((x + ⟨x₀, hx₀⟩ : C) : ι → ZMod 2) y = ∑ x : C, codeOn K (x : ι → ZMod 2) y :=
      Fintype.sum_equiv (Equiv.addRight (⟨x₀, hx₀⟩ : C)) _ _ fun _ => rfl
    simp only [Submodule.coe_add, codeOn_add_left, hs, mul_neg, mul_one, Finset.sum_neg_distrib] at hshift
    have h0 : (2 : K) * ∑ x : C, codeOn K (x : ι → ZMod 2) y = 0 := by linear_combination -hshift
    exact (mul_eq_zero.1 h0).resolve_left h2

open Classical in
/-- And back: the transform of the orthogonal code is the code, from `walshOn_walshOn`. -/
theorem walshOn_indicator_perp (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (C : Submodule (ZMod 2) (ι → ZMod 2))
    (y : ι → ZMod 2) :
    (Nat.card C : K) * walshOn K (fun x => if x ∈ perp C then 1 else 0) y =
      if y ∈ C then (2 : K) ^ Fintype.card ι else 0 := by
  have h := congrFun (walshOn_walshOn K (fun x => if x ∈ C then (1 : K) else 0)) y
  rw [funext (walshOn_indicator K h2 C)] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [← h]
  simp only [walshOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- A code and its orthogonal code have `2^{|ι|}` pairs of words: the line above at `y = 0`, over `ℚ`. -/
theorem card_mul_card_perp (C : Submodule (ZMod 2) (ι → ZMod 2)) :
    Nat.card C * Nat.card (perp C) = 2 ^ Fintype.card ι := by
  classical
  have h := walshOn_indicator_perp ℚ two_ne_zero C 0
  rw [walshOn_indicator ℚ two_ne_zero, if_pos (zero_mem _), if_pos (zero_mem _)] at h
  exact_mod_cast h

/-- The orthogonal code of the orthogonal code is the code. -/
theorem perp_perp (C : Submodule (ZMod 2) (ι → ZMod 2)) : perp (perp C) = C := by
  classical
  ext y
  have h := walshOn_indicator_perp ℚ two_ne_zero C y
  rw [walshOn_indicator ℚ two_ne_zero] at h
  have hc : (Nat.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hp : (Nat.card (perp C) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : (2 : ℚ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases h1 : y ∈ perp (perp C) <;> by_cases h3 : y ∈ C <;> simp_all

end RH.ToricCode
