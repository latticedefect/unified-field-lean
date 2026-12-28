import Vendor.Whole.Dec27.BW32Clifford.ConstructionD

/-!
# The doubling step: one proof for every rung from `ℤ²` to `BW₃₂`

Tom, 2026-12-27: "Prove the whole ladder". 2026-11-19, on the same ladder: "do you not see the other e8 pages its doubling",
"its flips/reflective double is the mechanism".

A vector of length `2^{m+1}` is two vectors of length `2^m`, its lower half and its upper half (`lo`, `hi`). The flip on
the binary digit `k` is `flipJ k : (a, b) ↦ (a + b, a − b)` on each pair of positions that differ in the digit `k`; it is the
tree's `RH.BW32Clifford.J` at every length, with `J² = 2` (`flipJ_flipJ`). The double of a lattice `L` is

  `dbl k L = {v : lo v ∈ L, hi v ∈ L, lo v − hi v ∈ J_k L}`.

**`step`**: read a vector to two binary digits, `b0 v = v mod 2` and `b1 v = ⌊v/2⌋ mod 2`, and let `InD m` be the vectors with
`b0 v ∈ RM(1, m)` and `b1 v ∈ RM(3, m)`. If `L` is `InD m` and `m ≤ 4`, then `dbl k L` is `InD (m + 1)`, for every digit `k`.
One argument covers every `m ≤ 4`:

* the flip lowers both degrees by one: `J_k (InD m)` is `b0 ∈ RM(0, m)`, `b1 ∈ RM(2, m)` (`InE`; `flipJ_fwd`, `flipJ_bwd`). Forward is the
  discrete derivative (`RH.BW32Clifford.deriv_mem`) and one carry, a product of two affine words. Backward divides `J_k d` by
  two; it uses `m ≤ 4` once, for a third digit that is not looked at (`RM(4, m)` is everything);
* Plotkin's `(u | u + v)` (`RH.CodeDescent.plotkin`) on both digits, with the new digit last (`V_halves`), turns `RM(1, m + 1)` and
  `RM(3, m + 1)` into conditions on the halves, and the difference of the halves carries a borrow, again a product of two
  affine words.

The tree had Plotkin's doubling for the codes; this is the doubling for the lattices. The identification of `InD 1, …, InD 5`
with the tree's `lam 1`, `lam 2`, `lam 3`, `bw16`, `bwD` is in `Ladder.lean`.

Source of the construction: the `|u|u + v|` form of the Barnes–Wall lattices (Forney; Conway–Sloane, SPLAG Ch. 8; Nebe–Rains–Sloane,
arXiv:math/0207186).
-/

set_option autoImplicit false

namespace RH.DoublingLadder

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent RH.RootlessRungs
open RH.BW32Clifford (RMc_mono mul_RMc_one RMc_comp_aff deriv_mem sgnZ sgnZ_add_one
  cast_sgnZ sgnZ_mul_self)

attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

variable {m : ℕ}

theorem add_self2 (a : ZMod 2) : a + a = 0 := RH.BW32Clifford.zmod2_add_self a

/-! ## 1. The two halves of a vector of length `2^{m+1}` -/

theorem two_pow_halves (m : ℕ) : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, mul_two]

/-- Position `x` of the lower half. -/
def loIx (m : ℕ) (x : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) := Fin.cast (two_pow_halves m) (Fin.castAdd (2 ^ m) x)

/-- Position `x` of the upper half: `2^m + x`. -/
def hiIx (m : ℕ) (x : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) := Fin.cast (two_pow_halves m) (Fin.natAdd (2 ^ m) x)

/-- The lower half of a vector. -/
def lo {α : Type*} (v : Fin (2 ^ (m + 1)) → α) : Fin (2 ^ m) → α := fun x => v (loIx m x)

/-- The upper half of a vector. -/
def hi {α : Type*} (v : Fin (2 ^ (m + 1)) → α) : Fin (2 ^ m) → α := fun x => v (hiIx m x)

/-- A point of the cube with a new last digit. -/
def sn (p : Fin m → ZMod 2) (s : ZMod 2) : Fin (m + 1) → ZMod 2 := Fin.snoc (α := fun _ => ZMod 2) p s

theorem sn_last (p : Fin m → ZMod 2) (s : ZMod 2) : sn p s (Fin.last m) = s := by simp [sn]

theorem sn_castSucc (p : Fin m → ZMod 2) (s : ZMod 2) (j : Fin m) : sn p s j.castSucc = p j := by simp [sn]

theorem pt_loIx (x : Fin (2 ^ m)) : pt (m + 1) (loIx m x) = sn (pt m x) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [sn_last]
    show ((x.val / 2 ^ m % 2 : ℕ) : ZMod 2) = 0
    rw [Nat.div_eq_of_lt x.isLt]
    rfl
  · rw [sn_castSucc]
    rfl

theorem pt_hiIx (x : Fin (2 ^ m)) : pt (m + 1) (hiIx m x) = sn (pt m x) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [sn_last]
    show (((2 ^ m + x.val) / 2 ^ m % 2 : ℕ) : ZMod 2) = 1
    rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt x.isLt]
    rfl
  · rw [sn_castSucc]
    show (((2 ^ m + x.val) / 2 ^ j.val % 2 : ℕ) : ZMod 2) = ((x.val / 2 ^ j.val % 2 : ℕ) : ZMod 2)
    generalize x.val = y
    have h : 2 ^ m = 2 ^ j.val * (2 * 2 ^ (m - j.val - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      have := j.isLt
      omega
    rw [h, Nat.mul_add_div (by positivity), Nat.mul_add_mod]

theorem loIx_symm (p : Fin m → ZMod 2) : loIx m ((ptEquiv m).symm p) = (ptEquiv (m + 1)).symm (sn p 0) := by
  rw [Equiv.eq_symm_apply, ptEquiv_apply, pt_loIx, ← ptEquiv_apply, Equiv.apply_symm_apply]

theorem hiIx_symm (p : Fin m → ZMod 2) : hiIx m ((ptEquiv m).symm p) = (ptEquiv (m + 1)).symm (sn p 1) := by
  rw [Equiv.eq_symm_apply, ptEquiv_apply, pt_hiIx, ← ptEquiv_apply, Equiv.apply_symm_apply]

/-! ## 2. The codes `RM(r, m)` as words of length `2^m`, at every `m` -/

/-- `RM(r, m)` as words of length `2^m`: the tree's `rowCode (monGen r m)` (`RH.BW32Clifford.W r` is `V r 5`). -/
noncomputable abbrev V (r m : ℕ) : Submodule (ZMod 2) (Fin (2 ^ m) → ZMod 2) := rowCode (monGen r m)

theorem mem_V {r : ℕ} {w : Fin (2 ^ m) → ZMod 2} : w ∈ V r m ↔ (fun p => w ((ptEquiv m).symm p)) ∈ RMc r m := by
  rw [V, mem_rowCode_monGen]
  constructor
  · rintro ⟨g, hg, rfl⟩
    convert hg using 1
    funext p
    rw [toWord_apply, ← ptEquiv_apply, Equiv.apply_symm_apply]
  · intro h
    refine ⟨_, h, ?_⟩
    funext x
    rw [toWord_apply, ← ptEquiv_apply, Equiv.symm_apply_apply]

theorem V_mono {r s : ℕ} (h : r ≤ s) : V r m ≤ V s m := fun _ hw => mem_V.2 (RMc_mono h (mem_V.1 hw))

/-- A product with a word of `RM(1, m)` is in the next code. -/
theorem V_mul {r : ℕ} {w ℓ : Fin (2 ^ m) → ZMod 2} (hw : w ∈ V r m) (hℓ : ℓ ∈ V 1 m) :
    (fun x => w x * ℓ x) ∈ V (r + 1) m :=
  mem_V.2 (mul_RMc_one (mem_V.1 hw) (mem_V.1 hℓ))

/-- The position that differs from `x` in the digit `k`. -/
noncomputable def nb (k : Fin m) (x : Fin (2 ^ m)) : Fin (2 ^ m) :=
  (ptEquiv m).symm (ptEquiv m x + Pi.single k 1)

theorem pt_nb (k : Fin m) (x : Fin (2 ^ m)) : ptEquiv m (nb k x) = ptEquiv m x + Pi.single k 1 := by
  rw [nb, Equiv.apply_symm_apply]

theorem pt_nb_k (k : Fin m) (x : Fin (2 ^ m)) : ptEquiv m (nb k x) k = ptEquiv m x k + 1 := by
  rw [pt_nb]
  simp

theorem nb_nb (k : Fin m) (x : Fin (2 ^ m)) : nb k (nb k x) = x := by
  apply (ptEquiv m).injective
  rw [pt_nb, pt_nb, add_assoc]
  have : (Pi.single k 1 : Fin m → ZMod 2) + Pi.single k 1 = 0 := funext fun i => add_self2 _
  rw [this, add_zero]

/-- **The derivative along the digit `k` lowers the degree.** -/
theorem V_deriv {r : ℕ} (k : Fin m) {w : Fin (2 ^ m) → ZMod 2} (hw : w ∈ V (r + 1) m) :
    (fun x => w (nb k x) + w x) ∈ V r m := by
  rw [mem_V]
  have := deriv_mem k (mem_V.1 hw)
  simpa only [nb, Equiv.apply_symm_apply] using this

theorem V_coord (k : Fin m) : (fun x => ptEquiv m x k) ∈ V 1 m := by
  rw [mem_V]
  have : (fun p => ptEquiv m ((ptEquiv m).symm p) k) = mono {k} := by
    funext p
    rw [Equiv.apply_symm_apply]
    simp [mono]
  rw [this]
  exact mono_mem_RMc _ (by simp)

theorem V_const (c : ZMod 2) : (fun _ => c) ∈ V 0 m := mem_V.2 ((mem_RMc_zero _).2 ⟨c, rfl⟩)

theorem V_zero_const {w : Fin (2 ^ m) → ZMod 2} (hw : w ∈ V 0 m) : ∃ c, ∀ x, w x = c := by
  obtain ⟨c, hc⟩ := (mem_RMc_zero _).1 (mem_V.1 hw)
  refine ⟨c, fun x => ?_⟩
  have := congrFun hc (ptEquiv m x)
  simpa using this

/-- `RM(m, m)` is everything: every function on the cube is a polynomial of degree at most `m`. By Plotkin's doubling. -/
theorem RMc_top : ∀ (m : ℕ) (w : (Fin m → ZMod 2) → ZMod 2), w ∈ RMc m m
  | 0, w => (mem_RMc_zero w).2 ⟨w 0, funext fun p => congrArg w (Subsingleton.elim p 0)⟩
  | m + 1, w => (plotkin m m w).2 ⟨fun p => w (Fin.cons 0 p), RMc_mono (Nat.le_succ m) (RMc_top m _),
      fun p => w (Fin.cons 0 p) + w (Fin.cons 1 p), RMc_top m _, fun p => ⟨rfl, by
        rw [← add_assoc, add_self2, zero_add]⟩⟩

theorem V_top {r : ℕ} (h : m ≤ r) (w : Fin (2 ^ m) → ZMod 2) : w ∈ V r m :=
  V_mono h (mem_V.2 (RMc_top m _))

/-- Renaming the digits keeps the degree. -/
theorem RMc_rename {r n : ℕ} (σ : Fin n → Fin n) {g : (Fin n → ZMod 2) → ZMod 2} (hg : g ∈ RMc r n) :
    (fun p => g fun i => p (σ i)) ∈ RMc r n :=
  RMc_comp_aff (fun p i => p (σ i)) (fun i => ⟨Pi.single (σ i) 1, 0, fun p => by
    simp [aff, Pi.single_apply]⟩) hg

/-- **Plotkin's doubling with the new digit last**: `w ∈ RM(r + 1, m + 1)` exactly when its lower half is in `RM(r + 1, m)` and the
sum of its halves is in `RM(r, m)`. -/
theorem RMc_snoc (r m : ℕ) (g : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    g ∈ RMc (r + 1) (m + 1) ↔
      (fun p => g (sn p 0)) ∈ RMc (r + 1) m ∧ (fun p => g (sn p 0) + g (sn p 1)) ∈ RMc r m := by
  let σ : Fin (m + 1) → Fin (m + 1) := Fin.lastCases 0 Fin.succ
  let τ : Fin (m + 1) → Fin (m + 1) := Fin.cases (Fin.last m) Fin.castSucc
  have hτσ : ∀ i, τ (σ i) = i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [σ, τ]
  have hσ : ∀ (s : ZMod 2) (p : Fin m → ZMod 2),
      (fun i => (Fin.cons s p : Fin (m + 1) → ZMod 2) (σ i)) = sn p s := by
    intro s p
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [sn_last]
      simp [σ]
    · rw [sn_castSucc]
      simp [σ]
  have hiff : g ∈ RMc (r + 1) (m + 1) ↔ (fun q => g fun i => q (σ i)) ∈ RMc (r + 1) (m + 1) := by
    refine ⟨RMc_rename σ, fun h => ?_⟩
    have h2 := RMc_rename τ h
    simpa only [hτσ] using h2
  rw [hiff, plotkin]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    have h0 : (fun p => g (sn p 0)) = u := funext fun p => by rw [← (h p).1, hσ]
    have h1 : (fun p => g (sn p 0) + g (sn p 1)) = v := funext fun p => by
      have e0 := (h p).1
      have e1 := (h p).2
      rw [hσ] at e0 e1
      rw [e0, e1, ← add_assoc, add_self2, zero_add]
    rw [h0, h1]
    exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    refine ⟨_, hu, _, hv, fun p => ⟨by rw [hσ], ?_⟩⟩
    rw [hσ, ← add_assoc, add_self2, zero_add]

/-- **Plotkin's doubling on words**: lower half and upper half of a word of length `2^{m+1}`. -/
theorem V_halves {r : ℕ} {w : Fin (2 ^ (m + 1)) → ZMod 2} :
    w ∈ V (r + 1) (m + 1) ↔ lo w ∈ V (r + 1) m ∧ (fun x => lo w x + hi w x) ∈ V r m := by
  rw [mem_V, mem_V, mem_V, RMc_snoc]
  simp only [lo, hi, loIx_symm, hiIx_symm]

/-! ## 3. Two binary digits of an integer vector -/

section Digits

variable {n : ℕ}

/-- The first binary digit: `v mod 2`. It is the tree's `redN n v`. -/
def b0 (v : Fin n → ℤ) : Fin n → ZMod 2 := fun x => ((v x : ℤ) : ZMod 2)

/-- The second binary digit: `⌊v/2⌋ mod 2`. -/
def b1 (v : Fin n → ℤ) : Fin n → ZMod 2 := fun x => ((v x / 2 : ℤ) : ZMod 2)

theorem b0_eq_redN (v : Fin n → ℤ) : b0 v = redN n v := rfl

theorem digits (s : ℤ) : ∃ q r : ℤ, (r = 0 ∨ r = 1) ∧ s = 2 * q + r :=
  ⟨s / 2, s % 2, by omega, by omega⟩

/-- The second digit of a sum: the carry is the product of the first digits. -/
theorem half_add (s t : ℤ) : (((s + t) / 2 : ℤ) : ZMod 2) =
    ((s / 2 : ℤ) : ZMod 2) + ((t / 2 : ℤ) : ZMod 2) + (s : ZMod 2) * (t : ZMod 2) := by
  obtain ⟨q, r, hr, rfl⟩ := digits s
  obtain ⟨q', r', hr', rfl⟩ := digits t
  have e1 : (2 * q + r) / 2 = q := by rcases hr with rfl | rfl <;> omega
  have e2 : (2 * q' + r') / 2 = q' := by rcases hr' with rfl | rfl <;> omega
  have e3 : (2 * q + r + (2 * q' + r')) / 2 = q + q' + r * r' := by
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> omega
  rw [e1, e2, e3]
  push_cast
  generalize (q : ZMod 2) = a
  generalize (q' : ZMod 2) = b
  generalize (r : ZMod 2) = c
  generalize (r' : ZMod 2) = d
  revert a b c d
  decide

/-- The second digit of a difference: the borrow is `(1 + s) t`. -/
theorem half_sub (s t : ℤ) : (((s - t) / 2 : ℤ) : ZMod 2) =
    ((s / 2 : ℤ) : ZMod 2) + ((t / 2 : ℤ) : ZMod 2) + (1 + (s : ZMod 2)) * (t : ZMod 2) := by
  obtain ⟨q, r, hr, rfl⟩ := digits s
  obtain ⟨q', r', hr', rfl⟩ := digits t
  have e1 : (2 * q + r) / 2 = q := by rcases hr with rfl | rfl <;> omega
  have e2 : (2 * q' + r') / 2 = q' := by rcases hr' with rfl | rfl <;> omega
  have e3 : (2 * q + r - (2 * q' + r')) / 2 = q - q' - (1 - r) * r' := by
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> omega
  rw [e1, e2, e3]
  push_cast
  generalize (q : ZMod 2) = a
  generalize (q' : ZMod 2) = b
  generalize (r : ZMod 2) = c
  generalize (r' : ZMod 2) = d
  revert a b c d
  decide

/-- An integer is its first digit plus twice its half. -/
theorem eq_digit_add (z : ℤ) : z = (((z : ZMod 2)).val : ℤ) + 2 * (z / 2) := by
  obtain ⟨q, r, hr, rfl⟩ := digits z
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases hr with rfl | rfl
  · have : ((2 * q + 0 : ℤ) : ZMod 2) = 0 := by push_cast; rw [h2]; ring
    rw [this, ZMod.val_zero]
    omega
  · have : ((2 * q + 1 : ℤ) : ZMod 2) = 1 := by push_cast; rw [h2]; ring
    rw [this, ZMod.val_one]
    omega

end Digits

/-! ## 4. The flip -/

/-- **The flip on the digit `k`**: on the pair of positions `(x, x′)` that differ in the digit `k`, `(a, b) ↦ (a + b, a − b)`. It is the
tree's `J_k` (`RH.BW32Clifford.J`), `√2` times the Hadamard gate, at every length `2^m`. -/
noncomputable def flipJ (k : Fin m) : (Fin (2 ^ m) → ℤ) →+ (Fin (2 ^ m) → ℤ) where
  toFun v := fun x => v (nb k x) + sgnZ (ptEquiv m x k) * v x
  map_zero' := by funext x; simp
  map_add' u v := by funext x; simp only [Pi.add_apply]; ring

theorem flipJ_apply (k : Fin m) (v : Fin (2 ^ m) → ℤ) (x : Fin (2 ^ m)) :
    flipJ k v x = v (nb k x) + sgnZ (ptEquiv m x k) * v x := rfl

/-- **Twice the flip is twice the vector**: `J_k² = 2`. -/
theorem flipJ_flipJ (k : Fin m) (v : Fin (2 ^ m) → ℤ) : flipJ k (flipJ k v) = (2 : ℤ) • v := by
  funext x
  simp only [flipJ_apply, nb_nb, pt_nb_k, sgnZ_add_one, Pi.smul_apply, smul_eq_mul]
  have := sgnZ_mul_self (ptEquiv m x k)
  linear_combination v x * this

theorem b0_flipJ (k : Fin m) (v : Fin (2 ^ m) → ℤ) : b0 (flipJ k v) = fun x => b0 v (nb k x) + b0 v x := by
  funext x
  simp only [b0, flipJ_apply]
  push_cast
  rw [cast_sgnZ, one_mul]

/-- **The second digit of the flip**: the derivative of the second digit, and a carry. -/
theorem b1_flipJ (k : Fin m) (v : Fin (2 ^ m) → ℤ) : b1 (flipJ k v) =
    fun x => (b1 v (nb k x) + b1 v x) + b0 v x * (b0 v (nb k x) + ptEquiv m x k) := by
  funext x
  simp only [b1, b0, flipJ_apply]
  rcases zmod2_cases (ptEquiv m x k) with h | h
  · have hs : sgnZ (ptEquiv m x k) = 1 := by rw [h]; rfl
    rw [hs, one_mul, half_add, h]
    ring
  · have hs : sgnZ (ptEquiv m x k) = -1 := by rw [h]; rfl
    rw [hs, neg_one_mul, ← sub_eq_add_neg, half_sub, h]
    ring

/-! ## 5. The rungs by their digits, and the flipped rungs -/

/-- **The rung `m` by its two digits**: `v mod 2 ∈ RM(1, m)` and `⌊v/2⌋ mod 2 ∈ RM(3, m)`. -/
def InD (m : ℕ) (v : Fin (2 ^ m) → ℤ) : Prop := b0 v ∈ V 1 m ∧ b1 v ∈ V 3 m

/-- **The flipped rung**: both degrees one lower. -/
def InE (m : ℕ) (v : Fin (2 ^ m) → ℤ) : Prop := b0 v ∈ V 0 m ∧ b1 v ∈ V 2 m

/-- Moving a word along the digit `k` keeps it in `RM(r + 1, m)`. -/
theorem V_shift {r : ℕ} (k : Fin m) {w : Fin (2 ^ m) → ZMod 2} (hw : w ∈ V (r + 1) m) :
    (fun x => w (nb k x)) ∈ V (r + 1) m := by
  have h := add_mem (V_mono (Nat.le_succ r) (V_deriv k hw)) hw
  convert h using 1
  funext x
  simp only [Pi.add_apply]
  rw [add_assoc, add_self2, add_zero]

/-- **The flip lowers both degrees by one.** -/
theorem flipJ_fwd (k : Fin m) {v : Fin (2 ^ m) → ℤ} (h : InD m v) : InE m (flipJ k v) := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, ?_⟩
  · rw [b0_flipJ]
    exact V_deriv (r := 0) k h0
  · rw [b1_flipJ]
    exact add_mem (V_deriv (r := 2) k h1)
      (V_mul (r := 1) h0 (add_mem (V_shift (r := 0) k h0) (V_coord k)))

/-- The flip of `c (1 + x_k)` is the constant `c`. -/
theorem flip_const : ∀ c κ : ZMod 2,
    (((c * (1 + (κ + 1))).val : ℕ) : ℤ) + sgnZ κ * (((c * (1 + κ)).val : ℕ) : ℤ) = ((c.val : ℕ) : ℤ) := by decide

/-- **Every vector of the flipped rung is a flip**, for `m ≤ 4`. -/
theorem flipJ_bwd (hm : m ≤ 4) (k : Fin m) {d : Fin (2 ^ m) → ℤ} (h : InE m d) :
    ∃ v, InD m v ∧ flipJ k v = d := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨c, hc⟩ := V_zero_const h0
  let y : Fin (2 ^ m) → ℤ := fun x => d x / 2
  let a : Fin (2 ^ m) → ZMod 2 := fun x => c * (1 + ptEquiv m x k)
  have hy0 : b0 y = b1 d := rfl
  have hyD : (fun x => b0 y (nb k x) + b0 y x) ∈ V 1 m := by
    rw [hy0]
    exact V_deriv (r := 1) k h1
  have ha : a ∈ V 1 m := by
    have := (V 1 m).smul_mem c (add_mem (V_mono (Nat.zero_le 1) (V_const (m := m) 1)) (V_coord k))
    convert this using 1
    rfl
  refine ⟨lift a + flipJ k y, ⟨?_, ?_⟩, ?_⟩
  · have e : b0 (lift a + flipJ k y) = a + fun x => b0 y (nb k x) + b0 y x := by
      rw [b0_eq_redN, map_add, redN_lift, ← b0_eq_redN, b0_flipJ]
    rw [e]
    exact add_mem ha hyD
  · have e : b1 (lift a + flipJ k y) = (fun x => (b1 y (nb k x) + b1 y x) + b0 y x * (1 + (b0 y (nb k x) + b0 y x) + ptEquiv m x k)) +
        fun x => a x * (b0 y (nb k x) + b0 y x) := by
      funext x
      have hl : (((lift a x) / 2 : ℤ) : ZMod 2) = 0 := by
        have : lift a x / 2 = 0 := by
          have := ZMod.val_lt (a x)
          simp only [lift]
          omega
        rw [this]
        rfl
      have hl0 : ((lift a x : ℤ) : ZMod 2) = a x := congrFun (redN_lift a) x
      have hb : ((flipJ k y x : ℤ) : ZMod 2) = b0 y (nb k x) + b0 y x := congrFun (b0_flipJ k y) x
      have hb1 : ((flipJ k y x / 2 : ℤ) : ZMod 2) = (b1 y (nb k x) + b1 y x) + b0 y x * (b0 y (nb k x) + ptEquiv m x k) :=
        congrFun (b1_flipJ k y) x
      show (((lift a x + flipJ k y x) / 2 : ℤ) : ZMod 2) = _
      rw [half_add, hl, hl0, hb, hb1]
      simp only [Pi.add_apply]
      generalize b0 y x = β
      generalize b0 y (nb k x) = β'
      generalize b1 y (nb k x) + b1 y x = γ
      generalize a x = α
      generalize ptEquiv m x k = κ
      revert β β' γ α κ
      decide
    rw [e]
    have hlin : (fun x => 1 + (b0 y (nb k x) + b0 y x) + ptEquiv m x k) ∈ V 1 m :=
      add_mem (add_mem (V_mono (Nat.zero_le 1) (V_const (m := m) 1)) hyD) (V_coord k)
    refine add_mem (add_mem (V_deriv (r := 3) k (V_top hm _)) (V_mul (r := 2) ?_ hlin)) (V_mono (by norm_num) (V_mul (r := 1) ha hyD))
    rw [hy0]
    exact h1
  · rw [map_add, flipJ_flipJ]
    funext x
    have hd := eq_digit_add (d x)
    have hcx : ((d x : ℤ) : ZMod 2) = c := hc x
    rw [hcx] at hd
    have hflip : flipJ k (lift a) x = (c.val : ℤ) := by
      simp only [flipJ_apply, lift, a, pt_nb_k]
      exact flip_const c (ptEquiv m x k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hflip]
    exact hd.symm

/-! ## 6. The doubling step -/

/-- The lower half as a homomorphism. -/
def loHom (m : ℕ) : (Fin (2 ^ (m + 1)) → ℤ) →+ (Fin (2 ^ m) → ℤ) where
  toFun := lo
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The upper half as a homomorphism. -/
def hiHom (m : ℕ) : (Fin (2 ^ (m + 1)) → ℤ) →+ (Fin (2 ^ m) → ℤ) where
  toFun := hi
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The double of a lattice**: two vectors of `L` whose difference is in the flipped lattice `J_k L`. -/
noncomputable def dbl (k : Fin m) (L : AddSubgroup (Fin (2 ^ m) → ℤ)) : AddSubgroup (Fin (2 ^ (m + 1)) → ℤ) :=
  L.comap (loHom m) ⊓ L.comap (hiHom m) ⊓ (L.map (flipJ k)).comap (loHom m - hiHom m)

theorem mem_dbl {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {v : Fin (2 ^ (m + 1)) → ℤ} :
    v ∈ dbl k L ↔ lo v ∈ L ∧ hi v ∈ L ∧ ∃ x ∈ L, flipJ k x = lo v - hi v := by
  rw [dbl, AddSubgroup.mem_inf, AddSubgroup.mem_inf, and_assoc]
  rfl

/-- **The doubling step, one proof for every `m ≤ 4`.** If `L` is the rung `m` (first digit in `RM(1, m)`, second in `RM(3, m)`), its double at
any digit `k` is the rung `m + 1`. -/
theorem step (hm : m ≤ 4) (k : Fin m) {L : AddSubgroup (Fin (2 ^ m) → ℤ)} (hL : ∀ v, v ∈ L ↔ InD m v)
    (v : Fin (2 ^ (m + 1)) → ℤ) : v ∈ dbl k L ↔ InD (m + 1) v := by
  have hE : (∃ x ∈ L, flipJ k x = lo v - hi v) ↔ InE m (lo v - hi v) := by
    constructor
    · rintro ⟨x, hx, h⟩
      rw [← h]
      exact flipJ_fwd k ((hL x).1 hx)
    · intro h
      obtain ⟨x, hx, e⟩ := flipJ_bwd hm k h
      exact ⟨x, (hL x).2 hx, e⟩
  rw [mem_dbl, hL, hL, hE]
  have hd0 : b0 (lo v - hi v) = fun x => b0 (lo v) x + b0 (hi v) x := by
    funext x
    simp only [b0, Pi.sub_apply]
    push_cast
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  have hd1 : b1 (lo v - hi v) = (fun x => b1 (lo v) x + b1 (hi v) x) + fun x => (1 + b0 (lo v) x) * b0 (hi v) x := by
    funext x
    exact half_sub (lo v x) (hi v x)
  have hv0 : b0 v ∈ V 1 (m + 1) ↔ b0 (lo v) ∈ V 1 m ∧ (fun x => b0 (lo v) x + b0 (hi v) x) ∈ V 0 m :=
    V_halves (r := 0)
  have hv1 : b1 v ∈ V 3 (m + 1) ↔ b1 (lo v) ∈ V 3 m ∧ (fun x => b1 (lo v) x + b1 (hi v) x) ∈ V 2 m :=
    V_halves (r := 2)
  -- the borrow is a product of two affine words
  have hborrow : b0 (lo v) ∈ V 1 m → b0 (hi v) ∈ V 1 m → (fun x => (1 + b0 (lo v) x) * b0 (hi v) x) ∈ V 2 m :=
    fun hl hh => V_mul (r := 1) (add_mem (V_mono (Nat.zero_le 1) (V_const (m := m) 1)) hl) hh
  simp only [InD, InE]
  rw [hv0, hv1, hd0, hd1]
  constructor
  · rintro ⟨⟨hl0, hl1⟩, ⟨hh0, -⟩, hs0, hs1⟩
    exact ⟨⟨hl0, hs0⟩, hl1, (Submodule.add_mem_iff_left _ (hborrow hl0 hh0)).1 hs1⟩
  · rintro ⟨⟨hl0, hs0⟩, hl1, hs1⟩
    have hh0 : b0 (hi v) ∈ V 1 m := (Submodule.add_mem_iff_right _ hl0).1 (V_mono (Nat.zero_le 1) hs0)
    have hh1 : b1 (hi v) ∈ V 3 m := (Submodule.add_mem_iff_right _ hl1).1 (V_mono (by norm_num) hs1)
    exact ⟨⟨hl0, hl1⟩, ⟨hh0, hh1⟩, hs0, add_mem hs1 (hborrow hl0 hh0)⟩

/-- **The flipped rung does not depend on the digit** (`m ≤ 4`). -/
theorem map_flipJ_eq (hm : m ≤ 4) {L : AddSubgroup (Fin (2 ^ m) → ℤ)} (hL : ∀ v, v ∈ L ↔ InD m v) (k k' : Fin m) :
    L.map (flipJ k) = L.map (flipJ k') := by
  have h : ∀ (k : Fin m) (d : Fin (2 ^ m) → ℤ), d ∈ L.map (flipJ k) ↔ InE m d := by
    intro k d
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact flipJ_fwd k ((hL x).1 hx)
    · intro h
      obtain ⟨x, hx, e⟩ := flipJ_bwd hm k h
      exact ⟨x, (hL x).2 hx, e⟩
  ext d
  rw [h k, h k']

end RH.DoublingLadder
