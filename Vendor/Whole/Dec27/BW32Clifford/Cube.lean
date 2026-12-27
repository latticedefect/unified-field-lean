import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessRungs

/-!
# The Reed–Muller codes of the cube `F₂⁵`, by degree

The degree facts the Barnes–Wall lattice needs, on the tree's `RM(r, m)` (`RH.CodeDescent.RMc`, the span of the
monomials of degree at most `r`):

* multiplying by a coordinate or by an affine function raises the degree by at most one (`coord_mul_mem`,
  `aff_mul_mem`);
* an affine change of coordinates keeps it (`RMc_comp_aff`); so `AGL(m, 2)` acts on every `RM(r, m)`;
* the discrete derivative along a coordinate lowers it by one (`deriv_mem`);
* `RM(r, m) ⊥ RM(s, m)` for `r + s < m` (`sum_mul_eq_zero`, from `sum_mono_mul_mono`).

Then the same on the words of length 32 (`W r = rowCode (monGen r 5)`, the tree's `RM(r, 5)`), with the two facts
that come from the tree: `RM(2, 5)` is doubly even (`RH.CodeDescent.rm_middle_doublyEven`) and `RM(3, 5) = RM(1, 5)^⊥`
(`RH.CodeDescent.rm_dual`). `mem_L32rm` reads the tree's rootless lattice `L32rm` through `W 2`.
-/

set_option autoImplicit false

namespace RH.BW32Clifford

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent RH.RootlessRungs

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones, as the
tree's code files do. -/
attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem zmod2_two : (2 : ZMod 2) = 0 := by decide

/-! ## 1. Degree on the cube -/

section Cube

variable {m : ℕ}

theorem RMc_mono {r s : ℕ} (h : r ≤ s) : RMc r m ≤ RMc s m :=
  Submodule.span_mono fun _ ⟨S, hS, hf⟩ => ⟨S, hS.trans h, hf⟩

/-- `x_j · x_S = x_{S ∪ {j}}`: over `F₂`, `x_j² = x_j`. -/
theorem coord_mul_mono (j : Fin m) (S : Finset (Fin m)) : (fun p => p j * mono S p) = mono (insert j S) := by
  funext p
  by_cases hj : j ∈ S
  · rw [Finset.insert_eq_of_mem hj, mono, ← Finset.mul_prod_erase S (fun i => p i) hj, ← mul_assoc,
      zmod2_mul_self]
  · rw [mono, mono, Finset.prod_insert hj]

/-- **Multiplying by a coordinate raises the degree by at most one.** -/
theorem coord_mul_mem {r : ℕ} (j : Fin m) {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ RMc r m) :
    (fun p => p j * f p) ∈ RMc (r + 1) m := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rw [coord_mul_mono]
    exact mono_mem_RMc _ ((Finset.card_insert_le j S).trans (by omega))
  | zero =>
    have : (fun p => p j * (0 : (Fin m → ZMod 2) → ZMod 2) p) = 0 := by funext p; simp
    rw [this]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have : (fun p => p j * (x + y) p) = (fun p => p j * x p) + (fun p => p j * y p) := by
      funext p; simp [mul_add]
    rw [this]
    exact add_mem hx hy
  | smul c x _ hx =>
    have : (fun p => p j * (c • x) p) = c • (fun p => p j * x p) := by
      funext p; simp [mul_left_comm]
    rw [this]
    exact Submodule.smul_mem _ c hx

/-- **Multiplying by an affine function raises the degree by at most one.** -/
theorem aff_mul_mem {r : ℕ} (a : Fin m → ZMod 2) (s : ZMod 2) {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ RMc r m) : (fun p => aff a s p * f p) ∈ RMc (r + 1) m := by
  have h : (fun p => aff a s p * f p) = s • f + ∑ i, a i • (fun p => p i * f p) := by
    funext p
    simp only [aff, add_mul, Finset.sum_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_assoc]
  rw [h]
  exact add_mem (Submodule.smul_mem _ _ (RMc_mono (Nat.le_succ r) hf))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mul_mem i hf))

/-- A product with a word of `RM(1, m)` raises the degree by at most one. -/
theorem mul_RMc_one {r : ℕ} {f g : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ RMc r m) (hg : g ∈ RMc 1 m) :
    (fun p => f p * g p) ∈ RMc (r + 1) m := by
  obtain ⟨a, s, rfl⟩ := (mem_RMc_one g).1 hg
  have : (fun p => f p * aff a s p) = fun p => aff a s p * f p := by funext p; ring
  rw [this]
  exact aff_mul_mem a s hf

/-- **An affine change of coordinates keeps the degree.** If every coordinate of `φ` is an affine function, then
`g ∘ φ ∈ RM(r, m)` for every `g ∈ RM(r, m)`: `AGL(m, 2)` acts on every Reed–Muller code. -/
theorem RMc_comp_aff {r : ℕ} (φ : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (hφ : ∀ i, ∃ a s, ∀ p, φ p i = aff a s p) {g : (Fin m → ZMod 2) → ZMod 2} (hg : g ∈ RMc r m) :
    (fun p => g (φ p)) ∈ RMc r m := by
  have hmono : ∀ S : Finset (Fin m), (fun p => mono S (φ p)) ∈ RMc S.card m := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : (fun p => mono (∅ : Finset (Fin m)) (φ p)) = mono ∅ := by funext p; simp [mono]
      rw [this]
      exact mono_mem_RMc _ le_rfl
    | insert j S hj ih =>
      obtain ⟨a, s, ha⟩ := hφ j
      have : (fun p => mono (insert j S) (φ p)) = fun p => aff a s p * mono S (φ p) := by
        funext p
        rw [mono, Finset.prod_insert hj, ha]
        rfl
      rw [this, Finset.card_insert_of_notMem hj]
      exact aff_mul_mem a s ih
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    exact RMc_mono hS (hmono S)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- **The discrete derivative along a coordinate lowers the degree by one.** -/
theorem deriv_mem {r : ℕ} (k : Fin m) {g : (Fin m → ZMod 2) → ZMod 2} (hg : g ∈ RMc (r + 1) m) :
    (fun p => g (p + Pi.single k 1) + g p) ∈ RMc r m := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    have hoff : ∀ p : Fin m → ZMod 2, ∀ i, i ≠ k → (p + (Pi.single k 1 : Fin m → ZMod 2)) i = p i := by
      intro p i hi
      simp [Pi.single_apply, hi]
    by_cases hk : k ∈ S
    · have : (fun p => mono S (p + Pi.single k 1) + mono S p) = mono (S.erase k) := by
        funext p
        rw [mono, mono, mono, ← Finset.mul_prod_erase S _ hk, ← Finset.mul_prod_erase S (fun i => p i) hk,
          Finset.prod_congr rfl fun i hi => hoff p i (Finset.ne_of_mem_erase hi)]
        simp only [Pi.add_apply, Pi.single_eq_same]
        linear_combination (p k * ∏ i ∈ S.erase k, p i) * zmod2_two
      rw [this]
      exact mono_mem_RMc _ (by rw [Finset.card_erase_of_mem hk]; omega)
    · have : (fun p => mono S (p + Pi.single k 1) + mono S p) = 0 := by
        funext p
        rw [mono, Finset.prod_congr rfl fun i hi => hoff p i (fun h => hk (h ▸ hi))]
        exact zmod2_add_self _
      rw [this]
      exact zero_mem _
  | zero =>
    have : (fun p => (0 : (Fin m → ZMod 2) → ZMod 2) (p + Pi.single k 1) + (0 : (Fin m → ZMod 2) → ZMod 2) p) = 0 := by
      funext p; simp
    rw [this]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have : (fun p => (x + y) (p + Pi.single k 1) + (x + y) p) =
        (fun p => x (p + Pi.single k 1) + x p) + (fun p => y (p + Pi.single k 1) + y p) := by
      funext p; simp only [Pi.add_apply]; ring
    rw [this]
    exact add_mem hx hy
  | smul c x _ hx =>
    have : (fun p => (c • x) (p + Pi.single k 1) + (c • x) p) = c • (fun p => x (p + Pi.single k 1) + x p) := by
      funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact Submodule.smul_mem _ c hx

/-- **`RM(r, m) ⊥ RM(s, m)` for `r + s < m`**, from `∑_x x_S x_T = [S ∪ T = everything]`. -/
theorem sum_mul_eq_zero {r s : ℕ} (hrs : r + s < m) {g h : (Fin m → ZMod 2) → ZMod 2} (hg : g ∈ RMc r m)
    (hh : h ∈ RMc s m) : ∑ p, g p * h p = 0 := by
  have hmono : ∀ S T : Finset (Fin m), S.card ≤ r → T.card ≤ s → ∑ p, mono S p * mono T p = 0 := by
    intro S T hS hT
    rw [sum_mono_mul_mono, if_neg]
    intro hU
    have h1 := Finset.card_union_le S T
    rw [hU, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hT : ∀ T : Finset (Fin m), T.card ≤ s → ∑ p, g p * mono T p = 0 := by
    intro T hTs
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨S, hS, rfl⟩ := hf
      exact hmono S T hS hTs
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  induction hh using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T, hTs, rfl⟩ := hf
    exact hT T hTs
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hx, mul_zero]

end Cube

/-! ## 2. The words of length 32 -/

/-- The five binary digits of a point of `Fin 32`: the cube `F₂⁵`. -/
noncomputable abbrev P : Fin 32 ≃ (Fin 5 → ZMod 2) := ptEquiv 5

/-- `RM(r, 5)` as words of length 32: the tree's `rowCode (monGen r 5)`. -/
noncomputable abbrev W (r : ℕ) : Submodule (ZMod 2) (Fin 32 → ZMod 2) := rowCode (monGen r 5)

theorem mem_W {r : ℕ} {w : Fin 32 → ZMod 2} : w ∈ W r ↔ (fun p => w (P.symm p)) ∈ RMc r 5 := by
  rw [W, mem_rowCode_monGen]
  constructor
  · rintro ⟨g, hg, rfl⟩
    convert hg using 1
    funext p
    rw [toWord_apply, ← ptEquiv_apply, Equiv.apply_symm_apply]
  · intro h
    refine ⟨_, h, ?_⟩
    funext x
    rw [toWord_apply, ← ptEquiv_apply, Equiv.symm_apply_apply]

theorem W_mono {r s : ℕ} (h : r ≤ s) : W r ≤ W s := fun _ hw => mem_W.2 (RMc_mono h (mem_W.1 hw))

/-- A product with a word of `RM(1, 5)` is in the next code. -/
theorem W_mul {r : ℕ} {w ℓ : Fin 32 → ZMod 2} (hw : w ∈ W r) (hℓ : ℓ ∈ W 1) :
    (fun x => w x * ℓ x) ∈ W (r + 1) :=
  mem_W.2 (mul_RMc_one (mem_W.1 hw) (mem_W.1 hℓ))

/-- **`AGL(5, 2)` acts on every `RM(r, 5)`**: an affine change of the five digits maps words to words. -/
theorem W_comp_aff {r : ℕ} (φ : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2)) (hφ : ∀ i, ∃ a s, ∀ p, φ p i = aff a s p)
    {w : Fin 32 → ZMod 2} (hw : w ∈ W r) : (fun x => w (P.symm (φ (P x)))) ∈ W r := by
  rw [mem_W]
  have := RMc_comp_aff φ hφ (mem_W.1 hw)
  simpa only [Equiv.apply_symm_apply] using this

/-- The unit vector `e_k` of the cube. -/
abbrev ek (k : Fin 5) : Fin 5 → ZMod 2 := Pi.single k 1

/-- **The derivative along the digit `k` lowers the degree**: `w(x + e_k) + w(x)`. -/
theorem W_deriv {r : ℕ} (k : Fin 5) {w : Fin 32 → ZMod 2} (hw : w ∈ W (r + 1)) :
    (fun x => w (P.symm (P x + ek k)) + w x) ∈ W r := by
  rw [mem_W]
  have := deriv_mem k (mem_W.1 hw)
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using this

/-- **`RM(r, 5) ⊥ RM(s, 5)` for `r + s < 5`.** -/
theorem W_orth {r s : ℕ} (hrs : r + s < 5) {w w' : Fin 32 → ZMod 2} (hw : w ∈ W r) (hw' : w' ∈ W s) :
    ∑ x, w x * w' x = 0 := by
  have h := sum_mul_eq_zero hrs (mem_W.1 hw) (mem_W.1 hw')
  rwa [Equiv.sum_comp P.symm (fun x => w x * w' x)] at h

/-- The digit `k` as a word: a coordinate function, in `RM(1, 5)`. -/
theorem W_coord (k : Fin 5) : (fun x => P x k) ∈ W 1 := by
  rw [mem_W]
  have : (fun p => P (P.symm p) k) = mono {k} := by funext p; simp [mono]
  rw [this]
  exact mono_mem_RMc _ (by simp)

/-- The all-ones word, in `RM(0, 5)`. -/
theorem W_one : (fun _ => (1 : ZMod 2)) ∈ W 0 := by
  rw [mem_W]
  have : (fun _ : Fin 5 → ZMod 2 => (1 : ZMod 2)) = mono ∅ := by funext p; simp [mono]
  rw [this]
  exact mono_mem_RMc _ le_rfl

/-- A word of `RM(0, 5)` is constant. -/
theorem W_zero_const {w : Fin 32 → ZMod 2} (hw : w ∈ W 0) : ∃ c, ∀ x, w x = c := by
  obtain ⟨c, hc⟩ := (mem_RMc_zero _).1 (mem_W.1 hw)
  refine ⟨c, fun x => ?_⟩
  have := congrFun hc (P x)
  simpa using this

/-- **`RM(2, 5)` is doubly even** (the tree's `rm_middle_doublyEven` at `r = 2`). -/
theorem W_doublyEven {w : Fin 32 → ZMod 2} (hw : w ∈ W 2) : 4 ∣ wt w :=
  rm_middle_doublyEven 2 (by norm_num) w hw

/-- **`RM(3, 5) = RM(1, 5)^⊥`** (the tree's `rm_dual`): a word orthogonal to every affine word is in `RM(3, 5)`. -/
theorem W_dual {w : Fin 32 → ZMod 2} (h : ∀ ℓ ∈ W 1, ∑ x, w x * ℓ x = 0) : w ∈ W 3 := by
  have hd := rm_dual (r := 1) (m := 5) (by norm_num)
  have h3 : rowCode (monGen (5 - 1 - 1) 5) = W 3 := rfl
  rw [h3] at hd
  rw [hd, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext j
  have hrow : (fun x => monGen 1 5 j x) ∈ W 1 := ⟨Pi.single j 1, by
    funext x
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
  have := h _ hrow
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← this]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-! ## 3. The tree's rootless lattice read through `RM(2, 5)` -/

/-- **`L32rm`**: `z = 2y` or `z = 𝟙 + 2y` with `y mod 2 ∈ RM(2, 5)` and `4 ∣ Σ y`. -/
theorem mem_L32rm {z : Fin 32 → ℤ} :
    z ∈ L32rm ↔ ∃ y : Fin 32 → ℤ, (redN 32 y ∈ W 2 ∧ (4 : ℤ) ∣ ∑ i, y i) ∧ (z = dblV y ∨ z = glV y) := by
  have hA : ∀ y : Fin 32 → ℤ, y ∈ constrA rmGenF ↔ redN 32 y ∈ W 2 := by
    intro y
    rw [← RH.CodeDescent.constrA_monGen_two_five]
    rfl
  rw [L32rm, mem_glueL]
  constructor
  · rintro ⟨y, ⟨hy, h4⟩, h⟩
    exact ⟨y, ⟨(hA y).1 hy, h4⟩, h⟩
  · rintro ⟨y, ⟨hy, h4⟩, h⟩
    exact ⟨y, ⟨(hA y).2 hy, h4⟩, h⟩

end RH.BW32Clifford
