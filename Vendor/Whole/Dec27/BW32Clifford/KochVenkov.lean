import Vendor.Whole.Dec27.BW32Clifford.Cube

/-!
# The parabolic part of the Clifford group acts on every Koch–Venkov lattice

`RH.RootlessRungs.glueL` is Koch and Venkov's lattice `Λ(C) = 2Λ₀ ∪ (𝟙 + 2Λ₀)` of a doubly-even self-dual code `C`
(`Λ₀` the vectors of Construction A with coordinate sum divisible by 4). For every such code:

* **a permutation of the coordinates that maps `C` to itself is a symmetry of `Λ(C)`** (`glueL_perm`);
* **changing the signs on the support of a codeword is a symmetry of `Λ(C)`** (`glueL_sign`).

So `Aut(C) ⋉ C` acts on `Λ(C)` by signed permutations. At `C = RM(2, 5)`, the tree's `L32rm`, this is the parabolic
subgroup of Nebe–Rains–Sloane's real Clifford group `𝒞₅` (their Theorem 2.2, generators (1) and (2)):

* **the diagonal Clifford gates** `diag((−1)^{q(v)})`, `q` ranging over `RM(2, 5)`, the quadratic forms with their affine
  parts (`diag_mem`);
* **`AGL(5, 2)`** permuting the 32 points of the cube (`agl_mem`, from `W_comp_aff`);
* among them the **5-qubit Pauli group**: `X_a` (translation by `a`, `pX_mem`) and `Z_b` (the sign `(−1)^{b·x}`,
  `pZ_mem`), with the relations of the extraspecial group `2₊^{1+10}`: `X_a X_b = X_{a+b}`, `Z_a Z_b = Z_{a+b}`,
  `X_a Z_b = (−1)^{a·b} Z_b X_a` (`pX_pX`, `pZ_pZ`, `pX_pZ`), acting faithfully (`pauli_faithful`).

The group `Aut(C) ⋉ C` at `RM(2, 5)` is Griess's frame stabiliser: `Stab(SF(x)) = ℰ_{C_X} : AGL(d, 2)`, `C_X` the code of the
affine subspaces of codimension 2, `[2^d, 1 + d + C(d, 2), 2^{d−2}] = RM(2, d)` (Griess, *Pieces of 2^d*, Theorem 11.16(i),
p. 36, `literature/papers/griess2005pieces.pdf`).

Source: G. Nebe, E. M. Rains, N. J. A. Sloane, *The invariants of the Clifford groups*, Des. Codes Cryptogr. 24 (2001)
99–121, arXiv:math/0001038, Definition 2.1 and Theorem 2.2 (`literature/papers/nrs2001clifford.pdf`). The order of the
group these generate on `L32rm` (`2³¹·3²·5·7·31`) and the catalogue's `|Aut Λ(RM)| = |Aut BW₃₂|` are not stated here.
-/

set_option autoImplicit false

namespace RH.BW32Clifford

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent RH.RootlessRungs

attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

/-! ## 1. Two symmetries of every Koch–Venkov lattice -/

section Generic

variable {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {h1 : onesV n ∈ sumFour (constrA gen)}

/-- **A permutation of the coordinates that maps the code to itself is a symmetry of `Λ(C)`.** -/
theorem glueL_perm (σ : Equiv.Perm (Fin n)) (hσ : ∀ w ∈ rowCode gen, (fun x => w (σ x)) ∈ rowCode gen)
    {z : Fin n → ℤ} (hz : z ∈ glueL (constrA gen) h1) : (fun x => z (σ x)) ∈ glueL (constrA gen) h1 := by
  obtain ⟨y, ⟨hyA, hy4⟩, hz'⟩ := mem_glueL.1 hz
  refine mem_glueL.2 ⟨fun x => y (σ x), ⟨hσ _ hyA, ?_⟩, ?_⟩
  · rw [Equiv.sum_comp σ y]
    exact hy4
  · rcases hz' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem val_mul_self (a : ZMod 2) : ((a.val : ℤ)) * (a.val : ℤ) = a.val := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

/-- **Changing the signs on the support of a codeword is a symmetry of `Λ(C)`**, for a doubly-even self-dual code. -/
theorem glueL_sign (hA : SelfDualEven (constrA gen)) {s : Fin n → ZMod 2} (hs : s ∈ rowCode gen)
    {z : Fin n → ℤ} (hz : z ∈ glueL (constrA gen) h1) :
    (fun x => (1 - 2 * ((s x).val : ℤ)) * z x) ∈ glueL (constrA gen) h1 := by
  have ht : lift s ∈ constrA gen := lift_mem hs
  have hred2 : ∀ u w : Fin n → ℤ, redN n (fun x => u x - 2 * w x) = redN n u := by
    intro u w
    funext x
    simp [redN_apply, zmod2_two]
  obtain ⟨y, ⟨hyA, hy4⟩, hz'⟩ := mem_glueL.1 hz
  have hd := hA.dot _ ht y hyA
  rcases hz' with rfl | rfl
  · refine mem_glueL.2 ⟨fun x => y x - 2 * (lift s x * y x), ⟨?_, ?_⟩, Or.inl ?_⟩
    · show redN n _ ∈ rowCode gen
      rw [hred2]
      exact hyA
    · have : ∑ x, (y x - 2 * (lift s x * y x)) = ∑ x, y x - 2 * (lift s ⬝ᵥ y) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [this]
      omega
    · funext x
      simp only [dblV, lift]
      ring
  · have he := hA.even _ ht
    have hsum : ∑ x, lift s x = lift s ⬝ᵥ lift s := by
      simp only [dotProduct, lift, val_mul_self]
    refine mem_glueL.2 ⟨fun x => y x - lift s x - 2 * (lift s x * y x), ⟨?_, ?_⟩, Or.inr ?_⟩
    · show redN n _ ∈ rowCode gen
      have : redN n (fun x => y x - lift s x - 2 * (lift s x * y x)) = redN n y - s := by
        rw [hred2]
        funext x
        simp [redN_apply, lift]
      rw [this]
      exact sub_mem hyA hs
    · have : ∑ x, (y x - lift s x - 2 * (lift s x * y x)) = ∑ x, y x - ∑ x, lift s x - 2 * (lift s ⬝ᵥ y) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [this, hsum]
      omega
    · funext x
      simp only [glV, lift]
      ring

end Generic

/-! ## 2. On `L32rm` -/

theorem lift_mem_constrA_iff {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {w : Fin n → ZMod 2} :
    lift w ∈ constrA gen ↔ w ∈ rowCode gen := by
  show redN n (lift w) ∈ rowCode gen ↔ _
  rw [redN_lift]

theorem mem_rowCode_rm {w : Fin 32 → ZMod 2} : w ∈ rowCode rmGenF ↔ w ∈ W 2 := by
  rw [← lift_mem_constrA_iff, ← RH.CodeDescent.constrA_monGen_two_five, lift_mem_constrA_iff]

/-- The coordinate permutation of an affine bijection of the cube. -/
noncomputable def onPts (φ : Equiv.Perm (Fin 5 → ZMod 2)) : Equiv.Perm (Fin 32) := P.trans (φ.trans P.symm)

theorem onPts_apply (φ : Equiv.Perm (Fin 5 → ZMod 2)) (x : Fin 32) : onPts φ x = P.symm (φ (P x)) := rfl

/-- **`AGL(5, 2)` acts on `L32rm`**: an affine bijection of the five digits permutes the 32 coordinates of a
symmetry. -/
theorem agl_mem (φ : Equiv.Perm (Fin 5 → ZMod 2)) (hφ : ∀ i, ∃ a s, ∀ p, φ p i = aff a s p) {z : Fin 32 → ℤ}
    (hz : z ∈ L32rm) : (fun x => z (onPts φ x)) ∈ L32rm :=
  glueL_perm (onPts φ) (fun w hw => mem_rowCode_rm.2 (W_comp_aff φ hφ (mem_rowCode_rm.1 hw))) hz

/-- **The diagonal Clifford gates act on `L32rm`**: for every word `q` of `RM(2, 5)` (a quadratic form plus an affine
function), the signs `(−1)^{q(x)}`. -/
theorem diag_mem {q : Fin 32 → ZMod 2} (hq : q ∈ W 2) {z : Fin 32 → ℤ} (hz : z ∈ L32rm) :
    (fun x => (1 - 2 * ((q x).val : ℤ)) * z x) ∈ L32rm :=
  glueL_sign rm_selfDualEven (mem_rowCode_rm.2 hq) hz

/-! ## 3. The 5-qubit Pauli group -/

/-- Translation by `a` on the cube. -/
noncomputable def tr (a : Fin 5 → ZMod 2) : Equiv.Perm (Fin 32) := onPts (Equiv.addRight a)

theorem tr_apply (a : Fin 5 → ZMod 2) (x : Fin 32) : tr a x = P.symm (P x + a) := rfl

theorem P_tr (a : Fin 5 → ZMod 2) (x : Fin 32) : P (tr a x) = P x + a := by
  rw [tr_apply, Equiv.apply_symm_apply]

/-- The linear form `b · x` on the cube. -/
def dot5 (b p : Fin 5 → ZMod 2) : ZMod 2 := ∑ i, b i * p i

/-- The sign `(−1)^u` of a bit, as an integer. -/
def sgnZ (u : ZMod 2) : ℤ := 1 - 2 * (u.val : ℤ)

theorem sgnZ_add (u v : ZMod 2) : sgnZ (u + v) = sgnZ u * sgnZ v := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> rfl

theorem sgnZ_mul_self (u : ZMod 2) : sgnZ u * sgnZ u = 1 := by
  rcases zmod2_cases u with rfl | rfl <;> rfl

/-- **`X_a`**: translation of the 32 coordinates by `a`. -/
noncomputable def pX (a : Fin 5 → ZMod 2) (v : Fin 32 → ℤ) : Fin 32 → ℤ := fun x => v (tr a x)

/-- **`Z_b`**: the signs `(−1)^{b · x}`. -/
noncomputable def pZ (b : Fin 5 → ZMod 2) (v : Fin 32 → ℤ) : Fin 32 → ℤ := fun x => sgnZ (dot5 b (P x)) * v x

theorem dot5_add_left (a b p : Fin 5 → ZMod 2) : dot5 (a + b) p = dot5 a p + dot5 b p := by
  simp only [dot5, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot5_add_right (b p q : Fin 5 → ZMod 2) : dot5 b (p + q) = dot5 b p + dot5 b q := by
  simp only [dot5, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The word of the linear form `b · x` is in `RM(1, 5)`. -/
theorem dot5_mem (b : Fin 5 → ZMod 2) : (fun x => dot5 b (P x)) ∈ W 1 := by
  have : (fun x => dot5 b (P x)) = ∑ i, b i • (fun x => P x i) := by
    funext x
    simp [dot5, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (W_coord i)

/-- **`X_a` is a symmetry of `L32rm`.** -/
theorem pX_mem (a : Fin 5 → ZMod 2) {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : pX a z ∈ L32rm :=
  agl_mem (Equiv.addRight a) (fun i => ⟨Pi.single i 1, a i, fun p => by simp [aff, Pi.single_apply, add_comm]⟩) hz

/-- **`Z_b` is a symmetry of `L32rm`.** -/
theorem pZ_mem (b : Fin 5 → ZMod 2) {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : pZ b z ∈ L32rm :=
  diag_mem (W_mono (by norm_num) (dot5_mem b)) hz

theorem pX_pX (a b : Fin 5 → ZMod 2) (v : Fin 32 → ℤ) : pX a (pX b v) = pX (a + b) v := by
  funext x
  simp only [pX, tr_apply, Equiv.apply_symm_apply, add_assoc]

theorem pZ_pZ (a b : Fin 5 → ZMod 2) (v : Fin 32 → ℤ) : pZ a (pZ b v) = pZ (a + b) v := by
  funext x
  simp only [pZ, dot5_add_left, sgnZ_add]
  ring

/-- **The commutation rule of the Pauli group**: `X_a Z_b = (−1)^{a·b} Z_b X_a`. -/
theorem pX_pZ (a b : Fin 5 → ZMod 2) (v : Fin 32 → ℤ) : pX a (pZ b v) = sgnZ (dot5 b a) • pZ b (pX a v) := by
  funext x
  simp only [pX, pZ, P_tr, dot5_add_right, sgnZ_add, Pi.smul_apply, smul_eq_mul]
  ring

theorem pX_zero (v : Fin 32 → ℤ) : pX 0 v = v := by
  funext x
  simp [pX, tr_apply]

theorem pZ_zero (v : Fin 32 → ℤ) : pZ 0 v = v := by
  funext x
  simp [pZ, dot5, sgnZ]

/-- **The Pauli group acts faithfully**: if `X_a Z_b` is a scalar, then `a = 0` and `b = 0`. -/
theorem pauli_faithful (a b : Fin 5 → ZMod 2) (c : ℤ) (h : ∀ v, pX a (pZ b v) = c • v) : a = 0 ∧ b = 0 := by
  have hsq : ∀ u : ZMod 2, sgnZ u ≠ 0 := fun u => by rcases zmod2_cases u with rfl | rfl <;> decide
  have ha : a = 0 := by
    by_contra hne
    have hx := congrFun (h (Pi.single (tr a 0) 1)) 0
    simp only [pX, pZ, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hx
    have hne' : (0 : Fin 32) ≠ tr a 0 := by
      intro h0
      apply hne
      have := congrArg P h0
      rw [P_tr] at this
      simpa using this.symm
    rw [Pi.single_eq_of_ne hne', mul_zero] at hx
    exact hsq _ hx
  subst ha
  refine ⟨rfl, ?_⟩
  have hz : ∀ x, sgnZ (dot5 b (P x)) = c := by
    intro x
    have := congrFun (h (Pi.single x 1)) x
    simpa [pX, pZ, tr_apply] using this
  funext i
  have h0 := hz (P.symm 0)
  have hi := hz (P.symm (Pi.single i 1))
  simp only [Equiv.apply_symm_apply] at h0 hi
  have hd0 : dot5 b 0 = 0 := by simp [dot5]
  have hdi : dot5 b (Pi.single i 1) = b i := by simp [dot5, Pi.single_apply]
  rw [hd0] at h0
  rw [hdi, ← h0] at hi
  rcases zmod2_cases (b i) with h' | h'
  · exact h'
  · rw [h'] at hi
    exact absurd hi (by decide)

end RH.BW32Clifford
