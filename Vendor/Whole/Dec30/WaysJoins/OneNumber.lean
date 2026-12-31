import Mathlib

/-!
# A form checked by one number

Tom, 2026-12-31: "Prove a long wave loads the lattice by its energy, as light does; position conditions later".

A sum of products of four linear forms with whole coefficients is 0 as a form if it is 0 at one point: the powers of a number larger than twice the sum of the sizes of all coefficients (`Quad.zero`). This is Kronecker's substitution. `digits_zero`: the digits of 0 are 0.
`out`, `outSum`, `Nest`: sums that the kernel works out step by step.

Third of the seven files of `LongWaveLoad.lean`; it uses nothing of the lattice.
-/

set_option autoImplicit false

namespace RH.WaysJoins

/-- Digits: a sum `Σ f i β^i` with every `2|f i| < β` is 0 only if every `f i` is. -/
theorem digits_zero {β : ℤ} (n : ℕ) (f : Fin n → ℤ) (hf : ∀ i, 2 * |f i| < β) (h : ∑ i, f i * β ^ i.val = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    have e : ∑ i : Fin n, f i.succ * β ^ i.succ.val = β * ∑ i : Fin n, f i.succ * β ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [e, Fin.val_zero, pow_zero, mul_one] at h
    have b0 : 0 < β := lt_of_le_of_lt (by positivity) (hf 0)
    have f0 : f 0 = 0 := by
      have d : β ∣ f 0 := ⟨-∑ i : Fin n, f i.succ * β ^ i.val, by linarith⟩
      exact Int.eq_zero_of_abs_lt_dvd d (by have := hf 0; have := abs_nonneg (f 0); linarith)
    rw [f0, zero_add] at h
    have t := ih (fun i => f i.succ) (fun i => hf i.succ) ((mul_eq_zero.1 h).resolve_left b0.ne')
    exact fun i => Fin.cases f0 t i

/-- A linear form with whole coefficients, as a sum over a list. -/
def dot {R : Type*} [CommRing R] {n : ℕ} (A : Fin n → ℤ) (x : Fin n → R) : R := ((List.finRange n).map fun i => (A i : R) * x i).sum

theorem dot_eq {R : Type*} [CommRing R] {n : ℕ} (A : Fin n → ℤ) (x : Fin n → R) : dot A x = ∑ i, (A i : R) * x i := by rw [dot, ← List.ofFn_eq_map, List.sum_ofFn]

/-- The sum of the sizes. -/
def size {n : ℕ} (A : Fin n → ℤ) : ℕ := ((List.finRange n).map fun i => (A i).natAbs).sum

theorem abs_le_size {n : ℕ} (A : Fin n → ℤ) (i : Fin n) : (A i).natAbs ≤ size A := by
  rw [size, ← List.ofFn_eq_map, List.sum_ofFn]; exact Finset.single_le_sum (f := fun j => (A j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

variable {a b c d : ℕ}

/-- Products of four linear forms, sorted by the first and then by the second. -/
abbrev Quad (a b c d : ℕ) := List ((Fin a → ℤ) × List ((Fin b → ℤ) × List (ℤ × (Fin c → ℤ) × (Fin d → ℤ))))

/-- The value of the form. -/
def Quad.val {R : Type*} [CommRing R] (T : Quad a b c d) (x : Fin a → R) (y : Fin b → R) (z : Fin c → R) (w : Fin d → R) : R :=
  (T.map fun A => dot A.1 x * (A.2.map fun B => dot B.1 y * (B.2.map fun C => (C.1 : R) * (dot C.2.1 z * dot C.2.2 w)).sum).sum).sum

/-- A bound for the sum of the sizes of all coefficients, when no fourth form is larger than `M`. -/
def Quad.size (T : Quad a b c d) (M : ℕ) : ℕ := (T.map fun A => WaysJoins.size A.1 * (A.2.map fun B => WaysJoins.size B.1 * (B.2.map fun C => C.1.natAbs * (WaysJoins.size C.2.1 * M)).sum).sum).sum

/-- One coefficient. -/
def Quad.coef (T : Quad a b c d) (i : Fin a) (j : Fin b) (k : Fin c) (l : Fin d) : ℤ :=
  (T.map fun A => A.1 i * (A.2.map fun B => B.1 j * (B.2.map fun C => C.1 * (C.2.1 k * C.2.2 l)).sum).sum).sum

theorem list_abs_le {τ : Type*} (L : List τ) (f : τ → ℤ) (g : τ → ℕ) (h : ∀ t ∈ L, (f t).natAbs ≤ g t) : (L.map f).sum.natAbs ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (add_le_add (h t List.mem_cons_self) (ih fun s hs => h s (List.mem_cons_of_mem _ hs)))

theorem Quad.coef_le (T : Quad a b c d) {M : ℕ} (hM : ∀ A ∈ T, ∀ B ∈ A.2, ∀ C ∈ B.2, WaysJoins.size C.2.2 ≤ M) (i : Fin a) (j : Fin b) (k : Fin c) (l : Fin d) : (T.coef i j k l).natAbs ≤ T.size M := by
  refine list_abs_le T _ _ fun A hA => ?_
  rw [Int.natAbs_mul]; refine Nat.mul_le_mul (abs_le_size _ _) (list_abs_le A.2 _ _ fun B hB => ?_)
  rw [Int.natAbs_mul]; refine Nat.mul_le_mul (abs_le_size _ _) (list_abs_le B.2 _ _ fun C hC => ?_)
  rw [Int.natAbs_mul, Int.natAbs_mul]; exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul (abs_le_size _ _) ((abs_le_size _ _).trans (hM A hA B hB C hC)))

/-- A bound from the numbers of entries. -/
theorem Quad.size_le (T : Quad a b c d) (M mA nB mB nC W mC : ℕ) (h : ∀ A ∈ T, WaysJoins.size A.1 ≤ mA ∧ A.2.length ≤ nB ∧ ∀ B ∈ A.2, WaysJoins.size B.1 ≤ mB ∧ B.2.length ≤ nC ∧ ∀ C ∈ B.2, C.1.natAbs ≤ W ∧ WaysJoins.size C.2.1 ≤ mC) :
    T.size M ≤ T.length * (mA * (nB * (mB * (nC * (W * (mC * M)))))) := by
  have k : ∀ {τ : Type _} (L : List τ) (g : τ → ℕ) (n m : ℕ), L.length ≤ n → (∀ t ∈ L, g t ≤ m) → (L.map g).sum ≤ n * m := fun L g n m hn hm => by
    have := List.sum_le_card_nsmul (L.map g) m (fun y hy => by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy; exact hm t ht)
    rw [List.length_map, smul_eq_mul] at this; exact this.trans (Nat.mul_le_mul_right _ hn)
  refine k T _ _ _ le_rfl fun A hA => ?_
  obtain ⟨a1, a2, a3⟩ := h A hA
  refine Nat.mul_le_mul a1 (k A.2 _ _ _ a2 fun B hB => ?_)
  obtain ⟨b1, b2, b3⟩ := a3 B hB
  refine Nat.mul_le_mul b1 (k B.2 _ _ _ b2 fun C hC => ?_)
  obtain ⟨c1, c2⟩ := b3 C hC
  exact Nat.mul_le_mul c1 (Nat.mul_le_mul_right _ c2)

theorem Quad.size_append (T U : Quad a b c d) (M : ℕ) : Quad.size (T ++ U) M = T.size M + U.size M := by simp [Quad.size]

theorem Quad.val_eq {R : Type*} [CommRing R] (T : Quad a b c d) (x : Fin a → R) (y : Fin b → R) (z : Fin c → R) (w : Fin d → R) :
    T.val x y z w = ∑ i, ∑ j, ∑ k, ∑ l, (T.coef i j k l : R) * (x i * (y j * (z k * w l))) := by
  have s3 : ∀ L : List (ℤ × (Fin c → ℤ) × (Fin d → ℤ)), (L.map fun C => (C.1 : R) * (dot C.2.1 z * dot C.2.2 w)).sum = ∑ k, ∑ l, ((L.map fun C => C.1 * (C.2.1 k * C.2.2 l)).sum : ℤ) * (z k * w l) := fun L => by
    induction L with
    | nil => simp
    | cons C L ih =>
      rw [List.map_cons, List.sum_cons, ih, dot_eq, dot_eq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [List.map_cons, List.sum_cons]; push_cast; ring
  have s2 : ∀ L : List ((Fin b → ℤ) × List (ℤ × (Fin c → ℤ) × (Fin d → ℤ))), (L.map fun B => dot B.1 y * (B.2.map fun C => (C.1 : R) * (dot C.2.1 z * dot C.2.2 w)).sum).sum
      = ∑ j, ∑ k, ∑ l, ((L.map fun B => B.1 j * (B.2.map fun C => C.1 * (C.2.1 k * C.2.2 l)).sum).sum : ℤ) * (y j * (z k * w l)) := fun L => by
    induction L with
    | nil => simp
    | cons B L ih =>
      rw [List.map_cons, List.sum_cons, ih, s3, dot_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [List.map_cons, List.sum_cons]; push_cast; ring
  rw [Quad.val]
  induction T with
  | nil => simp [Quad.coef]
  | cons A T ih =>
    rw [List.map_cons, List.sum_cons, ih, s2, dot_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Quad.coef, List.map_cons, List.sum_cons]; push_cast; ring

/-- The same whole number, written out: the kernel keeps a number and not the way to it. -/
def out (z : ℤ) : ℤ := match z with
  | Int.ofNat n => Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun k _ => Int.ofNat k.succ) n
  | Int.negSucc n => Nat.rec (motive := fun _ => ℤ) (Int.negSucc 0) (fun k _ => Int.negSucc k.succ) n

theorem out_eq (z : ℤ) : out z = z := by
  rcases z with n | n <;> cases n <;> rfl

/-- A sum, written out at every step. -/
def outSum : List ℤ → ℤ
  | [] => 0
  | a :: L => out (a + outSum L)

theorem outSum_eq (L : List ℤ) : outSum L = L.sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [outSum, out_eq, ih, List.sum_cons]

/-- `dot` for the kernel. -/
def dotZ {n : ℕ} (A x : Fin n → ℤ) : ℤ := outSum ((List.finRange n).map fun i => out (A i * x i))

theorem dotZ_eq {n : ℕ} (A x : Fin n → ℤ) : dotZ A x = dot A x := by simp only [dotZ, outSum_eq, out_eq, dot, Int.cast_id]

/-- A nest of numbers: products of a number with a sum of products of a number with a sum. -/
abbrev Nest := List (ℤ × List (ℤ × List ℤ))

/-- Its value, for the kernel. -/
def Nest.val (N : Nest) : ℤ := outSum (N.map fun A => out (A.1 * outSum (A.2.map fun B => out (B.1 * outSum B.2))))

/-- The place `β^(n i)` of the coordinate `i`. -/
def place (β n : ℕ) {m : ℕ} (i : Fin m) : ℤ := ((β ^ (n * i.val) : ℕ) : ℤ)

/-- **A form that is 0 at one point is 0**, when the point is made of powers of a number above twice the size of the form. -/
theorem Quad.zero (T : Quad a b c d) {β M : ℕ} (hM : ∀ A ∈ T, ∀ B ∈ A.2, ∀ C ∈ B.2, WaysJoins.size C.2.2 ≤ M) (hs : 2 * T.size M < β) (h : T.val (R := ℤ) (place β (b * (c * d))) (place β (c * d)) (place β d) (place β 1) = 0)
    {R : Type*} [CommRing R] (x : Fin a → R) (y : Fin b → R) (z : Fin c → R) (w : Fin d → R) : T.val x y z w = 0 := by
  have small : ∀ i j k l, 2 * |T.coef i j k l| < (β : ℤ) := fun i j k l => by have := T.coef_le hM i j k l; rw [Int.abs_eq_natAbs]; omega
  -- all coefficients as the digits of one number
  let e : Fin (a * (b * (c * d))) ≃ Fin a × (Fin b × (Fin c × Fin d)) := finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm)))
  have z0 := digits_zero (β := (β : ℤ)) (a * (b * (c * d))) (fun n => T.coef (e n).1 (e n).2.1 (e n).2.2.1 (e n).2.2.2) (fun n => small _ _ _ _) (by
    rw [Quad.val_eq] at h
    rw [← h, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have v : (e.symm (i, j, k, l)).val = l.val + d * k.val + (c * d) * j.val + (b * (c * d)) * i.val := by simp [e, finProdFinEquiv]
    rw [Equiv.apply_symm_apply, v]; simp only [Int.cast_id, place, one_mul, Nat.cast_pow, pow_add]; ring)
  have all : ∀ i j k l, T.coef i j k l = 0 := fun i j k l => by have := z0 (e.symm (i, j, k, l)); rwa [Equiv.apply_symm_apply] at this
  rw [Quad.val_eq]; simp [all]

theorem Nest.val_append (N K : Nest) : Nest.val (N ++ K) = N.val + K.val := by simp [Nest.val, outSum_eq]

/-! ## Sums over lists -/

theorem Quad.val_append {R : Type*} [CommRing R] (T U : Quad a b c d) (x : Fin a → R) (y : Fin b → R) (z : Fin c → R) (w : Fin d → R) : Quad.val (T ++ U) x y z w = T.val x y z w + U.val x y z w := by simp [Quad.val]

theorem sum_map_fin {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) : ((List.finRange n).map f).sum = ∑ i, f i := by rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem sum_flat_fin {τ M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → List τ) (g : τ → M) : (((List.finRange n).flatMap f).map g).sum = ∑ i, ((f i).map g).sum := by
  rw [← sum_map_fin]; induction List.finRange n with
  | nil => rfl
  | cons i L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

end RH.WaysJoins
