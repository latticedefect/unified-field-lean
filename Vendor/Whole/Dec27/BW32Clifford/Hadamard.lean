import Vendor.Whole.Dec27.BW32Clifford.ConstructionD

/-!
# The two-qubit Hadamard gate, and the Pauli-fixed `√2·BW₃₂`

`J_k = X_{e_k} + Z_{e_k}` is `√2` times the Hadamard gate `h = (1/√2)[[1, 1], [1, −1]]` on qubit `k`, so
`h ⊗ h` on qubits 0 and 1 is `hh = J₀ J₁ / 2` (`hh`). It is the generator of `Aut(BW₃₂)` outside the parabolic subgroup
(Nebe–Rains–Sloane, Theorem 2.2: `h ⊗ I` is in the Clifford group `𝒞₅` and not in `Aut(BW₃₂)`, `h ⊗ h` is in both).

**`hh` is a symmetry of `L32rm`, from Construction D at two qubits** (`hh_mem`): a vector of `L32rm` is `J₁ d` with
`d ∈ bwD` (`J_bwD 1`), so `J₀ J₁ (J₁ d) = 2 J₀ d` and `hh (J₁ d) = J₀ d ∈ J₀(bwD) = L32rm` (`J_bwD 0`). It is orthogonal
(`hh_dot`), an involution (`hh_hh`), and a Clifford element: it exchanges `X` and `Z` on qubits 0 and 1
(`hh_pX0`, `hh_pZ0`).

**The flag `2L ⊂ M ⊂ L`** (`flag`): `M = J₀(L32rm)` is `√2·L32rm` (`J_dot`), lies between `2L32rm` and `L32rm`
(`flag_le`, `two_le_flag`), does not depend on the qubit (`flag_eq`: `J_k(L32rm) = J₀(L32rm)` for every `k`, because
the `J_k` commute and `L32rm = J_k(bwD)` for each `k`), and is fixed by the whole Pauli group and by `hh`
(`flag_pX`, `flag_pZ`, `flag_hh`).

**In Griess's terms** (`literature/papers/griess2005pieces.pdf`, pages read and checked): `f_k = X_k Z_k` is a fourvolution in
the lower group `R ≅ 2₊^{1+10}` and `J_k = X_k(1 + f_k)`, so `M = L(1 − f_k) = L[1] = [L, R]` (Lemma 8.6, p. 26), and that it
does not depend on `k` is his commutator density (Corollary 7.5, pp. 23–24). By his Proposition 8.14 (p. 28) `L` and `L[1]`
are, up to scale, the only lattices invariant under `2₊^{1+10}Ω⁺(10, 2)`. `h ⊗ h` is his nonsplit involution of defect 1,
`η_{5,2,+}`, whose eigenlattices are `ssBW₈ ⊥ ssBW₈ = √2(E₈ ⊥ E₈)` (Griess, *Involutions on the Barnes–Wall lattices*,
Theorem 1.7, p. 4, `literature/papers/griess2006involutions.pdf`; the identification of `h ⊗ h` with `η_{5,2,+}` is by his
Notation 9.7 and Lemma 9.13, read by an agent).
-/

set_option autoImplicit false

namespace RH.BW32Clifford

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent RH.RootlessRungs

attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

/-! ## 1. The `J_k` commute, and exchange `X` and `Z` -/

theorem tr_comm (a b : Fin 5 → ZMod 2) (x : Fin 32) : tr a (tr b x) = tr b (tr a x) := by
  apply P.injective
  rw [P_tr, P_tr, P_tr, P_tr, add_assoc, add_assoc, add_comm a b]

theorem P_tr_ne {j k : Fin 5} (h : j ≠ k) (x : Fin 32) : P (tr (ek k) x) j = P x j := by
  rw [P_tr, Pi.add_apply]
  simp [ek, Pi.single_apply, h]

/-- **The `J_k` on different qubits commute.** -/
theorem J_comm {j k : Fin 5} (h : j ≠ k) (v : Fin 32 → ℤ) : J j (J k v) = J k (J j v) := by
  funext x
  simp only [J_apply, P_tr_ne h, P_tr_ne (Ne.symm h), tr_comm (ek j) (ek k)]
  ring

/-- `J_k X_k = Z_k J_k`. -/
theorem J_pX (k : Fin 5) (v : Fin 32 → ℤ) : J k (pX (ek k) v) = pZ (ek k) (J k v) := by
  funext x
  simp only [J_apply, pX, pZ, dot5_ek, tr_tr]
  have := sgnZ_mul_self (P x k)
  linear_combination (-(v x)) * this

/-- `J_k Z_k = X_k J_k`. -/
theorem J_pZ (k : Fin 5) (v : Fin 32 → ℤ) : J k (pZ (ek k) v) = pX (ek k) (J k v) := by
  funext x
  simp only [J_apply, pX, pZ, dot5_ek, tr_tr, P_tr_k, sgnZ_add_one]
  have := sgnZ_mul_self (P x k)
  linear_combination (v x) * this

theorem J_pX_ne {j k : Fin 5} (h : j ≠ k) (v : Fin 32 → ℤ) : J j (pX (ek k) v) = pX (ek k) (J j v) := by
  funext x
  simp only [J_apply, pX, P_tr_ne h, tr_comm (ek j) (ek k)]

theorem J_pZ_ne {j k : Fin 5} (h : j ≠ k) (v : Fin 32 → ℤ) : J j (pZ (ek k) v) = pZ (ek k) (J j v) := by
  funext x
  simp only [J_apply, pZ, dot5_ek, P_tr_ne (Ne.symm h)]
  ring

/-- `J_k` maps `L32rm` into itself. -/
theorem J_mem (k : Fin 5) {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : J k z ∈ L32rm := by
  have : J k z = pX (ek k) z + pZ (ek k) z := rfl
  rw [this]
  exact add_mem (pX_mem _ hz) (pZ_mem _ hz)

theorem L32rm_eq_J (k : Fin 5) {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : ∃ d ∈ bwD, J k d = z := by
  rw [← J_bwD k] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  exact ⟨d, hd, rfl⟩

/-! ## 2. `h ⊗ h` -/

/-- **`h ⊗ h` on qubits 0 and 1**: `J₀ J₁ / 2`. -/
noncomputable def hh (v : Fin 32 → ℤ) : Fin 32 → ℤ := fun x => J 0 (J 1 v) x / 2

/-- On `L32rm`, `J₀ J₁ z = 2 hh z` and `hh z = J₀ d` where `z = J₁ d`. -/
theorem hh_spec {z : Fin 32 → ℤ} (hz : z ∈ L32rm) :
    J 0 (J 1 z) = (2 : ℤ) • hh z ∧ ∃ d ∈ bwD, J 1 d = z ∧ hh z = J 0 d := by
  obtain ⟨d, hd, rfl⟩ := L32rm_eq_J 1 hz
  have h2 : J 0 (J 1 (J 1 d)) = (2 : ℤ) • J 0 d := by rw [J_J, J_smul]
  have hhd : hh (J 1 d) = J 0 d := by
    funext x
    simp only [hh, h2, Pi.smul_apply, smul_eq_mul]
    omega
  exact ⟨by rw [h2, hhd], d, hd, rfl, hhd⟩

/-- **`h ⊗ h` is a symmetry of `L32rm`**: `hh (J₁ d) = J₀ d`, and `J₀(bwD) = L32rm`. -/
theorem hh_mem {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : hh z ∈ L32rm := by
  obtain ⟨-, d, hd, -, he⟩ := hh_spec hz
  rw [he, ← J_bwD 0]
  exact ⟨d, hd, rfl⟩

/-- **`h ⊗ h` is orthogonal.** -/
theorem hh_dot {z z' : Fin 32 → ℤ} (hz : z ∈ L32rm) (hz' : z' ∈ L32rm) : hh z ⬝ᵥ hh z' = z ⬝ᵥ z' := by
  have h1 := (hh_spec hz).1
  have h2 := (hh_spec hz').1
  have h := J_dot 0 (J 1 z) (J 1 z')
  rw [J_dot 1, h1, h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **`h ⊗ h` is an involution** on `L32rm`. -/
theorem hh_hh {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : hh (hh z) = z := by
  have h1 := (hh_spec hz).1
  have h2 := (hh_spec (hh_mem hz)).1
  have h4 : J 0 (J 1 (J 0 (J 1 z))) = (4 : ℤ) • z := by
    rw [J_comm (show (1 : Fin 5) ≠ 0 by decide), J_J, J_J, smul_smul]
    norm_num
  rw [h1, J_smul, J_smul, h2] at h4
  funext x
  have := congrFun h4 x
  simp only [Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- **`h ⊗ h` exchanges `X` and `Z` on qubit 0**: `hh X₀ = Z₀ hh`. -/
theorem hh_pX0 {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : hh (pX (ek 0) z) = pZ (ek 0) (hh z) := by
  have h := (hh_spec (pX_mem (ek 0) hz)).1
  rw [J_pX_ne (show (1 : Fin 5) ≠ 0 by decide), J_pX, (hh_spec hz).1] at h
  funext x
  have := congrFun h x
  simp only [pZ, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

/-- **`h ⊗ h` exchanges `Z` and `X` on qubit 0**: `hh Z₀ = X₀ hh`. -/
theorem hh_pZ0 {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : hh (pZ (ek 0) z) = pX (ek 0) (hh z) := by
  have h := (hh_spec (pZ_mem (ek 0) hz)).1
  rw [J_pZ_ne (show (1 : Fin 5) ≠ 0 by decide), J_pZ, (hh_spec hz).1] at h
  funext x
  have := congrFun h x
  simp only [pX, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

/-! ## 3. The flag `2L ⊂ M ⊂ L` -/

/-- **`M = J₀(L32rm)`**, a copy of `√2·L32rm`. -/
noncomputable def flag : AddSubgroup (Fin 32 → ℤ) := L32rm.map (Jhom 0)

theorem flag_le : flag ≤ L32rm := by
  rintro _ ⟨z, hz, rfl⟩
  exact J_mem 0 hz

theorem two_le_flag {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : (2 : ℤ) • z ∈ flag :=
  ⟨J 0 z, J_mem 0 hz, J_J 0 z⟩

/-- **`M` does not depend on the qubit**: `J_k(L32rm) = J₀(L32rm)` for every `k`. -/
theorem flag_eq (k : Fin 5) : L32rm.map (Jhom k) = flag := by
  by_cases hk : k = 0
  · subst hk
    rfl
  have hc : (Jhom k).comp (Jhom 0) = (Jhom 0).comp (Jhom k) := by
    exact AddMonoidHom.ext fun v => J_comm hk v
  rw [flag]
  conv_lhs => rw [← J_bwD 0]
  conv_rhs => rw [← J_bwD k]
  rw [AddSubgroup.map_map, AddSubgroup.map_map, hc]

theorem mem_flag_k (k : Fin 5) {m : Fin 32 → ℤ} (hm : m ∈ flag) : ∃ z ∈ L32rm, J k z = m := by
  rw [← flag_eq k] at hm
  obtain ⟨z, hz, rfl⟩ := hm
  exact ⟨z, hz, rfl⟩

theorem J_mem_flag (k : Fin 5) {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : J k z ∈ flag := by
  rw [← flag_eq k]
  exact ⟨z, hz, rfl⟩

theorem flag_pX_gen (k : Fin 5) {m : Fin 32 → ℤ} (hm : m ∈ flag) : pX (ek k) m ∈ flag := by
  obtain ⟨z, hz, rfl⟩ := mem_flag_k k hm
  rw [← J_pZ]
  exact J_mem_flag k (pZ_mem _ hz)

theorem flag_pZ_gen (k : Fin 5) {m : Fin 32 → ℤ} (hm : m ∈ flag) : pZ (ek k) m ∈ flag := by
  obtain ⟨z, hz, rfl⟩ := mem_flag_k k hm
  rw [← J_pX]
  exact J_mem_flag k (pX_mem _ hz)

theorem ek_sum (a : Fin 5 → ZMod 2) : a = ∑ i, (if a i = 1 then ek i else 0) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rcases zmod2_cases (a j) with h | h <;> simp [h, ek]
  · intro i _ hij
    split_ifs <;> simp [ek, Ne.symm hij]
  · simp

/-- **`M` is fixed by every `X_a`.** -/
theorem flag_pX (a : Fin 5 → ZMod 2) {m : Fin 32 → ℤ} (hm : m ∈ flag) : pX a m ∈ flag := by
  rw [ek_sum a]
  induction (Finset.univ : Finset (Fin 5)) using Finset.induction_on generalizing m with
  | empty => simpa [pX_zero] using hm
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ← pX_pX]
    split_ifs
    · exact flag_pX_gen j (ih hm)
    · rw [pX_zero]
      exact ih hm

/-- **`M` is fixed by every `Z_b`.** -/
theorem flag_pZ (b : Fin 5 → ZMod 2) {m : Fin 32 → ℤ} (hm : m ∈ flag) : pZ b m ∈ flag := by
  rw [ek_sum b]
  induction (Finset.univ : Finset (Fin 5)) using Finset.induction_on generalizing m with
  | empty => simpa [pZ_zero] using hm
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ← pZ_pZ]
    split_ifs
    · exact flag_pZ_gen j (ih hm)
    · rw [pZ_zero]
      exact ih hm

/-- **`M` is fixed by `h ⊗ h`**: `hh (J₂ z) = J₂ (hh z)`. -/
theorem flag_hh {m : Fin 32 → ℤ} (hm : m ∈ flag) : hh m ∈ flag := by
  obtain ⟨z, hz, rfl⟩ := mem_flag_k 2 hm
  have hc : J 0 (J 1 (J 2 z)) = J 2 (J 0 (J 1 z)) := by
    rw [J_comm (show (1 : Fin 5) ≠ 2 by decide), J_comm (show (0 : Fin 5) ≠ 2 by decide)]
  have he : hh (J 2 z) = J 2 (hh z) := by
    funext x
    have := congrFun hc x
    rw [(hh_spec hz).1, J_smul] at this
    simp only [hh, this, Pi.smul_apply, smul_eq_mul]
    omega
  rw [he]
  exact J_mem_flag 2 (hh_mem hz)

end RH.BW32Clifford
