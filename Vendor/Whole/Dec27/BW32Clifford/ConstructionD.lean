import Vendor.Whole.Dec27.BW32Clifford.KochVenkov

/-!
# The Barnes–Wall lattice in Construction D is the tree's `L32rm`

**Construction D** on the Reed–Muller codes `RM(1, 5) ⊂ RM(3, 5)` is the lattice `RM(1, 5) + 2 RM(3, 5) + 4ℤ³²` (`bwD`):
the vectors `lift a + 2e` with `a ∈ RM(1, 5)` and `e mod 2 ∈ RM(3, 5)`. With the form `¼ x · y` it is the Barnes–Wall
lattice `BW₃₂` in the form of Barnes–Wall, Forney and Conway–Sloane (SPLAG Ch. 8). The tree's rootless lattice `L32rm` is
Koch and Venkov's `Λ(RM(2, 5))`, glued from `RM(2, 5)`.

**`J_bwD`: for every qubit `k`, `J_k(bwD) = L32rm`**, where `J_k = X_{e_k} + Z_{e_k}` is `√2` times the Hadamard gate on
qubit `k` (`J_J`: `J_k² = 2`). So the two constructions are one lattice, `J_k` an isometry from `¼ x · y` to `⅛ x · y`:
`BW₃₂ = Λ(RM(2, 5))`, the identification the Nebe–Sloane catalogue records as `KV32RM` (`LAMBDA(RM)=BW32`).

The proof is degree counting on the cube (`RH.BW32Clifford.Cube`): the derivative along `e_k` lowers the degree
(`W_deriv`), a product with an affine word raises it by one (`W_mul`), `RM(r, 5) ⊥ RM(s, 5)` for `r + s < 5` (`W_orth`),
`RM(2, 5)` is doubly even (`W_doublyEven`) and `RM(3, 5) = RM(1, 5)^⊥` (`W_dual`).
-/

set_option autoImplicit false

namespace RH.BW32Clifford

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent RH.RootlessRungs

attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

/-! ## 1. Bits as integers -/

theorem val_add_eq (u w : ZMod 2) : (u.val : ℤ) + w.val = (u + w).val + 2 * (u * w).val := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases w with rfl | rfl <;> rfl

theorem val_add_one (u : ZMod 2) : ((u + 1).val : ℤ) = 1 - u.val := by
  rcases zmod2_cases u with rfl | rfl <;> rfl

theorem val_one_add (u : ZMod 2) : ((1 + u).val : ℤ) = 1 - u.val := by
  rcases zmod2_cases u with rfl | rfl <;> rfl

theorem val_mul (u w : ZMod 2) : ((u * w).val : ℤ) = u.val * w.val := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases w with rfl | rfl <;> rfl

theorem cast_val (u : ZMod 2) : (((u.val : ℕ) : ℤ) : ZMod 2) = u := by
  rcases zmod2_cases u with rfl | rfl <;> rfl

theorem cast_sgnZ (u : ZMod 2) : ((sgnZ u : ℤ) : ZMod 2) = 1 := by
  rcases zmod2_cases u with rfl | rfl <;> rfl

theorem sgnZ_eq (u : ZMod 2) : sgnZ u = 1 - 2 * (u.val : ℤ) := rfl

theorem sgnZ_add_one (u : ZMod 2) : sgnZ (u + 1) = -sgnZ u := by
  rcases zmod2_cases u with rfl | rfl <;> rfl

theorem two_dvd_of_cast {t : ℤ} (h : (t : ZMod 2) = 0) : (2 : ℤ) ∣ t :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd t 2).1 h

/-- `lift a + lift b = lift (a + b) + 2 lift (ab)`. -/
theorem lift_add {n : ℕ} (a b : Fin n → ZMod 2) :
    lift a + lift b = lift (a + b) + (2 : ℤ) • lift (fun x => a x * b x) := by
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift]
  exact val_add_eq _ _

theorem sum_lift {n : ℕ} (w : Fin n → ZMod 2) : ∑ x, lift w x = (wt w : ℤ) := by
  rw [wt_eq_sum_val, Nat.cast_sum]
  rfl

theorem redN_lift_apply {n : ℕ} (w : Fin n → ZMod 2) (x : Fin n) : ((lift w x : ℤ) : ZMod 2) = w x :=
  cast_val _

/-! ## 2. The Hadamard gate on one qubit, times `√2` -/

theorem dot5_ek (k : Fin 5) (p : Fin 5 → ZMod 2) : dot5 (ek k) p = p k := by
  simp [dot5, Pi.single_apply]

theorem tr_tr (a : Fin 5 → ZMod 2) (x : Fin 32) : tr a (tr a x) = x := by
  apply P.injective
  rw [P_tr, P_tr, add_assoc]
  have : a + a = 0 := funext fun i => zmod2_add_self (a i)
  rw [this, add_zero]

theorem P_tr_k (k : Fin 5) (x : Fin 32) : P (tr (ek k) x) k = P x k + 1 := by
  rw [P_tr, Pi.add_apply]
  simp [ek]

/-- **`J_k = X_{e_k} + Z_{e_k}`**, which is `√2 · h` on qubit `k` (`h` the Hadamard matrix `(1/√2)[[1, 1], [1, −1]]`). -/
noncomputable def J (k : Fin 5) (v : Fin 32 → ℤ) : Fin 32 → ℤ := fun x => pX (ek k) v x + pZ (ek k) v x

theorem J_apply (k : Fin 5) (v : Fin 32 → ℤ) (x : Fin 32) :
    J k v x = v (tr (ek k) x) + sgnZ (P x k) * v x := by
  simp only [J, pX, pZ, dot5_ek]

/-- `J_k` as an additive map. -/
noncomputable def Jhom (k : Fin 5) : (Fin 32 → ℤ) →+ (Fin 32 → ℤ) where
  toFun := J k
  map_zero' := by funext x; simp [J_apply]
  map_add' u v := by funext x; simp only [J_apply, Pi.add_apply]; ring

theorem J_add (k : Fin 5) (u v : Fin 32 → ℤ) : J k (u + v) = J k u + J k v := (Jhom k).map_add u v

theorem J_smul (k : Fin 5) (c : ℤ) (v : Fin 32 → ℤ) : J k (c • v) = c • J k v := by
  funext x
  simp only [J_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **`J_k² = 2`**: `(X + Z)² = X² + Z² + (XZ + ZX) = 2`. -/
theorem J_J (k : Fin 5) (v : Fin 32 → ℤ) : J k (J k v) = (2 : ℤ) • v := by
  funext x
  simp only [J_apply, tr_tr, P_tr_k, sgnZ_add_one, Pi.smul_apply, smul_eq_mul]
  have := sgnZ_mul_self (P x k)
  linear_combination v x * this

/-- `J_k` doubles dot products: `J_k / √2` is orthogonal. -/
theorem J_dot (k : Fin 5) (u v : Fin 32 → ℤ) : J k u ⬝ᵥ J k v = 2 * (u ⬝ᵥ v) := by
  have hs : ∀ x, sgnZ (P x k) * sgnZ (P x k) = 1 := fun x => sgnZ_mul_self _
  have hτ : ∑ x, u (tr (ek k) x) * v (tr (ek k) x) = ∑ x, u x * v x :=
    Equiv.sum_comp (tr (ek k)) (fun x => u x * v x)
  have hcross : ∑ x, u (tr (ek k) x) * (sgnZ (P x k) * v x) + ∑ x, sgnZ (P x k) * u x * v (tr (ek k) x) = 0 := by
    have h2 : ∑ x, sgnZ (P x k) * u x * v (tr (ek k) x) =
        ∑ x, sgnZ (P (tr (ek k) x) k) * u (tr (ek k) x) * v (tr (ek k) (tr (ek k) x)) :=
      (Equiv.sum_comp (tr (ek k)) (fun x => sgnZ (P x k) * u x * v (tr (ek k) x))).symm
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [tr_tr, P_tr_k, sgnZ_add_one]
    ring
  simp only [dotProduct, J_apply]
  have : ∀ x, (u (tr (ek k) x) + sgnZ (P x k) * u x) * (v (tr (ek k) x) + sgnZ (P x k) * v x) =
      u (tr (ek k) x) * v (tr (ek k) x) + u (tr (ek k) x) * (sgnZ (P x k) * v x) +
        sgnZ (P x k) * u x * v (tr (ek k) x) + (sgnZ (P x k) * sgnZ (P x k)) * (u x * v x) := fun x => by ring
  simp_rw [this, hs, one_mul, Finset.sum_add_distrib, hτ]
  linear_combination hcross

/-! ## 3. Construction D -/

/-- The words `1 + x_k`, in `RM(1, 5)`. -/
theorem W_oneAdd (k : Fin 5) : (fun x => 1 + P x k) ∈ W 1 :=
  add_mem (W_mono (Nat.zero_le 1) W_one) (W_coord k)

/-- **Construction D on `RM(1, 5) ⊂ RM(3, 5)`**: `RM(1, 5) + 2 RM(3, 5) + 4ℤ³²`, the vectors `lift a + 2e` with
`a ∈ RM(1, 5)` and `e mod 2 ∈ RM(3, 5)`. Closed under addition because `RM(1, 5) · RM(1, 5) ⊆ RM(2, 5) ⊆ RM(3, 5)`. -/
noncomputable def bwD : AddSubgroup (Fin 32 → ℤ) where
  carrier := {d | ∃ a ∈ W 1, ∃ e : Fin 32 → ℤ, redN 32 e ∈ W 3 ∧ d = lift a + (2 : ℤ) • e}
  zero_mem' := ⟨0, zero_mem _, 0, by simp, by funext x; simp [lift]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, e, he, rfl⟩ ⟨a', ha', e', he', rfl⟩
    refine ⟨a + a', add_mem ha ha', lift (fun x => a x * a' x) + e + e', ?_, ?_⟩
    · have hm : (fun x => a x * a' x) ∈ W 3 := W_mono (by norm_num) (W_mul ha ha')
      have : redN 32 (lift (fun x => a x * a' x) + e + e') = (fun x => a x * a' x) + redN 32 e + redN 32 e' := by
        rw [map_add, map_add, redN_lift]
      rw [this]
      exact add_mem (add_mem hm he) he'
    · have h := lift_add a a'
      calc lift a + (2 : ℤ) • e + (lift a' + (2 : ℤ) • e') = (lift a + lift a') + (2 : ℤ) • (e + e') := by
            rw [smul_add]; abel
        _ = lift (a + a') + (2 : ℤ) • (lift (fun x => a x * a' x) + e + e') := by
            rw [h, smul_add, smul_add]; abel
  neg_mem' := by
    rintro _ ⟨a, ha, e, he, rfl⟩
    refine ⟨a, ha, -lift a - e, ?_, ?_⟩
    · have : redN 32 (-lift a - e) = -a - redN 32 e := by rw [map_sub, map_neg, redN_lift]
      rw [this]
      exact sub_mem (neg_mem (W_mono (by norm_num) ha)) he
    · funext x
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring

theorem mem_bwD {d : Fin 32 → ℤ} :
    d ∈ bwD ↔ ∃ a ∈ W 1, ∃ e : Fin 32 → ℤ, redN 32 e ∈ W 3 ∧ d = lift a + (2 : ℤ) • e := Iff.rfl

/-! ## 4. `J_k` maps Construction D into `L32rm` -/

section Forward

variable (k : Fin 5)

/-- `Σ J_k e = 2 Σ (1 − x_k) e`. -/
theorem sum_J (e : Fin 32 → ℤ) : ∑ x, J k e x = 2 * ∑ x, (1 - ((P x k).val : ℤ)) * e x := by
  simp only [J_apply, Finset.sum_add_distrib, Equiv.sum_comp (tr (ek k)) e, sgnZ_eq, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `J_k e mod 2` is the derivative of `e mod 2`. -/
theorem redN_J (e : Fin 32 → ℤ) : redN 32 (J k e) = fun x => redN 32 e (tr (ek k) x) + redN 32 e x := by
  funext x
  simp only [redN_apply, J_apply]
  push_cast
  rw [cast_sgnZ, one_mul]

/-- For `e mod 2 ∈ RM(3, 5)`: `J_k e mod 2 ∈ RM(2, 5)` and `4 ∣ 2 Σ (1 − x_k) e`. -/
theorem J_e_props {e : Fin 32 → ℤ} (he : redN 32 e ∈ W 3) :
    redN 32 (J k e) ∈ W 2 ∧ (4 : ℤ) ∣ ∑ x, J k e x := by
  refine ⟨?_, ?_⟩
  · rw [redN_J]
    exact W_deriv k he
  · rw [sum_J]
    have h2 : (2 : ℤ) ∣ ∑ x, (1 - ((P x k).val : ℤ)) * e x := by
      apply two_dvd_of_cast
      push_cast
      have := W_orth (r := 3) (s := 1) (by norm_num) he (W_oneAdd k)
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ZMod.natCast_zmod_val, redN_apply, mul_comm, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    obtain ⟨t, ht⟩ := h2
    exact ⟨t, by rw [ht]; ring⟩

/-- **`J_k(bwD) ⊆ L32rm`.** -/
theorem J_mem_of_bwD {d : Fin 32 → ℤ} (hd : d ∈ bwD) : J k d ∈ L32rm := by
  obtain ⟨a, ha, e, he, rfl⟩ := hd
  obtain ⟨hJe2, hJe4⟩ := J_e_props k he
  obtain ⟨β, hβ⟩ := W_zero_const (W_deriv (r := 0) k ha)
  have hβ' : ∀ x, a (tr (ek k) x) = a x + β := by
    intro x
    have := hβ x
    rw [← tr_apply] at this
    linear_combination this - (a x) * zmod2_two
  rw [J_add, J_smul]
  rw [mem_L32rm]
  rcases zmod2_cases β with h0 | h1
  · -- `a` does not involve `x_k`: `J_k (lift a) = 2 lift ((1 + x_k) a)`
    subst h0
    have hJa : J k (lift a) = (2 : ℤ) • lift (fun x => (1 + P x k) * a x) := by
      funext x
      simp only [J_apply, lift, hβ', add_zero, Pi.smul_apply, smul_eq_mul, val_mul, val_one_add, sgnZ_eq]
      ring
    refine ⟨lift (fun x => (1 + P x k) * a x) + J k e, ⟨?_, ?_⟩, Or.inl ?_⟩
    · rw [map_add, redN_lift]
      have : (fun x => (1 + P x k) * a x) ∈ W 2 := by
        have := W_mul ha (W_oneAdd k)
        simpa only [mul_comm] using this
      exact add_mem this hJe2
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, sum_lift]
      have h4 := W_doublyEven (show (fun x => (1 + P x k) * a x) ∈ W 2 by
        have := W_mul ha (W_oneAdd k)
        simpa only [mul_comm] using this)
      obtain ⟨t, ht⟩ := h4
      obtain ⟨t', ht'⟩ := hJe4
      exact ⟨t + t', by rw [ht', ht]; push_cast; ring⟩
    · rw [hJa]
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dblV]
      ring
  · -- `a` involves `x_k`: `J_k (lift a) = 𝟙 − 2 lift (x_k a)`
    subst h1
    have hJa : J k (lift a) = onesV 32 + (2 : ℤ) • (-lift (fun x => P x k * a x)) := by
      funext x
      simp only [J_apply, lift, hβ', val_add_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, onesV,
        val_mul, sgnZ_eq]
      ring
    have hka : (fun x => P x k * a x) ∈ W 2 := by
      have := W_mul ha (W_coord k)
      simpa only [mul_comm] using this
    refine ⟨-lift (fun x => P x k * a x) + J k e, ⟨?_, ?_⟩, Or.inr ?_⟩
    · rw [map_add, map_neg, redN_lift]
      have : -(fun x => P x k * a x) = fun x => P x k * a x := by
        funext x
        exact ZMod.neg_eq_self_mod_two _
      rw [this]
      exact add_mem hka hJe2
    · simp only [Pi.add_apply, Pi.neg_apply]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_lift]
      obtain ⟨t, ht⟩ := W_doublyEven hka
      obtain ⟨t', ht'⟩ := hJe4
      exact ⟨t' - t, by rw [ht', ht]; push_cast; ring⟩
    · rw [hJa]
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, glV, onesV, Pi.neg_apply]
      ring

end Forward

/-! ## 5. Every vector of `L32rm` comes from Construction D -/

section Backward

variable (k : Fin 5)

/-- **The key step.** For `y mod 2 = c ∈ RM(2, 5)` and `4 ∣ Σ y`: `J_k y = lift (∂_k c) + 2e` with `e mod 2 ∈ RM(3, 5)`. -/
theorem J_split {y : Fin 32 → ℤ} (hc : redN 32 y ∈ W 2) (h4 : (4 : ℤ) ∣ ∑ i, y i) :
    ∃ e : Fin 32 → ℤ, redN 32 e ∈ W 3 ∧
      J k y = lift (fun x => redN 32 y (tr (ek k) x) + redN 32 y x) + (2 : ℤ) • e := by
  -- `y = lift c + 2f`, `c = y mod 2`
  have hy : ∀ x, y x = lift (redN 32 y) x + 2 * (y x / 2) := by
    intro x
    have h1 : lift (redN 32 y) x = y x % 2 := by
      simp only [lift, redN_apply]
      exact ZMod.val_intCast (y x)
    rw [h1]
    have := Int.mul_ediv_add_emod (y x) 2
    linarith
  refine ⟨fun x => lift (fun x => redN 32 y (tr (ek k) x) * redN 32 y x) x - ((P x k).val : ℤ) * lift (redN 32 y) x +
    y (tr (ek k) x) / 2 + sgnZ (P x k) * (y x / 2), ?_, ?_⟩
  · -- `e mod 2 ⊥ RM(1, 5)`, so `e mod 2 ∈ RM(3, 5)`
    set c := redN 32 y with hcdef
    set f : Fin 32 → ℤ := fun x => y x / 2 with hf
    apply W_dual
    intro ℓ hℓ
    have hred : ∀ x, redN 32 (fun x => lift (fun x => c (tr (ek k) x) * c x) x - ((P x k).val : ℤ) * lift c x +
        f (tr (ek k) x) + sgnZ (P x k) * f x) x =
        c (tr (ek k) x) * c x + P x k * c x + (redN 32 f (tr (ek k) x) + redN 32 f x) := by
      intro x
      simp only [redN_apply, lift]
      push_cast
      simp only [ZMod.natCast_zmod_val, cast_sgnZ, one_mul, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
      ring
    have hid : ∀ x, c (tr (ek k) x) * c x = c x + c x * (c (tr (ek k) x) + c x) := fun x => by
      linear_combination -(zmod2_mul_self (c x)) - (c x) * zmod2_two
    have hdc : (fun x => c (tr (ek k) x) + c x) ∈ W 1 := W_deriv (r := 1) k hc
    have h1 : ∑ x, c x * ℓ x = 0 := W_orth (r := 2) (s := 1) (by norm_num) hc hℓ
    have h2 : ∑ x, c x * ((c (tr (ek k) x) + c x) * ℓ x) = 0 :=
      W_orth (r := 2) (s := 2) (by norm_num) hc (W_mul hdc hℓ)
    have h3 : ∑ x, c x * (P x k * ℓ x) = 0 := W_orth (r := 2) (s := 2) (by norm_num) hc (W_mul (W_coord k) hℓ)
    -- the derivative of `ℓ` is a constant `γ`, and `Σ f` is even
    obtain ⟨γ, hγ⟩ := W_zero_const (W_deriv (r := 0) k hℓ)
    have hγ' : ∀ x, ℓ (tr (ek k) x) + ℓ x = γ := fun x => by
      have := hγ x
      rwa [← tr_apply] at this
    have hfsum : ∑ x, redN 32 f x = 0 := by
      have hs : ∑ i, y i = (wt c : ℤ) + 2 * ∑ x, f x := by
        rw [Finset.sum_congr rfl fun x _ => hy x, Finset.sum_add_distrib, sum_lift, ← Finset.mul_sum]
      obtain ⟨t, ht⟩ := W_doublyEven hc
      have h2f : (2 : ℤ) ∣ ∑ x, f x := by
        obtain ⟨u, hu⟩ := h4
        refine ⟨u - t, ?_⟩
        have : (wt c : ℤ) = 4 * t := by exact_mod_cast ht
        linarith
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h2f
      push_cast at this
      simpa only [redN_apply] using this
    have hf3 : ∑ x, (redN 32 f (tr (ek k) x) + redN 32 f x) * ℓ x = 0 := by
      have hsw : ∑ x, redN 32 f (tr (ek k) x) * ℓ x = ∑ x, redN 32 f x * ℓ (tr (ek k) x) := by
        have := Equiv.sum_comp (tr (ek k)) (fun x => redN 32 f x * ℓ (tr (ek k) x))
        simp only [tr_tr] at this
        exact this
      have hγs : ∀ x, redN 32 f x * ℓ (tr (ek k) x) + redN 32 f x * ℓ x = redN 32 f x * γ := fun x => by
        rw [← mul_add, hγ']
      rw [Finset.sum_congr rfl fun x _ => add_mul _ _ _, Finset.sum_add_distrib, hsw, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun x _ => hγs x, ← Finset.sum_mul, hfsum, zero_mul]
    have key : ∀ x, redN 32 (fun x => lift (fun x => c (tr (ek k) x) * c x) x - ((P x k).val : ℤ) * lift c x +
        f (tr (ek k) x) + sgnZ (P x k) * f x) x * ℓ x =
        c x * ℓ x + c x * ((c (tr (ek k) x) + c x) * ℓ x) + c x * (P x k * ℓ x) +
          (redN 32 f (tr (ek k) x) + redN 32 f x) * ℓ x := fun x => by
      rw [hred x]
      linear_combination (ℓ x) * hid x
    rw [Finset.sum_congr rfl fun x _ => key x]
    simp only [Finset.sum_add_distrib, h1, h2, h3, hf3, add_zero]
  · -- the identity `J_k y = lift (∂c) + 2e`
    funext x
    have hl := congrFun (lift_add (fun x => redN 32 y (tr (ek k) x)) (redN 32 y)) x
    have hyτ := hy (tr (ek k) x)
    have hyx := hy x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift] at hl hyτ hyx
    simp only [J_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift, sgnZ_eq]
    linear_combination hyτ + (1 - 2 * ((P x k).val : ℤ)) * hyx + hl

/-- **`L32rm ⊆ J_k(bwD)`.** -/
theorem exists_bwD_of_mem {z : Fin 32 → ℤ} (hz : z ∈ L32rm) : ∃ d ∈ bwD, J k d = z := by
  obtain ⟨y, ⟨hc, h4⟩, rfl | rfl⟩ := mem_L32rm.1 hz
  · obtain ⟨e, he, hJ⟩ := J_split k hc h4
    refine ⟨J k y, ⟨_, W_deriv (r := 1) k hc, e, he, hJ⟩, ?_⟩
    rw [J_J]
    funext x
    simp [dblV]
  · obtain ⟨e, he, hJ⟩ := J_split k hc h4
    set a := fun x => redN 32 y (tr (ek k) x) + redN 32 y x with ha
    have haW : a ∈ W 1 := W_deriv (r := 1) k hc
    refine ⟨lift (fun x => 1 + P x k) + J k y, ⟨(fun x => 1 + P x k) + a, add_mem (W_oneAdd k) haW,
      lift (fun x => (1 + P x k) * a x) + e, ?_, ?_⟩, ?_⟩
    · rw [map_add, redN_lift]
      exact add_mem (W_mono (by norm_num) (W_mul (W_oneAdd k) haW)) he
    · rw [hJ, ← add_assoc, lift_add, smul_add]
      abel
    · have hJl : J k (lift (fun x => 1 + P x k)) = onesV 32 := by
        funext x
        simp only [J_apply, lift, P_tr_k, onesV, sgnZ_eq]
        have h1 : ((1 + (P x k + 1)).val : ℤ) = (P x k).val := by
          rw [show (1 : ZMod 2) + (P x k + 1) = P x k by
            linear_combination zmod2_two]
        rw [h1, val_one_add]
        have := val_mul_self (P x k)
        linear_combination 2 * this
      rw [J_add, hJl, J_J]
      funext x
      simp [glV, onesV]

end Backward

/-- **Construction D on `RM(1, 5) ⊂ RM(3, 5)`, turned by `J_k`, is the tree's `L32rm`, for every qubit `k`.** -/
theorem J_bwD (k : Fin 5) : bwD.map (Jhom k) = L32rm := by
  ext z
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact J_mem_of_bwD k hd
  · intro hz
    obtain ⟨d, hd, rfl⟩ := exists_bwD_of_mem k hz
    exact ⟨d, hd, rfl⟩

end RH.BW32Clifford
