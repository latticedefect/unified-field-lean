import Vendor.Whole.Dec25.EichlerHurwitz.HurwitzRep

/-!
# The 24 Hurwitz units: invariance, the projection, the dimension of the invariants for every `n`

Part A3 of the link between ym_gap's half-step sums and the Hecke eigenvalues of level 2.

**Used by name.** From `Vendor/Nov02/DLadderFour.lean`: `S`, `mem_S`, `card_S_one` (24 units), `unit_left`,
`unit_right`, `nrm_mul`, `nrm_hstar`, and for the units' traces the doubled coordinates `dbl`, `sq4_dbl`,
`dbl_injective`, `exists_dbl` and the 24 points `T4` of `ℤ⁴` of norm 4 with `mem_T4`. From `HurwitzRep.lean`: `ρ`, `ρ_mul`,
`B`, `trace_B`, `heckeTr`, `htr`. The tree's `RH.LefschetzTau.symTrace`.

**Here**, for every `n` and `m`:
* `ρ_unit_mul_B`, `B_mul_ρ_unit`: `ρ(u) B(m) = B(m) = B(m) ρ(u)` for the 24 units `u` (left and right multiplication by
  a unit permute `S m`: `sum_S_unit_mul`, `sum_S_mul_unit`).
* `P n = B n 1 / 24`: **`P_mul_P`** (idempotent), `P_mul_B`, `B_mul_P`, **`B_eq_P_mul_B_mul_P`**; `mem_range_P_iff`: the
  range of `P n` is the space of vectors fixed by all 24 units.
* The units by trace (`sum_S_one_eq_T4`, `sum_T4`, by the kernel on the 24 points of `T4`): one of trace `−2`, eight of `−1`,
  six of `0`, eight of `1`, one of `2`. The characters at those traces for every `n` (`symTrace_two_one`,
  `symTrace_neg_two_one`, `symTrace_zero_one`, `symTrace_one_one`, `symTrace_neg_one_one`: periods 1, 2, 4, 6, 6).
* **`heckeTr_one`**: `∑_{u} χ_n(u) = 24 · invDim n`, where `invDim n = 0` for odd `n` and `⌊n/12⌋ + [n ≡ 0, 6, 8 (12)]` for
  even `n`. **`trace_P`**: `tr P n = invDim n`; **`finrank_range_P`**: the vectors fixed by the units form a space of
  dimension `invDim n` (ranks `1, 0, 0, 1, 1, 0, 2, 1` at `n = 0, 2, 4, 6, 8, 10, 12, 14`: ym_gap's `units_trace`).
* **`invDim_eq_zero_iff`**, **`P_eq_zero_iff`**: the units fix no vector exactly when `n` is odd or `n ∈ {2, 4, 10}`.
  **`B_eq_zero`**, **`heckeTr_eq_zero`**: then `B n m = 0` and `heckeTr n m = 0` for EVERY `m` (ym_gap's `design`,
  `spin_five_zero`, `low_spins`, `odd_spins`, checked there at `m = 1, 2, 3`).
-/

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerHurwitz

open RH.DLadder.Four Matrix Finset

/-! ## The twenty-four units permute the elements of each norm -/

/-- Left multiplication by a unit permutes the elements of norm `m`. -/
lemma sum_S_unit_mul {M : Type*} [AddCommMonoid M] {u : ℌ} (hu : u ∈ S 1) (m : ℕ) (f : ℌ → M) :
    ∑ x ∈ S m, f (u * x) = ∑ x ∈ S m, f x := by
  have hu1 := mem_S.mp hu
  exact Finset.sum_nbij' (fun x => u * x) (fun x => hstar u * x)
    (fun x hx => by rw [mem_S, nrm_mul, hu1, one_mul]; exact mem_S.mp hx)
    (fun x hx => by rw [mem_S, nrm_mul, nrm_hstar, hu1, one_mul]; exact mem_S.mp hx)
    (fun x _ => by rw [← mul_assoc, unit_left hu1, one_mul])
    (fun x _ => by rw [← mul_assoc, unit_right hu1, one_mul])
    (fun x _ => rfl)

/-- Right multiplication by a unit permutes the elements of norm `m`. -/
lemma sum_S_mul_unit {M : Type*} [AddCommMonoid M] {u : ℌ} (hu : u ∈ S 1) (m : ℕ) (f : ℌ → M) :
    ∑ x ∈ S m, f (x * u) = ∑ x ∈ S m, f x := by
  have hu1 := mem_S.mp hu
  exact Finset.sum_nbij' (fun x => x * u) (fun x => x * hstar u)
    (fun x hx => by rw [mem_S, nrm_mul, hu1, mul_one]; exact mem_S.mp hx)
    (fun x hx => by rw [mem_S, nrm_mul, nrm_hstar, hu1, mul_one]; exact mem_S.mp hx)
    (fun x _ => by rw [mul_assoc, unit_right hu1, mul_one])
    (fun x _ => by rw [mul_assoc, unit_left hu1, mul_one])
    (fun x _ => rfl)

/-- **Unit invariance on the left**: `ρ n u · B n m = B n m` for each of the 24 units `u`. -/
theorem ρ_unit_mul_B (n : ℕ) {u : ℌ} (hu : u ∈ S 1) (m : ℕ) : ρ n u * B n m = B n m := by
  rw [B, Finset.mul_sum]
  calc ∑ x ∈ S m, ρ n u * ρ n x = ∑ x ∈ S m, ρ n (u * x) :=
        Finset.sum_congr rfl fun x _ => (ρ_mul n u x).symm
    _ = ∑ x ∈ S m, ρ n x := sum_S_unit_mul hu m (ρ n)

/-- **Unit invariance on the right**: `B n m · ρ n u = B n m`. -/
theorem B_mul_ρ_unit (n : ℕ) {u : ℌ} (hu : u ∈ S 1) (m : ℕ) : B n m * ρ n u = B n m := by
  rw [B, Finset.sum_mul]
  calc ∑ x ∈ S m, ρ n x * ρ n u = ∑ x ∈ S m, ρ n (x * u) :=
        Finset.sum_congr rfl fun x _ => (ρ_mul n x u).symm
    _ = ∑ x ∈ S m, ρ n x := sum_S_mul_unit hu m (ρ n)

lemma B_def (n m : ℕ) : B n m = ∑ x ∈ S m, ρ n x := rfl

theorem B_one_mul_B (n m : ℕ) : B n 1 * B n m = (24 : ℂ) • B n m := by
  rw [B_def n 1, Finset.sum_mul, Finset.sum_congr rfl fun u hu => ρ_unit_mul_B n hu m, Finset.sum_const,
    card_S_one]
  norm_cast

theorem B_mul_B_one (n m : ℕ) : B n m * B n 1 = (24 : ℂ) • B n m := by
  rw [B_def n 1, Finset.mul_sum, Finset.sum_congr rfl fun u hu => B_mul_ρ_unit n hu m, Finset.sum_const,
    card_S_one]
  norm_cast

/-- **The average over the 24 units**, `P n = B n 1 / 24`. -/
def P (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 / 24 : ℂ) • B n 1

theorem P_mul_B (n m : ℕ) : P n * B n m = B n m := by
  rw [P, smul_mul_assoc, B_one_mul_B, smul_smul]; norm_num

theorem B_mul_P (n m : ℕ) : B n m * P n = B n m := by
  rw [P, mul_smul_comm, B_mul_B_one, smul_smul]; norm_num

/-- **`P n` is an idempotent.** -/
theorem P_mul_P (n : ℕ) : P n * P n = P n := by
  show P n * ((1 / 24 : ℂ) • B n 1) = P n
  rw [mul_smul_comm, P_mul_B]; rfl

theorem isIdempotentElem_P (n : ℕ) : IsIdempotentElem (P n) := P_mul_P n

/-- **`B n m = P n · B n m · P n`**: `B n m` lives on the vectors fixed by the units. -/
theorem B_eq_P_mul_B_mul_P (n m : ℕ) : B n m = P n * B n m * P n := by
  rw [P_mul_B, B_mul_P]

/-- The vectors fixed by `P n` are the vectors fixed by the 24 units. -/
theorem mem_range_P_iff (n : ℕ) (v : Fin (n + 1) → ℂ) :
    v ∈ LinearMap.range (Matrix.toLin' (P n)) ↔ ∀ u ∈ S 1, ρ n u *ᵥ v = v := by
  constructor
  · rintro ⟨w, rfl⟩ u hu
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, P, Matrix.mul_smul, ρ_unit_mul_B n hu]
  · intro h
    refine ⟨v, ?_⟩
    rw [Matrix.toLin'_apply, P, Matrix.smul_mulVec, B, Matrix.sum_mulVec, Finset.sum_congr rfl h,
      Finset.sum_const, card_S_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num

/-! ## The traces of the 24 units -/

lemma htr_eq_dbl (x : ℌ) : htr x = (dbl x).1 := rfl

/-- The 24 units in doubled coordinates are the 24 points of `T4` (`sq4 v = 4`). -/
theorem sum_S_one_eq_T4 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ u ∈ S 1, f (htr u) = ∑ v ∈ T4, f v.1 := by
  refine Finset.sum_bij (fun u _ => dbl u) (fun u hu => ?_) (fun u _ w _ h => dbl_injective h)
    (fun v hv => ?_) (fun u _ => rfl)
  · have h := sq4_dbl u
    rw [mem_S.mp hu] at h
    generalize dbl u = v at h ⊢
    obtain ⟨a, b, c, d⟩ := v
    rw [mem_T4]
    simp only [sq4] at h
    push_cast at h
    linarith
  · obtain ⟨a, b, c, d⟩ := v
    rw [mem_T4] at hv
    obtain ⟨x, hx1, hx2⟩ := exists_dbl (v := (a, b, c, d)) (k := 1) (by simp only [sq4]; push_cast; linarith)
    exact ⟨x, mem_S.mpr hx1, hx2⟩

/-- **The units by trace**: one of trace `−2`, eight of `−1`, six of `0`, eight of `1`, one of `2`. -/
theorem sum_T4 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ v ∈ T4, f v.1 = f (-2) + 8 • f (-1) + 6 • f 0 + 8 • f 1 + f 2 := by
  have him : T4.image Prod.fst = {-2, -1, 0, 1, 2} := by decide +kernel
  have c1 : (T4.filter fun v => v.1 = -2).card = 1 := by decide +kernel
  have c2 : (T4.filter fun v => v.1 = -1).card = 8 := by decide +kernel
  have c3 : (T4.filter fun v => v.1 = 0).card = 6 := by decide +kernel
  have c4 : (T4.filter fun v => v.1 = 1).card = 8 := by decide +kernel
  have c5 : (T4.filter fun v => v.1 = 2).card = 1 := by decide +kernel
  rw [Finset.sum_comp (fun t => f t) Prod.fst, him, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, c1, c2, c3, c4, c5,
    one_smul, one_smul]
  abel

/-! ## The `Sym^n` traces of the units, for every `n` -/

open RH.LefschetzTau in
/-- A sequence with `g 0 = 1`, `g 1 = a`, `g (k+2) = a g (k+1) − q g k` is `symTrace · a q`. -/
theorem symTrace_eq_of (a q : ℤ) (g : ℕ → ℤ) (h0 : g 0 = 1) (h1 : g 1 = a)
    (h : ∀ k, g (k + 2) = a * g (k + 1) - q * g k) : ∀ k, symTrace k a q = g k
  | 0 => by rw [h0]; rfl
  | 1 => by rw [h1]; rfl
  | k + 2 => by
    rw [h, ← symTrace_eq_of a q g h0 h1 h (k + 1), ← symTrace_eq_of a q g h0 h1 h k]; rfl

/-- `h_k(2, 1) = k + 1` (the unit `1`). -/
theorem symTrace_two_one (k : ℕ) : RH.LefschetzTau.symTrace k 2 1 = k + 1 :=
  symTrace_eq_of 2 1 (fun k => k + 1) (by simp) (by norm_num) (fun k => by push_cast; ring) k

/-- `h_k(−2, 1) = (−1)ᵏ (k + 1)` (the unit `−1`). -/
theorem symTrace_neg_two_one (k : ℕ) :
    RH.LefschetzTau.symTrace k (-2) 1 = if k % 2 = 0 then (k : ℤ) + 1 else -((k : ℤ) + 1) :=
  symTrace_eq_of (-2) 1 (fun k => if k % 2 = 0 then (k : ℤ) + 1 else -((k : ℤ) + 1)) (by simp) (by norm_num)
    (fun k => by split_ifs <;> push_cast <;> omega) k

/-- `h_k(0, 1)`, period 4: `1, 0, −1, 0` (the six units of order 4). -/
theorem symTrace_zero_one (k : ℕ) :
    RH.LefschetzTau.symTrace k 0 1 = if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 :=
  symTrace_eq_of 0 1 (fun k => if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0) (by simp) (by simp)
    (fun k => by split_ifs <;> omega) k

/-- `h_k(1, 1)`, period 6: `1, 1, 0, −1, −1, 0` (the eight units of order 6). -/
theorem symTrace_one_one (k : ℕ) :
    RH.LefschetzTau.symTrace k 1 1 =
      if k % 6 = 0 ∨ k % 6 = 1 then 1 else if k % 6 = 3 ∨ k % 6 = 4 then -1 else 0 :=
  symTrace_eq_of 1 1 (fun k => if k % 6 = 0 ∨ k % 6 = 1 then 1 else if k % 6 = 3 ∨ k % 6 = 4 then -1 else 0)
    (by simp) (by simp) (fun k => by split_ifs <;> omega) k

/-- `h_k(−1, 1)`, period 6: `1, −1, 0, 1, −1, 0` (the eight units of order 3). -/
theorem symTrace_neg_one_one (k : ℕ) :
    RH.LefschetzTau.symTrace k (-1) 1 =
      if k % 6 = 0 ∨ k % 6 = 3 then 1 else if k % 6 = 1 ∨ k % 6 = 4 then -1 else 0 :=
  symTrace_eq_of (-1) 1 (fun k => if k % 6 = 0 ∨ k % 6 = 3 then 1 else if k % 6 = 1 ∨ k % 6 = 4 then -1 else 0)
    (by simp) (by simp) (fun k => by split_ifs <;> omega) k

/-- **The dimension of the vectors fixed by the 24 units**, in closed form: `0` for odd `n`, and
`⌊n/12⌋ + [n ≡ 0, 6, 8 mod 12]` for even `n`. -/
def invDim (n : ℕ) : ℕ :=
  if n % 2 = 1 then 0 else n / 12 + if n % 12 = 0 ∨ n % 12 = 6 ∨ n % 12 = 8 then 1 else 0

/-- **The sum of the characters of the 24 units is `24 · invDim n`**, for every `n`. -/
theorem heckeTr_one (n : ℕ) : heckeTr n 1 = 24 * (invDim n : ℤ) := by
  have h := (sum_S_one_eq_T4 (fun t => RH.LefschetzTau.symTrace n t 1)).trans
    (sum_T4 (fun t => RH.LefschetzTau.symTrace n t 1))
  beta_reduce at h
  rw [heckeTr, Nat.cast_one, h, symTrace_neg_two_one, symTrace_neg_one_one, symTrace_zero_one, symTrace_one_one, symTrace_two_one, invDim]
  simp only [nsmul_eq_mul]
  have h2 : n % 2 = n % 12 % 2 := by omega
  have h4 : n % 4 = n % 12 % 4 := by omega
  have h6 : n % 6 = n % 12 % 6 := by omega
  have hn : (n : ℤ) = 12 * ((n / 12 : ℕ) : ℤ) + ((n % 12 : ℕ) : ℤ) := by omega
  have hr : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  rw [h2, h4, h6, hn]
  generalize n % 12 = r at hr ⊢
  generalize n / 12 = a
  interval_cases r <;> simp <;> ring

/-- **`tr P n = invDim n`**: `(1/24) ∑_{u} χ_n(u)` in closed form. -/
theorem trace_P (n : ℕ) : (P n).trace = invDim n := by
  rw [P, Matrix.trace_smul, trace_B, heckeTr_one, smul_eq_mul]
  push_cast; ring

/-- **The vectors fixed by the 24 units form a space of dimension `invDim n`**, for every `n`
(the range of the idempotent `P n`, `mem_range_P_iff`). -/
theorem finrank_range_P (n : ℕ) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (P n))) = invDim n := by
  have hP : IsIdempotentElem (Matrix.toLin' (P n)) := by
    show Matrix.toLin' (P n) * Matrix.toLin' (P n) = Matrix.toLin' (P n)
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, P_mul_P]
  have h := (LinearMap.IsIdempotentElem.isProj_range _ hP).trace
  rw [Matrix.trace_toLin'_eq, trace_P] at h
  exact_mod_cast h.symm

/-- `invDim n = 0` exactly when `n` is odd or `n ∈ {2, 4, 10}`. -/
theorem invDim_eq_zero_iff (n : ℕ) : invDim n = 0 ↔ Odd n ∨ n = 2 ∨ n = 4 ∨ n = 10 := by
  rw [Nat.odd_iff, invDim]
  split_ifs <;> simp <;> omega

/-- **The units fix no vector exactly when `n` is odd or `n ∈ {2, 4, 10}`.** -/
theorem P_eq_zero_iff (n : ℕ) : P n = 0 ↔ Odd n ∨ n = 2 ∨ n = 4 ∨ n = 10 := by
  rw [← invDim_eq_zero_iff]
  constructor
  · intro h
    have h1 := trace_P n
    rw [h, Matrix.trace_zero] at h1
    exact_mod_cast h1.symm
  · intro h
    have h1 := finrank_range_P n
    rw [h, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h1
    exact Matrix.toLin'.injective (by rw [h1, map_zero])

/-- **ym_gap's `design` and `spin_five_zero` for every norm**: if `n` is odd or `n ∈ {2, 4, 10}`, then
`B n m = 0` for every `m`. -/
theorem B_eq_zero {n : ℕ} (h : Odd n ∨ n = 2 ∨ n = 4 ∨ n = 10) (m : ℕ) : B n m = 0 := by
  rw [B_eq_P_mul_B_mul_P, (P_eq_zero_iff n).mpr h, Matrix.zero_mul, Matrix.zero_mul]

/-- **`heckeTr n m = 0` for every `m`** when `n` is odd or `n ∈ {2, 4, 10}`. -/
theorem heckeTr_eq_zero {n : ℕ} (h : Odd n ∨ n = 2 ∨ n = 4 ∨ n = 10) (m : ℕ) : heckeTr n m = 0 := by
  have h1 := trace_B n m
  rw [B_eq_zero h m, Matrix.trace_zero] at h1
  exact_mod_cast h1.symm

end RH.EichlerHurwitz

#print axioms RH.EichlerHurwitz.ρ_unit_mul_B
#print axioms RH.EichlerHurwitz.B_mul_ρ_unit
#print axioms RH.EichlerHurwitz.P_mul_P
#print axioms RH.EichlerHurwitz.B_eq_P_mul_B_mul_P
#print axioms RH.EichlerHurwitz.mem_range_P_iff
#print axioms RH.EichlerHurwitz.heckeTr_one
#print axioms RH.EichlerHurwitz.trace_P
#print axioms RH.EichlerHurwitz.finrank_range_P
#print axioms RH.EichlerHurwitz.P_eq_zero_iff
#print axioms RH.EichlerHurwitz.B_eq_zero
#print axioms RH.EichlerHurwitz.heckeTr_eq_zero
