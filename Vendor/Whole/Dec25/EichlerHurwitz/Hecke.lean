import Vendor.Whole.Dec25.EichlerHurwitz.UnitInvariants

/-!
# The Hecke relations of the Hurwitz sums, for every `n` and every norm

Part A4 of the link between ym_gap's half-step sums and the Hecke eigenvalues of level 2: the weighted forms of the
counting lemmas `DLadderFour` proved for Jacobi's four-square theorem.

**Used by name.** From `Vendor/Nov02/DLadderFour.lean`: `exists_factor`, `coprime_uniq`, `fibre_card` (the coprime fibres
are unit orbits of 24), `cover`, `prim_uniq`, `imprim_fibre`, `E_card_zero`, `natCast_ne_zero'`, `nrm_natCast`
(the prime fibres: `24` for `x ∉ pℌ`, `#S(p)` for `x ∈ pℌ`, the double counting of `count_rec`), `card_S_prime'`
(`#S(p) = 24(p+1)`, odd `p`), `card_S_two_pow` (`#S(2) = 24`). From `HurwitzRep.lean` and `UnitInvariants.lean`: `ρ_mul`,
`ρ_natCast`, `B`, `B_conjTranspose_mul_gram`, `BU_isHermitian`, `P`, `P_mul_B`, `B_one_mul_B`, `B_mul_B_one`.

**Here**, with `T n m = B n m / 24`, for every `n` and `m`:
* `B_mul_B`: `B a · B b = ∑_{N x = ab} #{x = y g} · ρ(x)` (`ρ(y)ρ(g) = ρ(yg)`).
* `B_mul_coprime`, **`T_mul_coprime`**: `T m · T m' = T (m m')` for coprime `m, m'`.
* `B_mul_prime`: `B m · B p = 24 B(pm) + (#S(p) − 24) pⁿ B(m/p)` [`p ∣ m`]; `B_mul_prime_odd`, **`T_mul_prime_odd`**:
  `T m · T p = T(pm) + p^{n+1} T(m/p)` [`p ∣ m`] at an odd prime; `B_mul_two`, **`T_mul_two`**: `T m · T 2 = T(2m)`.
* **`T_one`**: `T n 1 = P n`.
* **`T_comm`**: all `T n m` commute. `B p` commutes with every `B m` because `B m · B p` is a real combination of the
  `B`'s, all self-adjoint for the Fock form (`comm_of_fockSA`); then strong induction on `m'` through `B_mul_prime`
  (`B_comm_of_pos`).
* **`T_prime_pow`**: `T p · T p^{k+1} = T p^{k+2} + p^{n+1} T p^k` (odd `p`); **`T_two_pow`**: `T 2 · T 2^k = T 2^{k+1}`.
* `TU n m = √G T n m √G⁻¹` (`TU_eq`: `= BU n m / 24`): **`TU_isHermitian`**, **`TU_comm`**, **`isSymmetric_TU`**,
  **`commute_TU`** (commuting symmetric operators on `EuclideanSpace ℂ (Fin (n + 1))`, the input of
  `Mathlib.Analysis.InnerProductSpace.JointEigenspace`), `trace_TU` (`= heckeTr n m / 24`), and the relations
  `TU_mul_coprime`, `TU_prime_pow`, `TU_two_pow`.
-/

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerHurwitz

open RH.DLadder.Four Matrix Finset

/-! ## The product of two sums, weighted by the number of factorisations -/

/-- The number of factorisations `x = y g` with `N y = a`, `N g = b`. -/
def fib (a b : ℕ) (x : ℌ) : ℕ := ((S a ×ˢ S b).filter (fun p : ℌ × ℌ => p.1 * p.2 = x)).card

/-- **`B a · B b = ∑_{N x = ab} #{x = y g : N y = a, N g = b} · ρ(x)`**: the weighted form of the double counting of
`DLadderFour` (`ρ(y) ρ(g) = ρ(y g)`). -/
theorem B_mul_B (n a b : ℕ) : B n a * B n b = ∑ x ∈ S (a * b), (fib a b x : ℂ) • ρ n x := by
  rw [B_def, B_def, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ p ∈ S a ×ˢ S b, (fun p : ℌ × ℌ => p.1 * p.2) p ∈ S (a * b) := by
    intro p hp
    rw [Finset.mem_product] at hp
    rw [mem_S, nrm_mul, mem_S.mp hp.1, mem_S.mp hp.2]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fib, Finset.sum_congr rfl (fun p hp => by rw [← ρ_mul, (Finset.mem_filter.mp hp).2]), Finset.sum_const,
    Nat.cast_smul_eq_nsmul]

/-! ## Coprime norms -/

/-- For coprime `m, k`, every element of norm `mk` has exactly 24 factorisations (`DLadderFour`'s `exists_factor`,
`coprime_uniq`, `fibre_card`). -/
theorem fib_coprime {m k : ℕ} (hm : 0 < m) (hmk : Nat.Coprime m k) {x : ℌ} (hx : x ∈ S (m * k)) :
    fib k m x = 24 := by
  obtain ⟨u₀, hu₀, d₀, hd₀, rfl⟩ := exists_factor hm hmk hx
  rw [fib]
  convert fibre_card k m hm _ u₀ d₀ hu₀ hd₀ rfl (fun u d hu hd hud => coprime_uniq hm hmk hu hd hu₀ hd₀ hud)

/-- **`B k · B m = 24 · B (m k)` for coprime `m, k`.** -/
theorem B_mul_coprime (n : ℕ) {m k : ℕ} (hm : 0 < m) (hmk : Nat.Coprime m k) :
    B n k * B n m = (24 : ℂ) • B n (m * k) := by
  rw [B_mul_B, mul_comm k m, B_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [fib_coprime hm hmk hx]
  norm_num

/-! ## A prime norm -/

/-- For a prime `p` and `m ≥ 1`, an element `x` of norm `pm` has `#S(p)` factorisations `x = y g` (`N g = p`) if `x ∈ pℌ`,
and `24` otherwise (`DLadderFour`'s `imprim_fibre`, `cover`, `prim_uniq`, `fibre_card`). -/
theorem fib_prime {p m : ℕ} (hp : p.Prime) {x : ℌ} (hx : x ∈ S (p * m)) :
    fib m p x = if ∃ w, x = (p : ℌ) * w then (S p).card else 24 := by
  split_ifs with h
  · obtain ⟨w, rfl⟩ := h
    have hx' := mem_S.mp hx
    rw [nrm_mul, nrm_natCast] at hx'
    have h2 : p * m = p * (p * nrm w) := by rw [← hx']; ring
    rw [fib]
    convert imprim_fibre hp (Nat.eq_of_mul_eq_mul_left hp.pos h2)
  · have hxn := mem_S.mp hx
    obtain ⟨y₀, g₀, hg₀, hxy⟩ := cover hp (show p ∣ nrm x from ⟨m, hxn⟩)
    have hy₀ : nrm y₀ = m := by
      have := congrArg nrm hxy
      rw [nrm_mul, hg₀, hxn] at this
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith : p * nrm y₀ = p * m)
    rw [fib]
    convert fibre_card m p hp.pos x y₀ g₀ (mem_S.mpr hy₀) (mem_S.mpr hg₀) hxy.symm
      (fun y g hy hg hyg => prim_uniq hp (mem_S.mp hg) hg₀ hyg hxy.symm h)

/-- The elements of norm `p m` divisible by `p`: `p · S(m/p)` if `p ∣ m`, none otherwise. -/
theorem sum_imprim (n : ℕ) {p m : ℕ} (hp : p.Prime) :
    ∑ x ∈ (S (p * m)).filter (fun x : ℌ => ∃ w, x = (p : ℌ) * w), ρ n x =
      if p ∣ m then ((p : ℂ) ^ n) • B n (m / p) else 0 := by
  split_ifs with h
  · obtain ⟨m', rfl⟩ := h
    have e : (S (p * (p * m'))).filter (fun x : ℌ => ∃ w, x = (p : ℌ) * w) = (S m').image (fun w => (p : ℌ) * w) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, mem_S]
      constructor
      · rintro ⟨hx, w, rfl⟩
        refine ⟨w, ?_, rfl⟩
        rw [nrm_mul, nrm_natCast] at hx
        have h2 : (p * p) * nrm w = (p * p) * m' := by linarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) h2
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, w, rfl⟩
        rw [nrm_mul, nrm_natCast, hw]; ring
    rw [e, Finset.sum_image (fun w _ w' _ h => mul_left_cancel₀ (natCast_ne_zero' hp) h),
      Nat.mul_div_cancel_left m' hp.pos, B_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ρ_mul, ρ_natCast, smul_mul_assoc, Matrix.one_mul]
  · have h0 := E_card_zero (m := m) hp h
    rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.sum_empty]

/-- **`B m · B p = 24 · B(pm) + (#S(p) − 24) · pⁿ · B(m/p)`** (the last term only when `p ∣ m`), for a prime `p` and
`m ≥ 1`: the weighted form of `DLadderFour`'s `count_rec`. -/
theorem B_mul_prime (n : ℕ) {p m : ℕ} (hp : p.Prime) :
    B n m * B n p = (24 : ℂ) • B n (p * m) +
      (((S p).card : ℂ) - 24) • (if p ∣ m then ((p : ℂ) ^ n) • B n (m / p) else 0) := by
  rw [B_mul_B, mul_comm m p, ← sum_imprim n hp, Finset.smul_sum, B_def, Finset.smul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [fib_prime hp hx]
  split_ifs
  · rw [← add_smul]; congr 1; ring
  · simp

theorem card_S_two : (S 2).card = 24 := by
  simpa using card_S_two_pow 1

/-- At an odd prime: `B m · B p = 24 · B(pm) + 24 p^{n+1} · B(m/p)` (`#S(p) = 24(p+1)`, `card_S_prime'`). -/
theorem B_mul_prime_odd (n : ℕ) {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    B n m * B n p = (24 : ℂ) • B n (p * m) +
      (24 : ℂ) • (if p ∣ m then ((p : ℂ) ^ (n + 1)) • B n (m / p) else 0) := by
  rw [B_mul_prime n hp, card_S_prime' hp hp2]
  congr 1
  split_ifs
  · rw [smul_smul, smul_smul, pow_succ]; congr 1; push_cast; ring
  · simp

/-- At `2`: `B m · B 2 = 24 · B(2m)` (`#S(2) = 24`: every element of even norm is a unit times `1 + i` on the right). -/
theorem B_mul_two (n m : ℕ) : B n m * B n 2 = (24 : ℂ) • B n (2 * m) := by
  rw [B_mul_prime n Nat.prime_two, card_S_two]
  simp

/-! ## The Hecke operators -/

/-- **`T n m = B n m / 24`**, the Hecke operator of norm `m` on the binary forms of degree `n`. -/
def T (n m : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 / 24 : ℂ) • B n m

/-- **`T n 1 = P n`.** -/
theorem T_one (n : ℕ) : T n 1 = P n := rfl

theorem trace_T (n m : ℕ) : (T n m).trace = (heckeTr n m : ℂ) / 24 := by
  rw [T, Matrix.trace_smul, trace_B, smul_eq_mul]; ring

/-- **Multiplicativity**: `T n m · T n m' = T n (m m')` for coprime `m, m'`. -/
theorem T_mul_coprime (n : ℕ) {m m' : ℕ} (h : Nat.Coprime m m') : T n m * T n m' = T n (m * m') := by
  rcases Nat.eq_zero_or_pos m' with rfl | hm'
  · obtain rfl : m = 1 := Nat.coprime_zero_right m |>.mp h
    rw [T_one, T, mul_smul_comm, P_mul_B]
  · rw [T, T, T, smul_mul_smul_comm, B_mul_coprime n hm' h.symm, smul_smul, mul_comm m m']
    norm_num

/-- **The Hecke relation at an odd prime**, for every `m`:
`T n m · T n p = T n (pm) + p^{n+1} T n (m/p)` (the last term when `p ∣ m`). -/
theorem T_mul_prime_odd (n : ℕ) {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    T n m * T n p = T n (p * m) + if p ∣ m then ((p : ℂ) ^ (n + 1)) • T n (m / p) else 0 := by
  rw [T, T, T, smul_mul_smul_comm, B_mul_prime_odd n hp hp2, smul_add, smul_smul, smul_smul]
  split_ifs
  · rw [smul_smul, T, smul_smul]
    congr 2 <;> ring
  · norm_num

/-- **The Hecke relation at `2`**, for every `m`: `T n m · T n 2 = T n (2m)`. -/
theorem T_mul_two (n m : ℕ) : T n m * T n 2 = T n (2 * m) := by
  rw [T, T, T, smul_mul_smul_comm, B_mul_two, smul_smul]; norm_num

/-! ## Commutativity, from self-adjointness -/

/-- `A` is self-adjoint for the Fock form `⟨u, v⟩ = uᴴ G v`. -/
def FockSA {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop := Aᴴ * gram n = gram n * A

lemma fockSA_B (n m : ℕ) : FockSA (B n m) := B_conjTranspose_mul_gram n m

lemma FockSA.add {n : ℕ} {A C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : FockSA A) (hC : FockSA C) :
    FockSA (A + C) := by
  unfold FockSA at *
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hA, hC]

lemma FockSA.smul {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : FockSA A) {r : ℂ} (hr : star r = r) :
    FockSA (r • A) := by
  unfold FockSA at *
  rw [Matrix.conjTranspose_smul, hr, Matrix.smul_mul, Matrix.mul_smul, hA]

lemma fockSA_zero (n : ℕ) : FockSA (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  simp [FockSA]

/-- `G⁻¹ = diag(1/((n − i)! i!))`. -/
def gramInv (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagonal fun i => ((fac n i : ℂ))⁻¹

lemma gramInv_mul (n : ℕ) : gramInv n * gram n = 1 := by
  rw [gramInv, gram, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  exact inv_mul_cancel₀ (by exact_mod_cast (fac_pos n i).ne')

/-- Two operators self-adjoint for the Fock form, whose product is self-adjoint, commute. -/
theorem comm_of_fockSA {n : ℕ} {A C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : FockSA A) (hC : FockSA C)
    (hAC : FockSA (A * C)) : C * A = A * C := by
  have key : gram n * (C * A) = gram n * (A * C) := by
    calc gram n * (C * A) = (gram n * C) * A := (Matrix.mul_assoc _ _ _).symm
      _ = (Cᴴ * gram n) * A := by rw [← hC]
      _ = Cᴴ * (gram n * A) := Matrix.mul_assoc _ _ _
      _ = Cᴴ * (Aᴴ * gram n) := by rw [← hA]
      _ = (A * C)ᴴ * gram n := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = gram n * (A * C) := hAC
  calc C * A = gramInv n * (gram n * (C * A)) := by rw [← Matrix.mul_assoc, gramInv_mul, Matrix.one_mul]
    _ = gramInv n * (gram n * (A * C)) := by rw [key]
    _ = A * C := by rw [← Matrix.mul_assoc, gramInv_mul, Matrix.one_mul]

/-- **`B n p` commutes with every `B n m`**, `p` prime: `B m · B p` is a real combination of the self-adjoint `B`'s. -/
theorem B_comm_prime (n : ℕ) {p : ℕ} (hp : p.Prime) (m : ℕ) : B n p * B n m = B n m * B n p := by
  apply comm_of_fockSA (fockSA_B n m) (fockSA_B n p)
  rw [B_mul_prime n hp]
  refine ((fockSA_B n _).smul (by simp)).add (FockSA.smul ?_ (by simp))
  split_ifs
  · exact (fockSA_B n _).smul (by simp)
  · exact fockSA_zero n

/-- **All the `B n m` commute** (`m' ≥ 1`), by strong induction on `m'` through `B_mul_prime`. -/
theorem B_comm_of_pos (n : ℕ) : ∀ m', 0 < m' → ∀ m, B n m * B n m' = B n m' * B n m := by
  intro m'
  induction m' using Nat.strong_induction_on with
  | _ m' ih =>
    intro hm' m
    rcases Nat.lt_or_ge m' 2 with h | h
    · obtain rfl : m' = 1 := by omega
      rw [B_mul_B_one, B_one_mul_B]
    · have hp : m'.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m'
      set p := m'.minFac with hpdef
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hk; omega
        · exact h0
      have hkm : k < m' := by
        rw [hk]; exact lt_mul_left hk0 hp.one_lt
      have hrel := B_mul_prime n hp (m := k)
      rw [← hk] at hrel
      have hE : Commute (B n m) (if p ∣ k then ((p : ℂ) ^ n) • B n (k / p) else 0) := by
        split_ifs with hd
        · apply Commute.smul_right
          have hkp0 : 0 < k / p := Nat.div_pos (Nat.le_of_dvd hk0 hd) hp.pos
          have hkp : k / p < m' := lt_of_le_of_lt (Nat.div_le_self k p) hkm
          exact ih (k / p) hkp hkp0 m
        · exact Commute.zero_right _
      have hBk : Commute (B n m) (B n k) := ih k hkm hk0 m
      have hBp : Commute (B n m) (B n p) := (B_comm_prime n hp m).symm
      have h24 : Commute (B n m) ((24 : ℂ) • B n m') := by
        have e : (24 : ℂ) • B n m' = B n k * B n p -
            (((S p).card : ℂ) - 24) • (if p ∣ k then ((p : ℂ) ^ n) • B n (k / p) else 0) := by
          rw [hrel]; abel
        rw [e]
        exact (hBk.mul_right hBp).sub_right (hE.smul_right _)
      have h1 := h24.smul_right (1 / 24 : ℂ)
      rw [smul_smul] at h1
      norm_num at h1
      exact h1

/-- **All the Hecke operators commute**: `T n m · T n m' = T n m' · T n m` for every `m, m'`. -/
theorem T_comm (n m m' : ℕ) : T n m * T n m' = T n m' * T n m := by
  have hB : B n m * B n m' = B n m' * B n m := by
    rcases Nat.eq_zero_or_pos m' with rfl | hm'
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · exact (B_comm_of_pos n m hm 0).symm
    · exact B_comm_of_pos n m' hm' m
  rw [T, T, smul_mul_smul_comm, smul_mul_smul_comm, hB]

/-- **The Hecke recursion at an odd prime**: `T n p · T n p^{k+1} = T n p^{k+2} + p^{n+1} T n p^k`. -/
theorem T_prime_pow (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    T n p * T n (p ^ (k + 1)) = T n (p ^ (k + 2)) + ((p : ℂ) ^ (n + 1)) • T n (p ^ k) := by
  have e1 : p * p ^ (k + 1) = p ^ (k + 2) := by ring
  have e2 : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [T_comm, T_mul_prime_odd n hp hp2, if_pos (dvd_pow_self p (Nat.succ_ne_zero k)), e1, e2]

/-- **The Hecke operators at `2`**: `T n 2 · T n 2^k = T n 2^{k+1}` (and `T n m · T n 2 = T n (2m)`, `T_mul_two`). -/
theorem T_two_pow (n k : ℕ) : T n 2 * T n (2 ^ k) = T n (2 ^ (k + 1)) := by
  rw [T_comm, T_mul_two, ← pow_succ']

/-! ## The Hecke operators as commuting symmetric operators on a Euclidean space -/

/-- `T n m` in the orthonormal basis of the Fock form: `√G · T n m · √G⁻¹`. -/
def TU (n m : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := gramSqrt n * T n m * gramSqrtInv n

theorem TU_eq (n m : ℕ) : TU n m = (1 / 24 : ℂ) • BU n m := by
  rw [TU, T, BU_eq, Matrix.mul_smul, Matrix.smul_mul]

theorem TU_mul (n a b : ℕ) : TU n a * TU n b = gramSqrt n * (T n a * T n b) * gramSqrtInv n := by
  simp only [TU, Matrix.mul_assoc, ← Matrix.mul_assoc (gramSqrtInv n) (gramSqrt n), gramSqrtInv_mul,
    Matrix.one_mul]

theorem trace_TU (n m : ℕ) : (TU n m).trace = (heckeTr n m : ℂ) / 24 := by
  rw [TU, Matrix.trace_mul_cycle, gramSqrtInv_mul, Matrix.one_mul, trace_T]

/-- **Each `TU n m` is Hermitian.** -/
theorem TU_isHermitian (n m : ℕ) : (TU n m).IsHermitian := by
  rw [TU_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, (BU_isHermitian n m).eq]
  congr 1
  simp

/-- **The `TU n m` commute.** -/
theorem TU_comm (n a b : ℕ) : TU n a * TU n b = TU n b * TU n a := by
  rw [TU_mul, TU_mul, T_comm]

theorem TU_mul_coprime (n : ℕ) {a b : ℕ} (h : Nat.Coprime a b) : TU n a * TU n b = TU n (a * b) := by
  rw [TU_mul, T_mul_coprime n h]; rfl

theorem TU_prime_pow (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    TU n p * TU n (p ^ (k + 1)) = TU n (p ^ (k + 2)) + ((p : ℂ) ^ (n + 1)) • TU n (p ^ k) := by
  rw [TU_mul, T_prime_pow n hp hp2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem TU_two_pow (n k : ℕ) : TU n 2 * TU n (2 ^ k) = TU n (2 ^ (k + 1)) := by
  rw [TU_mul, T_two_pow]; rfl

/-- **`TU n m` is a symmetric operator** on `EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem isSymmetric_TU (n m : ℕ) : (Matrix.toEuclideanLin (TU n m)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (TU_isHermitian n m)

/-- **The operators `TU n m` on `EuclideanSpace ℂ (Fin (n + 1))` commute**: with `isSymmetric_TU`, the hypotheses of
Mathlib's simultaneous diagonalisation (`Mathlib.Analysis.InnerProductSpace.JointEigenspace`). -/
theorem commute_TU (n a b : ℕ) :
    Commute (Matrix.toEuclideanLin (TU n a)) (Matrix.toEuclideanLin (TU n b)) := by
  show Matrix.toEuclideanLin (TU n a) * Matrix.toEuclideanLin (TU n b) =
    Matrix.toEuclideanLin (TU n b) * Matrix.toEuclideanLin (TU n a)
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same,
    TU_comm]

/-! ## Checks -/

/-- The dimensions of the invariants of the units at `n = 6, 8, 10, 12, 14` are `1, 1, 0, 2, 1` (ym_gap's `units_trace`
and `spin_five_zero`), and `heckeTr n 1 = 24 · invDim n` there: `24, 24, 0, 48, 24` (ym_gap's `HalfStepLetters` table,
column `norm 1`). -/
theorem invDim_checks :
    invDim 6 = 1 ∧ invDim 8 = 1 ∧ invDim 10 = 0 ∧ invDim 12 = 2 ∧ invDim 14 = 1 ∧
    heckeTr 6 1 = 24 ∧ heckeTr 8 1 = 24 ∧ heckeTr 10 1 = 0 ∧ heckeTr 12 1 = 48 ∧ heckeTr 14 1 = 24 := by
  simp only [heckeTr_one]
  decide

end RH.EichlerHurwitz

#print axioms RH.EichlerHurwitz.B_mul_B
#print axioms RH.EichlerHurwitz.T_one
#print axioms RH.EichlerHurwitz.T_mul_coprime
#print axioms RH.EichlerHurwitz.T_mul_prime_odd
#print axioms RH.EichlerHurwitz.T_mul_two
#print axioms RH.EichlerHurwitz.T_comm
#print axioms RH.EichlerHurwitz.T_prime_pow
#print axioms RH.EichlerHurwitz.T_two_pow
#print axioms RH.EichlerHurwitz.TU_isHermitian
#print axioms RH.EichlerHurwitz.TU_comm
#print axioms RH.EichlerHurwitz.isSymmetric_TU
#print axioms RH.EichlerHurwitz.commute_TU
#print axioms RH.EichlerHurwitz.invDim_checks
