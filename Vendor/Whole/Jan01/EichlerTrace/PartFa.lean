import Mathlib

/-!
# Part F, local: the `ℓ + 1` Hecke cosets of `M₂(𝒪)` and the count of factorisations

Over a valuation subring `O` of a field `K` with a uniformiser `L` (`L⁻¹ ∉ O`, every non-unit divisible by `L`) and
residue field represented by `0, …, ℓ − 1`: the matrices `G_t = [[L, t], [0, 1]]` (`t < ℓ`) and `G_ℓ = [[1, 0], [0, L]]`,
with the facts Part F reads at the place over `ℓ`:

* `exists_intQ`: an integral `M` with `L ∣ det M` has some `t` with `G_t⁻¹ M` integral;
* `intQ_unique`: if moreover `L⁻¹ M` is not integral, that `t` is unique;
* `intQ_all`: if `L⁻¹ M` is integral, every `t` works;
* `valOne_det_of_isS`, `isS_of_valOne_det`: the four conditions of the prime Hecke set, in the matrix frame, say
  `det M = L · unit`.

These are the local half of `RH.Dec12.HeckeCosets` (`exists_gl_family_vendored` gives the `ℓ + 1` cosets distinct;
here they are also all of them, and the count of `G_t` dividing a matrix of determinant `L² · unit` is `1` or `ℓ + 1`).
-/

set_option autoImplicit false

namespace RH.EichlerTrace.PartF

section Local

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- A `2 × 2` matrix over `K` with entries in `O`. -/
def IsIntM (M : Matrix (Fin 2) (Fin 2) K) : Prop := ∀ i j, M i j ∈ O

theorem isIntM_iff (M : Matrix (Fin 2) (Fin 2) K) :
    IsIntM O M ↔ M 0 0 ∈ O ∧ M 0 1 ∈ O ∧ M 1 0 ∈ O ∧ M 1 1 ∈ O := by
  constructor
  · intro h; exact ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩
  · rintro ⟨h0, h1, h2, h3⟩ i j
    fin_cases i <;> fin_cases j <;> assumption

theorem IsIntM.mul {M N : Matrix (Fin 2) (Fin 2) K} (hM : IsIntM O M) (hN : IsIntM O N) : IsIntM O (M * N) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_mem (mul_mem (hM _ _) (hN _ _)) (mul_mem (hM _ _) (hN _ _))

theorem IsIntM.det_mem {M : Matrix (Fin 2) (Fin 2) K} (hM : IsIntM O M) : M.det ∈ O := by
  rw [Matrix.det_fin_two]
  exact sub_mem (mul_mem (hM _ _) (hM _ _)) (mul_mem (hM _ _) (hM _ _))

theorem isIntM_one : IsIntM O (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-- The uniformiser data at the place over `ℓ`. -/
structure Unif (ℓ : ℕ) (L : K) : Prop where
  mem : L ∈ O
  ne : L ≠ 0
  inv_not : L⁻¹ ∉ O
  div : ∀ x ∈ O, x⁻¹ ∉ O → x * L⁻¹ ∈ O
  res : ∀ x ∈ O, ∃ t : ℕ, t < ℓ ∧ (x - t) * L⁻¹ ∈ O
  sep : ∀ t s : ℕ, s < t → t < ℓ → ((t : K) - s)⁻¹ ∈ O

variable {O}
variable {ℓ : ℕ} {L : K}

/-- `G_t`: `[[L, t], [0, 1]]` for `t < ℓ`, `[[1, 0], [0, L]]` for `t = ℓ`. -/
noncomputable def Gm (ℓ : ℕ) (L : K) (t : Fin (ℓ + 1)) : Matrix (Fin 2) (Fin 2) K :=
  if (t : ℕ) < ℓ then !![L, ((t : ℕ) : K); 0, 1] else !![1, 0; 0, L]

/-- `G_t⁻¹`. -/
noncomputable def Gi (ℓ : ℕ) (L : K) (t : Fin (ℓ + 1)) : Matrix (Fin 2) (Fin 2) K :=
  if (t : ℕ) < ℓ then !![L⁻¹, -((t : ℕ) : K) * L⁻¹; 0, 1] else !![1, 0; 0, L⁻¹]

theorem Gm_mul_Gi (hL : L ≠ 0) (t : Fin (ℓ + 1)) : Gm ℓ L t * Gi ℓ L t = 1 := by
  unfold Gm Gi
  split_ifs
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hL, mul_left_comm L]
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hL]

theorem Gi_mul_Gm (hL : L ≠ 0) (t : Fin (ℓ + 1)) : Gi ℓ L t * Gm ℓ L t = 1 := by
  unfold Gm Gi
  split_ifs
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hL, mul_comm L⁻¹]
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hL]

theorem det_Gm (t : Fin (ℓ + 1)) : (Gm ℓ L t).det = L := by
  unfold Gm; split_ifs <;> simp [Matrix.det_fin_two]

theorem det_Gi (hL : L ≠ 0) (t : Fin (ℓ + 1)) : (Gi ℓ L t).det = L⁻¹ := by
  have h := congrArg Matrix.det (Gm_mul_Gi hL t)
  rw [Matrix.det_mul, det_Gm, Matrix.det_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem isIntM_Gm (hU : Unif O ℓ L) (t : Fin (ℓ + 1)) : IsIntM O (Gm ℓ L t) := by
  rw [isIntM_iff]
  unfold Gm
  split_ifs <;> simp [hU.mem, natCast_mem]

/-- `G_t⁻¹ M` integral. -/
def IntQ (ℓ : ℕ) (L : K) (t : Fin (ℓ + 1)) (M : Matrix (Fin 2) (Fin 2) K) : Prop := IsIntM O (Gi ℓ L t * M)

theorem intQ_lt_iff (t : Fin (ℓ + 1)) (ht : (t : ℕ) < ℓ) (M : Matrix (Fin 2) (Fin 2) K) :
    IntQ (O := O) ℓ L t M ↔ (M 0 0 - (t : ℕ) * M 1 0) * L⁻¹ ∈ O ∧ (M 0 1 - (t : ℕ) * M 1 1) * L⁻¹ ∈ O ∧
      M 1 0 ∈ O ∧ M 1 1 ∈ O := by
  unfold IntQ Gi
  rw [if_pos ht, isIntM_iff]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]
  have e1 : L⁻¹ * M 0 0 + -((t : ℕ) : K) * L⁻¹ * M 1 0 = (M 0 0 - (t : ℕ) * M 1 0) * L⁻¹ := by ring
  have e2 : L⁻¹ * M 0 1 + -((t : ℕ) : K) * L⁻¹ * M 1 1 = (M 0 1 - (t : ℕ) * M 1 1) * L⁻¹ := by ring
  rw [e1, e2]

theorem intQ_last_iff (t : Fin (ℓ + 1)) (ht : ¬ (t : ℕ) < ℓ) (M : Matrix (Fin 2) (Fin 2) K) :
    IntQ (O := O) ℓ L t M ↔ M 0 0 ∈ O ∧ M 0 1 ∈ O ∧ M 1 0 * L⁻¹ ∈ O ∧ M 1 1 * L⁻¹ ∈ O := by
  unfold IntQ Gi
  rw [if_neg ht, isIntM_iff]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add, add_zero]
  rw [mul_comm L⁻¹ (M 1 0), mul_comm L⁻¹ (M 1 1)]

theorem unit_of_not_div (hU : Unif O ℓ L) {x : K} (hx : x ∈ O) (hn : x * L⁻¹ ∉ O) : x⁻¹ ∈ O ∧ x ≠ 0 := by
  refine ⟨by_contra fun h => hn (hU.div x hx h), ?_⟩
  rintro rfl
  exact hn (by simp)

/-- **Existence.** An integral `M` with `L ∣ det M` is `G_t K` for some `t`, `K` integral. -/
theorem exists_intQ (hU : Unif O ℓ L) {M : Matrix (Fin 2) (Fin 2) K} (hM : IsIntM O M)
    (hdet : M.det * L⁻¹ ∈ O) : ∃ t : Fin (ℓ + 1), IntQ (O := O) ℓ L t M := by
  rw [isIntM_iff] at hM
  obtain ⟨ha, hb, hc, hd⟩ := hM
  rw [Matrix.det_fin_two] at hdet
  by_cases hcd : M 1 0 * L⁻¹ ∈ O ∧ M 1 1 * L⁻¹ ∈ O
  · refine ⟨Fin.last ℓ, (intQ_last_iff _ (by simp) M).mpr ⟨ha, hb, hcd.1, hcd.2⟩⟩
  rw [not_and_or] at hcd
  rcases hcd with hc' | hd'
  · obtain ⟨hci, hc0⟩ := unit_of_not_div hU hc hc'
    obtain ⟨t, htl, ht⟩ := hU.res (M 0 0 * (M 1 0)⁻¹) (mul_mem ha hci)
    refine ⟨⟨t, by omega⟩, (intQ_lt_iff _ htl M).mpr ⟨?_, ?_, hc, hd⟩⟩
    · have e : (M 0 0 - (t : K) * M 1 0) * L⁻¹ = M 1 0 * ((M 0 0 * (M 1 0)⁻¹ - t) * L⁻¹) := by
        field_simp
      simp only
      rw [e]; exact mul_mem hc ht
    · have h1 : (M 0 0 - (t : K) * M 1 0) * L⁻¹ ∈ O := by
        have e : (M 0 0 - (t : K) * M 1 0) * L⁻¹ = M 1 0 * ((M 0 0 * (M 1 0)⁻¹ - t) * L⁻¹) := by
          field_simp
        rw [e]; exact mul_mem hc ht
      have e : (M 0 1 - (t : K) * M 1 1) * L⁻¹ =
          (M 1 0)⁻¹ * (M 1 1 * ((M 0 0 - (t : K) * M 1 0) * L⁻¹) - (M 0 0 * M 1 1 - M 0 1 * M 1 0) * L⁻¹) := by
        field_simp; ring
      simp only
      rw [e]
      exact mul_mem hci (sub_mem (mul_mem hd h1) hdet)
  · obtain ⟨hdi, hd0⟩ := unit_of_not_div hU hd hd'
    obtain ⟨t, htl, ht⟩ := hU.res (M 0 1 * (M 1 1)⁻¹) (mul_mem hb hdi)
    have h2 : (M 0 1 - (t : K) * M 1 1) * L⁻¹ ∈ O := by
      have e : (M 0 1 - (t : K) * M 1 1) * L⁻¹ = M 1 1 * ((M 0 1 * (M 1 1)⁻¹ - t) * L⁻¹) := by
        field_simp
      rw [e]; exact mul_mem hd ht
    refine ⟨⟨t, by omega⟩, (intQ_lt_iff _ htl M).mpr ⟨?_, h2, hc, hd⟩⟩
    have e : (M 0 0 - (t : K) * M 1 0) * L⁻¹ =
        (M 1 1)⁻¹ * ((M 0 0 * M 1 1 - M 0 1 * M 1 0) * L⁻¹ + M 1 0 * ((M 0 1 - (t : K) * M 1 1) * L⁻¹)) := by
      field_simp; ring
    simp only
    rw [e]
    exact mul_mem hdi (add_mem hdet (mul_mem hc h2))

theorem isIntM_inv_smul_iff (M : Matrix (Fin 2) (Fin 2) K) :
    IsIntM O (L⁻¹ • M) ↔ M 0 0 * L⁻¹ ∈ O ∧ M 0 1 * L⁻¹ ∈ O ∧ M 1 0 * L⁻¹ ∈ O ∧ M 1 1 * L⁻¹ ∈ O := by
  rw [isIntM_iff]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_comm L⁻¹]

/-- **Uniqueness.** If `L⁻¹ M` is not integral, at most one `G_t` divides `M`. -/
theorem intQ_unique [CharZero K] (hU : Unif O ℓ L) {M : Matrix (Fin 2) (Fin 2) K}
    (hM' : ¬ IsIntM O (L⁻¹ • M)) {t s : Fin (ℓ + 1)} (ht : IntQ (O := O) ℓ L t M) (hs : IntQ (O := O) ℓ L s M) :
    t = s := by
  rw [isIntM_inv_smul_iff] at hM'
  -- the key step for two upper cosets `s < t < ℓ`
  have two : ∀ t s : Fin (ℓ + 1), (s : ℕ) < t → IntQ (O := O) ℓ L t M → IntQ (O := O) ℓ L s M → False := by
    intro t s hst ht hs
    have hs' : (s : ℕ) < ℓ := by omega
    obtain ⟨hs1, hs2, hc, hd⟩ := (intQ_lt_iff s hs' M).mp hs
    by_cases htl : (t : ℕ) < ℓ
    · obtain ⟨ht1, ht2, -, -⟩ := (intQ_lt_iff t htl M).mp ht
      have hsep := hU.sep t s hst htl
      have hne : ((t : ℕ) : K) - (s : ℕ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => (Nat.ne_of_gt hst) (Nat.cast_injective h))
      have hcL : M 1 0 * L⁻¹ ∈ O := by
        have e : M 1 0 * L⁻¹ = ((t : ℕ) - (s : ℕ) : K)⁻¹ *
            ((M 0 0 - (s : ℕ) * M 1 0) * L⁻¹ - (M 0 0 - (t : ℕ) * M 1 0) * L⁻¹) := by
          field_simp; ring
        rw [e]; exact mul_mem hsep (sub_mem hs1 ht1)
      have hdL : M 1 1 * L⁻¹ ∈ O := by
        have e : M 1 1 * L⁻¹ = ((t : ℕ) - (s : ℕ) : K)⁻¹ *
            ((M 0 1 - (s : ℕ) * M 1 1) * L⁻¹ - (M 0 1 - (t : ℕ) * M 1 1) * L⁻¹) := by
          field_simp; ring
        rw [e]; exact mul_mem hsep (sub_mem hs2 ht2)
      refine hM' ⟨?_, ?_, hcL, hdL⟩
      · have e : M 0 0 * L⁻¹ = (M 0 0 - (s : ℕ) * M 1 0) * L⁻¹ + (s : ℕ) * (M 1 0 * L⁻¹) := by ring
        rw [e]; exact add_mem hs1 (mul_mem (natCast_mem _ _) hcL)
      · have e : M 0 1 * L⁻¹ = (M 0 1 - (s : ℕ) * M 1 1) * L⁻¹ + (s : ℕ) * (M 1 1 * L⁻¹) := by ring
        rw [e]; exact add_mem hs2 (mul_mem (natCast_mem _ _) hdL)
    · obtain ⟨-, -, hcL, hdL⟩ := (intQ_last_iff t htl M).mp ht
      refine hM' ⟨?_, ?_, hcL, hdL⟩
      · have e : M 0 0 * L⁻¹ = (M 0 0 - (s : ℕ) * M 1 0) * L⁻¹ + (s : ℕ) * (M 1 0 * L⁻¹) := by ring
        rw [e]; exact add_mem hs1 (mul_mem (natCast_mem _ _) hcL)
      · have e : M 0 1 * L⁻¹ = (M 0 1 - (s : ℕ) * M 1 1) * L⁻¹ + (s : ℕ) * (M 1 1 * L⁻¹) := by ring
        rw [e]; exact add_mem hs2 (mul_mem (natCast_mem _ _) hdL)
  rcases lt_trichotomy (t : ℕ) s with h | h | h
  · exact (two s t h hs ht).elim
  · exact Fin.ext h
  · exact (two t s h ht hs).elim

/-- **Every coset.** If `L⁻¹ M` is integral, every `G_t` divides `M`. -/
theorem intQ_all (hU : Unif O ℓ L) {M : Matrix (Fin 2) (Fin 2) K} (hM : IsIntM O (L⁻¹ • M))
    (t : Fin (ℓ + 1)) : IntQ (O := O) ℓ L t M := by
  rw [isIntM_inv_smul_iff] at hM
  obtain ⟨h0, h1, h2, h3⟩ := hM
  have up : ∀ x : K, x * L⁻¹ ∈ O → x ∈ O := fun x hx => by
    have e : x = L * (x * L⁻¹) := by field_simp [hU.ne]
    rw [e]; exact mul_mem hU.mem hx
  by_cases ht : (t : ℕ) < ℓ
  · refine (intQ_lt_iff t ht M).mpr ⟨?_, ?_, up _ h2, up _ h3⟩
    · rw [sub_mul, mul_assoc]; exact sub_mem h0 (mul_mem (natCast_mem _ _) h2)
    · rw [sub_mul, mul_assoc]; exact sub_mem h1 (mul_mem (natCast_mem _ _) h3)
  · exact (intQ_last_iff t ht M).mpr ⟨up _ h0, up _ h1, h2, h3⟩

theorem det_ne_zero_of_mul_eq_one {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1) : M.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem inv_eq_of_mul_eq_one {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1) :
    Mi 0 0 = (M.det)⁻¹ * M 1 1 ∧ Mi 0 1 = (M.det)⁻¹ * -M 0 1 ∧ Mi 1 0 = (M.det)⁻¹ * -M 1 0 ∧
      Mi 1 1 = (M.det)⁻¹ * M 0 0 := by
  have h1 : Mi = M⁻¹ := (Matrix.inv_eq_right_inv h).symm
  have hd := det_ne_zero_of_mul_eq_one h
  rw [h1, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  simp

theorem det_inv_of_mul_eq_one {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1) : Mi.det = (M.det)⁻¹ := by
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact eq_inv_of_mul_eq_one_right this

/-- An integral matrix with unit determinant has integral inverse. -/
theorem isIntM_inv_of_det {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1) (hM : IsIntM O M)
    (hd : (M.det)⁻¹ ∈ O) : IsIntM O Mi := by
  obtain ⟨e0, e1, e2, e3⟩ := inv_eq_of_mul_eq_one h
  rw [isIntM_iff] at hM ⊢
  obtain ⟨h0, h1, h2, h3⟩ := hM
  rw [e0, e1, e2, e3]
  exact ⟨mul_mem hd h3, mul_mem hd (neg_mem h1), mul_mem hd (neg_mem h2), mul_mem hd h0⟩

/-- `x = L · unit`. -/
def ValOne (L x : K) : Prop := x * L⁻¹ ∈ O ∧ L * x⁻¹ ∈ O

/-- `x = L² · unit`. -/
def ValTwo (L x : K) : Prop := x * L⁻¹ * L⁻¹ ∈ O ∧ L * L * x⁻¹ ∈ O

/-- The four conditions of the prime Hecke set on a local component `M` (inverse `Mi`) in the matrix frame. -/
def IsS (L : K) (M Mi : Matrix (Fin 2) (Fin 2) K) : Prop :=
  IsIntM O M ∧ IsIntM O (L • Mi) ∧ ¬ IsIntM O Mi ∧ ¬ IsIntM O (L⁻¹ • M)

theorem isIntM_smul_iff (c : K) (M : Matrix (Fin 2) (Fin 2) K) :
    IsIntM O (c • M) ↔ c * M 0 0 ∈ O ∧ c * M 0 1 ∈ O ∧ c * M 1 0 ∈ O ∧ c * M 1 1 ∈ O := by
  rw [isIntM_iff]; simp only [Matrix.smul_apply, smul_eq_mul]

/-- **The Hecke conditions in the frame give `det = L · unit`.** -/
theorem valOne_det_of_isS (hU : Unif O ℓ L) {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1)
    (hS : IsS (O := O) L M Mi) : ValOne (O := O) L M.det := by
  obtain ⟨hM, hLMi, hnMi, hnM⟩ := hS
  have hd0 := det_ne_zero_of_mul_eq_one h
  have hΔ := hM.det_mem
  have h1 : (M.det)⁻¹ ∉ O := fun hi => hnMi (isIntM_inv_of_det h hM hi)
  refine ⟨hU.div _ hΔ h1, ?_⟩
  have h2 : L * L * (M.det)⁻¹ ∈ O := by
    have := hLMi.det_mem
    rw [Matrix.det_smul, det_inv_of_mul_eq_one h] at this
    simpa [pow_two] using this
  have h3 : (L * L * (M.det)⁻¹)⁻¹ ∉ O := by
    intro hx
    apply hnM
    obtain ⟨e0, e1, e2, e3⟩ := inv_eq_of_mul_eq_one h
    rw [isIntM_smul_iff] at hLMi
    obtain ⟨g0, g1, g2, g3⟩ := hLMi
    rw [e0, e1, e2, e3] at *
    rw [isIntM_inv_smul_iff]
    have hL := hU.ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : M 0 0 * L⁻¹ = (L * L * (M.det)⁻¹)⁻¹ * (L * ((M.det)⁻¹ * M 0 0)) := by field_simp
      rw [e]; exact mul_mem hx g3
    · have e : M 0 1 * L⁻¹ = -((L * L * (M.det)⁻¹)⁻¹ * (L * ((M.det)⁻¹ * -M 0 1))) := by field_simp
      rw [e]; exact neg_mem (mul_mem hx g1)
    · have e : M 1 0 * L⁻¹ = -((L * L * (M.det)⁻¹)⁻¹ * (L * ((M.det)⁻¹ * -M 1 0))) := by field_simp
      rw [e]; exact neg_mem (mul_mem hx g2)
    · have e : M 1 1 * L⁻¹ = (L * L * (M.det)⁻¹)⁻¹ * (L * ((M.det)⁻¹ * M 1 1)) := by field_simp
      rw [e]; exact mul_mem hx g0
  have := hU.div _ h2 h3
  have e : L * (M.det)⁻¹ = L * L * (M.det)⁻¹ * L⁻¹ := by field_simp [hU.ne]
  rw [e]; exact this

/-- **Conversely**, an integral matrix with `det = L · unit` satisfies the four conditions. -/
theorem isS_of_valOne_det (hU : Unif O ℓ L) {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1)
    (hM : IsIntM O M) (hv : ValOne (O := O) L M.det) : IsS (O := O) L M Mi := by
  obtain ⟨hv1, hv2⟩ := hv
  have hd0 := det_ne_zero_of_mul_eq_one h
  obtain ⟨e0, e1, e2, e3⟩ := inv_eq_of_mul_eq_one h
  refine ⟨hM, ?_, ?_, ?_⟩
  · rw [isIntM_smul_iff, e0, e1, e2, e3]
    rw [isIntM_iff] at hM
    obtain ⟨h0, h1, h2, h3⟩ := hM
    simp only [← mul_assoc]
    exact ⟨mul_mem hv2 h3, mul_mem hv2 (neg_mem h1), mul_mem hv2 (neg_mem h2), mul_mem hv2 h0⟩
  · intro hMi
    have := hMi.det_mem
    rw [det_inv_of_mul_eq_one h] at this
    apply hU.inv_not
    have e : L⁻¹ = (M.det)⁻¹ * (M.det * L⁻¹) := by field_simp
    rw [e]; exact mul_mem this hv1
  · intro hLM
    have := hLM.det_mem
    rw [Matrix.det_smul] at this
    apply hU.inv_not
    have e : L⁻¹ = (L⁻¹ ^ Fintype.card (Fin 2) * M.det) * (L * (M.det)⁻¹) := by
      simp only [Fintype.card_fin]; field_simp [hU.ne]
    rw [e]; exact mul_mem this hv2

theorem det_Gi_mul (hL : L ≠ 0) (t : Fin (ℓ + 1)) (M : Matrix (Fin 2) (Fin 2) K) :
    (Gi ℓ L t * M).det = L⁻¹ * M.det := by
  rw [Matrix.det_mul, det_Gi hL]

theorem Gi_mul_mul (hL : L ≠ 0) (t : Fin (ℓ + 1)) {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1) :
    (Gi ℓ L t * M) * (Mi * Gm ℓ L t) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h, Matrix.one_mul, Gi_mul_Gm hL]

/-- **The count at `det = L² · unit`**: `G_t⁻¹ M` satisfies the Hecke conditions exactly when it is integral. -/
theorem isS_Gi_mul_iff (hU : Unif O ℓ L) {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1)
    (hv : ValTwo (O := O) L M.det) (t : Fin (ℓ + 1)) :
    IsS (O := O) L (Gi ℓ L t * M) (Mi * Gm ℓ L t) ↔ IntQ (O := O) ℓ L t M := by
  constructor
  · exact fun hS => hS.1
  · intro hQ
    refine isS_of_valOne_det hU (Gi_mul_mul hU.ne t h) hQ ?_
    have hd0 := det_ne_zero_of_mul_eq_one h
    rw [det_Gi_mul hU.ne]
    obtain ⟨h1, h2⟩ := hv
    refine ⟨?_, ?_⟩
    · have e : L⁻¹ * M.det * L⁻¹ = M.det * L⁻¹ * L⁻¹ := by ring
      rw [e]; exact h1
    · have e : L * (L⁻¹ * M.det)⁻¹ = L * L * (M.det)⁻¹ := by field_simp [hU.ne]
      rw [e]; exact h2

theorem valTwo_of_isS_Gi_mul (hU : Unif O ℓ L) {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1)
    (t : Fin (ℓ + 1)) (hS : IsS (O := O) L (Gi ℓ L t * M) (Mi * Gm ℓ L t)) : ValTwo (O := O) L M.det := by
  have hd0 := det_ne_zero_of_mul_eq_one h
  obtain ⟨h1, h2⟩ := valOne_det_of_isS hU (Gi_mul_mul hU.ne t h) hS
  rw [det_Gi_mul hU.ne] at h1 h2
  refine ⟨?_, ?_⟩
  · have e : M.det * L⁻¹ * L⁻¹ = L⁻¹ * M.det * L⁻¹ := by ring
    rw [e]; exact h1
  · have e : L * L * (M.det)⁻¹ = L * (L⁻¹ * M.det)⁻¹ := by field_simp [hU.ne]
    rw [e]; exact h2

/-- `L^k = L² · unit` only for `k = 2`. -/
theorem eq_two_of_valTwo_pow (hU : Unif O ℓ L) (k : ℕ) (hk : ValTwo (O := O) L (L ^ k)) : k = 2 := by
  obtain ⟨h1, h2⟩ := hk
  have hL := hU.ne
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · exfalso; apply hU.inv_not
      have e : L⁻¹ = L ^ 0 * L⁻¹ * L⁻¹ * L := by field_simp
      rw [e]; exact mul_mem h1 hU.mem
    · exfalso; apply hU.inv_not
      have e : L⁻¹ = L ^ 1 * L⁻¹ * L⁻¹ := by field_simp
      rw [e]; exact h1
    · rfl
  · exfalso; apply hU.inv_not
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have e : L⁻¹ = L * L * (L ^ (m + 3))⁻¹ * L ^ m := by
      rw [pow_add]; field_simp
    rw [e]; exact mul_mem h2 (pow_mem hU.mem m)

/-- **All cosets.** Every `M` with the Hecke conditions is `G_t u` with `u` integral, of integral inverse. -/
theorem exists_Gi_mul_unit (hU : Unif O ℓ L) {M Mi : Matrix (Fin 2) (Fin 2) K} (h : M * Mi = 1)
    (hS : IsS (O := O) L M Mi) :
    ∃ t : Fin (ℓ + 1), IsIntM O (Gi ℓ L t * M) ∧ IsIntM O (Mi * Gm ℓ L t) := by
  have hv := valOne_det_of_isS hU h hS
  obtain ⟨t, ht⟩ := exists_intQ hU hS.1 hv.1
  refine ⟨t, ht, isIntM_inv_of_det (Gi_mul_mul hU.ne t h) ht ?_⟩
  rw [det_Gi_mul hU.ne]
  have hd0 := det_ne_zero_of_mul_eq_one h
  have e : (L⁻¹ * M.det)⁻¹ = L * (M.det)⁻¹ := by field_simp [hU.ne]
  rw [e]; exact hv.2

theorem isS_Gm (hU : Unif O ℓ L) (t : Fin (ℓ + 1)) : IsS (O := O) L (Gm ℓ L t) (Gi ℓ L t) := by
  refine isS_of_valOne_det hU (Gm_mul_Gi hU.ne t) (isIntM_Gm hU t) ?_
  rw [det_Gm]
  refine ⟨?_, ?_⟩
  · rw [mul_inv_cancel₀ hU.ne]; exact one_mem _
  · rw [mul_inv_cancel₀ hU.ne]; exact one_mem _

/-- **Distinct cosets.** -/
theorem eq_of_isIntM_Gi_mul_Gm [CharZero K] (hU : Unif O ℓ L) {t s : Fin (ℓ + 1)}
    (h : IsIntM O (Gi ℓ L t * Gm ℓ L s)) : t = s := by
  have hs : IntQ (O := O) ℓ L s (Gm ℓ L s) := by
    unfold IntQ; rw [Gi_mul_Gm hU.ne]; exact isIntM_one O
  exact intQ_unique hU (isS_Gm hU s).2.2.2 h hs

end Local

end RH.EichlerTrace.PartF
