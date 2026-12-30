import Mathlib

/-!
# The readout of a two-outcome measurement: what it keeps and what it destroys

Tom, 2026-12-30, on thesis_final chapter 11 §11.5.2 ("collapse is the Atkin–Lehner involution"): "Measurement = Frobenius.
Write the link: collapse is the uniformiser shift, trivial exactly at the Monster primes."

The chapter's measurement is a two-outcome observable `W` with `W² = 1` and outcome projectors `P± = (1 ± W)/2`. A pointer
coupled to it and then forgotten leaves the readout channel `ρ ↦ P₊ρP₊ + P₋ρP₋ = ½(ρ + WρW)`, and monitoring for a time leaves
`ρ ↦ ½(1 + r)ρ + ½(1 − r)WρW`, `r = e^{−2γt}`. This file proves the algebra of that channel for any square matrix `W` over `ℚ`.

* `pPlus_mul_self`, `pMinus_mul_self`, `pPlus_mul_pMinus`, `pMinus_mul_pPlus`, `pPlus_add_pMinus`: with `W² = 1` the two
  projectors are idempotent, orthogonal and complete.
* `readout_eq_proj`: `½(ρ + WρW) = P₊ρP₊ + P₋ρP₋`, for every `W`.
* `readout_readout`: with `W² = 1` reading out twice is reading out once.
* `pPlus_readout_pMinus`, `pPlus_readout_pPlus`, `pMinus_readout_pMinus`: **the readout erases exactly the coherence between
  the two outcomes**: it keeps each outcome's block of `ρ` and sets the cross blocks to zero.
* `readout_eq_self_iff`: with `W² = 1`, `ρ` survives the readout exactly when it commutes with `W`.
* `monitor_monitor`, `monitor_zero`, `monitor_one`: the monitoring family composes as `D_r D_s = D_{rs}`; `D_0` is the readout
  and `D_1` does nothing.
* **`readout_trivial_iff`**: if every diagonal entry of `W` is `0` or `1` (as for the matrix of a map on a finite set, such as
  Frobenius on the supersingular places), the readout changes no `ρ` at all exactly when `W = 1`.

**Triviality check.** These are finite-dimensional identities; `readout_trivial_iff` uses Mathlib's
`Matrix.mem_range_scalar_of_commute_single` (a matrix commuting with every elementary matrix is scalar). The content of the
link is in `MeasurementFrobenius.lean`, where `W` is the Frobenius operator of the supersingular genus.
-/

set_option autoImplicit false

namespace RH.MeasurementFrobenius

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The projector on the outcome `+1`: `P₊ = (1 + W)/2`. -/
def pPlus (W : Matrix ι ι ℚ) : Matrix ι ι ℚ := (1 / 2 : ℚ) • (1 + W)

/-- The projector on the outcome `−1`: `P₋ = (1 − W)/2`. -/
def pMinus (W : Matrix ι ι ℚ) : Matrix ι ι ℚ := (1 / 2 : ℚ) • (1 - W)

/-- **The readout channel** of the measurement `W`: `ρ ↦ ½(ρ + WρW)`. -/
def readout (W ρ : Matrix ι ι ℚ) : Matrix ι ι ℚ := (1 / 2 : ℚ) • (ρ + W * ρ * W)

/-- **Monitoring for a time**: `ρ ↦ ½(1 + r)ρ + ½(1 − r)WρW` (`r = e^{−2γt}` in the chapter). -/
def monitor (W : Matrix ι ι ℚ) (r : ℚ) (ρ : Matrix ι ι ℚ) : Matrix ι ι ℚ :=
  ((1 + r) / 2) • ρ + ((1 - r) / 2) • (W * ρ * W)

variable {W : Matrix ι ι ℚ}

omit [Fintype ι] in
theorem pPlus_add_pMinus : pPlus W + pMinus W = 1 := by
  ext i j
  simp only [pPlus, pMinus, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem pPlus_mul_self (hW : W * W = 1) : pPlus W * pPlus W = pPlus W := by
  have h : (1 + W) * (1 + W) = (2 : ℚ) • (1 + W) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hW, two_smul]
    abel
  rw [pPlus, smul_mul_assoc, mul_smul_comm, smul_smul, h, smul_smul]
  norm_num

theorem pMinus_mul_self (hW : W * W = 1) : pMinus W * pMinus W = pMinus W := by
  have h : (1 - W) * (1 - W) = (2 : ℚ) • (1 - W) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hW, two_smul]
    abel
  rw [pMinus, smul_mul_assoc, mul_smul_comm, smul_smul, h, smul_smul]
  norm_num

theorem pPlus_mul_pMinus (hW : W * W = 1) : pPlus W * pMinus W = 0 := by
  have h : (1 + W) * (1 - W) = 0 := by
    simp only [add_mul, mul_sub, one_mul, mul_one, hW]
    abel
  rw [pPlus, pMinus, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]

theorem pMinus_mul_pPlus (hW : W * W = 1) : pMinus W * pPlus W = 0 := by
  have h : (1 - W) * (1 + W) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, hW]
    abel
  rw [pPlus, pMinus, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]

/-- **The readout is the sum of the two outcome blocks**: `½(ρ + WρW) = P₊ρP₊ + P₋ρP₋`, for every `W`. -/
theorem readout_eq_proj (W ρ : Matrix ι ι ℚ) :
    readout W ρ = pPlus W * ρ * pPlus W + pMinus W * ρ * pMinus W := by
  have h : (1 + W) * ρ * (1 + W) + (1 - W) * ρ * (1 - W) = (2 : ℚ) • (ρ + W * ρ * W) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, two_smul]
    abel
  simp only [readout, pPlus, pMinus, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← smul_add, h, smul_smul]
  norm_num

private theorem conj_conj (hW : W * W = 1) (ρ : Matrix ι ι ℚ) : W * (W * ρ * W) * W = ρ := by
  simp only [← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [Matrix.mul_assoc, hW, Matrix.mul_one]

/-- **Reading out twice is reading out once.** -/
theorem readout_readout (hW : W * W = 1) (ρ : Matrix ι ι ℚ) : readout W (readout W ρ) = readout W ρ := by
  simp only [readout, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, conj_conj hW]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- **The readout erases the coherence between the two outcomes.** -/
theorem pPlus_readout_pMinus (hW : W * W = 1) (ρ : Matrix ι ι ℚ) : pPlus W * readout W ρ * pMinus W = 0 := by
  have hPP : ∀ Y : Matrix ι ι ℚ, pPlus W * (pPlus W * Y) = pPlus W * Y := fun Y => by
    rw [← Matrix.mul_assoc, pPlus_mul_self hW]
  have hPM : ∀ Y : Matrix ι ι ℚ, pPlus W * (pMinus W * Y) = 0 := fun Y => by
    rw [← Matrix.mul_assoc, pPlus_mul_pMinus hW, Matrix.zero_mul]
  rw [readout_eq_proj]
  simp only [mul_add, Matrix.mul_assoc, hPP, hPM, pPlus_mul_pMinus hW, Matrix.mul_zero, add_zero]

/-- **The readout keeps the `+1` block.** -/
theorem pPlus_readout_pPlus (hW : W * W = 1) (ρ : Matrix ι ι ℚ) :
    pPlus W * readout W ρ * pPlus W = pPlus W * ρ * pPlus W := by
  have hPP : ∀ Y : Matrix ι ι ℚ, pPlus W * (pPlus W * Y) = pPlus W * Y := fun Y => by
    rw [← Matrix.mul_assoc, pPlus_mul_self hW]
  have hPM : ∀ Y : Matrix ι ι ℚ, pPlus W * (pMinus W * Y) = 0 := fun Y => by
    rw [← Matrix.mul_assoc, pPlus_mul_pMinus hW, Matrix.zero_mul]
  rw [readout_eq_proj]
  simp only [mul_add, Matrix.mul_assoc, hPP, hPM, pPlus_mul_self hW, add_zero]

/-- **The readout keeps the `−1` block.** -/
theorem pMinus_readout_pMinus (hW : W * W = 1) (ρ : Matrix ι ι ℚ) :
    pMinus W * readout W ρ * pMinus W = pMinus W * ρ * pMinus W := by
  have hMM : ∀ Y : Matrix ι ι ℚ, pMinus W * (pMinus W * Y) = pMinus W * Y := fun Y => by
    rw [← Matrix.mul_assoc, pMinus_mul_self hW]
  have hMP : ∀ Y : Matrix ι ι ℚ, pMinus W * (pPlus W * Y) = 0 := fun Y => by
    rw [← Matrix.mul_assoc, pMinus_mul_pPlus hW, Matrix.zero_mul]
  rw [readout_eq_proj]
  simp only [mul_add, Matrix.mul_assoc, hMM, hMP, pMinus_mul_self hW, zero_add]

/-- **What survives the readout**: with `W² = 1`, `ρ` is unchanged exactly when it commutes with `W`. -/
theorem readout_eq_self_iff (hW : W * W = 1) (ρ : Matrix ι ι ℚ) : readout W ρ = ρ ↔ W * ρ = ρ * W := by
  have key : readout W ρ = ρ ↔ W * ρ * W = ρ := by
    constructor
    · intro h
      ext i j
      have := congrFun (congrFun h i) j
      simp only [readout, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at this
      linarith
    · intro h
      ext i j
      simp only [readout, h, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
  rw [key]
  constructor
  · intro h
    calc W * ρ = W * ρ * (W * W) := by rw [hW, Matrix.mul_one]
      _ = W * ρ * W * W := by rw [← Matrix.mul_assoc]
      _ = ρ * W := by rw [h]
  · intro h
    rw [h, Matrix.mul_assoc, hW, Matrix.mul_one]

/-- **Monitoring composes**: `D_r ∘ D_s = D_{rs}`. -/
theorem monitor_monitor (hW : W * W = 1) (r s : ℚ) (ρ : Matrix ι ι ℚ) :
    monitor W r (monitor W s ρ) = monitor W (r * s) ρ := by
  simp only [monitor, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, conj_conj hW]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem monitor_zero (ρ : Matrix ι ι ℚ) : monitor W 0 ρ = readout W ρ := by
  ext i j
  simp only [monitor, readout, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem monitor_one (ρ : Matrix ι ι ℚ) : monitor W 1 ρ = ρ := by
  ext i j
  simp only [monitor, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- **The readout changes nothing exactly when `W = 1`**, for a `W` whose diagonal entries are `0` or `1` (the matrix of a map
of a finite set). -/
theorem readout_trivial_iff (hdiag : ∀ i, W i i = 0 ∨ W i i = 1) :
    (∀ ρ : Matrix ι ι ℚ, readout W ρ = ρ) ↔ W = 1 := by
  constructor
  · intro h
    have hconj : ∀ ρ : Matrix ι ι ℚ, W * ρ * W = ρ := fun ρ => by
      ext i j
      have := congrFun (congrFun (h ρ) i) j
      simp only [readout, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at this
      linarith
    have hW : W * W = 1 := by simpa using hconj 1
    have hcomm : Pairwise fun i j => Commute (Matrix.single i j (1 : ℚ)) W := by
      intro i j _
      exact ((readout_eq_self_iff hW (Matrix.single i j 1)).1 (h _)).symm
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single hcomm
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact Subsingleton.elim _ _
    · have : Nonempty ι := ⟨i₀⟩
      have hc1 : c * c = 1 := by
        have : Matrix.scalar ι (c * c) = Matrix.scalar ι 1 := by
          rw [map_mul, hc, hW, map_one]
        exact (Matrix.scalar_inj).1 this
      have hci : W i₀ i₀ = c := by rw [← hc]; simp
      have hc' : c = 1 := by
        rcases hdiag i₀ with h0 | h1
        · rw [hci] at h0
          rw [h0] at hc1
          norm_num at hc1
        · rwa [hci] at h1
      rw [← hc, hc', map_one]
  · rintro rfl ρ
    ext i j
    simp only [readout, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

end RH.MeasurementFrobenius
