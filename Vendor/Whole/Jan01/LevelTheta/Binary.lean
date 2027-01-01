import Vendor.Whole.Jan01.LevelTheta.Harmonic
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Binary theta series: weight 1 and weight 3 on `Γ₀(D)` with the character of `−D`

Tom, 2027-01-01: "Weight-3 thetas" (`dag/plans/2027-01-01_level_N_theta_plan.md`, step 7).

For a positive binary form `[A, B, C]` with `D = 4AC − B² > 0`, **`binL A B C`** is the lattice of `ℝ²` with basis
`e₁ = (√(2A), 0)`, `e₂ = (B/√(2A), √(D/(2A)))`, so `|m e₁ + n e₂|²/2 = Am² + Bmn + Cn²`. With `P(v) = (v₁ + iv₂)²`
(`ℓ_a²`, `a = (1, i)` isotropic, the tree's `EichlerTheta.isoSpan 2 2`):

* **`binL_disc`**: `|L*/L| = D` (`covol² = det Gram = D`); **`binL_level`**: every `w ∈ L*` has `Dw ∈ L`, `D|w|² ∈ 2ℤ`
  (the dual basis is `(2C e₁ − B e₂)/D`, `(2A e₂ − B e₁)/D`).
* **`binary_weight_one`**: `Θ_L(γτ) = (−D / p)(cτ + d) Θ_L(τ)` for `γ ∈ Γ₀(D)`;
* **`binary_weight_three`**: `Θ_{L,P}(γτ) = (−D / p)(cτ + d)³ Θ_{L,P}(τ)`, for every odd prime `p ≡ a (mod c)`, `p ∤ c`.

At `D = 167` these are the eleven forms of discriminant `−167` (`(1,1,42)`, `(2,±1,21)`, `(3,±1,14)`, `(4,±3,11)`,
`(6,±1,7)`, `(6,±5,8)`): eleven theta series of weight 3 on `Γ₀(167)` with the character `(−167/·)`, the thesis' CM part
of `S₃(Γ₀(167), χ₋₁₆₇)` (ch. 8, item 68).
-/

set_option autoImplicit false

open Complex MeasureTheory Module
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify
open RH.ThetaEveryRank RH.EichlerTheta

namespace RH.LevelTheta

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Binary

variable (A B C : ℤ)

/-- `e₁ = (√(2A), 0)`. -/
noncomputable def e₁ : ℝ² := WithLp.toLp 2 ![Real.sqrt (2 * A), 0]

/-- `e₂ = (B/√(2A), √(D/(2A)))`. -/
noncomputable def e₂ : ℝ² := WithLp.toLp 2 ![B / Real.sqrt (2 * A), Real.sqrt ((4 * A * C - B ^ 2) / (2 * A))]

theorem inner_two (x y : Fin 2 → ℝ) : inner ℝ (WithLp.toLp 2 x : ℝ²) (WithLp.toLp 2 y) = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

variable {A B C}

theorem inner_e (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) :
    inner ℝ (e₁ A) (e₁ A) = 2 * A ∧ inner ℝ (e₁ A) (e₂ A B C) = B ∧ inner ℝ (e₂ A B C) (e₁ A) = B ∧
      inner ℝ (e₂ A B C) (e₂ A B C) = 2 * C := by
  have h2A : (0 : ℝ) < 2 * A := by exact_mod_cast (by omega : (0 : ℤ) < 2 * A)
  have hs := Real.sq_sqrt h2A.le
  have hs0 : Real.sqrt (2 * A) ≠ 0 := (Real.sqrt_pos.2 h2A).ne'
  have hDR : (0 : ℝ) ≤ (4 * A * C - B ^ 2) / (2 * A) := by
    apply div_nonneg _ h2A.le; exact_mod_cast hD.le
  have ht := Real.sq_sqrt hDR
  simp only [e₁, e₂, inner_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨by rw [← sq, hs]; ring, by field_simp; simp, by field_simp; ring, ?_⟩
  rw [← sq, ← sq, ht, div_pow, hs]
  field_simp
  ring

theorem e_li (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) : LinearIndependent ℝ ![e₁ A, e₂ A B C] := by
  have h2A : (0 : ℝ) < 2 * A := by exact_mod_cast (by omega : (0 : ℤ) < 2 * A)
  have hDR : (0 : ℝ) < (4 * A * C - B ^ 2) / (2 * A) := by
    apply div_pos _ h2A; exact_mod_cast hD
  have h1 : e₁ A ≠ 0 := by
    intro h
    have := congrArg (fun v : ℝ² => v 0) h
    simp [e₁] at this
    exact (Real.sqrt_pos.2 (by exact_mod_cast hA : (0 : ℝ) < A)).ne' this
  rw [LinearIndependent.pair_iff' h1]
  intro a h
  have := congrArg (fun v : ℝ² => v 1) h
  simp [e₁, e₂] at this
  exact (Real.sqrt_pos.2 hDR).ne' this.symm

/-- The `ℝ`-basis `e₁, e₂`. -/
noncomputable def bR (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) : Basis (Fin 2) ℝ ℝ² :=
  basisOfLinearIndependentOfCardEqFinrank (e_li hA hD) (by simp)

theorem bR_apply (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) : ⇑(bR hA hD) = ![e₁ A, e₂ A B C] := by
  simp [bR]

/-- **The lattice of `[A, B, C]`.** -/
noncomputable abbrev binL (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) : Submodule ℤ ℝ² :=
  Submodule.span ℤ (Set.range (bR hA hD))

theorem mem_binL (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (x : ℝ²) :
    x ∈ binL hA hD ↔ ∃ m n : ℤ, (m : ℝ) • e₁ A + (n : ℝ) • e₂ A B C = x := by
  rw [Submodule.mem_span_range_iff_exists_fun, bR_apply]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨f 0, f 1, ?_⟩
    simp [Fin.sum_univ_two, Int.cast_smul_eq_zsmul]
  · rintro ⟨m, n, rfl⟩
    refine ⟨![m, n], ?_⟩
    simp [Fin.sum_univ_two, Int.cast_smul_eq_zsmul]

theorem binL_gram (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (m n m' n' : ℤ) :
    inner ℝ ((m : ℝ) • e₁ A + (n : ℝ) • e₂ A B C) ((m' : ℝ) • e₁ A + (n' : ℝ) • e₂ A B C) =
      ((2 * A * m * m' + B * (m * n' + n * m') + 2 * C * n * n' : ℤ) : ℝ) := by
  obtain ⟨h11, h12, h21, h22⟩ := inner_e hA hD
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11, h12, h21, h22]
  push_cast; ring

theorem binL_int (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (x y : binL hA hD) :
    ∃ k : ℤ, inner ℝ (x : ℝ²) (y : ℝ²) = k := by
  obtain ⟨m, n, hx⟩ := (mem_binL hA hD x).1 x.2
  obtain ⟨m', n', hy⟩ := (mem_binL hA hD y).1 y.2
  exact ⟨_, by rw [← hx, ← hy, binL_gram hA hD]⟩

theorem binL_even (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (x : binL hA hD) :
    ∃ k : ℤ, ‖(x : ℝ²)‖ ^ 2 = 2 * k := by
  obtain ⟨m, n, hx⟩ := (mem_binL hA hD x).1 x.2
  refine ⟨A * m * m + B * m * n + C * n * n, ?_⟩
  rw [← real_inner_self_eq_norm_sq, ← hx, binL_gram hA hD]
  push_cast; ring

theorem e₁_mem (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) : e₁ A ∈ binL hA hD :=
  (mem_binL hA hD _).2 ⟨1, 0, by simp⟩

theorem e₂_mem (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) : e₂ A B C ∈ binL hA hD :=
  (mem_binL hA hD _).2 ⟨0, 1, by simp⟩

/-- **The level**: every `w ∈ L*` has `Dw ∈ L` and `D|w|² ∈ 2ℤ`. -/
theorem binL_level (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (w : ℝ²) (hw : w ∈ DualLattice (binL hA hD)) :
    ((4 * A * C - B ^ 2 : ℤ) : ℝ) • w ∈ binL hA hD ∧
      ∃ k : ℤ, ((4 * A * C - B ^ 2 : ℤ) : ℝ) * ‖w‖ ^ 2 = 2 * k := by
  obtain ⟨h11, h12, h21, h22⟩ := inner_e hA hD
  obtain ⟨m1, hm1⟩ := (mem_dual_iff _ w).1 hw _ (e₁_mem hA hD)
  obtain ⟨m2, hm2⟩ := (mem_dual_iff _ w).1 hw _ (e₂_mem hA hD)
  have hrep := (bR hA hD).sum_repr w
  rw [Fin.sum_univ_two, bR_apply] at hrep
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hrep
  set s := (bR hA hD).repr w 0
  set t := (bR hA hD).repr w 1
  have e1 : (m1 : ℝ) = 2 * A * s + B * t := by
    rw [← hm1, ← hrep, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
  have e2 : (m2 : ℝ) = B * s + 2 * C * t := by
    rw [← hm2, ← hrep, inner_add_left, real_inner_smul_left, real_inner_smul_left, h12, h22]; ring
  constructor
  · refine (mem_binL hA hD _).2 ⟨2 * C * m1 - B * m2, 2 * A * m2 - B * m1, ?_⟩
    rw [← hrep, smul_add, smul_smul, smul_smul]
    push_cast
    rw [e1, e2]
    congr 1 <;> congr 1 <;> ring
  · refine ⟨C * m1 * m1 - B * m1 * m2 + A * m2 * m2, ?_⟩
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← hrep]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, h11, h12, h21, h22]
    push_cast
    rw [e1, e2]
    ring

/-- **The discriminant**: `|L*/L| = D`. -/
theorem binL_disc (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) :
    (Nat.card (DiscriminantGroup (binL hA hD)) : ℝ) = ((4 * A * C - B ^ 2 : ℤ) : ℝ) := by
  have hLD : binL hA hD ≤ DualLattice (binL hA hD) := fun ℓ hℓ =>
    (mem_dual_iff _ ℓ).2 fun y hy => binL_int hA hD ⟨ℓ, hℓ⟩ ⟨y, hy⟩
  rw [card_discriminantGroup_eq_covolume_sq _ hLD, covolume_sq_gram _ ((bR hA hD).restrictScalars ℤ)]
  obtain ⟨h11, h12, h21, h22⟩ := inner_e hA hD
  simp only [Basis.restrictScalars_apply, bR_apply, Matrix.det_fin_two, Matrix.gram_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, h11, h12, h21, h22]
  push_cast; ring

theorem binL_disc_nat (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) :
    ((Nat.card (DiscriminantGroup (binL hA hD)) : ℕ) : ℤ) = 4 * A * C - B ^ 2 := by
  have := binL_disc hA hD
  exact_mod_cast this

theorem binL_level_c (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2) (c : ℕ) (hc : (4 * A * C - B ^ 2) ∣ (c : ℤ)) :
    ∀ w ∈ DualLattice (binL hA hD), (c : ℝ) • w ∈ binL hA hD ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k := by
  obtain ⟨q, hq⟩ := hc
  intro w hw
  obtain ⟨h1, k, hk⟩ := binL_level hA hD w hw
  have hcq : (c : ℝ) = ((4 * A * C - B ^ 2 : ℤ) : ℝ) * q := by exact_mod_cast hq
  refine ⟨?_, q * k, ?_⟩
  · rw [hcq, mul_comm, ← smul_smul]
    obtain ⟨m', n', hmn⟩ := (mem_binL hA hD _).1 h1
    refine (mem_binL hA hD _).2 ⟨q * m', q * n', ?_⟩
    rw [← hmn, smul_add, smul_smul, smul_smul]
    push_cast; rfl
  · rw [hcq, mul_comm _ (q : ℝ), mul_assoc, hk]; push_cast; ring

end Binary

/-- The weight `P(v) = (v₁ + iv₂)²`. -/
noncomputable def Psq : ℝ² → ℂ := fun v => isoForm ![1, I] v ^ 2

theorem Psq_mem : Psq ∈ isoSpan 2 2 :=
  Submodule.subset_span ⟨![1, I], by simp [IsIso, Fin.sum_univ_two], rfl⟩

theorem Psq_le (v : ℝ²) : ‖Psq v‖ ≤ 1 * (1 + ‖v‖ ^ 2) := by
  have h := norm_isoForm_le ![1, I] v
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, norm_one, norm_I] at h
  have : ‖Psq v‖ = ‖isoForm ![1, I] v‖ ^ 2 := by simp [Psq, norm_pow]
  -- `|v₁ + iv₂| = |v|`.
  have hv : ‖isoForm ![1, I] v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [isoForm, Fin.sum_univ_two, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
    ring
  rw [this, hv]; linarith

/-- **Weight 3**: `Θ_{[A,B,C], (v₁+iv₂)²}(γτ) = (−D / p)(cτ + d)³ Θ(τ)` on `Γ₀(D)`, `p ≡ a (mod c)` an odd prime, `p ∤ c`. -/
theorem binary_weight_three {A B C : ℤ} (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2)
    (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1) (hc : (4 * A * C - B ^ 2) ∣ (c : ℤ))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpc : ¬ p ∣ c) (m : ℤ) (hpa : (p : ℤ) = a + m * c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    wSeries (binL hA hD) Psq ((a * τ + b) / (c * τ + d)) =
      chiC (ZMod p) (-((4 * A * C - B ^ 2 : ℤ) : ZMod p)) * ((c : ℂ) * τ + d) ^ 3 *
        wSeries (binL hA hD) Psq τ := by
  have h := theta_multiplierP (binL hA hD) (binL_int hA hD) (binL_even hA hD) Psq_mem 1 Psq_le 1 rfl a b d c hdet
    (binL_level_c hA hD c hc) p hp2 hpc m hpa τ hτ
  rw [h]
  have hcard : ((Nat.card (DiscriminantGroup (binL hA hD)) : ℕ) : ZMod p) = ((4 * A * C - B ^ 2 : ℤ) : ZMod p) := by
    rw [← binL_disc_nat hA hD]; push_cast; rfl
  rw [hcard]
  ring_nf

/-- **Weight 1**: `Θ_{[A,B,C]}(γτ) = (−D / p)(cτ + d) Θ(τ)` on `Γ₀(D)`. -/
theorem binary_weight_one {A B C : ℤ} (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2)
    (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1) (hc : (4 * A * C - B ^ 2) ∣ (c : ℤ))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpc : ¬ p ∣ c) (m : ℤ) (hpa : (p : ℤ) = a + m * c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    thetaSeries (binL hA hD) ((a * τ + b) / (c * τ + d)) =
      chiC (ZMod p) (-((4 * A * C - B ^ 2 : ℤ) : ZMod p)) * ((c : ℂ) * τ + d) * thetaSeries (binL hA hD) τ := by
  have h := theta_multiplier (binL hA hD) (binL_int hA hD) (binL_even hA hD) 1 rfl a b d c hdet
    (binL_level_c hA hD c hc) p hp2 hpc m hpa τ hτ
  rw [h]
  have hcard : ((Nat.card (DiscriminantGroup (binL hA hD)) : ℕ) : ZMod p) = ((4 * A * C - B ^ 2 : ℤ) : ZMod p) := by
    rw [← binL_disc_nat hA hD]; push_cast; rfl
  rw [hcard]
  ring_nf

/-- The eleven reduced forms `[A, B, C]` of discriminant `−167` (class number `11`). -/
def forms167 : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 42), (2, 1, 21), (2, -1, 21), (3, 1, 14), (3, -1, 14), (4, 3, 11), (4, -3, 11), (6, 1, 7), (6, -1, 7),
    (6, 5, 8), (6, -5, 8)]

theorem forms167_spec : forms167.length = 11 ∧
    ∀ f ∈ forms167, 0 < f.1 ∧ 4 * f.1 * f.2.2 - f.2.1 ^ 2 = 167 ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 := by decide

/-- **The eleven weight-3 theta series at `167`**: for each reduced form of discriminant `−167`,
`Θ_{[A,B,C],(v₁+iv₂)²}(γτ) = (−167 / p)(cτ + d)³ Θ(τ)` on `Γ₀(167)`. -/
theorem weight_three_167 (f : ℤ × ℤ × ℤ) (hf : f ∈ forms167) :
    ∃ (hA : 0 < f.1) (hD : 0 < 4 * f.1 * f.2.2 - f.2.1 ^ 2), ∀ (a b d : ℤ) (c : ℕ) [NeZero c],
      a * d - b * c = 1 → (167 : ℤ) ∣ c → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ p ∣ c → ∀ m : ℤ, (p : ℤ) = a + m * c →
        ∀ τ : ℂ, 0 < τ.im →
          wSeries (binL hA hD) Psq ((a * τ + b) / (c * τ + d)) =
            chiC (ZMod p) (-((167 : ℤ) : ZMod p)) * ((c : ℂ) * τ + d) ^ 3 * wSeries (binL hA hD) Psq τ := by
  obtain ⟨hA, hD, -⟩ := forms167_spec.2 f hf
  refine ⟨hA, by rw [hD]; norm_num, ?_⟩
  intro a b d c _ hdet hc p _ hp2 hpc m hpa τ hτ
  have h := binary_weight_three hA (by rw [hD]; norm_num) a b d c hdet (by rw [hD]; exact hc) p hp2 hpc m hpa τ hτ
  have e : ((4 * f.1 * f.2.2 - f.2.1 ^ 2 : ℤ) : ZMod p) = ((167 : ℤ) : ZMod p) := by rw [hD]
  rw [h, e]

end RH.LevelTheta
