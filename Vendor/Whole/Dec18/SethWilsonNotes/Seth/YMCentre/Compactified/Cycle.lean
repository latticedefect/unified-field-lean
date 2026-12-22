import Mathlib

/-!
# Antiperiodic vs. Periodic Cycle Spectrum (`YMCentre/Compactified/Cycle.lean`)

**Status:** `[UNREFEREED — solo-driver mode]`
(`T5-F1-LEAN` Part A, `coordination/notes/LATTICE_POLYAKOV_T4.md` §4.A, `< 250` lines).

1. `antiperiodicCycleEnergy_one`: at `ℓ = 1` (`Prop F`, London-limit 3D Georgi–Glashow),
   antiperiodic energy equals `4 (x 0)²` (exact ultralocal $W$-mass $m_W^2 = 4$).
2. `periodic_zero_mode` vs. `antiperiodicCycleEnergy_const`: a constant mode has zero periodic
   energy (`K1` Cartan / $U(1)$ holonomy mode) vs. `4 c²` antiperiodic energy.
3. `antiperiodic_sup_bound` & `antiperiodic_poincare`: `(4 / ℓ) (x k)² ≤ E` and
   `(4 / ℓ²) ∑ j, (x j)² ≤ E` for all `1 ≤ ℓ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

/-- Antiperiodic discrete cycle Dirichlet energy on `ℤ_ℓ` (`x_ℓ = -x_0`). -/
def antiperiodicCycleEnergy (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin ℓ → ℝ) : ℝ :=
  (∑ j : Fin ℓ, if h : (j : ℕ) + 1 < ℓ then (x ⟨(j : ℕ) + 1, h⟩ - x j) ^ 2 else 0) +
    (x ⟨0, by omega⟩ + x ⟨ℓ - 1, by omega⟩) ^ 2

/-- Periodic discrete cycle Dirichlet energy on `ℤ_ℓ` (`x_ℓ = +x_0`, Cartan / `U(1)` sector). -/
def periodicCycleEnergy (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin ℓ → ℝ) : ℝ :=
  (∑ j : Fin ℓ, if h : (j : ℕ) + 1 < ℓ then (x ⟨(j : ℕ) + 1, h⟩ - x j) ^ 2 else 0) +
    (x ⟨0, by omega⟩ - x ⟨ℓ - 1, by omega⟩) ^ 2

/-- At `ℓ = 1` (`Prop F`, London-limit 3D Georgi–Glashow), antiperiodic energy is `4 (x 0)²`. -/
theorem antiperiodicCycleEnergy_one (x : Fin 1 → ℝ) :
    antiperiodicCycleEnergy 1 (le_refl 1) x = 4 * (x 0) ^ 2 := by
  unfold antiperiodicCycleEnergy
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, lt_irrefl, ↓reduceDIte]
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  rw [h0]; ring

/-- `K1` contrast (Abelian / Cartan side): constant modes have zero periodic cycle energy. -/
theorem periodic_zero_mode (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (c : ℝ) :
    periodicCycleEnergy ℓ hℓ (fun _ => c) = 0 := by
  unfold periodicCycleEnergy; simp

/-- `K1` contrast (non-Abelian `W_±` side): a constant mode costs `4 c²` under antiperiodic BC. -/
theorem antiperiodicCycleEnergy_const (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (c : ℝ) :
    antiperiodicCycleEnergy ℓ hℓ (fun _ => c) = 4 * c ^ 2 := by
  unfold antiperiodicCycleEnergy
  have hsum : (∑ j : Fin ℓ,
      if h : (j : ℕ) + 1 < ℓ then ((fun _ : Fin ℓ => c) ⟨(j : ℕ) + 1, h⟩ - c) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_; split_ifs <;> ring
  rw [hsum, zero_add]; ring

private lemma antiperiodicCycleEnergy_eq_range (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin ℓ → ℝ) :
    let y : ℕ → ℝ := fun n => if h : n < ℓ then x ⟨n, h⟩ else -x ⟨0, by omega⟩
    antiperiodicCycleEnergy ℓ hℓ x = ∑ j ∈ Finset.range ℓ, (y (j + 1) - y j) ^ 2 := by
  intro y
  unfold antiperiodicCycleEnergy
  let fNat : ℕ → ℝ := fun n =>
    if hn : n < ℓ then (if h : n + 1 < ℓ then (x ⟨n + 1, h⟩ - x ⟨n, hn⟩) ^ 2 else 0) else 0
  have hfin : (∑ j : Fin ℓ, if h : (j : ℕ) + 1 < ℓ then (x ⟨(j : ℕ) + 1, h⟩ - x j) ^ 2 else 0) =
      ∑ n ∈ Finset.range ℓ, fNat n := by
    rw [← Fin.sum_univ_eq_sum_range fNat ℓ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [fNat, j.isLt, ↓reduceDIte, Fin.eta]
  rw [hfin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hlast_f : fNat m = 0 := by simp only [fNat, Nat.lt_succ_self, ↓reduceDIte, lt_irrefl]
  have hlast_y : (y (m + 1) - y m) ^ 2 = (x ⟨0, by omega⟩ + x ⟨m + 1 - 1, by omega⟩) ^ 2 := by
    have hy1 : y (m + 1) = -x ⟨0, by omega⟩ := dif_neg (lt_irrefl (m + 1))
    have hy0 : y m = x ⟨m, Nat.lt_succ_self m⟩ := dif_pos (Nat.lt_succ_self m)
    rw [hy1, hy0]
    have hm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ := rfl
    rw [hm]; ring
  have hinit : ∑ n ∈ Finset.range m, fNat n = ∑ j ∈ Finset.range m, (y (j + 1) - y j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_m : j < m := Finset.mem_range.mp hj
    have hj_l : j < m + 1 := by omega
    have hj1_l : j + 1 < m + 1 := by omega
    simp only [fNat, y, hj_l, hj1_l, ↓reduceDIte]
  rw [hlast_f, add_zero, hinit, hlast_y]

/-- Pointwise discrete Sobolev bound on the antiperiodic `ℤ_ℓ` cycle (`4 / ℓ` scaling). -/
theorem antiperiodic_sup_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin ℓ → ℝ) (k : Fin ℓ) :
    (4 / (ℓ : ℝ)) * (x k) ^ 2 ≤ antiperiodicCycleEnergy ℓ hℓ x := by
  let y : ℕ → ℝ := fun n => if h : n < ℓ then x ⟨n, h⟩ else -x ⟨0, by omega⟩
  rw [antiperiodicCycleEnergy_eq_range ℓ hℓ x]
  change (4 / (ℓ : ℝ)) * (x k) ^ 2 ≤ ∑ j ∈ Finset.range ℓ, (y (j + 1) - y j) ^ 2
  let m : ℕ := (k : ℕ)
  let σ : ℕ → ℝ := fun j => if j < m then 1 else -1
  let d : ℕ → ℝ := fun j => y (j + 1) - y j
  have htel : ∑ j ∈ Finset.range ℓ, σ j * d j = 2 * x k := by
    have hmr : m + (ℓ - m) = ℓ := Nat.add_sub_of_le (Nat.le_of_lt k.isLt)
    rw [← hmr, Finset.sum_range_add]
    have h1 : ∑ j ∈ Finset.range m, σ j * d j = y m - y 0 := by
      have hcongr : ∑ j ∈ Finset.range m, σ j * d j = ∑ j ∈ Finset.range m, (y (j + 1) - y j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [σ, d, Finset.mem_range.mp hj, ↓reduceIte, one_mul]
      rw [hcongr, Finset.sum_range_sub]
    have h2 : ∑ j ∈ Finset.range (ℓ - m), σ (m + j) * d (m + j) = -(y (m + (ℓ - m)) - y m) := by
      have hcongr : ∑ j ∈ Finset.range (ℓ - m), σ (m + j) * d (m + j) =
          ∑ j ∈ Finset.range (ℓ - m), -(y (m + (j + 1)) - y (m + j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnm : ¬ (m + j < m) := by omega
        simp only [σ, d, hnm, ↓reduceIte, neg_one_mul, Nat.add_assoc]
      rw [hcongr, Finset.sum_neg_distrib, Finset.sum_range_sub (fun j => y (m + j)) (ℓ - m)]
      simp
    rw [h1, h2, hmr]
    have hym : y m = x k := by simp only [y, m, k.isLt, ↓reduceDIte, Fin.eta]
    have hy0 : y 0 = x ⟨0, by omega⟩ := dif_pos (by omega)
    have hyl : y ℓ = -x ⟨0, by omega⟩ := dif_neg (lt_irrefl ℓ)
    rw [hym, hy0, hyl]; ring
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  let c : ℝ := 2 * x k / (ℓ : ℝ)
  have hsq_nonneg : 0 ≤ ∑ j ∈ Finset.range ℓ, (σ j * d j - c) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_expand : ∑ j ∈ Finset.range ℓ, (σ j * d j - c) ^ 2 =
      (∑ j ∈ Finset.range ℓ, d j ^ 2) - 2 * c * (∑ j ∈ Finset.range ℓ, σ j * d j) +
        (ℓ : ℝ) * c ^ 2 := by
    have hpt : ∀ j ∈ Finset.range ℓ, (σ j * d j - c) ^ 2 =
        d j ^ 2 - 2 * c * (σ j * d j) + c ^ 2 := by
      intro j _
      have hσ2 : σ j ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
      calc
        (σ j * d j - c) ^ 2 = σ j ^ 2 * d j ^ 2 - 2 * c * (σ j * d j) + c ^ 2 := by ring
        _ = d j ^ 2 - 2 * c * (σ j * d j) + c ^ 2 := by rw [hσ2, one_mul]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsq_expand, htel] at hsq_nonneg
  have hcomb : 2 * c * (2 * x k) - (ℓ : ℝ) * c ^ 2 = (4 / (ℓ : ℝ)) * (x k) ^ 2 := by
    dsimp only [c]; field_simp [hℓ_pos.ne']; ring
  linarith

/-- Discrete Poincaré inequality on the antiperiodic `ℤ_ℓ` cycle (`T4` §4.A, gap `≥ 4 / ℓ²`). -/
theorem antiperiodic_poincare (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : Fin ℓ → ℝ) :
    (4 / (ℓ : ℝ) ^ 2) * ∑ j : Fin ℓ, (x j) ^ 2 ≤
      (∑ j : Fin ℓ, if h : (j : ℕ) + 1 < ℓ then (x ⟨(j : ℕ) + 1, h⟩ - x j) ^ 2 else 0) +
        (x ⟨0, by omega⟩ + x ⟨ℓ - 1, by omega⟩) ^ 2 := by
  change (4 / (ℓ : ℝ) ^ 2) * ∑ j : Fin ℓ, (x j) ^ 2 ≤ antiperiodicCycleEnergy ℓ hℓ x
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hsum : ∑ k : Fin ℓ, (4 / (ℓ : ℝ)) * (x k) ^ 2 ≤
      ∑ _k : Fin ℓ, antiperiodicCycleEnergy ℓ hℓ x :=
    Finset.sum_le_sum fun k _ => antiperiodic_sup_bound ℓ hℓ x k
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hℓ_pos)]
  have hmul := mul_le_mul_of_nonneg_left hsum hℓ_pos.le
  have hleft : (ℓ : ℝ) * (4 / (ℓ : ℝ) * ∑ j : Fin ℓ, x j ^ 2) = 4 * ∑ j : Fin ℓ, x j ^ 2 := by
    field_simp [hℓ_pos.ne']
  have hright : (ℓ : ℝ) * ((ℓ : ℝ) * antiperiodicCycleEnergy ℓ hℓ x) =
      antiperiodicCycleEnergy ℓ hℓ x * (ℓ : ℝ) ^ 2 := by ring
  linarith

end YMCentre.Compactified
