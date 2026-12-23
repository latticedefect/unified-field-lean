import Vendor.Whole.Dec23.RotorLeeYang.SU2Rotor

/-!
# The 4D Wilson action of `SU(2)` with the links of one direction free

On the torus `(ℤ/L)⁴`, set the links of three directions equal to one and leave the links `V x` of the direction `ρ` free
(`oneDir ρ V`). The Wilson action `StatementsV3.wilsonAction 2 L β` of that configuration is, up to a constant, the pair energy of `SU(2)`
spins on the sites with couplings `≥ 0` between neighbours in the other three directions (`wilson_oneDir`). So, for every `β ≥ 0`, every `L`
and every `ρ`:

* `wilson_dir_leeYang`: in a field `z c_x · ½ Re tr (V x E⁻¹)`, `c ≥ 0`, every zero of the partition function has `Re z = 0`;
* `wilson_dir_decay`: in the uniform field `z · ½ Re tr (V x)`, `Re z > 0`, the truncated correlation of `½ Re tr (V x A⁻¹)` and
  `½ Re tr (V y B⁻¹)` decays exponentially in the distance of `x` and `y` on the torus in the three directions other than `ρ`, with
  constants that do not depend on `L`;
* `wilson_dir_layers`: links with different `ρ`-coordinates are uncorrelated.

Why it is here: every plaquette of the 4D action is in the statement, spatial ones included, for the configurations in which each
plaquette has at most two free links. A plaquette in two free directions has four, and is not of this form.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MeasureTheory StatementsV3
open YMCentre.Compactified (halfReTr)

/-! ## The action -/

section Action

variable {L : ℕ}

/-- The configuration with the links `V` in the direction `ρ` and all other links equal to one. -/
def oneDir (ρ : Fin 4) (V : LatticeSite L → SUN 2) : LatticeConfig 2 L := fun x μ => if μ = ρ then V x else 1

theorem halfReTr_comm (A B : SUN 2) : halfReTr (A * B⁻¹) = halfReTr (B * A⁻¹) := by
  obtain ⟨a, rfl⟩ := toSU_surjective A
  obtain ⟨b, rfl⟩ := toSU_surjective B
  rw [halfReTr_toSU, halfReTr_toSU, dotR_comm]

theorem halfReTr_self (A : SUN 2) : halfReTr (A * A⁻¹) = 1 := by simp [halfReTr]

/-- The action density at a site: one term for each direction other than `ρ`. -/
theorem density_oneDir (ρ : Fin 4) (V : LatticeSite L → SUN 2) (x : LatticeSite L) :
    localWilsonDensity 2 L (oneDir ρ V) x = ∑ ν, if ν = ρ then 0 else 1 - halfReTr (V x * (V (latticeShift x ν))⁻¹) := by
  have h : ∀ g : SUN 2, 1 - (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / ((2 : ℕ) : ℝ) = 1 - halfReTr g := fun g => by simp [halfReTr]
  have h1 : halfReTr (1 : SUN 2) = 1 := by simpa using halfReTr_self 1
  simp only [localWilsonDensity, h, Finset.sum_filter, Fin.sum_univ_four, plaquetteHolonomy, oneDir]
  fin_cases ρ <;> simp [h1, halfReTr_comm (V (latticeShift x _)) (V x)] <;> ring

variable [NeZero L]

/-- The coupling: `β` for each step from one site to the other in a direction other than `ρ`. -/
noncomputable def dirJ (ρ : Fin 4) (β : ℝ) (a b : LatticeSite L) : ℝ :=
  ∑ ν, if ν = ρ then 0 else β * ((if b = latticeShift a ν then 1 else 0) + if a = latticeShift b ν then 1 else 0)

theorem dirJ_symm (ρ : Fin 4) (β : ℝ) (a b : LatticeSite L) : dirJ ρ β a b = dirJ ρ β b a :=
  Finset.sum_congr rfl fun ν _ => by rw [add_comm]

theorem dirJ_nonneg (ρ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) (a b : LatticeSite L) : 0 ≤ dirJ ρ β a b := by
  refine Finset.sum_nonneg fun ν _ => ?_
  split_ifs <;> simp [hβ]

theorem latticeShift_eq_iff (a b : LatticeSite L) (ν : Fin 4) : a = latticeShift b ν ↔ b = a - Pi.single ν 1 := by
  unfold latticeShift; constructor <;> rintro rfl <;> simp

/-- Six neighbours, whatever the side of the torus. -/
theorem dirJ_row (ρ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) (a : LatticeSite L) : ∑ b ∈ Finset.univ.erase a, dirJ ρ β a b ≤ 6 * β := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun b _ _ => dirJ_nonneg ρ hβ a b).trans ?_
  have h : ∑ b, dirJ ρ β a b = ∑ ν : Fin 4, if ν = ρ then 0 else β * 2 := by
    unfold dirJ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hν : ν = ρ
    · simp [hν]
    · simp only [if_neg hν, latticeShift_eq_iff a, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num
  rw [h]
  fin_cases ρ <;> simp [Fin.sum_univ_four] <;> linarith

/-- **The 4D Wilson action with one direction of links free is a ferromagnet of `SU(2)` spins**, up to a constant. -/
theorem wilson_oneDir (ρ : Fin 4) (β : ℝ) :
    ∃ C : ℝ, ∀ V : LatticeSite L → SUN 2, -wilsonAction 2 L β (oneDir ρ V) = su2Pair (dirJ ρ β) V + C := by
  refine ⟨∑ a : LatticeSite L, dirJ ρ β a a / 2 - β * ∑ _x : LatticeSite L, ∑ ν : Fin 4, if ν = ρ then 0 else 1, fun V => ?_⟩
  let H : LatticeSite L → LatticeSite L → ℝ := fun a b => halfReTr (V a * (V b)⁻¹)
  have hH : ∀ a b, H a b = H b a := fun a b => halfReTr_comm _ _
  -- the pairs with the diagonal
  have h1 : su2Pair (dirJ ρ β) V + ∑ a : LatticeSite L, dirJ ρ β a a / 2 = ∑ a, ∑ b, dirJ ρ β a b / 2 * H a b := by
    rw [su2Pair, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ (fun b => dirJ ρ β a b / 2 * H a b) (Finset.mem_univ a)]
    have e : ∑ b ∈ Finset.univ.erase a, (if a = b then 0 else dirJ ρ β a b / 2 * halfReTr (V a * (V b)⁻¹))
        = ∑ b ∈ Finset.univ.erase a, dirJ ρ β a b / 2 * H a b :=
      Finset.sum_congr rfl fun b hb => if_neg (Finset.ne_of_mem_erase hb).symm
    rw [e, if_pos rfl, show H a a = 1 from halfReTr_self _]
    ring
  -- one term for each step
  have h2 : ∑ a, ∑ b, dirJ ρ β a b / 2 * H a b = ∑ a, ∑ ν : Fin 4, if ν = ρ then 0 else β * H a (latticeShift a ν) := by
    have e1 : ∀ a b, dirJ ρ β a b / 2 * H a b = ∑ ν : Fin 4, ((if b = latticeShift a ν then (if ν = ρ then 0 else β / 2 * H a b) else 0)
        + if a = latticeShift b ν then (if ν = ρ then 0 else β / 2 * H a b) else 0) := fun a b => by
      rw [dirJ, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      split_ifs <;> ring
    simp only [e1, Finset.sum_add_distrib]
    have e2 : ∑ a, ∑ b, ∑ ν : Fin 4, (if b = latticeShift a ν then (if ν = ρ then 0 else β / 2 * H a b) else 0)
        = ∑ a, ∑ ν : Fin 4, if ν = ρ then 0 else β / 2 * H a (latticeShift a ν) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ => by rw [Finset.sum_ite_eq' Finset.univ (latticeShift a ν), if_pos (Finset.mem_univ _)]
    have e3 : ∑ a, ∑ b, ∑ ν : Fin 4, (if a = latticeShift b ν then (if ν = ρ then 0 else β / 2 * H a b) else 0)
        = ∑ a, ∑ ν : Fin 4, if ν = ρ then 0 else β / 2 * H a (latticeShift a ν) := by
      rw [Finset.sum_comm, ← e2]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ν _ => by rw [hH a b]
    rw [e2, e3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => by split_ifs <;> ring
  have h3 : wilsonAction 2 L β (oneDir ρ V)
      = β * (∑ _x : LatticeSite L, ∑ ν : Fin 4, if ν = ρ then 0 else 1) - ∑ a, ∑ ν : Fin 4, if ν = ρ then 0 else β * H a (latticeShift a ν) := by
    rw [wilsonAction, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [density_oneDir, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hν : ν = ρ
    · simp [hν]
    · simp only [if_neg hν, H]; ring
  rw [h3]; linarith [h1, h2]

end Action

/-! ## Lee–Yang -/

/-- **Lee–Yang for the 4D Wilson action of `SU(2)` with one direction of links free**: every zero in a field `c ≥ 0` on those links has
`Re z = 0`, for every `β ≥ 0` and every side of the torus. -/
theorem wilson_dir_leeYang {L : ℕ} [NeZero L] (ρ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) {c : LatticeSite L → ℝ} (hc : ∀ x, 0 ≤ c x) (E : SUN 2) {z : ℂ}
    (h0 : ∫ V : LatticeSite L → SUN 2, Complex.exp (((-wilsonAction 2 L β (oneDir ρ V) : ℝ) : ℂ) + ∑ x, z * c x * halfReTr (V x * E⁻¹))
      ∂su2Haar (LatticeSite L) = 0) : z.re = 0 := by
  obtain ⟨C, hC⟩ := wilson_oneDir (L := L) ρ β
  refine su2_leeYang (dirJ_symm ρ β) (dirJ_nonneg ρ hβ) hc E ?_
  have h1 : ∀ V : LatticeSite L → SUN 2, Complex.exp (((-wilsonAction 2 L β (oneDir ρ V) : ℝ) : ℂ) + ∑ x, z * c x * halfReTr (V x * E⁻¹))
      = Complex.exp (C : ℂ) * Complex.exp (su2Pair (dirJ ρ β) V + ∑ x, z * c x * halfReTr (V x * E⁻¹)) := fun V => by
    rw [hC, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [h1] at h0
  rw [integral_const_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Complex.exp_ne_zero _)

/-! ## Decay -/

/-- The mean of `F` under the Wilson weight with one direction of links free, in the uniform field `z · ½ Re tr (V x)`. -/
noncomputable def dirM {L : ℕ} [NeZero L] (ρ : Fin 4) (β : ℝ) (z : ℂ) (F : (LatticeSite L → SUN 2) → ℂ) : ℂ :=
  (∫ V, F V * Complex.exp (((-wilsonAction 2 L β (oneDir ρ V) : ℝ) : ℂ) + z * ∑ x, (halfReTr (V x) : ℂ)) ∂su2Haar (LatticeSite L))
    / ∫ V, Complex.exp (((-wilsonAction 2 L β (oneDir ρ V) : ℝ) : ℂ) + z * ∑ x, (halfReTr (V x) : ℂ)) ∂su2Haar (LatticeSite L)

/-- The truncated correlation of `½ Re tr (V x A⁻¹)` and `½ Re tr (V y B⁻¹)`. -/
noncomputable def dirCov {L : ℕ} [NeZero L] (ρ : Fin 4) (β : ℝ) (z : ℂ) (x y : LatticeSite L) (A B : SUN 2) : ℂ :=
  dirM ρ β z (fun V => (halfReTr (V x * A⁻¹) : ℂ) * halfReTr (V y * B⁻¹))
    - dirM ρ β z (fun V => (halfReTr (V x * A⁻¹) : ℂ)) * dirM ρ β z fun V => (halfReTr (V y * B⁻¹) : ℂ)

theorem dirM_eq {L : ℕ} [NeZero L] (ρ : Fin 4) (β : ℝ) (z : ℂ) (F : (LatticeSite L → SUN 2) → ℂ) : dirM ρ β z F = su2M (dirJ ρ β) z F := by
  obtain ⟨C, hC⟩ := wilson_oneDir (L := L) ρ β
  have h1 : ∀ V : LatticeSite L → SUN 2, Complex.exp (((-wilsonAction 2 L β (oneDir ρ V) : ℝ) : ℂ) + z * ∑ x, (halfReTr (V x) : ℂ))
      = Complex.exp (C : ℂ) * Complex.exp (su2Pair (dirJ ρ β) V + z * ∑ x, (halfReTr (V x) : ℂ)) := fun V => by
    rw [hC, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : ∀ V : LatticeSite L → SUN 2, F V * (Complex.exp (C : ℂ) * Complex.exp (su2Pair (dirJ ρ β) V + z * ∑ x, (halfReTr (V x) : ℂ)))
      = Complex.exp (C : ℂ) * (F V * Complex.exp (su2Pair (dirJ ρ β) V + z * ∑ x, (halfReTr (V x) : ℂ))) := fun V => by ring
  unfold dirM su2M
  simp only [h1, h2]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

theorem dirCov_eq {L : ℕ} [NeZero L] (ρ : Fin 4) (β : ℝ) (z : ℂ) (x y : LatticeSite L) (A B : SUN 2) :
    dirCov ρ β z x y A B = su2Cov (dirJ ρ β) z x y A B := by simp only [dirCov, su2Cov, dirM_eq]

/-- The distance on the torus in the directions other than `ρ`. -/
def torusDist {L : ℕ} (ρ : Fin 4) (x y : LatticeSite L) : ℕ := ∑ ν, if ν = ρ then 0 else (x ν - y ν).valMinAbs.natAbs

theorem natAbs_one_le {L : ℕ} [NeZero L] : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

theorem natAbs_add_le {L : ℕ} (a b : ZMod L) : (a + b).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + b.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

/-- One step changes the distance by at most one. -/
theorem torusDist_step {L : ℕ} [NeZero L] (ρ ν : Fin 4) (x x' y : LatticeSite L) (h : x' = latticeShift x ν ∨ x = latticeShift x' ν) :
    torusDist ρ x y ≤ torusDist ρ x' y + 1 := by
  have h1 : ∀ μ, (if μ = ρ then 0 else (x μ - y μ).valMinAbs.natAbs)
      ≤ (if μ = ρ then 0 else (x' μ - y μ).valMinAbs.natAbs) + if μ = ν then 1 else 0 := by
    intro μ
    by_cases hμ : μ = ρ
    · simp [hμ]
    simp only [if_neg hμ]
    by_cases hν : μ = ν
    · subst hν
      rw [if_pos rfl]
      rcases h with h | h
      · have : x μ - y μ = (x' μ - y μ) + -1 := by rw [h]; simp [latticeShift]; ring
        rw [this]
        refine (natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
        rw [ZMod.natAbs_valMinAbs_neg]; exact natAbs_one_le
      · have : x μ - y μ = (x' μ - y μ) + 1 := by rw [h]; simp [latticeShift]; ring
        rw [this]
        exact (natAbs_add_le _ _).trans (Nat.add_le_add_left natAbs_one_le _)
    · rw [if_neg hν, add_zero]
      have : x μ = x' μ := by rcases h with h | h <;> rw [h] <;> simp [latticeShift, hν]
      rw [this]
  calc torusDist ρ x y ≤ ∑ μ, ((if μ = ρ then 0 else (x' μ - y μ).valMinAbs.natAbs) + if μ = ν then 1 else 0) := Finset.sum_le_sum fun μ _ => h1 μ
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ν, if_pos (Finset.mem_univ _)]; rfl

/-- A coupled pair is one step apart, in a direction other than `ρ`. -/
theorem dirJ_step {L : ℕ} [NeZero L] {ρ : Fin 4} {β : ℝ} {a b : LatticeSite L} (h : 0 < dirJ ρ β a b) :
    ∃ ν, ν ≠ ρ ∧ (b = latticeShift a ν ∨ a = latticeShift b ν) := by
  by_contra hn
  push_neg at hn
  refine h.ne' (Finset.sum_eq_zero fun ν _ => ?_)
  by_cases hν : ν = ρ
  · simp [hν]
  · simp [hν, (hn ν hν).1, (hn ν hν).2]

theorem adj_step {L : ℕ} [NeZero L] {ρ : Fin 4} {β : ℝ} {a b : LatticeSite L} (h : (SimpleGraph.fromRel fun a b => 0 < dirJ ρ β a b).Adj a b) :
    ∃ ν, ν ≠ ρ ∧ (b = latticeShift a ν ∨ a = latticeShift b ν) := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
  · exact dirJ_step h
  · rw [dirJ_symm] at h; exact dirJ_step h

/-- The distance on the torus is at most the distance along the couplings. -/
theorem torusDist_le_edist {L : ℕ} [NeZero L] (ρ : Fin 4) (β : ℝ) (x y : LatticeSite L) :
    (torusDist ρ x y : ℕ∞) ≤ (SimpleGraph.fromRel fun a b => 0 < dirJ ρ β a b).edist x y := by
  refine le_iInf fun w => ?_
  norm_cast
  induction w with
  | nil => simp [torusDist]
  | cons h p ih =>
    obtain ⟨ν, _, hs⟩ := adj_step h
    rw [SimpleGraph.Walk.length_cons]
    exact (torusDist_step ρ ν _ _ _ hs).trans (Nat.add_le_add_right ih 1)

/-- No path joins links with different `ρ`-coordinates. -/
theorem edist_layers {L : ℕ} [NeZero L] {ρ : Fin 4} (β : ℝ) {x y : LatticeSite L} (hxy : x ρ ≠ y ρ) :
    (SimpleGraph.fromRel fun a b => 0 < dirJ ρ β a b).edist x y = ⊤ := by
  refine SimpleGraph.edist_eq_top_of_not_reachable ?_
  rintro ⟨w⟩
  refine hxy ?_
  clear hxy
  induction w with
  | nil => rfl
  | cons h p ih =>
    obtain ⟨ν, hν, hs⟩ := adj_step h
    refine Eq.trans ?_ ih
    rcases hs with hs | hs <;> rw [hs] <;> simp [latticeShift, hν.symm]

/-- **Exponential decay for the 4D Wilson action of `SU(2)` with one direction of links free**, in a uniform field on those links: one rate
for all tori. -/
theorem wilson_dir_decay (ρ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) {C : Set ℂ} (hC : IsCompact C) (hCpos : C ⊆ {z | 0 < z.re}) :
    ∃ A₀ μ : ℝ, 0 < A₀ ∧ 0 < μ ∧ ∀ (L : ℕ) [NeZero L], ∀ z ∈ C, ∀ (x y : LatticeSite L) (A B : SUN 2),
      ‖dirCov ρ β z x y A B‖ ≤ A₀ * Real.exp (-μ * torusDist ρ x y) := by
  obtain ⟨A₀, μ, hA, hμ, h⟩ := su2_decay (6 * β) hC hCpos
  refine ⟨A₀, μ, hA, hμ, fun L _ z hz x y A B => ?_⟩
  rw [dirCov_eq]
  exact h (LatticeSite L) (dirJ ρ β) (dirJ_symm ρ β) (dirJ_nonneg ρ hβ) (dirJ_row ρ hβ) z hz x y A B _ (torusDist_le_edist ρ β x y)

/-- **The layers are independent**: links with different `ρ`-coordinates have no truncated correlation. -/
theorem wilson_dir_layers {L : ℕ} [NeZero L] (ρ : Fin 4) {β : ℝ} (hβ : 0 ≤ β) {z : ℂ} (hz : 0 < z.re) {x y : LatticeSite L} (hxy : x ρ ≠ y ρ)
    (A B : SUN 2) : dirCov ρ β z x y A B = 0 := by
  obtain ⟨A₀, μ, _, hμ, h⟩ := su2_decay (6 * β) (C := {z}) isCompact_singleton (by simpa using hz)
  have h1 : ∀ d : ℕ, ‖dirCov ρ β z x y A B‖ ≤ A₀ * Real.exp (-μ * d) := fun d => by
    rw [dirCov_eq]
    exact h (LatticeSite L) (dirJ ρ β) (dirJ_symm ρ β) (dirJ_nonneg ρ hβ) (dirJ_row ρ hβ) z rfl x y A B d (by rw [edist_layers β hxy]; exact le_top)
  have h2 : Filter.Tendsto (fun d : ℕ => A₀ * Real.exp (-μ * d)) Filter.atTop (nhds (A₀ * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hμ))).const_mul A₀
  rw [mul_zero] at h2
  exact norm_le_zero_iff.1 (ge_of_tendsto' h2 h1)

end RH.RotorLeeYang
