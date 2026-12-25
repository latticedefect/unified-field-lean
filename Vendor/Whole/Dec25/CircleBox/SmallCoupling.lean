import Vendor.Whole.Dec25.CircleBox.CircleTrace

/-!
# The gap of the circle of tables at small coupling

`e₀ = e0 T` and `e₀ + Δ`, `Δ = firstGap T > 0`, are the two lowest eigenvalues of one table.

* `gap_ge`: `Δ - (ε/π²) N e₀ ≤ λ_1 - λ_0` for `N` tables at every coupling `ε ≥ 0`. **No hypothesis.** `gap_half`: so the gap is at least
  `Δ/2` while `ε N ≤ π² Δ/(2 e₀)`: a window that closes like `1/N`.
* `box_small`: **no hypothesis.** With the explicit `tStar T` and `epsStar T > 0`, the box of two tables at inverse temperature
  `tStar T` has defect at most `1/21` for every `0 ≤ ε ≤ epsStar T`.
* `circle_gap_small`: under `SpaceSpectral T ε` the gap is at least `gammaStar T > 0` at **every** number of tables, for every
  `0 ≤ ε ≤ epsStar T`: a window that does not close.

The analogue of `RH.OneBox.smallBox_strong` and `RH.TransferOperator.uniformGap_small`. Used by name: `lamN_zero`, `lamN_bounds`,
`lamN_gap`; `circle_gap_of_box`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints Filter Set

open scoped Topology Real

variable {κ : Type*} (T : WaveSystem κ)

/-! ## 1. One table -/

/-- The lowest eigenvalue of one table. -/
def e0 : ℝ := lamN T 1 0 0

/-- The gap of one table. -/
def firstGap : ℝ := lamN T 1 1 0 - lamN T 1 0 0

theorem firstGap_pos : 0 < firstGap T := sub_pos.2 (lamN_gap (N := 1) T le_rfl)

theorem e0_pos : 0 < e0 T := lt_of_lt_of_le (by positivity) (lamN_lower_bound T 1 le_rfl 0)

theorem exists_first : ∃ k₀, T.ev k₀ = e0 T ∧ ∀ k, k ≠ k₀ → e0 T + firstGap T ≤ T.ev k := by
  obtain ⟨g, hg⟩ := lamN_zero T 1
  have h : ∀ n, lamN T 1 n 0 = T.ev (g n 0) := fun n => by rw [hg, evN_one]
  refine ⟨g 0 0, (h 0).symm, fun k hk => ?_⟩
  have hn : g.symm (fun _ => k) ≠ 0 := fun h0 => hk (congrFun ((Equiv.symm_apply_eq g).1 h0) 0)
  have h1 := lamN_mono T 1 le_rfl (Nat.one_le_iff_ne_zero.2 hn)
  have h2 := h (g.symm fun _ => k)
  rw [Equiv.apply_symm_apply] at h2
  unfold e0 firstGap
  beta_reduce at h1
  linarith

/-- The two lowest levels of the uncoupled circle. -/
theorem zero_levels (N : ℕ) [NeZero N] : lamN T N 0 0 = N * e0 T ∧ N * e0 T + firstGap T ≤ lamN T N 1 0 := by
  obtain ⟨k₀, h0, h1⟩ := exists_first T
  have hΔ := firstGap_pos T
  have hge : ∀ k, e0 T ≤ T.ev k := fun k => by
    by_cases hk : k = k₀
    · rw [hk, h0]
    · linarith [h1 k hk]
  have hc : T.evN (fun _ : Fin N => k₀) = N * e0 T := by simp [WaveSystem.evN, h0]
  have hne : ∀ J : Fin N → κ, J ≠ (fun _ => k₀) → N * e0 T + firstGap T ≤ T.evN J := fun J hJ => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hJ
    have h2 : ∑ j : Fin N, (e0 T + if j = i then firstGap T else 0) ≤ ∑ j, T.ev (J j) := Finset.sum_le_sum fun j _ => by
      split_ifs with hj
      · rw [hj]; exact h1 _ hi
      · rw [add_zero]; exact hge _
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h2
    exact h2
  obtain ⟨g, hg⟩ := lamN_zero T N
  have a1 : lamN T N 0 0 ≤ N * e0 T := by
    have h2 := lamN_mono T N le_rfl (Nat.zero_le (g.symm fun _ => k₀))
    beta_reduce at h2
    rwa [hg (g.symm _), Equiv.apply_symm_apply, hc] at h2
  have a2 : g 0 = fun _ => k₀ := by
    by_contra h
    have := hne _ h
    rw [← hg] at this
    linarith
  refine ⟨by rw [hg, a2, hc], ?_⟩
  rw [hg]
  exact hne _ fun h => one_ne_zero (g.injective (h.trans a2.symm))

/-! ## 2. The gap at any number of points, with no hypothesis -/

/-- **The gap of `N` coupled tables**: at least `Δ - (ε/π²) N e₀`. -/
theorem gap_ge (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) :
    firstGap T - ε / π ^ 2 * (N * e0 T) ≤ lamN T N 1 ε - lamN T N 0 ε := by
  obtain ⟨h0, h1⟩ := zero_levels T N
  have h2 := (lamN_bounds T N le_rfl hε 1).1
  have h3 := (lamN_bounds T N le_rfl hε 0).2
  rw [sub_zero, one_div_mul_eq_div, h0] at h3
  linarith

/-- The coupling times the number of points below which `gap_ge` leaves half the gap of a table. -/
def cStar : ℝ := π ^ 2 * firstGap T / (2 * e0 T)

theorem cStar_pos : 0 < cStar T := by
  have := firstGap_pos T
  have := e0_pos T
  unfold cStar; positivity

/-- **While `ε N ≤ cStar T` the gap is at least half the gap of one table.** -/
theorem gap_half (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (h : ε * N ≤ cStar T) :
    firstGap T / 2 ≤ lamN T N 1 ε - lamN T N 0 ε := by
  have he := e0_pos T
  refine le_trans ?_ (gap_ge T N hε)
  have h1 : ε / π ^ 2 * (N * e0 T) = ε * N * (e0 T / π ^ 2) := by ring
  have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ e0 T / π ^ 2)
  have h3 : cStar T * (e0 T / π ^ 2) = firstGap T / 2 := by unfold cStar; field_simp
  linarith

/-! ## 3. The box of two tables -/

theorem tableZ_ge {t : ℝ} (ht : 0 < t) : Real.exp (-(t * e0 T)) ≤ tableZ T t := by
  obtain ⟨k₀, h0, -⟩ := exists_first T
  have := le_hasSum (summable_ev T ht).hasSum k₀ fun _ _ => (Real.exp_pos _).le
  rwa [h0] at this

/-- The weight of one table at `t = 1`, over that of its vacuum. -/
def cTable : ℝ := tableZ T 1 * Real.exp (e0 T)

theorem cTable_pos : 0 < cTable T := mul_pos ((Real.exp_pos _).trans_le (tableZ_ge T one_pos)) (Real.exp_pos _)

theorem tableZ_le {t : ℝ} (ht : 1 ≤ t) :
    tableZ T t ≤ Real.exp (-(t * e0 T)) * (1 + cTable T * Real.exp (-((t - 1) * firstGap T))) := by
  classical
  obtain ⟨k₀, h0, h1⟩ := exists_first T
  have hs := (hasSum_ite_eq k₀ (Real.exp (-(t * e0 T)))).add
    ((summable_ev T one_pos).hasSum.mul_left (Real.exp (-((t - 1) * (e0 T + firstGap T)))))
  refine (hasSum_le (fun k => ?_) (summable_ev T (by linarith)).hasSum hs).trans (le_of_eq ?_)
  · by_cases hk : k = k₀
    · rw [if_pos hk, hk, h0]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg hk, zero_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (h1 k hk) (sub_nonneg.2 ht)]
  · have e : Real.exp (-((t - 1) * (e0 T + firstGap T))) =
        Real.exp (-(t * e0 T)) * Real.exp (e0 T) * Real.exp (-((t - 1) * firstGap T)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e, cTable, tableZ]
    ring

/-- The inverse temperature of the box. -/
def tStar : ℝ := 1 + 400 * cTable T / firstGap T

/-- The coupling below which the box is small. -/
def epsStar : ℝ := min (π ^ 2 / (800 * tStar T * e0 T)) (cStar T)

/-- The gap it gives. -/
def gammaStar : ℝ := min (-Real.log (5 * (1 / 21)) / tStar T) (firstGap T / 2)

theorem tStar_ge : 1 ≤ tStar T := by
  have := cTable_pos T
  have := firstGap_pos T
  unfold tStar
  exact le_add_of_nonneg_right (by positivity)

theorem epsStar_pos : 0 < epsStar T := by
  have := tStar_ge T
  have := e0_pos T
  exact lt_min (by positivity) (cStar_pos T)

theorem gammaStar_pos : 0 < gammaStar T := by
  have := tStar_ge T
  exact lt_min (div_pos (neg_pos.2 (Real.log_neg (by norm_num) (by norm_num))) (by linarith)) (half_pos (firstGap_pos T))

/-- **The box of two tables is small at small coupling.** -/
theorem box_small {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ epsStar T) : circleBox T ε (tStar T) 2 ≤ 1 / 21 := by
  have ht := tStar_ge T
  have hC := cTable_pos T
  have hΔ := firstGap_pos T
  have he := e0_pos T
  have ht0 : 0 < tStar T := by linarith
  have hr : cTable T * Real.exp (-((tStar T - 1) * firstGap T)) ≤ 1 / 400 := by
    have e : (tStar T - 1) * firstGap T = 400 * cTable T := by unfold tStar; field_simp; ring
    rw [e, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (400 * cTable T)]
  have hz := tableZ_le T ht
  set t := tStar T with htdef
  set E := Real.exp (-(t * e0 T)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hz1 : tableZ T t ≤ E * (401 / 400) := hz.trans (mul_le_mul_of_nonneg_left (by linarith) hE0.le)
  have hA : circleZ T ε t 2 ^ 4 ≤ E ^ 8 * (401 / 400) ^ 8 := by
    have h1 := circleZ_le T 2 hε ht0
    have h2 := circleZ_pos T 2 hε ht0
    have h3 : 0 ≤ tableZ T t := (Real.exp_pos _).le.trans (tableZ_ge T ht0)
    calc circleZ T ε t 2 ^ 4 ≤ (tableZ T t ^ 2) ^ 4 := pow_le_pow_left₀ h2.le h1 4
      _ = tableZ T t ^ 8 := by ring
      _ ≤ (E * (401 / 400)) ^ 8 := pow_le_pow_left₀ h3 hz1 8
      _ = _ := by ring
  have hV : E ^ 8 * (99 / 100) ≤ circleZ T ε (2 * t) (2 * 2) := by
    refine le_trans ?_ (circleZ_ge T (2 * 2) hε (by linarith : 0 < 2 * t))
    have h1 := tableZ_ge T (t := 2 * t * (1 + ε / π ^ 2)) (by positivity)
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 (2 * 2))
    have h2 : Real.exp (-(2 * t * (1 + ε / π ^ 2) * e0 T)) ^ (2 * 2) = E ^ 8 * Real.exp (-(8 * t * e0 T * ε / π ^ 2)) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : 8 * t * e0 T * ε / π ^ 2 ≤ 1 / 100 := by
      have h4 := h.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h4
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith [Real.add_one_le_exp (-(8 * t * e0 T * ε / π ^ 2))]
  unfold circleBox
  rw [sub_le_comm, le_div_iff₀ (pow_pos (circleZ_pos T 2 hε ht0) 4)]
  refine le_trans (mul_le_mul_of_nonneg_left hA (by norm_num)) (le_trans ?_ hV)
  have : 0 < E ^ 8 := by positivity
  nlinarith

/-- **At small coupling one gap holds at every number of tables**, given the transfer operator along the circle. -/
theorem circle_gap_small {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ epsStar T) (H : SpaceSpectral T ε) (M : ℕ) [NeZero M] :
    gammaStar T ≤ lamN T M 1 ε - lamN T M 0 ε := by
  by_cases hM : 2 ≤ M
  · exact (min_le_left _ _).trans (circle_gap_of_box T hε (by linarith [tStar_ge T]) H le_rfl even_two (by norm_num) (by norm_num)
      (box_small T hε h) M hM)
  · have h1 : M = 1 := by have := NeZero.pos M; omega
    refine (min_le_right _ _).trans (gap_half T M hε ?_)
    rw [h1, Nat.cast_one, mul_one]
    exact h.trans (min_le_right _ _)

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.gap_ge
#print axioms RH.GravityLaw.CircleBox.gap_half
#print axioms RH.GravityLaw.CircleBox.box_small
#print axioms RH.GravityLaw.CircleBox.circle_gap_small
