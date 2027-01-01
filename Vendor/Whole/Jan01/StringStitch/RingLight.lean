import Vendor.Whole.Dec30.FreeString.Light
import Vendor.Whole.Dec31.BetterGauge.Smooth

/-!
# On the circle of tables only light is left, at a rate; and a twist of any root leaves nothing

Tom, 2027-01-01: "stitch FreeString, BetterGauge and ExactRipple next".

**What the tree had**, used by name. The circle of tables as a network, stay with chance `½`, step to each neighbour with chance `¼` (`RH.GravityLaw.FreeString.ring`, 30 December); the wave that the step never changes is light, the same at every table (`light_on_tables`). The lazy step `lz u v = ¼(2 + u + v)` of an isometry and
its inverse, whose `n`-th power smooths like `2/√(n + 1)` in the largest value (`RH.BetterGauge.dif_lz`, 31 December), and dies if going round once gives `−1` (`lz_small`). They are one step, and neither file used the other.

* **`ring_is_lazy`**: the step of the circle of tables is the lazy step of the shift by one table.
* `neighbours`, `any_two`: after `n` steps two neighbours differ by at most `2‖c‖/√(n + 1)`, and any two of the `N` tables by at most `2N‖c‖/√(n + 1)`.
* **`light_is_left`**: what is left at every table is the mean of the start, light, and the rest is at most `2N‖c‖/√(n + 1)`.
* **`twist_kills`**: if going round once multiplies by any complex number `ω ≠ 1`, nothing is left: `‖lz u v ^ n‖ ≤ 2l/(‖1 − ω‖ √(n + 1))`. `lz_small` is `ω = −1`, the twist of `SU(2)`; here `ω` may be any root of unity, so the twists of every `SU(N)`.

**What it teaches.** `light_on_tables` says which wave survives. This says that it is all that survives, how fast the rest goes, and that it is there only if going round once changes nothing.

**Triviality check.** `light_is_left` is mixing of a walk on a circle. The rate `N/√n` is not the best for long times, where the decay is exponential; it holds in the largest value with no sum over waves.

**What it is not.** A statement on the twisted box of `SU(N)`: for that one needs the steps there, which `BetterGauge/Colour.lean` has for `SU(2)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.StringStitch

open Filter Topology RH.BetterGauge RH.GravityLaw.FreeString

attribute [-instance] Classical.decEq Classical.propDecidable

variable {N : ℕ} [NeZero N]

/-- Read a field through a relabelling of the tables. -/
def relabel (σ : Equiv.Perm (Fin N)) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := (LinearMap.funLeft ℝ ℝ σ).toContinuousLinearMap

theorem relabel_apply (σ : Equiv.Perm (Fin N)) (c : Fin N → ℝ) (i : Fin N) : relabel σ c i = c (σ i) := rfl

theorem relabel_norm (σ : Equiv.Perm (Fin N)) : ‖relabel σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg c)]
    exact fun i => norm_le_pi_norm c (σ i)

/-- One table on, and one table back. -/
def on (N : ℕ) [NeZero N] : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := relabel (finRotate N)
def back (N : ℕ) [NeZero N] : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := relabel (finRotate N).symm

theorem back_on : back N * on N = 1 := ContinuousLinearMap.ext fun c => funext fun i => by
  show c (finRotate N ((finRotate N).symm i)) = c i
  rw [Equiv.apply_symm_apply]

theorem on_back : on N * back N = 1 := ContinuousLinearMap.ext fun c => funext fun i => by
  show c ((finRotate N).symm (finRotate N i)) = c i
  rw [Equiv.symm_apply_apply]

/-- **The step of the circle of tables is the lazy step of the shift.** -/
theorem ring_is_lazy (c : Fin N → ℝ) (i : Fin N) : ∑ j, (ring N).P i j * c j = lz (on N) (back N) c i := by
  have h : ∑ j : Fin N, (if i = finRotate N j then (1 : ℝ) else 0) * c j = c ((finRotate N).symm i) := by
    rw [Finset.sum_eq_single ((finRotate N).symm i)]
    · simp
    · intro j _ hj; rw [if_neg, zero_mul]; intro h; exact hj (by rw [h, Equiv.symm_apply_apply])
    · exact fun h => absurd (Finset.mem_univ _) h
  have r : lz (on N) (back N) c i = (1 / 4) * (2 * c i + c (finRotate N i) + c ((finRotate N).symm i)) := by
    rw [lz_eq back_on, show (2 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) = 1 + 1 from one_add_one_eq_two.symm]
    show (1 / 4 : ℝ) * (c i + c i + c (finRotate N i) + c ((finRotate N).symm i)) = _
    ring
  rw [r]
  show ∑ j, ((1 / 2) * (if i = j then (1 : ℝ) else 0) + (1 / 4) * (if j = finRotate N i then 1 else 0) + (1 / 4) * (if i = finRotate N j then 1 else 0)) * c j = _
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h]
  simp; ring

/-- The field after `n` steps. -/
def after (n : ℕ) (c : Fin N → ℝ) : Fin N → ℝ := (lz (on N) (back N) ^ n) c

theorem after_succ (n : ℕ) (c : Fin N → ℝ) : after (n + 1) c = fun i => ∑ j, (ring N).P i j * after n c j := by
  funext i
  rw [ring_is_lazy, after, pow_succ']; rfl

/-- **Two neighbours after `n` steps.** -/
theorem neighbours (n : ℕ) (c : Fin N → ℝ) (i : Fin N) : |after n c i - after n c (finRotate N i)| ≤ 2 / √(n + 1) * ‖c‖ := by
  have h := ((1 - on N) * lz (on N) (back N) ^ n).le_of_opNorm_le (dif_lz (relabel_norm _) (relabel_norm _) back_on on_back n) c
  exact (norm_le_pi_norm (((1 - on N) * lz (on N) (back N) ^ n) c) i).trans h

theorem along (n : ℕ) (c : Fin N → ℝ) (i : Fin N) (k : ℕ) : |after n c i - after n c ((finRotate N ^ k) i)| ≤ k * (2 / √(n + 1) * ‖c‖) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := neighbours n c ((finRotate N ^ k) i)
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine (abs_sub_le _ (after n c ((finRotate N ^ k) i)) _).trans ((add_le_add ih h).trans (le_of_eq ?_))
    push_cast; ring

open scoped Fin.CommRing in
theorem reach (i j : Fin N) : ∃ k < N, (finRotate N ^ k) i = j := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  have h : ∀ k : ℕ, (finRotate (M + 1) ^ k) i = i + (k : Fin (M + 1)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]
  exact ⟨(j - i).val, (j - i).isLt, by rw [h, Fin.cast_val_eq_self, add_sub_cancel]⟩

/-- **Any two tables after `n` steps.** -/
theorem any_two (n : ℕ) (c : Fin N → ℝ) (i j : Fin N) : |after n c i - after n c j| ≤ 2 * N / √(n + 1) * ‖c‖ := by
  obtain ⟨k, hk, rfl⟩ := reach i j
  refine (along n c i k).trans ?_
  have h : (k : ℝ) ≤ N := by exact_mod_cast hk.le
  calc (k : ℝ) * (2 / √(n + 1) * ‖c‖) ≤ N * (2 / √(n + 1) * ‖c‖) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem sum_after (n : ℕ) (c : Fin N → ℝ) : ∑ i, after n c i = ∑ i, c i := by
  induction n with
  | zero => simp [after]
  | succ n ih =>
    rw [after_succ, Finset.sum_comm, ← ih]
    refine Finset.sum_congr rfl fun j _ => ?_
    have b : ∀ i, (ring N).P i j = (ring N).P j i := fun i => by
      have := (ring N).balance i j
      simpa [ring] using this
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun i _ => b i, (ring N).ward, one_mul]

/-- **Only light is left**: at every table the field tends to the mean of the start, and differs from it after `n` steps by at most `2N‖c‖/√(n + 1)`. -/
theorem light_is_left (c : Fin N → ℝ) (i : Fin N) :
    (∀ n : ℕ, |after n c i - (N : ℝ)⁻¹ * ∑ j, c j| ≤ 2 * N / √(n + 1) * ‖c‖) ∧ Tendsto (fun n => after n c i) atTop (𝓝 ((N : ℝ)⁻¹ * ∑ j, c j)) := by
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  have key : ∀ n : ℕ, |after n c i - (N : ℝ)⁻¹ * ∑ j, c j| ≤ 2 * N / √(n + 1) * ‖c‖ := fun n => by
    have e : after n c i - (N : ℝ)⁻¹ * ∑ j, c j = (N : ℝ)⁻¹ * ∑ j, (after n c i - after n c j) := by
      rw [Finset.sum_sub_distrib, sum_after, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hp : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => any_two n c i j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨key, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) key ?_
  have h1 : Tendsto (fun n : ℕ => √((n : ℝ) + 1)) atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa using (h1.const_div_atTop (2 * (N : ℝ))).mul_const ‖c‖

/-! ## A twist -/

/-- **A twist of any root leaves nothing**: if going round once multiplies by `ω ≠ 1`, the lazy step dies. -/
theorem twist_kills {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] {u v : A} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : v * u = 1) (h' : u * v = 1)
    {l : ℕ} {ω : ℂ} (hω : ω ≠ 1) (hl : u ^ l = ω • (1 : A)) (n : ℕ) : ‖lz u v ^ n‖ ≤ 2 * l / (‖1 - ω‖ * √(n + 1)) := by
  have h1 : ∀ j : ℕ, ‖(1 - u ^ j) * lz u v ^ n‖ ≤ j * (2 / √(n + 1)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (1 - u ^ (j + 1)) * lz u v ^ n = (1 - u ^ j) * lz u v ^ n + u ^ j * ((1 - u) * lz u v ^ n) := by rw [pow_succ]; noncomm_ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add ih ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one' hu j)))).trans ?_)
      push_cast; linarith [dif_lz hu hv h h' n]
  have h2 := h1 l
  have e : (1 - u ^ l) * lz u v ^ n = (1 - ω) • lz u v ^ n := by rw [hl, sub_mul, one_mul, smul_mul_assoc, one_mul, sub_smul, one_smul]
  have hp : 0 < ‖1 - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 hω.symm)
  have hs : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [e, norm_smul] at h2
  rw [le_div_iff₀ (mul_pos hp hs)]
  have h3 := mul_le_mul_of_nonneg_right h2 hs.le
  have e2 : (l : ℝ) * (2 / √((n : ℝ) + 1)) * √((n : ℝ) + 1) = 2 * l := by field_simp
  rw [e2] at h3
  calc ‖lz u v ^ n‖ * (‖1 - ω‖ * √((n : ℝ) + 1)) = ‖1 - ω‖ * ‖lz u v ^ n‖ * √((n : ℝ) + 1) := by ring
    _ ≤ _ := h3

end RH.StringStitch
