import Vendor.Whole.Jan01.CompressionJoin.Fold
import Vendor.Whole.Dec30.ShannonGravity.LadderCount
import Vendor.Whole.Dec30.ShannonGravity.LatticeCount

/-!
# Squeezing a hole squeezes what it can hold by the same factor

Tom, 2027-01-01: "yeah the points that compression gravity,, but also information compression shano entroyp".

**In plain words.** A hole of spin `J` at the rapidity `y` has a quarter of its area equal to `2πJ e^y` (`area_ladder`). `holeS M a` is Shannon's entropy when all its counted states (`holeCount`) are equally likely: the length, in nats, of a
code that tells them apart. Take away `s` of the rapidity at the same spin. The area shrinks by `e^{−s}`. So does the length of the code, for every large hole, every spin and every `s` at once. What the smaller hole cannot hold has to
go elsewhere: whatever rule carries the states of the large hole to states of the small one loses at least the difference of the quarter areas, and some rule loses no more than that, to leading order.

* **`squeeze_bounds`**: `e^{−s}/(1 + ε) ≤ holeS M a / holeS M' a' ≤ e^{−s} (1 + ε)` for all large `M`. **`squeeze_nats`**: the compression of the code is that of the area, `s`, up to `ε`.
* **`closed_floor`**: exactly, at every size: no hole of spin `J` has fewer counted states than the closed one, `M = a = √J`. `closed_bounds`: whose entropy is `2πJ` from below.
* **`squeeze_loses`**: every map from the states of the larger hole to those of the smaller loses at least `(1 − e^{−s} − ε) A'/4`, and some map loses at most `(1 − e^{−s} + ε) A'/4`.
* `code_iff`: `N` yes-or-no labels can tell the counted states apart exactly when `holeS ≤ N log 2`.
* `exists_hole`: there is a hole at every spin and rapidity, so none of this is empty.

**Triviality check.** `squeeze_bounds` is `holeCount_ge` and `holeCount_lt` at two holes and `boost_step`; the limit of each alone was there, `golden_ladder_count` along one sequence where `J` changes as well. New is the comparison of two
holes of one spin, uniform in all of `M`, `a`, `s`, and that the entropy lost is the area lost (`squeeze_loses`), which needs the chain rule of `Fold.lean`.

**What it is not.** Not a process: nothing here makes a hole shrink, and no evolution of gravity is claimed to be one of these maps. The two levels behind `holeCount` are put in, as `StateCount.lean` says; that gravity's own states are
these is not proved. The equal weights are a choice, the one with the most entropy. And it is not the compression of the points of space (`Points.lean`): this one multiplies the entropy by `e^{−s}`, that one subtracts a fixed amount.

Used by name: `holeCount_ge`, `holeCount_lt`, `sqrt_up`, `two_pi_sq_le`, `area_eq_levels`, `one_le_count`, `system_engC` (`StateCount.lean`); `boost_step`, `level_boost`, `area_pos`, `angMom_pos`, `rest_rung` (`LadderCount.lean`);
`count_mono` (`LatticeCount.lean`); `compression` (`GoldenRungs.lean`); `ergo_touch` (`KerrComplexTime.lean`), `rap_pos` (`KerrPhase.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CompressionJoin

open RH.ShannonGravity RH.StateCount RH.FabricEntropy RH.KerrComplexTime RH.KerrPhase RH.GoldenRungs

/-- **Shannon's entropy of the hole's counted states**, all equally likely. -/
def holeS (M a : ℝ) : ℝ := shannon (unif (Fin (holeCount M a)))

theorem holeCount_pos {M a : ℝ} (hM : 0 < M) (h0 : 0 ≤ a) (h1 : a ≤ M) : 0 < holeCount M a :=
  Nat.mul_pos (one_le_count (system_engC 1) (by unfold upLevel; positivity)) (one_le_count (system_engC 1) (dnLevel_nonneg hM h0 h1))

theorem holeS_eq {M a : ℝ} (hM : 0 < M) (h0 : 0 ≤ a) (h1 : a ≤ M) : holeS M a = Real.log (holeCount M a) := by
  have : Nonempty (Fin (holeCount M a)) := ⟨⟨0, holeCount_pos hM h0 h1⟩⟩
  rw [holeS, shannon_unif, Fintype.card_fin]

/-- **There is a hole at every spin and every rapidity.** -/
theorem exists_hole {J y : ℝ} (hJ : 0 < J) (hy : 0 < y) : ∃ M a : ℝ, 0 < a ∧ a < M ∧ angMom M a = J ∧ rap M a = y := by
  have hc : 1 < Real.cosh y := Real.one_lt_cosh.2 hy.ne'
  have hc0 : 0 < Real.cosh y := one_pos.trans hc
  have ha : 0 < √(J / Real.cosh y) := Real.sqrt_pos.2 (by positivity)
  have hlt : √(J / Real.cosh y) < √(J / Real.cosh y) * Real.cosh y := lt_mul_of_one_lt_right ha hc
  refine ⟨√(J / Real.cosh y) * Real.cosh y, √(J / Real.cosh y), ha, hlt, ?_, ?_⟩
  · have := Real.mul_self_sqrt (show 0 ≤ J / Real.cosh y by positivity)
    rw [angMom, mul_right_comm, this, div_mul_cancel₀ _ hc0.ne']
  · have h1 := (ergo_touch hlt ha).1
    exact Real.cosh_injOn (rap_pos hlt ha).le hy.le (mul_left_cancel₀ ha.ne' h1)

section two

variable {M a M' a' s : ℝ} (h : a < M) (ha : 0 < a) (h' : a' < M') (ha' : 0 < a') (hJ : angMom M' a' = angMom M a) (hs0 : 0 ≤ s) (hs : rap M' a' = rap M a + s)
include h ha h' ha' hJ hs0 hs

theorem mass_le : M ≤ M' := by
  have hM := ha.trans h
  have hM' := ha'.trans h'
  have e1 := (level_boost h ha).1
  have e2 := (level_boost h' ha').1
  rw [sqrt_up hM] at e1
  rw [sqrt_up hM', hJ, hs] at e2
  have h1 : Real.cosh (rap M a) ≤ Real.cosh (rap M a + s) := Real.cosh_le_cosh.2 (by
    rw [abs_of_pos (rap_pos h ha), abs_of_nonneg (add_nonneg (rap_pos h ha).le hs0)]; linarith)
  refine (pow_le_pow_iff_left₀ hM.le hM'.le two_ne_zero).1 ?_
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h1 (angMom_pos h ha).le

/-- At one spin the heavier hole has the more counted states. -/
theorem holeCount_le : holeCount M a ≤ holeCount M' a' := by
  have hM := ha.trans h
  have h1 := pow_le_pow_left₀ hM.le (mass_le h ha h' ha' hJ hs0 hs) 4
  exact Nat.mul_le_mul (count_mono (system_engC 1) (by unfold upLevel; linarith)) (count_mono (system_engC 1) (by unfold dnLevel; rw [hJ]; linarith))

omit hs0 in
theorem area_squeezed : area M a / 4 = Real.exp (-s) * (area M' a' / 4) := by
  rw [(boost_step h ha h' ha' hJ hs).1, Real.exp_neg]
  have := (Real.exp_pos s).ne'
  field_simp

end two

/-- **Squeezing a hole by `s` shortens the code of its states by `e^{−s}`**: for every `ε`, for all large holes, at every spin, rapidity and squeeze at once. -/
theorem squeeze_bounds {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M a M' a' s : ℝ, M₀ ≤ M → 0 < a → a < M → 0 < a' → a' < M' → angMom M' a' = angMom M a → 0 ≤ s →
    rap M' a' = rap M a + s → Real.exp (-s) / (1 + ε) ≤ holeS M a / holeS M' a' ∧ holeS M a / holeS M' a' ≤ Real.exp (-s) * (1 + ε) := by
  have h1 : 0 < 1 + ε := by linarith
  obtain ⟨M₀, h0, H⟩ := holeCount_ge (show 0 < ε / (1 + ε) by positivity)
  have e1 : 1 - ε / (1 + ε) = (1 + ε)⁻¹ := by field_simp; ring
  rw [e1] at H
  refine ⟨M₀, h0, fun M a M' a' s hM ha h ha' h' hJ hs0 hs => ?_⟩
  have hM0 := ha.trans h
  have hM0' := ha'.trans h'
  have l1 := H M a hM ha.le h.le
  have l2 := H M' a' (hM.trans (mass_le h ha h' ha' hJ hs0 hs)) ha'.le h'.le
  have u1 := (holeCount_lt hM0 ha.le h.le).le
  have u2 := (holeCount_lt hM0' ha'.le h'.le).le
  have hA := area_pos h' ha'
  rw [← holeS_eq hM0 ha.le h.le] at l1 u1
  rw [← holeS_eq hM0' ha'.le h'.le] at l2 u2
  rw [area_squeezed h ha h' ha' hJ hs] at l1 u1
  have hp : 0 < holeS M' a' := lt_of_lt_of_le (by positivity) l2
  have hE := Real.exp_pos (-s)
  constructor
  · rw [le_div_iff₀ hp]
    refine le_trans ?_ l1
    rw [div_eq_mul_inv, mul_comm (Real.exp (-s)), mul_assoc]
    gcongr
  · rw [div_le_iff₀ hp]
    refine u1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE.le
    rwa [inv_mul_le_iff₀ h1] at l2

/-- **In nats**: the compression of the code is the compression of the area, which is `s`, up to `ε`. -/
theorem squeeze_nats {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M a M' a' s : ℝ, M₀ ≤ M → 0 < a → a < M → 0 < a' → a' < M' → angMom M' a' = angMom M a → 0 ≤ s →
    rap M' a' = rap M a + s → compression (area M a / area M' a') = s ∧ |compression (holeS M a / holeS M' a') - compression (area M a / area M' a')| ≤ ε := by
  obtain ⟨M₀, h0, H⟩ := squeeze_bounds hε
  refine ⟨M₀, h0, fun M a M' a' s hM ha h ha' h' hJ hs0 hs => ?_⟩
  have e := (boost_step h ha h' ha' hJ hs).2.1
  obtain ⟨l, u⟩ := H M a M' a' s hM ha h ha' h' hJ hs0 hs
  have h1 : 0 < 1 + ε := by linarith
  have hE := Real.exp_pos (-s)
  have hl : 0 < Real.exp (-s) / (1 + ε) := by positivity
  have l' := Real.log_le_log hl l
  have u' := Real.log_le_log (hl.trans_le l) u
  rw [Real.log_div hE.ne' h1.ne', Real.log_exp] at l'
  rw [Real.log_mul hE.ne' h1.ne', Real.log_exp] at u'
  have h2 := Real.log_le_sub_one_of_pos h1
  refine ⟨e, ?_⟩
  rw [e, compression, abs_le]
  constructor <;> linarith

/-- **The floor, at every size**: no hole of spin `J` has fewer counted states than the closed hole of spin `J`. -/
theorem closed_floor {M a : ℝ} (ha : 0 < a) (h : a ≤ M) : holeCount √(angMom M a) √(angMom M a) ≤ holeCount M a ∧ holeS √(angMom M a) √(angMom M a) ≤ holeS M a := by
  have hM := ha.trans_le h
  have hJ : 0 < angMom M a := mul_pos hM ha
  have hr := Real.sqrt_pos.2 hJ
  have hsq : √(angMom M a) ^ 2 = angMom M a := Real.sq_sqrt hJ.le
  have h1 : angMom M a ≤ M ^ 2 := by unfold angMom; nlinarith
  have h4 : √(angMom M a) ^ 4 ≤ M ^ 4 := by
    rw [show √(angMom M a) ^ 4 = (√(angMom M a) ^ 2) ^ 2 by ring, hsq, show M ^ 4 = (M ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ hJ.le h1 2
  have key : holeCount √(angMom M a) √(angMom M a) ≤ holeCount M a := by
    refine Nat.mul_le_mul (count_mono (system_engC 1) (by unfold upLevel; linarith)) (count_mono (system_engC 1) ?_)
    rw [(rest_rung hr).1]
    exact dnLevel_nonneg hM ha.le h
  refine ⟨key, ?_⟩
  rw [holeS_eq hr hr.le le_rfl, holeS_eq hM ha.le h]
  exact Real.log_le_log (by exact_mod_cast holeCount_pos hr hr.le le_rfl) (by exact_mod_cast key)

/-- **The entropy of the closed hole is `2πJ`**: below it always, and above `(1 − ε) 2πJ` once `J` is large. -/
theorem closed_bounds {ε : ℝ} (hε : 0 < ε) : ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → (1 - ε) * (2 * Real.pi * J) ≤ holeS √J √J ∧ holeS √J √J < 2 * Real.pi * J := by
  obtain ⟨M₀, h0, H⟩ := holeCount_ge hε
  refine ⟨M₀ ^ 2, by positivity, fun J hJ => ?_⟩
  have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have hr := Real.sqrt_pos.2 hJ0
  have e : area √J √J / 4 = 2 * Real.pi * J := by rw [(rest_rung hr).2, angMom, Real.mul_self_sqrt hJ0.le]
  have l := H √J √J (Real.le_sqrt_of_sq_le hJ) hr.le le_rfl
  have u := holeCount_lt hr hr.le le_rfl
  rw [e, ← holeS_eq hr hr.le le_rfl] at l u
  exact ⟨l, u⟩

/-- **What a squeeze has to lose is the area it takes away.** Every map from the states of the larger hole to those of the smaller loses at least `(1 − e^{−s} − ε) A'/4`; some map loses at most `(1 − e^{−s} + ε) A'/4`. -/
theorem squeeze_loses {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M a M' a' s : ℝ, M₀ ≤ M → 0 < a → a < M → 0 < a' → a' < M' → angMom M' a' = angMom M a → 0 ≤ s →
    rap M' a' = rap M a + s →
    (∀ f : Fin (holeCount M' a') → Fin (holeCount M a), (1 - Real.exp (-s) - ε) * (area M' a' / 4) ≤ lost f (unif (Fin (holeCount M' a')))) ∧
    ∃ f : Fin (holeCount M' a') → Fin (holeCount M a), lost f (unif (Fin (holeCount M' a'))) ≤ (1 - Real.exp (-s) + ε) * (area M' a' / 4) := by
  obtain ⟨M₀, h0, H⟩ := holeCount_ge (half_pos hε)
  refine ⟨max M₀ (1 + 2 / ε), lt_max_of_lt_left h0, fun M a M' a' s hM ha h ha' h' hJ hs0 hs => ?_⟩
  have hM0 := ha.trans h
  have hM0' := ha'.trans h'
  have hMM := mass_le h ha h' ha' hJ hs0 hs
  have hA := area_pos h' ha'
  have c0 := holeCount_pos hM0 ha.le h.le
  have c0' := holeCount_pos hM0' ha'.le h'.le
  have : Nonempty (Fin (holeCount M a)) := ⟨⟨0, c0⟩⟩
  have : Nonempty (Fin (holeCount M' a')) := ⟨⟨0, c0'⟩⟩
  have l1 := H M a ((le_max_left _ _).trans hM) ha.le h.le
  have l2 := H M' a' (((le_max_left _ _).trans hM).trans hMM) ha'.le h'.le
  have u1 := (holeCount_lt hM0 ha.le h.le).le
  have u2 := (holeCount_lt hM0' ha'.le h'.le).le
  rw [area_squeezed h ha h' ha' hJ hs] at l1 u1
  have hE1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE := Real.exp_pos (-s)
  have hEA : Real.exp (-s) * (area M' a' / 4) ≤ area M' a' / 4 := mul_le_of_le_one_left (by positivity) hE1
  constructor
  · intro f
    have k := lost_ge_card f
    rw [Fintype.card_fin, Fintype.card_fin] at k
    nlinarith
  · obtain ⟨f, hf⟩ := exists_lost_le c0 (holeCount_le h ha h' ha' hJ hs0 hs)
    refine ⟨f, hf.trans ?_⟩
    have k1 : M' ^ 2 ≤ area M' a' / 4 := by
      rw [area_eq_levels hM0' ha'.le h'.le]
      refine le_trans ?_ (two_pi_sq_le hM0')
      nlinarith [Real.pi_gt_three, sq_nonneg M']
    have k2 : 1 + 2 / ε ≤ M' := ((le_max_right _ _).trans hM).trans hMM
    have k3 : 0 < 2 / ε := by positivity
    have k4 : 2 / ε ≤ area M' a' / 4 := by nlinarith
    rw [div_le_iff₀ hε] at k4
    have k5 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have k6 : ε / 2 * (Real.exp (-s) * (area M' a' / 4)) ≤ ε / 2 * (area M' a' / 4) := mul_le_mul_of_nonneg_left hEA (by positivity)
    nlinarith

/-- **`N` yes-or-no labels tell the counted states apart exactly when the entropy is at most `N` bits.** -/
theorem code_iff {M a : ℝ} (hM : 0 < M) (h0 : 0 ≤ a) (h1 : a ≤ M) (N : ℕ) : (∃ c : Fin (holeCount M a) → Fin N → Fin 2, Function.Injective c) ↔ holeS M a ≤ N * Real.log 2 := by
  have hp : (0 : ℝ) < holeCount M a := by exact_mod_cast holeCount_pos hM h0 h1
  rw [holeS_eq hM h0 h1, ← Real.log_pow, Real.log_le_log_iff hp (by positivity)]
  have e : Fintype.card (Fin N → Fin 2) = 2 ^ N := by simp
  constructor
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    rw [Fintype.card_fin, e] at this
    exact_mod_cast this
  · intro h
    have h2 : Fintype.card (Fin (holeCount M a)) ≤ Fintype.card (Fin N → Fin 2) := by rw [Fintype.card_fin, e]; exact_mod_cast h
    obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le h2
    exact ⟨c, c.injective⟩

end RH.CompressionJoin
