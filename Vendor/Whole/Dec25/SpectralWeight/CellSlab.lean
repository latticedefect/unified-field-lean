import Vendor.Whole.Dec25.SpectralWeight.SlabRatio
import Vendor.Whole.Dec25.WeakCoupling.BlockGap

/-!
# The slab with a weight per plaquette

The slab of `SlabFlip.lean` (links `Lk n L`, cells `Cl n L`, the time links rotated away) with the weight `wt p` on the cell `p`.

* `InflAny ω τ`: the law of a link with the density `w(g a) Q(g)`, for **any** positive continuous `Q`, moves by at most `τ` in total
  variation when `a` is changed. **`inflAny_floor`**: every weight has it with `τ = (1 - c)/(1 + c)` (ym_gap's `tilt_two`).
* `InflAny.many`: a product of weights, one per cell, moves by at most the sum of the `τ`'s of the cells whose staples change.
* `rhoC wt`, `infW τ`: the weight of the slab and the influence of the link `j` on the link `i`, `∑ τ_p` over the cells through both.
* **`cell_moves`**: the one-link laws of `rhoC wt` move by at most `infW τ`. **`infW_row`**: the weighted row sum of `infW` is
  `∑_{p ∋ i} τ_p ∑_{j ∈ p, j ≠ i} w_j`. **`cell_decay`**: when the rows are below `α < 1`, the slice `0` is forgotten.
* `infW_const`, **`cell_row_le`**: with `τ_p ≤ τ` at every cell it is the row bound `τ (s + 1/s + 12)` of `slab_row`.
* **The bond-moved weights.** `oneW`: the constant weight `1`, `inflAny_oneW`: influence `0`. **`inflAny_powW`**: the weight `w⁴` has
  the floor influence `(1 - c⁴)/(1 + c⁴)`, and **`floor_pow_ge`**: that is at least `(1 - c)/(1 + c)`.
  **`not_entered_floor`**: before the entry (`¬ Entered ω`), `14 (1 - c)/(1 + c) ≥ 1` for the floor `c` of `renorm ω`, so on a link whose
  six cells all carry `w⁴` the floor bound gives a row sum of at least `1` (**`moved_row_floor_ge`**, with the weight `s = 1`).
  The per-cell form gives nothing for the bond-moved theory before the entry from the floor of the weight.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory StatementsV3 Filter Topology Function Finset RH.TransferOperator RH.HurwitzGauge

variable {N n L : ℕ}

/-! ## The influence with any companion density -/

/-- **The influence of one plaquette, with any positive companion density.** -/
def InflAny (ω : PlaqWeight N) (τ : ℝ) : Prop :=
  ∀ (Q : SUN N → ℝ), Continuous Q → (∀ g, 0 < Q g) → ∀ (a b : SUN N) (φ : SUN N → ℝ) (d : ℝ), Continuous φ →
    (∀ g g', |φ g - φ g'| ≤ d) →
    |mean (sunHaar N) (fun g => ω.w (g * a) * Q g) φ - mean (sunHaar N) (fun g => ω.w (g * b) * Q g) φ| ≤ τ * d

theorem InflAny.nonneg {ω : PlaqWeight N} {τ : ℝ} (h : InflAny ω τ) : 0 ≤ τ := by
  have := h (fun _ => 1) continuous_const (fun _ => one_pos) 1 1 (fun _ => 0) 1 continuous_const (by simp)
  simpa using this

/-- **Every weight has the floor influence.** -/
theorem inflAny_floor (ω : PlaqWeight N) : InflAny ω ((1 - ω.c) / (1 + ω.c)) := by
  intro Q hQc hQpos a b φ d hφ hd
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  have hc0 := ω.c_pos
  rcases ω.c_le_one.eq_or_lt with hc1 | hc1
  · have hw : ∀ g, ω.w g = 1 := fun g => le_antisymm (ω.hi g) (hc1 ▸ ω.lo g)
    simp [hw, hc1]
  obtain ⟨c₀, hc₀⟩ := exists_range hφ hd
  have hWc : Continuous fun g => ω.w (g * a) * Q g := (ω.cont.comp (by fun_prop)).mul hQc
  obtain ⟨g₁, _, h1⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), trivial⟩ hWc.continuousOn
  obtain ⟨g₂, _, h2⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : SUN N), trivial⟩ hWc.continuousOn
  have hhc : Continuous fun g => ω.w (g * b) / ω.w (g * a) :=
    (ω.cont.comp (by fun_prop)).div (ω.cont.comp (by fun_prop)) fun g => (ω.w_pos _).ne'
  have ht := tilt_two (sunHaar N) (g := φ) (W := fun g => ω.w (g * a) * Q g) (h := fun g => ω.w (g * b) / ω.w (g * a))
    hφ.measurable hWc.measurable hhc.measurable (m := ω.c) (M := ω.c⁻¹) hd0 hc0
    (hc1.trans (one_lt_inv_iff₀.2 ⟨hc0, hc1⟩)) (mul_pos (ω.w_pos (g₁ * a)) (hQpos g₁)) hc₀
    (fun g => ⟨h1 (Set.mem_univ g), h2 (Set.mem_univ g)⟩) fun g => by
      have ha := ω.w_pos (g * a)
      constructor
      · rw [le_div_iff₀ ha]
        nlinarith [ω.lo (g * b), ω.hi (g * a)]
      · rw [div_le_iff₀ ha, inv_mul_eq_div, le_div_iff₀ hc0]
        nlinarith [ω.hi (g * b), ω.lo (g * a), ω.w_pos (g * b)]
  have e : ∀ g, ω.w (g * b) / ω.w (g * a) * (ω.w (g * a) * Q g) = ω.w (g * b) * Q g := fun g => by
    have := (ω.w_pos (g * a)).ne'
    field_simp
  simp only [e] at ht
  have hsq : (Real.sqrt ω.c⁻¹ - Real.sqrt ω.c) / (Real.sqrt ω.c⁻¹ + Real.sqrt ω.c) = (1 - ω.c) / (1 + ω.c) := by
    have h3 := Real.sqrt_pos.2 hc0
    have h4 := Real.sq_sqrt hc0.le
    rw [Real.sqrt_inv]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [h4]
  rw [hsq] at ht
  rw [abs_sub_comm]
  unfold mean
  rw [mul_comm _ d]
  exact ht

/-- **A product of weights, one per cell.** -/
theorem InflAny.many {P : Type*} [DecidableEq P] (ww : P → PlaqWeight N) {τ : P → ℝ} (h : ∀ p, InflAny (ww p) (τ p))
    (F : Finset P) (s s' : P → SUN N) {φ : SUN N → ℝ} {d : ℝ} (hφ : Continuous φ) (hd : ∀ g g', |φ g - φ g'| ≤ d) :
    |mean (sunHaar N) (fun g => ∏ p ∈ F, (ww p).w (g * s p)) φ - mean (sunHaar N) (fun g => ∏ p ∈ F, (ww p).w (g * s' p)) φ| ≤
      (∑ p ∈ F.filter (fun p => s p ≠ s' p), τ p) * d := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  have key : ∀ T : Finset P, T ⊆ F →
      |mean (sunHaar N) (fun g => ∏ p ∈ F, (ww p).w (g * s p)) φ -
        mean (sunHaar N) (fun g => ∏ p ∈ F, (ww p).w (g * T.piecewise s' s p)) φ| ≤
          (∑ p ∈ T.filter (fun p => s p ≠ s' p), τ p) * d := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      have haF : a ∈ F := hT (mem_insert_self a T)
      have h1 := ih ((subset_insert a T).trans hT)
      set t := T.piecewise s' s with ht
      have hta : t a = s a := by simp [ht, ha]
      have hins : (insert a T).piecewise s' s = update t a (s' a) := Finset.piecewise_insert _ _ _ a
      by_cases hs : s a = s' a
      · have e : (insert a T).piecewise s' s = t := by rw [hins, ← hs, ← hta, update_eq_self]
        rw [e, filter_insert, if_neg (not_not.2 hs)]
        exact h1
      · set Q : SUN N → ℝ := fun g => ∏ p ∈ F.erase a, (ww p).w (g * t p) with hQ
        have hQc : Continuous Q := continuous_finsetProd _ fun p _ => (ww p).cont.comp (by fun_prop)
        have hQpos : ∀ g, 0 < Q g := fun g => prod_pos fun p _ => (ww p).w_pos _
        have h2 := h a Q hQc hQpos (t a) (s' a) φ d hφ hd
        have e1 : (fun g => (ww a).w (g * t a) * Q g) = fun g => ∏ p ∈ F, (ww p).w (g * t p) :=
          funext fun g => mul_prod_erase F (fun p => (ww p).w (g * t p)) haF
        have e2 : (fun g => (ww a).w (g * s' a) * Q g) = fun g => ∏ p ∈ F, (ww p).w (g * (insert a T).piecewise s' s p) :=
          funext fun g => by
            rw [hins, ← mul_prod_erase F _ haF, update_self]
            congr 1
            exact prod_congr rfl fun p hp => by rw [update_of_ne (ne_of_mem_erase hp)]
        rw [e1, e2] at h2
        rw [filter_insert, if_pos hs, sum_insert (fun h => ha (mem_filter.1 h).1)]
        refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
        ring
  have h1 := key F Subset.rfl
  have e : (fun g => ∏ p ∈ F, (ww p).w (g * F.piecewise s' s p)) = fun g => ∏ p ∈ F, (ww p).w (g * s' p) := funext fun g =>
    prod_congr rfl fun p hp => by rw [Finset.piecewise_eq_of_mem _ _ _ hp]
  rwa [e] at h1

/-! ## The slab with a weight per cell -/

variable [NeZero L] (ww : Cl n L → PlaqWeight N)

/-- The weight of the slab, the weight `ww p` on the cell `p`. -/
def rhoC (z : Lk n L → SUN N) : ℝ := ∏ p : Cl n L, (ww p).w (hl p z)

theorem continuous_rhoC : Continuous (rhoC ww) := continuous_finsetProd _ fun p _ => (ww p).cont.comp (continuous_hl p)

theorem rhoC_pos (z : Lk n L → SUN N) : 0 < rhoC ww z := prod_pos fun p _ => (ww p).w_pos _

/-- The influence of the link `j` on the link `i`: the sum of the `τ`'s of the cells through both. -/
def infW (τ : Cl n L → ℝ) (i j : Lk n L) : ℝ := if j = i then 0 else ∑ p ∈ (star i).filter (fun p => j ∈ lks p), τ p

theorem infW_nonneg {τ : Cl n L → ℝ} (hτ : ∀ p, 0 ≤ τ p) (i j : Lk n L) : 0 ≤ infW τ i j := by
  unfold infW; split_ifs
  · exact le_rfl
  · exact sum_nonneg fun p _ => hτ p

/-- **The one-link laws of the slab with a weight per cell.** -/
theorem cell_moves (hL : 2 ≤ L) {τ : Cl n L → ℝ} (h : ∀ p, InflAny (ww p) (τ p)) (J : Finset (Lk n L)) :
    Moves (sunHaar N) (rhoC ww) J (infW τ) := by
  classical
  intro i _ j hj z z' hzz φ d hφ hd
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  have hst : ∀ p : Cl n L, ∃ s : (Lk n L → SUN N) → SUN N, i ∈ lks p →
      ((∀ z g, (ww p).w (hl p (update z i g)) = (ww p).w (g * s z)) ∧
        ∀ z z', (∀ j ∈ lks p, j ≠ i → z j = z' j) → s z = s z') := fun p => by
    by_cases hp : i ∈ lks p
    · obtain ⟨s, hs⟩ := staple (ww p) hL p hp
      exact ⟨s, fun _ => hs⟩
    · exact ⟨fun _ => 1, fun h => absurd h hp⟩
  choose s hs using hst
  have hfac : ∀ y : Lk n L → SUN N, ∃ A : ℝ, 0 < A ∧ ∀ g, rhoC ww (update y i g) = A * ∏ p ∈ star i, (ww p).w (g * s p y) :=
    fun y => by
      refine ⟨∏ p ∈ univ.filter (fun p => ¬ i ∈ lks p), (ww p).w (hl p y), prod_pos fun p _ => (ww p).w_pos _, fun g => ?_⟩
      unfold rhoC star
      rw [← prod_filter_mul_prod_filter_not univ (fun p => i ∈ lks p), mul_comm]
      refine congrArg₂ (· * ·) (prod_congr rfl fun p hp => ?_) (prod_congr rfl fun p hp => ?_)
      · congr 1
        exact hl_congr p fun k hk => update_of_ne (fun h' : k = i => (mem_filter.1 hp).2 (by rw [← h']; exact hk)) _ _
      · exact (hs p (mem_filter.1 hp).2).1 y g
  obtain ⟨A, hA, hA'⟩ := hfac z
  obtain ⟨B, hB, hB'⟩ := hfac z'
  simp only [hA', hB']
  rw [mean_const_mul _ _ _ hA.ne', mean_const_mul _ _ _ hB.ne']
  refine (InflAny.many ww h (star i) (fun p => s p z) (fun p => s p z') hφ hd).trans ?_
  unfold infW
  rw [if_neg hj]
  refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => (h p).nonneg) hd0
  obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨hp1, ?_⟩
  by_contra hjp
  exact hp2 ((hs p (mem_filter.1 hp1).2).2 z z' fun k hk _ => hzz k fun h' => hjp (h' ▸ hk))

/-- **The weighted row sum**: `∑_j infW τ i j w_j = ∑_{p ∋ i} τ_p ∑_{j ∈ p, j ≠ i} w_j`. -/
theorem infW_row (τ : Cl n L → ℝ) (w : Lk n L → ℝ) (i : Lk n L) :
    ∑ j, infW τ i j * w j = ∑ p ∈ star i, τ p * ∑ j ∈ (lks p).erase i, w j := by
  classical
  have e1 : ∀ j, infW τ i j * w j = ∑ p ∈ star i, if j ∈ (lks p).erase i then τ p * w j else 0 := fun j => by
    unfold infW
    by_cases hj : j = i
    · subst hj; simp
    · rw [if_neg hj]
      simp only [mem_erase, ne_eq, hj, not_false_eq_true, true_and]
      rw [sum_mul, sum_filter]
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum, ← sum_filter]
  congr 1
  ext j; simp

/-- **The slice `0` is forgotten**, when the weighted rows of the influences are below `α < 1`. -/
theorem cell_decay (hL : 2 ≤ L) {τ : Cl n L → ℝ} (h : ∀ p, InflAny (ww p) (τ p)) {s α : ℝ} (hs : 1 ≤ s) (hα0 : 0 ≤ α) (hα : α < 1)
    (hrow : ∀ i ∈ later n L, ∑ j, infW τ i j * wt s j ≤ α * wt s i)
    {φ : (Lk n L → SUN N) → ℝ} (hφ : Continuous φ) {ℓ : Lk n L → ℝ} (hℓ : OscBound (X := fun _ => SUN N) φ ℓ)
    (hℓ0 : ∀ k, 0 ≤ ℓ k) (y y' : Lk n L → SUN N) :
    |mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rhoC ww (ov (later n L) y z)) (fun z => φ (ov (later n L) y z)) -
      mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rhoC ww (ov (later n L) y' z))
        fun z => φ (ov (later n L) y' z)| ≤ 2 * (mass (wt s) ℓ / s ^ n) := by
  have hs0 : 0 < s := by linarith
  refine boundary_decay (sunHaar N) (continuous_rhoC ww) (rhoC_pos ww) (cell_moves ww hL h _)
    (infW_nonneg fun p => (h p).nonneg) (fun j _ => one_le_pow₀ hs) (pow_pos hs0 n) (fun j hj => ?_) hα0 hα hrow hφ hℓ hℓ0 y y'
  have : j.1 = 0 := by
    by_contra hne
    exact hj (mem_filter.2 ⟨mem_univ j, hne⟩)
  show s ^ n ≤ s ^ (n - j.1.val)
  rw [this]; simp

theorem infW_const (τ : ℝ) (i j : Lk n L) : infW (fun _ => τ) i j = infC τ i j := by
  unfold infW infC
  split_ifs
  · rfl
  · rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **With `τ_p ≤ τ` at every cell the rows are those of the uniform slab.** -/
theorem cell_row_le {τ : Cl n L → ℝ} {t s : ℝ} (ht : 0 ≤ t) (hτ : ∀ p, τ p ≤ t) (hs : 0 < s) (i : Lk n L) :
    ∑ j, infW τ i j * wt s j ≤ t * (s + s⁻¹ + 12) * wt s i := by
  refine le_trans ?_ (slab_row (n := n) ht hs i)
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (pow_pos hs _).le
  rw [← infW_const]
  unfold infW
  split_ifs
  · exact le_rfl
  · exact sum_le_sum fun p _ => hτ p

/-! ## The bond-moved weights, from the floor -/

/-- The constant weight `1`: a plaquette that is not there. -/
def oneW (N : ℕ) : PlaqWeight N where
  w _ := 1
  cont := continuous_const
  conj _ _ := rfl
  inv _ := rfl
  c := 1
  c_pos := one_pos
  lo _ := le_rfl
  hi _ := le_rfl

theorem inflAny_oneW : InflAny (oneW N) 0 := by
  have h := inflAny_floor (oneW N)
  have e : ((1 : ℝ) - (oneW N).c) / (1 + (oneW N).c) = 0 := by simp [oneW]
  rwa [e] at h

/-- **The floor influence of `w⁴` is at least that of `w`.** -/
theorem floor_pow_ge {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) : (1 - c) / (1 + c) ≤ (1 - c ^ 4) / (1 + c ^ 4) := by
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  have hc4 : c ^ 4 ≤ c := pow_le_of_le_one h0.le h1 (by norm_num)
  nlinarith

theorem inflAny_powW (ω : PlaqWeight 2) : InflAny (RH.WeakCoupling.powW ω) ((1 - ω.c ^ 4) / (1 + ω.c ^ 4)) :=
  inflAny_floor (RH.WeakCoupling.powW ω)

/-- **Before the entry the floor influence is at least `1/14`**: the negation of `Entered`. -/
theorem not_entered_floor {ω : PlaqWeight 2} (h : ¬ RH.WeakCoupling.Entered ω) :
    1 ≤ 14 * ((1 - (RH.WeakCoupling.renorm ω).c) / (1 + (RH.WeakCoupling.renorm ω).c)) := not_lt.1 h

/-- **Before the entry the floor influence of the moved weight `w⁴` is at least `1/14`**, so the row condition `14 τ < 1` that the slab
argument needs fails for the floor bound of the bond-moved theory. -/
theorem moved_floor_ge {ω : PlaqWeight 2} (h : ¬ RH.WeakCoupling.Entered ω) :
    1 ≤ 14 * ((1 - (RH.WeakCoupling.renorm ω).c ^ 4) / (1 + (RH.WeakCoupling.renorm ω).c ^ 4)) :=
  (not_entered_floor h).trans (mul_le_mul_of_nonneg_left
    (floor_pow_ge (RH.WeakCoupling.renorm ω).c_pos (RH.WeakCoupling.renorm ω).c_le_one) (by norm_num))

end RH.SpectralWeight

#print axioms RH.SpectralWeight.inflAny_floor
#print axioms RH.SpectralWeight.cell_moves
#print axioms RH.SpectralWeight.infW_row
#print axioms RH.SpectralWeight.cell_decay
#print axioms RH.SpectralWeight.cell_row_le
#print axioms RH.SpectralWeight.moved_floor_ge
