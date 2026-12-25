import Vendor.Whole.Dec25.FixedBox.RowBound
import Vendor.Whole.Dec25.FixedBox.FlatVolume

/-!
# The defect of a fixed box tends to `1` at weak coupling

For `SU(2)` and a box `n × a × b × c` with `V` sites, both sides are powers of `β`, up to constants that do not depend on `β`:
* `Z(2n) ≤ w^(3V) Z(n)` with `w ≤ C β^{-3/2}` the integral of one plaquette (`boxZ_double_le_row`, `linkInt_le`), so
  `Z(2n)/Z(n) ≤ C' β^{-9V/2}`;
* `Z(n) ≥ c β^{-(9V-3)/2}`: the four holonomies are free up to `β^{-1/4}`, not `β^{-1/2}` (`flat_volume`).

* **`one_sub_boxDefect_le`**: `1 - boxDefect 2 β L₀ ≤ exp(1000 L₀⁵) β^{-3/2}` for `β ≥ 1`, `L₀ ≥ 2`.
* **`tendsto_boxDefect`**: `boxDefect 2 β L₀ → 1` as `β → ∞`, for every fixed `L₀ ≥ 2`.
* **`log_le_of_small`**: if `boxDefect 2 β L₀ < 1/80` then `log β ≤ 1000 L₀⁵`: an explicit rate at which the box of
  `RH.OneBox.SmallBox 2 β` must grow.

Used by name: `boxDefect`, `boxSh`, `siteZ`, `act4` (`Vendor/Whole/Dec23/OneBox/`). `YmChainJoins/FixedBox.lean` proves
`1/8 - ε ≤ boxDefect 2 β L₀` at large `β` another way, by the Polyakov loop; nothing of it is used here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox

/-! ## The geometry of the box -/

theorem rotate_val {n : ℕ} (j : Fin n) : ((finRotate n j : Fin n) : ℕ) = (if (j : ℕ) + 1 = n then (0 : ℕ) else (j : ℕ) + 1 : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := j.2; omega : n ≠ 0)
  by_cases h : j = Fin.last m
  · subst h; rw [finRotate_last]; simp
  · have hv : (j : ℕ) ≠ m := fun e => h (Fin.ext e)
    rw [coe_finRotate_of_ne_last h, if_neg (by omega)]

theorem rotate_pred {n : ℕ} (i : Fin n) (hi : (i : ℕ) ≠ 0) : ∃ j : Fin n, (j : ℕ) + 1 = i ∧ finRotate n j = i := by
  have := i.2
  refine ⟨⟨i - 1, by omega⟩, by show (i : ℕ) - 1 + 1 = i; omega, Fin.ext ?_⟩
  rw [rotate_val, if_neg (by show ¬((i : ℕ) - 1 + 1 = n); omega)]
  show (i : ℕ) - 1 + 1 = i
  omega

/-- The coordinates of a site. -/
def co {t a b c : ℕ} (μ : Fin 4) (x : Fin t × Fin a × Fin b × Fin c) : ℕ := ![(x.1 : ℕ), x.2.1, x.2.2.1, x.2.2.2] μ

/-- **The periodic box has the geometry of `Geo`.** -/
def boxGeo {t a b c : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Geo (boxSh t a b c) where
  o := (⟨0, ht⟩, ⟨0, ha⟩, ⟨0, hb⟩, ⟨0, hc⟩)
  wrap μ x := co μ x + 1 = ![t, a, b, c] μ
  d x := x.1 + x.2.1 + x.2.2.1 + x.2.2.2
  M := t + a + b + c
  comm μ ν x := by fin_cases μ <;> fin_cases ν <;> rfl
  wrap_shift μ ν x h := by
    fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | exact Iff.rfl
  d_le x := by have := x.1.2; have := x.2.1.2; have := x.2.2.1.2; have := x.2.2.2.2; omega
  step x hx := by
    obtain ⟨i, j, k, l⟩ := x
    by_cases h0 : (i : ℕ) = 0
    · by_cases h1 : (j : ℕ) = 0
      · by_cases h2 : (k : ℕ) = 0
        · by_cases h3 : (l : ℕ) = 0
          · exact absurd (Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))) hx
          · obtain ⟨l', e, hr⟩ := rotate_pred l h3
            have := l.2
            refine ⟨3, (i, j, k, l'), ?_, ?_, ?_⟩
            · show ¬((l' : ℕ) + 1 = c); omega
            · show (i, j, k, finRotate c l') = _; rw [hr]
            · show (i : ℕ) + j + k + l' + 1 = i + j + k + l; omega
        · obtain ⟨k', e, hr⟩ := rotate_pred k h2
          have := k.2
          refine ⟨2, (i, j, k', l), ?_, ?_, ?_⟩
          · show ¬((k' : ℕ) + 1 = b); omega
          · show (i, j, finRotate b k', l) = _; rw [hr]
          · show (i : ℕ) + j + k' + l + 1 = i + j + k + l; omega
      · obtain ⟨j', e, hr⟩ := rotate_pred j h1
        have := j.2
        refine ⟨1, (i, j', k, l), ?_, ?_, ?_⟩
        · show ¬((j' : ℕ) + 1 = a); omega
        · show (i, finRotate a j', k, l) = _; rw [hr]
        · show (i : ℕ) + j' + k + l + 1 = i + j + k + l; omega
    · obtain ⟨i', e, hr⟩ := rotate_pred i h0
      have := i.2
      refine ⟨0, (i', j, k, l), ?_, ?_, ?_⟩
      · show ¬((i' : ℕ) + 1 = t); omega
      · show (finRotate t i', j, k, l) = _; rw [hr]
      · show (i' : ℕ) + j + k + l + 1 = i + j + k + l; omega
  base μ := by
    refine ⟨(⟨t - 1, by omega⟩, ⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩, ⟨c - 1, by omega⟩), ?_⟩
    fin_cases μ
    · show t - 1 + 1 = t; omega
    · show a - 1 + 1 = a; omega
    · show b - 1 + 1 = b; omega
    · show c - 1 + 1 = c; omega

/-! ## The partition function from below -/

/-- The constant of the upper bound for a ball and for a link. -/
noncomputable def cUp : ℝ := 4 * Real.pi * Real.sqrt (Real.pi ^ 3)

/-- The constant of the lower bound for a ball. -/
noncomputable def cLow : ℝ := 1 / (6 * Real.pi ^ 3)

theorem cUp_pos : 0 < cUp := by unfold cUp; positivity
theorem cLow_pos : 0 < cLow := by unfold cLow; positivity

theorem shuffle (C m d x : ℝ) (V : ℕ) :
    (C * (m * d ^ 2) ^ 3) ^ (V + 3) * x = (C * m ^ 3) ^ (V + 3) * d ^ 6 * x * d ^ (6 * V + 12) := by
  rw [show C * (m * d ^ 2) ^ 3 = C * m ^ 3 * d ^ 6 by ring, mul_pow, ← pow_mul,
    show 6 * (V + 3) = 6 + (6 * V + 12) by ring, pow_add]
  ring

theorem flat_real {X : Type} [Fintype X] {sh : Fin 4 → X → X} (G : Geo sh) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    cLow ^ (4 * Fintype.card X + 4) * δ ^ (18 * Fintype.card X) ≤
      (cUp * (4 * G.M + 2) ^ 3) ^ (Fintype.card X + 3) * δ ^ 6 *
        (cfg X).real {W | act4 sh W ≤ 150 * Fintype.card X * (δ ^ 2) ^ 2} := by
  set V := Fintype.card X
  set E : Set (X → Fin 4 → SUN 2) := {W | act4 sh W ≤ 150 * V * (δ ^ 2) ^ 2}
  have hM : (0 : ℝ) < 4 * G.M + 2 := by positivity
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _)) (measure_ne_top _ _))
    (flat_volume G hδ.le (le_refl (δ ^ 2)))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at h
  have e : ∀ r, (vol r).toReal = (sunHaar 2).real (ball r) := fun r => rfl
  simp only [e] at h
  have h1 : cLow * δ ^ 3 ≤ (sunHaar 2).real (ball δ) := ball_ge hδ hδ1
  have h2 : cLow * (δ ^ 2) ^ 3 ≤ (sunHaar 2).real (ball (δ ^ 2)) := ball_ge (by positivity) (pow_le_one₀ hδ.le hδ1)
  have h3 : (sunHaar 2).real (ball ((4 * G.M + 2) * δ ^ 2)) ≤ cUp * ((4 * G.M + 2) * δ ^ 2) ^ 3 := ball_le (by positivity)
  have hc := cLow_pos
  have hC := cUp_pos
  have hE0 : 0 ≤ (cfg X).real E := measureReal_nonneg
  have k1 : (cLow * δ ^ 3) ^ 4 * (cLow * (δ ^ 2) ^ 3) ^ (4 * V) ≤
      (cUp * ((4 * G.M + 2) * δ ^ 2) ^ 3) ^ (V + 3) * (cfg X).real E := by
    calc _ ≤ (sunHaar 2).real (ball δ) ^ 4 * (sunHaar 2).real (ball (δ ^ 2)) ^ (4 * V) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1 4) (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
            (by positivity)
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ measureReal_nonneg h3 _) hE0
  have hD : 0 < δ ^ (6 * V + 12) := by positivity
  refine le_of_mul_le_mul_right ?_ hD
  calc _ = (cLow * δ ^ 3) ^ 4 * (cLow * (δ ^ 2) ^ 3) ^ (4 * V) := by ring
    _ ≤ _ := k1
    _ = _ := shuffle _ _ _ _ _

theorem siteZ_ge_vol {X : Type} [Fintype X] (sh : Fin 4 → X → X) {β A : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-(β * A)) * (cfg X).real {W | act4 sh W ≤ A} ≤ siteZ 2 sh β := by
  have hm : MeasurableSet {W : X → Fin 4 → SUN 2 | act4 sh W ≤ A} :=
    (isClosed_le (continuous_act4 sh) continuous_const).measurableSet
  have hi : Integrable (fun U => Real.exp (-(β * act4 sh U))) (cfg X) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_act4 sh)).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc _ = ∫ _U in {W : X → Fin 4 → SUN 2 | act4 sh W ≤ A}, Real.exp (-(β * A)) ∂cfg X := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ U in {W : X → Fin 4 → SUN 2 | act4 sh W ≤ A}, Real.exp (-(β * act4 sh U)) ∂cfg X :=
        setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm fun U hU =>
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hU hβ))
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun U => (Real.exp_pos _).le)

/-! ## The ratio of the two boxes -/

/-- The constant, in the number of sites `V` and the sum of the sides `M`. -/
noncomputable def cBox (V M : ℕ) : ℝ :=
  cUp ^ (3 * V) * Real.exp (150 * V) * (cUp * (4 * M + 2) ^ 3) ^ (V + 3) / cLow ^ (4 * V + 4)

/-- **The doubled box is smaller than the square of the box by a power of `β`** (`β = δ⁻⁴`). -/
theorem ratio_le {n a b c : ℕ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    boxZ 2 (1 / (δ ^ 2) ^ 2) (2 * n) a b c / boxZ 2 (1 / (δ ^ 2) ^ 2) n a b c ^ 2 ≤
      cBox (n * (a * b * c)) (n + a + b + c) * δ ^ 6 := by
  set β := 1 / (δ ^ 2) ^ 2 with hβd
  have hβ : 0 ≤ β := by positivity
  set V := n * (a * b * c) with hV
  have hcard : Fintype.card (Fin n × Fin a × Fin b × Fin c) = V := by
    simp only [Fintype.card_prod, Fintype.card_fin, hV, mul_assoc]
  have hZ : 0 < boxZ 2 β n a b c := siteZ_pos _ β
  have hw : linkWeight 2 β ≤ cUp * δ ^ 6 := by
    have h := linkInt_le (ε := δ ^ 2) (by positivity)
    have h2 : 0 ≤ Real.pi * Real.sqrt (Real.pi ^ 3) * δ ^ 6 := by positivity
    calc linkWeight 2 β ≤ 2 * Real.pi * Real.sqrt (Real.pi ^ 3) * (δ ^ 2) ^ 3 := h
      _ ≤ _ := by unfold cUp; nlinarith
  have h1 := boxZ_double_le_row 2 hβ hn a b c
  have h2 : (linkWeight 2 β ^ (3 * (a * b * c))) ^ n ≤ cUp ^ (3 * V) * δ ^ (18 * V) := by
    rw [← pow_mul]
    calc _ ≤ (cUp * δ ^ 6) ^ (3 * (a * b * c) * n) := pow_le_pow_left₀ (linkWeight_nonneg 2 β) hw _
      _ = (cUp * δ ^ 6) ^ (3 * V) := by congr 1; rw [hV]; ring
      _ = _ := by rw [mul_pow, ← pow_mul]; congr 2; ring
  have h3 := flat_real (boxGeo (by omega : 0 < n) ha hb hc) hδ hδ1
  have h4 := siteZ_ge_vol (boxSh n a b c) (β := β) (A := 150 * V * (δ ^ 2) ^ 2) hβ
  rw [hcard] at h3
  set μE := (cfg (Fin n × Fin a × Fin b × Fin c)).real {W | act4 (boxSh n a b c) W ≤ 150 * V * (δ ^ 2) ^ 2}
  have eM : (((boxGeo (by omega : 0 < n) ha hb hc).M : ℕ) : ℝ) = ((n + a + b + c : ℕ) : ℝ) := rfl
  rw [eM] at h3
  have e1 : β * (150 * V * (δ ^ 2) ^ 2) = 150 * V := by rw [hβd]; field_simp
  rw [e1] at h4
  have hcl : 0 < cLow ^ (4 * V + 4) := pow_pos cLow_pos _
  have hcu : 0 < cUp ^ (3 * V) := pow_pos cUp_pos _
  set P := (cUp * (4 * ((n + a + b + c : ℕ) : ℝ) + 2) ^ 3) ^ (V + 3) with hP
  have hP0 : 0 < P := by have := cUp_pos; positivity
  have h5 : cUp ^ (3 * V) * δ ^ (18 * V) ≤ cBox V (n + a + b + c) * δ ^ 6 * boxZ 2 β n a b c := by
    have h6 : δ ^ (18 * V) ≤ P * δ ^ 6 * μE / cLow ^ (4 * V + 4) := by
      rw [le_div_iff₀ hcl, mul_comm]; exact h3
    have h7 : μE ≤ Real.exp (150 * V) * boxZ 2 β n a b c := by
      have h8 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (150 * (V : ℝ))).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h8
    calc _ ≤ cUp ^ (3 * V) * (P * δ ^ 6 * μE / cLow ^ (4 * V + 4)) := mul_le_mul_of_nonneg_left h6 hcu.le
      _ ≤ cUp ^ (3 * V) * (P * δ ^ 6 * (Real.exp (150 * V) * boxZ 2 β n a b c) / cLow ^ (4 * V + 4)) := by gcongr
      _ = _ := by unfold cBox; rw [← hP]; ring
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (cUp ^ (3 * V) * δ ^ (18 * V)) * boxZ 2 β n a b c := h1.trans (mul_le_mul_of_nonneg_right h2 hZ.le)
    _ ≤ (cBox V (n + a + b + c) * δ ^ 6 * boxZ 2 β n a b c) * boxZ 2 β n a b c := mul_le_mul_of_nonneg_right h5 hZ.le
    _ = _ := by ring

/-! ## The constant -/

theorem exp_five : (100 : ℝ) ≤ Real.exp 5 := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith

theorem exp_six : (200 : ℝ) ≤ Real.exp 6 := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith

theorem cUp_le : cUp ≤ Real.exp 5 := by
  refine le_trans ?_ exp_five
  have h1 := Real.pi_lt_d2
  have h0 := Real.pi_pos
  have h2 : Real.pi ^ 3 ≤ 3.15 ^ 3 := pow_le_pow_left₀ h0.le h1.le 3
  have h3 : Real.sqrt (Real.pi ^ 3) ≤ 6 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num at h2 ⊢; linarith
  unfold cUp
  nlinarith [Real.sqrt_nonneg (Real.pi ^ 3)]

theorem cLow_inv_le : cLow⁻¹ ≤ Real.exp 6 := by
  refine le_trans ?_ exp_six
  have h2 : Real.pi ^ 3 ≤ 3.15 ^ 3 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
  unfold cLow
  rw [one_div, inv_inv]
  norm_num at h2 ⊢; linarith

theorem cBox_le {L : ℕ} (hL : 2 ≤ L) :
    cBox (L * (2 * L * (2 * L) * (2 * L))) (L + 2 * L + 2 * L + 2 * L) ≤ Real.exp (1000 * (L : ℝ) ^ 5) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set V := L * (2 * L * (2 * L) * (2 * L)) with hV
  have hVr : (V : ℝ) = 8 * (L : ℝ) ^ 4 := by rw [hV]; push_cast; ring
  have h1 : cUp ^ (3 * V) ≤ Real.exp (5 * (3 * V)) := by
    calc _ ≤ Real.exp 5 ^ (3 * V) := pow_le_pow_left₀ cUp_pos.le cUp_le _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : cUp * (4 * ((L + 2 * L + 2 * L + 2 * L : ℕ) : ℝ) + 2) ^ 3 ≤ Real.exp (20 + 3 * L) := by
    have h3 : 4 * ((L + 2 * L + 2 * L + 2 * L : ℕ) : ℝ) + 2 ≤ Real.exp (5 + L) := by
      have h4 := Real.add_one_le_exp (L : ℝ)
      rw [Real.exp_add]
      push_cast
      nlinarith [exp_five, Real.exp_pos (L : ℝ)]
    calc _ ≤ Real.exp 5 * Real.exp (5 + L) ^ 3 :=
          mul_le_mul cUp_le (pow_le_pow_left₀ (by positivity) h3 3) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h5 : (cUp * (4 * ((L + 2 * L + 2 * L + 2 * L : ℕ) : ℝ) + 2) ^ 3) ^ (V + 3) ≤ Real.exp ((20 + 3 * L) * (V + 3)) := by
    calc _ ≤ Real.exp (20 + 3 * L) ^ (V + 3) := pow_le_pow_left₀ (by have := cUp_pos; positivity) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h6 : (cLow ^ (4 * V + 4))⁻¹ ≤ Real.exp (6 * (4 * V + 4)) := by
    rw [← inv_pow]
    calc _ ≤ Real.exp 6 ^ (4 * V + 4) := pow_le_pow_left₀ (inv_nonneg.2 cLow_pos.le) cLow_inv_le _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hu := cUp_pos
  unfold cBox
  rw [div_eq_mul_inv]
  calc _ ≤ Real.exp (5 * (3 * V)) * Real.exp (150 * V) * Real.exp ((20 + 3 * L) * (V + 3)) * Real.exp (6 * (4 * V + 4)) := by
        have := inv_nonneg.2 (pow_pos cLow_pos (4 * V + 4)).le
        gcongr
    _ = Real.exp (5 * (3 * V) + 150 * V + (20 + 3 * L) * (V + 3) + 6 * (4 * V + 4)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [hVr]
        have k4 : (16 : ℝ) ≤ (L : ℝ) ^ 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL' 4
        have k5 : 2 * (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 5 := by
          calc _ ≤ (L : ℝ) * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hL' (by positivity)
            _ = _ := by ring
        have k6 : (L : ℝ) ≤ (L : ℝ) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
        have e : 5 * (3 * (8 * (L : ℝ) ^ 4)) + 150 * (8 * (L : ℝ) ^ 4) + (20 + 3 * L) * (8 * (L : ℝ) ^ 4 + 3) +
            6 * (4 * (8 * (L : ℝ) ^ 4) + 4) = 1672 * (L : ℝ) ^ 4 + 24 * (L : ℝ) ^ 5 + 9 * L + 84 := by ring
        rw [e]
        linarith

/-! ## The defect -/

/-- **The defect of a box is within `exp(1000 L₀⁵) β^{-3/2}` of `1`.** -/
theorem one_sub_boxDefect_le {β : ℝ} (hβ : 1 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    1 - boxDefect 2 β L₀ ≤ Real.exp (1000 * (L₀ : ℝ) ^ 5) * β ^ (-(3 / 2) : ℝ) := by
  have hβ0 : 0 < β := by linarith
  set δ : ℝ := β ^ (-(1 / 4) : ℝ) with hδd
  have hδ : 0 < δ := Real.rpow_pos_of_pos hβ0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ (by norm_num)
  have e4 : 1 / (δ ^ 2) ^ 2 = β := by
    rw [← pow_mul, hδd, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
    norm_num
    rw [Real.rpow_neg_one, inv_inv]
  have e6 : δ ^ 6 = β ^ (-(3 / 2) : ℝ) := by
    rw [hδd, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
    norm_num
  have h := ratio_le (n := L₀) (a := 2 * L₀) (b := 2 * L₀) (c := 2 * L₀) hL₀ (by omega) (by omega) (by omega) hδ hδ1
  rw [e4, e6] at h
  unfold boxDefect
  rw [sub_sub_cancel]
  exact h.trans (mul_le_mul_of_nonneg_right (cBox_le hL₀) (Real.rpow_nonneg hβ0.le _))

theorem boxDefect_lt_one (N : ℕ) (β : ℝ) (L₀ : ℕ) : boxDefect N β L₀ < 1 := by
  have h1 : 0 < boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have h2 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold boxDefect
  linarith [div_pos h1 (pow_pos h2 2)]

/-- **The defect of a fixed box tends to `1` at weak coupling.** -/
theorem tendsto_boxDefect {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : Tendsto (fun β => boxDefect 2 β L₀) atTop (𝓝 1) := by
  have h1 : Tendsto (fun β : ℝ => 1 - Real.exp (1000 * (L₀ : ℝ) ^ 5) * β ^ (-(3 / 2) : ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
      (Real.exp (1000 * (L₀ : ℝ) ^ 5))).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun β => (boxDefect_lt_one 2 β L₀).le)
  filter_upwards [eventually_ge_atTop 1] with β hβ
  linarith [one_sub_boxDefect_le hβ hL₀]

/-- **The box must grow at least like `(log β)^{1/5}`.** -/
theorem log_le_of_small {β : ℝ} (hβ : 1 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect 2 β L₀ < 1 / 80) :
    Real.log β ≤ 1000 * (L₀ : ℝ) ^ 5 := by
  have hβ0 : 0 < β := by linarith
  by_contra hcon
  push Not at hcon
  have h1 := one_sub_boxDefect_le hβ hL₀
  have hL5 : (1 : ℝ) ≤ (L₀ : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L₀))
  have h2 : Real.exp (1000 * (L₀ : ℝ) ^ 5) * β ^ (-(3 / 2) : ℝ) ≤ Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hβ0, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  linarith

end RH.FixedBox

#print axioms RH.FixedBox.one_sub_boxDefect_le
#print axioms RH.FixedBox.tendsto_boxDefect
#print axioms RH.FixedBox.log_le_of_small
